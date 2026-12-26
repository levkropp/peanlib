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
+ 83 2
= 84 26
imp 85 10
all 86
imp 87 10
+ 83 4
v n5
= 89 90
imp 88 91
+ 26 2
= 93 83
imp 94 10
all 95
imp 96 10
= 4 82
imp 97 98
imp 99 10
imp 92 100
imp 101 10
* 83 6
s 103
= 84 104
imp 105 10
all 106
imp 107 10
* 2 104
+ 109 82
= 14 110
imp 111 10
all 112
imp 113 10
imp 114 10
imp 108 115
imp 116 10
s 90
+ 118 2
s 26
s 120
* 121 6
s 122
= 119 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 90
= 14 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
s 33
= 32 137
imp 138 10
all 139
imp 140 10
* 1 4
s 142
= 25 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 14
= 90 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
s 83
+ 157 2
= 158 104
imp 159 10
all 160
imp 161 10
+ 109 83
= 14 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 162 168
imp 169 10
= 25 40
imp 171 10
all 172
imp 173 10
v n16
* 6 175
s 176
+ 177 2
s 24
* 179 0
s 180
= 178 181
imp 182 10
all 183
imp 184 10
* 2 181
+ 186 176
= 4 187
imp 188 10
all 189
imp 190 10
imp 191 10
imp 185 192
imp 193 10
imp 64 194
imp 174 195
all 196
all 197
* 120 6
s 199
= 3 200
imp 201 10
all 202
imp 203 10
* 2 200
+ 205 0
= 14 206
imp 207 10
all 208
imp 209 10
imp 210 10
imp 204 211
imp 212 10
imp 213 10
imp 198 214
imp 215 10
imp 216 10
imp 170 217
imp 218 10
imp 219 10
all 220
imp 221 10
imp 222 10
all 223
imp 224 10
= 2 82
= 6 82
imp 226 227
= 84 6
imp 229 10
all 230
imp 231 10
= 32 14
imp 233 10
all 234
imp 235 10
* 6 14
+ 237 2
v n13
= 238 239
imp 240 10
imp 236 241
imp 242 10
imp 243 10
all 244
imp 245 10
imp 232 246
imp 247 10
imp 228 248
imp 249 10
imp 250 10
imp 225 251
imp 252 10
imp 253 10
all 254
imp 255 10
+ 14 6
s 257
+ 258 2
s 1
* 260 4
s 261
= 259 262
imp 263 10
all 264
imp 265 10
* 2 262
+ 267 257
= 90 268
imp 269 10
all 270
imp 271 10
imp 272 10
imp 266 273
imp 274 10
imp 275 10
imp 256 276
imp 277 10
imp 278 10
imp 156 279
imp 280 10
imp 281 10
all 282
imp 283 10
imp 284 10
all 285
imp 286 10
imp 141 287
all 288
imp 289 10
imp 136 290
imp 291 10
imp 292 10
imp 117 293
imp 294 10
imp 295 10
all 296
imp 297 10
imp 298 10
all 299
imp 300 10
v n9
= 25 302
imp 303 10
all 304
imp 305 10
v n11
* 6 307
s 308
+ 309 2
= 310 181
imp 311 10
all 312
imp 313 10
+ 186 308
= 4 315
imp 316 10
all 317
imp 318 10
imp 319 10
imp 314 320
imp 321 10
imp 64 322
imp 306 323
all 324
all 325
* 137 6
s 327
= 3 328
imp 329 10
all 330
imp 331 10
* 2 328
+ 333 0
= 14 334
imp 335 10
all 336
imp 337 10
imp 338 10
imp 332 339
imp 340 10
imp 341 10
imp 326 342
imp 343 10
imp 344 10
imp 170 345
imp 346 10
imp 347 10
all 348
imp 349 10
imp 350 10
all 351
imp 352 10
= 14 82
imp 226 354
* 6 0
+ 356 2
= 357 40
imp 358 10
imp 236 359
imp 360 10
imp 361 10
all 362
imp 363 10
imp 232 364
imp 365 10
imp 355 366
imp 367 10
imp 368 10
imp 353 369
imp 370 10
imp 371 10
all 372
imp 373 10
+ 14 2
* 33 26
= 375 376
imp 377 10
all 378
imp 379 10
+ 6 2
* 26 90
= 381 382
imp 380 383
+ 376 2
= 385 14
imp 386 10
all 387
imp 388 10
imp 389 226
imp 390 10
imp 384 391
imp 392 10
* 90 0
+ 394 2
= 395 6
imp 396 10
all 397
imp 398 10
imp 393 399
imp 374 400
imp 301 401
imp 102 402
all 403
all 404
all 405
all 406
all 407
all 408
all 409
s 2
= 6 411
+ 5 2
* 118 6
s 414
= 413 415
imp 416 10
all 417
imp 418 10
* 2 415
+ 420 4
= 14 421
imp 422 10
all 423
imp 424 10
imp 425 10
imp 419 426
imp 427 10
= 32 26
imp 429 10
all 430
imp 431 10
v n15
* 6 433
s 434
+ 435 2
= 436 181
imp 437 10
all 438
imp 439 10
+ 186 434
= 4 441
imp 442 10
all 443
imp 444 10
imp 445 10
imp 440 446
imp 447 10
imp 64 448
imp 174 449
all 450
all 451
imp 452 214
imp 453 10
imp 454 10
imp 170 455
imp 456 10
imp 457 10
all 458
imp 459 10
imp 460 10
all 461
imp 462 10
v n12
= 238 464
imp 465 10
imp 236 466
imp 467 10
imp 468 10
all 469
imp 470 10
imp 232 471
imp 472 10
imp 228 473
imp 474 10
imp 475 10
imp 463 476
imp 477 10
imp 478 10
all 479
imp 480 10
imp 481 276
imp 482 10
imp 483 10
imp 156 484
imp 485 10
imp 486 10
all 487
imp 488 10
imp 489 10
all 490
imp 491 10
imp 432 492
all 493
imp 494 10
imp 428 495
imp 496 10
imp 497 10
imp 117 498
imp 499 10
imp 500 10
all 501
imp 502 10
imp 503 10
all 504
imp 505 10
= 0 82
imp 507 226
= 84 4
imp 509 10
all 510
imp 511 10
= 32 90
imp 513 10
all 514
imp 515 10
* 4 6
+ 517 2
= 518 382
imp 519 10
imp 516 520
imp 521 10
imp 522 10
all 523
imp 524 10
imp 512 525
imp 526 10
imp 508 527
imp 528 10
= 375 6
imp 530 10
all 531
imp 532 10
imp 529 533
imp 506 534
all 535
all 536
all 537
imp 232 538
imp 412 539
all 540
all 541
all 542
= 4 1
s 40
= 25 545
imp 546 10
all 547
imp 548 10
imp 549 449
all 550
all 551
= 3 123
imp 553 10
all 554
imp 555 10
+ 128 0
= 14 557
imp 558 10
all 559
imp 560 10
imp 561 10
imp 556 562
imp 563 10
imp 564 10
imp 552 565
imp 566 10
imp 567 10
imp 170 568
imp 569 10
imp 570 10
all 571
imp 572 10
imp 573 10
all 574
imp 575 10
imp 576 476
imp 577 10
imp 578 10
all 579
imp 580 10
imp 581 276
imp 582 10
imp 583 10
imp 156 584
imp 585 10
imp 586 10
all 587
imp 588 10
imp 589 10
all 590
imp 591 10
imp 432 592
all 593
imp 594 10
imp 428 595
imp 596 10
imp 597 10
imp 117 598
imp 599 10
imp 600 10
all 601
imp 602 10
imp 603 10
all 604
imp 605 10
= 518 26
imp 607 10
imp 516 608
imp 609 10
imp 610 10
all 611
imp 612 10
imp 512 613
imp 614 10
imp 508 615
imp 616 10
imp 617 533
imp 606 618
imp 512 619
imp 544 620
all 621
all 622
all 623
all 624
all 625
all 626
imp 627 10
imp 543 628
imp 629 10
imp 630 10
imp 410 631
imp 632 10
imp 633 10
imp 81 634
imp 635 10"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 51 5
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 17 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
s 561
* 732 5
s 733
= 665 734
imp 735 89
all 736
imp 737 89
* 1 734
+ 739 112
= 17 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 738 745
imp 746 89
= 7 563
imp 748 89
all 749
imp 750 89
s 51
+ 752 1
= 753 718
imp 754 89
all 755
imp 756 89
+ 723 51
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 757 763
imp 764 89
= 169 690
imp 766 89
all 767
imp 768 89
v n13
* 5 770
s 771
+ 772 1
s 168
* 774 112
s 775
= 773 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 771
= 127 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
imp 325 789
imp 769 790
all 791
all 792
s 512
* 794 5
s 795
= 665 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 112
= 17 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 809 89
imp 793 810
imp 811 89
imp 812 89
imp 765 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
= 5 0
imp 191 822
* 5 17
+ 824 1
v n10
= 825 826
imp 827 89
imp 379 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 229 833
imp 834 89
imp 823 835
imp 836 89
imp 837 89
imp 821 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 18
+ 844 1
s 283
* 846 127
s 847
= 845 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 18
= 364 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
imp 861 89
imp 843 862
imp 863 89
imp 864 89
imp 469 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 751 873
all 874
imp 875 89
imp 747 876
imp 877 89
imp 878 89
imp 731 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
= 562 796
imp 888 89
all 889
imp 890 89
+ 801 127
= 17 892
imp 893 89
all 894
imp 895 89
imp 896 89
imp 891 897
imp 898 89
= 7 519
imp 900 89
all 901
imp 902 89
v n15
* 5 904
s 905
+ 906 1
= 907 776
imp 908 89
all 909
imp 910 89
+ 781 905
= 127 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 325 919
imp 769 920
all 921
all 922
imp 923 810
imp 924 89
imp 925 89
imp 765 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
v n12
= 825 935
imp 936 89
imp 379 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 229 942
imp 943 89
imp 823 944
imp 945 89
imp 946 89
imp 934 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 862
imp 953 89
imp 954 89
imp 469 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 903 963
all 964
imp 965 89
imp 899 966
imp 967 89
imp 968 89
imp 731 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
v n9
= 169 978
imp 979 89
all 980
imp 981 89
* 5 826
s 983
+ 984 1
= 985 776
imp 986 89
all 987
imp 988 89
+ 781 983
= 127 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 325 997
imp 982 998
all 999
all 1000
s 519
* 1002 5
s 1003
= 665 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1001 1018
imp 1019 89
imp 1020 89
imp 765 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
= 825 519
imp 1030 89
imp 379 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 229 1036
imp 1037 89
imp 823 1038
imp 1039 89
imp 1040 89
imp 1029 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
= 17 8
imp 1047 89
imp 1046 1048
imp 1049 89
imp 1050 89
imp 977 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 887 1059
all 1060
all 1061
all 1062
all 1063
= 665 718
imp 1065 89
all 1066
imp 1067 89
+ 723 112
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
= 7 0
imp 1077 89
all 1078
imp 1079 89
* 5 935
s 1081
+ 1082 1
= 1083 776
imp 1084 89
all 1085
imp 1086 89
+ 781 1081
= 127 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
imp 325 1095
imp 769 1096
all 1097
all 1098
imp 1099 810
imp 1100 89
imp 1101 89
imp 765 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
= 825 978
imp 1111 89
imp 379 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 229 1117
imp 1118 89
imp 823 1119
imp 1120 89
imp 1121 89
imp 1110 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 862
imp 1128 89
imp 1129 89
imp 469 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1080 1138
all 1139
imp 1140 89
imp 1076 1141
imp 1142 89
imp 1143 89
imp 731 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 191
all 1153
all 1154
all 1155
= 665 364
imp 1157 89
all 1158
imp 1159 89
* 127 112
+ 1161 17
= 1162 364
imp 1163 89
imp 1160 1164
imp 1165 89
= 7 364
imp 1167 89
all 1168
imp 1169 89
* 127 5
+ 1171 1
= 1172 364
imp 1173 89
imp 1170 1174
imp 1175 89
= 112 5
= 17 1
imp 1178 89
imp 1177 1179
imp 1180 89
imp 1176 1181
imp 1166 1182
all 1183
all 1184
all 1185
all 1186
all 1187
all 1188
= 17 0
imp 1190 822
= 7 127
imp 1192 89
all 1193
imp 1194 89
+ 348 1
= 1196 127
imp 1197 89
imp 1195 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 493 1203
imp 1204 89
imp 1191 1205
imp 1206 89
imp 1190 191
+ 148 1
= 1209 127
imp 1210 89
imp 1195 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 493 1216
imp 1217 89
imp 1208 1218
imp 1219 89
imp 1220 104
imp 1207 1221
all 1222
all 1223
all 1224
all 1225
= 169 0
imp 1227 89
all 1228
imp 1229 89
* 5 512
s 1231
+ 1232 1
= 1233 776
imp 1234 89
all 1235
imp 1236 89
+ 781 1231
= 127 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 325 1245
imp 1230 1246
all 1247
all 1248
imp 1076 89
imp 1249 1250
imp 1251 89
imp 1252 89
imp 765 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
= 1 51
imp 1261 1262
all 1263
all 1264
+ 69 1
= 1266 112
imp 1267 89
imp 423 1268
imp 1269 89
imp 1270 1207
all 1271
all 1272
all 1273
all 1274
* 5 519
s 1276
+ 1277 1
= 1278 776
imp 1279 89
all 1280
imp 1281 89
+ 781 1276
= 127 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 325 1290
imp 1230 1291
all 1292
all 1293
imp 1294 1250
imp 1295 89
imp 1296 89
imp 765 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
= 825 127
imp 1306 89
imp 379 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 229 1312
imp 1313 89
imp 823 1314
imp 1315 89
imp 1316 89
imp 1305 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
= 1 17
imp 1322 1323
all 1324
all 1325
all 1326
* 5 364
s 1328
+ 1329 1
= 1330 776
imp 1331 89
all 1332
imp 1333 89
+ 781 1328
= 127 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 325 1342
imp 1230 1343
all 1344
all 1345
imp 765 89
imp 1346 1347
imp 1348 89
imp 1349 89
imp 765 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
all 1358
* 168 690
s 1360
= 7 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 5
= 978 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
imp 1374 528
imp 511 1375
all 1376
all 1377
= 169 112
imp 1379 89
all 1380
imp 1381 89
= 364 643
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 641 1387
imp 1388 89
imp 1389 528
imp 1382 1390
imp 1378 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
imp 683 1291
all 1400
all 1401
imp 679 89
imp 1402 1403
imp 1404 89
imp 1405 89
imp 765 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 169 794
imp 1415 89
all 1416
imp 1417 89
imp 1418 1291
all 1419
all 1420
* 112 364
s 1422
+ 1423 1
= 1424 734
imp 1425 89
all 1426
imp 1427 89
+ 739 1422
= 17 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1428 1434
imp 1435 89
imp 1436 89
imp 1421 1437
imp 1438 89
imp 1439 89
imp 765 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1414 1448
all 1449
all 1450
all 1451
imp 1414 89
all 1453
imp 1454 89
all 1455
all 1456
imp 1270 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 229 1463
all 1464
all 1465
imp 822 191
imp 225 1460
imp 1468 89
imp 1467 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
all 1474
all 1475
= 169 519
imp 1477 89
all 1478
imp 1479 89
* 5 690
s 1481
+ 1482 1
= 1483 776
imp 1484 89
all 1485
imp 1486 89
+ 781 1481
= 127 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
imp 325 1495
imp 1480 1496
all 1497
all 1498
* 563 5
s 1500
= 665 1501
imp 1502 89
all 1503
imp 1504 89
* 1 1501
+ 1506 112
= 17 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1505 1512
imp 1513 89
imp 1514 89
imp 1499 1515
imp 1516 89
imp 1517 89
imp 765 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 825 364
imp 1527 89
imp 379 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 229 1533
imp 1534 89
imp 823 1535
imp 1536 89
imp 1537 89
imp 1526 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
all 1546
all 1547
all 1548
imp 747 89
imp 1421 1550
imp 1551 89
imp 1552 89
imp 765 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
* 1 112
= 5 1562
imp 1563 89
imp 1526 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1561 1569
all 1570
all 1571
all 1572
= 562 1501
imp 1574 89
all 1575
imp 1576 89
+ 1506 127
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 89
imp 1499 1586
imp 1587 89
imp 1588 89
imp 765 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1526 104
imp 1597 1598
all 1599
all 1600
all 1601
all 1602
* 5 978
s 1604
+ 1605 1
= 1606 776
imp 1607 89
all 1608
imp 1609 89
+ 781 1604
= 127 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1610 1616
imp 1617 89
imp 325 1618
imp 769 1619
all 1620
all 1621
imp 1622 810
imp 1623 89
imp 1624 89
imp 765 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 191 1190
* 5 112
+ 1635 1
= 1636 512
imp 1637 89
imp 379 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 229 1643
imp 1644 89
imp 1634 1645
imp 1646 89
imp 1647 89
imp 1633 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
= 825 512
imp 1654 89
imp 379 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 229 1660
imp 1661 89
imp 823 1662
imp 1663 89
imp 1664 89
imp 1633 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 104
imp 1653 1671
all 1672
all 1673
all 1674
all 1675
all 1676
= 1 112
imp 1190 1678
+ 238 5
= 1680 127
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 423 1685
imp 1686 89
imp 493 1687
imp 1688 89
imp 1679 1689
imp 1690 89
imp 1270 1691
all 1692
all 1693
all 1694
all 1695
imp 822 1323
+ 70 5
= 1698 112
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 379 1703
imp 1704 89
imp 225 1705
imp 1706 89
imp 1697 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
all 1712
all 1713
imp 1691 1270
imp 1207 1715
imp 493 1716
all 1717
all 1718
all 1719
all 1720
imp 1691 1267
imp 1207 1722
all 1723
all 1724
all 1725
all 1726
all 1268
imp 1728 89
imp 1471 1729
all 1730
all 1731
all 1732
= 562 112
imp 1734 89
all 1735
imp 1736 89
s 133
+ 1738 1
= 1739 135
imp 1740 89
all 1741
imp 1742 89
imp 108 1743
imp 1737 1744
all 1745
all 1746
all 1747
all 1748
* 17 6
= 665 1750
imp 1751 89
all 1752
imp 1753 89
imp 1471 1754
imp 225 1755
all 1756
all 1757
all 1758
all 1211
imp 1760 89
imp 204 1761
imp 1761 204
imp 1763 89
imp 1762 1764
imp 1765 89
imp 1207 1766
imp 493 1767
all 1768
all 1769
all 1770
all 1771
imp 1414 229
all 1773
all 1774
imp 229 1775
all 1776
= 169 1002
imp 1778 89
all 1779
imp 1780 89
imp 1781 1496
all 1782
all 1783
s 563
* 1785 5
s 1786
= 665 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 112
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 89
imp 1784 1801
imp 1802 89
imp 1803 89
imp 765 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
= 1 1635
imp 1812 1813
imp 1597 1814
all 1815
all 1816
all 1817
all 1818
s 690
= 169 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 1619
all 1825
all 1826
s 794
* 1828 5
s 1829
= 665 1830
imp 1831 89
all 1832
imp 1833 89
* 1 1830
+ 1835 112
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1834 1841
imp 1842 89
imp 1843 89
imp 1827 1844
imp 1845 89
imp 1846 89
imp 765 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 1665
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
= 1172 17
imp 1861 89
all 1862
imp 1863 89
imp 1860 1864
imp 1653 1865
imp 359 1866
all 1867
all 1868
all 1869
all 1870
all 1871
= 562 1787
imp 1873 89
all 1874
imp 1875 89
+ 1792 127
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
= 7 794
imp 1885 89
all 1886
imp 1887 89
imp 1888 963
all 1889
imp 1890 89
imp 1884 1891
imp 1892 89
imp 1893 89
imp 731 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 769 998
all 1903
all 1904
imp 1905 810
imp 1906 89
imp 1907 89
imp 765 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 1041
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
+ 146 5
+ 1922 1
* 512 364
= 1923 1924
imp 1925 89
all 1926
imp 1927 89
imp 1921 1928
imp 1902 1929
all 1930
all 1931
all 1932
imp 194 1933
all 1934
all 1935
all 1936
= 216 512
imp 1938 89
all 1939
imp 1940 89
+ 51 127
= 1942 364
imp 1941 1943
+ 512 1
= 1945 51
imp 1946 89
all 1947
imp 1948 89
= 127 0
imp 1949 1950
imp 1951 89
imp 1944 1952
imp 1953 89
+ 563 1
= 1955 1830
imp 1956 89
all 1957
imp 1958 89
+ 1835 364
= 17 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1959 1965
imp 1966 89
= 7 1002
imp 1968 89
all 1969
imp 1970 89
v n16
* 5 1972
s 1973
+ 1974 1
= 1975 776
imp 1976 89
all 1977
imp 1978 89
+ 781 1973
= 127 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
imp 325 1987
imp 769 1988
all 1989
all 1990
imp 1991 810
imp 1992 89
imp 1993 89
imp 765 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
= 825 770
imp 2003 89
imp 379 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 229 2009
imp 2010 89
imp 823 2011
imp 2012 89
imp 2013 89
imp 2002 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 862
imp 2020 89
imp 2021 89
imp 469 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 1971 2030
all 2031
imp 2032 89
imp 1967 2033
imp 2034 89
imp 2035 89
imp 731 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
v n11
* 5 2045
s 2046
+ 2047 1
= 2048 776
imp 2049 89
all 2050
imp 2051 89
+ 781 2046
= 127 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2052 2058
imp 2059 89
imp 325 2060
imp 982 2061
all 2062
all 2063
imp 2064 1018
imp 2065 89
imp 2066 89
imp 765 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 1636 690
imp 2076 89
imp 379 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 229 2082
imp 2083 89
imp 1634 2084
imp 2085 89
imp 2086 89
imp 2075 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
* 519 512
= 25 2093
imp 2094 89
all 2095
imp 2096 89
= 8 1924
imp 2097 2098
+ 2093 1
= 2100 17
imp 2101 89
all 2102
imp 2103 89
imp 2104 191
imp 2105 89
imp 2099 2106
imp 2107 89
* 364 112
+ 2109 1
= 2110 5
imp 2111 89
all 2112
imp 2113 89
imp 2108 2114
imp 2092 2115
imp 2044 2116
imp 1954 2117
all 2118
all 2119
all 2120
all 2121
all 2122
all 2123
all 2124
= 7 512
imp 2126 89
all 2127
imp 2128 89
imp 2129 963
all 2130
imp 2131 89
imp 1585 2132
imp 2133 89
imp 2134 89
imp 731 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 112 0
imp 2144 191
= 1172 1924
imp 2146 89
imp 1170 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 359 2152
imp 2153 89
imp 2145 2154
imp 2155 89
imp 2156 108
imp 2143 2157
all 2158
all 2159
all 2160
imp 229 2161
imp 194 2162
all 2163
all 2164
all 2165
imp 769 2061
all 2167
all 2168
imp 2169 810
imp 2170 89
imp 2171 89
imp 765 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
= 825 690
imp 2181 89
imp 379 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 229 2187
imp 2188 89
imp 823 2189
imp 2190 89
imp 2191 89
imp 2180 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 862
imp 2198 89
imp 2199 89
imp 469 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 1080 2208
all 2209
imp 2210 89
imp 731 2211
imp 2212 89
imp 2213 89
imp 731 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
all 2222
all 2223
v n14
* 5 2225
s 2226
+ 2227 1
= 2228 776
imp 2229 89
all 2230
imp 2231 89
+ 781 2226
= 127 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2232 2238
imp 2239 89
imp 325 2240
imp 769 2241
all 2242
all 2243
imp 2244 810
imp 2245 89
imp 2246 89
imp 765 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
= 825 2045
imp 2256 89
imp 379 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 229 2262
imp 2263 89
imp 823 2264
imp 2265 89
imp 2266 89
imp 2255 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 862
imp 2273 89
imp 2274 89
imp 469 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2129 2283
all 2284
imp 2285 89
imp 1585 2286
imp 2287 89
imp 2288 89
imp 731 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
+ 127 112
s 2298
+ 2299 1
= 2300 1787
imp 2301 89
all 2302
imp 2303 89
+ 1792 2298
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2304 2310
imp 2311 89
imp 1888 2283
all 2313
imp 2314 89
imp 2312 2315
imp 2316 89
imp 2317 89
imp 731 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 1670 2326
imp 2297 2327
all 2328
all 2329
all 2330
all 2331
all 2332
imp 1170 873
all 2334
imp 2335 89
imp 679 2336
imp 2337 89
imp 2338 89
imp 731 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
all 2350
all 2351
all 2352
imp 1824 1096
all 2354
all 2355
imp 2356 1844
imp 2357 89
imp 2358 89
imp 765 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 1122
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 862
imp 2373 89
imp 2374 89
imp 469 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 1080 2383
all 2384
imp 2385 89
imp 1076 2386
imp 2387 89
imp 2388 89
imp 731 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 191
all 2398
all 2399
all 2400
imp 1824 790
all 2402
all 2403
imp 2404 1844
imp 2405 89
imp 2406 89
imp 765 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 838
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 862
imp 2421 89
imp 2422 89
imp 469 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 751 2431
all 2432
imp 2433 89
imp 747 2434
imp 2435 89
imp 2436 89
imp 731 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 1824 920
all 2446
all 2447
imp 2448 1844
imp 2449 89
imp 2450 89
imp 765 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 947
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 862
imp 2465 89
imp 2466 89
imp 469 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 903 2475
all 2476
imp 2477 89
imp 899 2478
imp 2479 89
imp 2480 89
imp 731 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
s 978
= 169 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 998
all 2495
all 2496
s 1002
* 2498 5
s 2499
= 665 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 112
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 89
imp 2497 2514
imp 2515 89
imp 2516 89
imp 765 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 1041
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 1048
imp 2531 89
imp 2532 89
imp 2489 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2445 2541
all 2542
all 2543
all 2544
all 2545
imp 1884 2315
imp 2547 89
imp 2548 89
imp 731 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 1824 2241
all 2558
all 2559
imp 2560 1844
imp 2561 89
imp 2562 89
imp 765 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 2267
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 862
imp 2577 89
imp 2578 89
imp 469 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2129 2587
all 2588
imp 2589 89
imp 1514 2590
imp 2591 89
imp 2592 89
imp 731 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 5 128
imp 2601 2602
imp 2557 2603
all 2604
all 2605
all 2606
all 2607
all 2608
= 127 283
imp 2129 2475
all 2611
imp 2612 89
imp 1585 2613
imp 2614 89
imp 2615 89
imp 731 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
= 1172 512
imp 2625 89
imp 1170 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 359 2631
imp 2632 89
imp 2145 2633
imp 2634 89
imp 2635 108
imp 2624 2636
imp 359 2637
imp 2610 2638
all 2639
all 2640
all 2641
all 2642
all 2643
all 2644
imp 2645 89
imp 2166 2646
imp 2647 89
imp 2648 89
imp 2125 2649
imp 2650 89
hyp
mp 716 2652 2652
mp 2125 2652 2652
mp 2166 2652 2652
mp 2645 2655 2652
intro 2656
mp 2648 2654 2657
intro 2658
mp 2651 2653 2659
intro 2660
intro 2661
imp 1843 2033
imp 2663 89
imp 2664 89
imp 731 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
v n17
* 5 2676
s 2677
+ 2678 1
= 2679 776
imp 2680 89
all 2681
imp 2682 89
+ 781 2677
= 127 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 325 2691
imp 769 2692
all 2693
all 2694
imp 2695 810
imp 2696 89
imp 2697 89
imp 765 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 825 2225
imp 2707 89
imp 379 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 229 2713
imp 2714 89
imp 823 2715
imp 2716 89
imp 2717 89
imp 2706 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 862
imp 2724 89
imp 2725 89
imp 469 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 1170 2734
all 2735
imp 2736 89
imp 679 2737
imp 2738 89
imp 2739 89
imp 731 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 825 904
imp 2752 89
imp 379 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 229 2758
imp 2759 89
imp 823 2760
imp 2761 89
imp 2762 89
imp 821 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 862
imp 2769 89
imp 2770 89
imp 469 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 1170 2779
all 2780
imp 2781 89
imp 679 2782
imp 2783 89
imp 2784 89
imp 731 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
all 2796
spec 2352 364 2652
spec 2797 127 2798
spec 2751 168 2799
= 169 826
imp 2801 89
all 2802
imp 2803 89
imp 2804 1096
all 2805
all 2806
* 1820 5
s 2808
= 665 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 112
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2807 2823
imp 2824 89
imp 2825 89
imp 765 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 1122
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 1480 790
all 2842
all 2843
imp 2844 1515
imp 2845 89
imp 2846 89
imp 765 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 838
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 1526 2267
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
all 2871
spec 1548 512 2652
spec 2872 364 2873
spec 2863 112 2874
* 512 127
+ 2876 1
= 2877 690
imp 2878 89
all 2879
imp 2880 89
imp 132 2881
imp 2881 132
imp 2883 89
imp 2882 2884
= 364 0
imp 2886 1190
* 512 112
+ 2888 1
= 2889 690
imp 2890 89
imp 903 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 1941 2896
imp 2897 89
imp 2887 2898
imp 2899 89
= 216 519
imp 2901 89
all 2902
imp 2903 89
= 512 0
imp 2905 2144
= 7 690
imp 2907 89
all 2908
imp 2909 89
* 519 127
+ 2911 1
= 2912 978
imp 2913 89
imp 2910 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2904 2919
imp 2920 89
imp 2906 2921
imp 2922 89
* 519 5
+ 2924 1
= 2925 978
imp 2926 89
all 2927
imp 2928 89
imp 363 2929
imp 2929 363
imp 2931 89
imp 2930 2932
imp 2933 89
imp 2923 2934
imp 2904 2935
= 216 690
imp 2937 89
all 2938
imp 2939 89
= 519 0
imp 2941 822
= 7 978
imp 2943 89
all 2944
imp 2945 89
* 690 17
+ 2947 1
= 2948 826
imp 2949 89
imp 2946 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2940 2955
imp 2956 89
imp 2942 2957
imp 2958 89
* 690 5
+ 2960 1
= 2961 826
imp 2962 89
all 2963
imp 2964 89
imp 204 2965
imp 2965 204
imp 2967 89
imp 2966 2968
imp 2969 89
imp 2959 2970
imp 2940 2971
all 2972
= 1196 2045
imp 2974 89
imp 1195 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 493 2980
imp 2981 89
imp 1191 2982
imp 2983 89
= 1209 2045
imp 2985 89
all 2986
imp 2987 89
imp 204 2988
imp 2988 204
imp 2990 89
imp 2989 2991
imp 2992 89
imp 2984 2993
imp 493 2994
all 2995
all 2996
spec 1771 519 2652
spec 2997 364 2998
spec 2973 17 2999
spec 2936 112 3000
mp 1941 3001 2652
mp 2900 3002 2652
mp 2883 2652 2652
intro 3004
intro 3005
mp 2885 3003 3006
intro 3007
dne 3008
* 512 690
+ 2876 3010
+ 3011 1
+ 690 3010
= 3012 3013
imp 3014 89
all 3015
imp 3016 89
* 519 364
+ 3018 5
+ 3019 1
+ 978 5
= 3020 3021
imp 3022 89
all 3023
imp 3024 89
+ 3018 1
= 3026 978
imp 3027 89
all 3028
imp 3029 89
imp 3025 3030
* 364 519
* 690 512
+ 3033 5
+ 3034 1
= 3035 18
imp 3036 89
all 3037
imp 3038 89
+ 3033 1
= 3040 17
imp 3041 89
all 3042
imp 3043 89
imp 3039 3044
all 3045
spec 166 2109 2652
spec 3046 519 3047
spec 3031 3032 3048
* 512 17
+ 3050 1
= 3051 3013
imp 3052 89
all 3053
imp 3054 89
= 3012 3050
imp 3056 89
all 3057
imp 3058 89
* 519 978
+ 3018 3060
+ 3061 1
* 519 112
= 3062 3063
imp 3064 89
all 3065
imp 3066 89
+ 3063 1
= 3068 5
imp 3069 89
all 3070
imp 3071 89
= 3062 5
imp 3073 89
all 3074
imp 3075 89
imp 3072 3076
imp 3067 3077
+ 519 3032
* 690 826
+ 3033 3080
+ 3081 1
= 3082 17
imp 3083 89
all 3084
imp 3085 89
= 3082 5
imp 3087 89
all 3088
imp 3089 89
imp 108 3090
imp 3086 3091
all 3092
* 364 5
+ 2109 3032
spec 125 3095 2652
spec 3093 3094 3096
spec 3078 3079 3097
= 3095 3094
= 3011 1
imp 3100 3076
spec 110 3095 2652
spec 3101 3094 3102
+ 519 112
* 364 3104
+ 690 127
* 512 3106
* 512 1
= 3107 3108
+ 794 1
= 3110 1004
imp 3111 89
all 3112
imp 3113 89
+ 1009 512
= 17 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
imp 1824 2692
all 3123
all 3124
imp 3125 1844
imp 3126 89
imp 3127 89
imp 765 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 2718
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 862
imp 3142 89
imp 3143 89
imp 469 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 2910 3152
all 3153
imp 3154 89
imp 3122 3155
imp 3156 89
imp 3157 89
imp 731 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
= 562 2500
imp 3167 89
all 3168
imp 3169 89
+ 2505 127
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
= 7 1820
imp 3179 89
all 3180
imp 3181 89
imp 3182 2734
all 3183
imp 3184 89
imp 3178 3185
imp 3186 89
imp 3187 89
imp 731 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
s 1820
* 3197 5
s 3198
= 1955 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 364
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
= 7 2490
imp 3213 89
all 3214
imp 3215 89
v n18
* 5 3217
s 3218
+ 3219 1
= 3220 776
imp 3221 89
all 3222
imp 3223 89
+ 781 3218
= 127 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3224 3230
imp 3231 89
imp 325 3232
imp 769 3233
all 3234
all 3235
imp 3236 810
imp 3237 89
imp 3238 89
imp 765 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 2763
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 862
imp 3253 89
imp 3254 89
imp 469 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3216 3263
all 3264
imp 3265 89
imp 3212 3266
imp 3267 89
imp 3268 89
imp 731 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 1824 3233
all 3278
all 3279
imp 3280 1844
imp 3281 89
imp 3282 89
imp 765 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 2763
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 862
imp 3297 89
imp 3298 89
imp 469 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 2946 3307
all 3308
imp 3309 89
imp 2822 3310
imp 3311 89
imp 3312 89
imp 731 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
+ 690 1
= 17 3322
imp 3321 3323
imp 3277 3324
s 2490
* 3326 5
s 3327
= 562 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 127
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
s 826
= 7 3342
imp 3343 89
all 3344
imp 3345 89
v n19
* 5 3347
s 3348
+ 3349 1
= 3350 776
imp 3351 89
all 3352
imp 3353 89
+ 781 3348
= 127 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3354 3360
imp 3361 89
imp 325 3362
imp 769 3363
all 3364
all 3365
imp 3366 810
imp 3367 89
imp 3368 89
imp 765 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
= 825 1972
imp 3378 89
imp 379 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 229 3384
imp 3385 89
imp 823 3386
imp 3387 89
imp 3388 89
imp 3377 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 862
imp 3395 89
imp 3396 89
imp 469 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3346 3405
all 3406
imp 3407 89
imp 3341 3408
imp 3409 89
imp 3410 89
imp 731 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
* 2490 5
s 3420
= 665 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 112
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
= 7 826
imp 3435 89
all 3436
imp 3437 89
imp 1824 3363
all 3439
all 3440
imp 3441 1844
imp 3442 89
imp 3443 89
imp 765 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 3389
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 862
imp 3458 89
imp 3459 89
imp 469 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3438 3468
all 3469
imp 3470 89
imp 3434 3471
imp 3472 89
imp 3473 89
imp 731 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
+ 978 1
= 5 3483
imp 3482 3484
imp 3419 3485
all 3486
v n20
* 5 3488
s 3489
+ 3490 1
= 3491 776
imp 3492 89
all 3493
imp 3494 89
+ 781 3489
= 127 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3495 3501
imp 3502 89
imp 325 3503
imp 769 3504
all 3505
all 3506
imp 3507 810
imp 3508 89
imp 3509 89
imp 765 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
= 825 2676
imp 3519 89
imp 379 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 229 3525
imp 3526 89
imp 823 3527
imp 3528 89
imp 3529 89
imp 3518 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 862
imp 3536 89
imp 3537 89
imp 469 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 1888 3546
all 3547
imp 3548 89
imp 1884 3549
imp 3550 89
imp 3551 89
imp 731 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 1824 3504
all 3561
all 3562
imp 3563 1844
imp 3564 89
imp 3565 89
imp 765 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 3530
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 862
imp 3580 89
imp 3581 89
imp 469 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 2129 3590
all 3591
imp 3592 89
imp 1514 3593
imp 3594 89
imp 3595 89
imp 731 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
+ 826 1
= 5 3605
imp 3604 3606
imp 3560 3607
all 3608
all 3609
= 825 3217
imp 3611 89
imp 379 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 229 3617
imp 3618 89
imp 823 3619
imp 3620 89
imp 3621 89
imp 2255 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 862
imp 3628 89
imp 3629 89
imp 469 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 1888 3638
all 3639
imp 3640 89
imp 1884 3641
imp 3642 89
imp 3643 89
imp 731 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 2571 3622
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 862
imp 3658 89
imp 3659 89
imp 469 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 2129 3668
all 3669
imp 3670 89
imp 1514 3671
imp 3672 89
imp 3673 89
imp 731 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
+ 2045 1
= 5 3683
imp 3682 3684
imp 3652 3685
all 3686
all 3687
all 3688
spec 2608 519 2652
spec 3689 512 3690
spec 3610 127 3691
spec 3487 5 3692
spec 3325 112 3693
mp 3196 3694 2652
mp 3166 3695 2652
refl 5
law 3697
subst 1323 5 3104 3696 3698
refl 3105
law 3700
subst 3109 3104 5 3699 3701
+ 1422 3032
= 1 3107
= 3107 1
+ 112 519
* 364 3706
+ 127 690
* 512 3708
= 3709 1
+ 1 3010
= 3011 3711
* 1 512
= 3108 3713
spec 66 364 2652
spec 3714 112 3715
refl 3095
law 3717
subst 3712 2109 1422 3716 3718
* 512 128
+ 2876 3108
= 3720 3721
* 519 8
* 519 1
+ 2924 3724
= 3723 3725
all 3726
spec 74 364 2652
spec 3727 112 3728
spec 3722 519 3729
subst 3710 3095 3703 3719 3730
+ 1 690
= 3322 3732
spec 15 519 2652
spec 3733 112 3734
subst 3109 3104 3706 3735 3701
subst 3705 3707 3703 3731 3736
subst 3704 3105 3703 3737 3701
subst 3100 3703 3105 3738 3719
subst 3100 3105 3094 3702 3739
mp 3099 3103 3740
mp 3059 3098 3741
* 690 519
+ 3743 1
= 3744 3013
imp 3745 89
all 3746
imp 3747 89
= 3051 3743
imp 3749 89
all 3750
imp 3751 89
* 978 690
= 3068 3753
imp 3754 89
all 3755
imp 3756 89
+ 3753 1
= 3758 5
imp 3759 89
all 3760
imp 3761 89
imp 3762 3072
imp 3757 3763
* 690 127
+ 3765 1
= 3766 17
imp 3767 89
all 3768
imp 3769 89
= 3766 5
imp 3771 89
all 3772
imp 3773 89
imp 108 3774
imp 3770 3775
all 3776
spec 125 3094 2652
spec 3777 2093 3778
spec 3764 3079 3779
+ 3050 5
+ 3781 1
= 3782 3743
imp 3783 89
all 3784
imp 3785 89
= 3051 3781
imp 3787 89
all 3788
imp 3789 89
+ 3063 17
= 3068 3791
imp 3792 89
all 3793
imp 3794 89
+ 3791 1
= 3796 5
imp 3797 89
all 3798
imp 3799 89
imp 3800 3072
imp 3795 3801
+ 3094 1
spec 3777 3803 3778
spec 3802 2093 3804
= 3803 3803
spec 3788 1 2652
refl 3803
law 3808
mp 3806 3807 3809
intro 3810
mp 3790 3805 3811
= 169 2045
imp 3813 89
all 3814
imp 3815 89
imp 3816 790
all 3817
all 3818
imp 3434 89
imp 3819 3820
imp 3821 89
imp 3822 89
imp 765 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 838
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
+ 3063 5
+ 3837 1
= 3838 3753
imp 3839 89
all 3840
imp 3841 89
imp 3836 3842
imp 3277 3843
= 169 935
imp 3845 89
all 3846
imp 3847 89
imp 3848 2241
all 3849
all 3850
* 3342 5
s 3852
= 665 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 112
= 17 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
imp 3866 89
imp 3851 3867
imp 3868 89
imp 3869 89
imp 765 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 2267
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
+ 2947 5
+ 3884 1
* 826 978
= 3885 3886
imp 3887 89
all 3888
imp 3889 89
imp 3883 3890
imp 3419 3891
all 3892
* 978 17
+ 3894 5
+ 3895 1
* 2045 826
= 3896 3897
imp 3898 89
all 3899
imp 3900 89
imp 952 3901
imp 3560 3902
all 3903
all 3904
= 512 563
= 519 193
v n21
* 5 3908
s 3909
+ 3910 1
= 3911 776
imp 3912 89
all 3913
imp 3914 89
+ 781 3909
= 127 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3915 3921
imp 3922 89
imp 325 3923
imp 769 3924
all 3925
all 3926
imp 3927 810
imp 3928 89
imp 3929 89
imp 765 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 3622
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 862
imp 3944 89
imp 3945 89
imp 469 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 1888 3954
all 3955
imp 3956 89
imp 1884 3957
imp 3958 89
imp 3959 89
imp 731 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
* 935 2045
= 1923 3969
imp 3970 89
all 3971
imp 3972 89
imp 2019 3973
imp 3968 3974
all 3975
all 3976
all 3977
imp 3907 3978
= 825 3347
imp 3980 89
imp 379 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 229 3986
imp 3987 89
imp 823 3988
imp 3989 89
imp 3990 89
imp 934 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 862
imp 3997 89
imp 3998 89
imp 469 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 1888 4007
all 4008
imp 4009 89
imp 1884 4010
imp 4011 89
imp 4012 89
imp 731 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 1916 2718
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
* 770 364
= 1923 4027
imp 4028 89
all 4029
imp 4030 89
imp 4026 4031
imp 4021 4032
all 4033
all 4034
all 4035
imp 194 4036
all 4037
spec 1936 519 2652
spec 4038 512 4039
spec 3979 364 4040
mp 3906 4041 2652
spec 3905 127 4042
spec 3893 5 4043
spec 3844 1 4044
mp 3196 4045 2652
mp 2839 4046 2652
mp 3786 3812 4047
mp 3752 3780 4048
= 2093 3079
= 3743 1
imp 4051 3762
spec 110 2093 2652
spec 4052 3079 4053
* 519 563
* 690 794
= 4056 1
+ 3032 519
= 1 3013
spec 3733 3032 3734
refl 3079
law 4061
subst 4059 3079 4058 4060 4062
+ 51 364
* 519 4064
+ 51 512
* 690 4066
= 4067 1
* 519 51
+ 4069 3018
* 690 51
+ 4071 3033
= 4072 1
+ 519 3018
+ 690 3033
= 4075 3322
* 690 1
* 1 690
= 4077 4078
spec 66 519 2652
spec 4079 364 4080
refl 4074
law 4082
subst 4076 3018 3032 4081 4083
+ 1 3033
= 4072 4085
spec 53 519 2652
refl 4070
law 4088
subst 4086 4069 519 4087 4089
subst 4073 4074 3079 4084 4090
* 690 216
+ 4071 4077
= 4092 4093
* 978 8
* 978 5
* 978 1
+ 4096 4097
= 4095 4098
all 4099
spec 74 519 2652
spec 4100 51 4101
spec 4094 364 4102
subst 4068 4070 3079 4091 4103
subst 4068 3079 4058 4060 4104
= 4056 4077
= 794 1
+ 364 51
+ 1 512
= 1945 4109
spec 15 364 2652
spec 4110 51 4111
+ 512 51
= 1 4113
= 4113 1
+ 364 0
s 4116
+ 512 0
s 4118
= 4119 193
add0 364
law 4121
refl 4117
law 4123
subst 4120 4116 364 4122 4124
addS 364 0
law 4126
subst 4115 4117 563 4125 4127
refl 4108
law 4129
subst 4114 4108 563 4128 4130
subst 4107 4108 4064 4112 4131
refl 4055
law 4133
subst 4106 563 4064 4132 4134
subst 4057 4065 4058 4105 4135
subst 4057 4058 3079 4063 4136
= 3743 4077
refl 2093
law 4139
subst 4138 512 563 2652 4140
subst 4051 4055 3079 4137 4141
mp 4050 4054 4142
mp 3748 4049 4143
mp 3055 3742 4144
mp 3017 3049 4145
mp 2881 3009 4146
mp 132 2652 4147
intro 4148
gen 4149
mp 2841 2875 4150
intro 4151
dne 4152
mp 117 2652 4153
intro 4154
gen 4155
mp 2675 2800 4156
intro 4157
dne 4158
intro 4159
intro 4160
intro 4161
intro 4162
gen 4163
gen 4164
gen 4165
gen 4166
gen 4167
gen 4168
mp 2645 2662 4169
intro 4170
s 1785
* 4172 5
s 4173
= 562 4174
imp 4175 89
all 4176
imp 4177 89
* 1 4174
+ 4179 127
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4178 4185
imp 4186 89
= 7 1828
imp 4188 89
all 4189
imp 4190 89
imp 4191 2283
all 4192
imp 4193 89
imp 4187 4194
imp 4195 89
imp 4196 89
imp 731 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 1888 2587
all 4206
imp 4207 89
imp 1800 4208
imp 4209 89
imp 4210 89
imp 731 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 2602
imp 4205 4220
all 4221
all 4222
imp 2606 4223
all 4224
* 752 5
s 4226
= 562 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 127
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
= 7 51
imp 4241 89
all 4242
imp 4243 89
imp 4244 873
all 4245
imp 4246 89
imp 4240 4247
imp 4248 89
imp 4249 89
imp 731 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 1080 2431
all 4259
imp 4260 89
imp 1076 4261
imp 4262 89
imp 4263 89
imp 731 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
= 5 113
imp 4272 4273
imp 4258 4274
all 4275
all 4276
ind 2606
= 562 718
imp 4279 89
all 4280
imp 4281 89
+ 723 127
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4282 4288
imp 4289 89
imp 1080 963
all 4291
imp 4292 89
imp 4290 4293
imp 4294 89
imp 4295 89
imp 731 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 1230 998
all 4305
all 4306
imp 4307 1250
imp 4308 89
imp 4309 89
imp 765 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 1041
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
= 112 8
imp 4324 89
imp 4323 4325
imp 4326 89
imp 4327 89
imp 4304 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
= 665 4227
imp 4336 89
all 4337
imp 4338 89
+ 4232 112
= 17 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4339 4345
imp 4346 89
imp 4244 2283
all 4348
imp 4349 89
imp 4347 4350
imp 4351 89
imp 4352 89
imp 731 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 1080 2030
all 4362
imp 4363 89
imp 4290 4364
imp 4365 89
imp 4366 89
imp 731 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 1230 2061
all 4376
all 4377
imp 4378 1250
imp 4379 89
imp 4380 89
imp 765 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 2192
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 1048
imp 4395 89
imp 4396 89
imp 4375 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4361 4405
imp 751 963
all 4407
imp 4408 89
imp 747 4409
imp 4410 89
imp 4411 89
imp 731 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 903 2734
all 4421
imp 4422 89
imp 899 4423
imp 4424 89
imp 4425 89
imp 731 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 982 1096
all 4435
all 4436
imp 4437 1018
imp 4438 89
imp 4439 89
imp 765 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 1122
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 1048
imp 4454 89
imp 4455 89
imp 4434 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4420 4464
all 4465
imp 821 2014
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 862
imp 4472 89
imp 4473 89
imp 469 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 751 4482
all 4483
imp 4484 89
imp 747 4485
imp 4486 89
imp 4487 89
imp 731 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 934 2763
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 862
imp 4502 89
imp 4503 89
imp 469 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 903 4512
all 4513
imp 4514 89
imp 899 4515
imp 4516 89
imp 4517 89
imp 731 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 1029 838
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 1048
imp 4532 89
imp 4533 89
imp 4526 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4496 4542
all 4543
all 4544
spec 1063 112 2652
spec 4545 17 4546
spec 4466 0 4547
spec 4406 5 4548
mp 4258 4549 2652
+ 127 5
= 17 4551
+ 364 17
= 112 4553
+ 512 112
= 1 4555
= 1 127
refl 112
law 4558
subst 4557 112 8 2652 4559
= 13 4555
imp 1076 4364
imp 4562 89
imp 4563 89
imp 731 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 191
imp 1110 2718
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 862
imp 4579 89
imp 4580 89
imp 469 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 1080 4589
all 4590
imp 4591 89
imp 1076 4592
imp 4593 89
imp 4594 89
imp 731 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 191
all 4604
spec 1155 364 2652
spec 4605 127 4606
spec 4573 5 4607
mp 4304 4608 2652
subst 1323 5 0 4609 3698
= 2 4555
= 1 5
= 1 512
imp 4394 4613
imp 1305 1122
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
= 1 519
imp 4619 4620
all 4621
spec 1326 364 2652
spec 4622 127 4623
spec 4614 1 4624
mp 4323 4625 2652
refl 1
law 4627
subst 4612 1 364 4626 4628
+ 0 512
= 4630 1945
= 1955 718
imp 4632 89
all 4633
imp 4634 89
+ 723 364
= 17 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4635 4641
imp 4642 89
imp 1080 2475
all 4644
imp 4645 89
imp 4643 4646
imp 4647 89
imp 4648 89
imp 731 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 1824 1988
all 4658
all 4659
imp 4660 1844
imp 4661 89
imp 4662 89
imp 765 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 2014
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 862
imp 4677 89
imp 4678 89
imp 469 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 1080 4687
all 4688
imp 4689 89
imp 1076 4690
imp 4691 89
imp 4692 89
imp 731 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 191
imp 2367 2718
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 862
imp 4708 89
imp 4709 89
imp 469 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 1080 4718
all 4719
imp 4720 89
imp 1076 4721
imp 4722 89
imp 4723 89
imp 731 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 191
all 4733
spec 2400 364 2652
spec 4734 127 4735
spec 4702 17 4736
mp 4657 4737 2652
refl 17
law 4739
subst 1678 17 0 4738 4740
= 4630 1
= 1 4118
refl 4116
law 4744
subst 4743 4116 364 4122 4745
spec 3 364 2652
subst 4742 364 4116 4746 4747
subst 4631 0 17 4741 4748
subst 4611 364 1 4629 4749
subst 4561 0 5 4610 4750
subst 4556 8 112 4560 4751
intro 4752
mp 4324 2652 2652
intro 4754
intro 4755
mp 4326 2652 4756
intro 4757
dne 4758
mp 4324 4753 4759
intro 4760
mp 4323 2652 2652
intro 4762
intro 4763
mp 4326 2652 4764
intro 4765
dne 4766
mp 4323 4761 4767
intro 4768
mp 4327 2652 2652
intro 4770
intro 4771
mp 4329 2652 4772
intro 4773
dne 4774
mp 4327 4769 4775
intro 4776
mp 4304 2652 2652
intro 4778
intro 4779
mp 4329 2652 4780
intro 4781
dne 4782
mp 4304 4777 4783
intro 4784
mp 4330 4785 2652
mp 4554 2652 4786
intro 4787
gen 4788
mp 4332 2652 4789
intro 4790
dne 4791
mp 4552 2652 4792
intro 4793
gen 4794
mp 4335 4550 4795
intro 4796
dne 4797
intro 4798
intro 4799
gen 4800
gen 4801
mp 4277 4278 4802
imp 3182 2030
all 4804
imp 4805 89
imp 3178 4806
imp 4807 89
imp 4808 89
imp 731 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 169 3342
imp 4818 89
all 4819
imp 4820 89
imp 4821 2061
all 4822
all 4823
= 665 3199
imp 4825 89
all 4826
imp 4827 89
+ 3204 112
= 17 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4828 4834
imp 4835 89
imp 4836 89
imp 4824 4837
imp 4838 89
imp 4839 89
imp 765 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 2192
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 4325
imp 4854 89
imp 4855 89
imp 4817 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
s 1828
* 4864 5
s 4865
= 665 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 112
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
= 7 2498
imp 4880 89
all 4881
imp 4882 89
imp 4883 963
all 4884
imp 4885 89
imp 4879 4886
imp 4887 89
imp 4888 89
imp 731 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
= 562 3199
imp 4898 89
all 4899
imp 4900 89
+ 3204 127
= 17 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4901 4907
imp 4908 89
imp 3216 2734
all 4910
imp 4911 89
imp 4909 4912
imp 4913 89
imp 4914 89
imp 731 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
s 2045
= 169 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 1096
all 4929
all 4930
= 665 3328
imp 4932 89
all 4933
imp 4934 89
+ 3333 112
= 17 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
imp 4943 89
imp 4931 4944
imp 4945 89
imp 4946 89
imp 765 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 1122
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 1048
imp 4961 89
imp 4962 89
imp 4923 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4897 4971
imp 751 2030
all 4973
imp 4974 89
imp 747 4975
imp 4976 89
imp 4977 89
imp 731 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 903 3263
all 4987
imp 4988 89
imp 899 4989
imp 4990 89
imp 4991 89
imp 731 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 982 790
all 5001
all 5002
imp 5003 1018
imp 5004 89
imp 5005 89
imp 765 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 838
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 1048
imp 5020 89
imp 5021 89
imp 5000 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 4986 5030
all 5031
imp 821 2718
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 862
imp 5038 89
imp 5039 89
imp 469 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 751 5048
all 5049
imp 5050 89
imp 747 5051
imp 5052 89
imp 5053 89
imp 731 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 934 3389
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 862
imp 5068 89
imp 5069 89
imp 469 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 903 5078
all 5079
imp 5080 89
imp 899 5081
imp 5082 89
imp 5083 89
imp 731 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 1029 2267
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 1048
imp 5098 89
imp 5099 89
imp 5092 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5062 5108
all 5109
all 5110
spec 1063 127 2652
spec 5111 112 5112
spec 5032 168 5113
spec 4972 5 5114
mp 4205 5115 2652
= 17 475
+ 512 17
= 112 5118
= 562 3421
imp 5120 89
all 5121
imp 5122 89
+ 3426 127
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 3438 3307
all 5132
imp 5133 89
imp 5131 5134
imp 5135 89
imp 5136 89
imp 731 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
s 935
= 169 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 790
all 5151
all 5152
s 3342
* 5154 5
s 5155
= 665 5156
imp 5157 89
all 5158
imp 5159 89
* 1 5156
+ 5161 112
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5160 5167
imp 5168 89
imp 5169 89
imp 5153 5170
imp 5171 89
imp 5172 89
imp 765 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 838
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
= 127 8
imp 5187 89
imp 5186 5188
imp 5189 89
imp 5190 89
imp 5145 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
= 1955 2500
imp 5199 89
all 5200
imp 5201 89
+ 2505 364
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 3182 4687
all 5211
imp 5212 89
imp 5210 5213
imp 5214 89
imp 5215 89
imp 731 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 3216 3152
all 5225
imp 5226 89
imp 4836 5227
imp 5228 89
imp 5229 89
imp 731 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
= 562 3853
imp 5239 89
all 5240
imp 5241 89
+ 3858 127
= 17 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5242 5248
imp 5249 89
= 7 2045
imp 5251 89
all 5252
imp 5253 89
imp 5254 3468
all 5255
imp 5256 89
imp 5250 5257
imp 5258 89
imp 5259 89
imp 731 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
s 770
= 169 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 2241
all 5274
all 5275
s 4924
* 5277 5
s 5278
= 665 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 112
= 17 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5292 89
imp 5276 5293
imp 5294 89
imp 5295 89
imp 765 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 2267
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 1048
imp 5310 89
imp 5311 89
imp 5268 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5238 5320
imp 751 3307
all 5322
imp 5323 89
imp 747 5324
imp 5325 89
imp 5326 89
imp 731 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 903 3590
all 5336
imp 5337 89
imp 899 5338
imp 5339 89
imp 5340 89
imp 731 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 2494 920
all 5350
all 5351
imp 5352 2514
imp 5353 89
imp 5354 89
imp 765 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 947
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 1048
imp 5369 89
imp 5370 89
imp 5349 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5335 5379
all 5380
imp 2415 3389
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 862
imp 5387 89
imp 5388 89
imp 469 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 751 5397
all 5398
imp 5399 89
imp 747 5400
imp 5401 89
imp 5402 89
imp 731 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 2459 3622
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 862
imp 5417 89
imp 5418 89
imp 469 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 903 5427
all 5428
imp 5429 89
imp 899 5430
imp 5431 89
imp 5432 89
imp 731 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 2525 2014
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 1048
imp 5447 89
imp 5448 89
imp 5441 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5411 5457
all 5458
all 5459
spec 2545 512 2652
spec 5460 364 5461
spec 5381 127 5462
spec 5321 17 5463
mp 5224 5464 2652
= 127 3104
= 364 3106
+ 978 364
= 1 5468
+ 112 17
refl 364
law 5471
subst 4613 364 5470 2652 5472
= 2298 3483
= 1 364
refl 127
law 5476
subst 5475 127 8 2652 5477
+ 1 112
+ 978 18
= 5479 5480
+ 690 5
= 3110 3328
imp 5483 89
all 5484
imp 5485 89
+ 3333 512
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 3346 3263
all 5495
imp 5496 89
imp 5494 5497
imp 5498 89
imp 5499 89
imp 731 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
+ 1002 1
= 5509 5156
imp 5510 89
all 5511
imp 5512 89
+ 5161 519
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
= 7 4924
imp 5522 89
all 5523
imp 5524 89
imp 5525 3405
all 5526
imp 5527 89
imp 5521 5528
imp 5529 89
imp 5530 89
imp 731 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 3866 5257
imp 5540 89
imp 5541 89
imp 731 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
= 127 3483
imp 5550 5551
imp 5539 5552
= 562 5279
imp 5554 89
all 5555
imp 5556 89
+ 5284 127
= 17 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5557 5563
imp 5564 89
= 7 5146
imp 5566 89
all 5567
imp 5568 89
imp 5569 3546
all 5570
imp 5571 89
imp 5565 5572
imp 5573 89
imp 5574 89
imp 731 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
* 4924 5
s 5584
= 665 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 112
= 17 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
= 7 935
imp 5599 89
all 5600
imp 5601 89
imp 5602 3590
all 5603
imp 5604 89
imp 5598 5605
imp 5606 89
imp 5607 89
imp 731 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 3606
imp 5583 5617
all 5618
spec 5619 112 2652
spec 5553 5 5620
mp 5508 5621 2652
mp 5145 5622 2652
subst 4557 112 5482 5623 4559
+ 978 17
+ 5625 1
= 5626 5480
imp 191 2144
* 5 127
+ 5629 1
= 5630 826
imp 5631 89
imp 379 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 229 5637
imp 5638 89
imp 5628 5639
imp 5640 89
imp 5641 89
imp 5181 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 191 1950
+ 1328 1
= 5649 2045
imp 5650 89
imp 379 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 229 5656
imp 5657 89
imp 5648 5658
imp 5659 89
imp 5660 89
imp 5304 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
= 112 1
imp 5309 5667
imp 5666 5668
s 2225
= 169 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 920
all 5675
all 5676
s 5146
* 5678 5
s 5679
= 665 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 112
= 17 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
imp 5693 89
imp 5677 5694
imp 5695 89
imp 5696 89
imp 765 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
= 1636 935
imp 5706 89
imp 379 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 229 5712
imp 5713 89
imp 1634 5714
imp 5715 89
imp 5716 89
imp 5705 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5705 947
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 104
imp 5722 5728
all 5729
= 1636 770
imp 5731 89
imp 379 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 229 5737
imp 5738 89
imp 1634 5739
imp 5740 89
imp 5741 89
imp 2002 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 2019 104
imp 5747 5748
all 5749
all 5750
= 1636 2225
imp 5752 89
imp 379 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 229 5758
imp 5759 89
imp 1634 5760
imp 5761 89
imp 5762 89
imp 1633 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 1633 2718
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 104
imp 5768 5774
all 5775
all 5776
all 5777
spec 1676 690 2652
spec 5778 519 5779
spec 5751 794 5780
spec 5730 17 5781
spec 5669 1 5782
mp 5647 5783 2652
mp 5186 5784 2652
subst 1678 17 1 5785 4740
+ 5625 5
= 5787 1
+ 5 690
+ 1 5789
+ 690 8
= 1 5480
= 5480 1
+ 690 13
+ 5 17
+ 978 5795
= 5796 1
+ 1 5482
+ 5 5625
= 5799 8
+ 1 978
= 3483 5801
spec 15 690 2652
spec 5802 5 5803
refl 5798
law 5805
subst 5800 5482 5789 5804 5806
+ 978 8
+ 5 3483
= 5808 5809
+ 826 8
+ 5 3605
= 5811 5812
all 5813
spec 34 690 2652
spec 5814 1 5815
spec 5810 5 5816
subst 5797 5798 5790 5807 5817
= 5480 3483
= 25 42
spec 15 5 2652
spec 5820 1 5821
refl 5791
law 5823
subst 5819 8 13 5822 5824
subst 5793 5794 5790 5818 5825
subst 5792 5791 5790 5826 5824
+ 5789 1
+ 17 978
+ 5829 5
= 5830 1
+ 5 3732
+ 112 8
+ 5 113
= 5833 5834
all 5835
spec 34 5 2652
spec 5836 1 5837
spec 32 690 5838
+ 5 3322
+ 17 3021
= 5841 25
spec 5802 1 5803
refl 5840
law 5844
subst 5842 3322 3732 5843 5845
+ 5829 1
+ 17 3483
= 5847 5848
= 159 5833
all 5850
spec 23 5 2652
spec 5851 690 5852
spec 5849 1 5853
subst 5831 5840 5832 5846 5854
subst 5831 5832 5790 5839 5855
= 5787 13
+ 5482 1
refl 5858
law 5859
subst 5857 5482 5789 5804 5860
subst 5788 5828 5790 5856 5861
subst 5788 5790 5791 5827 5862
subst 5627 1 17 5786 5863
subst 5481 5482 112 5624 5864
subst 5474 8 127 5478 5865
subst 5469 5470 364 5473 5866
intro 5867
mp 5187 2652 2652
intro 5869
intro 5870
mp 5189 2652 5871
intro 5872
dne 5873
mp 5187 5868 5874
intro 5875
mp 5186 2652 2652
intro 5877
intro 5878
mp 5189 2652 5879
intro 5880
dne 5881
mp 5186 5876 5882
intro 5883
mp 5190 2652 2652
intro 5885
intro 5886
mp 5192 2652 5887
intro 5888
dne 5889
mp 5190 5884 5890
intro 5891
mp 5145 2652 2652
intro 5893
intro 5894
mp 5192 2652 5895
intro 5896
dne 5897
mp 5145 5892 5898
intro 5899
mp 5193 5900 2652
mp 5467 2652 5901
intro 5902
gen 5903
mp 5195 2652 5904
intro 5905
dne 5906
mp 5466 2652 5907
intro 5908
gen 5909
mp 5198 5465 5910
intro 5911
dne 5912
intro 5913
mp 4854 2652 4756
intro 5915
dne 5916
mp 4324 5914 5917
intro 5918
mp 4853 2652 2652
intro 5920
intro 5921
mp 4854 2652 5922
intro 5923
dne 5924
mp 4853 5919 5925
intro 5926
mp 4855 2652 2652
intro 5928
intro 5929
mp 4857 2652 5930
intro 5931
dne 5932
mp 4855 5927 5933
intro 5934
mp 4817 2652 2652
intro 5936
intro 5937
mp 4857 2652 5938
intro 5939
dne 5940
mp 4817 5935 5941
intro 5942
mp 4858 5943 2652
mp 5119 2652 5944
intro 5945
gen 5946
mp 4860 2652 5947
intro 5948
dne 5949
mp 5117 2652 5950
intro 5951
gen 5952
mp 4863 5116 5953
intro 5954
dne 5955
intro 5956
intro 5957
gen 5958
gen 5959
intro 5960
gen 5961
mp 4225 4803 5962
gen 5963
gen 5964
mp 2609 4171 5965
intro 5966
= 562 1004
imp 5968 89
all 5969
imp 5970 89
+ 1009 127
= 17 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5971 5977
imp 5978 89
imp 2910 4687
all 5980
imp 5981 89
imp 5979 5982
imp 5983 89
imp 5984 89
imp 731 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 4856
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
= 562 2809
imp 6002 89
all 6003
imp 6004 89
+ 2814 127
= 17 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6005 6011
imp 6012 89
imp 2946 3152
all 6014
imp 6015 89
imp 6013 6016
imp 6017 89
imp 6018 89
imp 731 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 4960 5188
imp 6028 89
imp 6029 89
imp 6027 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
* 794 112
s 6039
= 169 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 17
= 127 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
* 1828 112
s 6054
= 845 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 18
= 127 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
imp 6068 89
imp 4960 6069
imp 6070 89
imp 6071 89
imp 6053 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
= 562 561
imp 6080 89
all 6081
imp 6082 89
spec 2432 112 2652
spec 92 283 2652
mp 6083 6084 6085
= 364 8
imp 6087 89
imp 5186 6088
imp 6089 89
imp 6090 89
imp 5145 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
= 512 8
imp 6100 89
imp 5309 6101
imp 6102 89
imp 6103 89
imp 5268 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
= 1955 3421
imp 6113 89
all 6114
imp 6115 89
+ 3426 364
= 17 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6116 6122
imp 6123 89
imp 6124 5134
imp 6125 89
imp 6126 89
imp 731 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
= 364 25
imp 6136 89
imp 5186 6137
imp 6138 89
imp 6139 89
imp 6135 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
spec 6110 5 2652
spec 6143 1 2652
= 364 724
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 722 6152
imp 6153 89
= 364 1010
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 1008 6159
imp 6160 89
= 690 462
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 460 6166
imp 6167 89
= 690 854
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 852 6173
imp 6174 89
imp 6175 89
imp 4676 6176
imp 6177 89
imp 6178 89
imp 6168 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 2910 6187
all 6188
imp 6189 89
imp 6161 6190
imp 6191 89
imp 6192 89
imp 6154 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
spec 6025 112 2652
* 51 112
s 6200
= 216 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 0
= 127 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
* 283 512
s 6215
= 169 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 17
= 519 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
* 846 512
s 6230
= 845 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 18
= 519 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
imp 6244 89
imp 2464 6245
imp 6246 89
imp 6247 89
imp 6229 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 903 6256
all 6257
imp 6258 89
imp 6053 6259
imp 6260 89
imp 6261 89
imp 6214 6262
imp 6263 89
spec 6196 17 2652
mp 6214 2652 2652
mp 6053 2652 2652
* 283 519
s 6268
= 169 6269
imp 6270 89
all 6271
imp 6272 89
* 1 6269
+ 6274 17
= 690 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6273 6280
imp 6281 89
* 846 519
s 6283
= 845 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 18
= 690 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
imp 6297 89
imp 4676 6298
imp 6299 89
imp 6300 89
imp 6282 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 3182 6309
spec 6310 1 2652
+ 519 1
= 6312 1002
imp 6313 89
all 6314
imp 6315 89
= 3322 5
imp 6317 89
all 6318
imp 6319 89
imp 6320 186
imp 769 6321
= 665 17
imp 6323 89
all 6324
imp 6325 89
= 665 5
imp 6327 89
all 6328
imp 6329 89
imp 108 6330
imp 6326 6331
all 6332
spec 125 193 2652
spec 6333 512 6334
spec 6322 794 6335
mp 903 6336 2652
spec 102 512 2652
mp 6316 6337 6338
mp 1971 6311 6339
intro 6340
gen 6341
mp 6258 6267 6342
intro 6343
mp 6261 6266 6344
intro 6345
mp 6264 6265 6346
intro 6347
mp 6198 6199 6348
intro 6349
mp 6027 2652 6350
mp 4960 2652 2652
= 1955 6055
imp 6353 89
all 6354
imp 6355 89
+ 6060 364
= 127 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
* 2498 127
s 6365
= 3110 6366
imp 6367 89
all 6368
imp 6369 89
* 1 6366
+ 6371 512
= 364 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 6370 6377
imp 6378 89
= 7 6366
imp 6380 89
all 6381
imp 6382 89
+ 6371 5
= 364 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6383 6389
imp 6390 89
= 364 1
imp 6391 6392
imp 6379 6393
* 3197 364
s 6395
= 169 6396
imp 6397 89
all 6398
imp 6399 89
* 1 6396
+ 6401 17
= 512 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6400 6407
imp 6408 89
= 7 6396
imp 6410 89
all 6411
imp 6412 89
+ 6401 5
= 512 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 104
imp 6409 6422
all 6423
= 7 6216
imp 6425 89
all 6426
imp 6427 89
+ 6221 5
= 519 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 6436 104
imp 6229 6437
all 6438
all 6439
= 690 617
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 616 6445
imp 6446 89
imp 6447 104
imp 6168 6448
all 6449
all 6450
all 6451
spec 630 112 2652
spec 6452 17 6453
spec 6440 563 6454
spec 6424 127 6455
spec 6394 8 6456
mp 6364 6457 2652
mp 6068 6458 2652
mp 5187 6352 6459
intro 6460
mp 6029 6351 6461
intro 6462
mp 6032 6147 6463
intro 6464
mp 6145 6146 6465
intro 6466
intro 6467
mp 6068 2652 2652
intro 6469
intro 6470
mp 6070 2652 6471
intro 6472
dne 6473
mp 6068 6468 6474
intro 6475
intro 6352
intro 6477
mp 6070 2652 6478
intro 6479
dne 6480
mp 4960 6476 6481
intro 6482
mp 6071 2652 2652
intro 6484
intro 6485
mp 6073 2652 6486
intro 6487
dne 6488
mp 6071 6483 6489
intro 6490
intro 6267
intro 6492
mp 6073 2652 6493
intro 6494
dne 6495
mp 6053 6491 6496
intro 6497
mp 6074 6498 2652
mp 6112 2652 6499
intro 6500
gen 6501
mp 6076 2652 6502
intro 6503
dne 6504
mp 6099 2652 6505
intro 6506
gen 6507
mp 6079 6086 6508
intro 6509
dne 6510
intro 6511
mp 2433 2652 2652
intro 6513
intro 6514
mp 2435 2652 6515
intro 6516
dne 6517
mp 2433 6512 6518
intro 6519
mp 747 2652 2652
intro 6521
intro 6522
mp 2435 2652 6523
intro 6524
dne 6525
mp 747 6520 6526
intro 6527
mp 2436 2652 2652
intro 6529
intro 6530
mp 2438 2652 6531
intro 6532
dne 6533
mp 2436 6528 6534
intro 6535
mp 731 2652 2652
intro 6537
intro 6538
mp 2438 2652 6539
intro 6540
dne 6541
mp 731 6536 6542
intro 6543
mp 2439 6544 2652
mp 6038 2652 6545
intro 6546
gen 6547
mp 2441 2652 6548
intro 6549
dne 6550
mp 6001 2652 6551
intro 6552
gen 6553
mp 2444 2652 6554
intro 6555
dne 6556
intro 6557
gen 6558
gen 6559
gen 6560
gen 6561
mp 2546 5967 6562
intro 6563
* 51 17
s 6565
= 562 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 127
= 112 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
= 7 6566
imp 6580 89
all 6581
imp 6582 89
+ 6571 5
= 112 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6583 6589
imp 6590 89
imp 6591 5667
imp 6579 6592
= 169 6201
imp 6594 89
all 6595
imp 6596 89
+ 6206 17
= 127 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
= 7 6201
imp 6606 89
all 6607
imp 6608 89
+ 6206 5
= 127 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 6609 6615
imp 6616 89
imp 6617 104
imp 6605 6618
all 6619
= 512 462
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 460 6625
imp 6626 89
= 512 617
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 616 6632
imp 6633 89
imp 6634 104
imp 6627 6635
all 6636
all 6637
all 6638
spec 630 5 2652
spec 6639 1 6640
spec 628 0 6641
spec 6620 17 6642
spec 6593 0 6643
mp 1076 6644 2652
mp 731 6645 2652
intro 6646
mp 2385 2652 2652
intro 6648
intro 6649
mp 2387 2652 6650
intro 6651
dne 6652
mp 2385 6647 6653
intro 6654
mp 1076 2652 2652
intro 6656
intro 6657
mp 2387 2652 6658
intro 6659
dne 6660
mp 1076 6655 6661
intro 6662
mp 2388 2652 2652
intro 6664
intro 6665
mp 2390 2652 6666
intro 6667
dne 6668
mp 2388 6663 6669
intro 6670
mp 2390 2652 6539
intro 6672
dne 6673
mp 731 6671 6674
intro 6675
mp 2391 6676 2652
mp 1190 2652 6677
intro 6678
gen 6679
mp 2393 2652 6680
intro 6681
dne 6682
mp 822 2652 6683
intro 6684
gen 6685
mp 2396 2652 6686
intro 6687
dne 6688
intro 6689
gen 6690
gen 6691
gen 6692
mp 2401 6564 6693
intro 6694
imp 887 89
all 6696
imp 6697 89
imp 2350 6698
all 6699
imp 1152 89
all 6701
imp 6702 89
ind 2350
spec 6701 0 2652
imp 2180 1122
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 862
imp 6711 89
imp 6712 89
imp 469 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 1080 6721
all 6722
imp 6723 89
imp 731 6724
imp 6725 89
imp 6726 89
imp 731 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
spec 2223 5 2652
spec 6735 1 6736
mp 2222 6705 6737
intro 6738
mp 6703 6704 6739
imp 1800 2315
imp 6741 89
imp 6742 89
imp 731 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 1670 89
all 6755
imp 1480 998
all 6757
all 6758
imp 6759 1515
imp 6760 89
imp 6761 89
imp 765 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 1041
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 1526 2192
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
all 6786
spec 1548 112 2652
spec 6787 17 6788
spec 6778 5 6789
imp 1971 963
all 6791
imp 6792 89
imp 1843 6793
imp 6794 89
imp 6795 89
imp 731 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
spec 6805 8 2652
= 1955 796
imp 6809 89
all 6810
imp 6811 89
+ 801 364
= 17 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6812 6818
imp 6819 89
imp 6820 966
imp 6821 89
imp 6822 89
imp 731 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
+ 364 112
s 6832
+ 6833 1
= 6834 1830
imp 6835 89
all 6836
imp 6837 89
+ 1835 6832
= 17 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6838 6844
imp 6845 89
imp 6846 6793
imp 6847 89
imp 6848 89
imp 731 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 1046 6857
imp 6831 6858
imp 2910 2030
all 6860
imp 6861 89
imp 5979 6862
imp 6863 89
imp 6864 89
imp 731 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 2804 2061
all 6874
all 6875
imp 6876 2823
imp 6877 89
imp 6878 89
imp 765 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 2192
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
= 2300 2500
imp 6893 89
all 6894
imp 6895 89
+ 2505 2298
= 17 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6896 6902
imp 6903 89
imp 6904 4806
imp 6905 89
imp 6906 89
imp 731 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6892 6915
imp 6873 6916
all 6917
imp 2129 2734
all 6919
imp 6920 89
imp 1585 6921
imp 6922 89
imp 6923 89
imp 731 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 1888 2734
all 6933
imp 6934 89
imp 2312 6935
imp 6936 89
imp 6937 89
imp 731 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 1127 6946
imp 6932 6947
all 6948
all 6949
imp 2255 2763
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 862
imp 6956 89
imp 6957 89
imp 469 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 2129 6966
all 6967
imp 6968 89
imp 1585 6969
imp 6970 89
imp 6971 89
imp 731 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 1633 838
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 1888 6966
all 6986
imp 6987 89
imp 2312 6988
imp 6989 89
imp 6990 89
imp 731 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6985 6999
imp 6980 7000
all 7001
all 7002
all 7003
spec 2332 127 2652
spec 7004 112 7005
spec 6950 17 7006
spec 6918 5 7007
spec 6859 1 7008
mp 2297 7009 2652
mp 1670 7010 2652
mp 2326 6808 7011
intro 7012
mp 6807 2652 7013
intro 7014
gen 7015
mp 6756 6790 7016
intro 7017
dne 7018
mp 6754 2652 7019
intro 7020
gen 7021
mp 2349 2652 7022
intro 7023
dne 7024
intro 7025
gen 7026
mp 6700 6740 7027
gen 7028
gen 7029
mp 2353 6695 7030
intro 7031
+ 364 127
s 7033
+ 7034 1
= 7035 1830
imp 7036 89
all 7037
imp 7038 89
+ 1835 7033
= 17 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7039 7045
imp 7046 89
imp 7047 6793
imp 7048 89
imp 7049 89
imp 731 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
+ 512 364
s 7059
+ 7060 1
= 7061 2500
imp 7062 89
all 7063
imp 7064 89
+ 2505 7059
= 17 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
imp 7073 4806
imp 7074 89
imp 7075 89
imp 731 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
= 7 381
imp 7085 89
all 7086
imp 7087 89
* 1 381
+ 7089 5
= 512 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
imp 7097 325
imp 2494 7098
all 7099
all 7100
imp 7101 89
imp 7073 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 528 325
imp 4821 7110
all 7111
all 7112
imp 7113 89
imp 4836 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
= 978 692
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 689 7127
imp 7128 89
imp 7129 325
imp 683 7130
all 7131
all 7132
imp 7133 89
imp 679 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
all 7142
all 7143
spec 715 5 2652
spec 7144 1 7145
spec 713 561 7146
spec 7122 5470 7147
+ 519 512
s 7149
+ 7150 1
= 7151 3199
imp 7152 89
all 7153
imp 7154 89
+ 3204 7149
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 4912
imp 7164 89
imp 7165 89
imp 731 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
+ 690 519
s 7175
+ 7176 1
= 7177 3328
imp 7178 89
all 7179
imp 7180 89
+ 3333 7175
= 17 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7181 7187
imp 7188 89
imp 7189 5497
imp 7190 89
imp 7191 89
imp 731 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
= 112 724
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 722 7205
imp 7206 89
= 112 7156
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7155 7212
imp 7213 89
= 512 854
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 852 7219
imp 7220 89
imp 7221 89
imp 2723 7222
imp 7223 89
imp 7224 89
imp 6627 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 3216 7233
all 7234
imp 7235 89
imp 7214 7236
imp 7237 89
imp 7238 89
imp 7207 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
spec 7198 5 2652
spec 7242 1 2652
= 216 1002
imp 7247 89
all 7248
imp 7249 89
= 216 1820
imp 7251 89
all 7252
imp 7253 89
* 51 127
s 7255
= 7 7256
imp 7257 89
all 7258
imp 7259 89
* 1 7256
+ 7261 5
= 364 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7260 7267
imp 7268 89
imp 7269 6591
imp 7254 7270
spec 7100 0 2652
spec 7271 0 7272
spec 220 512 2652
mp 7250 7273 7274
mp 6214 7275 2652
mp 731 2652 7276
mp 7073 2652 2652
imp 4620 89
imp 2019 6245
imp 7280 89
imp 7281 89
imp 6229 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 2723 6298
imp 7290 89
imp 7291 89
imp 6282 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 2946 7300
spec 7301 1 2652
mp 2910 7302 2652
* 561 364
s 7304
= 169 7305
imp 7306 89
all 7307
imp 7308 89
* 1 7305
+ 7310 17
= 512 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7309 7316
imp 7317 89
imp 982 2692
all 7319
all 7320
imp 7321 1018
imp 7322 89
imp 7323 89
imp 765 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 2718
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
* 732 364
s 7338
= 845 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 18
= 512 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
imp 7352 89
imp 7337 7353
imp 7354 89
imp 7355 89
imp 7318 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
* 563 512
s 7365
= 169 7366
imp 7367 89
all 7368
imp 7369 89
* 1 7366
+ 7371 17
= 519 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7370 7377
imp 7378 89
imp 2804 3233
all 7380
all 7381
imp 7382 2823
imp 7383 89
imp 7384 89
imp 765 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 2763
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
* 1785 512
s 7399
= 845 7400
imp 7401 89
all 7402
imp 7403 89
* 1 7400
+ 7405 18
= 519 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 7404 7411
imp 7412 89
imp 7413 89
imp 7398 7414
imp 7415 89
imp 7416 89
imp 7379 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
= 665 7305
imp 7426 89
all 7427
imp 7428 89
+ 7310 112
= 512 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7429 7435
imp 7436 89
s 135
+ 7438 1
= 7439 7339
imp 7440 89
all 7441
imp 7442 89
+ 7344 135
= 512 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
imp 7451 89
imp 7337 7452
imp 7453 89
imp 7454 89
imp 7437 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
spec 7423 5 2652
spec 7458 1 2652
= 665 3342
imp 7463 89
all 7464
imp 7465 89
= 562 4924
imp 7467 89
all 7468
imp 7469 89
* 561 519
s 7471
= 7 7472
imp 7473 89
all 7474
imp 7475 89
* 1 7472
+ 7477 5
= 690 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 7476 7483
imp 7484 89
= 7 7305
imp 7486 89
all 7487
imp 7488 89
+ 7310 5
= 512 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 7485 7497
imp 7470 7498
imp 5150 1375
all 7500
spec 7501 17 2652
spec 7499 5 7502
mp 7466 7503 2652
mp 6229 7504 2652
mp 469 2652 7505
mp 2019 2652 2652
+ 846 1
= 7508 3342
imp 7509 89
all 7510
imp 7511 89
+ 732 1
= 7513 4924
imp 7514 89
all 7515
imp 7516 89
* 732 519
s 7518
= 7 7519
imp 7520 89
all 7521
imp 7522 89
* 1 7519
+ 7524 5
= 690 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7523 7530
imp 7531 89
= 7 7339
imp 7533 89
all 7534
imp 7535 89
+ 7344 5
= 512 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 7532 7544
imp 7517 7545
spec 7501 168 2652
spec 7546 8 7547
= 665 826
imp 7549 89
all 7550
imp 7551 89
= 562 5
imp 7553 89
all 7554
imp 7555 89
= 7513 6
imp 7557 89
all 7558
imp 7559 89
imp 7556 7560
spec 175 168 2652
spec 7561 978 7562
mp 7552 7563 2652
mp 7512 7548 7564
mp 6244 7565 2652
mp 861 7507 7566
intro 7567
mp 2021 7506 7568
intro 7569
mp 2024 7462 7570
intro 7571
mp 7460 7461 7572
intro 7573
intro 7574
mp 6244 2652 2652
intro 7576
intro 7577
mp 7280 2652 7578
intro 7579
dne 7580
mp 6244 7575 7581
intro 7582
intro 7507
intro 7584
mp 7280 2652 7585
intro 7586
dne 7587
mp 2019 7583 7588
intro 7589
mp 7281 2652 2652
intro 7591
intro 7592
mp 7283 2652 7593
intro 7594
dne 7595
mp 7281 7590 7596
intro 7597
mp 6229 2652 2652
intro 7599
intro 7600
mp 7283 2652 7601
intro 7602
dne 7603
mp 6229 7598 7604
intro 7605
mp 7284 7606 2652
mp 7425 2652 7607
intro 7608
gen 7609
mp 7286 2652 7610
intro 7611
dne 7612
mp 7364 2652 7613
intro 7614
gen 7615
mp 7289 7303 7616
intro 7617
dne 7618
intro 7619
= 8 690
imp 7621 89
all 7622
imp 7623 89
spec 210 1 2652
spec 209 519 7625
spec 252 1 2652
spec 251 519 7627
mp 3182 7628 2652
mp 7624 7626 7629
mp 7279 7630 2652
mp 2910 7620 7631
mp 2030 2652 7632
intro 7633
= 169 384
imp 7635 89
all 7636
imp 7637 89
* 1 384
+ 7639 17
= 512 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
* 846 364
s 7648
= 845 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 18
= 512 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
imp 7662 89
imp 2723 7663
imp 7664 89
imp 7665 89
imp 7647 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
subst 4612 1 519 2652 4628
+ 1820 1
* 2490 112
s 7677
= 7676 7678
imp 7679 89
all 7680
imp 7681 89
* 1 7678
+ 7683 690
= 127 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
= 169 2225
imp 7692 89
all 7693
imp 7694 89
imp 7695 920
all 7696
all 7697
* 5146 5
s 7699
= 665 7700
imp 7701 89
all 7702
imp 7703 89
* 1 7700
+ 7705 112
= 17 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7704 7711
imp 7712 89
imp 7713 89
imp 7698 7714
imp 7715 89
imp 7716 89
imp 765 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 947
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
s 5482
+ 7731 1
* 3326 112
s 7733
= 7732 7734
imp 7735 89
all 7736
imp 7737 89
* 1 7734
+ 7739 5482
= 127 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7738 7745
imp 7746 89
imp 7747 89
imp 7730 7748
imp 7749 89
imp 7750 89
imp 7691 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
* 3342 127
s 7757
= 169 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 17
= 364 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
= 169 904
imp 7772 89
all 7773
imp 7774 89
imp 7775 1988
all 7776
all 7777
* 5269 5
s 7779
= 665 7780
imp 7781 89
all 7782
imp 7783 89
* 1 7780
+ 7785 112
= 17 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7784 7791
imp 7792 89
imp 7793 89
imp 7778 7794
imp 7795 89
imp 7796 89
imp 765 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 2014
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
* 5154 127
s 7811
= 845 7812
imp 7813 89
all 7814
imp 7815 89
* 1 7812
+ 7817 18
= 364 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7816 7823
imp 7824 89
imp 7825 89
imp 7810 7826
imp 7827 89
imp 7828 89
imp 7771 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
spec 7835 512 2652
* 1820 17
s 7837
= 5509 7838
imp 7839 89
all 7840
imp 7841 89
* 1 7838
+ 7843 519
= 112 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 7842 7849
imp 7850 89
= 169 770
imp 7852 89
all 7853
imp 7854 89
imp 7855 2241
all 7856
all 7857
imp 5598 89
imp 7858 7859
imp 7860 89
imp 7861 89
imp 765 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 191 2905
+ 1276 1
= 7872 2045
imp 7873 89
imp 379 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 229 7879
imp 7880 89
imp 7871 7881
imp 7882 89
imp 7883 89
imp 7870 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
* 3197 17
s 7890
= 7151 7891
imp 7892 89
all 7893
imp 7894 89
* 1 7891
+ 7896 7149
= 112 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7895 7902
imp 7903 89
imp 7904 89
imp 7889 7905
imp 7906 89
imp 7907 89
imp 7851 7908
imp 7909 89
spec 7754 364 2652
* 1820 127
s 7912
= 5509 7913
imp 7914 89
all 7915
imp 7916 89
* 1 7913
+ 7918 519
= 364 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7917 7924
imp 7925 89
= 7676 1820
imp 7927 89
all 7928
imp 7929 89
+ 2490 1
= 7931 2490
imp 7932 89
all 7933
imp 7934 89
* 2490 364
s 7936
= 7 7937
imp 7938 89
all 7939
imp 7940 89
* 1 7937
+ 7942 5
= 512 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7941 7948
imp 7949 89
= 7 7678
imp 7951 89
all 7952
imp 7953 89
+ 7683 5
= 127 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7954 7960
imp 7961 89
imp 7950 7962
imp 7935 7963
imp 528 1389
imp 4821 7965
all 7966
spec 7967 519 2652
spec 7964 512 7968
spec 92 1002 2652
mp 7930 7969 7970
mp 7926 7971 2652
mp 7851 2652 7972
mp 7889 2652 2652
mp 7904 7974 2652
intro 7975
mp 7907 7973 7976
intro 7977
mp 7910 7911 7978
intro 7979
mp 7756 7836 7980
intro 7981
subst 7674 519 1 7675 7982
mp 2030 2652 7983
intro 7984
mp 7279 7634 7985
intro 7986
dne 7987
intro 7988
gen 7989
mp 4805 7278 7990
intro 7991
mp 7075 7277 7992
intro 7993
mp 7078 7246 7994
intro 7995
mp 7244 7245 7996
intro 7997
intro 7998
mp 7101 2652 2652
intro 8000
intro 8001
mp 7103 2652 8002
intro 8003
dne 8004
mp 7101 7999 8005
intro 8006
intro 7278
intro 8008
mp 7103 2652 8009
intro 8010
dne 8011
mp 7073 8007 8012
intro 8013
mp 7104 8014 2652
mp 7200 2652 8015
intro 8016
gen 8017
mp 7106 2652 8018
intro 8019
dne 8020
mp 7174 2652 8021
intro 8022
gen 8023
mp 7109 7148 8024
intro 8025
dne 8026
intro 8027
mp 2285 2652 2652
intro 8029
intro 8030
mp 2287 2652 8031
intro 8032
dne 8033
mp 2285 8028 8034
intro 8035
mp 1585 2652 2652
intro 8037
intro 8038
mp 2287 2652 8039
intro 8040
dne 8041
mp 1585 8036 8042
intro 8043
mp 2288 2652 2652
intro 8045
intro 8046
mp 2290 2652 8047
intro 8048
dne 8049
mp 2288 8044 8050
intro 8051
mp 2290 2652 6539
intro 8053
dne 8054
mp 731 8052 8055
intro 8056
mp 2291 8057 2652
mp 7084 2652 8058
intro 8059
gen 8060
mp 2293 2652 8061
intro 8062
dne 8063
mp 7058 2652 8064
intro 8065
gen 8066
mp 2296 2652 8067
intro 8068
dne 8069
intro 8070
intro 8071
gen 8072
gen 8073
gen 8074
gen 8075
gen 8076
mp 2333 7032 8077
intro 8078
= 0 724
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 722 8084
imp 8085 89
= 0 462
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 460 8091
imp 8092 89
= 0 854
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 852 8098
imp 8099 89
imp 8100 89
imp 1921 8101
imp 8102 89
imp 8103 89
imp 8093 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 1080 8112
all 8113
imp 8114 89
imp 8086 8115
imp 8116 89
imp 8117 89
imp 8086 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
spec 2220 0 2652
* 51 0
s 8125
= 216 8126
imp 8127 89
all 8128
imp 8129 89
* 1 8126
+ 8131 0
= 0 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
* 283 0
s 8140
= 169 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 17
= 0 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
* 846 0
s 8155
= 845 8156
imp 8157 89
all 8158
imp 8159 89
* 1 8156
+ 8161 18
= 0 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8160 8167
imp 8168 89
imp 8169 89
imp 1670 8170
imp 8171 89
imp 8172 89
imp 8154 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 1080 8181
all 8182
imp 8183 89
imp 8139 8184
imp 8185 89
imp 8186 89
imp 8139 8187
imp 8188 89
spec 8121 0 2652
spec 220 8125 2652
mp 8130 2652 8191
* 0 8126
+ 8193 0
= 0 8194
spec 8134 0 2652
= 1 8194
= 8194 1
+ 0 0
add0 0
law 8200
+ 1 0
= 8194 8202
= 8193 1
* 0 51
spec 49 51 2652
= 8193 48
= 8126 193
mul0 51
law 8209
refl 8126
law 8211
subst 8208 8125 0 8210 8212
refl 8193
law 8214
subst 8207 8126 51 8213 8215
subst 8204 8205 0 8206 8216
refl 8194
law 8218
subst 8203 8193 0 8217 8219
subst 8198 8199 0 8201 8220
subst 8197 8194 0 8221 8219
mp 8195 8196 8222
intro 8223
mp 8136 8192 8224
intro 8225
mp 8139 2652 8226
spec 181 1 2652
imp 97 186
imp 1230 8229
spec 6333 0 6334
spec 8230 1 8231
mp 1080 8232 2652
spec 97 1 2652
mp 97 8233 8234
mp 180 8228 8235
intro 8236
dne 8237
intro 8238
gen 8239
mp 8183 8227 8240
intro 8241
mp 8186 8227 8242
intro 8243
mp 8189 8190 8244
intro 8245
mp 8123 8124 8246
intro 8247
gen 8248
gen 8249
mp 2224 8079 8250
intro 8251
imp 1902 2157
all 8253
all 8254
imp 2160 8255
all 8256
imp 1080 2283
all 8258
imp 8259 89
imp 4290 8260
imp 8261 89
imp 8262 89
imp 731 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
* 364 127
= 1209 8272
imp 8273 89
imp 1195 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 493 8279
imp 8280 89
imp 1208 8281
imp 8282 89
imp 8283 108
imp 8271 8284
all 8285
all 8286
ind 2160
imp 1076 4293
imp 8289 89
imp 8290 89
imp 731 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 191
imp 1110 2014
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 862
imp 8306 89
imp 8307 89
imp 469 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 1080 8316
all 8317
imp 8318 89
imp 1076 8319
imp 8320 89
imp 8321 89
imp 731 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 191
all 8331
spec 1155 127 2652
spec 8332 112 8333
spec 8300 5 8334
mp 8271 8335 2652
subst 1323 5 0 8336 3698
subst 204 0 5 8337 8234
intro 8338
intro 8339
gen 8340
gen 8341
mp 8287 8288 8342
imp 2075 2192
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 1480 1096
all 8351
all 8352
imp 8353 1515
imp 8354 89
imp 8355 89
imp 765 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 1122
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 1526 838
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
all 8380
spec 1548 364 2652
spec 8381 127 8382
spec 8372 17 8383
= 2110 2093
imp 8385 89
all 8386
imp 8387 89
imp 117 8388
imp 8388 117
imp 8390 89
imp 8389 8391
imp 1950 822
= 216 364
imp 8394 89
all 8395
imp 8396 89
* 364 17
+ 8398 1
= 8399 2093
imp 8400 89
imp 2129 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8397 8406
imp 8407 89
imp 8393 8408
imp 8409 89
= 2889 3743
imp 8411 89
imp 903 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 1941 8417
imp 8418 89
imp 2887 8419
imp 8420 89
* 512 5
+ 8422 1
= 8423 3743
imp 8424 89
all 8425
imp 8426 89
imp 264 8427
imp 8427 264
imp 8429 89
imp 8428 8430
imp 8431 89
imp 8421 8432
imp 1941 8433
imp 2905 822
* 519 17
+ 8436 1
= 8437 3753
imp 8438 89
imp 2910 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 2904 8444
imp 8445 89
imp 8435 8446
imp 8447 89
= 2925 3753
imp 8449 89
all 8450
imp 8451 89
imp 204 8452
imp 8452 204
imp 8454 89
imp 8453 8455
imp 8456 89
imp 8448 8457
imp 2904 8458
all 8459
= 1196 3886
imp 8461 89
imp 1195 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 493 8467
imp 8468 89
imp 1191 8469
imp 8470 89
= 1209 3886
imp 8472 89
all 8473
imp 8474 89
imp 204 8475
imp 8475 204
imp 8477 89
imp 8476 8478
imp 8479 89
imp 8471 8480
imp 493 8481
all 8482
all 8483
spec 1771 1924 2652
spec 8484 127 8485
spec 8460 5 8486
spec 8434 17 8487
mp 8397 8488 2652
mp 8410 8489 2652
mp 8390 2652 2652
intro 8491
intro 8492
mp 8392 8490 8493
intro 8494
dne 8495
+ 2109 5
+ 8497 1
= 8498 2093
imp 8499 89
all 8500
imp 8501 89
= 2110 8497
imp 8503 89
all 8504
imp 8505 89
+ 2876 17
= 2877 8507
imp 8508 89
all 8509
imp 8510 89
+ 8507 1
= 8512 5
imp 8513 89
all 8514
imp 8515 89
= 2877 5
imp 8517 89
all 8518
imp 8519 89
imp 8516 8520
imp 8511 8521
= 3026 17
imp 8523 89
all 8524
imp 8525 89
= 3026 5
imp 8527 89
all 8528
imp 8529 89
imp 108 8530
imp 8526 8531
all 8532
spec 125 146 2652
spec 8533 147 8534
spec 8522 1924 8535
= 147 147
spec 8504 1 2652
refl 147
law 8539
mp 8537 8538 8540
intro 8541
mp 8506 8536 8542
= 3110 2500
imp 8544 89
all 8545
imp 8546 89
+ 2505 512
= 17 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8547 8553
imp 8554 89
imp 8555 3185
imp 8556 89
imp 8557 89
imp 731 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
+ 2876 5
+ 8567 1
= 8568 3743
imp 8569 89
all 8570
imp 8571 89
imp 2839 8572
imp 8566 8573
imp 4909 3266
imp 8575 89
imp 8576 89
imp 731 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
+ 8436 5
+ 8586 1
= 8587 3753
imp 8588 89
all 8589
imp 8590 89
imp 3836 8591
imp 8585 8592
all 8593
imp 1888 3405
all 8595
imp 8596 89
imp 1884 8597
imp 8598 89
imp 8599 89
imp 731 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 2272 3890
imp 8608 8609
all 8610
all 8611
= 364 561
= 512 193
= 1923 3897
imp 8615 89
all 8616
imp 8617 89
imp 952 8618
imp 3560 8619
all 8620
all 8621
all 8622
imp 8614 8623
imp 934 3622
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 862
imp 8630 89
imp 8631 89
imp 469 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 1888 8640
all 8641
imp 8642 89
imp 1884 8643
imp 8644 89
imp 8645 89
imp 731 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 1916 2014
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
* 935 364
= 1923 8660
imp 8661 89
all 8662
imp 8663 89
imp 8659 8664
imp 8654 8665
all 8666
all 8667
all 8668
imp 194 8669
all 8670
spec 1936 512 2652
spec 8671 364 8672
spec 8624 127 8673
mp 8613 8674 2652
spec 8612 112 8675
spec 8594 17 8676
spec 8574 1 8677
mp 2044 8678 2652
mp 8348 8679 2652
mp 8502 8543 8680
mp 8388 8496 8681
mp 117 2652 8682
intro 8683
gen 8684
mp 8350 8384 8685
intro 8686
dne 8687
intro 8688
intro 8689
gen 8690
gen 8691
intro 8692
gen 8693
mp 8257 8343 8694
intro 8695
intro 8696
gen 8697
gen 8698
gen 8699
mp 2166 8252 8700
intro 8701
imp 2886 89
+ 2109 17
+ 8704 1
= 8705 5795
imp 8706 89
all 8707
imp 8708 89
= 8568 18
imp 8710 89
all 8711
imp 8712 89
= 2877 17
imp 8714 89
all 8715
imp 8716 89
imp 8713 8717
= 3020 18
imp 8719 89
all 8720
imp 8721 89
imp 8722 8526
all 8723
spec 166 146 2652
spec 8724 1 8725
spec 8718 5 8726
= 8705 8704
imp 8728 89
all 8729
imp 8730 89
+ 2876 112
+ 8732 1
= 8733 8732
imp 8734 89
all 8735
imp 8736 89
= 8733 5
imp 8738 89
all 8739
imp 8740 89
imp 8741 8741
imp 8737 8742
+ 3018 127
+ 8744 1
= 8745 17
imp 8746 89
all 8747
imp 8748 89
= 8745 5
imp 8750 89
all 8751
imp 8752 89
imp 108 8753
imp 8749 8754
all 8755
spec 125 1922 2652
spec 8756 1922 8757
spec 8743 13 8758
= 1922 1922
= 8704 1
imp 8761 8741
spec 110 1922 2652
spec 8762 1922 8763
refl 1922
law 8765
mp 8760 8764 8766
mp 8731 8759 8767
= 2100 5795
imp 8769 89
all 8770
imp 8771 89
= 8705 2093
imp 8773 89
all 8774
imp 8775 89
= 8733 3743
imp 8777 89
all 8778
imp 8779 89
= 3744 5
imp 8781 89
all 8782
imp 8783 89
imp 8784 8741
imp 8780 8785
spec 8756 1924 8757
spec 8786 13 8787
= 512 1
= 1 563
= 563 1
+ 127 51
+ 364 1
+ 1 364
= 8793 8794
spec 15 127 2652
spec 8795 51 8796
= 1 4108
= 4108 1
+ 127 0
s 8800
= 4117 193
add0 127
law 8803
refl 8801
law 8805
subst 8802 8800 127 8804 8806
addS 127 0
law 8808
subst 8799 8801 561 8807 8809
refl 8792
law 8811
subst 8798 8792 561 8810 8812
subst 8791 8792 1942 8797 8813
refl 561
law 8815
subst 8790 561 1942 8814 8816
= 1 4064
mp 1944 2652 2652
intro 8819
intro 8820
mp 1953 2652 8821
intro 8822
dne 8823
= 0 364
imp 8825 89
= 2 512
imp 8827 89
all 8828
imp 8829 89
= 0 1
imp 8831 89
imp 8832 229
imp 97 8833
spec 210 0 2652
spec 8834 364 8835
spec 97 364 2652
mp 8830 8836 8837
refl 0
law 8839
subst 191 0 364 2652 8840
mp 2886 2652 8841
intro 8842
mp 8826 8838 8843
mp 1941 8824 8844
refl 1942
law 8846
subst 8818 1942 364 8845 8847
subst 8789 1942 561 8817 8848
mp 8613 8674 8849
spec 8612 112 8850
spec 8594 17 8851
spec 8574 5 8852
mp 2044 8853 2652
mp 2092 8854 2652
mp 8776 8788 8855
= 1924 13
= 2093 1
imp 8858 8784
spec 110 1924 2652
spec 8859 13 8860
= 1 18
mp 2099 2652 2652
intro 8863
intro 8864
mp 2107 2652 8865
intro 8866
dne 8867
= 25 8704
imp 8869 89
all 8870
imp 8871 89
= 113 8732
imp 8873 89
all 8874
imp 8875 89
imp 8741 121
imp 8876 8877
= 128 17
imp 8879 89
all 8880
imp 8881 89
imp 108 635
imp 8882 8883
all 8884
spec 125 5 2652
spec 8885 1922 8886
spec 8878 1924 8887
+ 5 146
= 8889 1922
spec 8870 146 2652
+ 17 2109
= 8892 1
* 17 127
+ 5 8894
= 1 8704
+ 8894 5
+ 1422 1
+ 1 1422
= 8898 8899
spec 15 8894 2652
spec 8900 5 8901
= 8704 42
* 364 1
* 1 364
= 8904 8905
spec 66 127 2652
spec 8906 17 8907
subst 8903 146 8894 8908 8766
subst 8761 8897 8895 8902 8909
subst 8896 1922 8895 8910 8766
= 8892 25
refl 8889
law 8913
subst 8912 146 8894 8908 8914
subst 8893 8895 1922 8911 8915
mp 8890 8891 8916
intro 8917
mp 8872 8888 8918
mp 8776 8919 8855
mp 2097 8868 8920
refl 8
law 8922
subst 8862 8 1924 8921 8923
subst 8858 8 13 5822 8924
mp 8857 8861 8925
mp 8772 8856 8926
mp 8709 8768 8927
mp 8709 8727 8928
mp 2114 2652 8929
intro 8930
= 5630 17
imp 8932 89
all 8933
imp 8934 89
mp 1951 2652 2652
intro 8936
intro 8937
mp 1953 2652 8938
intro 8939
dne 8940
= 8 51
imp 8942 89
all 8943
imp 8944 89
subst 4613 364 0 2652 5472
spec 97 51 2652
subst 8945 0 364 8946 8947
mp 1949 8941 8948
subst 5475 127 0 8949 5477
* 0 112
+ 8951 1
= 8952 0
imp 8953 89
all 8954
imp 8955 89
* 0 127
+ 8957 1
= 8958 0
imp 8959 89
all 8960
imp 8961 89
= 8958 5
imp 8963 89
all 8964
imp 8965 89
imp 97 8966
imp 8962 8967
* 0 364
+ 8969 1
= 8970 17
imp 8971 89
all 8972
imp 8973 89
= 8970 5
imp 8975 89
all 8976
imp 8977 89
imp 108 8978
imp 8974 8979
all 8980
* 0 17
spec 125 8982 2652
spec 8981 0 8983
spec 8968 1 8984
= 8982 0
= 8951 1
imp 8987 8966
spec 110 8982 2652
spec 8988 0 8989
spec 49 17 2652
mp 8986 8990 8991
mp 8956 8985 8992
= 2 17
imp 8994 89
all 8995
imp 8996 89
imp 108 97
imp 8997 8998
all 8999
spec 125 0 2652
spec 9000 1 9001
spec 8999 1 9002
mp 97 9003 8234
= 1 1
spec 110 1 2652
spec 109 1 9006
mp 9005 9007 4628
mp 92 9004 9008
mp 97 8993 9009
subst 8935 0 127 8950 9010
mp 2114 2652 9011
intro 9012
mp 8703 8931 9013
intro 9014
dne 9015
intro 9016
intro 9017
intro 9018
intro 9019
gen 9020
gen 9021
gen 9022
gen 9023
gen 9024
gen 9025
gen 9026
mp 2125 8702 9027
intro 9028
imp 4191 963
all 9030
imp 9031 89
imp 4187 9032
imp 9033 89
imp 9034 89
imp 731 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 1824 998
all 9044
all 9045
imp 9046 1844
imp 9047 89
imp 9048 89
imp 765 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 1041
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 1928
imp 9043 9063
all 9064
all 9065
imp 1932 9066
all 9067
imp 4240 4350
imp 9069 89
imp 9070 89
imp 731 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 1230 1619
all 9080
all 9081
imp 9082 1250
imp 9083 89
imp 9084 89
imp 765 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 1665
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
+ 445 1
= 9099 8272
imp 9100 89
all 9101
imp 9102 89
imp 9098 9103
imp 9079 9104
all 9105
all 9106
ind 1932
imp 4394 4325
imp 9109 89
imp 9110 89
imp 4375 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 4244 963
all 9119
imp 9120 89
imp 4347 9121
imp 9122 89
imp 9123 89
imp 731 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 1080 2734
all 9133
imp 9134 89
imp 4290 9135
imp 9136 89
imp 9137 89
imp 731 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 1230 1096
all 9147
all 9148
imp 9149 1250
imp 9150 89
imp 9151 89
imp 765 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 1122
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 1048
imp 9166 89
imp 9167 89
imp 9146 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9132 9176
spec 5032 0 5113
spec 9177 5 9178
mp 9079 9179 2652
+ 1162 1
= 9181 1924
imp 9182 89
all 9183
imp 9184 89
+ 8272 112
+ 9186 1
= 9187 2093
imp 9188 89
all 9189
imp 9190 89
+ 8422 127
+ 9192 1
= 9193 3743
imp 9194 89
all 9195
imp 9196 89
* 512 5795
+ 9198 127
+ 9199 1
= 9200 3743
imp 9201 89
all 9202
imp 9203 89
imp 1076 9135
imp 9205 89
imp 9206 89
imp 731 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 191
imp 1110 2763
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 862
imp 9222 89
imp 9223 89
imp 469 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 1080 9232
all 9233
imp 9234 89
imp 1076 9235
imp 9236 89
imp 9237 89
imp 731 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 191
all 9247
spec 1155 512 2652
spec 9248 364 9249
spec 9216 5 9250
mp 4375 9251 2652
subst 1323 5 0 9252 3698
+ 0 5
* 512 9254
+ 9255 127
+ 9256 1
= 9257 3743
imp 9258 89
all 9259
imp 9260 89
imp 9165 4620
imp 1305 838
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
= 1 690
imp 9267 9268
all 9269
spec 1326 512 2652
spec 9270 364 9271
spec 9262 1 9272
mp 4394 9273 2652
subst 4612 1 512 9274 4628
+ 0 690
* 512 9276
+ 9277 5
+ 9278 1
= 9279 3743
imp 9280 89
all 9281
imp 9282 89
= 5630 690
imp 9284 89
imp 379 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 229 9290
imp 9291 89
imp 5628 9292
imp 9293 89
imp 9294 89
imp 4389 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
spec 9262 17 9272
mp 9300 9301 2652
subst 1678 17 512 9302 4740
* 127 4630
+ 9304 512
= 9305 1924
+ 0 519
* 364 9307
+ 9308 519
= 9309 1
+ 9277 690
+ 9311 1
= 9312 5
imp 9313 89
all 9314
imp 9315 89
imp 9310 9316
spec 110 9305 2652
spec 9317 1924 9318
* 512 561
= 4055 3724
subst 4613 364 561 2652 5472
refl 9320
law 9323
subst 9321 561 364 9322 9324
* 127 512
+ 9326 512
= 1 4055
= 4055 1
* 512 1942
= 4065 1
+ 512 9326
+ 1 519
= 6312 9333
spec 15 512 2652
spec 9334 9326 9335
* 512 51
+ 9337 2876
= 4070 1
+ 512 2876
= 4074 6312
* 1 519
= 3724 9342
spec 66 512 2652
spec 9343 127 9344
refl 9340
law 9346
subst 9341 2876 9326 9345 9347
+ 1 3018
= 4070 9349
spec 53 512 2652
refl 9338
law 9352
subst 9350 9337 512 9351 9353
subst 9339 9340 9332 9348 9354
* 519 216
+ 4069 3724
= 9356 9357
* 690 8
+ 2960 4077
= 9359 9360
all 9361
spec 74 512 2652
spec 9362 51 9363
spec 9358 127 9364
subst 9331 9338 9332 9355 9365
subst 9331 9332 9327 9336 9366
subst 9321 561 1942 8814 9324
subst 9329 9330 9327 9367 9368
subst 9328 9320 9327 9369 9324
= 9309 9333
= 9308 8904
spec 3 512 2652
refl 9304
law 9374
subst 9372 4630 512 9373 9375
refl 9305
law 9377
subst 9371 9304 9326 9376 9378
subst 9310 9327 9320 9370 9379
subst 9310 9320 1924 9325 9380
mp 9306 9319 9381
subst 9283 512 17 9303 9382
subst 9261 512 1 9275 9383
subst 9204 0 5 9253 9384
subst 9197 8 112 4560 9385
intro 9386
mp 9109 2652 4756
intro 9388
dne 9389
mp 4324 9387 9390
intro 9391
mp 4394 2652 2652
intro 9393
intro 9394
mp 9109 2652 9395
intro 9396
dne 9397
mp 4394 9392 9398
intro 9399
mp 9110 2652 2652
intro 9401
intro 9402
mp 9112 2652 9403
intro 9404
dne 9405
mp 9110 9400 9406
intro 9407
mp 4375 2652 2652
intro 9409
intro 9410
mp 9112 2652 9411
intro 9412
dne 9413
mp 4375 9408 9414
intro 9415
mp 9113 9416 2652
mp 9191 2652 9417
intro 9418
gen 9419
mp 9115 2652 9420
intro 9421
dne 9422
mp 9185 2652 9423
intro 9424
gen 9425
mp 9118 9180 9426
intro 9427
dne 9428
intro 9429
intro 9430
gen 9431
gen 9432
mp 9107 9108 9433
imp 4821 1096
all 9435
all 9436
imp 9437 4837
imp 9438 89
imp 9439 89
imp 765 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 1122
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 4325
imp 9454 89
imp 9455 89
imp 3196 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 4883 2030
all 9464
imp 9465 89
imp 4879 9466
imp 9467 89
imp 9468 89
imp 731 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 4928 790
all 9478
all 9479
imp 9480 4944
imp 9481 89
imp 9482 89
imp 765 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 838
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 1048
imp 9497 89
imp 9498 89
imp 8585 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9477 9507
imp 751 2734
all 9509
imp 9510 89
imp 747 9511
imp 9512 89
imp 9513 89
imp 731 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 903 3405
all 9523
imp 9524 89
imp 899 9525
imp 9526 89
imp 9527 89
imp 731 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 982 2241
all 9537
all 9538
imp 9539 1018
imp 9540 89
imp 9541 89
imp 765 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 2267
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 1048
imp 9556 89
imp 9557 89
imp 9536 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9522 9566
all 9567
imp 751 2779
all 9569
imp 9570 89
imp 747 9571
imp 9572 89
imp 9573 89
imp 731 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 934 3530
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 862
imp 9588 89
imp 9589 89
imp 469 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 903 9598
all 9599
imp 9600 89
imp 899 9601
imp 9602 89
imp 9603 89
imp 731 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 1029 947
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 1048
imp 9618 89
imp 9619 89
imp 9612 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9582 9628
all 9629
all 9630
spec 1063 364 2652
spec 9631 127 9632
spec 9568 168 9633
spec 9508 5 9634
mp 9043 9635 2652
imp 3836 89
all 9637
imp 1480 2241
all 9639
all 9640
imp 9641 1515
imp 9642 89
imp 9643 89
imp 765 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 2267
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 1526 947
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
all 9668
spec 1548 519 2652
spec 9669 512 9670
spec 9660 127 9671
= 8745 3753
imp 9673 89
all 9674
imp 9675 89
+ 3063 2947
+ 9677 1
= 9678 3753
imp 9679 89
all 9680
imp 9681 89
= 8745 9677
imp 9683 89
all 9684
imp 9685 89
+ 3033 364
+ 9687 1
* 978 112
+ 3765 9689
= 9688 9690
imp 9691 89
all 9692
imp 9693 89
+ 9690 1
= 9695 5
imp 9696 89
all 9697
imp 9698 89
= 9688 5
imp 9700 89
all 9701
imp 9702 89
imp 9699 9703
imp 9694 9704
* 978 519
+ 9706 512
+ 9707 1
= 9708 17
imp 9709 89
all 9710
imp 9711 89
= 9708 5
imp 9713 89
all 9714
imp 9715 89
imp 108 9716
imp 9712 9717
all 9718
+ 3050 2924
spec 125 8732 2652
spec 9719 9720 9721
spec 9705 3743 9722
= 8732 9720
= 8744 1
imp 9725 9703
spec 110 8732 2652
spec 9726 9720 9727
* 512 18
+ 9729 112
* 519 5470
+ 9731 127
= 9732 1
+ 9729 5
+ 9731 17
= 9735 1
+ 3050 795
* 1002 17
+ 3063 9738
* 1 17
+ 3063 9740
= 9739 9741
refl 519
law 9743
subst 9268 519 794 2652 9744
refl 9737
law 9746
subst 9742 794 519 9745 9747
* 17 512
+ 1231 9749
+ 5 9750
= 1 9739
= 9739 1
+ 5 1231
+ 9749 9754
* 112 519
* 17 519
+ 17 9757
+ 9756 9758
= 9759 1
+ 9749 1231
+ 5 9761
+ 9756 9757
+ 17 9763
= 9764 25
+ 9756 1
+ 1 9756
= 9766 9767
spec 15 9749 2652
spec 9768 1231 9769
refl 9762
law 9771
subst 9765 9761 9750 9770 9772
+ 9756 25
+ 17 9766
= 9774 9775
* 127 690
+ 9777 8
+ 9777 1
+ 5 9779
= 9778 9780
all 9781
spec 34 9749 2652
spec 9782 5 9783
spec 9776 1231 9784
subst 9760 9762 9751 9773 9785
+ 9749 795
+ 9756 9738
= 9788 9766
= 9738 1
* 4066 5
+ 51 519
* 9792 17
= 9793 1
+ 717 8422
+ 6565 8436
= 9796 1
+ 5 8422
+ 17 8436
= 9799 25
spec 9343 5 9344
refl 9798
law 9802
subst 9800 8422 1231 9801 9803
+ 1 8436
= 9796 9805
spec 56 5 2652
refl 9795
law 9808
subst 9806 717 5 9807 9809
subst 9797 9798 9754 9804 9810
* 9792 1
+ 55 3724
= 9812 9813
+ 51 5
* 9815 1
+ 55 59
= 9816 9817
all 9818
spec 80 51 2652
spec 9819 512 9820
spec 9814 5 9821
subst 9794 9795 9754 9811 9822
= 9738 9740
= 1002 1
spec 9334 51 9335
+ 519 51
= 1 9827
= 9827 1
+ 519 0
s 9830
= 9831 193
add0 512
law 9833
refl 4119
law 9835
subst 9832 4118 512 9834 9836
addS 512 0
law 9838
subst 9829 4119 794 9837 9839
refl 4113
law 9841
subst 9828 4113 794 9840 9842
subst 9825 4113 4066 9826 9843
refl 795
law 9845
subst 9824 794 4066 9844 9846
subst 9790 9791 9754 9823 9847
refl 9787
law 9849
subst 9789 795 9754 9848 9850
+ 1 9738
= 9739 9852
spec 9343 17 9344
subst 9853 3050 9749 9854 9747
subst 9753 9787 9755 9851 9855
subst 9753 9755 9751 9786 9856
subst 9752 9737 9751 9857 9747
+ 9750 5
+ 9757 9756
+ 9860 17
= 9861 1
+ 5 9749
+ 1231 9863
+ 9757 25
+ 9757 1
+ 17 9866
= 9865 9867
* 112 690
+ 9869 8
+ 9869 1
+ 5 9871
= 9870 9872
all 9873
spec 34 1231 2652
spec 9874 5 9875
spec 9868 9749 9876
+ 9749 5
+ 1231 9878
+ 9756 17
+ 9757 9880
= 9881 9866
spec 9768 5 9769
refl 9879
law 9884
subst 9882 9878 9863 9883 9885
+ 9860 1
+ 9757 9766
= 9887 9888
+ 9869 5
+ 9890 1
= 9891 9870
all 9892
spec 23 1231 2652
spec 9893 9749 9894
spec 9889 5 9895
subst 9862 9879 9864 9886 9896
subst 9862 9864 9751 9877 9897
= 9735 42
= 9731 1
+ 17 112
* 519 9901
= 9902 1
+ 8422 3050
+ 8436 3063
= 9905 1
+ 1231 3050
+ 9757 3063
= 9908 9866
refl 9907
law 9910
subst 9909 3050 9749 9854 9911
+ 1 3063
= 9905 9913
refl 9904
law 9915
subst 9914 8422 1231 9801 9916
subst 9906 9907 9750 9912 9917
* 519 25
+ 8436 3724
= 9919 9920
spec 9362 5 9363
spec 9921 17 9922
subst 9903 9904 9750 9918 9923
= 9731 3724
= 113 5479
spec 15 17 2652
spec 9926 5 9927
refl 9729
law 9929
subst 9925 18 5795 9928 9930
subst 9900 9198 9750 9924 9931
refl 9734
law 9933
subst 9899 9729 9750 9932 9934
subst 9736 9859 9751 9898 9935
subst 9736 9751 9737 9858 9936
subst 9736 9737 9720 9748 9937
+ 9731 1
= 9732 9939
= 1636 826
imp 9941 89
imp 379 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 229 9947
imp 9948 89
imp 1634 9949
imp 9950 89
imp 9951 89
imp 9491 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
= 5649 826
imp 9958 89
imp 379 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 229 9964
imp 9965 89
imp 5648 9966
imp 9967 89
imp 9968 89
imp 9491 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 5150 2241
all 9975
all 9976
imp 9977 5170
imp 9978 89
imp 9979 89
imp 765 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 191 2886
+ 1231 1
= 9990 2045
imp 9991 89
imp 379 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 229 9997
imp 9998 89
imp 9989 9999
imp 10000 89
imp 10001 89
imp 9988 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 9988 2267
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
= 127 1
imp 10012 10013
imp 10007 10014
imp 5273 920
all 10016
all 10017
imp 10018 5293
imp 10019 89
imp 10020 89
imp 765 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 5717
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10029 947
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 104
imp 10034 10040
all 10041
spec 5751 563 5780
spec 10042 112 10043
spec 10015 5 10044
mp 9974 10045 2652
mp 9957 10046 2652
refl 9730
law 10048
subst 9940 112 5 10047 10049
subst 9733 9734 9720 9938 10050
+ 3724 127
= 8744 10052
refl 8732
law 10054
subst 10053 127 18 2652 10055
subst 9725 9730 9720 10051 10056
mp 9724 9728 10057
mp 9686 9723 10058
= 9678 3837
imp 10060 89
all 10061
imp 10062 89
+ 3765 17
= 9695 10064
imp 10065 89
all 10066
imp 10067 89
+ 10064 1
= 10069 5
imp 10070 89
all 10071
imp 10072 89
imp 10073 9699
imp 10068 10074
* 978 364
* 826 127
+ 10076 10077
+ 10078 1
= 10079 17
imp 10080 89
all 10081
imp 10082 89
= 10079 5
imp 10084 89
all 10085
imp 10086 89
imp 108 10087
imp 10083 10088
all 10089
spec 125 9720 2652
spec 10090 3051 10091
spec 10075 3743 10092
= 2948 5
imp 10094 89
all 10095
imp 10096 89
= 3068 3063
imp 10098 89
all 10099
imp 10100 89
= 3766 3765
imp 10102 89
all 10103
imp 10104 89
+ 9689 1
= 10106 5
imp 10107 89
all 10108
imp 10109 89
+ 3765 5
= 9695 10111
imp 10112 89
all 10113
imp 10114 89
imp 10110 10115
imp 10105 10116
+ 10076 1
= 10118 10076
imp 10119 89
all 10120
imp 10121 89
+ 10076 17
+ 10123 1
+ 10076 5
= 10124 10125
imp 10126 89
all 10127
imp 10128 89
imp 108 10129
imp 10122 10130
all 10131
* 826 512
+ 10133 1
= 10134 112
imp 10135 89
all 10136
imp 10137 89
+ 10133 17
+ 10139 1
= 10140 135
imp 10141 89
all 10142
imp 10143 89
imp 108 10144
imp 10138 10145
all 10146
all 10147
spec 144 3050 2652
spec 10148 3050 10149
spec 10132 2924 10150
spec 10117 1 10151
spec 92 3050 2652
mp 10101 10152 10153
= 216 978
imp 10155 89
all 10156
imp 10157 89
= 1636 2045
imp 10159 89
imp 379 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 229 10165
imp 10166 89
imp 1634 10167
imp 10168 89
imp 10169 89
imp 3878 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
+ 4096 1
= 10176 17
imp 10177 89
all 10178
imp 10179 89
imp 10012 10180
imp 10175 10181
imp 10158 10182
= 216 826
imp 10184 89
all 10185
imp 10186 89
imp 7855 920
all 10188
all 10189
imp 10190 7859
imp 10191 89
imp 10192 89
imp 765 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 5717
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
* 826 5
+ 10207 1
= 10208 17
imp 10209 89
all 10210
imp 10211 89
imp 10039 10212
imp 10206 10213
imp 10187 10214
all 10215
= 216 2045
imp 10217 89
all 10218
imp 10219 89
* 2045 5
+ 10221 1
= 10222 17
imp 10223 89
all 10224
imp 10225 89
imp 4676 10226
imp 5747 10227
imp 10220 10228
all 10229
all 10230
imp 1855 2718
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 1864
imp 5768 10237
imp 359 10238
all 10239
all 10240
all 10241
spec 1871 690 2652
spec 10242 519 10243
spec 10231 364 10244
spec 10216 1 10245
spec 10183 5 10246
subst 229 794 519 9745 7274
mp 2940 10247 10248
mp 3836 10249 2652
mp 9957 10250 2652
mp 10097 10154 10251
mp 10063 10093 10252
imp 5494 3408
imp 10254 89
imp 10255 89
imp 731 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
+ 10111 1
= 10265 3886
imp 10266 89
all 10267
imp 10268 89
imp 3883 10269
imp 10264 10270
= 562 5156
imp 10272 89
all 10273
imp 10274 89
+ 5161 127
= 17 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10275 10281
imp 10282 89
imp 5525 3546
all 10284
imp 10285 89
imp 10283 10286
imp 10287 89
imp 10288 89
imp 731 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10201 947
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 3901
imp 10297 10303
all 10304
spec 10305 17 2652
spec 10271 1 10306
mp 3277 10307 2652
mp 3836 10308 2652
mp 3842 10253 10309
mp 9682 10059 10310
mp 9676 2652 10311
intro 10312
gen 10313
mp 9638 9672 10314
intro 10315
dne 10316
intro 10317
mp 9454 2652 4756
intro 10319
dne 10320
mp 4324 10318 10321
intro 10322
mp 9453 2652 2652
intro 10324
intro 10325
mp 9454 2652 10326
intro 10327
dne 10328
mp 9453 10323 10329
intro 10330
mp 9455 2652 2652
intro 10332
intro 10333
mp 9457 2652 10334
intro 10335
dne 10336
mp 9455 10331 10337
intro 10338
mp 3196 2652 2652
intro 10340
intro 10341
mp 9457 2652 10342
intro 10343
dne 10344
mp 3196 10339 10345
intro 10346
mp 9458 10347 2652
mp 8780 2652 10348
intro 10349
gen 10350
mp 9460 2652 10351
intro 10352
dne 10353
mp 8776 2652 10354
intro 10355
gen 10356
mp 9463 9636 10357
intro 10358
dne 10359
intro 10360
intro 10361
gen 10362
gen 10363
intro 10364
gen 10365
mp 9068 9434 10366
intro 10367
gen 10368
gen 10369
gen 10370
mp 1937 9029 10371
intro 10372
= 8399 112
imp 10374 89
all 10375
imp 10376 89
= 1636 519
imp 10378 89
imp 379 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 229 10384
imp 10385 89
imp 1634 10386
imp 10387 89
imp 10388 89
imp 2525 10389
imp 10390 89
imp 10391 89
all 10392
= 2889 127
imp 10394 89
all 10395
imp 10396 89
* 17 2888
+ 10398 1
= 10399 519
imp 10400 89
all 10401
imp 10402 89
imp 10397 10403
imp 10403 10397
imp 10405 89
imp 10404 10406
imp 822 2144
+ 8894 1
= 10409 519
imp 10410 89
imp 423 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 225 10416
imp 10417 89
imp 10408 10418
imp 10419 89
imp 1190 1950
= 8898 690
imp 10422 89
imp 1195 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 493 10428
imp 10429 89
imp 10421 10430
imp 10431 89
= 8 364
imp 10433 89
all 10434
imp 10435 89
= 1209 690
imp 10437 89
all 10438
imp 10439 89
imp 10436 10440
imp 10440 10436
imp 10442 89
imp 10441 10443
imp 10444 89
imp 10432 10445
imp 493 10446
imp 2144 822
= 147 978
imp 10449 89
imp 1170 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 359 10455
imp 10456 89
imp 10448 10457
imp 10458 89
= 1172 978
imp 10460 89
all 10461
imp 10462 89
imp 204 10463
imp 10463 204
imp 10465 89
imp 10464 10466
imp 10467 89
imp 10459 10468
imp 359 10469
all 10470
= 1196 826
imp 10472 89
imp 1195 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 493 10478
imp 10479 89
imp 1191 10480
imp 10481 89
= 1209 826
imp 10483 89
all 10484
imp 10485 89
imp 204 10486
imp 10486 204
imp 10488 89
imp 10487 10489
imp 10490 89
imp 10482 10491
imp 493 10492
all 10493
all 10494
spec 1771 512 2652
spec 10495 5 10496
spec 10471 112 10497
spec 10447 8398 10498
imp 5979 89
imp 1001 10500
imp 10501 89
imp 10502 89
imp 765 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 6887 229
imp 683 1096
all 10513
all 10514
imp 10515 1403
imp 10516 89
imp 10517 89
imp 765 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 229
all 10527
spec 1776 364 2652
mp 1941 10529 2652
spec 10528 127 10530
spec 10512 5 10531
mp 10511 10532 2652
mp 225 10499 10533
mp 10420 10534 2652
mp 10405 2652 2652
intro 10536
intro 10537
mp 10407 10535 10538
intro 10539
dne 10540
all 10379
imp 10542 89
= 10399 1635
imp 10544 89
all 10545
imp 10546 89
* 112 2911
+ 10548 1
= 10549 8894
imp 10550 89
all 10551
imp 10552 89
= 10409 5
imp 10554 89
all 10555
imp 10556 89
= 10549 5
imp 10558 89
all 10559
imp 10560 89
imp 10557 10561
imp 10553 10562
* 690 364
* 127 10564
+ 10565 1
= 10566 17
imp 10567 89
all 10568
imp 10569 89
= 10566 5
imp 10571 89
all 10572
imp 10573 89
imp 108 10574
imp 10570 10575
all 10576
* 5 8398
spec 125 10578 2652
spec 10577 9740 10579
spec 10563 512 10580
= 10578 9740
= 10398 1
imp 10583 10561
spec 110 10578 2652
spec 10584 9740 10585
* 1328 17
* 9749 112
= 10588 1562
= 1955 2809
imp 10590 89
all 10591
imp 10592 89
+ 2814 364
= 17 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 10593 10599
imp 10600 89
imp 10601 89
imp 6876 10602
imp 10603 89
imp 10604 89
imp 765 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
= 1 9749
imp 4848 10614
imp 10613 10615
imp 3816 1096
all 10617
all 10618
imp 5131 89
imp 10619 10620
imp 10621 89
imp 10622 89
imp 765 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
= 1 1276
imp 4955 10632
imp 10631 10633
all 10634
imp 2844 1586
imp 10636 89
imp 10637 89
imp 765 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 1781 790
all 10647
all 10648
imp 10649 1801
imp 10650 89
imp 10651 89
imp 765 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
= 1 1481
imp 10660 10661
imp 10646 10662
all 10663
all 10664
spec 1818 364 2652
spec 10665 127 10666
spec 10635 5 10667
spec 10616 1 10668
mp 10511 10669 2652
mp 2525 10670 2652
subst 4612 1 1328 10671 4628
refl 10587
law 10673
subst 10589 1328 1 10672 10674
* 17 364
* 5 10676
= 1 10588
= 10588 1
= 10398 70
spec 3714 17 3715
refl 10578
law 10682
subst 10680 8398 10676 10681 10683
* 9749 1
* 17 3108
= 10685 10686
* 148 1
* 112 59
= 10688 10689
all 10690
spec 86 5 2652
spec 10691 364 10692
spec 10687 17 10693
subst 10679 10578 10677 10684 10694
subst 10678 10587 10677 10695 10674
subst 10583 10677 10587 10696 10684
subst 10583 10587 9740 10675 10697
mp 10582 10586 10698
mp 10547 10581 10699
= 6312 519
imp 10701 89
all 10702
imp 10703 89
= 10409 690
imp 10705 89
all 10706
imp 10707 89
imp 6320 10557
imp 10708 10709
= 8898 17
imp 10711 89
all 10712
imp 10713 89
= 8898 5
imp 10715 89
all 10716
imp 10717 89
imp 108 10718
imp 10714 10719
all 10720
spec 125 9740 2652
spec 10721 512 10722
spec 10710 512 10723
= 1266 690
imp 10725 89
imp 423 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 225 10731
imp 10732 89
imp 1467 10733
imp 10734 89
all 10726
imp 10736 89
imp 10735 10737
= 1266 978
imp 10739 89
imp 423 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 225 10745
imp 10746 89
imp 1467 10747
imp 10748 89
all 10740
imp 10750 89
imp 10749 10751
all 10752
spec 1732 512 2652
spec 10753 1 10754
spec 10738 17 10755
mp 10388 10756 2652
mp 10543 10724 10757
= 512 512
= 519 1
imp 10760 6320
spec 110 512 2652
spec 10761 512 10762
refl 512
law 10764
mp 10759 10763 10765
mp 10704 10758 10766
mp 10543 10700 10767
mp 10403 10541 10768
intro 10769
mp 10388 2652 2652
intro 10771
intro 10772
mp 10390 2652 10773
intro 10774
dne 10775
mp 10388 10770 10776
intro 10777
mp 2525 2652 2652
intro 10779
intro 10780
mp 10390 2652 10781
intro 10782
dne 10783
mp 2525 10778 10784
intro 10785
mp 10391 10786 2652
mp 10397 2652 10787
intro 10788
gen 10789
mp 10393 2652 10790
intro 10791
dne 10792
intro 10793
mp 1647 2652 2652
intro 10795
intro 10796
mp 1649 2652 10797
intro 10798
dne 10799
mp 1647 10794 10800
intro 10801
mp 1633 2652 2652
intro 10803
intro 10804
mp 1649 2652 10805
intro 10806
dne 10807
mp 1633 10802 10808
intro 10809
mp 1650 10810 2652
mp 10377 2652 10811
intro 10812
gen 10813
mp 1652 2652 10814
intro 10815
dne 10816
intro 10817
intro 10818
intro 10819
gen 10820
gen 10821
gen 10822
gen 10823
gen 10824
mp 1872 10373 10825
intro 10826
s 9326
+ 10828 1
= 10829 1787
imp 10830 89
all 10831
imp 10832 89
+ 1792 9326
= 17 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10833 10839
imp 10840 89
imp 10841 89
imp 1784 10842
imp 10843 89
imp 10844 89
imp 765 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
= 562 1830
imp 10854 89
all 10855
imp 10856 89
+ 1835 127
= 17 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10857 10863
imp 10864 89
imp 10865 89
imp 1827 10866
imp 10867 89
imp 10868 89
imp 765 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 1855 104
imp 10877 10878
imp 3178 89
imp 2497 10880
imp 10881 89
imp 10882 89
imp 765 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 2525 104
imp 10891 10892
all 10893
imp 1480 2061
all 10895
all 10896
imp 10897 1586
imp 10898 89
imp 10899 89
imp 765 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10897 1515
imp 10909 89
imp 10910 89
imp 765 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 104
imp 10908 10920
all 10921
all 10922
spec 1602 112 2652
spec 10923 168 10924
spec 10894 1 10925
spec 10879 1635 10926
mp 1812 10927 2652
s 9756
+ 10929 1
= 10930 1830
imp 10931 89
all 10932
imp 10933 89
+ 1835 9756
= 17 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
imp 10942 89
imp 1827 10943
imp 10944 89
imp 10945 89
imp 765 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 1633 10954
imp 683 998
all 10956
all 10957
imp 10958 1403
imp 10959 89
imp 10960 89
imp 765 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 1418 998
all 10970
all 10971
s 9869
+ 10973 1
= 10974 734
imp 10975 89
all 10976
imp 10977 89
+ 739 9869
= 17 10979
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
imp 10978 10984
imp 10985 89
imp 10986 89
imp 10972 10987
imp 10988 89
imp 10989 89
imp 765 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10969 10998
all 10999
spec 1451 112 2652
spec 11000 17 11001
spec 10955 5 11002
mp 1597 11003 2652
mp 10853 10928 11004
intro 11005
intro 11006
gen 11007
gen 11008
gen 11009
gen 11010
mp 1819 10827 11011
intro 11012
imp 1561 229
all 11014
imp 1774 11015
all 11016
imp 1261 229
all 11018
ind 1774
imp 1305 1262
spec 1264 5 2652
spec 11021 1 11022
mp 1261 11023 2652
subst 4612 1 51 11024 4628
spec 92 51 2652
subst 229 51 1 11025 11026
intro 11027
gen 11028
mp 11019 11020 11029
* 1 127
= 5 11031
imp 11032 89
imp 1633 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 1812 11038
imp 1418 1619
all 11040
all 11041
imp 11042 1550
imp 11043 89
imp 11044 89
imp 765 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
= 5 8905
imp 11054 89
imp 6770 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11053 11060
all 11061
spec 1572 17 2652
spec 11062 5 11063
spec 11039 1 11064
mp 1561 11065 2652
mp 1563 2652 2652
intro 11067
intro 11068
mp 1565 2652 11069
intro 11070
dne 11071
subst 1323 5 1562 11072 3698
spec 236 1 2652
spec 235 112 11074
imp 1633 229
spec 11076 1 2652
mp 1526 2652 2652
intro 11078
intro 11079
mp 1565 2652 11080
intro 11081
dne 11082
mp 1526 11077 11083
mp 229 11075 11084
mp 359 11085 2652
subst 229 1562 5 11073 11086
mp 225 2652 11087
intro 11088
gen 11089
mp 1568 11066 11090
intro 11091
dne 11092
intro 11093
gen 11094
intro 11095
gen 11096
mp 11017 11030 11097
intro 11098
gen 11099
mp 1777 11013 11100
intro 11101
all 1198
imp 11103 89
= 1209 348
imp 11105 89
all 11106
imp 11107 89
= 147 1161
imp 11109 89
all 11110
imp 11111 89
+ 1161 1
= 11113 5
imp 11114 89
all 11115
imp 11116 89
= 147 5
imp 11118 89
all 11119
imp 11120 89
imp 11117 11121
imp 11112 11122
= 2110 17
imp 11124 89
all 11125
imp 11126 89
imp 108 2114
imp 11127 11128
all 11129
spec 125 70 2652
spec 11130 69 11131
spec 11123 112 11132
= 113 112
imp 11134 89
all 11135
imp 11136 89
= 128 127
imp 11138 89
all 11139
imp 11140 89
= 147 1171
imp 11142 89
all 11143
imp 11144 89
imp 108 11145
imp 11141 11146
= 8793 364
imp 11148 89
all 11149
imp 11150 89
= 8399 3094
imp 11152 89
all 11153
imp 11154 89
imp 108 11155
imp 11151 11156
all 11157
= 1945 112
imp 11159 89
all 11160
imp 11161 89
= 3051 148
imp 11163 89
all 11164
imp 11165 89
imp 108 11166
imp 11162 11167
all 11168
all 11169
spec 157 17 2652
spec 11170 17 11171
spec 11158 1 11172
spec 11147 5 11173
spec 92 17 2652
mp 11137 11174 11175
mp 204 11176 2652
mp 11108 11133 11177
imp 1176 89
all 11179
imp 11180 89
imp 359 11181
imp 11182 89
imp 2145 11183
imp 11184 89
all 1174
imp 11186 89
imp 11185 11187
= 1266 512
imp 11189 89
imp 423 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 225 11195
imp 11196 89
imp 1467 11197
imp 11198 89
all 11190
imp 11200 89
imp 11199 11201
all 11202
spec 1732 112 2652
spec 11203 17 11204
spec 11188 5 11205
mp 1207 11206 2652
mp 11104 11178 11207
intro 11208
mp 1762 2652 11209
= 562 127
imp 11211 89
all 11212
imp 11213 89
spec 181 112 2652
= 562 148
imp 11216 89
all 11217
imp 11218 89
= 1955 146
imp 11220 89
all 11221
imp 11222 89
= 1955 5
imp 11224 89
all 11225
imp 11226 89
imp 11121 11227
imp 11223 11228
= 3110 17
imp 11230 89
all 11231
imp 11232 89
= 3110 5
imp 11234 89
all 11235
imp 11236 89
imp 108 11237
imp 11233 11238
all 11239
spec 125 283 2652
spec 11240 70 11241
spec 11229 112 11242
* 112 168
+ 11244 1
= 11245 148
imp 11246 89
all 11247
imp 11248 89
= 562 11244
imp 11250 89
all 11251
imp 11252 89
* 127 283
= 1955 11254
imp 11255 89
all 11256
imp 11257 89
+ 11254 1
= 11259 5
imp 11260 89
all 11261
imp 11262 89
imp 11263 11227
imp 11258 11264
spec 11240 1750 11241
spec 11265 70 11266
* 127 6
= 1955 11268
imp 11269 89
all 11270
imp 11271 89
imp 11185 11272
imp 359 11273
= 3110 1750
imp 11275 89
all 11276
imp 11277 89
imp 11199 11278
imp 225 11279
all 11280
spec 1758 112 2652
spec 11281 17 11282
spec 11274 5 11283
mp 493 11284 2652
mp 1207 11285 2652
mp 11253 11267 11286
= 11259 1171
imp 11288 89
all 11289
imp 11290 89
imp 6330 11291
imp 11141 11292
spec 11158 6 11172
spec 11293 1 11294
mp 11137 11295 11175
imp 204 89
spec 559 1 2652
spec 558 5 11298
mp 11297 11299 2652
mp 186 11296 11300
mp 11249 11287 11301
mp 11219 11243 11302
mp 1761 11303 2652
mp 11214 11215 11304
intro 11305
dne 11306
intro 11307
mp 1763 11210 11308
intro 11309
intro 11310
intro 11311
gen 11312
gen 11313
gen 11314
gen 11315
mp 1772 11102 11316
intro 11317
mp 1468 2652 2652
intro 11319
intro 11320
mp 1470 2652 11321
intro 11322
dne 11323
mp 225 11324 2652
+ 5 348
s 11326
+ 11327 1
= 11328 11244
imp 11329 89
all 11330
imp 11331 89
= 562 11327
imp 11333 89
all 11334
imp 11335 89
+ 17 1161
s 11337
= 1955 11338
imp 11339 89
all 11340
imp 11341 89
+ 11338 1
= 11343 5
imp 11344 89
all 11345
imp 11346 89
imp 11347 11227
imp 11342 11348
+ 1 69
s 11350
spec 11240 11351 11241
spec 11349 1750 11352
= 283 11351
= 561 1
imp 11355 11227
spec 110 283 2652
spec 11356 11351 11357
= 561 193
= 445 1
+ 1 824
= 1 11326
= 11326 8
= 238 1562
spec 66 17 2652
spec 11364 5 11365
refl 11350
law 11367
subst 11363 69 824 11366 11368
subst 11362 11350 11361 11369 11368
* 17 112
+ 11371 1
+ 1 11371
= 11372 11373
spec 15 824 2652
spec 11374 1 11375
= 445 13
refl 1266
law 11378
subst 11377 69 824 11366 11379
subst 11360 825 11361 11376 11380
subst 11360 11361 11350 11370 11381
= 1 445
subst 11383 1266 112 2652 11379
subst 10013 1266 11350 11382 11384
refl 283
law 11386
subst 11359 112 11350 11385 11387
mp 11354 11358 11388
mp 11336 11353 11389
+ 112 348
+ 11391 1
= 11392 11244
imp 11393 89
all 11394
imp 11395 89
= 11328 11391
imp 11397 89
all 11398
imp 11399 89
+ 127 1161
= 11343 11401
imp 11402 89
all 11403
imp 11404 89
+ 11401 1
= 11406 5
imp 11407 89
all 11408
imp 11409 89
imp 11410 11347
imp 11405 11411
+ 112 8272
s 11413
+ 11414 1
= 11415 17
imp 11416 89
all 11417
imp 11418 89
= 11415 5
imp 11420 89
all 11421
imp 11422 89
imp 108 11423
imp 11419 11424
all 11425
+ 17 69
spec 125 11351 2652
spec 11426 11427 11428
spec 11412 1750 11429
= 1196 348
imp 11431 89
all 11432
imp 11433 89
= 169 127
imp 11435 89
all 11436
imp 11437 89
= 11343 4551
imp 11439 89
all 11440
imp 11441 89
imp 11117 11442
imp 11438 11443
s 5470
+ 11445 1
= 11446 475
imp 11447 89
all 11448
imp 11449 89
imp 108 11450
imp 1160 11451
all 11452
spec 1748 1 2652
spec 1747 17 11454
spec 11453 69 11455
spec 11444 69 11456
mp 423 11457 2652
spec 92 69 2652
mp 11434 11458 11459
mp 11400 11430 11460
= 11427 1750
= 11391 1
imp 11463 11410
spec 110 11427 2652
spec 11464 1750 11465
+ 824 17
= 1 11244
= 11244 1
* 17 9815
+ 51 17
* 112 11471
= 11472 1
+ 17 824
spec 9926 824 9927
* 17 51
+ 11476 69
* 112 51
+ 11478 348
= 11479 1
= 11391 113
refl 11427
law 11482
subst 11481 69 824 11366 11483
+ 1 348
= 11479 11485
spec 53 17 2652
refl 11477
law 11488
subst 11486 11476 17 11487 11489
subst 11480 11427 11474 11484 11490
* 112 216
+ 11478 238
= 11492 11493
* 127 8
* 127 1
+ 1171 11496
= 11495 11497
all 11498
spec 74 17 2652
spec 11499 51 11500
spec 11494 5 11501
subst 11473 11477 11474 11491 11502
subst 11473 11474 11467 11475 11503
= 11244 238
= 168 1
+ 5 51
spec 5820 51 5821
+ 17 51
= 1 11509
= 11509 1
+ 5 0
s 11512
+ 17 0
s 11514
= 11515 193
add0 5
law 11517
refl 11513
law 11519
subst 11516 11512 5 11518 11520
addS 5 0
law 11522
subst 11511 11513 6 11521 11523
refl 11507
law 11525
subst 11510 11507 6 11524 11526
subst 11506 11507 9815 11508 11527
refl 1750
law 11529
subst 11505 6 9815 11528 11530
subst 11469 11470 11467 11504 11531
subst 11468 1750 11467 11532 11530
subst 11463 11474 11467 11475 11484
subst 11463 11467 1750 11533 11534
mp 11462 11466 11535
mp 11396 11461 11536
mp 11332 11390 11537
intro 11538
mp 1267 2652 2652
intro 11540
intro 11541
mp 1269 2652 11542
intro 11543
dne 11544
mp 1267 11539 11545
intro 11546
mp 423 2652 2652
intro 11548
intro 11549
mp 1269 2652 11550
intro 11551
dne 11552
mp 423 11547 11553
intro 11554
mp 1270 11555 2652
mp 11253 2652 11556
intro 11557
gen 11558
mp 1459 11325 11559
intro 11560
dne 11561
intro 11562
intro 11563
gen 11564
gen 11565
gen 11566
mp 1759 11318 11567
intro 11568
+ 561 17
+ 11570 1
= 11571 135
imp 11572 89
all 11573
imp 11574 89
= 1739 11570
imp 11576 89
all 11577
imp 11578 89
+ 563 112
= 6834 11580
imp 11581 89
all 11582
imp 11583 89
+ 11580 1
= 11585 5
imp 11586 89
all 11587
imp 11588 89
= 6834 5
imp 11590 89
all 11591
imp 11592 89
imp 11589 11593
imp 11584 11594
+ 512 127
s 11596
+ 11597 1
= 11598 17
imp 11599 89
all 11600
imp 11601 89
= 11598 5
imp 11603 89
all 11604
imp 11605 89
imp 108 11606
imp 11602 11607
all 11608
+ 283 5
spec 125 7438 2652
spec 11609 11610 11611
spec 11595 25 11612
= 7438 11610
= 1738 1
imp 11615 11593
spec 110 7438 2652
spec 11616 11610 11617
= 1 11570
s 128
= 562 11620
spec 11 112 2652
spec 11621 5 11622
refl 11610
law 11624
subst 11619 11610 7438 11623 11625
mp 11614 11618 11626
mp 11579 11613 11627
= 1955 127
imp 11629 89
all 11630
imp 11631 89
= 11585 4551
imp 11633 89
all 11634
imp 11635 89
imp 121 11636
imp 11632 11637
= 3110 364
imp 11639 89
all 11640
imp 11641 89
+ 794 17
+ 11643 1
= 11644 475
imp 11645 89
all 11646
imp 11647 89
imp 108 11648
imp 11642 11649
all 11650
= 5509 112
imp 11652 89
all 11653
imp 11654 89
+ 1002 17
+ 11656 1
= 11657 135
imp 11658 89
all 11659
imp 11660 89
imp 108 11661
imp 11655 11662
all 11663
all 11664
spec 144 283 2652
spec 11665 17 11666
spec 11651 5 11667
spec 11638 1 11668
mp 1737 11669 2652
mp 108 11670 2652
mp 11575 11628 11671
intro 11672
intro 11673
gen 11674
gen 11675
gen 11676
gen 11677
mp 1749 11569 11678
intro 11679
imp 1691 89
all 11681
imp 822 4557
= 1698 364
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
imp 379 11688
imp 11689 89
imp 225 11690
imp 11691 89
imp 11683 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
spec 1713 17 2652
spec 11697 5 11698
spec 1198 1 2652
imp 2144 1190
= 11113 364
imp 11702 89
imp 1170 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 359 11708
imp 11709 89
imp 11701 11710
imp 11711 89
imp 2144 4557
+ 11496 5
= 11714 364
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 1195 11719
imp 11720 89
imp 359 11721
imp 11722 89
imp 11713 11723
imp 11724 89
imp 11725 1197
imp 11712 11726
= 8399 512
imp 11728 89
imp 2129 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 8397 11734
imp 11735 89
imp 8393 11736
imp 11737 89
imp 1950 5475
+ 8904 5
= 11740 512
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 1170 11745
imp 11746 89
imp 8397 11747
imp 11748 89
imp 11739 11749
imp 11750 89
imp 11751 1173
imp 11738 11752
all 11753
= 1196 519
imp 11755 89
imp 1195 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 493 11761
imp 11762 89
imp 1191 11763
imp 11764 89
imp 1190 4613
= 1680 519
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 423 11771
imp 11772 89
imp 493 11773
imp 11774 89
imp 11766 11775
imp 11776 89
imp 11777 11189
imp 11765 11778
all 11779
all 11780
spec 1726 112 2652
spec 11781 17 11782
spec 11754 5 11783
spec 11727 1 11784
mp 1207 11785 2652
mp 1691 11786 2652
mp 1267 11700 11787
intro 11788
mp 11104 2652 11789
intro 11790
gen 11791
mp 11682 11699 11792
intro 11793
dne 11794
intro 11795
gen 11796
gen 11797
gen 11798
mp 1733 11680 11799
intro 11800
imp 1190 89
imp 11725 1200
imp 11712 11803
imp 359 11804
imp 11751 1176
imp 11738 11806
imp 8397 11807
all 11808
imp 11777 11192
imp 11765 11810
imp 493 11811
all 11812
all 11813
spec 1720 112 2652
spec 11814 17 11815
spec 11809 5 11816
spec 11805 1 11817
= 0 17
imp 11819 89
= 2 112
imp 11821 89
all 11822
imp 11823 89
spec 8834 17 8835
spec 97 17 2652
mp 11824 11825 11826
subst 191 0 17 2652 8840
mp 1190 2652 11828
intro 11829
mp 11820 11827 11830
mp 493 11818 11831
mp 1207 11832 2652
mp 1691 11833 2652
mp 1269 11834 11542
intro 11835
dne 11836
mp 1267 2652 11837
intro 11838
mp 1679 2652 2652
intro 11840
intro 11841
mp 1690 2652 11842
intro 11843
dne 11844
mp 1190 11845 2652
spec 3 1 2652
= 348 1
* 0 5
spec 49 5 2652
= 348 9740
refl 69
law 11852
subst 11851 17 0 2652 11853
subst 11848 11849 0 11850 11854
subst 11377 69 0 11855 11379
subst 11360 2 1 11847 11856
subst 11360 1 112 11846 11857
mp 1267 2652 11858
intro 11859
mp 11802 11839 11860
intro 11861
dne 11862
intro 11863
intro 11864
gen 11865
gen 11866
gen 11867
gen 11868
mp 1727 11801 11869
intro 11870
mp 1204 2652 2652
intro 11872
intro 11873
mp 1206 2652 11874
intro 11875
dne 11876
mp 493 11877 2652
= 445 127
imp 11879 89
imp 11438 11880
imp 11881 89
+ 11496 17
= 11883 364
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 11438 11888
imp 11889 89
imp 1160 11885
imp 11891 89
+ 8272 1
= 11893 512
imp 11894 89
imp 2129 11895
imp 11896 89
= 5 17
imp 11898 89
imp 5667 11899
+ 1161 5
= 11901 364
imp 11902 89
imp 511 11903
imp 11904 89
= 665 512
imp 11906 89
all 11907
imp 11908 89
+ 8272 17
= 11910 512
imp 11911 89
imp 11909 11912
imp 11913 89
= 3803 512
imp 11915 89
imp 2129 11916
imp 11917 89
= 127 5
imp 11919 1179
imp 11920 89
imp 11918 11921
imp 11914 11922
= 562 519
imp 11924 89
all 11925
imp 11926 89
+ 1924 112
= 11928 519
imp 11929 89
imp 11927 11930
imp 11931 89
= 8423 519
imp 11933 89
imp 903 11934
imp 11935 89
= 364 5
imp 5667 89
imp 11937 11938
imp 11939 89
imp 11936 11940
imp 11932 11941
all 11942
= 665 690
imp 11944 89
all 11945
imp 11946 89
+ 2093 17
= 11948 690
imp 11949 89
imp 11947 11950
imp 11951 89
= 2925 690
imp 11953 89
imp 2910 11954
imp 11955 89
= 512 5
imp 11957 1179
imp 11958 89
imp 11956 11959
imp 11952 11960
all 11961
all 11962
= 665 978
imp 11964 89
all 11965
imp 11966 89
* 690 112
+ 11968 17
= 11969 978
imp 11970 89
imp 11967 11971
imp 11972 89
= 2961 978
imp 11974 89
imp 2946 11975
imp 11976 89
imp 11977 1181
imp 11973 11978
all 11979
all 11980
all 11981
= 1162 826
imp 11983 89
imp 1160 11984
imp 11985 89
= 1172 826
imp 11987 89
imp 1170 11988
imp 11989 89
imp 11990 1181
imp 11986 11991
all 11992
all 11993
all 11994
all 11995
spec 1188 364 2652
spec 11996 127 11997
spec 11982 112 11998
spec 11963 5 11999
spec 11943 1 12000
spec 11923 17 12001
mp 11905 12002 2652
mp 11892 12003 2652
mp 11898 2652 2652
intro 12005
intro 12006
mp 11900 12004 12007
intro 12008
dne 12009
subst 11897 5 17 12010 2652
intro 12011
mp 1160 2652 2652
mp 11884 12013 2652
intro 12014
mp 11892 12012 12015
mp 1166 2652 12016
intro 12017
gen 12018
mp 11886 2652 12019
intro 12020
dne 12021
intro 12022
mp 11887 2652 2652
intro 12024
intro 12025
mp 11889 2652 12026
intro 12027
dne 12028
mp 11887 12023 12029
intro 12030
mp 11438 2652 2652
intro 12032
intro 12033
mp 11889 2652 12034
intro 12035
dne 12036
mp 11438 12031 12037
intro 12038
= 5 127
imp 2144 12040
imp 359 11890
imp 12042 89
imp 12041 12043
mp 12042 2652 2652
intro 12045
intro 12046
mp 12044 2652 12047
intro 12048
dne 12049
mp 359 12050 2652
mp 11890 12039 12051
intro 12052
mp 1197 2652 2652
intro 12054
intro 12055
mp 1199 2652 12056
intro 12057
dne 12058
mp 1197 12053 12059
intro 12060
mp 1195 2652 2652
intro 12062
intro 12063
mp 1199 2652 12064
intro 12065
dne 12066
mp 1195 12061 12067
intro 12068
mp 1200 12069 2652
mp 11882 2652 12070
intro 12071
gen 12072
mp 1202 11878 12073
intro 12074
dne 12075
intro 12076
intro 12077
intro 12078
gen 12079
gen 12080
gen 12081
gen 12082
mp 1721 11871 12083
intro 12084
= 1266 127
imp 12086 89
imp 423 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 229 12095
spec 1465 5 2652
spec 12096 1 12097
spec 8834 1 8835
mp 97 12099 8234
subst 191 0 1 2652 8840
mp 191 2652 12101
intro 12102
mp 8832 12100 12103
mp 229 12098 12104
imp 11682 89
imp 11725 89
all 12107
imp 12108 89
spec 12107 1 2652
imp 1200 11725
imp 1176 11751
all 12112
imp 11192 11777
all 12114
all 12115
spec 1695 112 2652
spec 12116 17 12117
spec 12113 5 12118
spec 12111 1 12119
mp 1270 12120 2652
mp 1691 12110 12121
intro 12122
mp 12109 2652 12123
intro 12124
gen 12125
mp 1459 2652 12126
intro 12127
dne 12128
mp 12106 2652 12129
intro 12130
gen 12131
mp 1462 12105 12132
intro 12133
dne 12134
mp 1712 2652 12135
intro 12136
= 5 5
imp 191 12138
+ 59 17
= 12140 17
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
imp 186 12145
imp 12146 89
imp 229 12147
imp 12148 89
imp 12139 12149
imp 12150 89
spec 1710 5 2652
intro 3698
mp 12139 2652 12153
imp 229 8832
spec 189 0 2652
spec 12155 1 12156
mp 229 12157 2652
subst 4612 1 0 2652 4628
mp 8831 12158 12159
intro 12160
dne 12161
intro 12162
mp 12148 12154 12163
intro 12164
mp 12151 12152 12165
intro 12166
mp 1712 2652 12167
intro 12168
mp 192 12137 12169
intro 12170
dne 12171
gen 12172
gen 12173
mp 1714 12085 12174
intro 12175
spec 12155 17 12156
= 216 168
imp 12178 89
all 12179
imp 12180 89
imp 186 229
imp 12181 12182
imp 108 229
imp 225 12184
all 12185
spec 125 51 2652
spec 12186 193 12187
spec 12183 17 12188
imp 97 220
spec 175 0 2652
spec 12190 1 12191
mp 97 12192 8234
mp 220 12189 12193
mp 423 12194 11553
mp 493 12177 12195
subst 1678 17 0 2652 4740
mp 11819 12196 12197
intro 12198
dne 12199
intro 12200
mp 1679 2652 12201
mp 423 2652 11553
spec 1682 5 2652
mp 1267 12204 11545
intro 12205
mp 1684 12203 12206
intro 12207
intro 12208
mp 1688 12202 12209
intro 12210
intro 12211
gen 12212
gen 12213
gen 12214
gen 12215
mp 1696 12176 12216
intro 12217
imp 1029 10389
imp 12219 89
imp 12220 89
all 12221
= 112 17
imp 822 1190
= 11372 519
imp 12225 89
imp 423 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 225 12231
imp 12232 89
imp 12224 12233
imp 12234 89
imp 1195 10438
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 493 12240
imp 12241 89
imp 1208 12242
imp 12243 89
imp 12244 10013
imp 10432 12245
imp 1170 10461
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 359 12251
imp 12252 89
imp 2145 12253
imp 12254 89
imp 12255 104
imp 10459 12256
all 12257
imp 1195 10484
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
imp 493 12263
imp 12264 89
imp 1208 12265
imp 12266 89
imp 12267 104
imp 10482 12268
all 12269
all 12270
spec 1225 512 2652
spec 12271 5 12272
spec 12258 112 12273
spec 12246 17 12274
mp 10420 12275 2652
imp 6887 1178
imp 10613 12277
imp 10619 3820
imp 12279 89
imp 12280 89
imp 765 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 104
imp 10631 12290
all 12291
imp 2855 104
imp 10646 12293
all 12294
all 12295
spec 1602 364 2652
spec 12296 127 12297
spec 12292 5 12298
spec 12278 1 12299
mp 10511 12300 2652
mp 1029 12301 2652
subst 1323 5 1 12302 3698
subst 9294 1 5 12303 2652
mp 12235 12276 12304
intro 12305
mp 12219 2652 10773
intro 12307
dne 12308
mp 10388 12306 12309
intro 12310
mp 1029 2652 2652
intro 12312
intro 12313
mp 12219 2652 12314
intro 12315
dne 12316
mp 1029 12311 12317
intro 12318
mp 12220 12319 2652
mp 12223 2652 12320
intro 12321
gen 12322
mp 12222 2652 12323
intro 12324
dne 12325
intro 12326
mp 1647 12327 10800
intro 12328
mp 1633 12329 10808
intro 12330
mp 1650 12331 2652
mp 37 2652 12332
intro 12333
gen 12334
mp 1652 2652 12335
intro 12336
dne 12337
intro 12338
intro 12339
gen 12340
gen 12341
gen 12342
gen 12343
gen 12344
mp 1677 12218 12345
intro 12346
imp 1884 89
imp 1784 12348
imp 12349 89
imp 12350 89
imp 765 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 1812 104
imp 12359 12360
all 12361
all 12362
imp 1601 12363
all 12364
imp 4290 89
imp 1294 12366
imp 12367 89
imp 12368 89
imp 765 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 1305 104
imp 12377 12378
all 12379
all 12380
ind 1601
imp 1230 1496
all 12383
all 12384
imp 12385 1250
imp 12386 89
imp 12387 89
imp 765 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 1262
spec 1264 17 2652
spec 12397 1 12398
mp 1305 12399 2652
subst 4612 1 51 12400 4628
spec 12397 5 12398
mp 12377 12402 2652
subst 1178 51 1 12401 12403
intro 12404
intro 12405
gen 12406
gen 12407
mp 12381 12382 12408
= 17 11031
imp 12410 89
imp 1633 12411
imp 12412 89
imp 12413 89
all 12414
imp 1029 11055
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 1855 12420
imp 10972 1550
imp 12422 89
imp 12423 89
imp 765 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
= 5 3713
imp 12433 89
imp 10919 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12432 12439
all 12440
spec 1572 112 2652
spec 12441 17 12442
spec 12421 5 12443
mp 12359 12444 2652
= 17 8905
imp 12446 89
imp 1029 12447
imp 12448 89
imp 12449 89
all 12450
imp 6887 12434
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 2525 12456
imp 1418 2061
all 12458
all 12459
imp 12460 1550
imp 12461 89
imp 12462 89
imp 765 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
= 5 9342
imp 12472 89
imp 8364 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12471 12478
all 12479
spec 1572 127 2652
spec 12480 112 12481
spec 12457 5 12482
mp 10877 12483 2652
= 9749 1
mp 12446 2652 2652
intro 12486
intro 12487
mp 12448 2652 12488
intro 12489
dne 12490
subst 1678 17 8905 12491 4740
= 9749 3713
spec 12292 5 2652
spec 12278 1 12494
= 112 1328
imp 12496 89
imp 10511 12497
mp 10511 2652 2652
intro 12499
intro 12500
mp 12498 2652 12501
intro 12502
dne 12503
mp 10511 12495 12504
mp 12448 2652 12314
intro 12506
dne 12507
mp 1029 12505 12508
refl 1328
law 12510
subst 12493 5 1 12509 12511
subst 12485 8905 17 12492 12512
mp 12496 2652 2652
intro 12514
intro 12515
mp 12498 2652 12516
intro 12517
dne 12518
subst 10013 1328 17 12513 12519
mp 12223 2652 12520
intro 12521
gen 12522
mp 12451 12484 12523
intro 12524
dne 12525
mp 37 2652 12526
intro 12527
gen 12528
mp 12415 12445 12529
intro 12530
dne 12531
intro 12532
intro 12533
gen 12534
gen 12535
intro 12536
gen 12537
mp 12365 12409 12538
gen 12539
mp 1603 12347 12540
intro 12541
imp 12415 89
= 112 8905
imp 12544 89
imp 1029 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
* 563 17
s 12551
= 7 12552
imp 12553 89
all 12554
imp 12555 89
* 1 12552
+ 12557 5
= 112 12558
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 12556 12563
imp 12564 89
imp 12565 89
all 12566
= 364 318
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 307 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
all 12577
spec 335 5 2652
spec 12578 1 12579
spec 333 112 12580
= 127 3713
imp 12582 89
imp 6887 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
spec 12586 1 2652
= 127 758
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 757 12594
imp 12595 89
= 512 318
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 307 12601
imp 12602 89
= 512 1611
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 1610 12608
imp 12609 89
imp 12603 12610
imp 769 12611
all 12612
all 12613
= 169 796
imp 12615 89
all 12616
imp 12617 89
+ 801 17
= 127 12619
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 12618 12624
imp 12625 89
imp 12626 89
imp 12614 12627
imp 12628 89
imp 12629 89
imp 12596 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
spec 1027 17 2652
= 753 6566
imp 12637 89
all 12638
imp 12639 89
+ 6571 51
= 112 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12640 12646
imp 12647 89
* 774 127
s 12649
= 1483 12650
imp 12651 89
all 12652
imp 12653 89
* 1 12650
+ 12655 1481
= 364 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12654 12661
imp 12662 89
imp 1389 12663
imp 1480 12664
all 12665
all 12666
imp 12667 12566
imp 12668 89
imp 12669 89
imp 12648 12670
imp 12671 89
spec 12633 5 2652
mp 12648 2652 2652
= 665 1820
imp 12675 89
all 12676
imp 12677 89
= 7 384
imp 12679 89
all 12680
imp 12681 89
+ 7639 5
= 512 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12682 12688
imp 12689 89
= 1606 7649
imp 12691 89
all 12692
imp 12693 89
+ 7654 1604
= 512 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 12694 12700
imp 12701 89
imp 12690 12702
imp 12678 12703
* 774 512
s 12705
= 985 12706
imp 12707 89
all 12708
imp 12709 89
* 1 12706
+ 12711 983
= 519 12712
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 12710 12717
imp 12718 89
imp 528 12719
imp 2494 12720
all 12721
spec 12722 5 2652
spec 12704 1 12723
imp 6320 6330
imp 11947 12725
= 562 17
imp 12727 89
all 12728
imp 12729 89
imp 108 7556
imp 12730 12731
all 12732
spec 125 6 2652
spec 12733 512 12734
spec 12726 794 12735
mp 1480 12736 2652
mp 6316 12737 6338
mp 1781 12724 12738
mp 1389 12739 2652
intro 12740
intro 12741
gen 12742
gen 12743
mp 12667 2652 12744
mp 12565 12745 2652
intro 12746
mp 12669 12674 12747
intro 12748
mp 12672 12673 12749
intro 12750
mp 12635 12636 12751
intro 12752
mp 1029 2652 12753
* 1785 17
s 12755
= 1233 12756
imp 12757 89
all 12758
imp 12759 89
* 1 12756
+ 12761 1231
= 112 12762
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 12760 12767
imp 12768 89
= 562 12756
imp 12770 89
all 12771
imp 12772 89
+ 12761 127
= 112 12774
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 12773 12779
imp 12780 89
= 7 6055
imp 12782 89
all 12783
imp 12784 89
+ 6060 5
= 127 12786
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 12785 12791
imp 12792 89
imp 12793 10013
imp 6364 12794
= 169 6366
imp 12796 89
all 12797
imp 12798 89
+ 6371 17
= 364 12800
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 12799 12805
imp 12806 89
imp 6391 104
imp 12807 12808
all 12809
imp 12690 104
imp 7647 12811
all 12812
all 12813
= 519 462
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 460 12819
imp 12820 89
= 519 617
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 616 12826
imp 12827 89
imp 12828 104
imp 12821 12829
all 12830
all 12831
all 12832
spec 630 17 2652
spec 12833 5 12834
spec 12814 561 12835
spec 12810 112 12836
spec 12795 8905 12837
mp 12781 12838 2652
= 1955 563
imp 12840 89
all 12841
imp 12842 89
= 3110 794
imp 12844 89
all 12845
imp 12846 89
= 7 6040
imp 12848 89
all 12849
imp 12850 89
+ 6045 5
= 127 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 12851 12857
imp 12858 89
= 1278 6055
imp 12860 89
all 12861
imp 12862 89
+ 6060 1276
= 127 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 12859 12871
imp 12847 12872
imp 1781 12664
all 12874
spec 12875 127 2652
spec 12873 1 12876
spec 92 561 2652
mp 12843 12877 12878
mp 12565 12879 2652
mp 12769 12839 12880
mp 12544 12754 12881
intro 12882
mp 12547 12589 12883
intro 12884
mp 12588 2652 12885
intro 12886
gen 12887
mp 12567 12581 12888
intro 12889
dne 12890
intro 12891
mp 1551 2652 6523
intro 12893
dne 12894
mp 747 12892 12895
intro 12896
mp 1421 2652 2652
intro 12898
intro 12899
mp 1551 2652 12900
intro 12901
dne 12902
mp 1421 12897 12903
intro 12904
mp 1552 2652 2652
intro 12906
intro 12907
mp 1554 2652 12908
intro 12909
dne 12910
mp 1552 12905 12911
intro 12912
mp 765 2652 2652
intro 12914
intro 12915
mp 1554 2652 12916
intro 12917
dne 12918
mp 765 12913 12919
intro 12920
mp 1555 12921 2652
mp 12550 2652 12922
intro 12923
gen 12924
mp 1557 2652 12925
intro 12926
dne 12927
mp 12543 2652 12928
intro 12929
gen 12930
mp 1560 2652 12931
intro 12932
dne 12933
intro 12934
gen 12935
gen 12936
gen 12937
mp 1573 12542 12938
intro 12939
imp 683 1496
all 12941
all 12942
imp 12943 1403
imp 12944 89
imp 12945 89
imp 765 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
spec 1456 5 2652
spec 12957 1 12958
imp 6756 89
= 1266 364
imp 12961 89
imp 423 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 225 12967
imp 12968 89
imp 1467 12969
imp 12970 89
imp 12971 89
all 12972
imp 11199 89
all 12974
imp 12975 89
spec 1475 112 2652
spec 12976 1 12977
imp 1046 89
all 12979
imp 12980 89
spec 12979 1 2652
imp 1597 12972
imp 12983 89
spec 1668 5 2652
mp 1597 2652 2652
mp 12971 12986 2652
intro 12987
mp 12984 12985 12988
intro 12989
mp 1670 12982 12990
intro 12991
mp 12981 2652 12992
intro 12993
gen 12994
mp 12973 12978 12995
intro 12996
dne 12997
mp 12960 2652 12998
intro 12999
gen 13000
mp 1454 12959 13001
intro 13002
dne 13003
gen 13004
gen 13005
gen 13006
mp 1549 12940 13007
intro 13008
imp 1220 89
all 13010
imp 13011 89
imp 11185 89
all 13013
imp 13014 89
spec 13013 5 2652
imp 1200 11712
imp 1176 11738
all 13018
imp 11192 11765
all 13020
all 13021
spec 1274 112 2652
spec 13022 17 13023
spec 13019 5 13024
spec 13017 1 13025
mp 1270 13026 2652
mp 1207 13016 13027
intro 13028
mp 13015 2652 13029
intro 13030
gen 13031
mp 1459 2652 13032
intro 13033
dne 13034
mp 13012 2652 13035
intro 13036
gen 13037
mp 1462 12105 13038
intro 13039
dne 13040
mp 1474 2652 13041
intro 13042
= 0 0
imp 191 13044
* 5 0
+ 13046 1
= 13047 17
imp 13048 89
imp 379 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 229 13054
imp 13055 89
imp 13045 13056
imp 13057 89
spec 1472 0 2652
intro 8840
mp 13045 2652 13060
mp 13055 13061 12163
intro 13062
mp 13058 13059 13063
intro 13064
mp 1474 2652 13065
intro 13066
mp 192 13043 13067
intro 13068
dne 13069
gen 13070
gen 13071
mp 1476 13009 13072
intro 13073
spec 337 1 2652
mp 229 13075 2652
imp 1216 89
all 13077
imp 13078 89
imp 12967 89
all 13080
imp 13081 89
subst 1323 5 193 2652 3698
= 7 168
imp 13084 89
all 13085
imp 13086 89
* 168 1
+ 13088 5
= 13089 127
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13087 13094
imp 13095 89
imp 13096 89
all 13097
spec 300 1 2652
spec 299 17 13099
= 7 561
imp 13101 89
all 13102
imp 13103 89
* 283 5
+ 13105 1
= 13106 364
imp 13107 89
imp 13104 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
+ 568 1
= 13117 512
imp 13118 89
imp 751 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
spec 13125 1 2652
imp 586 13091
imp 13129 89
spec 13111 5 2652
mp 586 2652 2652
mp 13090 13132 2652
intro 13133
mp 13130 13131 13134
intro 13135
mp 13113 13128 13136
intro 13137
mp 13127 2652 13138
intro 13139
gen 13140
mp 13092 2652 13141
intro 13142
dne 13143
intro 13144
mp 13093 2652 2652
intro 13146
intro 13147
mp 13095 2652 13148
intro 13149
dne 13150
mp 13093 13145 13151
intro 13152
mp 13087 2652 2652
intro 13154
intro 13155
mp 13095 2652 13156
intro 13157
dne 13158
mp 13087 13153 13159
intro 13160
mp 13096 13161 2652
mp 13116 2652 13162
intro 13163
gen 13164
mp 13098 13100 13165
intro 13166
dne 13167
subst 13082 193 5 13083 13168
mp 13079 2652 13169
intro 13170
gen 13171
mp 196 13076 13172
intro 13173
dne 13174
intro 13175
gen 13176
gen 13177
mp 1466 13074 13178
intro 13179
imp 1561 89
all 13181
imp 13182 89
imp 1455 13183
all 13184
imp 1261 89
all 13186
imp 13187 89
ind 1455
spec 13186 51 2652
spec 1358 1 2652
mp 1358 13190 13191
intro 13192
mp 13188 13189 13193
imp 1812 89
all 13195
imp 13196 89
spec 13195 9740 2652
* 112 512
s 13199
+ 13200 1
= 13201 1787
imp 13202 89
all 13203
imp 13204 89
+ 1792 13199
= 17 13206
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 13205 13211
imp 13212 89
imp 13213 89
imp 1784 13214
imp 13215 89
imp 13216 89
imp 765 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 1526 13225
imp 683 1619
all 13227
all 13228
imp 13229 1403
imp 13230 89
imp 13231 89
imp 765 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
= 10930 734
imp 13241 89
all 13242
imp 13243 89
+ 739 9756
= 17 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13244 13250
imp 13251 89
imp 13252 89
imp 11042 13253
imp 13254 89
imp 13255 89
imp 765 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13240 13264
all 13265
spec 1451 17 2652
spec 13266 5 13267
spec 13226 1 13268
mp 1414 13269 2652
mp 1448 13198 13270
intro 13271
mp 13197 2652 13272
intro 13273
gen 13274
mp 1454 2652 13275
intro 13276
dne 13277
intro 13278
gen 13279
mp 13185 13194 13280
gen 13281
mp 1457 13180 13282
intro 13283
s 3032
+ 13285 1
= 13286 1830
imp 13287 89
all 13288
imp 13289 89
+ 1835 3032
= 17 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13290 13296
imp 13297 89
imp 13298 89
imp 1827 13299
imp 13300 89
imp 13301 89
imp 765 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 1824 7098
all 13311
all 13312
imp 13313 89
imp 13298 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 2494 7110
all 13322
all 13323
imp 13324 89
imp 2513 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
spec 713 283 7146
spec 13333 8894 13334
s 3010
+ 13336 1
= 13337 2500
imp 13338 89
all 13339
imp 13340 89
+ 2505 3010
= 17 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13341 13347
imp 13348 89
imp 13349 89
imp 2497 13350
imp 13351 89
imp 13352 89
imp 765 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
s 3060
+ 13362 1
= 13363 3199
imp 13364 89
all 13365
imp 13366 89
+ 3204 3060
= 17 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13367 13373
imp 13374 89
imp 13375 89
imp 4824 13376
imp 13377 89
imp 13378 89
imp 765 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
= 112 758
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 757 13392
imp 13393 89
= 364 990
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 989 13399
imp 13400 89
imp 12574 13401
imp 2494 13402
all 13403
all 13404
= 112 13342
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13341 13410
imp 13411 89
imp 13412 89
imp 13405 13413
imp 13414 89
imp 13415 89
imp 13394 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
spec 13385 5 2652
spec 13419 1 2652
= 753 6201
imp 13424 89
all 13425
imp 13426 89
+ 6206 51
= 127 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13427 13433
imp 13434 89
= 216 794
imp 13436 89
all 13437
imp 13438 89
imp 7250 7270
spec 13312 0 2652
spec 13440 51 13441
spec 220 364 2652
mp 13439 13442 13443
mp 13435 13444 2652
mp 765 2652 13445
= 5 519
imp 13447 89
* 774 364
s 13449
= 1606 13450
imp 13451 89
all 13452
imp 13453 89
* 1 13450
+ 13455 1604
= 512 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 13454 13461
imp 13462 89
+ 774 1
= 13464 1820
imp 13465 89
all 13466
imp 13467 89
= 7508 2490
imp 13469 89
all 13470
imp 13471 89
= 7 6231
imp 13473 89
all 13474
imp 13475 89
+ 6236 5
= 519 13477
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 13476 13482
imp 13483 89
= 7 848
imp 13485 89
all 13486
imp 13487 89
+ 853 5
= 364 13489
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13488 13494
imp 13495 89
imp 13484 13496
imp 13472 13497
imp 699 7097
imp 4821 13499
all 13500
spec 13501 6 2652
spec 13498 4078 13502
= 7508 6
imp 13504 89
all 13505
imp 13506 89
imp 6330 13507
spec 175 6 2652
spec 13508 519 13509
mp 769 13510 2652
mp 13468 13503 13511
= 985 6231
imp 13513 89
all 13514
imp 13515 89
+ 6236 983
= 519 13517
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 13516 13522
imp 13523 89
imp 6436 13524
imp 11967 13525
* 774 519
s 13527
= 2048 13528
imp 13529 89
all 13530
imp 13531 89
* 1 13528
+ 13533 2046
= 690 13534
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 13532 13539
imp 13540 89
imp 699 13541
imp 2804 13542
all 13543
spec 13544 5 2652
spec 13526 1 13545
mp 769 13546 2652
all 13501
imp 4928 1375
all 13549
all 13550
= 665 2490
imp 13552 89
all 13553
imp 13554 89
imp 624 6436
imp 13555 13556
imp 13551 13557
* 168 978
s 13559
= 7 13560
imp 13561 89
all 13562
imp 13563 89
* 1 13560
+ 13565 5
= 826 13566
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 13564 13571
imp 13572 89
imp 13573 699
imp 5150 13574
all 13575
all 13576
imp 7097 699
imp 4821 13578
imp 13577 13579
all 13580
* 168 826
s 13582
= 7 13583
imp 13584 89
all 13585
imp 13586 89
* 1 13583
+ 13588 5
= 2045 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 13587 13594
imp 13595 89
imp 13596 1374
imp 511 13597
all 13598
all 13599
imp 528 1374
imp 1382 13601
imp 13600 13602
all 13603
all 13604
* 168 2045
s 13606
= 7 13607
imp 13608 89
all 13609
imp 13610 89
* 1 13607
+ 13612 5
= 935 13613
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 13611 13618
imp 13619 89
= 826 521
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 518 13625
imp 13626 89
imp 13620 13627
imp 511 13628
all 13629
all 13630
= 690 643
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 641 13636
imp 13637 89
imp 13638 13573
imp 1382 13639
imp 13631 13640
all 13641
all 13642
all 13643
* 168 935
s 13645
= 7 13646
imp 13647 89
all 13648
imp 13649 89
* 1 13646
+ 13651 5
= 770 13652
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 13650 13657
imp 13658 89
imp 13659 528
imp 511 13660
all 13661
all 13662
imp 1389 13596
imp 1382 13664
imp 13663 13665
all 13666
all 13667
all 13668
all 13669
= 2225 1367
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 1365 13675
imp 13676 89
imp 13677 528
imp 511 13678
all 13679
all 13680
= 935 521
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 518 13686
imp 13687 89
imp 1389 13688
imp 1382 13689
imp 13681 13690
all 13691
all 13692
all 13693
all 13694
all 13695
spec 1398 364 2652
spec 13696 127 13697
spec 13670 112 13698
spec 13644 17 13699
spec 13605 1002 13700
spec 13581 5 13701
spec 13558 1 13702
mp 13548 13703 2652
mp 1824 13704 2652
mp 325 13705 2652
mp 7097 13547 13706
mp 13463 13512 13707
intro 13708
= 25 690
imp 13710 89
all 13711
imp 13712 89
imp 1179 6330
imp 121 13714
spec 210 5 2652
spec 13715 519 13716
= 665 6
imp 13718 89
all 13719
imp 13720 89
imp 13721 121
spec 252 5 2652
spec 13722 519 13723
mp 1824 13724 2652
mp 13713 13717 13725
mp 13448 13726 2652
mp 769 13709 13727
mp 1618 2652 13728
intro 13729
* 17 826
s 13731
+ 13732 1
s 6
* 13734 127
s 13735
= 13733 13736
imp 13737 89
all 13738
imp 13739 89
* 1 13736
+ 13741 13731
= 364 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13740 13747
imp 13748 89
subst 1323 5 519 2652 3698
* 3326 127
s 13751
= 985 13752
imp 13753 89
all 13754
imp 13755 89
* 1 13752
+ 13757 983
= 364 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
* 1820 112
s 13766
= 7 13767
imp 13768 89
all 13769
imp 13770 89
* 1 13767
+ 13772 5
= 127 13773
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 13771 13778
imp 13779 89
= 5509 13767
imp 13781 89
all 13782
imp 13783 89
+ 13772 519
= 127 13785
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13784 13790
imp 13791 89
* 2490 127
s 13793
= 7676 13794
imp 13795 89
all 13796
imp 13797 89
* 1 13794
+ 13799 690
= 364 13800
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13798 13805
imp 13806 89
= 7 13794
imp 13808 89
all 13809
imp 13810 89
+ 13799 5
= 364 13812
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
imp 13811 13817
imp 13818 89
imp 13819 10760
imp 13807 13820
* 3342 364
s 13822
= 169 13823
imp 13824 89
all 13825
imp 13826 89
* 1 13823
+ 13828 17
= 512 13829
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 13827 13834
imp 13835 89
= 7 13823
imp 13837 89
all 13838
imp 13839 89
+ 13828 5
= 512 13841
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 13840 13846
imp 13847 89
imp 13848 104
imp 13836 13849
all 13850
spec 6440 519 6454
spec 13851 512 13852
spec 13821 1 13853
* 1820 364
s 13855
= 5509 13856
imp 13857 89
all 13858
imp 13859 89
* 1 13856
+ 13861 519
= 512 13862
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
imp 13860 13867
imp 13868 89
* 2490 512
s 13870
= 7 13871
imp 13872 89
all 13873
imp 13874 89
* 1 13871
+ 13876 5
= 519 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 13875 13882
imp 13883 89
imp 13884 13819
imp 7935 13885
spec 13501 519 2652
spec 13886 512 13887
mp 7930 13888 7970
mp 13869 13889 2652
mp 13792 13854 13890
= 169 425
imp 13892 89
all 13893
imp 13894 89
* 1 425
+ 13896 17
= 364 13897
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 13895 13902
imp 13903 89
subst 13904 5 519 2652 2652
mp 13780 13891 13905
subst 13765 512 1 13906 2652
subst 13749 519 5 13750 13907
mp 1618 2652 13908
intro 13909
mp 13448 13730 13910
intro 13911
dne 13912
intro 13913
intro 13914
gen 13915
gen 13916
mp 1827 2652 13917
mp 13298 13918 2652
intro 13919
mp 13301 13446 13920
intro 13921
mp 13304 13423 13922
intro 13923
mp 13421 13422 13924
intro 13925
intro 13926
mp 13313 2652 2652
intro 13928
intro 13929
mp 13315 2652 13930
intro 13931
dne 13932
mp 13313 13927 13933
intro 13934
mp 13298 2652 2652
intro 13936
intro 13937
mp 13315 2652 13938
intro 13939
dne 13940
mp 13298 13935 13941
intro 13942
mp 13316 13943 2652
mp 13387 2652 13944
intro 13945
gen 13946
mp 13318 2652 13947
intro 13948
dne 13949
mp 13361 2652 13950
intro 13951
gen 13952
mp 13321 13335 13953
intro 13954
dne 13955
intro 13956
mp 679 2652 2652
intro 13958
intro 13959
mp 1404 2652 13960
intro 13961
dne 13962
mp 679 13957 13963
intro 13964
mp 1402 2652 2652
intro 13966
intro 13967
mp 1404 2652 13968
intro 13969
dne 13970
mp 1402 13965 13971
intro 13972
mp 1405 2652 2652
intro 13974
intro 13975
mp 1407 2652 13976
intro 13977
dne 13978
mp 1405 13973 13979
intro 13980
mp 1407 2652 12916
intro 13982
dne 13983
mp 765 13981 13984
intro 13985
mp 1408 13986 2652
mp 13310 2652 13987
intro 13988
gen 13989
mp 1410 2652 13990
intro 13991
dne 13992
mp 10853 2652 13993
intro 13994
gen 13995
mp 1413 2652 13996
intro 13997
dne 13998
intro 13999
gen 14000
gen 14001
gen 14002
mp 1452 13284 14003
intro 14004
= 7 6269
imp 14006 89
all 14007
imp 14008 89
+ 6274 5
= 690 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 14009 14015
imp 14016 89
imp 14017 89
all 14018
imp 1374 89
all 14020
imp 14021 89
= 826 318
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 307 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
all 14032
spec 335 512 2652
spec 14033 364 14034
spec 14022 5 14035
* 561 690
s 14037
= 7 14038
imp 14039 89
all 14040
imp 14041 89
* 1 14038
+ 14043 5
= 978 14044
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 14042 14049
imp 14050 89
* 561 512
s 14052
= 169 14053
imp 14054 89
all 14055
imp 14056 89
* 1 14053
+ 14058 17
= 519 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 14057 14064
imp 14065 89
= 7 14053
imp 14067 89
all 14068
imp 14069 89
+ 14058 5
= 519 14071
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14070 14076
imp 14077 89
imp 14078 104
imp 14066 14079
* 563 519
s 14081
= 169 14082
imp 14083 89
all 14084
imp 14085 89
* 1 14082
+ 14087 17
= 690 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14086 14093
imp 14094 89
= 7 14082
imp 14096 89
all 14097
imp 14098 89
+ 14087 5
= 690 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 14099 14105
imp 14106 89
imp 14107 104
imp 14095 14108
all 14109
* 283 690
s 14111
= 169 14112
imp 14113 89
all 14114
imp 14115 89
* 1 14112
+ 14117 17
= 978 14118
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
imp 14116 14123
imp 14124 89
= 7 14112
imp 14126 89
all 14127
imp 14128 89
+ 14117 5
= 978 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 14129 14135
imp 14136 89
imp 14137 104
imp 14125 14138
all 14139
all 14140
= 826 462
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 460 14146
imp 14147 89
= 826 617
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
imp 616 14153
imp 14154 89
imp 14155 104
imp 14148 14156
all 14157
all 14158
all 14159
spec 630 364 2652
spec 14160 127 14161
spec 14141 17 14162
spec 14110 1 14163
spec 14080 5 14164
= 665 127
imp 14166 89
all 14167
imp 14168 89
= 562 364
imp 14170 89
all 14171
imp 14172 89
imp 14051 14078
imp 14173 14174
imp 683 13574
all 14176
spec 14177 17 2652
spec 14175 1 14178
mp 14169 14179 2652
mp 14017 14180 2652
mp 12690 14165 14181
mp 7647 14182 2652
subst 14051 1 5 14183 2652
mp 6282 2652 14184
intro 14185
gen 14186
mp 14019 14036 14187
intro 14188
dne 14189
intro 14190
intro 14191
intro 14192
gen 14193
gen 14194
gen 14195
gen 14196
gen 14197
gen 14198
gen 14199
mp 1399 14005 14200
intro 14201
= 51 758
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 757 14207
imp 14208 89
= 51 318
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 307 14214
imp 14215 89
s 5629
+ 14217 1
= 14218 776
imp 14219 89
all 14220
imp 14221 89
+ 781 5629
= 51 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 14222 14228
imp 14229 89
imp 14216 14230
imp 1230 14231
all 14232
all 14233
imp 14209 89
imp 14234 14235
imp 14236 89
imp 14237 89
imp 14209 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
spec 1356 51 2652
* 51 51
s 14245
= 753 14246
imp 14247 89
all 14248
imp 14249 89
* 1 14246
+ 14251 51
= 51 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14250 14257
imp 14258 89
* 168 51
s 14260
= 7 14261
imp 14262 89
all 14263
imp 14264 89
* 1 14261
+ 14266 5
= 51 14267
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 14265 14272
imp 14273 89
s 1635
+ 14275 1
* 774 51
s 14277
= 14276 14278
imp 14279 89
all 14280
imp 14281 89
* 1 14278
+ 14283 1635
= 51 14284
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 14282 14289
imp 14290 89
imp 14274 14291
imp 1230 14292
all 14293
all 14294
imp 14259 89
imp 14295 14296
imp 14297 89
imp 14298 89
imp 14259 14299
imp 14300 89
spec 14241 51 2652
+ 752 0
= 14303 14246
spec 14248 0 2652
= 14303 1
+ 51 51
= 1 14246
= 14246 1
= 1 14307
= 14307 1
+ 51 0
s 14312
= 14313 193
add0 51
law 14315
refl 14313
law 14317
subst 14314 14312 51 14316 14318
addS 51 0
law 14320
subst 14311 14313 752 14319 14321
refl 14307
law 14323
subst 14310 14307 752 14322 14324
= 14246 193
spec 56 51 2652
refl 14246
law 14328
subst 14326 14245 51 14327 14329
subst 14309 752 14307 14325 14330
subst 14308 14246 14307 14331 14329
+ 14307 0
add0 14307
law 14334
= 14303 8202
refl 14303
law 14337
subst 14336 752 14307 14325 14338
subst 14306 14333 14307 14335 14339
subst 14306 14307 14246 14332 14340
mp 14304 14305 14341
intro 14342
mp 14250 2652 14343
* 0 14246
+ 14345 51
= 51 14346
spec 14254 0 2652
= 1 14346
= 14346 1
+ 0 51
spec 3 51 2652
+ 1 51
= 14346 14353
= 14345 1
* 0 14307
spec 49 14307 2652
= 14345 48
refl 14345
law 14359
subst 14358 14246 14307 14331 14360
subst 14355 14356 0 14357 14361
refl 14346
law 14363
subst 14354 14345 0 14362 14364
subst 14350 14351 51 14352 14365
subst 14349 14346 51 14366 14364
mp 14347 14348 14367
intro 14368
mp 14256 14344 14369
intro 14370
mp 14259 2652 14371
= 169 17
imp 14373 89
all 14374
imp 14375 89
spec 181 5 2652
= 665 0
imp 14378 89
all 14379
imp 14380 89
imp 97 6330
imp 14381 14382
spec 12733 0 12734
spec 14383 5 14384
mp 1230 14385 2652
spec 97 5 2652
mp 8997 14386 14387
mp 14376 14377 14388
intro 14389
dne 14390
intro 14391
intro 14392
gen 14393
gen 14394
mp 14295 2652 14395
mp 14259 14396 14371
intro 14397
mp 14298 14372 14398
intro 14399
mp 14301 14302 14400
intro 14401
mp 14243 14244 14402
intro 14403
gen 14404
mp 1359 14202 14405
intro 14406
= 5 112
= 51 0
imp 14409 2144
= 216 51
imp 14411 89
all 14412
imp 14413 89
+ 7255 1
= 14415 127
imp 14416 89
imp 4244 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 14414 14422
imp 14423 89
imp 14410 14424
imp 14425 89
imp 14409 822
+ 6565 1
= 14428 127
imp 14429 89
imp 4244 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 14414 14435
imp 14436 89
imp 14427 14437
imp 14438 89
imp 14409 1190
+ 6200 1
= 14441 364
imp 14442 89
imp 4244 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 14414 14448
imp 14449 89
imp 14440 14450
imp 14451 89
imp 14409 191
+ 717 1
= 14454 364
imp 14455 89
imp 4244 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 14414 14461
imp 14462 89
imp 14453 14463
imp 14464 89
imp 14465 1178
imp 14452 14466
= 14428 512
imp 14468 89
imp 4244 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14414 14474
imp 14475 89
imp 14427 14476
imp 14477 89
= 14454 512
imp 14479 89
imp 4244 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 14414 14485
imp 14486 89
imp 14453 14487
imp 14488 89
imp 14489 104
imp 14478 14490
all 14491
= 1209 519
imp 14493 89
imp 1195 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 493 14499
imp 14500 89
imp 1208 14501
imp 14502 89
imp 14503 104
imp 11765 14504
all 14505
all 14506
spec 1225 112 2652
spec 14507 51 14508
spec 14492 5 14509
spec 14467 112 14510
= 1636 364
imp 14512 89
imp 379 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 229 14518
imp 14519 89
imp 1634 14520
imp 14521 89
subst 14522 1 51 12400 2652
mp 14439 14511 14523
+ 6200 0
= 14525 112
imp 14526 89
imp 14414 14527
imp 14528 89
imp 14409 1950
* 51 364
+ 14531 1
= 14532 364
imp 14533 89
imp 4244 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14414 14539
imp 14540 89
imp 14530 14541
imp 14542 89
imp 14419 14543
imp 14458 14478
all 14545
spec 13022 51 13023
spec 14546 112 14547
spec 14544 0 14548
spec 220 0 2652
mp 14414 2652 14550
+ 7255 0
= 14552 1
+ 112 0
add0 112
law 14555
= 14552 8202
spec 56 112 2652
refl 14525
law 14559
subst 14557 6200 112 14558 14560
subst 14553 14554 112 14556 14561
mp 14526 14551 14562
intro 14563
mp 14529 14549 14564
mp 14426 14524 14565
intro 14566
mp 1316 2652 2652
intro 14568
intro 14569
mp 1318 2652 14570
intro 14571
dne 14572
mp 1316 14567 14573
intro 14574
mp 1305 2652 2652
intro 14576
intro 14577
mp 1318 2652 14578
intro 14579
dne 14580
mp 1305 14575 14581
intro 14582
mp 1319 14583 2652
mp 14408 2652 14584
intro 14585
gen 14586
mp 1321 2652 14587
intro 14588
dne 14589
intro 14590
gen 14591
gen 14592
gen 14593
mp 1327 14407 14594
intro 14595
mp 1191 2652 12201
spec 1201 1 2652
mp 1270 14598 2652
intro 14599
intro 14600
mp 1204 14597 14601
intro 14602
intro 14603
gen 14604
gen 14605
gen 14606
gen 14607
mp 1275 14596 14608
intro 14609
= 5 51
= 17 51
spec 6593 51 6643
mp 1076 14613 2652
mp 765 14614 2652
intro 14615
mp 1251 2652 6658
intro 14617
dne 14618
mp 1076 14616 14619
intro 14620
mp 1249 2652 2652
intro 14622
intro 14623
mp 1251 2652 14624
intro 14625
dne 14626
mp 1249 14621 14627
intro 14628
mp 1252 2652 2652
intro 14630
intro 14631
mp 1254 2652 14632
intro 14633
dne 14634
mp 1252 14629 14635
intro 14636
mp 1254 2652 12916
intro 14638
dne 14639
mp 765 14637 14640
intro 14641
mp 1255 14642 2652
mp 14612 2652 14643
intro 14644
gen 14645
mp 1257 2652 14646
intro 14647
dne 14648
mp 14611 2652 14649
intro 14650
gen 14651
mp 1260 2652 14652
intro 14653
dne 14654
intro 14655
gen 14656
gen 14657
mp 1265 14610 14658
intro 14659
mp 493 11877 11831
= 147 364
imp 14662 89
imp 1170 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 359 14668
imp 14669 89
imp 10448 14670
mp 14669 2652 2652
intro 14672
intro 14673
mp 14671 2652 14674
intro 14675
dne 14676
= 0 112
imp 14678 89
= 2 127
imp 14680 89
all 14681
imp 14682 89
spec 8834 112 8835
spec 97 112 2652
mp 14683 14684 14685
subst 191 0 112 2652 8840
mp 2144 2652 14687
intro 14688
mp 14679 14686 14689
mp 359 14677 14690
imp 12223 187
= 2110 512
imp 14693 89
imp 2129 14694
imp 14695 89
= 127 112
imp 14697 1179
imp 14698 89
imp 14696 14699
imp 11914 14700
spec 11943 17 12000
spec 14701 1 14702
mp 11905 14703 2652
mp 14665 14704 2652
mp 12223 2652 2652
intro 14706
intro 14707
mp 14692 14705 14708
intro 14709
dne 14710
intro 14711
mp 14662 2652 2652
intro 14713
intro 14714
mp 14664 2652 14715
intro 14716
dne 14717
mp 14662 14712 14718
intro 14719
mp 1170 2652 2652
intro 14721
intro 14722
mp 14664 2652 14723
intro 14724
dne 14725
mp 1170 14720 14726
intro 14727
mp 14665 14728 2652
mp 12223 2652 14729
intro 14730
gen 14731
mp 14667 14691 14732
intro 14733
dne 14734
intro 14735
mp 1197 14736 12059
intro 14737
mp 1195 14738 12067
intro 14739
mp 1200 14740 2652
mp 37 2652 14741
intro 14742
gen 14743
mp 1202 14661 14744
intro 14745
dne 14746
mp 104 2652 14747
intro 14748
mp 1208 2652 2652
intro 14750
intro 14751
mp 1219 2652 14752
intro 14753
dne 14754
mp 1190 14755 2652
subst 4612 1 0 14756 4628
mp 1191 2652 2652
intro 14758
intro 14759
mp 1206 2652 14760
intro 14761
dne 14762
mp 1190 14763 2652
subst 1178 0 1 14757 14764
mp 104 2652 14765
intro 14766
mp 11802 14749 14767
intro 14768
dne 14769
intro 14770
intro 14771
gen 14772
gen 14773
gen 14774
gen 14775
mp 1226 14660 14776
intro 14777
= 364 193
imp 14779 89
all 14780
spec 337 127 2652
= 216 283
imp 14783 89
all 14784
imp 14785 89
= 216 561
imp 14787 89
all 14788
imp 14789 89
imp 7556 229
imp 14790 14791
spec 12186 168 12187
spec 14792 127 14793
spec 12190 17 12191
mp 11824 14795 11826
mp 14786 14794 14796
intro 12013
intro 14798
mp 1165 2652 14799
intro 14800
dne 14801
mp 1160 14797 14802
mp 8397 14782 14803
= 127 17
imp 1177 89
imp 14805 14806
imp 14807 89
= 562 6
imp 14809 89
all 14810
imp 14811 89
* 193 127
+ 14813 112
= 14814 512
imp 14815 89
imp 14812 14816
imp 14817 89
* 193 17
+ 14819 5
= 14820 512
imp 14821 89
imp 173 14822
imp 14823 89
= 113 364
imp 14825 89
all 14826
imp 14827 89
= 8793 112
imp 14829 89
all 14830
imp 14831 89
= 1945 5
imp 14833 89
all 14834
imp 14835 89
= 8 512
imp 14837 89
all 14838
imp 14839 89
imp 14840 6392
imp 14836 14841
spec 214 127 2652
spec 14842 17 14843
= 665 168
imp 14845 89
all 14846
imp 14847 89
* 6 112
+ 14849 17
= 14850 519
+ 58 127
= 14852 519
imp 14853 363
imp 14851 14854
imp 14848 14855
= 562 283
imp 14857 89
all 14858
imp 14859 89
* 168 5
+ 14861 112
= 14862 690
+ 13088 364
= 14864 690
imp 14865 204
imp 14863 14866
imp 14860 14867
all 14868
= 1955 561
imp 14870 89
all 14871
imp 14872 89
+ 13105 127
= 14874 978
= 587 978
imp 14876 204
imp 14875 14877
imp 14873 14878
all 14879
all 14880
= 569 826
= 572 826
imp 14883 204
imp 14882 14884
imp 567 14885
all 14886
all 14887
all 14888
= 569 2045
= 572 2045
imp 14891 204
imp 14890 14892
imp 567 14893
all 14894
all 14895
all 14896
all 14897
spec 581 512 2652
spec 14898 1 14899
spec 14889 5 14900
spec 14881 112 14901
spec 14869 17 14902
spec 14856 127 14903
mp 173 14904 2652
mp 14821 14905 2652
mp 14815 14906 2652
mp 14832 14844 14907
= 1955 168
imp 14909 89
all 14910
imp 14911 89
* 6 364
+ 14913 127
= 14914 519
+ 58 17
= 14916 519
imp 14917 14840
imp 14915 14918
imp 14912 14919
= 3110 283
imp 14921 89
all 14922
imp 14923 89
+ 14861 364
= 14925 690
+ 13088 112
= 14927 690
imp 14928 204
imp 14926 14929
imp 14924 14930
all 14931
= 5509 561
imp 14933 89
all 14934
imp 14935 89
+ 13105 512
= 14937 978
imp 14938 14877
imp 14936 14939
all 14940
all 14941
spec 14889 112 14900
spec 14942 5 14943
spec 14932 127 14944
spec 14920 17 14945
mp 14812 14946 2652
mp 14815 14947 2652
mp 14821 14948 2652
mp 14828 14908 14949
mp 14805 2652 14950
+ 14813 5
= 14814 14952
+ 1 127
= 14954 42
imp 14955 14805
= 8794 13
imp 14957 11937
all 14958
spec 46 112 2652
spec 14959 5 14960
spec 14956 14813 14961
= 14914 1
= 14850 14916
subst 5475 127 17 14950 5477
refl 14820
law 14966
subst 14964 17 127 14965 14967
= 1 14850
subst 14969 14820 512 2652 14967
subst 10760 14820 14952 14968 14970
subst 14963 512 14952 14971 2652
mp 14953 14962 14972
mp 1177 14951 14973
intro 14974
intro 14975
mp 14821 2652 2652
intro 14977
intro 14978
mp 14823 2652 14979
intro 14980
dne 14981
mp 14821 14976 14982
intro 14983
mp 173 2652 2652
intro 14985
intro 14986
mp 14823 2652 14987
intro 14988
dne 14989
mp 173 14984 14990
intro 14991
+ 1562 17
= 14993 519
imp 14994 89
imp 6330 14995
imp 14996 89
subst 14997 364 193 2652 2652
mp 14824 14992 14998
intro 14999
mp 14815 2652 2652
intro 15001
intro 15002
mp 14817 2652 15003
intro 15004
dne 15005
mp 14815 15000 15006
intro 15007
mp 14812 2652 2652
intro 15009
intro 15010
mp 14817 2652 15011
intro 15012
dne 15013
mp 14812 15008 15014
intro 15015
+ 8905 127
= 15017 519
imp 15018 89
imp 11227 15019
imp 15020 89
subst 15021 364 193 2652 2652
mp 14818 15016 15022
mp 14808 2652 15023
intro 15024
gen 15025
mp 14781 14804 15026
intro 15027
dne 15028
intro 15029
intro 15030
gen 15031
gen 15032
gen 15033
gen 15034
gen 15035
gen 15036
mp 1189 14778 15037
intro 15038
mp 1140 2652 2652
intro 15040
intro 15041
mp 1142 2652 15042
intro 15043
dne 15044
mp 1140 6647 15045
intro 15046
mp 1142 2652 6658
intro 15048
dne 15049
mp 1076 15047 15050
intro 15051
mp 1143 2652 2652
intro 15053
intro 15054
mp 1145 2652 15055
intro 15056
dne 15057
mp 1143 15052 15058
intro 15059
mp 1145 2652 6539
intro 15061
dne 15062
mp 731 15060 15063
intro 15064
mp 1146 15065 2652
mp 1190 2652 15066
intro 15067
gen 15068
mp 1148 2652 15069
intro 15070
dne 15071
mp 822 2652 15072
intro 15073
gen 15074
mp 1151 2652 15075
intro 15076
dne 15077
intro 15078
gen 15079
gen 15080
gen 15081
mp 1156 15039 15082
intro 15083
imp 6892 4325
imp 15085 89
imp 15086 89
imp 6873 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 2946 2734
all 15096
imp 15097 89
imp 6013 15098
imp 15099 89
imp 15100 89
imp 731 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 12289 1122
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 5188
imp 15115 89
imp 15116 89
imp 15109 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15114 6069
imp 15126 89
imp 15127 89
imp 6053 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
spec 874 112 2652
mp 6083 15136 6085
imp 3438 3263
all 15138
imp 15139 89
imp 5131 15140
imp 15141 89
imp 15142 89
imp 731 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 3848 790
all 15152
all 15153
imp 15154 3867
imp 15155 89
imp 15156 89
imp 765 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 15165 838
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 6088
imp 15171 89
imp 15172 89
imp 15151 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 5254 3405
all 15182
imp 15183 89
imp 5250 15184
imp 15185 89
imp 15186 89
imp 731 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
all 15193
imp 15194 89
imp 7870 2267
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 6101
imp 15201 89
imp 15202 89
imp 15195 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 6124 15140
imp 15212 89
imp 15213 89
imp 731 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15170 6137
imp 15223 89
imp 15224 89
imp 15222 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
spec 15209 5 2652
spec 15228 1 2652
imp 2019 6176
imp 15233 89
imp 15234 89
imp 6168 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 2910 15243
all 15244
imp 15245 89
imp 6161 15246
imp 15247 89
imp 15248 89
imp 6154 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
spec 15107 112 2652
imp 952 6245
imp 15256 89
imp 15257 89
imp 6229 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 903 15266
all 15267
imp 15268 89
imp 6053 15269
imp 15270 89
imp 15271 89
imp 6214 15272
imp 15273 89
spec 15252 17 2652
imp 2019 6298
imp 15276 89
imp 15277 89
imp 6282 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 3182 15286
spec 15287 1 2652
mp 1971 15288 6339
intro 15289
gen 15290
mp 15268 6267 15291
intro 15292
mp 15271 6266 15293
intro 15294
mp 15274 15275 15295
intro 15296
mp 15254 15255 15297
intro 15298
mp 15109 2652 15299
mp 15114 2652 2652
mp 5187 15301 6459
intro 15302
mp 15116 15300 15303
intro 15304
mp 15119 15232 15305
intro 15306
mp 15230 15231 15307
intro 15308
intro 15309
mp 15126 2652 6471
intro 15311
dne 15312
mp 6068 15310 15313
intro 15314
intro 15301
intro 15316
mp 15126 2652 15317
intro 15318
dne 15319
mp 15114 15315 15320
intro 15321
mp 15127 2652 2652
intro 15323
intro 15324
mp 15129 2652 15325
intro 15326
dne 15327
mp 15127 15322 15328
intro 15329
mp 15129 2652 6493
intro 15331
dne 15332
mp 6053 15330 15333
intro 15334
mp 15130 15335 2652
mp 15211 2652 15336
intro 15337
gen 15338
mp 15132 2652 15339
intro 15340
dne 15341
mp 15181 2652 15342
intro 15343
gen 15344
mp 15135 15137 15345
intro 15346
dne 15347
intro 15348
mp 875 2652 2652
intro 15350
intro 15351
mp 877 2652 15352
intro 15353
dne 15354
mp 875 15349 15355
intro 15356
mp 877 2652 6523
intro 15358
dne 15359
mp 747 15357 15360
intro 15361
mp 878 2652 2652
intro 15363
intro 15364
mp 880 2652 15365
intro 15366
dne 15367
mp 878 15362 15368
intro 15369
mp 880 2652 6539
intro 15371
dne 15372
mp 731 15370 15373
intro 15374
mp 881 15375 2652
mp 15125 2652 15376
intro 15377
gen 15378
mp 883 2652 15379
intro 15380
dne 15381
mp 15095 2652 15382
intro 15383
gen 15384
mp 886 2652 15385
intro 15386
dne 15387
intro 15388
gen 15389
gen 15390
gen 15391
gen 15392
mp 1064 15084 15393
intro 15394
imp 363 268
imp 229 15396
all 15397
+ 4553 1
= 15399 5
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15398 15404
imp 15405 89
imp 15406 89
imp 229 15407
imp 15408 89
imp 15409 89
all 15410
+ 4555 1
= 15412 5
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 271 15417
imp 15418 89
imp 15419 89
imp 229 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
spec 281 113 2652
spec 15425 5 15426
imp 1374 325
imp 1480 15428
all 15429
all 15430
imp 15431 89
imp 1585 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 699 650
imp 683 15441
all 15442
all 15443
imp 15444 89
all 15445
= 8793 5
imp 15447 89
all 15448
imp 15449 89
imp 10436 268
imp 229 15451
all 15452
imp 1374 650
imp 1480 15454
all 15455
all 15456
imp 15457 89
all 15458
imp 15459 89
imp 14836 15460
imp 15453 15461
imp 229 15462
= 6312 5
imp 15464 89
all 15465
imp 15466 89
imp 13573 650
imp 511 15468
all 15469
all 15470
imp 15471 89
all 15472
imp 15473 89
imp 15467 15474
imp 271 15475
imp 229 15476
all 15477
= 2045 521
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 518 15483
imp 15484 89
imp 15485 650
imp 511 15486
all 15487
all 15488
imp 15489 89
all 15490
imp 15491 89
imp 6320 15492
imp 271 15493
imp 229 15494
all 15495
all 15496
spec 663 127 2652
spec 15497 112 15498
spec 15478 17 15499
spec 15463 1 15500
mp 229 15501 2652
mp 15398 15502 2652
= 8793 4553
imp 15504 89
all 15505
imp 15506 89
= 1945 4555
imp 15508 89
all 15509
imp 15510 89
imp 15416 14836
imp 15511 15512
= 6312 17
imp 15514 89
all 15515
imp 15516 89
imp 108 15467
imp 15517 15518
all 15519
spec 125 127 2652
spec 15520 4551 15521
spec 15513 1 15522
= 4551 4551
spec 15505 5 2652
refl 4551
law 15526
mp 15524 15525 15527
intro 15528
mp 15507 15523 15529
mp 15403 15530 2652
mp 15450 15503 15531
imp 13573 325
imp 769 15533
all 15534
all 15535
imp 15536 89
imp 6820 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
* 563 112
s 15546
= 562 15547
imp 15548 89
all 15549
imp 15550 89
* 1 15547
+ 15552 127
= 5 15553
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
imp 15551 15558
imp 15559 89
= 127 7090
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 7088 15565
imp 15566 89
= 112 7090
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
imp 7088 15572
imp 15573 89
imp 15567 15574
imp 1480 15575
all 15576
all 15577
imp 15578 89
imp 15560 15579
imp 15580 89
imp 15581 89
all 15582
imp 10436 416
imp 229 15584
all 15585
imp 14840 497
imp 229 15587
all 15588
* 794 127
s 15590
= 169 15591
imp 15592 89
all 15593
imp 15594 89
* 1 15591
+ 15596 17
= 5 15597
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 15595 15602
imp 15603 89
= 364 521
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 518 15609
imp 15610 89
imp 15611 535
imp 769 15612
all 15613
all 15614
imp 15615 89
imp 15604 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 264 15621
imp 15589 15622
imp 493 15623
imp 264 368
imp 229 15625
all 15626
= 5 7640
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 7638 15632
imp 15633 89
= 512 692
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 689 15639
imp 15640 89
= 112 692
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 689 15646
imp 15647 89
imp 15641 15648
imp 511 15649
all 15650
all 15651
imp 15652 89
imp 15634 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 363 15658
imp 15627 15659
imp 359 15660
all 15661
spec 551 1 2652
spec 550 5 15663
spec 15662 112 15664
spec 15624 17 15665
mp 225 15666 2652
mp 15586 15667 2652
= 15412 17
imp 15669 89
all 15670
imp 15671 89
= 113 4555
imp 15673 89
all 15674
imp 15675 89
+ 519 127
= 128 15677
imp 15678 89
all 15679
imp 15680 89
+ 15677 1
= 15682 5
imp 15683 89
all 15684
imp 15685 89
imp 15686 635
imp 15681 15687
= 8793 17
imp 15689 89
all 15690
imp 15691 89
imp 108 15450
imp 15692 15693
all 15694
spec 125 17 2652
spec 15695 4553 15696
spec 15688 5 15697
+ 17 364
= 15699 4553
spec 15674 364 2652
spec 9926 364 9927
mp 15700 15701 15702
intro 15703
mp 15676 15698 15704
mp 15672 15705 2652
mp 117 15668 15706
imp 13596 325
imp 982 15708
all 15709
all 15710
imp 15711 89
imp 3122 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
spec 15718 1 2652
imp 1374 15574
imp 1480 15722
all 15723
all 15724
imp 15725 89
imp 15560 15726
imp 15727 89
spec 15540 17 2652
mp 15560 2652 2652
= 364 6429
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 6428 15735
imp 15736 89
= 127 6429
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 6428 15742
imp 15743 89
imp 15737 15744
imp 11947 15745
= 364 692
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
imp 689 15751
imp 15752 89
imp 15641 15753
imp 982 15754
all 15755
spec 15756 5 2652
spec 15746 1 15757
mp 1480 15758 2652
* 283 978
s 15760
= 7 15761
imp 15762 89
all 15763
imp 15764 89
* 1 15761
+ 15766 5
= 826 15767
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15765 15772
imp 15773 89
imp 15774 15737
imp 11947 15775
imp 13596 15641
imp 982 15777
all 15778
spec 15779 5 2652
spec 15776 1 15780
mp 1480 15781 2652
mp 1374 15782 2652
mp 15567 15759 15783
intro 15784
intro 15785
gen 15786
gen 15787
mp 15725 15730 15788
intro 15789
mp 15728 15729 15790
intro 15791
mp 15542 15721 15792
intro 15793
intro 15794
mp 15578 2652 2652
intro 15796
intro 15797
mp 15580 2652 15798
intro 15799
dne 15800
mp 15578 15795 15801
intro 15802
intro 15730
intro 15804
mp 15580 2652 15805
intro 15806
dne 15807
mp 15560 15803 15808
intro 15809
mp 15581 15810 2652
mp 15720 2652 15811
intro 15812
gen 15813
mp 15583 15707 15814
intro 15815
dne 15816
mp 15545 2652 15817
intro 15818
gen 15819
mp 15446 15532 15820
intro 15821
dne 15822
intro 15823
mp 15403 2652 2652
intro 15825
intro 15826
mp 15405 2652 15827
intro 15828
dne 15829
mp 15403 15824 15830
intro 15831
mp 15398 2652 2652
intro 15833
intro 15834
mp 15405 2652 15835
intro 15836
dne 15837
mp 15398 15832 15838
intro 15839
mp 15406 2652 2652
intro 15841
intro 15842
mp 15408 2652 15843
intro 15844
dne 15845
mp 15406 15840 15846
intro 15847
mp 229 2652 2652
intro 15849
intro 15850
mp 15408 2652 15851
intro 15852
dne 15853
mp 229 15848 15854
intro 15855
mp 15409 15856 2652
mp 15440 2652 15857
intro 15858
gen 15859
mp 15411 15427 15860
intro 15861
dne 15862
gen 15863
gen 15864
gen 15865
gen 15866
mp 716 15395 15867
intro 15868
imp 699 15574
imp 11438 15870
all 15871
all 15872
imp 15873 89
all 15874
imp 15875 89
imp 264 15876
all 15877
= 25 17
imp 15879 89
all 15880
imp 15881 89
spec 15877 5 2652
spec 92 5 2652
mp 15882 15883 15884
intro 15885
= 169 561
imp 15887 89
all 15888
imp 15889 89
imp 15890 15870
all 15891
all 15892
imp 15893 89
all 15894
imp 15895 89
imp 423 15896
imp 15877 15897
all 15898
imp 1230 651
all 15900
all 15901
imp 15902 89
all 15903
imp 15904 89
imp 8997 15905
ind 15877
= 0 318
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 307 15912
imp 15913 89
imp 7097 15914
imp 1230 15915
all 15916
all 15917
spec 15903 0 2652
mp 15918 15919 14395
intro 15920
intro 15921
mp 15906 15907 15922
mp 264 2652 2652
= 169 563
imp 15925 89
all 15926
imp 15927 89
imp 1374 535
imp 15928 15929
all 15930
all 15931
imp 15932 89
all 15933
imp 15934 89
imp 6436 89
all 15936
imp 699 89
all 15938
imp 15939 89
= 978 318
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 307 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
all 15950
spec 335 364 2652
spec 15951 127 15952
spec 15940 5 15953
imp 13573 15648
imp 1418 15955
all 15956
all 15957
imp 15958 89
all 15959
imp 15960 89
= 5 7311
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 7309 15966
imp 15967 89
imp 15753 15648
imp 683 15969
all 15970
all 15971
imp 15972 89
imp 15968 15973
imp 15974 89
imp 15975 89
all 15976
= 59 512
imp 15978 89
all 15979
imp 15980 89
imp 10436 15981
imp 229 15982
all 15983
= 5 7372
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 7370 15989
imp 15990 89
= 512 1367
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 1365 15996
imp 15997 89
= 112 1367
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 1365 16003
imp 16004 89
imp 15998 16005
imp 1480 16006
all 16007
all 16008
imp 16009 89
imp 15991 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 10436 16015
imp 15984 16016
imp 8397 16017
= 59 519
imp 16019 89
all 16020
imp 16021 89
imp 264 16022
imp 229 16023
all 16024
= 5 6275
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 6273 16030
imp 16031 89
= 519 13566
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 13564 16037
imp 16038 89
= 112 13566
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 13564 16044
imp 16045 89
imp 16039 16046
imp 511 16047
all 16048
all 16049
imp 16050 89
imp 16032 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 14840 16056
imp 16025 16057
imp 1941 16058
all 16059
= 690 521
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 518 16065
imp 16066 89
imp 16067 535
imp 511 16068
all 16069
all 16070
imp 16071 89
imp 507 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 264 16077
imp 500 16078
imp 493 16079
all 16080
all 16081
spec 551 5 2652
spec 16082 112 16083
spec 16060 17 16084
spec 16018 1 16085
mp 359 16086 2652
= 8 519
imp 16088 89
all 16089
imp 16090 89
imp 16091 15981
imp 229 16092
spec 16093 1 2652
mp 229 16094 2652
= 128 512
imp 16096 89
all 16097
imp 16098 89
= 25 364
imp 16100 89
all 16101
imp 16102 89
imp 15450 108
imp 16103 16104
spec 125 1 2652
spec 124 112 16106
spec 16105 364 16107
mp 363 16108 2652
mp 16099 16109 2652
mp 14840 16095 16110
intro 16111
intro 16112
gen 16113
mp 371 16087 16114
= 6312 127
imp 16116 89
all 16117
imp 16118 89
imp 6320 108
imp 13713 16120
spec 124 512 16106
spec 16121 112 16122
imp 7485 7624
= 8 978
imp 16125 89
all 16126
imp 16127 89
imp 1374 16128
all 16129
= 8 826
imp 16131 89
all 16132
imp 16133 89
imp 14029 16134
all 16135
all 16136
spec 556 512 2652
spec 16137 364 16138
spec 16130 17 16139
spec 16124 1 16140
mp 6436 16141 2652
mp 16091 16123 16142
mp 16119 16143 2652
mp 363 16115 16144
imp 13596 16005
imp 1781 16146
all 16147
all 16148
imp 16149 89
all 16150
imp 16151 89
spec 16150 1 2652
= 5 364
imp 16154 89
= 665 519
imp 16156 89
all 16157
imp 16158 89
= 512 14130
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 14129 16164
imp 16165 89
= 127 14130
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 14129 16171
imp 16172 89
imp 16166 16173
imp 16159 16174
= 364 13566
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
imp 13564 16180
imp 16181 89
imp 16039 16182
imp 769 16183
all 16184
spec 16185 5 2652
spec 16175 1 16186
mp 683 16187 2652
* 283 826
s 16189
= 7 16190
imp 16191 89
all 16192
imp 16193 89
* 1 16190
+ 16195 5
= 2045 16196
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
imp 16194 16201
imp 16202 89
imp 16203 16166
imp 16159 16204
imp 13620 16039
imp 769 16206
all 16207
spec 16208 5 2652
spec 16205 1 16209
mp 683 16210 2652
mp 13573 16211 2652
mp 15753 16188 16212
intro 16213
= 25 512
imp 16215 89
all 16216
imp 16217 89
spec 13715 364 13716
spec 13722 364 13723
mp 1418 16220 2652
mp 16218 16219 16221
mp 16155 16222 2652
mp 683 16214 16223
mp 15648 2652 16224
intro 16225
* 6 690
s 16227
= 169 16228
imp 16229 89
all 16230
imp 16231 89
* 1 16228
+ 16233 17
= 127 16234
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 16232 16239
imp 16240 89
subst 1323 5 364 2652 3698
* 794 978
s 16243
= 7 16244
imp 16245 89
all 16246
imp 16247 89
* 1 16244
+ 16249 5
= 826 16250
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
imp 16248 16255
imp 16256 89
* 1002 690
s 16258
= 7 16259
imp 16260 89
all 16261
imp 16262 89
* 1 16259
+ 16264 5
= 127 16265
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 16263 16270
imp 16271 89
= 562 16244
imp 16273 89
all 16274
imp 16275 89
+ 16249 127
= 826 16277
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 16276 16282
imp 16283 89
* 1002 826
s 16285
= 1955 16286
imp 16287 89
all 16288
imp 16289 89
* 1 16286
+ 16291 364
= 2045 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 16290 16297
imp 16298 89
= 7 16286
imp 16300 89
all 16301
imp 16302 89
+ 16291 5
= 2045 16304
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
imp 16311 10013
imp 16299 16312
* 1820 2045
s 16314
= 169 16315
imp 16316 89
all 16317
imp 16318 89
* 1 16315
+ 16320 17
= 935 16321
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
imp 16319 16326
imp 16327 89
= 7 16315
imp 16329 89
all 16330
imp 16331 89
+ 16320 5
= 935 16333
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
imp 16332 16338
imp 16339 89
imp 16340 104
imp 16328 16341
all 16342
* 283 935
s 16344
= 169 16345
imp 16346 89
all 16347
imp 16348 89
* 1 16345
+ 16350 17
= 770 16351
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
imp 16349 16356
imp 16357 89
= 7 16345
imp 16359 89
all 16360
imp 16361 89
+ 16350 5
= 770 16363
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 16362 16368
imp 16369 89
imp 16370 104
imp 16358 16371
all 16372
all 16373
= 2225 462
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
imp 460 16379
imp 16380 89
= 2225 617
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 616 16386
imp 16387 89
imp 16388 104
imp 16381 16389
all 16390
all 16391
all 16392
spec 630 978 2652
spec 16393 690 16394
spec 16374 364 16395
spec 16343 112 16396
spec 16313 1 16397
mp 16284 16398 2652
mp 16257 16399 2652
subst 16272 112 1 16400 2652
intro 16401
* 6 826
s 16403
= 169 16404
imp 16405 89
all 16406
imp 16407 89
* 1 16404
+ 16409 17
= 2045 16410
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 16408 16415
imp 16416 89
subst 4613 364 5 16242 5472
subst 16417 5 364 16418 2652
mp 16257 16402 16419
subst 16241 364 5 16242 16420
mp 15648 2652 16421
intro 16422
mp 16155 16226 16423
intro 16424
dne 16425
intro 16426
intro 16427
gen 16428
gen 16429
mp 15958 16153 16430
intro 16431
intro 16432
mp 15972 2652 2652
intro 16434
intro 16435
mp 15974 2652 16436
intro 16437
dne 16438
mp 15972 16433 16439
intro 16440
mp 15968 2652 2652
intro 16442
intro 16443
mp 15974 2652 16444
intro 16445
dne 16446
mp 15968 16441 16447
intro 16448
mp 15975 16449 2652
mp 16152 2652 16450
intro 16451
gen 16452
mp 15977 16145 16453
intro 16454
dne 16455
mp 15961 2652 16456
intro 16457
gen 16458
mp 15937 15954 16459
intro 16460
dne 16461
mp 15935 2652 16462
intro 16463
gen 16464
mp 15875 15924 16465
intro 16466
dne 16467
intro 16468
= 25 168
imp 16470 89
all 16471
imp 16472 89
imp 186 108
imp 16473 16474
spec 124 193 16106
spec 16475 17 16476
spec 102 1 2652
mp 102 16477 16478
mp 423 16479 2652
mp 264 16469 16480
intro 16481
intro 16482
gen 16483
mp 15899 15923 16484
mp 15878 15886 16485
intro 16486
intro 16487
intro 16488
gen 16489
gen 16490
gen 16491
gen 16492
mp 664 15869 16493
intro 16494
+ 470 5
= 16496 364
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 616 16501
imp 16502 89
+ 470 17
= 16504 364
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 460 16509
imp 16510 89
* 7305 1
+ 16512 112
= 16513 512
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
imp 7429 16518
imp 16519 89
+ 16512 5
= 16521 512
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 7489 16526
imp 16527 89
imp 16528 1178
imp 16520 16529
* 7366 1
+ 16531 17
= 16532 519
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 7370 16537
imp 16538 89
= 7 7366
imp 16540 89
all 16541
imp 16542 89
+ 16531 5
= 16544 519
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16543 16549
imp 16550 89
imp 16551 104
imp 16539 16552
all 16553
= 587 690
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 586 16559
imp 16560 89
= 289 690
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 287 16566
imp 16567 89
imp 16568 104
imp 16561 16569
all 16570
all 16571
spec 606 127 2652
spec 16572 302 16573
spec 16554 5 16574
spec 16530 1 16575
imp 7497 16528
* 514 1
+ 16578 5
= 16579 519
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 518 16584
imp 16585 89
imp 528 16586
all 16587
= 690 318
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 307 16593
imp 16594 89
= 309 690
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 307 16600
imp 16601 89
imp 16595 16602
all 16603
all 16604
spec 611 127 2652
spec 16605 112 16606
spec 16588 17 16607
spec 16577 5 16608
mp 469 16609 2652
mp 16511 16576 16610
spec 16577 1 16608
mp 624 16612 2652
mp 16503 16611 16613
intro 16614
intro 16615
gen 16616
gen 16617
gen 16618
gen 16619
gen 16620
mp 631 16495 16621
intro 16622
mp 307 2652 2652
intro 16624
intro 16625
mp 324 2652 16626
intro 16627
dne 16628
mp 307 2652 16629
mp 322 2652 2652
intro 16631
intro 16632
mp 324 2652 16633
intro 16634
dne 16635
spec 16506 1 2652
* 428 5
+ 16638 17
= 16639 1
subst 5475 127 318 2652 5477
= 16639 42
= 470 461
spec 66 303 2652
spec 16643 1 16644
refl 309
law 16646
subst 16642 308 317 16645 16647
subst 16640 318 127 16641 16648
mp 310 16637 16649
intro 16650
mp 16508 2652 16651
intro 16652
gen 16653
mp 321 16636 16654
intro 16655
dne 16656
mp 313 16630 16657
intro 16658
intro 16659
gen 16660
gen 16661
gen 16662
gen 16663
mp 612 16623 16664
intro 16665
imp 573 89
all 16667
+ 568 17
= 569 16669
= 14954 5479
imp 16671 14697
spec 14959 17 14960
spec 16672 568 16673
+ 12551 127
= 16675 1
* 563 1
+ 16677 112
+ 12551 112
= 16678 16679
imp 264 1178
imp 121 16681
spec 214 5 2652
spec 16682 1 16683
= 665 563
imp 16685 89
all 16686
imp 16687 89
= 562 794
imp 16689 89
all 16690
imp 16691 89
+ 1500 112
= 16693 512
+ 16677 127
= 16695 512
imp 16696 204
imp 16694 16697
imp 16692 16698
= 1955 1002
imp 16700 89
all 16701
imp 16702 89
+ 795 127
= 16704 519
* 794 1
+ 16706 364
= 16707 519
imp 16708 204
imp 16705 16709
imp 16703 16710
all 16711
= 3110 1820
imp 16713 89
all 16714
imp 16715 89
+ 1003 364
= 16717 690
* 1002 1
+ 16719 17
= 16720 690
imp 16721 204
imp 16718 16722
imp 16716 16723
all 16724
all 16725
= 562 2490
imp 16727 89
all 16728
imp 16729 89
+ 2808 112
= 16731 978
* 1820 1
+ 16733 17
= 16734 978
imp 16735 204
imp 16732 16736
imp 16730 16737
all 16738
all 16739
all 16740
all 14889
spec 581 364 2652
spec 16742 127 16743
spec 16741 17 16744
spec 16726 112 16745
spec 16712 1 16746
spec 16699 5 16747
mp 16688 16748 2652
mp 573 16749 2652
mp 570 16750 2652
mp 108 16684 16751
= 1955 794
imp 16753 89
all 16754
imp 16755 89
= 16675 512
= 16678 512
imp 16758 264
imp 16757 16759
imp 16756 16760
= 3110 1002
imp 16762 89
all 16763
imp 16764 89
+ 795 364
= 16766 519
+ 16706 127
= 16768 519
imp 16769 204
imp 16767 16770
imp 16765 16771
all 16772
= 5509 1820
imp 16774 89
all 16775
imp 16776 89
+ 1003 512
= 16778 690
imp 16779 16722
imp 16777 16780
all 16781
all 16782
spec 16741 112 16744
spec 16783 17 16784
spec 16773 5 16785
spec 16761 1 16786
mp 567 16787 2652
mp 570 16788 2652
mp 573 16789 2652
mp 204 16752 16790
subst 1323 5 1 16791 3698
subst 4612 1 5 16792 4628
refl 16669
law 16794
subst 16680 5 1 16793 16795
= 1 16693
refl 572
law 16798
subst 16797 572 364 2652 16799
subst 8789 572 16669 16796 16800
subst 16676 364 16669 16801 2652
mp 16670 16674 16802
mp 12223 2652 16803
intro 16804
gen 16805
mp 16668 2652 16806
intro 16807
dne 16808
mp 37 2652 16809
intro 16810
gen 16811
mp 590 2652 16812
intro 16813
dne 16814
intro 16815
mp 598 2652 2652
intro 16817
intro 16818
mp 600 2652 16819
intro 16820
dne 16821
mp 598 16816 16822
intro 16823
mp 287 2652 2652
intro 16825
intro 16826
mp 600 2652 16827
intro 16828
dne 16829
mp 287 16824 16830
intro 16831
mp 601 16832 2652
intro 16833
mp 591 2652 2652
intro 16835
intro 16836
mp 593 2652 16837
intro 16838
dne 16839
mp 591 16834 16840
intro 16841
intro 13132
intro 16843
mp 593 2652 16844
intro 16845
dne 16846
mp 586 16842 16847
intro 16848
mp 594 16849 2652
intro 16850
intro 16851
gen 16852
gen 16853
gen 16854
gen 16855
mp 607 16666 16856
intro 16857
s 16675
+ 16859 1
= 16860 16675
imp 16861 89
all 16862
imp 16863 89
spec 181 569 2652
+ 16693 1
= 16866 16675
imp 16867 89
all 16868
imp 16869 89
= 16860 16693
imp 16871 89
all 16872
imp 16873 89
+ 6039 364
s 16875
+ 16876 1
* 794 17
+ 16878 127
= 16877 16879
imp 16880 89
all 16881
imp 16882 89
+ 16879 1
= 16884 5
imp 16885 89
all 16886
imp 16887 89
= 16877 5
imp 16889 89
all 16890
imp 16891 89
imp 16888 16892
imp 16883 16893
* 1002 127
+ 16895 512
s 16896
+ 16897 1
= 16898 17
imp 16899 89
all 16900
imp 16901 89
= 16898 5
imp 16903 89
all 16904
imp 16905 89
imp 108 16906
imp 16902 16907
all 16908
s 569
spec 125 16910 2652
spec 16909 572 16911
spec 16894 569 16912
+ 12551 563
+ 16914 1
= 16915 16693
imp 16916 89
all 16917
imp 16918 89
= 16860 16914
imp 16920 89
all 16921
imp 16922 89
+ 6039 794
= 16877 16924
imp 16925 89
all 16926
imp 16927 89
+ 16924 1
= 16929 5
imp 16930 89
all 16931
imp 16932 89
imp 16933 16892
imp 16928 16934
+ 568 561
spec 16909 16936 16911
spec 16935 572 16937
+ 12551 561
+ 16939 1
= 16940 16914
imp 16941 89
all 16942
imp 16943 89
= 16860 16939
imp 16945 89
all 16946
imp 16947 89
+ 6039 563
= 16877 16949
imp 16950 89
all 16951
imp 16952 89
+ 16949 1
= 16954 5
imp 16955 89
all 16956
imp 16957 89
imp 16958 16892
imp 16953 16959
+ 568 283
spec 16909 16961 16911
spec 16960 16936 16962
= 16910 16961
= 16859 1
imp 16965 16892
spec 110 16910 2652
spec 16966 16961 16967
= 1 16939
addS 568 112
law 16970
refl 16961
law 16972
subst 16969 16961 16910 16971 16973
mp 16964 16968 16974
mp 16948 16963 16975
+ 12551 1
= 16977 12551
imp 16978 89
all 16979
imp 16980 89
+ 6039 1
= 16982 6039
imp 16983 89
all 16984
imp 16985 89
+ 6039 5
= 16954 16987
imp 16988 89
all 16989
imp 16990 89
imp 11227 16991
imp 16986 16992
+ 16895 1
= 16994 16895
imp 16995 89
all 16996
imp 16997 89
+ 16895 17
+ 16999 1
+ 16895 5
= 17000 17001
imp 17002 89
all 17003
imp 17004 89
imp 108 17005
imp 16998 17006
all 17007
+ 13855 1
= 17009 112
imp 17010 89
all 17011
imp 17012 89
+ 13855 17
+ 17014 1
= 17015 135
imp 17016 89
all 17017
imp 17018 89
imp 108 17019
imp 17013 17020
all 17021
all 17022
spec 144 568 2652
spec 17023 568 17024
spec 17008 283 17025
spec 16993 561 17026
spec 92 568 2652
mp 16981 17027 17028
mp 567 17029 2652
mp 16944 16976 17030
mp 16923 16938 17031
+ 1500 1
= 17033 16693
imp 17034 89
all 17035
imp 17036 89
= 16915 1500
imp 17038 89
all 17039
imp 17040 89
= 16929 16878
imp 17042 89
all 17043
imp 17044 89
+ 16878 1
= 17046 5
imp 17047 89
all 17048
imp 17049 89
imp 17050 16933
imp 17045 17051
+ 16895 1002
+ 17053 1
= 17054 17
imp 17055 89
all 17056
imp 17057 89
= 17054 5
imp 17059 89
all 17060
imp 17061 89
imp 108 17062
imp 17058 17063
all 17064
spec 125 16936 2652
spec 17065 571 17066
spec 17052 572 17067
* 563 168
+ 17069 1
= 17070 1500
imp 17071 89
all 17072
imp 17073 89
= 16915 17069
imp 17075 89
all 17076
imp 17077 89
* 794 283
= 16929 17079
imp 17080 89
all 17081
imp 17082 89
+ 17079 1
= 17084 5
imp 17085 89
all 17086
imp 17087 89
imp 17088 16933
imp 17083 17089
* 561 6
spec 17065 17091 17066
spec 17090 571 17092
= 16936 17091
= 16914 1
imp 17095 16933
spec 110 16936 2652
spec 17096 17091 17097
= 1 17069
mulS 561 5
law 17100
refl 17091
law 17102
subst 17099 17091 16936 17101 17103
mp 17094 17098 17104
mp 17078 17093 17105
= 17084 795
imp 17107 89
all 17108
imp 17109 89
imp 6330 17110
imp 12847 17111
= 5509 1002
imp 17113 89
all 17114
imp 17115 89
+ 9738 1
= 17117 1003
imp 17118 89
all 17119
imp 17120 89
imp 108 17121
imp 17116 17122
all 17123
= 7676 112
imp 17125 89
all 17126
imp 17127 89
+ 7837 1
= 17129 148
imp 17130 89
all 17131
imp 17132 89
imp 108 17133
imp 17128 17134
all 17135
all 17136
spec 157 561 2652
spec 17137 561 17138
spec 17124 6 17139
spec 17112 1 17140
mp 12843 17141 12878
mp 186 17142 2652
mp 17074 17106 17143
mp 17041 17068 17144
= 572 572
spec 17035 17 2652
mp 17146 17147 16799
intro 17148
mp 17037 17145 17149
mp 16919 17032 17150
mp 16874 16913 17151
= 572 569
= 16693 1
imp 17154 16888
spec 110 572 2652
spec 17155 569 17156
= 1 16675
refl 569
law 17159
subst 17158 569 364 2652 17160
subst 17154 364 569 17161 2652
mp 17153 17157 17162
mp 16870 17152 17163
mp 16864 16865 17164
intro 17165
mp 186 17166 11300
intro 17167
dne 17168
intro 17169
intro 17170
intro 17171
gen 17172
gen 17173
gen 17174
gen 17175
gen 17176
gen 17177
mp 582 16858 17178
intro 17179
imp 4612 89
spec 209 5 7625
imp 272 264
spec 206 5 2652
spec 17183 1 17184
mp 200 17185 2652
mp 204 17182 17186
imp 1178 121
spec 110 5 2652
spec 17188 1 17189
subst 4612 1 5 2652 4628
mp 104 17190 17191
mp 108 2652 17192
intro 17193
mp 17181 17187 17194
intro 17195
gen 17196
gen 17197
mp 560 17180 17198
intro 17199
+ 5 317
= 17201 127
spec 16101 317 2652
* 5 428
+ 17 17204
= 17205 1
spec 5820 317 5821
subst 17206 318 127 16641 17207
mp 17202 17203 17208
intro 17209
mp 16103 2652 17210
intro 17211
gen 17212
mp 321 16636 17213
intro 17214
dne 17215
intro 17216
gen 17217
gen 17218
gen 17219
gen 17220
mp 557 17200 17221
intro 17222
s 14913
* 17224 1
* 7305 17
s 17226
= 17225 17227
imp 17228 89
all 17229
imp 17230 89
imp 1195 17231
all 17232
imp 17233 89
all 17234
imp 204 368
imp 229 17236
all 17237
* 6 512
s 17239
* 17240 1
* 6216 17
s 17242
= 17241 17243
imp 17244 89
all 17245
imp 17246 89
imp 423 17247
all 17248
imp 17249 89
all 17250
imp 17251 89
imp 17238 17252
imp 359 17253
spec 442 17 2652
spec 17254 5 17255
mp 493 17256 2652
mp 500 17257 2652
= 5 7430
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
imp 7429 17263
imp 17264 89
imp 699 15648
imp 683 17266
all 17267
all 17268
imp 17269 89
imp 17265 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
s 16638
* 427 364
+ 17277 17
* 17276 17278
+ 364 17279
= 17280 462
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
imp 460 17285
imp 17286 89
* 7366 112
s 17288
* 7365 519
+ 17290 127
* 17289 17291
+ 519 17292
= 17293 521
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
imp 518 17298
imp 17299 89
imp 528 17300
imp 511 17301
all 17302
all 17303
imp 17304 89
imp 17287 17305
imp 17306 89
s 308
* 302 127
+ 17309 5
* 17308 17310
+ 127 17311
spec 17273 17312 2652
= 25 427
imp 17314 89
all 17315
imp 17316 89
imp 121 13721
spec 175 5 2652
spec 17318 302 17319
= 128 427
imp 17321 89
all 17322
imp 17323 89
= 25 127
imp 17325 89
all 17326
imp 17327 89
imp 15450 121
imp 14828 17329
spec 8885 112 8886
spec 17330 302 17331
mp 17328 17332 2652
= 14415 427
imp 17334 89
all 17335
imp 17336 89
= 128 7255
imp 17338 89
all 17339
imp 17340 89
= 8793 14531
imp 17342 89
all 17343
imp 17344 89
= 14532 5
imp 17346 89
all 17347
imp 17348 89
imp 17349 15450
imp 17345 17350
= 1945 17
imp 17352 89
all 17353
imp 17354 89
imp 108 14836
imp 17355 17356
all 17357
spec 125 112 2652
spec 17358 6200 17359
spec 17351 302 17360
= 112 6200
imp 10013 15450
spec 110 112 2652
spec 17363 6200 17364
= 1 7255
refl 6200
law 17367
subst 17366 6200 112 14558 17368
mp 17362 17365 17369
mp 17341 17361 17370
= 14532 568
imp 17372 89
all 17373
imp 17374 89
imp 15450 17375
imp 14790 17376
= 216 563
imp 17378 89
all 17379
imp 17380 89
= 14428 1500
imp 17382 89
all 17383
imp 17384 89
imp 108 17385
imp 17381 17386
all 17387
= 14428 148
imp 17389 89
all 17390
imp 17391 89
imp 108 17392
imp 493 17393
all 17394
all 17395
spec 157 51 2652
spec 17396 168 17397
spec 17388 112 17398
spec 17377 112 17399
spec 220 17 2652
mp 14786 17400 17401
spec 92 112 2652
mp 11141 17402 17403
mp 17337 17371 17404
mp 17324 17333 17405
mp 17317 17320 17406
mp 460 2652 17407
* 1 17310
+ 17409 127
* 17410 303
+ 17411 5
= 17312 17412
spec 17282 17410 2652
s 470
* 17415 17278
+ 364 17416
* 1 17278
+ 17418 364
* 17419 428
+ 17420 17
= 17417 17421
s 16512
* 7304 512
+ 17424 5
* 17423 17425
+ 512 17426
* 1 17425
+ 17428 512
* 17429 7305
+ 17430 5
= 17427 17431
all 17432
s 16531
* 7365 17
+ 17435 5
* 17434 17436
+ 17 17437
* 1 17436
+ 17439 17
* 17440 7366
+ 17441 5
= 17438 17442
all 17443
all 17444
spec 455 302 2652
spec 17445 127 17446
spec 17433 5 17447
spec 17422 1 17448
mp 17413 17414 17449
intro 17450
mp 17284 17408 17451
intro 17452
mp 17287 2652 17453
= 16578 17292
imp 17455 89
all 17456
imp 17457 89
* 6269 1
= 17459 5
imp 17460 89
all 17461
imp 17462 89
= 5482 6275
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
imp 6273 17468
imp 17469 89
imp 17463 17470
imp 6282 17471
+ 17424 112
* 17227 17473
= 169 14038
imp 17475 89
all 17476
imp 17477 89
+ 14043 17
= 978 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17478 17484
imp 17485 89
* 14038 1
= 17487 5
imp 17488 89
all 17489
imp 17490 89
= 3021 17479
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
imp 17478 17496
imp 17497 89
imp 17491 17498
imp 17486 17499
all 17500
= 169 15761
imp 17502 89
all 17503
imp 17504 89
+ 15766 17
= 826 17506
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
imp 17505 17511
imp 17512 89
* 15761 1
= 17514 5
imp 17515 89
all 17516
imp 17517 89
+ 826 5
= 17519 17506
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
imp 17505 17524
imp 17525 89
imp 17518 17526
imp 17513 17527
all 17528
all 17529
= 2045 462
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 460 17535
imp 17536 89
+ 2045 5
= 17538 462
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
imp 460 17543
imp 17544 89
imp 474 17545
imp 17537 17546
all 17547
all 17548
all 17549
spec 488 512 2652
spec 17550 364 17551
spec 17530 5 17552
spec 17501 1 17553
spec 17472 17474 17554
mp 528 17555 2652
= 16578 17289
imp 17557 89
all 17558
imp 17559 89
* 794 519
s 17561
* 17562 127
s 17563
= 17459 17564
imp 17565 89
all 17566
imp 17567 89
* 17564 5
= 17459 17569
imp 17570 89
all 17571
imp 17572 89
imp 17568 17573
= 17487 17
imp 17575 89
all 17576
imp 17577 89
= 17487 69
imp 17579 89
all 17580
imp 17581 89
imp 17578 17582
all 17583
spec 249 17224 2652
spec 17584 17227 17585
spec 17574 17473 17586
* 6 519
s 17588
* 17589 1
= 17590 17564
imp 17591 89
all 17592
imp 17593 89
imp 2129 17594
spec 17595 5 2652
mp 511 17596 2652
mp 17560 17587 17597
mp 17458 17556 17598
intro 17599
intro 17600
gen 17601
gen 17602
mp 17304 17454 17603
intro 17604
mp 17307 17313 17605
intro 17606
mp 17275 2652 17607
intro 17608
gen 17609
mp 17235 17258 17610
intro 17611
dne 17612
intro 17613
intro 17614
intro 17615
gen 17616
gen 17617
gen 17618
gen 17619
mp 552 17223 17620
intro 17621
mp 460 2652 2652
intro 17623
intro 17624
mp 468 2652 17625
intro 17626
dne 17627
mp 460 2652 17628
mp 466 2652 2652
intro 17630
intro 17631
mp 468 2652 17632
intro 17633
dne 17634
= 5118 7430
imp 17636 89
all 17637
imp 17638 89
= 16512 17
imp 17640 89
all 17641
+ 7371 127
= 3104 17643
imp 17644 89
all 17645
imp 17646 89
* 8 7305
+ 17648 112
= 5118 17649
spec 17645 8 2652
* 18 7366
+ 17652 127
= 5479 17653
* 5 7305
+ 17655 112
subst 4620 512 17656 2652 10765
* 17 7366
+ 17658 127
+ 17659 1
= 17660 17653
* 7366 5
= 1 17662
refl 16512
law 17664
subst 17663 16512 17 2652 17665
subst 1678 17 16512 17666 4740
+ 17659 17662
= 17668 1
* 127 364
* 1 17670
* 5 17670
+ 1328 112
+ 17672 17673
+ 5 17674
+ 8905 17675
+ 17671 17676
+ 1 17677
= 1 17653
= 17653 1
+ 17672 1328
+ 5 17681
+ 8905 17682
+ 17671 17683
+ 1 17684
+ 17685 112
* 364 512
* 5 17687
* 17 17687
+ 17689 9749
+ 17 17690
+ 1231 17691
+ 17688 17692
+ 5 17693
+ 17694 127
= 17695 1
+ 17684 112
+ 1 17697
+ 17693 127
+ 5 17699
= 17700 8
= 17699 1
+ 17683 112
+ 17671 17703
+ 17692 127
+ 17688 17705
+ 17688 1
= 17706 17707
= 17705 1
+ 17682 112
+ 8905 17710
+ 17691 127
+ 1231 17712
= 17713 9990
= 17712 1
+ 17681 112
+ 5 17716
+ 17690 127
+ 17 17718
= 17719 25
+ 17690 1
+ 9749 1
+ 17689 17722
= 17721 17723
* 512 519
* 112 17725
+ 17726 5
+ 17727 1
+ 17726 8
= 17728 17729
all 17730
spec 23 17672 2652
spec 17731 1328 17732
spec 17724 112 17733
refl 17717
law 17735
subst 17720 17716 17674 17734 17736
+ 17691 1
+ 17 17721
= 17738 17739
spec 5851 17681 5852
spec 17740 112 17741
subst 17715 17717 17675 17737 17742
refl 17711
law 17744
subst 17714 17710 17675 17743 17745
+ 17692 1
+ 1231 17738
= 17747 17748
+ 9757 5
+ 17750 1
+ 9757 8
= 17751 17752
all 17753
spec 23 8905 2652
spec 17754 17682 17755
spec 17749 112 17756
subst 17709 17711 17676 17746 17757
refl 17704
law 17759
subst 17708 17703 17676 17758 17760
+ 17693 1
+ 17688 17747
= 17762 17763
* 17 17725
+ 17765 5
+ 17766 1
+ 17765 8
= 17767 17768
all 17769
spec 23 17671 2652
spec 17770 17683 17771
spec 17764 112 17772
subst 17702 17704 17677 17761 17773
refl 17698
law 17775
subst 17701 17697 17677 17774 17776
+ 17694 1
+ 5 17762
= 17778 17779
spec 23 1 2652
spec 22 17684 17781
spec 17780 112 17782
subst 17696 17698 17678 17777 17783
= 17653 14954
= 17652 1
+ 17670 364
+ 51 17787
* 13 17788
+ 17687 512
+ 51 17790
* 5795 17791
= 17792 1
+ 17671 8905
+ 1 17794
+ 17795 17682
+ 17688 1231
+ 5 17797
+ 17798 17691
= 17799 1
+ 17794 17682
+ 1 17801
+ 17797 17691
+ 5 17803
= 17804 8
+ 17797 1
+ 17688 9990
= 17806 17807
spec 17770 8905 17771
spec 17808 17682 17809
refl 17802
law 17811
subst 17805 17801 17684 17810 17812
+ 17798 1
+ 5 17806
= 17814 17815
spec 22 17794 17781
spec 17816 17682 17817
subst 17800 17802 17685 17813 17818
* 1 17788
* 5 17788
+ 17820 17821
* 5 17791
* 17 17791
+ 17823 17824
= 17825 1
+ 17795 17821
+ 17798 17824
= 17828 17814
= 17824 1
* 5 51
* 5 17787
+ 17831 17832
* 17 17790
+ 11476 17834
= 17835 1
+ 5 17832
+ 17 17834
= 17838 25
+ 17687 1
* 17 17840
+ 17689 70
= 17841 17842
* 112 8
+ 148 238
= 17844 17845
all 17846
spec 74 5 2652
spec 17847 17670 17848
spec 17843 364 17849
refl 17837
law 17851
subst 17839 17832 17681 17850 17852
+ 1 17834
= 17835 17854
spec 53 5 2652
refl 17833
law 17857
subst 17855 17831 5 17856 17858
subst 17836 17837 17682 17853 17859
* 17 216
+ 11476 70
= 17861 17862
spec 17847 51 17848
spec 17863 17787 17864
subst 17830 17833 17682 17860 17865
refl 17827
law 17867
subst 17829 17821 17682 17866 17868
+ 1 17824
= 17825 17870
= 17823 1
* 1 17787
+ 52 17873
* 5 17790
+ 17831 17875
= 17876 1
+ 1 17873
+ 5 17875
= 17879 8
* 5 17840
+ 17688 59
= 17881 17882
spec 74 1 2652
spec 73 17670 17884
spec 17883 364 17885
refl 17878
law 17887
subst 17880 17873 17794 17886 17888
+ 1 17875
= 17876 17890
spec 53 1 2652
refl 17874
law 17893
subst 17891 52 1 17892 17894
subst 17877 17878 17795 17889 17895
* 5 216
+ 17831 59
= 17897 17898
spec 73 51 17884
spec 17899 17787 17900
subst 17872 17874 17795 17896 17901
refl 17822
law 17903
subst 17871 17820 17795 17902 17904
subst 17826 17827 17796 17869 17905
* 5795 1
+ 59 70
= 17907 17908
spec 80 1 2652
spec 79 5 17910
spec 17909 17788 17911
subst 17793 17822 17796 17906 17912
subst 17793 17796 17685 17819 17913
* 13 7305
* 5795 7366
= 17916 17907
= 7366 1
+ 17787 51
+ 17790 51
= 17920 1
+ 17670 4064
+ 17687 216
+ 51 17840
= 17923 17924
+ 17725 8
+ 17725 1
+ 5 17927
= 17926 17928
all 17929
spec 34 17670 2652
spec 17930 51 17931
spec 17925 364 17932
+ 17670 4108
+ 17687 4113
= 17935 17840
refl 17934
law 17937
subst 17936 4108 4064 4112 17938
+ 17790 1
+ 17687 1945
= 17940 17941
+ 17725 5
+ 17943 1
= 17944 17926
all 17945
spec 23 17670 2652
spec 17946 364 17947
spec 17942 51 17948
subst 17921 17934 17922 17939 17949
subst 17921 17922 17788 17933 17950
s 17787
= 1 17920
+ 17787 0
s 17954
+ 17790 0
s 17956
= 17957 193
add0 17787
law 17959
refl 17955
law 17961
subst 17958 17954 17787 17960 17962
addS 17787 0
law 17964
subst 17921 17955 17952 17963 17965
refl 17919
law 17967
subst 17953 17919 17952 17966 17968
= 7366 193
= 7365 1
* 1942 364
* 4064 512
= 17973 1
+ 364 17670
spec 4110 17670 4111
+ 14531 17670
* 51 512
+ 17978 17687
+ 1 17687
= 17979 17980
spec 56 364 2652
refl 17977
law 17983
subst 17981 14531 364 17982 17984
* 4064 1
+ 55 8904
= 17986 17987
spec 9819 127 9820
spec 17988 364 17989
subst 17974 17977 17975 17985 17990
subst 17974 17975 17787 17976 17991
= 7365 3713
refl 7304
law 17994
subst 17993 561 1942 8814 17995
subst 17971 17972 17787 17992 17996
refl 7305
law 17998
subst 17970 7304 17787 17997 17999
subst 17918 17952 17919 17969 18000
subst 17918 17919 17788 17951 18001
refl 17915
law 18003
subst 17917 7305 17788 18002 18004
= 17652 7371
refl 17648
law 18007
subst 18006 8 13 5822 18008
subst 17786 17915 17789 18005 18009
subst 17786 17789 17685 17914 18010
refl 17649
law 18012
subst 17785 17648 17685 18011 18013
subst 17680 17686 17678 17784 18014
subst 17679 17649 17678 18015 18013
+ 17675 17795
+ 9749 127
+ 17689 18018
+ 17 18019
+ 18020 17798
= 18021 1
+ 8905 17674
+ 17671 18023
+ 1 18024
+ 5 18025
+ 1231 18019
+ 17688 18027
+ 5 18028
+ 17 18029
= 18030 1
+ 5 18024
+ 1 18032
+ 17 18028
+ 5 18034
= 18035 8
= 18034 1
+ 5 18023
+ 17671 18038
+ 17 18027
+ 17688 18040
= 18041 17707
+ 17 9990
+ 1231 25
= 18043 18044
spec 5836 8905 5837
spec 18045 17674 18046
refl 18039
law 18048
subst 18042 18038 17676 18047 18049
+ 17 17707
+ 17688 25
= 18051 18052
spec 5836 17671 5837
spec 18053 18023 18054
subst 18037 18039 17677 18050 18055
refl 18033
law 18057
subst 18036 18032 17677 18056 18058
spec 32 18024 5838
subst 18031 18033 17678 18059 18060
+ 17674 17795
+ 5 18062
+ 18019 17798
+ 17 18064
= 18065 25
= 18064 1
+ 8905 17673
+ 17671 18068
+ 1 18069
+ 17672 18070
+ 1231 18018
+ 17688 18072
+ 5 18073
+ 17689 18074
= 18075 1
+ 17672 18069
+ 1 18077
+ 17689 18073
+ 5 18079
= 18080 8
= 18079 1
+ 17672 18068
+ 17671 18083
+ 17689 18072
+ 17688 18085
= 18086 17707
+ 17689 9990
+ 17689 1
+ 1231 18089
= 18088 18090
+ 17726 1
+ 5 18092
= 17729 18093
all 18094
spec 34 17672 2652
spec 18095 8905 18096
spec 18091 17673 18097
refl 18084
law 18099
subst 18087 18083 18023 18098 18100
+ 17689 17707
+ 17688 18089
= 18102 18103
spec 18095 17671 18096
spec 18104 18068 18105
subst 18082 18084 18024 18101 18106
refl 18078
law 18108
subst 18081 18077 18024 18107 18109
+ 17689 8
+ 5 18089
= 18111 18112
spec 18095 1 18096
spec 18113 18069 18114
subst 18076 18078 18025 18110 18115
+ 17673 17795
+ 17672 18117
+ 18018 17798
+ 17689 18119
= 18120 18089
= 18119 1
+ 8905 112
+ 17671 18123
+ 1 18124
+ 1328 18125
+ 1231 127
+ 17688 18127
+ 5 18128
+ 9749 18129
= 18130 1
+ 1328 18124
+ 1 18132
+ 9749 18128
+ 5 18134
= 18135 8
= 18134 1
+ 1328 18123
+ 17671 18138
+ 9749 18127
+ 17688 18140
= 18141 17707
+ 9749 9990
+ 1231 17722
= 18143 18144
+ 9756 8
+ 5 9766
= 18146 18147
all 18148
spec 34 1328 2652
spec 18149 8905 18150
spec 18145 112 18151
refl 18139
law 18153
subst 18142 18138 18068 18152 18154
+ 9749 17707
+ 17688 17722
= 18156 18157
spec 18149 17671 18150
spec 18158 18123 18159
subst 18137 18139 18069 18155 18160
refl 18133
law 18162
subst 18136 18132 18069 18161 18163
+ 9749 8
+ 5 17722
= 18165 18166
spec 18149 1 18150
spec 18167 18124 18168
subst 18131 18133 18070 18164 18169
+ 112 17795
+ 1328 18171
+ 127 17798
+ 9749 18173
= 18174 17722
= 18173 1
+ 112 17794
+ 1 18177
+ 127 17797
+ 5 18179
= 18180 8
= 18179 1
+ 112 8905
+ 17671 18183
+ 127 1231
+ 17688 18185
= 18186 17707
= 128 14954
spec 15 112 2652
spec 18188 8905 18189
refl 18184
law 18191
subst 18187 18183 18123 18190 18192
+ 127 17707
+ 17688 128
= 18194 18195
+ 364 8
+ 5 8793
= 18197 18198
all 18199
spec 34 112 2652
spec 18200 17671 18201
spec 18196 8905 18202
subst 18182 18184 18124 18193 18203
refl 18178
law 18205
subst 18181 18177 18124 18204 18206
+ 127 8
+ 5 128
= 18208 18209
spec 18200 1 18201
spec 18210 17794 18211
subst 18176 18178 18125 18207 18212
refl 18172
law 18214
subst 18175 18171 18125 18213 18215
+ 18018 1
+ 9749 128
= 18217 18218
+ 9756 5
+ 18220 1
= 18221 18146
all 18222
spec 23 1328 2652
spec 18223 112 18224
spec 18219 17795 18225
subst 18122 18172 18126 18216 18226
subst 18122 18126 18070 18170 18227
refl 18118
law 18229
subst 18121 18117 18070 18228 18230
+ 18019 1
+ 17689 18217
= 18232 18233
spec 17731 17673 17732
spec 18234 17795 18235
subst 18067 18118 18071 18231 18236
subst 18067 18071 18025 18116 18237
refl 18063
law 18239
subst 18066 18062 18025 18238 18240
+ 18020 1
+ 17 18232
= 18242 18243
spec 5851 17674 5852
spec 18244 17795 18245
subst 18022 18063 18026 18241 18246
subst 18022 18026 17678 18061 18247
+ 17675 16512
+ 18020 17662
= 18250 18242
= 17662 1
* 17788 1
* 17791 5
= 18254 1
* 17787 1
+ 55 18256
* 17790 5
+ 717 18258
= 18259 1
+ 1 18256
+ 5 18258
= 18262 8
= 18258 1
* 17670 1
+ 18265 8904
* 17687 5
+ 18267 8422
= 18268 1
+ 17671 8904
+ 17688 8422
= 18271 17707
spec 3714 1 3715
refl 18270
law 18274
subst 18272 8904 8905 18273 18275
+ 1 8422
= 18268 18277
= 18267 1
* 127 8905
* 364 1231
= 18281 1
* 11031 364
* 1328 1
* 5 8904
= 18284 18285
spec 86 1 2652
spec 85 127 18287
spec 18286 364 18288
* 11496 364
* 3094 512
= 18291 3713
spec 8906 1 8907
refl 18290
law 18294
subst 18292 11496 11031 18293 18295
= 1 18291
* 3094 1
* 364 59
= 18298 18299
* 8422 1
* 512 59
= 18301 18302
all 18303
spec 86 127 2652
spec 18304 1 18305
spec 18300 364 18306
subst 18297 18290 18280 18307 18295
subst 18282 18290 18283 18296 18308
subst 18282 18283 17671 18289 18309
* 127 8904
* 364 8422
= 18312 8904
refl 18311
law 18314
subst 18313 8904 8905 18273 18315
* 17687 1
* 364 3108
= 18317 18318
spec 18304 364 18305
spec 18319 1 18320
subst 18279 18311 18280 18316 18321
subst 18279 18280 17671 18310 18322
refl 18266
law 18324
subst 18278 18265 17671 18323 18325
subst 18269 18270 17794 18276 18326
* 17790 1
+ 18317 3108
= 18328 18329
* 17943 1
* 17725 1
+ 18332 59
= 18331 18333
all 18334
spec 80 17670 2652
spec 18335 364 18336
spec 18330 1 18337
subst 18264 18266 17794 18327 18338
refl 18261
law 18340
subst 18263 18256 17794 18339 18341
+ 1 18258
= 18259 18343
spec 56 1 2652
refl 18257
law 18346
subst 18344 55 1 18345 18347
subst 18260 18261 17795 18342 18348
* 17791 1
+ 55 18328
= 18350 18351
spec 9819 17787 9820
spec 18352 1 18353
subst 18255 18257 17795 18349 18354
= 17662 64
subst 18356 7305 17788 18002 17665
subst 18252 18253 17795 18355 18357
refl 18249
law 18359
subst 18251 16512 17795 18358 18360
+ 1 17662
= 17668 18362
= 17659 1
= 17659 14954
= 17658 1
= 17658 70
refl 17655
law 18368
subst 18367 7305 17788 18002 18369
subst 18366 17821 17682 17866 18370
refl 17656
law 18372
subst 18365 17655 17682 18371 18373
subst 18364 17710 17675 17743 18374
+ 17656 16512
refl 18376
law 18377
subst 18363 17656 17675 18375 18378
subst 17669 18249 18017 18361 18379
subst 17669 18017 17678 18248 18380
subst 17669 17678 17649 18016 18381
subst 17661 16512 17 17667 18382
subst 17654 17656 512 17657 18383
mp 17650 17651 18384
intro 18385
mp 17647 2652 18386
intro 18387
gen 18388
mp 17642 2652 18389
intro 18390
dne 18391
mp 17639 2652 18392
intro 18393
gen 18394
mp 465 17635 18395
intro 18396
dne 18397
mp 479 17629 18398
intro 18399
intro 18400
intro 18401
gen 18402
gen 18403
gen 18404
gen 18405
gen 18406
mp 489 17622 18407
intro 18408
* 666 1162
+ 112 18410
= 18411 1
* 1 1635
* 1 11371
* 112 112
* 17 18415
* 1 18416
+ 17 11371
+ 5 18418
+ 18417 18419
+ 18414 18420
+ 18413 18421
+ 64 18422
* 5 1162
+ 18424 112
* 18425 561
+ 18426 17
= 1 18427
= 18427 1
+ 18417 18418
+ 18414 18430
+ 18413 18431
+ 64 18432
+ 18433 5
* 5 8894
* 112 127
* 5 18436
* 127 127
* 112 18438
* 5 18439
+ 112 18436
+ 18440 18441
+ 18437 18442
+ 18435 18443
+ 824 18444
+ 18445 17
= 18446 1
+ 18432 5
+ 64 18448
+ 18444 17
+ 824 18450
= 18451 825
= 18450 1
+ 18431 5
+ 18413 18454
+ 18443 17
+ 18435 18456
+ 18435 1
= 18457 18458
= 18456 1
+ 18430 5
+ 18414 18461
+ 18442 17
+ 18437 18463
+ 18437 1
= 18464 18465
= 18463 1
+ 18418 5
+ 18417 18468
+ 18441 17
+ 18440 18470
+ 18440 1
= 18471 18472
= 18470 1
+ 5 11371
+ 17 18475
+ 112 25
+ 17 113
= 18477 18478
all 18210
spec 34 17 2652
spec 18480 5 18481
spec 18479 11371 18482
+ 11371 5
+ 17 18484
+ 18436 17
+ 112 18486
= 18487 113
+ 18436 1
+ 1 18436
= 18489 18490
spec 15 11371 2652
spec 18491 5 18492
refl 18485
law 18494
subst 18488 18484 18475 18493 18495
+ 18441 1
+ 112 18489
= 18497 18498
+ 4551 1
= 18500 18208
all 18501
spec 23 17 2652
spec 18502 11371 18503
spec 18499 5 18504
subst 18474 18485 18476 18496 18505
subst 18474 18476 18419 18483 18506
refl 18469
law 18508
subst 18473 18468 18419 18507 18509
+ 18442 1
+ 18440 18497
= 18511 18512
* 364 364
* 127 18514
* 17 18515
+ 18516 5
+ 18517 1
+ 18516 8
= 18518 18519
all 18520
spec 23 18417 2652
spec 18521 18418 18522
spec 18513 5 18523
subst 18467 18469 18420 18510 18524
refl 18462
law 18526
subst 18466 18461 18420 18525 18527
+ 18443 1
+ 18437 18511
= 18529 18530
* 17 17670
+ 18532 5
+ 18533 1
+ 18532 8
= 18534 18535
all 18536
spec 23 18414 2652
spec 18537 18430 18538
spec 18531 5 18539
subst 18460 18462 18421 18528 18540
refl 18455
law 18542
subst 18459 18454 18421 18541 18543
+ 18444 1
+ 18435 18529
= 18545 18546
* 17 1422
+ 18548 5
+ 18549 1
+ 18548 8
= 18550 18551
all 18552
spec 23 18413 2652
spec 18553 18431 18554
spec 18547 5 18555
subst 18453 18455 18422 18544 18556
refl 18449
law 18558
subst 18452 18448 18422 18557 18559
+ 18445 1
+ 824 18545
= 18561 18562
+ 18484 1
+ 11371 8
= 18564 18565
all 18566
spec 23 64 2652
spec 18567 18432 18568
spec 18563 5 18569
subst 18447 18449 18423 18560 18570
= 18427 42
= 18426 1
+ 18414 17
+ 64 18574
+ 51 112
* 18575 18576
+ 18437 112
+ 824 18578
* 18579 1942
= 18580 1
+ 64 18413
+ 18582 18431
+ 824 18435
+ 18584 1
+ 824 18458
= 18585 18586
spec 18567 18413 18568
spec 18587 18431 18588
* 64 18576
* 18574 18576
+ 18590 18591
* 824 1942
* 18578 1942
+ 18593 18594
= 18595 1
+ 18582 18591
+ 18584 18594
= 18598 18585
= 18594 1
+ 18414 18417
+ 18601 18418
+ 18437 18440
+ 18603 1
+ 18437 18472
= 18604 18605
spec 18537 18417 18538
spec 18606 18418 18607
* 18414 18576
* 17 18576
+ 18609 18610
* 18437 1942
* 112 1942
+ 18612 18613
= 18614 1
+ 18601 18610
+ 18603 18613
= 18617 18604
= 18613 1
+ 11476 11371
+ 11478 18436
= 18621 18490
refl 18620
law 18623
subst 18622 11476 17 11487 18624
spec 11494 112 11501
subst 18619 18620 18418 18625 18626
refl 18616
law 18628
subst 18618 18610 18418 18627 18629
+ 1 18613
= 18614 18631
= 18612 1
* 18414 51
* 18414 112
+ 18634 18635
* 18437 51
* 18437 127
+ 18637 18638
= 18639 1
+ 18414 18635
+ 18437 18638
= 18642 18465
= 18638 1
* 11371 112
* 1 18645
* 18436 127
* 5 18647
= 18648 59
* 18436 1
* 112 11496
= 18650 18651
* 1171 1
* 127 59
= 18653 18654
all 18655
spec 86 17 2652
spec 18656 112 18657
spec 18652 112 18658
refl 18646
law 18660
subst 18649 18645 18416 18659 18661
* 18437 1
* 5 18650
= 18663 18664
spec 85 11371 18287
spec 18665 112 18666
subst 18644 18646 18417 18662 18667
refl 18641
law 18669
subst 18643 18635 18417 18668 18670
+ 1 18638
= 18639 18672
spec 53 18414 2652
refl 18636
law 18675
subst 18673 18634 18414 18674 18676
subst 18640 18641 18601 18671 18677
* 18437 216
+ 18637 18663
= 18679 18680
* 18532 8
* 18532 5
* 18532 1
+ 18683 18684
= 18682 18685
all 18686
spec 74 18414 2652
spec 18687 51 18688
spec 18681 112 18689
subst 18633 18636 18601 18678 18690
refl 18611
law 18692
subst 18632 18609 18601 18691 18693
subst 18615 18616 18602 18630 18694
* 18578 1
+ 18663 238
= 18696 18697
* 18533 1
+ 18684 59
= 18699 18700
all 18701
spec 80 18414 2652
spec 18702 17 18703
spec 18698 18576 18704
subst 18600 18611 18602 18695 18705
subst 18600 18602 18431 18608 18706
refl 18597
law 18708
subst 18599 18591 18431 18707 18709
+ 1 18594
= 18595 18711
= 18593 1
* 64 51
* 64 112
+ 18714 18715
* 824 51
* 824 127
+ 18717 18718
= 18719 1
+ 64 18715
+ 824 18718
= 18722 825
* 824 1
* 5 70
= 18724 18725
spec 85 5 18287
spec 18726 112 18727
refl 18721
law 18729
subst 18723 18715 18413 18728 18730
+ 1 18718
= 18719 18732
spec 53 64 2652
refl 18716
law 18735
subst 18733 18714 64 18734 18736
subst 18720 18721 18582 18731 18737
* 824 216
+ 18717 18724
= 18739 18740
* 11371 8
* 11371 5
* 11371 1
+ 18743 18744
= 18742 18745
all 18746
spec 74 64 2652
spec 18747 51 18748
spec 18741 112 18749
subst 18713 18716 18582 18738 18750
refl 18592
law 18752
subst 18712 18590 18582 18751 18753
subst 18596 18597 18583 18710 18754
* 18579 1
+ 18724 18696
= 18756 18757
* 18484 1
+ 18744 59
= 18759 18760
all 18761
spec 80 64 2652
spec 18762 18574 18763
spec 18758 18576 18764
subst 18581 18592 18583 18755 18765
subst 18581 18583 18433 18589 18766
* 18575 283
* 18579 561
= 18769 18756
+ 112 51
spec 18188 51 18189
= 1 8792
= 8792 1
s 14554
= 8801 193
refl 18775
law 18777
subst 18776 14554 112 14556 18778
addS 112 0
law 18780
subst 18774 18775 283 18779 18781
refl 18771
law 18783
subst 18773 18771 283 18782 18784
subst 11355 18771 18576 18772 18785
refl 18768
law 18787
subst 18770 283 18576 18786 18788
* 1 561
= 18426 18790
= 18425 1
+ 64 18414
+ 18793 17
+ 824 18437
+ 18795 1
+ 824 18465
= 18796 18797
spec 18567 18414 18568
spec 18798 17 18799
= 18425 5479
= 18424 1
* 1 18475
* 5 25
+ 824 59
= 18804 18805
spec 73 5 17884
spec 18806 11371 18807
= 18424 59
= 1162 1
= 1162 42
= 11496 11031
spec 66 112 2652
spec 18812 17 18813
refl 445
law 18815
subst 18811 348 11371 18814 18816
subst 18810 18484 18475 18493 18817
refl 448
law 18819
subst 18809 445 18475 18818 18820
subst 18802 18803 18793 18808 18821
refl 449
law 18823
subst 18801 448 18793 18822 18824
subst 18792 18794 18575 18800 18825
refl 450
law 18827
subst 18791 449 18575 18826 18828
subst 18573 18768 18577 18789 18829
subst 18573 18577 18433 18767 18830
refl 451
law 18832
subst 18572 450 18433 18831 18833
subst 18429 18434 18423 18571 18834
subst 18428 451 18423 18835 18833
+ 18417 18475
+ 18414 18837
+ 18413 18838
+ 64 18839
+ 17 18840
+ 17 18436
+ 18440 18842
+ 18437 18843
+ 18435 18844
+ 824 18845
+ 112 18846
= 18847 1
+ 17 18839
+ 64 18849
+ 112 18845
+ 824 18851
= 18852 825
= 18851 1
+ 17 18838
+ 18413 18855
+ 112 18844
+ 18435 18857
= 18858 18458
= 18857 1
+ 17 18837
+ 18414 18861
+ 112 18843
+ 18437 18863
= 18864 18465
= 18863 1
+ 18417 18476
+ 112 18842
+ 18440 18868
= 18869 18472
refl 18867
law 18871
subst 18870 18476 18419 18483 18872
+ 112 18472
+ 18440 113
= 18874 18875
spec 18480 18417 18481
spec 18876 18475 18877
subst 18866 18867 18420 18873 18878
refl 18862
law 18880
subst 18865 18861 18420 18879 18881
+ 112 18465
+ 18437 113
= 18883 18884
spec 18480 18414 18481
spec 18885 18837 18886
subst 18860 18862 18421 18882 18887
refl 18856
law 18889
subst 18859 18855 18421 18888 18890
+ 112 18458
+ 18435 113
= 18892 18893
spec 18480 18413 18481
spec 18894 18838 18895
subst 18854 18856 18422 18891 18896
refl 18850
law 18898
subst 18853 18849 18422 18897 18899
+ 112 825
+ 824 113
= 18901 18902
spec 18480 64 18481
spec 18903 18839 18904
subst 18848 18850 18423 18900 18905
= 18411 113
= 18410 1
+ 1 1562
+ 51 18909
* 18910 18475
+ 5 5629
+ 51 18912
* 18913 18842
= 18914 1
+ 18413 18601
+ 64 18916
+ 18475 18917
+ 18435 18603
+ 824 18919
+ 18842 18920
= 18921 1
+ 18417 11371
+ 18414 18923
+ 18413 18924
+ 64 18925
+ 5 18926
+ 18440 18436
+ 18437 18928
+ 18435 18929
+ 824 18930
+ 17 18931
= 18932 1
+ 5 18925
+ 64 18934
+ 17 18930
+ 824 18936
= 18937 825
= 18936 1
+ 5 18924
+ 18413 18940
+ 17 18929
+ 18435 18942
= 18943 18458
= 18942 1
+ 5 18923
+ 18414 18946
+ 17 18928
+ 18437 18948
= 18949 18465
+ 17 18472
+ 18440 25
= 18951 18952
spec 5836 18417 5837
spec 18953 11371 18954
refl 18947
law 18956
subst 18950 18946 18837 18955 18957
+ 17 18465
+ 18437 25
= 18959 18960
spec 5836 18414 5837
spec 18961 18923 18962
subst 18945 18947 18838 18958 18963
refl 18941
law 18965
subst 18944 18940 18838 18964 18966
+ 17 18458
+ 18435 25
= 18968 18969
spec 5836 18413 5837
spec 18970 18924 18971
subst 18939 18941 18839 18967 18972
refl 18935
law 18974
subst 18938 18934 18839 18973 18975
+ 17 825
+ 824 25
= 18977 18978
spec 5836 64 5837
spec 18979 18925 18980
subst 18933 18935 18840 18976 18981
+ 11371 18917
+ 5 18983
+ 18436 18920
+ 17 18985
= 18986 25
= 18985 1
+ 11371 18916
+ 64 18989
+ 18436 18919
+ 824 18991
= 18992 825
= 18991 1
+ 11371 18601
+ 18413 18995
+ 18436 18603
+ 18435 18997
= 18998 18458
= 18997 1
+ 11371 18417
+ 18414 19001
+ 18436 18440
+ 18437 19003
= 19004 18465
spec 18491 18417 18492
refl 19002
law 19007
subst 19005 19001 18923 19006 19008
+ 18436 18465
+ 18437 18489
= 19010 19011
+ 17670 8
+ 17670 1
+ 5 19014
= 19013 19015
all 19016
spec 34 11371 2652
spec 19017 18414 19018
spec 19012 18417 19019
subst 19000 19002 18924 19009 19020
refl 18996
law 19022
subst 18999 18995 18924 19021 19023
+ 18436 18458
+ 18435 18489
= 19025 19026
spec 19017 18413 19018
spec 19027 18601 19028
subst 18994 18996 18925 19024 19029
refl 18990
law 19031
subst 18993 18989 18925 19030 19032
+ 18436 825
+ 824 18489
= 19034 19035
spec 19017 64 19018
spec 19036 18916 19037
subst 18988 18990 18926 19033 19038
refl 18984
law 19040
subst 18987 18983 18926 19039 19041
+ 18842 1
+ 17 18489
= 19043 19044
spec 5851 11371 5852
spec 19045 18917 19046
subst 18922 18984 18927 19042 19047
subst 18922 18927 18840 18982 19048
* 51 18475
* 18909 18475
+ 19050 19051
* 51 18842
* 18912 18842
+ 19053 19054
= 19055 1
+ 18475 19051
+ 18842 19054
= 19058 19043
= 19054 1
+ 18413 18417
+ 18793 19061
+ 18435 18440
+ 18795 19063
= 19064 1
+ 18414 19061
+ 64 19066
+ 18437 19063
+ 824 19068
= 19069 825
+ 18437 18458
+ 18435 18465
= 19071 19072
+ 18532 1
+ 5 19074
= 18535 19075
all 19076
spec 34 18414 2652
spec 19077 18413 19078
spec 19073 18417 19079
refl 19067
law 19081
subst 19070 19066 18916 19080 19082
spec 18798 19061 18799
subst 19065 19067 18917 19083 19084
* 1562 18475
+ 18803 19086
* 5 18842
* 5629 18842
+ 19088 19089
= 19090 1
+ 18793 19086
+ 18795 19089
= 19093 18796
= 19089 1
* 1562 5
* 1562 11371
+ 19096 19097
* 5629 17
* 5629 18436
+ 19099 19100
= 19101 1
+ 18413 19097
+ 18435 19100
= 19104 18458
= 19100 1
* 112 11371
* 1 19107
* 127 18436
* 5 19109
= 19110 59
= 19109 1
* 348 112
* 1161 127
= 19114 11031
refl 19113
law 19116
subst 19115 348 11371 18814 19117
= 1 19114
* 1161 1
* 127 238
= 19120 19121
all 18300
spec 86 112 2652
spec 19123 17 19124
spec 19122 112 19125
subst 19119 19113 19107 19126 19117
subst 19112 19113 18645 19118 19127
subst 19112 18645 18416 18659 19128
refl 19108
law 19130
subst 19111 19107 18416 19129 19131
* 5629 1
* 5 11496
= 19133 19134
spec 85 112 18287
spec 19135 11371 19136
subst 19106 19108 18417 19132 19137
refl 19103
law 19139
subst 19105 19097 18417 19138 19140
+ 1 19100
= 19101 19142
= 19099 1
* 1 148
* 5 146
= 19146 59
spec 18812 5 18813
refl 19145
law 19149
subst 19147 148 1635 19148 19150
spec 19135 5 19136
subst 19144 19145 18413 19151 19152
refl 19098
law 19154
subst 19143 19096 18413 19153 19155
subst 19102 19103 19061 19141 19156
* 5629 25
+ 19099 19133
= 19158 19159
* 10676 8
* 10676 5
* 10676 1
+ 19162 19163
= 19161 19164
all 19165
spec 74 1562 2652
spec 19166 5 19167
spec 19160 11371 19168
subst 19095 19098 19061 19157 19169
refl 19092
law 19171
subst 19094 19086 19061 19170 19172
+ 1 19089
= 19090 19174
refl 19087
law 19176
subst 19175 18803 18793 18808 19177
subst 19091 19092 19062 19173 19178
* 18912 1
+ 59 19133
= 19180 19181
spec 79 1562 17910
spec 19182 18475 19183
subst 19060 19087 19062 19179 19184
subst 19060 19062 18917 19085 19185
refl 19057
law 19187
subst 19059 19051 18917 19186 19188
+ 1 19054
= 19055 19190
= 19053 1
* 51 11371
+ 717 19193
* 51 18436
+ 6565 19195
= 19196 1
+ 5 19193
+ 17 19195
= 19199 25
spec 56 11371 2652
refl 19198
law 19202
subst 19200 19193 11371 19201 19203
+ 1 19195
= 19196 19205
refl 19194
law 19207
subst 19206 717 5 9807 19208
subst 19197 19198 18475 19204 19209
* 51 25
+ 6565 55
= 19211 19212
* 51 8
+ 717 55
= 19214 19215
all 19216
spec 74 51 2652
spec 19217 5 19218
spec 19213 11371 19219
subst 19192 19194 18475 19210 19220
refl 19052
law 19222
subst 19191 19050 18475 19221 19223
subst 19056 19057 18918 19189 19224
* 18913 1
+ 55 19180
= 19226 19227
spec 9819 18909 9820
spec 19228 18475 19229
subst 18915 19052 18918 19225 19230
subst 18915 18918 18840 19049 19231
* 18910 445
* 18913 1162
= 19234 19226
refl 19233
law 19236
subst 19235 445 18475 18818 19237
* 1 1162
= 18410 19239
= 666 1
+ 18909 51
+ 18912 51
= 19243 1
+ 51 1562
+ 1 19245
+ 5 216
+ 51 8
= 19247 19248
spec 34 1 2652
spec 33 51 19250
spec 19249 1562 19251
+ 1562 51
+ 1 19253
+ 5629 51
+ 5 19255
= 19256 8
+ 1 5629
= 5630 19258
spec 15 1562 2652
spec 19259 51 19260
refl 19254
law 19262
subst 19257 19253 19245 19261 19263
+ 18912 1
+ 5 5630
= 19265 19266
spec 22 1562 17781
spec 19267 51 19268
subst 19244 19254 19246 19264 19269
subst 19244 19246 18910 19252 19270
s 18909
= 1 19243
+ 18909 0
s 19274
+ 18912 0
s 19276
= 19277 193
add0 18909
law 19279
refl 19275
law 19281
subst 19278 19274 18909 19280 19282
addS 18909 0
law 19284
subst 19244 19275 19272 19283 19285
refl 19242
law 19287
subst 19273 19242 19272 19286 19288
= 666 193
= 568 1
* 18576 1
* 1942 5
= 19293 1
+ 55 238
+ 717 1171
= 19296 1
+ 1 238
+ 5 1171
= 19299 8
spec 18812 1 18813
refl 19298
law 19302
subst 19300 238 1562 19301 19303
+ 1 1171
= 19296 19305
refl 19295
law 19307
subst 19306 55 1 18345 19308
subst 19297 19298 18909 19304 19309
* 1942 1
+ 55 11496
= 19311 19312
spec 9819 112 9820
spec 19313 1 19314
subst 19294 19295 18909 19310 19315
= 568 64
refl 288
law 19318
subst 19317 283 18576 18786 19319
subst 19291 19292 18909 19316 19320
refl 444
law 19322
subst 19290 288 18909 19321 19323
subst 19241 19272 19242 19289 19324
subst 19241 19242 18910 19271 19325
refl 446
law 19327
subst 19240 444 18910 19326 19328
subst 18908 19233 18911 19238 19329
subst 18908 18911 18840 19232 19330
refl 447
law 19332
subst 18907 446 18840 19331 19333
subst 18412 18841 18423 18906 19334
subst 18412 18423 451 18836 19335
gen 19336
gen 19337
gen 19338
gen 19339
mp 456 18409 19340
intro 19341
imp 423 17231
all 19343
imp 19344 89
all 19345
imp 19346 89
imp 204 19347
all 19348
spec 19348 1 2652
spec 92 1 2652
mp 92 19350 19351
intro 19352
imp 287 17231
all 19354
imp 19355 89
all 19356
imp 19357 89
imp 379 19358
imp 19348 19359
all 19360
imp 1080 434
all 19362
imp 19363 89
all 19364
imp 19365 89
imp 97 19366
ind 19348
s 14849
* 19369 1
* 303 0
s 19371
= 19370 19372
imp 19373 89
all 19374
imp 19375 89
imp 1080 19376
all 19377
spec 19364 0 2652
mp 19378 19379 8240
intro 19380
intro 19381
mp 19367 19368 19382
spec 16475 5 16476
mp 102 19384 16478
mp 379 19385 2652
mp 204 2652 19386
* 7366 17
s 19388
= 17241 19389
imp 19390 89
all 19391
imp 19392 89
imp 13104 19393
all 19394
imp 19395 89
all 19396
imp 19397 89
* 384 5
= 19399 17423
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
all 19404
* 514 5
= 19406 17434
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
imp 1195 19413
imp 11141 19414
imp 15984 19415
imp 8397 19416
imp 14840 16022
imp 229 19418
all 19419
* 685 5
s 17459
= 19421 19422
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
imp 379 19429
imp 16103 19430
imp 19420 19431
imp 1941 19432
all 19433
= 59 690
imp 19435 89
all 19436
imp 19437 89
imp 363 19438
imp 229 19439
all 19440
* 1361 5
* 14112 1
s 19443
= 19442 19444
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 379 19451
imp 375 19452
imp 19441 19453
imp 2904 19454
all 19455
all 19456
spec 400 112 2652
spec 19457 17 19458
spec 19434 17 19459
spec 19417 5 19460
mp 359 19461 2652
mp 371 19462 2652
mp 11137 19463 11175
mp 1382 19464 2652
* 17562 17
s 19466
= 17590 19467
imp 19468 89
all 19469
imp 19470 89
imp 751 19471
all 19472
imp 19473 89
all 19474
imp 19475 89
* 16228 1
* 16259 17
s 19478
= 19477 19479
imp 19480 89
all 19481
imp 19482 89
imp 1888 19483
all 19484
imp 19485 89
all 19486
imp 19487 89
* 127 19467
+ 19489 17
* 17562 19490
s 19491
= 17590 19492
imp 19493 89
all 19494
imp 19495 89
imp 751 19496
all 19497
* 17 17423
+ 19499 1
spec 19486 19500 2652
* 1361 1
= 19502 5
imp 19503 89
all 19504
imp 19505 89
s 17662
* 17289 19507
* 112 19507
+ 19509 5
* 7366 19510
s 19511
= 1 19492
* 17562 1
s 19514
* 127 19515
+ 19516 1
* 17562 19517
s 19518
* 17564 19515
= 19519 19520
* 16259 1
s 19522
* 5 19523
+ 19524 1
* 16259 19525
s 19526
* 16259 5
s 19528
* 19529 19523
= 19527 19530
all 19531
spec 411 7366 2652
spec 19532 112 19533
spec 19521 5 19534
refl 19512
law 19536
subst 19513 19512 19508 19535 19537
imp 4557 89
* 17564 19467
= 17590 19540
imp 19541 89
all 19542
imp 19543 89
* 16259 364
s 19545
= 19502 19546
imp 19547 89
all 19548
imp 19549 89
* 19546 5
= 19502 19551
imp 19552 89
all 19553
imp 19554 89
imp 19550 19555
= 17514 17
imp 19557 89
all 19558
imp 19559 89
= 17514 69
imp 19561 89
all 19562
imp 19563 89
imp 19560 19564
all 19565
* 193 512
s 19567
spec 249 19568 2652
spec 19566 17289 19569
spec 19556 19507 19570
= 19477 19546
imp 19572 89
all 19573
imp 19574 89
imp 2129 19575
spec 19576 1 2652
spec 209 127 7625
spec 251 127 7627
mp 751 19579 2652
mp 10436 19578 19580
mp 19539 19581 2652
mp 1170 19577 19582
mp 17594 19571 19583
mp 19544 2652 19584
intro 19585
* 16259 112
s 19587
* 19546 19588
= 19477 19589
imp 19590 89
all 19591
imp 19592 89
subst 4612 1 127 2652 4628
* 794 690
s 19595
* 19596 1
= 19597 5
imp 19598 89
all 19599
imp 19600 89
* 19507 17289
= 1 19540
* 17564 1
* 1 17564
= 19604 19605
spec 66 17289 2652
spec 19606 19507 19607
refl 19508
law 19609
subst 19603 19508 19602 19608 19610
* 14082 1
= 19612 19467
imp 19613 89
all 19614
imp 19615 89
= 19597 19588
imp 19617 89
all 19618
imp 19619 89
* 19588 5
= 19597 19621
imp 19622 89
all 19623
imp 19624 89
imp 19620 19625
* 1002 978
s 19627
* 19628 1
= 19629 17
imp 19630 89
all 19631
imp 19632 89
= 19629 69
imp 19634 89
all 19635
imp 19636 89
imp 19633 19637
all 19638
spec 249 14053 2652
spec 19639 19507 19640
spec 19626 17289 19641
* 14053 17
= 19643 19507
spec 19614 17 2652
mp 19644 19645 2652
intro 19646
mp 19616 19642 19647
subst 19601 19602 19508 19611 19648
subst 19593 127 1 19594 19649
mp 19544 2652 19650
intro 19651
mp 19539 19586 19652
intro 19653
dne 19654
subst 19506 19508 19512 19538 19655
intro 19656
gen 19657
mp 19498 19501 19658
intro 19659
mp 19488 2652 19660
intro 19661
gen 19662
mp 19402 2652 19663
intro 19664
dne 19665
mp 19476 2652 19666
intro 19667
gen 19668
mp 19405 19465 19669
intro 19670
dne 19671
mp 19398 2652 19672
intro 19673
gen 19674
mp 19346 19387 19675
intro 19676
dne 19677
intro 19678
intro 19679
gen 19680
mp 19361 19383 19681
mp 19349 19353 19682
intro 19683
intro 19684
gen 19685
gen 19686
mp 443 19342 19687
intro 19688
s 148
* 17 19690
+ 19691 5
* 112 19692
s 19693
= 19694 1
* 17 17
* 5 19696
* 1 19697
+ 9740 824
+ 19698 19699
+ 51 19700
s 348
* 19702 19690
= 1 19703
= 19703 1
+ 51 824
+ 51 9740
* 19706 19707
+ 51 11371
+ 51 1635
* 19709 19710
= 19711 1
+ 19698 824
+ 19707 19713
* 5 18416
+ 19715 11371
+ 19710 19716
= 19717 1
+ 9740 19713
+ 51 19719
+ 1635 19716
+ 51 19721
= 19722 216
+ 19715 1
+ 1635 19724
+ 19715 1636
= 19725 19726
+ 8894 8
+ 5 10409
= 19728 19729
all 19730
spec 34 9740 2652
spec 19731 19698 19732
spec 19727 824 19733
refl 19720
law 19735
subst 19723 19719 19700 19734 19736
+ 19710 1
+ 51 1636
= 19738 19739
+ 9815 1
= 19741 19248
all 19742
spec 23 51 2652
spec 19743 9740 19744
spec 19740 19713 19745
subst 19718 19720 19701 19737 19746
* 51 19707
* 824 19707
+ 19748 19749
* 51 19710
* 11371 19710
+ 19751 19752
= 19753 1
+ 19707 19749
+ 19710 19752
= 19756 19738
= 19752 1
+ 824 19698
spec 11374 19698 11375
* 824 9740
+ 18717 19761
* 11371 51
* 11371 1635
+ 19763 19764
= 19765 1
+ 824 19761
+ 11371 19764
= 19768 11372
= 19764 1
* 1 19696
* 5 19771
* 5 18415
* 17 19773
= 19774 1
* 64 19696
spec 18726 19696 18727
* 59 19696
* 69 18415
* 1 18415
= 19779 19780
= 70 9740
spec 66 5 2652
spec 19782 1 19783
refl 19778
law 19785
subst 19781 59 64 19784 19786
= 1 19779
spec 10691 1 10692
spec 84 19696 19789
subst 19788 19778 19772 19790 19786
subst 19775 19778 19776 19787 19791
subst 19775 19776 19698 19777 19792
* 17 9740
* 5 19794
* 112 1635
* 17 19796
= 19797 70
= 19796 1
* 9740 17
* 1635 1
* 5 238
= 19801 19802
spec 85 17 18287
spec 19803 17 19804
* 70 17
* 148 112
= 19807 1562
spec 11364 1 11365
refl 19806
law 19810
subst 19808 70 9740 19809 19811
= 1 19807
spec 18656 1 18657
spec 10690 17 19814
subst 19813 19806 19794 19815 19811
subst 19799 19806 19800 19812 19816
subst 19799 19800 19771 19805 19817
refl 19795
law 19819
subst 19798 19794 19771 19818 19820
* 17 238
= 18744 19822
spec 10691 17 10692
spec 19823 9740 19824
subst 19770 19795 19772 19821 19825
subst 19770 19772 19698 19793 19826
refl 19767
law 19828
subst 19769 19761 19698 19827 19829
+ 1 19764
= 19765 19831
spec 53 824 2652
refl 19762
law 19834
subst 19832 18717 824 19833 19835
subst 19766 19767 19759 19830 19836
* 11371 216
+ 19763 18744
= 19838 19839
* 18436 8
* 18436 5
+ 19842 18650
= 19841 19843
all 19844
spec 74 824 2652
spec 19845 51 19846
spec 19840 9740 19847
subst 19758 19762 19759 19837 19848
subst 19758 19759 19713 19760 19849
refl 19755
law 19851
subst 19757 19749 19713 19850 19852
+ 1 19752
= 19753 19854
= 19751 1
* 51 9740
+ 14245 19857
* 51 1635
+ 14245 19859
= 19860 1
+ 51 19857
+ 51 19859
= 19863 216
spec 56 9740 2652
refl 19862
law 19866
subst 19864 19857 9740 19865 19867
+ 1 19859
= 19860 19869
refl 19858
law 19871
subst 19870 14245 51 14327 19872
subst 19861 19862 19707 19868 19873
* 51 216
+ 14245 55
= 19875 19876
spec 19217 51 19218
spec 19877 9740 19878
subst 19856 19858 19707 19874 19879
refl 19750
law 19881
subst 19855 19748 19707 19880 19882
subst 19754 19755 19714 19853 19883
* 19709 1
+ 55 18744
= 19885 19886
spec 9819 824 9820
spec 19887 19707 19888
subst 19712 19750 19714 19884 19889
subst 19712 19714 19701 19747 19890
* 19706 402
* 19709 19690
= 19893 19885
= 19690 1
+ 9740 51
+ 1 1635
= 1636 19897
spec 15 9740 2652
spec 19898 51 19899
s 9740
+ 1635 51
= 1 19902
= 19902 1
+ 9740 0
s 19905
+ 1635 0
s 19907
= 19908 193
add0 9740
law 19910
refl 19906
law 19912
subst 19909 19905 9740 19911 19913
addS 9740 0
law 19915
subst 19904 19906 19901 19914 19916
refl 19896
law 19918
subst 19903 19896 19901 19917 19919
= 19690 193
refl 402
law 19922
subst 19921 70 9740 19809 19923
subst 19895 19901 19896 19920 19924
subst 19895 19896 19707 19900 19925
refl 19892
law 19927
subst 19894 402 19707 19926 19928
* 1 19690
= 19703 19930
= 19702 1
+ 824 51
spec 11374 51 11375
s 824
+ 11371 51
= 1 19936
= 19936 1
+ 824 0
s 19939
+ 11371 0
s 19941
= 19942 193
add0 824
law 19944
refl 19940
law 19946
subst 19943 19939 824 19945 19947
addS 824 0
law 19949
subst 19938 19940 19935 19948 19950
refl 19933
law 19952
subst 19937 19933 19935 19951 19953
= 19702 193
refl 407
law 19956
subst 19955 69 824 11366 19957
subst 19932 19935 19933 19954 19958
subst 19932 19933 19706 19934 19959
refl 408
law 19961
subst 19931 407 19706 19960 19962
subst 19705 19892 19708 19929 19963
subst 19705 19708 19701 19891 19964
subst 19704 408 19701 19965 19962
+ 19700 51
+ 1635 11371
+ 19715 19968
+ 19969 51
= 19970 1
+ 51 19699
+ 19698 19972
+ 19715 216
+ 51 19724
= 19974 19975
* 17 18439
+ 19977 8
+ 19977 1
+ 5 19979
= 19978 19980
all 19981
spec 34 19698 2652
spec 19982 51 19983
spec 19976 19699 19984
+ 19699 51
+ 19698 19986
+ 19968 51
+ 19715 19988
= 19989 19724
= 19988 1
+ 9740 19706
+ 1635 216
= 19993 19739
spec 19731 51 19732
spec 19994 824 19995
+ 9740 19933
+ 1635 19936
= 19998 1636
refl 19997
law 20000
subst 19999 19933 19706 19934 20001
+ 19968 1
+ 1635 11372
= 20003 20004
+ 8897 1
= 20006 19728
all 20007
spec 23 9740 2652
spec 20008 824 20009
spec 20005 51 20010
subst 19991 19997 19992 20002 20011
subst 19991 19992 19972 19996 20012
refl 19987
law 20014
subst 19990 19986 19972 20013 20015
+ 19969 1
+ 19715 20003
= 20017 20018
+ 19977 5
+ 20020 1
= 20021 19978
all 20022
spec 23 19698 2652
spec 20023 19699 20024
spec 20019 51 20025
subst 19971 19987 19973 20016 20026
subst 19971 19973 19701 19985 20027
s 19700
= 1 19970
+ 19700 0
s 20031
+ 19969 0
s 20033
= 20034 193
add0 19700
law 20036
refl 20032
law 20038
subst 20035 20031 19700 20037 20039
addS 19700 0
law 20041
subst 19971 20032 20029 20040 20042
refl 19967
law 20044
subst 20030 19967 20029 20043 20045
= 19694 193
= 19693 1
* 1 824
+ 20049 5
+ 1 20050
* 17 20051
* 5 11371
+ 20053 17
+ 5 20054
* 112 20055
= 20056 1
* 17 20050
+ 70 20058
* 112 20054
+ 148 20060
= 20061 1
+ 9740 20058
+ 1635 20060
= 20064 1636
= 20060 1
* 17 20049
+ 20067 69
* 112 20053
+ 20069 348
= 20070 1
+ 19698 69
+ 19715 348
= 20073 19724
refl 20072
law 20075
subst 20074 69 824 11366 20076
= 20070 11485
= 20069 1
* 17 824
* 1 20080
* 5 19107
= 20082 59
= 19107 1
* 824 17
spec 19823 17 19824
* 69 17
= 19113 1562
refl 20087
law 20089
subst 20088 69 824 11366 20090
= 1 19113
* 348 1
* 112 70
= 20093 20094
spec 18656 5 18657
spec 20095 17 20096
subst 20092 20087 20080 20097 20090
subst 20084 20087 20085 20091 20098
subst 20084 20085 19697 20086 20099
refl 20081
law 20101
subst 20083 20080 19697 20100 20102
* 9740 824
spec 19803 824 19804
* 70 824
* 148 11371
= 20107 18414
refl 20106
law 20109
subst 20108 70 9740 19809 20110
= 1 20107
spec 10690 824 19814
subst 20112 20106 20067 20113 20110
subst 20079 20106 20104 20111 20114
subst 20079 20104 20081 20105 20115
subst 20079 20081 19698 20103 20116
refl 20068
law 20118
subst 20078 20067 19698 20117 20119
subst 20071 20072 19713 20077 20120
+ 20053 1
* 112 20122
+ 20069 238
= 20123 20124
spec 11499 20049 11500
spec 20125 5 20126
subst 20066 20068 19713 20121 20127
refl 20063
law 20129
subst 20065 20058 19713 20128 20130
+ 1 20060
= 20061 20132
refl 20059
law 20134
subst 20133 70 9740 19809 20135
subst 20062 20063 19719 20131 20136
spec 11499 1 11500
spec 17846 20050 20138
subst 20057 20059 19719 20137 20139
subst 20057 19719 19700 19734 20140
= 19693 238
= 19692 1
+ 20050 1
+ 20054 5
= 20145 1
+ 20049 13
+ 20053 8
+ 5 20122
= 20148 20149
* 17 18436
+ 20151 8
+ 20151 1
+ 5 20153
= 20152 20154
all 20155
spec 34 20049 2652
spec 20156 1 20157
spec 20150 5 20158
+ 20049 8
+ 20053 18
= 20161 20122
refl 20160
law 20163
subst 20162 8 13 5822 20164
+ 20054 1
+ 20053 25
= 20166 20167
+ 20151 5
+ 20169 1
= 20170 20152
all 20171
spec 23 20049 2652
spec 20172 5 20173
spec 20168 1 20174
subst 20146 20160 20147 20165 20175
subst 20146 20147 20051 20159 20176
= 19692 13
= 19691 1
* 5 19707
* 17 19710
= 20181 1
+ 5 20049
spec 5820 20049 5821
* 5 9740
+ 17831 20185
* 17 1635
+ 11476 20187
= 20188 1
+ 5 20185
+ 17 20187
= 20191 25
= 20187 1
* 64 17
spec 18726 17 18727
* 59 17
* 69 112
= 20197 1562
refl 20196
law 20199
subst 20198 59 64 19784 20200
= 1 20197
spec 84 17 19789
subst 20202 20196 20185 20203 20200
subst 20193 20196 20194 20201 20204
subst 20193 20194 20049 20195 20205
refl 20190
law 20207
subst 20192 20185 20049 20206 20208
+ 1 20187
= 20188 20210
refl 20186
law 20212
subst 20211 17831 5 17856 20213
subst 20189 20190 20183 20209 20214
spec 17863 9740 17864
subst 20182 20186 20183 20215 20216
subst 20182 20183 20050 20184 20217
= 19691 70
refl 403
law 20220
subst 20219 402 19707 19926 20221
subst 20179 20180 20050 20218 20222
refl 404
law 20224
subst 20178 403 20050 20223 20225
subst 20143 20144 20051 20177 20226
refl 405
law 20228
subst 20142 404 20051 20227 20229
subst 20048 20052 19700 20141 20230
refl 406
law 20232
subst 20047 405 19700 20231 20233
subst 19695 20029 19967 20046 20234
subst 19695 19967 19701 20028 20235
subst 19695 19701 408 19966 20236
gen 20237
gen 20238
gen 20239
mp 412 19689 20240
intro 20241
* 6216 5
* 14053 1
s 20244
= 20243 20245
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
= 58 364
imp 20253 89
all 20254
spec 15983 193 2652
spec 220 1 2652
mp 220 20256 20257
= 113 127
imp 20259 89
all 20260
imp 20261 89
imp 635 186
imp 11438 20263
spec 6333 17 6334
spec 20264 112 20265
+ 193 5
= 20267 17
spec 421 5 2652
+ 6 17
= 20270 1
+ 51 13
+ 168 5
= 1 20273
= 20273 1
+ 11471 5
= 20276 1
+ 51 18
= 20278 216
refl 19248
law 20280
subst 20279 8 13 5822 20281
+ 11471 1
+ 51 25
= 20283 20284
spec 19743 5 19744
spec 20285 1 20286
subst 20277 19248 20272 20282 20287
= 20273 13
refl 7
law 20290
subst 20289 6 9815 11528 20291
subst 20275 19741 20272 20288 20292
subst 20274 7 20272 20293 20291
+ 216 5
spec 19743 1 19744
spec 19742 5 20296
= 20270 42
= 6 1
spec 15 1 2652
spec 14 51 20300
= 1 11507
= 11507 1
s 8202
= 11513 193
add0 1
law 20306
refl 20304
law 20308
subst 20305 8202 1 20307 20309
addS 1 0
law 20311
subst 20303 20304 193 20310 20312
refl 14353
law 20314
subst 20302 14353 193 20313 20315
subst 20299 14353 216 20301 20316
refl 20267
law 20318
subst 20298 193 216 20317 20319
subst 20271 20295 20272 20297 20320
subst 20271 20272 7 20294 20321
subst 20271 7 17 2652 20322
mp 20268 20269 20323
intro 20324
mp 423 20266 20325
mp 20262 20326 2652
mp 1195 20258 20327
* 7472 5
s 19612
= 20329 20330
imp 20331 89
all 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
* 6216 1
* 6215 6215
* 6215 20339
s 20340
= 20338 20341
imp 20342 89
all 20343
= 216 6215
imp 20345 89
all 20346
imp 20347 89
spec 346 380 2652
= 216 568
imp 20350 89
all 20351
imp 20352 89
imp 229 20353
imp 14790 20354
spec 236 168 2652
spec 20355 364 20356
mp 14786 20357 17401
mp 1941 20358 2652
mp 20348 20349 20359
* 563 690
s 20361
* 20362 5
s 19597
= 20363 20364
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
all 20369
imp 20370 89
* 561 17
* 561 7471
* 20372 20373
+ 20374 5
* 7472 20375
= 20376 20330
imp 20377 89
all 20378
imp 20379 89
* 283 6215
* 13105 20381
+ 20382 1
spec 20369 20383 2652
* 6216 20383
* 14053 20382
s 20386
= 20385 20387
spec 20378 20382 2652
= 20376 1
* 6216 20382
+ 20391 20338
* 7472 20374
+ 20393 20329
= 20394 1
+ 20391 20341
* 7471 7471
* 7471 20397
s 20398
+ 20393 20399
= 20400 1
* 513 20382
s 20402
+ 20391 20403
* 6268 20374
s 20405
+ 20393 20406
= 20407 1
+ 6216 513
* 20409 20382
s 20410
+ 7472 6268
* 20412 20374
s 20413
* 1 20374
s 20415
= 20414 20416
= 1 14082
= 14082 1
+ 283 168
* 20420 512
s 20421
+ 561 283
* 20423 519
s 20424
= 20425 1
+ 6215 513
s 20427
= 1 20412
+ 7472 1
+ 7471 1
s 20431
= 20430 20432
spec 11 6215 2652
spec 20433 513 20434
refl 20409
law 20436
subst 20429 20409 20428 20435 20437
= 20425 193
* 20423 1
+ 571 288
= 20440 20441
+ 563 5
* 20443 1
+ 16677 59
= 20444 20445
all 20446
spec 80 283 2652
spec 20447 168 20448
spec 20442 512 20449
refl 20422
law 20451
subst 20439 20421 20427 20450 20452
subst 20426 20428 20409 20438 20453
s 9342
= 14082 20455
+ 283 17
s 20457
= 1 20423
addS 283 17
law 20460
refl 20420
law 20462
subst 20459 20420 20458 20461 20463
= 563 193
+ 561 112
= 1 20466
refl 20457
law 20468
subst 20467 20457 127 2652 20469
subst 20465 127 20457 20470 8816
subst 8791 20458 20420 20464 20471
refl 14053
law 20473
subst 20456 561 20420 20472 20474
subst 20419 20422 20409 20454 20475
subst 20418 14053 20409 20476 20474
refl 20411
law 20478
subst 20417 20409 14053 20477 20479
+ 20391 20402
s 20481
+ 20393 20405
s 20483
= 20484 193
= 1 20413
* 20412 1
* 7472 1
* 6268 1
+ 20488 20489
= 20487 20490
+ 20362 5
* 20492 1
* 20362 1
+ 20494 59
= 20493 20495
all 20496
spec 80 6216 2652
spec 20497 513 20498
spec 20491 20382 20499
refl 20410
law 20501
subst 20486 20410 20481 20500 20502
refl 20482
law 20504
subst 20485 20481 20410 20503 20505
addS 20391 20402
law 20507
subst 20408 20482 20411 20506 20508
subst 20408 20411 20387 20480 20509
+ 20393 193
= 20400 20511
= 1 20405
= 20405 1
* 168 13105
* 512 20381
* 20515 20516
* 519 20373
* 1 20518
= 20519 20398
* 283 20372
= 1 20521
= 20521 1
* 283 14861
* 283 17
* 561 20525
= 20526 571
refl 20524
law 20528
subst 20527 14861 512 2652 20529
+ 20053 1635
+ 824 20531
+ 5 20532
= 1 20526
= 20526 1
+ 5 824
* 18576 20536
* 1942 18418
= 20538 1
+ 20536 20531
+ 18418 1
+ 17 11372
= 20541 20542
spec 5851 824 5852
spec 20543 20531 20544
* 51 20536
* 112 20536
+ 20546 20547
* 51 18418
* 127 18418
+ 20549 20550
= 20551 1
+ 20536 20547
+ 18418 20550
= 20554 20541
= 20550 1
+ 1635 20053
+ 1 8894
= 10409 20558
spec 15 1635 2652
spec 20559 20053 20560
* 112 824
+ 148 20562
* 127 11371
+ 146 20564
= 20565 1
+ 1635 20562
+ 8894 20564
= 20568 10409
= 20564 1
* 5 348
* 17 1161
= 20572 70
refl 20571
law 20574
subst 20573 348 11371 18814 20575
* 1635 17
* 8894 1
* 17 11496
= 20578 20579
spec 10691 112 10692
spec 20580 17 20581
* 148 17
* 146 112
= 20584 1562
refl 20583
law 20586
subst 20585 148 1635 19148 20587
= 1 20584
* 146 1
* 127 70
= 20590 20591
spec 19123 5 19124
spec 20592 17 20593
subst 20589 20583 20562 20594 20587
subst 20570 20583 20577 20588 20595
subst 20570 20577 20571 20582 20596
subst 20570 20571 20053 20576 20597
refl 20567
law 20599
subst 20569 20562 20053 20598 20600
+ 1 20564
= 20565 20602
refl 20563
law 20604
subst 20603 148 1635 19148 20605
subst 20566 20567 20557 20601 20606
* 127 25
+ 146 11496
= 20608 20609
* 364 8
+ 3094 8904
= 20611 20612
all 20613
spec 74 112 2652
spec 20614 5 20615
spec 20610 824 20616
subst 20556 20563 20557 20607 20617
subst 20556 20557 20531 20561 20618
refl 20553
law 20620
subst 20555 20547 20531 20619 20621
+ 1 20550
= 20551 20623
= 20549 1
* 51 824
+ 717 20626
+ 6565 19193
= 20628 1
+ 5 20626
+ 17 19193
= 20631 25
spec 56 824 2652
refl 20630
law 20634
subst 20632 20626 824 20633 20635
+ 1 19193
= 20628 20637
refl 20627
law 20639
subst 20638 717 5 9807 20640
subst 20629 20630 20536 20636 20641
spec 19213 824 19219
subst 20625 20627 20536 20642 20643
refl 20548
law 20645
subst 20624 20546 20536 20644 20646
subst 20552 20553 20540 20622 20647
spec 19313 20536 19314
subst 20539 20548 20540 20648 20649
subst 20539 20540 20533 20545 20650
* 18576 14861
* 1942 20525
= 20653 19311
= 20525 1
* 11471 5
* 18576 17
= 20657 1
+ 717 69
+ 6565 348
= 20660 1
+ 5 69
+ 17 348
= 20663 25
refl 20662
law 20665
subst 20664 69 824 11366 20666
= 20660 11485
refl 20659
law 20669
subst 20668 717 5 9807 20670
subst 20661 20662 20536 20667 20671
= 19292 19295
spec 9819 17 9820
spec 20673 5 20674
subst 20658 20659 20536 20672 20675
= 20525 9740
= 283 1
spec 9926 51 9927
= 1 18771
= 18771 1
= 18775 193
add0 17
law 20683
refl 11515
law 20685
subst 20682 11514 17 20684 20686
addS 17 0
law 20688
subst 20681 11515 168 20687 20689
refl 11509
law 20691
subst 20680 11509 168 20690 20692
subst 20678 11509 11471 20679 20693
refl 14861
law 20695
subst 20677 168 11471 20694 20696
subst 20655 20656 20536 20676 20697
refl 20652
law 20699
subst 20654 14861 20536 20698 20700
* 1 20525
= 20526 20702
subst 20703 283 18576 18786 20529
subst 20535 20652 20537 20701 20704
subst 20535 20537 20533 20651 20705
subst 20534 20524 20533 20706 20529
+ 5 1635
* 11471 20708
+ 17 8894
* 18576 20710
= 20711 1
+ 824 20053
+ 20708 20713
+ 11371 20151
+ 20710 20715
= 20716 1
+ 1635 20713
+ 5 20718
+ 8894 20715
+ 17 20720
= 20721 25
= 20720 1
+ 824 20557
+ 8894 20151
+ 11371 20725
= 20726 11372
refl 20724
law 20728
subst 20727 20557 20531 20561 20729
+ 8894 11372
+ 11371 10409
= 20731 20732
+ 1422 8
+ 5 8898
= 20734 20735
all 20736
spec 34 1635 2652
spec 20737 824 20738
spec 20733 20053 20739
subst 20723 20724 20532 20730 20740
refl 20719
law 20742
subst 20722 20718 20532 20741 20743
+ 20710 1
+ 17 10409
= 20745 20746
spec 5851 1635 5852
spec 20747 20713 20748
subst 20717 20719 20533 20744 20749
* 51 20708
* 17 20708
+ 20751 20752
* 51 20710
* 112 20710
+ 20754 20755
= 20756 1
+ 20708 20752
+ 20710 20755
= 20759 20745
= 20755 1
+ 69 20187
* 112 8894
+ 348 20763
= 20764 1
+ 824 20187
+ 11371 20763
= 20767 11372
= 20763 1
* 824 112
spec 19823 112 19824
* 348 127
= 20772 11031
refl 20197
law 20774
subst 20773 69 824 11366 20775
= 1 20772
spec 20095 112 20096
subst 20777 20197 20187 20778 20775
subst 20769 20197 20770 20776 20779
subst 20769 20770 20053 20771 20780
refl 20766
law 20782
subst 20768 20187 20053 20781 20783
+ 1 20763
= 20764 20785
refl 20762
law 20787
subst 20786 69 824 11366 20788
subst 20765 20766 20713 20784 20789
* 112 25
+ 348 238
= 20791 20792
spec 11499 5 11500
spec 20793 1635 20794
subst 20761 20762 20713 20790 20795
refl 20758
law 20797
subst 20760 20752 20713 20796 20798
+ 1 20755
= 20756 20800
= 20754 1
+ 717 19859
* 51 8894
+ 6565 20804
= 20805 1
+ 5 19859
+ 17 20804
= 20808 25
spec 56 1635 2652
refl 20807
law 20811
subst 20809 19859 1635 20810 20812
+ 1 20804
= 20805 20814
refl 20803
law 20816
subst 20815 717 5 9807 20817
subst 20806 20807 20708 20813 20818
spec 19213 1635 19219
subst 20802 20803 20708 20819 20820
refl 20753
law 20822
subst 20801 20751 20708 20821 20823
subst 20757 20758 20714 20799 20824
spec 20673 20708 20674
subst 20712 20753 20714 20825 20826
subst 20712 20714 20533 20750 20827
* 11471 13105
* 18576 20372
= 20830 19292
= 20372 1
* 18576 5
* 1942 17
= 20834 1
+ 717 148
+ 6565 146
= 20837 1
+ 5 148
+ 17 146
= 20840 25
refl 20839
law 20842
subst 20841 148 1635 19148 20843
+ 1 146
= 20837 20845
refl 20836
law 20847
subst 20846 717 5 9807 20848
subst 20838 20839 20708 20844 20849
spec 19313 5 19314
subst 20835 20836 20708 20850 20851
= 20372 9740
refl 13105
law 20854
subst 20853 283 18576 18786 20855
subst 20832 20833 20708 20852 20856
refl 20829
law 20858
subst 20831 13105 20708 20857 20859
* 1 20372
= 20521 20861
refl 20515
law 20863
subst 20862 168 11471 20694 20864
subst 20523 20829 20709 20860 20865
subst 20523 20709 20533 20828 20866
subst 20523 20533 20524 20707 20867
subst 20523 20524 6215 20530 20868
subst 20522 20515 6215 20869 20864
* 7471 1
= 20871 20398
= 1 20518
= 20518 1
* 512 283
* 20875 6215
* 519 561
* 20877 7471
* 1 7471
= 20878 20879
spec 9343 283 9344
refl 20876
law 20882
subst 20880 20875 6215 20881 20883
= 1 20878
* 20877 1
* 519 571
= 20886 20887
* 2960 1
* 690 59
= 20889 20890
all 20891
spec 86 512 2652
spec 20892 283 20893
spec 20888 6215 20894
subst 20885 20876 20516 20895 20883
subst 20874 20876 20339 20884 20896
refl 20516
law 20898
subst 20873 20516 20339 20897 20899
refl 20340
law 20901
subst 20872 20339 20516 20900 20902
subst 20520 6215 20515 20870 20903
* 20372 1
* 6268 20905
* 20521 3724
= 20906 20907
* 14037 59
* 568 4077
= 20909 20910
all 20911
* 12551 59
* 1500 70
= 20913 20914
all 20915
all 20916
spec 354 168 2652
spec 20917 512 20918
spec 20912 13105 20919
spec 20908 20381 20920
subst 20514 20517 20340 20904 20921
refl 20402
law 20923
subst 20513 20402 20340 20922 20924
refl 20396
law 20926
subst 20512 20340 20402 20925 20927
subst 20401 20404 20387 20510 20928
+ 20393 1
= 20394 20930
refl 20392
law 20932
subst 20931 20338 20341 2652 20933
subst 20395 20396 20387 20929 20934
+ 20374 1
* 7472 20936
+ 20393 20488
= 20937 20938
* 20362 8
+ 20363 20494
= 20940 20941
all 20942
spec 74 6216 2652
spec 20943 20382 20944
spec 20939 1 20945
subst 20390 20392 20387 20935 20946
mp 20388 20389 20947
intro 20948
mp 20380 20384 20949
intro 20950
mp 20371 2652 20951
intro 20952
gen 20953
mp 20344 20360 20954
intro 20955
dne 20956
mp 20337 2652 20957
intro 20958
gen 20959
mp 20255 20328 20960
intro 20961
dne 20962
mp 20252 2652 20963
intro 20964
gen 20965
mp 378 2652 20966
intro 20967
dne 20968
intro 20969
intro 20970
intro 20971
intro 20972
gen 20973
gen 20974
gen 20975
gen 20976
mp 401 20242 20977
intro 20978
* 1161 69
= 20980 1
* 112 83
* 112 69
* 127 20983
= 20984 1
* 112 18725
* 146 148
= 1 20987
spec 20592 70 20593
refl 350
law 20990
subst 20988 350 20986 20989 20991
= 20984 11496
= 20983 1
* 17 148
= 1 20995
= 20995 1
= 20995 70
refl 18725
law 20999
subst 20998 70 9740 19809 21000
subst 20997 20185 20049 20206 21001
subst 20996 18725 20049 21002 21000
* 17 64
= 20562 1
* 1 69
= 20571 59
refl 21006
law 21008
subst 21007 69 824 11366 21009
* 9740 5
spec 19803 5 19804
* 70 5
= 20583 9740
refl 21013
law 21015
subst 21014 70 9740 19809 21016
= 1 20583
spec 10690 5 19814
subst 21018 21013 21004 21019 21016
subst 21005 21013 21011 21017 21020
subst 21005 21011 21006 21012 21021
subst 21005 21006 20049 21010 21022
= 20983 238
refl 83
law 21025
subst 21024 59 64 19784 21026
subst 20994 21004 20049 21023 21027
subst 20994 20049 18725 21003 21028
refl 20982
law 21030
subst 20993 83 18725 21029 21031
subst 20985 20986 350 20992 21032
spec 19122 59 19125
subst 20981 20982 350 21033 21034
gen 21035
gen 21036
gen 21037
gen 21038
mp 355 20979 21039
intro 21040
* 17 19696
s 21042
= 13088 21043
imp 21044 89
all 21045
imp 21046 89
s 59
* 6 21048
= 21049 341
spec 21045 21048 2652
s 64
* 193 21052
* 1 1
* 1 21054
s 21055
= 21053 21056
* 6 5
s 21058
* 13734 21059
= 21060 1
+ 21054 21055
+ 21054 21062
+ 21054 21063
+ 1 21064
+ 1 21065
+ 1 21066
+ 51 21067
+ 51 21068
* 193 193
* 193 21070
s 21071
* 6 6
* 6 21073
s 21074
= 1 21075
= 21075 1
+ 21068 51
+ 339 340
+ 339 21079
+ 339 21080
+ 5 21081
+ 5 21082
+ 5 21083
+ 51 21084
+ 21085 51
= 21086 1
+ 21067 51
+ 51 21088
+ 21084 51
+ 51 21090
= 21091 216
= 21090 1
+ 51 21066
+ 1 21094
spec 19249 21066 19251
+ 21066 51
+ 1 21097
+ 21083 51
+ 5 21099
= 21100 8
= 21099 1
+ 51 21065
+ 1 21103
spec 19249 21065 19251
+ 21065 51
+ 1 21106
+ 21082 51
+ 5 21108
= 21109 8
= 21108 1
+ 51 21064
+ 1 21112
spec 19249 21064 19251
+ 21064 51
+ 1 21115
+ 21081 51
+ 5 21117
= 21118 8
= 21117 1
+ 51 21063
+ 21054 21121
+ 339 216
+ 339 1
+ 51 21124
= 21123 21125
+ 19696 8
+ 19696 1
+ 5 21128
= 21127 21129
all 21130
spec 34 21054 2652
spec 21131 51 21132
spec 21126 21063 21133
+ 21063 51
+ 21054 21135
+ 21080 51
+ 339 21137
= 21138 21124
= 21137 1
+ 51 21062
+ 21054 21141
spec 21126 21062 21133
+ 21062 51
+ 21054 21144
+ 21079 51
+ 339 21146
= 21147 21124
= 21146 1
+ 51 21055
+ 21054 21150
spec 21126 21055 21133
+ 21055 51
+ 21054 21153
+ 340 51
+ 339 21155
= 21156 21124
+ 340 1
+ 1 340
= 21158 21159
spec 15 21055 2652
spec 21160 51 21161
refl 21154
law 21163
subst 21157 21153 21150 21162 21164
+ 21079 1
+ 339 21158
= 21166 21167
+ 19696 5
+ 21169 1
= 21170 21127
all 21171
spec 23 21054 2652
spec 21172 21055 21173
spec 21168 51 21174
subst 21149 21154 21151 21165 21175
subst 21149 21151 21141 21152 21176
refl 21145
law 21178
subst 21148 21144 21141 21177 21179
+ 21080 1
+ 339 21166
= 21181 21182
spec 21172 21062 21173
spec 21183 51 21184
subst 21140 21145 21142 21180 21185
subst 21140 21142 21121 21143 21186
refl 21136
law 21188
subst 21139 21135 21121 21187 21189
+ 21081 1
+ 339 21181
= 21191 21192
spec 21172 21063 21173
spec 21193 51 21194
subst 21120 21136 21122 21190 21195
subst 21120 21122 21112 21134 21196
refl 21116
law 21198
subst 21119 21115 21112 21197 21199
+ 21082 1
+ 5 21191
= 21201 21202
spec 22 21064 17781
spec 21203 51 21204
subst 21111 21116 21113 21200 21205
subst 21111 21113 21103 21114 21206
refl 21107
law 21208
subst 21110 21106 21103 21207 21209
+ 21083 1
+ 5 21201
= 21211 21212
spec 22 21065 17781
spec 21213 51 21214
subst 21102 21107 21104 21210 21215
subst 21102 21104 21094 21105 21216
refl 21098
law 21218
subst 21101 21097 21094 21217 21219
+ 21084 1
+ 5 21211
= 21221 21222
spec 22 21066 17781
spec 21223 51 21224
subst 21093 21098 21095 21220 21225
subst 21093 21095 21068 21096 21226
refl 21089
law 21228
subst 21092 21088 21068 21227 21229
+ 21085 1
+ 51 21221
= 21231 21232
spec 19743 21067 19744
spec 21233 51 21234
subst 21087 21089 21069 21230 21235
s 21068
= 1 21086
+ 21068 0
s 21239
+ 21085 0
s 21241
= 21242 193
add0 21068
law 21244
refl 21240
law 21246
subst 21243 21239 21068 21245 21247
addS 21068 0
law 21249
subst 21087 21240 21237 21248 21250
refl 21078
law 21252
subst 21238 21078 21237 21251 21253
= 21075 193
= 21074 1
+ 1 21054
+ 1 21257
+ 51 21258
* 216 21259
+ 5 339
+ 5 21261
+ 51 21262
* 9815 21263
= 21264 1
+ 1 21063
+ 21259 21266
+ 5 21080
+ 21263 21268
= 21269 1
+ 21258 21266
+ 51 21271
+ 21262 21268
+ 51 21273
= 21274 216
= 21273 1
+ 21257 21266
+ 1 21277
+ 21261 21268
+ 5 21279
= 21280 8
= 21279 1
+ 21054 21266
+ 1 21283
+ 339 21268
+ 5 21285
= 21286 8
+ 339 8
+ 5 21124
= 21288 21289
spec 21131 1 21132
spec 21290 21063 21291
refl 21284
law 21293
subst 21287 21283 21065 21292 21294
+ 21261 1
= 21296 21289
spec 22 21054 17781
spec 21297 21266 21298
subst 21282 21284 21066 21295 21299
refl 21278
law 21301
subst 21281 21277 21066 21300 21302
+ 21262 1
+ 5 21296
= 21304 21305
spec 22 21257 17781
spec 21306 21266 21307
subst 21276 21278 21067 21303 21308
refl 21272
law 21310
subst 21275 21271 21067 21309 21311
+ 21263 1
+ 51 21304
= 21313 21314
spec 19743 21258 19744
spec 21315 21266 21316
subst 21270 21272 21068 21312 21317
* 51 21259
* 1 21259
+ 21319 21320
* 51 21263
* 5 21263
+ 21322 21323
= 21324 1
+ 21259 21320
+ 21263 21323
= 21327 21313
= 21323 1
* 1 21258
+ 52 21330
* 5 21262
+ 17831 21332
= 21333 1
+ 1 21330
+ 5 21332
= 21336 8
= 21332 1
* 1 21257
+ 21054 21339
* 5 21261
+ 339 21341
= 21342 21124
* 5 8
+ 339 59
= 21344 21345
spec 73 1 17884
spec 21346 21054 21347
refl 21340
law 21349
subst 21343 21339 21062 21348 21350
spec 21346 21257 21347
subst 21338 21340 21063 21351 21352
refl 21335
law 21354
subst 21337 21330 21063 21353 21355
+ 1 21332
= 21333 21357
refl 21331
law 21359
subst 21358 52 1 17892 21360
subst 21334 21335 21266 21356 21361
spec 17899 21258 17900
subst 21329 21331 21266 21362 21363
refl 21326
law 21365
subst 21328 21320 21266 21364 21366
+ 1 21323
= 21324 21368
= 21322 1
* 51 21258
+ 14245 21371
* 51 21262
+ 14245 21373
= 21374 1
+ 51 21371
+ 51 21373
= 21377 216
= 21373 1
* 51 21257
+ 55 21380
* 51 21261
+ 717 21382
= 21383 1
+ 1 21380
+ 5 21382
= 21386 8
= 21382 1
* 51 21054
+ 55 21389
* 51 339
+ 717 21391
= 21392 1
+ 1 21389
+ 5 21391
= 21395 8
spec 56 21054 2652
refl 21394
law 21398
subst 21396 21389 21054 21397 21399
+ 1 21391
= 21392 21401
refl 21390
law 21403
subst 21402 55 1 18345 21404
subst 21393 21394 21257 21400 21405
spec 19217 1 19218
spec 19216 21054 21407
subst 21388 21390 21257 21406 21408
refl 21385
law 21410
subst 21387 21380 21257 21409 21411
+ 1 21382
= 21383 21413
refl 21381
law 21415
subst 21414 55 1 18345 21416
subst 21384 21385 21258 21412 21417
spec 19216 21257 21407
subst 21379 21381 21258 21418 21419
refl 21376
law 21421
subst 21378 21371 21258 21420 21422
+ 1 21373
= 21374 21424
refl 21372
law 21426
subst 21425 14245 51 14327 21427
subst 21375 21376 21259 21423 21428
spec 19877 21258 19878
subst 21370 21372 21259 21429 21430
refl 21321
law 21432
subst 21369 21319 21259 21431 21433
subst 21325 21326 21267 21367 21434
spec 9819 1 9820
spec 9818 21259 21436
subst 21265 21321 21267 21435 21437
subst 21265 21267 21068 21318 21438
* 216 21070
* 9815 21073
= 21441 9816
= 21073 1
* 216 216
* 9815 9815
= 21445 1
+ 216 21257
spec 19742 21257 20296
* 1 216
+ 19875 21449
* 51 9815
* 5 9815
+ 21451 21452
= 21453 1
+ 216 21449
+ 9815 21452
= 21456 19741
= 21452 1
+ 52 21054
+ 17831 339
+ 1 339
= 21460 21461
refl 21459
law 21463
subst 21462 52 1 17892 21464
spec 17899 1 17900
subst 21458 21459 21257 21465 21466
refl 21455
law 21468
subst 21457 21449 21257 21467 21469
+ 1 21452
= 21453 21471
= 21451 1
+ 14245 717
= 21474 1
+ 51 55
+ 51 717
= 21477 216
refl 21476
law 21479
subst 21478 55 1 18345 21480
+ 1 717
= 21474 21482
refl 19876
law 21484
subst 21483 14245 51 14327 21485
subst 21475 21476 216 21481 21486
spec 19877 1 19878
subst 21473 19876 216 21487 21488
refl 21450
law 21490
subst 21472 19875 216 21489 21491
subst 21454 21455 21447 21470 21492
spec 9818 216 21436
subst 21446 21450 21447 21493 21494
subst 21446 21447 21259 21448 21495
* 216 193
* 9815 6
= 21498 9816
refl 21497
law 21500
subst 21499 193 216 20317 21501
* 1 6
= 21073 21503
refl 21070
law 21505
subst 21504 193 216 20317 21506
subst 21443 21497 21444 21502 21507
subst 21443 21444 21259 21496 21508
refl 21440
law 21510
subst 21442 21070 21259 21509 21511
* 1 21073
= 21074 21513
refl 21071
law 21515
subst 21514 193 216 20317 21516
subst 21256 21440 21260 21512 21517
subst 21256 21260 21068 21439 21518
refl 21072
law 21520
subst 21255 21071 21068 21519 21521
subst 21077 21237 21078 21254 21522
subst 21077 21078 21069 21236 21523
subst 21076 21072 21069 21524 21521
+ 51 216
+ 51 21257
* 21526 21527
+ 51 9815
+ 51 21261
* 21529 21530
= 21531 1
+ 1 21266
+ 51 21533
+ 21527 21534
+ 5 21268
+ 51 21536
+ 21530 21537
= 21538 1
+ 21257 21534
+ 51 21540
+ 21261 21537
+ 51 21542
= 21543 216
= 21542 1
+ 21054 21534
+ 1 21546
+ 339 21537
+ 5 21548
= 21549 8
= 21548 1
+ 21054 21533
+ 51 21552
+ 339 21536
+ 51 21554
= 21555 216
= 21554 1
spec 21290 21266 21291
subst 21557 21284 21066 21295 21558
refl 21553
law 21560
subst 21556 21552 21066 21559 21561
spec 21126 21533 21133
subst 21551 21553 21094 21562 21563
refl 21547
law 21565
subst 21550 21546 21094 21564 21566
spec 21297 21534 21298
subst 21545 21547 21095 21567 21568
subst 21545 21095 21068 21096 21569
refl 21541
law 21571
subst 21544 21540 21068 21570 21572
+ 21530 1
+ 51 21296
= 21574 21575
spec 19743 21257 19744
spec 21576 21534 21577
subst 21539 21541 21069 21573 21578
* 51 21527
* 216 21527
+ 21580 21581
* 51 21530
* 9815 21530
+ 21583 21584
= 21585 1
+ 21527 21581
+ 21530 21584
= 21588 21574
= 21584 1
+ 1 21062
+ 21527 21591
+ 5 21079
+ 21530 21593
= 21594 1
+ 21257 21591
+ 51 21596
+ 21261 21593
+ 51 21598
= 21599 216
= 21598 1
+ 21054 21591
+ 1 21602
+ 339 21593
+ 5 21604
= 21605 8
spec 21290 21062 21291
refl 21603
law 21608
subst 21606 21602 21266 21607 21609
spec 21297 21591 21298
subst 21601 21603 21533 21610 21611
refl 21597
law 21613
subst 21600 21596 21533 21612 21614
spec 21576 21591 21577
subst 21595 21597 21534 21615 21616
* 1 21527
+ 21580 21618
* 5 21530
+ 21583 21620
= 21621 1
+ 21527 21618
+ 21530 21620
= 21624 21574
= 21620 1
+ 52 21339
+ 17831 21341
= 21628 1
+ 1 21339
+ 5 21341
= 21631 8
refl 21630
law 21633
subst 21632 21339 21062 21348 21634
+ 1 21341
= 21628 21636
refl 21627
law 21638
subst 21637 52 1 17892 21639
subst 21629 21630 21591 21635 21640
spec 17899 21257 17900
subst 21626 21627 21591 21641 21642
refl 21623
law 21644
subst 21625 21618 21591 21643 21645
+ 1 21620
= 21621 21647
= 21583 1
+ 14245 21380
+ 14245 21382
= 21651 1
+ 51 21380
+ 51 21382
= 21654 216
refl 21653
law 21656
subst 21655 21380 21257 21409 21657
= 21651 21413
refl 21650
law 21660
subst 21659 14245 51 14327 21661
subst 21652 21653 21527 21658 21662
spec 19877 21257 19878
subst 21649 21650 21527 21663 21664
refl 21619
law 21666
subst 21648 21580 21527 21665 21667
subst 21622 21623 21592 21646 21668
spec 9818 21527 21436
subst 21590 21619 21592 21669 21670
subst 21590 21592 21534 21617 21671
refl 21587
law 21673
subst 21589 21581 21534 21672 21674
+ 1 21584
= 21585 21676
refl 21582
law 21678
subst 21677 21580 21527 21665 21679
subst 21586 21587 21535 21675 21680
* 21529 1
+ 55 9816
= 21682 21683
spec 9819 216 9820
spec 21684 21527 21685
subst 21532 21582 21535 21681 21686
subst 21532 21535 21069 21579 21687
* 193 1
s 21689
* 21526 21690
* 21529 21059
= 21692 21682
= 21059 1
+ 21257 51
+ 21261 51
= 21696 1
+ 51 21054
+ 1 21698
spec 19249 21054 19251
+ 21054 51
+ 1 21701
+ 339 51
+ 5 21703
= 21704 8
= 21124 21461
spec 15 21054 2652
spec 21706 51 21707
refl 21702
law 21709
subst 21705 21701 21698 21708 21710
spec 21297 51 21298
subst 21697 21702 21699 21711 21712
subst 21697 21699 21527 21700 21713
s 21257
= 1 21696
+ 21257 0
s 21717
+ 21261 0
s 21719
= 21720 193
add0 21257
law 21722
refl 21718
law 21724
subst 21721 21717 21257 21723 21725
addS 21257 0
law 21727
subst 21697 21718 21715 21726 21728
refl 21695
law 21730
subst 21716 21695 21715 21729 21731
= 21059 193
= 21058 1
* 216 1
* 9815 5
= 21736 1
+ 55 21054
+ 717 339
= 21739 21461
refl 21738
law 21741
subst 21740 55 1 18345 21742
spec 9818 1 21436
subst 21737 21738 21257 21743 21744
= 21058 64
refl 21689
law 21747
subst 21746 193 216 20317 21748
subst 21734 21735 21257 21745 21749
refl 21690
law 21751
subst 21733 21689 21257 21750 21752
subst 21694 21715 21695 21732 21753
subst 21694 21695 21527 21714 21754
refl 21691
law 21756
subst 21693 21690 21527 21755 21757
* 1 21059
= 21060 21759
s 193
= 13734 1
+ 216 51
+ 9815 51
= 21764 1
+ 51 14353
+ 51 11507
= 21767 216
refl 21766
law 21769
subst 21768 14353 216 20301 21770
spec 19742 51 20296
subst 21765 21766 21526 21771 21772
s 216
= 1 21764
+ 216 0
s 21776
+ 9815 0
s 21778
= 21779 193
add0 216
law 21781
refl 21777
law 21783
subst 21780 21776 216 21782 21784
addS 216 0
law 21786
subst 21765 21777 21774 21785 21787
refl 21763
law 21789
subst 21775 21763 21774 21788 21790
= 13734 193
refl 21761
law 21793
subst 21792 193 216 20317 21794
subst 21762 21774 21763 21791 21795
subst 21762 21763 21526 21773 21796
* 21761 21690
refl 21798
law 21799
subst 21760 21761 21526 21797 21800
subst 21061 21691 21528 21758 21801
subst 21061 21528 21069 21688 21802
subst 21061 21069 21072 21525 21803
subst 21057 193 5 13083 21804
mp 21050 21051 21805
intro 21806
mp 21047 2652 21807
intro 21808
gen 21809
mp 196 13076 21810
intro 21811
dne 21812
intro 21813
gen 21814
mp 347 21041 21815
intro 21816
spec 198 1 2652
mp 192 21818 12161
intro 21819
gen 21820
mp 338 21817 21821
intro 21822
imp 316 89
all 21824
= 16496 17
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
imp 616 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
* 193 5
spec 300 21836 2652
spec 21835 17 21837
imp 624 89
all 21839
imp 21840 89
spec 21839 1 2652
imp 16503 624
* 381 1
+ 21844 5
= 21845 512
imp 21846 89
all 21847
imp 21848 89
imp 21849 89
imp 7088 21850
imp 21851 89
imp 21852 7097
all 21853
= 309 519
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
imp 307 21859
imp 21860 89
= 519 318
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
imp 307 21866
imp 21867 89
imp 21861 21868
all 21869
all 21870
spec 329 112 2652
spec 21871 17 21872
spec 21854 5 21873
spec 21843 1 21874
mp 316 21875 2652
mp 325 21842 21876
intro 21877
mp 21841 2652 21878
intro 21879
gen 21880
mp 21825 21838 21881
intro 21882
dne 21883
gen 21884
gen 21885
gen 21886
mp 336 21823 21887
intro 21888
mp 315 2652 16626
intro 21890
dne 21891
mp 307 2652 21892
mp 313 2652 2652
intro 21894
intro 21895
mp 315 2652 21896
intro 21897
dne 21898
spec 464 1 2652
= 1 16639
subst 21901 309 127 2652 16647
subst 6392 309 318 16648 21902
mp 319 21900 21903
intro 21904
mp 466 2652 21905
intro 21906
gen 21907
mp 312 21899 21908
intro 21909
dne 21910
mp 322 21893 21911
intro 21912
intro 21913
gen 21914
gen 21915
gen 21916
gen 21917
mp 330 21889 21918
intro 21919
= 289 168
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 287 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 299 21930
all 21931
= 13089 0
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
imp 13087 21937
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
ind 299
+ 58 0
= 21944 0
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 220 21949
imp 21950 89
spec 21940 0 2652
mp 220 2652 20257
* 193 0
+ 21954 0
= 21955 0
spec 21946 0 2652
* 6 0
+ 21958 0
= 21959 1
mul0 193
law 21961
add0 21954
law 21963
subst 21960 21954 0 21962 21964
mp 21956 21957 21965
intro 21966
mp 21948 21953 21967
intro 21968
mp 21951 21952 21969
intro 21970
mp 21942 21943 21971
+ 571 5
= 21973 283
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
imp 13104 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
mp 293 2652 2652
intro 21984
intro 21985
mp 295 2652 21986
intro 21987
dne 21988
+ 16677 5
= 21990 561
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
imp 751 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
= 6 283
imp 22001 89
= 13464 561
imp 22003 89
all 22004
imp 22005 89
+ 571 168
= 22007 283
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 22006 22012
imp 22013 89
spec 21998 6 2652
imp 11506 89
= 7508 5
imp 22017 89
all 22018
imp 22019 89
imp 22016 22020
imp 6330 22021
spec 210 6 2652
spec 22022 283 22023
mp 15890 22024 2652
mp 22002 22025 2652
mp 22006 2652 22026
+ 288 6
= 22028 168
spec 22009 1 2652
+ 568 168
= 22031 1
s 289
s 16669
= 22034 193
refl 22033
law 22036
subst 22035 289 17 2652 22037
addS 288 5
law 22039
subst 22032 22033 168 22038 22040
mp 22029 22030 22041
intro 22042
mp 22011 22027 22043
intro 22044
mp 22014 22015 22045
intro 22046
mp 22000 2652 22047
intro 22048
+ 571 0
= 22050 283
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
imp 14790 22055
imp 22056 89
spec 21998 0 2652
spec 220 112 2652
mp 14790 2652 22059
* 283 193
+ 22061 0
= 22062 168
spec 22052 193 2652
+ 17091 0
= 22065 1
+ 288 283
= 16936 1
+ 64 1
+ 64 168
= 22069 22070
= 1 561
= 1 168
refl 6
law 22074
subst 22073 6 283 2652 22075
subst 22072 283 6 22076 11387
+ 58 6
refl 22078
law 22079
subst 22071 6 283 22077 22080
subst 22068 22028 168 22041 22081
mulS 283 1
law 22083
add0 22061
law 22085
subst 22066 22061 22067 22084 22086
subst 22066 22067 168 22082 22087
mp 22063 22064 22088
intro 22089
mp 22054 22060 22090
intro 22091
mp 22057 22058 22092
intro 22093
mp 22000 2652 22094
intro 22095
mp 22002 22049 22096
intro 22097
dne 22098
mp 22000 2652 22099
intro 22100
gen 22101
mp 292 21989 22102
intro 22103
dne 22104
intro 22105
mp 295 2652 16827
intro 22107
dne 22108
mp 287 22106 22109
mp 21983 2652 22110
intro 22111
gen 22112
mp 298 2652 22113
intro 22114
dne 22115
intro 22116
gen 22117
mp 21932 21972 22118
gen 22119
mp 301 21920 22120
intro 22121
= 8 283
imp 22123 89
all 22124
imp 22125 89
imp 22126 268
imp 229 22127
all 22128
imp 22129 272
imp 22130 89
imp 22131 89
imp 229 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 280 22137
all 22138
= 8 0
imp 22140 89
all 22141
imp 22142 89
imp 22143 268
imp 229 22144
all 22145
imp 22146 200
imp 22147 89
imp 22148 89
imp 229 22149
imp 22150 89
imp 22151 89
all 22152
imp 22153 89
ind 280
= 59 168
imp 22156 89
all 22157
imp 22158 89
imp 22143 22159
imp 229 22160
all 22161
imp 102 89
imp 22162 22163
imp 22164 89
imp 22165 89
imp 220 22166
imp 22167 89
spec 22152 193 2652
= 216 0
imp 22170 89
all 22171
imp 22172 89
spec 181 0 2652
spec 12186 1 12187
spec 12185 0 22175
mp 229 22176 2652
mp 22143 22177 2652
mp 22173 22174 22178
intro 22179
dne 22180
intro 22181
intro 22182
gen 22183
mp 22162 2652 22184
mp 102 22185 16478
intro 22186
mp 22165 21953 22187
intro 22188
mp 22168 22169 22189
intro 22190
mp 22154 22155 22191
= 8 561
imp 22193 89
all 22194
imp 22195 89
imp 22196 268
imp 229 22197
all 22198
imp 635 89
imp 22199 22200
imp 22201 89
imp 22202 89
imp 229 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
* 5 168
= 216 22209
imp 22210 89
all 22211
imp 22212 89
* 17 283
= 59 22214
imp 22215 89
all 22216
imp 22217 89
imp 22126 22218
imp 229 22219
all 22220
= 113 22209
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
imp 22221 22226
imp 22227 89
imp 22228 89
imp 22213 22229
imp 22230 89
spec 22206 21503 2652
spec 235 6 11074
mp 229 22233 2652
spec 220 5 2652
mp 12181 22234 22235
mp 22213 2652 22236
imp 22073 89
= 70 112
imp 22239 89
all 22240
imp 22241 89
= 70 148
imp 22243 89
all 22244
imp 22245 89
imp 22242 22246
spec 249 1 2652
spec 248 5 22248
spec 22247 168 22249
imp 363 416
imp 229 22251
spec 22252 1 2652
mp 229 22253 2652
spec 251 17 7627
spec 209 168 7625
mp 22126 22256 2652
mp 22238 22257 2652
mp 287 22255 22258
mp 264 22254 22259
mp 268 22250 22260
mp 22218 2652 22261
intro 22262
= 64 22209
spec 22216 5 2652
= 9740 22214
subst 4612 1 168 2652 4628
* 1 283
= 288 22268
spec 66 168 2652
spec 22269 5 22270
subst 22266 168 1 22267 22271
mp 22264 22265 22272
intro 22273
mp 22218 2652 22274
intro 22275
mp 22238 22263 22276
intro 22277
dne 22278
intro 22279
intro 22280
gen 22281
mp 22221 2652 22282
= 8 22209
imp 22284 89
all 22285
imp 22286 89
spec 15695 1 15696
spec 8884 21503 22288
mp 121 22289 2652
spec 259 1 2652
spec 258 6 22291
mp 12181 22292 22235
mp 22287 22290 22293
mp 22225 22283 22294
intro 22295
mp 22228 22237 22296
intro 22297
mp 22231 22232 22298
intro 22299
intro 22300
mp 121 2652 2652
intro 22302
intro 22303
mp 273 2652 22304
intro 22305
dne 22306
mp 121 22301 22307
intro 22308
mp 271 2652 2652
intro 22310
intro 22311
mp 273 2652 22312
intro 22313
dne 22314
mp 271 22309 22315
intro 22316
mp 274 2652 2652
intro 22318
intro 22319
mp 276 2652 22320
intro 22321
dne 22322
mp 274 22317 22323
intro 22324
mp 276 2652 15851
intro 22326
dne 22327
mp 229 22325 22328
intro 22329
mp 277 22330 2652
mp 22208 2652 22331
intro 22332
gen 22333
mp 279 2652 22334
intro 22335
dne 22336
intro 22337
gen 22338
mp 22139 22192 22339
gen 22340
mp 282 22122 22341
intro 22342
+ 11476 1
= 22344 69
imp 22345 89
all 22346
imp 22347 89
= 25 11476
imp 22349 89
all 22350
imp 22351 89
= 113 11478
imp 22353 89
all 22354
imp 22355 89
+ 11478 1
= 22357 5
imp 22358 89
all 22359
imp 22360 89
imp 22361 121
imp 22356 22362
spec 8885 17831 8886
spec 22363 59 22364
= 5 17831
spec 17188 17831 17189
= 1 11476
refl 17831
law 22369
subst 22368 17831 5 17856 22370
mp 22366 22367 22371
mp 22352 22365 22372
= 22357 148
imp 22374 89
all 22375
imp 22376 89
imp 229 22377
imp 11137 22378
all 11147
= 8399 148
imp 22381 89
all 22382
imp 22383 89
imp 108 22384
imp 14832 22385
all 22386
all 22387
spec 157 5 2652
spec 22388 5 22389
spec 22380 51 22390
spec 22379 1 22391
mp 15882 22392 15884
mp 229 22393 2652
mp 22348 22373 22394
intro 22395
gen 22396
gen 22397
mp 260 22343 22398
intro 22399
+ 11509 1
= 22401 11507
imp 22402 89
all 22403
imp 22404 89
= 18500 18
imp 22406 89
all 22407
imp 22408 89
imp 22409 8882
all 22410
spec 166 5 2652
spec 22411 1 22412
spec 164 51 22413
= 169 11507
imp 22415 89
all 22416
imp 22417 89
= 22401 168
imp 22419 89
all 22420
imp 22421 89
+ 18771 1
= 22423 283
imp 22424 89
all 22425
imp 22426 89
= 22423 5
imp 22428 89
all 22429
imp 22430 89
imp 6330 22431
imp 22427 22432
+ 8792 1
= 22434 17
imp 22435 89
all 22436
imp 22437 89
= 22434 5
imp 22439 89
all 22440
imp 22441 89
imp 108 22442
imp 22438 22443
all 22444
spec 125 11507 2652
spec 22445 6 22446
spec 22433 14353 22447
= 11507 6
imp 11511 22431
spec 110 11507 2652
spec 22450 6 22451
subst 22073 6 9815 11528 22075
subst 11511 9815 6 22453 11508
mp 22449 22452 22454
mp 22422 22448 22455
= 7 11507
imp 22457 89
all 22458
imp 22459 89
imp 186 6330
imp 14848 22461
spec 12733 193 12734
spec 22462 14353 22463
mp 173 22464 2652
= 193 14353
imp 20299 186
spec 110 193 2652
spec 22467 14353 22468
subst 20302 14353 216 20301 20315
subst 20299 216 14353 22470 20317
mp 22466 22469 22471
mp 22460 22465 22472
mp 22418 22456 22473
mp 22405 22414 22474
intro 22475
gen 22476
gen 22477
mp 253 22400 22478
intro 22479
= 11496 348
imp 22481 89
all 22482
imp 22483 89
* 112 64
= 22485 69
spec 22482 64 2652
* 127 824
= 22488 1
* 238 5
* 1171 17
= 22491 9740
refl 22490
law 22493
subst 22492 238 17 2652 22494
= 1 22491
spec 19123 1 19124
spec 18655 5 22497
subst 22496 22490 22485 22498 22494
subst 22489 22490 69 22495 22499
mp 22486 22487 22500
intro 22501
mp 22484 2652 22502
intro 22503
gen 22504
mp 241 2652 22505
intro 22506
dne 22507
intro 22508
gen 22509
gen 22510
gen 22511
mp 250 22480 22512
intro 22513
+ 14245 1
= 22515 69
imp 22516 89
all 22517
imp 22518 89
= 216 14245
imp 22520 89
all 22521
imp 22522 89
= 22515 5
imp 22524 89
all 22525
imp 22526 89
imp 22527 229
imp 22523 22528
spec 12186 14245 12187
spec 22529 59 22530
= 51 14245
= 51 1
imp 22533 229
spec 110 51 2652
spec 22534 14245 22535
= 1 14245
refl 14245
law 22538
subst 22537 14245 51 14327 22539
mp 22532 22536 22540
mp 22523 22531 22541
= 22515 148
imp 22543 89
all 22544
imp 22545 89
imp 229 22546
imp 493 22547
= 14428 1171
imp 22549 89
all 22550
imp 22551 89
imp 108 22552
imp 359 22553
all 22554
spec 17396 5 17397
spec 22555 51 22556
spec 22548 1 22557
mp 225 22558 2652
mp 229 22559 2652
mp 22519 22542 22560
intro 22561
intro 22562
gen 22563
gen 22564
mp 237 22514 22565
intro 22566
gen 12193
mp 221 22567 22568
intro 22569
spec 12733 1 12734
spec 6332 5 22571
spec 13715 1 13716
mp 108 22573 2652
mp 187 22574 2652
mp 186 22572 22575
mp 204 22576 2652
mp 14376 14377 22577
intro 22578
dne 22579
intro 22580
intro 22581
gen 22582
gen 22583
mp 215 22570 22584
intro 22585
mp 192 21818 2652
spec 1735 1 2652
+ 561 5
= 22589 1
= 1 133
refl 135
law 22592
subst 22591 135 17 2652 22593
subst 1678 17 135 22594 4740
= 22589 128
+ 51 5479
+ 112 193
+ 127 6
= 1 22599
= 22599 1
+ 112 216
+ 127 9815
= 22603 1
+ 51 113
+ 51 4551
= 22606 216
spec 18188 1 18189
refl 22605
law 22609
subst 22607 113 5479 22608 22610
+ 127 216
+ 51 128
= 22612 22613
spec 18200 51 18201
spec 22614 1 22615
subst 22604 22605 22597 22611 22616
= 22599 128
refl 22598
law 22619
subst 22618 193 216 20317 22620
subst 22601 22602 22597 22617 22621
subst 22600 22598 22597 22622 22620
+ 18576 1
+ 1942 5
= 22625 1
+ 1942 1
= 22627 22613
spec 19743 112 19744
spec 22628 1 22629
subst 22626 22605 22597 22611 22630
= 22589 13
refl 665
law 22633
subst 22632 283 18576 18786 22634
subst 22590 22624 22597 22631 22635
subst 22590 22597 22598 22623 22636
subst 22596 193 5 13083 22637
subst 22590 135 17 22595 22638
mp 6323 22588 22639
intro 22640
mp 1737 2652 22641
intro 22642
gen 22643
mp 196 22587 22644
intro 22645
dne 22646
mp 6326 2652 22647
intro 22648
= 112 113
= 1 14554
refl 11514
law 22652
subst 22651 11514 17 20684 22653
subst 22650 0 1 12159 22654
subst 5667 25 5 2652 22655
mp 37 2652 22656
intro 22657
dne 22658
mp 6326 2652 22659
intro 22660
mp 192 22649 22661
intro 22662
dne 22663
mp 6326 2652 22664
intro 22665
gen 22666
mp 107 2652 22667
intro 22668
dne 22669
intro 22670
intro 22671
gen 22672
gen 22673
mp 211 22586 22674
intro 22675
imp 186 89
= 8 168
imp 22678 89
all 22679
imp 22680 89
imp 22677 22681
all 22682
imp 206 22683
all 22684
imp 97 89
imp 22686 22143
all 22687
ind 206
mp 97 2652 8234
intro 22690
dne 22691
intro 22692
gen 22693
mp 22688 22689 22694
= 25 283
imp 22696 89
all 22697
imp 22698 89
spec 175 1 2652
spec 174 17 22700
imp 22200 363
spec 22702 1 2652
imp 635 14812
spec 175 17 2652
spec 22704 1 22705
mp 121 22706 2652
subst 7556 193 5 13083 22707
mp 6326 2652 22708
intro 22709
mp 272 22703 22710
mp 264 22701 22711
subst 22196 193 5 13083 22712
mp 22699 2652 22713
intro 22714
gen 22715
mp 196 22587 22716
intro 22717
dne 22718
mp 22681 2652 22719
intro 22720
spec 97 6 2652
subst 22126 0 1 12159 22722
mp 22681 2652 22723
intro 22724
mp 192 22721 22725
intro 22726
dne 22727
intro 22728
gen 22729
intro 22730
gen 22731
mp 22685 22695 22732
mp 207 22676 22733
intro 22734
= 193 0
imp 22736 89
= 6 193
imp 22738 89
all 22739
imp 22740 89
imp 22737 22741
imp 198 22742
all 22743
imp 13044 89
= 0 193
imp 22746 89
all 22747
imp 22748 89
imp 22745 22749
ind 198
mp 13044 2652 8840
intro 22752
dne 22753
intro 22754
mp 22750 22751 22755
= 193 193
spec 22739 1 2652
refl 193
law 22759
mp 22757 22758 22760
intro 22761
intro 22762
intro 22763
gen 22764
mp 22744 22756 22765
mp 199 22735 22766
intro 22767
mp 186 22572 2652
spec 109 5 9006
subst 1323 5 1 2652 3698
mp 4612 22770 22771
mp 204 22769 22772
mp 14376 14377 22773
intro 22774
intro 22775
gen 22776
gen 22777
mp 190 22768 22778
intro 22779
nz 1
law 22781
+ 5 193
= 22783 11512
+ 1 6
= 22785 8202
= 6 0
imp 22786 22787
+ 1 168
= 22789 13
= 168 5
imp 22790 22791
all 22792
spec 46 193 2652
spec 22793 0 22794
spec 22788 5 22795
+ 17 6
= 22797 1
= 1 11514
refl 11512
law 22800
subst 22799 11512 5 11518 22801
subst 20275 5 11512 22802 2652
+ 17 9815
= 22804 1
+ 17 216
= 22806 20284
spec 5836 51 5837
spec 22807 1 22808
subst 22805 19248 20272 20282 22809
= 22797 25
refl 22783
law 22812
subst 22811 193 216 20317 22813
subst 22798 19247 20272 22810 22814
subst 22798 20272 7 20294 22815
subst 22798 7 11512 22803 22816
mp 22784 22796 22817
mp 22736 22782 22818
mp 89 2652 22819
intro 22820
gen 22821
mp 179 2652 22822
intro 22823
dne 22824
intro 22825
gen 22826
mp 182 22780 22827
intro 22828
spec 14846 1 2652
= 11610 193
= 1 135
refl 25
law 22833
subst 22832 25 5 2652 22834
subst 1323 5 25 22835 3698
= 11610 1
+ 51 42
s 25
= 1 7438
= 7438 1
+ 42 51
+ 5 112
+ 22843 51
= 22844 1
+ 1 11471
spec 19249 17 19251
+ 1 11509
+ 5 18771
= 22849 8
refl 22848
law 22851
subst 22850 11509 11471 20679 22852
+ 22843 1
= 22854 5834
spec 22 17 17781
spec 22855 51 22856
subst 22845 22848 22846 22853 22857
subst 22845 22846 22838 22847 22858
s 42
= 1 22844
+ 42 0
s 22862
+ 22843 0
s 22864
= 22865 193
add0 42
law 22867
refl 22863
law 22869
subst 22866 22862 42 22868 22870
addS 42 0
law 22872
subst 22845 22863 22860 22871 22873
refl 22842
law 22875
subst 22861 22842 22860 22874 22876
= 7438 193
spec 9926 1 9927
refl 22839
law 22880
subst 22878 25 42 22879 22881
subst 22841 22860 22842 22877 22882
subst 22841 22842 22838 22859 22883
subst 22840 22839 22838 22884 22881
+ 18576 5
= 22886 1
+ 51 135
= 22888 216
refl 20284
law 22890
subst 22889 25 42 22879 22891
= 22624 22605
spec 19743 17 19744
spec 22893 1 22894
subst 22887 20284 22838 22892 22895
= 11610 13
refl 169
law 22898
subst 22897 168 11471 20694 22899
subst 22837 20283 22838 22896 22900
subst 22837 22838 22839 22885 22901
subst 22831 25 5 22836 22902
mp 170 22830 22903
intro 22904
mp 14848 2652 22905
intro 22906
gen 22907
mp 107 2652 22908
intro 22909
dne 22910
intro 22911
gen 22912
gen 22913
mp 176 22829 22914
intro 22915
spec 130 1 2652
+ 113 5
= 22918 18
= 18500 113
= 4551 112
imp 22920 22921
= 15399 8
= 4553 5
imp 22923 22924
all 22925
spec 40 113 2652
spec 22926 17 22927
spec 22922 5 22928
+ 4551 17
= 22930 1
+ 1 22843
+ 133 5
= 1 22933
= 22933 1
+ 17 127
+ 22936 5
= 22937 1
+ 5 5479
spec 32 112 5838
+ 17 4551
= 22941 25
refl 5834
law 22943
subst 22942 113 5479 22608 22944
+ 22936 1
+ 17 128
= 22946 22947
spec 5851 112 5852
spec 22948 1 22949
subst 22938 5834 22939 22945 22950
subst 22938 22939 22932 22940 22951
= 22933 13
spec 18188 5 18189
refl 159
law 22955
subst 22953 135 22843 22954 22956
subst 22935 22854 22932 22952 22957
subst 22934 159 22932 22958 22956
+ 5479 5
+ 5 127
+ 22961 17
= 22962 1
+ 1 135
+ 5 133
= 22965 8
refl 22964
law 22967
subst 22966 135 22843 22954 22968
+ 22961 1
= 22970 18209
spec 22 112 17781
spec 22971 5 22972
subst 22963 22964 22932 22969 22973
= 22930 42
refl 22918
law 22976
subst 22975 113 5479 22608 22977
subst 22931 22960 22932 22974 22978
subst 22931 22932 159 22959 22979
subst 22931 159 18 2652 22980
mp 22919 22929 22981
mp 114 22917 22982
intro 22983
mp 132 2652 22984
intro 22985
gen 22986
mp 162 2652 22987
intro 22988
dne 22989
intro 22990
gen 22991
gen 22992
gen 22993
mp 167 22916 22994
intro 22995
= 2110 146
imp 22997 89
all 22998
imp 22999 89
= 2877 2109
imp 23001 89
all 23002
imp 23003 89
+ 1635 11496
+ 2109 23005
= 23006 146
spec 23002 23005 2652
+ 8894 64
+ 2876 23009
= 23010 1562
= 1 5118
refl 475
law 23013
subst 23012 475 127 2652 23014
subst 5475 127 475 23015 5477
* 5118 5
+ 8894 23017
+ 2876 23018
* 5118 1
= 23019 23020
= 1 4551
refl 113
law 23023
subst 23022 113 17 2652 23024
subst 1678 17 113 23025 4740
= 23019 1
+ 1635 1422
+ 8905 23028
+ 64 23029
* 475 113
* 5118 4551
= 1 23032
= 23032 1
+ 5 364
* 23035 5479
+ 17 512
* 23037 22961
= 23038 1
+ 64 1635
+ 8905 1422
+ 23040 23041
+ 824 8894
+ 1231 9326
+ 23043 23044
= 23045 1
+ 1635 23041
+ 64 23047
+ 8894 23044
+ 824 23049
= 23050 825
+ 8894 9990
+ 1231 10409
= 23052 23053
spec 20737 8905 20738
spec 23054 1422 23055
refl 23048
law 23057
subst 23051 23047 23029 23056 23058
+ 23043 1
+ 824 10409
= 23060 23061
spec 18567 1635 18568
spec 23062 23041 23063
subst 23046 23048 23030 23059 23064
* 5 5479
* 364 5479
+ 23066 23067
* 17 22961
* 512 22961
+ 23069 23070
= 23071 1
+ 23040 23067
+ 23043 23070
= 23074 23060
= 23070 1
+ 8904 2109
+ 8422 2876
= 23078 1
+ 8905 2109
+ 1231 2876
= 23081 9990
refl 23080
law 23083
subst 23082 2109 1422 3716 23084
+ 1 2876
= 23078 23086
refl 23077
law 23088
subst 23087 8904 8905 18273 23089
subst 23079 23080 23041 23085 23090
* 512 8
+ 8422 3108
= 23092 23093
spec 3727 1 3728
spec 23094 112 23095
subst 23076 23077 23041 23091 23096
refl 23073
law 23098
subst 23075 23067 23041 23097 23099
+ 1 23070
= 23071 23101
= 23069 1
+ 59 1635
+ 69 8894
= 23105 20558
refl 23104
law 23107
subst 23106 59 64 19784 23108
spec 17847 1 17848
spec 72 112 23110
subst 23103 23104 23040 23109 23111
refl 23068
law 23113
subst 23102 23066 23040 23112 23114
subst 23072 23073 23042 23100 23115
* 23037 1
+ 70 3108
= 23117 23118
* 135 1
+ 238 59
= 23120 23121
all 23122
spec 80 5 2652
spec 23123 364 23124
spec 23119 5479 23125
subst 23039 23068 23042 23116 23126
subst 23039 23042 23030 23065 23127
* 23035 113
* 23037 4551
= 23130 23117
refl 23129
law 23132
subst 23131 113 5479 22608 23133
* 1 4551
= 23032 23135
spec 4110 5 4111
refl 23031
law 23138
subst 23136 475 23035 23137 23139
subst 23034 23129 23036 23134 23140
subst 23034 23036 23030 23128 23141
subst 23033 23031 23030 23142 23139
+ 8905 1635
+ 64 23144
+ 1422 23145
+ 1231 8894
+ 824 23147
+ 9326 23148
= 23149 1
+ 1422 23144
+ 64 23151
+ 9326 23147
+ 824 23153
= 23154 825
= 23153 1
+ 1422 1635
+ 8905 23157
+ 9326 8894
+ 1231 23159
= 23160 9990
+ 9326 1
+ 1 9326
= 23162 23163
spec 15 1422 2652
spec 23164 1635 23165
refl 23158
law 23167
subst 23161 23157 23028 23166 23168
+ 9326 9990
+ 1231 23162
= 23170 23171
+ 3032 8
+ 3032 1
+ 5 23174
= 23173 23175
all 23176
spec 34 1422 2652
spec 23177 8905 23178
spec 23172 1635 23179
subst 23156 23158 23029 23169 23180
refl 23152
law 23182
subst 23155 23151 23029 23181 23183
+ 9326 825
+ 824 23162
= 23185 23186
spec 23177 64 23178
spec 23187 23144 23188
subst 23150 23152 23030 23184 23189
* 475 1
+ 1635 23191
+ 1422 23192
+ 9326 23018
= 23194 23162
= 23018 1
+ 64 8905
+ 1635 23197
+ 824 1231
+ 8894 23199
= 23200 1
+ 1635 8905
+ 64 23202
+ 8894 1231
+ 824 23204
= 23205 825
spec 20559 8905 20560
refl 23203
law 23208
subst 23206 23202 23144 23207 23209
+ 8894 825
= 23211 23061
spec 20737 64 20738
spec 23212 8905 23213
subst 23201 23203 23145 23210 23214
= 23018 10409
= 23017 1
* 23035 1
* 23037 5
= 23219 1
+ 59 8904
+ 69 8422
= 23222 1
+ 64 8904
+ 824 8422
= 23225 825
refl 23224
law 23227
subst 23226 8904 8905 18273 23228
= 23222 18277
refl 23221
law 23231
subst 23230 59 64 19784 23232
subst 23223 23224 23197 23229 23233
spec 23119 1 23125
subst 23220 23221 23197 23234 23235
= 23017 64
refl 23191
law 23238
subst 23237 475 23035 23137 23239
subst 23217 23218 23197 23236 23240
refl 23192
law 23242
subst 23216 23191 23197 23241 23243
subst 23196 23198 23145 23215 23244
refl 23193
law 23246
subst 23195 23192 23145 23245 23247
+ 1 23018
= 23019 23249
+ 2109 23192
refl 23251
law 23252
subst 23250 2109 1422 3716 23253
subst 23027 23193 23146 23248 23254
subst 23027 23146 23030 23190 23255
subst 23027 23030 23031 23143 23256
subst 23021 113 17 23026 23257
subst 23011 475 127 23016 23258
mp 23007 23008 23259
intro 23260
mp 23004 2652 23261
intro 23262
gen 23263
mp 116 2652 23264
intro 23265
dne 23266
mp 23000 2652 23267
intro 23268
gen 23269
mp 131 2652 23270
intro 23271
dne 23272
intro 23273
intro 23274
gen 23275
gen 23276
gen 23277
gen 23278
mp 158 22996 23279
intro 23280
+ 6832 1
= 23282 133
imp 23283 89
all 23284
imp 23285 89
+ 11596 1
= 23287 6832
imp 23288 89
all 23289
imp 23290 89
+ 6832 8
= 23292 133
spec 23289 8 2652
+ 11596 18
= 23295 5479
+ 5118 1
= 23295 23297
= 23295 1
+ 112 364
+ 5 23300
+ 1 23301
+ 475 113
+ 5118 4551
= 1 23304
= 23304 1
+ 23035 5479
+ 23037 22961
= 23308 1
+ 1 23300
+ 5 23310
spec 32 23300 5838
+ 364 5479
+ 5 23313
+ 512 22961
+ 17 23315
= 23316 25
= 23315 1
+ 1 6832
+ 5 11596
= 23320 8
spec 4110 112 4111
refl 23319
law 23323
subst 23321 6832 23300 23322 23324
+ 512 8
+ 5 1945
= 23326 23327
+ 519 8
+ 5 6312
= 23329 23330
all 23331
spec 34 364 2652
spec 23332 1 23333
spec 23328 112 23334
subst 23318 23319 23310 23325 23335
refl 23314
law 23337
subst 23317 23313 23310 23336 23338
+ 23037 1
+ 17 1945
= 23340 23341
spec 5851 364 5852
spec 23342 5479 23343
subst 23309 23314 23311 23339 23344
subst 23309 23311 23302 23312 23345
+ 23035 113
+ 23037 4551
= 23348 23340
refl 23347
law 23350
subst 23349 113 5479 22608 23351
+ 1 4551
= 23304 23353
refl 23303
law 23355
subst 23354 475 23035 23137 23356
subst 23306 23347 23307 23352 23357
subst 23306 23307 23302 23346 23358
subst 23305 23303 23302 23359 23356
+ 23300 13
+ 127 512
+ 23362 5795
= 23363 1
+ 1 23035
+ 112 23365
+ 5 23037
+ 127 23367
= 23368 1
+ 112 23035
+ 1 23370
+ 127 23037
+ 5 23372
= 23373 8
+ 127 25
= 23375 22947
spec 18200 5 18201
spec 23376 364 23377
refl 23371
law 23379
subst 23374 23370 23301 23378 23380
spec 18210 23035 18211
subst 23369 23371 23302 23381 23382
+ 364 13
+ 112 23384
+ 512 5795
+ 127 23386
= 23387 128
= 23386 1
+ 1 475
+ 5 5118
= 23391 8
refl 23390
law 23393
subst 23392 475 23035 23137 23394
spec 23328 5 23334
subst 23389 23390 23365 23395 23396
refl 23385
law 23398
subst 23388 23384 23365 23397 23399
+ 23362 1
+ 127 1945
= 23401 23402
+ 475 1
= 23404 18197
all 23405
spec 23 112 2652
spec 23406 364 23407
spec 23403 13 23408
subst 23364 23385 23366 23400 23409
subst 23364 23366 23302 23383 23410
+ 23300 8
+ 23362 18
= 23413 23401
refl 23412
law 23415
subst 23414 8 13 5822 23416
+ 1 18
= 23295 23418
refl 23292
law 23420
subst 23419 6832 23300 23322 23421
subst 23299 23412 23361 23417 23422
subst 23299 23361 23302 23411 23423
subst 23299 23302 23303 23360 23424
subst 23298 113 17 23026 23425
subst 23296 475 127 23016 23426
mp 23293 23294 23427
intro 23428
mp 23291 2652 23429
intro 23430
gen 23431
mp 116 2652 23432
intro 23433
dne 23434
mp 23286 2652 23435
intro 23436
gen 23437
mp 131 2652 23438
intro 23439
dne 23440
intro 23441
intro 23442
gen 23443
gen 23444
gen 23445
gen 23446
mp 145 23281 23447
intro 23448
= 18208 17
spec 14830 8 2652
+ 364 18
= 23452 1
= 23452 13
= 1 4553
subst 23455 4551 112 2652 15527
subst 4557 112 4551 23456 4559
+ 1 22961
+ 4553 5
= 1 23459
= 23459 1
+ 15699 5
= 23462 1
+ 5 14954
spec 32 127 5838
+ 17 475
= 23466 25
spec 8795 1 8796
refl 18209
law 23469
subst 23467 128 14954 23468 23470
+ 15699 1
+ 17 8793
= 23472 23473
spec 5851 127 5852
spec 23474 1 23475
subst 23463 18209 23464 23471 23476
subst 23463 23464 23458 23465 23477
= 23459 13
spec 8795 5 8796
refl 18500
law 23481
subst 23479 4551 22961 23480 23482
subst 23461 22970 23458 23478 23483
subst 23460 18500 23458 23484 23482
+ 127 13
+ 364 5795
= 23487 1
+ 5 4553
= 23489 8
refl 23353
law 23491
subst 23490 4551 22961 23480 23492
all 23328
spec 34 127 2652
spec 23494 1 23495
spec 18199 5 23496
subst 23488 23353 23458 23493 23497
= 23452 8793
refl 18208
law 23500
subst 23499 8 13 5822 23501
subst 23453 23486 23458 23498 23502
subst 23453 23458 18500 23485 23503
subst 23454 4551 112 23457 23504
subst 23453 113 17 23026 23505
mp 23450 23451 23506
intro 23507
mp 14832 2652 23508
intro 23509
gen 23510
mp 116 2652 23511
intro 23512
dne 23513
mp 8882 2652 23514
intro 23515
gen 23516
mp 116 2652 23517
intro 23518
dne 23519
intro 23520
intro 23521
gen 23522
gen 23523
gen 23524
mp 126 23449 23525
intro 23526
= 11512 1
spec 106 0 2652
= 11514 1
subst 23530 5 1 2652 11518
mp 23528 23529 23531
intro 23532
intro 23533
gen 23534
gen 23535
mp 111 23527 23536
intro 23537
= 14353 193
spec 100 51 2652
= 1 6
subst 23541 193 216 20317 22760
subst 20303 216 193 23542 20301
mp 23539 23540 23543
intro 23544
gen 23545
mp 103 23538 23546
intro 23547
spec 95 1 2652
mp 3 23549 11847
intro 23550
gen 23551
mp 98 23548 23552
intro 23553
= 8202 1
spec 90 0 2652
mp 23555 23556 20307
intro 23557
gen 23558
mp 93 23554 23559
intro 23560
* 69 193
* 5 193
* 17 23563
= 23562 23564
imp 84 23565
all 23566
* 59 0
* 1 0
* 5 23569
= 23568 23570
ind 84
* 69 0
= 23573 1
* 17 0
= 23575 70
= 1 13046
mul0 1
law 23578
refl 23569
law 23580
subst 23577 23569 0 23579 23581
refl 13046
law 23583
subst 23576 0 23569 23582 23584
= 1 23575
mul0 5
law 23587
subst 23586 13046 0 23588 23584
subst 8831 13046 23570 23585 23589
mul0 59
law 23591
subst 23574 0 23570 23590 23592
mp 23571 23572 23593
* 348 6
= 23595 1
+ 82 69
* 348 5
+ 23598 348
= 23599 1
+ 83 69
+ 20983 348
= 23602 1
+ 59 5
* 17 23604
+ 69 17
* 112 23606
= 23607 238
= 1 1750
mulS 5 1
law 23610
refl 23563
law 23612
subst 23609 23563 23604 23611 23613
refl 23605
law 23615
subst 23608 23604 23563 23614 23616
= 1 23607
* 112 1266
+ 20983 238
= 23619 23620
spec 11499 59 11500
spec 23621 5 23622
subst 23618 23605 23601 23623 23616
subst 23603 23605 23564 23617 23624
= 23599 11485
refl 23597
law 23627
subst 23626 82 83 2652 23628
subst 23600 23601 23564 23625 23629
mulS 69 1
law 23631
subst 23596 23597 23564 23630 23632
intro 23633
gen 23634
mp 23567 23594 23635
gen 23636
gen 23637
mp 87 23561 23638
intro 23639
* 5470 5
= 23641 1
* 1 18
* 5 5470
= 23644 1
+ 9740 64
+ 1635 824
= 23647 1
+ 70 64
+ 148 824
= 23650 1209
spec 66 1 2652
spec 65 5 23652
refl 23649
law 23654
subst 23651 64 59 23653 23655
= 23647 11361
spec 65 17 23652
refl 23646
law 23659
subst 23657 9740 70 23658 23660
subst 23648 23649 77 23656 23661
* 5 113
+ 1635 59
= 23663 23664
spec 73 17 17884
spec 23665 5 23666
subst 23645 23646 77 23662 23667
* 5470 1
* 1 5470
= 23669 23670
spec 66 18 2652
spec 23671 1 23672
subst 23642 23643 77 23668 23673
gen 23674
gen 23675
gen 23676
mp 81 23640 23677
intro 23678
* 17 22783
* 17 193
+ 69 23681
= 23680 23682
imp 72 23683
all 23684
* 5 8202
+ 59 13046
= 23686 23687
ind 72
* 17 11512
= 23690 1
= 69 1
+ 59 0
+ 69 0
= 23694 1266
refl 23693
law 23696
subst 23695 0 13046 23589 23697
= 1 23694
add0 59
law 23700
subst 23699 23693 59 23701 23697
subst 23692 23693 23687 23698 23702
= 23690 70
refl 23686
law 23705
subst 23704 8202 1 20307 23706
subst 23691 59 23687 23703 23707
mp 23688 23689 23708
* 112 22797
= 23710 1
* 17 9
* 112 844
= 23713 1
+ 68 17
* 112 18
+ 23716 112
= 23717 1
+ 71 17
+ 348 148
+ 23720 112
= 23721 1
+ 70 17
+ 69 23723
+ 148 112
+ 348 23725
= 23726 1196
* 112 6
= 1 23728
mulS 17 1
law 23730
refl 23681
law 23732
subst 23729 23681 23723 23731 23733
refl 23724
law 23735
subst 23727 23723 23681 23734 23736
+ 23720 1
+ 348 1209
= 23738 23739
+ 11901 1
+ 1161 8
= 23741 23742
all 23743
spec 23 69 2652
spec 23744 70 23745
spec 23740 17 23746
subst 23722 23724 23682 23737 23747
= 23717 5479
refl 23715
law 23750
subst 23749 68 71 2652 23751
subst 23718 23719 23682 23748 23752
mulS 17 8
law 23754
subst 23714 23715 23682 23753 23755
= 23710 238
addS 5 1
law 23758
refl 23680
law 23760
subst 23757 22783 9 23759 23761
subst 23711 23712 23682 23756 23762
intro 23763
gen 23764
mp 23685 23709 23765
gen 23766
gen 23767
mp 75 23679 23768
intro 23769
= 23563 21836
imp 65 23771
all 23772
= 23569 48
ind 65
= 13046 1
= 1 11849
spec 49 1 2652
refl 48
law 23779
subst 23777 48 0 23778 23780
subst 23776 0 48 23781 23579
mp 23774 23775 23782
= 1750 1
= 23606 1
+ 64 5
* 6 17
= 1 23787
spec 62 1 2652
spec 61 5 23789
refl 21836
law 23791
subst 23788 21836 23786 23790 23792
= 23606 42
refl 23604
law 23795
subst 23794 59 64 2652 23796
subst 23785 23786 21836 23793 23797
subst 23784 23604 21836 23798 23611
intro 23799
gen 23800
mp 23773 23783 23801
gen 23802
mp 67 23770 23803
intro 23804
* 6 193
+ 23563 193
= 23806 23807
imp 61 23808
all 23809
+ 23569 0
= 21954 23811
ind 61
= 21958 1
+ 13046 0
= 1 23815
add0 23569
law 23817
refl 23811
law 23819
subst 23816 23811 23569 23818 23820
subst 8831 23569 23811 23821 23582
subst 23814 0 23811 23822 21962
mp 23812 23813 23823
* 168 6
= 23825 1
+ 14861 168
= 23827 1
+ 60 6
+ 69 5
+ 23830 168
= 23831 1
+ 60 5
s 23833
+ 23830 17
s 23835
= 23836 1
+ 23604 1
s 23838
+ 23606 5
s 23840
= 23841 1
+ 23604 193
+ 23606 6
= 23844 22785
refl 23843
law 23846
subst 23845 23604 23563 23614 23847
= 1 23844
addS 23604 1
law 23850
subst 23849 23843 23839 23851 23847
subst 23842 23843 23807 23848 23852
= 23836 193
+ 23830 1
+ 1266 5
= 23855 23856
+ 1196 5
= 9099 23858
all 23859
spec 29 59 2652
spec 23860 1 23861
spec 23857 5 23862
refl 23834
law 23864
subst 23854 23833 23838 23863 23865
subst 23837 23839 23807 23853 23866
addS 60 5
law 23868
subst 23832 23834 23807 23867 23869
= 23827 22789
subst 23871 58 60 2652 22080
subst 23828 23829 23807 23870 23872
mulS 6 1
law 23874
subst 23826 22078 23807 23873 23875
intro 23876
gen 23877
mp 23810 23824 23878
gen 23879
mp 63 23805 23880
intro 23881
* 51 193
= 23883 193
imp 56 23884
all 23885
= 8125 0
ind 56
mp 23887 23888 8210
* 51 6
= 23890 1
+ 55 51
+ 717 51
= 23893 1
+ 55 0
s 23895
+ 717 0
s 23897
= 23898 1
s 55
= 718 193
refl 23900
law 23902
subst 23901 55 1 2652 23903
= 23898 193
add0 55
law 23906
refl 23896
law 23908
subst 23905 23895 55 23907 23909
subst 23899 23900 193 23904 23910
addS 55 0
law 23912
subst 23894 23896 193 23911 23913
mulS 51 1
law 23915
subst 23891 23892 193 23914 23916
intro 23917
gen 23918
mp 23886 23889 23919
mp 57 23882 23920
intro 23921
= 17831 1
+ 23569 1
+ 13046 5
= 23925 1
= 23925 13
refl 23924
law 23928
subst 23927 23569 0 23579 23929
subst 23926 2 1 11847 23930
mulS 1 0
law 23932
subst 23923 23924 1 23931 23933
gen 23934
mp 54 23922 23935
intro 23936
* 0 193
= 23938 0
imp 49 23939
all 23940
* 0 0
= 23942 0
ind 49
mul0 0
law 23945
mp 23943 23944 23946
* 0 6
= 23948 1
+ 48 0
+ 11849 0
= 23951 1
add0 48
law 23953
subst 23952 48 0 2652 23954
mulS 0 1
law 23956
subst 23949 23950 0 23955 23957
intro 23958
gen 23959
mp 23941 23947 23960
mp 50 23937 23961
intro 23962
= 113 25
imp 23964 12223
= 128 8
imp 23966 11919
all 23967
spec 40 17 2652
spec 23968 5 23969
spec 23965 1 23970
= 135 1
= 22843 1
spec 14 5 20300
subst 23973 13 8 23974 2652
subst 23972 42 8 23975 22879
mp 36 23971 23976
intro 23977
gen 23978
gen 23979
gen 23980
mp 47 23963 23981
intro 23982
+ 17 193
= 23984 22783
imp 23985 37
imp 38 23986
all 23987
= 11512 8202
imp 23989 104
ind 38
subst 23530 8202 1 20307 2652
subst 1178 11512 1 23992 22802
intro 23993
mp 23990 23991 23994
= 22839 9
inj 25 8
law 23997
+ 112 6
= 23999 1
subst 24000 22783 9 23759 2652
= 1 23999
addS 17 1
law 24003
refl 23984
law 24005
subst 24002 23984 22839 24004 24006
subst 22841 23984 9 24001 24007
mp 23996 23998 24008
mp 36 2652 24009
intro 24010
intro 24011
gen 24012
mp 23988 23995 24013
gen 24014
gen 24015
mp 41 23983 24016
intro 24017
+ 112 18
= 24019 1
+ 5470 5
= 24021 1
+ 5795 1
+ 9901 1
= 24024 18478
spec 5851 17 5852
spec 24025 1 24026
= 24021 13
refl 19
law 24029
subst 24028 18 5795 9928 24030
subst 24022 24023 31 24027 24031
= 1 24021
+ 5470 1
= 24034 18477
spec 18502 5 18503
spec 24035 1 24036
subst 24033 19 20 24037 24030
subst 24020 19 31 24032 24038
gen 24039
gen 24040
gen 24041
mp 35 24018 24042
intro 24043
+ 17 13
+ 135 17
= 1 24046
spec 18502 1 18503
spec 5850 5 24048
refl 26
law 24050
subst 24047 26 24045 24049 24051
= 24019 113
refl 20
law 24054
subst 24053 8 13 5822 24055
subst 24020 24045 26 24052 24056
subst 24022 20 26 24057 24037
gen 24058
gen 24059
gen 24060
mp 30 24044 24061
intro 24062
+ 18 193
+ 17 22783
= 24064 24065
imp 21 24066
all 24067
+ 8 0
+ 5 8202
= 24069 24070
ind 21
+ 18 0
= 24073 1
= 18 25
= 1 11512
refl 8202
law 24077
subst 24076 8202 1 20307 24078
subst 24075 1 8202 24079 8923
add0 8
law 24081
subst 24074 8 24070 24080 24082
mp 24071 24072 24083
+ 5470 6
= 24085 1
s 19
s 24021
= 24088 1
s 20
s 24019
= 24091 1
+ 17 9
+ 112 844
= 24094 113
= 1 22797
subst 24096 22783 9 23759 22813
refl 24093
law 24098
subst 24095 9 22783 24097 24099
= 1 24094
addS 17 8
law 24102
subst 24101 24093 24090 24103 24099
subst 24092 24093 24065 24100 24104
= 24088 193
refl 24087
law 24107
subst 24106 19 20 2652 24108
subst 24089 24090 24065 24105 24109
addS 18 1
law 24111
subst 24086 24087 24065 24110 24112
intro 24113
gen 24114
mp 24068 24084 24115
gen 24116
gen 24117
mp 24 24063 24118
intro 24119
= 22783 20267
imp 14 24121
all 24122
= 8202 2
ind 14
= 1 9254
refl 2
law 24127
subst 24126 2 1 11847 24128
subst 23528 1 2 24129 20307
mp 24124 24125 24130
= 844 1
s 13
= 1 20270
spec 11 1 2652
spec 10 5 24135
subst 24134 20267 24133 24136 20319
= 844 193
refl 9
law 24139
subst 24138 8 13 2652 24140
subst 24132 24133 20267 24137 24141
subst 22798 9 20267 24142 23759
intro 24143
gen 24144
mp 24123 24131 24145
gen 24146
mp 16 24120 24147
intro 24148
+ 6 193
s 22783
= 24150 24151
imp 10 24152
all 24153
+ 193 0
= 24155 20304
ind 10
+ 6 0
= 24158 1
subst 22738 1 8202 24079 22760
add0 193
law 24161
subst 24159 193 20304 24160 24162
mp 24156 24157 24163
+ 168 6
= 24165 1
s 7
s 20273
= 24168 1
s 9
s 844
= 24171 193
refl 24170
law 24173
subst 24172 9 22783 24097 24174
= 24168 193
refl 24167
law 24177
subst 24176 7 9 2652 24178
subst 24169 24170 24151 24175 24179
addS 6 1
law 24181
subst 24166 24167 24151 24180 24182
intro 24183
gen 24184
mp 24154 24164 24185
gen 24186
mp 12 24149 24187
intro 24188
+ 0 193
= 24190 193
imp 3 24191
all 24192
= 8199 0
ind 3
mp 24194 24195 8201
+ 0 6
= 24197 1
s 2
s 9254
= 24200 193
refl 24199
law 24202
subst 24201 2 1 2652 24203
addS 0 1
law 24205
subst 24198 24199 193 24204 24206
intro 24207
gen 24208
mp 24193 24196 24209
mp 4 24189 24210"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n8))) + n4)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n12 = 0) → (n11 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n12) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n12) → False)) → False) → ((((n12 * n11) + n13) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n5 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n7) → False)) → False) → ((((n7 * n5) + n8) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, (((n5 + n7) = (n0 * n1)) → False)) → False) → ((n5 + n6) = (n0 * n1))) → ((((∀ n7 : Nat, ((((n0 * n1) + n7) = n5) → False)) → False) → (n6 = 0)) → False)) → False) → ((∀ n7 : Nat, ((((n2 * n4) + n7) = n6) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = (Nat.succ n2)) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n1)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n11) → False)) → False) → ((((n11 * n10) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n5) + n6) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n1 = (Nat.succ n2)) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n8)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n1)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n11) → False)) → False) → ((((n11 * n10) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n5) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n8))) + n4)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ n3))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n12 = 0) → (n11 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n12)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n12)) ∧ (((n12 * n11) + n13) = n0))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ (((n7 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n7)) ∧ (((n7 * n5) + n8) = n0))))))) → ((((∃ n7 : Nat, ((n5 + n7) = (n0 * n1))) → ((n5 + n6) = (n0 * n1))) ∧ ((∃ n7 : Nat, (((n0 * n1) + n7) = n5)) → (n6 = 0))) → (∃ n7 : Nat, (((n2 * n4) + n7) = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = (Nat.succ n2)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n1)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n1))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n11 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n11)) ∧ (((n11 * n10) + n12) = n0))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n5) + n6) = (n0 * n1)))))) → (∃ n6 : Nat, ((n4 + n6) = n5)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n1 = (Nat.succ n2)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n8))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n1)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n1))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n13))) + n11)))))))) ∧ (((n11 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n11)) ∧ (((n11 * n10) + n12) = n0))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n5) + n6) = n0))))) → (∃ n6 : Nat, ((n4 + n6) = n5))))))))))))))) :=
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
