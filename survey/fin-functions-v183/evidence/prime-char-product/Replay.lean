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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
imp 31 7
* 13 5
v n4
* 34 11
+ 33 35
* 34 3
+ 1 37
= 36 38
imp 39 7
all 40
imp 41 7
imp 42 7
all 43
imp 44 7
imp 45 7
all 46
imp 47 7
imp 32 48
imp 26 49
all 50
all 51
= 12 5
imp 53 7
all 54
imp 55 7
= 11 3
imp 56 57
imp 31 58
all 59
all 60
= 4 11
imp 62 7
all 63
imp 64 7
= 3 11
imp 19 66
imp 56 67
all 68
imp 69 7
imp 65 70
imp 71 7
imp 72 69
all 73
* 13 3
= 75 11
imp 76 7
all 77
imp 78 7
= 37 11
imp 80 7
all 81
imp 82 7
imp 79 31
imp 83 84
all 85
imp 86 7
imp 31 87
imp 88 7
imp 89 7
imp 79 90
imp 91 7
imp 92 79
all 93
all 94
all 95
imp 92 31
all 97
all 98
all 99
= 37 5
imp 101 7
all 102
imp 103 7
= 75 5
imp 105 7
all 106
imp 107 7
v n5
* 109 3
= 110 11
imp 111 7
all 112
imp 113 7
imp 83 79
imp 114 115
all 116
imp 117 7
imp 108 118
imp 119 7
imp 120 7
imp 104 121
imp 122 7
imp 123 85
all 124
all 125
all 126
all 127
* 13 11
+ 5 129
+ 0 75
= 130 131
imp 132 7
all 133
imp 134 7
imp 135 7
all 136
imp 137 7
imp 138 31
imp 31 138
imp 140 7
imp 139 141
imp 142 7
all 143
all 144
imp 145 7
imp 128 146
imp 147 7
imp 148 7
imp 100 149
imp 150 7
imp 151 7
imp 96 152
imp 153 7
imp 154 7
imp 74 155
imp 156 7
imp 157 7
imp 61 158
imp 159 7
imp 160 7
imp 52 161
imp 162 7"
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
imp 231 89
all 232
imp 233 89
imp 234 206
all 235
= 59 17
imp 237 89
all 238
imp 239 89
imp 240 240
imp 102 241
all 242
imp 243 89
imp 92 244
imp 245 89
imp 246 89
imp 102 247
imp 248 89
all 249
+ 51 1
= 251 5
imp 252 89
all 253
imp 254 89
imp 255 212
all 256
= 251 6
imp 258 89
all 259
imp 260 89
all 261
s 127
= 7 263
imp 264 89
all 265
imp 266 89
* 263 1
+ 268 5
= 269 17
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 276 89
all 277
imp 278 89
all 279
all 280
= 7 127
imp 282 89
all 283
imp 284 89
+ 69 1
= 286 127
imp 287 89
imp 285 288
imp 289 89
imp 290 89
all 291
imp 292 89
imp 293 89
all 294
imp 295 89
imp 255 296
all 297
all 298
= 17 0
= 1 127
imp 300 301
= 251 127
imp 303 89
all 304
imp 305 89
* 127 1
+ 307 5
= 308 142
imp 309 89
all 310
imp 311 89
imp 312 89
imp 285 313
imp 314 89
imp 306 315
imp 316 89
imp 302 317
imp 318 89
imp 290 319
all 320
all 321
all 322
all 323
= 5 0
= 1 17
imp 325 326
= 251 17
imp 328 89
all 329
imp 330 89
= 7 17
imp 332 89
all 333
imp 334 89
+ 70 5
= 336 127
imp 337 89
all 338
imp 339 89
imp 340 89
imp 335 341
imp 342 89
imp 331 343
imp 344 89
imp 327 345
imp 346 89
imp 347 89
all 348
imp 349 89
all 350
all 351
imp 188 123
all 353
all 354
= 59 127
imp 356 89
all 357
imp 358 89
= 59 142
imp 360 89
all 361
imp 362 89
imp 359 240
imp 363 364
all 365
imp 366 89
imp 240 367
imp 368 89
imp 369 89
imp 359 370
imp 371 89
imp 363 240
imp 359 373
all 374
imp 375 89
imp 359 376
imp 377 89
imp 378 89
imp 240 379
imp 380 89
imp 372 381
all 382
all 383
all 384
= 307 17
imp 386 89
all 387
imp 388 89
= 307 18
imp 390 89
all 391
imp 392 89
= 307 5
imp 394 89
all 395
imp 396 89
imp 393 397
imp 389 398
all 399
all 400
all 401
imp 393 389
imp 397 403
all 404
all 405
all 406
+ 17 163
+ 0 307
= 408 409
imp 410 89
all 411
imp 412 89
imp 413 89
all 414
imp 415 89
= 70 5
imp 417 89
all 418
imp 419 89
imp 416 420
all 421
all 422
v n5
* 424 5
+ 142 425
* 424 1
+ 127 427
= 426 428
imp 429 89
all 430
imp 431 89
imp 432 89
all 433
imp 434 89
+ 127 425
+ 17 427
= 436 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
= 426 437
imp 445 89
all 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 444 451
imp 435 452
all 453
all 454
all 455
all 456
* 142 5
+ 127 458
* 142 1
+ 17 460
= 459 461
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
+ 17 458
+ 127 460
= 469 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 468 477
all 478
all 479
all 480
= 460 127
imp 482 89
all 483
imp 484 89
imp 468 444
imp 485 486
all 487
all 488
all 489
all 490
imp 420 416
all 492
all 493
= 59 424
imp 495 89
all 496
imp 497 89
imp 498 240
imp 363 499
all 500
imp 501 89
imp 363 502
imp 503 89
imp 504 89
imp 359 505
imp 506 89
imp 359 499
all 508
imp 509 89
imp 363 510
imp 511 89
imp 512 89
imp 240 513
imp 514 89
imp 507 515
imp 435 516
all 517
all 518
all 519
all 520
imp 300 325
= 7 142
imp 523 89
all 524
imp 525 89
* 127 17
+ 527 1
= 528 142
imp 529 89
imp 526 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 306 535
imp 536 89
imp 522 537
imp 538 89
imp 290 539
all 540
all 541
all 542
all 543
imp 325 206
imp 331 293
imp 546 89
imp 545 547
imp 548 89
imp 549 89
all 550
imp 551 89
all 552
all 553
imp 215 335
all 555
all 556
s 142
+ 558 1
s 424
= 559 560
imp 561 89
all 562
imp 563 89
* 558 5
+ 565 127
= 566 424
* 558 1
+ 568 17
= 569 424
imp 570 219
imp 567 571
imp 564 572
all 573
all 574
all 575
all 576
all 577
all 578
+ 263 1
= 580 424
imp 581 89
all 582
imp 583 89
* 142 127
+ 585 17
= 586 424
imp 587 89
imp 584 588
imp 589 89
= 7 424
imp 591 89
all 592
imp 593 89
+ 458 1
= 595 424
imp 596 89
imp 594 597
imp 598 89
= 127 5
= 17 1
imp 601 89
imp 600 602
imp 603 89
imp 599 604
imp 590 605
all 606
all 607
all 608
all 609
all 610
all 611
imp 319 290
imp 539 613
imp 306 614
all 615
all 616
all 617
all 618
imp 319 287
imp 539 620
all 621
all 622
all 623
all 624
+ 142 307
= 408 626
imp 627 89
all 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 347 633
all 634
all 635
all 636
= 127 0
= 5 17
imp 638 639
= 251 142
imp 641 89
all 642
imp 643 89
= 184 142
imp 645 89
all 646
imp 647 89
+ 460 17
= 649 127
imp 650 89
all 651
imp 652 89
imp 653 89
imp 648 654
imp 655 89
imp 644 656
imp 657 89
imp 640 658
imp 659 89
imp 498 373
all 661
imp 662 89
imp 359 663
imp 664 89
imp 665 89
imp 363 666
imp 667 89
imp 515 668
imp 660 669
all 670
all 671
all 672
all 673
= 25 127
imp 675 89
all 676
imp 677 89
imp 372 89
all 679
imp 680 89
imp 678 681
all 682
all 683
all 684
all 681
all 686
= 25 69
imp 688 89
all 689
imp 690 89
imp 255 691
all 692
all 693
imp 207 123
imp 420 695
all 696
all 697
= 48 5
imp 699 89
all 700
imp 701 89
imp 702 206
all 703
imp 240 119
imp 420 705
all 706
all 707
= 70 142
imp 709 89
all 710
imp 711 89
= 70 127
imp 713 89
all 714
imp 715 89
imp 363 359
imp 498 717
all 718
imp 719 89
imp 716 720
imp 721 89
imp 722 89
imp 712 723
imp 724 89
imp 668 119
imp 725 726
all 727
all 728
all 729
all 730
v n8
* 732 424
+ 733 142
v n7
= 734 735
* 732 17
+ 585 737
* 732 1
+ 458 739
v n6
+ 740 741
= 738 742
+ 17 425
* 732 744
* 735 127
+ 745 746
* 424 127
+ 1 748
* 732 749
* 735 5
+ 750 751
+ 752 741
= 747 753
imp 743 754
imp 736 755
all 756
all 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
= 128 142
imp 766 89
all 767
imp 768 89
* 741 127
* 424 17
+ 770 771
* 741 5
+ 773 427
+ 774 142
= 772 775
imp 776 89
all 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 372 788
imp 769 789
all 790
all 791
all 792
all 793
all 789
all 795
all 796
+ 771 458
= 798 470
imp 799 89
all 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 331 808
imp 372 809
all 810
all 811
all 812
= 59 51
imp 814 89
all 815
imp 816 89
= 1 51
imp 817 818
all 819
imp 359 818
imp 363 821
all 822
imp 823 818
imp 818 823
imp 825 89
imp 824 826
imp 827 89
imp 372 828
all 829
all 830
all 831
imp 240 818
imp 359 833
all 834
imp 240 821
all 836
imp 835 837
all 838
all 839
s 51
+ 841 1
= 842 5
imp 843 89
all 844
imp 845 89
imp 818 89
= 1 5
imp 847 848
imp 240 849
all 850
imp 851 89
imp 846 852
imp 853 89
imp 854 255
all 855
= 842 17
imp 857 89
all 858
imp 859 89
imp 847 326
imp 359 861
all 862
imp 863 89
imp 860 864
imp 865 89
imp 420 89
+ 527 458
+ 51 460
= 868 869
imp 870 89
all 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 867 879
imp 866 880
all 881
all 882
imp 854 851
all 884
= 460 5
imp 886 89
all 887
imp 888 89
imp 397 420
imp 889 890
all 891
imp 892 89
imp 420 893
imp 894 89
imp 895 89
imp 397 896
imp 897 89
imp 898 397
all 899
all 900
all 901
imp 898 420
all 903
all 904
all 905
= 460 17
imp 907 89
all 908
imp 909 89
= 427 5
imp 911 89
all 912
imp 913 89
imp 889 397
imp 914 915
all 916
imp 917 89
imp 389 918
imp 919 89
imp 920 89
imp 910 921
imp 922 89
imp 923 891
all 924
all 925
all 926
all 927
imp 492 89
imp 421 929
imp 930 89
all 931
all 932
imp 933 89
imp 928 934
imp 935 89
imp 936 89
imp 906 937
imp 938 89
imp 939 89
imp 902 940
imp 941 89
imp 942 89
imp 885 943
imp 944 89
imp 945 89
imp 708 946
imp 947 89
hyp
mp 883 949 949
mp 708 949 949
mp 885 949 949
mp 902 949 949
mp 906 949 949
mp 928 949 949
mp 933 955 949
intro 956
mp 936 954 957
intro 958
mp 939 953 959
intro 960
mp 942 952 961
intro 962
mp 945 951 963
intro 964
mp 948 950 965
intro 966
intro 967
+ 0 460
= 469 969
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 397
spec 422 5 949
spec 977 1 978
mp 421 949 979
imp 397 976
spec 493 5 949
spec 981 1 982
mp 492 980 983
intro 984
gen 985
gen 986
mp 933 968 987
intro 988
mp 920 949 949
intro 990
intro 991
mp 922 949 992
intro 993
dne 994
mp 917 949 949
intro 996
intro 997
mp 919 995 998
intro 999
dne 1000
spec 916 1 1001
mp 889 1002 949
mp 397 1003 949
intro 1004
intro 1005
intro 1006
gen 1007
gen 1008
gen 1009
gen 1010
mp 928 989 1011
intro 1012
mp 895 949 949
intro 1014
intro 1015
mp 897 949 1016
intro 1017
dne 1018
mp 420 949 949
intro 1020
intro 1021
mp 894 1019 1022
intro 1023
dne 1024
intro 1025
gen 1026
gen 1027
gen 1028
mp 906 1013 1029
intro 1030
mp 397 949 949
intro 1032
intro 1033
mp 897 949 1034
intro 1035
dne 1036
intro 1037
gen 1038
gen 1039
gen 1040
mp 902 1031 1041
intro 1042
mp 851 949 949
intro 1044
intro 1045
mp 853 949 1046
intro 1047
dne 1048
intro 1049
gen 1050
mp 885 1043 1051
intro 1052
imp 381 89
all 1054
spec 686 1 949
spec 681 5 1056
+ 161 425
+ 51 427
= 1058 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
= 55 17
imp 1070 89
all 1071
imp 1072 89
= 55 127
imp 1074 89
all 1075
imp 1076 89
imp 363 817
imp 359 1078
all 1079
imp 1080 89
imp 1077 1081
imp 1082 89
imp 1083 89
imp 1073 1084
imp 1085 89
+ 771 773
* 741 1
+ 127 1088
= 1087 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 644 1099
imp 507 1100
imp 498 364
all 1102
imp 1103 89
imp 240 1104
imp 1105 89
imp 1106 89
imp 363 1107
imp 1108 89
* 741 17
+ 1110 458
= 1111 470
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 331 1121
imp 1109 1122
all 1123
spec 812 5 949
spec 1124 17 1125
spec 1101 51 1126
imp 363 818
imp 359 1128
all 1129
imp 1130 818
imp 818 1130
imp 1132 89
imp 1131 1133
imp 498 818
imp 363 1135
all 1136
imp 1137 818
imp 818 1137
imp 1139 89
imp 1138 1140
imp 1141 89
imp 507 1142
imp 498 821
all 1144
imp 1145 818
imp 818 1145
imp 1147 89
imp 1146 1148
imp 1149 89
imp 1109 1150
all 1151
spec 831 5 949
spec 1152 17 1153
spec 1143 1 1154
mp 381 1155 949
mp 1131 949 949
intro 1157
intro 1158
mp 1134 1156 1159
intro 1160
dne 1161
imp 498 833
all 1163
imp 240 1135
all 1165
imp 1164 1166
spec 839 17 949
spec 1167 5 1168
= 1 142
imp 847 1170
imp 498 1171
= 842 142
imp 1173 89
all 1174
imp 1175 89
all 1172
imp 1177 89
imp 1176 1178
mp 1177 949 949
intro 1180
intro 1181
mp 1179 949 1182
intro 1183
dne 1184
spec 1172 1 1185
mp 363 1186 949
mp 847 1187 949
subst 363 1 127 1188 949
mp 485 949 1189
intro 1190
dne 1191
intro 1192
intro 1193
gen 1194
mp 823 1169 1195
mp 1130 1162 1196
subst 507 1 51 1197 949
mp 1086 1127 1198
= 842 127
imp 1200 89
all 1201
imp 1202 89
imp 847 301
imp 363 1204
all 1205
imp 1206 89
imp 1203 1207
imp 1208 89
spec 855 17 949
mp 1209 1210 949
mp 306 1199 1211
mp 1069 949 1212
intro 1213
gen 1214
mp 1055 1057 1215
intro 1216
dne 1217
intro 1218
intro 1219
gen 1220
gen 1221
mp 883 1053 1222
intro 1223
= 251 841
imp 1225 89
all 1226
imp 1227 89
imp 846 255
imp 1228 1229
imp 123 255
imp 331 1231
all 1232
spec 140 51 949
spec 1233 841 1234
spec 1230 1 1235
spec 117 51 949
mp 1228 1236 1237
mp 846 949 949
intro 1239
intro 1240
mp 853 949 1241
intro 1242
dne 1243
mp 846 1238 1244
intro 1245
gen 1246
mp 856 1224 1247
intro 1248
spec 822 1 949
mp 359 1250 949
mp 240 1251 949
intro 1252
intro 1253
gen 1254
intro 1255
gen 1256
gen 1257
mp 840 1249 1258
intro 1259
mp 359 949 949
intro 1261
intro 1262
mp 371 949 1263
intro 1264
dne 1265
mp 359 1250 1266
mp 369 949 949
intro 1268
intro 1269
mp 371 949 1270
intro 1271
dne 1272
mp 240 949 949
intro 1274
intro 1275
mp 368 1273 1276
intro 1277
dne 1278
mp 240 1267 1279
intro 1280
mp 824 949 1281
spec 819 1 949
mp 722 949 949
intro 1284
intro 1285
mp 724 949 1286
intro 1287
dne 1288
mp 719 949 949
intro 1290
intro 1291
mp 721 1289 1292
intro 1293
dne 1294
spec 718 1 1295
mp 363 1296 949
mp 359 1297 949
subst 420 5 51 949 1298
mp 817 1283 1299
intro 1300
intro 1301
gen 1302
intro 1303
mp 825 1282 1304
intro 1305
intro 1306
gen 1307
gen 1308
gen 1309
mp 832 1260 1310
intro 1311
spec 707 1 949
spec 706 51 1313
mp 817 1314 949
spec 97 1 949
mp 97 1315 1316
intro 1317
gen 1318
mp 820 1312 1319
intro 1320
+ 746 1110
+ 751 1088
+ 1323 142
= 1322 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 668 1337
= 59 741
imp 1339 89
all 1340
imp 1341 89
imp 1342 364
all 1343
imp 1344 89
imp 240 1345
imp 1346 89
imp 1347 89
imp 498 1348
imp 1349 89
* 732 127
+ 1351 771
* 732 5
+ 1353 427
+ 1354 142
= 1352 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1350 1368
all 1369
spec 796 17 949
spec 1370 5 1371
spec 1338 1 1372
mp 372 1373 949
+ 1110 425
+ 142 427
= 1375 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
* 735 17
+ 1387 773
+ 424 1088
= 1388 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
+ 737 751
* 735 1
+ 741 1401
= 1400 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
v n9
* 1413 17
+ 1414 1353
+ 735 739
= 1415 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
= 741 208
imp 1427 89
all 1428
= 251 741
imp 1430 89
all 1431
imp 1432 89
spec 256 424 949
mp 1433 1434 949
v n10
* 1436 17
* 1413 5
+ 1437 1438
* 1413 1
+ 732 1440
= 1439 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
* 17 142
+ 741 1452
* 1413 1453
+ 1454 1353
= 1455 1416
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
* 1 17
+ 142 1463
spec 1449 1464 949
* 5 127
+ 424 1466
* 732 1467
* 735 142
+ 1468 1469
= 1470 1402
imp 1471 89
all 1472
imp 1473 89
spec 1460 127 949
* 735 1464
+ 1476 770
+ 1387 5
* 741 1478
+ 424 1479
= 1477 1480
spec 1472 1478 949
= 1470 1
+ 1469 770
* 1401 17
+ 1484 1485
+ 733 1469
* 1353 127
+ 1487 1488
= 1489 1
+ 1388 424
+ 1491 1485
+ 1351 1463
+ 1493 741
+ 1494 1488
+ 1351 17
* 1 1496
+ 741 1497
= 1495 1498
= 1 735
refl 741
law 1501
subst 1500 741 208 949 1502
* 6 17
+ 1351 1504
+ 1505 741
+ 1506 1488
= 1507 1
* 17 735
* 1 1509
+ 1509 424
+ 5 1511
+ 1510 1512
+ 64 1513
* 208 1478
+ 424 1515
* 6 1496
+ 741 1517
= 1 1518
= 1518 1
+ 5 1509
+ 1510 1521
+ 64 1522
+ 424 1523
* 5 17
* 127 732
* 5 1526
+ 17 1526
+ 1527 1528
+ 1525 1529
+ 741 1530
= 1531 1
+ 424 1522
+ 64 1533
+ 741 1529
+ 1525 1535
+ 1525 1
= 1536 1537
= 1535 1
+ 424 1521
+ 1510 1540
+ 741 1528
+ 1527 1542
+ 1527 1
= 1543 1544
= 1542 1
+ 424 1509
+ 5 1547
+ 741 1526
+ 17 1549
= 1550 25
+ 741 1
+ 1 741
= 1552 1553
spec 15 424 949
spec 1554 1509 1555
refl 1548
law 1557
subst 1551 1547 1511 1556 1558
+ 741 25
+ 17 1552
= 1560 1561
+ 735 8
+ 735 1
+ 5 1564
= 1563 1565
all 1566
spec 34 424 949
spec 1567 5 1568
spec 1562 1509 1569
subst 1546 1548 1512 1559 1570
refl 1541
law 1572
subst 1545 1540 1512 1571 1573
+ 741 1544
+ 1527 1552
= 1575 1576
spec 1567 1510 1568
spec 1577 1521 1578
subst 1539 1541 1513 1574 1579
refl 1534
law 1581
subst 1538 1533 1513 1580 1582
+ 741 1537
+ 1525 1552
= 1584 1585
spec 1567 64 1568
spec 1586 1522 1587
subst 1532 1534 1514 1583 1588
= 1518 1552
= 1517 1
* 251 1521
+ 51 5
* 1593 1528
= 1594 1
+ 64 1510
+ 1521 1596
+ 1525 1527
+ 1528 1598
= 1599 1
+ 1510 1509
+ 64 1601
+ 5 1602
+ 1527 1526
+ 1525 1604
+ 17 1605
= 1606 1
+ 5 1601
+ 64 1608
+ 17 1604
+ 1525 1610
= 1611 1537
+ 17 1544
+ 1527 25
= 1613 1614
+ 127 8
+ 5 128
= 1616 1617
all 1618
spec 34 5 949
spec 1619 1510 1620
spec 1615 1509 1621
refl 1609
law 1623
subst 1612 1608 1522 1622 1624
+ 17 1537
+ 1525 25
= 1626 1627
spec 1619 64 1620
spec 1628 1601 1629
subst 1607 1609 1523 1625 1630
+ 1509 1596
+ 5 1632
+ 1526 1598
+ 17 1634
= 1635 25
= 1634 1
+ 1509 1510
+ 64 1638
+ 1526 1527
+ 1525 1640
= 1641 1537
+ 1526 1
+ 1 1526
= 1643 1644
spec 15 1509 949
spec 1645 1510 1646
refl 1639
law 1648
subst 1642 1638 1601 1647 1649
+ 1526 1537
+ 1525 1643
= 1651 1652
* 142 1413
+ 1654 8
+ 1654 1
+ 5 1656
= 1655 1657
all 1658
spec 34 1509 949
spec 1659 64 1660
spec 1653 1510 1661
subst 1637 1639 1602 1650 1662
refl 1633
law 1664
subst 1636 1632 1602 1663 1665
+ 1528 1
+ 17 1643
= 1667 1668
= 174 1616
all 1670
spec 23 5 949
spec 1671 1509 1672
spec 1669 1596 1673
subst 1600 1633 1603 1666 1674
subst 1600 1603 1523 1631 1675
* 51 1521
* 1 1521
+ 1677 1678
* 51 1528
* 5 1528
+ 1680 1681
= 1682 1
+ 1521 1678
+ 1528 1681
= 1685 1667
* 5 25
+ 1525 59
= 1687 1688
spec 74 1 949
spec 73 5 1690
spec 1689 1509 1691
refl 1684
law 1693
subst 1686 1678 1596 1692 1694
+ 1 1681
= 1682 1696
= 1680 1
* 51 5
* 51 1509
+ 1699 1700
* 51 17
* 51 1526
+ 1702 1703
= 1704 1
+ 5 1700
+ 17 1703
= 1707 25
spec 56 1509 949
refl 1706
law 1710
subst 1708 1700 1509 1709 1711
+ 1 1703
= 1704 1713
spec 56 5 949
refl 1701
law 1716
subst 1714 1699 5 1715 1717
subst 1705 1706 1521 1712 1718
* 51 25
+ 1702 55
= 1720 1721
* 51 8
+ 1699 55
= 1723 1724
all 1725
spec 74 51 949
spec 1726 5 1727
spec 1722 1509 1728
subst 1698 1701 1521 1719 1729
refl 1679
law 1731
subst 1697 1677 1521 1730 1732
subst 1683 1684 1597 1695 1733
* 1593 1
+ 55 59
= 1735 1736
all 1737
spec 80 51 949
spec 1738 1 1739
spec 1737 1521 1740
subst 1595 1679 1597 1734 1741
subst 1595 1597 1523 1676 1742
* 251 1478
* 1593 1496
= 1745 1735
= 1496 1
+ 1509 5
spec 1645 5 1646
= 1496 42
* 1 732
= 739 1751
spec 66 735 949
spec 1752 17 1753
refl 1478
law 1755
subst 1750 1387 1509 1754 1756
subst 1747 1748 1521 1749 1757
refl 1744
law 1759
subst 1746 1478 1521 1758 1760
= 1517 1497
= 6 1
+ 1 51
spec 15 1 949
spec 14 51 1765
+ 5 51
= 1 1767
= 1767 1
+ 1 0
s 1770
+ 5 0
s 1772
= 1773 208
add0 1
law 1775
refl 1771
law 1777
subst 1774 1770 1 1776 1778
addS 1 0
law 1780
subst 1769 1771 208 1779 1781
refl 1764
law 1783
subst 1768 1764 208 1782 1784
subst 1763 1764 251 1766 1785
refl 1515
law 1787
subst 1762 208 251 1786 1788
subst 1591 1744 1592 1761 1789
subst 1591 1592 1523 1743 1790
refl 1516
law 1792
subst 1590 1515 1523 1791 1793
subst 1520 1524 1514 1589 1794
subst 1519 1516 1514 1795 1793
+ 64 1512
+ 1797 1510
+ 1526 741
+ 17 1799
+ 1525 1800
+ 1801 1527
= 1802 1
+ 1512 1510
+ 64 1804
+ 1800 1527
+ 1525 1806
= 1807 1537
= 1806 1
+ 1510 1511
+ 5 1810
spec 1615 1511 1621
+ 1511 1510
+ 5 1813
+ 1799 1527
+ 17 1815
= 1816 25
= 1815 1
+ 1510 424
+ 1509 1819
+ 1526 1544
+ 1527 1643
= 1821 1822
spec 1659 1510 1660
spec 1823 424 1824
+ 424 1510
+ 1509 1826
+ 741 1527
+ 1526 1828
= 1829 1643
spec 1554 1510 1555
refl 1827
law 1832
subst 1830 1826 1819 1831 1833
+ 1799 1
+ 1526 1552
= 1835 1836
+ 1654 5
+ 1838 1
= 1839 1655
all 1840
spec 23 1509 949
spec 1841 424 1842
spec 1837 1510 1843
subst 1818 1827 1820 1834 1844
subst 1818 1820 1810 1825 1845
refl 1814
law 1847
subst 1817 1813 1810 1846 1848
+ 1800 1
+ 17 1835
= 1850 1851
spec 1671 1511 1672
spec 1852 1510 1853
subst 1809 1814 1811 1849 1854
subst 1809 1811 1513 1812 1855
refl 1805
law 1857
subst 1808 1804 1513 1856 1858
+ 1801 1
+ 1525 1850
= 1860 1861
* 17 127
+ 1863 5
+ 1864 1
+ 1863 8
= 1865 1866
all 1867
spec 23 64 949
spec 1868 1512 1869
spec 1862 1510 1870
subst 1803 1805 1514 1859 1871
+ 1797 1485
+ 1801 1488
= 1874 1860
= 1488 1
* 1 735
* 1877 17
* 5 732
* 1879 127
= 1880 1
* 1 1387
* 5 1351
= 1883 59
refl 1882
law 1885
subst 1884 1387 1509 1754 1886
* 1879 1
* 5 739
= 1888 1889
spec 86 1 949
spec 85 735 1891
spec 1890 17 1892
subst 1881 1882 1510 1887 1893
* 1 127
= 1488 1895
spec 1752 1 1753
refl 1485
law 1898
subst 1896 1401 1877 1897 1899
subst 1876 1878 1510 1894 1900
refl 1873
law 1902
subst 1875 1485 1510 1901 1903
+ 1 1488
= 1507 1905
* 208 5
+ 1387 1907
+ 1908 424
= 1506 1
+ 64 1521
+ 1911 424
+ 1525 1528
+ 1913 741
= 1914 1
+ 1521 424
+ 64 1916
+ 1528 741
+ 1525 1918
= 1919 1537
spec 1669 424 1673
refl 1917
law 1922
subst 1920 1916 1512 1921 1923
+ 1913 1
+ 1525 1667
= 1925 1926
spec 1868 1521 1869
spec 1927 424 1928
subst 1915 1917 1797 1924 1929
= 1506 1553
= 1505 1
+ 64 5
+ 1509 1933
+ 1525 17
+ 1526 1935
= 1936 1
+ 64 1748
+ 1526 17
+ 1525 1939
= 1940 1537
refl 1938
law 1942
subst 1941 1748 1521 1749 1943
spec 1653 5 1661
subst 1937 1938 1911 1944 1945
+ 1509 1907
+ 1526 1504
= 1948 1643
= 1504 1
* 251 5
* 1593 17
= 1952 1
+ 5 64
= 25 42
spec 15 5 949
spec 1955 64 1956
+ 1699 64
+ 1702 1525
+ 1 1525
= 1959 1960
refl 1958
law 1962
subst 1961 1699 5 1715 1963
spec 1737 5 1740
subst 1953 1958 1954 1964 1965
subst 1953 1954 1933 1957 1966
= 1504 1463
refl 1907
law 1969
subst 1968 208 251 1786 1970
subst 1950 1951 1933 1967 1971
refl 1947
law 1973
subst 1949 1907 1933 1972 1974
+ 1 1504
= 1505 1976
refl 1908
law 1978
subst 1977 1387 1509 1754 1979
subst 1932 1947 1934 1975 1980
subst 1932 1934 1911 1946 1981
refl 1909
law 1983
subst 1931 1908 1911 1982 1984
subst 1910 1912 1797 1930 1985
+ 1909 1485
refl 1987
law 1988
subst 1906 1909 1797 1986 1989
subst 1508 1873 1798 1904 1990
subst 1508 1798 1514 1872 1991
subst 1508 1514 1516 1796 1992
subst 1499 208 741 1503 1993
= 1489 1905
refl 1486
law 1996
subst 1995 1484 1491 949 1997
subst 1490 1492 1480 1994 1998
* 127 741
* 142 735
+ 2000 2001
+ 1510 2002
= 1 1489
+ 2002 1510
* 424 732
+ 2001 2006
+ 2007 1527
= 2008 1
+ 1510 2001
+ 2000 2010
+ 2001 1544
+ 2001 1
+ 1527 2013
= 2012 2014
+ 2006 8
+ 2006 1
+ 5 2017
= 2016 2018
all 2019
spec 34 2000 949
spec 2020 1510 2021
spec 2015 2001 2022
+ 2001 1510
+ 2000 2024
+ 2006 1527
+ 2001 2026
= 2027 2013
+ 1 2006
= 2017 2029
spec 15 2001 949
spec 2030 1510 2031
refl 2025
law 2033
subst 2028 2024 2010 2032 2034
+ 2007 1
+ 2001 2017
= 2036 2037
+ 2006 5
+ 2039 1
= 2040 2016
all 2041
spec 23 2000 949
spec 2042 2001 2043
spec 2038 1510 2044
subst 2009 2025 2011 2035 2045
subst 2009 2011 2003 2023 2046
+ 2002 1485
+ 2007 1488
= 2049 2036
refl 2048
law 2051
subst 2050 1485 1510 1901 2052
= 1487 1
+ 2001 2000
spec 2030 2000 2031
+ 2001 770
+ 2006 1469
= 2058 2017
= 1401 1877
spec 66 741 949
spec 2060 127 2061
refl 2057
law 2063
subst 2059 770 2000 2062 2064
+ 1 1469
= 1487 2066
spec 1752 142 1753
refl 1484
law 2069
subst 2067 1469 2001 2068 2070
subst 2054 2057 2055 2065 2071
subst 2054 2055 2002 2056 2072
subst 1995 1484 2002 2073 1997
subst 1490 2048 2005 2053 2074
subst 1490 2005 2003 2047 2075
subst 2004 1486 2003 2076 1997
+ 2010 2000
+ 1527 2006
+ 2079 2001
= 2080 1
+ 1510 2055
+ 2006 2001
+ 1527 2083
= 2084 1544
refl 2082
law 2086
subst 2085 2055 2002 2056 2087
+ 2079 1
+ 1527 2017
= 2089 2090
* 17 1654
+ 2092 5
+ 2093 1
+ 2092 8
= 2094 2095
all 2096
spec 23 1510 949
spec 2097 2001 2098
spec 2091 2000 2099
subst 2081 2082 2003 2088 2100
+ 2010 770
+ 2079 1469
= 2103 2089
refl 2102
law 2105
subst 2104 770 2000 2062 2106
= 1470 2066
= 1468 1
+ 1463 142
* 735 2110
+ 1466 424
* 732 2112
= 2113 1
* 735 1463
+ 2115 1469
* 732 1466
+ 2117 733
= 2118 1
+ 1510 1469
+ 1527 733
= 2121 1544
refl 2120
law 2123
subst 2122 1469 2001 2068 2124
+ 1 733
= 2118 2126
= 2117 1
= 1 1488
* 1353 1
* 732 59
= 2130 2131
* 1438 1
* 1413 59
= 2133 2134
all 2135
spec 86 735 949
spec 2136 1 2137
spec 2132 17 2138
subst 2129 1485 2115 2139 1899
subst 2128 1485 1878 1900 2140
subst 2128 1878 1882 1893 2141
subst 2128 1882 1510 1887 2142
refl 2116
law 2144
subst 2127 2115 1510 2143 2145
subst 2119 2120 2010 2125 2146
+ 1466 1
* 732 2148
+ 2117 739
= 2149 2150
* 1413 8
+ 1438 1440
= 2152 2153
all 2154
spec 74 735 949
spec 2155 1463 2156
spec 2151 142 2157
subst 2114 2116 2010 2147 2158
= 1468 739
+ 424 1
+ 1 424
= 2161 2162
spec 15 142 949
spec 2163 1463 2164
refl 1476
law 2166
subst 2160 1464 2110 2165 2167
subst 2109 2111 2010 2159 2168
refl 1477
law 2170
subst 2108 1476 2010 2169 2171
subst 1483 2102 2078 2107 2172
subst 1483 2078 2003 2101 2173
subst 1483 2003 1486 2077 2174
subst 1483 1486 1480 1999 2175
mp 1481 1482 2176
intro 2177
mp 1474 1475 2178
intro 2179
mp 1462 1465 2180
intro 2181
mp 1451 949 2182
intro 2183
gen 2184
mp 1429 1435 2185
intro 2186
dne 2187
mp 1426 949 2188
intro 2189
gen 2190
mp 778 949 2191
intro 2192
dne 2193
mp 1412 949 2194
intro 2195
gen 2196
mp 781 949 2197
intro 2198
dne 2199
mp 1399 949 2200
intro 2201
gen 2202
mp 784 949 2203
intro 2204
dne 2205
mp 1386 949 2206
intro 2207
gen 2208
mp 787 1374 2209
intro 2210
dne 2211
intro 2212
intro 2213
gen 2214
gen 2215
gen 2216
mp 813 1321 2217
intro 2218
= 128 127
imp 2220 89
all 2221
imp 2222 89
= 143 142
imp 2224 89
all 2225
imp 2226 89
imp 2227 1338
= 2161 424
imp 2229 89
all 2230
imp 2231 89
imp 2232 1369
all 2233
= 128 741
imp 2235 89
all 2236
imp 2237 89
imp 2238 789
all 2239
all 2240
spec 793 17 949
spec 2241 17 2242
spec 2234 5 2243
spec 2228 1 2244
spec 107 17 949
mp 2223 2245 2246
mp 372 2247 949
intro 2248
gen 2249
gen 2250
gen 2251
mp 797 2219 2252
intro 2253
= 128 558
imp 2255 89
all 2256
imp 2257 89
imp 2258 789
all 2259
all 2260
all 2261
imp 793 2262
all 2263
= 128 0
imp 2265 89
all 2266
imp 2267 89
imp 2268 789
all 2269
all 2270
all 2271
ind 793
* 424 0
+ 2274 161
+ 425 460
+ 2276 127
= 2275 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
spec 786 0 949
* 142 0
* 127 51
+ 2289 2290
+ 458 307
+ 2292 17
= 2291 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
spec 2285 51 949
* 127 0
* 17 51
+ 2302 2303
+ 2302 70
+ 2305 5
= 2304 2306
imp 2307 89
all 2308
imp 2309 89
spec 2298 0 949
* 17 0
* 5 51
+ 2312 2313
* 5 0
+ 2312 2315
+ 2316 1
= 2314 2317
spec 2308 0 949
+ 2302 2312
+ 2320 1
= 2304 2321
= 70 17
imp 2323 89
all 2324
imp 2325 89
imp 359 359
imp 363 2327
all 2328
imp 2329 89
imp 2326 2330
imp 2331 89
imp 2332 89
imp 716 2333
imp 2334 89
= 70 424
imp 2336 89
all 2337
imp 2338 89
imp 498 359
imp 1342 2340
all 2341
imp 2342 89
imp 712 2343
imp 2344 89
imp 2345 89
imp 2339 2346
imp 2347 89
imp 1342 499
all 2349
imp 2350 89
imp 363 2351
imp 2352 89
imp 2353 89
imp 498 2354
imp 2355 89
imp 2356 119
imp 2348 2357
all 2358
= 70 741
imp 2360 89
all 2361
imp 2362 89
= 59 735
imp 2364 89
all 2365
imp 2366 89
imp 2367 717
all 2368
imp 2369 89
imp 716 2370
imp 2371 89
imp 2372 89
imp 2363 2373
imp 2374 89
imp 2367 373
all 2376
imp 2377 89
imp 359 2378
imp 2379 89
imp 2380 89
imp 1342 2381
imp 2382 89
imp 2383 119
imp 2375 2384
all 2385
all 2386
spec 730 17 949
spec 2387 5 2388
spec 2359 1 2389
spec 727 5 2390
mp 372 2391 949
= 307 127
imp 2393 89
all 2394
imp 2395 89
imp 363 363
imp 240 2397
all 2398
imp 2399 89
imp 2396 2400
imp 2401 89
imp 2402 89
imp 397 2403
imp 2404 89
spec 235 17 949
mp 2268 2406 949
refl 17
law 2408
subst 301 17 0 2407 2409
spec 249 5 949
subst 2405 0 17 2410 2411
mp 2335 2392 2412
refl 1
law 2414
subst 848 1 5 2413 2415
= 2304 1
+ 2316 5
+ 2320 17
= 1 2419
= 2419 1
+ 0 5
spec 3 5 949
= 2419 42
= 2320 1
+ 0 0
add0 0
law 2427
+ 0 2315
+ 0 2312
= 2430 2
mul0 5
law 2432
refl 2429
law 2434
subst 2431 2315 0 2433 2435
+ 1 2312
= 2320 2437
mul0 17
law 2439
refl 2316
law 2441
subst 2438 2312 0 2440 2442
subst 2425 2429 2426 2436 2443
subst 2425 2426 0 2428 2444
refl 2418
law 2446
subst 2424 2316 0 2445 2447
subst 2421 2422 5 2423 2448
subst 2420 2418 5 2449 2447
+ 0 2313
+ 0 2303
= 2452 2
spec 53 5 949
refl 2451
law 2455
subst 2453 2313 5 2454 2456
+ 1 2303
= 2304 2458
refl 2314
law 2460
subst 2459 2312 0 2440 2461
subst 2417 2451 2422 2457 2462
subst 2417 2422 5 2423 2463
subst 2417 5 2418 2450 2464
subst 2322 5 1 2416 2465
mp 2318 2319 2466
intro 2467
mp 2310 2311 2468
intro 2469
mp 2300 2301 2470
intro 2471
mp 2287 2288 2472
intro 2473
intro 2474
intro 2475
gen 2476
gen 2477
gen 2478
mp 2272 2273 2479
imp 300 89
imp 638 326
+ 460 5
= 2483 127
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 526 2488
imp 2489 89
imp 644 2490
imp 2491 89
imp 2482 2492
imp 2493 89
imp 2494 89
all 2495
imp 325 301
= 336 142
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 335 2502
imp 2503 89
imp 331 2504
imp 2505 89
imp 2497 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
spec 351 5 949
spec 2511 17 2512
+ 1323 424
= 1322 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
+ 1351 1387
+ 1353 1401
+ 2529 741
= 2528 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
= 184 424
imp 2544 89
all 2545
imp 2546 89
imp 2547 2485
imp 2548 89
+ 748 737
+ 425 739
+ 2551 741
= 2550 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
= 307 424
imp 2565 89
all 2566
imp 2567 89
imp 1342 363
imp 359 2569
all 2570
imp 2571 89
imp 2568 2572
imp 2573 89
imp 2574 89
imp 389 2575
imp 2576 89
= 25 741
imp 2578 89
all 2579
imp 2580 89
= 128 735
imp 2582 89
all 2583
imp 2584 89
imp 2367 240
imp 363 2586
all 2587
imp 2588 89
imp 1342 2589
imp 2590 89
imp 2591 89
imp 359 2592
imp 2593 89
+ 770 1414
+ 773 1440
+ 2596 142
= 2595 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2594 2610
imp 2585 2611
= 143 732
imp 2613 89
all 2614
imp 2615 89
+ 746 771
+ 751 427
+ 2618 142
= 2617 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 1109 2632
imp 2616 2633
all 2634
= 128 1413
imp 2636 89
all 2637
imp 2638 89
imp 2639 789
all 2640
all 2641
spec 2642 5 949
spec 2635 142 2643
spec 2612 17 2644
s 741
= 184 2646
imp 2647 89
all 2648
imp 2649 89
= 580 6
imp 2651 89
all 2652
imp 2653 89
imp 2654 136
spec 354 5 949
spec 2655 424 2656
= 2161 2646
imp 2658 89
all 2659
imp 2660 89
= 580 741
imp 2662 89
all 2663
imp 2664 89
= 1552 5
imp 2666 89
all 2667
imp 2668 89
= 580 5
imp 2670 89
all 2671
imp 2672 89
imp 2669 2673
imp 2665 2674
= 559 17
imp 2676 89
all 2677
imp 2678 89
= 559 5
imp 2680 89
all 2681
imp 2682 89
imp 123 2683
imp 2679 2684
all 2685
spec 140 6 949
spec 2686 142 2687
spec 2675 560 2688
mp 2547 2689 949
mp 2661 2690 949
mp 2650 2657 2691
mp 2581 2645 2692
= 307 142
imp 2694 89
all 2695
imp 2696 89
imp 498 2569
all 2698
imp 2699 89
imp 2568 2700
imp 2701 89
imp 2702 89
imp 2697 2703
imp 2704 89
+ 424 773
= 2706 1089
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
+ 741 751
+ 142 1401
= 2714 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 1342 2586
all 2723
imp 2724 89
imp 1342 2725
imp 2726 89
imp 2727 89
imp 498 2728
imp 2729 89
imp 2730 2594
imp 2722 2731
+ 735 1353
+ 127 739
= 2733 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
= 59 732
imp 2742 89
all 2743
imp 2744 89
imp 2745 240
imp 2367 2746
all 2747
imp 2748 89
imp 2367 2749
imp 2750 89
imp 2751 89
imp 1342 2752
imp 2753 89
imp 359 2746
all 2755
imp 2756 89
imp 2367 2757
imp 2758 89
imp 2759 89
imp 240 2760
imp 2761 89
imp 2754 2762
imp 2741 2763
all 2764
+ 142 1438
+ 127 1440
= 2766 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 59 1413
imp 2775 89
all 2776
imp 2777 89
imp 2778 240
imp 363 2779
all 2780
imp 2781 89
imp 2745 2782
imp 2783 89
imp 2784 89
imp 359 2785
imp 2786 89
imp 359 2779
all 2788
imp 2789 89
imp 2745 2790
imp 2791 89
imp 2792 89
imp 240 2793
imp 2794 89
imp 2787 2795
imp 2774 2796
all 2797
all 2798
spec 520 142 949
spec 2799 127 2800
spec 2765 5 2801
spec 2732 17 2802
+ 127 773
= 2804 1389
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
+ 142 751
+ 17 1401
= 2812 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
+ 17 751
= 2821 2715
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2820 2828
+ 127 1353
+ 17 739
= 2830 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
+ 17 1353
= 2839 2734
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2838 2846
all 2847
spec 480 142 949
spec 2848 5 2849
spec 2829 127 2850
= 142 0
= 5 127
imp 2852 2853
= 251 424
imp 2855 89
all 2856
imp 2857 89
+ 427 17
= 2859 142
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2547 2864
imp 2865 89
imp 2858 2866
imp 2867 89
imp 2854 2868
imp 2869 89
= 424 0
imp 2871 1170
= 7 741
imp 2873 89
all 2874
imp 2875 89
+ 1088 5
= 2877 424
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 1433 2884
imp 2885 89
imp 2872 2886
imp 2887 89
= 2821 1402
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2888 2895
= 1 424
imp 325 2897
= 336 741
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 335 2903
imp 2904 89
imp 331 2905
imp 2906 89
imp 2898 2907
imp 2908 89
+ 735 307
= 408 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2909 2917
all 2918
spec 636 127 949
spec 2919 142 2920
spec 2896 5 2921
mp 2870 2922 949
mp 2811 2851 2923
mp 2713 2803 2924
imp 498 363
imp 1342 2926
all 2927
imp 2928 89
imp 2697 2929
imp 2930 89
imp 2931 89
imp 2568 2932
imp 2933 89
imp 1342 240
imp 2367 2935
all 2936
imp 2937 89
imp 498 2938
imp 2939 89
imp 2940 89
imp 1342 2941
imp 2942 89
imp 2943 2730
imp 2745 364
all 2945
imp 2946 89
imp 240 2947
imp 2948 89
imp 2949 89
imp 2367 2950
imp 2951 89
imp 2952 2762
all 2953
spec 384 142 949
spec 2954 127 2955
spec 2944 17 2956
mp 2934 2957 949
mp 2705 2925 2958
mp 2577 2693 2959
* 1413 127
+ 2961 737
+ 1438 739
+ 2963 735
= 2962 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
* 1436 127
+ 2978 1414
* 1436 5
+ 2980 1440
+ 2981 732
= 2979 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
v n11
* 2996 127
+ 2997 1437
* 2996 5
* 1436 1
+ 2999 3000
+ 3001 1413
= 2998 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
v n12
* 3016 127
* 2996 17
+ 3017 3018
* 3016 5
* 2996 1
+ 3020 3021
+ 3022 1436
= 3019 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
+ 424 1469
* 2996 3037
+ 3038 1437
= 3039 3002
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
spec 3034 469 949
+ 142 770
* 1436 3051
* 1413 424
+ 3052 3053
= 3054 2982
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
spec 3047 127 949
+ 127 771
* 1413 3063
* 732 142
+ 3064 3065
* 424 142
+ 5 3067
* 1413 3068
+ 3069 739
+ 3070 735
= 3066 3071
imp 3072 89
all 3073
imp 3074 89
+ 1 585
spec 3059 3076 949
* 732 469
+ 3078 746
* 732 3076
+ 3080 751
+ 3081 741
= 3079 3082
spec 3073 5 949
+ 3065 424
= 3085 735
+ 3053 741
= 3087 732
* 741 142
+ 3089 2961
+ 1110 1440
+ 3091 735
= 3090 3092
+ 1 3067
* 1413 3094
+ 3095 737
+ 3096 735
= 3066 3097
imp 3093 3098
imp 3088 3099
* 1436 741
+ 3101 735
= 3102 1413
* 735 424
* 1436 142
+ 3104 3105
+ 751 3000
+ 3107 732
= 3106 3108
+ 142 773
* 1436 3110
+ 3111 3053
* 741 424
+ 1 3113
* 1436 3114
+ 3115 1438
+ 3116 732
= 3112 3117
imp 3109 3118
imp 3103 3119
all 3120
* 2996 735
+ 3122 732
= 3123 1436
* 732 741
+ 3125 3018
+ 1353 3021
+ 3127 1413
= 3126 3128
* 2996 2821
+ 3130 3101
* 735 741
+ 1 3132
* 2996 3133
+ 3134 2980
+ 3135 1413
= 3131 3136
imp 3129 3137
imp 3124 3138
all 3139
all 3140
* 3016 732
+ 3142 1413
= 3143 2996
* 3016 17
+ 2961 3145
* 3016 1
+ 1438 3147
+ 3148 1436
= 3146 3149
* 3016 2839
+ 3151 2997
+ 1 1351
* 3016 3153
+ 3154 2999
+ 3155 1436
= 3152 3156
imp 3150 3157
imp 3144 3158
all 3159
all 3160
all 3161
v n13
* 3163 1413
+ 3164 142
= 3165 3016
* 3163 17
+ 585 3167
* 3163 1
+ 458 3169
+ 3170 2996
= 3168 3171
+ 17 1438
* 3163 3173
+ 3174 3017
+ 1 2961
* 3163 3176
+ 3177 3020
+ 3178 2996
= 3175 3179
imp 3172 3180
imp 3166 3181
all 3182
all 3183
all 3184
all 3185
v n14
* 3187 424
+ 3188 142
= 3189 3163
* 3187 17
+ 585 3191
* 3187 1
+ 458 3193
+ 3194 3016
= 3192 3195
* 3187 744
* 3163 127
+ 3197 3198
* 3187 749
* 3163 5
+ 3200 3201
+ 3202 3016
= 3199 3203
imp 3196 3204
imp 3190 3205
all 3206
all 3207
all 3208
all 3209
all 3210
v n15
* 3212 424
+ 3213 142
= 3214 3187
* 3212 17
+ 585 3216
* 3212 1
+ 458 3218
+ 3219 741
= 3217 3220
* 3212 744
* 3187 127
+ 3222 3223
* 3212 749
* 3187 5
+ 3225 3226
+ 3227 741
= 3224 3228
imp 3221 3229
imp 3215 3230
all 3231
all 3232
all 3233
all 3234
all 3235
all 3236
v n16
* 3238 424
+ 3239 142
= 3240 735
* 3238 17
+ 585 3242
* 3238 1
+ 458 3244
+ 3245 741
= 3243 3246
* 3238 744
+ 3248 746
* 3238 749
+ 3250 751
+ 3251 741
= 3249 3252
imp 3247 3253
imp 3241 3254
all 3255
all 3256
all 3257
all 3258
all 3259
all 3260
all 3261
spec 764 732 949
spec 3262 735 3263
spec 3237 741 3264
spec 3211 142 3265
spec 3186 424 3266
spec 3162 127 3267
spec 3141 17 3268
spec 3121 5 3269
spec 3100 1 3270
mp 3086 3271 949
mp 2553 3272 949
mp 3083 3084 3273
intro 3274
mp 3075 3077 3275
intro 3276
mp 3061 3062 3277
intro 3278
mp 3049 3050 3279
intro 3280
mp 3036 949 3281
intro 3282
gen 3283
mp 2555 949 3284
intro 3285
dne 3286
mp 3015 949 3287
intro 3288
gen 3289
mp 2558 949 3290
intro 3291
dne 3292
mp 2995 949 3293
intro 3294
gen 3295
mp 2561 949 3296
intro 3297
dne 3298
mp 2977 949 3299
intro 3300
gen 3301
mp 2564 2960 3302
intro 3303
dne 3304
intro 3305
mp 2547 949 949
mp 2484 3307 949
intro 3308
mp 2549 3306 3309
mp 2543 949 3310
intro 3311
gen 3312
mp 2486 949 3313
intro 3314
dne 3315
intro 3316
mp 2487 949 949
intro 3318
intro 3319
mp 2489 949 3320
intro 3321
dne 3322
mp 2487 3317 3323
intro 3324
mp 526 949 949
intro 3326
intro 3327
mp 2489 949 3328
intro 3329
dne 3330
mp 526 3325 3331
intro 3332
mp 2491 949 949
intro 3334
intro 3335
mp 2493 949 3336
intro 3337
dne 3338
= 0 127
imp 3340 89
= 2 142
imp 3342 89
all 3343
imp 3344 89
= 0 1
imp 3346 89
imp 3347 255
imp 112 3348
spec 225 0 949
spec 3349 127 3350
spec 112 127 949
mp 3345 3351 3352
refl 0
law 3354
subst 206 0 127 949 3355
mp 638 949 3356
intro 3357
mp 3341 3353 3358
mp 644 3339 3359
mp 2490 3333 3360
mp 2527 949 3361
intro 3362
gen 3363
mp 2496 2513 3364
intro 3365
dne 3366
mp 788 949 3367
intro 3368
subst 301 17 0 949 2409
subst 2405 0 17 3370 2411
mp 2335 2392 3371
subst 848 1 5 3372 2415
subst 2322 5 1 3373 2465
mp 2318 2319 3374
intro 3375
mp 2310 2311 3376
intro 3377
mp 2300 2301 3378
intro 3379
mp 2287 2288 3380
intro 3381
mp 788 949 3382
intro 3383
mp 2481 3369 3384
intro 3385
dne 3386
intro 3387
intro 3388
gen 3389
gen 3390
gen 3391
intro 3392
gen 3393
mp 2264 2480 3394
mp 794 2254 3395
intro 3396
+ 127 1110
* 1413 3398
* 1 142
+ 3399 3400
+ 5 3089
* 1413 3402
+ 3403 1463
+ 3404 735
= 3401 3405
= 1 732
* 1413 741
+ 3408 424
= 1 3409
refl 734
law 3411
subst 3410 734 735 949 3412
refl 735
law 3414
subst 3407 735 734 3413 3415
* 3409 142
+ 3399 3417
= 3418 1
* 733 150
+ 738 3420
* 734 5
+ 750 3422
+ 3423 741
+ 3067 2961
* 3408 148
+ 3425 3426
= 3427 1
+ 742 3420
+ 771 1438
+ 3430 735
+ 3431 3426
= 3432 1
* 5 142
* 5 2006
* 127 2006
+ 3436 741
+ 3435 3437
+ 3434 3438
+ 1751 3439
* 3409 17
+ 3403 3441
+ 3442 735
= 1 3443
= 3443 1
+ 3435 3436
+ 3434 3446
+ 1751 3447
+ 3448 741
* 5 1413
* 17 424
* 741 1413
* 17 3452
* 142 3452
+ 3453 3454
+ 3451 3455
+ 3450 3456
+ 3457 735
= 3458 1
+ 3447 741
+ 1751 3460
+ 3456 735
+ 3450 3462
+ 3450 1
= 3463 3464
= 3462 1
+ 3446 741
+ 3434 3467
+ 3455 735
+ 3451 3469
+ 3451 1
= 3470 3471
+ 3455 1
+ 3454 1
+ 3453 3474
= 3473 3475
* 735 1436
* 127 3477
+ 3478 5
+ 3479 1
+ 3478 8
= 3480 3481
all 3482
spec 23 3435 949
spec 3483 3436 3484
spec 3476 741 3485
refl 3468
law 3487
subst 3472 3467 3438 3486 3488
+ 3456 1
+ 3451 3473
= 3490 3491
+ 2000 5
+ 3493 1
+ 2000 8
= 3494 3495
all 3496
spec 23 3434 949
spec 3497 3446 3498
spec 3492 741 3499
subst 3466 3468 3439 3489 3500
refl 3461
law 3502
subst 3465 3460 3439 3501 3503
+ 3457 1
+ 3450 3490
= 3505 3506
* 17 1436
+ 3508 5
+ 3509 1
+ 3508 8
= 3510 3511
all 3512
spec 23 1751 949
spec 3513 3447 3514
spec 3507 741 3515
subst 3459 3461 3440 3504 3516
+ 1 735
= 3443 3518
= 3442 1
+ 1751 3436
+ 3434 3435
+ 3521 3522
+ 3450 3454
+ 3451 3453
+ 3524 3525
= 3526 1
+ 3436 3522
+ 1751 3528
+ 3454 3525
+ 3450 3530
= 3531 3464
= 3530 1
+ 3436 3435
+ 3434 3534
+ 3454 3453
+ 3451 3536
= 3537 3471
+ 1 3454
= 3474 3539
spec 15 3436 949
spec 3540 3435 3541
refl 3535
law 3543
subst 3538 3534 3446 3542 3544
+ 3454 3471
+ 3451 3474
= 3546 3547
* 424 3477
+ 3549 8
+ 3549 1
+ 5 3551
= 3550 3552
all 3553
spec 34 3436 949
spec 3554 3434 3555
spec 3548 3435 3556
subst 3533 3535 3447 3545 3557
refl 3529
law 3559
subst 3532 3528 3447 3558 3560
+ 3524 1
+ 3450 3474
= 3562 3563
spec 3513 3436 3514
spec 3564 3522 3565
subst 3527 3529 3448 3561 3566
+ 3521 3422
+ 3524 3441
= 3569 3562
= 3441 1
+ 142 2006
* 3572 5
+ 424 3452
* 3574 17
= 3575 1
* 2006 5
+ 458 3577
* 3452 17
+ 771 3579
= 3580 1
+ 3434 3577
+ 3451 3579
= 3583 3471
= 3579 1
* 424 1879
* 17 1413
* 741 3587
= 3588 1
* 5 424
* 3590 732
* 17 741
* 3592 1
* 17 1088
= 3593 3594
* 163 1
* 127 59
= 3596 3597
all 3598
spec 86 5 949
spec 3599 424 3600
spec 3595 732 3601
* 425 732
* 1110 1413
* 1 1413
= 3604 3605
* 1 741
= 1088 3607
spec 66 424 949
spec 3608 5 3609
refl 3603
law 3611
subst 3606 425 3590 3610 3612
= 1 3604
* 1110 1
* 741 70
= 3615 3616
* 751 1
* 735 59
= 3618 3619
all 3620
spec 86 424 949
spec 3621 5 3622
spec 3617 732 3623
subst 3614 3603 3586 3624 3612
subst 3589 3603 3591 3613 3625
subst 3589 3591 3435 3602 3626
* 424 1353
* 741 1414
= 3629 1088
= 1440 3605
spec 66 732 949
spec 3631 5 3632
refl 3628
law 3634
subst 3630 1353 1879 3633 3635
* 3452 1
* 741 1440
= 3637 3638
spec 3621 732 3622
spec 3639 5 3640
subst 3585 3628 3586 3636 3641
subst 3585 3586 3435 3627 3642
refl 3582
law 3644
subst 3584 3577 3435 3643 3645
+ 1 3579
= 3580 3647
* 1 424
= 427 3649
spec 66 142 949
spec 3650 5 3651
refl 3578
law 3653
subst 3648 458 3434 3652 3654
subst 3581 3582 3522 3646 3655
* 3574 1
+ 427 3637
= 3657 3658
+ 741 5
* 3660 1
+ 1088 59
= 3661 3662
all 3663
spec 80 142 949
spec 3664 2006 3665
spec 3659 5 3666
subst 3576 3578 3522 3656 3667
= 3441 1463
= 3409 1
+ 2006 142
+ 3452 1
+ 1 3452
= 3672 3673
spec 15 2006 949
spec 3674 142 3675
= 3409 2162
spec 3631 424 3632
subst 3677 733 2006 3678 3412
subst 3670 3671 3572 3676 3679
refl 3422
law 3681
subst 3669 734 3572 3680 3682
subst 3571 3573 3522 3668 3683
refl 3568
law 3685
subst 3570 3422 3522 3684 3686
+ 1 3441
= 3442 3688
= 3403 1
* 127 424
+ 1 3691
* 732 3692
* 142 741
+ 5 3694
* 1413 3695
= 3696 1
* 732 3691
+ 739 3698
* 1413 3694
+ 1438 3700
= 3701 1
+ 1751 3698
+ 3450 3700
= 3704 3464
= 3700 1
* 127 733
* 142 3408
= 3708 460
refl 3707
law 3710
subst 3709 733 2006 3678 3711
* 1526 424
* 1654 1
* 142 1440
= 3714 3715
* 425 1
* 424 59
= 3717 3718
all 3719
spec 86 127 949
spec 3720 732 3721
spec 3716 424 3722
* 1351 424
* 1413 142
* 3725 741
= 3726 3607
spec 3631 127 3632
refl 3724
law 3729
subst 3727 1351 1526 3728 3730
= 1 3726
* 3725 1
* 1413 460
= 3733 3734
* 2980 1
* 1436 59
= 3736 3737
all 3738
spec 86 732 949
spec 3739 127 3740
spec 3735 424 3741
subst 3732 3724 3698 3742 3730
subst 3706 3724 3713 3731 3743
subst 3706 3713 3707 3723 3744
subst 3706 3707 3436 3712 3745
refl 3703
law 3747
subst 3705 3698 3436 3746 3748
+ 1 3700
= 3701 3750
spec 3631 1 3632
refl 3699
law 3753
subst 3751 739 1751 3752 3754
subst 3702 3703 3521 3749 3755
* 1436 8
+ 2980 3000
= 3757 3758
all 3759
spec 74 732 949
spec 3760 1 3761
spec 2154 3691 3762
subst 3697 3699 3521 3756 3763
= 3403 1440
= 3402 8
spec 3608 127 3609
refl 749
law 3768
subst 3766 748 3691 3767 3769
refl 750
law 3771
subst 3765 749 3692 3770 3772
subst 3690 3693 3521 3764 3773
refl 3423
law 3775
subst 3689 750 3521 3774 3776
subst 3520 3568 3523 3687 3777
subst 3520 3523 3448 3567 3778
refl 3424
law 3780
subst 3519 3423 3448 3779 3781
subst 3445 3449 3440 3517 3782
subst 3444 3424 3440 3783 3781
+ 3434 741
+ 1751 3785
+ 3786 3446
+ 3451 735
+ 3450 3788
+ 3789 3455
= 3790 1
+ 3785 3446
+ 1751 3792
+ 3788 3455
+ 3450 3794
= 3795 3464
= 3794 1
+ 741 3446
+ 3434 3798
+ 735 3455
+ 3451 3800
= 3801 3471
= 3800 1
+ 741 3436
+ 3435 3804
+ 735 3454
+ 3453 3806
+ 3453 1
= 3807 3808
= 1564 3518
spec 15 741 949
spec 3810 3436 3811
refl 3805
law 3813
subst 3809 3804 3437 3812 3814
+ 735 3808
+ 3453 1564
= 3816 3817
+ 732 8
+ 732 1
+ 5 3820
= 3819 3821
all 3822
spec 34 741 949
spec 3823 3435 3824
spec 3818 3436 3825
subst 3803 3805 3438 3815 3826
refl 3799
law 3828
subst 3802 3798 3438 3827 3829
+ 3788 1
+ 3451 1564
= 3831 3832
spec 3497 741 3498
spec 3833 3446 3834
subst 3797 3799 3439 3830 3835
refl 3793
law 3837
subst 3796 3792 3439 3836 3838
+ 3789 1
+ 3450 3831
= 3840 3841
spec 3513 3785 3514
spec 3842 3446 3843
subst 3791 3793 3440 3839 3844
+ 3786 3420
+ 3789 3426
= 3847 3840
= 3426 1
+ 5 127
* 2006 3850
+ 17 142
* 3452 3852
= 3853 1
* 2006 127
+ 3577 3855
* 3452 142
+ 3579 3857
= 3858 1
+ 3435 3855
+ 3453 3857
= 3861 3808
= 3857 1
* 424 1526
* 741 1654
= 3865 1
* 3691 732
* 3694 1
* 142 1088
= 3868 3869
spec 3720 424 3721
spec 3870 732 3871
* 748 732
* 3089 1413
= 3874 3605
refl 3873
law 3876
subst 3875 748 3691 3767 3877
= 1 3874
* 3089 1
* 741 460
= 3880 3881
spec 3621 127 3622
spec 3882 732 3883
subst 3879 3873 3864 3884 3877
subst 3866 3873 3867 3878 3885
subst 3866 3867 3436 3872 3886
* 424 1351
* 741 3725
= 3889 1088
refl 3888
law 3891
subst 3890 1351 1526 3728 3892
spec 3639 127 3640
subst 3863 3888 3864 3893 3894
subst 3863 3864 3436 3887 3895
refl 3860
law 3897
subst 3862 3855 3436 3896 3898
+ 1 3857
= 3858 3900
refl 3856
law 3902
subst 3901 3577 3435 3643 3903
subst 3859 3860 3446 3899 3904
* 3452 25
+ 3579 3637
= 3906 3907
* 3477 8
* 3477 5
* 3477 1
+ 3910 3911
= 3909 3912
all 3913
spec 74 2006 949
spec 3914 5 3915
spec 3908 127 3916
subst 3854 3856 3446 3905 3917
* 2006 150
* 3452 148
= 3920 3637
+ 1 142
= 143 3922
spec 15 127 949
spec 3923 5 3924
refl 3919
law 3926
subst 3921 150 3850 3925 3927
* 1 148
= 3426 3929
refl 3420
law 3931
subst 3930 733 2006 3678 3932
subst 3849 3919 3851 3928 3933
subst 3849 3851 3446 3918 3934
refl 3846
law 3936
subst 3848 3420 3446 3935 3937
+ 1 3426
= 3432 3939
= 3431 1
+ 1751 3434
+ 3942 741
+ 3450 3451
+ 3944 1
+ 3450 3471
= 3945 3946
spec 3513 3434 3514
spec 3947 741 3948
= 3431 3518
= 3430 1
+ 3434 1751
+ 1 3451
= 3471 3953
spec 15 3434 949
spec 3954 1751 3955
+ 3434 739
+ 3451 1438
= 3958 3471
refl 3957
law 3960
subst 3959 739 1751 3752 3961
+ 1 1438
= 3430 3963
refl 740
law 3965
subst 3964 458 3434 3652 3966
subst 3951 3957 3952 3962 3967
subst 3951 3952 3942 3956 3968
refl 742
law 3970
subst 3950 740 3942 3969 3971
subst 3941 3943 3786 3949 3972
refl 3429
law 3974
subst 3940 742 3786 3973 3975
subst 3433 3846 3787 3938 3976
subst 3433 3787 3440 3845 3977
subst 3433 3440 3424 3784 3978
= 3427 3939
refl 3421
law 3981
subst 3980 738 742 949 3982
subst 3428 3429 3424 3979 3983
* 17 732
* 127 142
+ 3986 3436
+ 3985 3987
+ 3435 3988
= 1 3427
+ 3985 3986
+ 3991 3446
* 127 1413
* 142 424
+ 3993 3994
+ 3995 3455
= 3996 1
+ 3435 3987
+ 3985 3998
+ 3993 3808
+ 3993 1
+ 3453 4001
= 4000 4002
* 142 1436
+ 4004 8
+ 4004 1
+ 5 4006
= 4005 4007
all 4008
spec 34 3985 949
spec 4009 3435 4010
spec 4003 3987 4011
+ 3986 3446
+ 3985 4013
+ 3994 3455
+ 3993 4015
= 4016 4001
+ 3994 3808
+ 3994 1
+ 3453 4019
= 4018 4020
* 424 741
+ 4022 8
+ 4022 1
+ 5 4024
= 4023 4025
all 4026
spec 34 3986 949
spec 4027 3435 4028
spec 4021 3436 4029
refl 4014
law 4031
subst 4017 4013 3998 4030 4032
+ 3995 1
+ 3993 4019
= 4034 4035
+ 4004 5
+ 4037 1
= 4038 4005
all 4039
spec 23 3985 949
spec 4040 3986 4041
spec 4036 3446 4042
subst 3997 4014 3999 4033 4043
subst 3997 3999 3989 4012 4044
+ 3991 3420
+ 3995 3426
= 4047 4034
refl 4046
law 4049
subst 4048 3420 3446 3935 4050
= 3425 1
+ 3986 3985
+ 1 3994
= 4019 4054
spec 15 3986 949
spec 4055 3985 4056
+ 3986 737
+ 3994 2961
= 4059 4019
spec 3631 17 3632
refl 4058
law 4062
subst 4060 737 3985 4061 4063
= 3425 3176
spec 3650 127 3651
refl 738
law 4067
subst 4065 585 3986 4066 4068
subst 4052 4058 4053 4064 4069
subst 4052 4053 3991 4057 4070
subst 3980 738 3991 4071 3982
subst 3428 4046 3992 4051 4072
subst 3428 3992 3989 4045 4073
subst 3990 3421 3989 4074 3982
+ 3435 3985
+ 4076 3987
+ 3453 3993
+ 4078 1
= 4079 4002
spec 3483 3985 3484
spec 4080 3987 4081
* 734 127
+ 4076 4083
+ 4078 3417
= 4085 4079
= 3417 1
* 3572 127
* 3574 142
= 4089 1
+ 585 3855
+ 3067 3857
= 4092 1
+ 3986 3855
+ 3994 3857
= 4095 4019
refl 4094
law 4097
subst 4096 3855 3436 3896 4098
= 4092 3900
refl 4091
law 4101
subst 4100 585 3986 4066 4102
subst 4093 4094 3987 4099 4103
spec 3659 127 3666
subst 4090 4091 3987 4104 4105
= 3417 3400
refl 4083
law 4108
subst 4107 734 3572 3680 4109
subst 4087 4088 3987 4106 4110
refl 4084
law 4112
subst 4086 4083 3987 4111 4113
+ 1 3417
= 3418 4115
= 3399 1
+ 3590 17
* 732 4118
+ 3592 127
* 1413 4120
= 4121 1
* 732 3590
+ 4123 737
* 1413 3592
+ 4125 2961
= 4126 1
+ 3435 737
+ 3453 2961
= 4129 3808
refl 4128
law 4131
subst 4130 737 3985 4061 4132
= 4126 3176
= 4125 1
* 5 733
* 17 3408
= 4137 70
refl 4136
law 4139
subst 4138 733 2006 3678 4140
* 1879 424
* 3587 1
* 17 1440
= 4143 4144
spec 3599 732 3600
spec 4145 424 4146
* 1353 424
* 1414 741
= 4149 3607
refl 4148
law 4151
subst 4150 1353 1879 3633 4152
= 1 4149
* 1414 1
* 1413 70
= 4155 4156
spec 3739 5 3740
spec 4157 424 4158
subst 4154 4148 4123 4159 4152
subst 4135 4148 4142 4153 4160
subst 4135 4142 4136 4147 4161
subst 4135 4136 3435 4141 4162
refl 4124
law 4164
subst 4134 4123 3435 4163 4165
subst 4127 4128 4076 4133 4166
+ 3592 1
* 1413 4168
+ 4125 1440
= 4169 4170
spec 3760 3590 3761
spec 4171 17 4172
subst 4122 4124 4076 4167 4173
= 3399 1440
= 3398 1
+ 17 3590
+ 1 127
= 128 4178
spec 15 17 949
spec 4179 3590 4180
= 3398 128
refl 744
law 4183
subst 4182 425 3590 3610 4184
subst 4176 4177 4118 4181 4185
refl 745
law 4187
subst 4175 744 4118 4186 4188
subst 4117 4119 4076 4174 4189
+ 745 4083
refl 4191
law 4192
subst 4116 745 4076 4190 4193
subst 3419 4084 4077 4114 4194
subst 3419 4077 3989 4082 4195
subst 3419 3989 3421 4075 4196
subst 3419 3421 3424 3984 4197
subst 3406 734 735 3416 4198
intro 4199
intro 4200
gen 4201
gen 4202
gen 4203
gen 4204
gen 4205
gen 4206
gen 4207
gen 4208
gen 4209
mp 765 3397 4210
intro 4211
imp 359 601
imp 397 4213
spec 707 5 949
spec 4214 1 4215
mp 665 949 949
intro 4217
intro 4218
mp 667 949 4219
intro 4220
dne 4221
mp 662 949 949
intro 4223
intro 4224
mp 664 4222 4225
intro 4226
dne 4227
spec 661 5 4228
mp 712 949 949
intro 4230
intro 4231
mp 724 949 4232
intro 4233
dne 4234
mp 712 4229 4235
mp 716 949 949
intro 4237
intro 4238
mp 721 1289 4239
intro 4240
dne 4241
mp 716 4236 4242
mp 420 4216 4243
mp 363 949 949
intro 4245
intro 4246
mp 667 949 4247
intro 4248
dne 4249
mp 363 1296 4250
mp 664 4222 1263
intro 4252
dne 4253
mp 359 4251 4254
mp 240 4244 4255
intro 4256
intro 4257
gen 4258
gen 4259
gen 4260
gen 4261
mp 731 4212 4262
intro 4263
imp 325 89
= 8 127
imp 4266 89
all 4267
imp 4268 89
imp 4269 601
imp 136 4270
spec 229 5 949
spec 4271 1 4272
imp 207 136
imp 397 4274
spec 697 5 949
spec 4275 1 4276
mp 420 4277 949
mp 207 4278 949
mp 123 4273 4279
spec 697 1 949
spec 696 5 4281
mp 240 4282 949
mp 4265 4283 949
mp 219 4280 4284
mp 119 949 4285
intro 4286
refl 5
law 4288
subst 326 5 0 949 4289
subst 119 0 5 4290 949
intro 4291
= 48 17
imp 4293 89
all 4294
imp 4295 89
spec 703 5 949
subst 359 1 0 949 949
mp 4296 4297 4298
mp 325 4292 4299
subst 848 1 5 4300 2415
mp 119 949 4301
intro 4302
mp 207 4287 4303
intro 4304
dne 4305
mp 119 949 4306
intro 4307
subst 848 1 0 949 2415
subst 601 0 1 4309 949
intro 4310
spec 703 1 949
subst 240 5 0 949 949
mp 702 4312 4313
mp 206 4311 4314
mp 119 949 4315
intro 4316
mp 4265 4308 4317
intro 4318
dne 4319
intro 4320
intro 4321
gen 4322
gen 4323
mp 708 4264 4324
intro 4325
spec 49 1 949
* 0 5
= 1 4328
refl 48
law 4330
subst 4329 48 5 949 4331
subst 601 48 0 4327 4332
mp 325 949 4333
intro 4334
gen 4335
mp 701 949 4336
intro 4337
dne 4338
intro 4339
gen 4340
mp 704 4326 4341
intro 4342
+ 163 1
= 4344 17
imp 4345 89
all 4346
imp 4347 89
= 128 163
imp 4349 89
all 4350
imp 4351 89
= 143 161
imp 4353 89
all 4354
imp 4355 89
= 162 5
imp 4357 89
all 4358
imp 4359 89
= 143 5
imp 4361 89
all 4362
imp 4363 89
imp 4360 4364
imp 4356 4365
= 2161 17
imp 4367 89
all 4368
imp 4369 89
= 2161 5
imp 4371 89
all 4372
imp 4373 89
imp 123 4374
imp 4370 4375
all 4376
spec 140 17 949
spec 4377 70 4378
spec 4366 5 4379
= 143 458
imp 4381 89
all 4382
imp 4383 89
imp 255 4384
spec 693 17 949
spec 4385 1 4386
spec 3349 1 3350
spec 112 1 949
mp 112 4388 4389
subst 206 0 1 949 3355
mp 206 949 4391
intro 4392
mp 3347 4390 4393
mp 255 4387 4394
mp 4352 4380 4395
= 163 1
imp 4397 4360
spec 125 70 949
spec 4398 5 4399
mp 417 4400 949
mp 4348 4396 4401
intro 4402
= 163 307
refl 70
law 4405
subst 4404 1 0 949 4406
subst 4397 2312 0 2440 4407
= 1 163
subst 4409 70 5 949 4406
subst 601 70 0 4408 4410
mp 325 949 4411
intro 4412
mp 207 4403 4413
mp 132 949 4414
intro 4415
gen 4416
mp 419 949 4417
intro 4418
dne 4419
intro 4420
intro 4421
gen 4422
gen 4423
mp 698 4343 4424
intro 4425
+ 2303 1
= 4427 69
imp 4428 89
all 4429
imp 4430 89
= 25 2303
imp 4432 89
all 4433
imp 4434 89
= 128 2290
imp 4436 89
all 4437
imp 4438 89
+ 2290 1
= 4440 5
imp 4441 89
all 4442
imp 4443 89
imp 4444 136
imp 4439 4445
= 143 17
imp 4447 89
all 4448
imp 4449 89
imp 123 4364
imp 4450 4451
all 4452
spec 140 5 949
spec 4453 2313 4454
spec 4446 59 4455
= 5 2313
imp 601 136
spec 125 5 949
spec 4458 2313 4459
= 1 2303
refl 2313
law 4462
subst 4461 2313 5 2454 4463
mp 4457 4460 4464
mp 4435 4456 4465
= 25 17
imp 4467 89
all 4468
imp 4469 89
= 4440 163
imp 4471 89
all 4472
imp 4473 89
imp 255 4474
imp 2223 4475
= 162 458
imp 4477 89
all 4478
imp 4479 89
imp 123 4480
imp 2227 4481
all 4482
= 2161 127
imp 4484 89
all 4485
imp 4486 89
+ 771 1
= 4488 163
imp 4489 89
all 4490
imp 4491 89
imp 123 4492
imp 4487 4493
all 4494
all 4495
spec 172 5 949
spec 4496 5 4497
spec 4483 51 4498
spec 4476 1 4499
spec 107 5 949
mp 4470 4500 4501
mp 255 4502 949
mp 4431 4466 4503
intro 4504
gen 4505
gen 4506
mp 694 4426 4507
intro 4508
imp 1109 89
all 4510
imp 4511 89
imp 2223 4512
= 25 142
imp 4514 89
all 4515
imp 4516 89
imp 4517 681
all 4518
spec 684 5 949
spec 4519 5 4520
spec 4513 1 4521
mp 4470 4522 4501
gen 4523
gen 4524
mp 687 4509 4525
intro 4526
= 25 263
imp 4528 89
all 4529
imp 4530 89
imp 4531 681
all 4532
all 4533
imp 684 4534
all 4535
= 25 0
imp 4537 89
all 4538
imp 4539 89
imp 4540 681
all 4541
all 4542
ind 684
imp 359 241
all 4545
imp 4546 89
imp 92 4547
imp 4548 89
imp 4549 89
imp 240 4550
imp 4551 89
spec 679 1 949
imp 240 2327
all 4554
imp 4555 89
imp 2326 4556
imp 4557 89
imp 4558 89
imp 420 4559
imp 4560 89
spec 235 5 949
mp 4540 4562 949
subst 326 5 0 4563 4289
spec 249 1 949
subst 4561 0 5 4564 4565
mp 4552 4553 4566
intro 4567
intro 4568
gen 4569
gen 4570
mp 4543 4544 4571
imp 300 848
= 308 17
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 285 4578
imp 4579 89
imp 306 4580
imp 4581 89
imp 4573 4582
imp 4583 89
imp 4584 89
all 4585
spec 351 1 949
spec 350 5 4587
imp 668 89
all 4589
imp 4590 89
imp 515 89
all 4592
= 8 142
imp 4594 89
all 4595
imp 4596 89
= 25 424
imp 4598 89
all 4599
imp 4600 89
imp 4601 681
imp 2581 681
all 4603
spec 4604 1 949
spec 4602 17 4605
= 7 558
imp 4607 89
all 4608
imp 4609 89
spec 354 1 949
spec 353 127 4611
imp 4364 201
imp 648 4613
= 580 17
imp 4615 89
all 4616
imp 4617 89
imp 123 2673
imp 4618 4619
all 4620
spec 140 208 949
spec 4621 17 4622
spec 4614 263 4623
mp 4581 949 949
intro 4625
intro 4626
mp 4583 949 4627
intro 4628
dne 4629
= 0 17
imp 4631 89
= 2 127
imp 4633 89
all 4634
imp 4635 89
spec 3349 17 3350
spec 112 17 949
mp 4636 4637 4638
subst 206 0 17 949 3355
mp 300 949 4640
intro 4641
mp 4632 4639 4642
mp 306 4630 4643
mp 285 949 949
intro 4645
intro 4646
mp 4579 4644 4647
intro 4648
dne 4649
mp 285 4624 4650
mp 2258 4651 949
mp 4610 4612 4652
mp 4597 4606 4653
imp 2356 89
all 4655
imp 4656 89
spec 4655 1 949
= 17 127
imp 2852 4659
+ 427 127
= 4661 142
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 584 4666
imp 4667 89
imp 2858 4668
imp 4669 89
imp 4660 4670
imp 4671 89
imp 363 2935
all 4673
imp 4674 89
imp 498 4675
imp 4676 89
imp 4677 89
imp 359 4678
imp 4679 89
imp 4680 2356
imp 4672 4681
= 5 142
imp 2871 4683
= 184 741
imp 4685 89
all 4686
imp 4687 89
+ 1088 17
= 4689 424
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4688 4694
imp 4695 89
imp 1433 4696
imp 4697 89
imp 4684 4698
imp 4699 89
imp 359 2586
all 4701
imp 4702 89
imp 1342 4703
imp 4704 89
imp 4705 89
imp 240 4706
imp 4707 89
imp 4708 2943
imp 4700 4709
all 4710
= 741 0
imp 4712 639
= 251 735
imp 4714 89
all 4715
imp 4716 89
= 184 735
imp 4718 89
all 4719
imp 4720 89
+ 1401 17
= 4722 127
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4721 4727
imp 4728 89
imp 4717 4729
imp 4730 89
imp 4713 4731
imp 4732 89
imp 2745 373
all 4734
imp 4735 89
imp 359 4736
imp 4737 89
imp 4738 89
imp 2367 4739
imp 4740 89
imp 2762 4741
imp 4733 4742
all 4743
all 4744
spec 673 127 949
spec 4745 17 4746
spec 4711 5 4747
spec 4682 1 4748
mp 660 4749 949
mp 515 4750 949
mp 668 4658 4751
intro 4752
mp 4657 949 4753
intro 4754
gen 4755
mp 4593 4654 4756
intro 4757
dne 4758
mp 4591 949 4759
intro 4760
gen 4761
mp 4586 4588 4762
intro 4763
dne 4764
mp 681 949 4765
intro 4766
subst 4561 0 5 4290 4565
mp 4552 4553 4768
intro 4769
mp 681 949 4770
intro 4771
mp 4265 4767 4772
intro 4773
dne 4774
intro 4775
gen 4776
gen 4777
intro 4778
gen 4779
mp 4536 4572 4780
mp 685 4527 4781
intro 4782
imp 498 2935
all 4784
imp 4785 89
imp 498 4786
imp 4787 89
imp 4788 89
imp 363 4789
imp 4790 89
imp 4791 2356
imp 359 2935
all 4793
imp 4794 89
imp 498 4795
imp 4796 89
imp 4797 89
imp 240 4798
imp 4799 89
imp 1350 4800
all 4801
spec 384 17 949
spec 4802 127 4803
spec 4792 1 4804
= 436 1376
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
= 3110 1389
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4680 4791
imp 4819 4820
+ 424 751
+ 127 1401
= 4822 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 498 2586
all 4831
imp 4832 89
imp 1342 4833
imp 4834 89
imp 4835 89
imp 363 4836
imp 4837 89
imp 4838 4708
imp 4830 4839
all 4840
+ 142 1353
= 4842 2734
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 363 2746
all 4850
imp 4851 89
imp 2367 4852
imp 4853 89
imp 4854 89
imp 359 4855
imp 4856 89
imp 4857 2762
imp 4849 4858
all 4859
all 4860
spec 520 127 949
spec 4861 5 4862
spec 4841 17 4863
spec 4821 1 4864
imp 2852 301
+ 427 5
= 4867 142
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 594 4872
imp 4873 89
imp 2858 4874
imp 4875 89
imp 4866 4876
imp 4877 89
+ 17 773
= 4879 1389
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4878 4886
imp 325 1170
= 336 424
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 335 4893
imp 4894 89
imp 331 4895
imp 4896 89
imp 4888 4897
imp 4898 89
+ 741 307
= 408 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4899 4907
all 4908
spec 636 17 949
spec 4909 127 4910
spec 4887 5 4911
mp 660 4912 949
mp 4812 4865 4913
mp 515 4914 949
mp 507 4805 4915
intro 4916
intro 4917
gen 4918
gen 4919
gen 4920
gen 4921
mp 674 4783 4922
intro 4923
imp 300 206
= 4344 142
imp 4926 89
imp 526 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 306 4932
imp 4933 89
imp 4925 4934
imp 4935 89
imp 4936 89
all 4937
= 286 424
imp 4939 89
imp 285 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 331 4945
imp 4946 89
imp 545 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
spec 553 17 949
spec 4952 5 4953
+ 424 460
= 459 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
spec 4960 1 949
+ 5 70
+ 127 2312
= 4964 4965
spec 628 0 949
= 408 1
+ 163 17
= 4969 1
+ 142 2302
= 1 4971
= 4971 1
+ 127 0
add0 127
law 4975
= 4971 143
refl 4965
law 4978
subst 4977 2312 0 2440 4979
subst 4973 4974 127 4976 4980
subst 4972 4965 127 4981 4979
imp 300 2853
= 184 127
imp 4984 89
all 4985
imp 4986 89
+ 307 17
= 4988 142
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4987 4993
imp 4994 89
imp 306 4995
imp 4996 89
imp 4983 4997
imp 4998 89
imp 638 325
= 162 424
imp 5001 89
imp 594 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 644 5007
imp 5008 89
imp 5000 5009
imp 5010 89
imp 638 1170
= 2483 424
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 526 5017
imp 5018 89
imp 644 5019
imp 5020 89
imp 5012 5021
imp 5022 89
imp 5023 4926
imp 5011 5024
imp 2852 325
= 4488 741
imp 5027 89
imp 2876 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 2858 5033
imp 5034 89
imp 5026 5035
imp 5036 89
imp 2852 2897
= 4867 741
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 594 5043
imp 5044 89
imp 2858 5045
imp 5046 89
imp 5038 5047
imp 5048 89
imp 5049 596
imp 5037 5050
all 5051
= 528 735
imp 5053 89
imp 526 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 306 5059
imp 5060 89
imp 522 5061
imp 5062 89
= 1 741
imp 300 5064
= 308 735
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 285 5070
imp 5071 89
imp 306 5072
imp 5073 89
imp 5065 5074
imp 5075 89
= 286 741
imp 5076 5077
imp 5063 5078
all 5079
all 5080
spec 624 127 949
spec 5081 17 5082
spec 5052 1 5083
spec 5025 5 5084
mp 4936 5085 949
mp 4999 5086 949
subst 4970 127 4965 4982 5087
+ 1463 5
= 1 4969
= 4969 42
= 307 1895
spec 66 17 949
spec 5092 1 5093
refl 336
law 5095
subst 5091 70 1463 5094 5096
subst 5090 336 5089 5097 5096
+ 5 1463
spec 1955 1463 1956
= 408 25
refl 4964
law 5102
subst 5101 70 1463 5094 5103
subst 4968 5099 5089 5100 5104
subst 4968 5089 336 5098 5105
subst 4968 336 4965 5088 5106
mp 4966 4967 5107
intro 5108
mp 630 4963 5109
intro 5110
mp 4962 949 5111
intro 5112
gen 5113
mp 4938 4954 5114
intro 5115
dne 5116
intro 5117
gen 5118
gen 5119
gen 5120
mp 637 4924 5121
intro 5122
imp 638 300
+ 585 1
= 5125 424
imp 5126 89
imp 594 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 644 5132
imp 5133 89
imp 5124 5134
imp 5135 89
imp 5023 532
imp 5136 5137
imp 644 5138
imp 5049 599
imp 5037 5140
imp 2858 5141
all 5142
imp 5077 89
imp 285 5144
imp 5145 89
imp 5076 5146
imp 5063 5147
imp 306 5148
all 5149
all 5150
spec 618 127 949
spec 5151 17 5152
spec 5143 5 5153
spec 5139 1 5154
mp 306 5155 4643
mp 539 5156 949
mp 319 5157 949
mp 287 949 949
intro 5159
intro 5160
mp 289 5158 5161
intro 5162
dne 5163
mp 287 949 5164
intro 5165
+ 527 5
= 5167 1
mp 302 949 949
intro 5169
intro 5170
mp 318 949 5171
intro 5172
dne 5173
mp 300 5174 949
spec 3 1 949
= 5167 13
= 527 1
spec 49 5 949
= 527 1463
refl 69
law 5181
subst 5180 17 0 949 5182
subst 5178 4328 0 5179 5183
refl 286
law 5185
subst 5177 69 0 5184 5186
subst 5168 2 1 5176 5187
subst 5168 1 127 5175 5188
mp 287 949 5189
intro 5190
mp 2481 5166 5191
intro 5192
dne 5193
intro 5194
intro 5195
gen 5196
gen 5197
gen 5198
gen 5199
mp 625 5123 5200
intro 5201
mp 536 949 949
intro 5203
intro 5204
mp 538 949 5205
intro 5206
dne 5207
mp 306 5208 949
= 5167 142
imp 5210 89
imp 648 5211
imp 5212 89
= 649 424
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 648 5218
imp 5219 89
imp 584 5215
imp 5221 89
+ 3067 1
= 5223 741
imp 5224 89
imp 2876 5225
imp 5226 89
= 127 1
imp 639 89
imp 5228 5229
+ 585 5
= 5231 424
imp 5232 89
imp 2547 5233
imp 5234 89
+ 3067 17
= 5236 741
imp 5237 89
imp 2665 5238
imp 5239 89
+ 425 1
= 5241 741
imp 5242 89
imp 2876 5243
imp 5244 89
= 142 5
imp 5246 602
imp 5247 89
imp 5245 5248
imp 5240 5249
= 559 735
imp 5251 89
all 5252
imp 5253 89
+ 3113 127
= 5255 735
imp 5256 89
imp 5254 5257
imp 5258 89
= 7 735
imp 5260 89
all 5261
imp 5262 89
+ 773 1
= 5264 735
imp 5265 89
imp 5263 5266
imp 5267 89
= 424 5
imp 5228 89
imp 5269 5270
imp 5271 89
imp 5268 5272
imp 5259 5273
all 5274
= 580 732
imp 5276 89
all 5277
imp 5278 89
+ 3132 17
= 5280 732
imp 5281 89
imp 5279 5282
imp 5283 89
= 7 732
imp 5285 89
all 5286
imp 5287 89
+ 751 1
= 5289 732
imp 5290 89
imp 5288 5291
imp 5292 89
= 741 5
imp 5294 602
imp 5295 89
imp 5293 5296
imp 5284 5297
all 5298
all 5299
= 580 1413
imp 5301 89
all 5302
imp 5303 89
= 1496 1413
imp 5305 89
imp 5304 5306
imp 5307 89
= 7 1413
imp 5309 89
all 5310
imp 5311 89
+ 1353 1
= 5313 1413
imp 5314 89
imp 5312 5315
imp 5316 89
imp 5317 604
imp 5308 5318
all 5319
all 5320
all 5321
= 586 1436
imp 5323 89
imp 584 5324
imp 5325 89
= 595 1436
imp 5327 89
imp 594 5328
imp 5329 89
imp 5330 604
imp 5326 5331
all 5332
all 5333
all 5334
all 5335
spec 611 424 949
spec 5336 142 5337
spec 5322 127 5338
spec 5300 5 5339
spec 5275 1 5340
spec 5250 17 5341
mp 5235 5342 949
mp 5222 5343 949
mp 639 949 949
intro 5345
intro 5346
mp 5230 5344 5347
intro 5348
dne 5349
subst 5227 5 17 5350 949
intro 5351
mp 584 949 949
mp 5214 5353 949
intro 5354
mp 5222 5352 5355
mp 590 949 5356
intro 5357
gen 5358
mp 5216 949 5359
intro 5360
dne 5361
intro 5362
mp 5217 949 949
intro 5364
intro 5365
mp 5219 949 5366
intro 5367
dne 5368
mp 5217 5363 5369
intro 5370
mp 648 949 949
intro 5372
intro 5373
mp 5219 949 5374
intro 5375
dne 5376
mp 648 5371 5377
intro 5378
imp 638 4683
imp 644 5220
imp 5381 89
imp 5380 5382
mp 5381 949 949
intro 5384
intro 5385
mp 5383 949 5386
intro 5387
dne 5388
mp 644 5389 949
mp 5220 5379 5390
intro 5391
mp 529 949 949
intro 5393
intro 5394
mp 531 949 5395
intro 5396
dne 5397
mp 529 5392 5398
intro 5399
mp 531 949 3328
intro 5401
dne 5402
mp 526 5400 5403
intro 5404
mp 532 5405 949
mp 5213 949 5406
intro 5407
gen 5408
mp 534 5209 5409
intro 5410
dne 5411
intro 5412
intro 5413
intro 5414
gen 5415
gen 5416
gen 5417
gen 5418
mp 619 5202 5419
intro 5420
= 424 208
imp 5422 89
all 5423
spec 256 142 949
= 251 263
imp 5426 89
all 5427
imp 5428 89
= 251 558
imp 5430 89
all 5431
imp 5432 89
imp 2683 255
imp 5433 5434
spec 1233 183 1234
spec 5435 142 5436
imp 112 261
spec 190 0 949
spec 5438 17 5439
mp 4636 5440 4638
mp 5429 5437 5441
intro 5353
intro 5443
mp 589 949 5444
intro 5445
dne 5446
mp 584 5442 5447
mp 2858 5425 5448
= 142 17
imp 600 89
imp 5450 5451
imp 5452 89
= 559 6
imp 5454 89
all 5455
imp 5456 89
* 208 142
+ 5458 127
= 5459 741
imp 5460 89
imp 5457 5461
imp 5462 89
* 208 17
+ 5464 5
= 5465 741
imp 5466 89
imp 188 5467
imp 5468 89
= 128 424
imp 5470 89
all 5471
imp 5472 89
= 8 741
imp 5474 89
all 5475
imp 5476 89
= 424 1
imp 5477 5478
imp 2669 5479
spec 229 142 949
spec 5480 17 5481
= 580 183
imp 5483 89
all 5484
imp 5485 89
* 6 127
+ 5487 17
= 5488 735
+ 58 142
= 5490 735
imp 5491 4597
imp 5489 5492
imp 5486 5493
= 559 263
imp 5495 89
all 5496
imp 5497 89
* 183 5
+ 5499 127
= 5500 732
* 183 1
+ 5502 424
= 5503 732
imp 5504 219
imp 5501 5505
imp 5498 5506
all 5507
+ 560 1
= 5509 558
imp 5510 89
all 5511
imp 5512 89
* 263 5
+ 5514 142
= 5515 1413
+ 268 17
= 5517 1413
imp 5518 219
imp 5516 5519
imp 5513 5520
all 5521
all 5522
= 566 1436
= 569 1436
imp 5525 219
imp 5524 5526
imp 564 5527
all 5528
all 5529
all 5530
= 566 2996
= 569 2996
imp 5533 219
imp 5532 5534
imp 564 5535
all 5536
all 5537
all 5538
all 5539
spec 578 741 949
spec 5540 1 5541
spec 5531 5 5542
spec 5523 127 5543
spec 5508 17 5544
spec 5494 142 5545
mp 188 5546 949
mp 5466 5547 949
mp 5460 5548 949
mp 4487 5482 5549
= 5509 183
imp 5551 89
all 5552
imp 5553 89
* 6 424
+ 5555 142
= 5556 735
+ 58 17
= 5558 735
imp 5559 5477
imp 5557 5560
imp 5554 5561
+ 2646 1
= 5563 263
imp 5564 89
all 5565
imp 5566 89
+ 5499 424
= 5568 732
+ 5502 127
= 5570 732
imp 5571 219
imp 5569 5572
imp 5567 5573
all 5574
s 735
+ 5576 1
= 5577 558
imp 5578 89
all 5579
imp 5580 89
+ 5514 741
= 5582 1413
imp 5583 5519
imp 5581 5584
all 5585
all 5586
spec 5531 127 5542
spec 5587 5 5588
spec 5575 142 5589
spec 5562 17 5590
mp 5457 5591 949
mp 5460 5592 949
mp 5466 5593 949
mp 5473 5550 5594
mp 5450 949 5595
+ 5458 5
= 5459 5597
= 3922 42
imp 5599 5450
= 2162 13
imp 5601 5269
all 5602
spec 46 127 949
spec 5603 5 5604
spec 5600 5458 5605
= 5556 1
= 735 1
= 5488 5558
refl 142
law 5610
subst 2897 142 17 5595 5611
refl 5465
law 5613
subst 5609 17 142 5612 5614
= 1 5488
subst 5616 5465 741 949 5614
subst 5608 5465 5597 5615 5617
subst 5607 741 5597 5618 949
mp 5598 5606 5619
mp 600 5596 5620
intro 5621
intro 5622
mp 5466 949 949
intro 5624
intro 5625
mp 5468 949 5626
intro 5627
dne 5628
mp 5466 5623 5629
intro 5630
mp 188 949 949
intro 5632
intro 5633
mp 5468 949 5634
intro 5635
dne 5636
mp 188 5631 5637
intro 5638
+ 1895 17
= 5640 735
imp 5641 89
imp 2673 5642
imp 5643 89
subst 5644 424 208 949 949
mp 5469 5639 5645
intro 5646
mp 5460 949 949
intro 5648
intro 5649
mp 5462 949 5650
intro 5651
dne 5652
mp 5460 5647 5653
intro 5654
mp 5457 949 949
intro 5656
intro 5657
mp 5462 949 5658
intro 5659
dne 5660
mp 5457 5655 5661
intro 5662
= 5509 5
imp 5664 89
all 5665
imp 5666 89
+ 3649 142
= 5668 735
imp 5669 89
imp 5667 5670
imp 5671 89
subst 5672 424 208 949 949
mp 5463 5663 5673
mp 5453 949 5674
intro 5675
gen 5676
mp 5424 5449 5677
intro 5678
dne 5679
intro 5680
intro 5681
gen 5682
gen 5683
gen 5684
gen 5685
gen 5686
gen 5687
mp 612 5421 5688
intro 5689
* 560 17
+ 5691 142
s 5692
+ 5693 1
= 5694 5692
imp 5695 89
all 5696
imp 5697 89
spec 196 566 949
* 560 5
+ 5700 127
+ 5701 1
= 5702 5692
imp 5703 89
all 5704
imp 5705 89
= 5694 5701
imp 5707 89
all 5708
imp 5709 89
* 2646 127
+ 5711 424
s 5712
+ 5713 1
* 2646 17
+ 5715 142
= 5714 5716
imp 5717 89
all 5718
imp 5719 89
+ 5716 1
= 5721 5
imp 5722 89
all 5723
imp 5724 89
= 5714 5
imp 5726 89
all 5727
imp 5728 89
imp 5725 5729
imp 5720 5730
* 5576 142
+ 5732 741
s 5733
+ 5734 1
= 5735 17
imp 5736 89
all 5737
imp 5738 89
= 5735 5
imp 5740 89
all 5741
imp 5742 89
imp 123 5743
imp 5739 5744
all 5745
s 566
spec 140 5747 949
spec 5746 569 5748
spec 5731 566 5749
+ 5691 560
+ 5751 1
= 5752 5701
imp 5753 89
all 5754
imp 5755 89
= 5694 5751
imp 5757 89
all 5758
imp 5759 89
+ 5711 2646
= 5714 5761
imp 5762 89
all 5763
imp 5764 89
+ 5761 1
= 5766 5
imp 5767 89
all 5768
imp 5769 89
imp 5770 5729
imp 5765 5771
+ 565 558
spec 5746 5773 5748
spec 5772 569 5774
+ 5691 558
+ 5776 1
= 5777 5751
imp 5778 89
all 5779
imp 5780 89
= 5694 5776
imp 5782 89
all 5783
imp 5784 89
+ 5711 560
= 5714 5786
imp 5787 89
all 5788
imp 5789 89
+ 5786 1
= 5791 5
imp 5792 89
all 5793
imp 5794 89
imp 5795 5729
imp 5790 5796
+ 565 263
spec 5746 5798 5748
spec 5797 5773 5799
= 5747 5798
= 5693 1
imp 5802 5729
spec 125 5747 949
spec 5803 5798 5804
= 1 5776
addS 565 127
law 5807
refl 5798
law 5809
subst 5806 5798 5747 5808 5810
mp 5801 5805 5811
mp 5785 5800 5812
+ 5691 1
= 5814 5691
imp 5815 89
all 5816
imp 5817 89
+ 5711 1
= 5819 5711
imp 5820 89
all 5821
imp 5822 89
+ 5711 5
= 5791 5824
imp 5825 89
all 5826
imp 5827 89
imp 5667 5828
imp 5823 5829
+ 5732 1
= 5831 5732
imp 5832 89
all 5833
imp 5834 89
+ 5732 17
+ 5836 1
+ 5732 5
= 5837 5838
imp 5839 89
all 5840
imp 5841 89
imp 123 5842
imp 5835 5843
all 5844
s 732
* 5846 424
+ 5847 1
= 5848 127
imp 5849 89
all 5850
imp 5851 89
+ 5847 17
+ 5853 1
= 5854 150
imp 5855 89
all 5856
imp 5857 89
imp 123 5858
imp 5852 5859
all 5860
all 5861
spec 159 565 949
spec 5862 565 5863
spec 5845 263 5864
spec 5830 558 5865
spec 107 565 949
mp 5818 5866 5867
mp 564 5868 949
mp 5781 5813 5869
mp 5760 5775 5870
+ 5700 1
= 5872 5701
imp 5873 89
all 5874
imp 5875 89
= 5752 5700
imp 5877 89
all 5878
imp 5879 89
= 5766 5715
imp 5881 89
all 5882
imp 5883 89
+ 5715 1
= 5885 5
imp 5886 89
all 5887
imp 5888 89
imp 5889 5770
imp 5884 5890
+ 5732 5576
+ 5892 1
= 5893 17
imp 5894 89
all 5895
imp 5896 89
= 5893 5
imp 5898 89
all 5899
imp 5900 89
imp 123 5901
imp 5897 5902
all 5903
spec 140 5773 949
spec 5904 568 5905
spec 5891 569 5906
* 560 183
+ 5908 1
= 5909 5700
imp 5910 89
all 5911
imp 5912 89
= 5752 5908
imp 5914 89
all 5915
imp 5916 89
* 2646 263
= 5766 5918
imp 5919 89
all 5920
imp 5921 89
+ 5918 1
= 5923 5
imp 5924 89
all 5925
imp 5926 89
imp 5927 5770
imp 5922 5928
* 558 6
spec 5904 5930 5905
spec 5929 568 5931
= 5773 5930
= 5751 1
imp 5934 5770
spec 125 5773 949
spec 5935 5930 5936
= 1 5908
mulS 558 5
law 5939
refl 5930
law 5941
subst 5938 5930 5773 5940 5942
mp 5933 5937 5943
mp 5917 5932 5944
= 5509 560
imp 5946 89
all 5947
imp 5948 89
= 5563 2646
imp 5950 89
all 5951
imp 5952 89
* 2646 5
= 5923 5954
imp 5955 89
all 5956
imp 5957 89
imp 2673 5958
imp 5953 5959
= 5577 5576
imp 5961 89
all 5962
imp 5963 89
* 5576 17
+ 5965 1
* 5576 5
= 5966 5967
imp 5968 89
all 5969
imp 5970 89
imp 123 5971
imp 5964 5972
all 5973
+ 5846 1
= 5975 127
imp 5976 89
all 5977
imp 5978 89
* 5846 17
+ 5980 1
= 5981 163
imp 5982 89
all 5983
imp 5984 89
imp 123 5985
imp 5979 5986
all 5987
all 5988
spec 172 558 949
spec 5989 558 5990
spec 5974 6 5991
spec 5960 1 5992
spec 107 558 949
mp 5949 5993 5994
mp 201 5995 949
mp 5913 5945 5996
mp 5880 5907 5997
= 569 569
spec 5874 17 949
refl 569
law 6001
mp 5999 6000 6002
intro 6003
mp 5876 5998 6004
mp 5756 5871 6005
mp 5710 5750 6006
= 569 566
= 5701 1
imp 6009 5725
spec 125 569 949
spec 6010 566 6011
= 1 5692
refl 566
law 6014
subst 6013 566 424 949 6015
subst 6009 424 566 6016 949
mp 6008 6012 6017
mp 5706 6007 6018
mp 5698 5699 6019
intro 6020
imp 219 89
spec 556 1 949
spec 555 5 6023
mp 6022 6024 949
mp 201 6021 6025
intro 6026
dne 6027
intro 6028
intro 6029
intro 6030
gen 6031
gen 6032
gen 6033
gen 6034
gen 6035
gen 6036
mp 579 5690 6037
intro 6038
imp 848 89
spec 225 1 949
spec 224 5 6041
imp 136 89
imp 6043 4269
spec 221 5 949
spec 6044 1 6045
mp 215 6046 949
mp 219 6042 6047
spec 4458 1 4459
subst 848 1 5 949 2415
mp 119 6049 6050
mp 123 949 6051
intro 6052
mp 6040 6048 6053
intro 6054
gen 6055
gen 6056
mp 557 6039 6057
intro 6058
= 286 142
imp 6060 89
imp 285 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 255 6069
spec 298 5 949
spec 6070 1 6071
mp 255 6072 4394
imp 4938 89
imp 638 206
imp 599 89
all 6076
imp 6077 89
imp 644 6078
imp 6079 89
imp 6075 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
spec 6083 5 949
imp 532 5136
imp 599 5037
all 6088
imp 5146 5063
all 6090
all 6091
spec 543 127 949
spec 6092 17 6093
spec 6089 5 6094
spec 6087 1 6095
mp 290 6096 949
mp 539 6086 6097
intro 6098
mp 6085 949 6099
intro 6100
gen 6101
mp 292 949 6102
intro 6103
dne 6104
mp 6074 949 6105
intro 6106
gen 6107
mp 295 6073 6108
intro 6109
dne 6110
mp 552 949 6111
intro 6112
= 0 0
imp 206 6114
+ 2315 1
= 6116 17
imp 6117 89
imp 335 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 255 6123
imp 6124 89
imp 6115 6125
imp 6126 89
spec 550 0 949
intro 3355
mp 6115 949 6129
imp 255 3347
spec 204 0 949
spec 6131 1 6132
mp 255 6133 949
mp 3346 6134 4309
intro 6135
dne 6136
intro 6137
mp 6124 6130 6138
intro 6139
mp 6127 6128 6140
intro 6141
mp 552 949 6142
intro 6143
mp 207 6113 6144
intro 6145
dne 6146
gen 6147
gen 6148
mp 554 6059 6149
intro 6150
spec 6131 17 6132
= 251 183
imp 6153 89
all 6154
imp 6155 89
imp 201 255
imp 6156 6157
spec 1233 208 1234
spec 6158 17 6159
spec 5438 1 5439
mp 112 6161 4389
mp 261 6160 6162
mp 289 949 4647
intro 6164
dne 6165
mp 285 6163 6166
mp 306 6152 6167
mp 4631 6168 3370
intro 6169
dne 6170
intro 6171
mp 522 949 6172
spec 533 1 949
mp 290 6174 949
intro 6175
intro 6176
mp 536 6173 6177
intro 6178
intro 6179
gen 6180
gen 6181
gen 6182
gen 6183
mp 544 6151 6184
intro 6185
+ 127 69
+ 0 70
= 6187 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
spec 422 1 949
spec 421 5 6196
+ 142 69
= 6198 6188
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
+ 142 70
= 6187 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
+ 142 163
+ 424 307
= 6214 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
+ 424 163
+ 17 307
= 6223 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
= 6214 6224
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6231 6238
imp 6222 6239
+ 424 458
= 6241 470
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
= 6241 461
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 468 6255
imp 6248 6256
all 6257
spec 456 1 949
spec 455 5 6259
spec 6258 17 6260
spec 6240 0 6261
+ 127 70
= 6198 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
= 408 6215
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6231 6277
spec 480 1 949
spec 479 17 6279
spec 6278 5 6280
+ 17 1088
= 2706 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 6231
imp 2339 6290
= 307 741
imp 6292 89
all 6293
imp 6294 89
+ 127 751
= 6296 2813
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 468
imp 6295 6304
all 6305
spec 490 1 949
spec 489 127 6307
spec 6306 17 6308
spec 6291 5 6309
mp 504 949 949
intro 6311
intro 6312
mp 506 949 6313
intro 6314
dne 6315
mp 503 6316 4247
intro 6317
dne 6318
mp 363 6310 6319
mp 435 6320 949
mp 6270 6281 6321
mp 6213 6262 6322
spec 493 1 949
spec 492 17 6324
mp 506 949 1263
intro 6326
dne 6327
mp 359 6325 6328
mp 6205 6323 6329
mp 6195 6197 6330
mp 240 949 6331
mp 363 949 6319
imp 1342 359
imp 498 6334
all 6335
imp 6336 89
imp 2339 6337
imp 6338 89
imp 6339 89
imp 712 6340
mp 6339 949 949
intro 6342
intro 6343
mp 6341 949 6344
intro 6345
dne 6346
mp 6336 949 949
intro 6348
intro 6349
mp 6338 6347 6350
intro 6351
dne 6352
spec 6335 1 6353
+ 424 69
= 6355 6188
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
spec 421 127 6196
= 6355 6206
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
+ 741 163
= 6371 6215
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
= 6371 6224
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6231 6385
imp 6378 6386
+ 735 458
= 6388 470
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
= 6388 461
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 468 6402
imp 6395 6403
all 6404
spec 455 127 6259
spec 6405 17 6406
spec 6387 0 6407
+ 424 70
= 6198 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
spec 6278 127 6280
= 4822 2813
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 6231
imp 2363 6425
= 307 735
imp 6427 89
all 6428
imp 6429 89
imp 2838 468
imp 6430 6431
all 6432
spec 489 142 6307
spec 6433 17 6434
spec 6426 127 6435
mp 498 6436 949
+ 142 1088
= 2706 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
= 2714 2813
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 2895
spec 2848 127 2849
spec 6453 17 6454
mp 6445 6455 949
mp 4819 6437 6456
mp 6416 6417 6457
mp 6370 6408 6458
mp 359 6325 949
mp 6205 6459 6460
mp 6362 6363 6461
mp 363 6354 6462
mp 498 6463 949
intro 6464
intro 6465
gen 6466
mp 509 6333 6467
intro 6468
mp 512 6332 6469
intro 6470
intro 6471
intro 6472
gen 6473
gen 6474
gen 6475
gen 6476
mp 521 6186 6477
intro 6478
= 459 969
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
+ 17 2302
= 6487 409
imp 6488 89
all 6489
imp 6490 89
spec 6484 0 949
+ 5 2312
= 6493 6188
spec 6489 1 949
= 6487 1
+ 0 163
= 1 6497
= 6497 1
+ 0 1463
spec 3 1463 949
= 6497 2
refl 6188
law 6503
subst 6502 70 1463 5094 6504
subst 6499 6500 1463 6501 6505
subst 6498 6188 1463 6506 6504
subst 4397 1463 6188 6507 5094
subst 601 70 6188 6508 4410
add0 5
law 6510
= 6487 25
refl 6493
law 6513
subst 6512 2312 0 2440 6514
subst 6496 1772 5 6511 6515
subst 6496 5 6188 6509 6516
mp 6494 6495 6517
intro 6518
mp 6491 6492 6519
intro 6520
mp 6486 949 6521
intro 6522
gen 6523
mp 419 949 6524
intro 6525
dne 6526
intro 6527
gen 6528
gen 6529
mp 494 6479 6530
intro 6531
= 3110 1089
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
= 4822 2715
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
+ 741 1353
+ 424 739
= 6547 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
* 735 527
+ 424 6556
= 6557 2715
imp 6558 89
all 6559
imp 6560 89
spec 6553 69 949
* 741 69
+ 142 6563
+ 127 3616
= 6564 6565
spec 6559 70 949
= 6557 1
* 1110 5
+ 142 6569
* 746 17
+ 424 6571
= 6572 1
+ 424 1110
= 6574 1
= 3110 1
+ 127 3615
* 746 5
+ 142 6578
= 6579 1
* 1 3592
+ 6581 127
* 735 163
+ 142 6583
= 1 6584
= 6584 1
+ 127 6581
spec 3923 6581 3924
= 6584 143
= 6583 1
* 741 1463
* 735 1466
= 6592 1
* 1 1110
* 5 746
= 6595 59
spec 2060 17 2061
refl 6594
law 6598
subst 6596 1110 3592 6597 6599
* 3607 17
* 5 735
* 6602 1
* 5 1401
= 6603 6604
spec 85 741 1891
spec 6605 17 6606
* 1088 17
* 751 127
= 6609 1895
spec 2060 1 2061
refl 6608
law 6612
subst 6610 1088 3607 6611 6613
= 1 6609
all 2132
spec 86 741 949
spec 6616 1 6617
spec 3620 17 6618
subst 6615 6608 6591 6619 6613
subst 6593 6608 6601 6614 6620
subst 6593 6601 6594 6607 6621
subst 6593 6594 6581 6600 6622
= 6583 1401
refl 3616
law 6625
subst 6624 70 1463 5094 6626
subst 6590 6591 6581 6623 6627
refl 6565
law 6629
subst 6589 3616 6581 6628 6630
subst 6586 6587 6582 6588 6631
subst 6585 6565 6582 6632 6630
= 6579 143
= 6578 1
* 127 735
* 6636 5
= 6637 1
* 17 3607
* 127 6602
= 6640 1
* 1463 741
* 1466 1
* 5 307
= 6643 6644
spec 85 17 1891
spec 6645 741 6646
* 70 741
* 163 735
= 6649 1877
refl 6648
law 6651
subst 6650 70 1463 5094 6652
= 1 6649
* 458 1
* 142 59
= 6655 6656
all 6657
spec 86 17 949
spec 6658 1 6659
spec 3598 741 6660
subst 6654 6648 6639 6661 6652
subst 6641 6648 6642 6653 6662
subst 6641 6642 6581 6647 6663
* 127 751
= 6665 307
refl 3594
law 6667
subst 6666 1088 3607 6611 6668
* 6636 1
* 127 1401
= 6670 6671
spec 6658 741 6659
spec 6672 1 6673
subst 6638 3594 6639 6669 6674
subst 6638 6639 6581 6664 6675
= 6578 64
refl 3615
law 6678
subst 6677 1110 3592 6597 6679
subst 6635 3593 6581 6676 6680
refl 6577
law 6682
subst 6634 3615 6581 6681 6683
subst 6580 6587 6582 6588 6684
subst 6580 6582 6565 6633 6685
+ 142 64
= 3110 6687
= 1 746
refl 1110
law 6690
subst 6689 1110 424 949 6691
refl 428
law 6693
subst 6688 424 1110 6692 6694
subst 6576 6577 6565 6686 6695
subst 6575 428 6565 6696 949
+ 424 1463
= 6572 6698
refl 6570
law 6700
subst 6699 1110 424 949 6701
subst 6573 426 6565 6697 6702
* 5 3592
+ 6704 142
= 1 6572
+ 142 6704
spec 2163 6704 2164
= 6572 2161
= 6571 1
* 3592 5
* 6636 17
= 6712 1
* 5 741
* 17 6714
* 127 1509
= 6716 1
* 1525 741
* 1863 1
* 17 307
= 6719 6720
spec 3599 17 3600
spec 6721 741 6722
* 69 741
* 527 735
= 6725 1877
spec 5092 5 5093
refl 6724
law 6728
subst 6726 69 1525 6727 6729
= 1 6725
* 527 1
* 127 70
= 6732 6733
spec 6658 5 6659
spec 6734 741 6735
subst 6731 6724 6715 6736 6729
subst 6717 6724 6718 6730 6737
subst 6717 6718 6704 6723 6738
* 17 773
* 127 1387
= 6741 307
spec 2060 5 2061
refl 6740
law 6744
subst 6742 773 6714 6743 6745
spec 6672 5 6673
subst 6713 6740 6715 6746 6747
subst 6713 6715 6704 6739 6748
= 6571 1463
refl 6569
law 6751
subst 6750 1110 3592 6597 6752
subst 6710 6711 6704 6749 6753
subst 6709 6569 6704 6754 6701
subst 6573 6707 6705 6708 6755
subst 6706 6570 6705 6756 6701
= 6557 2161
= 6556 1
* 741 1525
* 735 1863
= 6761 1
* 5 1110
* 17 746
= 6764 70
refl 6763
law 6766
subst 6765 1110 3592 6597 6767
* 6714 17
* 1509 1
* 17 1401
= 6770 6771
spec 3599 741 3600
spec 6772 17 6773
* 773 17
* 1387 127
= 6776 1895
refl 6775
law 6778
subst 6777 773 6714 6743 6779
= 1 6776
* 1387 1
* 735 70
= 6782 6783
spec 6616 5 6617
spec 6784 17 6785
subst 6781 6775 6760 6786 6779
subst 6762 6775 6769 6780 6787
subst 6762 6769 6763 6774 6788
subst 6762 6763 6704 6768 6789
= 6556 1401
refl 6563
law 6792
subst 6791 69 1525 6727 6793
subst 6759 6760 6704 6790 6794
refl 6564
law 6796
subst 6758 6563 6704 6795 6797
subst 6568 6707 6705 6708 6798
subst 6568 6705 6570 6757 6799
subst 6568 6570 6565 6703 6800
mp 6566 6567 6801
intro 6802
mp 6561 6562 6803
intro 6804
mp 6555 949 6805
intro 6806
gen 6807
mp 431 949 6808
intro 6809
dne 6810
mp 6546 949 6811
intro 6812
gen 6813
mp 434 949 6814
intro 6815
dne 6816
mp 6539 949 6817
intro 6818
gen 6819
mp 484 949 6820
intro 6821
dne 6822
intro 6823
intro 6824
gen 6825
gen 6826
gen 6827
gen 6828
mp 491 6532 6829
intro 6830
spec 4817 1 949
= 461 459
spec 4807 5 949
+ 142 771
= 1 6835
refl 459
law 6837
subst 6836 459 461 949 6838
mp 6833 6834 6839
intro 6840
mp 4809 6832 6841
intro 6842
mp 4819 949 6843
intro 6844
gen 6845
mp 464 949 6846
intro 6847
dne 6848
mp 4812 949 6849
intro 6850
gen 6851
mp 467 949 6852
intro 6853
dne 6854
intro 6855
gen 6856
gen 6857
gen 6858
mp 481 6831 6859
intro 6860
= 2733 6548
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
+ 732 1438
+ 741 1440
= 6869 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
* 732 148
+ 735 6878
= 6879 6548
imp 6880 89
all 6881
imp 6882 89
spec 6875 150 949
* 735 150
+ 741 6885
* 735 25
+ 142 6887
= 6886 6888
spec 6881 25 949
= 6879 1
+ 741 746
+ 6892 751
+ 735 3065
+ 6894 737
= 6895 1
+ 424 1387
+ 6897 751
+ 741 1351
+ 6899 737
= 6900 1
+ 4822 1387
+ 741 737
+ 6903 1351
= 6904 1
+ 2715 1387
+ 424 1353
+ 6907 1351
= 6908 1
+ 1509 142
+ 1877 6910
* 732 150
+ 424 6912
= 1 6913
= 6913 1
+ 1877 1509
+ 142 6916
+ 1879 1526
+ 424 6918
= 6919 1
+ 142 1509
+ 1877 6921
+ 424 1526
+ 1879 6923
+ 1879 1
= 6924 6925
spec 2163 1509 2164
refl 6922
law 6928
subst 6926 6921 6910 6927 6929
+ 424 6925
+ 1879 2161
= 6931 6932
+ 741 8
+ 5 1552
= 6934 6935
all 6936
spec 34 142 949
spec 6937 1877 6938
spec 6933 1509 6939
subst 6920 6922 6911 6930 6940
= 6913 2161
= 6912 1
* 735 42
* 732 3850
= 6945 1
+ 1401 1387
+ 1353 1351
= 6948 1
+ 1877 1387
+ 1879 1351
= 6951 6925
refl 6950
law 6953
subst 6952 1387 1509 1754 6954
= 6948 3153
refl 6947
law 6957
subst 6956 1401 1877 1897 6958
subst 6949 6950 6916 6955 6959
* 732 8
+ 1353 739
= 6961 6962
spec 2155 1 2156
spec 6963 17 6964
subst 6946 6947 6916 6960 6965
= 6912 739
spec 4179 1 4180
refl 6887
law 6969
subst 6967 25 42 6968 6970
subst 6943 6944 6916 6966 6971
refl 6888
law 6973
subst 6942 6887 6916 6972 6974
subst 6915 6917 6911 6941 6975
subst 6914 6888 6911 6976 6974
+ 1877 142
+ 6978 1509
+ 1879 424
+ 6980 1526
= 6981 1
+ 6980 1
= 6983 6932
+ 3587 5
+ 6985 1
+ 3587 8
= 6986 6987
all 6988
spec 23 1877 949
spec 6989 142 6990
spec 6984 1509 6991
subst 6982 6922 6911 6930 6992
+ 6978 1387
+ 6980 1351
= 6995 6983
refl 6994
law 6997
subst 6996 1387 1509 1754 6998
= 6908 3153
= 6907 1
+ 142 1877
spec 2163 1877 2164
= 6907 2161
refl 2715
law 7005
subst 7004 1401 1877 1897 7006
subst 7001 7002 6978 7003 7007
refl 6906
law 7009
subst 7000 2715 6978 7008 7010
subst 6909 6994 6979 6999 7011
subst 6909 6979 6911 6993 7012
subst 6909 6911 6888 6977 7013
= 6904 3153
refl 6902
law 7016
subst 7015 4822 2715 949 7017
subst 6905 6906 6888 7014 7018
+ 6602 1511
= 1 6904
+ 6602 424
+ 7022 1509
+ 3985 741
+ 7024 1526
= 7025 1
+ 6602 1547
+ 3985 1549
+ 3985 1
= 7028 7029
refl 7027
law 7031
subst 7030 1547 1511 1556 7032
+ 7024 1
+ 3985 1552
= 7034 7035
+ 3993 5
+ 7037 1
+ 3993 8
= 7038 7039
all 7040
spec 23 6602 949
spec 7041 424 7042
spec 7036 1509 7043
subst 7026 7027 7020 7033 7044
+ 7022 1387
+ 7024 1351
= 7047 7034
refl 7046
law 7049
subst 7048 1387 1509 1754 7050
= 6903 1
+ 424 6602
spec 1554 6602 1555
= 6903 1552
spec 1752 5 1753
refl 4822
law 7057
subst 7055 751 6602 7056 7058
subst 7052 7053 7022 7054 7059
subst 7015 4822 7022 7060 7017
subst 6905 7046 7023 7051 7061
subst 6905 7023 7020 7045 7062
subst 7021 6902 7020 7063 7017
+ 1511 6602
+ 1799 3985
= 7066 1
+ 1509 7022
+ 1526 7029
+ 3985 1643
= 7069 7070
spec 1659 6602 1660
spec 7071 424 7072
+ 1509 7053
+ 741 3985
+ 1526 7075
= 7076 1643
refl 7074
law 7078
subst 7077 7053 7022 7054 7079
spec 1837 6602 1843
subst 7067 7074 7068 7080 7081
subst 7067 7068 7020 7073 7082
+ 1511 751
+ 1799 737
= 7085 1835
refl 7084
law 7087
subst 7086 751 6602 7056 7088
+ 1 737
= 6900 7090
= 6899 1
= 6899 1552
refl 6897
law 7094
subst 7093 1387 1509 1754 7095
subst 7092 1547 1511 1556 7096
refl 6898
law 7098
subst 7091 6897 1511 7097 7099
subst 6901 7084 7065 7089 7100
subst 6901 7065 7020 7083 7101
subst 6901 7020 6902 7064 7102
subst 6901 6902 6888 7019 7103
= 6895 7090
refl 6893
law 7106
subst 7105 6892 6897 949 7107
subst 6896 6898 6888 7104 7108
+ 6636 741
+ 6602 7110
= 1 6895
+ 7110 6602
* 142 732
+ 7114 735
+ 7115 3985
= 7116 1
+ 6602 741
+ 6636 7118
+ 7114 7029
+ 7114 1
+ 3985 7121
= 7120 7122
* 424 1413
+ 7124 8
+ 7124 1
+ 5 7126
= 7125 7127
all 7128
spec 34 6636 949
spec 7129 6602 7130
spec 7123 741 7131
+ 741 6602
+ 6636 7133
+ 735 3985
+ 7114 7135
= 7136 7121
spec 3810 6602 3811
refl 7134
law 7139
subst 7137 7133 7118 7138 7140
+ 7115 1
+ 7114 1564
= 7142 7143
+ 7124 5
+ 7145 1
= 7146 7125
all 7147
spec 23 6636 949
spec 7148 741 7149
spec 7144 6602 7150
subst 7117 7134 7119 7141 7151
subst 7117 7119 7111 7132 7152
+ 7110 751
+ 7115 737
= 7155 7142
refl 7154
law 7157
subst 7156 751 6602 7056 7158
= 6894 1
+ 741 6636
spec 3810 6636 3811
= 6894 1564
spec 1752 127 1753
refl 6892
law 7165
subst 7163 746 6636 7164 7166
subst 7160 7161 7110 7162 7167
subst 7105 6892 7110 7168 7107
subst 6896 7154 7113 7159 7169
subst 6896 7113 7111 7153 7170
subst 7112 6893 7111 7171 7107
+ 6602 6636
+ 741 7173
+ 3985 7114
+ 735 7175
= 7176 1
+ 6602 7161
+ 735 7114
+ 3985 7179
= 7180 7029
refl 7178
law 7182
subst 7181 7161 7110 7162 7183
+ 735 7029
+ 3985 1564
= 7185 7186
spec 3823 6602 3824
spec 7187 6636 7188
subst 7177 7178 7111 7184 7189
= 6879 1564
= 6878 1
* 735 3850
* 732 3852
= 7194 1
+ 751 746
+ 737 3065
= 7197 1
+ 6602 746
+ 3985 3065
= 7200 7029
refl 7199
law 7202
subst 7201 746 6636 7164 7203
+ 1 3065
= 7197 7205
refl 7196
law 7207
subst 7206 751 6602 7056 7208
subst 7198 7199 7173 7204 7209
* 732 25
+ 737 739
= 7211 7212
spec 2155 5 2156
spec 7213 127 7214
subst 7195 7196 7173 7210 7215
= 6878 739
refl 6885
law 7218
subst 7217 150 3850 3925 7219
subst 7192 7193 7173 7216 7220
refl 6886
law 7222
subst 7191 6885 7173 7221 7223
subst 6891 7174 7111 7190 7224
subst 6891 7111 6893 7172 7225
subst 6891 6893 6888 7109 7226
mp 6889 6890 7227
intro 7228
mp 6883 6884 7229
intro 7230
mp 6877 949 7231
intro 7232
gen 7233
mp 6542 949 7234
intro 7235
dne 7236
mp 6868 949 7237
intro 7238
gen 7239
mp 6545 949 7240
intro 7241
dne 7242
mp 2722 949 7243
intro 7244
gen 7245
mp 431 949 7246
intro 7247
dne 7248
mp 2713 949 7249
intro 7250
gen 7251
mp 434 949 7252
intro 7253
dne 7254
intro 7255
intro 7256
gen 7257
gen 7258
gen 7259
gen 7260
mp 457 6861 7261
intro 7262
+ 127 161
= 460 7264
imp 7265 89
all 7266
imp 7267 89
= 460 161
imp 7269 89
all 7270
imp 7271 89
+ 142 5
= 427 7273
imp 7274 89
all 7275
imp 7276 89
= 427 142
imp 7278 89
all 7279
imp 7280 89
imp 7277 7281
imp 914 7282
= 1088 5
imp 7284 89
all 7285
imp 7286 89
= 1088 18
imp 7288 89
all 7289
imp 7290 89
= 1088 17
imp 7292 89
all 7293
imp 7294 89
imp 7291 7295
imp 7287 7296
all 7297
spec 406 127 949
spec 7298 17 7299
spec 7283 163 7300
= 163 163
spec 7270 5 949
refl 163
law 7304
mp 7302 7303 7305
intro 7306
mp 7272 7301 7307
= 307 408
spec 7266 1 949
= 458 1
= 1 7264
refl 408
law 7313
subst 7312 408 409 949 7314
+ 0 458
= 1 7316
= 7316 1
+ 0 1895
spec 3 1895 949
= 7316 2
= 460 3400
spec 66 127 949
spec 7322 1 7323
refl 409
law 7325
subst 7321 307 1895 7324 7326
subst 7318 7319 1895 7320 7327
subst 7317 409 1895 7328 7326
subst 7311 1895 409 7329 7324
subst 7311 409 408 7315 7330
mp 7309 7310 7331
intro 7332
mp 7268 7308 7333
mp 485 949 7334
intro 7335
gen 7336
mp 412 949 7337
intro 7338
dne 7339
mp 389 949 7340
intro 7341
gen 7342
mp 415 949 7343
intro 7344
dne 7345
intro 7346
gen 7347
gen 7348
mp 423 7263 7349
intro 7350
+ 5 17
= 307 7352
imp 7353 89
all 7354
imp 7355 89
= 460 18
imp 7357 89
all 7358
imp 7359 89
imp 7360 889
imp 910 7361
= 427 17
imp 7363 89
all 7364
imp 7365 89
= 427 18
imp 7367 89
all 7368
imp 7369 89
imp 7370 914
imp 7366 7371
all 7372
spec 401 17 949
spec 7373 1 7374
spec 7362 5 7375
mp 397 7376 949
spec 1955 1 1956
subst 889 8 13 7378 949
mp 7356 7377 7379
intro 7380
intro 7381
gen 7382
gen 7383
gen 7384
mp 407 7351 7385
intro 7386
+ 127 17
= 460 7388
imp 7389 89
all 7390
= 427 127
imp 7392 89
all 7393
imp 7394 89
+ 142 127
+ 7396 1
= 7397 142
imp 7398 89
all 7399
imp 7400 89
spec 102 142 949
subst 7287 0 17 3370 7402
intro 7403
+ 127 142
+ 7405 1
+ 0 142
= 7406 7407
imp 7408 89
all 7409
imp 7410 89
+ 7273 1
= 7412 2422
imp 7413 89
all 7414
imp 7415 89
= 143 0
imp 7417 89
all 7418
imp 7419 89
imp 7416 7420
+ 424 5
+ 7422 1
= 7423 18
imp 7424 89
all 7425
imp 7426 89
imp 7427 4370
all 7428
spec 181 17 949
spec 7429 0 7430
spec 7421 127 7431
= 7397 7407
imp 7433 89
all 7434
imp 7435 89
= 7406 7396
imp 7437 89
all 7438
imp 7439 89
+ 142 424
+ 7441 1
+ 424 142
= 7442 7443
imp 7444 89
all 7445
imp 7446 89
+ 7443 1
= 7448 5
imp 7449 89
all 7450
imp 7451 89
= 7442 5
imp 7453 89
all 7454
imp 7455 89
imp 7452 7456
imp 7447 7457
+ 0 127
+ 424 741
+ 7460 1
= 7461 17
imp 7462 89
all 7463
imp 7464 89
= 7461 5
imp 7466 89
all 7467
imp 7468 89
imp 123 7469
imp 7465 7470
all 7471
+ 17 127
spec 140 7473 949
spec 7472 7388 7474
spec 7458 7459 7475
= 7473 7388
= 7405 1
imp 7478 7456
spec 125 7473 949
spec 7479 7388 7480
= 1 7396
spec 3923 17 3924
refl 7388
law 7484
subst 7482 7388 7473 7483 7485
mp 7477 7481 7486
mp 7440 7476 7487
= 143 7407
imp 7489 89
all 7490
imp 7491 89
= 7448 424
imp 7493 89
all 7494
imp 7495 89
imp 4374 7452
imp 7496 7497
+ 741 424
+ 7499 1
= 7500 17
imp 7501 89
all 7502
imp 7503 89
= 7500 5
imp 7505 89
all 7506
imp 7507 89
imp 123 7508
imp 7504 7509
all 7510
spec 140 7388 949
spec 7511 127 7512
spec 7498 7459 7513
mp 7401 7514 949
= 127 7459
= 142 1
imp 7517 4374
spec 125 127 949
spec 7518 7459 7519
= 1 7407
spec 3 127 949
refl 7459
law 7523
subst 7521 7459 127 7522 7524
mp 7516 7520 7525
mp 7492 7515 7526
mp 7436 7488 7527
mp 7411 7432 7528
mp 2268 2406 7529
mp 300 7404 7530
intro 7531
= 5241 142
imp 7533 89
all 7534
imp 7535 89
= 7397 425
imp 7537 89
all 7538
imp 7539 89
= 7448 1110
imp 7541 89
all 7542
imp 7543 89
+ 1110 1
= 7545 5
imp 7546 89
all 7547
imp 7548 89
imp 7549 7452
imp 7544 7550
spec 7511 460 7512
spec 7551 127 7552
= 7388 460
= 7396 1
imp 7555 7452
spec 125 7388 949
spec 7556 460 7557
= 1 425
refl 460
law 7560
subst 7559 460 7388 949 7561
mp 7554 7558 7562
mp 7540 7553 7563
= 4488 142
imp 7565 89
all 7566
imp 7567 89
= 5241 771
imp 7569 89
all 7570
imp 7571 89
= 7545 770
imp 7573 89
all 7574
imp 7575 89
+ 770 1
= 7577 5
imp 7578 89
all 7579
imp 7580 89
imp 7581 7549
imp 7576 7582
+ 746 1
= 7584 17
imp 7585 89
all 7586
imp 7587 89
= 7584 5
imp 7589 89
all 7590
imp 7591 89
imp 123 7592
imp 7588 7593
all 7594
spec 140 460 949
spec 7595 458 7596
spec 7583 127 7597
= 1552 741
imp 7599 89
all 7600
imp 7601 89
= 7545 773
imp 7603 89
all 7604
imp 7605 89
imp 123 7606
imp 7602 7607
= 1564 735
imp 7609 89
all 7610
imp 7611 89
+ 1387 1
= 7613 751
imp 7614 89
all 7615
imp 7616 89
imp 123 7617
imp 7612 7618
all 7619
= 3820 127
imp 7621 89
all 7622
imp 7623 89
+ 737 1
= 7625 163
imp 7626 89
all 7627
imp 7628 89
imp 123 7629
imp 7624 7630
all 7631
all 7632
spec 172 142 949
spec 7633 142 7634
spec 7620 1 7635
spec 7608 5 7636
spec 107 142 949
mp 2232 7637 7638
mp 219 7639 6047
mp 7572 7598 7640
= 458 127
= 771 1
imp 7643 7581
spec 125 458 949
spec 7644 127 7645
mp 7642 7646 949
mp 7568 7641 7647
mp 7536 7564 7648
mp 7401 7532 7649
mp 7395 949 7650
intro 7651
= 1088 142
imp 7653 89
all 7654
imp 7655 89
spec 7654 1 949
= 1376 7396
+ 1 773
= 7659 3922
= 773 142
imp 7660 7661
+ 1 1387
= 7663 13
= 1387 5
imp 7664 7665
all 7666
spec 46 427 949
spec 7667 127 7668
spec 7662 142 7669
= 2706 1
+ 771 427
+ 770 773
= 7673 1
* 424 25
* 741 150
= 7676 1
= 7676 1088
refl 7675
law 7679
subst 7678 25 5 949 7680
subst 7677 425 7396 949 7681
= 1 7676
* 741 128
+ 770 1088
= 7684 7685
* 735 8
+ 751 1401
= 7687 7688
all 7689
spec 74 424 949
spec 7690 17 7691
spec 7686 1 7692
subst 7683 7675 7672 7693 7680
subst 7674 7675 7396 7682 7694
= 2706 7659
= 1 770
refl 771
law 7698
subst 7697 771 142 949 7699
refl 1376
law 7701
subst 7696 142 771 7700 7702
subst 7671 7672 7396 7695 7703
mp 7658 7670 7704
mp 7392 7657 7705
intro 7706
mp 7656 949 7707
intro 7708
gen 7709
mp 122 949 7710
intro 7711
dne 7712
mp 7395 949 7713
intro 7714
mp 215 7652 7715
intro 7716
dne 7717
mp 7395 949 7718
intro 7719
gen 7720
mp 7391 949 7721
intro 7722
dne 7723
mp 910 949 7724
intro 7725
gen 7726
mp 388 949 7727
intro 7728
dne 7729
intro 7730
intro 7731
gen 7732
gen 7733
gen 7734
mp 402 7387 7735
intro 7736
mp 240 949 1279
mp 359 949 1266
intro 1298
intro 7740
gen 7741
mp 375 7739 7742
intro 7743
mp 378 7738 7744
intro 7745
intro 7746
gen 7747
gen 7748
gen 7749
mp 385 7737 7750
intro 7751
+ 17 51
+ 7753 1
= 7754 1767
imp 7755 89
all 7756
imp 7757 89
= 7412 18
imp 7759 89
all 7760
imp 7761 89
imp 7762 4450
all 7763
spec 181 5 949
spec 7764 1 7765
spec 179 51 7766
= 184 1767
imp 7768 89
all 7769
imp 7770 89
= 7754 183
imp 7772 89
all 7773
imp 7774 89
+ 127 51
+ 7776 1
= 7777 263
imp 7778 89
all 7779
imp 7780 89
= 7777 5
imp 7782 89
all 7783
imp 7784 89
imp 2673 7785
imp 7781 7786
+ 142 51
+ 7788 1
= 7789 17
imp 7790 89
all 7791
imp 7792 89
= 7789 5
imp 7794 89
all 7795
imp 7796 89
imp 123 7797
imp 7793 7798
all 7799
spec 140 1767 949
spec 7800 6 7801
spec 7787 1764 7802
= 1767 6
= 7753 1
imp 7805 7785
spec 125 1767 949
spec 7806 6 7807
= 1 183
= 183 1
spec 1955 51 1956
= 1 7753
+ 17 0
s 7813
= 7814 208
refl 1773
law 7816
subst 7815 1772 5 6511 7817
addS 5 0
law 7819
subst 7805 1773 6 7818 7820
refl 1767
law 7822
subst 7812 1767 6 7821 7823
subst 7810 1767 1593 7811 7824
refl 6
law 7826
subst 7809 6 1593 7825 7827
subst 7805 1593 6 7828 7811
mp 7804 7808 7829
mp 7775 7803 7830
= 7 1767
imp 7832 89
all 7833
imp 7834 89
imp 201 2673
imp 5486 7836
spec 2686 208 2687
spec 7837 1764 7838
mp 188 7839 949
= 208 1764
imp 1763 201
spec 125 208 949
spec 7842 1764 7843
subst 1768 1764 251 1766 1784
subst 1763 251 1764 7845 1786
mp 7841 7844 7846
mp 7835 7840 7847
mp 7771 7831 7848
mp 7758 7767 7849
intro 7850
gen 7851
gen 7852
mp 355 7752 7853
intro 7854
imp 319 89
all 7856
imp 7857 89
imp 5023 89
all 7859
imp 7860 89
spec 7859 1 949
imp 532 5023
imp 599 5049
all 7864
imp 5146 5076
all 7866
all 7867
spec 323 127 949
spec 7868 17 7869
spec 7865 5 7870
spec 7863 1 7871
mp 290 7872 949
mp 319 7862 7873
intro 7874
mp 7861 949 7875
intro 7876
gen 7877
mp 292 949 7878
intro 7879
dne 7880
mp 7858 949 7881
intro 7882
gen 7883
mp 295 6073 7884
intro 7885
dne 7886
mp 350 949 7887
intro 7888
= 5 5
imp 206 7890
+ 59 17
= 7892 17
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 201 7897
imp 7898 89
imp 255 7899
imp 7900 89
imp 7891 7901
imp 7902 89
spec 348 5 949
intro 4289
mp 7891 949 7905
mp 7900 7906 6138
intro 7907
mp 7903 7904 7908
intro 7909
mp 350 949 7910
intro 7911
mp 207 7889 7912
intro 7913
dne 7914
gen 7915
gen 7916
mp 352 7855 7917
intro 7918
mp 302 949 6172
mp 285 949 6166
spec 310 5 949
mp 289 949 5161
intro 7923
dne 7924
mp 287 7922 7925
intro 7926
mp 312 7921 7927
intro 7928
intro 7929
mp 316 7920 7930
intro 7931
intro 7932
gen 7933
gen 7934
gen 7935
gen 7936
mp 324 7919 7937
intro 7938
spec 256 1 949
mp 255 7940 949
imp 4932 89
all 7942
imp 7943 89
imp 4945 89
all 7945
imp 7946 89
subst 326 5 208 949 4289
= 7 183
imp 7949 89
all 7950
imp 7951 89
+ 5502 5
= 7953 142
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7952 7958
imp 7959 89
imp 7960 89
all 7961
spec 280 1 949
spec 279 17 7963
+ 5514 1
= 7965 424
imp 7966 89
imp 4610 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
= 7 560
imp 7976 89
all 7977
imp 7978 89
+ 565 1
= 7980 741
imp 7981 89
imp 7979 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
spec 7988 1 949
= 184 263
imp 7992 89
all 7993
imp 7994 89
imp 7995 7955
imp 7996 89
spec 7970 5 949
mp 7995 949 949
mp 7954 7999 949
intro 8000
mp 7997 7998 8001
intro 8002
mp 7972 7991 8003
intro 8004
mp 7990 949 8005
intro 8006
gen 8007
mp 7956 949 8008
intro 8009
dne 8010
intro 8011
mp 7957 949 949
intro 8013
intro 8014
mp 7959 949 8015
intro 8016
dne 8017
mp 7957 8012 8018
intro 8019
mp 7952 949 949
intro 8021
intro 8022
mp 7959 949 8023
intro 8024
dne 8025
mp 7952 8020 8026
intro 8027
mp 7960 8028 949
mp 7975 949 8029
intro 8030
gen 8031
mp 7962 7964 8032
intro 8033
dne 8034
subst 7947 208 5 7948 8035
mp 7944 949 8036
intro 8037
gen 8038
mp 211 7941 8039
intro 8040
dne 8041
intro 8042
gen 8043
gen 8044
mp 299 7939 8045
intro 8046
= 269 183
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 267 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 279 8057
all 8058
= 7953 0
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 7952 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
ind 279
+ 58 0
= 8071 0
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 261 8076
imp 8077 89
spec 8067 0 949
spec 261 1 949
mp 261 949 8080
* 208 0
+ 8082 0
= 8083 0
spec 8073 0 949
* 6 0
+ 8086 0
= 8087 1
mul0 208
law 8089
add0 8082
law 8091
subst 8088 8082 0 8090 8092
mp 8084 8085 8093
intro 8094
mp 8075 8081 8095
intro 8096
mp 8078 8079 8097
intro 8098
mp 8069 8070 8099
+ 568 5
= 8101 263
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 4610 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
mp 273 949 949
intro 8112
intro 8113
mp 275 949 8114
intro 8115
dne 8116
* 560 1
+ 8118 5
= 8119 558
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 7979 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
= 6 263
imp 8130 89
s 183
+ 8132 1
= 8133 558
imp 8134 89
all 8135
imp 8136 89
+ 568 183
= 8138 263
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
spec 8127 6 949
= 184 558
imp 8147 89
all 8148
imp 8149 89
imp 7810 89
s 263
+ 8152 1
= 8153 5
imp 8154 89
all 8155
imp 8156 89
imp 8151 8157
imp 2673 8158
spec 225 6 949
spec 8159 263 8160
mp 8150 8161 949
mp 8131 8162 949
mp 8137 949 8163
+ 268 6
= 8165 183
spec 8140 1 949
+ 565 183
= 8168 1
s 269
+ 565 17
s 8171
= 8172 208
refl 8170
law 8174
subst 8173 269 17 949 8175
addS 268 5
law 8177
subst 8169 8170 183 8176 8178
mp 8166 8167 8179
intro 8180
mp 8142 8164 8181
intro 8182
mp 8145 8146 8183
intro 8184
mp 8129 949 8185
intro 8186
+ 568 0
= 8188 263
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 5433 8193
imp 8194 89
spec 8127 0 949
spec 261 127 949
mp 5433 949 8197
* 263 208
+ 8199 0
= 8200 183
spec 8190 208 949
+ 5930 0
= 8203 1
+ 268 263
= 5773 1
+ 64 1
+ 64 183
= 8207 8208
= 1 558
subst 7809 6 263 949 7827
refl 263
law 8212
subst 8210 263 6 8211 8213
+ 58 6
refl 8215
law 8216
subst 8209 6 263 8214 8217
subst 8206 8165 183 8179 8218
mulS 263 1
law 8220
add0 8199
law 8222
subst 8204 8199 8205 8221 8223
subst 8204 8205 183 8219 8224
mp 8201 8202 8225
intro 8226
mp 8192 8198 8227
intro 8228
mp 8195 8196 8229
intro 8230
mp 8129 949 8231
intro 8232
mp 8131 8187 8233
intro 8234
dne 8235
mp 8129 949 8236
intro 8237
gen 8238
mp 272 8117 8239
intro 8240
dne 8241
intro 8242
mp 267 949 949
intro 8244
intro 8245
mp 275 949 8246
intro 8247
dne 8248
mp 267 8243 8249
mp 8111 949 8250
intro 8251
gen 8252
mp 278 949 8253
intro 8254
dne 8255
intro 8256
gen 8257
mp 8059 8100 8258
gen 8259
mp 281 8047 8260
intro 8261
gen 6162
mp 262 8262 8263
intro 8264
spec 213 1 949
mp 207 8266 6136
intro 8267
gen 8268
mp 257 8265 8269
intro 8270
spec 102 1 949
mp 102 949 8272
spec 92 1 949
mp 92 949 8274
intro 949
intro 8276
gen 8277
mp 243 8275 8278
intro 8279
mp 246 8273 8280
intro 8281
gen 8282
mp 250 8271 8283
intro 8284
spec 229 1 949
spec 228 0 8286
mp 234 8287 949
mp 112 8288 4389
intro 8289
gen 8290
mp 236 8285 8291
intro 8292
= 184 17
imp 8294 89
all 8295
imp 8296 89
spec 196 5 949
spec 2686 1 2687
spec 4620 5 8299
imp 602 2673
imp 136 8301
spec 225 5 949
spec 8302 1 8303
mp 123 8304 949
mp 202 8305 949
mp 201 8300 8306
mp 219 8307 949
mp 8297 8298 8308
intro 8309
dne 8310
intro 8311
intro 8312
gen 8313
gen 8314
mp 230 8293 8315
intro 8316
mp 207 8266 949
= 559 127
imp 8319 89
all 8320
imp 8321 89
spec 8320 1 949
+ 558 5
= 8324 1
= 1 148
refl 150
law 8327
subst 8326 150 17 949 8328
subst 301 17 150 8329 2409
= 8324 143
+ 51 4178
+ 127 208
+ 142 6
= 1 8334
= 8334 1
+ 127 251
+ 142 1593
= 8338 1
+ 51 128
+ 51 7273
= 8341 251
spec 3923 1 3924
refl 8340
law 8344
subst 8342 128 4178 8343 8345
+ 142 251
+ 51 143
= 8347 8348
+ 424 8
+ 5 2161
= 8350 8351
all 8352
spec 34 127 949
spec 8353 51 8354
spec 8349 1 8355
subst 8339 8340 8332 8346 8356
= 8334 143
refl 8333
law 8359
subst 8358 208 251 1786 8360
subst 8336 8337 8332 8357 8361
subst 8335 8333 8332 8362 8360
+ 51 127
+ 8364 1
+ 51 142
+ 8366 5
= 8367 1
+ 8366 1
= 8369 8348
+ 1593 1
+ 51 8
= 8371 8372
all 8373
spec 23 51 949
spec 8374 127 8375
spec 8370 1 8376
subst 8368 8340 8332 8346 8377
= 8324 13
= 558 1
spec 3923 51 3924
= 1 7788
= 7788 1
s 4974
+ 142 0
s 8385
= 8386 208
refl 8384
law 8388
subst 8387 4974 127 4976 8389
addS 127 0
law 8391
subst 8383 8384 263 8390 8392
refl 7776
law 8394
subst 8382 7776 263 8393 8395
subst 8380 7776 8364 8381 8396
refl 580
law 8398
subst 8379 263 8364 8397 8399
subst 8325 8365 8332 8378 8400
subst 8325 8332 8333 8363 8401
subst 8331 208 5 7948 8402
subst 8325 150 17 8330 8403
mp 4615 8323 8404
intro 8405
mp 8322 949 8406
intro 8407
gen 8408
mp 211 8318 8409
intro 8410
dne 8411
mp 4618 949 8412
intro 8413
= 127 128
= 1 4974
add0 17
law 8417
refl 7813
law 8419
subst 8416 7813 17 8418 8420
subst 8415 0 1 4309 8421
subst 5228 25 5 949 8422
mp 37 949 8423
intro 8424
dne 8425
mp 4618 949 8426
intro 8427
mp 207 8414 8428
intro 8429
dne 8430
mp 4618 949 8431
intro 8432
gen 8433
mp 122 949 8434
intro 8435
dne 8436
intro 8437
intro 8438
gen 8439
gen 8440
mp 226 8317 8441
intro 8442
imp 201 89
= 8 183
imp 8445 89
all 8446
imp 8447 89
imp 8444 8448
all 8449
imp 221 8450
all 8451
imp 112 89
imp 8453 234
all 8454
ind 221
mp 112 949 4389
intro 8457
dne 8458
intro 8459
gen 8460
mp 8455 8456 8461
= 8 558
imp 8463 89
all 8464
imp 8465 89
spec 190 1 949
spec 189 17 8467
imp 4364 89
imp 8469 4597
spec 8470 1 949
imp 4364 5457
spec 190 17 949
spec 8472 1 8473
mp 136 8474 949
subst 2683 208 5 7948 8475
mp 4618 949 8476
intro 8477
mp 6043 8471 8478
mp 4269 8468 8479
subst 8466 208 5 7948 8480
mp 4531 949 8481
intro 8482
gen 8483
mp 211 8318 8484
intro 8485
dne 8486
mp 8448 949 8487
intro 8488
= 8 263
imp 8490 89
all 8491
imp 8492 89
spec 112 6 949
subst 8493 0 1 4309 8494
mp 8448 949 8495
intro 8496
mp 207 8489 8497
intro 8498
dne 8499
intro 8500
gen 8501
intro 8502
gen 8503
mp 8452 8462 8504
mp 222 8443 8505
intro 8506
= 208 0
imp 8508 89
= 6 208
imp 8510 89
all 8511
imp 8512 89
imp 8509 8513
imp 213 8514
all 8515
imp 6114 89
= 0 208
imp 8518 89
all 8519
imp 8520 89
imp 8517 8521
ind 213
mp 6114 949 3355
intro 8524
dne 8525
intro 8526
mp 8522 8523 8527
= 208 208
spec 8511 1 949
refl 208
law 8531
mp 8529 8530 8532
intro 8533
intro 8534
intro 8535
gen 8536
mp 8516 8528 8537
mp 214 8507 8538
intro 8539
mp 201 8300 949
spec 125 1 949
spec 124 5 8542
subst 326 5 1 949 4289
mp 848 8543 8544
mp 219 8541 8545
mp 8297 8298 8546
intro 8547
intro 8548
gen 8549
gen 8550
mp 205 8540 8551
intro 8552
nz 1
law 8554
+ 5 208
= 8556 1772
+ 1 6
= 8558 1770
= 6 0
imp 8559 8560
+ 1 183
= 8562 13
= 183 5
imp 8563 8564
all 8565
spec 46 208 949
spec 8566 0 8567
spec 8561 5 8568
+ 17 6
= 8570 1
+ 183 5
= 8572 1
= 1 7813
refl 1772
law 8575
subst 8574 1772 5 6511 8576
subst 8573 5 1772 8577 949
+ 51 13
= 1 8572
+ 51 17
+ 8581 5
= 8582 1
+ 51 18
= 8584 251
refl 8372
law 8586
subst 8585 8 13 7378 8587
+ 8581 1
+ 51 25
= 8589 8590
spec 8374 5 8375
spec 8591 1 8592
subst 8583 8372 8579 8588 8593
= 8572 13
refl 7
law 8596
subst 8595 6 1593 7825 8597
subst 8573 8371 8579 8594 8598
subst 8580 7 8579 8599 8597
+ 5 251
+ 17 1593
= 8602 1
+ 17 251
= 8604 8590
spec 1619 51 1620
spec 8605 1 8606
subst 8603 8372 8579 8588 8607
= 8570 25
refl 8556
law 8610
subst 8609 208 251 1786 8611
subst 8571 8601 8579 8608 8612
subst 8571 8579 7 8600 8613
subst 8571 7 1772 8578 8614
mp 8557 8569 8615
mp 8508 8555 8616
mp 89 949 8617
intro 8618
gen 8619
mp 194 949 8620
intro 8621
dne 8622
intro 8623
gen 8624
mp 197 8553 8625
intro 8626
spec 5484 1 949
+ 263 5
= 8629 208
= 1 150
refl 25
law 8632
subst 8631 25 5 949 8633
subst 326 5 25 8634 4289
= 8629 1
+ 51 42
s 25
s 150
= 1 8639
= 8639 1
+ 42 51
+ 3850 51
= 8643 1
+ 1 8581
= 8601 8372
spec 34 1 949
spec 33 51 8647
spec 8646 17 8648
+ 1 7753
+ 5 7776
= 8651 8
spec 4179 51 4180
refl 8650
law 8654
subst 8652 7753 8581 8653 8655
+ 3850 1
= 8657 1617
spec 23 1 949
spec 22 17 8659
spec 8658 51 8660
subst 8644 8650 8645 8656 8661
subst 8644 8645 8637 8649 8662
s 42
= 1 8643
+ 42 0
s 8666
+ 3850 0
s 8668
= 8669 208
add0 42
law 8671
refl 8667
law 8673
subst 8670 8666 42 8672 8674
addS 42 0
law 8676
subst 8644 8667 8664 8675 8677
refl 8642
law 8679
subst 8665 8642 8664 8678 8680
= 8639 208
refl 8638
law 8683
subst 8682 25 42 6968 8684
subst 8641 8664 8642 8681 8685
subst 8641 8642 8637 8663 8686
subst 8640 8638 8637 8687 8684
+ 8364 5
= 8689 1
+ 51 150
= 8691 251
refl 8590
law 8693
subst 8692 25 42 6968 8694
= 8365 8340
spec 8374 17 8375
spec 8696 1 8697
subst 8690 8590 8637 8695 8698
= 8629 13
= 263 1
= 1 7776
= 7776 1
= 8384 208
refl 7814
law 8705
subst 8704 7813 17 8418 8706
addS 17 0
law 8708
subst 8703 7814 183 8707 8709
refl 7753
law 8711
subst 8702 7753 183 8710 8712
subst 8701 7753 8581 8653 8713
refl 184
law 8715
subst 8700 183 8581 8714 8716
subst 8636 8589 8637 8699 8717
subst 8636 8637 8638 8688 8718
subst 8630 25 5 8635 8719
mp 185 8628 8720
intro 8721
mp 5486 949 8722
intro 8723
gen 8724
mp 122 949 8725
intro 8726
dne 8727
intro 8728
gen 8729
gen 8730
mp 191 8627 8731
intro 8732
spec 145 1 949
+ 128 5
= 8735 18
= 7412 128
= 7273 127
imp 8737 8738
+ 424 17
+ 8740 1
= 8741 8
= 8740 5
imp 8742 8743
all 8744
spec 40 128 949
spec 8745 17 8746
spec 8739 5 8747
+ 7273 17
= 8749 1
+ 1 3850
+ 148 5
= 1 8752
= 8752 1
+ 3852 5
= 8755 1
+ 5 4178
spec 1619 1 1620
spec 32 127 8758
+ 17 7273
= 8760 25
refl 1617
law 8762
subst 8761 128 4178 8343 8763
+ 3852 1
+ 17 143
= 8765 8766
spec 1671 127 1672
spec 8767 1 8768
subst 8756 1617 8757 8764 8769
subst 8756 8757 8751 8759 8770
= 8752 13
refl 174
law 8773
subst 8772 150 3850 3925 8774
subst 8754 8657 8751 8771 8775
subst 8753 174 8751 8776 8774
+ 4178 5
+ 5 142
+ 8779 17
= 8780 1
+ 1 150
+ 5 148
= 8783 8
refl 8782
law 8785
subst 8784 150 3850 3925 8786
+ 8779 1
+ 5 143
= 8788 8789
spec 22 127 8659
spec 8790 5 8791
subst 8781 8782 8751 8787 8792
= 8749 42
refl 8735
law 8795
subst 8794 128 4178 8343 8796
subst 8750 8778 8751 8793 8797
subst 8750 8751 174 8777 8798
subst 8750 174 18 949 8799
mp 8736 8748 8800
mp 129 8734 8801
intro 8802
mp 147 949 8803
intro 8804
gen 8805
mp 177 949 8806
intro 8807
dne 8808
intro 8809
gen 8810
gen 8811
gen 8812
mp 182 8733 8813
intro 8814
+ 748 1
= 8816 161
imp 8817 89
all 8818
imp 8819 89
+ 3089 1
= 8821 748
imp 8822 89
all 8823
imp 8824 89
+ 1466 460
+ 748 8826
= 8827 161
spec 8823 8826 949
+ 1452 64
+ 3089 8830
= 8831 1895
+ 741 17
= 1 8833
refl 7422
law 8835
subst 8834 7422 142 949 8836
subst 2897 142 7422 8837 5611
* 8833 5
+ 1452 8839
+ 3089 8840
* 8833 1
= 8841 8842
= 1 7273
refl 128
law 8845
subst 8844 128 17 949 8846
subst 301 17 128 8847 2409
= 8841 1
+ 1466 3691
+ 3649 8850
+ 64 8851
* 7422 128
* 8833 7273
= 1 8854
= 8854 1
+ 5 424
* 8857 4178
+ 17 741
* 8859 8779
= 8860 1
+ 64 1466
+ 3649 3691
+ 8862 8863
+ 1525 1452
+ 6714 3694
+ 8865 8866
= 8867 1
+ 1466 8863
+ 64 8869
+ 1452 8866
+ 1525 8871
= 8872 1537
+ 6714 1
+ 1452 8874
+ 1452 1
+ 6714 8876
= 8875 8877
+ 3691 8
+ 3691 1
+ 5 8880
= 8879 8881
all 8882
spec 34 1466 949
spec 8883 3649 8884
spec 8878 3691 8885
refl 8870
law 8887
subst 8873 8869 8851 8886 8888
+ 8865 1
+ 1525 8876
= 8890 8891
spec 1868 1466 1869
spec 8892 8863 8893
subst 8868 8870 8852 8889 8894
* 5 4178
* 424 4178
+ 8896 8897
* 17 8779
* 741 8779
+ 8899 8900
= 8901 1
+ 8862 8897
+ 8865 8900
= 8904 8890
= 8900 1
+ 427 748
+ 773 3089
= 8908 1
+ 3649 748
+ 6714 3089
= 8911 8874
refl 8910
law 8913
subst 8912 748 3691 3767 8914
+ 1 3089
= 8908 8916
spec 3608 1 3609
refl 8907
law 8919
subst 8917 427 3649 8918 8920
subst 8909 8910 8863 8915 8921
* 741 8
+ 773 1088
= 8923 8924
spec 7690 1 7691
spec 8925 127 8926
subst 8906 8907 8863 8922 8927
refl 8903
law 8929
subst 8905 8897 8863 8928 8930
+ 1 8900
= 8901 8932
= 8899 1
+ 59 1466
+ 69 1452
+ 1 1452
= 8936 8937
= 70 1463
spec 66 5 949
spec 8939 1 8940
refl 8935
law 8942
subst 8938 59 64 8941 8943
* 127 8
+ 163 307
= 8945 8946
all 8947
spec 74 5 949
spec 8948 1 8949
spec 72 127 8950
subst 8934 8935 8862 8944 8951
refl 8898
law 8953
subst 8933 8896 8862 8952 8954
subst 8902 8903 8864 8931 8955
* 8859 1
+ 70 1088
= 8957 8958
* 150 1
+ 307 59
= 8960 8961
all 8962
spec 80 5 949
spec 8963 424 8964
spec 8959 4178 8965
subst 8861 8898 8864 8956 8966
subst 8861 8864 8852 8895 8967
* 8857 128
* 8859 7273
= 8970 8957
refl 8969
law 8972
subst 8971 128 4178 8343 8973
* 1 7273
= 8854 8975
spec 1554 5 1555
refl 8853
law 8978
subst 8976 7422 8857 8977 8979
subst 8856 8969 8858 8974 8980
subst 8856 8858 8852 8968 8981
subst 8855 8853 8852 8982 8979
+ 3649 1466
+ 64 8984
+ 3691 8985
+ 6714 1452
+ 1525 8987
+ 3694 8988
= 8989 1
+ 3691 8984
+ 64 8991
+ 3694 8987
+ 1525 8993
= 8994 1537
= 8993 1
+ 3691 1466
+ 3649 8997
+ 3694 1452
+ 6714 8999
= 9000 8874
+ 3694 1
+ 1 3694
= 9002 9003
spec 15 3691 949
spec 9004 1466 9005
refl 8998
law 9007
subst 9001 8997 8850 9006 9008
+ 3694 8874
+ 6714 9002
= 9010 9011
* 424 735
+ 9013 8
+ 9013 1
+ 5 9015
= 9014 9016
all 9017
spec 34 3691 949
spec 9018 3649 9019
spec 9012 1466 9020
subst 8996 8998 8851 9009 9021
refl 8992
law 9023
subst 8995 8991 8851 9022 9024
+ 3694 1537
+ 1525 9002
= 9026 9027
spec 9018 64 9019
spec 9028 8984 9029
subst 8990 8992 8852 9025 9030
* 7422 1
+ 1466 9032
+ 3691 9033
+ 3694 8840
= 9035 9002
= 8840 1
+ 64 3649
+ 1466 9038
+ 1525 6714
+ 1452 9040
= 9041 1
+ 1466 3649
+ 64 9043
+ 1452 6714
+ 1525 9045
= 9046 1537
= 8876 8937
spec 15 1466 949
spec 9048 3649 9049
refl 9044
law 9051
subst 9047 9043 8984 9050 9052
+ 1452 1537
= 9054 8891
spec 8883 64 8884
spec 9055 3649 9056
subst 9042 9044 8985 9053 9057
= 8840 8876
= 8839 1
* 8857 1
* 8859 5
= 9062 1
+ 59 427
+ 69 773
= 9065 1
+ 64 427
+ 1525 773
= 9068 1537
refl 9067
law 9070
subst 9069 427 3649 8918 9071
= 9065 7659
refl 9064
law 9074
subst 9073 59 64 8941 9075
subst 9066 9067 9038 9072 9076
spec 8959 1 8965
subst 9063 9064 9038 9077 9078
= 8839 64
refl 9032
law 9081
subst 9080 7422 8857 8977 9082
subst 9060 9061 9038 9079 9083
refl 9033
law 9085
subst 9059 9032 9038 9084 9086
subst 9037 9039 8985 9058 9087
refl 9034
law 9089
subst 9036 9033 8985 9088 9090
+ 1 8840
= 8841 9092
+ 748 9033
refl 9094
law 9095
subst 9093 748 3691 3767 9096
subst 8849 9034 8986 9091 9097
subst 8849 8986 8852 9031 9098
subst 8849 8852 8853 8983 9099
subst 8843 128 17 8848 9100
subst 8832 7422 142 8838 9101
mp 8828 8829 9102
intro 9103
mp 8825 949 9104
intro 9105
gen 9106
mp 131 949 9107
intro 9108
dne 9109
mp 8820 949 9110
intro 9111
gen 9112
mp 146 949 9113
intro 9114
dne 9115
intro 9116
intro 9117
gen 9118
gen 9119
gen 9120
gen 9121
mp 173 8815 9122
intro 9123
+ 424 127
+ 9125 1
= 9126 148
imp 9127 89
all 9128
imp 9129 89
+ 741 142
+ 9131 1
= 9132 9125
imp 9133 89
all 9134
imp 9135 89
+ 9125 8
= 9137 148
spec 9134 8 949
+ 9131 18
= 9140 4178
+ 8833 1
= 9140 9142
= 9140 1
+ 127 424
+ 5 9145
+ 1 9146
+ 7422 128
+ 8833 7273
= 1 9149
= 9149 1
+ 8857 4178
+ 8859 8779
= 9153 1
+ 1 9145
+ 5 9155
spec 32 9145 8758
+ 424 4178
+ 5 9158
+ 741 8779
+ 17 9160
= 9161 25
= 9160 1
+ 1 9125
+ 5 9131
= 9165 8
spec 1554 127 1555
refl 9164
law 9168
subst 9166 9125 9145 9167 9169
spec 1567 1 1568
spec 6936 127 9171
subst 9163 9164 9155 9170 9172
refl 9159
law 9174
subst 9162 9158 9155 9173 9175
+ 8859 1
= 9177 1561
spec 1671 424 1672
spec 9178 4178 9179
subst 9154 9159 9156 9176 9180
subst 9154 9156 9147 9157 9181
+ 8857 128
+ 8859 7273
= 9184 9177
refl 9183
law 9186
subst 9185 128 4178 8343 9187
+ 1 7273
= 9149 9189
refl 9148
law 9191
subst 9190 7422 8857 8977 9192
subst 9151 9183 9152 9188 9193
subst 9151 9152 9147 9182 9194
subst 9150 9148 9147 9195 9192
+ 9145 13
+ 142 741
+ 9198 7352
= 9199 1
+ 1 8857
+ 127 9201
+ 5 8859
+ 142 9203
= 9204 1
+ 127 8857
+ 1 9206
+ 142 8859
+ 5 9208
= 9209 8
+ 142 25
= 9211 8766
spec 8353 5 8354
spec 9212 424 9213
refl 9207
law 9215
subst 9210 9206 9146 9214 9216
+ 142 8
= 9218 8789
spec 8353 1 8354
spec 9219 8857 9220
subst 9205 9207 9147 9217 9221
+ 424 13
+ 127 9223
+ 741 7352
+ 142 9225
= 9226 143
= 9225 1
+ 1 7422
+ 5 8833
= 9230 8
refl 9229
law 9232
subst 9231 7422 8857 8977 9233
spec 6936 5 9171
subst 9228 9229 9201 9234 9235
refl 9224
law 9237
subst 9227 9223 9201 9236 9238
+ 9198 1
+ 142 1552
= 9240 9241
= 7423 8350
all 9243
spec 23 127 949
spec 9244 424 9245
spec 9242 13 9246
subst 9200 9224 9202 9239 9247
subst 9200 9202 9147 9222 9248
+ 9145 8
+ 9198 18
= 9251 9240
refl 9250
law 9253
subst 9252 8 13 7378 9254
+ 1 18
= 9140 9256
refl 9137
law 9258
subst 9257 9125 9145 9167 9259
subst 9144 9250 9197 9255 9260
subst 9144 9197 9147 9249 9261
subst 9144 9147 9148 9196 9262
subst 9143 128 17 8848 9263
subst 9141 7422 142 8838 9264
mp 9138 9139 9265
intro 9266
mp 9136 949 9267
intro 9268
gen 9269
mp 131 949 9270
intro 9271
dne 9272
mp 9130 949 9273
intro 9274
gen 9275
mp 146 949 9276
intro 9277
dne 9278
intro 9279
intro 9280
gen 9281
gen 9282
gen 9283
gen 9284
mp 160 9124 9285
intro 9286
= 9218 17
spec 4485 8 949
+ 424 18
= 9290 1
= 9290 13
= 1 8740
refl 7273
law 9294
subst 9293 7273 127 949 9295
refl 127
law 9297
subst 1170 127 7273 9296 9298
+ 1 8779
+ 8740 5
= 1 9301
= 9301 1
+ 17 424
+ 9304 5
= 9305 1
+ 5 3922
spec 32 142 8758
+ 17 7422
= 9309 25
spec 2163 1 2164
refl 8789
law 9312
subst 9310 143 3922 9311 9313
+ 9304 1
+ 17 2161
= 9315 9316
spec 1671 142 1672
spec 9317 1 9318
subst 9306 8789 9307 9314 9319
subst 9306 9307 9300 9308 9320
= 9301 13
spec 2163 5 2164
refl 7412
law 9324
subst 9322 7273 8779 9323 9325
subst 9303 8788 9300 9321 9326
subst 9302 7412 9300 9327 9325
+ 142 13
+ 424 7352
= 9330 1
+ 5 8740
= 9332 8
refl 9189
law 9334
subst 9333 7273 8779 9323 9335
spec 6937 1 6938
spec 8352 5 9337
subst 9331 9189 9300 9336 9338
= 9290 2161
refl 9218
law 9341
subst 9340 8 13 7378 9342
subst 9291 9329 9300 9339 9343
subst 9291 9300 7412 9328 9344
subst 9292 7273 127 9299 9345
subst 9291 128 17 8848 9346
mp 9288 9289 9347
intro 9348
mp 4487 949 9349
intro 9350
gen 9351
mp 131 949 9352
intro 9353
dne 9354
mp 4450 949 9355
intro 9356
gen 9357
mp 131 949 9358
intro 9359
dne 9360
intro 9361
intro 9362
gen 9363
gen 9364
gen 9365
mp 141 9287 9366
intro 9367
= 1772 1
spec 121 0 949
= 7813 1
subst 9371 5 1 949 6511
mp 9369 9370 9372
intro 9373
intro 9374
gen 9375
gen 9376
mp 126 9368 9377
intro 9378
= 1764 208
spec 115 51 949
= 1 6
subst 9382 208 251 1786 8532
subst 1769 251 208 9383 1766
mp 9380 9381 9384
intro 9385
gen 9386
mp 118 9379 9387
intro 9388
spec 110 1 949
mp 3 9390 5176
intro 9391
gen 9392
mp 113 9389 9393
intro 9394
= 1770 1
spec 105 0 949
mp 9396 9397 1776
intro 9398
gen 9399
mp 108 9395 9400
intro 9401
* 1 0
= 9403 0
spec 100 0 949
mul0 1
law 9406
mp 9404 9405 9407
intro 9408
gen 9409
mp 103 9402 9410
intro 9411
spec 95 1 949
spec 56 1 949
mp 56 9413 9414
intro 9415
gen 9416
mp 98 9412 9417
intro 9418
spec 90 51 949
spec 53 1 949
mp 53 9420 9421
intro 9422
gen 9423
mp 93 9419 9424
intro 9425
* 69 208
* 5 208
* 17 9428
= 9427 9429
imp 84 9430
all 9431
* 59 0
* 5 9403
= 9433 9434
ind 84
* 69 0
= 9437 1
= 2312 70
= 1 2315
refl 9403
law 9441
subst 9440 9403 0 9407 9442
refl 2315
law 9444
subst 9439 0 9403 9443 9445
= 1 2312
subst 9447 2315 0 2433 9445
subst 3346 2315 9434 9446 9448
mul0 59
law 9450
subst 9438 0 9434 9449 9451
mp 9435 9436 9452
* 527 6
= 9454 1
+ 82 69
* 527 5
+ 9457 527
= 9458 1
+ 83 69
* 127 69
+ 9461 527
= 9462 1
+ 59 5
* 17 9464
+ 69 17
* 127 9466
= 9467 307
* 17 6
= 1 9469
mulS 5 1
law 9471
refl 9428
law 9473
subst 9470 9428 9464 9472 9474
refl 9465
law 9476
subst 9468 9464 9428 9475 9477
= 1 9467
* 127 286
+ 9461 307
= 9480 9481
* 142 8
+ 458 460
= 9483 9484
all 9485
spec 74 17 949
spec 9486 59 9487
spec 9482 5 9488
subst 9479 9465 9460 9489 9477
subst 9463 9465 9429 9478 9490
+ 1 527
= 9458 9492
refl 9456
law 9494
subst 9493 82 83 949 9495
subst 9459 9460 9429 9491 9496
mulS 69 1
law 9498
subst 9455 9456 9429 9497 9499
intro 9500
gen 9501
mp 9432 9453 9502
gen 9503
gen 9504
mp 87 9426 9505
intro 9506
* 7388 5
= 9508 1
* 1 18
* 5 7388
= 9511 1
+ 1463 64
+ 1466 1525
= 9514 1
+ 70 64
+ 163 1525
= 9517 4344
spec 66 1 949
spec 65 5 9519
refl 9516
law 9521
subst 9518 64 59 9520 9522
= 9514 1960
spec 65 17 9519
refl 9513
law 9526
subst 9524 1463 70 9525 9527
subst 9515 9516 77 9523 9528
* 5 128
+ 1466 59
= 9530 9531
spec 73 17 1690
spec 9532 5 9533
subst 9512 9513 77 9529 9534
* 7388 1
* 1 7388
= 9536 9537
spec 66 18 949
spec 9538 1 9539
subst 9509 9510 77 9535 9540
gen 9541
gen 9542
gen 9543
mp 81 9507 9544
intro 9545
* 17 8556
* 17 208
+ 69 9548
= 9547 9549
imp 72 9550
all 9551
* 5 1770
+ 59 2315
= 9553 9554
ind 72
* 17 1772
= 9557 1
= 69 1
+ 59 0
+ 69 0
= 9561 286
refl 9560
law 9563
subst 9562 0 2315 9448 9564
= 1 9561
add0 59
law 9567
subst 9566 9560 59 9568 9564
subst 9559 9560 9554 9565 9569
= 9557 70
refl 9553
law 9572
subst 9571 1770 1 1776 9573
subst 9558 59 9554 9570 9574
mp 9555 9556 9575
* 127 8570
= 9577 1
* 17 9
s 18
* 127 9580
= 9581 1
+ 68 17
* 127 18
+ 9584 127
= 9585 1
+ 71 17
+ 527 163
+ 9588 127
= 9589 1
+ 70 17
+ 69 9591
+ 163 127
+ 527 9593
= 9594 528
* 127 6
= 1 9596
mulS 17 1
law 9598
refl 9548
law 9600
subst 9597 9548 9591 9599 9601
refl 9592
law 9603
subst 9595 9591 9548 9602 9604
+ 9588 1
+ 527 4344
= 9606 9607
+ 5231 1
+ 585 8
= 9609 9610
all 9611
spec 23 69 949
spec 9612 70 9613
spec 9608 17 9614
subst 9590 9592 9549 9605 9615
= 9585 4178
refl 9583
law 9618
subst 9617 68 71 949 9619
subst 9586 9587 9549 9616 9620
mulS 17 8
law 9622
subst 9582 9583 9549 9621 9623
= 9577 307
addS 5 1
law 9626
refl 9547
law 9628
subst 9625 8556 9 9627 9629
subst 9578 9579 9549 9624 9630
intro 9631
gen 9632
mp 9552 9576 9633
gen 9634
gen 9635
mp 75 9546 9636
intro 9637
= 9428 1907
imp 65 9639
all 9640
= 9403 48
ind 65
= 2315 1
subst 4329 48 0 4327 4331
subst 9644 0 48 9645 9407
mp 9642 9643 9646
= 9469 1
= 9466 1
= 1 1504
spec 62 1 949
spec 61 5 9651
subst 9650 1907 1933 9652 1970
= 9466 42
refl 9464
law 9655
subst 9654 59 64 949 9656
subst 9649 1933 1907 9653 9657
subst 9648 9464 1907 9658 9472
intro 9659
gen 9660
mp 9641 9647 9661
gen 9662
mp 67 9638 9663
intro 9664
* 6 208
+ 9428 208
= 9666 9667
imp 61 9668
all 9669
+ 9403 0
= 8082 9671
ind 61
= 8086 1
+ 2315 0
= 1 9675
add0 9403
law 9677
refl 9671
law 9679
subst 9676 9671 9403 9678 9680
subst 3346 9403 9671 9681 9443
subst 9674 0 9671 9682 8090
mp 9672 9673 9683
* 183 6
= 9685 1
+ 5499 183
= 9687 1
+ 60 6
+ 69 5
+ 9690 183
= 9691 1
+ 60 5
s 9693
+ 9690 17
s 9695
= 9696 1
+ 9464 1
s 9698
+ 9466 5
s 9700
= 9701 1
+ 9464 208
+ 9466 6
= 9704 8558
refl 9703
law 9706
subst 9705 9464 9428 9475 9707
= 1 9704
addS 9464 1
law 9710
subst 9709 9703 9699 9711 9707
subst 9702 9703 9667 9708 9712
= 9696 208
+ 9690 1
+ 286 5
= 9715 9716
+ 5167 1
+ 528 5
= 9718 9719
all 9720
spec 29 59 949
spec 9721 1 9722
spec 9717 5 9723
refl 9694
law 9725
subst 9714 9693 9698 9724 9726
subst 9697 9699 9667 9713 9727
addS 60 5
law 9729
subst 9692 9694 9667 9728 9730
= 9687 8562
subst 9732 58 60 949 8217
subst 9688 9689 9667 9731 9733
mulS 6 1
law 9735
subst 9686 8215 9667 9734 9736
intro 9737
gen 9738
mp 9670 9684 9739
gen 9740
mp 63 9665 9741
intro 9742
* 51 208
= 9744 208
imp 56 9745
all 9746
* 51 0
= 9748 0
ind 56
mul0 51
law 9751
mp 9749 9750 9752
* 51 6
= 9754 1
+ 55 51
+ 1699 51
= 9757 1
+ 55 0
s 9759
+ 1699 0
s 9761
= 9762 1
s 55
s 1699
= 9765 208
refl 9764
law 9767
subst 9766 55 1 949 9768
= 9762 208
add0 55
law 9771
refl 9760
law 9773
subst 9770 9759 55 9772 9774
subst 9763 9764 208 9769 9775
addS 55 0
law 9777
subst 9758 9760 208 9776 9778
mulS 51 1
law 9780
subst 9755 9756 208 9779 9781
intro 9782
gen 9783
mp 9747 9753 9784
mp 57 9743 9785
intro 9786
= 2313 1
+ 9403 1
+ 2315 5
= 9790 1
= 9790 13
refl 9789
law 9793
subst 9792 9403 0 9407 9794
subst 9791 2 1 5176 9795
mulS 1 0
law 9797
subst 9788 9789 1 9796 9798
gen 9799
mp 54 9787 9800
intro 9801
* 0 208
= 9803 0
imp 49 9804
all 9805
* 0 0
= 9807 0
ind 49
mul0 0
law 9810
mp 9808 9809 9811
* 0 6
= 9813 1
+ 48 0
+ 4328 0
= 9816 1
add0 48
law 9818
subst 9817 48 0 949 9819
mulS 0 1
law 9821
subst 9814 9815 0 9820 9822
intro 9823
gen 9824
mp 9806 9812 9825
mp 50 9802 9826
intro 9827
= 128 25
= 127 17
imp 9829 9830
= 143 8
imp 9832 5246
all 9833
spec 40 17 949
spec 9834 5 9835
spec 9831 1 9836
= 150 1
= 3850 1
spec 14 5 1765
subst 9839 13 8 9840 949
subst 9838 42 8 9841 6968
mp 36 9837 9842
intro 9843
gen 9844
gen 9845
gen 9846
mp 47 9828 9847
intro 9848
+ 17 208
= 9850 8556
imp 9851 37
imp 38 9852
all 9853
= 1772 1770
imp 9855 119
ind 38
subst 9371 1770 1 1776 949
subst 601 1772 1 9858 8577
intro 9859
mp 9856 9857 9860
= 8638 9
inj 25 8
law 9863
+ 127 6
= 9865 1
subst 9866 8556 9 9627 949
= 1 9865
addS 17 1
law 9869
refl 9850
law 9871
subst 9868 9850 8638 9870 9872
subst 8641 9850 9 9867 9873
mp 9862 9864 9874
mp 36 949 9875
intro 9876
intro 9877
gen 9878
mp 9854 9861 9879
gen 9880
gen 9881
mp 41 9849 9882
intro 9883
+ 127 18
= 9885 1
+ 7388 5
= 9887 1
+ 7352 1
+ 7473 1
+ 17 128
= 9890 9891
spec 1671 17 1672
spec 9892 1 9893
= 9887 13
spec 4179 5 4180
refl 19
law 9897
subst 9895 18 7352 9896 9898
subst 9888 9889 31 9894 9899
= 1 9887
+ 7388 1
+ 127 25
= 9902 9903
= 7412 9218
all 9905
spec 23 17 949
spec 9906 5 9907
spec 9904 1 9908
subst 9901 19 20 9909 9898
subst 9886 19 31 9900 9910
gen 9911
gen 9912
gen 9913
mp 35 9884 9914
intro 9915
+ 17 13
+ 150 17
= 1 9918
spec 9906 1 9907
spec 1670 5 9920
refl 26
law 9922
subst 9919 26 9917 9921 9923
= 9885 128
refl 20
law 9926
subst 9925 8 13 7378 9927
subst 9886 9917 26 9924 9928
subst 9888 20 26 9929 9909
gen 9930
gen 9931
gen 9932
mp 30 9916 9933
intro 9934
+ 18 208
+ 17 8556
= 9936 9937
imp 21 9938
all 9939
+ 8 0
+ 5 1770
= 9941 9942
ind 21
+ 18 0
= 9945 1
= 18 25
= 1 1772
refl 1770
law 9949
subst 9948 1770 1 1776 9950
refl 8
law 9952
subst 9947 1 1770 9951 9953
add0 8
law 9955
subst 9946 8 9942 9954 9956
mp 9943 9944 9957
+ 7388 6
= 9959 1
s 19
s 9887
= 9962 1
s 20
s 9885
= 9965 1
+ 17 9
+ 127 9580
= 9968 128
= 1 8570
subst 9970 8556 9 9627 8611
refl 9967
law 9972
subst 9969 9 8556 9971 9973
= 1 9968
addS 17 8
law 9976
subst 9975 9967 9964 9977 9973
subst 9966 9967 9937 9974 9978
= 9962 208
refl 9961
law 9981
subst 9980 19 20 949 9982
subst 9963 9964 9937 9979 9983
addS 18 1
law 9985
subst 9960 9961 9937 9984 9986
intro 9987
gen 9988
mp 9940 9958 9989
gen 9990
gen 9991
mp 24 9935 9992
intro 9993
+ 208 5
= 8556 9995
imp 14 9996
all 9997
= 1770 2
ind 14
= 1 2422
refl 2
law 10002
subst 10001 2 1 5176 10003
subst 9369 1 2 10004 1776
mp 9999 10000 10005
= 9580 1
s 13
+ 6 17
= 1 10009
spec 11 1 949
spec 10 5 10011
refl 9995
law 10013
subst 10010 9995 10008 10012 10014
= 9580 208
refl 9
law 10017
subst 10016 8 13 949 10018
subst 10007 10008 9995 10015 10019
subst 8571 9 9995 10020 9627
intro 10021
gen 10022
mp 9998 10006 10023
gen 10024
mp 16 9994 10025
intro 10026
+ 6 208
s 8556
= 10028 10029
imp 10 10030
all 10031
+ 208 0
= 10033 1771
ind 10
+ 6 0
= 10036 1
subst 8510 1 1770 9951 8532
add0 208
law 10039
subst 10037 208 1771 10038 10040
mp 10034 10035 10041
+ 183 6
= 10043 1
s 7
s 8572
= 10046 1
s 9
s 9580
= 10049 208
refl 10048
law 10051
subst 10050 9 8556 9971 10052
= 10046 208
refl 10045
law 10055
subst 10054 7 9 949 10056
subst 10047 10048 10029 10053 10057
addS 6 1
law 10059
subst 10044 10045 10029 10058 10060
intro 10061
gen 10062
mp 10032 10042 10063
gen 10064
mp 12 10027 10065
intro 10066
+ 0 208
= 10068 208
imp 3 10069
all 10070
= 2426 0
ind 3
mp 10072 10073 2428
+ 0 6
= 10075 1
s 2
s 2422
= 10078 208
refl 10077
law 10080
subst 10079 2 1 949 10081
addS 0 1
law 10083
subst 10076 10077 208 10082 10084
intro 10085
gen 10086
mp 10071 10074 10087
mp 4 10067 10088"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n0 * n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False)) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n0 * n3) = n2)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 * n4) = n3)) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → (∃ n4 : Nat, ((n2 * n4) = n3))))))) → (∃ n3 : Nat, ((n0 * n3) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n0 * n3) = n2)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 * n4) = n3)) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → (∃ n4 : Nat, ((n2 * n4) = n3))))))) → (∃ n3 : Nat, ((n1 * n3) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n0 * n4) = n2)) ∧ ((∃ n4 : Nat, ((n1 * n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 * n5) = n4)) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → (∃ n5 : Nat, ((n2 * n5) = n4))))))) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → (∃ n4 : Nat, ((n2 * n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))))))))))))) :=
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
