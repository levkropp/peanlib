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
* 83 6
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 14 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
s 83
+ 100 2
= 101 35
imp 102 10
all 103
imp 104 10
+ 41 83
= 40 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 105 111
imp 112 10
s 31
+ 114 2
s 24
* 116 0
s 117
= 115 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 31
= 4 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
imp 113 131
imp 113 10
= 32 118
imp 134 10
all 135
imp 136 10
+ 123 6
= 4 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 137 143
imp 144 10
imp 133 145
imp 146 10
imp 132 147
imp 148 10
imp 64 149
imp 30 150
all 151
all 152
imp 23 10
imp 153 154
imp 155 10
imp 156 10
imp 99 157
imp 158 10
imp 159 10
all 160
imp 161 10
imp 162 10
all 163
imp 164 10
imp 165 10
all 166
imp 167 10
all 168
all 169
all 170
v n5
s 172
= 25 173
imp 174 10
all 175
imp 176 10
imp 177 150
all 178
all 179
s 5
+ 181 2
s 1
* 183 6
s 184
= 182 185
imp 186 10
all 187
imp 188 10
* 2 185
+ 190 5
= 14 191
imp 192 10
all 193
imp 194 10
imp 195 10
imp 189 196
imp 197 10
imp 198 10
imp 180 199
imp 200 10
imp 201 10
imp 99 202
imp 203 10
imp 204 10
all 205
imp 206 10
imp 207 10
all 208
imp 209 10
= 32 14
imp 211 10
all 212
imp 213 10
s 26
= 25 215
imp 216 10
all 217
imp 218 10
v n9
* 24 220
s 221
= 101 222
imp 223 10
all 224
imp 225 10
v n10
* 2 222
+ 228 83
= 227 229
imp 230 10
all 231
imp 232 10
imp 233 10
imp 226 234
imp 235 10
imp 236 131
imp 236 10
imp 238 145
imp 239 10
imp 237 240
imp 241 10
imp 64 242
imp 219 243
all 244
all 245
* 181 6
s 247
= 3 248
imp 249 10
all 250
imp 251 10
* 2 248
+ 253 0
= 14 254
imp 255 10
all 256
imp 257 10
imp 258 10
imp 252 259
imp 260 10
imp 261 10
imp 246 262
imp 263 10
imp 264 10
imp 99 265
imp 266 10
imp 267 10
all 268
imp 269 10
imp 270 10
all 271
imp 272 10
+ 6 2
= 274 4
imp 275 10
all 276
imp 277 10
imp 273 278
all 279
imp 214 280
all 281
imp 282 10
imp 210 283
imp 284 10
* 31 0
s 286
= 101 287
imp 288 10
all 289
imp 290 10
* 2 287
+ 292 83
= 4 293
imp 294 10
all 295
imp 296 10
imp 297 10
imp 291 298
imp 299 10
= 25 172
imp 301 10
all 302
imp 303 10
imp 304 150
all 305
all 306
+ 5 2
* 1 6
s 309
= 308 310
imp 311 10
all 312
imp 313 10
* 2 310
+ 315 4
= 14 316
imp 317 10
all 318
imp 319 10
imp 320 10
imp 314 321
imp 322 10
imp 323 10
imp 307 324
imp 325 10
imp 326 10
imp 99 327
imp 328 10
imp 329 10
all 330
imp 331 10
imp 332 10
all 333
imp 334 10
imp 335 10
imp 300 336
imp 337 10
imp 285 338
imp 338 285
imp 340 10
imp 339 341
imp 342 10
all 343
all 344
all 345
all 346
* 24 40
s 348
= 101 349
imp 350 10
all 351
imp 352 10
* 2 349
+ 354 83
= 220 355
imp 356 10
all 357
imp 358 10
imp 359 10
imp 353 360
imp 361 10
imp 362 131
imp 362 10
imp 364 145
imp 365 10
imp 363 366
imp 367 10
imp 64 368
imp 219 369
all 370
all 371
s 173
+ 373 2
= 374 248
imp 375 10
all 376
imp 377 10
+ 253 173
= 14 379
imp 380 10
all 381
imp 382 10
imp 383 10
imp 378 384
imp 385 10
imp 386 10
imp 372 387
imp 388 10
imp 389 10
imp 99 390
imp 391 10
imp 392 10
all 393
imp 394 10
imp 395 10
all 396
imp 397 10
= 32 0
imp 399 10
all 400
imp 401 10
* 24 227
s 403
= 101 404
imp 405 10
all 406
imp 407 10
v n11
* 2 404
+ 410 83
= 409 411
imp 412 10
all 413
imp 414 10
imp 415 10
imp 408 416
imp 417 10
imp 418 131
imp 418 10
imp 420 145
imp 421 10
imp 419 422
imp 423 10
imp 64 424
imp 219 425
all 426
all 427
imp 428 262
imp 429 10
imp 430 10
imp 99 431
imp 432 10
imp 433 10
all 434
imp 435 10
imp 436 10
all 437
imp 438 10
= 274 172
imp 440 10
all 441
imp 442 10
imp 439 443
all 444
imp 402 445
all 446
imp 447 10
imp 398 448
imp 449 10
imp 177 369
all 451
all 452
= 374 185
imp 454 10
all 455
imp 456 10
+ 190 173
= 14 458
imp 459 10
all 460
imp 461 10
imp 462 10
imp 457 463
imp 464 10
imp 465 10
imp 453 466
imp 467 10
imp 468 10
imp 99 469
imp 470 10
imp 471 10
all 472
imp 473 10
imp 474 10
all 475
imp 476 10
imp 214 445
all 478
imp 479 10
imp 477 480
imp 481 10
= 6 2
imp 482 483
imp 450 484
all 485
all 486
all 487
all 488
all 489
= 101 51
imp 491 10
all 492
imp 493 10
+ 56 83
= 4 495
imp 496 10
all 497
imp 498 10
imp 499 10
imp 494 500
imp 501 10
imp 219 150
all 503
all 504
+ 183 2
= 506 248
imp 507 10
all 508
imp 509 10
+ 253 1
= 14 511
imp 512 10
all 513
imp 514 10
imp 515 10
imp 510 516
imp 517 10
imp 518 10
imp 505 519
imp 520 10
imp 521 10
imp 99 522
imp 523 10
imp 524 10
all 525
imp 526 10
imp 527 10
all 528
imp 529 10
= 274 0
imp 531 10
all 532
imp 533 10
imp 273 534
all 535
imp 402 536
all 537
imp 538 10
imp 530 539
imp 540 10
imp 165 541
imp 502 542
all 543
all 544
all 545
all 546
= 25 33
imp 548 10
all 549
imp 550 10
imp 551 369
all 552
all 553
* 173 6
s 555
= 3 556
imp 557 10
all 558
imp 559 10
* 2 556
+ 561 0
= 14 562
imp 563 10
all 564
imp 565 10
imp 566 10
imp 560 567
imp 568 10
imp 569 10
imp 554 570
imp 571 10
imp 572 10
imp 99 573
imp 574 10
imp 575 10
all 576
imp 577 10
imp 578 10
all 579
imp 580 10
= 25 6
imp 582 10
all 583
imp 584 10
= 32 4
imp 586 10
all 587
imp 588 10
imp 177 243
all 590
all 591
imp 592 466
imp 593 10
imp 594 10
imp 99 595
imp 596 10
imp 597 10
all 598
imp 599 10
imp 600 10
all 601
imp 602 10
* 24 409
s 604
= 101 605
imp 606 10
all 607
imp 608 10
v n12
* 2 605
+ 611 83
= 610 612
imp 613 10
all 614
imp 615 10
imp 616 10
imp 609 617
imp 618 10
imp 619 131
imp 619 10
imp 621 145
imp 622 10
imp 620 623
imp 624 10
imp 64 625
imp 219 626
all 627
all 628
imp 629 262
imp 630 10
imp 631 10
imp 99 632
imp 633 10
imp 634 10
all 635
imp 636 10
imp 637 10
all 638
imp 639 10
imp 640 443
all 641
imp 214 642
all 643
imp 644 10
imp 603 645
imp 646 10
imp 647 10
imp 589 648
imp 649 10
imp 650 10
all 651
imp 652 10
imp 585 653
imp 581 654
all 655
all 656
all 657
all 658
all 659
= 274 14
imp 661 10
all 662
imp 663 10
imp 664 300
all 665
* 24 26
s 667
= 101 668
imp 669 10
all 670
imp 671 10
* 2 668
+ 673 83
= 33 674
imp 675 10
all 676
imp 677 10
imp 678 10
imp 672 679
imp 680 10
imp 681 131
imp 681 10
imp 683 145
imp 684 10
imp 682 685
imp 686 10
imp 64 687
imp 177 688
all 689
all 690
= 506 185
imp 692 10
all 693
imp 694 10
+ 190 1
= 14 696
imp 697 10
all 698
imp 699 10
imp 700 10
imp 695 701
imp 702 10
imp 703 10
imp 691 704
imp 705 10
imp 706 10
imp 99 707
imp 708 10
imp 709 10
all 710
imp 711 10
imp 712 10
all 713
imp 714 10
imp 372 262
imp 716 10
imp 717 10
imp 99 718
imp 719 10
imp 720 10
all 721
imp 722 10
imp 723 10
all 724
imp 725 10
imp 726 534
all 727
imp 214 728
all 729
imp 730 10
imp 715 731
imp 732 10
imp 666 733
all 734
all 735
all 736
imp 737 10
imp 660 738
imp 739 10
imp 740 10
imp 547 741
imp 742 10
imp 743 10
imp 490 744
imp 745 10
imp 746 10
imp 347 747
imp 748 10
imp 749 10
imp 171 750
imp 751 10
imp 752 10
imp 81 753
imp 754 10"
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
= 169 0
imp 732 89
all 733
imp 734 89
s 51
+ 736 1
= 737 381
imp 738 89
all 739
imp 740 89
* 1 381
+ 742 51
= 512 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
s 6
+ 751 1
s 168
* 753 112
s 754
= 752 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 6
= 127 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
imp 750 768
imp 750 89
= 7 755
imp 771 89
all 772
imp 773 89
+ 760 5
= 127 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 774 780
imp 781 89
imp 770 782
imp 783 89
imp 769 784
imp 785 89
imp 325 786
imp 735 787
all 788
all 789
imp 731 89
imp 790 791
imp 792 89
imp 793 89
imp 731 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
all 802
all 803
* 168 690
s 805
= 7 806
imp 807 89
all 808
imp 809 89
v n9
* 1 806
+ 812 5
= 811 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 810 818
imp 819 89
imp 820 528
imp 511 821
all 822
all 823
= 169 112
imp 825 89
all 826
imp 827 89
= 364 643
imp 829 89
all 830
imp 831 89
imp 832 89
imp 641 833
imp 834 89
imp 835 528
imp 828 836
imp 824 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
= 737 685
imp 846 89
all 847
imp 848 89
+ 691 51
= 690 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 849 855
imp 856 89
imp 857 768
imp 857 89
imp 859 782
imp 860 89
imp 858 861
imp 862 89
imp 325 863
imp 683 864
all 865
all 866
imp 679 89
imp 867 868
imp 869 89
imp 870 89
imp 731 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 876 89
all 877
imp 878 89
= 737 303
imp 880 89
all 881
imp 882 89
+ 317 51
= 127 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 883 889
imp 890 89
imp 891 89
s 512
= 169 893
imp 894 89
all 895
imp 896 89
imp 897 864
all 898
all 899
s 561
* 901 5
s 902
= 665 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 112
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
imp 916 89
imp 900 917
imp 918 89
imp 919 89
imp 731 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 892 928
imp 879 929
all 930
all 931
all 932
all 933
s 283
+ 935 1
= 936 903
imp 937 89
all 938
imp 939 89
+ 908 283
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 948 89
imp 900 949
imp 950 89
imp 951 89
imp 731 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 891 960
imp 879 961
all 962
all 963
all 964
all 965
imp 879 89
all 967
imp 968 89
all 969
all 970
all 971
= 737 514
imp 973 89
all 974
imp 975 89
+ 520 51
= 519 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 976 982
imp 983 89
imp 984 768
imp 984 89
imp 986 782
imp 987 89
imp 985 988
imp 989 89
imp 325 990
imp 735 991
all 992
all 993
= 665 718
imp 995 89
all 996
imp 997 89
+ 723 112
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 1006 89
imp 994 1007
imp 1008 89
imp 1009 89
imp 731 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 191
all 1019
all 1020
all 1021
= 169 519
imp 1023 89
all 1024
imp 1025 89
= 737 806
imp 1027 89
all 1028
imp 1029 89
+ 812 51
= 811 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 768
imp 1038 89
imp 1040 782
imp 1041 89
imp 1039 1042
imp 1043 89
imp 325 1044
imp 1026 1045
all 1046
all 1047
* 563 5
s 1049
= 665 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 731 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 737 428
imp 1076 89
all 1077
imp 1078 89
+ 461 51
= 364 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 1087 194
imp 1087 89
imp 1089 104
imp 1090 89
imp 1088 1091
imp 1092 89
imp 1093 89
imp 1075 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 928 1099
all 1100
all 1101
all 1102
all 1103
= 562 1050
imp 1105 89
all 1106
imp 1107 89
+ 1055 127
= 17 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1108 1114
imp 1115 89
imp 1116 89
imp 1048 1117
imp 1118 89
imp 1119 89
imp 731 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1075 104
imp 1128 1129
all 1130
all 1131
all 1132
all 1133
all 1134
s 519
= 169 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 1045
all 1141
all 1142
s 563
* 1144 5
s 1145
= 665 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 112
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
imp 1159 89
imp 1143 1160
imp 1161 89
imp 1162 89
imp 731 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
= 1 6
imp 1087 1172
= 1 5
imp 1089 1174
imp 1175 89
imp 1173 1176
imp 1177 89
imp 1171 1178
imp 1128 1179
all 1180
all 1181
all 1182
all 1183
all 1184
imp 1171 108
imp 1128 1186
all 1187
all 1188
all 1189
all 1190
all 1191
= 169 690
imp 1193 89
all 1194
imp 1195 89
* 168 811
s 1197
= 737 1198
imp 1199 89
all 1200
imp 1201 89
v n10
* 1 1198
+ 1204 51
= 1203 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1202 1210
imp 1211 89
imp 1212 768
imp 1212 89
imp 1214 782
imp 1215 89
imp 1213 1216
imp 1217 89
imp 325 1218
imp 1196 1219
all 1220
all 1221
* 893 5
s 1223
= 562 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1222 1238
imp 1239 89
imp 1240 89
imp 731 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
+ 690 519
= 169 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 1219
all 1255
all 1256
+ 512 364
s 1258
* 1259 5
s 1260
= 665 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 112
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1257 1275
imp 1276 89
imp 1277 89
imp 731 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 108
imp 1249 1287
all 1288
all 1289
all 1290
all 1291
all 1292
all 1293
imp 1026 1219
all 1295
all 1296
imp 1297 1064
imp 1298 89
imp 1299 89
imp 731 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 108
imp 1249 1309
all 1310
all 1311
imp 108 1312
all 1313
all 1314
all 1315
all 1316
= 169 563
imp 1318 89
all 1319
imp 1320 89
imp 1321 864
all 1322
all 1323
+ 901 1
* 935 5
s 1326
= 1325 1327
imp 1328 89
all 1329
imp 1330 89
* 1 1327
+ 1332 561
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1331 1338
imp 1339 89
imp 1340 89
imp 1324 1341
imp 1342 89
imp 1343 89
imp 731 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 897 1219
all 1353
all 1354
imp 1355 917
imp 1356 89
imp 1357 89
imp 731 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 363
all 1367
imp 379 1368
all 1369
imp 1370 89
imp 1352 1371
imp 1372 89
* 6 112
s 1374
= 737 1375
imp 1376 89
all 1377
imp 1378 89
* 1 1375
+ 1380 51
= 127 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1379 1386
imp 1387 89
imp 511 864
all 1389
all 1390
* 283 5
s 1392
= 562 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 127
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1391 1407
imp 1408 89
imp 1409 89
imp 731 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1388 1419
imp 1420 89
imp 1373 1421
imp 1421 1373
imp 1423 89
imp 1422 1424
imp 1425 89
all 1426
all 1427
all 1428
all 1429
imp 186 89
imp 1431 204
all 1432
all 1433
imp 897 1045
all 1435
all 1436
+ 1144 1
= 1438 903
imp 1439 89
all 1440
imp 1441 89
+ 908 563
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 1450 89
imp 1437 1451
imp 1452 89
imp 1453 89
imp 731 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
* 168 1203
s 1463
= 737 1464
imp 1465 89
all 1466
imp 1467 89
v n11
* 1 1464
+ 1470 51
= 1469 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1468 1476
imp 1477 89
imp 1478 768
imp 1478 89
imp 1480 782
imp 1481 89
imp 1479 1482
imp 1483 89
imp 325 1484
imp 897 1485
all 1486
all 1487
imp 1488 917
imp 1489 89
imp 1490 89
imp 731 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
= 8 364
imp 1500 89
all 1501
imp 1502 89
imp 1499 1503
all 1504
imp 423 1505
all 1506
imp 1507 89
imp 1462 1508
imp 1509 89
imp 1321 1045
all 1511
all 1512
= 1438 1327
imp 1514 89
all 1515
imp 1516 89
+ 1332 563
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1513 1526
imp 1527 89
imp 1528 89
imp 731 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 379 1505
all 1538
imp 1539 89
imp 1537 1540
imp 1541 89
imp 1542 104
imp 1510 1543
all 1544
all 1545
all 1546
all 1547
all 1548
imp 1366 264
all 1550
imp 423 1551
all 1552
imp 1553 89
imp 960 1554
imp 1555 89
imp 879 1556
imp 891 1557
all 1558
all 1559
all 1560
all 1561
= 7 127
imp 1563 89
all 1564
imp 1565 89
* 6 364
s 1567
= 737 1568
imp 1569 89
all 1570
imp 1571 89
* 1 1568
+ 1573 51
= 512 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1572 1579
imp 1580 89
imp 511 1219
all 1582
all 1583
imp 1584 1407
imp 1585 89
imp 1586 89
imp 731 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1581 1596
imp 1597 89
imp 1598 89
imp 1566 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 379 1604
imp 1128 1605
all 1606
all 1607
all 1608
all 1609
all 1610
imp 1321 1219
all 1612
all 1613
imp 1614 1526
imp 1615 89
imp 1616 89
imp 731 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
* 168 1469
s 1626
= 737 1627
imp 1628 89
all 1629
imp 1630 89
v n12
* 1 1627
+ 1633 51
= 1632 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1631 1639
imp 1640 89
imp 1641 768
imp 1641 89
imp 1643 782
imp 1644 89
imp 1642 1645
imp 1646 89
imp 325 1647
imp 897 1648
all 1649
all 1650
imp 1651 917
imp 1652 89
imp 1653 89
imp 731 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 1503
all 1663
imp 379 1664
all 1665
imp 1666 89
imp 1625 1667
imp 1668 89
imp 1669 89
imp 1566 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 186 1675
imp 1075 1676
all 1677
all 1678
all 1679
all 1680
all 1681
imp 204 1388
all 1683
imp 511 991
all 1685
all 1686
= 665 1393
imp 1688 89
all 1689
imp 1690 89
+ 1398 112
= 17 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1691 1697
imp 1698 89
imp 1699 89
imp 1687 1700
imp 1701 89
imp 1702 89
imp 731 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1684 1711
all 1712
all 1713
all 1714
imp 1321 991
all 1716
all 1717
= 936 1327
imp 1719 89
all 1720
imp 1721 89
+ 1332 283
= 17 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
imp 1730 89
imp 1718 1731
imp 1732 89
imp 1733 89
imp 731 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1437 917
imp 1743 89
imp 1744 89
imp 731 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 264
all 1754
imp 379 1755
all 1756
imp 1757 89
imp 1742 1758
imp 1759 89
imp 1684 1760
all 1761
all 1762
all 1763
imp 1764 89
imp 1682 1765
imp 1766 89
imp 1767 89
imp 1562 1768
imp 1769 89
imp 1770 89
imp 1549 1771
imp 1772 89
imp 1773 89
imp 1430 1774
imp 1775 89
imp 1776 89
imp 972 1777
imp 1778 89
hyp
mp 716 1780 1780
mp 972 1780 1780
mp 1430 1780 1780
mp 1549 1780 1780
mp 1562 1780 1780
mp 1682 1780 1780
mp 1764 1786 1780
intro 1787
mp 1767 1785 1788
intro 1789
mp 1770 1784 1790
intro 1791
mp 1773 1783 1792
intro 1793
mp 1776 1782 1794
intro 1795
mp 1779 1781 1796
intro 1797
intro 1798
* 6 17
s 1800
= 737 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 51
= 112 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1711 89
imp 1814 1815
imp 1816 89
imp 1760 1817
imp 1817 1760
imp 1819 89
imp 1818 1820
imp 1513 1341
imp 1822 89
imp 1823 89
imp 731 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1499 363
all 1833
imp 379 1834
all 1835
imp 1836 89
imp 1832 1837
imp 1838 89
= 737 425
imp 1840 89
all 1841
imp 1842 89
* 1 425
+ 1844 51
= 364 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
imp 511 1045
all 1853
all 1854
imp 1855 1407
imp 1856 89
imp 1857 89
imp 731 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1852 1867
imp 1868 89
imp 1839 1869
imp 1869 1839
imp 1871 89
imp 1870 1872
imp 1873 89
all 1874
= 1203 850
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 849 1880
imp 1881 89
imp 1882 768
imp 1882 89
imp 1884 782
imp 1885 89
imp 1883 1886
imp 1887 89
imp 325 1888
imp 1321 1889
all 1890
all 1891
imp 1892 1341
imp 1893 89
imp 1894 89
imp 731 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
= 1632 1205
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1202 1908
imp 1909 89
imp 1910 768
imp 1910 89
imp 1912 782
imp 1913 89
imp 1911 1914
imp 1915 89
imp 325 1916
imp 897 1917
all 1918
all 1919
imp 1920 917
imp 1921 89
imp 1922 89
imp 731 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 363
all 1932
imp 379 1933
all 1934
imp 1935 89
imp 1903 1936
imp 1937 89
= 512 1381
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1379 1943
imp 1944 89
imp 511 1889
all 1946
all 1947
imp 1948 1407
imp 1949 89
imp 1950 89
imp 731 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1945 1960
imp 1961 89
imp 1938 1962
imp 1962 1938
imp 1964 89
imp 1963 1965
imp 1966 89
all 1967
all 1968
spec 1429 17 1780
spec 1969 5 1970
spec 1875 1 1971
spec 1426 1 1972
mp 1819 1780 1780
intro 1974
intro 1975
mp 1821 1973 1976
intro 1977
dne 1978
spec 1683 1 1780
spec 92 1 1780
mp 92 1980 1981
mp 1814 1780 1982
imp 204 1852
all 1984
imp 1391 1700
imp 1986 89
imp 1987 89
imp 731 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1985 1996
imp 204 1945
all 1998
= 811 977
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 976 2004
imp 2005 89
imp 2006 768
imp 2006 89
imp 2008 782
imp 2009 89
imp 2007 2010
imp 2011 89
imp 325 2012
imp 511 2013
all 2014
all 2015
imp 2016 1700
imp 2017 89
imp 2018 89
imp 731 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1999 2027
all 2028
spec 1714 17 1780
spec 2029 5 2030
spec 1997 1 2031
mp 1684 2032 1780
mp 1711 1983 2033
intro 2034
mp 1817 1979 2035
intro 2036
gen 2037
gen 2038
gen 2039
mp 1764 1799 2040
intro 2041
= 8 168
imp 2043 89
all 2044
imp 2045 89
imp 2046 1388
all 2047
imp 2048 1742
imp 1712 2049
all 2050
= 8 0
imp 2052 89
all 2053
imp 2054 89
imp 2055 1814
all 2056
imp 2057 802
ind 1712
= 519 743
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 741 2064
imp 2065 89
imp 2066 768
imp 2066 89
imp 2068 782
imp 2069 89
imp 2067 2070
imp 2071 89
imp 325 2072
imp 735 2073
all 2074
all 2075
imp 2076 791
imp 2077 89
imp 2078 89
imp 731 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
spec 803 5 1780
spec 2087 1 2088
intro 2089
mp 2058 2059 2090
imp 683 1045
all 2092
all 2093
imp 2094 868
imp 2095 89
imp 2096 89
imp 731 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
= 737 637
imp 2106 89
all 2107
imp 2108 89
+ 642 51
= 364 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 1437 949
imp 2118 89
imp 2119 89
imp 731 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2117 2128
imp 2105 2129
all 2130
imp 683 1889
all 2132
all 2133
imp 2134 868
imp 2135 89
imp 2136 89
imp 731 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
= 512 884
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 883 2150
imp 2151 89
imp 897 1889
all 2153
all 2154
imp 2155 949
imp 2156 89
imp 2157 89
imp 731 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2152 2166
imp 2145 2167
all 2168
all 2169
spec 965 17 1780
spec 2170 5 2171
spec 2131 1 2172
spec 962 1 2173
= 8 283
imp 2175 89
all 2176
imp 2177 89
imp 2178 1852
spec 2179 1 1780
= 25 168
imp 2181 89
all 2182
imp 2183 89
imp 121 108
imp 375 2185
spec 125 1 1780
spec 124 5 2187
spec 2186 6 2188
mp 204 2189 1780
spec 102 5 1780
mp 2184 2190 2191
mp 2046 2180 2192
intro 2193
gen 2194
mp 1684 1780 2195
mp 1711 2174 2196
spec 2047 1 1780
spec 102 1 1780
mp 102 2198 2199
mp 1814 2197 2200
intro 2201
intro 2202
gen 2203
mp 2051 2091 2204
gen 2205
gen 2206
mp 1715 2042 2207
intro 2208
+ 563 1
= 2210 1393
imp 2211 89
all 2212
imp 2213 89
+ 1398 364
= 17 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
imp 2222 89
imp 1584 2223
imp 2224 89
imp 2225 89
imp 731 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 1581 2235
imp 2236 89
imp 2237 89
imp 1566 2238
imp 2239 89
imp 2240 89
all 2241
= 7 364
imp 2243 89
all 2244
imp 2245 89
* 6 512
s 2247
= 737 2248
imp 2249 89
all 2250
imp 2251 89
* 1 2248
+ 2253 51
= 519 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2252 2259
imp 2260 89
imp 511 1485
all 2262
all 2263
imp 2264 1407
imp 2265 89
imp 2266 89
imp 731 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2261 2276
imp 2277 89
imp 2278 89
imp 2246 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 379 2284
imp 1249 2285
= 169 811
imp 2287 89
all 2288
imp 2289 89
imp 2290 1485
all 2291
all 2292
* 1136 5
s 2294
= 562 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 127
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
imp 2308 89
imp 2293 2309
imp 2310 89
imp 2311 89
imp 731 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
= 7 512
imp 2321 89
all 2322
imp 2323 89
* 6 519
s 2325
= 737 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 51
= 690 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 511 1648
all 2340
all 2341
imp 2342 1407
imp 2343 89
imp 2344 89
imp 731 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2339 2354
imp 2355 89
imp 2356 89
imp 2324 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 379 2362
imp 2320 2363
all 2364
imp 1026 1648
all 2366
all 2367
imp 2368 1117
imp 2369 89
imp 2370 89
imp 731 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
* 6 690
s 2380
= 737 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 51
= 811 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
* 168 1632
s 2395
= 737 2396
imp 2397 89
all 2398
imp 2399 89
v n13
* 1 2396
+ 2402 51
= 2401 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2400 2408
imp 2409 89
imp 2410 768
imp 2410 89
imp 2412 782
imp 2413 89
imp 2411 2414
imp 2415 89
imp 325 2416
imp 511 2417
all 2418
all 2419
imp 2420 1407
imp 2421 89
imp 2422 89
imp 731 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2394 2432
imp 2433 89
imp 2434 89
imp 1566 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 379 2440
imp 2379 2441
all 2442
all 2443
= 2401 1031
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 1030 2449
imp 2450 89
imp 2451 768
imp 2451 89
imp 2453 782
imp 2454 89
imp 2452 2455
imp 2456 89
imp 325 2457
imp 1026 2458
all 2459
all 2460
imp 2461 1117
imp 2462 89
imp 2463 89
imp 731 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
= 1203 1574
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 1572 2477
imp 2478 89
v n14
= 2480 1205
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 1202 2485
imp 2486 89
imp 2487 768
imp 2487 89
imp 2489 782
imp 2490 89
imp 2488 2491
imp 2492 89
imp 325 2493
imp 511 2494
all 2495
all 2496
imp 2497 1407
imp 2498 89
imp 2499 89
imp 731 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2479 2509
imp 2510 89
imp 2511 89
imp 1566 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 379 2517
imp 2472 2518
all 2519
all 2520
all 2521
spec 1610 127 1780
spec 2522 112 2523
spec 2444 17 2524
spec 2365 1 2525
spec 2286 5 2526
mp 1075 2527 1780
mp 186 2528 1780
imp 1321 1485
all 2530
all 2531
s 893
+ 2533 1
= 2534 1327
imp 2535 89
all 2536
imp 2537 89
+ 1332 893
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
imp 2546 89
imp 2532 2547
imp 2548 89
imp 2549 89
imp 731 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 897 2417
all 2559
all 2560
imp 2561 917
imp 2562 89
imp 2563 89
imp 731 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
= 8 512
imp 2573 89
all 2574
imp 2575 89
imp 2572 2576
all 2577
imp 379 2578
all 2579
imp 2580 89
imp 2558 2581
imp 2582 89
imp 2583 89
imp 2246 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
spec 2587 1 1780
mp 1566 1780 1780
imp 1669 2237
imp 2237 1669
imp 2593 89
imp 2592 2594
+ 893 1
= 2596 1393
imp 2597 89
all 2598
imp 2599 89
+ 1398 512
= 17 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 2264 2609
imp 2610 89
imp 2611 89
imp 731 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2261 2621
imp 2622 89
imp 2583 2623
imp 2623 2583
imp 2625 89
imp 2624 2626
imp 2627 89
imp 1321 1648
all 2629
all 2630
imp 2631 1341
imp 2632 89
imp 2633 89
imp 731 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
* 168 2401
s 2643
= 737 2644
imp 2645 89
all 2646
imp 2647 89
* 1 2644
+ 2649 51
= 2480 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2648 2655
imp 2656 89
imp 2657 768
imp 2657 89
imp 2659 782
imp 2660 89
imp 2658 2661
imp 2662 89
imp 325 2663
imp 897 2664
all 2665
all 2666
imp 2667 917
imp 2668 89
imp 2669 89
imp 731 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 363
all 2679
imp 379 2680
all 2681
imp 2682 89
imp 2642 2683
imp 2684 89
imp 2685 2356
imp 2356 2685
imp 2687 89
imp 2686 2688
imp 2689 89
all 2690
= 2401 850
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 849 2696
imp 2697 89
imp 2698 768
imp 2698 89
imp 2700 782
imp 2701 89
imp 2699 2702
imp 2703 89
imp 325 2704
imp 1321 2705
all 2706
all 2707
imp 2708 1341
imp 2709 89
imp 2710 89
imp 731 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
v n15
= 2720 1205
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 1202 2725
imp 2726 89
imp 2727 768
imp 2727 89
imp 2729 782
imp 2730 89
imp 2728 2731
imp 2732 89
imp 325 2733
imp 897 2734
all 2735
all 2736
imp 2737 917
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
imp 2748 363
all 2749
imp 379 2750
all 2751
imp 2752 89
imp 2719 2753
imp 2754 89
= 811 1381
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 1379 2760
imp 2761 89
imp 511 2705
all 2763
all 2764
imp 2765 1407
imp 2766 89
imp 2767 89
imp 731 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2762 2777
imp 2778 89
imp 2755 2779
imp 2779 2755
imp 2781 89
imp 2780 2782
imp 2783 89
all 2784
all 2785
spec 1429 364 1780
spec 2786 127 2787
spec 2691 17 2788
spec 2628 1 2789
mp 2593 1780 1780
intro 2791
intro 2792
mp 2595 2790 2793
intro 2794
dne 2795
mp 1581 1780 1780
mp 2234 2797 1780
intro 2798
mp 2237 2796 2799
mp 1669 2591 2800
intro 2801
mp 1672 2590 2802
intro 2803
intro 2804
mp 2234 1780 1780
intro 2806
intro 2807
mp 2236 1780 2808
intro 2809
dne 2810
mp 2234 2805 2811
intro 2812
intro 2797
intro 2814
mp 2236 1780 2815
intro 2816
dne 2817
mp 1581 2813 2818
intro 2819
mp 2237 1780 1780
intro 2821
intro 2822
mp 2239 1780 2823
intro 2824
dne 2825
mp 2237 2820 2826
intro 2827
intro 2591
intro 2829
mp 2239 1780 2830
intro 2831
dne 2832
mp 1566 2828 2833
intro 2834
mp 2240 2835 1780
mp 2589 1780 2836
intro 2837
gen 2838
mp 2242 2529 2839
intro 2840
dne 2841
intro 2842
intro 2843
gen 2844
gen 2845
gen 2846
gen 2847
gen 2848
mp 1682 2209 2849
intro 2850
= 562 1146
imp 2852 89
all 2853
imp 2854 89
+ 1151 127
= 17 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
imp 2863 89
imp 1143 2864
imp 2865 89
imp 2866 89
imp 731 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
= 7 561
imp 2876 89
all 2877
imp 2878 89
imp 2879 1599
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 379 2884
imp 2875 2885
all 2886
all 2887
imp 1608 2888
all 2889
imp 735 864
all 2891
all 2892
= 562 718
imp 2894 89
all 2895
imp 2896 89
+ 723 127
= 17 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2897 2903
imp 2904 89
imp 2905 89
imp 2893 2906
imp 2907 89
imp 2908 89
imp 731 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
= 7 0
imp 2918 89
all 2919
imp 2920 89
imp 1869 89
imp 2921 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 379 2927
imp 2917 2928
all 2929
all 2930
ind 1608
spec 181 1 1780
imp 97 186
imp 735 2934
= 665 17
imp 2936 89
all 2937
imp 2938 89
= 665 5
imp 2940 89
all 2941
imp 2942 89
imp 108 2943
imp 2939 2944
all 2945
spec 125 193 1780
spec 2946 0 2947
spec 2935 1 2948
imp 735 1045
all 2950
all 2951
imp 2952 1007
imp 2953 89
imp 2954 89
imp 731 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 191
= 1203 977
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 976 2969
imp 2970 89
imp 2971 768
imp 2971 89
imp 2973 782
imp 2974 89
imp 2972 2975
imp 2976 89
imp 325 2977
imp 735 2978
all 2979
all 2980
imp 2981 1007
imp 2982 89
imp 2983 89
imp 731 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 191
all 2993
spec 1021 112 1780
spec 2994 17 2995
spec 2964 5 2996
mp 2917 2997 1780
subst 186 5 0 2998 1780
mp 2921 2949 2999
spec 97 1 1780
mp 97 3000 3001
mp 180 2933 3002
intro 3003
dne 3004
intro 3005
intro 3006
gen 3007
gen 3008
mp 2931 2932 3009
= 665 1224
imp 3011 89
all 3012
imp 3013 89
+ 1229 112
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 3022 89
imp 1222 3023
imp 3024 89
imp 3025 89
imp 731 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 683 1485
all 3037
all 3038
imp 3039 868
imp 3040 89
imp 3041 89
imp 731 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
= 1632 850
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 849 3058
imp 3059 89
imp 3060 768
imp 3060 89
imp 3062 782
imp 3063 89
imp 3061 3064
imp 3065 89
imp 325 3066
imp 683 3067
all 3068
all 3069
imp 3070 868
imp 3071 89
imp 3072 89
imp 731 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
all 3084
spec 971 127 1780
spec 3085 112 3086
spec 3053 17 3087
= 7 563
imp 3089 89
all 3090
imp 3091 89
imp 2264 2223
imp 3093 89
imp 3094 89
imp 731 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 2261 3104
imp 3105 89
imp 3106 89
imp 3092 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
* 561 364
s 3113
= 737 3114
imp 3115 89
all 3116
imp 3117 89
* 1 3114
+ 3119 51
= 512 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
imp 3127 89
= 17 193
imp 3127 3129
= 17 1
imp 3128 3131
imp 3132 89
imp 3130 3133
s 690
= 169 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 1219
all 3140
all 3141
* 2533 5
s 3143
= 2210 3144
imp 3145 89
all 3146
imp 3147 89
* 1 3144
+ 3149 364
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3148 3155
imp 3156 89
imp 3157 89
imp 3142 3158
imp 3159 89
imp 3160 89
imp 731 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
s 811
= 169 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 1485
all 3175
all 3176
s 1136
* 3178 5
s 3179
= 665 3180
imp 3181 89
all 3182
imp 3183 89
* 1 3180
+ 3185 112
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3184 3191
imp 3192 89
imp 3193 89
imp 3177 3194
imp 3195 89
imp 3196 89
imp 731 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
* 563 512
s 3206
= 737 3207
imp 3208 89
all 3209
imp 3210 89
* 1 3207
+ 3212 51
= 519 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3211 3218
imp 3219 89
imp 3220 1172
imp 3220 89
imp 3222 1174
imp 3223 89
imp 3221 3224
imp 3225 89
imp 3205 3226
imp 2320 3227
= 169 1203
imp 3229 89
all 3230
imp 3231 89
imp 3232 1648
all 3233
all 3234
* 3135 5
s 3236
= 562 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 127
= 17 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
imp 3250 89
imp 3235 3251
imp 3252 89
imp 3253 89
imp 731 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
s 1203
= 169 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 1648
all 3268
all 3269
s 3135
* 3271 5
s 3272
= 665 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 112
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 89
imp 3270 3287
imp 3288 89
imp 3289 89
imp 731 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
* 893 519
s 3299
= 737 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 51
= 690 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
imp 3313 1172
imp 3313 89
imp 3315 1174
imp 3316 89
imp 3314 3317
imp 3318 89
imp 3298 3319
imp 3262 3320
all 3321
imp 1026 2417
all 3323
all 3324
imp 3325 1117
imp 3326 89
imp 3327 89
imp 731 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 1140 2417
all 3337
all 3338
imp 3339 1160
imp 3340 89
imp 3341 89
imp 731 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
* 283 690
s 3351
= 737 3352
imp 3353 89
all 3354
imp 3355 89
* 1 3352
+ 3357 51
= 811 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3356 3363
imp 3364 89
imp 3365 1172
imp 3365 89
imp 3367 1174
imp 3368 89
imp 3366 3369
imp 3370 89
imp 3350 3371
imp 3336 3372
all 3373
all 3374
= 2480 1031
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 1030 3380
imp 3381 89
imp 3382 768
imp 3382 89
imp 3384 782
imp 3385 89
imp 3383 3386
imp 3387 89
imp 325 3388
imp 1026 3389
all 3390
all 3391
imp 3392 1117
imp 3393 89
imp 3394 89
imp 731 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 1140 3389
all 3404
all 3405
imp 3406 1160
imp 3407 89
imp 3408 89
imp 731 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 1203 1080
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 1079 3422
imp 3423 89
imp 3424 1172
imp 3424 89
imp 3426 1174
imp 3427 89
imp 3425 3428
imp 3429 89
imp 3417 3430
imp 3403 3431
all 3432
all 3433
all 3434
spec 1184 364 1780
spec 3435 127 3436
spec 3375 112 3437
spec 3322 1 3438
spec 3228 17 3439
mp 3034 3440 1780
mp 3169 3441 1780
mp 3132 1780 1780
intro 3443
intro 3444
mp 3134 3442 3445
intro 3446
dne 3447
mp 3128 3448 1780
subst 2943 17 1 3449 1780
mp 186 1780 3450
intro 3451
dne 3452
mp 3112 1780 3453
intro 3454
= 562 561
imp 3456 89
all 3457
imp 3458 89
imp 1249 89
imp 3127 3460
imp 3461 89
imp 3462 89
imp 3459 3463
imp 3464 89
spec 3110 112 1780
spec 92 283 1780
mp 3459 1780 3467
mp 3127 1780 1780
= 665 2295
imp 3470 89
all 3471
imp 3472 89
+ 2300 112
= 17 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3473 3479
imp 3480 89
imp 3481 89
imp 2293 3482
imp 3483 89
imp 3484 89
imp 731 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
= 1 17
imp 264 3131
imp 121 3495
spec 214 5 1780
spec 3496 1 3497
= 665 6
imp 3499 89
all 3500
imp 3501 89
imp 3502 121
spec 252 5 1780
spec 3503 1 3504
mp 3130 1780 1780
intro 3506
intro 3507
mp 3134 3442 3508
intro 3509
dne 3510
mp 3127 3511 1780
subst 2943 17 193 3512 1780
mp 173 3505 3513
mp 108 3498 3514
imp 2943 89
imp 3516 264
spec 1433 5 1780
spec 3517 1 3518
mp 1431 3519 1780
mp 204 3515 3520
refl 5
law 3522
subst 3494 5 1 3521 3523
subst 3493 1 5 3524 1780
mp 1249 3469 3525
intro 3526
mp 3462 3468 3527
intro 3528
mp 3465 3466 3529
intro 3530
mp 3112 1780 3531
intro 3532
mp 3128 3455 3533
intro 3534
dne 3535
mp 3112 1780 3536
intro 3537
imp 2246 3107
imp 3539 89
imp 3540 89
all 3541
= 7 519
imp 3543 89
all 3544
imp 3545 89
imp 3546 2435
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 379 3551
imp 3262 3552
all 3553
spec 3554 1 1780
spec 2364 5 3555
mp 3034 3556 1780
mp 186 3557 1780
= 7 893
imp 3559 89
all 3560
imp 3561 89
imp 2342 2609
imp 3563 89
imp 3564 89
imp 731 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 2339 3574
imp 3575 89
imp 3576 89
imp 3562 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
spec 3580 1 1780
+ 364 1
= 3584 563
imp 3585 89
all 3586
imp 3587 89
+ 512 1
= 3589 5
imp 3590 89
all 3591
imp 3592 89
imp 3593 186
imp 683 3594
spec 2946 127 2947
spec 3595 561 3596
mp 2246 3597 1780
spec 102 127 1780
mp 3588 3598 3599
mp 3092 1780 3600
mp 2261 1780 1780
mp 3103 3602 1780
intro 3603
mp 3106 3601 3604
intro 3605
mp 3109 3583 3606
intro 3607
intro 3608
mp 3103 1780 1780
intro 3610
intro 3611
mp 3105 1780 3612
intro 3613
dne 3614
mp 3103 3609 3615
intro 3616
intro 3602
intro 3618
mp 3105 1780 3619
intro 3620
dne 3621
mp 2261 3617 3622
intro 3623
mp 3106 1780 1780
intro 3625
intro 3626
mp 3539 1780 3627
intro 3628
dne 3629
mp 3106 3624 3630
intro 3631
mp 2246 1780 1780
intro 3633
intro 3634
mp 3539 1780 3635
intro 3636
dne 3637
mp 2246 3632 3638
intro 3639
mp 3540 3640 1780
mp 3582 1780 3641
intro 3642
gen 3643
mp 3542 3558 3644
intro 3645
dne 3646
mp 3112 1780 3647
intro 3648
mp 1431 3538 3649
intro 3650
dne 3651
mp 3112 1780 3652
intro 3653
gen 3654
mp 3036 3088 3655
intro 3656
dne 3657
intro 3658
intro 3659
gen 3660
gen 3661
intro 3662
gen 3663
mp 2890 3010 3664
gen 3665
gen 3666
mp 1611 2851 3667
intro 3668
imp 891 967
imp 3670 89
imp 1556 3671
imp 3671 1556
imp 3673 89
imp 3672 3674
imp 1614 1341
imp 3676 89
imp 3677 89
imp 731 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 1662 363
all 3687
imp 379 3688
all 3689
imp 3690 89
imp 3686 3691
imp 3692 89
imp 3693 1598
imp 1598 3693
imp 3695 89
imp 3694 3696
imp 3697 89
all 3698
= 1469 850
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 849 3704
imp 3705 89
imp 3706 768
imp 3706 89
imp 3708 782
imp 3709 89
imp 3707 3710
imp 3711 89
imp 325 3712
imp 1321 3713
all 3714
all 3715
imp 3716 1341
imp 3717 89
imp 3718 89
imp 731 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
= 2401 1205
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 1202 3732
imp 3733 89
imp 3734 768
imp 3734 89
imp 3736 782
imp 3737 89
imp 3735 3738
imp 3739 89
imp 325 3740
imp 897 3741
all 3742
all 3743
imp 3744 917
imp 3745 89
imp 3746 89
imp 731 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 363
all 3756
imp 379 3757
all 3758
imp 3759 89
imp 3727 3760
imp 3761 89
= 519 1381
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 1379 3767
imp 3768 89
imp 511 3713
all 3770
all 3771
imp 3772 1407
imp 3773 89
imp 3774 89
imp 731 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3769 3784
imp 3785 89
imp 3762 3786
imp 3786 3762
imp 3788 89
imp 3787 3789
imp 3790 89
all 3791
all 3792
spec 1429 112 1780
spec 3793 17 3794
spec 3699 1 3795
spec 1874 5 3796
mp 3673 1780 1780
intro 3798
intro 3799
mp 3675 3797 3800
intro 3801
dne 3802
mp 891 1780 1780
mp 879 3804 1780
intro 3805
mp 3671 3803 3806
intro 3807
intro 3808
gen 3809
gen 3810
gen 3811
gen 3812
mp 1562 3669 3813
intro 3814
= 2210 666
imp 3816 89
all 3817
imp 3818 89
+ 671 364
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 3827 89
imp 2094 3828
imp 3829 89
imp 3830 89
imp 731 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 2117 3840
imp 3841 89
imp 1855 2223
imp 3843 89
imp 3844 89
imp 731 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 1852 3854
imp 3855 89
imp 379 89
spec 1433 1 1780
spec 1432 5 3858
= 665 112
imp 3860 89
all 3861
imp 3862 89
spec 181 17 1780
= 113 112
imp 3865 89
all 3866
imp 3867 89
= 562 127
imp 3869 89
all 3870
imp 3871 89
= 562 5
imp 3873 89
all 3874
imp 3875 89
imp 635 3876
imp 3872 3877
= 2210 17
imp 3879 89
all 3880
imp 3881 89
= 2210 5
imp 3883 89
all 3884
imp 3885 89
imp 108 3886
imp 3882 3887
all 3888
spec 125 168 1780
spec 3889 17 3890
spec 3878 17 3891
= 2534 903
imp 3893 89
all 3894
imp 3895 89
+ 908 893
= 17 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
imp 1355 3905
imp 3906 89
imp 3907 89
imp 731 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 1308 3876
imp 3916 3917
imp 1140 1485
all 3919
all 3920
imp 3921 2864
imp 3922 89
imp 3923 89
imp 731 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 1196 1485
all 3933
all 3934
imp 3935 3023
imp 3936 89
imp 3937 89
imp 731 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 108
imp 3932 3947
all 3948
imp 3139 1648
all 3950
all 3951
= 562 3144
imp 3953 89
all 3954
imp 3955 89
+ 3149 127
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
imp 3964 89
imp 3952 3965
imp 3966 89
imp 3967 89
imp 731 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 2368 1064
imp 3977 89
imp 3978 89
imp 731 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 108
imp 3976 3988
all 3989
all 3990
imp 186 3991
imp 1196 2417
all 3993
all 3994
imp 3995 1238
imp 3996 89
imp 3997 89
imp 731 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 3325 1064
imp 4007 89
imp 4008 89
imp 731 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 108
imp 4006 4018
all 4019
all 4020
imp 108 4021
all 4022
imp 1196 2494
all 4024
all 4025
imp 4026 1238
imp 4027 89
imp 4028 89
imp 731 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 1026 2494
all 4038
all 4039
imp 4040 1064
imp 4041 89
imp 4042 89
imp 731 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 108
imp 4037 4052
all 4053
all 4054
imp 108 4055
all 4056
all 4057
spec 1316 127 1780
spec 4058 112 4059
spec 4023 193 4060
spec 3992 5 4061
mp 379 4062 1780
spec 3949 168 4063
spec 3918 17 4064
imp 683 1219
all 4066
all 4067
imp 4068 868
imp 4069 89
imp 4070 89
imp 731 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 1355 949
imp 4080 89
imp 4081 89
imp 731 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 750 4090
imp 4079 4091
imp 1488 949
imp 4093 89
imp 4094 89
imp 731 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 984 4103
imp 3050 4104
all 4105
= 690 884
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 883 4111
imp 4112 89
imp 897 3067
all 4114
all 4115
imp 4116 949
imp 4117 89
imp 4118 89
imp 731 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4113 4127
imp 3081 4128
all 4129
all 4130
spec 965 127 1780
spec 4131 112 4132
spec 4106 1 4133
spec 4092 17 4134
mp 3853 4135 1780
mp 1852 4136 1780
mp 1537 4065 4137
mp 3839 4138 1780
mp 3863 3892 4139
spec 92 17 1780
mp 3868 4140 4141
mp 3863 3864 4142
intro 4143
mp 3857 3859 4144
mp 108 3498 4145
imp 1140 1219
all 4147
all 4148
= 2534 1146
imp 4150 89
all 4151
imp 4152 89
+ 1151 893
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
imp 4149 4162
imp 4163 89
imp 4164 89
imp 731 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4079 3876
imp 4173 4174
imp 3139 1485
all 4176
all 4177
imp 4178 3965
imp 4179 89
imp 4180 89
imp 731 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 1026 1485
all 4190
all 4191
imp 4192 1064
imp 4193 89
imp 4194 89
imp 731 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 108
imp 4189 4204
all 4205
imp 3174 1648
all 4207
all 4208
= 562 3180
imp 4210 89
all 4211
imp 4212 89
+ 3185 127
= 17 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4213 4219
imp 4220 89
imp 4221 89
imp 4209 4222
imp 4223 89
imp 4224 89
imp 731 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 3988
all 4234
all 4235
imp 2943 4236
spec 4023 6 4060
spec 4237 1 4238
mp 186 4239 1780
spec 4206 168 4240
spec 4175 17 4241
= 737 384
imp 4243 89
all 4244
imp 4245 89
* 1 384
+ 4247 51
= 512 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
= 936 1146
imp 4256 89
all 4257
imp 4258 89
+ 1151 283
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4259 4265
imp 4266 89
imp 4267 89
imp 4149 4268
imp 4269 89
imp 4270 89
imp 731 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4255 4279
imp 1308 4280
spec 4106 5 4133
spec 4281 17 4282
mp 3839 4283 1780
mp 2117 4284 1780
mp 1462 4242 4285
mp 3853 4286 1780
mp 3863 3892 4287
mp 3868 4288 4141
mp 3863 3864 4289
intro 4290
mp 1431 3519 4291
mp 204 4146 4292
intro 4293
mp 3853 1780 1780
intro 4295
intro 4296
mp 3855 1780 4297
intro 4298
dne 4299
mp 3853 4294 4300
intro 4301
mp 1852 1780 1780
intro 4303
intro 4304
mp 3855 1780 4305
intro 4306
dne 4307
mp 1852 4302 4308
intro 4309
imp 1542 3856
imp 3856 1542
imp 4312 89
imp 4311 4313
imp 1614 2547
imp 4315 89
imp 4316 89
imp 731 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 1662 2576
all 4326
imp 379 4327
all 4328
imp 4329 89
imp 4325 4330
imp 4331 89
imp 1584 2609
imp 4333 89
imp 4334 89
imp 731 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 1581 4344
imp 4345 89
imp 4332 4346
imp 4346 4332
imp 4348 89
imp 4347 4349
imp 4350 89
imp 2532 1341
imp 4352 89
imp 4353 89
imp 731 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 2572 363
all 4363
imp 379 4364
all 4365
imp 4366 89
imp 4362 4367
imp 4368 89
imp 4369 2278
imp 2278 4369
imp 4371 89
imp 4370 4372
imp 4373 89
all 4374
imp 1321 3067
all 4376
all 4377
imp 4378 1341
imp 4379 89
imp 4380 89
imp 731 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 897 2494
all 4390
all 4391
imp 4392 917
imp 4393 89
imp 4394 89
imp 731 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 363
all 4404
imp 379 4405
all 4406
imp 4407 89
imp 4389 4408
imp 4409 89
= 690 1381
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 1379 4415
imp 4416 89
imp 511 3067
all 4418
all 4419
imp 4420 1407
imp 4421 89
imp 4422 89
imp 731 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4417 4432
imp 4433 89
imp 4410 4434
imp 4434 4410
imp 4436 89
imp 4435 4437
imp 4438 89
all 4439
all 4440
spec 1429 127 1780
spec 4441 112 4442
spec 4375 17 4443
spec 4351 1 4444
mp 4311 1780 1780
intro 4446
intro 4447
mp 4314 4445 4448
intro 4449
dne 4450
mp 1542 4451 1780
mp 3856 4310 4452
intro 4453
mp 3839 1780 1780
intro 4455
intro 4456
mp 3841 1780 4457
intro 4458
dne 4459
mp 3839 4454 4460
intro 4461
mp 2117 1780 1780
intro 4463
intro 4464
mp 3841 1780 4465
intro 4466
dne 4467
mp 2117 4462 4468
intro 4469
imp 1510 3842
imp 3842 1510
imp 4472 89
imp 4471 4473
spec 4351 5 4444
mp 4471 1780 1780
intro 4476
intro 4477
mp 4474 4475 4478
intro 4479
dne 4480
mp 1510 4481 1780
mp 3842 4470 4482
intro 4483
intro 4484
gen 4485
gen 4486
gen 4487
gen 4488
gen 4489
mp 1549 3815 4490
intro 4491
imp 204 89
spec 559 1 1780
spec 558 5 4494
mp 4493 4495 1780
mp 186 1780 4496
intro 4497
dne 4498
intro 4499
gen 4500
gen 4501
mp 1434 4492 4502
intro 4503
imp 2105 89
all 4505
imp 4079 89
all 4507
imp 4508 89
imp 683 3713
all 4510
all 4511
imp 4512 868
imp 4513 89
imp 4514 89
imp 731 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
all 4526
spec 971 112 1780
spec 4527 17 4528
spec 4509 1 4529
+ 1 51
+ 17 51
= 4531 4532
= 8 113
= 5 112
imp 4534 4535
spec 40 1 1780
spec 39 17 4537
spec 4536 51 4538
+ 5 51
= 4540 1
= 6 1
= 283 1
+ 51 17
+ 112 51
= 1 4545
+ 1 112
= 113 4547
spec 15 17 1780
spec 4548 51 4549
refl 4532
law 4551
subst 4546 4532 4544 4550 4552
= 4545 1
+ 17 0
s 4555
+ 112 0
s 4557
= 4558 193
add0 17
law 4560
refl 4556
law 4562
subst 4559 4555 17 4561 4563
addS 17 0
law 4565
subst 4554 4556 168 4564 4566
subst 4546 4532 168 4567 4552
subst 4543 4532 4544 4550 4568
subst 4543 4544 4532 4553 4569
= 1 283
= 168 193
imp 2117 4572
imp 2117 89
= 168 1
imp 4574 4575
imp 4576 89
imp 4573 4577
imp 1297 1117
imp 4579 89
imp 4580 89
imp 731 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4149 1160
imp 4590 89
imp 4591 89
imp 731 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4255 1172
imp 4255 89
imp 4602 1174
imp 4603 89
imp 4601 4604
imp 4605 89
imp 4600 4606
imp 4589 4607
imp 3935 1238
imp 4609 89
imp 4610 89
imp 731 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
= 665 3144
imp 4620 89
all 4621
imp 4622 89
+ 3149 112
= 17 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4623 4629
imp 4630 89
imp 4631 89
imp 4178 4632
imp 4633 89
imp 4634 89
imp 731 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
* 561 512
s 4644
= 737 4645
imp 4646 89
all 4647
imp 4648 89
* 1 4645
+ 4650 51
= 519 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4649 4656
imp 4657 89
imp 4658 1172
imp 4658 89
imp 4660 1174
imp 4661 89
imp 4659 4662
imp 4663 89
imp 4643 4664
imp 4619 4665
all 4666
imp 1140 1648
all 4668
all 4669
imp 4670 1160
imp 4671 89
imp 4672 89
imp 731 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
* 283 519
s 4682
= 737 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 51
= 690 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
imp 4696 1172
imp 4696 89
imp 4698 1174
imp 4699 89
imp 4697 4700
imp 4701 89
imp 4681 4702
imp 2379 4703
all 4704
all 4705
imp 1140 2458
all 4707
all 4708
imp 4709 1160
imp 4710 89
imp 4711 89
imp 731 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
= 811 1080
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 1079 4725
imp 4726 89
imp 4727 1172
imp 4727 89
imp 4729 1174
imp 4730 89
imp 4728 4731
imp 4732 89
imp 4720 4733
imp 2472 4734
all 4735
all 4736
all 4737
spec 1184 127 1780
spec 4738 112 4739
spec 4706 5 4740
spec 4667 1 4741
spec 4608 168 4742
mp 2105 4743 1780
mp 1462 1780 1780
intro 4745
intro 4746
mp 1509 1780 4747
intro 4748
dne 4749
mp 1462 4744 4750
mp 4573 1780 1780
intro 4752
intro 4753
mp 4578 4751 4754
intro 4755
dne 4756
mp 4576 1780 1780
intro 4758
intro 4759
mp 4578 4751 4760
intro 4761
dne 4762
mp 4574 4763 1780
refl 168
law 4765
subst 4571 168 1 4764 4766
= 5 0
imp 4768 89
imp 3129 89
all 4770
spec 337 5 1780
= 0 5
imp 4773 89
= 2 17
imp 4775 89
all 4776
imp 4777 89
= 0 1
imp 4779 89
imp 4780 229
imp 97 4781
spec 210 0 1780
spec 4782 5 4783
spec 97 5 1780
mp 4778 4784 4785
refl 0
law 4787
subst 191 0 5 1780 4788
mp 4768 1780 4789
intro 4790
mp 4774 4786 4791
mp 225 4772 4792
= 25 127
imp 4794 89
all 4795
imp 4796 89
= 562 1327
imp 4798 89
all 4799
imp 4800 89
+ 1332 127
= 17 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4801 4807
imp 4808 89
imp 4809 89
imp 1614 4810
imp 4811 89
imp 4812 89
imp 731 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 1566 4327
all 4822
imp 4823 89
imp 4173 4824
mp 4823 1780 1780
intro 4826
intro 4827
mp 4825 1780 4828
intro 4829
dne 4830
spec 4822 1 4831
= 1 112
refl 17
law 4834
subst 4833 17 193 1780 4835
spec 92 193 1780
subst 186 193 17 4836 4837
mp 423 4832 4838
spec 1504 5 4839
subst 3103 17 193 1780 1780
mp 4821 4840 4841
mp 4797 1780 4842
intro 4843
gen 4844
mp 4771 4793 4845
intro 4846
dne 4847
mp 264 1780 4848
intro 4849
= 2 112
imp 4851 89
all 4852
imp 4853 89
= 25 0
imp 4855 89
all 4856
imp 4857 89
imp 97 108
imp 4858 4859
spec 124 0 2187
spec 4860 17 4861
spec 110 1 1780
spec 109 0 4863
imp 735 1219
all 4865
all 4866
imp 4867 1007
imp 4868 89
imp 4869 89
imp 731 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 191
= 1469 977
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 976 4884
imp 4885 89
imp 4886 768
imp 4886 89
imp 4888 782
imp 4889 89
imp 4887 4890
imp 4891 89
imp 325 4892
imp 735 4893
all 4894
all 4895
imp 4896 1007
imp 4897 89
imp 4898 89
imp 731 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 191
all 4908
spec 1021 127 1780
spec 4909 112 4910
spec 4879 1 4911
subst 1595 5 0 1780 1780
mp 2963 4912 4913
mp 191 4864 4914
mp 2055 4862 4915
spec 97 17 1780
mp 4854 4916 4917
mp 264 1780 4918
intro 4919
mp 4769 4850 4920
intro 4921
dne 4922
subst 363 1 168 4767 4923
mp 3863 3864 4924
intro 4925
dne 4926
mp 2117 1780 4927
intro 4928
mp 4574 4929 4464
intro 4930
dne 4931
mp 2117 4757 4932
subst 4571 168 193 4933 4766
subst 4542 168 4532 4570 4934
spec 15 1 1780
spec 14 51 4936
= 1 4540
+ 1 0
s 4939
+ 5 0
s 4941
= 4942 193
add0 1
law 4944
refl 4940
law 4946
subst 4943 4939 1 4945 4947
addS 1 0
law 4949
subst 4541 4940 193 4948 4950
refl 4531
law 4952
subst 4938 4531 193 4951 4953
subst 4542 4531 216 4937 4954
refl 193
law 4956
subst 1172 193 216 4955 4957
subst 4541 216 193 4958 4937
subst 4541 193 4532 4935 4959
mp 4533 4539 4960
subst 1308 1 17 4961 1780
mp 3839 4463 4962
intro 4963
intro 4964
mp 2117 4965 4932
mp 3842 1780 4966
intro 4967
gen 4968
mp 4506 4530 4969
intro 4970
dne 4971
intro 4972
mp 1422 1780 4973
all 4092
= 519 884
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 883 4980
imp 4981 89
imp 897 3713
all 4983
all 4984
imp 4985 949
imp 4986 89
imp 4987 89
imp 731 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4982 4996
imp 4523 4997
all 4998
all 4999
spec 965 112 1780
spec 5000 17 5001
spec 4975 1 5002
spec 2130 5 5003
mp 1418 5004 1780
mp 1388 5005 1780
mp 1352 1780 5006
= 2596 1050
imp 5008 89
all 5009
imp 5010 89
+ 1055 512
= 17 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5011 5017
imp 5018 89
imp 5019 89
imp 1297 5020
imp 5021 89
imp 5022 89
imp 731 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 2290 1648
all 5032
all 5033
imp 5034 3482
imp 5035 89
imp 5036 89
imp 731 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 108
imp 3976 5046
all 5047
imp 3174 2417
all 5049
all 5050
imp 5051 4222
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
imp 5062 4018
all 5063
all 5064
imp 2943 5065
imp 1196 2664
all 5067
all 5068
imp 5069 1238
imp 5070 89
imp 5071 89
imp 731 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 1026 2664
all 5081
all 5082
imp 5083 1064
imp 5084 89
imp 5085 89
imp 731 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 108
imp 5080 5095
all 5096
all 5097
imp 108 5098
all 5099
imp 1196 2734
all 5101
all 5102
imp 5103 1238
imp 5104 89
imp 5105 89
imp 731 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 1026 2734
all 5115
all 5116
imp 5117 1064
imp 5118 89
imp 5119 89
imp 731 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 108
imp 5114 5129
all 5130
all 5131
imp 108 5132
all 5133
all 5134
spec 1316 364 1780
spec 5135 127 5136
spec 5100 6 5137
spec 5066 17 5138
mp 828 5139 1780
spec 5048 1 5140
spec 3948 112 5141
mp 1366 5142 1780
mp 5031 5143 1780
intro 5144
gen 5145
intro 5146
gen 5147
mp 1370 5007 5148
intro 5149
intro 5150
mp 1418 1780 1780
intro 5152
intro 5153
mp 1420 1780 5154
intro 5155
dne 5156
mp 1418 5151 5157
intro 5158
mp 1388 1780 1780
intro 5160
intro 5161
mp 1420 1780 5162
intro 5163
dne 5164
mp 1388 5159 5165
intro 5166
mp 1421 5167 1780
intro 5168
mp 1423 4974 5169
intro 5170
gen 5171
gen 5172
gen 5173
gen 5174
mp 1430 4504 5175
intro 5176
+ 811 364
= 169 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 1485
all 5183
all 5184
+ 519 112
s 5186
* 5187 5
s 5188
= 562 5189
imp 5190 89
all 5191
imp 5192 89
* 1 5189
+ 5194 127
= 17 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 5193 5200
imp 5201 89
imp 5202 89
imp 5185 5203
imp 5204 89
imp 5205 89
imp 731 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
= 2210 2295
imp 5215 89
all 5216
imp 5217 89
+ 2300 364
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 5226 89
imp 2293 5227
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
= 2596 3237
imp 5239 89
all 5240
imp 5241 89
+ 3242 512
= 17 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5242 5248
imp 5249 89
imp 5250 89
imp 3235 5251
imp 5252 89
imp 5253 89
imp 731 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
+ 1203 512
= 169 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 1648
all 5268
all 5269
+ 690 127
s 5271
* 5272 5
s 5273
= 665 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 112
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
imp 5287 89
imp 5270 5288
imp 5289 89
imp 5290 89
imp 731 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 635
imp 5262 5300
= 169 1469
imp 5302 89
all 5303
imp 5304 89
imp 5305 2417
all 5306
all 5307
* 3170 5
s 5309
= 562 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 127
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
imp 5323 89
imp 5308 5324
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
+ 1469 519
= 169 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 2417
all 5341
all 5342
s 5178
* 5344 5
s 5345
= 665 5346
imp 5347 89
all 5348
imp 5349 89
* 1 5346
+ 5351 112
= 17 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5350 5357
imp 5358 89
imp 5359 89
imp 5343 5360
imp 5361 89
imp 5362 89
imp 731 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 108
imp 5335 5372
all 5373
= 169 1632
imp 5375 89
all 5376
imp 5377 89
imp 5378 2664
all 5379
all 5380
* 3263 5
s 5382
= 562 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 127
= 17 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
imp 5396 89
imp 5381 5397
imp 5398 89
imp 5399 89
imp 731 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
+ 1632 519
= 169 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 2664
all 5414
all 5415
+ 1203 364
s 5417
* 5418 5
s 5419
= 665 5420
imp 5421 89
all 5422
imp 5423 89
* 1 5420
+ 5425 112
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5424 5431
imp 5432 89
imp 5433 89
imp 5416 5434
imp 5435 89
imp 5436 89
imp 731 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 108
imp 5408 5446
all 5447
all 5448
* 168 2480
s 5450
= 737 5451
imp 5452 89
all 5453
imp 5454 89
* 1 5451
+ 5456 51
= 2720 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5455 5462
imp 5463 89
imp 5464 768
imp 5464 89
imp 5466 782
imp 5467 89
imp 5465 5468
imp 5469 89
imp 325 5470
imp 1196 5471
all 5472
all 5473
imp 5474 1238
imp 5475 89
imp 5476 89
imp 731 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 1254 5471
all 5486
all 5487
imp 5488 1275
imp 5489 89
imp 5490 89
imp 731 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 108
imp 5485 5500
all 5501
all 5502
all 5503
v n16
= 5505 1205
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 1202 5510
imp 5511 89
imp 5512 768
imp 5512 89
imp 5514 782
imp 5515 89
imp 5513 5516
imp 5517 89
imp 325 5518
imp 1196 5519
all 5520
all 5521
imp 5522 1238
imp 5523 89
imp 5524 89
imp 731 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 1254 5519
all 5534
all 5535
imp 5536 1275
imp 5537 89
imp 5538 89
imp 731 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 108
imp 5533 5548
all 5549
all 5550
all 5551
all 5552
spec 1293 512 1780
spec 5553 364 5554
spec 5504 127 5555
spec 5449 1 5556
spec 5374 17 5557
spec 5301 5 5558
mp 5238 5559 1780
imp 2342 2223
imp 5561 89
imp 5562 89
imp 731 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
= 1 475
refl 128
law 5573
subst 5572 128 112 1780 5574
subst 5571 112 128 5575 1780
mp 5214 5560 5576
mp 117 1780 5577
intro 5578
gen 5579
mp 131 1780 5580
intro 5581
dne 5582
intro 5583
intro 5584
gen 5585
gen 5586
intro 5587
gen 5588
gen 5589
gen 5590
gen 5591
mp 1317 5177 5592
intro 5593
+ 690 1136
= 169 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 1219
all 5600
all 5601
+ 512 563
s 5603
* 5604 5
s 5605
= 665 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 112
= 17 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 5619 89
imp 5602 5620
imp 5621 89
imp 5622 89
imp 731 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 108
imp 1249 5632
all 5633
all 5634
imp 1290 5635
all 5636
+ 519 0
= 169 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 1045
all 5643
all 5644
+ 364 0
s 5646
* 5647 5
s 5648
= 665 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 112
= 17 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
imp 5662 89
imp 5645 5663
imp 5664 89
imp 5665 89
imp 731 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 108
imp 1128 5675
all 5676
all 5677
ind 1290
imp 3131 121
spec 110 5 1780
spec 5680 1 5681
= 2210 1224
imp 5683 89
all 5684
imp 5685 89
+ 1229 364
= 17 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 5686 5692
imp 5693 89
imp 5694 89
imp 1222 5695
imp 5696 89
imp 5697 89
imp 731 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 3034 3131
imp 5706 5707
imp 3493 104
imp 2320 5709
all 5710
imp 3987 104
imp 2379 5712
all 5713
all 5714
imp 2461 1064
imp 5716 89
imp 5717 89
imp 731 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 104
imp 2472 5727
all 5728
all 5729
all 5730
spec 1134 127 1780
spec 5731 112 5732
spec 5715 17 5733
spec 5711 5 5734
spec 5708 1 5735
mp 1128 5736 1780
subst 1595 4555 17 4561 1780
mp 1075 5737 5738
mp 104 5682 5739
intro 5740
intro 5741
gen 5742
gen 5743
mp 5678 5679 5744
+ 811 690
= 169 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 1485
all 5751
all 5752
+ 519 512
s 5754
* 5755 5
s 5756
= 665 5757
imp 5758 89
all 5759
imp 5760 89
* 1 5757
+ 5762 112
= 17 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
imp 5770 89
imp 5753 5771
imp 5772 89
imp 5773 89
imp 731 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 683 1648
all 5785
all 5786
imp 5787 868
imp 5788 89
imp 5789 89
imp 731 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
+ 112 17
imp 683 2705
all 5803
all 5804
imp 5805 868
imp 5806 89
imp 5807 89
imp 731 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
all 5819
spec 971 364 1780
spec 5820 127 5821
spec 5801 5802 5822
= 128 17
imp 5824 89
all 5825
imp 5826 89
imp 108 635
imp 5827 5828
= 3584 17
imp 5830 89
all 5831
imp 5832 89
= 3584 5
imp 5834 89
all 5835
imp 5836 89
imp 108 5837
imp 5833 5838
all 5839
spec 125 17 1780
spec 5840 1 5841
spec 5829 5 5842
+ 1203 811
= 169 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 1648
all 5849
all 5850
s 1250
* 5852 5
s 5853
= 665 5854
imp 5855 89
all 5856
imp 5857 89
* 1 5854
+ 5859 112
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5858 5865
imp 5866 89
imp 5867 89
imp 5851 5868
imp 5869 89
imp 5870 89
imp 731 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 635
imp 5262 5880
+ 1469 1203
= 169 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 2417
all 5887
all 5888
s 5746
* 5890 5
s 5891
= 665 5892
imp 5893 89
all 5894
imp 5895 89
* 1 5892
+ 5897 112
= 17 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5896 5903
imp 5904 89
imp 5905 89
imp 5889 5906
imp 5907 89
imp 5908 89
imp 731 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 108
imp 5335 5918
all 5919
spec 5920 17 1780
spec 5881 1 5921
mp 5238 5922 1780
mp 5782 5923 1780
mp 121 5843 5924
= 169 5890
imp 5926 89
all 5927
imp 5928 89
imp 5929 1485
all 5930
all 5931
s 5755
* 5933 5
s 5934
= 562 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 127
= 17 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 5948 89
imp 5932 5949
imp 5950 89
imp 5951 89
imp 731 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
= 562 5854
imp 5961 89
all 5962
imp 5963 89
+ 5859 127
= 17 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5964 5970
imp 5971 89
imp 5972 89
imp 5851 5973
imp 5974 89
imp 5975 89
imp 731 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
s 5844
= 169 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 1648
all 5990
all 5991
s 5852
* 5993 5
s 5994
= 665 5995
imp 5996 89
all 5997
imp 5998 89
* 1 5995
+ 6000 112
= 17 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 5999 6006
imp 6007 89
imp 6008 89
imp 5992 6009
imp 6010 89
imp 6011 89
imp 731 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 108
imp 5984 6021
= 562 5892
imp 6023 89
all 6024
imp 6025 89
+ 5897 127
= 17 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 6026 6032
imp 6033 89
imp 6034 89
imp 5889 6035
imp 6036 89
imp 6037 89
imp 731 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
s 5882
= 169 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 2417
all 6052
all 6053
s 5890
* 6055 5
s 6056
= 665 6057
imp 6058 89
all 6059
imp 6060 89
* 1 6057
+ 6062 112
= 17 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6061 6068
imp 6069 89
imp 6070 89
imp 6054 6071
imp 6072 89
imp 6073 89
imp 731 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 108
imp 6046 6083
all 6084
imp 5083 1117
imp 6086 89
imp 6087 89
imp 731 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 1140 2664
all 6097
all 6098
imp 6099 1160
imp 6100 89
imp 6101 89
imp 731 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 108
imp 6096 6111
all 6112
all 6113
+ 127 112
= 2720 1031
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 1030 6120
imp 6121 89
imp 6122 768
imp 6122 89
imp 6124 782
imp 6125 89
imp 6123 6126
imp 6127 89
imp 325 6128
imp 1026 6129
all 6130
all 6131
imp 6132 1117
imp 6133 89
imp 6134 89
imp 731 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 1140 6129
all 6144
all 6145
imp 6146 1160
imp 6147 89
imp 6148 89
imp 731 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 108
imp 6143 6158
all 6159
all 6160
all 6161
spec 1191 512 1780
spec 6162 364 6163
spec 6114 6115 6164
spec 6085 1 6165
spec 6022 5 6166
mp 5782 6167 1780
+ 127 283
s 6115
+ 364 561
= 6171 1
+ 112 127
+ 51 6173
+ 364 127
s 6175
= 1 6176
= 6176 1
+ 6173 51
+ 127 364
+ 6180 51
= 6181 1
+ 51 127
+ 112 6183
+ 127 216
+ 51 128
= 6185 6186
+ 364 8
+ 5 3584
= 6188 6189
all 6190
spec 34 112 1780
spec 6191 51 6192
spec 6187 127 6193
+ 127 51
+ 112 6195
+ 364 51
+ 127 6197
= 6198 128
+ 1 364
= 3584 6200
spec 15 127 1780
spec 6201 51 6202
refl 6196
law 6204
subst 6199 6195 6183 6203 6205
+ 6180 1
+ 127 3584
= 6207 6208
+ 475 1
= 6210 6188
all 6211
spec 23 112 1780
spec 6212 127 6213
spec 6209 51 6214
subst 6182 6196 6184 6206 6215
subst 6182 6184 6174 6194 6216
s 6173
= 1 6181
+ 6173 0
s 6220
+ 6180 0
s 6222
= 6223 193
add0 6173
law 6225
refl 6221
law 6227
subst 6224 6220 6173 6226 6228
addS 6173 0
law 6230
subst 6182 6221 6218 6229 6231
refl 6179
law 6233
subst 6219 6179 6218 6232 6234
= 6176 193
spec 6201 112 6202
refl 6170
law 6238
subst 6236 6115 6173 6237 6239
subst 6178 6218 6179 6235 6240
subst 6178 6179 6174 6217 6241
subst 6177 6170 6174 6242 6239
+ 51 112
+ 127 6244
+ 364 6183
= 6246 1
+ 51 6115
+ 51 6175
= 6249 216
refl 6248
law 6251
subst 6250 6115 6173 6237 6252
+ 364 216
+ 51 3584
= 6254 6255
+ 512 8
+ 5 3589
= 6257 6258
all 6259
spec 34 127 1780
spec 6260 51 6261
spec 6256 112 6262
subst 6247 6248 6174 6253 6263
= 6171 3584
= 561 1
+ 1 127
= 128 6267
spec 15 112 1780
spec 6268 51 6269
= 1 6195
= 6195 1
+ 127 0
s 6273
= 6274 193
add0 112
law 6276
refl 4558
law 6278
subst 6275 4557 112 6277 6279
addS 112 0
law 6281
subst 6272 4558 283 6280 6282
refl 4545
law 6284
subst 6271 4545 283 6283 6285
subst 6266 4545 6244 6270 6286
refl 6169
law 6288
subst 6265 283 6244 6287 6289
subst 6172 6245 6174 6264 6290
subst 6172 6174 6170 6243 6291
subst 5571 6169 6170 6292 1780
mp 5960 6168 6293
mp 204 5925 6294
mp 117 1780 6295
intro 6296
gen 6297
mp 5784 5823 6298
intro 6299
dne 6300
intro 6301
intro 6302
gen 6303
gen 6304
intro 6305
gen 6306
mp 5637 5745 6307
gen 6308
gen 6309
gen 6310
mp 1294 5594 6311
intro 6312
imp 3142 4632
imp 6314 89
imp 6315 89
imp 731 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
= 1 168
imp 3127 6325
imp 3128 3494
imp 6327 89
imp 6326 6328
imp 6329 89
imp 6324 6330
imp 5706 6331
all 3228
spec 4706 17 4740
spec 6333 5 6334
spec 6332 1 6335
mp 1128 6336 1780
mp 1171 6337 1780
mp 1175 1780 1780
intro 6339
intro 6340
mp 1177 6338 6341
intro 6342
dne 6343
mp 1089 6344 1780
refl 1
law 6346
subst 1174 1 5 6345 6347
mp 104 5682 6348
mp 108 1780 6349
intro 6350
= 113 283
imp 6352 89
all 6353
imp 6354 89
imp 2943 121
imp 6355 6356
all 5829
spec 125 5 1780
spec 6358 6 6359
spec 6357 1 6360
mp 2184 6361 2191
imp 4575 2943
spec 110 6 1780
spec 6363 1 6364
mp 1173 1780 1780
intro 6366
intro 6367
mp 1177 6338 6368
intro 6369
dne 6370
mp 1087 6371 1780
subst 1174 1 6 6372 6347
mp 4542 6365 6373
mp 186 6362 6374
mp 108 1780 6375
intro 6376
mp 1089 6351 6377
intro 6378
dne 6379
intro 6380
intro 6381
gen 6382
gen 6383
gen 6384
gen 6385
gen 6386
mp 1192 6313 6387
intro 6388
= 1325 1146
imp 6390 89
all 6391
imp 6392 89
+ 1151 561
= 17 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
imp 6401 89
imp 1143 6402
imp 6403 89
imp 6404 89
imp 731 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 3142 3965
imp 6414 89
imp 6415 89
imp 731 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6324 104
imp 6424 6425
imp 3177 4222
imp 6427 89
imp 6428 89
imp 731 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 3205 104
imp 6437 6438
all 6439
spec 5715 168 5733
spec 6440 1 6441
spec 6426 6 6442
mp 1171 6443 1780
= 936 3144
imp 6445 89
all 6446
imp 6447 89
+ 3149 283
= 17 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6448 6454
imp 6455 89
imp 6456 89
imp 3142 6457
imp 6458 89
imp 6459 89
imp 731 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 3127 6468
imp 3034 6469
spec 4106 17 4133
spec 6470 5 6471
mp 1128 6472 1780
mp 1087 6473 1780
mp 6413 6444 6474
intro 6475
mp 1173 1780 6476
spec 6426 5 6442
mp 1171 6478 1780
imp 3128 6324
imp 3034 6480
imp 986 1499
imp 3050 6482
all 6483
imp 4113 89
imp 4116 917
imp 6486 89
imp 6487 89
imp 731 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6485 6496
imp 3081 6497
all 6498
all 6499
spec 933 127 1780
spec 6500 112 6501
spec 6484 17 6502
spec 6481 5 6503
mp 1128 6504 1780
mp 1089 6505 1780
mp 2875 6479 6506
intro 6507
mp 1175 6477 6508
intro 6509
intro 6510
intro 6511
gen 6512
gen 6513
gen 6514
gen 6515
gen 6516
mp 1185 6389 6517
intro 6518
imp 1171 104
imp 2875 6520
all 6521
all 6522
imp 1132 6523
all 6524
imp 2893 1007
imp 6526 89
imp 6527 89
imp 731 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 104
imp 2917 6537
all 6538
all 6539
ind 1132
spec 2964 1 2996
mp 6536 6542 1780
subst 1174 1 0 6543 6347
subst 3131 0 1 6544 2998
intro 6545
intro 6546
gen 6547
gen 6548
mp 6540 6541 6549
imp 3134 89
imp 6551 89
imp 3034 6552
imp 6553 89
imp 6554 89
all 6555
imp 3220 194
imp 3222 104
imp 6558 89
imp 6557 6559
imp 6560 89
imp 6561 89
imp 3493 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6324 6567
imp 4696 194
imp 4698 104
imp 6570 89
imp 6569 6571
imp 6572 89
imp 6573 89
imp 3987 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 1499 6579
all 6580
imp 4727 194
imp 4729 104
imp 6583 89
imp 6582 6584
imp 6585 89
imp 6586 89
imp 5726 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6496 6592
all 6593
all 6594
spec 1103 127 1780
spec 6595 112 6596
spec 6581 17 6597
spec 6568 5 6598
mp 2875 6599 1780
imp 3220 3129
imp 3222 3131
imp 6602 89
imp 6601 6603
imp 6604 89
imp 6605 89
imp 3493 6606
imp 6607 89
imp 6608 89
all 6609
= 665 3237
imp 6611 89
all 6612
imp 6613 89
+ 3242 112
= 17 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6614 6620
imp 6621 89
imp 6622 89
imp 3235 6623
imp 6624 89
imp 6625 89
imp 731 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 3313 194
imp 3315 104
imp 6636 89
imp 6635 6637
imp 6638 89
imp 6639 89
imp 6634 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 3205 6645
imp 3365 194
imp 3367 104
imp 6648 89
imp 6647 6649
imp 6650 89
imp 6651 89
imp 4017 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 1662 6657
all 6658
imp 897 2705
all 6660
all 6661
imp 6662 917
imp 6663 89
imp 6664 89
imp 731 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 3392 1064
imp 6674 89
imp 6675 89
imp 731 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 3424 194
imp 3426 104
imp 6686 89
imp 6685 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6673 6695
all 6696
all 6697
spec 1103 364 1780
spec 6698 127 6699
spec 6659 112 6700
spec 6646 5 6701
mp 6424 6702 1780
= 112 17
= 127 1
mp 6602 1780 1780
intro 6706
intro 6707
mp 6604 1780 6708
intro 6709
dne 6710
mp 3222 6711 1780
subst 4833 17 1 6712 4835
= 2210 3237
imp 6714 89
all 6715
imp 6716 89
+ 3242 364
= 17 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6717 6723
imp 6724 89
imp 6725 89
imp 3235 6726
imp 6727 89
imp 6728 89
imp 731 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6634 3131
imp 6737 6738
= 665 5310
imp 6740 89
all 6741
imp 6742 89
+ 5315 112
= 17 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 6743 6749
imp 6750 89
imp 6751 89
imp 5308 6752
imp 6753 89
imp 6754 89
imp 731 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 104
imp 5335 6764
all 6765
spec 6766 5 1780
spec 6739 1 6767
mp 2320 6768 1780
mp 3493 6769 1780
subst 3131 1 17 6713 6770
= 112 6
imp 3220 6772
= 112 5
imp 3222 6774
imp 6775 89
imp 6773 6776
mp 6775 1780 1780
intro 6778
intro 6779
mp 6777 1780 6780
intro 6781
dne 6782
mp 3222 6783 1780
subst 6705 5 17 6771 6784
mp 6704 1780 6785
intro 6786
mp 6601 1780 1780
intro 6788
intro 6789
mp 6604 1780 6790
intro 6791
dne 6792
mp 3220 6793 1780
subst 4833 17 193 6794 4835
refl 6
law 6796
subst 4572 5 1 6770 6797
subst 4575 193 17 6795 6798
mp 6773 1780 1780
intro 6800
intro 6801
mp 6777 1780 6802
intro 6803
dne 6804
mp 3220 6805 1780
subst 6705 6 17 6799 6806
mp 6704 1780 6807
intro 6808
mp 3222 6787 6809
intro 6810
dne 6811
intro 6812
mp 6605 1780 1780
intro 6814
intro 6815
mp 6607 1780 6816
intro 6817
dne 6818
mp 6605 6813 6819
intro 6820
mp 3493 1780 1780
intro 6822
intro 6823
mp 6607 1780 6824
intro 6825
dne 6826
mp 3493 6821 6827
intro 6828
mp 6608 6829 1780
mp 6704 1780 6830
intro 6831
gen 6832
mp 6610 6703 6833
intro 6834
dne 6835
intro 6836
mp 6551 1780 1780
intro 6838
intro 6839
mp 6553 1780 6840
intro 6841
dne 6842
mp 6551 6837 6843
intro 6844
mp 3034 1780 1780
intro 6846
intro 6847
mp 6553 1780 6848
intro 6849
dne 6850
mp 3034 6845 6851
intro 6852
mp 6554 6853 1780
mp 37 1780 6854
intro 6855
gen 6856
mp 6556 6600 6857
intro 6858
dne 6859
intro 6860
intro 6861
gen 6862
gen 6863
intro 6864
gen 6865
mp 6525 6550 6866
gen 6867
gen 6868
mp 1135 6519 6869
intro 6870
imp 6556 89
= 112 193
imp 3220 6873
= 112 1
imp 3222 6875
imp 6876 89
imp 6874 6877
imp 6878 89
imp 6879 89
imp 3493 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
* 563 17
s 6886
= 7 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 5
= 112 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
imp 6900 89
all 6901
= 364 318
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 307 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
all 6912
spec 335 5 1780
spec 6913 1 6914
spec 333 112 6915
= 127 193
imp 3313 6917
imp 3315 6705
imp 6919 89
imp 6918 6920
imp 6921 89
imp 6922 89
imp 6634 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
spec 6926 1 1780
= 127 724
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 722 6934
imp 6935 89
= 512 318
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 307 6941
imp 6942 89
= 512 761
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 759 6948
imp 6949 89
imp 1212 6950
= 512 775
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 774 6956
imp 6957 89
imp 1214 6958
imp 6959 89
imp 6951 6960
imp 6961 89
imp 6943 6962
imp 1196 6963
all 6964
all 6965
= 169 1224
imp 6967 89
all 6968
imp 6969 89
+ 1229 17
= 127 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6970 6976
imp 6977 89
imp 6978 89
imp 6966 6979
imp 6980 89
imp 6981 89
imp 6936 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
spec 3491 17 1780
* 51 17
s 6989
= 216 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 0
= 112 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
* 753 127
s 7004
= 752 7005
imp 7006 89
all 7007
imp 7008 89
* 1 7005
+ 7010 6
= 364 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7009 7016
imp 7017 89
imp 1038 7018
= 7 7005
imp 7020 89
all 7021
imp 7022 89
+ 7010 5
= 364 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 1040 7031
imp 7032 89
imp 7019 7033
imp 7034 89
imp 835 7035
imp 1026 7036
all 7037
all 7038
imp 7039 6901
imp 7040 89
imp 7041 89
imp 7003 7042
imp 7043 89
spec 6985 5 1780
mp 7003 1780 1780
= 665 3135
imp 7047 89
all 7048
imp 7049 89
= 7 384
imp 7051 89
all 7052
imp 7053 89
+ 4247 5
= 512 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
* 283 811
s 7063
= 737 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 51
= 1203 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
* 935 364
s 7078
= 752 7079
imp 7080 89
all 7081
imp 7082 89
* 1 7079
+ 7084 6
= 512 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7083 7090
imp 7091 89
imp 7077 7092
imp 7077 89
= 7 7079
imp 7095 89
all 7096
imp 7097 89
+ 7084 5
= 512 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 7094 7106
imp 7107 89
imp 7093 7108
imp 7109 89
imp 7062 7110
imp 7050 7111
* 753 512
s 7113
= 752 7114
imp 7115 89
all 7116
imp 7117 89
* 1 7114
+ 7119 6
= 519 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7118 7125
imp 7126 89
imp 1478 7127
= 7 7114
imp 7129 89
all 7130
imp 7131 89
+ 7119 5
= 519 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 1480 7140
imp 7141 89
imp 7128 7142
imp 7143 89
imp 528 7144
imp 3174 7145
all 7146
spec 7147 5 1780
spec 7112 1 7148
+ 519 1
= 7150 1136
imp 7151 89
all 7152
imp 7153 89
= 665 690
imp 7155 89
all 7156
imp 7157 89
+ 690 1
= 7159 5
imp 7160 89
all 7161
imp 7162 89
imp 7163 2943
imp 7158 7164
= 562 17
imp 7166 89
all 7167
imp 7168 89
imp 108 3876
imp 7169 7170
all 7171
spec 125 6 1780
spec 7172 512 7173
spec 7165 893 7174
mp 1026 7175 1780
spec 102 512 1780
mp 7154 7176 7177
mp 1140 7149 7178
mp 835 7179 1780
intro 7180
intro 7181
gen 7182
gen 7183
mp 7039 1780 7184
mp 6900 7185 1780
intro 7186
mp 7041 7046 7187
intro 7188
mp 7044 7045 7189
intro 7190
mp 6987 6988 7191
intro 7192
mp 3493 1780 7193
* 1144 17
s 7195
= 752 7196
imp 7197 89
all 7198
imp 7199 89
* 1 7196
+ 7201 6
= 112 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7200 7207
imp 7208 89
= 562 7196
imp 7210 89
all 7211
imp 7212 89
+ 7201 127
= 112 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
* 2533 112
s 7222
= 2210 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 364
= 127 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
= 7 7223
imp 7237 89
all 7238
imp 7239 89
+ 7228 5
= 127 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 7248 6705
imp 7236 7249
* 3178 127
s 7251
= 169 7252
imp 7253 89
all 7254
imp 7255 89
* 1 7252
+ 7257 17
= 364 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7256 7263
imp 7264 89
= 7 7252
imp 7266 89
all 7267
imp 7268 89
+ 7257 5
= 364 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7269 7275
imp 7276 89
imp 7277 104
imp 7265 7278
all 7279
= 169 384
imp 7281 89
all 7282
imp 7283 89
+ 4247 17
= 512 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7284 7290
imp 7291 89
imp 7062 104
imp 7292 7293
all 7294
all 7295
= 519 462
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 460 7301
imp 7302 89
= 519 617
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 616 7308
imp 7309 89
imp 7310 104
imp 7303 7311
all 7312
all 7313
all 7314
spec 630 17 1780
spec 7315 5 7316
spec 7296 561 7317
spec 7280 112 7318
spec 7250 193 7319
mp 7221 7320 1780
imp 3220 7209
= 7 7196
imp 7323 89
all 7324
imp 7325 89
+ 7201 5
= 112 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 3222 7334
imp 7335 89
imp 7322 7336
= 2210 563
imp 7338 89
all 7339
imp 7340 89
= 2596 893
imp 7342 89
all 7343
imp 7344 89
* 893 112
s 7346
= 7 7347
imp 7348 89
all 7349
imp 7350 89
* 1 7347
+ 7352 5
= 127 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7351 7358
imp 7359 89
= 752 7223
imp 7361 89
all 7362
imp 7363 89
+ 7228 6
= 127 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7364 7370
imp 7371 89
imp 3313 7372
imp 3315 7248
imp 7374 89
imp 7373 7375
imp 7376 89
imp 7360 7377
imp 7345 7378
imp 1140 7036
all 7380
spec 7381 127 1780
spec 7379 1 7382
spec 92 561 1780
mp 7341 7383 7384
mp 6900 7385 1780
mp 7322 1780 1780
intro 7387
intro 7388
mp 7337 7386 7389
intro 7390
dne 7391
mp 3220 7392 1780
mp 7209 7321 7393
intro 7394
mp 6874 1780 7395
spec 7250 1 7319
mp 7221 7397 1780
mp 7335 1780 1780
intro 7399
intro 7400
mp 7337 7386 7401
intro 7402
dne 7403
mp 3222 7404 1780
mp 7334 7398 7405
intro 7406
mp 6876 7396 7407
intro 7408
mp 6879 7194 7409
intro 7410
mp 6882 6929 7411
intro 7412
mp 6928 1780 7413
intro 7414
gen 7415
mp 6902 6916 7416
intro 7417
dne 7418
intro 7419
mp 916 1780 1780
intro 7421
intro 7422
mp 918 1780 7423
intro 7424
dne 7425
mp 916 7420 7426
intro 7427
mp 900 1780 1780
intro 7429
intro 7430
mp 918 1780 7431
intro 7432
dne 7433
mp 900 7428 7434
intro 7435
mp 919 1780 1780
intro 7437
intro 7438
mp 921 1780 7439
intro 7440
dne 7441
mp 919 7436 7442
intro 7443
mp 731 1780 1780
intro 7445
intro 7446
mp 921 1780 7447
intro 7448
dne 7449
mp 731 7444 7450
intro 7451
mp 922 7452 1780
mp 6885 1780 7453
intro 7454
gen 7455
mp 924 1780 7456
intro 7457
dne 7458
mp 6872 1780 7459
intro 7460
gen 7461
mp 927 1780 7462
intro 7463
dne 7464
intro 7465
gen 7466
gen 7467
gen 7468
gen 7469
mp 1104 6871 7470
intro 7471
= 17 0
= 562 6990
imp 7474 89
all 7475
imp 7476 89
+ 6995 127
= 112 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 7477 7483
imp 7484 89
= 7 6990
imp 7486 89
all 7487
imp 7488 89
+ 6995 5
= 112 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 7497 6875
imp 7485 7498
* 51 112
s 7500
= 169 7501
imp 7502 89
all 7503
imp 7504 89
* 1 7501
+ 7506 17
= 127 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7505 7512
imp 7513 89
= 7 7501
imp 7515 89
all 7516
imp 7517 89
+ 7506 5
= 127 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7518 7524
imp 7525 89
imp 7526 104
imp 7514 7527
all 7528
= 512 462
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 460 7534
imp 7535 89
= 512 617
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 616 7541
imp 7542 89
imp 7543 104
imp 7536 7544
all 7545
all 7546
all 7547
spec 630 5 1780
spec 7548 1 7549
spec 628 0 7550
spec 7529 17 7551
spec 7499 0 7552
mp 1006 7553 1780
mp 731 7554 1780
intro 7555
mp 1006 1780 1780
intro 7557
intro 7558
mp 1008 1780 7559
intro 7560
dne 7561
mp 1006 7556 7562
intro 7563
mp 994 1780 1780
intro 7565
intro 7566
mp 1008 1780 7567
intro 7568
dne 7569
mp 994 7564 7570
intro 7571
mp 1009 1780 1780
intro 7573
intro 7574
mp 1011 1780 7575
intro 7576
dne 7577
mp 1009 7572 7578
intro 7579
mp 1011 1780 7447
intro 7581
dne 7582
mp 731 7580 7583
intro 7584
mp 1012 7585 1780
mp 7473 1780 7586
intro 7587
gen 7588
mp 1014 1780 7589
intro 7590
dne 7591
mp 4768 1780 7592
intro 7593
gen 7594
mp 1017 1780 7595
intro 7596
dne 7597
intro 7598
gen 7599
gen 7600
gen 7601
mp 1022 7472 7602
intro 7603
imp 928 89
all 7605
imp 7606 89
imp 969 7607
all 7608
imp 1018 89
all 7610
imp 7611 89
ind 969
spec 7610 0 1780
mp 802 7614 2089
intro 7615
mp 7612 7613 7616
imp 1171 89
all 7618
imp 7619 89
spec 7618 1 1780
imp 1089 1171
imp 1075 7622
imp 770 1366
imp 4079 7624
all 7625
imp 4982 89
imp 4985 917
imp 7628 89
imp 7629 89
imp 731 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7627 7638
imp 4523 7639
all 7640
all 7641
spec 933 112 1780
spec 7642 17 7643
spec 7626 5 7644
spec 7623 1 7645
mp 879 7646 1780
mp 892 7647 1780
mp 928 7621 7648
intro 7649
mp 7620 1780 7650
intro 7651
spec 7618 193 1780
imp 1143 4268
imp 7654 89
imp 7655 89
imp 731 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 1087 7664
imp 1075 7665
spec 4975 5 5002
spec 7666 1 7667
mp 879 7668 1780
mp 891 7669 1780
mp 960 7653 7670
intro 7671
mp 7620 1780 7672
intro 7673
mp 892 7652 7674
intro 7675
dne 7676
mp 7620 1780 7677
intro 7678
gen 7679
mp 968 1780 7680
intro 7681
dne 7682
intro 7683
gen 7684
mp 7609 7617 7685
gen 7686
gen 7687
mp 972 7604 7688
intro 7689
= 1438 3144
imp 7691 89
all 7692
imp 7693 89
+ 3149 563
= 17 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7694 7700
imp 7701 89
imp 7702 89
imp 3142 7703
imp 7704 89
imp 7705 89
imp 731 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
= 7 381
imp 7715 89
all 7716
imp 7717 89
+ 742 5
= 512 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
imp 7726 325
imp 3139 7727
all 7728
all 7729
imp 7730 89
imp 7702 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 528 325
imp 3174 7739
all 7740
all 7741
imp 7742 89
imp 3193 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
= 811 692
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 689 7756
imp 7757 89
imp 7758 325
imp 683 7759
all 7760
all 7761
imp 7762 89
imp 679 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
all 7771
all 7772
spec 715 5 1780
spec 7773 1 7774
spec 713 283 7775
spec 7751 168 7776
= 2534 3180
imp 7778 89
all 7779
imp 7780 89
+ 3185 893
= 17 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
imp 7789 89
imp 3177 7790
imp 7791 89
imp 7792 89
imp 731 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
+ 3178 1
= 7802 3273
imp 7803 89
all 7804
imp 7805 89
+ 3278 1136
= 17 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 7814 89
imp 3270 7815
imp 7816 89
imp 7817 89
imp 731 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 3313 7702
imp 3315 3157
imp 7828 89
imp 7827 7829
imp 7830 89
= 112 724
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 722 7836
imp 7837 89
= 364 761
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 759 7843
imp 7844 89
imp 1478 7845
= 364 775
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 774 7851
imp 7852 89
imp 1480 7853
imp 7854 89
imp 7846 7855
imp 7856 89
imp 6909 7857
imp 3174 7858
all 7859
all 7860
= 112 7782
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7781 7866
imp 7867 89
imp 7868 89
imp 7861 7869
imp 7870 89
imp 7871 89
imp 7838 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
spec 7824 5 1780
spec 7875 1 1780
= 216 7501
imp 7880 89
all 7881
imp 7882 89
+ 7506 0
= 127 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7883 7889
imp 7890 89
= 216 893
imp 7892 89
all 7893
imp 7894 89
= 216 1136
imp 7896 89
all 7897
imp 7898 89
* 51 127
s 7900
= 7 7901
imp 7902 89
all 7903
imp 7904 89
* 1 7901
+ 7906 5
= 364 7907
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 7905 7912
imp 7913 89
imp 7914 7497
imp 7899 7915
spec 7729 0 1780
spec 7916 0 7917
spec 220 364 1780
mp 7895 7918 7919
mp 7891 7920 1780
mp 731 1780 7921
= 5 519
imp 7923 89
* 753 364
s 7925
= 752 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 6
= 512 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
+ 753 1
= 7940 3135
imp 7941 89
all 7942
imp 7943 89
= 936 3170
imp 7945 89
all 7946
imp 7947 89
* 935 512
s 7949
= 7 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 5
= 519 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
* 935 127
s 7964
= 7 7965
imp 7966 89
all 7967
imp 7968 89
* 1 7965
+ 7970 5
= 364 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7969 7976
imp 7977 89
imp 7963 7978
imp 7948 7979
imp 699 7726
imp 3267 7981
all 7982
spec 7983 6 1780
spec 7980 193 7984
= 936 6
imp 7986 89
all 7987
imp 7988 89
imp 2943 7989
spec 175 6 1780
spec 7990 519 7991
mp 1196 7992 1780
mp 7944 7985 7993
imp 1212 7939
= 7 7926
imp 7996 89
all 7997
imp 7998 89
+ 7931 5
= 512 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7999 8005
imp 8006 89
imp 1214 8007
imp 8008 89
imp 7995 8009
= 665 811
imp 8011 89
all 8012
imp 8013 89
* 283 512
s 8015
= 7 8016
imp 8017 89
all 8018
imp 8019 89
* 1 8016
+ 8021 5
= 519 8022
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 8020 8027
imp 8028 89
* 283 1203
s 8030
= 737 8031
imp 8032 89
all 8033
imp 8034 89
* 1 8031
+ 8036 51
= 1469 8037
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 8035 8042
imp 8043 89
= 752 7950
imp 8045 89
all 8046
imp 8047 89
+ 7955 6
= 519 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8048 8054
imp 8055 89
imp 8044 8056
imp 8044 89
imp 8058 7963
imp 8059 89
imp 8057 8060
imp 8061 89
imp 8029 8062
imp 8014 8063
* 753 519
s 8065
= 752 8066
imp 8067 89
all 8068
imp 8069 89
* 1 8066
+ 8071 6
= 690 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8070 8077
imp 8078 89
imp 1641 8079
= 7 8066
imp 8081 89
all 8082
imp 8083 89
+ 8071 5
= 690 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8084 8090
imp 8091 89
imp 1643 8092
imp 8093 89
imp 8080 8094
imp 8095 89
imp 699 8096
imp 3232 8097
all 8098
spec 8099 5 1780
spec 8064 1 8100
mp 1196 8101 1780
all 7983
s 1469
= 169 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 821
all 8109
all 8110
= 665 3170
imp 8112 89
all 8113
imp 8114 89
imp 624 8029
imp 8115 8116
imp 8111 8117
s 1632
= 169 8119
imp 8120 89
all 8121
imp 8122 89
= 7 1198
imp 8124 89
all 8125
imp 8126 89
+ 1204 5
= 1203 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
imp 8135 699
imp 8123 8136
all 8137
all 8138
imp 7726 699
imp 3267 8140
imp 8139 8141
all 8142
= 7 1464
imp 8144 89
all 8145
imp 8146 89
+ 1470 5
= 1469 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
imp 8155 820
imp 511 8156
all 8157
all 8158
imp 528 820
imp 828 8160
imp 8159 8161
all 8162
all 8163
= 7 1627
imp 8165 89
all 8166
imp 8167 89
+ 1633 5
= 1632 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8168 8174
imp 8175 89
= 1203 521
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 518 8181
imp 8182 89
imp 8176 8183
imp 511 8184
all 8185
all 8186
= 690 643
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 641 8192
imp 8193 89
imp 8194 8135
imp 828 8195
imp 8187 8196
all 8197
all 8198
all 8199
= 7 2396
imp 8201 89
all 8202
imp 8203 89
+ 2402 5
= 2401 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
imp 8212 528
imp 511 8213
all 8214
all 8215
imp 835 8155
imp 828 8217
imp 8216 8218
all 8219
all 8220
all 8221
all 8222
= 2480 813
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 810 8228
imp 8229 89
imp 8230 528
imp 511 8231
all 8232
all 8233
= 1632 521
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 518 8239
imp 8240 89
imp 835 8241
imp 828 8242
imp 8234 8243
all 8244
all 8245
all 8246
all 8247
all 8248
spec 844 364 1780
spec 8249 127 8250
spec 8223 112 8251
spec 8200 17 8252
spec 8164 1136 8253
spec 8143 5 8254
spec 8118 1 8255
mp 8103 8256 1780
mp 3139 8257 1780
mp 325 8258 1780
mp 7726 8102 8259
mp 7995 1780 1780
intro 8261
intro 8262
mp 8010 8260 8263
intro 8264
dne 8265
mp 1212 8266 1780
mp 7939 7994 8267
intro 8268
mp 1213 1780 8269
spec 7980 1 7984
mp 7944 8271 7993
mp 8008 1780 1780
intro 8273
intro 8274
mp 8010 8260 8275
intro 8276
dne 8277
mp 1214 8278 1780
mp 8007 8272 8279
intro 8280
mp 1215 8270 8281
intro 8282
intro 8283
= 25 690
imp 8285 89
all 8286
imp 8287 89
imp 3131 89
imp 8289 2943
imp 121 8290
spec 210 5 1780
spec 8291 519 8292
spec 3503 519 3504
mp 3139 8294 1780
mp 8288 8293 8295
mp 7924 8296 1780
mp 1196 8284 8297
mp 1218 1780 8298
intro 8299
* 6 1203
s 8301
= 737 8302
imp 8303 89
all 8304
imp 8305 89
* 1 8302
+ 8307 51
= 1469 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8306 8313
imp 8314 89
* 751 127
s 8316
= 7940 8317
imp 8318 89
all 8319
imp 8320 89
* 1 8317
+ 8322 168
= 364 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8321 8328
imp 8329 89
imp 8315 8330
imp 8315 89
= 169 8317
imp 8333 89
all 8334
imp 8335 89
+ 8322 17
= 364 8337
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 8336 8342
imp 8343 89
imp 8332 8344
imp 8345 89
imp 8331 8346
imp 8347 89
subst 3494 5 519 1780 3523
* 3170 1203
s 8350
= 737 8351
imp 8352 89
all 8353
imp 8354 89
* 1 8351
+ 8356 51
= 1469 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
s 3170
* 8365 127
s 8366
= 752 8367
imp 8368 89
all 8369
imp 8370 89
* 1 8367
+ 8372 6
= 364 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8371 8378
imp 8379 89
imp 8364 8380
imp 8364 89
= 7 8367
imp 8383 89
all 8384
imp 8385 89
+ 8372 5
= 364 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8382 8394
imp 8395 89
imp 8381 8396
imp 8397 89
* 3135 112
s 8399
= 7 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 5
= 127 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
+ 1136 1
= 8414 8400
imp 8415 89
all 8416
imp 8417 89
+ 8405 519
= 127 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8418 8424
imp 8425 89
+ 3135 1
* 3170 127
s 8428
= 8427 8429
imp 8430 89
all 8431
imp 8432 89
* 1 8429
+ 8434 690
= 364 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8433 8440
imp 8441 89
= 7 8429
imp 8443 89
all 8444
imp 8445 89
+ 8434 5
= 364 8447
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 8446 8452
imp 8453 89
= 519 1
imp 8454 8455
imp 8442 8456
* 3263 364
s 8458
= 169 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 17
= 512 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
= 7 8459
imp 8473 89
all 8474
imp 8475 89
+ 8464 5
= 512 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8484 104
imp 8472 8485
all 8486
= 169 8016
imp 8488 89
all 8489
imp 8490 89
+ 8021 17
= 519 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8491 8497
imp 8498 89
imp 8029 104
imp 8499 8500
all 8501
all 8502
= 690 462
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 460 8508
imp 8509 89
= 690 617
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 616 8515
imp 8516 89
imp 8517 104
imp 8510 8518
all 8519
all 8520
all 8521
spec 630 112 1780
spec 8522 17 8523
spec 8503 519 8524
spec 8487 512 8525
spec 8457 1 8526
* 3135 364
s 8528
= 8414 8529
imp 8530 89
all 8531
imp 8532 89
* 1 8529
+ 8534 519
= 512 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8533 8540
imp 8541 89
= 8427 3135
imp 8543 89
all 8544
imp 8545 89
+ 3170 1
= 8547 3170
imp 8548 89
all 8549
imp 8550 89
* 3170 512
s 8552
= 7 8553
imp 8554 89
all 8555
imp 8556 89
* 1 8553
+ 8558 5
= 519 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8557 8564
imp 8565 89
imp 8566 8454
imp 8551 8567
spec 7983 519 1780
spec 8568 512 8569
spec 92 1136 1780
mp 8546 8570 8571
mp 8542 8572 1780
mp 8426 8527 8573
= 169 425
imp 8575 89
all 8576
imp 8577 89
+ 1844 17
= 364 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8578 8584
imp 8585 89
subst 8586 5 519 1780 1780
mp 8413 8574 8587
subst 8398 512 1 8588 1780
subst 8348 519 5 8349 8589
mp 1218 1780 8590
intro 8591
mp 7924 8300 8592
intro 8593
dne 8594
intro 8595
intro 8596
gen 8597
gen 8598
mp 3142 1780 8599
mp 7702 8600 1780
intro 8601
mp 7705 7922 8602
intro 8603
mp 7708 7879 8604
intro 8605
mp 7877 7878 8606
intro 8607
intro 8608
intro 1780
mp 7827 1780 8610
mp 3313 1780 1780
intro 8612
dne 8613
intro 8614
mp 7828 8611 8615
intro 8616
mp 7831 8609 8617
intro 8618
mp 7730 1780 1780
intro 8620
intro 8621
mp 7732 1780 8622
intro 8623
dne 8624
mp 7730 8619 8625
intro 8626
mp 7702 1780 1780
intro 8628
intro 8629
mp 7732 1780 8630
intro 8631
dne 8632
mp 7702 8627 8633
intro 8634
mp 7733 8635 1780
mp 7826 1780 8636
intro 8637
gen 8638
mp 7735 1780 8639
intro 8640
dne 8641
mp 7801 1780 8642
intro 8643
gen 8644
mp 7738 7777 8645
intro 8646
dne 8647
intro 8648
mp 679 1780 1780
intro 8650
intro 8651
mp 869 1780 8652
intro 8653
dne 8654
mp 679 8649 8655
intro 8656
mp 867 1780 1780
intro 8658
intro 8659
mp 869 1780 8660
intro 8661
dne 8662
mp 867 8657 8663
intro 8664
mp 870 1780 1780
intro 8666
intro 8667
mp 872 1780 8668
intro 8669
dne 8670
mp 870 8665 8671
intro 8672
mp 872 1780 7447
intro 8674
dne 8675
mp 731 8673 8676
intro 8677
mp 873 8678 1780
mp 7714 1780 8679
intro 8680
gen 8681
mp 875 1780 8682
intro 8683
dne 8684
mp 6413 1780 8685
intro 8686
gen 8687
mp 878 1780 8688
intro 8689
dne 8690
intro 8691
intro 8692
gen 8693
gen 8694
gen 8695
gen 8696
mp 966 7690 8697
intro 8698
imp 3157 7731
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
spec 7751 17 7776
= 2596 3180
imp 8708 89
all 8709
imp 8710 89
+ 3185 512
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 89
imp 3177 8720
imp 8721 89
imp 8722 89
imp 731 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
= 8414 3273
imp 8732 89
all 8733
imp 8734 89
+ 3278 519
= 17 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8735 8741
imp 8742 89
imp 8743 89
imp 3270 8744
imp 8745 89
imp 8746 89
imp 731 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
= 112 8712
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8711 8760
imp 8761 89
imp 8762 89
imp 7861 8763
imp 8764 89
imp 8765 89
imp 7838 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
spec 8753 5 1780
spec 8769 1 1780
mp 3157 8600 1780
intro 8774
mp 3160 7922 8775
intro 8776
mp 3163 8773 8777
intro 8778
mp 8771 8772 8779
intro 8780
intro 8781
mp 7827 1780 8615
mp 7828 8783 8610
intro 8784
mp 7831 8782 8785
intro 8786
mp 8700 1780 8622
intro 8788
dne 8789
mp 7730 8787 8790
intro 8791
mp 3157 1780 1780
intro 8793
intro 8794
mp 8700 1780 8795
intro 8796
dne 8797
mp 3157 8792 8798
intro 8799
mp 8701 8800 1780
mp 8755 1780 8801
intro 8802
gen 8803
mp 8703 1780 8804
intro 8805
dne 8806
mp 8731 1780 8807
intro 8808
gen 8809
mp 8706 8707 8810
intro 8811
dne 8812
intro 8813
mp 679 8814 8655
intro 8815
mp 867 8816 8663
intro 8817
mp 870 8818 8671
intro 8819
mp 731 8820 8676
intro 8821
mp 873 8822 1780
mp 3169 1780 8823
intro 8824
gen 8825
mp 875 1780 8826
intro 8827
dne 8828
mp 2875 1780 8829
intro 8830
gen 8831
mp 878 1780 8832
intro 8833
dne 8834
intro 8835
intro 8836
gen 8837
gen 8838
gen 8839
gen 8840
mp 934 8699 8841
intro 8842
= 7 4683
imp 8844 89
all 8845
imp 8846 89
+ 4688 5
= 690 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8847 8853
imp 8854 89
imp 8855 89
all 8856
imp 820 89
all 8858
imp 8859 89
= 1203 318
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 307 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
all 8870
spec 335 512 1780
spec 8871 364 8872
spec 8860 5 8873
= 169 4683
imp 8875 89
all 8876
imp 8877 89
+ 4688 17
= 690 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8878 8884
imp 8885 89
* 561 690
s 8887
= 7 8888
imp 8889 89
all 8890
imp 8891 89
* 1 8888
+ 8893 5
= 811 8894
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 8892 8899
imp 8900 89
= 169 4645
imp 8902 89
all 8903
imp 8904 89
+ 4650 17
= 519 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8905 8911
imp 8912 89
= 7 4645
imp 8914 89
all 8915
imp 8916 89
+ 4650 5
= 519 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8917 8923
imp 8924 89
imp 8925 104
imp 8913 8926
* 563 519
s 8928
= 169 8929
imp 8930 89
all 8931
imp 8932 89
* 1 8929
+ 8934 17
= 690 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 8933 8940
imp 8941 89
= 7 8929
imp 8943 89
all 8944
imp 8945 89
+ 8934 5
= 690 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8946 8952
imp 8953 89
imp 8954 104
imp 8942 8955
all 8956
= 169 3352
imp 8958 89
all 8959
imp 8960 89
+ 3357 17
= 811 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
= 7 3352
imp 8970 89
all 8971
imp 8972 89
+ 3357 5
= 811 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8973 8979
imp 8980 89
imp 8981 104
imp 8969 8982
all 8983
all 8984
= 1203 462
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 460 8990
imp 8991 89
= 1203 617
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 616 8997
imp 8998 89
imp 8999 104
imp 8992 9000
all 9001
all 9002
all 9003
spec 630 364 1780
spec 9004 127 9005
spec 8985 17 9006
spec 8957 1 9007
spec 8927 5 9008
= 665 127
imp 9010 89
all 9011
imp 9012 89
= 562 364
imp 9014 89
all 9015
imp 9016 89
imp 8901 8925
imp 9017 9018
imp 683 8136
all 9020
spec 9021 17 1780
spec 9019 1 9022
mp 9013 9023 1780
mp 8855 9024 1780
mp 7062 9009 9025
mp 7292 9026 1780
subst 8901 1 5 9027 1780
mp 8886 1780 9028
intro 9029
gen 9030
mp 8857 8874 9031
intro 9032
dne 9033
intro 9034
intro 9035
intro 9036
gen 9037
gen 9038
gen 9039
gen 9040
gen 9041
gen 9042
gen 9043
mp 845 8843 9044
intro 9045
= 0 724
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 722 9051
imp 9052 89
= 0 318
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 307 9058
imp 9059 89
= 0 761
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 759 9065
imp 9066 89
imp 2117 9067
= 0 775
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 774 9073
imp 9074 89
imp 4574 9075
imp 9076 89
imp 9068 9077
imp 9078 89
imp 9060 9079
imp 735 9080
all 9081
all 9082
imp 9053 89
imp 9083 9084
imp 9085 89
imp 9086 89
imp 9053 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
spec 800 0 1780
* 51 0
s 9094
= 216 9095
imp 9096 89
all 9097
imp 9098 89
* 1 9095
+ 9100 0
= 0 9101
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9099 9106
imp 9107 89
* 168 0
s 9109
= 7 9110
imp 9111 89
all 9112
imp 9113 89
* 1 9110
+ 9115 5
= 0 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9114 9121
imp 9122 89
* 753 0
s 9124
= 752 9125
imp 9126 89
all 9127
imp 9128 89
* 1 9125
+ 9130 6
= 0 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9129 9136
imp 9137 89
imp 891 9138
= 7 9125
imp 9140 89
all 9141
imp 9142 89
+ 9130 5
= 0 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9143 9149
imp 9150 89
imp 892 9151
imp 9152 89
imp 9139 9153
imp 9154 89
imp 9123 9155
imp 735 9156
all 9157
all 9158
imp 9108 89
imp 9159 9160
imp 9161 89
imp 9162 89
imp 9108 9163
imp 9164 89
spec 9090 0 1780
+ 51 0
= 9167 9095
spec 9097 0 1780
= 9167 1
= 1 9095
= 9095 193
mul0 51
law 9173
refl 9095
law 9175
subst 9172 9094 0 9174 9176
subst 9171 9095 51 9177 9176
add0 51
law 9179
subst 9170 51 9095 9178 9180
mp 9168 9169 9181
intro 9182
mp 9099 1780 9183
* 0 9095
+ 9185 0
= 0 9186
spec 9103 0 1780
= 1 9186
= 9186 1
+ 0 0
add0 0
law 9192
= 9186 4939
= 9185 1
* 0 51
spec 49 51 1780
= 9185 48
refl 9185
law 9199
subst 9198 9095 51 9177 9200
subst 9195 9196 0 9197 9201
refl 9186
law 9203
subst 9194 9185 0 9202 9204
subst 9190 9191 0 9193 9205
subst 9189 9186 0 9206 9204
mp 9187 9188 9207
intro 9208
mp 9105 9184 9209
intro 9210
mp 9108 1780 9211
= 169 17
imp 9213 89
all 9214
imp 9215 89
spec 181 5 1780
= 665 0
imp 9218 89
all 9219
imp 9220 89
imp 97 2943
imp 9221 9222
spec 7172 0 7173
spec 9223 5 9224
mp 735 9225 1780
mp 4778 9226 4785
mp 9216 9217 9227
intro 9228
dne 9229
intro 9230
intro 9231
gen 9232
gen 9233
mp 9159 1780 9234
mp 9108 9235 9211
intro 9236
mp 9162 9212 9237
intro 9238
mp 9165 9166 9239
intro 9240
mp 9092 9093 9241
intro 9242
gen 9243
gen 9244
mp 804 9046 9245
intro 9246
imp 363 268
imp 229 9248
all 9249
+ 364 17
+ 9251 1
= 9252 5
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9250 9257
imp 9258 89
imp 9259 89
imp 229 9260
imp 9261 89
imp 9262 89
all 9263
+ 512 112
+ 9265 1
= 9266 5
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 271 9271
imp 9272 89
imp 9273 89
imp 229 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
spec 281 113 1780
spec 9279 5 9280
imp 820 325
imp 1026 9282
all 9283
all 9284
imp 9285 89
imp 1116 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 699 650
imp 683 9295
all 9296
all 9297
imp 9298 89
all 9299
imp 1503 268
imp 229 9301
all 9302
imp 820 650
imp 1026 9304
all 9305
all 9306
imp 9307 89
all 9308
imp 9309 89
imp 3593 9310
imp 9303 9311
imp 229 9312
= 7150 5
imp 9314 89
all 9315
imp 9316 89
imp 8135 650
imp 511 9318
all 9319
all 9320
imp 9321 89
all 9322
imp 9323 89
imp 9317 9324
imp 271 9325
imp 229 9326
all 9327
= 1469 521
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 518 9333
imp 9334 89
imp 9335 650
imp 511 9336
all 9337
all 9338
imp 9339 89
all 9340
imp 9341 89
imp 7163 9342
imp 271 9343
imp 229 9344
all 9345
all 9346
spec 663 127 1780
spec 9347 112 9348
spec 9328 17 9349
spec 9313 1 9350
mp 229 9351 1780
mp 9250 9352 1780
= 3584 9251
imp 9354 89
all 9355
imp 9356 89
= 3589 9265
imp 9358 89
all 9359
imp 9360 89
imp 9270 3593
imp 9361 9362
= 7150 17
imp 9364 89
all 9365
imp 9366 89
imp 108 9317
imp 9367 9368
all 9369
+ 127 5
spec 125 127 1780
spec 9370 9371 9372
spec 9363 1 9373
= 9371 9371
spec 9355 5 1780
refl 9371
law 9377
mp 9375 9376 9378
intro 9379
mp 9357 9374 9380
mp 9256 9381 1780
mp 5837 9353 9382
imp 8135 325
imp 1196 9384
all 9385
all 9386
imp 9387 89
imp 5694 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
* 563 112
s 9397
= 562 9398
imp 9399 89
all 9400
imp 9401 89
* 1 9398
+ 9403 127
= 5 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9402 9409
imp 9410 89
= 127 7719
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 7718 9416
imp 9417 89
= 112 7719
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 7718 9423
imp 9424 89
imp 9418 9425
imp 1026 9426
all 9427
all 9428
imp 9429 89
imp 9411 9430
imp 9431 89
imp 9432 89
all 9433
imp 1503 416
imp 229 9435
all 9436
imp 2576 497
imp 229 9438
all 9439
* 893 127
s 9441
= 169 9442
imp 9443 89
all 9444
imp 9445 89
* 1 9442
+ 9447 17
= 5 9448
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 9446 9453
imp 9454 89
= 364 521
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 518 9460
imp 9461 89
imp 9462 535
imp 1196 9463
all 9464
all 9465
imp 9466 89
imp 9455 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 264 9472
imp 9440 9473
imp 493 9474
imp 264 368
imp 229 9476
all 9477
= 5 7285
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 7284 9483
imp 9484 89
= 512 692
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
imp 689 9490
imp 9491 89
= 112 692
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
imp 689 9497
imp 9498 89
imp 9492 9499
imp 511 9500
all 9501
all 9502
imp 9503 89
imp 9485 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 363 9509
imp 9478 9510
imp 359 9511
all 9512
spec 551 1 1780
spec 550 5 9514
spec 9513 112 9515
spec 9475 17 9516
mp 225 9517 1780
mp 9437 9518 1780
= 9266 17
imp 9520 89
all 9521
imp 9522 89
= 113 9265
imp 9524 89
all 9525
imp 9526 89
+ 519 127
= 128 9528
imp 9529 89
all 9530
imp 9531 89
+ 9528 1
= 9533 5
imp 9534 89
all 9535
imp 9536 89
imp 9537 635
imp 9532 9538
spec 5840 9251 5841
spec 9539 5 9540
+ 17 364
= 9542 9251
spec 9525 364 1780
spec 4548 364 4549
mp 9543 9544 9545
intro 9546
mp 9527 9541 9547
mp 9523 9548 1780
mp 117 9519 9549
= 2596 2295
imp 9551 89
all 9552
imp 9553 89
+ 2300 512
= 17 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9554 9560
imp 9561 89
imp 8155 325
imp 2290 9563
all 9564
all 9565
imp 9566 89
imp 9562 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
spec 9573 1 1780
imp 820 9425
imp 1026 9577
all 9578
all 9579
imp 9580 89
imp 9411 9581
imp 9582 89
spec 9391 17 1780
mp 9411 1780 1780
= 364 8022
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 8020 9590
imp 9591 89
= 127 8022
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 8020 9597
imp 9598 89
imp 9592 9599
imp 7158 9600
= 364 692
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 689 9606
imp 9607 89
imp 9492 9608
imp 2290 9609
all 9610
spec 9611 5 1780
spec 9601 1 9612
mp 1026 9613 1780
= 7 7064
imp 9615 89
all 9616
imp 9617 89
+ 7069 5
= 1203 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9618 9624
imp 9625 89
imp 9626 9592
imp 7158 9627
imp 8155 9492
imp 2290 9629
all 9630
spec 9631 5 1780
spec 9628 1 9632
mp 1026 9633 1780
mp 820 9634 1780
mp 9418 9614 9635
intro 9636
intro 9637
gen 9638
gen 9639
mp 9580 9585 9640
intro 9641
mp 9583 9584 9642
intro 9643
mp 9393 9576 9644
intro 9645
intro 9646
mp 9429 1780 1780
intro 9648
intro 9649
mp 9431 1780 9650
intro 9651
dne 9652
mp 9429 9647 9653
intro 9654
intro 9585
intro 9656
mp 9431 1780 9657
intro 9658
dne 9659
mp 9411 9655 9660
intro 9661
mp 9432 9662 1780
mp 9575 1780 9663
intro 9664
gen 9665
mp 9434 9550 9666
intro 9667
dne 9668
mp 9396 1780 9669
intro 9670
gen 9671
mp 9300 9383 9672
intro 9673
dne 9674
intro 9675
mp 9256 1780 1780
intro 9677
intro 9678
mp 9258 1780 9679
intro 9680
dne 9681
mp 9256 9676 9682
intro 9683
mp 9250 1780 1780
intro 9685
intro 9686
mp 9258 1780 9687
intro 9688
dne 9689
mp 9250 9684 9690
intro 9691
mp 9259 1780 1780
intro 9693
intro 9694
mp 9261 1780 9695
intro 9696
dne 9697
mp 9259 9692 9698
intro 9699
mp 229 1780 1780
intro 9701
intro 9702
mp 9261 1780 9703
intro 9704
dne 9705
mp 229 9700 9706
intro 9707
mp 9262 9708 1780
mp 9294 1780 9709
intro 9710
gen 9711
mp 9264 9281 9712
intro 9713
dne 9714
gen 9715
gen 9716
gen 9717
gen 9718
mp 716 9247 9719
intro 9720
= 169 127
imp 9722 89
all 9723
imp 9724 89
imp 699 9425
imp 9725 9726
all 9727
all 9728
imp 9729 89
all 9730
imp 9731 89
imp 264 9732
all 9733
= 25 17
imp 9735 89
all 9736
imp 9737 89
spec 9733 5 1780
spec 92 5 1780
mp 9738 9739 9740
intro 9741
= 169 561
imp 9743 89
all 9744
imp 9745 89
imp 9746 9726
all 9747
all 9748
imp 9749 89
all 9750
imp 9751 89
imp 423 9752
imp 9733 9753
all 9754
imp 735 651
all 9756
all 9757
imp 9758 89
all 9759
imp 9760 89
imp 4778 9761
ind 9733
imp 7726 9060
imp 735 9764
all 9765
all 9766
spec 9759 0 1780
mp 9767 9768 9234
intro 9769
intro 9770
mp 9762 9763 9771
mp 264 1780 1780
imp 820 535
imp 1321 9774
all 9775
all 9776
imp 9777 89
all 9778
imp 9779 89
imp 8029 89
all 9781
imp 699 89
all 9783
imp 9784 89
= 811 318
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 307 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
all 9795
spec 335 364 1780
spec 9796 127 9797
spec 9785 5 9798
imp 8135 9499
imp 897 9800
all 9801
all 9802
imp 9803 89
all 9804
imp 9805 89
= 169 3114
imp 9807 89
all 9808
imp 9809 89
+ 3119 17
= 5 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9810 9816
imp 9817 89
imp 9608 9499
imp 683 9819
all 9820
all 9821
imp 9822 89
imp 9818 9823
imp 9824 89
imp 9825 89
all 9826
= 216 364
imp 9828 89
all 9829
imp 9830 89
= 59 512
imp 9832 89
all 9833
imp 9834 89
imp 1503 9835
imp 229 9836
all 9837
= 169 3207
imp 9839 89
all 9840
imp 9841 89
+ 3212 17
= 5 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9842 9848
imp 9849 89
= 512 813
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 810 9855
imp 9856 89
= 112 813
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 810 9862
imp 9863 89
imp 9857 9864
imp 1026 9865
all 9866
all 9867
imp 9868 89
imp 9850 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 1503 9874
imp 9838 9875
imp 9831 9876
= 216 512
imp 9878 89
all 9879
imp 9880 89
= 59 519
imp 9882 89
all 9883
imp 9884 89
imp 264 9885
imp 229 9886
all 9887
= 5 8879
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
imp 8878 9893
imp 9894 89
= 519 8128
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 8127 9900
imp 9901 89
= 112 8128
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 8127 9907
imp 9908 89
imp 9902 9909
imp 511 9910
all 9911
all 9912
imp 9913 89
imp 9895 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 2576 9919
imp 9888 9920
imp 9881 9921
all 9922
= 690 521
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 518 9928
imp 9929 89
imp 9930 535
imp 511 9931
all 9932
all 9933
imp 9934 89
imp 507 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 264 9940
imp 500 9941
imp 493 9942
all 9943
all 9944
spec 551 5 1780
spec 9945 112 9946
spec 9923 17 9947
spec 9877 1 9948
mp 359 9949 1780
= 8 519
imp 9951 89
all 9952
imp 9953 89
imp 9954 9835
imp 229 9955
spec 9956 1 1780
mp 229 9957 1780
= 128 512
imp 9959 89
all 9960
imp 9961 89
= 25 364
imp 9963 89
all 9964
imp 9965 89
imp 5837 108
imp 9966 9967
spec 124 112 2187
spec 9968 364 9969
mp 363 9970 1780
mp 9962 9971 1780
mp 2576 9958 9972
intro 9973
intro 9974
gen 9975
mp 371 9950 9976
= 7150 127
imp 9978 89
all 9979
imp 9980 89
imp 7163 108
imp 8288 9982
spec 124 512 2187
spec 9983 112 9984
* 561 519
s 9986
= 7 9987
imp 9988 89
all 9989
imp 9990 89
* 1 9987
+ 9992 5
= 690 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 9991 9998
imp 9999 89
= 8 690
imp 10001 89
all 10002
imp 10003 89
imp 10000 10004
= 8 811
imp 10006 89
all 10007
imp 10008 89
imp 820 10009
all 10010
= 8 1203
imp 10012 89
all 10013
imp 10014 89
imp 8867 10015
all 10016
all 10017
spec 556 512 1780
spec 10018 364 10019
spec 10011 17 10020
spec 10005 1 10021
mp 8029 10022 1780
mp 9954 9985 10023
mp 9981 10024 1780
mp 363 9977 10025
imp 8155 9864
imp 1140 10027
all 10028
all 10029
imp 10030 89
all 10031
imp 10032 89
spec 10031 1 1780
= 5 364
imp 10035 89
= 665 519
imp 10037 89
all 10038
imp 10039 89
= 512 8974
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 8973 10045
imp 10046 89
= 127 8974
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
imp 8973 10052
imp 10053 89
imp 10047 10054
imp 10040 10055
= 364 8128
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 8127 10061
imp 10062 89
imp 9902 10063
imp 1196 10064
all 10065
spec 10066 5 1780
spec 10056 1 10067
mp 683 10068 1780
= 7 8031
imp 10070 89
all 10071
imp 10072 89
+ 8036 5
= 1469 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
imp 10081 10047
imp 10040 10082
imp 8176 9902
imp 1196 10084
all 10085
spec 10086 5 1780
spec 10083 1 10087
mp 683 10088 1780
mp 8135 10089 1780
mp 9608 10069 10090
intro 10091
= 25 512
imp 10093 89
all 10094
imp 10095 89
spec 8291 364 8292
spec 3503 364 3504
mp 897 10098 1780
mp 10096 10097 10099
mp 10036 10100 1780
mp 683 10092 10101
mp 9499 1780 10102
intro 10103
= 169 2381
imp 10105 89
all 10106
imp 10107 89
+ 2386 17
= 127 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10108 10114
imp 10115 89
subst 3494 5 364 1780 3523
* 893 811
s 10118
= 7 10119
imp 10120 89
all 10121
imp 10122 89
* 1 10119
+ 10124 5
= 1203 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10123 10130
imp 10131 89
* 1136 690
s 10133
= 7 10134
imp 10135 89
all 10136
imp 10137 89
* 1 10134
+ 10139 5
= 127 10140
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
imp 10138 10145
imp 10146 89
= 562 10119
imp 10148 89
all 10149
imp 10150 89
+ 10124 127
= 1203 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 10151 10157
imp 10158 89
* 1136 1203
s 10160
= 2210 10161
imp 10162 89
all 10163
imp 10164 89
* 1 10161
+ 10166 364
= 1469 10167
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 10165 10172
imp 10173 89
= 7 10161
imp 10175 89
all 10176
imp 10177 89
+ 10166 5
= 1469 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
imp 10186 6705
imp 10174 10187
* 3135 1469
s 10189
= 169 10190
imp 10191 89
all 10192
imp 10193 89
* 1 10190
+ 10195 17
= 1632 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 10194 10201
imp 10202 89
= 7 10190
imp 10204 89
all 10205
imp 10206 89
+ 10195 5
= 1632 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10207 10213
imp 10214 89
imp 10215 104
imp 10203 10216
all 10217
* 283 1632
s 10219
= 169 10220
imp 10221 89
all 10222
imp 10223 89
* 1 10220
+ 10225 17
= 2401 10226
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 10224 10231
imp 10232 89
= 7 10220
imp 10234 89
all 10235
imp 10236 89
+ 10225 5
= 2401 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10237 10243
imp 10244 89
imp 10245 104
imp 10233 10246
all 10247
all 10248
= 2480 462
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 460 10254
imp 10255 89
= 2480 617
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 616 10261
imp 10262 89
imp 10263 104
imp 10256 10264
all 10265
all 10266
all 10267
spec 630 811 1780
spec 10268 690 10269
spec 10249 364 10270
spec 10218 112 10271
spec 10188 1 10272
mp 10159 10273 1780
mp 10132 10274 1780
subst 10147 112 1 10275 1780
intro 10276
= 169 8302
imp 10278 89
all 10279
imp 10280 89
+ 8307 17
= 1469 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
= 1 512
refl 364
law 10291
subst 10290 364 5 10117 10292
subst 10289 5 364 10293 1780
mp 10132 10277 10294
subst 10116 364 5 10117 10295
mp 9499 1780 10296
intro 10297
mp 10036 10104 10298
intro 10299
dne 10300
intro 10301
intro 10302
gen 10303
gen 10304
mp 9803 10034 10305
intro 10306
intro 10307
mp 9822 1780 1780
intro 10309
intro 10310
mp 9824 1780 10311
intro 10312
dne 10313
mp 9822 10308 10314
intro 10315
mp 9818 1780 1780
intro 10317
intro 10318
mp 9824 1780 10319
intro 10320
dne 10321
mp 9818 10316 10322
intro 10323
mp 9825 10324 1780
mp 10033 1780 10325
intro 10326
gen 10327
mp 9827 10026 10328
intro 10329
dne 10330
mp 9806 1780 10331
intro 10332
gen 10333
mp 9782 9799 10334
intro 10335
dne 10336
mp 9780 1780 10337
intro 10338
gen 10339
mp 9731 9773 10340
intro 10341
dne 10342
intro 10343
imp 186 108
imp 2184 10345
spec 124 193 2187
spec 10346 17 10347
mp 102 10348 2199
mp 423 10349 1780
mp 264 10344 10350
intro 10351
intro 10352
gen 10353
mp 9755 9772 10354
mp 9734 9742 10355
intro 10356
intro 10357
intro 10358
gen 10359
gen 10360
gen 10361
gen 10362
mp 664 9721 10363
intro 10364
+ 470 5
= 10366 364
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 616 10371
imp 10372 89
+ 470 17
= 10374 364
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 460 10379
imp 10380 89
= 665 3114
imp 10382 89
all 10383
imp 10384 89
* 3114 1
+ 10386 112
= 10387 512
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10385 10392
imp 10393 89
= 7 3114
imp 10395 89
all 10396
imp 10397 89
+ 10386 5
= 10399 512
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10398 10404
imp 10405 89
imp 10406 3131
imp 10394 10407
* 3207 1
+ 10409 17
= 10410 519
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 9842 10415
imp 10416 89
= 7 3207
imp 10418 89
all 10419
imp 10420 89
+ 10409 5
= 10422 519
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10421 10427
imp 10428 89
imp 10429 104
imp 10417 10430
all 10431
= 587 690
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 586 10437
imp 10438 89
= 289 690
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 287 10444
imp 10445 89
imp 10446 104
imp 10439 10447
all 10448
all 10449
spec 606 127 1780
spec 10450 302 10451
spec 10432 5 10452
spec 10408 1 10453
+ 3119 5
= 512 10455
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 10398 10460
imp 10461 89
imp 10462 10406
* 514 1
+ 10464 5
= 10465 519
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 518 10470
imp 10471 89
imp 528 10472
all 10473
= 690 318
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 307 10479
imp 10480 89
= 309 690
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 307 10486
imp 10487 89
imp 10481 10488
all 10489
all 10490
spec 611 127 1780
spec 10491 112 10492
spec 10474 17 10493
spec 10463 5 10494
mp 469 10495 1780
mp 10381 10454 10496
spec 10463 1 10494
mp 624 10498 1780
mp 10373 10497 10499
intro 10500
intro 10501
gen 10502
gen 10503
gen 10504
gen 10505
gen 10506
mp 631 10365 10507
intro 10508
mp 307 1780 1780
intro 10510
intro 10511
mp 324 1780 10512
intro 10513
dne 10514
mp 307 1780 10515
mp 322 1780 1780
intro 10517
intro 10518
mp 324 1780 10519
intro 10520
dne 10521
spec 10376 1 1780
* 428 5
+ 10524 17
= 10525 1
= 1 364
refl 127
law 10528
subst 10527 127 318 1780 10529
= 10525 42
= 470 461
spec 66 303 1780
spec 10532 1 10533
refl 309
law 10535
subst 10531 308 317 10534 10536
subst 10526 318 127 10530 10537
mp 310 10523 10538
intro 10539
mp 10378 1780 10540
intro 10541
gen 10542
mp 321 10522 10543
intro 10544
dne 10545
mp 313 10516 10546
intro 10547
intro 10548
gen 10549
gen 10550
gen 10551
gen 10552
mp 612 10509 10553
intro 10554
imp 573 89
all 10556
+ 568 17
= 569 10558
= 6267 4547
= 127 112
imp 10560 10561
= 6200 13
= 364 5
imp 10563 10564
all 10565
spec 46 112 1780
spec 10566 17 10567
spec 10562 568 10568
+ 6886 127
= 10570 1
= 512 1
* 563 1
+ 10573 112
+ 6886 112
= 10574 10575
= 665 563
imp 10577 89
all 10578
imp 10579 89
= 562 893
imp 10581 89
all 10582
imp 10583 89
+ 1049 112
= 10585 512
+ 10573 127
= 10587 512
imp 10588 204
imp 10586 10589
imp 10584 10590
= 2210 1136
imp 10592 89
all 10593
imp 10594 89
+ 1223 127
= 10596 519
* 893 1
+ 10598 364
= 10599 519
imp 10600 204
imp 10597 10601
imp 10595 10602
all 10603
= 2596 3135
imp 10605 89
all 10606
imp 10607 89
+ 2294 364
= 10609 690
* 1136 1
+ 10611 17
= 10612 690
imp 10613 204
imp 10610 10614
imp 10608 10615
all 10616
all 10617
= 562 3170
imp 10619 89
all 10620
imp 10621 89
+ 3236 112
= 10623 811
* 3135 1
+ 10625 17
= 10626 811
imp 10627 204
imp 10624 10628
imp 10622 10629
all 10630
all 10631
all 10632
= 569 1203
= 572 1203
imp 10635 204
imp 10634 10636
imp 567 10637
all 10638
all 10639
all 10640
all 10641
spec 581 364 1780
spec 10642 127 10643
spec 10633 17 10644
spec 10618 112 10645
spec 10604 1 10646
spec 10591 5 10647
mp 10580 10648 1780
mp 573 10649 1780
mp 570 10650 1780
mp 108 3498 10651
= 2210 893
imp 10653 89
all 10654
imp 10655 89
= 10570 512
= 10574 512
imp 10658 264
imp 10657 10659
imp 10656 10660
= 2596 1136
imp 10662 89
all 10663
imp 10664 89
+ 1223 364
= 10666 519
+ 10598 127
= 10668 519
imp 10669 204
imp 10667 10670
imp 10665 10671
all 10672
= 8414 3135
imp 10674 89
all 10675
imp 10676 89
+ 2294 512
= 10678 690
imp 10679 10614
imp 10677 10680
all 10681
all 10682
spec 10633 112 10644
spec 10683 17 10684
spec 10673 5 10685
spec 10661 1 10686
mp 567 10687 1780
mp 570 10688 1780
mp 573 10689 1780
mp 204 10652 10690
subst 3494 5 1 10691 3523
subst 1174 1 5 10692 6347
refl 10558
law 10694
subst 10576 5 1 10693 10695
= 1 10585
refl 572
law 10698
subst 10697 572 364 1780 10699
subst 10572 572 10558 10696 10700
subst 10571 364 10558 10701 1780
mp 10559 10569 10702
mp 6704 1780 10703
intro 10704
gen 10705
mp 10557 1780 10706
intro 10707
dne 10708
mp 37 1780 10709
intro 10710
gen 10711
mp 590 1780 10712
intro 10713
dne 10714
intro 10715
mp 598 1780 1780
intro 10717
intro 10718
mp 600 1780 10719
intro 10720
dne 10721
mp 598 10716 10722
intro 10723
mp 287 1780 1780
intro 10725
intro 10726
mp 600 1780 10727
intro 10728
dne 10729
mp 287 10724 10730
intro 10731
mp 601 10732 1780
intro 10733
mp 591 1780 1780
intro 10735
intro 10736
mp 593 1780 10737
intro 10738
dne 10739
mp 591 10734 10740
intro 10741
mp 586 1780 1780
intro 10743
intro 10744
mp 593 1780 10745
intro 10746
dne 10747
mp 586 10742 10748
intro 10749
mp 594 10750 1780
intro 10751
intro 10752
gen 10753
gen 10754
gen 10755
gen 10756
mp 607 10555 10757
intro 10758
s 10570
+ 10760 1
= 10761 10570
imp 10762 89
all 10763
imp 10764 89
spec 181 569 1780
+ 10585 1
= 10767 10570
imp 10768 89
all 10769
imp 10770 89
= 10761 10585
imp 10772 89
all 10773
imp 10774 89
+ 7346 364
s 10776
+ 10777 1
* 893 17
+ 10779 127
= 10778 10780
imp 10781 89
all 10782
imp 10783 89
+ 10780 1
= 10785 5
imp 10786 89
all 10787
imp 10788 89
= 10778 5
imp 10790 89
all 10791
imp 10792 89
imp 10789 10793
imp 10784 10794
* 1136 127
+ 10796 512
s 10797
+ 10798 1
= 10799 17
imp 10800 89
all 10801
imp 10802 89
= 10799 5
imp 10804 89
all 10805
imp 10806 89
imp 108 10807
imp 10803 10808
all 10809
s 569
spec 125 10811 1780
spec 10810 572 10812
spec 10795 569 10813
+ 6886 563
+ 10815 1
= 10816 10585
imp 10817 89
all 10818
imp 10819 89
= 10761 10815
imp 10821 89
all 10822
imp 10823 89
+ 7346 893
= 10778 10825
imp 10826 89
all 10827
imp 10828 89
+ 10825 1
= 10830 5
imp 10831 89
all 10832
imp 10833 89
imp 10834 10793
imp 10829 10835
+ 568 561
spec 10810 10837 10812
spec 10836 572 10838
+ 6886 561
+ 10840 1
= 10841 10815
imp 10842 89
all 10843
imp 10844 89
= 10761 10840
imp 10846 89
all 10847
imp 10848 89
+ 7346 563
= 10778 10850
imp 10851 89
all 10852
imp 10853 89
+ 10850 1
= 10855 5
imp 10856 89
all 10857
imp 10858 89
imp 10859 10793
imp 10854 10860
+ 568 283
spec 10810 10862 10812
spec 10861 10837 10863
= 10811 10862
= 10760 1
imp 10866 10793
spec 110 10811 1780
spec 10867 10862 10868
= 1 10840
addS 568 112
law 10871
refl 10862
law 10873
subst 10870 10862 10811 10872 10874
mp 10865 10869 10875
mp 10849 10864 10876
+ 6886 1
= 10878 6886
imp 10879 89
all 10880
imp 10881 89
+ 7346 1
= 10883 7346
imp 10884 89
all 10885
imp 10886 89
+ 7346 5
= 10855 10888
imp 10889 89
all 10890
imp 10891 89
imp 3886 10892
imp 10887 10893
+ 10796 1
= 10895 10796
imp 10896 89
all 10897
imp 10898 89
+ 10796 17
+ 10900 1
+ 10796 5
= 10901 10902
imp 10903 89
all 10904
imp 10905 89
imp 108 10906
imp 10899 10907
all 10908
+ 8528 1
= 10910 112
imp 10911 89
all 10912
imp 10913 89
+ 8528 17
+ 10915 1
= 10916 135
imp 10917 89
all 10918
imp 10919 89
imp 108 10920
imp 10914 10921
all 10922
all 10923
spec 144 568 1780
spec 10924 568 10925
spec 10909 283 10926
spec 10894 561 10927
spec 92 568 1780
mp 10882 10928 10929
mp 567 10930 1780
mp 10845 10877 10931
mp 10824 10839 10932
+ 1049 1
= 10934 10585
imp 10935 89
all 10936
imp 10937 89
= 10816 1049
imp 10939 89
all 10940
imp 10941 89
= 10830 10779
imp 10943 89
all 10944
imp 10945 89
+ 10779 1
= 10947 5
imp 10948 89
all 10949
imp 10950 89
imp 10951 10834
imp 10946 10952
+ 10796 1136
+ 10954 1
= 10955 17
imp 10956 89
all 10957
imp 10958 89
= 10955 5
imp 10960 89
all 10961
imp 10962 89
imp 108 10963
imp 10959 10964
all 10965
spec 125 10837 1780
spec 10966 571 10967
spec 10953 572 10968
* 563 168
+ 10970 1
= 10971 1049
imp 10972 89
all 10973
imp 10974 89
= 10816 10970
imp 10976 89
all 10977
imp 10978 89
* 893 283
= 10830 10980
imp 10981 89
all 10982
imp 10983 89
+ 10980 1
= 10985 5
imp 10986 89
all 10987
imp 10988 89
imp 10989 10834
imp 10984 10990
* 561 6
spec 10966 10992 10967
spec 10991 571 10993
= 10837 10992
= 10815 1
imp 10996 10834
spec 110 10837 1780
spec 10997 10992 10998
= 1 10970
mulS 561 5
law 11001
refl 10992
law 11003
subst 11000 10992 10837 11002 11004
mp 10995 10999 11005
mp 10979 10994 11006
= 10985 1223
imp 11008 89
all 11009
imp 11010 89
imp 2943 11011
imp 7345 11012
= 8414 1136
imp 11014 89
all 11015
imp 11016 89
* 1136 17
+ 11018 1
= 11019 2294
imp 11020 89
all 11021
imp 11022 89
imp 108 11023
imp 11017 11024
all 11025
= 8427 112
imp 11027 89
all 11028
imp 11029 89
* 3135 17
+ 11031 1
= 11032 148
imp 11033 89
all 11034
imp 11035 89
imp 108 11036
imp 11030 11037
all 11038
all 11039
spec 157 561 1780
spec 11040 561 11041
spec 11026 6 11042
spec 11013 1 11043
mp 7341 11044 7384
mp 186 11045 1780
mp 10975 11007 11046
mp 10942 10969 11047
= 572 572
spec 10936 17 1780
mp 11049 11050 10699
intro 11051
mp 10938 11048 11052
mp 10820 10933 11053
mp 10775 10814 11054
= 572 569
= 10585 1
imp 11057 10789
spec 110 572 1780
spec 11058 569 11059
= 1 10570
refl 569
law 11062
subst 11061 569 364 1780 11063
subst 11057 364 569 11064 1780
mp 11056 11060 11065
mp 10771 11055 11066
mp 10765 10766 11067
intro 11068
mp 186 11069 4496
intro 11070
dne 11071
intro 11072
intro 11073
intro 11074
gen 11075
gen 11076
gen 11077
gen 11078
gen 11079
gen 11080
mp 582 10759 11081
intro 11082
imp 1174 89
spec 210 1 1780
spec 209 5 11085
imp 272 264
spec 206 5 1780
spec 11087 1 11088
mp 200 11089 1780
mp 204 11086 11090
subst 1174 1 5 1780 6347
mp 104 5682 11092
mp 108 1780 11093
intro 11094
mp 11084 11091 11095
intro 11096
gen 11097
gen 11098
mp 560 11083 11099
intro 11100
+ 5 317
= 11102 127
spec 9964 317 1780
* 5 428
+ 17 11105
= 11106 1
= 25 42
spec 15 5 1780
spec 11108 317 11109
subst 11107 318 127 10530 11110
mp 11103 11104 11111
intro 11112
mp 9966 1780 11113
intro 11114
gen 11115
mp 321 10522 11116
intro 11117
dne 11118
intro 11119
gen 11120
gen 11121
gen 11122
gen 11123
mp 557 11101 11124
intro 11125
* 1568 1
* 3114 17
s 11128
= 11127 11129
imp 11130 89
all 11131
imp 11132 89
imp 1566 11133
all 11134
imp 11135 89
all 11136
imp 204 368
imp 229 11138
all 11139
* 2248 1
* 8016 17
s 11142
= 11141 11143
imp 11144 89
all 11145
imp 11146 89
imp 423 11147
all 11148
imp 11149 89
all 11150
imp 11151 89
imp 11140 11152
imp 359 11153
spec 442 17 1780
spec 11154 5 11155
mp 493 11156 1780
mp 500 11157 1780
+ 3119 112
= 5 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 10385 11164
imp 11165 89
imp 699 9499
imp 683 11167
all 11168
all 11169
imp 11170 89
imp 11166 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
s 10524
* 427 364
+ 11178 17
* 11177 11179
+ 364 11180
= 11181 462
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 460 11186
imp 11187 89
* 3207 112
s 11189
* 3206 519
+ 11191 127
* 11190 11192
+ 519 11193
= 11194 521
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 518 11199
imp 11200 89
imp 528 11201
imp 511 11202
all 11203
all 11204
imp 11205 89
imp 11188 11206
imp 11207 89
s 308
* 302 127
+ 11210 5
* 11209 11211
+ 127 11212
spec 11174 11213 1780
= 25 427
imp 11215 89
all 11216
imp 11217 89
imp 121 3502
spec 175 5 1780
spec 11219 302 11220
= 128 427
imp 11222 89
all 11223
imp 11224 89
= 113 364
imp 11226 89
all 11227
imp 11228 89
imp 5837 121
imp 11229 11230
spec 6358 112 6359
spec 11231 302 11232
mp 4797 11233 1780
+ 7900 1
= 11235 427
imp 11236 89
all 11237
imp 11238 89
= 128 7900
imp 11240 89
all 11241
imp 11242 89
* 51 364
= 3584 11244
imp 11245 89
all 11246
imp 11247 89
+ 11244 1
= 11249 5
imp 11250 89
all 11251
imp 11252 89
imp 11253 5837
imp 11248 11254
= 3589 17
imp 11256 89
all 11257
imp 11258 89
imp 108 3593
imp 11259 11260
all 11261
spec 125 112 1780
spec 11262 7500 11263
spec 11255 302 11264
= 112 7500
imp 6705 5837
spec 110 112 1780
spec 11267 7500 11268
= 1 7900
spec 56 112 1780
refl 7500
law 11272
subst 11270 7500 112 11271 11273
mp 11266 11269 11274
mp 11243 11265 11275
= 128 127
imp 11277 89
all 11278
imp 11279 89
= 216 283
imp 11281 89
all 11282
imp 11283 89
= 216 561
imp 11285 89
all 11286
imp 11287 89
= 11249 568
imp 11289 89
all 11290
imp 11291 89
imp 5837 11292
imp 11288 11293
= 216 563
imp 11295 89
all 11296
imp 11297 89
+ 6989 1
= 11299 1049
imp 11300 89
all 11301
imp 11302 89
imp 108 11303
imp 11298 11304
all 11305
= 11299 148
imp 11307 89
all 11308
imp 11309 89
imp 108 11310
imp 493 11311
all 11312
all 11313
spec 157 51 1780
spec 11314 168 11315
spec 11306 112 11316
spec 11294 112 11317
spec 220 17 1780
mp 11284 11318 11319
spec 92 112 1780
mp 11280 11320 11321
mp 11239 11276 11322
mp 11225 11234 11323
mp 11218 11221 11324
mp 460 1780 11325
* 1 11211
+ 11327 127
* 11328 303
+ 11329 5
= 11213 11330
spec 11183 11328 1780
s 470
* 11333 11179
+ 364 11334
* 1 11179
+ 11336 364
* 11337 428
+ 11338 17
= 11335 11339
s 10386
* 3113 512
+ 11342 5
* 11341 11343
+ 512 11344
* 1 11343
+ 11346 512
* 11347 3114
+ 11348 5
= 11345 11349
all 11350
s 10409
* 3206 17
+ 11353 5
* 11352 11354
+ 17 11355
* 1 11354
+ 11357 17
* 11358 3207
+ 11359 5
= 11356 11360
all 11361
all 11362
spec 455 302 1780
spec 11363 127 11364
spec 11351 5 11365
spec 11340 1 11366
mp 11331 11332 11367
intro 11368
mp 11185 11326 11369
intro 11370
mp 11188 1780 11371
= 10464 11193
imp 11373 89
all 11374
imp 11375 89
* 4683 1
= 11377 5
imp 11378 89
all 11379
imp 11380 89
+ 690 5
= 11382 8879
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 8878 11387
imp 11388 89
imp 11381 11389
imp 8886 11390
+ 11342 112
* 11129 11392
= 169 8888
imp 11394 89
all 11395
imp 11396 89
+ 8893 17
= 811 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
* 8888 1
= 11406 5
imp 11407 89
all 11408
imp 11409 89
+ 811 5
= 11411 11398
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11397 11416
imp 11417 89
imp 11410 11418
imp 11405 11419
all 11420
= 169 7064
imp 11422 89
all 11423
imp 11424 89
+ 7069 17
= 1203 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11425 11431
imp 11432 89
* 7064 1
= 11434 5
imp 11435 89
all 11436
imp 11437 89
+ 1203 5
= 11439 11426
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11425 11444
imp 11445 89
imp 11438 11446
imp 11433 11447
all 11448
all 11449
= 1469 462
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 460 11455
imp 11456 89
+ 1469 5
= 11458 462
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
imp 460 11463
imp 11464 89
imp 474 11465
imp 11457 11466
all 11467
all 11468
all 11469
spec 488 512 1780
spec 11470 364 11471
spec 11450 5 11472
spec 11421 1 11473
spec 11391 11393 11474
mp 528 11475 1780
= 10464 11190
imp 11477 89
all 11478
imp 11479 89
* 3300 127
s 11481
= 11377 11482
imp 11483 89
all 11484
imp 11485 89
* 11482 5
= 11377 11487
imp 11488 89
all 11489
imp 11490 89
imp 11486 11491
= 11406 17
imp 11493 89
all 11494
imp 11495 89
= 11406 69
imp 11497 89
all 11498
imp 11499 89
imp 11496 11500
all 11501
spec 249 1568 1780
spec 11502 11129 11503
spec 11492 11392 11504
* 2326 1
= 11506 11482
imp 11507 89
all 11508
imp 11509 89
imp 2324 11510
spec 11511 5 1780
mp 511 11512 1780
mp 11480 11505 11513
mp 11376 11476 11514
intro 11515
intro 11516
gen 11517
gen 11518
mp 11205 11372 11519
intro 11520
mp 11208 11214 11521
intro 11522
mp 11176 1780 11523
intro 11524
gen 11525
mp 11137 11158 11526
intro 11527
dne 11528
intro 11529
intro 11530
intro 11531
gen 11532
gen 11533
gen 11534
gen 11535
mp 552 11126 11536
intro 11537
mp 460 1780 1780
intro 11539
intro 11540
mp 468 1780 11541
intro 11542
dne 11543
mp 460 1780 11544
mp 466 1780 1780
intro 11546
intro 11547
mp 468 1780 11548
intro 11549
dne 11550
+ 512 17
= 11552 11159
imp 11553 89
all 11554
imp 11555 89
= 10386 17
imp 11557 89
all 11558
+ 3212 127
= 5186 11560
imp 11561 89
all 11562
imp 11563 89
* 8 3114
+ 11565 112
= 11552 11566
spec 11562 8 1780
* 18 3207
+ 11569 127
= 4547 11570
* 5 3114
+ 11572 112
= 1 519
refl 512
law 11575
subst 11574 512 11573 1780 11576
* 17 3207
+ 11578 127
+ 11579 1
= 11580 11570
* 3207 5
= 1 11582
refl 10386
law 11584
subst 11583 10386 17 1780 11585
subst 4833 17 10386 11586 4835
+ 11579 11582
= 11588 1
* 127 364
* 1 11590
* 1 364
* 5 11590
* 5 364
+ 11594 112
+ 11593 11595
+ 5 11596
+ 11592 11597
+ 11591 11598
+ 1 11599
= 1 11570
= 11570 1
+ 11593 11594
+ 5 11603
+ 11592 11604
+ 11591 11605
+ 1 11606
+ 11607 112
* 364 512
* 5 11609
* 5 512
* 17 11609
* 17 512
+ 11612 11613
+ 17 11614
+ 11611 11615
+ 11610 11616
+ 5 11617
+ 11618 127
= 11619 1
+ 11606 112
+ 1 11621
+ 11617 127
+ 5 11623
= 11624 8
= 11623 1
+ 11605 112
+ 11591 11627
+ 11616 127
+ 11610 11629
+ 11610 1
= 11630 11631
= 11629 1
+ 11604 112
+ 11592 11634
+ 11615 127
+ 11611 11636
+ 11611 1
= 11637 11638
= 11636 1
+ 11603 112
+ 5 11641
+ 11614 127
+ 17 11643
= 11644 25
+ 11614 1
+ 11613 1
+ 11612 11647
= 11646 11648
* 512 519
* 112 11650
+ 11651 5
+ 11652 1
+ 11651 8
= 11653 11654
all 11655
spec 23 11593 1780
spec 11656 11594 11657
spec 11649 112 11658
refl 11642
law 11660
subst 11645 11641 11596 11659 11661
+ 11615 1
+ 17 11646
= 11663 11664
+ 112 8
= 159 11666
all 11667
spec 23 5 1780
spec 11668 11603 11669
spec 11665 112 11670
subst 11640 11642 11597 11662 11671
refl 11635
law 11673
subst 11639 11634 11597 11672 11674
+ 11616 1
+ 11611 11663
= 11676 11677
* 17 519
+ 11679 5
+ 11680 1
+ 11679 8
= 11681 11682
all 11683
spec 23 11592 1780
spec 11684 11604 11685
spec 11678 112 11686
subst 11633 11635 11598 11675 11687
refl 11628
law 11689
subst 11632 11627 11598 11688 11690
+ 11617 1
+ 11610 11676
= 11692 11693
* 17 11650
+ 11695 5
+ 11696 1
+ 11695 8
= 11697 11698
all 11699
spec 23 11591 1780
spec 11700 11605 11701
spec 11694 112 11702
subst 11626 11628 11599 11691 11703
refl 11622
law 11705
subst 11625 11621 11599 11704 11706
+ 11618 1
+ 5 11692
= 11708 11709
spec 23 1 1780
spec 22 11606 11711
spec 11710 112 11712
subst 11620 11622 11600 11707 11713
= 11570 6267
= 11569 1
+ 11590 364
+ 51 11717
* 13 11718
+ 5 17
+ 11609 512
+ 51 11721
* 11720 11722
= 11723 1
+ 11591 11592
+ 1 11725
+ 11726 11604
+ 11610 11611
+ 5 11728
+ 11729 11615
= 11730 1
+ 11725 11604
+ 1 11732
+ 11728 11615
+ 5 11734
= 11735 8
+ 11728 1
+ 11610 11638
= 11737 11738
spec 11700 11592 11701
spec 11739 11604 11740
refl 11733
law 11742
subst 11736 11732 11606 11741 11743
+ 11729 1
+ 5 11737
= 11745 11746
spec 22 11725 11711
spec 11747 11604 11748
subst 11731 11733 11607 11744 11749
* 1 11718
* 5 11718
+ 11751 11752
* 5 11722
* 17 11722
+ 11754 11755
= 11756 1
+ 11726 11752
+ 11729 11755
= 11759 11745
= 11755 1
* 5 51
* 5 11717
+ 11762 11763
* 17 51
* 17 11721
+ 11765 11766
= 11767 1
+ 5 11763
+ 17 11766
= 11770 25
+ 11609 1
* 17 11772
+ 11612 70
= 11773 11774
* 112 8
+ 148 238
= 11776 11777
all 11778
spec 74 5 1780
spec 11779 11590 11780
spec 11775 364 11781
refl 11769
law 11783
subst 11771 11763 11603 11782 11784
+ 1 11766
= 11767 11786
spec 53 5 1780
refl 11764
law 11789
subst 11787 11762 5 11788 11790
subst 11768 11769 11604 11785 11791
* 17 216
+ 11765 70
= 11793 11794
spec 11779 51 11780
spec 11795 11717 11796
subst 11761 11764 11604 11792 11797
refl 11758
law 11799
subst 11760 11752 11604 11798 11800
+ 1 11755
= 11756 11802
= 11754 1
* 1 11717
+ 52 11805
* 5 11721
+ 11762 11807
= 11808 1
+ 1 11805
+ 5 11807
= 11811 8
* 5 11772
+ 11610 59
= 11813 11814
spec 74 1 1780
spec 73 11590 11816
spec 11815 364 11817
refl 11810
law 11819
subst 11812 11805 11725 11818 11820
+ 1 11807
= 11808 11822
spec 53 1 1780
refl 11806
law 11825
subst 11823 52 1 11824 11826
subst 11809 11810 11726 11821 11827
* 5 216
+ 11762 59
= 11829 11830
spec 73 51 11816
spec 11831 11717 11832
subst 11804 11806 11726 11828 11833
refl 11753
law 11835
subst 11803 11751 11726 11834 11836
subst 11757 11758 11727 11801 11837
* 11720 1
+ 59 70
= 11839 11840
spec 80 1 1780
spec 79 5 11842
spec 11841 11718 11843
subst 11724 11753 11727 11838 11844
subst 11724 11727 11607 11750 11845
* 13 3114
* 11720 3207
= 11848 11839
= 3207 1
+ 11717 51
+ 11721 51
= 11852 1
+ 51 364
+ 11590 11854
+ 11609 216
+ 51 11772
= 11856 11857
+ 11650 8
+ 11650 1
+ 5 11860
= 11859 11861
all 11862
spec 34 11590 1780
spec 11863 51 11864
spec 11858 364 11865
+ 11590 6197
+ 512 51
+ 11609 11868
= 11869 11772
+ 1 512
= 3589 11871
spec 15 364 1780
spec 11872 51 11873
refl 11867
law 11875
subst 11870 6197 11854 11874 11876
+ 11721 1
+ 11609 3589
= 11878 11879
+ 11650 5
+ 11881 1
= 11882 11859
all 11883
spec 23 11590 1780
spec 11884 364 11885
spec 11880 51 11886
subst 11853 11867 11855 11877 11887
subst 11853 11855 11718 11866 11888
s 11717
= 1 11852
+ 11717 0
s 11892
+ 11721 0
s 11894
= 11895 193
add0 11717
law 11897
refl 11893
law 11899
subst 11896 11892 11717 11898 11900
addS 11717 0
law 11902
subst 11853 11893 11890 11901 11903
refl 11851
law 11905
subst 11891 11851 11890 11904 11906
= 3207 193
= 3206 1
* 6183 364
* 11854 512
= 11911 1
+ 364 11590
spec 11872 11590 11873
+ 11244 11590
* 51 512
+ 11916 11609
+ 1 11609
= 11917 11918
spec 56 364 1780
refl 11915
law 11921
subst 11919 11244 364 11920 11922
* 11854 1
* 364 1
+ 55 11925
= 11924 11926
+ 51 5
* 11928 1
+ 55 59
= 11929 11930
all 11931
spec 80 51 1780
spec 11932 127 11933
spec 11927 364 11934
subst 11912 11915 11913 11923 11935
subst 11912 11913 11717 11914 11936
* 1 512
= 3206 11938
= 563 1
= 1 6197
= 6197 1
= 5647 193
add0 127
law 11944
refl 6274
law 11946
subst 11943 6273 127 11945 11947
addS 127 0
law 11949
subst 11942 6274 561 11948 11950
refl 6195
law 11952
subst 11941 6195 561 11951 11953
subst 11940 6195 6183 6203 11954
refl 3113
law 11956
subst 11939 561 6183 11955 11957
subst 11909 11910 11717 11937 11958
refl 3114
law 11960
subst 11908 3113 11717 11959 11961
subst 11850 11890 11851 11907 11962
subst 11850 11851 11718 11889 11963
refl 11847
law 11965
subst 11849 3114 11718 11964 11966
= 11569 3212
spec 11108 1 11109
refl 11565
law 11970
subst 11968 8 13 11969 11971
subst 11716 11847 11719 11967 11972
subst 11716 11719 11607 11846 11973
refl 11566
law 11975
subst 11715 11565 11607 11974 11976
subst 11602 11608 11600 11714 11977
subst 11601 11566 11600 11978 11976
+ 11597 11726
+ 11613 127
+ 11612 11981
+ 17 11982
+ 11983 11729
= 11984 1
+ 11592 11596
+ 11591 11986
+ 1 11987
+ 5 11988
+ 11611 11982
+ 11610 11990
+ 5 11991
+ 17 11992
= 11993 1
+ 5 11987
+ 1 11995
+ 17 11991
+ 5 11997
= 11998 8
= 11997 1
+ 5 11986
+ 11591 12001
+ 17 11990
+ 11610 12003
= 12004 11631
+ 17 11638
+ 11611 25
= 12006 12007
+ 5 113
= 11666 12009
all 12010
spec 34 5 1780
spec 12011 11592 12012
spec 12008 11596 12013
refl 12002
law 12015
subst 12005 12001 11598 12014 12016
+ 17 11631
+ 11610 25
= 12018 12019
spec 12011 11591 12012
spec 12020 11986 12021
subst 12000 12002 11599 12017 12022
refl 11996
law 12024
subst 11999 11995 11599 12023 12025
spec 12011 1 12012
spec 32 11987 12027
subst 11994 11996 11600 12026 12028
+ 11596 11726
+ 5 12030
+ 11982 11729
+ 17 12032
= 12033 25
= 12032 1
+ 11592 11595
+ 11591 12036
+ 1 12037
+ 11593 12038
+ 11611 11981
+ 11610 12040
+ 5 12041
+ 11612 12042
= 12043 1
+ 11593 12037
+ 1 12045
+ 11612 12041
+ 5 12047
= 12048 8
= 12047 1
+ 11593 12036
+ 11591 12051
+ 11612 12040
+ 11610 12053
= 12054 11631
+ 11612 11638
+ 11612 1
+ 11611 12057
= 12056 12058
+ 11651 1
+ 5 12060
= 11654 12061
all 12062
spec 34 11593 1780
spec 12063 11592 12064
spec 12059 11595 12065
refl 12052
law 12067
subst 12055 12051 11986 12066 12068
+ 11612 11631
+ 11610 12057
= 12070 12071
spec 12063 11591 12064
spec 12072 12036 12073
subst 12050 12052 11987 12069 12074
refl 12046
law 12076
subst 12049 12045 11987 12075 12077
+ 11612 8
+ 5 12057
= 12079 12080
spec 12063 1 12064
spec 12081 12037 12082
subst 12044 12046 11988 12078 12083
+ 11595 11726
+ 11593 12085
+ 11981 11729
+ 11612 12087
= 12088 12057
= 12087 1
+ 11592 112
+ 11591 12091
+ 1 12092
+ 11594 12093
+ 11611 127
+ 11610 12095
+ 5 12096
+ 11613 12097
= 12098 1
+ 11594 12092
+ 1 12100
+ 11613 12096
+ 5 12102
= 12103 8
= 12102 1
+ 11594 12091
+ 11591 12106
+ 11613 12095
+ 11610 12108
= 12109 11631
+ 11613 11638
+ 11611 11647
= 12111 12112
* 112 519
+ 12114 8
+ 12114 1
+ 5 12116
= 12115 12117
all 12118
spec 34 11594 1780
spec 12119 11592 12120
spec 12113 112 12121
refl 12107
law 12123
subst 12110 12106 12036 12122 12124
+ 11613 11631
+ 11610 11647
= 12126 12127
spec 12119 11591 12120
spec 12128 12091 12129
subst 12105 12107 12037 12125 12130
refl 12101
law 12132
subst 12104 12100 12037 12131 12133
+ 11613 8
+ 5 11647
= 12135 12136
spec 12119 1 12120
spec 12137 12092 12138
subst 12099 12101 12038 12134 12139
+ 112 11726
+ 11594 12141
+ 127 11729
+ 11613 12143
= 12144 11647
= 12143 1
+ 112 11725
+ 1 12147
+ 127 11728
+ 5 12149
= 12150 8
= 12149 1
+ 112 11592
+ 11591 12153
+ 127 11611
+ 11610 12155
= 12156 11631
spec 6268 11592 6269
refl 12154
law 12159
subst 12157 12153 12091 12158 12160
+ 127 11631
+ 11610 128
= 12162 12163
spec 6191 11591 6192
spec 12164 11592 12165
subst 12152 12154 12092 12161 12166
refl 12148
law 12168
subst 12151 12147 12092 12167 12169
+ 127 8
+ 5 128
= 12171 12172
spec 6191 1 6192
spec 12173 11725 12174
subst 12146 12148 12093 12170 12175
refl 12142
law 12177
subst 12145 12141 12093 12176 12178
+ 11981 1
+ 11613 128
= 12180 12181
+ 12114 5
+ 12183 1
= 12184 12115
all 12185
spec 23 11594 1780
spec 12186 112 12187
spec 12182 11726 12188
subst 12090 12142 12094 12179 12189
subst 12090 12094 12038 12140 12190
refl 12086
law 12192
subst 12089 12085 12038 12191 12193
+ 11982 1
+ 11612 12180
= 12195 12196
spec 11656 11595 11657
spec 12197 11726 12198
subst 12035 12086 12039 12194 12199
subst 12035 12039 11988 12084 12200
refl 12031
law 12202
subst 12034 12030 11988 12201 12203
+ 11983 1
+ 17 12195
= 12205 12206
spec 11668 11596 11669
spec 12207 11726 12208
subst 11985 12031 11989 12204 12209
subst 11985 11989 11600 12029 12210
+ 11597 10386
+ 11983 11582
= 12213 12205
= 11582 1
* 11718 1
* 11722 5
= 12217 1
* 11717 1
+ 55 12219
* 11721 5
+ 717 12221
= 12222 1
+ 1 12219
+ 5 12221
= 12225 8
= 12221 1
* 11590 1
+ 12228 11925
* 11609 5
* 512 5
+ 12230 12231
= 12232 1
+ 11591 11925
+ 11610 12231
= 12235 11631
* 512 1
= 12237 11938
spec 66 364 1780
spec 12238 1 12239
refl 12234
law 12241
subst 12236 11925 11592 12240 12242
+ 1 12231
= 12232 12244
= 12230 1
* 127 11592
* 364 11611
= 12248 1
* 1 127
* 12250 364
* 11594 1
* 5 11925
= 12252 12253
spec 86 1 1780
spec 85 127 12255
spec 12254 364 12256
* 127 1
* 12258 364
* 364 5
* 12260 512
= 12261 11938
= 11925 11592
spec 66 127 1780
spec 12263 1 12264
refl 12259
law 12266
subst 12262 12258 12250 12265 12267
= 1 12261
* 12260 1
* 364 59
= 12270 12271
* 12231 1
* 512 59
= 12273 12274
all 12275
spec 86 127 1780
spec 12276 1 12277
spec 12272 364 12278
subst 12269 12259 12247 12279 12267
subst 12249 12259 12251 12268 12280
subst 12249 12251 11591 12257 12281
* 127 11925
* 364 12231
= 12284 11925
refl 12283
law 12286
subst 12285 11925 11592 12240 12287
* 11609 1
* 364 12237
= 12289 12290
spec 12276 364 12277
spec 12291 1 12292
subst 12246 12283 12247 12288 12293
subst 12246 12247 11591 12282 12294
refl 12229
law 12296
subst 12245 12228 11591 12295 12297
subst 12233 12234 11725 12243 12298
* 11721 1
+ 12289 12237
= 12300 12301
* 11881 1
* 11650 1
+ 12304 59
= 12303 12305
all 12306
spec 80 11590 1780
spec 12307 364 12308
spec 12302 1 12309
subst 12227 12229 11725 12299 12310
refl 12224
law 12312
subst 12226 12219 11725 12311 12313
+ 1 12221
= 12222 12315
spec 56 1 1780
refl 12220
law 12318
subst 12316 55 1 12317 12319
subst 12223 12224 11726 12314 12320
* 11722 1
+ 55 12300
= 12322 12323
spec 11932 11717 11933
spec 12324 1 12325
subst 12218 12220 11726 12321 12326
= 11582 64
subst 12328 3114 11718 11964 11585
subst 12215 12216 11726 12327 12329
refl 12212
law 12331
subst 12214 10386 11726 12330 12332
+ 1 11582
= 11588 12334
= 11579 1
= 11579 6267
= 11578 1
= 11578 70
refl 11572
law 12340
subst 12339 3114 11718 11964 12341
subst 12338 11752 11604 11798 12342
refl 11573
law 12344
subst 12337 11572 11604 12343 12345
subst 12336 11634 11597 11672 12346
+ 11573 10386
refl 12348
law 12349
subst 12335 11573 11597 12347 12350
subst 11589 12212 11980 12333 12351
subst 11589 11980 11600 12211 12352
subst 11589 11600 11566 11979 12353
subst 11581 10386 17 11587 12354
subst 11571 11573 512 11577 12355
mp 11567 11568 12356
intro 12357
mp 11564 1780 12358
intro 12359
gen 12360
mp 11559 1780 12361
intro 12362
dne 12363
mp 11556 1780 12364
intro 12365
gen 12366
mp 465 11551 12367
intro 12368
dne 12369
mp 479 11545 12370
intro 12371
intro 12372
intro 12373
gen 12374
gen 12375
gen 12376
gen 12377
gen 12378
mp 489 11538 12379
intro 12380
* 127 112
+ 12382 17
* 666 12383
+ 112 12384
= 12385 1
* 5 112
* 1 12387
* 17 112
* 1 12389
* 112 112
* 17 12391
* 1 12392
+ 17 12389
+ 5 12394
+ 12393 12395
+ 12390 12396
+ 12388 12397
+ 64 12398
* 5 12383
+ 12400 112
* 12401 561
+ 12402 17
= 1 12403
= 12403 1
+ 12393 12394
+ 12390 12406
+ 12388 12407
+ 64 12408
+ 12409 5
* 5 17
* 17 127
* 5 12412
* 112 127
* 5 12414
* 127 127
* 112 12416
* 5 12417
+ 112 12414
+ 12418 12419
+ 12415 12420
+ 12413 12421
+ 12411 12422
+ 12423 17
= 12424 1
+ 12408 5
+ 64 12426
+ 12422 17
+ 12411 12428
+ 12411 1
= 12429 12430
= 12428 1
+ 12407 5
+ 12388 12433
+ 12421 17
+ 12413 12435
+ 12413 1
= 12436 12437
= 12435 1
+ 12406 5
+ 12390 12440
+ 12420 17
+ 12415 12442
+ 12415 1
= 12443 12444
= 12442 1
+ 12394 5
+ 12393 12447
+ 12419 17
+ 12418 12449
+ 12418 1
= 12450 12451
= 12449 1
+ 5 12389
+ 17 12454
+ 112 25
+ 17 113
= 12456 12457
all 12173
spec 34 17 1780
spec 12459 5 12460
spec 12458 12389 12461
+ 12389 5
+ 17 12463
+ 12414 17
+ 112 12465
= 12466 113
+ 12414 1
+ 1 12414
= 12468 12469
spec 15 12389 1780
spec 12470 5 12471
refl 12464
law 12473
subst 12467 12463 12454 12472 12474
+ 12419 1
+ 112 12468
= 12476 12477
+ 9371 1
= 12479 12171
all 12480
spec 23 17 1780
spec 12481 12389 12482
spec 12478 5 12483
subst 12453 12464 12455 12475 12484
subst 12453 12455 12395 12462 12485
refl 12448
law 12487
subst 12452 12447 12395 12486 12488
+ 12420 1
+ 12418 12476
= 12490 12491
* 364 364
* 127 12493
* 17 12494
+ 12495 5
+ 12496 1
+ 12495 8
= 12497 12498
all 12499
spec 23 12393 1780
spec 12500 12394 12501
spec 12492 5 12502
subst 12446 12448 12396 12489 12503
refl 12441
law 12505
subst 12445 12440 12396 12504 12506
+ 12421 1
+ 12415 12490
= 12508 12509
* 17 11590
+ 12511 5
+ 12512 1
+ 12511 8
= 12513 12514
all 12515
spec 23 12390 1780
spec 12516 12406 12517
spec 12510 5 12518
subst 12439 12441 12397 12507 12519
refl 12434
law 12521
subst 12438 12433 12397 12520 12522
+ 12422 1
+ 12413 12508
= 12524 12525
* 112 364
* 17 12527
+ 12528 5
+ 12529 1
+ 12528 8
= 12530 12531
all 12532
spec 23 12388 1780
spec 12533 12407 12534
spec 12526 5 12535
subst 12432 12434 12398 12523 12536
refl 12427
law 12538
subst 12431 12426 12398 12537 12539
+ 12423 1
+ 12411 12524
= 12541 12542
+ 12463 1
+ 12389 8
= 12544 12545
all 12546
spec 23 64 1780
spec 12547 12408 12548
spec 12543 5 12549
subst 12425 12427 12399 12540 12550
= 12403 42
= 12402 1
+ 12390 17
+ 64 12554
* 12555 6244
+ 12415 112
+ 12411 12557
* 12558 6183
= 12559 1
+ 64 12388
+ 12561 12407
+ 12411 12413
+ 12563 1
+ 12411 12437
= 12564 12565
spec 12547 12388 12548
spec 12566 12407 12567
* 64 6244
* 12554 6244
+ 12569 12570
* 12411 6183
* 12557 6183
+ 12572 12573
= 12574 1
+ 12561 12570
+ 12563 12573
= 12577 12564
= 12573 1
+ 12390 12393
+ 12580 12394
+ 12415 12418
+ 12582 1
+ 12415 12451
= 12583 12584
spec 12516 12393 12517
spec 12585 12394 12586
* 12390 6244
* 17 6244
+ 12588 12589
* 12415 6183
* 112 6183
+ 12591 12592
= 12593 1
+ 12580 12589
+ 12582 12592
= 12596 12583
= 12592 1
+ 11765 12389
* 112 51
+ 12600 12414
= 12601 12469
spec 53 17 1780
refl 12599
law 12604
subst 12602 11765 17 12603 12605
* 112 216
+ 12600 238
= 12607 12608
* 127 8
* 127 5
+ 12611 12258
= 12610 12612
all 12613
spec 74 17 1780
spec 12614 51 12615
spec 12609 112 12616
subst 12598 12599 12394 12606 12617
refl 12595
law 12619
subst 12597 12589 12394 12618 12620
+ 1 12592
= 12593 12622
= 12591 1
* 12390 51
* 12390 112
+ 12625 12626
* 12415 51
* 12415 127
+ 12628 12629
= 12630 1
+ 12390 12626
+ 12415 12629
= 12633 12444
= 12629 1
* 12389 112
* 1 12636
* 12414 127
* 5 12638
= 12639 59
* 12414 1
* 112 12258
= 12641 12642
* 12611 1
* 127 59
= 12644 12645
all 12646
spec 86 17 1780
spec 12647 112 12648
spec 12643 112 12649
refl 12637
law 12651
subst 12640 12636 12392 12650 12652
* 12415 1
* 5 12641
= 12654 12655
spec 85 12389 12255
spec 12656 112 12657
subst 12635 12637 12393 12653 12658
refl 12632
law 12660
subst 12634 12626 12393 12659 12661
+ 1 12629
= 12630 12663
spec 53 12390 1780
refl 12627
law 12666
subst 12664 12625 12390 12665 12667
subst 12631 12632 12580 12662 12668
* 12415 216
+ 12628 12654
= 12670 12671
* 12511 8
* 12511 5
* 12511 1
+ 12674 12675
= 12673 12676
all 12677
spec 74 12390 1780
spec 12678 51 12679
spec 12672 112 12680
subst 12624 12627 12580 12669 12681
refl 12590
law 12683
subst 12623 12588 12580 12682 12684
subst 12594 12595 12581 12621 12685
* 12557 1
+ 12654 238
= 12687 12688
* 12512 1
+ 12675 59
= 12690 12691
all 12692
spec 80 12390 1780
spec 12693 17 12694
spec 12689 6244 12695
subst 12579 12590 12581 12686 12696
subst 12579 12581 12407 12587 12697
refl 12576
law 12699
subst 12578 12570 12407 12698 12700
+ 1 12573
= 12574 12702
= 12572 1
* 64 51
* 64 112
+ 12705 12706
* 12411 51
* 12411 127
+ 12708 12709
= 12710 1
+ 64 12706
+ 12411 12709
= 12713 12430
* 12411 1
* 5 70
= 12715 12716
spec 85 5 12255
spec 12717 112 12718
refl 12712
law 12720
subst 12714 12706 12388 12719 12721
+ 1 12709
= 12710 12723
spec 53 64 1780
refl 12707
law 12726
subst 12724 12705 64 12725 12727
subst 12711 12712 12561 12722 12728
* 12411 216
+ 12708 12715
= 12730 12731
* 12389 8
* 12389 5
* 12389 1
+ 12734 12735
= 12733 12736
all 12737
spec 74 64 1780
spec 12738 51 12739
spec 12732 112 12740
subst 12704 12707 12561 12729 12741
refl 12571
law 12743
subst 12703 12569 12561 12742 12744
subst 12575 12576 12562 12701 12745
* 12558 1
+ 12715 12687
= 12747 12748
* 12463 1
+ 12735 59
= 12750 12751
all 12752
spec 80 64 1780
spec 12753 12554 12754
spec 12749 6244 12755
subst 12560 12571 12562 12746 12756
subst 12560 12562 12409 12568 12757
* 12555 283
* 12558 561
= 12760 12747
refl 12759
law 12762
subst 12761 283 6244 6287 12763
* 1 561
= 12402 12765
= 12401 1
+ 64 12390
+ 12768 17
+ 12411 12415
+ 12770 1
+ 12411 12444
= 12771 12772
spec 12547 12390 12548
spec 12773 17 12774
= 12401 4547
= 12400 1
* 1 12454
* 5 25
+ 12411 59
= 12779 12780
spec 73 5 11816
spec 12781 12389 12782
= 12400 59
= 12383 1
= 12383 42
= 12258 12250
spec 66 112 1780
spec 12787 17 12788
refl 445
law 12790
subst 12786 348 12389 12789 12791
subst 12785 12463 12454 12472 12792
refl 448
law 12794
subst 12784 445 12454 12793 12795
subst 12777 12778 12768 12783 12796
refl 449
law 12798
subst 12776 448 12768 12797 12799
subst 12767 12769 12555 12775 12800
refl 450
law 12802
subst 12766 449 12555 12801 12803
subst 12553 12759 12556 12764 12804
subst 12553 12556 12409 12758 12805
refl 451
law 12807
subst 12552 450 12409 12806 12808
subst 12405 12410 12399 12551 12809
subst 12404 451 12399 12810 12808
+ 12393 12454
+ 12390 12812
+ 12388 12813
+ 64 12814
+ 17 12815
+ 17 12414
+ 12418 12817
+ 12415 12818
+ 12413 12819
+ 12411 12820
+ 112 12821
= 12822 1
+ 17 12814
+ 64 12824
+ 112 12820
+ 12411 12826
= 12827 12430
= 12826 1
+ 17 12813
+ 12388 12830
+ 112 12819
+ 12413 12832
= 12833 12437
= 12832 1
+ 17 12812
+ 12390 12836
+ 112 12818
+ 12415 12838
= 12839 12444
= 12838 1
+ 12393 12455
+ 112 12817
+ 12418 12843
= 12844 12451
refl 12842
law 12846
subst 12845 12455 12395 12462 12847
+ 112 12451
+ 12418 113
= 12849 12850
spec 12459 12393 12460
spec 12851 12454 12852
subst 12841 12842 12396 12848 12853
refl 12837
law 12855
subst 12840 12836 12396 12854 12856
+ 112 12444
+ 12415 113
= 12858 12859
spec 12459 12390 12460
spec 12860 12812 12861
subst 12835 12837 12397 12857 12862
refl 12831
law 12864
subst 12834 12830 12397 12863 12865
+ 112 12437
+ 12413 113
= 12867 12868
spec 12459 12388 12460
spec 12869 12813 12870
subst 12829 12831 12398 12866 12871
refl 12825
law 12873
subst 12828 12824 12398 12872 12874
+ 112 12430
+ 12411 113
= 12876 12877
spec 12459 64 12460
spec 12878 12814 12879
subst 12823 12825 12399 12875 12880
= 12385 113
= 12384 1
* 1 112
+ 1 12884
+ 51 12885
* 12886 12454
* 5 127
+ 5 12888
+ 51 12889
* 12890 12817
= 12891 1
+ 12388 12580
+ 64 12893
+ 12454 12894
+ 12413 12582
+ 12411 12896
+ 12817 12897
= 12898 1
+ 12393 12389
+ 12390 12900
+ 12388 12901
+ 64 12902
+ 5 12903
+ 12418 12414
+ 12415 12905
+ 12413 12906
+ 12411 12907
+ 17 12908
= 12909 1
+ 5 12902
+ 64 12911
+ 17 12907
+ 12411 12913
= 12914 12430
= 12913 1
+ 5 12901
+ 12388 12917
+ 17 12906
+ 12413 12919
= 12920 12437
= 12919 1
+ 5 12900
+ 12390 12923
+ 17 12905
+ 12415 12925
= 12926 12444
+ 17 12451
+ 12418 25
= 12928 12929
spec 12011 12393 12012
spec 12930 12389 12931
refl 12924
law 12933
subst 12927 12923 12812 12932 12934
+ 17 12444
+ 12415 25
= 12936 12937
spec 12011 12390 12012
spec 12938 12900 12939
subst 12922 12924 12813 12935 12940
refl 12918
law 12942
subst 12921 12917 12813 12941 12943
+ 17 12437
+ 12413 25
= 12945 12946
spec 12011 12388 12012
spec 12947 12901 12948
subst 12916 12918 12814 12944 12949
refl 12912
law 12951
subst 12915 12911 12814 12950 12952
+ 17 12430
+ 12411 25
= 12954 12955
spec 12011 64 12012
spec 12956 12902 12957
subst 12910 12912 12815 12953 12958
+ 12389 12894
+ 5 12960
+ 12414 12897
+ 17 12962
= 12963 25
= 12962 1
+ 12389 12893
+ 64 12966
+ 12414 12896
+ 12411 12968
= 12969 12430
= 12968 1
+ 12389 12580
+ 12388 12972
+ 12414 12582
+ 12413 12974
= 12975 12437
= 12974 1
+ 12389 12393
+ 12390 12978
+ 12414 12418
+ 12415 12980
= 12981 12444
spec 12470 12393 12471
refl 12979
law 12984
subst 12982 12978 12900 12983 12985
+ 12414 12444
+ 12415 12468
= 12987 12988
+ 11590 8
+ 11590 1
+ 5 12991
= 12990 12992
all 12993
spec 34 12389 1780
spec 12994 12390 12995
spec 12989 12393 12996
subst 12977 12979 12901 12986 12997
refl 12973
law 12999
subst 12976 12972 12901 12998 13000
+ 12414 12437
+ 12413 12468
= 13002 13003
spec 12994 12388 12995
spec 13004 12580 13005
subst 12971 12973 12902 13001 13006
refl 12967
law 13008
subst 12970 12966 12902 13007 13009
+ 12414 12430
+ 12411 12468
= 13011 13012
spec 12994 64 12995
spec 13013 12893 13014
subst 12965 12967 12903 13010 13015
refl 12961
law 13017
subst 12964 12960 12903 13016 13018
+ 12817 1
+ 17 12468
= 13020 13021
spec 11668 12389 11669
spec 13022 12894 13023
subst 12899 12961 12904 13019 13024
subst 12899 12904 12815 12959 13025
* 51 12454
* 12885 12454
+ 13027 13028
* 51 12817
* 12889 12817
+ 13030 13031
= 13032 1
+ 12454 13028
+ 12817 13031
= 13035 13020
= 13031 1
+ 12388 12393
+ 12768 13038
+ 12413 12418
+ 12770 13040
= 13041 1
+ 12390 13038
+ 64 13043
+ 12415 13040
+ 12411 13045
= 13046 12430
+ 12415 12437
+ 12413 12444
= 13048 13049
+ 12511 1
+ 5 13051
= 12514 13052
all 13053
spec 34 12390 1780
spec 13054 12388 13055
spec 13050 12393 13056
refl 13044
law 13058
subst 13047 13043 12893 13057 13059
spec 12773 13038 12774
subst 13042 13044 12894 13060 13061
* 12884 12454
+ 12778 13063
* 5 12817
* 12888 12817
+ 13065 13066
= 13067 1
+ 12768 13063
+ 12770 13066
= 13070 12771
= 13066 1
* 12884 5
* 12884 12389
+ 13073 13074
* 12888 17
* 12888 12414
+ 13076 13077
= 13078 1
+ 12388 13074
+ 12413 13077
= 13081 12437
= 13077 1
* 112 12389
* 1 13084
* 127 12414
* 5 13086
= 13087 59
= 13086 1
* 348 112
* 12382 127
= 13091 12250
refl 13090
law 13093
subst 13092 348 12389 12789 13094
= 1 13091
* 12382 1
* 127 238
= 13097 13098
all 12272
spec 86 112 1780
spec 13100 17 13101
spec 13099 112 13102
subst 13096 13090 13084 13103 13094
subst 13089 13090 12636 13095 13104
subst 13089 12636 12392 12650 13105
refl 13085
law 13107
subst 13088 13084 12392 13106 13108
* 12888 1
* 5 12258
= 13110 13111
spec 85 112 12255
spec 13112 12389 13113
subst 13083 13085 12393 13109 13114
refl 13080
law 13116
subst 13082 13074 12393 13115 13117
+ 1 13077
= 13078 13119
= 13076 1
* 1 148
* 5 146
= 13123 59
spec 12787 5 12788
refl 13122
law 13126
subst 13124 148 12387 13125 13127
spec 13112 5 13113
subst 13121 13122 12388 13128 13129
refl 13075
law 13131
subst 13120 13073 12388 13130 13132
subst 13079 13080 13038 13118 13133
* 12888 25
+ 13076 13110
= 13135 13136
* 17 364
* 13138 8
* 13138 5
* 13138 1
+ 13140 13141
= 13139 13142
all 13143
spec 74 12884 1780
spec 13144 5 13145
spec 13137 12389 13146
subst 13072 13075 13038 13134 13147
refl 13069
law 13149
subst 13071 13063 13038 13148 13150
+ 1 13066
= 13067 13152
refl 13064
law 13154
subst 13153 12778 12768 12783 13155
subst 13068 13069 13039 13151 13156
* 12889 1
+ 59 13110
= 13158 13159
spec 79 12884 11842
spec 13160 12454 13161
subst 13037 13064 13039 13157 13162
subst 13037 13039 12894 13062 13163
refl 13034
law 13165
subst 13036 13028 12894 13164 13166
+ 1 13031
= 13032 13168
= 13030 1
* 51 12389
+ 717 13171
* 51 12414
+ 6989 13173
= 13174 1
+ 5 13171
+ 17 13173
= 13177 25
spec 56 12389 1780
refl 13176
law 13180
subst 13178 13171 12389 13179 13181
+ 1 13173
= 13174 13183
spec 56 5 1780
refl 13172
law 13186
subst 13184 717 5 13185 13187
subst 13175 13176 12454 13182 13188
* 51 25
+ 6989 55
= 13190 13191
* 51 8
+ 717 55
= 13193 13194
all 13195
spec 74 51 1780
spec 13196 5 13197
spec 13192 12389 13198
subst 13170 13172 12454 13189 13199
refl 13029
law 13201
subst 13169 13027 12454 13200 13202
subst 13033 13034 12895 13167 13203
* 12890 1
+ 55 13158
= 13205 13206
spec 11932 12885 11933
spec 13207 12454 13208
subst 12892 13029 12895 13204 13209
subst 12892 12895 12815 13026 13210
* 12886 445
* 12890 12383
= 13213 13205
refl 13212
law 13215
subst 13214 445 12454 12793 13216
* 1 12383
= 12384 13218
= 666 1
+ 12885 51
+ 12889 51
= 13222 1
+ 51 12884
+ 1 13224
+ 5 216
+ 51 8
= 13226 13227
spec 34 1 1780
spec 33 51 13229
spec 13228 12884 13230
+ 12884 51
+ 1 13232
+ 12888 51
+ 5 13234
= 13235 8
+ 12888 1
+ 1 12888
= 13237 13238
spec 15 12884 1780
spec 13239 51 13240
refl 13233
law 13242
subst 13236 13232 13224 13241 13243
+ 12889 1
+ 5 13237
= 13245 13246
spec 22 12884 11711
spec 13247 51 13248
subst 13223 13233 13225 13244 13249
subst 13223 13225 12886 13231 13250
s 12885
= 1 13222
+ 12885 0
s 13254
+ 12889 0
s 13256
= 13257 193
add0 12885
law 13259
refl 13255
law 13261
subst 13258 13254 12885 13260 13262
addS 12885 0
law 13264
subst 13223 13255 13252 13263 13265
refl 13221
law 13267
subst 13253 13221 13252 13266 13268
= 666 193
= 568 1
* 6244 1
* 6183 5
= 13273 1
+ 55 238
+ 717 12611
= 13276 1
+ 1 238
+ 5 12611
= 13279 8
spec 12787 1 12788
refl 13278
law 13282
subst 13280 238 12884 13281 13283
+ 1 12611
= 13276 13285
refl 13275
law 13287
subst 13286 55 1 12317 13288
subst 13277 13278 12885 13284 13289
* 6183 1
+ 55 12258
= 13291 13292
spec 11932 112 11933
spec 13293 1 13294
subst 13274 13275 12885 13290 13295
= 568 64
refl 288
law 13298
subst 13297 283 6244 6287 13299
subst 13271 13272 12885 13296 13300
refl 444
law 13302
subst 13270 288 12885 13301 13303
subst 13220 13252 13221 13269 13304
subst 13220 13221 12886 13251 13305
refl 446
law 13307
subst 13219 444 12886 13306 13308
subst 12883 13212 12887 13217 13309
subst 12883 12887 12815 13211 13310
refl 447
law 13312
subst 12882 446 12815 13311 13313
subst 12386 12816 12399 12881 13314
subst 12386 12399 451 12811 13315
gen 13316
gen 13317
gen 13318
gen 13319
mp 456 12381 13320
intro 13321
imp 423 11133
all 13323
imp 13324 89
all 13325
imp 13326 89
imp 204 13327
all 13328
spec 13328 1 1780
mp 92 13330 1981
intro 13331
imp 287 11133
all 13333
imp 13334 89
all 13335
imp 13336 89
imp 379 13337
imp 13328 13338
all 13339
imp 2921 434
all 13341
imp 13342 89
all 13343
imp 13344 89
imp 97 13345
ind 13328
* 1375 1
* 303 0
s 13349
= 13348 13350
imp 13351 89
all 13352
imp 13353 89
imp 2921 13354
all 13355
spec 13343 0 1780
mp 2921 2949 1780
mp 97 13358 3001
mp 180 2933 13359
intro 13360
dne 13361
intro 13362
gen 13363
mp 13356 13357 13364
intro 13365
intro 13366
mp 13346 13347 13367
spec 10346 5 10347
mp 102 13369 2199
mp 379 13370 1780
mp 204 1780 13371
* 3207 17
s 13373
= 11141 13374
imp 13375 89
all 13376
imp 13377 89
imp 2879 13378
all 13379
imp 13380 89
all 13381
imp 13382 89
* 384 5
= 13384 11341
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
* 514 5
= 13391 11352
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 1566 13398
imp 11280 13399
imp 9838 13400
imp 9831 13401
imp 2576 9885
imp 229 13403
all 13404
* 685 5
s 11377
= 13406 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 379 13414
imp 9966 13415
imp 13405 13416
imp 9881 13417
all 13418
= 216 519
imp 13420 89
all 13421
imp 13422 89
= 59 690
imp 13424 89
all 13425
imp 13426 89
imp 363 13427
imp 229 13428
all 13429
* 806 5
* 3352 1
s 13432
= 13431 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 379 13440
imp 375 13441
imp 13430 13442
imp 13423 13443
all 13444
all 13445
spec 400 112 1780
spec 13446 17 13447
spec 13419 17 13448
spec 13402 5 13449
mp 359 13450 1780
mp 371 13451 1780
mp 3868 13452 4141
mp 828 13453 1780
* 3300 17
s 13455
= 11506 13456
imp 13457 89
all 13458
imp 13459 89
imp 3092 13460
all 13461
imp 13462 89
all 13463
imp 13464 89
* 2381 1
* 10134 17
s 13467
= 13466 13468
imp 13469 89
all 13470
imp 13471 89
imp 3562 13472
all 13473
imp 13474 89
all 13475
imp 13476 89
* 127 13456
+ 13478 17
* 3300 13479
s 13480
= 11506 13481
imp 13482 89
all 13483
imp 13484 89
imp 3092 13485
all 13486
* 17 11341
+ 13488 1
spec 13475 13489 1780
* 806 1
= 13491 5
imp 13492 89
all 13493
imp 13494 89
s 11582
* 11190 13496
* 112 13496
+ 13498 5
* 3207 13499
s 13500
= 1 13481
* 3300 1
s 13503
* 127 13504
+ 13505 1
* 3300 13506
s 13507
* 11482 13504
= 13508 13509
* 10134 1
s 13511
* 5 13512
+ 13513 1
* 10134 13514
s 13515
* 10134 5
s 13517
* 13518 13512
= 13516 13519
all 13520
spec 411 3207 1780
spec 13521 112 13522
spec 13510 5 13523
refl 13501
law 13525
subst 13502 13501 13497 13524 13526
= 1 127
imp 13528 89
* 11482 13456
= 11506 13530
imp 13531 89
all 13532
imp 13533 89
* 10134 364
s 13535
= 13491 13536
imp 13537 89
all 13538
imp 13539 89
* 13536 5
= 13491 13541
imp 13542 89
all 13543
imp 13544 89
imp 13540 13545
= 11434 17
imp 13547 89
all 13548
imp 13549 89
= 11434 69
imp 13551 89
all 13552
imp 13553 89
imp 13550 13554
all 13555
* 193 512
s 13557
spec 249 13558 1780
spec 13556 11190 13559
spec 13546 13496 13560
= 13466 13536
imp 13562 89
all 13563
imp 13564 89
imp 2324 13565
spec 13566 1 1780
spec 209 127 11085
spec 252 1 1780
spec 251 127 13569
mp 3092 13570 1780
mp 1503 13568 13571
mp 13529 13572 1780
mp 2246 13567 13573
mp 11510 13561 13574
mp 13534 1780 13575
intro 13576
* 10134 112
s 13578
* 13536 13579
= 13466 13580
imp 13581 89
all 13582
imp 13583 89
subst 1174 1 127 1780 6347
* 893 690
s 13586
* 13587 1
= 13588 5
imp 13589 89
all 13590
imp 13591 89
* 13496 11190
= 1 13530
* 11482 1
* 1 11482
= 13595 13596
spec 66 11190 1780
spec 13597 13496 13598
refl 13497
law 13600
subst 13594 13497 13593 13599 13601
* 8929 1
= 13603 13456
imp 13604 89
all 13605
imp 13606 89
= 13588 13579
imp 13608 89
all 13609
imp 13610 89
* 13579 5
= 13588 13612
imp 13613 89
all 13614
imp 13615 89
imp 13611 13616
* 1136 811
s 13618
* 13619 1
= 13620 17
imp 13621 89
all 13622
imp 13623 89
= 13620 69
imp 13625 89
all 13626
imp 13627 89
imp 13624 13628
all 13629
spec 249 4645 1780
spec 13630 13496 13631
spec 13617 11190 13632
* 4645 17
= 13634 13496
spec 13605 17 1780
mp 13635 13636 1780
intro 13637
mp 13607 13633 13638
subst 13592 13593 13497 13602 13639
subst 13584 127 1 13585 13640
mp 13534 1780 13641
intro 13642
mp 13529 13577 13643
intro 13644
dne 13645
subst 13495 13497 13501 13527 13646
intro 13647
gen 13648
mp 13487 13490 13649
intro 13650
mp 13477 1780 13651
intro 13652
gen 13653
mp 13387 1780 13654
intro 13655
dne 13656
mp 13465 1780 13657
intro 13658
gen 13659
mp 13390 13454 13660
intro 13661
dne 13662
mp 13383 1780 13663
intro 13664
gen 13665
mp 13326 13372 13666
intro 13667
dne 13668
intro 13669
intro 13670
gen 13671
mp 13340 13368 13672
mp 13329 13332 13673
intro 13674
intro 13675
gen 13676
gen 13677
mp 443 13322 13678
intro 13679
s 148
* 17 13681
+ 13682 5
* 112 13683
s 13684
= 13685 1
* 17 17
* 5 13687
* 1 13688
* 1 17
+ 13690 12411
+ 13689 13691
+ 51 13692
s 348
* 13694 13681
= 1 13695
= 13695 1
+ 51 12411
+ 51 13690
* 13698 13699
+ 51 12389
+ 51 12387
* 13701 13702
= 13703 1
+ 13689 12411
+ 13699 13705
* 5 12392
+ 13707 12389
+ 13702 13708
= 13709 1
+ 13690 13705
+ 51 13711
+ 12387 13708
+ 51 13713
= 13714 216
+ 13707 1
+ 12387 13716
+ 12387 1
+ 13707 13718
= 13717 13719
+ 12412 8
+ 12412 1
+ 5 13722
= 13721 13723
all 13724
spec 34 13690 1780
spec 13725 13689 13726
spec 13720 12411 13727
refl 13712
law 13729
subst 13715 13711 13692 13728 13730
+ 13702 1
+ 51 13718
= 13732 13733
+ 11928 1
= 13735 13227
all 13736
spec 23 51 1780
spec 13737 13690 13738
spec 13734 13705 13739
subst 13710 13712 13693 13731 13740
* 51 13699
* 12411 13699
+ 13742 13743
* 51 13702
* 12389 13702
+ 13745 13746
= 13747 1
+ 13699 13743
+ 13702 13746
= 13750 13732
= 13746 1
+ 12411 13689
+ 12389 1
+ 1 12389
= 13754 13755
spec 15 12411 1780
spec 13756 13689 13757
* 12411 13690
+ 12708 13759
* 12389 51
* 12389 12387
+ 13761 13762
= 13763 1
+ 12411 13759
+ 12389 13762
= 13766 13754
= 13762 1
* 1 13687
* 5 13769
* 5 12391
* 17 13771
= 13772 1
* 64 13687
spec 12717 13687 12718
* 59 13687
* 69 12391
* 1 12391
= 13777 13778
= 70 13690
spec 66 5 1780
spec 13780 1 13781
refl 13776
law 13783
subst 13779 59 64 13782 13784
= 1 13777
* 148 1
* 112 59
= 13787 13788
all 13789
spec 86 5 1780
spec 13790 1 13791
spec 84 13687 13792
subst 13786 13776 13770 13793 13784
subst 13773 13776 13774 13785 13794
subst 13773 13774 13689 13775 13795
* 17 13690
* 5 13797
* 112 12387
* 17 13799
= 13800 70
= 13799 1
* 13690 17
* 12387 1
* 5 238
= 13804 13805
spec 85 17 12255
spec 13806 17 13807
* 70 17
* 148 112
= 13810 12884
= 238 12884
spec 66 17 1780
spec 13812 1 13813
refl 13809
law 13815
subst 13811 70 13690 13814 13816
= 1 13810
spec 12647 1 12648
spec 13789 17 13819
subst 13818 13809 13797 13820 13816
subst 13802 13809 13803 13817 13821
subst 13802 13803 13769 13808 13822
refl 13798
law 13824
subst 13801 13797 13769 13823 13825
* 17 238
= 12735 13827
spec 13790 17 13791
spec 13828 13690 13829
subst 13768 13798 13770 13826 13830
subst 13768 13770 13689 13796 13831
refl 13765
law 13833
subst 13767 13759 13689 13832 13834
+ 1 13762
= 13763 13836
spec 53 12411 1780
refl 13760
law 13839
subst 13837 12708 12411 13838 13840
subst 13764 13765 13753 13835 13841
* 12389 216
+ 13761 12735
= 13843 13844
* 12414 8
* 12414 5
+ 13847 12641
= 13846 13848
all 13849
spec 74 12411 1780
spec 13850 51 13851
spec 13845 13690 13852
subst 13752 13760 13753 13842 13853
subst 13752 13753 13705 13758 13854
refl 13749
law 13856
subst 13751 13743 13705 13855 13857
+ 1 13746
= 13747 13859
= 13745 1
* 51 51
* 51 13690
+ 13862 13863
* 51 12387
+ 13862 13865
= 13866 1
+ 51 13863
+ 51 13865
= 13869 216
spec 56 13690 1780
refl 13868
law 13872
subst 13870 13863 13690 13871 13873
+ 1 13865
= 13866 13875
spec 56 51 1780
refl 13864
law 13878
subst 13876 13862 51 13877 13879
subst 13867 13868 13699 13874 13880
* 51 216
+ 13862 55
= 13882 13883
spec 13196 51 13197
spec 13884 13690 13885
subst 13861 13864 13699 13881 13886
refl 13744
law 13888
subst 13860 13742 13699 13887 13889
subst 13748 13749 13706 13858 13890
* 13701 1
+ 55 12735
= 13892 13893
spec 11932 12411 11933
spec 13894 13699 13895
subst 13704 13744 13706 13891 13896
subst 13704 13706 13693 13741 13897
* 13698 402
* 13701 13681
= 13900 13892
= 13681 1
+ 13690 51
+ 1 12387
= 13718 13904
spec 15 13690 1780
spec 13905 51 13906
s 13690
+ 12387 51
= 1 13909
= 13909 1
+ 13690 0
s 13912
+ 12387 0
s 13914
= 13915 193
add0 13690
law 13917
refl 13913
law 13919
subst 13916 13912 13690 13918 13920
addS 13690 0
law 13922
subst 13911 13913 13908 13921 13923
refl 13903
law 13925
subst 13910 13903 13908 13924 13926
= 13681 193
refl 402
law 13929
subst 13928 70 13690 13814 13930
subst 13902 13908 13903 13927 13931
subst 13902 13903 13699 13907 13932
refl 13899
law 13934
subst 13901 402 13699 13933 13935
* 1 13681
= 13695 13937
= 13694 1
+ 12411 51
spec 13756 51 13757
s 12411
+ 12389 51
= 1 13943
= 13943 1
+ 12411 0
s 13946
+ 12389 0
s 13948
= 13949 193
add0 12411
law 13951
refl 13947
law 13953
subst 13950 13946 12411 13952 13954
addS 12411 0
law 13956
subst 13945 13947 13942 13955 13957
refl 13940
law 13959
subst 13944 13940 13942 13958 13960
= 13694 193
spec 13812 5 13813
refl 407
law 13964
subst 13962 69 12411 13963 13965
subst 13939 13942 13940 13961 13966
subst 13939 13940 13698 13941 13967
refl 408
law 13969
subst 13938 407 13698 13968 13970
subst 13697 13899 13700 13936 13971
subst 13697 13700 13693 13898 13972
subst 13696 408 13693 13973 13970
+ 13692 51
+ 12387 12389
+ 13707 13976
+ 13977 51
= 13978 1
+ 51 13691
+ 13689 13980
+ 13707 216
+ 51 13716
= 13982 13983
* 17 12417
+ 13985 8
+ 13985 1
+ 5 13987
= 13986 13988
all 13989
spec 34 13689 1780
spec 13990 51 13991
spec 13984 13691 13992
+ 13691 51
+ 13689 13994
+ 13976 51
+ 13707 13996
= 13997 13716
= 13996 1
+ 13690 13698
+ 12387 216
= 14001 13733
spec 13725 51 13726
spec 14002 12411 14003
+ 13690 13940
+ 12387 13943
= 14006 13718
refl 14005
law 14008
subst 14007 13940 13698 13941 14009
+ 13976 1
+ 12387 13754
= 14011 14012
+ 12412 5
+ 14014 1
= 14015 13721
all 14016
spec 23 13690 1780
spec 14017 12411 14018
spec 14013 51 14019
subst 13999 14005 14000 14010 14020
subst 13999 14000 13980 14004 14021
refl 13995
law 14023
subst 13998 13994 13980 14022 14024
+ 13977 1
+ 13707 14011
= 14026 14027
+ 13985 5
+ 14029 1
= 14030 13986
all 14031
spec 23 13689 1780
spec 14032 13691 14033
spec 14028 51 14034
subst 13979 13995 13981 14025 14035
subst 13979 13981 13693 13993 14036
s 13692
= 1 13978
+ 13692 0
s 14040
+ 13977 0
s 14042
= 14043 193
add0 13692
law 14045
refl 14041
law 14047
subst 14044 14040 13692 14046 14048
addS 13692 0
law 14050
subst 13979 14041 14038 14049 14051
refl 13975
law 14053
subst 14039 13975 14038 14052 14054
= 13685 193
= 13684 1
* 1 12411
+ 14058 5
+ 1 14059
* 17 14060
* 5 12389
+ 14062 17
+ 5 14063
* 112 14064
= 14065 1
* 17 14059
+ 70 14067
* 112 14063
+ 148 14069
= 14070 1
+ 13690 14067
+ 12387 14069
= 14073 13718
= 14069 1
* 17 14058
+ 14076 69
* 112 14062
+ 14078 348
= 14079 1
+ 13689 69
+ 13707 348
= 14082 13716
refl 14081
law 14084
subst 14083 69 12411 13963 14085
+ 1 348
= 14079 14087
= 14078 1
* 17 12411
* 1 14090
* 5 13084
= 14092 59
= 13084 1
* 12411 17
spec 13828 17 13829
* 69 17
= 13090 12884
refl 14097
law 14099
subst 14098 69 12411 13963 14100
= 1 13090
* 348 1
* 112 70
= 14103 14104
spec 12647 5 12648
spec 14105 17 14106
subst 14102 14097 14090 14107 14100
subst 14094 14097 14095 14101 14108
subst 14094 14095 13688 14096 14109
refl 14091
law 14111
subst 14093 14090 13688 14110 14112
* 13690 12411
spec 13806 12411 13807
* 70 12411
* 148 12389
= 14117 12390
refl 14116
law 14119
subst 14118 70 13690 13814 14120
= 1 14117
spec 13789 12411 13819
subst 14122 14116 14076 14123 14120
subst 14089 14116 14114 14121 14124
subst 14089 14114 14091 14115 14125
subst 14089 14091 13689 14113 14126
refl 14077
law 14128
subst 14088 14076 13689 14127 14129
subst 14080 14081 13705 14086 14130
+ 14062 1
* 112 14132
+ 14078 238
= 14133 14134
spec 12614 14058 12615
spec 14135 5 14136
subst 14075 14077 13705 14131 14137
refl 14072
law 14139
subst 14074 14067 13705 14138 14140
+ 1 14069
= 14070 14142
refl 14068
law 14144
subst 14143 70 13690 13814 14145
subst 14071 14072 13711 14141 14146
spec 12614 1 12615
spec 11778 14059 14148
subst 14066 14068 13711 14147 14149
subst 14066 13711 13692 13728 14150
= 13684 238
= 13683 1
+ 14059 1
+ 14063 5
= 14155 1
+ 14058 13
+ 14062 8
+ 5 14132
= 14158 14159
* 17 12414
+ 14161 8
+ 14161 1
+ 5 14163
= 14162 14164
all 14165
spec 34 14058 1780
spec 14166 1 14167
spec 14160 5 14168
+ 14058 8
+ 14062 18
= 14171 14132
refl 14170
law 14173
subst 14172 8 13 11969 14174
+ 14063 1
+ 14062 25
= 14176 14177
+ 14161 5
+ 14179 1
= 14180 14162
all 14181
spec 23 14058 1780
spec 14182 5 14183
spec 14178 1 14184
subst 14156 14170 14157 14175 14185
subst 14156 14157 14060 14169 14186
= 13683 13
= 13682 1
* 5 13699
* 17 13702
= 14191 1
+ 5 14058
spec 11108 14058 11109
* 5 13690
+ 11762 14195
* 17 12387
+ 11765 14197
= 14198 1
+ 5 14195
+ 17 14197
= 14201 25
= 14197 1
* 64 17
spec 12717 17 12718
* 59 17
* 69 112
= 14207 12884
refl 14206
law 14209
subst 14208 59 64 13782 14210
= 1 14207
spec 84 17 13792
subst 14212 14206 14195 14213 14210
subst 14203 14206 14204 14211 14214
subst 14203 14204 14058 14205 14215
refl 14200
law 14217
subst 14202 14195 14058 14216 14218
+ 1 14197
= 14198 14220
refl 14196
law 14222
subst 14221 11762 5 11788 14223
subst 14199 14200 14193 14219 14224
spec 11795 13690 11796
subst 14192 14196 14193 14225 14226
subst 14192 14193 14059 14194 14227
= 13682 70
refl 403
law 14230
subst 14229 402 13699 13933 14231
subst 14189 14190 14059 14228 14232
refl 404
law 14234
subst 14188 403 14059 14233 14235
subst 14153 14154 14060 14187 14236
refl 405
law 14238
subst 14152 404 14060 14237 14239
subst 14057 14061 13692 14151 14240
refl 406
law 14242
subst 14056 405 13692 14241 14243
subst 13686 14038 13975 14055 14244
subst 13686 13975 13693 14037 14245
subst 13686 13693 408 13974 14246
gen 14247
gen 14248
gen 14249
mp 412 13680 14250
intro 14251
* 8016 5
* 4645 1
s 14254
= 14253 14255
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
= 58 364
imp 14263 89
all 14264
spec 9837 193 1780
spec 220 1 1780
mp 220 14266 14267
= 113 127
imp 14269 89
all 14270
imp 14271 89
imp 635 186
imp 9725 14273
spec 2946 17 2947
spec 14274 112 14275
+ 193 5
= 14277 17
spec 421 5 1780
+ 6 17
= 14280 1
+ 51 13
+ 168 5
= 1 14283
= 14283 1
+ 4544 5
= 14286 1
+ 51 18
= 14288 216
refl 13227
law 14290
subst 14289 8 13 11969 14291
+ 4544 1
+ 51 25
= 14293 14294
spec 13737 5 13738
spec 14295 1 14296
subst 14287 13227 14282 14292 14297
= 14283 13
spec 11108 51 11109
= 1 4532
= 4532 1
= 4556 193
add0 5
law 14304
refl 4942
law 14306
subst 14303 4941 5 14305 14307
addS 5 0
law 14309
subst 14302 4942 6 14308 14310
refl 4540
law 14312
subst 14301 4540 6 14311 14313
subst 4575 4540 11928 14300 14314
refl 7
law 14316
subst 14299 6 11928 14315 14317
subst 14285 13735 14282 14298 14318
subst 14284 7 14282 14319 14317
+ 216 5
spec 13737 1 13738
spec 13736 5 14322
= 14280 42
refl 14277
law 14325
subst 14324 193 216 4955 14326
subst 14281 14321 14282 14323 14327
subst 14281 14282 7 14320 14328
subst 14281 7 17 1780 14329
mp 14278 14279 14330
intro 14331
mp 423 14276 14332
mp 14272 14333 1780
mp 1566 14268 14334
* 9987 5
s 13603
= 14336 14337
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
* 8016 1
* 8015 8015
* 8015 14346
s 14347
= 14345 14348
imp 14349 89
all 14350
= 216 8015
imp 14352 89
all 14353
imp 14354 89
spec 346 380 1780
= 216 568
imp 14357 89
all 14358
imp 14359 89
imp 229 14360
imp 11288 14361
spec 236 168 1780
spec 14362 364 14363
mp 11284 14364 11319
mp 9881 14365 1780
mp 14355 14356 14366
* 563 690
s 14368
* 14369 5
s 13588
= 14370 14371
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
* 561 17
* 561 9986
* 14379 14380
+ 14381 5
* 9987 14382
= 14383 14337
imp 14384 89
all 14385
imp 14386 89
* 283 8015
* 1392 14388
+ 14389 1
spec 14376 14390 1780
* 8016 14390
* 4645 14389
s 14393
= 14392 14394
spec 14385 14389 1780
= 14383 1
* 8016 14389
+ 14398 14345
* 9987 14381
+ 14400 14336
= 14401 1
+ 14398 14348
* 9986 9986
* 9986 14404
s 14405
+ 14400 14406
= 14407 1
* 513 14389
s 14409
+ 14398 14410
* 4682 14381
s 14412
+ 14400 14413
= 14414 1
+ 8016 513
* 14416 14389
s 14417
+ 9987 4682
* 14419 14381
s 14420
* 1 14381
s 14422
= 14421 14423
= 1 8929
= 8929 1
+ 283 168
* 14427 512
s 14428
+ 561 283
* 14430 519
s 14431
= 14432 1
+ 8015 513
s 14434
= 1 14419
+ 9987 1
+ 9986 1
s 14438
= 14437 14439
spec 11 8015 1780
spec 14440 513 14441
refl 14416
law 14443
subst 14436 14416 14435 14442 14444
= 14432 193
* 14430 1
+ 571 288
= 14447 14448
+ 563 5
* 14450 1
+ 10573 59
= 14451 14452
all 14453
spec 80 283 1780
spec 14454 168 14455
spec 14449 512 14456
refl 14429
law 14458
subst 14446 14428 14434 14457 14459
subst 14433 14435 14416 14445 14460
* 1 519
s 14462
= 8929 14463
+ 283 17
s 14465
= 1 14430
addS 283 17
law 14468
refl 14427
law 14470
subst 14467 14427 14466 14469 14471
= 563 193
+ 561 112
= 1 14474
refl 14465
law 14476
subst 14475 14465 127 1780 14477
refl 561
law 14479
subst 14473 127 14465 14478 14480
subst 11940 14466 14427 14472 14481
refl 4645
law 14483
subst 14464 561 14427 14482 14484
subst 14426 14429 14416 14461 14485
subst 14425 4645 14416 14486 14484
refl 14418
law 14488
subst 14424 14416 4645 14487 14489
+ 14398 14409
s 14491
+ 14400 14412
s 14493
= 14494 193
= 1 14420
* 14419 1
* 9987 1
* 4682 1
+ 14498 14499
= 14497 14500
+ 14369 5
* 14502 1
* 14369 1
+ 14504 59
= 14503 14505
all 14506
spec 80 8016 1780
spec 14507 513 14508
spec 14501 14389 14509
refl 14417
law 14511
subst 14496 14417 14491 14510 14512
refl 14492
law 14514
subst 14495 14491 14417 14513 14515
addS 14398 14409
law 14517
subst 14415 14492 14418 14516 14518
subst 14415 14418 14394 14490 14519
+ 14400 193
= 14407 14521
= 1 14412
= 14412 1
* 168 1392
* 512 14388
* 14525 14526
* 519 14380
* 1 14528
= 14529 14405
* 283 14379
= 1 14531
= 14531 1
* 168 5
* 283 14534
* 283 17
* 561 14536
= 14537 571
refl 14535
law 14539
subst 14538 14534 512 1780 14540
+ 14062 12387
+ 12411 14542
+ 5 14543
= 1 14537
= 14537 1
+ 5 12411
* 6244 14547
* 6183 12394
= 14549 1
+ 14547 14542
+ 12394 1
+ 17 13754
= 14552 14553
spec 11668 12411 11669
spec 14554 14542 14555
* 51 14547
* 112 14547
+ 14557 14558
* 51 12394
* 127 12394
+ 14560 14561
= 14562 1
+ 14547 14558
+ 12394 14561
= 14565 14552
= 14561 1
+ 12387 14062
+ 1 12412
= 13722 14569
spec 15 12387 1780
spec 14570 14062 14571
* 112 12411
+ 148 14573
* 127 12389
+ 146 14575
= 14576 1
+ 12387 14573
+ 12412 14575
= 14579 13722
= 14575 1
* 5 348
* 17 12382
= 14583 70
refl 14582
law 14585
subst 14584 348 12389 12789 14586
* 12387 17
* 12412 1
* 17 12258
= 14589 14590
spec 13790 112 13791
spec 14591 17 14592
* 148 17
* 146 112
= 14595 12884
refl 14594
law 14597
subst 14596 148 12387 13125 14598
= 1 14595
* 146 1
* 127 70
= 14601 14602
spec 13100 5 13101
spec 14603 17 14604
subst 14600 14594 14573 14605 14598
subst 14581 14594 14588 14599 14606
subst 14581 14588 14582 14593 14607
subst 14581 14582 14062 14587 14608
refl 14578
law 14610
subst 14580 14573 14062 14609 14611
+ 1 14575
= 14576 14613
refl 14574
law 14615
subst 14614 148 12387 13125 14616
subst 14577 14578 14568 14612 14617
* 127 25
+ 146 12258
= 14619 14620
* 364 8
+ 12260 11925
= 14622 14623
all 14624
spec 74 112 1780
spec 14625 5 14626
spec 14621 12411 14627
subst 14567 14574 14568 14618 14628
subst 14567 14568 14542 14572 14629
refl 14564
law 14631
subst 14566 14558 14542 14630 14632
+ 1 14561
= 14562 14634
= 14560 1
* 51 12411
+ 717 14637
+ 6989 13171
= 14639 1
+ 5 14637
+ 17 13171
= 14642 25
spec 56 12411 1780
refl 14641
law 14645
subst 14643 14637 12411 14644 14646
+ 1 13171
= 14639 14648
refl 14638
law 14650
subst 14649 717 5 13185 14651
subst 14640 14641 14547 14647 14652
spec 13192 12411 13198
subst 14636 14638 14547 14653 14654
refl 14559
law 14656
subst 14635 14557 14547 14655 14657
subst 14563 14564 14551 14633 14658
spec 13293 14547 13294
subst 14550 14559 14551 14659 14660
subst 14550 14551 14544 14556 14661
* 6244 14534
* 6183 14536
= 14664 13291
= 14536 1
* 4544 5
* 6244 17
= 14668 1
+ 717 69
+ 6989 348
= 14671 1
+ 5 69
+ 17 348
= 14674 25
refl 14673
law 14676
subst 14675 69 12411 13963 14677
= 14671 14087
refl 14670
law 14680
subst 14679 717 5 13185 14681
subst 14672 14673 14547 14678 14682
= 13272 13275
spec 11932 17 11933
spec 14684 5 14685
subst 14669 14670 14547 14683 14686
= 14536 13690
refl 14534
law 14689
subst 14688 168 4544 4569 14690
subst 14666 14667 14547 14687 14691
refl 14663
law 14693
subst 14665 14534 14547 14692 14694
* 1 14536
= 14537 14696
subst 14697 283 6244 6287 14540
subst 14546 14663 14548 14695 14698
subst 14546 14548 14544 14662 14699
subst 14545 14535 14544 14700 14540
+ 5 12387
* 4544 14702
+ 17 12412
* 6244 14704
= 14705 1
+ 12411 14062
+ 14702 14707
+ 12389 14161
+ 14704 14709
= 14710 1
+ 12387 14707
+ 5 14712
+ 12412 14709
+ 17 14714
= 14715 25
= 14714 1
+ 12411 14568
+ 12412 14161
+ 12389 14719
= 14720 13754
refl 14718
law 14722
subst 14721 14568 14542 14572 14723
+ 12412 13754
+ 12389 13722
= 14725 14726
+ 12527 8
+ 12527 1
+ 5 14729
= 14728 14730
all 14731
spec 34 12387 1780
spec 14732 12411 14733
spec 14727 14062 14734
subst 14717 14718 14543 14724 14735
refl 14713
law 14737
subst 14716 14712 14543 14736 14738
+ 14704 1
+ 17 13722
= 14740 14741
spec 11668 12387 11669
spec 14742 14707 14743
subst 14711 14713 14544 14739 14744
* 51 14702
* 17 14702
+ 14746 14747
* 51 14704
* 112 14704
+ 14749 14750
= 14751 1
+ 14702 14747
+ 14704 14750
= 14754 14740
= 14750 1
+ 69 14197
* 112 12412
+ 348 14758
= 14759 1
+ 12411 14197
+ 12389 14758
= 14762 13754
= 14758 1
* 12411 112
spec 13828 112 13829
* 348 127
= 14767 12250
refl 14207
law 14769
subst 14768 69 12411 13963 14770
= 1 14767
spec 14105 112 14106
subst 14772 14207 14197 14773 14770
subst 14764 14207 14765 14771 14774
subst 14764 14765 14062 14766 14775
refl 14761
law 14777
subst 14763 14197 14062 14776 14778
+ 1 14758
= 14759 14780
refl 14757
law 14782
subst 14781 69 12411 13963 14783
subst 14760 14761 14707 14779 14784
* 112 25
+ 348 238
= 14786 14787
spec 12614 5 12615
spec 14788 12387 14789
subst 14756 14757 14707 14785 14790
refl 14753
law 14792
subst 14755 14747 14707 14791 14793
+ 1 14750
= 14751 14795
= 14749 1
+ 717 13865
* 51 12412
+ 6989 14799
= 14800 1
+ 5 13865
+ 17 14799
= 14803 25
spec 56 12387 1780
refl 14802
law 14806
subst 14804 13865 12387 14805 14807
+ 1 14799
= 14800 14809
refl 14798
law 14811
subst 14810 717 5 13185 14812
subst 14801 14802 14702 14808 14813
spec 13192 12387 13198
subst 14797 14798 14702 14814 14815
refl 14748
law 14817
subst 14796 14746 14702 14816 14818
subst 14752 14753 14708 14794 14819
spec 14684 14702 14685
subst 14706 14748 14708 14820 14821
subst 14706 14708 14544 14745 14822
* 4544 1392
* 6244 14379
= 14825 13272
= 14379 1
* 6244 5
* 6183 17
= 14829 1
+ 717 148
+ 6989 146
= 14832 1
+ 5 148
+ 17 146
= 14835 25
refl 14834
law 14837
subst 14836 148 12387 13125 14838
+ 1 146
= 14832 14840
refl 14831
law 14842
subst 14841 717 5 13185 14843
subst 14833 14834 14702 14839 14844
spec 13293 5 13294
subst 14830 14831 14702 14845 14846
= 14379 13690
refl 1392
law 14849
subst 14848 283 6244 6287 14850
subst 14827 14828 14702 14847 14851
refl 14824
law 14853
subst 14826 1392 14702 14852 14854
* 1 14379
= 14531 14856
refl 14525
law 14858
subst 14857 168 4544 4569 14859
subst 14533 14824 14703 14855 14860
subst 14533 14703 14544 14823 14861
subst 14533 14544 14535 14701 14862
subst 14533 14535 8015 14541 14863
subst 14532 14525 8015 14864 14859
* 9986 1
= 14866 14405
= 1 14528
= 14528 1
* 512 283
* 14870 8015
* 519 561
* 14872 9986
* 1 9986
= 14873 14874
* 519 1
= 14876 14462
spec 66 512 1780
spec 14877 283 14878
refl 14871
law 14880
subst 14875 14870 8015 14879 14881
= 1 14873
* 14872 1
* 519 571
= 14884 14885
* 690 5
* 14887 1
* 690 59
= 14888 14889
all 14890
spec 86 512 1780
spec 14891 283 14892
spec 14886 8015 14893
subst 14883 14871 14526 14894 14881
subst 14869 14871 14346 14882 14895
refl 14526
law 14897
subst 14868 14526 14346 14896 14898
refl 14347
law 14900
subst 14867 14346 14526 14899 14901
subst 14530 8015 14525 14865 14902
* 14379 1
* 4682 14904
* 14531 14876
= 14905 14906
* 8887 59
* 690 1
* 568 14909
= 14908 14910
all 14911
* 6886 59
* 1049 70
= 14913 14914
all 14915
all 14916
spec 354 168 1780
spec 14917 512 14918
spec 14912 1392 14919
spec 14907 14388 14920
subst 14524 14527 14347 14903 14921
refl 14409
law 14923
subst 14523 14409 14347 14922 14924
refl 14403
law 14926
subst 14522 14347 14409 14925 14927
subst 14408 14411 14394 14520 14928
+ 14400 1
= 14401 14930
refl 14399
law 14932
subst 14931 14345 14348 1780 14933
subst 14402 14403 14394 14929 14934
+ 14381 1
* 9987 14936
+ 14400 14498
= 14937 14938
* 14369 8
+ 14370 14504
= 14940 14941
all 14942
spec 74 8016 1780
spec 14943 14389 14944
spec 14939 1 14945
subst 14397 14399 14394 14935 14946
mp 14395 14396 14947
intro 14948
mp 14387 14391 14949
intro 14950
mp 14378 1780 14951
intro 14952
gen 14953
mp 14351 14367 14954
intro 14955
dne 14956
mp 14344 1780 14957
intro 14958
gen 14959
mp 14265 14335 14960
intro 14961
dne 14962
mp 14262 1780 14963
intro 14964
gen 14965
mp 378 1780 14966
intro 14967
dne 14968
intro 14969
intro 14970
intro 14971
intro 14972
gen 14973
gen 14974
gen 14975
gen 14976
mp 401 14252 14977
intro 14978
* 12382 69
= 14980 1
* 112 83
* 112 69
* 127 14983
= 14984 1
* 112 12716
* 146 148
= 1 14987
spec 14603 70 14604
refl 350
law 14990
subst 14988 350 14986 14989 14991
= 14984 12258
= 14983 1
* 17 148
= 1 14995
= 14995 1
= 14995 70
refl 12716
law 14999
subst 14998 70 13690 13814 15000
subst 14997 14195 14058 14216 15001
subst 14996 12716 14058 15002 15000
* 17 64
= 14573 1
* 1 69
= 14582 59
refl 15006
law 15008
subst 15007 69 12411 13963 15009
* 13690 5
spec 13806 5 13807
* 70 5
= 14594 13690
refl 15013
law 15015
subst 15014 70 13690 13814 15016
= 1 14594
spec 13789 5 13819
subst 15018 15013 15004 15019 15016
subst 15005 15013 15011 15017 15020
subst 15005 15011 15006 15012 15021
subst 15005 15006 14058 15010 15022
= 14983 238
refl 83
law 15025
subst 15024 59 64 13782 15026
subst 14994 15004 14058 15023 15027
subst 14994 14058 12716 15003 15028
refl 14982
law 15030
subst 14993 83 12716 15029 15031
subst 14985 14986 350 14992 15032
spec 13099 59 13102
subst 14981 14982 350 15033 15034
gen 15035
gen 15036
gen 15037
gen 15038
mp 355 14979 15039
intro 15040
spec 337 1 1780
mp 229 15042 1780
* 168 1
* 17 13687
s 15045
= 15044 15046
imp 15047 89
all 15048
imp 15049 89
s 59
* 6 15051
= 15052 341
spec 15048 15051 1780
s 64
* 193 15055
* 1 1
* 1 15057
s 15058
= 15056 15059
subst 3494 5 193 1780 3523
* 6 5
s 15062
* 751 15063
= 15064 1
+ 15057 15058
+ 15057 15066
+ 15057 15067
+ 1 15068
+ 1 15069
+ 1 15070
+ 51 15071
+ 51 15072
* 193 193
* 193 15074
s 15075
* 6 6
* 6 15077
s 15078
= 1 15079
= 15079 1
+ 15072 51
+ 339 340
+ 339 15083
+ 339 15084
+ 5 15085
+ 5 15086
+ 5 15087
+ 51 15088
+ 15089 51
= 15090 1
+ 15071 51
+ 51 15092
+ 15088 51
+ 51 15094
= 15095 216
= 15094 1
+ 51 15070
+ 1 15098
spec 13228 15070 13230
+ 15070 51
+ 1 15101
+ 15087 51
+ 5 15103
= 15104 8
= 15103 1
+ 51 15069
+ 1 15107
spec 13228 15069 13230
+ 15069 51
+ 1 15110
+ 15086 51
+ 5 15112
= 15113 8
= 15112 1
+ 51 15068
+ 1 15116
spec 13228 15068 13230
+ 15068 51
+ 1 15119
+ 15085 51
+ 5 15121
= 15122 8
= 15121 1
+ 51 15067
+ 15057 15125
+ 339 216
+ 339 1
+ 51 15128
= 15127 15129
+ 13687 8
+ 13687 1
+ 5 15132
= 15131 15133
all 15134
spec 34 15057 1780
spec 15135 51 15136
spec 15130 15067 15137
+ 15067 51
+ 15057 15139
+ 15084 51
+ 339 15141
= 15142 15128
= 15141 1
+ 51 15066
+ 15057 15145
spec 15130 15066 15137
+ 15066 51
+ 15057 15148
+ 15083 51
+ 339 15150
= 15151 15128
= 15150 1
+ 51 15058
+ 15057 15154
spec 15130 15058 15137
+ 15058 51
+ 15057 15157
+ 340 51
+ 339 15159
= 15160 15128
+ 340 1
+ 1 340
= 15162 15163
spec 15 15058 1780
spec 15164 51 15165
refl 15158
law 15167
subst 15161 15157 15154 15166 15168
+ 15083 1
+ 339 15162
= 15170 15171
+ 13687 5
+ 15173 1
= 15174 15131
all 15175
spec 23 15057 1780
spec 15176 15058 15177
spec 15172 51 15178
subst 15153 15158 15155 15169 15179
subst 15153 15155 15145 15156 15180
refl 15149
law 15182
subst 15152 15148 15145 15181 15183
+ 15084 1
+ 339 15170
= 15185 15186
spec 15176 15066 15177
spec 15187 51 15188
subst 15144 15149 15146 15184 15189
subst 15144 15146 15125 15147 15190
refl 15140
law 15192
subst 15143 15139 15125 15191 15193
+ 15085 1
+ 339 15185
= 15195 15196
spec 15176 15067 15177
spec 15197 51 15198
subst 15124 15140 15126 15194 15199
subst 15124 15126 15116 15138 15200
refl 15120
law 15202
subst 15123 15119 15116 15201 15203
+ 15086 1
+ 5 15195
= 15205 15206
spec 22 15068 11711
spec 15207 51 15208
subst 15115 15120 15117 15204 15209
subst 15115 15117 15107 15118 15210
refl 15111
law 15212
subst 15114 15110 15107 15211 15213
+ 15087 1
+ 5 15205
= 15215 15216
spec 22 15069 11711
spec 15217 51 15218
subst 15106 15111 15108 15214 15219
subst 15106 15108 15098 15109 15220
refl 15102
law 15222
subst 15105 15101 15098 15221 15223
+ 15088 1
+ 5 15215
= 15225 15226
spec 22 15070 11711
spec 15227 51 15228
subst 15097 15102 15099 15224 15229
subst 15097 15099 15072 15100 15230
refl 15093
law 15232
subst 15096 15092 15072 15231 15233
+ 15089 1
+ 51 15225
= 15235 15236
spec 13737 15071 13738
spec 15237 51 15238
subst 15091 15093 15073 15234 15239
s 15072
= 1 15090
+ 15072 0
s 15243
+ 15089 0
s 15245
= 15246 193
add0 15072
law 15248
refl 15244
law 15250
subst 15247 15243 15072 15249 15251
addS 15072 0
law 15253
subst 15091 15244 15241 15252 15254
refl 15082
law 15256
subst 15242 15082 15241 15255 15257
= 15079 193
= 15078 1
+ 1 15057
+ 1 15261
+ 51 15262
* 216 15263
+ 5 339
+ 5 15265
+ 51 15266
* 11928 15267
= 15268 1
+ 1 15067
+ 15263 15270
+ 5 15084
+ 15267 15272
= 15273 1
+ 15262 15270
+ 51 15275
+ 15266 15272
+ 51 15277
= 15278 216
= 15277 1
+ 15261 15270
+ 1 15281
+ 15265 15272
+ 5 15283
= 15284 8
= 15283 1
+ 15057 15270
+ 1 15287
+ 339 15272
+ 5 15289
= 15290 8
+ 339 8
+ 5 15128
= 15292 15293
spec 15135 1 15136
spec 15294 15067 15295
refl 15288
law 15297
subst 15291 15287 15069 15296 15298
+ 15265 1
= 15300 15293
spec 22 15057 11711
spec 15301 15270 15302
subst 15286 15288 15070 15299 15303
refl 15282
law 15305
subst 15285 15281 15070 15304 15306
+ 15266 1
+ 5 15300
= 15308 15309
spec 22 15261 11711
spec 15310 15270 15311
subst 15280 15282 15071 15307 15312
refl 15276
law 15314
subst 15279 15275 15071 15313 15315
+ 15267 1
+ 51 15308
= 15317 15318
spec 13737 15262 13738
spec 15319 15270 15320
subst 15274 15276 15072 15316 15321
* 51 15263
* 1 15263
+ 15323 15324
* 51 15267
* 5 15267
+ 15326 15327
= 15328 1
+ 15263 15324
+ 15267 15327
= 15331 15317
= 15327 1
* 1 15262
+ 52 15334
* 5 15266
+ 11762 15336
= 15337 1
+ 1 15334
+ 5 15336
= 15340 8
= 15336 1
* 1 15261
+ 15057 15343
* 5 15265
+ 339 15345
= 15346 15128
* 5 8
+ 339 59
= 15348 15349
spec 73 1 11816
spec 15350 15057 15351
refl 15344
law 15353
subst 15347 15343 15066 15352 15354
spec 15350 15261 15351
subst 15342 15344 15067 15355 15356
refl 15339
law 15358
subst 15341 15334 15067 15357 15359
+ 1 15336
= 15337 15361
refl 15335
law 15363
subst 15362 52 1 11824 15364
subst 15338 15339 15270 15360 15365
spec 11831 15262 11832
subst 15333 15335 15270 15366 15367
refl 15330
law 15369
subst 15332 15324 15270 15368 15370
+ 1 15327
= 15328 15372
= 15326 1
* 51 15262
+ 13862 15375
* 51 15266
+ 13862 15377
= 15378 1
+ 51 15375
+ 51 15377
= 15381 216
= 15377 1
* 51 15261
+ 55 15384
* 51 15265
+ 717 15386
= 15387 1
+ 1 15384
+ 5 15386
= 15390 8
= 15386 1
* 51 15057
+ 55 15393
* 51 339
+ 717 15395
= 15396 1
+ 1 15393
+ 5 15395
= 15399 8
spec 56 15057 1780
refl 15398
law 15402
subst 15400 15393 15057 15401 15403
+ 1 15395
= 15396 15405
refl 15394
law 15407
subst 15406 55 1 12317 15408
subst 15397 15398 15261 15404 15409
spec 13196 1 13197
spec 13195 15057 15411
subst 15392 15394 15261 15410 15412
refl 15389
law 15414
subst 15391 15384 15261 15413 15415
+ 1 15386
= 15387 15417
refl 15385
law 15419
subst 15418 55 1 12317 15420
subst 15388 15389 15262 15416 15421
spec 13195 15261 15411
subst 15383 15385 15262 15422 15423
refl 15380
law 15425
subst 15382 15375 15262 15424 15426
+ 1 15377
= 15378 15428
refl 15376
law 15430
subst 15429 13862 51 13877 15431
subst 15379 15380 15263 15427 15432
spec 13884 15262 13885
subst 15374 15376 15263 15433 15434
refl 15325
law 15436
subst 15373 15323 15263 15435 15437
subst 15329 15330 15271 15371 15438
spec 11932 1 11933
spec 11931 15263 15440
subst 15269 15325 15271 15439 15441
subst 15269 15271 15072 15322 15442
* 216 15074
* 11928 15077
= 15445 11929
= 15077 1
* 216 216
* 11928 11928
= 15449 1
+ 216 15261
spec 13736 15261 14322
* 1 216
+ 13882 15453
* 51 11928
* 5 11928
+ 15455 15456
= 15457 1
+ 216 15453
+ 11928 15456
= 15460 13735
= 15456 1
+ 52 15057
+ 11762 339
+ 1 339
= 15464 15465
refl 15463
law 15467
subst 15466 52 1 11824 15468
spec 11831 1 11832
subst 15462 15463 15261 15469 15470
refl 15459
law 15472
subst 15461 15453 15261 15471 15473
+ 1 15456
= 15457 15475
= 15455 1
+ 13862 717
= 15478 1
+ 51 55
+ 51 717
= 15481 216
refl 15480
law 15483
subst 15482 55 1 12317 15484
+ 1 717
= 15478 15486
refl 13883
law 15488
subst 15487 13862 51 13877 15489
subst 15479 15480 216 15485 15490
spec 13884 1 13885
subst 15477 13883 216 15491 15492
refl 15454
law 15494
subst 15476 13882 216 15493 15495
subst 15458 15459 15451 15474 15496
spec 11931 216 15440
subst 15450 15454 15451 15497 15498
subst 15450 15451 15263 15452 15499
* 216 193
* 11928 6
= 15502 11929
refl 15501
law 15504
subst 15503 193 216 4955 15505
* 1 6
= 15077 15507
refl 15074
law 15509
subst 15508 193 216 4955 15510
subst 15447 15501 15448 15506 15511
subst 15447 15448 15263 15500 15512
refl 15444
law 15514
subst 15446 15074 15263 15513 15515
* 1 15077
= 15078 15517
refl 15075
law 15519
subst 15518 193 216 4955 15520
subst 15260 15444 15264 15516 15521
subst 15260 15264 15072 15443 15522
refl 15076
law 15524
subst 15259 15075 15072 15523 15525
subst 15081 15241 15082 15258 15526
subst 15081 15082 15073 15240 15527
subst 15080 15076 15073 15528 15525
+ 51 216
+ 51 15261
* 15530 15531
+ 51 11928
+ 51 15265
* 15533 15534
= 15535 1
+ 1 15270
+ 51 15537
+ 15531 15538
+ 5 15272
+ 51 15540
+ 15534 15541
= 15542 1
+ 15261 15538
+ 51 15544
+ 15265 15541
+ 51 15546
= 15547 216
= 15546 1
+ 15057 15538
+ 1 15550
+ 339 15541
+ 5 15552
= 15553 8
= 15552 1
+ 15057 15537
+ 51 15556
+ 339 15540
+ 51 15558
= 15559 216
= 15558 1
spec 15294 15270 15295
subst 15561 15288 15070 15299 15562
refl 15557
law 15564
subst 15560 15556 15070 15563 15565
spec 15130 15537 15137
subst 15555 15557 15098 15566 15567
refl 15551
law 15569
subst 15554 15550 15098 15568 15570
spec 15301 15538 15302
subst 15549 15551 15099 15571 15572
subst 15549 15099 15072 15100 15573
refl 15545
law 15575
subst 15548 15544 15072 15574 15576
+ 15534 1
+ 51 15300
= 15578 15579
spec 13737 15261 13738
spec 15580 15538 15581
subst 15543 15545 15073 15577 15582
* 51 15531
* 216 15531
+ 15584 15585
* 51 15534
* 11928 15534
+ 15587 15588
= 15589 1
+ 15531 15585
+ 15534 15588
= 15592 15578
= 15588 1
+ 1 15066
+ 15531 15595
+ 5 15083
+ 15534 15597
= 15598 1
+ 15261 15595
+ 51 15600
+ 15265 15597
+ 51 15602
= 15603 216
= 15602 1
+ 15057 15595
+ 1 15606
+ 339 15597
+ 5 15608
= 15609 8
spec 15294 15066 15295
refl 15607
law 15612
subst 15610 15606 15270 15611 15613
spec 15301 15595 15302
subst 15605 15607 15537 15614 15615
refl 15601
law 15617
subst 15604 15600 15537 15616 15618
spec 15580 15595 15581
subst 15599 15601 15538 15619 15620
* 1 15531
+ 15584 15622
* 5 15534
+ 15587 15624
= 15625 1
+ 15531 15622
+ 15534 15624
= 15628 15578
= 15624 1
+ 52 15343
+ 11762 15345
= 15632 1
+ 1 15343
+ 5 15345
= 15635 8
refl 15634
law 15637
subst 15636 15343 15066 15352 15638
+ 1 15345
= 15632 15640
refl 15631
law 15642
subst 15641 52 1 11824 15643
subst 15633 15634 15595 15639 15644
spec 11831 15261 11832
subst 15630 15631 15595 15645 15646
refl 15627
law 15648
subst 15629 15622 15595 15647 15649
+ 1 15624
= 15625 15651
= 15587 1
+ 13862 15384
+ 13862 15386
= 15655 1
+ 51 15384
+ 51 15386
= 15658 216
refl 15657
law 15660
subst 15659 15384 15261 15413 15661
= 15655 15417
refl 15654
law 15664
subst 15663 13862 51 13877 15665
subst 15656 15657 15531 15662 15666
spec 13884 15261 13885
subst 15653 15654 15531 15667 15668
refl 15623
law 15670
subst 15652 15584 15531 15669 15671
subst 15626 15627 15596 15650 15672
spec 11931 15531 15440
subst 15594 15623 15596 15673 15674
subst 15594 15596 15538 15621 15675
refl 15591
law 15677
subst 15593 15585 15538 15676 15678
+ 1 15588
= 15589 15680
refl 15586
law 15682
subst 15681 15584 15531 15669 15683
subst 15590 15591 15539 15679 15684
* 15533 1
+ 55 11929
= 15686 15687
spec 11932 216 11933
spec 15688 15531 15689
subst 15536 15586 15539 15685 15690
subst 15536 15539 15073 15583 15691
* 193 1
s 15693
* 15530 15694
* 15533 15063
= 15696 15686
= 15063 1
+ 15261 51
+ 15265 51
= 15700 1
+ 51 15057
+ 1 15702
spec 13228 15057 13230
+ 15057 51
+ 1 15705
+ 339 51
+ 5 15707
= 15708 8
= 15128 15465
spec 15 15057 1780
spec 15710 51 15711
refl 15706
law 15713
subst 15709 15705 15702 15712 15714
spec 15301 51 15302
subst 15701 15706 15703 15715 15716
subst 15701 15703 15531 15704 15717
s 15261
= 1 15700
+ 15261 0
s 15721
+ 15265 0
s 15723
= 15724 193
add0 15261
law 15726
refl 15722
law 15728
subst 15725 15721 15261 15727 15729
addS 15261 0
law 15731
subst 15701 15722 15719 15730 15732
refl 15699
law 15734
subst 15720 15699 15719 15733 15735
= 15063 193
= 15062 1
* 216 1
* 11928 5
= 15740 1
+ 55 15057
+ 717 339
= 15743 15465
refl 15742
law 15745
subst 15744 55 1 12317 15746
spec 11931 1 15440
subst 15741 15742 15261 15747 15748
= 15062 64
refl 15693
law 15751
subst 15750 193 216 4955 15752
subst 15738 15739 15261 15749 15753
refl 15694
law 15755
subst 15737 15693 15261 15754 15756
subst 15698 15719 15699 15736 15757
subst 15698 15699 15531 15718 15758
refl 15695
law 15760
subst 15697 15694 15531 15759 15761
* 1 15063
= 15064 15763
s 193
= 751 1
+ 216 51
+ 11928 51
= 15768 1
+ 51 4531
+ 51 4540
= 15771 216
refl 15770
law 15773
subst 15772 4531 216 4937 15774
spec 13736 51 14322
subst 15769 15770 15530 15775 15776
s 216
= 1 15768
+ 216 0
s 15780
+ 11928 0
s 15782
= 15783 193
add0 216
law 15785
refl 15781
law 15787
subst 15784 15780 216 15786 15788
addS 216 0
law 15790
subst 15769 15781 15778 15789 15791
refl 15767
law 15793
subst 15779 15767 15778 15792 15794
= 751 193
refl 15765
law 15797
subst 15796 193 216 4955 15798
subst 15766 15778 15767 15795 15799
subst 15766 15767 15530 15777 15800
* 15765 15694
refl 15802
law 15803
subst 15764 15765 15530 15801 15804
subst 15065 15695 15532 15762 15805
subst 15065 15532 15073 15692 15806
subst 15065 15073 15076 15529 15807
subst 15060 193 5 15061 15808
mp 15053 15054 15809
intro 15810
mp 15050 1780 15811
intro 15812
gen 15813
mp 196 15043 15814
intro 15815
dne 15816
intro 15817
gen 15818
mp 347 15041 15819
intro 15820
spec 198 1 1780
imp 229 4780
spec 189 0 1780
spec 15823 1 15824
mp 229 15825 1780
subst 1174 1 0 1780 6347
mp 4779 15826 15827
intro 15828
mp 192 15822 15829
intro 15830
gen 15831
mp 338 15821 15832
intro 15833
imp 316 89
all 15835
= 10366 17
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 616 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
* 193 5
spec 300 15847 1780
spec 15846 17 15848
imp 624 89
all 15850
imp 15851 89
spec 15850 1 1780
imp 10373 624
* 381 1
+ 15855 5
= 15856 512
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 7718 15861
imp 15862 89
imp 15863 7726
all 15864
= 309 519
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 307 15870
imp 15871 89
= 519 318
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 307 15877
imp 15878 89
imp 15872 15879
all 15880
all 15881
spec 329 112 1780
spec 15882 17 15883
spec 15865 5 15884
spec 15854 1 15885
mp 316 15886 1780
mp 325 15853 15887
intro 15888
mp 15852 1780 15889
intro 15890
gen 15891
mp 15836 15849 15892
intro 15893
dne 15894
gen 15895
gen 15896
gen 15897
mp 336 15834 15898
intro 15899
mp 315 1780 10512
intro 15901
dne 15902
mp 307 1780 15903
mp 313 1780 1780
intro 15905
intro 15906
mp 315 1780 15907
intro 15908
dne 15909
spec 464 1 1780
= 364 1
= 1 10525
subst 15913 309 127 1780 10536
subst 15912 309 318 10537 15914
mp 319 15911 15915
intro 15916
mp 466 1780 15917
intro 15918
gen 15919
mp 312 15910 15920
intro 15921
dne 15922
mp 322 15904 15923
intro 15924
intro 15925
gen 15926
gen 15927
gen 15928
gen 15929
mp 330 15900 15930
intro 15931
= 289 168
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 287 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 299 15942
all 15943
= 7 168
imp 15945 89
all 15946
imp 15947 89
+ 15044 5
= 15949 0
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
imp 15948 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
ind 299
+ 58 0
= 15961 0
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 220 15966
imp 15967 89
spec 15957 0 1780
mp 220 1780 14267
* 193 0
+ 15971 0
= 15972 0
spec 15963 0 1780
* 6 0
+ 15975 0
= 15976 1
mul0 193
law 15978
add0 15971
law 15980
subst 15977 15971 0 15979 15981
mp 15973 15974 15982
intro 15983
mp 15965 15970 15984
intro 15985
mp 15968 15969 15986
intro 15987
mp 15959 15960 15988
+ 571 5
= 15990 283
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
imp 2879 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
mp 293 1780 1780
intro 16001
intro 16002
mp 295 1780 16003
intro 16004
dne 16005
+ 10573 5
= 16007 561
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 3092 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
= 6 283
imp 16018 89
= 7940 561
imp 16020 89
all 16021
imp 16022 89
+ 571 168
= 16024 283
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
imp 16023 16029
imp 16030 89
spec 16015 6 1780
imp 4575 89
= 936 5
imp 16034 89
all 16035
imp 16036 89
imp 16033 16037
imp 2943 16038
spec 210 6 1780
spec 16039 283 16040
mp 9746 16041 1780
mp 16019 16042 1780
mp 16023 1780 16043
+ 288 6
= 16045 168
spec 16026 1 1780
+ 568 168
= 16048 1
s 289
s 10558
= 16051 193
refl 16050
law 16053
subst 16052 289 17 1780 16054
addS 288 5
law 16056
subst 16049 16050 168 16055 16057
mp 16046 16047 16058
intro 16059
mp 16028 16044 16060
intro 16061
mp 16031 16032 16062
intro 16063
mp 16017 1780 16064
intro 16065
+ 571 0
= 16067 283
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 11288 16072
imp 16073 89
spec 16015 0 1780
spec 220 112 1780
mp 11288 1780 16076
* 283 193
+ 16078 0
= 16079 168
spec 16069 193 1780
+ 10992 0
= 16082 1
+ 288 283
= 10837 1
+ 64 1
+ 64 168
= 16086 16087
= 1 561
subst 6325 6 283 1780 6797
refl 283
law 16091
subst 16089 283 6 16090 16092
+ 58 6
refl 16094
law 16095
subst 16088 6 283 16093 16096
subst 16085 16045 168 16058 16097
mulS 283 1
law 16099
add0 16078
law 16101
subst 16083 16078 16084 16100 16102
subst 16083 16084 168 16098 16103
mp 16080 16081 16104
intro 16105
mp 16071 16077 16106
intro 16107
mp 16074 16075 16108
intro 16109
mp 16017 1780 16110
intro 16111
mp 16019 16066 16112
intro 16113
dne 16114
mp 16017 1780 16115
intro 16116
gen 16117
mp 292 16006 16118
intro 16119
dne 16120
intro 16121
mp 295 1780 10727
intro 16123
dne 16124
mp 287 16122 16125
mp 16000 1780 16126
intro 16127
gen 16128
mp 298 1780 16129
intro 16130
dne 16131
intro 16132
gen 16133
mp 15944 15989 16134
gen 16135
mp 301 15932 16136
intro 16137
imp 2178 268
imp 229 16139
all 16140
imp 16141 272
imp 16142 89
imp 16143 89
imp 229 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 280 16149
all 16150
imp 2055 268
imp 229 16152
all 16153
imp 16154 200
imp 16155 89
imp 16156 89
imp 229 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
ind 280
= 59 168
imp 16164 89
all 16165
imp 16166 89
imp 2055 16167
imp 229 16168
all 16169
imp 102 89
imp 16170 16171
imp 16172 89
imp 16173 89
imp 220 16174
imp 16175 89
spec 16160 193 1780
= 216 0
imp 16178 89
all 16179
imp 16180 89
spec 181 0 1780
imp 108 229
imp 225 16183
all 16184
spec 125 51 1780
spec 16185 1 16186
spec 16184 0 16187
mp 229 16188 1780
mp 2055 16189 1780
mp 16181 16182 16190
intro 16191
dne 16192
intro 16193
intro 16194
gen 16195
mp 16170 1780 16196
mp 102 16197 2199
intro 16198
mp 16173 15970 16199
intro 16200
mp 16176 16177 16201
intro 16202
mp 16162 16163 16203
= 8 561
imp 16205 89
all 16206
imp 16207 89
imp 16208 268
imp 229 16209
all 16210
imp 635 89
imp 16211 16212
imp 16213 89
imp 16214 89
imp 229 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
* 5 168
= 216 16221
imp 16222 89
all 16223
imp 16224 89
* 17 283
= 59 16226
imp 16227 89
all 16228
imp 16229 89
imp 2178 16230
imp 229 16231
all 16232
= 113 16221
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 16233 16238
imp 16239 89
imp 16240 89
imp 16225 16241
imp 16242 89
spec 16218 15507 1780
= 216 168
imp 16245 89
all 16246
imp 16247 89
spec 236 1 1780
spec 235 6 16249
mp 229 16250 1780
spec 220 5 1780
mp 16248 16251 16252
mp 16225 1780 16253
imp 6325 89
= 70 112
imp 16256 89
all 16257
imp 16258 89
= 70 148
imp 16260 89
all 16261
imp 16262 89
imp 16259 16263
spec 249 1 1780
spec 248 5 16265
spec 16264 168 16266
imp 363 416
imp 229 16268
spec 16269 1 1780
mp 229 16270 1780
spec 251 17 13569
spec 209 168 11085
mp 2178 16273 1780
mp 16255 16274 1780
mp 287 16272 16275
mp 264 16271 16276
mp 268 16267 16277
mp 16230 1780 16278
intro 16279
= 64 16221
spec 16228 5 1780
= 13690 16226
subst 1174 1 168 1780 6347
* 1 283
= 288 16285
spec 66 168 1780
spec 16286 5 16287
subst 16283 168 1 16284 16288
mp 16281 16282 16289
intro 16290
mp 16230 1780 16291
intro 16292
mp 16255 16280 16293
intro 16294
dne 16295
intro 16296
intro 16297
gen 16298
mp 16233 1780 16299
= 8 16221
imp 16301 89
all 16302
imp 16303 89
spec 5829 15507 5842
mp 121 16305 1780
spec 259 1 1780
spec 258 6 16307
mp 16248 16308 16252
mp 16304 16306 16309
mp 16237 16300 16310
intro 16311
mp 16240 16254 16312
intro 16313
mp 16243 16244 16314
intro 16315
intro 16316
mp 121 1780 1780
intro 16318
intro 16319
mp 273 1780 16320
intro 16321
dne 16322
mp 121 16317 16323
intro 16324
mp 271 1780 1780
intro 16326
intro 16327
mp 273 1780 16328
intro 16329
dne 16330
mp 271 16325 16331
intro 16332
mp 274 1780 1780
intro 16334
intro 16335
mp 276 1780 16336
intro 16337
dne 16338
mp 274 16333 16339
intro 16340
mp 276 1780 9703
intro 16342
dne 16343
mp 229 16341 16344
intro 16345
mp 277 16346 1780
mp 16220 1780 16347
intro 16348
gen 16349
mp 279 1780 16350
intro 16351
dne 16352
intro 16353
gen 16354
mp 16151 16204 16355
gen 16356
mp 282 16138 16357
intro 16358
+ 11765 1
= 16360 69
imp 16361 89
all 16362
imp 16363 89
= 25 11765
imp 16365 89
all 16366
imp 16367 89
= 113 12600
imp 16369 89
all 16370
imp 16371 89
+ 12600 1
= 16373 5
imp 16374 89
all 16375
imp 16376 89
imp 16377 121
imp 16372 16378
spec 6358 11762 6359
spec 16379 59 16380
= 5 11762
spec 5680 11762 5681
= 1 11765
refl 11762
law 16385
subst 16384 11762 5 11788 16386
mp 16382 16383 16387
mp 16368 16381 16388
= 16373 148
imp 16390 89
all 16391
imp 16392 89
imp 229 16393
imp 3868 16394
= 147 12611
imp 16396 89
all 16397
imp 16398 89
imp 108 16399
imp 11280 16400
all 16401
= 3584 112
imp 16403 89
all 16404
imp 16405 89
* 364 17
+ 16407 1
= 16408 148
imp 16409 89
all 16410
imp 16411 89
imp 108 16412
imp 16406 16413
all 16414
all 16415
spec 157 5 1780
spec 16416 5 16417
spec 16402 51 16418
spec 16395 1 16419
mp 9738 16420 9740
mp 229 16421 1780
mp 16364 16389 16422
intro 16423
gen 16424
gen 16425
mp 260 16359 16426
intro 16427
+ 4532 1
= 16429 4540
imp 16430 89
all 16431
imp 16432 89
= 12479 18
imp 16434 89
all 16435
imp 16436 89
imp 16437 5827
all 16438
spec 166 5 1780
spec 16439 1 16440
spec 164 51 16441
= 169 4540
imp 16443 89
all 16444
imp 16445 89
= 16429 168
imp 16447 89
all 16448
imp 16449 89
+ 4545 1
= 16451 283
imp 16452 89
all 16453
imp 16454 89
= 16451 5
imp 16456 89
all 16457
imp 16458 89
imp 2943 16459
imp 16455 16460
+ 6195 1
= 16462 17
imp 16463 89
all 16464
imp 16465 89
= 16462 5
imp 16467 89
all 16468
imp 16469 89
imp 108 16470
imp 16466 16471
all 16472
spec 125 4540 1780
spec 16473 6 16474
spec 16461 4531 16475
= 4540 6
imp 14302 16459
spec 110 4540 1780
spec 16478 6 16479
subst 6325 6 11928 14315 6797
subst 14302 11928 6 16481 14300
mp 16477 16480 16482
mp 16450 16476 16483
= 7 4540
imp 16485 89
all 16486
imp 16487 89
= 665 168
imp 16489 89
all 16490
imp 16491 89
imp 186 2943
imp 16492 16493
spec 7172 193 7173
spec 16494 4531 16495
mp 173 16496 1780
= 193 4531
imp 4542 186
spec 110 193 1780
spec 16499 4531 16500
subst 4938 4531 216 4937 4953
subst 4542 216 4531 16502 4955
mp 16498 16501 16503
mp 16488 16497 16504
mp 16446 16484 16505
mp 16433 16442 16506
intro 16507
gen 16508
gen 16509
mp 253 16428 16510
intro 16511
= 12258 348
imp 16513 89
all 16514
imp 16515 89
* 112 64
= 16517 69
spec 16514 64 1780
* 127 12411
= 16520 1
* 238 5
* 12611 17
= 16523 13690
refl 16522
law 16525
subst 16524 238 17 1780 16526
= 1 16523
spec 13100 1 13101
spec 12646 5 16529
subst 16528 16522 16517 16530 16526
subst 16521 16522 69 16527 16531
mp 16518 16519 16532
intro 16533
mp 16516 1780 16534
intro 16535
gen 16536
mp 241 1780 16537
intro 16538
dne 16539
intro 16540
gen 16541
gen 16542
gen 16543
mp 250 16512 16544
intro 16545
+ 13862 1
= 16547 69
imp 16548 89
all 16549
imp 16550 89
= 216 13862
imp 16552 89
all 16553
imp 16554 89
= 16547 5
imp 16556 89
all 16557
imp 16558 89
imp 16559 229
imp 16555 16560
spec 16185 13862 16186
spec 16561 59 16562
= 51 13862
= 51 1
imp 16565 229
spec 110 51 1780
spec 16566 13862 16567
= 1 13862
refl 13862
law 16570
subst 16569 13862 51 13877 16571
mp 16564 16568 16572
mp 16555 16563 16573
= 16547 148
imp 16575 89
all 16576
imp 16577 89
imp 229 16578
imp 493 16579
= 11299 12611
imp 16581 89
all 16582
imp 16583 89
imp 108 16584
imp 359 16585
all 16586
spec 11314 5 11315
spec 16587 51 16588
spec 16580 1 16589
mp 225 16590 1780
mp 229 16591 1780
mp 16551 16574 16592
intro 16593
intro 16594
gen 16595
gen 16596
mp 237 16546 16597
intro 16598
imp 97 220
spec 175 0 1780
spec 16600 1 16601
mp 97 16602 3001
gen 16603
mp 221 16599 16604
intro 16605
spec 7172 1 7173
spec 2945 5 16607
spec 8291 1 8292
mp 108 16609 1780
mp 187 16610 1780
mp 186 16608 16611
mp 204 16612 1780
mp 9216 9217 16613
intro 16614
dne 16615
intro 16616
intro 16617
gen 16618
gen 16619
mp 215 16606 16620
intro 16621
mp 192 15822 1780
= 562 112
imp 16624 89
all 16625
imp 16626 89
spec 16625 1 1780
+ 561 5
= 16629 1
= 1 133
refl 135
law 16632
subst 16631 135 17 1780 16633
subst 4833 17 135 16634 4835
= 16629 128
+ 51 4547
+ 112 193
+ 127 6
= 1 16639
= 16639 1
+ 112 216
+ 127 11928
= 16643 1
+ 51 113
+ 51 9371
= 16646 216
spec 6268 1 6269
refl 16645
law 16649
subst 16647 113 4547 16648 16650
spec 6187 1 6193
subst 16644 16645 16637 16651 16652
= 16639 128
refl 16638
law 16655
subst 16654 193 216 4955 16656
subst 16641 16642 16637 16653 16657
subst 16640 16638 16637 16658 16656
+ 6244 1
+ 6183 5
= 16661 1
+ 6183 1
= 16663 6186
spec 13737 112 13738
spec 16664 1 16665
subst 16662 16645 16637 16651 16666
= 16629 13
refl 665
law 16669
subst 16668 283 6244 6287 16670
subst 16630 16660 16637 16667 16671
subst 16630 16637 16638 16659 16672
subst 16636 193 5 15061 16673
subst 16630 135 17 16635 16674
mp 2936 16628 16675
intro 16676
mp 16627 1780 16677
intro 16678
gen 16679
mp 196 16623 16680
intro 16681
dne 16682
mp 2939 1780 16683
intro 16684
= 112 113
= 1 4557
refl 4555
law 16688
subst 16687 4555 17 4561 16689
subst 16686 0 1 15827 16690
subst 6875 25 5 1780 16691
mp 37 1780 16692
intro 16693
dne 16694
mp 2939 1780 16695
intro 16696
mp 192 16685 16697
intro 16698
dne 16699
mp 2939 1780 16700
intro 16701
gen 16702
mp 107 1780 16703
intro 16704
dne 16705
intro 16706
intro 16707
gen 16708
gen 16709
mp 211 16622 16710
intro 16711
imp 1431 2046
all 16713
imp 206 16714
all 16715
imp 97 89
imp 16717 2055
all 16718
ind 206
mp 97 1780 3001
intro 16721
dne 16722
intro 16723
gen 16724
mp 16719 16720 16725
= 25 283
imp 16727 89
all 16728
imp 16729 89
spec 175 1 1780
spec 174 17 16731
imp 16212 363
spec 16733 1 1780
= 562 6
imp 16735 89
all 16736
imp 16737 89
imp 635 16738
spec 175 17 1780
spec 16739 1 16740
mp 121 16741 1780
subst 3876 193 5 15061 16742
mp 2939 1780 16743
intro 16744
mp 272 16734 16745
mp 264 16732 16746
subst 16208 193 5 15061 16747
mp 16730 1780 16748
intro 16749
gen 16750
mp 196 16623 16751
intro 16752
dne 16753
mp 2046 1780 16754
intro 16755
spec 97 6 1780
subst 2178 0 1 15827 16757
mp 2046 1780 16758
intro 16759
mp 192 16756 16760
intro 16761
dne 16762
intro 16763
gen 16764
intro 16765
gen 16766
mp 16716 16726 16767
mp 207 16712 16768
intro 16769
= 193 0
imp 16771 89
= 6 193
imp 16773 89
all 16774
imp 16775 89
imp 16772 16776
imp 198 16777
all 16778
= 0 0
imp 16780 89
= 0 193
imp 16782 89
all 16783
imp 16784 89
imp 16781 16785
ind 198
mp 16780 1780 4788
intro 16788
dne 16789
intro 16790
mp 16786 16787 16791
= 193 193
spec 16774 1 1780
mp 16793 16794 4957
intro 16795
intro 16796
intro 16797
gen 16798
mp 16779 16792 16799
mp 199 16770 16800
intro 16801
mp 186 16608 1780
spec 109 5 4863
subst 3494 5 1 1780 3523
mp 1174 16804 16805
mp 204 16803 16806
mp 9216 9217 16807
intro 16808
intro 16809
gen 16810
gen 16811
mp 190 16802 16812
intro 16813
nz 1
law 16815
+ 5 193
= 16817 4941
+ 1 6
= 16819 4939
= 6 0
imp 16820 16821
+ 1 168
= 16823 13
= 168 5
imp 16824 16825
all 16826
spec 46 193 1780
spec 16827 0 16828
spec 16822 5 16829
+ 17 6
= 16831 1
= 1 4555
refl 4941
law 16834
subst 16833 4941 5 14305 16835
subst 14285 5 4941 16836 1780
+ 17 11928
= 16838 1
+ 17 216
= 16840 14294
spec 12011 51 12012
spec 16841 1 16842
subst 16839 13227 14282 14292 16843
= 16831 25
refl 16817
law 16846
subst 16845 193 216 4955 16847
subst 16832 13226 14282 16844 16848
subst 16832 14282 7 14320 16849
subst 16832 7 4941 16837 16850
mp 16818 16830 16851
mp 16771 16816 16852
mp 89 1780 16853
intro 16854
gen 16855
mp 179 1780 16856
intro 16857
dne 16858
intro 16859
gen 16860
mp 182 16814 16861
intro 16862
spec 16490 1 1780
+ 283 5
= 16865 193
= 1 135
refl 25
law 16868
subst 16867 25 5 1780 16869
subst 3494 5 25 16870 3523
= 16865 1
+ 51 42
s 25
s 135
= 1 16875
= 16875 1
+ 42 51
+ 5 112
+ 16879 51
= 16880 1
+ 1 4544
spec 13228 17 13230
+ 1 4532
+ 5 4545
= 16885 8
refl 16884
law 16887
subst 16886 4532 4544 4550 16888
+ 16879 1
= 16890 12009
spec 22 17 11711
spec 16891 51 16892
subst 16881 16884 16882 16889 16893
subst 16881 16882 16873 16883 16894
s 42
= 1 16880
+ 42 0
s 16898
+ 16879 0
s 16900
= 16901 193
add0 42
law 16903
refl 16899
law 16905
subst 16902 16898 42 16904 16906
addS 42 0
law 16908
subst 16881 16899 16896 16907 16909
refl 16878
law 16911
subst 16897 16878 16896 16910 16912
= 16875 193
spec 4548 1 4549
refl 16874
law 16916
subst 16914 25 42 16915 16917
subst 16877 16896 16878 16913 16918
subst 16877 16878 16873 16895 16919
subst 16876 16874 16873 16920 16917
+ 6244 5
= 16922 1
+ 51 135
= 16924 216
refl 14294
law 16926
subst 16925 25 42 16915 16927
= 16660 16645
spec 13737 17 13738
spec 16929 1 16930
subst 16923 14294 16873 16928 16931
= 16865 13
refl 169
law 16934
subst 16933 168 4544 4569 16935
subst 16872 14293 16873 16932 16936
subst 16872 16873 16874 16921 16937
subst 16866 25 5 16871 16938
mp 170 16864 16939
intro 16940
mp 16492 1780 16941
intro 16942
gen 16943
mp 107 1780 16944
intro 16945
dne 16946
intro 16947
gen 16948
gen 16949
mp 176 16863 16950
intro 16951
spec 130 1 1780
+ 113 5
= 16954 18
= 12479 113
= 9371 112
imp 16956 16957
= 9252 8
= 9251 5
imp 16959 16960
all 16961
spec 40 113 1780
spec 16962 17 16963
spec 16958 5 16964
+ 9371 17
= 16966 1
+ 1 16879
+ 133 5
= 1 16969
= 16969 1
+ 17 127
+ 16972 5
= 16973 1
+ 5 4547
spec 32 112 12027
+ 17 9371
= 16977 25
refl 12009
law 16979
subst 16978 113 4547 16648 16980
+ 16972 1
+ 17 128
= 16982 16983
spec 11668 112 11669
spec 16984 1 16985
subst 16974 12009 16975 16981 16986
subst 16974 16975 16968 16976 16987
= 16969 13
spec 6268 5 6269
refl 159
law 16991
subst 16989 135 16879 16990 16992
subst 16971 16890 16968 16988 16993
subst 16970 159 16968 16994 16992
+ 4547 5
+ 5 127
+ 16997 17
= 16998 1
+ 1 135
+ 5 133
= 17001 8
refl 17000
law 17003
subst 17002 135 16879 16990 17004
+ 16997 1
= 17006 12172
spec 22 112 11711
spec 17007 5 17008
subst 16999 17000 16968 17005 17009
= 16966 42
refl 16954
law 17012
subst 17011 113 4547 16648 17013
subst 16967 16996 16968 17010 17014
subst 16967 16968 159 16995 17015
subst 16967 159 18 1780 17016
mp 16955 16965 17017
mp 114 16953 17018
intro 17019
mp 132 1780 17020
intro 17021
gen 17022
mp 162 1780 17023
intro 17024
dne 17025
intro 17026
gen 17027
gen 17028
gen 17029
mp 167 16952 17030
intro 17031
* 364 112
+ 17033 1
= 17034 146
imp 17035 89
all 17036
imp 17037 89
* 512 127
+ 17039 1
= 17040 17033
imp 17041 89
all 17042
imp 17043 89
+ 12387 12258
+ 17033 17045
= 17046 146
spec 17042 17045 1780
+ 12412 64
+ 17039 17049
= 17050 12884
= 1 11552
refl 475
law 17053
subst 17052 475 127 1780 17054
subst 10527 127 475 17055 10529
* 11552 5
+ 12412 17057
+ 17039 17058
* 11552 1
= 17059 17060
= 1 9371
refl 113
law 17063
subst 17062 113 17 1780 17064
subst 4833 17 113 17065 4835
= 17059 1
+ 12387 12527
+ 11592 17068
+ 64 17069
* 475 113
* 11552 9371
= 1 17072
= 17072 1
+ 5 364
* 17075 4547
+ 17 512
* 17077 16997
= 17078 1
+ 64 12387
+ 11592 12527
+ 17080 17081
+ 12411 12412
* 127 512
+ 11611 17084
+ 17083 17085
= 17086 1
+ 12387 17081
+ 64 17088
+ 12412 17085
+ 12411 17090
= 17091 12430
+ 12412 11638
+ 11611 13722
= 17093 17094
spec 14732 11592 14733
spec 17095 12527 17096
refl 17089
law 17098
subst 17092 17088 17069 17097 17099
+ 17083 1
+ 12411 13722
= 17101 17102
spec 12547 12387 12548
spec 17103 17081 17104
subst 17087 17089 17070 17100 17105
* 5 4547
* 364 4547
+ 17107 17108
* 17 16997
* 512 16997
+ 17110 17111
= 17112 1
+ 17080 17108
+ 17083 17111
= 17115 17101
= 17111 1
+ 11925 17033
+ 12231 17039
= 17119 1
+ 11592 17033
+ 11611 17039
= 17122 11638
spec 12238 112 12239
refl 17121
law 17125
subst 17123 17033 12527 17124 17126
+ 1 17039
= 17119 17128
refl 17118
law 17130
subst 17129 11925 11592 12240 17131
subst 17120 17121 17081 17127 17132
* 512 8
+ 12231 12237
= 17134 17135
* 519 8
* 519 5
+ 17138 14876
= 17137 17139
all 17140
spec 74 364 1780
spec 17141 1 17142
spec 17136 112 17143
subst 17117 17118 17081 17133 17144
refl 17114
law 17146
subst 17116 17108 17081 17145 17147
+ 1 17111
= 17112 17149
= 17110 1
+ 59 12387
+ 69 12412
= 17153 14569
refl 17152
law 17155
subst 17154 59 64 13782 17156
spec 11779 1 11780
spec 72 112 17158
subst 17151 17152 17080 17157 17159
refl 17109
law 17161
subst 17150 17107 17080 17160 17162
subst 17113 17114 17082 17148 17163
* 17077 1
+ 70 12237
= 17165 17166
* 135 1
+ 238 59
= 17168 17169
all 17170
spec 80 5 1780
spec 17171 364 17172
spec 17167 4547 17173
subst 17079 17109 17082 17164 17174
subst 17079 17082 17070 17106 17175
* 17075 113
* 17077 9371
= 17178 17165
refl 17177
law 17180
subst 17179 113 4547 16648 17181
* 1 9371
= 17072 17183
spec 11872 5 11873
refl 17071
law 17186
subst 17184 475 17075 17185 17187
subst 17074 17177 17076 17182 17188
subst 17074 17076 17070 17176 17189
subst 17073 17071 17070 17190 17187
+ 11592 12387
+ 64 17192
+ 12527 17193
+ 11611 12412
+ 12411 17195
+ 17084 17196
= 17197 1
+ 12527 17192
+ 64 17199
+ 17084 17195
+ 12411 17201
= 17202 12430
= 17201 1
+ 12527 12387
+ 11592 17205
+ 17084 12412
+ 11611 17207
= 17208 11638
+ 17084 1
+ 1 17084
= 17210 17211
spec 15 12527 1780
spec 17212 12387 17213
refl 17206
law 17215
subst 17209 17205 17068 17214 17216
+ 17084 11638
+ 11611 17210
= 17218 17219
* 364 519
+ 17221 8
+ 17221 1
+ 5 17223
= 17222 17224
all 17225
spec 34 12527 1780
spec 17226 11592 17227
spec 17220 12387 17228
subst 17204 17206 17069 17217 17229
refl 17200
law 17231
subst 17203 17199 17069 17230 17232
+ 17084 12430
+ 12411 17210
= 17234 17235
spec 17226 64 17227
spec 17236 17192 17237
subst 17198 17200 17070 17233 17238
* 475 1
+ 12387 17240
+ 12527 17241
+ 17084 17058
= 17243 17210
= 17058 1
+ 64 11592
+ 12387 17246
+ 12411 11611
+ 12412 17248
= 17249 1
+ 12387 11592
+ 64 17251
+ 12412 11611
+ 12411 17253
= 17254 12430
spec 14570 11592 14571
refl 17252
law 17257
subst 17255 17251 17192 17256 17258
+ 12412 12430
= 17260 17102
spec 14732 64 14733
spec 17261 11592 17262
subst 17250 17252 17193 17259 17263
= 17058 13722
= 17057 1
* 17075 1
* 17077 5
= 17268 1
+ 59 11925
+ 69 12231
= 17271 1
+ 64 11925
+ 12411 12231
= 17274 12430
refl 17273
law 17276
subst 17275 11925 11592 12240 17277
= 17271 12244
refl 17270
law 17280
subst 17279 59 64 13782 17281
subst 17272 17273 17246 17278 17282
spec 17167 1 17173
subst 17269 17270 17246 17283 17284
= 17057 64
refl 17240
law 17287
subst 17286 475 17075 17185 17288
subst 17266 17267 17246 17285 17289
refl 17241
law 17291
subst 17265 17240 17246 17290 17292
subst 17245 17247 17193 17264 17293
refl 17242
law 17295
subst 17244 17241 17193 17294 17296
+ 1 17058
= 17059 17298
+ 17033 17241
refl 17300
law 17301
subst 17299 17033 12527 17124 17302
subst 17067 17242 17194 17297 17303
subst 17067 17194 17070 17239 17304
subst 17067 17070 17071 17191 17305
subst 17061 113 17 17066 17306
subst 17051 475 127 17056 17307
mp 17047 17048 17308
intro 17309
mp 17044 1780 17310
intro 17311
gen 17312
mp 116 1780 17313
intro 17314
dne 17315
mp 17038 1780 17316
intro 17317
gen 17318
mp 131 1780 17319
intro 17320
dne 17321
intro 17322
intro 17323
gen 17324
gen 17325
gen 17326
gen 17327
mp 158 17032 17328
intro 17329
+ 364 112
+ 17331 1
= 17332 133
imp 17333 89
all 17334
imp 17335 89
+ 512 127
+ 17337 1
= 17338 17331
imp 17339 89
all 17340
imp 17341 89
+ 17331 8
= 17343 133
spec 17340 8 1780
+ 17337 18
= 17346 4547
+ 11552 1
= 17346 17348
= 17346 1
+ 112 364
+ 5 17351
+ 1 17352
+ 475 113
+ 11552 9371
= 1 17355
= 17355 1
+ 17075 4547
+ 17077 16997
= 17359 1
+ 1 17351
+ 5 17361
spec 32 17351 12027
+ 364 4547
+ 5 17364
+ 512 16997
+ 17 17366
= 17367 25
= 17366 1
+ 1 17331
+ 5 17337
= 17371 8
spec 11872 112 11873
refl 17370
law 17374
subst 17372 17331 17351 17373 17375
+ 519 8
+ 5 7150
= 17377 17378
all 17379
spec 34 364 1780
spec 17380 1 17381
spec 6259 112 17382
subst 17369 17370 17361 17376 17383
refl 17365
law 17385
subst 17368 17364 17361 17384 17386
+ 17077 1
+ 17 3589
= 17388 17389
spec 11668 364 11669
spec 17390 4547 17391
subst 17360 17365 17362 17387 17392
subst 17360 17362 17353 17363 17393
+ 17075 113
+ 17077 9371
= 17396 17388
refl 17395
law 17398
subst 17397 113 4547 16648 17399
+ 1 9371
= 17355 17401
refl 17354
law 17403
subst 17402 475 17075 17185 17404
subst 17357 17395 17358 17400 17405
subst 17357 17358 17353 17394 17406
subst 17356 17354 17353 17407 17404
+ 17351 13
+ 127 512
+ 17410 11720
= 17411 1
+ 1 17075
+ 112 17413
+ 5 17077
+ 127 17415
= 17416 1
+ 112 17075
+ 1 17418
+ 127 17077
+ 5 17420
= 17421 8
+ 127 25
= 17423 16983
spec 6191 5 6192
spec 17424 364 17425
refl 17419
law 17427
subst 17422 17418 17352 17426 17428
spec 12173 17075 12174
subst 17417 17419 17353 17429 17430
+ 364 13
+ 112 17432
+ 512 11720
+ 127 17434
= 17435 128
= 17434 1
+ 1 475
+ 5 11552
= 17439 8
refl 17438
law 17441
subst 17440 475 17075 17185 17442
spec 6259 5 17382
subst 17437 17438 17413 17443 17444
refl 17433
law 17446
subst 17436 17432 17413 17445 17447
+ 17410 1
+ 127 3589
= 17449 17450
spec 6212 364 6213
spec 17451 13 17452
subst 17412 17433 17414 17448 17453
subst 17412 17414 17353 17431 17454
+ 17351 8
+ 17410 18
= 17457 17449
refl 17456
law 17459
subst 17458 8 13 11969 17460
+ 1 18
= 17346 17462
refl 17343
law 17464
subst 17463 17331 17351 17373 17465
subst 17350 17456 17409 17461 17466
subst 17350 17409 17353 17455 17467
subst 17350 17353 17354 17408 17468
subst 17349 113 17 17066 17469
subst 17347 475 127 17056 17470
mp 17344 17345 17471
intro 17472
mp 17342 1780 17473
intro 17474
gen 17475
mp 116 1780 17476
intro 17477
dne 17478
mp 17336 1780 17479
intro 17480
gen 17481
mp 131 1780 17482
intro 17483
dne 17484
intro 17485
intro 17486
gen 17487
gen 17488
gen 17489
gen 17490
mp 145 17330 17491
intro 17492
= 12171 17
spec 16404 8 1780
+ 364 18
= 17496 1
= 17496 13
= 1 9251
subst 17499 9371 112 1780 9378
refl 112
law 17501
subst 13528 112 9371 17500 17502
+ 1 16997
+ 9251 5
= 1 17505
= 17505 1
+ 9542 5
= 17508 1
+ 5 6267
spec 32 127 12027
+ 17 475
= 17512 25
spec 6201 1 6202
refl 12172
law 17515
subst 17513 128 6267 17514 17516
+ 9542 1
+ 17 3584
= 17518 17519
spec 11668 127 11669
spec 17520 1 17521
subst 17509 12172 17510 17517 17522
subst 17509 17510 17504 17511 17523
= 17505 13
spec 6201 5 6202
refl 12479
law 17527
subst 17525 9371 16997 17526 17528
subst 17507 17006 17504 17524 17529
subst 17506 12479 17504 17530 17528
+ 127 13
+ 364 11720
= 17533 1
+ 5 9251
= 17535 8
refl 17401
law 17537
subst 17536 9371 16997 17526 17538
spec 6260 1 6261
spec 6190 5 17540
subst 17534 17401 17504 17539 17541
= 17496 3584
refl 12171
law 17544
subst 17543 8 13 11969 17545
subst 17497 17532 17504 17542 17546
subst 17497 17504 12479 17531 17547
subst 17498 9371 112 17503 17548
subst 17497 113 17 17066 17549
mp 17494 17495 17550
intro 17551
mp 16406 1780 17552
intro 17553
gen 17554
mp 116 1780 17555
intro 17556
dne 17557
mp 5827 1780 17558
intro 17559
gen 17560
mp 116 1780 17561
intro 17562
dne 17563
intro 17564
intro 17565
gen 17566
gen 17567
gen 17568
mp 126 17493 17569
intro 17570
= 4941 1
spec 106 0 1780
= 4555 1
subst 17574 5 1 1780 14305
mp 17572 17573 17575
intro 17576
intro 17577
gen 17578
gen 17579
mp 111 17571 17580
intro 17581
= 4531 193
spec 100 51 1780
mp 17583 17584 4959
intro 17585
gen 17586
mp 103 17582 17587
intro 17588
spec 95 1 1780
spec 3 1 1780
mp 3 17590 17591
intro 17592
gen 17593
mp 98 17589 17594
intro 17595
= 4939 1
spec 90 0 1780
mp 17597 17598 4945
intro 17599
gen 17600
mp 93 17596 17601
intro 17602
* 69 193
* 5 193
* 17 17605
= 17604 17606
imp 84 17607
all 17608
* 59 0
* 1 0
* 5 17611
= 17610 17612
ind 84
* 69 0
= 17615 1
* 5 0
* 17 0
= 17618 70
= 1 17617
mul0 1
law 17621
refl 17611
law 17623
subst 17620 17611 0 17622 17624
refl 17617
law 17626
subst 17619 0 17611 17625 17627
= 1 17618
mul0 5
law 17630
subst 17629 17617 0 17631 17627
subst 4779 17617 17612 17628 17632
mul0 59
law 17634
subst 17616 0 17612 17633 17635
mp 17613 17614 17636
* 348 6
= 17638 1
+ 82 69
* 348 5
+ 17641 348
= 17642 1
+ 83 69
+ 14983 348
= 17645 1
+ 59 5
* 17 17647
+ 69 17
* 112 17649
= 17650 238
* 17 6
= 1 17652
mulS 5 1
law 17654
refl 17605
law 17656
subst 17653 17605 17647 17655 17657
refl 17648
law 17659
subst 17651 17647 17605 17658 17660
= 1 17650
+ 69 1
* 112 17663
+ 14983 238
= 17664 17665
spec 12614 59 12615
spec 17666 5 17667
subst 17662 17648 17644 17668 17660
subst 17646 17648 17606 17661 17669
= 17642 14087
refl 17640
law 17672
subst 17671 82 83 1780 17673
subst 17643 17644 17606 17670 17674
mulS 69 1
law 17676
subst 17639 17640 17606 17675 17677
intro 17678
gen 17679
mp 17609 17637 17680
gen 17681
gen 17682
mp 87 17603 17683
intro 17684
* 5802 5
= 17686 1
* 1 18
* 5 5802
= 17689 1
+ 13690 64
+ 12387 12411
= 17692 1
+ 70 64
+ 148 12411
+ 148 1
= 17695 17696
spec 66 1 1780
spec 65 5 17698
refl 17694
law 17700
subst 17697 64 59 17699 17701
+ 1 12411
= 17692 17703
spec 65 17 17698
refl 17691
law 17706
subst 17704 13690 70 17705 17707
subst 17693 17694 77 17702 17708
* 5 113
+ 12387 59
= 17710 17711
spec 73 17 11816
spec 17712 5 17713
subst 17690 17691 77 17709 17714
* 5802 1
* 1 5802
= 17716 17717
spec 66 18 1780
spec 17718 1 17719
subst 17687 17688 77 17715 17720
gen 17721
gen 17722
gen 17723
mp 81 17685 17724
intro 17725
* 17 16817
* 17 193
+ 69 17728
= 17727 17729
imp 72 17730
all 17731
* 5 4939
+ 59 17617
= 17733 17734
ind 72
* 17 4941
= 17737 1
= 69 1
+ 59 0
+ 69 0
= 17741 17663
refl 17740
law 17743
subst 17742 0 17617 17632 17744
= 1 17741
add0 59
law 17747
subst 17746 17740 59 17748 17744
subst 17739 17740 17734 17745 17749
= 17737 70
refl 17733
law 17752
subst 17751 4939 1 4945 17753
subst 17738 59 17734 17750 17754
mp 17735 17736 17755
* 112 16831
= 17757 1
* 17 9
s 18
* 112 17760
= 17761 1
+ 68 17
* 112 18
+ 17764 112
= 17765 1
+ 71 17
+ 348 148
+ 17768 112
= 17769 1
+ 70 17
+ 69 17771
+ 148 112
+ 348 17773
+ 348 1
= 17774 17775
* 112 6
= 1 17777
mulS 17 1
law 17779
refl 17728
law 17781
subst 17778 17728 17771 17780 17782
refl 17772
law 17784
subst 17776 17771 17728 17783 17785
+ 17768 1
+ 348 17696
= 17787 17788
+ 12382 5
+ 17790 1
+ 12382 8
= 17791 17792
all 17793
spec 23 69 1780
spec 17794 70 17795
spec 17789 17 17796
subst 17770 17772 17729 17786 17797
= 17765 4547
refl 17763
law 17800
subst 17799 68 71 1780 17801
subst 17766 17767 17729 17798 17802
mulS 17 8
law 17804
subst 17762 17763 17729 17803 17805
= 17757 238
addS 5 1
law 17808
refl 17727
law 17810
subst 17807 16817 9 17809 17811
subst 17758 17759 17729 17806 17812
intro 17813
gen 17814
mp 17732 17756 17815
gen 17816
gen 17817
mp 75 17726 17818
intro 17819
= 17605 15847
imp 65 17821
all 17822
= 17611 48
ind 65
= 17617 1
* 0 5
= 1 17827
spec 49 1 1780
refl 48
law 17830
subst 17828 48 0 17829 17831
subst 17826 0 48 17832 17622
mp 17824 17825 17833
= 17652 1
= 17649 1
+ 64 5
= 1 1800
spec 62 1 1780
spec 61 5 17839
refl 15847
law 17841
subst 17838 15847 17837 17840 17842
= 17649 42
refl 17647
law 17845
subst 17844 59 64 1780 17846
subst 17836 17837 15847 17843 17847
subst 17835 17647 15847 17848 17655
intro 17849
gen 17850
mp 17823 17834 17851
gen 17852
mp 67 17820 17853
intro 17854
* 6 193
+ 17605 193
= 17856 17857
imp 61 17858
all 17859
+ 17611 0
= 15971 17861
ind 61
= 15975 1
+ 17617 0
= 1 17865
add0 17611
law 17867
refl 17861
law 17869
subst 17866 17861 17611 17868 17870
subst 4779 17611 17861 17871 17625
subst 17864 0 17861 17872 15979
mp 17862 17863 17873
* 168 6
= 17875 1
+ 14534 168
= 17877 1
+ 60 6
+ 69 5
+ 17880 168
= 17881 1
+ 60 5
s 17883
+ 17880 17
s 17885
= 17886 1
+ 17647 1
s 17888
+ 17649 5
s 17890
= 17891 1
+ 17647 193
+ 17649 6
= 17894 16819
refl 17893
law 17896
subst 17895 17647 17605 17658 17897
= 1 17894
addS 17647 1
law 17900
subst 17899 17893 17889 17901 17897
subst 17892 17893 17857 17898 17902
= 17886 193
+ 17880 1
+ 17663 5
= 17905 17906
+ 445 1
+ 17775 5
= 17908 17909
all 17910
spec 29 59 1780
spec 17911 1 17912
spec 17907 5 17913
refl 17884
law 17915
subst 17904 17883 17888 17914 17916
subst 17887 17889 17857 17903 17917
addS 60 5
law 17919
subst 17882 17884 17857 17918 17920
= 17877 16823
subst 17922 58 60 1780 16096
subst 17878 17879 17857 17921 17923
mulS 6 1
law 17925
subst 17876 16094 17857 17924 17926
intro 17927
gen 17928
mp 17860 17874 17929
gen 17930
mp 63 17855 17931
intro 17932
* 51 193
= 17934 193
imp 56 17935
all 17936
= 9094 0
ind 56
mp 17938 17939 9174
* 51 6
= 17941 1
+ 55 51
+ 717 51
= 17944 1
+ 55 0
s 17946
+ 717 0
s 17948
= 17949 1
s 55
= 718 193
refl 17951
law 17953
subst 17952 55 1 1780 17954
= 17949 193
add0 55
law 17957
refl 17947
law 17959
subst 17956 17946 55 17958 17960
subst 17950 17951 193 17955 17961
addS 55 0
law 17963
subst 17945 17947 193 17962 17964
mulS 51 1
law 17966
subst 17942 17943 193 17965 17967
intro 17968
gen 17969
mp 17937 17940 17970
mp 57 17933 17971
intro 17972
= 11762 1
+ 17611 1
+ 17617 5
= 17976 1
= 17976 13
refl 17975
law 17979
subst 17978 17611 0 17622 17980
subst 17977 2 1 17591 17981
mulS 1 0
law 17983
subst 17974 17975 1 17982 17984
gen 17985
mp 54 17973 17986
intro 17987
* 0 193
= 17989 0
imp 49 17990
all 17991
* 0 0
= 17993 0
ind 49
mul0 0
law 17996
mp 17994 17995 17997
* 0 6
= 17999 1
+ 48 0
+ 17827 0
= 18002 1
add0 48
law 18004
subst 18003 48 0 1780 18005
mulS 0 1
law 18007
subst 18000 18001 0 18006 18008
intro 18009
gen 18010
mp 17992 17998 18011
mp 50 17988 18012
intro 18013
= 113 25
imp 18015 6704
= 128 8
= 127 5
imp 18017 18018
all 18019
spec 40 17 1780
spec 18020 5 18021
spec 18016 1 18022
= 135 1
= 16879 1
spec 14 5 4936
subst 18025 13 8 18026 1780
subst 18024 42 8 18027 16915
mp 36 18023 18028
intro 18029
gen 18030
gen 18031
gen 18032
mp 47 18014 18033
intro 18034
+ 17 193
= 18036 16817
imp 18037 37
imp 38 18038
all 18039
= 4941 4939
imp 18041 104
ind 38
subst 17574 4939 1 4945 1780
subst 3131 4941 1 18044 16836
intro 18045
mp 18042 18043 18046
= 16874 9
inj 25 8
law 18049
+ 112 6
= 18051 1
subst 18052 16817 9 17809 1780
= 1 18051
addS 17 1
law 18055
refl 18036
law 18057
subst 18054 18036 16874 18056 18058
subst 16877 18036 9 18053 18059
mp 18048 18050 18060
mp 36 1780 18061
intro 18062
intro 18063
gen 18064
mp 18040 18047 18065
gen 18066
gen 18067
mp 41 18035 18068
intro 18069
+ 112 18
= 18071 1
+ 5802 5
= 18073 1
+ 11720 1
+ 17 112
+ 18076 1
= 18077 12457
spec 11668 17 11669
spec 18078 1 18079
= 18073 13
spec 4548 5 4549
refl 19
law 18083
subst 18081 18 11720 18082 18084
subst 18074 18075 31 18080 18085
= 1 18073
+ 5802 1
= 18088 12456
spec 12481 5 12482
spec 18089 1 18090
subst 18087 19 20 18091 18084
subst 18072 19 31 18086 18092
gen 18093
gen 18094
gen 18095
mp 35 18070 18096
intro 18097
+ 17 13
+ 135 17
= 1 18100
spec 12481 1 12482
spec 11667 5 18102
refl 26
law 18104
subst 18101 26 18099 18103 18105
= 18071 113
refl 20
law 18108
subst 18107 8 13 11969 18109
subst 18072 18099 26 18106 18110
subst 18074 20 26 18111 18091
gen 18112
gen 18113
gen 18114
mp 30 18098 18115
intro 18116
+ 18 193
+ 17 16817
= 18118 18119
imp 21 18120
all 18121
+ 8 0
+ 5 4939
= 18123 18124
ind 21
+ 18 0
= 18127 1
= 18 25
= 1 4941
refl 4939
law 18131
subst 18130 4939 1 4945 18132
refl 8
law 18134
subst 18129 1 4939 18133 18135
add0 8
law 18137
subst 18128 8 18124 18136 18138
mp 18125 18126 18139
+ 5802 6
= 18141 1
s 19
s 18073
= 18144 1
s 20
s 18071
= 18147 1
+ 17 9
+ 112 17760
= 18150 113
= 1 16831
subst 18152 16817 9 17809 16847
refl 18149
law 18154
subst 18151 9 16817 18153 18155
= 1 18150
addS 17 8
law 18158
subst 18157 18149 18146 18159 18155
subst 18148 18149 18119 18156 18160
= 18144 193
refl 18143
law 18163
subst 18162 19 20 1780 18164
subst 18145 18146 18119 18161 18165
addS 18 1
law 18167
subst 18142 18143 18119 18166 18168
intro 18169
gen 18170
mp 18122 18140 18171
gen 18172
gen 18173
mp 24 18117 18174
intro 18175
= 16817 14277
imp 14 18177
all 18178
= 4939 2
ind 14
+ 0 5
= 1 18182
refl 2
law 18184
subst 18183 2 1 17591 18185
subst 17572 1 2 18186 4945
mp 18180 18181 18187
= 17760 1
s 13
= 1 14280
spec 11 1 1780
spec 10 5 18192
subst 18191 14277 18190 18193 14326
= 17760 193
refl 9
law 18196
subst 18195 8 13 1780 18197
subst 18189 18190 14277 18194 18198
subst 16832 9 14277 18199 17809
intro 18200
gen 18201
mp 18179 18188 18202
gen 18203
mp 16 18176 18204
intro 18205
+ 6 193
s 16817
= 18207 18208
imp 10 18209
all 18210
+ 193 0
= 18212 4940
ind 10
+ 6 0
= 18215 1
subst 16773 1 4939 18133 4957
add0 193
law 18218
subst 18216 193 4940 18217 18219
mp 18213 18214 18220
+ 168 6
= 18222 1
s 7
s 14283
= 18225 1
s 9
s 17760
= 18228 193
refl 18227
law 18230
subst 18229 9 16817 18153 18231
= 18225 193
refl 18224
law 18234
subst 18233 7 9 1780 18235
subst 18226 18227 18208 18232 18236
addS 6 1
law 18238
subst 18223 18224 18208 18237 18239
intro 18240
gen 18241
mp 18211 18221 18242
gen 18243
mp 12 18206 18244
intro 18245
+ 0 193
= 18247 193
imp 3 18248
all 18249
= 9191 0
ind 3
mp 18251 18252 9193
+ 0 6
= 18254 1
s 2
s 18182
= 18257 193
refl 18256
law 18259
subst 18258 2 1 1780 18260
addS 0 1
law 18262
subst 18255 18256 193 18261 18263
intro 18264
gen 18265
mp 18250 18253 18266
mp 4 18246 18267"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n3)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False))))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n3)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False))))) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n2)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n5)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n2) → False)) → False))))) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n4)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n2)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n6))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n5)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n2) → False)) → False))))) → False)) → False) → (n3 = n4)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + (Nat.succ n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = n3) → False)) → False))))) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n5)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9))) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n3)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n7))) + (Nat.succ n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n5) → False)) → False) → (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n6)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n3) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n2)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n4))) + (Nat.succ n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False))))) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n3))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + (Nat.succ n2))))))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 + n6) = n2))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)))))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n3))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n2)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + (Nat.succ n2))))))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 + n6) = n2))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ n2)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + (Nat.succ n2))))))))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) → (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n5))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n6 + n7) = n2))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n4))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ n2)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n6))) + (Nat.succ n2))))))))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n5))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n6 + n7) = n2))))))) → (n3 = n4)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + (Nat.succ n3))))))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 + n6) = n3))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n5))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (Nat.succ n9)))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → False) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n9)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ n3)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n7))) + (Nat.succ n3))))))))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n5)) → (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n6))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n9))) + n7)))))))) → (∃ n8 : Nat, ((n7 + n8) = n3)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n2))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n4))) + (Nat.succ n2))))))))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 + n5) = n2))))))))))))))))) :=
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
