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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n7
= 24 25
imp 26 8
all 27
imp 28 8
s 12
+ 30 2
v n4
* 23 32
s 33
= 31 34
imp 35 8
all 36
imp 37 8
v n5
* 2 34
+ 40 12
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
s 4
+ 49 2
s 23
* 51 32
s 52
= 50 53
imp 54 8
all 55
imp 56 8
* 2 53
+ 58 4
= 39 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 57 64
imp 65 8
= 3 22
imp 67 8
all 68
imp 69 8
* 22 2
= 71 25
imp 72 8
all 73
imp 74 8
imp 75 8
imp 70 76
imp 77 8
+ 4 12
= 2 79
imp 78 80
imp 78 8
= 2 4
imp 82 83
imp 84 8
imp 81 85
imp 86 8
imp 66 87
imp 48 88
imp 29 89
all 90
all 91
all 92
s 32
* 94 4
s 95
= 24 96
imp 97 8
all 98
imp 99 8
* 2 96
+ 101 22
= 12 102
imp 103 8
all 104
imp 105 8
imp 106 8
imp 100 107
imp 108 8
imp 109 8
imp 93 110
imp 111 8
imp 112 8
imp 21 113
imp 114 8
imp 115 8
all 116
imp 117 8
imp 118 8
all 119
imp 120 8
imp 121 8
all 122
imp 123 8
all 124
= 31 4
imp 126 8
all 127
imp 128 8
+ 2 2
= 4 130
imp 131 8
all 132
imp 133 8
= 50 12
imp 135 8
all 136
imp 137 8
imp 138 8
imp 121 139
imp 140 8
imp 141 8
all 142
imp 143 8
imp 144 8
imp 134 145
imp 146 8
imp 147 8
imp 129 148
imp 149 8
imp 150 8
all 151
imp 152 8
all 153
v n6
= 31 155
imp 156 8
all 157
imp 158 8
* 30 25
s 160
= 50 161
imp 162 8
all 163
imp 164 8
v n8
* 2 161
+ 167 4
= 166 168
imp 169 8
all 170
imp 171 8
imp 172 8
imp 165 173
imp 174 8
* 30 22
s 176
= 50 177
imp 178 8
all 179
imp 180 8
* 2 177
+ 182 4
= 32 183
imp 184 8
all 185
imp 186 8
imp 187 8
imp 181 188
imp 189 8
imp 175 190
imp 159 191
all 192
all 193
imp 194 8
imp 109 195
imp 196 8
imp 197 8
all 198
imp 199 8
imp 200 8
all 201
imp 202 8
all 203
all 204
all 205
all 206
imp 207 8
imp 154 208
imp 209 8
imp 210 8
imp 125 211
imp 212 8"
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
* 51 5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 0
= 17 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
= 184 0
imp 262 89
all 263
imp 264 89
* 183 127
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 142 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
= 246 17
imp 281 89
all 282
imp 283 89
v n5
= 70 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 284 290
imp 291 89
+ 5 17
s 293
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 293
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 292 311
imp 292 89
= 7 298
imp 314 89
all 315
imp 316 89
+ 303 5
= 142 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 313 325
imp 326 89
imp 312 327
imp 328 89
imp 280 329
imp 265 330
all 331
all 332
imp 261 89
imp 333 334
imp 335 89
imp 336 89
imp 261 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
= 246 6
imp 347 89
all 348
imp 349 89
all 350
= 246 5
imp 352 89
all 353
imp 354 89
= 246 69
imp 356 89
all 357
imp 358 89
imp 355 359
imp 284 360
all 361
all 362
* 127 1
= 364 17
imp 365 89
all 366
imp 367 89
= 364 69
imp 369 89
all 370
imp 371 89
imp 368 372
all 373
all 374
all 375
imp 188 123
all 377
all 378
= 25 69
imp 380 89
all 381
imp 382 89
imp 355 383
all 384
all 385
= 8 127
imp 387 89
all 388
imp 389 89
= 59 17
imp 391 89
all 392
imp 393 89
imp 390 394
imp 355 395
all 396
imp 136 89
imp 397 398
imp 399 89
imp 400 89
imp 355 401
imp 402 89
imp 403 89
all 404
imp 405 89
all 406
all 407
s 127
= 7 409
imp 410 89
all 411
imp 412 89
* 409 1
+ 414 5
= 415 17
imp 416 89
all 417
imp 418 89
imp 419 89
imp 413 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
all 426
* 267 1
+ 428 5
= 429 142
imp 430 89
all 431
imp 432 89
imp 433 89
imp 271 434
imp 435 89
imp 436 280
all 437
all 438
all 439
all 440
imp 280 89
all 442
imp 443 89
all 444
all 445
all 446
imp 355 212
all 448
* 5 5
* 5 450
s 451
= 58 452
imp 453 89
all 454
imp 455 89
imp 355 456
all 457
* 127 17
* 459 59
* 163 70
= 460 461
all 462
all 463
all 464
all 465
= 246 142
imp 467 89
all 468
imp 469 89
= 8 142
imp 471 89
all 472
imp 473 89
= 59 285
imp 475 89
all 476
imp 477 89
imp 474 478
imp 355 479
all 480
= 25 127
imp 482 89
all 483
imp 484 89
= 7 17
imp 486 89
all 487
imp 488 89
* 183 285
s 490
* 491 5
* 409 285
s 493
* 494 1
s 495
= 492 496
imp 497 89
all 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 489 503
imp 485 504
imp 481 505
imp 470 506
all 507
all 508
all 509
all 510
s 70
* 5 512
+ 513 1
* 17 514
s 515
s 69
* 517 512
= 516 518
all 519
all 520
all 521
= 59 127
imp 523 89
all 524
imp 525 89
imp 219 526
imp 355 527
all 528
= 7 127
imp 530 89
all 531
imp 532 89
* 6 142
s 534
* 535 1
* 409 142
s 537
* 538 17
s 539
= 536 540
imp 541 89
all 542
imp 543 89
imp 533 544
all 545
imp 546 89
all 547
imp 548 89
imp 529 549
imp 284 550
all 551
all 552
s 414
+ 459 5
* 554 555
+ 17 556
* 1 555
+ 558 17
* 559 409
+ 560 5
= 557 561
all 562
all 563
all 564
all 565
= 184 538
imp 567 89
all 568
imp 569 89
* 1 538
+ 571 17
= 285 572
imp 573 89
all 574
imp 575 89
imp 576 89
imp 570 577
imp 578 89
* 538 1
= 580 5
imp 581 89
all 582
imp 583 89
+ 285 5
= 585 572
imp 586 89
all 587
imp 588 89
imp 589 89
imp 570 590
imp 591 89
imp 584 592
imp 579 593
all 594
all 595
all 596
all 597
all 598
= 246 127
imp 600 89
all 601
imp 602 89
= 59 142
imp 604 89
all 605
imp 606 89
imp 390 607
imp 355 608
all 609
= 5 572
imp 611 89
all 612
imp 613 89
imp 614 89
imp 570 615
imp 616 89
= 184 285
imp 618 89
all 619
imp 620 89
v n6
* 183 622
s 623
= 7 624
imp 625 89
all 626
imp 627 89
v n7
* 1 624
+ 630 5
= 629 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 628 636
imp 637 89
= 127 631
imp 639 89
all 640
imp 641 89
imp 642 89
imp 628 643
imp 644 89
imp 638 645
imp 621 646
all 647
all 648
imp 649 89
imp 617 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 390 655
imp 610 656
imp 603 657
all 658
all 659
all 660
all 661
imp 280 474
all 663
all 664
all 665
all 666
imp 215 489
all 668
all 669
s 142
+ 671 1
s 285
= 672 673
imp 674 89
all 675
imp 676 89
* 671 5
+ 678 127
= 679 285
* 671 1
+ 681 17
= 682 285
imp 683 219
imp 680 684
imp 677 685
all 686
all 687
all 688
all 689
all 690
all 691
= 184 409
imp 693 89
all 694
imp 695 89
+ 414 17
= 697 142
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
= 415 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 413 709
imp 710 89
imp 711 119
imp 704 712
all 713
all 714
all 715
all 716
imp 280 436
all 718
all 719
all 720
all 721
= 7 538
imp 723 89
all 724
imp 725 89
+ 571 5
= 285 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
imp 734 119
imp 579 735
all 736
all 737
all 738
all 739
all 740
= 143 5
imp 742 89
all 743
imp 744 89
* 183 142
s 746
= 7 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 5
= 127 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 638 760
imp 621 761
all 762
all 763
imp 764 89
all 765
imp 766 89
imp 745 767
imp 397 768
imp 355 769
all 770
all 771
all 772
all 773
+ 409 1
s 678
= 775 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 127
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
= 184 622
imp 790 89
all 791
imp 792 89
* 183 629
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n8
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 280
imp 793 810
all 811
all 812
imp 813 89
imp 789 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
all 822
all 823
all 824
all 825
* 183 800
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n9
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 638
imp 621 843
all 844
all 845
= 184 127
imp 847 89
all 848
imp 849 89
= 285 753
imp 851 89
all 852
imp 853 89
imp 854 89
imp 751 855
imp 856 89
imp 857 638
imp 850 858
imp 846 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
= 70 629
imp 868 89
all 869
imp 870 89
imp 871 89
imp 284 872
imp 873 89
imp 874 311
imp 874 89
imp 876 325
imp 877 89
imp 875 878
imp 879 89
imp 280 880
imp 793 881
all 882
all 883
imp 789 89
imp 884 885
imp 886 89
imp 887 89
imp 261 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
= 70 127
imp 897 89
all 898
imp 899 89
imp 900 89
imp 284 901
imp 902 89
imp 903 89
s 622
= 184 905
imp 906 89
all 907
imp 908 89
imp 909 881
all 910
all 911
s 671
* 913 5
s 914
= 775 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 127
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 928 89
imp 912 929
imp 930 89
imp 931 89
imp 261 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 904 940
imp 896 941
all 942
all 943
all 944
+ 127 142
s 946
+ 947 1
= 948 915
imp 949 89
all 950
imp 951 89
+ 920 946
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 960 89
imp 912 961
imp 962 89
imp 963 89
imp 261 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 903 972
imp 896 973
all 974
all 975
all 976
imp 896 89
all 978
imp 979 89
all 980
all 981
= 70 622
imp 983 89
all 984
imp 985 89
imp 986 89
imp 284 987
imp 988 89
imp 989 311
imp 989 89
imp 991 325
imp 992 89
imp 990 993
imp 994 89
imp 280 995
imp 793 996
all 997
all 998
imp 999 885
imp 1000 89
imp 1001 89
imp 261 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
= 775 629
imp 1011 89
all 1012
imp 1013 89
s 409
* 1015 142
s 1016
= 7 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 5
= 285 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
= 364 629
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 603 1035
imp 1036 89
= 1 293
imp 1037 1038
imp 1037 89
= 1 5
imp 1040 1041
imp 1042 89
imp 1039 1043
imp 1044 89
imp 1030 1045
imp 579 1046
imp 1014 1047
all 1048
all 1049
all 1050
imp 1051 885
imp 1052 89
imp 1053 89
imp 261 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1010 1062
all 1063
all 1064
imp 1062 89
all 1066
imp 1067 89
all 1068
s 51
+ 1070 1
= 1071 248
imp 1072 89
all 1073
imp 1074 89
+ 253 51
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
* 183 5
s 1084
+ 1085 1
= 1086 298
imp 1087 89
all 1088
imp 1089 89
+ 303 1084
= 142 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1090 1096
imp 1097 89
imp 280 1098
imp 265 1099
all 1100
all 1101
imp 1083 89
imp 1102 1103
imp 1104 89
imp 1105 89
imp 1083 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 793 1099
all 1115
all 1116
imp 1117 885
imp 1118 89
imp 1119 89
imp 1083 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 909 1099
all 1129
all 1130
* 671 127
s 1132
+ 1133 1
= 1134 915
imp 1135 89
all 1136
imp 1137 89
+ 920 1132
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 1131 1147
imp 1148 89
imp 1149 89
imp 1083 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1128 1158
all 1159
all 1160
imp 1128 89
all 1162
imp 1163 89
all 1164
= 1071 5
imp 1166 89
all 1167
imp 1168 89
= 1 51
imp 1170 89
imp 1171 1041
imp 394 1172
all 1173
imp 1174 89
imp 1169 1175
imp 1176 89
imp 1177 89
imp 1041 89
imp 1179 89
imp 1171 1180
imp 1181 89
imp 1182 89
imp 394 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1178 1188
imp 1169 1189
all 1190
= 48 5
imp 1192 89
all 1193
imp 1194 89
imp 1195 206
all 1196
= 70 5
imp 1198 89
all 1199
imp 1200 89
= 5 0
imp 1202 89
imp 207 1203
imp 1201 1204
all 1205
all 1206
imp 207 123
imp 1201 1208
all 1209
all 1210
imp 489 89
imp 1169 1212
imp 1213 89
imp 1214 89
imp 394 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1178 1220
imp 1169 1221
all 1222
= 364 5
imp 1224 89
all 1225
imp 1226 89
imp 1201 1227
imp 368 1228
all 1229
all 1230
all 1231
* 0 0
+ 1233 1
= 1234 0
imp 1235 89
all 1236
imp 1237 89
* 51 51
= 246 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 201 89
imp 1247 219
all 1248
all 1249
s 450
+ 1251 1
* 6 6
= 1252 1253
imp 1254 89
all 1255
imp 1256 89
all 1257
+ 450 1
= 1259 450
imp 1260 89
all 1261
imp 1262 89
imp 1257 89
imp 1263 1264
imp 1265 89
all 1266
= 1259 17
imp 1268 89
all 1269
imp 1270 89
= 184 1253
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1271 1276
imp 1277 89
= 1259 409
imp 1279 89
all 1280
imp 1281 89
+ 1015 1
= 1283 1253
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1278 1293
all 1294
all 1295
imp 1278 89
all 1297
imp 1298 89
all 1299
= 5 51
imp 1301 89
imp 202 1178
imp 1302 1303
imp 1201 1304
all 1305
all 1306
= 1071 17
imp 1308 89
all 1309
imp 1310 89
imp 201 1178
imp 1311 1312
imp 1201 1313
all 1314
all 1315
= 672 127
imp 1317 89
all 1318
imp 1319 89
s 161
+ 1321 1
= 1322 163
imp 1323 89
all 1324
imp 1325 89
imp 123 1326
imp 284 1327
imp 1320 1328
all 1329
all 1330
all 1331
all 1332
= 7 450
imp 1334 89
all 1335
imp 1336 89
imp 1169 1337
all 1338
imp 1278 489
imp 1311 1340
all 1341
all 1342
all 1340
imp 1169 1344
all 1345
* 17 17
+ 1347 1
= 1348 127
imp 1349 89
all 1350
imp 1351 89
= 1259 127
imp 1353 89
all 1354
imp 1355 89
= 775 1253
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1356 1361
imp 1362 89
imp 1363 123
imp 1352 1364
all 1365
all 1366
all 1367
all 1364
imp 394 89
imp 1369 1370
imp 1169 1371
all 1372
imp 1373 89
imp 1169 1374
imp 1375 89
imp 1177 1376
imp 1376 1177
imp 1378 89
imp 1377 1379
imp 1380 89
all 1381
imp 526 89
imp 219 1383
imp 1169 1384
all 1385
= 1 17
imp 1171 1387
imp 526 1388
all 1389
imp 1390 89
imp 1311 1391
imp 1392 89
imp 1386 1393
imp 1275 1394
imp 1311 1395
all 1396
all 1397
= 1071 1070
imp 1399 89
all 1400
imp 1401 89
= 59 1070
imp 1403 89
all 1404
imp 1405 89
= 1 1070
imp 1171 1407
imp 1406 1408
all 1409
imp 1410 89
imp 1402 1411
imp 1412 89
imp 1177 1370
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1171 1418
all 1419
= 775 248
imp 1421 89
all 1422
imp 1423 89
+ 253 127
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
imp 1432 89
imp 1102 1433
imp 1434 89
imp 1435 89
imp 1083 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 1170
all 1445
imp 1131 929
imp 1447 89
imp 1448 89
imp 1083 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
= 184 629
imp 1458 89
all 1459
imp 1460 89
imp 1461 1099
all 1462
all 1463
* 673 5
s 1465
= 775 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 127
= 17 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
imp 1479 89
imp 1464 1480
imp 1481 89
imp 1482 89
imp 1083 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
* 183 1
= 5 1492
imp 1493 89
imp 1491 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1457 1499
all 1500
all 1501
imp 1128 355
all 1503
all 1504
imp 394 119
imp 1201 1506
all 1507
all 1508
= 59 51
imp 1510 89
all 1511
imp 1512 89
imp 1513 1170
all 1514
imp 1513 89
imp 1177 1516
all 1517
imp 231 89
all 1519
imp 1520 89
imp 1521 206
all 1522
= 364 18
imp 1524 89
all 1525
imp 1526 89
imp 1527 1227
imp 368 1528
all 1529
all 1530
all 1531
imp 1128 1201
imp 284 1533
all 1534
all 1535
imp 119 1201
all 1537
all 1538
= 672 1466
imp 1540 89
all 1541
imp 1542 89
+ 1471 142
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
imp 1551 89
imp 1464 1552
imp 1553 89
imp 1554 89
imp 1083 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1491 119
imp 1563 1564
all 1565
all 1566
all 1567
+ 800 622
= 184 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 1099
all 1574
all 1575
+ 622 142
s 1577
* 1578 5
s 1579
= 775 1580
imp 1581 89
all 1582
imp 1583 89
* 1 1580
+ 1585 127
= 17 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
imp 1593 89
imp 1576 1594
imp 1595 89
imp 1596 89
imp 1083 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 1227
all 1606
all 1607
imp 1128 1608
all 1609
all 1610
= 184 800
imp 1612 89
all 1613
imp 1614 89
imp 1615 1099
all 1616
all 1617
* 905 5
s 1619
= 672 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 142
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 89
imp 1618 1634
imp 1635 89
imp 1636 89
imp 1083 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1491 1201
imp 1645 1646
all 1647
all 1648
imp 123 1649
all 1650
all 1651
imp 1128 1227
all 1653
imp 123 1654
imp 284 1655
all 1656
all 1657
imp 123 1178
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
all 1663
imp 394 394
imp 102 1665
all 1666
imp 1667 89
imp 92 1668
imp 1669 89
imp 1670 89
imp 102 1671
imp 1672 89
all 1673
+ 69 1
= 1675 127
imp 1676 89
imp 533 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 355 1685
all 1686
all 1687
= 17 0
= 1 127
imp 1689 1690
+ 364 5
= 1692 142
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 533 1697
imp 1698 89
imp 603 1699
imp 1700 89
imp 1691 1701
imp 1702 89
imp 1679 1703
all 1704
all 1705
all 1706
all 1707
imp 1202 1387
+ 70 5
= 1710 127
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 489 1715
imp 1716 89
imp 284 1717
imp 1718 89
imp 1709 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
all 1724
all 1725
imp 526 394
imp 607 1727
all 1728
imp 1729 89
imp 394 1730
imp 1731 89
imp 1732 89
imp 526 1733
imp 1734 89
imp 607 394
imp 526 1736
all 1737
imp 1738 89
imp 526 1739
imp 1740 89
imp 1741 89
imp 394 1742
imp 1743 89
imp 1735 1744
all 1745
all 1746
all 1747
imp 1527 368
imp 1227 1749
all 1750
all 1751
all 1752
+ 17 163
+ 0 364
= 1754 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 1201
all 1763
all 1764
* 285 5
+ 142 1766
* 285 1
+ 127 1768
= 1767 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
+ 127 1766
+ 17 1768
= 1777 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
= 1767 1778
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1785 1792
imp 1776 1793
all 1794
all 1795
all 1796
all 1797
* 142 5
+ 127 1799
* 142 1
+ 17 1801
= 1800 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
+ 17 1799
+ 127 1801
= 1810 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1809 1818
all 1819
all 1820
all 1821
= 1801 127
imp 1823 89
all 1824
imp 1825 89
imp 1809 1785
imp 1826 1827
all 1828
all 1829
all 1830
all 1831
imp 1201 1762
all 1833
all 1834
imp 478 394
imp 607 1836
all 1837
imp 1838 89
imp 607 1839
imp 1840 89
imp 1841 89
imp 526 1842
imp 1843 89
imp 526 1836
all 1845
imp 1846 89
imp 607 1847
imp 1848 89
imp 1849 89
imp 394 1850
imp 1851 89
imp 1844 1852
imp 1776 1853
all 1854
all 1855
all 1856
all 1857
imp 1689 1202
= 7 142
imp 1860 89
all 1861
imp 1862 89
+ 459 1
= 1864 142
imp 1865 89
imp 1863 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 603 1871
imp 1872 89
imp 1859 1873
imp 1874 89
imp 1679 1875
all 1876
all 1877
all 1878
all 1879
imp 1202 206
imp 284 1682
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
all 1888
all 1889
= 775 285
imp 1891 89
all 1892
imp 1893 89
* 142 127
+ 1895 17
= 1896 285
imp 1897 89
imp 1894 1898
imp 1899 89
= 7 285
imp 1901 89
all 1902
imp 1903 89
+ 1799 1
= 1905 285
imp 1906 89
imp 1904 1907
imp 1908 89
= 127 5
= 17 1
imp 1911 89
imp 1910 1912
imp 1913 89
imp 1909 1914
imp 1900 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
imp 1703 1679
imp 1875 1923
imp 603 1924
all 1925
all 1926
all 1927
all 1928
imp 1703 1676
imp 1875 1930
all 1931
all 1932
all 1933
all 1934
+ 142 364
= 1754 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1721 1943
all 1944
all 1945
all 1946
= 127 0
= 5 17
imp 1948 1949
= 184 142
imp 1951 89
all 1952
imp 1953 89
+ 1801 17
= 1955 127
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1954 1960
imp 1961 89
imp 470 1962
imp 1963 89
imp 1950 1964
imp 1965 89
imp 478 1736
all 1967
imp 1968 89
imp 526 1969
imp 1970 89
imp 1971 89
imp 607 1972
imp 1973 89
imp 1852 1974
imp 1966 1975
all 1976
all 1977
all 1978
all 1979
imp 1735 89
all 1981
imp 1982 89
imp 485 1983
all 1984
all 1985
all 1986
all 1983
all 1988
* 459 1
= 1990 163
imp 1991 89
all 1992
imp 1993 89
imp 1201 1994
all 1995
all 1996
all 1997
imp 1689 89
imp 1994 1201
imp 1999 2000
all 2001
all 2002
all 2003
= 364 285
imp 2005 89
all 2006
imp 2007 89
= 364 142
imp 2009 89
all 2010
imp 2011 89
= 59 622
imp 2013 89
all 2014
imp 2015 89
imp 478 607
imp 2016 2017
all 2018
imp 2019 89
imp 2012 2020
imp 2021 89
imp 2022 89
imp 2008 2023
imp 2024 89
* 17 285
= 59 2026
imp 2027 89
all 2028
imp 2029 89
* 17 142
= 59 2031
imp 2032 89
all 2033
imp 2034 89
* 17 127
= 59 2036
imp 2037 89
all 2038
imp 2039 89
imp 2035 2040
imp 2030 2041
imp 2025 2042
all 2043
all 2044
all 2045
all 2046
all 2047
imp 394 1170
imp 526 2049
all 2050
= 55 17
imp 2052 89
all 2053
imp 2054 89
imp 394 1513
imp 526 2056
all 2057
imp 2058 89
imp 97 2059
imp 2060 89
imp 2061 89
imp 2055 2062
imp 2063 89
imp 2051 2064
all 2065
all 2066
imp 526 1170
imp 394 2068
all 2069
= 59 459
imp 2071 89
all 2072
imp 2073 89
imp 2074 526
imp 526 2074
imp 2076 89
imp 2075 2077
imp 2078 89
imp 2070 2079
all 2080
all 2081
all 2082
imp 607 1170
imp 394 2084
all 2085
imp 2074 394
imp 394 2074
imp 2088 89
imp 2087 2089
imp 2090 89
imp 2086 2091
all 2092
all 2093
all 2094
* 1070 17
= 7 2096
imp 2097 89
all 2098
imp 2099 89
= 59 2096
imp 2101 89
all 2102
imp 2103 89
imp 1407 89
imp 2105 1041
imp 1171 2106
imp 2104 2107
imp 2100 2108
imp 1393 2109
all 2110
all 2111
= 1071 127
imp 2113 89
all 2114
imp 2115 89
imp 1171 1690
imp 607 2117
all 2118
imp 2119 89
imp 2116 2120
imp 2121 89
s 1070
s 2123
+ 2124 1
= 2125 127
imp 2126 89
all 2127
imp 2128 89
* 1070 622
= 775 2130
imp 2131 89
all 2132
imp 2133 89
= 364 2130
imp 2135 89
all 2136
imp 2137 89
imp 1038 89
imp 2138 2139
imp 2140 89
imp 2141 89
imp 603 2142
imp 2143 89
imp 1179 2144
imp 1030 2145
imp 579 2146
imp 2134 2147
all 2148
all 2149
all 2150
* 1070 285
= 25 2152
imp 2153 89
all 2154
imp 2155 89
= 25 51
imp 2157 89
all 2158
imp 2159 89
imp 2160 206
= 25 1070
imp 2162 89
all 2163
imp 2164 89
= 8 51
imp 2166 89
all 2167
imp 2168 89
imp 2165 2169
= 25 285
imp 2171 89
all 2172
imp 2173 89
= 8 2123
imp 2175 89
all 2176
imp 2177 89
imp 2174 2178
+ 285 2123
= 8 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2179 2185
imp 2186 89
imp 2187 89
imp 2170 2188
imp 2189 89
imp 2190 89
imp 2161 2191
imp 2192 89
imp 280 2193
imp 2156 2194
all 2195
all 2196
imp 2151 2197
imp 261 2198
imp 2129 2199
imp 2122 2200
all 2201
all 2202
all 2203
= 2125 17
imp 2205 89
all 2206
imp 2207 89
* 1070 629
= 775 2209
imp 2210 89
all 2211
imp 2212 89
= 364 2209
imp 2214 89
all 2215
imp 2216 89
imp 2217 2139
imp 2218 89
imp 2219 89
imp 603 2220
imp 2221 89
imp 1179 2222
imp 1030 2223
imp 579 2224
imp 2213 2225
all 2226
all 2227
all 2228
* 1070 142
s 2230
* 2231 5
s 2232
= 775 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 127
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
imp 2246 89
imp 2229 2247
imp 2248 89
imp 2249 89
imp 261 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
+ 17 2123
= 8 2259
imp 2260 89
all 2261
imp 2262 89
imp 2258 2263
imp 2208 2264
imp 1393 2265
all 2266
all 2267
= 775 622
imp 2269 89
all 2270
imp 2271 89
= 364 622
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 603 2277
imp 2278 89
imp 2279 1038
imp 2279 89
imp 2281 1041
imp 2282 89
imp 2280 2283
imp 2284 89
imp 1030 2285
imp 579 2286
imp 2272 2287
all 2288
all 2289
all 2290
imp 2276 2139
imp 2292 89
imp 2293 89
imp 603 2294
imp 2295 89
imp 1179 2296
imp 1030 2297
imp 579 2298
imp 2272 2299
all 2300
all 2301
all 2302
imp 2291 2303
all 2304
all 2305
all 2306
imp 1034 2139
imp 2308 89
imp 2309 89
imp 603 2310
imp 2311 89
imp 1179 2312
imp 1030 2313
imp 579 2314
imp 1014 2315
all 2316
all 2317
all 2318
imp 2319 885
imp 2320 89
imp 2321 89
imp 261 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 1062 2330
all 2331
all 2332
= 2125 5
imp 2334 89
all 2335
imp 2336 89
imp 2217 89
imp 603 2338
imp 2339 89
imp 2340 1038
imp 2340 89
imp 2342 1041
imp 2343 89
imp 2341 2344
imp 2345 89
imp 1030 2346
imp 579 2347
imp 2213 2348
all 2349
all 2350
all 2351
imp 2352 2247
imp 2353 89
imp 2354 89
imp 261 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2100 89
imp 2363 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2337 2369
imp 1177 2370
all 2371
+ 1 1
= 5 2373
imp 2374 89
all 2375
imp 2376 89
imp 1062 1212
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 201 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
all 2391
imp 826 89
imp 2392 2393
imp 2394 89
hyp
mp 1069 2396 2396
mp 2392 2396 2396
mp 826 2398 2396
intro 2399
mp 2395 2397 2400
intro 2401
intro 2402
+ 17 2124
+ 2404 1
= 2405 5
imp 2406 89
all 2407
imp 2408 89
imp 2409 1178
imp 2410 89
imp 2411 89
all 2412
+ 1 2124
spec 1663 2414 2396
= 775 5
imp 2416 89
all 2417
imp 2418 89
imp 2419 2386
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
* 1070 5
= 184 2425
imp 2426 89
all 2427
imp 2428 89
= 2425 2373
imp 2430 89
all 2431
imp 2432 89
imp 2369 89
imp 2433 2434
imp 2435 89
imp 2436 89
imp 2429 2437
imp 2438 89
* 1070 1
spec 2422 2440 2396
= 8 2425
imp 2442 89
all 2443
imp 2444 89
= 775 17
imp 2446 89
all 2447
imp 2448 89
imp 123 2419
imp 2449 2450
= 672 17
imp 2452 89
all 2453
imp 2454 89
= 672 5
imp 2456 89
all 2457
imp 2458 89
imp 123 2459
imp 2455 2460
all 2461
spec 140 6 2396
spec 2462 1 2463
spec 2451 2440 2464
= 184 2404
imp 2466 89
all 2467
imp 2468 89
+ 127 2124
= 775 2470
imp 2471 89
all 2472
imp 2473 89
+ 2470 1
= 2475 5
imp 2476 89
all 2477
imp 2478 89
imp 2479 2419
imp 2474 2480
+ 5 2124
spec 2462 2482 2463
spec 2481 1 2483
+ 6 2123
= 2485 2482
spec 2467 2123 2396
+ 183 2123
= 2488 1
+ 51 5
+ 51 2490
+ 51 2491
+ 51 2492
= 1 2404
= 2404 1
+ 51 51
+ 51 2496
+ 51 2497
+ 5 2498
+ 17 2498
= 2500 1
+ 5 2497
+ 51 2502
+ 17 2497
+ 51 2504
= 2505 246
= 2504 1
+ 5 2496
+ 51 2508
+ 17 2496
+ 51 2510
= 2511 246
= 2510 1
+ 5 51
+ 51 2514
+ 17 51
+ 51 2516
= 2517 246
= 25 42
spec 15 5 2396
spec 2519 51 2520
refl 2515
law 2522
subst 2518 2514 2490 2521 2523
+ 17 246
+ 51 25
= 2525 2526
+ 127 8
+ 5 128
= 2528 2529
all 2530
spec 34 5 2396
spec 2531 51 2532
spec 2527 51 2533
subst 2513 2515 2491 2524 2534
refl 2509
law 2536
subst 2512 2508 2491 2535 2537
spec 2527 2496 2533
subst 2507 2509 2492 2538 2539
refl 2503
law 2541
subst 2506 2502 2492 2540 2542
spec 2527 2497 2533
subst 2501 2503 2493 2543 2544
= 2404 25
= 2124 1
+ 2497 51
= 2548 1
+ 2496 51
+ 51 2550
= 2551 246
+ 2496 1
+ 51 246
= 2553 2554
+ 2490 1
+ 51 8
= 2556 2557
all 2558
spec 23 51 2396
spec 2559 51 2560
spec 2555 51 2561
refl 2551
law 2563
subst 2552 2550 2497 2562 2564
+ 2497 1
+ 51 2553
= 2566 2567
spec 2559 2496 2560
spec 2568 51 2569
subst 2549 2551 2498 2565 2570
s 2497
= 1 2548
+ 2497 0
s 2574
= 2575 208
add0 2497
law 2577
refl 2575
law 2579
subst 2576 2574 2497 2578 2580
addS 2497 0
law 2582
subst 2549 2575 2572 2581 2583
refl 2548
law 2585
subst 2573 2548 2572 2584 2586
= 2124 208
= 2123 1
s 2496
= 1 2550
= 2550 1
+ 2496 0
s 2593
= 2594 208
add0 2496
law 2596
refl 2594
law 2598
subst 2595 2593 2496 2597 2599
addS 2496 0
law 2601
subst 2592 2594 2590 2600 2602
refl 2550
law 2604
subst 2591 2550 2590 2603 2605
= 2123 208
= 1 2496
= 2496 1
+ 51 0
s 2610
= 2611 208
add0 51
law 2613
refl 2611
law 2615
subst 2612 2610 51 2614 2616
addS 51 0
law 2618
subst 2609 2611 1070 2617 2619
refl 2496
law 2621
subst 2608 2496 1070 2620 2622
refl 2123
law 2624
subst 2607 1070 2496 2623 2625
subst 2589 2590 2550 2606 2626
subst 2589 2550 2497 2562 2627
refl 2124
law 2629
subst 2588 2123 2497 2628 2630
subst 2547 2572 2548 2587 2631
subst 2547 2548 2498 2571 2632
refl 2482
law 2634
subst 2546 2124 2498 2633 2635
subst 2495 2499 2493 2545 2636
subst 2494 2482 2493 2637 2635
+ 2490 2497
+ 51 17
+ 2640 2497
= 2641 1
+ 2640 1
= 2643 2526
spec 2559 5 2560
spec 2644 2497 2645
subst 2642 2503 2493 2543 2646
+ 2490 2123
+ 2640 2123
= 2649 2643
refl 2648
law 2651
subst 2650 2123 2497 2628 2652
+ 1 2123
= 2488 2654
= 183 1
= 1 2516
= 2516 1
+ 5 0
s 2659
+ 17 0
s 2661
= 2662 208
add0 5
law 2664
refl 2660
law 2666
subst 2663 2659 5 2665 2667
addS 5 0
law 2669
subst 2658 2660 6 2668 2670
refl 2514
law 2672
subst 2657 2514 6 2671 2673
subst 2656 2514 2490 2521 2674
refl 2485
law 2676
subst 2655 6 2490 2675 2677
subst 2489 2648 2639 2653 2678
subst 2489 2639 2493 2647 2679
subst 2489 2493 2482 2638 2680
mp 2486 2487 2681
intro 2682
mp 2469 2484 2683
mp 2409 2684 2396
mp 201 2465 2685
+ 247 1
= 2687 2425
imp 2688 89
all 2689
imp 2690 89
= 8 247
imp 2692 89
all 2693
imp 2694 89
* 51 17
= 25 2696
imp 2697 89
all 2698
imp 2699 89
+ 2696 1
= 2701 5
imp 2702 89
all 2703
imp 2704 89
imp 2705 123
imp 2700 2706
spec 140 1 2396
spec 139 55 2708
spec 2707 2440 2709
= 1 55
spec 125 1 2396
spec 124 55 2712
= 1 247
spec 56 1 2396
refl 55
law 2716
subst 2714 55 1 2715 2717
mp 2711 2713 2718
mp 2695 2710 2719
+ 2425 1
= 2721 2425
imp 2722 89
all 2723
imp 2724 89
= 2701 2096
imp 2726 89
all 2727
imp 2728 89
+ 2096 1
= 2730 5
imp 2731 89
all 2732
imp 2733 89
imp 2734 2705
imp 2729 2735
* 51 127
+ 2737 1
= 2738 17
imp 2739 89
all 2740
imp 2741 89
= 2738 5
imp 2743 89
all 2744
imp 2745 89
imp 123 2746
imp 2742 2747
all 2748
spec 140 55 2396
spec 2749 2440 2750
spec 2736 2440 2751
= 246 1070
imp 2753 89
all 2754
imp 2755 89
= 2701 2425
imp 2757 89
all 2758
imp 2759 89
imp 123 2760
imp 2756 2761
all 2762
= 2701 163
imp 2764 89
all 2765
imp 2766 89
imp 123 2767
imp 603 2768
all 2769
all 2770
spec 172 51 2396
spec 2771 1070 2772
spec 2763 1 2773
spec 2762 1 2774
= 2496 1070
spec 2754 51 2396
refl 1070
law 2778
subst 1407 1070 2496 2623 2779
mp 2776 2777 2780
intro 2781
mp 2756 2775 2782
spec 107 1 2396
mp 107 2783 2784
mp 2691 2752 2785
= 2440 2440
= 2425 1
imp 2788 2734
spec 125 2440 2396
spec 2789 2440 2790
refl 2440
law 2792
mp 2787 2791 2793
mp 2725 2786 2794
mp 2691 2720 2795
mp 2445 2686 2796
mp 2429 2396 2797
= 2440 2373
spec 2431 1 2396
* 2496 1
* 2496 5
= 2802 1
+ 55 55
+ 247 247
= 2805 1
+ 1 55
+ 5 247
= 2808 8
refl 2807
law 2810
subst 2809 55 1 2715 2811
+ 1 247
= 2805 2813
refl 2804
law 2815
subst 2814 55 1 2715 2816
subst 2806 2807 2373 2812 2817
= 2801 2804
* 2490 1
+ 55 59
= 2820 2821
all 2822
spec 80 51 2396
spec 2823 51 2824
spec 2819 1 2825
subst 2803 2804 2373 2818 2826
= 2425 64
subst 2828 1070 2496 2623 2793
subst 2788 2801 2373 2827 2829
mp 2799 2800 2830
intro 2831
mp 2433 2396 2832
spec 2371 1 2396
mp 1177 2834 2396
= 2125 2404
imp 2836 89
all 2837
imp 2838 89
= 2125 2470
imp 2840 89
all 2841
imp 2842 89
imp 2479 2337
imp 2843 2844
imp 123 2337
imp 2208 2846
all 2847
spec 140 2124 2396
spec 2848 2482 2849
spec 2845 1 2850
+ 2124 5
= 2852 2482
spec 2837 5 2396
+ 2124 17
= 2855 1
+ 2498 5
+ 2498 17
= 2858 1
+ 2497 5
+ 51 2860
+ 2497 17
+ 51 2862
= 2863 246
= 2862 1
+ 2496 5
+ 51 2866
+ 2496 17
+ 51 2868
= 2869 246
spec 2555 5 2561
refl 2867
law 2872
subst 2870 2866 2491 2871 2873
spec 2568 5 2569
subst 2865 2867 2492 2874 2875
refl 2861
law 2877
subst 2864 2860 2492 2876 2878
+ 2498 1
+ 51 2566
= 2880 2881
spec 2559 2497 2560
spec 2882 5 2883
subst 2859 2861 2493 2879 2884
= 2855 42
refl 2852
law 2887
subst 2886 2124 2498 2633 2888
subst 2856 2857 2493 2885 2889
subst 2856 2493 2482 2638 2890
mp 2853 2854 2891
intro 2892
mp 2839 2851 2893
mp 2409 2894 2396
mp 2337 2835 2895
mp 2369 2833 2896
intro 2897
mp 2436 2798 2898
intro 2899
mp 2439 2441 2900
intro 2901
intro 2902
mp 1177 2396 2396
intro 2904
intro 2905
mp 2410 2396 2906
intro 2907
dne 2908
mp 1177 2903 2909
intro 2910
mp 2409 2396 2396
intro 2912
intro 2913
mp 2410 2396 2914
intro 2915
dne 2916
mp 2409 2911 2917
intro 2918
mp 2411 2919 2396
mp 2424 2396 2920
intro 2921
gen 2922
mp 2413 2415 2923
intro 2924
dne 2925
gen 2926
mp 2392 2403 2927
intro 2928
imp 2363 89
all 2930
spec 1068 2440 2396
* 1070 800
= 775 2933
imp 2934 89
all 2935
imp 2936 89
= 364 2933
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 603 2942
imp 2943 89
imp 2944 1038
imp 2944 89
imp 2946 1041
imp 2947 89
imp 2945 2948
imp 2949 89
imp 1030 2950
imp 579 2951
imp 2937 2952
all 2953
all 2954
all 2955
s 2152
* 2957 5
s 2958
= 775 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 127
= 17 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
imp 2972 89
imp 2956 2973
imp 2974 89
imp 2975 89
imp 261 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
* 1070 127
= 7 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
spec 2993 1 2396
mp 2363 2396 2396
s 2259
+ 2998 1
= 2999 2096
imp 3000 89
all 3001
imp 3002 89
= 7 2998
imp 3004 89
all 3005
imp 3006 89
+ 127 2123
s 3008
= 184 3009
imp 3010 89
all 3011
imp 3012 89
+ 3009 1
= 3014 5
imp 3015 89
all 3016
imp 3017 89
imp 3018 201
imp 3013 3019
all 2451
+ 5 2123
s 3022
spec 140 208 2396
spec 3021 3023 3024
spec 3020 2425 3025
spec 190 1 2396
spec 189 3022 3027
imp 2941 2139
imp 3029 89
imp 3030 89
imp 603 3031
imp 3032 89
imp 1179 3033
imp 1030 3034
imp 579 3035
imp 2937 3036
all 3037
all 3038
all 3039
imp 3040 2973
imp 3041 89
imp 3042 89
imp 261 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
= 8 3008
imp 3052 89
all 3053
imp 3054 89
imp 3051 3055
imp 2129 3056
imp 2122 3057
spec 2267 5 2396
spec 3058 1 3059
mp 1393 3060 2396
mp 2208 3061 2396
imp 2984 3051
spec 2332 2425 2396
spec 3063 1 3064
mp 2363 3065 2396
mp 2258 3062 3066
mp 2263 3028 3067
mp 3007 3026 3068
+ 2855 1
= 3070 2096
imp 3071 89
all 3072
imp 3073 89
= 2999 2855
imp 3075 89
all 3076
imp 3077 89
+ 2124 127
= 3014 3079
imp 3080 89
all 3081
imp 3082 89
+ 3079 1
= 3084 5
imp 3085 89
all 3086
imp 3087 89
imp 3088 3018
imp 3083 3089
+ 142 2123
s 3091
+ 3092 1
= 3093 17
imp 3094 89
all 3095
imp 3096 89
= 3093 5
imp 3098 89
all 3099
imp 3100 89
imp 123 3101
imp 3097 3102
all 3103
spec 140 3023 2396
spec 3104 2852 3105
spec 3090 2425 3106
= 3023 2852
= 2998 1
imp 3109 3018
spec 125 3023 2396
spec 3110 2852 3111
= 1 2855
subst 3113 2852 2493 2890 2888
+ 2492 51
+ 51 2640
+ 51 3116
+ 3117 51
= 3118 1
+ 2491 51
+ 51 3120
+ 3116 51
+ 51 3122
= 3123 246
= 3122 1
+ 2490 51
+ 51 3126
+ 2640 51
+ 51 3128
= 3129 246
= 3128 1
spec 2644 51 2645
subst 3131 2515 2491 2524 3132
refl 3127
law 3134
subst 3130 3126 2491 3133 3135
+ 3116 1
+ 51 2643
= 3137 3138
spec 2559 2490 2560
spec 3139 51 3140
subst 3125 3127 2492 3136 3141
refl 3121
law 3143
subst 3124 3120 2492 3142 3144
+ 3117 1
+ 51 3137
= 3146 3147
spec 2559 2491 2560
spec 3148 51 3149
subst 3119 3121 2493 3145 3150
s 2492
= 1 3118
+ 2492 0
s 3154
+ 3117 0
s 3156
= 3157 208
add0 2492
law 3159
refl 3155
law 3161
subst 3158 3154 2492 3160 3162
addS 2492 0
law 3164
subst 3119 3155 3152 3163 3165
refl 3115
law 3167
subst 3153 3115 3152 3166 3168
= 2998 208
= 2259 1
= 2259 25
refl 3022
law 3173
subst 3172 2123 2497 2628 3174
subst 3171 2502 2492 2540 3175
refl 3023
law 3177
subst 3170 3022 2492 3176 3178
subst 3109 3152 3115 3169 3179
subst 3109 3115 2493 3151 3180
subst 3109 2493 2852 3114 3181
mp 3108 3112 3182
mp 3078 3107 3183
+ 17 17
+ 3185 1
= 3186 2096
imp 3187 89
all 3188
imp 3189 89
= 3070 3185
imp 3191 89
all 3192
imp 3193 89
+ 127 127
= 3084 3195
imp 3196 89
all 3197
imp 3198 89
+ 3195 1
= 3200 5
imp 3201 89
all 3202
imp 3203 89
imp 3204 3088
imp 3199 3205
+ 2124 142
+ 3207 1
= 3208 17
imp 3209 89
all 3210
imp 3211 89
= 3208 5
imp 3213 89
all 3214
imp 3215 89
imp 123 3216
imp 3212 3217
all 3218
+ 5 5
spec 140 2852 2396
spec 3219 3220 3221
spec 3206 2425 3222
= 25 17
imp 3224 89
all 3225
imp 3226 89
= 3084 150
imp 3228 89
all 3229
imp 3230 89
imp 136 3231
imp 2129 3232
= 2125 142
imp 3234 89
all 3235
imp 3236 89
+ 142 5
= 3070 3238
imp 3239 89
all 3240
imp 3241 89
imp 123 3242
imp 3237 3243
all 3244
= 3070 150
imp 3246 89
all 3247
imp 3248 89
imp 123 3249
imp 2129 3250
all 3251
all 3252
spec 159 2124 2396
spec 3253 5 3254
spec 3245 5 3255
spec 3233 5 3256
mp 2208 3257 2396
spec 107 5 2396
mp 3227 3258 3259
mp 3194 3223 3260
= 3220 2425
= 3185 1
imp 3263 3204
spec 125 3220 2396
spec 3264 2425 3265
= 1 2096
= 2096 1
* 2496 17
= 3269 1
+ 2696 2696
= 3271 1
+ 17 2696
= 3273 25
spec 56 5 2396
refl 2808
law 3276
subst 3274 247 5 3275 3277
+ 1 2696
= 3271 3279
refl 2805
law 3281
subst 3280 247 5 3275 3282
subst 3272 2808 3220 3278 3283
spec 2819 5 2825
subst 3270 2805 3220 3284 3285
* 1 17
= 2096 3287
refl 2425
law 3289
subst 3288 1070 2496 2623 3290
subst 3268 2802 3220 3286 3291
subst 3267 2425 3220 3292 3290
mp 3262 3266 3293
mp 3190 3261 3294
mp 3074 3184 3295
mp 3003 3069 3296
mp 2100 2997 3297
intro 3298
mp 2366 2996 3299
intro 3300
mp 2995 2396 3301
intro 3302
gen 3303
mp 2931 2932 3304
intro 3305
dne 3306
intro 3307
intro 3308
gen 3309
mp 2372 2929 3310
intro 3311
= 775 800
imp 3313 89
all 3314
imp 3315 89
= 364 800
imp 3317 89
all 3318
imp 3319 89
imp 3320 2139
imp 3321 89
imp 3322 89
imp 603 3323
imp 3324 89
imp 1179 3325
imp 1030 3326
imp 579 3327
imp 3316 3328
all 3329
all 3330
all 3331
imp 3332 1552
imp 3333 89
imp 3334 89
imp 261 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
= 775 833
imp 3344 89
all 3345
imp 3346 89
= 364 833
imp 3348 89
all 3349
imp 3350 89
imp 3351 2139
imp 3352 89
imp 3353 89
imp 603 3354
imp 3355 89
imp 1179 3356
imp 1030 3357
imp 579 3358
imp 3347 3359
all 3360
all 3361
all 3362
+ 673 1
= 3364 1620
imp 3365 89
all 3366
imp 3367 89
+ 1625 285
= 17 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3368 3374
imp 3375 89
imp 3376 89
imp 3363 3377
imp 3378 89
imp 3379 89
imp 261 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
= 127 254
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 252 3393
imp 3394 89
= 622 572
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 570 3400
imp 3401 89
= 622 1023
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 1021 3407
imp 3408 89
imp 3409 3326
imp 3402 3410
imp 3316 3411
all 3412
all 3413
all 3414
= 127 1544
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 1543 3420
imp 3421 89
imp 3422 89
imp 3415 3423
imp 3424 89
imp 3425 89
imp 3395 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
spec 3386 5 2396
spec 3429 1 2396
mp 261 2396 2396
imp 3320 89
imp 603 3435
imp 3436 89
imp 3437 1038
imp 3437 89
imp 3439 1041
imp 3440 89
imp 3438 3441
imp 3442 89
imp 3409 3443
imp 3402 3444
imp 3316 3445
all 3446
all 3447
all 3448
imp 3449 3415
imp 3351 89
imp 603 3451
imp 3452 89
imp 3453 1038
imp 3453 89
imp 3455 1041
imp 3456 89
imp 3454 3457
imp 3458 89
imp 1030 3459
imp 579 3460
imp 3347 3461
all 3462
all 3463
all 3464
imp 3465 3363
all 3466
spec 2306 127 2396
spec 3467 5 3468
spec 3450 1 3469
mp 1051 3470 2396
mp 2319 2396 3471
mp 789 3472 2396
intro 3473
mp 2321 3434 3474
intro 3475
mp 2324 3433 3476
intro 3477
mp 3431 3432 3478
intro 3479
intro 3480
mp 789 2396 2396
intro 3482
intro 3483
mp 1052 2396 3484
intro 3485
dne 3486
mp 789 3481 3487
intro 3488
mp 1051 2396 2396
intro 3490
intro 3491
mp 1052 2396 3492
intro 3493
dne 3494
mp 1051 3489 3495
intro 3496
mp 1053 2396 2396
intro 3498
intro 3499
mp 1055 2396 3500
intro 3501
dne 3502
mp 1053 3497 3503
intro 3504
intro 3434
intro 3506
mp 1055 2396 3507
intro 3508
dne 3509
mp 261 3505 3510
intro 3511
mp 1056 3512 2396
mp 3388 2396 3513
intro 3514
gen 3515
mp 1058 2396 3516
intro 3517
dne 3518
mp 3343 2396 3519
intro 3520
gen 3521
mp 1061 2396 3522
intro 3523
dne 3524
intro 3525
gen 3526
gen 3527
mp 2333 3312 3528
intro 3529
mp 2282 2396 2396
intro 3531
intro 3532
mp 2284 2396 3533
intro 3534
dne 3535
mp 2281 3536 2396
mp 1041 2396 3537
intro 3538
dne 3539
mp 2296 2396 3540
intro 3541
mp 603 2396 2396
mp 2276 2396 2396
mp 2280 2396 2396
intro 3545
intro 3546
mp 2284 2396 3547
intro 3548
dne 3549
mp 2279 3550 2396
mp 1038 3544 3551
intro 3552
mp 2293 3543 3553
intro 3554
intro 3555
intro 3544
intro 3557
mp 2278 2396 3558
intro 3559
dne 3560
mp 2276 3556 3561
intro 3562
intro 3543
intro 3564
mp 2278 2396 3565
intro 3566
dne 3567
mp 603 3563 3568
intro 3569
mp 2279 3570 2396
mp 2296 2396 3571
intro 3572
mp 2281 3542 3573
intro 3574
dne 3575
intro 3576
intro 3577
= 672 629
imp 3579 89
all 3580
imp 3581 89
* 671 285
s 3583
= 775 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 127
= 622 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
* 913 285
s 3598
= 7 3599
imp 3600 89
all 3601
imp 3602 89
* 1 3599
+ 3604 5
= 622 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3603 3610
imp 3611 89
= 1801 629
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 470 3617
imp 3618 89
+ 17 127
= 1 3620
imp 3619 3621
imp 3619 89
imp 3623 1387
imp 3624 89
imp 3622 3625
imp 3626 89
imp 3612 3627
imp 3597 3628
imp 3582 3629
= 3364 800
imp 3631 89
all 3632
imp 3633 89
* 673 622
s 3635
= 184 3636
imp 3637 89
all 3638
imp 3639 89
* 1 3636
+ 3641 17
= 629 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3640 3647
imp 3648 89
s 673
* 3650 622
s 3651
= 7 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 5
= 629 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
= 246 285
imp 3666 89
all 3667
imp 3668 89
= 1768 800
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3669 3674
imp 3675 89
+ 5 142
= 1 3677
imp 3676 3678
imp 3676 89
imp 3680 1041
imp 3681 89
imp 3679 3682
imp 3683 89
imp 3665 3684
imp 3649 3685
imp 3634 3686
all 3687
* 409 629
s 3689
= 184 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 17
= 800 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3694 3701
imp 3702 89
* 1015 629
s 3704
= 7 3705
imp 3706 89
all 3707
imp 3708 89
* 1 3705
+ 3710 5
= 800 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
imp 3718 3459
imp 3703 3719
imp 3347 3720
all 3721
all 3722
spec 3723 17 2396
spec 3688 5 3724
spec 3630 1 3725
mp 2272 3726 2396
mp 579 3727 2396
mp 1030 3728 2396
mp 2285 3578 3729
intro 3730
intro 3731
intro 3732
gen 3733
gen 3734
gen 3735
intro 3736
gen 3737
gen 3738
gen 3739
mp 2307 3530 3740
intro 3741
= 25 3008
imp 3743 89
all 3744
imp 3745 89
= 128 3091
imp 3747 89
all 3748
imp 3749 89
+ 2230 1
= 3751 142
imp 3752 89
all 3753
imp 3754 89
= 128 2123
imp 3756 89
all 3757
imp 3758 89
imp 3755 3759
imp 3750 89
imp 3760 3761
= 3751 1070
imp 3763 89
all 3764
imp 3765 89
= 128 51
imp 3767 89
all 3768
imp 3769 89
imp 3766 3770
imp 3762 89
imp 3772 89
imp 3771 3773
= 3751 51
imp 3775 89
all 3776
imp 3777 89
imp 3778 1689
imp 3774 89
imp 3780 89
imp 3779 3781
= 3751 2230
imp 3783 89
all 3784
imp 3785 89
+ 2152 1
= 3787 2152
imp 3788 89
all 3789
imp 3790 89
* 2957 17
s 3792
= 7 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 5
= 127 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
= 3787 51
imp 3807 89
all 3808
imp 3809 89
imp 3810 206
= 3787 1070
imp 3812 89
all 3813
imp 3814 89
imp 3815 2169
= 3787 285
imp 3817 89
all 3818
imp 3819 89
imp 3820 2178
imp 3821 2185
imp 3822 89
imp 3823 89
imp 3816 3824
imp 3825 89
imp 3826 89
imp 3811 3827
imp 3828 89
imp 3806 3829
imp 3791 3830
= 25 2130
imp 3832 89
all 3833
imp 3834 89
= 25 622
imp 3836 89
all 3837
imp 3838 89
imp 3839 2178
+ 622 2123
= 8 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3840 3846
imp 3847 89
imp 3848 89
imp 2170 3849
imp 3850 89
imp 3851 89
imp 2161 3852
imp 3853 89
imp 280 3854
imp 3835 3855
all 3856
= 1071 142
imp 3858 89
all 3859
imp 3860 89
= 1 142
imp 1171 3862
imp 478 3863
all 3864
imp 3865 89
imp 3861 3866
imp 3867 89
= 1071 285
imp 3869 89
all 3870
imp 3871 89
= 1 285
imp 1171 3873
imp 2016 3874
all 3875
imp 3876 89
imp 3872 3877
imp 3878 89
= 2125 285
imp 3880 89
all 3881
imp 3882 89
imp 3409 3034
imp 3402 3884
imp 2937 3885
all 3886
all 3887
all 3888
= 25 2209
imp 3890 89
all 3891
imp 3892 89
= 285 273
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 271 3898
imp 3899 89
= 25 629
imp 3901 89
all 3902
imp 3903 89
imp 3904 2178
+ 629 2123
= 8 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 89
imp 2170 3914
imp 3915 89
imp 3916 89
imp 2161 3917
imp 3918 89
imp 3900 3919
imp 3893 3920
all 3921
all 3922
imp 3889 3923
imp 3395 3924
imp 3883 3925
imp 3879 3926
= 1071 622
imp 3928 89
all 3929
imp 3930 89
= 59 629
imp 3932 89
all 3933
imp 3934 89
= 1 622
imp 1171 3936
imp 3935 3937
all 3938
imp 3939 89
imp 3931 3940
imp 3941 89
= 2125 622
imp 3943 89
all 3944
imp 3945 89
* 1070 833
= 775 3947
imp 3948 89
all 3949
imp 3950 89
= 364 3947
imp 3952 89
all 3953
imp 3954 89
imp 3955 2139
imp 3956 89
imp 3957 89
imp 603 3958
imp 3959 89
imp 1179 3960
imp 1030 3961
imp 579 3962
imp 3951 3963
all 3964
all 3965
all 3966
= 25 2933
imp 3968 89
all 3969
imp 3970 89
= 25 800
imp 3972 89
all 3973
imp 3974 89
imp 3975 2178
+ 800 2123
= 8 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
imp 2170 3985
imp 3986 89
imp 3987 89
imp 2161 3988
imp 3989 89
imp 280 3990
imp 3971 3991
all 3992
all 3993
imp 3967 3994
imp 261 3995
imp 3946 3996
imp 3942 3997
all 3998
spec 2203 127 2396
spec 3999 5 4000
spec 3927 1 4001
mp 3868 4002 2396
mp 3237 4003 2396
mp 261 4004 2396
mp 2229 4005 2396
spec 3857 2985 4006
spec 3831 17 4007
spec 107 2985 2396
mp 3786 4008 4009
mp 2246 4010 2396
mp 3780 2396 2396
intro 4012
intro 4013
mp 3782 4011 4014
intro 4015
dne 4016
mp 3772 2396 2396
intro 4018
intro 4019
mp 3774 4017 4020
intro 4021
dne 4022
mp 3750 2396 2396
intro 4024
intro 4025
mp 3762 4023 4026
intro 4027
dne 4028
intro 4029
mp 2246 2396 2396
intro 4031
intro 4032
mp 2248 2396 4033
intro 4034
dne 4035
mp 2246 4030 4036
intro 4037
mp 2229 2396 2396
intro 4039
intro 4040
mp 2248 2396 4041
intro 4042
dne 4043
mp 2229 4038 4044
intro 4045
mp 2249 2396 2396
intro 4047
intro 4048
mp 2251 2396 4049
intro 4050
dne 4051
mp 2249 4046 4052
intro 4053
mp 2251 2396 3507
intro 4055
dne 4056
mp 261 4054 4057
intro 4058
mp 2252 4059 2396
mp 3750 2396 4060
intro 4061
gen 4062
mp 2254 2396 4063
intro 4064
dne 4065
mp 3746 2396 4066
intro 4067
gen 4068
mp 2257 2396 4069
intro 4070
dne 4071
intro 4072
intro 4073
intro 4074
gen 4075
gen 4076
mp 2268 3742 4077
intro 4078
= 184 2152
imp 4080 89
all 4081
imp 4082 89
= 184 51
imp 4084 89
all 4085
imp 4086 89
imp 4087 206
= 184 1070
imp 4089 89
all 4090
imp 4091 89
imp 4092 2169
imp 621 2178
imp 4094 2185
imp 4095 89
imp 4096 89
imp 4093 4097
imp 4098 89
imp 4099 89
imp 4088 4100
imp 4101 89
imp 325 4102
imp 4083 4103
all 4104
imp 2196 4105
all 4106
= 2 2230
imp 4108 89
all 4109
imp 4110 89
s 2696
= 7 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 5
= 127 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
= 2 51
imp 4126 89
all 4127
imp 4128 89
imp 4129 206
= 2 1070
imp 4131 89
all 4132
imp 4133 89
imp 4134 2169
= 2 142
imp 4136 89
all 4137
imp 4138 89
imp 4139 2178
= 8 3091
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4140 4145
imp 4146 89
imp 4147 89
imp 4135 4148
imp 4149 89
imp 4150 89
imp 4130 4151
imp 4152 89
imp 4125 4153
imp 4111 4154
all 4155
ind 2196
= 2 285
imp 4158 89
all 4159
imp 4160 89
imp 4161 2178
imp 4162 2185
imp 4163 89
imp 4164 89
imp 4135 4165
imp 4166 89
imp 4167 89
imp 4130 4168
imp 4169 89
refl 1
law 4171
subst 1041 1 0 2396 4172
imp 4134 4129
= 2 2123
imp 4175 89
all 4176
imp 4177 89
imp 4139 4178
= 2 3091
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4179 4184
imp 4185 89
imp 4186 89
imp 4174 4187
imp 4188 89
= 0 0
imp 4129 4190
refl 0
law 4192
intro 4193
mp 4191 2396 4194
spec 112 51 2396
intro 4196
mp 4174 2396 4197
spec 112 2123 2396
intro 4199
mp 4179 2396 4200
spec 112 3008 2396
mp 4183 4201 4202
intro 4203
mp 4186 4198 4204
intro 4205
mp 4189 4195 4206
intro 4207
subst 4170 0 1 4173 4208
intro 4209
= 246 4112
imp 4211 89
all 4212
imp 4213 89
+ 4117 0
= 127 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
s 2737
= 184 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 17
= 142 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
= 7 4223
imp 4237 89
all 4238
imp 4239 89
+ 4228 5
= 142 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
imp 4248 119
imp 4236 4249
* 51 142
s 4251
= 184 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 17
= 285 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
= 7 4252
imp 4266 89
all 4267
imp 4268 89
+ 4257 5
= 285 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4269 4275
imp 4276 89
imp 4277 119
imp 4265 4278
all 4279
= 184 494
imp 4281 89
all 4282
imp 4283 89
* 1 494
+ 4285 17
= 622 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4284 4291
imp 4292 89
= 7 494
imp 4294 89
all 4295
imp 4296 89
+ 4285 5
= 622 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4297 4303
imp 4304 89
imp 4305 119
imp 4293 4306
all 4307
all 4308
= 629 572
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 570 4314
imp 4315 89
= 629 727
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 726 4321
imp 4322 89
imp 4323 119
imp 4316 4324
all 4325
all 4326
all 4327
spec 740 17 2396
spec 4328 5 4329
spec 4309 0 4330
spec 4280 1 4331
spec 4250 0 4332
mp 4125 4333 2396
mp 4222 4334 2396
mp 206 4210 4335
intro 4336
intro 4337
gen 4338
mp 4156 4157 4339
imp 734 89
all 4341
= 7 491
imp 4343 89
all 4344
imp 4345 89
* 1 491
+ 4347 5
= 622 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
= 629 273
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 271 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
all 4368
spec 446 127 2396
spec 4369 17 4370
spec 4358 5 4371
= 775 51
imp 4373 89
all 4374
imp 4375 89
imp 4376 1202
= 775 1070
imp 4378 89
all 4379
imp 4380 89
imp 4381 2160
= 25 2123
imp 4383 89
all 4384
imp 4385 89
imp 2272 4386
= 25 3841
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4387 4392
imp 4393 89
imp 4394 89
imp 4382 4395
imp 4396 89
imp 4397 89
imp 4377 4398
imp 4399 89
imp 3770 206
= 128 1070
imp 4402 89
all 4403
imp 4404 89
imp 4405 2169
= 128 622
imp 4407 89
all 4408
imp 4409 89
imp 4410 2178
imp 4411 3846
imp 4412 89
imp 4413 89
imp 4406 4414
imp 4415 89
imp 4416 89
imp 4401 4417
imp 4418 89
= 5 42
imp 4420 89
imp 2138 4421
imp 4422 89
imp 4423 89
imp 603 4424
imp 4425 89
imp 202 4426
= 17 51
imp 4428 89
= 17 1070
imp 4430 89
= 17 285
imp 4431 4432
imp 4429 4433
= 7 51
imp 4435 89
all 4436
imp 4437 89
imp 4438 1689
= 7 1070
imp 4440 89
all 4441
imp 4442 89
imp 4443 3770
= 7 629
imp 4445 89
all 4446
imp 4447 89
imp 4448 3759
= 128 3906
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4449 4454
imp 4455 89
imp 4456 89
imp 4444 4457
imp 4458 89
imp 4459 89
imp 4439 4460
imp 4461 89
refl 17
law 4463
subst 1690 17 285 2396 4464
+ 905 1
= 4466 1070
imp 4467 89
all 4468
imp 4469 89
imp 4470 2160
= 4466 622
imp 4472 89
all 4473
imp 4474 89
imp 4475 4386
imp 4476 4392
imp 4477 89
imp 4478 89
imp 4471 4479
imp 4480 89
= 4466 51
imp 4482 89
all 4483
imp 4484 89
imp 4485 1202
spec 196 285 2396
= 246 622
imp 4488 89
all 4489
imp 4490 89
s 629
+ 4492 1
= 4493 51
imp 4494 89
all 4495
imp 4496 89
= 4493 5
imp 4498 89
all 4499
imp 4500 89
imp 355 4501
imp 4497 4502
s 800
+ 4504 1
= 4505 17
imp 4506 89
all 4507
imp 4508 89
= 4505 5
imp 4510 89
all 4511
imp 4512 89
imp 123 4513
imp 4509 4514
all 4515
spec 140 673 2396
spec 4516 51 4517
spec 4503 285 4518
mp 4485 4519 2396
+ 2123 1
= 4521 622
imp 4522 89
all 4523
imp 4524 89
= 246 2123
imp 4526 89
all 4527
imp 4528 89
= 4521 5
imp 4530 89
all 4531
imp 4532 89
imp 4533 355
imp 4529 4534
imp 123 355
imp 284 4536
all 4537
spec 140 51 2396
spec 4538 2123 4539
spec 4535 285 4540
+ 51 1070
= 4542 2123
spec 4527 1070 2396
= 4542 1
= 1 2123
subst 4546 2123 2497 2628 2625
= 4542 246
refl 4542
law 4549
subst 4548 1070 2496 2623 4550
subst 4545 2497 2123 4547 4551
mp 4543 4544 4552
intro 4553
mp 4529 4541 4554
= 4521 2124
imp 4556 89
all 4557
imp 4558 89
imp 2337 4533
imp 4559 4560
= 4521 17
imp 4562 89
all 4563
imp 4564 89
imp 123 4533
imp 4565 4566
all 4567
spec 140 2123 2396
spec 4568 2124 4569
spec 4561 285 4570
spec 117 2123 2396
mp 4559 4571 4572
mp 3946 4573 2396
mp 4525 4555 4574
mp 4491 4520 4575
mp 4475 4487 4576
intro 4577
dne 4578
intro 4579
mp 4486 2396 4580
= 4493 1070
imp 4582 89
all 4583
imp 4584 89
imp 1169 4501
imp 4585 4586
spec 4516 1070 4517
spec 4587 285 4588
mp 4470 4589 2396
= 1071 2123
imp 4591 89
all 4592
imp 4593 89
imp 4533 1169
imp 4594 4595
imp 123 1169
imp 1311 4597
all 4598
spec 140 1070 2396
spec 4599 2123 4600
spec 4596 285 4601
+ 1070 51
= 4603 2123
spec 4592 51 2396
= 4603 1
+ 1 51
= 4603 4607
refl 4603
law 4609
subst 4608 1070 2496 2623 4610
subst 4606 2550 2497 2562 4611
subst 4606 2497 2123 4547 4612
mp 4604 4605 4613
intro 4614
mp 4594 4602 4615
mp 4525 4616 4574
mp 3931 4590 4617
mp 4475 4487 4618
intro 4619
dne 4620
intro 4621
mp 4471 2396 4622
+ 622 1
= 4624 622
imp 4625 89
all 4626
imp 4627 89
= 4493 629
imp 4629 89
all 4630
imp 4631 89
+ 629 1
= 4633 5
imp 4634 89
all 4635
imp 4636 89
imp 4637 4501
imp 4632 4638
spec 4516 285 4517
spec 4639 285 4640
mp 4475 4641 2396
spec 107 285 2396
mp 4628 4642 4643
mp 4475 4487 4644
intro 4645
dne 4646
intro 4647
mp 4476 2396 4648
mp 4391 4649 2396
intro 4650
mp 4478 4623 4651
intro 4652
mp 4481 4581 4653
intro 4654
subst 4462 285 17 4465 4655
intro 4656
+ 1 285
+ 5 622
= 4659 1
refl 5
law 4661
subst 1387 5 42 2396 4662
= 4659 8
refl 4658
law 4665
subst 4664 285 17 4465 4666
subst 4660 42 5 4663 4667
+ 4659 1
= 4669 3841
imp 4670 89
all 4671
imp 4672 89
= 4669 4659
imp 4674 89
all 4675
imp 4676 89
+ 17 629
+ 4678 1
= 4679 4678
imp 4680 89
all 4681
imp 4682 89
= 4679 5
imp 4684 89
all 4685
imp 4686 89
imp 4687 4687
imp 4683 4688
+ 127 800
+ 4690 1
= 4691 17
imp 4692 89
all 4693
imp 4694 89
= 4691 5
imp 4696 89
all 4697
imp 4698 89
imp 123 4699
imp 4695 4700
all 4701
spec 140 4658 2396
spec 4702 4658 4703
spec 4689 2180 4704
= 4658 4658
imp 4660 4687
spec 125 4658 2396
spec 4707 4658 4708
mp 4706 4709 4666
mp 4677 4705 4710
+ 2123 622
+ 4712 1
= 4713 3841
imp 4714 89
all 4715
imp 4716 89
= 4669 4712
imp 4718 89
all 4719
imp 4720 89
+ 2123 629
= 4679 4722
imp 4723 89
all 4724
imp 4725 89
+ 4722 1
= 4727 5
imp 4728 89
all 4729
imp 4730 89
imp 4731 4687
imp 4726 4732
+ 2123 285
spec 4702 4734 4703
spec 4733 2180 4735
+ 2123 5
= 4679 4737
imp 4738 89
all 4739
imp 4740 89
imp 4637 4741
imp 4386 4742
+ 127 17
+ 4744 1
= 4745 4737
imp 4746 89
all 4747
imp 4748 89
imp 123 4749
imp 3759 4750
all 4751
spec 159 1 2396
spec 158 2123 4753
spec 4752 285 4754
spec 4743 285 4755
= 127 1
imp 4757 745
spec 125 17 2396
spec 4758 285 4759
mp 4432 4760 2396
mp 4410 2396 4761
mp 2178 4756 4762
mp 4628 4763 4643
mp 4721 4736 4764
= 4734 2180
= 4712 1
imp 4767 4731
spec 125 4734 2396
spec 4768 2180 4769
+ 51 285
+ 51 4771
+ 51 4772
= 1 3841
= 3841 1
+ 285 2497
+ 622 2497
= 4777 1
+ 285 2496
+ 51 4779
+ 622 2496
+ 51 4781
= 4782 246
= 4781 1
+ 285 51
+ 51 4785
+ 622 51
+ 51 4787
= 4788 246
+ 1 622
= 4624 4790
spec 15 285 2396
spec 4791 51 4792
refl 4786
law 4794
subst 4789 4785 4771 4793 4795
+ 622 246
+ 51 4624
= 4797 4798
+ 629 8
+ 5 4633
= 4800 4801
all 4802
spec 34 285 2396
spec 4803 51 4804
spec 4799 51 4805
subst 4784 4786 4772 4796 4806
refl 4780
law 4808
subst 4783 4779 4772 4807 4809
spec 4799 2496 4805
subst 4778 4780 4773 4810 4811
= 3841 4624
refl 2180
law 4814
subst 4813 2123 2497 2628 4815
subst 4775 4776 4773 4812 4816
subst 4774 2180 4773 4817 4815
+ 2497 285
+ 2497 622
= 4820 1
+ 2496 285
+ 51 4822
+ 2496 622
+ 51 4824
= 4825 246
spec 2555 285 2561
refl 4823
law 4828
subst 4826 4822 4772 4827 4829
spec 2568 285 2569
subst 4821 4823 4773 4830 4831
= 4712 4790
refl 4734
law 4834
subst 4833 2123 2497 2628 4835
subst 4767 4819 4773 4832 4836
subst 4767 4773 2180 4818 4837
mp 4766 4770 4838
mp 4717 4765 4839
mp 4673 4711 4840
subst 3910 4658 5 4668 4841
mp 4391 4657 4842
intro 4843
mp 4429 2396 2396
mp 4431 4845 2396
mp 4432 4844 4846
mp 4400 2396 4847
intro 4848
subst 1690 17 1070 2396 4464
= 4521 1070
imp 4851 89
all 4852
imp 4853 89
imp 4854 2160
imp 4525 4386
imp 4856 4392
imp 4857 89
imp 4858 89
imp 4855 4859
imp 4860 89
= 4521 51
imp 4862 89
all 4863
imp 4864 89
imp 4865 1202
spec 196 1070 2396
imp 355 4533
imp 4865 4868
spec 4568 51 4569
spec 4869 1070 4870
mp 4865 4871 2396
mp 2756 4872 2782
mp 4854 4867 4873
intro 4874
dne 4875
intro 4876
mp 4866 2396 4877
imp 1169 4533
imp 4854 4879
spec 4568 1070 4569
spec 4880 1070 4881
mp 4854 4882 2396
spec 107 1070 2396
mp 1402 4883 4884
mp 4854 4867 4885
intro 4886
dne 4887
intro 4888
mp 4855 2396 4889
intro 2396
mp 4856 2396 4891
= 4521 3841
imp 4893 89
all 4894
imp 4895 89
imp 4533 136
imp 3759 4897
= 143 17
imp 4899 89
all 4900
imp 4901 89
imp 123 745
imp 4902 4903
all 4904
spec 140 5 2396
spec 4905 2123 4906
spec 4898 2180 4907
mp 4386 4908 2396
spec 4894 285 2396
mp 4766 4910 4838
intro 4911
mp 4896 4909 4912
mp 4391 4892 4913
intro 4914
mp 4858 4890 4915
intro 4916
mp 4861 4878 4917
intro 4918
subst 4462 1070 17 4850 4919
intro 4920
+ 1 1070
+ 5 1070
= 4923 1
= 4923 8
refl 4922
law 4926
subst 4925 1070 17 4850 4927
subst 4924 42 5 4663 4928
+ 4923 1
= 4930 2123
imp 4931 89
all 4932
imp 4933 89
= 4930 4923
imp 4935 89
all 4936
imp 4937 89
+ 17 1070
+ 4939 1
= 4940 4939
imp 4941 89
all 4942
imp 4943 89
= 4940 5
imp 4945 89
all 4946
imp 4947 89
imp 4948 4948
imp 4944 4949
+ 127 1070
+ 4951 1
= 4952 17
imp 4953 89
all 4954
imp 4955 89
= 4952 5
imp 4957 89
all 4958
imp 4959 89
imp 123 4960
imp 4956 4961
all 4962
spec 140 4922 2396
spec 4963 4922 4964
spec 4950 2123 4965
= 4922 4922
imp 4924 4948
spec 125 4922 2396
spec 4968 4922 4969
mp 4967 4970 4927
mp 4938 4966 4971
+ 4542 1
= 4973 2123
imp 4974 89
all 4975
imp 4976 89
= 4930 4542
imp 4978 89
all 4979
imp 4980 89
= 4940 4542
imp 4982 89
all 4983
imp 4984 89
= 4973 5
imp 4986 89
all 4987
imp 4988 89
imp 4989 4948
imp 4985 4990
spec 4963 4542 4964
spec 4991 2123 4992
= 4940 2490
imp 4994 89
all 4995
imp 4996 89
imp 1169 4997
imp 2160 4998
= 4745 2490
imp 5000 89
all 5001
imp 5002 89
imp 123 5003
imp 3770 5004
all 5005
spec 158 51 4753
spec 5006 1070 5007
spec 4999 1070 5008
spec 4758 1070 4759
mp 4430 5010 2396
mp 4405 2396 5011
mp 2169 5009 5012
mp 1402 5013 4884
mp 4981 4993 5014
imp 4545 4989
spec 125 4542 2396
spec 5016 2123 5017
mp 4543 5018 4552
mp 4977 5015 5019
mp 4934 4972 5020
subst 2178 4922 5 4929 5021
mp 4386 4921 5022
mp 4400 2396 5023
intro 5024
mp 4431 4849 5025
intro 5026
dne 5027
mp 4400 2396 5028
intro 5029
= 672 51
imp 5031 89
all 5032
imp 5033 89
imp 5034 206
= 672 1070
imp 5036 89
all 5037
imp 5038 89
imp 5039 2169
imp 3582 2178
imp 5041 3911
imp 5042 89
imp 5043 89
imp 5040 5044
imp 5045 89
imp 5046 89
imp 5035 5047
imp 5048 89
subst 1387 5 51 2396 4662
= 51 0
imp 4438 5051
= 246 51
imp 5053 89
all 5054
imp 5055 89
imp 4443 5056
imp 4448 4529
= 246 3906
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5058 5063
imp 5064 89
imp 5065 89
imp 5057 5066
imp 5067 89
imp 5068 89
imp 5052 5069
imp 5070 89
subst 1690 17 51 2396 4464
imp 1402 5056
imp 3931 4529
= 246 3841
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5074 5079
imp 5080 89
imp 5081 89
imp 5073 5082
imp 5083 89
= 1071 51
imp 5085 89
all 5086
imp 5087 89
imp 5088 5051
spec 196 51 2396
imp 355 1169
imp 5088 5091
spec 4599 51 4600
spec 5092 51 5093
mp 5088 5094 2396
spec 107 51 2396
mp 5056 5095 5096
mp 5088 5090 5097
intro 5098
dne 5099
intro 5100
mp 5089 2396 5101
intro 5096
mp 5073 2396 5103
intro 4554
mp 5074 2396 5105
spec 4535 2180 4540
mp 4529 5107 4554
mp 4896 5108 4912
mp 5078 5106 5109
intro 5110
mp 5081 5104 5111
intro 5112
mp 5084 5102 5113
intro 5114
subst 5071 51 17 5072 5115
subst 5049 51 5 5050 5116
intro 5117
+ 5 127
= 5119 1
+ 0 17
+ 0 127
= 5122 1
spec 3 17 2396
subst 5123 17 51 2396 5124
+ 1 127
= 5119 5126
refl 42
law 5128
subst 5127 1 0 2396 5129
subst 5120 5121 51 5125 5130
subst 1911 42 51 5131 2396
mp 1301 5118 5132
intro 5133
spec 4758 51 4759
mp 4428 5135 2396
mp 3770 2396 5136
mp 206 5134 5137
mp 4400 2396 5138
intro 5139
mp 4429 5030 5140
intro 5141
dne 5142
intro 5143
= 1071 629
imp 5145 89
all 5146
imp 5147 89
= 59 800
imp 5149 89
all 5150
imp 5151 89
= 1 629
imp 1171 5153
imp 5152 5154
all 5155
imp 5156 89
imp 5148 5157
imp 5158 89
= 7 2209
imp 5160 89
all 5161
imp 5162 89
= 59 2209
imp 5164 89
all 5165
imp 5166 89
imp 2105 3936
imp 1171 5168
imp 5167 5169
imp 5163 5170
imp 5159 5171
spec 2111 285 2396
spec 5172 17 5173
mp 3942 5174 2396
mp 2134 5175 2396
mp 2138 5176 2396
mp 4434 5144 5177
intro 5178
mp 4420 2396 2396
intro 5180
intro 5181
mp 4422 2396 5182
intro 5183
dne 5184
mp 4420 5179 5185
intro 5186
mp 2138 2396 2396
intro 5188
intro 5189
mp 4422 2396 5190
intro 5191
dne 5192
mp 2138 5187 5193
intro 5194
mp 4423 2396 2396
intro 5196
intro 5197
mp 4425 2396 5198
intro 5199
dne 5200
mp 4423 5195 5201
intro 5202
mp 4425 2396 3565
intro 5204
dne 5205
mp 603 5203 5206
intro 5207
mp 202 2396 2396
mp 4426 5208 5209
mp 4400 2396 5210
intro 5211
subst 1387 5 1 2396 4662
imp 4381 2169
imp 2272 2178
imp 5215 3846
imp 5216 89
imp 5217 89
imp 5214 5218
imp 5219 89
imp 4376 206
= 128 409
imp 5222 89
all 5223
imp 5224 89
= 143 671
imp 5226 89
all 5227
imp 5228 89
imp 2459 745
imp 5229 5230
+ 285 1
= 5232 17
imp 5233 89
all 5234
imp 5235 89
= 5232 5
imp 5237 89
all 5238
imp 5239 89
imp 123 5240
imp 5236 5241
all 5242
spec 140 17 2396
spec 5243 183 5244
spec 5231 51 5245
spec 117 17 2396
mp 5225 5246 5247
mp 4376 5248 2396
mp 3770 2396 5249
intro 5250
mp 5221 2396 5251
spec 5231 1070 5245
mp 5225 5253 5247
mp 4381 5254 2396
mp 4405 2396 5255
intro 5256
mp 5214 2396 5257
spec 5231 285 5245
mp 5225 5259 5247
mp 2272 5260 2396
mp 4410 2396 5261
intro 5262
mp 5215 2396 5263
mp 3845 5264 2396
intro 5265
mp 5217 5258 5266
intro 5267
mp 5220 5252 5268
intro 5269
subst 5049 1 5 5213 5270
mp 4400 2396 5271
intro 5272
mp 202 5212 5273
intro 5274
dne 5275
intro 5276
= 184 1017
imp 5278 89
all 5279
imp 5280 89
+ 1022 17
= 285 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
= 672 2209
imp 5290 89
all 5291
imp 5292 89
= 184 3584
imp 5294 89
all 5295
imp 5296 89
+ 3589 17
= 622 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
= 1801 2209
imp 5306 89
all 5307
imp 5308 89
= 1 5119
imp 5310 89
imp 5309 5311
imp 5312 89
imp 5313 89
imp 470 5314
imp 5315 89
imp 1179 5316
imp 3612 5317
imp 5305 5318
imp 5293 5319
= 3364 2933
imp 5321 89
all 5322
imp 5323 89
= 1768 2933
imp 5325 89
all 5326
imp 5327 89
imp 3678 89
imp 5328 5329
imp 5330 89
imp 5331 89
imp 3669 5332
imp 5333 89
imp 1179 5334
imp 3665 5335
imp 3649 5336
imp 5324 5337
all 5338
imp 3718 3961
imp 3703 5340
imp 3951 5341
all 5342
all 5343
spec 5344 17 2396
spec 5339 1 5345
spec 5320 5 5346
mp 2134 5347 2396
mp 734 5348 2396
mp 5289 5349 2396
mp 4427 5277 5350
intro 5351
mp 3845 2396 2396
intro 5353
intro 5354
mp 4412 2396 5355
intro 5356
dne 5357
mp 3845 5352 5358
intro 5359
mp 4411 2396 2396
intro 5361
intro 5362
mp 4412 2396 5363
intro 5364
dne 5365
mp 4411 5360 5366
intro 5367
mp 4413 2396 2396
intro 5369
intro 5370
mp 4415 2396 5371
intro 5372
dne 5373
mp 4413 5368 5374
intro 5375
mp 4406 2396 2396
intro 5377
intro 5378
mp 4415 2396 5379
intro 5380
dne 5381
mp 4406 5376 5382
intro 5383
mp 4416 2396 2396
intro 5385
intro 5386
mp 4418 2396 5387
intro 5388
dne 5389
mp 4416 5384 5390
intro 5391
mp 4401 2396 2396
intro 5393
intro 5394
mp 4418 2396 5395
intro 5396
dne 5397
mp 4401 5392 5398
intro 5399
= 128 2130
imp 5401 89
all 5402
imp 5403 89
= 143 2209
imp 5405 89
all 5406
imp 5407 89
= 7 3584
imp 5409 89
all 5410
imp 5411 89
+ 3589 5
= 622 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5412 5418
imp 5419 89
= 143 51
imp 5421 89
all 5422
imp 5423 89
imp 5424 206
= 143 1070
imp 5426 89
all 5427
imp 5428 89
imp 5429 2169
= 143 629
imp 5431 89
all 5432
imp 5433 89
imp 5434 2178
imp 5435 3911
imp 5436 89
imp 5437 89
imp 5430 5438
imp 5439 89
imp 5440 89
imp 5425 5441
imp 5442 89
imp 5420 5443
imp 5408 5444
spec 5445 1 2396
spec 5231 2152 5245
mp 5225 5447 5247
mp 2134 5448 2396
mp 5404 5446 5449
mp 734 5450 2396
mp 4419 5400 5451
mp 4400 2396 5452
intro 5453
gen 5454
mp 4342 4372 5455
intro 5456
dne 5457
intro 5458
mp 4083 5459 2396
intro 5460
intro 5461
gen 5462
intro 5463
gen 5464
mp 4107 4340 5465
intro 5466
intro 5467
intro 5468
intro 5469
gen 5470
gen 5471
gen 5472
mp 2204 4079 5473
intro 5474
= 2440 17
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
= 2440 69
imp 5481 89
all 5482
imp 5483 89
= 2440 5
imp 5485 89
all 5486
imp 5487 89
imp 5484 5488
imp 5488 5484
imp 5490 89
imp 5489 5491
imp 1406 2068
all 5493
imp 478 1170
imp 394 5495
all 5496
= 59 161
imp 5498 89
all 5499
imp 5500 89
imp 5501 394
imp 394 5501
imp 5503 89
imp 5502 5504
imp 5505 89
imp 5497 5506
all 5507
spec 2094 5 2396
spec 5508 1 5509
spec 2092 1070 5510
= 2440 127
imp 5512 89
all 5513
imp 5514 89
mp 1410 2396 2396
intro 5516
intro 5517
mp 1412 2396 5518
intro 5519
dne 5520
spec 1409 1 5521
mp 1406 5522 2396
mp 1171 5523 2396
subst 607 1 1070 5524 2396
mp 5515 2396 5525
intro 5526
dne 5527
intro 5528
intro 5529
gen 5530
mp 5494 5511 5531
mp 5489 2396 2396
intro 5533
intro 5534
mp 5492 5532 5535
intro 5536
dne 5537
mp 5484 5538 2396
= 17 127
mp 3865 2396 2396
intro 5541
intro 5542
mp 3867 2396 5543
intro 5544
dne 5545
spec 3864 17 5546
mp 2012 5547 2396
mp 4429 5548 2396
intro 5549
spec 2010 1 2396
= 1070 208
imp 5552 89
all 5553
= 1070 0
imp 5555 89
spec 213 1070 2396
= 0 1070
= 0 1
imp 5559 89
imp 355 5560
spec 204 0 2396
spec 5561 1070 5562
mp 2756 5563 2782
subst 1407 1070 0 2396 2779
mp 5558 5564 5565
intro 5566
mp 5556 5557 5567
= 163 142
* 163 208
* 142 208
= 5570 5571
* 161 208
* 285 208
= 5573 5574
= 161 285
imp 5575 5576
* 285 127
* 5578 208
= 5579 236
= 5578 5
imp 5580 5581
all 5582
spec 244 163 2396
spec 5583 142 5584
spec 5577 1 5585
* 161 1
= 5587 1768
* 161 1070
= 5589 1
* 127 2425
* 142 1070
* 142 2096
= 5593 1
= 1895 1
= 2152 1
+ 142 142
* 285 1070
= 1 5598
= 5598 1
* 142 2496
* 285 2496
= 5602 1
* 142 51
+ 5604 5604
* 285 51
+ 5606 5606
= 5607 1
+ 142 5604
+ 285 5606
= 5610 5232
spec 53 142 2396
refl 5609
law 5613
subst 5611 5604 142 5612 5614
+ 1 5606
= 5607 5616
refl 5605
law 5618
subst 5617 5604 142 5612 5619
subst 5608 5609 5597 5615 5620
* 285 246
+ 5606 1768
= 5622 5623
* 622 8
* 622 5
* 622 1
+ 5626 5627
= 5625 5628
all 5629
spec 74 142 2396
spec 5630 51 5631
spec 5624 51 5632
subst 5603 5605 5597 5621 5633
= 5598 1768
refl 5592
law 5636
subst 5635 1070 2496 2623 5637
subst 5600 5601 5597 5634 5638
subst 5599 5592 5597 5639 5637
* 2496 142
* 2496 285
= 5642 1
+ 4251 4251
* 51 285
+ 5645 5645
= 5646 1
+ 142 4251
+ 285 5645
= 5649 5232
spec 56 142 2396
refl 5648
law 5652
subst 5650 4251 142 5651 5653
+ 1 5645
= 5646 5655
refl 5644
law 5657
subst 5656 4251 142 5651 5658
subst 5647 5648 5597 5654 5659
spec 2819 142 2825
subst 5643 5644 5597 5660 5661
* 1 285
= 2152 5663
refl 2230
law 5665
subst 5664 1070 2496 2623 5666
subst 5596 5641 5597 5662 5667
subst 5596 5597 5592 5640 5668
subst 5595 2230 5592 5669 2396
= 5593 1801
refl 5591
law 5672
subst 5671 2425 17 2396 5673
subst 5594 459 5592 5670 5674
* 5 127
+ 5676 5676
= 1 5593
* 127 3220
* 142 3185
= 5680 1
+ 163 163
+ 161 161
= 5683 1
+ 5676 163
+ 2031 161
+ 2031 1
= 5686 5687
* 1 142
= 1801 5689
spec 66 127 2396
spec 5690 5 5691
refl 5685
law 5693
subst 5688 163 5676 5692 5694
+ 1 161
= 5683 5696
refl 5682
law 5698
subst 5697 163 5676 5692 5699
subst 5684 5685 5677 5695 5700
* 142 25
+ 161 1801
= 5702 5703
* 285 8
+ 1766 1768
= 5705 5706
all 5707
spec 74 127 2396
spec 5708 5 5709
spec 5704 5 5710
subst 5681 5682 5677 5701 5711
subst 5671 2425 3220 3292 5673
subst 5594 5679 5677 5712 5713
subst 5678 5591 5677 5714 5673
* 5676 2496
* 2031 2496
= 5717 1
* 5676 51
+ 5719 5719
* 2031 51
+ 5721 5721
= 5722 1
+ 5676 5719
+ 2031 5721
= 5725 5687
spec 53 5676 2396
refl 5724
law 5728
subst 5726 5719 5676 5727 5729
+ 1 5721
= 5722 5731
refl 5720
law 5733
subst 5732 5719 5676 5727 5734
subst 5723 5724 5677 5730 5735
* 2031 246
* 2031 1
+ 5721 5738
= 5737 5739
* 127 285
* 5741 8
* 5741 5
* 5741 1
+ 5743 5744
= 5742 5745
all 5746
spec 74 5676 2396
spec 5747 51 5748
spec 5740 51 5749
subst 5718 5720 5677 5736 5750
* 5676 1070
* 2031 1070
= 5753 5738
refl 5752
law 5755
subst 5754 1070 2496 2623 5756
* 1 1070
= 5589 5758
* 163 1070
refl 5760
law 5761
subst 5759 163 5676 5692 5762
subst 5590 5752 5716 5757 5763
subst 5590 5716 5677 5751 5764
subst 5590 5677 5591 5715 5765
subst 5590 5591 5592 5675 5766
subst 5588 1070 208 2396 5767
mp 5572 5586 5768
mp 5569 2396 5769
intro 5770
gen 5771
mp 5554 5568 5772
intro 5773
dne 5774
mp 897 5551 5775
intro 5776
mp 2012 5550 5777
mp 5540 2396 5778
intro 5779
gen 5780
mp 5487 5539 5781
intro 5782
dne 5783
intro 5784
= 1 69
refl 59
law 5787
subst 5786 59 2096 2396 5788
= 2096 2096
= 2440 2985
imp 5791 89
spec 5792 17 2396
refl 2096
law 5794
mp 5790 5793 5795
intro 5796
subst 5488 2096 59 5789 5797
mp 5484 5785 5798
mp 1949 2396 5799
intro 5800
= 17 2985
= 775 2230
imp 5803 89
all 5804
imp 5805 89
imp 4757 89
imp 2459 5807
spec 204 17 2396
spec 5808 2985 5809
mp 5806 5810 2396
= 2425 2440
subst 5812 1 127 2396 2793
= 1 2425
subst 5814 2440 17 2396 2793
subst 4757 2440 2985 5813 5815
mp 5802 5811 5816
intro 5817
spec 3864 1 5546
mp 607 5819 2396
mp 1171 5820 2396
mp 1690 5818 5821
mp 89 2396 5822
intro 5823
* 1070 51
= 5825 1
* 2496 51
= 5827 1
+ 1239 1239
= 5829 1
+ 51 1239
= 5831 246
spec 56 51 2396
refl 5831
law 5834
subst 5832 1239 51 5833 5835
+ 1 1239
= 5829 5837
refl 5829
law 5839
subst 5838 1239 51 5833 5840
subst 5830 5831 2496 5836 5841
spec 2819 51 2825
subst 5828 5829 2496 5842 5843
= 5825 52
refl 5825
law 5846
subst 5845 1070 2496 2623 5847
subst 5826 5827 2496 5844 5848
subst 5826 2496 1070 2780 5849
subst 5812 1 51 2396 2793
subst 2788 5825 1070 5850 5851
subst 4757 2440 1070 5852 5815
mp 4430 2396 5853
mp 89 2396 5854
intro 5855
mp 1171 5824 5856
intro 5857
dne 5858
intro 5859
= 64 127
spec 605 5 2396
* 5 17
= 5863 142
* 5863 208
= 5865 5571
* 2036 208
= 5867 5574
= 2036 285
imp 5868 5869
* 127 142
* 5871 208
= 5872 236
= 5871 5
imp 5873 5874
all 5875
spec 244 5863 2396
spec 5876 142 5877
spec 5870 1 5878
* 2036 1
= 5880 1768
* 2036 1070
= 5882 1
* 2425 17
* 2096 127
= 5885 1
* 1 127
= 5885 5887
refl 5884
law 5889
subst 5888 2425 127 2396 5890
subst 5886 459 5592 5670 5891
+ 5863 5863
= 1 5885
* 3220 17
* 3185 1
+ 70 70
= 5896 5897
* 150 1
+ 364 59
= 5899 5900
all 5901
spec 80 5 2396
spec 5902 5 5903
spec 5898 17 5904
subst 5888 2425 3220 3292 5890
subst 5886 5895 5893 5905 5906
subst 5894 5884 5893 5907 5890
* 5863 2496
* 2036 2496
= 5910 1
* 5863 51
+ 5912 5912
* 2036 51
+ 5914 5914
= 5915 1
+ 5863 5912
+ 2036 5914
+ 2036 1
= 5918 5919
spec 53 5863 2396
refl 5917
law 5922
subst 5920 5912 5863 5921 5923
+ 1 5914
= 5915 5925
refl 5913
law 5927
subst 5926 5912 5863 5921 5928
subst 5916 5917 5893 5924 5929
* 2036 246
+ 5914 5880
= 5931 5932
* 5871 8
* 5871 5
* 5871 1
+ 5935 5936
= 5934 5937
all 5938
spec 74 5863 2396
spec 5939 51 5940
spec 5933 51 5941
subst 5911 5913 5893 5930 5942
= 5882 5880
* 5863 1070
refl 5945
law 5946
subst 5944 1070 2496 2623 5947
subst 5883 5909 5893 5943 5948
subst 5883 5893 5884 5908 5949
subst 5883 5884 5592 5892 5950
subst 5881 1070 208 2396 5951
mp 5866 5879 5952
mp 5864 2396 5953
intro 5954
gen 5955
mp 5554 5568 5956
intro 5957
dne 5958
mp 5861 5862 5959
intro 5960
mp 607 5860 5961
mp 89 2396 5962
intro 5963
gen 5964
mp 5478 2396 5965
intro 5966
dne 5967
intro 5968
dne 5969
mp 1949 2396 5970
intro 5971
mp 5480 5801 5972
intro 5973
dne 5974
mp 1949 2396 5975
intro 5976
gen 5977
mp 2103 2396 5978
intro 5979
dne 5980
intro 5981
intro 5982
intro 5983
intro 5984
intro 5985
gen 5986
gen 5987
mp 2112 5475 5988
intro 5989
imp 2040 394
imp 394 2040
imp 5992 89
imp 5991 5993
= 59 5871
imp 5995 89
all 5996
imp 5997 89
imp 5998 526
imp 526 5998
imp 6000 89
imp 5999 6001
imp 6002 89
imp 5497 6003
imp 5501 607
imp 607 5501
imp 6006 89
imp 6005 6007
imp 6008 89
imp 2070 6009
all 6010
spec 2082 5 2396
spec 6011 17 6012
spec 6004 1 6013
mp 2086 6014 2396
mp 5991 2396 2396
intro 6016
intro 6017
mp 5994 6015 6018
intro 6019
dne 6020
= 364 5887
spec 66 17 2396
spec 6022 5 6023
subst 1201 69 5863 6024 2396
mp 2040 6021 6025
intro 6026
mp 2087 2396 6027
= 1 459
refl 69
law 6030
subst 6029 69 5863 6024 6031
= 70 163
imp 6033 89
all 6034
imp 6035 89
imp 900 6036
spec 375 1 2396
spec 374 5 6038
spec 6037 17 6039
mp 394 6040 2396
subst 1201 5863 69 6032 6041
intro 6042
mp 2088 6028 6043
intro 6044
intro 6045
gen 6046
gen 6047
gen 6048
mp 2095 5990 6049
intro 6050
* 17 51
spec 53 17 2396
= 59 163
imp 6054 89
all 6055
imp 6056 89
imp 526 1513
imp 394 6058
all 6059
imp 6060 89
imp 2055 6061
imp 6062 89
imp 6063 89
imp 97 6064
imp 6065 89
= 55 127
imp 6067 89
all 6068
imp 6069 89
imp 607 1513
imp 526 6071
all 6072
imp 6073 89
imp 6070 6074
imp 6075 89
imp 6076 89
imp 2055 6077
imp 6078 89
= 59 1895
imp 6080 89
all 6081
imp 6082 89
= 59 5604
imp 6084 89
all 6085
imp 6086 89
imp 6083 6087
imp 5501 6088
imp 6079 6089
= 55 142
imp 6091 89
all 6092
imp 6093 89
imp 478 1513
imp 607 6095
all 6096
imp 6097 89
imp 6094 6098
imp 6099 89
imp 6100 89
imp 6070 6101
imp 6102 89
= 59 6052
imp 6104 89
all 6105
imp 6106 89
imp 2035 6107
imp 2040 6108
imp 6103 6109
all 6110
imp 2016 607
imp 478 6112
all 6113
imp 6114 89
imp 2008 6115
imp 6116 89
imp 6117 89
imp 2012 6118
imp 6119 89
imp 2030 2040
imp 2035 6121
imp 6120 6122
all 6123
all 6124
spec 2047 1 2396
spec 2046 5 6126
spec 6125 51 6127
spec 6111 17 6128
spec 6090 1 6129
spec 2066 1 2396
spec 2065 5 6131
mp 2070 6132 2396
mp 6066 6130 6133
= 3287 70
spec 6055 17 2396
= 1 163
spec 6022 1 6023
refl 70
law 6139
subst 6137 70 3287 6138 6140
mp 6135 6136 6141
intro 6142
mp 6057 6134 6143
mp 2074 6144 2396
subst 1201 6052 17 6053 6145
intro 6146
mp 2075 2396 6147
= 70 142
imp 6149 89
all 6150
imp 6151 89
= 70 1799
imp 6153 89
all 6154
imp 6155 89
imp 6152 6156
spec 374 17 6038
spec 6157 5 6158
mp 526 6159 2396
intro 6160
mp 2076 6148 6161
intro 6162
intro 6163
gen 6164
gen 6165
gen 6166
mp 2083 6051 6167
intro 6168
spec 97 5 2396
mp 2055 2396 6170
spec 97 1 2396
mp 97 2396 6172
spec 1538 1 2396
spec 1537 51 6174
imp 607 2068
spec 6176 1 2396
mp 526 6177 2396
mp 394 6178 2396
mp 1170 6175 6179
intro 6180
intro 6181
gen 6182
mp 2058 6173 6183
intro 6184
mp 2061 6171 6185
intro 6186
intro 6187
gen 6188
gen 6189
mp 2067 6169 6190
intro 6191
* 127 622
= 59 6193
imp 6194 89
all 6195
imp 6196 89
= 59 5741
imp 6198 89
all 6199
imp 6200 89
* 142 629
= 59 6202
imp 6203 89
all 6204
imp 6205 89
* 142 622
= 59 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 394
imp 6206 6212
all 6213
imp 6214 89
imp 6201 6215
imp 6216 89
imp 6217 89
imp 6197 6218
imp 6219 89
imp 6220 89
all 6221
* 285 800
= 59 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 1727
all 6228
imp 6229 89
imp 394 6230
imp 6231 89
imp 6232 89
imp 6206 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
* 5 142
spec 1988 6239 2396
spec 6238 5676 6240
= 70 5871
imp 6242 89
all 6243
imp 6244 89
= 364 5741
imp 6246 89
all 6247
imp 6248 89
= 364 6193
imp 6250 89
all 6251
imp 6252 89
mp 6217 2396 2396
intro 6254
intro 6255
mp 6219 2396 6256
intro 6257
dne 6258
mp 6214 2396 2396
intro 6260
intro 6261
mp 6216 6259 6262
intro 6263
dne 6264
spec 6213 17 6265
= 2026 2026
spec 6251 285 2396
refl 2026
law 6269
mp 6267 6268 6270
intro 6271
mp 6253 6266 6272
= 2031 2031
spec 6247 142 2396
refl 2031
law 6276
mp 6274 6275 6277
intro 6278
mp 6249 6273 6279
* 142 285
= 364 6281
imp 6282 89
all 6283
imp 6284 89
= 70 6281
imp 6286 89
all 6287
imp 6288 89
= 1801 5
imp 6290 89
all 6291
imp 6292 89
imp 1227 6293
imp 1826 6294
= 1768 17
imp 6296 89
all 6297
imp 6298 89
= 1768 5
imp 6300 89
all 6301
imp 6302 89
imp 1201 6303
imp 6299 6304
all 6305
spec 1231 17 2396
spec 6306 5 6307
spec 6295 5871 6308
= 364 6207
imp 6310 89
all 6311
imp 6312 89
= 364 6202
imp 6314 89
all 6315
imp 6316 89
* 285 629
= 59 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 526
imp 6227 6323
= 70 6207
imp 6325 89
all 6326
imp 6327 89
all 6324
imp 6329 89
imp 6328 6330
= 70 6202
imp 6332 89
all 6333
imp 6334 89
imp 6331 89
imp 6336 89
imp 6335 6337
mp 6336 2396 2396
intro 6339
intro 6340
mp 6338 2396 6341
intro 6342
dne 6343
mp 6329 2396 2396
intro 6345
intro 6346
mp 6331 6344 6347
intro 6348
dne 6349
spec 6324 17 6350
mp 6317 6351 2396
mp 6313 6352 2396
mp 368 6309 6353
* 285 622
= 59 6355
imp 6356 89
all 6357
imp 6358 89
* 285 17
* 6360 1
= 6361 1766
imp 6362 89
all 6363
imp 6364 89
imp 1201 6365
* 622 17
* 6367 1
= 6368 5626
imp 6369 89
all 6370
imp 6371 89
imp 1201 6372
all 6373
spec 1997 127 2396
spec 6374 1 6375
spec 6366 142 6376
imp 3935 2016
imp 5152 6378
= 1768 622
imp 6380 89
all 6381
imp 6382 89
all 6379
imp 6384 89
imp 6383 6385
= 1768 629
imp 6387 89
all 6388
imp 6389 89
imp 6386 89
imp 6391 89
imp 6390 6392
mp 6391 2396 2396
intro 6394
intro 6395
mp 6393 2396 6396
intro 6397
dne 6398
mp 6384 2396 2396
intro 6400
intro 6401
mp 6386 6399 6402
intro 6403
dne 6404
spec 6379 1 6405
* 1799 1
= 6407 6202
imp 6408 89
all 6409
imp 6410 89
imp 1948 89
= 142 0
imp 6413 89
imp 6365 1201
imp 6414 6415
= 285 0
imp 6417 89
imp 6372 1201
imp 6418 6419
all 6420
spec 2003 127 2396
spec 6421 1 6422
spec 6416 622 6423
mp 6412 6424 2396
= 1 1799
refl 364
law 6427
subst 6426 364 5 2396 6428
mp 6335 2396 2396
intro 6430
intro 6431
mp 6338 2396 6432
intro 6433
dne 6434
subst 6227 5 364 6429 6435
mp 6411 6425 6436
mp 3935 6406 6437
= 6407 6207
imp 6439 89
all 6440
imp 6441 89
spec 6416 285 6423
mp 6412 6443 2396
mp 6328 2396 2396
intro 6445
intro 6446
mp 6331 6344 6447
intro 6448
dne 6449
subst 6322 5 364 6429 6450
mp 6442 6444 6451
mp 2016 6438 6452
mp 478 6377 6453
subst 6359 364 5 2396 6454
mp 6289 6354 6455
mp 6285 2396 6456
intro 6457
gen 6458
mp 1226 6280 6459
intro 6460
dne 6461
mp 6245 2396 6462
intro 6463
gen 6464
mp 6222 6241 6465
intro 6466
dne 6467
mp 2040 2396 6468
intro 6469
= 1 2036
= 5887 0
subst 1387 5 0 2396 4662
spec 49 17 2396
subst 6472 0 5 6473 6474
refl 5863
law 6476
subst 6471 5863 0 6475 6477
spec 102 1 2396
subst 1201 0 5863 6478 6479
mp 2040 2396 6480
intro 6481
mp 1203 6470 6482
intro 6483
dne 6484
intro 6485
intro 6486
intro 6487
gen 6488
gen 6489
gen 6490
gen 6491
gen 6492
mp 2048 6192 6493
intro 6494
spec 366 1 2396
= 142 208
imp 6497 89
all 6498
spec 213 127 2396
mp 6412 6500 2396
= 163 17
= 5570 235
* 127 208
= 5573 6504
= 161 127
imp 6505 6506
spec 5583 17 5584
spec 6507 1 6508
= 5587 364
* 161 285
= 6511 1
* 1895 5
* 285 142
* 6514 17
= 6515 1
= 1768 5663
spec 66 142 2396
spec 6517 17 6518
subst 6516 161 2031 6519 2396
* 5 5871
= 1 6515
* 6281 17
= 6523 1
* 127 6239
* 142 2026
= 6526 1
* 5676 142
* 17 1801
= 5738 6529
* 163 1
* 127 59
= 6531 6532
all 6533
spec 86 5 2396
spec 6534 127 6535
spec 6530 142 6536
* 163 142
= 6511 5663
refl 6538
law 6540
subst 6539 163 5676 5692 6541
= 1 6511
* 142 70
= 5587 6544
* 1766 1
* 285 59
= 6546 6547
all 6548
spec 86 127 2396
spec 6549 5 6550
spec 6545 142 6551
subst 6543 6538 6525 6552 6541
subst 6527 6538 6528 6542 6553
subst 6527 6528 6521 6537 6554
* 127 1799
* 142 6360
= 6557 1801
spec 6517 5 6518
refl 6556
law 6560
subst 6558 1799 6239 6559 6561
* 6281 1
* 142 1768
= 6563 6564
spec 6549 142 6550
spec 6565 5 6566
subst 6524 6556 6525 6562 6567
subst 6524 6525 6521 6555 6568
= 6515 3287
spec 6517 127 6518
refl 6513
law 6572
subst 6570 1895 5871 6571 6573
subst 6516 5935 6521 6569 6574
subst 6522 6513 6521 6575 6573
subst 6512 6528 6521 6537 6542
subst 6512 6521 6513 6576 6577
subst 6512 6513 2031 6520 6578
subst 6510 142 208 2396 6579
mp 6503 6509 6580
mp 6502 2396 6581
intro 6582
gen 6583
mp 6499 6501 6584
intro 6585
dne 6586
mp 1198 6496 6587
intro 6588
mp 368 2396 6589
intro 6590
gen 6591
mp 1993 2396 6592
intro 6593
dne 6594
intro 6595
intro 6596
gen 6597
gen 6598
gen 6599
mp 2004 6495 6600
intro 6601
* 1895 1
= 6603 161
imp 6604 89
all 6605
imp 6606 89
spec 6605 1 2396
= 6513 1
* 127 70
* 142 163
= 6611 1801
refl 6610
law 6613
subst 6612 70 5 2396 6614
* 1 2036
= 1 6611
= 6611 1
* 127 3287
* 142 5676
= 6620 1
* 1 459
* 5 1895
= 6623 59
spec 5690 17 5691
refl 6622
law 6626
subst 6624 459 2036 6625 6627
* 5887 17
* 6239 1
* 5 1801
= 6630 6631
spec 86 1 2396
spec 85 127 6633
spec 6632 17 6634
* 364 17
* 1799 127
= 6637 5887
spec 5690 1 5691
refl 6636
law 6640
subst 6638 364 5887 6639 6641
= 1 6637
* 142 59
= 6407 6644
spec 6549 1 6550
spec 6645 17 6646
subst 6643 6636 6619 6647 6641
subst 6621 6636 6629 6642 6648
subst 6621 6629 6622 6635 6649
subst 6621 6622 6616 6628 6650
subst 6612 70 3287 6138 6614
subst 6618 6619 6616 6651 6652
subst 6617 6610 6616 6653 6614
= 5935 1
* 17 5887
= 6525 1
* 3287 127
* 5676 1
* 5 364
= 6659 6660
spec 85 17 6633
spec 6661 127 6662
* 70 127
= 6538 5689
refl 6664
law 6666
subst 6665 70 3287 6138 6667
= 1 6538
all 6645
spec 86 17 2396
spec 6670 1 6671
spec 6533 127 6672
subst 6669 6664 6656 6673 6667
subst 6657 6664 6658 6668 6674
subst 6657 6658 6616 6663 6675
* 17 364
= 6556 364
refl 6677
law 6679
subst 6678 364 5887 6639 6680
* 127 1801
= 5936 6682
spec 6670 127 6671
spec 6683 1 6684
subst 6655 6677 6656 6681 6685
subst 6655 6656 6616 6676 6686
= 6513 64
refl 1990
law 6689
subst 6688 459 2036 6625 6690
subst 6609 5880 6616 6687 6691
subst 6609 6616 6610 6654 6692
subst 6609 6610 163 6615 6693
mp 1991 6608 6694
intro 6695
mp 6607 2396 6696
intro 6697
gen 6698
mp 1200 2396 6699
intro 6700
dne 6701
intro 6702
gen 6703
gen 6704
gen 6705
mp 1998 6602 6706
intro 6707
= 128 127
imp 6709 89
all 6710
imp 6711 89
imp 478 1727
all 6713
imp 6714 89
imp 394 6715
imp 6716 89
imp 6717 89
imp 607 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6712 6723
= 25 142
imp 6725 89
all 6726
imp 6727 89
imp 6728 1983
all 6729
spec 1986 5 2396
spec 6730 5 6731
spec 6724 1 6732
mp 3227 6733 3259
gen 6734
gen 6735
mp 1989 6708 6736
intro 6737
= 25 409
imp 6739 89
all 6740
imp 6741 89
imp 6742 1983
all 6743
all 6744
imp 1986 6745
all 6746
= 25 0
imp 6748 89
all 6749
imp 6750 89
imp 6751 1983
all 6752
all 6753
ind 1986
imp 526 1665
all 6756
imp 6757 89
imp 92 6758
imp 6759 89
imp 6760 89
imp 394 6761
imp 6762 89
spec 1981 1 2396
= 70 17
imp 6765 89
all 6766
imp 6767 89
imp 526 526
imp 394 6769
all 6770
imp 6771 89
imp 6768 6772
imp 6773 89
imp 6774 89
imp 1201 6775
imp 6776 89
spec 1522 5 2396
mp 6751 6778 2396
subst 1387 5 0 6779 4662
spec 1673 1 2396
subst 6777 0 5 6780 6781
mp 6763 6764 6782
intro 6783
intro 6784
gen 6785
gen 6786
mp 6754 6755 6787
imp 1689 1041
= 1692 17
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 533 6794
imp 6795 89
imp 603 6796
imp 6797 89
imp 6789 6798
imp 6799 89
imp 6800 89
all 6801
spec 1725 1 2396
spec 1724 5 6803
imp 1974 89
all 6805
imp 6806 89
imp 1852 89
all 6808
imp 2174 1983
imp 3839 1983
all 6811
spec 6812 1 2396
spec 6810 17 6813
= 7 671
imp 6815 89
all 6816
imp 6817 89
spec 378 1 2396
spec 377 127 6819
= 128 671
imp 6821 89
all 6822
imp 6823 89
imp 745 201
imp 1954 6825
spec 3021 17 3024
spec 6826 409 6827
mp 6797 2396 2396
intro 6829
intro 6830
mp 6799 2396 6831
intro 6832
dne 6833
= 0 17
imp 6835 89
= 2 127
imp 6837 89
all 6838
imp 6839 89
imp 5560 355
imp 112 6841
spec 225 0 2396
spec 6842 17 6843
spec 112 17 2396
mp 6840 6844 6845
subst 206 0 17 2396 4193
mp 1689 2396 6847
intro 6848
mp 6836 6846 6849
mp 603 6834 6850
mp 533 2396 2396
intro 6852
intro 6853
mp 6795 6851 6854
intro 6855
dne 6856
mp 533 6828 6857
mp 6824 6858 2396
mp 6818 6820 6859
mp 474 6814 6860
imp 2016 1836
all 6862
imp 6863 89
imp 607 6864
imp 6865 89
imp 6866 89
imp 478 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
spec 6870 1 2396
imp 6413 5540
+ 1768 127
= 6875 142
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 1894 6880
imp 6881 89
imp 3669 6882
imp 6883 89
imp 6874 6884
imp 6885 89
imp 2016 394
imp 607 6887
all 6888
imp 6889 89
imp 478 6890
imp 6891 89
imp 6892 89
imp 526 6893
imp 6894 89
imp 6895 6869
imp 6886 6896
= 5 142
imp 6417 6898
+ 5627 17
= 6900 285
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 793 6905
imp 6906 89
imp 4491 6907
imp 6908 89
imp 6899 6909
imp 6910 89
imp 3935 394
imp 526 6912
all 6913
imp 6914 89
imp 2016 6915
imp 6916 89
imp 6917 89
imp 394 6918
imp 6919 89
imp 3935 6887
all 6921
imp 6922 89
imp 478 6923
imp 6924 89
imp 6925 89
imp 2016 6926
imp 6927 89
imp 6920 6928
imp 6911 6929
all 6930
= 622 0
imp 6932 1949
= 246 629
imp 6934 89
all 6935
imp 6936 89
* 629 1
+ 6938 17
= 6939 127
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 1461 6944
imp 6945 89
imp 6937 6946
imp 6947 89
imp 6933 6948
imp 6949 89
imp 5152 394
imp 526 6951
all 6952
imp 6953 89
imp 3935 6954
imp 6955 89
imp 6956 89
imp 394 6957
imp 6958 89
imp 5152 1736
all 6960
imp 6961 89
imp 526 6962
imp 6963 89
imp 6964 89
imp 3935 6965
imp 6966 89
imp 6959 6967
imp 6950 6968
all 6969
all 6970
spec 1979 127 2396
spec 6971 17 6972
spec 6931 5 6973
spec 6897 1 6974
mp 1966 6975 2396
mp 1852 6976 2396
mp 1974 6873 6977
intro 6978
mp 6872 2396 6979
intro 6980
gen 6981
mp 6809 6861 6982
intro 6983
dne 6984
mp 6807 2396 6985
intro 6986
gen 6987
mp 6802 6804 6988
intro 6989
dne 6990
mp 1983 2396 6991
intro 6992
subst 6777 0 5 6473 6781
mp 6763 6764 6994
intro 6995
mp 1983 2396 6996
intro 6997
mp 1203 6993 6998
intro 6999
dne 7000
intro 7001
gen 7002
gen 7003
intro 7004
gen 7005
mp 6747 6788 7006
mp 1987 6738 7007
intro 7008
imp 478 6887
all 7010
imp 7011 89
imp 478 7012
imp 7013 89
imp 7014 89
imp 607 7015
imp 7016 89
imp 7017 6869
imp 2016 1727
all 7019
imp 7020 89
imp 394 7021
imp 7022 89
imp 7023 89
imp 478 7024
imp 7025 89
imp 526 6887
all 7027
imp 7028 89
imp 478 7029
imp 7030 89
imp 7031 89
imp 394 7032
imp 7033 89
imp 7026 7034
all 7035
spec 1747 17 2396
spec 7036 127 7037
spec 7018 1 7038
+ 142 1768
= 1777 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
+ 142 5626
+ 285 5627
= 7048 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 6895 7017
imp 7056 7057
* 629 5
+ 285 7059
+ 127 6938
= 7060 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 478 6912
all 7069
imp 7070 89
imp 2016 7071
imp 7072 89
imp 7073 89
imp 607 7074
imp 7075 89
imp 7076 6920
imp 7068 7077
all 7078
* 800 5
+ 142 7080
* 800 1
+ 127 7082
= 7081 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 607 6951
all 7091
imp 7092 89
imp 3935 7093
imp 7094 89
imp 7095 89
imp 526 7096
imp 7097 89
imp 7098 6959
imp 7090 7099
all 7100
all 7101
spec 1857 127 2396
spec 7102 5 7103
spec 7079 17 7104
spec 7058 1 7105
imp 6413 1690
+ 1768 5
= 7108 142
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 1904 7113
imp 7114 89
imp 3669 7115
imp 7116 89
imp 7107 7117
imp 7118 89
+ 17 5626
= 7120 7049
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7119 7127
imp 1202 3862
= 1710 285
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 489 7134
imp 7135 89
imp 284 7136
imp 7137 89
imp 7129 7138
imp 7139 89
+ 622 364
= 1754 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7140 7148
all 7149
spec 1946 17 2396
spec 7150 127 7151
spec 7128 5 7152
mp 1966 7153 2396
mp 7047 7106 7154
mp 1852 7155 2396
mp 1844 7039 7156
intro 7157
intro 7158
gen 7159
gen 7160
gen 7161
gen 7162
mp 1980 7009 7163
intro 7164
imp 1689 206
+ 163 1
= 7167 142
imp 7168 89
imp 1863 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 603 7174
imp 7175 89
imp 7166 7176
imp 7177 89
imp 7178 89
all 7179
= 1675 285
imp 7181 89
imp 533 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 284 7187
imp 7188 89
imp 1881 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
spec 1889 17 2396
spec 7194 5 7195
+ 285 1801
= 1800 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
spec 7202 1 2396
+ 5 70
* 17 0
+ 127 7207
= 7206 7208
spec 1938 0 2396
= 1754 1
+ 163 17
= 7212 1
* 127 0
+ 142 7214
= 1 7215
= 7215 1
+ 127 0
add0 127
law 7219
= 7215 143
mul0 17
law 7222
refl 7208
law 7224
subst 7221 7207 0 7223 7225
subst 7217 7218 127 7220 7226
subst 7216 7208 127 7227 7225
= 5 127
imp 1689 7229
+ 364 17
= 7231 142
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 850 7236
imp 7237 89
imp 603 7238
imp 7239 89
imp 7230 7240
imp 7241 89
imp 1948 1202
= 162 285
imp 7244 89
imp 1904 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 470 7250
imp 7251 89
imp 7243 7252
imp 7253 89
imp 1948 3862
+ 1801 5
= 7256 285
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 1863 7261
imp 7262 89
imp 470 7263
imp 7264 89
imp 7255 7265
imp 7266 89
imp 7267 7168
imp 7254 7268
imp 6413 1202
= 7 622
imp 7271 89
all 7272
imp 7273 89
+ 6360 1
= 7275 622
imp 7276 89
imp 7274 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 3669 7282
imp 7283 89
imp 7270 7284
imp 7285 89
imp 6413 3873
= 7108 622
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 1904 7292
imp 7293 89
imp 3669 7294
imp 7295 89
imp 7287 7296
imp 7297 89
imp 7298 1906
imp 7286 7299
all 7300
= 1864 629
imp 7302 89
imp 1863 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 603 7308
imp 7309 89
imp 1859 7310
imp 7311 89
imp 1689 3936
= 1692 629
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 533 7318
imp 7319 89
imp 603 7320
imp 7321 89
imp 7313 7322
imp 7323 89
= 1675 622
imp 7324 7325
imp 7312 7326
all 7327
all 7328
spec 1934 127 2396
spec 7329 17 7330
spec 7301 1 7331
spec 7269 5 7332
mp 7178 7333 2396
mp 7242 7334 2396
subst 7213 127 7208 7228 7335
+ 3287 5
= 1 7212
= 7212 42
refl 1710
law 7340
subst 7339 70 3287 6138 7341
subst 7338 1710 7337 7342 7341
+ 5 3287
spec 2519 3287 2520
= 1754 25
refl 7206
law 7347
subst 7346 70 3287 6138 7348
subst 7211 7344 7337 7345 7349
subst 7211 7337 1710 7343 7350
subst 7211 1710 7208 7336 7351
mp 7209 7210 7352
intro 7353
mp 1940 7205 7354
intro 7355
mp 7204 2396 7356
intro 7357
gen 7358
mp 7180 7196 7359
intro 7360
dne 7361
intro 7362
gen 7363
gen 7364
gen 7365
mp 1947 7165 7366
intro 7367
imp 1948 1689
+ 1895 1
= 7370 285
imp 7371 89
imp 1904 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 470 7377
imp 7378 89
imp 7369 7379
imp 7380 89
imp 7267 1868
imp 7381 7382
imp 470 7383
imp 7298 1909
imp 7286 7385
imp 3669 7386
all 7387
imp 7325 89
imp 533 7389
imp 7390 89
imp 7324 7391
imp 7312 7392
imp 603 7393
all 7394
all 7395
spec 1928 127 2396
spec 7396 17 7397
spec 7388 5 7398
spec 7384 1 7399
mp 603 7400 6850
mp 1875 7401 2396
mp 1703 7402 2396
mp 1676 2396 2396
intro 7404
intro 7405
mp 1678 7403 7406
intro 7407
dne 7408
mp 1676 2396 7409
intro 7410
= 555 1
mp 1691 2396 2396
intro 7413
intro 7414
mp 1702 2396 7415
intro 7416
dne 7417
mp 1689 7418 2396
spec 3 1 2396
= 555 13
= 459 1
* 0 5
spec 49 5 2396
= 459 3287
subst 7425 17 0 2396 6031
subst 7422 7423 0 7424 7426
refl 1675
law 7428
subst 7421 69 0 7427 7429
subst 7412 2 1 7420 7430
subst 7412 1 127 7419 7431
mp 1676 2396 7432
intro 7433
mp 1999 7411 7434
intro 7435
dne 7436
intro 7437
intro 7438
gen 7439
gen 7440
gen 7441
gen 7442
mp 1935 7368 7443
intro 7444
mp 1872 2396 2396
intro 7446
intro 7447
mp 1874 2396 7448
intro 7449
dne 7450
mp 603 7451 2396
= 555 142
imp 7453 89
imp 1954 7454
imp 7455 89
= 1955 285
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 1954 7461
imp 7462 89
imp 1894 7458
imp 7464 89
+ 6514 1
= 7466 622
imp 7467 89
imp 7274 7468
imp 7469 89
imp 1949 89
imp 4757 7471
+ 1895 5
= 7473 285
imp 7474 89
imp 621 7475
imp 7476 89
+ 6514 17
= 7478 622
imp 7479 89
imp 2272 7480
imp 7481 89
+ 1766 1
= 7483 622
imp 7484 89
imp 7274 7485
imp 7486 89
= 142 5
imp 7488 1912
imp 7489 89
imp 7487 7490
imp 7482 7491
* 622 285
+ 7493 127
= 7494 629
imp 7495 89
imp 3582 7496
imp 7497 89
+ 5626 1
= 7499 629
imp 7500 89
imp 4448 7501
imp 7502 89
= 285 5
imp 7504 5807
imp 7505 89
imp 7503 7506
imp 7498 7507
all 7508
* 629 622
+ 7510 17
= 7511 800
imp 7512 89
imp 3316 7513
imp 7514 89
= 7 800
imp 7516 89
all 7517
imp 7518 89
+ 7059 1
= 7520 800
imp 7521 89
imp 7519 7522
imp 7523 89
= 622 5
imp 7525 1912
imp 7526 89
imp 7524 7527
imp 7515 7528
all 7529
all 7530
* 800 127
+ 7532 17
= 7533 833
imp 7534 89
imp 3347 7535
imp 7536 89
= 7 833
imp 7538 89
all 7539
imp 7540 89
+ 7080 1
= 7542 833
imp 7543 89
imp 7541 7544
imp 7545 89
imp 7546 1914
imp 7537 7547
all 7548
all 7549
all 7550
v n10
= 1896 7552
imp 7553 89
imp 1894 7554
imp 7555 89
= 1905 7552
imp 7557 89
imp 1904 7558
imp 7559 89
imp 7560 1914
imp 7556 7561
all 7562
all 7563
all 7564
all 7565
spec 1921 285 2396
spec 7566 142 7567
spec 7551 127 7568
spec 7531 5 7569
spec 7509 1 7570
spec 7492 17 7571
mp 7477 7572 2396
mp 7465 7573 2396
mp 1949 2396 2396
intro 7575
intro 7576
mp 7472 7574 7577
intro 7578
dne 7579
subst 7470 5 17 7580 2396
intro 7581
mp 1894 2396 2396
mp 7457 7583 2396
intro 7584
mp 7465 7582 7585
mp 1900 2396 7586
intro 7587
gen 7588
mp 7459 2396 7589
intro 7590
dne 7591
intro 7592
mp 7460 2396 2396
intro 7594
intro 7595
mp 7462 2396 7596
intro 7597
dne 7598
mp 7460 7593 7599
intro 7600
mp 1954 2396 2396
intro 7602
intro 7603
mp 7462 2396 7604
intro 7605
dne 7606
mp 1954 7601 7607
intro 7608
imp 1948 6898
imp 470 7463
imp 7611 89
imp 7610 7612
mp 7611 2396 2396
intro 7614
intro 7615
mp 7613 2396 7616
intro 7617
dne 7618
mp 470 7619 2396
mp 7463 7609 7620
intro 7621
mp 1865 2396 2396
intro 7623
intro 7624
mp 1867 2396 7625
intro 7626
dne 7627
mp 1865 7622 7628
intro 7629
mp 1863 2396 2396
intro 7631
intro 7632
mp 1867 2396 7633
intro 7634
dne 7635
mp 1863 7630 7636
intro 7637
mp 1868 7638 2396
mp 7456 2396 7639
intro 7640
gen 7641
mp 1870 7452 7642
intro 7643
dne 7644
intro 7645
intro 7646
intro 7647
gen 7648
gen 7649
gen 7650
gen 7651
mp 1929 7445 7652
intro 7653
= 285 208
imp 7655 89
all 7656
spec 448 142 2396
= 246 409
imp 7659 89
all 7660
imp 7661 89
= 246 671
imp 7663 89
all 7664
imp 7665 89
imp 2459 355
imp 7666 7667
spec 4538 183 4539
spec 7668 142 7669
imp 112 350
spec 190 0 2396
spec 7671 17 7672
mp 6840 7673 6845
mp 7662 7670 7674
intro 7583
intro 7676
mp 1899 2396 7677
intro 7678
dne 7679
mp 1894 7675 7680
mp 3669 7658 7681
= 142 17
imp 1910 89
imp 7683 7684
imp 7685 89
= 672 6
imp 7687 89
all 7688
imp 7689 89
* 208 142
+ 7691 127
= 7692 622
imp 7693 89
imp 7690 7694
imp 7695 89
* 208 17
+ 7697 5
= 7698 622
imp 7699 89
imp 188 7700
imp 7701 89
= 128 285
imp 7703 89
all 7704
imp 7705 89
= 5232 127
imp 7707 89
all 7708
imp 7709 89
= 4624 5
imp 7711 89
all 7712
imp 7713 89
= 8 622
imp 7715 89
all 7716
imp 7717 89
= 285 1
imp 7718 7719
imp 7714 7720
spec 229 142 2396
spec 7721 17 7722
= 775 183
imp 7724 89
all 7725
imp 7726 89
* 6 127
+ 7728 17
= 7729 629
+ 58 142
= 7731 629
imp 7732 474
imp 7730 7733
imp 7727 7734
= 672 409
imp 7736 89
all 7737
imp 7738 89
+ 1084 127
= 7740 800
+ 1492 285
= 7742 800
imp 7743 219
imp 7741 7744
imp 7739 7745
all 7746
= 3364 671
imp 7748 89
all 7749
imp 7750 89
* 409 5
+ 7752 142
= 7753 833
= 697 833
imp 7755 219
imp 7754 7756
imp 7751 7757
all 7758
all 7759
= 679 7552
= 682 7552
imp 7762 219
imp 7761 7763
imp 677 7764
all 7765
all 7766
all 7767
v n11
= 679 7769
= 682 7769
imp 7771 219
imp 7770 7772
imp 677 7773
all 7774
all 7775
all 7776
all 7777
spec 691 622 2396
spec 7778 1 7779
spec 7768 5 7780
spec 7760 127 7781
spec 7747 17 7782
spec 7735 142 7783
mp 188 7784 2396
mp 7699 7785 2396
mp 7693 7786 2396
mp 7710 7723 7787
= 3364 183
imp 7789 89
all 7790
imp 7791 89
* 6 285
+ 7793 142
= 7794 629
+ 58 17
= 7796 629
imp 7797 7718
imp 7795 7798
imp 7792 7799
= 4466 409
imp 7801 89
all 7802
imp 7803 89
+ 1084 285
= 7805 800
+ 1492 127
= 7807 800
imp 7808 219
imp 7806 7809
imp 7804 7810
all 7811
= 4493 671
imp 7813 89
all 7814
imp 7815 89
+ 7752 622
= 7817 833
imp 7818 7756
imp 7816 7819
all 7820
all 7821
spec 7768 127 7780
spec 7822 5 7823
spec 7812 142 7824
spec 7800 17 7825
mp 7690 7826 2396
mp 7693 7827 2396
mp 7699 7828 2396
mp 7706 7788 7829
mp 7683 2396 7830
+ 7691 5
= 7692 7832
+ 1 142
= 7834 42
imp 7835 7683
= 4658 13
imp 7837 7504
all 7838
spec 46 127 2396
spec 7839 5 7840
spec 7836 7691 7841
= 7794 1
= 629 1
= 7729 7796
refl 142
law 7846
subst 3873 142 17 7830 7847
refl 7698
law 7849
subst 7845 17 142 7848 7850
= 1 7729
subst 7852 7698 622 2396 7850
subst 7844 7698 7832 7851 7853
subst 7843 622 7832 7854 2396
mp 7833 7842 7855
mp 1910 7831 7856
intro 7857
intro 7858
mp 7699 2396 2396
intro 7860
intro 7861
mp 7701 2396 7862
intro 7863
dne 7864
mp 7699 7859 7865
intro 7866
mp 188 2396 2396
intro 7868
intro 7869
mp 7701 2396 7870
intro 7871
dne 7872
mp 188 7867 7873
intro 7874
+ 5887 17
= 7876 629
imp 7877 89
imp 2419 7878
imp 7879 89
subst 7880 285 208 2396 2396
mp 7702 7875 7881
intro 7882
mp 7693 2396 2396
intro 7884
intro 7885
mp 7695 2396 7886
intro 7887
dne 7888
mp 7693 7883 7889
intro 7890
mp 7690 2396 2396
intro 7892
intro 7893
mp 7695 2396 7894
intro 7895
dne 7896
mp 7690 7891 7897
intro 7898
= 3364 5
imp 7900 89
all 7901
imp 7902 89
+ 5663 142
= 7904 629
imp 7905 89
imp 7903 7906
imp 7907 89
subst 7908 285 208 2396 2396
mp 7696 7899 7909
mp 7686 2396 7910
intro 7911
gen 7912
mp 7657 7682 7913
intro 7914
dne 7915
intro 7916
intro 7917
gen 7918
gen 7919
gen 7920
gen 7921
gen 7922
gen 7923
mp 1922 7654 7924
intro 7925
= 1675 142
imp 7927 89
imp 533 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 355 7936
spec 1687 5 2396
spec 7937 1 7938
spec 6842 1 6843
spec 112 1 2396
mp 112 7940 7941
subst 206 0 1 2396 4193
mp 206 2396 7943
intro 7944
mp 5560 7942 7945
mp 355 7939 7946
imp 7180 89
imp 1948 206
imp 1909 89
all 7950
imp 7951 89
imp 470 7952
imp 7953 89
imp 7949 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
spec 7957 5 2396
imp 1868 7381
imp 1909 7286
all 7962
imp 7391 7312
all 7964
all 7965
spec 1879 127 2396
spec 7966 17 7967
spec 7963 5 7968
spec 7961 1 7969
mp 1679 7970 2396
mp 1875 7960 7971
intro 7972
mp 7959 2396 7973
intro 7974
gen 7975
mp 1681 2396 7976
intro 7977
dne 7978
mp 7948 2396 7979
intro 7980
gen 7981
mp 1684 7947 7982
intro 7983
dne 7984
mp 1888 2396 7985
intro 7986
imp 206 4190
* 5 0
+ 7989 1
= 7990 17
imp 7991 89
imp 489 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 355 7997
imp 7998 89
imp 7988 7999
imp 8000 89
spec 1886 0 2396
mp 7988 2396 4194
spec 5561 1 5562
mp 355 8004 2396
mp 5559 8005 4173
intro 8006
dne 8007
intro 8008
mp 7998 8003 8009
intro 8010
mp 8001 8002 8011
intro 8012
mp 1888 2396 8013
intro 8014
mp 207 7987 8015
intro 8016
dne 8017
gen 8018
gen 8019
mp 1890 7926 8020
intro 8021
spec 5561 17 5562
= 246 183
imp 8024 89
all 8025
imp 8026 89
imp 201 355
imp 8027 8028
spec 4538 208 4539
spec 8029 17 8030
spec 7671 1 7672
mp 112 8032 7941
mp 350 8031 8033
mp 1678 2396 6854
intro 8035
dne 8036
mp 533 8034 8037
mp 603 8023 8038
subst 1690 17 0 2396 4464
mp 6835 8039 8040
intro 8041
dne 8042
intro 8043
mp 1859 2396 8044
spec 1869 1 2396
mp 1679 8046 2396
intro 8047
intro 8048
mp 1872 8045 8049
intro 8050
intro 8051
gen 8052
gen 8053
gen 8054
gen 8055
mp 1880 8022 8056
intro 8057
+ 127 69
+ 0 70
= 8059 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
spec 1764 1 2396
spec 1763 5 8068
+ 142 69
= 8070 8060
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
+ 142 70
= 8059 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
+ 142 163
+ 285 364
= 8086 8087
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
+ 285 163
+ 17 364
= 8095 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
= 8086 8096
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8103 8110
imp 8094 8111
+ 285 1799
= 8113 1811
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
= 8113 1802
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 1809 8127
imp 8120 8128
all 8129
spec 1797 1 2396
spec 1796 5 8131
spec 8130 17 8132
spec 8112 0 8133
+ 127 70
= 8070 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
= 1754 8087
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8103 8149
spec 1821 1 2396
spec 1820 17 8151
spec 8150 5 8152
+ 285 5626
+ 17 5627
= 8154 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 8103
imp 289 8163
+ 127 7059
+ 17 6938
= 8165 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 1809
imp 2276 8174
all 8175
spec 1831 1 2396
spec 1830 127 8177
spec 8176 17 8178
spec 8164 5 8179
mp 1841 2396 2396
intro 8181
intro 8182
mp 1843 2396 8183
intro 8184
dne 8185
mp 607 2396 2396
intro 8187
intro 8188
mp 1840 8186 8189
intro 8190
dne 8191
mp 607 8180 8192
mp 1776 8193 2396
mp 8142 8153 8194
mp 8085 8134 8195
spec 1834 1 2396
spec 1833 17 8197
mp 526 2396 2396
intro 8199
intro 8200
mp 1843 2396 8201
intro 8202
dne 8203
mp 526 8198 8204
mp 8077 8196 8205
mp 8067 8069 8206
mp 394 2396 8207
mp 607 2396 8192
imp 2016 526
imp 478 8210
all 8211
imp 8212 89
imp 289 8213
imp 8214 89
imp 8215 89
imp 6152 8216
mp 8215 2396 2396
intro 8218
intro 8219
mp 8217 2396 8220
intro 8221
dne 8222
mp 8212 2396 2396
intro 8224
intro 8225
mp 8214 8223 8226
intro 8227
dne 8228
spec 8211 1 8229
+ 285 69
= 8231 8060
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
spec 1763 127 8068
= 8231 8078
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
+ 622 163
= 8247 8087
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
= 8247 8096
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8103 8261
imp 8254 8262
+ 629 1799
= 8264 1811
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
= 8264 1802
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 1809 8278
imp 8271 8279
all 8280
spec 1796 127 8131
spec 8281 17 8282
spec 8263 0 8283
+ 285 70
= 8070 8285
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
spec 8150 127 8152
= 7060 8166
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 8103
imp 986 8301
+ 127 7080
+ 17 7082
= 8303 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 1809
imp 1034 8312
all 8313
spec 1830 142 8177
spec 8314 17 8315
spec 8302 127 8316
mp 478 8317 2396
+ 142 5627
= 8154 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
+ 622 7059
= 8327 8166
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
+ 17 7059
+ 622 6938
= 8335 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8334 8343
+ 17 7080
= 8345 7083
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8311 8352
all 8353
spec 1821 142 2396
spec 8354 127 8355
spec 8344 17 8356
mp 8326 8357 2396
mp 7056 8318 8358
mp 8292 8293 8359
mp 8246 8284 8360
mp 526 8198 2396
mp 8077 8361 8362
mp 8238 8239 8363
mp 607 8230 8364
mp 478 8365 2396
intro 8366
intro 8367
gen 8368
mp 1846 8209 8369
intro 8370
mp 1849 8208 8371
intro 8372
intro 8373
intro 8374
gen 8375
gen 8376
gen 8377
gen 8378
mp 1858 8058 8379
intro 8380
+ 0 1801
= 1800 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
+ 17 7214
= 8390 1755
imp 8391 89
all 8392
imp 8393 89
spec 8387 0 2396
+ 5 7207
= 8396 8060
spec 8392 1 2396
= 8390 1
= 163 1
+ 0 163
= 1 8401
= 8401 1
+ 0 3287
spec 3 3287 2396
= 8401 2
refl 8060
law 8407
subst 8406 70 3287 6138 8408
subst 8403 8404 3287 8405 8409
subst 8402 8060 3287 8410 8408
subst 8400 3287 8060 8411 6138
subst 6137 70 5 2396 6140
subst 1911 70 8060 8412 8413
= 8390 25
refl 8396
law 8416
subst 8415 7207 0 7223 8417
subst 8399 2659 5 2665 8418
subst 8399 5 8060 8414 8419
mp 8397 8398 8420
intro 8421
mp 8394 8395 8422
intro 8423
mp 8389 2396 8424
intro 8425
gen 8426
mp 1200 2396 8427
intro 8428
dne 8429
intro 8430
gen 8431
gen 8432
mp 1835 8381 8433
intro 8434
+ 127 5627
= 7048 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
+ 142 6938
= 7060 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
+ 622 7080
+ 285 7082
= 8452 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
* 629 459
+ 285 8461
= 8462 8444
imp 8463 89
all 8464
imp 8465 89
spec 8458 69 2396
* 622 69
+ 142 8468
* 622 70
+ 127 8470
= 8469 8471
spec 8464 70 2396
= 8462 1
* 6367 5
+ 142 8475
* 629 127
* 8477 17
+ 285 8478
= 8479 1
+ 285 6367
= 8481 1
= 7048 1
+ 127 6368
* 8477 5
+ 142 8485
= 8486 1
* 17 622
* 1 8488
+ 8489 127
* 629 163
+ 142 8491
= 1 8492
= 8492 1
+ 127 8489
= 143 7834
spec 15 127 2396
spec 8496 8489 8497
= 8492 143
= 8491 1
* 622 3287
* 629 5676
= 8502 1
* 1 6367
* 5 8477
= 8505 59
* 1 629
= 6938 8507
spec 66 622 2396
spec 8508 17 8509
refl 8504
law 8511
subst 8506 6367 8488 8510 8512
* 1 622
* 8514 17
* 5 629
* 8516 1
* 5 6938
= 8517 8518
spec 85 622 6633
spec 8519 17 8520
* 5627 17
* 7059 127
= 8523 5887
spec 8508 1 8509
refl 8522
law 8526
subst 8524 5627 8514 8525 8527
= 1 8523
* 7059 1
* 629 59
= 8530 8531
* 7080 1
* 800 59
= 8533 8534
all 8535
spec 86 622 2396
spec 8536 1 8537
spec 8532 17 8538
subst 8529 8522 8501 8539 8527
subst 8503 8522 8515 8528 8540
subst 8503 8515 8504 8521 8541
subst 8503 8504 8489 8513 8542
= 8491 6938
refl 8470
law 8545
subst 8544 70 3287 6138 8546
subst 8500 8501 8489 8543 8547
refl 8471
law 8549
subst 8499 8470 8489 8548 8550
subst 8494 8495 8490 8498 8551
subst 8493 8471 8490 8552 8550
= 8486 143
= 8485 1
* 8488 1
* 127 629
* 8557 5
= 8558 1
* 17 8514
* 127 8516
= 8561 1
* 3287 622
spec 6661 622 6662
* 70 622
* 163 629
= 8566 8507
refl 8565
law 8568
subst 8567 70 3287 6138 8569
= 1 8566
spec 6533 622 6672
subst 8571 8565 8560 8572 8569
subst 8562 8565 8563 8570 8573
subst 8562 8563 8489 8564 8574
* 17 5627
* 127 7059
= 8577 364
refl 8576
law 8579
subst 8578 5627 8514 8525 8580
* 8557 1
* 127 6938
= 8582 8583
spec 6670 622 6671
spec 8584 1 8585
subst 8559 8576 8560 8581 8586
subst 8559 8560 8489 8575 8587
= 8485 64
refl 6368
law 8590
subst 8589 6367 8488 8510 8591
subst 8555 8556 8489 8588 8592
refl 8484
law 8594
subst 8554 6368 8489 8593 8595
subst 8487 8495 8490 8498 8596
subst 8487 8490 8471 8553 8597
+ 142 64
= 7048 8599
= 1 8477
refl 6367
law 8602
subst 8601 6367 285 2396 8603
refl 1769
law 8605
subst 8600 285 6367 8604 8606
subst 8483 8484 8471 8598 8607
subst 8482 1769 8471 8608 2396
+ 285 3287
= 8479 8610
refl 8476
law 8612
subst 8611 6367 285 2396 8613
subst 8480 1767 8471 8609 8614
* 5 8488
+ 8616 142
= 1 8479
+ 142 8616
= 5232 4658
spec 15 142 2396
spec 8620 8616 8621
= 8479 5232
= 8478 1
* 8488 5
* 8557 17
= 8626 1
* 5 622
* 17 8628
* 17 629
* 127 8630
= 8631 1
* 5863 622
= 5880 6677
spec 6534 17 6535
spec 8634 622 8635
* 69 622
* 459 629
= 8638 8507
refl 8637
law 8640
subst 8639 69 5863 6024 8641
= 1 8638
= 1990 6610
spec 6670 5 6671
spec 8644 622 8645
subst 8643 8637 8629 8646 8641
subst 8632 8637 8633 8642 8647
subst 8632 8633 8616 8636 8648
* 17 5626
* 629 17
* 127 8651
= 8652 364
spec 8508 5 8509
refl 8650
law 8655
subst 8653 5626 8628 8654 8656
spec 8584 5 8585
subst 8627 8650 8629 8657 8658
subst 8627 8629 8616 8649 8659
= 8478 3287
refl 8475
law 8662
subst 8661 6367 8488 8510 8663
subst 8624 8625 8616 8660 8664
subst 8623 8475 8616 8665 8613
subst 8480 8619 8617 8622 8666
subst 8618 8476 8617 8667 8613
= 8462 5232
= 8461 1
* 622 5863
* 629 2036
= 8672 1
* 5 6367
* 17 8477
= 8675 70
refl 8674
law 8677
subst 8676 6367 8488 8510 8678
* 8628 17
* 8630 1
* 17 6938
= 8681 8682
spec 6534 622 6535
spec 8683 17 8684
* 5626 17
* 8651 127
= 8687 5887
refl 8686
law 8689
subst 8688 5626 8628 8654 8690
= 1 8687
* 8651 1
* 629 70
= 8693 8694
spec 8536 5 8537
spec 8695 17 8696
subst 8692 8686 8671 8697 8690
subst 8673 8686 8680 8691 8698
subst 8673 8680 8674 8685 8699
subst 8673 8674 8616 8679 8700
= 8461 6938
refl 8468
law 8703
subst 8702 69 5863 6024 8704
subst 8670 8671 8616 8701 8705
refl 8469
law 8707
subst 8669 8468 8616 8706 8708
subst 8474 8619 8617 8622 8709
subst 8474 8617 8476 8668 8710
subst 8474 8476 8471 8615 8711
mp 8472 8473 8712
intro 8713
mp 8466 8467 8714
intro 8715
mp 8460 2396 8716
intro 8717
gen 8718
mp 1772 2396 8719
intro 8720
dne 8721
mp 8451 2396 8722
intro 8723
gen 8724
mp 1775 2396 8725
intro 8726
dne 8727
mp 8443 2396 8728
intro 8729
gen 8730
mp 1825 2396 8731
intro 8732
dne 8733
intro 8734
intro 8735
gen 8736
gen 8737
gen 8738
gen 8739
mp 1832 8435 8740
intro 8741
spec 7054 1 2396
= 1802 1800
spec 7042 5 2396
+ 142 6360
= 1 8746
refl 1800
law 8748
subst 8747 1800 1802 2396 8749
mp 8744 8745 8750
intro 8751
mp 7044 8743 8752
intro 8753
mp 7056 2396 8754
intro 8755
gen 8756
mp 1805 2396 8757
intro 8758
dne 8759
mp 7047 2396 8760
intro 8761
gen 8762
mp 1808 2396 8763
intro 8764
dne 8765
intro 8766
gen 8767
gen 8768
gen 8769
mp 1822 8742 8770
intro 8771
= 8154 8436
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
= 8327 8444
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
+ 629 7080
= 8787 8453
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
* 833 5
+ 800 8795
* 833 1
+ 622 8797
= 8796 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
* 800 148
+ 629 8806
= 8807 8453
imp 8808 89
all 8809
imp 8810 89
spec 8803 150 2396
* 629 150
+ 622 8813
* 629 25
+ 142 8815
= 8814 8816
spec 8809 25 2396
= 8807 1
+ 622 8477
+ 8820 7059
* 800 142
+ 629 8822
* 800 17
+ 8823 8824
= 8825 1
+ 285 8651
+ 8827 7059
+ 622 7532
+ 8829 8824
= 8830 1
+ 7060 8651
+ 622 8824
+ 8833 7532
= 8834 1
+ 8444 8651
+ 285 7080
+ 8837 7532
= 8838 1
+ 8630 142
+ 8507 8840
* 800 150
+ 285 8842
= 1 8843
= 8843 1
+ 8507 8630
+ 142 8846
* 5 800
* 127 800
+ 8848 8849
+ 285 8850
= 8851 1
+ 142 8630
+ 8507 8853
+ 285 8849
+ 8848 8855
+ 8848 1
= 8856 8857
spec 8620 8630 8621
refl 8854
law 8860
subst 8858 8853 8840 8859 8861
+ 285 8857
+ 8848 5232
= 8863 8864
+ 622 8
+ 5 4624
= 8866 8867
all 8868
spec 34 142 2396
spec 8869 8507 8870
spec 8865 8630 8871
subst 8852 8854 8841 8862 8872
= 8843 5232
= 8842 1
* 629 42
* 800 5119
= 8877 1
+ 6938 8651
+ 7080 7532
= 8880 1
+ 8507 8651
+ 8848 7532
= 8883 8857
* 1 800
= 7082 8885
spec 66 629 2396
spec 8886 17 8887
refl 8882
law 8889
subst 8884 8651 8630 8888 8890
+ 1 7532
= 8880 8892
spec 8886 1 8887
refl 8879
law 8895
subst 8893 6938 8507 8894 8896
subst 8881 8882 8846 8891 8897
* 800 8
+ 7080 7082
= 8899 8900
* 833 8
+ 8795 8797
= 8902 8903
all 8904
spec 74 629 2396
spec 8905 1 8906
spec 8901 17 8907
subst 8878 8879 8846 8898 8908
= 8842 7082
= 128 5126
spec 15 17 2396
spec 8911 1 8912
refl 8815
law 8914
subst 8910 25 42 8913 8915
subst 8875 8876 8846 8909 8916
refl 8816
law 8918
subst 8874 8815 8846 8917 8919
subst 8845 8847 8841 8873 8920
subst 8844 8816 8841 8921 8919
+ 8507 142
+ 8923 8630
+ 8848 285
+ 8925 8849
= 8926 1
+ 8925 1
= 8928 8864
* 17 833
+ 8930 5
+ 8931 1
+ 8930 8
= 8932 8933
all 8934
spec 23 8507 2396
spec 8935 142 8936
spec 8929 8630 8937
subst 8927 8854 8841 8862 8938
+ 8923 8651
+ 8925 7532
= 8941 8928
refl 8940
law 8943
subst 8942 8651 8630 8888 8944
= 8838 8892
= 8837 1
+ 142 8507
spec 8620 8507 8621
= 8837 5232
refl 8444
law 8951
subst 8950 6938 8507 8894 8952
subst 8947 8948 8923 8949 8953
refl 8836
law 8955
subst 8946 8444 8923 8954 8956
subst 8839 8940 8924 8945 8957
subst 8839 8924 8841 8939 8958
subst 8839 8841 8816 8922 8959
= 8834 8892
refl 8832
law 8962
subst 8961 7060 8444 2396 8963
subst 8835 8836 8816 8960 8964
+ 8630 285
+ 8516 8966
= 1 8834
+ 8516 285
+ 8969 8630
* 17 800
+ 8971 622
+ 8972 8849
= 8973 1
+ 285 8630
+ 8516 8975
+ 622 8849
+ 8971 8977
+ 8971 1
= 8978 8979
spec 4791 8630 4792
refl 8976
law 8982
subst 8980 8975 8966 8981 8983
+ 8972 1
+ 8971 4624
= 8985 8986
* 127 833
+ 8988 5
+ 8989 1
+ 8988 8
= 8990 8991
all 8992
spec 23 8516 2396
spec 8993 285 8994
spec 8987 8630 8995
subst 8974 8976 8967 8984 8996
+ 8969 8651
+ 8972 7532
= 8999 8985
refl 8998
law 9001
subst 9000 8651 8630 8888 9002
= 8833 1
+ 285 8516
spec 4791 8516 4792
= 8833 4624
spec 8886 5 8887
refl 7060
law 9009
subst 9007 7059 8516 9008 9010
subst 9004 9005 8969 9006 9011
subst 8961 7060 8969 9012 8963
subst 8835 8998 8970 9003 9013
subst 8835 8970 8967 8997 9014
subst 8968 8832 8967 9015 8963
+ 8966 8516
+ 8849 622
+ 9018 8971
= 9019 1
+ 8630 8969
+ 8849 8979
+ 8849 1
+ 8971 9023
= 9022 9024
* 142 833
+ 9026 8
+ 9026 1
+ 5 9028
= 9027 9029
all 9030
spec 34 8630 2396
spec 9031 8516 9032
spec 9025 285 9033
+ 8630 9005
+ 622 8971
+ 8849 9036
= 9037 9023
refl 9035
law 9039
subst 9038 9005 8969 9006 9040
+ 9018 1
+ 8849 4624
= 9042 9043
+ 9026 5
+ 9045 1
= 9046 9027
all 9047
spec 23 8630 2396
spec 9048 285 9049
spec 9044 8516 9050
subst 9020 9035 9021 9041 9051
subst 9020 9021 8967 9034 9052
+ 8966 7059
+ 9018 8824
= 9055 9042
refl 9054
law 9057
subst 9056 7059 8516 9008 9058
+ 1 8824
= 8830 9060
= 8829 1
= 8829 4624
refl 8827
law 9064
subst 9063 8651 8630 8888 9065
subst 9062 8975 8966 8981 9066
refl 8828
law 9068
subst 9061 8827 8966 9067 9069
subst 8831 9054 9017 9059 9070
subst 8831 9017 8967 9053 9071
subst 8831 8967 8832 9016 9072
subst 8831 8832 8816 8965 9073
= 8825 9060
refl 8821
law 9076
subst 9075 8820 8827 2396 9077
subst 8826 8828 8816 9074 9078
+ 8557 622
+ 8516 9080
= 1 8825
+ 9080 8516
* 142 800
+ 9084 629
+ 9085 8971
= 9086 1
+ 8516 622
+ 8557 9088
+ 9084 8979
+ 9084 1
+ 8971 9091
= 9090 9092
* 285 833
+ 9094 8
+ 9094 1
+ 5 9096
= 9095 9097
all 9098
spec 34 8557 2396
spec 9099 8516 9100
spec 9093 622 9101
+ 622 8516
+ 8557 9103
+ 629 8971
+ 9084 9105
= 9106 9091
+ 1 629
= 4633 9108
spec 15 622 2396
spec 9109 8516 9110
refl 9104
law 9112
subst 9107 9103 9088 9111 9113
+ 9085 1
+ 9084 4633
= 9115 9116
+ 9094 5
+ 9118 1
= 9119 9095
all 9120
spec 23 8557 2396
spec 9121 622 9122
spec 9117 8516 9123
subst 9087 9104 9089 9114 9124
subst 9087 9089 9081 9102 9125
+ 9080 7059
+ 9085 8824
= 9128 9115
refl 9127
law 9130
subst 9129 7059 8516 9008 9131
= 8823 1
+ 622 8557
spec 9109 8557 9110
= 8823 4633
spec 8886 127 8887
refl 8820
law 9138
subst 9136 8477 8557 9137 9139
subst 9133 9134 9080 9135 9140
subst 9075 8820 9080 9141 9077
subst 8826 9127 9083 9132 9142
subst 8826 9083 9081 9126 9143
subst 9082 8821 9081 9144 9077
+ 8516 8557
+ 622 9146
+ 8971 9084
+ 629 9148
= 9149 1
+ 8516 9134
+ 629 9084
+ 8971 9152
= 9153 8979
refl 9151
law 9155
subst 9154 9134 9080 9135 9156
+ 629 8979
+ 8971 4633
= 9158 9159
+ 800 8
+ 800 1
+ 5 9162
= 9161 9163
all 9164
spec 34 622 2396
spec 9165 8516 9166
spec 9160 8557 9167
subst 9150 9151 9081 9157 9168
= 8807 4633
= 8806 1
* 629 5119
+ 17 142
* 800 9173
= 9174 1
+ 7059 8477
+ 8824 8822
= 9177 1
+ 8516 8477
+ 8971 8822
= 9180 8979
refl 9179
law 9182
subst 9181 8477 8557 9137 9183
+ 1 8822
= 9177 9185
refl 9176
law 9187
subst 9186 7059 8516 9008 9188
subst 9178 9179 9146 9184 9189
* 800 25
+ 8824 7082
= 9191 9192
spec 8905 5 8906
spec 9193 127 9194
subst 9175 9176 9146 9190 9195
= 8806 7082
spec 8496 5 8497
refl 8813
law 9199
subst 9197 150 5119 9198 9200
subst 9171 9172 9146 9196 9201
refl 8814
law 9203
subst 9170 8813 9146 9202 9204
subst 8819 9147 9081 9169 9205
subst 8819 9081 8821 9145 9206
subst 8819 8821 8816 9079 9207
mp 8817 8818 9208
intro 9209
mp 8811 8812 9210
intro 9211
mp 8805 2396 9212
intro 9213
gen 9214
mp 8447 2396 9215
intro 9216
dne 9217
mp 8794 2396 9218
intro 9219
gen 9220
mp 8450 2396 9221
intro 9222
dne 9223
mp 8786 2396 9224
intro 9225
gen 9226
mp 1772 2396 9227
intro 9228
dne 9229
mp 8779 2396 9230
intro 9231
gen 9232
mp 1775 2396 9233
intro 9234
dne 9235
intro 9236
intro 9237
gen 9238
gen 9239
gen 9240
gen 9241
mp 1798 8772 9242
intro 9243
+ 127 161
= 1801 9245
imp 9246 89
all 9247
imp 9248 89
= 1801 161
imp 9250 89
all 9251
imp 9252 89
= 1768 3238
imp 9254 89
all 9255
imp 9256 89
= 1768 142
imp 9258 89
all 9259
imp 9260 89
imp 9257 9261
imp 6303 9262
= 5627 5
imp 9264 89
all 9265
imp 9266 89
= 5627 18
imp 9268 89
all 9269
imp 9270 89
= 5627 17
imp 9272 89
all 9273
imp 9274 89
imp 9271 9275
imp 9267 9276
all 9277
spec 1752 127 2396
spec 9278 17 9279
spec 9263 163 9280
= 163 163
spec 9251 5 2396
refl 163
law 9284
mp 9282 9283 9285
intro 9286
mp 9253 9281 9287
= 364 1754
spec 9247 1 2396
= 1799 1
= 1 9245
refl 1754
law 9293
subst 9292 1754 1755 2396 9294
+ 0 1799
= 1 9296
= 9296 1
+ 0 5887
spec 3 5887 2396
= 9296 2
refl 1755
law 9302
subst 9301 364 5887 6639 9303
subst 9298 9299 5887 9300 9304
subst 9297 1755 5887 9305 9303
subst 9291 5887 1755 9306 6639
subst 9291 1755 1754 9295 9307
mp 9289 9290 9308
intro 9309
mp 9249 9288 9310
mp 1826 2396 9311
intro 9312
gen 9313
mp 1758 2396 9314
intro 9315
dne 9316
mp 368 2396 9317
intro 9318
gen 9319
mp 1761 2396 9320
intro 9321
dne 9322
intro 9323
gen 9324
gen 9325
mp 1765 9244 9326
intro 9327
= 364 293
imp 9329 89
all 9330
imp 9331 89
= 1801 17
imp 9333 89
all 9334
imp 9335 89
= 1801 18
imp 9337 89
all 9338
imp 9339 89
imp 9340 6293
imp 9336 9341
= 1768 18
imp 9343 89
all 9344
imp 9345 89
imp 9346 6303
imp 6299 9347
all 9348
spec 1531 17 2396
spec 9349 1 9350
spec 9342 5 9351
mp 1227 9352 2396
spec 2519 1 2520
subst 6293 8 13 9354 2396
mp 9332 9353 9355
intro 9356
intro 9357
gen 9358
gen 9359
gen 9360
mp 1753 9328 9361
intro 9362
mp 1732 2396 2396
intro 9364
intro 9365
mp 1734 2396 9366
intro 9367
dne 9368
mp 394 2396 2396
intro 9370
intro 9371
mp 1731 9369 9372
intro 9373
dne 9374
mp 394 2396 9375
mp 1734 2396 8201
intro 9377
dne 9378
mp 526 2396 9379
imp 607 526
imp 478 9381
all 9382
imp 9383 89
imp 900 9384
imp 9385 89
imp 9386 89
imp 6152 9387
mp 9386 2396 2396
intro 9389
intro 9390
mp 9388 2396 9391
intro 9392
dne 9393
mp 9383 2396 2396
intro 9395
intro 9396
mp 9385 9394 9397
intro 9398
dne 9399
spec 9382 1 9400
mp 607 9401 2396
mp 526 9402 2396
intro 9403
intro 9404
gen 9405
mp 1738 9380 9406
intro 9407
mp 1741 9376 9408
intro 9409
intro 9410
gen 9411
gen 9412
gen 9413
mp 1748 9363 9414
intro 9415
imp 1703 89
all 9417
imp 9418 89
imp 7267 89
all 9420
imp 9421 89
spec 9420 1 2396
imp 1868 7267
imp 1909 7298
all 9425
imp 7391 7324
all 9427
all 9428
spec 1707 127 2396
spec 9429 17 9430
spec 9426 5 9431
spec 9424 1 9432
mp 1679 9433 2396
mp 1703 9423 9434
intro 9435
mp 9422 2396 9436
intro 9437
gen 9438
mp 1681 2396 9439
intro 9440
dne 9441
mp 9419 2396 9442
intro 9443
gen 9444
mp 1684 7947 9445
intro 9446
dne 9447
mp 1724 2396 9448
intro 9449
= 5 5
imp 206 9451
+ 59 17
= 9453 17
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 201 9458
imp 9459 89
imp 355 9460
imp 9461 89
imp 9452 9462
imp 9463 89
spec 1722 5 2396
intro 4662
mp 9452 2396 9466
mp 9461 9467 8009
intro 9468
mp 9464 9465 9469
intro 9470
mp 1724 2396 9471
intro 9472
mp 207 9450 9473
intro 9474
dne 9475
gen 9476
gen 9477
mp 1726 9416 9478
intro 9479
mp 1691 2396 8044
mp 533 2396 8037
spec 1694 5 2396
mp 1678 2396 7406
intro 9484
dne 9485
mp 1676 9483 9486
intro 9487
mp 1696 9482 9488
intro 9489
intro 9490
mp 1700 9481 9491
intro 9492
intro 9493
gen 9494
gen 9495
gen 9496
gen 9497
mp 1708 9480 9498
intro 9499
spec 448 1 2396
mp 355 9501 2396
imp 7174 89
all 9503
imp 9504 89
imp 7187 89
all 9506
imp 9507 89
subst 1387 5 208 2396 4662
= 7 183
imp 9510 89
all 9511
imp 9512 89
+ 1492 5
= 9514 142
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9513 9519
imp 9520 89
imp 9521 89
all 9522
spec 426 1 2396
spec 425 17 9524
+ 7752 1
= 9526 285
imp 9527 89
imp 6818 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
= 7 673
imp 9537 89
all 9538
imp 9539 89
+ 678 1
= 9541 622
imp 9542 89
imp 9540 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
spec 9549 1 2396
imp 696 9516
imp 9553 89
spec 9531 5 2396
mp 696 2396 2396
mp 9515 9556 2396
intro 9557
mp 9554 9555 9558
intro 9559
mp 9533 9552 9560
intro 9561
mp 9551 2396 9562
intro 9563
gen 9564
mp 9517 2396 9565
intro 9566
dne 9567
intro 9568
mp 9518 2396 2396
intro 9570
intro 9571
mp 9520 2396 9572
intro 9573
dne 9574
mp 9518 9569 9575
intro 9576
mp 9513 2396 2396
intro 9578
intro 9579
mp 9520 2396 9580
intro 9581
dne 9582
mp 9513 9577 9583
intro 9584
mp 9521 9585 2396
mp 9536 2396 9586
intro 9587
gen 9588
mp 9523 9525 9589
intro 9590
dne 9591
subst 9508 208 5 9509 9592
mp 9505 2396 9593
intro 9594
gen 9595
mp 211 9502 9596
intro 9597
dne 9598
intro 9599
gen 9600
gen 9601
mp 1688 9500 9602
intro 9603
mp 102 2396 6479
spec 92 1 2396
mp 92 2396 9606
intro 4891
gen 9608
mp 1667 9607 9609
intro 9610
mp 1670 9605 9611
intro 9612
gen 9613
mp 1674 9604 9614
intro 9615
spec 1164 1 2396
imp 136 1178
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
= 59 2516
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 1177 9627
imp 9628 89
imp 9629 89
all 9630
= 4607 51
imp 9632 89
spec 1419 4607 2396
imp 1491 355
spec 1504 5 2396
spec 9635 1 9636
mp 1128 9637 2396
mp 355 8004 9638
mp 5559 9639 4173
intro 9640
+ 0 51
= 4607 9642
= 8 2
imp 9644 1202
spec 40 1 2396
spec 39 0 9646
spec 9645 51 9647
= 2514 1
= 1 9642
spec 3 51 2396
refl 9642
law 9652
subst 9650 9642 51 9651 9653
subst 9649 51 9642 9654 2396
mp 9643 9648 9655
mp 206 9641 9656
intro 9657
mp 9633 9634 9658
imp 745 1178
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
spec 9662 1 2396
imp 390 89
spec 221 1 2396
spec 220 17 9667
spec 1517 1 2396
mp 1177 9669 2396
= 70 150
imp 9671 89
all 9672
imp 9673 89
imp 9674 1201
imp 900 9675
spec 1531 1 2396
spec 1530 5 9677
spec 9676 51 9678
= 775 1620
imp 9680 89
all 9681
imp 9682 89
+ 1625 127
= 17 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9683 9689
imp 9690 89
imp 9691 89
imp 1618 9692
imp 9693 89
imp 9694 89
imp 1083 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 1201
spec 1657 1 2396
spec 1656 17 9705
imp 1169 355
imp 2756 9707
spec 4538 1070 4539
spec 9708 1 9709
spec 117 51 2396
mp 2756 9710 9711
mp 1169 2396 2396
intro 9713
intro 9714
mp 1176 2396 9715
intro 9716
dne 9717
mp 1169 9712 9718
mp 355 9706 9719
mp 390 9720 2396
spec 9704 5 9721
mp 1563 9722 2396
mp 394 9679 9723
mp 9626 9724 2396
mp 1513 9670 9725
intro 9726
mp 9666 9668 9727
mp 136 2396 9728
mp 1177 9729 2396
intro 9730
mp 9619 9665 9731
intro 9732
intro 9733
mp 9626 2396 2396
intro 9735
intro 9736
mp 9628 2396 9737
intro 9738
dne 9739
mp 9626 9734 9740
intro 9741
mp 9628 2396 2906
intro 9743
dne 9744
mp 1177 9742 9745
intro 9746
mp 9629 9747 2396
mp 9664 2396 9748
intro 9749
gen 9750
mp 9631 9659 9751
intro 9752
dne 9753
mp 9622 2396 9754
intro 9755
gen 9756
mp 1163 9617 9757
intro 9758
dne 9759
gen 9760
mp 1664 9616 9761
intro 9762
imp 9703 89
all 9764
spec 1164 17 2396
imp 1201 9267
imp 9275 9767
all 9768
spec 1231 127 2396
spec 9769 1 9770
spec 6305 5 9771
= 184 833
imp 9773 89
all 9774
imp 9775 89
imp 9776 1099
all 9777
all 9778
* 4492 5
s 9780
= 775 9781
imp 9782 89
all 9783
imp 9784 89
* 1 9781
+ 9786 127
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9785 9792
imp 9793 89
imp 9794 89
imp 9779 9795
imp 9796 89
imp 9797 89
imp 1083 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 6303
imp 3669 9807
spec 1535 127 2396
spec 9808 1 9809
mp 470 9810 2396
mp 9703 9811 2396
mp 6293 9772 9812
= 672 9781
imp 9814 89
all 9815
imp 9816 89
+ 9786 142
= 17 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 89
imp 9779 9826
imp 9827 89
imp 9828 89
imp 1083 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 9704
= 184 7552
imp 9839 89
all 9840
imp 9841 89
imp 9842 1099
all 9843
all 9844
* 4504 5
s 9846
= 672 9847
imp 9848 89
all 9849
imp 9850 89
* 1 9847
+ 9852 142
= 17 9853
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 9851 9858
imp 9859 89
imp 9860 89
imp 9845 9861
imp 9862 89
imp 9863 89
imp 1083 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9806 1201
imp 9872 9873
all 9874
= 184 7769
imp 9876 89
all 9877
imp 9878 89
imp 9879 1099
all 9880
all 9881
s 833
* 9883 5
s 9884
= 672 9885
imp 9886 89
all 9887
imp 9888 89
* 1 9885
+ 9890 142
= 17 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9889 9896
imp 9897 89
imp 9898 89
imp 9882 9899
imp 9900 89
imp 9901 89
imp 1083 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9910 1646
all 9911
all 9912
imp 5240 9913
spec 1651 127 2396
spec 9914 17 9915
mp 147 9916 2396
spec 9875 1 9917
spec 9838 5 9918
mp 9703 9919 2396
mp 1563 9920 2396
mp 394 9813 9921
mp 9336 2396 9922
intro 9923
gen 9924
mp 9765 9766 9925
intro 9926
dne 9927
intro 9928
gen 9929
intro 9930
intro 9931
gen 9932
gen 9933
mp 1658 9763 9934
intro 9935
+ 833 285
= 184 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 1099
all 9942
all 9943
+ 629 127
s 9945
* 9946 5
s 9947
= 672 9948
imp 9949 89
all 9950
imp 9951 89
* 1 9948
+ 9953 142
= 17 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9952 9959
imp 9960 89
imp 9961 89
imp 9944 9962
imp 9963 89
imp 9964 89
imp 1083 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
+ 7552 622
= 184 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 1099
all 9979
all 9980
+ 800 142
s 9982
* 9983 5
s 9984
= 775 9985
imp 9986 89
all 9987
imp 9988 89
* 1 9985
+ 9990 127
= 17 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9989 9996
imp 9997 89
imp 9998 89
imp 9981 9999
imp 10000 89
imp 10001 89
imp 1083 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 6293
+ 7769 622
= 184 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 1099
all 10017
all 10018
+ 833 142
s 10020
* 10021 5
s 10022
= 775 10023
imp 10024 89
all 10025
imp 10026 89
* 1 10023
+ 10028 127
= 17 10029
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
imp 10027 10034
imp 10035 89
imp 10036 89
imp 10019 10037
imp 10038 89
imp 10039 89
imp 1083 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 6303
all 10049
= 3364 9781
imp 10051 89
all 10052
imp 10053 89
+ 9786 285
= 17 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10054 10060
imp 10061 89
imp 10062 89
imp 9779 10063
imp 10064 89
imp 10065 89
imp 1083 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
= 775 9847
imp 10075 89
all 10076
imp 10077 89
+ 9852 127
= 17 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10078 10084
imp 10085 89
imp 10086 89
imp 9845 10087
imp 10088 89
imp 10089 89
imp 1083 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
v n12
+ 10099 622
= 184 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 1099
all 10105
all 10106
+ 7552 142
s 10108
* 10109 5
s 10110
= 775 10111
imp 10112 89
all 10113
imp 10114 89
* 1 10111
+ 10116 127
= 17 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10115 10122
imp 10123 89
imp 10124 89
imp 10107 10125
imp 10126 89
imp 10127 89
imp 1083 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 1227
all 10137
all 10138
imp 10098 10139
spec 1610 142 2396
spec 10140 17 10141
mp 10074 10142 2396
spec 10050 1 10143
spec 10011 5 10144
imp 621 1099
all 10146
all 10147
s 7752
= 3364 10149
imp 10150 89
all 10151
imp 10152 89
* 1 10149
+ 10154 285
= 17 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 10153 10160
imp 10161 89
imp 10162 89
imp 10148 10163
imp 10164 89
imp 10165 89
imp 1083 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
= 1 585
refl 143
law 10176
subst 10175 143 127 2396 10177
subst 10174 127 143 10178 2396
mp 9973 10145 10179
mp 368 2396 10180
intro 10181
gen 10182
mp 146 2396 10183
intro 10184
dne 10185
intro 10186
intro 10187
gen 10188
gen 10189
intro 10190
gen 10191
gen 10192
mp 1652 9936 10193
intro 10194
+ 800 905
= 184 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 1099
all 10201
all 10202
+ 622 671
s 10204
* 10205 5
s 10206
= 775 10207
imp 10208 89
all 10209
imp 10210 89
* 1 10207
+ 10212 127
= 17 10213
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 10211 10218
imp 10219 89
imp 10220 89
imp 10203 10221
imp 10222 89
imp 10223 89
imp 1083 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 1227
all 10233
imp 1607 10234
all 10235
+ 629 0
= 184 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 1099
all 10242
all 10243
+ 285 0
s 10245
* 10246 5
s 10247
= 775 10248
imp 10249 89
all 10250
imp 10251 89
* 1 10248
+ 10253 127
= 17 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10252 10259
imp 10260 89
imp 10261 89
imp 10244 10262
imp 10263 89
imp 10264 89
imp 1083 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 1201
all 10274
ind 1607
imp 1911 1227
spec 1538 5 2396
spec 10277 1 10278
imp 1618 3377
imp 10280 89
imp 10281 89
imp 1083 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 9703 1911
imp 10290 10291
imp 9806 119
imp 9837 10293
all 10294
spec 1567 17 2396
spec 10295 5 10296
spec 10292 1 10297
mp 1563 10298 2396
= 672 10149
imp 10300 89
all 10301
imp 10302 89
+ 10154 142
= 17 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10303 10309
imp 10310 89
imp 10311 89
imp 10148 10312
imp 10313 89
imp 10314 89
imp 1083 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
add0 17
law 10324
subst 10323 2661 17 10325 2396
mp 1491 10299 10326
mp 119 10279 10327
intro 10328
gen 10329
mp 10275 10276 10330
+ 833 629
= 184 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 1099
all 10337
all 10338
+ 629 285
s 10340
* 10341 5
s 10342
= 775 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 127
= 17 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
imp 10356 89
imp 10339 10357
imp 10358 89
imp 10359 89
imp 1083 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
s 148
* 10369 1
= 5 10370
imp 10371 89
imp 10368 10372
imp 10373 89
imp 10374 89
all 10375
s 1569
= 184 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 1099
all 10382
all 10383
s 1578
* 10385 5
s 10386
= 775 10387
imp 10388 89
all 10389
imp 10390 89
* 1 10387
+ 10392 127
= 17 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 10391 10398
imp 10399 89
imp 10400 89
imp 10384 10401
imp 10402 89
imp 10403 89
imp 1083 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
s 10332
= 184 10413
imp 10414 89
all 10415
imp 10416 89
imp 10417 1099
all 10418
all 10419
s 10341
* 10421 5
s 10422
= 775 10423
imp 10424 89
all 10425
imp 10426 89
* 1 10423
+ 10428 127
= 17 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10427 10434
imp 10435 89
imp 10436 89
imp 10420 10437
imp 10438 89
imp 10439 89
imp 1083 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
+ 7552 800
= 184 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 1099
all 10454
all 10455
* 10377 5
s 10457
= 775 10458
imp 10459 89
all 10460
imp 10461 89
* 1 10458
+ 10463 127
= 17 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10462 10469
imp 10470 89
imp 10471 89
imp 10456 10472
imp 10473 89
imp 10474 89
imp 1083 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
+ 285 127
s 10484
* 10485 1
= 5 10486
imp 10487 89
imp 10483 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10448 10493
spec 1501 150 2396
spec 10494 1 10495
+ 127 6
s 150
+ 142 183
= 10499 1
+ 51 5119
= 1 10369
= 10369 1
+ 5119 51
+ 9173 51
= 10505 1
+ 51 127
+ 5 10507
spec 2527 127 2533
+ 127 51
+ 5 10510
+ 142 51
+ 17 10512
= 10513 25
spec 8496 51 8497
refl 10511
law 10516
subst 10514 10510 10507 10515 10517
+ 9173 1
+ 17 143
= 10519 10520
= 174 2528
all 10522
spec 23 5 2396
spec 10523 127 10524
spec 10521 51 10525
subst 10506 10511 10508 10518 10526
subst 10506 10508 10501 10509 10527
s 5119
= 1 10505
+ 5119 0
s 10531
+ 9173 0
s 10533
= 10534 208
add0 5119
law 10536
refl 10532
law 10538
subst 10535 10531 5119 10537 10539
addS 5119 0
law 10541
subst 10506 10532 10529 10540 10542
refl 10504
law 10544
subst 10530 10504 10529 10543 10545
= 10369 208
refl 10498
law 10548
subst 10547 150 5119 9198 10549
subst 10503 10529 10504 10546 10550
subst 10503 10504 10501 10528 10551
subst 10502 10498 10501 10552 10549
+ 127 2490
+ 142 2640
= 10555 1
+ 51 150
+ 51 148
= 10558 246
refl 10557
law 10560
subst 10559 150 5119 9198 10561
+ 142 246
+ 51 143
= 10563 10564
+ 285 8
+ 5 5232
= 10566 10567
all 10568
spec 34 127 2396
spec 10569 51 10570
spec 10565 5 10571
subst 10556 10557 10501 10562 10572
= 10499 143
refl 10497
law 10575
subst 10574 6 2490 2675 10576
subst 10500 10554 10501 10573 10577
subst 10500 10501 10498 10553 10578
subst 10323 10497 10498 10579 2396
mp 10412 10496 10580
subst 1387 5 10370 2396 4662
* 1 10369
* 5 10485
= 10584 1
+ 3287 5689
+ 1 10586
* 10485 5
= 1 10588
= 10588 1
+ 51 9173
* 10591 1
+ 127 285
+ 51 10593
* 10594 5
= 10595 1
* 9173 1
+ 55 10597
* 10593 5
+ 247 10599
= 10600 1
+ 1 10597
+ 5 10599
= 10603 8
= 10599 1
+ 70 1801
+ 163 1766
= 10607 1
+ 3287 1801
+ 5676 1766
+ 5676 1
= 10610 10611
spec 6517 1 6518
refl 10609
law 10614
subst 10612 1801 5689 10613 10615
+ 1 1766
= 10607 10617
refl 10606
law 10619
subst 10618 70 3287 6138 10620
subst 10608 10609 10586 10616 10621
* 10593 1
+ 364 1768
= 10623 10624
* 3238 1
+ 1801 59
= 10626 10627
all 10628
spec 80 17 2396
spec 10629 142 10630
spec 10625 1 10631
subst 10605 10606 10586 10622 10632
refl 10602
law 10634
subst 10604 10597 10586 10633 10635
+ 1 10599
= 10600 10637
refl 10598
law 10639
subst 10638 55 1 2715 10640
subst 10601 10602 10587 10636 10641
* 10594 1
+ 55 10623
= 10643 10644
spec 2823 9173 2824
spec 10645 1 10646
subst 10596 10598 10587 10642 10647
= 10588 64
= 10485 1
+ 10593 51
= 10651 1
+ 51 142
+ 17 10653
+ 127 246
+ 51 128
= 10655 10656
+ 142 8
+ 5 143
= 10658 10659
all 10660
spec 34 17 2396
spec 10661 51 10662
spec 10657 142 10663
+ 127 4785
= 10665 128
spec 8620 51 8621
refl 10513
law 10668
subst 10666 10512 10653 10667 10669
+ 10593 1
+ 127 5232
= 10671 10672
+ 3238 1
= 10674 10658
all 10675
spec 23 17 2396
spec 10676 142 10677
spec 10673 51 10678
subst 10652 10513 10654 10670 10679
subst 10652 10654 10591 10664 10680
s 9173
= 1 10651
+ 10593 0
s 10684
= 10685 208
add0 9173
law 10687
refl 10534
law 10689
subst 10686 10533 9173 10688 10690
addS 9173 0
law 10692
subst 10652 10534 10682 10691 10693
refl 10505
law 10695
subst 10683 10505 10682 10694 10696
= 10485 208
spec 8620 17 8621
refl 10369
law 10700
subst 10698 148 9173 10699 10701
subst 10650 10682 10505 10697 10702
subst 10650 10505 10591 10681 10703
refl 10370
law 10705
subst 10649 10369 10591 10704 10706
subst 10590 10592 10587 10648 10707
subst 10589 10370 10587 10708 10706
* 1 10591
* 5 10594
= 10711 1
* 1 9173
+ 52 10713
* 5 51
* 5 10593
+ 10715 10716
= 10717 1
+ 1 10713
+ 5 10716
= 10720 8
* 5 128
+ 5676 59
= 10722 10723
spec 74 1 2396
spec 73 17 10725
spec 10724 142 10726
refl 10719
law 10728
subst 10721 10713 10586 10727 10729
+ 1 10716
= 10717 10731
spec 53 1 2396
refl 10714
law 10734
subst 10732 52 1 10733 10735
subst 10718 10719 10587 10730 10736
* 5 246
+ 10715 59
= 10738 10739
spec 73 51 10725
spec 10740 9173 10741
subst 10712 10714 10587 10737 10742
= 10584 59
refl 10583
law 10745
subst 10744 10369 10591 10704 10746
subst 10585 10710 10587 10743 10747
subst 10585 10587 10370 10709 10748
= 1768 69
imp 10750 89
all 10751
imp 10752 89
imp 6299 10753
= 5627 69
imp 10755 89
all 10756
imp 10757 89
imp 9275 10758
all 10759
spec 375 127 2396
spec 10760 1 10761
spec 10754 10369 10762
imp 10483 6303
spec 10764 1 2396
mp 10368 10765 2396
mp 6293 10763 10766
subst 6303 10583 10370 10749 10767
subst 6303 10370 5 10582 10768
intro 10769
mp 10371 2396 2396
intro 10771
intro 10772
mp 10373 2396 10773
intro 10774
dne 10775
mp 10371 10770 10776
intro 10777
mp 10368 2396 2396
intro 10779
intro 10780
mp 10373 2396 10781
intro 10782
dne 10783
mp 10368 10778 10784
intro 10785
mp 10374 10786 2396
mp 9336 2396 10787
intro 10788
gen 10789
mp 10376 10581 10790
intro 10791
dne 10792
intro 10793
gen 10794
intro 10795
gen 10796
mp 10236 10331 10797
intro 10798
gen 10799
gen 10800
mp 1611 10195 10801
intro 10802
= 184 4492
imp 10804 89
all 10805
imp 10806 89
imp 10807 1099
all 10808
all 10809
* 3650 5
s 10811
= 672 10812
imp 10813 89
all 10814
imp 10815 89
* 1 10812
+ 10817 142
= 17 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10816 10823
imp 10824 89
imp 10825 89
imp 10810 10826
imp 10827 89
imp 10828 89
imp 1083 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
= 775 10812
imp 10838 89
all 10839
imp 10840 89
+ 10817 127
= 17 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10841 10847
imp 10848 89
imp 10849 89
imp 10810 10850
imp 10851 89
imp 10852 89
imp 1083 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 119
imp 10837 10862
all 10863
all 10864
imp 1567 10865
all 10866
= 672 248
imp 10868 89
all 10869
imp 10870 89
+ 253 142
= 17 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10871 10877
imp 10878 89
imp 10879 89
imp 1102 10880
imp 10881 89
imp 10882 89
imp 1083 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 1444 119
imp 10891 10892
all 10893
all 10894
ind 1567
spec 1445 1 2396
mp 1444 10897 2396
subst 1041 1 51 10898 4172
spec 1445 5 2396
mp 10891 10900 2396
subst 1911 51 1 10899 10901
intro 10902
intro 10903
gen 10904
gen 10905
mp 10895 10896 10906
= 17 414
imp 10908 89
imp 9703 10909
imp 10910 89
imp 10911 89
all 10912
= 184 4504
imp 10914 89
all 10915
imp 10916 89
imp 10917 1099
all 10918
all 10919
s 905
* 10921 5
s 10922
= 775 10923
imp 10924 89
all 10925
imp 10926 89
* 1 10923
+ 10928 127
= 17 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
imp 10936 89
imp 10920 10937
imp 10938 89
imp 10939 89
imp 1083 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
= 5 681
imp 10949 89
imp 9806 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10948 10955
spec 1501 17 2396
spec 10956 5 10957
mp 10837 10958 2396
= 17 681
imp 10960 89
imp 9806 10961
imp 10962 89
imp 10963 89
all 10964
= 672 10923
imp 10966 89
all 10967
imp 10968 89
+ 10928 142
= 17 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10969 10975
imp 10976 89
imp 10977 89
imp 10920 10978
imp 10979 89
imp 10980 89
imp 1083 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
= 184 9883
imp 10990 89
all 10991
imp 10992 89
imp 10993 1099
all 10994
all 10995
s 4492
* 10997 5
s 10998
= 775 10999
imp 11000 89
all 11001
imp 11002 89
* 1 10999
+ 11004 127
= 17 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11003 11010
imp 11011 89
imp 11012 89
imp 10996 11013
imp 11014 89
imp 11015 89
imp 1083 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
* 673 1
= 5 11025
imp 11026 89
imp 10098 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11024 11032
spec 1501 127 2396
spec 11033 5 11034
mp 10989 11035 2396
= 127 17
= 142 1
* 673 17
= 11039 1
mp 10960 2396 2396
intro 11041
intro 11042
mp 10962 2396 11043
intro 11044
dne 11045
subst 1690 17 681 11046 4464
= 11039 11025
= 3364 9847
imp 11049 89
all 11050
imp 11051 89
+ 9852 285
= 17 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11052 11058
imp 11059 89
imp 11060 89
imp 9845 11061
imp 11062 89
imp 11063 89
imp 1083 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 10098 1911
imp 11072 11073
= 775 9885
imp 11075 89
all 11076
imp 11077 89
+ 9890 127
= 17 11079
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 11078 11084
imp 11085 89
imp 11086 89
imp 9882 11087
imp 11088 89
imp 11089 89
imp 1083 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 119
imp 9910 11099
all 11100
spec 11101 5 2396
spec 11074 1 11102
= 127 678
imp 11104 89
imp 9837 11105
mp 9837 2396 2396
intro 11107
intro 11108
mp 11106 2396 11109
intro 11110
dne 11111
mp 9837 11103 11112
mp 9806 2396 2396
intro 11114
intro 11115
mp 10962 2396 11116
intro 11117
dne 11118
mp 9806 11113 11119
refl 678
law 11121
subst 11048 5 1 11120 11122
subst 11040 681 17 11047 11123
mp 11104 2396 2396
intro 11125
intro 11126
mp 11106 2396 11127
intro 11128
dne 11129
subst 11038 678 17 11124 11130
mp 11037 2396 11131
intro 11132
gen 11133
mp 10965 11036 11134
intro 11135
dne 11136
mp 37 2396 11137
intro 11138
gen 11139
mp 10913 10959 11140
intro 11141
dne 11142
intro 11143
intro 11144
gen 11145
gen 11146
intro 11147
gen 11148
mp 10867 10907 11149
mp 1568 10803 11150
intro 11151
spec 92 5 2396
subst 1227 5 1 2396 11153
intro 11154
gen 11155
gen 11156
mp 1539 11152 11157
intro 11158
= 17 208
imp 11160 89
all 11161
spec 448 5 2396
mp 284 11163 2396
= 17 58
imp 11165 89
imp 1128 11166
imp 11167 89
imp 11168 89
all 11169
= 184 673
imp 11171 89
all 11172
imp 11173 89
imp 11174 1099
all 11175
all 11176
* 1015 5
s 11178
= 672 11179
imp 11180 89
all 11181
imp 11182 89
* 1 11179
+ 11184 142
= 17 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11183 11190
imp 11191 89
imp 11192 89
imp 11177 11193
imp 11194 89
imp 11195 89
imp 1083 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
spec 1501 1 2396
spec 1500 5 11205
subst 10174 17 208 2396 2396
mp 11204 11206 11207
spec 1824 1 2396
subst 1690 17 58 2396 4464
= 1799 64
subst 11211 127 6 2396 6428
subst 9291 58 17 11210 11212
mp 365 11209 11213
intro 11214
intro 11215
mp 11165 2396 2396
intro 11217
intro 11218
mp 11167 2396 11219
intro 11220
dne 11221
mp 11165 11216 11222
intro 11223
mp 1128 2396 2396
intro 11225
intro 11226
mp 11167 2396 11227
intro 11228
dne 11229
mp 1128 11224 11230
intro 11231
mp 11168 11232 2396
mp 1826 2396 11233
intro 11234
gen 11235
mp 11170 11208 11236
intro 11237
dne 11238
mp 368 2396 11239
intro 11240
gen 11241
mp 11162 11164 11242
intro 11243
dne 11244
intro 11245
intro 11246
gen 11247
gen 11248
mp 1536 11159 11249
intro 11250
= 1801 4744
imp 11252 89
all 11253
= 1768 127
imp 11255 89
all 11256
imp 11257 89
+ 142 127
+ 11259 1
= 11260 142
imp 11261 89
all 11262
imp 11263 89
spec 102 142 2396
subst 9267 0 17 8040 11265
intro 11266
= 128 0
imp 11268 89
all 11269
imp 11270 89
spec 1522 17 2396
+ 946 1
+ 0 142
= 11273 11274
imp 11275 89
all 11276
imp 11277 89
+ 0 5
= 10674 11279
imp 11280 89
all 11281
imp 11282 89
= 143 0
imp 11284 89
all 11285
imp 11286 89
imp 11283 11287
+ 585 1
= 11289 18
imp 11290 89
all 11291
imp 11292 89
imp 11293 5236
all 11294
spec 181 17 2396
spec 11295 0 11296
spec 11288 127 11297
= 11260 11274
imp 11299 89
all 11300
imp 11301 89
= 11273 11259
imp 11303 89
all 11304
imp 11305 89
+ 142 285
+ 11307 1
+ 285 142
= 11308 11309
imp 11310 89
all 11311
imp 11312 89
+ 11309 1
= 11314 5
imp 11315 89
all 11316
imp 11317 89
= 11308 5
imp 11319 89
all 11320
imp 11321 89
imp 11318 11322
imp 11313 11323
+ 285 622
+ 11325 1
= 11326 17
imp 11327 89
all 11328
imp 11329 89
= 11326 5
imp 11331 89
all 11332
imp 11333 89
imp 123 11334
imp 11330 11335
all 11336
spec 140 3620 2396
spec 11337 4744 11338
spec 11324 5122 11339
= 3620 4744
= 946 1
imp 11342 11322
spec 125 3620 2396
spec 11343 4744 11344
= 1 11259
spec 8496 17 8497
refl 4744
law 11348
subst 11346 4744 3620 11347 11349
mp 11341 11345 11350
mp 11306 11340 11351
= 143 11274
imp 11353 89
all 11354
imp 11355 89
= 11314 285
imp 11357 89
all 11358
imp 11359 89
imp 5240 11318
imp 11360 11361
+ 622 285
+ 11363 1
= 11364 17
imp 11365 89
all 11366
imp 11367 89
= 11364 5
imp 11369 89
all 11370
imp 11371 89
imp 123 11372
imp 11368 11373
all 11374
spec 140 4744 2396
spec 11375 127 11376
spec 11362 5122 11377
mp 11264 11378 2396
= 127 5122
imp 11038 5240
spec 125 127 2396
spec 11381 5122 11382
= 1 11274
spec 3 127 2396
refl 5122
law 11386
subst 11384 5122 127 11385 11387
mp 11380 11383 11388
mp 11356 11379 11389
mp 11302 11352 11390
mp 11278 11298 11391
mp 11271 11272 11392
mp 1689 11267 11393
intro 11394
= 7483 142
imp 11396 89
all 11397
imp 11398 89
= 11260 1766
imp 11400 89
all 11401
imp 11402 89
= 11314 6367
imp 11404 89
all 11405
imp 11406 89
+ 6367 1
= 11408 5
imp 11409 89
all 11410
imp 11411 89
imp 11412 11318
imp 11407 11413
spec 11375 1801 11376
spec 11414 127 11415
= 4744 1801
= 11259 1
imp 11418 11318
spec 125 4744 2396
spec 11419 1801 11420
= 1 1766
refl 1801
law 11423
subst 11422 1801 4744 2396 11424
mp 11417 11421 11425
mp 11403 11416 11426
= 7275 142
imp 11428 89
all 11429
imp 11430 89
= 7483 6360
imp 11432 89
all 11433
imp 11434 89
* 622 127
= 11408 11436
imp 11437 89
all 11438
imp 11439 89
+ 11436 1
= 11441 5
imp 11442 89
all 11443
imp 11444 89
imp 11445 11412
imp 11440 11446
+ 8477 1
= 11448 17
imp 11449 89
all 11450
imp 11451 89
= 11448 5
imp 11453 89
all 11454
imp 11455 89
imp 123 11456
imp 11452 11457
all 11458
spec 140 1801 2396
spec 11459 1799 11460
spec 11447 127 11461
= 5232 285
imp 11463 89
all 11464
imp 11465 89
= 11408 5626
imp 11467 89
all 11468
imp 11469 89
imp 123 11470
imp 4628 11471
= 4633 629
imp 11473 89
all 11474
imp 11475 89
+ 8651 1
= 11477 7059
imp 11478 89
all 11479
imp 11480 89
imp 123 11481
imp 11476 11482
all 11483
= 9162 127
imp 11485 89
all 11486
imp 11487 89
+ 8824 1
= 11489 163
imp 11490 89
all 11491
imp 11492 89
imp 123 11493
imp 11488 11494
all 11495
all 11496
spec 172 142 2396
spec 11497 142 11498
spec 11484 1 11499
spec 11472 5 11500
spec 107 142 2396
mp 11466 11501 11502
imp 398 390
spec 221 5 2396
spec 11504 1 11505
mp 215 11506 2396
mp 219 11503 11507
mp 11435 11462 11508
= 1799 127
= 6360 1
imp 11511 11445
spec 125 1799 2396
spec 11512 127 11513
mp 11510 11514 2396
mp 11431 11509 11515
mp 11399 11427 11516
mp 11264 11395 11517
mp 11258 2396 11518
intro 11519
= 5627 142
imp 11521 89
all 11522
imp 11523 89
spec 11522 1 2396
= 7040 11259
+ 1 5626
= 11527 7834
= 5626 142
imp 11528 11529
+ 1 8651
= 11531 13
= 8651 5
imp 11532 11533
all 11534
spec 46 1768 2396
spec 11535 127 11536
spec 11530 142 11537
= 8154 1
+ 6360 1768
+ 11436 5626
= 11541 1
* 285 25
* 622 150
= 11544 1
= 11544 5627
refl 11543
law 11547
subst 11546 25 5 2396 11548
subst 11545 1766 11259 2396 11549
= 1 11544
* 622 128
+ 11436 5627
= 11552 11553
* 629 8
+ 7059 6938
= 11555 11556
all 11557
spec 74 285 2396
spec 11558 17 11559
spec 11554 1 11560
subst 11551 11543 11540 11561 11548
subst 11542 11543 11259 11550 11562
= 8154 11527
= 1 11436
refl 6360
law 11566
subst 11565 6360 142 2396 11567
refl 7040
law 11569
subst 11564 142 6360 11568 11570
subst 11539 11540 11259 11563 11571
mp 11526 11538 11572
mp 11255 11525 11573
intro 11574
mp 11524 2396 11575
intro 11576
gen 11577
mp 122 2396 11578
intro 11579
dne 11580
mp 11258 2396 11581
intro 11582
mp 215 11520 11583
intro 11584
dne 11585
mp 11258 2396 11586
intro 11587
gen 11588
mp 11254 2396 11589
intro 11590
dne 11591
mp 9336 2396 11592
intro 11593
gen 11594
mp 367 2396 11595
intro 11596
dne 11597
intro 11598
intro 11599
gen 11600
gen 11601
gen 11602
mp 1532 11251 11603
intro 11604
spec 229 1 2396
spec 228 0 11606
mp 1521 11607 2396
mp 112 11608 7941
intro 11609
gen 11610
mp 1523 11605 11611
intro 11612
= 51 1
imp 11614 89
imp 1169 11615
spec 204 51 2396
spec 11616 1 11617
mp 1169 11618 9718
subst 1041 1 51 2396 4172
mp 11614 11619 11620
intro 11621
spec 1514 1 2396
mp 1513 11623 2396
mp 1170 11622 11624
intro 11625
intro 11626
gen 11627
mp 1518 11613 11628
intro 11629
spec 1508 1 2396
spec 1507 51 11631
mp 1513 11632 2396
mp 97 11633 6172
intro 11634
gen 11635
mp 1515 11630 11636
intro 11637
imp 390 1911
imp 136 11639
spec 229 5 2396
spec 11640 1 11641
imp 207 136
imp 1227 11643
spec 1210 5 2396
spec 11644 1 11645
mp 1201 11646 2396
mp 207 11647 2396
mp 123 11642 11648
spec 1210 1 2396
spec 1209 5 11650
mp 394 11651 2396
mp 1203 11652 2396
mp 219 11649 11653
mp 119 2396 11654
intro 11655
subst 119 0 5 6473 2396
intro 11657
= 48 17
imp 11659 89
all 11660
imp 11661 89
spec 1196 5 2396
subst 526 1 0 2396 2396
mp 11662 11663 11664
mp 1202 11658 11665
subst 1041 1 5 11666 4172
mp 119 2396 11667
intro 11668
mp 207 11656 11669
intro 11670
dne 11671
mp 119 2396 11672
intro 11673
subst 1911 0 1 4173 2396
intro 11675
spec 1196 1 2396
subst 394 5 0 2396 2396
mp 1195 11677 11678
mp 206 11676 11679
mp 119 2396 11680
intro 11681
mp 1203 11674 11682
intro 11683
dne 11684
intro 11685
intro 11686
gen 11687
gen 11688
mp 1509 11638 11689
intro 11690
imp 1457 355
all 11692
imp 1504 11693
all 11694
imp 1444 355
all 11696
ind 1504
spec 350 0 2396
subst 355 51 1 10899 11699
intro 11700
gen 11701
mp 11697 11698 11702
= 5 414
imp 11704 89
imp 9703 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 10861 11710
spec 1501 5 2396
spec 11711 1 11712
mp 1457 11713 2396
subst 1387 5 1492 2396 4662
= 246 678
imp 11716 89
all 11717
imp 11718 89
imp 355 11719
imp 7666 11720
spec 362 183 2396
spec 11721 1 11722
spec 350 17 2396
mp 7662 11723 11724
imp 9703 355
spec 11726 1 2396
mp 1491 11727 2396
mp 355 11725 11728
subst 355 1492 5 11715 11729
intro 11730
mp 1493 2396 2396
intro 11732
intro 11733
mp 1495 2396 11734
intro 11735
dne 11736
mp 1493 11731 11737
intro 11738
mp 1491 2396 2396
intro 11740
intro 11741
mp 1495 2396 11742
intro 11743
dne 11744
mp 1491 11739 11745
intro 11746
mp 1496 11747 2396
mp 284 2396 11748
intro 11749
gen 11750
mp 1498 11714 11751
intro 11752
dne 11753
intro 11754
gen 11755
intro 11756
gen 11757
mp 11695 11703 11758
mp 1505 11691 11759
intro 11760
imp 10913 89
= 127 681
imp 11763 89
imp 9806 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
s 11039
= 7 11770
imp 11771 89
all 11772
imp 11773 89
* 1 11770
+ 11775 5
= 127 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11774 11781
imp 11782 89
imp 11783 89
all 11784
imp 3900 89
all 11786
imp 11787 89
all 11788
spec 446 5 2396
spec 11789 1 11790
spec 444 127 11791
= 142 11025
imp 11793 89
imp 10098 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
spec 11797 1 2396
= 142 1076
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
imp 1075 11805
imp 11806 89
= 622 273
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 271 11812
imp 11813 89
= 622 1091
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 1090 11819
imp 11820 89
imp 11814 11821
imp 1615 11822
all 11823
all 11824
= 184 1620
imp 11826 89
all 11827
imp 11828 89
+ 1625 17
= 142 11830
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 11829 11835
imp 11836 89
imp 11837 89
imp 11825 11838
imp 11839 89
imp 11840 89
imp 11807 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
spec 9804 17 2396
= 1071 4112
imp 11848 89
all 11849
imp 11850 89
+ 4117 51
= 127 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11851 11857
imp 11858 89
* 296 142
s 11860
= 1086 11861
imp 11862 89
all 11863
imp 11864 89
* 1 11861
+ 11866 1084
= 285 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11865 11872
imp 11873 89
imp 857 11874
imp 1461 11875
all 11876
all 11877
imp 11878 11784
imp 11879 89
imp 11880 89
imp 11859 11881
imp 11882 89
spec 11844 5 2396
mp 11859 2396 2396
= 775 4504
imp 11886 89
all 11887
imp 11888 89
+ 10149 1
* 1015 285
s 11891
= 11890 11892
imp 11893 89
all 11894
imp 11895 89
* 1 11892
+ 11897 7752
= 622 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 11896 11903
imp 11904 89
imp 4305 11905
imp 11889 11906
* 296 622
s 11908
= 1086 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 1084
= 629 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
imp 638 11922
imp 10993 11923
all 11924
spec 11925 5 2396
spec 11907 1 11926
= 4633 4492
imp 11928 89
all 11929
imp 11930 89
= 9162 5
imp 11932 89
all 11933
imp 11934 89
imp 11935 2419
imp 3316 11936
spec 2462 622 2463
spec 11937 905 11938
mp 1461 11939 2396
spec 117 622 2396
mp 11931 11940 11941
mp 10807 11927 11942
mp 857 11943 2396
intro 11944
intro 11945
gen 11946
gen 11947
mp 11878 2396 11948
mp 11783 11949 2396
intro 11950
mp 11880 11885 11951
intro 11952
mp 11883 11884 11953
intro 11954
mp 11846 11847 11955
intro 11956
mp 9806 2396 11957
+ 1466 1
* 3650 17
s 11960
= 11959 11961
imp 11962 89
all 11963
imp 11964 89
* 1 11961
+ 11966 1465
= 127 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11965 11972
imp 11973 89
= 672 11961
imp 11975 89
all 11976
imp 11977 89
+ 11966 142
= 127 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11978 11984
imp 11985 89
* 10921 127
s 11987
= 3364 11988
imp 11989 89
all 11990
imp 11991 89
* 1 11988
+ 11993 285
= 142 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11992 11999
imp 12000 89
= 7 11988
imp 12002 89
all 12003
imp 12004 89
+ 11993 5
= 142 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12005 12011
imp 12012 89
imp 12013 11038
imp 12001 12014
* 10997 142
s 12016
= 184 12017
imp 12018 89
all 12019
imp 12020 89
* 1 12017
+ 12022 17
= 285 12023
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 12021 12028
imp 12029 89
= 7 12017
imp 12031 89
all 12032
imp 12033 89
+ 12022 5
= 285 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12034 12040
imp 12041 89
imp 12042 119
imp 12030 12043
all 12044
spec 4309 671 4330
spec 12045 127 12046
spec 12015 681 12047
mp 11986 12048 2396
= 3364 673
imp 12050 89
all 12051
imp 12052 89
= 4466 905
imp 12054 89
all 12055
imp 12056 89
* 905 127
s 12058
= 7 12059
imp 12060 89
all 12061
imp 12062 89
* 1 12059
+ 12064 5
= 142 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 12063 12070
imp 12071 89
+ 1620 1
= 12073 11988
imp 12074 89
all 12075
imp 12076 89
+ 11993 1619
= 142 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 12077 12083
imp 12084 89
imp 12072 12085
imp 12057 12086
imp 10807 11875
all 12088
spec 12089 142 2396
spec 12087 1 12090
spec 107 671 2396
mp 12053 12091 12092
mp 11783 12093 2396
mp 11974 12049 12094
mp 11763 11958 12095
intro 12096
mp 11766 11800 12097
intro 12098
mp 11799 2396 12099
intro 12100
gen 12101
mp 11785 11792 12102
intro 12103
dne 12104
intro 12105
mp 928 2396 2396
intro 12107
intro 12108
mp 1447 2396 12109
intro 12110
dne 12111
mp 928 12106 12112
intro 12113
mp 1131 2396 2396
intro 12115
intro 12116
mp 1447 2396 12117
intro 12118
dne 12119
mp 1131 12114 12120
intro 12121
mp 1448 2396 2396
intro 12123
intro 12124
mp 1450 2396 12125
intro 12126
dne 12127
mp 1448 12122 12128
intro 12129
mp 1083 2396 2396
intro 12131
intro 12132
mp 1450 2396 12133
intro 12134
dne 12135
mp 1083 12130 12136
intro 12137
mp 1451 12138 2396
mp 11769 2396 12139
intro 12140
gen 12141
mp 1453 2396 12142
intro 12143
dne 12144
mp 11762 2396 12145
intro 12146
gen 12147
mp 1456 2396 12148
intro 12149
dne 12150
intro 12151
gen 12152
gen 12153
mp 1502 11761 12154
intro 12155
= 672 4112
imp 12157 89
all 12158
imp 12159 89
+ 4117 142
= 127 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 12160 12166
imp 12167 89
imp 4125 4757
imp 12168 12169
all 4250
= 622 727
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 726 12176
imp 12177 89
imp 12178 119
imp 3402 12179
all 12180
all 12181
all 12182
spec 740 5 2396
spec 12183 1 12184
spec 738 0 12185
spec 12171 17 12186
spec 12170 51 12187
mp 1432 12188 2396
mp 1083 12189 2396
intro 12190
mp 1432 2396 2396
intro 12192
intro 12193
mp 1434 2396 12194
intro 12195
dne 12196
mp 1432 12191 12197
intro 12198
mp 1102 2396 2396
intro 12200
intro 12201
mp 1434 2396 12202
intro 12203
dne 12204
mp 1102 12199 12205
intro 12206
mp 1435 2396 2396
intro 12208
intro 12209
mp 1437 2396 12210
intro 12211
dne 12212
mp 1435 12207 12213
intro 12214
mp 1437 2396 12133
intro 12216
dne 12217
mp 1083 12215 12218
intro 12219
mp 1438 12220 2396
mp 4428 2396 12221
intro 12222
gen 12223
mp 1440 2396 12224
intro 12225
dne 12226
mp 1301 2396 12227
intro 12228
gen 12229
mp 1443 2396 12230
intro 12231
dne 12232
intro 12233
gen 12234
mp 1446 12156 12235
intro 12236
imp 489 1419
all 12238
all 12239
= 7 6
imp 12241 89
all 12242
imp 12243 89
imp 9513 1419
spec 12239 208 2396
spec 12245 1 12246
spec 107 208 2396
mp 12244 12247 12248
gen 12249
intro 12250
all 12245
imp 12239 12252
all 12253
= 7 0
imp 12255 89
all 12256
imp 12257 89
imp 12258 1419
all 12259
ind 12239
spec 196 1 2396
imp 112 201
imp 265 12263
spec 3021 0 3024
spec 12264 1 12265
mp 12258 12266 2396
mp 112 12267 7941
mp 195 12262 12268
intro 12269
dne 12270
intro 12271
gen 12272
mp 12260 12261 12273
spec 1222 1 2396
imp 11615 1169
imp 355 12276
spec 225 51 2396
spec 12277 1 12278
mp 355 12279 7946
refl 51
law 12281
subst 1170 51 1 2396 12282
mp 1170 2396 12283
intro 12284
mp 11615 12280 12285
mp 1169 12275 12286
mp 1178 12287 2396
imp 1177 1383
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 533 1419
spec 12294 1 2396
mp 489 12295 2396
mp 1169 11618 2396
mp 11614 12297 11620
intro 12298
mp 1171 12296 12299
imp 607 89
imp 1177 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
spec 12304 1 2396
imp 1227 1201
imp 900 12308
spec 1231 1 2396
spec 1230 5 12310
spec 12309 17 12311
mp 394 12312 2396
mp 900 12313 2396
mp 526 2904 12314
intro 12315
mp 12290 12307 12316
intro 12317
intro 12318
mp 1414 2396 9372
intro 12320
dne 12321
mp 394 12319 12322
intro 12323
mp 1414 2396 2906
intro 12325
dne 12326
mp 1177 12324 12327
intro 12328
mp 1415 12329 2396
mp 12306 2396 12330
intro 12331
gen 12332
mp 1417 12300 12333
intro 12334
dne 12335
intro 12336
mp 489 2396 2396
intro 12338
intro 12339
mp 1213 2396 12340
intro 12341
dne 12342
mp 489 12337 12343
intro 12344
mp 1213 2396 9715
intro 12346
dne 12347
mp 1169 12345 12348
intro 12349
mp 1214 2396 2396
intro 12351
intro 12352
mp 1216 2396 12353
intro 12354
dne 12355
mp 1214 12350 12356
intro 12357
mp 1216 2396 9372
intro 12359
dne 12360
mp 394 12358 12361
intro 12362
mp 1217 12363 2396
mp 12293 2396 12364
intro 12365
gen 12366
mp 1219 12288 12367
intro 12368
dne 12369
mp 1418 2396 12370
intro 12371
imp 92 89
imp 1177 12373
imp 12374 89
spec 1416 1 2396
mp 92 2904 9606
intro 12377
mp 12375 12376 12378
intro 12379
mp 1418 2396 12380
intro 12381
mp 1178 12372 12382
intro 12383
dne 12384
mp 1418 2396 12385
intro 12386
imp 5488 89
imp 1413 12388
imp 12389 89
spec 1416 1070 2396
mp 1413 2396 2396
spec 102 1070 2396
subst 5488 0 1 4173 12393
mp 5488 12392 12394
intro 12395
mp 12390 12391 12396
intro 12397
mp 1418 2396 12398
intro 12399
mp 207 12387 12400
intro 12401
dne 12402
intro 12403
intro 12404
imp 1863 1419
spec 12406 1 2396
imp 136 201
imp 850 12408
spec 3021 5 3024
spec 12409 17 12410
mp 489 12411 2396
= 775 6
imp 12413 89
all 12414
imp 12415 89
imp 12416 136
spec 378 5 2396
spec 12417 17 12418
mp 696 12419 2396
mp 485 12412 12420
mp 533 12407 12421
intro 12422
gen 12423
mp 12239 12405 12424
intro 12425
gen 12426
intro 12427
gen 12428
mp 12254 12274 12429
mp 12240 12251 12430
mp 1420 12237 12431
intro 12432
imp 1406 89
imp 2169 12434
imp 1169 12435
all 12436
* 1070 1070
= 4521 12438
imp 12439 89
all 12440
imp 12441 89
= 4521 1253
imp 12443 89
all 12444
imp 12445 89
imp 219 12434
imp 1169 12447
all 12448
imp 12449 1413
imp 12446 12450
imp 1402 12451
spec 1397 1070 2396
spec 12452 51 12453
+ 1070 0
= 12455 1070
spec 1400 0 2396
= 12455 1
+ 1 0
= 12455 12459
refl 12455
law 12461
subst 12460 1070 2496 2623 12462
subst 12458 2593 2496 2597 12463
subst 12458 2496 1070 2780 12464
mp 12456 12457 12465
intro 12466
mp 1402 12454 12467
+ 2123 51
= 12469 12438
spec 12440 51 2396
= 12469 1
= 1 12438
= 12438 1
* 2496 2496
= 12475 1
+ 2496 2496
spec 2555 2496 2561
* 51 2496
+ 12479 12479
= 12480 1
+ 2496 12479
= 12482 2553
= 12479 1
* 51 246
+ 1239 55
= 12485 12486
* 51 8
+ 247 55
= 12488 12489
all 12490
spec 74 51 2396
spec 12491 51 12492
spec 12487 51 12493
subst 12484 5829 2496 5842 12494
refl 12482
law 12496
subst 12483 12479 2496 12495 12497
+ 1 12479
= 12480 12499
refl 12480
law 12501
subst 12500 12479 2496 12495 12502
subst 12481 12482 12477 12498 12503
spec 2819 2496 2825
subst 12476 12480 12477 12504 12505
subst 12476 12477 2498 12478 12506
* 2496 1070
= 12508 2801
refl 12508
law 12510
subst 12509 1070 2496 2623 12511
= 12438 5758
refl 12438
law 12514
subst 12513 1070 2496 2623 12515
subst 12474 12508 12475 12512 12516
subst 12474 12475 2498 12507 12517
subst 12473 12438 2498 12518 12515
= 12469 4607
refl 12469
law 12521
subst 12520 2123 2497 2628 12522
subst 12472 2548 2498 2571 12523
subst 12472 2498 12438 12519 12524
mp 12470 12471 12525
intro 12526
mp 12442 12468 12527
spec 4599 1 4600
spec 4598 51 12529
mp 1169 12530 2396
mp 2169 12531 2396
mp 5088 5090 12532
intro 12533
intro 12534
intro 12535
gen 12536
mp 12437 12528 12537
mp 1413 12433 12538
intro 12539
= 1259 142
imp 12541 89
all 12542
imp 12543 89
= 672 1253
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
imp 12544 12549
imp 12550 89
imp 12551 123
all 12552
imp 12553 1383
imp 1169 12554
all 12555
imp 12556 89
imp 1311 12557
imp 12558 89
imp 1393 12559
imp 12559 1393
imp 12561 89
imp 12560 12562
spec 1381 5 2396
mp 12561 2396 2396
intro 12565
intro 12566
mp 12563 12564 12567
intro 12568
dne 12569
mp 1311 2396 2396
imp 390 12301
imp 1169 12572
spec 12573 1 2396
mp 1169 12574 2396
imp 2419 89
imp 12576 390
spec 1249 5 2396
spec 12577 1 12578
imp 12551 89
all 12580
spec 1299 17 2396
= 672 142
imp 12583 89
all 12584
imp 12585 89
spec 196 127 2396
* 409 409
+ 12588 1
= 12589 142
imp 12590 89
all 12591
imp 12592 89
= 672 12588
imp 12594 89
all 12595
imp 12596 89
* 671 671
= 3364 12598
imp 12599 89
all 12600
imp 12601 89
+ 12598 1
= 12603 5
imp 12604 89
all 12605
imp 12606 89
imp 12607 7903
imp 12602 12608
= 4466 17
imp 12610 89
all 12611
imp 12612 89
= 4466 5
imp 12614 89
all 12615
imp 12616 89
imp 123 12617
imp 12613 12618
all 12619
* 183 183
spec 140 409 2396
spec 12620 12621 12622
spec 12609 127 12623
mp 12597 12624 2396
= 12589 450
imp 12626 89
all 12627
imp 12628 89
= 12603 1347
imp 12630 89
all 12631
imp 12632 89
= 1348 5
imp 12634 89
all 12635
imp 12636 89
imp 12637 12607
imp 12633 12638
* 673 673
+ 12640 1
= 12641 17
imp 12642 89
all 12643
imp 12644 89
= 12641 5
imp 12646 89
all 12647
imp 12648 89
imp 123 12649
imp 12645 12650
all 12651
* 1 1
spec 140 12621 2396
spec 12652 12653 12654
spec 12639 127 12655
= 12603 69
imp 12657 89
all 12658
imp 12659 89
imp 2459 12660
imp 2455 12661
= 3364 127
imp 12663 89
all 12664
imp 12665 89
+ 11039 1
= 12667 163
imp 12668 89
all 12669
imp 12670 89
imp 123 12671
imp 12666 12672
all 12673
= 4466 127
imp 12675 89
all 12676
imp 12677 89
* 905 17
+ 12679 1
= 12680 163
imp 12681 89
all 12682
imp 12683 89
imp 123 12684
imp 12678 12685
all 12686
all 12687
spec 172 183 2396
spec 12688 1 12689
spec 12674 183 12690
spec 12662 1 12691
imp 136 2459
imp 1320 12693
= 3364 17
imp 12695 89
all 12696
imp 12697 89
imp 123 7903
imp 12698 12699
all 12700
spec 140 183 2396
spec 12701 5 12702
spec 12694 1 12703
mp 2449 12704 2396
= 1259 285
imp 12706 89
all 12707
imp 12708 89
= 3364 1253
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 12709 12714
imp 12715 89
imp 12716 136
spec 12717 1 2396
mp 12551 12718 2396
mp 123 12705 12719
mp 2419 12692 12720
mp 2419 12721 12720
mp 12629 12656 12722
mp 12544 2396 2396
intro 12724
intro 12725
mp 12550 2396 12726
intro 12727
dne 12728
mp 12544 12723 12729
mp 12593 12625 12730
mp 12586 12587 12731
mp 89 2396 12732
intro 12733
gen 12734
mp 12581 12582 12735
intro 12736
dne 12737
intro 12738
mp 1247 12579 12739
mp 219 12575 12740
mp 526 12741 2396
intro 12742
intro 12743
intro 12744
gen 12745
mp 12556 12571 12746
intro 12747
mp 12559 12570 12748
intro 12749
intro 12750
intro 12751
gen 12752
gen 12753
mp 1398 12540 12754
intro 12755
mp 1169 2396 9718
imp 1363 89
all 12758
spec 1299 5 2396
imp 2419 1178
imp 2116 12761
imp 1227 12762
spec 1315 5 2396
spec 12763 17 12764
mp 900 12765 2396
mp 1311 12766 2396
imp 201 2419
imp 7727 12768
spec 2462 208 2463
spec 12769 17 12770
imp 136 12416
spec 190 5 2396
spec 12772 1 12773
imp 12551 136
spec 12775 1 2396
mp 1363 12776 2396
mp 123 12774 12777
mp 188 12771 12778
imp 12551 1863
spec 1345 17 2396
mp 2116 2396 2396
intro 12782
intro 12783
mp 2121 2396 12784
intro 12785
dne 12786
mp 2116 12781 12787
spec 12780 1 12788
mp 1363 12789 2396
mp 533 12779 12790
mp 850 12767 12791
mp 2122 12792 2396
mp 89 2396 12793
intro 12794
gen 12795
mp 12759 12760 12796
intro 12797
dne 12798
intro 12799
intro 12800
intro 12801
gen 12802
mp 1373 12757 12803
intro 12804
intro 12805
mp 1377 2396 12806
mp 1169 12275 2396
mp 1178 12808 2396
imp 12716 123
all 12810
imp 12811 12301
imp 1169 12812
spec 12813 1 2396
spec 1206 1 2396
spec 1205 17 12815
= 64 17
spec 524 5 2396
= 5863 1
= 70 3287
spec 66 5 2396
spec 12820 1 12821
subst 5786 59 64 12822 5788
subst 12819 59 17 2396 12823
mp 12817 12818 12824
intro 12825
mp 526 12816 12826
spec 9708 17 9709
mp 2756 12828 9711
mp 2116 12829 2396
mp 603 8023 12830
mp 6835 12831 8040
intro 12832
mp 1999 12827 12833
mp 206 12834 7943
intro 12835
mp 5560 7942 12836
mp 355 12279 12837
imp 2419 1912
spec 204 5 2396
spec 12839 17 12840
mp 850 12841 2396
spec 53 5 2396
subst 6765 51 1 11620 12843
subst 5786 59 5 12844 5788
subst 1911 59 17 2396 12845
mp 1949 12842 12846
intro 12847
mp 1170 12848 12283
intro 12849
mp 11615 12838 12850
mp 1169 12814 12851
= 1348 142
imp 12853 89
all 12854
imp 12855 89
* 127 127
+ 12857 1
= 12858 285
imp 12859 89
all 12860
imp 12861 89
imp 12862 12717
= 1348 622
imp 12864 89
all 12865
imp 12866 89
= 1259 622
imp 12868 89
all 12869
imp 12870 89
= 4466 1253
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 12871 12876
imp 12877 89
imp 12878 123
imp 12867 12879
all 12880
spec 1367 127 2396
spec 12881 5 12882
spec 12863 1 12883
all 1866
imp 12885 89
= 1348 459
imp 12887 89
all 12888
imp 12889 89
= 12858 1895
imp 12891 89
all 12892
imp 12893 89
= 7370 5
imp 12895 89
all 12896
imp 12897 89
= 12858 5
imp 12899 89
all 12900
imp 12901 89
imp 12898 12902
imp 12894 12903
* 142 142
+ 12905 1
= 12906 17
imp 12907 89
all 12908
imp 12909 89
= 12906 5
imp 12911 89
all 12912
imp 12913 89
imp 123 12914
imp 12910 12915
all 12916
spec 140 450 2396
spec 12917 69 12918
spec 12904 127 12919
= 128 142
imp 12921 89
all 12922
imp 12923 89
= 12858 1799
imp 12925 89
all 12926
imp 12927 89
imp 136 12928
imp 12924 12929
= 143 285
imp 12931 89
all 12932
imp 12933 89
= 162 1766
imp 12935 89
all 12936
imp 12937 89
imp 123 12938
imp 12934 12939
all 12940
= 7275 163
imp 12942 89
all 12943
imp 12944 89
imp 123 12945
imp 7710 12946
all 12947
all 12948
spec 172 5 2396
spec 12949 17 12950
spec 12941 5 12951
spec 12930 5 12952
imp 132 89
imp 745 89
imp 12955 474
spec 221 17 2396
spec 12956 5 12957
mp 12954 12958 2396
mp 485 12953 12959
mp 3227 12960 3259
mp 12890 12920 12961
= 69 127
imp 7422 12898
spec 125 69 2396
spec 12964 127 12965
mp 12963 12966 2396
mp 12886 12962 12967
mp 12856 12884 12968
mp 12551 12969 2396
intro 12970
gen 12971
mp 12553 12852 12972
mp 526 12973 12826
mp 89 2396 12974
intro 12975
all 12775
spec 12813 5 2396
mp 1311 12978 2396
= 12858 142
imp 12980 89
all 12981
imp 12982 89
= 12906 285
imp 12984 89
all 12985
imp 12986 89
imp 12716 745
imp 12987 12988
spec 12881 17 12882
spec 12989 1 12990
= 12858 459
imp 12992 89
all 12993
imp 12994 89
= 12906 1895
imp 12996 89
all 12997
imp 12998 89
imp 12898 12914
imp 12999 13000
* 285 285
+ 13002 1
= 13003 17
imp 13004 89
all 13005
imp 13006 89
= 13003 5
imp 13008 89
all 13009
imp 13010 89
imp 123 13011
imp 13007 13012
all 13013
spec 140 1347 2396
spec 13014 69 13015
spec 13001 127 13016
= 143 142
imp 13018 89
all 13019
imp 13020 89
= 12906 1799
imp 13022 89
all 13023
imp 13024 89
imp 745 13025
imp 13021 13026
= 7275 1766
imp 13028 89
all 13029
imp 13030 89
imp 123 13031
imp 11466 13032
all 13033
= 4624 127
imp 13035 89
all 13036
imp 13037 89
= 11408 163
imp 13039 89
all 13040
imp 13041 89
imp 123 13042
imp 13038 13043
all 13044
all 13045
spec 172 17 2396
spec 13046 17 13047
spec 13034 17 13048
spec 13027 5 13049
spec 107 17 2396
mp 6712 13050 13051
mp 132 13052 2396
mp 12995 13017 13053
mp 12886 13054 12967
mp 12983 12991 13055
mp 12551 13056 2396
intro 13057
gen 13058
mp 12977 12979 13059
mp 900 13060 2396
mp 89 2396 13061
intro 13062
mp 215 12976 13063
intro 13064
dne 13065
mp 89 2396 13066
intro 13067
gen 13068
mp 393 2396 13069
intro 13070
dne 13071
intro 13072
mp 489 13073 12343
intro 13074
mp 1169 13075 12348
intro 13076
mp 1214 13077 12356
intro 13078
mp 394 13079 12361
intro 13080
mp 1217 13081 2396
mp 89 2396 13082
intro 13083
gen 13084
mp 1219 12809 13085
intro 13086
dne 13087
intro 13088
dne 13089
intro 13090
mp 1373 2396 2396
intro 13092
intro 13093
mp 1375 2396 13094
intro 13095
dne 13096
mp 1373 13091 13097
intro 13098
mp 1375 2396 9715
intro 13100
dne 13101
mp 1169 13099 13102
intro 13103
mp 1376 13104 2396
intro 13105
mp 1378 12807 13106
intro 13107
gen 13108
mp 1382 12756 13109
intro 13110
spec 1249 1 2396
spec 1248 5 13112
= 775 127
imp 13114 89
all 13115
imp 13116 89
spec 196 17 2396
+ 1253 1
= 13119 127
imp 13120 89
all 13121
imp 13122 89
= 672 12621
imp 13124 89
all 13125
imp 13126 89
+ 12621 1
= 13128 5
imp 13129 89
all 13130
imp 13131 89
imp 13132 2459
imp 13127 13133
* 208 208
spec 12701 13135 12702
spec 13134 17 13136
mp 1360 2396 2396
intro 13138
intro 13139
mp 1362 2396 13140
intro 13141
dne 13142
mp 1360 13137 13143
= 13119 1347
imp 13145 89
all 13146
imp 13147 89
= 13128 12857
imp 13149 89
all 13150
imp 13151 89
imp 12902 13132
imp 13152 13153
= 12589 17
imp 13155 89
all 13156
imp 13157 89
= 12589 5
imp 13159 89
all 13160
imp 13161 89
imp 123 13162
imp 13158 13163
all 13164
spec 140 13135 2396
spec 13165 450 13166
spec 13154 17 13167
= 13128 163
imp 13169 89
all 13170
imp 13171 89
imp 201 13172
imp 850 13173
= 775 142
imp 13175 89
all 13176
imp 13177 89
* 409 17
+ 13179 1
= 13180 1799
imp 13181 89
all 13182
imp 13183 89
imp 123 13184
imp 13178 13185
all 13186
* 671 17
+ 13188 1
= 13189 163
imp 13190 89
all 13191
imp 13192 89
imp 123 13193
imp 1320 13194
all 13195
all 13196
spec 172 208 2396
spec 13197 5 13198
spec 13187 208 13199
spec 13174 5 13200
mp 489 13201 2396
mp 489 13202 2396
mp 13148 13168 13203
mp 1352 13204 2396
mp 13123 13144 13205
mp 13117 13118 13206
intro 13207
mp 1212 13113 13208
intro 13209
intro 13210
gen 13211
gen 13212
gen 13213
mp 1368 13111 13214
intro 13215
imp 1363 533
imp 2116 13217
spec 1342 5 2396
spec 13218 1 13219
mp 1311 13220 2396
mp 1278 13221 2396
intro 13222
gen 13223
intro 13224
gen 13225
mp 1346 13216 13226
intro 13227
imp 398 533
spec 669 5 2396
spec 13229 1 13230
= 184 17
imp 13232 89
all 13233
imp 13234 89
spec 196 5 2396
= 1348 17
imp 13237 89
all 13238
imp 13239 89
= 184 1347
imp 13241 89
all 13242
imp 13243 89
= 775 12857
imp 13245 89
all 13246
imp 13247 89
imp 12902 2419
imp 13248 13249
spec 2462 450 2463
spec 13250 5 13251
spec 1338 5 2396
mp 1311 13253 2396
mp 13244 13252 13254
= 1348 450
imp 13256 89
all 13257
imp 13258 89
= 12858 1347
imp 13260 89
all 13261
imp 13262 89
imp 12637 12902
imp 13263 13264
spec 12917 12653 12918
spec 13265 5 13266
= 12858 69
imp 13268 89
all 13269
imp 13270 89
imp 136 13271
imp 132 13272
spec 12949 1 12950
spec 170 5 13274
spec 13273 1 13275
mp 123 13276 2396
mp 123 13277 2396
mp 13259 13267 13278
mp 1271 2396 2396
intro 13280
intro 13281
mp 1277 2396 13282
intro 13283
dne 13284
mp 1271 13279 13285
mp 13240 13255 13286
mp 13235 13236 13287
intro 13288
mp 215 13231 13289
intro 13290
intro 13291
gen 13292
gen 13293
mp 1343 13228 13294
intro 13295
+ 248 1
= 13297 450
imp 13298 89
all 13299
imp 13300 89
= 7 248
imp 13302 89
all 13303
imp 13304 89
= 184 4112
imp 13306 89
all 13307
imp 13308 89
+ 4112 1
= 13310 5
imp 13311 89
all 13312
imp 13313 89
imp 13314 201
imp 13309 13315
s 55
spec 3021 13317 3024
spec 13316 12653 13318
= 208 13317
= 6 1
imp 13321 201
spec 125 208 2396
spec 13322 13317 13323
= 1 248
= 248 1
spec 15 1 2396
spec 14 51 13327
= 1 2514
s 12459
= 2660 208
add0 1
law 13332
refl 13330
law 13334
subst 13331 12459 1 13333 13335
addS 1 0
law 13337
subst 9649 13330 208 13336 13338
refl 4607
law 13340
subst 13329 4607 208 13339 13341
= 248 208
refl 13317
law 13344
subst 13343 55 1 2715 13345
subst 13326 208 4607 13342 13346
subst 13326 4607 246 13328 13347
subst 13325 13317 246 13348 13345
subst 13321 4607 246 13328 13342
subst 13321 246 13317 13349 13350
mp 13320 13324 13351
mp 13305 13319 13352
= 13310 1347
imp 13354 89
all 13355
imp 13356 89
imp 12637 13314
imp 13357 13358
+ 4223 1
= 13360 17
imp 13361 89
all 13362
imp 13363 89
= 13360 5
imp 13365 89
all 13366
imp 13367 89
imp 123 13368
imp 13364 13369
all 13370
spec 140 13317 2396
spec 13371 12653 13372
spec 13359 12653 13373
= 13310 69
imp 13375 89
all 13376
imp 13377 89
imp 123 13378
imp 284 13379
imp 1311 13380
= 13310 163
imp 13382 89
all 13383
imp 13384 89
imp 123 13385
imp 284 13386
imp 2116 13387
all 13388
all 13389
spec 1332 51 2396
spec 13390 1 13391
spec 13389 1 13392
spec 13381 1 13393
mp 1169 13394 2396
mp 1169 9712 2396
mp 355 13395 13396
mp 107 13397 2784
mp 13301 13374 13398
= 12653 12653
= 450 1
imp 13401 12637
spec 125 12653 2396
spec 13402 12653 13403
refl 12653
law 13405
mp 13400 13404 13406
mp 1263 13399 13407
mp 13301 13353 13408
intro 13409
gen 13410
mp 1339 13296 13411
intro 13412
= 1322 13188
imp 13414 89
all 13415
imp 13416 89
s 5578
+ 13418 1
* 673 127
= 13419 13420
imp 13421 89
all 13422
imp 13423 89
+ 13420 1
= 13425 5
imp 13426 89
all 13427
imp 13428 89
= 13419 5
imp 13430 89
all 13431
imp 13432 89
imp 13429 13433
imp 13424 13434
* 622 142
s 13436
+ 13437 1
= 13438 17
imp 13439 89
all 13440
imp 13441 89
= 13438 5
imp 13443 89
all 13444
imp 13445 89
imp 123 13446
imp 13442 13447
all 13448
s 163
spec 140 13450 2396
spec 13449 7752 13451
spec 13435 70 13452
+ 161 51
+ 13454 1
= 13455 13188
imp 13456 89
all 13457
imp 13458 89
= 1322 13454
imp 13460 89
all 13461
imp 13462 89
+ 5578 51
= 13419 13464
imp 13465 89
all 13466
imp 13467 89
+ 13464 1
= 13469 5
imp 13470 89
all 13471
imp 13472 89
imp 13473 13433
imp 13468 13474
+ 163 51
spec 13449 13476 13451
spec 13475 7752 13477
= 13450 13476
= 1321 1
imp 13480 13433
spec 125 13450 2396
spec 13481 13476 13482
+ 51 5676
= 1 13454
= 13454 1
+ 5676 51
+ 1 2031
= 5687 13488
spec 15 5676 2396
spec 13489 51 13490
= 13454 4607
refl 13476
law 13493
subst 13492 163 5676 5692 13494
subst 13486 13487 13484 13491 13495
subst 13485 13476 13484 13496 13494
s 5676
+ 2031 51
= 1 13499
= 13499 1
+ 5676 0
s 13502
+ 2031 0
s 13504
= 13505 208
add0 5676
law 13507
refl 13503
law 13509
subst 13506 13502 5676 13508 13510
addS 5676 0
law 13512
subst 13501 13503 13498 13511 13513
refl 13487
law 13515
subst 13500 13487 13498 13514 13516
= 1321 208
refl 13450
law 13519
subst 13518 163 5676 5692 13520
subst 13480 13498 13487 13517 13521
subst 13480 13487 13484 13491 13522
subst 13480 13484 13476 13497 13523
mp 13479 13483 13524
mp 13463 13478 13525
+ 161 17
+ 13527 1
= 13528 13188
imp 13529 89
all 13530
imp 13531 89
= 13455 13527
imp 13533 89
all 13534
imp 13535 89
+ 5578 127
= 13469 13537
imp 13538 89
all 13539
imp 13540 89
+ 13537 1
= 13542 5
imp 13543 89
all 13544
imp 13545 89
imp 13546 13473
imp 13541 13547
+ 13436 51
+ 13549 1
= 13550 17
imp 13551 89
all 13552
imp 13553 89
= 13550 5
imp 13555 89
all 13556
imp 13557 89
imp 123 13558
imp 13554 13559
all 13560
+ 163 5
spec 140 13476 2396
spec 13561 13562 13563
spec 13548 7752 13564
= 162 161
imp 13566 89
all 13567
imp 13568 89
+ 5578 1
= 13570 5578
imp 13571 89
all 13572
imp 13573 89
+ 5578 5
= 13469 13575
imp 13576 89
all 13577
imp 13578 89
imp 355 13579
imp 13574 13580
+ 13436 1
= 13582 13436
imp 13583 89
all 13584
imp 13585 89
+ 13436 17
+ 13587 1
+ 13436 5
= 13588 13589
imp 13590 89
all 13591
imp 13592 89
imp 123 13593
imp 13586 13594
all 13595
* 629 285
+ 13597 1
= 13598 127
imp 13599 89
all 13600
imp 13601 89
+ 13597 17
+ 13603 1
= 13604 150
imp 13605 89
all 13606
imp 13607 89
imp 123 13608
imp 13602 13609
all 13610
all 13611
spec 159 163 2396
spec 13612 163 13613
spec 13596 51 13614
spec 13581 5 13615
spec 107 163 2396
mp 13569 13616 13617
mp 284 13618 2396
mp 13536 13565 13619
= 13562 7752
= 13527 1
imp 13622 13546
spec 125 13562 2396
spec 13623 7752 13624
+ 5 5676
= 1 13188
= 13188 1
* 10507 5
* 10653 17
= 13630 1
+ 247 163
+ 2696 161
= 13633 1
+ 5 163
+ 17 161
= 13636 25
refl 13635
law 13638
subst 13637 163 5676 5692 13639
= 13633 5696
refl 13632
law 13642
subst 13641 247 5 3275 13643
subst 13634 13635 13626 13640 13644
* 10653 1
+ 55 1801
= 13646 13647
spec 2823 127 2824
spec 13648 5 13649
subst 13631 13632 13626 13645 13650
= 13188 3287
= 671 1
= 1 10512
= 10512 1
s 7218
+ 142 0
s 13657
= 13658 208
refl 13656
law 13660
subst 13659 7218 127 7220 13661
addS 127 0
law 13663
subst 13655 13656 409 13662 13664
refl 10510
law 13666
subst 13654 10510 409 13665 13667
subst 13653 10510 10507 10515 13668
refl 7752
law 13670
subst 13652 409 10507 13669 13671
subst 13628 13629 13626 13651 13672
subst 13627 7752 13626 13673 13671
+ 5676 5
spec 13489 5 13490
= 13527 42
refl 13562
law 13678
subst 13677 163 5676 5692 13679
subst 13622 13675 13626 13676 13680
subst 13622 13626 7752 13674 13681
mp 13621 13625 13682
mp 13532 13620 13683
mp 13459 13526 13684
mp 13417 13453 13685
= 3364 142
imp 13687 89
all 13688
imp 13689 89
= 13425 1799
imp 13691 89
all 13692
imp 13693 89
imp 136 13694
imp 13690 13695
= 4466 285
imp 13697 89
all 13698
imp 13699 89
= 12680 1766
imp 13701 89
all 13702
imp 13703 89
imp 123 13704
imp 13700 13705
all 13706
= 4493 127
imp 13708 89
all 13709
imp 13710 89
* 4492 17
+ 13712 1
= 13713 163
imp 13714 89
all 13715
imp 13716 89
imp 123 13717
imp 13711 13718
all 13719
all 13720
spec 172 409 2396
spec 13721 17 13722
spec 13707 5 13723
spec 13696 1 13724
mp 1320 13725 2396
mp 123 13726 2396
mp 13193 13686 13727
intro 13728
intro 13729
intro 13730
gen 13731
gen 13732
gen 13733
gen 13734
mp 1333 13413 13735
intro 13736
imp 1912 1178
imp 4429 13738
imp 1227 13739
spec 1306 5 2396
spec 13740 1 13741
mp 1201 13742 2396
= 51 5
spec 11616 5 11617
mp 1311 13745 2396
mp 13744 13746 5050
intro 13747
mp 1302 13743 13748
spec 12839 1 12840
mp 201 13750 2396
mp 202 13749 13751
intro 13752
intro 13753
intro 13754
gen 13755
gen 13756
mp 1316 13737 13757
intro 13758
mp 1174 2396 2396
intro 13760
intro 13761
mp 1176 2396 13762
intro 13763
dne 13764
spec 1173 5 13765
mp 1201 13766 2396
mp 1302 13767 2396
mp 119 2396 13768
intro 13769
intro 13770
intro 13771
intro 13772
gen 13773
gen 13774
mp 1307 13759 13775
intro 13776
= 1259 183
imp 13778 89
all 13779
imp 13780 89
+ 296 1
= 13782 1253
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13781 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 1299 13792
all 13793
= 1259 0
imp 13795 89
all 13796
imp 13797 89
= 246 1253
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13798 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
ind 1299
spec 13806 0 2396
mp 1246 13810 2396
intro 13811
mp 13808 13809 13812
= 1259 671
imp 13814 89
all 13815
imp 13816 89
+ 913 1
= 13818 1253
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 13817 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 1363 13828
spec 1295 5 2396
spec 13829 1 13830
mp 1278 13831 2396
mp 1293 2396 13832
intro 13833
gen 13834
mp 1298 2396 13835
intro 13836
dne 13837
intro 13838
gen 13839
mp 13794 13813 13840
mp 1300 13777 13841
intro 13842
= 13119 183
imp 13844 89
all 13845
imp 13846 89
s 6
* 13848 13848
= 13782 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 13847 13854
imp 13855 89
spec 1291 208 2396
* 296 296
= 7 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13132 13863
imp 13864 89
= 8 12621
imp 13866 89
all 13867
imp 13868 89
= 1253 1
imp 13869 13870
imp 13132 13871
spec 229 13135 2396
spec 13872 6 13873
= 1283 5
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
= 8 409
imp 13880 89
all 13881
imp 13882 89
imp 13879 13883
spec 1249 6 2396
spec 13884 13135 13885
mp 13787 13886 2396
mp 13847 13874 13887
mp 1275 2396 2396
intro 13889
intro 13890
mp 1277 2396 13891
intro 13892
dne 13893
mp 1275 13888 13894
spec 1266 208 2396
subst 13865 13135 6 13895 13896
mp 13856 13857 13897
intro 13898
mp 1293 2396 13899
intro 13900
spec 1291 1 2396
= 25 183
imp 13903 89
all 13904
imp 13905 89
imp 136 12637
imp 1352 13907
= 12858 17
imp 13909 89
all 13910
imp 13911 89
imp 123 12902
imp 13912 13913
all 13914
spec 140 12653 2396
spec 13915 5 13916
spec 13908 6 13917
mp 1271 13918 13285
spec 117 5 2396
mp 13906 13919 13920
mp 13781 2396 13921
mp 13786 13922 2396
intro 13923
mp 13789 13902 13924
intro 13925
mp 1293 2396 13926
intro 13927
mp 13787 13901 13928
intro 13929
dne 13930
intro 13931
gen 13932
gen 13933
mp 1296 13843 13934
intro 13935
spec 107 12653 2396
mp 1263 2396 13937
spec 1257 1 2396
mp 1257 13938 13939
intro 13940
gen 13941
mp 1267 13936 13942
intro 13943
s 12653
+ 13945 2373
= 13946 13135
spec 1255 2373 2396
+ 1251 3220
= 13949 1
+ 1 12653
+ 1 13951
+ 51 13952
= 1 1253
* 246 246
* 2490 2490
= 13956 1
+ 246 13951
spec 2559 1 2560
spec 2558 13951 13959
* 1 246
+ 12485 13961
* 51 2490
* 5 2490
+ 13963 13964
= 13965 1
+ 246 13961
+ 2490 13964
= 13968 2556
= 13964 1
+ 52 12653
+ 10715 450
+ 1 450
= 13972 13973
refl 13971
law 13975
subst 13974 52 1 10733 13976
spec 10740 1 10741
subst 13970 13971 13951 13977 13978
refl 13967
law 13980
subst 13969 13961 13951 13979 13981
+ 1 13964
= 13965 13983
= 13963 1
+ 1239 247
= 13986 1
+ 51 55
+ 51 247
= 13989 246
refl 13988
law 13991
subst 13990 55 1 2715 13992
= 13986 2813
refl 12486
law 13995
subst 13994 1239 51 5833 13996
subst 13987 13988 246 13993 13997
spec 12487 1 12493
subst 13985 12486 246 13998 13999
refl 13962
law 14001
subst 13984 12485 246 14000 14002
subst 13966 13967 13958 13982 14003
spec 2823 1 2824
spec 2822 246 14005
subst 13957 13962 13958 14004 14006
subst 13957 13958 13953 13960 14007
* 246 208
* 2490 6
= 14010 2820
refl 14009
law 14012
subst 14011 208 246 13350 14013
* 1 6
= 1253 14015
refl 13135
law 14017
subst 14016 208 246 13350 14018
subst 13870 14009 13955 14014 14019
subst 13870 13955 13953 14008 14020
subst 13954 13135 13953 14021 14018
+ 51 12653
+ 14023 2373
+ 51 450
+ 14025 3220
= 14026 1
+ 12653 2373
+ 51 14028
+ 450 3220
+ 51 14030
= 14031 246
= 14030 1
+ 12653 1
+ 1 14034
+ 450 5
+ 5 14036
= 14037 8
= 1259 13973
spec 15 12653 2396
spec 14039 1 14040
refl 14035
law 14042
subst 14038 14034 13951 14041 14043
+ 450 8
+ 5 1259
= 14045 14046
+ 1347 8
+ 5 1348
= 14048 14049
all 14050
spec 34 12653 2396
spec 14051 1 14052
spec 14047 1 14053
subst 14033 14035 13952 14044 14054
refl 14029
law 14056
subst 14032 14028 13952 14055 14057
+ 14025 1
+ 51 1259
= 14059 14060
spec 2559 12653 2560
spec 14061 2373 14062
subst 14027 14029 13953 14058 14063
+ 1 3220
= 13949 14065
= 1251 1
+ 12653 51
spec 14039 51 14040
+ 450 51
= 1 14070
= 14070 1
+ 12653 0
s 14073
+ 450 0
s 14075
= 14076 208
add0 12653
law 14078
refl 14074
law 14080
subst 14077 14073 12653 14079 14081
addS 12653 0
law 14083
subst 14072 14074 13945 14082 14084
refl 14068
law 14086
subst 14071 14068 13945 14085 14087
subst 14067 14068 14023 14069 14088
refl 13946
law 14090
subst 14066 13945 14023 14089 14091
subst 13950 14024 13953 14064 14092
subst 13950 13953 13135 14022 14093
mp 13947 13948 14094
intro 14095
gen 14096
mp 1258 13944 14097
intro 14098
imp 219 89
spec 669 1 2396
spec 668 5 14101
mp 14100 14102 2396
mp 201 2396 14103
intro 14104
dne 14105
intro 14106
gen 14107
gen 14108
mp 1250 14099 14109
intro 14110
+ 1233 0
= 14112 0
spec 1236 0 2396
= 14112 1
+ 0 0
add0 0
law 14117
= 14112 12459
mul0 0
law 14120
refl 14112
law 14122
subst 14119 1233 0 14121 14123
subst 14115 14116 0 14118 14124
mp 14113 14114 14125
intro 14126
mp 1238 2396 14127
= 2610 1239
spec 1241 0 2396
= 2610 1
= 1 1239
refl 1239
law 14133
subst 14132 1239 51 5833 14134
subst 14131 51 1239 14135 2614
mp 14129 14130 14136
intro 14137
mp 1243 14128 14138
intro 14139
mp 1246 14111 14140
intro 14141
= 6644 17
spec 11256 59 2396
* 285 69
= 14145 1
* 6360 5
= 14147 1
= 14147 64
refl 6407
law 14150
subst 14149 1799 127 2396 14151
subst 14148 364 17 2396 14152
= 1 14147
* 285 70
= 6361 14155
* 5626 1
* 622 59
= 14157 14158
all 14159
spec 86 142 2396
spec 14160 5 14161
spec 14156 1 14162
subst 14154 6407 6644 14163 14151
subst 14146 6407 17 14153 14164
mp 14143 14144 14165
intro 14166
mp 11258 2396 14167
intro 14168
gen 14169
mp 367 2396 14170
intro 14171
dne 14172
mp 9336 2396 14173
intro 14174
gen 14175
mp 367 2396 14176
intro 14177
dne 14178
intro 14179
intro 14180
gen 14181
gen 14182
gen 14183
mp 1232 14142 14184
intro 14185
spec 1190 1 2396
mp 1169 14187 2396
mp 1178 14188 2396
imp 533 89
imp 1169 14190
imp 14191 89
imp 14192 89
imp 526 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
spec 14196 1 2396
spec 1205 5 12815
mp 394 14200 2396
= 0 5
spec 5561 5 5562
spec 9708 5 9709
mp 2756 14204 9711
mp 1311 14205 2396
mp 284 14203 14206
mp 14202 14207 6473
intro 14208
mp 1203 14201 14209
mp 206 14210 7943
intro 14211
mp 5560 7942 14212
mp 355 12279 14213
mp 11615 14214 12285
mp 1169 2396 14215
spec 225 1 2396
spec 224 5 14217
mp 1203 11652 14209
mp 219 14218 14219
mp 1179 14220 2396
mp 489 14216 14221
intro 14222
mp 1214 9370 14223
intro 14224
mp 1217 14199 14225
intro 14226
intro 14227
mp 1179 2396 2396
intro 14229
intro 14230
mp 1181 2396 14231
intro 14232
dne 14233
mp 1179 14228 14234
intro 14235
mp 1171 2396 2396
intro 14237
intro 14238
mp 1181 2396 14239
intro 14240
dne 14241
mp 1171 14236 14242
intro 14243
mp 1182 2396 2396
intro 14245
intro 14246
mp 1184 2396 14247
intro 14248
dne 14249
mp 1182 14244 14250
intro 14251
mp 1184 2396 9372
intro 14253
dne 14254
mp 394 14252 14255
intro 14256
mp 1185 14257 2396
mp 14198 2396 14258
intro 14259
gen 14260
mp 1187 14189 14261
intro 14262
dne 14263
intro 14264
intro 14265
gen 14266
mp 1223 14186 14267
intro 14268
= 7167 17
imp 14270 89
all 14271
imp 14272 89
= 128 163
imp 14274 89
all 14275
imp 14276 89
= 143 161
imp 14278 89
all 14279
imp 14280 89
= 162 5
imp 14282 89
all 14283
imp 14284 89
imp 14285 745
imp 14281 14286
spec 5243 70 5244
spec 14287 5 14288
= 143 1799
imp 14290 89
all 14291
imp 14292 89
imp 355 14293
spec 385 17 2396
spec 14294 1 14295
mp 355 14296 7946
mp 14277 14289 14297
imp 8400 14285
spec 125 70 2396
spec 14299 5 14300
mp 1198 14301 2396
mp 14273 14298 14302
intro 14303
= 163 364
subst 14305 1 0 2396 6140
subst 8400 7207 0 7223 14306
subst 1911 70 0 14307 8413
mp 1202 2396 14308
intro 14309
mp 207 14304 14310
mp 132 2396 14311
intro 14312
gen 14313
mp 1200 2396 14314
intro 14315
dne 14316
intro 14317
intro 14318
gen 14319
gen 14320
mp 1211 14269 14321
intro 14322
mp 206 2396 11679
intro 14324
intro 14325
intro 14326
gen 14327
gen 14328
mp 1207 14323 14329
intro 14330
spec 49 1 2396
= 1 7423
refl 48
law 14334
subst 14333 48 5 2396 14335
subst 1911 48 0 14332 14336
mp 1202 2396 14337
intro 14338
gen 14339
mp 1194 2396 14340
intro 14341
dne 14342
intro 14343
gen 14344
mp 1197 14331 14345
intro 14346
imp 1387 89
imp 14348 89
imp 1171 14349
imp 14350 89
imp 14351 89
imp 526 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
spec 14355 1 2396
mp 1179 14237 2396
intro 14359
mp 1182 9370 14360
intro 14361
mp 1185 14358 14362
intro 14363
mp 14357 2396 14364
intro 14365
dne 14366
intro 14367
intro 14368
gen 14369
mp 1174 9713 14370
intro 14371
mp 1177 2396 14372
intro 14373
dne 14374
intro 14375
intro 14376
gen 14377
mp 1191 14347 14378
intro 14379
imp 1457 89
all 14381
imp 14382 89
imp 1164 14383
all 14384
imp 1444 89
all 14386
imp 14387 89
ind 1164
spec 14386 51 2396
mp 1114 14390 2396
intro 14391
mp 14388 14389 14392
imp 10861 89
all 14394
imp 14395 89
spec 14394 58 2396
s 13420
+ 14398 1
= 14399 10812
imp 14400 89
all 14401
imp 14402 89
+ 10817 13420
= 17 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14403 14409
imp 14410 89
imp 14411 89
imp 10810 14412
imp 14413 89
imp 14414 89
imp 1083 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 1491 14423
spec 1160 5 2396
spec 14424 1 14425
mp 1128 14426 2396
mp 1158 14397 14427
intro 14428
mp 14396 2396 14429
intro 14430
gen 14431
mp 1163 2396 14432
intro 14433
dne 14434
intro 14435
gen 14436
mp 14385 14393 14437
mp 1165 14380 14438
intro 14439
* 673 142
s 14441
+ 14442 1
= 14443 10812
imp 14444 89
all 14445
imp 14446 89
+ 10817 14441
= 17 14448
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 14447 14453
imp 14454 89
imp 14455 89
imp 10810 14456
imp 14457 89
imp 14458 89
imp 1083 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
* 905 285
s 14468
+ 14469 1
= 14470 10923
imp 14471 89
all 14472
imp 14473 89
+ 10928 14468
= 17 14475
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 14474 14480
imp 14481 89
imp 14482 89
imp 10920 14483
imp 14484 89
imp 14485 89
imp 1083 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 4355 280
imp 10917 14495
all 14496
all 14497
imp 14498 89
imp 14482 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 638 280
imp 10993 14507
all 14508
all 14509
imp 14510 89
imp 11012 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
= 833 802
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 799 14524
imp 14525 89
imp 14526 280
imp 793 14527
all 14528
all 14529
imp 14530 89
imp 789 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
all 14539
all 14540
spec 825 5 2396
spec 14541 1 14542
spec 823 409 14543
spec 14519 13179 14544
* 4492 622
s 14546
+ 14547 1
= 14548 10999
imp 14549 89
all 14550
imp 14551 89
+ 11004 14546
= 17 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14552 14558
imp 14559 89
imp 14560 89
imp 10996 14561
imp 14562 89
imp 14563 89
imp 1083 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
s 7552
= 184 14573
imp 14574 89
all 14575
imp 14576 89
imp 14577 1099
all 14578
all 14579
* 4504 629
s 14581
+ 14582 1
s 4504
* 14584 5
s 14585
= 14583 14586
imp 14587 89
all 14588
imp 14589 89
* 1 14586
+ 14591 14581
= 17 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14590 14597
imp 14598 89
imp 14599 89
imp 14580 14600
imp 14601 89
imp 14602 89
imp 1083 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
= 127 1076
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 1075 14616
imp 14617 89
= 285 1091
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 1090 14623
imp 14624 89
imp 3900 14625
imp 10993 14626
all 14627
all 14628
= 127 14553
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 14552 14634
imp 14635 89
imp 14636 89
imp 14629 14637
imp 14638 89
imp 14639 89
imp 14618 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
spec 14609 5 2396
spec 14643 1 2396
= 1071 4223
imp 14648 89
all 14649
imp 14650 89
+ 4228 51
= 142 14652
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 14651 14657
imp 14658 89
= 246 905
imp 14660 89
all 14661
imp 14662 89
= 246 4492
imp 14664 89
all 14665
imp 14666 89
imp 4277 4125
imp 14667 14668
spec 14497 0 2396
spec 14669 51 14670
spec 350 285 2396
mp 14663 14671 14672
mp 14659 14673 2396
mp 1083 2396 14674
= 5 629
imp 14676 89
* 296 285
s 14678
= 1086 14679
imp 14680 89
all 14681
imp 14682 89
* 1 14679
+ 14684 1084
= 622 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14683 14690
imp 14691 89
= 13782 4504
imp 14693 89
all 14694
imp 14695 89
= 1283 9883
imp 14697 89
all 14698
imp 14699 89
* 1015 622
s 14701
= 7 14702
imp 14703 89
all 14704
imp 14705 89
* 1 14702
+ 14707 5
= 629 14708
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
imp 14706 14713
imp 14714 89
imp 14715 1030
imp 14700 14716
imp 809 4355
imp 14577 14718
all 14719
spec 14720 6 2396
spec 14717 58 14721
= 1283 6
imp 14723 89
all 14724
imp 14725 89
imp 2419 14726
spec 190 6 2396
spec 14727 629 14728
mp 1615 14729 2396
mp 14696 14722 14730
* 409 622
s 14732
= 7 14733
imp 14734 89
all 14735
imp 14736 89
* 1 14733
+ 14738 5
= 629 14739
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 14737 14744
imp 14745 89
= 11890 14702
imp 14747 89
all 14748
imp 14749 89
+ 14707 7752
= 629 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 14750 14756
imp 14757 89
imp 14746 14758
imp 3347 14759
* 296 629
s 14761
= 1086 14762
imp 14763 89
all 14764
imp 14765 89
* 1 14762
+ 14767 1084
= 800 14768
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
imp 14766 14773
imp 14774 89
imp 809 14775
imp 9842 14776
all 14777
spec 14778 5 2396
spec 14760 1 14779
mp 1615 14780 2396
all 14720
s 7769
= 184 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 843
all 14788
all 14789
= 775 9883
imp 14791 89
all 14792
imp 14793 89
imp 734 14746
imp 14794 14795
imp 14790 14796
s 10099
= 184 14798
imp 14799 89
all 14800
imp 14801 89
* 183 833
s 14803
= 7 14804
imp 14805 89
all 14806
imp 14807 89
* 1 14804
+ 14809 5
= 7552 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14808 14815
imp 14816 89
imp 14817 809
imp 14802 14818
all 14819
all 14820
imp 4355 809
imp 14577 14822
imp 14821 14823
all 14824
* 183 7552
s 14826
= 7 14827
imp 14828 89
all 14829
imp 14830 89
* 1 14827
+ 14832 5
= 7769 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14831 14838
imp 14839 89
imp 14840 842
imp 621 14841
all 14842
all 14843
imp 638 842
imp 850 14845
imp 14844 14846
all 14847
all 14848
* 183 7769
s 14850
= 7 14851
imp 14852 89
all 14853
imp 14854 89
* 1 14851
+ 14856 5
= 10099 14857
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14855 14862
imp 14863 89
= 7552 631
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 628 14869
imp 14870 89
imp 14864 14871
imp 621 14872
all 14873
all 14874
= 800 753
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 751 14880
imp 14881 89
imp 14882 14817
imp 850 14883
imp 14875 14884
all 14885
all 14886
all 14887
* 183 10099
s 14889
= 7 14890
imp 14891 89
all 14892
imp 14893 89
v n13
* 1 14890
+ 14896 5
= 14895 14897
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
imp 14894 14902
imp 14903 89
imp 14904 638
imp 621 14905
all 14906
all 14907
imp 857 14840
imp 850 14909
imp 14908 14910
all 14911
all 14912
all 14913
all 14914
v n14
= 14916 835
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 832 14921
imp 14922 89
imp 14923 638
imp 621 14924
all 14925
all 14926
= 10099 631
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 628 14932
imp 14933 89
imp 857 14934
imp 850 14935
imp 14927 14936
all 14937
all 14938
all 14939
all 14940
all 14941
spec 866 285 2396
spec 14942 142 14943
spec 14915 127 14944
spec 14888 17 14945
spec 14849 4492 14946
spec 14825 5 14947
spec 14797 1 14948
mp 14782 14949 2396
mp 10917 14950 2396
mp 280 14951 2396
mp 4355 14781 14952
mp 14692 14731 14953
intro 14954
imp 1912 2419
imp 136 14956
spec 225 5 2396
spec 14957 629 14958
spec 12417 629 12418
mp 10917 14960 2396
mp 3975 14959 14961
mp 14677 14962 2396
mp 1615 14955 14963
mp 1098 2396 14964
intro 14965
* 6 17
s 14967
+ 14968 1
* 13848 142
s 14970
= 14969 14971
imp 14972 89
all 14973
imp 14974 89
* 1 14971
+ 14976 14967
= 285 14977
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14975 14982
imp 14983 89
subst 1387 5 629 2396 4662
+ 9885 1
s 9883
* 14987 142
s 14988
= 14986 14989
imp 14990 89
all 14991
imp 14992 89
* 1 14989
+ 14994 9884
= 285 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14993 15000
imp 15001 89
* 4504 127
s 15003
= 7 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 5
= 142 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
= 4493 15004
imp 15018 89
all 15019
imp 15020 89
+ 15009 629
= 142 15022
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 15021 15027
imp 15028 89
* 9883 142
s 15030
= 4505 15031
imp 15032 89
all 15033
imp 15034 89
* 1 15031
+ 15036 800
= 285 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15035 15042
imp 15043 89
= 7 15031
imp 15045 89
all 15046
imp 15047 89
+ 15036 5
= 285 15049
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
imp 15048 15054
imp 15055 89
imp 15056 7844
imp 15044 15057
* 14573 285
s 15059
= 184 15060
imp 15061 89
all 15062
imp 15063 89
* 1 15060
+ 15065 17
= 622 15066
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 15064 15071
imp 15072 89
= 7 15060
imp 15074 89
all 15075
imp 15076 89
+ 15065 5
= 622 15078
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
imp 15077 15083
imp 15084 89
imp 15085 119
imp 15073 15086
all 15087
= 184 14733
imp 15089 89
all 15090
imp 15091 89
+ 14738 17
= 629 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 15092 15098
imp 15099 89
imp 14746 119
imp 15100 15101
all 15102
all 15103
= 800 572
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 570 15109
imp 15110 89
= 800 727
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 726 15116
imp 15117 89
imp 15118 119
imp 15111 15119
all 15120
all 15121
all 15122
spec 740 127 2396
spec 15123 17 15124
spec 15104 629 15125
spec 15088 622 15126
spec 15058 1 15127
* 4504 285
s 15129
= 4493 15130
imp 15131 89
all 15132
imp 15133 89
* 1 15130
+ 15135 629
= 622 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15134 15141
imp 15142 89
= 4505 4504
imp 15144 89
all 15145
imp 15146 89
+ 9883 1
= 15148 9883
imp 15149 89
all 15150
imp 15151 89
* 9883 622
s 15153
= 7 15154
imp 15155 89
all 15156
imp 15157 89
* 1 15154
+ 15159 5
= 629 15160
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
imp 15158 15165
imp 15166 89
imp 15167 15056
imp 15152 15168
spec 14720 629 2396
spec 15169 622 15170
spec 107 4492 2396
mp 15147 15171 15172
mp 15143 15173 2396
mp 15029 15128 15174
= 184 535
imp 15176 89
all 15177
imp 15178 89
* 1 535
+ 15180 17
= 285 15181
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
imp 15179 15186
imp 15187 89
subst 15188 5 629 2396 2396
mp 15017 15175 15189
subst 15002 622 1 15190 2396
subst 14984 629 5 14985 15191
mp 1098 2396 15192
intro 15193
mp 14677 14966 15194
intro 15195
dne 15196
intro 15197
intro 15198
gen 15199
gen 15200
mp 10920 2396 15201
mp 14482 15202 2396
intro 15203
mp 14485 14675 15204
intro 15205
mp 14488 14647 15206
intro 15207
mp 14645 14646 15208
intro 15209
intro 15210
mp 14498 2396 2396
intro 15212
intro 15213
mp 14500 2396 15214
intro 15215
dne 15216
mp 14498 15211 15217
intro 15218
mp 14482 2396 2396
intro 15220
intro 15221
mp 14500 2396 15222
intro 15223
dne 15224
mp 14482 15219 15225
intro 15226
mp 14501 15227 2396
mp 14611 2396 15228
intro 15229
gen 15230
mp 14503 2396 15231
intro 15232
dne 15233
mp 14572 2396 15234
intro 15235
gen 15236
mp 14506 14545 15237
intro 15238
dne 15239
intro 15240
mp 1118 2396 3484
intro 15242
dne 15243
mp 789 15241 15244
intro 15245
mp 1117 2396 2396
intro 15247
intro 15248
mp 1118 2396 15249
intro 15250
dne 15251
mp 1117 15246 15252
intro 15253
mp 1119 2396 2396
intro 15255
intro 15256
mp 1121 2396 15257
intro 15258
dne 15259
mp 1119 15254 15260
intro 15261
mp 1121 2396 12133
intro 15263
dne 15264
mp 1083 15262 15265
intro 15266
mp 1122 15267 2396
mp 14494 2396 15268
intro 15269
gen 15270
mp 1124 2396 15271
intro 15272
dne 15273
mp 14467 2396 15274
intro 15275
gen 15276
mp 1127 2396 15277
intro 15278
dne 15279
intro 15280
gen 15281
gen 15282
mp 1161 14440 15283
intro 15284
= 51 1076
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
imp 1075 15290
imp 15291 89
= 51 273
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 271 15297
imp 15298 89
= 51 1091
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 1090 15304
imp 15305 89
imp 15299 15306
imp 265 15307
all 15308
all 15309
imp 15292 89
imp 15310 15311
imp 15312 89
imp 15313 89
imp 15292 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
spec 1112 51 2396
s 1239
= 1071 15321
imp 15322 89
all 15323
imp 15324 89
* 1 15321
+ 15326 51
= 51 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 15325 15332
imp 15333 89
* 183 51
s 15335
= 7 15336
imp 15337 89
all 15338
imp 15339 89
* 1 15336
+ 15341 5
= 51 15342
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15340 15347
imp 15348 89
* 296 51
s 15350
= 1086 15351
imp 15352 89
all 15353
imp 15354 89
* 1 15351
+ 15356 1084
= 51 15357
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 15355 15362
imp 15363 89
imp 15349 15364
imp 265 15365
all 15366
all 15367
imp 15334 89
imp 15368 15369
imp 15370 89
imp 15371 89
imp 15334 15372
imp 15373 89
spec 15317 51 2396
= 12455 15321
spec 15323 0 2396
= 1 15321
= 15321 1
= 15321 208
refl 15321
law 15381
subst 15380 1239 51 5833 15382
subst 15379 1070 2496 2623 15383
subst 15378 15321 2496 15384 15382
subst 12458 2496 15321 15385 12464
mp 15376 15377 15386
intro 15387
mp 15325 2396 15388
* 0 15321
+ 15390 51
= 51 15391
spec 15329 0 2396
= 1 15391
= 15391 1
= 15391 4607
= 15390 1
* 0 2496
spec 49 2496 2396
= 15390 48
refl 15390
law 15401
subst 15400 15321 2496 15384 15402
subst 15397 15398 0 15399 15403
refl 15391
law 15405
subst 15396 15390 0 15404 15406
subst 15395 9642 51 9651 15407
subst 15394 15391 51 15408 15406
mp 15392 15393 15409
intro 15410
mp 15331 15389 15411
intro 15412
mp 15334 2396 15413
= 2 17
imp 15415 89
all 15416
imp 15417 89
= 775 0
imp 15419 89
all 15420
imp 15421 89
imp 112 2419
imp 15422 15423
spec 2462 0 2463
spec 15424 5 15425
mp 265 15426 2396
spec 112 5 2396
mp 15418 15427 15428
mp 13235 13236 15429
intro 15430
dne 15431
intro 15432
intro 15433
gen 15434
gen 15435
mp 15368 2396 15436
mp 15334 15437 15413
intro 15438
mp 15371 15414 15439
intro 15440
mp 15374 15375 15441
intro 15442
mp 15319 15320 15443
intro 15444
mp 1114 15285 15445
intro 15446
imp 1010 89
all 15448
spec 981 1 2396
spec 980 1 15450
imp 1030 3443
imp 579 15452
imp 3316 15453
all 15454
all 15455
all 15456
imp 15457 1480
imp 15458 89
imp 15459 89
imp 261 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
spec 15469 1 2396
imp 1461 881
all 15473
all 15474
imp 15475 1480
imp 15476 89
imp 15477 89
imp 261 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 15486 15468
spec 1064 5 2396
spec 15487 1 15488
mp 1010 15489 2396
mp 1062 15472 15490
intro 15491
mp 15471 2396 15492
intro 15493
gen 15494
mp 15449 15451 15495
intro 15496
dne 15497
gen 15498
mp 1069 15447 15499
intro 15500
imp 15457 1552
imp 15502 89
imp 15503 89
imp 261 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 3465 3377
imp 15513 89
imp 15514 89
imp 261 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 3449 3423
imp 15524 89
imp 15525 89
imp 3395 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
spec 15521 5 2396
spec 15529 1 2396
s 3620
+ 15534 1
= 15535 1017
imp 15536 89
all 15537
imp 15538 89
+ 1022 3620
= 285 15540
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 15539 15545
imp 15546 89
imp 1037 15547
imp 1040 5289
imp 15549 89
imp 15548 15550
imp 15551 89
= 184 3599
imp 15553 89
all 15554
imp 15555 89
+ 3604 17
= 622 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15556 15562
imp 15563 89
imp 3612 119
imp 15564 15565
= 184 3652
imp 15567 89
all 15568
imp 15569 89
+ 3657 17
= 629 15571
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
imp 15570 15576
imp 15577 89
imp 3665 119
imp 15578 15579
all 15580
= 7 3690
imp 15582 89
all 15583
imp 15584 89
+ 3695 5
= 800 15586
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15585 15591
imp 15592 89
imp 15593 119
imp 3703 15594
all 15595
all 15596
= 833 572
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 570 15602
imp 15603 89
= 833 727
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 726 15609
imp 15610 89
imp 15611 119
imp 15604 15612
all 15613
all 15614
all 15615
spec 740 142 2396
spec 15616 127 15617
spec 15597 183 15618
spec 15581 1 15619
spec 15566 293 15620
mp 1030 15621 2396
mp 15548 2396 2396
intro 15623
intro 15624
mp 15551 2396 15625
intro 15626
dne 15627
mp 1037 15628 2396
mp 15547 15622 15629
intro 15630
mp 1039 2396 15631
spec 15566 5 15620
mp 1030 15633 2396
mp 15549 2396 2396
intro 15635
intro 15636
mp 15551 2396 15637
intro 15638
dne 15639
mp 1040 15640 2396
mp 5289 15634 15641
intro 15642
mp 1042 15632 15643
intro 15644
intro 15645
= 672 800
imp 15647 89
all 15648
imp 15649 89
= 1801 800
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 470 15655
imp 15656 89
s 3677
+ 15658 1
= 15659 3599
imp 15660 89
all 15661
imp 15662 89
+ 3604 3677
= 622 15664
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 15663 15669
imp 15670 89
imp 15657 15671
imp 15657 89
imp 15673 3612
imp 15674 89
imp 15672 15675
imp 15676 89
imp 5420 15677
imp 15650 15678
= 70 833
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
imp 284 15684
imp 15685 89
= 295 11909
imp 15687 89
all 15688
imp 15689 89
+ 11914 293
= 629 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15690 15696
imp 15697 89
imp 15686 15698
imp 15686 89
= 7 11909
imp 15701 89
all 15702
imp 15703 89
+ 11914 5
= 629 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15704 15710
imp 15711 89
imp 15700 15712
imp 15713 89
imp 15699 15714
imp 15715 89
imp 638 15716
imp 9776 15717
all 15718
spec 15719 17 2396
spec 15679 5 15720
mp 1014 15721 2396
mp 579 15722 2396
mp 15552 15646 15723
intro 15724
intro 15725
intro 15726
gen 15727
gen 15728
gen 15729
mp 1051 2396 15730
mp 789 15731 2396
intro 15732
mp 1053 3434 15733
intro 15734
mp 1056 15533 15735
intro 15736
mp 15531 15532 15737
intro 15738
intro 15739
mp 1000 2396 3484
intro 15741
dne 15742
mp 789 15740 15743
intro 15744
mp 999 2396 2396
intro 15746
intro 15747
mp 1000 2396 15748
intro 15749
dne 15750
mp 999 15745 15751
intro 15752
mp 1001 2396 2396
intro 15754
intro 15755
mp 1003 2396 15756
intro 15757
dne 15758
mp 1001 15753 15759
intro 15760
mp 1003 2396 3507
intro 15762
dne 15763
mp 261 15761 15764
intro 15765
mp 1004 15766 2396
mp 15523 2396 15767
intro 15768
gen 15769
mp 1006 2396 15770
intro 15771
dne 15772
mp 15512 2396 15773
intro 15774
gen 15775
mp 1009 2396 15776
intro 15777
dne 15778
intro 15779
gen 15780
gen 15781
mp 1065 15501 15782
intro 15783
imp 940 89
all 15785
imp 15786 89
imp 980 15787
all 15788
imp 265 996
all 15790
all 15791
imp 15792 1433
imp 15793 89
imp 15794 89
imp 261 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
ind 980
spec 15804 0 2396
spec 345 1 2396
mp 345 15808 15809
intro 15810
mp 15806 15807 15811
= 70 800
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
imp 284 15817
imp 15818 89
imp 15819 311
imp 15819 89
imp 15821 325
imp 15822 89
imp 15820 15823
imp 15824 89
imp 280 15825
imp 10807 15826
all 15827
all 15828
imp 15829 10850
imp 15830 89
imp 15831 89
imp 261 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
spec 15841 1 2396
imp 1461 15826
all 15845
all 15846
imp 15847 1480
imp 15848 89
imp 15849 89
imp 261 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 2012 89
imp 603 15859
imp 15860 89
imp 15861 89
imp 15862 15840
imp 15858 15863
imp 15686 311
imp 15700 325
imp 15866 89
imp 15865 15867
imp 15868 89
imp 280 15869
imp 793 15870
all 15871
all 15872
imp 15873 885
imp 15874 89
imp 15875 89
imp 261 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
imp 909 15870
all 15885
all 15886
imp 15887 929
imp 15888 89
imp 15889 89
imp 261 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 313 15898
imp 15884 15899
all 15900
spec 944 17 2396
spec 15901 5 15902
spec 15864 1 15903
mp 896 15904 2396
mp 904 15905 2396
mp 940 15844 15906
intro 15907
mp 15843 2396 15908
intro 15909
spec 15841 13 2396
s 10593
+ 15912 1
= 15913 10812
imp 15914 89
all 15915
imp 15916 89
+ 10817 10593
= 17 15918
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 15917 15923
imp 15924 89
imp 15925 89
imp 15829 15926
imp 15927 89
imp 15928 89
imp 261 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15861 15937
imp 15858 15938
imp 15887 961
imp 15940 89
imp 15941 89
imp 261 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 292 15950
imp 15884 15951
all 15952
spec 976 17 2396
spec 15953 5 15954
spec 15939 1 15955
mp 896 15956 2396
mp 903 15957 2396
mp 972 15911 15958
intro 15959
mp 15843 2396 15960
intro 15961
mp 904 15910 15962
intro 15963
dne 15964
mp 15843 2396 15965
intro 15966
gen 15967
mp 979 2396 15968
intro 15969
dne 15970
intro 15971
gen 15972
mp 15789 15812 15973
gen 15974
mp 982 15784 15975
intro 15976
s 11307
+ 15978 1
= 15979 10812
imp 15980 89
all 15981
imp 15982 89
+ 10817 11307
= 17 15984
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 15983 15989
imp 15990 89
imp 15991 89
imp 15829 15992
imp 15993 89
imp 15994 89
imp 261 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 10917 15870
all 16004
all 16005
s 11325
+ 16007 1
= 16008 10923
imp 16009 89
all 16010
imp 16011 89
+ 10928 11325
= 17 16013
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 16012 16018
imp 16019 89
imp 16020 89
imp 16006 16021
imp 16022 89
imp 16023 89
imp 261 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 16020 14499
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
all 16038
spec 14519 3620 14544
= 70 7552
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
imp 284 16045
imp 16046 89
imp 16047 311
imp 16047 89
imp 16049 325
imp 16050 89
imp 16048 16051
imp 16052 89
imp 280 16053
imp 10993 16054
all 16055
all 16056
+ 622 629
s 16058
+ 16059 1
= 16060 10999
imp 16061 89
all 16062
imp 16063 89
+ 11004 16058
= 17 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 16064 16070
imp 16071 89
imp 16072 89
imp 16057 16073
imp 16074 89
imp 16075 89
imp 261 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
= 70 7769
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 284 16089
imp 16090 89
imp 16091 311
imp 16091 89
imp 16093 325
imp 16094 89
imp 16092 16095
imp 16096 89
imp 280 16097
imp 14577 16098
all 16099
all 16100
+ 629 800
s 16102
+ 16103 1
= 16104 14586
imp 16105 89
all 16106
imp 16107 89
+ 14591 16102
= 17 16109
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 16108 16114
imp 16115 89
imp 16116 89
imp 16101 16117
imp 16118 89
imp 16119 89
imp 261 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
= 285 304
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 302 16133
imp 16134 89
imp 16047 16135
= 285 318
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 317 16141
imp 16142 89
imp 16049 16143
imp 16144 89
imp 16136 16145
imp 16146 89
imp 3900 16147
imp 10993 16148
all 16149
all 16150
= 127 16065
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 16064 16156
imp 16157 89
imp 16158 89
imp 16151 16159
imp 16160 89
imp 16161 89
imp 3395 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
spec 16126 5 2396
spec 16165 1 2396
= 246 4223
imp 16170 89
all 16171
imp 16172 89
+ 4228 0
= 142 16174
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 16173 16179
imp 16180 89
spec 14669 0 14670
mp 14663 16182 14672
mp 16181 16183 2396
mp 261 2396 16184
= 295 14679
imp 16186 89
all 16187
imp 16188 89
+ 14684 293
= 622 16190
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 16189 16195
imp 16196 89
imp 15686 16197
= 7 14679
imp 16199 89
all 16200
imp 16201 89
+ 14684 5
= 622 16203
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
imp 16202 16208
imp 16209 89
imp 15700 16210
imp 16211 89
imp 16198 16212
imp 16213 89
spec 14717 13 14721
mp 14696 16215 14730
mp 16198 2396 2396
intro 16217
intro 16218
mp 16213 2396 16219
intro 16220
dne 16221
mp 15686 16222 2396
mp 16197 16216 16223
intro 16224
mp 15865 2396 16225
spec 14717 1 14721
mp 14696 16227 14730
mp 16211 2396 2396
intro 16229
intro 16230
mp 16213 2396 16231
intro 16232
dne 16233
mp 15700 16234 2396
mp 16210 16228 16235
intro 16236
mp 15866 16226 16237
intro 16238
intro 16239
= 364 7552
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 603 16245
imp 16246 89
+ 10529 1
= 16248 14702
imp 16249 89
all 16250
imp 16251 89
+ 14707 5119
= 629 16253
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 16252 16258
imp 16259 89
imp 16247 16260
imp 16247 89
imp 16262 14715
imp 16263 89
imp 16261 16264
imp 16265 89
imp 14746 16266
imp 3347 16267
= 295 14762
imp 16269 89
all 16270
imp 16271 89
+ 14767 293
= 800 16273
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 16272 16278
imp 16279 89
imp 16091 16280
= 7 14762
imp 16282 89
all 16283
imp 16284 89
+ 14767 5
= 800 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16285 16291
imp 16292 89
imp 16093 16293
imp 16294 89
imp 16281 16295
imp 16296 89
imp 809 16297
imp 9842 16298
all 16299
spec 16300 5 2396
spec 16268 1 16301
mp 1615 16302 2396
mp 4355 16303 14952
mp 16214 16240 16304
intro 16305
mp 1615 16306 14963
mp 15869 2396 16307
intro 16308
= 59 7552
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 355 16314
imp 16315 89
s 18
+ 16317 1
= 16318 14971
imp 16319 89
all 16320
imp 16321 89
+ 14976 18
= 285 16323
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
imp 16322 16328
imp 16329 89
imp 16316 16330
imp 16316 89
= 184 14971
imp 16333 89
all 16334
imp 16335 89
+ 14976 17
= 285 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16336 16342
imp 16343 89
imp 16332 16344
imp 16345 89
imp 16331 16346
imp 16347 89
= 246 833
imp 16349 89
all 16350
imp 16351 89
= 8797 7552
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 16352 16357
imp 16358 89
+ 5 833
s 16360
+ 16361 1
= 16362 14989
imp 16363 89
all 16364
imp 16365 89
+ 14994 16360
= 285 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16366 16372
imp 16373 89
imp 16359 16374
imp 16359 89
= 7 14989
imp 16377 89
all 16378
imp 16379 89
+ 14994 5
= 285 16381
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 16380 16386
imp 16387 89
imp 16376 16388
imp 16389 89
imp 16375 16390
imp 16391 89
= 246 800
imp 16393 89
all 16394
imp 16395 89
= 7082 833
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
imp 16396 16401
imp 16402 89
imp 16403 89
* 14584 127
s 16405
= 4493 16406
imp 16407 89
all 16408
imp 16409 89
* 1 16406
+ 16411 629
= 142 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
imp 16410 16417
imp 16418 89
imp 16404 16419
= 16104 16406
imp 16421 89
all 16422
imp 16423 89
+ 16411 16102
= 142 16425
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 16424 16430
imp 16431 89
imp 16403 16432
mp 16433 2396 4891
mp 16403 2396 2396
intro 16435
dne 16436
intro 16437
mp 16420 16434 16438
intro 16439
subst 16392 622 1 15190 16440
subst 16348 629 5 14985 16441
mp 15869 2396 16442
intro 16443
mp 14677 16309 16444
intro 16445
dne 16446
intro 16447
intro 16448
gen 16449
gen 16450
mp 16006 2396 16451
mp 16020 16452 2396
intro 16453
mp 16023 16185 16454
intro 16455
mp 16026 16169 16456
intro 16457
mp 16167 16168 16458
intro 16459
intro 16460
mp 16033 2396 15214
intro 16462
dne 16463
mp 14498 16461 16464
intro 16465
mp 16020 2396 2396
intro 16467
intro 16468
mp 16033 2396 16469
intro 16470
dne 16471
mp 16020 16466 16472
intro 16473
mp 16034 16474 2396
mp 16128 2396 16475
intro 16476
gen 16477
mp 16036 2396 16478
intro 16479
dne 16480
mp 16084 2396 16481
intro 16482
gen 16483
mp 16039 16040 16484
intro 16485
dne 16486
intro 16487
mp 886 2396 3484
intro 16489
dne 16490
mp 789 16488 16491
intro 16492
mp 884 2396 2396
intro 16494
intro 16495
mp 886 2396 16496
intro 16497
dne 16498
mp 884 16493 16499
intro 16500
mp 887 2396 2396
intro 16502
intro 16503
mp 889 2396 16504
intro 16505
dne 16506
mp 887 16501 16507
intro 16508
mp 889 2396 3507
intro 16510
dne 16511
mp 261 16509 16512
intro 16513
mp 890 16514 2396
mp 16032 2396 16515
intro 16516
gen 16517
mp 892 2396 16518
intro 16519
dne 16520
mp 16003 2396 16521
intro 16522
gen 16523
mp 895 2396 16524
intro 16525
dne 16526
intro 16527
intro 16528
gen 16529
gen 16530
gen 16531
mp 977 15977 16532
intro 16533
imp 15829 10826
imp 16535 89
imp 16536 89
imp 261 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
= 3364 10923
imp 16546 89
all 16547
imp 16548 89
+ 10928 285
= 17 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16549 16555
imp 16556 89
imp 16557 89
imp 16006 16558
imp 16559 89
imp 16560 89
imp 261 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16557 14499
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
all 16575
spec 14519 17 14544
= 4466 10999
imp 16578 89
all 16579
imp 16580 89
+ 11004 622
= 17 16582
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 16581 16587
imp 16588 89
imp 16589 89
imp 16057 16590
imp 16591 89
imp 16592 89
imp 261 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
= 4493 14586
imp 16602 89
all 16603
imp 16604 89
+ 14591 629
= 17 16606
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 16605 16611
imp 16612 89
imp 16613 89
imp 16101 16614
imp 16615 89
imp 16616 89
imp 261 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
= 127 16582
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 16581 16630
imp 16631 89
imp 16632 89
imp 16151 16633
imp 16634 89
imp 16635 89
imp 3395 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
spec 16623 5 2396
spec 16639 1 2396
mp 16433 2396 16438
mp 16420 16644 4891
intro 16645
subst 16392 622 1 15190 16646
subst 16348 629 5 14985 16647
mp 15869 2396 16648
intro 16649
mp 14677 16309 16650
intro 16651
dne 16652
intro 16653
intro 16654
gen 16655
gen 16656
mp 16006 2396 16657
mp 16557 16658 2396
intro 16659
mp 16560 16185 16660
intro 16661
mp 16563 16643 16662
intro 16663
mp 16641 16642 16664
intro 16665
intro 16666
mp 16570 2396 15214
intro 16668
dne 16669
mp 14498 16667 16670
intro 16671
mp 16557 2396 2396
intro 16673
intro 16674
mp 16570 2396 16675
intro 16676
dne 16677
mp 16557 16672 16678
intro 16679
mp 16571 16680 2396
mp 16625 2396 16681
intro 16682
gen 16683
mp 16573 2396 16684
intro 16685
dne 16686
mp 16601 2396 16687
intro 16688
gen 16689
mp 16576 16577 16690
intro 16691
dne 16692
intro 16693
mp 789 16694 16491
intro 16695
mp 884 16696 16499
intro 16697
mp 887 16698 16507
intro 16699
mp 261 16700 16512
intro 16701
mp 890 16702 2396
mp 16569 2396 16703
intro 16704
gen 16705
mp 892 2396 16706
intro 16707
dne 16708
mp 16545 2396 16709
intro 16710
gen 16711
mp 895 2396 16712
intro 16713
dne 16714
intro 16715
intro 16716
gen 16717
gen 16718
gen 16719
mp 945 16534 16720
intro 16721
imp 15593 89
all 16723
imp 842 89
all 16725
imp 16726 89
= 7552 273
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 271 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
all 16737
spec 446 622 2396
spec 16738 285 16739
spec 16727 5 16740
* 671 800
s 16742
= 7 16743
imp 16744 89
all 16745
imp 16746 89
* 1 16743
+ 16748 5
= 833 16749
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 16747 16754
imp 16755 89
* 671 622
s 16757
= 184 16758
imp 16759 89
all 16760
imp 16761 89
* 1 16758
+ 16763 17
= 629 16764
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 16762 16769
imp 16770 89
= 7 16758
imp 16772 89
all 16773
imp 16774 89
+ 16763 5
= 629 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16775 16781
imp 16782 89
imp 16783 119
imp 16771 16784
* 673 629
s 16786
= 184 16787
imp 16788 89
all 16789
imp 16790 89
* 1 16787
+ 16792 17
= 800 16793
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 16791 16798
imp 16799 89
= 7 16787
imp 16801 89
all 16802
imp 16803 89
+ 16792 5
= 800 16805
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16804 16810
imp 16811 89
imp 16812 119
imp 16800 16813
all 16814
* 409 800
s 16816
= 184 16817
imp 16818 89
all 16819
imp 16820 89
* 1 16817
+ 16822 17
= 833 16823
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 16821 16828
imp 16829 89
= 7 16817
imp 16831 89
all 16832
imp 16833 89
+ 16822 5
= 833 16835
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 16834 16840
imp 16841 89
imp 16842 119
imp 16830 16843
all 16844
all 16845
= 7552 572
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 570 16851
imp 16852 89
= 7552 727
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 726 16858
imp 16859 89
imp 16860 119
imp 16853 16861
all 16862
all 16863
all 16864
spec 740 285 2396
spec 16865 142 16866
spec 16846 17 16867
spec 16815 1 16868
spec 16785 5 16869
= 672 285
imp 16871 89
all 16872
imp 16873 89
imp 16756 16783
imp 16874 16875
imp 793 14818
all 16877
spec 16878 17 2396
spec 16876 1 16879
mp 13178 16880 2396
mp 15593 16881 2396
mp 4305 16870 16882
mp 4293 16883 2396
subst 16756 1 5 16884 2396
mp 3703 2396 16885
intro 16886
gen 16887
mp 16724 16741 16888
intro 16889
dne 16890
intro 16891
intro 16892
intro 16893
gen 16894
gen 16895
gen 16896
gen 16897
gen 16898
gen 16899
gen 16900
mp 867 16722 16901
intro 16902
imp 474 394
imp 355 16904
all 16905
+ 285 17
+ 16907 1
= 16908 5
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
imp 16906 16913
imp 16914 89
imp 16915 89
imp 355 16916
imp 16917 89
imp 16918 89
all 16919
+ 622 127
+ 16921 1
= 16922 5
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 397 16927
imp 16928 89
imp 16929 89
imp 355 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
spec 407 128 2396
spec 16935 5 16936
imp 842 280
imp 1461 16938
all 16939
all 16940
imp 16941 89
imp 1551 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 809 760
imp 793 16951
all 16952
all 16953
imp 16954 89
all 16955
= 8 285
imp 16957 89
all 16958
imp 16959 89
imp 16960 394
imp 355 16961
all 16962
imp 842 760
imp 1461 16964
all 16965
all 16966
imp 16967 89
all 16968
imp 16969 89
imp 7714 16970
imp 16963 16971
imp 355 16972
imp 14817 760
imp 621 16974
all 16975
all 16976
imp 16977 89
all 16978
imp 16979 89
imp 4637 16980
imp 397 16981
imp 355 16982
all 16983
= 7769 631
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
imp 628 16989
imp 16990 89
imp 16991 760
imp 621 16992
all 16993
all 16994
imp 16995 89
all 16996
imp 16997 89
imp 11935 16998
imp 397 16999
imp 355 17000
all 17001
all 17002
spec 773 142 2396
spec 17003 127 17004
spec 16984 17 17005
spec 16973 1 17006
mp 355 17007 2396
mp 16906 17008 2396
= 5232 16907
imp 17010 89
all 17011
imp 17012 89
= 4624 16921
imp 17014 89
all 17015
imp 17016 89
imp 16926 7714
imp 17017 17018
= 4633 17
imp 17020 89
all 17021
imp 17022 89
imp 123 4637
imp 17023 17024
all 17025
spec 140 142 2396
spec 17026 3238 17027
spec 17019 1 17028
= 3238 3238
spec 17011 5 2396
refl 3238
law 17032
mp 17030 17031 17033
intro 17034
mp 17013 17029 17035
mp 16912 17036 2396
mp 5240 17009 17037
imp 14817 280
imp 1615 17039
all 17040
all 17041
imp 17042 89
imp 3376 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
= 672 14398
imp 17052 89
all 17053
imp 17054 89
* 1 14398
+ 17056 142
= 5 17057
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 17055 17062
imp 17063 89
= 142 4348
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 4346 17069
imp 17070 89
= 127 4348
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
imp 4346 17076
imp 17077 89
imp 17071 17078
imp 1461 17079
all 17080
all 17081
imp 17082 89
imp 17064 17083
imp 17084 89
imp 17085 89
all 17086
imp 16960 526
imp 355 17088
all 17089
imp 7718 607
imp 355 17091
all 17092
* 905 142
s 17094
= 184 17095
imp 17096 89
all 17097
imp 17098 89
* 1 17095
+ 17100 17
= 5 17101
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
imp 17099 17106
imp 17107 89
= 285 631
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 628 17113
imp 17114 89
imp 17115 645
imp 1615 17116
all 17117
all 17118
imp 17119 89
imp 17108 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 390 17125
imp 17093 17126
imp 603 17127
imp 390 478
imp 355 17129
all 17130
= 5 4286
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 4284 17136
imp 17137 89
= 622 802
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 799 17143
imp 17144 89
= 127 802
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
imp 799 17150
imp 17151 89
imp 17145 17152
imp 621 17153
all 17154
all 17155
imp 17156 89
imp 17138 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 474 17162
imp 17131 17163
imp 470 17164
all 17165
spec 661 1 2396
spec 660 5 17167
spec 17166 127 17168
spec 17128 17 17169
mp 284 17170 2396
mp 17090 17171 2396
= 16922 17
imp 17173 89
all 17174
imp 17175 89
= 128 16921
imp 17177 89
all 17178
imp 17179 89
+ 629 142
= 143 17181
imp 17182 89
all 17183
imp 17184 89
+ 17181 1
= 17186 5
imp 17187 89
all 17188
imp 17189 89
imp 17190 745
imp 17185 17191
spec 5243 16907 5244
spec 17192 5 17193
+ 17 285
= 17195 16907
spec 17178 285 2396
spec 8911 285 8912
mp 17196 17197 17198
intro 17199
mp 17180 17194 17200
mp 17176 17201 2396
mp 132 17172 17202
= 4466 9781
imp 17204 89
all 17205
imp 17206 89
+ 9786 622
= 17 17208
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
imp 17207 17213
imp 17214 89
imp 14840 280
imp 9776 17216
all 17217
all 17218
imp 17219 89
imp 17215 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
spec 17226 1 2396
imp 842 17078
imp 1461 17230
all 17231
all 17232
imp 17233 89
imp 17064 17234
imp 17235 89
spec 17046 17 2396
mp 17064 2396 2396
= 285 14739
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
imp 14737 17243
imp 17244 89
= 142 14739
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 14737 17250
imp 17251 89
imp 17245 17252
imp 3316 17253
= 285 802
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
imp 799 17259
imp 17260 89
imp 17145 17261
imp 9776 17262
all 17263
spec 17264 5 2396
spec 17254 1 17265
mp 1461 17266 2396
* 409 833
s 17268
= 7 17269
imp 17270 89
all 17271
imp 17272 89
* 1 17269
+ 17274 5
= 7552 17275
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 17273 17280
imp 17281 89
imp 17282 17245
imp 3316 17283
imp 14840 17145
imp 9776 17285
all 17286
spec 17287 5 2396
spec 17284 1 17288
mp 1461 17289 2396
mp 842 17290 2396
mp 17071 17267 17291
intro 17292
intro 17293
gen 17294
gen 17295
mp 17233 17238 17296
intro 17297
mp 17236 17237 17298
intro 17299
mp 17048 17229 17300
intro 17301
intro 17302
mp 17082 2396 2396
intro 17304
intro 17305
mp 17084 2396 17306
intro 17307
dne 17308
mp 17082 17303 17309
intro 17310
intro 17238
intro 17312
mp 17084 2396 17313
intro 17314
dne 17315
mp 17064 17311 17316
intro 17317
mp 17085 17318 2396
mp 17228 2396 17319
intro 17320
gen 17321
mp 17087 17203 17322
intro 17323
dne 17324
mp 17051 2396 17325
intro 17326
gen 17327
mp 16956 17038 17328
intro 17329
dne 17330
intro 17331
mp 16912 2396 2396
intro 17333
intro 17334
mp 16914 2396 17335
intro 17336
dne 17337
mp 16912 17332 17338
intro 17339
mp 16906 2396 2396
intro 17341
intro 17342
mp 16914 2396 17343
intro 17344
dne 17345
mp 16906 17340 17346
intro 17347
mp 16915 2396 2396
intro 17349
intro 17350
mp 16917 2396 17351
intro 17352
dne 17353
mp 16915 17348 17354
intro 17355
mp 355 2396 2396
intro 17357
intro 17358
mp 16917 2396 17359
intro 17360
dne 17361
mp 355 17356 17362
intro 17363
mp 16918 17364 2396
mp 16950 2396 17365
intro 17366
gen 17367
mp 16920 16937 17368
intro 17369
dne 17370
gen 17371
gen 17372
gen 17373
gen 17374
mp 826 16903 17375
intro 17376
imp 809 17078
imp 1954 17378
all 17379
all 17380
imp 17381 89
all 17382
imp 17383 89
imp 390 17384
all 17385
spec 17385 5 2396
mp 3227 17387 3259
intro 17388
= 184 671
imp 17390 89
all 17391
imp 17392 89
imp 17393 17378
all 17394
all 17395
imp 17396 89
all 17397
imp 17398 89
imp 533 17399
imp 17385 17400
all 17401
imp 265 761
all 17403
all 17404
imp 17405 89
all 17406
imp 17407 89
imp 15418 17408
ind 17385
= 0 273
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 271 17415
imp 17416 89
imp 4355 17417
imp 265 17418
all 17419
all 17420
spec 17406 0 2396
mp 17421 17422 15436
intro 17423
intro 17424
mp 17409 17410 17425
mp 390 2396 2396
imp 842 645
imp 11174 17428
all 17429
all 17430
imp 17431 89
all 17432
imp 17433 89
imp 14746 89
all 17435
imp 809 89
all 17437
imp 17438 89
= 833 273
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 271 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
all 17449
spec 446 285 2396
spec 17450 142 17451
spec 17439 5 17452
imp 14817 17152
imp 909 17454
all 17455
all 17456
imp 17457 89
all 17458
imp 17459 89
= 5 5298
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 5297 17465
imp 17466 89
imp 17261 17152
imp 793 17468
all 17469
all 17470
imp 17471 89
imp 17467 17472
imp 17473 89
imp 17474 89
all 17475
imp 16960 2016
imp 355 17477
all 17478
= 5 3642
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 3640 17484
imp 17485 89
= 622 835
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 832 17491
imp 17492 89
= 127 835
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
imp 832 17498
imp 17499 89
imp 17493 17500
imp 1461 17501
all 17502
all 17503
imp 17504 89
imp 17486 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 16960 17510
imp 17479 17511
imp 3669 17512
imp 390 3935
imp 355 17514
all 17515
= 5 3696
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
imp 3694 17521
imp 17522 89
= 629 14810
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 14808 17528
imp 17529 89
= 127 14810
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 14808 17535
imp 17536 89
imp 17530 17537
imp 621 17538
all 17539
all 17540
imp 17541 89
imp 17523 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 7718 17547
imp 17516 17548
imp 4491 17549
all 17550
= 800 631
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
imp 628 17556
imp 17557 89
imp 17558 645
imp 621 17559
all 17560
all 17561
imp 17562 89
imp 617 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 390 17568
imp 610 17569
imp 603 17570
all 17571
all 17572
spec 661 5 2396
spec 17573 127 17574
spec 17551 17 17575
spec 17513 1 17576
mp 470 17577 2396
= 8 629
imp 17579 89
all 17580
imp 17581 89
imp 17582 2016
imp 355 17583
spec 17584 1 2396
mp 355 17585 2396
= 143 622
imp 17587 89
all 17588
imp 17589 89
imp 5240 123
imp 2174 17591
spec 139 127 2708
spec 17592 285 17593
mp 474 17594 2396
mp 17590 17595 2396
mp 7718 17586 17596
intro 17597
intro 17598
gen 17599
mp 481 17578 17600
= 4633 142
imp 17602 89
all 17603
imp 17604 89
imp 11935 123
imp 3975 17606
spec 139 622 2708
spec 17607 127 17608
* 671 629
s 17610
= 7 17611
imp 17612 89
all 17613
imp 17614 89
* 1 17611
+ 17616 5
= 800 17617
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 17615 17622
imp 17623 89
= 8 800
imp 17625 89
all 17626
imp 17627 89
imp 17624 17628
= 8 833
imp 17630 89
all 17631
imp 17632 89
imp 842 17633
all 17634
= 8 7552
imp 17636 89
all 17637
imp 17638 89
imp 16734 17639
all 17640
all 17641
spec 666 622 2396
spec 17642 285 17643
spec 17635 17 17644
spec 17629 1 17645
mp 14746 17646 2396
mp 17582 17609 17647
mp 17605 17648 2396
mp 474 17601 17649
imp 14840 17500
imp 10807 17651
all 17652
all 17653
imp 17654 89
all 17655
imp 17656 89
spec 17655 1 2396
= 5 285
imp 17659 89
= 622 16835
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
imp 16834 17665
imp 17666 89
= 142 16835
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
imp 16834 17672
imp 17673 89
imp 17667 17674
imp 1014 17675
= 285 14810
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 14808 17681
imp 17682 89
imp 17530 17683
imp 1615 17684
all 17685
spec 17686 5 2396
spec 17676 1 17687
mp 793 17688 2396
* 409 7552
s 17690
= 7 17691
imp 17692 89
all 17693
imp 17694 89
* 1 17691
+ 17696 5
= 7769 17697
imp 17698 89
all 17699
imp 17700 89
imp 17701 89
imp 17695 17702
imp 17703 89
imp 17704 17667
imp 1014 17705
imp 14864 17530
imp 1615 17707
all 17708
spec 17709 5 2396
spec 17706 1 17710
mp 793 17711 2396
mp 14817 17712 2396
mp 17261 17689 17713
intro 17714
spec 14957 285 14958
spec 12417 285 12418
mp 909 17717 2396
mp 3839 17716 17718
mp 17660 17719 2396
mp 793 17715 17720
mp 17152 2396 17721
intro 17722
* 6 800
s 17724
= 184 17725
imp 17726 89
all 17727
imp 17728 89
* 1 17725
+ 17730 17
= 142 17731
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
imp 17729 17736
imp 17737 89
subst 1387 5 285 2396 4662
* 905 833
s 17740
= 7 17741
imp 17742 89
all 17743
imp 17744 89
* 1 17741
+ 17746 5
= 7552 17747
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
imp 17745 17752
imp 17753 89
* 4492 800
s 17755
= 7 17756
imp 17757 89
all 17758
imp 17759 89
* 1 17756
+ 17761 5
= 142 17762
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
imp 17760 17767
imp 17768 89
= 672 17741
imp 17770 89
all 17771
imp 17772 89
+ 17746 142
= 7552 17774
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
imp 17773 17779
imp 17780 89
* 4492 7552
s 17782
= 3364 17783
imp 17784 89
all 17785
imp 17786 89
* 1 17783
+ 17788 285
= 7769 17789
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
imp 17787 17794
imp 17795 89
= 7 17783
imp 17797 89
all 17798
imp 17799 89
+ 17788 5
= 7769 17801
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
imp 17800 17806
imp 17807 89
imp 17808 11038
imp 17796 17809
* 4504 7769
s 17811
= 184 17812
imp 17813 89
all 17814
imp 17815 89
* 1 17812
+ 17817 17
= 10099 17818
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
imp 17816 17823
imp 17824 89
= 7 17812
imp 17826 89
all 17827
imp 17828 89
+ 17817 5
= 10099 17830
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
imp 17829 17835
imp 17836 89
imp 17837 119
imp 17825 17838
all 17839
* 409 10099
s 17841
= 184 17842
imp 17843 89
all 17844
imp 17845 89
* 1 17842
+ 17847 17
= 14895 17848
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 17846 17853
imp 17854 89
= 7 17842
imp 17856 89
all 17857
imp 17858 89
+ 17847 5
= 14895 17860
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
imp 17859 17865
imp 17866 89
imp 17867 119
imp 17855 17868
all 17869
all 17870
= 14916 572
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
imp 570 17876
imp 17877 89
= 14916 727
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
imp 726 17883
imp 17884 89
imp 17885 119
imp 17878 17886
all 17887
all 17888
all 17889
spec 740 833 2396
spec 17890 800 17891
spec 17871 285 17892
spec 17840 127 17893
spec 17810 1 17894
mp 17781 17895 2396
mp 17754 17896 2396
subst 17769 127 1 17897 2396
intro 17898
* 6 7552
s 17900
= 184 17901
imp 17902 89
all 17903
imp 17904 89
* 1 17901
+ 17906 17
= 7769 17907
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
imp 17905 17912
imp 17913 89
refl 285
law 17915
subst 3936 285 5 17739 17916
subst 17914 5 285 17917 2396
mp 17754 17899 17918
subst 17738 285 5 17739 17919
mp 17152 2396 17920
intro 17921
mp 17660 17723 17922
intro 17923
dne 17924
intro 17925
intro 17926
gen 17927
gen 17928
mp 17457 17658 17929
intro 17930
intro 17931
mp 17471 2396 2396
intro 17933
intro 17934
mp 17473 2396 17935
intro 17936
dne 17937
mp 17471 17932 17938
intro 17939
mp 17467 2396 2396
intro 17941
intro 17942
mp 17473 2396 17943
intro 17944
dne 17945
mp 17467 17940 17946
intro 17947
mp 17474 17948 2396
mp 17657 2396 17949
intro 17950
gen 17951
mp 17476 17650 17952
intro 17953
dne 17954
mp 17460 2396 17955
intro 17956
gen 17957
mp 17436 17453 17958
intro 17959
dne 17960
mp 17434 2396 17961
intro 17962
gen 17963
mp 17383 17427 17964
intro 17965
dne 17966
intro 17967
imp 201 123
imp 13906 17969
spec 139 208 2708
spec 17970 17 17971
spec 117 1 2396
mp 117 17972 17973
mp 533 17974 2396
mp 390 17968 17975
intro 17976
intro 17977
gen 17978
mp 17402 17426 17979
mp 17386 17389 17980
intro 17981
intro 17982
intro 17983
gen 17984
gen 17985
gen 17986
gen 17987
mp 774 17377 17988
intro 17989
+ 580 5
= 17991 285
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 726 17996
imp 17997 89
+ 580 17
= 17999 285
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
imp 570 18004
imp 18005 89
* 3584 1
+ 18007 127
= 18008 622
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
imp 3588 18013
imp 18014 89
+ 18007 5
= 18016 622
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
imp 5412 18021
imp 18022 89
imp 18023 1911
imp 18015 18024
* 3636 1
+ 18026 17
= 18027 629
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
imp 3640 18032
imp 18033 89
= 7 3636
imp 18035 89
all 18036
imp 18037 89
+ 18026 5
= 18039 629
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
imp 18038 18044
imp 18045 89
imp 18046 119
imp 18034 18047
all 18048
= 697 800
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
imp 696 18054
imp 18055 89
= 415 800
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
imp 413 18061
imp 18062 89
imp 18063 119
imp 18056 18064
all 18065
all 18066
spec 716 142 2396
spec 18067 266 18068
spec 18049 5 18069
spec 18025 1 18070
imp 5420 18023
* 624 1
+ 18073 5
= 18074 629
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 628 18079
imp 18080 89
imp 638 18081
all 18082
= 800 273
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
imp 271 18088
imp 18089 89
= 429 800
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
imp 271 18095
imp 18096 89
imp 18090 18097
all 18098
all 18099
spec 721 142 2396
spec 18100 127 18101
spec 18083 17 18102
spec 18072 5 18103
mp 579 18104 2396
mp 18006 18071 18105
spec 18072 1 18103
mp 734 18107 2396
mp 17998 18106 18108
intro 18109
intro 18110
gen 18111
gen 18112
gen 18113
gen 18114
gen 18115
mp 741 17990 18116
intro 18117
mp 271 2396 2396
intro 18119
intro 18120
mp 279 2396 18121
intro 18122
dne 18123
mp 271 2396 18124
mp 277 2396 2396
intro 18126
intro 18127
mp 279 2396 18128
intro 18129
dne 18130
spec 18001 1 2396
* 538 5
+ 18133 17
= 18134 1
subst 3873 142 273 2396 7847
= 18134 42
= 580 571
spec 66 267 2396
spec 18138 1 18139
refl 429
law 18141
subst 18137 428 272 18140 18142
subst 18135 273 142 18136 18143
mp 430 18132 18144
intro 18145
mp 18003 2396 18146
intro 18147
gen 18148
mp 276 18131 18149
intro 18150
dne 18151
mp 433 18125 18152
intro 18153
intro 18154
gen 18155
gen 18156
gen 18157
gen 18158
mp 722 18118 18159
intro 18160
imp 683 89
all 18162
+ 678 17
= 679 18164
= 7834 5126
= 142 127
imp 18166 18167
spec 7839 17 7840
spec 18168 678 18169
+ 11039 142
= 18171 1
= 622 1
+ 11025 127
+ 11039 127
= 18174 18175
= 775 673
imp 18177 89
all 18178
imp 18179 89
= 672 905
imp 18181 89
all 18182
imp 18183 89
+ 1465 127
= 18185 622
+ 11025 142
= 18187 622
imp 18188 219
imp 18186 18189
imp 18184 18190
= 3364 4492
imp 18192 89
all 18193
imp 18194 89
+ 1619 142
= 18196 629
* 905 1
+ 18198 285
= 18199 629
imp 18200 219
imp 18197 18201
imp 18195 18202
all 18203
= 4466 4504
imp 18205 89
all 18206
imp 18207 89
+ 9780 285
= 18209 800
* 4492 1
+ 18211 17
= 18212 800
imp 18213 219
imp 18210 18214
imp 18208 18215
all 18216
all 18217
= 672 9883
imp 18219 89
all 18220
imp 18221 89
+ 9846 127
= 18223 833
* 4504 1
+ 18225 17
= 18226 833
imp 18227 219
imp 18224 18228
imp 18222 18229
all 18230
all 18231
all 18232
all 7768
spec 691 285 2396
spec 18234 142 18235
spec 18233 17 18236
spec 18218 127 18237
spec 18204 1 18238
spec 18191 5 18239
mp 18180 18240 2396
mp 683 18241 2396
mp 680 18242 2396
mp 123 11642 18243
= 3364 905
imp 18245 89
all 18246
imp 18247 89
= 18171 622
= 18174 622
imp 18250 390
imp 18249 18251
imp 18248 18252
= 4466 4492
imp 18254 89
all 18255
imp 18256 89
+ 1619 285
= 18258 629
+ 18198 142
= 18260 629
imp 18261 219
imp 18259 18262
imp 18257 18263
all 18264
= 4493 4504
imp 18266 89
all 18267
imp 18268 89
+ 9780 622
= 18270 800
imp 18271 18214
imp 18269 18272
all 18273
all 18274
spec 18233 127 18236
spec 18275 17 18276
spec 18265 5 18277
spec 18253 1 18278
mp 677 18279 2396
mp 680 18280 2396
mp 683 18281 2396
mp 219 18244 18282
subst 1387 5 1 18283 4662
subst 1041 1 5 18284 4172
refl 18164
law 18286
subst 18176 5 1 18285 18287
= 1 18185
refl 682
law 18290
subst 18289 682 285 2396 18291
subst 18173 682 18164 18288 18292
subst 18172 285 18164 18293 2396
mp 18165 18170 18294
mp 11037 2396 18295
intro 18296
gen 18297
mp 18163 2396 18298
intro 18299
dne 18300
mp 37 2396 18301
intro 18302
gen 18303
mp 700 2396 18304
intro 18305
dne 18306
intro 18307
mp 708 2396 2396
intro 18309
intro 18310
mp 710 2396 18311
intro 18312
dne 18313
mp 708 18308 18314
intro 18315
mp 413 2396 2396
intro 18317
intro 18318
mp 710 2396 18319
intro 18320
dne 18321
mp 413 18316 18322
intro 18323
mp 711 18324 2396
intro 18325
mp 701 2396 2396
intro 18327
intro 18328
mp 703 2396 18329
intro 18330
dne 18331
mp 701 18326 18332
intro 18333
intro 9556
intro 18335
mp 703 2396 18336
intro 18337
dne 18338
mp 696 18334 18339
intro 18340
mp 704 18341 2396
intro 18342
intro 18343
gen 18344
gen 18345
gen 18346
gen 18347
mp 717 18161 18348
intro 18349
s 18171
+ 18351 1
= 18352 18171
imp 18353 89
all 18354
imp 18355 89
spec 196 679 2396
+ 18185 1
= 18358 18171
imp 18359 89
all 18360
imp 18361 89
= 18352 18185
imp 18363 89
all 18364
imp 18365 89
+ 12058 285
s 18367
+ 18368 1
+ 12679 142
= 18369 18370
imp 18371 89
all 18372
imp 18373 89
+ 18370 1
= 18375 5
imp 18376 89
all 18377
imp 18378 89
= 18369 5
imp 18380 89
all 18381
imp 18382 89
imp 18379 18383
imp 18374 18384
* 4492 142
+ 18386 622
s 18387
+ 18388 1
= 18389 17
imp 18390 89
all 18391
imp 18392 89
= 18389 5
imp 18394 89
all 18395
imp 18396 89
imp 123 18397
imp 18393 18398
all 18399
s 679
spec 140 18401 2396
spec 18400 682 18402
spec 18385 679 18403
+ 11039 673
+ 18405 1
= 18406 18185
imp 18407 89
all 18408
imp 18409 89
= 18352 18405
imp 18411 89
all 18412
imp 18413 89
+ 12058 905
= 18369 18415
imp 18416 89
all 18417
imp 18418 89
+ 18415 1
= 18420 5
imp 18421 89
all 18422
imp 18423 89
imp 18424 18383
imp 18419 18425
+ 678 671
spec 18400 18427 18402
spec 18426 682 18428
+ 11039 671
+ 18430 1
= 18431 18405
imp 18432 89
all 18433
imp 18434 89
= 18352 18430
imp 18436 89
all 18437
imp 18438 89
+ 12058 673
= 18369 18440
imp 18441 89
all 18442
imp 18443 89
+ 18440 1
= 18445 5
imp 18446 89
all 18447
imp 18448 89
imp 18449 18383
imp 18444 18450
+ 678 409
spec 18400 18452 18402
spec 18451 18427 18453
= 18401 18452
= 18351 1
imp 18456 18383
spec 125 18401 2396
spec 18457 18452 18458
= 1 18430
addS 678 127
law 18461
refl 18452
law 18463
subst 18460 18452 18401 18462 18464
mp 18455 18459 18465
mp 18439 18454 18466
= 12667 11039
imp 18468 89
all 18469
imp 18470 89
+ 12058 1
= 18472 12058
imp 18473 89
all 18474
imp 18475 89
+ 12058 5
= 18445 18477
imp 18478 89
all 18479
imp 18480 89
imp 7903 18481
imp 18476 18482
+ 18386 1
= 18484 18386
imp 18485 89
all 18486
imp 18487 89
+ 18386 17
+ 18489 1
+ 18386 5
= 18490 18491
imp 18492 89
all 18493
imp 18494 89
imp 123 18495
imp 18488 18496
all 18497
+ 15129 1
= 18499 127
imp 18500 89
all 18501
imp 18502 89
+ 15129 17
+ 18504 1
= 18505 150
imp 18506 89
all 18507
imp 18508 89
imp 123 18509
imp 18503 18510
all 18511
all 18512
spec 159 678 2396
spec 18513 678 18514
spec 18498 409 18515
spec 18483 671 18516
spec 107 678 2396
mp 18471 18517 18518
mp 677 18519 2396
mp 18435 18467 18520
mp 18414 18429 18521
+ 1465 1
= 18523 18185
imp 18524 89
all 18525
imp 18526 89
= 18406 1465
imp 18528 89
all 18529
imp 18530 89
= 18420 12679
imp 18532 89
all 18533
imp 18534 89
= 12680 5
imp 18536 89
all 18537
imp 18538 89
imp 18539 18424
imp 18535 18540
+ 18386 4492
+ 18542 1
= 18543 17
imp 18544 89
all 18545
imp 18546 89
= 18543 5
imp 18548 89
all 18549
imp 18550 89
imp 123 18551
imp 18547 18552
all 18553
spec 140 18427 2396
spec 18554 681 18555
spec 18541 682 18556
* 673 183
+ 18558 1
= 18559 1465
imp 18560 89
all 18561
imp 18562 89
= 18406 18558
imp 18564 89
all 18565
imp 18566 89
* 905 409
= 18420 18568
imp 18569 89
all 18570
imp 18571 89
+ 18568 1
= 18573 5
imp 18574 89
all 18575
imp 18576 89
imp 18577 18424
imp 18572 18578
* 671 6
spec 18554 18580 18555
spec 18579 681 18581
= 18427 18580
= 18405 1
imp 18584 18424
spec 125 18427 2396
spec 18585 18580 18586
= 1 18558
mulS 671 5
law 18589
refl 18580
law 18591
subst 18588 18580 18427 18590 18592
mp 18583 18587 18593
mp 18567 18582 18594
= 18573 1619
imp 18596 89
all 18597
imp 18598 89
imp 2419 18599
imp 12057 18600
= 4493 4492
imp 18602 89
all 18603
imp 18604 89
= 13713 9780
imp 18606 89
all 18607
imp 18608 89
imp 123 18609
imp 18605 18610
all 18611
= 4505 127
imp 18613 89
all 18614
imp 18615 89
* 4504 17
+ 18617 1
= 18618 163
imp 18619 89
all 18620
imp 18621 89
imp 123 18622
imp 18616 18623
all 18624
all 18625
spec 172 671 2396
spec 18626 671 18627
spec 18612 6 18628
spec 18601 1 18629
mp 12053 18630 12092
mp 201 18631 2396
mp 18563 18595 18632
mp 18531 18557 18633
= 682 682
spec 18525 17 2396
mp 18635 18636 18291
intro 18637
mp 18527 18634 18638
mp 18410 18522 18639
mp 18366 18404 18640
= 682 679
= 18185 1
imp 18643 18379
spec 125 682 2396
spec 18644 679 18645
= 1 18171
refl 679
law 18648
subst 18647 679 285 2396 18649
subst 18643 285 679 18650 2396
mp 18642 18646 18651
mp 18362 18641 18652
mp 18356 18357 18653
intro 18654
mp 201 18655 14103
intro 18656
dne 18657
intro 18658
intro 18659
intro 18660
gen 18661
gen 18662
gen 18663
gen 18664
gen 18665
gen 18666
mp 692 18350 18667
intro 18668
mp 219 14218 11507
imp 1911 136
spec 125 5 2396
spec 18671 1 18672
subst 1041 1 5 2396 4172
mp 119 18673 18674
mp 123 2396 18675
intro 18676
mp 1179 18670 18677
intro 18678
gen 18679
gen 18680
mp 670 18669 18681
intro 18682
+ 5 272
= 18684 142
spec 2172 272 2396
* 5 538
+ 17 18687
= 18688 1
spec 2519 272 2520
subst 18689 273 142 18136 18690
mp 18685 18686 18691
intro 18692
mp 2174 2396 18693
intro 18694
gen 18695
mp 276 18131 18696
intro 18697
dne 18698
intro 18699
gen 18700
gen 18701
gen 18702
gen 18703
mp 667 18683 18704
intro 18705
s 7793
* 18707 1
* 3584 17
s 18709
= 18708 18710
imp 18711 89
all 18712
imp 18713 89
imp 1863 18714
all 18715
imp 18716 89
all 18717
imp 219 478
imp 355 18719
all 18720
* 6 622
s 18722
* 18723 1
* 14733 17
s 18725
= 18724 18726
imp 18727 89
all 18728
imp 18729 89
imp 533 18730
all 18731
imp 18732 89
all 18733
imp 18734 89
imp 18721 18735
imp 470 18736
spec 552 17 2396
spec 18737 5 18738
mp 603 18739 2396
mp 610 18740 2396
= 5 3590
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 3588 18746
imp 18747 89
imp 809 17152
imp 793 18749
all 18750
all 18751
imp 18752 89
imp 18748 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
s 18133
* 537 285
+ 18760 17
* 18759 18761
+ 285 18762
= 18763 572
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
imp 570 18768
imp 18769 89
* 3636 127
s 18771
* 3635 629
+ 18773 142
* 18772 18774
+ 629 18775
= 18776 631
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
imp 628 18781
imp 18782 89
imp 638 18783
imp 621 18784
all 18785
all 18786
imp 18787 89
imp 18770 18788
imp 18789 89
s 428
* 266 142
+ 18792 5
* 18791 18793
+ 142 18794
spec 18756 18795 2396
= 25 537
imp 18797 89
all 18798
imp 18799 89
spec 12772 266 12773
= 143 537
imp 18802 89
all 18803
imp 18804 89
imp 5240 136
imp 7706 18806
spec 4905 127 4906
spec 18807 266 18808
mp 6728 18809 2396
+ 4251 1
= 18811 537
imp 18812 89
all 18813
imp 18814 89
= 143 4251
imp 18816 89
all 18817
imp 18818 89
= 5232 5645
imp 18820 89
all 18821
imp 18822 89
+ 5645 1
= 18824 5
imp 18825 89
all 18826
imp 18827 89
imp 18828 5240
imp 18823 18829
= 4624 17
imp 18831 89
all 18832
imp 18833 89
imp 123 7714
imp 18834 18835
all 18836
spec 140 127 2396
spec 18837 2737 18838
spec 18830 266 18839
= 127 2737
spec 11381 2737 11382
= 1 4251
spec 56 127 2396
refl 2737
law 18845
subst 18843 2737 127 18844 18846
mp 18841 18842 18847
mp 18819 18840 18848
= 18824 678
imp 18850 89
all 18851
imp 18852 89
imp 5240 18853
imp 7666 18854
= 246 673
imp 18856 89
all 18857
imp 18858 89
= 2701 1465
imp 18860 89
all 18861
imp 18862 89
imp 123 18863
imp 18859 18864
all 18865
spec 2771 183 2772
spec 18866 127 18867
spec 18855 127 18868
mp 7662 18869 11724
spec 107 127 2396
mp 13021 18870 18871
mp 18815 18849 18872
mp 18805 18810 18873
mp 18800 18801 18874
mp 570 2396 18875
* 1 18793
+ 18877 142
* 18878 267
+ 18879 5
= 18795 18880
spec 18765 18878 2396
s 580
* 18883 18761
+ 285 18884
* 1 18761
+ 18886 285
* 18887 538
+ 18888 17
= 18885 18889
s 18007
* 3583 622
+ 18892 5
* 18891 18893
+ 622 18894
* 1 18893
+ 18896 622
* 18897 3584
+ 18898 5
= 18895 18899
all 18900
s 18026
* 3635 17
+ 18903 5
* 18902 18904
+ 17 18905
* 1 18904
+ 18907 17
* 18908 3636
+ 18909 5
= 18906 18910
all 18911
all 18912
spec 565 266 2396
spec 18913 142 18914
spec 18901 5 18915
spec 18890 1 18916
mp 18881 18882 18917
intro 18918
mp 18767 18876 18919
intro 18920
mp 18770 2396 18921
= 18073 18775
imp 18923 89
all 18924
imp 18925 89
* 3690 1
= 18927 5
imp 18928 89
all 18929
imp 18930 89
+ 800 5
= 18932 3696
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
imp 3694 18937
imp 18938 89
imp 18931 18939
imp 3703 18940
+ 18892 127
* 18710 18942
= 184 16743
imp 18944 89
all 18945
imp 18946 89
+ 16748 17
= 833 18948
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
imp 18947 18953
imp 18954 89
* 16743 1
= 18956 5
imp 18957 89
all 18958
imp 18959 89
+ 833 5
= 18961 18948
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
imp 18947 18966
imp 18967 89
imp 18960 18968
imp 18955 18969
all 18970
= 184 17269
imp 18972 89
all 18973
imp 18974 89
+ 17274 17
= 7552 18976
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 18975 18981
imp 18982 89
* 17269 1
= 18984 5
imp 18985 89
all 18986
imp 18987 89
+ 7552 5
= 18989 18976
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
imp 18975 18994
imp 18995 89
imp 18988 18996
imp 18983 18997
all 18998
all 18999
= 7769 572
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
imp 570 19005
imp 19006 89
+ 7769 5
= 19008 572
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
imp 570 19013
imp 19014 89
imp 584 19015
imp 19007 19016
all 19017
all 19018
all 19019
spec 598 622 2396
spec 19020 285 19021
spec 19000 5 19022
spec 18971 1 19023
spec 18941 18943 19024
mp 638 19025 2396
= 18073 18772
imp 19027 89
all 19028
imp 19029 89
* 905 629
s 19031
* 19032 142
s 19033
= 18927 19034
imp 19035 89
all 19036
imp 19037 89
* 19034 5
= 18927 19039
imp 19040 89
all 19041
imp 19042 89
imp 19038 19043
= 18956 17
imp 19045 89
all 19046
imp 19047 89
= 18956 69
imp 19049 89
all 19050
imp 19051 89
imp 19048 19052
all 19053
spec 375 18707 2396
spec 19054 18710 19055
spec 19044 18942 19056
* 6 629
s 19058
* 19059 1
= 19060 19034
imp 19061 89
all 19062
imp 19063 89
imp 7274 19064
spec 19065 5 2396
mp 621 19066 2396
mp 19030 19057 19067
mp 18926 19026 19068
intro 19069
intro 19070
gen 19071
gen 19072
mp 18787 18922 19073
intro 19074
mp 18790 18796 19075
intro 19076
mp 18758 2396 19077
intro 19078
gen 19079
mp 18718 18741 19080
intro 19081
dne 19082
intro 19083
intro 19084
intro 19085
gen 19086
gen 19087
gen 19088
gen 19089
mp 662 18706 19090
intro 19091
mp 570 2396 2396
intro 19093
intro 19094
mp 578 2396 19095
intro 19096
dne 19097
mp 570 2396 19098
mp 576 2396 2396
intro 19100
intro 19101
mp 578 2396 19102
intro 19103
dne 19104
+ 622 17
= 19106 3590
imp 19107 89
all 19108
imp 19109 89
= 18007 17
imp 19111 89
all 19112
+ 3641 142
= 9945 19114
imp 19115 89
all 19116
imp 19117 89
* 8 3584
+ 19119 127
= 19106 19120
spec 19116 8 2396
* 18 3636
+ 19123 142
= 5126 19124
* 5 3584
+ 19126 127
refl 622
law 19128
subst 5153 622 19127 2396 19129
* 17 3636
+ 19131 142
+ 19132 1
= 19133 19124
* 3636 5
= 1 19135
refl 18007
law 19137
subst 19136 18007 17 2396 19138
subst 1690 17 18007 19139 4464
+ 19132 19135
= 19141 1
* 1 6281
* 5 6281
* 5 285
+ 19145 127
+ 19144 19146
+ 5 19147
+ 5663 19148
+ 19143 19149
+ 1 19150
= 1 19124
= 19124 1
+ 19144 19145
+ 5 19154
+ 5663 19155
+ 19143 19156
+ 1 19157
+ 19158 127
* 5 6355
* 17 6355
+ 19161 8488
+ 17 19162
+ 8628 19163
+ 19160 19164
+ 5 19165
+ 19166 142
= 19167 1
+ 19157 127
+ 1 19169
+ 19165 142
+ 5 19171
= 19172 8
= 19171 1
+ 19156 127
+ 19143 19175
+ 19164 142
+ 19160 19177
+ 19160 1
= 19178 19179
= 19177 1
+ 19155 127
+ 5663 19182
+ 19163 142
+ 8628 19184
+ 8628 1
= 19185 19186
= 19184 1
+ 19154 127
+ 5 19189
+ 19162 142
+ 17 19191
= 19192 25
+ 19162 1
+ 8488 1
+ 19161 19195
= 19194 19196
* 622 629
* 127 19198
+ 19199 5
+ 19200 1
+ 19199 8
= 19201 19202
all 19203
spec 23 19144 2396
spec 19204 19145 19205
spec 19197 127 19206
refl 19190
law 19208
subst 19193 19189 19147 19207 19209
+ 19163 1
+ 17 19194
= 19211 19212
spec 10523 19154 10524
spec 19213 127 19214
subst 19188 19190 19148 19210 19215
refl 19183
law 19217
subst 19187 19182 19148 19216 19218
+ 19164 1
+ 8628 19211
= 19220 19221
+ 8630 5
+ 19223 1
+ 8630 8
= 19224 19225
all 19226
spec 23 5663 2396
spec 19227 19155 19228
spec 19222 127 19229
subst 19181 19183 19149 19219 19230
refl 19176
law 19232
subst 19180 19175 19149 19231 19233
+ 19165 1
+ 19160 19220
= 19235 19236
* 17 19198
+ 19238 5
+ 19239 1
+ 19238 8
= 19240 19241
all 19242
spec 23 19143 2396
spec 19243 19156 19244
spec 19237 127 19245
subst 19174 19176 19150 19234 19246
refl 19170
law 19248
subst 19173 19169 19150 19247 19249
+ 19166 1
+ 5 19235
= 19251 19252
spec 23 1 2396
spec 22 19157 19254
spec 19253 127 19255
subst 19168 19170 19151 19250 19256
= 19124 7834
= 19123 1
+ 6281 285
+ 51 19260
* 13 19261
+ 6355 622
+ 51 19263
* 293 19264
= 19265 1
+ 19143 5663
+ 1 19267
+ 19268 19155
+ 19160 8628
+ 5 19270
+ 19271 19163
= 19272 1
+ 19267 19155
+ 1 19274
+ 19270 19163
+ 5 19276
= 19277 8
+ 19270 1
+ 19160 19186
= 19279 19280
spec 19243 5663 19244
spec 19281 19155 19282
refl 19275
law 19284
subst 19278 19274 19157 19283 19285
+ 19271 1
+ 5 19279
= 19287 19288
spec 22 19267 19254
spec 19289 19155 19290
subst 19273 19275 19158 19286 19291
* 1 19261
* 5 19261
+ 19293 19294
* 5 19264
* 17 19264
+ 19296 19297
= 19298 1
+ 19268 19294
+ 19271 19297
= 19301 19287
= 19297 1
* 5 19260
+ 10715 19304
* 17 19263
+ 6052 19306
= 19307 1
+ 5 19304
+ 17 19306
= 19310 25
+ 6355 1
* 17 19312
+ 19161 70
= 19313 19314
* 127 8
+ 163 364
= 19316 19317
all 19318
spec 74 5 2396
spec 19319 6281 19320
spec 19315 285 19321
refl 19309
law 19323
subst 19311 19304 19154 19322 19324
+ 1 19306
= 19307 19326
refl 19305
law 19328
subst 19327 10715 5 12843 19329
subst 19308 19309 19155 19325 19330
* 17 246
+ 6052 70
= 19332 19333
spec 19319 51 19320
spec 19334 19260 19335
subst 19303 19305 19155 19331 19336
refl 19300
law 19338
subst 19302 19294 19155 19337 19339
+ 1 19297
= 19298 19341
= 19296 1
* 1 19260
+ 52 19344
* 5 19263
+ 10715 19346
= 19347 1
+ 1 19344
+ 5 19346
= 19350 8
* 5 19312
+ 19160 59
= 19352 19353
spec 73 6281 10725
spec 19354 285 19355
refl 19349
law 19357
subst 19351 19344 19267 19356 19358
+ 1 19346
= 19347 19360
refl 19345
law 19362
subst 19361 52 1 10733 19363
subst 19348 19349 19268 19359 19364
spec 10740 19260 10741
subst 19343 19345 19268 19365 19366
refl 19295
law 19368
subst 19342 19293 19268 19367 19369
subst 19299 19300 19269 19340 19370
* 293 1
+ 59 70
= 19372 19373
spec 80 1 2396
spec 79 5 19375
spec 19374 19261 19376
subst 19266 19295 19269 19371 19377
subst 19266 19269 19158 19292 19378
* 13 3584
* 293 3636
= 19381 19372
= 3636 1
+ 19260 51
+ 19263 51
= 19385 1
+ 6281 4771
+ 6355 246
+ 51 19312
= 19388 19389
+ 19198 8
+ 19198 1
+ 5 19392
= 19391 19393
all 19394
spec 34 6281 2396
spec 19395 51 19396
spec 19390 285 19397
+ 6281 4785
+ 6355 4787
= 19400 19312
refl 19399
law 19402
subst 19401 4785 4771 4793 19403
+ 19263 1
+ 6355 4624
= 19405 19406
+ 19198 5
+ 19408 1
= 19409 19391
all 19410
spec 23 6281 2396
spec 19411 285 19412
spec 19407 51 19413
subst 19386 19399 19387 19404 19414
subst 19386 19387 19261 19398 19415
s 19260
= 1 19385
+ 19260 0
s 19419
+ 19263 0
s 19421
= 19422 208
add0 19260
law 19424
refl 19420
law 19426
subst 19423 19419 19260 19425 19427
addS 19260 0
law 19429
subst 19386 19420 19417 19428 19430
refl 19384
law 19432
subst 19418 19384 19417 19431 19433
= 3636 208
= 3635 1
* 10653 285
* 4771 622
= 19438 1
+ 285 6281
spec 4791 6281 4792
+ 5645 6281
* 51 622
+ 19443 6355
+ 1 6355
= 19444 19445
spec 56 285 2396
refl 19442
law 19448
subst 19446 5645 285 19447 19449
* 4771 1
+ 55 1768
= 19451 19452
spec 2823 142 2824
spec 19453 285 19454
subst 19439 19442 19440 19450 19455
subst 19439 19440 19260 19441 19456
= 3635 8514
= 673 1
= 1 4785
= 4785 1
= 10246 208
add0 142
law 19463
refl 13658
law 19465
subst 19462 13657 142 19464 19466
addS 142 0
law 19468
subst 19461 13658 671 19467 19469
refl 10512
law 19471
subst 19460 10512 671 19470 19472
subst 19459 10512 10653 10667 19473
refl 3583
law 19475
subst 19458 671 10653 19474 19476
subst 19436 19437 19260 19457 19477
refl 3584
law 19479
subst 19435 3583 19260 19478 19480
subst 19383 19417 19384 19434 19481
subst 19383 19384 19261 19416 19482
refl 19380
law 19484
subst 19382 3584 19261 19483 19485
= 19123 3641
refl 19119
law 19488
subst 19487 8 13 9354 19489
subst 19259 19380 19262 19486 19490
subst 19259 19262 19158 19379 19491
refl 19120
law 19493
subst 19258 19119 19158 19492 19494
subst 19153 19159 19151 19257 19495
subst 19152 19120 19151 19496 19494
+ 19148 19268
+ 8488 142
+ 19161 19499
+ 17 19500
+ 19501 19271
= 19502 1
+ 5663 19147
+ 19143 19504
+ 1 19505
+ 5 19506
+ 8628 19500
+ 19160 19508
+ 5 19509
+ 17 19510
= 19511 1
+ 5 19505
+ 1 19513
+ 17 19509
+ 5 19515
= 19516 8
= 19515 1
+ 5 19504
+ 19143 19519
+ 17 19508
+ 19160 19521
= 19522 19179
+ 17 19186
+ 8628 25
= 19524 19525
spec 2531 5663 2532
spec 19526 19147 19527
refl 19520
law 19529
subst 19523 19519 19149 19528 19530
+ 17 19179
+ 19160 25
= 19532 19533
spec 2531 19143 2532
spec 19534 19504 19535
subst 19518 19520 19150 19531 19536
refl 19514
law 19538
subst 19517 19513 19150 19537 19539
spec 2531 1 2532
spec 32 19505 19541
subst 19512 19514 19151 19540 19542
+ 19147 19268
+ 5 19544
+ 19500 19271
+ 17 19546
= 19547 25
= 19546 1
+ 5663 19146
+ 19143 19550
+ 1 19551
+ 19144 19552
+ 8628 19499
+ 19160 19554
+ 5 19555
+ 19161 19556
= 19557 1
+ 19144 19551
+ 1 19559
+ 19161 19555
+ 5 19561
= 19562 8
= 19561 1
+ 19144 19550
+ 19143 19565
+ 19161 19554
+ 19160 19567
= 19568 19179
+ 19161 19186
+ 19161 1
+ 8628 19571
= 19570 19572
+ 19199 1
+ 5 19574
= 19202 19575
all 19576
spec 34 19144 2396
spec 19577 5663 19578
spec 19573 19146 19579
refl 19566
law 19581
subst 19569 19565 19504 19580 19582
+ 19161 19179
+ 19160 19571
= 19584 19585
spec 19577 19143 19578
spec 19586 19550 19587
subst 19564 19566 19505 19583 19588
refl 19560
law 19590
subst 19563 19559 19505 19589 19591
+ 19161 8
+ 5 19571
= 19593 19594
spec 19577 1 19578
spec 19595 19551 19596
subst 19558 19560 19506 19592 19597
+ 19146 19268
+ 19144 19599
+ 19499 19271
+ 19161 19601
= 19602 19571
= 19601 1
+ 5663 127
+ 19143 19605
+ 1 19606
+ 19145 19607
+ 8628 142
+ 19160 19609
+ 5 19610
+ 8488 19611
= 19612 1
+ 19145 19606
+ 1 19614
+ 8488 19610
+ 5 19616
= 19617 8
= 19616 1
+ 19145 19605
+ 19143 19620
+ 8488 19609
+ 19160 19622
= 19623 19179
+ 8488 19186
+ 8628 19195
= 19625 19626
+ 8557 8
+ 8557 1
+ 5 19629
= 19628 19630
all 19631
spec 34 19145 2396
spec 19632 5663 19633
spec 19627 127 19634
refl 19621
law 19636
subst 19624 19620 19550 19635 19637
+ 8488 19179
+ 19160 19195
= 19639 19640
spec 19632 19143 19633
spec 19641 19605 19642
subst 19619 19621 19551 19638 19643
refl 19615
law 19645
subst 19618 19614 19551 19644 19646
+ 8488 8
+ 5 19195
= 19648 19649
spec 19632 1 19633
spec 19650 19606 19651
subst 19613 19615 19552 19647 19652
+ 127 19268
+ 19145 19654
+ 142 19271
+ 8488 19656
= 19657 19195
= 19656 1
+ 127 19267
+ 1 19660
+ 142 19270
+ 5 19662
= 19663 8
= 19662 1
+ 127 5663
+ 19143 19666
+ 142 8628
+ 19160 19668
= 19669 19179
spec 8496 5663 8497
refl 19667
law 19672
subst 19670 19666 19605 19671 19673
+ 142 19179
+ 19160 143
= 19675 19676
spec 10569 19143 10570
spec 19677 5663 19678
subst 19665 19667 19606 19674 19679
refl 19661
law 19681
subst 19664 19660 19606 19680 19682
spec 10569 1 10570
spec 10660 19267 19684
subst 19659 19661 19607 19683 19685
refl 19655
law 19687
subst 19658 19654 19607 19686 19688
+ 19499 1
+ 8488 143
= 19690 19691
+ 8557 5
+ 19693 1
= 19694 19628
all 19695
spec 23 19145 2396
spec 19696 127 19697
spec 19692 19268 19698
subst 19604 19655 19608 19689 19699
subst 19604 19608 19552 19653 19700
refl 19600
law 19702
subst 19603 19599 19552 19701 19703
+ 19500 1
+ 19161 19690
= 19705 19706
spec 19204 19146 19205
spec 19707 19268 19708
subst 19549 19600 19553 19704 19709
subst 19549 19553 19506 19598 19710
refl 19545
law 19712
subst 19548 19544 19506 19711 19713
+ 19501 1
+ 17 19705
= 19715 19716
spec 10523 19147 10524
spec 19717 19268 19718
subst 19503 19545 19507 19714 19719
subst 19503 19507 19151 19543 19720
+ 19148 18007
+ 19501 19135
= 19723 19715
= 19135 1
* 19261 1
* 19264 5
= 19727 1
* 19260 1
+ 55 19729
* 19263 5
+ 247 19731
= 19732 1
+ 1 19729
+ 5 19731
= 19735 8
= 19731 1
+ 6563 1768
* 6355 5
+ 19739 5626
= 19740 1
+ 19143 1768
+ 19160 5626
= 19743 19179
= 5627 8514
spec 66 285 2396
spec 19745 1 19746
refl 19742
law 19748
subst 19744 1768 5663 19747 19749
= 19740 11527
= 19739 1
* 142 5663
* 285 8628
= 19754 1
* 5689 285
* 19145 1
* 5 1768
= 19757 19758
spec 85 142 6633
spec 19759 285 19760
* 1801 285
* 1766 622
= 19763 8514
refl 19762
law 19765
subst 19764 1801 5689 10613 19766
= 1 19763
spec 14160 1 14161
spec 6548 285 19769
subst 19768 19762 19753 19770 19766
subst 19755 19762 19756 19767 19771
subst 19755 19756 19143 19761 19772
* 285 5626
= 19774 1768
refl 6564
law 19776
subst 19775 1768 5663 19747 19777
* 6355 1
* 285 5627
= 19779 19780
spec 14160 285 14161
spec 19781 1 19782
subst 19752 6564 19753 19778 19783
subst 19752 19753 19143 19773 19784
refl 19738
law 19786
subst 19751 6563 19143 19785 19787
subst 19741 19742 19267 19750 19788
* 19263 1
+ 19779 5627
= 19790 19791
* 19408 1
* 19198 1
+ 19794 59
= 19793 19795
all 19796
spec 80 6281 2396
spec 19797 285 19798
spec 19792 1 19799
subst 19737 19738 19267 19789 19800
refl 19734
law 19802
subst 19736 19729 19267 19801 19803
+ 1 19731
= 19732 19805
refl 19730
law 19807
subst 19806 55 1 2715 19808
subst 19733 19734 19268 19804 19809
* 19264 1
+ 55 19790
= 19811 19812
spec 2823 19260 2824
spec 19813 1 19814
subst 19728 19730 19268 19810 19815
= 19135 64
subst 19817 3584 19261 19483 19138
subst 19725 19726 19268 19816 19818
refl 19722
law 19820
subst 19724 18007 19268 19819 19821
+ 1 19135
= 19141 19823
= 19132 1
= 19132 7834
= 19131 1
= 19131 70
refl 19126
law 19829
subst 19828 3584 19261 19483 19830
subst 19827 19294 19155 19337 19831
refl 19127
law 19833
subst 19826 19126 19155 19832 19834
subst 19825 19182 19148 19216 19835
+ 19127 18007
refl 19837
law 19838
subst 19824 19127 19148 19836 19839
subst 19142 19722 19498 19822 19840
subst 19142 19498 19151 19721 19841
subst 19142 19151 19120 19497 19842
subst 19134 18007 17 19140 19843
subst 19125 19127 622 19130 19844
mp 19121 19122 19845
intro 19846
mp 19118 2396 19847
intro 19848
gen 19849
mp 19113 2396 19850
intro 19851
dne 19852
mp 19110 2396 19853
intro 19854
gen 19855
mp 575 19105 19856
intro 19857
dne 19858
mp 589 19099 19859
intro 19860
intro 19861
intro 19862
gen 19863
gen 19864
gen 19865
gen 19866
gen 19867
mp 599 19092 19868
intro 19869
* 776 1896
+ 127 19871
= 19872 1
* 1 5676
* 17 12857
* 1 19875
+ 17 2036
+ 5 19877
+ 19876 19878
+ 6616 19879
+ 19874 19880
+ 64 19881
* 5 1896
+ 19883 127
* 19884 671
+ 19885 17
= 1 19886
= 19886 1
+ 19876 19877
+ 6616 19889
+ 19874 19890
+ 64 19891
+ 19892 5
* 5 2031
* 127 12905
* 5 19895
+ 127 5871
+ 19896 19897
+ 6521 19898
+ 19894 19899
+ 5863 19900
+ 19901 17
= 19902 1
+ 19891 5
+ 64 19904
+ 19900 17
+ 5863 19906
+ 5863 1
= 19907 19908
= 19906 1
+ 19890 5
+ 19874 19911
+ 19899 17
+ 19894 19913
+ 19894 1
= 19914 19915
= 19913 1
+ 19889 5
+ 6616 19918
+ 19898 17
+ 6521 19920
+ 6521 1
= 19921 19922
= 19920 1
+ 19877 5
+ 19876 19925
+ 19897 17
+ 19896 19927
+ 19896 1
= 19928 19929
= 19927 1
+ 5 2036
+ 17 19932
+ 127 25
+ 17 128
= 19934 19935
spec 10661 5 10662
spec 19936 2036 19937
+ 2036 5
+ 17 19939
+ 5871 17
+ 127 19941
= 19942 128
+ 5871 1
+ 1 5871
= 19944 19945
spec 15 2036 2396
spec 19946 5 19947
refl 19940
law 19949
subst 19943 19939 19932 19948 19950
+ 19897 1
+ 127 19944
= 19952 19953
spec 10676 2036 10677
spec 19954 5 19955
subst 19931 19940 19933 19951 19956
subst 19931 19933 19878 19938 19957
refl 19926
law 19959
subst 19930 19925 19878 19958 19960
+ 19898 1
+ 19896 19952
= 19962 19963
* 142 13002
* 17 19965
+ 19966 5
+ 19967 1
+ 19966 8
= 19968 19969
all 19970
spec 23 19876 2396
spec 19971 19877 19972
spec 19964 5 19973
subst 19924 19926 19879 19961 19974
refl 19919
law 19976
subst 19923 19918 19879 19975 19977
+ 19899 1
+ 6521 19962
= 19979 19980
* 17 6281
+ 19982 5
+ 19983 1
+ 19982 8
= 19984 19985
all 19986
spec 23 6616 2396
spec 19987 19889 19988
spec 19981 5 19989
subst 19917 19919 19880 19978 19990
refl 19912
law 19992
subst 19916 19911 19880 19991 19993
+ 19900 1
+ 19894 19979
= 19995 19996
* 17 5741
+ 19998 5
+ 19999 1
+ 19998 8
= 20000 20001
all 20002
spec 23 19874 2396
spec 20003 19890 20004
spec 19997 5 20005
subst 19910 19912 19881 19994 20006
refl 19905
law 20008
subst 19909 19904 19881 20007 20009
+ 19901 1
+ 5863 19995
= 20011 20012
+ 19939 1
+ 2036 8
= 20014 20015
all 20016
spec 23 64 2396
spec 20017 19891 20018
spec 20013 5 20019
subst 19903 19905 19882 20010 20020
= 19886 42
= 19885 1
+ 6616 17
+ 64 20024
* 20025 10507
+ 6521 127
+ 5863 20027
* 20028 10653
= 20029 1
+ 64 19874
+ 20031 19890
+ 5863 19894
+ 20033 1
+ 5863 19915
= 20034 20035
spec 20017 19874 20018
spec 20036 19890 20037
* 64 10507
* 20024 10507
+ 20039 20040
* 5863 10653
* 20027 10653
+ 20042 20043
= 20044 1
+ 20031 20040
+ 20033 20043
= 20047 20034
= 20043 1
+ 6616 19876
+ 20050 19877
+ 6521 19896
+ 20052 1
+ 6521 19929
= 20053 20054
spec 19987 19876 19988
spec 20055 19877 20056
* 6616 10507
* 17 10507
+ 20058 20059
* 6521 10653
* 127 10653
+ 20061 20062
= 20063 1
+ 20050 20059
+ 20052 20062
= 20066 20053
= 20062 1
+ 6052 2036
* 127 51
+ 20070 5871
= 20071 19945
refl 20069
law 20073
subst 20072 6052 17 6053 20074
* 127 246
+ 20070 364
= 20076 20077
* 142 8
+ 1799 1801
= 20079 20080
all 20081
spec 74 17 2396
spec 20082 51 20083
spec 20078 127 20084
subst 20068 20069 19877 20075 20085
refl 20065
law 20087
subst 20067 20059 19877 20086 20088
+ 1 20062
= 20063 20090
= 20061 1
* 6616 51
* 6616 127
+ 20093 20094
* 6521 51
* 6521 142
+ 20096 20097
= 20098 1
+ 6616 20094
+ 6521 20097
= 20101 19922
= 20097 1
* 2036 127
* 1 20104
* 5871 142
* 5 20106
= 20107 59
spec 6683 127 6684
refl 20105
law 20110
subst 20108 20104 19875 20109 20111
* 6521 1
* 5 5936
= 20113 20114
spec 85 2036 6633
spec 20115 127 20116
subst 20103 20105 19876 20112 20117
refl 20100
law 20119
subst 20102 20094 19876 20118 20120
+ 1 20097
= 20098 20122
spec 53 6616 2396
refl 20095
law 20125
subst 20123 20093 6616 20124 20126
subst 20099 20100 20050 20121 20127
* 6521 246
+ 20096 20113
= 20129 20130
* 19982 8
* 19982 5
* 19982 1
+ 20133 20134
= 20132 20135
all 20136
spec 74 6616 2396
spec 20137 51 20138
spec 20131 127 20139
subst 20092 20095 20050 20128 20140
refl 20060
law 20142
subst 20091 20058 20050 20141 20143
subst 20064 20065 20051 20089 20144
* 20027 1
+ 20113 364
= 20146 20147
* 19983 1
+ 20134 59
= 20149 20150
all 20151
spec 80 6616 2396
spec 20152 17 20153
spec 20148 10507 20154
subst 20049 20060 20051 20145 20155
subst 20049 20051 19890 20057 20156
refl 20046
law 20158
subst 20048 20040 19890 20157 20159
+ 1 20043
= 20044 20161
= 20042 1
* 64 51
* 64 127
+ 20164 20165
* 5863 142
+ 5912 20167
= 20168 1
+ 64 20165
+ 5863 20167
= 20171 19908
* 5863 1
* 5 70
= 20173 20174
spec 85 5 6633
spec 20175 127 20176
refl 20170
law 20178
subst 20172 20165 19874 20177 20179
+ 1 20167
= 20168 20181
spec 53 64 2396
refl 20166
law 20184
subst 20182 20164 64 20183 20185
subst 20169 20170 20031 20180 20186
* 5863 246
+ 5912 20173
= 20188 20189
* 2036 8
* 2036 5
+ 20192 5880
= 20191 20193
all 20194
spec 74 64 2396
spec 20195 51 20196
spec 20190 127 20197
subst 20163 20166 20031 20187 20198
refl 20041
law 20200
subst 20162 20039 20031 20199 20201
subst 20045 20046 20032 20160 20202
* 20028 1
+ 20173 20146
= 20204 20205
* 19939 1
+ 5880 59
= 20207 20208
all 20209
spec 80 64 2396
spec 20210 20024 20211
spec 20206 10507 20212
subst 20030 20041 20032 20203 20213
subst 20030 20032 19892 20038 20214
* 20025 409
* 20028 671
= 20217 20204
refl 20216
law 20219
subst 20218 409 10507 13669 20220
* 1 671
= 19885 20222
= 19884 1
+ 64 6616
+ 20225 17
+ 5863 6521
+ 20227 1
+ 5863 19922
= 20228 20229
spec 20017 6616 20018
spec 20230 17 20231
= 19884 5126
= 19883 1
* 1 19932
* 5 25
+ 5863 59
= 20236 20237
spec 73 5 10725
spec 20238 2036 20239
= 19883 59
= 1896 1
= 1896 42
refl 555
law 20244
subst 20243 459 2036 6625 20245
subst 20242 19939 19932 19948 20246
refl 558
law 20248
subst 20241 555 19932 20247 20249
subst 20234 20235 20225 20240 20250
refl 559
law 20252
subst 20233 558 20225 20251 20253
subst 20224 20226 20025 20232 20254
refl 560
law 20256
subst 20223 559 20025 20255 20257
subst 20023 20216 20026 20221 20258
subst 20023 20026 19892 20215 20259
refl 561
law 20261
subst 20022 560 19892 20260 20262
subst 19888 19893 19882 20021 20263
subst 19887 561 19882 20264 20262
+ 19876 19932
+ 6616 20266
+ 19874 20267
+ 64 20268
+ 17 20269
+ 17 5871
+ 19896 20271
+ 6521 20272
+ 19894 20273
+ 5863 20274
+ 127 20275
= 20276 1
+ 17 20268
+ 64 20278
+ 127 20274
+ 5863 20280
= 20281 19908
= 20280 1
+ 17 20267
+ 19874 20284
+ 127 20273
+ 19894 20286
= 20287 19915
= 20286 1
+ 17 20266
+ 6616 20290
+ 127 20272
+ 6521 20292
= 20293 19922
= 20292 1
+ 19876 19933
+ 127 20271
+ 19896 20297
= 20298 19929
refl 20296
law 20300
subst 20299 19933 19878 19938 20301
+ 127 19929
+ 19896 128
= 20303 20304
spec 10661 19876 10662
spec 20305 19932 20306
subst 20295 20296 19879 20302 20307
refl 20291
law 20309
subst 20294 20290 19879 20308 20310
+ 127 19922
+ 6521 128
= 20312 20313
spec 10661 6616 10662
spec 20314 20266 20315
subst 20289 20291 19880 20311 20316
refl 20285
law 20318
subst 20288 20284 19880 20317 20319
+ 127 19915
+ 19894 128
= 20321 20322
spec 10661 19874 10662
spec 20323 20267 20324
subst 20283 20285 19881 20320 20325
refl 20279
law 20327
subst 20282 20278 19881 20326 20328
+ 127 19908
+ 5863 128
= 20330 20331
spec 10661 64 10662
spec 20332 20268 20333
subst 20277 20279 19882 20329 20334
= 19872 128
= 19871 1
+ 1 5887
+ 51 20338
* 20339 19932
+ 5 6239
+ 51 20341
* 20342 20271
= 20343 1
+ 19874 20050
+ 64 20345
+ 19932 20346
+ 19894 20052
+ 5863 20348
+ 20271 20349
= 20350 1
+ 19876 2036
+ 6616 20352
+ 19874 20353
+ 64 20354
+ 5 20355
+ 19896 5871
+ 6521 20357
+ 19894 20358
+ 5863 20359
+ 17 20360
= 20361 1
+ 5 20354
+ 64 20363
+ 17 20359
+ 5863 20365
= 20366 19908
= 20365 1
+ 5 20353
+ 19874 20369
+ 17 20358
+ 19894 20371
= 20372 19915
= 20371 1
+ 5 20352
+ 6616 20375
+ 17 20357
+ 6521 20377
= 20378 19922
+ 17 19929
+ 19896 25
= 20380 20381
spec 2531 19876 2532
spec 20382 2036 20383
refl 20376
law 20385
subst 20379 20375 20266 20384 20386
+ 17 19922
+ 6521 25
= 20388 20389
spec 2531 6616 2532
spec 20390 20352 20391
subst 20374 20376 20267 20387 20392
refl 20370
law 20394
subst 20373 20369 20267 20393 20395
+ 17 19915
+ 19894 25
= 20397 20398
spec 2531 19874 2532
spec 20399 20353 20400
subst 20368 20370 20268 20396 20401
refl 20364
law 20403
subst 20367 20363 20268 20402 20404
+ 17 19908
+ 5863 25
= 20406 20407
spec 2531 64 2532
spec 20408 20354 20409
subst 20362 20364 20269 20405 20410
+ 2036 20346
+ 5 20412
+ 5871 20349
+ 17 20414
= 20415 25
= 20414 1
+ 2036 20345
+ 64 20418
+ 5871 20348
+ 5863 20420
= 20421 19908
= 20420 1
+ 2036 20050
+ 19874 20424
+ 5871 20052
+ 19894 20426
= 20427 19915
= 20426 1
+ 2036 19876
+ 6616 20430
+ 5871 19896
+ 6521 20432
= 20433 19922
spec 19946 19876 19947
refl 20431
law 20436
subst 20434 20430 20352 20435 20437
+ 5871 19922
+ 6521 19944
= 20439 20440
+ 6281 8
+ 6281 1
+ 5 20443
= 20442 20444
all 20445
spec 34 2036 2396
spec 20446 6616 20447
spec 20441 19876 20448
subst 20429 20431 20353 20438 20449
refl 20425
law 20451
subst 20428 20424 20353 20450 20452
+ 5871 19915
+ 19894 19944
= 20454 20455
spec 20446 19874 20447
spec 20456 20050 20457
subst 20423 20425 20354 20453 20458
refl 20419
law 20460
subst 20422 20418 20354 20459 20461
+ 5871 19908
+ 5863 19944
= 20463 20464
spec 20446 64 20447
spec 20465 20345 20466
subst 20417 20419 20355 20462 20467
refl 20413
law 20469
subst 20416 20412 20355 20468 20470
+ 20271 1
+ 17 19944
= 20472 20473
spec 10523 2036 10524
spec 20474 20346 20475
subst 20351 20413 20356 20471 20476
subst 20351 20356 20269 20411 20477
* 51 19932
* 20338 19932
+ 20479 20480
* 51 20271
* 20341 20271
+ 20482 20483
= 20484 1
+ 19932 20480
+ 20271 20483
= 20487 20472
= 20483 1
+ 19874 19876
+ 20225 20490
+ 19894 19896
+ 20227 20492
= 20493 1
+ 6616 20490
+ 64 20495
+ 6521 20492
+ 5863 20497
= 20498 19908
+ 6521 19915
+ 19894 19922
= 20500 20501
+ 19982 1
+ 5 20503
= 19985 20504
all 20505
spec 34 6616 2396
spec 20506 19874 20507
spec 20502 19876 20508
refl 20496
law 20510
subst 20499 20495 20345 20509 20511
spec 20230 20490 20231
subst 20494 20496 20346 20512 20513
* 5887 19932
+ 20235 20515
* 5 20271
* 6239 20271
+ 20517 20518
= 20519 1
+ 20225 20515
+ 20227 20518
= 20522 20228
= 20518 1
* 5887 5
* 5887 2036
+ 20525 20526
* 6239 17
* 6239 5871
+ 20528 20529
= 20530 1
+ 19874 20526
+ 19894 20529
= 20533 19915
= 20529 1
* 127 2036
* 1 20536
* 142 5871
* 5 20538
= 20539 59
= 20538 1
* 459 127
* 1895 142
= 20543 5689
refl 20542
law 20545
subst 20544 459 2036 6625 20546
= 1 20543
* 142 364
= 6603 20549
spec 6549 17 6550
spec 20550 127 20551
subst 20548 20542 20536 20552 20546
subst 20541 20542 20104 20547 20553
subst 20541 20104 19875 20109 20554
refl 20537
law 20556
subst 20540 20536 19875 20555 20557
spec 6632 2036 6634
subst 20535 20537 19876 20558 20559
refl 20532
law 20561
subst 20534 20526 19876 20560 20562
+ 1 20529
= 20530 20564
= 20528 1
* 1 163
* 5 161
= 20568 59
refl 20567
law 20570
subst 20569 163 5676 5692 20571
spec 6632 5 6634
subst 20566 20567 19874 20572 20573
refl 20527
law 20575
subst 20565 20525 19874 20574 20576
subst 20531 20532 20490 20563 20577
* 6239 25
+ 20528 6630
= 20579 20580
* 2026 8
* 2026 5
* 2026 1
+ 20583 20584
= 20582 20585
all 20586
spec 74 5887 2396
spec 20587 5 20588
spec 20581 2036 20589
subst 20524 20527 20490 20578 20590
refl 20521
law 20592
subst 20523 20515 20490 20591 20593
+ 1 20518
= 20519 20595
refl 20516
law 20597
subst 20596 20235 20225 20240 20598
subst 20520 20521 20491 20594 20599
* 20341 1
+ 59 6630
= 20601 20602
spec 79 5887 19375
spec 20603 19932 20604
subst 20489 20516 20491 20600 20605
subst 20489 20491 20346 20514 20606
refl 20486
law 20608
subst 20488 20480 20346 20607 20609
+ 1 20483
= 20484 20611
= 20482 1
* 51 2036
+ 247 20614
* 51 5871
+ 2696 20616
= 20617 1
+ 5 20614
+ 17 20616
= 20620 25
spec 56 2036 2396
refl 20619
law 20623
subst 20621 20614 2036 20622 20624
+ 1 20616
= 20617 20626
refl 20615
law 20628
subst 20627 247 5 3275 20629
subst 20618 20619 19932 20625 20630
* 51 25
+ 2696 55
= 20632 20633
spec 12491 5 12492
spec 20634 2036 20635
subst 20613 20615 19932 20631 20636
refl 20481
law 20638
subst 20612 20479 19932 20637 20639
subst 20485 20486 20347 20610 20640
* 20342 1
+ 55 20601
= 20642 20643
spec 2823 20338 2824
spec 20644 19932 20645
subst 20344 20481 20347 20641 20646
subst 20344 20347 20269 20478 20647
* 20339 555
* 20342 1896
= 20650 20642
refl 20649
law 20652
subst 20651 555 19932 20247 20653
* 1 1896
= 19871 20655
= 776 1
+ 20338 51
+ 20341 51
= 20659 1
+ 51 5887
+ 1 20661
+ 5 246
= 20663 2557
spec 34 1 2396
spec 33 51 20665
spec 20664 5887 20666
+ 5887 51
+ 1 20668
+ 6239 51
+ 5 20670
= 20671 8
+ 6239 1
+ 1 6239
= 20673 20674
spec 15 5887 2396
spec 20675 51 20676
refl 20669
law 20678
subst 20672 20668 20661 20677 20679
+ 20341 1
+ 5 20673
= 20681 20682
spec 22 5887 19254
spec 20683 51 20684
subst 20660 20669 20662 20680 20685
subst 20660 20662 20339 20667 20686
s 20338
= 1 20659
+ 20338 0
s 20690
+ 20341 0
s 20692
= 20693 208
add0 20338
law 20695
refl 20691
law 20697
subst 20694 20690 20338 20696 20698
addS 20338 0
law 20700
subst 20660 20691 20688 20699 20701
refl 20658
law 20703
subst 20689 20658 20688 20702 20704
= 776 208
= 678 1
* 10507 1
* 10653 5
= 20709 1
+ 55 364
+ 247 1799
= 20712 1
+ 1 364
+ 5 1799
= 20715 8
refl 20714
law 20717
subst 20716 364 5887 6639 20718
+ 1 1799
= 20712 20720
refl 20711
law 20722
subst 20721 55 1 2715 20723
subst 20713 20714 20338 20719 20724
spec 13648 1 13649
subst 20710 20711 20338 20725 20726
= 678 64
refl 414
law 20729
subst 20728 409 10507 13669 20730
subst 20707 20708 20338 20727 20731
refl 554
law 20733
subst 20706 414 20338 20732 20734
subst 20657 20688 20658 20705 20735
subst 20657 20658 20339 20687 20736
refl 556
law 20738
subst 20656 554 20339 20737 20739
subst 20337 20649 20340 20654 20740
subst 20337 20340 20269 20648 20741
refl 557
law 20743
subst 20336 556 20269 20742 20744
subst 19873 20270 19882 20335 20745
subst 19873 19882 561 20265 20746
gen 20747
gen 20748
gen 20749
gen 20750
mp 566 19870 20751
intro 20752
imp 533 18714
all 20754
imp 20755 89
all 20756
imp 20757 89
imp 219 20758
all 20759
spec 20759 1 2396
mp 107 20761 2784
intro 20762
imp 413 18714
all 20764
imp 20765 89
all 20766
imp 20767 89
imp 489 20768
imp 20759 20769
all 20770
imp 12258 544
all 20772
imp 20773 89
all 20774
imp 20775 89
imp 112 20776
ind 20759
s 7728
* 20779 1
* 267 0
s 20781
= 20780 20782
imp 20783 89
all 20784
imp 20785 89
imp 12258 20786
all 20787
spec 20774 0 2396
mp 20788 20789 12273
intro 20790
intro 20791
mp 20777 20778 20792
spec 17970 5 17971
mp 117 20794 17973
mp 489 20795 2396
mp 219 2396 20796
* 3636 17
s 20798
= 18724 20799
imp 20800 89
all 20801
imp 20802 89
imp 6818 20803
all 20804
imp 20805 89
all 20806
imp 20807 89
* 494 5
= 20809 18891
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
all 20814
* 624 5
= 20816 18902
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 1863 20823
imp 13021 20824
imp 17479 20825
imp 3669 20826
imp 7718 3935
imp 355 20828
all 20829
* 795 5
s 18927
= 20831 20832
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
imp 489 20839
imp 2174 20840
imp 20830 20841
imp 4491 20842
all 20843
imp 474 5152
imp 355 20845
all 20846
* 828 5
* 16817 1
s 20849
= 20848 20850
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
all 20855
imp 20856 89
imp 489 20857
imp 485 20858
imp 20847 20859
imp 6937 20860
all 20861
all 20862
spec 510 127 2396
spec 20863 17 20864
spec 20844 17 20865
spec 20827 5 20866
mp 470 20867 2396
mp 481 20868 2396
mp 6712 20869 13051
mp 850 20870 2396
* 19032 17
s 20872
= 19060 20873
imp 20874 89
all 20875
imp 20876 89
imp 9540 20877
all 20878
imp 20879 89
all 20880
imp 20881 89
= 7 905
imp 20883 89
all 20884
imp 20885 89
* 17725 1
* 17756 17
s 20888
= 20887 20889
imp 20890 89
all 20891
imp 20892 89
imp 20886 20893
all 20894
imp 20895 89
all 20896
imp 20897 89
* 142 20873
+ 20899 17
* 19032 20900
s 20901
= 19060 20902
imp 20903 89
all 20904
imp 20905 89
imp 9540 20906
all 20907
* 17 18891
+ 20909 1
spec 20896 20910 2396
* 828 1
= 20912 5
imp 20913 89
all 20914
imp 20915 89
s 19135
* 18772 20917
* 127 20917
+ 20919 5
* 3636 20920
s 20921
= 1 20902
* 19032 1
s 20924
* 142 20925
+ 20926 1
* 19032 20927
s 20928
* 19034 20925
= 20929 20930
* 17756 1
s 20932
* 5 20933
+ 20934 1
* 17756 20935
s 20936
* 17756 5
s 20938
* 20939 20933
= 20937 20940
all 20941
spec 521 3636 2396
spec 20942 127 20943
spec 20931 5 20944
refl 20922
law 20946
subst 20923 20922 20918 20945 20947
imp 3862 89
* 19034 20873
= 19060 20950
imp 20951 89
all 20952
imp 20953 89
* 17756 285
s 20955
= 20912 20956
imp 20957 89
all 20958
imp 20959 89
* 20956 5
= 20912 20961
imp 20962 89
all 20963
imp 20964 89
imp 20960 20965
= 18984 17
imp 20967 89
all 20968
imp 20969 89
= 18984 69
imp 20971 89
all 20972
imp 20973 89
imp 20970 20974
all 20975
* 208 622
s 20977
spec 375 20978 2396
spec 20976 18772 20979
spec 20966 20917 20980
= 20887 20956
imp 20982 89
all 20983
imp 20984 89
imp 7274 20985
spec 20986 1 2396
spec 224 142 14217
spec 377 142 6819
mp 9540 20989 2396
mp 16960 20988 20990
mp 20949 20991 2396
mp 1904 20987 20992
mp 19064 20981 20993
mp 20954 2396 20994
intro 20995
* 17756 127
s 20997
* 20956 20998
= 20887 20999
imp 21000 89
all 21001
imp 21002 89
subst 1041 1 142 2396 4172
* 905 800
s 21005
* 21006 1
= 21007 5
imp 21008 89
all 21009
imp 21010 89
* 20917 18772
= 1 20950
* 19034 1
* 1 19034
= 21014 21015
spec 66 18772 2396
spec 21016 20917 21017
refl 20918
law 21019
subst 21013 20918 21012 21018 21020
* 16787 1
= 21022 20873
imp 21023 89
all 21024
imp 21025 89
= 21007 20998
imp 21027 89
all 21028
imp 21029 89
* 20998 5
= 21007 21031
imp 21032 89
all 21033
imp 21034 89
imp 21030 21035
* 4492 833
s 21037
* 21038 1
= 21039 17
imp 21040 89
all 21041
imp 21042 89
= 21039 69
imp 21044 89
all 21045
imp 21046 89
imp 21043 21047
all 21048
spec 375 16758 2396
spec 21049 20917 21050
spec 21036 18772 21051
* 16758 17
= 21053 20917
spec 21024 17 2396
mp 21054 21055 2396
intro 21056
mp 21026 21052 21057
subst 21011 21012 20918 21021 21058
subst 21003 142 1 21004 21059
mp 20954 2396 21060
intro 21061
mp 20949 20996 21062
intro 21063
dne 21064
subst 20916 20918 20922 20948 21065
intro 21066
gen 21067
mp 20908 20911 21068
intro 21069
mp 20898 2396 21070
intro 21071
gen 21072
mp 20812 2396 21073
intro 21074
dne 21075
mp 20882 2396 21076
intro 21077
gen 21078
mp 20815 20871 21079
intro 21080
dne 21081
mp 20808 2396 21082
intro 21083
gen 21084
mp 20757 20797 21085
intro 21086
dne 21087
intro 21088
intro 21089
gen 21090
mp 20771 20793 21091
mp 20760 20763 21092
intro 21093
intro 21094
gen 21095
gen 21096
mp 553 20753 21097
intro 21098
* 17 13450
+ 21100 5
* 127 21101
s 21102
= 21103 1
* 5 1347
* 1 21105
+ 3287 5863
+ 21106 21107
+ 51 21108
s 459
* 21110 13450
= 1 21111
= 21111 1
+ 51 5863
+ 51 3287
* 21114 21115
+ 51 2036
* 21117 13484
= 21118 1
+ 21106 5863
+ 21115 21120
* 5 19875
+ 21122 2036
+ 13484 21123
= 21124 1
+ 3287 21120
+ 51 21126
+ 5676 21123
+ 51 21128
= 21129 246
+ 21122 1
+ 5676 21131
+ 21122 10611
= 21132 21133
+ 2031 8
+ 5 5687
= 21135 21136
all 21137
spec 34 3287 2396
spec 21138 21106 21139
spec 21134 5863 21140
refl 21127
law 21142
subst 21130 21126 21108 21141 21143
+ 13484 1
+ 51 10611
= 21145 21146
spec 2559 3287 2560
spec 21147 21120 21148
subst 21125 21127 21109 21144 21149
* 51 21115
* 5863 21115
+ 21151 21152
* 51 13484
* 2036 13484
+ 21154 21155
= 21156 1
+ 21115 21152
+ 13484 21155
= 21159 21145
= 21155 1
+ 5863 21106
+ 1 2036
= 5919 21163
spec 15 5863 2396
spec 21164 21106 21165
* 5863 3287
+ 5912 21167
* 2036 5676
+ 5914 21169
= 21170 1
+ 5863 21167
+ 2036 21169
= 21173 5919
= 21169 1
* 1 1347
* 5 21176
* 5 12857
* 17 21178
= 21179 1
* 64 1347
spec 20175 1347 20176
* 59 1347
* 69 12857
* 1 12857
= 21184 21185
refl 21183
law 21187
subst 21186 59 64 12822 21188
= 1 21184
spec 6534 1 6535
spec 84 1347 21191
subst 21190 21183 21177 21192 21188
subst 21180 21183 21181 21189 21193
subst 21180 21181 21106 21182 21194
* 17 3287
* 5 21196
* 127 5676
* 17 21198
= 21199 70
= 21198 1
* 3287 17
spec 6661 17 6662
* 70 17
* 163 127
= 21205 5887
refl 21204
law 21207
subst 21206 70 3287 6138 21208
= 1 21205
spec 6533 17 6672
subst 21210 21204 21196 21211 21208
subst 21201 21204 21202 21209 21212
subst 21201 21202 21176 21203 21213
refl 21197
law 21215
subst 21200 21196 21176 21214 21216
spec 8634 3287 8635
subst 21175 21197 21177 21217 21218
subst 21175 21177 21106 21195 21219
refl 21172
law 21221
subst 21174 21167 21106 21220 21222
+ 1 21169
= 21170 21224
refl 21168
law 21226
subst 21225 5912 5863 5921 21227
subst 21171 21172 21162 21223 21228
spec 5933 3287 5941
subst 21161 21168 21162 21229 21230
subst 21161 21162 21120 21166 21231
refl 21158
law 21233
subst 21160 21152 21120 21232 21234
+ 1 21155
= 21156 21236
= 21154 1
* 51 3287
+ 1239 21239
* 51 5676
+ 1239 21241
= 21242 1
+ 51 21239
+ 51 21241
= 21245 246
spec 56 3287 2396
refl 21244
law 21248
subst 21246 21239 3287 21247 21249
+ 1 21241
= 21242 21251
refl 21240
law 21253
subst 21252 1239 51 5833 21254
subst 21243 21244 21115 21250 21255
spec 12487 3287 12493
subst 21238 21240 21115 21256 21257
refl 21153
law 21259
subst 21237 21151 21115 21258 21260
subst 21157 21158 21121 21235 21261
* 21117 1
+ 55 5880
= 21263 21264
spec 2823 5863 2824
spec 21265 21115 21266
subst 21119 21153 21121 21262 21267
subst 21119 21121 21109 21150 21268
* 21114 512
* 21117 13450
= 21271 21263
= 13450 1
+ 3287 51
+ 1 5676
= 10611 21275
spec 15 3287 2396
spec 21276 51 21277
s 3287
= 1 13487
= 13487 1
+ 3287 0
s 21282
= 13503 208
add0 3287
law 21285
refl 21283
law 21287
subst 21284 21282 3287 21286 21288
addS 3287 0
law 21290
subst 21281 21283 21279 21289 21291
refl 21274
law 21293
subst 21280 21274 21279 21292 21294
= 13450 208
refl 512
law 21297
subst 21296 70 3287 6138 21298
subst 21273 21279 21274 21295 21299
subst 21273 21274 21115 21278 21300
refl 21270
law 21302
subst 21272 512 21115 21301 21303
* 1 13450
= 21111 21305
= 21110 1
+ 5863 51
spec 21164 51 21165
s 5863
+ 2036 51
= 1 21311
= 21311 1
+ 5863 0
s 21314
+ 2036 0
s 21316
= 21317 208
add0 5863
law 21319
refl 21315
law 21321
subst 21318 21314 5863 21320 21322
addS 5863 0
law 21324
subst 21313 21315 21310 21323 21325
refl 21308
law 21327
subst 21312 21308 21310 21326 21328
= 21110 208
refl 517
law 21331
subst 21330 69 5863 6024 21332
subst 21307 21310 21308 21329 21333
subst 21307 21308 21114 21309 21334
refl 518
law 21336
subst 21306 517 21114 21335 21337
subst 21113 21270 21116 21304 21338
subst 21113 21116 21109 21269 21339
subst 21112 518 21109 21340 21337
+ 21108 51
+ 5676 2036
+ 21122 21343
+ 21344 51
= 21345 1
+ 51 21107
+ 21106 21347
+ 21122 246
+ 51 21131
= 21349 21350
* 17 19895
+ 21352 8
+ 21352 1
+ 5 21354
= 21353 21355
all 21356
spec 34 21106 2396
spec 21357 51 21358
spec 21351 21107 21359
+ 21107 51
+ 21106 21361
+ 21343 51
+ 21122 21363
= 21364 21131
= 21363 1
+ 3287 21114
+ 5676 246
= 21368 21146
spec 21138 51 21139
spec 21369 5863 21370
+ 3287 21308
+ 5676 21311
= 21373 10611
refl 21372
law 21375
subst 21374 21308 21114 21309 21376
+ 21343 1
+ 5676 5919
= 21378 21379
+ 2031 5
+ 21381 1
= 21382 21135
all 21383
spec 23 3287 2396
spec 21384 5863 21385
spec 21380 51 21386
subst 21366 21372 21367 21377 21387
subst 21366 21367 21347 21371 21388
refl 21362
law 21390
subst 21365 21361 21347 21389 21391
+ 21344 1
+ 21122 21378
= 21393 21394
+ 21352 5
+ 21396 1
= 21397 21353
all 21398
spec 23 21106 2396
spec 21399 21107 21400
spec 21395 51 21401
subst 21346 21362 21348 21392 21402
subst 21346 21348 21109 21360 21403
s 21108
= 1 21345
+ 21108 0
s 21407
+ 21344 0
s 21409
= 21410 208
add0 21108
law 21412
refl 21408
law 21414
subst 21411 21407 21108 21413 21415
addS 21108 0
law 21417
subst 21346 21408 21405 21416 21418
refl 21342
law 21420
subst 21406 21342 21405 21419 21421
= 21103 208
= 21102 1
* 1 5863
+ 21425 5
+ 1 21426
* 17 21427
* 5 2036
+ 21429 17
+ 5 21430
* 127 21431
= 21432 1
* 17 21426
+ 70 21434
* 127 21430
+ 163 21436
= 21437 1
+ 3287 21434
+ 5676 21436
= 21440 10611
= 21436 1
* 17 21425
+ 21443 69
* 127 21429
+ 21445 459
= 21446 1
+ 21106 69
+ 21122 459
= 21449 21131
refl 21448
law 21451
subst 21450 69 5863 6024 21452
+ 1 459
= 21446 21454
= 21445 1
* 17 5863
* 1 21457
* 5 20536
= 21459 59
= 20536 1
* 5863 17
spec 8634 17 8635
* 69 17
= 20542 5887
refl 21464
law 21466
subst 21465 69 5863 6024 21467
= 1 20542
spec 8644 17 8645
subst 21469 21464 21457 21470 21467
subst 21461 21464 21462 21468 21471
subst 21461 21462 21105 21463 21472
refl 21458
law 21474
subst 21460 21457 21105 21473 21475
* 3287 5863
spec 6661 5863 6662
* 70 5863
* 163 2036
= 21480 6616
refl 21479
law 21482
subst 21481 70 3287 6138 21483
= 1 21480
spec 6533 5863 6672
subst 21485 21479 21443 21486 21483
subst 21456 21479 21477 21484 21487
subst 21456 21477 21458 21478 21488
subst 21456 21458 21106 21476 21489
refl 21444
law 21491
subst 21455 21443 21106 21490 21492
subst 21447 21448 21120 21453 21493
+ 21429 1
* 127 21495
+ 21445 364
= 21496 21497
spec 20082 21425 20083
spec 21498 5 21499
subst 21442 21444 21120 21494 21500
refl 21439
law 21502
subst 21441 21434 21120 21501 21503
+ 1 21436
= 21437 21505
refl 21435
law 21507
subst 21506 70 3287 6138 21508
subst 21438 21439 21126 21504 21509
spec 20082 1 20083
spec 19318 21426 21511
subst 21433 21435 21126 21510 21512
subst 21433 21126 21108 21141 21513
= 21102 364
= 21101 1
+ 21426 1
+ 21430 5
= 21518 1
+ 21425 13
+ 21429 8
+ 5 21495
= 21521 21522
* 17 5871
+ 21524 8
+ 21524 1
+ 5 21526
= 21525 21527
all 21528
spec 34 21425 2396
spec 21529 1 21530
spec 21523 5 21531
+ 21425 8
+ 21429 18
= 21534 21495
refl 21533
law 21536
subst 21535 8 13 9354 21537
+ 21430 1
+ 21429 25
= 21539 21540
+ 21524 5
+ 21542 1
= 21543 21525
all 21544
spec 23 21425 2396
spec 21545 5 21546
spec 21541 1 21547
subst 21519 21533 21520 21538 21548
subst 21519 21520 21427 21532 21549
= 21101 13
= 21100 1
* 5 21115
* 17 13484
= 21554 1
+ 5 21425
spec 2519 21425 2520
* 5 3287
+ 10715 21558
* 17 5676
+ 6052 21560
= 21561 1
+ 5 21558
+ 17 21560
= 21564 25
= 21560 1
* 64 17
spec 20175 17 20176
* 59 17
* 69 127
= 21570 5887
refl 21569
law 21572
subst 21571 59 64 12822 21573
= 1 21570
spec 84 17 21191
subst 21575 21569 21558 21576 21573
subst 21566 21569 21567 21574 21577
subst 21566 21567 21425 21568 21578
refl 21563
law 21580
subst 21565 21558 21425 21579 21581
+ 1 21560
= 21561 21583
refl 21559
law 21585
subst 21584 10715 5 12843 21586
subst 21562 21563 21556 21582 21587
spec 19334 3287 19335
subst 21555 21559 21556 21588 21589
subst 21555 21556 21426 21557 21590
= 21100 70
refl 513
law 21593
subst 21592 512 21115 21301 21594
subst 21552 21553 21426 21591 21595
refl 514
law 21597
subst 21551 513 21426 21596 21598
subst 21516 21517 21427 21550 21599
refl 515
law 21601
subst 21515 514 21427 21600 21602
subst 21424 21428 21108 21514 21603
refl 516
law 21605
subst 21423 515 21108 21604 21606
subst 21104 21405 21342 21422 21607
subst 21104 21342 21109 21404 21608
subst 21104 21109 518 21341 21609
gen 21610
gen 21611
gen 21612
mp 522 21099 21613
intro 21614
* 14733 5
* 16758 1
s 21617
= 21616 21618
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
= 58 285
imp 21626 89
all 21627
spec 17478 208 2396
spec 350 1 2396
mp 350 21629 21630
spec 6826 127 6827
+ 208 5
= 21633 17
spec 531 5 2396
+ 6 17
= 21636 1
+ 51 13
+ 183 5
= 1 21639
= 21639 1
+ 2640 5
= 21642 1
+ 51 18
= 21644 246
refl 2557
law 21646
subst 21645 8 13 9354 21647
spec 2644 1 2645
subst 21643 2557 21638 21648 21649
= 21639 13
refl 7
law 21652
subst 21651 6 2490 2675 21653
subst 21641 2556 21638 21650 21654
subst 21640 7 21638 21655 21653
+ 246 5
spec 2558 5 13959
= 21636 42
refl 21633
law 21660
subst 21659 208 246 13350 21661
subst 21637 21657 21638 21658 21662
subst 21637 21638 7 21656 21663
subst 21637 7 17 2396 21664
mp 21634 21635 21665
intro 21666
mp 533 21632 21667
mp 12924 21668 2396
mp 1863 21631 21669
* 17611 5
s 21022
= 21671 21672
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
* 14733 1
* 14732 14732
* 14732 21681
s 21682
= 21680 21683
imp 21684 89
all 21685
= 246 14732
imp 21687 89
all 21688
imp 21689 89
spec 457 490 2396
spec 11721 285 11722
mp 7662 21692 11724
mp 4491 21693 2396
mp 21690 21691 21694
* 673 800
s 21696
* 21697 5
s 21007
= 21698 21699
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
* 671 17610
* 13188 21707
+ 21708 5
* 17611 21709
= 21710 21672
imp 21711 89
all 21712
imp 21713 89
* 409 14732
* 7752 21715
+ 21716 1
spec 21704 21717 2396
* 14733 21717
* 16758 21716
s 21720
= 21719 21721
spec 21712 21716 2396
= 21710 1
* 14733 21716
+ 21725 21680
* 17611 21708
+ 21727 21671
= 21728 1
+ 21725 21683
* 17610 17610
* 17610 21731
s 21732
+ 21727 21733
= 21734 1
* 623 21716
s 21736
+ 21725 21737
* 3689 21708
s 21739
+ 21727 21740
= 21741 1
+ 14733 623
* 21743 21716
s 21744
+ 17611 3689
* 21746 21708
s 21747
* 1 21708
s 21749
= 21748 21750
= 1 16787
= 16787 1
+ 409 183
* 21754 622
s 21755
+ 671 409
* 21757 629
s 21758
= 21759 1
+ 14732 623
s 21761
= 1 21746
+ 17611 1
+ 17610 1
s 21765
= 21764 21766
spec 11 14732 2396
spec 21767 623 21768
refl 21743
law 21770
subst 21763 21743 21762 21769 21771
= 21759 208
* 21757 1
+ 681 414
= 21774 21775
+ 673 5
* 21777 1
+ 11025 59
= 21778 21779
all 21780
spec 80 409 2396
spec 21781 183 21782
spec 21776 622 21783
refl 21756
law 21785
subst 21773 21755 21761 21784 21786
subst 21760 21762 21743 21772 21787
s 8507
= 16787 21789
+ 409 17
s 21791
= 1 21757
addS 409 17
law 21794
refl 21754
law 21796
subst 21793 21754 21792 21795 21797
= 673 208
+ 671 127
= 1 21800
refl 21791
law 21802
subst 21801 21791 142 2396 21803
refl 671
law 21805
subst 21799 142 21791 21804 21806
subst 19459 21792 21754 21798 21807
refl 16758
law 21809
subst 21790 671 21754 21808 21810
subst 21753 21756 21743 21788 21811
subst 21752 16758 21743 21812 21810
refl 21745
law 21814
subst 21751 21743 16758 21813 21815
+ 21725 21736
s 21817
+ 21727 21739
s 21819
= 21820 208
= 1 21747
* 21746 1
* 17611 1
* 3689 1
+ 21824 21825
= 21823 21826
+ 21697 5
* 21828 1
* 21697 1
+ 21830 59
= 21829 21831
all 21832
spec 80 14733 2396
spec 21833 623 21834
spec 21827 21716 21835
refl 21744
law 21837
subst 21822 21744 21817 21836 21838
refl 21818
law 21840
subst 21821 21817 21744 21839 21841
addS 21725 21736
law 21843
subst 21742 21818 21745 21842 21844
subst 21742 21745 21721 21816 21845
+ 21727 208
= 21734 21847
= 1 21739
= 21739 1
* 183 7752
* 622 21715
* 21851 21852
* 629 21707
* 1 21854
= 21855 21732
* 409 13188
= 1 21857
= 21857 1
* 409 1084
* 671 13179
= 21861 681
refl 21860
law 21863
subst 21862 1084 622 2396 21864
+ 21429 5676
+ 5863 21866
+ 5 21867
= 1 21861
= 21861 1
+ 5 5863
* 10507 21871
* 10653 19877
= 21873 1
+ 21871 21866
+ 19877 1
+ 17 5919
= 21876 21877
spec 10523 5863 10524
spec 21878 21866 21879
* 51 21871
* 127 21871
+ 21881 21882
* 51 19877
* 142 19877
+ 21884 21885
= 21886 1
+ 21871 21882
+ 19877 21885
= 21889 21876
= 21885 1
+ 5676 21429
spec 13489 21429 13490
* 127 5863
+ 163 21894
* 142 2036
+ 161 21896
= 21897 1
+ 5676 21894
+ 2031 21896
= 21900 5687
= 21896 1
* 5 459
* 17 1895
= 21904 70
refl 21903
law 21906
subst 21905 459 2036 6625 21907
* 5676 17
spec 6530 17 6536
* 163 17
* 161 127
= 21912 5887
refl 21911
law 21914
subst 21913 163 5676 5692 21915
= 1 21912
spec 6545 17 6551
subst 21917 21911 21894 21918 21915
subst 21902 21911 21909 21916 21919
subst 21902 21909 21903 21910 21920
subst 21902 21903 21429 21908 21921
refl 21899
law 21923
subst 21901 21894 21429 21922 21924
+ 1 21896
= 21897 21926
refl 21895
law 21928
subst 21927 163 5676 5692 21929
subst 21898 21899 21892 21925 21930
spec 5704 5863 5710
subst 21891 21895 21892 21931 21932
subst 21891 21892 21866 21893 21933
refl 21888
law 21935
subst 21890 21882 21866 21934 21936
+ 1 21885
= 21886 21938
= 21884 1
* 51 5863
+ 247 21941
+ 2696 20614
= 21943 1
+ 5 21941
+ 17 20614
= 21946 25
spec 56 5863 2396
refl 21945
law 21949
subst 21947 21941 5863 21948 21950
+ 1 20614
= 21943 21952
refl 21942
law 21954
subst 21953 247 5 3275 21955
subst 21944 21945 21871 21951 21956
spec 20634 5863 20635
subst 21940 21942 21871 21957 21958
refl 21883
law 21960
subst 21939 21881 21871 21959 21961
subst 21887 21888 21875 21937 21962
spec 13648 21871 13649
subst 21874 21883 21875 21963 21964
subst 21874 21875 21868 21880 21965
* 10507 1084
* 10653 13179
= 21968 13646
= 13179 1
* 2640 5
* 10507 17
= 21972 1
+ 247 69
+ 2696 459
= 21975 1
+ 5 69
+ 17 459
= 21978 25
refl 21977
law 21980
subst 21979 69 5863 6024 21981
= 21975 21454
refl 21974
law 21984
subst 21983 247 5 3275 21985
subst 21976 21977 21871 21982 21986
= 20708 20711
spec 2823 17 2824
spec 21988 5 21989
subst 21973 21974 21871 21987 21990
= 13179 3287
= 409 1
spec 8911 51 8912
= 1 10510
= 10510 1
= 13656 208
refl 2662
law 21998
subst 21997 2661 17 10325 21999
addS 17 0
law 22001
subst 21996 2662 183 22000 22002
refl 2516
law 22004
subst 21995 2516 183 22003 22005
subst 21993 2516 2640 21994 22006
refl 1084
law 22008
subst 21992 183 2640 22007 22009
subst 21970 21971 21871 21991 22010
refl 21967
law 22012
subst 21969 1084 21871 22011 22013
* 1 13179
= 21861 22015
subst 22016 409 10507 13669 21864
subst 21870 21967 21872 22014 22017
subst 21870 21872 21868 21966 22018
subst 21869 21860 21868 22019 21864
* 2640 13626
+ 17 2031
* 10507 22022
= 22023 1
+ 5863 21429
+ 13626 22025
+ 2036 21524
+ 22022 22027
= 22028 1
+ 5676 22025
+ 5 22030
+ 2031 22027
+ 17 22032
= 22033 25
= 22032 1
+ 5863 21892
+ 2031 21524
+ 2036 22037
= 22038 5919
refl 22036
law 22040
subst 22039 21892 21866 21893 22041
+ 2031 5919
+ 2036 5687
= 22043 22044
+ 5741 8
+ 5741 1
+ 5 22047
= 22046 22048
all 22049
spec 34 5676 2396
spec 22050 5863 22051
spec 22045 21429 22052
subst 22035 22036 21867 22042 22053
refl 22031
law 22055
subst 22034 22030 21867 22054 22056
+ 22022 1
+ 17 5687
= 22058 22059
spec 10523 5676 10524
spec 22060 22025 22061
subst 22029 22031 21868 22057 22062
* 51 13626
* 17 13626
+ 22064 22065
* 51 22022
* 127 22022
+ 22067 22068
= 22069 1
+ 13626 22065
+ 22022 22068
= 22072 22058
= 22068 1
+ 69 21560
* 127 2031
+ 459 22076
= 22077 1
+ 5863 21560
+ 2036 22076
= 22080 5919
= 22076 1
* 5863 127
spec 8634 127 8635
* 459 142
= 22085 5689
refl 21570
law 22087
subst 22086 69 5863 6024 22088
= 1 22085
spec 8644 127 8645
subst 22090 21570 21560 22091 22088
subst 22082 21570 22083 22089 22092
subst 22082 22083 21429 22084 22093
refl 22079
law 22095
subst 22081 21560 21429 22094 22096
+ 1 22076
= 22077 22098
refl 22075
law 22100
subst 22099 69 5863 6024 22101
subst 22078 22079 22025 22097 22102
* 127 25
+ 459 364
= 22104 22105
spec 20082 5 20083
spec 22106 5676 22107
subst 22074 22075 22025 22103 22108
refl 22071
law 22110
subst 22073 22065 22025 22109 22111
+ 1 22068
= 22069 22113
= 22067 1
+ 247 21241
* 51 2031
+ 2696 22117
= 22118 1
+ 5 21241
+ 17 22117
= 22121 25
spec 56 5676 2396
refl 22120
law 22124
subst 22122 21241 5676 22123 22125
+ 1 22117
= 22118 22127
refl 22116
law 22129
subst 22128 247 5 3275 22130
subst 22119 22120 13626 22126 22131
spec 20634 5676 20635
subst 22115 22116 13626 22132 22133
refl 22066
law 22135
subst 22114 22064 13626 22134 22136
subst 22070 22071 22026 22112 22137
spec 21988 13626 21989
subst 22024 22066 22026 22138 22139
subst 22024 22026 21868 22063 22140
* 2640 7752
* 10507 13188
= 22143 20708
refl 22142
law 22145
subst 22144 7752 13626 13673 22146
* 1 13188
= 21857 22148
refl 21851
law 22150
subst 22149 183 2640 22007 22151
subst 21859 22142 22021 22147 22152
subst 21859 22021 21868 22141 22153
subst 21859 21868 21860 22020 22154
subst 21859 21860 14732 21865 22155
subst 21858 21851 14732 22156 22151
* 17610 1
= 22158 21732
= 1 21854
= 21854 1
* 622 409
* 22162 14732
* 629 671
* 22164 17610
* 1 17610
= 22165 22166
spec 8508 409 8509
refl 22163
law 22169
subst 22167 22162 14732 22168 22170
= 1 22165
* 22164 1
* 629 681
= 22173 22174
spec 8536 409 8537
spec 22175 14732 22176
subst 22172 22163 21852 22177 22170
subst 22161 22163 21681 22171 22178
refl 21852
law 22180
subst 22160 21852 21681 22179 22181
refl 21682
law 22183
subst 22159 21681 21852 22182 22184
subst 21856 14732 21851 22157 22185
* 13188 1
* 3689 22187
* 21857 6938
= 22188 22189
* 16742 59
* 678 7082
= 22191 22192
all 22193
* 11039 59
* 1465 70
= 22195 22196
all 22197
all 22198
spec 465 183 2396
spec 22199 622 22200
spec 22194 7752 22201
spec 22190 21715 22202
subst 21850 21853 21682 22186 22203
refl 21736
law 22205
subst 21849 21736 21682 22204 22206
refl 21730
law 22208
subst 21848 21682 21736 22207 22209
subst 21735 21738 21721 21846 22210
+ 21727 1
= 21728 22212
refl 21726
law 22214
subst 22213 21680 21683 2396 22215
subst 21729 21730 21721 22211 22216
+ 21708 1
* 17611 22218
+ 21727 21824
= 22219 22220
* 21697 8
+ 21698 21830
= 22222 22223
all 22224
spec 74 14733 2396
spec 22225 21716 22226
spec 22221 1 22227
subst 21724 21726 21721 22217 22228
mp 21722 21723 22229
intro 22230
mp 21714 21718 22231
intro 22232
mp 21706 2396 22233
intro 22234
gen 22235
mp 21686 21695 22236
intro 22237
dne 22238
mp 21679 2396 22239
intro 22240
gen 22241
mp 21628 21670 22242
intro 22243
dne 22244
mp 21625 2396 22245
intro 22246
gen 22247
mp 488 2396 22248
intro 22249
dne 22250
intro 22251
intro 22252
intro 22253
intro 22254
gen 22255
gen 22256
gen 22257
gen 22258
mp 511 21615 22259
intro 22260
* 1895 69
= 22262 1
* 127 83
* 127 69
* 142 22265
= 22266 1
* 127 20174
* 161 163
= 1 22269
spec 6545 70 6551
refl 461
law 22272
subst 22270 461 22268 22271 22273
= 22266 1801
= 22265 1
* 17 163
= 1 22277
= 22277 1
= 22277 70
refl 20174
law 22281
subst 22280 70 3287 6138 22282
subst 22279 21558 21425 21579 22283
subst 22278 20174 21425 22284 22282
* 17 64
= 21894 1
* 1 69
= 21903 59
refl 22288
law 22290
subst 22289 69 5863 6024 22291
* 3287 5
spec 6661 5 6662
* 70 5
= 21911 3287
refl 22295
law 22297
subst 22296 70 3287 6138 22298
= 1 21911
spec 6533 5 6672
subst 22300 22295 22286 22301 22298
subst 22287 22295 22293 22299 22302
subst 22287 22293 22288 22294 22303
subst 22287 22288 21425 22292 22304
= 22265 364
refl 83
law 22307
subst 22306 59 64 12822 22308
subst 22276 22286 21425 22305 22309
subst 22276 21425 20174 22285 22310
refl 22264
law 22312
subst 22275 83 20174 22311 22313
subst 22267 22268 461 22274 22314
spec 20550 59 20551
subst 22263 22264 461 22315 22316
gen 22317
gen 22318
gen 22319
gen 22320
mp 466 22261 22321
intro 22322
* 17 1347
s 22324
= 1492 22325
imp 22326 89
all 22327
imp 22328 89
s 59
* 6 22330
= 22331 452
spec 22327 22330 2396
s 64
* 208 22334
* 1 12653
s 22336
= 22335 22337
* 6 5
s 22339
* 13848 22340
= 22341 1
+ 12653 22336
+ 12653 22343
+ 12653 22344
+ 1 22345
+ 1 22346
+ 1 22347
+ 51 22348
+ 51 22349
* 208 13135
s 22351
* 6 1253
s 22353
= 1 22354
= 22354 1
+ 22349 51
+ 450 451
+ 450 22358
+ 450 22359
+ 5 22360
+ 5 22361
+ 5 22362
+ 51 22363
+ 22364 51
= 22365 1
+ 22348 51
+ 51 22367
+ 22363 51
+ 51 22369
= 22370 246
= 22369 1
+ 51 22347
+ 1 22373
spec 20664 22347 20666
+ 22347 51
+ 1 22376
+ 22362 51
+ 5 22378
= 22379 8
= 22378 1
+ 51 22346
+ 1 22382
spec 20664 22346 20666
+ 22346 51
+ 1 22385
+ 22361 51
+ 5 22387
= 22388 8
= 22387 1
+ 51 22345
+ 1 22391
spec 20664 22345 20666
+ 22345 51
+ 1 22394
+ 22360 51
+ 5 22396
= 22397 8
= 22396 1
+ 51 22344
+ 12653 22400
+ 450 246
= 22402 14060
spec 14051 51 14052
spec 22403 22344 22404
+ 22344 51
+ 12653 22406
+ 22359 51
+ 450 22408
= 22409 1259
= 22408 1
+ 51 22343
+ 12653 22412
spec 22403 22343 22404
+ 22343 51
+ 12653 22415
+ 22358 51
+ 450 22417
= 22418 1259
= 22417 1
+ 51 22336
+ 12653 22421
spec 22403 22336 22404
+ 22336 51
+ 12653 22424
+ 451 51
+ 450 22426
= 22427 1259
+ 451 1
+ 1 451
= 22429 22430
spec 15 22336 2396
spec 22431 51 22432
refl 22425
law 22434
subst 22428 22424 22421 22433 22435
+ 22358 1
+ 450 22429
= 22437 22438
+ 1347 5
+ 22440 1
= 22441 14048
all 22442
spec 23 12653 2396
spec 22443 22336 22444
spec 22439 51 22445
subst 22420 22425 22422 22436 22446
subst 22420 22422 22412 22423 22447
refl 22416
law 22449
subst 22419 22415 22412 22448 22450
+ 22359 1
+ 450 22437
= 22452 22453
spec 22443 22343 22444
spec 22454 51 22455
subst 22411 22416 22413 22451 22456
subst 22411 22413 22400 22414 22457
refl 22407
law 22459
subst 22410 22406 22400 22458 22460
+ 22360 1
+ 450 22452
= 22462 22463
spec 22443 22344 22444
spec 22464 51 22465
subst 22399 22407 22401 22461 22466
subst 22399 22401 22391 22405 22467
refl 22395
law 22469
subst 22398 22394 22391 22468 22470
+ 22361 1
+ 5 22462
= 22472 22473
spec 22 22345 19254
spec 22474 51 22475
subst 22390 22395 22392 22471 22476
subst 22390 22392 22382 22393 22477
refl 22386
law 22479
subst 22389 22385 22382 22478 22480
+ 22362 1
+ 5 22472
= 22482 22483
spec 22 22346 19254
spec 22484 51 22485
subst 22381 22386 22383 22481 22486
subst 22381 22383 22373 22384 22487
refl 22377
law 22489
subst 22380 22376 22373 22488 22490
+ 22363 1
+ 5 22482
= 22492 22493
spec 22 22347 19254
spec 22494 51 22495
subst 22372 22377 22374 22491 22496
subst 22372 22374 22349 22375 22497
refl 22368
law 22499
subst 22371 22367 22349 22498 22500
+ 22364 1
+ 51 22492
= 22502 22503
spec 2559 22348 2560
spec 22504 51 22505
subst 22366 22368 22350 22501 22506
s 22349
= 1 22365
+ 22349 0
s 22510
+ 22364 0
s 22512
= 22513 208
add0 22349
law 22515
refl 22511
law 22517
subst 22514 22510 22349 22516 22518
addS 22349 0
law 22520
subst 22366 22511 22508 22519 22521
refl 22357
law 22523
subst 22509 22357 22508 22522 22524
= 22354 208
= 22353 1
* 246 13953
+ 5 450
+ 5 22529
+ 51 22530
* 2490 22531
= 22532 1
+ 1 22344
+ 13953 22534
+ 5 22359
+ 22531 22536
= 22537 1
+ 13952 22534
+ 51 22539
+ 22530 22536
+ 51 22541
= 22542 246
= 22541 1
+ 13951 22534
+ 1 22545
+ 22529 22536
+ 5 22547
= 22548 8
= 22547 1
+ 12653 22534
+ 1 22551
+ 450 22536
+ 5 22553
= 22554 8
spec 14047 22344 14053
refl 22552
law 22557
subst 22555 22551 22346 22556 22558
+ 22529 1
= 22560 14046
spec 22 12653 19254
spec 22561 22534 22562
subst 22550 22552 22347 22559 22563
refl 22546
law 22565
subst 22549 22545 22347 22564 22566
+ 22530 1
+ 5 22560
= 22568 22569
spec 22 13951 19254
spec 22570 22534 22571
subst 22544 22546 22348 22567 22572
refl 22540
law 22574
subst 22543 22539 22348 22573 22575
+ 22531 1
+ 51 22568
= 22577 22578
spec 2559 13952 2560
spec 22579 22534 22580
subst 22538 22540 22349 22576 22581
* 51 13953
* 1 13953
+ 22583 22584
* 51 22531
* 5 22531
+ 22586 22587
= 22588 1
+ 13953 22584
+ 22531 22587
= 22591 22577
= 22587 1
* 1 13952
+ 52 22594
* 5 22530
+ 10715 22596
= 22597 1
+ 1 22594
+ 5 22596
= 22600 8
= 22596 1
* 1 13951
+ 12653 22603
* 5 22529
+ 450 22605
= 22606 1259
* 5 8
+ 450 59
= 22608 22609
spec 73 1 10725
spec 22610 12653 22611
refl 22604
law 22613
subst 22607 22603 22343 22612 22614
spec 22610 13951 22611
subst 22602 22604 22344 22615 22616
refl 22599
law 22618
subst 22601 22594 22344 22617 22619
+ 1 22596
= 22597 22621
refl 22595
law 22623
subst 22622 52 1 10733 22624
subst 22598 22599 22534 22620 22625
spec 10740 13952 10741
subst 22593 22595 22534 22626 22627
refl 22590
law 22629
subst 22592 22584 22534 22628 22630
+ 1 22587
= 22588 22632
= 22586 1
* 51 13952
+ 1239 22635
* 51 22530
+ 1239 22637
= 22638 1
+ 51 22635
+ 51 22637
= 22641 246
= 22637 1
* 51 13951
+ 55 22644
* 51 22529
+ 247 22646
= 22647 1
+ 1 22644
+ 5 22646
= 22650 8
= 22646 1
* 51 12653
+ 55 22653
* 51 450
+ 247 22655
= 22656 1
+ 1 22653
+ 5 22655
= 22659 8
spec 56 12653 2396
refl 22658
law 22662
subst 22660 22653 12653 22661 22663
+ 1 22655
= 22656 22665
refl 22654
law 22667
subst 22666 55 1 2715 22668
subst 22657 22658 13951 22664 22669
spec 12491 1 12492
spec 12490 12653 22671
subst 22652 22654 13951 22670 22672
refl 22649
law 22674
subst 22651 22644 13951 22673 22675
+ 1 22646
= 22647 22677
refl 22645
law 22679
subst 22678 55 1 2715 22680
subst 22648 22649 13952 22676 22681
spec 12490 13951 22671
subst 22643 22645 13952 22682 22683
refl 22640
law 22685
subst 22642 22635 13952 22684 22686
+ 1 22637
= 22638 22688
refl 22636
law 22690
subst 22689 1239 51 5833 22691
subst 22639 22640 13953 22687 22692
spec 12487 13952 12493
subst 22634 22636 13953 22693 22694
refl 22585
law 22696
subst 22633 22583 13953 22695 22697
subst 22589 22590 22535 22631 22698
spec 2822 13953 14005
subst 22533 22585 22535 22699 22700
subst 22533 22535 22349 22582 22701
* 246 13135
* 2490 1253
= 22704 2820
refl 22703
law 22706
subst 22705 13135 13953 14021 22707
* 1 1253
= 22353 22709
refl 22351
law 22711
subst 22710 208 246 13350 22712
subst 22527 22703 22528 22708 22713
subst 22527 22528 22349 22702 22714
refl 22352
law 22716
subst 22526 22351 22349 22715 22717
subst 22356 22508 22357 22525 22718
subst 22356 22357 22350 22507 22719
subst 22355 22352 22350 22720 22717
+ 51 13951
* 2554 22722
+ 51 22529
* 2491 22724
= 22725 1
+ 1 22534
+ 51 22727
+ 22722 22728
+ 5 22536
+ 51 22730
+ 22724 22731
= 22732 1
+ 13951 22728
+ 51 22734
+ 22529 22731
+ 51 22736
= 22737 246
= 22736 1
+ 12653 22728
+ 1 22740
+ 450 22731
+ 5 22742
= 22743 8
= 22742 1
+ 12653 22727
+ 51 22746
+ 450 22730
+ 51 22748
= 22749 246
= 22748 1
spec 14047 22534 14053
subst 22751 22552 22347 22559 22752
refl 22747
law 22754
subst 22750 22746 22347 22753 22755
spec 22403 22727 22404
subst 22745 22747 22373 22756 22757
refl 22741
law 22759
subst 22744 22740 22373 22758 22760
spec 22561 22728 22562
subst 22739 22741 22374 22761 22762
subst 22739 22374 22349 22375 22763
refl 22735
law 22765
subst 22738 22734 22349 22764 22766
+ 22724 1
+ 51 22560
= 22768 22769
spec 2559 13951 2560
spec 22770 22728 22771
subst 22733 22735 22350 22767 22772
* 51 22722
* 246 22722
+ 22774 22775
* 51 22724
* 2490 22724
+ 22777 22778
= 22779 1
+ 22722 22775
+ 22724 22778
= 22782 22768
= 22778 1
+ 1 22343
+ 22722 22785
+ 5 22358
+ 22724 22787
= 22788 1
+ 13951 22785
+ 51 22790
+ 22529 22787
+ 51 22792
= 22793 246
= 22792 1
+ 12653 22785
+ 1 22796
+ 450 22787
+ 5 22798
= 22799 8
spec 14047 22343 14053
refl 22797
law 22802
subst 22800 22796 22534 22801 22803
spec 22561 22785 22562
subst 22795 22797 22727 22804 22805
refl 22791
law 22807
subst 22794 22790 22727 22806 22808
spec 22770 22785 22771
subst 22789 22791 22728 22809 22810
* 1 22722
+ 22774 22812
* 5 22724
+ 22777 22814
= 22815 1
+ 22722 22812
+ 22724 22814
= 22818 22768
= 22814 1
+ 52 22603
+ 10715 22605
= 22822 1
+ 1 22603
+ 5 22605
= 22825 8
refl 22824
law 22827
subst 22826 22603 22343 22612 22828
+ 1 22605
= 22822 22830
refl 22821
law 22832
subst 22831 52 1 10733 22833
subst 22823 22824 22785 22829 22834
spec 10740 13951 10741
subst 22820 22821 22785 22835 22836
refl 22817
law 22838
subst 22819 22812 22785 22837 22839
+ 1 22814
= 22815 22841
= 22777 1
+ 1239 22644
+ 1239 22646
= 22845 1
+ 51 22644
+ 51 22646
= 22848 246
refl 22847
law 22850
subst 22849 22644 13951 22673 22851
= 22845 22677
refl 22844
law 22854
subst 22853 1239 51 5833 22855
subst 22846 22847 22722 22852 22856
spec 12487 13951 12493
subst 22843 22844 22722 22857 22858
refl 22813
law 22860
subst 22842 22774 22722 22859 22861
subst 22816 22817 22786 22840 22862
spec 2822 22722 14005
subst 22784 22813 22786 22863 22864
subst 22784 22786 22728 22811 22865
refl 22781
law 22867
subst 22783 22775 22728 22866 22868
+ 1 22778
= 22779 22870
refl 22776
law 22872
subst 22871 22774 22722 22859 22873
subst 22780 22781 22729 22869 22874
* 2491 1
+ 55 2820
= 22876 22877
spec 2823 246 2824
spec 22878 22722 22879
subst 22726 22776 22729 22875 22880
subst 22726 22729 22350 22773 22881
* 208 1
s 22883
* 2554 22884
* 2491 22340
= 22886 22876
= 22340 1
+ 13951 51
+ 22529 51
= 22890 1
+ 1 14023
spec 20664 12653 20666
+ 1 14068
+ 5 14070
= 22895 8
refl 22894
law 22897
subst 22896 14068 14023 14069 22898
spec 22561 51 22562
subst 22891 22894 22892 22899 22900
subst 22891 22892 22722 22893 22901
s 13951
= 1 22890
+ 13951 0
s 22905
+ 22529 0
s 22907
= 22908 208
add0 13951
law 22910
refl 22906
law 22912
subst 22909 22905 13951 22911 22913
addS 13951 0
law 22915
subst 22891 22906 22903 22914 22916
refl 22889
law 22918
subst 22904 22889 22903 22917 22919
= 22340 208
= 22339 1
* 246 1
* 2490 5
= 22924 1
+ 55 12653
+ 247 450
= 22927 13973
refl 22926
law 22929
subst 22928 55 1 2715 22930
spec 2822 1 14005
subst 22925 22926 13951 22931 22932
= 22339 64
refl 22883
law 22935
subst 22934 208 246 13350 22936
subst 22922 22923 13951 22933 22937
refl 22884
law 22939
subst 22921 22883 13951 22938 22940
subst 22888 22903 22889 22920 22941
subst 22888 22889 22722 22902 22942
refl 22885
law 22944
subst 22887 22884 22722 22943 22945
* 1 22340
= 22341 22947
s 208
= 13848 1
+ 246 51
= 3126 1
+ 51 4607
= 2515 246
refl 22953
law 22955
subst 22954 4607 246 13328 22956
spec 2558 51 13959
subst 22952 22953 2554 22957 22958
s 246
= 1 3126
+ 246 0
s 22962
+ 2490 0
s 22964
= 22965 208
add0 246
law 22967
refl 22963
law 22969
subst 22966 22962 246 22968 22970
addS 246 0
law 22972
subst 22952 22963 22960 22971 22973
refl 22951
law 22975
subst 22961 22951 22960 22974 22976
= 13848 208
refl 22949
law 22979
subst 22978 208 246 13350 22980
subst 22950 22960 22951 22977 22981
subst 22950 22951 2554 22959 22982
* 22949 22884
refl 22984
law 22985
subst 22948 22949 2554 22983 22986
subst 22342 22885 22723 22946 22987
subst 22342 22723 22350 22882 22988
subst 22342 22350 22352 22721 22989
subst 22338 208 5 9509 22990
mp 22332 22333 22991
intro 22992
mp 22329 2396 22993
intro 22994
gen 22995
mp 211 9502 22996
intro 22997
dne 22998
intro 22999
gen 23000
mp 458 22323 23001
intro 23002
spec 213 1 2396
mp 207 23004 8007
intro 23005
gen 23006
mp 449 23003 23007
intro 23008
imp 436 89
all 23010
= 17991 17
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
imp 726 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
* 208 5
spec 426 23022 2396
spec 23021 17 23023
imp 4342 89
spec 4341 1 2396
imp 17998 734
* 491 1
+ 23028 5
= 23029 622
imp 23030 89
all 23031
imp 23032 89
imp 23033 89
imp 4346 23034
imp 23035 89
imp 23036 4355
all 23037
= 429 629
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
imp 271 23043
imp 23044 89
imp 23045 4365
all 23046
all 23047
spec 440 127 2396
spec 23048 17 23049
spec 23038 5 23050
spec 23027 1 23051
mp 436 23052 2396
mp 280 23026 23053
intro 23054
mp 23025 2396 23055
intro 23056
gen 23057
mp 23011 23024 23058
intro 23059
dne 23060
gen 23061
gen 23062
gen 23063
mp 447 23009 23064
intro 23065
mp 435 2396 18121
intro 23067
dne 23068
mp 271 2396 23069
mp 433 2396 2396
intro 23071
intro 23072
mp 435 2396 23073
intro 23074
dne 23075
spec 574 1 2396
= 1 18134
subst 23078 429 142 2396 18142
subst 7719 429 273 18143 23079
mp 274 23077 23080
intro 23081
mp 576 2396 23082
intro 23083
gen 23084
mp 432 23076 23085
intro 23086
dne 23087
mp 277 23070 23088
intro 23089
intro 23090
gen 23091
gen 23092
gen 23093
gen 23094
mp 441 23066 23095
intro 23096
= 415 183
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 413 23102
imp 23103 89
imp 23104 89
all 23105
imp 23106 89
imp 425 23107
all 23108
= 9514 0
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
imp 9513 23114
imp 23115 89
imp 23116 89
all 23117
imp 23118 89
ind 425
+ 58 0
= 23121 0
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
imp 350 23126
imp 23127 89
spec 23117 0 2396
mp 350 2396 21630
* 208 0
+ 23131 0
= 23132 0
spec 23123 0 2396
* 6 0
+ 23135 0
= 23136 1
mul0 208
law 23138
add0 23131
law 23140
subst 23137 23131 0 23139 23141
mp 23133 23134 23142
intro 23143
mp 23125 23130 23144
intro 23145
mp 23128 23129 23146
intro 23147
mp 23119 23120 23148
+ 681 5
= 23150 409
imp 23151 89
all 23152
imp 23153 89
imp 23154 89
imp 6818 23155
imp 23156 89
imp 23157 89
all 23158
imp 23159 89
mp 419 2396 2396
intro 23161
intro 23162
mp 421 2396 23163
intro 23164
dne 23165
+ 11025 5
= 23167 671
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
imp 9540 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
= 6 409
imp 23178 89
= 13782 671
imp 23180 89
all 23181
imp 23182 89
+ 681 183
= 23184 409
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
imp 23183 23189
imp 23190 89
spec 23175 6 2396
imp 2656 89
imp 23193 13878
imp 2419 23194
spec 225 6 2396
spec 23195 409 23196
mp 17393 23197 2396
mp 23179 23198 2396
mp 23183 2396 23199
+ 414 6
= 23201 183
spec 23186 1 2396
+ 678 183
= 23204 1
s 415
s 18164
= 23207 208
refl 23206
law 23209
subst 23208 415 17 2396 23210
addS 414 5
law 23212
subst 23205 23206 183 23211 23213
mp 23202 23203 23214
intro 23215
mp 23188 23200 23216
intro 23217
mp 23191 23192 23218
intro 23219
mp 23177 2396 23220
intro 23221
+ 681 0
= 23223 409
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
imp 7666 23228
imp 23229 89
spec 23175 0 2396
spec 350 127 2396
mp 7666 2396 23232
* 409 208
+ 23234 0
= 23235 183
spec 23225 208 2396
+ 18580 0
= 23238 1
+ 414 409
= 18427 1
+ 64 1
+ 64 183
= 23242 23243
= 1 671
= 1 183
refl 6
law 23247
subst 23246 6 409 2396 23248
refl 409
law 23250
subst 23245 409 6 23249 23251
+ 58 6
refl 23253
law 23254
subst 23244 6 409 23252 23255
subst 23241 23201 183 23214 23256
mulS 409 1
law 23258
add0 23234
law 23260
subst 23239 23234 23240 23259 23261
subst 23239 23240 183 23257 23262
mp 23236 23237 23263
intro 23264
mp 23227 23233 23265
intro 23266
mp 23230 23231 23267
intro 23268
mp 23177 2396 23269
intro 23270
mp 23179 23222 23271
intro 23272
dne 23273
mp 23177 2396 23274
intro 23275
gen 23276
mp 418 23166 23277
intro 23278
dne 23279
intro 23280
mp 421 2396 18319
intro 23282
dne 23283
mp 413 23281 23284
mp 23160 2396 23285
intro 23286
gen 23287
mp 424 2396 23288
intro 23289
dne 23290
intro 23291
gen 23292
mp 23109 23149 23293
gen 23294
mp 427 23097 23295
intro 23296
imp 13883 394
imp 355 23298
all 23299
imp 23300 398
imp 23301 89
imp 23302 89
imp 355 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 406 23308
all 23309
imp 1521 394
imp 355 23311
all 23312
imp 23313 215
imp 23314 89
imp 23315 89
imp 355 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
ind 406
= 59 183
imp 23323 89
all 23324
imp 23325 89
imp 1521 23326
imp 355 23327
all 23328
imp 117 89
imp 23329 23330
imp 23331 89
imp 23332 89
imp 350 23333
imp 23334 89
spec 23319 208 2396
= 246 0
imp 23337 89
all 23338
imp 23339 89
spec 196 0 2396
spec 4538 1 4539
spec 4537 0 23342
mp 355 23343 2396
mp 1521 23344 2396
mp 23340 23341 23345
intro 23346
dne 23347
intro 23348
intro 23349
gen 23350
mp 23329 2396 23351
mp 117 23352 17973
intro 23353
mp 23332 23130 23354
intro 23355
mp 23335 23336 23356
intro 23357
mp 23321 23322 23358
= 8 671
imp 23360 89
all 23361
imp 23362 89
imp 23363 394
imp 355 23364
all 23365
imp 23366 12955
imp 23367 89
imp 23368 89
imp 355 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
* 5 183
= 246 23375
imp 23376 89
all 23377
imp 23378 89
* 17 409
= 59 23380
imp 23381 89
all 23382
imp 23383 89
imp 13883 23384
imp 355 23385
all 23386
= 128 23375
imp 23388 89
all 23389
imp 23390 89
imp 23391 89
imp 23387 23392
imp 23393 89
imp 23394 89
imp 23379 23395
imp 23396 89
spec 23372 14015 2396
spec 362 1 2396
spec 361 6 23399
mp 355 23400 2396
spec 350 5 2396
mp 8027 23401 23402
mp 23379 2396 23403
imp 23246 89
spec 6037 183 6039
imp 474 526
imp 355 23407
spec 23408 1 2396
mp 355 23409 2396
spec 377 17 6819
spec 224 183 14217
mp 13883 23412 2396
mp 23405 23413 2396
mp 413 23411 23414
mp 390 23410 23415
mp 394 23406 23416
mp 23384 2396 23417
intro 23418
= 64 23375
spec 23382 5 2396
= 3287 23380
subst 1041 1 183 2396 4172
* 1 409
= 414 23424
spec 66 183 2396
spec 23425 5 23426
subst 23422 183 1 23423 23427
mp 23420 23421 23428
intro 23429
mp 23384 2396 23430
intro 23431
mp 23405 23419 23432
intro 23433
dne 23434
intro 23435
intro 23436
gen 23437
mp 23387 2396 23438
= 8 23375
imp 23440 89
all 23441
imp 23442 89
spec 5243 1 5244
spec 4904 14015 23444
mp 136 23445 2396
spec 385 1 2396
spec 384 6 23447
mp 8027 23448 23402
mp 23443 23446 23449
mp 23391 23439 23450
intro 23451
mp 23394 23404 23452
intro 23453
mp 23397 23398 23454
intro 23455
intro 23456
mp 136 2396 2396
intro 23458
intro 23459
mp 399 2396 23460
intro 23461
dne 23462
mp 136 23457 23463
intro 23464
mp 397 2396 2396
intro 23466
intro 23467
mp 399 2396 23468
intro 23469
dne 23470
mp 397 23465 23471
intro 23472
mp 400 2396 2396
intro 23474
intro 23475
mp 402 2396 23476
intro 23477
dne 23478
mp 400 23473 23479
intro 23480
mp 402 2396 17359
intro 23482
dne 23483
mp 355 23481 23484
intro 23485
mp 403 23486 2396
mp 23374 2396 23487
intro 23488
gen 23489
mp 405 2396 23490
intro 23491
dne 23492
intro 23493
gen 23494
mp 23310 23359 23495
gen 23496
mp 408 23297 23497
intro 23498
+ 6052 1
= 23500 69
imp 23501 89
all 23502
imp 23503 89
= 25 6052
imp 23505 89
all 23506
imp 23507 89
= 128 20070
imp 23509 89
all 23510
imp 23511 89
+ 20070 1
= 23513 5
imp 23514 89
all 23515
imp 23516 89
imp 23517 136
imp 23512 23518
spec 4905 10715 4906
spec 23519 59 23520
= 5 10715
spec 18671 10715 18672
= 1 6052
refl 10715
law 23525
subst 23524 10715 5 12843 23526
mp 23522 23523 23527
mp 23508 23521 23528
= 23513 163
imp 23530 89
all 23531
imp 23532 89
imp 355 23533
imp 6712 23534
= 162 1799
imp 23536 89
all 23537
imp 23538 89
imp 123 23539
imp 13021 23540
all 23541
spec 12949 5 12950
spec 23542 51 23543
spec 23535 1 23544
mp 3227 23545 3259
mp 355 23546 2396
mp 23504 23529 23547
intro 23548
gen 23549
gen 23550
mp 386 23499 23551
intro 23552
+ 2516 1
= 23554 2514
imp 23555 89
all 23556
imp 23557 89
= 10674 18
imp 23559 89
all 23560
imp 23561 89
imp 23562 4902
all 23563
spec 181 5 2396
spec 23564 1 23565
spec 179 51 23566
= 184 2514
imp 23568 89
all 23569
imp 23570 89
= 23554 183
imp 23572 89
all 23573
imp 23574 89
+ 10510 1
= 23576 409
imp 23577 89
all 23578
imp 23579 89
= 23576 5
imp 23581 89
all 23582
imp 23583 89
imp 2419 23584
imp 23580 23585
+ 10512 1
= 23587 17
imp 23588 89
all 23589
imp 23590 89
= 23587 5
imp 23592 89
all 23593
imp 23594 89
imp 123 23595
imp 23591 23596
all 23597
spec 140 2514 2396
spec 23598 6 23599
spec 23586 4607 23600
= 2514 6
imp 2658 23584
spec 125 2514 2396
spec 23603 6 23604
subst 23246 6 2490 2675 23248
subst 2658 2490 6 23606 2521
mp 23602 23605 23607
mp 23575 23601 23608
= 7 2514
imp 23610 89
all 23611
imp 23612 89
spec 12769 4607 12770
mp 188 23614 2396
= 208 4607
spec 13322 4607 13323
subst 13329 4607 246 13328 13341
subst 13321 246 4607 23618 13350
mp 23616 23617 23619
mp 23613 23615 23620
mp 23571 23609 23621
mp 23558 23567 23622
intro 23623
gen 23624
gen 23625
mp 379 23553 23626
intro 23627
= 1801 459
imp 23629 89
all 23630
imp 23631 89
* 127 64
= 23633 69
spec 23630 64 2396
* 142 5863
= 23636 1
* 364 5
* 1799 17
= 23639 3287
refl 23638
law 23641
subst 23640 364 17 2396 23642
= 1 23639
spec 6645 5 6646
subst 23644 23638 23633 23645 23642
subst 23637 23638 69 23643 23646
mp 23634 23635 23647
intro 23648
mp 23632 2396 23649
intro 23650
gen 23651
mp 367 2396 23652
intro 23653
dne 23654
intro 23655
gen 23656
gen 23657
gen 23658
mp 376 23628 23659
intro 23660
+ 1239 1
= 23662 69
imp 23663 89
all 23664
imp 23665 89
= 23662 5
imp 23667 89
all 23668
imp 23669 89
imp 23670 355
imp 1243 23671
spec 4538 1239 4539
spec 23672 59 23673
= 51 1239
imp 11614 355
spec 125 51 2396
spec 23676 1239 23677
mp 23675 23678 14135
mp 1243 23674 23679
= 23662 163
imp 23681 89
all 23682
imp 23683 89
imp 355 23684
imp 603 23685
= 2701 1799
imp 23687 89
all 23688
imp 23689 89
imp 123 23690
imp 470 23691
all 23692
spec 2771 5 2772
spec 23693 51 23694
spec 23686 1 23695
mp 284 23696 2396
mp 355 23697 2396
mp 23666 23680 23698
intro 23699
intro 23700
gen 23701
gen 23702
mp 363 23661 23703
intro 23704
gen 8033
mp 351 23705 23706
intro 23707
= 0 254
imp 23709 89
all 23710
imp 23711 89
imp 23712 89
imp 252 23713
imp 23714 89
imp 6152 89
imp 284 23716
imp 23717 89
= 0 304
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
imp 302 23723
imp 23724 89
imp 23718 23725
imp 23718 89
= 0 318
imp 23728 89
all 23729
imp 23730 89
imp 23731 89
imp 317 23732
imp 23733 89
imp 23727 23734
imp 23735 89
imp 23726 23736
imp 23737 89
imp 17417 23738
imp 265 23739
all 23740
all 23741
imp 23715 89
imp 23742 23743
imp 23744 89
imp 23745 89
imp 23715 23746
imp 23747 89
imp 23748 89
all 23749
imp 23750 89
spec 343 0 2396
* 51 0
s 23753
= 246 23754
imp 23755 89
all 23756
imp 23757 89
* 1 23754
+ 23759 0
= 0 23760
imp 23761 89
all 23762
imp 23763 89
imp 23764 89
imp 23758 23765
imp 23766 89
* 183 0
s 23768
= 7 23769
imp 23770 89
all 23771
imp 23772 89
* 1 23769
+ 23774 5
= 0 23775
imp 23776 89
all 23777
imp 23778 89
imp 23779 89
imp 23773 23780
imp 23781 89
* 296 0
s 23783
= 295 23784
imp 23785 89
all 23786
imp 23787 89
* 1 23784
+ 23789 293
= 0 23790
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
imp 23788 23795
imp 23796 89
imp 903 23797
= 7 23784
imp 23799 89
all 23800
imp 23801 89
+ 23789 5
= 0 23803
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
imp 23802 23808
imp 23809 89
imp 904 23810
imp 23811 89
imp 23798 23812
imp 23813 89
imp 23782 23814
imp 265 23815
all 23816
all 23817
imp 23767 89
imp 23818 23819
imp 23820 89
imp 23821 89
imp 23767 23822
imp 23823 89
spec 23749 0 2396
= 2610 23754
spec 23756 0 2396
= 1 23754
= 23754 208
mul0 51
law 23830
refl 23754
law 23832
subst 23829 23753 0 23831 23833
subst 23828 23754 51 23834 23833
subst 14131 51 23754 23835 2614
mp 23826 23827 23836
intro 23837
mp 23758 2396 23838
* 0 23754
+ 23840 0
= 0 23841
spec 23762 0 2396
= 1 23841
= 23841 1
= 23841 12459
= 23840 1
* 0 51
spec 49 51 2396
= 23840 48
refl 23840
law 23851
subst 23850 23754 51 23834 23852
subst 23847 23848 0 23849 23853
refl 23841
law 23855
subst 23846 23840 0 23854 23856
subst 23845 14116 0 14118 23857
subst 23844 23841 0 23858 23856
mp 23842 23843 23859
intro 23860
mp 23764 23839 23861
intro 23862
mp 23767 2396 23863
mp 23818 2396 15436
mp 23767 23865 23863
intro 23866
mp 23821 23864 23867
intro 23868
mp 23824 23825 23869
intro 23870
mp 23751 23752 23871
intro 23872
gen 23873
mp 346 23708 23874
intro 23875
= 236 235
= 235 6504
imp 23878 5540
imp 12924 23879
= 6504 236
imp 23881 1910
imp 4902 23882
all 23883
spec 241 5 2396
spec 23884 17 23885
spec 23880 1 23886
mp 485 23887 12959
* 127 6
= 1 23889
refl 235
law 23891
subst 23890 235 236 2396 23892
mp 23877 23888 23893
subst 1387 5 17 23894 4662
mp 37 2396 23895
intro 23896
= 6504 235
imp 23898 11037
imp 147 23899
= 5571 236
imp 23901 7488
imp 5236 23902
all 23903
spec 241 17 2396
spec 23904 5 23905
spec 23900 1 23906
mp 132 23907 2396
mp 237 23908 2396
mp 37 2396 23909
intro 23910
mp 12954 23897 23911
intro 23912
dne 23913
intro 23914
gen 23915
gen 23916
gen 23917
mp 245 23876 23918
intro 23919
= 14015 0
= 142 143
= 1 13657
refl 7218
law 23924
subst 23923 7218 127 7220 23925
subst 23922 0 1 4173 23926
subst 11038 128 17 2396 23927
intro 23928
= 23242 0
= 19908 0
imp 23931 206
spec 233 64 2396
spec 23932 1 23933
+ 5863 5
= 23935 1
= 1 23375
mulS 1 5
law 23938
refl 14015
law 23940
subst 23937 14015 23242 23939 23941
subst 23936 14015 0 2396 23942
mp 23930 23934 23943
mp 206 23929 23944
intro 23945
+ 23889 14015
+ 23889 0
= 23947 23948
+ 1 23375
= 23950 12459
= 23375 0
imp 23951 23952
+ 1 23380
= 23954 13
= 23380 5
imp 23955 23956
all 23957
spec 46 14015 2396
spec 23958 0 23959
spec 23953 23889 23960
* 142 183
+ 23962 23375
= 23963 1
* 128 6
* 3238 183
= 23966 1
* 17 6
* 127 183
= 23969 1
+ 23962 0
= 1 23971
add0 23889
law 23973
refl 23948
law 23975
subst 23972 23948 23889 23974 23976
= 1 23962
refl 23889
law 23979
subst 23978 23889 23968 2396 23980
subst 23970 23889 23948 23977 23981
* 1 183
= 23966 23983
refl 23965
law 23985
subst 23984 128 17 2396 23986
subst 23967 23968 23948 23982 23987
+ 5676 127
+ 64 23989
+ 1 23990
= 1 23966
* 5126 2490
* 3677 2640
= 23994 1
+ 1 64
+ 23996 23989
+ 21871 1
+ 5 19908
= 23998 23999
spec 22 64 19254
spec 24000 23989 24001
* 1 2490
* 127 2490
+ 24003 24004
* 5 2640
* 142 2640
+ 24006 24007
= 24008 1
+ 23996 24004
+ 21871 24007
= 24011 23998
= 24007 1
+ 127 5676
spec 8496 5676 8497
+ 20070 163
+ 5604 161
= 24017 1
+ 127 163
+ 142 161
= 24020 143
refl 24019
law 24022
subst 24021 163 5676 5692 24023
= 24017 5696
spec 53 127 2396
refl 24016
law 24027
subst 24025 20070 127 24026 24028
subst 24018 24019 24014 24024 24029
* 142 246
+ 5604 1801
= 24031 24032
spec 5708 51 5709
spec 24033 5 24034
subst 24013 24016 24014 24030 24035
subst 24013 24014 23989 24015 24036
refl 24010
law 24038
subst 24012 24004 23989 24037 24039
+ 1 24007
= 24008 24041
= 24006 1
+ 52 64
+ 10715 5863
+ 1 5863
= 24045 24046
refl 24044
law 24048
subst 24047 52 1 10733 24049
spec 10740 5 10741
subst 24043 24044 23996 24050 24051
refl 24005
law 24053
subst 24042 24003 23996 24052 24054
subst 24009 24010 23997 24040 24055
* 3677 1
+ 59 1801
= 24057 24058
spec 79 127 19375
spec 24059 2490 24060
subst 23995 24005 23997 24056 24061
subst 23995 23997 23991 24002 24062
* 5126 6
* 3677 183
= 24065 24057
refl 24064
law 24067
subst 24066 6 2490 2675 24068
spec 8496 1 8497
subst 23984 128 5126 24070 23986
subst 23967 24064 23993 24069 24071
subst 23967 23993 23991 24063 24072
subst 23992 23965 23991 24073 23986
+ 23989 23996
+ 2031 142
+ 24076 21871
= 24077 1
+ 64 127
+ 1 24079
+ 5676 24080
+ 5863 142
+ 5 24082
+ 2031 24083
= 24084 1
+ 5676 24079
+ 1 24086
+ 2031 24082
+ 5 24088
= 24089 8
+ 2031 19908
+ 5863 5687
= 24091 24092
spec 22050 64 22051
spec 24093 127 24094
refl 24087
law 24096
subst 24090 24086 23990 24095 24097
spec 22050 1 22051
spec 21137 24079 24099
subst 24085 24087 23991 24098 24100
+ 127 23996
+ 5676 24102
+ 142 21871
+ 2031 24104
= 24105 5687
= 24104 1
+ 127 64
+ 1 24108
+ 142 5863
+ 5 24110
= 24111 8
spec 8496 64 8497
refl 24109
law 24114
subst 24112 24108 24079 24113 24115
spec 10660 64 19684
subst 24107 24109 24080 24116 24117
refl 24103
law 24119
subst 24106 24102 24080 24118 24120
+ 24076 1
+ 2031 143
= 24122 24123
+ 5741 5
+ 24125 1
= 24126 22046
all 24127
spec 23 5676 2396
spec 24128 127 24129
spec 24124 23996 24130
subst 24078 24103 24081 24121 24131
subst 24078 24081 23991 24101 24132
+ 23989 14015
+ 24076 23375
= 24135 24122
= 23375 1
= 23375 59
subst 24138 6 2490 2675 23941
subst 24137 24003 23996 24052 24139
refl 24134
law 24141
subst 24136 14015 23996 24140 24142
= 23963 23950
= 23962 1
= 23962 1801
subst 24146 6 2490 2675 23980
subst 24145 24004 23989 24037 24147
refl 23947
law 24149
subst 24144 23889 23989 24148 24150
subst 23964 24134 24075 24143 24151
subst 23964 24075 23991 24133 24152
subst 23964 23991 23965 24074 24153
subst 23964 23965 23948 23988 24154
mp 23949 23961 24155
mp 23921 23946 24156
mp 11037 2396 24157
intro 24158
gen 24159
mp 131 2396 24160
intro 24161
dne 24162
intro 24163
intro 24164
gen 24165
gen 24166
gen 24167
mp 242 23920 24168
intro 24169
+ 5 208
= 24171 0
= 208 0
imp 24172 24173
imp 232 24174
all 24175
= 12459 0
imp 24177 4190
ind 232
mp 24178 24179 4194
= 9 0
nz 8
law 24182
= 16317 1
+ 17 6
= 1 24185
addS 5 1
law 24187
refl 24171
law 24189
subst 24186 24171 9 24188 24190
subst 24184 24171 0 2396 24191
mp 24181 24183 24192
intro 24193
dne 24194
intro 24195
intro 24196
gen 24197
mp 24176 24180 24198
gen 24199
mp 234 24170 24200
intro 24201
spec 2451 5 2464
spec 14957 1 14958
mp 123 24204 2396
mp 202 24205 2396
mp 201 24203 24206
mp 219 24207 2396
mp 13235 13236 24208
intro 24209
dne 24210
intro 24211
intro 24212
gen 24213
gen 24214
mp 230 24202 24215
intro 24216
mp 207 23004 2396
spec 1318 1 2396
+ 671 5
= 24220 1
= 1 148
refl 150
law 24223
subst 24222 150 17 2396 24224
subst 1690 17 150 24225 4464
= 24220 143
+ 51 5126
+ 127 208
+ 142 6
= 1 24230
= 24230 1
+ 142 2490
= 24233 1
+ 51 3238
= 24235 246
refl 10656
law 24237
subst 24236 128 5126 24070 24238
spec 10565 1 10571
subst 24234 10656 24228 24239 24240
= 24230 143
refl 24229
law 24243
subst 24242 208 246 13350 24244
subst 24232 10655 24228 24241 24245
subst 24231 24229 24228 24246 24244
+ 10507 1
+ 10653 5
= 24249 1
+ 10653 1
= 24251 10564
spec 2559 127 2560
spec 24252 1 24253
subst 24250 10656 24228 24239 24254
= 24220 13
refl 775
law 24257
subst 24256 409 10507 13669 24258
subst 24221 24248 24228 24255 24259
subst 24221 24228 24229 24247 24260
subst 24227 208 5 9509 24261
subst 24221 150 17 24226 24262
mp 2446 24219 24263
intro 24264
mp 1320 2396 24265
intro 24266
gen 24267
mp 211 24218 24268
intro 24269
dne 24270
mp 2449 2396 24271
intro 24272
= 127 128
= 1 7218
refl 2661
law 24276
subst 24275 2661 17 10325 24277
subst 24274 0 1 4173 24278
subst 4757 25 5 2396 24279
mp 37 2396 24280
intro 24281
dne 24282
mp 2449 2396 24283
intro 24284
mp 207 24273 24285
intro 24286
dne 24287
mp 2449 2396 24288
intro 24289
gen 24290
mp 122 2396 24291
intro 24292
dne 24293
intro 24294
intro 24295
gen 24296
gen 24297
mp 226 24217 24298
intro 24299
= 8 183
imp 24301 89
all 24302
imp 24303 89
imp 1247 24304
all 24305
imp 221 24306
all 24307
imp 112 89
imp 24309 1521
all 24310
ind 221
mp 112 2396 7941
intro 24313
dne 24314
intro 24315
gen 24316
mp 24311 24312 24317
spec 189 17 3027
spec 12956 1 2396
imp 745 7690
spec 190 17 2396
spec 24321 1 24322
mp 136 24323 2396
subst 2459 208 5 9509 24324
mp 2449 2396 24325
intro 24326
mp 398 24320 24327
mp 390 24319 24328
subst 23363 208 5 9509 24329
mp 6742 2396 24330
intro 24331
gen 24332
mp 211 24218 24333
intro 24334
dne 24335
mp 24304 2396 24336
intro 24337
spec 112 6 2396
subst 13883 0 1 4173 24339
mp 24304 2396 24340
intro 24341
mp 207 24338 24342
intro 24343
dne 24344
intro 24345
gen 24346
intro 24347
gen 24348
mp 24308 24318 24349
mp 222 24300 24350
intro 24351
imp 24173 89
= 6 208
imp 24354 89
all 24355
imp 24356 89
imp 24353 24357
imp 213 24358
all 24359
imp 4190 89
= 0 208
imp 24362 89
all 24363
imp 24364 89
imp 24361 24365
ind 213
mp 4190 2396 4193
intro 24368
dne 24369
intro 24370
mp 24366 24367 24371
= 208 208
spec 24355 1 2396
refl 208
law 24375
mp 24373 24374 24376
intro 24377
intro 24378
intro 24379
gen 24380
mp 24360 24372 24381
mp 214 24352 24382
intro 24383
mp 201 24203 2396
spec 124 5 2712
mp 1041 24386 5213
mp 219 24385 24387
mp 13235 13236 24388
intro 24389
intro 24390
gen 24391
gen 24392
mp 205 24384 24393
intro 24394
nz 1
law 24396
= 24171 2659
+ 1 6
= 24399 12459
= 6 0
imp 24400 24401
+ 1 183
= 24403 13
= 183 5
imp 24404 24405
all 24406
spec 46 208 2396
spec 24407 0 24408
spec 24402 5 24409
= 24185 1
= 1 2661
refl 2659
law 24413
subst 24412 2659 5 2665 24414
subst 21641 5 2659 24415 2396
+ 17 2490
= 24417 1
spec 2527 1 2533
subst 24418 2557 21638 21648 24419
= 24185 25
subst 24421 208 246 13350 24190
subst 24411 20663 21638 24420 24422
subst 24411 21638 7 21656 24423
subst 24411 7 2659 24416 24424
mp 24398 24410 24425
mp 24173 24397 24426
mp 89 2396 24427
intro 24428
gen 24429
mp 194 2396 24430
intro 24431
dne 24432
intro 24433
gen 24434
mp 197 24395 24435
intro 24436
spec 7725 1 2396
+ 409 5
= 24439 208
= 1 150
refl 25
law 24442
subst 24441 25 5 2396 24443
subst 1387 5 25 24444 4662
= 24439 1
+ 51 42
s 25
= 1 10498
= 10498 1
+ 42 51
= 10504 1
+ 1 2640
spec 20664 17 20666
+ 1 2516
= 10511 8
refl 24455
law 24457
subst 24456 2516 2640 21994 24458
+ 5119 1
= 24460 2529
spec 22 17 19254
spec 24461 51 24462
subst 24452 24455 24453 24459 24463
subst 24452 24453 24447 24454 24464
s 42
= 1 10504
+ 42 0
s 24468
= 10532 208
add0 42
law 24471
refl 24469
law 24473
subst 24470 24468 42 24472 24474
addS 42 0
law 24476
subst 24452 24469 24466 24475 24477
refl 24451
law 24479
subst 24467 24451 24466 24478 24480
= 10498 208
refl 24448
law 24483
subst 24482 25 42 8913 24484
subst 24450 24466 24451 24481 24485
subst 24450 24451 24447 24465 24486
subst 24449 24448 24447 24487 24484
+ 10507 5
= 24489 1
= 10557 246
refl 2526
law 24492
subst 24491 25 42 8913 24493
= 24248 10656
spec 2559 17 2560
spec 24495 1 24496
subst 24490 2526 24447 24494 24497
= 24439 13
refl 184
law 24500
subst 24499 183 2640 22007 24501
subst 24446 2643 24447 24498 24502
subst 24446 24447 24448 24488 24503
subst 24440 25 5 24445 24504
mp 185 24438 24505
intro 24506
mp 7727 2396 24507
intro 24508
gen 24509
mp 122 2396 24510
intro 24511
dne 24512
intro 24513
gen 24514
gen 24515
mp 191 24437 24516
intro 24517
spec 145 1 2396
+ 128 5
= 24520 18
= 10674 128
= 3238 127
imp 24522 24523
= 16908 8
= 16907 5
imp 24525 24526
all 24527
spec 40 128 2396
spec 24528 17 24529
spec 24524 5 24530
+ 3238 17
= 24532 1
+ 1 5119
+ 148 5
= 1 24535
= 24535 1
+ 9173 5
= 24538 1
+ 5 5126
spec 32 127 19541
+ 17 3238
= 24542 25
refl 2529
law 24544
subst 24543 128 5126 24070 24545
spec 10521 1 10525
subst 24539 2529 24540 24546 24547
subst 24539 24540 24534 24541 24548
= 24535 13
refl 174
law 24551
subst 24550 150 5119 9198 24552
subst 24537 24460 24534 24549 24553
subst 24536 174 24534 24554 24552
+ 5126 5
+ 3677 17
= 24557 1
+ 1 150
+ 5 148
= 24560 8
refl 24559
law 24562
subst 24561 150 5119 9198 24563
+ 3677 1
= 24565 10659
spec 22 127 19254
spec 24566 5 24567
subst 24558 24559 24534 24564 24568
= 24532 42
refl 24520
law 24571
subst 24570 128 5126 24070 24572
subst 24533 24556 24534 24569 24573
subst 24533 24534 174 24555 24574
subst 24533 174 18 2396 24575
mp 24521 24531 24576
mp 129 24519 24577
intro 24578
mp 147 2396 24579
intro 24580
gen 24581
mp 177 2396 24582
intro 24583
dne 24584
intro 24585
gen 24586
gen 24587
gen 24588
mp 182 24518 24589
intro 24590
= 13570 161
imp 24592 89
all 24593
imp 24594 89
= 13582 5578
imp 24596 89
all 24597
imp 24598 89
+ 5676 1801
+ 5578 24600
= 24601 161
spec 24597 24600 2396
+ 2031 64
+ 13436 24604
= 24605 5887
= 1 19106
refl 585
law 24608
subst 24607 585 142 2396 24609
subst 3873 142 585 24610 7847
* 19106 5
+ 2031 24612
+ 13436 24613
* 19106 1
= 24614 24615
= 1 3238
refl 128
law 24618
subst 24617 128 17 2396 24619
subst 1690 17 128 24620 4464
= 24614 1
+ 5676 5741
+ 5663 24623
+ 64 24624
* 585 128
* 19106 3238
= 1 24627
= 24627 1
+ 5 285
* 24630 5126
+ 17 622
* 24632 3677
= 24633 1
+ 64 5676
+ 5663 5741
+ 24635 24636
+ 5863 2031
+ 8628 6207
+ 24638 24639
= 24640 1
+ 5676 24636
+ 64 24642
+ 2031 24639
+ 5863 24644
= 24645 19908
+ 2031 19186
+ 8628 5687
= 24647 24648
spec 22050 5663 22051
spec 24649 5741 24650
refl 24643
law 24652
subst 24646 24642 24624 24651 24653
+ 24638 1
= 24655 24092
spec 20017 5676 20018
spec 24656 24636 24657
subst 24641 24643 24625 24654 24658
* 5 5126
* 285 5126
+ 24660 24661
* 17 3677
* 622 3677
+ 24663 24664
= 24665 1
+ 24635 24661
+ 24638 24664
= 24668 24655
= 24664 1
+ 1768 5578
+ 5626 13436
= 24672 1
+ 5663 5578
+ 8628 13436
= 24675 19186
spec 19745 127 19746
refl 24674
law 24678
subst 24676 5578 5741 24677 24679
+ 1 13436
= 24672 24681
refl 24671
law 24683
subst 24682 1768 5663 19747 24684
subst 24673 24674 24636 24680 24685
spec 11558 1 11559
spec 5629 127 24687
subst 24670 24671 24636 24686 24688
refl 24667
law 24690
subst 24669 24661 24636 24689 24691
+ 1 24664
= 24665 24693
= 24663 1
+ 59 5676
+ 69 2031
= 24697 13488
refl 24696
law 24699
subst 24698 59 64 12822 24700
spec 19319 1 19320
spec 72 127 24702
subst 24695 24696 24635 24701 24703
refl 24662
law 24705
subst 24694 24660 24635 24704 24706
subst 24666 24667 24637 24692 24707
* 24632 1
+ 70 5627
= 24709 24710
spec 5902 285 5903
spec 24711 5126 24712
subst 24634 24662 24637 24708 24713
subst 24634 24637 24625 24659 24714
* 24630 128
* 24632 3238
= 24717 24709
refl 24716
law 24719
subst 24718 128 5126 24070 24720
* 1 3238
= 24627 24722
spec 4791 5 4792
refl 24626
law 24725
subst 24723 585 24630 24724 24726
subst 24629 24716 24631 24721 24727
subst 24629 24631 24625 24715 24728
subst 24628 24626 24625 24729 24726
+ 5663 5676
+ 64 24731
+ 5741 24732
+ 8628 2031
+ 5863 24734
+ 6207 24735
= 24736 1
+ 5741 24731
+ 64 24738
+ 6207 24734
+ 5863 24740
= 24741 19908
= 24740 1
+ 5741 5676
+ 5663 24744
+ 6207 2031
+ 8628 24746
= 24747 19186
+ 6207 1
+ 1 6207
= 24749 24750
spec 15 5741 2396
spec 24751 5676 24752
refl 24745
law 24754
subst 24748 24744 24623 24753 24755
+ 6207 19186
+ 8628 24749
= 24757 24758
+ 6318 8
+ 6318 1
+ 5 24761
= 24760 24762
all 24763
spec 34 5741 2396
spec 24764 5663 24765
spec 24759 5676 24766
subst 24743 24745 24624 24756 24767
refl 24739
law 24769
subst 24742 24738 24624 24768 24770
+ 6207 19908
+ 5863 24749
= 24772 24773
spec 24764 64 24765
spec 24774 24731 24775
subst 24737 24739 24625 24771 24776
* 585 1
+ 5676 24778
+ 5741 24779
+ 6207 24613
= 24781 24749
= 24613 1
+ 64 5663
+ 5676 24784
+ 5863 8628
+ 2031 24786
= 24787 1
+ 5676 5663
+ 64 24789
+ 2031 8628
+ 5863 24791
= 24792 19908
spec 13489 5663 13490
refl 24790
law 24795
subst 24793 24789 24731 24794 24796
spec 24093 5663 24094
subst 24788 24790 24732 24797 24798
= 24613 5687
= 24612 1
* 24630 1
* 24632 5
= 24803 1
+ 59 1768
+ 69 5626
= 24806 1
+ 64 1768
+ 5863 5626
= 24809 19908
refl 24808
law 24811
subst 24810 1768 5663 19747 24812
= 24806 11527
refl 24805
law 24815
subst 24814 59 64 12822 24816
subst 24807 24808 24784 24813 24817
spec 24711 1 24712
subst 24804 24805 24784 24818 24819
= 24612 64
refl 24778
law 24822
subst 24821 585 24630 24724 24823
subst 24801 24802 24784 24820 24824
refl 24779
law 24826
subst 24800 24778 24784 24825 24827
subst 24783 24785 24732 24799 24828
refl 24780
law 24830
subst 24782 24779 24732 24829 24831
+ 1 24613
= 24614 24833
+ 5578 24779
refl 24835
law 24836
subst 24834 5578 5741 24677 24837
subst 24622 24780 24733 24832 24838
subst 24622 24733 24625 24777 24839
subst 24622 24625 24626 24730 24840
subst 24616 128 17 24621 24841
subst 24606 585 142 24611 24842
mp 24602 24603 24843
intro 24844
mp 24599 2396 24845
intro 24846
gen 24847
mp 131 2396 24848
intro 24849
dne 24850
mp 24595 2396 24851
intro 24852
gen 24853
mp 146 2396 24854
intro 24855
dne 24856
intro 24857
intro 24858
gen 24859
gen 24860
gen 24861
gen 24862
mp 173 24591 24863
intro 24864
+ 10484 1
= 24866 148
imp 24867 89
all 24868
imp 24869 89
+ 1577 1
= 24871 10484
imp 24872 89
all 24873
imp 24874 89
+ 10484 8
= 24876 148
spec 24873 8 2396
+ 1577 18
= 24879 5126
+ 19106 1
= 24879 24881
= 24879 1
+ 5 10593
+ 1 24884
+ 585 128
+ 19106 3238
= 1 24887
= 24887 1
+ 24630 5126
+ 24632 3677
= 24891 1
+ 1 10593
+ 5 24893
spec 32 10593 19541
+ 285 5126
+ 5 24896
+ 622 3677
+ 17 24898
= 24899 25
= 24898 1
+ 1 10484
+ 5 1577
= 24903 8
spec 4791 127 4792
refl 24902
law 24906
subst 24904 10484 10593 24905 24907
spec 4803 1 4804
spec 8868 127 24909
subst 24901 24902 24893 24908 24910
refl 24897
law 24912
subst 24900 24896 24893 24911 24913
+ 24632 1
+ 17 4624
= 24915 24916
spec 10523 285 10524
spec 24917 5126 24918
subst 24892 24897 24894 24914 24919
subst 24892 24894 24885 24895 24920
+ 24630 128
+ 24632 3238
= 24923 24915
refl 24922
law 24925
subst 24924 128 5126 24070 24926
+ 1 3238
= 24887 24928
refl 24886
law 24930
subst 24929 585 24630 24724 24931
subst 24889 24922 24890 24927 24932
subst 24889 24890 24885 24921 24933
subst 24888 24886 24885 24934 24931
+ 10593 13
+ 142 622
+ 24937 293
= 24938 1
+ 1 24630
+ 127 24940
+ 5 24632
+ 142 24942
= 24943 1
+ 127 24630
+ 1 24945
+ 142 24632
+ 5 24947
= 24948 8
+ 142 25
= 24950 10520
spec 10569 5 10570
spec 24951 285 24952
refl 24946
law 24954
subst 24949 24945 24884 24953 24955
spec 10660 24630 19684
subst 24944 24946 24885 24956 24957
+ 285 13
+ 127 24959
+ 622 293
+ 142 24961
= 24962 143
= 24961 1
+ 1 585
+ 5 19106
= 24966 8
refl 24965
law 24968
subst 24967 585 24630 24724 24969
spec 8868 5 24909
subst 24964 24965 24940 24970 24971
refl 24960
law 24973
subst 24963 24959 24940 24972 24974
+ 24937 1
+ 142 4624
= 24976 24977
= 11289 10566
all 24979
spec 23 127 2396
spec 24980 285 24981
spec 24978 13 24982
subst 24939 24960 24941 24975 24983
subst 24939 24941 24885 24958 24984
+ 10593 8
+ 24937 18
= 24987 24976
refl 24986
law 24989
subst 24988 8 13 9354 24990
+ 1 18
= 24879 24992
refl 24876
law 24994
subst 24993 10484 10593 24905 24995
subst 24883 24986 24936 24991 24996
subst 24883 24936 24885 24985 24997
subst 24883 24885 24886 24935 24998
subst 24882 128 17 24621 24999
subst 24880 585 142 24611 25000
mp 24877 24878 25001
intro 25002
mp 24875 2396 25003
intro 25004
gen 25005
mp 131 2396 25006
intro 25007
dne 25008
mp 24870 2396 25009
intro 25010
gen 25011
mp 146 2396 25012
intro 25013
dne 25014
intro 25015
intro 25016
gen 25017
gen 25018
gen 25019
gen 25020
mp 160 24865 25021
intro 25022
= 10658 17
spec 7708 8 2396
+ 285 18
= 25026 1
= 25026 13
= 1 16907
subst 25029 3238 127 2396 17033
refl 127
law 25031
subst 3862 127 3238 25030 25032
+ 1 3677
+ 16907 5
= 1 25035
= 25035 1
+ 17195 5
= 25038 1
+ 5 7834
spec 32 142 19541
+ 17 585
= 25042 25
spec 8620 1 8621
refl 10659
law 25045
subst 25043 143 7834 25044 25046
+ 17195 1
+ 17 5232
= 25048 25049
spec 10523 142 10524
spec 25050 1 25051
subst 25039 10659 25040 25047 25052
subst 25039 25040 25034 25041 25053
= 25035 13
spec 8620 5 8621
refl 10674
law 25057
subst 25055 3238 3677 25056 25058
subst 25037 24565 25034 25054 25059
subst 25036 10674 25034 25060 25058
+ 142 13
+ 285 293
= 25063 1
+ 5 16907
= 25065 8
refl 24928
law 25067
subst 25066 3238 3677 25056 25068
spec 8869 1 8870
spec 10568 5 25070
subst 25064 24928 25034 25069 25071
= 25026 5232
refl 10658
law 25074
subst 25073 8 13 9354 25075
subst 25027 25062 25034 25072 25076
subst 25027 25034 10674 25061 25077
subst 25028 3238 127 25033 25078
subst 25027 128 17 24621 25079
mp 25024 25025 25080
intro 25081
mp 7710 2396 25082
intro 25083
gen 25084
mp 131 2396 25085
intro 25086
dne 25087
mp 4902 2396 25088
intro 25089
gen 25090
mp 131 2396 25091
intro 25092
dne 25093
intro 25094
intro 25095
gen 25096
gen 25097
gen 25098
mp 141 25023 25099
intro 25100
= 2659 1
spec 121 0 2396
= 2661 1
subst 25104 5 1 2396 2665
mp 25102 25103 25105
intro 25106
intro 25107
gen 25108
gen 25109
mp 126 25101 25110
intro 25111
= 4607 208
spec 115 51 2396
= 1 6
subst 25115 208 246 13350 24376
subst 9649 246 208 25116 13328
mp 25113 25114 25117
intro 25118
gen 25119
mp 118 25112 25120
intro 25121
spec 110 1 2396
mp 3 25123 7420
intro 25124
gen 25125
mp 113 25122 25126
intro 25127
= 12459 1
spec 105 0 2396
mp 25129 25130 13333
intro 25131
gen 25132
mp 108 25128 25133
intro 25134
* 1 0
= 25136 0
spec 100 0 2396
mul0 1
law 25139
mp 25137 25138 25140
intro 25141
gen 25142
mp 103 25135 25143
intro 25144
spec 95 1 2396
mp 56 25146 2715
intro 25147
gen 25148
mp 98 25145 25149
intro 25150
spec 90 51 2396
mp 53 25152 10733
intro 25153
gen 25154
mp 93 25151 25155
intro 25156
* 69 208
* 17 236
= 25158 25159
imp 84 25160
all 25161
* 59 0
* 5 25136
= 25163 25164
ind 84
* 69 0
= 25167 1
= 7207 70
= 1 7989
refl 25136
law 25171
subst 25170 25136 0 25140 25172
refl 7989
law 25174
subst 25169 0 25136 25173 25175
= 1 7207
mul0 5
law 25178
subst 25177 7989 0 25179 25175
subst 5559 7989 25164 25176 25180
mul0 59
law 25182
subst 25168 0 25164 25181 25183
mp 25165 25166 25184
* 459 6
= 25186 1
+ 82 69
* 459 5
+ 25189 459
= 25190 1
+ 83 69
+ 22265 459
= 25193 1
+ 59 5
* 17 25195
+ 69 17
* 127 25197
= 25198 364
= 1 23968
mulS 5 1
law 25201
refl 236
law 25203
subst 25200 236 25195 25202 25204
refl 25196
law 25206
subst 25199 25195 236 25205 25207
= 1 25198
* 127 1675
+ 22265 364
= 25210 25211
spec 20082 59 20083
spec 25212 5 25213
subst 25209 25196 25192 25214 25207
subst 25194 25196 25159 25208 25215
= 25190 21454
refl 25188
law 25218
subst 25217 82 83 2396 25219
subst 25191 25192 25159 25216 25220
mulS 69 1
law 25222
subst 25187 25188 25159 25221 25223
intro 25224
gen 25225
mp 25162 25185 25226
gen 25227
gen 25228
mp 87 25157 25229
intro 25230
* 4744 5
= 25232 1
* 1 18
* 5 4744
= 25235 1
+ 3287 64
+ 5676 5863
= 25238 1
+ 70 64
+ 163 5863
= 25241 7167
spec 66 1 2396
spec 65 5 25243
refl 25240
law 25245
subst 25242 64 59 25244 25246
= 25238 24046
spec 65 17 25243
refl 25237
law 25250
subst 25248 3287 70 25249 25251
subst 25239 25240 77 25247 25252
spec 10724 5 10726
subst 25236 25237 77 25253 25254
* 4744 1
* 1 4744
= 25256 25257
spec 66 18 2396
spec 25258 1 25259
subst 25233 25234 77 25255 25260
gen 25261
gen 25262
gen 25263
mp 81 25231 25264
intro 25265
* 17 24171
+ 69 235
= 25267 25268
imp 72 25269
all 25270
* 5 12459
+ 59 7989
= 25272 25273
ind 72
* 17 2659
= 25276 1
= 69 1
+ 59 0
+ 69 0
= 25280 1675
refl 25279
law 25282
subst 25281 0 7989 25180 25283
= 1 25280
add0 59
law 25286
subst 25285 25279 59 25287 25283
subst 25278 25279 25273 25284 25288
= 25276 70
refl 25272
law 25291
subst 25290 12459 1 13333 25292
subst 25277 59 25273 25289 25293
mp 25274 25275 25294
* 127 24185
= 25296 1
* 17 9
* 127 16317
= 25299 1
+ 68 17
* 127 18
+ 25302 127
= 25303 1
+ 71 17
+ 459 163
+ 25306 127
= 25307 1
+ 70 17
+ 69 25309
+ 163 127
+ 459 25311
= 25312 1864
mulS 17 1
law 25314
subst 23890 235 25309 25315 23892
refl 25310
law 25317
subst 25313 25309 235 25316 25318
+ 25306 1
+ 459 7167
= 25320 25321
+ 7473 1
+ 1895 8
= 25323 25324
all 25325
spec 23 69 2396
spec 25326 70 25327
spec 25322 17 25328
subst 25308 25310 25268 25319 25329
= 25303 5126
refl 25301
law 25332
subst 25331 68 71 2396 25333
subst 25304 25305 25268 25330 25334
mulS 17 8
law 25336
subst 25300 25301 25268 25335 25337
= 25296 364
refl 25267
law 25340
subst 25339 24171 9 24188 25341
subst 25297 25298 25268 25338 25342
intro 25343
gen 25344
mp 25271 25295 25345
gen 25346
gen 25347
mp 75 25266 25348
intro 25349
= 236 23022
imp 65 25351
all 25352
= 25136 48
ind 65
= 7989 1
subst 14333 48 0 14332 14335
subst 25356 0 48 25357 25140
mp 25354 25355 25358
= 23968 1
= 25197 1
+ 64 5
= 1 14967
spec 62 1 2396
spec 61 5 25364
refl 23022
law 25366
subst 25363 23022 25362 25365 25367
= 25197 42
refl 25195
law 25370
subst 25369 59 64 2396 25371
subst 25361 25362 23022 25368 25372
subst 25360 25195 23022 25373 25202
intro 25374
gen 25375
mp 25353 25359 25376
gen 25377
mp 67 25350 25378
intro 25379
* 6 208
+ 236 208
= 25381 25382
imp 61 25383
all 25384
+ 25136 0
= 23131 25386
ind 61
= 23135 1
+ 7989 0
= 1 25390
add0 25136
law 25392
refl 25386
law 25394
subst 25391 25386 25136 25393 25395
subst 5559 25136 25386 25396 25173
subst 25389 0 25386 25397 23139
mp 25387 25388 25398
* 183 6
= 25400 1
+ 1084 183
= 25402 1
+ 60 6
+ 69 5
+ 25405 183
= 25406 1
+ 60 5
s 25408
+ 25405 17
s 25410
= 25411 1
+ 25195 1
s 25413
+ 25197 5
s 25415
= 25416 1
+ 25195 208
+ 25197 6
= 25419 24399
refl 25418
law 25421
subst 25420 25195 236 25205 25422
= 1 25419
addS 25195 1
law 25425
subst 25424 25418 25414 25426 25422
subst 25417 25418 25382 25423 25427
= 25411 208
+ 25405 1
+ 1675 5
= 25430 25431
+ 555 1
+ 1864 5
= 25433 25434
all 25435
spec 29 59 2396
spec 25436 1 25437
spec 25432 5 25438
refl 25409
law 25440
subst 25429 25408 25413 25439 25441
subst 25412 25414 25382 25428 25442
addS 60 5
law 25444
subst 25407 25409 25382 25443 25445
= 25402 24403
subst 25447 58 60 2396 23255
subst 25403 25404 25382 25446 25448
mulS 6 1
law 25450
subst 25401 23253 25382 25449 25451
intro 25452
gen 25453
mp 25385 25399 25454
gen 25455
mp 63 25380 25456
intro 25457
* 51 208
= 25459 208
imp 56 25460
all 25461
= 23753 0
ind 56
mp 25463 25464 23831
* 51 6
= 25466 1
+ 55 51
+ 247 51
= 25469 1
+ 55 0
s 25471
+ 247 0
s 25473
= 25474 1
subst 13343 55 1 2396 13345
= 25474 208
add0 55
law 25478
refl 25472
law 25480
subst 25477 25471 55 25479 25481
subst 25475 13317 208 25476 25482
addS 55 0
law 25484
subst 25470 25472 208 25483 25485
mulS 51 1
law 25487
subst 25467 25468 208 25486 25488
intro 25489
gen 25490
mp 25462 25465 25491
mp 57 25458 25492
intro 25493
= 10715 1
+ 25136 1
+ 7989 5
= 25497 1
= 25497 13
refl 25496
law 25500
subst 25499 25136 0 25140 25501
subst 25498 2 1 7420 25502
mulS 1 0
law 25504
subst 25495 25496 1 25503 25505
gen 25506
mp 54 25494 25507
intro 25508
* 0 208
= 25510 0
imp 49 25511
all 25512
= 1233 0
ind 49
mp 25514 25515 14121
* 0 6
= 25517 1
+ 48 0
+ 7423 0
= 25520 1
add0 48
law 25522
subst 25521 48 0 2396 25523
mulS 0 1
law 25525
subst 25518 25519 0 25524 25526
intro 25527
gen 25528
mp 25513 25516 25529
mp 50 25509 25530
intro 25531
= 128 25
imp 25533 11037
= 143 8
imp 25535 7488
all 25536
spec 40 17 2396
spec 25537 5 25538
spec 25534 1 25539
= 150 1
spec 14 5 13327
subst 5120 13 8 25542 2396
subst 25541 42 8 25543 8913
mp 36 25540 25544
intro 25545
gen 25546
gen 25547
gen 25548
mp 47 25532 25549
intro 25550
+ 17 208
= 25552 24171
imp 25553 37
imp 38 25554
all 25555
= 2659 12459
imp 25557 119
ind 38
subst 25104 12459 1 13333 2396
subst 1911 2659 1 25560 24415
intro 25561
mp 25558 25559 25562
= 24448 9
inj 25 8
law 25565
= 10497 1
subst 25567 24171 9 24188 2396
= 1 10497
addS 17 1
law 25570
refl 25552
law 25572
subst 25569 25552 24448 25571 25573
subst 24450 25552 9 25568 25574
mp 25564 25566 25575
mp 36 2396 25576
intro 25577
intro 25578
gen 25579
mp 25556 25563 25580
gen 25581
gen 25582
mp 41 25551 25583
intro 25584
+ 127 18
= 25586 1
+ 4744 5
= 25588 1
+ 293 1
+ 3620 1
= 25591 19935
spec 10523 17 10524
spec 25592 1 25593
= 25588 13
spec 8911 5 8912
refl 19
law 25597
subst 25595 18 293 25596 25598
subst 25589 25590 31 25594 25599
= 1 25588
= 4745 19934
spec 10676 5 10677
spec 25602 1 25603
subst 25601 19 20 25604 25598
subst 25587 19 31 25600 25605
gen 25606
gen 25607
gen 25608
mp 35 25585 25609
intro 25610
+ 17 13
+ 150 17
= 1 25613
spec 10676 1 10677
spec 10522 5 25615
refl 26
law 25617
subst 25614 26 25612 25616 25618
= 25586 128
refl 20
law 25621
subst 25620 8 13 9354 25622
subst 25587 25612 26 25619 25623
subst 25589 20 26 25624 25604
gen 25625
gen 25626
gen 25627
mp 30 25611 25628
intro 25629
+ 18 208
+ 17 24171
= 25631 25632
imp 21 25633
all 25634
+ 8 0
+ 5 12459
= 25636 25637
ind 21
+ 18 0
= 25640 1
= 18 25
= 1 2659
refl 12459
law 25644
subst 25643 12459 1 13333 25645
refl 8
law 25647
subst 25642 1 12459 25646 25648
add0 8
law 25650
subst 25641 8 25637 25649 25651
mp 25638 25639 25652
+ 4744 6
= 25654 1
s 19
s 25588
= 25657 1
s 20
s 25586
= 25660 1
+ 17 9
+ 127 16317
= 25663 128
refl 25662
law 25665
subst 25664 9 24171 24191 25666
= 1 25663
addS 17 8
law 25669
subst 25668 25662 25659 25670 25666
subst 25661 25662 25632 25667 25671
= 25657 208
refl 25656
law 25674
subst 25673 19 20 2396 25675
subst 25658 25659 25632 25672 25676
addS 18 1
law 25678
subst 25655 25656 25632 25677 25679
intro 25680
gen 25681
mp 25635 25653 25682
gen 25683
gen 25684
mp 24 25630 25685
intro 25686
= 24171 21633
imp 14 25688
all 25689
= 12459 2
ind 14
= 1 11279
refl 2
law 25694
subst 25693 2 1 7420 25695
subst 25102 1 2 25696 13333
mp 25691 25692 25697
s 13
= 1 21636
spec 11 1 2396
spec 10 5 25701
subst 25700 21633 25699 25702 21661
= 16317 208
refl 9
law 25705
subst 25704 8 13 2396 25706
subst 24184 25699 21633 25703 25707
subst 24411 9 21633 25708 24188
intro 25709
gen 25710
mp 25690 25698 25711
gen 25712
mp 16 25687 25713
intro 25714
+ 6 208
s 24171
= 25716 25717
imp 10 25718
all 25719
+ 208 0
= 25721 13330
ind 10
+ 6 0
= 25724 1
subst 24354 1 12459 25646 24376
add0 208
law 25727
subst 25725 208 13330 25726 25728
mp 25722 25723 25729
+ 183 6
= 25731 1
s 7
s 21639
= 25734 1
s 9
s 16317
= 25737 208
refl 25736
law 25739
subst 25738 9 24171 24191 25740
= 25734 208
refl 25733
law 25743
subst 25742 7 9 2396 25744
subst 25735 25736 25717 25741 25745
addS 6 1
law 25747
subst 25732 25733 25717 25746 25748
intro 25749
gen 25750
mp 25720 25730 25751
gen 25752
mp 12 25715 25753
intro 25754
+ 0 208
= 25756 208
imp 3 25757
all 25758
= 14116 0
ind 3
mp 25760 25761 14118
+ 0 6
= 25763 1
s 2
s 11279
= 25766 208
refl 25765
law 25768
subst 25767 2 1 2396 25769
addS 0 1
law 25771
subst 25764 25765 208 25770 25772
intro 25773
gen 25774
mp 25759 25762 25775
mp 4 25755 25776"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → (n6 = (n5 + n4))) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → (n7 = (n6 + n5))) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n5 * n8) = n1) → False)) → False) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → (n6 = (n5 + n4))) ∧ ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → False) → (n6 = n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) ∧ (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → (n7 = (n6 + n5))) ∧ ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, ((n5 * n8) = n1))) → False) → (n7 = n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))))) :=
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
