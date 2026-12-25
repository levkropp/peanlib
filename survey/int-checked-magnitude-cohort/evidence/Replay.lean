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
= 1 1
v n1
v n0
+ 3 4
+ 4 3
= 5 6
all 7
all 8
v n3
* 10 3
v n2
* 12 4
+ 11 13
* 12 3
* 10 4
+ 15 16
+ 14 17
+ 10 12
* 19 5
= 18 20
all 21
all 22
all 23
all 24
* 3 3
= 5 26
bot
imp 27 28
all 29
imp 30 28
all 31
imp 32 28
imp 25 33
imp 34 28
imp 35 28
imp 9 36
imp 37 28
imp 38 28
imp 2 39
imp 40 28"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
* 113 17
+ 119 1
* 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 1 0
imp 147 80
s 1
= 5 149
imp 150 80
all 151
imp 152 80
imp 148 153
all 154
imp 94 80
= 8 17
imp 157 80
all 158
imp 159 80
imp 156 160
all 161
all 162
imp 90 80
= 133 5
imp 165 80
all 166
imp 167 80
imp 164 168
imp 94 169
all 170
all 171
imp 160 90
imp 94 173
all 174
all 175
= 51 51
+ 121 67
* 98 1
+ 66 179
+ 178 180
+ 98 17
* 182 8
= 181 183
all 184
all 185
all 186
all 187
= 7 17
imp 189 80
all 190
imp 191 80
imp 156 192
all 193
all 194
= 8 0
imp 196 80
all 197
imp 198 80
imp 199 147
all 200
* 5 5
= 8 202
imp 203 80
all 204
imp 205 80
all 206
imp 207 80
imp 188 208
imp 209 80
imp 210 80
imp 16 211
imp 212 80
hyp
mp 177 214 214
mp 16 214 214
mp 188 214 214
mp 207 217 214
intro 218
mp 210 216 219
intro 220
mp 213 215 221
intro 222
intro 223
imp 199 80
* 51 5
+ 226 1
= 227 202
imp 228 80
all 229
imp 230 80
= 8 226
imp 232 80
all 233
imp 234 80
* 51 17
= 25 236
imp 237 80
all 238
imp 239 80
+ 236 1
= 241 5
imp 242 80
all 243
imp 244 80
imp 245 94
imp 240 246
* 1 1
spec 111 1 214
spec 110 52 249
spec 247 248 250
= 1 52
spec 96 1 214
spec 95 52 253
= 1 226
spec 53 1 214
refl 52
law 257
subst 255 52 1 256 258
mp 252 254 259
mp 235 251 260
+ 202 1
= 262 202
imp 263 80
all 264
imp 265 80
* 17 17
= 241 267
imp 268 80
all 269
imp 270 80
+ 267 1
= 272 5
imp 273 80
all 274
imp 275 80
imp 276 245
imp 271 277
* 51 98
+ 279 1
= 280 17
imp 281 80
all 282
imp 283 80
= 280 5
imp 285 80
all 286
imp 287 80
imp 94 288
imp 284 289
all 290
spec 111 52 214
spec 291 248 292
spec 278 248 293
+ 51 1
= 295 5
imp 296 80
all 297
imp 298 80
= 295 17
imp 300 80
all 301
imp 302 80
= 241 66
imp 304 80
all 305
imp 306 80
imp 94 307
imp 303 308
= 295 98
imp 310 80
all 311
imp 312 80
= 241 121
imp 314 80
all 315
imp 316 80
imp 94 317
imp 313 318
all 319
all 320
spec 130 51 214
spec 321 1 322
spec 320 1 323
spec 309 1 324
spec 194 1 214
spec 193 0 326
mp 225 327 214
mp 299 325 328
spec 83 1 214
mp 83 329 330
mp 231 294 331
= 248 248
= 202 1
imp 334 276
spec 96 248 214
spec 335 248 336
refl 248
law 338
mp 333 337 339
mp 266 332 340
mp 231 261 341
mp 206 214 342
intro 343
= 1 5
spec 200 1 214
mp 199 346 214
refl 1
law 348
subst 345 1 0 347 349
* 0 0
= 2 351
imp 352 80
all 353
imp 354 80
= 2 0
imp 356 80
all 357
imp 358 80
imp 88 88
imp 359 360
= 2 17
imp 362 80
all 363
imp 364 80
imp 94 88
imp 365 366
all 367
spec 111 0 214
spec 368 0 369
spec 361 351 370
= 0 0
= 0 1
imp 373 88
spec 96 0 214
spec 374 0 375
refl 0
law 377
mp 372 376 378
mp 359 371 379
spec 83 0 214
mp 359 371 381
= 0 351
spec 374 351 375
= 1 351
mul0 0
law 386
refl 351
law 388
subst 385 351 0 387 389
mp 383 384 390
mp 355 382 391
mp 355 380 392
subst 206 0 1 350 393
mp 206 214 394
intro 395
mp 225 344 396
intro 397
dne 398
gen 399
mp 207 224 400
intro 401
spec 175 1 214
spec 174 0 403
mp 199 404 214
spec 88 1 214
mp 88 405 406
intro 407
gen 408
mp 201 402 409
intro 410
imp 345 80
spec 171 1 214
spec 170 5 413
imp 107 80
= 8 98
imp 416 80
all 417
imp 418 80
imp 415 419
spec 162 5 214
spec 420 1 421
mp 156 422 214
mp 160 414 423
= 17 1
imp 425 107
spec 96 5 214
spec 426 1 427
subst 345 1 5 214 349
mp 90 428 429
mp 94 214 430
intro 431
mp 412 424 432
intro 433
gen 434
gen 435
mp 195 411 436
intro 437
+ 119 121
* 98 17
* 113 5
+ 440 441
+ 439 442
= 443 1
* 1 17
* 1 98
* 5 17
* 5 98
+ 447 448
+ 446 449
+ 445 450
+ 113 98
* 452 18
= 1 453
= 453 1
+ 17 98
* 456 13
+ 98 113
+ 5 17
* 458 459
= 460 1
+ 445 447
+ 446 448
+ 462 463
* 17 98
+ 448 465
* 5 113
* 17 113
+ 467 468
+ 466 469
= 470 1
+ 447 463
+ 445 472
+ 465 469
+ 448 474
+ 448 1
= 475 476
+ 467 1
+ 465 478
+ 465 1
+ 467 480
= 479 481
* 98 113
+ 483 8
+ 483 1
+ 5 485
= 484 486
all 487
spec 34 447 214
spec 488 446 489
spec 482 448 490
refl 473
law 492
subst 477 472 450 491 493
+ 466 1
+ 448 480
= 495 496
+ 468 5
+ 498 1
+ 468 8
= 499 500
all 501
spec 23 445 214
spec 502 447 503
spec 497 463 504
subst 471 473 451 494 505
* 17 13
* 98 13
+ 507 508
* 98 459
* 113 459
+ 510 511
= 512 1
+ 462 508
+ 466 511
= 515 495
= 511 1
+ 179 121
+ 441 119
= 519 1
+ 446 121
+ 467 119
= 522 478
* 113 1
* 1 113
= 524 525
spec 63 98 214
spec 526 5 527
refl 521
law 529
subst 523 121 448 528 530
+ 1 119
= 519 532
spec 526 1 527
refl 518
law 535
subst 533 179 446 534 536
subst 520 521 463 531 537
* 113 8
+ 441 524
= 539 540
v n5
* 542 8
* 542 5
* 542 1
+ 544 545
= 543 546
all 547
spec 71 98 214
spec 548 1 549
spec 541 5 550
subst 517 518 463 538 551
refl 514
law 553
subst 516 508 463 552 554
+ 1 511
= 512 556
= 510 1
+ 67 66
+ 121 440
= 560 1
+ 445 66
+ 448 440
= 563 476
= 179 446
spec 63 17 214
spec 565 5 566
refl 562
law 568
subst 564 66 447 567 569
+ 1 440
= 560 571
spec 565 1 566
refl 559
law 574
subst 572 67 445 573 575
subst 561 562 462 570 576
* 98 8
+ 121 179
= 578 579
all 541
spec 71 17 214
spec 581 1 582
spec 580 5 583
subst 558 559 462 577 584
refl 509
law 586
subst 557 507 462 585 587
subst 513 514 464 555 588
* 458 1
+ 179 524
= 590 591
+ 113 5
* 593 1
+ 524 56
= 594 595
all 596
spec 77 17 214
spec 597 98 598
spec 592 13 599
subst 461 509 464 589 600
subst 461 464 451 506 601
* 456 8
* 458 18
= 604 590
= 25 42
spec 15 5 214
spec 606 1 607
refl 603
law 609
subst 605 8 13 608 610
* 1 18
= 453 612
+ 1 113
= 114 614
spec 15 98 214
spec 615 17 616
refl 183
law 618
subst 613 182 456 617 619
subst 455 603 457 611 620
subst 455 457 451 602 621
subst 454 183 451 622 619
+ 445 448
+ 446 447
+ 624 625
+ 448 468
+ 467 465
+ 627 628
= 629 1
+ 448 625
+ 445 631
+ 468 628
+ 448 633
= 634 476
= 633 1
+ 448 447
+ 446 637
+ 468 465
+ 467 639
= 640 478
+ 468 1
+ 1 468
= 642 643
spec 15 448 214
spec 644 447 645
refl 638
law 647
subst 641 637 449 646 648
+ 468 478
+ 467 642
= 650 651
* 98 542
+ 653 8
+ 653 1
+ 5 655
= 654 656
all 657
spec 34 448 214
spec 658 446 659
spec 652 447 660
subst 636 638 450 649 661
refl 632
law 663
subst 635 631 450 662 664
+ 627 1
+ 448 642
= 666 667
spec 502 448 503
spec 668 625 669
subst 630 632 451 665 670
+ 624 180
+ 627 442
= 673 666
= 442 1
+ 447 446
+ 1 465
= 480 677
spec 15 447 214
spec 678 446 679
+ 447 179
+ 465 441
= 682 480
refl 681
law 684
subst 683 179 446 534 685
+ 1 441
= 442 687
refl 180
law 689
subst 688 66 447 567 690
subst 675 681 676 686 691
subst 675 676 625 680 692
refl 672
law 694
subst 674 180 625 693 695
+ 1 442
= 443 697
= 439 1
+ 448 445
spec 644 445 645
+ 448 67
+ 468 121
= 703 642
refl 702
law 705
subst 704 67 445 573 706
+ 1 121
= 439 708
refl 178
law 710
subst 709 121 448 528 711
subst 699 702 700 707 712
subst 699 700 624 701 713
refl 181
law 715
subst 698 178 624 714 716
subst 444 672 626 696 717
subst 444 626 451 671 718
subst 444 451 183 623 719
gen 720
gen 721
gen 722
gen 723
mp 188 438 724
intro 725
gen 608
gen 727
mp 16 726 728
intro 729
refl 51
law 731
mp 177 730 732
intro 733
= 133 17
imp 735 80
all 736
imp 737 80
spec 145 5 214
s 98
+ 740 1
= 741 17
imp 742 80
all 743
imp 744 80
= 741 5
imp 746 80
all 747
imp 748 80
imp 94 749
imp 745 750
s 113
+ 752 1
= 753 17
imp 754 80
all 755
imp 756 80
= 753 5
imp 758 80
all 759
imp 760 80
imp 94 761
imp 757 762
all 763
spec 111 6 214
spec 764 1 765
spec 751 5 766
imp 425 80
imp 768 749
imp 107 769
spec 171 5 214
spec 770 1 771
mp 94 772 214
mp 164 773 214
mp 168 767 774
mp 160 775 214
mp 738 739 776
intro 777
dne 778
intro 779
intro 780
gen 781
gen 782
mp 176 734 783
intro 784
spec 154 1 214
mp 148 786 214
= 753 98
imp 788 80
all 789
imp 790 80
spec 789 1 214
+ 752 5
= 793 1
+ 98 5
= 1 98
+ 113 17
= 1 797
refl 795
law 799
subst 798 795 17 214 800
refl 17
law 802
subst 796 17 795 801 803
= 793 114
= 1 17
refl 5
law 807
subst 806 5 149 214 808
+ 1 98
+ 51 810
+ 98 149
+ 113 6
= 1 813
= 813 1
+ 98 295
+ 51 5
+ 113 817
= 818 1
+ 51 99
+ 51 593
= 821 295
spec 615 1 616
refl 820
law 824
subst 822 99 810 823 825
+ 113 295
+ 51 114
= 827 828
+ 542 8
+ 542 1
+ 5 831
= 830 832
all 833
spec 34 98 214
spec 834 51 835
spec 829 1 836
subst 819 820 811 826 837
= 813 114
= 6 1
+ 1 51
spec 15 1 214
spec 14 51 842
+ 5 51
= 1 844
= 844 1
+ 1 0
s 847
+ 5 0
s 849
= 850 149
add0 1
law 852
refl 848
law 854
subst 851 847 1 853 855
addS 1 0
law 857
subst 846 848 149 856 858
refl 841
law 860
subst 845 841 149 859 861
subst 840 841 295 843 862
refl 812
law 864
subst 839 149 295 863 865
subst 815 816 811 838 866
subst 814 812 811 867 865
+ 51 98
+ 869 1
+ 51 113
+ 871 5
= 872 1
+ 871 1
= 874 828
+ 817 1
+ 51 8
= 876 877
all 878
spec 23 51 214
spec 879 98 880
spec 875 1 881
subst 873 820 811 826 882
= 793 13
= 752 1
+ 98 51
spec 615 51 616
+ 113 51
= 1 888
= 888 1
+ 98 0
s 891
+ 113 0
s 893
= 894 149
add0 98
law 896
refl 892
law 898
subst 895 891 98 897 899
addS 98 0
law 901
subst 890 892 740 900 902
refl 886
law 904
subst 889 886 740 903 905
subst 885 886 869 887 906
refl 741
law 908
subst 884 740 869 907 909
subst 794 870 811 883 910
subst 794 811 812 868 911
subst 805 149 5 809 912
subst 794 795 17 804 913
mp 742 792 914
intro 915
mp 791 214 916
intro 917
gen 918
mp 152 787 919
intro 920
dne 921
mp 745 214 922
intro 923
= 98 1
= 98 99
subst 345 1 0 214 349
= 1 891
+ 17 0
add0 17
law 930
refl 929
law 932
subst 928 929 17 931 933
subst 926 0 1 927 934
subst 925 25 5 214 935
mp 37 214 936
intro 937
dne 938
mp 745 214 939
intro 940
mp 148 924 941
intro 942
dne 943
mp 745 214 944
intro 945
gen 946
mp 93 214 947
intro 948
dne 949
intro 950
intro 951
gen 952
gen 953
mp 172 785 954
intro 955
imp 168 80
= 8 132
imp 958 80
all 959
imp 960 80
imp 957 961
all 962
imp 162 963
all 964
imp 88 80
imp 966 199
all 967
ind 162
mp 88 214 406
intro 970
dne 971
intro 972
gen 973
mp 968 969 974
= 25 740
imp 976 80
all 977
imp 978 80
= 8 752
imp 980 80
all 981
imp 982 80
spec 139 1 214
spec 138 17 984
= 114 5
imp 986 80
all 987
imp 988 80
imp 989 80
= 8 113
imp 991 80
all 992
imp 993 80
imp 990 994
spec 995 1 214
= 753 6
imp 997 80
all 998
imp 999 80
imp 989 1000
spec 139 17 214
spec 1001 1 1002
mp 107 1003 214
subst 761 149 5 809 1004
mp 745 214 1005
intro 1006
mp 415 996 1007
mp 419 985 1008
subst 983 149 5 809 1009
mp 979 214 1010
intro 1011
gen 1012
mp 152 787 1013
intro 1014
dne 1015
mp 961 214 1016
intro 1017
= 8 740
imp 1019 80
all 1020
imp 1021 80
spec 88 6 214
subst 1022 0 1 927 1023
mp 961 214 1024
intro 1025
mp 148 1018 1026
intro 1027
dne 1028
intro 1029
gen 1030
intro 1031
gen 1032
mp 965 975 1033
mp 163 956 1034
intro 1035
= 149 0
imp 1037 80
= 6 149
imp 1039 80
all 1040
imp 1041 80
imp 1038 1042
imp 154 1043
all 1044
imp 372 80
= 0 149
imp 1047 80
all 1048
imp 1049 80
imp 1046 1050
ind 154
mp 372 214 378
intro 1053
dne 1054
intro 1055
mp 1051 1052 1056
= 149 149
spec 1040 1 214
refl 149
law 1060
mp 1058 1059 1061
intro 1062
intro 1063
intro 1064
gen 1065
mp 1045 1057 1066
mp 155 1036 1067
intro 1068
nz 1
law 1070
+ 5 149
= 1072 849
+ 1 6
= 1074 847
= 6 0
imp 1075 1076
+ 1 132
= 1078 13
= 132 5
imp 1079 1080
all 1081
spec 46 149 214
spec 1082 0 1083
spec 1077 5 1084
+ 17 6
= 1086 1
+ 132 5
= 1088 1
= 1 929
add0 5
law 1091
refl 849
law 1093
subst 1090 849 5 1092 1094
subst 1089 5 849 1095 214
+ 51 13
= 1 1088
+ 51 17
+ 1099 5
= 1100 1
+ 51 18
= 1102 295
refl 877
law 1104
subst 1103 8 13 608 1105
+ 1099 1
+ 51 25
= 1107 1108
spec 879 5 880
spec 1109 1 1110
subst 1101 877 1097 1106 1111
= 1088 13
= 132 1
spec 606 51 607
+ 17 51
= 1 1116
= 1116 1
s 929
= 1119 149
refl 850
law 1121
subst 1120 849 5 1092 1122
addS 5 0
law 1124
subst 1118 850 6 1123 1125
refl 844
law 1127
subst 1117 844 6 1126 1128
subst 1114 844 817 1115 1129
refl 7
law 1131
subst 1113 6 817 1130 1132
subst 1089 876 1097 1112 1133
subst 1098 7 1097 1134 1132
+ 5 295
+ 17 817
= 1137 1
+ 17 295
= 1139 1108
+ 98 8
+ 5 99
= 1141 1142
all 1143
spec 34 5 214
spec 1144 51 1145
spec 1140 1 1146
subst 1138 877 1097 1106 1147
= 1086 25
refl 1072
law 1150
subst 1149 149 295 863 1151
subst 1087 1136 1097 1148 1152
subst 1087 1097 7 1135 1153
subst 1087 7 849 1096 1154
mp 1073 1085 1155
mp 1037 1071 1156
mp 80 214 1157
intro 1158
gen 1159
mp 143 214 1160
intro 1161
dne 1162
intro 1163
gen 1164
mp 146 1069 1165
intro 1166
= 741 132
imp 1168 80
all 1169
imp 1170 80
spec 1169 1 214
+ 740 5
= 1173 149
= 1 795
refl 25
law 1176
subst 1175 25 5 214 1177
subst 806 5 25 1178 808
= 1173 1
+ 51 42
s 25
s 795
= 1 1183
= 1183 1
+ 42 51
+ 5 98
+ 1187 51
= 1188 1
+ 1 1099
= 1136 877
spec 34 1 214
spec 33 51 1192
spec 1191 17 1193
+ 1 1116
+ 5 886
= 1196 8
= 99 810
spec 15 17 214
spec 1198 51 1199
refl 1195
law 1201
subst 1197 1116 1099 1200 1202
+ 1187 1
= 1204 1142
spec 23 1 214
spec 22 17 1206
spec 1205 51 1207
subst 1189 1195 1190 1203 1208
subst 1189 1190 1181 1194 1209
s 42
= 1 1188
+ 42 0
s 1213
+ 1187 0
s 1215
= 1216 149
add0 42
law 1218
refl 1214
law 1220
subst 1217 1213 42 1219 1221
addS 42 0
law 1223
subst 1189 1214 1211 1222 1224
refl 1186
law 1226
subst 1212 1186 1211 1225 1227
= 1183 149
spec 1198 1 1199
refl 1182
law 1231
subst 1229 25 42 1230 1232
subst 1185 1211 1186 1228 1233
subst 1185 1186 1181 1210 1234
subst 1184 1182 1181 1235 1232
+ 869 5
= 1237 1
+ 51 795
= 1239 295
refl 1108
law 1241
subst 1240 25 42 1230 1242
= 870 820
spec 879 17 880
spec 1244 1 1245
subst 1238 1108 1181 1243 1246
= 1173 13
= 740 1
= 1 886
= 886 1
= 892 149
refl 1119
law 1253
subst 1252 929 17 931 1254
addS 17 0
law 1256
subst 1251 1119 132 1255 1257
refl 1116
law 1259
subst 1250 1116 132 1258 1260
subst 1249 1116 1099 1200 1261
refl 133
law 1263
subst 1248 132 1099 1262 1264
subst 1180 1107 1181 1247 1265
subst 1180 1181 1182 1236 1266
subst 1174 25 5 1179 1267
mp 134 1172 1268
intro 1269
mp 1171 214 1270
intro 1271
gen 1272
mp 93 214 1273
intro 1274
dne 1275
intro 1276
gen 1277
gen 1278
mp 140 1167 1279
intro 1280
* 542 98
+ 1282 1
= 1283 119
imp 1284 80
all 1285
imp 1286 80
v n6
* 1288 113
+ 1289 1
= 1290 1282
imp 1291 80
all 1292
imp 1293 80
+ 448 524
+ 1282 1295
= 1296 119
spec 1292 1295 214
+ 468 61
+ 1289 1299
= 1300 446
+ 542 5
= 1 542
+ 1288 17
= 1 1304
refl 1302
law 1306
subst 1305 1302 113 214 1307
refl 113
law 1309
subst 1303 113 1302 1308 1310
* 1304 5
+ 468 1312
+ 1289 1313
* 1304 1
= 1314 1315
= 1 593
refl 99
law 1318
subst 1317 99 17 214 1319
subst 796 17 99 1320 803
= 1314 1
* 1 542
+ 448 653
+ 1323 1324
+ 61 1325
* 1302 99
* 1304 593
= 1 1328
= 1328 1
+ 5 542
* 1331 810
+ 17 1288
+ 5 113
* 1333 1334
= 1335 1
+ 61 448
+ 1323 653
+ 1337 1338
+ 447 468
* 5 1288
* 113 1288
+ 1341 1342
+ 1340 1343
= 1344 1
+ 448 1338
+ 61 1346
+ 468 1343
+ 447 1348
+ 447 1
= 1349 1350
+ 1341 1
+ 468 1352
+ 1341 642
= 1353 1354
spec 658 1323 659
spec 1355 653 1356
refl 1347
law 1358
subst 1351 1346 1325 1357 1359
+ 1340 1
+ 447 642
= 1361 1362
+ 465 5
+ 1364 1
+ 465 8
= 1365 1366
all 1367
spec 23 61 214
spec 1368 448 1369
spec 1363 1338 1370
subst 1345 1347 1326 1360 1371
* 5 810
* 542 810
+ 1373 1374
* 17 1334
* 1288 1334
+ 1376 1377
= 1378 1
+ 1337 1374
+ 1340 1377
= 1381 1361
= 1377 1
+ 545 1282
* 1288 5
+ 1385 1289
= 1386 1
+ 1323 1282
+ 1341 1289
= 1389 1352
* 1288 1
* 1 1288
= 1391 1392
spec 63 542 214
spec 1393 98 1394
refl 1388
law 1396
subst 1390 1282 653 1395 1397
+ 1 1289
= 1386 1399
spec 1393 1 1394
refl 1384
law 1402
subst 1400 545 1323 1401 1403
subst 1387 1388 1338 1398 1404
* 1288 8
+ 1385 1391
= 1406 1407
v n7
* 1409 8
* 1409 5
* 1409 1
+ 1411 1412
= 1410 1413
all 1414
spec 71 542 214
spec 1415 1 1416
spec 1408 98 1417
subst 1383 1384 1338 1405 1418
refl 1380
law 1420
subst 1382 1374 1338 1419 1421
+ 1 1377
= 1378 1423
= 1376 1
+ 56 448
+ 66 468
= 1427 643
= 67 445
spec 63 5 214
spec 1429 1 1430
refl 1426
law 1432
subst 1428 56 61 1431 1433
all 580
spec 71 5 214
spec 1435 1 1436
spec 69 98 1437
subst 1425 1426 1337 1434 1438
refl 1375
law 1440
subst 1424 1373 1337 1439 1441
subst 1379 1380 1339 1422 1442
* 1333 1
+ 67 1391
= 1444 1445
* 795 1
+ 179 56
= 1447 1448
all 1449
spec 77 5 214
spec 1450 542 1451
spec 1446 810 1452
subst 1336 1375 1339 1443 1453
subst 1336 1339 1326 1372 1454
* 1331 99
* 1333 593
= 1457 1444
refl 1456
law 1459
subst 1458 99 810 823 1460
* 1 593
= 1328 1462
+ 1288 1
+ 1 1288
= 1464 1465
spec 15 542 214
spec 1466 5 1467
refl 1327
law 1469
subst 1463 1302 1331 1468 1470
subst 1330 1456 1332 1461 1471
subst 1330 1332 1326 1455 1472
subst 1329 1327 1326 1473 1470
+ 1323 448
+ 61 1475
+ 653 1476
+ 1341 468
+ 447 1478
+ 1342 1479
= 1480 1
+ 653 1475
+ 61 1482
+ 1342 1478
+ 447 1484
= 1485 1350
= 1484 1
+ 653 448
+ 1323 1488
+ 1342 468
+ 1341 1490
= 1491 1352
+ 1342 1
+ 1 1342
= 1493 1494
spec 15 653 214
spec 1495 448 1496
refl 1489
law 1498
subst 1492 1488 1324 1497 1499
+ 1342 1352
+ 1341 1493
= 1501 1502
* 542 1409
+ 1504 8
+ 1504 1
+ 5 1506
= 1505 1507
all 1508
spec 34 653 214
spec 1509 1323 1510
spec 1503 448 1511
subst 1487 1489 1325 1500 1512
refl 1483
law 1514
subst 1486 1482 1325 1513 1515
+ 1342 1350
+ 447 1493
= 1517 1518
spec 1509 61 1510
spec 1519 1475 1520
subst 1481 1483 1326 1516 1521
* 1302 1
+ 448 1523
+ 653 1524
+ 1342 1313
= 1526 1493
= 1313 1
+ 61 1323
+ 448 1529
+ 447 1341
+ 468 1531
= 1532 1
+ 448 1323
+ 61 1534
+ 468 1341
+ 447 1536
= 1537 1350
spec 644 1323 645
refl 1535
law 1540
subst 1538 1534 1475 1539 1541
+ 468 1350
= 1543 1362
spec 658 61 659
spec 1544 1323 1545
subst 1533 1535 1476 1542 1546
= 1313 642
= 1312 1
* 1331 1
* 1333 5
= 1551 1
+ 56 545
+ 66 1385
= 1554 1
+ 61 545
+ 447 1385
= 1557 1350
refl 1556
law 1559
subst 1558 545 1323 1401 1560
+ 1 1385
= 1554 1562
refl 1553
law 1564
subst 1563 56 61 1431 1565
subst 1555 1556 1529 1561 1566
spec 1446 1 1452
subst 1552 1553 1529 1567 1568
= 1312 61
refl 1523
law 1571
subst 1570 1302 1331 1468 1572
subst 1549 1550 1529 1569 1573
refl 1524
law 1575
subst 1548 1523 1529 1574 1576
subst 1528 1530 1476 1547 1577
refl 1525
law 1579
subst 1527 1524 1476 1578 1580
+ 1 1313
= 1314 1582
+ 1282 1524
refl 1584
law 1585
subst 1583 1282 653 1395 1586
subst 1322 1525 1477 1581 1587
subst 1322 1477 1326 1522 1588
subst 1322 1326 1327 1474 1589
subst 1316 99 17 1321 1590
subst 1301 1302 113 1311 1591
mp 1297 1298 1592
intro 1593
mp 1294 214 1594
intro 1595
gen 1596
mp 102 214 1597
intro 1598
dne 1599
mp 1287 214 1600
intro 1601
gen 1602
mp 117 214 1603
intro 1604
dne 1605
intro 1606
intro 1607
gen 1608
gen 1609
gen 1610
gen 1611
mp 131 1281 1612
intro 1613
= 114 17
imp 1615 80
all 1616
imp 1617 80
= 831 98
imp 1619 80
all 1620
imp 1621 80
+ 113 8
= 1623 17
spec 1620 8 214
+ 542 18
= 1626 1
= 1626 13
= 1 113
+ 542 17
= 1 1630
refl 593
law 1632
subst 1631 593 98 214 1633
refl 98
law 1635
subst 1629 98 593 1634 1636
+ 1 1334
+ 593 1
+ 1630 5
= 1 1640
= 1640 1
+ 1334 1
+ 17 542
+ 1644 5
= 1645 1
+ 5 614
spec 1144 1 1145
spec 32 113 1648
+ 5 114
+ 17 1302
= 1651 25
+ 1 542
= 831 1653
spec 15 113 214
spec 1654 1 1655
refl 1650
law 1657
subst 1652 114 614 1656 1658
+ 1644 1
+ 17 831
= 1660 1661
+ 795 1
= 1663 1141
all 1664
spec 23 5 214
spec 1665 113 1666
spec 1662 1 1667
subst 1646 1650 1647 1659 1668
subst 1646 1647 1638 1649 1669
= 1640 13
spec 1654 5 1655
refl 1639
law 1673
subst 1671 593 1334 1672 1674
subst 1642 1643 1638 1670 1675
subst 1641 1639 1638 1676 1674
+ 113 13
+ 542 459
= 1679 1
+ 1 593
+ 5 1630
= 1682 8
refl 1681
law 1684
subst 1683 593 1334 1672 1685
+ 1288 8
+ 5 1464
= 1687 1688
all 1689
spec 34 113 214
spec 1690 1 1691
spec 833 5 1692
subst 1680 1681 1638 1686 1693
= 1626 831
refl 1623
law 1696
subst 1695 8 13 608 1697
subst 1627 1678 1638 1694 1698
subst 1627 1638 1639 1677 1699
subst 1628 593 98 1637 1700
subst 1627 99 17 1321 1701
mp 1624 1625 1702
intro 1703
mp 1622 214 1704
intro 1705
gen 1706
mp 102 214 1707
intro 1708
dne 1709
mp 1618 214 1710
intro 1711
gen 1712
mp 102 214 1713
intro 1714
dne 1715
intro 1716
intro 1717
gen 1718
gen 1719
gen 1720
mp 112 1614 1721
intro 1722
= 849 1
spec 92 0 214
= 929 1
subst 1726 5 1 214 1092
mp 1724 1725 1727
intro 1728
intro 1729
gen 1730
gen 1731
mp 97 1723 1732
intro 1733
spec 86 1 214
spec 3 1 214
mp 3 1735 1736
intro 1737
gen 1738
mp 89 1734 1739
intro 1740
= 847 1
spec 81 0 214
mp 1742 1743 853
intro 1744
gen 1745
mp 84 1741 1746
intro 1747
* 182 5
= 1749 1
* 5 182
= 1751 1
+ 445 61
= 637 1
+ 67 61
+ 121 447
+ 121 1
= 1756 1757
spec 63 1 214
spec 62 5 1759
refl 1755
law 1761
subst 1758 61 56 1760 1762
+ 1 447
= 637 1764
spec 62 17 1759
refl 1753
law 1767
subst 1765 445 67 1766 1768
subst 1754 1755 74 1763 1769
* 5 99
+ 448 56
= 1771 1772
spec 71 1 214
spec 70 17 1774
spec 1773 5 1775
subst 1752 1753 74 1770 1776
* 182 1
* 1 182
= 1778 1779
spec 63 18 214
spec 1780 1 1781
subst 1750 612 74 1777 1782
gen 1783
gen 1784
gen 1785
mp 78 1748 1786
intro 1787
* 17 1072
* 17 149
+ 66 1790
= 1789 1791
imp 69 1792
all 1793
* 5 847
* 5 0
+ 56 1796
= 1795 1797
ind 69
* 17 849
= 1800 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1804 1805
* 17 0
= 1 1807
mul0 5
law 1809
refl 1796
law 1811
subst 1808 1796 0 1810 1812
refl 1803
law 1814
subst 1806 0 1796 1813 1815
= 1 1804
add0 56
law 1818
subst 1817 1803 56 1819 1815
subst 1802 1803 1797 1816 1820
= 1800 67
refl 1795
law 1823
subst 1822 847 1 853 1824
subst 1801 56 1797 1821 1825
mp 1798 1799 1826
* 98 1086
= 1828 1
* 17 9
s 18
* 98 1831
= 1832 1
+ 65 17
* 98 18
+ 1835 98
= 1836 1
+ 68 17
+ 440 121
+ 1839 98
= 1840 1
+ 67 17
+ 66 1842
+ 121 98
+ 440 1844
+ 440 1
= 1845 1846
* 98 6
= 1 1848
mulS 17 1
law 1850
refl 1790
law 1852
subst 1849 1790 1842 1851 1853
refl 1843
law 1855
subst 1847 1842 1790 1854 1856
+ 1839 1
+ 440 1757
= 1858 1859
* 113 98
+ 1861 5
+ 1862 1
+ 1861 8
= 1863 1864
all 1865
spec 23 66 214
spec 1866 67 1867
spec 1860 17 1868
subst 1841 1843 1791 1857 1869
= 1836 810
refl 1834
law 1872
subst 1871 65 68 214 1873
subst 1837 1838 1791 1870 1874
mulS 17 8
law 1876
subst 1833 1834 1791 1875 1877
= 1828 179
addS 5 1
law 1880
refl 1789
law 1882
subst 1879 1072 9 1881 1883
subst 1829 1830 1791 1878 1884
intro 1885
gen 1886
mp 1794 1827 1887
gen 1888
gen 1889
mp 72 1788 1890
intro 1891
* 5 149
* 149 5
= 1893 1894
imp 62 1895
all 1896
* 1 0
= 1898 48
ind 62
= 1796 1
* 0 5
= 1 1902
spec 49 1 214
refl 48
law 1905
subst 1903 48 0 1904 1906
mul0 1
law 1908
subst 1901 0 48 1907 1909
mp 1899 1900 1910
* 17 6
= 1912 1
+ 56 5
+ 66 17
= 1915 1
+ 61 5
* 6 17
= 1 1918
spec 59 1 214
spec 58 5 1920
refl 1894
law 1922
subst 1919 1894 1917 1921 1923
= 1915 42
refl 1914
law 1926
subst 1925 56 61 214 1927
subst 1916 1917 1894 1924 1928
mulS 5 1
law 1930
subst 1913 1914 1894 1929 1931
intro 1932
gen 1933
mp 1897 1911 1934
gen 1935
mp 64 1892 1936
intro 1937
* 6 149
+ 1893 149
= 1939 1940
imp 58 1941
all 1942
* 149 0
+ 1898 0
= 1944 1945
ind 58
* 6 0
= 1948 1
+ 1796 0
= 1 1950
add0 1898
law 1952
refl 1945
law 1954
subst 1951 1945 1898 1953 1955
= 1 1796
refl 1898
law 1958
subst 1957 1898 0 1909 1959
subst 373 1898 1945 1956 1960
mul0 149
law 1962
subst 1949 0 1945 1961 1963
mp 1946 1947 1964
* 132 6
= 1966 1
+ 55 6
* 132 5
+ 1969 132
= 1970 1
+ 57 6
+ 66 5
+ 1973 132
= 1974 1
+ 57 5
s 1976
+ 1973 17
s 1978
= 1979 1
+ 1914 1
s 1981
+ 1915 5
s 1983
= 1984 1
+ 1914 149
+ 1915 6
= 1987 1074
= 1 1912
refl 1893
law 1990
subst 1989 1893 1914 1931 1991
refl 1986
law 1993
subst 1988 1914 1893 1992 1994
= 1 1987
addS 1914 1
law 1997
subst 1996 1986 1982 1998 1994
subst 1985 1986 1940 1995 1999
= 1979 149
+ 1973 1
+ 1805 5
= 2002 2003
+ 440 5
+ 2005 1
+ 1846 5
= 2006 2007
all 2008
spec 29 56 214
spec 2009 1 2010
spec 2004 5 2011
refl 1977
law 2013
subst 2001 1976 1981 2012 2014
subst 1980 1982 1940 2000 2015
addS 57 5
law 2017
subst 1975 1977 1940 2016 2018
= 1970 1078
refl 1968
law 2021
subst 2020 55 57 214 2022
subst 1971 1972 1940 2019 2023
mulS 6 1
law 2025
subst 1967 1968 1940 2024 2026
intro 2027
gen 2028
mp 1943 1965 2029
gen 2030
mp 60 1938 2031
intro 2032
* 51 149
= 2034 149
imp 53 2035
all 2036
* 51 0
= 2038 0
ind 53
mul0 51
law 2041
mp 2039 2040 2042
* 51 6
= 2044 1
+ 52 51
+ 226 51
= 2047 1
+ 52 0
s 2049
+ 226 0
s 2051
= 2052 1
s 52
s 226
= 2055 149
refl 2054
law 2057
subst 2056 52 1 214 2058
= 2052 149
add0 52
law 2061
refl 2050
law 2063
subst 2060 2049 52 2062 2064
subst 2053 2054 149 2059 2065
addS 52 0
law 2067
subst 2048 2050 149 2066 2068
mulS 51 1
law 2070
subst 2045 2046 149 2069 2071
intro 2072
gen 2073
mp 2037 2043 2074
mp 54 2033 2075
intro 2076
* 0 149
= 2078 0
imp 49 2079
all 2080
= 351 0
ind 49
mp 2082 2083 387
* 0 6
= 2085 1
+ 48 0
+ 1902 0
= 2088 1
add0 48
law 2090
subst 2089 48 0 214 2091
mulS 0 1
law 2093
subst 2086 2087 0 2092 2094
intro 2095
gen 2096
mp 2081 2084 2097
mp 50 2077 2098
intro 2099
= 99 25
= 98 17
imp 2101 2102
= 114 8
= 113 5
imp 2104 2105
all 2106
spec 40 17 214
spec 2107 5 2108
spec 2103 1 2109
= 795 1
= 1187 1
spec 14 5 842
subst 2112 13 8 2113 214
subst 2111 42 8 2114 1230
mp 36 2110 2115
intro 2116
gen 2117
gen 2118
gen 2119
mp 47 2100 2120
intro 2121
+ 17 149
= 2123 1072
imp 2124 37
imp 38 2125
all 2126
= 849 847
imp 2128 90
ind 38
subst 1726 847 1 853 214
subst 425 849 1 2131 1095
intro 2132
mp 2129 2130 2133
= 1182 9
inj 25 8
law 2136
+ 98 6
= 2138 1
subst 2139 1072 9 1881 214
= 1 2138
addS 17 1
law 2142
refl 2123
law 2144
subst 2141 2123 1182 2143 2145
subst 1185 2123 9 2140 2146
mp 2135 2137 2147
mp 36 214 2148
intro 2149
intro 2150
gen 2151
mp 2127 2134 2152
gen 2153
gen 2154
mp 41 2122 2155
intro 2156
+ 98 18
= 2158 1
+ 182 5
= 2160 1
+ 459 1
+ 456 1
+ 17 99
= 2163 2164
spec 1665 17 1666
spec 2165 1 2166
= 2160 13
spec 1198 5 1199
refl 19
law 2170
subst 2168 18 459 2169 2171
subst 2161 2162 31 2167 2172
= 1 2160
+ 182 1
+ 98 25
= 2175 2176
= 1639 1623
all 2178
spec 23 17 214
spec 2179 5 2180
spec 2177 1 2181
subst 2174 19 20 2182 2171
subst 2159 19 31 2173 2183
gen 2184
gen 2185
gen 2186
mp 35 2157 2187
intro 2188
+ 17 13
+ 795 17
= 1 2191
spec 2179 1 2180
spec 1664 5 2193
refl 26
law 2195
subst 2192 26 2190 2194 2196
= 2158 99
refl 20
law 2199
subst 2198 8 13 608 2200
subst 2159 2190 26 2197 2201
subst 2161 20 26 2202 2182
gen 2203
gen 2204
gen 2205
mp 30 2189 2206
intro 2207
+ 18 149
+ 17 1072
= 2209 2210
imp 21 2211
all 2212
+ 8 0
+ 5 847
= 2214 2215
ind 21
+ 18 0
= 2218 1
= 18 25
= 1 849
refl 847
law 2222
subst 2221 847 1 853 2223
refl 8
law 2225
subst 2220 1 847 2224 2226
add0 8
law 2228
subst 2219 8 2215 2227 2229
mp 2216 2217 2230
+ 182 6
= 2232 1
s 19
s 2160
= 2235 1
s 20
s 2158
= 2238 1
+ 17 9
+ 98 1831
= 2241 99
= 1 1086
subst 2243 1072 9 1881 1151
refl 2240
law 2245
subst 2242 9 1072 2244 2246
= 1 2241
addS 17 8
law 2249
subst 2248 2240 2237 2250 2246
subst 2239 2240 2210 2247 2251
= 2235 149
refl 2234
law 2254
subst 2253 19 20 214 2255
subst 2236 2237 2210 2252 2256
addS 18 1
law 2258
subst 2233 2234 2210 2257 2259
intro 2260
gen 2261
mp 2213 2231 2262
gen 2263
gen 2264
mp 24 2208 2265
intro 2266
+ 149 5
= 1072 2268
imp 14 2269
all 2270
= 847 2
ind 14
+ 0 5
= 1 2274
refl 2
law 2276
subst 2275 2 1 1736 2277
subst 1724 1 2 2278 853
mp 2272 2273 2279
= 1831 1
s 13
+ 6 17
= 1 2283
spec 11 1 214
spec 10 5 2285
refl 2268
law 2287
subst 2284 2268 2282 2286 2288
= 1831 149
refl 9
law 2291
subst 2290 8 13 214 2292
subst 2281 2282 2268 2289 2293
subst 1087 9 2268 2294 1881
intro 2295
gen 2296
mp 2271 2280 2297
gen 2298
mp 16 2267 2299
intro 2300
+ 6 149
s 1072
= 2302 2303
imp 10 2304
all 2305
+ 149 0
= 2307 848
ind 10
+ 6 0
= 2310 1
subst 1039 1 847 2224 1061
add0 149
law 2313
subst 2311 149 848 2312 2314
mp 2308 2309 2315
+ 132 6
= 2317 1
s 7
s 1088
= 2320 1
s 9
s 1831
= 2323 149
refl 2322
law 2325
subst 2324 9 1072 2244 2326
= 2320 149
refl 2319
law 2329
subst 2328 7 9 214 2330
subst 2321 2322 2303 2327 2331
addS 6 1
law 2333
subst 2318 2319 2303 2332 2334
intro 2335
gen 2336
mp 2306 2316 2337
gen 2338
mp 12 2301 2339
intro 2340
+ 0 149
= 2342 149
imp 3 2343
all 2344
+ 0 0
= 2346 0
ind 3
add0 0
law 2349
mp 2347 2348 2350
+ 0 6
= 2352 1
s 2
s 2274
= 2355 149
refl 2354
law 2357
subst 2356 2 1 214 2358
addS 0 1
law 2360
subst 2353 2354 149 2359 2361
intro 2362
gen 2363
mp 2345 2351 2364
mp 4 2341 2365"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((Nat.succ 0) = (Nat.succ 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3))) = ((n0 + n1) * (n2 + n3))))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 + n1) = (n0 * n0)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((Nat.succ 0) = (Nat.succ 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3))) = ((n0 + n1) * (n2 + n3))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, ((n0 + n1) = (n0 * n0))))))) :=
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
