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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
* 5 3
= 108 32
imp 109 9
all 110
imp 111 9
= 108 13
imp 113 9
all 114
imp 115 9
= 3 1
imp 116 117
imp 112 118
all 119
= 4 25
imp 121 9
all 122
imp 123 9
= 108 49
imp 125 9
all 126
imp 127 9
imp 117 9
= 3 25
imp 129 130
imp 128 131
all 132
imp 133 9
imp 124 134
imp 135 9
+ 49 3
= 137 1
imp 138 9
all 139
imp 140 9
= 32 0
imp 141 142
v n5
* 144 39
= 145 0
imp 146 142
v n9
= 24 148
imp 149 9
all 150
imp 151 9
v n12
* 5 153
s 154
+ 155 3
= 156 55
imp 157 9
all 158
imp 159 9
+ 60 154
= 39 161
imp 162 9
all 163
imp 164 9
imp 165 9
imp 160 166
imp 167 9
imp 48 168
imp 152 169
all 170
all 171
s 49
* 173 5
s 174
= 74 175
imp 176 9
all 177
imp 178 9
* 3 175
+ 180 32
= 13 181
imp 182 9
all 183
imp 184 9
imp 185 9
imp 179 186
imp 187 9
imp 188 9
imp 172 189
imp 190 9
imp 191 9
imp 22 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
* 3 5
* 25 144
= 201 202
imp 203 9
imp 200 204
imp 205 9
imp 206 9
all 207
imp 208 9
= 4 49
imp 210 9
all 211
imp 212 9
imp 146 9
* 49 3
= 215 5
imp 216 9
all 217
imp 218 9
imp 219 9
imp 214 220
imp 213 221
imp 222 9
imp 209 223
imp 224 9
imp 225 9
imp 147 226
imp 227 9
imp 228 9
imp 143 229
imp 230 9
imp 231 9
all 232
imp 233 9
imp 136 234
imp 136 9
= 13 0
imp 236 237
imp 238 9
imp 235 239
imp 240 9
imp 141 237
= 144 0
imp 243 237
v n8
= 24 245
imp 246 9
all 247
imp 248 9
imp 249 169
all 250
all 251
s 25
* 253 5
s 254
= 74 255
imp 256 9
all 257
imp 258 9
* 3 255
+ 260 32
= 13 261
imp 262 9
all 263
imp 264 9
imp 265 9
imp 259 266
imp 267 9
imp 268 9
imp 252 269
imp 270 9
imp 271 9
imp 22 272
imp 273 9
imp 274 9
all 275
imp 276 9
imp 277 9
all 278
imp 279 9
= 201 25
imp 281 9
imp 280 282
imp 283 9
imp 284 9
all 285
imp 286 9
imp 243 9
imp 288 220
imp 213 289
imp 290 9
imp 287 291
imp 292 9
imp 293 9
imp 244 294
imp 295 9
imp 296 9
imp 242 297
imp 298 9
imp 299 9
all 300
imp 301 9
imp 136 302
= 5 0
imp 236 304
imp 305 9
imp 303 306
imp 307 9
imp 141 304
= 39 0
imp 310 304
= 24 49
imp 312 9
all 313
imp 314 9
imp 315 169
all 316
all 317
s 144
* 319 5
s 320
= 74 321
imp 322 9
all 323
imp 324 9
* 3 321
+ 326 32
= 13 327
imp 328 9
all 329
imp 330 9
imp 331 9
imp 325 332
imp 333 9
imp 334 9
imp 318 335
imp 336 9
imp 337 9
imp 22 338
imp 339 9
imp 340 9
all 341
imp 342 9
imp 343 9
all 344
imp 345 9
= 201 144
imp 347 9
imp 346 348
imp 349 9
imp 350 9
all 351
imp 352 9
imp 310 9
imp 354 220
imp 213 355
imp 356 9
imp 353 357
imp 358 9
imp 359 9
imp 311 360
imp 361 9
imp 362 9
imp 309 363
imp 364 9
imp 365 9
all 366
imp 367 9
imp 136 368
= 3 0
imp 236 370
imp 371 9
imp 369 372
imp 373 9
+ 5 3
= 13 375
imp 374 376
imp 308 377
imp 241 378
all 379
all 380
all 381
imp 120 382
all 383
all 384
all 385
= 4 5
imp 387 9
all 388
imp 389 9
= 3 5
imp 129 391
imp 116 392
all 393
imp 394 9
imp 390 395
imp 396 9
= 4 13
imp 398 9
all 399
imp 400 9
= 3 13
imp 129 402
imp 112 403
all 404
imp 405 9
imp 401 406
imp 407 9
+ 32 3
= 409 1
imp 410 9
all 411
imp 412 9
imp 413 304
imp 142 304
* 5 245
s 416
+ 417 3
= 418 55
imp 419 9
all 420
imp 421 9
+ 60 416
= 39 423
imp 424 9
all 425
imp 426 9
imp 427 9
imp 422 428
imp 429 9
imp 48 430
imp 315 431
all 432
all 433
imp 434 335
imp 435 9
imp 436 9
imp 22 437
imp 438 9
imp 439 9
all 440
imp 441 9
imp 442 9
all 443
imp 444 9
= 201 39
imp 446 9
imp 445 447
imp 448 9
imp 449 9
all 450
imp 451 9
= 4 32
imp 453 9
all 454
imp 455 9
imp 142 9
* 32 3
= 458 5
imp 459 9
all 460
imp 461 9
imp 462 9
imp 457 463
imp 456 464
imp 465 9
imp 452 466
imp 467 9
imp 468 9
imp 415 469
imp 470 9
imp 471 9
imp 414 472
imp 473 9
imp 474 9
all 475
imp 476 9
imp 408 477
imp 408 9
imp 479 370
imp 480 9
imp 478 481
imp 482 9
= 5 13
imp 484 117
imp 484 9
imp 486 370
imp 487 9
imp 485 488
imp 489 9
imp 483 490
all 491
all 492
imp 397 493
all 494
= 108 39
imp 496 9
all 497
imp 498 9
= 3 32
imp 129 500
imp 499 501
all 502
imp 503 9
imp 456 504
imp 505 9
= 5 39
imp 507 500
imp 507 9
imp 509 370
imp 510 9
imp 508 511
imp 512 9
imp 483 513
all 514
all 515
imp 102 516
imp 506 517
all 518
all 519
all 520
= 25 0
imp 522 304
= 201 49
imp 524 9
imp 445 525
imp 526 9
imp 527 9
all 528
imp 529 9
imp 522 9
imp 531 463
imp 456 532
imp 533 9
imp 530 534
imp 535 9
imp 536 9
imp 523 537
imp 538 9
imp 539 9
imp 414 540
imp 541 9
imp 542 9
all 543
imp 544 9
imp 408 545
imp 546 481
imp 547 9
imp 548 513
all 549
all 550
= 32 3
imp 102 552
imp 551 553
imp 457 554
all 555
all 556
all 557
all 558
+ 1 3
= 560 5
imp 561 9
all 562
imp 563 9
= 24 144
imp 565 9
all 566
imp 567 9
* 5 25
s 569
+ 570 3
= 571 55
imp 572 9
all 573
imp 574 9
+ 60 569
= 39 576
imp 577 9
all 578
imp 579 9
imp 580 9
imp 575 581
imp 582 9
imp 48 583
imp 568 584
all 585
all 586
+ 319 3
* 73 5
s 589
= 588 590
imp 591 9
all 592
imp 593 9
* 3 590
+ 595 144
= 13 596
imp 597 9
all 598
imp 599 9
imp 600 9
imp 594 601
imp 602 9
imp 603 9
imp 587 604
imp 605 9
imp 606 9
imp 22 607
imp 608 9
imp 609 9
all 610
imp 611 9
imp 612 9
all 613
imp 614 9
imp 615 9
imp 564 616
imp 617 9
imp 618 9
imp 408 619
imp 620 9
imp 621 9
all 622
imp 623 9
imp 624 9
all 625
imp 626 9
imp 243 304
imp 445 282
imp 629 9
imp 630 9
all 631
imp 632 9
imp 288 463
imp 456 634
imp 635 9
imp 633 636
imp 637 9
imp 638 9
imp 628 639
imp 640 9
imp 641 9
imp 414 642
imp 643 9
imp 644 9
all 645
imp 646 9
imp 408 647
imp 648 481
imp 649 9
= 5 32
imp 651 402
imp 651 9
imp 653 370
imp 654 9
imp 652 655
imp 656 9
imp 650 657
all 658
all 659
imp 660 9
imp 564 661
imp 662 9
imp 663 9
all 664
imp 665 9
imp 666 9
all 667
imp 668 9
imp 627 669
imp 669 627
imp 671 9
imp 670 672
imp 673 9
all 674
imp 675 9
imp 559 676
imp 677 9
imp 678 9
imp 521 679
imp 680 9
imp 681 9
imp 495 682
imp 683 9
imp 684 9
imp 386 685
imp 686 9
imp 687 9
imp 107 688
imp 689 9"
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
* 1 0
= 48 0
all 49
* 0 1
= 51 0
all 52
s 0
* 1 54
= 55 1
all 56
* 54 1
= 58 1
all 59
* 6 1
* 5 1
+ 62 1
= 61 63
all 64
all 65
* 1 5
= 62 67
all 68
all 69
* 17 8
* 17 5
* 17 1
+ 72 73
= 71 74
all 75
all 76
all 77
* 18 1
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 1
* 17 62
= 85 86
all 87
all 88
all 89
= 62 5
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 5
imp 97 92
all 98
imp 99 92
all 100
= 62 0
imp 102 92
all 103
imp 104 92
all 105
= 8 5
imp 107 92
all 108
imp 109 92
all 110
= 2 5
imp 112 92
all 113
imp 114 92
all 115
= 8 6
imp 117 92
all 118
imp 119 92
all 120
= 5 1
= 25 5
imp 123 92
all 124
imp 125 92
imp 122 126
all 127
all 128
v n3
+ 130 1
= 131 17
imp 132 92
all 133
imp 134 92
= 131 5
imp 136 92
all 137
imp 138 92
imp 126 139
imp 135 140
all 141
all 142
all 143
v n4
+ 145 1
= 146 130
imp 147 92
all 148
imp 149 92
+ 145 17
+ 151 1
+ 130 5
= 152 153
imp 154 92
all 155
imp 156 92
imp 126 157
imp 150 158
all 159
all 160
all 161
all 162
* 145 17
+ 164 1
* 130 5
= 165 166
imp 167 92
all 168
imp 169 92
imp 126 170
imp 150 171
all 172
all 173
all 174
all 175
+ 153 1
= 177 18
imp 178 92
all 179
imp 180 92
imp 181 135
all 182
all 183
all 184
s 17
+ 186 1
= 187 6
imp 188 92
all 189
imp 190 92
imp 126 191
all 192
all 193
= 7 5
imp 195 92
all 196
imp 197 92
imp 198 92
all 199
= 187 5
imp 201 92
all 202
imp 203 92
imp 122 92
imp 204 205
all 206
all 207
= 1 0
imp 209 92
s 1
= 5 211
imp 212 92
all 213
imp 214 92
imp 210 215
all 216
imp 126 92
= 8 17
imp 219 92
all 220
imp 221 92
imp 218 222
all 223
all 224
imp 205 204
imp 126 226
all 227
all 228
imp 222 122
imp 126 230
all 231
all 232
= 8 0
imp 234 209
all 235
all 236
* 17 211
* 5 211
= 238 239
imp 240 37
imp 135 241
all 242
all 243
all 244
all 241
all 246
all 247
s 54
+ 249 1
* 54 5
s 251
= 250 252
imp 253 92
all 254
imp 255 92
* 1 252
+ 257 54
= 17 258
imp 259 92
all 260
imp 261 92
imp 262 92
imp 256 263
imp 264 92
= 187 0
imp 266 92
all 267
imp 268 92
* 186 130
s 270
= 7 271
imp 272 92
all 273
imp 274 92
* 1 271
+ 276 5
= 145 277
imp 278 92
all 279
imp 280 92
imp 281 92
imp 275 282
imp 283 92
v n5
* 5 285
s 286
+ 287 1
s 186
* 289 130
s 290
= 288 291
imp 292 92
all 293
imp 294 92
* 1 291
+ 296 286
= 145 297
imp 298 92
all 299
imp 300 92
imp 301 92
imp 295 302
imp 303 92
imp 284 304
imp 269 305
all 306
all 307
imp 265 92
imp 308 309
imp 310 92
imp 311 92
imp 265 312
imp 313 92
imp 314 92
all 315
imp 316 92
imp 317 92
all 318
imp 319 92
all 320
+ 54 1
= 322 6
imp 323 92
all 324
imp 325 92
all 326
= 322 17
imp 328 92
all 329
imp 330 92
= 322 5
imp 332 92
all 333
imp 334 92
= 322 72
imp 336 92
all 337
imp 338 92
imp 335 339
imp 331 340
all 341
all 342
* 130 1
= 344 17
imp 345 92
all 346
imp 347 92
= 344 72
imp 349 92
all 350
imp 351 92
imp 348 352
all 353
all 354
all 355
imp 191 126
all 357
all 358
= 25 72
imp 360 92
all 361
imp 362 92
imp 335 363
all 364
all 365
= 8 130
imp 367 92
all 368
imp 369 92
= 62 17
imp 371 92
all 372
imp 373 92
imp 370 374
imp 335 375
all 376
imp 139 92
imp 377 378
imp 379 92
imp 380 92
imp 335 381
imp 382 92
imp 383 92
all 384
imp 385 92
all 386
all 387
s 130
= 7 389
imp 390 92
all 391
imp 392 92
* 389 1
+ 394 5
= 395 17
imp 396 92
all 397
imp 398 92
imp 399 92
imp 393 400
imp 401 92
imp 402 92
all 403
imp 404 92
all 405
all 406
* 271 1
+ 408 5
= 409 145
imp 410 92
all 411
imp 412 92
imp 413 92
imp 275 414
imp 415 92
imp 416 284
all 417
all 418
all 419
all 420
imp 284 92
all 422
imp 423 92
all 424
all 425
all 426
imp 335 215
all 428
* 5 5
* 5 430
s 431
= 61 432
imp 433 92
all 434
imp 435 92
imp 335 436
all 437
* 130 17
* 439 62
* 166 73
= 440 441
all 442
all 443
all 444
all 445
= 322 145
imp 447 92
all 448
imp 449 92
= 8 145
imp 451 92
all 452
imp 453 92
= 62 285
imp 455 92
all 456
imp 457 92
imp 454 458
imp 335 459
all 460
= 25 130
imp 462 92
all 463
imp 464 92
= 7 17
imp 466 92
all 467
imp 468 92
* 186 285
s 470
* 471 5
* 389 285
s 473
* 474 1
s 475
= 472 476
imp 477 92
all 478
imp 479 92
imp 480 92
all 481
imp 482 92
imp 469 483
imp 465 484
imp 461 485
imp 450 486
all 487
all 488
all 489
all 490
s 73
* 5 492
+ 493 1
* 17 494
s 495
s 72
* 497 492
= 496 498
all 499
all 500
all 501
= 62 130
imp 503 92
all 504
imp 505 92
imp 222 506
imp 335 507
all 508
= 7 130
imp 510 92
all 511
imp 512 92
* 6 145
s 514
* 515 1
* 389 145
s 517
* 518 17
s 519
= 516 520
imp 521 92
all 522
imp 523 92
imp 513 524
all 525
imp 526 92
all 527
imp 528 92
imp 509 529
imp 331 530
all 531
all 532
s 394
+ 439 5
* 534 535
+ 17 536
* 1 535
+ 538 17
* 539 389
+ 540 5
= 537 541
all 542
all 543
all 544
all 545
= 187 518
imp 547 92
all 548
imp 549 92
* 1 518
+ 551 17
= 285 552
imp 553 92
all 554
imp 555 92
imp 556 92
imp 550 557
imp 558 92
* 518 1
= 560 5
imp 561 92
all 562
imp 563 92
+ 285 5
= 565 552
imp 566 92
all 567
imp 568 92
imp 569 92
imp 550 570
imp 571 92
imp 564 572
imp 559 573
all 574
all 575
all 576
all 577
all 578
= 322 130
imp 580 92
all 581
imp 582 92
= 62 145
imp 584 92
all 585
imp 586 92
imp 370 587
imp 335 588
all 589
= 5 552
imp 591 92
all 592
imp 593 92
imp 594 92
imp 550 595
imp 596 92
= 187 285
imp 598 92
all 599
imp 600 92
v n6
* 186 602
s 603
= 7 604
imp 605 92
all 606
imp 607 92
v n7
* 1 604
+ 610 5
= 609 611
imp 612 92
all 613
imp 614 92
imp 615 92
imp 608 616
imp 617 92
= 130 611
imp 619 92
all 620
imp 621 92
imp 622 92
imp 608 623
imp 624 92
imp 618 625
imp 601 626
all 627
all 628
imp 629 92
imp 597 630
imp 631 92
imp 632 92
all 633
imp 634 92
imp 370 635
imp 590 636
imp 583 637
all 638
all 639
all 640
all 641
imp 284 454
all 643
all 644
all 645
all 646
imp 218 469
all 648
all 649
s 145
+ 651 1
s 285
= 652 653
imp 654 92
all 655
imp 656 92
* 651 5
+ 658 130
= 659 285
* 651 1
+ 661 17
= 662 285
imp 663 222
imp 660 664
imp 657 665
all 666
all 667
all 668
all 669
all 670
all 671
= 187 389
imp 673 92
all 674
imp 675 92
+ 394 17
= 677 145
imp 678 92
all 679
imp 680 92
imp 681 92
imp 676 682
imp 683 92
= 395 145
imp 685 92
all 686
imp 687 92
imp 688 92
imp 393 689
imp 690 92
imp 691 122
imp 684 692
all 693
all 694
all 695
all 696
imp 284 416
all 698
all 699
all 700
all 701
= 7 518
imp 703 92
all 704
imp 705 92
+ 551 5
= 285 707
imp 708 92
all 709
imp 710 92
imp 711 92
imp 706 712
imp 713 92
imp 714 122
imp 559 715
all 716
all 717
all 718
all 719
all 720
= 146 5
imp 722 92
all 723
imp 724 92
* 186 145
s 726
= 7 727
imp 728 92
all 729
imp 730 92
* 1 727
+ 732 5
= 130 733
imp 734 92
all 735
imp 736 92
imp 737 92
imp 731 738
imp 739 92
imp 618 740
imp 601 741
all 742
all 743
imp 744 92
all 745
imp 746 92
imp 725 747
imp 377 748
imp 335 749
all 750
all 751
all 752
all 753
+ 389 1
s 658
= 755 756
imp 757 92
all 758
imp 759 92
* 1 756
+ 761 130
= 17 762
imp 763 92
all 764
imp 765 92
imp 766 92
imp 760 767
imp 768 92
= 187 602
imp 770 92
all 771
imp 772 92
* 186 609
s 774
= 7 775
imp 776 92
all 777
imp 778 92
v n8
* 1 775
+ 781 5
= 780 782
imp 783 92
all 784
imp 785 92
imp 786 92
imp 779 787
imp 788 92
imp 789 284
imp 773 790
all 791
all 792
imp 793 92
imp 769 794
imp 795 92
imp 796 92
all 797
imp 798 92
imp 799 92
all 800
imp 801 92
all 802
all 803
all 804
all 805
* 186 780
s 807
= 7 808
imp 809 92
all 810
imp 811 92
v n9
* 1 808
+ 814 5
= 813 815
imp 816 92
all 817
imp 818 92
imp 819 92
imp 812 820
imp 821 92
imp 822 618
imp 601 823
all 824
all 825
= 187 130
imp 827 92
all 828
imp 829 92
= 285 733
imp 831 92
all 832
imp 833 92
imp 834 92
imp 731 835
imp 836 92
imp 837 618
imp 830 838
imp 826 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
* 5 609
s 848
+ 849 1
= 850 291
imp 851 92
all 852
imp 853 92
+ 296 848
= 145 855
imp 856 92
all 857
imp 858 92
imp 859 92
imp 854 860
imp 861 92
imp 284 862
imp 773 863
all 864
all 865
imp 769 92
imp 866 867
imp 868 92
imp 869 92
imp 265 870
imp 871 92
imp 872 92
all 873
imp 874 92
imp 875 92
all 876
imp 877 92
s 602
= 187 879
imp 880 92
all 881
imp 882 92
imp 883 863
all 884
all 885
* 130 285
s 887
+ 888 1
s 651
* 890 5
s 891
= 889 892
imp 893 92
all 894
imp 895 92
* 1 892
+ 897 887
= 17 898
imp 899 92
all 900
imp 901 92
imp 902 92
imp 896 903
imp 904 92
imp 905 92
imp 886 906
imp 907 92
imp 908 92
imp 265 909
imp 910 92
imp 911 92
all 912
imp 913 92
imp 914 92
all 915
imp 916 92
imp 878 917
all 918
all 919
all 920
imp 878 92
all 922
imp 923 92
all 924
all 925
= 73 5
imp 927 92
all 928
imp 929 92
= 344 5
imp 931 92
all 932
imp 933 92
imp 930 934
imp 348 935
all 936
all 937
all 938
* 5 602
s 940
+ 941 1
= 942 291
imp 943 92
all 944
imp 945 92
+ 296 940
= 145 947
imp 948 92
all 949
imp 950 92
imp 951 92
imp 946 952
imp 953 92
imp 284 954
imp 269 955
all 956
all 957
= 755 252
imp 959 92
all 960
imp 961 92
+ 257 130
= 17 963
imp 964 92
all 965
imp 966 92
imp 967 92
imp 962 968
imp 969 92
imp 970 92
imp 958 971
imp 972 92
imp 973 92
imp 265 974
imp 975 92
imp 976 92
all 977
imp 978 92
imp 979 92
all 980
imp 981 92
= 1 54
imp 982 983
all 984
all 985
= 755 892
imp 987 92
all 988
imp 989 92
+ 897 130
= 17 991
imp 992 92
all 993
imp 994 92
imp 995 92
imp 990 996
imp 997 92
imp 998 92
imp 886 999
imp 1000 92
imp 1001 92
imp 265 1002
imp 1003 92
imp 1004 92
all 1005
imp 1006 92
imp 1007 92
all 1008
imp 1009 92
= 187 609
imp 1011 92
all 1012
imp 1013 92
* 5 780
s 1015
+ 1016 1
= 1017 291
imp 1018 92
all 1019
imp 1020 92
+ 296 1015
= 145 1022
imp 1023 92
all 1024
imp 1025 92
imp 1026 92
imp 1021 1027
imp 1028 92
imp 284 1029
imp 1014 1030
all 1031
all 1032
* 653 5
s 1034
= 755 1035
imp 1036 92
all 1037
imp 1038 92
* 1 1035
+ 1040 130
= 17 1041
imp 1042 92
all 1043
imp 1044 92
imp 1045 92
imp 1039 1046
imp 1047 92
imp 1048 92
imp 1033 1049
imp 1050 92
imp 1051 92
imp 265 1052
imp 1053 92
imp 1054 92
all 1055
imp 1056 92
imp 1057 92
all 1058
imp 1059 92
* 1 130
= 5 1061
imp 1062 92
imp 1060 1063
imp 1064 92
imp 1065 92
all 1066
imp 1067 92
imp 1010 1068
all 1069
all 1070
all 1071
= 652 1035
imp 1073 92
all 1074
imp 1075 92
+ 1040 145
= 17 1077
imp 1078 92
all 1079
imp 1080 92
imp 1081 92
imp 1076 1082
imp 1083 92
imp 1084 92
imp 1033 1085
imp 1086 92
imp 1087 92
imp 265 1088
imp 1089 92
imp 1090 92
all 1091
imp 1092 92
imp 1093 92
all 1094
imp 1095 92
imp 1060 122
imp 1096 1097
all 1098
all 1099
all 1100
all 1101
* 5 813
s 1103
+ 1104 1
= 1105 291
imp 1106 92
all 1107
imp 1108 92
+ 296 1103
= 145 1110
imp 1111 92
all 1112
imp 1113 92
imp 1114 92
imp 1109 1115
imp 1116 92
imp 284 1117
imp 773 1118
all 1119
all 1120
imp 1121 867
imp 1122 92
imp 1123 92
imp 265 1124
imp 1125 92
imp 1126 92
all 1127
imp 1128 92
imp 1129 92
all 1130
imp 1131 92
+ 780 602
= 187 1133
imp 1134 92
all 1135
imp 1136 92
imp 1137 1118
all 1138
all 1139
* 285 130
s 1141
+ 1142 1
+ 602 145
s 1144
* 1145 5
s 1146
= 1143 1147
imp 1148 92
all 1149
imp 1150 92
* 1 1147
+ 1152 1141
= 17 1153
imp 1154 92
all 1155
imp 1156 92
imp 1157 92
imp 1151 1158
imp 1159 92
imp 1160 92
imp 1140 1161
imp 1162 92
imp 1163 92
imp 265 1164
imp 1165 92
imp 1166 92
all 1167
imp 1168 92
imp 1169 92
all 1170
imp 1171 92
imp 1132 1172
all 1173
all 1174
imp 878 1175
all 1176
all 1177
all 1178
= 187 780
imp 1180 92
all 1181
imp 1182 92
imp 1183 1118
all 1184
all 1185
* 879 5
s 1187
= 652 1188
imp 1189 92
all 1190
imp 1191 92
* 1 1188
+ 1193 145
= 17 1194
imp 1195 92
all 1196
imp 1197 92
imp 1198 92
imp 1192 1199
imp 1200 92
imp 1201 92
imp 1186 1202
imp 1203 92
imp 1204 92
imp 265 1205
imp 1206 92
imp 1207 92
all 1208
imp 1209 92
imp 1210 92
all 1211
imp 1212 92
imp 1014 1118
all 1214
all 1215
imp 1216 1049
imp 1217 92
imp 1218 92
imp 265 1219
imp 1220 92
imp 1221 92
all 1222
imp 1223 92
imp 1224 92
all 1225
imp 1226 92
imp 1227 930
imp 1213 1228
imp 150 1229
all 1230
all 1231
all 1232
all 1233
all 1234
= 17 0
imp 1236 92
* 439 1
= 1238 166
imp 1239 92
all 1240
imp 1241 92
imp 1242 930
imp 1237 1243
all 1244
all 1245
all 1246
= 250 285
imp 1248 92
all 1249
imp 1250 92
v n10
* 5 1252
s 1253
+ 1254 1
= 1255 291
imp 1256 92
all 1257
imp 1258 92
+ 296 1253
= 145 1260
imp 1261 92
all 1262
imp 1263 92
imp 1264 92
imp 1259 1265
imp 1266 92
imp 284 1267
imp 1014 1268
all 1269
all 1270
imp 1271 1049
imp 1272 92
imp 1273 92
imp 265 1274
imp 1275 92
imp 1276 92
all 1277
imp 1278 92
imp 1279 92
all 1280
imp 1281 92
= 67 130
imp 1282 1283
all 1284
* 285 1
= 1286 5
imp 1287 92
all 1288
imp 1289 92
imp 1290 92
= 187 813
imp 1292 92
all 1293
imp 1294 92
imp 1295 1268
all 1296
all 1297
s 609
* 1299 5
s 1300
= 755 1301
imp 1302 92
all 1303
imp 1304 92
* 1 1301
+ 1306 130
= 17 1307
imp 1308 92
all 1309
imp 1310 92
imp 1311 92
imp 1305 1312
imp 1313 92
imp 1314 92
imp 1298 1315
imp 1316 92
imp 1317 92
imp 265 1318
imp 1319 92
imp 1320 92
all 1321
imp 1322 92
imp 1323 92
all 1324
imp 1325 92
imp 1326 587
all 1327
= 146 17
imp 1329 92
all 1330
imp 1331 92
imp 1328 1332
imp 1332 1328
imp 1334 92
imp 1333 1335
imp 1336 92
imp 1291 1337
imp 1285 1338
imp 1237 1339
imp 1251 1340
all 1341
all 1342
all 1343
all 1344
all 1345
+ 285 1
= 1347 54
imp 1348 92
all 1349
imp 1350 92
imp 1351 1236
= 130 0
imp 1353 1236
imp 1183 1268
all 1355
all 1356
= 755 1188
imp 1358 92
all 1359
imp 1360 92
+ 1193 130
= 17 1362
imp 1363 92
all 1364
imp 1365 92
imp 1366 92
imp 1361 1367
imp 1368 92
imp 1369 92
imp 1357 1370
imp 1371 92
imp 1372 92
imp 265 1373
imp 1374 92
imp 1375 92
all 1376
imp 1377 92
imp 1378 92
all 1379
imp 1380 92
* 1 17
= 1382 145
imp 1383 92
imp 1381 1384
imp 1385 92
imp 1386 92
all 1387
imp 1388 92
imp 1353 92
= 1286 17
imp 1391 92
all 1392
imp 1393 92
imp 1394 92
imp 1390 1395
imp 1251 1396
imp 1397 92
imp 1389 1398
imp 1399 92
imp 1400 92
imp 1354 1401
imp 1402 92
imp 1403 92
imp 1352 1404
imp 1405 92
imp 1227 1283
imp 1406 1407
all 1408
all 1409
all 1410
all 1411
all 1412
= 146 54
imp 1414 92
all 1415
imp 1416 92
= 5 0
imp 1417 1418
imp 1236 1418
imp 1283 92
imp 1227 1421
imp 1422 92
imp 1423 92
all 1424
imp 1425 92
= 250 145
imp 1427 92
all 1428
imp 1429 92
* 145 1
= 1431 5
imp 1432 92
all 1433
imp 1434 92
imp 1435 92
imp 1237 1436
imp 1430 1437
imp 1438 92
imp 1426 1439
imp 1440 92
imp 1441 92
imp 1420 1442
imp 1443 92
imp 1444 92
imp 1419 1445
imp 1446 92
all 1407
imp 1447 1448
all 1449
all 1450
all 1451
all 1452
imp 1447 1438
all 1454
all 1455
all 1456
all 1457
imp 1227 587
all 1459
imp 1447 1460
all 1461
all 1462
all 1463
all 1464
= 131 54
imp 1466 92
all 1467
imp 1468 92
imp 1469 1418
= 0 0
imp 1471 1418
= 67 0
imp 1473 92
imp 1060 1474
imp 1475 92
imp 1476 92
all 1477
imp 1478 92
= 250 130
imp 1480 92
all 1481
imp 1482 92
imp 1471 92
imp 934 92
imp 1484 1485
imp 1483 1486
imp 1487 92
imp 1479 1488
imp 1489 92
imp 1490 92
imp 1472 1491
imp 1492 92
imp 1493 92
imp 1470 1494
imp 1495 92
imp 1496 1418
all 1497
all 1498
all 1499
imp 1447 1419
all 1501
all 1502
all 1503
all 1504
+ 602 1
= 1506 54
imp 1507 92
all 1508
imp 1509 92
imp 1510 1353
= 145 0
imp 1512 1353
v n11
* 5 1514
s 1515
+ 1516 1
= 1517 291
imp 1518 92
all 1519
imp 1520 92
+ 296 1515
= 145 1522
imp 1523 92
all 1524
imp 1525 92
imp 1526 92
imp 1521 1527
imp 1528 92
imp 284 1529
imp 1295 1530
all 1531
all 1532
imp 1533 1315
imp 1534 92
imp 1535 92
imp 265 1536
imp 1537 92
imp 1538 92
all 1539
imp 1540 92
imp 1541 92
all 1542
imp 1543 92
= 1061 285
imp 1545 92
imp 1544 1546
imp 1547 92
imp 1548 92
all 1549
imp 1550 92
= 250 602
imp 1552 92
all 1553
imp 1554 92
imp 1512 92
* 602 1
= 1557 130
imp 1558 92
all 1559
imp 1560 92
imp 1561 92
imp 1556 1562
imp 1555 1563
imp 1564 92
imp 1551 1565
imp 1566 92
imp 1567 92
imp 1513 1568
imp 1569 92
imp 1570 92
imp 1511 1571
imp 1572 92
imp 1510 1418
imp 1512 1418
imp 1014 1530
all 1576
all 1577
imp 1578 1049
imp 1579 92
imp 1580 92
imp 265 1581
imp 1582 92
imp 1583 92
all 1584
imp 1585 92
imp 1586 92
all 1587
imp 1588 92
= 67 285
imp 1590 92
imp 1589 1591
imp 1592 92
imp 1593 92
all 1594
imp 1595 92
= 1557 5
imp 1597 92
all 1598
imp 1599 92
imp 1600 92
imp 1556 1601
imp 1555 1602
imp 1603 92
imp 1596 1604
imp 1605 92
imp 1606 92
imp 1575 1607
imp 1608 92
imp 1609 92
imp 1574 1610
imp 1611 92
= 130 5
imp 1612 1613
imp 1573 1614
all 1615
all 1616
all 1617
all 1618
all 1619
all 1620
imp 1612 92
all 1622
imp 1623 92
= 1 17
imp 1624 1625
all 1626
imp 1447 1627
all 1628
all 1629
all 1630
all 1631
imp 234 92
all 1633
imp 1634 92
imp 1635 209
all 1636
imp 374 374
imp 105 1638
all 1639
imp 1640 92
imp 95 1641
imp 1642 92
imp 1643 92
imp 105 1644
imp 1645 92
all 1646
+ 72 1
= 1648 130
imp 1649 92
imp 513 1650
imp 1651 92
imp 1652 92
all 1653
imp 1654 92
imp 1655 92
all 1656
imp 1657 92
imp 335 1658
all 1659
all 1660
= 1 130
imp 1236 1662
+ 344 5
= 1664 145
imp 1665 92
all 1666
imp 1667 92
imp 1668 92
imp 513 1669
imp 1670 92
imp 583 1671
imp 1672 92
imp 1663 1673
imp 1674 92
imp 1652 1675
all 1676
all 1677
all 1678
all 1679
imp 1418 1625
+ 73 5
= 1682 130
imp 1683 92
all 1684
imp 1685 92
imp 1686 92
imp 469 1687
imp 1688 92
imp 331 1689
imp 1690 92
imp 1681 1691
imp 1692 92
imp 1693 92
all 1694
imp 1695 92
all 1696
all 1697
imp 506 374
imp 587 1699
all 1700
imp 1701 92
imp 374 1702
imp 1703 92
imp 1704 92
imp 506 1705
imp 1706 92
imp 587 374
imp 506 1708
all 1709
imp 1710 92
imp 506 1711
imp 1712 92
imp 1713 92
imp 374 1714
imp 1715 92
imp 1707 1716
all 1717
all 1718
all 1719
= 344 18
imp 1721 92
all 1722
imp 1723 92
imp 1724 934
imp 348 1725
all 1726
all 1727
all 1728
imp 1724 348
imp 934 1730
all 1731
all 1732
all 1733
+ 17 166
+ 0 344
= 1735 1736
imp 1737 92
all 1738
imp 1739 92
imp 1740 92
all 1741
imp 1742 92
imp 1743 930
all 1744
all 1745
* 285 5
+ 145 1747
+ 130 1286
= 1748 1749
imp 1750 92
all 1751
imp 1752 92
imp 1753 92
all 1754
imp 1755 92
+ 130 1747
+ 17 1286
= 1757 1758
imp 1759 92
all 1760
imp 1761 92
imp 1762 92
all 1763
imp 1764 92
= 1748 1758
imp 1766 92
all 1767
imp 1768 92
imp 1769 92
all 1770
imp 1771 92
imp 1765 1772
imp 1756 1773
all 1774
all 1775
all 1776
all 1777
* 145 5
+ 130 1779
+ 17 1431
= 1780 1781
imp 1782 92
all 1783
imp 1784 92
imp 1785 92
all 1786
imp 1787 92
+ 17 1779
+ 130 1431
= 1789 1790
imp 1791 92
all 1792
imp 1793 92
imp 1794 92
all 1795
imp 1796 92
imp 1788 1797
all 1798
all 1799
all 1800
= 1431 130
imp 1802 92
all 1803
imp 1804 92
imp 1788 1765
imp 1805 1806
all 1807
all 1808
all 1809
all 1810
imp 930 1743
all 1812
all 1813
imp 458 374
imp 587 1815
all 1816
imp 1817 92
imp 587 1818
imp 1819 92
imp 1820 92
imp 506 1821
imp 1822 92
imp 506 1815
all 1824
imp 1825 92
imp 587 1826
imp 1827 92
imp 1828 92
imp 374 1829
imp 1830 92
imp 1823 1831
imp 1756 1832
all 1833
all 1834
all 1835
all 1836
= 7 145
imp 1838 92
all 1839
imp 1840 92
+ 439 1
= 1842 145
imp 1843 92
imp 1841 1844
imp 1845 92
imp 1846 92
all 1847
imp 1848 92
imp 583 1849
imp 1850 92
imp 1420 1851
imp 1852 92
imp 1652 1853
all 1854
all 1855
all 1856
all 1857
imp 1418 209
imp 331 1655
imp 1860 92
imp 1859 1861
imp 1862 92
imp 1863 92
all 1864
imp 1865 92
all 1866
all 1867
= 755 285
imp 1869 92
all 1870
imp 1871 92
* 145 130
+ 1873 17
= 1874 285
imp 1875 92
imp 1872 1876
imp 1877 92
= 7 285
imp 1879 92
all 1880
imp 1881 92
+ 1779 1
= 1883 285
imp 1884 92
imp 1882 1885
imp 1886 92
= 17 1
imp 1888 92
imp 1613 1889
imp 1890 92
imp 1887 1891
imp 1878 1892
all 1893
all 1894
all 1895
all 1896
all 1897
all 1898
imp 1675 1652
imp 1853 1900
imp 583 1901
all 1902
all 1903
all 1904
all 1905
imp 1675 1649
imp 1853 1907
all 1908
all 1909
all 1910
all 1911
+ 145 344
= 1735 1913
imp 1914 92
all 1915
imp 1916 92
imp 1917 92
all 1918
imp 1919 92
imp 1693 1920
all 1921
all 1922
all 1923
= 5 17
imp 1353 1925
= 187 145
imp 1927 92
all 1928
imp 1929 92
+ 1431 17
= 1931 130
imp 1932 92
all 1933
imp 1934 92
imp 1935 92
imp 1930 1936
imp 1937 92
imp 450 1938
imp 1939 92
imp 1926 1940
imp 1941 92
imp 458 1708
all 1943
imp 1944 92
imp 506 1945
imp 1946 92
imp 1947 92
imp 587 1948
imp 1949 92
imp 1831 1950
imp 1942 1951
all 1952
all 1953
all 1954
all 1955
imp 1707 92
all 1957
imp 1958 92
imp 465 1959
all 1960
all 1961
all 1962
all 1959
all 1964
imp 930 1242
all 1966
all 1967
all 1968
= 344 285
imp 1970 92
all 1971
imp 1972 92
= 344 145
imp 1974 92
all 1975
imp 1976 92
= 62 602
imp 1978 92
all 1979
imp 1980 92
imp 458 587
imp 1981 1982
all 1983
imp 1984 92
imp 1977 1985
imp 1986 92
imp 1987 92
imp 1973 1988
imp 1989 92
* 17 285
= 62 1991
imp 1992 92
all 1993
imp 1994 92
* 17 145
= 62 1996
imp 1997 92
all 1998
imp 1999 92
* 17 130
= 62 2001
imp 2002 92
all 2003
imp 2004 92
imp 2000 2005
imp 1995 2006
imp 1990 2007
all 2008
all 2009
all 2010
all 2011
all 2012
imp 122 930
all 2014
all 2015
imp 374 983
imp 506 2017
all 2018
= 58 17
imp 2020 92
all 2021
imp 2022 92
= 62 54
imp 2024 92
all 2025
imp 2026 92
imp 374 2027
imp 506 2028
all 2029
imp 2030 92
imp 100 2031
imp 2032 92
imp 2033 92
imp 2023 2034
imp 2035 92
imp 2019 2036
all 2037
all 2038
imp 506 983
imp 374 2040
all 2041
= 62 439
imp 2043 92
all 2044
imp 2045 92
imp 2046 506
imp 506 2046
imp 2048 92
imp 2047 2049
imp 2050 92
imp 2042 2051
all 2052
all 2053
all 2054
imp 587 983
imp 374 2056
all 2057
imp 2046 374
imp 374 2046
imp 2060 92
imp 2059 2061
imp 2062 92
imp 2058 2063
all 2064
all 2065
all 2066
imp 983 92
imp 2068 1662
imp 587 2069
all 2070
imp 2071 92
imp 1483 2072
imp 2073 92
imp 348 92
imp 352 92
imp 1485 2076
imp 2075 2077
imp 2074 2078
all 2079
all 2080
all 2081
= 250 609
imp 2083 92
all 2084
imp 2085 92
= 62 780
imp 2087 92
all 2088
imp 2089 92
= 1 609
imp 2068 2091
imp 2090 2092
all 2093
imp 2094 92
imp 2086 2095
imp 2096 92
= 285 0
imp 2098 92
+ 609 1
= 2100 54
imp 2101 92
all 2102
imp 2103 92
imp 2104 1353
imp 2098 1353
v n12
* 5 2107
s 2108
+ 2109 1
= 2110 291
imp 2111 92
all 2112
imp 2113 92
+ 296 2108
= 145 2115
imp 2116 92
all 2117
imp 2118 92
imp 2119 92
imp 2114 2120
imp 2121 92
imp 284 2122
imp 1295 2123
all 2124
all 2125
imp 2126 1315
imp 2127 92
imp 2128 92
imp 265 2129
imp 2130 92
imp 2131 92
all 2132
imp 2133 92
imp 2134 92
all 2135
imp 2136 92
= 1382 602
imp 2138 92
imp 2137 2139
imp 2140 92
imp 2141 92
all 2142
imp 2143 92
* 609 1
= 2145 17
imp 2146 92
all 2147
imp 2148 92
imp 2149 92
imp 2099 2150
imp 2086 2151
imp 2152 92
imp 2144 2153
imp 2154 92
imp 2155 92
imp 2106 2156
imp 2157 92
imp 2158 92
imp 2105 2159
imp 2160 92
imp 2104 1236
imp 1512 1236
imp 1183 2123
all 2164
all 2165
imp 2166 1370
imp 2167 92
imp 2168 92
imp 265 2169
imp 2170 92
imp 2171 92
all 2172
imp 2173 92
imp 2174 92
all 2175
imp 2176 92
imp 2177 1591
imp 2178 92
imp 2179 92
all 2180
imp 2181 92
= 2145 5
imp 2183 92
all 2184
imp 2185 92
imp 2186 92
imp 1556 2187
imp 2086 2188
imp 2189 92
imp 2182 2190
imp 2191 92
imp 2192 92
imp 2163 2193
imp 2194 92
imp 2195 92
imp 2162 2196
imp 2197 92
+ 130 17
= 2199 0
imp 2104 2200
* 285 145
= 2202 0
imp 2203 2200
+ 813 780
= 187 2205
imp 2206 92
all 2207
imp 2208 92
imp 2209 2123
all 2210
all 2211
+ 609 602
s 2213
* 2214 5
s 2215
= 755 2216
imp 2217 92
all 2218
imp 2219 92
* 1 2216
+ 2221 130
= 17 2222
imp 2223 92
all 2224
imp 2225 92
imp 2226 92
imp 2220 2227
imp 2228 92
imp 2229 92
imp 2212 2230
imp 2231 92
imp 2232 92
imp 265 2233
imp 2234 92
imp 2235 92
all 2236
imp 2237 92
imp 2238 92
all 2239
imp 2240 92
* 1 72
* 602 285
= 2242 2243
imp 2244 92
imp 2241 2245
imp 2246 92
imp 2247 92
all 2248
imp 2249 92
imp 2203 92
= 2145 72
imp 2252 92
all 2253
imp 2254 92
imp 2255 92
imp 2251 2256
imp 2086 2257
imp 2258 92
imp 2250 2259
imp 2260 92
imp 2261 92
imp 2204 2262
imp 2263 92
imp 2264 92
imp 2201 2265
imp 2266 92
imp 2198 2267
imp 2161 2268
imp 1556 2269
imp 2099 2270
imp 2097 2271
all 2272
all 2273
all 2274
all 2275
all 2276
all 2277
all 2278
imp 1418 92
imp 2203 1353
= 67 2243
imp 2282 92
imp 2137 2283
imp 2284 92
imp 2285 92
all 2286
imp 2287 92
imp 2251 2187
imp 2086 2289
imp 2290 92
imp 2288 2291
imp 2292 92
imp 2293 92
imp 2281 2294
imp 2295 92
imp 2296 92
imp 2105 2297
imp 2298 92
imp 2299 92
all 2300
imp 2301 92
imp 2098 1236
= 67 602
imp 2304 92
imp 2177 2305
imp 2306 92
imp 2307 92
all 2308
imp 2309 92
imp 2099 2187
imp 2086 2311
imp 2312 92
imp 2310 2313
imp 2314 92
imp 2315 92
imp 2303 2316
imp 2317 92
imp 2318 92
imp 2162 2319
imp 2320 92
imp 2321 92
all 2322
imp 2323 92
imp 2104 1418
imp 1014 2123
all 2326
all 2327
imp 2328 1049
imp 2329 92
imp 2330 92
imp 265 2331
imp 2332 92
imp 2333 92
all 2334
imp 2335 92
imp 2336 92
all 2337
imp 2338 92
imp 2339 1591
imp 2340 92
imp 2341 92
all 2342
imp 2343 92
imp 2344 2190
imp 2345 92
imp 2346 92
imp 1575 2347
imp 2348 92
imp 2349 92
imp 2325 2350
imp 2351 92
imp 2352 92
all 2353
imp 2354 92
= 17 8
imp 2355 2356
imp 2324 2357
imp 2302 2358
all 2359
all 2360
all 2361
imp 210 2362
imp 2280 2363
imp 2074 2364
all 2365
all 2366
all 2367
= 62 609
imp 2369 92
all 2370
imp 2371 92
= 1 602
imp 2068 2373
imp 2372 2374
all 2375
imp 2376 92
imp 1555 2377
imp 2378 92
imp 2379 2302
imp 2379 92
imp 2381 1236
imp 2382 92
imp 2380 2383
imp 2384 92
imp 2379 2324
imp 2381 1418
imp 2387 92
imp 2386 2388
imp 2389 92
imp 2379 2355
imp 2381 209
imp 2392 92
imp 2391 2393
imp 2394 92
imp 2395 2356
imp 2390 2396
imp 2385 2397
all 2398
all 2399
all 2400
imp 210 2401
imp 2280 2402
all 2403
all 2404
all 2405
imp 1496 92
all 2407
imp 2408 92
imp 2409 209
all 2410
all 2411
= 250 17
imp 2413 92
all 2414
imp 2415 92
imp 2068 1625
imp 506 2417
all 2418
imp 2419 92
imp 2416 2420
imp 2421 92
imp 2422 2409
imp 2422 92
imp 2424 209
imp 2425 92
imp 2423 2426
imp 2427 92
imp 2428 209
all 2429
all 2430
imp 930 92
imp 1447 92
all 2433
imp 2434 92
imp 2435 209
all 2436
imp 2432 2437
all 2438
all 2439
imp 210 126
imp 930 2441
all 2442
all 2443
= 51 5
imp 2445 92
all 2446
imp 2447 92
imp 2448 209
all 2449
imp 374 122
imp 930 2451
all 2452
all 2453
imp 2027 983
all 2455
= 25 54
imp 2457 92
all 2458
imp 2459 92
imp 2460 2437
all 2461
all 2462
= 54 0
imp 2464 1418
= 67 54
imp 2466 92
imp 1060 2467
imp 2468 92
imp 2469 92
all 2470
imp 2471 92
imp 2464 92
imp 2473 1485
imp 1483 2474
imp 2475 92
imp 2472 2476
imp 2477 92
imp 2478 92
imp 2465 2479
imp 2480 92
imp 2481 92
imp 1470 2482
imp 2483 92
imp 2484 92
all 2485
imp 2486 92
imp 2487 209
all 2488
all 2489
imp 2422 2487
imp 2491 2426
imp 2492 92
imp 2493 209
all 2494
all 2495
imp 2019 2401
all 2497
all 2498
all 2499
imp 878 335
all 2501
all 2502
imp 335 2503
all 2504
imp 209 1418
= 55 5
imp 2507 92
imp 1060 2508
imp 2509 92
imp 2510 92
all 2511
imp 2512 92
= 344 54
imp 2514 92
all 2515
imp 2516 92
imp 2517 92
imp 210 2518
imp 1483 2519
imp 2520 92
imp 2513 2521
imp 2522 92
imp 2523 92
imp 2506 2524
imp 2525 92
imp 2526 92
imp 1470 2527
imp 2528 92
imp 878 2529
imp 1483 2530
all 2531
all 2532
all 2533
imp 1351 1418
imp 1282 1421
imp 2536 92
imp 2537 92
all 2538
imp 2539 92
imp 1237 1291
imp 1251 2541
imp 2542 92
imp 2540 2543
imp 2544 92
imp 2545 92
imp 1420 2546
imp 2547 92
imp 2548 92
imp 2535 2549
imp 2550 92
imp 2551 92
all 2552
imp 2553 92
imp 2554 1625
imp 1096 2555
all 2556
all 2557
imp 2416 2558
all 2559
all 2560
= 187 54
imp 2562 92
all 2563
imp 2564 92
imp 2565 305
all 2566
all 2567
* 249 5
s 2569
= 755 2570
imp 2571 92
all 2572
imp 2573 92
* 1 2570
+ 2575 130
= 17 2576
imp 2577 92
all 2578
imp 2579 92
imp 2580 92
imp 2574 2581
imp 2582 92
imp 2583 92
imp 2568 2584
imp 2585 92
imp 2586 92
imp 265 2587
imp 2588 92
imp 2589 92
all 2590
imp 2591 92
imp 2592 92
all 2593
imp 2594 92
all 2595
= 250 5
imp 2597 92
all 2598
imp 2599 92
imp 1060 1421
imp 2601 92
imp 2602 92
all 2603
imp 2604 92
imp 1237 1485
imp 1483 2606
imp 2607 92
imp 2605 2608
imp 2609 92
imp 2610 92
imp 1420 2611
imp 2612 92
imp 2613 92
imp 1470 2614
imp 2615 92
imp 2616 92
all 2617
imp 2618 92
imp 2619 983
all 2620
imp 2600 2621
all 2622
= 1 5
imp 2068 2624
imp 374 2625
all 2626
imp 2627 92
imp 2600 2628
imp 2629 92
imp 2422 2619
imp 2631 2426
imp 2632 92
imp 2633 983
all 2634
imp 2630 2635
all 2636
imp 930 122
imp 2014 92
imp 2638 2639
imp 2640 92
imp 2630 2641
imp 2422 2642
all 2643
all 2644
= 652 130
imp 2646 92
all 2647
imp 2648 92
s 164
+ 2650 1
= 2651 166
imp 2652 92
all 2653
imp 2654 92
imp 126 2655
imp 331 2656
imp 2649 2657
all 2658
all 2659
all 2660
all 2661
imp 2435 92
all 2663
imp 2664 92
all 2665
all 2666
imp 1353 1418
= 67 145
imp 2669 92
imp 1060 2670
imp 2671 92
imp 2672 92
all 2673
imp 2674 92
imp 1390 1485
imp 1483 2676
imp 2677 92
imp 2675 2678
imp 2679 92
imp 2680 92
imp 2668 2681
imp 2682 92
imp 2683 92
imp 1470 2684
imp 2685 92
imp 2686 92
all 2687
imp 2688 92
imp 2422 2689
imp 2690 2426
imp 2691 92
imp 2692 92
all 2693
imp 2694 92
all 2695
all 2696
imp 2630 92
imp 2692 209
all 2699
imp 2698 2700
all 2701
all 2702
imp 2692 335
all 2704
imp 2705 2630
all 2706
all 2707
imp 374 92
imp 2709 2700
all 2710
all 2711
imp 2705 374
all 2713
all 2714
imp 2692 210
all 2716
imp 2717 374
all 2718
all 2719
imp 2717 122
imp 2422 2721
all 2722
all 2723
imp 1381 2670
imp 2725 92
imp 2726 92
all 2727
imp 2728 92
imp 1390 1291
imp 1251 2730
imp 2731 92
imp 2729 2732
imp 2733 92
imp 2734 92
imp 1354 2735
imp 2736 92
imp 2737 92
imp 1352 2738
imp 2739 92
imp 2740 92
all 2741
imp 2742 92
imp 1282 2670
imp 2744 92
imp 2745 92
all 2746
imp 2747 92
imp 2748 2732
imp 2749 92
imp 2750 92
imp 2668 2751
imp 2752 92
imp 2753 92
imp 2535 2754
imp 2755 92
imp 2756 92
all 2757
imp 2758 92
imp 2759 122
imp 2743 2760
all 2761
all 2762
all 2763
all 2764
imp 1417 1236
imp 1186 1370
imp 2767 92
imp 2768 92
imp 265 2769
imp 2770 92
imp 2771 92
all 2772
imp 2773 92
imp 2774 92
all 2775
imp 2776 92
imp 2777 1591
imp 2778 92
imp 2779 92
all 2780
imp 2781 92
imp 1556 1436
imp 1430 2783
imp 2784 92
imp 2782 2785
imp 2786 92
imp 2787 92
imp 2163 2788
imp 2789 92
imp 2790 92
imp 2766 2791
imp 2792 92
imp 2793 92
all 2794
imp 2795 92
imp 2074 2796
imp 2074 92
imp 2798 1418
imp 2799 92
imp 2797 2800
imp 2801 92
imp 1227 1591
imp 2803 92
imp 2804 92
all 2805
imp 2806 92
imp 2807 2785
imp 2808 92
imp 2809 92
imp 1575 2810
imp 2811 92
imp 2812 92
imp 1419 2813
imp 2814 92
imp 2815 92
all 2816
imp 2817 92
imp 2074 2818
imp 2798 209
imp 2820 92
imp 2819 2821
imp 2822 92
imp 2823 122
imp 2802 2824
all 2825
all 2826
all 2827
all 2828
imp 1925 983
imp 1925 92
imp 2831 209
imp 2832 92
imp 2830 2833
imp 2834 92
imp 2692 2835
all 2836
all 2837
imp 2630 2838
all 2839
* 5 0
s 2841
+ 2842 1
= 2843 291
imp 2844 92
all 2845
imp 2846 92
+ 296 2841
= 145 2848
imp 2849 92
all 2850
imp 2851 92
imp 2852 92
imp 2847 2853
imp 2854 92
imp 284 2855
imp 883 2856
all 2857
all 2858
imp 2859 999
imp 2860 92
imp 2861 92
imp 265 2862
imp 2863 92
imp 2864 92
all 2865
imp 2866 92
imp 2867 92
all 2868
imp 2869 92
imp 2870 209
all 2871
all 2872
imp 1271 1085
imp 2874 92
imp 2875 92
imp 265 2876
imp 2877 92
imp 2878 92
all 2879
imp 2880 92
imp 2881 92
all 2882
imp 2883 92
= 1 285
imp 2068 2885
imp 1981 2886
all 2887
imp 2888 92
imp 1251 2889
imp 2890 92
imp 1589 1421
imp 2892 92
imp 2893 92
all 2894
imp 2895 92
imp 1237 1601
imp 1555 2897
imp 2898 92
imp 2896 2899
imp 2900 92
imp 2901 92
imp 1420 2902
imp 2903 92
imp 2904 92
imp 1574 2905
imp 2906 92
imp 2907 92
all 2908
imp 2909 92
imp 2891 2910
imp 2891 92
imp 2912 209
imp 2913 92
imp 2911 2914
imp 2915 92
= 1 2001
imp 2916 2917
imp 2884 2918
all 2919
all 2920
all 2921
imp 2692 2922
all 2923
all 2924
all 2925
= 5 145
imp 2927 1662
imp 2927 92
imp 2929 209
imp 2930 92
imp 2928 2931
imp 2932 92
imp 2692 2933
all 2934
all 2935
imp 878 2936
imp 2074 2937
all 2938
all 2939
all 2940
imp 2624 92
imp 2942 92
imp 2068 2943
imp 2944 92
imp 2945 92
imp 374 2946
imp 2947 92
imp 2948 92
all 2949
imp 2950 92
imp 2698 2951
imp 2600 2952
all 2953
imp 210 2280
imp 930 2955
all 2956
all 2957
imp 469 92
imp 2600 2959
imp 2960 92
imp 2961 92
imp 374 2962
imp 2963 92
imp 2964 92
all 2965
imp 2966 92
imp 2698 2967
imp 2600 2968
all 2969
* 0 0
+ 2971 1
= 2972 0
imp 2973 92
all 2974
imp 2975 92
* 54 54
= 322 2977
imp 2978 92
all 2979
imp 2980 92
imp 2981 92
imp 2976 2982
imp 2983 92
imp 204 92
imp 2985 222
all 2986
all 2987
s 430
+ 2989 1
* 6 6
= 2990 2991
imp 2992 92
all 2993
imp 2994 92
all 2995
+ 430 1
= 2997 430
imp 2998 92
all 2999
imp 3000 92
imp 2995 92
imp 3001 3002
imp 3003 92
all 3004
= 2997 17
imp 3006 92
all 3007
imp 3008 92
= 187 2991
imp 3010 92
all 3011
imp 3012 92
imp 3013 92
imp 3009 3014
imp 3015 92
= 2997 389
imp 3017 92
all 3018
imp 3019 92
s 389
+ 3021 1
= 3022 2991
imp 3023 92
all 3024
imp 3025 92
imp 3026 92
imp 3020 3027
imp 3028 92
imp 3029 92
all 3030
imp 3031 92
imp 3016 3032
all 3033
all 3034
imp 3016 92
all 3036
imp 3037 92
all 3038
= 5 54
imp 3040 92
imp 205 2698
imp 3041 3042
imp 930 3043
all 3044
all 3045
imp 204 2698
imp 2416 3047
imp 930 3048
all 3049
all 3050
= 7 430
imp 3052 92
all 3053
imp 3054 92
imp 2600 3055
all 3056
imp 3016 469
imp 2416 3058
all 3059
all 3060
all 3058
imp 2600 3062
all 3063
* 17 17
+ 3065 1
= 3066 130
imp 3067 92
all 3068
imp 3069 92
= 2997 130
imp 3071 92
all 3072
imp 3073 92
= 755 2991
imp 3075 92
all 3076
imp 3077 92
imp 3078 92
imp 3074 3079
imp 3080 92
imp 3081 126
imp 3070 3082
all 3083
all 3084
all 3085
all 3082
imp 3087 2709
imp 2600 3088
all 3089
imp 3090 92
imp 2600 3091
imp 3092 92
imp 2630 3093
imp 3093 2630
imp 3095 92
imp 3094 3096
imp 3097 92
all 3098
imp 506 92
imp 222 3100
imp 2600 3101
all 3102
imp 3103 2422
imp 3013 3104
imp 2416 3105
all 3106
all 3107
= 250 249
imp 3109 92
all 3110
imp 3111 92
= 62 249
imp 3113 92
all 3114
imp 3115 92
= 1 249
imp 2068 3117
imp 3116 3118
all 3119
imp 3120 92
imp 3112 3121
imp 3122 92
imp 2630 2709
imp 3124 92
imp 3125 92
all 3126
imp 3127 92
imp 2068 3128
all 3129
imp 1060 374
all 3131
imp 2554 139
all 3133
imp 3132 3134
imp 3134 3132
imp 3136 92
imp 3135 3137
imp 3138 92
imp 210 3139
imp 1483 3140
all 3141
all 3142
all 3143
= 1 145
imp 2068 3145
imp 458 3146
all 3147
imp 3148 92
imp 1430 3149
imp 3150 92
imp 3151 2554
imp 3151 92
imp 3153 209
imp 3154 92
imp 3152 3155
imp 3156 92
imp 3157 139
all 3158
imp 3132 3159
imp 3159 3132
imp 3161 92
imp 3160 3162
imp 3163 92
imp 210 3164
imp 2074 3165
all 3166
all 3167
all 3168
imp 2074 2435
imp 3170 2821
imp 3171 92
imp 3172 335
all 3173
imp 930 3174
imp 3174 930
imp 3176 92
imp 3175 3177
imp 3178 92
imp 210 3179
imp 2422 3180
all 3181
all 3182
imp 374 2705
imp 2280 3184
imp 2630 3185
all 3186
all 3187
imp 2777 2305
imp 3189 92
imp 3190 92
all 3191
imp 3192 92
imp 2099 1436
imp 1430 3194
imp 3195 92
imp 3193 3196
imp 3197 92
imp 3198 92
imp 2303 3199
imp 3200 92
imp 3201 92
imp 2766 3202
imp 3203 92
imp 3204 92
all 3205
imp 3206 92
imp 2074 3207
imp 3208 2800
imp 3209 92
imp 2823 126
imp 3210 3211
all 3212
all 3213
imp 2630 3214
all 3215
imp 3216 930
imp 210 3217
all 3218
imp 210 3219
all 3220
imp 878 587
imp 2802 3222
all 3223
all 3224
all 3225
all 3226
imp 1510 1236
imp 1183 1530
all 3229
all 3230
imp 3231 1370
imp 3232 92
imp 3233 92
imp 265 3234
imp 3235 92
imp 3236 92
all 3237
imp 3238 92
imp 3239 92
all 3240
imp 3241 92
imp 3242 1591
imp 3243 92
imp 3244 92
all 3245
imp 3246 92
imp 3247 1604
imp 3248 92
imp 3249 92
imp 2163 3250
imp 3251 92
imp 3252 92
imp 3228 3253
imp 3254 92
imp 3255 92
all 3256
imp 3257 92
imp 2891 3258
imp 2912 1418
imp 3260 92
imp 3259 3261
imp 3262 92
imp 1589 2670
imp 3264 92
imp 3265 92
all 3266
imp 3267 92
imp 1390 1601
imp 1555 3269
imp 3270 92
imp 3268 3271
imp 3272 92
imp 3273 92
imp 2668 3274
imp 3275 92
imp 3276 92
imp 1574 3277
imp 3278 92
imp 3279 92
all 3280
imp 3281 92
imp 2891 3282
imp 3283 2914
imp 3284 92
imp 3285 126
imp 3263 3286
all 3287
all 3288
imp 210 3289
imp 2280 3290
imp 930 3291
all 3292
all 3293
all 3294
imp 930 3216
imp 3296 92
imp 3217 3297
imp 3298 92
imp 210 3299
imp 2280 3300
all 3301
all 3302
= 602 0
imp 3304 1418
= 67 609
imp 3306 92
imp 1060 3307
imp 3308 92
imp 3309 92
all 3310
imp 3311 92
imp 3304 92
imp 3313 1485
imp 1483 3314
imp 3315 92
imp 3312 3316
imp 3317 92
imp 3318 92
imp 3305 3319
imp 3320 92
imp 3321 92
imp 1470 3322
imp 3323 92
imp 3324 92
all 3325
imp 3326 92
imp 2422 3327
imp 3328 2426
imp 3329 92
= 5 130
imp 3331 1625
imp 3331 92
imp 3333 209
imp 3334 92
imp 3332 3335
imp 3336 92
imp 3330 3337
all 3338
all 3339
imp 2098 1418
imp 1060 2305
imp 3342 92
imp 3343 92
all 3344
imp 3345 92
imp 2099 1485
imp 1483 3347
imp 3348 92
imp 3346 3349
imp 3350 92
imp 3351 92
imp 3341 3352
imp 3353 92
imp 3354 92
imp 1470 3355
imp 3356 92
imp 3357 92
all 3358
imp 3359 92
imp 2422 3360
imp 3361 2426
imp 3362 92
imp 3363 3337
all 3364
all 3365
= 130 17
imp 3366 3367
imp 3340 3368
imp 1237 3369
imp 1390 3370
all 3371
all 3372
all 3373
all 3374
imp 3330 2933
all 3376
all 3377
= 130 1
imp 878 3379
imp 3378 3380
imp 1390 3381
all 3382
all 3383
all 3384
all 3385
imp 601 955
all 3387
all 3388
+ 653 1
* 389 5
s 3391
= 3390 3392
imp 3393 92
all 3394
imp 3395 92
* 1 3392
+ 3397 285
= 17 3398
imp 3399 92
all 3400
imp 3401 92
imp 3402 92
imp 3396 3403
imp 3404 92
imp 3405 92
imp 3389 3406
imp 3407 92
imp 3408 92
imp 265 3409
imp 3410 92
imp 3411 92
all 3412
imp 3413 92
imp 3414 92
all 3415
imp 3416 92
imp 3417 92
imp 335 3418
imp 3419 92
imp 3420 92
imp 2422 3421
imp 3422 92
imp 3423 92
all 3424
imp 3425 92
imp 3426 92
all 3427
imp 3428 92
imp 3366 92
imp 335 3430
imp 3431 92
imp 3432 92
all 3433
imp 3434 92
imp 3435 92
all 3436
imp 3437 92
imp 3429 3438
imp 3438 3429
imp 3440 92
imp 3439 3441
imp 3442 92
all 3443
imp 3444 92
imp 3386 3445
imp 3446 92
imp 3447 92
imp 2941 3448
imp 3449 92
imp 3450 92
imp 2840 3451
imp 3452 92
imp 3453 92
imp 2500 3454
imp 3455 92
hyp
mp 926 3457 3457
mp 2500 3457 3457
mp 2840 3457 3457
mp 2941 3457 3457
mp 3386 3457 3457
mp 3444 3462 3457
intro 3463
mp 3447 3461 3464
intro 3465
mp 3450 3460 3466
intro 3467
mp 3453 3459 3468
intro 3469
mp 3456 3458 3470
intro 3471
intro 3472
imp 3340 92
imp 335 3474
imp 3475 92
imp 3476 92
all 3477
imp 3478 92
imp 3479 92
all 3480
imp 3481 92
= 609 0
imp 3483 1418
= 67 780
imp 3485 92
imp 1060 3486
imp 3487 92
imp 3488 92
all 3489
imp 3490 92
imp 3483 92
imp 3492 1485
imp 1483 3493
imp 3494 92
imp 3491 3495
imp 3496 92
imp 3497 92
imp 3484 3498
imp 3499 92
imp 3500 92
imp 1470 3501
imp 3502 92
imp 3503 92
all 3504
imp 3505 92
imp 2422 3506
imp 3507 2426
imp 3508 92
imp 3509 3337
all 3510
all 3511
imp 3512 92
imp 335 3513
imp 3514 92
imp 3515 92
all 3516
imp 3517 92
imp 3518 92
all 3519
imp 3520 92
imp 2927 1625
imp 3522 2931
imp 3523 92
imp 3330 3524
all 3525
all 3526
imp 3527 92
imp 335 3528
imp 3529 92
imp 3530 92
all 3531
imp 3532 92
spec 3519 5 3457
spec 3531 1 3457
mp 335 3457 3457
imp 773 1030
all 3537
all 3538
imp 3539 867
imp 3540 92
imp 3541 92
imp 265 3542
imp 3543 92
imp 3544 92
all 3545
imp 3546 92
imp 3547 92
all 3548
imp 3549 92
= 5 285
imp 3551 1662
imp 3551 92
imp 3553 209
imp 3554 92
imp 3552 3555
imp 3556 92
imp 2692 3557
all 3558
all 3559
imp 3550 3560
imp 3151 3561
all 3562
spec 2940 5 3457
spec 3563 1 3564
spec 2938 17 3565
mp 2422 3566 3457
mp 3417 3567 3457
mp 3366 3536 3568
intro 3569
mp 3432 3535 3570
intro 3571
mp 3533 3534 3572
intro 3573
intro 3574
mp 3417 3457 3457
intro 3576
intro 3577
mp 3419 3457 3578
intro 3579
dne 3580
mp 3417 3575 3581
intro 3582
intro 3536
intro 3584
mp 3419 3457 3585
intro 3586
dne 3587
mp 335 3583 3588
intro 3589
mp 3420 3457 3457
intro 3591
intro 3592
mp 3422 3457 3593
intro 3594
dne 3595
mp 3420 3590 3596
intro 3597
mp 2422 3457 3457
intro 3599
intro 3600
mp 3422 3457 3601
intro 3602
dne 3603
mp 2422 3598 3604
intro 3605
mp 3423 3606 3457
mp 3521 3457 3607
intro 3608
gen 3609
mp 3425 3457 3610
intro 3611
dne 3612
mp 3482 3457 3613
intro 3614
gen 3615
mp 3428 3457 3616
intro 3617
dne 3618
intro 3619
mp 3439 3457 3620
+ 879 1
= 3622 3392
imp 3623 92
all 3624
imp 3625 92
+ 3397 602
= 17 3627
imp 3628 92
all 3629
imp 3630 92
imp 3631 92
imp 3626 3632
imp 3633 92
imp 3634 92
imp 3389 3635
imp 3636 92
imp 3637 92
imp 265 3638
imp 3639 92
imp 3640 92
all 3641
imp 3642 92
imp 3643 92
all 3644
imp 3645 92
imp 3646 92
imp 335 3647
imp 3648 92
imp 3649 92
imp 2422 3650
imp 3651 92
imp 3652 92
all 3653
imp 3654 92
imp 3655 92
all 3656
imp 3657 92
+ 1299 1
= 3659 3392
imp 3660 92
all 3661
imp 3662 92
+ 3397 609
= 17 3664
imp 3665 92
all 3666
imp 3667 92
imp 3668 92
imp 3663 3669
imp 3670 92
imp 3671 92
imp 3389 3672
imp 3673 92
imp 3674 92
imp 265 3675
imp 3676 92
imp 3677 92
all 3678
imp 3679 92
imp 3680 92
all 3681
imp 3682 92
imp 3683 92
imp 335 3684
imp 3685 92
imp 3686 92
imp 2422 3687
imp 3688 92
imp 3689 92
all 3690
imp 3691 92
imp 3692 92
all 3693
imp 3694 92
imp 3550 92
all 3696
imp 3697 92
spec 925 5 3457
spec 3698 1 3699
s 780
+ 3701 1
= 3702 3392
imp 3703 92
all 3704
imp 3705 92
+ 3397 780
= 17 3707
imp 3708 92
all 3709
imp 3710 92
imp 3711 92
imp 3706 3712
imp 3713 92
imp 3714 92
imp 3389 3715
imp 3716 92
imp 3717 92
imp 265 3718
imp 3719 92
imp 3720 92
all 3721
imp 3722 92
imp 3723 92
all 3724
imp 3725 92
imp 3726 92
imp 335 3727
imp 3728 92
imp 3729 92
imp 2422 3730
imp 3731 92
imp 3732 92
all 3733
imp 3734 92
imp 3735 92
all 3736
imp 3737 92
imp 601 1030
all 3739
all 3740
imp 3741 3672
imp 3742 92
imp 3743 92
imp 265 3744
imp 3745 92
imp 3746 92
all 3747
imp 3748 92
imp 3749 92
all 3750
imp 3751 92
imp 3752 92
imp 335 3753
imp 3754 92
imp 3755 92
imp 3151 3756
imp 3757 92
imp 3758 92
all 3759
imp 3760 92
spec 3736 17 3457
= 3622 756
imp 3763 92
all 3764
imp 3765 92
+ 761 602
= 17 3767
imp 3768 92
all 3769
imp 3770 92
imp 3771 92
imp 3766 3772
imp 3773 92
imp 3774 92
imp 866 3775
imp 3776 92
imp 3777 92
imp 265 3778
imp 3779 92
imp 3780 92
all 3781
imp 3782 92
imp 3783 92
all 3784
imp 3785 92
imp 3786 92
imp 331 3787
imp 3788 92
imp 3789 92
imp 2074 3790
imp 3791 92
spec 3759 5 3457
mp 2074 3457 3457
mp 331 3457 3457
imp 3551 3145
imp 3796 3555
imp 3797 92
imp 3509 3798
all 3799
all 3800
= 145 1
imp 1060 3802
imp 3801 3803
imp 1556 3804
= 780 0
imp 3806 1418
= 67 813
imp 3808 92
imp 1060 3809
imp 3810 92
imp 3811 92
all 3812
imp 3813 92
imp 3806 92
imp 3815 1485
imp 1483 3816
imp 3817 92
imp 3814 3818
imp 3819 92
imp 3820 92
imp 3807 3821
imp 3822 92
imp 3823 92
imp 1470 3824
imp 3825 92
imp 3826 92
all 3827
imp 3828 92
imp 2422 3829
imp 3830 2426
imp 3831 92
= 5 602
imp 3833 1662
imp 3833 92
imp 3835 209
imp 3836 92
imp 3834 3837
imp 3838 92
imp 3832 3839
all 3840
all 3841
= 285 1
imp 1132 3843
imp 3842 3844
imp 2099 3845
all 3846
= 813 0
imp 3848 1418
= 67 1252
imp 3850 92
imp 1060 3851
imp 3852 92
imp 3853 92
all 3854
imp 3855 92
imp 3848 92
imp 3857 1485
imp 1483 3858
imp 3859 92
imp 3856 3860
imp 3861 92
imp 3862 92
imp 3849 3863
imp 3864 92
imp 3865 92
imp 1470 3866
imp 3867 92
imp 3868 92
all 3869
imp 3870 92
imp 2422 3871
imp 3872 2426
imp 3873 92
imp 3874 2933
all 3875
all 3876
= 602 1
imp 878 3878
imp 3877 3879
imp 3313 3880
all 3881
all 3882
spec 3385 130 3457
spec 3883 17 3884
spec 3847 5 3885
spec 3805 1 3886
mp 1390 3887 3457
mp 3378 3888 3457
mp 878 3889 3457
refl 130
law 3891
subst 3145 130 1 3890 3892
subst 1060 1 130 3893 3457
mp 3786 3795 3894
intro 3895
mp 3789 3794 3896
intro 3897
mp 3792 3793 3898
intro 3899
mp 3761 3762 3900
intro 3901
mp 3738 3457 3902
intro 3903
gen 3904
mp 923 3700 3905
intro 3906
dne 3907
intro 3908
imp 2823 92
all 3910
imp 3363 92
all 3912
imp 3913 92
spec 2696 17 3457
spec 3914 5 3915
imp 1227 1474
imp 3917 92
imp 3918 92
all 3919
imp 3920 92
imp 1484 1436
imp 1430 3922
imp 3923 92
imp 3921 3924
imp 3925 92
imp 3926 92
imp 1472 3927
imp 3928 92
imp 3929 92
imp 1419 3930
imp 3931 92
imp 3932 92
all 3933
imp 3934 92
imp 2074 3935
imp 3936 2821
imp 3937 92
= 0 5
= 0 1
imp 3940 92
imp 335 3941
spec 207 0 3457
spec 3942 5 3943
mp 331 3944 3457
= 17 17
imp 3946 2624
imp 3946 92
imp 3948 209
imp 3949 92
imp 3947 3950
imp 1282 2305
imp 3952 92
imp 3953 92
all 3954
imp 3955 92
imp 2099 1291
imp 1251 3957
imp 3958 92
imp 3956 3959
imp 3960 92
imp 3961 92
imp 3341 3962
imp 3963 92
imp 3964 92
imp 2535 3965
imp 3966 92
imp 3967 92
all 3968
imp 3969 92
imp 3151 3970
imp 3971 3155
imp 3972 92
= 130 130
imp 3974 1625
imp 3974 92
imp 3976 209
imp 3977 92
imp 3975 3978
imp 3979 92
imp 3973 3980
spec 3377 17 3457
spec 3981 1 3982
mp 2823 3983 3457
mp 3947 3457 3457
intro 3985
intro 3986
mp 3951 3984 3987
intro 3988
dne 3989
refl 17
law 3991
mp 3946 3990 3992
imp 1282 1474
imp 3994 92
imp 3995 92
all 3996
imp 3997 92
imp 1484 1291
imp 1251 3999
imp 4000 92
imp 3998 4001
imp 4002 92
imp 4003 92
imp 1472 4004
imp 4005 92
imp 4006 92
imp 2535 4007
imp 4008 92
imp 4009 92
all 4010
imp 4011 92
imp 3151 4012
imp 4013 3155
imp 4014 92
imp 4015 209
spec 2430 17 3457
spec 4016 1 4017
mp 3938 4018 3457
refl 1
law 4020
subst 2624 1 0 4019 4021
subst 3940 1 5 3993 4022
mp 3939 3945 4023
intro 4024
imp 1418 1236
= 67 17
imp 4027 92
imp 1381 4028
imp 4029 92
imp 4030 92
all 4031
imp 4032 92
imp 2280 1291
imp 1251 4034
imp 4035 92
imp 4033 4036
imp 4037 92
imp 4038 92
imp 4026 4039
imp 4040 92
imp 4041 92
imp 1352 4042
imp 4043 92
imp 4044 92
all 4045
imp 4046 92
imp 3151 4047
imp 3153 1418
imp 4049 92
imp 4048 4050
imp 4051 92
subst 4052 130 0 3457 3457
mp 3938 4025 4053
mp 92 3457 4054
intro 4055
gen 4056
mp 3911 3916 4057
intro 4058
dne 4059
intro 4060
mp 1237 3909 4061
intro 4062
imp 2823 335
all 4064
imp 3363 335
all 4066
imp 4067 2630
spec 2707 17 3457
spec 4068 5 4069
subst 2624 1 5 3993 4021
subst 335 5 1 4071 3457
intro 4072
gen 4073
mp 4065 4070 4074
mp 2422 4063 4075
intro 4076
mp 3366 3457 3457
intro 4078
intro 4079
mp 3431 3457 4080
intro 4081
dne 4082
mp 3366 4077 4083
intro 4084
mp 3431 3457 3585
intro 4086
dne 4087
mp 335 4085 4088
intro 4089
mp 3432 4090 3457
mp 3695 3457 4091
intro 4092
gen 4093
mp 3434 3457 4094
intro 4095
dne 4096
mp 3658 3457 4097
intro 4098
gen 4099
mp 3437 3457 4100
intro 4101
dne 4102
intro 4103
mp 3440 3621 4104
intro 4105
gen 4106
mp 3444 3473 4107
intro 4108
imp 3551 1625
imp 4110 3555
imp 4111 92
imp 3509 4112
all 4113
all 4114
imp 1060 1591
imp 4116 92
imp 4117 92
all 4118
imp 4119 92
imp 1556 1485
imp 1483 4121
imp 4122 92
imp 4120 4123
imp 4124 92
imp 4125 92
imp 1575 4126
imp 4127 92
imp 4128 92
imp 1470 4129
imp 4130 92
imp 4131 92
all 4132
imp 4133 92
imp 2422 4134
imp 4135 2426
imp 4136 92
imp 4137 4112
all 4138
all 4139
= 145 5
imp 4140 4141
imp 4115 4142
imp 2280 4143
imp 1556 4144
imp 3832 3337
all 4146
all 4147
= 285 17
imp 3366 4149
imp 4148 4150
imp 1237 4151
imp 2099 4152
all 4153
imp 3874 3337
all 4155
all 4156
= 602 17
imp 3366 4158
imp 4157 4159
imp 1237 4160
imp 3313 4161
all 4162
all 4163
spec 3374 130 3457
spec 4164 1 4165
spec 4154 17 4166
spec 4145 5 4167
mp 1390 4168 3457
spec 3942 1 3943
imp 1060 335
imp 1132 335
all 4172
spec 2504 17 3457
= 322 249
imp 4175 92
all 4176
imp 4177 92
imp 2600 335
imp 4178 4179
imp 126 335
imp 331 4181
all 4182
spec 143 54 3457
spec 4183 249 4184
spec 4180 17 4185
spec 120 54 3457
mp 4178 4186 4187
mp 1483 3457 3457
intro 4189
intro 4190
mp 2073 3457 4191
intro 4192
dne 4193
mp 1483 4188 4194
mp 583 4174 4195
spec 4173 5 4196
spec 4171 1 4197
mp 878 4198 3457
mp 335 4170 4199
subst 2624 1 0 3457 4021
mp 3940 4200 4201
intro 4202
mp 210 4169 4203
mp 3378 4204 3457
imp 2692 3798
all 4206
all 4207
imp 1060 4208
imp 3151 4209
imp 2692 3839
all 4211
all 4212
imp 1132 4213
imp 2891 4214
all 4215
spec 2940 17 3457
spec 4216 5 4217
spec 4210 1 4218
mp 2074 4219 3457
mp 878 4220 3457
mp 2936 4205 4221
intro 4222
imp 3973 335
all 4224
imp 3330 335
all 4226
imp 4227 2630
spec 2707 130 3457
spec 4228 17 4229
imp 1589 3307
imp 4231 92
imp 4232 92
all 4233
imp 4234 92
imp 3313 1601
imp 1555 4236
imp 4237 92
imp 4235 4238
imp 4239 92
imp 4240 92
imp 3305 4241
imp 4242 92
imp 4243 92
imp 1574 4244
imp 4245 92
imp 4246 92
all 4247
imp 4248 92
imp 2891 4249
imp 4250 2914
imp 4251 92
= 145 145
imp 4253 1662
imp 4253 92
imp 4255 209
imp 4256 92
imp 4254 4257
imp 4258 92
imp 4252 4259
spec 3800 130 3457
spec 4260 1 4261
mp 3973 4262 3457
mp 3975 3457 3457
intro 4264
intro 4265
mp 3979 4263 4266
intro 4267
dne 4268
mp 3974 4269 3892
subst 2624 1 17 4270 4021
= 0 17
imp 4272 92
= 2 130
imp 4274 92
all 4275
imp 4276 92
imp 3941 335
imp 115 4278
spec 228 0 3457
spec 4279 17 4280
spec 115 17 3457
mp 4277 4281 4282
refl 0
law 4284
subst 209 0 17 3457 4285
mp 1236 3457 4286
intro 4287
mp 4273 4283 4288
subst 335 17 1 4271 4289
intro 4290
gen 4291
mp 4225 4230 4292
mp 2074 4223 4293
mp 3379 3457 4294
intro 4295
imp 269 863
all 4297
all 4298
imp 4299 971
imp 4300 92
imp 4301 92
imp 265 4302
imp 4303 92
imp 4304 92
all 4305
imp 4306 92
imp 4307 92
all 4308
imp 4309 92
imp 269 1030
all 4311
all 4312
imp 4313 971
imp 4314 92
imp 4315 92
imp 265 4316
imp 4317 92
imp 4318 92
all 4319
imp 4320 92
imp 4321 92
all 4322
imp 4323 92
imp 4324 983
spec 985 17 3457
spec 4325 1 4326
= 652 3392
imp 4328 92
all 4329
imp 4330 92
+ 3397 145
= 17 4332
imp 4333 92
all 4334
imp 4335 92
imp 4336 92
imp 4331 4337
imp 4338 92
imp 4339 92
imp 3741 4340
imp 4341 92
imp 4342 92
imp 265 4343
imp 4344 92
imp 4345 92
all 4346
imp 4347 92
imp 4348 92
all 4349
imp 4350 92
subst 4351 5 0 3457 3457
mp 4310 4327 4352
subst 2624 1 54 4353 4021
= 1431 54
imp 4355 92
all 4356
imp 4357 92
spec 2455 130 3457
imp 3483 1236
imp 2777 3486
imp 4361 92
imp 4362 92
all 4363
imp 4364 92
imp 3492 1436
imp 1430 4366
imp 4367 92
imp 4365 4368
imp 4369 92
imp 4370 92
imp 4360 4371
imp 4372 92
imp 4373 92
imp 2766 4374
imp 4375 92
imp 4376 92
all 4377
imp 4378 92
imp 2074 4379
imp 4380 2800
imp 4381 92
imp 1227 2467
imp 4383 92
imp 4384 92
all 4385
imp 4386 92
imp 2473 1436
imp 1430 4388
imp 4389 92
imp 4387 4390
imp 4391 92
imp 4392 92
imp 2465 4393
imp 4394 92
imp 4395 92
imp 1419 4396
imp 4397 92
imp 4398 92
all 4399
imp 4400 92
imp 2074 4401
imp 4402 2821
imp 4403 92
imp 4404 126
imp 4382 4405
all 4406
all 4407
imp 2630 4408
all 4409
imp 4410 4358
imp 4358 4410
imp 4412 92
imp 4411 4413
imp 3806 1236
imp 2777 3809
imp 4416 92
imp 4417 92
all 4418
imp 4419 92
imp 3815 1436
imp 1430 4421
imp 4422 92
imp 4420 4423
imp 4424 92
imp 4425 92
imp 4415 4426
imp 4427 92
imp 4428 92
imp 2766 4429
imp 4430 92
imp 4431 92
all 4432
imp 4433 92
imp 2074 4434
imp 4435 2800
imp 4436 92
imp 4437 3211
all 4438
all 4439
imp 2630 4440
all 4441
imp 4442 1290
imp 1290 4442
imp 4444 92
imp 4443 4445
imp 4446 92
imp 210 4447
imp 1556 4448
spec 3302 130 3457
spec 4449 54 4450
mp 1390 4451 3457
= 0 54
= 322 54
imp 4454 92
all 4455
imp 4456 92
spec 3942 54 3943
spec 326 0 3457
mp 4457 4458 4459
refl 54
law 4461
subst 983 54 0 3457 4462
mp 4453 4460 4463
intro 4464
mp 2473 4452 4465
mp 4411 3457 3457
intro 4467
intro 4468
mp 4414 4466 4469
intro 4470
dne 4471
imp 1888 139
spec 128 5 3457
spec 4473 1 4474
imp 1282 2467
imp 4476 92
imp 4477 92
all 4478
imp 4479 92
imp 2473 1291
imp 1251 4481
imp 4482 92
imp 4480 4483
imp 4484 92
imp 4485 92
imp 2465 4486
imp 4487 92
imp 4488 92
imp 2535 4489
imp 4490 92
imp 4491 92
all 4492
imp 4493 92
imp 3151 4494
imp 4495 3155
imp 4496 92
imp 4497 209
spec 2495 17 3457
spec 4498 1 4499
mp 4404 4500 3457
subst 2624 1 0 4501 4021
= 17 285
imp 4503 92
imp 4503 1418
imp 4504 1418
imp 4506 92
imp 4505 4507
imp 1282 3809
imp 4509 92
imp 4510 92
all 4511
imp 4512 92
imp 3815 1291
imp 1251 4514
imp 4515 92
imp 4513 4516
imp 4517 92
imp 4518 92
imp 3807 4519
imp 4520 92
imp 4521 92
imp 2535 4522
imp 4523 92
imp 4524 92
all 4525
imp 4526 92
imp 3151 4527
imp 4528 3155
imp 4529 92
= 130 602
imp 4531 209
imp 4531 92
imp 4533 209
imp 4534 92
imp 4532 4535
imp 4536 92
imp 4530 4537
= 5 609
imp 4539 209
imp 4539 92
imp 4541 209
imp 4542 92
imp 4540 4543
imp 4544 92
imp 3874 4545
all 4546
= 1252 0
imp 4548 1418
= 67 1514
imp 4550 92
imp 1060 4551
imp 4552 92
imp 4553 92
all 4554
imp 4555 92
imp 4548 92
imp 4557 1485
imp 1483 4558
imp 4559 92
imp 4556 4560
imp 4561 92
imp 4562 92
imp 4549 4563
imp 4564 92
imp 4565 92
imp 1470 4566
imp 4567 92
imp 4568 92
all 4569
imp 4570 92
imp 2422 4571
imp 4572 2426
imp 4573 92
= 5 780
imp 4575 1625
imp 4575 92
imp 4577 209
imp 4578 92
imp 4576 4579
imp 4580 92
imp 4574 4581
all 4582
all 4583
subst 4584 145 0 3457 3457
spec 4547 17 4585
spec 4538 5 4586
mp 4382 4587 3457
mp 4506 3457 3457
intro 4589
intro 4590
mp 4508 4588 4591
intro 4592
dne 4593
mp 4504 4594 3457
mp 1418 3457 4595
intro 4596
mp 4505 3457 3457
intro 4598
intro 4599
mp 4508 4588 4600
intro 4601
dne 4602
mp 4503 4603 3457
mp 1418 3457 4604
intro 4605
mp 4504 4597 4606
intro 4607
dne 4608
subst 1888 0 1 4502 4609
mp 122 4475 4610
intro 4611
intro 4612
gen 4613
gen 4614
intro 4615
gen 4616
mp 4410 4472 4617
mp 4358 4359 4618
subst 3802 54 1 4354 4619
mp 3379 3457 4620
intro 4621
mp 2280 4296 4622
intro 4623
dne 4624
intro 4625
intro 4626
intro 4627
gen 4628
gen 4629
gen 4630
gen 4631
mp 3386 4109 4632
intro 4633
imp 458 3802
imp 1290 4635
spec 2453 130 3457
spec 4636 17 4637
imp 1227 3307
imp 4639 92
imp 4640 92
all 4641
imp 4642 92
imp 3313 1436
imp 1430 4644
imp 4645 92
imp 4643 4646
imp 4647 92
imp 4648 92
imp 3305 4649
imp 4650 92
imp 4651 92
imp 1419 4652
imp 4653 92
imp 4654 92
all 4655
imp 4656 92
imp 2074 4657
imp 4658 2821
imp 4659 92
imp 4660 126
imp 4382 4661
all 4662
all 4663
imp 2630 4664
all 4665
imp 4666 1805
imp 1805 4666
imp 4668 92
imp 4667 4669
spec 4449 17 4450
mp 1390 4671 3457
mp 1237 4672 3457
mp 4667 3457 3457
intro 4674
intro 4675
mp 4670 4673 4676
intro 4677
dne 4678
= 17 145
imp 4680 92
imp 4680 1662
imp 4681 209
imp 4683 92
imp 4682 4684
imp 1282 3486
imp 4686 92
imp 4687 92
all 4688
imp 4689 92
imp 3492 1291
imp 1251 4691
imp 4692 92
imp 4690 4693
imp 4694 92
imp 4695 92
imp 3484 4696
imp 4697 92
imp 4698 92
imp 2535 4699
imp 4700 92
imp 4701 92
all 4702
imp 4703 92
imp 3151 4704
imp 4705 3155
imp 4706 92
= 130 285
imp 4708 3145
imp 4708 92
imp 4710 209
imp 4711 92
imp 4709 4712
imp 4713 92
imp 4707 4714
imp 3833 2885
imp 4716 3837
imp 4717 92
imp 3832 4718
all 4719
spec 4720 17 3457
spec 4715 1 4721
mp 4660 4722 3457
mp 4683 3457 3457
intro 4724
intro 4725
mp 4685 4723 4726
intro 4727
dne 4728
mp 4681 4729 3457
subst 2624 1 0 4730 4021
imp 4680 3331
imp 4681 1418
imp 4733 92
imp 4732 4734
imp 4530 4714
imp 3874 4718
all 4737
spec 4738 17 3457
spec 4736 5 4739
mp 4382 4740 3457
mp 4733 3457 3457
intro 4742
intro 4743
mp 4735 4741 4744
intro 4745
dne 4746
mp 4681 4747 3457
subst 1888 0 1 4731 4748
mp 122 3457 4749
intro 4750
mp 4682 3457 3457
intro 4752
intro 4753
mp 4685 4723 4754
intro 4755
dne 4756
mp 4680 4757 3457
subst 2624 1 130 4758 4021
mp 4732 3457 3457
intro 4760
intro 4761
mp 4735 4741 4762
intro 4763
dne 4764
mp 4680 4765 3457
subst 1888 130 1 4759 4766
mp 122 3457 4767
intro 4768
mp 4681 4751 4769
intro 4770
dne 4771
mp 122 4475 4772
intro 4773
intro 4774
gen 4775
gen 4776
intro 4777
gen 4778
mp 4666 4679 4779
mp 1805 4638 4780
imp 3304 1236
imp 2777 3307
imp 4783 92
imp 4784 92
all 4785
imp 4786 92
imp 4787 4646
imp 4788 92
imp 4789 92
imp 4782 4790
imp 4791 92
imp 4792 92
imp 2766 4793
imp 4794 92
imp 4795 92
all 4796
imp 4797 92
imp 2074 4798
imp 4799 2800
imp 4800 92
imp 1227 3486
imp 4802 92
imp 4803 92
all 4804
imp 4805 92
imp 4806 4368
imp 4807 92
imp 4808 92
imp 3484 4809
imp 4810 92
imp 4811 92
imp 1419 4812
imp 4813 92
imp 4814 92
all 4815
imp 4816 92
imp 2074 4817
imp 4818 2821
imp 4819 92
imp 4820 126
imp 4801 4821
all 4822
all 4823
imp 2630 4824
all 4825
imp 4826 1977
imp 1977 4826
imp 4828 92
imp 4827 4829
imp 4382 3211
all 4831
all 4832
imp 2630 4833
all 4834
imp 4835 1435
imp 1435 4835
imp 4837 92
imp 4836 4838
imp 4839 92
imp 210 4840
imp 1390 4841
spec 3302 17 3457
spec 4842 130 4843
mp 1237 4844 3457
mp 1390 4845 3457
mp 4827 3457 3457
intro 4847
intro 4848
mp 4830 4846 4849
intro 4850
dne 4851
spec 4715 5 4721
mp 4801 4853 3457
mp 4735 4854 4744
intro 4855
dne 4856
mp 4681 4857 3457
refl 5
law 4859
subst 1625 5 0 4858 4860
spec 4736 1 4739
mp 4820 4862 3457
mp 4685 4863 4726
intro 4864
dne 4865
mp 4681 4866 3457
subst 122 0 5 4861 4867
mp 2624 3457 4868
intro 4869
mp 4735 4854 4762
intro 4871
dne 4872
mp 4680 4873 3457
subst 1625 5 130 4874 4860
mp 4685 4863 4754
intro 4876
dne 4877
mp 4680 4878 3457
subst 122 130 5 4875 4879
mp 2624 3457 4880
intro 4881
mp 4681 4870 4882
intro 4883
dne 4884
subst 2624 1 5 4885 4021
mp 122 4475 4886
intro 4887
intro 4888
gen 4889
gen 4890
intro 4891
gen 4892
mp 4826 4852 4893
mp 1977 4781 4894
intro 4895
intro 4896
intro 4897
intro 4898
gen 4899
gen 4900
gen 4901
gen 4902
mp 3375 4634 4903
intro 4904
imp 4801 3211
all 4906
all 4907
imp 2630 4908
all 4909
imp 4910 934
imp 210 4911
spec 3220 5 3457
mp 2280 4913 3457
spec 4912 1 4914
mp 210 4915 3457
mp 3216 4916 3457
intro 4917
mp 3217 3457 4918
imp 1381 3307
imp 4920 92
imp 4921 92
all 4922
imp 4923 92
imp 3313 1291
imp 1251 4925
imp 4926 92
imp 4924 4927
imp 4928 92
imp 4929 92
imp 4782 4930
imp 4931 92
imp 4932 92
imp 1352 4933
imp 4934 92
imp 4935 92
all 4936
imp 4937 92
imp 3151 4938
imp 4939 4050
imp 4940 92
imp 3151 2759
imp 4942 3155
imp 4943 92
imp 4944 126
imp 4941 4945
all 4946
all 4947
imp 210 4948
imp 1390 4949
imp 1435 4950
spec 3294 1 3457
spec 3293 17 4952
spec 4951 5 4953
mp 348 4954 3457
mp 1237 4955 3457
mp 2280 4956 3457
intro 4957
gen 4958
intro 4959
mp 3296 4919 4960
intro 4961
intro 4962
intro 4963
gen 4964
gen 4965
mp 3303 4905 4966
intro 4967
mp 2913 3457 3457
intro 4969
intro 4970
mp 3284 3457 4971
intro 4972
dne 4973
mp 2912 4974 3457
subst 2624 1 0 4975 4021
mp 3260 3457 3457
intro 4977
intro 4978
mp 3262 3457 4979
intro 4980
dne 4981
mp 2912 4982 3457
subst 1888 0 1 4976 4983
mp 122 4475 4984
mp 126 3457 4985
intro 4986
imp 2355 139
imp 1282 587
all 4989
all 4988
imp 4990 4991
imp 4991 4990
imp 4993 92
imp 4992 4994
imp 3242 374
all 4996
+ 780 1
= 4998 54
imp 4999 92
all 5000
imp 5001 92
imp 5002 1418
v n13
* 5 5004
s 5005
+ 5006 1
= 5007 291
imp 5008 92
all 5009
imp 5010 92
+ 296 5005
= 145 5012
imp 5013 92
all 5014
imp 5015 92
imp 5016 92
imp 5011 5017
imp 5018 92
imp 284 5019
imp 1014 5020
all 5021
all 5022
imp 5023 1049
imp 5024 92
imp 5025 92
imp 265 5026
imp 5027 92
imp 5028 92
all 5029
imp 5030 92
imp 5031 92
all 5032
imp 5033 92
imp 5034 1421
imp 5035 92
imp 5036 92
all 5037
imp 5038 92
= 250 780
imp 5040 92
all 5041
imp 5042 92
* 780 1
= 5044 5
imp 5045 92
all 5046
imp 5047 92
imp 5048 92
imp 1237 5049
imp 5043 5050
imp 5051 92
imp 5039 5052
imp 5053 92
imp 5054 92
imp 1420 5055
imp 5056 92
imp 5057 92
imp 5003 5058
imp 5059 92
imp 5060 92
all 5061
imp 5062 92
imp 5063 725
all 5064
imp 4997 5065
imp 5065 4997
imp 5067 92
imp 5066 5068
imp 5069 92
imp 210 5070
imp 1555 5071
imp 2339 374
all 5073
+ 813 1
= 5075 54
imp 5076 92
all 5077
imp 5078 92
imp 5079 1418
v n14
* 5 5081
s 5082
+ 5083 1
= 5084 291
imp 5085 92
all 5086
imp 5087 92
+ 296 5082
= 145 5089
imp 5090 92
all 5091
imp 5092 92
imp 5093 92
imp 5088 5094
imp 5095 92
imp 284 5096
imp 1014 5097
all 5098
all 5099
imp 5100 1049
imp 5101 92
imp 5102 92
imp 265 5103
imp 5104 92
imp 5105 92
all 5106
imp 5107 92
imp 5108 92
all 5109
imp 5110 92
imp 5111 1421
imp 5112 92
imp 5113 92
all 5114
imp 5115 92
= 250 813
imp 5117 92
all 5118
imp 5119 92
* 813 1
= 5121 5
imp 5122 92
all 5123
imp 5124 92
imp 5125 92
imp 1237 5126
imp 5120 5127
imp 5128 92
imp 5116 5129
imp 5130 92
imp 5131 92
imp 1420 5132
imp 5133 92
imp 5134 92
imp 5080 5135
imp 5136 92
imp 5137 92
all 5138
imp 5139 92
imp 5140 139
all 5141
imp 5074 5142
imp 5142 5074
imp 5144 92
imp 5143 5145
imp 5146 92
imp 210 5147
imp 2086 5148
all 5149
spec 3143 145 3457
spec 5150 5 5151
spec 5072 17 5152
mp 1251 3457 3457
intro 5154
intro 5155
mp 2890 3457 5156
intro 5157
dne 5158
mp 1251 5153 5159
mp 1237 5160 3457
mp 4992 3457 3457
intro 5162
intro 5163
mp 4995 5161 5164
intro 5165
dne 5166
= 1286 145
imp 5168 92
all 5169
imp 5170 92
= 73 602
imp 5172 92
all 5173
imp 5174 92
imp 1600 930
imp 5175 5176
spec 938 1 3457
spec 937 145 5178
spec 5177 130 5179
imp 2137 2305
imp 5181 92
imp 5182 92
all 5183
imp 5184 92
imp 5185 2313
imp 5186 92
imp 5187 92
imp 2106 5188
imp 5189 92
imp 5190 92
imp 2105 5191
imp 5192 92
imp 5193 92
all 5194
imp 5195 92
imp 2379 5196
imp 5197 2383
imp 5198 92
imp 5002 1512
imp 3304 1512
= 187 1252
imp 5202 92
all 5203
imp 5204 92
imp 5205 5020
all 5206
all 5207
* 3701 5
s 5209
= 755 5210
imp 5211 92
all 5212
imp 5213 92
* 1 5210
+ 5215 130
= 17 5216
imp 5217 92
all 5218
imp 5219 92
imp 5220 92
imp 5214 5221
imp 5222 92
imp 5223 92
imp 5208 5224
imp 5225 92
imp 5226 92
imp 265 5227
imp 5228 92
imp 5229 92
all 5230
imp 5231 92
imp 5232 92
all 5233
imp 5234 92
imp 5235 3307
imp 5236 92
imp 5237 92
all 5238
imp 5239 92
imp 3313 5049
imp 5043 5241
imp 5242 92
imp 5240 5243
imp 5244 92
imp 5245 92
imp 5201 5246
imp 5247 92
imp 5248 92
imp 5200 5249
imp 5250 92
imp 5251 92
all 5252
imp 5253 92
imp 2097 5254
imp 2097 92
imp 5256 1353
imp 5257 92
imp 5255 5258
imp 5259 92
imp 3242 1981
imp 5260 5261
= 62 813
imp 5263 92
all 5264
imp 5265 92
= 1 780
imp 2068 5267
imp 5266 5268
all 5269
imp 5270 92
imp 5043 5271
imp 5272 92
imp 5079 1236
imp 1183 5097
all 5275
all 5276
imp 5277 1370
imp 5278 92
imp 5279 92
imp 265 5280
imp 5281 92
imp 5282 92
all 5283
imp 5284 92
imp 5285 92
all 5286
imp 5287 92
imp 5288 3486
imp 5289 92
imp 5290 92
all 5291
imp 5292 92
imp 3492 5126
imp 5120 5294
imp 5295 92
imp 5293 5296
imp 5297 92
imp 5298 92
imp 4360 5299
imp 5300 92
imp 5301 92
imp 5274 5302
imp 5303 92
imp 5304 92
all 5305
imp 5306 92
imp 5273 5307
imp 5273 92
imp 5309 1418
imp 5310 92
imp 5308 5311
imp 5312 92
imp 773 2123
all 5314
all 5315
imp 5316 867
imp 5317 92
imp 5318 92
imp 265 5319
imp 5320 92
imp 5321 92
all 5322
imp 5323 92
imp 5324 92
all 5325
imp 5326 92
imp 5327 2372
imp 5313 5328
all 5329
imp 878 2090
imp 4437 5331
all 5332
all 5333
spec 3226 145 3457
spec 5334 285 5335
spec 5330 17 5336
spec 5262 1 5337
mp 5199 5338 3457
mp 1282 5339 3457
mp 458 5180 5340
mp 5171 5341 3457
intro 5342
gen 5343
mp 4990 5167 5344
spec 4988 1 5345
mp 3283 3457 3457
intro 5347
intro 5348
mp 3284 3457 5349
intro 5350
dne 5351
mp 2891 5352 3457
mp 3282 5346 5353
mp 126 3457 5354
intro 5355
mp 2912 4987 5356
intro 5357
dne 5358
intro 5359
intro 5360
gen 5361
gen 5362
intro 5363
intro 5364
intro 5365
gen 5366
gen 5367
gen 5368
mp 3295 4968 5369
intro 5370
mp 2799 3457 3457
intro 5372
intro 5373
mp 2801 3457 5374
intro 5375
dne 5376
mp 2798 5377 3457
subst 4351 5 0 5378 3457
mp 4310 4327 5379
subst 2624 1 54 5380 4021
spec 100 130 3457
subst 458 54 1 5381 5382
mp 587 3457 5383
intro 5384
mp 2797 3457 3457
intro 5386
intro 5387
mp 2801 3457 5388
intro 5389
dne 5390
mp 2074 5391 3457
= 73 285
imp 5393 92
all 5394
imp 5395 92
spec 5394 1 3457
imp 1351 1353
imp 1326 2139
imp 5399 92
imp 5400 92
all 5401
imp 5402 92
imp 2099 1395
imp 1251 5404
imp 5405 92
imp 5403 5406
imp 5407 92
imp 5408 92
imp 2106 5409
imp 5410 92
imp 5411 92
imp 5398 5412
imp 5413 92
imp 2777 1590
imp 5414 5415
imp 1510 1512
imp 5205 1530
all 5418
all 5419
imp 5420 5224
imp 5421 92
imp 5422 92
imp 265 5423
imp 5424 92
imp 5425 92
all 5426
imp 5427 92
imp 5428 92
all 5429
imp 5430 92
= 1382 609
imp 5432 92
imp 5431 5433
imp 5434 92
imp 5435 92
all 5436
imp 5437 92
= 1557 17
imp 5439 92
all 5440
imp 5441 92
imp 5442 92
imp 3313 5443
imp 1555 5444
imp 5445 92
imp 5438 5446
imp 5447 92
imp 5448 92
imp 5201 5449
imp 5450 92
imp 5451 92
imp 5417 5452
imp 5453 92
imp 1326 2304
imp 5454 5455
all 5456
= 1382 780
imp 5458 92
imp 2177 5459
imp 5460 92
imp 5461 92
all 5462
imp 5463 92
imp 3492 2150
imp 2086 5465
imp 5466 92
imp 5464 5467
imp 5468 92
imp 5469 92
imp 4360 5470
imp 5471 92
imp 5472 92
imp 2162 5473
imp 5474 92
imp 1589 3306
imp 5475 5476
all 5477
all 5478
imp 5002 1236
imp 1183 5020
all 5481
all 5482
imp 5483 1370
imp 5484 92
imp 5485 92
imp 265 5486
imp 5487 92
imp 5488 92
all 5489
imp 5490 92
imp 5491 92
all 5492
imp 5493 92
imp 5494 1384
imp 5495 92
imp 5496 92
all 5497
imp 5498 92
= 5044 17
imp 5500 92
all 5501
imp 5502 92
imp 5503 92
imp 1390 5504
imp 5043 5505
imp 5506 92
imp 5499 5507
imp 5508 92
imp 5509 92
imp 1354 5510
imp 5511 92
imp 5512 92
imp 5480 5513
imp 5514 92
imp 2339 1283
imp 5515 5516
all 5517
all 5518
all 5519
spec 1412 130 3457
spec 5520 145 5521
spec 5479 17 5522
spec 5457 1 5523
spec 5416 5 5524
mp 2793 5525 3457
mp 1096 5526 3457
mp 584 5397 5527
intro 5528
mp 5396 3457 5529
intro 5530
gen 5531
mp 2795 5392 5532
intro 5533
dne 5534
mp 587 3457 5535
intro 5536
mp 2798 5385 5537
intro 5538
dne 5539
intro 5540
intro 5541
gen 5542
gen 5543
gen 5544
gen 5545
mp 3227 5371 5546
intro 5547
imp 469 3220
all 5549
all 5550
= 7 6
imp 5552 92
all 5553
imp 5554 92
= 7 186
imp 5556 92
all 5557
imp 5558 92
imp 5559 3220
spec 5550 211 3457
spec 5560 1 5561
spec 110 211 3457
mp 5555 5562 5563
gen 5564
intro 5565
all 5560
imp 5550 5567
all 5568
= 7 0
imp 5570 92
all 5571
imp 5572 92
imp 5573 3220
all 5574
ind 5550
spec 199 1 3457
imp 115 204
imp 269 5578
= 755 17
imp 5580 92
all 5581
imp 5582 92
= 755 5
imp 5584 92
all 5585
imp 5586 92
imp 126 5587
imp 5583 5588
all 5589
spec 143 211 3457
spec 5590 0 5591
spec 5579 1 5592
mp 5573 5593 3457
spec 115 1 3457
mp 115 5594 5595
mp 198 5577 5596
intro 5597
dne 5598
intro 5599
gen 5600
mp 5575 5576 5601
imp 2630 3100
imp 5603 92
imp 5604 92
all 5605
spec 3129 5 3457
mp 3041 5607 3457
= 73 130
imp 5609 92
all 5610
imp 4067 587
spec 2714 17 3457
spec 5612 5 5613
imp 1282 3307
imp 5615 92
imp 5616 92
all 5617
imp 5618 92
imp 5619 4927
imp 5620 92
imp 5621 92
imp 3305 5622
imp 5623 92
imp 5624 92
imp 2535 5625
imp 5626 92
imp 5627 92
all 5628
imp 5629 92
imp 3151 5630
imp 5631 3155
imp 5632 92
imp 5633 92
all 5634
imp 3509 92
all 5636
imp 5637 92
spec 2696 145 3457
spec 5638 17 5639
spec 4183 1 4184
spec 4182 5 5641
imp 1589 3486
imp 5643 92
imp 5644 92
all 5645
imp 5646 92
imp 3492 1601
imp 1555 5648
imp 5649 92
imp 5647 5650
imp 5651 92
imp 5652 92
imp 3484 5653
imp 5654 92
imp 5655 92
imp 1574 5656
imp 5657 92
imp 5658 92
all 5659
imp 5660 92
imp 2891 5661
imp 5662 2914
imp 5663 92
imp 5664 335
= 1431 602
imp 5666 92
all 5667
imp 5668 92
imp 3832 335
all 5670
imp 2372 5671
imp 3313 5672
imp 2630 5673
spec 3187 285 3457
spec 5674 130 5675
mp 3151 5676 3457
mp 2099 5677 3457
mp 5669 5678 3457
spec 5665 1 5679
mp 5633 5680 3457
mp 335 5642 5681
imp 1381 2305
imp 5683 92
imp 5684 92
all 5685
imp 5686 92
imp 5687 3959
imp 5688 92
imp 5689 92
imp 2303 5690
imp 5691 92
imp 5692 92
imp 1352 5693
imp 5694 92
imp 5695 92
all 5696
imp 5697 92
imp 3151 5698
imp 5699 4050
imp 5700 92
imp 3242 3486
imp 5702 92
imp 5703 92
all 5704
imp 5705 92
imp 5706 5650
imp 5707 92
imp 5708 92
imp 4360 5709
imp 5710 92
imp 5711 92
imp 3228 5712
imp 5713 92
imp 5714 92
all 5715
imp 5716 92
imp 2891 5717
imp 5718 3261
imp 5719 92
imp 4252 126
imp 5720 5721
imp 2177 3809
imp 5723 92
imp 5724 92
all 5725
imp 5726 92
imp 3815 2187
imp 2086 5728
imp 5729 92
imp 5727 5730
imp 5731 92
imp 5732 92
imp 4415 5733
imp 5734 92
imp 5735 92
imp 2162 5736
imp 5737 92
imp 5738 92
all 5739
imp 5740 92
imp 2379 5741
imp 5742 2388
imp 5743 92
imp 2339 3486
imp 5745 92
imp 5746 92
all 5747
imp 5748 92
imp 3492 2187
imp 2086 5750
imp 5751 92
imp 5749 5752
imp 5753 92
imp 5754 92
imp 3484 5755
imp 5756 92
imp 5757 92
imp 2325 5758
imp 5759 92
imp 5760 92
all 5761
imp 5762 92
imp 2379 5763
imp 5764 2393
imp 5765 92
imp 5766 126
imp 5744 5767
all 5768
imp 3848 1236
imp 2777 3851
imp 5771 92
imp 5772 92
all 5773
imp 5774 92
imp 3857 1436
imp 1430 5776
imp 5777 92
imp 5775 5778
imp 5779 92
imp 5780 92
imp 5770 5781
imp 5782 92
imp 5783 92
imp 2766 5784
imp 5785 92
imp 5786 92
all 5787
imp 5788 92
imp 2074 5789
imp 5790 2800
imp 5791 92
imp 1227 3809
imp 5793 92
imp 5794 92
all 5795
imp 5796 92
imp 5797 4423
imp 5798 92
imp 5799 92
imp 3807 5800
imp 5801 92
imp 5802 92
imp 1419 5803
imp 5804 92
imp 5805 92
all 5806
imp 5807 92
imp 2074 5808
imp 5809 2821
imp 5810 92
imp 5811 126
imp 5792 5812
all 5813
all 5814
imp 2630 5815
spec 5816 130 3457
mp 3151 5817 3457
spec 5769 1 5818
spec 5722 5 5819
mp 5633 5820 3457
mp 5701 5821 3457
mp 222 5682 5822
mp 331 3457 5823
intro 5824
gen 5825
mp 5635 5640 5826
intro 5827
dne 5828
intro 5829
gen 5830
mp 4065 5614 5831
= 7 602
imp 5833 92
all 5834
imp 5835 92
imp 5836 3220
spec 5837 5 3457
= 7 1873
imp 5839 92
all 5840
imp 5841 92
spec 59 5 3457
= 25 17
imp 5844 92
all 5845
imp 5846 92
* 54 130
s 5848
+ 5849 1
= 5850 1779
imp 5851 92
all 5852
imp 5853 92
imp 139 5854
imp 583 5855
imp 1430 5856
* 54 17
s 5858
+ 5859 1
= 5860 1747
imp 5861 92
all 5862
imp 5863 92
imp 126 5864
imp 331 5865
imp 1251 5866
all 5867
= 5860 166
imp 5869 92
all 5870
imp 5871 92
imp 126 5872
imp 331 5873
imp 1483 5874
all 5875
all 5876
spec 2661 54 3457
spec 5877 17 5878
spec 5868 5 5879
spec 5857 5 5880
mp 1483 5881 4194
imp 3939 92
= 2 17
imp 5884 92
all 5885
imp 5886 92
spec 4279 5 4280
spec 115 5 3457
mp 5887 5888 5889
= 439 1
* 17 0
mul0 17
law 5893
= 439 344
refl 72
law 5896
subst 5895 5 0 3457 5897
subst 5891 5892 0 5894 5898
= 1 439
subst 5900 72 145 3457 5897
subst 3843 72 0 5899 5901
mp 1512 3457 5902
intro 5903
subst 209 0 5 3457 4285
mp 1418 5904 5905
intro 5906
mp 5883 5890 5907
mp 331 5882 5908
spec 110 5 3457
mp 5847 5909 5910
subst 5842 251 5 5843 5911
subst 5587 72 145 3457 5912
mp 601 5838 5913
mp 2280 5914 5904
spec 4912 1 5915
= 166 1
= 166 344
refl 73
law 5919
subst 5918 1 0 3457 5920
subst 5917 5892 0 5894 5921
= 1 166
subst 5923 73 130 3457 5920
subst 3802 73 0 5922 5924
mp 1353 3457 5925
intro 5926
mp 210 5916 5927
imp 4707 92
all 5929
imp 3832 92
all 5931
imp 5932 92
spec 2696 285 3457
spec 5933 17 5934
imp 1589 4551
imp 5936 92
imp 5937 92
all 5938
imp 5939 92
imp 4557 1601
imp 1555 5941
imp 5942 92
imp 5940 5943
imp 5944 92
imp 5945 92
imp 4549 5946
imp 5947 92
imp 5948 92
imp 1574 5949
imp 5950 92
imp 5951 92
all 5952
imp 5953 92
imp 2891 5954
imp 5955 2914
imp 5956 92
imp 5957 92
all 5958
= 1514 0
imp 5960 1418
= 67 2107
imp 5962 92
imp 1060 5963
imp 5964 92
imp 5965 92
all 5966
imp 5967 92
imp 5960 92
imp 5969 1485
imp 1483 5970
imp 5971 92
imp 5968 5972
imp 5973 92
imp 5974 92
imp 5961 5975
imp 5976 92
imp 5977 92
imp 1470 5978
imp 5979 92
imp 5980 92
all 5981
imp 5982 92
imp 2422 5983
imp 5984 2426
imp 5985 92
imp 5986 92
all 5987
imp 5988 92
spec 2696 780 3457
spec 5989 130 5990
imp 2339 4551
imp 5992 92
imp 5993 92
all 5994
imp 5995 92
imp 4557 2187
imp 2086 5997
imp 5998 92
imp 5996 5999
imp 6000 92
imp 6001 92
imp 4549 6002
imp 6003 92
imp 6004 92
imp 2325 6005
imp 6006 92
imp 6007 92
all 6008
imp 6009 92
imp 2379 6010
imp 6011 2393
imp 6012 92
imp 6013 92
all 6014
spec 5989 145 5990
= 1347 145
imp 6017 92
all 6018
imp 6019 92
+ 285 130
+ 6021 1
+ 145 130
= 6022 6023
imp 6024 92
all 6025
imp 6026 92
+ 602 5
+ 6028 1
= 6029 565
imp 6030 92
all 6031
imp 6032 92
= 1506 285
imp 6034 92
all 6035
imp 6036 92
imp 6033 6037
+ 609 5
+ 6039 1
= 6040 18
imp 6041 92
all 6042
imp 6043 92
= 2100 17
imp 6045 92
all 6046
imp 6047 92
imp 6044 6048
all 6049
spec 184 145 3457
spec 6050 130 6051
spec 6038 17 6052
+ 130 285
+ 6054 1
= 6055 6023
imp 6056 92
all 6057
imp 6058 92
= 6022 6054
imp 6060 92
all 6061
imp 6062 92
+ 1144 1
+ 145 602
= 6064 6065
imp 6066 92
all 6067
imp 6068 92
+ 6065 1
= 6070 5
imp 6071 92
all 6072
imp 6073 92
= 6064 5
imp 6075 92
all 6076
imp 6077 92
imp 6074 6078
imp 6069 6079
+ 609 285
+ 6081 1
= 6082 17
imp 6083 92
all 6084
imp 6085 92
= 6082 5
imp 6087 92
all 6088
imp 6089 92
imp 126 6090
imp 6086 6091
all 6092
+ 17 145
spec 143 151 3457
spec 6093 6094 6095
spec 6080 2199 6096
= 151 6094
= 6021 1
imp 6099 6078
spec 128 151 3457
spec 6100 6094 6101
+ 1 285
= 1347 6103
spec 15 145 3457
spec 6104 17 6105
mp 6098 6102 6106
mp 6063 6097 6107
+ 130 145
+ 6109 1
= 6110 6023
imp 6111 92
all 6112
imp 6113 92
= 6055 6109
imp 6115 92
all 6116
imp 6117 92
+ 145 285
= 6070 6119
imp 6120 92
all 6121
imp 6122 92
+ 6119 1
= 6124 5
imp 6125 92
all 6126
imp 6127 92
imp 6128 6074
imp 6123 6129
+ 285 609
+ 6131 1
= 6132 17
imp 6133 92
all 6134
imp 6135 92
= 6132 5
imp 6137 92
all 6138
imp 6139 92
imp 126 6140
imp 6136 6141
all 6142
+ 17 130
spec 143 6094 3457
spec 6143 6144 6145
spec 6130 2199 6146
imp 2104 1512
imp 3483 1512
imp 5205 2123
all 6150
all 6151
imp 6152 5224
imp 6153 92
imp 6154 92
imp 265 6155
imp 6156 92
imp 6157 92
all 6158
imp 6159 92
imp 6160 92
all 6161
imp 6162 92
imp 6163 3486
imp 6164 92
imp 6165 92
all 6166
imp 6167 92
imp 6168 5752
imp 6169 92
imp 6170 92
imp 6149 6171
imp 6172 92
imp 6173 92
imp 6148 6174
imp 6175 92
imp 6176 92
all 6177
imp 6178 92
imp 2379 6179
imp 2381 1353
imp 6181 92
imp 6180 6182
imp 6183 92
imp 3848 1353
imp 2137 3851
imp 6186 92
imp 6187 92
all 6188
imp 6189 92
imp 3857 2187
imp 2086 6191
imp 6192 92
imp 6190 6193
imp 6194 92
imp 6195 92
imp 6185 6196
imp 6197 92
imp 6198 92
imp 2105 6199
imp 6200 92
imp 6201 92
all 6202
imp 6203 92
imp 2379 6204
imp 6205 2383
imp 6206 92
* 813 609
= 6208 0
imp 6209 1418
* 1252 780
= 67 6211
imp 6212 92
imp 2339 6213
imp 6214 92
imp 6215 92
all 6216
imp 6217 92
imp 6209 92
imp 6219 2187
imp 2086 6220
imp 6221 92
imp 6218 6222
imp 6223 92
imp 6224 92
imp 6210 6225
imp 6226 92
imp 6227 92
imp 2325 6228
imp 6229 92
imp 6230 92
all 6231
imp 6232 92
imp 2379 6233
imp 6234 2393
imp 6235 92
= 6211 0
imp 6237 1236
* 1514 813
= 67 6239
imp 6240 92
imp 5494 6241
imp 6242 92
imp 6243 92
all 6244
imp 6245 92
imp 6237 92
imp 6247 5049
imp 5043 6248
imp 6249 92
imp 6246 6250
imp 6251 92
imp 6252 92
imp 6238 6253
imp 6254 92
imp 6255 92
imp 5480 6256
imp 6257 92
imp 6258 92
all 6259
imp 6260 92
imp 2097 6261
imp 5256 1418
imp 6263 92
imp 6262 6264
imp 6265 92
imp 4548 1512
imp 5235 4551
imp 6268 92
imp 6269 92
all 6270
imp 6271 92
imp 4557 5049
imp 5043 6273
imp 6274 92
imp 6272 6275
imp 6276 92
imp 6277 92
imp 6267 6278
imp 6279 92
imp 6280 92
imp 5200 6281
imp 6282 92
imp 6283 92
all 6284
imp 6285 92
imp 2097 6286
imp 6287 5258
imp 6288 92
imp 5034 3809
imp 6290 92
imp 6291 92
all 6292
imp 6293 92
imp 3815 5049
imp 5043 6295
imp 6296 92
imp 6294 6297
imp 6298 92
imp 6299 92
imp 3807 6300
imp 6301 92
imp 6302 92
imp 5003 6303
imp 6304 92
imp 6305 92
all 6306
imp 6307 92
imp 2097 6308
imp 5256 209
imp 6310 92
imp 6309 6311
imp 6312 92
= 5 131
imp 6313 6314
imp 6289 6315
imp 6266 6316
imp 5079 1353
= 6239 0
imp 6319 1353
imp 1295 5097
all 6321
all 6322
imp 6323 1315
imp 6324 92
imp 6325 92
imp 265 6326
imp 6327 92
imp 6328 92
all 6329
imp 6330 92
imp 6331 92
all 6332
imp 6333 92
* 2107 1252
= 67 6335
imp 6336 92
imp 6334 6337
imp 6338 92
imp 6339 92
all 6340
imp 6341 92
imp 6319 92
imp 6343 5126
imp 5120 6344
imp 6345 92
imp 6342 6346
imp 6347 92
imp 6348 92
imp 6320 6349
imp 6350 92
imp 6351 92
imp 6318 6352
imp 6353 92
imp 6354 92
all 6355
imp 6356 92
imp 5273 6357
imp 5309 1236
imp 6359 92
imp 6358 6360
imp 6361 92
imp 5960 1236
imp 5288 5963
imp 6364 92
imp 6365 92
all 6366
imp 6367 92
imp 5969 5126
imp 5120 6369
imp 6370 92
imp 6368 6371
imp 6372 92
imp 6373 92
imp 6363 6374
imp 6375 92
imp 6376 92
imp 5274 6377
imp 6378 92
imp 6379 92
all 6380
imp 6381 92
imp 5273 6382
imp 6383 5311
imp 6384 92
imp 5111 3851
imp 6386 92
imp 6387 92
all 6388
imp 6389 92
imp 3857 5126
imp 5120 6391
imp 6392 92
imp 6390 6393
imp 6394 92
imp 6395 92
imp 3849 6396
imp 6397 92
imp 6398 92
imp 5080 6399
imp 6400 92
imp 6401 92
all 6402
imp 6403 92
imp 5273 6404
imp 5309 209
imp 6406 92
imp 6405 6407
imp 6408 92
imp 6409 2356
imp 6385 6410
imp 6362 6411
all 6412
= 62 1252
imp 6414 92
all 6415
imp 6416 92
= 1 813
imp 2068 6418
imp 6417 6419
all 6420
imp 6421 92
imp 5120 6422
imp 6423 92
+ 1252 1
= 6425 54
imp 6426 92
all 6427
imp 6428 92
imp 6429 1353
= 6335 0
imp 6431 1353
v n15
* 5 6433
s 6434
+ 6435 1
= 6436 291
imp 6437 92
all 6438
imp 6439 92
+ 296 6434
= 145 6441
imp 6442 92
all 6443
imp 6444 92
imp 6445 92
imp 6440 6446
imp 6447 92
imp 284 6448
imp 1295 6449
all 6450
all 6451
imp 6452 1315
imp 6453 92
imp 6454 92
imp 265 6455
imp 6456 92
imp 6457 92
all 6458
imp 6459 92
imp 6460 92
all 6461
imp 6462 92
* 5004 1514
= 67 6464
imp 6465 92
imp 6463 6466
imp 6467 92
imp 6468 92
all 6469
imp 6470 92
= 250 1252
imp 6472 92
all 6473
imp 6474 92
imp 6431 92
* 1252 1
= 6477 5
imp 6478 92
all 6479
imp 6480 92
imp 6481 92
imp 6476 6482
imp 6475 6483
imp 6484 92
imp 6471 6485
imp 6486 92
imp 6487 92
imp 6432 6488
imp 6489 92
imp 6490 92
imp 6430 6491
imp 6492 92
imp 6493 92
all 6494
imp 6495 92
imp 6424 6496
imp 6424 92
imp 6498 1236
imp 6499 92
imp 6497 6500
imp 6501 92
imp 6429 1236
= 2107 0
imp 6504 1236
imp 1183 6449
all 6506
all 6507
imp 6508 1370
imp 6509 92
imp 6510 92
imp 265 6511
imp 6512 92
imp 6513 92
all 6514
imp 6515 92
imp 6516 92
all 6517
imp 6518 92
= 67 5004
imp 6520 92
imp 6519 6521
imp 6522 92
imp 6523 92
all 6524
imp 6525 92
imp 6504 92
imp 6527 6482
imp 6475 6528
imp 6529 92
imp 6526 6530
imp 6531 92
imp 6532 92
imp 6505 6533
imp 6534 92
imp 6535 92
imp 6503 6536
imp 6537 92
imp 6538 92
all 6539
imp 6540 92
imp 6424 6541
imp 6498 1418
imp 6543 92
imp 6542 6544
imp 6545 92
imp 6429 1418
imp 1014 6449
all 6548
all 6549
imp 6550 1049
imp 6551 92
imp 6552 92
imp 265 6553
imp 6554 92
imp 6555 92
all 6556
imp 6557 92
imp 6558 92
all 6559
imp 6560 92
imp 6561 4551
imp 6562 92
imp 6563 92
all 6564
imp 6565 92
imp 4557 6482
imp 6475 6567
imp 6568 92
imp 6566 6569
imp 6570 92
imp 6571 92
imp 4549 6572
imp 6573 92
imp 6574 92
imp 6547 6575
imp 6576 92
imp 6577 92
all 6578
imp 6579 92
imp 6424 6580
imp 6498 209
imp 6582 92
imp 6581 6583
imp 6584 92
imp 6585 2356
imp 6546 6586
imp 6502 6587
all 6588
all 6589
= 62 1514
imp 6591 92
all 6592
imp 6593 92
= 1 1252
imp 2068 6595
imp 6594 6596
all 6597
imp 6598 92
imp 6475 6599
imp 6600 92
+ 1514 1
= 6602 54
imp 6603 92
all 6604
imp 6605 92
imp 6606 1353
* 5004 145
= 6608 0
imp 6609 1353
v n16
* 5 6611
s 6612
+ 6613 1
= 6614 291
imp 6615 92
all 6616
imp 6617 92
+ 296 6612
= 145 6619
imp 6620 92
all 6621
imp 6622 92
imp 6623 92
imp 6618 6624
imp 6625 92
imp 284 6626
imp 1295 6627
all 6628
all 6629
imp 6630 1315
imp 6631 92
imp 6632 92
imp 265 6633
imp 6634 92
imp 6635 92
all 6636
imp 6637 92
imp 6638 92
all 6639
imp 6640 92
* 5081 285
= 67 6642
imp 6643 92
imp 6641 6644
imp 6645 92
imp 6646 92
all 6647
imp 6648 92
= 250 1514
imp 6650 92
all 6651
imp 6652 92
imp 6609 92
* 1514 1
= 6655 5
imp 6656 92
all 6657
imp 6658 92
imp 6659 92
imp 6654 6660
imp 6653 6661
imp 6662 92
imp 6649 6663
imp 6664 92
imp 6665 92
imp 6610 6666
imp 6667 92
imp 6668 92
imp 6607 6669
imp 6670 92
imp 6671 92
all 6672
imp 6673 92
imp 6601 6674
imp 6601 92
imp 6676 1236
imp 6677 92
imp 6675 6678
imp 6679 92
imp 6606 1236
= 5004 0
imp 6682 1236
imp 1183 6627
all 6684
all 6685
imp 6686 1370
imp 6687 92
imp 6688 92
imp 265 6689
imp 6690 92
imp 6691 92
all 6692
imp 6693 92
imp 6694 92
all 6695
imp 6696 92
= 67 5081
imp 6698 92
imp 6697 6699
imp 6700 92
imp 6701 92
all 6702
imp 6703 92
imp 6682 92
imp 6705 6660
imp 6653 6706
imp 6707 92
imp 6704 6708
imp 6709 92
imp 6710 92
imp 6683 6711
imp 6712 92
imp 6713 92
imp 6681 6714
imp 6715 92
imp 6716 92
all 6717
imp 6718 92
imp 6601 6719
imp 6676 1418
imp 6721 92
imp 6720 6722
imp 6723 92
imp 6606 1418
imp 1014 6627
all 6726
all 6727
imp 6728 1049
imp 6729 92
imp 6730 92
imp 265 6731
imp 6732 92
imp 6733 92
all 6734
imp 6735 92
imp 6736 92
all 6737
imp 6738 92
imp 6739 1591
imp 6740 92
imp 6741 92
all 6742
imp 6743 92
imp 1556 6660
imp 6653 6745
imp 6746 92
imp 6744 6747
imp 6748 92
imp 6749 92
imp 1575 6750
imp 6751 92
imp 6752 92
imp 6725 6753
imp 6754 92
imp 6755 92
all 6756
imp 6757 92
imp 6601 6758
imp 6676 209
imp 6760 92
imp 6759 6761
imp 6762 92
imp 6763 2356
imp 6724 6764
imp 6680 6765
all 6766
all 6767
all 6768
imp 210 6769
imp 3857 6770
= 62 2107
imp 6772 92
all 6773
imp 6774 92
= 1 1514
imp 2068 6776
imp 6775 6777
all 6778
imp 6779 92
imp 6653 6780
imp 6781 92
+ 2107 1
= 6783 54
imp 6784 92
all 6785
imp 6786 92
imp 6787 1353
v n17
* 5 6789
s 6790
+ 6791 1
= 6792 291
imp 6793 92
all 6794
imp 6795 92
+ 296 6790
= 145 6797
imp 6798 92
all 6799
imp 6800 92
imp 6801 92
imp 6796 6802
imp 6803 92
imp 284 6804
imp 1295 6805
all 6806
all 6807
imp 6808 1315
imp 6809 92
imp 6810 92
imp 265 6811
imp 6812 92
imp 6813 92
all 6814
imp 6815 92
imp 6816 92
all 6817
imp 6818 92
imp 6819 2283
imp 6820 92
imp 6821 92
all 6822
imp 6823 92
= 250 2107
imp 6825 92
all 6826
imp 6827 92
* 2107 1
= 6829 5
imp 6830 92
all 6831
imp 6832 92
imp 6833 92
imp 2251 6834
imp 6828 6835
imp 6836 92
imp 6824 6837
imp 6838 92
imp 6839 92
imp 2281 6840
imp 6841 92
imp 6842 92
imp 6788 6843
imp 6844 92
imp 6845 92
all 6846
imp 6847 92
imp 6782 6848
imp 6782 92
imp 6850 1236
imp 6851 92
imp 6849 6852
imp 6853 92
imp 6787 1236
imp 1183 6805
all 6856
all 6857
imp 6858 1370
imp 6859 92
imp 6860 92
imp 265 6861
imp 6862 92
imp 6863 92
all 6864
imp 6865 92
imp 6866 92
all 6867
imp 6868 92
imp 6869 2305
imp 6870 92
imp 6871 92
all 6872
imp 6873 92
imp 2099 6834
imp 6828 6875
imp 6876 92
imp 6874 6877
imp 6878 92
imp 6879 92
imp 2303 6880
imp 6881 92
imp 6882 92
imp 6855 6883
imp 6884 92
imp 6885 92
all 6886
imp 6887 92
imp 6782 6888
imp 6850 1418
imp 6890 92
imp 6889 6891
imp 6892 92
imp 6787 1418
imp 1014 6805
all 6895
all 6896
imp 6897 1049
imp 6898 92
imp 6899 92
imp 265 6900
imp 6901 92
imp 6902 92
all 6903
imp 6904 92
imp 6905 92
all 6906
imp 6907 92
imp 6908 1591
imp 6909 92
imp 6910 92
all 6911
imp 6912 92
imp 1556 6834
imp 6828 6914
imp 6915 92
imp 6913 6916
imp 6917 92
imp 6918 92
imp 1575 6919
imp 6920 92
imp 6921 92
imp 6894 6922
imp 6923 92
imp 6924 92
all 6925
imp 6926 92
imp 6782 6927
imp 6850 209
imp 6929 92
imp 6928 6930
imp 6931 92
imp 6932 2356
imp 6893 6933
imp 6854 6934
all 6935
all 6936
all 6937
imp 210 6938
imp 2280 6939
all 6940
spec 2405 285 3457
spec 6941 780 6942
spec 6771 602 6943
= 0 780
= 322 813
imp 6946 92
all 6947
imp 6948 92
spec 3942 780 3943
spec 4180 780 4185
mp 4178 6951 4187
mp 5120 3457 3457
intro 6953
intro 6954
mp 6423 3457 6955
intro 6956
dne 6957
mp 5120 6952 6958
mp 6949 6950 6959
refl 780
law 6961
subst 6418 780 0 3457 6962
mp 6945 6960 6963
intro 6964
mp 3815 6944 6965
= 1252 1
* 780 602
= 6208 1
* 780 0
mul0 780
law 6971
= 6208 5121
refl 6968
law 6974
subst 6973 602 0 3457 6975
subst 6969 6970 0 6972 6976
= 1 6208
subst 6978 6968 813 3457 6975
subst 6967 6968 0 6977 6979
mp 3848 3457 6980
intro 6981
mp 3313 6966 6982
spec 6590 1 6983
spec 6413 17 6984
spec 6317 130 6985
imp 5494 4028
imp 6987 92
imp 6988 92
all 6989
imp 6990 92
imp 2280 5049
imp 5043 6992
imp 6993 92
imp 6991 6994
imp 6995 92
imp 6996 92
imp 4026 6997
imp 6998 92
imp 6999 92
imp 5480 7000
imp 7001 92
imp 7002 92
all 7003
imp 7004 92
imp 2097 7005
imp 7006 6264
imp 7007 92
subst 7008 813 6968 6979 3457
mp 6236 6986 7009
mp 6207 7010 3457
mp 6184 7011 3457
imp 2104 2098
imp 3806 2098
= 187 1514
imp 7015 92
all 7016
imp 7017 92
imp 7018 2123
all 7019
all 7020
s 813
* 7022 5
s 7023
= 755 7024
imp 7025 92
all 7026
imp 7027 92
* 1 7024
+ 7029 130
= 17 7030
imp 7031 92
all 7032
imp 7033 92
imp 7034 92
imp 7028 7035
imp 7036 92
imp 7037 92
imp 7021 7038
imp 7039 92
imp 7040 92
imp 265 7041
imp 7042 92
imp 7043 92
all 7044
imp 7045 92
imp 7046 92
all 7047
imp 7048 92
imp 7049 3809
imp 7050 92
imp 7051 92
all 7052
imp 7053 92
imp 7054 5730
imp 7055 92
imp 7056 92
imp 7014 7057
imp 7058 92
imp 7059 92
imp 7013 7060
imp 7061 92
imp 7062 92
all 7063
imp 7064 92
imp 2379 7065
imp 2381 1512
imp 7067 92
imp 7066 7068
imp 7069 92
* 813 780
= 7071 0
imp 7072 1236
* 1252 813
= 67 7074
imp 7075 92
imp 2177 7076
imp 7077 92
imp 7078 92
all 7079
imp 7080 92
imp 7072 92
imp 7082 2187
imp 2086 7083
imp 7084 92
imp 7081 7085
imp 7086 92
imp 7087 92
imp 7073 7088
imp 7089 92
imp 7090 92
imp 2162 7091
imp 7092 92
imp 7093 92
all 7094
imp 7095 92
imp 2379 7096
imp 7097 2388
imp 7098 92
imp 5002 1353
= 7074 0
imp 7101 1353
imp 1295 5020
all 7103
all 7104
imp 7105 1315
imp 7106 92
imp 7107 92
imp 265 7108
imp 7109 92
imp 7110 92
all 7111
imp 7112 92
imp 7113 92
all 7114
imp 7115 92
* 1514 1252
= 67 7117
imp 7118 92
imp 7116 7119
imp 7120 92
imp 7121 92
all 7122
imp 7123 92
imp 7101 92
imp 7125 5049
imp 5043 7126
imp 7127 92
imp 7124 7128
imp 7129 92
imp 7130 92
imp 7102 7131
imp 7132 92
imp 7133 92
imp 7100 7134
imp 7135 92
imp 7136 92
all 7137
imp 7138 92
imp 2097 7139
imp 5256 1236
imp 7141 92
imp 7140 7142
imp 7143 92
imp 5034 3851
imp 7145 92
imp 7146 92
all 7147
imp 7148 92
imp 3857 5049
imp 5043 7150
imp 7151 92
imp 7149 7152
imp 7153 92
imp 7154 92
imp 3849 7155
imp 7156 92
imp 7157 92
imp 5003 7158
imp 7159 92
imp 7160 92
all 7161
imp 7162 92
imp 2097 7163
imp 7164 6311
imp 7165 92
= 17 131
imp 7166 7167
imp 6289 7168
imp 7144 7169
imp 5079 1512
= 7117 0
imp 7172 1512
imp 5205 5097
all 7174
all 7175
imp 7176 5224
imp 7177 92
imp 7178 92
imp 265 7179
imp 7180 92
imp 7181 92
all 7182
imp 7183 92
imp 7184 92
all 7185
imp 7186 92
* 2107 1514
= 67 7188
imp 7189 92
imp 7187 7190
imp 7191 92
imp 7192 92
all 7193
imp 7194 92
imp 7172 92
imp 7196 5126
imp 5120 7197
imp 7198 92
imp 7195 7199
imp 7200 92
imp 7201 92
imp 7173 7202
imp 7203 92
imp 7204 92
imp 7171 7205
imp 7206 92
imp 7207 92
all 7208
imp 7209 92
imp 5273 7210
imp 5309 1353
imp 7212 92
imp 7211 7213
imp 7214 92
imp 5111 4551
imp 7216 92
imp 7217 92
all 7218
imp 7219 92
imp 4557 5126
imp 5120 7221
imp 7222 92
imp 7220 7223
imp 7224 92
imp 7225 92
imp 4549 7226
imp 7227 92
imp 7228 92
imp 5080 7229
imp 7230 92
imp 7231 92
all 7232
imp 7233 92
imp 5273 7234
imp 7235 6407
imp 7236 92
= 130 8
imp 7237 7238
imp 6385 7239
imp 7215 7240
all 7241
= 7188 0
imp 7243 1353
* 5004 2107
= 67 7245
imp 7246 92
imp 6463 7247
imp 7248 92
imp 7249 92
all 7250
imp 7251 92
imp 7243 92
imp 7253 6482
imp 6475 7254
imp 7255 92
imp 7252 7256
imp 7257 92
imp 7258 92
imp 7244 7259
imp 7260 92
imp 7261 92
imp 6430 7262
imp 7263 92
imp 7264 92
all 7265
imp 7266 92
imp 6424 7267
imp 7268 6500
imp 7269 92
imp 6561 5963
imp 7271 92
imp 7272 92
all 7273
imp 7274 92
imp 5969 6482
imp 6475 7276
imp 7277 92
imp 7275 7278
imp 7279 92
imp 7280 92
imp 5961 7281
imp 7282 92
imp 7283 92
imp 6547 7284
imp 7285 92
imp 7286 92
all 7287
imp 7288 92
imp 6424 7289
imp 7290 6583
imp 7291 92
imp 7292 2356
imp 6546 7293
imp 7270 7294
all 7295
all 7296
spec 6771 609 6943
mp 3815 7298 6965
= 1514 1
* 780 609
= 7071 1
= 7071 5121
refl 7301
law 7304
subst 7303 609 0 3457 7305
subst 7302 6970 0 6972 7306
= 1 7071
subst 7308 7301 1252 3457 7305
subst 7300 7301 0 7307 7309
mp 4548 3457 7310
intro 7311
mp 3492 7299 7312
spec 7297 5 7313
spec 7242 17 7314
spec 7170 145 7315
imp 1418 1353
imp 7116 4028
imp 7318 92
imp 7319 92
all 7320
imp 7321 92
imp 7322 6994
imp 7323 92
imp 7324 92
imp 7317 7325
imp 7326 92
imp 7327 92
imp 7100 7328
imp 7329 92
imp 7330 92
all 7331
imp 7332 92
imp 2097 7333
imp 7334 7142
imp 7335 92
subst 7336 1252 7301 7309 3457
mp 7099 7316 7337
mp 6207 7338 3457
mp 7070 7339 3457
imp 2177 5963
imp 7341 92
imp 7342 92
all 7343
imp 7344 92
imp 5969 2187
imp 2086 7346
imp 7347 92
imp 7345 7348
imp 7349 92
imp 7350 92
imp 6363 7351
imp 7352 92
imp 7353 92
imp 2162 7354
imp 7355 92
imp 7356 92
all 7357
imp 7358 92
imp 2379 7359
imp 7360 2388
imp 7361 92
imp 6504 1353
imp 7116 6521
imp 7364 92
imp 7365 92
all 7366
imp 7367 92
imp 6527 5049
imp 5043 7369
imp 7370 92
imp 7368 7371
imp 7372 92
imp 7373 92
imp 7363 7374
imp 7375 92
imp 7376 92
imp 7100 7377
imp 7378 92
imp 7379 92
all 7380
imp 7381 92
imp 2097 7382
imp 7383 7142
imp 7384 92
imp 5034 5963
imp 7386 92
imp 7387 92
all 7388
imp 7389 92
imp 5969 5049
imp 5043 7391
imp 7392 92
imp 7390 7393
imp 7394 92
imp 7395 92
imp 5961 7396
imp 7397 92
imp 7398 92
imp 5003 7399
imp 7400 92
imp 7401 92
all 7402
imp 7403 92
imp 2097 7404
imp 7405 6311
imp 7406 92
imp 7407 139
imp 7385 7408
imp 5288 6699
imp 7410 92
imp 7411 92
all 7412
imp 7413 92
imp 6705 5126
imp 5120 7415
imp 7416 92
imp 7414 7417
imp 7418 92
imp 7419 92
imp 6683 7420
imp 7421 92
imp 7422 92
imp 5274 7423
imp 7424 92
imp 7425 92
all 7426
imp 7427 92
imp 5273 7428
imp 7429 5311
imp 7430 92
imp 6504 1418
imp 5111 6521
imp 7433 92
imp 7434 92
all 7435
imp 7436 92
imp 6527 5126
imp 5120 7438
imp 7439 92
imp 7437 7440
imp 7441 92
imp 7442 92
imp 7432 7443
imp 7444 92
imp 7445 92
imp 5080 7446
imp 7447 92
imp 7448 92
all 7449
imp 7450 92
imp 5273 7451
imp 7452 6407
imp 7453 92
imp 7454 126
imp 7431 7455
all 7456
= 5081 0
imp 7458 1236
= 67 6433
imp 7460 92
imp 2777 7461
imp 7462 92
imp 7463 92
all 7464
imp 7465 92
imp 7458 92
imp 7467 1436
imp 1430 7468
imp 7469 92
imp 7466 7470
imp 7471 92
imp 7472 92
imp 7459 7473
imp 7474 92
imp 7475 92
imp 2766 7476
imp 7477 92
imp 7478 92
all 7479
imp 7480 92
imp 2074 7481
imp 7482 2800
imp 7483 92
imp 6682 1418
imp 1227 6699
imp 7486 92
imp 7487 92
all 7488
imp 7489 92
imp 6705 1436
imp 1430 7491
imp 7492 92
imp 7490 7493
imp 7494 92
imp 7495 92
imp 7485 7496
imp 7497 92
imp 7498 92
imp 1419 7499
imp 7500 92
imp 7501 92
all 7502
imp 7503 92
imp 2074 7504
imp 7505 2821
imp 7506 92
imp 7507 126
imp 7484 7508
all 7509
all 7510
imp 2630 7511
spec 7512 285 3457
mp 2379 7513 3457
spec 7457 5 7514
spec 7409 1 7515
mp 7362 7516 3457
mp 6013 7517 3457
subst 222 5 6094 7340 7518
subst 6074 1 6144 7012 7519
mp 6118 6147 7520
= 6144 2199
= 6109 1
imp 7523 6128
spec 128 6144 3457
spec 7524 2199 7525
= 1 6023
+ 1 145
= 146 7528
spec 15 130 3457
spec 7529 17 7530
refl 2199
law 7532
subst 7527 2199 6144 7531 7533
mp 7522 7526 7534
mp 6114 7521 7535
mp 6059 6108 7536
mp 6027 6053 7537
mp 6020 3457 7538
intro 7539
gen 7540
mp 6015 6016 7541
intro 7542
dne 7543
mp 150 3457 7544
intro 7545
gen 7546
mp 5959 5991 7547
intro 7548
dne 7549
mp 135 3457 7550
intro 7551
gen 7552
mp 5930 5935 7553
intro 7554
dne 7555
intro 7556
intro 7557
gen 7558
gen 7559
intro 7560
gen 7561
mp 3216 5928 7562
= 1557 285
imp 7564 92
all 7565
imp 7566 92
spec 7565 1 3457
* 602 5
= 7569 1
* 1873 5
= 7571 1
* 130 73
* 145 166
= 7574 1
= 7574 1431
refl 7573
law 7577
subst 7576 73 5 3457 7578
subst 7575 166 145 3457 7579
* 1 2001
= 1 7574
* 130 1382
* 5 130
* 145 7584
= 7585 1
* 1 439
* 5 1873
= 7588 62
* 1 145
= 1431 7590
spec 69 130 3457
spec 7591 17 7592
refl 7587
law 7594
subst 7589 439 2001 7593 7595
* 1061 17
* 5 145
* 7598 1
* 5 1431
= 7599 7600
spec 89 1 3457
spec 88 130 7602
spec 7601 17 7603
* 344 17
* 1779 130
= 7606 1061
spec 7591 1 7592
refl 7605
law 7609
subst 7607 344 1061 7608 7610
= 1 7606
* 1779 1
* 145 62
= 7613 7614
* 1747 1
* 285 62
= 7616 7617
all 7618
spec 89 130 3457
spec 7619 1 7620
spec 7615 17 7621
subst 7612 7605 7583 7622 7610
subst 7586 7605 7597 7611 7623
subst 7586 7597 7587 7604 7624
subst 7586 7587 7581 7596 7625
= 344 1061
spec 69 17 3457
spec 7627 1 7628
subst 7576 73 1382 7629 7578
subst 7575 7583 7581 7626 7630
subst 7582 7573 7581 7631 7578
* 2001 1
* 130 145
* 7634 5
= 7635 1
* 17 1061
* 130 7598
= 7638 1
* 1382 130
* 7584 1
* 5 344
= 7641 7642
spec 88 17 7602
spec 7643 130 7644
* 73 130
* 166 145
= 7647 7590
refl 7646
law 7649
subst 7648 73 1382 7629 7650
= 1 7647
* 166 1
* 130 62
= 7653 7654
all 7615
spec 89 17 3457
spec 7656 1 7657
spec 7655 130 7658
subst 7652 7646 7637 7659 7650
subst 7639 7646 7640 7651 7660
subst 7639 7640 7581 7645 7661
* 17 344
* 130 1779
= 7664 344
refl 7663
law 7666
subst 7665 344 1061 7608 7667
* 7634 1
* 130 1431
= 7669 7670
spec 7656 130 7657
spec 7671 1 7672
subst 7636 7663 7637 7668 7673
subst 7636 7637 7581 7662 7674
= 7571 67
refl 1238
law 7677
subst 7676 439 2001 7593 7678
subst 7572 7633 7581 7675 7679
subst 7572 7581 7573 7632 7680
subst 7572 7573 145 7580 7681
= 7569 67
= 1 1873
refl 439
law 7685
subst 7684 439 285 3457 7686
refl 1286
law 7688
subst 7683 285 439 7687 7689
subst 7570 1238 145 7682 7690
mp 5168 7568 7691
intro 7692
mp 7567 3457 7693
intro 7694
gen 7695
mp 929 7563 7696
intro 7697
dne 7698
mp 5171 3457 7699
intro 7700
gen 7701
mp 5611 5832 7702
intro 7703
dne 7704
mp 1805 3457 7705
intro 7706
gen 7707
mp 505 3457 7708
intro 7709
dne 7710
intro 7711
mp 506 3457 3457
intro 7713
intro 7714
mp 5603 3457 7715
intro 7716
dne 7717
mp 506 7712 7718
intro 7719
mp 2630 3457 3457
intro 7721
intro 7722
mp 5603 3457 7723
intro 7724
dne 7725
mp 2630 7720 7726
intro 7727
mp 5604 7728 3457
mp 348 3457 7729
intro 7730
gen 7731
mp 5606 5608 7732
intro 7733
dne 7734
mp 930 3457 7735
intro 7736
subst 1625 5 54 3457 4860
spec 100 1 3457
subst 374 54 5 7738 7739
mp 930 3457 7740
intro 7741
mp 3041 7737 7742
intro 7743
dne 7744
intro 7745
intro 7746
gen 7747
intro 7748
intro 7749
imp 1841 3220
spec 7751 1 3457
imp 139 204
imp 830 7753
spec 5590 5 5591
spec 7754 17 7755
mp 469 7756 3457
= 755 6
imp 7758 92
all 7759
imp 7760 92
imp 7761 139
spec 358 5 3457
spec 7762 17 7763
mp 676 7764 3457
mp 465 7757 7765
mp 513 7752 7766
intro 7767
gen 7768
mp 5550 7750 7769
intro 7770
gen 7771
intro 7772
gen 7773
mp 5569 5602 7774
mp 5551 5566 7775
mp 3221 5548 7776
intro 7777
imp 2713 92
imp 3184 7779
spec 3182 1 3457
spec 3181 5 7781
mp 2630 7782 3457
mp 2280 7783 3457
mp 3184 3457 3457
intro 7785
intro 7786
mp 7780 7784 7787
intro 7788
dne 7789
mp 374 7790 3457
intro 7791
intro 7792
intro 7793
gen 7794
gen 7795
mp 3188 7778 7796
intro 7797
imp 2565 863
all 7799
all 7800
imp 7801 2584
imp 7802 92
imp 7803 92
imp 265 7804
imp 7805 92
imp 7806 92
all 7807
imp 7808 92
imp 7809 92
all 7810
imp 7811 92
imp 7812 374
all 7813
imp 7814 3174
imp 3174 7814
imp 7816 92
imp 7815 7817
imp 2565 1030
all 7819
all 7820
imp 7821 2584
imp 7822 92
imp 7823 92
imp 265 7824
imp 7825 92
imp 7826 92
all 7827
imp 7828 92
imp 7829 92
all 7830
imp 7831 92
imp 7832 374
all 7833
imp 3157 335
all 7835
imp 7834 7836
imp 7836 7834
imp 7838 92
imp 7837 7839
imp 7840 92
imp 210 7841
imp 2074 7842
imp 1227 374
all 7844
imp 2916 139
all 7846
imp 7845 7847
imp 7847 7845
imp 7849 92
imp 7848 7850
imp 7851 92
imp 210 7852
imp 3151 7853
all 7854
spec 3168 5 3457
spec 7855 54 7856
spec 7843 1 7857
mp 2422 7858 3457
mp 210 7859 3457
mp 7815 3457 3457
intro 7861
intro 7862
mp 7818 7860 7863
intro 7864
dne 7865
= 3390 2570
imp 7867 92
all 7868
imp 7869 92
+ 2575 285
= 17 7871
imp 7872 92
all 7873
imp 7874 92
imp 7875 92
imp 7870 7876
imp 7877 92
imp 7878 92
imp 7801 7879
imp 7880 92
imp 7881 92
imp 265 7882
imp 7883 92
imp 7884 92
all 7885
imp 7886 92
imp 7887 92
all 7888
imp 7889 92
= 652 2570
imp 7891 92
all 7892
imp 7893 92
+ 2575 145
= 17 7895
imp 7896 92
all 7897
imp 7898 92
imp 7899 92
imp 7894 7900
imp 7901 92
imp 7902 92
imp 7821 7903
imp 7904 92
imp 7905 92
imp 265 7906
imp 7907 92
imp 7908 92
all 7909
imp 7910 92
imp 7911 92
all 7912
imp 7913 92
imp 7832 122
imp 7914 7915
imp 2565 1118
all 7917
all 7918
imp 7919 7903
imp 7920 92
imp 7921 92
imp 265 7922
imp 7923 92
imp 7924 92
all 7925
imp 7926 92
imp 7927 92
all 7928
imp 7929 92
imp 7919 2584
imp 7931 92
imp 7932 92
imp 265 7933
imp 7934 92
imp 7935 92
all 7936
imp 7937 92
imp 7938 92
all 7939
imp 7940 92
imp 7941 122
imp 7930 7942
all 7943
imp 1282 122
imp 2884 7945
all 7946
all 7947
spec 1101 17 3457
spec 7948 54 7949
spec 7944 1 7950
spec 7916 17 7951
mp 7812 7952 3457
spec 2595 17 3457
mp 7890 7953 7954
subst 2624 1 17 7955 4021
subst 506 17 1 7956 3457
intro 7957
gen 7958
mp 7814 7866 7959
intro 7960
mp 3175 3457 7961
imp 2565 955
all 7963
all 7964
imp 7965 7903
imp 7966 92
imp 7967 92
imp 265 7968
imp 7969 92
imp 7970 92
all 7971
imp 7972 92
imp 7973 92
all 7974
imp 7975 92
mp 7816 3457 3457
intro 7977
intro 7978
mp 7818 7860 7979
intro 7980
dne 7981
mp 3174 7982 3457
spec 7813 5 7983
spec 2595 5 3457
mp 7976 7984 7985
intro 7986
mp 3176 7962 7987
intro 7988
intro 7989
intro 7990
gen 7991
gen 7992
mp 3183 7798 7993
intro 7994
imp 3282 725
spec 7996 1 3457
mp 3152 3457 3457
intro 7998
intro 7999
mp 3156 3457 8000
intro 8001
dne 8002
mp 3151 8003 3457
mp 2554 7997 8004
intro 8005
gen 8006
intro 8007
imp 2777 374
all 8009
imp 2910 725
all 8011
imp 8010 8012
imp 8012 8010
imp 8014 92
imp 8013 8015
imp 8016 92
imp 210 8017
imp 1430 8018
imp 1282 374
all 8020
imp 2339 1421
imp 8022 92
imp 8023 92
all 8024
imp 8025 92
imp 1237 2187
imp 2086 8027
imp 8028 92
imp 8026 8029
imp 8030 92
imp 8031 92
imp 1420 8032
imp 8033 92
imp 8034 92
imp 2325 8035
imp 8036 92
imp 8037 92
all 8038
imp 8039 92
imp 8040 139
all 8041
imp 8021 8042
imp 8042 8021
imp 8044 92
imp 8043 8045
imp 8046 92
imp 210 8047
imp 1251 8048
all 8049
spec 3143 17 3457
spec 8050 5 8051
spec 8019 1 8052
mp 1483 8053 4194
mp 210 8054 3457
mp 3135 3457 3457
intro 8056
intro 8057
mp 3138 8055 8058
intro 8059
dne 8060
mp 3132 8061 3457
mp 3134 8008 8062
intro 8063
mp 3160 3457 8064
mp 3136 3457 3457
intro 8066
intro 8067
mp 3138 8055 8068
intro 8069
dne 8070
imp 3285 92
all 8072
imp 4137 92
all 8074
imp 8075 92
spec 2696 5 3457
spec 8076 130 8077
= 1347 5
imp 8079 92
all 8080
imp 8081 92
imp 3242 2670
imp 8083 92
imp 8084 92
all 8085
imp 8086 92
imp 8087 3271
imp 8088 92
imp 8089 92
imp 1354 8090
imp 8091 92
imp 8092 92
imp 3228 8093
imp 8094 92
imp 8095 92
all 8096
imp 8097 92
imp 2198 92
all 8099
imp 8100 92
imp 2355 122
imp 8101 8102
imp 5494 2305
imp 8104 92
imp 8105 92
all 8106
imp 8107 92
imp 2099 5049
imp 5043 8109
imp 8110 92
imp 8108 8111
imp 8112 92
imp 8113 92
imp 2303 8114
imp 8115 92
imp 8116 92
imp 5480 8117
imp 8118 92
imp 8119 92
all 8120
imp 8121 92
imp 5034 2305
imp 8123 92
imp 8124 92
all 8125
imp 8126 92
imp 8127 8111
imp 8128 92
imp 8129 92
imp 3341 8130
imp 8131 92
imp 8132 92
imp 5003 8133
imp 8134 92
imp 8135 92
all 8136
imp 8137 92
imp 8138 122
imp 8122 8139
all 8140
imp 5288 2670
imp 8142 92
imp 8143 92
all 8144
imp 8145 92
imp 1390 5126
imp 5120 8147
imp 8148 92
imp 8146 8149
imp 8150 92
imp 8151 92
imp 1354 8152
imp 8153 92
imp 8154 92
imp 5274 8155
imp 8156 92
imp 8157 92
all 8158
imp 8159 92
imp 5111 2670
imp 8161 92
imp 8162 92
all 8163
imp 8164 92
imp 8165 8149
imp 8166 92
imp 8167 92
imp 2668 8168
imp 8169 92
imp 8170 92
imp 5080 8171
imp 8172 92
imp 8173 92
all 8174
imp 8175 92
imp 8176 122
imp 8160 8177
all 8178
all 8179
spec 2764 145 3457
spec 8180 17 8181
spec 8141 1 8182
spec 8103 5 8183
mp 3282 8184 5353
mp 8098 8185 3457
imp 2395 8082
spec 8187 1 3457
mp 3285 8188 3457
subst 8082 1 5 8186 8189
mp 1332 3457 8190
intro 8191
gen 8192
mp 8073 8078 8193
intro 8194
dne 8195
intro 8196
gen 8197
mp 3134 8071 8198
intro 8199
mp 3161 8065 8200
intro 8201
intro 8202
intro 8203
gen 8204
gen 8205
gen 8206
mp 3169 7995 8207
intro 8208
imp 3242 2669
all 8210
imp 5431 458
all 8212
= 1347 130
imp 8214 92
all 8215
imp 8216 92
imp 8213 8217
imp 8217 8213
imp 8219 92
imp 8218 8220
imp 8221 92
imp 1601 8222
imp 8211 8223
imp 1390 8224
imp 1555 8225
imp 2339 1590
all 8227
imp 7049 1981
all 8229
= 1506 17
imp 8231 92
all 8232
imp 8233 92
imp 8230 8234
imp 8234 8230
imp 8236 92
imp 8235 8237
imp 8238 92
imp 2187 8239
imp 8228 8240
imp 1556 8241
imp 2086 8242
all 8243
imp 5034 1283
all 8245
= 187 2107
imp 8247 92
all 8248
imp 8249 92
imp 8250 5020
all 8251
all 8252
s 1252
* 8254 5
s 8255
= 755 8256
imp 8257 92
all 8258
imp 8259 92
* 1 8256
+ 8261 130
= 17 8262
imp 8263 92
all 8264
imp 8265 92
imp 8266 92
imp 8260 8267
imp 8268 92
imp 8269 92
imp 8253 8270
imp 8271 92
imp 8272 92
imp 265 8273
imp 8274 92
imp 8275 92
all 8276
imp 8277 92
imp 8278 92
all 8279
imp 8280 92
imp 8281 587
all 8282
imp 8283 6048
imp 6048 8283
imp 8285 92
imp 8284 8286
imp 8287 92
imp 5049 8288
imp 8246 8289
imp 1237 8290
imp 5043 8291
all 8292
all 8293
imp 5111 1283
all 8295
imp 6334 587
all 8297
imp 8298 1332
imp 1332 8298
imp 8300 92
imp 8299 8301
imp 8302 92
imp 5126 8303
imp 8296 8304
imp 1237 8305
imp 5120 8306
all 8307
all 8308
all 8309
spec 1345 145 3457
spec 8310 130 8311
spec 8294 17 8312
spec 8244 5 8313
spec 8226 1 8314
mp 1251 8315 3457
mp 1237 8316 3457
imp 8095 8211
imp 2352 8228
all 8319
imp 5060 8246
all 8321
all 8322
spec 1452 145 3457
spec 8323 17 8324
spec 8320 5 8325
spec 8318 1 8326
mp 2551 8327 3457
mp 1285 8317 8328
imp 8095 3270
imp 2352 2189
all 8331
imp 5060 5051
all 8333
all 8334
spec 1457 145 3457
spec 8335 17 8336
spec 8332 5 8337
spec 8330 1 8338
mp 2551 8339 3457
mp 1251 8340 3457
mp 1237 8341 3457
mp 1291 8329 8342
mp 1333 3457 3457
intro 8344
intro 8345
mp 1336 8343 8346
intro 8347
dne 8348
mp 1328 8349 3457
mp 1332 3457 8350
intro 8351
gen 8352
mp 2553 3457 8353
intro 8354
dne 8355
intro 8356
gen 8357
intro 8358
mp 3135 3457 8359
imp 2554 92
all 8361
imp 2910 92
all 8363
imp 8364 92
spec 2666 17 3457
spec 8365 1 8366
imp 2777 506
all 8368
mp 1334 3457 3457
intro 8370
intro 8371
mp 1336 8343 8372
intro 8373
dne 8374
imp 2355 8082
spec 8376 5 3457
spec 8096 1 3457
mp 2551 8378 3457
intro 8379
mp 8098 8377 8380
mp 1332 8375 8381
mp 1328 3457 8382
intro 8383
gen 8384
mp 2553 3457 8385
intro 8386
dne 8387
mp 8369 3457 8388
intro 8389
gen 8390
mp 8362 8367 8391
intro 8392
dne 8393
intro 8394
mp 3136 8360 8395
intro 8396
intro 8397
intro 8398
gen 8399
gen 8400
gen 8401
mp 3144 8209 8402
intro 8403
imp 469 3129
all 8405
all 8406
imp 5559 3129
spec 8406 211 3457
spec 8408 1 8409
mp 5555 8410 5563
gen 8411
intro 8412
all 8408
imp 8406 8414
all 8415
imp 5573 3129
all 8417
ind 8406
mp 8418 8419 5601
spec 2969 1 3457
= 54 1
imp 8422 92
imp 8423 2600
imp 335 8424
spec 228 54 3457
spec 8425 1 8426
spec 4279 1 4280
mp 115 8428 5595
subst 209 0 1 3457 4285
mp 209 3457 8430
intro 8431
mp 3941 8429 8432
mp 335 8427 8433
subst 983 54 1 3457 4462
mp 983 3457 8435
intro 8436
mp 8423 8434 8437
mp 2600 8421 8438
mp 2698 8439 3457
imp 5606 92
imp 513 3129
spec 8442 1 3457
mp 469 8443 3457
imp 2600 8423
spec 207 54 3457
spec 8445 1 8446
mp 2600 8447 3457
subst 2624 1 54 3457 4021
mp 8422 8448 8449
intro 8450
mp 2068 8444 8451
imp 587 92
imp 2630 8453
imp 8454 92
imp 8455 92
all 8456
imp 8457 92
spec 8456 1 3457
imp 5611 92
imp 934 930
imp 8460 8461
spec 937 5 5178
spec 8462 17 8463
mp 374 8464 3457
mp 8460 8465 3457
mp 506 7721 8466
intro 8467
mp 5604 8459 8468
intro 8469
intro 8470
mp 374 3457 3457
intro 8472
intro 8473
mp 3124 3457 8474
intro 8475
dne 8476
mp 374 8471 8477
intro 8478
mp 3124 3457 7723
intro 8480
dne 8481
mp 2630 8479 8482
intro 8483
mp 3125 8484 3457
mp 8458 3457 8485
intro 8486
gen 8487
mp 3127 8452 8488
intro 8489
dne 8490
intro 8491
mp 469 3457 3457
intro 8493
intro 8494
mp 2960 3457 8495
intro 8496
dne 8497
mp 469 8492 8498
intro 8499
mp 2600 3457 3457
intro 8501
intro 8502
mp 2960 3457 8503
intro 8504
dne 8505
mp 2600 8500 8506
intro 8507
mp 2961 3457 3457
intro 8509
intro 8510
mp 2963 3457 8511
intro 8512
dne 8513
mp 2961 8508 8514
intro 8515
mp 2963 3457 8474
intro 8517
dne 8518
mp 374 8516 8519
intro 8520
mp 2964 8521 3457
mp 8441 3457 8522
intro 8523
gen 8524
mp 2966 8440 8525
intro 8526
dne 8527
mp 3128 3457 8528
intro 8529
imp 95 92
imp 2630 8531
imp 8532 92
spec 3126 1 3457
spec 95 1 3457
mp 95 7721 8535
intro 8536
mp 8533 8534 8537
intro 8538
mp 3128 3457 8539
intro 8540
mp 2698 8530 8541
intro 8542
dne 8543
mp 3128 3457 8544
intro 8545
* 249 1
= 8547 5
imp 8548 92
all 8549
imp 8550 92
imp 8551 92
imp 3123 8552
imp 8553 92
spec 3126 249 3457
mp 3123 3457 3457
spec 105 249 3457
subst 8551 0 1 4201 8557
mp 8551 8556 8558
intro 8559
mp 8554 8555 8560
intro 8561
mp 3128 3457 8562
intro 8563
mp 210 8546 8564
intro 8565
dne 8566
intro 8567
intro 8568
imp 1841 3129
spec 8570 1 3457
mp 513 8571 7766
intro 8572
gen 8573
mp 8406 8569 8574
intro 8575
gen 8576
intro 8577
gen 8578
mp 8416 8420 8579
mp 8407 8413 8580
mp 3130 8404 8581
intro 8582
= 8 54
imp 8584 92
all 8585
imp 8586 92
imp 3116 92
imp 8587 8588
imp 2600 8589
all 8590
s 249
+ 8592 1
* 249 249
= 8593 8594
imp 8595 92
all 8596
imp 8597 92
= 8593 2991
imp 8599 92
all 8600
imp 8601 92
imp 222 8588
imp 2600 8603
all 8604
imp 8605 3123
imp 8602 8606
imp 3112 8607
spec 3107 249 3457
spec 8608 54 8609
+ 249 0
= 8611 249
spec 3110 0 3457
= 8611 1
+ 54 54
= 1 8615
= 8615 1
+ 54 0
s 8618
= 8619 211
add0 54
law 8621
refl 8619
law 8623
subst 8620 8618 54 8622 8624
addS 54 0
law 8626
subst 8617 8619 249 8625 8627
refl 8615
law 8629
subst 8616 8615 249 8628 8630
refl 249
law 8632
subst 3117 249 8615 8631 8633
+ 8615 0
add0 8615
law 8636
+ 1 0
= 8611 8638
refl 8611
law 8640
subst 8639 249 8615 8631 8641
subst 8614 8635 8615 8637 8642
subst 8614 8615 249 8634 8643
mp 8612 8613 8644
intro 8645
mp 3112 8610 8646
+ 8592 54
= 8648 8594
spec 8596 54 3457
= 8648 1
+ 54 8615
+ 54 8652
= 1 8594
= 8594 1
* 8615 8615
= 8656 1
+ 8615 8615
+ 8615 1
+ 54 322
= 8659 8660
+ 54 5
+ 8662 1
+ 54 8
= 8663 8664
all 8665
spec 23 54 3457
spec 8666 54 8667
spec 8661 8615 8668
* 54 8615
+ 8670 8670
= 8671 1
+ 8615 8670
= 8673 8659
= 8670 1
+ 2977 2977
= 8676 1
+ 54 2977
= 8678 322
spec 59 54 3457
refl 8678
law 8681
subst 8679 2977 54 8680 8682
+ 1 2977
= 8676 8684
refl 8676
law 8686
subst 8685 2977 54 8680 8687
subst 8677 8678 8615 8683 8688
* 54 322
+ 2977 58
= 8690 8691
* 54 8
+ 251 58
= 8693 8694
all 8695
spec 77 54 3457
spec 8696 54 8697
spec 8692 54 8698
subst 8675 8676 8615 8689 8699
refl 8673
law 8701
subst 8674 8670 8615 8700 8702
+ 1 8670
= 8671 8704
refl 8671
law 8706
subst 8705 8670 8615 8700 8707
subst 8672 8673 8658 8703 8708
* 8615 1
+ 58 58
= 8710 8711
* 8662 1
+ 58 62
= 8713 8714
all 8715
spec 83 54 3457
spec 8716 54 8717
spec 8712 8615 8718
subst 8657 8671 8658 8709 8719
subst 8657 8658 8653 8669 8720
* 8615 249
= 8722 8710
refl 8722
law 8724
subst 8723 249 8615 8631 8725
* 1 249
= 8594 8727
refl 8594
law 8729
subst 8728 249 8615 8631 8730
subst 8655 8722 8656 8726 8731
subst 8655 8656 8653 8721 8732
subst 8654 8594 8653 8733 8730
+ 8652 54
= 8735 1
+ 8615 54
+ 54 8737
= 8738 322
spec 8661 54 8668
refl 8738
law 8741
subst 8739 8737 8652 8740 8742
+ 8652 1
+ 54 8659
= 8744 8745
spec 8666 8615 8667
spec 8746 54 8747
subst 8736 8738 8653 8743 8748
+ 1 54
= 8648 8750
= 8592 1
s 8615
= 1 8737
= 8737 1
s 8635
= 8756 211
refl 8756
law 8758
subst 8757 8635 8615 8637 8759
addS 8615 0
law 8761
subst 8755 8756 8753 8760 8762
refl 8737
law 8764
subst 8754 8737 8753 8763 8765
= 8592 211
refl 8592
law 8768
subst 8767 249 8615 8631 8769
subst 8752 8753 8737 8766 8770
subst 8752 8737 8652 8740 8771
refl 8648
law 8773
subst 8751 8592 8652 8772 8774
subst 8651 8735 8653 8749 8775
subst 8651 8653 8594 8734 8776
mp 8649 8650 8777
intro 8778
mp 8598 8647 8779
= 250 54
imp 8781 92
all 8782
imp 8783 92
spec 199 54 3457
imp 126 2600
imp 2416 8786
all 8787
spec 143 249 3457
spec 8788 1 8789
spec 8787 54 8790
mp 2600 8791 3457
mp 8587 8792 3457
mp 8784 8785 8793
intro 8794
intro 8795
intro 8796
gen 8797
mp 8591 8780 8798
mp 3123 8583 8799
intro 8800
= 2997 145
imp 8802 92
all 8803
imp 8804 92
= 652 2991
imp 8806 92
all 8807
imp 8808 92
imp 8809 92
imp 8805 8810
imp 8811 92
imp 8812 126
all 8813
imp 8814 3100
imp 2600 8815
all 8816
imp 8817 92
imp 2416 8818
imp 8819 92
imp 2422 8820
imp 8820 2422
imp 8822 92
imp 8821 8823
spec 3098 5 3457
mp 8822 3457 3457
intro 8826
intro 8827
mp 8824 8825 8828
intro 8829
dne 8830
mp 2416 3457 3457
imp 370 8453
imp 2600 8833
spec 8834 1 3457
mp 2600 8835 3457
imp 5587 92
imp 8837 370
spec 2987 5 3457
spec 8838 1 8839
imp 8812 92
all 8841
spec 3038 17 3457
= 652 145
imp 8844 92
all 8845
imp 8846 92
spec 199 130 3457
* 389 389
+ 8849 1
= 8850 145
imp 8851 92
all 8852
imp 8853 92
= 652 8849
imp 8855 92
all 8856
imp 8857 92
* 651 651
= 3390 8859
imp 8860 92
all 8861
imp 8862 92
+ 8859 1
= 8864 5
imp 8865 92
all 8866
imp 8867 92
= 3390 5
imp 8869 92
all 8870
imp 8871 92
imp 8868 8872
imp 8863 8873
= 3622 17
imp 8875 92
all 8876
imp 8877 92
= 3622 5
imp 8879 92
all 8880
imp 8881 92
imp 126 8882
imp 8878 8883
all 8884
* 186 186
spec 143 389 3457
spec 8885 8886 8887
spec 8874 130 8888
mp 8858 8889 3457
= 8850 430
imp 8891 92
all 8892
imp 8893 92
= 8864 3065
imp 8895 92
all 8896
imp 8897 92
= 3066 5
imp 8899 92
all 8900
imp 8901 92
imp 8902 8868
imp 8898 8903
* 653 653
+ 8905 1
= 8906 17
imp 8907 92
all 8908
imp 8909 92
= 8906 5
imp 8911 92
all 8912
imp 8913 92
imp 126 8914
imp 8910 8915
all 8916
* 1 1
spec 143 8886 3457
spec 8917 8918 8919
spec 8904 130 8920
= 652 17
imp 8922 92
all 8923
imp 8924 92
= 652 5
imp 8926 92
all 8927
imp 8928 92
= 8864 72
imp 8930 92
all 8931
imp 8932 92
imp 8929 8933
imp 8925 8934
= 3390 130
imp 8936 92
all 8937
imp 8938 92
* 653 17
+ 8940 1
= 8941 166
imp 8942 92
all 8943
imp 8944 92
imp 126 8945
imp 8939 8946
all 8947
= 3622 130
imp 8949 92
all 8950
imp 8951 92
* 879 17
+ 8953 1
= 8954 166
imp 8955 92
all 8956
imp 8957 92
imp 126 8958
imp 8952 8959
all 8960
all 8961
spec 175 186 3457
spec 8962 1 8963
spec 8948 186 8964
spec 8935 1 8965
imp 139 8929
imp 2649 8967
= 3390 17
imp 8969 92
all 8970
imp 8971 92
imp 126 8872
imp 8972 8973
all 8974
spec 143 186 3457
spec 8975 5 8976
spec 8968 1 8977
mp 5583 8978 3457
= 2997 285
imp 8980 92
all 8981
imp 8982 92
= 3390 2991
imp 8984 92
all 8985
imp 8986 92
imp 8987 92
imp 8983 8988
imp 8989 92
imp 8990 139
spec 8991 1 3457
mp 8812 8992 3457
mp 126 8979 8993
mp 5587 8966 8994
mp 5587 8995 8994
mp 8894 8921 8996
mp 8805 3457 3457
intro 8998
intro 8999
mp 8811 3457 9000
intro 9001
dne 9002
mp 8805 8997 9003
mp 8854 8890 9004
mp 8847 8848 9005
mp 92 3457 9006
intro 9007
gen 9008
mp 8842 8843 9009
intro 9010
dne 9011
intro 9012
mp 2985 8840 9013
mp 222 8836 9014
mp 506 9015 3457
intro 9016
intro 9017
intro 9018
gen 9019
mp 8817 8832 9020
intro 9021
mp 8820 8831 9022
intro 9023
intro 9024
intro 9025
gen 9026
gen 9027
mp 3108 8801 9028
intro 9029
mp 2629 3457 8503
intro 9031
dne 9032
mp 2600 3457 9033
imp 3081 92
all 9035
spec 3038 5 3457
imp 5587 2698
imp 1483 9038
imp 934 9039
spec 3050 5 3457
spec 9040 17 9041
mp 8460 9042 3457
mp 2416 9043 3457
= 755 186
imp 9045 92
all 9046
imp 9047 92
imp 204 5587
imp 9048 9049
imp 126 8929
imp 8925 9051
all 9052
spec 143 6 3457
spec 9053 211 9054
spec 9050 17 9055
imp 139 7761
spec 193 5 3457
spec 9057 1 9058
imp 8812 139
spec 9060 1 3457
mp 3081 9061 3457
mp 126 9059 9062
mp 191 9056 9063
imp 8812 1841
spec 3063 17 3457
mp 1483 9066 4194
spec 9065 1 9067
mp 3081 9068 3457
mp 513 9064 9069
mp 830 9044 9070
mp 2074 9071 3457
mp 92 3457 9072
intro 9073
gen 9074
mp 9036 9037 9075
intro 9076
dne 9077
intro 9078
intro 9079
intro 9080
gen 9081
mp 3090 9034 9082
intro 9083
intro 9084
mp 3094 3457 9085
mp 2600 8421 3457
mp 2698 9087 3457
imp 8990 126
all 9089
imp 9090 8453
imp 2600 9091
spec 9092 1 3457
spec 2957 1 3457
spec 2956 17 9094
spec 504 5 3457
* 5 17
= 9097 1
= 1 72
= 73 1382
spec 69 5 3457
spec 9100 1 9101
refl 62
law 9103
subst 9099 62 67 9102 9104
subst 9098 62 17 3457 9105
mp 4027 9096 9106
intro 9107
mp 506 9095 9108
spec 3942 17 3943
mp 1483 4188 3457
mp 583 9110 9111
subst 1662 17 0 3457 3992
mp 4272 9112 9113
intro 9114
mp 1237 9109 9115
mp 209 9116 8430
intro 9117
mp 3941 8429 9118
mp 335 8427 9119
imp 5587 1889
spec 207 5 3457
spec 9121 17 9122
mp 830 9123 3457
= 73 17
spec 56 5 3457
subst 9125 54 1 8449 9126
subst 9099 62 5 9127 9104
subst 1888 62 17 3457 9128
mp 1925 9124 9129
intro 9130
mp 983 9131 8435
intro 9132
mp 8423 9120 9133
mp 2600 9093 9134
= 3066 145
imp 9136 92
all 9137
imp 9138 92
* 130 130
+ 9140 1
= 9141 285
imp 9142 92
all 9143
imp 9144 92
imp 9145 8991
= 3066 602
imp 9147 92
all 9148
imp 9149 92
= 2997 602
imp 9151 92
all 9152
imp 9153 92
= 3622 2991
imp 9155 92
all 9156
imp 9157 92
imp 9158 92
imp 9154 9159
imp 9160 92
imp 9161 126
imp 9150 9162
all 9163
spec 3085 130 3457
spec 9164 5 9165
spec 9146 1 9166
all 1844
imp 9168 92
= 3066 439
imp 9170 92
all 9171
imp 9172 92
= 9141 1873
imp 9174 92
all 9175
imp 9176 92
+ 1873 1
= 9178 5
imp 9179 92
all 9180
imp 9181 92
= 9141 5
imp 9183 92
all 9184
imp 9185 92
imp 9182 9186
imp 9177 9187
* 145 145
+ 9189 1
= 9190 17
imp 9191 92
all 9192
imp 9193 92
= 9190 5
imp 9195 92
all 9196
imp 9197 92
imp 126 9198
imp 9194 9199
all 9200
spec 143 430 3457
spec 9201 72 9202
spec 9188 130 9203
= 131 145
imp 9205 92
all 9206
imp 9207 92
= 9141 1779
imp 9209 92
all 9210
imp 9211 92
imp 139 9212
imp 9208 9213
= 146 285
imp 9215 92
all 9216
imp 9217 92
= 165 1747
imp 9219 92
all 9220
imp 9221 92
imp 126 9222
imp 9218 9223
all 9224
* 285 17
+ 9226 1
= 9227 166
imp 9228 92
all 9229
imp 9230 92
imp 126 9231
imp 8217 9232
all 9233
all 9234
spec 175 5 3457
spec 9235 17 9236
spec 9225 5 9237
spec 9214 5 9238
imp 135 92
imp 725 92
imp 9241 454
spec 224 17 3457
spec 9242 5 9243
mp 9240 9244 3457
mp 465 9239 9245
mp 5847 9246 5910
mp 9173 9204 9247
= 72 130
imp 5891 9182
spec 128 72 3457
spec 9250 130 9251
mp 9249 9252 3457
mp 9169 9248 9253
mp 9139 9167 9254
mp 8812 9255 3457
intro 9256
gen 9257
mp 8814 9135 9258
mp 506 9259 9108
mp 92 3457 9260
intro 9261
all 9060
spec 9092 5 3457
mp 2416 9264 3457
= 9141 145
imp 9266 92
all 9267
imp 9268 92
= 9190 285
imp 9270 92
all 9271
imp 9272 92
imp 8990 725
imp 9273 9274
spec 9164 17 9165
spec 9275 1 9276
= 9141 439
imp 9278 92
all 9279
imp 9280 92
= 9190 1873
imp 9282 92
all 9283
imp 9284 92
imp 9182 9198
imp 9285 9286
* 285 285
+ 9288 1
= 9289 17
imp 9290 92
all 9291
imp 9292 92
= 9289 5
imp 9294 92
all 9295
imp 9296 92
imp 126 9297
imp 9293 9298
all 9299
spec 143 3065 3457
spec 9300 72 9301
spec 9287 130 9302
= 131 130
imp 9304 92
all 9305
imp 9306 92
= 146 145
imp 9308 92
all 9309
imp 9310 92
= 9190 1779
imp 9312 92
all 9313
imp 9314 92
imp 725 9315
imp 9311 9316
= 1347 285
imp 9318 92
all 9319
imp 9320 92
= 9227 1747
imp 9322 92
all 9323
imp 9324 92
imp 126 9325
imp 9321 9326
all 9327
= 1506 130
imp 9329 92
all 9330
imp 9331 92
* 602 17
+ 9333 1
= 9334 166
imp 9335 92
all 9336
imp 9337 92
imp 126 9338
imp 9332 9339
all 9340
all 9341
spec 175 17 3457
spec 9342 17 9343
spec 9328 17 9344
spec 9317 5 9345
spec 110 17 3457
mp 9307 9346 9347
mp 135 9348 3457
mp 9281 9303 9349
mp 9169 9350 9253
mp 9269 9277 9351
mp 8812 9352 3457
intro 9353
gen 9354
mp 9263 9265 9355
mp 8460 9356 3457
mp 92 3457 9357
intro 9358
mp 218 9262 9359
intro 9360
dne 9361
mp 92 3457 9362
intro 9363
gen 9364
mp 373 3457 9365
intro 9366
dne 9367
intro 9368
mp 469 9369 8498
intro 9370
mp 2600 9371 8506
intro 9372
mp 2961 9373 8514
intro 9374
mp 374 9375 8519
intro 9376
mp 2964 9377 3457
mp 92 3457 9378
intro 9379
gen 9380
mp 2966 9088 9381
intro 9382
dne 9383
intro 9384
dne 9385
intro 9386
mp 3090 3457 3457
intro 9388
intro 9389
mp 3092 3457 9390
intro 9391
dne 9392
mp 3090 9387 9393
intro 9394
mp 3092 3457 8503
intro 9396
dne 9397
mp 2600 9395 9398
intro 9399
mp 3093 9400 3457
intro 9401
mp 3095 9086 9402
intro 9403
gen 9404
mp 3099 9030 9405
intro 9406
spec 2987 1 3457
spec 2986 5 9408
= 755 130
imp 9410 92
all 9411
imp 9412 92
spec 199 17 3457
+ 2991 1
= 9415 130
imp 9416 92
all 9417
imp 9418 92
= 652 8886
imp 9420 92
all 9421
imp 9422 92
+ 8886 1
= 9424 5
imp 9425 92
all 9426
imp 9427 92
imp 9428 8929
imp 9423 9429
* 211 211
spec 8975 9431 8976
spec 9430 17 9432
mp 3078 3457 3457
intro 9434
intro 9435
mp 3080 3457 9436
intro 9437
dne 9438
mp 3078 9433 9439
= 9415 3065
imp 9441 92
all 9442
imp 9443 92
= 9424 9140
imp 9445 92
all 9446
imp 9447 92
imp 9186 9428
imp 9448 9449
= 8850 17
imp 9451 92
all 9452
imp 9453 92
= 8850 5
imp 9455 92
all 9456
imp 9457 92
imp 126 9458
imp 9454 9459
all 9460
spec 143 9431 3457
spec 9461 430 9462
spec 9450 17 9463
= 9424 166
imp 9465 92
all 9466
imp 9467 92
imp 204 9468
imp 830 9469
= 755 145
imp 9471 92
all 9472
imp 9473 92
* 389 17
+ 9475 1
= 9476 1779
imp 9477 92
all 9478
imp 9479 92
imp 126 9480
imp 9474 9481
all 9482
* 651 17
+ 9484 1
= 9485 166
imp 9486 92
all 9487
imp 9488 92
imp 126 9489
imp 2649 9490
all 9491
all 9492
spec 175 211 3457
spec 9493 5 9494
spec 9483 211 9495
spec 9470 5 9496
mp 469 9497 3457
mp 469 9498 3457
mp 9444 9464 9499
mp 3070 9500 3457
mp 9419 9440 9501
mp 9413 9414 9502
intro 9503
mp 2959 9409 9504
intro 9505
intro 9506
gen 9507
gen 9508
gen 9509
mp 3086 9407 9510
intro 9511
imp 3081 513
imp 1483 9513
spec 3060 5 3457
spec 9514 1 9515
mp 2416 9516 3457
mp 3016 9517 3457
intro 9518
gen 9519
intro 9520
gen 9521
mp 3064 9512 9522
intro 9523
imp 378 513
spec 649 5 3457
spec 9525 1 9526
= 187 17
imp 9528 92
all 9529
imp 9530 92
spec 199 5 3457
= 3066 17
imp 9533 92
all 9534
imp 9535 92
= 187 3065
imp 9537 92
all 9538
imp 9539 92
= 755 9140
imp 9541 92
all 9542
imp 9543 92
imp 9186 5587
imp 9544 9545
spec 9053 430 9054
spec 9546 5 9547
spec 3056 5 3457
mp 2416 9549 3457
mp 9540 9548 9550
= 3066 430
imp 9552 92
all 9553
imp 9554 92
= 9141 3065
imp 9556 92
all 9557
imp 9558 92
imp 8902 9186
imp 9559 9560
spec 9201 8918 9202
spec 9561 5 9562
= 9141 72
imp 9564 92
all 9565
imp 9566 92
imp 139 9567
imp 135 9568
spec 9235 1 9236
spec 173 5 9570
spec 9569 1 9571
mp 126 9572 3457
mp 126 9573 3457
mp 9555 9563 9574
mp 3009 3457 3457
intro 9576
intro 9577
mp 3015 3457 9578
intro 9579
dne 9580
mp 3009 9575 9581
mp 9536 9551 9582
mp 9531 9532 9583
intro 9584
mp 218 9527 9585
intro 9586
intro 9587
gen 9588
gen 9589
mp 3061 9524 9590
intro 9591
+ 252 1
= 9593 430
imp 9594 92
all 9595
imp 9596 92
= 7 252
imp 9598 92
all 9599
imp 9600 92
= 187 5859
imp 9602 92
all 9603
imp 9604 92
= 5860 5
imp 9606 92
all 9607
imp 9608 92
imp 9609 204
imp 9605 9610
s 58
spec 5590 9612 5591
spec 9611 8918 9613
= 211 9612
= 6 1
imp 9616 204
spec 128 211 3457
spec 9617 9612 9618
= 1 252
= 252 1
spec 15 1 3457
spec 14 54 9622
+ 5 54
= 1 9624
= 9624 1
s 8638
+ 5 0
s 9628
= 9629 211
add0 1
law 9631
refl 9627
law 9633
subst 9630 8638 1 9632 9634
addS 1 0
law 9636
subst 9626 9627 211 9635 9637
refl 8750
law 9639
subst 9625 8750 211 9638 9640
= 252 211
spec 59 1 3457
refl 9612
law 9644
subst 9642 58 1 9643 9645
subst 9621 211 8750 9641 9646
subst 9621 8750 322 9623 9647
subst 9620 9612 322 9648 9645
subst 9616 8750 322 9623 9641
subst 9616 322 9612 9649 9650
mp 9615 9619 9651
mp 9601 9614 9652
= 5860 3065
imp 9654 92
all 9655
imp 9656 92
imp 8902 9609
imp 9657 9658
= 5850 17
imp 9660 92
all 9661
imp 9662 92
= 5850 5
imp 9664 92
all 9665
imp 9666 92
imp 126 9667
imp 9663 9668
all 9669
spec 143 9612 3457
spec 9670 8918 9671
spec 9659 8918 9672
= 5860 72
imp 9674 92
all 9675
imp 9676 92
imp 126 9677
imp 331 9678
imp 2416 9679
spec 5877 1 5878
spec 5876 1 9681
spec 9680 1 9682
mp 2600 9683 3457
spec 4180 1 4185
mp 4178 9685 4187
mp 2600 9686 3457
mp 335 9684 9687
spec 110 1 3457
mp 110 9688 9689
mp 9597 9673 9690
= 8918 8918
= 430 1
imp 9693 8902
spec 128 8918 3457
spec 9694 8918 9695
refl 8918
law 9697
mp 9692 9696 9698
mp 3001 9691 9699
mp 9597 9653 9700
intro 9701
gen 9702
mp 3057 9592 9703
intro 9704
= 17 54
imp 9706 92
imp 1889 2698
imp 9707 9708
imp 934 9709
spec 3045 5 3457
spec 9710 1 9711
mp 930 9712 3457
= 54 5
spec 8445 5 8446
mp 2416 9715 3457
mp 9714 9716 7738
intro 9717
mp 3041 9713 9718
spec 9121 1 9122
mp 204 9720 3457
mp 205 9719 9721
intro 9722
intro 9723
intro 9724
gen 9725
gen 9726
mp 3051 9705 9727
intro 9728
mp 2627 3457 3457
intro 9730
intro 9731
mp 2629 3457 9732
intro 9733
dne 9734
spec 2626 5 9735
mp 930 9736 3457
mp 3041 9737 3457
mp 122 3457 9738
intro 9739
intro 9740
intro 9741
intro 9742
gen 9743
gen 9744
mp 3046 9729 9745
intro 9746
= 2997 186
imp 9748 92
all 9749
imp 9750 92
+ 289 1
= 9752 2991
imp 9753 92
all 9754
imp 9755 92
imp 9756 92
imp 9751 9757
imp 9758 92
imp 9759 92
all 9760
imp 9761 92
imp 3038 9762
all 9763
= 2997 0
imp 9765 92
all 9766
imp 9767 92
= 322 2991
imp 9769 92
all 9770
imp 9771 92
imp 9772 92
imp 9768 9773
imp 9774 92
imp 9775 92
all 9776
imp 9777 92
ind 3038
spec 9776 0 3457
mp 2984 9780 3457
intro 9781
mp 9778 9779 9782
= 2997 651
imp 9784 92
all 9785
imp 9786 92
+ 890 1
= 9788 2991
imp 9789 92
all 9790
imp 9791 92
imp 9792 92
imp 9787 9793
imp 9794 92
imp 9795 92
all 9796
imp 9797 92
imp 3081 9798
spec 3034 5 3457
spec 9799 1 9800
mp 3016 9801 3457
mp 3032 3457 9802
intro 9803
gen 9804
mp 3037 3457 9805
intro 9806
dne 9807
intro 9808
gen 9809
mp 9764 9783 9810
mp 3039 9747 9811
intro 9812
= 9415 186
imp 9814 92
all 9815
imp 9816 92
s 6
* 9818 9818
= 9752 9819
imp 9820 92
all 9821
imp 9822 92
imp 9823 92
imp 9817 9824
imp 9825 92
spec 3030 211 3457
* 289 289
= 7 9828
imp 9829 92
all 9830
imp 9831 92
imp 9832 92
imp 9428 9833
imp 9834 92
= 8 8886
imp 9836 92
all 9837
imp 9838 92
= 2991 1
imp 9839 9840
imp 9428 9841
spec 232 9431 3457
spec 9842 6 9843
= 3022 5
imp 9845 92
all 9846
imp 9847 92
imp 9848 92
= 8 389
imp 9850 92
all 9851
imp 9852 92
imp 9849 9853
spec 2987 6 3457
spec 9854 9431 9855
mp 9757 9856 3457
mp 9817 9844 9857
mp 3013 3457 3457
intro 9859
intro 9860
mp 3015 3457 9861
intro 9862
dne 9863
mp 3013 9858 9864
spec 3004 211 3457
subst 9835 9431 6 9865 9866
mp 9826 9827 9867
intro 9868
mp 3032 3457 9869
intro 9870
spec 3030 1 3457
= 25 186
imp 9873 92
all 9874
imp 9875 92
imp 139 8902
imp 3070 9877
= 9141 17
imp 9879 92
all 9880
imp 9881 92
imp 126 9186
imp 9882 9883
all 9884
spec 143 8918 3457
spec 9885 5 9886
spec 9878 6 9887
mp 3009 9888 9581
spec 120 5 3457
mp 9876 9889 9890
mp 9751 3457 9891
mp 9756 9892 3457
intro 9893
mp 9759 9872 9894
intro 9895
mp 3032 3457 9896
intro 9897
mp 9757 9871 9898
intro 9899
dne 9900
intro 9901
gen 9902
gen 9903
mp 3035 9813 9904
intro 9905
spec 110 8918 3457
mp 3001 3457 9907
spec 2995 1 3457
mp 2995 9908 9909
intro 9910
gen 9911
mp 3005 9906 9912
intro 9913
s 8918
+ 1 1
+ 9915 9916
= 9917 9431
spec 2993 9916 3457
+ 5 5
+ 2989 9920
= 9921 1
+ 1 8918
+ 1 9923
+ 54 9924
= 1 2991
* 322 322
* 8662 8662
= 9928 1
+ 322 9923
spec 8666 1 8667
spec 8665 9923 9931
* 1 322
+ 8690 9933
* 54 8662
* 5 8662
+ 9935 9936
= 9937 1
+ 322 9933
+ 8662 9936
= 9940 8663
= 9936 1
+ 55 8918
* 5 54
+ 9944 430
+ 1 430
= 9945 9946
spec 56 1 3457
refl 9943
law 9949
subst 9947 55 1 9948 9950
* 5 322
+ 9944 62
= 9952 9953
spec 77 1 3457
spec 76 54 9955
spec 9954 1 9956
subst 9942 9943 9923 9951 9957
refl 9939
law 9959
subst 9941 9933 9923 9958 9960
+ 1 9936
= 9937 9962
= 9935 1
+ 2977 251
= 9965 1
+ 54 58
+ 54 251
= 9968 322
refl 9967
law 9970
subst 9969 58 1 9643 9971
+ 1 251
= 9965 9973
refl 8691
law 9975
subst 9974 2977 54 8680 9976
subst 9966 9967 322 9972 9977
spec 8692 1 8698
subst 9964 8691 322 9978 9979
refl 9934
law 9981
subst 9963 8690 322 9980 9982
subst 9938 9939 9930 9961 9983
spec 8716 1 8717
spec 8715 322 9985
subst 9929 9934 9930 9984 9986
subst 9929 9930 9925 9932 9987
* 322 211
* 8662 6
= 9990 8713
refl 9989
law 9992
subst 9991 211 322 9650 9993
* 1 6
= 2991 9995
refl 9431
law 9997
subst 9996 211 322 9650 9998
subst 9840 9989 9927 9994 9999
subst 9840 9927 9925 9988 10000
subst 9926 9431 9925 10001 9998
+ 54 8918
+ 10003 9916
+ 54 430
+ 10005 9920
= 10006 1
+ 8918 9916
+ 54 10008
+ 430 9920
+ 54 10010
= 10011 322
= 10010 1
+ 8918 1
+ 1 10014
+ 430 5
+ 5 10016
= 10017 8
= 2997 9946
spec 15 8918 3457
spec 10019 1 10020
refl 10015
law 10022
subst 10018 10014 9923 10021 10023
+ 430 8
+ 5 2997
= 10025 10026
+ 3065 8
+ 5 3066
= 10028 10029
all 10030
spec 34 8918 3457
spec 10031 1 10032
spec 10027 1 10033
subst 10013 10015 9924 10024 10034
refl 10009
law 10036
subst 10012 10008 9924 10035 10037
+ 10005 1
+ 54 2997
= 10039 10040
spec 8666 8918 8667
spec 10041 9916 10042
subst 10007 10009 9925 10038 10043
+ 1 9920
= 9921 10045
= 2989 1
+ 8918 54
spec 10019 54 10020
+ 430 54
= 1 10050
= 10050 1
+ 8918 0
s 10053
+ 430 0
s 10055
= 10056 211
add0 8918
law 10058
refl 10054
law 10060
subst 10057 10053 8918 10059 10061
addS 8918 0
law 10063
subst 10052 10054 9915 10062 10064
refl 10048
law 10066
subst 10051 10048 9915 10065 10067
subst 10047 10048 10003 10049 10068
refl 9917
law 10070
subst 10046 9915 10003 10069 10071
subst 9922 10004 9925 10044 10072
subst 9922 9925 9431 10002 10073
mp 9918 9919 10074
intro 10075
gen 10076
mp 2996 9914 10077
intro 10078
imp 222 92
spec 649 1 3457
spec 648 5 10081
mp 10080 10082 3457
mp 204 3457 10083
intro 10084
dne 10085
intro 10086
gen 10087
gen 10088
mp 2988 10079 10089
intro 10090
+ 2971 0
= 10092 0
spec 2974 0 3457
= 10092 1
+ 0 0
add0 0
law 10097
= 10092 8638
mul0 0
law 10100
refl 10092
law 10102
subst 10099 2971 0 10101 10103
subst 10095 10096 0 10098 10104
mp 10093 10094 10105
intro 10106
mp 2976 3457 10107
= 8618 2977
spec 2979 0 3457
= 8618 1
= 1 2977
refl 2977
law 10113
subst 10112 2977 54 8680 10114
subst 10111 54 2977 10115 8622
mp 10109 10110 10116
intro 10117
mp 2981 10108 10118
intro 10119
mp 2984 10091 10120
intro 10121
spec 2953 1 3457
mp 2600 10123 3457
mp 2698 10124 3457
imp 513 92
imp 2600 10126
imp 10127 92
imp 10128 92
imp 506 10129
imp 10130 92
imp 10131 92
all 10132
imp 10133 92
spec 10132 1 3457
spec 2956 5 9094
mp 374 10136 3457
spec 4180 5 4185
mp 4178 10138 4187
mp 2416 10139 3457
mp 331 3944 10140
subst 1625 5 0 3457 4860
mp 3939 10141 10142
intro 10143
mp 2280 10137 10144
mp 209 10145 8430
intro 10146
mp 3941 8429 10147
mp 335 8427 10148
mp 8423 10149 8437
mp 2600 3457 10150
spec 228 1 3457
spec 227 5 10152
spec 2443 1 3457
spec 2442 5 10154
mp 374 10155 3457
mp 2280 10156 10144
mp 222 10153 10157
mp 2942 10158 3457
mp 469 10151 10159
intro 10160
mp 2961 8472 10161
intro 10162
mp 2964 10135 10163
intro 10164
intro 10165
mp 2942 3457 3457
intro 10167
intro 10168
mp 2944 3457 10169
intro 10170
dne 10171
mp 2942 10166 10172
intro 10173
mp 2068 3457 3457
intro 10175
intro 10176
mp 2944 3457 10177
intro 10178
dne 10179
mp 2068 10174 10180
intro 10181
mp 2945 3457 3457
intro 10183
intro 10184
mp 2947 3457 10185
intro 10186
dne 10187
mp 2945 10182 10188
intro 10189
mp 2947 3457 8474
intro 10191
dne 10192
mp 374 10190 10193
intro 10194
mp 2948 10195 3457
mp 10134 3457 10196
intro 10197
gen 10198
mp 2950 10125 10199
intro 10200
dne 10201
intro 10202
intro 10203
gen 10204
mp 2970 10122 10205
intro 10206
spec 2449 1 3457
subst 374 5 0 3457 3457
mp 2448 10208 10209
mp 209 3457 10210
intro 10211
intro 10212
intro 10213
gen 10214
gen 10215
mp 2958 10207 10216
intro 10217
imp 1625 92
imp 10219 92
imp 2068 10220
imp 10221 92
imp 10222 92
imp 506 10223
imp 10224 92
imp 10225 92
all 10226
imp 10227 92
spec 10226 1 3457
mp 2942 10175 3457
intro 10230
mp 2945 8472 10231
intro 10232
mp 2948 10229 10233
intro 10234
mp 10228 3457 10235
intro 10236
dne 10237
intro 10238
intro 10239
gen 10240
mp 2627 8501 10241
intro 10242
mp 2630 3457 10243
intro 10244
dne 10245
intro 10246
intro 10247
gen 10248
mp 2954 10218 10249
intro 10250
imp 4660 92
all 10252
spec 5638 5 5639
imp 4503 2927
imp 10255 4507
imp 10256 92
= 1747 1
* 145 54
spec 56 145 3457
= 1747 1286
imp 4503 983
imp 4504 209
imp 10263 92
imp 10262 10264
imp 4531 983
imp 10266 4535
imp 10267 92
imp 4707 10268
imp 4539 983
imp 10270 4543
imp 10271 92
imp 3832 10272
all 10273
spec 2839 285 3457
mp 2379 10275 3457
spec 10274 17 10276
spec 10269 1 10277
mp 4660 10278 3457
mp 10262 3457 3457
intro 10280
intro 10281
mp 10265 10279 10282
intro 10283
dne 10284
mp 4503 10285 3457
refl 1431
law 10287
subst 10261 1 54 10286 10288
subst 10258 10259 145 10260 10289
= 3622 1301
imp 10291 92
all 10292
imp 10293 92
+ 1306 602
= 17 10295
imp 10296 92
all 10297
imp 10298 92
imp 10299 92
imp 10294 10300
imp 10301 92
imp 10302 92
imp 1298 10303
imp 10304 92
imp 10305 92
imp 265 10306
imp 10307 92
imp 10308 92
all 10309
imp 10310 92
imp 10311 92
all 10312
imp 10313 92
= 3659 5210
imp 10315 92
all 10316
imp 10317 92
+ 5215 609
= 17 10319
imp 10320 92
all 10321
imp 10322 92
imp 10323 92
imp 10318 10324
imp 10325 92
imp 10326 92
imp 5420 10327
imp 10328 92
imp 10329 92
imp 265 10330
imp 10331 92
imp 10332 92
all 10333
imp 10334 92
imp 10335 92
all 10336
imp 10337 92
= 1 1747
imp 3973 10339
imp 10338 10340
= 652 7024
imp 10342 92
all 10343
imp 10344 92
+ 7029 145
= 17 10346
imp 10347 92
all 10348
imp 10349 92
imp 10350 92
imp 10345 10351
imp 10352 92
imp 10353 92
imp 7021 10354
imp 10355 92
imp 10356 92
imp 265 10357
imp 10358 92
imp 10359 92
all 10360
imp 10361 92
imp 10362 92
all 10363
imp 10364 92
= 1 9333
imp 2916 10366
imp 10365 10367
all 10368
imp 5023 1085
imp 10370 92
imp 10371 92
imp 265 10372
imp 10373 92
imp 10374 92
all 10375
imp 10376 92
imp 10377 92
all 10378
imp 10379 92
imp 2379 8040
imp 10381 2393
imp 10382 92
imp 10383 2917
imp 10380 10384
all 10385
all 10386
imp 5100 1085
imp 10388 92
imp 10389 92
imp 265 10390
imp 10391 92
imp 10392 92
all 10393
imp 10394 92
imp 10395 92
all 10396
imp 10397 92
imp 2097 5063
imp 10399 6311
imp 10400 92
imp 10401 2917
imp 10398 10402
all 10403
all 10404
all 10405
imp 4707 10406
imp 6550 1085
imp 10408 92
imp 10409 92
imp 265 10410
imp 10411 92
imp 10412 92
all 10413
imp 10414 92
imp 10415 92
all 10416
imp 10417 92
imp 10418 2918
all 10419
all 10420
all 10421
imp 3832 10422
all 10423
spec 2925 285 3457
spec 10424 17 10425
spec 10407 1 10426
mp 4660 10427 3457
spec 10387 145 10428
spec 10369 130 10429
spec 10341 5 10430
mp 10314 10431 3457
mp 2802 10432 3457
subst 1888 1431 145 10290 10433
intro 10434
mp 10255 3457 10435
* 145 0
spec 49 145 3457
mp 10263 3457 3457
intro 10439
intro 10440
mp 10265 10279 10441
intro 10442
dne 10443
mp 4504 10444 3457
subst 10261 1 0 10445 10288
subst 10258 10437 0 10438 10446
subst 1888 1431 0 10447 10433
intro 10448
mp 4506 10436 10449
intro 10450
mp 10257 3457 10451
intro 10452
gen 10453
mp 10253 10254 10454
intro 10455
dne 10456
intro 10457
gen 10458
gen 10459
intro 10460
intro 10461
gen 10462
gen 10463
gen 10464
mp 2941 10251 10465
intro 10466
= 187 1299
imp 10468 92
all 10469
imp 10470 92
imp 10471 1268
all 10472
all 10473
s 653
* 10475 5
s 10476
= 652 10477
imp 10478 92
all 10479
imp 10480 92
* 1 10477
+ 10482 145
= 17 10483
imp 10484 92
all 10485
imp 10486 92
imp 10487 92
imp 10481 10488
imp 10489 92
imp 10490 92
imp 10474 10491
imp 10492 92
imp 10493 92
imp 265 10494
imp 10495 92
imp 10496 92
all 10497
imp 10498 92
imp 10499 92
all 10500
imp 10501 92
= 1 270
imp 2916 10503
imp 10502 10504
all 10505
all 10506
imp 2921 10507
all 10508
imp 269 1118
all 10510
all 10511
= 652 252
imp 10513 92
all 10514
imp 10515 92
+ 257 145
= 17 10517
imp 10518 92
all 10519
imp 10520 92
imp 10521 92
imp 10516 10522
imp 10523 92
imp 10524 92
imp 10512 10525
imp 10526 92
imp 10527 92
imp 265 10528
imp 10529 92
imp 10530 92
all 10531
imp 10532 92
imp 10533 92
all 10534
imp 10535 92
* 0 17
= 1 10537
imp 3157 10538
imp 10536 10539
all 10540
all 10541
ind 2921
* 0 130
= 1 10544
spec 52 17 3457
refl 10537
law 10547
subst 10545 10537 0 10546 10548
imp 1589 2467
imp 10550 92
imp 10551 92
all 10552
imp 10553 92
imp 2473 1601
imp 1555 10555
imp 10556 92
imp 10554 10557
imp 10558 92
imp 10559 92
imp 2465 10560
imp 10561 92
imp 10562 92
imp 1574 10563
imp 10564 92
imp 10565 92
all 10566
imp 10567 92
imp 2891 10568
imp 10569 2914
imp 10570 92
imp 10571 209
spec 2495 130 3457
spec 10572 1 10573
imp 3242 4028
imp 10575 92
imp 10576 92
all 10577
imp 10578 92
imp 2280 1601
imp 1555 10580
imp 10581 92
imp 10579 10582
imp 10583 92
imp 10584 92
imp 4026 10585
imp 10586 92
imp 10587 92
imp 3228 10588
imp 10589 92
imp 10590 92
all 10591
imp 10592 92
imp 2891 10593
imp 10594 3261
imp 10595 92
imp 269 1268
all 10597
all 10598
imp 10599 971
imp 10600 92
imp 10601 92
imp 265 10602
imp 10603 92
imp 10604 92
all 10605
imp 10606 92
imp 10607 92
all 10608
imp 10609 92
imp 10610 983
spec 985 145 3457
spec 10611 5 10612
mp 10536 10613 3457
subst 10596 5 54 10614 3457
mp 4497 10574 10615
subst 122 0 10537 10549 10616
intro 10617
intro 10618
gen 10619
gen 10620
mp 10542 10543 10621
* 1 602
= 17 10623
imp 10624 92
imp 3242 10625
imp 10626 92
imp 10627 92
all 10628
= 187 3701
imp 10630 92
all 10631
imp 10632 92
imp 10633 1530
all 10634
all 10635
s 879
* 10637 5
s 10638
= 755 10639
imp 10640 92
all 10641
imp 10642 92
* 1 10639
+ 10644 130
= 17 10645
imp 10646 92
all 10647
imp 10648 92
imp 10649 92
imp 10643 10650
imp 10651 92
imp 10652 92
imp 10636 10653
imp 10654 92
imp 10655 92
imp 265 10656
imp 10657 92
imp 10658 92
all 10659
imp 10660 92
imp 10661 92
all 10662
imp 10663 92
* 1 609
= 5 10665
imp 10666 92
imp 2137 10667
imp 10668 92
imp 10669 92
all 10670
imp 10671 92
imp 10664 10672
imp 883 2123
all 10674
all 10675
imp 10676 999
imp 10677 92
imp 10678 92
imp 265 10679
imp 10680 92
imp 10681 92
all 10682
imp 10683 92
imp 10684 92
all 10685
imp 10686 92
* 1 780
= 5 10688
imp 10689 92
imp 5034 10690
imp 10691 92
imp 10692 92
all 10693
imp 10694 92
imp 10687 10695
all 10696
spec 1071 285 3457
spec 10697 17 10698
spec 10673 5 10699
mp 10502 10700 3457
= 5 517
imp 10401 92
all 10703
spec 2696 1 3457
spec 2695 285 10705
* 651 285
= 17 10707
+ 5 602
= 10709 1
* 145 285
+ 10711 285
* 653 602
= 1 10713
= 10713 1
+ 54 145
* 10716 285
+ 54 285
* 10718 602
= 10719 1
+ 285 10711
+ 1 602
= 1506 10722
spec 15 285 3457
spec 10723 10711 10724
* 54 285
+ 10726 10711
* 54 602
* 285 602
+ 10728 10729
+ 1 10729
= 10730 10731
spec 59 285 3457
refl 10727
law 10734
subst 10732 10726 285 10733 10735
* 10718 1
+ 58 1286
= 10737 10738
spec 8716 145 8717
spec 10739 285 10740
subst 10720 10727 10721 10736 10741
subst 10720 10721 10712 10725 10742
= 10713 10623
= 653 1
+ 145 54
spec 6104 54 6105
+ 285 54
= 1 10748
= 10748 1
+ 145 0
s 10751
+ 285 0
s 10753
= 10754 211
add0 145
law 10756
refl 10752
law 10758
subst 10755 10751 145 10757 10759
addS 145 0
law 10761
subst 10750 10752 651 10760 10762
refl 10746
law 10764
subst 10749 10746 651 10763 10765
subst 10745 10746 10716 10747 10766
refl 10707
law 10768
subst 10744 651 10716 10767 10769
subst 10715 10717 10712 10743 10770
subst 10714 10707 10712 10771 10769
= 10709 10722
= 652 1301
imp 10774 92
all 10775
imp 10776 92
+ 1306 145
= 17 10778
imp 10779 92
all 10780
imp 10781 92
imp 10782 92
imp 10777 10783
imp 10784 92
imp 10785 92
imp 2126 10786
imp 10787 92
imp 10788 92
imp 265 10789
imp 10790 92
imp 10791 92
all 10792
imp 10793 92
imp 10794 92
all 10795
imp 10796 92
= 3390 5210
imp 10798 92
all 10799
imp 10800 92
+ 5215 285
= 17 10802
imp 10803 92
all 10804
imp 10805 92
imp 10806 92
imp 10801 10807
imp 10808 92
imp 10809 92
imp 5208 10810
imp 10811 92
imp 10812 92
imp 265 10813
imp 10814 92
imp 10815 92
all 10816
imp 10817 92
imp 10818 92
all 10819
imp 10820 92
imp 5273 8176
imp 10822 6407
imp 10823 92
= 1 10729
imp 10824 10825
imp 10821 10826
imp 7018 5097
all 10828
all 10829
imp 10830 10354
imp 10831 92
imp 10832 92
imp 265 10833
imp 10834 92
imp 10835 92
all 10836
imp 10837 92
imp 10838 92
all 10839
imp 10840 92
imp 6561 1421
imp 10842 92
imp 10843 92
all 10844
imp 10845 92
imp 1237 6482
imp 6475 10847
imp 10848 92
imp 10846 10849
imp 10850 92
imp 10851 92
imp 1420 10852
imp 10853 92
imp 10854 92
imp 6547 10855
imp 10856 92
imp 10857 92
all 10858
imp 10859 92
imp 6424 10860
imp 10861 6583
imp 10862 92
* 602 609
= 1 10864
imp 10863 10865
imp 10841 10866
all 10867
spec 10868 5 3457
spec 10827 1 10869
mp 10797 10870 3457
mp 10401 10871 3457
refl 6103
law 10873
subst 10773 1 10711 10872 10874
subst 10710 10712 10707 10772 10875
imp 5002 3304
imp 3806 3304
imp 8281 3809
imp 10879 92
imp 10880 92
all 10881
imp 10882 92
imp 10883 6297
imp 10884 92
imp 10885 92
imp 10878 10886
imp 10887 92
imp 10888 92
imp 10877 10889
imp 10890 92
imp 10891 92
all 10892
imp 10893 92
imp 2097 10894
imp 5256 2098
imp 10896 92
imp 10895 10897
imp 10898 92
* 17 780
= 10900 0
imp 10901 1353
* 130 813
= 67 10903
imp 10904 92
imp 7116 10905
imp 10906 92
imp 10907 92
all 10908
imp 10909 92
imp 10901 92
imp 10911 5049
imp 5043 10912
imp 10913 92
imp 10910 10914
imp 10915 92
imp 10916 92
imp 10902 10917
imp 10918 92
imp 10919 92
imp 7100 10920
imp 10921 92
imp 10922 92
all 10923
imp 10924 92
imp 2097 10925
imp 10926 7142
imp 10927 92
= 10903 0
imp 10929 1512
* 145 1252
= 67 10931
imp 10932 92
imp 7187 10933
imp 10934 92
imp 10935 92
all 10936
imp 10937 92
imp 10929 92
imp 10939 5126
imp 5120 10940
imp 10941 92
imp 10938 10942
imp 10943 92
imp 10944 92
imp 10930 10945
imp 10946 92
imp 10947 92
imp 7171 10948
imp 10949 92
imp 10950 92
all 10951
imp 10952 92
imp 5273 10953
imp 10954 7213
imp 10955 92
imp 5273 8160
imp 10957 5311
imp 10958 92
imp 6409 7238
imp 10959 10960
imp 10956 10961
imp 6429 2098
= 10931 0
imp 10964 2098
imp 7018 6449
all 10966
all 10967
imp 10968 7038
imp 10969 92
imp 10970 92
imp 265 10971
imp 10972 92
imp 10973 92
all 10974
imp 10975 92
imp 10976 92
all 10977
imp 10978 92
* 285 1514
= 67 10980
imp 10981 92
imp 10979 10982
imp 10983 92
imp 10984 92
all 10985
imp 10986 92
imp 10964 92
imp 10988 6482
imp 6475 10989
imp 10990 92
imp 10987 10991
imp 10992 92
imp 10993 92
imp 10965 10994
imp 10995 92
imp 10996 92
imp 10963 10997
imp 10998 92
imp 10999 92
all 11000
imp 11001 92
imp 6424 11002
imp 6498 1512
imp 11004 92
imp 11003 11005
imp 11006 92
imp 6519 1591
imp 11008 92
imp 11009 92
all 11010
imp 11011 92
imp 1556 6482
imp 6475 11013
imp 11014 92
imp 11012 11015
imp 11016 92
imp 11017 92
imp 2163 11018
imp 11019 92
imp 11020 92
imp 6503 11021
imp 11022 92
imp 11023 92
all 11024
imp 11025 92
imp 6424 11026
imp 11027 6544
imp 11028 92
= 145 8
imp 6585 11030
imp 11029 11031
imp 11007 11032
all 11033
= 10980 0
imp 11035 1353
* 602 2107
= 67 11037
imp 11038 92
imp 6641 11039
imp 11040 92
imp 11041 92
all 11042
imp 11043 92
imp 11035 92
imp 11045 6660
imp 6653 11046
imp 11047 92
imp 11044 11048
imp 11049 92
imp 11050 92
imp 11036 11051
imp 11052 92
imp 11053 92
imp 6607 11054
imp 11055 92
imp 11056 92
all 11057
imp 11058 92
imp 6601 11059
imp 11060 6678
imp 11061 92
imp 6697 2305
imp 11063 92
imp 11064 92
all 11065
imp 11066 92
imp 2099 6660
imp 6653 11068
imp 11069 92
imp 11067 11070
imp 11071 92
imp 11072 92
imp 2303 11073
imp 11074 92
imp 11075 92
imp 6681 11076
imp 11077 92
imp 11078 92
all 11079
imp 11080 92
imp 6601 11081
imp 11082 6722
imp 11083 92
imp 6739 5963
imp 11085 92
imp 11086 92
all 11087
imp 11088 92
imp 5969 6660
imp 6653 11090
imp 11091 92
imp 11089 11092
imp 11093 92
imp 11094 92
imp 5961 11095
imp 11096 92
imp 11097 92
imp 6725 11098
imp 11099 92
imp 11100 92
all 11101
imp 11102 92
imp 6601 11103
imp 11104 6761
imp 11105 92
imp 11106 2356
imp 11084 11107
imp 11062 11108
all 11109
all 11110
* 602 145
= 11112 0
imp 11113 1353
* 609 285
= 67 11115
imp 11116 92
imp 6819 11117
imp 11118 92
imp 11119 92
all 11120
imp 11121 92
imp 11113 92
imp 11123 6834
imp 6828 11124
imp 11125 92
imp 11122 11126
imp 11127 92
imp 11128 92
imp 11114 11129
imp 11130 92
imp 11131 92
imp 6788 11132
imp 11133 92
imp 11134 92
all 11135
imp 11136 92
imp 6782 11137
imp 11138 6852
imp 11139 92
imp 6869 3307
imp 11141 92
imp 11142 92
all 11143
imp 11144 92
imp 3313 6834
imp 6828 11146
imp 11147 92
imp 11145 11148
imp 11149 92
imp 11150 92
imp 4782 11151
imp 11152 92
imp 11153 92
imp 6855 11154
imp 11155 92
imp 11156 92
all 11157
imp 11158 92
imp 6782 11159
imp 11160 6891
imp 11161 92
imp 11162 6933
imp 11140 11163
all 11164
all 11165
all 11166
imp 210 11167
imp 1237 11168
= 62 5004
imp 11170 92
all 11171
imp 11172 92
= 1 2107
imp 2068 11174
imp 11173 11175
all 11176
imp 11177 92
imp 6828 11178
imp 11179 92
+ 5004 1
= 11181 54
imp 11182 92
all 11183
imp 11184 92
imp 11185 1353
v n18
* 5 11187
s 11188
+ 11189 1
= 11190 291
imp 11191 92
all 11192
imp 11193 92
+ 296 11188
= 145 11195
imp 11196 92
all 11197
imp 11198 92
imp 11199 92
imp 11194 11200
imp 11201 92
imp 284 11202
imp 1295 11203
all 11204
all 11205
imp 11206 1315
imp 11207 92
imp 11208 92
imp 265 11209
imp 11210 92
imp 11211 92
all 11212
imp 11213 92
imp 11214 92
all 11215
imp 11216 92
imp 11217 2283
imp 11218 92
imp 11219 92
all 11220
imp 11221 92
= 250 5004
imp 11223 92
all 11224
imp 11225 92
* 5004 1
= 11227 5
imp 11228 92
all 11229
imp 11230 92
imp 11231 92
imp 2251 11232
imp 11226 11233
imp 11234 92
imp 11222 11235
imp 11236 92
imp 11237 92
imp 2281 11238
imp 11239 92
imp 11240 92
imp 11186 11241
imp 11242 92
imp 11243 92
all 11244
imp 11245 92
imp 11180 11246
imp 11180 92
imp 11248 1236
imp 11249 92
imp 11247 11250
imp 11251 92
imp 11185 1236
imp 1183 11203
all 11254
all 11255
imp 11256 1370
imp 11257 92
imp 11258 92
imp 265 11259
imp 11260 92
imp 11261 92
all 11262
imp 11263 92
imp 11264 92
all 11265
imp 11266 92
imp 11267 2305
imp 11268 92
imp 11269 92
all 11270
imp 11271 92
imp 2099 11232
imp 11226 11273
imp 11274 92
imp 11272 11275
imp 11276 92
imp 11277 92
imp 2303 11278
imp 11279 92
imp 11280 92
imp 11253 11281
imp 11282 92
imp 11283 92
all 11284
imp 11285 92
imp 11180 11286
imp 11248 1418
imp 11288 92
imp 11287 11289
imp 11290 92
imp 11185 1418
imp 1014 11203
all 11293
all 11294
imp 11295 1049
imp 11296 92
imp 11297 92
imp 265 11298
imp 11299 92
imp 11300 92
all 11301
imp 11302 92
imp 11303 92
all 11304
imp 11305 92
imp 11306 1591
imp 11307 92
imp 11308 92
all 11309
imp 11310 92
imp 1556 11232
imp 11226 11312
imp 11313 92
imp 11311 11314
imp 11315 92
imp 11316 92
imp 1575 11317
imp 11318 92
imp 11319 92
imp 11292 11320
imp 11321 92
imp 11322 92
all 11323
imp 11324 92
imp 11180 11325
imp 11248 209
imp 11327 92
imp 11326 11328
imp 11329 92
imp 11330 2356
imp 11291 11331
imp 11252 11332
all 11333
all 11334
all 11335
imp 210 11336
imp 2280 11337
all 11338
spec 2405 602 3457
spec 11339 5 11340
spec 11169 609 11341
imp 5235 335
imp 773 5097
all 11344
all 11345
imp 11346 867
imp 11347 92
imp 11348 92
imp 265 11349
imp 11350 92
imp 11351 92
all 11352
imp 11353 92
imp 11354 92
all 11355
imp 11356 92
imp 11357 335
all 11358
= 322 780
imp 11360 92
all 11361
imp 11362 92
spec 2504 609 3457
= 0 609
imp 11365 92
= 2 780
imp 11367 92
all 11368
imp 11369 92
spec 4279 609 4280
spec 115 609 3457
mp 11370 11371 11372
subst 209 0 609 3457 4285
mp 3483 3457 11374
intro 11375
mp 11366 11373 11376
mp 11363 11364 11377
spec 11359 145 11378
spec 11343 5 11379
mp 10797 11380 3457
mp 331 3944 11381
mp 3939 11382 10142
intro 11383
mp 2280 11342 11384
mp 3492 11385 3457
spec 11111 17 11386
spec 11034 1 11387
spec 10962 285 11388
imp 1418 1512
imp 7187 4028
imp 11391 92
imp 11392 92
all 11393
imp 11394 92
imp 2280 5126
imp 5120 11396
imp 11397 92
imp 11395 11398
imp 11399 92
imp 11400 92
imp 11390 11401
imp 11402 92
imp 11403 92
imp 7171 11404
imp 11405 92
imp 11406 92
all 11407
imp 11408 92
imp 5273 11409
imp 11410 7213
imp 11411 92
subst 11412 130 848 3457 3457
mp 10928 11389 11413
mp 10401 11414 3457
mp 10899 11415 3457
subst 3379 6103 10707 10876 11416
mp 10708 3457 11417
intro 11418
gen 11419
mp 10704 10706 11420
intro 11421
dne 11422
intro 11423
mp 10624 3457 3457
intro 11425
intro 11426
mp 10626 3457 11427
intro 11428
dne 11429
mp 10624 11424 11430
intro 11431
mp 3242 3457 3457
intro 11433
intro 11434
mp 10626 3457 11435
intro 11436
dne 11437
mp 3242 11432 11438
intro 11439
mp 10627 11440 3457
mp 10702 3457 11441
intro 11442
gen 11443
mp 10629 10701 11444
intro 11445
dne 11446
mp 10503 3457 11447
intro 11448
* 186 0
* 389 0
= 11451 394
imp 1471 1512
imp 5431 1474
imp 11454 92
imp 11455 92
all 11456
imp 11457 92
imp 1484 1601
imp 1555 11459
imp 11460 92
imp 11458 11461
imp 11462 92
imp 11463 92
imp 11453 11464
imp 11465 92
imp 11466 92
imp 5417 11467
imp 11468 92
imp 11469 92
all 11470
imp 11471 92
imp 2891 11472
imp 2912 1353
imp 11474 92
imp 11473 11475
imp 11476 92
imp 2339 1474
imp 11478 92
imp 11479 92
all 11480
imp 11481 92
imp 1484 2187
imp 2086 11483
imp 11484 92
imp 11482 11485
imp 11486 92
imp 11487 92
imp 1472 11488
imp 11489 92
imp 11490 92
imp 2325 11491
imp 11492 92
imp 11493 92
all 11494
imp 11495 92
imp 2379 11496
imp 11497 2393
imp 11498 92
imp 11499 209
spec 2430 145 3457
spec 11500 130 11501
imp 1418 2098
imp 7049 4028
imp 11504 92
imp 11505 92
all 11506
imp 11507 92
imp 2280 2187
imp 2086 11509
imp 11510 92
imp 11508 11511
imp 11512 92
imp 11513 92
imp 11503 11514
imp 11515 92
imp 11516 92
imp 7013 11517
imp 11518 92
imp 11519 92
all 11520
imp 11521 92
imp 2379 11522
imp 11523 7068
imp 11524 92
subst 11525 285 0 3457 3457
mp 11477 11502 11526
subst 3145 130 0 11527 3892
refl 11450
law 11529
subst 11452 0 130 11528 11530
= 1 11451
= 11451 1
+ 54 17
* 11534 0
mul0 11534
law 11536
= 11451 48
= 389 1
+ 17 54
+ 1 130
= 131 11541
spec 15 17 3457
spec 11542 54 11543
+ 130 54
= 1 11545
= 11545 1
+ 17 0
s 11548
+ 130 0
s 11550
= 11551 211
add0 17
law 11553
refl 11549
law 11555
subst 11552 11548 17 11554 11556
addS 17 0
law 11558
subst 11547 11549 186 11557 11559
refl 11540
law 11561
subst 11546 11540 186 11560 11562
subst 11539 11540 11534 11544 11563
subst 11538 186 11534 11564 11530
subst 11533 11535 0 11537 11565
subst 11532 11450 0 11566 11530
subst 3940 11450 270 11531 11567
imp 1589 1474
imp 11569 92
imp 11570 92
all 11571
imp 11572 92
imp 11573 11461
imp 11574 92
imp 11575 92
imp 1472 11576
imp 11577 92
imp 11578 92
imp 1574 11579
imp 11580 92
imp 11581 92
all 11582
imp 11583 92
imp 2891 11584
imp 11585 2914
imp 11586 92
spec 11500 1 11501
imp 2177 4028
imp 11589 92
imp 11590 92
all 11591
imp 11592 92
imp 11593 11511
imp 11594 92
imp 11595 92
imp 4026 11596
imp 11597 92
imp 11598 92
imp 2162 11599
imp 11600 92
imp 11601 92
all 11602
imp 11603 92
imp 2379 11604
imp 11605 2388
imp 11606 92
imp 10471 2856
all 11608
all 11609
imp 11610 10491
imp 11611 92
imp 11612 92
imp 265 11613
imp 11614 92
imp 11615 92
all 11616
imp 11617 92
imp 11618 92
all 11619
imp 11620 92
imp 10633 2856
all 11622
all 11623
imp 11624 10653
imp 11625 92
imp 11626 92
imp 265 11627
imp 11628 92
imp 11629 92
all 11630
imp 11631 92
imp 11632 92
all 11633
imp 11634 92
imp 11635 209
spec 2872 17 3457
spec 11636 5 11637
imp 10633 305
all 11639
all 11640
= 3390 10639
imp 11642 92
all 11643
imp 11644 92
+ 10644 285
= 17 11646
imp 11647 92
all 11648
imp 11649 92
imp 11650 92
imp 11645 11651
imp 11652 92
imp 11653 92
imp 11641 11654
imp 11655 92
imp 11656 92
imp 265 11657
imp 11658 92
imp 11659 92
all 11660
imp 11661 92
imp 11662 92
all 11663
imp 11664 92
subst 11665 285 0 3457 3457
mp 11621 11638 11666
subst 11607 5 0 11667 3457
mp 11587 11588 11668
subst 122 0 270 11568 11669
mp 10503 3457 11670
intro 11671
mp 2099 11449 11672
intro 11673
dne 11674
intro 11675
intro 11676
gen 11677
gen 11678
intro 11679
gen 11680
mp 10509 10622 11681
intro 11682
gen 11683
gen 11684
gen 11685
mp 2926 10467 11686
intro 11687
imp 1014 2856
all 11689
all 11690
imp 11691 1049
imp 11692 92
imp 11693 92
imp 265 11694
imp 11695 92
imp 11696 92
all 11697
imp 11698 92
imp 11699 92
all 11700
imp 11701 92
= 5 48
imp 11703 92
imp 11702 11704
imp 11705 92
imp 11706 92
all 11707
= 755 10477
imp 11709 92
all 11710
imp 11711 92
+ 10482 130
= 17 11713
imp 11714 92
all 11715
imp 11716 92
imp 11717 92
imp 11712 11718
imp 11719 92
imp 11720 92
imp 11610 11721
imp 11722 92
imp 11723 92
imp 265 11724
imp 11725 92
imp 11726 92
all 11727
imp 11728 92
imp 11729 92
all 11730
imp 11731 92
imp 1183 2856
all 11733
all 11734
imp 11735 1370
imp 11736 92
imp 11737 92
imp 265 11738
imp 11739 92
imp 11740 92
all 11741
imp 11742 92
imp 11743 92
all 11744
imp 11745 92
imp 11746 11704
imp 11747 92
imp 11748 92
all 11749
imp 11750 92
imp 11732 11751
imp 11708 92
imp 2870 11753
all 11754
spec 1071 0 3457
spec 11755 5 11756
spec 11752 1 11757
mp 2870 11758 3457
mul0 1
law 11760
subst 1888 48 0 11761 3457
intro 11762
mp 11703 3457 3457
intro 11764
intro 11765
mp 11705 3457 11766
intro 11767
dne 11768
mp 11703 11763 11769
intro 11770
mp 11702 3457 3457
intro 11772
intro 11773
mp 11705 3457 11774
intro 11775
dne 11776
mp 11702 11771 11777
intro 11778
mp 11706 11779 3457
mp 1418 3457 11780
intro 11781
gen 11782
mp 11708 11759 11783
intro 11784
dne 11785
intro 11786
gen 11787
gen 11788
mp 2873 11688 11789
intro 11790
imp 1227 2670
imp 11792 92
imp 11793 92
all 11794
imp 11795 92
imp 1390 1436
imp 1430 11797
imp 11798 92
imp 11796 11799
imp 11800 92
imp 11801 92
imp 2668 11802
imp 11803 92
imp 11804 92
imp 1419 11805
imp 11806 92
imp 11807 92
all 11808
imp 11809 92
imp 2074 11810
imp 11811 2821
imp 11812 92
imp 1282 1591
imp 11814 92
imp 11815 92
all 11816
imp 11817 92
imp 1556 1291
imp 1251 11819
imp 11820 92
imp 11818 11821
imp 11822 92
imp 11823 92
imp 1575 11824
imp 11825 92
imp 11826 92
imp 2535 11827
imp 11828 92
imp 11829 92
all 11830
imp 11831 92
imp 3151 11832
imp 11833 3155
imp 11834 92
imp 11835 983
spec 2636 17 3457
mp 2074 11837 3457
spec 11836 1 11838
imp 2460 1236
imp 1183 863
all 11841
all 11842
imp 11843 1370
imp 11844 92
imp 11845 92
imp 265 11846
imp 11847 92
imp 11848 92
all 11849
imp 11850 92
imp 11851 92
all 11852
imp 11853 92
imp 11854 1591
imp 11855 92
imp 11856 92
all 11857
imp 11858 92
imp 1556 2432
imp 2416 11860
imp 11861 92
imp 11859 11862
imp 11863 92
imp 11864 92
imp 2163 11865
imp 11866 92
imp 11867 92
imp 11840 11868
imp 11869 92
imp 11870 92
all 11871
imp 11872 92
imp 2630 11873
imp 2698 1418
imp 11875 92
imp 11874 11876
imp 11877 92
subst 11878 5 17 3457 3457
mp 11813 11839 11879
intro 11880
mp 2830 3457 11881
imp 2823 210
all 11883
imp 3363 210
all 11885
imp 11886 3379
imp 3151 11887
spec 2723 17 3457
spec 11888 5 11889
mp 2074 11890 3457
imp 1326 2305
imp 11892 92
imp 11893 92
all 11894
imp 11895 92
imp 11896 3959
imp 11897 92
imp 11898 92
imp 2106 11899
imp 11900 92
imp 11901 92
imp 5398 11902
imp 11903 92
imp 11904 92
all 11905
imp 11906 92
imp 3151 11907
imp 3153 1236
imp 11909 92
imp 11908 11910
imp 11911 92
imp 3973 1888
imp 11912 11913
imp 3242 3307
imp 11915 92
imp 11916 92
all 11917
imp 11918 92
imp 11919 4238
imp 11920 92
imp 11921 92
imp 4782 11922
imp 11923 92
imp 11924 92
imp 3228 11925
imp 11926 92
imp 11927 92
all 11928
imp 11929 92
imp 2891 11930
imp 11931 3261
imp 11932 92
imp 4252 122
imp 11933 11934
all 11935
imp 4820 122
imp 4382 11937
all 11938
all 11939
spec 2828 130 3457
spec 11940 17 11941
spec 11936 5 11942
spec 11914 1 11943
mp 2802 11944 3457
mp 2823 11945 3457
subst 210 5 1 11946 3457
intro 11947
gen 11948
mp 11884 11891 11949
subst 1662 17 5 11950 3992
mp 1925 3457 11951
intro 11952
dne 11953
intro 11954
mp 2832 11882 11955
intro 11956
intro 11957
gen 11958
gen 11959
intro 11960
gen 11961
mp 2840 11791 11962
intro 11963
mp 2820 3457 3457
intro 11965
intro 11966
mp 2822 3457 11967
intro 11968
dne 11969
mp 2798 11970 3457
subst 2624 1 0 11971 4021
subst 1888 0 1 11972 5378
mp 122 3457 11973
intro 11974
imp 3970 1888
imp 11907 11976
imp 4249 122
imp 11930 11978
all 11979
imp 2177 2670
imp 11981 92
imp 11982 92
all 11983
imp 11984 92
imp 1390 2187
imp 2086 11986
imp 11987 92
imp 11985 11988
imp 11989 92
imp 11990 92
imp 1354 11991
imp 11992 92
imp 11993 92
imp 2162 11994
imp 11995 92
imp 11996 92
all 11997
imp 11998 92
imp 2339 2670
imp 12000 92
imp 12001 92
all 12002
imp 12003 92
imp 12004 11988
imp 12005 92
imp 12006 92
imp 2668 12007
imp 12008 92
imp 12009 92
imp 2325 12010
imp 12011 92
imp 12012 92
all 12013
imp 12014 92
imp 12015 122
imp 11999 12016
all 12017
all 12018
spec 2764 17 3457
spec 12019 130 12020
spec 11980 5 12021
spec 11977 1 12022
mp 2796 12023 5392
mp 2819 3457 3457
intro 12025
intro 12026
mp 2822 3457 12027
intro 12028
dne 12029
mp 2074 12030 3457
mp 2818 12024 12031
mp 122 3457 12032
intro 12033
mp 2798 11975 12034
intro 12035
dne 12036
intro 12037
intro 12038
gen 12039
gen 12040
gen 12041
gen 12042
mp 2829 11964 12043
intro 12044
= 1382 285
imp 12046 92
imp 1544 12047
imp 12048 92
imp 12049 92
all 12050
imp 12051 92
imp 1556 5443
imp 1555 12053
imp 12054 92
imp 12052 12055
imp 12056 92
imp 12057 92
imp 1513 12058
imp 12059 92
imp 12060 92
imp 1511 12061
imp 12062 92
imp 2098 1512
= 1061 602
imp 12065 92
imp 6163 12066
imp 12067 92
imp 12068 92
all 12069
imp 12070 92
= 2145 130
imp 12072 92
all 12073
imp 12074 92
imp 12075 92
imp 2099 12076
imp 2086 12077
imp 12078 92
imp 12071 12079
imp 12080 92
imp 12081 92
imp 12064 12082
imp 12083 92
imp 12084 92
imp 6148 12085
imp 12086 92
= 145 130
imp 5193 12088
imp 12087 12089
imp 5002 2098
imp 3304 2098
imp 7018 5020
all 12093
all 12094
imp 12095 7038
imp 12096 92
imp 12097 92
imp 265 12098
imp 12099 92
imp 12100 92
all 12101
imp 12102 92
imp 12103 92
all 12104
imp 12105 92
= 7590 609
imp 12107 92
imp 12106 12108
imp 12109 92
imp 12110 92
all 12111
imp 12112 92
= 5044 145
imp 12114 92
all 12115
imp 12116 92
imp 12117 92
imp 3313 12118
imp 5043 12119
imp 12120 92
imp 12113 12121
imp 12122 92
imp 12123 92
imp 12092 12124
imp 12125 92
imp 12126 92
imp 12091 12127
imp 12128 92
imp 5034 3307
imp 12130 92
imp 12131 92
all 12132
imp 12133 92
imp 12134 5243
imp 12135 92
imp 12136 92
imp 3305 12137
imp 12138 92
imp 12139 92
imp 5003 12140
imp 12141 92
= 285 5
imp 12142 12143
imp 12129 12144
all 12145
imp 5079 3304
imp 3483 3304
imp 8250 5097
all 12149
all 12150
imp 12151 8270
imp 12152 92
imp 12153 92
imp 265 12154
imp 12155 92
imp 12156 92
all 12157
imp 12158 92
imp 12159 92
all 12160
imp 12161 92
= 1061 780
imp 12163 92
imp 12162 12164
imp 12165 92
imp 12166 92
all 12167
imp 12168 92
= 5121 130
imp 12170 92
all 12171
imp 12172 92
imp 12173 92
imp 3492 12174
imp 5120 12175
imp 12176 92
imp 12169 12177
imp 12178 92
imp 12179 92
imp 12148 12180
imp 12181 92
imp 12182 92
imp 12147 12183
imp 12184 92
imp 5111 3486
imp 12186 92
imp 12187 92
all 12188
imp 12189 92
imp 12190 5296
imp 12191 92
imp 12192 92
imp 3484 12193
imp 12194 92
imp 12195 92
imp 5080 12196
imp 12197 92
= 602 5
imp 12198 12199
imp 12185 12200
all 12201
all 12202
imp 3806 1353
= 1061 813
imp 12205 92
imp 6463 12206
imp 12207 92
imp 12208 92
all 12209
imp 12210 92
= 6477 130
imp 12212 92
all 12213
imp 12214 92
imp 12215 92
imp 3815 12216
imp 6475 12217
imp 12218 92
imp 12211 12219
imp 12220 92
imp 12221 92
imp 12204 12222
imp 12223 92
imp 12224 92
imp 6430 12225
imp 12226 92
imp 6561 3809
imp 12228 92
imp 12229 92
all 12230
imp 12231 92
imp 3815 6482
imp 6475 12233
imp 12234 92
imp 12232 12235
imp 12236 92
imp 12237 92
imp 3807 12238
imp 12239 92
imp 12240 92
imp 6547 12241
imp 12242 92
imp 12243 1613
imp 12227 12244
all 12245
all 12246
all 12247
imp 6641 1546
imp 12249 92
imp 12250 92
all 12251
imp 12252 92
= 6655 130
imp 12254 92
all 12255
imp 12256 92
imp 12257 92
imp 1556 12258
imp 6653 12259
imp 12260 92
imp 12253 12261
imp 12262 92
imp 12263 92
imp 1513 12264
imp 12265 92
imp 12266 92
imp 6607 12267
imp 12268 92
imp 6755 1613
imp 12269 12270
all 12271
all 12272
all 12273
all 12274
spec 1620 285 3457
spec 12275 145 12276
spec 12248 130 12277
spec 12203 5 12278
spec 12146 17 12279
spec 12090 1 12280
mp 12063 12281 3457
mp 3255 12282 3457
mp 3367 3457 12283
intro 12284
gen 12285
mp 3257 3457 12286
intro 12287
dne 12288
mp 37 3457 12289
intro 12290
gen 12291
mp 2742 3457 12292
intro 12293
dne 12294
intro 12295
intro 12296
gen 12297
gen 12298
gen 12299
gen 12300
mp 2765 12045 12301
intro 12302
imp 374 2624
imp 2624 374
imp 12305 92
imp 12304 12306
spec 2644 1 3457
spec 2643 5 12308
imp 4137 335
all 12310
imp 12311 2630
spec 2707 5 3457
spec 12312 1 12313
spec 11883 1 3457
mp 2692 12315 3457
mp 209 12316 8430
intro 12317
mp 3941 8429 12318
intro 12319
gen 12320
mp 2705 12314 12321
mp 2630 12309 12322
mp 2422 12323 3457
mp 12304 3457 3457
intro 12325
intro 12326
mp 12307 12324 12327
intro 12328
dne 12329
imp 4137 210
all 12331
imp 12332 506
spec 2719 5 3457
spec 12333 1 12334
mp 2717 12335 3457
mp 374 12330 12336
subst 2624 1 5 12337 4021
intro 12338
intro 12339
gen 12340
gen 12341
mp 2724 12303 12342
intro 12343
imp 12311 506
spec 2714 5 3457
spec 12345 1 12346
mp 2705 12347 12321
intro 12348
gen 12349
gen 12350
mp 2720 12344 12351
intro 12352
spec 8076 1 8077
spec 4064 1 3457
mp 2692 12355 3457
mp 335 4170 12356
imp 2823 209
imp 8460 92
imp 3363 209
all 12360
imp 8453 12361
spec 2711 17 3457
spec 12362 5 12363
mp 12359 12364 3457
spec 12358 1 12365
mp 2692 12366 3457
subst 2624 1 0 12367 4021
mp 3940 12357 12368
mp 92 3457 12369
intro 12370
gen 12371
mp 2694 12354 12372
intro 12373
dne 12374
intro 12375
dne 12376
intro 12377
gen 12378
gen 12379
mp 2715 12353 12380
intro 12381
mp 2425 3457 3457
intro 12383
intro 12384
mp 2691 3457 12385
intro 12386
dne 12387
mp 2424 12388 3457
mp 209 3457 12389
intro 12390
imp 2818 209
imp 2554 209
all 12393
imp 1485 12394
spec 2439 5 3457
spec 12395 17 12396
mp 12359 12397 3457
spec 12392 1 12398
mp 2690 3457 3457
intro 12400
intro 12401
mp 2691 3457 12402
intro 12403
dne 12404
mp 2422 12405 3457
mp 2689 12399 12406
mp 209 3457 12407
intro 12408
mp 2424 12391 12409
intro 12410
dne 12411
intro 12412
gen 12413
intro 12414
gen 12415
gen 12416
mp 2712 12382 12417
intro 12418
imp 2698 12361
spec 2702 17 3457
spec 12420 5 12421
mp 2424 12422 3457
spec 12358 1 12423
mp 2692 12424 3457
subst 2624 1 0 12425 4021
mp 3940 12357 12426
mp 92 3457 12427
intro 12428
gen 12429
mp 2694 12354 12430
intro 12431
dne 12432
intro 12433
dne 12434
intro 12435
gen 12436
gen 12437
mp 2708 12419 12438
intro 12439
intro 12389
gen 12441
intro 12442
gen 12443
gen 12444
mp 2703 12440 12445
intro 12446
imp 2460 1471
imp 1236 1471
imp 4310 1421
imp 12450 92
imp 12451 92
all 12452
imp 12453 92
imp 1237 2432
imp 2416 12455
imp 12456 92
imp 12454 12457
imp 12458 92
imp 12459 92
imp 12449 12460
imp 12461 92
imp 12462 92
imp 12448 12463
imp 12464 92
imp 12465 92
all 12466
imp 12467 92
imp 2630 12468
imp 2698 1471
imp 12470 92
imp 12469 12471
imp 12472 92
spec 2693 0 3457
dne 7722
intro 12475
mp 12469 3457 12476
intro 4285
mp 12470 12477 12478
intro 12479
mp 12473 12474 12480
intro 12481
mp 2695 3457 12482
intro 12483
imp 2689 92
all 12485
spec 2666 1 3457
spec 2665 5 12487
imp 3911 92
spec 3910 1 3457
intro 3457
mp 2690 3457 12491
dne 3600
intro 12493
mp 2425 12492 12494
intro 12495
mp 2692 12490 12496
intro 12497
mp 12489 3457 12498
intro 12499
gen 12500
mp 12486 12488 12501
intro 12502
dne 12503
mp 2695 3457 12504
intro 12505
mp 2698 12484 12506
intro 12507
dne 12508
gen 12509
gen 12510
mp 2697 12447 12511
intro 12512
imp 8362 92
spec 2666 5 3457
spec 12514 1 12515
imp 2759 92
all 12517
imp 12518 92
imp 1624 92
all 12520
imp 12521 92
spec 12520 5 3457
spec 2741 1 3457
mp 1447 12524 3457
intro 12525
mp 2743 12523 12526
intro 12527
mp 12522 3457 12528
intro 12529
gen 12530
mp 2434 3457 12531
intro 12532
dne 12533
mp 12519 3457 12534
intro 12535
gen 12536
mp 2664 12516 12537
intro 12538
dne 12539
gen 12540
gen 12541
mp 2667 12513 12542
intro 12543
imp 469 12514
all 12545
all 12546
imp 5559 12514
imp 469 8365
all 12549
spec 12550 211 3457
spec 12548 1 12551
mp 5555 12552 5563
gen 12553
intro 12554
all 12548
imp 12546 12556
all 12557
imp 5573 2665
all 12559
ind 12546
mp 12560 12561 5601
imp 1469 92
imp 1417 1471
imp 1418 1471
imp 10512 971
imp 12566 92
imp 12567 92
imp 265 12568
imp 12569 92
imp 12570 92
all 12571
imp 12572 92
imp 12573 92
all 12574
imp 12575 92
imp 12576 4028
imp 12577 92
imp 12578 92
all 12579
imp 12580 92
imp 2280 1436
imp 1430 12582
imp 12583 92
imp 12581 12584
imp 12585 92
imp 12586 92
imp 12565 12587
imp 12588 92
imp 12589 92
imp 12564 12590
imp 12591 92
imp 12592 92
all 12593
imp 12594 92
spec 8361 0 3457
imp 1469 1471
imp 209 1471
= 67 5
imp 12599 92
imp 4324 12600
imp 12601 92
imp 12602 92
all 12603
imp 12604 92
imp 210 1485
imp 1483 12606
imp 12607 92
imp 12605 12608
imp 12609 92
imp 12610 92
imp 12598 12611
imp 12612 92
imp 12613 92
imp 12597 12614
imp 12615 92
spec 12593 1 3457
mp 12597 3457 12478
mp 12598 3457 12478
imp 4299 309
imp 12620 92
imp 12621 92
imp 265 12622
imp 12623 92
imp 12624 92
all 12625
imp 12626 92
imp 12627 92
all 12628
imp 12629 92
imp 59 92
imp 12630 12631
imp 12632 92
spec 12603 54 3457
spec 320 17 3457
mp 12630 3457 12635
mp 59 12636 9643
intro 12637
mp 12633 12634 12638
intro 12639
mp 12605 3457 12640
intro 12491
mp 12607 12641 12642
intro 12643
mp 12610 12619 12644
intro 12645
mp 12613 12618 12646
intro 12647
mp 12616 12617 12648
intro 12649
mp 12595 12596 12650
intro 12651
mp 12514 3457 12652
intro 12653
imp 3282 92
all 12655
imp 12656 92
imp 8040 92
all 12658
imp 12659 92
imp 513 12660
spec 12661 1 3457
= 9593 17
imp 12663 92
all 12664
imp 12665 92
spec 9611 5 9613
mp 9601 12667 9652
= 1883 17
imp 12669 92
all 12670
imp 12671 92
= 9593 1779
imp 12673 92
all 12674
imp 12675 92
= 5860 9226
imp 12677 92
all 12678
imp 12679 92
= 9227 5
imp 12681 92
all 12682
imp 12683 92
imp 12684 9609
imp 12680 12685
spec 9670 344 9671
spec 12686 5 12687
= 5860 7569
imp 12689 92
all 12690
imp 12691 92
imp 126 12692
imp 331 12693
imp 1555 12694
all 12695
spec 5877 130 5878
spec 12696 1 12697
spec 5867 1 12698
imp 1417 92
imp 8082 92
imp 12701 1882
spec 649 130 3457
spec 12702 54 12703
mp 12700 12704 3457
mp 1430 12699 12705
= 1431 0
mul0 130
law 12708
subst 12707 0 1 4201 12709
= 1 1779
refl 344
law 12712
subst 12711 344 5 3457 12713
subst 1888 344 0 12710 12714
mp 1418 3457 12715
intro 12716
mp 209 12717 8430
intro 12718
mp 3941 8429 12719
mp 335 12706 12720
mp 110 12721 9689
mp 12676 12688 12722
= 1779 1
imp 12724 12684
spec 128 344 3457
spec 12725 5 12726
mp 931 12727 3457
mp 12672 12723 12728
mp 12666 12668 12729
mp 469 12662 12730
imp 2355 92
all 12732
imp 12733 92
imp 8138 92
all 12735
imp 12736 92
imp 5111 3307
imp 12738 92
imp 12739 92
all 12740
imp 12741 92
imp 3313 5126
imp 5120 12743
imp 12744 92
imp 12742 12745
imp 12746 92
imp 12747 92
imp 3305 12748
imp 12749 92
imp 12750 92
imp 5080 12751
imp 12752 92
imp 12753 92
all 12754
imp 12755 92
imp 12756 92
all 12757
imp 12758 92
= 389 0
imp 5002 12760
imp 2098 12760
= 187 7022
imp 12763 92
all 12764
imp 12765 92
imp 12766 5020
all 12767
all 12768
s 1299
* 12770 5
s 12771
= 755 12772
imp 12773 92
all 12774
imp 12775 92
* 1 12772
+ 12777 130
= 17 12778
imp 12779 92
all 12780
imp 12781 92
imp 12782 92
imp 12776 12783
imp 12784 92
imp 12785 92
imp 12769 12786
imp 12787 92
imp 12788 92
imp 265 12789
imp 12790 92
imp 12791 92
all 12792
imp 12793 92
imp 12794 92
all 12795
imp 12796 92
imp 12797 2305
imp 12798 92
imp 12799 92
all 12800
imp 12801 92
imp 12802 8111
imp 12803 92
imp 12804 92
imp 12762 12805
imp 12806 92
imp 12807 92
imp 12761 12808
imp 12809 92
imp 12810 92
all 12811
imp 12812 92
spec 12757 186 3457
= 186 0
imp 2104 12815
imp 1512 12815
imp 10633 2123
all 12818
all 12819
imp 12820 10653
imp 12821 92
imp 12822 92
imp 265 12823
imp 12824 92
imp 12825 92
all 12826
imp 12827 92
imp 12828 92
all 12829
imp 12830 92
imp 12831 12047
imp 12832 92
imp 12833 92
all 12834
imp 12835 92
imp 1556 2150
imp 2086 12837
imp 12838 92
imp 12836 12839
imp 12840 92
imp 12841 92
imp 12817 12842
imp 12843 92
imp 12844 92
imp 12816 12845
imp 12846 92
spec 12811 5 3457
mp 2104 3457 3457
intro 12849
dne 12850
intro 12851
mp 12816 3457 12852
mp 1512 3457 3457
intro 12854
dne 12855
intro 12856
mp 12817 3457 12857
imp 10471 1530
all 12859
all 12860
s 10903
+ 12862 1
= 12863 10477
imp 12864 92
all 12865
imp 12866 92
+ 10482 10903
= 17 12868
imp 12869 92
all 12870
imp 12871 92
imp 12872 92
imp 12867 12873
imp 12874 92
imp 12875 92
imp 12861 12876
imp 12877 92
imp 12878 92
imp 265 12879
imp 12880 92
imp 12881 92
all 12882
imp 12883 92
imp 12884 92
all 12885
imp 12886 92
* 10623 5
= 12888 145
imp 12889 92
imp 12887 12890
imp 12891 92
spec 12834 10623 3457
* 130 1252
s 12894
+ 12895 1
= 12896 10639
imp 12897 92
all 12898
imp 12899 92
+ 10644 12894
= 17 12901
imp 12902 92
all 12903
imp 12904 92
imp 12905 92
imp 12900 12906
imp 12907 92
imp 12908 92
imp 12820 12909
imp 12910 92
imp 12911 92
imp 265 12912
imp 12913 92
imp 12914 92
all 12915
imp 12916 92
imp 12917 92
all 12918
imp 12919 92
imp 2177 12920
imp 773 5020
all 12922
all 12923
imp 12924 867
imp 12925 92
imp 12926 92
imp 265 12927
imp 12928 92
imp 12929 92
all 12930
imp 12931 92
imp 12932 92
all 12933
imp 12934 92
imp 883 5020
all 12936
all 12937
* 130 1514
s 12939
+ 12940 1
= 12941 892
imp 12942 92
all 12943
imp 12944 92
+ 897 12939
= 17 12946
imp 12947 92
all 12948
imp 12949 92
imp 12950 92
imp 12945 12951
imp 12952 92
imp 12953 92
imp 12938 12954
imp 12955 92
imp 12956 92
imp 265 12957
imp 12958 92
imp 12959 92
all 12960
imp 12961 92
imp 12962 92
all 12963
imp 12964 92
imp 12935 12965
all 12966
spec 920 602 3457
spec 12967 17 12968
spec 12921 1 12969
mp 1589 12970 3457
mp 12887 3457 12971
* 848 17
= 12973 1
* 602 67
* 609 9097
= 12976 1
* 602 130
= 12976 2145
refl 12975
law 12980
subst 12979 67 130 3457 12981
subst 12977 12978 145 3457 12982
* 1 940
= 1 12976
* 1 7569
* 609 17
* 5 12987
= 12988 62
= 2145 10665
spec 69 602 3457
spec 12990 5 12991
refl 12986
law 12993
subst 12989 7569 940 12992 12994
* 848 1
* 5 2145
= 12996 12997
spec 88 602 7602
spec 12998 5 12999
* 1557 5
* 609 5
* 13002 17
= 13003 1382
spec 12990 1 12991
refl 13001
law 13006
subst 13004 1557 10623 13005 13007
= 1 13003
* 13002 1
* 609 62
= 13010 13011
* 780 5
* 13013 1
* 780 62
= 13014 13015
all 13016
spec 89 602 3457
spec 13017 1 13018
spec 13012 5 13019
subst 13009 13001 12975 13020 13007
subst 12977 13001 12888 13008 13021
subst 12977 12888 12986 13000 13022
subst 12977 12986 12984 12995 13023
subst 12985 12975 12984 13024 12981
subst 12974 12986 12984 12995 13000
subst 12974 12984 12975 13025 13026
subst 12974 12975 145 12983 13027
mp 12889 12972 13028
intro 13029
mp 12892 12893 13030
intro 13031
mp 12836 3457 13032
mp 2086 3457 3457
= 2145 0
subst 3145 130 0 3457 3892
mul0 602
law 13037
subst 13035 0 130 13036 13038
* 609 145
= 1 13040
refl 12978
law 13042
subst 13041 12978 145 3457 13043
subst 3843 12978 0 13039 13044
mp 1512 3457 13045
intro 13046
mp 1390 13034 13047
intro 13048
intro 13049
mp 12838 13033 13050
intro 13051
mp 12841 12858 13052
intro 13053
mp 12844 12853 13054
intro 13055
mp 12847 12848 13056
intro 13057
mp 12813 12814 13058
intro 13059
intro 13060
mp 1283 3457 3457
intro 13062
intro 13063
mp 2892 3457 13064
intro 13065
dne 13066
mp 1283 13061 13067
intro 13068
mp 1589 3457 3457
intro 13070
intro 13071
mp 2892 3457 13072
intro 13073
dne 13074
mp 1589 13069 13075
intro 13076
mp 2893 13077 3457
mp 12759 3457 13078
intro 13079
gen 13080
mp 2895 3457 13081
intro 13082
dne 13083
intro 13084
mp 2898 3457 3457
intro 13086
intro 13087
mp 2900 3457 13088
intro 13089
dne 13090
mp 2898 13085 13091
intro 13092
mp 2896 3457 3457
intro 13094
intro 13095
mp 2900 3457 13096
intro 13097
dne 13098
mp 2896 13093 13099
intro 13100
mp 2901 3457 3457
intro 13102
intro 13103
mp 2903 3457 13104
intro 13105
dne 13106
mp 2901 13101 13107
intro 13108
mp 1420 3457 3457
intro 13110
intro 13111
mp 2903 3457 13112
intro 13113
dne 13114
mp 1420 13109 13115
intro 13116
mp 2904 3457 3457
intro 13118
intro 13119
mp 2906 3457 13120
intro 13121
dne 13122
mp 2904 13117 13123
intro 13124
mp 1574 3457 3457
intro 13126
intro 13127
mp 2906 3457 13128
intro 13129
dne 13130
mp 1574 13125 13131
intro 13132
mp 2907 13133 3457
mp 12737 3457 13134
intro 13135
gen 13136
mp 2909 3457 13137
intro 13138
dne 13139
mp 12734 3457 13140
intro 13141
gen 13142
mp 8364 12731 13143
intro 13144
dne 13145
mp 12657 3457 13146
intro 13147
gen 13148
mp 933 3457 13149
intro 13150
dne 13151
mp 12514 3457 13152
intro 13153
mp 1485 12654 13154
intro 13155
dne 13156
mp 12514 3457 13157
intro 13158
mp 209 3457 3457
intro 13160
dne 13161
intro 13162
intro 13163
mp 12607 12641 13164
intro 13165
mp 12610 12619 13166
intro 13167
mp 12613 12618 13168
intro 13169
mp 12616 12617 13170
intro 13171
mp 12595 12596 13172
intro 13173
mp 12514 3457 13174
intro 13175
mp 210 13159 13176
intro 13177
dne 13178
mp 12514 3457 13179
intro 13180
imp 725 2600
imp 1430 13182
spec 8788 17 8789
spec 13183 54 13184
mp 1483 13185 3457
mp 1469 13186 3457
mp 8784 8785 13187
intro 13188
dne 13189
intro 13190
intro 13191
mp 12607 12641 13192
intro 13193
mp 12610 12619 13194
intro 13195
mp 12613 12618 13196
intro 13197
mp 12616 12617 13198
intro 13199
mp 12595 12596 13200
intro 13201
mp 12514 3457 13202
intro 13203
mp 12563 13181 13204
intro 13205
dne 13206
intro 13207
imp 1841 12660
spec 13209 1 3457
mp 513 13210 7766
intro 13211
gen 13212
mp 12550 13208 13213
intro 13214
gen 13215
intro 13216
gen 13217
mp 12558 12562 13218
mp 12547 12555 13219
gen 13220
mp 2667 12544 13221
intro 13222
= 2651 9484
imp 13224 92
all 13225
imp 13226 92
* 653 130
= 1143 13228
imp 13229 92
all 13230
imp 13231 92
+ 13228 1
= 13233 5
imp 13234 92
all 13235
imp 13236 92
= 1143 5
imp 13238 92
all 13239
imp 13240 92
imp 13237 13241
imp 13232 13242
s 11112
+ 13244 1
= 13245 17
imp 13246 92
all 13247
imp 13248 92
= 13245 5
imp 13250 92
all 13251
imp 13252 92
imp 126 13253
imp 13249 13254
all 13255
s 166
spec 143 13257 3457
spec 13256 3391 13258
spec 13243 73 13259
+ 164 54
+ 13261 1
= 13262 9484
imp 13263 92
all 13264
imp 13265 92
= 2651 13261
imp 13267 92
all 13268
imp 13269 92
+ 1141 54
= 1143 13271
imp 13272 92
all 13273
imp 13274 92
+ 13271 1
= 13276 5
imp 13277 92
all 13278
imp 13279 92
imp 13280 13241
imp 13275 13281
+ 166 54
spec 13256 13283 13258
spec 13282 3391 13284
= 13257 13283
= 2650 1
imp 13287 13241
spec 128 13257 3457
spec 13288 13283 13289
+ 54 7584
= 1 13261
= 13261 1
+ 7584 54
+ 1996 1
+ 1 1996
= 13295 13296
spec 15 7584 3457
spec 13297 54 13298
= 13261 8750
spec 7591 5 7592
refl 13283
law 13302
subst 13300 166 7584 13301 13303
subst 13293 13294 13291 13299 13304
subst 13292 13283 13291 13305 13303
s 7584
+ 1996 54
= 1 13308
= 13308 1
+ 7584 0
s 13311
+ 1996 0
s 13313
= 13314 211
add0 7584
law 13316
refl 13312
law 13318
subst 13315 13311 7584 13317 13319
addS 7584 0
law 13321
subst 13310 13312 13307 13320 13322
refl 13294
law 13324
subst 13309 13294 13307 13323 13325
= 2650 211
refl 13257
law 13328
subst 13327 166 7584 13301 13329
subst 13287 13307 13294 13326 13330
subst 13287 13294 13291 13299 13331
subst 13287 13291 13283 13306 13332
mp 13286 13290 13333
mp 13270 13285 13334
+ 164 17
+ 13336 1
= 13337 9484
imp 13338 92
all 13339
imp 13340 92
= 13262 13336
imp 13342 92
all 13343
imp 13344 92
+ 1141 130
= 13276 13346
imp 13347 92
all 13348
imp 13349 92
+ 13346 1
= 13351 5
imp 13352 92
all 13353
imp 13354 92
imp 13355 13280
imp 13350 13356
+ 11112 54
+ 13358 1
= 13359 17
imp 13360 92
all 13361
imp 13362 92
= 13359 5
imp 13364 92
all 13365
imp 13366 92
imp 126 13367
imp 13363 13368
all 13369
+ 166 5
spec 143 13283 3457
spec 13370 13371 13372
spec 13357 3391 13373
= 165 164
imp 13375 92
all 13376
imp 13377 92
+ 1141 1
= 13379 1141
imp 13380 92
all 13381
imp 13382 92
+ 1141 5
= 13276 13384
imp 13385 92
all 13386
imp 13387 92
imp 335 13388
imp 13383 13389
+ 11112 1
= 13391 11112
imp 13392 92
all 13393
imp 13394 92
+ 11112 17
+ 13396 1
+ 11112 5
= 13397 13398
imp 13399 92
all 13400
imp 13401 92
imp 126 13402
imp 13395 13403
all 13404
+ 11115 1
= 13406 130
imp 13407 92
all 13408
imp 13409 92
+ 11115 17
+ 13411 1
= 13412 153
imp 13413 92
all 13414
imp 13415 92
imp 126 13416
imp 13410 13417
all 13418
all 13419
spec 162 166 3457
spec 13420 166 13421
spec 13405 54 13422
spec 13390 5 13423
spec 110 166 3457
mp 13378 13424 13425
mp 331 13426 3457
mp 13345 13374 13427
= 13371 3391
= 13336 1
imp 13430 13355
spec 128 13371 3457
spec 13431 3391 13432
+ 5 7584
= 1 9484
= 9484 1
+ 54 130
* 13437 5
* 10716 17
= 13439 1
+ 251 166
+ 5858 164
= 13442 1
+ 5 166
+ 17 164
= 13445 25
refl 13444
law 13447
subst 13446 166 7584 13301 13448
+ 1 164
= 13442 13450
refl 13441
law 13452
subst 13451 251 5 5843 13453
subst 13443 13444 13434 13449 13454
* 10716 1
+ 58 1431
= 13456 13457
spec 8716 130 8717
spec 13458 5 13459
subst 13440 13441 13434 13455 13460
= 9484 1382
= 651 1
spec 7529 54 7530
= 1 10746
= 10746 1
= 10752 211
add0 130
law 13468
refl 11551
law 13470
subst 13467 11550 130 13469 13471
addS 130 0
law 13473
subst 13466 11551 389 13472 13474
refl 11545
law 13476
subst 13465 11545 389 13475 13477
subst 13463 11545 13437 13464 13478
refl 3391
law 13480
subst 13462 389 13437 13479 13481
subst 13436 13438 13434 13461 13482
subst 13435 3391 13434 13483 13481
+ 7584 5
spec 13297 5 13298
= 13336 42
refl 13371
law 13488
subst 13487 166 7584 13301 13489
subst 13430 13485 13434 13486 13490
subst 13430 13434 3391 13484 13491
mp 13429 13433 13492
mp 13341 13428 13493
mp 13266 13335 13494
mp 13227 13260 13495
= 3390 145
imp 13497 92
all 13498
imp 13499 92
= 13233 1779
imp 13501 92
all 13502
imp 13503 92
imp 139 13504
imp 13500 13505
= 3622 285
imp 13507 92
all 13508
imp 13509 92
= 8954 1747
imp 13511 92
all 13512
imp 13513 92
imp 126 13514
imp 13510 13515
all 13516
= 3659 130
imp 13518 92
all 13519
imp 13520 92
* 1299 17
+ 13522 1
= 13523 166
imp 13524 92
all 13525
imp 13526 92
imp 126 13527
imp 13521 13528
all 13529
all 13530
spec 175 389 3457
spec 13531 17 13532
spec 13517 5 13533
spec 13506 1 13534
mp 2649 13535 3457
mp 126 13536 3457
mp 9489 13496 13537
intro 13538
intro 13539
intro 13540
gen 13541
gen 13542
gen 13543
gen 13544
mp 2662 13223 13545
intro 13546
intro 8832
intro 13548
mp 2421 3457 13549
intro 13550
dne 13551
mp 2416 9715 13552
mp 9714 13553 7738
intro 13554
mp 3041 9737 13555
intro 13556
mp 2638 3457 13557
spec 95 5 3457
subst 934 5 1 3457 13559
intro 13560
mp 2014 13558 13561
intro 13562
intro 13563
intro 13564
gen 13565
gen 13566
mp 2645 13547 13567
intro 13568
imp 11810 983
spec 2622 5 3457
mp 2416 13571 13552
spec 13570 1 13572
mp 2631 3457 3457
intro 13574
intro 13575
mp 2632 3457 13576
intro 13577
dne 13578
mp 2422 13579 3457
mp 2619 13573 13580
intro 13581
gen 13582
intro 13583
gen 13584
mp 2637 13569 13585
intro 13586
imp 7890 13570
imp 2554 983
imp 7914 13589
all 13590
imp 1216 1085
imp 13592 92
imp 13593 92
imp 265 13594
imp 13595 92
imp 13596 92
all 13597
imp 13598 92
imp 13599 92
all 13600
imp 13601 92
imp 2910 1625
imp 13602 13603
all 13604
all 13605
imp 1483 13606
spec 2560 5 3457
spec 13607 54 13608
mp 2416 13609 3457
spec 13591 5 13610
spec 13588 1 13611
mp 7976 13612 7985
mp 2619 13613 3457
intro 13614
gen 13615
intro 13616
gen 13617
mp 2623 13587 13618
intro 13619
imp 7965 2584
imp 13621 92
imp 13622 92
imp 265 13623
imp 13624 92
imp 13625 92
all 13626
imp 13627 92
imp 13628 92
all 13629
imp 13630 92
s 7634
+ 13632 1
= 13633 2570
imp 13634 92
all 13635
imp 13636 92
+ 2575 7634
= 17 13638
imp 13639 92
all 13640
imp 13641 92
imp 13642 92
imp 13637 13643
imp 13644 92
imp 13645 92
imp 7965 13646
imp 13647 92
imp 13648 92
imp 265 13649
imp 13650 92
imp 13651 92
all 13652
imp 13653 92
imp 13654 92
all 13655
imp 13656 92
imp 982 13657
spec 920 1 3457
spec 919 0 13659
spec 13658 54 13660
spec 320 1 3457
mp 320 13661 13662
subst 13631 58 1 9643 13663
gen 13664
mp 2596 13620 13665
intro 13666
imp 3282 1662
= 55 17
imp 13669 92
imp 2777 13670
imp 13671 92
imp 13672 92
all 13673
imp 13674 92
imp 4358 92
imp 2280 13676
imp 1430 13677
imp 13678 92
imp 13675 13679
imp 13680 92
imp 13681 92
imp 4026 13682
imp 13683 92
imp 13684 92
imp 2766 13685
imp 13686 92
imp 1236 1353
imp 1326 1421
imp 13689 92
imp 13690 92
all 13691
imp 13692 92
imp 13693 2543
imp 13694 92
imp 13695 92
imp 13688 13696
imp 13697 92
imp 13698 92
imp 5398 13699
imp 13700 92
imp 2355 3145
all 13702
imp 13701 13703
imp 8138 1625
all 13705
imp 3279 13706
all 13707
imp 5111 1591
imp 13709 92
imp 13710 92
all 13711
imp 13712 92
imp 1556 5126
imp 5120 13714
imp 13715 92
imp 13713 13716
imp 13717 92
imp 13718 92
imp 1575 13719
imp 13720 92
imp 13721 92
imp 5080 13722
imp 13723 92
imp 13724 92
all 13725
imp 13726 92
imp 13727 1625
all 13728
imp 8037 13729
all 13730
all 13731
spec 1631 130 3457
spec 13732 5 13733
spec 13708 17 13734
spec 13704 54 13735
imp 209 1353
imp 1326 2508
imp 13738 92
imp 13739 92
all 13740
imp 13741 92
= 1286 54
imp 13743 92
all 13744
imp 13745 92
imp 13746 92
imp 210 13747
imp 1251 13748
imp 13749 92
imp 13742 13750
imp 13751 92
imp 13752 92
imp 13737 13753
imp 13754 92
imp 13755 92
imp 5398 13756
imp 13757 92
imp 2777 13758
imp 1251 13759
imp 773 1268
all 13761
all 13762
imp 13763 867
imp 13764 92
imp 13765 92
imp 265 13766
imp 13767 92
imp 13768 92
all 13769
imp 13770 92
imp 13771 92
all 13772
imp 13773 92
imp 1589 2508
imp 13775 92
imp 13776 92
all 13777
imp 13778 92
= 1557 54
imp 13780 92
all 13781
imp 13782 92
imp 13783 92
imp 210 13784
imp 1555 13785
imp 13786 92
imp 13779 13787
imp 13788 92
imp 13789 92
imp 2506 13790
imp 13791 92
imp 13792 92
imp 1574 13793
imp 13794 92
imp 13774 13795
imp 1555 13796
all 13797
spec 2533 130 3457
spec 13798 17 13799
spec 13760 5 13800
mp 1430 13801 3457
mp 1096 13802 3457
mp 13687 13736 13803
spec 13668 1 13804
mp 2554 13805 3457
intro 13806
intro 13807
gen 13808
gen 13809
intro 13810
gen 13811
gen 13812
mp 2561 13667 13813
intro 13814
mp 1470 3457 13191
mp 583 4174 9111
spec 4173 5 13817
spec 4171 1 13818
mp 878 13819 3457
mp 335 4170 13820
mp 3940 13821 4201
intro 13822
mp 209 13823 3457
intro 13824
dne 13825
intro 13826
mp 2506 3457 13827
imp 56 92
imp 878 13829
imp 13830 92
spec 2511 1 3457
mp 878 3457 3457
mp 56 13833 9948
intro 13834
mp 13831 13832 13835
intro 13836
mp 2513 3457 13837
= 54 17
spec 8445 17 8446
mp 1483 13840 3457
subst 1662 17 54 3457 3992
mp 13839 13841 13842
intro 13843
spec 2455 17 3457
mp 2517 13845 3457
mp 9706 13844 13846
intro 13847
intro 13848
intro 13849
mp 2520 13838 13850
intro 13851
mp 2523 13828 13852
intro 13853
mp 2526 13816 13854
intro 13855
intro 13856
intro 13857
gen 13858
gen 13859
gen 13860
mp 2534 13815 13861
intro 13862
imp 1010 335
all 13864
imp 2502 13865
all 13866
imp 982 335
all 13868
ind 2502
imp 4310 983
spec 985 5 3457
spec 13871 1 13872
mp 982 13873 3457
subst 2624 1 54 13874 4021
spec 110 54 3457
subst 335 54 1 13875 13876
intro 13877
gen 13878
mp 13869 13870 13879
imp 10471 1030
all 13881
all 13882
imp 13883 11721
imp 13884 92
imp 13885 92
imp 265 13886
imp 13887 92
imp 13888 92
all 13889
imp 13890 92
imp 13891 92
all 13892
imp 13893 92
= 5 7590
imp 13895 92
imp 2777 13896
imp 13897 92
imp 13898 92
all 13899
imp 13900 92
imp 13894 13901
imp 883 1118
all 13903
all 13904
imp 13905 999
imp 13906 92
imp 13907 92
imp 265 13908
imp 13909 92
imp 13910 92
all 13911
imp 13912 92
imp 13913 92
all 13914
imp 13915 92
* 1 285
= 5 13917
imp 13918 92
imp 1282 13919
imp 13920 92
imp 13921 92
all 13922
imp 13923 92
imp 13916 13924
all 13925
spec 1071 17 3457
spec 13926 5 13927
spec 13902 1 13928
mp 1010 13929 3457
mp 1062 3457 3457
intro 13931
intro 13932
mp 1064 3457 13933
intro 13934
dne 13935
subst 1625 5 1061 13936 4860
spec 342 1 3457
spec 341 130 13938
imp 2777 335
spec 13940 1 3457
mp 1060 3457 3457
intro 13942
intro 13943
mp 1064 3457 13944
intro 13945
dne 13946
mp 1060 13941 13947
mp 335 13939 13948
mp 450 13949 3457
subst 335 1061 5 13937 13950
mp 331 3457 13951
intro 13952
gen 13953
mp 1067 13930 13954
intro 13955
dne 13956
intro 13957
gen 13958
intro 13959
gen 13960
mp 13867 13880 13961
intro 13962
gen 13963
mp 2505 13863 13964
intro 13965
= 2243 0
imp 13967 1512
* 609 602
= 67 13969
imp 13970 92
imp 5235 13971
imp 13972 92
imp 13973 92
all 13974
imp 13975 92
imp 13967 92
imp 13977 5049
imp 5043 13978
imp 13979 92
imp 13976 13980
imp 13981 92
imp 13982 92
imp 13968 13983
imp 13984 92
imp 13985 92
imp 5200 13986
imp 13987 92
imp 13988 92
all 13989
imp 13990 92
imp 2097 13991
imp 13992 5258
imp 13993 92
imp 3304 1353
imp 7116 3307
imp 13996 92
imp 13997 92
all 13998
imp 13999 92
imp 14000 5243
imp 14001 92
imp 14002 92
imp 13995 14003
imp 14004 92
imp 14005 92
imp 7100 14006
imp 14007 92
imp 14008 92
all 14009
imp 14010 92
imp 2097 14011
imp 14012 7142
imp 14013 92
imp 2097 8138
imp 14015 6311
imp 14016 92
= 130 25
imp 14017 14018
imp 14014 14019
imp 13994 14020
imp 5079 2098
= 13969 0
imp 14023 2098
imp 10830 7038
imp 14025 92
imp 14026 92
imp 265 14027
imp 14028 92
imp 14029 92
all 14030
imp 14031 92
imp 14032 92
all 14033
imp 14034 92
= 67 7301
imp 14036 92
imp 14035 14037
imp 14038 92
imp 14039 92
all 14040
imp 14041 92
imp 14023 92
imp 14043 5126
imp 5120 14044
imp 14045 92
imp 14042 14046
imp 14047 92
imp 14048 92
imp 14024 14049
imp 14050 92
imp 14051 92
imp 14022 14052
imp 14053 92
imp 14054 92
all 14055
imp 14056 92
imp 5273 14057
imp 5309 1512
imp 14059 92
imp 14058 14060
imp 14061 92
imp 5273 12756
imp 14063 6407
imp 14064 92
imp 14065 11030
imp 5313 14066
imp 14062 14067
all 14068
= 7301 0
imp 14070 1353
= 67 7071
imp 14072 92
imp 6463 14073
imp 14074 92
imp 14075 92
all 14076
imp 14077 92
imp 14070 92
imp 14079 6482
imp 6475 14080
imp 14081 92
imp 14078 14082
imp 14083 92
imp 14084 92
imp 14071 14085
imp 14086 92
imp 14087 92
imp 6430 14088
imp 14089 92
imp 14090 92
all 14091
imp 14092 92
imp 6424 14093
imp 14094 6500
imp 14095 92
imp 6519 3809
imp 14097 92
imp 14098 92
all 14099
imp 14100 92
imp 14101 12235
imp 14102 92
imp 14103 92
imp 4415 14104
imp 14105 92
imp 14106 92
imp 6503 14107
imp 14108 92
imp 14109 92
all 14110
imp 14111 92
imp 6424 14112
imp 14113 6544
imp 14114 92
imp 6561 3486
imp 14116 92
imp 14117 92
all 14118
imp 14119 92
imp 3492 6482
imp 6475 14121
imp 14122 92
imp 14120 14123
imp 14124 92
imp 14125 92
imp 3484 14126
imp 14127 92
imp 14128 92
imp 6547 14129
imp 14130 92
imp 14131 92
all 14132
imp 14133 92
imp 6424 14134
imp 14135 6583
imp 14136 92
imp 14137 2356
imp 14115 14138
imp 14096 14139
all 14140
all 14141
* 813 145
= 14143 0
imp 14144 1353
* 1252 285
= 67 14146
imp 14147 92
imp 6641 14148
imp 14149 92
imp 14150 92
all 14151
imp 14152 92
imp 14144 92
imp 14154 6660
imp 6653 14155
imp 14156 92
imp 14153 14157
imp 14158 92
imp 14159 92
imp 14145 14160
imp 14161 92
imp 14162 92
imp 6607 14163
imp 14164 92
imp 14165 92
all 14166
imp 14167 92
imp 6601 14168
imp 14169 6678
imp 14170 92
imp 6697 3851
imp 14172 92
imp 14173 92
all 14174
imp 14175 92
imp 3857 6660
imp 6653 14177
imp 14178 92
imp 14176 14179
imp 14180 92
imp 14181 92
imp 5770 14182
imp 14183 92
imp 14184 92
imp 6681 14185
imp 14186 92
imp 14187 92
all 14188
imp 14189 92
imp 6601 14190
imp 14191 6722
imp 14192 92
imp 14193 6764
imp 14171 14194
all 14195
all 14196
all 14197
imp 210 14198
imp 2099 14199
spec 6941 145 6942
spec 14200 130 14201
mp 1556 14202 3457
mp 1390 14203 3457
spec 14142 17 14204
spec 14069 5 14205
spec 14021 1 14206
mp 2385 14207 3457
mp 2390 14208 3457
mp 2395 14209 3457
mp 2356 3457 14210
intro 14211
= 1 18
= 13 0
imp 2464 1236
imp 2177 2467
imp 14216 92
imp 14217 92
all 14218
imp 14219 92
imp 2473 2187
imp 2086 14221
imp 14222 92
imp 14220 14223
imp 14224 92
imp 14225 92
imp 14215 14226
imp 14227 92
imp 14228 92
imp 2162 14229
imp 14230 92
imp 14231 92
all 14232
imp 14233 92
imp 2379 14234
imp 14235 2388
imp 14236 92
imp 5034 2467
imp 14238 92
imp 14239 92
all 14240
imp 14241 92
imp 2473 5049
imp 5043 14243
imp 14244 92
imp 14242 14245
imp 14246 92
imp 14247 92
imp 2465 14248
imp 14249 92
imp 14250 92
imp 5003 14251
imp 14252 92
imp 14253 92
all 14254
imp 14255 92
imp 2097 14256
imp 14257 6311
imp 14258 92
imp 14259 209
spec 2495 285 3457
spec 14260 5 14261
= 1286 285
imp 14263 92
all 14264
imp 14265 92
imp 458 983
imp 1981 14267
spec 14268 145 3457
spec 95 145 3457
mp 14266 14269 14270
spec 105 145 3457
subst 1600 0 130 13036 14272
mp 5171 14271 14273
subst 7336 145 54 14274 3457
mp 14237 14262 14275
subst 1625 5 0 14276 4860
= 2 0
imp 5034 1474
imp 14279 92
imp 14280 92
all 14281
imp 14282 92
imp 1484 5049
imp 5043 14284
imp 14285 92
imp 14283 14286
imp 14287 92
imp 14288 92
imp 1472 14289
imp 14290 92
imp 14291 92
imp 5003 14292
imp 14293 92
imp 14294 92
all 14295
imp 14296 92
imp 2097 14297
imp 14298 6311
imp 14299 92
imp 14300 209
spec 2430 285 3457
spec 14301 1 14302
subst 7008 130 0 3457 3457
mp 11499 14303 14304
subst 2624 1 0 14305 4021
subst 14278 0 1 14306 10098
subst 14214 0 5 14277 14307
refl 8
law 14309
subst 14213 8 0 14308 14310
imp 1471 1353
imp 2137 1474
imp 14313 92
imp 14314 92
all 14315
imp 14316 92
imp 14317 11485
imp 14318 92
imp 14319 92
imp 14312 14320
imp 14321 92
imp 14322 92
imp 2105 14323
imp 14324 92
imp 14325 92
all 14326
imp 14327 92
imp 2379 14328
imp 14329 2383
imp 14330 92
spec 14301 17 14302
imp 5235 4028
imp 14333 92
imp 14334 92
all 14335
imp 14336 92
imp 14337 6994
imp 14338 92
imp 14339 92
imp 11390 14340
imp 14341 92
imp 14342 92
imp 5200 14343
imp 14344 92
imp 14345 92
all 14346
imp 14347 92
imp 2097 14348
imp 14349 5258
imp 14350 92
= 1286 0
mul0 145
law 14353
subst 14352 0 130 13036 14354
subst 14351 1873 0 14355 3457
mp 14331 14332 14356
subst 3379 0 8 14311 14357
mp 2356 3457 14358
intro 14359
mp 1390 14212 14360
intro 14361
dne 14362
mp 2356 3457 14363
intro 14364
imp 1471 1236
imp 2177 1474
imp 14367 92
imp 14368 92
all 14369
imp 14370 92
imp 14371 11485
imp 14372 92
imp 14373 92
imp 14366 14374
imp 14375 92
imp 14376 92
imp 2162 14377
imp 14378 92
imp 14379 92
all 14380
imp 14381 92
imp 2379 14382
imp 14383 2388
imp 14384 92
spec 14301 5 14302
subst 7336 145 0 3457 3457
mp 14385 14386 14387
subst 1625 5 0 14388 4860
imp 2339 2467
imp 14390 92
imp 14391 92
all 14392
imp 14393 92
imp 14394 14223
imp 14395 92
imp 14396 92
imp 2465 14397
imp 14398 92
imp 14399 92
imp 2325 14400
imp 14401 92
imp 14402 92
all 14403
imp 14404 92
imp 2379 14405
imp 14406 2393
imp 14407 92
spec 14260 1 14261
= 1431 145
imp 14410 92
all 14411
imp 14412 92
= 1431 285
imp 14414 92
all 14415
imp 14416 92
spec 14268 130 3457
refl 145
law 14419
subst 2885 145 0 3457 14420
spec 105 130 3457
subst 1290 0 145 14421 14422
mp 14417 14418 14423
spec 95 130 3457
mp 14413 14424 14425
subst 7008 130 54 14426 3457
mp 14408 14409 14427
subst 2624 1 0 14428 4021
subst 14278 0 1 14429 10098
subst 14214 0 5 14389 14430
subst 14213 8 0 14431 14310
= 7590 0
spec 52 130 3457
subst 14433 0 145 14421 14434
subst 14351 1873 0 14435 3457
mp 14331 14332 14436
subst 3379 0 8 14432 14437
mp 2356 3457 14438
intro 14439
mp 1556 14365 14440
intro 14441
dne 14442
intro 14443
intro 14444
intro 14445
gen 14446
gen 14447
gen 14448
intro 14449
gen 14450
gen 14451
gen 14452
mp 2500 13966 14453
intro 14454
mp 2492 3457 12385
intro 14456
dne 14457
mp 2424 14458 3457
mp 209 3457 14459
intro 14460
imp 4401 209
spec 2489 5 3457
spec 14462 1 14463
mp 2491 3457 3457
intro 14465
intro 14466
mp 2492 3457 14467
intro 14468
dne 14469
mp 2422 14470 3457
mp 2487 14464 14471
mp 209 3457 14472
intro 14473
mp 2424 14461 14474
intro 14475
dne 14476
intro 14477
gen 14478
gen 14479
mp 2496 14455 14480
intro 14481
imp 8587 92
imp 2027 92
spec 2439 1 3457
spec 2438 54 14485
spec 128 1 3457
spec 127 54 14487
spec 2455 1 3457
mp 2027 14489 3457
mp 983 14488 14490
mp 8587 3457 14491
intro 14492
mp 14484 14486 14493
mp 2489 3457 14494
intro 14495
spec 2462 1 3457
spec 2461 54 14497
mp 8587 14498 3457
mp 2489 3457 14499
intro 14500
mp 14483 14496 14501
intro 14502
dne 14503
gen 14504
mp 2490 14482 14505
intro 14506
imp 2740 1352
imp 1612 1574
all 14509
imp 8037 2325
all 14511
all 14512
spec 1504 130 3457
spec 14513 17 14514
spec 14510 5 14515
spec 14508 1 14516
mp 1447 14517 3457
mp 1417 14518 3457
mp 1418 3457 14519
intro 14520
gen 14521
mp 2434 3457 14522
intro 14523
dne 14524
intro 14525
gen 14526
intro 14527
gen 14528
gen 14529
mp 2463 14507 14530
intro 14531
spec 2453 1 3457
spec 2452 54 14533
mp 2027 14534 3457
mp 100 14535 7739
intro 14536
gen 14537
mp 2456 14532 14538
intro 14539
imp 370 1888
imp 139 14541
spec 232 5 3457
spec 14542 1 14543
imp 210 139
imp 934 14545
spec 2443 5 3457
spec 14546 1 14547
mp 930 14548 3457
mp 210 14549 3457
mp 126 14544 14550
mp 2280 10156 3457
mp 222 14551 14552
mp 122 3457 14553
intro 14554
subst 122 0 5 10142 3457
intro 14556
= 51 17
imp 14558 92
all 14559
imp 14560 92
spec 2449 5 3457
subst 506 1 0 3457 3457
mp 14561 14562 14563
mp 1418 14557 14564
subst 2624 1 5 14565 4021
mp 122 3457 14566
intro 14567
mp 210 14555 14568
intro 14569
dne 14570
mp 122 3457 14571
intro 14572
subst 1888 0 1 4201 3457
intro 14574
mp 209 14575 10210
mp 122 3457 14576
intro 14577
mp 2280 14573 14578
intro 14579
dne 14580
intro 14581
intro 14582
gen 14583
gen 14584
mp 2454 14540 14585
intro 14586
spec 52 1 3457
* 0 5
= 1 14589
refl 51
law 14591
subst 14590 51 5 3457 14592
subst 1888 51 0 14588 14593
mp 1418 3457 14594
intro 14595
gen 14596
mp 2447 3457 14597
intro 14598
dne 14599
intro 14600
gen 14601
mp 2450 14587 14602
intro 14603
+ 166 1
= 14605 17
imp 14606 92
all 14607
imp 14608 92
= 131 166
imp 14610 92
all 14611
imp 14612 92
= 146 164
imp 14614 92
all 14615
imp 14616 92
= 165 5
imp 14618 92
all 14619
imp 14620 92
imp 14621 725
imp 14617 14622
= 1347 17
imp 14624 92
all 14625
imp 14626 92
imp 126 8082
imp 14627 14628
all 14629
spec 143 17 3457
spec 14630 73 14631
spec 14623 5 14632
= 146 1779
imp 14634 92
all 14635
imp 14636 92
imp 335 14637
spec 365 17 3457
spec 14638 1 14639
mp 335 14640 8433
mp 14613 14633 14641
imp 5917 14621
spec 128 73 3457
spec 14643 5 14644
mp 927 14645 3457
mp 14609 14642 14646
intro 14647
subst 5923 73 5 3457 5920
subst 1888 73 0 5922 14649
mp 1418 3457 14650
intro 14651
mp 210 14648 14652
mp 135 3457 14653
intro 14654
gen 14655
mp 929 3457 14656
intro 14657
dne 14658
intro 14659
intro 14660
gen 14661
gen 14662
mp 2444 14604 14663
intro 14664
= 1061 130
imp 14666 92
imp 12576 14667
imp 14668 92
imp 14669 92
all 14670
imp 14671 92
imp 1805 92
imp 1237 14673
imp 1430 14674
imp 14675 92
imp 14672 14676
imp 14677 92
imp 14678 92
imp 12449 14679
imp 14680 92
imp 14681 92
imp 12564 14682
imp 14683 92
imp 1351 1471
imp 1353 1471
imp 10610 2670
imp 14687 92
imp 14688 92
all 14689
imp 14690 92
imp 14691 2732
imp 14692 92
imp 14693 92
imp 14686 14694
imp 14695 92
imp 14696 92
imp 14685 14697
imp 14698 92
imp 14699 1236
imp 1406 14700
imp 2339 2305
imp 14702 92
imp 14703 92
all 14704
imp 14705 92
imp 14706 2313
imp 14707 92
imp 14708 92
imp 3341 14709
imp 14710 92
imp 14711 92
imp 2325 14712
imp 14713 92
imp 14714 4141
imp 12087 14715
all 14716
all 14717
= 1061 609
imp 14719 92
imp 7116 14720
imp 14721 92
imp 14722 92
all 14723
imp 14724 92
= 5044 130
imp 14726 92
all 14727
imp 14728 92
imp 14729 92
imp 3313 14730
imp 5043 14731
imp 14732 92
imp 14725 14733
imp 14734 92
imp 14735 92
imp 13995 14736
imp 14737 92
imp 14738 92
imp 7100 14739
imp 14740 92
imp 12142 1613
imp 14741 14742
all 14743
all 14744
all 14745
imp 6334 1546
imp 14747 92
imp 14748 92
all 14749
imp 14750 92
imp 1556 12174
imp 5120 14752
imp 14753 92
imp 14751 14754
imp 14755 92
imp 14756 92
imp 1513 14757
imp 14758 92
imp 14759 92
imp 6318 14760
imp 14761 92
imp 13724 1613
imp 14762 14763
all 14764
all 14765
all 14766
all 14767
spec 1620 130 3457
spec 14768 17 14769
spec 14746 5 14770
spec 14718 1 14771
spec 1616 0 14772
spec 14701 17 14773
mp 1447 14774 3457
mp 12564 3457 12478
mp 12449 3457 12478
imp 4313 309
imp 14778 92
imp 14779 92
imp 265 14780
imp 14781 92
imp 14782 92
all 14783
imp 14784 92
imp 14785 92
all 14786
imp 14787 92
= 5858 17
imp 14789 92
imp 14788 14790
imp 14791 92
spec 14670 54 3457
spec 320 130 3457
mp 14788 3457 14794
spec 59 17 3457
mp 14789 14795 14796
intro 14797
mp 14792 14793 14798
intro 14799
mp 14672 3457 14800
mp 14675 14801 12642
intro 14802
mp 14678 14777 14803
intro 14804
mp 14681 14776 14805
intro 14806
mp 14684 14775 14807
mp 1418 3457 14808
intro 14809
gen 14810
mp 2434 3457 14811
intro 14812
dne 14813
intro 14814
gen 14815
intro 14816
gen 14817
gen 14818
mp 2440 14665 14819
intro 14820
mp 2427 3457 12385
intro 14822
dne 14823
mp 2424 14824 3457
mp 209 3457 14825
intro 14826
imp 3935 209
spec 2411 5 3457
spec 14828 1 14829
mp 2423 3457 3457
intro 14831
intro 14832
mp 2427 3457 14833
intro 14834
dne 14835
mp 2422 14836 3457
mp 2409 14830 14837
mp 209 3457 14838
intro 14839
mp 2424 14827 14840
intro 14841
dne 14842
intro 14843
gen 14844
gen 14845
mp 2431 14821 14846
intro 14847
imp 2777 1474
imp 14849 92
imp 14850 92
all 14851
imp 14852 92
imp 14853 3924
imp 14854 92
imp 14855 92
imp 14366 14856
imp 14857 92
imp 14858 92
imp 2766 14859
imp 14860 92
imp 14861 1236
imp 4009 1418
all 14863
spec 1499 17 3457
spec 14864 5 14865
spec 14862 1 14866
mp 1496 14867 3457
mp 1418 3457 14868
intro 14869
gen 14870
mp 2408 3457 14871
intro 14872
dne 14873
intro 14874
gen 14875
gen 14876
mp 2412 14848 14877
intro 14878
mp 2387 3457 3457
intro 14880
intro 14881
mp 2389 3457 14882
intro 14883
dne 14884
mp 2381 14885 3457
subst 1625 5 0 14886 4860
mp 2392 3457 3457
intro 14888
intro 14889
mp 2394 3457 14890
intro 14891
dne 14892
mp 2381 14893 3457
subst 2624 1 0 14894 4021
subst 14278 0 1 14895 10098
subst 14214 0 5 14887 14896
subst 14213 8 0 14897 14310
mp 2382 3457 3457
intro 14899
intro 14900
mp 2384 3457 14901
intro 14902
dne 14903
mp 2381 14904 3457
subst 3379 0 8 14898 14905
mp 2356 3457 14906
intro 14907
imp 8138 14018
imp 14011 14909
imp 13991 14910
imp 12756 11030
imp 5307 14912
imp 14057 14913
all 14914
imp 14134 2356
imp 14112 14916
imp 14093 14917
all 14918
all 14919
imp 6758 2356
imp 14190 14921
imp 14168 14922
all 14923
all 14924
all 14925
imp 210 14926
imp 2099 14927
imp 2097 14928
imp 6927 2356
imp 6888 14930
imp 6848 14931
all 14932
all 14933
all 14934
imp 210 14935
imp 2280 14936
imp 5273 14937
all 14938
spec 2367 285 3457
spec 14939 145 14940
spec 14929 130 14941
mp 2379 14942 3457
mp 1556 14943 3457
mp 1390 14944 3457
spec 14920 17 14945
spec 14915 5 14946
spec 14911 1 14947
mp 2380 3457 3457
intro 14949
intro 14950
mp 2384 3457 14951
intro 14952
dne 14953
mp 2379 14954 3457
mp 2302 14948 14955
mp 2386 3457 3457
intro 14957
intro 14958
mp 2389 3457 14959
intro 14960
dne 14961
mp 2379 14962 3457
mp 2324 14956 14963
mp 2391 3457 3457
intro 14965
intro 14966
mp 2394 3457 14967
intro 14968
dne 14969
mp 2379 14970 3457
mp 2355 14964 14971
mp 2356 3457 14972
intro 14973
mp 2381 14908 14974
intro 14975
dne 14976
intro 14977
intro 14978
intro 14979
gen 14980
gen 14981
gen 14982
intro 14983
intro 14984
gen 14985
gen 14986
gen 14987
mp 2406 14879 14988
intro 14989
= 130 18
= 145 2199
imp 14070 1418
imp 6561 14073
imp 14994 92
imp 14995 92
all 14996
imp 14997 92
imp 14998 14082
imp 14999 92
imp 15000 92
imp 14993 15001
imp 15002 92
imp 15003 92
imp 6547 15004
imp 15005 92
imp 15006 92
all 15007
imp 15008 92
imp 15009 7527
imp 5002 2200
imp 13967 2200
imp 2209 5020
all 15013
all 15014
imp 15015 2230
imp 15016 92
imp 15017 92
imp 265 15018
imp 15019 92
imp 15020 92
all 15021
imp 15022 92
imp 15023 92
all 15024
imp 15025 92
= 2242 13969
imp 15027 92
imp 15026 15028
imp 15029 92
imp 15030 92
all 15031
imp 15032 92
= 5044 72
imp 15034 92
all 15035
imp 15036 92
imp 15037 92
imp 13977 15038
imp 5043 15039
imp 15040 92
imp 15033 15041
imp 15042 92
imp 15043 92
imp 15012 15044
imp 15045 92
imp 15046 92
imp 15011 15047
imp 15048 92
= 6023 0
imp 5079 15050
imp 14023 15050
+ 1252 813
= 187 15053
imp 15054 92
all 15055
imp 15056 92
imp 15057 5097
all 15058
all 15059
+ 780 609
s 15061
* 15062 5
s 15063
= 755 15064
imp 15065 92
all 15066
imp 15067 92
* 1 15064
+ 15069 130
= 17 15070
imp 15071 92
all 15072
imp 15073 92
imp 15074 92
imp 15068 15075
imp 15076 92
imp 15077 92
imp 15060 15078
imp 15079 92
imp 15080 92
imp 265 15081
imp 15082 92
imp 15083 92
all 15084
imp 15085 92
imp 15086 92
all 15087
imp 15088 92
imp 15089 14037
imp 15090 92
imp 15091 92
all 15092
imp 15093 92
imp 15094 14046
imp 15095 92
imp 15096 92
imp 15052 15097
imp 15098 92
imp 15099 92
imp 15051 15100
imp 15101 92
imp 7072 1418
imp 6739 7076
imp 15104 92
imp 15105 92
all 15106
imp 15107 92
imp 7082 6660
imp 6653 15109
imp 15110 92
imp 15108 15111
imp 15112 92
imp 15113 92
imp 15103 15114
imp 15115 92
imp 15116 92
imp 6725 15117
imp 15118 92
imp 15119 92
all 15120
imp 15121 92
+ 285 145
= 1 15123
imp 15122 15124
all 15125
imp 15102 15126
imp 7101 1418
imp 6908 7119
imp 15129 92
imp 15130 92
all 15131
imp 15132 92
imp 7125 6834
imp 6828 15134
imp 15135 92
imp 15133 15136
imp 15137 92
imp 15138 92
imp 15128 15139
imp 15140 92
imp 15141 92
imp 6894 15142
imp 15143 92
imp 15144 92
all 15145
imp 15146 92
imp 15147 1625
all 15148
imp 15006 15149
all 15150
imp 6739 1421
imp 15152 92
imp 15153 92
all 15154
imp 15155 92
imp 1237 6660
imp 6653 15157
imp 15158 92
imp 15156 15159
imp 15160 92
imp 15161 92
imp 1420 15162
imp 15163 92
imp 15164 92
imp 6725 15165
imp 15166 92
imp 11325 1625
all 15168
imp 15167 15169
all 15170
all 15171
spec 1631 609 3457
spec 15172 2243 15173
spec 15151 2199 15174
spec 15127 62 15175
imp 7116 5433
imp 15177 92
imp 15178 92
all 15179
imp 15180 92
imp 3313 5504
imp 5043 15182
imp 15183 92
imp 15181 15184
imp 15185 92
imp 15186 92
imp 13995 15187
imp 15188 92
imp 15189 92
imp 7100 15190
imp 15191 92
imp 7187 12164
imp 15193 92
imp 15194 92
all 15195
imp 15196 92
imp 15197 12177
imp 15198 92
imp 15199 92
imp 6149 15200
imp 15201 92
imp 15202 92
imp 7171 15203
imp 15204 92
imp 6334 3307
imp 15206 92
imp 15207 92
all 15208
imp 15209 92
imp 15210 12745
imp 15211 92
imp 15212 92
imp 13995 15213
imp 15214 92
imp 15215 92
imp 6318 15216
imp 15217 92
* 1 166
= 15219 7301
imp 15220 92
imp 15089 15221
imp 15222 92
imp 15223 92
all 15224
imp 15225 92
= 5121 166
imp 15227 92
all 15228
imp 15229 92
imp 15230 92
imp 14043 15231
imp 5120 15232
imp 15233 92
imp 15226 15234
imp 15235 92
imp 15236 92
imp 15052 15237
imp 15238 92
imp 15239 92
imp 15051 15240
imp 15241 92
imp 15218 15242
imp 15205 15243
imp 3313 15244
imp 3492 15245
imp 6424 15246
= 1382 813
imp 15248 92
imp 10979 15249
imp 15250 92
imp 15251 92
all 15252
imp 15253 92
= 6477 17
imp 15255 92
all 15256
imp 15257 92
imp 15258 92
imp 3815 15259
imp 6475 15260
imp 15261 92
imp 15254 15262
imp 15263 92
imp 15264 92
imp 7014 15265
imp 15266 92
imp 15267 92
imp 10963 15268
imp 15269 92
imp 6429 1512
imp 5205 6449
all 15272
all 15273
imp 15274 5224
imp 15275 92
imp 15276 92
imp 265 15277
imp 15278 92
imp 15279 92
all 15280
imp 15281 92
imp 15282 92
all 15283
imp 15284 92
imp 15285 3486
imp 15286 92
imp 15287 92
all 15288
imp 15289 92
imp 15290 14123
imp 15291 92
imp 15292 92
imp 6149 15293
imp 15294 92
imp 15295 92
imp 15271 15296
imp 15297 92
= 15123 0
imp 6429 15299
imp 14070 15299
+ 1514 1252
= 187 15302
imp 15303 92
all 15304
imp 15305 92
imp 15306 6449
all 15307
all 15308
s 2205
* 15310 5
s 15311
= 755 15312
imp 15313 92
all 15314
imp 15315 92
* 1 15312
+ 15317 130
= 17 15318
imp 15319 92
all 15320
imp 15321 92
imp 15322 92
imp 15316 15323
imp 15324 92
imp 15325 92
imp 15309 15326
imp 15327 92
imp 15328 92
imp 265 15329
imp 15330 92
imp 15331 92
all 15332
imp 15333 92
imp 15334 92
all 15335
imp 15336 92
= 2242 7071
imp 15338 92
imp 15337 15339
imp 15340 92
imp 15341 92
all 15342
imp 15343 92
= 6477 72
imp 15345 92
all 15346
imp 15347 92
imp 15348 92
imp 14079 15349
imp 6475 15350
imp 15351 92
imp 15344 15352
imp 15353 92
imp 15354 92
imp 15301 15355
imp 15356 92
imp 15357 92
imp 15300 15358
imp 15359 92
imp 15298 15360
imp 15270 15361
imp 3492 15362
imp 3815 15363
imp 6601 15364
all 15365
imp 6606 3304
imp 3848 3304
imp 8250 6627
all 15369
all 15370
imp 15371 8270
imp 15372 92
imp 15373 92
imp 265 15374
imp 15375 92
imp 15376 92
all 15377
imp 15378 92
imp 15379 92
all 15380
imp 15381 92
= 1382 1252
imp 15383 92
imp 15382 15384
imp 15385 92
imp 15386 92
all 15387
imp 15388 92
= 6655 17
imp 15390 92
all 15391
imp 15392 92
imp 15393 92
imp 3857 15394
imp 6653 15395
imp 15396 92
imp 15389 15397
imp 15398 92
imp 15399 92
imp 15368 15400
imp 15401 92
imp 15402 92
imp 15367 15403
imp 15404 92
imp 6697 3809
imp 15406 92
imp 15407 92
all 15408
imp 15409 92
imp 3815 6660
imp 6653 15411
imp 15412 92
imp 15410 15413
imp 15414 92
imp 15415 92
imp 4415 15416
imp 15417 92
imp 15418 92
imp 6681 15419
imp 15420 92
+ 602 17
= 15422 0
imp 6606 15423
imp 7072 15423
+ 2107 780
= 187 15426
imp 15427 92
all 15428
imp 15429 92
imp 15430 6627
all 15431
all 15432
+ 1252 602
s 15434
* 15435 5
s 15436
= 755 15437
imp 15438 92
all 15439
imp 15440 92
* 1 15437
+ 15442 130
= 17 15443
imp 15444 92
all 15445
imp 15446 92
imp 15447 92
imp 15441 15448
imp 15449 92
imp 15450 92
imp 15433 15451
imp 15452 92
imp 15453 92
imp 265 15454
imp 15455 92
imp 15456 92
all 15457
imp 15458 92
imp 15459 92
all 15460
imp 15461 92
= 2242 7074
imp 15463 92
imp 15462 15464
imp 15465 92
imp 15466 92
all 15467
imp 15468 92
= 6655 72
imp 15470 92
all 15471
imp 15472 92
imp 15473 92
imp 7082 15474
imp 6653 15475
imp 15476 92
imp 15469 15477
imp 15478 92
imp 15479 92
imp 15425 15480
imp 15481 92
imp 15482 92
imp 15424 15483
imp 15484 92
imp 15421 15485
imp 15405 15486
imp 3815 15487
imp 3857 15488
imp 6782 15489
all 15490
all 15491
imp 4548 1353
= 1382 1514
imp 15494 92
imp 6819 15495
imp 15496 92
imp 15497 92
all 15498
imp 15499 92
= 6829 17
imp 15501 92
all 15502
imp 15503 92
imp 15504 92
imp 4557 15505
imp 6828 15506
imp 15507 92
imp 15500 15508
imp 15509 92
imp 15510 92
imp 15493 15511
imp 15512 92
imp 15513 92
imp 6788 15514
imp 15515 92
imp 6869 3851
imp 15517 92
imp 15518 92
all 15519
imp 15520 92
imp 3857 6834
imp 6828 15522
imp 15523 92
imp 15521 15524
imp 15525 92
imp 15526 92
imp 5770 15527
imp 15528 92
imp 15529 92
imp 6855 15530
imp 15531 92
imp 6787 2200
imp 7101 2200
imp 2209 6805
all 15535
all 15536
imp 15537 2230
imp 15538 92
imp 15539 92
imp 265 15540
imp 15541 92
imp 15542 92
all 15543
imp 15544 92
imp 15545 92
all 15546
imp 15547 92
= 2242 7117
imp 15549 92
imp 15548 15550
imp 15551 92
imp 15552 92
all 15553
imp 15554 92
= 6829 72
imp 15556 92
all 15557
imp 15558 92
imp 15559 92
imp 7125 15560
imp 6828 15561
imp 15562 92
imp 15555 15563
imp 15564 92
imp 15565 92
imp 15534 15566
imp 15567 92
imp 15568 92
imp 15533 15569
imp 15570 92
imp 15532 15571
imp 15516 15572
imp 3857 15573
imp 4557 15574
imp 11180 15575
all 15576
all 15577
all 15578
= 62 5081
imp 15580 92
all 15581
imp 15582 92
= 1 5004
imp 2068 15584
imp 15583 15585
all 15586
imp 15587 92
imp 11226 15588
imp 15589 92
imp 5960 1353
= 1382 2107
imp 15592 92
imp 11217 15593
imp 15594 92
imp 15595 92
all 15596
imp 15597 92
= 11227 17
imp 15599 92
all 15600
imp 15601 92
imp 15602 92
imp 5969 15603
imp 11226 15604
imp 15605 92
imp 15598 15606
imp 15607 92
imp 15608 92
imp 15591 15609
imp 15610 92
imp 15611 92
imp 11186 15612
imp 15613 92
imp 11267 1591
imp 15615 92
imp 15616 92
all 15617
imp 15618 92
imp 15619 11314
imp 15620 92
imp 15621 92
imp 2163 15622
imp 15623 92
imp 15624 92
imp 11253 15625
imp 15626 92
imp 11185 2200
* 1514 145
= 15629 0
imp 15630 2200
imp 2209 11203
all 15632
all 15633
imp 15634 2230
imp 15635 92
imp 15636 92
imp 265 15637
imp 15638 92
imp 15639 92
all 15640
imp 15641 92
imp 15642 92
all 15643
imp 15644 92
* 2107 285
= 2242 15646
imp 15647 92
imp 15645 15648
imp 15649 92
imp 15650 92
all 15651
imp 15652 92
imp 15630 92
= 11227 72
imp 15655 92
all 15656
imp 15657 92
imp 15658 92
imp 15654 15659
imp 11226 15660
imp 15661 92
imp 15653 15662
imp 15663 92
imp 15664 92
imp 15631 15665
imp 15666 92
imp 15667 92
imp 15628 15668
imp 15669 92
imp 15627 15670
imp 15614 15671
imp 1556 15672
imp 5969 15673
imp 15590 15674
all 15675
all 15676
all 15677
all 15678
= 250 5081
imp 15680 92
all 15681
imp 15682 92
= 62 6433
imp 15684 92
all 15685
imp 15686 92
= 1 5081
imp 2068 15688
imp 15687 15689
all 15690
imp 15691 92
imp 15683 15692
imp 15693 92
+ 5081 1
= 15695 54
imp 15696 92
all 15697
imp 15698 92
imp 15699 1353
v n19
* 5 15701
s 15702
+ 15703 1
= 15704 291
imp 15705 92
all 15706
imp 15707 92
+ 296 15702
= 145 15709
imp 15710 92
all 15711
imp 15712 92
imp 15713 92
imp 15708 15714
imp 15715 92
imp 284 15716
imp 1295 15717
all 15718
all 15719
imp 15720 1315
imp 15721 92
imp 15722 92
imp 265 15723
imp 15724 92
imp 15725 92
all 15726
imp 15727 92
imp 15728 92
all 15729
imp 15730 92
imp 15731 2139
imp 15732 92
imp 15733 92
all 15734
imp 15735 92
* 5081 1
= 15737 17
imp 15738 92
all 15739
imp 15740 92
imp 15741 92
imp 2099 15742
imp 15683 15743
imp 15744 92
imp 15736 15745
imp 15746 92
imp 15747 92
imp 2106 15748
imp 15749 92
imp 15750 92
imp 15700 15751
imp 15752 92
imp 15699 1236
imp 1183 15717
all 15755
all 15756
imp 15757 1370
imp 15758 92
imp 15759 92
imp 265 15760
imp 15761 92
imp 15762 92
all 15763
imp 15764 92
imp 15765 92
all 15766
imp 15767 92
imp 15768 1591
imp 15769 92
imp 15770 92
all 15771
imp 15772 92
= 15737 5
imp 15774 92
all 15775
imp 15776 92
imp 15777 92
imp 1556 15778
imp 15683 15779
imp 15780 92
imp 15773 15781
imp 15782 92
imp 15783 92
imp 2163 15784
imp 15785 92
imp 15786 92
imp 15754 15787
imp 15788 92
imp 15699 2200
imp 2209 15717
all 15791
all 15792
imp 15793 2230
imp 15794 92
imp 15795 92
imp 265 15796
imp 15797 92
imp 15798 92
all 15799
imp 15800 92
imp 15801 92
all 15802
imp 15803 92
imp 15804 2245
imp 15805 92
imp 15806 92
all 15807
imp 15808 92
= 15737 72
imp 15810 92
all 15811
imp 15812 92
imp 15813 92
imp 2251 15814
imp 15683 15815
imp 15816 92
imp 15809 15817
imp 15818 92
imp 15819 92
imp 2204 15820
imp 15821 92
imp 15822 92
imp 15790 15823
imp 15824 92
imp 15789 15825
imp 15753 15826
imp 1556 15827
imp 2099 15828
imp 15694 15829
all 15830
all 15831
all 15832
all 15833
all 15834
spec 2278 609 3457
spec 15835 602 15836
spec 15679 285 15837
spec 15579 130 15838
spec 15492 17 15839
spec 15366 5 15840
spec 15247 1 15841
mp 5273 15842 3457
mp 3313 15843 3457
mp 2099 15844 3457
mp 15192 15845 3457
mp 8119 15846 3457
mp 15049 15176 15847
spec 15010 145 15848
mp 14057 15849 3457
mp 14992 3457 15850
intro 15851
gen 15852
mp 8121 3457 15853
intro 15854
dne 15855
mp 14991 3457 15856
intro 15857
gen 15858
mp 2323 3457 15859
intro 15860
dne 15861
intro 15862
intro 15863
intro 15864
gen 15865
gen 15866
gen 15867
intro 15868
intro 15869
intro 15870
gen 15871
gen 15872
gen 15873
mp 2368 14990 15874
intro 15875
imp 5002 15050
imp 13967 15050
imp 15057 5020
all 15879
all 15880
imp 15881 15078
imp 15882 92
imp 15883 92
imp 265 15884
imp 15885 92
imp 15886 92
all 15887
imp 15888 92
imp 15889 92
all 15890
imp 15891 92
= 7587 13969
imp 15893 92
imp 15892 15894
imp 15895 92
imp 15896 92
all 15897
imp 15898 92
= 5044 439
imp 15900 92
all 15901
imp 15902 92
imp 15903 92
imp 13977 15904
imp 5043 15905
imp 15906 92
imp 15899 15907
imp 15908 92
imp 15909 92
imp 15878 15910
imp 15911 92
imp 15912 92
imp 15877 15913
imp 15914 92
imp 7116 2139
imp 15916 92
imp 15917 92
all 15918
imp 15919 92
imp 2099 5504
imp 5043 15921
imp 15922 92
imp 15920 15923
imp 15924 92
imp 15925 92
imp 2106 15926
imp 15927 92
imp 15928 92
imp 7100 15929
imp 15930 92
imp 5079 15299
imp 14023 15299
imp 15306 5097
all 15934
all 15935
imp 15936 15326
imp 15937 92
imp 15938 92
imp 265 15939
imp 15940 92
imp 15941 92
all 15942
imp 15943 92
imp 15944 92
all 15945
imp 15946 92
* 1 1873
= 15948 7301
imp 15949 92
imp 15947 15950
imp 15951 92
imp 15952 92
all 15953
imp 15954 92
= 5121 1873
imp 15956 92
all 15957
imp 15958 92
imp 15959 92
imp 14043 15960
imp 5120 15961
imp 15962 92
imp 15955 15963
imp 15964 92
imp 15965 92
imp 15933 15966
imp 15967 92
imp 15968 92
imp 15932 15969
imp 15970 92
= 6425 5
imp 15972 92
all 15973
imp 15974 92
imp 15975 2600
imp 6475 15976
spec 8788 780 8789
spec 15977 54 15978
mp 5120 15979 6958
mp 5079 15980 3457
mp 8784 8785 15981
intro 15982
dne 15983
intro 15984
mp 15932 3457 15985
= 0 13969
= 322 7301
imp 15988 92
all 15989
imp 15990 92
spec 3942 13969 3943
= 322 609
imp 15993 92
all 15994
imp 15995 92
* 813 5
= 322 15997
imp 15998 92
all 15999
imp 16000 92
imp 335 16001
imp 6949 16002
spec 342 609 3457
spec 16003 602 16004
mp 11363 16005 11377
= 0 602
imp 16007 92
= 2 609
imp 16009 92
all 16010
imp 16011 92
spec 4279 602 4280
spec 115 602 3457
mp 16012 16013 16014
subst 209 0 602 3457 4285
mp 3304 3457 16016
intro 16017
mp 16008 16015 16018
mp 15996 16006 16019
mp 15991 15992 16020
= 1 7301
refl 13969
law 16023
subst 16022 13969 0 3457 16024
mp 15987 16021 16025
intro 16026
mp 14023 16027 3457
intro 16028
dne 16029
intro 16030
mp 15933 3457 16031
s 1873
+ 16033 1
= 16034 15064
imp 16035 92
all 16036
imp 16037 92
+ 15069 1873
= 17 16039
imp 16040 92
all 16041
imp 16042 92
imp 16043 92
imp 16038 16044
imp 16045 92
imp 16046 92
imp 15881 16047
imp 16048 92
imp 16049 92
imp 265 16050
imp 16051 92
imp 16052 92
all 16053
imp 16054 92
imp 16055 92
all 16056
imp 16057 92
* 62 439
= 16059 13969
imp 16060 92
imp 16058 16061
imp 16062 92
spec 15953 62 3457
= 1143 15312
imp 16065 92
all 16066
imp 16067 92
+ 15317 1141
= 17 16069
imp 16070 92
all 16071
imp 16072 92
imp 16073 92
imp 16068 16074
imp 16075 92
imp 16076 92
imp 15936 16077
imp 16078 92
imp 16079 92
imp 265 16080
imp 16081 92
imp 16082 92
all 16083
imp 16084 92
imp 16085 92
all 16086
imp 16087 92
imp 7187 16088
imp 773 6449
all 16090
all 16091
imp 16092 867
imp 16093 92
imp 16094 92
imp 265 16095
imp 16096 92
imp 16097 92
all 16098
imp 16099 92
imp 16100 92
all 16101
imp 16102 92
+ 2107 602
= 187 16104
imp 16105 92
all 16106
imp 16107 92
imp 16108 6449
all 16109
all 16110
s 12978
+ 16112 1
+ 1252 145
s 16114
* 16115 5
s 16116
= 16113 16117
imp 16118 92
all 16119
imp 16120 92
* 1 16117
+ 16122 12978
= 17 16123
imp 16124 92
all 16125
imp 16126 92
imp 16127 92
imp 16121 16128
imp 16129 92
imp 16130 92
imp 16111 16131
imp 16132 92
imp 16133 92
imp 265 16134
imp 16135 92
imp 16136 92
all 16137
imp 16138 92
imp 16139 92
all 16140
imp 16141 92
imp 16103 16142
all 16143
= 652 5210
imp 16145 92
all 16146
imp 16147 92
+ 5215 145
= 17 16149
imp 16150 92
all 16151
imp 16152 92
imp 16153 92
imp 16148 16154
imp 16155 92
imp 16156 92
imp 5208 16157
imp 16158 92
imp 16159 92
imp 265 16160
imp 16161 92
imp 16162 92
all 16163
imp 16164 92
imp 16165 92
all 16166
imp 16167 92
imp 773 6627
all 16169
all 16170
imp 16171 867
imp 16172 92
imp 16173 92
imp 265 16174
imp 16175 92
imp 16176 92
all 16177
imp 16178 92
imp 16179 92
all 16180
imp 16181 92
+ 5004 602
= 187 16183
imp 16184 92
all 16185
imp 16186 92
imp 16187 6627
all 16188
all 16189
+ 1514 145
s 16191
* 16192 5
s 16193
= 1143 16194
imp 16195 92
all 16196
imp 16197 92
* 1 16194
+ 16199 1141
= 17 16200
imp 16201 92
all 16202
imp 16203 92
imp 16204 92
imp 16198 16205
imp 16206 92
imp 16207 92
imp 16190 16208
imp 16209 92
imp 16210 92
imp 265 16211
imp 16212 92
imp 16213 92
all 16214
imp 16215 92
imp 16216 92
all 16217
imp 16218 92
imp 16182 16219
all 16220
all 16221
imp 14035 16222
imp 773 6805
all 16224
all 16225
imp 16226 867
imp 16227 92
imp 16228 92
imp 265 16229
imp 16230 92
imp 16231 92
all 16232
imp 16233 92
imp 16234 92
all 16235
imp 16236 92
imp 1137 6805
all 16238
all 16239
imp 16240 1161
imp 16241 92
imp 16242 92
imp 265 16243
imp 16244 92
imp 16245 92
all 16246
imp 16247 92
imp 16248 92
all 16249
imp 16250 92
imp 16237 16251
all 16252
all 16253
imp 16103 16254
all 16255
spec 1178 780 3457
spec 16256 285 16257
spec 16223 5 16258
mp 16168 16259 3457
spec 16144 145 16260
spec 16089 1 16261
mp 7116 16262 3457
mp 16058 3457 16263
* 72 1873
= 16265 1
* 7584 1382
* 1996 7584
= 16268 1
* 609 1382
* 780 7584
= 16271 5044
refl 16270
law 16273
subst 16272 1382 602 3457 16274
* 1 7584
= 16268 16276
refl 16267
law 16278
subst 16277 7584 609 3457 16279
subst 16269 16270 13969 16275 16280
* 5 2001
* 1 16282
= 1 16268
* 5 7581
* 5 7634
* 17 16286
= 16287 1
* 67 2001
* 9097 1
* 5 73
= 16290 16291
spec 88 5 7602
spec 16292 2001 16293
* 62 2001
* 72 7634
* 1 7634
= 16296 16297
refl 16295
law 16299
subst 16298 62 67 9102 16300
= 1 16296
all 7655
spec 89 5 3457
spec 16303 1 16304
spec 87 2001 16305
subst 16302 16295 16285 16306 16300
subst 16288 16295 16289 16301 16307
subst 16288 16289 16283 16294 16308
* 5 7583
* 17 7585
= 16311 73
refl 16310
law 16313
subst 16312 7583 7581 7626 16314
* 1996 1
* 17 1431
= 16316 16317
spec 16303 130 16304
spec 16318 1382 16319
subst 16269 16310 16285 16315 16320
subst 16269 16285 16283 16309 16321
subst 16284 16267 16283 16322 16279
* 67 439
* 9097 1873
= 16325 16290
refl 16324
law 16327
subst 16326 439 2001 7593 16328
= 16265 15948
refl 16059
law 16331
subst 16330 62 67 9102 16332
subst 16266 16324 16289 16329 16333
subst 16266 16289 16283 16294 16334
subst 16266 16283 16267 16323 16335
subst 16266 16267 13969 16281 16336
mp 16060 16264 16337
intro 16338
mp 16063 16064 16339
intro 16340
mp 15955 3457 16341
= 5121 145
imp 16343 92
all 16344
imp 16345 92
imp 16346 92
= 6477 285
imp 16348 92
all 16349
imp 16350 92
imp 16351 92
= 6477 1747
imp 16353 92
all 16354
imp 16355 92
imp 16356 92
imp 6482 16357
imp 16352 16358
imp 6601 16359
imp 6660 15474
imp 15394 16361
imp 6782 16362
all 16363
spec 2081 780 3457
spec 16364 130 16365
spec 16360 17 16366
mp 6424 16367 3457
imp 3483 2098
= 7590 780
imp 16370 92
imp 14035 16371
imp 16372 92
imp 16373 92
all 16374
imp 16375 92
imp 3492 16347
imp 5120 16377
imp 16378 92
imp 16376 16379
imp 16380 92
imp 16381 92
imp 16369 16382
imp 16383 92
imp 16384 92
imp 14022 16385
imp 16386 92
imp 6429 3304
imp 8250 6449
all 16389
all 16390
imp 16391 8270
imp 16392 92
imp 16393 92
imp 265 16394
imp 16395 92
imp 16396 92
all 16397
imp 16398 92
imp 16399 92
all 16400
imp 16401 92
imp 16402 3809
imp 16403 92
imp 16404 92
all 16405
imp 16406 92
imp 16407 12235
imp 16408 92
imp 16409 92
imp 10878 16410
imp 16411 92
imp 16412 92
imp 16388 16413
imp 16414 92
imp 16415 12234
imp 6739 3851
imp 16417 92
imp 16418 92
all 16419
imp 16420 92
imp 16421 14179
imp 16422 92
imp 16423 92
imp 3849 16424
imp 16425 92
imp 16426 92
imp 6725 16427
imp 16428 92
imp 16429 14178
all 16430
imp 6908 1421
imp 16432 92
imp 16433 92
all 16434
imp 16435 92
imp 1237 6834
imp 6828 16437
imp 16438 92
imp 16436 16439
imp 16440 92
imp 16441 92
imp 1420 16442
imp 16443 92
imp 16444 92
imp 6894 16445
imp 16446 92
imp 16447 16438
all 16448
all 16449
spec 1457 780 3457
spec 16450 609 16451
spec 16431 285 16452
spec 16416 130 16453
mp 16387 16454 3457
mp 5120 16455 6958
mp 3492 16456 3457
mp 16347 16368 16457
imp 7187 14720
imp 16459 92
imp 16460 92
all 16461
imp 16462 92
imp 3313 12174
imp 5120 16464
imp 16465 92
imp 16463 16466
imp 16467 92
imp 16468 92
imp 5201 16469
imp 16470 92
imp 16471 92
imp 7171 16472
imp 16473 92
imp 10979 3486
imp 16475 92
imp 16476 92
all 16477
imp 16478 92
imp 16479 14123
imp 16480 92
imp 16481 92
imp 16369 16482
imp 16483 92
imp 16484 92
imp 10963 16485
imp 16486 92
imp 16487 14122
imp 6739 3809
imp 16489 92
imp 16490 92
all 16491
imp 16492 92
imp 16493 15413
imp 16494 92
imp 16495 92
imp 3807 16496
imp 16497 92
imp 16498 92
imp 6725 16499
imp 16500 92
imp 16501 15412
all 16502
spec 16450 602 16451
spec 16503 145 16504
spec 16488 17 16505
mp 16474 16506 3457
mp 5120 16507 6958
mp 3313 16508 3457
mp 12174 16458 16509
intro 16510
intro 16511
mp 15962 16342 16512
intro 16513
mp 15965 16032 16514
intro 16515
mp 15968 15986 16516
intro 16517
intro 16518
mp 2138 3457 3457
intro 16520
intro 16521
mp 15916 3457 16522
intro 16523
dne 16524
mp 2138 16519 16525
intro 16526
mp 7116 3457 3457
intro 16528
intro 16529
mp 15916 3457 16530
intro 16531
dne 16532
mp 7116 16527 16533
intro 16534
mp 15917 16535 3457
mp 15971 3457 16536
intro 16537
gen 16538
mp 15919 3457 16539
intro 16540
dne 16541
intro 16542
mp 15922 3457 3457
intro 16544
intro 16545
mp 15924 3457 16546
intro 16547
dne 16548
mp 15922 16543 16549
intro 16550
mp 15920 3457 3457
intro 16552
intro 16553
mp 15924 3457 16554
intro 16555
dne 16556
mp 15920 16551 16557
intro 16558
mp 15925 3457 3457
intro 16560
intro 16561
mp 15927 3457 16562
intro 16563
dne 16564
mp 15925 16559 16565
intro 16566
mp 2106 3457 3457
intro 16568
intro 16569
mp 15927 3457 16570
intro 16571
dne 16572
mp 2106 16567 16573
intro 16574
mp 15928 3457 3457
intro 16576
intro 16577
mp 15930 3457 16578
intro 16579
dne 16580
mp 15928 16575 16581
intro 16582
mp 7100 3457 3457
intro 16584
intro 16585
mp 15930 3457 16586
intro 16587
dne 16588
mp 7100 16583 16589
intro 16590
mp 15931 16591 3457
intro 16592
mp 2140 3457 16522
intro 16594
dne 16595
mp 2138 16593 16596
intro 16597
mp 2137 3457 3457
intro 16599
intro 16600
mp 2140 3457 16601
intro 16602
dne 16603
mp 2137 16598 16604
intro 16605
mp 2141 16606 3457
mp 15915 3457 16607
intro 16608
gen 16609
mp 2143 3457 16610
intro 16611
dne 16612
intro 16613
mp 2152 3457 3457
intro 16615
intro 16616
mp 2154 3457 16617
intro 16618
dne 16619
mp 2152 16614 16620
intro 16621
mp 2144 3457 3457
intro 16623
intro 16624
mp 2154 3457 16625
intro 16626
dne 16627
mp 2144 16622 16628
intro 16629
mp 2155 3457 3457
intro 16631
intro 16632
mp 2157 3457 16633
intro 16634
dne 16635
mp 2155 16630 16636
intro 16637
mp 2157 3457 16570
intro 16639
dne 16640
mp 2106 16638 16641
intro 16642
mp 2158 3457 3457
intro 16644
intro 16645
mp 2160 3457 16646
intro 16647
dne 16648
mp 2158 16643 16649
intro 16650
mp 2105 3457 3457
intro 16652
intro 16653
mp 2160 3457 16654
intro 16655
dne 16656
mp 2105 16651 16657
intro 16658
mp 2161 16659 3457
intro 16660
intro 16661
intro 16662
intro 16663
intro 16664
gen 16665
gen 16666
gen 16667
gen 16668
gen 16669
gen 16670
gen 16671
mp 2279 15876 16672
intro 16673
imp 352 934
imp 934 352
imp 16676 92
imp 16675 16677
imp 587 2040
all 16679
imp 374 14267
all 16681
= 62 164
imp 16683 92
all 16684
imp 16685 92
imp 16686 374
imp 374 16686
imp 16688 92
imp 16687 16689
imp 16690 92
imp 16682 16691
all 16692
spec 2066 5 3457
spec 16693 1 16694
spec 2064 17 16695
mp 3148 3457 3457
intro 16697
intro 16698
mp 3150 3457 16699
intro 16700
dne 16701
spec 3147 1 16702
mp 587 16703 3457
mp 2068 16704 3457
subst 587 1 130 16705 3457
mp 1805 3457 16706
intro 16707
dne 16708
intro 16709
intro 16710
gen 16711
mp 16680 16696 16712
mp 16675 3457 3457
intro 16714
intro 16715
mp 16678 16713 16716
intro 16717
dne 16718
mp 352 16719 3457
mp 934 3457 16720
intro 16721
intro 16722
intro 16723
intro 16724
gen 16725
gen 16726
gen 16727
mp 2082 16674 16728
intro 16729
imp 2005 374
imp 374 2005
imp 16732 92
imp 16731 16733
= 62 7634
imp 16735 92
all 16736
imp 16737 92
imp 16738 506
imp 506 16738
imp 16740 92
imp 16739 16741
imp 16742 92
imp 16682 16743
imp 16686 587
imp 587 16686
imp 16746 92
imp 16745 16747
imp 16748 92
imp 2042 16749
all 16750
spec 2054 5 3457
spec 16751 17 16752
spec 16744 1 16753
mp 2058 16754 3457
mp 16731 3457 3457
intro 16756
intro 16757
mp 16734 16755 16758
intro 16759
dne 16760
spec 7627 5 7628
subst 930 72 9097 16762 3457
mp 2005 16761 16763
intro 16764
mp 2059 3457 16765
subst 5900 72 9097 16762 5897
= 73 166
imp 16768 92
all 16769
imp 16770 92
imp 8460 16771
spec 355 1 3457
spec 354 5 16773
spec 16772 17 16774
mp 374 16775 3457
subst 930 9097 72 16767 16776
intro 16777
mp 2060 16766 16778
intro 16779
intro 16780
gen 16781
gen 16782
gen 16783
mp 2067 16730 16784
intro 16785
* 17 54
spec 56 17 3457
= 62 166
imp 16789 92
all 16790
imp 16791 92
imp 506 2027
imp 374 16793
all 16794
imp 16795 92
imp 2023 16796
imp 16797 92
imp 16798 92
imp 100 16799
imp 16800 92
= 58 130
imp 16802 92
all 16803
imp 16804 92
imp 587 2027
imp 506 16806
all 16807
imp 16808 92
imp 16805 16809
imp 16810 92
imp 16811 92
imp 2023 16812
imp 16813 92
= 62 1873
imp 16815 92
all 16816
imp 16817 92
= 62 10259
imp 16819 92
all 16820
imp 16821 92
imp 16818 16822
imp 16686 16823
imp 16814 16824
= 58 145
imp 16826 92
all 16827
imp 16828 92
imp 458 2027
imp 587 16830
all 16831
imp 16832 92
imp 16829 16833
imp 16834 92
imp 16835 92
imp 16805 16836
imp 16837 92
= 62 16787
imp 16839 92
all 16840
imp 16841 92
imp 2000 16842
imp 2005 16843
imp 16838 16844
all 16845
imp 1981 587
imp 458 16847
all 16848
imp 16849 92
imp 1973 16850
imp 16851 92
imp 16852 92
imp 1977 16853
imp 16854 92
imp 1995 2005
imp 2000 16856
imp 16855 16857
all 16858
all 16859
spec 2012 1 3457
spec 2011 5 16861
spec 16860 54 16862
spec 16846 17 16863
spec 16825 1 16864
spec 2038 1 3457
spec 2037 5 16866
mp 2042 16867 3457
mp 16801 16865 16868
= 1382 73
spec 16790 17 3457
subst 5923 73 1382 7629 5920
mp 16870 16871 16872
intro 16873
mp 16792 16869 16874
mp 2046 16875 3457
subst 930 16787 17 16788 16876
intro 16877
mp 2047 3457 16878
= 73 145
imp 16880 92
all 16881
imp 16882 92
= 73 1779
imp 16884 92
all 16885
imp 16886 92
imp 16883 16887
spec 354 17 16773
spec 16888 5 16889
mp 506 16890 3457
intro 16891
mp 2048 16879 16892
intro 16893
intro 16894
gen 16895
gen 16896
gen 16897
mp 2055 16786 16898
intro 16899
spec 100 5 3457
mp 2023 3457 16901
mp 100 3457 7739
spec 2015 1 3457
spec 2014 54 16904
spec 16679 1 3457
mp 506 16906 3457
mp 374 16907 3457
mp 983 16905 16908
intro 16909
intro 16910
gen 16911
mp 2030 16903 16912
intro 16913
mp 2033 16902 16914
intro 16915
intro 16916
gen 16917
gen 16918
mp 2039 16900 16919
intro 16920
gen 13561
gen 16922
mp 2016 16921 16923
intro 16924
* 130 602
= 62 16926
imp 16927 92
all 16928
imp 16929 92
= 62 887
imp 16931 92
all 16932
imp 16933 92
* 145 609
= 62 16935
imp 16936 92
all 16937
imp 16938 92
* 145 602
= 62 16940
imp 16941 92
all 16942
imp 16943 92
imp 16944 374
imp 16939 16945
all 16946
imp 16947 92
imp 16934 16948
imp 16949 92
imp 16950 92
imp 16930 16951
imp 16952 92
imp 16953 92
all 16954
* 285 780
= 62 16956
imp 16957 92
all 16958
imp 16959 92
imp 16960 1699
all 16961
imp 16962 92
imp 374 16963
imp 16964 92
imp 16965 92
imp 16939 16966
imp 16967 92
imp 16968 92
all 16969
imp 16970 92
spec 1964 7598 3457
spec 16971 7584 16972
= 73 7634
imp 16974 92
all 16975
imp 16976 92
= 344 887
imp 16978 92
all 16979
imp 16980 92
= 344 16926
imp 16982 92
all 16983
imp 16984 92
mp 16950 3457 3457
intro 16986
intro 16987
mp 16952 3457 16988
intro 16989
dne 16990
mp 16947 3457 3457
intro 16992
intro 16993
mp 16949 16991 16994
intro 16995
dne 16996
spec 16946 17 16997
= 1991 1991
spec 16983 285 3457
refl 1991
law 17001
mp 16999 17000 17002
intro 17003
mp 16985 16998 17004
= 1996 1996
spec 16979 145 3457
refl 1996
law 17008
mp 17006 17007 17009
intro 17010
mp 16981 17005 17011
= 344 10711
imp 17013 92
all 17014
imp 17015 92
= 73 10711
imp 17017 92
all 17018
imp 17019 92
imp 934 1435
imp 1805 17021
imp 930 1290
imp 1394 17023
all 17024
spec 938 17 3457
spec 17025 5 17026
spec 17022 7634 17027
= 344 16940
imp 17029 92
all 17030
imp 17031 92
= 344 16935
imp 17033 92
all 17034
imp 17035 92
* 285 609
= 62 17037
imp 17038 92
all 17039
imp 17040 92
imp 17041 506
imp 16960 17042
= 73 16940
imp 17044 92
all 17045
imp 17046 92
all 17043
imp 17048 92
imp 17047 17049
= 73 16935
imp 17051 92
all 17052
imp 17053 92
imp 17050 92
imp 17055 92
imp 17054 17056
mp 17055 3457 3457
intro 17058
intro 17059
mp 17057 3457 17060
intro 17061
dne 17062
mp 17048 3457 3457
intro 17064
intro 17065
mp 17050 17063 17066
intro 17067
dne 17068
spec 17043 17 17069
mp 17036 17070 3457
mp 17032 17071 3457
mp 348 17028 17072
= 62 10729
imp 17074 92
all 17075
imp 17076 92
* 9226 1
= 17078 1747
imp 17079 92
all 17080
imp 17081 92
imp 930 17082
* 9333 1
= 17084 7569
imp 17085 92
all 17086
imp 17087 92
imp 930 17088
all 17089
spec 1968 130 3457
spec 17090 1 17091
spec 17083 145 17092
imp 2372 1981
imp 2090 17094
= 1286 602
imp 17096 92
all 17097
imp 17098 92
all 17095
imp 17100 92
imp 17099 17101
= 1286 609
imp 17103 92
all 17104
imp 17105 92
imp 17102 92
imp 17107 92
imp 17106 17108
mp 17107 3457 3457
intro 17110
intro 17111
mp 17109 3457 17112
intro 17113
dne 17114
mp 17100 3457 3457
intro 17116
intro 17117
mp 17102 17115 17118
intro 17119
dne 17120
spec 17095 1 17121
= 7613 16935
imp 17123 92
all 17124
imp 17125 92
imp 17082 930
imp 1556 17127
imp 17088 930
imp 2099 17129
all 17130
spec 1246 130 3457
spec 17131 1 17132
spec 17128 602 17133
mp 1390 17134 3457
mp 17054 3457 3457
intro 17136
intro 17137
mp 17057 3457 17138
intro 17139
dne 17140
subst 16960 5 344 12714 17141
mp 17126 17135 17142
mp 2372 17122 17143
= 7613 16940
imp 17145 92
all 17146
imp 17147 92
spec 17128 285 17133
mp 1390 17149 3457
mp 17047 3457 3457
intro 17151
intro 17152
mp 17050 17063 17153
intro 17154
dne 17155
subst 17041 5 344 12714 17156
mp 17148 17150 17157
mp 1981 17144 17158
mp 458 17093 17159
subst 17077 344 5 3457 17160
mp 17020 17073 17161
mp 17016 3457 17162
intro 17163
gen 17164
mp 933 17012 17165
intro 17166
dne 17167
mp 16977 3457 17168
intro 17169
gen 17170
mp 16955 16973 17171
intro 17172
dne 17173
mp 2005 3457 17174
intro 17175
= 1061 0
subst 17177 0 5 10142 10546
refl 9097
law 17179
subst 2917 9097 0 17178 17180
spec 105 1 3457
subst 930 0 9097 17181 17182
mp 2005 3457 17183
intro 17184
mp 2280 17176 17185
intro 17186
dne 17187
intro 17188
intro 17189
intro 17190
gen 17191
gen 17192
gen 17193
gen 17194
gen 17195
mp 2013 16925 17196
intro 17197
* 1873 1
= 17199 164
imp 17200 92
all 17201
imp 17202 92
spec 17201 1 3457
subst 7572 7573 166 7579 7681
mp 1239 17204 17205
intro 17206
mp 17203 3457 17207
intro 17208
gen 17209
mp 929 3457 17210
intro 17211
dne 17212
intro 17213
gen 17214
gen 17215
gen 17216
mp 1969 17198 17217
intro 17218
imp 458 1699
all 17220
imp 17221 92
imp 374 17222
imp 17223 92
imp 17224 92
imp 587 17225
imp 17226 92
imp 17227 92
all 17228
imp 17229 92
imp 9307 17230
= 25 145
imp 17232 92
all 17233
imp 17234 92
imp 17235 1959
all 17236
spec 1962 5 3457
spec 17237 5 17238
spec 17231 1 17239
mp 5847 17240 5910
gen 17241
gen 17242
mp 1965 17219 17243
intro 17244
= 25 389
imp 17246 92
all 17247
imp 17248 92
imp 17249 1959
all 17250
all 17251
imp 1962 17252
all 17253
= 25 0
imp 17255 92
all 17256
imp 17257 92
imp 17258 1959
all 17259
all 17260
ind 1962
imp 506 1638
all 17263
imp 17264 92
imp 95 17265
imp 17266 92
imp 17267 92
imp 374 17268
imp 17269 92
spec 1957 1 3457
imp 9125 92
all 17272
imp 17273 92
imp 506 506
imp 374 17275
all 17276
imp 17277 92
imp 17274 17278
imp 17279 92
imp 17280 92
imp 930 17281
imp 17282 92
spec 1636 5 3457
mp 17258 17284 3457
subst 1625 5 0 17285 4860
spec 1646 1 3457
subst 17283 0 5 17286 17287
mp 17270 17271 17288
intro 17289
intro 17290
gen 17291
gen 17292
mp 17261 17262 17293
imp 1236 2624
= 1664 17
imp 17296 92
all 17297
imp 17298 92
imp 17299 92
imp 513 17300
imp 17301 92
imp 583 17302
imp 17303 92
imp 17295 17304
imp 17305 92
imp 17306 92
all 17307
spec 1697 1 3457
spec 1696 5 17309
imp 1950 92
all 17311
imp 17312 92
imp 1831 92
all 17314
= 25 285
imp 17316 92
all 17317
imp 17318 92
imp 17319 1959
= 25 602
imp 17321 92
all 17322
imp 17323 92
imp 17324 1959
all 17325
spec 17326 1 3457
spec 17320 17 17327
= 7 651
imp 17329 92
all 17330
imp 17331 92
spec 358 1 3457
spec 357 130 17333
= 131 651
imp 17335 92
all 17336
imp 17337 92
imp 725 204
imp 1930 17339
spec 5590 17 5591
spec 17340 389 17341
mp 17303 3457 3457
intro 17343
intro 17344
mp 17305 3457 17345
intro 17346
dne 17347
mp 583 17348 4289
mp 513 3457 3457
intro 17350
intro 17351
mp 17301 17349 17352
intro 17353
dne 17354
mp 513 17342 17355
mp 17338 17356 3457
mp 17332 17334 17357
mp 454 17328 17358
imp 1981 1815
all 17360
imp 17361 92
imp 587 17362
imp 17363 92
imp 17364 92
imp 458 17365
imp 17366 92
imp 17367 92
all 17368
imp 17369 92
spec 17368 1 3457
= 17 130
imp 1512 17372
= 322 285
imp 17374 92
all 17375
imp 17376 92
+ 1286 130
= 17378 145
imp 17379 92
all 17380
imp 17381 92
imp 17382 92
imp 1872 17383
imp 17384 92
imp 17377 17385
imp 17386 92
imp 17373 17387
imp 17388 92
imp 1981 374
imp 587 17390
all 17391
imp 17392 92
imp 458 17393
imp 17394 92
imp 17395 92
imp 506 17396
imp 17397 92
imp 17398 17367
imp 17389 17399
imp 2098 2927
= 322 602
imp 17402 92
all 17403
imp 17404 92
+ 1557 17
= 17406 285
imp 17407 92
all 17408
imp 17409 92
imp 17410 92
imp 773 17411
imp 17412 92
imp 17405 17413
imp 17414 92
imp 17401 17415
imp 17416 92
imp 2372 374
imp 506 17418
all 17419
imp 17420 92
imp 1981 17421
imp 17422 92
imp 17423 92
imp 374 17424
imp 17425 92
imp 2372 17390
all 17427
imp 17428 92
imp 458 17429
imp 17430 92
imp 17431 92
imp 1981 17432
imp 17433 92
imp 17426 17434
imp 17417 17435
all 17436
imp 3304 1925
+ 2145 17
= 17439 130
imp 17440 92
all 17441
imp 17442 92
imp 17443 92
imp 1014 17444
imp 17445 92
imp 15996 17446
imp 17447 92
imp 17438 17448
imp 17449 92
imp 2090 374
imp 506 17451
all 17452
imp 17453 92
imp 2372 17454
imp 17455 92
imp 17456 92
imp 374 17457
imp 17458 92
imp 2090 1708
all 17460
imp 17461 92
imp 506 17462
imp 17463 92
imp 17464 92
imp 2372 17465
imp 17466 92
imp 17459 17467
imp 17450 17468
all 17469
all 17470
spec 1955 130 3457
spec 17471 17 17472
spec 17437 5 17473
spec 17400 1 17474
mp 1942 17475 3457
mp 1831 17476 3457
mp 1950 17371 17477
intro 17478
mp 17370 3457 17479
intro 17480
gen 17481
mp 17315 17359 17482
intro 17483
dne 17484
mp 17313 3457 17485
intro 17486
gen 17487
mp 17308 17310 17488
intro 17489
dne 17490
mp 1959 3457 17491
intro 17492
subst 17283 0 5 10142 17287
mp 17270 17271 17494
intro 17495
mp 1959 3457 17496
intro 17497
mp 2280 17493 17498
intro 17499
dne 17500
intro 17501
gen 17502
gen 17503
intro 17504
gen 17505
mp 17254 17294 17506
mp 1963 17245 17507
intro 17508
imp 458 17390
all 17510
imp 17511 92
imp 458 17512
imp 17513 92
imp 17514 92
imp 587 17515
imp 17516 92
imp 17517 17367
imp 1981 1699
all 17519
imp 17520 92
imp 374 17521
imp 17522 92
imp 17523 92
imp 458 17524
imp 17525 92
imp 506 17390
all 17527
imp 17528 92
imp 458 17529
imp 17530 92
imp 17531 92
imp 374 17532
imp 17533 92
imp 17526 17534
all 17535
spec 1719 17 3457
spec 17536 130 17537
spec 17518 1 17538
+ 145 1286
= 1757 17540
imp 17541 92
all 17542
imp 17543 92
imp 17544 92
all 17545
imp 17546 92
+ 145 7569
+ 285 1557
= 17548 17549
imp 17550 92
all 17551
imp 17552 92
imp 17553 92
all 17554
imp 17555 92
imp 17398 17517
imp 17556 17557
+ 285 13002
+ 130 2145
= 17559 17560
imp 17561 92
all 17562
imp 17563 92
imp 17564 92
all 17565
imp 17566 92
imp 458 17418
all 17568
imp 17569 92
imp 1981 17570
imp 17571 92
imp 17572 92
imp 587 17573
imp 17574 92
imp 17575 17426
imp 17567 17576
all 17577
+ 145 13013
+ 130 5044
= 17579 17580
imp 17581 92
all 17582
imp 17583 92
imp 17584 92
all 17585
imp 17586 92
imp 587 17451
all 17588
imp 17589 92
imp 2372 17590
imp 17591 92
imp 17592 92
imp 506 17593
imp 17594 92
imp 17595 17459
imp 17587 17596
all 17597
all 17598
spec 1836 130 3457
spec 17599 5 17600
spec 17578 17 17601
spec 17558 1 17602
imp 1512 1662
+ 1286 5
= 17605 145
imp 17606 92
all 17607
imp 17608 92
imp 17609 92
imp 1882 17610
imp 17611 92
imp 17377 17612
imp 17613 92
imp 17604 17614
imp 17615 92
+ 17 7569
= 17617 17549
imp 17618 92
all 17619
imp 17620 92
imp 17621 92
all 17622
imp 17623 92
imp 17616 17624
imp 1418 3145
= 1682 285
imp 17627 92
all 17628
imp 17629 92
imp 17630 92
imp 469 17631
imp 17632 92
imp 331 17633
imp 17634 92
imp 17626 17635
imp 17636 92
+ 602 344
= 1735 17638
imp 17639 92
all 17640
imp 17641 92
imp 17642 92
all 17643
imp 17644 92
imp 17637 17645
all 17646
spec 1923 17 3457
spec 17647 130 17648
spec 17625 5 17649
mp 1942 17650 3457
mp 17547 17603 17651
mp 1831 17652 3457
mp 1823 17539 17653
intro 17654
intro 17655
gen 17656
gen 17657
gen 17658
gen 17659
mp 1956 17509 17660
intro 17661
imp 1236 209
= 14605 145
imp 17664 92
imp 1841 17665
imp 17666 92
imp 17667 92
all 17668
imp 17669 92
imp 583 17670
imp 17671 92
imp 17663 17672
imp 17673 92
imp 17674 92
all 17675
= 1648 285
imp 17677 92
imp 513 17678
imp 17679 92
imp 17680 92
all 17681
imp 17682 92
imp 331 17683
imp 17684 92
imp 1859 17685
imp 17686 92
imp 17687 92
all 17688
imp 17689 92
spec 1867 17 3457
spec 17690 5 17691
+ 285 1431
= 1780 17693
imp 17694 92
all 17695
imp 17696 92
imp 17697 92
all 17698
imp 17699 92
spec 17698 1 3457
+ 5 73
+ 130 5892
= 17702 17703
spec 1915 0 3457
= 1735 1
+ 166 17
= 17707 1
* 130 0
+ 145 17709
= 1 17710
= 17710 1
= 17710 146
refl 17703
law 17714
subst 17713 5892 0 5894 17715
subst 17712 11550 130 13469 17716
subst 17711 17703 130 17717 17715
imp 1236 3331
+ 344 17
= 17720 145
imp 17721 92
all 17722
imp 17723 92
imp 17724 92
imp 830 17725
imp 17726 92
imp 583 17727
imp 17728 92
imp 17719 17729
imp 17730 92
= 165 285
imp 17732 92
imp 1882 17733
imp 17734 92
imp 17735 92
all 17736
imp 17737 92
imp 450 17738
imp 17739 92
imp 2668 17740
imp 17741 92
imp 1353 3145
+ 1431 5
= 17744 285
imp 17745 92
all 17746
imp 17747 92
imp 17748 92
imp 1841 17749
imp 17750 92
imp 450 17751
imp 17752 92
imp 17743 17753
imp 17754 92
imp 17755 17664
imp 17742 17756
= 9227 602
imp 17758 92
imp 5836 17759
imp 17760 92
imp 17761 92
all 17762
imp 17763 92
imp 17377 17764
imp 17765 92
imp 1575 17766
imp 17767 92
imp 1512 2885
= 17605 602
imp 17770 92
all 17771
imp 17772 92
imp 17773 92
imp 1882 17774
imp 17775 92
imp 17377 17776
imp 17777 92
imp 17769 17778
imp 17779 92
imp 17780 1884
imp 17768 17781
all 17782
= 1842 609
imp 17784 92
imp 1841 17785
imp 17786 92
imp 17787 92
all 17788
imp 17789 92
imp 583 17790
imp 17791 92
imp 1420 17792
imp 17793 92
imp 1236 2373
= 1664 609
imp 17796 92
all 17797
imp 17798 92
imp 17799 92
imp 513 17800
imp 17801 92
imp 583 17802
imp 17803 92
imp 17795 17804
imp 17805 92
= 1648 602
imp 17806 17807
imp 17794 17808
all 17809
all 17810
spec 1911 130 3457
spec 17811 17 17812
spec 17783 1 17813
spec 17757 5 17814
mp 17674 17815 3457
mp 17731 17816 3457
subst 17708 130 17703 17718 17817
+ 1382 5
= 1 17707
= 17707 42
refl 1682
law 17822
subst 17821 73 1382 7629 17823
subst 17820 1682 17819 17824 17823
+ 5 1382
= 25 42
spec 15 5 3457
spec 17827 1382 17828
= 1735 25
refl 17702
law 17831
subst 17830 73 1382 7629 17832
subst 17706 17826 17819 17829 17833
subst 17706 17819 1682 17825 17834
subst 17706 1682 17703 17818 17835
mp 17704 17705 17836
intro 17837
mp 1917 17701 17838
intro 17839
mp 17700 3457 17840
intro 17841
gen 17842
mp 17676 17692 17843
intro 17844
dne 17845
intro 17846
gen 17847
gen 17848
gen 17849
mp 1924 17662 17850
intro 17851
= 9178 285
imp 17853 92
imp 1882 17854
imp 17855 92
imp 17856 92
all 17857
imp 17858 92
imp 450 17859
imp 17860 92
imp 1354 17861
imp 17862 92
imp 17755 1846
imp 17863 17864
imp 450 17865
imp 17780 1887
imp 17768 17867
imp 17377 17868
all 17869
imp 17807 92
imp 513 17871
imp 17872 92
imp 17806 17873
imp 17794 17874
imp 583 17875
all 17876
all 17877
spec 1905 130 3457
spec 17878 17 17879
spec 17870 5 17880
spec 17866 1 17881
mp 583 17882 4289
mp 1853 17883 3457
mp 1675 17884 3457
mp 1649 3457 3457
intro 17886
intro 17887
mp 1651 17885 17888
intro 17889
dne 17890
mp 1649 3457 17891
intro 17892
= 535 1
mp 1663 3457 3457
intro 17895
intro 17896
mp 1674 3457 17897
intro 17898
dne 17899
mp 1236 17900 3457
spec 3 1 3457
= 535 13
spec 52 5 3457
= 439 1382
subst 17905 17 0 3457 5897
subst 5891 14589 0 17904 17906
refl 1648
law 17908
subst 17903 72 0 17907 17909
subst 17894 2 1 17902 17910
subst 17894 1 130 17901 17911
mp 1649 3457 17912
intro 17913
mp 1237 17893 17914
intro 17915
dne 17916
intro 17917
intro 17918
gen 17919
gen 17920
gen 17921
gen 17922
mp 1912 17852 17923
intro 17924
mp 1850 3457 3457
intro 17926
intro 17927
mp 1852 3457 17928
intro 17929
dne 17930
mp 583 17931 3457
= 535 145
imp 17933 92
imp 1930 17934
imp 17935 92
= 1931 285
imp 17937 92
all 17938
imp 17939 92
imp 17940 92
imp 1930 17941
imp 17942 92
imp 1872 17938
imp 17944 92
+ 2202 1
= 17946 602
imp 17947 92
imp 5836 17948
imp 17949 92
imp 3379 2831
+ 1873 5
= 17952 285
imp 17953 92
imp 601 17954
imp 17955 92
= 755 602
imp 17957 92
all 17958
imp 17959 92
+ 2202 17
= 17961 602
imp 17962 92
imp 17960 17963
imp 17964 92
+ 1747 1
= 17966 602
imp 17967 92
imp 5836 17968
imp 17969 92
imp 4141 1889
imp 17971 92
imp 17970 17972
imp 17965 17973
= 652 609
imp 17975 92
all 17976
imp 17977 92
+ 2243 130
= 17979 609
imp 17980 92
imp 17978 17981
imp 17982 92
= 7 609
imp 17984 92
all 17985
imp 17986 92
+ 7569 1
= 17988 609
imp 17989 92
imp 17987 17990
imp 17991 92
imp 3379 92
imp 12143 17993
imp 17994 92
imp 17992 17995
imp 17983 17996
all 17997
= 755 780
imp 17999 92
all 18000
imp 18001 92
+ 13969 17
= 18003 780
imp 18004 92
imp 18002 18005
imp 18006 92
= 7 780
imp 18008 92
all 18009
imp 18010 92
+ 13002 1
= 18012 780
imp 18013 92
imp 18011 18014
imp 18015 92
imp 12199 1889
imp 18017 92
imp 18016 18018
imp 18007 18019
all 18020
all 18021
= 755 813
imp 18023 92
all 18024
imp 18025 92
* 780 130
+ 18027 17
= 18028 813
imp 18029 92
imp 18026 18030
imp 18031 92
= 7 813
imp 18033 92
all 18034
imp 18035 92
+ 13013 1
= 18037 813
imp 18038 92
imp 18036 18039
imp 18040 92
imp 18041 1891
imp 18032 18042
all 18043
all 18044
all 18045
= 1874 1252
imp 18047 92
imp 1872 18048
imp 18049 92
= 1883 1252
imp 18051 92
imp 1882 18052
imp 18053 92
imp 18054 1891
imp 18050 18055
all 18056
all 18057
all 18058
all 18059
spec 1898 285 3457
spec 18060 145 18061
spec 18046 130 18062
spec 18022 5 18063
spec 17998 1 18064
spec 17974 17 18065
mp 17956 18066 3457
mp 17945 18067 3457
mp 1925 3457 3457
intro 18069
intro 18070
mp 17951 18068 18071
intro 18072
dne 18073
subst 17950 5 17 18074 3457
intro 18075
mp 1872 3457 3457
mp 17937 18077 3457
intro 18078
mp 17945 18076 18079
mp 1878 3457 18080
intro 18081
gen 18082
mp 17939 3457 18083
intro 18084
dne 18085
intro 18086
mp 17940 3457 3457
intro 18088
intro 18089
mp 17942 3457 18090
intro 18091
dne 18092
mp 17940 18087 18093
intro 18094
mp 1930 3457 3457
intro 18096
intro 18097
mp 17942 3457 18098
intro 18099
dne 18100
mp 1930 18095 18101
intro 18102
imp 1353 2927
imp 450 17943
imp 18105 92
imp 18104 18106
mp 18105 3457 3457
intro 18108
intro 18109
mp 18107 3457 18110
intro 18111
dne 18112
mp 450 18113 3457
mp 17943 18103 18114
intro 18115
mp 1843 3457 3457
intro 18117
intro 18118
mp 1845 3457 18119
intro 18120
dne 18121
mp 1843 18116 18122
intro 18123
mp 1841 3457 3457
intro 18125
intro 18126
mp 1845 3457 18127
intro 18128
dne 18129
mp 1841 18124 18130
intro 18131
mp 1846 18132 3457
mp 17936 3457 18133
intro 18134
gen 18135
mp 1848 17932 18136
intro 18137
dne 18138
intro 18139
intro 18140
intro 18141
gen 18142
gen 18143
gen 18144
gen 18145
mp 1906 17925 18146
intro 18147
= 285 211
imp 18149 92
all 18150
spec 428 145 3457
= 322 389
imp 18153 92
all 18154
imp 18155 92
= 322 651
imp 18157 92
all 18158
imp 18159 92
imp 8929 335
imp 18160 18161
spec 4183 186 4184
spec 18162 145 18163
imp 115 326
spec 193 0 3457
spec 18165 17 18166
mp 4277 18167 4282
mp 18156 18164 18168
intro 18077
intro 18170
mp 1877 3457 18171
intro 18172
dne 18173
mp 1872 18169 18174
mp 17377 18152 18175
= 145 17
imp 1613 92
imp 18177 18178
imp 18179 92
= 652 6
imp 18181 92
all 18182
imp 18183 92
* 211 145
+ 18185 130
= 18186 602
imp 18187 92
imp 18184 18188
imp 18189 92
* 211 17
+ 18191 5
= 18192 602
imp 18193 92
imp 191 18194
imp 18195 92
= 131 285
imp 18197 92
all 18198
imp 18199 92
= 1506 5
imp 18201 92
all 18202
imp 18203 92
= 8 602
imp 18205 92
all 18206
imp 18207 92
imp 18208 3843
imp 18204 18209
spec 232 145 3457
spec 18210 17 18211
* 6 130
+ 18213 17
= 18214 609
+ 61 145
= 18216 609
imp 18217 454
imp 18215 18218
imp 9048 18219
= 652 389
imp 18221 92
all 18222
imp 18223 92
* 186 5
+ 18225 130
= 18226 780
* 186 1
+ 18228 285
= 18229 780
imp 18230 222
imp 18227 18231
imp 18224 18232
all 18233
= 3390 651
imp 18235 92
all 18236
imp 18237 92
+ 3391 145
= 18239 813
= 677 813
imp 18241 222
imp 18240 18242
imp 18238 18243
all 18244
all 18245
= 659 1252
= 662 1252
imp 18248 222
imp 18247 18249
imp 657 18250
all 18251
all 18252
all 18253
= 659 1514
= 662 1514
imp 18256 222
imp 18255 18257
imp 657 18258
all 18259
all 18260
all 18261
all 18262
spec 671 602 3457
spec 18263 1 18264
spec 18254 5 18265
spec 18246 130 18266
spec 18234 17 18267
spec 18220 145 18268
mp 191 18269 3457
mp 18193 18270 3457
mp 18187 18271 3457
mp 8217 18212 18272
= 3390 186
imp 18274 92
all 18275
imp 18276 92
* 6 285
+ 18278 145
= 18279 609
+ 61 17
= 18281 609
imp 18282 18208
imp 18280 18283
imp 18277 18284
= 3622 389
imp 18286 92
all 18287
imp 18288 92
+ 18225 285
= 18290 780
+ 18228 130
= 18292 780
imp 18293 222
imp 18291 18294
imp 18289 18295
all 18296
= 3659 651
imp 18298 92
all 18299
imp 18300 92
+ 3391 602
= 18302 813
imp 18303 18242
imp 18301 18304
all 18305
all 18306
spec 18254 130 18265
spec 18307 5 18308
spec 18297 145 18309
spec 18285 17 18310
mp 18184 18311 3457
mp 18187 18312 3457
mp 18193 18313 3457
mp 18200 18273 18314
mp 18177 3457 18315
+ 18185 5
= 18186 18317
= 7528 42
imp 18319 18177
= 6103 13
imp 18321 12143
all 18322
spec 46 130 3457
spec 18323 5 18324
spec 18320 18185 18325
= 18279 1
= 609 1
= 18214 18281
subst 2885 145 17 18315 14420
refl 18192
law 18331
subst 18329 17 145 18330 18332
= 1 18214
subst 18334 18192 602 3457 18332
subst 18328 18192 18317 18333 18335
subst 18327 602 18317 18336 3457
mp 18318 18326 18337
mp 1613 18316 18338
intro 18339
intro 18340
mp 18193 3457 3457
intro 18342
intro 18343
mp 18195 3457 18344
intro 18345
dne 18346
mp 18193 18341 18347
intro 18348
mp 191 3457 3457
intro 18350
intro 18351
mp 18195 3457 18352
intro 18353
dne 18354
mp 191 18349 18355
intro 18356
+ 1061 17
= 18358 609
imp 18359 92
imp 5587 18360
imp 18361 92
subst 18362 285 211 3457 3457
mp 18196 18357 18363
intro 18364
mp 18187 3457 3457
intro 18366
intro 18367
mp 18189 3457 18368
intro 18369
dne 18370
mp 18187 18365 18371
intro 18372
mp 18184 3457 3457
intro 18374
intro 18375
mp 18189 3457 18376
intro 18377
dne 18378
mp 18184 18373 18379
intro 18380
+ 13917 145
= 18382 609
imp 18383 92
imp 8872 18384
imp 18385 92
subst 18386 285 211 3457 3457
mp 18190 18381 18387
mp 18180 3457 18388
intro 18389
gen 18390
mp 18151 18176 18391
intro 18392
dne 18393
intro 18394
intro 18395
gen 18396
gen 18397
gen 18398
gen 18399
gen 18400
gen 18401
mp 1899 18148 18402
intro 18403
= 1648 145
imp 18405 92
imp 513 18406
imp 18407 92
imp 18408 92
all 18409
imp 18410 92
imp 18411 92
all 18412
imp 18413 92
imp 335 18414
spec 1660 5 3457
spec 18415 1 18416
mp 335 18417 8433
imp 17676 92
imp 1353 209
imp 1887 92
all 18421
imp 18422 92
imp 450 18423
imp 18424 92
imp 18420 18425
imp 18426 92
imp 18427 92
all 18428
imp 18429 92
spec 18428 5 3457
imp 1846 17863
imp 1887 17768
all 18433
imp 17873 17794
all 18435
all 18436
spec 1857 130 3457
spec 18437 17 18438
spec 18434 5 18439
spec 18432 1 18440
mp 1652 18441 3457
mp 1853 18431 18442
intro 18443
mp 18430 3457 18444
intro 18445
gen 18446
mp 1654 3457 18447
intro 18448
dne 18449
mp 18419 3457 18450
intro 18451
gen 18452
mp 1657 18418 18453
intro 18454
dne 18455
mp 1866 3457 18456
intro 18457
+ 2841 1
= 18459 17
imp 18460 92
imp 469 18461
imp 18462 92
imp 18463 92
all 18464
imp 18465 92
imp 335 18466
imp 18467 92
imp 12598 18468
imp 18469 92
spec 1864 0 3457
mp 335 4170 3457
mp 3940 18472 4201
intro 18473
dne 18474
intro 18475
mp 18467 12619 18476
intro 18477
mp 18470 18471 18478
intro 18479
mp 1866 3457 18480
intro 18481
mp 210 18458 18482
intro 18483
dne 18484
gen 18485
gen 18486
mp 1868 18404 18487
intro 18488
= 322 186
imp 18490 92
all 18491
imp 18492 92
imp 204 335
imp 18493 18494
spec 4183 211 4184
spec 18495 17 18496
spec 18165 1 18166
mp 115 18498 5595
mp 326 18497 18499
mp 1651 3457 17352
intro 18501
dne 18502
mp 513 18500 18503
mp 583 9110 18504
mp 4272 18505 9113
intro 18506
dne 18507
intro 18508
mp 1420 3457 18509
spec 1847 1 3457
mp 1652 18511 3457
intro 18512
intro 18513
mp 1850 18510 18514
intro 18515
intro 18516
gen 18517
gen 18518
gen 18519
gen 18520
mp 1858 18489 18521
intro 18522
+ 130 72
+ 0 73
= 18524 18525
imp 18526 92
all 18527
imp 18528 92
imp 18529 92
all 18530
imp 18531 92
spec 1745 1 3457
spec 1744 5 18533
+ 145 72
= 18535 18525
imp 18536 92
all 18537
imp 18538 92
imp 18539 92
all 18540
imp 18541 92
+ 145 73
= 18524 18543
imp 18544 92
all 18545
imp 18546 92
imp 18547 92
all 18548
imp 18549 92
+ 145 166
+ 285 344
= 18551 18552
imp 18553 92
all 18554
imp 18555 92
imp 18556 92
all 18557
imp 18558 92
+ 285 166
+ 17 344
= 18560 18561
imp 18562 92
all 18563
imp 18564 92
imp 18565 92
all 18566
imp 18567 92
= 18551 18561
imp 18569 92
all 18570
imp 18571 92
imp 18572 92
all 18573
imp 18574 92
imp 18568 18575
imp 18559 18576
+ 285 1779
= 18578 1790
imp 18579 92
all 18580
imp 18581 92
imp 18582 92
all 18583
imp 18584 92
= 18578 1781
imp 18586 92
all 18587
imp 18588 92
imp 18589 92
all 18590
imp 18591 92
imp 1788 18592
imp 18585 18593
all 18594
spec 1777 1 3457
spec 1776 5 18596
spec 18595 17 18597
spec 18577 0 18598
+ 130 73
= 18535 18600
imp 18601 92
all 18602
imp 18603 92
imp 18604 92
all 18605
imp 18606 92
= 1735 18552
imp 18608 92
all 18609
imp 18610 92
imp 18611 92
all 18612
imp 18613 92
imp 18568 18614
spec 1800 1 3457
spec 1799 17 18616
spec 18615 5 18617
+ 285 7569
+ 17 1557
= 18619 18620
imp 18621 92
all 18622
imp 18623 92
imp 18624 92
all 18625
imp 18626 92
imp 18627 18568
imp 5396 18628
= 344 602
imp 18630 92
all 18631
imp 18632 92
+ 130 13002
+ 17 2145
= 18634 18635
imp 18636 92
all 18637
imp 18638 92
imp 18639 92
all 18640
imp 18641 92
imp 18642 1788
imp 18633 18643
all 18644
spec 1810 1 3457
spec 1809 130 18646
spec 18645 17 18647
spec 18629 5 18648
mp 1820 3457 3457
intro 18650
intro 18651
mp 1822 3457 18652
intro 18653
dne 18654
mp 587 3457 3457
intro 18656
intro 18657
mp 1819 18655 18658
intro 18659
dne 18660
mp 587 18649 18661
mp 1756 18662 3457
mp 18607 18618 18663
mp 18550 18599 18664
spec 1813 1 3457
spec 1812 17 18666
mp 1822 3457 7715
intro 18668
dne 18669
mp 506 18667 18670
mp 18542 18665 18671
mp 18532 18534 18672
mp 374 3457 18673
mp 587 3457 18661
imp 1981 506
imp 458 18676
all 18677
imp 18678 92
imp 5396 18679
imp 18680 92
imp 18681 92
imp 16883 18682
mp 18681 3457 3457
intro 18684
intro 18685
mp 18683 3457 18686
intro 18687
dne 18688
mp 18678 3457 3457
intro 18690
intro 18691
mp 18680 18689 18692
intro 18693
dne 18694
spec 18677 1 18695
+ 285 72
= 18697 18525
imp 18698 92
all 18699
imp 18700 92
imp 18701 92
all 18702
imp 18703 92
spec 1744 130 18533
= 18697 18543
imp 18706 92
all 18707
imp 18708 92
imp 18709 92
all 18710
imp 18711 92
+ 602 166
= 18713 18552
imp 18714 92
all 18715
imp 18716 92
imp 18717 92
all 18718
imp 18719 92
= 18713 18561
imp 18721 92
all 18722
imp 18723 92
imp 18724 92
all 18725
imp 18726 92
imp 18568 18727
imp 18720 18728
+ 609 1779
= 18730 1790
imp 18731 92
all 18732
imp 18733 92
imp 18734 92
all 18735
imp 18736 92
= 18730 1781
imp 18738 92
all 18739
imp 18740 92
imp 18741 92
all 18742
imp 18743 92
imp 1788 18744
imp 18737 18745
all 18746
spec 1776 130 18596
spec 18747 17 18748
spec 18729 0 18749
+ 285 73
= 18535 18751
imp 18752 92
all 18753
imp 18754 92
imp 18755 92
all 18756
imp 18757 92
spec 18615 130 18617
= 17559 18635
imp 18760 92
all 18761
imp 18762 92
imp 18763 92
all 18764
imp 18765 92
imp 18766 18568
imp 5175 18767
= 344 609
imp 18769 92
all 18770
imp 18771 92
+ 130 13013
+ 17 5044
= 18773 18774
imp 18775 92
all 18776
imp 18777 92
imp 18778 92
all 18779
imp 18780 92
imp 18781 1788
imp 18772 18782
all 18783
spec 1809 145 18646
spec 18784 17 18785
spec 18768 130 18786
mp 458 18787 3457
+ 145 1557
= 18619 18789
imp 18790 92
all 18791
imp 18792 92
imp 18793 92
all 18794
imp 18795 92
+ 602 13002
= 18797 18635
imp 18798 92
all 18799
imp 18800 92
imp 18801 92
all 18802
imp 18803 92
+ 17 13002
+ 602 2145
= 18805 18806
imp 18807 92
all 18808
imp 18809 92
imp 18810 92
all 18811
imp 18812 92
imp 18804 18813
+ 17 13013
= 18815 17580
imp 18816 92
all 18817
imp 18818 92
imp 18819 92
all 18820
imp 18821 92
imp 18781 18822
all 18823
spec 1800 145 3457
spec 18824 130 18825
spec 18814 17 18826
mp 18796 18827 3457
mp 17556 18788 18828
mp 18758 18759 18829
mp 18712 18750 18830
mp 506 18667 3457
mp 18542 18831 18832
mp 18704 18705 18833
mp 587 18696 18834
mp 458 18835 3457
intro 18836
intro 18837
gen 18838
mp 1825 18675 18839
intro 18840
mp 1828 18674 18841
intro 18842
intro 18843
intro 18844
gen 18845
gen 18846
gen 18847
gen 18848
mp 1837 18523 18849
intro 18850
+ 0 1431
= 1780 18852
imp 18853 92
all 18854
imp 18855 92
imp 18856 92
all 18857
imp 18858 92
+ 17 17709
= 18860 1736
imp 18861 92
all 18862
imp 18863 92
spec 18857 0 3457
+ 5 5892
= 18866 18525
spec 18862 1 3457
= 18860 1
+ 0 166
= 1 18870
= 18870 1
+ 0 1382
spec 3 1382 3457
= 18870 2
refl 18525
law 18876
subst 18875 73 1382 7629 18877
subst 18872 18873 1382 18874 18878
subst 18871 18525 1382 18879 18877
subst 5917 1382 18525 18880 7629
subst 1888 73 18525 18881 14649
add0 5
law 18883
= 18860 25
refl 18866
law 18886
subst 18885 5892 0 5894 18887
subst 18869 9628 5 18884 18888
subst 18869 5 18525 18882 18889
mp 18867 18868 18890
intro 18891
mp 18864 18865 18892
intro 18893
mp 18859 3457 18894
intro 18895
gen 18896
mp 929 3457 18897
intro 18898
dne 18899
intro 18900
gen 18901
gen 18902
mp 1814 18851 18903
intro 18904
+ 130 1557
= 17548 18906
imp 18907 92
all 18908
imp 18909 92
imp 18910 92
all 18911
imp 18912 92
+ 145 2145
= 17559 18914
imp 18915 92
all 18916
imp 18917 92
imp 18918 92
all 18919
imp 18920 92
+ 602 13013
+ 285 5044
= 18922 18923
imp 18924 92
all 18925
imp 18926 92
imp 18927 92
all 18928
imp 18929 92
* 609 439
+ 285 18931
= 18932 18914
imp 18933 92
all 18934
imp 18935 92
spec 18928 72 3457
* 602 72
+ 145 18938
* 602 73
+ 130 18940
= 18939 18941
spec 18934 73 3457
= 18932 1
* 9333 5
+ 145 18945
* 609 130
* 18947 17
+ 285 18948
= 18949 1
+ 285 9333
= 18951 1
= 17548 1
+ 130 17084
* 18947 5
+ 145 18955
= 18956 1
* 17 602
* 1 18958
+ 18959 130
* 609 166
+ 145 18961
= 1 18962
= 18962 1
+ 130 18959
spec 7529 18959 7530
= 18962 146
= 18961 1
* 602 1382
* 609 7584
= 18970 1
* 1 9333
* 5 18947
= 18973 62
spec 12990 17 12991
refl 18972
law 18976
subst 18974 9333 18958 18975 18977
* 10623 17
spec 12998 17 12999
* 1557 17
* 13002 130
= 18982 1061
refl 18981
law 18984
subst 18983 1557 10623 13005 18985
= 1 18982
spec 13012 17 13019
subst 18987 18981 18969 18988 18985
subst 18971 18981 18979 18986 18989
subst 18971 18979 18972 18980 18990
subst 18971 18972 18959 18978 18991
= 18961 2145
refl 18940
law 18994
subst 18993 73 1382 7629 18995
subst 18968 18969 18959 18992 18996
refl 18941
law 18998
subst 18967 18940 18959 18997 18999
subst 18964 18965 18960 18966 19000
subst 18963 18941 18960 19001 18999
= 18956 146
= 18955 1
* 18958 1
* 130 609
* 19006 5
= 19007 1
* 17 10623
* 130 848
= 19010 1
* 1382 602
spec 7643 602 7644
* 73 602
* 166 609
= 19015 10665
refl 19014
law 19017
subst 19016 73 1382 7629 19018
= 1 19015
spec 7655 602 7658
subst 19020 19014 19009 19021 19018
subst 19011 19014 19012 19019 19022
subst 19011 19012 18959 19013 19023
* 17 1557
* 130 13002
= 19026 344
refl 19025
law 19028
subst 19027 1557 10623 13005 19029
* 19006 1
* 130 2145
= 19031 19032
spec 7656 602 7657
spec 19033 1 19034
subst 19008 19025 19009 19030 19035
subst 19008 19009 18959 19024 19036
= 18955 67
refl 17084
law 19039
subst 19038 9333 18958 18975 19040
subst 19004 19005 18959 19037 19041
refl 18954
law 19043
subst 19003 17084 18959 19042 19044
subst 18957 18965 18960 18966 19045
subst 18957 18960 18941 19002 19046
+ 145 67
= 17548 19048
= 1 18947
refl 9333
law 19051
subst 19050 9333 285 3457 19052
refl 1749
law 19054
subst 19049 285 9333 19053 19055
subst 18953 18954 18941 19047 19056
subst 18952 1749 18941 19057 3457
+ 285 1382
= 18949 19059
refl 18946
law 19061
subst 19060 9333 285 3457 19062
subst 18950 1748 18941 19058 19063
* 5 18958
+ 19065 145
= 1 18949
+ 145 19065
spec 6104 19065 6105
= 18949 1347
= 18948 1
* 18958 5
* 19006 17
= 19073 1
* 17 940
* 17 609
* 130 19076
= 19077 1
* 9097 602
= 7633 7663
spec 16303 17 16304
spec 19080 602 19081
* 72 602
* 439 609
= 19084 10665
refl 19083
law 19086
subst 19085 72 9097 16762 19087
= 1 19084
= 1238 7573
spec 7656 5 7657
spec 19090 602 19091
subst 19089 19083 19075 19092 19087
subst 19078 19083 19079 19088 19093
subst 19078 19079 19065 19082 19094
* 17 7569
* 130 12987
= 19097 344
refl 19096
law 19099
subst 19098 7569 940 12992 19100
spec 19033 5 19034
subst 19074 19096 19075 19101 19102
subst 19074 19075 19065 19095 19103
= 18948 1382
refl 18945
law 19106
subst 19105 9333 18958 18975 19107
subst 19071 19072 19065 19104 19108
subst 19070 18945 19065 19109 19062
subst 18950 19068 19066 19069 19110
subst 19067 18946 19066 19111 19062
= 18932 1347
= 18931 1
* 602 9097
* 609 2001
= 19116 1
* 5 9333
* 17 18947
= 19119 73
refl 19118
law 19121
subst 19120 9333 18958 18975 19122
* 940 17
* 19076 1
* 17 2145
= 19125 19126
spec 16303 602 16304
spec 19127 17 19128
* 7569 17
* 12987 130
= 19131 1061
refl 19130
law 19133
subst 19132 7569 940 12992 19134
= 1 19131
* 12987 1
* 609 73
= 19137 19138
spec 13017 5 13018
spec 19139 17 19140
subst 19136 19130 19115 19141 19134
subst 19117 19130 19124 19135 19142
subst 19117 19124 19118 19129 19143
subst 19117 19118 19065 19123 19144
= 18931 2145
refl 18938
law 19147
subst 19146 72 9097 16762 19148
subst 19114 19115 19065 19145 19149
refl 18939
law 19151
subst 19113 18938 19065 19150 19152
subst 18944 19068 19066 19069 19153
subst 18944 19066 18946 19112 19154
subst 18944 18946 18941 19064 19155
mp 18942 18943 19156
intro 19157
mp 18936 18937 19158
intro 19159
mp 18930 3457 19160
intro 19161
gen 19162
mp 1752 3457 19163
intro 19164
dne 19165
mp 18921 3457 19166
intro 19167
gen 19168
mp 1755 3457 19169
intro 19170
dne 19171
mp 18913 3457 19172
intro 19173
gen 19174
mp 1804 3457 19175
intro 19176
dne 19177
intro 19178
intro 19179
gen 19180
gen 19181
gen 19182
gen 19183
mp 1811 18905 19184
intro 19185
spec 17554 1 3457
= 1781 1780
spec 17542 5 3457
+ 145 9226
= 1 19190
refl 1780
law 19192
subst 19191 1780 1781 3457 19193
mp 19188 19189 19194
intro 19195
mp 17544 19187 19196
intro 19197
mp 17556 3457 19198
intro 19199
gen 19200
mp 1784 3457 19201
intro 19202
dne 19203
mp 17547 3457 19204
intro 19205
gen 19206
mp 1787 3457 19207
intro 19208
dne 19209
intro 19210
gen 19211
gen 19212
gen 19213
mp 1801 19186 19214
intro 19215
= 18619 18906
imp 19217 92
all 19218
imp 19219 92
imp 19220 92
all 19221
imp 19222 92
= 18797 18914
imp 19224 92
all 19225
imp 19226 92
imp 19227 92
all 19228
imp 19229 92
+ 609 13013
= 19231 18923
imp 19232 92
all 19233
imp 19234 92
imp 19235 92
all 19236
imp 19237 92
+ 780 15997
+ 602 5121
= 19239 19240
imp 19241 92
all 19242
imp 19243 92
imp 19244 92
all 19245
imp 19246 92
* 780 151
+ 609 19248
= 19249 18923
imp 19250 92
all 19251
imp 19252 92
spec 19245 153 3457
* 609 153
+ 602 19255
* 609 25
+ 145 19257
= 19256 19258
spec 19251 25 3457
= 19249 1
+ 602 18947
+ 19262 13002
* 780 145
+ 609 19264
* 780 17
+ 19265 19266
= 19267 1
+ 285 12987
+ 19269 13002
+ 602 18027
+ 19271 19266
= 19272 1
+ 17559 12987
+ 602 19266
+ 19275 18027
= 19276 1
+ 18914 12987
+ 285 13013
+ 19279 18027
= 19280 1
+ 19076 145
+ 10665 19282
* 780 153
+ 285 19284
= 1 19285
= 19285 1
+ 10665 19076
+ 145 19288
* 130 780
+ 1015 19290
+ 285 19291
= 19292 1
+ 145 19076
+ 10665 19294
+ 285 19290
+ 1015 19296
+ 1015 1
= 19297 19298
spec 6104 19076 6105
refl 19295
law 19301
subst 19299 19294 19282 19300 19302
+ 285 19298
+ 1015 1347
= 19304 19305
+ 602 8
+ 5 1506
= 19307 19308
all 19309
spec 34 145 3457
spec 19310 10665 19311
spec 19306 19076 19312
subst 19293 19295 19283 19303 19313
= 19285 1347
= 19284 1
* 609 42
+ 5 130
* 780 19318
= 19319 1
+ 2145 12987
+ 13013 18027
= 19322 1
+ 10665 12987
+ 1015 18027
= 19325 19298
= 5044 10688
spec 69 609 3457
spec 19327 17 19328
refl 19324
law 19330
subst 19326 12987 19076 19329 19331
+ 1 18027
= 19322 19333
spec 19327 1 19328
refl 19321
law 19336
subst 19334 2145 10665 19335 19337
subst 19323 19324 19288 19332 19338
* 780 8
+ 13013 5044
= 19340 19341
* 813 8
+ 15997 5121
= 19343 19344
all 19345
spec 77 609 3457
spec 19346 1 19347
spec 19342 17 19348
subst 19320 19321 19288 19339 19349
= 19284 5044
spec 11542 1 11543
refl 19257
law 19353
subst 19351 25 42 19352 19354
subst 19316 19317 19288 19350 19355
refl 19258
law 19357
subst 19315 19257 19288 19356 19358
subst 19287 19289 19283 19314 19359
subst 19286 19258 19283 19360 19358
+ 10665 145
+ 19362 19076
+ 1015 285
+ 19364 19290
= 19365 1
+ 19364 1
= 19367 19305
* 17 813
+ 19369 5
+ 19370 1
+ 19369 8
= 19371 19372
all 19373
spec 23 10665 3457
spec 19374 145 19375
spec 19368 19076 19376
subst 19366 19295 19283 19303 19377
+ 19362 12987
+ 19364 18027
= 19380 19367
refl 19379
law 19382
subst 19381 12987 19076 19329 19383
= 19280 19333
= 19279 1
+ 145 10665
spec 6104 10665 6105
= 19279 1347
refl 18914
law 19390
subst 19389 2145 10665 19335 19391
subst 19386 19387 19362 19388 19392
refl 19278
law 19394
subst 19385 18914 19362 19393 19395
subst 19281 19379 19363 19384 19396
subst 19281 19363 19283 19378 19397
subst 19281 19283 19258 19361 19398
= 19276 19333
refl 19274
law 19401
subst 19400 17559 18914 3457 19402
subst 19277 19278 19258 19399 19403
+ 19076 285
+ 848 19405
= 1 19276
+ 848 285
+ 19408 19076
+ 10900 602
+ 19410 19290
= 19411 1
+ 285 19076
+ 848 19413
+ 602 19290
+ 10900 19415
+ 10900 1
= 19416 19417
spec 10723 19076 10724
refl 19414
law 19420
subst 19418 19413 19405 19419 19421
+ 19410 1
+ 10900 1506
= 19423 19424
+ 10903 5
+ 19426 1
+ 10903 8
= 19427 19428
all 19429
spec 23 848 3457
spec 19430 285 19431
spec 19425 19076 19432
subst 19412 19414 19406 19422 19433
+ 19408 12987
+ 19410 18027
= 19436 19423
refl 19435
law 19438
subst 19437 12987 19076 19329 19439
= 19275 1
+ 285 848
spec 10723 848 10724
= 19275 1506
spec 19327 5 19328
refl 17559
law 19446
subst 19444 13002 848 19445 19447
subst 19441 19442 19408 19443 19448
subst 19400 17559 19408 19449 19402
subst 19277 19435 19409 19440 19450
subst 19277 19409 19406 19434 19451
subst 19407 19274 19406 19452 19402
+ 19405 848
+ 19290 602
+ 19455 10900
= 19456 1
+ 19076 19408
+ 19290 19417
+ 19290 1
+ 10900 19460
= 19459 19461
* 145 813
+ 19463 8
+ 19463 1
+ 5 19465
= 19464 19466
all 19467
spec 34 19076 3457
spec 19468 848 19469
spec 19462 285 19470
+ 19076 19442
+ 602 10900
+ 19290 19473
= 19474 19460
refl 19472
law 19476
subst 19475 19442 19408 19443 19477
+ 19455 1
+ 19290 1506
= 19479 19480
+ 19463 5
+ 19482 1
= 19483 19464
all 19484
spec 23 19076 3457
spec 19485 285 19486
spec 19481 848 19487
subst 19457 19472 19458 19478 19488
subst 19457 19458 19406 19471 19489
+ 19405 13002
+ 19455 19266
= 19492 19479
refl 19491
law 19494
subst 19493 13002 848 19445 19495
+ 1 19266
= 19272 19497
= 19271 1
= 19271 1506
refl 19269
law 19501
subst 19500 12987 19076 19329 19502
subst 19499 19413 19405 19419 19503
refl 19270
law 19505
subst 19498 19269 19405 19504 19506
subst 19273 19491 19454 19496 19507
subst 19273 19454 19406 19490 19508
subst 19273 19406 19274 19453 19509
subst 19273 19274 19258 19404 19510
= 19267 19497
refl 19263
law 19513
subst 19512 19262 19269 3457 19514
subst 19268 19270 19258 19511 19515
+ 19006 602
+ 848 19517
= 1 19267
+ 19517 848
* 145 780
+ 19521 609
+ 19522 10900
= 19523 1
+ 848 602
+ 19006 19525
+ 19521 19417
+ 19521 1
+ 10900 19528
= 19527 19529
* 285 813
+ 19531 8
+ 19531 1
+ 5 19533
= 19532 19534
all 19535
spec 34 19006 3457
spec 19536 848 19537
spec 19530 602 19538
+ 602 848
+ 19006 19540
+ 609 10900
+ 19521 19542
= 19543 19528
+ 1 609
= 2100 19545
spec 15 602 3457
spec 19546 848 19547
refl 19541
law 19549
subst 19544 19540 19525 19548 19550
+ 19522 1
+ 19521 2100
= 19552 19553
+ 19531 5
+ 19555 1
= 19556 19532
all 19557
spec 23 19006 3457
spec 19558 602 19559
spec 19554 848 19560
subst 19524 19541 19526 19551 19561
subst 19524 19526 19518 19539 19562
+ 19517 13002
+ 19522 19266
= 19565 19552
refl 19564
law 19567
subst 19566 13002 848 19445 19568
= 19265 1
+ 602 19006
spec 19546 19006 19547
= 19265 2100
spec 19327 130 19328
refl 19262
law 19575
subst 19573 18947 19006 19574 19576
subst 19570 19571 19517 19572 19577
subst 19512 19262 19517 19578 19514
subst 19268 19564 19520 19569 19579
subst 19268 19520 19518 19563 19580
subst 19519 19263 19518 19581 19514
+ 848 19006
+ 602 19583
+ 10900 19521
+ 609 19585
= 19586 1
+ 848 19571
+ 609 19521
+ 10900 19589
= 19590 19417
refl 19588
law 19592
subst 19591 19571 19517 19572 19593
+ 609 19417
+ 10900 2100
= 19595 19596
+ 780 8
+ 5 4998
= 19598 19599
all 19600
spec 34 602 3457
spec 19601 848 19602
spec 19597 19006 19603
subst 19587 19588 19518 19594 19604
= 19249 2100
= 19248 1
* 609 19318
* 780 6094
= 19609 1
+ 13002 18947
+ 19266 19264
= 19612 1
+ 848 18947
+ 10900 19264
= 19615 19417
refl 19614
law 19617
subst 19616 18947 19006 19574 19618
+ 1 19264
= 19612 19620
refl 19611
law 19622
subst 19621 13002 848 19445 19623
subst 19613 19614 19583 19619 19624
* 780 25
+ 19266 5044
= 19626 19627
spec 19346 5 19347
spec 19628 130 19629
subst 19610 19611 19583 19625 19630
= 19248 5044
spec 7529 5 7530
refl 19255
law 19634
subst 19632 153 19318 19633 19635
subst 19607 19608 19583 19631 19636
refl 19256
law 19638
subst 19606 19255 19583 19637 19639
subst 19261 19584 19518 19605 19640
subst 19261 19518 19263 19582 19641
subst 19261 19263 19258 19516 19642
mp 19259 19260 19643
intro 19644
mp 19253 19254 19645
intro 19646
mp 19247 3457 19647
intro 19648
gen 19649
mp 18917 3457 19650
intro 19651
dne 19652
mp 19238 3457 19653
intro 19654
gen 19655
mp 18920 3457 19656
intro 19657
dne 19658
mp 19230 3457 19659
intro 19660
gen 19661
mp 1752 3457 19662
intro 19663
dne 19664
mp 19223 3457 19665
intro 19666
gen 19667
mp 1755 3457 19668
intro 19669
dne 19670
intro 19671
intro 19672
gen 19673
gen 19674
gen 19675
gen 19676
mp 1778 19216 19677
intro 19678
+ 130 164
= 1431 19680
imp 19681 92
all 19682
imp 19683 92
= 1431 164
imp 19685 92
all 19686
imp 19687 92
+ 145 5
= 1286 19689
imp 19690 92
all 19691
imp 19692 92
imp 19693 5171
imp 1290 19694
= 1557 18
imp 19696 92
all 19697
imp 19698 92
imp 19699 5442
imp 1600 19700
all 19701
spec 1733 130 3457
spec 19702 17 19703
spec 19695 166 19704
= 166 166
spec 19686 5 3457
refl 166
law 19708
mp 19706 19707 19709
intro 19710
mp 19688 19705 19711
= 344 1735
spec 19682 1 3457
= 1 19680
refl 1735
law 19716
subst 19715 1735 1736 3457 19717
+ 0 1779
= 1 19719
= 19719 1
+ 0 1061
spec 3 1061 3457
= 19719 2
refl 1736
law 19725
subst 19724 344 1061 7608 19726
subst 19721 19722 1061 19723 19727
subst 19720 1736 1061 19728 19726
subst 12724 1061 1736 19729 7608
subst 12724 1736 1735 19718 19730
mp 19713 19714 19731
intro 19732
mp 19684 19712 19733
mp 1805 3457 19734
intro 19735
gen 19736
mp 1739 3457 19737
intro 19738
dne 19739
mp 348 3457 19740
intro 19741
gen 19742
mp 1742 3457 19743
intro 19744
dne 19745
intro 19746
gen 19747
gen 19748
mp 1746 19679 19749
intro 19750
+ 5 17
= 344 19752
imp 19753 92
all 19754
imp 19755 92
= 1431 17
imp 19757 92
all 19758
imp 19759 92
= 1431 18
imp 19761 92
all 19762
imp 19763 92
imp 19764 1435
imp 19760 19765
= 1286 18
imp 19767 92
all 19768
imp 19769 92
imp 19770 1290
imp 1394 19771
all 19772
spec 1728 17 3457
spec 19773 1 19774
spec 19766 5 19775
mp 934 19776 3457
spec 17827 1 17828
subst 1435 8 13 19778 3457
mp 19756 19777 19779
intro 19780
intro 19781
gen 19782
gen 19783
gen 19784
mp 1734 19751 19785
intro 19786
= 1431 2199
imp 19788 92
all 19789
= 1286 130
imp 19791 92
all 19792
imp 19793 92
+ 6023 1
= 19795 145
imp 19796 92
all 19797
imp 19798 92
subst 1600 0 17 9113 14272
intro 19800
= 131 0
imp 19802 92
all 19803
imp 19804 92
spec 1636 17 3457
+ 0 145
= 6110 19807
imp 19808 92
all 19809
imp 19810 92
+ 19689 1
+ 0 5
= 19812 19813
imp 19814 92
all 19815
imp 19816 92
= 146 0
imp 19818 92
all 19819
imp 19820 92
imp 19817 19821
+ 565 1
= 19823 18
imp 19824 92
all 19825
imp 19826 92
imp 19827 14627
all 19828
spec 184 17 3457
spec 19829 0 19830
spec 19822 130 19831
= 19795 19807
imp 19833 92
all 19834
imp 19835 92
= 6124 15123
imp 19837 92
all 19838
imp 19839 92
+ 15123 1
= 19841 5
imp 19842 92
all 19843
imp 19844 92
imp 19845 6128
imp 19840 19846
+ 0 130
+ 285 602
+ 19849 1
= 19850 17
imp 19851 92
all 19852
imp 19853 92
= 19850 5
imp 19855 92
all 19856
imp 19857 92
imp 126 19858
imp 19854 19859
all 19860
spec 143 6144 3457
spec 19861 2199 19862
spec 19847 19848 19863
mp 6114 19864 7535
= 146 19807
imp 19866 92
all 19867
imp 19868 92
= 19841 285
imp 19870 92
all 19871
imp 19872 92
imp 8082 19845
imp 19873 19874
+ 602 285
+ 19876 1
= 19877 17
imp 19878 92
all 19879
imp 19880 92
= 19877 5
imp 19882 92
all 19883
imp 19884 92
imp 126 19885
imp 19881 19886
all 19887
spec 143 2199 3457
spec 19888 130 19889
spec 19875 19848 19890
mp 19799 19891 3457
= 130 19848
imp 3802 8082
spec 128 130 3457
spec 19894 19848 19895
= 1 19807
spec 3 130 3457
refl 19848
law 19899
subst 19897 19848 130 19898 19900
mp 19893 19896 19901
mp 19869 19892 19902
mp 19836 19865 19903
mp 19811 19832 19904
mp 19805 19806 19905
mp 1236 19801 19906
intro 19907
= 17966 145
imp 19909 92
all 19910
imp 19911 92
= 19795 1747
imp 19913 92
all 19914
imp 19915 92
= 19841 9333
imp 19917 92
all 19918
imp 19919 92
= 9334 5
imp 19921 92
all 19922
imp 19923 92
imp 19924 19845
imp 19920 19925
spec 19888 1431 19889
spec 19926 130 19927
= 2199 1431
= 6023 1
imp 19930 19845
spec 128 2199 3457
spec 19931 1431 19932
subst 10339 1431 2199 3457 10288
mp 19929 19933 19934
mp 19916 19928 19935
= 9227 145
imp 19937 92
all 19938
imp 19939 92
= 17966 9226
imp 19941 92
all 19942
imp 19943 92
= 9334 12978
imp 19945 92
all 19946
imp 19947 92
+ 12978 1
= 19949 5
imp 19950 92
all 19951
imp 19952 92
imp 19953 19924
imp 19948 19954
+ 18947 1
= 19956 17
imp 19957 92
all 19958
imp 19959 92
= 19956 5
imp 19961 92
all 19962
imp 19963 92
imp 126 19964
imp 19960 19965
all 19966
spec 143 1431 3457
spec 19967 1779 19968
spec 19955 130 19969
= 1506 602
imp 19971 92
all 19972
imp 19973 92
= 9334 7569
imp 19975 92
all 19976
imp 19977 92
imp 126 19978
imp 19974 19979
= 2100 609
imp 19981 92
all 19982
imp 19983 92
+ 12987 1
= 19985 13002
imp 19986 92
all 19987
imp 19988 92
imp 126 19989
imp 19984 19990
all 19991
= 4998 130
imp 19993 92
all 19994
imp 19995 92
+ 19266 1
= 19997 166
imp 19998 92
all 19999
imp 20000 92
imp 126 20001
imp 19996 20002
all 20003
all 20004
spec 175 145 3457
spec 20005 145 20006
spec 19992 1 20007
spec 19980 5 20008
spec 110 145 3457
mp 9321 20009 20010
imp 378 370
spec 224 5 3457
spec 20012 1 20013
mp 218 20014 3457
mp 222 20011 20015
mp 19944 19970 20016
= 1779 130
= 9226 1
imp 20019 19953
spec 128 1779 3457
spec 20020 130 20021
mp 20018 20022 3457
mp 19940 20017 20023
mp 19912 19936 20024
mp 19799 19908 20025
mp 19794 3457 20026
intro 20027
= 1557 145
imp 20029 92
all 20030
imp 20031 92
spec 20030 1 3457
= 17540 6023
+ 1 7569
= 20035 7528
= 7569 145
imp 20036 20037
+ 1 12987
= 20039 13
= 12987 5
imp 20040 20041
all 20042
spec 46 1286 3457
spec 20043 130 20044
spec 20038 145 20045
= 18619 1
+ 9226 1286
+ 12978 7569
= 20049 1
* 285 25
* 602 153
= 20052 1
= 20052 1557
refl 20051
law 20055
subst 20054 25 5 3457 20056
subst 20053 1747 6023 3457 20057
= 1 20052
* 602 131
+ 12978 1557
= 20060 20061
* 609 8
+ 13002 2145
= 20063 20064
all 20065
spec 77 285 3457
spec 20066 17 20067
spec 20062 1 20068
subst 20059 20051 20048 20069 20056
subst 20050 20051 6023 20058 20070
= 18619 20035
= 1 12978
refl 9226
law 20074
subst 20073 9226 145 3457 20075
refl 17540
law 20077
subst 20072 145 9226 20076 20078
subst 20047 20048 6023 20071 20079
mp 20034 20046 20080
mp 19791 20033 20081
intro 20082
mp 20032 3457 20083
intro 20084
gen 20085
mp 125 3457 20086
intro 20087
dne 20088
mp 19794 3457 20089
intro 20090
mp 218 20028 20091
intro 20092
dne 20093
mp 19794 3457 20094
intro 20095
gen 20096
mp 19790 3457 20097
intro 20098
dne 20099
mp 19760 3457 20100
intro 20101
gen 20102
mp 347 3457 20103
intro 20104
dne 20105
intro 20106
intro 20107
gen 20108
gen 20109
gen 20110
mp 1729 19787 20111
intro 20112
mp 1704 3457 3457
intro 20114
intro 20115
mp 1706 3457 20116
intro 20117
dne 20118
mp 1703 20119 8474
intro 20120
dne 20121
mp 374 3457 20122
mp 1706 3457 7715
intro 20124
dne 20125
mp 506 3457 20126
imp 587 506
imp 458 20128
all 20129
imp 20130 92
imp 8460 20131
imp 20132 92
imp 20133 92
imp 16883 20134
mp 20133 3457 3457
intro 20136
intro 20137
mp 20135 3457 20138
intro 20139
dne 20140
mp 20130 3457 3457
intro 20142
intro 20143
mp 20132 20141 20144
intro 20145
dne 20146
spec 20129 1 20147
mp 587 20148 3457
mp 506 20149 3457
intro 20150
intro 20151
gen 20152
mp 1710 20127 20153
intro 20154
mp 1713 20123 20155
intro 20156
intro 20157
gen 20158
gen 20159
gen 20160
mp 1720 20113 20161
intro 20162
imp 1675 92
all 20164
imp 20165 92
imp 17755 92
all 20167
imp 20168 92
spec 20167 1 3457
imp 1846 17755
imp 1887 17780
all 20172
imp 17873 17806
all 20174
all 20175
spec 1679 130 3457
spec 20176 17 20177
spec 20173 5 20178
spec 20171 1 20179
mp 1652 20180 3457
mp 1675 20170 20181
intro 20182
mp 20169 3457 20183
intro 20184
gen 20185
mp 1654 3457 20186
intro 20187
dne 20188
mp 20166 3457 20189
intro 20190
gen 20191
mp 1657 18418 20192
intro 20193
dne 20194
mp 1696 3457 20195
intro 20196
= 5 5
imp 209 20198
+ 62 17
= 20200 17
imp 20201 92
all 20202
imp 20203 92
imp 20204 92
imp 204 20205
imp 20206 92
imp 335 20207
imp 20208 92
imp 20199 20209
imp 20210 92
spec 1694 5 3457
intro 4860
mp 20199 3457 20213
mp 20208 20214 18476
intro 20215
mp 20211 20212 20216
intro 20217
mp 1696 3457 20218
intro 20219
mp 210 20197 20220
intro 20221
dne 20222
gen 20223
gen 20224
mp 1698 20163 20225
intro 20226
mp 1663 3457 18509
mp 513 3457 18503
spec 1666 5 3457
mp 1651 3457 17888
intro 20231
dne 20232
mp 1649 20230 20233
intro 20234
mp 1668 20229 20235
intro 20236
intro 20237
mp 1672 20228 20238
intro 20239
intro 20240
gen 20241
gen 20242
gen 20243
gen 20244
mp 1680 20227 20245
intro 20246
spec 428 1 3457
mp 335 20248 3457
imp 17670 92
all 20250
imp 20251 92
imp 17683 92
all 20253
imp 20254 92
subst 1625 5 211 3457 4860
+ 18228 5
= 20257 145
imp 20258 92
all 20259
imp 20260 92
imp 20261 92
imp 5559 20262
imp 20263 92
imp 20264 92
all 20265
spec 406 1 3457
spec 405 17 20267
+ 3391 1
= 20269 285
imp 20270 92
imp 17332 20271
imp 20272 92
imp 20273 92
all 20274
imp 20275 92
imp 20276 92
all 20277
imp 20278 92
= 7 653
imp 20280 92
all 20281
imp 20282 92
+ 658 1
= 20284 602
imp 20285 92
imp 20283 20286
imp 20287 92
imp 20288 92
all 20289
imp 20290 92
imp 20291 92
all 20292
imp 20293 92
spec 20292 1 3457
imp 676 20259
imp 20296 92
spec 20274 5 3457
mp 676 3457 3457
mp 20258 20299 3457
intro 20300
mp 20297 20298 20301
intro 20302
mp 20276 20295 20303
intro 20304
mp 20294 3457 20305
intro 20306
gen 20307
mp 20260 3457 20308
intro 20309
dne 20310
intro 20311
mp 20261 3457 3457
intro 20313
intro 20314
mp 20263 3457 20315
intro 20316
dne 20317
mp 20261 20312 20318
intro 20319
mp 5559 3457 3457
intro 20321
intro 20322
mp 20263 3457 20323
intro 20324
dne 20325
mp 5559 20320 20326
intro 20327
mp 20264 20328 3457
mp 20279 3457 20329
intro 20330
gen 20331
mp 20266 20268 20332
intro 20333
dne 20334
subst 20255 211 5 20256 20335
mp 20252 3457 20336
intro 20337
gen 20338
mp 214 20249 20339
intro 20340
dne 20341
intro 20342
gen 20343
gen 20344
mp 1661 20247 20345
intro 20346
mp 105 3457 17182
mp 95 3457 8535
gen 12642
mp 1640 20349 20350
intro 20351
mp 1643 20348 20352
intro 20353
gen 20354
mp 1647 20347 20355
intro 20356
spec 232 1 3457
spec 231 0 20358
mp 1635 20359 3457
mp 115 20360 5595
intro 20361
gen 20362
mp 1637 20357 20363
intro 20364
imp 2177 2139
imp 20366 92
imp 20367 92
all 20368
imp 20369 92
imp 20370 2153
imp 20371 92
imp 20372 92
imp 2303 20373
imp 20374 92
imp 20375 92
imp 2162 20376
imp 20377 92
imp 6163 2305
imp 20379 92
imp 20380 92
all 20381
imp 20382 92
imp 20383 2313
imp 20384 92
imp 20385 92
imp 12064 20386
imp 20387 92
imp 20388 92
imp 6148 20389
imp 20390 92
imp 20391 4680
imp 20378 20392
imp 12198 4141
imp 15205 20394
all 20395
all 20396
spec 12248 5 12277
spec 20397 1 20398
spec 14744 130 20399
spec 20393 17 20400
mp 1612 20401 3457
mp 1573 20402 3457
mp 3331 3457 20403
intro 20404
gen 20405
mp 1623 3457 20406
intro 20407
dne 20408
intro 20409
gen 20410
intro 20411
gen 20412
gen 20413
gen 20414
gen 20415
mp 1632 20365 20416
intro 20417
imp 1510 92
= 8 285
imp 20420 92
all 20421
imp 20422 92
imp 20423 3802
imp 8082 20424
spec 232 130 3457
spec 20425 5 20426
imp 1544 1981
all 20428
imp 20429 1332
imp 1332 20429
imp 20431 92
imp 20430 20432
imp 1589 1590
all 20434
imp 2177 2304
all 20436
imp 6163 2372
all 20438
imp 20439 8217
imp 8217 20439
imp 20441 92
imp 20440 20442
imp 20443 92
imp 2187 20444
imp 20437 20445
imp 2099 20446
imp 2086 20447
imp 5034 3306
all 20449
imp 12106 2090
all 20451
imp 20452 8234
imp 8234 20452
imp 20454 92
imp 20453 20455
imp 20456 92
imp 5049 20457
imp 20450 20458
imp 3313 20459
imp 5043 20460
all 20461
imp 12162 587
all 20463
imp 20464 6048
imp 6048 20464
imp 20466 92
imp 20465 20467
imp 20468 92
imp 5126 20469
imp 8296 20470
imp 1237 20471
imp 5120 20472
all 20473
all 20474
imp 6561 1283
all 20476
imp 6463 587
all 20478
imp 20479 1332
imp 1332 20479
imp 20481 92
imp 20480 20482
imp 20483 92
imp 6482 20484
imp 20477 20485
imp 1237 20486
imp 6475 20487
all 20488
all 20489
all 20490
spec 1345 285 3457
spec 20491 130 20492
spec 20475 145 20493
spec 20462 5 20494
spec 20448 1 20495
= 2100 5
imp 20497 92
all 20498
imp 20499 92
imp 20500 92
imp 20501 17987
spec 649 285 3457
spec 20502 54 20503
mp 20419 20504 3457
mp 1555 20496 20505
mp 1556 20506 3457
imp 2321 20437
imp 12142 20450
all 20509
imp 5137 8296
all 20511
all 20512
spec 1452 285 3457
spec 20513 145 20514
spec 20510 5 20515
spec 20508 1 20516
mp 1612 20517 3457
mp 20435 20507 20518
imp 2321 2312
imp 12142 5242
all 20521
imp 5137 5128
all 20523
all 20524
spec 1457 285 3457
spec 20525 145 20526
spec 20522 5 20527
spec 20520 1 20528
mp 1612 20529 3457
mp 1555 20530 20505
mp 1556 20531 3457
mp 1601 20519 20532
mp 20430 3457 3457
intro 20534
intro 20535
mp 20433 20533 20536
intro 20537
dne 20538
imp 20391 20439
imp 5034 2090
all 20541
imp 12142 20542
all 20543
imp 5111 587
all 20545
imp 5137 20546
all 20547
all 20548
spec 1464 285 3457
spec 20549 145 20550
spec 20544 130 20551
spec 20540 17 20552
mp 1573 20553 3457
mp 20429 20539 20554
mp 1332 20427 20555
imp 1589 1981
all 20557
imp 20558 17235
imp 17235 20558
imp 20560 92
imp 20559 20561
imp 1544 1545
all 20563
imp 6163 2304
all 20565
imp 2177 2372
all 20567
imp 20568 18200
imp 18200 20568
imp 20570 92
imp 20569 20571
imp 20572 92
imp 2187 20573
imp 20566 20574
imp 2099 20575
imp 2086 20576
imp 7116 2090
all 20578
imp 20579 1332
imp 1332 20579
imp 20581 92
imp 20580 20582
imp 20583 92
imp 5049 20584
imp 20450 20585
imp 3313 20586
imp 5043 20587
all 20588
imp 7187 587
all 20590
imp 20591 14627
imp 14627 20591
imp 20593 92
imp 20592 20594
imp 20595 92
imp 5126 20596
imp 8296 20597
imp 1237 20598
imp 5120 20599
all 20600
all 20601
spec 20491 5 20492
spec 20602 145 20603
spec 20589 130 20604
spec 20577 17 20605
mp 1555 20606 20505
mp 1556 20607 3457
imp 20391 20566
spec 20510 130 20515
spec 20609 17 20610
mp 1573 20611 3457
mp 20564 20608 20612
imp 20391 2312
spec 20522 130 20527
spec 20614 17 20615
mp 1573 20616 3457
mp 1555 20617 20505
mp 1556 20618 3457
mp 1562 20613 20619
mp 20559 3457 3457
intro 20621
intro 20622
mp 20562 20620 20623
intro 20624
dne 20625
imp 2321 20568
spec 20544 5 20551
spec 20627 1 20628
mp 1612 20629 3457
mp 20558 20626 20630
mp 17235 20556 20631
mp 1613 3457 20632
intro 20633
imp 14379 1236
imp 14294 1418
all 20636
spec 1499 285 3457
spec 20637 5 20638
spec 20635 1 20639
imp 209 1236
= 1382 5
imp 20642 92
imp 2177 20643
imp 20644 92
imp 20645 92
all 20646
imp 20647 92
imp 210 2150
imp 2086 20649
imp 20650 92
imp 20648 20651
imp 20652 92
imp 20653 92
imp 20641 20654
imp 20655 92
imp 20656 92
imp 2162 20657
imp 20658 92
subst 20659 145 0 3457 3457
mp 11581 20640 20660
subst 1625 5 0 20661 4860
imp 17177 92
imp 1544 20663
imp 20664 92
imp 20665 92
all 20666
imp 20667 92
imp 1484 1562
imp 1555 20669
imp 20670 92
imp 20668 20671
imp 20672 92
imp 20673 92
imp 14312 20674
imp 20675 92
imp 20676 92
imp 1511 20677
imp 20678 92
imp 6163 1474
imp 20680 92
imp 20681 92
all 20682
imp 20683 92
imp 20684 11485
imp 20685 92
imp 20686 92
imp 11453 20687
imp 20688 92
imp 20689 92
imp 6148 20690
imp 20691 92
imp 20692 1512
spec 20637 130 20638
spec 20693 17 20694
imp 209 1512
= 7590 5
imp 20697 92
imp 6163 20698
imp 20699 92
imp 20700 92
all 20701
imp 20702 92
= 2145 145
imp 20704 92
all 20705
imp 20706 92
imp 20707 92
imp 210 20708
imp 2086 20709
imp 20710 92
imp 20703 20711
imp 20712 92
imp 20713 92
imp 20696 20714
imp 20715 92
imp 20716 92
imp 6148 20717
imp 20718 92
subst 20719 145 0 3457 3457
mp 20679 20695 20720
subst 3802 0 5 20662 20721
mp 1613 3457 20722
intro 20723
mp 1556 20634 20724
intro 20725
dne 20726
mp 1613 3457 20727
intro 20728
imp 2321 2162
imp 12142 5003
all 20731
imp 5137 5080
all 20733
all 20734
spec 1504 285 3457
spec 20735 145 20736
spec 20732 5 20737
spec 20730 1 20738
mp 1612 20739 3457
mp 1510 20740 3457
subst 1625 5 0 20741 4860
imp 20391 6148
spec 20732 130 20737
spec 20743 17 20744
mp 1573 20745 3457
mp 1510 20746 3457
subst 3802 0 5 20742 20747
mp 1613 3457 20748
intro 20749
mp 20419 20729 20750
intro 20751
dne 20752
intro 20753
intro 20754
gen 20755
gen 20756
gen 20757
gen 20758
gen 20759
gen 20760
mp 1621 20418 20761
intro 20762
mp 1417 3457 3457
intro 20764
mp 1438 3457 3457
intro 20766
intro 20767
mp 1440 3457 20768
intro 20769
dne 20770
mp 1438 20765 20771
intro 20772
mp 1426 3457 3457
intro 20774
intro 20775
mp 1440 3457 20776
intro 20777
dne 20778
mp 1426 20773 20779
intro 20780
mp 1441 3457 3457
intro 20782
intro 20783
mp 1443 3457 20784
intro 20785
dne 20786
mp 1441 20781 20787
intro 20788
mp 1443 3457 13112
intro 20790
dne 20791
mp 1420 20789 20792
intro 20793
mp 1444 3457 3457
intro 20795
intro 20796
mp 1446 3457 20797
intro 20798
dne 20799
mp 1444 20794 20800
intro 20801
mp 1419 3457 3457
intro 20803
intro 20804
mp 1446 3457 20805
intro 20806
dne 20807
mp 1419 20802 20808
intro 20809
mp 1447 20810 3457
intro 20811
intro 20812
gen 20813
gen 20814
gen 20815
gen 20816
mp 1505 20763 20817
intro 20818
mp 1471 3457 4285
intro 20820
mp 1487 3457 3457
intro 20822
intro 20823
mp 1489 3457 20824
intro 20825
dne 20826
mp 1487 20821 20827
intro 20828
mp 1479 3457 3457
intro 20830
intro 20831
mp 1489 3457 20832
intro 20833
dne 20834
mp 1479 20829 20835
intro 20836
mp 1490 3457 3457
intro 20838
intro 20839
mp 1492 3457 20840
intro 20841
dne 20842
mp 1490 20837 20843
intro 20844
mp 1472 3457 3457
intro 20846
intro 20847
mp 1492 3457 20848
intro 20849
dne 20850
mp 1472 20845 20851
intro 20852
mp 1493 3457 3457
intro 20854
intro 20855
mp 1495 3457 20856
intro 20857
dne 20858
mp 1493 20853 20859
intro 20860
mp 1470 3457 3457
intro 20862
intro 20863
mp 1495 3457 20864
intro 20865
dne 20866
mp 1470 20861 20867
intro 20868
mp 1496 20869 3457
intro 20870
gen 20871
gen 20872
gen 20873
mp 1500 20819 20874
intro 20875
spec 585 5 3457
imp 1381 1383
imp 1573 20878
imp 6163 2139
imp 20880 92
imp 20881 92
all 20882
imp 20883 92
imp 20884 2153
imp 20885 92
imp 20886 92
imp 12064 20887
imp 20888 92
imp 20889 92
imp 6148 20890
imp 20891 92
imp 1544 1590
imp 20892 20893
all 20894
imp 5494 5433
imp 20896 92
imp 20897 92
all 20898
imp 20899 92
imp 20900 15184
imp 20901 92
imp 20902 92
imp 4782 20903
imp 20904 92
imp 20905 92
imp 5480 20906
imp 20907 92
imp 2339 2304
imp 20908 20909
all 20910
all 20911
imp 5288 1384
imp 20913 92
imp 20914 92
all 20915
imp 20916 92
= 5121 17
imp 20918 92
all 20919
imp 20920 92
imp 20921 92
imp 1390 20922
imp 5120 20923
imp 20924 92
imp 20917 20925
imp 20926 92
imp 20927 92
imp 1354 20928
imp 20929 92
imp 20930 92
imp 5274 20931
imp 20932 92
imp 20933 8245
all 20934
all 20935
all 20936
spec 1412 145 3457
spec 20937 130 20938
spec 20912 17 20939
spec 20895 5 20940
spec 20879 1 20941
mp 1406 20942 3457
mp 1227 20943 3457
mp 1283 20877 20944
intro 20945
intro 20946
gen 20947
intro 20948
gen 20949
gen 20950
gen 20951
gen 20952
mp 1465 20876 20953
intro 20954
mp 1430 3457 3457
mp 1237 20956 3457
intro 20957
mp 1438 20958 20771
intro 20959
mp 1426 20960 20779
intro 20961
mp 1441 20962 20787
intro 20963
mp 1420 20964 20792
intro 20965
mp 1444 20966 20800
intro 20967
mp 1419 20968 20808
intro 20969
mp 1447 20970 3457
intro 20971
intro 20972
intro 20973
gen 20974
gen 20975
gen 20976
gen 20977
mp 1458 20955 20978
intro 20979
intro 20944
gen 20981
intro 20982
gen 20983
gen 20984
gen 20985
gen 20986
mp 1453 20980 20987
intro 20988
= 9097 145
imp 1357 1202
imp 20991 92
imp 20992 92
imp 265 20993
imp 20994 92
imp 20995 92
all 20996
imp 20997 92
imp 20998 92
all 20999
imp 21000 92
imp 1533 10786
imp 21002 92
imp 21003 92
imp 265 21004
imp 21005 92
imp 21006 92
all 21007
imp 21008 92
imp 21009 92
all 21010
imp 21011 92
imp 1544 122
imp 21012 21013
imp 6152 16157
imp 21015 92
imp 21016 92
imp 265 21017
imp 21018 92
imp 21019 92
all 21020
imp 21021 92
imp 21022 92
all 21023
imp 21024 92
imp 6163 122
imp 21025 21026
all 21027
imp 5034 122
imp 10380 21029
all 21030
all 21031
spec 1101 285 3457
spec 21032 130 21033
spec 21028 1 21034
spec 21014 5 21035
mp 1381 21036 3457
mp 21001 21037 3457
subst 1545 1 5 21038 3457
intro 21039
mp 1383 3457 3457
intro 21041
intro 21042
mp 1385 3457 21043
intro 21044
dne 21045
mp 1383 21040 21046
intro 21047
mp 1381 3457 3457
intro 21049
intro 21050
mp 1385 3457 21051
intro 21052
dne 21053
mp 1381 21048 21054
intro 21055
mp 1386 21056 3457
mp 20990 3457 21057
intro 21058
gen 21059
mp 1388 3457 21060
intro 21061
dne 21062
intro 21063
mp 1397 3457 3457
intro 21065
intro 21066
mp 1399 3457 21067
intro 21068
dne 21069
mp 1397 21064 21070
intro 21071
mp 1389 3457 3457
intro 21073
intro 21074
mp 1399 3457 21075
intro 21076
dne 21077
mp 1389 21072 21078
intro 21079
mp 1400 3457 3457
intro 21081
intro 21082
mp 1402 3457 21083
intro 21084
dne 21085
mp 1400 21080 21086
intro 21087
mp 1354 3457 3457
intro 21089
intro 21090
mp 1402 3457 21091
intro 21092
dne 21093
mp 1354 21088 21094
intro 21095
mp 1403 3457 3457
intro 21097
intro 21098
mp 1405 3457 21099
intro 21100
dne 21101
mp 1403 21096 21102
intro 21103
mp 1352 3457 3457
intro 21105
intro 21106
mp 1405 3457 21107
intro 21108
dne 21109
mp 1352 21104 21110
intro 21111
mp 1406 21112 3457
intro 21113
intro 21114
gen 21115
gen 21116
gen 21117
gen 21118
gen 21119
mp 1413 20989 21120
intro 21121
imp 1282 92
all 21123
imp 773 1530
all 21125
all 21126
imp 21127 867
imp 21128 92
imp 21129 92
imp 265 21130
imp 21131 92
imp 21132 92
all 21133
imp 21134 92
imp 21135 92
all 21136
imp 21137 92
imp 21138 92
all 21139
imp 21140 92
spec 925 145 3457
spec 21141 5 21142
imp 5431 92
all 21144
imp 5327 92
all 21146
imp 21147 92
spec 925 285 3457
spec 21148 145 21149
= 19125 285
imp 21151 92
all 21152
imp 21153 92
= 19125 2001
imp 21155 92
all 21156
imp 21157 92
* 19290 1
= 21159 166
imp 21160 92
all 21161
imp 21162 92
imp 21163 5048
imp 1237 21164
* 164 1
= 21166 1779
imp 21167 92
all 21168
imp 21169 92
imp 21170 930
imp 1390 21171
all 21172
spec 1246 5 3457
spec 21173 602 21174
spec 21165 17 21175
subst 2917 9097 145 3457 17180
subst 3843 9097 0 17178 21177
mp 1512 3457 21178
intro 21179
mp 2280 21176 21180
= 21159 5
imp 21182 92
all 21183
imp 21184 92
subst 21185 145 9097 21177 3457
mp 21158 21181 21186
mp 12075 3457 21187
intro 21188
= 19125 5
imp 21190 92
all 21191
imp 21192 92
= 21159 17
imp 21194 92
all 21195
imp 21196 92
imp 930 21185
imp 21197 21198
* 19463 1
= 21200 17
imp 21201 92
all 21202
imp 21203 92
= 21200 5
imp 21205 92
all 21206
imp 21207 92
imp 930 21208
imp 21204 21209
all 21210
spec 938 940 3457
spec 21211 1 21212
spec 21199 145 21213
s 19463
+ 21215 1
= 21216 10639
imp 21217 92
all 21218
imp 21219 92
+ 10644 19463
= 17 21221
imp 21222 92
all 21223
imp 21224 92
imp 21225 92
imp 21220 21226
imp 21227 92
imp 21228 92
imp 10636 21229
imp 21230 92
imp 21231 92
imp 265 21232
imp 21233 92
imp 21234 92
all 21235
imp 21236 92
imp 21237 92
all 21238
imp 21239 92
= 652 602
imp 21241 92
all 21242
imp 21243 92
= 3390 609
imp 21245 92
all 21246
imp 21247 92
imp 12766 2123
all 21249
all 21250
* 285 1252
s 21252
+ 21253 1
= 21254 12772
imp 21255 92
all 21256
imp 21257 92
+ 12777 21252
= 17 21259
imp 21260 92
all 21261
imp 21262 92
imp 21263 92
imp 21258 21264
imp 21265 92
imp 21266 92
imp 21251 21267
imp 21268 92
imp 21269 92
imp 265 21270
imp 21271 92
imp 21272 92
all 21273
imp 21274 92
imp 21275 92
all 21276
imp 21277 92
imp 7049 21185
imp 21278 21279
imp 21248 21280
= 3622 780
imp 21282 92
all 21283
imp 21284 92
= 187 8254
imp 21286 92
all 21287
imp 21288 92
imp 21289 5020
all 21290
all 21291
s 3701
* 21293 5
s 21294
= 652 21295
imp 21296 92
all 21297
imp 21298 92
* 1 21295
+ 21300 145
= 17 21301
imp 21302 92
all 21303
imp 21304 92
imp 21305 92
imp 21299 21306
imp 21307 92
imp 21308 92
imp 21292 21309
imp 21310 92
imp 21311 92
imp 265 21312
imp 21313 92
imp 21314 92
all 21315
imp 21316 92
imp 21317 92
all 21318
imp 21319 92
imp 8281 930
imp 21320 21321
imp 21285 21322
all 21323
s 1514
= 187 21325
imp 21326 92
all 21327
imp 21328 92
imp 21329 5097
all 21330
all 21331
s 7022
* 21333 5
s 21334
= 652 21335
imp 21336 92
all 21337
imp 21338 92
* 1 21335
+ 21340 145
= 17 21341
imp 21342 92
all 21343
imp 21344 92
imp 21345 92
imp 21339 21346
imp 21347 92
imp 21348 92
imp 21332 21349
imp 21350 92
imp 21351 92
imp 265 21352
imp 21353 92
imp 21354 92
all 21355
imp 21356 92
imp 21357 92
all 21358
imp 21359 92
imp 5111 930
imp 21360 21361
imp 13521 21362
all 21363
all 21364
imp 6508 1202
imp 21366 92
imp 21367 92
imp 265 21368
imp 21369 92
imp 21370 92
all 21371
imp 21372 92
imp 21373 92
all 21374
imp 21375 92
imp 6561 930
imp 21376 21377
imp 150 21378
all 21379
all 21380
all 21381
spec 1234 602 3457
spec 21382 389 21383
spec 21365 285 21384
spec 21324 940 21385
spec 21281 1 21386
= 1506 145
imp 21388 92
all 21389
imp 21390 92
imp 21391 92
spec 20502 130 20503
mp 21392 21393 3457
mp 21244 21387 21394
imp 3231 1202
imp 21396 92
imp 21397 92
imp 265 21398
imp 21399 92
imp 21400 92
all 21401
imp 21402 92
imp 21403 92
all 21404
imp 21405 92
= 12896 12772
imp 21407 92
all 21408
imp 21409 92
+ 12777 12894
= 17 21411
imp 21412 92
all 21413
imp 21414 92
imp 21415 92
imp 21410 21416
imp 21417 92
imp 21418 92
imp 21251 21419
imp 21420 92
imp 21421 92
imp 265 21422
imp 21423 92
imp 21424 92
all 21425
imp 21426 92
imp 21427 92
all 21428
imp 21429 92
imp 2137 21430
spec 12967 130 12968
spec 21431 5 21432
mp 21406 21433 3457
mp 21240 21395 21434
mp 5431 21435 3457
mp 21193 21214 21436
spec 8229 1 3457
mp 5431 21438 3457
mp 458 21437 21439
mp 21154 21189 21440
intro 21441
imp 2137 1545
spec 21443 5 3457
mp 21406 21444 3457
mp 20990 21442 21445
mp 92 3457 21446
intro 21447
gen 21448
mp 21145 21150 21449
intro 21450
dne 21451
mp 92 3457 21452
intro 21453
gen 21454
mp 21124 21143 21455
intro 21456
dne 21457
intro 21458
dne 21459
intro 21460
mp 1333 3457 21461
imp 3242 92
all 21463
spec 21148 17 21149
imp 930 1435
imp 19760 21466
all 21467
spec 938 5 3457
spec 21468 1 21469
spec 936 145 21470
imp 5420 16157
imp 21472 92
imp 21473 92
imp 265 21474
imp 21475 92
imp 21476 92
all 21477
imp 21478 92
imp 21479 92
all 21480
imp 21481 92
= 2100 285
imp 21483 92
all 21484
imp 21485 92
= 3390 7024
imp 21487 92
all 21488
imp 21489 92
+ 7029 285
= 17 21491
imp 21492 92
all 21493
imp 21494 92
imp 21495 92
imp 21490 21496
imp 21497 92
imp 21498 92
imp 7021 21499
imp 21500 92
imp 21501 92
imp 265 21502
imp 21503 92
imp 21504 92
all 21505
imp 21506 92
imp 21507 92
all 21508
imp 21509 92
imp 2137 934
imp 21510 21511
imp 21486 21512
= 4998 602
imp 21514 92
all 21515
imp 21516 92
= 652 8256
imp 21518 92
all 21519
imp 21520 92
+ 8261 145
= 17 21522
imp 21523 92
all 21524
imp 21525 92
imp 21526 92
imp 21521 21527
imp 21528 92
imp 21529 92
imp 8253 21530
imp 21531 92
imp 21532 92
imp 265 21533
imp 21534 92
imp 21535 92
all 21536
imp 21537 92
imp 21538 92
all 21539
imp 21540 92
imp 5235 930
imp 21541 21542
imp 21517 21543
all 21544
= 5075 130
imp 21546 92
all 21547
imp 21548 92
= 187 5004
imp 21550 92
all 21551
imp 21552 92
imp 21553 5097
all 21554
all 21555
* 21325 5
s 21557
= 652 21558
imp 21559 92
all 21560
imp 21561 92
* 1 21558
+ 21563 145
= 17 21564
imp 21565 92
all 21566
imp 21567 92
imp 21568 92
imp 21562 21569
imp 21570 92
imp 21571 92
imp 21556 21572
imp 21573 92
imp 21574 92
imp 265 21575
imp 21576 92
imp 21577 92
all 21578
imp 21579 92
imp 21580 92
all 21581
imp 21582 92
imp 21583 21361
imp 21549 21584
all 21585
all 21586
spec 21382 285 21383
spec 21587 130 21588
spec 21545 5 21589
spec 21513 1 21590
mp 21391 21591 3457
mp 21482 21592 3457
mp 3242 21593 3457
mp 930 21471 21594
spec 456 17 3457
spec 21443 1 3457
mp 3242 21597 3457
mp 1383 21596 21598
intro 21599
mp 458 21595 21600
mp 5396 3457 21601
intro 21602
gen 21603
mp 21464 21465 21604
intro 21605
dne 21606
intro 21607
gen 21608
intro 21609
mp 1334 21462 21610
intro 21611
intro 21612
intro 21613
intro 21614
intro 21615
gen 21616
gen 21617
gen 21618
gen 21619
gen 21620
mp 1346 21122 21621
intro 21622
spec 346 1 3457
= 145 211
imp 21625 92
all 21626
spec 216 130 3457
mp 1390 21628 3457
= 166 17
* 166 211
= 21631 238
* 164 211
* 130 211
= 21633 21634
= 164 130
imp 21635 21636
* 1141 211
= 21638 239
= 1141 5
imp 21639 21640
all 21641
spec 247 166 3457
spec 21642 17 21643
spec 21637 1 21644
= 21166 344
* 164 285
= 21647 1
* 2202 17
= 21649 1
= 1286 13917
spec 69 145 3457
spec 21651 17 21652
subst 21650 164 1996 21653 3457
= 1 21649
* 10711 17
= 21656 1
* 145 1991
= 21658 1
* 7584 145
spec 16318 145 16319
= 21647 13917
refl 7647
law 21663
subst 21662 166 7584 13301 21664
= 1 21647
* 145 73
= 21166 21667
spec 7619 5 7620
spec 21668 145 21669
subst 21666 7647 7638 21670 21664
subst 21659 7647 21660 21665 21671
subst 21659 21660 16286 21661 21672
* 145 9226
= 21674 1431
spec 21651 5 21652
refl 7664
law 21677
subst 21675 1779 7598 21676 21678
* 10711 1
* 145 1286
= 21680 21681
spec 7619 145 7620
spec 21682 5 21683
subst 21657 7664 7638 21679 21684
subst 21657 7638 16286 21673 21685
= 21649 1382
spec 21651 130 21652
refl 7571
law 21689
subst 21687 1873 7634 21688 21690
subst 21650 7635 16286 21686 21691
subst 21655 7571 16286 21692 21690
subst 21648 21660 16286 21661 21665
subst 21648 16286 7571 21693 21694
subst 21648 7571 1996 21654 21695
subst 21646 145 211 3457 21696
mp 21632 21645 21697
mp 21630 3457 21698
intro 21699
gen 21700
mp 21627 21629 21701
intro 21702
dne 21703
mp 927 21624 21704
intro 21705
mp 348 3457 21706
intro 21707
gen 21708
mp 1241 3457 21709
intro 21710
dne 21711
intro 21712
intro 21713
gen 21714
gen 21715
gen 21716
mp 1247 21623 21717
intro 21718
spec 21148 1 21149
= 3390 1301
imp 21721 92
all 21722
imp 21723 92
+ 1306 285
= 17 21725
imp 21726 92
all 21727
imp 21728 92
imp 21729 92
imp 21724 21730
imp 21731 92
imp 21732 92
imp 1533 21733
imp 21734 92
imp 21735 92
imp 265 21736
imp 21737 92
imp 21738 92
all 21739
imp 21740 92
imp 21741 92
all 21742
imp 21743 92
= 16113 1301
imp 21745 92
all 21746
imp 21747 92
+ 1306 12978
= 17 21749
imp 21750 92
all 21751
imp 21752 92
imp 21753 92
imp 21748 21754
imp 21755 92
imp 21756 92
imp 1533 21757
imp 21758 92
imp 21759 92
imp 265 21760
imp 21761 92
imp 21762 92
all 21763
imp 21764 92
imp 21765 92
all 21766
imp 21767 92
s 13040
+ 21769 1
= 21770 5210
imp 21771 92
all 21772
imp 21773 92
+ 5215 13040
= 17 21775
imp 21776 92
all 21777
imp 21778 92
imp 21779 92
imp 21774 21780
imp 21781 92
imp 21782 92
imp 6152 21783
imp 21784 92
imp 21785 92
imp 265 21786
imp 21787 92
imp 21788 92
all 21789
imp 21790 92
imp 21791 92
all 21792
imp 21793 92
imp 6163 12724
imp 21794 21795
imp 12095 10354
imp 21797 92
imp 21798 92
imp 265 21799
imp 21800 92
imp 21801 92
all 21802
imp 21803 92
imp 21804 92
all 21805
imp 21806 92
imp 12106 122
imp 21807 21808
all 21809
imp 5111 122
imp 10398 21811
all 21812
all 21813
spec 1101 602 3457
spec 21814 145 21815
spec 21810 344 21816
spec 21796 17 21817
imp 601 2123
all 21819
all 21820
= 21770 3392
imp 21822 92
all 21823
imp 21824 92
+ 3397 13040
= 17 21826
imp 21827 92
all 21828
imp 21829 92
imp 21830 92
imp 21825 21831
imp 21832 92
imp 21833 92
imp 21821 21834
imp 21835 92
imp 21836 92
imp 265 21837
imp 21838 92
imp 21839 92
all 21840
imp 21841 92
imp 21842 92
all 21843
imp 21844 92
+ 1514 609
= 187 21846
imp 21847 92
all 21848
imp 21849 92
imp 21850 2123
all 21851
all 21852
s 18947
+ 21854 1
+ 813 285
s 21856
* 21857 5
s 21858
= 21855 21859
imp 21860 92
all 21861
imp 21862 92
* 1 21859
+ 21864 18947
= 17 21865
imp 21866 92
all 21867
imp 21868 92
imp 21869 92
imp 21863 21870
imp 21871 92
imp 21872 92
imp 21853 21873
imp 21874 92
imp 21875 92
imp 265 21876
imp 21877 92
imp 21878 92
all 21879
imp 21880 92
imp 21881 92
all 21882
imp 21883 92
imp 2339 21884
imp 16108 5020
all 21886
all 21887
s 18027
+ 21889 1
= 21890 16117
imp 21891 92
all 21892
imp 21893 92
+ 16122 18027
= 17 21895
imp 21896 92
all 21897
imp 21898 92
imp 21899 92
imp 21894 21900
imp 21901 92
imp 21902 92
imp 21888 21903
imp 21904 92
imp 21905 92
imp 265 21906
imp 21907 92
imp 21908 92
all 21909
imp 21910 92
imp 21911 92
all 21912
imp 21913 92
imp 12935 21914
all 21915
= 3622 5210
imp 21917 92
all 21918
imp 21919 92
+ 5215 602
= 17 21921
imp 21922 92
all 21923
imp 21924 92
imp 21925 92
imp 21920 21926
imp 21927 92
imp 21928 92
imp 5420 21929
imp 21930 92
imp 21931 92
imp 265 21932
imp 21933 92
imp 21934 92
all 21935
imp 21936 92
imp 21937 92
all 21938
imp 21939 92
imp 16187 5097
all 21941
all 21942
imp 21943 16208
imp 21944 92
imp 21945 92
imp 265 21946
imp 21947 92
imp 21948 92
all 21949
imp 21950 92
imp 21951 92
all 21952
imp 21953 92
imp 11357 21954
all 21955
all 21956
imp 7049 21957
imp 1137 6449
all 21959
all 21960
imp 21961 1161
imp 21962 92
imp 21963 92
imp 265 21964
imp 21965 92
imp 21966 92
all 21967
imp 21968 92
imp 21969 92
all 21970
imp 21971 92
imp 16103 21972
all 21973
all 21974
imp 12935 21975
all 21976
spec 1178 602 3457
spec 21977 285 21978
spec 21958 130 21979
mp 21940 21980 3457
spec 21916 5 21981
spec 21885 1 21982
mp 21138 21983 3457
subst 21845 565 145 3457 21984
mp 21768 21818 21985
mp 21744 21986 3457
= 344 344
= 1431 1779
imp 21989 92
spec 21990 1 3457
mp 21988 21991 12713
intro 21992
subst 1290 344 17 21987 21993
mp 1805 3457 21994
intro 21995
gen 21996
mp 21140 21720 21997
intro 21998
dne 21999
mp 348 3457 22000
intro 22001
gen 22002
mp 149 3457 22003
intro 22004
dne 22005
intro 22006
intro 22007
intro 22008
gen 22009
gen 22010
gen 22011
gen 22012
gen 22013
mp 1235 21719 22014
intro 22015
+ 780 879
= 187 22017
imp 22018 92
all 22019
imp 22020 92
imp 22021 1118
all 22022
all 22023
+ 602 651
s 22025
* 22026 5
s 22027
= 1143 22028
imp 22029 92
all 22030
imp 22031 92
* 1 22028
+ 22033 1141
= 17 22034
imp 22035 92
all 22036
imp 22037 92
imp 22038 92
imp 22032 22039
imp 22040 92
imp 22041 92
imp 22024 22042
imp 22043 92
imp 22044 92
imp 265 22045
imp 22046 92
imp 22047 92
all 22048
imp 22049 92
imp 22050 92
all 22051
imp 22052 92
imp 13916 22053
all 22054
imp 1174 22055
all 22056
+ 609 0
= 187 22058
imp 22059 92
all 22060
imp 22061 92
imp 22062 1030
all 22063
all 22064
* 10754 5
s 22066
= 16034 22067
imp 22068 92
all 22069
imp 22070 92
* 1 22067
+ 22072 1873
= 17 22073
imp 22074 92
all 22075
imp 22076 92
imp 22077 92
imp 22071 22078
imp 22079 92
imp 22080 92
imp 22065 22081
imp 22082 92
imp 22083 92
imp 265 22084
imp 22085 92
imp 22086 92
all 22087
imp 22088 92
imp 22089 92
all 22090
imp 22091 92
imp 4324 22092
all 22093
ind 1174
+ 780 0
= 187 22096
imp 22097 92
all 22098
imp 22099 92
imp 22100 1118
all 22101
all 22102
+ 602 0
s 22104
* 22105 5
s 22106
= 755 22107
imp 22108 92
all 22109
imp 22110 92
* 1 22107
+ 22112 130
= 17 22113
imp 22114 92
all 22115
imp 22116 92
imp 22117 92
imp 22111 22118
imp 22119 92
imp 22120 92
imp 22103 22121
imp 22122 92
imp 22123 92
imp 265 22124
imp 22125 92
imp 22126 92
all 22127
imp 22128 92
imp 22129 92
all 22130
imp 22131 92
imp 12576 983
spec 985 130 3457
spec 22133 1 22134
mp 4324 22135 3457
subst 2624 1 54 22136 4021
subst 9125 54 1 22137 9126
subst 9099 62 5 22138 9104
imp 601 1118
all 22140
all 22141
imp 22142 3406
imp 22143 92
imp 22144 92
imp 265 22145
imp 22146 92
imp 22147 92
all 22148
imp 22149 92
imp 22150 92
all 22151
imp 22152 92
= 1 11550
refl 11548
law 22155
subst 22154 11548 17 11554 22156
subst 22153 17 11548 22157 3457
subst 22132 5 62 22139 22158
intro 22159
gen 22160
mp 22094 22095 22161
imp 10474 11721
imp 22163 92
imp 22164 92
imp 265 22165
imp 22166 92
imp 22167 92
all 22168
imp 22169 92
imp 22170 92
all 22171
imp 22172 92
= 5 10623
imp 22174 92
imp 3242 22175
imp 22176 92
imp 22177 92
all 22178
imp 22179 92
imp 22173 22180
imp 883 1530
all 22182
all 22183
imp 22184 999
imp 22185 92
imp 22186 92
imp 265 22187
imp 22188 92
imp 22189 92
all 22190
imp 22191 92
imp 22192 92
all 22193
imp 22194 92
imp 2339 10667
imp 22196 92
imp 22197 92
all 22198
imp 22199 92
imp 22195 22200
all 22201
spec 1071 145 3457
spec 22202 5 22203
spec 22181 1 22204
mp 13916 22205 3457
+ 813 1299
= 187 22207
imp 22208 92
all 22209
imp 22210 92
imp 22211 1268
all 22212
all 22213
+ 609 653
s 22215
* 22216 5
s 22217
= 13245 22218
imp 22219 92
all 22220
imp 22221 92
* 1 22218
+ 22223 11112
= 17 22224
imp 22225 92
all 22226
imp 22227 92
imp 22228 92
imp 22222 22229
imp 22230 92
imp 22231 92
imp 22214 22232
imp 22233 92
imp 22234 92
imp 265 22235
imp 22236 92
imp 22237 92
all 22238
imp 22239 92
imp 22240 92
all 22241
imp 22242 92
+ 1252 3701
= 187 22244
imp 22245 92
all 22246
imp 22247 92
imp 22248 1530
all 22249
all 22250
s 22017
* 22252 5
s 22253
= 755 22254
imp 22255 92
all 22256
imp 22257 92
* 1 22254
+ 22259 130
= 17 22260
imp 22261 92
all 22262
imp 22263 92
imp 22264 92
imp 22258 22265
imp 22266 92
imp 22267 92
imp 22251 22268
imp 22269 92
imp 22270 92
imp 265 22271
imp 22272 92
imp 22273 92
all 22274
imp 22275 92
imp 22276 92
all 22277
imp 22278 92
* 344 285
* 1779 602
= 22281 1
* 130 13917
* 145 940
= 22284 1431
subst 1625 5 13917 3457 4860
refl 22283
law 22287
subst 22285 13917 5 22286 22288
* 1 887
= 1 22284
= 22284 1
* 1061 285
spec 7601 285 7603
= 22281 10623
refl 22280
law 22296
subst 22295 344 1061 7608 22297
= 1 22281
spec 7615 285 7621
subst 22299 22280 22283 22300 22297
subst 22292 22280 22293 22298 22301
subst 22292 22293 22290 22294 22302
subst 22291 22283 22290 22303 22288
subst 22282 22293 22290 22294 22298
subst 22282 22290 22283 22304 22305
subst 22282 22283 166 22289 22306
imp 601 1530
all 22308
all 22309
* 13040 813
s 22311
+ 22312 1
= 22313 3392
imp 22314 92
all 22315
imp 22316 92
+ 3397 22311
= 17 22318
imp 22319 92
all 22320
imp 22321 92
imp 22322 92
imp 22317 22323
imp 22324 92
imp 22325 92
imp 22310 22326
imp 22327 92
imp 22328 92
imp 265 22329
imp 22330 92
imp 22331 92
all 22332
imp 22333 92
imp 22334 92
all 22335
imp 22336 92
s 151
+ 145 186
s 6021
= 22340 1
+ 54 6094
+ 285 389
= 1 22343
= 22343 1
+ 145 11534
+ 285 13437
= 22347 1
+ 54 151
+ 54 6021
= 22350 322
refl 22349
law 22352
subst 22351 151 6094 6106 22353
+ 285 322
+ 54 1347
= 22355 22356
spec 19310 54 19311
spec 22357 17 22358
subst 22348 22349 22342 22354 22359
= 22343 1347
refl 22339
law 22362
subst 22361 186 11534 11564 22363
subst 22345 22346 22342 22360 22364
subst 22344 22339 22342 22365 22363
+ 6094 54
+ 6054 54
= 22368 1
+ 17 10716
+ 130 322
+ 54 131
= 22371 22372
+ 145 8
+ 5 146
= 22374 22375
all 22376
spec 34 17 3457
spec 22377 54 22378
spec 22373 145 22379
+ 17 10746
+ 130 10748
= 22382 131
refl 22381
law 22384
subst 22383 10746 10716 10747 22385
+ 130 1347
= 6055 22387
= 19812 22374
all 22389
spec 23 17 3457
spec 22390 145 22391
spec 22388 54 22392
subst 22369 22381 22370 22386 22393
subst 22369 22370 22342 22380 22394
s 6094
= 1 22368
+ 6094 0
s 22398
+ 6054 0
s 22400
= 22401 211
add0 6094
law 22403
refl 22399
law 22405
subst 22402 22398 6094 22404 22406
addS 6094 0
law 22408
subst 22369 22399 22396 22407 22409
refl 22367
law 22411
subst 22397 22367 22396 22410 22412
= 22340 211
refl 22338
law 22415
subst 22414 151 6094 6106 22416
subst 22341 22396 22367 22413 22417
subst 22341 22367 22342 22395 22418
subst 22341 22342 22339 22366 22419
+ 813 609
= 187 22421
imp 22422 92
all 22423
imp 22424 92
imp 22425 1268
all 22426
all 22427
s 6081
* 22429 5
s 22430
= 16113 22431
imp 22432 92
all 22433
imp 22434 92
* 1 22431
+ 22436 12978
= 17 22437
imp 22438 92
all 22439
imp 22440 92
imp 22441 92
imp 22435 22442
imp 22443 92
imp 22444 92
imp 22428 22445
imp 22446 92
imp 22447 92
imp 265 22448
imp 22449 92
imp 22450 92
all 22451
imp 22452 92
imp 22453 92
all 22454
imp 22455 92
+ 1252 780
= 187 22457
imp 22458 92
all 22459
imp 22460 92
imp 22461 1530
all 22462
all 22463
s 1133
* 22465 5
s 22466
= 755 22467
imp 22468 92
all 22469
imp 22470 92
* 1 22467
+ 22472 130
= 17 22473
imp 22474 92
all 22475
imp 22476 92
imp 22477 92
imp 22471 22478
imp 22479 92
imp 22480 92
imp 22464 22481
imp 22482 92
imp 22483 92
imp 265 22484
imp 22485 92
imp 22486 92
all 22487
imp 22488 92
imp 22489 92
all 22490
imp 22491 92
s 22457
= 187 22493
imp 22494 92
all 22495
imp 22496 92
imp 22497 1530
all 22498
all 22499
s 22465
* 22501 5
s 22502
= 12863 22503
imp 22504 92
all 22505
imp 22506 92
* 1 22503
+ 22508 10903
= 17 22509
imp 22510 92
all 22511
imp 22512 92
imp 22513 92
imp 22507 22514
imp 22515 92
imp 22516 92
imp 22500 22517
imp 22518 92
imp 22519 92
imp 265 22520
imp 22521 92
imp 22522 92
all 22523
imp 22524 92
imp 22525 92
all 22526
imp 22527 92
imp 22492 22528
= 12896 892
imp 22530 92
all 22531
imp 22532 92
+ 897 12894
= 17 22534
imp 22535 92
all 22536
imp 22537 92
imp 22538 92
imp 22533 22539
imp 22540 92
imp 22541 92
imp 10676 22542
imp 22543 92
imp 22544 92
imp 265 22545
imp 22546 92
imp 22547 92
all 22548
imp 22549 92
imp 22550 92
all 22551
imp 22552 92
imp 5327 22553
all 22554
spec 920 285 3457
spec 22555 151 22556
spec 22529 344 22557
= 21855 22467
imp 22559 92
all 22560
imp 22561 92
+ 22472 18947
= 17 22563
imp 22564 92
all 22565
imp 22566 92
imp 22567 92
imp 22562 22568
imp 22569 92
imp 22570 92
imp 22464 22571
imp 22572 92
imp 22573 92
imp 265 22574
imp 22575 92
imp 22576 92
all 22577
imp 22578 92
imp 22579 92
all 22580
imp 22581 92
imp 3242 22582
spec 22583 1 3457
mp 1282 22584 3457
mp 22456 22558 22585
subst 22337 22338 22339 22420 22586
subst 22279 22280 166 22307 22587
intro 22588
mp 13918 3457 3457
intro 22590
intro 22591
mp 13920 3457 22592
intro 22593
dne 22594
mp 13918 22589 22595
intro 22596
mp 1282 3457 3457
intro 22598
intro 22599
mp 13920 3457 22600
intro 22601
dne 22602
mp 1282 22597 22603
intro 22604
mp 13921 22605 3457
mp 22243 3457 22606
intro 22607
gen 22608
mp 13923 22206 22609
intro 22610
dne 22611
intro 22612
gen 22613
intro 22614
gen 22615
mp 22057 22162 22616
intro 22617
gen 22618
gen 22619
gen 22620
mp 1179 22016 22621
intro 22622
imp 13883 10491
imp 22624 92
imp 22625 92
imp 265 22626
imp 22627 92
imp 22628 92
all 22629
imp 22630 92
imp 22631 92
all 22632
imp 22633 92
imp 13894 122
imp 22634 22635
all 22636
all 22637
imp 1100 22638
all 22639
imp 4299 10525
imp 22641 92
imp 22642 92
imp 265 22643
imp 22644 92
imp 22645 92
all 22646
imp 22647 92
imp 22648 92
all 22649
imp 22650 92
imp 4310 122
imp 22651 22652
all 22653
all 22654
ind 1100
mp 4310 4327 3457
subst 2624 1 54 22657 4021
spec 4325 5 4326
mp 22651 22659 3457
subst 1888 54 1 22658 22660
intro 22661
intro 22662
gen 22663
gen 22664
mp 22655 22656 22665
= 17 7590
imp 22667 92
imp 2777 22668
imp 22669 92
imp 22670 92
all 22671
imp 10633 1118
all 22673
all 22674
imp 22675 10653
imp 22676 92
imp 22677 92
imp 265 22678
imp 22679 92
imp 22680 92
all 22681
imp 22682 92
imp 22683 92
all 22684
imp 22685 92
imp 1326 13919
imp 22687 92
imp 22688 92
all 22689
imp 22690 92
imp 22686 22691
imp 883 1268
all 22693
all 22694
imp 22695 999
imp 22696 92
imp 22697 92
imp 265 22698
imp 22699 92
imp 22700 92
all 22701
imp 22702 92
imp 22703 92
all 22704
imp 22705 92
imp 1589 22175
imp 22707 92
imp 22708 92
all 22709
imp 22710 92
imp 22706 22711
all 22712
spec 1071 130 3457
spec 22713 17 22714
spec 22692 5 22715
mp 22634 22716 3457
= 17 13917
imp 22718 92
imp 1326 22719
imp 22720 92
imp 22721 92
all 22722
= 652 10639
imp 22724 92
all 22725
imp 22726 92
+ 10644 145
= 17 22728
imp 22729 92
all 22730
imp 22731 92
imp 22732 92
imp 22727 22733
imp 22734 92
imp 22735 92
imp 22675 22736
imp 22737 92
imp 22738 92
imp 265 22739
imp 22740 92
imp 22741 92
all 22742
imp 22743 92
imp 22744 92
all 22745
imp 22746 92
imp 12766 1268
all 22748
all 22749
imp 22750 12786
imp 22751 92
imp 22752 92
imp 265 22753
imp 22754 92
imp 22755 92
all 22756
imp 22757 92
imp 22758 92
all 22759
imp 22760 92
imp 5431 22175
imp 22762 92
imp 22763 92
all 22764
imp 22765 92
imp 22761 22766
spec 22202 130 22203
spec 22767 5 22768
mp 22747 22769 3457
= 18958 1
mp 22718 3457 3457
intro 22772
intro 22773
mp 22720 3457 22774
intro 22775
dne 22776
subst 1662 17 13917 22777 3992
= 18958 10623
imp 1298 10786
imp 22780 92
imp 22781 92
imp 265 22782
imp 22783 92
imp 22784 92
all 22785
imp 22786 92
imp 22787 92
all 22788
imp 22789 92
imp 5420 10810
imp 22791 92
imp 22792 92
imp 265 22793
imp 22794 92
imp 22795 92
all 22796
imp 22797 92
imp 22798 92
all 22799
imp 22800 92
imp 5431 1888
imp 22801 22802
imp 7049 122
imp 10365 22804
all 22805
spec 22806 5 3457
spec 22803 1 22807
= 130 286
imp 22809 92
imp 22790 22810
mp 22790 3457 3457
intro 22812
intro 22813
mp 22811 3457 22814
intro 22815
dne 22816
mp 22790 22808 22817
mp 1326 3457 3457
intro 22819
intro 22820
mp 22720 3457 22821
intro 22822
dne 22823
mp 1326 22818 22824
refl 286
law 22826
subst 22779 5 1 22825 22827
subst 22771 13917 17 22778 22828
mp 22809 3457 3457
intro 22830
intro 22831
mp 22811 3457 22832
intro 22833
dne 22834
subst 3802 286 17 22829 22835
mp 3367 3457 22836
intro 22837
gen 22838
mp 22723 22770 22839
intro 22840
dne 22841
mp 37 3457 22842
intro 22843
gen 22844
mp 22672 22717 22845
intro 22846
dne 22847
intro 22848
intro 22849
gen 22850
gen 22851
intro 22852
gen 22853
mp 22640 22666 22854
gen 22855
mp 1102 22623 22856
intro 22857
imp 22672 92
= 130 13917
imp 22860 92
imp 1326 22861
imp 22862 92
imp 22863 92
all 22864
imp 22865 92
s 8940
= 7 22867
imp 22868 92
all 22869
imp 22870 92
* 1 22867
+ 22872 5
= 130 22873
imp 22874 92
all 22875
imp 22876 92
imp 22877 92
imp 22871 22878
imp 22879 92
imp 22880 92
all 22881
= 285 277
imp 22883 92
all 22884
imp 22885 92
imp 22886 92
imp 275 22887
imp 22888 92
imp 22889 92
all 22890
imp 22891 92
all 22892
spec 426 5 3457
spec 22893 1 22894
spec 424 130 22895
= 145 10623
imp 22897 92
imp 5431 22898
imp 22899 92
imp 22900 92
all 22901
imp 22902 92
spec 22901 1 3457
= 145 258
imp 22905 92
all 22906
imp 22907 92
imp 22908 92
imp 256 22909
imp 22910 92
= 602 277
imp 22912 92
all 22913
imp 22914 92
imp 22915 92
imp 275 22916
imp 22917 92
= 602 1110
imp 22919 92
all 22920
imp 22921 92
imp 22922 92
imp 1109 22923
imp 22924 92
imp 22918 22925
imp 1183 22926
all 22927
all 22928
= 187 1188
imp 22930 92
all 22931
imp 22932 92
+ 1193 17
= 145 22934
imp 22935 92
all 22936
imp 22937 92
imp 22938 92
imp 22933 22939
imp 22940 92
imp 22941 92
imp 22929 22942
imp 22943 92
imp 22944 92
imp 22911 22945
imp 22946 92
imp 22947 92
all 22948
imp 22949 92
spec 1324 17 3457
= 250 5859
imp 22952 92
all 22953
imp 22954 92
* 1 5859
+ 22956 54
= 130 22957
imp 22958 92
all 22959
imp 22960 92
imp 22961 92
imp 22955 22962
imp 22963 92
* 289 145
s 22965
= 1017 22966
imp 22967 92
all 22968
imp 22969 92
* 1 22966
+ 22971 1015
= 285 22972
imp 22973 92
all 22974
imp 22975 92
imp 22976 92
imp 22970 22977
imp 22978 92
imp 837 22979
imp 1014 22980
all 22981
all 22982
imp 22983 22881
imp 22984 92
imp 22985 92
imp 22964 22986
imp 22987 92
spec 22948 5 3457
mp 22964 3457 3457
= 755 3701
imp 22991 92
all 22992
imp 22993 92
= 7 474
imp 22995 92
all 22996
imp 22997 92
* 1 474
+ 22999 5
= 602 23000
imp 23001 92
all 23002
imp 23003 92
imp 23004 92
imp 22998 23005
imp 23006 92
* 3021 285
s 23008
= 1105 23009
imp 23010 92
all 23011
imp 23012 92
* 1 23009
+ 23014 1103
= 602 23015
imp 23016 92
all 23017
imp 23018 92
imp 23019 92
imp 23013 23020
imp 23021 92
imp 23007 23022
imp 22994 23023
* 289 602
s 23025
= 1255 23026
imp 23027 92
all 23028
imp 23029 92
* 1 23026
+ 23031 1253
= 609 23032
imp 23033 92
all 23034
imp 23035 92
imp 23036 92
imp 23030 23037
imp 23038 92
imp 618 23039
imp 12766 23040
all 23041
spec 23042 5 3457
spec 23024 1 23043
= 2100 1299
imp 23045 92
all 23046
imp 23047 92
= 4998 5
imp 23049 92
all 23050
imp 23051 92
imp 23052 5587
imp 18002 23053
spec 9053 602 9054
spec 23054 879 23055
mp 1014 23056 3457
spec 120 602 3457
mp 23048 23057 23058
mp 10471 23044 23059
mp 837 23060 3457
intro 23061
intro 23062
gen 23063
gen 23064
mp 22983 3457 23065
mp 22880 23066 3457
intro 23067
mp 22985 22990 23068
intro 23069
mp 22988 22989 23070
intro 23071
mp 22950 22951 23072
intro 23073
mp 1326 3457 23074
* 10475 17
s 23076
= 942 23077
imp 23078 92
all 23079
imp 23080 92
* 1 23077
+ 23082 940
= 130 23083
imp 23084 92
all 23085
imp 23086 92
imp 23087 92
imp 23081 23088
imp 23089 92
= 652 23077
imp 23091 92
all 23092
imp 23093 92
+ 23082 145
= 130 23095
imp 23096 92
all 23097
imp 23098 92
imp 23099 92
imp 23094 23100
imp 23101 92
* 10637 130
s 23103
= 3390 23104
imp 23105 92
all 23106
imp 23107 92
* 1 23104
+ 23109 285
= 145 23110
imp 23111 92
all 23112
imp 23113 92
imp 23114 92
imp 23108 23115
imp 23116 92
= 7 23104
imp 23118 92
all 23119
imp 23120 92
+ 23109 5
= 145 23122
imp 23123 92
all 23124
imp 23125 92
imp 23126 92
imp 23121 23127
imp 23128 92
imp 23129 3802
imp 23117 23130
* 12770 145
s 23132
= 187 23133
imp 23134 92
all 23135
imp 23136 92
* 1 23133
+ 23138 17
= 285 23139
imp 23140 92
all 23141
imp 23142 92
imp 23143 92
imp 23137 23144
imp 23145 92
= 7 23133
imp 23147 92
all 23148
imp 23149 92
+ 23138 5
= 285 23151
imp 23152 92
all 23153
imp 23154 92
imp 23155 92
imp 23150 23156
imp 23157 92
imp 23158 122
imp 23146 23159
all 23160
= 187 474
imp 23162 92
all 23163
imp 23164 92
+ 22999 17
= 602 23166
imp 23167 92
all 23168
imp 23169 92
imp 23170 92
imp 23165 23171
imp 23172 92
imp 23007 122
imp 23173 23174
all 23175
all 23176
= 609 552
imp 23178 92
all 23179
imp 23180 92
imp 23181 92
imp 550 23182
imp 23183 92
= 609 707
imp 23185 92
all 23186
imp 23187 92
imp 23188 92
imp 706 23189
imp 23190 92
imp 23191 122
imp 23184 23192
all 23193
all 23194
all 23195
spec 720 17 3457
spec 23196 5 23197
spec 23177 651 23198
spec 23161 130 23199
spec 23131 13917 23200
mp 23102 23201 3457
= 3390 653
imp 23203 92
all 23204
imp 23205 92
= 3622 879
imp 23207 92
all 23208
imp 23209 92
* 879 130
s 23211
= 7 23212
imp 23213 92
all 23214
imp 23215 92
* 1 23212
+ 23217 5
= 145 23218
imp 23219 92
all 23220
imp 23221 92
imp 23222 92
imp 23216 23223
imp 23224 92
= 850 23104
imp 23226 92
all 23227
imp 23228 92
+ 23109 848
= 145 23230
imp 23231 92
all 23232
imp 23233 92
imp 23234 92
imp 23229 23235
imp 23236 92
imp 23225 23237
imp 23210 23238
imp 10471 22980
all 23240
spec 23241 145 3457
spec 23239 1 23242
spec 110 651 3457
mp 23206 23243 23244
mp 22880 23245 3457
mp 23090 23202 23246
mp 22860 23075 23247
intro 23248
mp 22863 22904 23249
intro 23250
mp 22903 3457 23251
intro 23252
gen 23253
mp 22882 22896 23254
intro 23255
dne 23256
intro 23257
mp 998 3457 3457
intro 23259
intro 23260
mp 1000 3457 23261
intro 23262
dne 23263
mp 998 23258 23264
intro 23265
mp 886 3457 3457
intro 23267
intro 23268
mp 1000 3457 23269
intro 23270
dne 23271
mp 886 23266 23272
intro 23273
mp 1001 3457 3457
intro 23275
intro 23276
mp 1003 3457 23277
intro 23278
dne 23279
mp 1001 23274 23280
intro 23281
mp 265 3457 3457
intro 23283
intro 23284
mp 1003 3457 23285
intro 23286
dne 23287
mp 265 23282 23288
intro 23289
mp 1004 23290 3457
mp 22866 3457 23291
intro 23292
gen 23293
mp 1006 3457 23294
intro 23295
dne 23296
mp 22859 3457 23297
intro 23298
gen 23299
mp 1009 3457 23300
intro 23301
dne 23302
intro 23303
gen 23304
gen 23305
gen 23306
mp 1072 22858 23307
intro 23308
= 652 5859
imp 23310 92
all 23311
imp 23312 92
+ 22956 145
= 130 23314
imp 23315 92
all 23316
imp 23317 92
imp 23318 92
imp 23313 23319
imp 23320 92
= 7 5859
imp 23322 92
all 23323
imp 23324 92
+ 22956 5
= 130 23326
imp 23327 92
all 23328
imp 23329 92
imp 23330 92
imp 23325 23331
imp 23332 92
imp 23333 3379
imp 23321 23334
= 187 5849
imp 23336 92
all 23337
imp 23338 92
* 1 5849
+ 23340 17
= 145 23341
imp 23342 92
all 23343
imp 23344 92
imp 23345 92
imp 23339 23346
imp 23347 92
= 7 5849
imp 23349 92
all 23350
imp 23351 92
+ 23340 5
= 145 23353
imp 23354 92
all 23355
imp 23356 92
imp 23357 92
imp 23352 23358
imp 23359 92
imp 23360 122
imp 23348 23361
all 23362
= 602 552
imp 23364 92
all 23365
imp 23366 92
imp 23367 92
imp 550 23368
imp 23369 92
= 602 707
imp 23371 92
all 23372
imp 23373 92
imp 23374 92
imp 706 23375
imp 23376 92
imp 23377 122
imp 23370 23378
all 23379
all 23380
all 23381
spec 720 5 3457
spec 23382 1 23383
spec 718 0 23384
spec 23363 17 23385
spec 23335 54 23386
mp 970 23387 3457
mp 265 23388 3457
intro 23389
mp 970 3457 3457
intro 23391
intro 23392
mp 972 3457 23393
intro 23394
dne 23395
mp 970 23390 23396
intro 23397
mp 958 3457 3457
intro 23399
intro 23400
mp 972 3457 23401
intro 23402
dne 23403
mp 958 23398 23404
intro 23405
mp 973 3457 3457
intro 23407
intro 23408
mp 975 3457 23409
intro 23410
dne 23411
mp 973 23406 23412
intro 23413
mp 975 3457 23285
intro 23415
dne 23416
mp 265 23414 23417
intro 23418
mp 976 23419 3457
mp 9706 3457 23420
intro 23421
gen 23422
mp 978 3457 23423
intro 23424
dne 23425
mp 3040 3457 23426
intro 23427
gen 23428
mp 981 3457 23429
intro 23430
dne 23431
intro 23432
gen 23433
gen 23434
mp 986 23309 23435
intro 23436
= 7614 17
spec 19792 62 3457
* 285 72
= 23440 1
* 9226 5
= 23442 1
= 23442 67
refl 7613
law 23445
subst 23444 1779 130 3457 23446
subst 23443 344 17 3457 23447
= 1 23442
* 285 73
= 17078 23450
* 7569 1
* 602 62
= 23452 23453
all 23454
spec 89 145 3457
spec 23455 5 23456
spec 23451 1 23457
subst 23449 7613 7614 23458 23446
subst 23441 7613 17 23448 23459
mp 23438 23439 23460
intro 23461
mp 19794 3457 23462
intro 23463
gen 23464
mp 347 3457 23465
intro 23466
dne 23467
mp 19760 3457 23468
intro 23469
gen 23470
mp 347 3457 23471
intro 23472
dne 23473
intro 23474
intro 23475
gen 23476
gen 23477
gen 23478
mp 939 23437 23479
intro 23480
imp 1010 92
all 23482
imp 23483 92
imp 924 23484
all 23485
imp 982 92
all 23487
imp 23488 92
ind 924
spec 23487 54 3457
mp 320 23491 13662
intro 23492
mp 23489 23490 23493
imp 13894 92
all 23495
imp 23496 92
spec 23495 1382 3457
s 16926
+ 23499 1
= 23500 10477
imp 23501 92
all 23502
imp 23503 92
+ 10482 16926
= 17 23505
imp 23506 92
all 23507
imp 23508 92
imp 23509 92
imp 23504 23510
imp 23511 92
imp 23512 92
imp 13883 23513
imp 23514 92
imp 23515 92
imp 265 23516
imp 23517 92
imp 23518 92
all 23519
imp 23520 92
imp 23521 92
all 23522
imp 23523 92
imp 1060 23524
s 19006
+ 23526 1
= 23527 892
imp 23528 92
all 23529
imp 23530 92
+ 897 19006
= 17 23532
imp 23533 92
all 23534
imp 23535 92
imp 23536 92
imp 23531 23537
imp 23538 92
imp 23539 92
imp 13905 23540
imp 23541 92
imp 23542 92
imp 265 23543
imp 23544 92
imp 23545 92
all 23546
imp 23547 92
imp 23548 92
all 23549
imp 23550 92
imp 1132 23551
all 23552
spec 920 17 3457
spec 23553 5 23554
spec 23525 1 23555
mp 878 23556 3457
mp 917 23498 23557
intro 23558
mp 23497 3457 23559
intro 23560
gen 23561
mp 923 3457 23562
intro 23563
dne 23564
intro 23565
gen 23566
mp 23486 23494 23567
gen 23568
mp 926 23481 23569
intro 23570
s 16940
+ 23572 1
= 23573 10477
imp 23574 92
all 23575
imp 23576 92
+ 10482 16940
= 17 23578
imp 23579 92
all 23580
imp 23581 92
imp 23582 92
imp 23577 23583
imp 23584 92
imp 23585 92
imp 13883 23586
imp 23587 92
imp 23588 92
imp 265 23589
imp 23590 92
imp 23591 92
all 23592
imp 23593 92
imp 23594 92
all 23595
imp 23596 92
s 17037
+ 23598 1
= 23599 10639
imp 23600 92
all 23601
imp 23602 92
+ 10644 17037
= 17 23604
imp 23605 92
all 23606
imp 23607 92
imp 23608 92
imp 23603 23609
imp 23610 92
imp 23611 92
imp 22675 23612
imp 23613 92
imp 23614 92
imp 265 23615
imp 23616 92
imp 23617 92
all 23618
imp 23619 92
imp 23620 92
all 23621
imp 23622 92
= 7 471
imp 23624 92
all 23625
imp 23626 92
* 1 471
+ 23628 5
= 602 23629
imp 23630 92
all 23631
imp 23632 92
imp 23633 92
imp 23627 23634
imp 23635 92
imp 23636 284
imp 10633 23637
all 23638
all 23639
imp 23640 92
imp 23611 23641
imp 23642 92
imp 23643 92
all 23644
imp 23645 92
imp 23646 92
all 23647
imp 618 284
imp 12766 23649
all 23650
all 23651
imp 23652 92
imp 12785 23653
imp 23654 92
imp 23655 92
all 23656
imp 23657 92
imp 23658 92
all 23659
imp 23660 92
= 813 782
imp 23662 92
all 23663
imp 23664 92
imp 23665 92
imp 779 23666
imp 23667 92
imp 23668 284
imp 773 23669
all 23670
all 23671
imp 23672 92
imp 769 23673
imp 23674 92
imp 23675 92
all 23676
imp 23677 92
imp 23678 92
all 23679
imp 23680 92
all 23681
all 23682
spec 805 5 3457
spec 23683 1 23684
spec 803 389 23685
spec 23661 1996 23686
* 602 780
s 23688
+ 23689 1
= 23690 12772
imp 23691 92
all 23692
imp 23693 92
+ 12777 23688
= 17 23695
imp 23696 92
all 23697
imp 23698 92
imp 23699 92
imp 23694 23700
imp 23701 92
imp 23702 92
imp 22750 23703
imp 23704 92
imp 23705 92
imp 265 23706
imp 23707 92
imp 23708 92
all 23709
imp 23710 92
imp 23711 92
all 23712
imp 23713 92
imp 21289 1530
all 23715
all 23716
* 609 813
s 23718
+ 23719 1
= 23720 21295
imp 23721 92
all 23722
imp 23723 92
+ 21300 23718
= 17 23725
imp 23726 92
all 23727
imp 23728 92
imp 23729 92
imp 23724 23730
imp 23731 92
imp 23732 92
imp 23717 23733
imp 23734 92
imp 23735 92
imp 265 23736
imp 23737 92
imp 23738 92
all 23739
imp 23740 92
imp 23741 92
all 23742
imp 23743 92
= 130 258
imp 23745 92
all 23746
imp 23747 92
imp 23748 92
imp 256 23749
imp 23750 92
= 285 1260
imp 23752 92
all 23753
imp 23754 92
imp 23755 92
imp 1259 23756
imp 23757 92
imp 22889 23758
imp 12766 23759
all 23760
all 23761
= 130 23695
imp 23763 92
all 23764
imp 23765 92
imp 23766 92
imp 23694 23767
imp 23768 92
imp 23769 92
imp 23762 23770
imp 23771 92
imp 23772 92
imp 23751 23773
imp 23774 92
imp 23775 92
all 23776
imp 23777 92
spec 23742 5 3457
spec 23776 1 3457
= 250 5849
imp 23781 92
all 23782
imp 23783 92
+ 23340 54
= 145 23785
imp 23786 92
all 23787
imp 23788 92
imp 23789 92
imp 23784 23790
imp 23791 92
= 322 879
imp 23793 92
all 23794
imp 23795 92
= 322 1299
imp 23797 92
all 23798
imp 23799 92
* 54 145
s 23801
= 7 23802
imp 23803 92
all 23804
imp 23805 92
* 1 23802
+ 23807 5
= 285 23808
imp 23809 92
all 23810
imp 23811 92
imp 23812 92
imp 23806 23813
imp 23814 92
imp 23815 23333
imp 23800 23816
spec 23639 0 3457
spec 23817 54 23818
spec 326 285 3457
mp 23796 23819 23820
mp 23792 23821 3457
mp 265 3457 23822
* 289 285
s 23824
= 1105 23825
imp 23826 92
all 23827
imp 23828 92
* 1 23825
+ 23830 1103
= 602 23831
imp 23832 92
all 23833
imp 23834 92
imp 23835 92
imp 23829 23836
imp 23837 92
= 9752 3701
imp 23839 92
all 23840
imp 23841 92
= 3022 7022
imp 23843 92
all 23844
imp 23845 92
* 3021 602
s 23847
= 7 23848
imp 23849 92
all 23850
imp 23851 92
* 1 23848
+ 23853 5
= 609 23854
imp 23855 92
all 23856
imp 23857 92
imp 23858 92
imp 23852 23859
imp 23860 92
* 3021 145
s 23862
= 7 23863
imp 23864 92
all 23865
imp 23866 92
* 1 23863
+ 23868 5
= 285 23869
imp 23870 92
all 23871
imp 23872 92
imp 23873 92
imp 23867 23874
imp 23875 92
imp 23861 23876
imp 23846 23877
imp 789 23636
imp 21289 23879
all 23880
spec 23881 6 3457
spec 23878 10688 23882
= 3022 6
imp 23884 92
all 23885
imp 23886 92
imp 5587 23887
spec 193 6 3457
spec 23888 609 23889
mp 1183 23890 3457
mp 23842 23883 23891
* 389 602
s 23893
= 7 23894
imp 23895 92
all 23896
imp 23897 92
* 1 23894
+ 23899 5
= 609 23900
imp 23901 92
all 23902
imp 23903 92
imp 23904 92
imp 23898 23905
imp 23906 92
= 1255 23848
imp 23908 92
all 23909
imp 23910 92
+ 23853 1253
= 609 23912
imp 23913 92
all 23914
imp 23915 92
imp 23916 92
imp 23911 23917
imp 23918 92
imp 23907 23919
imp 18026 23920
* 289 609
s 23922
= 1517 23923
imp 23924 92
all 23925
imp 23926 92
* 1 23923
+ 23928 1515
= 780 23929
imp 23930 92
all 23931
imp 23932 92
imp 23933 92
imp 23927 23934
imp 23935 92
imp 789 23936
imp 5205 23937
all 23938
spec 23939 5 3457
spec 23921 1 23940
mp 1183 23941 3457
all 23881
imp 21329 823
all 23944
all 23945
= 755 7022
imp 23947 92
all 23948
imp 23949 92
imp 714 23907
imp 23950 23951
imp 23946 23952
s 2107
= 187 23954
imp 23955 92
all 23956
imp 23957 92
* 186 813
s 23959
= 7 23960
imp 23961 92
all 23962
imp 23963 92
* 1 23960
+ 23965 5
= 1252 23966
imp 23967 92
all 23968
imp 23969 92
imp 23970 92
imp 23964 23971
imp 23972 92
imp 23973 789
imp 23958 23974
all 23975
all 23976
imp 23636 789
imp 21289 23978
imp 23977 23979
all 23980
* 186 1252
s 23982
= 7 23983
imp 23984 92
all 23985
imp 23986 92
* 1 23983
+ 23988 5
= 1514 23989
imp 23990 92
all 23991
imp 23992 92
imp 23993 92
imp 23987 23994
imp 23995 92
imp 23996 822
imp 601 23997
all 23998
all 23999
imp 618 822
imp 830 24001
imp 24000 24002
all 24003
all 24004
* 186 1514
s 24006
= 7 24007
imp 24008 92
all 24009
imp 24010 92
* 1 24007
+ 24012 5
= 2107 24013
imp 24014 92
all 24015
imp 24016 92
imp 24017 92
imp 24011 24018
imp 24019 92
= 1252 611
imp 24021 92
all 24022
imp 24023 92
imp 24024 92
imp 608 24025
imp 24026 92
imp 24020 24027
imp 601 24028
all 24029
all 24030
= 780 733
imp 24032 92
all 24033
imp 24034 92
imp 24035 92
imp 731 24036
imp 24037 92
imp 24038 23973
imp 830 24039
imp 24031 24040
all 24041
all 24042
all 24043
* 186 2107
s 24045
= 7 24046
imp 24047 92
all 24048
imp 24049 92
* 1 24046
+ 24051 5
= 5004 24052
imp 24053 92
all 24054
imp 24055 92
imp 24056 92
imp 24050 24057
imp 24058 92
imp 24059 618
imp 601 24060
all 24061
all 24062
imp 837 23996
imp 830 24064
imp 24063 24065
all 24066
all 24067
all 24068
all 24069
= 5081 815
imp 24071 92
all 24072
imp 24073 92
imp 24074 92
imp 812 24075
imp 24076 92
imp 24077 618
imp 601 24078
all 24079
all 24080
= 2107 611
imp 24082 92
all 24083
imp 24084 92
imp 24085 92
imp 608 24086
imp 24087 92
imp 837 24088
imp 830 24089
imp 24081 24090
all 24091
all 24092
all 24093
all 24094
all 24095
spec 846 285 3457
spec 24096 145 24097
spec 24070 130 24098
spec 24044 17 24099
spec 24005 1299 24100
spec 23981 5 24101
spec 23953 1 24102
mp 23943 24103 3457
mp 10633 24104 3457
mp 284 24105 3457
mp 23636 23942 24106
mp 23838 23892 24107
intro 24108
= 25 780
imp 24110 92
all 24111
imp 24112 92
imp 1889 5587
imp 139 24114
spec 228 5 3457
spec 24115 609 24116
spec 7762 609 7763
mp 10633 24118 3457
mp 24113 24117 24119
mp 4541 24120 3457
mp 1183 24109 24121
mp 1117 3457 24122
intro 24123
* 17 1252
s 24125
+ 24126 1
* 9818 145
s 24128
= 24127 24129
imp 24130 92
all 24131
imp 24132 92
* 1 24129
+ 24134 24125
= 285 24135
imp 24136 92
all 24137
imp 24138 92
imp 24139 92
imp 24133 24140
imp 24141 92
subst 1625 5 609 3457 4860
* 21333 145
s 24144
= 1255 24145
imp 24146 92
all 24147
imp 24148 92
* 1 24145
+ 24150 1253
= 285 24151
imp 24152 92
all 24153
imp 24154 92
imp 24155 92
imp 24149 24156
imp 24157 92
* 3701 130
s 24159
= 7 24160
imp 24161 92
all 24162
imp 24163 92
* 1 24160
+ 24165 5
= 145 24166
imp 24167 92
all 24168
imp 24169 92
imp 24170 92
imp 24164 24171
imp 24172 92
= 3659 24160
imp 24174 92
all 24175
imp 24176 92
+ 24165 609
= 145 24178
imp 24179 92
all 24180
imp 24181 92
imp 24182 92
imp 24177 24183
imp 24184 92
* 7022 145
s 24186
= 3702 24187
imp 24188 92
all 24189
imp 24190 92
* 1 24187
+ 24192 780
= 285 24193
imp 24194 92
all 24195
imp 24196 92
imp 24197 92
imp 24191 24198
imp 24199 92
= 7 24187
imp 24201 92
all 24202
imp 24203 92
+ 24192 5
= 285 24205
imp 24206 92
all 24207
imp 24208 92
imp 24209 92
imp 24204 24210
imp 24211 92
imp 24212 18328
imp 24200 24213
* 8254 285
s 24215
= 187 24216
imp 24217 92
all 24218
imp 24219 92
* 1 24216
+ 24221 17
= 602 24222
imp 24223 92
all 24224
imp 24225 92
imp 24226 92
imp 24220 24227
imp 24228 92
= 7 24216
imp 24230 92
all 24231
imp 24232 92
+ 24221 5
= 602 24234
imp 24235 92
all 24236
imp 24237 92
imp 24238 92
imp 24233 24239
imp 24240 92
imp 24241 122
imp 24229 24242
all 24243
= 187 23894
imp 24245 92
all 24246
imp 24247 92
+ 23899 17
= 609 24249
imp 24250 92
all 24251
imp 24252 92
imp 24253 92
imp 24248 24254
imp 24255 92
imp 23907 122
imp 24256 24257
all 24258
all 24259
= 780 552
imp 24261 92
all 24262
imp 24263 92
imp 24264 92
imp 550 24265
imp 24266 92
= 780 707
imp 24268 92
all 24269
imp 24270 92
imp 24271 92
imp 706 24272
imp 24273 92
imp 24274 122
imp 24267 24275
all 24276
all 24277
all 24278
spec 720 130 3457
spec 24279 17 24280
spec 24260 609 24281
spec 24244 602 24282
spec 24214 1 24283
* 3701 285
s 24285
= 3659 24286
imp 24287 92
all 24288
imp 24289 92
* 1 24286
+ 24291 609
= 602 24292
imp 24293 92
all 24294
imp 24295 92
imp 24296 92
imp 24290 24297
imp 24298 92
= 3702 3701
imp 24300 92
all 24301
imp 24302 92
+ 7022 1
= 24304 7022
imp 24305 92
all 24306
imp 24307 92
* 7022 602
s 24309
= 7 24310
imp 24311 92
all 24312
imp 24313 92
* 1 24310
+ 24315 5
= 609 24316
imp 24317 92
all 24318
imp 24319 92
imp 24320 92
imp 24314 24321
imp 24322 92
imp 24323 24212
imp 24308 24324
spec 23881 609 3457
spec 24325 602 24326
spec 110 1299 3457
mp 24303 24327 24328
mp 24299 24329 3457
mp 24185 24284 24330
= 187 515
imp 24332 92
all 24333
imp 24334 92
* 1 515
+ 24336 17
= 285 24337
imp 24338 92
all 24339
imp 24340 92
imp 24341 92
imp 24335 24342
imp 24343 92
subst 24344 5 609 3457 3457
mp 24173 24331 24345
subst 24158 602 1 24346 3457
subst 24142 609 5 24143 24347
mp 1117 3457 24348
intro 24349
mp 4541 24124 24350
intro 24351
dne 24352
intro 24353
intro 24354
gen 24355
gen 24356
mp 22675 3457 24357
mp 23611 24358 3457
intro 24359
mp 23614 23823 24360
intro 24361
mp 23617 23780 24362
intro 24363
mp 23778 23779 24364
intro 24365
intro 24366
mp 23640 3457 3457
intro 24368
intro 24369
mp 23642 3457 24370
intro 24371
dne 24372
mp 23640 24367 24373
intro 24374
mp 23611 3457 3457
intro 24376
intro 24377
mp 23642 3457 24378
intro 24379
dne 24380
mp 23611 24375 24381
intro 24382
mp 23643 24383 3457
mp 23744 3457 24384
intro 24385
gen 24386
mp 23645 3457 24387
intro 24388
dne 24389
mp 23714 3457 24390
intro 24391
gen 24392
mp 23648 23687 24393
intro 24394
dne 24395
intro 24396
mp 769 3457 3457
intro 24398
intro 24399
mp 868 3457 24400
intro 24401
dne 24402
mp 769 24397 24403
intro 24404
mp 866 3457 3457
intro 24406
intro 24407
mp 868 3457 24408
intro 24409
dne 24410
mp 866 24405 24411
intro 24412
mp 869 3457 3457
intro 24414
intro 24415
mp 871 3457 24416
intro 24417
dne 24418
mp 869 24413 24419
intro 24420
mp 871 3457 23285
intro 24422
dne 24423
mp 265 24421 24424
intro 24425
mp 872 24426 3457
mp 23623 3457 24427
intro 24428
gen 24429
mp 874 3457 24430
intro 24431
dne 24432
mp 23597 3457 24433
intro 24434
gen 24435
mp 877 3457 24436
intro 24437
dne 24438
intro 24439
gen 24440
gen 24441
gen 24442
mp 921 23571 24443
intro 24444
* 389 609
s 24446
= 7 24447
imp 24448 92
all 24449
imp 24450 92
* 1 24447
+ 24452 5
= 780 24453
imp 24454 92
all 24455
imp 24456 92
imp 24457 92
imp 24451 24458
imp 24459 92
imp 24460 92
all 24461
imp 822 92
all 24463
imp 24464 92
= 1252 277
imp 24466 92
all 24467
imp 24468 92
imp 24469 92
imp 275 24470
imp 24471 92
imp 24472 92
all 24473
imp 24474 92
all 24475
spec 426 602 3457
spec 24476 285 24477
spec 24465 5 24478
= 187 24447
imp 24480 92
all 24481
imp 24482 92
+ 24452 17
= 780 24484
imp 24485 92
all 24486
imp 24487 92
imp 24488 92
imp 24483 24489
imp 24490 92
* 651 780
s 24492
= 7 24493
imp 24494 92
all 24495
imp 24496 92
* 1 24493
+ 24498 5
= 813 24499
imp 24500 92
all 24501
imp 24502 92
imp 24503 92
imp 24497 24504
imp 24505 92
* 651 602
s 24507
= 187 24508
imp 24509 92
all 24510
imp 24511 92
* 1 24508
+ 24513 17
= 609 24514
imp 24515 92
all 24516
imp 24517 92
imp 24518 92
imp 24512 24519
imp 24520 92
= 7 24508
imp 24522 92
all 24523
imp 24524 92
+ 24513 5
= 609 24526
imp 24527 92
all 24528
imp 24529 92
imp 24530 92
imp 24525 24531
imp 24532 92
imp 24533 122
imp 24521 24534
* 653 609
s 24536
= 187 24537
imp 24538 92
all 24539
imp 24540 92
* 1 24537
+ 24542 17
= 780 24543
imp 24544 92
all 24545
imp 24546 92
imp 24547 92
imp 24541 24548
imp 24549 92
= 7 24537
imp 24551 92
all 24552
imp 24553 92
+ 24542 5
= 780 24555
imp 24556 92
all 24557
imp 24558 92
imp 24559 92
imp 24554 24560
imp 24561 92
imp 24562 122
imp 24550 24563
all 24564
* 389 780
s 24566
= 187 24567
imp 24568 92
all 24569
imp 24570 92
* 1 24567
+ 24572 17
= 813 24573
imp 24574 92
all 24575
imp 24576 92
imp 24577 92
imp 24571 24578
imp 24579 92
= 7 24567
imp 24581 92
all 24582
imp 24583 92
+ 24572 5
= 813 24585
imp 24586 92
all 24587
imp 24588 92
imp 24589 92
imp 24584 24590
imp 24591 92
imp 24592 122
imp 24580 24593
all 24594
all 24595
= 1252 552
imp 24597 92
all 24598
imp 24599 92
imp 24600 92
imp 550 24601
imp 24602 92
= 1252 707
imp 24604 92
all 24605
imp 24606 92
imp 24607 92
imp 706 24608
imp 24609 92
imp 24610 122
imp 24603 24611
all 24612
all 24613
all 24614
spec 720 285 3457
spec 24615 145 24616
spec 24596 17 24617
spec 24565 1 24618
spec 24535 5 24619
= 652 285
imp 24621 92
all 24622
imp 24623 92
imp 24506 24533
imp 24624 24625
imp 773 23974
all 24627
spec 24628 17 3457
spec 24626 1 24629
mp 9474 24630 3457
mp 24460 24631 3457
mp 23007 24620 24632
mp 23173 24633 3457
subst 24506 1 5 24634 3457
mp 24491 3457 24635
intro 24636
gen 24637
mp 24462 24479 24638
intro 24639
dne 24640
intro 24641
intro 24642
intro 24643
gen 24644
gen 24645
gen 24646
gen 24647
gen 24648
gen 24649
gen 24650
mp 847 24445 24651
intro 24652
imp 454 374
imp 335 24654
all 24655
+ 285 17
+ 24657 1
= 24658 5
imp 24659 92
all 24660
imp 24661 92
imp 24662 92
imp 24656 24663
imp 24664 92
imp 24665 92
imp 335 24666
imp 24667 92
imp 24668 92
all 24669
+ 602 130
+ 24671 1
= 24672 5
imp 24673 92
all 24674
imp 24675 92
imp 24676 92
imp 377 24677
imp 24678 92
imp 24679 92
imp 335 24680
imp 24681 92
imp 24682 92
all 24683
imp 24684 92
spec 387 131 3457
spec 24685 5 24686
imp 822 284
imp 1014 24688
all 24689
all 24690
imp 24691 92
imp 1084 24692
imp 24693 92
imp 24694 92
all 24695
imp 24696 92
imp 24697 92
all 24698
imp 24699 92
imp 789 740
imp 773 24701
all 24702
all 24703
imp 24704 92
all 24705
imp 20423 374
imp 335 24707
all 24708
imp 822 740
imp 1014 24710
all 24711
all 24712
imp 24713 92
all 24714
imp 24715 92
imp 18204 24716
imp 24709 24717
imp 335 24718
imp 23973 740
imp 601 24720
all 24721
all 24722
imp 24723 92
all 24724
imp 24725 92
imp 20500 24726
imp 377 24727
imp 335 24728
all 24729
= 1514 611
imp 24731 92
all 24732
imp 24733 92
imp 24734 92
imp 608 24735
imp 24736 92
imp 24737 740
imp 601 24738
all 24739
all 24740
imp 24741 92
all 24742
imp 24743 92
imp 23052 24744
imp 377 24745
imp 335 24746
all 24747
all 24748
spec 753 145 3457
spec 24749 130 24750
spec 24730 17 24751
spec 24719 1 24752
mp 335 24753 3457
mp 24656 24754 3457
= 1347 24657
imp 24756 92
all 24757
imp 24758 92
= 1506 24671
imp 24760 92
all 24761
imp 24762 92
imp 24676 18204
imp 24763 24764
imp 126 20500
imp 6048 24766
all 24767
spec 143 145 3457
spec 24768 19689 24769
spec 24765 1 24770
= 19689 19689
spec 24757 5 3457
refl 19689
law 24774
mp 24772 24773 24775
intro 24776
mp 24759 24771 24777
mp 24662 24778 3457
mp 8082 24755 24779
= 3390 1188
imp 24781 92
all 24782
imp 24783 92
+ 1193 285
= 17 24785
imp 24786 92
all 24787
imp 24788 92
imp 24789 92
imp 24784 24790
imp 24791 92
imp 23973 284
imp 1183 24793
all 24794
all 24795
imp 24796 92
imp 24792 24797
imp 24798 92
imp 24799 92
all 24800
imp 24801 92
imp 24802 92
all 24803
imp 24804 92
s 13228
= 652 24806
imp 24807 92
all 24808
imp 24809 92
* 1 24806
+ 24811 145
= 5 24812
imp 24813 92
all 24814
imp 24815 92
imp 24816 92
imp 24810 24817
imp 24818 92
= 145 23629
imp 24820 92
all 24821
imp 24822 92
imp 24823 92
imp 23627 24824
imp 24825 92
= 130 23629
imp 24827 92
all 24828
imp 24829 92
imp 24830 92
imp 23627 24831
imp 24832 92
imp 24826 24833
imp 1014 24834
all 24835
all 24836
imp 24837 92
imp 24819 24838
imp 24839 92
imp 24840 92
all 24841
imp 20423 506
imp 335 24843
all 24844
imp 18208 587
imp 335 24846
all 24847
* 879 145
s 24849
= 187 24850
imp 24851 92
all 24852
imp 24853 92
* 1 24850
+ 24855 17
= 5 24856
imp 24857 92
all 24858
imp 24859 92
imp 24860 92
imp 24854 24861
imp 24862 92
= 285 611
imp 24864 92
all 24865
imp 24866 92
imp 24867 92
imp 608 24868
imp 24869 92
imp 24870 625
imp 1183 24871
all 24872
all 24873
imp 24874 92
imp 24863 24875
imp 24876 92
imp 24877 92
all 24878
imp 24879 92
imp 370 24880
imp 24848 24881
imp 583 24882
imp 370 458
imp 335 24884
all 24885
= 5 23166
imp 24887 92
all 24888
imp 24889 92
imp 24890 92
imp 23165 24891
imp 24892 92
= 602 782
imp 24894 92
all 24895
imp 24896 92
imp 24897 92
imp 779 24898
imp 24899 92
= 130 782
imp 24901 92
all 24902
imp 24903 92
imp 24904 92
imp 779 24905
imp 24906 92
imp 24900 24907
imp 601 24908
all 24909
all 24910
imp 24911 92
imp 24893 24912
imp 24913 92
imp 24914 92
all 24915
imp 24916 92
imp 454 24917
imp 24886 24918
imp 450 24919
all 24920
spec 641 1 3457
spec 640 5 24922
spec 24921 130 24923
spec 24883 17 24924
mp 331 24925 3457
mp 24845 24926 3457
= 24672 17
imp 24928 92
all 24929
imp 24930 92
= 131 24671
imp 24932 92
all 24933
imp 24934 92
+ 609 145
= 146 24936
imp 24937 92
all 24938
imp 24939 92
+ 24936 1
= 24941 5
imp 24942 92
all 24943
imp 24944 92
imp 24945 725
imp 24940 24946
spec 14630 24657 14631
spec 24947 5 24948
+ 17 285
= 24950 24657
spec 24933 285 3457
spec 11542 285 11543
mp 24951 24952 24953
intro 24954
mp 24935 24949 24955
mp 24931 24956 3457
mp 135 24927 24957
imp 23996 284
imp 1295 24959
all 24960
all 24961
imp 24962 92
imp 10302 24963
imp 24964 92
imp 24965 92
all 24966
imp 24967 92
imp 24968 92
all 24969
imp 24970 92
spec 24969 1 3457
imp 822 24833
imp 1014 24973
all 24974
all 24975
imp 24976 92
imp 24819 24977
imp 24978 92
spec 24800 17 3457
mp 24819 3457 3457
= 285 23900
imp 24982 92
all 24983
imp 24984 92
imp 24985 92
imp 23898 24986
imp 24987 92
= 145 23900
imp 24989 92
all 24990
imp 24991 92
imp 24992 92
imp 23898 24993
imp 24994 92
imp 24988 24995
imp 18002 24996
= 285 782
imp 24998 92
all 24999
imp 25000 92
imp 25001 92
imp 779 25002
imp 25003 92
imp 24900 25004
imp 1295 25005
all 25006
spec 25007 5 3457
spec 24997 1 25008
mp 1014 25009 3457
* 389 813
s 25011
= 7 25012
imp 25013 92
all 25014
imp 25015 92
* 1 25012
+ 25017 5
= 1252 25018
imp 25019 92
all 25020
imp 25021 92
imp 25022 92
imp 25016 25023
imp 25024 92
imp 25025 24988
imp 18002 25026
imp 23996 24900
imp 1295 25028
all 25029
spec 25030 5 3457
spec 25027 1 25031
mp 1014 25032 3457
mp 822 25033 3457
mp 24826 25010 25034
intro 25035
intro 25036
gen 25037
gen 25038
mp 24976 24981 25039
intro 25040
mp 24979 24980 25041
intro 25042
mp 24802 24972 25043
intro 25044
intro 25045
mp 24837 3457 3457
intro 25047
intro 25048
mp 24839 3457 25049
intro 25050
dne 25051
mp 24837 25046 25052
intro 25053
intro 24981
intro 25055
mp 24839 3457 25056
intro 25057
dne 25058
mp 24819 25054 25059
intro 25060
mp 24840 25061 3457
mp 24971 3457 25062
intro 25063
gen 25064
mp 24842 24958 25065
intro 25066
dne 25067
mp 24805 3457 25068
intro 25069
gen 25070
mp 24706 24780 25071
intro 25072
dne 25073
intro 25074
mp 24662 3457 3457
intro 25076
intro 25077
mp 24664 3457 25078
intro 25079
dne 25080
mp 24662 25075 25081
intro 25082
mp 24656 3457 3457
intro 25084
intro 25085
mp 24664 3457 25086
intro 25087
dne 25088
mp 24656 25083 25089
intro 25090
mp 24665 3457 3457
intro 25092
intro 25093
mp 24667 3457 25094
intro 25095
dne 25096
mp 24665 25091 25097
intro 25098
mp 24667 3457 3585
intro 25100
dne 25101
mp 335 25099 25102
intro 25103
mp 24668 25104 3457
mp 24700 3457 25105
intro 25106
gen 25107
mp 24670 24687 25108
intro 25109
dne 25110
gen 25111
gen 25112
gen 25113
gen 25114
mp 806 24653 25115
intro 25116
imp 789 24833
imp 1930 25118
all 25119
all 25120
imp 25121 92
all 25122
imp 25123 92
imp 370 25124
all 25125
spec 25125 5 3457
mp 5847 25127 5910
intro 25128
= 187 651
imp 25130 92
all 25131
imp 25132 92
imp 25133 25118
all 25134
all 25135
imp 25136 92
all 25137
imp 25138 92
imp 513 25139
imp 25125 25140
all 25141
imp 269 741
all 25143
all 25144
imp 25145 92
all 25146
imp 25147 92
imp 5887 25148
ind 25125
= 0 277
imp 25151 92
all 25152
imp 25153 92
imp 25154 92
imp 275 25155
imp 25156 92
imp 23636 25157
imp 269 25158
all 25159
all 25160
spec 25146 0 3457
= 755 0
imp 25163 92
all 25164
imp 25165 92
imp 115 5587
imp 25166 25167
spec 9053 0 9054
spec 25168 5 25169
mp 269 25170 3457
mp 5887 25171 5889
mp 9531 9532 25172
intro 25173
dne 25174
intro 25175
intro 25176
gen 25177
gen 25178
mp 25161 25162 25179
intro 25180
intro 25181
mp 25149 25150 25182
mp 370 3457 3457
= 187 653
imp 25185 92
all 25186
imp 25187 92
imp 822 625
imp 25188 25189
all 25190
all 25191
imp 25192 92
all 25193
imp 25194 92
imp 23907 92
all 25196
imp 789 92
all 25198
imp 25199 92
= 813 277
imp 25201 92
all 25202
imp 25203 92
imp 25204 92
imp 275 25205
imp 25206 92
imp 25207 92
all 25208
imp 25209 92
all 25210
spec 426 285 3457
spec 25211 145 25212
spec 25200 5 25213
imp 23973 24907
imp 883 25215
all 25216
all 25217
imp 25218 92
all 25219
imp 25220 92
s 10707
= 187 25222
imp 25223 92
all 25224
imp 25225 92
* 1 25222
+ 25227 17
= 5 25228
imp 25229 92
all 25230
imp 25231 92
imp 25232 92
imp 25226 25233
imp 25234 92
imp 25004 24907
imp 773 25236
all 25237
all 25238
imp 25239 92
imp 25235 25240
imp 25241 92
imp 25242 92
all 25243
imp 20423 1981
imp 335 25245
all 25246
s 10713
= 187 25248
imp 25249 92
all 25250
imp 25251 92
* 1 25248
+ 25253 17
= 5 25254
imp 25255 92
all 25256
imp 25257 92
imp 25258 92
imp 25252 25259
imp 25260 92
= 602 815
imp 25262 92
all 25263
imp 25264 92
imp 25265 92
imp 812 25266
imp 25267 92
= 130 815
imp 25269 92
all 25270
imp 25271 92
imp 25272 92
imp 812 25273
imp 25274 92
imp 25268 25275
imp 1014 25276
all 25277
all 25278
imp 25279 92
imp 25261 25280
imp 25281 92
imp 25282 92
all 25283
imp 25284 92
imp 20423 25285
imp 25247 25286
imp 17377 25287
imp 370 2372
imp 335 25289
all 25290
= 5 24484
imp 25292 92
all 25293
imp 25294 92
imp 25295 92
imp 24483 25296
imp 25297 92
= 609 23966
imp 25299 92
all 25300
imp 25301 92
imp 25302 92
imp 23964 25303
imp 25304 92
= 130 23966
imp 25306 92
all 25307
imp 25308 92
imp 25309 92
imp 23964 25310
imp 25311 92
imp 25305 25312
imp 601 25313
all 25314
all 25315
imp 25316 92
imp 25298 25317
imp 25318 92
imp 25319 92
all 25320
imp 25321 92
imp 18208 25322
imp 25291 25323
imp 17405 25324
all 25325
= 780 611
imp 25327 92
all 25328
imp 25329 92
imp 25330 92
imp 608 25331
imp 25332 92
imp 25333 625
imp 601 25334
all 25335
all 25336
imp 25337 92
imp 597 25338
imp 25339 92
imp 25340 92
all 25341
imp 25342 92
imp 370 25343
imp 590 25344
imp 583 25345
all 25346
all 25347
spec 641 5 3457
spec 25348 130 25349
spec 25326 17 25350
spec 25288 1 25351
mp 450 25352 3457
= 8 609
imp 25354 92
all 25355
imp 25356 92
imp 25357 1981
imp 335 25358
spec 25359 1 3457
mp 335 25360 3457
= 146 602
imp 25362 92
all 25363
imp 25364 92
imp 8082 126
imp 17319 25366
spec 143 1 3457
spec 142 130 25368
spec 25367 285 25369
mp 454 25370 3457
mp 25365 25371 3457
mp 18208 25361 25372
intro 25373
intro 25374
gen 25375
mp 461 25353 25376
= 2100 145
imp 25378 92
all 25379
imp 25380 92
imp 23052 126
imp 24113 25382
spec 142 602 25368
spec 25383 130 25384
* 651 609
s 25386
= 7 25387
imp 25388 92
all 25389
imp 25390 92
* 1 25387
+ 25392 5
= 780 25393
imp 25394 92
all 25395
imp 25396 92
imp 25397 92
imp 25391 25398
imp 25399 92
= 8 780
imp 25401 92
all 25402
imp 25403 92
imp 25400 25404
= 8 813
imp 25406 92
all 25407
imp 25408 92
imp 822 25409
all 25410
= 8 1252
imp 25412 92
all 25413
imp 25414 92
imp 24472 25415
all 25416
all 25417
spec 646 602 3457
spec 25418 285 25419
spec 25411 17 25420
spec 25405 1 25421
mp 23907 25422 3457
mp 25357 25385 25423
mp 25381 25424 3457
mp 454 25377 25425
imp 23996 25275
imp 10471 25427
all 25428
all 25429
imp 25430 92
all 25431
imp 25432 92
spec 25431 1 3457
= 755 609
imp 25435 92
all 25436
imp 25437 92
= 602 24585
imp 25439 92
all 25440
imp 25441 92
imp 25442 92
imp 24584 25443
imp 25444 92
= 145 24585
imp 25446 92
all 25447
imp 25448 92
imp 25449 92
imp 24584 25450
imp 25451 92
imp 25445 25452
imp 25438 25453
= 285 23966
imp 25455 92
all 25456
imp 25457 92
imp 25458 92
imp 23964 25459
imp 25460 92
imp 25305 25461
imp 1183 25462
all 25463
spec 25464 5 3457
spec 25454 1 25465
mp 773 25466 3457
* 389 1252
s 25468
= 7 25469
imp 25470 92
all 25471
imp 25472 92
* 1 25469
+ 25474 5
= 1514 25475
imp 25476 92
all 25477
imp 25478 92
imp 25479 92
imp 25473 25480
imp 25481 92
imp 25482 25445
imp 25438 25483
imp 24020 25305
imp 1183 25485
all 25486
spec 25487 5 3457
spec 25484 1 25488
mp 773 25489 3457
mp 23973 25490 3457
mp 25004 25467 25491
intro 25492
spec 24115 285 24116
spec 7762 285 7763
mp 883 25495 3457
mp 17324 25494 25496
mp 3553 25497 3457
mp 773 25493 25498
mp 24907 3457 25499
intro 25500
* 6 780
s 25502
= 187 25503
imp 25504 92
all 25505
imp 25506 92
* 1 25503
+ 25508 17
= 145 25509
imp 25510 92
all 25511
imp 25512 92
imp 25513 92
imp 25507 25514
imp 25515 92
subst 1625 5 285 3457 4860
* 879 813
s 25518
= 7 25519
imp 25520 92
all 25521
imp 25522 92
* 1 25519
+ 25524 5
= 1252 25525
imp 25526 92
all 25527
imp 25528 92
imp 25529 92
imp 25523 25530
imp 25531 92
* 1299 780
s 25533
= 7 25534
imp 25535 92
all 25536
imp 25537 92
* 1 25534
+ 25539 5
= 145 25540
imp 25541 92
all 25542
imp 25543 92
imp 25544 92
imp 25538 25545
imp 25546 92
= 652 25519
imp 25548 92
all 25549
imp 25550 92
+ 25524 145
= 1252 25552
imp 25553 92
all 25554
imp 25555 92
imp 25556 92
imp 25551 25557
imp 25558 92
* 1299 1252
s 25560
= 3390 25561
imp 25562 92
all 25563
imp 25564 92
* 1 25561
+ 25566 285
= 1514 25567
imp 25568 92
all 25569
imp 25570 92
imp 25571 92
imp 25565 25572
imp 25573 92
= 7 25561
imp 25575 92
all 25576
imp 25577 92
+ 25566 5
= 1514 25579
imp 25580 92
all 25581
imp 25582 92
imp 25583 92
imp 25578 25584
imp 25585 92
imp 25586 3802
imp 25574 25587
* 3701 1514
s 25589
= 187 25590
imp 25591 92
all 25592
imp 25593 92
* 1 25590
+ 25595 17
= 2107 25596
imp 25597 92
all 25598
imp 25599 92
imp 25600 92
imp 25594 25601
imp 25602 92
= 7 25590
imp 25604 92
all 25605
imp 25606 92
+ 25595 5
= 2107 25608
imp 25609 92
all 25610
imp 25611 92
imp 25612 92
imp 25607 25613
imp 25614 92
imp 25615 122
imp 25603 25616
all 25617
* 389 2107
s 25619
= 187 25620
imp 25621 92
all 25622
imp 25623 92
* 1 25620
+ 25625 17
= 5004 25626
imp 25627 92
all 25628
imp 25629 92
imp 25630 92
imp 25624 25631
imp 25632 92
= 7 25620
imp 25634 92
all 25635
imp 25636 92
+ 25625 5
= 5004 25638
imp 25639 92
all 25640
imp 25641 92
imp 25642 92
imp 25637 25643
imp 25644 92
imp 25645 122
imp 25633 25646
all 25647
all 25648
= 5081 552
imp 25650 92
all 25651
imp 25652 92
imp 25653 92
imp 550 25654
imp 25655 92
= 5081 707
imp 25657 92
all 25658
imp 25659 92
imp 25660 92
imp 706 25661
imp 25662 92
imp 25663 122
imp 25656 25664
all 25665
all 25666
all 25667
spec 720 813 3457
spec 25668 780 25669
spec 25649 285 25670
spec 25618 130 25671
spec 25588 1 25672
mp 25559 25673 3457
mp 25532 25674 3457
subst 25547 130 1 25675 3457
intro 25676
* 6 1252
s 25678
= 187 25679
imp 25680 92
all 25681
imp 25682 92
* 1 25679
+ 25684 17
= 1514 25685
imp 25686 92
all 25687
imp 25688 92
imp 25689 92
imp 25683 25690
imp 25691 92
refl 285
law 25693
subst 2373 285 5 25517 25694
subst 25692 5 285 25695 3457
mp 25532 25677 25696
subst 25516 285 5 25517 25697
mp 24907 3457 25698
intro 25699
mp 3553 25501 25700
intro 25701
dne 25702
intro 25703
intro 25704
gen 25705
gen 25706
mp 25218 25434 25707
intro 25708
intro 25709
mp 25239 3457 3457
intro 25711
intro 25712
mp 25241 3457 25713
intro 25714
dne 25715
mp 25239 25710 25716
intro 25717
mp 25235 3457 3457
intro 25719
intro 25720
mp 25241 3457 25721
intro 25722
dne 25723
mp 25235 25718 25724
intro 25725
mp 25242 25726 3457
mp 25433 3457 25727
intro 25728
gen 25729
mp 25244 25426 25730
intro 25731
dne 25732
mp 25221 3457 25733
intro 25734
gen 25735
mp 25197 25214 25736
intro 25737
dne 25738
mp 25195 3457 25739
intro 25740
gen 25741
mp 25123 25184 25742
intro 25743
dne 25744
intro 25745
imp 204 126
imp 9876 25747
spec 142 211 25368
spec 25748 17 25749
spec 120 1 3457
mp 120 25750 25751
mp 513 25752 3457
mp 370 25746 25753
intro 25754
intro 25755
gen 25756
mp 25142 25183 25757
mp 25126 25129 25758
intro 25759
intro 25760
intro 25761
gen 25762
gen 25763
gen 25764
gen 25765
mp 754 25117 25766
intro 25767
+ 560 5
= 25769 285
imp 25770 92
all 25771
imp 25772 92
imp 25773 92
imp 706 25774
imp 25775 92
+ 560 17
= 25777 285
imp 25778 92
all 25779
imp 25780 92
imp 25781 92
imp 550 25782
imp 25783 92
= 755 25222
imp 25785 92
all 25786
imp 25787 92
* 25222 1
+ 25789 130
= 25790 602
imp 25791 92
all 25792
imp 25793 92
imp 25794 92
imp 25788 25795
imp 25796 92
= 7 25222
imp 25798 92
all 25799
imp 25800 92
+ 25789 5
= 25802 602
imp 25803 92
all 25804
imp 25805 92
imp 25806 92
imp 25801 25807
imp 25808 92
imp 25809 1888
imp 25797 25810
* 25248 1
+ 25812 17
= 25813 609
imp 25814 92
all 25815
imp 25816 92
imp 25817 92
imp 25252 25818
imp 25819 92
= 7 25248
imp 25821 92
all 25822
imp 25823 92
+ 25812 5
= 25825 609
imp 25826 92
all 25827
imp 25828 92
imp 25829 92
imp 25824 25830
imp 25831 92
imp 25832 122
imp 25820 25833
all 25834
= 677 780
imp 25836 92
all 25837
imp 25838 92
imp 25839 92
imp 676 25840
imp 25841 92
= 395 780
imp 25843 92
all 25844
imp 25845 92
imp 25846 92
imp 393 25847
imp 25848 92
imp 25849 122
imp 25842 25850
all 25851
all 25852
spec 696 145 3457
spec 25853 270 25854
spec 25835 5 25855
spec 25811 1 25856
+ 25227 5
= 602 25858
imp 25859 92
all 25860
imp 25861 92
imp 25862 92
imp 25801 25863
imp 25864 92
imp 25865 25809
* 604 1
+ 25867 5
= 25868 609
imp 25869 92
all 25870
imp 25871 92
imp 25872 92
imp 608 25873
imp 25874 92
imp 618 25875
all 25876
= 780 277
imp 25878 92
all 25879
imp 25880 92
imp 25881 92
imp 275 25882
imp 25883 92
= 409 780
imp 25885 92
all 25886
imp 25887 92
imp 25888 92
imp 275 25889
imp 25890 92
imp 25884 25891
all 25892
all 25893
spec 701 145 3457
spec 25894 130 25895
spec 25877 17 25896
spec 25866 5 25897
mp 559 25898 3457
mp 25784 25857 25899
spec 25866 1 25897
mp 714 25901 3457
mp 25776 25900 25902
intro 25903
intro 25904
gen 25905
gen 25906
gen 25907
gen 25908
gen 25909
mp 721 25768 25910
intro 25911
mp 275 3457 3457
intro 25913
intro 25914
mp 283 3457 25915
intro 25916
dne 25917
mp 275 3457 25918
mp 281 3457 3457
intro 25920
intro 25921
mp 283 3457 25922
intro 25923
dne 25924
spec 25779 1 3457
* 518 5
+ 25927 17
= 25928 1
subst 2885 145 277 3457 14420
= 25928 42
= 560 551
spec 69 271 3457
spec 25932 1 25933
refl 409
law 25935
subst 25931 408 276 25934 25936
subst 25929 277 145 25930 25937
mp 410 25926 25938
intro 25939
mp 25781 3457 25940
intro 25941
gen 25942
mp 280 25925 25943
intro 25944
dne 25945
mp 413 25919 25946
intro 25947
intro 25948
gen 25949
gen 25950
gen 25951
gen 25952
mp 702 25912 25953
intro 25954
imp 663 92
all 25956
+ 658 17
= 659 25958
= 7528 11541
imp 25960 12088
spec 18323 17 18324
spec 25961 658 25962
+ 8940 145
= 25964 1
* 653 1
+ 25966 130
+ 8940 130
= 25967 25968
= 755 653
imp 25970 92
all 25971
imp 25972 92
= 652 879
imp 25974 92
all 25975
imp 25976 92
+ 1034 130
= 25978 602
+ 25966 145
= 25980 602
imp 25981 222
imp 25979 25982
imp 25977 25983
= 3390 1299
imp 25985 92
all 25986
imp 25987 92
+ 1187 145
= 25989 609
* 879 1
+ 25991 285
= 25992 609
imp 25993 222
imp 25990 25994
imp 25988 25995
all 25996
= 3622 3701
imp 25998 92
all 25999
imp 26000 92
+ 1300 285
= 26002 780
* 1299 1
+ 26004 17
= 26005 780
imp 26006 222
imp 26003 26007
imp 26001 26008
all 26009
all 26010
= 652 7022
imp 26012 92
all 26013
imp 26014 92
+ 5209 130
= 26016 813
* 3701 1
+ 26018 17
= 26019 813
imp 26020 222
imp 26017 26021
imp 26015 26022
all 26023
all 26024
all 26025
all 18254
spec 671 285 3457
spec 26027 145 26028
spec 26026 17 26029
spec 26011 130 26030
spec 25997 1 26031
spec 25984 5 26032
mp 25973 26033 3457
mp 663 26034 3457
mp 660 26035 3457
mp 126 14544 26036
= 3390 879
imp 26038 92
all 26039
imp 26040 92
= 25964 602
= 25967 602
imp 26043 370
imp 26042 26044
imp 26041 26045
= 3622 1299
imp 26047 92
all 26048
imp 26049 92
+ 1187 285
= 26051 609
+ 25991 145
= 26053 609
imp 26054 222
imp 26052 26055
imp 26050 26056
all 26057
= 3659 3701
imp 26059 92
all 26060
imp 26061 92
+ 1300 602
= 26063 780
imp 26064 26007
imp 26062 26065
all 26066
all 26067
spec 26026 130 26029
spec 26068 17 26069
spec 26058 5 26070
spec 26046 1 26071
mp 657 26072 3457
mp 660 26073 3457
mp 663 26074 3457
mp 222 26037 26075
subst 1625 5 1 26076 4860
subst 2624 1 5 26077 4021
refl 25958
law 26079
subst 25969 5 1 26078 26080
= 1 25978
refl 662
law 26083
subst 26082 662 285 3457 26084
subst 3878 662 25958 26081 26085
subst 25965 285 25958 26086 3457
mp 25959 25963 26087
mp 3367 3457 26088
intro 26089
gen 26090
mp 25957 3457 26091
intro 26092
dne 26093
mp 37 3457 26094
intro 26095
gen 26096
mp 680 3457 26097
intro 26098
dne 26099
intro 26100
mp 688 3457 3457
intro 26102
intro 26103
mp 690 3457 26104
intro 26105
dne 26106
mp 688 26101 26107
intro 26108
mp 393 3457 3457
intro 26110
intro 26111
mp 690 3457 26112
intro 26113
dne 26114
mp 393 26109 26115
intro 26116
mp 691 26117 3457
intro 26118
mp 681 3457 3457
intro 26120
intro 26121
mp 683 3457 26122
intro 26123
dne 26124
mp 681 26119 26125
intro 26126
intro 20299
intro 26128
mp 683 3457 26129
intro 26130
dne 26131
mp 676 26127 26132
intro 26133
mp 684 26134 3457
intro 26135
intro 26136
gen 26137
gen 26138
gen 26139
gen 26140
mp 697 25955 26141
intro 26142
s 25964
+ 26144 1
= 26145 25964
imp 26146 92
all 26147
imp 26148 92
spec 199 659 3457
+ 25978 1
= 26151 25964
imp 26152 92
all 26153
imp 26154 92
= 26145 25978
imp 26156 92
all 26157
imp 26158 92
+ 23211 285
s 26160
+ 26161 1
+ 8953 145
= 26162 26163
imp 26164 92
all 26165
imp 26166 92
+ 26163 1
= 26168 5
imp 26169 92
all 26170
imp 26171 92
= 26162 5
imp 26173 92
all 26174
imp 26175 92
imp 26172 26176
imp 26167 26177
* 1299 145
+ 26179 602
s 26180
+ 26181 1
= 26182 17
imp 26183 92
all 26184
imp 26185 92
= 26182 5
imp 26187 92
all 26188
imp 26189 92
imp 126 26190
imp 26186 26191
all 26192
s 659
spec 143 26194 3457
spec 26193 662 26195
spec 26178 659 26196
+ 8940 653
+ 26198 1
= 26199 25978
imp 26200 92
all 26201
imp 26202 92
= 26145 26198
imp 26204 92
all 26205
imp 26206 92
+ 23211 879
= 26162 26208
imp 26209 92
all 26210
imp 26211 92
+ 26208 1
= 26213 5
imp 26214 92
all 26215
imp 26216 92
imp 26217 26176
imp 26212 26218
+ 658 651
spec 26193 26220 26195
spec 26219 662 26221
+ 8940 651
+ 26223 1
= 26224 26198
imp 26225 92
all 26226
imp 26227 92
= 26145 26223
imp 26229 92
all 26230
imp 26231 92
+ 23211 653
= 26162 26233
imp 26234 92
all 26235
imp 26236 92
+ 26233 1
= 26238 5
imp 26239 92
all 26240
imp 26241 92
imp 26242 26176
imp 26237 26243
+ 658 389
spec 26193 26245 26195
spec 26244 26220 26246
= 26194 26245
= 26144 1
imp 26249 26176
spec 128 26194 3457
spec 26250 26245 26251
= 1 26223
addS 658 130
law 26254
refl 26245
law 26256
subst 26253 26245 26194 26255 26257
mp 26248 26252 26258
mp 26232 26247 26259
= 8941 8940
imp 26261 92
all 26262
imp 26263 92
+ 23211 1
= 26265 23211
imp 26266 92
all 26267
imp 26268 92
+ 23211 5
= 26238 26270
imp 26271 92
all 26272
imp 26273 92
imp 8872 26274
imp 26269 26275
+ 26179 1
= 26277 26179
imp 26278 92
all 26279
imp 26280 92
+ 26179 17
+ 26282 1
+ 26179 5
= 26283 26284
imp 26285 92
all 26286
imp 26287 92
imp 126 26288
imp 26281 26289
all 26290
+ 24285 1
= 26292 130
imp 26293 92
all 26294
imp 26295 92
+ 24285 17
+ 26297 1
= 26298 153
imp 26299 92
all 26300
imp 26301 92
imp 126 26302
imp 26296 26303
all 26304
all 26305
spec 162 658 3457
spec 26306 658 26307
spec 26291 389 26308
spec 26276 651 26309
spec 110 658 3457
mp 26264 26310 26311
mp 657 26312 3457
mp 26228 26260 26313
mp 26207 26222 26314
+ 1034 1
= 26316 25978
imp 26317 92
all 26318
imp 26319 92
= 26199 1034
imp 26321 92
all 26322
imp 26323 92
= 26213 8953
imp 26325 92
all 26326
imp 26327 92
= 8954 5
imp 26329 92
all 26330
imp 26331 92
imp 26332 26217
imp 26328 26333
+ 26179 1299
+ 26335 1
= 26336 17
imp 26337 92
all 26338
imp 26339 92
= 26336 5
imp 26341 92
all 26342
imp 26343 92
imp 126 26344
imp 26340 26345
all 26346
spec 143 26220 3457
spec 26347 661 26348
spec 26334 662 26349
* 653 186
+ 26351 1
= 26352 1034
imp 26353 92
all 26354
imp 26355 92
= 26199 26351
imp 26357 92
all 26358
imp 26359 92
* 879 389
= 26213 26361
imp 26362 92
all 26363
imp 26364 92
+ 26361 1
= 26366 5
imp 26367 92
all 26368
imp 26369 92
imp 26370 26217
imp 26365 26371
* 651 6
spec 26347 26373 26348
spec 26372 661 26374
= 26220 26373
= 26198 1
imp 26377 26217
spec 128 26220 3457
spec 26378 26373 26379
= 1 26351
mulS 651 5
law 26382
refl 26373
law 26384
subst 26381 26373 26220 26383 26385
mp 26376 26380 26386
mp 26360 26375 26387
= 26366 1187
imp 26389 92
all 26390
imp 26391 92
imp 5587 26392
imp 23210 26393
= 3659 1299
imp 26395 92
all 26396
imp 26397 92
= 13523 1300
imp 26399 92
all 26400
imp 26401 92
imp 126 26402
imp 26398 26403
all 26404
= 3702 130
imp 26406 92
all 26407
imp 26408 92
* 3701 17
+ 26410 1
= 26411 166
imp 26412 92
all 26413
imp 26414 92
imp 126 26415
imp 26409 26416
all 26417
all 26418
spec 175 651 3457
spec 26419 651 26420
spec 26405 6 26421
spec 26394 1 26422
mp 23206 26423 23244
mp 204 26424 3457
mp 26356 26388 26425
mp 26324 26350 26426
= 662 662
spec 26318 17 3457
mp 26428 26429 26084
intro 26430
mp 26320 26427 26431
mp 26203 26315 26432
mp 26159 26197 26433
= 662 659
= 25978 1
imp 26436 26172
spec 128 662 3457
spec 26437 659 26438
= 1 25964
refl 659
law 26441
subst 26440 659 285 3457 26442
subst 26436 285 659 26443 3457
mp 26435 26439 26444
mp 26155 26434 26445
mp 26149 26150 26446
intro 26447
mp 204 26448 10083
intro 26449
dne 26450
intro 26451
intro 26452
intro 26453
gen 26454
gen 26455
gen 26456
gen 26457
gen 26458
gen 26459
mp 672 26143 26460
intro 26461
mp 222 10153 20015
subst 2624 1 5 3457 4021
mp 122 4475 26464
mp 126 3457 26465
intro 26466
mp 2942 26463 26467
intro 26468
gen 26469
gen 26470
mp 650 26462 26471
intro 26472
+ 5 276
= 26474 145
spec 17317 276 3457
* 5 518
+ 17 26477
= 26478 1
spec 17827 276 17828
subst 26479 277 145 25930 26480
mp 26475 26476 26481
intro 26482
mp 17319 3457 26483
intro 26484
gen 26485
mp 280 25925 26486
intro 26487
dne 26488
intro 26489
gen 26490
gen 26491
gen 26492
gen 26493
mp 647 26473 26494
intro 26495
s 18278
* 26497 1
* 25222 17
s 26499
= 26498 26500
imp 26501 92
all 26502
imp 26503 92
imp 1841 26504
all 26505
imp 26506 92
all 26507
imp 222 458
imp 335 26509
all 26510
* 6 602
s 26512
* 26513 1
* 23894 17
s 26515
= 26514 26516
imp 26517 92
all 26518
imp 26519 92
imp 513 26520
all 26521
imp 26522 92
all 26523
imp 26524 92
imp 26511 26525
imp 450 26526
spec 532 17 3457
spec 26527 5 26528
mp 583 26529 3457
mp 590 26530 3457
+ 25227 130
= 5 26532
imp 26533 92
all 26534
imp 26535 92
imp 26536 92
imp 25788 26537
imp 26538 92
imp 789 24907
imp 773 26540
all 26541
all 26542
imp 26543 92
imp 26539 26544
imp 26545 92
imp 26546 92
all 26547
imp 26548 92
s 25927
* 517 285
+ 26551 17
* 26550 26552
+ 285 26553
= 26554 552
imp 26555 92
all 26556
imp 26557 92
imp 26558 92
imp 550 26559
imp 26560 92
* 25248 130
s 26562
* 10713 609
+ 26564 145
* 26563 26565
+ 609 26566
= 26567 611
imp 26568 92
all 26569
imp 26570 92
imp 26571 92
imp 608 26572
imp 26573 92
imp 618 26574
imp 601 26575
all 26576
all 26577
imp 26578 92
imp 26561 26579
imp 26580 92
s 408
* 270 145
+ 26583 5
* 26582 26584
+ 145 26585
spec 26547 26586 3457
= 25 517
imp 26588 92
all 26589
imp 26590 92
spec 9057 270 9058
= 146 517
imp 26593 92
all 26594
imp 26595 92
imp 8082 139
imp 18200 26597
imp 126 725
imp 1332 26599
all 26600
spec 143 5 3457
spec 26601 130 26602
spec 26598 270 26603
mp 17235 26604 3457
+ 23801 1
= 26606 517
imp 26607 92
all 26608
imp 26609 92
= 146 23801
imp 26611 92
all 26612
imp 26613 92
= 1347 10726
imp 26615 92
all 26616
imp 26617 92
+ 10726 1
= 26619 5
imp 26620 92
all 26621
imp 26622 92
imp 26623 8082
imp 26618 26624
imp 126 18204
imp 8234 26626
all 26627
spec 143 130 3457
spec 26628 5848 26629
spec 26625 270 26630
= 130 5848
spec 19894 5848 19895
= 1 23801
spec 59 130 3457
refl 5848
law 26636
subst 26634 5848 130 26635 26637
mp 26632 26633 26638
mp 26614 26631 26639
= 26619 658
imp 26641 92
all 26642
imp 26643 92
imp 8082 26644
imp 18160 26645
= 322 653
imp 26647 92
all 26648
imp 26649 92
+ 5858 1
= 26651 1034
imp 26652 92
all 26653
imp 26654 92
imp 126 26655
imp 26650 26656
all 26657
= 26651 166
imp 26659 92
all 26660
imp 26661 92
imp 126 26662
imp 583 26663
all 26664
all 26665
spec 175 54 3457
spec 26666 186 26667
spec 26658 130 26668
spec 26646 130 26669
spec 326 17 3457
mp 18156 26670 26671
spec 110 130 3457
mp 9311 26672 26673
mp 26610 26640 26674
mp 26596 26605 26675
mp 26591 26592 26676
mp 550 3457 26677
* 1 26584
+ 26679 145
* 26680 271
+ 26681 5
= 26586 26682
spec 26556 26680 3457
s 560
* 26685 26552
+ 285 26686
* 1 26552
+ 26688 285
* 26689 518
+ 26690 17
= 26687 26691
s 25789
* 10707 602
+ 26694 5
* 26693 26695
+ 602 26696
* 1 26695
+ 26698 602
* 26699 25222
+ 26700 5
= 26697 26701
all 26702
s 25812
* 10713 17
+ 26705 5
* 26704 26706
+ 17 26707
* 1 26706
+ 26709 17
* 26710 25248
+ 26711 5
= 26708 26712
all 26713
all 26714
spec 545 270 3457
spec 26715 145 26716
spec 26703 5 26717
spec 26692 1 26718
mp 26683 26684 26719
intro 26720
mp 26558 26678 26721
intro 26722
mp 26561 3457 26723
= 25867 26566
imp 26725 92
all 26726
imp 26727 92
* 24447 1
= 26729 5
imp 26730 92
all 26731
imp 26732 92
+ 780 5
= 26734 24484
imp 26735 92
all 26736
imp 26737 92
imp 26738 92
imp 24483 26739
imp 26740 92
imp 26733 26741
imp 24491 26742
+ 26694 130
* 26500 26744
= 187 24493
imp 26746 92
all 26747
imp 26748 92
+ 24498 17
= 813 26750
imp 26751 92
all 26752
imp 26753 92
imp 26754 92
imp 26749 26755
imp 26756 92
* 24493 1
= 26758 5
imp 26759 92
all 26760
imp 26761 92
+ 813 5
= 26763 26750
imp 26764 92
all 26765
imp 26766 92
imp 26767 92
imp 26749 26768
imp 26769 92
imp 26762 26770
imp 26757 26771
all 26772
= 187 25012
imp 26774 92
all 26775
imp 26776 92
+ 25017 17
= 1252 26778
imp 26779 92
all 26780
imp 26781 92
imp 26782 92
imp 26777 26783
imp 26784 92
* 25012 1
= 26786 5
imp 26787 92
all 26788
imp 26789 92
+ 1252 5
= 26791 26778
imp 26792 92
all 26793
imp 26794 92
imp 26795 92
imp 26777 26796
imp 26797 92
imp 26790 26798
imp 26785 26799
all 26800
all 26801
= 1514 552
imp 26803 92
all 26804
imp 26805 92
imp 26806 92
imp 550 26807
imp 26808 92
+ 1514 5
= 26810 552
imp 26811 92
all 26812
imp 26813 92
imp 26814 92
imp 550 26815
imp 26816 92
imp 564 26817
imp 26809 26818
all 26819
all 26820
all 26821
spec 578 602 3457
spec 26822 285 26823
spec 26802 5 26824
spec 26773 1 26825
spec 26743 26745 26826
mp 618 26827 3457
= 25867 26563
imp 26829 92
all 26830
imp 26831 92
* 879 609
s 26833
* 26834 145
s 26835
= 26729 26836
imp 26837 92
all 26838
imp 26839 92
* 26836 5
= 26729 26841
imp 26842 92
all 26843
imp 26844 92
imp 26840 26845
= 26758 17
imp 26847 92
all 26848
imp 26849 92
= 26758 72
imp 26851 92
all 26852
imp 26853 92
imp 26850 26854
all 26855
spec 355 26497 3457
spec 26856 26500 26857
spec 26846 26744 26858
* 6 609
s 26860
* 26861 1
= 26862 26836
imp 26863 92
all 26864
imp 26865 92
imp 5836 26866
spec 26867 5 3457
mp 601 26868 3457
mp 26832 26859 26869
mp 26728 26828 26870
intro 26871
intro 26872
gen 26873
gen 26874
mp 26578 26724 26875
intro 26876
mp 26581 26587 26877
intro 26878
mp 26549 3457 26879
intro 26880
gen 26881
mp 26508 26531 26882
intro 26883
dne 26884
intro 26885
intro 26886
intro 26887
gen 26888
gen 26889
gen 26890
gen 26891
mp 642 26496 26892
intro 26893
mp 550 3457 3457
intro 26895
intro 26896
mp 558 3457 26897
intro 26898
dne 26899
mp 550 3457 26900
mp 556 3457 3457
intro 26902
intro 26903
mp 558 3457 26904
intro 26905
dne 26906
= 15422 26532
imp 26908 92
all 26909
imp 26910 92
= 25789 17
imp 26912 92
all 26913
+ 609 130
+ 25253 145
= 26915 26916
imp 26917 92
all 26918
imp 26919 92
* 8 25222
+ 26921 130
= 15422 26922
spec 26918 8 3457
* 18 25248
+ 26925 145
= 11541 26926
* 5 25222
+ 26928 130
refl 602
law 26930
subst 2091 602 26929 3457 26931
* 17 25248
+ 26933 145
+ 26934 1
= 26935 26926
* 25248 5
= 1 26937
refl 25789
law 26939
subst 26938 25789 17 3457 26940
subst 1662 17 25789 26941 3992
+ 26934 26937
= 26943 1
* 1 10711
* 5 10711
+ 286 130
+ 26946 26947
+ 5 26948
+ 13917 26949
+ 26945 26950
+ 1 26951
= 1 26926
= 26926 1
+ 26946 286
+ 5 26955
+ 13917 26956
+ 26945 26957
+ 1 26958
+ 26959 130
* 5 10729
* 17 10729
+ 26962 18958
+ 17 26963
+ 940 26964
+ 26961 26965
+ 5 26966
+ 26967 145
= 26968 1
+ 26958 130
+ 1 26970
+ 26966 145
+ 5 26972
= 26973 8
= 26972 1
+ 26957 130
+ 26945 26976
+ 26965 145
+ 26961 26978
+ 26961 1
= 26979 26980
= 26978 1
+ 26956 130
+ 13917 26983
+ 26964 145
+ 940 26985
+ 940 1
= 26986 26987
= 26985 1
+ 26955 130
+ 5 26990
+ 26963 145
+ 17 26992
= 26993 25
+ 26963 1
+ 18958 1
+ 26962 26996
= 26995 26997
* 130 10864
+ 26999 5
+ 27000 1
+ 26999 8
= 27001 27002
all 27003
spec 23 26946 3457
spec 27004 286 27005
spec 26998 130 27006
refl 26991
law 27008
subst 26994 26990 26948 27007 27009
+ 26964 1
+ 17 26995
= 27011 27012
+ 130 8
= 177 27014
all 27015
spec 23 5 3457
spec 27016 26955 27017
spec 27013 130 27018
subst 26989 26991 26949 27010 27019
refl 26984
law 27021
subst 26988 26983 26949 27020 27022
+ 26965 1
+ 940 27011
= 27024 27025
+ 19076 5
+ 27027 1
+ 19076 8
= 27028 27029
all 27030
spec 23 13917 3457
spec 27031 26956 27032
spec 27026 130 27033
subst 26982 26984 26950 27023 27034
refl 26977
law 27036
subst 26981 26976 26950 27035 27037
+ 26966 1
+ 26961 27024
= 27039 27040
* 17 10864
+ 27042 5
+ 27043 1
+ 27042 8
= 27044 27045
all 27046
spec 23 26945 3457
spec 27047 26957 27048
spec 27041 130 27049
subst 26975 26977 26951 27038 27050
refl 26971
law 27052
subst 26974 26970 26951 27051 27053
+ 26967 1
+ 5 27039
= 27055 27056
spec 23 1 3457
spec 22 26958 27058
spec 27057 130 27059
subst 26969 26971 26952 27054 27060
= 26926 7528
= 26925 1
+ 54 10712
* 13 27064
+ 10729 602
+ 54 27066
* 19752 27067
= 27068 1
+ 26945 13917
+ 1 27070
+ 27071 26956
+ 26961 940
+ 5 27073
+ 27074 26964
= 27075 1
+ 27070 26956
+ 1 27077
+ 27073 26964
+ 5 27079
= 27080 8
+ 27073 1
+ 26961 26987
= 27082 27083
spec 27047 13917 27048
spec 27084 26956 27085
refl 27078
law 27087
subst 27081 27077 26958 27086 27088
+ 27074 1
+ 5 27082
= 27090 27091
spec 22 27070 27058
spec 27092 26956 27093
subst 27076 27078 26959 27089 27094
* 1 27064
* 5 27064
+ 27096 27097
* 5 27067
* 17 27067
+ 27099 27100
= 27101 1
+ 27071 27097
+ 27074 27100
= 27104 27090
= 27100 1
* 5 10712
+ 9944 27107
* 17 27066
+ 16787 27109
= 27110 1
+ 5 27107
+ 17 27109
= 27113 25
+ 10729 1
* 17 27115
+ 26962 73
= 27116 27117
* 130 8
+ 166 344
= 27119 27120
all 27121
spec 77 5 3457
spec 27122 10711 27123
spec 27118 285 27124
refl 27112
law 27126
subst 27114 27107 26955 27125 27127
+ 1 27109
= 27110 27129
refl 27108
law 27131
subst 27130 9944 5 9126 27132
subst 27111 27112 26956 27128 27133
* 17 322
+ 16787 73
= 27135 27136
spec 27122 54 27123
spec 27137 10712 27138
subst 27106 27108 26956 27134 27139
refl 27103
law 27141
subst 27105 27097 26956 27140 27142
+ 1 27100
= 27101 27144
= 27099 1
* 1 10712
+ 55 27147
* 5 27066
+ 9944 27149
= 27150 1
+ 1 27147
+ 5 27149
= 27153 8
* 5 27115
+ 26961 62
= 27155 27156
spec 76 10711 9955
spec 27157 285 27158
refl 27152
law 27160
subst 27154 27147 27070 27159 27161
+ 1 27149
= 27150 27163
refl 27148
law 27165
subst 27164 55 1 9948 27166
subst 27151 27152 27071 27162 27167
spec 9954 10712 9956
subst 27146 27148 27071 27168 27169
refl 27098
law 27171
subst 27145 27096 27071 27170 27172
subst 27102 27103 27072 27143 27173
* 19752 1
+ 62 73
= 27175 27176
spec 83 1 3457
spec 82 5 27178
spec 27177 27064 27179
subst 27069 27098 27072 27174 27180
subst 27069 27072 26959 27095 27181
* 13 25222
* 19752 25248
= 27184 27175
= 25248 1
+ 10712 54
+ 27066 54
= 27188 1
+ 10711 10718
+ 10729 322
+ 54 27115
= 27191 27192
+ 10864 8
+ 10864 1
+ 5 27195
= 27194 27196
all 27197
spec 34 10711 3457
spec 27198 54 27199
spec 27193 285 27200
+ 10711 10748
+ 602 54
+ 10729 27203
= 27204 27115
spec 10723 54 10724
refl 27202
law 27207
subst 27205 10748 10718 27206 27208
+ 27066 1
+ 10729 1506
= 27210 27211
+ 10864 5
+ 27213 1
= 27214 27194
all 27215
spec 23 10711 3457
spec 27216 285 27217
spec 27212 54 27218
subst 27189 27202 27190 27209 27219
subst 27189 27190 27064 27201 27220
s 10712
= 1 27188
+ 10712 0
s 27224
+ 27066 0
s 27226
= 27227 211
add0 10712
law 27229
refl 27225
law 27231
subst 27228 27224 10712 27230 27232
addS 10712 0
law 27234
subst 27189 27225 27222 27233 27235
refl 27187
law 27237
subst 27223 27187 27222 27236 27238
= 25248 211
refl 25222
law 27241
subst 27240 10707 10712 10771 27242
subst 27186 27222 27187 27239 27243
subst 27186 27187 27064 27221 27244
refl 27183
law 27246
subst 27185 25222 27064 27245 27247
= 26925 25253
refl 26921
law 27250
subst 27249 8 13 19778 27251
subst 27063 27183 27065 27248 27252
subst 27063 27065 26959 27182 27253
refl 26922
law 27255
subst 27062 26921 26959 27254 27256
subst 26954 26960 26952 27061 27257
subst 26953 26922 26952 27258 27256
+ 26949 27071
+ 18958 145
+ 26962 27261
+ 17 27262
+ 27263 27074
= 27264 1
+ 13917 26948
+ 26945 27266
+ 1 27267
+ 5 27268
+ 940 27262
+ 26961 27270
+ 5 27271
+ 17 27272
= 27273 1
+ 5 27267
+ 1 27275
+ 17 27271
+ 5 27277
= 27278 8
= 27277 1
+ 5 27266
+ 26945 27281
+ 17 27270
+ 26961 27283
= 27284 26980
+ 17 26987
+ 940 25
= 27286 27287
+ 5 131
= 27014 27289
all 27290
spec 34 5 3457
spec 27291 13917 27292
spec 27288 26948 27293
refl 27282
law 27295
subst 27285 27281 26950 27294 27296
+ 17 26980
+ 26961 25
= 27298 27299
spec 27291 26945 27292
spec 27300 27266 27301
subst 27280 27282 26951 27297 27302
refl 27276
law 27304
subst 27279 27275 26951 27303 27305
spec 27291 1 27292
spec 32 27267 27307
subst 27274 27276 26952 27306 27308
+ 26948 27071
+ 5 27310
+ 27262 27074
+ 17 27312
= 27313 25
= 27312 1
+ 13917 26947
+ 26945 27316
+ 1 27317
+ 26946 27318
+ 940 27261
+ 26961 27320
+ 5 27321
+ 26962 27322
= 27323 1
+ 26946 27317
+ 1 27325
+ 26962 27321
+ 5 27327
= 27328 8
= 27327 1
+ 26946 27316
+ 26945 27331
+ 26962 27320
+ 26961 27333
= 27334 26980
+ 26962 26987
+ 26962 1
+ 940 27337
= 27336 27338
+ 26999 1
+ 5 27340
= 27002 27341
all 27342
spec 34 26946 3457
spec 27343 13917 27344
spec 27339 26947 27345
refl 27332
law 27347
subst 27335 27331 27266 27346 27348
+ 26962 26980
+ 26961 27337
= 27350 27351
spec 27343 26945 27344
spec 27352 27316 27353
subst 27330 27332 27267 27349 27354
refl 27326
law 27356
subst 27329 27325 27267 27355 27357
+ 26962 8
+ 5 27337
= 27359 27360
spec 27343 1 27344
spec 27361 27317 27362
subst 27324 27326 27268 27358 27363
+ 26947 27071
+ 26946 27365
+ 27261 27074
+ 26962 27367
= 27368 27337
= 27367 1
+ 13917 130
+ 26945 27371
+ 1 27372
+ 286 27373
+ 940 145
+ 26961 27375
+ 5 27376
+ 18958 27377
= 27378 1
+ 286 27372
+ 1 27380
+ 18958 27376
+ 5 27382
= 27383 8
= 27382 1
+ 286 27371
+ 26945 27386
+ 18958 27375
+ 26961 27388
= 27389 26980
+ 18958 26987
+ 940 26996
= 27391 27392
+ 19006 8
+ 19006 1
+ 5 27395
= 27394 27396
all 27397
spec 34 286 3457
spec 27398 13917 27399
spec 27393 130 27400
refl 27387
law 27402
subst 27390 27386 27316 27401 27403
+ 18958 26980
+ 26961 26996
= 27405 27406
spec 27398 26945 27399
spec 27407 27371 27408
subst 27385 27387 27317 27404 27409
refl 27381
law 27411
subst 27384 27380 27317 27410 27412
+ 18958 8
+ 5 26996
= 27414 27415
spec 27398 1 27399
spec 27416 27372 27417
subst 27379 27381 27318 27413 27418
+ 130 27071
+ 286 27420
+ 145 27074
+ 18958 27422
= 27423 26996
= 27422 1
+ 130 27070
+ 1 27426
+ 145 27073
+ 5 27428
= 27429 8
= 27428 1
+ 130 13917
+ 26945 27432
+ 145 940
+ 26961 27434
= 27435 26980
spec 7529 13917 7530
refl 27433
law 27438
subst 27436 27432 27371 27437 27439
+ 145 26980
+ 26961 146
= 27441 27442
+ 285 8
+ 5 1347
= 27444 27445
all 27446
spec 34 130 3457
spec 27447 26945 27448
spec 27443 13917 27449
subst 27431 27433 27372 27440 27450
refl 27427
law 27452
subst 27430 27426 27372 27451 27453
spec 27447 1 27448
spec 22376 27070 27455
subst 27425 27427 27373 27454 27456
refl 27421
law 27458
subst 27424 27420 27373 27457 27459
+ 27261 1
+ 18958 146
= 27461 27462
+ 19006 5
+ 27464 1
= 27465 27394
all 27466
spec 23 286 3457
spec 27467 130 27468
spec 27463 27071 27469
subst 27370 27421 27374 27460 27470
subst 27370 27374 27318 27419 27471
refl 27366
law 27473
subst 27369 27365 27318 27472 27474
+ 27262 1
+ 26962 27461
= 27476 27477
spec 27004 26947 27005
spec 27478 27071 27479
subst 27315 27366 27319 27475 27480
subst 27315 27319 27268 27364 27481
refl 27311
law 27483
subst 27314 27310 27268 27482 27484
+ 27263 1
+ 17 27476
= 27486 27487
spec 27016 26948 27017
spec 27488 27071 27489
subst 27265 27311 27269 27485 27490
subst 27265 27269 26952 27309 27491
+ 26949 25789
+ 27263 26937
= 27494 27486
= 26937 1
* 27064 1
* 27067 5
= 27498 1
* 10712 1
+ 58 27500
* 27066 5
+ 251 27502
= 27503 1
+ 1 27500
+ 5 27502
= 27506 8
= 27502 1
+ 21680 1286
* 10729 5
+ 27510 7569
= 27511 1
+ 26945 1286
+ 26961 7569
= 27514 26980
= 1557 10623
spec 69 285 3457
spec 27516 1 27517
refl 27513
law 27519
subst 27515 1286 13917 27518 27520
= 27511 20035
= 27510 1
* 145 13917
* 285 940
= 27525 1
* 7590 285
* 286 1
* 5 1286
= 27528 27529
spec 88 145 7602
spec 27530 285 27531
* 1431 285
* 1747 602
= 27534 10623
spec 21651 1 21652
refl 27533
law 27537
subst 27535 1431 7590 27536 27538
= 1 27534
spec 23455 1 23456
spec 7618 285 27541
subst 27540 27533 27524 27542 27538
subst 27526 27533 27527 27539 27543
subst 27526 27527 26945 27532 27544
* 285 7569
= 27546 1286
refl 21681
law 27548
subst 27547 1286 13917 27518 27549
* 10729 1
* 285 1557
= 27551 27552
spec 23455 285 23456
spec 27553 1 27554
subst 27523 21681 27524 27550 27555
subst 27523 27524 26945 27545 27556
refl 27509
law 27558
subst 27522 21680 26945 27557 27559
subst 27512 27513 27070 27521 27560
* 27066 1
+ 27551 1557
= 27562 27563
* 27213 1
* 10864 1
+ 27566 62
= 27565 27567
all 27568
spec 83 10711 3457
spec 27569 285 27570
spec 27564 1 27571
subst 27508 27509 27070 27561 27572
refl 27505
law 27574
subst 27507 27500 27070 27573 27575
+ 1 27502
= 27503 27577
refl 27501
law 27579
subst 27578 58 1 9643 27580
subst 27504 27505 27071 27576 27581
* 27067 1
+ 58 27562
= 27583 27584
spec 8716 10712 8717
spec 27585 1 27586
subst 27499 27501 27071 27582 27587
= 26937 67
subst 27589 25222 27064 27245 26940
subst 27496 27497 27071 27588 27590
refl 27493
law 27592
subst 27495 25789 27071 27591 27593
+ 1 26937
= 26943 27595
= 26934 1
= 26934 7528
= 26933 1
= 26933 73
refl 26928
law 27601
subst 27600 25222 27064 27245 27602
subst 27599 27097 26956 27140 27603
refl 26929
law 27605
subst 27598 26928 26956 27604 27606
subst 27597 26983 26949 27020 27607
+ 26929 25789
refl 27609
law 27610
subst 27596 26929 26949 27608 27611
subst 26944 27493 27260 27594 27612
subst 26944 27260 26952 27492 27613
subst 26944 26952 26922 27259 27614
subst 26936 25789 17 26942 27615
subst 26927 26929 602 26932 27616
mp 26923 26924 27617
intro 27618
mp 26920 3457 27619
intro 27620
gen 27621
mp 26914 3457 27622
intro 27623
dne 27624
mp 26911 3457 27625
intro 27626
gen 27627
mp 555 26907 27628
intro 27629
dne 27630
mp 569 26901 27631
intro 27632
intro 27633
intro 27634
gen 27635
gen 27636
gen 27637
gen 27638
gen 27639
mp 579 26894 27640
intro 27641
* 756 1874
+ 130 27643
= 27644 1
* 17 9140
* 1 27646
+ 17 2001
+ 5 27648
+ 27647 27649
+ 7581 27650
+ 16276 27651
+ 67 27652
* 5 1874
+ 27654 130
* 27655 651
+ 27656 17
= 1 27657
= 27657 1
+ 27647 27648
+ 7581 27660
+ 16276 27661
+ 67 27662
+ 27663 5
* 5 1996
* 130 9189
* 5 27666
+ 130 7634
+ 27667 27668
+ 16286 27669
+ 27665 27670
+ 9097 27671
+ 27672 17
= 27673 1
+ 27662 5
+ 67 27675
+ 27671 17
+ 9097 27677
+ 9097 1
= 27678 27679
= 27677 1
+ 27661 5
+ 16276 27682
+ 27670 17
+ 27665 27684
+ 27665 1
= 27685 27686
= 27684 1
+ 27660 5
+ 7581 27689
+ 27669 17
+ 16286 27691
+ 16286 1
= 27692 27693
= 27691 1
+ 27648 5
+ 27647 27696
+ 27668 17
+ 27667 27698
+ 27667 1
= 27699 27700
= 27698 1
+ 5 2001
+ 17 27703
+ 130 25
+ 17 131
= 27705 27706
spec 22377 5 22378
spec 27707 2001 27708
+ 2001 5
+ 17 27710
+ 7634 17
+ 130 27712
= 27713 131
+ 7634 1
+ 1 7634
= 27715 27716
spec 15 2001 3457
spec 27717 5 27718
refl 27711
law 27720
subst 27714 27710 27703 27719 27721
+ 27668 1
+ 130 27715
= 27723 27724
spec 22390 2001 22391
spec 27725 5 27726
subst 27702 27711 27704 27722 27727
subst 27702 27704 27649 27709 27728
refl 27697
law 27730
subst 27701 27696 27649 27729 27731
+ 27669 1
+ 27667 27723
= 27733 27734
* 145 9288
* 17 27736
+ 27737 5
+ 27738 1
+ 27737 8
= 27739 27740
all 27741
spec 23 27647 3457
spec 27742 27648 27743
spec 27735 5 27744
subst 27695 27697 27650 27732 27745
refl 27690
law 27747
subst 27694 27689 27650 27746 27748
+ 27670 1
+ 16286 27733
= 27750 27751
* 17 10711
+ 27753 5
+ 27754 1
+ 27753 8
= 27755 27756
all 27757
spec 23 7581 3457
spec 27758 27660 27759
spec 27752 5 27760
subst 27688 27690 27651 27749 27761
refl 27683
law 27763
subst 27687 27682 27651 27762 27764
+ 27671 1
+ 27665 27750
= 27766 27767
* 17 887
+ 27769 5
+ 27770 1
+ 27769 8
= 27771 27772
all 27773
spec 23 16276 3457
spec 27774 27661 27775
spec 27768 5 27776
subst 27681 27683 27652 27765 27777
refl 27676
law 27779
subst 27680 27675 27652 27778 27780
+ 27672 1
+ 9097 27766
= 27782 27783
+ 27710 1
+ 2001 8
= 27785 27786
all 27787
spec 23 67 3457
spec 27788 27662 27789
spec 27784 5 27790
subst 27674 27676 27653 27781 27791
= 27657 42
= 27656 1
+ 7581 17
+ 67 27795
* 27796 13437
+ 16286 130
+ 9097 27798
* 27799 10716
= 27800 1
+ 67 16276
+ 27802 27661
+ 9097 27665
+ 27804 1
+ 9097 27686
= 27805 27806
spec 27788 16276 27789
spec 27807 27661 27808
* 67 13437
* 27795 13437
+ 27810 27811
* 9097 10716
* 27798 10716
+ 27813 27814
= 27815 1
+ 27802 27811
+ 27804 27814
= 27818 27805
= 27814 1
+ 7581 27647
+ 27821 27648
+ 16286 27667
+ 27823 1
+ 16286 27700
= 27824 27825
spec 27758 27647 27759
spec 27826 27648 27827
* 7581 13437
* 17 13437
+ 27829 27830
* 16286 10716
* 130 10716
+ 27832 27833
= 27834 1
+ 27821 27830
+ 27823 27833
= 27837 27824
= 27833 1
+ 16787 2001
* 130 54
+ 27841 7634
= 27842 27716
refl 27840
law 27844
subst 27843 16787 17 16788 27845
* 130 322
+ 27841 344
= 27847 27848
* 145 8
+ 1779 1431
= 27850 27851
all 27852
spec 77 17 3457
spec 27853 54 27854
spec 27849 130 27855
subst 27839 27840 27648 27846 27856
refl 27836
law 27858
subst 27838 27830 27648 27857 27859
+ 1 27833
= 27834 27861
= 27832 1
* 7581 54
* 7581 130
+ 27864 27865
* 16286 54
* 16286 145
+ 27867 27868
= 27869 1
+ 7581 27865
+ 16286 27868
= 27872 27693
= 27868 1
* 2001 130
* 1 27875
* 7634 145
* 5 27877
= 27878 62
spec 7671 130 7672
refl 27876
law 27881
subst 27879 27875 27646 27880 27882
* 16286 1
* 5 7669
= 27884 27885
spec 88 2001 7602
spec 27886 130 27887
subst 27874 27876 27647 27883 27888
refl 27871
law 27890
subst 27873 27865 27647 27889 27891
+ 1 27868
= 27869 27893
spec 56 7581 3457
refl 27866
law 27896
subst 27894 27864 7581 27895 27897
subst 27870 27871 27821 27892 27898
* 16286 322
+ 27867 27884
= 27900 27901
* 27753 8
* 27753 5
* 27753 1
+ 27904 27905
= 27903 27906
all 27907
spec 77 7581 3457
spec 27908 54 27909
spec 27902 130 27910
subst 27863 27866 27821 27899 27911
refl 27831
law 27913
subst 27862 27829 27821 27912 27914
subst 27835 27836 27822 27860 27915
* 27798 1
+ 27884 344
= 27917 27918
* 27754 1
+ 27905 62
= 27920 27921
all 27922
spec 83 7581 3457
spec 27923 17 27924
spec 27919 13437 27925
subst 27820 27831 27822 27916 27926
subst 27820 27822 27661 27828 27927
refl 27817
law 27929
subst 27819 27811 27661 27928 27930
+ 1 27814
= 27815 27932
= 27813 1
* 67 54
* 67 130
+ 27935 27936
* 9097 54
* 9097 145
+ 27938 27939
= 27940 1
+ 67 27936
+ 9097 27939
= 27943 27679
spec 16292 130 16293
refl 27942
law 27946
subst 27944 27936 16276 27945 27947
+ 1 27939
= 27940 27949
spec 56 67 3457
refl 27937
law 27952
subst 27950 27935 67 27951 27953
subst 27941 27942 27802 27948 27954
* 9097 322
+ 27938 16290
= 27956 27957
* 2001 8
* 2001 5
+ 27960 7633
= 27959 27961
all 27962
spec 77 67 3457
spec 27963 54 27964
spec 27958 130 27965
subst 27934 27937 27802 27955 27966
refl 27812
law 27968
subst 27933 27810 27802 27967 27969
subst 27816 27817 27803 27931 27970
* 27799 1
+ 16290 27917
= 27972 27973
* 27710 1
+ 7633 62
= 27975 27976
all 27977
spec 83 67 3457
spec 27978 27795 27979
spec 27974 13437 27980
subst 27801 27812 27803 27971 27981
subst 27801 27803 27663 27809 27982
* 27796 389
* 27799 651
= 27985 27972
refl 27984
law 27987
subst 27986 389 13437 13479 27988
* 1 651
= 27656 27990
= 27655 1
+ 67 7581
+ 27993 17
+ 9097 16286
+ 27995 1
+ 9097 27693
= 27996 27997
spec 27788 7581 27789
spec 27998 17 27999
= 27655 11541
= 27654 1
* 1 27703
* 5 25
+ 9097 62
= 28004 28005
spec 76 5 9955
spec 28006 2001 28007
= 27654 62
= 1874 1
= 1874 42
refl 535
law 28012
subst 28011 439 2001 7593 28013
subst 28010 27710 27703 27719 28014
refl 538
law 28016
subst 28009 535 27703 28015 28017
subst 28002 28003 27993 28008 28018
refl 539
law 28020
subst 28001 538 27993 28019 28021
subst 27992 27994 27796 28000 28022
refl 540
law 28024
subst 27991 539 27796 28023 28025
subst 27794 27984 27797 27989 28026
subst 27794 27797 27663 27983 28027
refl 541
law 28029
subst 27793 540 27663 28028 28030
subst 27659 27664 27653 27792 28031
subst 27658 541 27653 28032 28030
+ 27647 27703
+ 7581 28034
+ 16276 28035
+ 67 28036
+ 17 28037
+ 17 7634
+ 27667 28039
+ 16286 28040
+ 27665 28041
+ 9097 28042
+ 130 28043
= 28044 1
+ 17 28036
+ 67 28046
+ 130 28042
+ 9097 28048
= 28049 27679
= 28048 1
+ 17 28035
+ 16276 28052
+ 130 28041
+ 27665 28054
= 28055 27686
= 28054 1
+ 17 28034
+ 7581 28058
+ 130 28040
+ 16286 28060
= 28061 27693
= 28060 1
+ 27647 27704
+ 130 28039
+ 27667 28065
= 28066 27700
refl 28064
law 28068
subst 28067 27704 27649 27709 28069
+ 130 27700
+ 27667 131
= 28071 28072
spec 22377 27647 22378
spec 28073 27703 28074
subst 28063 28064 27650 28070 28075
refl 28059
law 28077
subst 28062 28058 27650 28076 28078
+ 130 27693
+ 16286 131
= 28080 28081
spec 22377 7581 22378
spec 28082 28034 28083
subst 28057 28059 27651 28079 28084
refl 28053
law 28086
subst 28056 28052 27651 28085 28087
+ 130 27686
+ 27665 131
= 28089 28090
spec 22377 16276 22378
spec 28091 28035 28092
subst 28051 28053 27652 28088 28093
refl 28047
law 28095
subst 28050 28046 27652 28094 28096
+ 130 27679
+ 9097 131
= 28098 28099
spec 22377 67 22378
spec 28100 28036 28101
subst 28045 28047 27653 28097 28102
= 27644 131
= 27643 1
+ 1 1061
+ 54 28106
* 28107 27703
+ 5 7598
+ 54 28109
* 28110 28039
= 28111 1
+ 16276 27821
+ 67 28113
+ 27703 28114
+ 27665 27823
+ 9097 28116
+ 28039 28117
= 28118 1
+ 27647 2001
+ 7581 28120
+ 16276 28121
+ 67 28122
+ 5 28123
+ 27667 7634
+ 16286 28125
+ 27665 28126
+ 9097 28127
+ 17 28128
= 28129 1
+ 5 28122
+ 67 28131
+ 17 28127
+ 9097 28133
= 28134 27679
= 28133 1
+ 5 28121
+ 16276 28137
+ 17 28126
+ 27665 28139
= 28140 27686
= 28139 1
+ 5 28120
+ 7581 28143
+ 17 28125
+ 16286 28145
= 28146 27693
+ 17 27700
+ 27667 25
= 28148 28149
spec 27291 27647 27292
spec 28150 2001 28151
refl 28144
law 28153
subst 28147 28143 28034 28152 28154
+ 17 27693
+ 16286 25
= 28156 28157
spec 27291 7581 27292
spec 28158 28120 28159
subst 28142 28144 28035 28155 28160
refl 28138
law 28162
subst 28141 28137 28035 28161 28163
+ 17 27686
+ 27665 25
= 28165 28166
spec 27291 16276 27292
spec 28167 28121 28168
subst 28136 28138 28036 28164 28169
refl 28132
law 28171
subst 28135 28131 28036 28170 28172
+ 17 27679
+ 9097 25
= 28174 28175
spec 27291 67 27292
spec 28176 28122 28177
subst 28130 28132 28037 28173 28178
+ 2001 28114
+ 5 28180
+ 7634 28117
+ 17 28182
= 28183 25
= 28182 1
+ 2001 28113
+ 67 28186
+ 7634 28116
+ 9097 28188
= 28189 27679
= 28188 1
+ 2001 27821
+ 16276 28192
+ 7634 27823
+ 27665 28194
= 28195 27686
= 28194 1
+ 2001 27647
+ 7581 28198
+ 7634 27667
+ 16286 28200
= 28201 27693
spec 27717 27647 27718
refl 28199
law 28204
subst 28202 28198 28120 28203 28205
+ 7634 27693
+ 16286 27715
= 28207 28208
+ 10711 8
+ 10711 1
+ 5 28211
= 28210 28212
all 28213
spec 34 2001 3457
spec 28214 7581 28215
spec 28209 27647 28216
subst 28197 28199 28121 28206 28217
refl 28193
law 28219
subst 28196 28192 28121 28218 28220
+ 7634 27686
+ 27665 27715
= 28222 28223
spec 28214 16276 28215
spec 28224 27821 28225
subst 28191 28193 28122 28221 28226
refl 28187
law 28228
subst 28190 28186 28122 28227 28229
+ 7634 27679
+ 9097 27715
= 28231 28232
spec 28214 67 28215
spec 28233 28113 28234
subst 28185 28187 28123 28230 28235
refl 28181
law 28237
subst 28184 28180 28123 28236 28238
+ 28039 1
+ 17 27715
= 28240 28241
spec 27016 2001 27017
spec 28242 28114 28243
subst 28119 28181 28124 28239 28244
subst 28119 28124 28037 28179 28245
* 54 27703
* 28106 27703
+ 28247 28248
* 54 28039
* 28109 28039
+ 28250 28251
= 28252 1
+ 27703 28248
+ 28039 28251
= 28255 28240
= 28251 1
+ 16276 27647
+ 27993 28258
+ 27665 27667
+ 27995 28260
= 28261 1
+ 7581 28258
+ 67 28263
+ 16286 28260
+ 9097 28265
= 28266 27679
+ 16286 27686
+ 27665 27693
= 28268 28269
+ 27753 1
+ 5 28271
= 27756 28272
all 28273
spec 34 7581 3457
spec 28274 16276 28275
spec 28270 27647 28276
refl 28264
law 28278
subst 28267 28263 28113 28277 28279
spec 27998 28258 27999
subst 28262 28264 28114 28280 28281
* 1061 27703
+ 28003 28283
* 5 28039
* 7598 28039
+ 28285 28286
= 28287 1
+ 27993 28283
+ 27995 28286
= 28290 27996
= 28286 1
* 1061 5
* 1061 2001
+ 28293 28294
* 7598 17
* 7598 7634
+ 28296 28297
= 28298 1
+ 16276 28294
+ 27665 28297
= 28301 27686
= 28297 1
* 130 2001
* 1 28304
* 145 7634
* 5 28306
= 28307 62
= 28306 1
* 439 130
* 1873 145
= 28311 7590
refl 28310
law 28313
subst 28312 439 2001 7593 28314
= 1 28311
* 145 344
= 17199 28317
spec 7619 17 7620
spec 28318 130 28319
subst 28316 28310 28304 28320 28314
subst 28309 28310 27875 28315 28321
subst 28309 27875 27646 27880 28322
refl 28305
law 28324
subst 28308 28304 27646 28323 28325
spec 7601 2001 7603
subst 28303 28305 27647 28326 28327
refl 28300
law 28329
subst 28302 28294 27647 28328 28330
+ 1 28297
= 28298 28332
= 28296 1
* 5 164
= 28335 62
refl 15219
law 28337
subst 28336 166 7584 13301 28338
spec 7601 5 7603
subst 28334 15219 16276 28339 28340
refl 28295
law 28342
subst 28333 28293 16276 28341 28343
subst 28299 28300 28258 28331 28344
* 7598 25
+ 28296 7599
= 28346 28347
* 1991 8
* 1991 5
* 1991 1
+ 28350 28351
= 28349 28352
all 28353
spec 77 1061 3457
spec 28354 5 28355
spec 28348 2001 28356
subst 28292 28295 28258 28345 28357
refl 28289
law 28359
subst 28291 28283 28258 28358 28360
+ 1 28286
= 28287 28362
refl 28284
law 28364
subst 28363 28003 27993 28008 28365
subst 28288 28289 28259 28361 28366
* 28109 1
+ 62 7599
= 28368 28369
spec 82 1061 27178
spec 28370 27703 28371
subst 28257 28284 28259 28367 28372
subst 28257 28259 28114 28282 28373
refl 28254
law 28375
subst 28256 28248 28114 28374 28376
+ 1 28251
= 28252 28378
= 28250 1
* 54 2001
+ 251 28381
* 54 7634
+ 5858 28383
= 28384 1
+ 5 28381
+ 17 28383
= 28387 25
spec 59 2001 3457
refl 28386
law 28390
subst 28388 28381 2001 28389 28391
+ 1 28383
= 28384 28393
refl 28382
law 28395
subst 28394 251 5 5843 28396
subst 28385 28386 27703 28392 28397
* 54 25
+ 5858 58
= 28399 28400
spec 8696 5 8697
spec 28401 2001 28402
subst 28380 28382 27703 28398 28403
refl 28249
law 28405
subst 28379 28247 27703 28404 28406
subst 28253 28254 28115 28377 28407
* 28110 1
+ 58 28368
= 28409 28410
spec 8716 28106 8717
spec 28411 27703 28412
subst 28112 28249 28115 28408 28413
subst 28112 28115 28037 28246 28414
* 28107 535
* 28110 1874
= 28417 28409
refl 28416
law 28419
subst 28418 535 27703 28015 28420
* 1 1874
= 27643 28422
= 756 1
+ 28106 54
+ 28109 54
= 28426 1
+ 54 1061
+ 1 28428
+ 5 322
= 28430 8664
spec 34 1 3457
spec 33 54 28432
spec 28431 1061 28433
+ 1061 54
+ 1 28435
+ 7598 54
+ 5 28437
= 28438 8
+ 7598 1
+ 1 7598
= 28440 28441
spec 15 1061 3457
spec 28442 54 28443
refl 28436
law 28445
subst 28439 28435 28428 28444 28446
+ 28109 1
+ 5 28440
= 28448 28449
spec 22 1061 27058
spec 28450 54 28451
subst 28427 28436 28429 28447 28452
subst 28427 28429 28107 28434 28453
s 28106
= 1 28426
+ 28106 0
s 28457
+ 28109 0
s 28459
= 28460 211
add0 28106
law 28462
refl 28458
law 28464
subst 28461 28457 28106 28463 28465
addS 28106 0
law 28467
subst 28427 28458 28455 28466 28468
refl 28425
law 28470
subst 28456 28425 28455 28469 28471
= 756 211
= 658 1
* 13437 1
* 10716 5
= 28476 1
+ 58 344
+ 251 1779
= 28479 1
+ 1 344
+ 5 1779
= 28482 8
refl 28481
law 28484
subst 28483 344 1061 7608 28485
+ 1 1779
= 28479 28487
refl 28478
law 28489
subst 28488 58 1 9643 28490
subst 28480 28481 28106 28486 28491
spec 13458 1 13459
subst 28477 28478 28106 28492 28493
= 658 67
refl 394
law 28496
subst 28495 389 13437 13479 28497
subst 28474 28475 28106 28494 28498
refl 534
law 28500
subst 28473 394 28106 28499 28501
subst 28424 28455 28425 28472 28502
subst 28424 28425 28107 28454 28503
refl 536
law 28505
subst 28423 534 28107 28504 28506
subst 28105 28416 28108 28421 28507
subst 28105 28108 28037 28415 28508
refl 537
law 28510
subst 28104 536 28037 28509 28511
subst 27645 28038 27653 28103 28512
subst 27645 27653 541 28033 28513
gen 28514
gen 28515
gen 28516
gen 28517
mp 546 27642 28518
intro 28519
imp 513 26504
all 28521
imp 28522 92
all 28523
imp 28524 92
imp 222 28525
all 28526
spec 28526 1 3457
mp 110 28528 9689
intro 28529
imp 393 26504
all 28531
imp 28532 92
all 28533
imp 28534 92
imp 469 28535
imp 28526 28536
all 28537
imp 5573 524
all 28539
imp 28540 92
all 28541
imp 28542 92
imp 115 28543
ind 28526
s 18213
* 28546 1
* 271 0
s 28548
= 28547 28549
imp 28550 92
all 28551
imp 28552 92
imp 5573 28553
all 28554
spec 28541 0 3457
mp 28555 28556 5601
intro 28557
intro 28558
mp 28544 28545 28559
spec 25748 5 25749
mp 120 28561 25751
mp 469 28562 3457
mp 222 3457 28563
* 25248 17
s 28565
= 26514 28566
imp 28567 92
all 28568
imp 28569 92
imp 17332 28570
all 28571
imp 28572 92
all 28573
imp 28574 92
* 474 5
= 28576 26693
imp 28577 92
all 28578
imp 28579 92
imp 28580 92
all 28581
* 604 5
= 28583 26704
imp 28584 92
all 28585
imp 28586 92
imp 28587 92
all 28588
imp 28589 92
imp 1841 28590
imp 9311 28591
imp 25247 28592
imp 17377 28593
imp 18208 2372
imp 335 28595
all 28596
* 775 5
s 26729
= 28598 28599
imp 28600 92
all 28601
imp 28602 92
imp 28603 92
all 28604
imp 28605 92
imp 469 28606
imp 17319 28607
imp 28597 28608
imp 17405 28609
all 28610
imp 454 2090
imp 335 28612
all 28613
* 808 5
* 24567 1
s 28616
= 28615 28617
imp 28618 92
all 28619
imp 28620 92
imp 28621 92
all 28622
imp 28623 92
imp 469 28624
imp 465 28625
imp 28614 28626
imp 15996 28627
all 28628
all 28629
spec 490 130 3457
spec 28630 17 28631
spec 28611 17 28632
spec 28594 5 28633
mp 450 28634 3457
mp 461 28635 3457
mp 9307 28636 9347
mp 830 28637 3457
* 26834 17
s 28639
= 26862 28640
imp 28641 92
all 28642
imp 28643 92
imp 20283 28644
all 28645
imp 28646 92
all 28647
imp 28648 92
= 7 879
imp 28650 92
all 28651
imp 28652 92
* 25503 1
* 25534 17
s 28655
= 28654 28656
imp 28657 92
all 28658
imp 28659 92
imp 28653 28660
all 28661
imp 28662 92
all 28663
imp 28664 92
* 145 28640
+ 28666 17
* 26834 28667
s 28668
= 26862 28669
imp 28670 92
all 28671
imp 28672 92
imp 20283 28673
all 28674
* 17 26693
+ 28676 1
spec 28663 28677 3457
* 808 1
= 28679 5
imp 28680 92
all 28681
imp 28682 92
s 26937
* 26563 28684
* 130 28684
+ 28686 5
* 25248 28687
s 28688
= 1 28669
* 26834 1
s 28691
* 145 28692
+ 28693 1
* 26834 28694
s 28695
* 26836 28692
= 28696 28697
* 25534 1
s 28699
* 5 28700
+ 28701 1
* 25534 28702
s 28703
* 25534 5
s 28705
* 28706 28700
= 28704 28707
all 28708
spec 501 25248 3457
spec 28709 130 28710
spec 28698 5 28711
refl 28689
law 28713
subst 28690 28689 28685 28712 28714
imp 3145 92
* 26836 28640
= 26862 28717
imp 28718 92
all 28719
imp 28720 92
* 25534 285
s 28722
= 28679 28723
imp 28724 92
all 28725
imp 28726 92
* 28723 5
= 28679 28728
imp 28729 92
all 28730
imp 28731 92
imp 28727 28732
= 26786 17
imp 28734 92
all 28735
imp 28736 92
= 26786 72
imp 28738 92
all 28739
imp 28740 92
imp 28737 28741
all 28742
* 211 602
s 28744
spec 355 28745 3457
spec 28743 26563 28746
spec 28733 28684 28747
= 28654 28723
imp 28749 92
all 28750
imp 28751 92
imp 5836 28752
spec 28753 1 3457
spec 227 145 10152
spec 357 145 17333
mp 20283 28756 3457
mp 20423 28755 28757
mp 28716 28758 3457
mp 1882 28754 28759
mp 26866 28748 28760
mp 28721 3457 28761
intro 28762
* 25534 130
s 28764
* 28723 28765
= 28654 28766
imp 28767 92
all 28768
imp 28769 92
subst 2624 1 145 3457 4021
* 879 780
s 28772
* 28773 1
= 28774 5
imp 28775 92
all 28776
imp 28777 92
* 28684 26563
= 1 28717
* 26836 1
* 1 26836
= 28781 28782
spec 69 26563 3457
spec 28783 28684 28784
refl 28685
law 28786
subst 28780 28685 28779 28785 28787
* 24537 1
= 28789 28640
imp 28790 92
all 28791
imp 28792 92
= 28774 28765
imp 28794 92
all 28795
imp 28796 92
* 28765 5
= 28774 28798
imp 28799 92
all 28800
imp 28801 92
imp 28797 28802
* 1299 813
s 28804
* 28805 1
= 28806 17
imp 28807 92
all 28808
imp 28809 92
= 28806 72
imp 28811 92
all 28812
imp 28813 92
imp 28810 28814
all 28815
spec 355 24508 3457
spec 28816 28684 28817
spec 28803 26563 28818
* 24508 17
= 28820 28684
spec 28791 17 3457
mp 28821 28822 3457
intro 28823
mp 28793 28819 28824
subst 28778 28779 28685 28788 28825
subst 28770 145 1 28771 28826
mp 28721 3457 28827
intro 28828
mp 28716 28763 28829
intro 28830
dne 28831
subst 28683 28685 28689 28715 28832
intro 28833
gen 28834
mp 28675 28678 28835
intro 28836
mp 28665 3457 28837
intro 28838
gen 28839
mp 28579 3457 28840
intro 28841
dne 28842
mp 28649 3457 28843
intro 28844
gen 28845
mp 28582 28638 28846
intro 28847
dne 28848
mp 28575 3457 28849
intro 28850
gen 28851
mp 28524 28564 28852
intro 28853
dne 28854
intro 28855
intro 28856
gen 28857
mp 28538 28560 28858
mp 28527 28530 28859
intro 28860
intro 28861
gen 28862
gen 28863
mp 533 28520 28864
intro 28865
* 17 13257
+ 28867 5
* 130 28868
s 28869
= 28870 1
* 5 3065
* 1 28872
+ 1382 9097
+ 28873 28874
+ 54 28875
s 439
* 28877 13257
= 1 28878
= 28878 1
+ 54 9097
+ 54 1382
* 28881 28882
+ 54 2001
* 28884 13291
= 28885 1
+ 28873 9097
+ 28882 28887
* 5 27646
+ 28889 2001
+ 13291 28890
= 28891 1
+ 1382 28887
+ 54 28893
+ 7584 28890
+ 54 28895
= 28896 322
+ 28889 1
+ 7584 28898
+ 7584 1
+ 28889 28900
= 28899 28901
+ 1996 8
+ 5 13295
= 28903 28904
all 28905
spec 34 1382 3457
spec 28906 28873 28907
spec 28902 9097 28908
refl 28894
law 28910
subst 28897 28893 28875 28909 28911
+ 13291 1
+ 54 28900
= 28913 28914
spec 8666 1382 8667
spec 28915 28887 28916
subst 28892 28894 28876 28912 28917
* 54 28882
* 9097 28882
+ 28919 28920
* 54 13291
* 2001 13291
+ 28922 28923
= 28924 1
+ 28882 28920
+ 13291 28923
= 28927 28913
= 28923 1
+ 9097 28873
+ 2001 1
+ 1 2001
= 28931 28932
spec 15 9097 3457
spec 28933 28873 28934
* 9097 1382
+ 27938 28936
* 2001 54
* 2001 7584
+ 28938 28939
= 28940 1
+ 9097 28936
+ 2001 28939
= 28943 28931
= 28939 1
* 1 3065
* 5 28946
* 5 9140
* 17 28948
= 28949 1
* 67 3065
spec 16292 3065 16293
* 62 3065
* 72 9140
* 1 9140
= 28954 28955
refl 28953
law 28957
subst 28956 62 67 9102 28958
= 1 28954
spec 87 3065 16305
subst 28960 28953 28947 28961 28958
subst 28950 28953 28951 28959 28962
subst 28950 28951 28873 28952 28963
* 17 1382
* 5 28965
* 130 7584
* 17 28967
= 28968 73
= 28967 1
* 1382 17
spec 7643 17 7644
* 73 17
* 166 130
= 28974 1061
refl 28973
law 28976
subst 28975 73 1382 7629 28977
= 1 28974
spec 7655 17 7658
subst 28979 28973 28965 28980 28977
subst 28970 28973 28971 28978 28981
subst 28970 28971 28946 28972 28982
refl 28966
law 28984
subst 28969 28965 28946 28983 28985
spec 19080 1382 19081
subst 28945 28966 28947 28986 28987
subst 28945 28947 28873 28964 28988
refl 28942
law 28990
subst 28944 28936 28873 28989 28991
+ 1 28939
= 28940 28993
spec 56 9097 3457
refl 28937
law 28996
subst 28994 27938 9097 28995 28997
subst 28941 28942 28930 28992 28998
* 2001 322
+ 28938 7633
= 29000 29001
* 7634 8
+ 7635 7669
= 29003 29004
all 29005
spec 77 9097 3457
spec 29006 54 29007
spec 29002 1382 29008
subst 28929 28937 28930 28999 29009
subst 28929 28930 28887 28935 29010
refl 28926
law 29012
subst 28928 28920 28887 29011 29013
+ 1 28923
= 28924 29015
= 28922 1
* 54 1382
+ 2977 29018
* 54 7584
+ 2977 29020
= 29021 1
+ 54 29018
+ 54 29020
= 29024 322
spec 59 1382 3457
refl 29023
law 29027
subst 29025 29018 1382 29026 29028
+ 1 29020
= 29021 29030
refl 29019
law 29032
subst 29031 2977 54 8680 29033
subst 29022 29023 28882 29029 29034
spec 8692 1382 8698
subst 29017 29019 28882 29035 29036
refl 28921
law 29038
subst 29016 28919 28882 29037 29039
subst 28925 28926 28888 29014 29040
* 28884 1
+ 58 7633
= 29042 29043
spec 8716 9097 8717
spec 29044 28882 29045
subst 28886 28921 28888 29041 29046
subst 28886 28888 28876 28918 29047
* 28881 492
* 28884 13257
= 29050 29042
= 13257 1
+ 1382 54
+ 1 7584
= 28900 29054
spec 15 1382 3457
spec 29055 54 29056
s 1382
= 1 13294
= 13294 1
+ 1382 0
s 29061
= 13312 211
add0 1382
law 29064
refl 29062
law 29066
subst 29063 29061 1382 29065 29067
addS 1382 0
law 29069
subst 29060 29062 29058 29068 29070
refl 29053
law 29072
subst 29059 29053 29058 29071 29073
= 13257 211
refl 492
law 29076
subst 29075 73 1382 7629 29077
subst 29052 29058 29053 29074 29078
subst 29052 29053 28882 29057 29079
refl 29049
law 29081
subst 29051 492 28882 29080 29082
* 1 13257
= 28878 29084
= 28877 1
+ 9097 54
spec 28933 54 28934
s 9097
+ 2001 54
= 1 29090
= 29090 1
+ 9097 0
s 29093
+ 2001 0
s 29095
= 29096 211
add0 9097
law 29098
refl 29094
law 29100
subst 29097 29093 9097 29099 29101
addS 9097 0
law 29103
subst 29092 29094 29089 29102 29104
refl 29087
law 29106
subst 29091 29087 29089 29105 29107
= 28877 211
refl 497
law 29110
subst 29109 72 9097 16762 29111
subst 29086 29089 29087 29108 29112
subst 29086 29087 28881 29088 29113
refl 498
law 29115
subst 29085 497 28881 29114 29116
subst 28880 29049 28883 29083 29117
subst 28880 28883 28876 29048 29118
subst 28879 498 28876 29119 29116
+ 28875 54
+ 7584 2001
+ 28889 29122
+ 29123 54
= 29124 1
+ 54 28874
+ 28873 29126
+ 28889 322
+ 54 28898
= 29128 29129
* 17 27666
+ 29131 8
+ 29131 1
+ 5 29133
= 29132 29134
all 29135
spec 34 28873 3457
spec 29136 54 29137
spec 29130 28874 29138
+ 28874 54
+ 28873 29140
+ 29122 54
+ 28889 29142
= 29143 28898
= 29142 1
+ 1382 28881
+ 7584 322
= 29147 28914
spec 28906 54 28907
spec 29148 9097 29149
+ 1382 29087
+ 7584 29090
= 29152 28900
refl 29151
law 29154
subst 29153 29087 28881 29088 29155
+ 29122 1
+ 7584 28931
= 29157 29158
+ 1996 5
+ 29160 1
= 29161 28903
all 29162
spec 23 1382 3457
spec 29163 9097 29164
spec 29159 54 29165
subst 29145 29151 29146 29156 29166
subst 29145 29146 29126 29150 29167
refl 29141
law 29169
subst 29144 29140 29126 29168 29170
+ 29123 1
+ 28889 29157
= 29172 29173
+ 29131 5
+ 29175 1
= 29176 29132
all 29177
spec 23 28873 3457
spec 29178 28874 29179
spec 29174 54 29180
subst 29125 29141 29127 29171 29181
subst 29125 29127 28876 29139 29182
s 28875
= 1 29124
+ 28875 0
s 29186
+ 29123 0
s 29188
= 29189 211
add0 28875
law 29191
refl 29187
law 29193
subst 29190 29186 28875 29192 29194
addS 28875 0
law 29196
subst 29125 29187 29184 29195 29197
refl 29121
law 29199
subst 29185 29121 29184 29198 29200
= 28870 211
= 28869 1
* 1 9097
+ 29204 5
+ 1 29205
* 17 29206
+ 16282 17
+ 5 29208
* 130 29209
= 29210 1
* 17 29205
+ 73 29212
* 130 29208
+ 166 29214
= 29215 1
+ 1382 29212
+ 7584 29214
= 29218 28900
= 29214 1
* 17 29204
+ 29221 72
* 130 16282
+ 29223 439
= 29224 1
+ 28873 72
+ 28889 439
= 29227 28898
refl 29226
law 29229
subst 29228 72 9097 16762 29230
+ 1 439
= 29224 29232
= 29223 1
* 17 9097
* 1 29235
* 5 28304
= 29237 62
= 28304 1
* 9097 17
spec 19080 17 19081
* 72 17
= 28310 1061
refl 29242
law 29244
subst 29243 72 9097 16762 29245
= 1 28310
spec 19090 17 19091
subst 29247 29242 29235 29248 29245
subst 29239 29242 29240 29246 29249
subst 29239 29240 28872 29241 29250
refl 29236
law 29252
subst 29238 29235 28872 29251 29253
* 1382 9097
spec 7643 9097 7644
* 73 9097
* 166 2001
= 29258 7581
refl 29257
law 29260
subst 29259 73 1382 7629 29261
= 1 29258
spec 7655 9097 7658
subst 29263 29257 29221 29264 29261
subst 29234 29257 29255 29262 29265
subst 29234 29255 29236 29256 29266
subst 29234 29236 28873 29254 29267
refl 29222
law 29269
subst 29233 29221 28873 29268 29270
subst 29225 29226 28887 29231 29271
+ 16282 1
* 130 29273
+ 29223 344
= 29274 29275
spec 27853 29204 27854
spec 29276 5 29277
subst 29220 29222 28887 29272 29278
refl 29217
law 29280
subst 29219 29212 28887 29279 29281
+ 1 29214
= 29215 29283
refl 29213
law 29285
subst 29284 73 1382 7629 29286
subst 29216 29217 28893 29282 29287
spec 27853 1 27854
spec 27121 29205 29289
subst 29211 29213 28893 29288 29290
subst 29211 28893 28875 28909 29291
= 28869 344
= 28868 1
+ 29205 1
+ 29208 5
= 29296 1
+ 29204 13
+ 16282 8
+ 5 29273
= 29299 29300
* 17 7634
+ 29302 8
+ 29302 1
+ 5 29304
= 29303 29305
all 29306
spec 34 29204 3457
spec 29307 1 29308
spec 29301 5 29309
+ 29204 8
+ 16282 18
= 29312 29273
refl 29311
law 29314
subst 29313 8 13 19778 29315
+ 29208 1
+ 16282 25
= 29317 29318
+ 29302 5
+ 29320 1
= 29321 29303
all 29322
spec 23 29204 3457
spec 29323 5 29324
spec 29319 1 29325
subst 29297 29311 29298 29316 29326
subst 29297 29298 29206 29310 29327
= 28868 13
= 28867 1
* 5 28882
* 17 13291
= 29332 1
+ 5 29204
spec 17827 29204 17828
* 5 1382
+ 9944 29336
* 17 7584
+ 16787 29338
= 29339 1
+ 5 29336
+ 17 29338
= 29342 25
= 29338 1
* 67 17
spec 16292 17 16293
* 62 17
* 72 130
= 29348 1061
refl 29347
law 29350
subst 29349 62 67 9102 29351
= 1 29348
spec 87 17 16305
subst 29353 29347 29336 29354 29351
subst 29344 29347 29345 29352 29355
subst 29344 29345 29204 29346 29356
refl 29341
law 29358
subst 29343 29336 29204 29357 29359
+ 1 29338
= 29339 29361
refl 29337
law 29363
subst 29362 9944 5 9126 29364
subst 29340 29341 29334 29360 29365
spec 27137 1382 27138
subst 29333 29337 29334 29366 29367
subst 29333 29334 29205 29335 29368
= 28867 73
refl 493
law 29371
subst 29370 492 28882 29080 29372
subst 29330 29331 29205 29369 29373
refl 494
law 29375
subst 29329 493 29205 29374 29376
subst 29294 29295 29206 29328 29377
refl 495
law 29379
subst 29293 494 29206 29378 29380
subst 29203 29207 28875 29292 29381
refl 496
law 29383
subst 29202 495 28875 29382 29384
subst 28871 29184 29121 29201 29385
subst 28871 29121 28876 29183 29386
subst 28871 28876 498 29120 29387
gen 29388
gen 29389
gen 29390
mp 502 28866 29391
intro 29392
* 23894 5
* 24508 1
s 29395
= 29394 29396
imp 29397 92
all 29398
imp 29399 92
imp 29400 92
all 29401
imp 29402 92
= 61 285
imp 29404 92
all 29405
spec 25246 211 3457
spec 326 1 3457
mp 326 29407 29408
spec 17340 130 17341
+ 211 5
= 29411 17
spec 511 5 3457
+ 6 17
= 29414 1
+ 54 13
+ 186 5
= 1 29417
= 29417 1
+ 11534 5
= 29420 1
+ 54 18
= 29422 322
refl 8664
law 29424
subst 29423 8 13 19778 29425
+ 11534 1
+ 54 25
= 29427 29428
spec 8666 5 8667
spec 29429 1 29430
subst 29421 8664 29416 29426 29431
= 29417 13
= 186 1
spec 17827 54 17828
= 1 11540
= 11540 1
= 11549 211
refl 9629
law 29439
subst 29438 9628 5 18884 29440
addS 5 0
law 29442
subst 29437 9629 6 29441 29443
refl 9624
law 29445
subst 29436 9624 6 29444 29446
subst 29434 9624 8662 29435 29447
refl 7
law 29449
subst 29433 6 8662 29448 29450
subst 29419 8663 29416 29432 29451
subst 29418 7 29416 29452 29450
+ 322 5
spec 8665 5 9931
= 29414 42
refl 29411
law 29457
subst 29456 211 322 9650 29458
subst 29415 29454 29416 29455 29459
subst 29415 29416 7 29453 29460
subst 29415 7 17 3457 29461
mp 29412 29413 29462
intro 29463
mp 513 29410 29464
mp 9208 29465 3457
mp 1841 29409 29466
* 25387 5
s 28789
= 29468 29469
imp 29470 92
all 29471
imp 29472 92
imp 29473 92
all 29474
imp 29475 92
* 23894 1
* 23893 23893
* 23893 29478
s 29479
= 29477 29480
imp 29481 92
all 29482
= 322 23893
imp 29484 92
all 29485
imp 29486 92
spec 437 470 3457
= 322 658
imp 29489 92
all 29490
imp 29491 92
imp 335 29492
imp 18160 29493
spec 342 186 3457
spec 29494 285 29495
mp 18156 29496 26671
mp 17405 29497 3457
mp 29487 29488 29498
* 653 780
s 29500
* 29501 5
s 28774
= 29502 29503
imp 29504 92
all 29505
imp 29506 92
imp 29507 92
all 29508
imp 29509 92
* 651 25386
* 9484 29511
+ 29512 5
* 25387 29513
= 29514 29469
imp 29515 92
all 29516
imp 29517 92
* 389 23893
* 3391 29519
+ 29520 1
spec 29508 29521 3457
* 23894 29521
* 24508 29520
s 29524
= 29523 29525
spec 29516 29520 3457
= 29514 1
* 23894 29520
+ 29529 29477
* 25387 29512
+ 29531 29468
= 29532 1
+ 29529 29480
* 25386 25386
* 25386 29535
s 29536
+ 29531 29537
= 29538 1
* 603 29520
s 29540
+ 29529 29541
* 24446 29512
s 29543
+ 29531 29544
= 29545 1
+ 23894 603
* 29547 29520
s 29548
+ 25387 24446
* 29550 29512
s 29551
* 1 29512
s 29553
= 29552 29554
= 1 24537
= 24537 1
+ 389 186
* 29558 602
s 29559
+ 651 389
* 29561 609
s 29562
= 29563 1
+ 23893 603
s 29565
= 1 29550
+ 25387 1
+ 25386 1
s 29569
= 29568 29570
spec 11 23893 3457
spec 29571 603 29572
refl 29547
law 29574
subst 29567 29547 29566 29573 29575
= 29563 211
* 29561 1
+ 661 394
= 29578 29579
+ 653 5
* 29581 1
+ 25966 62
= 29582 29583
all 29584
spec 83 389 3457
spec 29585 186 29586
spec 29580 602 29587
refl 29560
law 29589
subst 29577 29559 29565 29588 29590
subst 29564 29566 29547 29576 29591
s 10665
= 24537 29593
+ 389 17
s 29595
= 1 29561
addS 389 17
law 29598
refl 29558
law 29600
subst 29597 29558 29596 29599 29601
= 653 211
+ 651 130
= 1 29604
refl 29595
law 29606
subst 29605 29595 145 3457 29607
refl 651
law 29609
subst 29603 145 29595 29608 29610
subst 10745 29596 29558 29602 29611
refl 24508
law 29613
subst 29594 651 29558 29612 29614
subst 29557 29560 29547 29592 29615
subst 29556 24508 29547 29616 29614
refl 29549
law 29618
subst 29555 29547 24508 29617 29619
+ 29529 29540
s 29621
+ 29531 29543
s 29623
= 29624 211
= 1 29551
* 29550 1
* 25387 1
* 24446 1
+ 29628 29629
= 29627 29630
+ 29501 5
* 29632 1
* 29501 1
+ 29634 62
= 29633 29635
all 29636
spec 83 23894 3457
spec 29637 603 29638
spec 29631 29520 29639
refl 29548
law 29641
subst 29626 29548 29621 29640 29642
refl 29622
law 29644
subst 29625 29621 29548 29643 29645
addS 29529 29540
law 29647
subst 29546 29622 29549 29646 29648
subst 29546 29549 29525 29620 29649
+ 29531 211
= 29538 29651
= 1 29543
= 29543 1
* 186 3391
* 602 29519
* 29655 29656
* 609 29511
* 1 29658
= 29659 29536
* 389 9484
= 1 29661
= 29661 1
* 389 18225
* 651 9475
= 29665 661
refl 29664
law 29667
subst 29666 18225 602 3457 29668
+ 16282 7584
+ 9097 29670
+ 5 29671
= 1 29665
= 29665 1
+ 5 9097
* 13437 29675
* 10716 27648
= 29677 1
+ 29675 29670
+ 27648 1
+ 17 28931
= 29680 29681
spec 27016 9097 27017
spec 29682 29670 29683
* 54 29675
* 130 29675
+ 29685 29686
* 54 27648
* 145 27648
+ 29688 29689
= 29690 1
+ 29675 29686
+ 27648 29689
= 29693 29680
= 29689 1
+ 7584 16282
spec 13297 16282 13298
* 130 9097
+ 166 29698
* 145 2001
+ 164 29700
= 29701 1
+ 7584 29698
+ 1996 29700
= 29704 13295
= 29700 1
* 5 439
* 17 1873
= 29708 73
refl 29707
law 29710
subst 29709 439 2001 7593 29711
* 7584 17
spec 16318 17 16319
* 166 17
* 164 130
= 29716 1061
refl 29715
law 29718
subst 29717 166 7584 13301 29719
= 1 29716
spec 21668 17 21669
subst 29721 29715 29698 29722 29719
subst 29706 29715 29713 29720 29723
subst 29706 29713 29707 29714 29724
subst 29706 29707 16282 29712 29725
refl 29703
law 29727
subst 29705 29698 16282 29726 29728
+ 1 29700
= 29701 29730
refl 29699
law 29732
subst 29731 166 7584 13301 29733
subst 29702 29703 29696 29729 29734
* 145 25
+ 164 1431
= 29736 29737
* 285 8
+ 1747 1286
= 29739 29740
all 29741
spec 77 130 3457
spec 29742 5 29743
spec 29738 9097 29744
subst 29695 29699 29696 29735 29745
subst 29695 29696 29670 29697 29746
refl 29692
law 29748
subst 29694 29686 29670 29747 29749
+ 1 29689
= 29690 29751
= 29688 1
* 54 9097
+ 251 29754
+ 5858 28381
= 29756 1
+ 5 29754
+ 17 28381
= 29759 25
spec 59 9097 3457
refl 29758
law 29762
subst 29760 29754 9097 29761 29763
+ 1 28381
= 29756 29765
refl 29755
law 29767
subst 29766 251 5 5843 29768
subst 29757 29758 29675 29764 29769
spec 28401 9097 28402
subst 29753 29755 29675 29770 29771
refl 29687
law 29773
subst 29752 29685 29675 29772 29774
subst 29691 29692 29679 29750 29775
spec 13458 29675 13459
subst 29678 29687 29679 29776 29777
subst 29678 29679 29672 29684 29778
* 13437 18225
* 10716 9475
= 29781 13456
= 9475 1
* 11534 5
* 13437 17
= 29785 1
+ 251 72
+ 5858 439
= 29788 1
+ 5 72
+ 17 439
= 29791 25
refl 29790
law 29793
subst 29792 72 9097 16762 29794
= 29788 29232
refl 29787
law 29797
subst 29796 251 5 5843 29798
subst 29789 29790 29675 29795 29799
= 28475 28478
spec 8716 17 8717
spec 29801 5 29802
subst 29786 29787 29675 29800 29803
= 9475 1382
refl 18225
law 29806
subst 29805 186 11534 11564 29807
subst 29783 29784 29675 29804 29808
refl 29780
law 29810
subst 29782 18225 29675 29809 29811
* 1 9475
= 29665 29813
subst 29814 389 13437 13479 29668
subst 29674 29780 29676 29812 29815
subst 29674 29676 29672 29779 29816
subst 29673 29664 29672 29817 29668
* 11534 13434
+ 17 1996
* 13437 29820
= 29821 1
+ 9097 16282
+ 13434 29823
+ 2001 29302
+ 29820 29825
= 29826 1
+ 7584 29823
+ 5 29828
+ 1996 29825
+ 17 29830
= 29831 25
= 29830 1
+ 9097 29696
+ 1996 29302
+ 2001 29835
= 29836 28931
refl 29834
law 29838
subst 29837 29696 29670 29697 29839
+ 1996 28931
+ 2001 13295
= 29841 29842
+ 887 8
+ 887 1
+ 5 29845
= 29844 29846
all 29847
spec 34 7584 3457
spec 29848 9097 29849
spec 29843 16282 29850
subst 29833 29834 29671 29840 29851
refl 29829
law 29853
subst 29832 29828 29671 29852 29854
+ 29820 1
+ 17 13295
= 29856 29857
spec 27016 7584 27017
spec 29858 29823 29859
subst 29827 29829 29672 29855 29860
* 54 13434
* 17 13434
+ 29862 29863
* 54 29820
* 130 29820
+ 29865 29866
= 29867 1
+ 13434 29863
+ 29820 29866
= 29870 29856
= 29866 1
+ 72 29338
* 130 1996
+ 439 29874
= 29875 1
+ 9097 29338
+ 2001 29874
= 29878 28931
= 29874 1
* 9097 130
spec 19080 130 19081
* 439 145
= 29883 7590
refl 29348
law 29885
subst 29884 72 9097 16762 29886
= 1 29883
spec 19090 130 19091
subst 29888 29348 29338 29889 29886
subst 29880 29348 29881 29887 29890
subst 29880 29881 16282 29882 29891
refl 29877
law 29893
subst 29879 29338 16282 29892 29894
+ 1 29874
= 29875 29896
refl 29873
law 29898
subst 29897 72 9097 16762 29899
subst 29876 29877 29823 29895 29900
* 130 25
+ 439 344
= 29902 29903
spec 27853 5 27854
spec 29904 7584 29905
subst 29872 29873 29823 29901 29906
refl 29869
law 29908
subst 29871 29863 29823 29907 29909
+ 1 29866
= 29867 29911
= 29865 1
+ 251 29020
* 54 1996
+ 5858 29915
= 29916 1
+ 5 29020
+ 17 29915
= 29919 25
spec 59 7584 3457
refl 29918
law 29922
subst 29920 29020 7584 29921 29923
+ 1 29915
= 29916 29925
refl 29914
law 29927
subst 29926 251 5 5843 29928
subst 29917 29918 13434 29924 29929
spec 28401 7584 28402
subst 29913 29914 13434 29930 29931
refl 29864
law 29933
subst 29912 29862 13434 29932 29934
subst 29868 29869 29824 29910 29935
spec 29801 13434 29802
subst 29822 29864 29824 29936 29937
subst 29822 29824 29672 29861 29938
* 11534 3391
* 13437 9484
= 29941 28475
refl 29940
law 29943
subst 29942 3391 13434 13483 29944
* 1 9484
= 29661 29946
refl 29655
law 29948
subst 29947 186 11534 11564 29949
subst 29663 29940 29819 29945 29950
subst 29663 29819 29672 29939 29951
subst 29663 29672 29664 29818 29952
subst 29663 29664 23893 29669 29953
subst 29662 29655 23893 29954 29949
* 25386 1
= 29956 29536
= 1 29658
= 29658 1
* 602 389
* 29960 23893
* 609 651
* 29962 25386
* 1 25386
= 29963 29964
spec 12990 389 12991
refl 29961
law 29967
subst 29965 29960 23893 29966 29968
= 1 29963
* 29962 1
* 609 661
= 29971 29972
spec 13017 389 13018
spec 29973 23893 29974
subst 29970 29961 29656 29975 29968
subst 29959 29961 29478 29969 29976
refl 29656
law 29978
subst 29958 29656 29478 29977 29979
refl 29479
law 29981
subst 29957 29478 29656 29980 29982
subst 29660 23893 29655 29955 29983
* 9484 1
* 24446 29985
* 29661 2145
= 29986 29987
* 24492 62
* 658 5044
= 29989 29990
all 29991
* 8940 62
* 1034 73
= 29993 29994
all 29995
all 29996
spec 445 186 3457
spec 29997 602 29998
spec 29992 3391 29999
spec 29988 29519 30000
subst 29654 29657 29479 29984 30001
refl 29540
law 30003
subst 29653 29540 29479 30002 30004
refl 29534
law 30006
subst 29652 29479 29540 30005 30007
subst 29539 29542 29525 29650 30008
+ 29531 1
= 29532 30010
refl 29530
law 30012
subst 30011 29477 29480 3457 30013
subst 29533 29534 29525 30009 30014
+ 29512 1
* 25387 30016
+ 29531 29628
= 30017 30018
* 29501 8
+ 29502 29634
= 30020 30021
all 30022
spec 77 23894 3457
spec 30023 29520 30024
spec 30019 1 30025
subst 29528 29530 29525 30015 30026
mp 29526 29527 30027
intro 30028
mp 29518 29522 30029
intro 30030
mp 29510 3457 30031
intro 30032
gen 30033
mp 29483 29499 30034
intro 30035
dne 30036
mp 29476 3457 30037
intro 30038
gen 30039
mp 29406 29467 30040
intro 30041
dne 30042
mp 29403 3457 30043
intro 30044
gen 30045
mp 468 3457 30046
intro 30047
dne 30048
intro 30049
intro 30050
intro 30051
intro 30052
gen 30053
gen 30054
gen 30055
gen 30056
mp 491 29393 30057
intro 30058
* 1873 72
= 30060 1
* 130 86
* 130 72
* 145 30063
= 30064 1
* 130 16291
* 164 166
= 1 30067
spec 21668 73 21669
refl 441
law 30070
subst 30068 441 30066 30069 30071
= 30064 1431
= 30063 1
* 17 166
= 1 30075
= 30075 1
= 30075 73
refl 16291
law 30079
subst 30078 73 1382 7629 30080
subst 30077 29336 29204 29357 30081
subst 30076 16291 29204 30082 30080
* 17 67
= 29698 1
= 29707 62
refl 2242
law 30087
subst 30086 72 9097 16762 30088
* 1382 5
spec 7643 5 7644
* 73 5
= 29715 1382
refl 30092
law 30094
subst 30093 73 1382 7629 30095
= 1 29715
spec 7655 5 7658
subst 30097 30092 30084 30098 30095
subst 30085 30092 30090 30096 30099
subst 30085 30090 2242 30091 30100
subst 30085 2242 29204 30089 30101
= 30063 344
refl 86
law 30104
subst 30103 62 67 9102 30105
subst 30074 30084 29204 30102 30106
subst 30074 29204 16291 30083 30107
refl 30062
law 30109
subst 30073 86 16291 30108 30110
subst 30065 30066 441 30072 30111
spec 28318 62 28319
subst 30061 30062 441 30112 30113
gen 30114
gen 30115
gen 30116
gen 30117
mp 446 30059 30118
intro 30119
* 17 3065
s 30121
= 18228 30122
imp 30123 92
all 30124
imp 30125 92
s 62
* 6 30127
= 30128 432
spec 30124 30127 3457
s 67
* 211 30131
* 1 8918
s 30133
= 30132 30134
* 6 5
s 30136
* 9818 30137
= 30138 1
+ 8918 30133
+ 8918 30140
+ 8918 30141
+ 1 30142
+ 1 30143
+ 1 30144
+ 54 30145
+ 54 30146
* 211 9431
s 30148
* 6 2991
s 30150
= 1 30151
= 30151 1
+ 30146 54
+ 430 431
+ 430 30155
+ 430 30156
+ 5 30157
+ 5 30158
+ 5 30159
+ 54 30160
+ 30161 54
= 30162 1
+ 30145 54
+ 54 30164
+ 30160 54
+ 54 30166
= 30167 322
= 30166 1
+ 54 30144
+ 1 30170
spec 28431 30144 28433
+ 30144 54
+ 1 30173
+ 30159 54
+ 5 30175
= 30176 8
= 30175 1
+ 54 30143
+ 1 30179
spec 28431 30143 28433
+ 30143 54
+ 1 30182
+ 30158 54
+ 5 30184
= 30185 8
= 30184 1
+ 54 30142
+ 1 30188
spec 28431 30142 28433
+ 30142 54
+ 1 30191
+ 30157 54
+ 5 30193
= 30194 8
= 30193 1
+ 54 30141
+ 8918 30197
+ 430 322
= 30199 10040
spec 10031 54 10032
spec 30200 30141 30201
+ 30141 54
+ 8918 30203
+ 30156 54
+ 430 30205
= 30206 2997
= 30205 1
+ 54 30140
+ 8918 30209
spec 30200 30140 30201
+ 30140 54
+ 8918 30212
+ 30155 54
+ 430 30214
= 30215 2997
= 30214 1
+ 54 30133
+ 8918 30218
spec 30200 30133 30201
+ 30133 54
+ 8918 30221
+ 431 54
+ 430 30223
= 30224 2997
+ 431 1
+ 1 431
= 30226 30227
spec 15 30133 3457
spec 30228 54 30229
refl 30222
law 30231
subst 30225 30221 30218 30230 30232
+ 30155 1
+ 430 30226
= 30234 30235
+ 3065 5
+ 30237 1
= 30238 10028
all 30239
spec 23 8918 3457
spec 30240 30133 30241
spec 30236 54 30242
subst 30217 30222 30219 30233 30243
subst 30217 30219 30209 30220 30244
refl 30213
law 30246
subst 30216 30212 30209 30245 30247
+ 30156 1
+ 430 30234
= 30249 30250
spec 30240 30140 30241
spec 30251 54 30252
subst 30208 30213 30210 30248 30253
subst 30208 30210 30197 30211 30254
refl 30204
law 30256
subst 30207 30203 30197 30255 30257
+ 30157 1
+ 430 30249
= 30259 30260
spec 30240 30141 30241
spec 30261 54 30262
subst 30196 30204 30198 30258 30263
subst 30196 30198 30188 30202 30264
refl 30192
law 30266
subst 30195 30191 30188 30265 30267
+ 30158 1
+ 5 30259
= 30269 30270
spec 22 30142 27058
spec 30271 54 30272
subst 30187 30192 30189 30268 30273
subst 30187 30189 30179 30190 30274
refl 30183
law 30276
subst 30186 30182 30179 30275 30277
+ 30159 1
+ 5 30269
= 30279 30280
spec 22 30143 27058
spec 30281 54 30282
subst 30178 30183 30180 30278 30283
subst 30178 30180 30170 30181 30284
refl 30174
law 30286
subst 30177 30173 30170 30285 30287
+ 30160 1
+ 5 30279
= 30289 30290
spec 22 30144 27058
spec 30291 54 30292
subst 30169 30174 30171 30288 30293
subst 30169 30171 30146 30172 30294
refl 30165
law 30296
subst 30168 30164 30146 30295 30297
+ 30161 1
+ 54 30289
= 30299 30300
spec 8666 30145 8667
spec 30301 54 30302
subst 30163 30165 30147 30298 30303
s 30146
= 1 30162
+ 30146 0
s 30307
+ 30161 0
s 30309
= 30310 211
add0 30146
law 30312
refl 30308
law 30314
subst 30311 30307 30146 30313 30315
addS 30146 0
law 30317
subst 30163 30308 30305 30316 30318
refl 30154
law 30320
subst 30306 30154 30305 30319 30321
= 30151 211
= 30150 1
* 322 9925
+ 5 430
+ 5 30326
+ 54 30327
* 8662 30328
= 30329 1
+ 1 30141
+ 9925 30331
+ 5 30156
+ 30328 30333
= 30334 1
+ 9924 30331
+ 54 30336
+ 30327 30333
+ 54 30338
= 30339 322
= 30338 1
+ 9923 30331
+ 1 30342
+ 30326 30333
+ 5 30344
= 30345 8
= 30344 1
+ 8918 30331
+ 1 30348
+ 430 30333
+ 5 30350
= 30351 8
spec 10027 30141 10033
refl 30349
law 30354
subst 30352 30348 30143 30353 30355
+ 30326 1
= 30357 10026
spec 22 8918 27058
spec 30358 30331 30359
subst 30347 30349 30144 30356 30360
refl 30343
law 30362
subst 30346 30342 30144 30361 30363
+ 30327 1
+ 5 30357
= 30365 30366
spec 22 9923 27058
spec 30367 30331 30368
subst 30341 30343 30145 30364 30369
refl 30337
law 30371
subst 30340 30336 30145 30370 30372
+ 30328 1
+ 54 30365
= 30374 30375
spec 8666 9924 8667
spec 30376 30331 30377
subst 30335 30337 30146 30373 30378
* 54 9925
* 1 9925
+ 30380 30381
* 54 30328
* 5 30328
+ 30383 30384
= 30385 1
+ 9925 30381
+ 30328 30384
= 30388 30374
= 30384 1
* 1 9924
+ 55 30391
* 5 30327
+ 9944 30393
= 30394 1
+ 1 30391
+ 5 30393
= 30397 8
= 30393 1
* 1 9923
+ 8918 30400
* 5 30326
+ 430 30402
= 30403 2997
* 5 8
+ 430 62
= 30405 30406
spec 76 1 9955
spec 30407 8918 30408
refl 30401
law 30410
subst 30404 30400 30140 30409 30411
spec 30407 9923 30408
subst 30399 30401 30141 30412 30413
refl 30396
law 30415
subst 30398 30391 30141 30414 30416
+ 1 30393
= 30394 30418
refl 30392
law 30420
subst 30419 55 1 9948 30421
subst 30395 30396 30331 30417 30422
spec 9954 9924 9956
subst 30390 30392 30331 30423 30424
refl 30387
law 30426
subst 30389 30381 30331 30425 30427
+ 1 30384
= 30385 30429
= 30383 1
* 54 9924
+ 2977 30432
* 54 30327
+ 2977 30434
= 30435 1
+ 54 30432
+ 54 30434
= 30438 322
= 30434 1
* 54 9923
+ 58 30441
* 54 30326
+ 251 30443
= 30444 1
+ 1 30441
+ 5 30443
= 30447 8
= 30443 1
* 54 8918
+ 58 30450
* 54 430
+ 251 30452
= 30453 1
+ 1 30450
+ 5 30452
= 30456 8
spec 59 8918 3457
refl 30455
law 30459
subst 30457 30450 8918 30458 30460
+ 1 30452
= 30453 30462
refl 30451
law 30464
subst 30463 58 1 9643 30465
subst 30454 30455 9923 30461 30466
spec 8696 1 8697
spec 8695 8918 30468
subst 30449 30451 9923 30467 30469
refl 30446
law 30471
subst 30448 30441 9923 30470 30472
+ 1 30443
= 30444 30474
refl 30442
law 30476
subst 30475 58 1 9643 30477
subst 30445 30446 9924 30473 30478
spec 8695 9923 30468
subst 30440 30442 9924 30479 30480
refl 30437
law 30482
subst 30439 30432 9924 30481 30483
+ 1 30434
= 30435 30485
refl 30433
law 30487
subst 30486 2977 54 8680 30488
subst 30436 30437 9925 30484 30489
spec 8692 9924 8698
subst 30431 30433 9925 30490 30491
refl 30382
law 30493
subst 30430 30380 9925 30492 30494
subst 30386 30387 30332 30428 30495
spec 8715 9925 9985
subst 30330 30382 30332 30496 30497
subst 30330 30332 30146 30379 30498
* 322 9431
* 8662 2991
= 30501 8713
refl 30500
law 30503
subst 30502 9431 9925 10001 30504
* 1 2991
= 30150 30506
refl 30148
law 30508
subst 30507 211 322 9650 30509
subst 30324 30500 30325 30505 30510
subst 30324 30325 30146 30499 30511
refl 30149
law 30513
subst 30323 30148 30146 30512 30514
subst 30153 30305 30154 30322 30515
subst 30153 30154 30147 30304 30516
subst 30152 30149 30147 30517 30514
+ 54 9923
* 8660 30519
+ 54 8662
+ 54 30326
* 30521 30522
= 30523 1
+ 1 30331
+ 54 30525
+ 30519 30526
+ 5 30333
+ 54 30528
+ 30522 30529
= 30530 1
+ 9923 30526
+ 54 30532
+ 30326 30529
+ 54 30534
= 30535 322
= 30534 1
+ 8918 30526
+ 1 30538
+ 430 30529
+ 5 30540
= 30541 8
= 30540 1
+ 8918 30525
+ 54 30544
+ 430 30528
+ 54 30546
= 30547 322
= 30546 1
spec 10027 30331 10033
subst 30549 30349 30144 30356 30550
refl 30545
law 30552
subst 30548 30544 30144 30551 30553
spec 30200 30525 30201
subst 30543 30545 30170 30554 30555
refl 30539
law 30557
subst 30542 30538 30170 30556 30558
spec 30358 30526 30359
subst 30537 30539 30171 30559 30560
subst 30537 30171 30146 30172 30561
refl 30533
law 30563
subst 30536 30532 30146 30562 30564
+ 30522 1
+ 54 30357
= 30566 30567
spec 8666 9923 8667
spec 30568 30526 30569
subst 30531 30533 30147 30565 30570
* 54 30519
* 322 30519
+ 30572 30573
* 54 30522
* 8662 30522
+ 30575 30576
= 30577 1
+ 30519 30573
+ 30522 30576
= 30580 30566
= 30576 1
+ 1 30140
+ 30519 30583
+ 5 30155
+ 30522 30585
= 30586 1
+ 9923 30583
+ 54 30588
+ 30326 30585
+ 54 30590
= 30591 322
= 30590 1
+ 8918 30583
+ 1 30594
+ 430 30585
+ 5 30596
= 30597 8
spec 10027 30140 10033
refl 30595
law 30600
subst 30598 30594 30331 30599 30601
spec 30358 30583 30359
subst 30593 30595 30525 30602 30603
refl 30589
law 30605
subst 30592 30588 30525 30604 30606
spec 30568 30583 30569
subst 30587 30589 30526 30607 30608
* 1 30519
+ 30572 30610
* 5 30522
+ 30575 30612
= 30613 1
+ 30519 30610
+ 30522 30612
= 30616 30566
= 30612 1
+ 55 30400
+ 9944 30402
= 30620 1
+ 1 30400
+ 5 30402
= 30623 8
refl 30622
law 30625
subst 30624 30400 30140 30409 30626
+ 1 30402
= 30620 30628
refl 30619
law 30630
subst 30629 55 1 9948 30631
subst 30621 30622 30583 30627 30632
spec 9954 9923 9956
subst 30618 30619 30583 30633 30634
refl 30615
law 30636
subst 30617 30610 30583 30635 30637
+ 1 30612
= 30613 30639
= 30575 1
+ 2977 30441
+ 2977 30443
= 30643 1
+ 54 30441
+ 54 30443
= 30646 322
refl 30645
law 30648
subst 30647 30441 9923 30470 30649
= 30643 30474
refl 30642
law 30652
subst 30651 2977 54 8680 30653
subst 30644 30645 30519 30650 30654
spec 8692 9923 8698
subst 30641 30642 30519 30655 30656
refl 30611
law 30658
subst 30640 30572 30519 30657 30659
subst 30614 30615 30584 30638 30660
spec 8715 30519 9985
subst 30582 30611 30584 30661 30662
subst 30582 30584 30526 30609 30663
refl 30579
law 30665
subst 30581 30573 30526 30664 30666
+ 1 30576
= 30577 30668
refl 30574
law 30670
subst 30669 30572 30519 30657 30671
subst 30578 30579 30527 30667 30672
* 30521 1
+ 58 8713
= 30674 30675
spec 8716 322 8717
spec 30676 30519 30677
subst 30524 30574 30527 30673 30678
subst 30524 30527 30147 30571 30679
* 211 1
s 30681
* 8660 30682
* 30521 30137
= 30684 30674
= 30137 1
+ 9923 54
+ 30326 54
= 30688 1
+ 1 10003
spec 28431 8918 28433
+ 1 10048
+ 5 10050
= 30693 8
refl 30692
law 30695
subst 30694 10048 10003 10049 30696
spec 30358 54 30359
subst 30689 30692 30690 30697 30698
subst 30689 30690 30519 30691 30699
s 9923
= 1 30688
+ 9923 0
s 30703
+ 30326 0
s 30705
= 30706 211
add0 9923
law 30708
refl 30704
law 30710
subst 30707 30703 9923 30709 30711
addS 9923 0
law 30713
subst 30689 30704 30701 30712 30714
refl 30687
law 30716
subst 30702 30687 30701 30715 30717
= 30137 211
= 30136 1
* 322 1
* 8662 5
= 30722 1
+ 58 8918
+ 251 430
= 30725 9946
refl 30724
law 30727
subst 30726 58 1 9643 30728
spec 8715 1 9985
subst 30723 30724 9923 30729 30730
= 30136 67
refl 30681
law 30733
subst 30732 211 322 9650 30734
subst 30720 30721 9923 30731 30735
refl 30682
law 30737
subst 30719 30681 9923 30736 30738
subst 30686 30701 30687 30718 30739
subst 30686 30687 30519 30700 30740
refl 30683
law 30742
subst 30685 30682 30519 30741 30743
* 1 30137
= 30138 30745
s 211
= 9818 1
+ 322 54
+ 8662 54
= 30750 1
+ 54 8750
+ 54 9624
= 30753 322
refl 30752
law 30755
subst 30754 8750 322 9623 30756
spec 8665 54 9931
subst 30751 30752 8660 30757 30758
s 322
= 1 30750
+ 322 0
s 30762
+ 8662 0
s 30764
= 30765 211
add0 322
law 30767
refl 30763
law 30769
subst 30766 30762 322 30768 30770
addS 322 0
law 30772
subst 30751 30763 30760 30771 30773
refl 30749
law 30775
subst 30761 30749 30760 30774 30776
= 9818 211
refl 30747
law 30779
subst 30778 211 322 9650 30780
subst 30748 30760 30749 30777 30781
subst 30748 30749 8660 30759 30782
* 30747 30682
refl 30784
law 30785
subst 30746 30747 8660 30783 30786
subst 30139 30683 30520 30744 30787
subst 30139 30520 30147 30680 30788
subst 30139 30147 30149 30518 30789
subst 30135 211 5 20256 30790
mp 30129 30130 30791
intro 30792
mp 30126 3457 30793
intro 30794
gen 30795
mp 214 20249 30796
intro 30797
dne 30798
intro 30799
gen 30800
mp 438 30120 30801
intro 30802
spec 216 1 3457
mp 210 30804 18474
intro 30805
gen 30806
mp 429 30803 30807
intro 30808
imp 416 92
all 30810
= 25769 17
imp 30812 92
all 30813
imp 30814 92
imp 30815 92
imp 706 30816
imp 30817 92
imp 30818 92
all 30819
imp 30820 92
* 211 5
spec 406 30822 3457
spec 30821 17 30823
imp 714 92
all 30825
imp 30826 92
spec 30825 1 3457
imp 25776 714
* 471 1
+ 30830 5
= 30831 602
imp 30832 92
all 30833
imp 30834 92
imp 30835 92
imp 23627 30836
imp 30837 92
imp 30838 23636
all 30839
= 409 609
imp 30841 92
all 30842
imp 30843 92
imp 30844 92
imp 275 30845
imp 30846 92
= 609 277
imp 30848 92
all 30849
imp 30850 92
imp 30851 92
imp 275 30852
imp 30853 92
imp 30847 30854
all 30855
all 30856
spec 420 130 3457
spec 30857 17 30858
spec 30840 5 30859
spec 30829 1 30860
mp 416 30861 3457
mp 284 30828 30862
intro 30863
mp 30827 3457 30864
intro 30865
gen 30866
mp 30811 30824 30867
intro 30868
dne 30869
gen 30870
gen 30871
gen 30872
mp 427 30809 30873
intro 30874
mp 415 3457 25915
intro 30876
dne 30877
mp 275 3457 30878
mp 413 3457 3457
intro 30880
intro 30881
mp 415 3457 30882
intro 30883
dne 30884
spec 554 1 3457
= 1 25928
subst 30887 409 145 3457 25936
subst 3843 409 277 25937 30888
mp 278 30886 30889
intro 30890
mp 556 3457 30891
intro 30892
gen 30893
mp 412 30885 30894
intro 30895
dne 30896
mp 281 30879 30897
intro 30898
intro 30899
gen 30900
gen 30901
gen 30902
gen 30903
mp 421 30875 30904
intro 30905
= 395 186
imp 30907 92
all 30908
imp 30909 92
imp 30910 92
imp 393 30911
imp 30912 92
imp 30913 92
all 30914
imp 30915 92
imp 405 30916
all 30917
= 20257 0
imp 30919 92
all 30920
imp 30921 92
imp 30922 92
imp 5559 30923
imp 30924 92
imp 30925 92
all 30926
imp 30927 92
ind 405
+ 61 0
= 30930 0
imp 30931 92
all 30932
imp 30933 92
imp 30934 92
imp 326 30935
imp 30936 92
spec 30926 0 3457
mp 326 3457 29408
* 211 0
+ 30940 0
= 30941 0
spec 30932 0 3457
* 6 0
+ 30944 0
= 30945 1
mul0 211
law 30947
add0 30940
law 30949
subst 30946 30940 0 30948 30950
mp 30942 30943 30951
intro 30952
mp 30934 30939 30953
intro 30954
mp 30937 30938 30955
intro 30956
mp 30928 30929 30957
+ 661 5
= 30959 389
imp 30960 92
all 30961
imp 30962 92
imp 30963 92
imp 17332 30964
imp 30965 92
imp 30966 92
all 30967
imp 30968 92
mp 399 3457 3457
intro 30970
intro 30971
mp 401 3457 30972
intro 30973
dne 30974
+ 25966 5
= 30976 651
imp 30977 92
all 30978
imp 30979 92
imp 30980 92
imp 20283 30981
imp 30982 92
imp 30983 92
all 30984
imp 30985 92
= 6 389
imp 30987 92
= 9752 651
imp 30989 92
all 30990
imp 30991 92
+ 661 186
= 30993 389
imp 30994 92
all 30995
imp 30996 92
imp 30997 92
imp 30992 30998
imp 30999 92
spec 30984 6 3457
imp 29434 92
imp 31002 9848
imp 5587 31003
spec 228 6 3457
spec 31004 389 31005
mp 25133 31006 3457
mp 30988 31007 3457
mp 30992 3457 31008
+ 394 6
= 31010 186
spec 30995 1 3457
+ 658 186
= 31013 1
s 395
s 25958
= 31016 211
refl 31015
law 31018
subst 31017 395 17 3457 31019
addS 394 5
law 31021
subst 31014 31015 186 31020 31022
mp 31011 31012 31023
intro 31024
mp 30997 31009 31025
intro 31026
mp 31000 31001 31027
intro 31028
mp 30986 3457 31029
intro 31030
+ 661 0
= 31032 389
imp 31033 92
all 31034
imp 31035 92
imp 31036 92
imp 18160 31037
imp 31038 92
spec 30984 0 3457
spec 326 130 3457
mp 18160 3457 31041
* 389 211
+ 31043 0
= 31044 186
spec 31034 211 3457
+ 26373 0
= 31047 1
+ 394 389
= 26220 1
+ 67 1
+ 67 186
= 31051 31052
= 1 651
= 1 186
refl 6
law 31056
subst 31055 6 389 3457 31057
refl 389
law 31059
subst 31054 389 6 31058 31060
+ 61 6
refl 31062
law 31063
subst 31053 6 389 31061 31064
subst 31050 31010 186 31023 31065
mulS 389 1
law 31067
add0 31043
law 31069
subst 31048 31043 31049 31068 31070
subst 31048 31049 186 31066 31071
mp 31045 31046 31072
intro 31073
mp 31036 31042 31074
intro 31075
mp 31039 31040 31076
intro 31077
mp 30986 3457 31078
intro 31079
mp 30988 31031 31080
intro 31081
dne 31082
mp 30986 3457 31083
intro 31084
gen 31085
mp 398 30975 31086
intro 31087
dne 31088
intro 31089
mp 401 3457 26112
intro 31091
dne 31092
mp 393 31090 31093
mp 30969 3457 31094
intro 31095
gen 31096
mp 404 3457 31097
intro 31098
dne 31099
intro 31100
gen 31101
mp 30918 30958 31102
gen 31103
mp 407 30906 31104
intro 31105
imp 9853 374
imp 335 31107
all 31108
imp 31109 378
imp 31110 92
imp 31111 92
imp 335 31112
imp 31113 92
imp 31114 92
all 31115
imp 31116 92
imp 386 31117
all 31118
imp 1635 374
imp 335 31120
all 31121
imp 31122 218
imp 31123 92
imp 31124 92
imp 335 31125
imp 31126 92
imp 31127 92
all 31128
imp 31129 92
ind 386
= 62 186
imp 31132 92
all 31133
imp 31134 92
imp 1635 31135
imp 335 31136
all 31137
imp 120 92
imp 31138 31139
imp 31140 92
imp 31141 92
imp 326 31142
imp 31143 92
spec 31128 211 3457
= 322 0
imp 31146 92
all 31147
imp 31148 92
spec 199 0 3457
spec 4182 0 5641
mp 335 31151 3457
mp 1635 31152 3457
mp 31149 31150 31153
intro 31154
dne 31155
intro 31156
intro 31157
gen 31158
mp 31138 3457 31159
mp 120 31160 25751
intro 31161
mp 31141 30939 31162
intro 31163
mp 31144 31145 31164
intro 31165
mp 31130 31131 31166
= 8 651
imp 31168 92
all 31169
imp 31170 92
imp 31171 374
imp 335 31172
all 31173
imp 31174 9241
imp 31175 92
imp 31176 92
imp 335 31177
imp 31178 92
imp 31179 92
all 31180
imp 31181 92
* 5 186
= 322 31183
imp 31184 92
all 31185
imp 31186 92
* 17 389
= 62 31188
imp 31189 92
all 31190
imp 31191 92
imp 9853 31192
imp 335 31193
all 31194
= 131 31183
imp 31196 92
all 31197
imp 31198 92
imp 31199 92
imp 31195 31200
imp 31201 92
imp 31202 92
imp 31187 31203
imp 31204 92
spec 31180 9995 3457
spec 341 6 13938
mp 335 31207 3457
spec 326 5 3457
mp 18493 31208 31209
mp 31187 3457 31210
imp 31055 92
spec 16772 186 16774
imp 454 506
imp 335 31214
spec 31215 1 3457
mp 335 31216 3457
spec 357 17 17333
spec 227 186 10152
mp 9853 31219 3457
mp 31212 31220 3457
mp 393 31218 31221
mp 370 31217 31222
mp 374 31213 31223
mp 31192 3457 31224
intro 31225
= 67 31183
spec 31190 5 3457
= 1382 31188
subst 2624 1 186 3457 4021
* 1 389
= 394 31231
spec 69 186 3457
spec 31232 5 31233
subst 31229 186 1 31230 31234
mp 31227 31228 31235
intro 31236
mp 31192 3457 31237
intro 31238
mp 31212 31226 31239
intro 31240
dne 31241
intro 31242
intro 31243
gen 31244
mp 31195 3457 31245
= 8 31183
imp 31247 92
all 31248
imp 31249 92
spec 14630 1 14631
spec 26600 9995 31251
mp 139 31252 3457
spec 365 1 3457
spec 364 6 31254
mp 18493 31255 31209
mp 31250 31253 31256
mp 31199 31246 31257
intro 31258
mp 31202 31211 31259
intro 31260
mp 31205 31206 31261
intro 31262
intro 31263
mp 139 3457 3457
intro 31265
intro 31266
mp 379 3457 31267
intro 31268
dne 31269
mp 139 31264 31270
intro 31271
mp 377 3457 3457
intro 31273
intro 31274
mp 379 3457 31275
intro 31276
dne 31277
mp 377 31272 31278
intro 31279
mp 380 3457 3457
intro 31281
intro 31282
mp 382 3457 31283
intro 31284
dne 31285
mp 380 31280 31286
intro 31287
mp 382 3457 3585
intro 31289
dne 31290
mp 335 31288 31291
intro 31292
mp 383 31293 3457
mp 31182 3457 31294
intro 31295
gen 31296
mp 385 3457 31297
intro 31298
dne 31299
intro 31300
gen 31301
mp 31119 31167 31302
gen 31303
mp 388 31106 31304
intro 31305
+ 16787 1
= 31307 72
imp 31308 92
all 31309
imp 31310 92
= 25 16787
imp 31312 92
all 31313
imp 31314 92
= 131 27841
imp 31316 92
all 31317
imp 31318 92
+ 27841 1
= 31320 5
imp 31321 92
all 31322
imp 31323 92
imp 31324 139
imp 31319 31325
spec 26601 9944 26602
spec 31326 62 31327
= 5 9944
spec 4473 9944 4474
= 1 16787
refl 9944
law 31332
subst 31331 9944 5 9126 31333
mp 31329 31330 31334
mp 31315 31328 31335
= 31320 166
imp 31337 92
all 31338
imp 31339 92
imp 335 31340
imp 9307 31341
= 165 1779
imp 31343 92
all 31344
imp 31345 92
imp 126 31346
imp 9311 31347
all 31348
spec 9235 5 9236
spec 31349 54 31350
spec 31342 1 31351
mp 5847 31352 5910
mp 335 31353 3457
mp 31311 31336 31354
intro 31355
gen 31356
gen 31357
mp 366 31306 31358
intro 31359
+ 11540 1
= 31361 9624
imp 31362 92
all 31363
imp 31364 92
= 19812 18
imp 31366 92
all 31367
imp 31368 92
imp 31369 1332
all 31370
spec 184 5 3457
spec 31371 1 31372
spec 182 54 31373
= 187 9624
imp 31375 92
all 31376
imp 31377 92
= 31361 186
imp 31379 92
all 31380
imp 31381 92
+ 11545 1
= 31383 389
imp 31384 92
all 31385
imp 31386 92
= 31383 5
imp 31388 92
all 31389
imp 31390 92
imp 5587 31391
imp 31387 31392
+ 10746 1
= 31394 17
imp 31395 92
all 31396
imp 31397 92
= 31394 5
imp 31399 92
all 31400
imp 31401 92
imp 126 31402
imp 31398 31403
all 31404
spec 143 9624 3457
spec 31405 6 31406
spec 31393 8750 31407
= 9624 6
imp 29437 31391
spec 128 9624 3457
spec 31410 6 31411
subst 31055 6 8662 29448 31057
subst 29437 8662 6 31413 29435
mp 31409 31412 31414
mp 31382 31408 31415
= 7 9624
imp 31417 92
all 31418
imp 31419 92
spec 9050 8750 9055
mp 191 31421 3457
= 211 8750
spec 9617 8750 9618
subst 9625 8750 322 9623 9640
subst 9616 322 8750 31425 9650
mp 31423 31424 31426
mp 31420 31422 31427
mp 31378 31416 31428
mp 31365 31374 31429
intro 31430
gen 31431
gen 31432
mp 359 31360 31433
intro 31434
= 1431 439
imp 31436 92
all 31437
imp 31438 92
* 130 67
= 31440 72
spec 31437 67 3457
* 145 9097
= 31443 1
* 344 5
* 1779 17
= 31446 1382
refl 31445
law 31448
subst 31447 344 17 3457 31449
= 1 31446
spec 7615 5 7621
subst 31451 31445 31440 31452 31449
subst 31444 31445 72 31450 31453
mp 31441 31442 31454
intro 31455
mp 31439 3457 31456
intro 31457
gen 31458
mp 347 3457 31459
intro 31460
dne 31461
intro 31462
gen 31463
gen 31464
gen 31465
mp 356 31435 31466
intro 31467
+ 2977 1
= 31469 72
imp 31470 92
all 31471
imp 31472 92
= 31469 5
imp 31474 92
all 31475
imp 31476 92
imp 31477 335
imp 2981 31478
spec 4183 2977 4184
spec 31479 62 31480
= 54 2977
imp 8422 335
spec 128 54 3457
spec 31483 2977 31484
mp 31482 31485 10115
mp 2981 31481 31486
= 31469 166
imp 31488 92
all 31489
imp 31490 92
imp 335 31491
imp 583 31492
= 26651 1779
imp 31494 92
all 31495
imp 31496 92
imp 126 31497
imp 450 31498
all 31499
spec 26666 5 26667
spec 31500 54 31501
spec 31493 1 31502
mp 331 31503 3457
mp 335 31504 3457
mp 31473 31487 31505
intro 31506
intro 31507
gen 31508
gen 31509
mp 343 31468 31510
intro 31511
gen 18499
mp 327 31512 31513
intro 31514
= 54 258
imp 31516 92
all 31517
imp 31518 92
imp 31519 92
imp 256 31520
imp 31521 92
= 54 277
imp 31523 92
all 31524
imp 31525 92
imp 31526 92
imp 275 31527
imp 31528 92
s 7598
+ 31530 1
= 31531 291
imp 31532 92
all 31533
imp 31534 92
+ 296 7598
= 54 31536
imp 31537 92
all 31538
imp 31539 92
imp 31540 92
imp 31535 31541
imp 31542 92
imp 31529 31543
imp 269 31544
all 31545
all 31546
imp 31522 92
imp 31547 31548
imp 31549 92
imp 31550 92
imp 31522 31551
imp 31552 92
imp 31553 92
all 31554
imp 31555 92
spec 318 54 3457
s 2977
= 250 31558
imp 31559 92
all 31560
imp 31561 92
* 1 31558
+ 31563 54
= 54 31564
imp 31565 92
all 31566
imp 31567 92
imp 31568 92
imp 31562 31569
imp 31570 92
* 186 54
s 31572
= 7 31573
imp 31574 92
all 31575
imp 31576 92
* 1 31573
+ 31578 5
= 54 31579
imp 31580 92
all 31581
imp 31582 92
imp 31583 92
imp 31577 31584
imp 31585 92
+ 13307 1
* 289 54
s 31588
= 31587 31589
imp 31590 92
all 31591
imp 31592 92
* 1 31589
+ 31594 7584
= 54 31595
imp 31596 92
all 31597
imp 31598 92
imp 31599 92
imp 31593 31600
imp 31601 92
imp 31586 31602
imp 269 31603
all 31604
all 31605
imp 31571 92
imp 31606 31607
imp 31608 92
imp 31609 92
imp 31571 31610
imp 31611 92
spec 31554 54 3457
= 8611 31558
spec 31560 0 3457
= 1 31558
= 31558 1
= 31558 211
refl 31558
law 31619
subst 31618 2977 54 8680 31620
subst 31617 249 8615 8631 31621
subst 31616 31558 8615 31622 31620
subst 8614 8615 31558 31623 8643
mp 31614 31615 31624
intro 31625
mp 31562 3457 31626
* 0 31558
+ 31628 54
= 54 31629
spec 31566 0 3457
= 1 31629
= 31629 1
+ 0 54
spec 3 54 3457
= 31629 8750
= 31628 1
* 0 8615
spec 52 8615 3457
= 31628 51
refl 31628
law 31641
subst 31640 31558 8615 31622 31642
subst 31637 31638 0 31639 31643
refl 31629
law 31645
subst 31636 31628 0 31644 31646
subst 31633 31634 54 31635 31647
subst 31632 31629 54 31648 31646
mp 31630 31631 31649
intro 31650
mp 31568 31627 31651
intro 31652
mp 31571 3457 31653
mp 31606 3457 25179
mp 31571 31655 31653
intro 31656
mp 31609 31654 31657
intro 31658
mp 31612 31613 31659
intro 31660
mp 31556 31557 31661
intro 31662
gen 31663
mp 321 31515 31664
intro 31665
= 239 238
= 238 21634
imp 31668 17372
imp 9208 31669
= 21634 239
imp 31671 1613
imp 1332 31672
all 31673
spec 244 5 3457
spec 31674 17 31675
spec 31670 1 31676
mp 465 31677 9245
* 130 6
= 1 31679
refl 238
law 31681
subst 31680 238 239 3457 31682
mp 31667 31678 31683
subst 1625 5 17 31684 4860
mp 37 3457 31685
intro 31686
= 21634 238
imp 31688 3367
imp 150 31689
* 145 211
= 31691 239
imp 31692 4141
imp 14627 31693
all 31694
spec 244 17 3457
spec 31695 5 31696
spec 31690 1 31697
mp 135 31698 3457
mp 240 31699 3457
mp 37 3457 31700
intro 31701
mp 9240 31687 31702
intro 31703
dne 31704
intro 31705
gen 31706
gen 31707
gen 31708
mp 248 31666 31709
intro 31710
= 9995 0
= 145 146
= 1 10751
refl 11550
law 31715
subst 31714 11550 130 13469 31716
subst 31713 0 1 4201 31717
subst 3802 131 17 3457 31718
intro 31719
= 31051 0
= 27679 0
imp 31722 209
spec 236 67 3457
spec 31723 1 31724
+ 9097 5
= 31726 1
= 1 31183
mulS 1 5
law 31729
refl 9995
law 31731
subst 31728 9995 31051 31730 31732
subst 31727 9995 0 3457 31733
mp 31721 31725 31734
mp 209 31720 31735
intro 31736
+ 31679 9995
+ 31679 0
= 31738 31739
+ 1 31183
= 31741 8638
= 31183 0
imp 31742 31743
+ 1 31188
= 31745 13
= 31188 5
imp 31746 31747
all 31748
spec 46 9995 3457
spec 31749 0 31750
spec 31744 31679 31751
* 145 186
+ 31753 31183
= 31754 1
* 131 6
* 19689 186
= 31757 1
* 17 6
* 130 186
= 31760 1
+ 31753 0
= 1 31762
add0 31679
law 31764
refl 31739
law 31766
subst 31763 31739 31679 31765 31767
= 1 31753
refl 31679
law 31770
subst 31769 31679 31759 3457 31771
subst 31761 31679 31739 31768 31772
* 1 186
= 31757 31774
refl 31756
law 31776
subst 31775 131 17 3457 31777
subst 31758 31759 31739 31773 31778
+ 7584 130
+ 67 31780
+ 1 31781
= 1 31757
* 11541 8662
+ 5 145
* 31785 11534
= 31786 1
+ 1 67
+ 31788 31780
+ 29675 1
+ 5 27679
= 31790 31791
spec 22 67 27058
spec 31792 31780 31793
* 1 8662
* 130 8662
+ 31795 31796
* 5 11534
* 145 11534
+ 31798 31799
= 31800 1
+ 31788 31796
+ 29675 31799
= 31803 31790
= 31799 1
+ 130 7584
spec 7529 7584 7530
+ 27841 166
+ 10259 164
= 31809 1
+ 130 166
+ 145 164
= 31812 146
refl 31811
law 31814
subst 31813 166 7584 13301 31815
= 31809 13450
spec 56 130 3457
refl 31808
law 31819
subst 31817 27841 130 31818 31820
subst 31810 31811 31806 31816 31821
* 145 322
+ 10259 1431
= 31823 31824
spec 29742 54 29743
spec 31825 5 31826
subst 31805 31808 31806 31822 31827
subst 31805 31806 31780 31807 31828
refl 31802
law 31830
subst 31804 31796 31780 31829 31831
+ 1 31799
= 31800 31833
= 31798 1
+ 55 67
+ 9944 9097
+ 1 9097
= 31837 31838
refl 31836
law 31840
subst 31839 55 1 9948 31841
spec 9954 5 9956
subst 31835 31836 31788 31842 31843
refl 31797
law 31845
subst 31834 31795 31788 31844 31846
subst 31801 31802 31789 31832 31847
* 31785 1
+ 62 1431
= 31849 31850
spec 82 130 27178
spec 31851 8662 31852
subst 31787 31797 31789 31848 31853
subst 31787 31789 31782 31794 31854
* 11541 6
* 31785 186
= 31857 31849
refl 31856
law 31859
subst 31858 6 8662 29448 31860
spec 7529 1 7530
subst 31775 131 11541 31862 31777
subst 31758 31856 31784 31861 31863
subst 31758 31784 31782 31855 31864
subst 31783 31756 31782 31865 31777
+ 31780 31788
+ 1996 145
+ 31868 29675
= 31869 1
+ 67 130
+ 1 31871
+ 7584 31872
+ 9097 145
+ 5 31874
+ 1996 31875
= 31876 1
+ 7584 31871
+ 1 31878
+ 1996 31874
+ 5 31880
= 31881 8
+ 1996 27679
+ 9097 13295
= 31883 31884
spec 29848 67 29849
spec 31885 130 31886
refl 31879
law 31888
subst 31882 31878 31781 31887 31889
spec 29848 1 29849
spec 28905 31871 31891
subst 31877 31879 31782 31890 31892
+ 130 31788
+ 7584 31894
+ 145 29675
+ 1996 31896
= 31897 13295
= 31896 1
+ 130 67
+ 1 31900
+ 145 9097
+ 5 31902
= 31903 8
spec 7529 67 7530
refl 31901
law 31906
subst 31904 31900 31871 31905 31907
spec 22376 67 27455
subst 31899 31901 31872 31908 31909
refl 31895
law 31911
subst 31898 31894 31872 31910 31912
+ 31868 1
+ 1996 146
= 31914 31915
+ 887 5
+ 31917 1
= 31918 29844
all 31919
spec 23 7584 3457
spec 31920 130 31921
spec 31916 31788 31922
subst 31870 31895 31873 31913 31923
subst 31870 31873 31782 31893 31924
+ 31780 9995
+ 31868 31183
= 31927 31914
= 31183 1
= 31183 62
subst 31930 6 8662 29448 31732
subst 31929 31795 31788 31844 31931
refl 31926
law 31933
subst 31928 9995 31788 31932 31934
= 31754 31741
= 31753 1
= 31753 1431
subst 31938 6 8662 29448 31771
subst 31937 31796 31780 31829 31939
refl 31738
law 31941
subst 31936 31679 31780 31940 31942
subst 31755 31926 31867 31935 31943
subst 31755 31867 31782 31925 31944
subst 31755 31782 31756 31866 31945
subst 31755 31756 31739 31779 31946
mp 31740 31752 31947
mp 31712 31737 31948
mp 3367 3457 31949
intro 31950
gen 31951
mp 134 3457 31952
intro 31953
dne 31954
intro 31955
intro 31956
gen 31957
gen 31958
gen 31959
mp 245 31711 31960
intro 31961
+ 5 211
= 31963 0
= 211 0
imp 31964 31965
imp 235 31966
all 31967
= 8638 0
imp 31969 1471
ind 235
mp 31970 31971 12478
= 9 0
nz 8
law 31974
s 18
= 31976 1
+ 17 6
= 1 31978
addS 5 1
law 31980
refl 31963
law 31982
subst 31979 31963 9 31981 31983
subst 31977 31963 0 3457 31984
mp 31973 31975 31985
intro 31986
dne 31987
intro 31988
intro 31989
gen 31990
mp 31968 31972 31991
gen 31992
mp 237 31962 31993
intro 31994
spec 9053 1 9054
spec 5589 5 31996
spec 24115 1 24116
mp 126 31998 3457
mp 205 31999 3457
mp 204 31997 32000
mp 222 32001 3457
mp 9531 9532 32002
intro 32003
dne 32004
intro 32005
intro 32006
gen 32007
gen 32008
mp 233 31995 32009
intro 32010
mp 210 30804 3457
spec 2647 1 3457
+ 651 5
= 32014 1
= 1 151
refl 153
law 32017
subst 32016 153 17 3457 32018
subst 1662 17 153 32019 3992
= 32014 146
+ 54 11541
+ 130 211
+ 145 6
= 1 32024
= 32024 1
+ 145 8662
= 32027 1
+ 54 19689
= 32029 322
refl 22372
law 32031
subst 32030 131 11541 31862 32032
+ 145 322
+ 54 146
= 32034 32035
spec 27447 54 27448
spec 32036 1 32037
subst 32028 22372 32022 32033 32038
= 32024 146
refl 32023
law 32041
subst 32040 211 322 9650 32042
subst 32026 22371 32022 32039 32043
subst 32025 32023 32022 32044 32042
+ 13437 1
+ 10716 5
= 32047 1
+ 10716 1
= 32049 32035
spec 8666 130 8667
spec 32050 1 32051
subst 32048 22372 32022 32033 32052
= 32014 13
refl 755
law 32055
subst 32054 389 13437 13479 32056
subst 32015 32046 32022 32053 32057
subst 32015 32022 32023 32045 32058
subst 32021 211 5 20256 32059
subst 32015 153 17 32020 32060
mp 5580 32013 32061
intro 32062
mp 2649 3457 32063
intro 32064
gen 32065
mp 214 32012 32066
intro 32067
dne 32068
mp 5583 3457 32069
intro 32070
= 130 131
subst 32072 0 1 4201 22157
subst 3379 25 5 3457 32073
mp 37 3457 32074
intro 32075
dne 32076
mp 5583 3457 32077
intro 32078
mp 210 32071 32079
intro 32080
dne 32081
mp 5583 3457 32082
intro 32083
gen 32084
mp 125 3457 32085
intro 32086
dne 32087
intro 32088
intro 32089
gen 32090
gen 32091
mp 229 32011 32092
intro 32093
= 8 186
imp 32095 92
all 32096
imp 32097 92
imp 2985 32098
all 32099
imp 224 32100
all 32101
imp 115 92
imp 32103 1635
all 32104
ind 224
mp 115 3457 5595
intro 32107
dne 32108
intro 32109
gen 32110
mp 32105 32106 32111
spec 193 1 3457
spec 192 17 32113
spec 9242 1 3457
imp 725 18184
spec 193 17 3457
spec 32116 1 32117
mp 139 32118 3457
subst 8929 211 5 20256 32119
mp 5583 3457 32120
intro 32121
mp 378 32115 32122
mp 370 32114 32123
subst 31171 211 5 20256 32124
mp 17249 3457 32125
intro 32126
gen 32127
mp 214 32012 32128
intro 32129
dne 32130
mp 32098 3457 32131
intro 32132
spec 115 6 3457
subst 9853 0 1 4201 32134
mp 32098 3457 32135
intro 32136
mp 210 32133 32137
intro 32138
dne 32139
intro 32140
gen 32141
intro 32142
gen 32143
mp 32102 32112 32144
mp 225 32094 32145
intro 32146
imp 31965 92
= 6 211
imp 32149 92
all 32150
imp 32151 92
imp 32148 32152
imp 216 32153
all 32154
= 0 211
imp 32156 92
all 32157
imp 32158 92
imp 1484 32159
ind 216
dne 20821
intro 32162
mp 32160 32161 32163
= 211 211
spec 32150 1 3457
refl 211
law 32167
mp 32165 32166 32168
intro 32169
intro 32170
intro 32171
gen 32172
mp 32155 32164 32173
mp 217 32147 32174
intro 32175
mp 204 31997 3457
spec 127 5 14487
subst 1625 5 1 3457 4860
mp 2624 32178 32179
mp 222 32177 32180
mp 9531 9532 32181
intro 32182
intro 32183
gen 32184
gen 32185
mp 208 32176 32186
intro 32187
nz 1
law 32189
= 31963 9628
+ 1 6
= 32192 8638
= 6 0
imp 32193 32194
+ 1 186
= 32196 13
= 186 5
imp 32197 32198
all 32199
spec 46 211 3457
spec 32200 0 32201
spec 32195 5 32202
= 31978 1
= 1 11548
refl 9628
law 32206
subst 32205 9628 5 18884 32207
subst 29419 5 9628 32208 3457
+ 17 8662
= 32210 1
+ 17 322
= 32212 29428
spec 27291 54 27292
spec 32213 1 32214
subst 32211 8664 29416 29426 32215
= 31978 25
subst 32217 211 322 9650 31983
subst 32204 28430 29416 32216 32218
subst 32204 29416 7 29453 32219
subst 32204 7 9628 32209 32220
mp 32191 32203 32221
mp 31965 32190 32222
mp 92 3457 32223
intro 32224
gen 32225
mp 197 3457 32226
intro 32227
dne 32228
intro 32229
gen 32230
mp 200 32188 32231
intro 32232
spec 9046 1 3457
+ 389 5
= 32235 211
= 1 153
refl 25
law 32238
subst 32237 25 5 3457 32239
subst 1625 5 25 32240 4860
= 32235 1
+ 54 42
s 25
s 153
= 1 32245
= 32245 1
+ 42 54
+ 19318 54
= 32249 1
+ 1 11534
spec 28431 17 28433
+ 1 11540
+ 5 11545
= 32254 8
refl 32253
law 32256
subst 32255 11540 11534 11544 32257
+ 19318 1
= 32259 27289
spec 22 17 27058
spec 32260 54 32261
subst 32250 32253 32251 32258 32262
subst 32250 32251 32243 32252 32263
s 42
= 1 32249
+ 42 0
s 32267
+ 19318 0
s 32269
= 32270 211
add0 42
law 32272
refl 32268
law 32274
subst 32271 32267 42 32273 32275
addS 42 0
law 32277
subst 32250 32268 32265 32276 32278
refl 32248
law 32280
subst 32266 32248 32265 32279 32281
= 32245 211
refl 32244
law 32284
subst 32283 25 42 19352 32285
subst 32247 32265 32248 32282 32286
subst 32247 32248 32243 32264 32287
subst 32246 32244 32243 32288 32285
+ 13437 5
= 32290 1
+ 54 153
= 32292 322
refl 29428
law 32294
subst 32293 25 42 19352 32295
= 32046 22372
spec 8666 17 8667
spec 32297 1 32298
subst 32291 29428 32243 32296 32299
= 32235 13
refl 187
law 32302
subst 32301 186 11534 11564 32303
subst 32242 29427 32243 32300 32304
subst 32242 32243 32244 32289 32305
subst 32236 25 5 32241 32306
mp 188 32234 32307
intro 32308
mp 9048 3457 32309
intro 32310
gen 32311
mp 125 3457 32312
intro 32313
dne 32314
intro 32315
gen 32316
gen 32317
mp 194 32233 32318
intro 32319
spec 148 1 3457
+ 131 5
= 32322 18
= 19812 131
= 19689 130
imp 32324 32325
= 24658 8
= 24657 5
imp 32327 32328
all 32329
spec 40 131 3457
spec 32330 17 32331
spec 32326 5 32332
+ 19689 17
= 32334 1
+ 1 19318
+ 151 5
= 1 32337
= 32337 1
+ 6094 5
= 32340 1
+ 5 11541
spec 32 130 27307
+ 17 19689
= 32344 25
refl 27289
law 32346
subst 32345 131 11541 31862 32347
+ 6094 1
+ 17 146
= 32349 32350
spec 27016 130 27017
spec 32351 1 32352
subst 32341 27289 32342 32348 32353
subst 32341 32342 32336 32343 32354
= 32337 13
refl 177
law 32357
subst 32356 153 19318 19633 32358
subst 32339 32259 32336 32355 32359
subst 32338 177 32336 32360 32358
+ 11541 5
+ 31785 17
= 32363 1
+ 1 153
+ 5 151
= 32366 8
refl 32365
law 32368
subst 32367 153 19318 19633 32369
+ 31785 1
= 32371 22375
spec 22 130 27058
spec 32372 5 32373
subst 32364 32365 32336 32370 32374
= 32334 42
refl 32322
law 32377
subst 32376 131 11541 31862 32378
subst 32335 32362 32336 32375 32379
subst 32335 32336 177 32361 32380
subst 32335 177 18 3457 32381
mp 32323 32333 32382
mp 132 32321 32383
intro 32384
mp 150 3457 32385
intro 32386
gen 32387
mp 180 3457 32388
intro 32389
dne 32390
intro 32391
gen 32392
gen 32393
gen 32394
mp 185 32320 32395
intro 32396
= 13379 164
imp 32398 92
all 32399
imp 32400 92
= 13391 1141
imp 32402 92
all 32403
imp 32404 92
+ 7584 1431
+ 1141 32406
= 32407 164
spec 32403 32406 3457
+ 1996 67
+ 11112 32410
= 32411 1061
= 1 15422
refl 565
law 32414
subst 32413 565 145 3457 32415
subst 2885 145 565 32416 14420
* 15422 5
+ 1996 32418
+ 11112 32419
* 15422 1
= 32420 32421
= 1 19689
refl 131
law 32424
subst 32423 131 17 3457 32425
subst 1662 17 131 32426 3992
= 32420 1
+ 7584 887
+ 13917 32429
+ 67 32430
* 565 131
* 15422 19689
= 1 32433
= 32433 1
+ 5 285
* 32436 11541
+ 17 602
* 32438 31785
= 32439 1
+ 67 7584
+ 13917 887
+ 32441 32442
+ 9097 1996
+ 940 16940
+ 32444 32445
= 32446 1
+ 7584 32442
+ 67 32448
+ 1996 32445
+ 9097 32450
= 32451 27679
+ 1996 26987
+ 940 13295
= 32453 32454
spec 29848 13917 29849
spec 32455 887 32456
refl 32449
law 32458
subst 32452 32448 32430 32457 32459
+ 32444 1
= 32461 31884
spec 27788 7584 27789
spec 32462 32442 32463
subst 32447 32449 32431 32460 32464
* 5 11541
* 285 11541
+ 32466 32467
* 17 31785
* 602 31785
+ 32469 32470
= 32471 1
+ 32441 32467
+ 32444 32470
= 32474 32461
= 32470 1
+ 1286 1141
+ 7569 11112
= 32478 1
+ 13917 1141
+ 940 11112
= 32481 26987
spec 27516 130 27517
refl 32480
law 32484
subst 32482 1141 887 32483 32485
+ 1 11112
= 32478 32487
refl 32477
law 32489
subst 32488 1286 13917 27518 32490
subst 32479 32480 32442 32486 32491
* 602 8
+ 7569 1557
= 32493 32494
spec 20066 1 20067
spec 32495 130 32496
subst 32476 32477 32442 32492 32497
refl 32473
law 32499
subst 32475 32467 32442 32498 32500
+ 1 32470
= 32471 32502
= 32469 1
+ 62 7584
+ 72 1996
= 32506 13296
refl 32505
law 32508
subst 32507 62 67 9102 32509
spec 27122 1 27123
spec 75 130 32511
subst 32504 32505 32441 32510 32512
refl 32468
law 32514
subst 32503 32466 32441 32513 32515
subst 32472 32473 32443 32501 32516
* 32438 1
+ 73 1557
= 32518 32519
* 153 1
+ 344 62
= 32521 32522
all 32523
spec 83 5 3457
spec 32524 285 32525
spec 32520 11541 32526
subst 32440 32468 32443 32517 32527
subst 32440 32443 32431 32465 32528
* 32436 131
* 32438 19689
= 32531 32518
refl 32530
law 32533
subst 32532 131 11541 31862 32534
* 1 19689
= 32433 32536
spec 10723 5 10724
refl 32432
law 32539
subst 32537 565 32436 32538 32540
subst 32435 32530 32437 32535 32541
subst 32435 32437 32431 32529 32542
subst 32434 32432 32431 32543 32540
+ 13917 7584
+ 67 32545
+ 887 32546
+ 940 1996
+ 9097 32548
+ 16940 32549
= 32550 1
+ 887 32545
+ 67 32552
+ 16940 32548
+ 9097 32554
= 32555 27679
= 32554 1
+ 887 7584
+ 13917 32558
+ 16940 1996
+ 940 32560
= 32561 26987
+ 16940 1
+ 1 16940
= 32563 32564
spec 15 887 3457
spec 32565 7584 32566
refl 32559
law 32568
subst 32562 32558 32429 32567 32569
+ 16940 26987
+ 940 32563
= 32571 32572
+ 17037 8
+ 17037 1
+ 5 32575
= 32574 32576
all 32577
spec 34 887 3457
spec 32578 13917 32579
spec 32573 7584 32580
subst 32557 32559 32430 32570 32581
refl 32553
law 32583
subst 32556 32552 32430 32582 32584
+ 16940 27679
+ 9097 32563
= 32586 32587
spec 32578 67 32579
spec 32588 32545 32589
subst 32551 32553 32431 32585 32590
* 565 1
+ 7584 32592
+ 887 32593
+ 16940 32419
= 32595 32563
= 32419 1
+ 67 13917
+ 7584 32598
+ 9097 940
+ 1996 32600
= 32601 1
+ 7584 13917
+ 67 32603
+ 1996 940
+ 9097 32605
= 32606 27679
spec 13297 13917 13298
refl 32604
law 32609
subst 32607 32603 32545 32608 32610
spec 31885 13917 31886
subst 32602 32604 32546 32611 32612
= 32419 13295
= 32418 1
* 32436 1
* 32438 5
= 32617 1
+ 62 1286
+ 72 7569
= 32620 1
+ 67 1286
+ 9097 7569
= 32623 27679
refl 32622
law 32625
subst 32624 1286 13917 27518 32626
= 32620 20035
refl 32619
law 32629
subst 32628 62 67 9102 32630
subst 32621 32622 32598 32627 32631
spec 32520 1 32526
subst 32618 32619 32598 32632 32633
= 32418 67
refl 32592
law 32636
subst 32635 565 32436 32538 32637
subst 32615 32616 32598 32634 32638
refl 32593
law 32640
subst 32614 32592 32598 32639 32641
subst 32597 32599 32546 32613 32642
refl 32594
law 32644
subst 32596 32593 32546 32643 32645
+ 1 32419
= 32420 32647
+ 1141 32593
refl 32649
law 32650
subst 32648 1141 887 32483 32651
subst 32428 32594 32547 32646 32652
subst 32428 32547 32431 32591 32653
subst 32428 32431 32432 32544 32654
subst 32422 131 17 32427 32655
subst 32412 565 145 32417 32656
mp 32408 32409 32657
intro 32658
mp 32405 3457 32659
intro 32660
gen 32661
mp 134 3457 32662
intro 32663
dne 32664
mp 32401 3457 32665
intro 32666
gen 32667
mp 149 3457 32668
intro 32669
dne 32670
intro 32671
intro 32672
gen 32673
gen 32674
gen 32675
gen 32676
mp 176 32397 32677
intro 32678
= 6022 151
imp 32680 92
all 32681
imp 32682 92
= 6064 6021
imp 32684 92
all 32685
imp 32686 92
+ 6021 8
= 32688 151
spec 32685 8 3457
+ 1144 18
= 32691 11541
+ 15422 1
= 32691 32693
= 32691 1
+ 5 6054
+ 1 32696
+ 565 131
+ 15422 19689
= 1 32699
= 32699 1
+ 32436 11541
+ 32438 31785
= 32703 1
+ 1 6054
+ 5 32705
spec 32 6054 27307
+ 285 11541
+ 5 32708
+ 602 31785
+ 17 32710
= 32711 25
= 32710 1
+ 1 6021
+ 5 1144
= 32715 8
spec 10723 130 10724
refl 32714
law 32718
subst 32716 6021 6054 32717 32719
+ 609 8
+ 5 2100
= 32721 32722
all 32723
spec 34 285 3457
spec 32724 1 32725
spec 19309 130 32726
subst 32713 32714 32705 32720 32727
refl 32709
law 32729
subst 32712 32708 32705 32728 32730
+ 32438 1
+ 17 1506
= 32732 32733
spec 27016 285 27017
spec 32734 11541 32735
subst 32704 32709 32706 32731 32736
subst 32704 32706 32697 32707 32737
+ 32436 131
+ 32438 19689
= 32740 32732
refl 32739
law 32742
subst 32741 131 11541 31862 32743
+ 1 19689
= 32699 32745
refl 32698
law 32747
subst 32746 565 32436 32538 32748
subst 32701 32739 32702 32744 32749
subst 32701 32702 32697 32738 32750
subst 32700 32698 32697 32751 32748
+ 6054 13
+ 6065 19752
= 32754 1
+ 1 32436
+ 130 32756
+ 5 32438
+ 145 32758
= 32759 1
+ 130 32436
+ 1 32761
+ 145 32438
+ 5 32763
= 32764 8
+ 145 25
= 32766 32350
spec 27447 5 27448
spec 32767 285 32768
refl 32762
law 32770
subst 32765 32761 32696 32769 32771
spec 22376 32436 27455
subst 32760 32762 32697 32772 32773
+ 285 13
+ 130 32775
+ 602 19752
+ 145 32777
= 32778 146
= 32777 1
+ 1 565
+ 5 15422
= 32782 8
refl 32781
law 32784
subst 32783 565 32436 32538 32785
spec 19309 5 32726
subst 32780 32781 32756 32786 32787
refl 32776
law 32789
subst 32779 32775 32756 32788 32790
+ 145 1506
= 6070 32792
= 19823 27444
all 32794
spec 23 130 3457
spec 32795 285 32796
spec 32793 13 32797
subst 32755 32776 32757 32791 32798
subst 32755 32757 32697 32774 32799
+ 6054 8
+ 6065 18
= 32802 6070
refl 32801
law 32804
subst 32803 8 13 19778 32805
+ 1 18
= 32691 32807
refl 32688
law 32809
subst 32808 6021 6054 32717 32810
subst 32695 32801 32753 32806 32811
subst 32695 32753 32697 32800 32812
subst 32695 32697 32698 32752 32813
subst 32694 131 17 32427 32814
subst 32692 565 145 32417 32815
mp 32689 32690 32816
intro 32817
mp 32687 3457 32818
intro 32819
gen 32820
mp 134 3457 32821
intro 32822
dne 32823
mp 32683 3457 32824
intro 32825
gen 32826
mp 149 3457 32827
intro 32828
dne 32829
intro 32830
intro 32831
gen 32832
gen 32833
gen 32834
gen 32835
mp 163 32679 32836
intro 32837
= 22374 17
spec 8215 8 3457
+ 285 18
= 32841 1
= 32841 13
= 1 24657
subst 32844 19689 130 3457 24775
subst 3145 130 19689 32845 3892
+ 1 31785
+ 24657 5
= 1 32848
= 32848 1
+ 24950 5
= 32851 1
+ 5 7528
spec 32 145 27307
+ 17 565
= 32855 25
spec 6104 1 6105
refl 22375
law 32858
subst 32856 146 7528 32857 32859
+ 24950 1
+ 17 1347
= 32861 32862
spec 27016 145 27017
spec 32863 1 32864
subst 32852 22375 32853 32860 32865
subst 32852 32853 32847 32854 32866
= 32848 13
spec 6104 5 6105
refl 19812
law 32870
subst 32868 19689 31785 32869 32871
subst 32850 32371 32847 32867 32872
subst 32849 19812 32847 32873 32871
+ 145 13
+ 285 19752
= 32876 1
+ 5 24657
= 32878 8
refl 32745
law 32880
subst 32879 19689 31785 32869 32881
spec 19310 1 19311
spec 27446 5 32883
subst 32877 32745 32847 32882 32884
= 32841 1347
refl 22374
law 32887
subst 32886 8 13 19778 32888
subst 32842 32875 32847 32885 32889
subst 32842 32847 19812 32874 32890
subst 32843 19689 130 32846 32891
subst 32842 131 17 32427 32892
mp 32839 32840 32893
intro 32894
mp 8217 3457 32895
intro 32896
gen 32897
mp 134 3457 32898
intro 32899
dne 32900
mp 1332 3457 32901
intro 32902
gen 32903
mp 134 3457 32904
intro 32905
dne 32906
intro 32907
intro 32908
gen 32909
gen 32910
gen 32911
mp 144 32838 32912
intro 32913
= 9628 1
spec 124 0 3457
= 11548 1
subst 32917 5 1 3457 18884
mp 32915 32916 32918
intro 32919
intro 32920
gen 32921
gen 32922
mp 129 32914 32923
intro 32924
= 8750 211
spec 118 54 3457
= 1 6
subst 32928 211 322 9650 32168
subst 9626 322 211 32929 9623
mp 32926 32927 32930
intro 32931
gen 32932
mp 121 32925 32933
intro 32934
spec 113 1 3457
mp 3 32936 17902
intro 32937
gen 32938
mp 116 32935 32939
intro 32940
= 8638 1
spec 108 0 3457
mp 32942 32943 9632
intro 32944
gen 32945
mp 111 32941 32946
intro 32947
spec 103 0 3457
mp 49 32949 11761
intro 32950
gen 32951
mp 106 32948 32952
intro 32953
spec 98 1 3457
mp 59 32955 9643
intro 32956
gen 32957
mp 101 32954 32958
intro 32959
spec 93 54 3457
mp 56 32961 9948
intro 32962
gen 32963
mp 96 32960 32964
intro 32965
* 72 211
* 17 239
= 32967 32968
imp 87 32969
all 32970
* 62 0
* 5 48
= 32972 32973
ind 87
* 72 0
= 32976 1
= 5892 73
= 1 2841
refl 48
law 32980
subst 32979 48 0 11761 32981
refl 2841
law 32983
subst 32978 0 48 32982 32984
= 1 5892
mul0 5
law 32987
subst 32986 2841 0 32988 32984
subst 3940 2841 32973 32985 32989
mul0 62
law 32991
subst 32977 0 32973 32990 32992
mp 32974 32975 32993
* 439 6
= 32995 1
+ 85 72
* 439 5
+ 32998 439
= 32999 1
+ 86 72
+ 30063 439
= 33002 1
+ 62 5
* 17 33004
+ 72 17
* 130 33006
= 33007 344
= 1 31759
mulS 5 1
law 33010
refl 239
law 33012
subst 33009 239 33004 33011 33013
refl 33005
law 33015
subst 33008 33004 239 33014 33016
= 1 33007
* 130 1648
+ 30063 344
= 33019 33020
spec 27853 62 27854
spec 33021 5 33022
subst 33018 33005 33001 33023 33016
subst 33003 33005 32968 33017 33024
= 32999 29232
refl 32997
law 33027
subst 33026 85 86 3457 33028
subst 33000 33001 32968 33025 33029
mulS 72 1
law 33031
subst 32996 32997 32968 33030 33032
intro 33033
gen 33034
mp 32971 32994 33035
gen 33036
gen 33037
mp 90 32966 33038
intro 33039
* 2199 5
= 33041 1
* 1 18
* 5 2199
= 33044 1
+ 1382 67
+ 7584 9097
= 33047 1
+ 73 67
+ 166 9097
= 33050 14605
spec 69 1 3457
spec 68 5 33052
refl 33049
law 33054
subst 33051 67 62 33053 33055
= 33047 31838
spec 68 17 33052
refl 33046
law 33059
subst 33057 1382 73 33058 33060
subst 33048 33049 80 33056 33061
* 5 131
+ 7584 62
= 33063 33064
spec 76 17 9955
spec 33065 5 33066
subst 33045 33046 80 33062 33067
* 2199 1
* 1 2199
= 33069 33070
spec 69 18 3457
spec 33071 1 33072
subst 33042 33043 80 33068 33073
gen 33074
gen 33075
gen 33076
mp 84 33040 33077
intro 33078
* 17 31963
+ 72 238
= 33080 33081
imp 75 33082
all 33083
* 5 8638
+ 62 2841
= 33085 33086
ind 75
* 17 9628
= 33089 1
= 72 1
+ 62 0
+ 72 0
= 33093 1648
refl 33092
law 33095
subst 33094 0 2841 32989 33096
= 1 33093
add0 62
law 33099
subst 33098 33092 62 33100 33096
subst 33091 33092 33086 33097 33101
= 33089 73
refl 33085
law 33104
subst 33103 8638 1 9632 33105
subst 33090 62 33086 33102 33106
mp 33087 33088 33107
* 130 31978
= 33109 1
* 17 9
* 130 31976
= 33112 1
+ 71 17
* 130 18
+ 33115 130
= 33116 1
+ 74 17
+ 439 166
+ 33119 130
= 33120 1
+ 73 17
+ 72 33122
+ 166 130
+ 439 33124
= 33125 1842
mulS 17 1
law 33127
subst 31680 238 33122 33128 31682
refl 33123
law 33130
subst 33126 33122 238 33129 33131
+ 33119 1
+ 439 14605
= 33133 33134
+ 17952 1
+ 1873 8
= 33136 33137
all 33138
spec 23 72 3457
spec 33139 73 33140
spec 33135 17 33141
subst 33121 33123 33081 33132 33142
= 33116 11541
refl 33114
law 33145
subst 33144 71 74 3457 33146
subst 33117 33118 33081 33143 33147
mulS 17 8
law 33149
subst 33113 33114 33081 33148 33150
= 33109 344
refl 33080
law 33153
subst 33152 31963 9 31981 33154
subst 33110 33111 33081 33151 33155
intro 33156
gen 33157
mp 33084 33108 33158
gen 33159
gen 33160
mp 78 33079 33161
intro 33162
= 239 30822
imp 68 33164
all 33165
= 48 51
ind 68
= 2841 1
subst 14590 51 0 14588 14592
subst 33169 0 51 33170 11761
mp 33167 33168 33171
= 31759 1
= 33006 1
+ 67 5
* 6 17
= 1 33176
spec 65 1 3457
spec 64 5 33178
refl 30822
law 33180
subst 33177 30822 33175 33179 33181
= 33006 42
refl 33004
law 33184
subst 33183 62 67 3457 33185
subst 33174 33175 30822 33182 33186
subst 33173 33004 30822 33187 33011
intro 33188
gen 33189
mp 33166 33172 33190
gen 33191
mp 70 33163 33192
intro 33193
* 6 211
+ 239 211
= 33195 33196
imp 64 33197
all 33198
+ 48 0
= 30940 33200
ind 64
= 30944 1
+ 2841 0
= 1 33204
add0 48
law 33206
refl 33200
law 33208
subst 33205 33200 48 33207 33209
subst 3940 48 33200 33210 32982
subst 33203 0 33200 33211 30948
mp 33201 33202 33212
* 186 6
= 33214 1
+ 18225 186
= 33216 1
+ 63 6
+ 72 5
+ 33219 186
= 33220 1
+ 63 5
s 33222
+ 33219 17
s 33224
= 33225 1
+ 33004 1
s 33227
+ 33006 5
s 33229
= 33230 1
+ 33004 211
+ 33006 6
= 33233 32192
refl 33232
law 33235
subst 33234 33004 239 33014 33236
= 1 33233
addS 33004 1
law 33239
subst 33238 33232 33228 33240 33236
subst 33231 33232 33196 33237 33241
= 33225 211
+ 33219 1
+ 1648 5
= 33244 33245
+ 535 1
+ 1842 5
= 33247 33248
all 33249
spec 29 62 3457
spec 33250 1 33251
spec 33246 5 33252
refl 33223
law 33254
subst 33243 33222 33227 33253 33255
subst 33226 33228 33196 33242 33256
addS 63 5
law 33258
subst 33221 33223 33196 33257 33259
= 33216 32196
subst 33261 61 63 3457 31064
subst 33217 33218 33196 33260 33262
mulS 6 1
law 33264
subst 33215 31062 33196 33263 33265
intro 33266
gen 33267
mp 33199 33213 33268
gen 33269
mp 66 33194 33270
intro 33271
* 54 211
= 33273 211
imp 59 33274
all 33275
* 54 0
= 33277 0
ind 59
mul0 54
law 33280
mp 33278 33279 33281
* 54 6
= 33283 1
+ 58 54
+ 251 54
= 33286 1
+ 58 0
s 33288
+ 251 0
s 33290
= 33291 1
subst 9642 58 1 3457 9645
= 33291 211
add0 58
law 33295
refl 33289
law 33297
subst 33294 33288 58 33296 33298
subst 33292 9612 211 33293 33299
addS 58 0
law 33301
subst 33287 33289 211 33300 33302
mulS 54 1
law 33304
subst 33284 33285 211 33303 33305
intro 33306
gen 33307
mp 33276 33282 33308
mp 60 33272 33309
intro 33310
= 9944 1
+ 48 1
+ 2841 5
= 33314 1
= 33314 13
refl 33313
law 33317
subst 33316 48 0 11761 33318
subst 33315 2 1 17902 33319
mulS 1 0
law 33321
subst 33312 33313 1 33320 33322
gen 33323
mp 57 33311 33324
intro 33325
* 0 211
= 33327 0
imp 52 33328
all 33329
= 2971 0
ind 52
mp 33331 33332 10101
* 0 6
= 33334 1
+ 51 0
+ 14589 0
= 33337 1
add0 51
law 33339
subst 33338 51 0 3457 33340
mulS 0 1
law 33342
subst 33335 33336 0 33341 33343
intro 33344
gen 33345
mp 33330 33333 33346
mp 53 33326 33347
intro 33348
gen 11761
mp 50 33349 33350
intro 33351
= 131 25
imp 33353 3367
= 146 8
imp 33355 4141
all 33356
spec 40 17 3457
spec 33357 5 33358
spec 33354 1 33359
= 153 1
= 19318 1
spec 14 5 9622
subst 33362 13 8 33363 3457
subst 33361 42 8 33364 19352
mp 36 33360 33365
intro 33366
gen 33367
gen 33368
gen 33369
mp 47 33352 33370
intro 33371
+ 17 211
= 33373 31963
imp 33374 37
imp 38 33375
all 33376
= 9628 8638
imp 33378 122
ind 38
subst 32917 8638 1 9632 3457
subst 1888 9628 1 33381 32208
intro 33382
mp 33379 33380 33383
= 32244 9
inj 25 8
law 33386
+ 130 6
= 33388 1
subst 33389 31963 9 31981 3457
= 1 33388
addS 17 1
law 33392
refl 33373
law 33394
subst 33391 33373 32244 33393 33395
subst 32247 33373 9 33390 33396
mp 33385 33387 33397
mp 36 3457 33398
intro 33399
intro 33400
gen 33401
mp 33377 33384 33402
gen 33403
gen 33404
mp 41 33372 33405
intro 33406
+ 130 18
= 33408 1
+ 2199 5
= 33410 1
+ 19752 1
+ 6144 1
= 33413 27706
spec 27016 17 27017
spec 33414 1 33415
= 33410 13
spec 11542 5 11543
refl 19
law 33419
subst 33417 18 19752 33418 33420
subst 33411 33412 31 33416 33421
= 1 33410
+ 2199 1
= 33424 27705
spec 22390 5 22391
spec 33425 1 33426
subst 33423 19 20 33427 33420
subst 33409 19 31 33422 33428
gen 33429
gen 33430
gen 33431
mp 35 33407 33432
intro 33433
+ 17 13
+ 153 17
= 1 33436
spec 22390 1 22391
spec 27015 5 33438
refl 26
law 33440
subst 33437 26 33435 33439 33441
= 33408 131
refl 20
law 33444
subst 33443 8 13 19778 33445
subst 33409 33435 26 33442 33446
subst 33411 20 26 33447 33427
gen 33448
gen 33449
gen 33450
mp 30 33434 33451
intro 33452
+ 18 211
+ 17 31963
= 33454 33455
imp 21 33456
all 33457
+ 8 0
+ 5 8638
= 33459 33460
ind 21
+ 18 0
= 33463 1
= 18 25
= 1 9628
refl 8638
law 33467
subst 33466 8638 1 9632 33468
subst 33465 1 8638 33469 14310
add0 8
law 33471
subst 33464 8 33460 33470 33472
mp 33461 33462 33473
+ 2199 6
= 33475 1
s 19
s 33410
= 33478 1
s 20
s 33408
= 33481 1
+ 17 9
+ 130 31976
= 33484 131
refl 33483
law 33486
subst 33485 9 31963 31984 33487
= 1 33484
addS 17 8
law 33490
subst 33489 33483 33480 33491 33487
subst 33482 33483 33455 33488 33492
= 33478 211
refl 33477
law 33495
subst 33494 19 20 3457 33496
subst 33479 33480 33455 33493 33497
addS 18 1
law 33499
subst 33476 33477 33455 33498 33500
intro 33501
gen 33502
mp 33458 33474 33503
gen 33504
gen 33505
mp 24 33453 33506
intro 33507
= 31963 29411
imp 14 33509
all 33510
= 8638 2
ind 14
= 1 19813
refl 2
law 33515
subst 33514 2 1 17902 33516
subst 32915 1 2 33517 9632
mp 33512 33513 33518
s 13
= 1 29414
spec 11 1 3457
spec 10 5 33522
subst 33521 29411 33520 33523 29458
= 31976 211
refl 9
law 33526
subst 33525 8 13 3457 33527
subst 31977 33520 29411 33524 33528
subst 32204 9 29411 33529 31981
intro 33530
gen 33531
mp 33511 33519 33532
gen 33533
mp 16 33508 33534
intro 33535
+ 6 211
s 31963
= 33537 33538
imp 10 33539
all 33540
+ 211 0
= 33542 9627
ind 10
+ 6 0
= 33545 1
subst 32149 1 8638 33469 32168
add0 211
law 33548
subst 33546 211 9627 33547 33549
mp 33543 33544 33550
+ 186 6
= 33552 1
s 7
s 29417
= 33555 1
s 9
s 31976
= 33558 211
refl 33557
law 33560
subst 33559 9 31963 31984 33561
= 33555 211
refl 33554
law 33564
subst 33563 7 9 3457 33565
subst 33556 33557 33538 33562 33566
addS 6 1
law 33568
subst 33553 33554 33538 33567 33569
intro 33570
gen 33571
mp 33541 33551 33572
gen 33573
mp 12 33536 33574
intro 33575
+ 0 211
= 33577 211
imp 3 33578
all 33579
= 10096 0
ind 3
mp 33581 33582 10098
+ 0 6
= 33584 1
s 2
s 19813
= 33587 211
refl 33586
law 33589
subst 33588 2 1 3457 33590
addS 0 1
law 33592
subst 33585 33586 211 33591 33593
intro 33594
gen 33595
mp 33580 33583 33596
mp 4 33576 33597"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 * n2) = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n1 * n2)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 * n2) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (n3 = (n4 + n5)))))))))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → ((((n1 = n0) → (n2 = (Nat.succ 0))) → ((((n1 = n0) → False) → (n2 = 0)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n3 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n2 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n2) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((n3 = n0) → (n4 = n1)) → ((((n3 = n0) → False) → (n4 = 0)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n4 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n0 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n4)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n0) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n4) → False)) → False) → (((n0 = 0) → False) → (((∀ n7 : Nat, (((n4 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((n4 = n1) → (n5 = n2)) → ((((n4 = n1) → False) → (n5 = 0)) → False)) → False)))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = n3)))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n3 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((n3 = n1) → (n4 = n2)) → ((((n3 = n1) → False) → (n4 = 0)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n3 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((n3 = n1) → (n4 = n2)) → ((((n3 = n1) → False) → (n4 = 0)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 * n2) = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n1 * n2)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n1 * n2) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n3 = 0))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n4 = 0))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n5 = 0))) → (n3 = (n4 + n5)))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (((n1 = n0) → (n2 = (Nat.succ 0))) ∧ (((n1 = n0) → False) → (n2 = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n3 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n2))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) → (((n2 = 0) → False) → ((∃ n6 : Nat, ((n3 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → False) → (n4 = 0))) → (((n3 = n0) → (n4 = n1)) ∧ (((n3 = n0) → False) → (n4 = 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n4 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n0 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n4)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n4))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n0))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n4)) → (((n0 = 0) → False) → ((∃ n7 : Nat, ((n4 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → (n5 = 0))) → (((n4 = n1) → (n5 = n2)) ∧ (((n4 = n1) → False) → (n5 = 0)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n0 = n3)))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n3 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n3 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → False) → (n4 = 0))) → (((n3 = n1) → (n4 = n2)) ∧ (((n3 = n1) → False) → (n4 = 0)))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n3 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n3 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → False) → (n4 = 0))) → (((n3 = n1) → (n4 = n2)) ∧ (((n3 = n1) → False) → (n4 = 0))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + n0)))))))))))))))))))) :=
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
