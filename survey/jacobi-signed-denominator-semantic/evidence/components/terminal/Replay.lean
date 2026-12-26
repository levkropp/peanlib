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
= 85 0
imp 86 10
all 87
imp 88 10
* 6 2
= 90 4
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 0
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
v n5
* 4 6
+ 104 105
* 4 2
+ 82 107
= 106 108
imp 109 10
all 110
imp 111 10
imp 112 10
all 113
imp 114 10
imp 115 10
= 84 82
= 6 82
imp 117 118
+ 83 2
= 120 84
imp 121 10
all 122
imp 123 10
= 32 84
imp 125 10
all 126
imp 127 10
* 84 14
+ 129 2
= 130 0
imp 131 10
imp 128 132
imp 133 10
imp 134 10
all 135
imp 136 10
imp 124 137
imp 138 10
imp 119 139
imp 140 10
* 83 6
s 142
= 85 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 83
= 14 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
* 6 40
s 157
+ 158 2
s 24
* 160 0
s 161
= 159 162
imp 163 10
all 164
imp 165 10
* 2 162
+ 167 157
= 4 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 166 173
imp 174 10
imp 64 175
imp 30 176
all 177
all 178
imp 23 10
imp 179 180
imp 181 10
imp 182 10
imp 156 183
imp 184 10
imp 185 10
all 186
imp 187 10
imp 188 10
all 189
imp 190 10
* 14 14
* 104 6
+ 192 193
* 104 2
+ 26 195
= 194 196
imp 197 10
all 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 203 10
all 204
imp 205 10
+ 14 105
+ 83 107
= 207 208
imp 209 10
all 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 206 215
imp 215 206
imp 217 10
imp 216 218
imp 219 10
imp 191 220
imp 141 221
imp 116 222
imp 103 223
all 224
all 225
all 226
all 227
= 85 4
imp 229 10
all 230
imp 231 10
= 90 104
imp 233 10
all 234
imp 235 10
= 2 4
imp 96 237
imp 236 238
all 239
imp 240 10
imp 232 241
imp 242 10
+ 26 193
+ 82 195
= 244 245
imp 246 10
all 247
imp 248 10
imp 249 10
all 250
imp 251 10
imp 252 10
= 120 4
imp 254 10
all 255
imp 256 10
+ 83 14
= 258 0
imp 257 259
+ 4 2
= 261 83
imp 262 10
all 263
imp 264 10
= 14 82
imp 265 266
imp 267 10
imp 260 268
imp 269 10
= 130 4
imp 271 10
imp 128 272
imp 273 10
imp 274 10
all 275
imp 276 10
imp 124 277
imp 278 10
imp 119 279
imp 280 10
v n9
* 6 282
s 283
+ 284 2
= 285 162
imp 286 10
all 287
imp 288 10
+ 167 283
= 4 290
imp 291 10
all 292
imp 293 10
imp 294 10
imp 289 295
imp 296 10
imp 64 297
imp 30 298
all 299
all 300
imp 301 180
imp 302 10
imp 303 10
imp 156 304
imp 305 10
imp 306 10
all 307
imp 308 10
imp 309 10
all 310
imp 311 10
+ 14 193
+ 4 195
= 313 314
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 321 10
+ 83 195
= 313 323
imp 324 10
all 325
imp 326 10
imp 327 10
all 328
imp 329 10
imp 322 330
imp 312 331
imp 281 332
imp 270 333
imp 253 334
imp 243 335
all 336
all 337
all 338
all 339
all 340
imp 341 10
imp 228 342
imp 343 10
imp 344 10
imp 81 345
imp 346 10
= 25 282
imp 348 10
all 349
imp 350 10
v n14
* 24 352
s 353
= 32 354
imp 355 10
all 356
imp 357 10
v n15
* 2 354
+ 360 6
= 359 361
imp 362 10
all 363
imp 364 10
imp 365 10
imp 358 366
imp 367 10
= 85 6
imp 369 10
all 370
imp 371 10
= 90 14
imp 373 10
all 374
imp 375 10
= 2 6
imp 96 377
imp 376 378
all 379
imp 380 10
imp 372 381
imp 382 10
imp 368 383
imp 351 384
all 385
all 386
v n16
= 25 388
imp 389 10
all 390
imp 391 10
v n12
* 24 393
s 394
= 32 395
imp 396 10
all 397
imp 398 10
v n13
* 2 395
+ 401 6
= 400 402
imp 403 10
all 404
imp 405 10
imp 406 10
imp 399 407
imp 408 10
imp 409 383
imp 392 410
all 411
all 412
= 25 40
imp 414 10
all 415
imp 416 10
v n10
* 24 418
s 419
= 32 420
imp 421 10
all 422
imp 423 10
v n11
* 2 420
+ 426 6
= 425 427
imp 428 10
all 429
imp 430 10
imp 431 10
imp 424 432
imp 433 10
imp 434 383
imp 417 435
all 436
all 437
s 33
+ 439 2
s 282
* 441 6
s 442
= 440 443
imp 444 10
all 445
imp 446 10
* 2 443
+ 448 33
= 14 449
imp 450 10
all 451
imp 452 10
imp 453 10
imp 447 454
imp 455 10
= 32 418
imp 457 10
all 458
imp 459 10
* 1 4
s 461
= 25 462
imp 463 10
all 464
imp 465 10
* 2 462
+ 467 14
= 104 468
imp 469 10
all 470
imp 471 10
imp 472 10
imp 466 473
imp 474 10
v n17
* 1 476
s 477
= 32 478
imp 479 10
all 480
imp 481 10
v n18
* 2 478
+ 484 6
= 483 485
imp 486 10
all 487
imp 488 10
imp 489 10
imp 482 490
imp 491 10
* 14 6
s 493
+ 494 2
s 1
* 496 4
s 497
= 495 498
imp 499 10
all 500
imp 501 10
* 2 498
+ 503 493
= 104 504
imp 505 10
all 506
imp 507 10
imp 508 10
imp 502 509
imp 510 10
imp 511 10
imp 492 512
imp 513 10
imp 514 10
imp 475 515
imp 516 10
imp 517 10
all 518
imp 519 10
imp 520 10
all 521
imp 522 10
imp 460 523
all 524
imp 525 10
imp 456 526
imp 527 10
imp 528 10
imp 156 529
imp 530 10
imp 531 10
all 532
imp 533 10
imp 534 10
all 535
imp 536 10
s 26
+ 538 2
s 388
* 540 6
s 541
= 539 542
imp 543 10
all 544
imp 545 10
* 2 542
+ 547 26
= 14 548
imp 549 10
all 550
imp 551 10
imp 552 10
imp 546 553
imp 554 10
= 32 476
imp 556 10
all 557
imp 558 10
* 1 359
s 560
= 32 561
imp 562 10
all 563
imp 564 10
* 2 561
+ 566 6
= 388 567
imp 568 10
all 569
imp 570 10
imp 571 10
imp 565 572
imp 573 10
imp 574 512
imp 575 10
imp 576 10
imp 475 577
imp 578 10
imp 579 10
all 580
imp 581 10
imp 582 10
all 583
imp 584 10
imp 559 585
all 586
imp 587 10
imp 555 588
imp 589 10
imp 590 10
imp 156 591
imp 592 10
imp 593 10
all 594
imp 595 10
imp 596 10
all 597
imp 598 10
* 33 26
s 600
+ 601 2
s 40
* 603 6
s 604
= 602 605
imp 606 10
all 607
imp 608 10
* 2 605
+ 610 600
= 14 611
imp 612 10
all 613
imp 614 10
imp 615 10
imp 609 616
imp 617 10
= 32 282
imp 619 10
all 620
imp 621 10
* 1 400
s 623
= 32 624
imp 625 10
all 626
imp 627 10
* 2 624
+ 629 6
= 352 630
imp 631 10
all 632
imp 633 10
imp 634 10
imp 628 635
imp 636 10
imp 637 512
imp 638 10
imp 639 10
imp 475 640
imp 641 10
imp 642 10
all 643
imp 644 10
imp 645 10
all 646
imp 647 10
imp 622 648
all 649
imp 650 10
imp 618 651
imp 652 10
imp 653 10
imp 156 654
imp 655 10
imp 656 10
all 657
imp 658 10
imp 659 10
all 660
imp 661 10
s 104
+ 663 2
= 664 443
imp 665 10
all 666
imp 667 10
+ 448 104
= 14 669
imp 670 10
all 671
imp 672 10
imp 673 10
imp 668 674
imp 675 10
* 5 483
s 677
= 32 678
imp 679 10
all 680
imp 681 10
v n19
* 2 678
+ 684 6
= 683 685
imp 686 10
all 687
imp 688 10
imp 689 10
imp 682 690
imp 691 10
= 2 82
imp 693 118
imp 693 10
v n24
* 0 6
+ 696 697
v n23
+ 699 14
* 0 2
+ 700 701
= 698 702
imp 703 10
all 704
imp 705 10
imp 706 10
all 707
imp 708 10
* 14 2
= 710 6
imp 711 10
all 712
imp 713 10
imp 714 266
imp 714 10
+ 192 105
+ 0 107
= 717 718
imp 719 10
all 720
imp 721 10
imp 722 10
all 723
imp 724 10
imp 725 10
all 726
imp 727 10
= 14 83
imp 728 729
imp 728 10
= 14 84
imp 731 732
imp 733 10
imp 730 734
imp 735 10
imp 716 736
imp 737 10
imp 715 738
imp 739 10
imp 740 10
imp 709 741
imp 742 10
imp 743 10
all 744
imp 745 10
imp 695 746
imp 747 10
imp 694 748
imp 749 10
imp 750 10
imp 692 751
imp 752 10
imp 753 10
all 754
imp 755 10
imp 756 512
imp 757 10
imp 758 10
imp 475 759
imp 760 10
imp 761 10
all 762
imp 763 10
imp 764 10
all 765
imp 766 10
imp 460 767
all 768
imp 769 10
imp 676 770
imp 771 10
imp 772 10
imp 156 773
imp 774 10
imp 775 10
all 776
imp 777 10
imp 778 10
all 779
imp 780 10
+ 5 2
= 782 542
imp 783 10
all 784
imp 785 10
+ 547 4
= 14 787
imp 788 10
all 789
imp 790 10
imp 791 10
imp 786 792
imp 793 10
* 5 388
s 795
= 32 796
imp 797 10
all 798
imp 799 10
* 2 796
+ 801 6
= 476 802
imp 803 10
all 804
imp 805 10
imp 806 10
imp 800 807
imp 808 10
imp 809 751
imp 810 10
imp 811 10
all 812
imp 813 10
imp 814 512
imp 815 10
imp 816 10
imp 475 817
imp 818 10
imp 819 10
all 820
imp 821 10
imp 822 10
all 823
imp 824 10
imp 559 825
all 826
imp 827 10
imp 794 828
imp 829 10
imp 830 10
imp 156 831
imp 832 10
imp 833 10
all 834
imp 835 10
imp 836 10
all 837
imp 838 10
= 3 605
imp 840 10
all 841
imp 842 10
+ 610 0
= 14 844
imp 845 10
all 846
imp 847 10
imp 848 10
imp 843 849
imp 850 10
* 5 352
s 852
= 32 853
imp 854 10
all 855
imp 856 10
* 2 853
+ 858 6
= 359 859
imp 860 10
all 861
imp 862 10
imp 863 10
imp 857 864
imp 865 10
imp 866 751
imp 867 10
imp 868 10
all 869
imp 870 10
imp 871 512
imp 872 10
imp 873 10
imp 475 874
imp 875 10
imp 876 10
all 877
imp 878 10
imp 879 10
all 880
imp 881 10
imp 622 882
all 883
imp 884 10
imp 851 885
imp 886 10
imp 887 10
imp 156 888
imp 889 10
imp 890 10
all 891
imp 892 10
imp 893 10
all 894
imp 895 10
= 2 493
imp 896 897
imp 839 898
imp 781 899
imp 662 900
imp 599 901
imp 537 902
imp 438 903
imp 413 904
imp 387 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
all 913
all 914
all 915
all 916
all 917
all 918
all 919
all 920
all 921
imp 922 10
imp 81 923
imp 924 10
imp 347 925"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
+ 276 1
= 388 374
imp 389 89
all 390
imp 391 89
+ 379 127
= 17 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 392 398
imp 399 89
= 7 0
imp 401 89
all 402
imp 403 89
v n7
* 276 405
s 406
= 7 407
imp 408 89
all 409
imp 410 89
v n8
* 1 407
+ 413 5
= 412 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 411 419
imp 420 89
s 69
+ 422 1
s 276
* 424 142
s 425
= 423 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 69
= 255 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
imp 439 89
imp 421 440
imp 441 89
imp 442 89
imp 351 443
imp 444 89
imp 445 89
all 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 404 451
all 452
imp 453 89
imp 400 454
imp 455 89
imp 456 89
imp 387 457
imp 458 89
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
= 1 51
imp 465 466
all 467
all 468
all 469
* 253 412
s 471
= 7 472
imp 473 89
all 474
imp 475 89
v n9
* 1 472
+ 478 5
= 477 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 476 484
imp 485 89
= 5 0
imp 206 487
v n13
+ 489 163
v n12
+ 491 17
* 127 1
+ 492 493
= 490 494
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
= 70 5
imp 502 89
all 503
imp 504 89
= 17 0
imp 505 506
imp 505 89
* 17 17
* 142 5
+ 509 510
* 142 1
+ 127 512
= 511 513
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
= 17 51
imp 523 524
imp 523 89
= 17 371
imp 526 527
imp 528 89
imp 525 529
imp 530 89
imp 508 531
imp 532 89
imp 507 533
imp 534 89
imp 535 89
imp 501 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 207 541
imp 542 89
imp 488 543
imp 544 89
imp 545 89
imp 486 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 551 440
imp 552 89
imp 553 89
imp 351 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
imp 404 562
all 563
imp 564 89
imp 400 565
imp 566 89
imp 567 89
imp 387 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 466
all 577
all 578
all 579
all 580
all 581
+ 51 1
= 583 5
imp 584 89
all 585
imp 586 89
imp 587 212
all 588
s 253
* 590 5
s 591
= 388 592
imp 593 89
all 594
imp 595 89
* 1 592
+ 597 127
= 17 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 596 603
imp 604 89
= 7 256
imp 606 89
all 607
imp 608 89
* 276 412
s 610
= 7 611
imp 612 89
all 613
imp 614 89
* 1 611
+ 616 5
= 477 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
imp 624 440
imp 625 89
imp 626 89
imp 351 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 609 635
all 636
imp 637 89
imp 605 638
imp 639 89
imp 640 89
imp 387 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
v n6
s 650
* 651 5
s 652
= 254 653
imp 654 89
all 655
imp 656 89
* 1 653
+ 658 142
= 17 659
imp 660 89
all 661
imp 662 89
imp 663 89
imp 657 664
imp 665 89
= 7 405
imp 667 89
all 668
imp 669 89
v n10
* 276 671
s 672
= 7 673
imp 674 89
all 675
imp 676 89
v n11
* 1 673
+ 679 5
= 678 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 677 685
imp 686 89
imp 687 440
imp 688 89
imp 689 89
imp 351 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
imp 670 698
all 699
imp 700 89
imp 666 701
imp 702 89
imp 703 89
imp 387 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
* 253 255
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 650 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
= 17 59
imp 728 89
imp 727 729
imp 730 89
imp 731 89
imp 712 732
imp 733 89
imp 734 89
all 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 649 740
all 741
all 742
all 743
all 744
= 372 5
imp 746 89
all 747
imp 748 89
= 59 17
imp 750 89
all 751
imp 752 89
imp 466 89
= 1 5
imp 754 755
imp 753 756
all 757
imp 758 89
imp 749 759
imp 760 89
imp 761 754
all 762
= 25 69
imp 764 89
all 765
imp 766 89
imp 587 767
all 768
all 769
imp 207 123
imp 505 771
all 772
all 773
= 48 5
imp 775 89
all 776
imp 777 89
imp 778 206
all 779
imp 753 119
imp 505 781
all 782
all 783
= 59 51
imp 785 89
all 786
imp 787 89
imp 788 466
all 789
= 184 127
imp 791 89
all 792
imp 793 89
* 183 142
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 255 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 809 761
imp 794 810
all 811
all 812
* 276 5
s 814
= 372 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 51
= 17 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
= 7 142
imp 829 89
all 830
imp 831 89
imp 832 451
all 833
imp 834 89
imp 828 835
imp 836 89
imp 837 89
imp 387 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 206
imp 813 847
all 848
all 849
all 850
* 253 477
s 852
= 7 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 5
= 671 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
v n14
+ 867 163
+ 489 17
+ 869 493
= 868 870
imp 871 89
all 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 536
imp 878 89
imp 879 89
all 880
imp 881 89
imp 207 882
imp 883 89
imp 488 884
imp 885 89
imp 886 89
imp 866 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 440
imp 893 89
imp 894 89
imp 351 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 609 903
all 904
imp 905 89
imp 605 906
imp 907 89
imp 908 89
imp 387 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
* 253 678
s 918
= 7 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 5
= 491 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
v n16
+ 933 163
v n15
+ 935 17
+ 936 493
= 934 937
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 536
imp 945 89
imp 946 89
all 947
imp 948 89
imp 207 949
imp 950 89
imp 488 951
imp 952 89
imp 953 89
imp 932 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 959 440
imp 960 89
imp 961 89
imp 351 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 670 970
all 971
imp 972 89
imp 666 973
imp 974 89
imp 975 89
imp 387 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
* 256 650
s 985
= 7 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 5
= 405 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
+ 678 163
+ 671 17
+ 1001 493
= 1000 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 536
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 207 1014
imp 1015 89
imp 488 1016
imp 1017 89
imp 1018 89
imp 999 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 729
imp 1025 89
imp 1026 89
imp 984 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 917 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
imp 231 89
all 1043
imp 1044 89
imp 1045 206
all 1046
imp 753 753
imp 102 1048
all 1049
imp 1050 89
imp 92 1051
imp 1052 89
imp 1053 89
imp 102 1054
imp 1055 89
all 1056
= 583 6
imp 1058 89
all 1059
imp 1060 89
all 1061
= 294 17
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 293 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
all 1072
all 1073
= 7 127
imp 1075 89
all 1076
imp 1077 89
+ 69 1
= 1079 127
imp 1080 89
imp 1078 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 587 1089
all 1090
all 1091
= 1 127
imp 506 1093
= 583 127
imp 1095 89
all 1096
imp 1097 89
+ 493 5
= 1099 142
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1078 1104
imp 1105 89
imp 1098 1106
imp 1107 89
imp 1094 1108
imp 1109 89
imp 1083 1110
all 1111
all 1112
all 1113
all 1114
= 1 17
imp 487 1116
= 583 17
imp 1118 89
all 1119
imp 1120 89
+ 70 5
= 1122 127
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 249 1127
imp 1128 89
imp 1121 1129
imp 1130 89
imp 1117 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
all 1136
all 1137
imp 188 123
all 1139
all 1140
= 59 127
imp 1142 89
all 1143
imp 1144 89
= 59 142
imp 1146 89
all 1147
imp 1148 89
imp 1145 753
imp 1149 1150
all 1151
imp 1152 89
imp 753 1153
imp 1154 89
imp 1155 89
imp 1145 1156
imp 1157 89
imp 1149 753
imp 1145 1159
all 1160
imp 1161 89
imp 1145 1162
imp 1163 89
imp 1164 89
imp 753 1165
imp 1166 89
imp 1158 1167
all 1168
all 1169
all 1170
= 493 17
imp 1172 89
all 1173
imp 1174 89
= 493 18
imp 1176 89
all 1177
imp 1178 89
= 493 5
imp 1180 89
all 1181
imp 1182 89
imp 1179 1183
imp 1175 1184
all 1185
all 1186
all 1187
imp 1179 1175
imp 1183 1189
all 1190
all 1191
all 1192
+ 17 163
+ 0 493
= 1194 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 505
all 1203
all 1204
* 255 5
+ 142 1206
* 255 1
+ 127 1208
= 1207 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
+ 127 1206
+ 17 1208
= 1217 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
= 1207 1218
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1225 1232
imp 1216 1233
all 1234
all 1235
all 1236
all 1237
+ 127 510
+ 17 512
= 1239 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
+ 17 510
= 1248 513
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1247 1255
all 1256
all 1257
all 1258
= 512 127
imp 1260 89
all 1261
imp 1262 89
imp 1247 1225
imp 1263 1264
all 1265
all 1266
all 1267
all 1268
imp 505 1202
all 1270
all 1271
= 59 255
imp 1273 89
all 1274
imp 1275 89
imp 1276 753
imp 1149 1277
all 1278
imp 1279 89
imp 1149 1280
imp 1281 89
imp 1282 89
imp 1145 1283
imp 1284 89
imp 1145 1277
all 1286
imp 1287 89
imp 1149 1288
imp 1289 89
imp 1290 89
imp 753 1291
imp 1292 89
imp 1285 1293
imp 1216 1294
all 1295
all 1296
all 1297
all 1298
imp 506 487
* 127 17
+ 1301 1
= 1302 142
imp 1303 89
imp 832 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1098 1309
imp 1310 89
imp 1300 1311
imp 1312 89
imp 1083 1313
all 1314
all 1315
all 1316
all 1317
imp 487 206
imp 1121 1086
imp 1320 89
imp 1319 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
all 1326
all 1327
= 388 255
imp 1329 89
all 1330
imp 1331 89
* 142 127
+ 1333 17
= 1334 255
imp 1335 89
imp 1332 1336
imp 1337 89
= 7 255
imp 1339 89
all 1340
imp 1341 89
+ 510 1
= 1343 255
imp 1344 89
imp 1342 1345
imp 1346 89
= 127 5
= 17 1
imp 1349 89
imp 1348 1350
imp 1351 89
imp 1347 1352
imp 1338 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
imp 1110 1083
imp 1313 1361
imp 1098 1362
all 1363
all 1364
all 1365
all 1366
imp 1110 1080
imp 1313 1368
all 1369
all 1370
all 1371
all 1372
+ 142 493
= 1194 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1133 1381
all 1382
all 1383
all 1384
= 127 0
= 5 17
imp 1386 1387
= 583 142
imp 1389 89
all 1390
imp 1391 89
= 184 142
imp 1393 89
all 1394
imp 1395 89
+ 512 17
= 1397 127
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 1392 1404
imp 1405 89
imp 1388 1406
imp 1407 89
imp 1276 1159
all 1409
imp 1410 89
imp 1145 1411
imp 1412 89
imp 1413 89
imp 1149 1414
imp 1415 89
imp 1293 1416
imp 1408 1417
all 1418
all 1419
all 1420
all 1421
= 25 127
imp 1423 89
all 1424
imp 1425 89
imp 1158 89
all 1427
imp 1428 89
imp 1426 1429
all 1430
all 1431
all 1432
all 1429
all 1434
imp 505 1183
imp 1175 1436
all 1437
all 1438
all 1439
* 1301 1
= 1441 163
imp 1442 89
all 1443
imp 1444 89
imp 505 1445
all 1446
all 1447
all 1448
imp 506 89
imp 1445 505
imp 1450 1451
all 1452
all 1453
all 1454
= 493 255
imp 1456 89
all 1457
imp 1458 89
= 493 142
imp 1460 89
all 1461
imp 1462 89
= 59 650
imp 1464 89
all 1465
imp 1466 89
imp 1276 1149
imp 1467 1468
all 1469
imp 1470 89
imp 1463 1471
imp 1472 89
imp 1473 89
imp 1459 1474
imp 1475 89
* 17 255
= 59 1477
imp 1478 89
all 1479
imp 1480 89
* 17 142
= 59 1482
imp 1483 89
all 1484
imp 1485 89
* 17 127
= 59 1487
imp 1488 89
all 1489
imp 1490 89
imp 1486 1491
imp 1481 1492
imp 1476 1493
all 1494
all 1495
all 1496
all 1497
all 1498
imp 119 505
all 1500
all 1501
imp 753 466
imp 1145 1503
all 1504
= 55 17
imp 1506 89
all 1507
imp 1508 89
imp 753 788
imp 1145 1510
all 1511
imp 1512 89
imp 97 1513
imp 1514 89
imp 1515 89
imp 1509 1516
imp 1517 89
imp 1505 1518
all 1519
all 1520
= 493 69
imp 1522 89
all 1523
imp 1524 89
imp 1175 1525
all 1526
all 1527
all 1528
imp 1145 466
imp 753 1530
all 1531
= 59 1301
imp 1533 89
all 1534
imp 1535 89
imp 1536 1145
imp 1145 1536
imp 1538 89
imp 1537 1539
imp 1540 89
imp 1532 1541
all 1542
all 1543
all 1544
imp 1149 466
imp 753 1546
all 1547
imp 1536 753
imp 753 1536
imp 1550 89
imp 1549 1551
imp 1552 89
imp 1548 1553
all 1554
all 1555
all 1556
= 372 127
imp 1558 89
all 1559
imp 1560 89
imp 754 1093
imp 1149 1562
all 1563
imp 1564 89
imp 1561 1565
imp 1566 89
imp 1175 89
imp 1568 1183
imp 1525 1569
imp 1569 1525
imp 1571 89
imp 1570 1572
imp 1573 89
imp 1567 1574
all 1575
all 1576
all 1577
s 261
= 388 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 127
= 17 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
* 276 477
s 1593
= 7 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 5
= 671 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
imp 1607 440
imp 1608 89
imp 1609 89
imp 351 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1342 1618
all 1619
imp 1620 89
imp 1592 1621
imp 1622 89
imp 1623 89
imp 387 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
* 183 650
s 1633
= 7 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 5
= 405 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
= 1208 5
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1647 1652
imp 1653 89
imp 1654 89
imp 1396 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1183 1663
imp 1663 1183
imp 1665 89
imp 1664 1666
imp 1667 89
imp 1632 1668
all 1669
all 1670
imp 761 1671
all 1672
all 1673
all 1674
= 372 17
imp 1676 89
all 1677
imp 1678 89
imp 754 1116
imp 1145 1680
all 1681
imp 1682 89
imp 1679 1683
imp 1684 89
imp 119 753
imp 1686 89
imp 781 1687
imp 1688 89
imp 754 1689
imp 1685 1690
all 1691
all 1692
= 583 69
imp 1694 89
all 1695
imp 1696 89
imp 587 1697
imp 1121 1698
all 1699
all 1700
= 8 127
imp 1702 89
all 1703
imp 1704 89
imp 1705 753
imp 587 1706
all 1707
imp 136 89
imp 1708 1709
imp 1710 89
imp 1711 89
imp 587 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
all 1717
all 1718
imp 331 322
all 1720
all 1721
all 1722
all 1723
imp 322 89
all 1725
imp 1726 89
all 1727
all 1728
all 1729
* 5 5
* 5 1731
s 1732
= 58 1733
imp 1734 89
all 1735
imp 1736 89
imp 587 1737
all 1738
* 1301 59
* 163 70
= 1740 1741
all 1742
all 1743
all 1744
all 1745
= 8 142
imp 1747 89
all 1748
imp 1749 89
imp 1750 1276
imp 587 1751
all 1752
* 183 255
s 1754
* 1755 5
* 276 255
s 1757
* 1758 1
s 1759
= 1756 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 249 1767
imp 1426 1768
imp 1753 1769
imp 1392 1770
all 1771
all 1772
all 1773
all 1774
s 70
* 5 1776
+ 1777 1
* 17 1778
s 1779
* 422 1776
= 1780 1781
all 1782
all 1783
all 1784
imp 219 1145
imp 587 1786
all 1787
* 6 142
s 1789
* 1790 1
* 338 17
s 1792
= 1791 1793
imp 1794 89
all 1795
imp 1796 89
imp 1078 1797
all 1798
imp 1799 89
all 1800
imp 1801 89
imp 1788 1802
imp 1121 1803
all 1804
all 1805
s 281
+ 1301 5
* 1807 1808
+ 17 1809
* 1 1808
+ 1811 17
* 1812 276
+ 1813 5
= 1810 1814
all 1815
all 1816
all 1817
all 1818
* 338 1
= 1820 5
imp 1821 89
all 1822
imp 1823 89
+ 255 5
= 1825 344
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 342 1830
imp 1831 89
imp 1824 1832
imp 351 1833
all 1834
all 1835
all 1836
all 1837
all 1838
imp 1705 1149
imp 587 1840
all 1841
= 5 344
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 342 1847
imp 1848 89
= 184 255
imp 1850 89
all 1851
imp 1852 89
= 127 1640
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1638 1858
imp 1859 89
imp 1647 1860
imp 1853 1861
all 1862
all 1863
imp 1864 89
imp 1849 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1705 1870
imp 1842 1871
imp 1098 1872
all 1873
all 1874
all 1875
all 1876
imp 322 1750
all 1878
all 1879
all 1880
all 1881
= 143 5
imp 1883 89
all 1884
imp 1885 89
= 127 802
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 800 1891
imp 1892 89
imp 1647 1893
imp 1853 1894
all 1895
all 1896
imp 1897 89
all 1898
imp 1899 89
imp 1886 1900
imp 1708 1901
imp 587 1902
all 1903
all 1904
all 1905
all 1906
= 184 650
imp 1908 89
all 1909
imp 1910 89
* 183 405
s 1912
= 7 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 5
= 412 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 322
imp 1911 1927
all 1928
all 1929
imp 1930 89
imp 1592 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
all 1939
all 1940
all 1941
all 1942
* 183 412
s 1944
= 7 1945
imp 1946 89
all 1947
imp 1948 89
* 1 1945
+ 1950 5
= 477 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
imp 1958 1647
imp 1853 1959
all 1960
all 1961
imp 809 1647
imp 794 1963
imp 1962 1964
all 1965
all 1966
all 1967
all 1968
all 1969
all 1970
all 1971
imp 1332 1116
+ 255 1
= 1974 127
imp 1975 89
all 1976
imp 1977 89
= 1 183
imp 1978 1979
imp 1980 89
imp 1973 1981
imp 1982 89
* 6 650
s 1984
= 184 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 17
= 405 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
imp 1998 89
imp 1983 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 249 2007
all 2008
= 388 405
imp 2010 89
all 2011
imp 2012 89
imp 2013 1116
+ 405 1
= 2015 127
imp 2016 89
all 2017
imp 2018 89
imp 2019 1979
imp 2020 89
imp 2014 2021
imp 2022 89
* 6 412
s 2024
= 184 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 17
= 477 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
imp 2038 89
imp 2023 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 322 2044
imp 1853 2045
all 2046
all 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2009 2054
all 2055
all 2056
all 2057
all 2058
imp 201 89
imp 2060 219
all 2061
all 2062
imp 794 755
= 1 6
imp 132 2065
imp 2066 89
imp 2064 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
all 2072
all 2073
= 388 142
imp 2075 89
all 2076
imp 2077 89
imp 2078 1387
= 5 183
imp 147 2080
imp 2081 89
imp 2079 2082
imp 2083 89
imp 2078 1116
imp 147 1979
imp 2086 89
imp 2085 2087
imp 2088 89
imp 2089 119
imp 2084 2090
all 2091
all 2092
all 2093
all 2094
= 388 650
imp 2096 89
all 2097
imp 2098 89
imp 2013 1387
imp 2019 2080
imp 2101 89
imp 2100 2102
imp 2103 89
imp 363 1958
imp 2104 2105
imp 2099 2106
all 2107
all 2108
all 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
all 2116
all 2117
all 2118
all 2119
* 276 650
s 2121
= 7 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 5
= 405 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
imp 2135 440
imp 2136 89
imp 2137 89
imp 351 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 404 2146
all 2147
imp 2148 89
imp 387 2149
imp 2150 89
imp 2151 89
imp 387 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
all 2160
all 2161
* 256 5
s 2163
= 254 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 142
= 17 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
= 7 650
imp 2178 89
all 2179
imp 2180 89
imp 2181 1618
all 2182
imp 2183 89
imp 2177 2184
imp 2185 89
imp 2186 89
imp 387 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
s 1333
+ 2196 1
s 256
* 2198 5
s 2199
= 2197 2200
imp 2201 89
all 2202
imp 2203 89
* 1 2200
+ 2205 1333
= 17 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2204 2211
imp 2212 89
= 7 651
imp 2214 89
all 2215
imp 2216 89
imp 2217 1618
all 2218
imp 2219 89
imp 2213 2220
imp 2221 89
imp 2222 89
imp 387 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 363 2231
imp 2195 2232
all 2233
all 2234
all 2235
all 2236
all 2237
imp 1342 635
all 2239
imp 2240 89
imp 1592 2241
imp 2242 89
imp 2243 89
imp 387 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
all 2255
all 2256
all 2257
* 253 405
s 2259
= 7 2260
imp 2261 89
all 2262
imp 2263 89
* 1 2260
+ 2265 5
= 412 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2264 2271
imp 2272 89
+ 491 163
+ 678 17
+ 2275 493
= 2274 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 536
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 207 2288
imp 2289 89
imp 488 2290
imp 2291 89
imp 2292 89
imp 2273 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 440
imp 2299 89
imp 2300 89
imp 351 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 404 2309
all 2310
imp 2311 89
imp 387 2312
imp 2313 89
imp 2314 89
imp 387 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
all 2323
all 2324
all 2325
all 2326
imp 1175 206
+ 509 1206
+ 142 1208
= 2329 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 466
imp 2340 89
= 1 371
imp 2342 2343
imp 2344 89
imp 2341 2345
imp 2346 89
imp 1568 2347
imp 2348 89
imp 2328 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
all 2354
all 2355
+ 1334 510
= 2357 1240
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
all 2364
all 2365
all 2366
imp 1386 206
imp 1386 89
* 650 5
+ 255 2370
* 650 1
+ 148 2372
= 2371 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 1651 487
* 405 5
+ 509 2382
* 405 1
+ 127 2384
= 2383 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
= 5 51
imp 2395 2396
imp 2395 89
= 5 371
imp 2398 2399
imp 2400 89
imp 2397 2401
imp 2402 89
imp 1652 2403
imp 2404 89
imp 2381 2405
imp 2406 89
imp 2407 89
imp 2380 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2369 2413
imp 2414 89
imp 2368 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
all 2420
all 2421
all 2422
* 253 671
s 2424
= 7 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 5
= 678 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
+ 935 163
+ 867 17
+ 2440 493
= 2439 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 536
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 207 2453
imp 2454 89
imp 488 2455
imp 2456 89
imp 2457 89
imp 2438 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 440
imp 2464 89
imp 2465 89
imp 351 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2181 2474
all 2475
imp 2476 89
imp 2177 2477
imp 2478 89
imp 2479 89
imp 387 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
+ 671 163
+ 477 17
+ 2490 493
= 2489 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 536
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 207 2503
imp 2504 89
imp 488 2505
imp 2506 89
imp 2507 89
imp 727 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2217 2474
all 2514
imp 2515 89
imp 2213 2516
imp 2517 89
imp 2518 89
imp 387 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2513 2527
imp 2488 2528
all 2529
all 2530
all 2531
all 2532
all 2533
all 2534
all 2535
imp 1342 903
all 2537
imp 2538 89
imp 1592 2539
imp 2540 89
imp 2541 89
imp 387 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
all 2553
all 2554
all 2555
all 2556
all 2557
= 184 477
imp 2559 89
all 2560
imp 2561 89
= 7 1755
imp 2563 89
all 2564
imp 2565 89
* 1 1755
+ 2567 5
= 650 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2566 2573
imp 2574 89
imp 2575 1926
imp 2562 2576
all 2577
all 2578
s 477
* 2580 5
s 2581
= 254 2582
imp 2583 89
all 2584
imp 2585 89
* 1 2582
+ 2587 142
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2586 2593
imp 2594 89
= 7 671
imp 2596 89
all 2597
imp 2598 89
imp 2599 698
all 2600
imp 2601 89
imp 2595 2602
imp 2603 89
imp 2604 89
imp 387 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 388 2582
imp 2614 89
all 2615
imp 2616 89
+ 2587 127
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2599 635
all 2626
imp 2627 89
imp 2625 2628
imp 2629 89
imp 2630 89
imp 387 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 119
imp 2613 2640
imp 2579 2641
all 2642
all 2643
all 2644
all 2645
all 2646
all 2647
all 2648
= 143 477
imp 2650 89
all 2651
imp 2652 89
= 388 2260
imp 2654 89
all 2655
imp 2656 89
+ 2265 127
= 412 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2657 2663
imp 2664 89
= 388 491
imp 2666 89
all 2667
imp 2668 89
* 183 671
s 2670
= 7 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 5
= 678 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 624 2684
imp 2104 2685
imp 2669 2686
all 2687
all 2688
all 2689
s 678
s 2691
* 2692 5
s 2693
= 254 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 142
= 17 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
s 491
= 7 2708
imp 2709 89
all 2710
imp 2711 89
* 276 491
s 2713
= 7 2714
imp 2715 89
all 2716
imp 2717 89
* 1 2714
+ 2719 5
= 489 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2718 2725
imp 2726 89
imp 2727 440
imp 2728 89
imp 2729 89
imp 351 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2712 2738
all 2739
imp 2740 89
imp 2707 2741
imp 2742 89
imp 2743 89
imp 387 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
* 2691 5
s 2753
= 388 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 127
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
= 7 491
imp 2768 89
all 2769
imp 2770 89
imp 2771 698
all 2772
imp 2773 89
imp 2767 2774
imp 2775 89
imp 2776 89
imp 387 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
= 5 70
imp 2785 2786
imp 2752 2787
imp 2690 2788
imp 2665 2789
imp 2653 2790
all 2791
all 2792
all 2793
all 2794
all 2795
all 2796
all 2797
all 2798
all 2799
imp 761 207
all 2801
imp 1175 1183
imp 1183 1175
imp 2804 89
imp 2803 2805
imp 2806 89
imp 1247 2807
all 2808
all 2809
all 2810
= 2329 1209
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2340 2821
imp 2821 2340
imp 2823 89
imp 2822 2824
imp 2825 89
imp 1247 2826
all 2827
all 2828
all 2829
+ 142 2372
= 2371 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
= 1208 142
imp 2839 89
all 2840
imp 2841 89
imp 2842 487
imp 2842 89
+ 650 2384
= 2383 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 2396
imp 2855 89
imp 2857 2399
imp 2858 89
imp 2856 2859
imp 2860 89
imp 2844 2861
imp 2862 89
imp 2843 2863
imp 2864 89
= 1208 127
imp 2866 89
all 2867
imp 2868 89
imp 2869 206
imp 2869 89
+ 255 2384
= 2383 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 466
imp 2882 89
imp 2884 2343
imp 2885 89
imp 2883 2886
imp 2887 89
imp 2871 2888
imp 2889 89
imp 2870 2890
imp 2891 89
imp 2892 119
imp 2865 2893
imp 2838 2894
all 2895
all 2896
all 2897
all 2898
all 2899
+ 17 142
+ 2901 1206
+ 17 127
+ 2903 1208
= 2902 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 1216
all 2912
all 2913
all 2914
all 2915
= 142 0
imp 2917 487
imp 2917 89
+ 650 2382
+ 255 17
+ 2921 2384
= 2920 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
= 2372 5
imp 2930 89
all 2931
imp 2932 89
imp 2933 506
imp 2933 89
* 412 5
+ 509 2936
* 412 1
+ 127 2938
= 2937 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 524
imp 2949 89
imp 2951 527
imp 2952 89
imp 2950 2953
imp 2954 89
imp 2935 2955
imp 2956 89
imp 2934 2957
imp 2958 89
imp 2959 89
imp 2929 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2919 2965
imp 2966 89
imp 2918 2967
imp 2968 89
imp 2917 206
imp 2933 487
imp 2949 2396
imp 2951 2399
imp 2973 89
imp 2972 2974
imp 2975 89
imp 2935 2976
imp 2977 89
imp 2971 2978
imp 2979 89
imp 2980 89
imp 2929 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2919 2986
imp 2987 89
imp 2970 2988
imp 2989 89
imp 2990 119
imp 2969 2991
all 2992
all 2993
all 2994
all 2995
all 2996
v n17
+ 2998 163
+ 933 17
+ 3000 493
= 2999 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 536
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 207 3013
imp 3014 89
imp 488 3015
imp 3016 89
imp 3017 89
imp 932 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 440
imp 3024 89
imp 3025 89
imp 351 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 2599 3034
all 3035
imp 3036 89
imp 2595 3037
imp 3038 89
imp 3039 89
imp 387 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 866 3018
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 440
imp 3054 89
imp 3055 89
imp 351 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 2599 3064
all 3065
imp 3066 89
imp 2625 3067
imp 3068 89
imp 3069 89
imp 387 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 119
imp 3048 3079
imp 2579 3080
all 3081
all 3082
all 3083
all 3084
all 3085
all 3086
all 3087
all 3088
all 3089
= 1974 671
imp 3091 89
all 3092
imp 3093 89
* 256 412
s 3095
= 254 3096
imp 3097 89
all 3098
imp 3099 89
* 1 3096
+ 3101 142
= 477 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3100 3107
imp 3108 89
imp 1386 506
+ 867 2370
+ 869 2372
= 3111 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 1651 1386
= 127 51
imp 2395 3121
= 127 371
imp 2398 3123
imp 3124 89
imp 3122 3125
imp 3126 89
imp 1652 3127
imp 3128 89
imp 3120 3129
imp 3130 89
imp 3131 89
imp 3119 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 2369 3137
imp 3138 89
imp 3110 3139
imp 3140 89
= 388 489
imp 3142 89
all 3143
imp 3144 89
= 388 412
imp 3146 89
all 3147
imp 3148 89
imp 3149 1387
+ 412 1
= 3151 127
imp 3152 89
all 3153
imp 3154 89
imp 3155 2080
imp 3156 89
imp 3150 3157
imp 3158 89
* 183 678
s 3160
= 7 3161
imp 3162 89
all 3163
imp 3164 89
* 1 3161
+ 3166 5
= 491 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3165 3172
imp 3173 89
imp 1607 3174
imp 3159 3175
imp 3145 3176
all 3177
all 3178
all 3179
s 2708
* 3181 5
s 3182
= 254 3183
imp 3184 89
all 3185
imp 3186 89
* 1 3183
+ 3188 142
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
s 489
= 7 3197
imp 3198 89
all 3199
imp 3200 89
* 253 867
s 3202
= 7 3203
imp 3204 89
all 3205
imp 3206 89
* 1 3203
+ 3208 5
= 935 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3207 3214
imp 3215 89
v n20
+ 3217 163
v n19
+ 3219 17
+ 3220 493
= 3218 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 536
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 207 3233
imp 3234 89
imp 488 3235
imp 3236 89
imp 3237 89
imp 3216 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 440
imp 3244 89
imp 3245 89
imp 351 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3201 3254
all 3255
imp 3256 89
imp 3196 3257
imp 3258 89
imp 3259 89
imp 387 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
* 2708 5
s 3269
= 388 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 127
= 17 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
= 7 489
imp 3284 89
all 3285
imp 3286 89
* 253 491
s 3288
= 7 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 5
= 489 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 3302 3238
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 440
imp 3308 89
imp 3309 89
imp 351 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3287 3318
all 3319
imp 3320 89
imp 3283 3321
imp 3322 89
imp 3323 89
imp 387 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 2786
imp 3268 3333
imp 3180 3334
imp 3141 3335
imp 3109 3336
imp 3094 3337
all 3338
all 3339
all 3340
all 3341
all 3342
all 3343
all 3344
all 3345
all 3346
all 3347
all 3348
all 3349
imp 280 810
all 3351
all 3352
imp 3353 813
all 3354
all 3355
all 3356
= 388 5
imp 3358 89
all 3359
imp 3360 89
imp 3361 188
imp 188 3361
imp 3363 89
imp 3362 3364
imp 3365 89
imp 2084 3366
imp 1886 3367
all 3368
all 3369
all 3370
all 3371
= 184 253
imp 3373 89
all 3374
imp 3375 89
imp 1926 761
imp 3376 3377
all 3378
all 3379
imp 2135 1958
imp 2084 3381
imp 1332 3382
all 3383
all 3384
all 3385
imp 2575 761
imp 1396 3387
all 3388
all 3389
imp 3386 3390
imp 3380 3391
imp 219 3392
all 3393
all 3394
all 3395
all 3396
all 3397
all 3398
= 184 678
imp 3400 89
all 3401
imp 3402 89
* 183 477
s 3404
= 7 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 5
= 671 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 761
imp 3403 3419
all 3420
all 3421
imp 1911 3377
all 3423
all 3424
+ 256 1
= 3426 2754
imp 3427 89
all 3428
imp 3429 89
+ 2759 255
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 2771 2738
all 3439
imp 3440 89
imp 3438 3441
imp 3442 89
imp 3443 89
imp 387 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
= 3426 653
imp 3453 89
all 3454
imp 3455 89
+ 658 255
= 17 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
imp 3464 701
imp 3465 89
imp 3466 89
imp 387 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
= 254 2754
imp 3476 89
all 3477
imp 3478 89
+ 2759 142
= 17 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3479 3485
imp 3486 89
* 253 489
s 3488
= 7 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 5
= 867 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
+ 3219 163
v n18
+ 3504 17
+ 3505 493
= 3503 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 536
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 207 3518
imp 3519 89
imp 488 3520
imp 3521 89
imp 3522 89
imp 3502 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 440
imp 3529 89
imp 3530 89
imp 351 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 2771 3539
all 3540
imp 3541 89
imp 3487 3542
imp 3543 89
imp 3544 89
imp 387 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
= 388 653
imp 3554 89
all 3555
imp 3556 89
+ 658 127
= 17 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3557 3563
imp 3564 89
imp 932 3523
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 440
imp 3571 89
imp 3572 89
imp 351 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 670 3581
all 3582
imp 3583 89
imp 3565 3584
imp 3585 89
imp 3586 89
imp 387 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 119
imp 3553 3596
imp 3475 3597
imp 3452 3598
imp 3425 3599
imp 3422 3600
all 3601
all 3602
all 3603
all 3604
all 3605
all 3606
all 3607
all 3608
all 3609
all 3610
all 3611
* 183 867
s 3613
= 7 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 5
= 935 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
imp 3627 761
imp 2562 3628
all 3629
all 3630
= 184 933
imp 3632 89
all 3633
imp 3634 89
* 183 491
s 3636
= 7 3637
imp 3638 89
all 3639
imp 3640 89
* 1 3637
+ 3642 5
= 489 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3641 3648
imp 3649 89
imp 3650 761
imp 3635 3651
all 3652
all 3653
= 184 412
imp 3655 89
all 3656
imp 3657 89
imp 2684 761
imp 3658 3659
all 3660
all 3661
s 405
+ 3663 1
= 3664 2582
imp 3665 89
all 3666
imp 3667 89
+ 2587 405
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3668 3674
imp 3675 89
* 276 2998
s 3677
= 7 3678
imp 3679 89
all 3680
imp 3681 89
* 1 3678
+ 3683 5
= 3504 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3682 3689
imp 3690 89
imp 3691 440
imp 3692 89
imp 3693 89
imp 351 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 2599 3702
all 3703
imp 3704 89
imp 3676 3705
imp 3706 89
imp 3707 89
imp 387 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
+ 651 1
s 933
* 3718 5
s 3719
= 3717 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 650
= 17 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
= 7 2998
imp 3734 89
all 3735
imp 3736 89
* 276 935
s 3738
= 7 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 5
= 933 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 440
imp 3753 89
imp 3754 89
imp 351 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3737 3763
all 3764
imp 3765 89
imp 3733 3766
imp 3767 89
imp 3768 89
imp 387 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
* 405 650
s 3778
+ 3779 1
s 412
* 3781 5
s 3782
= 3780 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 3778
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
= 7 477
imp 3797 89
all 3798
imp 3799 89
* 276 489
s 3801
= 7 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 5
= 867 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 440
imp 3816 89
imp 3817 89
imp 351 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3800 3826
all 3827
imp 3828 89
imp 3796 3829
imp 3830 89
imp 3831 89
imp 387 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
= 3426 2582
imp 3841 89
all 3842
imp 3843 89
+ 2587 255
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3844 3850
imp 3851 89
* 253 3504
s 3853
= 7 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 5
= 3219 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
v n24
+ 3868 163
v n23
+ 3870 17
+ 3871 493
= 3869 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 536
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 207 3884
imp 3885 89
imp 488 3886
imp 3887 89
imp 3888 89
imp 3867 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 440
imp 3895 89
imp 3896 89
imp 351 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 2599 3905
all 3906
imp 3907 89
imp 3852 3908
imp 3909 89
imp 3910 89
imp 387 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
= 254 3720
imp 3920 89
all 3921
imp 3922 89
+ 3725 142
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
* 253 933
s 3932
= 7 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 5
= 2998 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3946 3889
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 440
imp 3952 89
imp 3953 89
imp 351 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3737 3962
all 3963
imp 3964 89
imp 3931 3965
imp 3966 89
imp 3967 89
imp 387 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
= 388 3783
imp 3977 89
all 3978
imp 3979 89
+ 3788 127
= 17 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3216 3889
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 440
imp 3994 89
imp 3995 89
imp 351 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 3800 4004
all 4005
imp 4006 89
imp 3988 4007
imp 4008 89
imp 4009 89
imp 387 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
= 1 69
imp 4018 4019
imp 3976 4020
imp 3919 4021
imp 3840 4022
imp 3777 4023
imp 3716 4024
imp 3662 4025
imp 3654 4026
imp 3631 4027
all 4028
all 4029
all 4030
all 4031
all 4032
all 4033
all 4034
all 4035
all 4036
all 4037
all 4038
all 4039
all 4040
all 4041
all 4042
all 4043
hyp
+ 255 510
+ 0 512
= 4046 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
= 371 0
imp 4056 487
= 583 371
imp 4058 89
all 4059
imp 4060 89
= 7 371
imp 4062 89
all 4063
imp 4064 89
* 371 17
+ 4066 1
= 4067 127
imp 4068 89
imp 4065 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4061 4074
imp 4075 89
imp 4057 4076
imp 4077 89
* 5 412
s 4079
+ 4080 1
s 183
* 4082 127
s 4083
= 4081 4084
imp 4085 89
all 4086
imp 4087 89
* 1 4084
+ 4089 4079
= 142 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4088 4095
imp 4096 89
imp 322 4097
imp 1911 4098
all 4099
all 4100
imp 1592 89
imp 4101 4102
imp 4103 89
imp 4104 89
imp 387 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
+ 650 1208
= 2329 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
+ 51 512
= 1248 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4124 4132
imp 4132 4124
imp 4134 89
imp 4133 4135
imp 4136 89
imp 4113 4137
imp 4078 4138
imp 4055 4139
imp 1567 4140
all 4141
all 4142
all 4143
all 4144
= 372 142
imp 4146 89
all 4147
imp 4148 89
= 1 142
imp 754 4150
imp 1276 4151
all 4152
imp 4153 89
imp 4149 4154
imp 4155 89
+ 650 1206
+ 0 1208
= 4157 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
+ 51 17
= 4167 127
imp 1392 4168
= 143 51
imp 4170 89
all 4171
imp 4172 89
imp 4173 506
imp 4174 89
imp 4169 4175
imp 4176 89
= 4067 142
imp 4178 89
imp 4065 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4061 4184
imp 4185 89
imp 4057 4186
imp 4187 89
* 5 477
s 4189
+ 4190 1
= 4191 4084
imp 4192 89
all 4193
imp 4194 89
+ 4089 4189
= 142 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 322 4203
imp 1911 4204
all 4205
all 4206
imp 4207 4102
imp 4208 89
imp 4209 89
imp 387 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
+ 17 1206
= 4219 2330
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
+ 51 1208
= 4219 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4227 4235
imp 4218 4236
imp 4188 4237
imp 4177 4238
imp 4166 4239
imp 4156 4240
all 4241
all 4242
all 4243
all 4244
all 4245
imp 4246 89
imp 4145 4247
imp 4248 89
imp 4249 89
imp 1943 4250
mp 1943 4045 4045
intro 4252
intro 4253
mp 4251 4045 4254
intro 4255
dne 4256
mp 1943 4045 4257
v n25
+ 4259 163
= 4260 3872
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 536
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 207 4272
imp 4273 89
imp 488 4274
imp 4275 89
imp 4276 89
imp 3867 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 440
imp 4283 89
imp 4284 89
imp 351 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 2599 4293
all 4294
imp 4295 89
imp 3852 4296
imp 4297 89
imp 4298 89
imp 387 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 3946 4277
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 440
imp 4313 89
imp 4314 89
imp 351 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 3737 4323
all 4324
imp 4325 89
imp 3931 4326
imp 4327 89
imp 4328 89
imp 387 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 3216 4277
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 440
imp 4343 89
imp 4344 89
imp 351 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 3800 4353
all 4354
imp 4355 89
imp 3988 4356
imp 4357 89
imp 4358 89
imp 387 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 4019
imp 4337 4368
imp 4307 4369
imp 3840 4370
imp 3777 4371
imp 3716 4372
imp 3662 4373
imp 3654 4374
imp 3631 4375
all 4376
all 4377
all 4378
all 4379
all 4380
all 4381
all 4382
all 4383
all 4384
all 4385
all 4386
all 4387
all 4388
all 4389
spec 4043 5 4045
spec 4390 1 4391
gen 4392
gen 4393
mp 4044 4258 4394
intro 4395
intro 4396
intro 4397
= 184 3718
imp 4399 89
all 4400
imp 4401 89
imp 4402 3651
all 4403
all 4404
s 3718
* 4406 5
s 4407
= 3717 4408
imp 4409 89
all 4410
imp 4411 89
* 1 4408
+ 4413 650
= 17 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4412 4419
imp 4420 89
s 2998
= 7 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 3763
all 4427
imp 4428 89
imp 4421 4429
imp 4430 89
imp 4431 89
imp 387 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
= 254 4408
imp 4441 89
all 4442
imp 4443 89
+ 4413 142
= 17 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4444 4450
imp 4451 89
imp 4426 3962
all 4453
imp 4454 89
imp 4452 4455
imp 4456 89
imp 4457 89
imp 387 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 4020
imp 3919 4467
imp 3840 4468
imp 4440 4469
imp 3716 4470
imp 3662 4471
imp 4405 4472
imp 3631 4473
all 4474
all 4475
all 4476
all 4477
all 4478
all 4479
all 4480
all 4481
all 4482
all 4483
all 4484
all 4485
all 4486
imp 4041 4487
all 4488
= 184 0
imp 4490 89
all 4491
imp 4492 89
imp 4493 3651
all 4494
all 4495
= 3717 374
imp 4497 89
all 4498
imp 4499 89
+ 379 650
= 17 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
imp 404 3763
all 4509
imp 4510 89
imp 4508 4511
imp 4512 89
imp 4513 89
imp 387 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
+ 3870 163
v n22
+ 4524 17
+ 4525 493
= 4523 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 536
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 207 4538
imp 4539 89
imp 488 4540
imp 4541 89
imp 4542 89
imp 3867 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 440
imp 4549 89
imp 4550 89
imp 351 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 2599 4559
all 4560
imp 4561 89
imp 3852 4562
imp 4563 89
imp 4564 89
imp 387 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
= 254 374
imp 4574 89
all 4575
imp 4576 89
+ 379 142
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4577 4583
imp 4584 89
imp 3946 4543
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 440
imp 4591 89
imp 4592 89
imp 351 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 404 4601
all 4602
imp 4603 89
imp 4585 4604
imp 4605 89
imp 4606 89
imp 387 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 3216 4543
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 440
imp 4621 89
imp 4622 89
imp 351 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 3800 4631
all 4632
imp 4633 89
imp 3988 4634
imp 4635 89
imp 4636 89
imp 387 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 4019
imp 4615 4646
imp 4573 4647
imp 3840 4648
imp 4522 4649
imp 3716 4650
imp 3662 4651
imp 4496 4652
imp 3631 4653
all 4654
all 4655
all 4656
all 4657
all 4658
all 4659
all 4660
all 4661
all 4662
all 4663
all 4664
all 4665
all 4666
ind 4041
= 5 493
* 253 2998
s 4670
= 7 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 5
= 3504 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
imp 4684 3889
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 440
imp 4690 89
imp 4691 89
imp 351 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 404 4700
all 4701
imp 4702 89
imp 400 4703
imp 4704 89
imp 4705 89
imp 387 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 466
= 3219 479
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 476 4720
imp 4721 89
+ 3868 17
+ 4723 493
= 4260 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 536
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 207 4736
imp 4737 89
imp 488 4738
imp 4739 89
imp 4740 89
imp 4722 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 440
imp 4747 89
imp 4748 89
imp 351 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 404 4757
all 4758
imp 4759 89
imp 400 4760
imp 4761 89
imp 4762 89
imp 387 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 466
all 4772
v n26
+ 4774 163
+ 4259 17
+ 4776 493
= 4775 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 536
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 207 4789
imp 4790 89
imp 488 4791
imp 4792 89
imp 4793 89
imp 486 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 440
imp 4800 89
imp 4801 89
imp 351 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 404 4810
all 4811
imp 4812 89
imp 400 4813
imp 4814 89
imp 4815 89
imp 387 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 466
all 4825
all 4826
v n27
+ 4828 163
= 4829 494
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 536
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 207 4841
imp 4842 89
imp 488 4843
imp 4844 89
imp 4845 89
imp 486 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 440
imp 4852 89
imp 4853 89
imp 351 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 404 4862
all 4863
imp 4864 89
imp 400 4865
imp 4866 89
imp 4867 89
imp 387 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 466
all 4877
all 4878
all 4879
spec 581 867 4045
spec 4880 489 4881
spec 4827 671 4882
spec 4773 477 4883
spec 4715 5 4884
mp 4615 4885 4045
refl 5
law 4887
subst 1116 5 51 4886 4888
* 17 51
* 127 51
= 1 4891
spec 53 17 4045
refl 4890
law 4894
subst 4892 4890 17 4893 4895
= 3664 3783
imp 4897 89
all 4898
imp 4899 89
+ 3788 405
= 17 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4900 4906
imp 4907 89
imp 4908 3829
imp 4909 89
imp 4910 89
imp 387 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 184 671
imp 4920 89
all 4921
imp 4922 89
* 183 935
s 4924
= 7 4925
imp 4926 89
all 4927
imp 4928 89
* 1 4925
+ 4930 5
= 933 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4929 4936
imp 4937 89
imp 4938 761
imp 4923 4939
all 4940
all 4941
imp 3174 761
imp 2562 4943
all 4944
all 4945
+ 3781 1
s 671
* 4948 5
s 4949
= 4947 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 412
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
= 7 678
imp 4964 89
all 4965
imp 4966 89
* 276 3504
s 4968
= 7 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 5
= 3219 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
imp 4982 440
imp 4983 89
imp 4984 89
imp 351 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4967 4993
all 4994
imp 4995 89
imp 4963 4996
imp 4997 89
imp 4998 89
imp 387 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
= 4947 2582
imp 5008 89
all 5009
imp 5010 89
+ 2587 412
= 17 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5011 5017
imp 5018 89
* 276 867
s 5020
= 7 5021
imp 5022 89
all 5023
imp 5024 89
* 1 5021
+ 5026 5
= 935 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5025 5032
imp 5033 89
imp 5034 440
imp 5035 89
imp 5036 89
imp 351 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 2599 5045
all 5046
imp 5047 89
imp 5019 5048
imp 5049 89
imp 5050 89
imp 387 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
= 3717 4950
imp 5060 89
all 5061
imp 5062 89
+ 4955 650
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
* 253 3219
s 5072
= 7 5073
imp 5074 89
all 5075
imp 5076 89
* 1 5073
+ 5078 5
= 3217 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
imp 5086 3889
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 440
imp 5092 89
imp 5093 89
imp 351 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 4967 5102
all 5103
imp 5104 89
imp 5071 5105
imp 5106 89
imp 5107 89
imp 387 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
* 253 935
s 5117
= 7 5118
imp 5119 89
all 5120
imp 5121 89
* 1 5118
+ 5123 5
= 933 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5122 5129
imp 5130 89
imp 5131 3889
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 440
imp 5137 89
imp 5138 89
imp 351 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 2599 5147
all 5148
imp 5149 89
imp 2625 5150
imp 5151 89
imp 5152 89
imp 387 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
= 127 1
imp 5161 5162
imp 5116 5163
imp 5059 5164
imp 5007 5165
imp 4946 5166
imp 4942 5167
* 183 933
s 5169
= 7 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 5
= 2998 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
imp 5183 761
imp 3403 5184
all 5185
all 5186
imp 4923 3651
all 5188
all 5189
+ 2580 1
= 5191 2754
imp 5192 89
all 5193
imp 5194 89
+ 2759 477
= 17 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
* 276 3219
s 5204
= 7 5205
imp 5206 89
all 5207
imp 5208 89
* 1 5205
+ 5210 5
= 3217 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5209 5216
imp 5217 89
imp 5218 440
imp 5219 89
imp 5220 89
imp 351 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 2771 5229
all 5230
imp 5231 89
imp 5203 5232
imp 5233 89
imp 5234 89
imp 387 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
= 5191 4950
imp 5244 89
all 5245
imp 5246 89
+ 4955 477
= 17 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 5247 5253
imp 5254 89
imp 4967 3763
all 5256
imp 5257 89
imp 5255 5258
imp 5259 89
imp 5260 89
imp 387 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
* 253 3217
s 5270
= 7 5271
imp 5272 89
all 5273
imp 5274 89
v n21
* 1 5271
+ 5277 5
= 5276 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5275 5283
imp 5284 89
imp 5285 4741
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 440
imp 5291 89
imp 5292 89
imp 351 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 2771 5301
all 5302
imp 5303 89
imp 3487 5304
imp 5305 89
imp 5306 89
imp 387 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
= 388 4950
imp 5316 89
all 5317
imp 5318 89
+ 4955 127
= 17 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 3946 4741
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 440
imp 5333 89
imp 5334 89
imp 351 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 4967 5343
all 5344
imp 5345 89
imp 5327 5346
imp 5347 89
imp 5348 89
imp 387 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 119
imp 5315 5358
imp 5269 5359
imp 5243 5360
imp 5190 5361
imp 5187 5362
all 5363
= 184 491
imp 5365 89
all 5366
imp 5367 89
* 183 2998
s 5369
= 7 5370
imp 5371 89
all 5372
imp 5373 89
* 1 5370
+ 5375 5
= 3504 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
imp 5383 761
imp 5368 5384
all 5385
all 5386
* 183 489
s 5388
= 7 5389
imp 5390 89
all 5391
imp 5392 89
* 1 5389
+ 5394 5
= 867 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5393 5400
imp 5401 89
imp 5402 761
imp 3403 5403
all 5404
all 5405
= 3426 3270
imp 5407 89
all 5408
imp 5409 89
+ 3275 255
= 17 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
* 276 3217
s 5419
= 7 5420
imp 5421 89
all 5422
imp 5423 89
* 1 5420
+ 5425 5
= 5276 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5424 5431
imp 5432 89
imp 5433 440
imp 5434 89
imp 5435 89
imp 351 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 3287 5444
all 5445
imp 5446 89
imp 5418 5447
imp 5448 89
imp 5449 89
imp 387 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
* 276 933
s 5459
= 7 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 5
= 2998 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
imp 5473 440
imp 5474 89
imp 5475 89
imp 351 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 2771 5484
all 5485
imp 5486 89
imp 3438 5487
imp 5488 89
imp 5489 89
imp 387 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
= 254 3270
imp 5499 89
all 5500
imp 5501 89
+ 3275 142
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
* 253 5276
s 5511
= 7 5512
imp 5513 89
all 5514
imp 5515 89
* 1 5512
+ 5517 5
= 4524 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5516 5523
imp 5524 89
imp 5525 4794
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 440
imp 5531 89
imp 5532 89
imp 351 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 3287 5541
all 5542
imp 5543 89
imp 5510 5544
imp 5545 89
imp 5546 89
imp 387 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 4684 4794
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 440
imp 5561 89
imp 5562 89
imp 351 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 2771 5571
all 5572
imp 5573 89
imp 2767 5574
imp 5575 89
imp 5576 89
imp 387 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 119
imp 5555 5586
imp 5498 5587
imp 5458 5588
imp 5406 5589
imp 5387 5590
all 5591
all 5592
= 184 489
imp 5594 89
all 5595
imp 5596 89
* 183 3504
s 5598
= 7 5599
imp 5600 89
all 5601
imp 5602 89
* 1 5599
+ 5604 5
= 3219 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
imp 5612 761
imp 5597 5613
all 5614
all 5615
imp 1911 3628
all 5617
all 5618
* 3197 5
s 5620
= 3426 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 255
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
= 7 867
imp 5635 89
all 5636
imp 5637 89
* 276 5276
s 5639
= 7 5640
imp 5641 89
all 5642
imp 5643 89
* 1 5640
+ 5645 5
= 4524 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5644 5651
imp 5652 89
imp 5653 440
imp 5654 89
imp 5655 89
imp 351 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5638 5664
all 5665
imp 5666 89
imp 5634 5667
imp 5668 89
imp 5669 89
imp 387 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 670 3702
all 5679
imp 5680 89
imp 3464 5681
imp 5682 89
imp 5683 89
imp 387 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
= 254 5621
imp 5693 89
all 5694
imp 5695 89
+ 5626 142
= 17 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5696 5702
imp 5703 89
* 253 4524
s 5705
= 7 5706
imp 5707 89
all 5708
imp 5709 89
* 1 5706
+ 5711 5
= 3870 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5710 5717
imp 5718 89
+ 4774 17
+ 5720 493
= 4829 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 536
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 207 5733
imp 5734 89
imp 488 5735
imp 5736 89
imp 5737 89
imp 5719 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 440
imp 5744 89
imp 5745 89
imp 351 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5638 5754
all 5755
imp 5756 89
imp 5704 5757
imp 5758 89
imp 5759 89
imp 387 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 3867 5738
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 440
imp 5774 89
imp 5775 89
imp 351 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 670 5784
all 5785
imp 5786 89
imp 3565 5787
imp 5788 89
imp 5789 89
imp 387 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 119
imp 5768 5799
imp 5692 5800
imp 5678 5801
imp 5619 5802
imp 5616 5803
all 5804
all 5805
all 5806
= 184 867
imp 5808 89
all 5809
imp 5810 89
* 183 3219
s 5812
= 7 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 5
= 3217 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
imp 5826 761
imp 5811 5827
all 5828
all 5829
= 933 1919
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 1917 5835
imp 5836 89
imp 5837 761
imp 1911 5838
all 5839
all 5840
s 867
* 5842 5
s 5843
= 3426 5844
imp 5845 89
all 5846
imp 5847 89
* 1 5844
+ 5849 255
= 17 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5848 5855
imp 5856 89
= 7 935
imp 5858 89
all 5859
imp 5860 89
* 276 4524
s 5862
= 7 5863
imp 5864 89
all 5865
imp 5866 89
* 1 5863
+ 5868 5
= 3870 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5867 5874
imp 5875 89
imp 5876 440
imp 5877 89
imp 5878 89
imp 351 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5861 5887
all 5888
imp 5889 89
imp 5857 5890
imp 5891 89
imp 5892 89
imp 387 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
= 3219 680
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 677 5906
imp 5907 89
imp 5908 440
imp 5909 89
imp 5910 89
imp 351 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 670 5919
all 5920
imp 5921 89
imp 3464 5922
imp 5923 89
imp 5924 89
imp 387 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
= 254 5844
imp 5934 89
all 5935
imp 5936 89
+ 5849 142
= 17 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
* 253 3870
s 5946
= 7 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 5
= 3868 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
v n28
+ 5961 163
+ 4828 17
+ 5963 493
= 5962 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 536
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 207 5976
imp 5977 89
imp 488 5978
imp 5979 89
imp 5980 89
imp 5960 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 440
imp 5987 89
imp 5988 89
imp 351 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5861 5997
all 5998
imp 5999 89
imp 5945 6000
imp 6001 89
imp 6002 89
imp 387 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
= 3217 925
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 923 6016
imp 6017 89
imp 6018 5981
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 440
imp 6024 89
imp 6025 89
imp 351 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 670 6034
all 6035
imp 6036 89
imp 3565 6037
imp 6038 89
imp 6039 89
imp 387 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 119
imp 6011 6049
imp 5933 6050
imp 5901 6051
imp 5841 6052
imp 5830 6053
all 6054
all 6055
all 6056
all 6057
= 184 935
imp 6059 89
all 6060
imp 6061 89
* 183 3217
s 6063
= 7 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 5
= 5276 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
imp 6077 761
imp 6062 6078
all 6079
all 6080
s 935
* 6082 5
s 6083
= 3426 6084
imp 6085 89
all 6086
imp 6087 89
* 1 6084
+ 6089 255
= 17 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6088 6095
imp 6096 89
= 7 933
imp 6098 89
all 6099
imp 6100 89
* 276 3870
s 6102
= 7 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 5
= 3868 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
imp 6116 440
imp 6117 89
imp 6118 89
imp 351 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6101 6127
all 6128
imp 6129 89
imp 6097 6130
imp 6131 89
imp 6132 89
imp 387 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
= 254 6084
imp 6142 89
all 6143
imp 6144 89
+ 6089 142
= 17 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6145 6151
imp 6152 89
* 253 3868
s 6154
= 7 6155
imp 6156 89
all 6157
imp 6158 89
* 1 6155
+ 6160 5
= 4259 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6159 6166
imp 6167 89
v n29
+ 6169 163
+ 5961 17
+ 6171 493
= 6170 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 536
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 207 6184
imp 6185 89
imp 488 6186
imp 6187 89
imp 6188 89
imp 6168 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 440
imp 6195 89
imp 6196 89
imp 351 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6101 6205
all 6206
imp 6207 89
imp 6153 6208
imp 6209 89
imp 6210 89
imp 387 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 932 6189
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 440
imp 6225 89
imp 6226 89
imp 351 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 670 6235
all 6236
imp 6237 89
imp 3565 6238
imp 6239 89
imp 6240 89
imp 387 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 119
imp 6219 6250
imp 3475 6251
imp 6141 6252
imp 3425 6253
imp 6081 6254
all 6255
all 6256
all 6257
all 6258
all 6259
= 4524 3411
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 3409 6265
imp 6266 89
imp 6267 761
imp 3635 6268
all 6269
all 6270
= 3426 3720
imp 6272 89
all 6273
imp 6274 89
+ 3725 255
= 17 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6275 6281
imp 6282 89
= 4259 2720
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 2718 6288
imp 6289 89
imp 6290 440
imp 6291 89
imp 6292 89
imp 351 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 3737 6301
all 6302
imp 6303 89
imp 6283 6304
imp 6305 89
imp 6306 89
imp 387 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
= 4774 3495
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 3493 6320
imp 6321 89
v n30
+ 6323 163
+ 6169 17
+ 6325 493
= 6324 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 536
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 207 6338
imp 6339 89
imp 488 6340
imp 6341 89
imp 6342 89
imp 6322 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 440
imp 6349 89
imp 6350 89
imp 351 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 3737 6359
all 6360
imp 6361 89
imp 3931 6362
imp 6363 89
imp 6364 89
imp 387 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 932 6343
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 440
imp 6379 89
imp 6380 89
imp 351 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 670 6389
all 6390
imp 6391 89
imp 3565 6392
imp 6393 89
imp 6394 89
imp 387 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 119
imp 6373 6404
imp 3475 6405
imp 6315 6406
imp 3425 6407
imp 6271 6408
all 6409
all 6410
all 6411
all 6412
all 6413
all 6414
= 184 2998
imp 6416 89
all 6417
imp 6418 89
imp 6419 3419
all 6420
all 6421
* 4422 5
s 6423
= 3426 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 255
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
= 7 3504
imp 6438 89
all 6439
imp 6440 89
imp 6441 2738
all 6442
imp 6443 89
imp 6437 6444
imp 6445 89
imp 6446 89
imp 387 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
= 254 6424
imp 6456 89
all 6457
imp 6458 89
+ 6429 142
= 17 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6459 6465
imp 6466 89
v n31
+ 6468 163
+ 6323 17
+ 6470 493
= 6469 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 536
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 207 6483
imp 6484 89
imp 488 6485
imp 6486 89
imp 6487 89
imp 3502 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 440
imp 6494 89
imp 6495 89
imp 351 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6441 6504
all 6505
imp 6506 89
imp 6467 6507
imp 6508 89
imp 6509 89
imp 387 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 932 6488
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 440
imp 6524 89
imp 6525 89
imp 351 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 670 6534
all 6535
imp 6536 89
imp 3565 6537
imp 6538 89
imp 6539 89
imp 387 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 119
imp 6518 6549
imp 3475 6550
imp 6455 6551
imp 3425 6552
imp 6422 6553
all 6554
all 6555
all 6556
all 6557
all 6558
all 6559
all 6560
v n32
+ 6562 163
+ 6468 17
+ 6564 493
= 6563 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 536
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 207 6577
imp 6578 89
imp 488 6579
imp 6580 89
imp 6581 89
imp 3502 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 440
imp 6588 89
imp 6589 89
imp 351 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 2771 6598
all 6599
imp 6600 89
imp 3487 6601
imp 6602 89
imp 6603 89
imp 387 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 932 6582
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 440
imp 6618 89
imp 6619 89
imp 351 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 670 6628
all 6629
imp 6630 89
imp 3565 6631
imp 6632 89
imp 6633 89
imp 387 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 119
imp 6612 6643
imp 3475 6644
imp 3452 6645
imp 3425 6646
imp 3422 6647
all 6648
all 6649
all 6650
all 6651
all 6652
all 6653
all 6654
all 6655
v n33
+ 6657 163
= 6658 3506
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 536
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 207 6670
imp 6671 89
imp 488 6672
imp 6673 89
imp 6674 89
imp 3502 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 440
imp 6681 89
imp 6682 89
imp 351 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 2771 6691
all 6692
imp 6693 89
imp 3487 6694
imp 6695 89
imp 6696 89
imp 387 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 932 6675
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 440
imp 6711 89
imp 6712 89
imp 351 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 670 6721
all 6722
imp 6723 89
imp 3565 6724
imp 6725 89
imp 6726 89
imp 387 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 119
imp 6705 6736
imp 3475 6737
imp 3452 6738
imp 3425 6739
imp 3422 6740
all 6741
all 6742
all 6743
all 6744
all 6745
all 6746
all 6747
all 6748
all 6749
spec 3611 867 4045
spec 6750 489 6751
spec 6656 650 6752
spec 6561 491 6753
spec 6415 678 6754
spec 6260 412 6755
spec 6058 405 6756
spec 5807 255 6757
spec 5593 142 6758
spec 5364 17 6759
spec 5168 1 6760
mp 3631 6761 4045
mp 3662 6762 4045
mp 3716 6763 4045
imp 2625 5048
imp 6765 89
imp 6766 89
imp 387 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
= 1208 255
refl 127
law 6777
subst 4150 127 51 4045 6778
spec 53 142 4045
subst 6776 51 127 6779 6780
subst 6775 1333 142 6781 4045
mp 4919 6764 6782
mp 4573 6783 4045
mp 4645 6784 4045
refl 17
law 6786
subst 1093 17 1 6785 6787
subst 119 17 4890 4896 6788
subst 4669 51 5 4889 6789
intro 6790
imp 404 5484
all 6792
imp 6793 89
imp 400 6794
imp 6795 89
imp 6796 89
imp 387 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 466
= 3504 414
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 411 6811
imp 6812 89
imp 6813 440
imp 6814 89
imp 6815 89
imp 351 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 404 6824
all 6825
imp 6826 89
imp 400 6827
imp 6828 89
imp 6829 89
imp 387 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 466
all 6839
spec 469 671 4045
spec 6840 477 6841
spec 6806 127 6842
mp 4522 6843 4045
mp 3121 6791 6844
intro 6845
intro 6846
intro 6847
intro 6848
intro 6849
intro 6850
intro 6851
intro 6852
intro 6853
gen 6854
gen 6855
gen 6856
gen 6857
gen 6858
gen 6859
gen 6860
gen 6861
gen 6862
gen 6863
gen 6864
gen 6865
gen 6866
mp 4667 4668 6867
s 3504
* 6869 5
s 6870
= 254 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 142
= 17 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
= 7 3219
imp 6885 89
all 6886
imp 6887 89
imp 6888 3702
all 6889
imp 6890 89
imp 6884 6891
imp 6892 89
imp 6893 89
imp 387 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
* 3718 491
s 6903
= 7 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 5
= 489 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
= 255 59
imp 6918 89
imp 6917 6919
imp 6920 89
imp 6921 89
imp 6902 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
s 4422
* 6930 5
s 6931
= 388 6932
imp 6933 89
all 6934
imp 6935 89
* 1 6932
+ 6937 127
= 17 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6936 6943
imp 6944 89
= 7 6869
imp 6946 89
all 6947
imp 6948 89
imp 6949 5484
all 6950
imp 6951 89
imp 6945 6952
imp 6953 89
imp 6954 89
imp 387 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
s 3219
* 6964 5
s 6965
= 254 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 142
= 17 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
= 7 3217
imp 6980 89
all 6981
imp 6982 89
imp 6983 4993
all 6984
imp 6985 89
imp 6979 6986
imp 6987 89
imp 6988 89
imp 387 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
* 4422 489
s 6998
= 7 6999
imp 7000 89
all 7001
imp 7002 89
* 1 6999
+ 7004 5
= 867 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7003 7010
imp 7011 89
imp 7012 729
imp 7013 89
imp 7014 89
imp 6997 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 6963 7023
imp 609 3702
all 7025
imp 7026 89
imp 605 7027
imp 7028 89
imp 7029 89
imp 387 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 670 5229
all 7039
imp 7040 89
imp 666 7041
imp 7042 89
imp 7043 89
imp 387 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 3216 729
imp 7053 89
imp 7054 89
imp 7052 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7038 7063
all 7064
= 3219 617
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 615 7070
imp 7071 89
imp 7072 440
imp 7073 89
imp 7074 89
imp 351 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 609 7083
all 7084
imp 7085 89
imp 605 7086
imp 7087 89
imp 7088 89
imp 387 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
= 5276 680
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 677 7102
imp 7103 89
imp 7104 440
imp 7105 89
imp 7106 89
imp 351 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 670 7115
all 7116
imp 7117 89
imp 666 7118
imp 7119 89
imp 7120 89
imp 387 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
= 933 720
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 718 7134
imp 7135 89
imp 7136 729
imp 7137 89
imp 7138 89
imp 7129 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7097 7147
all 7148
all 7149
spec 744 671 4045
spec 7150 477 7151
spec 7065 489 7152
spec 7024 127 7153
mp 4440 7154 4045
= 5 1301
= 17 1333
s 3217
* 7158 5
s 7159
= 254 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 142
= 17 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
= 7 5276
imp 7174 89
all 7175
imp 7176 89
imp 5285 5981
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 440
imp 7183 89
imp 7184 89
imp 351 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7177 7193
all 7194
imp 7195 89
imp 7173 7196
imp 7197 89
imp 7198 89
imp 387 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
* 6964 935
s 7208
= 7 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 5
= 933 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 4543
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 6919
imp 7228 89
imp 7229 89
imp 7207 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
s 6869
* 7238 5
s 7239
= 3717 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 650
= 17 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
= 7 6964
imp 7254 89
all 7255
imp 7256 89
imp 3867 4794
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 440
imp 7263 89
imp 7264 89
imp 351 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7257 7273
all 7274
imp 7275 89
imp 7253 7276
imp 7277 89
imp 7278 89
imp 387 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
s 6964
* 7288 5
s 7289
= 388 7290
imp 7291 89
all 7292
imp 7293 89
* 1 7290
+ 7295 127
= 17 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7294 7301
imp 7302 89
= 7 7158
imp 7304 89
all 7305
imp 7306 89
imp 5086 5738
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 440
imp 7313 89
imp 7314 89
imp 351 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7307 7323
all 7324
imp 7325 89
imp 7303 7326
imp 7327 89
imp 7328 89
imp 387 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
s 5276
* 7338 5
s 7339
= 254 7340
imp 7341 89
all 7342
imp 7343 89
* 1 7340
+ 7345 142
= 17 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 7344 7351
imp 7352 89
= 7 4524
imp 7354 89
all 7355
imp 7356 89
imp 5525 6189
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 440
imp 7363 89
imp 7364 89
imp 351 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7357 7373
all 7374
imp 7375 89
imp 7353 7376
imp 7377 89
imp 7378 89
imp 387 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
* 7158 933
s 7388
= 7 7389
imp 7390 89
all 7391
imp 7392 89
* 1 7389
+ 7394 5
= 2998 7395
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 7393 7400
imp 7401 89
imp 7402 3889
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 729
imp 7408 89
imp 7409 89
imp 7387 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7337 7418
imp 609 7193
all 7420
imp 7421 89
imp 605 7422
imp 7423 89
imp 7424 89
imp 387 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 5719 6343
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 440
imp 7439 89
imp 7440 89
imp 351 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 670 7449
all 7450
imp 7451 89
imp 666 7452
imp 7453 89
imp 7454 89
imp 387 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
* 256 2998
s 7464
= 7 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 5
= 3504 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
imp 7478 4741
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 729
imp 7484 89
imp 7485 89
imp 7463 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7433 7494
all 7495
= 4524 859
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 857 7501
imp 7502 89
imp 7503 6189
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 440
imp 7509 89
imp 7510 89
imp 351 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 609 7519
all 7520
imp 7521 89
imp 605 7522
imp 7523 89
imp 7524 89
imp 387 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
= 3868 925
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 923 7538
imp 7539 89
imp 7540 6488
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 440
imp 7546 89
imp 7547 89
imp 351 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 670 7556
all 7557
imp 7558 89
imp 666 7559
imp 7560 89
imp 7561 89
imp 387 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
= 3219 992
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 990 7575
imp 7576 89
imp 7577 4794
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 729
imp 7583 89
imp 7584 89
imp 7570 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7533 7593
all 7594
all 7595
imp 866 6343
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 440
imp 7602 89
imp 7603 89
imp 351 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 609 7612
all 7613
imp 7614 89
imp 605 7615
imp 7616 89
imp 7617 89
imp 387 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 666 6631
imp 7627 89
imp 7628 89
imp 387 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 999 5738
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 729
imp 7643 89
imp 7644 89
imp 7637 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7626 7653
all 7654
all 7655
all 7656
= 6469 870
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 536
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 207 7669
imp 7670 89
imp 488 7671
imp 7672 89
imp 7673 89
imp 866 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 440
imp 7680 89
imp 7681 89
imp 351 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 609 7690
all 7691
imp 7692 89
imp 605 7693
imp 7694 89
imp 7695 89
imp 387 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
= 6658 937
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 536
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 207 7716
imp 7717 89
imp 488 7718
imp 7719 89
imp 7720 89
imp 932 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 440
imp 7727 89
imp 7728 89
imp 351 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 670 7737
all 7738
imp 7739 89
imp 666 7740
imp 7741 89
imp 7742 89
imp 387 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
= 5962 1002
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 536
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 207 7763
imp 7764 89
imp 488 7765
imp 7766 89
imp 7767 89
imp 999 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 729
imp 7774 89
imp 7775 89
imp 7751 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7704 7784
all 7785
all 7786
all 7787
all 7788
spec 1041 2998 4045
spec 7789 933 7790
spec 7657 491 7791
spec 7596 678 7792
spec 7496 935 7793
spec 7419 127 7794
mp 7287 7795 4045
* 255 142
= 127 7797
* 650 255
= 142 7799
= 255 3778
imp 1386 487
+ 3870 2370
+ 4525 2372
= 7803 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 1651 506
imp 2395 524
imp 2398 527
imp 7814 89
imp 7813 7815
imp 7816 89
imp 1652 7817
imp 7818 89
imp 7812 7819
imp 7820 89
imp 7821 89
imp 7811 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 2369 7827
imp 7828 89
imp 7802 7829
imp 7830 89
imp 4938 2935
imp 7832 89
imp 7833 89
imp 5597 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
* 671 477
= 512 7842
imp 7843 89
all 7844
imp 7845 89
imp 7841 89
imp 7846 7847
imp 7847 7846
imp 7849 89
imp 7848 7850
* 491 678
s 7852
+ 7853 1
= 7854 5621
imp 7855 89
all 7856
imp 7857 89
+ 5626 7852
= 17 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7858 7864
imp 7865 89
imp 5638 4993
all 7867
imp 7868 89
imp 7866 7869
imp 7870 89
imp 7871 89
imp 387 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
= 388 5844
imp 7881 89
all 7882
imp 7883 89
+ 5849 127
= 17 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7884 7890
imp 7891 89
imp 5861 5229
all 7893
imp 7894 89
imp 7892 7895
imp 7896 89
imp 7897 89
imp 387 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
= 2384 5
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 5183 7911
imp 7912 89
imp 7913 89
imp 5811 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 1651 7922
imp 7922 1651
imp 7924 89
imp 7923 7925
imp 7926 89
imp 7906 7927
* 477 412
imp 1342 5444
all 7930
imp 7931 89
imp 1592 7932
imp 7933 89
imp 7934 89
imp 387 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
= 2938 5
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 5383 7948
imp 7949 89
imp 7950 89
imp 1396 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 2933 7959
imp 7959 2933
imp 7961 89
imp 7960 7962
imp 7963 89
imp 7943 7964
all 7965
imp 1342 5664
all 7967
imp 7968 89
imp 1592 7969
imp 7970 89
imp 7971 89
imp 387 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 5612 1652
imp 7981 89
imp 7982 89
imp 1396 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 1183 7991
imp 7991 1183
imp 7993 89
imp 7992 7994
imp 7995 89
imp 7980 7996
all 7997
all 7998
imp 761 7999
= 3870 1600
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 1598 8005
imp 8006 89
imp 8007 440
imp 8008 89
imp 8009 89
imp 351 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 1342 8018
all 8019
imp 8020 89
imp 1592 8021
imp 8022 89
imp 8023 89
imp 387 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
= 3217 1640
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 1638 8037
imp 8038 89
imp 8039 1652
imp 8040 89
imp 8041 89
imp 1396 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 1183 8050
imp 8050 1183
imp 8052 89
imp 8051 8053
imp 8054 89
imp 8032 8055
all 8056
all 8057
imp 761 8058
all 8059
spec 1674 489 4045
spec 8060 491 8061
spec 8000 127 8062
mp 4156 8063 4045
spec 7966 671 8064
spec 7928 7929 8065
mp 7880 8066 4045
mp 7848 4045 4045
intro 8068
intro 8069
mp 7851 8067 8070
intro 8071
dne 8072
* 477 142
* 127 8074
= 8075 7929
spec 7844 8074 4045
* 671 255
* 142 8078
= 8079 1
* 477 1333
* 671 7797
* 671 1
= 8082 8083
= 1 477
refl 412
law 8086
subst 8085 412 1333 4045 8087
refl 8081
law 8089
subst 8084 1333 412 8088 8090
* 142 477
* 127 8092
= 1 8082
= 8082 1
* 127 142
* 477 8096
* 142 255
* 671 8098
= 8099 1
= 8079 512
* 1 671
= 8083 8102
spec 66 477 4045
spec 8103 142 8104
refl 8075
law 8106
subst 8101 8074 8092 8105 8107
* 127 477
* 8109 142
* 142 671
* 8111 1
* 142 8083
= 8112 8113
* 1206 1
* 255 59
= 8115 8116
all 8117
spec 86 127 4045
spec 8118 477 8119
spec 8114 142 8120
* 477 127
* 8122 142
* 671 142
* 8124 255
* 1 255
= 8125 8126
spec 8103 127 8104
refl 8123
law 8129
subst 8127 8122 8109 8128 8130
= 1 8125
* 8124 1
* 671 512
= 8133 8134
* 678 5
* 8136 1
* 678 59
= 8137 8138
all 8139
spec 86 477 4045
spec 8140 127 8141
spec 8135 142 8142
subst 8132 8123 8097 8143 8130
subst 8100 8123 8110 8131 8144
subst 8100 8110 8075 8121 8145
subst 8100 8075 8093 8108 8146
= 1208 8126
spec 66 142 4045
spec 8148 127 8149
subst 8084 1333 8096 8150 8090
subst 8095 8097 8093 8147 8151
subst 8094 8081 8093 8152 8090
subst 8080 8093 8081 8153 8108
subst 8080 8081 7929 8091 8154
mp 8076 8077 8155
intro 8156
mp 7846 8073 8157
* 412 405
= 650 8159
= 405 7929
= 1 255
= 3717 4925
imp 8163 89
all 8164
imp 8165 89
+ 4930 650
= 933 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8166 8172
imp 8173 89
= 489 208
imp 8175 89
all 8176
= 583 489
imp 8178 89
all 8179
imp 8180 89
spec 588 491 4045
= 583 183
imp 8183 89
all 8184
imp 8185 89
= 583 276
imp 8187 89
all 8188
imp 8189 89
imp 3361 587
imp 8190 8191
imp 123 587
imp 1121 8193
all 8194
spec 140 51 4045
spec 8195 6 8196
spec 8192 491 8197
= 2 17
imp 8199 89
all 8200
imp 8201 89
imp 112 1061
spec 190 0 4045
spec 8203 5 8204
spec 112 5 4045
mp 8202 8205 8206
mp 8186 8198 8207
mp 5597 8208 4045
mp 8181 8182 8209
= 412 7842
imp 280 5613
all 8212
all 8213
* 935 867
s 8215
+ 8216 1
* 424 5
s 8218
= 8217 8219
imp 8220 89
all 8221
imp 8222 89
* 1 8219
+ 8224 8215
= 17 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8223 8230
imp 8231 89
= 7 253
imp 8233 89
all 8234
imp 8235 89
imp 8236 5664
all 8237
imp 8238 89
imp 8232 8239
imp 8240 89
imp 8241 89
imp 387 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
+ 2691 1
= 8251 8219
imp 8252 89
all 8253
imp 8254 89
+ 8224 678
= 17 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8255 8261
imp 8262 89
imp 5719 6582
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 440
imp 8269 89
imp 8270 89
imp 351 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8236 8279
all 8280
imp 8281 89
imp 8263 8282
imp 8283 89
imp 8284 89
imp 387 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
* 183 5276
s 8294
= 7 8295
imp 8296 89
all 8297
imp 8298 89
* 1 8295
+ 8300 5
= 4524 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8299 8306
imp 8307 89
imp 363 8308
imp 3159 8309
imp 2099 8310
all 8311
all 8312
all 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
= 388 477
imp 8320 89
all 8321
imp 8322 89
imp 8323 1387
+ 477 1
= 8325 127
imp 8326 89
all 8327
imp 8328 89
imp 8329 2080
imp 8330 89
imp 8324 8331
imp 8332 89
* 183 4524
s 8334
= 7 8335
imp 8336 89
all 8337
imp 8338 89
* 1 8335
+ 8340 5
= 3870 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8339 8346
imp 8347 89
imp 363 8348
imp 8333 8349
imp 2099 8350
all 8351
all 8352
all 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
* 183 3870
s 8361
= 7 8362
imp 8363 89
all 8364
imp 8365 89
* 1 8362
+ 8367 5
= 3868 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8366 8373
imp 8374 89
imp 363 8375
imp 2104 8376
imp 2099 8377
all 8378
all 8379
all 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
all 8387
= 4259 1951
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 1949 8393
imp 8394 89
imp 363 8395
imp 2104 8396
imp 2099 8397
all 8398
all 8399
all 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
all 8407
all 8408
spec 2119 933 4045
spec 8409 935 8410
spec 8388 17 8411
spec 8360 1 8412
* 678 671
= 477 8414
= 671 7852
imp 670 451
all 8417
imp 8418 89
imp 3565 8419
imp 8420 89
imp 8421 89
imp 387 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
= 671 617
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 615 8437
imp 8438 89
imp 8439 440
imp 8440 89
imp 8441 89
imp 351 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 1342 8450
all 8451
imp 8452 89
imp 1592 8453
imp 8454 89
imp 8455 89
imp 387 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
all 8467
spec 2257 5 4045
spec 8468 1 8469
spec 2255 17 8470
* 489 491
= 678 8472
* 3663 5
s 8474
= 388 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 127
= 17 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
= 7 412
imp 8489 89
all 8490
imp 8491 89
v n36
+ 8493 163
v n35
+ 8495 17
+ 8496 493
= 8494 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 536
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 207 8509
imp 8510 89
imp 488 8511
imp 8512 89
imp 8513 89
imp 866 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 440
imp 8520 89
imp 8521 89
imp 351 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8492 8530
all 8531
imp 8532 89
imp 8488 8533
imp 8534 89
imp 8535 89
imp 387 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
v n37
+ 8547 163
+ 8493 17
+ 8549 493
= 8548 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 536
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 207 8562
imp 8563 89
imp 488 8564
imp 8565 89
imp 8566 89
imp 2438 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 440
imp 8573 89
imp 8574 89
imp 351 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 1342 8583
all 8584
imp 8585 89
imp 1592 8586
imp 8587 89
imp 8588 89
imp 387 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
= 491 859
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 857 8605
imp 8606 89
v n38
+ 8608 163
+ 8547 17
+ 8610 493
= 8609 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 536
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 207 8623
imp 8624 89
imp 488 8625
imp 8626 89
imp 8627 89
imp 8607 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 440
imp 8634 89
imp 8635 89
imp 351 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 1342 8644
all 8645
imp 8646 89
imp 1592 8647
imp 8648 89
imp 8649 89
imp 387 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
all 8661
v n39
+ 8663 163
+ 8608 17
+ 8665 493
= 8664 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 536
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 207 8678
imp 8679 89
imp 488 8680
imp 8681 89
imp 8682 89
imp 866 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 440
imp 8689 89
imp 8690 89
imp 351 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 1342 8699
all 8700
imp 8701 89
imp 1592 8702
imp 8703 89
imp 8704 89
imp 387 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
all 8716
all 8717
v n40
+ 8719 163
= 8720 870
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 536
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 207 8732
imp 8733 89
imp 488 8734
imp 8735 89
imp 8736 89
imp 866 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 440
imp 8743 89
imp 8744 89
imp 351 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 1342 8753
all 8754
imp 8755 89
imp 1592 8756
imp 8757 89
imp 8758 89
imp 387 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
all 8770
all 8771
all 8772
spec 2557 4774 4045
spec 8773 4259 8774
spec 8718 17 8775
spec 8662 5 8776
spec 8600 127 8777
* 867 489
= 491 8779
* 933 935
* 671 5
= 8781 8782
* 933 678
= 8784 5
= 491 2938
= 1 8215
= 1 489
refl 491
law 8789
subst 8788 491 2938 4045 8790
* 477 5
* 935 1
= 8792 8793
= 1 867
refl 489
law 8796
subst 8795 489 7929 4045 8797
* 477 1
* 935 7842
= 8799 8800
* 867 477
+ 2708 1
s 5961
* 8804 5
s 8805
= 8803 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 491
= 17 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
= 7 6169
imp 8820 89
all 8821
imp 8822 89
* 253 5961
s 8824
= 7 8825
imp 8826 89
all 8827
imp 8828 89
* 1 8825
+ 8830 5
= 6169 8831
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8829 8836
imp 8837 89
imp 8838 8514
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 440
imp 8844 89
imp 8845 89
imp 351 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8823 8854
all 8855
imp 8856 89
imp 8819 8857
imp 8858 89
imp 8859 89
imp 387 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
+ 4422 1
= 8869 7340
imp 8870 89
all 8871
imp 8872 89
+ 7345 2998
= 17 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8873 8879
imp 8880 89
* 253 6323
s 8882
= 7 8883
imp 8884 89
all 8885
imp 8886 89
* 1 8883
+ 8888 5
= 6468 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8887 8894
imp 8895 89
imp 8896 8514
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 440
imp 8902 89
imp 8903 89
imp 351 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 7357 8912
all 8913
imp 8914 89
imp 8881 8915
imp 8916 89
imp 8917 89
imp 387 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
* 3219 867
s 8927
+ 8928 1
= 8929 8475
imp 8930 89
all 8931
imp 8932 89
+ 8480 8927
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 8492 635
all 8942
imp 8943 89
imp 8941 8944
imp 8945 89
imp 8946 89
imp 387 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
+ 5842 1
= 8956 8806
imp 8957 89
all 8958
imp 8959 89
+ 8811 867
= 17 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8960 8966
imp 8967 89
* 276 4828
s 8969
= 7 8970
imp 8971 89
all 8972
imp 8973 89
* 1 8970
+ 8975 5
= 5961 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 8974 8981
imp 8982 89
imp 8983 440
imp 8984 89
imp 8985 89
imp 351 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8823 8994
all 8995
imp 8996 89
imp 8968 8997
imp 8998 89
imp 8999 89
imp 387 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
+ 6964 1
= 9009 7340
imp 9010 89
all 9011
imp 9012 89
+ 7345 3219
= 17 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9013 9019
imp 9020 89
* 276 6169
s 9022
= 7 9023
imp 9024 89
all 9025
imp 9026 89
* 1 9023
+ 9028 5
= 6323 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9027 9034
imp 9035 89
imp 9036 440
imp 9037 89
imp 9038 89
imp 351 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 7357 9047
all 9048
imp 9049 89
imp 9021 9050
imp 9051 89
imp 9052 89
imp 387 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
= 184 405
imp 9062 89
all 9063
imp 9064 89
imp 9065 3387
all 9066
all 9067
= 184 5961
imp 9069 89
all 9070
imp 9071 89
* 183 3868
s 9073
= 7 9074
imp 9075 89
all 9076
imp 9077 89
* 1 9074
+ 9079 5
= 4259 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9078 9085
imp 9086 89
imp 9087 761
imp 9072 9088
all 9089
all 9090
= 184 5276
imp 9092 89
all 9093
imp 9094 89
* 183 4774
s 9096
= 7 9097
imp 9098 89
all 9099
imp 9100 89
* 1 9097
+ 9102 5
= 4828 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9101 9108
imp 9109 89
imp 9110 761
imp 9095 9111
all 9112
all 9113
= 184 4524
imp 9115 89
all 9116
imp 9117 89
* 183 4828
s 9119
= 7 9120
imp 9121 89
all 9122
imp 9123 89
* 1 9120
+ 9125 5
= 5961 9126
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
imp 9124 9131
imp 9132 89
imp 9133 761
imp 9118 9134
all 9135
all 9136
= 184 6169
imp 9138 89
all 9139
imp 9140 89
* 183 4259
s 9142
= 7 9143
imp 9144 89
all 9145
imp 9146 89
* 1 9143
+ 9148 5
= 4774 9149
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
imp 9147 9154
imp 9155 89
imp 9156 761
imp 9141 9157
all 9158
all 9159
imp 1647 761
imp 3658 9161
all 9162
all 9163
+ 7158 1
s 4524
* 9166 5
s 9167
= 9165 9168
imp 9169 89
all 9170
imp 9171 89
* 1 9168
+ 9173 3217
= 17 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9172 9179
imp 9180 89
= 7 3870
imp 9182 89
all 9183
imp 9184 89
* 276 6323
s 9186
= 7 9187
imp 9188 89
all 9189
imp 9190 89
* 1 9187
+ 9192 5
= 6468 9193
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9191 9198
imp 9199 89
imp 9200 440
imp 9201 89
imp 9202 89
imp 351 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9185 9211
all 9212
imp 9213 89
imp 9181 9214
imp 9215 89
imp 9216 89
imp 387 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
+ 6082 1
s 6169
* 9227 5
s 9228
= 9226 9229
imp 9230 89
all 9231
imp 9232 89
* 1 9229
+ 9234 935
= 17 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9233 9240
imp 9241 89
= 7 6323
imp 9243 89
all 9244
imp 9245 89
* 276 5961
s 9247
= 7 9248
imp 9249 89
all 9250
imp 9251 89
* 1 9248
+ 9253 5
= 6169 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9252 9259
imp 9260 89
imp 9261 440
imp 9262 89
imp 9263 89
imp 351 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9246 9272
all 9273
imp 9274 89
imp 9242 9275
imp 9276 89
imp 9277 89
imp 387 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
* 3217 935
s 9287
+ 9288 1
= 9289 3783
imp 9290 89
all 9291
imp 9292 89
+ 3788 9287
= 17 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9293 9299
imp 9300 89
imp 3800 1618
all 9302
imp 9303 89
imp 9301 9304
imp 9305 89
imp 9306 89
imp 387 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
+ 6869 1
= 9316 9168
imp 9317 89
all 9318
imp 9319 89
+ 9173 3504
= 17 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9320 9326
imp 9327 89
* 253 6468
s 9329
= 7 9330
imp 9331 89
all 9332
imp 9333 89
* 1 9330
+ 9335 5
= 6562 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9334 9341
imp 9342 89
imp 9343 8567
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 440
imp 9349 89
imp 9350 89
imp 351 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9185 9359
all 9360
imp 9361 89
imp 9328 9362
imp 9363 89
imp 9364 89
imp 387 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
+ 3197 1
= 9374 9229
imp 9375 89
all 9376
imp 9377 89
+ 9234 489
= 17 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9378 9384
imp 9385 89
* 253 6169
s 9387
= 7 9388
imp 9389 89
all 9390
imp 9391 89
* 1 9388
+ 9393 5
= 6323 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9392 9399
imp 9400 89
imp 9401 8567
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 440
imp 9407 89
imp 9408 89
imp 351 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9246 9417
all 9418
imp 9419 89
imp 9386 9420
imp 9421 89
imp 9422 89
imp 387 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 3800 8583
all 9432
imp 9433 89
imp 3988 9434
imp 9435 89
imp 9436 89
imp 387 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
* 935 671
= 1 9446
imp 9445 9447
imp 9431 9448
imp 9373 9449
imp 9315 9450
imp 9286 9451
imp 9225 9452
imp 9164 9453
imp 9160 9454
imp 9137 9455
= 184 3870
imp 9457 89
all 9458
imp 9459 89
* 183 5961
s 9461
= 7 9462
imp 9463 89
all 9464
imp 9465 89
* 1 9462
+ 9467 5
= 6169 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9466 9473
imp 9474 89
imp 9475 761
imp 9460 9476
all 9477
all 9478
= 184 6323
imp 9480 89
all 9481
imp 9482 89
imp 9483 9111
all 9484
all 9485
imp 2562 3377
all 9487
all 9488
+ 7338 1
s 3870
* 9491 5
s 9492
= 9490 9493
imp 9494 89
all 9495
imp 9496 89
* 1 9493
+ 9498 5276
= 17 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 9497 9504
imp 9505 89
= 7 3868
imp 9507 89
all 9508
imp 9509 89
* 276 6468
s 9511
= 7 9512
imp 9513 89
all 9514
imp 9515 89
* 1 9512
+ 9517 5
= 6562 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9516 9523
imp 9524 89
imp 9525 440
imp 9526 89
imp 9527 89
imp 351 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9510 9536
all 9537
imp 9538 89
imp 9506 9539
imp 9540 89
imp 9541 89
imp 387 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
+ 3718 1
s 6323
* 9552 5
s 9553
= 9551 9554
imp 9555 89
all 9556
imp 9557 89
* 1 9554
+ 9559 933
= 17 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9558 9565
imp 9566 89
= 7 6468
imp 9568 89
all 9569
imp 9570 89
imp 9571 9047
all 9572
imp 9573 89
imp 9567 9574
imp 9575 89
imp 9576 89
imp 387 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
* 5276 933
s 9586
+ 9587 1
= 9588 2582
imp 9589 89
all 9590
imp 9591 89
+ 2587 9586
= 17 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
imp 9600 2602
imp 9601 89
imp 9602 89
imp 387 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
= 9009 9493
imp 9612 89
all 9613
imp 9614 89
+ 9498 3219
= 17 9616
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 9615 9621
imp 9622 89
* 253 6562
s 9624
= 7 9625
imp 9626 89
all 9627
imp 9628 89
* 1 9625
+ 9630 5
= 6657 9631
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 9629 9636
imp 9637 89
imp 9638 8628
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 440
imp 9644 89
imp 9645 89
imp 351 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9510 9654
all 9655
imp 9656 89
imp 9623 9657
imp 9658 89
imp 9659 89
imp 387 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
= 254 9554
imp 9669 89
all 9670
imp 9671 89
+ 9559 142
= 17 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
imp 8896 8628
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 440
imp 9686 89
imp 9687 89
imp 351 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9571 9696
all 9697
imp 9698 89
imp 9680 9699
imp 9700 89
imp 9701 89
imp 387 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 932 8628
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 440
imp 9716 89
imp 9717 89
imp 351 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 2599 9726
all 9727
imp 9728 89
imp 2625 9729
imp 9730 89
imp 9731 89
imp 387 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
* 933 5
= 1 9741
imp 9740 9742
imp 9710 9743
imp 9668 9744
imp 9611 9745
imp 9585 9746
imp 9550 9747
imp 9489 9748
imp 9486 9749
imp 9479 9750
all 9751
= 184 3868
imp 9753 89
all 9754
imp 9755 89
* 183 6169
s 9757
= 7 9758
imp 9759 89
all 9760
imp 9761 89
* 1 9758
+ 9763 5
= 6323 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9762 9769
imp 9770 89
imp 9771 761
imp 9756 9772
all 9773
all 9774
= 184 6468
imp 9776 89
all 9777
imp 9778 89
imp 9779 9134
all 9780
all 9781
imp 1958 761
imp 4923 9783
all 9784
all 9785
+ 9166 1
s 3868
* 9788 5
s 9789
= 9787 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 4524
= 17 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
= 7 4259
imp 9804 89
all 9805
imp 9806 89
* 276 6562
s 9808
= 7 9809
imp 9810 89
all 9811
imp 9812 89
* 1 9809
+ 9814 5
= 6657 9815
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9813 9820
imp 9821 89
imp 9822 440
imp 9823 89
imp 9824 89
imp 351 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9807 9833
all 9834
imp 9835 89
imp 9803 9836
imp 9837 89
imp 9838 89
imp 387 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
s 6468
* 9848 5
s 9849
= 8869 9850
imp 9851 89
all 9852
imp 9853 89
* 1 9850
+ 9855 2998
= 17 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9854 9861
imp 9862 89
= 7 6562
imp 9864 89
all 9865
imp 9866 89
imp 9867 9211
all 9868
imp 9869 89
imp 9863 9870
imp 9871 89
imp 9872 89
imp 387 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
* 4524 2998
s 9882
+ 9883 1
= 9884 4950
imp 9885 89
all 9886
imp 9887 89
+ 4955 9882
= 17 9889
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 9888 9894
imp 9895 89
* 276 678
s 9897
= 7 9898
imp 9899 89
all 9900
imp 9901 89
* 1 9898
+ 9903 5
= 491 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
imp 9902 9909
imp 9910 89
imp 9911 440
imp 9912 89
imp 9913 89
imp 351 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 4967 9922
all 9923
imp 9924 89
imp 9896 9925
imp 9926 89
imp 9927 89
imp 387 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
= 3426 9790
imp 9937 89
all 9938
imp 9939 89
+ 9795 255
= 17 9941
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 9940 9946
imp 9947 89
* 253 6657
s 9949
= 7 9950
imp 9951 89
all 9952
imp 9953 89
v n34
* 1 9950
+ 9956 5
= 9955 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9954 9962
imp 9963 89
imp 9964 8683
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 440
imp 9970 89
imp 9971 89
imp 351 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9807 9980
all 9981
imp 9982 89
imp 9948 9983
imp 9984 89
imp 9985 89
imp 387 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
= 254 9850
imp 9995 89
all 9996
imp 9997 89
+ 9855 142
= 17 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 9998 10004
imp 10005 89
imp 9343 8683
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 440
imp 10012 89
imp 10013 89
imp 351 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 9867 10022
all 10023
imp 10024 89
imp 10006 10025
imp 10026 89
imp 10027 89
imp 387 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 3302 8683
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 440
imp 10042 89
imp 10043 89
imp 351 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 4967 10052
all 10053
imp 10054 89
imp 5327 10055
imp 10056 89
imp 10057 89
imp 387 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 4019
imp 10036 10067
imp 9994 10068
imp 9936 10069
imp 9881 10070
imp 9847 10071
imp 9786 10072
imp 9782 10073
imp 9775 10074
all 10075
all 10076
= 184 4259
imp 10078 89
all 10079
imp 10080 89
* 183 6323
s 10082
= 7 10083
imp 10084 89
all 10085
imp 10086 89
* 1 10083
+ 10088 5
= 6468 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10087 10094
imp 10095 89
imp 10096 761
imp 10081 10097
all 10098
all 10099
= 184 6562
imp 10101 89
all 10102
imp 10103 89
imp 10104 9476
all 10105
all 10106
+ 9491 1
s 4259
* 10109 5
s 10110
= 10108 10111
imp 10112 89
all 10113
imp 10114 89
* 1 10111
+ 10116 3870
= 17 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10115 10122
imp 10123 89
= 7 4774
imp 10125 89
all 10126
imp 10127 89
* 276 6657
s 10129
= 7 10130
imp 10131 89
all 10132
imp 10133 89
* 1 10130
+ 10135 5
= 9955 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10134 10141
imp 10142 89
imp 10143 440
imp 10144 89
imp 10145 89
imp 351 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10128 10154
all 10155
imp 10156 89
imp 10124 10157
imp 10158 89
imp 10159 89
imp 387 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
s 6562
* 10169 5
s 10170
= 3717 10171
imp 10172 89
all 10173
imp 10174 89
* 1 10171
+ 10176 650
= 17 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10175 10182
imp 10183 89
= 7 6657
imp 10185 89
all 10186
imp 10187 89
imp 10188 9536
all 10189
imp 10190 89
imp 10184 10191
imp 10192 89
imp 10193 89
imp 387 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
* 3870 650
s 10203
+ 10204 1
= 10205 2754
imp 10206 89
all 10207
imp 10208 89
+ 2759 10203
= 17 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10209 10215
imp 10216 89
imp 10217 3441
imp 10218 89
imp 10219 89
imp 387 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
= 3426 10111
imp 10229 89
all 10230
imp 10231 89
+ 10116 255
= 17 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10232 10238
imp 10239 89
* 253 9955
s 10241
= 7 10242
imp 10243 89
all 10244
imp 10245 89
* 1 10242
+ 10247 5
= 8495 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 10246 10253
imp 10254 89
+ 8663 17
+ 10256 493
= 8720 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 536
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 207 10269
imp 10270 89
imp 488 10271
imp 10272 89
imp 10273 89
imp 10255 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 440
imp 10280 89
imp 10281 89
imp 351 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10128 10290
all 10291
imp 10292 89
imp 10240 10293
imp 10294 89
imp 10295 89
imp 387 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
= 254 10171
imp 10305 89
all 10306
imp 10307 89
+ 10176 142
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 9638 10274
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 440
imp 10322 89
imp 10323 89
imp 351 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10188 10332
all 10333
imp 10334 89
imp 10316 10335
imp 10336 89
imp 10337 89
imp 387 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 3502 10274
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 440
imp 10352 89
imp 10353 89
imp 351 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 2771 10362
all 10363
imp 10364 89
imp 2767 10365
imp 10366 89
imp 10367 89
imp 387 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 4019
imp 10346 10377
imp 10304 10378
imp 10228 10379
imp 10202 10380
imp 10168 10381
imp 3422 10382
imp 10107 10383
imp 10100 10384
all 10385
all 10386
all 10387
= 184 4774
imp 10389 89
all 10390
imp 10391 89
* 183 6468
s 10393
= 7 10394
imp 10395 89
all 10396
imp 10397 89
* 1 10394
+ 10399 5
= 6562 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10398 10405
imp 10406 89
imp 10407 761
imp 10392 10408
all 10409
all 10410
= 184 6657
imp 10412 89
all 10413
imp 10414 89
imp 10415 9772
all 10416
all 10417
imp 5368 3659
all 10419
all 10420
s 4774
* 10422 5
s 10423
= 3664 10424
imp 10425 89
all 10426
imp 10427 89
* 1 10424
+ 10429 405
= 17 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10428 10435
imp 10436 89
= 7 4828
imp 10438 89
all 10439
imp 10440 89
* 276 9955
s 10442
= 7 10443
imp 10444 89
all 10445
imp 10446 89
* 1 10443
+ 10448 5
= 8495 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10447 10454
imp 10455 89
imp 10456 440
imp 10457 89
imp 10458 89
imp 351 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10441 10467
all 10468
imp 10469 89
imp 10437 10470
imp 10471 89
imp 10472 89
imp 387 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
s 6657
* 10482 5
s 10483
= 3717 10484
imp 10485 89
all 10486
imp 10487 89
* 1 10484
+ 10489 650
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10488 10495
imp 10496 89
= 7 9955
imp 10498 89
all 10499
imp 10500 89
imp 10501 9833
all 10502
imp 10503 89
imp 10497 10504
imp 10505 89
imp 10506 89
imp 387 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
= 3780 3270
imp 10516 89
all 10517
imp 10518 89
+ 3275 3778
= 17 10520
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 10519 10525
imp 10526 89
imp 3287 3826
all 10528
imp 10529 89
imp 10527 10530
imp 10531 89
imp 10532 89
imp 387 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
= 3426 10424
imp 10542 89
all 10543
imp 10544 89
+ 10429 255
= 17 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10545 10551
imp 10552 89
* 253 8495
s 10554
= 7 10555
imp 10556 89
all 10557
imp 10558 89
* 1 10555
+ 10560 5
= 8493 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10559 10566
imp 10567 89
v n41
+ 10569 163
+ 8719 17
+ 10571 493
= 10570 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 536
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 207 10584
imp 10585 89
imp 488 10586
imp 10587 89
imp 10588 89
imp 10568 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 440
imp 10595 89
imp 10596 89
imp 351 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10441 10605
all 10606
imp 10607 89
imp 10553 10608
imp 10609 89
imp 10610 89
imp 387 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
= 254 10484
imp 10620 89
all 10621
imp 10622 89
+ 10489 142
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
imp 9964 10589
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 440
imp 10637 89
imp 10638 89
imp 351 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10501 10647
all 10648
imp 10649 89
imp 10631 10650
imp 10651 89
imp 10652 89
imp 387 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 3216 10589
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 440
imp 10667 89
imp 10668 89
imp 351 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 3287 10677
all 10678
imp 10679 89
imp 3283 10680
imp 10681 89
imp 10682 89
imp 387 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 4019
imp 10661 10692
imp 10619 10693
imp 10541 10694
imp 10515 10695
imp 10481 10696
imp 10421 10697
imp 10418 10698
imp 10411 10699
all 10700
all 10701
all 10702
all 10703
= 184 4828
imp 10705 89
all 10706
imp 10707 89
* 183 6562
s 10709
= 7 10710
imp 10711 89
all 10712
imp 10713 89
* 1 10710
+ 10715 5
= 6657 10716
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 10714 10721
imp 10722 89
imp 10723 761
imp 10708 10724
all 10725
all 10726
= 184 9955
imp 10728 89
all 10729
imp 10730 89
imp 10731 10097
all 10732
all 10733
imp 3658 4943
all 10735
all 10736
s 4828
* 10738 5
s 10739
= 3664 10740
imp 10741 89
all 10742
imp 10743 89
* 1 10740
+ 10745 405
= 17 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10744 10751
imp 10752 89
= 7 5961
imp 10754 89
all 10755
imp 10756 89
* 276 8495
s 10758
= 7 10759
imp 10760 89
all 10761
imp 10762 89
* 1 10759
+ 10764 5
= 8493 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10763 10770
imp 10771 89
imp 10772 440
imp 10773 89
imp 10774 89
imp 351 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10757 10783
all 10784
imp 10785 89
imp 10753 10786
imp 10787 89
imp 10788 89
imp 387 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
s 9955
* 10798 5
s 10799
= 3717 10800
imp 10801 89
all 10802
imp 10803 89
* 1 10800
+ 10805 650
= 17 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10804 10811
imp 10812 89
= 7 8495
imp 10814 89
all 10815
imp 10816 89
imp 10817 10154
all 10818
imp 10819 89
imp 10813 10820
imp 10821 89
imp 10822 89
imp 387 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 3800 5045
all 10832
imp 10833 89
imp 3796 10834
imp 10835 89
imp 10836 89
imp 387 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
= 3426 10740
imp 10846 89
all 10847
imp 10848 89
+ 10745 255
= 17 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10849 10855
imp 10856 89
* 253 8493
s 10858
= 7 10859
imp 10860 89
all 10861
imp 10862 89
* 1 10859
+ 10864 5
= 8547 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10863 10870
imp 10871 89
v n42
+ 10873 163
+ 10569 17
+ 10875 493
= 10874 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 536
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 207 10888
imp 10889 89
imp 488 10890
imp 10891 89
imp 10892 89
imp 10872 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 440
imp 10899 89
imp 10900 89
imp 351 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10757 10909
all 10910
imp 10911 89
imp 10857 10912
imp 10913 89
imp 10914 89
imp 387 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
= 254 10800
imp 10924 89
all 10925
imp 10926 89
+ 10805 142
= 17 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10927 10933
imp 10934 89
imp 10255 10893
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 440
imp 10941 89
imp 10942 89
imp 351 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10817 10951
all 10952
imp 10953 89
imp 10935 10954
imp 10955 89
imp 10956 89
imp 387 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 5131 10893
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 440
imp 10971 89
imp 10972 89
imp 351 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 3800 10981
all 10982
imp 10983 89
imp 3988 10984
imp 10985 89
imp 10986 89
imp 387 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 4019
imp 10965 10996
imp 10923 10997
imp 10845 10998
imp 10831 10999
imp 10797 11000
imp 10737 11001
imp 10734 11002
imp 10727 11003
all 11004
all 11005
all 11006
all 11007
all 11008
* 183 6657
s 11010
= 7 11011
imp 11012 89
all 11013
imp 11014 89
* 1 11011
+ 11016 5
= 9955 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11015 11022
imp 11023 89
imp 11024 761
imp 2562 11025
all 11026
all 11027
= 184 8495
imp 11029 89
all 11030
imp 11031 89
imp 11032 10408
all 11033
all 11034
imp 3658 3651
all 11036
all 11037
* 276 8493
s 11039
= 7 11040
imp 11041 89
all 11042
imp 11043 89
* 1 11040
+ 11045 5
= 8547 11046
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 11044 11051
imp 11052 89
imp 11053 440
imp 11054 89
imp 11055 89
imp 351 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 2599 11064
all 11065
imp 11066 89
imp 3676 11067
imp 11068 89
imp 11069 89
imp 387 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
s 8495
* 11079 5
s 11080
= 3717 11081
imp 11082 89
all 11083
imp 11084 89
* 1 11081
+ 11086 650
= 17 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
= 7 8493
imp 11095 89
all 11096
imp 11097 89
imp 11098 10467
all 11099
imp 11100 89
imp 11094 11101
imp 11102 89
imp 11103 89
imp 387 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 3800 3763
all 11113
imp 11114 89
imp 3796 11115
imp 11116 89
imp 11117 89
imp 387 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
* 253 8547
s 11127
= 7 11128
imp 11129 89
all 11130
imp 11131 89
* 1 11128
+ 11133 5
= 8608 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 11132 11139
imp 11140 89
v n43
+ 11142 163
+ 10873 17
+ 11144 493
= 11143 11145
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 536
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 207 11157
imp 11158 89
imp 488 11159
imp 11160 89
imp 11161 89
imp 11141 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 440
imp 11168 89
imp 11169 89
imp 351 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 2599 11178
all 11179
imp 11180 89
imp 3852 11181
imp 11182 89
imp 11183 89
imp 387 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
= 254 11081
imp 11193 89
all 11194
imp 11195 89
+ 11086 142
= 17 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11196 11202
imp 11203 89
imp 10568 11162
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 440
imp 11210 89
imp 11211 89
imp 351 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11098 11220
all 11221
imp 11222 89
imp 11204 11223
imp 11224 89
imp 11225 89
imp 387 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 3946 11162
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11239 440
imp 11240 89
imp 11241 89
imp 351 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 3800 11250
all 11251
imp 11252 89
imp 3988 11253
imp 11254 89
imp 11255 89
imp 387 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 4019
imp 11234 11265
imp 11192 11266
imp 11126 11267
imp 11112 11268
imp 11078 11269
imp 11038 11270
imp 11035 11271
imp 11028 11272
all 11273
all 11274
all 11275
all 11276
all 11277
all 11278
* 183 9955
s 11280
= 7 11281
imp 11282 89
all 11283
imp 11284 89
* 1 11281
+ 11286 5
= 8495 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 11285 11292
imp 11293 89
imp 11294 761
imp 2562 11295
all 11296
all 11297
= 184 8493
imp 11299 89
all 11300
imp 11301 89
imp 11302 10724
all 11303
all 11304
= 867 2677
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 2675 11310
imp 11311 89
imp 11312 761
imp 3658 11313
all 11314
all 11315
* 276 8547
s 11317
= 7 11318
imp 11319 89
all 11320
imp 11321 89
* 1 11318
+ 11323 5
= 8608 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 11322 11329
imp 11330 89
imp 11331 440
imp 11332 89
imp 11333 89
imp 351 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 2599 11342
all 11343
imp 11344 89
imp 3676 11345
imp 11346 89
imp 11347 89
imp 387 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
s 8493
* 11357 5
s 11358
= 3717 11359
imp 11360 89
all 11361
imp 11362 89
* 1 11359
+ 11364 650
= 17 11365
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 11363 11370
imp 11371 89
= 7 8547
imp 11373 89
all 11374
imp 11375 89
imp 11376 10783
all 11377
imp 11378 89
imp 11372 11379
imp 11380 89
imp 11381 89
imp 387 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
= 2998 3808
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 3806 11395
imp 11396 89
imp 11397 440
imp 11398 89
imp 11399 89
imp 351 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 3800 11408
all 11409
imp 11410 89
imp 3796 11411
imp 11412 89
imp 11413 89
imp 387 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
* 253 8608
s 11423
= 7 11424
imp 11425 89
all 11426
imp 11427 89
* 1 11424
+ 11429 5
= 8663 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11428 11435
imp 11436 89
v n44
+ 11438 163
+ 11142 17
+ 11440 493
= 11439 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 536
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 207 11453
imp 11454 89
imp 488 11455
imp 11456 89
imp 11457 89
imp 11437 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11463 440
imp 11464 89
imp 11465 89
imp 351 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 2599 11474
all 11475
imp 11476 89
imp 3852 11477
imp 11478 89
imp 11479 89
imp 387 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
= 254 11359
imp 11489 89
all 11490
imp 11491 89
+ 11364 142
= 17 11493
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 11492 11498
imp 11499 89
imp 10872 11458
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 440
imp 11506 89
imp 11507 89
imp 351 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11376 11516
all 11517
imp 11518 89
imp 11500 11519
imp 11520 89
imp 11521 89
imp 387 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
= 3504 3209
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 3207 11535
imp 11536 89
imp 11537 11458
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 440
imp 11543 89
imp 11544 89
imp 351 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 3800 11553
all 11554
imp 11555 89
imp 3988 11556
imp 11557 89
imp 11558 89
imp 387 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 4019
imp 11530 11568
imp 11488 11569
imp 11422 11570
imp 11390 11571
imp 11356 11572
imp 11316 11573
imp 11305 11574
imp 11298 11575
all 11576
all 11577
all 11578
all 11579
all 11580
all 11581
all 11582
* 183 8495
s 11584
= 7 11585
imp 11586 89
all 11587
imp 11588 89
* 1 11585
+ 11590 5
= 8493 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11589 11596
imp 11597 89
imp 11598 761
imp 2562 11599
all 11600
all 11601
= 184 8547
imp 11603 89
all 11604
imp 11605 89
imp 11606 11025
all 11607
all 11608
* 276 8608
s 11610
= 7 11611
imp 11612 89
all 11613
imp 11614 89
* 1 11611
+ 11616 5
= 8663 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11615 11622
imp 11623 89
imp 11624 440
imp 11625 89
imp 11626 89
imp 351 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 2599 11635
all 11636
imp 11637 89
imp 3676 11638
imp 11639 89
imp 11640 89
imp 387 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
s 8547
* 11650 5
s 11651
= 3717 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 650
= 17 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
= 7 8608
imp 11666 89
all 11667
imp 11668 89
imp 11669 11064
all 11670
imp 11671 89
imp 11665 11672
imp 11673 89
imp 11674 89
imp 387 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
* 253 8663
s 11684
= 7 11685
imp 11686 89
all 11687
imp 11688 89
* 1 11685
+ 11690 5
= 8719 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11689 11696
imp 11697 89
v n45
+ 11699 163
+ 11438 17
+ 11701 493
= 11700 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11709 536
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 207 11714
imp 11715 89
imp 488 11716
imp 11717 89
imp 11718 89
imp 11698 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 440
imp 11725 89
imp 11726 89
imp 351 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 2599 11735
all 11736
imp 11737 89
imp 3852 11738
imp 11739 89
imp 11740 89
imp 387 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
= 254 11652
imp 11750 89
all 11751
imp 11752 89
+ 11657 142
= 17 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11753 11759
imp 11760 89
imp 11141 11719
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 440
imp 11767 89
imp 11768 89
imp 351 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11669 11777
all 11778
imp 11779 89
imp 11761 11780
imp 11781 89
imp 11782 89
imp 387 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 3216 11719
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 440
imp 11797 89
imp 11798 89
imp 351 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 3800 11807
all 11808
imp 11809 89
imp 3988 11810
imp 11811 89
imp 11812 89
imp 387 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11821 4019
imp 11791 11822
imp 11749 11823
imp 3840 11824
imp 11683 11825
imp 11649 11826
imp 3662 11827
imp 11609 11828
imp 11602 11829
all 11830
all 11831
all 11832
all 11833
all 11834
all 11835
all 11836
all 11837
* 183 8493
s 11839
= 7 11840
imp 11841 89
all 11842
imp 11843 89
* 1 11840
+ 11845 5
= 8547 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 11844 11851
imp 11852 89
imp 11853 761
imp 2562 11854
all 11855
all 11856
= 184 8608
imp 11858 89
all 11859
imp 11860 89
= 8495 3643
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
imp 3641 11866
imp 11867 89
imp 11868 761
imp 11861 11869
all 11870
all 11871
* 276 8663
s 11873
= 7 11874
imp 11875 89
all 11876
imp 11877 89
* 1 11874
+ 11879 5
= 8719 11880
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 11878 11885
imp 11886 89
imp 11887 440
imp 11888 89
imp 11889 89
imp 351 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 2599 11898
all 11899
imp 11900 89
imp 3676 11901
imp 11902 89
imp 11903 89
imp 387 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
s 8608
* 11913 5
s 11914
= 3717 11915
imp 11916 89
all 11917
imp 11918 89
* 1 11915
+ 11920 650
= 17 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11919 11926
imp 11927 89
= 7 8663
imp 11929 89
all 11930
imp 11931 89
= 8608 3745
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 3743 11937
imp 11938 89
imp 11939 440
imp 11940 89
imp 11941 89
imp 351 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11932 11950
all 11951
imp 11952 89
imp 11928 11953
imp 11954 89
imp 11955 89
imp 387 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
* 253 8719
s 11965
= 7 11966
imp 11967 89
all 11968
imp 11969 89
* 1 11966
+ 11971 5
= 10569 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11970 11977
imp 11978 89
v n46
+ 11980 163
+ 11699 17
+ 11982 493
= 11981 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 536
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 207 11995
imp 11996 89
imp 488 11997
imp 11998 89
imp 11999 89
imp 11979 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 440
imp 12006 89
imp 12007 89
imp 351 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 2599 12016
all 12017
imp 12018 89
imp 3852 12019
imp 12020 89
imp 12021 89
imp 387 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
= 254 11915
imp 12031 89
all 12032
imp 12033 89
+ 11920 142
= 17 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12034 12040
imp 12041 89
= 8663 3939
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 3937 12047
imp 12048 89
imp 12049 12000
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 440
imp 12055 89
imp 12056 89
imp 351 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 11932 12065
all 12066
imp 12067 89
imp 12042 12068
imp 12069 89
imp 12070 89
imp 387 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 3216 12000
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 440
imp 12085 89
imp 12086 89
imp 351 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 3800 12095
all 12096
imp 12097 89
imp 3988 12098
imp 12099 89
imp 12100 89
imp 387 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 4019
imp 12079 12110
imp 12030 12111
imp 3840 12112
imp 11964 12113
imp 11912 12114
imp 3662 12115
imp 11872 12116
imp 11857 12117
all 12118
all 12119
all 12120
all 12121
all 12122
all 12123
all 12124
all 12125
all 12126
* 183 8547
s 12128
= 7 12129
imp 12130 89
all 12131
imp 12132 89
* 1 12129
+ 12134 5
= 8608 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12133 12140
imp 12141 89
imp 12142 761
imp 2562 12143
all 12144
all 12145
= 184 8663
imp 12147 89
all 12148
imp 12149 89
imp 12150 3651
all 12151
all 12152
* 276 8719
s 12154
= 7 12155
imp 12156 89
all 12157
imp 12158 89
* 1 12155
+ 12160 5
= 10569 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 12159 12166
imp 12167 89
imp 12168 440
imp 12169 89
imp 12170 89
imp 351 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 2599 12179
all 12180
imp 12181 89
imp 3676 12182
imp 12183 89
imp 12184 89
imp 387 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
s 8663
* 12194 5
s 12195
= 3717 12196
imp 12197 89
all 12198
imp 12199 89
* 1 12196
+ 12201 650
= 17 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12200 12207
imp 12208 89
= 7 8719
imp 12210 89
all 12211
imp 12212 89
imp 12213 3763
all 12214
imp 12215 89
imp 12209 12216
imp 12217 89
imp 12218 89
imp 387 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
* 253 10569
s 12228
= 7 12229
imp 12230 89
all 12231
imp 12232 89
* 1 12229
+ 12234 5
= 10873 12235
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 12233 12240
imp 12241 89
v n47
+ 12243 163
+ 11980 17
+ 12245 493
= 12244 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 536
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 207 12258
imp 12259 89
imp 488 12260
imp 12261 89
imp 12262 89
imp 12242 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 440
imp 12269 89
imp 12270 89
imp 351 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 2599 12279
all 12280
imp 12281 89
imp 3852 12282
imp 12283 89
imp 12284 89
imp 387 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
= 254 12196
imp 12294 89
all 12295
imp 12296 89
+ 12201 142
= 17 12298
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 12297 12303
imp 12304 89
imp 3946 12263
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 12310 440
imp 12311 89
imp 12312 89
imp 351 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12213 12321
all 12322
imp 12323 89
imp 12305 12324
imp 12325 89
imp 12326 89
imp 387 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 3216 12263
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 440
imp 12341 89
imp 12342 89
imp 351 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 3800 12351
all 12352
imp 12353 89
imp 3988 12354
imp 12355 89
imp 12356 89
imp 387 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 4019
imp 12335 12366
imp 12293 12367
imp 3840 12368
imp 12227 12369
imp 12193 12370
imp 3662 12371
imp 12153 12372
imp 12146 12373
all 12374
all 12375
all 12376
all 12377
all 12378
all 12379
all 12380
all 12381
all 12382
all 12383
= 8663 3620
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 3618 12389
imp 12390 89
imp 12391 761
imp 2562 12392
all 12393
all 12394
= 184 8719
imp 12396 89
all 12397
imp 12398 89
imp 12399 3651
all 12400
all 12401
= 10873 3684
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 3682 12407
imp 12408 89
imp 12409 440
imp 12410 89
imp 12411 89
imp 351 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 2599 12420
all 12421
imp 12422 89
imp 3676 12423
imp 12424 89
imp 12425 89
imp 387 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
s 8719
* 12435 5
s 12436
= 3717 12437
imp 12438 89
all 12439
imp 12440 89
* 1 12437
+ 12442 650
= 17 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12441 12448
imp 12449 89
= 7 10569
imp 12451 89
all 12452
imp 12453 89
imp 12454 3763
all 12455
imp 12456 89
imp 12450 12457
imp 12458 89
imp 12459 89
imp 387 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
= 11142 3860
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 3858 12473
imp 12474 89
v n48
+ 12476 163
+ 12243 17
+ 12478 493
= 12477 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 536
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 207 12491
imp 12492 89
imp 488 12493
imp 12494 89
imp 12495 89
imp 12475 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 440
imp 12502 89
imp 12503 89
imp 351 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 2599 12512
all 12513
imp 12514 89
imp 3852 12515
imp 12516 89
imp 12517 89
imp 387 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
= 254 12437
imp 12527 89
all 12528
imp 12529 89
+ 12442 142
= 17 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 12530 12536
imp 12537 89
imp 3946 12496
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 440
imp 12544 89
imp 12545 89
imp 351 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12454 12554
all 12555
imp 12556 89
imp 12538 12557
imp 12558 89
imp 12559 89
imp 387 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 3216 12496
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12573 440
imp 12574 89
imp 12575 89
imp 351 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 3800 12584
all 12585
imp 12586 89
imp 3988 12587
imp 12588 89
imp 12589 89
imp 387 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12598 4019
imp 12568 12599
imp 12526 12600
imp 3840 12601
imp 12468 12602
imp 12434 12603
imp 3662 12604
imp 12402 12605
imp 12395 12606
all 12607
all 12608
all 12609
all 12610
all 12611
all 12612
all 12613
all 12614
all 12615
all 12616
all 12617
= 184 10569
imp 12619 89
all 12620
imp 12621 89
imp 12622 3651
all 12623
all 12624
s 10569
* 12626 5
s 12627
= 3717 12628
imp 12629 89
all 12630
imp 12631 89
* 1 12628
+ 12633 650
= 17 12634
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 12632 12639
imp 12640 89
= 7 10873
imp 12642 89
all 12643
imp 12644 89
imp 12645 3763
all 12646
imp 12647 89
imp 12641 12648
imp 12649 89
imp 12650 89
imp 387 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
v n49
+ 12660 163
+ 12476 17
+ 12662 493
= 12661 12663
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 536
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 207 12675
imp 12676 89
imp 488 12677
imp 12678 89
imp 12679 89
imp 3867 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 440
imp 12686 89
imp 12687 89
imp 351 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 2599 12696
all 12697
imp 12698 89
imp 3852 12699
imp 12700 89
imp 12701 89
imp 387 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
= 254 12628
imp 12711 89
all 12712
imp 12713 89
+ 12633 142
= 17 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12714 12720
imp 12721 89
imp 3946 12680
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 440
imp 12728 89
imp 12729 89
imp 351 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 12645 12738
all 12739
imp 12740 89
imp 12722 12741
imp 12742 89
imp 12743 89
imp 387 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 3216 12680
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 440
imp 12758 89
imp 12759 89
imp 351 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 3800 12768
all 12769
imp 12770 89
imp 3988 12771
imp 12772 89
imp 12773 89
imp 387 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 4019
imp 12752 12783
imp 12710 12784
imp 3840 12785
imp 12659 12786
imp 3716 12787
imp 3662 12788
imp 12625 12789
imp 3631 12790
all 12791
all 12792
all 12793
all 12794
all 12795
all 12796
all 12797
all 12798
all 12799
all 12800
all 12801
all 12802
spec 12803 3868 4045
spec 12618 3870 12804
spec 12384 4524 12805
spec 12127 5276 12806
spec 11838 127 12807
spec 11583 17 12808
spec 11279 3504 12809
spec 11009 142 12810
spec 10704 933 12811
spec 10388 678 12812
spec 10077 867 12813
spec 9752 477 12814
spec 9456 1 12815
mp 9114 12816 4045
= 184 8804
imp 12818 89
all 12819
imp 12820 89
imp 12821 9088
all 12822
all 12823
imp 280 9157
all 12825
all 12826
imp 794 9157
all 12828
all 12829
imp 12827 12830
= 4828 802
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 800 12836
imp 12837 89
imp 12838 761
imp 280 12839
all 12840
all 12841
imp 794 12839
all 12843
all 12844
imp 12842 12845
all 12846
spec 3356 4524 4045
spec 12847 5276 12848
spec 12831 4259 12849
mp 12824 12850 4045
mp 9091 12817 12851
= 388 671
imp 12853 89
all 12854
imp 12855 89
imp 12856 1387
+ 671 1
= 12858 127
imp 12859 89
all 12860
imp 12861 89
imp 12862 2080
imp 12863 89
imp 12857 12864
imp 12865 89
imp 2135 8375
imp 12866 12867
imp 3149 12868
all 12869
all 12870
all 12871
= 184 3663
imp 12873 89
all 12874
imp 12875 89
imp 8348 761
imp 12876 12877
all 12878
all 12879
= 2015 255
imp 12881 89
all 12882
imp 12883 89
= 8 650
imp 12885 89
all 12886
imp 12887 89
= 184 3781
imp 12889 89
all 12890
imp 12891 89
imp 8375 761
imp 12892 12893
all 12894
all 12895
imp 421 9087
imp 2084 12897
imp 8323 12898
all 12899
all 12900
all 12901
imp 12902 9164
imp 12896 12903
imp 12888 12904
imp 3376 9088
all 12906
all 12907
imp 624 9156
imp 2084 12909
imp 1332 12910
all 12911
all 12912
all 12913
imp 1396 3377
all 12915
all 12916
imp 12914 12917
imp 12908 12918
imp 219 12919
all 12920
imp 3376 9157
all 12922
all 12923
= 671 2128
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 2126 12929
imp 12930 89
imp 12931 9110
imp 2084 12932
imp 1332 12933
all 12934
all 12935
all 12936
= 477 2568
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
imp 2566 12942
imp 12943 89
imp 12944 761
imp 1396 12945
all 12946
all 12947
imp 12937 12948
imp 12924 12949
imp 219 12950
all 12951
all 12952
imp 3376 9111
all 12954
all 12955
imp 2135 9133
imp 2084 12957
imp 1332 12958
all 12959
all 12960
all 12961
imp 12962 3390
imp 12956 12963
imp 219 12964
all 12965
all 12966
all 12967
= 5961 1919
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 1917 12973
imp 12974 89
imp 12975 761
imp 3376 12976
all 12977
all 12978
= 6169 1951
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 1949 12984
imp 12985 89
imp 2135 12986
imp 2084 12987
imp 1332 12988
all 12989
all 12990
all 12991
imp 12992 3390
imp 12979 12993
imp 219 12994
all 12995
all 12996
all 12997
all 12998
spec 3398 3217 4045
spec 12999 3219 13000
spec 12968 127 13001
spec 12953 17 13002
spec 12921 142 13003
spec 12905 650 13004
mp 12884 13005 4045
mp 12880 13006 4045
mp 12872 13007 4045
mp 9068 12852 13008
mp 9061 13009 4045
mp 9008 13010 4045
imp 3988 9304
imp 13012 89
imp 13013 89
imp 387 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
* 2998 491
= 1 13023
refl 8784
law 13025
subst 13024 8784 5 4045 13026
subst 13022 5 8784 13027 4045
mp 8955 13011 13028
mp 8926 13029 4045
mp 8868 13030 4045
mp 8544 13031 4045
refl 1
law 13033
subst 755 1 8802 13032 13034
* 477 9446
= 13036 1
* 477 867
* 412 13038
* 867 7929
= 1 8800
= 8800 1
* 412 477
* 867 13043
* 477 671
* 935 13045
= 13046 1
* 412 8802
= 13036 8799
* 1 935
= 8793 13050
spec 66 867 4045
spec 13051 477 13052
refl 13048
law 13054
subst 13049 8802 13038 13053 13055
* 412 867
* 13057 477
* 477 935
* 13059 1
* 477 8793
= 13060 13061
* 8782 1
* 671 59
= 13063 13064
all 13065
spec 86 412 4045
spec 13066 867 13067
spec 13062 477 13068
* 867 412
* 13070 477
* 935 477
* 13072 671
= 13073 8102
spec 13051 412 13052
refl 13071
law 13076
subst 13074 13070 13057 13075 13077
= 1 13073
* 13072 1
* 935 8799
= 13080 13081
* 9741 1
* 933 59
= 13083 13084
all 13085
spec 86 867 4045
spec 13086 412 13087
spec 13082 477 13088
subst 13079 13071 13044 13089 13077
subst 13047 13071 13058 13078 13090
subst 13047 13058 13048 13069 13091
subst 13047 13048 13039 13056 13092
= 8800 8793
spec 8103 412 8104
refl 13040
law 13096
subst 13094 7929 13043 13095 13097
subst 13042 13044 13039 13093 13098
subst 13041 13040 13039 13099 13097
subst 13037 13039 13040 13100 13056
subst 8801 8802 1 13035 13101
subst 8794 7929 489 8798 13102
subst 8787 2938 491 8791 13103
intro 13104
s 3663
* 13106 5
s 13107
= 9226 13108
imp 13109 89
all 13110
imp 13111 89
* 1 13108
+ 13113 935
= 17 13114
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 13112 13119
imp 13120 89
= 7 3781
imp 13122 89
all 13123
imp 13124 89
* 253 4774
s 13126
= 7 13127
imp 13128 89
all 13129
imp 13130 89
* 1 13127
+ 13132 5
= 4828 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13131 13138
imp 13139 89
imp 13140 8514
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 440
imp 13146 89
imp 13147 89
imp 351 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13125 13156
all 13157
imp 13158 89
imp 13121 13159
imp 13160 89
imp 13161 89
imp 387 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
= 671 0
= 412 0
imp 13171 13172
imp 13171 89
* 489 5
+ 6323 13175
* 489 1
+ 6325 13177
= 13176 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
* 491 1
= 13186 5
imp 13187 89
all 13188
imp 13189 89
= 477 0
imp 13190 13191
imp 13190 89
* 867 5
+ 509 13194
* 867 1
+ 127 13196
= 13195 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
= 477 51
imp 13207 13208
imp 13207 89
= 477 371
imp 13210 13211
imp 13212 89
imp 13209 13213
imp 13214 89
imp 13193 13215
imp 13216 89
imp 13192 13217
imp 13218 89
imp 13219 89
imp 13185 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13174 13225
imp 13226 89
imp 13173 13227
imp 13228 89
* 3663 3217
s 13230
= 8251 13231
imp 13232 89
all 13233
imp 13234 89
* 1 13231
+ 13236 678
= 5276 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13235 13242
imp 13243 89
= 3151 650
imp 13245 89
all 13246
imp 13247 89
* 3781 5276
s 13249
= 8803 13250
imp 13251 89
all 13252
imp 13253 89
* 1 13250
+ 13255 491
= 4524 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13254 13261
imp 13262 89
= 678 0
imp 13264 13191
imp 13264 89
+ 6468 13194
+ 6470 13196
= 13267 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
= 13177 5
imp 13276 89
all 13277
imp 13278 89
imp 13279 13171
imp 13279 89
* 935 5
+ 509 13282
+ 127 8793
= 13283 13284
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
= 671 51
imp 13294 13295
imp 13294 89
= 671 371
imp 13297 13298
imp 13299 89
imp 13296 13300
imp 13301 89
imp 13281 13302
imp 13303 89
imp 13280 13304
imp 13305 89
imp 13306 89
imp 13275 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13266 13312
imp 13313 89
imp 13265 13314
imp 13315 89
= 388 678
imp 13317 89
all 13318
imp 13319 89
imp 13320 1387
+ 678 1
= 13322 127
imp 13323 89
all 13324
imp 13325 89
imp 13326 2080
imp 13327 89
imp 13321 13328
imp 13329 89
imp 13330 12897
imp 8323 13331
all 13332
all 13333
all 13334
s 3781
* 13336 5
s 13337
= 9551 13338
imp 13339 89
all 13340
imp 13341 89
* 1 13338
+ 13343 933
= 17 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13342 13349
imp 13350 89
= 7 2580
imp 13352 89
all 13353
imp 13354 89
* 253 4828
s 13356
= 7 13357
imp 13358 89
all 13359
imp 13360 89
* 1 13357
+ 13362 5
= 5961 13363
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 13361 13368
imp 13369 89
imp 13370 8567
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 440
imp 13376 89
imp 13377 89
imp 351 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13355 13386
all 13387
imp 13388 89
imp 13351 13389
imp 13390 89
imp 13391 89
imp 387 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
= 489 8799
imp 9445 13401
imp 13400 13402
imp 13335 13403
imp 13316 13404
imp 13263 13405
imp 13248 13406
= 8325 405
imp 13408 89
all 13409
imp 13410 89
* 2580 4524
s 13412
= 9374 13413
imp 13414 89
all 13415
imp 13416 89
* 1 13413
+ 13418 489
= 3870 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13417 13424
imp 13425 89
= 491 0
imp 13427 13171
imp 13427 89
+ 6562 13282
+ 6564 8793
= 13430 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
= 13196 5
imp 13439 89
all 13440
imp 13441 89
imp 13442 13264
imp 13442 89
+ 509 9741
* 933 1
+ 127 13446
= 13445 13447
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
= 678 51
imp 13457 13458
imp 13457 89
= 678 371
imp 13460 13461
imp 13462 89
imp 13459 13463
imp 13464 89
imp 13444 13465
imp 13466 89
imp 13443 13467
imp 13468 89
imp 13469 89
imp 13438 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13429 13475
imp 13476 89
imp 13428 13477
imp 13478 89
imp 2669 1387
+ 491 1
= 13481 127
imp 13482 89
all 13483
imp 13484 89
imp 13485 2080
imp 13486 89
imp 13480 13487
imp 13488 89
imp 13489 12909
imp 12856 13490
all 13491
all 13492
all 13493
s 2580
* 13495 5
s 13496
= 254 13497
imp 13498 89
all 13499
imp 13500 89
* 1 13497
+ 13502 142
= 17 13503
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 13501 13508
imp 13509 89
= 7 4948
imp 13511 89
all 13512
imp 13513 89
imp 8838 8628
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 440
imp 13520 89
imp 13521 89
imp 351 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13514 13530
all 13531
imp 13532 89
imp 13510 13533
imp 13534 89
imp 13535 89
imp 387 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
= 5 8083
imp 9740 13545
imp 13544 13546
imp 13494 13547
imp 13479 13548
imp 13426 13549
imp 13411 13550
all 13551
= 12858 412
imp 13553 89
all 13554
imp 13555 89
* 4948 3870
s 13557
= 8956 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 867
= 3868 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
= 489 0
imp 13572 506
imp 13572 89
+ 6657 9741
+ 6562 17
+ 13576 13446
= 13575 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
= 8793 5
imp 13585 89
all 13586
imp 13587 89
imp 13588 1386
imp 13588 89
* 2998 5
+ 509 13591
* 2998 1
+ 127 13593
= 13592 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 3121
imp 13604 89
imp 13606 3123
imp 13607 89
imp 13605 13608
imp 13609 89
imp 13590 13610
imp 13611 89
imp 13589 13612
imp 13613 89
imp 13614 89
imp 13584 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13574 13620
imp 13621 89
imp 13573 13622
imp 13623 89
imp 3145 1387
+ 489 1
= 13626 127
imp 13627 89
all 13628
imp 13629 89
imp 13630 2080
imp 13631 89
imp 13625 13632
imp 13633 89
imp 1607 9110
imp 13634 13635
imp 13320 13636
all 13637
all 13638
all 13639
s 4948
* 13641 5
s 13642
= 254 13643
imp 13644 89
all 13645
imp 13646 89
* 1 13643
+ 13648 142
= 17 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13647 13654
imp 13655 89
= 7 2691
imp 13657 89
all 13658
imp 13659 89
imp 9401 8683
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 440
imp 13666 89
imp 13667 89
imp 351 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13660 13676
all 13677
imp 13678 89
imp 13656 13679
imp 13680 89
imp 13681 89
imp 387 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 10066 2786
imp 13690 13691
imp 13640 13692
imp 13624 13693
imp 13571 13694
imp 13556 13695
all 13696
all 13697
= 13322 477
imp 13699 89
all 13700
imp 13701 89
* 2691 3868
s 13703
= 254 13704
imp 13705 89
all 13706
imp 13707 89
* 1 13704
+ 13709 142
= 4259 13710
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 13708 13715
imp 13716 89
+ 9955 2370
+ 6657 17
+ 13719 2372
= 13718 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 3132
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 2369 13732
imp 13733 89
imp 3110 13734
imp 13735 89
= 388 867
imp 13737 89
all 13738
imp 13739 89
imp 13740 1387
+ 867 1
= 13742 127
imp 13743 89
all 13744
imp 13745 89
imp 13746 2080
imp 13747 89
imp 13741 13748
imp 13749 89
imp 687 9133
imp 13750 13751
imp 2669 13752
all 13753
all 13754
all 13755
imp 8896 10274
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 440
imp 13762 89
imp 13763 89
imp 351 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 2712 13772
all 13773
imp 13774 89
imp 2707 13775
imp 13776 89
imp 13777 89
imp 387 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 10376 2786
imp 13786 13787
imp 13756 13788
imp 13736 13789
imp 13717 13790
imp 13702 13791
all 13792
all 13793
all 13794
* 256 4259
s 13796
= 254 13797
imp 13798 89
all 13799
imp 13800 89
* 1 13797
+ 13802 142
= 4774 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13801 13808
imp 13809 89
+ 8495 2370
+ 9955 17
+ 13812 2372
= 13811 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 3132
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 2369 13825
imp 13826 89
imp 3110 13827
imp 13828 89
imp 9911 9475
imp 3159 13830
imp 3145 13831
all 13832
all 13833
all 13834
imp 9343 10589
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 13840 440
imp 13841 89
imp 13842 89
imp 351 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 3201 13851
all 13852
imp 13853 89
imp 3196 13854
imp 13855 89
imp 13856 89
imp 387 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 10691 2786
imp 13865 13866
imp 13835 13867
imp 13829 13868
imp 13810 13869
imp 3094 13870
all 13871
all 13872
all 13873
all 13874
= 1974 678
imp 13876 89
all 13877
imp 13878 89
* 256 4774
s 13880
= 254 13881
imp 13882 89
all 13883
imp 13884 89
* 1 13881
+ 13886 142
= 4828 13887
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 13885 13892
imp 13893 89
+ 8493 2370
+ 8496 2372
= 13895 13896
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 13903 3132
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 2369 13908
imp 13909 89
imp 3110 13910
imp 13911 89
= 489 1600
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 1598 13917
imp 13918 89
imp 13919 9771
imp 3159 13920
imp 13740 13921
all 13922
all 13923
all 13924
s 3197
* 13926 5
s 13927
= 254 13928
imp 13929 89
all 13930
imp 13931 89
* 1 13928
+ 13933 142
= 17 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13932 13939
imp 13940 89
= 7 5842
imp 13942 89
all 13943
imp 13944 89
imp 9638 10893
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 440
imp 13951 89
imp 13952 89
imp 351 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13945 13961
all 13962
imp 13963 89
imp 13941 13964
imp 13965 89
imp 13966 89
imp 387 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
= 388 5621
imp 13976 89
all 13977
imp 13978 89
+ 5626 127
= 17 13980
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13979 13985
imp 13986 89
= 933 3295
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 3293 13992
imp 13993 89
imp 13994 10893
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 440
imp 14000 89
imp 14001 89
imp 351 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 5638 14010
all 14011
imp 14012 89
imp 13987 14013
imp 14014 89
imp 14015 89
imp 387 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 14024 2786
imp 13975 14025
imp 13925 14026
imp 13912 14027
imp 13894 14028
imp 13879 14029
all 14030
all 14031
all 14032
all 14033
all 14034
= 1974 491
imp 14036 89
all 14037
imp 14038 89
* 256 4828
s 14040
= 254 14041
imp 14042 89
all 14043
imp 14044 89
* 1 14041
+ 14046 142
= 5961 14047
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 14045 14052
imp 14053 89
+ 8547 2370
+ 8549 2372
= 14055 14056
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 14063 3132
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 2369 14068
imp 14069 89
imp 3110 14070
imp 14071 89
= 388 935
imp 14073 89
all 14074
imp 14075 89
imp 1607 10096
imp 3159 14077
imp 14076 14078
all 14079
all 14080
all 14081
s 5842
* 14083 5
s 14084
= 254 14085
imp 14086 89
all 14087
imp 14088 89
* 1 14085
+ 14090 142
= 17 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14089 14096
imp 14097 89
= 7 6082
imp 14099 89
all 14100
imp 14101 89
imp 9964 11162
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 440
imp 14108 89
imp 14109 89
imp 351 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14102 14118
all 14119
imp 14120 89
imp 14098 14121
imp 14122 89
imp 14123 89
imp 387 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 3302 11162
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 440
imp 14138 89
imp 14139 89
imp 351 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 5861 14148
all 14149
imp 14150 89
imp 7892 14151
imp 14152 89
imp 14153 89
imp 387 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 2786
imp 14132 14163
imp 14082 14164
imp 14072 14165
imp 14054 14166
imp 14039 14167
all 14168
all 14169
all 14170
all 14171
all 14172
all 14173
= 1974 489
imp 14175 89
all 14176
imp 14177 89
= 6169 3102
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 3100 14183
imp 14184 89
+ 8608 2370
+ 8610 2372
= 14186 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 3132
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 2369 14199
imp 14200 89
imp 3110 14201
imp 14202 89
= 388 933
imp 14204 89
all 14205
imp 14206 89
= 6562 3167
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 3165 14212
imp 14213 89
imp 1607 14214
imp 3159 14215
imp 14207 14216
all 14217
all 14218
all 14219
s 6082
* 14221 5
s 14222
= 254 14223
imp 14224 89
all 14225
imp 14226 89
* 1 14223
+ 14228 142
= 17 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 14227 14234
imp 14235 89
= 7 3718
imp 14237 89
all 14238
imp 14239 89
= 8495 3209
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 3207 14245
imp 14246 89
imp 14247 11458
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14252 440
imp 14253 89
imp 14254 89
imp 351 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14240 14263
all 14264
imp 14265 89
imp 14236 14266
imp 14267 89
imp 14268 89
imp 387 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
= 388 6084
imp 14278 89
all 14279
imp 14280 89
+ 6089 127
= 17 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14281 14287
imp 14288 89
imp 3302 11458
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 440
imp 14295 89
imp 14296 89
imp 351 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 6101 14305
all 14306
imp 14307 89
imp 14289 14308
imp 14309 89
imp 14310 89
imp 387 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 2786
imp 14277 14320
imp 14220 14321
imp 14203 14322
imp 14185 14323
imp 14178 14324
all 14325
all 14326
all 14327
all 14328
all 14329
all 14330
all 14331
= 1974 867
imp 14333 89
all 14334
imp 14335 89
+ 8663 2370
+ 8665 2372
= 14337 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 3132
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 2369 14350
imp 14351 89
imp 3110 14352
imp 14353 89
= 388 2998
imp 14355 89
all 14356
imp 14357 89
imp 14358 3176
all 14359
all 14360
all 14361
imp 4426 11807
all 14363
imp 14364 89
imp 4452 14365
imp 14366 89
imp 14367 89
imp 387 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
= 388 3720
imp 14377 89
all 14378
imp 14379 89
+ 3725 127
= 17 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14380 14386
imp 14387 89
imp 3302 11719
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 440
imp 14394 89
imp 14395 89
imp 351 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 3737 14404
all 14405
imp 14406 89
imp 14388 14407
imp 14408 89
imp 14409 89
imp 387 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 2786
imp 14376 14419
imp 14362 14420
imp 14354 14421
imp 3109 14422
imp 14336 14423
all 14424
all 14425
all 14426
all 14427
all 14428
all 14429
all 14430
all 14431
+ 8719 2370
+ 10256 2372
= 14433 14434
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 3132
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 2369 14446
imp 14447 89
imp 3110 14448
imp 14449 89
imp 3201 12095
all 14451
imp 14452 89
imp 3196 14453
imp 14454 89
imp 14455 89
imp 387 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 3302 12000
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 440
imp 14470 89
imp 14471 89
imp 351 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 3287 14480
all 14481
imp 14482 89
imp 3283 14483
imp 14484 89
imp 14485 89
imp 387 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14494 2786
imp 14464 14495
imp 3180 14496
imp 14450 14497
imp 3109 14498
imp 3094 14499
all 14500
all 14501
all 14502
all 14503
all 14504
all 14505
all 14506
all 14507
all 14508
+ 10569 2370
= 14510 3112
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 14517 3132
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 2369 14522
imp 14523 89
imp 3110 14524
imp 14525 89
= 12244 3221
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 536
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 207 14538
imp 14539 89
imp 488 14540
imp 14541 89
imp 14542 89
imp 3216 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
imp 14548 440
imp 14549 89
imp 14550 89
imp 351 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 3201 14559
all 14560
imp 14561 89
imp 3196 14562
imp 14563 89
imp 14564 89
imp 387 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 3302 14543
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 440
imp 14579 89
imp 14580 89
imp 351 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 3287 14589
all 14590
imp 14591 89
imp 3283 14592
imp 14593 89
imp 14594 89
imp 387 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 14603 2786
imp 14573 14604
imp 3180 14605
imp 14526 14606
imp 3109 14607
imp 3094 14608
all 14609
all 14610
all 14611
all 14612
all 14613
all 14614
all 14615
all 14616
all 14617
all 14618
spec 3349 4828 4045
spec 14619 4774 14620
spec 14509 142 14621
spec 14432 3217 14622
spec 14332 3219 14623
spec 14174 127 14624
spec 14035 17 14625
spec 13875 650 14626
spec 13795 671 14627
spec 13698 412 14628
spec 13552 491 14629
spec 13407 1 14630
mp 12884 14631 4045
mp 13244 14632 4045
mp 13229 14633 4045
mp 12872 14634 4045
mp 13170 14635 4045
mp 8544 14636 4045
mp 8786 13105 14637
intro 14638
= 678 208
imp 14640 89
all 14641
spec 213 671 4045
= 372 678
imp 14644 89
all 14645
imp 14646 89
= 59 491
imp 14648 89
all 14649
imp 14650 89
= 1 678
imp 754 14652
imp 14651 14653
all 14654
imp 14655 89
imp 14647 14656
imp 14657 89
spec 2801 671 4045
mp 14658 14659 4045
mp 13174 14643 14660
= 13023 17
* 13023 208
= 14663 235
* 3504 489
* 14665 208
* 127 208
= 14666 14667
= 14665 127
imp 14668 14669
* 8927 208
= 14671 236
= 8927 5
imp 14672 14673
all 14674
spec 244 13023 4045
spec 14675 17 14676
spec 14670 1 14677
* 14665 1
= 14679 493
* 14665 491
= 14681 1
* 2998 7852
* 17 678
* 3504 8472
= 14685 1
* 2998 933
* 3504 2998
= 14688 1
* 678 17
* 1 491
= 13186 14691
spec 66 678 4045
spec 14692 17 14693
subst 14689 14690 14684 14694 4045
* 3504 1
= 14685 14696
= 1 2998
refl 933
law 14699
subst 14698 933 7852 4045 14700
refl 14683
law 14702
subst 14697 7852 933 14701 14703
subst 14686 14687 14684 14695 14704
* 491 2998
* 678 14706
= 1 14685
* 678 491
* 2998 14709
* 491 489
* 3504 14711
= 14712 1
* 678 13023
* 491 14665
= 14715 13186
* 1 3504
= 14696 14717
spec 66 2998 4045
spec 14718 491 14719
refl 14714
law 14721
subst 14716 13023 14706 14720 14722
* 678 2998
* 14724 491
* 491 3504
* 14726 1
* 491 14696
= 14727 14728
* 13175 1
* 489 59
= 14730 14731
all 14732
spec 86 678 4045
spec 14733 2998 14734
spec 14729 491 14735
* 2998 678
* 14737 491
* 3504 491
* 14739 489
* 1 489
= 14740 14741
spec 14718 678 14719
refl 14738
law 14744
subst 14742 14737 14724 14743 14745
= 1 14740
* 14739 1
* 3504 13186
= 14748 14749
* 3219 5
* 14751 1
* 3219 59
= 14752 14753
all 14754
spec 86 2998 4045
spec 14755 678 14756
spec 14750 491 14757
subst 14747 14738 14710 14758 14745
subst 14713 14738 14725 14746 14759
subst 14713 14725 14714 14736 14760
subst 14713 14714 14707 14723 14761
= 13177 14741
spec 66 491 4045
spec 14763 678 14764
subst 14697 7852 14709 14765 14703
subst 14686 14710 14707 14762 14766
subst 14708 14683 14707 14767 14703
* 14706 678
* 489 3504
* 14770 491
= 14771 1
* 491 14724
* 489 14726
= 14774 1
* 14709 2998
* 14711 1
* 491 13177
= 14777 14778
spec 14733 491 14734
spec 14779 2998 14780
* 7852 2998
* 8472 3504
= 14783 14717
refl 14782
law 14785
subst 14784 7852 14709 14765 14786
= 1 14783
* 8472 1
* 489 13186
= 14789 14790
* 13194 1
* 867 59
= 14792 14793
all 14794
spec 86 491 4045
spec 14795 678 14796
spec 14791 2998 14797
subst 14788 14782 14773 14798 14786
subst 14775 14782 14776 14787 14799
subst 14775 14776 14707 14781 14800
* 491 14737
* 489 14739
= 14803 13177
refl 14802
law 14805
subst 14804 14737 14724 14743 14806
* 14770 1
* 489 14696
= 14808 14809
spec 14795 2998 14796
spec 14810 678 14811
subst 14772 14802 14773 14807 14812
subst 14772 14773 14707 14801 14813
= 14681 14691
* 13023 678
refl 14816
law 14817
subst 14815 13023 14706 14720 14818
subst 14682 14769 14707 14814 14819
subst 14682 14707 14683 14768 14820
subst 14682 14683 14684 14705 14821
subst 14680 678 208 4045 14822
mp 14664 14678 14823
mp 14662 4045 14824
intro 14825
gen 14826
mp 14642 14661 14827
intro 14828
dne 14829
mp 8785 14639 14830
intro 14831
= 254 8475
imp 14833 89
all 14834
imp 14835 89
+ 8480 142
= 17 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14836 14842
imp 14843 89
imp 14844 8944
imp 14845 89
imp 14846 89
imp 387 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
* 3219 3504
s 14856
+ 14857 1
= 14858 13108
imp 14859 89
all 14860
imp 14861 89
+ 13113 14856
= 17 14863
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 14862 14868
imp 14869 89
* 276 4259
s 14871
= 7 14872
imp 14873 89
all 14874
imp 14875 89
* 1 14872
+ 14877 5
= 4774 14878
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 14876 14883
imp 14884 89
imp 14885 440
imp 14886 89
imp 14887 89
imp 351 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 13125 14896
all 14897
imp 14898 89
imp 14870 14899
imp 14900 89
imp 14901 89
imp 387 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
* 3217 3219
s 14911
+ 14912 1
= 14913 13338
imp 14914 89
all 14915
imp 14916 89
+ 13343 14911
= 17 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14917 14923
imp 14924 89
* 276 4774
s 14926
= 7 14927
imp 14928 89
all 14929
imp 14930 89
* 1 14927
+ 14932 5
= 4828 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
imp 14931 14938
imp 14939 89
imp 14940 440
imp 14941 89
imp 14942 89
imp 351 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 13355 14951
all 14952
imp 14953 89
imp 14925 14954
imp 14955 89
imp 14956 89
imp 387 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
* 678 1
= 14687 14966
imp 13022 14967
imp 14965 14968
imp 13335 14969
imp 13263 14970
imp 13248 14971
imp 13514 8994
all 14973
imp 14974 89
imp 13510 14975
imp 14976 89
imp 14977 89
imp 387 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 2625 2602
imp 14987 89
imp 14988 89
imp 387 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
= 5 13186
imp 14997 14998
imp 14986 14999
imp 13494 15000
imp 13426 15001
imp 13411 15002
all 15003
= 388 13558
imp 15005 89
all 15006
imp 15007 89
+ 13563 127
= 3868 15009
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 15008 15014
imp 15015 89
imp 13660 9272
all 15017
imp 15018 89
imp 13656 15019
imp 15020 89
imp 15021 89
imp 387 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 5327 9925
imp 15031 89
imp 15032 89
imp 387 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 15041 2786
imp 15030 15042
imp 13640 15043
imp 15016 15044
imp 13556 15045
all 15046
all 15047
= 388 6155
imp 15049 89
all 15050
imp 15051 89
+ 6160 127
= 4259 15053
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 15052 15058
imp 15059 89
imp 2104 13751
imp 2669 15061
all 15062
all 15063
all 15064
imp 2712 9047
all 15066
imp 15067 89
imp 2707 15068
imp 15069 89
imp 15070 89
imp 387 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 2767 3441
imp 15080 89
imp 15081 89
imp 387 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 2786
imp 15079 15091
imp 15065 15092
imp 15060 15093
imp 2653 15094
all 15095
all 15096
all 15097
= 143 671
imp 15099 89
all 15100
imp 15101 89
* 253 4259
s 15103
= 388 15104
imp 15105 89
all 15106
imp 15107 89
* 1 15104
+ 15109 127
= 4774 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15108 15115
imp 15116 89
= 491 617
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
imp 615 15122
imp 15123 89
imp 15124 9475
imp 2104 15125
imp 3145 15126
all 15127
all 15128
all 15129
imp 3201 9211
all 15131
imp 15132 89
imp 3196 15133
imp 15134 89
imp 15135 89
imp 387 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
= 867 680
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 677 15149
imp 15150 89
imp 15151 440
imp 15152 89
imp 15153 89
imp 351 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 3287 15162
all 15163
imp 15164 89
imp 3283 15165
imp 15166 89
imp 15167 89
imp 387 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 15176 2786
imp 15144 15177
imp 15130 15178
imp 15117 15179
imp 15102 15180
all 15181
all 15182
all 15183
all 15184
= 143 678
imp 15186 89
all 15187
imp 15188 89
= 388 13127
imp 15190 89
all 15191
imp 15192 89
+ 13132 127
= 4828 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15193 15199
imp 15200 89
imp 624 9771
imp 2104 15202
imp 13740 15203
all 15204
all 15205
all 15206
imp 13945 9536
all 15208
imp 15209 89
imp 13941 15210
imp 15211 89
imp 15212 89
imp 387 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 5638 698
all 15222
imp 15223 89
imp 13987 15224
imp 15225 89
imp 15226 89
imp 387 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 2786
imp 15221 15236
imp 15207 15237
imp 15201 15238
imp 15189 15239
all 15240
all 15241
all 15242
all 15243
all 15244
= 143 491
imp 15246 89
all 15247
imp 15248 89
= 5961 2658
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 2657 15254
imp 15255 89
= 6468 2677
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
imp 2675 15261
imp 15262 89
imp 624 15263
imp 2104 15264
imp 14076 15265
all 15266
all 15267
all 15268
= 6657 2720
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 2718 15274
imp 15275 89
imp 15276 440
imp 15277 89
imp 15278 89
imp 351 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 14102 15287
all 15288
imp 15289 89
imp 14098 15290
imp 15291 89
imp 15292 89
imp 387 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 5861 698
all 15302
imp 15303 89
imp 7892 15304
imp 15305 89
imp 15306 89
imp 387 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
imp 15315 2786
imp 15301 15316
imp 15269 15317
imp 15256 15318
imp 15249 15319
all 15320
all 15321
all 15322
all 15323
all 15324
all 15325
= 143 489
imp 15327 89
all 15328
imp 15329 89
imp 14207 2686
all 15331
all 15332
all 15333
imp 14240 2738
all 15335
imp 15336 89
imp 14236 15337
imp 15338 89
imp 15339 89
imp 387 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 6101 698
all 15349
imp 15350 89
imp 14289 15351
imp 15352 89
imp 15353 89
imp 387 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15362 2786
imp 15348 15363
imp 15334 15364
imp 2665 15365
imp 15330 15366
all 15367
all 15368
all 15369
all 15370
all 15371
all 15372
all 15373
spec 2799 142 4045
spec 15374 3217 15375
spec 15326 3219 15376
spec 15245 127 15377
spec 15185 17 15378
spec 15098 650 15379
spec 15048 671 15380
spec 15004 8781 15381
spec 14972 5 15382
mp 12884 15383 4045
mp 13244 15384 4045
mp 12872 15385 4045
mp 14910 15386 4045
mp 14855 15387 4045
mp 8783 14832 15388
mp 8780 4045 15389
intro 15390
gen 15391
mp 8546 8778 15392
intro 15393
dne 15394
mp 8473 4045 15395
intro 15396
gen 15397
mp 8432 8471 15398
intro 15399
dne 15400
mp 8416 4045 15401
intro 15402
gen 15403
mp 8316 4045 15404
intro 15405
dne 15406
mp 8415 4045 15407
intro 15408
gen 15409
mp 8319 8413 15410
intro 15411
dne 15412
intro 15413
= 8803 815
imp 15415 89
all 15416
imp 15417 89
+ 820 491
= 17 15419
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 15418 15424
imp 15425 89
+ 13576 493
= 6658 15427
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 536
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
imp 207 15439
imp 15440 89
imp 488 15441
imp 15442 89
imp 15443 89
imp 5960 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 440
imp 15450 89
imp 15451 89
imp 351 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 832 15460
all 15461
imp 15462 89
imp 15426 15463
imp 15464 89
imp 15465 89
imp 387 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
subst 15474 489 208 4045 4045
mp 8293 15414 15475
intro 15476
s 8781
+ 15478 1
= 15479 815
imp 15480 89
all 15481
imp 15482 89
+ 820 8781
= 17 15484
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 15483 15489
imp 15490 89
imp 832 5887
all 15492
imp 15493 89
imp 15491 15494
imp 15495 89
imp 15496 89
imp 387 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
subst 15505 489 208 4045 4045
mp 8250 15477 15506
intro 15507
imp 794 5827
all 15509
all 15510
subst 15511 489 208 4045 4045
mp 8214 15508 15512
intro 15513
= 388 6
imp 15515 89
all 15516
imp 15517 89
= 254 6
imp 15519 89
all 15520
imp 15521 89
imp 15522 1886
spec 1140 17 4045
spec 15523 1 15524
= 254 5
imp 15526 89
all 15527
imp 15528 89
subst 15529 489 208 4045 4045
mp 15518 15525 15530
mp 136 15514 15531
mp 8211 4045 15532
intro 15533
gen 15534
mp 8177 8210 15535
intro 15536
dne 15537
intro 15538
subst 5473 1 255 4045 4045
mp 8174 15539 15540
intro 15541
imp 2933 8162
imp 8162 2933
imp 15544 89
imp 15543 15545
= 255 51
imp 15547 89
spec 1692 1 4045
spec 1691 255 15549
mp 761 15550 4045
= 372 650
imp 15552 89
all 15553
imp 15554 89
= 59 405
imp 15556 89
all 15557
imp 15558 89
= 1 650
imp 754 15560
imp 15559 15561
all 15562
imp 15563 89
imp 15555 15564
imp 15565 89
spec 762 255 4045
mp 15566 15567 4045
mp 15548 15551 15568
mp 15543 4045 4045
intro 15570
intro 15571
mp 15546 15569 15572
intro 15573
dne 15574
mp 2933 15575 4045
mp 8162 15542 15576
intro 15577
imp 5473 761
imp 13740 15579
imp 6062 5384
all 15581
spec 15582 5 4045
spec 15580 1 15583
mp 5597 15584 4045
mp 4938 15585 4045
mp 761 15578 15586
intro 15587
mp 2933 4045 4045
intro 15589
intro 15590
mp 7832 4045 15591
intro 15592
dne 15593
mp 2933 15588 15594
intro 15595
mp 4938 4045 4045
intro 15597
intro 15598
mp 7832 4045 15599
intro 15600
dne 15601
mp 4938 15596 15602
intro 15603
mp 7833 4045 4045
intro 15605
intro 15606
mp 7835 4045 15607
intro 15608
dne 15609
mp 7833 15604 15610
intro 15611
mp 5597 4045 4045
intro 15613
intro 15614
mp 7835 4045 15615
intro 15616
dne 15617
mp 5597 15612 15618
intro 15619
mp 7836 15620 4045
mp 8161 4045 15621
intro 15622
gen 15623
mp 7838 4045 15624
intro 15625
dne 15626
mp 8160 4045 15627
intro 15628
gen 15629
mp 7841 8158 15630
intro 15631
dne 15632
intro 15633
imp 206 506
imp 505 1386
imp 523 3121
imp 526 3123
imp 15638 89
imp 15637 15639
imp 15640 89
imp 508 15641
imp 15642 89
imp 15636 15643
imp 15644 89
imp 15645 89
imp 3879 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 207 15651
imp 15652 89
imp 15635 15653
imp 15654 89
= 254 7209
imp 15656 89
all 15657
imp 15658 89
+ 7214 142
= 933 15660
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15659 15665
imp 15666 89
= 184 7389
imp 15668 89
all 15669
imp 15670 89
+ 7394 17
= 2998 15672
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 15671 15677
imp 15678 89
imp 7402 119
imp 15679 15680
* 7338 2998
s 15682
= 184 15683
imp 15684 89
all 15685
imp 15686 89
* 1 15683
+ 15688 17
= 3504 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15687 15694
imp 15695 89
= 7 15683
imp 15697 89
all 15698
imp 15699 89
+ 15688 5
= 3504 15701
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 15700 15706
imp 15707 89
imp 15708 119
imp 15696 15709
all 15710
= 184 4969
imp 15712 89
all 15713
imp 15714 89
+ 4974 17
= 3219 15716
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 15715 15721
imp 15722 89
imp 4982 119
imp 15723 15724
all 15725
all 15726
= 3217 344
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 342 15732
imp 15733 89
= 3217 356
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 355 15739
imp 15740 89
imp 15741 119
imp 15734 15742
all 15743
all 15744
all 15745
spec 369 935 4045
spec 15746 867 15747
spec 15727 3504 15748
spec 15711 1 15749
spec 15681 127 15750
mp 7222 15751 4045
mp 15667 15752 4045
subst 15655 1 127 15753 4045
mp 7831 15634 15754
intro 15755
mp 4542 4045 4045
intro 15757
intro 15758
mp 7223 4045 15759
intro 15760
dne 15761
mp 4542 15756 15762
intro 15763
mp 7222 4045 4045
intro 15765
intro 15766
mp 7223 4045 15767
intro 15768
dne 15769
mp 7222 15764 15770
intro 15771
mp 7224 15772 4045
mp 7801 4045 15773
intro 15774
gen 15775
mp 7226 4045 15776
intro 15777
dne 15778
intro 15779
mp 6918 4045 4045
intro 15781
intro 15782
mp 7228 4045 15783
intro 15784
dne 15785
mp 6918 15780 15786
intro 15787
mp 7227 4045 4045
intro 15789
intro 15790
mp 7228 4045 15791
intro 15792
dne 15793
mp 7227 15788 15794
intro 15795
mp 7229 4045 4045
intro 15797
intro 15798
mp 7231 4045 15799
intro 15800
dne 15801
mp 7229 15796 15802
intro 15803
mp 7207 4045 4045
intro 15805
intro 15806
mp 7231 4045 15807
intro 15808
dne 15809
mp 7207 15804 15810
intro 15811
mp 7232 15812 4045
mp 7800 4045 15813
intro 15814
gen 15815
mp 7234 4045 15816
intro 15817
dne 15818
mp 7798 4045 15819
intro 15820
gen 15821
mp 7237 7796 15822
intro 15823
dne 15824
intro 15825
= 9551 3718
imp 15827 89
all 15828
imp 15829 89
= 8869 4422
imp 15831 89
all 15832
imp 15833 89
imp 7012 761
imp 15834 15835
= 184 6869
imp 15837 89
all 15838
imp 15839 89
imp 15840 3628
all 15841
spec 15842 935 4045
spec 15836 1 15843
spec 107 6082 4045
mp 15830 15844 15845
mp 6917 15846 4045
mp 761 15826 15847
intro 15848
mp 6920 4045 15783
intro 15850
dne 15851
mp 6918 15849 15852
intro 15853
mp 6917 4045 4045
intro 15855
intro 15856
mp 6920 4045 15857
intro 15858
dne 15859
mp 6917 15854 15860
intro 15861
mp 6921 4045 4045
intro 15863
intro 15864
mp 6923 4045 15865
intro 15866
dne 15867
mp 6921 15862 15868
intro 15869
mp 6902 4045 4045
intro 15871
intro 15872
mp 6923 4045 15873
intro 15874
dne 15875
mp 6902 15870 15876
intro 15877
mp 6924 15878 4045
mp 7157 4045 15879
intro 15880
gen 15881
mp 6926 4045 15882
intro 15883
dne 15884
mp 7156 4045 15885
intro 15886
gen 15887
mp 6929 7155 15888
intro 15889
dne 15890
intro 15891
intro 15892
intro 15893
intro 15894
intro 15895
intro 15896
intro 15897
intro 15898
intro 15899
gen 15900
gen 15901
gen 15902
gen 15903
gen 15904
gen 15905
gen 15906
gen 15907
gen 15908
gen 15909
gen 15910
gen 15911
gen 15912
intro 15913
gen 15914
mp 4489 6868 15915
gen 15916
gen 15917
mp 4044 4398 15918
intro 15919
= 184 2691
imp 15921 89
all 15922
imp 15923 89
imp 15924 3419
all 15925
all 15926
= 3426 2694
imp 15928 89
all 15929
imp 15930 89
+ 2699 255
= 17 15932
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15931 15937
imp 15938 89
imp 15939 2741
imp 15940 89
imp 15941 89
imp 387 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 2712 3539
all 15951
imp 15952 89
imp 2707 15953
imp 15954 89
imp 15955 89
imp 387 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 3596
imp 3475 15965
imp 15950 15966
imp 3425 15967
imp 15927 15968
all 15969
all 15970
all 15971
all 15972
all 15973
all 15974
all 15975
all 15976
imp 3609 15977
all 15978
imp 4493 3419
all 15980
all 15981
= 3426 374
imp 15983 89
all 15984
imp 15985 89
+ 379 255
= 17 15987
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
imp 15986 15992
imp 15993 89
imp 404 2738
all 15995
imp 15996 89
imp 15994 15997
imp 15998 89
imp 15999 89
imp 387 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
+ 3504 163
+ 2998 17
+ 16010 493
= 16009 16011
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 16018 536
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 207 16023
imp 16024 89
imp 488 16025
imp 16026 89
imp 16027 89
imp 3502 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 16033 440
imp 16034 89
imp 16035 89
imp 351 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 404 16044
all 16045
imp 16046 89
imp 4585 16047
imp 16048 89
imp 16049 89
imp 387 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 932 16028
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 16063 440
imp 16064 89
imp 16065 89
imp 351 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 670 16074
all 16075
imp 16076 89
imp 3565 16077
imp 16078 89
imp 16079 89
imp 387 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 119
imp 16058 16089
imp 3475 16090
imp 16008 16091
imp 3425 16092
imp 15982 16093
all 16094
all 16095
all 16096
all 16097
all 16098
all 16099
all 16100
all 16101
ind 3609
= 372 653
imp 16104 89
all 16105
imp 16106 89
+ 658 51
= 17 16108
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 16107 16113
imp 16114 89
imp 16115 701
imp 16116 89
imp 16117 89
imp 387 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 404 16074
all 16127
imp 16128 89
imp 400 16129
imp 16130 89
imp 16131 89
imp 387 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 3302 3523
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
imp 16145 440
imp 16146 89
imp 16147 89
imp 351 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 404 16156
all 16157
imp 16158 89
imp 400 16159
imp 16160 89
imp 16161 89
imp 387 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 466
= 867 479
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 476 16176
imp 16177 89
imp 16178 3238
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 16183 440
imp 16184 89
imp 16185 89
imp 351 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 404 16194
all 16195
imp 16196 89
imp 400 16197
imp 16198 89
imp 16199 89
imp 387 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 466
all 16209
+ 5276 163
+ 3217 17
+ 16212 493
= 16211 16213
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 536
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 207 16225
imp 16226 89
imp 488 16227
imp 16228 89
imp 16229 89
imp 486 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 440
imp 16236 89
imp 16237 89
imp 351 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 404 16246
all 16247
imp 16248 89
imp 400 16249
imp 16250 89
imp 16251 89
imp 387 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 466
all 16261
all 16262
+ 4524 163
= 16264 494
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 16271 536
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 207 16276
imp 16277 89
imp 488 16278
imp 16279 89
imp 16280 89
imp 486 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 16286 440
imp 16287 89
imp 16288 89
imp 351 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 404 16297
all 16298
imp 16299 89
imp 400 16300
imp 16301 89
imp 16302 89
imp 387 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 466
all 16312
all 16313
all 16314
spec 581 477 4045
spec 16315 412 16316
spec 16263 255 16317
spec 16210 142 16318
spec 16171 1 16319
= 254 815
imp 16321 89
all 16322
imp 16323 89
+ 820 142
= 17 16325
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 16324 16330
imp 16331 89
imp 832 16156
all 16333
imp 16334 89
imp 16332 16335
imp 16336 89
imp 16337 89
imp 387 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
subst 16346 127 0 4045 4045
mp 16140 16320 16347
subst 755 1 51 16348 13034
imp 3216 3523
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 440
imp 16355 89
imp 16356 89
imp 351 16357
imp 16358 89
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
imp 404 16365
all 16366
imp 16367 89
imp 400 16368
imp 16369 89
imp 16370 89
imp 387 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 16379 466
= 933 479
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
imp 476 16385
imp 16386 89
imp 16387 3238
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
imp 16392 440
imp 16393 89
imp 16394 89
imp 351 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 404 16403
all 16404
imp 16405 89
imp 400 16406
imp 16407 89
imp 16408 89
imp 387 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 466
all 16418
spec 16263 405 16317
spec 16419 650 16420
spec 16380 5 16421
mp 16058 16422 4045
subst 1349 51 1 16349 16423
intro 16424
imp 794 9783
all 16426
all 16427
imp 832 9922
all 16429
imp 16430 89
imp 828 16431
imp 16432 89
imp 16433 89
imp 387 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
imp 16442 206
imp 16428 16443
= 671 802
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 800 16449
imp 16450 89
imp 16451 761
imp 794 16452
all 16453
all 16454
= 489 414
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 411 16460
imp 16461 89
imp 16462 440
imp 16463 89
imp 16464 89
imp 351 16465
imp 16466 89
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 832 16473
all 16474
imp 16475 89
imp 828 16476
imp 16477 89
imp 16478 89
imp 387 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 206
imp 16455 16488
all 16489
spec 850 255 4045
spec 16490 142 16491
spec 16444 127 16492
mp 3425 16493 4045
mp 16126 16494 4045
mp 1386 16425 16495
intro 16496
imp 8492 9922
all 16498
imp 16499 89
imp 8488 16500
imp 16501 89
imp 16502 89
imp 387 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
subst 16511 17 51 4045 4045
mp 16126 16497 16512
intro 16513
imp 404 3826
all 16515
imp 16516 89
imp 400 16517
imp 16518 89
imp 16519 89
imp 387 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 16528 466
= 935 414
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 411 16534
imp 16535 89
imp 16536 440
imp 16537 89
imp 16538 89
imp 351 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 404 16547
all 16548
imp 16549 89
imp 400 16550
imp 16551 89
imp 16552 89
imp 387 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 16561 466
all 16562
spec 469 405 4045
spec 16563 650 16564
spec 16529 17 16565
mp 16008 16566 4045
mp 524 16514 16567
intro 16568
intro 16569
intro 16570
intro 16571
intro 16572
intro 16573
gen 16574
gen 16575
gen 16576
gen 16577
gen 16578
gen 16579
gen 16580
gen 16581
mp 16102 16103 16582
imp 5638 5045
all 16584
imp 16585 89
imp 5704 16586
imp 16587 89
imp 16588 89
imp 387 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
* 2691 477
s 16598
= 7 16599
imp 16600 89
all 16601
imp 16602 89
* 1 16599
+ 16604 5
= 671 16605
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 16603 16610
imp 16611 89
= 142 59
imp 16613 89
imp 16612 16614
imp 16615 89
imp 16616 89
imp 16597 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
all 16623
= 388 3183
imp 16625 89
all 16626
imp 16627 89
+ 3188 127
= 17 16629
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 16628 16634
imp 16635 89
imp 3201 3826
all 16637
imp 16638 89
imp 16636 16639
imp 16640 89
imp 16641 89
imp 387 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 5861 3763
all 16651
imp 16652 89
imp 5945 16653
imp 16654 89
imp 16655 89
imp 387 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
* 2708 671
s 16665
= 7 16666
imp 16667 89
all 16668
imp 16669 89
* 1 16666
+ 16671 5
= 678 16672
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
imp 16670 16677
imp 16678 89
imp 16679 729
imp 16680 89
imp 16681 89
imp 16664 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16650 16690
imp 609 5045
all 16692
imp 16693 89
imp 605 16694
imp 16695 89
imp 16696 89
imp 387 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 670 5484
all 16706
imp 16707 89
imp 666 16708
imp 16709 89
imp 16710 89
imp 387 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 932 729
imp 16720 89
imp 16721 89
imp 16719 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 16705 16730
all 16731
= 933 617
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 615 16737
imp 16738 89
imp 16739 440
imp 16740 89
imp 16741 89
imp 351 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 609 16750
all 16751
imp 16752 89
imp 605 16753
imp 16754 89
imp 16755 89
imp 387 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
= 3504 680
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 677 16769
imp 16770 89
imp 16771 440
imp 16772 89
imp 16773 89
imp 351 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
all 16780
imp 16781 89
imp 670 16782
all 16783
imp 16784 89
imp 666 16785
imp 16786 89
imp 16787 89
imp 387 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
= 489 720
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
imp 718 16801
imp 16802 89
imp 16803 729
imp 16804 89
imp 16805 89
imp 16796 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16764 16814
all 16815
all 16816
spec 744 405 4045
spec 16817 650 16818
spec 16732 412 16819
spec 16691 17 16820
mp 15950 16821 4045
= 127 17
imp 4684 4543
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 440
imp 16829 89
imp 16830 89
imp 351 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 6101 16839
all 16840
imp 16841 89
imp 6153 16842
imp 16843 89
imp 16844 89
imp 387 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
* 5842 491
s 16854
= 7 16855
imp 16856 89
all 16857
imp 16858 89
* 1 16855
+ 16860 5
= 489 16861
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 16859 16866
imp 16867 89
imp 16868 16028
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 6919
imp 16874 89
imp 16875 89
imp 16853 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
= 3717 13928
imp 16884 89
all 16885
imp 16886 89
+ 13933 650
= 17 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 16887 16893
imp 16894 89
imp 5131 16230
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 440
imp 16901 89
imp 16902 89
imp 351 16903
imp 16904 89
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 13945 16911
all 16912
imp 16913 89
imp 16895 16914
imp 16915 89
imp 16916 89
imp 387 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
= 388 14085
imp 16926 89
all 16927
imp 16928 89
+ 14090 127
= 17 16930
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
imp 16929 16935
imp 16936 89
+ 5276 17
+ 16938 493
= 16264 16939
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
imp 16946 536
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 207 16951
imp 16952 89
imp 488 16953
imp 16954 89
imp 16955 89
imp 3946 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16961 440
imp 16962 89
imp 16963 89
imp 351 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 14102 16972
all 16973
imp 16974 89
imp 16937 16975
imp 16976 89
imp 16977 89
imp 387 16978
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
all 16984
imp 16985 89
imp 3737 3905
all 16987
imp 16988 89
imp 3931 16989
imp 16990 89
imp 16991 89
imp 387 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
* 6082 489
s 17001
= 7 17002
imp 17003 89
all 17004
imp 17005 89
* 1 17002
+ 17007 5
= 867 17008
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 17006 17013
imp 17014 89
imp 17015 3523
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 729
imp 17021 89
imp 17022 89
imp 17000 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 16986 17031
imp 609 16839
all 17033
imp 17034 89
imp 605 17035
imp 17036 89
imp 17037 89
imp 387 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
imp 5086 4741
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 440
imp 17052 89
imp 17053 89
imp 351 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 670 17062
all 17063
imp 17064 89
imp 666 17065
imp 17066 89
imp 17067 89
imp 387 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
* 256 867
s 17077
= 7 17078
imp 17079 89
all 17080
imp 17081 89
* 1 17078
+ 17083 5
= 935 17084
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
imp 17082 17089
imp 17090 89
imp 17091 3238
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 17096 729
imp 17097 89
imp 17098 89
imp 17076 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17046 17107
all 17108
= 3219 859
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
imp 857 17114
imp 17115 89
imp 17116 3889
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17121 440
imp 17122 89
imp 17123 89
imp 351 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 609 17132
all 17133
imp 17134 89
imp 605 17135
imp 17136 89
imp 17137 89
imp 387 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
= 5276 925
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
imp 923 17151
imp 17152 89
imp 17153 4794
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 17158 440
imp 17159 89
imp 17160 89
imp 351 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 670 17169
all 17170
imp 17171 89
imp 666 17172
imp 17173 89
imp 17174 89
imp 387 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
= 933 992
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
imp 990 17188
imp 17189 89
imp 17190 16230
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 729
imp 17196 89
imp 17197 89
imp 17183 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 17146 17206
all 17207
all 17208
imp 866 4741
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 440
imp 17215 89
imp 17216 89
imp 351 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
imp 609 17225
all 17226
imp 17227 89
imp 605 17228
imp 17229 89
imp 17230 89
imp 387 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
all 17237
imp 17238 89
imp 932 5738
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 440
imp 17245 89
imp 17246 89
imp 351 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 670 17255
all 17256
imp 17257 89
imp 666 17258
imp 17259 89
imp 17260 89
imp 387 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 999 16956
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17274 729
imp 17275 89
imp 17276 89
imp 17269 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17239 17285
all 17286
all 17287
all 17288
= 4775 870
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 536
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 207 17301
imp 17302 89
imp 488 17303
imp 17304 89
imp 17305 89
imp 866 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 440
imp 17312 89
imp 17313 89
imp 351 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 609 17322
all 17323
imp 17324 89
imp 605 17325
imp 17326 89
imp 17327 89
imp 387 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
= 5962 937
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17343 536
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 207 17348
imp 17349 89
imp 488 17350
imp 17351 89
imp 17352 89
imp 932 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 440
imp 17359 89
imp 17360 89
imp 351 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 670 17369
all 17370
imp 17371 89
imp 666 17372
imp 17373 89
imp 17374 89
imp 387 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
= 4523 1002
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 536
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 207 17395
imp 17396 89
imp 488 17397
imp 17398 89
imp 17399 89
imp 999 17400
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 17405 729
imp 17406 89
imp 17407 89
imp 17383 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 17336 17416
all 17417
all 17418
all 17419
all 17420
spec 1041 491 4045
spec 17421 678 17422
spec 17289 477 17423
spec 17209 412 17424
spec 17109 671 17425
spec 17032 127 17426
mp 16925 17427 4045
= 142 127
= 255 142
= 650 255
+ 3504 2370
+ 16010 2372
= 17432 17433
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 7822
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
imp 2369 17445
imp 17446 89
imp 7802 17447
imp 17448 89
imp 3650 2935
imp 17450 89
imp 17451 89
imp 3403 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
= 512 412
imp 17460 89
all 17461
imp 17462 89
imp 17459 89
imp 17463 17464
imp 17464 17463
imp 17466 89
imp 17465 17467
+ 4948 1
= 17469 2754
imp 17470 89
all 17471
imp 17472 89
+ 2759 671
= 17 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17473 17479
imp 17480 89
imp 2771 3763
all 17482
imp 17483 89
imp 17481 17484
imp 17485 89
imp 17486 89
imp 387 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 3287 5484
all 17496
imp 17497 89
imp 3283 17498
imp 17499 89
imp 17500 89
imp 387 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 5402 7911
imp 17510 89
imp 17511 89
imp 5368 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 1651 17520
imp 17520 1651
imp 17522 89
imp 17521 17523
imp 17524 89
imp 17509 17525
imp 1342 3702
all 17527
imp 17528 89
imp 1592 17529
imp 17530 89
imp 17531 89
imp 387 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 3627 7948
imp 17541 89
imp 17542 89
imp 1396 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 2933 17551
imp 17551 2933
imp 17553 89
imp 17552 17554
imp 17555 89
imp 17540 17556
all 17557
imp 1342 4993
all 17559
imp 17560 89
imp 1592 17561
imp 17562 89
imp 17563 89
imp 387 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 4938 1652
imp 17573 89
imp 17574 89
imp 1396 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
all 17581
imp 17582 89
imp 1183 17583
imp 17583 1183
imp 17585 89
imp 17584 17586
imp 17587 89
imp 17572 17588
all 17589
all 17590
imp 761 17591
= 3217 1600
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
imp 1598 17597
imp 17598 89
imp 17599 440
imp 17600 89
imp 17601 89
imp 351 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 1342 17610
all 17611
imp 17612 89
imp 1592 17613
imp 17614 89
imp 17615 89
imp 387 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
= 2998 1640
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 1638 17629
imp 17630 89
imp 17631 1652
imp 17632 89
imp 17633 89
imp 1396 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 1183 17642
imp 17642 1183
imp 17644 89
imp 17643 17645
imp 17646 89
imp 17624 17647
all 17648
all 17649
imp 761 17650
all 17651
spec 1674 671 4045
spec 17652 477 17653
spec 17592 127 17654
mp 4156 17655 4045
spec 17558 412 17656
spec 17526 405 17657
mp 17495 17658 4045
mp 17465 4045 4045
intro 17660
intro 17661
mp 17468 17659 17662
intro 17663
dne 17664
= 1 412
refl 405
law 17667
subst 17666 405 1333 4045 17668
= 8096 1333
= 512 7797
imp 17671 89
spec 17672 142 4045
= 1 7797
refl 1333
law 17675
subst 17674 1333 8096 8150 17676
mp 17670 17673 17677
intro 17678
subst 1651 1333 405 17669 17679
mp 17463 17665 17680
= 405 650
= 412 405
= 3717 3637
imp 17684 89
all 17685
imp 17686 89
+ 3642 650
= 489 17688
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
imp 17687 17693
imp 17694 89
= 583 678
imp 17696 89
all 17697
imp 17698 89
spec 588 671 4045
spec 8192 671 8197
mp 8186 17701 8207
mp 3403 17702 4045
mp 17699 17700 17703
= 477 412
imp 280 4939
all 17706
all 17707
= 9374 8219
imp 17709 89
all 17710
imp 17711 89
+ 8224 489
= 17 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 17712 17718
imp 17719 89
imp 8236 4993
all 17721
imp 17722 89
imp 17720 17723
imp 17724 89
imp 17725 89
imp 387 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 8236 7323
all 17735
imp 17736 89
imp 8263 17737
imp 17738 89
imp 17739 89
imp 387 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
all 17746
imp 17747 89
imp 363 5612
imp 3159 17749
imp 2099 17750
all 17751
all 17752
all 17753
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
all 17758
imp 363 5826
imp 8333 17760
imp 2099 17761
all 17762
all 17763
all 17764
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
all 17769
imp 17770 89
imp 363 6077
imp 2104 17772
imp 2099 17773
all 17774
all 17775
all 17776
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
all 17783
= 4524 1951
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
imp 1949 17789
imp 17790 89
imp 363 17791
imp 2104 17792
imp 2099 17793
all 17794
all 17795
all 17796
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
all 17803
all 17804
spec 2119 489 4045
spec 17805 491 17806
spec 17784 17 17807
spec 17771 1 17808
= 671 477
= 678 671
= 491 678
imp 866 6488
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 17817 440
imp 17818 89
imp 17819 89
imp 351 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
imp 8492 17828
all 17829
imp 17830 89
imp 8488 17831
imp 17832 89
imp 17833 89
imp 387 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
all 17843
imp 2438 6582
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 17849 440
imp 17850 89
imp 17851 89
imp 351 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 1342 17860
all 17861
imp 17862 89
imp 1592 17863
imp 17864 89
imp 17865 89
imp 387 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 8607 15444
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17882 440
imp 17883 89
imp 17884 89
imp 351 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 1342 17893
all 17894
imp 17895 89
imp 1592 17896
imp 17897 89
imp 17898 89
imp 387 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
all 17910
+ 9955 163
+ 13719 493
= 17912 17913
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 536
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 207 17925
imp 17926 89
imp 488 17927
imp 17928 89
imp 17929 89
imp 866 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 440
imp 17936 89
imp 17937 89
imp 351 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 1342 17946
all 17947
imp 17948 89
imp 1592 17949
imp 17950 89
imp 17951 89
imp 387 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
all 17963
all 17964
+ 8495 163
= 17966 870
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17973 536
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 207 17978
imp 17979 89
imp 488 17980
imp 17981 89
imp 17982 89
imp 866 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
imp 17988 440
imp 17989 89
imp 17990 89
imp 351 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
imp 1342 17999
all 18000
imp 18001 89
imp 1592 18002
imp 18003 89
imp 18004 89
imp 387 18005
imp 18006 89
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
all 18016
all 18017
all 18018
spec 2557 5276 4045
spec 18019 3217 18020
spec 17965 17 18021
spec 17911 5 18022
spec 17877 127 18023
= 489 491
= 867 8782
= 678 5
= 7842 1
* 1 477
= 18029 8792
= 1 671
= 8803 9493
imp 18032 89
all 18033
imp 18034 89
+ 9498 491
= 17 18036
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
imp 18035 18041
imp 18042 89
= 7 15104
imp 18044 89
all 18045
imp 18046 89
+ 15109 5
= 4774 18048
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
imp 18047 18053
imp 18054 89
imp 18055 6488
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 18060 440
imp 18061 89
imp 18062 89
imp 351 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
all 18069
imp 18070 89
imp 9510 18071
all 18072
imp 18073 89
imp 18043 18074
imp 18075 89
imp 18076 89
imp 387 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
= 8956 8475
imp 18086 89
all 18087
imp 18088 89
+ 8480 867
= 17 18090
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
imp 18089 18095
imp 18096 89
imp 18097 8944
imp 18098 89
imp 18099 89
imp 387 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
= 8956 9493
imp 18109 89
all 18110
imp 18111 89
+ 9498 867
= 17 18113
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
imp 18112 18118
imp 18119 89
* 276 3868
s 18121
= 7 18122
imp 18123 89
all 18124
imp 18125 89
* 1 18122
+ 18127 5
= 4259 18128
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
imp 18126 18133
imp 18134 89
imp 18135 440
imp 18136 89
imp 18137 89
imp 351 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 9510 18146
all 18147
imp 18148 89
imp 18120 18149
imp 18150 89
imp 18151 89
imp 387 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 8308 761
imp 9460 18161
all 18162
all 18163
imp 9756 12877
all 18165
all 18166
= 9226 9790
imp 18168 89
all 18169
imp 18170 89
+ 9795 935
= 17 18172
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
imp 18171 18177
imp 18178 89
imp 9807 14896
all 18180
imp 18181 89
imp 18179 18182
imp 18183 89
imp 18184 89
imp 387 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
= 9226 3783
imp 18194 89
all 18195
imp 18196 89
+ 3788 935
= 17 18198
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
imp 18197 18203
imp 18204 89
imp 18205 9304
imp 18206 89
imp 18207 89
imp 387 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
= 9374 9790
imp 18217 89
all 18218
imp 18219 89
+ 9795 489
= 17 18221
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
imp 18220 18226
imp 18227 89
imp 13140 6582
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 440
imp 18234 89
imp 18235 89
imp 351 18236
imp 18237 89
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 9807 18244
all 18245
imp 18246 89
imp 18228 18247
imp 18248 89
imp 18249 89
imp 387 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 3800 17860
all 18259
imp 18260 89
imp 3988 18261
imp 18262 89
imp 18263 89
imp 387 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
= 671 1
imp 18272 18273
imp 18258 18274
imp 18216 18275
imp 18193 18276
imp 9164 18277
imp 18167 18278
imp 10081 12893
all 18280
all 18281
= 9551 10111
imp 18283 89
all 18284
imp 18285 89
+ 10116 933
= 17 18287
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 18286 18292
imp 18293 89
imp 10128 14951
all 18295
imp 18296 89
imp 18294 18297
imp 18298 89
imp 18299 89
imp 387 18300
imp 18301 89
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
= 9551 2582
imp 18309 89
all 18310
imp 18311 89
+ 2587 933
= 17 18313
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
imp 18312 18318
imp 18319 89
imp 18320 2602
imp 18321 89
imp 18322 89
imp 387 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
= 254 10111
imp 18332 89
all 18333
imp 18334 89
+ 10116 142
= 17 18336
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
imp 18335 18341
imp 18342 89
imp 13370 15444
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 18348 440
imp 18349 89
imp 18350 89
imp 351 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
imp 10128 18359
all 18360
imp 18361 89
imp 18343 18362
imp 18363 89
imp 18364 89
imp 387 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 932 15444
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 440
imp 18379 89
imp 18380 89
imp 351 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 2599 18389
all 18390
imp 18391 89
imp 2625 18392
imp 18393 89
imp 18394 89
imp 387 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 18403 119
imp 18373 18404
imp 18331 18405
imp 18308 18406
imp 9489 18407
imp 18282 18408
all 18409
imp 10392 9088
all 18411
all 18412
imp 10441 8994
all 18414
imp 18415 89
imp 10553 18416
imp 18417 89
imp 18418 89
imp 387 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
= 3426 4950
imp 18428 89
all 18429
imp 18430 89
+ 4955 255
= 17 18432
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 18431 18437
imp 18438 89
imp 18439 9925
imp 18440 89
imp 18441 89
imp 387 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
= 254 10424
imp 18451 89
all 18452
imp 18453 89
+ 10429 142
= 17 18455
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
imp 18454 18460
imp 18461 89
imp 8838 17930
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 18467 440
imp 18468 89
imp 18469 89
imp 351 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 10441 18478
all 18479
imp 18480 89
imp 18462 18481
imp 18482 89
imp 18483 89
imp 387 18484
imp 18485 89
imp 18486 89
all 18487
imp 18488 89
imp 18489 89
all 18490
imp 18491 89
imp 3302 17930
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 440
imp 18498 89
imp 18499 89
imp 351 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 4967 18508
all 18509
imp 18510 89
imp 5327 18511
imp 18512 89
imp 18513 89
imp 387 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 119
imp 18492 18523
imp 18450 18524
imp 18427 18525
imp 9786 18526
imp 18413 18527
all 18528
all 18529
imp 10708 9157
all 18531
all 18532
imp 1911 3419
all 18534
all 18535
imp 10757 9272
all 18537
imp 18538 89
imp 10857 18539
imp 18540 89
imp 18541 89
imp 387 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
imp 670 2738
all 18551
imp 18552 89
imp 3464 18553
imp 18554 89
imp 18555 89
imp 387 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
= 254 10740
imp 18565 89
all 18566
imp 18567 89
+ 10745 142
= 17 18569
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
imp 18568 18574
imp 18575 89
+ 13812 493
= 17966 18577
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18584 536
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 207 18589
imp 18590 89
imp 488 18591
imp 18592 89
imp 18593 89
imp 9401 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18599 440
imp 18600 89
imp 18601 89
imp 351 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 10757 18610
all 18611
imp 18612 89
imp 18576 18613
imp 18614 89
imp 18615 89
imp 387 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 3502 18594
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 18629 440
imp 18630 89
imp 18631 89
imp 351 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 670 18640
all 18641
imp 18642 89
imp 3565 18643
imp 18644 89
imp 18645 89
imp 387 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 119
imp 18624 18655
imp 18564 18656
imp 18550 18657
imp 18536 18658
imp 18533 18659
all 18660
all 18661
all 18662
imp 9072 9111
all 18664
all 18665
= 678 1919
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
imp 1917 18671
imp 18672 89
imp 18673 761
imp 1911 18674
all 18675
all 18676
= 3426 8806
imp 18678 89
all 18679
imp 18680 89
+ 8811 255
= 17 18682
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
imp 18681 18687
imp 18688 89
imp 8823 9047
all 18690
imp 18691 89
imp 18689 18692
imp 18693 89
imp 18694 89
imp 387 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 670 15162
all 18704
imp 18705 89
imp 3464 18706
imp 18707 89
imp 18708 89
imp 387 18709
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
= 254 8806
imp 18718 89
all 18719
imp 18720 89
+ 8811 142
= 17 18722
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 18721 18727
imp 18728 89
imp 8823 8912
all 18730
imp 18731 89
imp 18729 18732
imp 18733 89
imp 18734 89
imp 387 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
= 935 925
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
imp 923 18748
imp 18749 89
imp 18750 8514
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 440
imp 18756 89
imp 18757 89
imp 351 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 670 18766
all 18767
imp 18768 89
imp 3565 18769
imp 18770 89
imp 18771 89
imp 387 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 119
imp 18743 18781
imp 18717 18782
imp 18703 18783
imp 18677 18784
imp 18666 18785
all 18786
all 18787
all 18788
all 18789
imp 9141 9134
all 18791
all 18792
= 3426 9229
imp 18794 89
all 18795
imp 18796 89
+ 9234 255
= 17 18798
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
imp 18797 18803
imp 18804 89
imp 9246 9211
all 18806
imp 18807 89
imp 18805 18808
imp 18809 89
imp 18810 89
imp 387 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
all 18817
imp 18818 89
= 254 9229
imp 18820 89
all 18821
imp 18822 89
+ 9234 142
= 17 18824
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
imp 18823 18829
imp 18830 89
imp 9246 9359
all 18832
imp 18833 89
imp 18831 18834
imp 18835 89
imp 18836 89
imp 387 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 932 8567
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 18850 440
imp 18851 89
imp 18852 89
imp 351 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 670 18861
all 18862
imp 18863 89
imp 3565 18864
imp 18865 89
imp 18866 89
imp 387 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 119
imp 18845 18876
imp 3475 18877
imp 18819 18878
imp 3425 18879
imp 18793 18880
all 18881
all 18882
all 18883
all 18884
all 18885
= 6169 3411
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
imp 3409 18891
imp 18892 89
imp 18893 761
imp 9483 18894
all 18895
all 18896
= 3426 9554
imp 18898 89
all 18899
imp 18900 89
+ 9559 255
= 17 18902
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 18901 18907
imp 18908 89
= 6562 2720
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
imp 2718 18914
imp 18915 89
imp 18916 440
imp 18917 89
imp 18918 89
imp 351 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 9571 18927
all 18928
imp 18929 89
imp 18909 18930
imp 18931 89
imp 18932 89
imp 387 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
= 6657 3495
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 3493 18946
imp 18947 89
imp 18948 8628
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 18953 440
imp 18954 89
imp 18955 89
imp 351 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 9571 18964
all 18965
imp 18966 89
imp 9680 18967
imp 18968 89
imp 18969 89
imp 387 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 670 9726
all 18979
imp 18980 89
imp 3565 18981
imp 18982 89
imp 18983 89
imp 387 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 119
imp 18978 18993
imp 3475 18994
imp 18941 18995
imp 3425 18996
imp 18897 18997
all 18998
all 18999
all 19000
all 19001
all 19002
all 19003
imp 9779 3419
all 19005
all 19006
= 3426 9850
imp 19008 89
all 19009
imp 19010 89
+ 9855 255
= 17 19012
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
imp 19011 19017
imp 19018 89
imp 9867 2738
all 19020
imp 19021 89
imp 19019 19022
imp 19023 89
imp 19024 89
imp 387 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
imp 3502 8683
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 440
imp 19039 89
imp 19040 89
imp 351 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 9867 19049
all 19050
imp 19051 89
imp 10006 19052
imp 19053 89
imp 19054 89
imp 387 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
imp 932 8683
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 440
imp 19069 89
imp 19070 89
imp 351 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 670 19079
all 19080
imp 19081 89
imp 3565 19082
imp 19083 89
imp 19084 89
imp 387 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 119
imp 19063 19094
imp 3475 19095
imp 19033 19096
imp 3425 19097
imp 19007 19098
all 19099
all 19100
all 19101
all 19102
all 19103
all 19104
all 19105
spec 19106 3219 4045
spec 19004 3504 19107
spec 18886 127 19108
spec 18790 17 19109
spec 18663 142 19110
spec 18530 678 19111
spec 18410 477 19112
spec 18279 1 19113
= 184 9491
imp 19115 89
all 19116
imp 19117 89
imp 19118 18161
all 19119
all 19120
imp 280 12877
all 19122
all 19123
imp 794 12877
all 19125
all 19126
imp 19124 19127
= 3868 802
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
imp 800 19133
imp 19134 89
imp 19135 761
imp 280 19136
all 19137
all 19138
imp 794 19136
all 19140
all 19141
imp 19139 19142
all 19143
spec 3356 3219 4045
spec 19144 3504 19145
spec 19128 3217 19146
mp 19121 19147 4045
mp 18164 19114 19148
imp 2135 6077
imp 12866 19150
imp 3149 19151
all 19152
all 19153
all 19154
imp 12876 5827
all 19156
all 19157
imp 12892 6078
all 19159
all 19160
imp 421 8308
imp 2084 19162
imp 8323 19163
all 19164
all 19165
all 19166
imp 19167 9164
imp 19161 19168
imp 12888 19169
imp 3376 18161
all 19171
all 19172
imp 624 8348
imp 2084 19174
imp 1332 19175
all 19176
all 19177
all 19178
imp 19179 12917
imp 19173 19180
imp 219 19181
all 19182
imp 3376 12877
all 19184
all 19185
imp 12931 8375
imp 2084 19187
imp 1332 19188
all 19189
all 19190
all 19191
imp 19192 12948
imp 19186 19193
imp 219 19194
all 19195
all 19196
imp 3376 12893
all 19198
all 19199
imp 2135 9087
imp 2084 19201
imp 1332 19202
all 19203
all 19204
all 19205
imp 19206 3390
imp 19200 19207
imp 219 19208
all 19209
all 19210
all 19211
= 4259 1919
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 1917 19217
imp 19218 89
imp 19219 761
imp 3376 19220
all 19221
all 19222
= 4774 1951
imp 19224 89
all 19225
imp 19226 89
imp 19227 89
imp 1949 19228
imp 19229 89
imp 2135 19230
imp 2084 19231
imp 1332 19232
all 19233
all 19234
all 19235
imp 19236 3390
imp 19223 19237
imp 219 19238
all 19239
all 19240
all 19241
all 19242
spec 3398 2998 4045
spec 19243 933 19244
spec 19212 127 19245
spec 19197 17 19246
spec 19183 142 19247
spec 19170 650 19248
mp 12884 19249 4045
mp 19158 19250 4045
mp 19155 19251 4045
mp 9068 19149 19252
mp 18160 19253 4045
= 1 491
refl 678
law 19256
subst 19255 678 5 4045 19257
subst 13022 5 678 19258 4045
mp 18108 19254 19259
mp 18085 19260 4045
mp 17842 19261 4045
refl 477
law 19263
subst 18031 477 1 19262 19264
= 1 8792
* 1 412
= 8799 18029
spec 66 412 4045
spec 19268 1 19269
refl 2938
law 19271
subst 19266 2938 19267 19270 19272
subst 18030 1 477 19265 19273
subst 18028 2938 491 8791 19274
subst 8788 7929 489 8798 19275
intro 19276
imp 5960 6488
imp 19278 89
imp 19279 89
all 19280
imp 19281 89
imp 19282 440
imp 19283 89
imp 19284 89
imp 351 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 13125 19293
all 19294
imp 19295 89
imp 13121 19296
imp 19297 89
imp 19298 89
imp 387 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
+ 4259 13175
+ 4723 13177
= 19308 19309
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 13220
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 13174 19321
imp 19322 89
imp 13173 19323
imp 19324 89
* 3663 2998
s 19326
= 8251 19327
imp 19328 89
all 19329
imp 19330 89
* 1 19327
+ 19332 678
= 3504 19333
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
imp 19331 19338
imp 19339 89
* 3781 3504
s 19341
= 8803 19342
imp 19343 89
all 19344
imp 19345 89
* 1 19342
+ 19347 491
= 3219 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 19346 19353
imp 19354 89
+ 4774 13194
+ 4776 13196
= 19356 19357
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
all 19362
imp 19363 89
imp 19364 13307
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 13266 19369
imp 19370 89
imp 13265 19371
imp 19372 89
imp 13330 19162
imp 8323 19374
all 19375
all 19376
all 19377
imp 6168 6582
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 440
imp 19384 89
imp 19385 89
imp 351 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
imp 13355 19394
all 19395
imp 19396 89
imp 13351 19397
imp 19398 89
imp 19399 89
imp 387 19400
imp 19401 89
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
all 19406
imp 19407 89
imp 18272 13401
imp 19408 19409
imp 19378 19410
imp 19373 19411
imp 19355 19412
imp 13248 19413
* 2580 3219
s 19415
= 9374 19416
imp 19417 89
all 19418
imp 19419 89
* 1 19416
+ 19421 489
= 3217 19422
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
imp 19420 19427
imp 19428 89
+ 4828 13282
+ 5720 8793
= 19430 19431
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
all 19436
imp 19437 89
imp 19438 13470
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
imp 13429 19443
imp 19444 89
imp 13428 19445
imp 19446 89
imp 13489 19174
imp 12856 19448
all 19449
all 19450
all 19451
imp 18055 15444
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 19457 440
imp 19458 89
imp 19459 89
imp 351 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
imp 13514 19468
all 19469
imp 19470 89
imp 13510 19471
imp 19472 89
imp 19473 89
imp 387 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
all 19480
imp 19481 89
imp 18403 13545
imp 19482 19483
imp 19452 19484
imp 19447 19485
imp 19429 19486
imp 13411 19487
all 19488
* 4948 3217
s 19490
= 8956 19491
imp 19492 89
all 19493
imp 19494 89
* 1 19491
+ 19496 867
= 5276 19497
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
imp 19495 19502
imp 19503 89
+ 5961 9741
+ 5963 13446
= 19505 19506
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 13615
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 13574 19518
imp 19519 89
imp 13573 19520
imp 19521 89
imp 1607 8375
imp 13634 19523
imp 13320 19524
all 19525
all 19526
all 19527
imp 13140 17930
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 19533 440
imp 19534 89
imp 19535 89
imp 351 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 13660 19544
all 19545
imp 19546 89
imp 13656 19547
imp 19548 89
imp 19549 89
imp 387 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 18522 2786
imp 19558 19559
imp 19528 19560
imp 19522 19561
imp 19504 19562
imp 13556 19563
all 19564
all 19565
* 2691 5276
s 19567
= 254 19568
imp 19569 89
all 19570
imp 19571 89
* 1 19568
+ 19573 142
= 4524 19574
imp 19575 89
all 19576
imp 19577 89
imp 19578 89
imp 19572 19579
imp 19580 89
+ 6169 2370
+ 6171 2372
= 19582 19583
imp 19584 89
all 19585
imp 19586 89
imp 19587 89
all 19588
imp 19589 89
imp 19590 3132
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 2369 19595
imp 19596 89
imp 3110 19597
imp 19598 89
imp 687 9087
imp 13750 19600
imp 2669 19601
all 19602
all 19603
all 19604
imp 13370 18594
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19610 440
imp 19611 89
imp 19612 89
imp 351 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 2712 19621
all 19622
imp 19623 89
imp 2707 19624
imp 19625 89
imp 19626 89
imp 387 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 2771 18640
all 19636
imp 19637 89
imp 2767 19638
imp 19639 89
imp 19640 89
imp 387 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
all 19647
imp 19648 89
imp 19649 2786
imp 19635 19650
imp 19605 19651
imp 19599 19652
imp 19581 19653
imp 13702 19654
all 19655
all 19656
all 19657
* 256 4524
s 19659
= 254 19660
imp 19661 89
all 19662
imp 19663 89
* 1 19660
+ 19665 142
= 3870 19666
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 19664 19671
imp 19672 89
+ 6323 2370
+ 6325 2372
= 19674 19675
imp 19676 89
all 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 19682 3132
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 2369 19687
imp 19688 89
imp 3110 19689
imp 19690 89
imp 9911 9156
imp 3159 19692
imp 3145 19693
all 19694
all 19695
all 19696
imp 3201 8854
all 19698
imp 19699 89
imp 3196 19700
imp 19701 89
imp 19702 89
imp 387 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 3216 8514
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 440
imp 19717 89
imp 19718 89
imp 351 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
all 19725
imp 19726 89
imp 3287 19727
all 19728
imp 19729 89
imp 3283 19730
imp 19731 89
imp 19732 89
imp 387 19733
imp 19734 89
imp 19735 89
all 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 19741 2786
imp 19711 19742
imp 19697 19743
imp 19691 19744
imp 19673 19745
imp 3094 19746
all 19747
all 19748
all 19749
all 19750
* 256 3870
s 19752
= 254 19753
imp 19754 89
all 19755
imp 19756 89
* 1 19753
+ 19758 142
= 3868 19759
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 19757 19764
imp 19765 89
+ 6468 2370
+ 6470 2372
= 19767 19768
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 19775 3132
imp 19776 89
imp 19777 89
all 19778
imp 19779 89
imp 2369 19780
imp 19781 89
imp 3110 19782
imp 19783 89
imp 13919 9110
imp 3159 19785
imp 13740 19786
all 19787
all 19788
all 19789
imp 13945 9417
all 19791
imp 19792 89
imp 13941 19793
imp 19794 89
imp 19795 89
imp 387 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 13994 8567
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 440
imp 19810 89
imp 19811 89
imp 351 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 5638 19820
all 19821
imp 19822 89
imp 13987 19823
imp 19824 89
imp 19825 89
imp 387 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
imp 19834 2786
imp 19804 19835
imp 19790 19836
imp 19784 19837
imp 19766 19838
imp 13879 19839
all 19840
all 19841
all 19842
all 19843
all 19844
* 256 3868
s 19846
= 254 19847
imp 19848 89
all 19849
imp 19850 89
* 1 19847
+ 19852 142
= 4259 19853
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
imp 19851 19858
imp 19859 89
+ 6562 2370
+ 6564 2372
= 19861 19862
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 3132
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
imp 2369 19874
imp 19875 89
imp 3110 19876
imp 19877 89
imp 1607 9133
imp 3159 19879
imp 14076 19880
all 19881
all 19882
all 19883
imp 14102 9696
all 19885
imp 19886 89
imp 14098 19887
imp 19888 89
imp 19889 89
imp 387 19890
imp 19891 89
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
all 19896
imp 19897 89
imp 3302 8628
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 19903 440
imp 19904 89
imp 19905 89
imp 351 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
imp 5861 19914
all 19915
imp 19916 89
imp 7892 19917
imp 19918 89
imp 19919 89
imp 387 19920
imp 19921 89
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 19928 2786
imp 19898 19929
imp 19884 19930
imp 19878 19931
imp 19860 19932
imp 14039 19933
all 19934
all 19935
all 19936
all 19937
all 19938
all 19939
= 4774 3102
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 3100 19945
imp 19946 89
+ 6657 2370
+ 13576 2372
= 19948 19949
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19956 3132
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 2369 19961
imp 19962 89
imp 3110 19963
imp 19964 89
= 6169 3167
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
imp 3165 19970
imp 19971 89
imp 1607 19972
imp 3159 19973
imp 14207 19974
all 19975
all 19976
all 19977
= 6562 3209
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
imp 3207 19983
imp 19984 89
imp 19985 8683
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 19990 440
imp 19991 89
imp 19992 89
imp 351 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 14240 20001
all 20002
imp 20003 89
imp 14236 20004
imp 20005 89
imp 20006 89
imp 387 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 6101 10052
all 20016
imp 20017 89
imp 14289 20018
imp 20019 89
imp 20020 89
imp 387 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20029 2786
imp 20015 20030
imp 19978 20031
imp 19965 20032
imp 19947 20033
imp 14178 20034
all 20035
all 20036
all 20037
all 20038
all 20039
all 20040
all 20041
imp 3216 10274
imp 20043 89
imp 20044 89
all 20045
imp 20046 89
imp 20047 440
imp 20048 89
imp 20049 89
imp 351 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 4426 20058
all 20059
imp 20060 89
imp 4452 20061
imp 20062 89
imp 20063 89
imp 387 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 3302 10274
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 20077 440
imp 20078 89
imp 20079 89
imp 351 20080
imp 20081 89
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
all 20086
imp 20087 89
imp 3737 20088
all 20089
imp 20090 89
imp 14388 20091
imp 20092 89
imp 20093 89
imp 387 20094
imp 20095 89
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
all 20100
imp 20101 89
imp 20102 2786
imp 20072 20103
imp 14362 20104
imp 13736 20105
imp 3109 20106
imp 14336 20107
all 20108
all 20109
all 20110
all 20111
all 20112
all 20113
all 20114
all 20115
imp 3201 10677
all 20117
imp 20118 89
imp 3196 20119
imp 20120 89
imp 20121 89
imp 387 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
imp 3302 10589
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
imp 20135 440
imp 20136 89
imp 20137 89
imp 351 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
imp 3287 20146
all 20147
imp 20148 89
imp 3283 20149
imp 20150 89
imp 20151 89
imp 387 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
imp 20160 2786
imp 20130 20161
imp 3180 20162
imp 13829 20163
imp 3109 20164
imp 3094 20165
all 20166
all 20167
all 20168
all 20169
all 20170
all 20171
all 20172
all 20173
all 20174
= 13895 3112
imp 20176 89
all 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 20182 3132
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 2369 20187
imp 20188 89
imp 3110 20189
imp 20190 89
= 10874 3221
imp 20192 89
all 20193
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
imp 20198 536
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 207 20203
imp 20204 89
imp 488 20205
imp 20206 89
imp 20207 89
imp 3216 20208
imp 20209 89
imp 20210 89
all 20211
imp 20212 89
imp 20213 440
imp 20214 89
imp 20215 89
imp 351 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 3201 20224
all 20225
imp 20226 89
imp 3196 20227
imp 20228 89
imp 20229 89
imp 387 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
imp 3302 20208
imp 20239 89
imp 20240 89
all 20241
imp 20242 89
imp 20243 440
imp 20244 89
imp 20245 89
imp 351 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 3287 20254
all 20255
imp 20256 89
imp 3283 20257
imp 20258 89
imp 20259 89
imp 387 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 2786
imp 20238 20269
imp 3180 20270
imp 20191 20271
imp 3109 20272
imp 3094 20273
all 20274
all 20275
all 20276
all 20277
all 20278
all 20279
all 20280
all 20281
all 20282
all 20283
spec 3349 4524 4045
spec 20284 5276 20285
spec 20175 142 20286
spec 20116 2998 20287
spec 20042 933 20288
spec 19940 127 20289
spec 19845 17 20290
spec 19751 650 20291
spec 19658 671 20292
spec 19566 412 20293
spec 19489 491 20294
spec 19414 1 20295
mp 12884 20296 4045
mp 19340 20297 4045
mp 19325 20298 4045
mp 19155 20299 4045
mp 19307 20300 4045
mp 17842 20301 4045
mp 8786 19277 20302
intro 20303
= 491 17
* 491 208
= 20306 235
* 489 208
= 20308 14667
= 489 127
imp 20309 20310
* 867 208
= 20312 236
= 867 5
imp 20313 20314
all 20315
spec 244 491 4045
spec 20316 17 20317
spec 20311 1 20318
= 13177 493
= 8472 1
= 933 1
subst 20322 14690 14684 14694 4045
= 1 933
refl 935
law 20325
subst 20324 935 7852 4045 20326
subst 20321 935 14684 20323 20327
subst 20320 678 208 4045 20328
mp 20307 20319 20329
mp 20305 4045 20330
intro 20331
gen 20332
mp 14642 14661 20333
intro 20334
dne 20335
mp 18027 20304 20336
intro 20337
= 8869 13108
imp 20339 89
all 20340
imp 20341 89
+ 13113 2998
= 17 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 20342 20348
imp 20349 89
imp 13125 5887
all 20351
imp 20352 89
imp 20350 20353
imp 20354 89
imp 20355 89
imp 387 20356
imp 20357 89
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
all 20362
imp 20363 89
= 9316 13338
imp 20365 89
all 20366
imp 20367 89
+ 13343 3504
= 17 20369
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
imp 20368 20374
imp 20375 89
imp 13355 6127
all 20377
imp 20378 89
imp 20376 20379
imp 20380 89
imp 20381 89
imp 387 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
= 935 14966
imp 13022 20391
imp 20390 20392
imp 19378 20393
imp 19355 20394
imp 13248 20395
imp 13514 18146
all 20397
imp 20398 89
imp 13510 20399
imp 20400 89
imp 20401 89
imp 387 20402
imp 20403 89
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
all 20408
imp 20409 89
imp 20410 14999
imp 19452 20411
imp 19429 20412
imp 13411 20413
all 20414
= 388 19491
imp 20416 89
all 20417
imp 20418 89
+ 19496 127
= 5276 20420
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
imp 20419 20425
imp 20426 89
imp 13660 14896
all 20428
imp 20429 89
imp 13656 20430
imp 20431 89
imp 20432 89
imp 387 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 20441 15042
imp 19528 20442
imp 20427 20443
imp 13556 20444
all 20445
all 20446
= 388 5512
imp 20448 89
all 20449
imp 20450 89
+ 5517 127
= 4524 20452
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
imp 20451 20457
imp 20458 89
imp 2104 19600
imp 2669 20460
all 20461
all 20462
all 20463
imp 2712 14951
all 20465
imp 20466 89
imp 2707 20467
imp 20468 89
imp 20469 89
imp 387 20470
imp 20471 89
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
imp 20478 15091
imp 20464 20479
imp 20459 20480
imp 2653 20481
all 20482
all 20483
all 20484
= 388 5706
imp 20486 89
all 20487
imp 20488 89
+ 5711 127
= 3870 20490
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
imp 20489 20495
imp 20496 89
imp 15124 9156
imp 2104 20498
imp 3145 20499
all 20500
all 20501
all 20502
imp 3201 8994
all 20504
imp 20505 89
imp 3196 20506
imp 20507 89
imp 20508 89
imp 387 20509
imp 20510 89
imp 20511 89
all 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
imp 20517 15177
imp 20503 20518
imp 20497 20519
imp 15102 20520
all 20521
all 20522
all 20523
all 20524
= 388 5947
imp 20526 89
all 20527
imp 20528 89
+ 5952 127
= 3868 20530
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
imp 20529 20535
imp 20536 89
imp 624 9110
imp 2104 20538
imp 13740 20539
all 20540
all 20541
all 20542
imp 13945 9272
all 20544
imp 20545 89
imp 13941 20546
imp 20547 89
imp 20548 89
imp 387 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
imp 20557 15236
imp 20543 20558
imp 20537 20559
imp 15189 20560
all 20561
all 20562
all 20563
all 20564
all 20565
= 4259 2658
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
imp 2657 20571
imp 20572 89
= 5961 2677
imp 20574 89
all 20575
imp 20576 89
imp 20577 89
imp 2675 20578
imp 20579 89
imp 624 20580
imp 2104 20581
imp 14076 20582
all 20583
all 20584
all 20585
= 6323 2720
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
imp 2718 20591
imp 20592 89
imp 20593 440
imp 20594 89
imp 20595 89
imp 351 20596
imp 20597 89
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 14102 20604
all 20605
imp 20606 89
imp 14098 20607
imp 20608 89
imp 20609 89
imp 387 20610
imp 20611 89
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 20618 15316
imp 20586 20619
imp 20573 20620
imp 15249 20621
all 20622
all 20623
all 20624
all 20625
all 20626
all 20627
spec 15374 2998 15375
spec 20628 933 20629
spec 20566 127 20630
spec 20525 17 20631
spec 20485 650 20632
spec 20447 671 20633
spec 20415 867 20634
spec 20396 5 20635
mp 12884 20636 4045
mp 19340 20637 4045
mp 19155 20638 4045
mp 20364 20639 4045
mp 14855 20640 4045
mp 18026 20338 20641
mp 18025 4045 20642
intro 20643
gen 20644
mp 17844 18024 20645
intro 20646
dne 20647
mp 17812 4045 20648
intro 20649
gen 20650
mp 8432 8471 20651
intro 20652
dne 20653
mp 17811 4045 20654
intro 20655
gen 20656
mp 17756 4045 20657
intro 20658
dne 20659
mp 17810 4045 20660
intro 20661
gen 20662
mp 17759 17809 20663
intro 20664
dne 20665
intro 20666
imp 832 7193
all 20668
imp 20669 89
imp 15426 20670
imp 20671 89
imp 20672 89
imp 387 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
subst 20681 678 208 4045 4045
mp 17748 20667 20682
intro 20683
= 8956 815
imp 20685 89
all 20686
imp 20687 89
+ 820 867
= 17 20689
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
imp 20688 20694
imp 20695 89
imp 832 5229
all 20697
imp 20698 89
imp 20696 20699
imp 20700 89
imp 20701 89
imp 387 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
subst 20710 678 208 4045 4045
mp 17734 20684 20711
intro 20712
imp 794 5184
all 20714
all 20715
subst 20716 678 208 4045 4045
mp 17708 20713 20717
intro 20718
subst 15529 678 208 4045 4045
mp 15518 15525 20720
mp 136 20719 20721
mp 17705 4045 20722
intro 20723
gen 20724
mp 14642 17704 20725
intro 20726
dne 20727
intro 20728
subst 3815 1 255 4045 4045
mp 17695 20729 20730
intro 20731
mp 8162 20732 15576
intro 20733
imp 3815 761
imp 2669 20735
imp 5597 3628
all 20737
spec 20738 5 4045
spec 20736 1 20739
mp 3403 20740 4045
mp 3650 20741 4045
mp 761 20734 20742
intro 20743
mp 17450 4045 15591
intro 20745
dne 20746
mp 2933 20744 20747
intro 20748
mp 3650 4045 4045
intro 20750
intro 20751
mp 17450 4045 20752
intro 20753
dne 20754
mp 3650 20749 20755
intro 20756
mp 17451 4045 4045
intro 20758
intro 20759
mp 17453 4045 20760
intro 20761
dne 20762
mp 17451 20757 20763
intro 20764
mp 3403 4045 4045
intro 20766
intro 20767
mp 17453 4045 20768
intro 20769
dne 20770
mp 3403 20765 20771
intro 20772
mp 17454 20773 4045
mp 17683 4045 20774
intro 20775
gen 20776
mp 17456 4045 20777
intro 20778
dne 20779
mp 17682 4045 20780
intro 20781
gen 20782
mp 17459 17681 20783
intro 20784
dne 20785
intro 20786
imp 3513 15646
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 207 20792
imp 20793 89
imp 15635 20794
imp 20795 89
= 254 16855
imp 20797 89
all 20798
imp 20799 89
+ 16860 142
= 489 20801
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
imp 20800 20806
imp 20807 89
= 184 17002
imp 20809 89
all 20810
imp 20811 89
+ 17007 17
= 867 20813
imp 20814 89
all 20815
imp 20816 89
imp 20817 89
imp 20812 20818
imp 20819 89
imp 17015 119
imp 20820 20821
* 3718 867
s 20823
= 184 20824
imp 20825 89
all 20826
imp 20827 89
* 1 20824
+ 20829 17
= 935 20830
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
imp 20828 20835
imp 20836 89
= 7 20824
imp 20838 89
all 20839
imp 20840 89
+ 20829 5
= 935 20842
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20841 20847
imp 20848 89
imp 20849 119
imp 20837 20850
all 20851
= 184 3739
imp 20853 89
all 20854
imp 20855 89
+ 3744 17
= 933 20857
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
imp 20856 20862
imp 20863 89
imp 3752 119
imp 20864 20865
all 20866
all 20867
= 2998 344
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 342 20873
imp 20874 89
= 2998 356
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
imp 355 20880
imp 20881 89
imp 20882 119
imp 20875 20883
all 20884
all 20885
all 20886
spec 369 491 4045
spec 20887 678 20888
spec 20868 489 20889
spec 20852 1 20890
spec 20822 127 20891
mp 16868 20892 4045
mp 20808 20893 4045
subst 20796 1 127 20894 4045
mp 17449 20787 20895
intro 20896
mp 16027 4045 4045
intro 20898
intro 20899
mp 16869 4045 20900
intro 20901
dne 20902
mp 16027 20897 20903
intro 20904
mp 16868 4045 4045
intro 20906
intro 20907
mp 16869 4045 20908
intro 20909
dne 20910
mp 16868 20905 20911
intro 20912
mp 16870 20913 4045
mp 17431 4045 20914
intro 20915
gen 20916
mp 16872 4045 20917
intro 20918
dne 20919
intro 20920
mp 16874 4045 15783
intro 20922
dne 20923
mp 6918 20921 20924
intro 20925
mp 16873 4045 4045
intro 20927
intro 20928
mp 16874 4045 20929
intro 20930
dne 20931
mp 16873 20926 20932
intro 20933
mp 16875 4045 4045
intro 20935
intro 20936
mp 16877 4045 20937
intro 20938
dne 20939
mp 16875 20934 20940
intro 20941
mp 16853 4045 4045
intro 20943
intro 20944
mp 16877 4045 20945
intro 20946
dne 20947
mp 16853 20942 20948
intro 20949
mp 16878 20950 4045
mp 17430 4045 20951
intro 20952
gen 20953
mp 16880 4045 20954
intro 20955
dne 20956
mp 17429 4045 20957
intro 20958
gen 20959
mp 16883 17428 20960
intro 20961
dne 20962
intro 20963
= 8251 2691
imp 20965 89
all 20966
imp 20967 89
= 8803 2708
imp 20969 89
all 20970
imp 20971 89
imp 16679 761
imp 20972 20973
= 184 3197
imp 20975 89
all 20976
imp 20977 89
imp 20978 4943
all 20979
spec 20980 671 4045
spec 20974 1 20981
spec 107 4948 4045
mp 20968 20982 20983
mp 16612 20984 4045
mp 761 20964 20985
intro 20986
mp 16613 4045 4045
intro 20988
intro 20989
mp 16615 4045 20990
intro 20991
dne 20992
mp 16613 20987 20993
intro 20994
mp 16612 4045 4045
intro 20996
intro 20997
mp 16615 4045 20998
intro 20999
dne 21000
mp 16612 20995 21001
intro 21002
mp 16616 4045 4045
intro 21004
intro 21005
mp 16618 4045 21006
intro 21007
dne 21008
mp 16616 21003 21009
intro 21010
mp 16597 4045 4045
intro 21012
intro 21013
mp 16618 4045 21014
intro 21015
dne 21016
mp 16597 21011 21017
intro 21018
mp 16619 21019 4045
mp 16823 4045 21020
intro 21021
gen 21022
mp 16621 4045 21023
intro 21024
dne 21025
mp 37 4045 21026
intro 21027
gen 21028
mp 16624 16822 21029
intro 21030
dne 21031
intro 21032
intro 21033
intro 21034
intro 21035
intro 21036
intro 21037
gen 21038
gen 21039
gen 21040
gen 21041
gen 21042
gen 21043
gen 21044
gen 21045
intro 21046
gen 21047
mp 15979 16583 21048
gen 21049
gen 21050
mp 3612 15920 21051
intro 21052
imp 2089 89
all 21054
imp 1853 755
= 1974 17
imp 21057 89
all 21058
imp 21059 89
imp 21060 2065
imp 21061 89
imp 21056 21062
imp 21063 89
imp 21064 89
all 21065
imp 21066 89
spec 2073 17 4045
spec 21067 5 21068
= 184 651
imp 21070 89
all 21071
imp 21072 89
imp 21073 3419
imp 12876 3659
all 21075
spec 21076 1 4045
spec 21074 5 21077
imp 1332 609
imp 609 1332
imp 21080 89
imp 21079 21081
= 143 255
imp 21083 89
all 21084
imp 21085 89
= 1974 5
imp 21087 89
all 21088
imp 21089 89
= 254 255
imp 21091 89
all 21092
imp 21093 89
= 5 127
imp 21094 21095
= 1974 142
imp 21097 89
all 21098
imp 21099 89
= 5 276
imp 21100 21101
imp 21102 89
imp 21096 21103
imp 21104 89
imp 15529 188
imp 188 15529
imp 21107 89
imp 21106 21108
imp 21109 89
imp 21105 21110
imp 21090 21111
+ 650 1
= 21113 5
imp 21114 89
all 21115
imp 21116 89
= 3426 650
imp 21118 89
all 21119
imp 21120 89
= 5 142
imp 21121 21122
= 21113 255
imp 21124 89
all 21125
imp 21126 89
= 5 253
imp 21127 21128
imp 21129 89
imp 21123 21130
imp 21131 89
= 3426 5
imp 21133 89
all 21134
imp 21135 89
imp 21136 188
imp 188 21136
imp 21138 89
imp 21137 21139
imp 21140 89
imp 21132 21141
imp 21117 21142
all 21143
= 2015 5
imp 21145 89
all 21146
imp 21147 89
imp 2104 3366
imp 21148 21149
all 21150
all 21151
spec 3371 127 4045
spec 21152 17 21153
spec 21144 1 21154
spec 21112 142 21155
mp 21086 21156 4045
mp 2089 21157 4045
mp 21079 4045 4045
intro 21159
intro 21160
mp 21082 21158 21161
intro 21162
dne 21163
mp 1332 21164 4045
mp 609 21078 21165
= 184 2122
imp 21167 89
all 21168
imp 21169 89
+ 2127 17
= 405 21171
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
imp 21170 21176
imp 21177 89
= 254 650
imp 21179 89
all 21180
imp 21181 89
imp 2273 3418
imp 21105 21183
imp 21182 21184
= 3426 405
imp 21186 89
all 21187
imp 21188 89
= 7 3096
imp 21190 89
all 21191
imp 21192 89
+ 3101 5
= 477 21194
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 21193 21199
imp 21200 89
imp 21201 2684
imp 21132 21202
imp 21189 21203
all 21204
imp 2104 3175
imp 3149 21206
all 21207
all 21208
spec 21209 17 4045
spec 21205 1 21210
spec 21185 5 21211
mp 1332 21212 4045
mp 2089 21213 4045
mp 21178 21214 4045
mp 2038 21166 21215
mp 1685 4045 21216
intro 21217
gen 21218
mp 21055 21069 21219
intro 21220
dne 21221
intro 21222
intro 21223
gen 21224
gen 21225
intro 21226
intro 21227
intro 21228
gen 21229
gen 21230
gen 21231
gen 21232
gen 21233
gen 21234
mp 3399 21053 21235
intro 21236
imp 2078 89
= 7 183
imp 21239 89
all 21240
imp 21241 89
mp 2081 4045 4045
intro 21243
intro 21244
mp 2083 4045 21245
intro 21246
dne 21247
mp 147 21248 4045
subst 1116 5 183 21249 4888
+ 590 1
= 21251 6
imp 21252 89
all 21253
imp 21254 89
imp 15529 21255
spec 190 183 4045
spec 21256 1 21257
mp 3361 21258 4045
subst 21242 183 5 21250 21259
intro 21260
mp 3362 4045 21261
+ 424 1
= 21263 6
imp 21264 89
all 21265
imp 21266 89
imp 21255 15529
spec 1140 183 4045
spec 21268 1 21269
subst 21242 5 183 21249 4045
mp 21267 21270 21271
intro 21272
mp 3363 21262 21273
intro 21274
intro 21275
imp 15529 89
imp 21277 1750
spec 2062 17 4045
spec 21278 127 21279
mp 21238 21280 4045
mp 147 21276 21281
mp 3366 4045 21282
intro 21283
mp 2079 4045 4045
intro 21285
intro 21286
mp 2083 4045 21287
intro 21288
dne 21289
mp 2078 21290 4045
subst 1116 5 17 21291 4888
= 254 17
imp 21293 89
all 21294
imp 21295 89
imp 123 15529
imp 21296 21297
= 3426 17
imp 21299 89
all 21300
imp 21301 89
imp 123 21136
imp 21302 21303
all 21304
spec 140 183 4045
spec 21305 1 21306
spec 21298 208 21307
mp 3361 21308 4045
spec 117 1 4045
mp 117 21309 21310
subst 21242 17 5 21292 21311
intro 21312
mp 3362 4045 21313
imp 21090 15529
imp 21094 21315
spec 21305 127 21306
spec 21316 1 21317
mp 2078 21318 4045
mp 1886 21319 4045
intro 21320
mp 3363 21314 21321
intro 21322
mp 3366 4045 21323
intro 21324
mp 21238 21284 21325
intro 21326
dne 21327
intro 21328
intro 21329
gen 21330
gen 21331
gen 21332
gen 21333
mp 3372 21237 21334
intro 21335
= 388 253
imp 21337 89
all 21338
imp 21339 89
= 7 1758
imp 21341 89
all 21342
imp 21343 89
* 1 1758
+ 21345 5
= 650 21346
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 21344 21351
imp 21352 89
imp 21353 761
imp 21340 21354
= 184 256
imp 21356 89
all 21357
imp 21358 89
imp 21359 9161
all 21360
spec 21361 5 4045
spec 21355 1 21362
= 128 276
imp 21364 89
all 21365
imp 21366 89
imp 1886 3361
imp 2078 21368
all 21298
spec 140 6 4045
spec 21370 17 21371
spec 21369 183 21372
mp 794 21373 4045
spec 117 17 4045
mp 21367 21374 21375
mp 280 21363 21376
mp 809 21377 4045
intro 21378
intro 21379
gen 21380
gen 21381
intro 21382
gen 21383
gen 21384
gen 21385
mp 3357 21336 21386
intro 21387
= 1974 4948
imp 21389 89
all 21390
imp 21391 89
= 388 3197
imp 21393 89
all 21394
imp 21395 89
imp 21396 3176
all 21397
all 21398
all 21399
s 3181
* 21401 5
s 21402
= 254 21403
imp 21404 89
all 21405
imp 21406 89
* 1 21403
+ 21408 142
= 17 21409
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
imp 21407 21414
imp 21415 89
= 7 13926
imp 21417 89
all 21418
imp 21419 89
imp 21420 3254
all 21421
imp 21422 89
imp 21416 21423
imp 21424 89
imp 21425 89
imp 387 21426
imp 21427 89
imp 21428 89
all 21429
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
imp 3201 3318
all 21435
imp 21436 89
imp 16636 21437
imp 21438 89
imp 21439 89
imp 387 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
imp 21448 2786
imp 21434 21449
imp 21400 21450
imp 3141 21451
imp 3109 21452
imp 21392 21453
all 21454
all 21455
all 21456
all 21457
all 21458
all 21459
all 21460
all 21461
all 21462
imp 3347 21463
all 21464
= 1974 0
imp 21466 89
all 21467
imp 21468 89
+ 489 2370
+ 492 2372
= 21470 21471
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
all 21476
imp 21477 89
imp 21478 3132
imp 21479 89
imp 21480 89
all 21481
imp 21482 89
imp 2369 21483
imp 21484 89
imp 3110 21485
imp 21486 89
= 388 0
imp 21488 89
all 21489
imp 21490 89
imp 21491 3176
all 21492
all 21493
all 21494
* 371 5
s 21496
= 254 21497
imp 21498 89
all 21499
imp 21500 89
* 1 21497
+ 21502 142
= 17 21503
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
imp 21501 21508
imp 21509 89
= 7 51
imp 21511 89
all 21512
imp 21513 89
imp 21514 16365
all 21515
imp 21516 89
imp 21510 21517
imp 21518 89
imp 21519 89
imp 387 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 16170 2786
imp 21528 21529
imp 21495 21530
imp 21487 21531
imp 3109 21532
imp 21469 21533
all 21534
all 21535
all 21536
all 21537
all 21538
all 21539
all 21540
all 21541
all 21542
ind 3347
imp 3946 16230
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 21549 440
imp 21550 89
imp 21551 89
imp 351 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 404 21560
all 21561
imp 21562 89
imp 4585 21563
imp 21564 89
imp 21565 89
imp 387 21566
imp 21567 89
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
* 51 678
s 21575
= 7 21576
imp 21577 89
all 21578
imp 21579 89
* 1 21576
+ 21581 5
= 491 21582
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
imp 21580 21587
imp 21588 89
imp 21589 954
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
= 127 59
imp 21595 89
imp 21594 21596
imp 21597 89
imp 21598 89
imp 21574 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
all 21605
= 388 21497
imp 21607 89
all 21608
imp 21609 89
+ 21502 127
= 17 21611
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
imp 21610 21616
imp 21617 89
imp 5131 3238
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
imp 21623 440
imp 21624 89
imp 21625 89
imp 351 21626
imp 21627 89
imp 21628 89
all 21629
imp 21630 89
imp 21631 89
all 21632
imp 21633 89
imp 21514 21634
all 21635
imp 21636 89
imp 21618 21637
imp 21638 89
imp 21639 89
imp 387 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 4684 16956
imp 21649 89
imp 21650 89
all 21651
imp 21652 89
imp 21653 440
imp 21654 89
imp 21655 89
imp 351 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 404 21664
all 21665
imp 21666 89
imp 4585 21667
imp 21668 89
imp 21669 89
imp 387 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
* 51 491
s 21679
= 7 21680
imp 21681 89
all 21682
imp 21683 89
* 1 21680
+ 21685 5
= 489 21686
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
imp 21684 21691
imp 21692 89
imp 21693 3018
imp 21694 89
imp 21695 89
all 21696
imp 21697 89
imp 21698 729
imp 21699 89
imp 21700 89
imp 21678 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
all 21707
imp 21708 89
imp 21648 21709
imp 609 21560
all 21711
imp 21712 89
imp 605 21713
imp 21714 89
imp 21715 89
imp 387 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 670 4559
all 21725
imp 21726 89
imp 666 21727
imp 21728 89
imp 21729 89
imp 387 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
* 256 489
s 21739
= 7 21740
imp 21741 89
all 21742
imp 21743 89
* 1 21740
+ 21745 5
= 867 21746
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 21744 21751
imp 21752 89
imp 21753 16028
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21758 729
imp 21759 89
imp 21760 89
imp 21738 21761
imp 21762 89
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
all 21767
imp 21768 89
imp 21724 21769
all 21770
= 3504 859
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
imp 857 21776
imp 21777 89
imp 21778 16956
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 440
imp 21784 89
imp 21785 89
imp 351 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
all 21792
imp 21793 89
imp 609 21794
all 21795
imp 21796 89
imp 605 21797
imp 21798 89
imp 21799 89
imp 387 21800
imp 21801 89
imp 21802 89
all 21803
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 6018 3889
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
imp 21813 440
imp 21814 89
imp 21815 89
imp 351 21816
imp 21817 89
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
all 21822
imp 21823 89
imp 670 21824
all 21825
imp 21826 89
imp 666 21827
imp 21828 89
imp 21829 89
imp 387 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
= 935 992
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
imp 990 21843
imp 21844 89
imp 21845 3523
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 21850 729
imp 21851 89
imp 21852 89
imp 21838 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
imp 21808 21861
all 21862
all 21863
imp 866 4543
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 440
imp 21870 89
imp 21871 89
imp 351 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 609 21880
all 21881
imp 21882 89
imp 605 21883
imp 21884 89
imp 21885 89
imp 387 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 932 4741
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
imp 21899 440
imp 21900 89
imp 21901 89
imp 351 21902
imp 21903 89
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 670 21910
all 21911
imp 21912 89
imp 666 21913
imp 21914 89
imp 21915 89
imp 387 21916
imp 21917 89
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
imp 999 3238
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21929 729
imp 21930 89
imp 21931 89
imp 21924 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
imp 21894 21940
all 21941
all 21942
all 21943
= 3869 870
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
all 21949
imp 21950 89
imp 21951 536
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 207 21956
imp 21957 89
imp 488 21958
imp 21959 89
imp 21960 89
imp 866 21961
imp 21962 89
imp 21963 89
all 21964
imp 21965 89
imp 21966 440
imp 21967 89
imp 21968 89
imp 351 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 609 21977
all 21978
imp 21979 89
imp 605 21980
imp 21981 89
imp 21982 89
imp 387 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
= 4775 937
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
imp 21998 536
imp 21999 89
imp 22000 89
all 22001
imp 22002 89
imp 207 22003
imp 22004 89
imp 488 22005
imp 22006 89
imp 22007 89
imp 932 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
imp 22013 440
imp 22014 89
imp 22015 89
imp 351 22016
imp 22017 89
imp 22018 89
all 22019
imp 22020 89
imp 22021 89
all 22022
imp 22023 89
imp 670 22024
all 22025
imp 22026 89
imp 666 22027
imp 22028 89
imp 22029 89
imp 387 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
= 16211 1002
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
imp 22045 536
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
imp 207 22050
imp 22051 89
imp 488 22052
imp 22053 89
imp 22054 89
imp 999 22055
imp 22056 89
imp 22057 89
all 22058
imp 22059 89
imp 22060 729
imp 22061 89
imp 22062 89
imp 22038 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 21991 22071
all 22072
all 22073
all 22074
all 22075
spec 1041 671 4045
spec 22076 477 22077
spec 21944 412 22078
spec 21864 405 22079
spec 21771 0 22080
spec 21710 5 22081
mp 21528 22082 4045
= 17 163
= 127 161
* 255 127
= 1 22086
subst 4150 127 59 4045 6778
= 64 22086
imp 400 21667
imp 22090 89
imp 22091 89
imp 387 22092
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
imp 22100 466
imp 4722 4543
imp 22102 89
imp 22103 89
all 22104
imp 22105 89
imp 22106 440
imp 22107 89
imp 22108 89
imp 351 22109
imp 22110 89
imp 22111 89
all 22112
imp 22113 89
imp 22114 89
all 22115
imp 22116 89
imp 404 22117
all 22118
imp 22119 89
imp 400 22120
imp 22121 89
imp 22122 89
imp 387 22123
imp 22124 89
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 22131 466
all 22132
imp 486 3889
imp 22134 89
imp 22135 89
all 22136
imp 22137 89
imp 22138 440
imp 22139 89
imp 22140 89
imp 351 22141
imp 22142 89
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 404 22149
all 22150
imp 22151 89
imp 400 22152
imp 22153 89
imp 22154 89
imp 387 22155
imp 22156 89
imp 22157 89
all 22158
imp 22159 89
imp 22160 89
all 22161
imp 22162 89
imp 22163 466
all 22164
all 22165
= 4260 494
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
all 22171
imp 22172 89
imp 22173 536
imp 22174 89
imp 22175 89
all 22176
imp 22177 89
imp 207 22178
imp 22179 89
imp 488 22180
imp 22181 89
imp 22182 89
imp 486 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
imp 22188 440
imp 22189 89
imp 22190 89
imp 351 22191
imp 22192 89
imp 22193 89
all 22194
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
imp 404 22199
all 22200
imp 22201 89
imp 400 22202
imp 22203 89
imp 22204 89
imp 387 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
imp 22210 89
all 22211
imp 22212 89
imp 22213 466
all 22214
all 22215
all 22216
spec 581 491 4045
spec 22217 678 22218
spec 22166 671 22219
spec 22133 477 22220
spec 22101 5 22221
mp 21574 22222 4045
subst 1116 5 51 22223 4888
= 373 1208
imp 3216 16230
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
imp 22230 440
imp 22231 89
imp 22232 89
imp 351 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
all 22239
imp 22240 89
imp 404 22241
all 22242
imp 22243 89
imp 15994 22244
imp 22245 89
imp 22246 89
imp 387 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
all 22253
imp 22254 89
imp 5131 16956
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 22260 440
imp 22261 89
imp 22262 89
imp 351 22263
imp 22264 89
imp 22265 89
all 22266
imp 22267 89
imp 22268 89
all 22269
imp 22270 89
imp 404 22271
all 22272
imp 22273 89
imp 400 22274
imp 22275 89
imp 22276 89
imp 387 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
imp 22285 466
= 2998 479
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
imp 476 22291
imp 22292 89
imp 22293 4543
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 22298 440
imp 22299 89
imp 22300 89
imp 351 22301
imp 22302 89
imp 22303 89
all 22304
imp 22305 89
imp 22306 89
all 22307
imp 22308 89
imp 404 22309
all 22310
imp 22311 89
imp 400 22312
imp 22313 89
imp 22314 89
imp 387 22315
imp 22316 89
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
all 22321
imp 22322 89
imp 22323 466
all 22324
spec 22166 412 22219
spec 22325 405 22326
spec 22286 17 22327
mp 22255 22328 4045
subst 1093 17 51 22329 6787
* 255 51
= 55 22331
= 5 255
= 3664 21576
imp 22334 89
all 22335
imp 22336 89
+ 21581 405
= 491 22338
imp 22339 89
all 22340
imp 22341 89
imp 22342 89
imp 22337 22343
imp 22344 89
= 255 0
imp 206 22346
= 650 0
imp 505 22348
= 650 51
imp 523 22350
= 650 371
imp 526 22352
imp 22353 89
imp 22351 22354
imp 22355 89
imp 508 22356
imp 22357 89
imp 22349 22358
imp 22359 89
imp 22360 89
imp 944 22361
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
imp 207 22366
imp 22367 89
imp 22347 22368
imp 22369 89
imp 487 506
imp 487 89
+ 2998 510
+ 3000 512
= 22373 22374
imp 22375 89
all 22376
imp 22377 89
imp 22378 89
all 22379
imp 22380 89
imp 1183 1386
imp 1183 89
imp 2821 3121
imp 2821 89
imp 22385 3123
imp 22386 89
imp 22384 22387
imp 22388 89
imp 22383 22389
imp 22390 89
imp 22382 22391
imp 22392 89
imp 22393 89
imp 22381 22394
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
imp 22372 22399
imp 22400 89
imp 22371 22401
imp 22402 89
imp 1183 487
imp 2821 2396
imp 22385 2399
imp 22406 89
imp 22405 22407
imp 22408 89
imp 22383 22409
imp 22410 89
imp 22404 22411
imp 22412 89
imp 22413 89
imp 22381 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22372 22419
imp 22420 89
imp 1319 22421
imp 22422 89
imp 22423 1349
imp 22403 22424
+ 3504 1206
+ 16010 1208
= 22426 22427
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
= 512 5
imp 22435 89
all 22436
imp 22437 89
imp 22438 506
imp 22438 89
+ 509 2370
+ 127 2372
= 22441 22442
imp 22443 89
all 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 22452 524
imp 22452 89
imp 22454 527
imp 22455 89
imp 22453 22456
imp 22457 89
imp 22440 22458
imp 22459 89
imp 22439 22460
imp 22461 89
imp 22462 89
imp 22434 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
imp 1450 22468
imp 22469 89
imp 1300 22470
imp 22471 89
imp 506 206
imp 22438 487
imp 22452 2396
imp 22454 2399
imp 22476 89
imp 22475 22477
imp 22478 89
imp 22440 22479
imp 22480 89
imp 22474 22481
imp 22482 89
imp 22483 89
imp 22434 22484
imp 22485 89
imp 22486 89
all 22487
imp 22488 89
imp 1450 22489
imp 22490 89
imp 22473 22491
imp 22492 89
imp 22493 119
imp 22472 22494
all 22495
+ 3219 2370
+ 2921 2372
= 22497 22498
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
all 22503
imp 22504 89
imp 22505 7822
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
imp 2369 22510
imp 22511 89
imp 7802 22512
imp 22513 89
imp 22505 2408
imp 22515 89
imp 22516 89
all 22517
imp 22518 89
imp 2369 22519
imp 22520 89
imp 2368 22521
imp 22522 89
imp 22523 119
imp 22514 22524
all 22525
all 22526
spec 2996 1 4045
spec 2995 489 22528
spec 22527 491 22529
spec 22496 5 22530
spec 22425 255 22531
mp 953 22532 4045
mp 22370 22533 4045
intro 22534
imp 206 22348
= 405 0
imp 505 22537
= 405 51
imp 523 22539
= 405 371
imp 526 22541
imp 22542 89
imp 22540 22543
imp 22544 89
imp 508 22545
imp 22546 89
imp 22538 22547
imp 22548 89
imp 22549 89
imp 3008 22550
imp 22551 89
imp 22552 89
all 22553
imp 22554 89
imp 207 22555
imp 22556 89
imp 22536 22557
imp 22558 89
= 4947 21680
imp 22560 89
all 22561
imp 22562 89
+ 21685 412
= 489 22564
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
imp 22563 22569
imp 22570 89
= 405 1
imp 21693 22572
imp 22571 22573
* 51 489
s 22575
= 184 22576
imp 22577 89
all 22578
imp 22579 89
* 1 22576
+ 22581 17
= 867 22582
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 22580 22587
imp 22588 89
= 7 22576
imp 22590 89
all 22591
imp 22592 89
+ 22581 5
= 867 22594
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
imp 22593 22599
imp 22600 89
imp 22601 119
imp 22589 22602
all 22603
= 184 5021
imp 22605 89
all 22606
imp 22607 89
+ 5026 17
= 935 22609
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
imp 22608 22614
imp 22615 89
imp 5034 119
imp 22616 22617
all 22618
all 22619
= 933 344
imp 22621 89
all 22622
imp 22623 89
imp 22624 89
imp 342 22625
imp 22626 89
= 933 356
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
imp 355 22632
imp 22633 89
imp 22634 119
imp 22627 22635
all 22636
all 22637
all 22638
spec 369 678 4045
spec 22639 671 22640
spec 22620 0 22641
spec 22604 650 22642
spec 22574 1 22643
mp 22345 22644 4045
mp 21589 22645 4045
subst 22559 650 1 22646 4045
mp 22370 22535 22647
intro 22648
* 6 491
s 22650
= 4947 22651
imp 22652 89
all 22653
imp 22654 89
* 1 22651
+ 22656 412
= 489 22657
imp 22658 89
all 22659
imp 22660 89
imp 22661 89
imp 22655 22662
imp 22663 89
subst 22664 405 0 4045 4045
mp 22345 22649 22665
intro 22666
mp 953 4045 4045
intro 22668
intro 22669
mp 21590 4045 22670
intro 22671
dne 22672
mp 953 22667 22673
intro 22674
mp 21589 4045 4045
intro 22676
intro 22677
mp 21590 4045 22678
intro 22679
dne 22680
mp 21589 22675 22681
intro 22682
mp 21591 22683 4045
mp 22333 4045 22684
intro 22685
gen 22686
mp 21593 4045 22687
intro 22688
dne 22689
subst 755 1 142 22690 13034
* 51 255
= 22692 1
* 142 51
= 1 22331
refl 22694
law 22696
subst 22695 22694 142 6780 22697
spec 56 142 4045
subst 22693 142 22694 22698 22699
subst 22332 142 1 22691 22700
subst 22225 51 17 22330 22701
subst 22089 51 5 22224 22702
subst 22087 59 127 22088 22703
intro 22704
mp 21595 4045 4045
intro 22706
intro 22707
mp 21597 4045 22708
intro 22709
dne 22710
mp 21595 22705 22711
intro 22712
mp 21594 4045 4045
intro 22714
intro 22715
mp 21597 4045 22716
intro 22717
dne 22718
mp 21594 22713 22719
intro 22720
mp 21598 4045 4045
intro 22722
intro 22723
mp 21600 4045 22724
intro 22725
dne 22726
mp 21598 22721 22727
intro 22728
mp 21574 4045 4045
intro 22730
intro 22731
mp 21600 4045 22732
intro 22733
dne 22734
mp 21574 22729 22735
intro 22736
mp 21601 22737 4045
mp 22085 4045 22738
intro 22739
gen 22740
mp 21603 4045 22741
intro 22742
dne 22743
mp 22084 4045 22744
intro 22745
gen 22746
mp 21606 22083 22747
intro 22748
dne 22749
intro 22750
= 2 255
imp 22752 89
all 22753
imp 22754 89
= 255 1
imp 12888 22756
imp 21117 22757
spec 229 142 4045
spec 22758 0 22759
mp 21469 22760 4045
spec 112 142 4045
mp 22755 22761 22762
mp 2917 22751 22763
intro 22764
intro 22765
intro 22766
intro 22767
intro 22768
intro 22769
gen 22770
gen 22771
gen 22772
gen 22773
gen 22774
gen 22775
gen 22776
gen 22777
gen 22778
mp 21543 21544 22779
= 142 2580
imp 22781 89
imp 14098 16975
imp 22783 89
imp 22784 89
imp 387 22785
imp 22786 89
imp 22787 89
all 22788
imp 22789 89
imp 22790 89
all 22791
imp 22792 89
* 13926 678
s 22794
= 7 22795
imp 22796 89
all 22797
imp 22798 89
* 1 22795
+ 22800 5
= 491 22801
imp 22802 89
all 22803
imp 22804 89
imp 22805 89
imp 22799 22806
imp 22807 89
imp 22808 3018
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
imp 22813 21596
imp 22814 89
imp 22815 89
imp 22793 22816
imp 22817 89
imp 22818 89
all 22819
imp 22820 89
imp 22821 89
all 22822
s 13926
* 22824 5
s 22825
= 388 22826
imp 22827 89
all 22828
imp 22829 89
* 1 22826
+ 22831 127
= 17 22832
imp 22833 89
all 22834
imp 22835 89
imp 22836 89
imp 22830 22837
imp 22838 89
= 7 14083
imp 22840 89
all 22841
imp 22842 89
imp 22843 16911
all 22844
imp 22845 89
imp 22839 22846
imp 22847 89
imp 22848 89
imp 387 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 14240 16839
all 22858
imp 22859 89
imp 14236 22860
imp 22861 89
imp 22862 89
imp 387 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
* 14083 491
s 22872
= 7 22873
imp 22874 89
all 22875
imp 22876 89
* 1 22873
+ 22878 5
= 489 22879
imp 22880 89
all 22881
imp 22882 89
imp 22883 89
imp 22877 22884
imp 22885 89
imp 22886 16028
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
imp 22891 729
imp 22892 89
imp 22893 89
imp 22871 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 22857 22902
imp 609 16972
all 22904
imp 22905 89
imp 605 22906
imp 22907 89
imp 22908 89
imp 387 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
imp 22914 89
all 22915
imp 22916 89
imp 670 3905
all 22918
imp 22919 89
imp 666 22920
imp 22921 89
imp 22922 89
imp 387 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
all 22929
imp 22930 89
imp 21753 3523
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22936 729
imp 22937 89
imp 22938 89
imp 22931 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
imp 22917 22947
all 22948
imp 21778 4543
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
imp 22954 440
imp 22955 89
imp 22956 89
imp 351 22957
imp 22958 89
imp 22959 89
all 22960
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
imp 609 22965
all 22966
imp 22967 89
imp 605 22968
imp 22969 89
imp 22970 89
imp 387 22971
imp 22972 89
imp 22973 89
all 22974
imp 22975 89
imp 22976 89
all 22977
imp 22978 89
imp 6018 4741
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 440
imp 22985 89
imp 22986 89
imp 351 22987
imp 22988 89
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
all 22993
imp 22994 89
imp 670 22995
all 22996
imp 22997 89
imp 666 22998
imp 22999 89
imp 23000 89
imp 387 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
imp 21845 3238
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
imp 23014 729
imp 23015 89
imp 23016 89
imp 23009 23017
imp 23018 89
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
all 23023
imp 23024 89
imp 22979 23025
all 23026
all 23027
imp 866 3889
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
imp 23033 440
imp 23034 89
imp 23035 89
imp 351 23036
imp 23037 89
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
all 23042
imp 23043 89
imp 609 23044
all 23045
imp 23046 89
imp 605 23047
imp 23048 89
imp 23049 89
imp 387 23050
imp 23051 89
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
imp 932 4794
imp 23059 89
imp 23060 89
all 23061
imp 23062 89
imp 23063 440
imp 23064 89
imp 23065 89
imp 351 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 670 23074
all 23075
imp 23076 89
imp 666 23077
imp 23078 89
imp 23079 89
imp 387 23080
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
imp 999 16230
imp 23089 89
imp 23090 89
all 23091
imp 23092 89
imp 23093 729
imp 23094 89
imp 23095 89
imp 23088 23096
imp 23097 89
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
all 23102
imp 23103 89
imp 23058 23104
all 23105
all 23106
all 23107
= 4260 870
imp 23109 89
all 23110
imp 23111 89
imp 23112 89
all 23113
imp 23114 89
imp 23115 536
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 207 23120
imp 23121 89
imp 488 23122
imp 23123 89
imp 23124 89
imp 866 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23130 440
imp 23131 89
imp 23132 89
imp 351 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
imp 23138 89
all 23139
imp 23140 89
imp 609 23141
all 23142
imp 23143 89
imp 605 23144
imp 23145 89
imp 23146 89
imp 387 23147
imp 23148 89
imp 23149 89
all 23150
imp 23151 89
imp 23152 89
all 23153
imp 23154 89
= 4829 937
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 23162 536
imp 23163 89
imp 23164 89
all 23165
imp 23166 89
imp 207 23167
imp 23168 89
imp 488 23169
imp 23170 89
imp 23171 89
imp 932 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
imp 23177 440
imp 23178 89
imp 23179 89
imp 351 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
all 23186
imp 23187 89
imp 670 23188
all 23189
imp 23190 89
imp 666 23191
imp 23192 89
imp 23193 89
imp 387 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
= 16264 1002
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
imp 23209 536
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
imp 207 23214
imp 23215 89
imp 488 23216
imp 23217 89
imp 23218 89
imp 999 23219
imp 23220 89
imp 23221 89
all 23222
imp 23223 89
imp 23224 729
imp 23225 89
imp 23226 89
imp 23202 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
imp 23155 23235
all 23236
all 23237
all 23238
all 23239
spec 1041 678 4045
spec 23240 671 23241
spec 23108 412 23242
spec 23028 405 23243
spec 22949 2580 23244
spec 22903 5 23245
mp 21434 23246 4045
* 6082 678
s 23248
= 7 23249
imp 23250 89
all 23251
imp 23252 89
* 1 23249
+ 23254 5
= 491 23255
imp 23256 89
all 23257
imp 23258 89
imp 23259 89
imp 23253 23260
imp 23261 89
imp 23262 3523
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23267 16614
imp 23268 89
imp 23269 89
imp 3976 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
= 3426 14085
imp 23278 89
all 23279
imp 23280 89
+ 14090 255
= 17 23282
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
imp 23281 23287
imp 23288 89
imp 3216 16956
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
imp 23294 440
imp 23295 89
imp 23296 89
imp 351 23297
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
imp 14102 23305
all 23306
imp 23307 89
imp 23289 23308
imp 23309 89
imp 23310 89
imp 387 23311
imp 23312 89
imp 23313 89
all 23314
imp 23315 89
imp 23316 89
all 23317
imp 23318 89
= 388 14223
imp 23320 89
all 23321
imp 23322 89
+ 14228 127
= 17 23324
imp 23325 89
all 23326
imp 23327 89
imp 23328 89
imp 23323 23329
imp 23330 89
imp 5131 4543
imp 23332 89
imp 23333 89
all 23334
imp 23335 89
imp 23336 440
imp 23337 89
imp 23338 89
imp 351 23339
imp 23340 89
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 14240 23347
all 23348
imp 23349 89
imp 23331 23350
imp 23351 89
imp 23352 89
imp 387 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 4684 4741
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
imp 23366 440
imp 23367 89
imp 23368 89
imp 351 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
imp 23374 89
all 23375
imp 23376 89
imp 6441 23377
all 23378
imp 23379 89
imp 6467 23380
imp 23381 89
imp 23382 89
imp 387 23383
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 23388 89
all 23389
imp 23390 89
imp 6917 3238
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 729
imp 23397 89
imp 23398 89
imp 23391 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 23361 23407
imp 609 3962
all 23409
imp 23410 89
imp 605 23411
imp 23412 89
imp 23413 89
imp 387 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 670 7273
all 23423
imp 23424 89
imp 666 23425
imp 23426 89
imp 23427 89
imp 387 23428
imp 23429 89
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 21753 16230
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 23441 729
imp 23442 89
imp 23443 89
imp 23436 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23422 23452
all 23453
imp 21778 4741
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 23459 440
imp 23460 89
imp 23461 89
imp 351 23462
imp 23463 89
imp 23464 89
all 23465
imp 23466 89
imp 23467 89
all 23468
imp 23469 89
imp 609 23470
all 23471
imp 23472 89
imp 605 23473
imp 23474 89
imp 23475 89
imp 387 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
imp 6018 5738
imp 23485 89
imp 23486 89
all 23487
imp 23488 89
imp 23489 440
imp 23490 89
imp 23491 89
imp 351 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 670 23500
all 23501
imp 23502 89
imp 666 23503
imp 23504 89
imp 23505 89
imp 387 23506
imp 23507 89
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 21845 16956
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
imp 23519 729
imp 23520 89
imp 23521 89
imp 23514 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
imp 23484 23530
all 23531
all 23532
imp 866 4794
imp 23534 89
imp 23535 89
all 23536
imp 23537 89
imp 23538 440
imp 23539 89
imp 23540 89
imp 351 23541
imp 23542 89
imp 23543 89
all 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 609 23549
all 23550
imp 23551 89
imp 605 23552
imp 23553 89
imp 23554 89
imp 387 23555
imp 23556 89
imp 23557 89
all 23558
imp 23559 89
imp 23560 89
all 23561
imp 23562 89
imp 932 5981
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 23568 440
imp 23569 89
imp 23570 89
imp 351 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 670 23579
all 23580
imp 23581 89
imp 666 23582
imp 23583 89
imp 23584 89
imp 387 23585
imp 23586 89
imp 23587 89
all 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
imp 999 4543
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 729
imp 23599 89
imp 23600 89
imp 23593 23601
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 23563 23609
all 23610
all 23611
all 23612
= 4829 870
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 536
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
imp 207 23625
imp 23626 89
imp 488 23627
imp 23628 89
imp 23629 89
imp 866 23630
imp 23631 89
imp 23632 89
all 23633
imp 23634 89
imp 23635 440
imp 23636 89
imp 23637 89
imp 351 23638
imp 23639 89
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 609 23646
all 23647
imp 23648 89
imp 605 23649
imp 23650 89
imp 23651 89
imp 387 23652
imp 23653 89
imp 23654 89
all 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
= 6170 937
imp 23661 89
all 23662
imp 23663 89
imp 23664 89
all 23665
imp 23666 89
imp 23667 536
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 207 23672
imp 23673 89
imp 488 23674
imp 23675 89
imp 23676 89
imp 932 23677
imp 23678 89
imp 23679 89
all 23680
imp 23681 89
imp 23682 440
imp 23683 89
imp 23684 89
imp 351 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 670 23693
all 23694
imp 23695 89
imp 666 23696
imp 23697 89
imp 23698 89
imp 387 23699
imp 23700 89
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
= 3869 1002
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
all 23712
imp 23713 89
imp 23714 536
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
imp 207 23719
imp 23720 89
imp 488 23721
imp 23722 89
imp 23723 89
imp 999 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
imp 23729 729
imp 23730 89
imp 23731 89
imp 23707 23732
imp 23733 89
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
all 23738
imp 23739 89
imp 23660 23740
all 23741
all 23742
all 23743
all 23744
spec 1041 489 4045
spec 23745 491 23746
spec 23613 412 23747
spec 23533 405 23748
spec 23454 678 23749
spec 23408 17 23750
mp 23319 23751 4045
= 142 22086
* 650 142
= 255 23754
* 405 255
= 1 23756
refl 255
law 23758
subst 15560 255 1301 4045 23759
= 1333 2384
refl 142
law 23762
subst 8162 142 59 4045 23763
* 1 127
* 405 69
= 23765 23766
imp 4426 3905
all 23768
imp 23769 89
imp 4421 23770
imp 23771 89
imp 23772 89
imp 387 23773
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
all 23779
imp 23780 89
imp 3815 4938
imp 13489 23782
imp 14358 23783
all 23784
all 23785
all 23786
imp 22537 22348
imp 22537 89
+ 3504 8782
+ 16010 8083
= 23790 23791
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
all 23796
imp 23797 89
= 8799 5
imp 23799 89
all 23800
imp 23801 89
imp 23802 22537
imp 23802 89
+ 509 8136
+ 127 14966
= 23805 23806
imp 23807 89
all 23808
imp 23809 89
imp 23810 89
all 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
imp 23816 22539
imp 23816 89
imp 23818 22541
imp 23819 89
imp 23817 23820
imp 23821 89
imp 23804 23822
imp 23823 89
imp 23803 23824
imp 23825 89
imp 23826 89
imp 23798 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
imp 23789 23832
imp 23833 89
imp 23788 23834
imp 23835 89
* 2580 491
s 23837
= 4947 23838
imp 23839 89
all 23840
imp 23841 89
* 1 23838
+ 23843 412
= 489 23844
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
imp 23842 23849
imp 23850 89
= 8325 867
imp 23852 89
all 23853
imp 23854 89
= 12858 935
imp 23856 89
all 23857
imp 23858 89
* 4948 489
s 23860
= 5191 23861
imp 23862 89
all 23863
imp 23864 89
* 1 23861
+ 23866 477
= 867 23867
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
imp 23865 23872
imp 23873 89
imp 13172 22537
imp 13172 89
+ 3219 8136
+ 3505 14966
= 23877 23878
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
= 8083 5
imp 23886 89
all 23887
imp 23888 89
imp 23889 13172
imp 23889 89
* 491 5
+ 509 23892
+ 127 13186
= 23893 23894
imp 23895 89
all 23896
imp 23897 89
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
all 23902
imp 23903 89
= 412 51
imp 23904 23905
imp 23904 89
= 412 371
imp 23907 23908
imp 23909 89
imp 23906 23910
imp 23911 89
imp 23891 23912
imp 23913 89
imp 23890 23914
imp 23915 89
imp 23916 89
imp 23885 23917
imp 23918 89
imp 23919 89
all 23920
imp 23921 89
imp 23876 23922
imp 23923 89
imp 23875 23924
imp 23925 89
= 388 3504
imp 23927 89
all 23928
imp 23929 89
imp 5034 5183
imp 13634 23931
imp 23930 23932
all 23933
all 23934
all 23935
= 3664 6932
imp 23937 89
all 23938
imp 23939 89
+ 6937 405
= 17 23941
imp 23942 89
all 23943
imp 23944 89
imp 23945 89
imp 23940 23946
imp 23947 89
imp 6949 17062
all 23949
imp 23950 89
imp 23948 23951
imp 23952 89
imp 23953 89
imp 387 23954
imp 23955 89
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
= 388 6424
imp 23963 89
all 23964
imp 23965 89
+ 6429 127
= 17 23967
imp 23968 89
all 23969
imp 23970 89
imp 23971 89
imp 23966 23972
imp 23973 89
imp 23974 23380
imp 23975 89
imp 23976 89
imp 387 23977
imp 23978 89
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
= 142 2384
imp 23985 23986
imp 23962 23987
imp 23936 23988
imp 23926 23989
imp 23874 23990
imp 23859 23991
= 13322 933
imp 23993 89
all 23994
imp 23995 89
* 2691 867
s 23997
= 17469 23998
imp 23999 89
all 24000
imp 24001 89
* 1 23998
+ 24003 671
= 935 24004
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
imp 24002 24009
imp 24010 89
imp 13191 13172
imp 13191 89
+ 3217 23892
+ 3220 13186
= 24014 24015
imp 24016 89
all 24017
imp 24018 89
imp 24019 89
all 24020
imp 24021 89
= 14966 5
imp 24023 89
all 24024
imp 24025 89
imp 24026 13191
imp 24026 89
+ 509 13175
+ 127 13177
= 24029 24030
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
imp 24040 13208
imp 24040 89
imp 24042 13211
imp 24043 89
imp 24041 24044
imp 24045 89
imp 24028 24046
imp 24047 89
imp 24027 24048
imp 24049 89
imp 24050 89
imp 24022 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24013 24056
imp 24057 89
imp 24012 24058
imp 24059 89
= 388 3219
imp 24061 89
all 24062
imp 24063 89
imp 3752 5383
imp 13750 24065
imp 24064 24066
all 24067
all 24068
all 24069
= 254 7240
imp 24071 89
all 24072
imp 24073 89
+ 7245 142
= 17 24075
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
imp 24074 24080
imp 24081 89
imp 5285 4794
imp 24083 89
imp 24084 89
all 24085
imp 24086 89
imp 24087 440
imp 24088 89
imp 24089 89
imp 351 24090
imp 24091 89
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 7257 24098
all 24099
imp 24100 89
imp 24082 24101
imp 24102 89
imp 24103 89
imp 387 24104
imp 24105 89
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
all 24110
imp 24111 89
= 388 6871
imp 24113 89
all 24114
imp 24115 89
+ 6876 127
= 17 24117
imp 24118 89
all 24119
imp 24120 89
imp 24121 89
imp 24116 24122
imp 24123 89
imp 6888 7273
all 24125
imp 24126 89
imp 24124 24127
imp 24128 89
imp 24129 89
imp 387 24130
imp 24131 89
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
= 5 2938
imp 24138 24139
imp 24112 24140
imp 24070 24141
imp 24060 24142
imp 24011 24143
imp 23996 24144
all 24145
= 13481 2998
imp 24147 89
all 24148
imp 24149 89
* 2708 935
s 24151
= 8251 24152
imp 24153 89
all 24154
imp 24155 89
* 1 24152
+ 24157 678
= 933 24158
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
imp 24156 24163
imp 24164 89
imp 13171 506
+ 5276 13175
+ 16212 13177
= 24167 24168
imp 24169 89
all 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
imp 13190 1386
imp 13207 3121
imp 13210 3123
imp 24178 89
imp 24177 24179
imp 24180 89
imp 13193 24181
imp 24182 89
imp 24176 24183
imp 24184 89
imp 24185 89
imp 24175 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
imp 13174 24191
imp 24192 89
imp 24166 24193
imp 24194 89
= 388 3217
imp 24196 89
all 24197
imp 24198 89
imp 14076 1387
+ 935 1
= 24201 127
imp 24202 89
all 24203
imp 24204 89
imp 24205 2080
imp 24206 89
imp 24200 24207
imp 24208 89
imp 5473 5612
imp 24209 24210
imp 24199 24211
all 24212
all 24213
all 24214
= 254 7290
imp 24216 89
all 24217
imp 24218 89
+ 7295 142
= 17 24220
imp 24221 89
all 24222
imp 24223 89
imp 24224 89
imp 24219 24225
imp 24226 89
imp 5525 5738
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
imp 24232 440
imp 24233 89
imp 24234 89
imp 351 24235
imp 24236 89
imp 24237 89
all 24238
imp 24239 89
imp 24240 89
all 24241
imp 24242 89
imp 7307 24243
all 24244
imp 24245 89
imp 24227 24246
imp 24247 89
imp 24248 89
imp 387 24249
imp 24250 89
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
= 388 6966
imp 24258 89
all 24259
imp 24260 89
+ 6971 127
= 17 24262
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
imp 24261 24267
imp 24268 89
imp 6983 7323
all 24270
imp 24271 89
imp 24269 24272
imp 24273 89
imp 24274 89
imp 387 24275
imp 24276 89
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
all 24281
imp 24282 89
imp 24283 2786
imp 24257 24284
imp 24215 24285
imp 24195 24286
imp 24165 24287
imp 24150 24288
all 24289
all 24290
= 13626 3504
imp 24292 89
all 24293
imp 24294 89
* 3197 933
s 24296
= 254 24297
imp 24298 89
all 24299
imp 24300 89
* 1 24297
+ 24302 142
= 2998 24303
imp 24304 89
all 24305
imp 24306 89
imp 24307 89
imp 24301 24308
imp 24309 89
+ 4524 2370
+ 16938 2372
= 24311 24312
imp 24313 89
all 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 24319 3132
imp 24320 89
imp 24321 89
all 24322
imp 24323 89
imp 2369 24324
imp 24325 89
imp 3110 24326
imp 24327 89
= 388 5276
imp 24329 89
all 24330
imp 24331 89
imp 14207 1387
+ 933 1
= 24334 127
imp 24335 89
all 24336
imp 24337 89
imp 24338 2080
imp 24339 89
imp 24333 24340
imp 24341 89
imp 3691 5826
imp 24342 24343
imp 24332 24344
all 24345
all 24346
all 24347
s 7158
* 24349 5
s 24350
= 254 24351
imp 24352 89
all 24353
imp 24354 89
* 1 24351
+ 24356 142
= 17 24357
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
imp 24355 24362
imp 24363 89
= 7 7338
imp 24365 89
all 24366
imp 24367 89
imp 5719 5981
imp 24369 89
imp 24370 89
all 24371
imp 24372 89
imp 24373 440
imp 24374 89
imp 24375 89
imp 351 24376
imp 24377 89
imp 24378 89
all 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
imp 24368 24384
all 24385
imp 24386 89
imp 24364 24387
imp 24388 89
imp 24389 89
imp 387 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
all 24396
imp 24397 89
= 388 7160
imp 24399 89
all 24400
imp 24401 89
+ 7165 127
= 17 24403
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
imp 24402 24408
imp 24409 89
imp 24410 7196
imp 24411 89
imp 24412 89
imp 387 24413
imp 24414 89
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
imp 24421 2786
imp 24398 24422
imp 24348 24423
imp 24328 24424
imp 24310 24425
imp 24295 24426
all 24427
all 24428
all 24429
= 1974 3219
imp 24431 89
all 24432
imp 24433 89
= 254 7465
imp 24435 89
all 24436
imp 24437 89
+ 7470 142
= 3504 24439
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
imp 24438 24444
imp 24445 89
imp 7811 3132
imp 24447 89
imp 24448 89
all 24449
imp 24450 89
imp 2369 24451
imp 24452 89
imp 3110 24453
imp 24454 89
= 388 4524
imp 24456 89
all 24457
imp 24458 89
imp 4982 6077
imp 3159 24460
imp 24459 24461
all 24462
all 24463
all 24464
s 7338
* 24466 5
s 24467
= 254 24468
imp 24469 89
all 24470
imp 24471 89
* 1 24468
+ 24473 142
= 17 24474
imp 24475 89
all 24476
imp 24477 89
imp 24478 89
imp 24472 24479
imp 24480 89
= 7 9166
imp 24482 89
all 24483
imp 24484 89
imp 5960 6189
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 24490 440
imp 24491 89
imp 24492 89
imp 351 24493
imp 24494 89
imp 24495 89
all 24496
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
imp 24485 24501
all 24502
imp 24503 89
imp 24481 24504
imp 24505 89
imp 24506 89
imp 387 24507
imp 24508 89
imp 24509 89
all 24510
imp 24511 89
imp 24512 89
all 24513
imp 24514 89
= 388 7340
imp 24516 89
all 24517
imp 24518 89
+ 7345 127
= 17 24520
imp 24521 89
all 24522
imp 24523 89
imp 24524 89
imp 24519 24525
imp 24526 89
imp 24527 7376
imp 24528 89
imp 24529 89
imp 387 24530
imp 24531 89
imp 24532 89
all 24533
imp 24534 89
imp 24535 89
all 24536
imp 24537 89
imp 24538 2786
imp 24515 24539
imp 24465 24540
imp 24455 24541
imp 24446 24542
imp 24434 24543
all 24544
all 24545
all 24546
all 24547
= 1974 3217
imp 24549 89
all 24550
imp 24551 89
* 256 3504
s 24553
= 254 24554
imp 24555 89
all 24556
imp 24557 89
* 1 24554
+ 24559 142
= 3219 24560
imp 24561 89
all 24562
imp 24563 89
imp 24564 89
imp 24558 24565
imp 24566 89
+ 3868 2370
+ 3871 2372
= 24568 24569
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
all 24574
imp 24575 89
imp 24576 3132
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
imp 2369 24581
imp 24582 89
imp 3110 24583
imp 24584 89
= 388 3870
imp 24586 89
all 24587
imp 24588 89
imp 17599 8308
imp 3159 24590
imp 24589 24591
all 24592
all 24593
all 24594
s 9166
* 24596 5
s 24597
= 254 24598
imp 24599 89
all 24600
imp 24601 89
* 1 24598
+ 24603 142
= 17 24604
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
imp 24602 24609
imp 24610 89
= 7 9491
imp 24612 89
all 24613
imp 24614 89
imp 6168 6343
imp 24616 89
imp 24617 89
all 24618
imp 24619 89
imp 24620 440
imp 24621 89
imp 24622 89
imp 351 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
imp 24615 24631
all 24632
imp 24633 89
imp 24611 24634
imp 24635 89
imp 24636 89
imp 387 24637
imp 24638 89
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
all 24643
imp 24644 89
= 388 9168
imp 24646 89
all 24647
imp 24648 89
+ 9173 127
= 17 24650
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
imp 24649 24655
imp 24656 89
= 3870 3295
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
imp 3293 24662
imp 24663 89
imp 24664 6343
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 24669 440
imp 24670 89
imp 24671 89
imp 351 24672
imp 24673 89
imp 24674 89
all 24675
imp 24676 89
imp 24677 89
all 24678
imp 24679 89
imp 9185 24680
all 24681
imp 24682 89
imp 24657 24683
imp 24684 89
imp 24685 89
imp 387 24686
imp 24687 89
imp 24688 89
all 24689
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
imp 24694 2786
imp 24645 24695
imp 24595 24696
imp 24585 24697
imp 24567 24698
imp 24552 24699
all 24700
all 24701
all 24702
all 24703
all 24704
= 1974 5276
imp 24706 89
all 24707
imp 24708 89
* 256 3219
s 24710
= 254 24711
imp 24712 89
all 24713
imp 24714 89
* 1 24711
+ 24716 142
= 3217 24717
imp 24718 89
all 24719
imp 24720 89
imp 24721 89
imp 24715 24722
imp 24723 89
+ 4259 2370
+ 4723 2372
= 24725 24726
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
imp 24733 3132
imp 24734 89
imp 24735 89
all 24736
imp 24737 89
imp 2369 24738
imp 24739 89
imp 3110 24740
imp 24741 89
= 388 3868
imp 24743 89
all 24744
imp 24745 89
imp 1607 8348
imp 3159 24747
imp 24746 24748
all 24749
all 24750
all 24751
s 9491
* 24753 5
s 24754
= 254 24755
imp 24756 89
all 24757
imp 24758 89
* 1 24755
+ 24760 142
= 17 24761
imp 24762 89
all 24763
imp 24764 89
imp 24765 89
imp 24759 24766
imp 24767 89
= 7 9788
imp 24769 89
all 24770
imp 24771 89
imp 24772 18071
all 24773
imp 24774 89
imp 24768 24775
imp 24776 89
imp 24777 89
imp 387 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
= 388 9493
imp 24787 89
all 24788
imp 24789 89
+ 9498 127
= 17 24791
imp 24792 89
all 24793
imp 24794 89
imp 24795 89
imp 24790 24796
imp 24797 89
imp 3302 6488
imp 24799 89
imp 24800 89
all 24801
imp 24802 89
imp 24803 440
imp 24804 89
imp 24805 89
imp 351 24806
imp 24807 89
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
all 24812
imp 24813 89
imp 9510 24814
all 24815
imp 24816 89
imp 24798 24817
imp 24818 89
imp 24819 89
imp 387 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 24825 89
all 24826
imp 24827 89
imp 24828 2786
imp 24786 24829
imp 24752 24830
imp 24742 24831
imp 24724 24832
imp 24709 24833
all 24834
all 24835
all 24836
all 24837
all 24838
all 24839
= 1974 4524
imp 24841 89
all 24842
imp 24843 89
= 5276 3102
imp 24845 89
all 24846
imp 24847 89
imp 24848 89
imp 3100 24849
imp 24850 89
+ 4774 2370
+ 4776 2372
= 24852 24853
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
all 24858
imp 24859 89
imp 24860 3132
imp 24861 89
imp 24862 89
all 24863
imp 24864 89
imp 2369 24865
imp 24866 89
imp 3110 24867
imp 24868 89
= 388 4259
imp 24870 89
all 24871
imp 24872 89
= 3868 3167
imp 24874 89
all 24875
imp 24876 89
imp 24877 89
imp 3165 24878
imp 24879 89
imp 1607 24880
imp 3159 24881
imp 24873 24882
all 24883
all 24884
all 24885
s 9788
* 24887 5
s 24888
= 254 24889
imp 24890 89
all 24891
imp 24892 89
* 1 24889
+ 24894 142
= 17 24895
imp 24896 89
all 24897
imp 24898 89
imp 24899 89
imp 24893 24900
imp 24901 89
= 7 10109
imp 24903 89
all 24904
imp 24905 89
= 4828 3209
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
imp 3207 24911
imp 24912 89
imp 24913 6582
imp 24914 89
imp 24915 89
all 24916
imp 24917 89
imp 24918 440
imp 24919 89
imp 24920 89
imp 351 24921
imp 24922 89
imp 24923 89
all 24924
imp 24925 89
imp 24926 89
all 24927
imp 24928 89
imp 24906 24929
all 24930
imp 24931 89
imp 24902 24932
imp 24933 89
imp 24934 89
imp 387 24935
imp 24936 89
imp 24937 89
all 24938
imp 24939 89
imp 24940 89
all 24941
imp 24942 89
= 388 9790
imp 24944 89
all 24945
imp 24946 89
+ 9795 127
= 17 24948
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
imp 24947 24953
imp 24954 89
imp 3302 6582
imp 24956 89
imp 24957 89
all 24958
imp 24959 89
imp 24960 440
imp 24961 89
imp 24962 89
imp 351 24963
imp 24964 89
imp 24965 89
all 24966
imp 24967 89
imp 24968 89
all 24969
imp 24970 89
imp 9807 24971
all 24972
imp 24973 89
imp 24955 24974
imp 24975 89
imp 24976 89
imp 387 24977
imp 24978 89
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
imp 24985 2786
imp 24943 24986
imp 24886 24987
imp 24869 24988
imp 24851 24989
imp 24844 24990
all 24991
all 24992
all 24993
all 24994
all 24995
all 24996
all 24997
= 1974 3870
imp 24999 89
all 25000
imp 25001 89
+ 4828 2370
+ 5720 2372
= 25003 25004
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
all 25009
imp 25010 89
imp 25011 3132
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 2369 25016
imp 25017 89
imp 3110 25018
imp 25019 89
= 388 4774
imp 25021 89
all 25022
imp 25023 89
imp 25024 3176
all 25025
all 25026
all 25027
s 10109
* 25029 5
s 25030
= 254 25031
imp 25032 89
all 25033
imp 25034 89
* 1 25031
+ 25036 142
= 17 25037
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
imp 25035 25042
imp 25043 89
= 7 10422
imp 25045 89
all 25046
imp 25047 89
imp 3216 15444
imp 25049 89
imp 25050 89
all 25051
imp 25052 89
imp 25053 440
imp 25054 89
imp 25055 89
imp 351 25056
imp 25057 89
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
all 25062
imp 25063 89
imp 25048 25064
all 25065
imp 25066 89
imp 25044 25067
imp 25068 89
imp 25069 89
imp 387 25070
imp 25071 89
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
= 388 10111
imp 25079 89
all 25080
imp 25081 89
+ 10116 127
= 17 25083
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
imp 25082 25088
imp 25089 89
imp 3302 15444
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
imp 25095 440
imp 25096 89
imp 25097 89
imp 351 25098
imp 25099 89
imp 25100 89
all 25101
imp 25102 89
imp 25103 89
all 25104
imp 25105 89
imp 10128 25106
all 25107
imp 25108 89
imp 25090 25109
imp 25110 89
imp 25111 89
imp 387 25112
imp 25113 89
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
all 25118
imp 25119 89
imp 25120 2786
imp 25078 25121
imp 25028 25122
imp 25020 25123
imp 3109 25124
imp 25002 25125
all 25126
all 25127
all 25128
all 25129
all 25130
all 25131
all 25132
all 25133
spec 25134 491 4045
spec 24998 678 25135
spec 24840 671 25136
spec 24705 477 25137
spec 24548 412 25138
spec 24430 405 25139
spec 24291 650 25140
spec 24146 127 25141
spec 23992 5 25142
= 5191 5842
imp 25144 89
all 25145
imp 25146 89
= 17469 6
imp 25148 89
all 25149
imp 25150 89
= 12858 5
imp 25152 89
all 25153
imp 25154 89
imp 25151 25155
spec 1140 412 4045
spec 25156 489 25157
= 412 3197
imp 25159 89
= 8325 5842
imp 25161 89
all 25162
imp 25163 89
= 477 1
imp 25165 89
= 17469 5
imp 25167 89
all 25168
imp 25169 89
imp 25166 25170
imp 25155 25171
spec 225 412 4045
spec 25172 3197 25173
mp 25164 25174 4045
mp 25159 4045 4045
intro 25176
mp 25160 25175 25177
mp 25147 25158 25178
mp 23855 25143 25179
mp 23851 25180 4045
mp 23836 25181 4045
= 388 4422
imp 25183 89
all 25184
imp 25185 89
= 254 6869
imp 25187 89
all 25188
imp 25189 89
= 254 489
imp 25191 89
all 25192
imp 25193 89
= 17 127
imp 25194 25195
= 13626 142
imp 25197 89
all 25198
imp 25199 89
= 17 276
imp 25200 25201
imp 25202 89
imp 25196 25203
imp 25204 89
imp 3216 5473
imp 25205 25206
imp 25190 25207
= 3426 6964
imp 25209 89
all 25210
imp 25211 89
= 3426 867
imp 25213 89
all 25214
imp 25215 89
imp 25216 21122
= 13742 255
imp 25218 89
all 25219
imp 25220 89
imp 25221 21128
imp 25222 89
imp 25217 25223
imp 25224 89
* 256 935
s 25226
= 7 25227
imp 25228 89
all 25229
imp 25230 89
* 1 25227
+ 25232 5
= 933 25233
imp 25234 89
all 25235
imp 25236 89
imp 25237 89
imp 25231 25238
imp 25239 89
imp 25240 5383
imp 25225 25241
imp 25212 25242
all 25243
= 388 7158
imp 25245 89
all 25246
imp 25247 89
imp 25248 24211
all 25249
all 25250
spec 25251 17 4045
spec 25244 5 25252
spec 25208 1 25253
+ 2998 1
= 25255 4422
imp 25256 89
all 25257
imp 25258 89
= 254 3504
imp 25260 89
all 25261
imp 25262 89
+ 3504 1
= 25264 5
imp 25265 89
all 25266
imp 25267 89
imp 25268 15529
imp 25263 25269
spec 21305 933 21306
spec 25270 3718 25271
mp 14358 25272 4045
spec 117 933 4045
mp 25259 25273 25274
mp 25186 25254 25275
mp 13489 25276 4045
mp 3815 25277 4045
intro 25278
intro 25279
intro 25280
gen 25281
gen 25282
gen 25283
mp 23787 25182 25284
mp 23781 25285 4045
mp 3976 25286 4045
subst 4150 127 2370 25287 6778
* 405 17
* 25289 1
= 25290 23766
* 14221 489
s 25292
= 7 25293
imp 25294 89
all 25295
imp 25296 89
* 1 25293
+ 25298 5
= 867 25299
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
imp 25297 25304
imp 25305 89
imp 206 1386
imp 505 2917
= 142 51
imp 523 25309
= 142 371
imp 526 25311
imp 25312 89
imp 25310 25313
imp 25314 89
imp 508 25315
imp 25316 89
imp 25308 25317
imp 25318 89
imp 25319 89
imp 3513 25320
imp 25321 89
imp 25322 89
all 25323
imp 25324 89
imp 207 25325
imp 25326 89
imp 25307 25327
imp 25328 89
imp 25329 89
imp 25306 25330
imp 25331 89
imp 25332 89
all 25333
imp 3228 15646
imp 25335 89
imp 25336 89
all 25337
imp 25338 89
imp 207 25339
imp 25340 89
imp 15635 25341
imp 25342 89
imp 25343 89
imp 6917 25344
imp 25345 89
imp 25346 89
all 25347
= 142 17
* 4406 867
s 25350
= 7 25351
imp 25352 89
all 25353
imp 25354 89
* 1 25351
+ 25356 5
= 935 25357
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
imp 25355 25362
imp 25363 89
+ 3217 510
+ 3220 512
= 25365 25366
imp 25367 89
all 25368
imp 25369 89
imp 25370 89
all 25371
imp 25372 89
imp 25373 22394
imp 25374 89
imp 25375 89
all 25376
imp 25377 89
imp 22372 25378
imp 25379 89
imp 22371 25380
imp 25381 89
imp 487 2917
imp 1183 22346
imp 2821 15547
= 255 371
imp 22385 25386
imp 25387 89
imp 25385 25388
imp 25389 89
imp 22383 25390
imp 25391 89
imp 25384 25392
imp 25393 89
imp 25394 89
imp 25373 25395
imp 25396 89
imp 25397 89
all 25398
imp 25399 89
imp 22372 25400
imp 25401 89
imp 25383 25402
imp 25403 89
imp 506 22346
+ 5276 1206
+ 16212 1208
= 25406 25407
imp 25408 89
all 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
imp 22438 22348
imp 22452 22350
imp 22454 22352
imp 25417 89
imp 25416 25418
imp 25419 89
imp 22440 25420
imp 25421 89
imp 25415 25422
imp 25423 89
imp 25424 89
imp 25414 25425
imp 25426 89
imp 25427 89
all 25428
imp 25429 89
imp 1450 25430
imp 25431 89
imp 25405 25432
imp 25433 89
imp 25414 22484
imp 25435 89
imp 25436 89
all 25437
imp 25438 89
imp 1450 25439
imp 25440 89
imp 22473 25441
imp 25442 89
imp 25443 22756
imp 25434 25444
imp 24319 7822
imp 25446 89
imp 25447 89
all 25448
imp 25449 89
imp 2369 25450
imp 25451 89
imp 7802 25452
imp 25453 89
imp 24319 2408
imp 25455 89
imp 25456 89
all 25457
imp 25458 89
imp 2369 25459
imp 25460 89
imp 2368 25461
imp 25462 89
imp 25463 119
imp 25454 25464
all 25465
+ 3870 2382
= 25467 2922
imp 25468 89
all 25469
imp 25470 89
imp 25471 89
all 25472
imp 25473 89
imp 25474 2960
imp 25475 89
imp 25476 89
all 25477
imp 25478 89
imp 2919 25479
imp 25480 89
imp 2918 25481
imp 25482 89
imp 25474 2981
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
imp 2919 25488
imp 25489 89
imp 2970 25490
imp 25491 89
imp 25492 119
imp 25483 25493
all 25494
all 25495
imp 22346 487
imp 22346 89
+ 650 2936
+ 2921 2938
= 25499 25500
imp 25501 89
all 25502
imp 25503 89
imp 25504 89
all 25505
imp 25506 89
imp 7910 506
+ 509 8792
+ 127 8799
= 25509 25510
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
all 25515
imp 25516 89
imp 25517 89
all 25518
imp 25519 89
imp 25520 524
imp 25520 89
imp 25522 527
imp 25523 89
imp 25521 25524
imp 25525 89
imp 7911 25526
imp 25527 89
imp 25508 25528
imp 25529 89
imp 25530 89
imp 25507 25531
imp 25532 89
imp 25533 89
all 25534
imp 25535 89
imp 25498 25536
imp 25537 89
imp 25497 25538
imp 25539 89
imp 22346 206
imp 7910 487
imp 25520 2396
imp 25522 2399
imp 25544 89
imp 25543 25545
imp 25546 89
imp 7911 25547
imp 25548 89
imp 25542 25549
imp 25550 89
imp 25551 89
imp 25507 25552
imp 25553 89
imp 25554 89
all 25555
imp 25556 89
imp 25498 25557
imp 25558 89
imp 25541 25559
imp 25560 89
imp 25561 119
imp 25540 25562
all 25563
all 25564
all 25565
spec 2996 5 4045
spec 25566 2998 25567
spec 25496 933 25568
spec 25466 142 25569
spec 25445 17 25570
mp 25404 25571 4045
mp 25382 25572 4045
intro 25573
imp 16220 25320
imp 25575 89
imp 25576 89
all 25577
imp 25578 89
imp 207 25579
imp 25580 89
imp 25307 25581
imp 25582 89
= 184 25351
imp 25584 89
all 25585
imp 25586 89
+ 25356 17
= 935 25588
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
imp 25587 25593
imp 25594 89
* 6930 935
s 25596
= 184 25597
imp 25598 89
all 25599
imp 25600 89
* 1 25597
+ 25602 17
= 933 25603
imp 25604 89
all 25605
imp 25606 89
imp 25607 89
imp 25601 25608
imp 25609 89
= 7 25597
imp 25611 89
all 25612
imp 25613 89
+ 25602 5
= 933 25615
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
imp 25614 25620
imp 25621 89
imp 25622 119
imp 25610 25623
* 7238 933
s 25625
= 184 25626
imp 25627 89
all 25628
imp 25629 89
* 1 25626
+ 25631 17
= 2998 25632
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
imp 25630 25637
imp 25638 89
= 7 25626
imp 25640 89
all 25641
imp 25642 89
+ 25631 5
= 2998 25644
imp 25645 89
all 25646
imp 25647 89
imp 25648 89
imp 25643 25649
imp 25650 89
imp 25651 119
imp 25639 25652
all 25653
= 184 3678
imp 25655 89
all 25656
imp 25657 89
+ 3683 17
= 3504 25659
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
imp 25658 25664
imp 25665 89
imp 3691 119
imp 25666 25667
all 25668
all 25669
= 3219 344
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
imp 342 25675
imp 25676 89
= 3219 356
imp 25678 89
all 25679
imp 25680 89
imp 25681 89
imp 355 25682
imp 25683 89
imp 25684 119
imp 25677 25685
all 25686
all 25687
all 25688
spec 369 867 4045
spec 25689 489 25690
spec 25670 6082 25691
spec 25654 1 25692
spec 25624 5 25693
mp 25364 25694 4045
mp 25595 25695 4045
subst 25583 1 5 25696 4045
mp 25382 25574 25697
intro 25698
= 9551 678
imp 25700 89
all 25701
imp 25702 89
= 6082 935
imp 25703 25704
= 6082 6082
imp 23996 25706
imp 25707 89
imp 25705 25708
imp 25709 89
= 8869 491
imp 25711 89
all 25712
imp 25713 89
= 3718 933
imp 25714 25715
= 3718 3718
imp 24150 25717
imp 25718 89
imp 25716 25719
imp 25720 89
imp 7012 25622
imp 25721 25722
imp 15834 25723
= 9316 6869
imp 25725 89
all 25726
imp 25727 89
= 9316 489
imp 25729 89
all 25730
imp 25731 89
= 5 2998
imp 25732 25733
= 5 4422
imp 24295 25735
imp 25736 89
imp 25734 25737
imp 25738 89
* 6869 867
s 25740
= 7 25741
imp 25742 89
all 25743
imp 25744 89
* 1 25741
+ 25746 5
= 935 25747
imp 25748 89
all 25749
imp 25750 89
imp 25751 89
imp 25745 25752
imp 25753 89
imp 25754 5183
imp 25739 25755
imp 25728 25756
all 25757
= 388 6964
imp 25759 89
all 25760
imp 25761 89
imp 25762 24066
all 25763
all 25764
spec 25765 935 4045
spec 25758 6082 25766
spec 25724 1 25767
mp 15830 25768 15845
= 9551 933
imp 25770 89
all 25771
imp 25772 89
spec 196 935 4045
= 13481 5
imp 25775 89
all 25776
imp 25777 89
= 8869 5
imp 25779 89
all 25780
imp 25781 89
imp 25778 25782
imp 25714 25783
= 9316 17
imp 25785 89
all 25786
imp 25787 89
= 9316 5
imp 25789 89
all 25790
imp 25791 89
imp 123 25792
imp 25788 25793
all 25794
spec 140 6082 4045
spec 25795 671 25796
spec 25784 935 25797
mp 25703 25798 4045
= 8251 3718
imp 25800 89
all 25801
imp 25802 89
= 8803 6
imp 25804 89
all 25805
imp 25806 89
imp 25807 25778
spec 1140 671 4045
spec 25808 935 25809
= 671 6082
imp 25811 89
= 13322 3718
imp 25813 89
all 25814
imp 25815 89
= 678 1
imp 25817 89
= 8803 5
imp 25819 89
all 25820
imp 25821 89
imp 25818 25822
imp 25778 25823
spec 225 671 4045
spec 25824 6082 25825
mp 25816 25826 4045
mp 25811 4045 4045
intro 25828
mp 25812 25827 25829
mp 25803 25810 25830
mp 23996 25799 25831
mp 25773 25774 25832
intro 25833
dne 25834
intro 25835
mp 25705 4045 25836
refl 6082
law 25838
intro 25839
mp 25707 25837 25840
intro 25841
mp 25710 25769 25842
mp 6917 25843 4045
mp 25364 25699 25844
intro 25845
mp 25343 4045 4045
intro 25847
intro 25848
mp 25345 4045 25849
intro 25850
dne 25851
mp 25343 25846 25852
intro 25853
mp 25345 4045 15857
intro 25855
dne 25856
mp 6917 25854 25857
intro 25858
mp 25346 25859 4045
mp 25349 4045 25860
intro 25861
gen 25862
mp 25348 4045 25863
intro 25864
dne 25865
intro 25866
mp 25329 4045 4045
intro 25868
intro 25869
mp 25331 4045 25870
intro 25871
dne 25872
mp 25329 25867 25873
intro 25874
mp 25306 4045 4045
intro 25876
intro 25877
mp 25331 4045 25878
intro 25879
dne 25880
mp 25306 25875 25881
intro 25882
mp 25332 25883 4045
mp 1348 4045 25884
intro 25885
gen 25886
mp 25334 4045 25887
intro 25888
dne 25889
subst 1093 17 1 25890 6787
* 25289 5
= 25892 1
* 5 650
* 1 25894
* 650 59
= 1 23766
= 23766 1
* 650 64
* 5 17
* 405 25900
= 25901 1
* 1 2370
* 5 25289
= 25904 59
* 1 405
= 2384 25906
spec 66 650 4045
spec 25907 5 25908
refl 25903
law 25910
subst 25905 2370 25894 25909 25911
* 1 650
* 25913 5
* 5 405
* 25915 1
* 5 2384
= 25916 25917
spec 86 1 4045
spec 85 650 25919
spec 25918 5 25920
* 2372 5
* 2382 17
* 1 17
= 25923 25924
spec 25907 1 25908
refl 25922
law 25927
subst 25925 2372 25913 25926 25928
= 1 25923
* 2382 1
* 405 59
= 25931 25932
* 2936 1
* 412 59
= 25934 25935
all 25936
spec 86 650 4045
spec 25937 1 25938
spec 25933 5 25939
subst 25930 25922 25899 25940 25928
subst 25902 25922 25914 25929 25941
subst 25902 25914 25903 25921 25942
subst 25902 25903 25895 25912 25943
= 23766 2384
= 70 25924
spec 66 5 4045
spec 25946 1 25947
refl 25896
law 25949
subst 25945 59 64 25948 25950
subst 25898 25899 25895 25944 25951
subst 25897 25896 25895 25952 25950
* 25894 1
* 17 405
* 25955 5
= 25956 1
* 5 25913
* 17 25915
= 25959 1
* 64 650
* 25900 1
* 5 70
= 25962 25963
spec 85 5 25919
spec 25964 650 25965
* 59 650
* 69 405
= 25968 25906
refl 25967
law 25970
subst 25969 59 64 25948 25971
= 1 25968
* 163 1
* 127 59
= 25974 25975
all 25976
spec 86 5 4045
spec 25977 1 25978
spec 84 650 25979
subst 25973 25967 25958 25980 25971
subst 25960 25967 25961 25972 25981
subst 25960 25961 25895 25966 25982
* 5 2372
* 17 2382
= 25985 70
refl 25984
law 25987
subst 25986 2372 25913 25926 25988
* 25955 1
* 17 2384
= 25990 25991
spec 25977 650 25978
spec 25992 1 25993
subst 25957 25984 25958 25989 25994
subst 25957 25958 25895 25983 25995
= 25892 64
* 2370 1
refl 25998
law 25999
subst 25997 2370 25894 25909 26000
subst 25893 25954 25895 25996 26001
subst 25893 25895 25896 25953 26002
subst 25291 1 17 25891 26003
subst 23767 2370 127 25288 26004
subst 23761 59 142 23764 26005
subst 23757 1301 255 23760 26006
intro 26007
mp 23268 4045 20990
intro 26009
dne 26010
mp 16613 26008 26011
intro 26012
mp 23267 4045 4045
intro 26014
intro 26015
mp 23268 4045 26016
intro 26017
dne 26018
mp 23267 26013 26019
intro 26020
mp 23269 4045 4045
intro 26022
intro 26023
mp 23271 4045 26024
intro 26025
dne 26026
mp 23269 26021 26027
intro 26028
mp 3976 4045 4045
intro 26030
intro 26031
mp 23271 4045 26032
intro 26033
dne 26034
mp 3976 26029 26035
intro 26036
mp 23272 26037 4045
mp 23755 4045 26038
intro 26039
gen 26040
mp 23274 4045 26041
intro 26042
dne 26043
mp 23753 4045 26044
intro 26045
gen 26046
mp 23277 23752 26047
intro 26048
dne 26049
intro 26050
mp 22814 4045 22708
intro 26052
dne 26053
mp 21595 26051 26054
intro 26055
mp 22813 4045 4045
intro 26057
intro 26058
mp 22814 4045 26059
intro 26060
dne 26061
mp 22813 26056 26062
intro 26063
mp 22815 4045 4045
intro 26065
intro 26066
mp 22817 4045 26067
intro 26068
dne 26069
mp 22815 26064 26070
intro 26071
mp 22793 4045 4045
intro 26073
intro 26074
mp 22817 4045 26075
intro 26076
dne 26077
mp 22793 26072 26078
intro 26079
mp 22818 26080 4045
mp 22085 4045 26081
intro 26082
gen 26083
mp 22820 4045 26084
intro 26085
dne 26086
mp 22084 4045 26087
intro 26088
gen 26089
mp 22823 23247 26090
intro 26091
dne 26092
mp 2786 4045 26093
intro 26094
= 184 5842
imp 26096 89
all 26097
imp 26098 89
imp 2684 3650
imp 26099 26100
all 26101
all 26102
= 184 6082
imp 26104 89
all 26105
imp 26106 89
imp 3174 5402
imp 26107 26108
all 26109
all 26110
= 3426 14223
imp 26112 89
all 26113
imp 26114 89
+ 14228 255
= 17 26116
imp 26117 89
all 26118
imp 26119 89
imp 26120 89
imp 26115 26121
imp 26122 89
imp 26123 22860
imp 26124 89
imp 26125 89
imp 387 26126
imp 26127 89
imp 26128 89
all 26129
imp 26130 89
imp 26131 89
all 26132
imp 26133 89
imp 23361 1349
imp 26134 26135
imp 26111 26136
imp 3650 3627
imp 4402 26138
all 26139
all 26140
imp 4452 23770
imp 26142 89
imp 26143 89
imp 387 26144
imp 26145 89
imp 26146 89
all 26147
imp 26148 89
imp 26149 89
all 26150
imp 26151 89
= 388 4408
imp 26153 89
all 26154
imp 26155 89
+ 4413 127
= 17 26157
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
imp 26156 26162
imp 26163 89
imp 26164 4455
imp 26165 89
imp 26166 89
imp 387 26167
imp 26168 89
imp 26169 89
all 26170
imp 26171 89
imp 26172 89
all 26173
imp 26174 89
imp 26175 119
imp 26152 26176
imp 26141 26177
all 26178
= 184 4422
imp 26180 89
all 26181
imp 26182 89
= 867 2568
imp 26184 89
all 26185
imp 26186 89
imp 26187 89
imp 2566 26188
imp 26189 89
imp 26190 4938
imp 26183 26191
all 26192
all 26193
= 254 6932
imp 26195 89
all 26196
imp 26197 89
+ 6937 142
= 17 26199
imp 26200 89
all 26201
imp 26202 89
imp 26203 89
imp 26198 26204
imp 26205 89
imp 26206 23951
imp 26207 89
imp 26208 89
imp 387 26209
imp 26210 89
imp 26211 89
all 26212
imp 26213 89
imp 26214 89
all 26215
imp 26216 89
imp 6949 23470
all 26218
imp 26219 89
imp 6945 26220
imp 26221 89
imp 26222 89
imp 387 26223
imp 26224 89
imp 26225 89
all 26226
imp 26227 89
imp 26228 89
all 26229
imp 26230 89
imp 26231 119
imp 26217 26232
imp 26194 26233
all 26234
all 26235
imp 2575 5183
imp 15840 26237
all 26238
all 26239
= 388 7240
imp 26241 89
all 26242
imp 26243 89
+ 7245 127
= 17 26245
imp 26246 89
all 26247
imp 26248 89
imp 26249 89
imp 26244 26250
imp 26251 89
imp 7257 23549
all 26253
imp 26254 89
imp 26252 26255
imp 26256 89
imp 26257 89
imp 387 26258
imp 26259 89
imp 26260 89
all 26261
imp 26262 89
imp 26263 89
all 26264
imp 26265 89
imp 26266 119
imp 24112 26267
imp 26240 26268
all 26269
all 26270
all 26271
= 184 6964
imp 26273 89
all 26274
imp 26275 89
= 3504 1919
imp 26277 89
all 26278
imp 26279 89
imp 26280 89
imp 1917 26281
imp 26282 89
imp 2575 26283
imp 26276 26284
all 26285
all 26286
= 4524 925
imp 26288 89
all 26289
imp 26290 89
imp 26291 89
imp 923 26292
imp 26293 89
imp 26294 5738
imp 26295 89
imp 26296 89
all 26297
imp 26298 89
imp 26299 440
imp 26300 89
imp 26301 89
imp 351 26302
imp 26303 89
imp 26304 89
all 26305
imp 26306 89
imp 26307 89
all 26308
imp 26309 89
imp 7307 26310
all 26311
imp 26312 89
imp 24227 26313
imp 26314 89
imp 26315 89
imp 387 26316
imp 26317 89
imp 26318 89
all 26319
imp 26320 89
imp 26321 89
all 26322
imp 26323 89
imp 866 5738
imp 26325 89
imp 26326 89
all 26327
imp 26328 89
imp 26329 440
imp 26330 89
imp 26331 89
imp 351 26332
imp 26333 89
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
all 26338
imp 26339 89
imp 7307 26340
all 26341
imp 26342 89
imp 7303 26343
imp 26344 89
imp 26345 89
imp 387 26346
imp 26347 89
imp 26348 89
all 26349
imp 26350 89
imp 26351 89
all 26352
imp 26353 89
imp 26354 119
imp 26324 26355
imp 26287 26356
all 26357
all 26358
all 26359
all 26360
= 184 7158
imp 26362 89
all 26363
imp 26364 89
imp 26365 2576
all 26366
all 26367
imp 24368 23579
all 26369
imp 26370 89
imp 24364 26371
imp 26372 89
imp 26373 89
imp 387 26374
imp 26375 89
imp 26376 89
all 26377
imp 26378 89
imp 26379 89
all 26380
imp 26381 89
= 388 24351
imp 26383 89
all 26384
imp 26385 89
+ 24356 127
= 17 26387
imp 26388 89
all 26389
imp 26390 89
imp 26391 89
imp 26386 26392
imp 26393 89
imp 866 5981
imp 26395 89
imp 26396 89
all 26397
imp 26398 89
imp 26399 440
imp 26400 89
imp 26401 89
imp 351 26402
imp 26403 89
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
all 26408
imp 26409 89
imp 24368 26410
all 26411
imp 26412 89
imp 26394 26413
imp 26414 89
imp 26415 89
imp 387 26416
imp 26417 89
imp 26418 89
all 26419
imp 26420 89
imp 26421 89
all 26422
imp 26423 89
imp 26424 119
imp 26382 26425
imp 26368 26426
all 26427
all 26428
all 26429
all 26430
all 26431
imp 2599 6235
all 26433
imp 26434 89
imp 2595 26435
imp 26436 89
imp 26437 89
imp 387 26438
imp 26439 89
imp 26440 89
all 26441
imp 26442 89
imp 26443 89
all 26444
imp 26445 89
imp 866 6189
imp 26447 89
imp 26448 89
all 26449
imp 26450 89
imp 26451 440
imp 26452 89
imp 26453 89
imp 351 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
imp 2599 26462
all 26463
imp 26464 89
imp 2625 26465
imp 26466 89
imp 26467 89
imp 387 26468
imp 26469 89
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
all 26474
imp 26475 89
imp 26476 119
imp 26446 26477
imp 2579 26478
all 26479
all 26480
all 26481
all 26482
all 26483
all 26484
= 6324 3001
imp 26486 89
all 26487
imp 26488 89
imp 26489 89
all 26490
imp 26491 89
imp 26492 536
imp 26493 89
imp 26494 89
all 26495
imp 26496 89
imp 207 26497
imp 26498 89
imp 488 26499
imp 26500 89
imp 26501 89
imp 932 26502
imp 26503 89
imp 26504 89
all 26505
imp 26506 89
imp 26507 440
imp 26508 89
imp 26509 89
imp 351 26510
imp 26511 89
imp 26512 89
all 26513
imp 26514 89
imp 26515 89
all 26516
imp 26517 89
imp 2599 26518
all 26519
imp 26520 89
imp 2595 26521
imp 26522 89
imp 26523 89
imp 387 26524
imp 26525 89
imp 26526 89
all 26527
imp 26528 89
imp 26529 89
all 26530
imp 26531 89
imp 866 26502
imp 26533 89
imp 26534 89
all 26535
imp 26536 89
imp 26537 440
imp 26538 89
imp 26539 89
imp 351 26540
imp 26541 89
imp 26542 89
all 26543
imp 26544 89
imp 26545 89
all 26546
imp 26547 89
imp 2599 26548
all 26549
imp 26550 89
imp 2625 26551
imp 26552 89
imp 26553 89
imp 387 26554
imp 26555 89
imp 26556 89
all 26557
imp 26558 89
imp 26559 89
all 26560
imp 26561 89
imp 26562 119
imp 26532 26563
imp 2579 26564
all 26565
all 26566
all 26567
all 26568
all 26569
all 26570
all 26571
spec 3089 489 4045
spec 26572 491 26573
spec 26485 2691 26574
spec 26432 671 26575
spec 26361 477 26576
spec 26272 412 26577
spec 26236 405 26578
spec 26179 5 26579
spec 26137 17 26580
= 5 5
imp 2562 26582
= 8325 17
imp 26584 89
all 26585
imp 26586 89
= 5 6
imp 26587 26588
imp 26589 89
imp 26583 26590
imp 26591 89
= 388 6082
imp 26593 89
all 26594
imp 26595 89
= 17 17
imp 12856 26597
= 17 183
imp 12862 26599
imp 26600 89
imp 26598 26601
imp 26602 89
imp 9911 3815
imp 26603 26604
imp 26596 26605
= 254 3718
imp 26607 89
all 26608
imp 26609 89
= 254 678
imp 26611 89
all 26612
imp 26613 89
imp 26614 21095
= 13322 142
imp 26616 89
all 26617
imp 26618 89
imp 26619 21101
imp 26620 89
imp 26615 26621
imp 26622 89
imp 3302 3627
imp 26623 26624
imp 26610 26625
all 26626
imp 25186 23783
all 26628
all 26629
spec 26630 5 4045
spec 26627 5 26631
spec 26606 1 26632
mp 26099 26633 4045
intro 4888
mp 26583 4045 26635
= 184 17
imp 26637 89
all 26638
imp 26639 89
spec 196 5 4045
imp 25155 3361
imp 12856 26642
spec 21370 412 21371
spec 26643 5 26644
subst 8085 412 3197 4045 8087
subst 3361 3197 412 26646 4045
mp 2562 26645 26647
mp 26587 26648 4045
mp 26640 26641 26649
intro 26650
dne 26651
intro 26652
mp 26589 26636 26653
intro 26654
mp 26592 26634 26655
mp 2684 26656 4045
intro 26657
intro 26658
gen 26659
gen 26660
mp 26103 26581 26661
mp 22793 26662 4045
mp 23319 26663 4045
subst 1116 5 17 26664 4888
= 493 22086
= 3664 22795
imp 26667 89
all 26668
imp 26669 89
+ 22800 405
= 491 26671
imp 26672 89
all 26673
imp 26674 89
imp 26675 89
imp 26670 26676
imp 26677 89
imp 3008 22361
imp 26679 89
imp 26680 89
all 26681
imp 26682 89
imp 207 26683
imp 26684 89
imp 22347 26685
imp 26686 89
+ 3504 510
+ 16010 512
= 26688 26689
imp 26690 89
all 26691
imp 26692 89
imp 26693 89
all 26694
imp 26695 89
imp 26696 22394
imp 26697 89
imp 26698 89
all 26699
imp 26700 89
imp 22372 26701
imp 26702 89
imp 22371 26703
imp 26704 89
imp 26696 22414
imp 26706 89
imp 26707 89
all 26708
imp 26709 89
imp 22372 26710
imp 26711 89
imp 1319 26712
imp 26713 89
imp 26714 1349
imp 26705 26715
+ 3219 1206
+ 3505 1208
= 26717 26718
imp 26719 89
all 26720
imp 26721 89
imp 26722 89
all 26723
imp 26724 89
imp 26725 22463
imp 26726 89
imp 26727 89
all 26728
imp 26729 89
imp 1450 26730
imp 26731 89
imp 1300 26732
imp 26733 89
imp 26725 22484
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
imp 1450 26739
imp 26740 89
imp 22473 26741
imp 26742 89
imp 26743 119
imp 26734 26744
all 26745
+ 3217 2370
= 26747 22498
imp 26748 89
all 26749
imp 26750 89
imp 26751 89
all 26752
imp 26753 89
imp 26754 7822
imp 26755 89
imp 26756 89
all 26757
imp 26758 89
imp 2369 26759
imp 26760 89
imp 7802 26761
imp 26762 89
imp 26754 2408
imp 26764 89
imp 26765 89
all 26766
imp 26767 89
imp 2369 26768
imp 26769 89
imp 2368 26770
imp 26771 89
imp 26772 119
imp 26763 26773
all 26774
all 26775
spec 2995 867 22528
spec 26776 489 26777
spec 26746 5 26778
spec 26716 255 26779
mp 3017 26780 4045
mp 26687 26781 4045
intro 26782
imp 16018 22550
imp 26784 89
imp 26785 89
all 26786
imp 26787 89
imp 207 26788
imp 26789 89
imp 22536 26790
imp 26791 89
= 4947 22873
imp 26793 89
all 26794
imp 26795 89
+ 22878 412
= 489 26797
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
imp 26796 26802
imp 26803 89
imp 22886 22572
imp 26804 26805
= 184 25293
imp 26807 89
all 26808
imp 26809 89
+ 25298 17
= 867 26811
imp 26812 89
all 26813
imp 26814 89
imp 26815 89
imp 26810 26816
imp 26817 89
imp 25306 119
imp 26818 26819
all 26820
spec 22620 2708 22641
spec 26821 650 26822
spec 26806 1 26823
mp 26678 26824 4045
mp 22808 26825 4045
subst 26792 650 1 26826 4045
mp 26687 26783 26827
intro 26828
subst 22664 405 2708 4045 4045
mp 26678 26829 26830
intro 26831
mp 3017 4045 4045
intro 26833
intro 26834
mp 22809 4045 26835
intro 26836
dne 26837
mp 3017 26832 26838
intro 26839
mp 22808 4045 4045
intro 26841
intro 26842
mp 22809 4045 26843
intro 26844
dne 26845
mp 22808 26840 26846
intro 26847
mp 22810 26848 4045
mp 22333 4045 26849
intro 26850
gen 26851
mp 22812 4045 26852
intro 26853
dne 26854
subst 755 1 142 26855 13034
spec 8148 17 8149
refl 161
law 26858
subst 22087 161 1482 26857 26859
subst 26666 142 1 26856 26860
subst 22089 17 5 26665 26861
subst 22087 59 127 22088 26862
intro 26863
mp 21595 26864 26054
intro 26865
mp 22813 26866 26062
intro 26867
mp 22815 26868 26070
intro 26869
mp 22793 26870 26078
intro 26871
mp 22818 26872 4045
mp 22085 4045 26873
intro 26874
gen 26875
mp 22820 4045 26876
intro 26877
dne 26878
mp 22084 4045 26879
intro 26880
gen 26881
mp 22823 23247 26882
intro 26883
dne 26884
mp 2786 4045 26885
intro 26886
mp 22782 26095 26887
intro 26888
dne 26889
intro 26890
intro 26891
intro 26892
intro 26893
intro 26894
intro 26895
gen 26896
gen 26897
gen 26898
gen 26899
gen 26900
gen 26901
gen 26902
gen 26903
gen 26904
intro 26905
gen 26906
mp 21465 22780 26907
gen 26908
gen 26909
mp 3350 21388 26910
intro 26911
= 184 2580
imp 26913 89
all 26914
imp 26915 89
imp 26916 2576
all 26917
all 26918
imp 13514 3034
all 26920
imp 26921 89
imp 13510 26922
imp 26923 89
imp 26924 89
imp 387 26925
imp 26926 89
imp 26927 89
all 26928
imp 26929 89
imp 26930 89
all 26931
imp 26932 89
= 388 13497
imp 26934 89
all 26935
imp 26936 89
+ 13502 127
= 17 26938
imp 26939 89
all 26940
imp 26941 89
imp 26942 89
imp 26937 26943
imp 26944 89
imp 13514 3064
all 26946
imp 26947 89
imp 26945 26948
imp 26949 89
imp 26950 89
imp 387 26951
imp 26952 89
imp 26953 89
all 26954
imp 26955 89
imp 26956 89
all 26957
imp 26958 89
imp 26959 119
imp 26933 26960
imp 26919 26961
all 26962
all 26963
all 26964
all 26965
all 26966
all 26967
imp 3087 26968
all 26969
imp 4493 2576
all 26971
all 26972
imp 404 970
all 26974
imp 26975 89
imp 4585 26976
imp 26977 89
imp 26978 89
imp 387 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
imp 26984 89
all 26985
imp 26986 89
imp 866 954
imp 26988 89
imp 26989 89
all 26990
imp 26991 89
imp 26992 440
imp 26993 89
imp 26994 89
imp 351 26995
imp 26996 89
imp 26997 89
all 26998
imp 26999 89
imp 27000 89
all 27001
imp 27002 89
imp 404 27003
all 27004
imp 27005 89
imp 400 27006
imp 27007 89
imp 27008 89
imp 387 27009
imp 27010 89
imp 27011 89
all 27012
imp 27013 89
imp 27014 89
all 27015
imp 27016 89
imp 27017 119
imp 26987 27018
imp 26973 27019
all 27020
all 27021
all 27022
all 27023
all 27024
all 27025
ind 3087
imp 2438 3018
imp 27028 89
imp 27029 89
all 27030
imp 27031 89
imp 27032 440
imp 27033 89
imp 27034 89
imp 351 27035
imp 27036 89
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
all 27041
imp 27042 89
imp 404 27043
all 27044
imp 27045 89
imp 400 27046
imp 27047 89
imp 27048 89
imp 387 27049
imp 27050 89
imp 27051 89
all 27052
imp 27053 89
imp 27054 89
all 27055
imp 27056 89
imp 27057 466
= 491 479
imp 27059 89
all 27060
imp 27061 89
imp 27062 89
imp 476 27063
imp 27064 89
imp 27065 16028
imp 27066 89
imp 27067 89
all 27068
imp 27069 89
imp 27070 440
imp 27071 89
imp 27072 89
imp 351 27073
imp 27074 89
imp 27075 89
all 27076
imp 27077 89
imp 27078 89
all 27079
imp 27080 89
imp 404 27081
all 27082
imp 27083 89
imp 400 27084
imp 27085 89
imp 27086 89
imp 387 27087
imp 27088 89
imp 27089 89
all 27090
imp 27091 89
imp 27092 89
all 27093
imp 27094 89
imp 27095 466
all 27096
imp 486 3523
imp 27098 89
imp 27099 89
all 27100
imp 27101 89
imp 27102 440
imp 27103 89
imp 27104 89
imp 351 27105
imp 27106 89
imp 27107 89
all 27108
imp 27109 89
imp 27110 89
all 27111
imp 27112 89
imp 404 27113
all 27114
imp 27115 89
imp 400 27116
imp 27117 89
imp 27118 89
imp 387 27119
imp 27120 89
imp 27121 89
all 27122
imp 27123 89
imp 27124 89
all 27125
imp 27126 89
imp 27127 466
all 27128
all 27129
= 3218 494
imp 27131 89
all 27132
imp 27133 89
imp 27134 89
all 27135
imp 27136 89
imp 27137 536
imp 27138 89
imp 27139 89
all 27140
imp 27141 89
imp 207 27142
imp 27143 89
imp 488 27144
imp 27145 89
imp 27146 89
imp 486 27147
imp 27148 89
imp 27149 89
all 27150
imp 27151 89
imp 27152 440
imp 27153 89
imp 27154 89
imp 351 27155
imp 27156 89
imp 27157 89
all 27158
imp 27159 89
imp 27160 89
all 27161
imp 27162 89
imp 404 27163
all 27164
imp 27165 89
imp 400 27166
imp 27167 89
imp 27168 89
imp 387 27169
imp 27170 89
imp 27171 89
all 27172
imp 27173 89
imp 27174 89
all 27175
imp 27176 89
imp 27177 466
all 27178
all 27179
all 27180
spec 581 405 4045
spec 27181 650 27182
spec 27130 127 27183
spec 27097 17 27184
spec 27058 1 27185
mp 27017 27186 4045
subst 755 1 51 27187 13034
imp 3302 3018
imp 27189 89
imp 27190 89
all 27191
imp 27192 89
imp 27193 440
imp 27194 89
imp 27195 89
imp 351 27196
imp 27197 89
imp 27198 89
all 27199
imp 27200 89
imp 27201 89
all 27202
imp 27203 89
imp 404 27204
all 27205
imp 27206 89
imp 400 27207
imp 27208 89
imp 27209 89
imp 387 27210
imp 27211 89
imp 27212 89
all 27213
imp 27214 89
imp 27215 89
all 27216
imp 27217 89
imp 27218 466
imp 16178 16028
imp 27220 89
imp 27221 89
all 27222
imp 27223 89
imp 27224 440
imp 27225 89
imp 27226 89
imp 351 27227
imp 27228 89
imp 27229 89
all 27230
imp 27231 89
imp 27232 89
all 27233
imp 27234 89
imp 404 27235
all 27236
imp 27237 89
imp 400 27238
imp 27239 89
imp 27240 89
imp 387 27241
imp 27242 89
imp 27243 89
all 27244
imp 27245 89
imp 27246 89
all 27247
imp 27248 89
imp 27249 466
all 27250
spec 27130 255 27183
spec 27251 142 27252
spec 27219 5 27253
mp 26987 27254 4045
subst 1349 51 1 27188 27255
intro 27256
intro 27257
intro 27258
gen 27259
gen 27260
gen 27261
gen 27262
gen 27263
gen 27264
mp 27026 27027 27265
* 4948 412
s 27267
= 7 27268
imp 27269 89
all 27270
imp 27271 89
* 1 27268
+ 27273 5
= 477 27274
imp 27275 89
all 27276
imp 27277 89
imp 27278 89
imp 27272 27279
imp 27280 89
imp 27281 887
imp 27282 89
imp 27283 89
all 27284
imp 27285 89
imp 27286 21596
imp 27287 89
imp 27288 89
imp 3553 27289
imp 27290 89
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
all 27295
= 388 13643
imp 27297 89
all 27298
imp 27299 89
+ 13648 127
= 17 27301
imp 27302 89
all 27303
imp 27304 89
imp 27305 89
imp 27300 27306
imp 27307 89
imp 3302 16028
imp 27309 89
imp 27310 89
all 27311
imp 27312 89
imp 27313 440
imp 27314 89
imp 27315 89
imp 351 27316
imp 27317 89
imp 27318 89
all 27319
imp 27320 89
imp 27321 89
all 27322
imp 27323 89
imp 13660 27324
all 27325
imp 27326 89
imp 27308 27327
imp 27328 89
imp 27329 89
imp 387 27330
imp 27331 89
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
all 27336
imp 27337 89
imp 3287 3254
all 27339
imp 27340 89
imp 5510 27341
imp 27342 89
imp 27343 89
imp 387 27344
imp 27345 89
imp 27346 89
all 27347
imp 27348 89
imp 27349 89
all 27350
imp 27351 89
imp 16612 2458
imp 27353 89
imp 27354 89
all 27355
imp 27356 89
imp 27357 729
imp 27358 89
imp 27359 89
imp 27352 27360
imp 27361 89
imp 27362 89
all 27363
imp 27364 89
imp 27365 89
all 27366
imp 27367 89
imp 27338 27368
imp 609 3539
all 27370
imp 27371 89
imp 605 27372
imp 27373 89
imp 27374 89
imp 387 27375
imp 27376 89
imp 27377 89
all 27378
imp 27379 89
imp 27380 89
all 27381
imp 27382 89
imp 670 16911
all 27384
imp 27385 89
imp 666 27386
imp 27387 89
imp 27388 89
imp 387 27389
imp 27390 89
imp 27391 89
all 27392
imp 27393 89
imp 27394 89
all 27395
imp 27396 89
* 256 671
s 27398
= 7 27399
imp 27400 89
all 27401
imp 27402 89
* 1 27399
+ 27404 5
= 678 27405
imp 27406 89
all 27407
imp 27408 89
imp 27409 89
imp 27403 27410
imp 27411 89
imp 27412 954
imp 27413 89
imp 27414 89
all 27415
imp 27416 89
imp 27417 729
imp 27418 89
imp 27419 89
imp 27397 27420
imp 27421 89
imp 27422 89
all 27423
imp 27424 89
imp 27425 89
all 27426
imp 27427 89
imp 27383 27428
all 27429
= 935 859
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
imp 857 27435
imp 27436 89
imp 27437 3238
imp 27438 89
imp 27439 89
all 27440
imp 27441 89
imp 27442 440
imp 27443 89
imp 27444 89
imp 351 27445
imp 27446 89
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
imp 609 27453
all 27454
imp 27455 89
imp 605 27456
imp 27457 89
imp 27458 89
imp 387 27459
imp 27460 89
imp 27461 89
all 27462
imp 27463 89
imp 27464 89
all 27465
imp 27466 89
= 2998 925
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
imp 923 27472
imp 27473 89
imp 27474 16956
imp 27475 89
imp 27476 89
all 27477
imp 27478 89
imp 27479 440
imp 27480 89
imp 27481 89
imp 351 27482
imp 27483 89
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
all 27488
imp 27489 89
imp 670 27490
all 27491
imp 27492 89
imp 666 27493
imp 27494 89
imp 27495 89
imp 387 27496
imp 27497 89
imp 27498 89
all 27499
imp 27500 89
imp 27501 89
all 27502
imp 27503 89
= 491 992
imp 27505 89
all 27506
imp 27507 89
imp 27508 89
imp 990 27509
imp 27510 89
imp 27511 3018
imp 27512 89
imp 27513 89
all 27514
imp 27515 89
imp 27516 729
imp 27517 89
imp 27518 89
imp 27504 27519
imp 27520 89
imp 27521 89
all 27522
imp 27523 89
imp 27524 89
all 27525
imp 27526 89
imp 27467 27527
all 27528
all 27529
imp 866 16230
imp 27531 89
imp 27532 89
all 27533
imp 27534 89
imp 27535 440
imp 27536 89
imp 27537 89
imp 351 27538
imp 27539 89
imp 27540 89
all 27541
imp 27542 89
imp 27543 89
all 27544
imp 27545 89
imp 609 27546
all 27547
imp 27548 89
imp 605 27549
imp 27550 89
imp 27551 89
imp 387 27552
imp 27553 89
imp 27554 89
all 27555
imp 27556 89
imp 27557 89
all 27558
imp 27559 89
imp 932 4543
imp 27561 89
imp 27562 89
all 27563
imp 27564 89
imp 27565 440
imp 27566 89
imp 27567 89
imp 351 27568
imp 27569 89
imp 27570 89
all 27571
imp 27572 89
imp 27573 89
all 27574
imp 27575 89
imp 670 27576
all 27577
imp 27578 89
imp 666 27579
imp 27580 89
imp 27581 89
imp 387 27582
imp 27583 89
imp 27584 89
all 27585
imp 27586 89
imp 27587 89
all 27588
imp 27589 89
imp 999 16028
imp 27591 89
imp 27592 89
all 27593
imp 27594 89
imp 27595 729
imp 27596 89
imp 27597 89
imp 27590 27598
imp 27599 89
imp 27600 89
all 27601
imp 27602 89
imp 27603 89
all 27604
imp 27605 89
imp 27560 27606
all 27607
all 27608
all 27609
= 16264 870
imp 27611 89
all 27612
imp 27613 89
imp 27614 89
all 27615
imp 27616 89
imp 27617 536
imp 27618 89
imp 27619 89
all 27620
imp 27621 89
imp 207 27622
imp 27623 89
imp 488 27624
imp 27625 89
imp 27626 89
imp 866 27627
imp 27628 89
imp 27629 89
all 27630
imp 27631 89
imp 27632 440
imp 27633 89
imp 27634 89
imp 351 27635
imp 27636 89
imp 27637 89
all 27638
imp 27639 89
imp 27640 89
all 27641
imp 27642 89
imp 609 27643
all 27644
imp 27645 89
imp 605 27646
imp 27647 89
imp 27648 89
imp 387 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
= 3869 937
imp 27658 89
all 27659
imp 27660 89
imp 27661 89
all 27662
imp 27663 89
imp 27664 536
imp 27665 89
imp 27666 89
all 27667
imp 27668 89
imp 207 27669
imp 27670 89
imp 488 27671
imp 27672 89
imp 27673 89
imp 932 27674
imp 27675 89
imp 27676 89
all 27677
imp 27678 89
imp 27679 440
imp 27680 89
imp 27681 89
imp 351 27682
imp 27683 89
imp 27684 89
all 27685
imp 27686 89
imp 27687 89
all 27688
imp 27689 89
imp 670 27690
all 27691
imp 27692 89
imp 666 27693
imp 27694 89
imp 27695 89
imp 387 27696
imp 27697 89
imp 27698 89
all 27699
imp 27700 89
imp 27701 89
all 27702
imp 27703 89
= 3503 1002
imp 27705 89
all 27706
imp 27707 89
imp 27708 89
all 27709
imp 27710 89
imp 27711 536
imp 27712 89
imp 27713 89
all 27714
imp 27715 89
imp 207 27716
imp 27717 89
imp 488 27718
imp 27719 89
imp 27720 89
imp 999 27721
imp 27722 89
imp 27723 89
all 27724
imp 27725 89
imp 27726 729
imp 27727 89
imp 27728 89
imp 27704 27729
imp 27730 89
imp 27731 89
all 27732
imp 27733 89
imp 27734 89
all 27735
imp 27736 89
imp 27657 27737
all 27738
all 27739
all 27740
all 27741
spec 1041 412 4045
spec 27742 405 27743
spec 27610 255 27744
spec 27530 142 27745
spec 27430 650 27746
spec 27369 5 27747
mp 26933 27748 4045
imp 3502 16230
imp 27750 89
imp 27751 89
all 27752
imp 27753 89
imp 27754 440
imp 27755 89
imp 27756 89
imp 351 27757
imp 27758 89
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
all 27763
imp 27764 89
imp 5638 27765
all 27766
imp 27767 89
imp 5704 27768
imp 27769 89
imp 27770 89
imp 387 27771
imp 27772 89
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
all 27777
imp 27778 89
* 2708 412
s 27780
= 7 27781
imp 27782 89
all 27783
imp 27784 89
* 1 27781
+ 27786 5
= 477 27787
imp 27788 89
all 27789
imp 27790 89
imp 27791 89
imp 27785 27792
imp 27793 89
imp 27794 954
imp 27795 89
imp 27796 89
all 27797
imp 27798 89
imp 27799 16614
imp 27800 89
imp 27801 89
imp 27779 27802
imp 27803 89
imp 27804 89
all 27805
imp 27806 89
imp 27807 89
all 27808
imp 2712 3581
all 27810
imp 27811 89
imp 15939 27812
imp 27813 89
imp 27814 89
imp 387 27815
imp 27816 89
imp 27817 89
all 27818
imp 27819 89
imp 27820 89
all 27821
imp 27822 89
imp 5861 23305
all 27824
imp 27825 89
imp 5945 27826
imp 27827 89
imp 27828 89
imp 387 27829
imp 27830 89
imp 27831 89
all 27832
imp 27833 89
imp 27834 89
all 27835
imp 27836 89
* 3197 477
s 27838
= 7 27839
imp 27840 89
all 27841
imp 27842 89
* 1 27839
+ 27844 5
= 671 27845
imp 27846 89
all 27847
imp 27848 89
imp 27849 89
imp 27843 27850
imp 27851 89
imp 27852 3018
imp 27853 89
imp 27854 89
all 27855
imp 27856 89
imp 27857 729
imp 27858 89
imp 27859 89
imp 27837 27860
imp 27861 89
imp 27862 89
all 27863
imp 27864 89
imp 27865 89
all 27866
imp 27867 89
imp 21448 27868
imp 609 27765
all 27870
imp 27871 89
imp 605 27872
imp 27873 89
imp 27874 89
imp 387 27875
imp 27876 89
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
all 27881
imp 27882 89
imp 670 23347
all 27884
imp 27885 89
imp 666 27886
imp 27887 89
imp 27888 89
imp 387 27889
imp 27890 89
imp 27891 89
all 27892
imp 27893 89
imp 27894 89
all 27895
imp 27896 89
imp 27412 16028
imp 27898 89
imp 27899 89
all 27900
imp 27901 89
imp 27902 729
imp 27903 89
imp 27904 89
imp 27897 27905
imp 27906 89
imp 27907 89
all 27908
imp 27909 89
imp 27910 89
all 27911
imp 27912 89
imp 27883 27913
all 27914
imp 27437 16956
imp 27916 89
imp 27917 89
all 27918
imp 27919 89
imp 27920 440
imp 27921 89
imp 27922 89
imp 351 27923
imp 27924 89
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
all 27929
imp 27930 89
imp 609 27931
all 27932
imp 27933 89
imp 605 27934
imp 27935 89
imp 27936 89
imp 387 27937
imp 27938 89
imp 27939 89
all 27940
imp 27941 89
imp 27942 89
all 27943
imp 27944 89
imp 27474 3889
imp 27946 89
imp 27947 89
all 27948
imp 27949 89
imp 27950 440
imp 27951 89
imp 27952 89
imp 351 27953
imp 27954 89
imp 27955 89
all 27956
imp 27957 89
imp 27958 89
all 27959
imp 27960 89
imp 670 27961
all 27962
imp 27963 89
imp 666 27964
imp 27965 89
imp 27966 89
imp 387 27967
imp 27968 89
imp 27969 89
all 27970
imp 27971 89
imp 27972 89
all 27973
imp 27974 89
imp 27511 3523
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
imp 27980 729
imp 27981 89
imp 27982 89
imp 27975 27983
imp 27984 89
imp 27985 89
all 27986
imp 27987 89
imp 27988 89
all 27989
imp 27990 89
imp 27945 27991
all 27992
all 27993
spec 21944 255 22078
spec 27994 142 27995
spec 27915 412 27996
spec 27869 17 27997
mp 27823 27998 4045
= 1333 1
= 23765 69
= 3717 5621
imp 28002 89
all 28003
imp 28004 89
+ 5626 650
= 17 28006
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
imp 28005 28011
imp 28012 89
imp 5638 16911
all 28014
imp 28015 89
imp 28013 28016
imp 28017 89
imp 28018 89
imp 387 28019
imp 28020 89
imp 28021 89
all 28022
imp 28023 89
imp 28024 89
all 28025
imp 28026 89
imp 3418 3174
imp 5597 28028
all 28029
all 28030
imp 5811 26100
all 28032
all 28033
= 3664 5844
imp 28035 89
all 28036
imp 28037 89
+ 5849 405
= 17 28039
imp 28040 89
all 28041
imp 28042 89
imp 28043 89
imp 28038 28044
imp 28045 89
imp 5861 16972
all 28047
imp 28048 89
imp 28046 28049
imp 28050 89
imp 28051 89
imp 387 28052
imp 28053 89
imp 28054 89
all 28055
imp 28056 89
imp 28057 89
all 28058
imp 28059 89
imp 7892 27826
imp 28061 89
imp 28062 89
imp 387 28063
imp 28064 89
imp 28065 89
all 28066
imp 28067 89
imp 28068 89
all 28069
imp 28070 89
= 142 1
imp 28071 28072
imp 28060 28073
imp 28034 28074
imp 6062 26108
all 28076
all 28077
imp 6101 23347
all 28079
imp 28080 89
imp 14289 28081
imp 28082 89
imp 28083 89
imp 387 28084
imp 28085 89
imp 28086 89
all 28087
imp 28088 89
imp 28089 89
all 28090
imp 28091 89
imp 28092 119
imp 16853 28093
imp 28078 28094
all 28095
= 489 2568
imp 28097 89
all 28098
imp 28099 89
imp 28100 89
imp 2566 28101
imp 28102 89
imp 28103 3627
imp 3635 28104
all 28105
all 28106
= 2998 859
imp 28108 89
all 28109
imp 28110 89
imp 28111 89
imp 857 28112
imp 28113 89
imp 28114 3889
imp 28115 89
imp 28116 89
all 28117
imp 28118 89
imp 28119 440
imp 28120 89
imp 28121 89
imp 351 28122
imp 28123 89
imp 28124 89
all 28125
imp 28126 89
imp 28127 89
all 28128
imp 28129 89
imp 3737 28130
all 28131
imp 28132 89
imp 14388 28133
imp 28134 89
imp 28135 89
imp 387 28136
imp 28137 89
imp 28138 89
all 28139
imp 28140 89
imp 28141 89
all 28142
imp 28143 89
imp 28144 119
imp 17000 28145
imp 28107 28146
all 28147
all 28148
imp 2575 4938
imp 6419 28150
all 28151
all 28152
imp 6441 17062
all 28154
imp 28155 89
imp 6467 28156
imp 28157 89
imp 28158 89
imp 387 28159
imp 28160 89
imp 28161 89
all 28162
imp 28163 89
imp 28164 89
all 28165
imp 28166 89
imp 6441 17225
all 28168
imp 28169 89
imp 23974 28170
imp 28171 89
imp 28172 89
imp 387 28173
imp 28174 89
imp 28175 89
all 28176
imp 28177 89
imp 28178 89
all 28179
imp 28180 89
imp 28181 119
imp 28167 28182
imp 28153 28183
all 28184
all 28185
all 28186
= 184 3504
imp 28188 89
all 28189
imp 28190 89
= 2998 1919
imp 28192 89
all 28193
imp 28194 89
imp 28195 89
imp 1917 28196
imp 28197 89
imp 2575 28198
imp 28191 28199
all 28200
all 28201
imp 6888 17169
all 28203
imp 28204 89
imp 6884 28205
imp 28206 89
imp 28207 89
imp 387 28208
imp 28209 89
imp 28210 89
all 28211
imp 28212 89
imp 28213 89
all 28214
imp 28215 89
imp 6888 23549
all 28217
imp 28218 89
imp 24124 28219
imp 28220 89
imp 28221 89
imp 387 28222
imp 28223 89
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
all 28228
imp 28229 89
imp 28230 119
imp 28216 28231
imp 28202 28232
all 28233
all 28234
all 28235
all 28236
= 184 3219
imp 28238 89
all 28239
imp 28240 89
imp 28241 2576
all 28242
all 28243
imp 6983 17255
all 28245
imp 28246 89
imp 6979 28247
imp 28248 89
imp 28249 89
imp 387 28250
imp 28251 89
imp 28252 89
all 28253
imp 28254 89
imp 28255 89
all 28256
imp 28257 89
imp 6983 26340
all 28259
imp 28260 89
imp 24269 28261
imp 28262 89
imp 28263 89
imp 387 28264
imp 28265 89
imp 28266 89
all 28267
imp 28268 89
imp 28269 89
all 28270
imp 28271 89
imp 28272 119
imp 28258 28273
imp 28244 28274
all 28275
all 28276
all 28277
all 28278
all 28279
spec 28280 477 4045
spec 28237 412 28281
spec 28187 405 28282
spec 28149 650 28283
spec 28096 127 28284
spec 28075 5 28285
= 388 5842
imp 28287 89
all 28288
imp 28289 89
imp 687 2727
imp 28290 28291
spec 26110 5 4045
spec 28292 1 28293
= 13626 3197
imp 28295 89
all 28296
imp 28297 89
= 13742 5
imp 28299 89
all 28300
imp 28301 89
imp 28302 3361
imp 13740 28303
spec 21370 491 21371
spec 28304 2708 28305
mp 5597 28306 4045
spec 117 491 4045
mp 28298 28307 28308
mp 20978 28294 28309
mp 3418 28310 4045
intro 28311
intro 28312
gen 28313
gen 28314
mp 28031 28286 28315
mp 28027 28316 4045
mp 27779 28317 4045
subst 4150 127 5 28318 6778
= 70 69
imp 944 25320
imp 28321 89
imp 28322 89
all 28323
imp 28324 89
imp 207 28325
imp 28326 89
imp 25307 28327
imp 28328 89
imp 28329 89
imp 16679 28330
imp 28331 89
imp 28332 89
all 28333
imp 3008 15646
imp 28335 89
imp 28336 89
all 28337
imp 28338 89
imp 207 28339
imp 28340 89
imp 15635 28341
imp 28342 89
imp 28343 89
imp 27852 28344
imp 28345 89
imp 28346 89
all 28347
* 3197 678
s 28349
= 7 28350
imp 28351 89
all 28352
imp 28353 89
* 1 28350
+ 28355 5
= 491 28356
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
imp 28354 28361
imp 28362 89
imp 22381 25395
imp 28364 89
imp 28365 89
all 28366
imp 28367 89
imp 22372 28368
imp 28369 89
imp 25383 28370
imp 28371 89
imp 22434 25425
imp 28373 89
imp 28374 89
all 28375
imp 28376 89
imp 1450 28377
imp 28378 89
imp 25405 28379
imp 28380 89
imp 22493 22756
imp 28381 28382
+ 3505 2372
= 22497 28384
imp 28385 89
all 28386
imp 28387 89
imp 28388 89
all 28389
imp 28390 89
imp 28391 7822
imp 28392 89
imp 28393 89
all 28394
imp 28395 89
imp 2369 28396
imp 28397 89
imp 7802 28398
imp 28399 89
imp 28391 2408
imp 28401 89
imp 28402 89
all 28403
imp 28404 89
imp 2369 28405
imp 28406 89
imp 2368 28407
imp 28408 89
imp 28409 119
imp 28400 28410
all 28411
+ 3217 2382
= 28413 2922
imp 28414 89
all 28415
imp 28416 89
imp 28417 89
all 28418
imp 28419 89
imp 28420 2960
imp 28421 89
imp 28422 89
all 28423
imp 28424 89
imp 2919 28425
imp 28426 89
imp 2918 28427
imp 28428 89
imp 28420 2981
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
imp 2919 28434
imp 28435 89
imp 2970 28436
imp 28437 89
imp 28438 119
imp 28429 28439
all 28440
all 28441
spec 25566 867 25567
spec 28442 489 28443
spec 28412 142 28444
spec 28383 17 28445
mp 28372 28446 4045
mp 22403 28447 4045
intro 28448
imp 16018 25320
imp 28450 89
imp 28451 89
all 28452
imp 28453 89
imp 207 28454
imp 28455 89
imp 25307 28456
imp 28457 89
= 184 28350
imp 28459 89
all 28460
imp 28461 89
+ 28355 17
= 491 28463
imp 28464 89
all 28465
imp 28466 89
imp 28467 89
imp 28462 28468
imp 28469 89
= 184 16855
imp 28471 89
all 28472
imp 28473 89
+ 16860 17
= 489 28475
imp 28476 89
all 28477
imp 28478 89
imp 28479 89
imp 28474 28480
imp 28481 89
imp 16868 119
imp 28482 28483
all 20822
spec 22620 491 22641
spec 28485 1 28486
spec 28484 5 28487
mp 28363 28488 4045
mp 28470 28489 4045
subst 28458 1 5 28490 4045
mp 22403 28449 28491
intro 28492
= 9374 3197
imp 28494 89
all 28495
imp 28496 89
= 8956 5842
imp 28498 89
all 28499
imp 28500 89
* 5842 671
s 28502
= 7 28503
imp 28504 89
all 28505
imp 28506 89
* 1 28503
+ 28508 5
= 678 28509
imp 28510 89
all 28511
imp 28512 89
imp 28513 89
imp 28507 28514
imp 28515 89
imp 28516 16868
imp 28501 28517
spec 26110 491 4045
spec 28518 1 28519
spec 107 2708 4045
mp 28497 28520 28521
mp 27852 28522 4045
mp 28363 28493 28523
intro 28524
mp 28343 4045 4045
intro 28526
intro 28527
mp 28345 4045 28528
intro 28529
dne 28530
mp 28343 28525 28531
intro 28532
mp 27852 4045 4045
intro 28534
intro 28535
mp 28345 4045 28536
intro 28537
dne 28538
mp 27852 28533 28539
intro 28540
mp 28346 28541 4045
mp 25349 4045 28542
intro 28543
gen 28544
mp 28348 4045 28545
intro 28546
dne 28547
intro 28548
mp 28329 4045 4045
intro 28550
intro 28551
mp 28331 4045 28552
intro 28553
dne 28554
mp 28329 28549 28555
intro 28556
mp 16679 4045 4045
intro 28558
intro 28559
mp 28331 4045 28560
intro 28561
dne 28562
mp 16679 28557 28563
intro 28564
mp 28332 28565 4045
mp 1348 4045 28566
intro 28567
gen 28568
mp 28334 4045 28569
intro 28570
dne 28571
subst 1093 17 1 28572 6787
refl 59
law 28574
subst 28320 1 17 28573 28575
subst 28001 5 127 28319 28576
subst 28000 59 142 23764 28577
subst 8162 1301 255 23760 28578
intro 28579
mp 27800 4045 20990
intro 28581
dne 28582
mp 16613 28580 28583
intro 28584
mp 27799 4045 4045
intro 28586
intro 28587
mp 27800 4045 28588
intro 28589
dne 28590
mp 27799 28585 28591
intro 28592
mp 27801 4045 4045
intro 28594
intro 28595
mp 27803 4045 28596
intro 28597
dne 28598
mp 27801 28593 28599
intro 28600
mp 27779 4045 4045
intro 28602
intro 28603
mp 27803 4045 28604
intro 28605
dne 28606
mp 27779 28601 28607
intro 28608
mp 27804 28609 4045
mp 17430 4045 28610
intro 28611
gen 28612
mp 27806 4045 28613
intro 28614
dne 28615
mp 17429 4045 28616
intro 28617
gen 28618
mp 27809 27999 28619
intro 28620
dne 28621
intro 28622
mp 27287 4045 22708
intro 28624
dne 28625
mp 21595 28623 28626
intro 28627
mp 27286 4045 4045
intro 28629
intro 28630
mp 27287 4045 28631
intro 28632
dne 28633
mp 27286 28628 28634
intro 28635
mp 27288 4045 4045
intro 28637
intro 28638
mp 27290 4045 28639
intro 28640
dne 28641
mp 27288 28636 28642
intro 28643
mp 3553 4045 4045
intro 28645
intro 28646
mp 27290 4045 28647
intro 28648
dne 28649
mp 3553 28644 28650
intro 28651
mp 27291 28652 4045
mp 16823 4045 28653
intro 28654
gen 28655
mp 27293 4045 28656
intro 28657
dne 28658
mp 37 4045 28659
intro 28660
gen 28661
mp 27296 27749 28662
intro 28663
dne 28664
intro 28665
intro 28666
intro 28667
gen 28668
gen 28669
gen 28670
gen 28671
gen 28672
gen 28673
intro 28674
gen 28675
mp 26970 27266 28676
gen 28677
gen 28678
mp 3090 26912 28679
intro 28680
mp 2966 4045 4045
intro 28682
intro 28683
mp 2968 4045 28684
intro 28685
dne 28686
mp 2919 28687 4045
+ 405 2936
+ 650 17
+ 28690 2938
= 28689 28691
imp 28692 89
all 28693
imp 28694 89
imp 28695 89
all 28696
imp 28697 89
imp 28698 25531
imp 28699 89
imp 28700 89
all 28701
imp 28702 89
imp 25498 28703
imp 28704 89
imp 25497 28705
mp 28704 4045 4045
intro 28707
intro 28708
mp 28706 4045 28709
intro 28710
dne 28711
mp 25498 28712 4045
= 2384 17
imp 28714 89
all 28715
imp 28716 89
imp 28717 1386
imp 28717 89
+ 142 8799
= 25509 28720
imp 28721 89
all 28722
imp 28723 89
imp 28724 89
all 28725
imp 28726 89
imp 28727 89
all 28728
imp 28729 89
imp 28730 3121
imp 28730 89
imp 28732 3123
imp 28733 89
imp 28731 28734
imp 28735 89
imp 28719 28736
imp 28737 89
imp 28718 28738
imp 28739 89
+ 127 2936
+ 17 2938
= 28741 28742
imp 28743 89
all 28744
imp 28745 89
imp 28746 89
all 28747
imp 28748 89
+ 142 8792
= 28750 25510
imp 28751 89
all 28752
imp 28753 89
imp 28754 89
all 28755
imp 28756 89
= 2938 127
imp 28758 89
all 28759
imp 28760 89
imp 28761 2917
imp 28761 89
+ 509 8782
+ 255 8083
= 28764 28765
imp 28766 89
all 28767
imp 28768 89
imp 28769 89
all 28770
imp 28771 89
imp 28772 89
all 28773
imp 28774 89
imp 28775 25309
imp 28775 89
imp 28777 25311
imp 28778 89
imp 28776 28779
imp 28780 89
imp 28763 28781
imp 28782 89
imp 28762 28783
imp 28784 89
= 2938 17
imp 28786 89
all 28787
imp 28788 89
imp 28789 206
imp 28789 89
+ 142 8083
= 28764 28792
imp 28793 89
all 28794
imp 28795 89
imp 28796 89
all 28797
imp 28798 89
imp 28799 89
all 28800
imp 28801 89
imp 28802 466
imp 28802 89
imp 28804 2343
imp 28805 89
imp 28803 28806
imp 28807 89
imp 28791 28808
imp 28809 89
imp 28790 28810
imp 28811 89
imp 28812 28072
imp 28785 28813
imp 28757 28814
+ 255 8782
= 28816 28792
imp 28817 89
all 28818
imp 28819 89
imp 28820 89
all 28821
imp 28822 89
= 8799 142
imp 28824 89
all 28825
imp 28826 89
imp 28827 487
imp 28827 89
+ 650 14966
= 23805 28830
imp 28831 89
all 28832
imp 28833 89
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
imp 28840 2396
imp 28840 89
imp 28842 2399
imp 28843 89
imp 28841 28844
imp 28845 89
imp 28829 28846
imp 28847 89
imp 28828 28848
imp 28849 89
= 8799 127
imp 28851 89
all 28852
imp 28853 89
imp 28854 206
imp 28854 89
+ 255 14966
= 23805 28857
imp 28858 89
all 28859
imp 28860 89
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 28867 466
imp 28867 89
imp 28869 2343
imp 28870 89
imp 28868 28871
imp 28872 89
imp 28856 28873
imp 28874 89
imp 28855 28875
imp 28876 89
imp 28877 119
imp 28850 28878
imp 28823 28879
all 28880
+ 650 8136
+ 142 14966
= 28882 28883
imp 28884 89
all 28885
imp 28886 89
imp 28887 89
all 28888
imp 28889 89
= 8083 255
imp 28891 89
all 28892
imp 28893 89
imp 28894 487
imp 28894 89
+ 405 13186
= 23893 28897
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
all 28902
imp 28903 89
imp 28904 89
all 28905
imp 28906 89
imp 28907 2396
imp 28907 89
imp 28909 2399
imp 28910 89
imp 28908 28911
imp 28912 89
imp 28896 28913
imp 28914 89
imp 28895 28915
imp 28916 89
= 8083 127
imp 28918 89
all 28919
imp 28920 89
imp 28921 206
imp 28921 89
+ 255 13186
= 23893 28924
imp 28925 89
all 28926
imp 28927 89
imp 28928 89
all 28929
imp 28930 89
imp 28931 89
all 28932
imp 28933 89
imp 28934 466
imp 28934 89
imp 28936 2343
imp 28937 89
imp 28935 28938
imp 28939 89
imp 28923 28940
imp 28941 89
imp 28922 28942
imp 28943 89
imp 28944 119
imp 28917 28945
imp 28890 28946
all 28947
all 28948
+ 255 23892
+ 142 13186
= 28950 28951
imp 28952 89
all 28953
imp 28954 89
imp 28955 89
all 28956
imp 28957 89
= 14966 142
imp 28959 89
all 28960
imp 28961 89
imp 28962 487
imp 28962 89
+ 650 13177
= 24029 28965
imp 28966 89
all 28967
imp 28968 89
imp 28969 89
all 28970
imp 28971 89
imp 28972 89
all 28973
imp 28974 89
imp 28975 2396
imp 28975 89
imp 28977 2399
imp 28978 89
imp 28976 28979
imp 28980 89
imp 28964 28981
imp 28982 89
imp 28963 28983
imp 28984 89
= 14966 127
imp 28986 89
all 28987
imp 28988 89
imp 28989 206
imp 28989 89
+ 255 13177
= 24029 28992
imp 28993 89
all 28994
imp 28995 89
imp 28996 89
all 28997
imp 28998 89
imp 28999 89
all 29000
imp 29001 89
imp 29002 466
imp 29002 89
imp 29004 2343
imp 29005 89
imp 29003 29006
imp 29007 89
imp 28991 29008
imp 29009 89
imp 28990 29010
imp 29011 89
imp 29012 119
imp 28985 29013
imp 28958 29014
all 29015
all 29016
all 29017
spec 2899 650 4045
spec 29018 5 29019
spec 28949 1 29020
spec 28881 127 29021
spec 28815 17 29022
+ 650 127
+ 29024 2936
= 29025 28691
imp 29026 89
all 29027
imp 29028 89
imp 29029 89
all 29030
imp 29031 89
+ 2901 8792
+ 2903 8799
= 29033 29034
imp 29035 89
all 29036
imp 29037 89
imp 29038 89
all 29039
imp 29040 89
imp 29041 28757
+ 17 255
+ 29043 8782
+ 2903 8083
= 29044 29045
imp 29046 89
all 29047
imp 29048 89
imp 29049 89
all 29050
imp 29051 89
+ 127 8083
= 28816 29053
imp 29054 89
all 29055
imp 29056 89
imp 29057 89
all 29058
imp 29059 89
imp 29052 29060
all 29061
+ 2901 8136
+ 2903 14966
= 29063 29064
imp 29065 89
all 29066
imp 29067 89
imp 29068 89
all 29069
imp 29070 89
+ 142 8136
= 29072 23806
imp 29073 89
all 29074
imp 29075 89
imp 29076 89
all 29077
imp 29078 89
imp 29071 29079
all 29080
all 29081
spec 2915 650 4045
spec 29082 5 29083
spec 29062 1 29084
spec 29042 142 29085
+ 405 2938
= 29025 29087
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
all 29092
imp 29093 89
+ 405 142
+ 29095 8792
+ 412 8799
= 29096 29097
imp 29098 89
all 29099
imp 29100 89
imp 29101 89
all 29102
imp 29103 89
+ 412 8792
+ 17 8799
= 29105 29106
imp 29107 89
all 29108
imp 29109 89
imp 29110 89
all 29111
imp 29112 89
= 29096 29106
imp 29114 89
all 29115
imp 29116 89
imp 29117 89
all 29118
imp 29119 89
imp 29113 29120
imp 29104 29121
+ 412 255
+ 29123 8782
= 29124 29053
imp 29125 89
all 29126
imp 29127 89
imp 29128 89
all 29129
imp 29130 89
+ 127 8782
+ 17 8083
= 29132 29133
imp 29134 89
all 29135
imp 29136 89
imp 29137 89
all 29138
imp 29139 89
= 29124 29133
imp 29141 89
all 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 29140 29147
imp 29131 29148
all 29149
+ 127 8136
+ 17 14966
= 29151 29152
imp 29153 89
all 29154
imp 29155 89
imp 29156 89
all 29157
imp 29158 89
= 29072 29152
imp 29160 89
all 29161
imp 29162 89
imp 29163 89
all 29164
imp 29165 89
imp 29159 29166
imp 29079 29167
all 29168
all 29169
+ 142 5
spec 1237 650 4045
spec 29170 29171 29172
spec 29150 255 29173
spec 29122 143 29174
+ 29024 2938
= 28689 29176
imp 29177 89
all 29178
imp 29179 89
imp 29180 89
all 29181
imp 29182 89
+ 17 8792
= 29184 29097
imp 29185 89
all 29186
imp 29187 89
imp 29188 89
all 29189
imp 29190 89
imp 29113 29191
+ 17 8782
= 29193 29053
imp 29194 89
all 29195
imp 29196 89
imp 29197 89
all 29198
imp 29199 89
imp 29140 29200
all 29201
spec 1258 650 4045
spec 29202 255 29203
spec 29192 29171 29204
mp 29183 29205 4045
mp 29094 29175 29206
mp 28698 29207 4045
mp 29032 29086 29208
mp 28749 29023 29209
mp 28740 29210 4045
mp 25530 29211 4045
intro 29212
mp 25530 4045 4045
intro 29214
intro 29215
mp 28699 4045 29216
intro 29217
dne 29218
mp 25530 29213 29219
intro 29220
mp 28698 4045 4045
intro 29222
intro 29223
mp 28699 4045 29224
intro 29225
dne 29226
mp 28698 29221 29227
intro 29228
mp 28700 29229 4045
mp 16823 4045 29230
intro 29231
gen 29232
mp 28702 28713 29233
intro 29234
dne 29235
intro 29236
mp 2959 4045 4045
intro 29238
intro 29239
mp 2961 4045 29240
intro 29241
dne 29242
mp 2959 29237 29243
intro 29244
mp 2929 4045 4045
intro 29246
intro 29247
mp 2961 4045 29248
intro 29249
dne 29250
mp 2929 29245 29251
intro 29252
mp 2962 29253 4045
mp 37 4045 29254
intro 29255
gen 29256
mp 2964 28688 29257
intro 29258
dne 29259
mp 119 4045 29260
intro 29261
mp 2970 4045 4045
intro 29263
intro 29264
mp 2989 4045 29265
intro 29266
dne 29267
mp 2917 29268 4045
subst 755 1 0 29269 13034
mp 2918 4045 4045
intro 29271
intro 29272
mp 2968 4045 29273
intro 29274
dne 29275
mp 2917 29276 4045
subst 1349 0 1 29270 29277
mp 119 4045 29278
intro 29279
mp 2919 29262 29280
intro 29281
dne 29282
intro 29283
intro 29284
gen 29285
gen 29286
gen 29287
gen 29288
gen 29289
mp 2997 28681 29290
intro 29291
= 2920 2872
imp 29293 89
all 29294
imp 29295 89
imp 29296 89
all 29297
imp 29298 89
* 650 17
+ 255 29300
= 29301 2831
imp 29302 89
all 29303
imp 29304 89
spec 29297 5 4045
spec 29303 1 4045
+ 17 1207
+ 17 1209
= 29308 29309
+ 1 29301
+ 142 2370
+ 1 29312
= 29311 29313
= 29301 29312
imp 29314 29315
* 405 127
+ 650 29317
+ 1 29318
= 29319 13
= 29318 5
imp 29320 29321
all 29322
spec 46 1207 4045
spec 29323 1209 29324
spec 29316 17 29325
+ 127 29301
= 29327 1
+ 127 255
+ 29329 29300
= 29330 1
+ 127 142
+ 29332 2370
= 29333 1
+ 8126 2903
+ 127 29312
= 1 29336
= 29336 1
+ 8126 127
+ 17 29339
+ 25894 1
+ 127 29341
+ 25894 128
= 29342 29343
+ 142 8
+ 5 143
= 29345 29346
all 29347
spec 34 17 4045
spec 29348 8126 29349
spec 29344 127 29350
= 29336 128
= 29312 1
+ 127 8126
+ 1 142
= 143 29355
spec 15 127 4045
spec 29356 8126 29357
= 29312 143
= 2372 25913
spec 66 255 4045
spec 29360 1 29361
refl 1209
law 29363
subst 29359 1208 8126 29362 29364
subst 29353 29354 29339 29358 29365
refl 29309
law 29367
subst 29352 1209 29339 29366 29368
subst 29338 29340 29335 29351 29369
subst 29337 29309 29335 29370 29368
+ 2903 8126
+ 29332 25894
= 29373 1
+ 17 29354
+ 142 25894
+ 127 29376
= 29377 128
refl 29375
law 29379
subst 29378 29354 29339 29358 29380
+ 29332 1
+ 127 143
= 29382 29383
+ 29171 1
= 29385 29345
all 29386
spec 23 17 4045
spec 29387 127 29388
spec 29384 8126 29389
subst 29374 29375 29340 29381 29390
subst 29374 29340 29335 29351 29391
= 29333 29382
refl 2904
law 29394
subst 29393 1208 8126 29362 29395
subst 29334 29372 29335 29392 29396
subst 29334 29335 29309 29371 29397
subst 29331 2904 29309 29398 4045
* 5 255
+ 29400 2901
= 1 29330
+ 2901 29400
* 17 650
+ 29329 29404
= 29405 1
+ 29400 142
+ 17 29407
+ 29404 1
+ 127 29409
+ 29404 128
= 29410 29411
spec 29348 29400 29349
spec 29412 142 29413
+ 142 29400
+ 17 29415
+ 255 29404
+ 127 29417
= 29418 128
+ 1 255
= 1974 29420
spec 15 142 4045
spec 29421 29400 29422
refl 29416
law 29424
subst 29419 29415 29407 29423 29425
+ 29329 1
+ 127 1974
= 29427 29428
spec 29387 142 29388
spec 29429 29400 29430
subst 29406 29416 29408 29426 29431
subst 29406 29408 29401 29414 29432
= 29330 29427
spec 29360 5 29361
refl 2902
law 29436
subst 29434 1206 29400 29435 29437
subst 29331 29403 29401 29433 29438
subst 29402 2902 29401 29439 29437
= 29327 128
= 29301 1
= 29301 1974
refl 1207
law 29444
subst 29443 1206 29400 29435 29445
subst 29442 29415 29407 29423 29446
refl 29308
law 29448
subst 29441 1207 29407 29447 29449
subst 29328 29408 29401 29414 29450
subst 29328 29401 2902 29440 29451
subst 29328 2902 29309 29399 29452
mp 29310 29326 29453
mp 1210 29307 29454
intro 29455
mp 29305 29306 29456
intro 29457
mp 29299 4045 29458
intro 29459
gen 29460
mp 2907 4045 29461
intro 29462
dne 29463
mp 2838 4045 29464
intro 29465
gen 29466
mp 2910 4045 29467
intro 29468
dne 29469
intro 29470
gen 29471
gen 29472
gen 29473
gen 29474
mp 2916 29292 29475
intro 29476
mp 2889 4045 4045
intro 29478
intro 29479
mp 2891 4045 29480
intro 29481
dne 29482
mp 2871 29483 4045
mp 2885 4045 4045
intro 29485
intro 29486
mp 2887 29484 29487
intro 29488
dne 29489
mp 2884 29490 4045
subst 755 1 371 29491 13034
mp 2862 4045 4045
intro 29493
intro 29494
mp 2864 4045 29495
intro 29496
dne 29497
mp 2844 29498 4045
mp 2858 4045 4045
intro 29500
intro 29501
mp 2860 29499 29502
intro 29503
dne 29504
mp 2857 29505 4045
subst 1349 371 1 29492 29506
intro 29507
imp 2855 2882
imp 2882 2855
imp 29510 89
imp 29509 29511
+ 17 2384
= 2920 29513
imp 29514 89
all 29515
imp 29516 89
imp 29517 89
all 29518
imp 29519 89
= 2937 29087
imp 29521 89
all 29522
imp 29523 89
imp 29524 89
all 29525
imp 29526 89
imp 29527 89
all 29528
imp 29529 89
imp 29530 2949
imp 2949 29530
imp 29532 89
imp 29531 29533
imp 29534 89
imp 29520 29535
imp 28730 25520
imp 25520 28730
imp 29538 89
imp 29537 29539
imp 29540 89
imp 28749 29541
all 29542
spec 2829 142 4045
spec 29543 127 29544
spec 29536 17 29545
mp 2838 29546 4045
mp 29510 4045 4045
intro 29548
intro 29549
mp 29512 29547 29550
intro 29551
dne 29552
mp 2882 29553 4045
mp 2855 4045 29554
intro 29555
mp 2884 29508 29556
mp 119 4045 29557
intro 29558
mp 2883 4045 4045
intro 29560
intro 29561
mp 2887 29484 29562
intro 29563
dne 29564
mp 2882 29565 4045
subst 755 1 51 29566 13034
mp 2856 4045 4045
intro 29568
intro 29569
mp 2860 29499 29570
intro 29571
dne 29572
mp 2855 29573 4045
subst 1349 51 1 29567 29574
intro 29575
mp 29509 4045 4045
intro 29577
intro 29578
mp 29512 29547 29579
intro 29580
dne 29581
mp 2855 29582 4045
mp 2882 29576 29583
mp 119 4045 29584
intro 29585
mp 2857 29559 29586
intro 29587
dne 29588
intro 29589
imp 2842 2869
imp 2869 2842
imp 29592 89
imp 29591 29593
= 2372 255
imp 29595 89
all 29596
imp 29597 89
imp 29598 2933
imp 2933 29598
imp 29600 89
imp 29599 29601
imp 29602 89
imp 29520 29603
imp 28717 7910
imp 7910 28717
imp 29606 89
imp 29605 29607
imp 29608 89
imp 28749 29609
all 29610
spec 2810 142 4045
spec 29611 127 29612
spec 29604 17 29613
mp 2838 29614 4045
mp 29592 4045 4045
intro 29616
intro 29617
mp 29594 29615 29618
intro 29619
dne 29620
mp 2869 29621 4045
mp 2842 4045 29622
intro 29623
mp 2871 29590 29624
mp 119 4045 29625
intro 29626
mp 2870 4045 4045
intro 29628
intro 29629
mp 2891 4045 29630
intro 29631
dne 29632
mp 2869 29633 4045
subst 755 1 0 29634 13034
mp 2843 4045 4045
intro 29636
intro 29637
mp 2864 4045 29638
intro 29639
dne 29640
mp 2842 29641 4045
subst 1349 0 1 29635 29642
intro 29643
mp 29591 4045 4045
intro 29645
intro 29646
mp 29594 29615 29647
intro 29648
dne 29649
mp 2842 29650 4045
mp 2869 29644 29651
mp 119 4045 29652
intro 29653
mp 2844 29627 29654
intro 29655
dne 29656
intro 29657
intro 29658
intro 29659
gen 29660
gen 29661
gen 29662
gen 29663
gen 29664
mp 2900 29477 29665
intro 29666
= 22441 2831
imp 29668 89
all 29669
imp 29670 89
imp 29671 89
all 29672
imp 29673 89
imp 29674 89
all 29675
imp 29676 89
spec 29675 1 4045
* 127 127
+ 29679 2370
+ 255 2372
= 29680 29681
imp 29682 89
all 29683
imp 29684 89
imp 29685 89
all 29686
imp 29687 89
+ 17 2372
= 2371 29689
imp 29690 89
all 29691
imp 29692 89
imp 29693 89
all 29694
imp 29695 89
= 29680 29689
imp 29697 89
all 29698
imp 29699 89
imp 29700 89
all 29701
imp 29702 89
imp 29696 29703
imp 29688 29704
* 142 142
+ 29706 2382
= 29707 2385
imp 29708 89
all 29709
imp 29710 89
imp 29711 89
all 29712
imp 29713 89
+ 127 2382
= 29715 29513
imp 29716 89
all 29717
imp 29718 89
imp 29719 89
all 29720
imp 29721 89
= 29707 29513
imp 29723 89
all 29724
imp 29725 89
imp 29726 89
all 29727
imp 29728 89
imp 29722 29729
imp 29714 29730
all 29731
+ 142 2936
= 29733 2939
imp 29734 89
all 29735
imp 29736 89
imp 29737 89
all 29738
imp 29739 89
= 29733 28742
imp 29741 89
all 29742
imp 29743 89
imp 29744 89
all 29745
imp 29746 89
imp 28749 29747
imp 29740 29748
all 29749
all 29750
* 1 1
spec 1237 127 4045
spec 29751 29752 29753
spec 29732 17 29754
spec 29705 5 29755
mp 2337 29756 4045
mp 1216 29757 4045
mp 2818 29678 29758
intro 29759
mp 29677 4045 29760
intro 29761
gen 29762
mp 2339 4045 29763
intro 29764
dne 29765
intro 29766
mp 2822 4045 29767
= 22441 29681
imp 29769 89
all 29770
imp 29771 89
imp 29772 89
all 29773
imp 29774 89
imp 29775 89
all 29776
imp 29777 89
spec 29776 1 4045
= 1217 2330
imp 29780 89
all 29781
imp 29782 89
imp 29783 89
all 29784
imp 29785 89
= 29680 2831
imp 29787 89
all 29788
imp 29789 89
imp 29790 89
all 29791
imp 29792 89
= 29312 29689
imp 29794 89
all 29795
imp 29796 89
imp 29797 89
all 29798
imp 29799 89
imp 29800 29703
imp 29793 29801
spec 29732 5 29754
spec 29802 17 29803
mp 2818 29804 4045
+ 17 2370
= 29806 29681
imp 29807 89
all 29808
imp 29809 89
imp 29810 89
all 29811
imp 29812 89
imp 29696 29813
+ 17 2382
= 29815 2385
imp 29816 89
all 29817
imp 29818 89
imp 29819 89
all 29820
imp 29821 89
imp 29722 29822
all 29823
spec 1258 127 4045
spec 29824 17 29825
spec 29814 5 29826
mp 1216 29827 4045
mp 29786 29805 29828
mp 2337 29779 29829
intro 29830
mp 29778 4045 29831
intro 29832
gen 29833
mp 2820 4045 29834
intro 29835
dne 29836
intro 29837
mp 2823 29768 29838
intro 29839
intro 29840
gen 29841
gen 29842
gen 29843
mp 2830 29667 29844
intro 29845
= 1248 4047
imp 29847 89
all 29848
imp 29849 89
imp 29850 89
all 29851
imp 29852 89
= 4219 4158
imp 29854 89
all 29855
imp 29856 89
imp 29857 89
all 29858
imp 29859 89
imp 29860 22438
spec 1204 17 4045
spec 29861 1 29862
= 1239 4047
imp 29864 89
all 29865
imp 29866 89
imp 29867 89
all 29868
imp 29869 89
imp 1232 1225
imp 29786 29871
= 29312 22442
imp 29873 89
all 29874
imp 29875 89
imp 29876 89
all 29877
imp 29878 89
+ 127 2370
= 29880 29689
imp 29881 89
all 29882
imp 29883 89
imp 29884 89
all 29885
imp 29886 89
imp 29887 29800
imp 29879 29888
all 29889
+ 142 2382
= 29891 2385
imp 29892 89
all 29893
imp 29894 89
imp 29895 89
all 29896
imp 29897 89
= 29891 29513
imp 29899 89
all 29900
imp 29901 89
imp 29902 89
all 29903
imp 29904 89
imp 29722 29905
imp 29898 29906
all 29907
all 29908
spec 1237 17 4045
spec 29909 1 29910
spec 29890 5 29911
spec 29872 0 29912
imp 1232 4226
= 29806 22442
imp 29915 89
all 29916
imp 29917 89
imp 29918 89
all 29919
imp 29920 89
imp 29887 29921
all 29922
spec 1258 17 4045
spec 29923 5 29924
spec 29914 1 29925
mp 1247 29926 4045
mp 1255 29913 29927
imp 22438 29860
spec 1271 17 4045
spec 29929 5 29930
mp 1175 29931 4045
mp 29870 29928 29932
mp 29853 29863 29933
intro 29934
mp 2803 4045 29935
spec 29861 5 29862
= 2371 22442
imp 29938 89
all 29939
imp 29940 89
imp 29941 89
all 29942
imp 29943 89
imp 29887 29696
imp 29944 29945
all 29946
spec 29909 5 29910
spec 29947 1 29948
spec 1234 0 29949
= 4219 1209
imp 29951 89
all 29952
imp 29953 89
imp 29954 89
all 29955
imp 29956 89
imp 1225 29957
spec 29923 1 29924
spec 29958 5 29959
mp 1255 29960 29927
mp 1247 29950 29961
spec 29929 1 29930
mp 1183 29963 4045
mp 29853 29962 29964
mp 29870 29937 29965
intro 29966
mp 2804 29936 29967
intro 29968
intro 29969
gen 29970
gen 29971
gen 29972
mp 2811 29846 29973
intro 29974
= 0 1
imp 29976 89
imp 587 29977
spec 204 0 4045
spec 29978 1 29979
imp 749 587
imp 4061 29981
spec 8195 371 8196
spec 29982 1 29983
spec 117 51 4045
mp 4061 29984 29985
mp 749 4045 4045
intro 29987
intro 29988
mp 760 4045 29989
intro 29990
dne 29991
mp 749 29986 29992
mp 587 29980 29993
subst 755 1 0 4045 13034
mp 29976 29994 29995
intro 29996
intro 29997
gen 29998
mp 2802 29975 29999
intro 30000
= 143 2580
imp 30002 89
all 30003
imp 30004 89
= 388 2708
imp 30006 89
all 30007
imp 30008 89
imp 30009 2686
all 30010
all 30011
all 30012
s 2692
* 30014 5
s 30015
= 254 30016
imp 30017 89
all 30018
imp 30019 89
* 1 30016
+ 30021 142
= 17 30022
imp 30023 89
all 30024
imp 30025 89
imp 30026 89
imp 30020 30027
imp 30028 89
= 7 3181
imp 30030 89
all 30031
imp 30032 89
imp 30033 2738
all 30034
imp 30035 89
imp 30029 30036
imp 30037 89
imp 30038 89
imp 387 30039
imp 30040 89
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
all 30045
imp 30046 89
= 388 2694
imp 30048 89
all 30049
imp 30050 89
+ 2699 127
= 17 30052
imp 30053 89
all 30054
imp 30055 89
imp 30056 89
imp 30051 30057
imp 30058 89
imp 2712 698
all 30060
imp 30061 89
imp 30059 30062
imp 30063 89
imp 30064 89
imp 387 30065
imp 30066 89
imp 30067 89
all 30068
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
imp 30073 2786
imp 30047 30074
imp 30013 30075
imp 2665 30076
imp 30005 30077
all 30078
all 30079
all 30080
all 30081
all 30082
all 30083
all 30084
all 30085
imp 2799 30086
all 30087
= 143 0
imp 30089 89
all 30090
imp 30091 89
imp 21491 2686
all 30093
all 30094
all 30095
imp 21514 2738
all 30097
imp 30098 89
imp 21510 30099
imp 30100 89
imp 30101 89
imp 387 30102
imp 30103 89
imp 30104 89
all 30105
imp 30106 89
imp 30107 89
all 30108
imp 30109 89
imp 404 698
all 30111
imp 30112 89
imp 400 30113
imp 30114 89
imp 30115 89
imp 387 30116
imp 30117 89
imp 30118 89
all 30119
imp 30120 89
imp 30121 89
all 30122
imp 30123 89
imp 30124 2786
imp 30110 30125
imp 30096 30126
imp 2665 30127
imp 30092 30128
all 30129
all 30130
all 30131
all 30132
all 30133
all 30134
all 30135
all 30136
ind 2799
imp 404 5045
all 30139
imp 30140 89
imp 4585 30141
imp 30142 89
imp 30143 89
imp 387 30144
imp 30145 89
imp 30146 89
all 30147
imp 30148 89
imp 30149 89
all 30150
imp 30151 89
* 51 477
s 30153
= 7 30154
imp 30155 89
all 30156
imp 30157 89
* 1 30154
+ 30159 5
= 671 30160
imp 30161 89
all 30162
imp 30163 89
imp 30164 89
imp 30158 30165
imp 30166 89
imp 30167 21596
imp 30168 89
imp 30169 89
imp 30152 30170
imp 30171 89
imp 30172 89
all 30173
imp 30174 89
imp 30175 89
all 30176
imp 21514 3826
all 30178
imp 30179 89
imp 21618 30180
imp 30181 89
imp 30182 89
imp 387 30183
imp 30184 89
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
all 30189
imp 30190 89
imp 4585 4511
imp 30192 89
imp 30193 89
imp 387 30194
imp 30195 89
imp 30196 89
all 30197
imp 30198 89
imp 30199 89
all 30200
imp 30201 89
* 51 671
s 30203
= 7 30204
imp 30205 89
all 30206
imp 30207 89
* 1 30204
+ 30209 5
= 678 30210
imp 30211 89
all 30212
imp 30213 89
imp 30214 89
imp 30208 30215
imp 30216 89
imp 30217 729
imp 30218 89
imp 30219 89
imp 30202 30220
imp 30221 89
imp 30222 89
all 30223
imp 30224 89
imp 30225 89
all 30226
imp 30227 89
imp 30191 30228
spec 16732 0 16819
spec 30229 5 30230
mp 30110 30231 4045
imp 400 4511
imp 30233 89
imp 30234 89
imp 387 30235
imp 30236 89
imp 30237 89
all 30238
imp 30239 89
imp 30240 89
all 30241
imp 30242 89
imp 30243 466
= 2998 414
imp 30245 89
all 30246
imp 30247 89
imp 30248 89
imp 411 30249
imp 30250 89
imp 30251 440
imp 30252 89
imp 30253 89
imp 351 30254
imp 30255 89
imp 30256 89
all 30257
imp 30258 89
imp 30259 89
all 30260
imp 30261 89
imp 404 30262
all 30263
imp 30264 89
imp 400 30265
imp 30266 89
imp 30267 89
imp 387 30268
imp 30269 89
imp 30270 89
all 30271
imp 30272 89
imp 30273 89
all 30274
imp 30275 89
imp 30276 466
all 30277
spec 469 477 4045
spec 30278 412 30279
spec 30244 5 30280
mp 30152 30281 4045
subst 1116 5 51 30282 4888
subst 1093 17 51 16567 6787
= 3426 30154
imp 30285 89
all 30286
imp 30287 89
+ 30159 255
= 671 30289
imp 30290 89
all 30291
imp 30292 89
imp 30293 89
imp 30288 30294
imp 30295 89
= 184 30204
imp 30297 89
all 30298
imp 30299 89
+ 30209 17
= 678 30301
imp 30302 89
all 30303
imp 30304 89
imp 30305 89
imp 30300 30306
imp 30307 89
imp 30217 119
imp 30308 30309
= 184 21576
imp 30311 89
all 30312
imp 30313 89
+ 21581 17
= 491 30315
imp 30316 89
all 30317
imp 30318 89
imp 30319 89
imp 30314 30320
imp 30321 89
imp 21589 119
imp 30322 30323
all 30324
= 184 2714
imp 30326 89
all 30327
imp 30328 89
+ 2719 17
= 489 30330
imp 30331 89
all 30332
imp 30333 89
imp 30334 89
imp 30329 30335
imp 30336 89
imp 2727 119
imp 30337 30338
all 30339
all 30340
= 867 344
imp 30342 89
all 30343
imp 30344 89
imp 30345 89
imp 342 30346
imp 30347 89
= 867 356
imp 30349 89
all 30350
imp 30351 89
imp 30352 89
imp 355 30353
imp 30354 89
imp 30355 119
imp 30348 30356
all 30357
all 30358
all 30359
spec 369 477 4045
spec 30360 412 30361
spec 30341 0 30362
spec 30325 1 30363
spec 30310 142 30364
mp 30167 30365 4045
* 6 671
s 30367
= 3717 30368
imp 30369 89
all 30370
imp 30371 89
* 1 30368
+ 30373 650
= 678 30374
imp 30375 89
all 30376
imp 30377 89
imp 30378 89
imp 30372 30379
imp 30380 89
subst 30381 255 0 4045 4045
mp 30296 30366 30382
subst 755 1 142 30383 13034
subst 22332 142 1 30384 22700
subst 22225 51 17 30284 30385
subst 22089 51 5 30283 30386
subst 22087 59 127 22088 30387
intro 30388
mp 30168 4045 22708
intro 30390
dne 30391
mp 21595 30389 30392
intro 30393
mp 30167 4045 4045
intro 30395
intro 30396
mp 30168 4045 30397
intro 30398
dne 30399
mp 30167 30394 30400
intro 30401
mp 30169 4045 4045
intro 30403
intro 30404
mp 30171 4045 30405
intro 30406
dne 30407
mp 30169 30402 30408
intro 30409
mp 30152 4045 4045
intro 30411
intro 30412
mp 30171 4045 30413
intro 30414
dne 30415
mp 30152 30410 30416
intro 30417
mp 30172 30418 4045
mp 22085 4045 30419
intro 30420
gen 30421
mp 30174 4045 30422
intro 30423
dne 30424
mp 22084 4045 30425
intro 30426
gen 30427
mp 30177 30232 30428
intro 30429
dne 30430
intro 30431
= 2 142
imp 30433 89
all 30434
imp 30435 89
= 8 255
imp 30437 89
all 30438
imp 30439 89
imp 30440 28072
imp 21090 30441
spec 229 127 4045
spec 30442 0 30443
mp 30092 30444 4045
spec 112 127 4045
mp 30436 30445 30446
mp 1386 30432 30447
intro 30448
intro 30449
intro 30450
intro 30451
intro 30452
gen 30453
gen 30454
gen 30455
gen 30456
gen 30457
gen 30458
gen 30459
gen 30460
mp 30137 30138 30461
= 127 3781
imp 30463 89
imp 13945 5045
all 30465
imp 30466 89
imp 13941 30467
imp 30468 89
imp 30469 89
imp 387 30470
imp 30471 89
imp 30472 89
all 30473
imp 30474 89
imp 30475 89
all 30476
imp 30477 89
* 2692 477
s 30479
= 7 30480
imp 30481 89
all 30482
imp 30483 89
* 1 30480
+ 30485 5
= 671 30486
imp 30487 89
all 30488
imp 30489 89
imp 30490 89
imp 30484 30491
imp 30492 89
imp 30493 21596
imp 30494 89
imp 30495 89
imp 30478 30496
imp 30497 89
imp 30498 89
all 30499
imp 30500 89
imp 30501 89
all 30502
= 388 21403
imp 30504 89
all 30505
imp 30506 89
+ 21408 127
= 17 30508
imp 30509 89
all 30510
imp 30511 89
imp 30512 89
imp 30507 30513
imp 30514 89
imp 21420 3826
all 30516
imp 30517 89
imp 30515 30518
imp 30519 89
imp 30520 89
imp 387 30521
imp 30522 89
imp 30523 89
all 30524
imp 30525 89
imp 30526 89
all 30527
imp 30528 89
imp 14102 3763
all 30530
imp 30531 89
imp 14098 30532
imp 30533 89
imp 30534 89
imp 387 30535
imp 30536 89
imp 30537 89
all 30538
imp 30539 89
imp 30540 89
all 30541
imp 30542 89
* 3181 671
s 30544
= 7 30545
imp 30546 89
all 30547
imp 30548 89
* 1 30545
+ 30550 5
= 678 30551
imp 30552 89
all 30553
imp 30554 89
imp 30555 89
imp 30549 30556
imp 30557 89
imp 30558 729
imp 30559 89
imp 30560 89
imp 30543 30561
imp 30562 89
imp 30563 89
all 30564
imp 30565 89
imp 30566 89
all 30567
imp 30568 89
imp 30529 30569
spec 16732 3781 16819
spec 30570 5 30571
mp 30047 30572 4045
imp 6101 5045
all 30574
imp 30575 89
imp 6153 30576
imp 30577 89
imp 30578 89
imp 387 30579
imp 30580 89
imp 30581 89
all 30582
imp 30583 89
imp 30584 89
all 30585
imp 30586 89
imp 27852 16614
imp 30588 89
imp 30589 89
imp 30587 30590
imp 30591 89
imp 30592 89
all 30593
imp 30594 89
imp 30595 89
all 30596
= 3426 13928
imp 30598 89
all 30599
imp 30600 89
+ 13933 255
= 17 30602
imp 30603 89
all 30604
imp 30605 89
imp 30606 89
imp 30601 30607
imp 30608 89
imp 13945 2738
all 30610
imp 30611 89
imp 30609 30612
imp 30613 89
imp 30614 89
imp 387 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 30620 89
all 30621
imp 30622 89
imp 14102 3826
all 30624
imp 30625 89
imp 16937 30626
imp 30627 89
imp 30628 89
imp 387 30629
imp 30630 89
imp 30631 89
all 30632
imp 30633 89
imp 30634 89
all 30635
imp 30636 89
imp 3931 3766
imp 30638 89
imp 30639 89
imp 387 30640
imp 30641 89
imp 30642 89
all 30643
imp 30644 89
imp 30645 89
all 30646
imp 30647 89
imp 28516 729
imp 30649 89
imp 30650 89
imp 30648 30651
imp 30652 89
imp 30653 89
all 30654
imp 30655 89
imp 30656 89
all 30657
imp 30658 89
imp 30637 30659
spec 16732 671 16819
spec 30660 17 30661
mp 30623 30662 4045
= 3717 14223
imp 30664 89
all 30665
imp 30666 89
+ 14228 650
= 17 30668
imp 30669 89
all 30670
imp 30671 89
imp 30672 89
imp 30667 30673
imp 30674 89
imp 14240 5484
all 30676
imp 30677 89
imp 30675 30678
imp 30679 89
imp 30680 89
imp 387 30681
imp 30682 89
imp 30683 89
all 30684
imp 30685 89
imp 30686 89
all 30687
imp 30688 89
imp 2727 3627
imp 13330 30690
imp 14207 30691
all 30692
all 30693
all 30694
* 3781 678
s 30696
= 3664 30697
imp 30698 89
all 30699
imp 30700 89
* 1 30697
+ 30702 405
= 491 30703
imp 30704 89
all 30705
imp 30706 89
imp 30707 89
imp 30701 30708
imp 30709 89
= 3151 489
imp 30711 89
all 30712
imp 30713 89
= 3664 4408
imp 30715 89
all 30716
imp 30717 89
+ 4413 405
= 17 30719
imp 30720 89
all 30721
imp 30722 89
imp 30723 89
imp 30718 30724
imp 30725 89
imp 4426 3702
all 30727
imp 30728 89
imp 30726 30729
imp 30730 89
imp 30731 89
imp 387 30732
imp 30733 89
imp 30734 89
all 30735
imp 30736 89
imp 30737 89
all 30738
imp 30739 89
imp 14388 3766
imp 30741 89
imp 30742 89
imp 387 30743
imp 30744 89
imp 30745 89
all 30746
imp 30747 89
imp 30748 89
all 30749
imp 30750 89
imp 30751 23986
imp 30740 30752
imp 23787 30753
imp 23851 30754
imp 23855 30755
imp 6949 4993
all 30757
imp 30758 89
imp 26206 30759
imp 30760 89
imp 30761 89
imp 387 30762
imp 30763 89
imp 30764 89
all 30765
imp 30766 89
imp 30767 89
all 30768
imp 30769 89
imp 6441 5484
all 30771
imp 30772 89
imp 23974 30773
imp 30774 89
imp 30775 89
imp 387 30776
imp 30777 89
imp 30778 89
all 30779
imp 30780 89
imp 30781 89
all 30782
imp 30783 89
imp 30784 24139
imp 30770 30785
imp 23936 30786
imp 23874 30787
imp 23859 30788
all 30789
= 388 23998
imp 30791 89
all 30792
imp 30793 89
+ 24003 127
= 935 30795
imp 30796 89
all 30797
imp 30798 89
imp 30799 89
imp 30794 30800
imp 30801 89
imp 7257 5229
all 30803
imp 30804 89
imp 24082 30805
imp 30806 89
imp 30807 89
imp 387 30808
imp 30809 89
imp 30810 89
all 30811
imp 30812 89
imp 30813 89
all 30814
imp 30815 89
imp 24124 6891
imp 30817 89
imp 30818 89
imp 387 30819
imp 30820 89
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
all 30825
imp 30826 89
imp 30827 2786
imp 30816 30828
imp 24070 30829
imp 30802 30830
imp 23996 30831
all 30832
all 30833
= 143 2998
imp 30835 89
all 30836
imp 30837 89
= 388 5118
imp 30839 89
all 30840
imp 30841 89
+ 5123 127
= 933 30843
imp 30844 89
all 30845
imp 30846 89
imp 30847 89
imp 30842 30848
imp 30849 89
imp 2104 24210
imp 24199 30851
all 30852
all 30853
all 30854
imp 7307 5444
all 30856
imp 30857 89
imp 24227 30858
imp 30859 89
imp 30860 89
imp 387 30861
imp 30862 89
imp 30863 89
all 30864
imp 30865 89
imp 30866 89
all 30867
imp 30868 89
imp 24269 6986
imp 30870 89
imp 30871 89
imp 387 30872
imp 30873 89
imp 30874 89
all 30875
imp 30876 89
imp 30877 89
all 30878
imp 30879 89
imp 30880 2786
imp 30869 30881
imp 30855 30882
imp 30850 30883
imp 30838 30884
all 30885
all 30886
all 30887
= 143 3504
imp 30889 89
all 30890
imp 30891 89
= 388 3933
imp 30893 89
all 30894
imp 30895 89
+ 3938 127
= 2998 30897
imp 30898 89
all 30899
imp 30900 89
imp 30901 89
imp 30896 30902
imp 30903 89
= 3504 617
imp 30905 89
all 30906
imp 30907 89
imp 30908 89
imp 615 30909
imp 30910 89
imp 30911 5826
imp 2104 30912
imp 24332 30913
all 30914
all 30915
all 30916
imp 24368 5664
all 30918
imp 30919 89
imp 24364 30920
imp 30921 89
imp 30922 89
imp 387 30923
imp 30924 89
imp 30925 89
all 30926
imp 30927 89
imp 30928 89
all 30929
imp 30930 89
= 3217 680
imp 30932 89
all 30933
imp 30934 89
imp 30935 89
imp 677 30936
imp 30937 89
imp 30938 440
imp 30939 89
imp 30940 89
imp 351 30941
imp 30942 89
imp 30943 89
all 30944
imp 30945 89
imp 30946 89
all 30947
imp 30948 89
imp 7177 30949
all 30950
imp 30951 89
imp 24410 30952
imp 30953 89
imp 30954 89
imp 387 30955
imp 30956 89
imp 30957 89
all 30958
imp 30959 89
imp 30960 89
all 30961
imp 30962 89
imp 30963 2786
imp 30931 30964
imp 30917 30965
imp 30904 30966
imp 30892 30967
all 30968
all 30969
all 30970
all 30971
= 143 3219
imp 30973 89
all 30974
imp 30975 89
= 388 4671
imp 30977 89
all 30978
imp 30979 89
+ 4676 127
= 3504 30981
imp 30982 89
all 30983
imp 30984 89
imp 30985 89
imp 30980 30986
imp 30987 89
imp 624 6077
imp 2104 30989
imp 24459 30990
all 30991
all 30992
all 30993
imp 24485 5887
all 30995
imp 30996 89
imp 24481 30997
imp 30998 89
imp 30999 89
imp 387 31000
imp 31001 89
imp 31002 89
all 31003
imp 31004 89
imp 31005 89
all 31006
imp 31007 89
imp 7357 698
all 31009
imp 31010 89
imp 24527 31011
imp 31012 89
imp 31013 89
imp 387 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
imp 31019 89
all 31020
imp 31021 89
imp 31022 2786
imp 31008 31023
imp 30994 31024
imp 30988 31025
imp 30976 31026
all 31027
all 31028
all 31029
all 31030
all 31031
= 143 3217
imp 31033 89
all 31034
imp 31035 89
= 3219 2658
imp 31037 89
all 31038
imp 31039 89
imp 31040 89
imp 2657 31041
imp 31042 89
= 4524 2677
imp 31044 89
all 31045
imp 31046 89
imp 31047 89
imp 2675 31048
imp 31049 89
imp 624 31050
imp 2104 31051
imp 24589 31052
all 31053
all 31054
all 31055
= 3868 2720
imp 31057 89
all 31058
imp 31059 89
imp 31060 89
imp 2718 31061
imp 31062 89
imp 31063 440
imp 31064 89
imp 31065 89
imp 351 31066
imp 31067 89
imp 31068 89
all 31069
imp 31070 89
imp 31071 89
all 31072
imp 31073 89
imp 24615 31074
all 31075
imp 31076 89
imp 24611 31077
imp 31078 89
imp 31079 89
imp 387 31080
imp 31081 89
imp 31082 89
all 31083
imp 31084 89
imp 31085 89
all 31086
imp 31087 89
imp 9185 698
all 31089
imp 31090 89
imp 24657 31091
imp 31092 89
imp 31093 89
imp 387 31094
imp 31095 89
imp 31096 89
all 31097
imp 31098 89
imp 31099 89
all 31100
imp 31101 89
imp 31102 2786
imp 31088 31103
imp 31056 31104
imp 31043 31105
imp 31036 31106
all 31107
all 31108
all 31109
all 31110
all 31111
all 31112
= 143 5276
imp 31114 89
all 31115
imp 31116 89
imp 24746 2686
all 31118
all 31119
all 31120
imp 24772 2738
all 31122
imp 31123 89
imp 24768 31124
imp 31125 89
imp 31126 89
imp 387 31127
imp 31128 89
imp 31129 89
all 31130
imp 31131 89
imp 31132 89
all 31133
imp 31134 89
imp 9510 698
all 31136
imp 31137 89
imp 24798 31138
imp 31139 89
imp 31140 89
imp 387 31141
imp 31142 89
imp 31143 89
all 31144
imp 31145 89
imp 31146 89
all 31147
imp 31148 89
imp 31149 2786
imp 31135 31150
imp 31121 31151
imp 2665 31152
imp 31117 31153
all 31154
all 31155
all 31156
all 31157
all 31158
all 31159
all 31160
spec 31161 678 4045
spec 31113 671 31162
spec 31032 477 31163
spec 30972 412 31164
spec 30888 405 31165
spec 30834 650 31166
spec 30790 127 31167
spec 30756 5 31168
= 4947 3197
imp 31170 89
all 31171
imp 31172 89
= 5191 6
imp 31174 89
all 31175
imp 31176 89
= 8325 5
imp 31178 89
all 31179
imp 31180 89
imp 31177 31181
spec 1140 405 4045
spec 31182 491 31183
= 405 2708
imp 31185 89
= 3151 3197
imp 31187 89
all 31188
imp 31189 89
= 412 1
imp 31191 89
= 5191 5
imp 31193 89
all 31194
imp 31195 89
imp 31192 31196
imp 31181 31197
spec 225 405 4045
spec 31198 2708 31199
mp 31190 31200 4045
mp 31185 4045 4045
intro 31202
mp 31186 31201 31203
mp 31173 31184 31204
mp 30714 31169 31205
mp 30710 31206 4045
= 388 3718
imp 31208 89
all 31209
imp 31210 89
= 254 4422
imp 31212 89
all 31213
imp 31214 89
= 254 491
imp 31216 89
all 31217
imp 31218 89
imp 31219 25195
= 13481 142
imp 31221 89
all 31222
imp 31223 89
imp 31224 25201
imp 31225 89
imp 31220 31226
imp 31227 89
imp 3502 3752
imp 31228 31229
imp 31215 31230
= 3426 6869
imp 31232 89
all 31233
imp 31234 89
= 3426 489
imp 31236 89
all 31237
imp 31238 89
imp 31239 21122
= 13626 255
imp 31241 89
all 31242
imp 31243 89
imp 31244 21128
imp 31245 89
imp 31240 31246
imp 31247 89
imp 17091 5183
imp 31248 31249
imp 31235 31250
all 31251
spec 25765 17 4045
spec 31252 5 31253
spec 31231 1 31254
= 24334 3718
imp 31256 89
all 31257
imp 31258 89
= 254 2998
imp 31260 89
all 31261
imp 31262 89
= 25255 5
imp 31264 89
all 31265
imp 31266 89
imp 31267 15529
imp 31263 31268
spec 21305 935 21306
spec 31269 6082 31270
mp 14207 31271 4045
spec 117 935 4045
mp 31259 31272 31273
mp 31211 31255 31274
mp 13330 31275 4045
mp 2727 31276 4045
intro 31277
intro 31278
intro 31279
gen 31280
gen 31281
gen 31282
mp 30695 31207 31283
mp 30689 31284 4045
mp 30587 31285 4045
subst 4150 127 2370 31286 6778
= 388 22795
imp 31288 89
all 31289
imp 31290 89
+ 22800 127
= 491 31292
imp 31293 89
all 31294
imp 31295 89
imp 31296 89
imp 31291 31297
imp 31298 89
= 254 22873
imp 31300 89
all 31301
imp 31302 89
+ 22878 142
= 489 31304
imp 31305 89
all 31306
imp 31307 89
imp 31308 89
imp 31303 31309
imp 31310 89
imp 22886 5162
imp 31311 31312
spec 26821 17 26822
spec 31313 1 31314
mp 31299 31315 4045
= 9374 412
imp 31317 89
all 31318
imp 31319 89
= 2708 491
imp 31320 31321
= 2708 2708
imp 30714 31323
imp 31324 89
imp 31322 31325
imp 31326 89
= 8956 477
imp 31328 89
all 31329
imp 31330 89
= 3197 489
imp 31331 31332
= 3197 3197
imp 23855 31334
imp 31335 89
imp 31333 31336
imp 31337 89
imp 28516 22886
imp 31338 31339
imp 28501 31340
= 9226 6082
imp 31342 89
all 31343
imp 31344 89
= 9226 671
imp 31346 89
all 31347
imp 31348 89
= 5 867
imp 31349 31350
= 5 5842
imp 23859 31352
imp 31353 89
imp 31351 31354
imp 31355 89
imp 23262 5402
imp 31356 31357
imp 31345 31358
all 31359
imp 31211 30691
all 31361
all 31362
spec 31363 491 4045
spec 31360 2708 31364
spec 31341 1 31365
mp 28497 31366 28521
= 9374 489
imp 31368 89
all 31369
imp 31370 89
spec 196 491 4045
= 8956 5
imp 31373 89
all 31374
imp 31375 89
imp 31181 31376
imp 31331 31377
= 9226 17
imp 31379 89
all 31380
imp 31381 89
= 9226 5
imp 31383 89
all 31384
imp 31385 89
imp 123 31386
imp 31382 31387
all 31388
spec 140 2708 4045
spec 31389 405 31390
spec 31378 491 31391
mp 31320 31392 4045
mp 30714 31393 31205
mp 31371 31372 31394
intro 31395
dne 31396
intro 31397
mp 31322 4045 31398
refl 2708
law 31400
intro 31401
mp 31324 31399 31402
intro 31403
mp 31327 31367 31404
mp 27852 31405 4045
mp 22808 31316 31406
subst 1093 17 1 31407 6787
subst 25291 1 17 31408 26003
subst 23767 2370 127 31287 31409
subst 23761 59 142 23764 31410
subst 23757 1301 255 23760 31411
intro 31412
mp 30588 4045 20990
intro 31414
dne 31415
mp 16613 31413 31416
intro 31417
mp 30588 4045 28536
intro 31419
dne 31420
mp 27852 31418 31421
intro 31422
mp 30589 4045 4045
intro 31424
intro 31425
mp 30591 4045 31426
intro 31427
dne 31428
mp 30589 31423 31429
intro 31430
mp 30587 4045 4045
intro 31432
intro 31433
mp 30591 4045 31434
intro 31435
dne 31436
mp 30587 31431 31437
intro 31438
mp 30592 31439 4045
mp 23755 4045 31440
intro 31441
gen 31442
mp 30594 4045 31443
intro 31444
dne 31445
mp 23753 4045 31446
intro 31447
gen 31448
mp 30597 30663 31449
intro 31450
dne 31451
intro 31452
mp 30494 4045 22708
intro 31454
dne 31455
mp 21595 31453 31456
intro 31457
mp 30493 4045 4045
intro 31459
intro 31460
mp 30494 4045 31461
intro 31462
dne 31463
mp 30493 31458 31464
intro 31465
mp 30495 4045 4045
intro 31467
intro 31468
mp 30497 4045 31469
intro 31470
dne 31471
mp 30495 31466 31472
intro 31473
mp 30478 4045 4045
intro 31475
intro 31476
mp 30497 4045 31477
intro 31478
dne 31479
mp 30478 31474 31480
intro 31481
mp 30498 31482 4045
mp 22085 4045 31483
intro 31484
gen 31485
mp 30500 4045 31486
intro 31487
dne 31488
mp 22084 4045 31489
intro 31490
gen 31491
mp 30503 30573 31492
intro 31493
dne 31494
mp 2786 4045 31495
intro 31496
imp 20978 28028
all 31498
all 31499
imp 23289 30532
imp 31501 89
imp 31502 89
imp 387 31503
imp 31504 89
imp 31505 89
all 31506
imp 31507 89
imp 31508 89
all 31509
imp 31510 89
imp 30637 1349
imp 31511 31512
imp 26103 31513
imp 14236 30678
imp 31515 89
imp 31516 89
imp 387 31517
imp 31518 89
imp 31519 89
all 31520
imp 31521 89
imp 31522 89
all 31523
imp 31524 89
imp 14240 5045
all 31526
imp 31527 89
imp 23331 31528
imp 31529 89
imp 31530 89
imp 387 31531
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
imp 31536 89
all 31537
imp 31538 89
imp 31539 119
imp 31525 31540
imp 26111 31541
all 31542
imp 4402 28104
all 31544
all 31545
imp 4452 30729
imp 31547 89
imp 31548 89
imp 387 31549
imp 31550 89
imp 31551 89
all 31552
imp 31553 89
imp 31554 89
all 31555
imp 31556 89
imp 4426 16750
all 31558
imp 31559 89
imp 26164 31560
imp 31561 89
imp 31562 89
imp 387 31563
imp 31564 89
imp 31565 89
all 31566
imp 31567 89
imp 31568 89
all 31569
imp 31570 89
imp 31571 119
imp 31557 31572
imp 31546 31573
all 31574
all 31575
imp 26183 28150
all 31577
all 31578
imp 6949 635
all 31580
imp 31581 89
imp 6945 31582
imp 31583 89
imp 31584 89
imp 387 31585
imp 31586 89
imp 31587 89
all 31588
imp 31589 89
imp 31590 89
all 31591
imp 31592 89
imp 31593 119
imp 30770 31594
imp 31579 31595
all 31596
all 31597
all 31598
imp 15840 28199
all 31600
all 31601
imp 7257 30949
all 31603
imp 31604 89
imp 24082 31605
imp 31606 89
imp 31607 89
imp 387 31608
imp 31609 89
imp 31610 89
all 31611
imp 31612 89
imp 31613 89
all 31614
imp 31615 89
imp 7257 635
all 31617
imp 31618 89
imp 26252 31619
imp 31620 89
imp 31621 89
imp 387 31622
imp 31623 89
imp 31624 89
all 31625
imp 31626 89
imp 31627 89
all 31628
imp 31629 89
imp 31630 119
imp 31616 31631
imp 31602 31632
all 31633
all 31634
all 31635
all 31636
imp 26276 2576
all 31638
all 31639
imp 7307 698
all 31641
imp 31642 89
imp 24227 31643
imp 31644 89
imp 31645 89
imp 387 31646
imp 31647 89
imp 31648 89
all 31649
imp 31650 89
imp 31651 89
all 31652
imp 31653 89
imp 7307 635
all 31655
imp 31656 89
imp 7303 31657
imp 31658 89
imp 31659 89
imp 387 31660
imp 31661 89
imp 31662 89
all 31663
imp 31664 89
imp 31665 89
all 31666
imp 31667 89
imp 31668 119
imp 31654 31669
imp 31640 31670
all 31671
all 31672
all 31673
all 31674
all 31675
spec 2648 4948 4045
spec 31676 477 31677
spec 31637 412 31678
spec 31599 405 31679
spec 31576 650 31680
spec 31543 5 31681
spec 31514 17 31682
imp 3658 26582
= 3151 17
imp 31685 89
all 31686
imp 31687 89
imp 31688 26588
imp 31689 89
imp 31684 31690
imp 31691 89
imp 8323 26597
imp 8329 26599
imp 31694 89
imp 31693 31695
imp 31696 89
imp 31697 28291
imp 28290 31698
= 254 6082
imp 31700 89
all 31701
imp 31702 89
= 254 671
imp 31704 89
all 31705
imp 31706 89
imp 31707 21095
= 12858 142
imp 31709 89
all 31710
imp 31711 89
imp 31712 21101
imp 31713 89
imp 31708 31714
imp 31715 89
imp 932 5402
imp 31716 31717
imp 31703 31718
all 31719
spec 31363 5 4045
spec 31720 5 31721
spec 31699 1 31722
mp 20978 31723 4045
mp 31684 4045 26635
imp 31181 3361
imp 8323 31726
spec 21370 405 21371
spec 31727 5 31728
subst 17666 405 2708 4045 17668
subst 3361 2708 405 31730 4045
mp 3658 31729 31731
mp 31688 31732 4045
mp 26640 26641 31733
intro 31734
dne 31735
intro 31736
mp 31689 31725 31737
intro 31738
mp 31692 31724 31739
mp 3418 31740 4045
intro 31741
intro 31742
gen 31743
gen 31744
mp 31500 31683 31745
mp 30478 31746 4045
mp 30623 31747 4045
subst 1116 5 17 31748 4888
= 3426 30480
imp 31750 89
all 31751
imp 31752 89
+ 30485 255
= 671 31754
imp 31755 89
all 31756
imp 31757 89
imp 31758 89
imp 31753 31759
imp 31760 89
= 184 30545
imp 31762 89
all 31763
imp 31764 89
+ 30550 17
= 678 31766
imp 31767 89
all 31768
imp 31769 89
imp 31770 89
imp 31765 31771
imp 31772 89
imp 30558 119
imp 31773 31774
= 184 22795
imp 31776 89
all 31777
imp 31778 89
+ 22800 17
= 491 31780
imp 31781 89
all 31782
imp 31783 89
imp 31784 89
imp 31779 31785
imp 31786 89
imp 22808 119
imp 31787 31788
all 31789
spec 30341 4948 30362
spec 31790 1 31791
spec 31775 142 31792
mp 30493 31793 4045
subst 30381 255 4948 4045 4045
mp 31761 31794 31795
subst 755 1 142 31796 13034
subst 26666 142 1 31797 26860
subst 22089 17 5 31749 31798
subst 22087 59 127 22088 31799
intro 31800
mp 21595 31801 31456
intro 31802
mp 30493 31803 31464
intro 31804
mp 30495 31805 31472
intro 31806
mp 30478 31807 31480
intro 31808
mp 30498 31809 4045
mp 22085 4045 31810
intro 31811
gen 31812
mp 30500 4045 31813
intro 31814
dne 31815
mp 22084 4045 31816
intro 31817
gen 31818
mp 30503 30573 31819
intro 31820
dne 31821
mp 2786 4045 31822
intro 31823
mp 30464 31497 31824
intro 31825
dne 31826
intro 31827
intro 31828
intro 31829
intro 31830
intro 31831
gen 31832
gen 31833
gen 31834
gen 31835
gen 31836
gen 31837
gen 31838
gen 31839
intro 31840
gen 31841
mp 30088 30462 31842
mp 2800 30001 31843
intro 31844
imp 13514 698
all 31846
imp 31847 89
imp 13510 31848
imp 31849 89
imp 31850 89
imp 387 31851
imp 31852 89
imp 31853 89
all 31854
imp 31855 89
imp 31856 89
all 31857
imp 31858 89
imp 13514 635
all 31860
imp 31861 89
imp 26945 31862
imp 31863 89
imp 31864 89
imp 387 31865
imp 31866 89
imp 31867 89
all 31868
imp 31869 89
imp 31870 89
all 31871
imp 31872 89
imp 31873 119
imp 31859 31874
imp 26919 31875
all 31876
all 31877
all 31878
all 31879
all 31880
all 31881
imp 2648 31882
all 31883
imp 4585 30113
imp 31885 89
imp 31886 89
imp 387 31887
imp 31888 89
imp 31889 89
all 31890
imp 31891 89
imp 31892 89
all 31893
imp 31894 89
imp 404 635
all 31896
imp 31897 89
imp 400 31898
imp 31899 89
imp 31900 89
imp 387 31901
imp 31902 89
imp 31903 89
all 31904
imp 31905 89
imp 31906 89
all 31907
imp 31908 89
imp 31909 119
imp 31895 31910
imp 26973 31911
all 31912
all 31913
all 31914
all 31915
all 31916
all 31917
ind 2648
imp 404 1618
all 31920
imp 31921 89
imp 400 31922
imp 31923 89
imp 31924 89
imp 387 31925
imp 31926 89
imp 31927 89
all 31928
imp 31929 89
imp 31930 89
all 31931
imp 31932 89
imp 31933 466
= 678 414
imp 31935 89
all 31936
imp 31937 89
imp 31938 89
imp 411 31939
imp 31940 89
imp 31941 440
imp 31942 89
imp 31943 89
imp 351 31944
imp 31945 89
imp 31946 89
all 31947
imp 31948 89
imp 31949 89
all 31950
imp 31951 89
imp 404 31952
all 31953
imp 31954 89
imp 400 31955
imp 31956 89
imp 31957 89
imp 387 31958
imp 31959 89
imp 31960 89
all 31961
imp 31962 89
imp 31963 89
all 31964
imp 31965 89
imp 31966 466
all 31967
spec 469 127 4045
spec 31968 17 31969
spec 31934 1 31970
mp 31909 31971 4045
subst 755 1 51 31972 13034
imp 404 9922
all 31974
imp 31975 89
imp 400 31976
imp 31977 89
imp 31978 89
imp 387 31979
imp 31980 89
imp 31981 89
all 31982
imp 31983 89
imp 31984 89
all 31985
imp 31986 89
imp 31987 466
imp 404 16473
all 31989
imp 31990 89
imp 400 31991
imp 31992 89
imp 31993 89
imp 387 31994
imp 31995 89
imp 31996 89
all 31997
imp 31998 89
imp 31999 89
all 32000
imp 32001 89
imp 32002 466
all 32003
spec 469 255 4045
spec 32004 142 32005
spec 31988 5 32006
mp 31895 32007 4045
subst 1349 51 1 31973 32008
intro 32009
intro 32010
intro 32011
gen 32012
gen 32013
gen 32014
gen 32015
gen 32016
gen 32017
mp 31918 31919 32018
imp 3487 3441
imp 32020 89
imp 32021 89
imp 387 32022
imp 32023 89
imp 32024 89
all 32025
imp 32026 89
imp 32027 89
all 32028
imp 32029 89
* 2580 405
s 32031
= 7 32032
imp 32033 89
all 32034
imp 32035 89
* 1 32032
+ 32037 5
= 412 32038
imp 32039 89
all 32040
imp 32041 89
imp 32042 89
imp 32036 32043
imp 32044 89
imp 32045 21596
imp 32046 89
imp 32047 89
imp 32030 32048
imp 32049 89
imp 32050 89
all 32051
imp 32052 89
imp 32053 89
all 32054
imp 13660 9922
all 32056
imp 32057 89
imp 27308 32058
imp 32059 89
imp 32060 89
imp 387 32061
imp 32062 89
imp 32063 89
all 32064
imp 32065 89
imp 32066 89
all 32067
imp 32068 89
imp 5510 10530
imp 32070 89
imp 32071 89
imp 387 32072
imp 32073 89
imp 32074 89
all 32075
imp 32076 89
imp 32077 89
all 32078
imp 32079 89
imp 27281 729
imp 32081 89
imp 32082 89
imp 32080 32083
imp 32084 89
imp 32085 89
all 32086
imp 32087 89
imp 32088 89
all 32089
imp 32090 89
imp 32069 32091
imp 609 2738
all 32093
imp 32094 89
imp 605 32095
imp 32096 89
imp 32097 89
imp 387 32098
imp 32099 89
imp 32100 89
all 32101
imp 32102 89
imp 32103 89
all 32104
imp 32105 89
imp 670 5045
all 32107
imp 32108 89
imp 666 32109
imp 32110 89
imp 32111 89
imp 387 32112
imp 32113 89
imp 32114 89
all 32115
imp 32116 89
imp 32117 89
all 32118
imp 32119 89
imp 866 729
imp 32121 89
imp 32122 89
imp 32120 32123
imp 32124 89
imp 32125 89
all 32126
imp 32127 89
imp 32128 89
all 32129
imp 32130 89
imp 32106 32131
all 32132
= 867 617
imp 32134 89
all 32135
imp 32136 89
imp 32137 89
imp 615 32138
imp 32139 89
imp 32140 440
imp 32141 89
imp 32142 89
imp 351 32143
imp 32144 89
imp 32145 89
all 32146
imp 32147 89
imp 32148 89
all 32149
imp 32150 89
imp 609 32151
all 32152
imp 32153 89
imp 605 32154
imp 32155 89
imp 32156 89
imp 387 32157
imp 32158 89
imp 32159 89
all 32160
imp 32161 89
imp 32162 89
all 32163
imp 32164 89
= 933 680
imp 32166 89
all 32167
imp 32168 89
imp 32169 89
imp 677 32170
imp 32171 89
imp 32172 440
imp 32173 89
imp 32174 89
imp 351 32175
imp 32176 89
imp 32177 89
all 32178
imp 32179 89
imp 32180 89
all 32181
imp 32182 89
imp 670 32183
all 32184
imp 32185 89
imp 666 32186
imp 32187 89
imp 32188 89
imp 387 32189
imp 32190 89
imp 32191 89
all 32192
imp 32193 89
imp 32194 89
all 32195
imp 32196 89
= 678 720
imp 32198 89
all 32199
imp 32200 89
imp 32201 89
imp 718 32202
imp 32203 89
imp 32204 729
imp 32205 89
imp 32206 89
imp 32197 32207
imp 32208 89
imp 32209 89
all 32210
imp 32211 89
imp 32212 89
all 32213
imp 32214 89
imp 32165 32215
all 32216
all 32217
spec 744 255 4045
spec 32218 142 32219
spec 32133 650 32220
spec 32092 5 32221
mp 31859 32222 4045
imp 5638 2738
all 32224
imp 32225 89
imp 5704 32226
imp 32227 89
imp 32228 89
imp 387 32229
imp 32230 89
imp 32231 89
all 32232
imp 32233 89
imp 32234 89
all 32235
imp 32236 89
* 2691 405
s 32238
= 7 32239
imp 32240 89
all 32241
imp 32242 89
* 1 32239
+ 32244 5
= 412 32245
imp 32246 89
all 32247
imp 32248 89
imp 32249 89
imp 32243 32250
imp 32251 89
imp 32252 16614
imp 32253 89
imp 32254 89
imp 32237 32255
imp 32256 89
imp 32257 89
all 32258
imp 32259 89
imp 32260 89
all 32261
imp 15939 30062
imp 32263 89
imp 32264 89
imp 387 32265
imp 32266 89
imp 32267 89
all 32268
imp 32269 89
imp 32270 89
all 32271
imp 32272 89
imp 3201 9922
all 32274
imp 32275 89
imp 16636 32276
imp 32277 89
imp 32278 89
imp 387 32279
imp 32280 89
imp 32281 89
all 32282
imp 32283 89
imp 32284 89
all 32285
imp 32286 89
imp 5861 3826
all 32288
imp 32289 89
imp 5945 32290
imp 32291 89
imp 32292 89
imp 387 32293
imp 32294 89
imp 32295 89
all 32296
imp 32297 89
imp 32298 89
all 32299
imp 32300 89
imp 27794 729
imp 32302 89
imp 32303 89
imp 32301 32304
imp 32305 89
imp 32306 89
all 32307
imp 32308 89
imp 32309 89
all 32310
imp 32311 89
imp 32287 32312
spec 32133 412 32220
spec 32313 17 32314
mp 32273 32315 4045
imp 28013 16586
imp 32317 89
imp 32318 89
imp 387 32319
imp 32320 89
imp 32321 89
all 32322
imp 32323 89
imp 32324 89
all 32325
imp 32326 89
imp 28046 16653
imp 32328 89
imp 32329 89
imp 387 32330
imp 32331 89
imp 32332 89
all 32333
imp 32334 89
imp 32335 89
all 32336
imp 32337 89
imp 7892 32290
imp 32339 89
imp 32340 89
imp 387 32341
imp 32342 89
imp 32343 89
all 32344
imp 32345 89
imp 32346 89
all 32347
imp 32348 89
imp 32349 28072
imp 32338 32350
imp 28034 32351
imp 6101 5484
all 32353
imp 32354 89
imp 6153 32355
imp 32356 89
imp 32357 89
imp 387 32358
imp 32359 89
imp 32360 89
all 32361
imp 32362 89
imp 32363 89
all 32364
imp 32365 89
imp 14289 30576
imp 32367 89
imp 32368 89
imp 387 32369
imp 32370 89
imp 32371 89
all 32372
imp 32373 89
imp 32374 89
all 32375
imp 32376 89
imp 32377 119
imp 32366 32378
imp 28078 32379
all 32380
imp 3737 3702
all 32382
imp 32383 89
imp 3931 32384
imp 32385 89
imp 32386 89
imp 387 32387
imp 32388 89
imp 32389 89
all 32390
imp 32391 89
imp 32392 89
all 32393
imp 32394 89
imp 3737 16750
all 32396
imp 32397 89
imp 14388 32398
imp 32399 89
imp 32400 89
imp 387 32401
imp 32402 89
imp 32403 89
all 32404
imp 32405 89
imp 32406 89
all 32407
imp 32408 89
imp 32409 119
imp 32395 32410
imp 28107 32411
all 32412
all 32413
imp 6441 4993
all 32415
imp 32416 89
imp 6467 32417
imp 32418 89
imp 32419 89
imp 387 32420
imp 32421 89
imp 32422 89
all 32423
imp 32424 89
imp 32425 89
all 32426
imp 32427 89
imp 6441 635
all 32429
imp 32430 89
imp 23974 32431
imp 32432 89
imp 32433 89
imp 387 32434
imp 32435 89
imp 32436 89
all 32437
imp 32438 89
imp 32439 89
all 32440
imp 32441 89
imp 32442 119
imp 32428 32443
imp 28153 32444
all 32445
all 32446
all 32447
imp 6888 30949
all 32449
imp 32450 89
imp 6884 32451
imp 32452 89
imp 32453 89
imp 387 32454
imp 32455 89
imp 32456 89
all 32457
imp 32458 89
imp 32459 89
all 32460
imp 32461 89
imp 6888 635
all 32463
imp 32464 89
imp 24124 32465
imp 32466 89
imp 32467 89
imp 387 32468
imp 32469 89
imp 32470 89
all 32471
imp 32472 89
imp 32473 89
all 32474
imp 32475 89
imp 32476 119
imp 32462 32477
imp 28202 32478
all 32479
all 32480
all 32481
all 32482
imp 6983 698
all 32484
imp 32485 89
imp 6979 32486
imp 32487 89
imp 32488 89
imp 387 32489
imp 32490 89
imp 32491 89
all 32492
imp 32493 89
imp 32494 89
all 32495
imp 32496 89
imp 6983 635
all 32498
imp 32499 89
imp 24269 32500
imp 32501 89
imp 32502 89
imp 387 32503
imp 32504 89
imp 32505 89
all 32506
imp 32507 89
imp 32508 89
all 32509
imp 32510 89
imp 32511 119
imp 32497 32512
imp 28244 32513
all 32514
all 32515
all 32516
all 32517
all 32518
spec 32519 477 4045
spec 32483 412 32520
spec 32448 405 32521
spec 32414 650 32522
spec 32381 127 32523
spec 32352 5 32524
mp 28031 32525 28315
mp 32327 32526 4045
mp 32237 32527 4045
subst 4150 127 5 32528 6778
= 388 16599
imp 32530 89
all 32531
imp 32532 89
+ 16604 127
= 671 32534
imp 32535 89
all 32536
imp 32537 89
imp 32538 89
imp 32533 32539
imp 32540 89
= 254 16666
imp 32542 89
all 32543
imp 32544 89
+ 16671 142
= 678 32546
imp 32547 89
all 32548
imp 32549 89
imp 32550 89
imp 32545 32551
imp 32552 89
imp 16679 5162
imp 32553 32554
imp 28363 119
imp 28470 32556
all 32557
spec 30341 671 30362
spec 32558 17 32559
spec 32555 1 32560
mp 32541 32561 4045
imp 27794 16679
imp 20972 32563
spec 31499 671 4045
spec 32564 1 32565
mp 20968 32566 20983
mp 32252 32567 4045
mp 16612 32562 32568
subst 1093 17 1 32569 6787
subst 28320 1 17 32570 28575
subst 28001 5 127 32529 32571
subst 28000 59 142 23764 32572
subst 8162 1301 255 23760 32573
intro 32574
mp 32253 4045 20990
intro 32576
dne 32577
mp 16613 32575 32578
intro 32579
mp 32252 4045 4045
intro 32581
intro 32582
mp 32253 4045 32583
intro 32584
dne 32585
mp 32252 32580 32586
intro 32587
mp 32254 4045 4045
intro 32589
intro 32590
mp 32256 4045 32591
intro 32592
dne 32593
mp 32254 32588 32594
intro 32595
mp 32237 4045 4045
intro 32597
intro 32598
mp 32256 4045 32599
intro 32600
dne 32601
mp 32237 32596 32602
intro 32603
mp 32257 32604 4045
mp 17430 4045 32605
intro 32606
gen 32607
mp 32259 4045 32608
intro 32609
dne 32610
mp 17429 4045 32611
intro 32612
gen 32613
mp 32262 32316 32614
intro 32615
dne 32616
intro 32617
mp 32046 4045 22708
intro 32619
dne 32620
mp 21595 32618 32621
intro 32622
mp 32045 4045 4045
intro 32624
intro 32625
mp 32046 4045 32626
intro 32627
dne 32628
mp 32045 32623 32629
intro 32630
mp 32047 4045 4045
intro 32632
intro 32633
mp 32049 4045 32634
intro 32635
dne 32636
mp 32047 32631 32637
intro 32638
mp 32030 4045 4045
intro 32640
intro 32641
mp 32049 4045 32642
intro 32643
dne 32644
mp 32030 32639 32645
intro 32646
mp 32050 32647 4045
mp 16823 4045 32648
intro 32649
gen 32650
mp 32052 4045 32651
intro 32652
dne 32653
mp 37 4045 32654
intro 32655
gen 32656
mp 32055 32223 32657
intro 32658
dne 32659
intro 32660
intro 32661
intro 32662
gen 32663
gen 32664
gen 32665
gen 32666
gen 32667
gen 32668
intro 32669
gen 32670
mp 31884 32019 32671
mp 2649 31845 32672
intro 32673
imp 917 89
all 32675
imp 32676 89
imp 2553 32677
all 32678
imp 576 89
all 32680
imp 32681 89
ind 2553
spec 32680 51 4045
= 477 2266
imp 32685 89
all 32686
imp 32687 89
imp 32688 89
imp 2264 32689
imp 32690 89
imp 32691 546
imp 32692 89
imp 32693 89
all 32694
imp 32695 89
imp 32696 440
imp 32697 89
imp 32698 89
imp 351 32699
imp 32700 89
imp 32701 89
all 32702
imp 32703 89
imp 32704 89
all 32705
imp 32706 89
imp 404 32707
all 32708
imp 32709 89
imp 387 32710
imp 32711 89
imp 32712 89
imp 387 32713
imp 32714 89
imp 32715 89
all 32716
imp 32717 89
imp 32718 89
all 32719
imp 32720 89
imp 2273 887
imp 32722 89
imp 32723 89
all 32724
imp 32725 89
imp 32726 440
imp 32727 89
imp 32728 89
imp 351 32729
imp 32730 89
imp 32731 89
all 32732
imp 32733 89
imp 32734 89
all 32735
imp 32736 89
imp 404 32737
all 32738
imp 32739 89
imp 387 32740
imp 32741 89
imp 32742 89
imp 387 32743
imp 32744 89
imp 32745 89
all 32746
imp 32747 89
imp 32748 89
all 32749
imp 32750 89
all 32751
= 2439 2276
imp 32753 89
all 32754
imp 32755 89
imp 32756 89
all 32757
imp 32758 89
imp 32759 536
imp 32760 89
imp 32761 89
all 32762
imp 32763 89
imp 207 32764
imp 32765 89
imp 488 32766
imp 32767 89
imp 32768 89
imp 2273 32769
imp 32770 89
imp 32771 89
all 32772
imp 32773 89
imp 32774 440
imp 32775 89
imp 32776 89
imp 351 32777
imp 32778 89
imp 32779 89
all 32780
imp 32781 89
imp 32782 89
all 32783
imp 32784 89
imp 404 32785
all 32786
imp 32787 89
imp 387 32788
imp 32789 89
imp 32790 89
imp 387 32791
imp 32792 89
imp 32793 89
all 32794
imp 32795 89
imp 32796 89
all 32797
imp 32798 89
all 32799
all 32800
spec 2326 127 4045
spec 32801 17 32802
spec 32752 5 32803
spec 32721 1 32804
mp 2323 32684 32805
intro 32806
mp 32682 32683 32807
= 388 2200
imp 32809 89
all 32810
imp 32811 89
+ 2205 127
= 17 32813
imp 32814 89
all 32815
imp 32816 89
imp 32817 89
imp 32812 32818
imp 32819 89
imp 32820 2516
imp 32821 89
imp 32822 89
imp 387 32823
imp 32824 89
imp 32825 89
all 32826
imp 32827 89
imp 32828 89
all 32829
imp 32830 89
imp 32831 89
all 32832
imp 32833 89
imp 2513 89
all 32835
imp 363 89
all 32837
imp 2575 89
all 32839
imp 32840 89
= 405 315
imp 32842 89
all 32843
imp 32844 89
imp 32845 89
imp 313 32846
imp 32847 89
imp 32848 89
all 32849
imp 32850 89
all 32851
spec 1729 127 4045
spec 32852 17 32853
spec 32841 5 32854
imp 1024 89
all 32856
imp 32857 89
+ 671 510
+ 2490 512
= 32859 32860
imp 32861 89
all 32862
imp 32863 89
imp 32864 89
all 32865
imp 32866 89
imp 32867 22414
imp 32868 89
imp 32869 89
all 32870
imp 32871 89
imp 22372 32872
imp 32873 89
imp 1319 32874
imp 32875 89
imp 32876 89
all 32877
+ 678 1206
+ 148 1208
= 32879 32880
imp 32881 89
all 32882
imp 32883 89
imp 32884 89
all 32885
imp 32886 89
imp 32887 22484
imp 32888 89
imp 32889 89
all 32890
imp 32891 89
imp 1450 32892
imp 32893 89
imp 22473 32894
imp 32895 89
imp 32896 89
all 32897
imp 32898 89
spec 2422 1 4045
spec 2421 650 32900
spec 32899 255 32901
* 651 405
s 32903
= 7 32904
imp 32905 89
all 32906
imp 32907 89
* 1 32904
+ 32909 5
= 412 32910
imp 32911 89
all 32912
imp 32913 89
imp 32914 89
imp 32908 32915
imp 32916 89
imp 32917 2293
imp 32918 89
imp 32919 89
all 32920
imp 32921 89
imp 32922 89
all 32923
imp 32924 89
spec 32923 1 4045
= 184 714
imp 32927 89
all 32928
imp 32929 89
+ 719 17
= 650 32931
imp 32932 89
all 32933
imp 32934 89
imp 32935 89
imp 32930 32936
imp 32937 89
imp 32938 32877
imp 32939 89
spec 1022 5 4045
mp 32938 4045 4045
mp 32876 32942 4045
intro 32943
mp 32940 32941 32944
intro 32945
mp 1024 32926 32946
intro 32947
mp 32925 4045 32948
intro 32949
gen 32950
mp 32878 32902 32951
intro 32952
dne 32953
mp 32858 4045 32954
intro 32955
gen 32956
mp 32838 32855 32957
intro 32958
dne 32959
s 651
* 32961 5
s 32962
= 388 32963
imp 32964 89
all 32965
imp 32966 89
* 1 32963
+ 32968 127
= 17 32969
imp 32970 89
all 32971
imp 32972 89
imp 32973 89
imp 32967 32974
imp 32975 89
= 7 3663
imp 32977 89
all 32978
imp 32979 89
imp 32980 970
all 32981
imp 32982 89
imp 32976 32983
imp 32984 89
imp 32985 89
imp 387 32986
imp 32987 89
imp 32988 89
all 32989
imp 32990 89
imp 32991 89
all 32992
imp 32993 89
imp 32994 89
all 32995
imp 32996 89
spec 32995 59 4045
imp 3464 973
imp 32999 89
imp 33000 89
imp 387 33001
imp 33002 89
imp 33003 89
all 33004
imp 33005 89
imp 33006 89
all 33007
imp 33008 89
s 22086
+ 33010 1
= 33011 32963
imp 33012 89
all 33013
imp 33014 89
+ 32968 22086
= 17 33016
imp 33017 89
all 33018
imp 33019 89
imp 33020 89
imp 33015 33021
imp 33022 89
imp 33023 32983
imp 33024 89
imp 33025 89
imp 387 33026
imp 33027 89
imp 33028 89
all 33029
imp 33030 89
imp 33031 89
all 33032
imp 33033 89
imp 1024 33034
imp 33009 33035
imp 8492 27204
all 33037
imp 33038 89
imp 14844 33039
imp 33040 89
imp 33041 89
imp 387 33042
imp 33043 89
imp 33044 89
all 33045
imp 33046 89
imp 33047 89
all 33048
imp 33049 89
= 2197 13108
imp 33051 89
all 33052
imp 33053 89
+ 13113 1333
= 17 33055
imp 33056 89
all 33057
imp 33058 89
imp 33059 89
imp 33054 33060
imp 33061 89
imp 13125 27204
all 33063
imp 33064 89
imp 33062 33065
imp 33066 89
imp 33067 89
imp 387 33068
imp 33069 89
imp 33070 89
all 33071
imp 33072 89
imp 33073 89
all 33074
imp 33075 89
imp 32922 33076
imp 33050 33077
all 33078
imp 2181 16044
all 33080
imp 33081 89
imp 2177 33082
imp 33083 89
imp 33084 89
imp 387 33085
imp 33086 89
imp 33087 89
all 33088
imp 33089 89
imp 33090 89
all 33091
imp 33092 89
imp 2217 16044
all 33094
imp 33095 89
imp 2213 33096
imp 33097 89
imp 33098 89
imp 387 33099
imp 33100 89
imp 33101 89
all 33102
imp 33103 89
imp 33104 89
all 33105
imp 33106 89
imp 551 33107
imp 33093 33108
all 33109
all 33110
= 935 2431
imp 33112 89
all 33113
imp 33114 89
imp 33115 89
imp 2429 33116
imp 33117 89
imp 33118 3523
imp 33119 89
imp 33120 89
all 33121
imp 33122 89
imp 33123 440
imp 33124 89
imp 33125 89
imp 351 33126
imp 33127 89
imp 33128 89
all 33129
imp 33130 89
imp 33131 89
all 33132
imp 33133 89
imp 2181 33134
all 33135
imp 33136 89
imp 2177 33137
imp 33138 89
imp 33139 89
imp 387 33140
imp 33141 89
imp 33142 89
all 33143
imp 33144 89
imp 33145 89
all 33146
imp 33147 89
= 671 720
imp 33149 89
all 33150
imp 33151 89
imp 33152 89
imp 718 33153
imp 33154 89
imp 33155 887
imp 33156 89
imp 33157 89
all 33158
imp 33159 89
imp 2217 33134
all 33161
imp 33162 89
imp 2213 33163
imp 33164 89
imp 33165 89
imp 387 33166
imp 33167 89
imp 33168 89
all 33169
imp 33170 89
imp 33171 89
all 33172
imp 33173 89
imp 33160 33174
imp 33148 33175
all 33176
all 33177
all 33178
imp 2438 3238
imp 33180 89
imp 33181 89
all 33182
imp 33183 89
imp 33184 440
imp 33185 89
imp 33186 89
imp 351 33187
imp 33188 89
imp 33189 89
all 33190
imp 33191 89
imp 33192 89
all 33193
imp 33194 89
imp 2181 33195
all 33196
imp 33197 89
imp 2177 33198
imp 33199 89
imp 33200 89
imp 387 33201
imp 33202 89
imp 33203 89
all 33204
imp 33205 89
imp 33206 89
all 33207
imp 33208 89
imp 727 2458
imp 33210 89
imp 33211 89
all 33212
imp 33213 89
imp 2217 33195
all 33215
imp 33216 89
imp 2213 33217
imp 33218 89
imp 33219 89
imp 387 33220
imp 33221 89
imp 33222 89
all 33223
imp 33224 89
imp 33225 89
all 33226
imp 33227 89
imp 33214 33228
imp 33209 33229
all 33230
all 33231
all 33232
all 33233
= 16211 2441
imp 33235 89
all 33236
imp 33237 89
imp 33238 89
all 33239
imp 33240 89
imp 33241 536
imp 33242 89
imp 33243 89
all 33244
imp 33245 89
imp 207 33246
imp 33247 89
imp 488 33248
imp 33249 89
imp 33250 89
imp 2438 33251
imp 33252 89
imp 33253 89
all 33254
imp 33255 89
imp 33256 440
imp 33257 89
imp 33258 89
imp 351 33259
imp 33260 89
imp 33261 89
all 33262
imp 33263 89
imp 33264 89
all 33265
imp 33266 89
imp 2181 33267
all 33268
imp 33269 89
imp 2177 33270
imp 33271 89
imp 33272 89
imp 387 33273
imp 33274 89
imp 33275 89
all 33276
imp 33277 89
imp 33278 89
all 33279
imp 33280 89
= 934 2491
imp 33282 89
all 33283
imp 33284 89
imp 33285 89
all 33286
imp 33287 89
imp 33288 536
imp 33289 89
imp 33290 89
all 33291
imp 33292 89
imp 207 33293
imp 33294 89
imp 488 33295
imp 33296 89
imp 33297 89
imp 727 33298
imp 33299 89
imp 33300 89
all 33301
imp 33302 89
imp 2217 33267
all 33304
imp 33305 89
imp 2213 33306
imp 33307 89
imp 33308 89
imp 387 33309
imp 33310 89
imp 33311 89
all 33312
imp 33313 89
imp 33314 89
all 33315
imp 33316 89
imp 33303 33317
imp 33281 33318
all 33319
all 33320
all 33321
all 33322
all 33323
spec 2535 650 4045
spec 33324 255 33325
spec 33234 142 33326
spec 33179 127 33327
spec 33111 17 33328
spec 33079 5 33329
spec 33036 1 33330
mp 2488 33331 4045
mp 2513 33332 4045
mp 2527 32998 33333
intro 33334
mp 32997 4045 33335
intro 33336
gen 33337
mp 32836 32960 33338
intro 33339
dne 33340
mp 32834 4045 33341
intro 33342
gen 33343
mp 2552 4045 33344
intro 33345
dne 33346
intro 33347
gen 33348
mp 32679 32808 33349
gen 33350
gen 33351
gen 33352
gen 33353
mp 2558 32674 33354
intro 33355
s 7797
+ 33357 1
= 33358 32963
imp 33359 89
all 33360
imp 33361 89
+ 32968 7797
= 17 33363
imp 33364 89
all 33365
imp 33366 89
imp 33367 89
imp 33362 33368
imp 33369 89
imp 33370 32983
imp 33371 89
imp 33372 89
imp 387 33373
imp 33374 89
imp 33375 89
all 33376
imp 33377 89
imp 33378 89
all 33379
imp 33380 89
s 7799
+ 33382 1
= 33383 13108
imp 33384 89
all 33385
imp 33386 89
+ 13113 7799
= 17 33388
imp 33389 89
all 33390
imp 33391 89
imp 33392 89
imp 33387 33393
imp 33394 89
imp 33395 33065
imp 33396 89
imp 33397 89
imp 387 33398
imp 33399 89
imp 33400 89
all 33401
imp 33402 89
imp 33403 89
all 33404
imp 33405 89
imp 2575 322
imp 26916 33407
all 33408
all 33409
imp 33410 89
imp 33395 33411
imp 33412 89
imp 33413 89
all 33414
imp 33415 89
imp 33416 89
all 33417
= 388 13338
imp 33419 89
all 33420
imp 33421 89
+ 13343 127
= 17 33423
imp 33424 89
all 33425
imp 33426 89
imp 33427 89
imp 33422 33428
imp 33429 89
= 184 4948
imp 33431 89
all 33432
imp 33433 89
imp 1647 322
imp 33434 33435
all 33436
all 33437
imp 33438 89
imp 33430 33439
imp 33440 89
imp 33441 89
all 33442
imp 33443 89
imp 33444 89
all 33445
imp 33446 89
= 477 1919
imp 33448 89
all 33449
imp 33450 89
imp 33451 89
imp 1917 33452
imp 33453 89
imp 33454 322
imp 1911 33455
all 33456
all 33457
imp 33458 89
imp 1592 33459
imp 33460 89
imp 33461 89
all 33462
imp 33463 89
imp 33464 89
all 33465
imp 33466 89
all 33467
all 33468
spec 1942 5 4045
spec 33469 1 33470
spec 1940 253 33471
spec 33447 1301 33472
= 3780 13338
imp 33474 89
all 33475
imp 33476 89
+ 13343 3778
= 17 33478
imp 33479 89
all 33480
imp 33481 89
imp 33482 89
imp 33477 33483
imp 33484 89
imp 13355 16044
all 33486
imp 33487 89
imp 33485 33488
imp 33489 89
imp 33490 89
imp 387 33491
imp 33492 89
imp 33493 89
all 33494
imp 33495 89
imp 33496 89
all 33497
imp 33498 89
s 8159
+ 33500 1
= 33501 13497
imp 33502 89
all 33503
imp 33504 89
+ 13502 8159
= 17 33506
imp 33507 89
all 33508
imp 33509 89
imp 33510 89
imp 33505 33511
imp 33512 89
imp 13514 16365
all 33514
imp 33515 89
imp 33513 33516
imp 33517 89
imp 33518 89
imp 387 33519
imp 33520 89
imp 33521 89
all 33522
imp 33523 89
imp 33524 89
all 33525
imp 33526 89
= 127 380
imp 33528 89
all 33529
imp 33530 89
imp 33531 89
imp 378 33532
imp 33533 89
= 127 33478
imp 33535 89
all 33536
imp 33537 89
imp 33538 89
imp 33477 33539
imp 33540 89
= 650 344
imp 33542 89
all 33543
imp 33544 89
imp 33545 89
imp 342 33546
imp 33547 89
= 650 432
imp 33549 89
all 33550
imp 33551 89
imp 33552 89
imp 430 33553
imp 33554 89
imp 33555 89
imp 16033 33556
imp 33557 89
imp 33558 89
imp 33548 33559
imp 33560 89
imp 33561 89
all 33562
imp 33563 89
imp 33564 89
all 33565
imp 33566 89
imp 13355 33567
all 33568
imp 33569 89
imp 33541 33570
imp 33571 89
imp 33572 89
imp 33534 33573
imp 33574 89
imp 33575 89
all 33576
imp 33577 89
spec 33525 5 4045
spec 33576 1 4045
* 51 127
s 33581
= 372 33582
imp 33583 89
all 33584
imp 33585 89
* 1 33582
+ 33587 51
= 142 33588
imp 33589 89
all 33590
imp 33591 89
imp 33592 89
imp 33586 33593
imp 33594 89
= 583 3663
imp 33596 89
all 33597
imp 33598 89
= 583 3781
imp 33600 89
all 33601
imp 33602 89
* 51 142
s 33604
= 7 33605
imp 33606 89
all 33607
imp 33608 89
* 1 33605
+ 33610 5
= 255 33611
imp 33612 89
all 33613
imp 33614 89
imp 33615 89
imp 33609 33616
imp 33617 89
* 51 17
s 33619
= 7 33620
imp 33621 89
all 33622
imp 33623 89
* 1 33620
+ 33625 5
= 127 33626
imp 33627 89
all 33628
imp 33629 89
imp 33630 89
imp 33624 33631
imp 33632 89
imp 33618 33633
imp 33603 33634
spec 33409 0 4045
spec 33635 51 33636
spec 1061 650 4045
mp 33599 33637 33638
mp 33595 33639 4045
mp 387 4045 33640
mp 33395 4045 4045
= 1 405
imp 33643 89
* 424 650
s 33645
= 423 33646
imp 33647 89
all 33648
imp 33649 89
* 1 33646
+ 33651 69
= 405 33652
imp 33653 89
all 33654
imp 33655 89
imp 33656 89
imp 33650 33657
imp 33658 89
imp 33659 89
imp 27193 33660
imp 33661 89
imp 33662 89
imp 21178 33663
imp 33664 89
imp 33665 89
all 33666
imp 33667 89
imp 33668 89
all 33669
= 184 407
imp 33671 89
all 33672
imp 33673 89
+ 413 17
= 412 33675
imp 33676 89
all 33677
imp 33678 89
imp 33679 89
imp 33674 33680
imp 33681 89
* 424 405
s 33683
= 423 33684
imp 33685 89
all 33686
imp 33687 89
* 1 33684
+ 33689 69
= 412 33690
imp 33691 89
all 33692
imp 33693 89
imp 33694 89
imp 33688 33695
imp 33696 89
imp 33697 89
imp 16033 33698
imp 33699 89
imp 33700 89
imp 33682 33701
imp 33702 89
imp 33703 89
all 33704
imp 33705 89
imp 33706 89
all 33707
imp 33708 89
imp 3800 33709
spec 33710 1 4045
mp 8492 33711 4045
* 590 255
s 33713
= 423 33714
imp 33715 89
all 33716
imp 33717 89
* 1 33714
+ 33719 69
= 650 33720
imp 33721 89
all 33722
imp 33723 89
imp 33724 89
imp 33718 33725
imp 33726 89
imp 33727 89
imp 21758 33728
imp 33729 89
imp 33730 89
imp 32938 33731
imp 33732 89
imp 33733 89
all 33734
imp 33735 89
imp 33736 89
all 33737
imp 33738 89
= 184 986
imp 33740 89
all 33741
imp 33742 89
+ 991 17
= 405 33744
imp 33745 89
all 33746
imp 33747 89
imp 33748 89
imp 33743 33749
imp 33750 89
* 651 867
s 33752
= 7 33753
imp 33754 89
all 33755
imp 33756 89
* 1 33753
+ 33758 5
= 935 33759
imp 33760 89
all 33761
imp 33762 89
imp 33763 89
imp 33757 33764
imp 33765 89
imp 33766 3523
imp 33767 89
imp 33768 89
all 33769
imp 33770 89
* 2198 650
s 33772
= 423 33773
imp 33774 89
all 33775
imp 33776 89
* 1 33773
+ 33778 69
= 405 33779
imp 33780 89
all 33781
imp 33782 89
imp 33783 89
imp 33777 33784
imp 33785 89
imp 33786 89
imp 33771 33787
imp 33788 89
imp 33789 89
imp 33751 33790
imp 33791 89
imp 33792 89
all 33793
imp 33794 89
imp 33795 89
all 33796
imp 33797 89
= 388 714
imp 33799 89
all 33800
imp 33801 89
+ 719 127
= 650 33803
imp 33804 89
all 33805
imp 33806 89
imp 33807 89
imp 33802 33808
imp 33809 89
s 163
+ 33811 1
= 33812 33714
imp 33813 89
all 33814
imp 33815 89
+ 33719 163
= 650 33817
imp 33818 89
all 33819
imp 33820 89
imp 33821 89
imp 33816 33822
imp 33823 89
imp 33824 89
imp 21758 33825
imp 33826 89
imp 33827 89
imp 33810 33828
imp 33829 89
imp 33830 89
all 33831
imp 33832 89
spec 33796 5 4045
spec 33831 1 4045
= 388 4948
imp 33836 89
all 33837
imp 33838 89
= 254 2691
imp 33840 89
all 33841
imp 33842 89
imp 2273 727
imp 33843 33844
= 184 2708
imp 33846 89
all 33847
imp 33848 89
imp 33849 1959
all 33850
spec 33851 17 4045
spec 33845 5 33852
mp 33839 33853 4045
mp 21178 33854 4045
mp 351 4045 33855
mp 27193 4045 4045
= 21263 4948
imp 33858 89
all 33859
imp 33860 89
= 21251 2691
imp 33862 89
all 33863
imp 33864 89
* 590 405
s 33866
= 7 33867
imp 33868 89
all 33869
imp 33870 89
* 1 33867
+ 33872 5
= 412 33873
imp 33874 89
all 33875
imp 33876 89
imp 33877 89
imp 33871 33878
imp 33879 89
= 7 33714
imp 33881 89
all 33882
imp 33883 89
+ 33719 5
= 650 33885
imp 33886 89
all 33887
imp 33888 89
imp 33889 89
imp 33884 33890
imp 33891 89
imp 33880 33892
imp 33865 33893
spec 33851 183 4045
spec 33894 59 33895
spec 21256 477 21257
mp 12856 33897 4045
mp 33861 33896 33898
mp 33659 33899 4045
mp 439 33857 33900
intro 33901
mp 27195 33856 33902
intro 33903
mp 27198 33835 33904
intro 33905
mp 33833 33834 33906
intro 33907
intro 33908
mp 33659 4045 4045
intro 33910
intro 33911
mp 33661 4045 33912
intro 33913
dne 33914
mp 33659 33909 33915
intro 33916
intro 33857
intro 33918
mp 33661 4045 33919
intro 33920
dne 33921
mp 27193 33917 33922
intro 33923
mp 33662 4045 4045
intro 33925
intro 33926
mp 33664 4045 33927
intro 33928
dne 33929
mp 33662 33924 33930
intro 33931
mp 21178 4045 4045
intro 33933
intro 33934
mp 33664 4045 33935
intro 33936
dne 33937
mp 21178 33932 33938
intro 33939
mp 33665 33940 4045
mp 33798 4045 33941
intro 33942
gen 33943
mp 33667 4045 33944
intro 33945
dne 33946
mp 33739 4045 33947
intro 33948
gen 33949
mp 33670 33712 33950
intro 33951
dne 33952
intro 33953
= 8 412
imp 33955 89
all 33956
imp 33957 89
spec 225 1 4045
spec 224 405 33959
spec 1140 1 4045
spec 1139 405 33961
mp 13125 33962 4045
mp 33958 33960 33963
mp 33644 33964 4045
mp 8492 33954 33965
mp 27204 4045 33966
intro 33967
= 184 1758
imp 33969 89
all 33970
imp 33971 89
+ 21345 17
= 650 33973
imp 33974 89
all 33975
imp 33976 89
imp 33977 89
imp 33972 33978
imp 33979 89
* 424 255
s 33981
= 423 33982
imp 33983 89
all 33984
imp 33985 89
* 1 33982
+ 33987 69
= 650 33988
imp 33989 89
all 33990
imp 33991 89
imp 33992 89
imp 33986 33993
imp 33994 89
imp 33995 89
imp 16033 33996
imp 33997 89
imp 33998 89
imp 33980 33999
imp 34000 89
imp 34001 89
all 34002
imp 34003 89
imp 34004 89
all 34005
imp 34006 89
subst 755 1 405 4045 13034
* 2580 127
s 34009
= 4947 34010
imp 34011 89
all 34012
imp 34013 89
* 1 34010
+ 34015 412
= 142 34016
imp 34017 89
all 34018
imp 34019 89
imp 34020 89
imp 34014 34021
imp 34022 89
* 4948 678
s 34024
= 7 34025
imp 34026 89
all 34027
imp 34028 89
* 1 34025
+ 34030 5
= 491 34031
imp 34032 89
all 34033
imp 34034 89
imp 34035 89
imp 34029 34036
imp 34037 89
imp 34038 954
imp 34039 89
imp 34040 89
all 34041
imp 34042 89
s 2936
+ 34044 1
* 13495 127
s 34046
= 34045 34047
imp 34048 89
all 34049
imp 34050 89
* 1 34047
+ 34052 2936
= 142 34053
imp 34054 89
all 34055
imp 34056 89
imp 34057 89
imp 34051 34058
imp 34059 89
imp 34060 89
imp 34043 34061
imp 34062 89
imp 34063 89
imp 34023 34064
imp 34065 89
imp 34066 89
all 34067
imp 34068 89
* 4948 142
s 34070
= 184 34071
imp 34072 89
all 34073
imp 34074 89
* 1 34071
+ 34076 17
= 255 34077
imp 34078 89
all 34079
imp 34080 89
imp 34081 89
imp 34075 34082
imp 34083 89
* 2691 491
s 34085
= 7 34086
imp 34087 89
all 34088
imp 34089 89
* 1 34086
+ 34091 5
= 489 34092
imp 34093 89
all 34094
imp 34095 89
imp 34096 89
imp 34090 34097
imp 34098 89
imp 34099 3018
imp 34100 89
imp 34101 89
all 34102
imp 34103 89
* 13641 142
s 34105
= 423 34106
imp 34107 89
all 34108
imp 34109 89
* 1 34106
+ 34111 69
= 255 34112
imp 34113 89
all 34114
imp 34115 89
imp 34116 89
imp 34110 34117
imp 34118 89
imp 34119 89
imp 34104 34120
imp 34121 89
imp 34122 89
imp 34084 34123
imp 34124 89
imp 34125 89
all 34126
imp 34127 89
imp 34128 89
spec 34129 650 4045
* 3781 17
s 34131
= 3664 34132
imp 34133 89
all 34134
imp 34135 89
* 1 34132
+ 34137 405
= 127 34138
imp 34139 89
all 34140
imp 34141 89
imp 34142 89
imp 34136 34143
imp 34144 89
* 2580 671
s 34146
= 7 34147
imp 34148 89
all 34149
imp 34150 89
* 1 34147
+ 34152 5
= 678 34153
imp 34154 89
all 34155
imp 34156 89
imp 34157 89
imp 34151 34158
imp 34159 89
imp 2448 22550
imp 34161 89
imp 34162 89
all 34163
imp 34164 89
imp 207 34165
imp 34166 89
imp 22536 34167
imp 34168 89
imp 34169 89
imp 34160 34170
imp 34171 89
imp 34172 89
all 34173
imp 34174 89
* 13336 17
s 34176
= 3780 34177
imp 34178 89
all 34179
imp 34180 89
* 1 34177
+ 34182 3778
= 127 34183
imp 34184 89
all 34185
imp 34186 89
imp 34187 89
imp 34181 34188
imp 34189 89
imp 34190 89
imp 34175 34191
imp 34192 89
imp 34193 89
imp 34145 34194
imp 34195 89
spec 34067 255 4045
* 3781 142
s 34198
= 3664 34199
imp 34200 89
all 34201
imp 34202 89
* 1 34199
+ 34204 405
= 255 34205
imp 34206 89
all 34207
imp 34208 89
imp 34209 89
imp 34203 34210
imp 34211 89
= 4947 3781
imp 34213 89
all 34214
imp 34215 89
= 5191 2580
imp 34217 89
all 34218
imp 34219 89
* 2580 255
s 34221
= 7 34222
imp 34223 89
all 34224
imp 34225 89
* 1 34222
+ 34227 5
= 650 34228
imp 34229 89
all 34230
imp 34231 89
imp 34232 89
imp 34226 34233
imp 34234 89
= 7 34010
imp 34236 89
all 34237
imp 34238 89
+ 34015 5
= 142 34240
imp 34241 89
all 34242
imp 34243 89
imp 34244 89
imp 34239 34245
imp 34246 89
imp 34235 34247
imp 34220 34248
imp 1647 809
imp 33434 34250
all 34251
spec 34252 405 4045
spec 34249 650 34253
spec 107 3663 4045
mp 34216 34254 34255
mp 34212 34256 4045
mp 34145 4045 34257
mp 34175 4045 4045
mp 34190 34259 4045
intro 34260
mp 34193 34258 34261
intro 34262
mp 34196 34197 34263
intro 34264
mp 34069 34130 34265
intro 34266
subst 34007 405 1 34008 34267
mp 27204 4045 34268
intro 34269
mp 33644 33968 34270
intro 34271
dne 34272
intro 34273
gen 34274
mp 33064 33642 34275
intro 34276
mp 33397 33641 34277
intro 34278
mp 33400 33580 34279
intro 34280
mp 33578 33579 34281
intro 34282
intro 34283
mp 33410 4045 4045
intro 34285
intro 34286
mp 33412 4045 34287
intro 34288
dne 34289
mp 33410 34284 34290
intro 34291
intro 33642
intro 34293
mp 33412 4045 34294
intro 34295
dne 34296
mp 33395 34292 34297
intro 34298
mp 33413 34299 4045
mp 33527 4045 34300
intro 34301
gen 34302
mp 33415 4045 34303
intro 34304
dne 34305
mp 33499 4045 34306
intro 34307
gen 34308
mp 33418 33473 34309
intro 34310
dne 34311
intro 34312
mp 2476 4045 4045
intro 34314
intro 34315
mp 2478 4045 34316
intro 34317
dne 34318
mp 2476 34313 34319
intro 34320
mp 2177 4045 4045
intro 34322
intro 34323
mp 2478 4045 34324
intro 34325
dne 34326
mp 2177 34321 34327
intro 34328
mp 2479 4045 4045
intro 34330
intro 34331
mp 2481 4045 34332
intro 34333
dne 34334
mp 2479 34329 34335
intro 34336
mp 387 4045 4045
intro 34338
intro 34339
mp 2481 4045 34340
intro 34341
dne 34342
mp 387 34337 34343
intro 34344
mp 2482 34345 4045
mp 33406 4045 34346
intro 34347
gen 34348
mp 2484 4045 34349
intro 34350
dne 34351
mp 33381 4045 34352
intro 34353
gen 34354
mp 2487 4045 34355
intro 34356
dne 34357
intro 34358
intro 34359
gen 34360
gen 34361
gen 34362
gen 34363
gen 34364
gen 34365
gen 34366
mp 2536 33356 34367
intro 34368
= 127 208
imp 34370 89
all 34371
spec 588 17 4045
= 0 17
imp 34374 89
= 2 127
imp 34376 89
all 34377
imp 34378 89
imp 29977 587
imp 112 34380
spec 225 0 4045
spec 34381 17 34382
spec 112 17 4045
mp 34379 34383 34384
refl 0
law 34386
subst 206 0 17 4045 34387
mp 506 4045 34388
intro 34389
mp 34375 34385 34390
mp 1098 34373 34391
imp 2990 89
all 34393
imp 34394 89
+ 142 1487
= 1208 34396
imp 34397 89
all 34398
imp 34399 89
imp 34400 206
imp 34400 89
+ 650 8098
+ 34403 2384
= 2383 34404
imp 34405 89
all 34406
imp 34407 89
imp 34408 89
all 34409
imp 34410 89
imp 34411 89
all 34412
imp 34413 89
imp 34414 466
imp 34414 89
imp 34416 2343
imp 34417 89
imp 34415 34418
imp 34419 89
imp 34402 34420
imp 34421 89
imp 34401 34422
imp 34423 89
imp 34424 89
all 34425
= 2372 17
imp 34427 89
all 34428
imp 34429 89
imp 34430 206
imp 34430 89
+ 142 2938
= 2937 34433
imp 34434 89
all 34435
imp 34436 89
imp 34437 89
all 34438
imp 34439 89
imp 34440 89
all 34441
imp 34442 89
imp 34443 466
imp 34443 89
imp 34445 2343
imp 34446 89
imp 34444 34447
imp 34448 89
imp 34432 34449
imp 34450 89
imp 34431 34451
imp 34452 89
imp 34453 89
all 34454
imp 34455 89
+ 17 64
spec 2355 127 4045
spec 34456 34457 34458
imp 28698 25552
imp 34460 89
imp 34461 89
all 34462
imp 34463 89
imp 25498 34464
imp 34465 89
imp 25541 34466
imp 34467 89
imp 34468 89
all 34469
imp 34470 89
spec 34469 1 4045
mp 2917 4045 4045
intro 34473
dne 34474
intro 34475
mp 2970 4045 34476
+ 255 8096
+ 142 34478
+ 34479 2372
= 2371 34480
imp 34481 89
all 34482
imp 34483 89
imp 34484 89
all 34485
imp 34486 89
imp 34487 34425
imp 34488 89
+ 127 25900
spec 2984 34490 4045
+ 161 127
+ 17 34490
+ 23765 142
+ 127 34396
= 34494 34495
subst 8162 142 6 4045 23763
+ 308 142
= 34498 1
+ 25900 2903
= 1 34495
= 34495 1
+ 25900 127
+ 17 34503
+ 1487 1
+ 127 34505
+ 1487 128
= 34506 34507
spec 29348 25900 29349
spec 34508 127 34509
= 34495 128
spec 29356 25900 29357
refl 34493
law 34513
subst 34511 34490 34503 34512 34514
subst 34502 34504 34500 34510 34515
subst 34501 34493 34500 34516 34514
+ 25900 17
+ 34518 127
+ 1487 127
+ 34520 1
= 34521 34507
+ 8096 5
+ 34523 1
+ 8096 8
= 34524 34525
all 34526
spec 23 25900 4045
spec 34527 17 34528
spec 34522 127 34529
= 34498 29355
* 6 17
= 308 1
+ 51 5
* 34534 17
* 4167 127
= 34536 1
+ 17 25900
+ 1 127
= 128 34539
spec 15 17 4045
spec 34540 25900 34541
+ 33619 25900
+ 33581 1487
+ 1 1487
= 34544 34545
spec 56 17 4045
refl 34543
law 34548
subst 34546 33619 17 34547 34549
* 4167 1
+ 55 70
= 34551 34552
* 34534 1
+ 55 59
= 34554 34555
all 34556
spec 80 51 4045
spec 34557 5 34558
spec 34553 17 34559
subst 34537 34543 34538 34550 34560
subst 34537 34538 34518 34542 34561
= 308 23765
= 183 1
+ 5 51
= 25 42
spec 15 5 4045
spec 34566 51 34567
+ 17 51
= 1 34569
= 34569 1
+ 5 0
s 34572
+ 17 0
s 34574
= 34575 208
add0 5
law 34577
refl 34573
law 34579
subst 34576 34572 5 34578 34580
addS 5 0
law 34582
subst 34571 34573 6 34581 34583
refl 34565
law 34585
subst 34570 34565 6 34584 34586
subst 34564 34565 34534 34568 34587
refl 34532
law 34589
subst 34563 6 34534 34588 34590
subst 34533 34535 34518 34562 34591
+ 34532 127
refl 34593
law 34594
subst 34531 34532 34518 34592 34595
subst 34499 34519 34500 34530 34596
subst 34499 34500 34493 34517 34597
subst 34496 6 142 34497 34598
+ 23756 650
+ 34600 2384
= 29815 34601
imp 34602 89
all 34603
imp 34604 89
imp 34605 89
all 34606
imp 34607 89
+ 23754 255
+ 34609 2370
= 34610 29681
imp 34611 89
all 34612
imp 34613 89
imp 34614 89
all 34615
imp 34616 89
+ 34600 2382
= 34618 29513
imp 34619 89
all 34620
imp 34621 89
imp 34622 89
all 34623
imp 34624 89
imp 34625 34608
+ 17 2936
= 34627 2939
imp 34628 89
all 34629
imp 34630 89
imp 34631 89
all 34632
imp 34633 89
imp 28749 34634
all 34635
spec 1258 142 4045
spec 34636 34492 34637
spec 34626 127 34638
+ 23756 17
+ 34640 2382
= 34641 29513
imp 34642 89
all 34643
imp 34644 89
imp 34645 89
all 34646
imp 34647 89
* 412 127
+ 34649 17
+ 34650 2936
= 34651 28742
imp 34652 89
all 34653
imp 34654 89
imp 34655 89
all 34656
imp 34657 89
all 34658
spec 2366 142 4045
spec 34659 17 34660
spec 34648 127 34661
mp 34617 34639 34662
subst 34608 127 127 6778 34663
subst 29520 34492 34493 34599 34664
mp 34487 4045 34665
mp 34424 34666 4045
intro 34667
mp 34489 34491 34668
intro 34669
intro 34670
mp 2987 34477 34671
intro 34672
mp 2990 34472 34673
intro 34674
mp 34471 4045 34675
intro 34676
gen 34677
mp 34426 34459 34678
intro 34679
dne 34680
mp 34395 4045 34681
intro 34682
gen 34683
mp 34372 34392 34684
intro 34685
dne 34686
mp 2420 4045 34687
intro 34688
= 0 0
imp 506 34690
+ 127 17
+ 34692 1208
= 1207 34693
imp 34694 89
all 34695
imp 34696 89
imp 34697 89
all 34698
imp 34699 89
imp 22438 34690
= 0 51
imp 22452 34702
= 0 371
imp 22454 34704
imp 34705 89
imp 34703 34706
imp 34707 89
imp 22440 34708
imp 34709 89
imp 34701 34710
imp 34711 89
imp 34712 89
imp 34700 34713
imp 34714 89
imp 34715 89
all 34716
imp 34717 89
imp 1450 34718
imp 34719 89
imp 34691 34720
imp 34721 89
spec 2418 0 4045
intro 34387
mp 34691 4045 34724
mp 506 4045 4045
intro 34726
dne 34727
intro 34728
mp 34719 34725 34729
intro 34730
mp 34722 34723 34731
intro 34732
mp 2420 4045 34733
intro 34734
mp 1450 34689 34735
intro 34736
dne 34737
gen 34738
gen 34739
gen 34740
mp 2423 34369 34741
intro 34742
* 127 0
+ 1808 34744
+ 5 493
= 34745 34746
imp 34747 89
all 34748
imp 34749 89
spec 2362 0 4045
* 17 0
+ 1079 34752
+ 1 69
= 34753 34754
spec 34748 5 4045
= 34745 1
+ 1 25900
+ 5 1301
= 1 34759
= 34759 8
= 493 23765
spec 66 17 4045
spec 34762 5 34763
refl 34754
law 34765
subst 34761 69 25900 34764 34766
subst 34760 34754 34758 34767 34766
+ 34758 0
add0 34758
law 34770
+ 34758 34752
+ 5 1487
+ 34773 34744
+ 34773 1
= 34774 34775
mul0 17
law 34777
refl 34772
law 34779
subst 34776 34752 0 34778 34780
+ 1 34744
= 34745 34782
= 1808 1
+ 25900 1
= 34505 34545
spec 15 25900 4045
spec 34786 1 34787
= 1808 13
refl 1079
law 34790
subst 34789 69 25900 34764 34791
subst 34784 34785 34758 34788 34792
refl 34753
law 34794
subst 34783 1079 34758 34793 34795
subst 34757 34772 34769 34781 34796
subst 34757 34769 34758 34771 34797
subst 34757 34758 34754 34768 34798
mp 34755 34756 34799
intro 34800
mp 34750 34751 34801
intro 34802
gen 34803
gen 34804
gen 34805
mp 2367 34743 34806
intro 34807
imp 505 4056
= 371 51
imp 523 34810
= 371 371
imp 526 34812
imp 34813 89
imp 34811 34814
imp 34815 89
imp 508 34816
imp 34817 89
imp 34809 34818
imp 34819 89
spec 2352 371 4045
mp 505 4045 4045
intro 34822
dne 34823
intro 34824
mp 34809 4045 34825
mp 523 4045 4045
intro 34827
dne 34828
intro 34829
mp 34811 4045 34830
refl 371
law 34832
intro 34833
mp 34813 34831 34834
intro 34835
intro 34836
mp 34817 34826 34837
intro 34838
mp 34820 34821 34839
intro 34840
mp 2354 4045 34841
intro 34842
= 51 0
imp 505 34844
= 51 51
imp 523 34846
= 51 371
imp 526 34848
imp 34849 89
imp 34847 34850
imp 34851 89
imp 508 34852
imp 34853 89
imp 34845 34854
imp 34855 89
spec 2352 51 4045
mp 34845 4045 34825
refl 51
law 34859
intro 34860
mp 34847 4045 34861
mp 34849 34862 34830
intro 34863
intro 34864
mp 34853 34858 34865
intro 34866
mp 34856 34857 34867
intro 34868
mp 2354 4045 34869
intro 34870
mp 526 34843 34871
intro 34872
dne 34873
mp 2354 4045 34874
intro 34875
imp 505 34690
imp 523 34702
imp 526 34704
imp 34879 89
imp 34878 34880
imp 34881 89
imp 508 34882
imp 34883 89
imp 34877 34884
imp 34885 89
spec 2352 0 4045
mp 34877 4045 34724
mp 34883 34888 34825
intro 34889
mp 34886 34887 34890
intro 34891
mp 2354 4045 34892
intro 34893
mp 508 34876 34894
intro 34895
dne 34896
gen 34897
gen 34898
mp 2356 34808 34899
intro 34900
= 51 380
imp 34902 89
all 34903
imp 34904 89
imp 34905 89
imp 378 34906
imp 34907 89
= 51 344
imp 34909 89
all 34910
imp 34911 89
imp 34912 89
imp 342 34913
imp 34914 89
* 253 650
s 34916
= 7 34917
imp 34918 89
all 34919
imp 34920 89
* 1 34917
+ 34922 5
= 405 34923
imp 34924 89
all 34925
imp 34926 89
imp 34927 89
imp 34921 34928
imp 34929 89
imp 34930 1019
imp 34931 89
imp 34932 89
all 34933
imp 34934 89
= 51 432
imp 34936 89
all 34937
imp 34938 89
imp 34939 89
imp 430 34940
imp 34941 89
imp 34942 89
imp 34935 34943
imp 34944 89
imp 34945 89
imp 34915 34946
imp 34947 89
imp 34948 89
all 34949
imp 34950 89
imp 34951 89
all 34952
imp 34953 89
imp 404 34954
all 34955
imp 34956 89
imp 34908 34957
imp 34958 89
imp 34959 89
imp 34908 34960
imp 34961 89
imp 34962 89
all 34963
imp 34964 89
spec 2321 51 4045
* 51 51
s 34967
= 372 34968
imp 34969 89
all 34970
imp 34971 89
* 1 34968
+ 34973 51
= 51 34974
imp 34975 89
all 34976
imp 34977 89
imp 34978 89
imp 34972 34979
imp 34980 89
* 276 51
s 34982
= 184 34983
imp 34984 89
all 34985
imp 34986 89
* 1 34983
+ 34988 17
= 51 34989
imp 34990 89
all 34991
imp 34992 89
imp 34993 89
imp 34987 34994
imp 34995 89
* 424 51
s 34997
= 423 34998
imp 34999 89
all 35000
imp 35001 89
* 1 34998
+ 35003 69
= 51 35004
imp 35005 89
all 35006
imp 35007 89
imp 35008 89
imp 35002 35009
imp 35010 89
imp 35011 89
imp 2513 35012
imp 35013 89
imp 35014 89
imp 34996 35015
imp 35016 89
imp 35017 89
all 35018
imp 35019 89
imp 35020 89
all 35021
imp 35022 89
imp 404 35023
all 35024
imp 35025 89
imp 34981 35026
imp 35027 89
imp 35028 89
imp 34981 35029
imp 35030 89
spec 34963 51 4045
= 371 34968
= 371 1
imp 35034 749
spec 125 371 4045
spec 35035 34968 35036
+ 51 51
= 1 34968
= 34968 1
= 1 35038
= 35038 1
+ 51 0
s 35043
= 35044 208
add0 51
law 35046
refl 35044
law 35048
subst 35045 35043 51 35047 35049
addS 51 0
law 35051
subst 35042 35044 371 35050 35052
refl 35038
law 35054
subst 35041 35038 371 35053 35055
= 34968 208
spec 56 51 4045
refl 34968
law 35059
subst 35057 34967 51 35058 35060
subst 35040 371 35038 35056 35061
subst 35039 34968 35038 35062 35060
subst 35034 35038 34968 35063 35056
mp 35033 35037 35064
mp 34972 4045 35065
* 0 34968
+ 35067 51
= 51 35068
spec 34976 0 4045
= 1 35068
= 35068 1
+ 0 51
spec 3 51 4045
+ 1 51
= 35068 35075
= 35067 1
* 0 35038
spec 49 35038 4045
= 35067 48
refl 35067
law 35081
subst 35080 34968 35038 35062 35082
subst 35077 35078 0 35079 35083
refl 35068
law 35085
subst 35076 35067 0 35084 35086
subst 35072 35073 51 35074 35087
subst 35071 35068 51 35088 35086
mp 35069 35070 35089
intro 35090
mp 34978 35066 35091
intro 35092
mp 34981 4045 35093
spec 196 1 4045
imp 112 201
imp 4493 35096
= 388 17
imp 35098 89
all 35099
imp 35100 89
imp 123 3361
imp 35101 35102
all 35103
spec 140 208 4045
spec 35104 0 35105
spec 35097 1 35106
mp 404 35107 4045
spec 112 1 4045
mp 112 35108 35109
mp 195 35095 35110
intro 35111
dne 35112
intro 35113
gen 35114
mp 35025 35094 35115
intro 35116
mp 35028 35094 35117
intro 35118
mp 35031 35032 35119
intro 35120
mp 34965 34966 35121
intro 35122
gen 35123
gen 35124
gen 35125
gen 35126
mp 2327 34901 35127
intro 35128
imp 649 89
all 35130
imp 35131 89
imp 2255 35132
all 35133
imp 465 89
all 35135
imp 35136 89
ind 2255
spec 35135 51 4045
= 412 2128
imp 35140 89
all 35141
imp 35142 89
imp 35143 89
imp 2126 35144
imp 35145 89
imp 35146 440
imp 35147 89
imp 35148 89
imp 351 35149
imp 35150 89
imp 35151 89
all 35152
imp 35153 89
imp 35154 89
all 35155
imp 35156 89
imp 404 35157
all 35158
imp 35159 89
imp 387 35160
imp 35161 89
imp 35162 89
imp 387 35163
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
imp 35168 89
all 35169
imp 35170 89
spec 2161 5 4045
spec 35171 1 35172
mp 2160 35139 35173
intro 35174
mp 35137 35138 35175
imp 32820 2220
imp 35177 89
imp 35178 89
imp 387 35179
imp 35180 89
imp 35181 89
all 35182
imp 35183 89
imp 35184 89
all 35185
imp 35186 89
imp 35187 89
all 35188
imp 35189 89
imp 32980 698
all 35191
imp 35192 89
imp 32976 35193
imp 35194 89
imp 35195 89
imp 387 35196
imp 35197 89
imp 35198 89
all 35199
imp 35200 89
imp 35201 89
all 35202
imp 35203 89
imp 35204 89
all 35205
imp 35206 89
spec 35205 59 4045
imp 33023 35193
imp 35209 89
imp 35210 89
imp 387 35211
imp 35212 89
imp 35213 89
all 35214
imp 35215 89
imp 35216 89
all 35217
imp 35218 89
imp 727 35219
imp 3475 35220
imp 14844 16500
imp 35222 89
imp 35223 89
imp 387 35224
imp 35225 89
imp 35226 89
all 35227
imp 35228 89
imp 35229 89
all 35230
imp 35231 89
imp 13125 9922
all 35233
imp 35234 89
imp 33062 35235
imp 35236 89
imp 35237 89
imp 387 35238
imp 35239 89
imp 35240 89
all 35241
imp 35242 89
imp 35243 89
all 35244
imp 35245 89
imp 999 35246
imp 35232 35247
all 35248
imp 2181 2738
all 35250
imp 35251 89
imp 2177 35252
imp 35253 89
imp 35254 89
imp 387 35255
imp 35256 89
imp 35257 89
all 35258
imp 35259 89
imp 35260 89
all 35261
imp 35262 89
imp 2217 2738
all 35264
imp 35265 89
imp 2213 35266
imp 35267 89
imp 35268 89
imp 387 35269
imp 35270 89
imp 35271 89
all 35272
imp 35273 89
imp 35274 89
all 35275
imp 35276 89
imp 421 35277
imp 35263 35278
all 35279
all 35280
= 867 1600
imp 35282 89
all 35283
imp 35284 89
imp 35285 89
imp 1598 35286
imp 35287 89
imp 35288 440
imp 35289 89
imp 35290 89
imp 351 35291
imp 35292 89
imp 35293 89
all 35294
imp 35295 89
imp 35296 89
all 35297
imp 35298 89
imp 2181 35299
all 35300
imp 35301 89
imp 2177 35302
imp 35303 89
imp 35304 89
imp 387 35305
imp 35306 89
imp 35307 89
all 35308
imp 35309 89
imp 35310 89
all 35311
imp 35312 89
= 477 356
imp 35314 89
all 35315
imp 35316 89
imp 35317 89
imp 355 35318
imp 35319 89
imp 2217 35299
all 35321
imp 35322 89
imp 2213 35323
imp 35324 89
imp 35325 89
imp 387 35326
imp 35327 89
imp 35328 89
all 35329
imp 35330 89
imp 35331 89
all 35332
imp 35333 89
imp 35320 35334
imp 35313 35335
all 35336
all 35337
all 35338
spec 2237 142 4045
spec 35339 127 35340
spec 35281 17 35341
spec 35249 5 35342
spec 35221 1 35343
mp 2195 35344 4045
mp 363 35345 4045
mp 2231 35208 35346
intro 35347
mp 35207 4045 35348
intro 35349
gen 35350
mp 32838 32855 35351
intro 35352
dne 35353
mp 35190 4045 35354
intro 35355
gen 35356
mp 2254 4045 35357
intro 35358
dne 35359
intro 35360
gen 35361
mp 35134 35176 35362
gen 35363
gen 35364
mp 2258 35129 35365
intro 35366
imp 33370 35193
imp 35368 89
imp 35369 89
imp 387 35370
imp 35371 89
imp 35372 89
all 35373
imp 35374 89
imp 35375 89
all 35376
imp 35377 89
imp 33395 35235
imp 35379 89
imp 35380 89
imp 387 35381
imp 35382 89
imp 35383 89
all 35384
imp 35385 89
imp 35386 89
all 35387
imp 35388 89
imp 13355 2738
all 35390
imp 35391 89
imp 33485 35392
imp 35393 89
imp 35394 89
imp 387 35395
imp 35396 89
imp 35397 89
all 35398
imp 35399 89
imp 35400 89
all 35401
imp 35402 89
imp 13514 3826
all 35404
imp 35405 89
imp 33513 35406
imp 35407 89
imp 35408 89
imp 387 35409
imp 35410 89
imp 35411 89
all 35412
imp 35413 89
imp 35414 89
all 35415
imp 35416 89
imp 2727 33556
imp 35418 89
imp 35419 89
imp 33548 35420
imp 35421 89
imp 35422 89
all 35423
imp 35424 89
imp 35425 89
all 35426
imp 35427 89
imp 13355 35428
all 35429
imp 35430 89
imp 33541 35431
imp 35432 89
imp 35433 89
imp 33534 35434
imp 35435 89
imp 35436 89
all 35437
imp 35438 89
spec 35415 5 4045
spec 35437 1 4045
imp 9911 33660
imp 35442 89
imp 35443 89
imp 21178 35444
imp 35445 89
imp 35446 89
all 35447
imp 35448 89
imp 35449 89
all 35450
imp 2727 33698
imp 35452 89
imp 35453 89
imp 33682 35454
imp 35455 89
imp 35456 89
all 35457
imp 35458 89
imp 35459 89
all 35460
imp 35461 89
imp 3800 35462
spec 35463 1 4045
mp 8492 35464 4045
imp 3302 33728
imp 35466 89
imp 35467 89
imp 32938 35468
imp 35469 89
imp 35470 89
all 35471
imp 35472 89
imp 35473 89
all 35474
imp 35475 89
imp 21753 33787
imp 35477 89
imp 35478 89
imp 33751 35479
imp 35480 89
imp 35481 89
all 35482
imp 35483 89
imp 35484 89
all 35485
imp 35486 89
imp 3302 33825
imp 35488 89
imp 35489 89
imp 33810 35490
imp 35491 89
imp 35492 89
all 35493
imp 35494 89
spec 35485 5 4045
spec 35493 1 4045
mp 9911 4045 4045
mp 439 35498 33900
intro 35499
mp 9913 33856 35500
intro 35501
mp 9916 35497 35502
intro 35503
mp 35495 35496 35504
intro 35505
intro 35506
mp 35442 4045 33912
intro 35508
dne 35509
mp 33659 35507 35510
intro 35511
intro 35498
intro 35513
mp 35442 4045 35514
intro 35515
dne 35516
mp 9911 35512 35517
intro 35518
mp 35443 4045 4045
intro 35520
intro 35521
mp 35445 4045 35522
intro 35523
dne 35524
mp 35443 35519 35525
intro 35526
mp 35445 4045 33935
intro 35528
dne 35529
mp 21178 35527 35530
intro 35531
mp 35446 35532 4045
mp 35487 4045 35533
intro 35534
gen 35535
mp 35448 4045 35536
intro 35537
dne 35538
mp 35476 4045 35539
intro 35540
gen 35541
mp 35451 35465 35542
intro 35543
dne 35544
intro 35545
mp 8492 35546 33965
mp 9922 4045 35547
intro 35548
imp 2727 33996
imp 35550 89
imp 35551 89
imp 33980 35552
imp 35553 89
imp 35554 89
all 35555
imp 35556 89
imp 35557 89
all 35558
imp 35559 89
imp 34160 34061
imp 35561 89
imp 35562 89
imp 34023 35563
imp 35564 89
imp 35565 89
all 35566
imp 35567 89
imp 34038 34120
imp 35569 89
imp 35570 89
imp 34084 35571
imp 35572 89
imp 35573 89
all 35574
imp 35575 89
imp 35576 89
spec 35577 650 4045
* 3781 477
s 35579
= 3717 35580
imp 35581 89
all 35582
imp 35583 89
* 1 35580
+ 35585 650
= 671 35586
imp 35587 89
all 35588
imp 35589 89
imp 35590 89
imp 35584 35591
imp 35592 89
imp 35593 34191
imp 35594 89
imp 35595 89
imp 34145 35596
imp 35597 89
spec 35566 255 4045
mp 35593 4045 4045
mp 34190 35600 4045
intro 35601
mp 35595 34258 35602
intro 35603
mp 35598 35599 35604
intro 35605
mp 35568 35578 35606
intro 35607
subst 35560 405 1 34008 35608
mp 9922 4045 35609
intro 35610
mp 33644 35549 35611
intro 35612
dne 35613
intro 35614
gen 35615
mp 35234 33642 35616
intro 35617
mp 35380 33641 35618
intro 35619
mp 35383 35441 35620
intro 35621
mp 35439 35440 35622
intro 35623
intro 35624
mp 33410 35625 34290
intro 35626
mp 33395 35627 34297
intro 35628
mp 33413 35629 4045
mp 35417 4045 35630
intro 35631
gen 35632
mp 33415 4045 35633
intro 35634
dne 35635
mp 35403 4045 35636
intro 35637
gen 35638
mp 33418 33473 35639
intro 35640
dne 35641
intro 35642
mp 2183 4045 4045
intro 35644
intro 35645
mp 2185 4045 35646
intro 35647
dne 35648
mp 2183 35643 35649
intro 35650
mp 2185 4045 34324
intro 35652
dne 35653
mp 2177 35651 35654
intro 35655
mp 2186 4045 4045
intro 35657
intro 35658
mp 2188 4045 35659
intro 35660
dne 35661
mp 2186 35656 35662
intro 35663
mp 2188 4045 34340
intro 35665
dne 35666
mp 387 35664 35667
intro 35668
mp 2189 35669 4045
mp 35389 4045 35670
intro 35671
gen 35672
mp 2191 4045 35673
intro 35674
dne 35675
mp 35378 4045 35676
intro 35677
gen 35678
mp 2194 4045 35679
intro 35680
dne 35681
intro 35682
intro 35683
gen 35684
gen 35685
gen 35686
gen 35687
gen 35688
mp 2238 35367 35689
intro 35690
imp 21353 34943
imp 35692 89
imp 35693 89
imp 34915 35694
imp 35695 89
imp 35696 89
all 35697
imp 35698 89
imp 35699 89
all 35700
imp 35701 89
imp 404 35702
all 35703
imp 35704 89
imp 34908 35705
imp 35706 89
imp 35707 89
imp 34908 35708
imp 35709 89
imp 35710 89
all 35711
imp 35712 89
spec 2158 51 4045
imp 363 35012
imp 35715 89
imp 35716 89
imp 34996 35717
imp 35718 89
imp 35719 89
all 35720
imp 35721 89
imp 35722 89
all 35723
imp 35724 89
imp 404 35725
all 35726
imp 35727 89
imp 34981 35728
imp 35729 89
imp 35730 89
imp 34981 35731
imp 35732 89
spec 35711 51 4045
mp 35727 35094 35115
intro 35735
mp 35730 35094 35736
intro 35737
mp 35733 35734 35738
intro 35739
mp 35713 35714 35740
intro 35741
gen 35742
gen 35743
mp 2162 35691 35744
intro 35745
imp 2099 1116
= 21113 127
imp 35748 89
all 35749
imp 35750 89
imp 35751 1979
imp 35752 89
imp 35747 35753
imp 35754 89
* 6 405
s 35756
= 184 35757
imp 35758 89
all 35759
imp 35760 89
* 1 35757
+ 35762 17
= 412 35763
imp 35764 89
all 35765
imp 35766 89
imp 35767 89
imp 35761 35768
imp 35769 89
imp 35770 89
imp 35755 35771
imp 35772 89
imp 35773 89
all 35774
imp 35775 89
imp 35776 89
all 35777
imp 35778 89
imp 249 35779
all 35780
imp 3149 1116
imp 3155 1979
imp 35783 89
imp 35782 35784
imp 35785 89
* 6 477
s 35787
= 184 35788
imp 35789 89
all 35790
imp 35791 89
* 1 35788
+ 35793 17
= 671 35794
imp 35795 89
all 35796
imp 35797 89
imp 35798 89
imp 35792 35799
imp 35800 89
imp 35801 89
imp 35786 35802
imp 35803 89
imp 35804 89
all 35805
imp 35806 89
imp 322 35807
imp 1853 35808
all 35809
all 35810
imp 35811 89
all 35812
imp 35813 89
imp 35814 89
all 35815
imp 35816 89
imp 35781 35817
imp 1983 2039
imp 35819 89
imp 35820 89
all 35821
imp 35822 89
imp 35823 89
all 35824
imp 35825 89
imp 249 35826
all 35827
= 184 30368
imp 35829 89
all 35830
imp 35831 89
+ 30373 17
= 678 35833
imp 35834 89
all 35835
imp 35836 89
imp 35837 89
imp 35832 35838
imp 35839 89
imp 35840 89
imp 2023 35841
imp 35842 89
imp 35843 89
all 35844
imp 35845 89
imp 322 35846
imp 1853 35847
all 35848
all 35849
imp 35850 89
all 35851
imp 35852 89
imp 35853 89
all 35854
imp 35855 89
imp 35828 35856
all 35857
= 671 1991
imp 35859 89
all 35860
imp 35861 89
imp 35862 89
imp 1989 35863
imp 35864 89
imp 35865 89
imp 1983 35866
imp 35867 89
imp 35868 89
all 35869
imp 35870 89
imp 35871 89
all 35872
imp 35873 89
imp 249 35874
all 35875
= 491 2031
imp 35877 89
all 35878
imp 35879 89
imp 35880 89
imp 2029 35881
imp 35882 89
imp 35883 89
imp 2023 35884
imp 35885 89
imp 35886 89
all 35887
imp 35888 89
imp 322 35889
imp 1853 35890
all 35891
all 35892
imp 35893 89
all 35894
imp 35895 89
imp 35896 89
all 35897
imp 35898 89
imp 35876 35899
all 35900
all 35901
spec 2058 127 4045
spec 35902 17 35903
spec 35858 5 35904
spec 35818 1 35905
imp 1396 755
= 143 17
imp 35908 89
all 35909
imp 35910 89
imp 35911 2065
imp 35912 89
imp 35907 35913
imp 35914 89
imp 35915 89
all 35916
spec 21067 1 21068
imp 21182 1093
= 21113 142
imp 35920 89
all 35921
imp 35922 89
= 1 276
imp 35923 35924
imp 35925 89
imp 35919 35926
imp 35927 89
imp 35928 35771
imp 35929 89
imp 35930 89
all 35931
imp 35932 89
imp 35933 89
all 35934
imp 35935 89
imp 1647 89
all 35937
imp 1926 89
all 35939
imp 35940 89
= 477 315
imp 35942 89
all 35943
imp 35944 89
imp 35945 89
imp 313 35946
imp 35947 89
imp 35948 89
all 35949
imp 35950 89
all 35951
spec 1729 255 4045
spec 35952 142 35953
spec 35941 1 35954
imp 21189 4150
= 1 253
imp 12884 35957
imp 35958 89
imp 35956 35959
imp 35960 89
imp 35961 2039
imp 35962 89
imp 35963 89
all 35964
imp 35965 89
imp 35966 89
all 35967
imp 35968 89
spec 35967 1 4045
imp 1332 1387
imp 1978 2080
imp 35972 89
imp 35971 35973
imp 35974 89
imp 35975 35937
imp 35976 89
spec 35931 5 4045
mp 35975 4045 4045
mp 1647 35979 4045
intro 35980
mp 35977 35978 35981
intro 35982
mp 35933 35970 35983
intro 35984
mp 35969 4045 35985
intro 35986
gen 35987
mp 35938 35955 35988
intro 35989
dne 35990
mp 35936 4045 35991
intro 35992
gen 35993
mp 35917 35918 35994
intro 35995
dne 35996
intro 35997
gen 35998
mp 2009 35906 35999
imp 363 3418
imp 3159 36001
imp 2013 36002
all 36003
all 36004
all 36005
imp 36006 89
all 36007
imp 36008 89
imp 36009 89
all 36010
imp 36011 89
imp 363 2684
imp 8333 36013
imp 3149 36014
all 36015
all 36016
all 36017
imp 36018 89
all 36019
imp 36020 89
imp 36021 89
all 36022
imp 36023 89
= 650 356
imp 36025 89
all 36026
imp 36027 89
imp 36028 89
imp 355 36029
imp 36030 89
imp 36031 3418
imp 3159 36032
imp 2013 36033
all 36034
all 36035
all 36036
imp 36037 89
all 36038
imp 36039 89
spec 36022 5 4045
spec 36038 1 4045
= 254 412
imp 36043 89
all 36044
imp 36045 89
imp 36046 1093
= 3151 142
imp 36048 89
all 36049
imp 36050 89
imp 36051 35924
imp 36052 89
imp 36047 36053
imp 36054 89
imp 36055 35802
imp 36056 89
imp 36057 89
all 36058
= 254 405
imp 36060 89
all 36061
imp 36062 89
= 3426 477
imp 36064 89
all 36065
imp 36066 89
imp 36067 4150
= 8325 255
imp 36069 89
all 36070
imp 36071 89
imp 36072 35957
imp 36073 89
imp 36068 36074
imp 36075 89
imp 36076 35841
imp 36077 89
imp 36078 89
all 36079
imp 36080 89
imp 727 36081
imp 36063 36082
imp 12856 1116
imp 12862 1979
imp 36085 89
imp 36084 36086
imp 36087 89
* 6 678
s 36089
= 184 36090
imp 36091 89
all 36092
imp 36093 89
* 1 36090
+ 36095 17
= 491 36096
imp 36097 89
all 36098
imp 36099 89
imp 36100 89
imp 36094 36101
imp 36102 89
imp 36103 89
imp 36088 36104
imp 36105 89
imp 36106 89
all 36107
imp 36108 89
imp 1647 36109
imp 3658 36110
all 36111
spec 36112 17 4045
spec 36083 1 36113
mp 2099 36114 4045
mp 363 36115 4045
= 184 1594
imp 36117 89
all 36118
imp 36119 89
+ 1599 17
= 671 36121
imp 36122 89
all 36123
imp 36124 89
imp 36125 89
imp 36120 36126
imp 36127 89
= 388 30368
imp 36129 89
all 36130
imp 36131 89
+ 30373 127
= 678 36133
imp 36134 89
all 36135
imp 36136 89
imp 36137 89
imp 36132 36138
imp 36139 89
imp 36046 25195
imp 36051 25201
imp 36142 89
imp 36141 36143
imp 36144 89
imp 36067 21122
imp 36072 21128
imp 36147 89
imp 36146 36148
imp 36149 89
imp 36076 119
imp 36150 36151
= 3717 671
imp 36153 89
all 36154
imp 36155 89
imp 36156 22333
= 12858 650
imp 36158 89
all 36159
imp 36160 89
= 5 256
imp 36161 36162
imp 36163 89
imp 36157 36164
imp 36165 89
imp 36156 8162
= 1 256
imp 36161 36168
imp 36169 89
imp 36167 36170
imp 36171 89
imp 36172 119
imp 36166 36173
all 36174
imp 13320 1116
imp 13326 1979
imp 36177 89
imp 36176 36178
imp 36179 89
imp 36180 119
imp 13330 36181
all 36182
all 36183
spec 2094 405 4045
spec 36184 127 36185
spec 36175 1 36186
spec 36152 17 36187
mp 36055 36188 4045
mp 36145 36189 4045
subst 36140 1 17 36190 4045
intro 36191
mp 35801 4045 4045
intro 36193
intro 36194
mp 36056 4045 36195
intro 36196
dne 36197
mp 35801 36192 36198
intro 36199
mp 36055 4045 4045
intro 36201
intro 36202
mp 36056 4045 36203
intro 36204
dne 36205
mp 36055 36200 36206
intro 36207
mp 36057 36208 4045
mp 36128 4045 36209
intro 36210
gen 36211
mp 36059 36116 36212
intro 36213
dne 36214
intro 36215
intro 36216
intro 36217
gen 36218
gen 36219
gen 36220
mp 2110 36042 36221
intro 36222
mp 36040 36041 36223
intro 36224
mp 36024 4045 36225
intro 36226
gen 36227
mp 2050 4045 36228
intro 36229
dne 36230
mp 36012 4045 36231
intro 36232
gen 36233
mp 2053 36000 36234
intro 36235
dne 36236
gen 36237
gen 36238
gen 36239
gen 36240
mp 2120 35746 36241
intro 36242
mp 2086 4045 4045
intro 36244
intro 36245
mp 2088 4045 36246
intro 36247
dne 36248
mp 147 36249 4045
subst 755 1 183 36250 13034
subst 1349 183 1 36251 21249
intro 36252
mp 147 36253 21281
mp 119 4045 36254
intro 36255
mp 2085 4045 4045
intro 36257
intro 36258
mp 2088 4045 36259
intro 36260
dne 36261
mp 2078 36262 4045
subst 755 1 17 36263 13034
subst 1349 17 1 36264 21291
mp 119 4045 36265
intro 36266
mp 21238 36256 36267
intro 36268
dne 36269
intro 36270
intro 36271
gen 36272
gen 36273
gen 36274
gen 36275
mp 2095 36243 36276
intro 36277
imp 249 89
= 208 1
imp 249 36280
= 208 208
imp 123 36282
imp 36283 89
imp 36281 36284
imp 36285 89
spec 2070 208 4045
imp 136 201
imp 794 36288
spec 35104 5 35105
spec 36289 1 36290
mp 249 36291 4045
mp 123 36292 4045
mp 195 35095 36293
intro 36294
dne 36295
intro 36296
mp 36281 4045 36297
refl 208
law 36299
intro 36300
mp 36283 36298 36301
intro 36302
mp 36286 36287 36303
intro 36304
intro 36305
spec 2062 1 4045
spec 2061 5 36307
mp 36279 36308 4045
mp 123 36306 36309
mp 2072 4045 36310
intro 36311
= 1 1
imp 249 36313
= 1 208
imp 123 36315
imp 36316 89
imp 36314 36317
imp 36318 89
spec 2070 1 4045
intro 13034
mp 36314 4045 36321
mp 36316 36322 36297
intro 36323
mp 36319 36320 36324
intro 36325
mp 2072 4045 36326
intro 36327
mp 36279 36312 36328
intro 36329
dne 36330
gen 36331
gen 36332
mp 2074 36278 36333
intro 36334
imp 219 89
spec 251 1 4045
spec 250 5 36337
mp 36336 36338 4045
mp 201 4045 36339
intro 36340
dne 36341
intro 36342
gen 36343
gen 36344
mp 2063 36335 36345
intro 36346
imp 21242 2007
all 36348
imp 21359 2045
all 36350
all 36351
imp 36352 89
all 36353
imp 36354 89
imp 36355 89
all 36356
imp 36357 89
imp 36349 36358
imp 2055 36359
all 36360
* 6 255
s 36362
= 184 36363
imp 36364 89
all 36365
imp 36366 89
* 1 36363
+ 36368 17
= 650 36369
imp 36370 89
all 36371
imp 36372 89
imp 36373 89
imp 36367 36374
imp 36375 89
imp 36376 89
imp 2089 36377
imp 36378 89
imp 36379 89
all 36380
imp 36381 89
imp 36382 89
all 36383
imp 36384 89
imp 404 36385
all 36386
imp 322 35776
imp 4493 36388
all 36389
all 36390
imp 36391 89
all 36392
imp 36393 89
imp 36394 89
all 36395
imp 36396 89
imp 36387 36397
ind 2055
= 0 315
imp 36400 89
all 36401
imp 36402 89
imp 36403 89
imp 313 36404
imp 36405 89
imp 36406 2004
imp 4493 36407
all 36408
all 36409
imp 36410 89
all 36411
imp 36412 89
spec 36395 0 4045
* 183 0
s 36415
= 7 36416
imp 36417 89
all 36418
imp 36419 89
* 1 36416
+ 36421 5
= 0 36422
imp 36423 89
all 36424
imp 36425 89
imp 36426 89
imp 36420 36427
imp 36428 89
imp 36429 36382
imp 4493 36430
all 36431
all 36432
spec 36411 0 4045
imp 112 3361
imp 21491 36435
spec 21370 0 21371
spec 36436 5 36437
mp 4493 36438 4045
mp 8202 36439 8206
mp 26640 26641 36440
intro 36441
dne 36442
intro 36443
intro 36444
gen 36445
gen 36446
mp 36433 36434 36447
intro 36448
mp 36413 36414 36449
intro 36450
intro 36451
mp 36398 36399 36452
imp 293 35779
spec 36454 1 4045
= 25 183
imp 36456 89
all 36457
imp 36458 89
spec 36289 6 36290
mp 249 36460 4045
spec 117 5 4045
mp 36459 36461 36462
mp 21242 36455 36463
intro 36464
gen 36465
mp 2009 4045 36466
imp 21073 35808
all 36468
all 36469
imp 36470 89
all 36471
imp 36472 89
imp 36473 89
all 36474
imp 36475 89
imp 8323 1116
imp 8329 1979
imp 36478 89
imp 36477 36479
imp 36480 89
imp 36481 35841
imp 36482 89
imp 36483 89
all 36484
imp 36485 89
imp 322 36486
imp 12876 36487
all 36488
all 36489
imp 36490 89
all 36491
imp 36492 89
imp 36493 89
all 36494
imp 36495 89
imp 21121 4150
imp 21127 35957
imp 36498 89
imp 36497 36499
imp 36500 89
imp 36501 35771
imp 36502 89
imp 36503 89
all 36504
imp 36505 89
imp 36506 89
all 36507
= 388 276
imp 36509 89
all 36510
imp 36511 89
imp 2044 89
all 36513
imp 36514 89
imp 8236 36515
spec 36516 17 4045
spec 107 183 4045
mp 36512 36517 36518
imp 322 36109
imp 12892 36520
all 36521
all 36522
imp 36523 89
all 36524
imp 36525 89
imp 36526 89
all 36527
imp 36528 89
imp 3658 33435
all 36530
all 36531
imp 36532 89
imp 3565 36533
imp 36534 89
imp 36535 89
all 36536
imp 36537 89
imp 36538 89
all 36539
imp 2562 1927
all 36541
all 36542
imp 36543 89
imp 8488 36544
imp 36545 89
imp 36546 89
all 36547
imp 36548 89
imp 36549 89
all 36550
imp 36551 89
imp 1958 322
imp 1911 36553
all 36554
all 36555
imp 36556 89
imp 1592 36557
imp 36558 89
imp 36559 89
all 36560
imp 36561 89
imp 36562 89
all 36563
imp 36564 89
all 36565
= 671 1919
imp 36567 89
all 36568
imp 36569 89
imp 36570 89
imp 1917 36571
imp 36572 89
imp 36573 322
imp 1911 36574
all 36575
all 36576
imp 36577 89
imp 1592 36578
imp 36579 89
imp 36580 89
all 36581
imp 36582 89
imp 36583 89
all 36584
imp 36585 89
all 36586
all 36587
spec 1942 17 4045
spec 36588 5 36589
spec 36566 127 36590
spec 36552 1 36591
= 184 22651
imp 36593 89
all 36594
imp 36595 89
+ 22656 17
= 489 36597
imp 36598 89
all 36599
imp 36600 89
imp 36601 89
imp 36596 36602
imp 36603 89
imp 36604 89
imp 36180 36605
imp 36606 89
imp 36607 89
all 36608
imp 36609 89
imp 322 36610
imp 26916 36611
all 36612
all 36613
imp 36614 89
all 36615
imp 36616 89
imp 36617 89
all 36618
imp 36619 89
imp 2669 1116
imp 13485 1979
imp 36622 89
imp 36621 36623
imp 36624 89
* 6 489
s 36626
= 184 36627
imp 36628 89
all 36629
imp 36630 89
* 1 36627
+ 36632 17
= 867 36633
imp 36634 89
all 36635
imp 36636 89
imp 36637 89
imp 36631 36638
imp 36639 89
imp 36640 89
imp 36625 36641
imp 36642 89
imp 36643 89
all 36644
imp 36645 89
imp 322 36646
imp 33434 36647
all 36648
all 36649
imp 36650 89
all 36651
imp 36652 89
imp 36653 89
all 36654
imp 36655 89
= 255 315
imp 36657 89
all 36658
imp 36659 89
imp 36660 89
imp 313 36661
imp 36662 89
imp 36663 36610
imp 26916 36664
all 36665
all 36666
imp 36667 89
all 36668
imp 36669 89
spec 36654 5 4045
spec 36668 1 4045
= 5 405
imp 36673 89
imp 26614 1093
imp 26619 35924
imp 36676 89
imp 36675 36677
imp 36678 89
imp 36679 36605
imp 36680 89
imp 36681 89
all 36682
imp 36683 89
imp 421 36684
imp 8323 36685
imp 1958 36646
imp 4923 36687
all 36688
spec 36689 5 4045
spec 36686 1 36690
mp 3658 36691 4045
imp 1958 2575
imp 4923 36693
all 36694
all 36695
imp 3418 1647
imp 3403 36697
all 36698
all 36699
imp 363 421
imp 8323 36701
imp 36700 36702
imp 2684 1926
imp 5368 36704
all 36705
all 36706
imp 2575 1958
imp 4923 36708
imp 36707 36709
all 36710
imp 3174 1958
imp 1853 36712
all 36713
all 36714
imp 1647 3418
imp 794 36716
imp 36715 36717
all 36718
all 36719
= 671 1640
imp 36721 89
all 36722
imp 36723 89
imp 36724 89
imp 1638 36725
imp 36726 89
imp 3650 36727
imp 1853 36728
all 36729
all 36730
= 412 802
imp 36732 89
all 36733
imp 36734 89
imp 36735 89
imp 800 36736
imp 36737 89
imp 36738 2684
imp 794 36739
imp 36731 36740
all 36741
all 36742
all 36743
imp 5402 1647
imp 1853 36745
all 36746
all 36747
imp 809 3174
imp 794 36749
imp 36748 36750
all 36751
all 36752
all 36753
all 36754
= 935 1951
imp 36756 89
all 36757
imp 36758 89
imp 36759 89
imp 1949 36760
imp 36761 89
imp 36762 1647
imp 1853 36763
all 36764
all 36765
= 489 1640
imp 36767 89
all 36768
imp 36769 89
imp 36770 89
imp 1638 36771
imp 36772 89
imp 809 36773
imp 794 36774
imp 36766 36775
all 36776
all 36777
all 36778
all 36779
all 36780
spec 1971 650 4045
spec 36781 255 36782
spec 36755 127 36783
spec 36744 17 36784
spec 36720 405 36785
spec 36711 5 36786
spec 36703 1 36787
mp 36696 36788 4045
mp 3658 36789 4045
mp 322 36790 4045
mp 1647 36692 36791
intro 36792
= 25 412
imp 36794 89
all 36795
imp 36796 89
imp 1350 3361
imp 136 36798
spec 225 5 4045
spec 36799 405 36800
imp 15518 136
spec 1140 5 4045
spec 36802 405 36803
mp 12892 36804 4045
mp 36797 36801 36805
mp 36674 36806 4045
mp 3658 36793 36807
mp 36109 4045 36808
intro 36809
imp 3403 755
= 13322 17
imp 36812 89
all 36813
imp 36814 89
imp 36815 2065
imp 36816 89
imp 36811 36817
imp 36818 89
= 388 22651
imp 36820 89
all 36821
imp 36822 89
+ 22656 127
= 489 36824
imp 36825 89
all 36826
imp 36827 89
imp 36828 89
imp 36823 36829
imp 36830 89
imp 36831 89
imp 36819 36832
imp 36833 89
imp 36834 89
all 36835
imp 36836 89
subst 1116 5 405 4045 4888
= 17469 678
imp 36839 89
all 36840
imp 36841 89
imp 36842 8085
= 13322 671
imp 36844 89
all 36845
imp 36846 89
= 1 2580
imp 36847 36848
imp 36849 89
imp 36843 36850
imp 36851 89
imp 36852 36605
imp 36853 89
imp 36854 89
all 36855
imp 36856 89
* 3781 127
s 36858
= 7 36859
imp 36860 89
all 36861
imp 36862 89
* 1 36859
+ 36864 5
= 142 36865
imp 36866 89
all 36867
imp 36868 89
imp 36869 89
imp 36863 36870
imp 36871 89
= 3426 36859
imp 36873 89
all 36874
imp 36875 89
+ 36864 255
= 142 36877
imp 36878 89
all 36879
imp 36880 89
imp 36881 89
imp 36876 36882
imp 36883 89
* 2580 142
s 36885
= 3717 36886
imp 36887 89
all 36888
imp 36889 89
* 1 36886
+ 36891 650
= 255 36892
imp 36893 89
all 36894
imp 36895 89
imp 36896 89
imp 36890 36897
imp 36898 89
= 7 36886
imp 36900 89
all 36901
imp 36902 89
+ 36891 5
= 255 36904
imp 36905 89
all 36906
imp 36907 89
imp 36908 89
imp 36903 36909
imp 36910 89
imp 36911 22756
imp 36899 36912
* 4948 255
s 36914
= 184 36915
imp 36916 89
all 36917
imp 36918 89
* 1 36915
+ 36920 17
= 650 36921
imp 36922 89
all 36923
imp 36924 89
imp 36925 89
imp 36919 36926
imp 36927 89
= 7 36915
imp 36929 89
all 36930
imp 36931 89
+ 36920 5
= 650 36933
imp 36934 89
all 36935
imp 36936 89
imp 36937 89
imp 36932 36938
imp 36939 89
imp 36940 119
imp 36928 36941
all 36942
imp 2135 119
imp 21178 36944
all 36945
all 36946
= 412 344
imp 36948 89
all 36949
imp 36950 89
imp 36951 89
imp 342 36952
imp 36953 89
= 412 356
imp 36955 89
all 36956
imp 36957 89
imp 36958 89
imp 355 36959
imp 36960 89
imp 36961 119
imp 36954 36962
all 36963
all 36964
all 36965
spec 369 127 4045
spec 36966 17 36967
spec 36947 405 36968
spec 36943 142 36969
spec 36913 1 36970
mp 36884 36971 4045
= 184 1790
imp 36973 89
all 36974
imp 36975 89
* 1 1790
+ 36977 17
= 255 36978
imp 36979 89
all 36980
imp 36981 89
imp 36982 89
imp 36976 36983
imp 36984 89
subst 36985 5 405 4045 4045
mp 36872 36972 36986
subst 36857 142 1 36987 4045
subst 36837 405 5 36838 36988
mp 36109 4045 36989
intro 36990
mp 36674 36810 36991
intro 36992
dne 36993
intro 36994
intro 36995
gen 36996
gen 36997
mp 36523 36672 36998
intro 36999
mp 36670 36671 37000
intro 37001
intro 37002
mp 36532 4045 4045
intro 37004
intro 37005
mp 36534 4045 37006
intro 37007
dne 37008
mp 36532 37003 37009
intro 37010
mp 3565 4045 4045
intro 37012
intro 37013
mp 36534 4045 37014
intro 37015
dne 37016
mp 3565 37011 37017
intro 37018
mp 36535 37019 4045
mp 36656 4045 37020
intro 37021
gen 37022
mp 36537 4045 37023
intro 37024
dne 37025
mp 36620 4045 37026
intro 37027
gen 37028
mp 36540 36592 37029
intro 37030
dne 37031
mp 36529 4045 37032
intro 37033
gen 37034
mp 36508 36519 37035
intro 37036
dne 37037
mp 36496 4045 37038
intro 37039
gen 37040
mp 2050 4045 37041
intro 37042
dne 37043
mp 36476 4045 37044
intro 37045
gen 37046
mp 2053 36467 37047
intro 37048
dne 37049
intro 37050
intro 37051
gen 37052
mp 36361 36453 37053
gen 37054
gen 37055
gen 37056
mp 2059 36347 37057
intro 37058
imp 421 89
all 37060
imp 1958 89
all 37062
imp 37063 89
= 671 315
imp 37065 89
all 37066
imp 37067 89
imp 37068 89
imp 313 37069
imp 37070 89
imp 37071 89
all 37072
imp 37073 89
all 37074
spec 1729 650 4045
spec 37075 255 37076
spec 37064 5 37077
= 184 34917
imp 37079 89
all 37080
imp 37081 89
+ 34922 17
= 405 37083
imp 37084 89
all 37085
imp 37086 89
imp 37087 89
imp 37082 37088
imp 37089 89
imp 34930 119
imp 37090 37091
* 256 405
s 37093
= 184 37094
imp 37095 89
all 37096
imp 37097 89
* 1 37094
+ 37099 17
= 412 37100
imp 37101 89
all 37102
imp 37103 89
imp 37104 89
imp 37098 37105
imp 37106 89
= 7 37094
imp 37108 89
all 37109
imp 37110 89
+ 37099 5
= 412 37112
imp 37113 89
all 37114
imp 37115 89
imp 37116 89
imp 37111 37117
imp 37118 89
imp 37119 119
imp 37107 37120
all 37121
= 184 611
imp 37123 89
all 37124
imp 37125 89
+ 616 17
= 477 37127
imp 37128 89
all 37129
imp 37130 89
imp 37131 89
imp 37126 37132
imp 37133 89
imp 624 119
imp 37134 37135
all 37136
all 37137
= 671 344
imp 37139 89
all 37140
imp 37141 89
imp 37142 89
imp 342 37143
imp 37144 89
= 671 356
imp 37146 89
all 37147
imp 37148 89
imp 37149 89
imp 355 37150
imp 37151 89
imp 37152 119
imp 37145 37153
all 37154
all 37155
all 37156
spec 369 255 4045
spec 37157 142 37158
spec 37138 17 37159
spec 37122 1 37160
spec 37092 5 37161
imp 486 34930
imp 21094 37163
imp 3418 1926
imp 1911 37165
all 37166
spec 37167 17 4045
spec 37164 1 37168
mp 2078 37169 4045
mp 421 37170 4045
mp 21353 37162 37171
mp 33980 37172 4045
subst 486 1 5 37173 4045
mp 33682 4045 37174
intro 37175
gen 37176
mp 37061 37078 37177
intro 37178
dne 37179
intro 37180
intro 37181
intro 37182
gen 37183
gen 37184
gen 37185
gen 37186
gen 37187
gen 37188
gen 37189
mp 1972 37059 37190
intro 37191
imp 1750 753
imp 587 37193
all 37194
+ 2921 1
= 37196 5
imp 37197 89
all 37198
imp 37199 89
imp 37200 89
imp 37195 37201
imp 37202 89
imp 37203 89
imp 587 37204
imp 37205 89
imp 37206 89
all 37207
+ 29024 1
= 37209 5
imp 37210 89
all 37211
imp 37212 89
imp 37213 89
imp 1708 37214
imp 37215 89
imp 37216 89
imp 587 37217
imp 37218 89
imp 37219 89
all 37220
imp 37221 89
spec 1718 128 4045
spec 37222 5 37223
imp 9065 36553
all 37225
all 37226
imp 37227 89
imp 2177 37228
imp 37229 89
imp 37230 89
all 37231
imp 37232 89
imp 37233 89
all 37234
imp 37235 89
imp 1926 1893
imp 1911 37237
all 37238
all 37239
imp 37240 89
all 37241
imp 30440 753
imp 587 37243
all 37244
imp 1958 1893
imp 9065 37246
all 37247
all 37248
imp 37249 89
all 37250
imp 37251 89
imp 21117 37252
imp 37245 37253
imp 587 37254
imp 3418 1893
imp 1853 37256
all 37257
all 37258
imp 37259 89
all 37260
imp 37261 89
imp 21148 37262
imp 1708 37263
imp 587 37264
all 37265
= 3151 5
imp 37267 89
all 37268
imp 37269 89
= 678 1640
imp 37271 89
all 37272
imp 37273 89
imp 37274 89
imp 1638 37275
imp 37276 89
imp 37277 1893
imp 1853 37278
all 37279
all 37280
imp 37281 89
all 37282
imp 37283 89
imp 37270 37284
imp 1708 37285
imp 587 37286
all 37287
all 37288
spec 1906 142 4045
spec 37289 127 37290
spec 37266 17 37291
spec 37255 1 37292
mp 587 37293 4045
mp 37195 37294 4045
= 1974 2921
imp 37296 89
all 37297
imp 37298 89
= 21113 29024
imp 37300 89
all 37301
imp 37302 89
imp 37213 21117
imp 37303 37304
= 2015 17
imp 37306 89
all 37307
imp 37308 89
imp 123 21148
imp 37309 37310
all 37311
spec 140 142 4045
spec 37312 29171 37313
spec 37305 1 37314
= 29171 29171
spec 37297 5 4045
refl 29171
law 37318
mp 37316 37317 37319
intro 37320
mp 37299 37315 37321
mp 37200 37322 4045
mp 21090 37295 37323
imp 3418 322
imp 3658 37325
all 37326
all 37327
imp 37328 89
imp 3464 37329
imp 37330 89
imp 37331 89
all 37332
imp 37333 89
imp 37334 89
all 37335
imp 37336 89
* 256 127
s 37338
= 254 37339
imp 37340 89
all 37341
imp 37342 89
* 1 37339
+ 37344 142
= 5 37345
imp 37346 89
all 37347
imp 37348 89
imp 37349 89
imp 37343 37350
imp 37351 89
= 142 2568
imp 37353 89
all 37354
imp 37355 89
imp 37356 89
imp 2566 37357
imp 37358 89
= 127 2568
imp 37360 89
all 37361
imp 37362 89
imp 37363 89
imp 2566 37364
imp 37365 89
imp 37359 37366
imp 9065 37367
all 37368
all 37369
imp 37370 89
imp 37352 37371
imp 37372 89
imp 37373 89
all 37374
imp 30440 1145
imp 587 37376
all 37377
imp 12888 1149
imp 587 37379
all 37380
* 651 142
s 37382
= 184 37383
imp 37384 89
all 37385
imp 37386 89
* 1 37383
+ 37388 17
= 5 37389
imp 37390 89
all 37391
imp 37392 89
imp 37393 89
imp 37387 37394
imp 37395 89
= 255 1640
imp 37397 89
all 37398
imp 37399 89
imp 37400 89
imp 1638 37401
imp 37402 89
imp 37403 1860
imp 3658 37404
all 37405
all 37406
imp 37407 89
imp 37396 37408
imp 37409 89
imp 37410 89
all 37411
imp 37412 89
imp 1705 37413
imp 37381 37414
imp 1098 37415
imp 1705 1276
imp 587 37417
all 37418
= 5 33973
imp 37420 89
all 37421
imp 37422 89
imp 37423 89
imp 33972 37424
imp 37425 89
= 650 1919
imp 37427 89
all 37428
imp 37429 89
imp 37430 89
imp 1917 37431
imp 37432 89
= 127 1919
imp 37434 89
all 37435
imp 37436 89
imp 37437 89
imp 1917 37438
imp 37439 89
imp 37433 37440
imp 1853 37441
all 37442
all 37443
imp 37444 89
imp 37426 37445
imp 37446 89
imp 37447 89
all 37448
imp 37449 89
imp 1750 37450
imp 37419 37451
imp 1392 37452
all 37453
spec 1876 1 4045
spec 1875 5 37455
spec 37454 127 37456
spec 37416 17 37457
mp 1121 37458 4045
mp 37378 37459 4045
= 37209 17
imp 37461 89
all 37462
imp 37463 89
= 128 29024
imp 37465 89
all 37466
imp 37467 89
= 143 29095
imp 37469 89
all 37470
imp 37471 89
+ 29095 1
= 37473 5
imp 37474 89
all 37475
imp 37476 89
imp 37477 1886
imp 37472 37478
imp 123 21090
imp 21060 37480
all 37481
spec 140 17 4045
spec 37482 2921 37483
spec 37479 5 37484
= 29043 2921
spec 37466 255 4045
spec 34540 255 34541
mp 37486 37487 37488
intro 37489
mp 37468 37485 37490
mp 37464 37491 4045
mp 132 37460 37492
= 3717 8475
imp 37494 89
all 37495
imp 37496 89
+ 8480 650
= 17 37498
imp 37499 89
all 37500
imp 37501 89
imp 37502 89
imp 37497 37503
imp 37504 89
imp 2684 322
imp 2562 37506
all 37507
all 37508
imp 37509 89
imp 37505 37510
imp 37511 89
imp 37512 89
all 37513
imp 37514 89
imp 37515 89
all 37516
imp 37517 89
spec 37516 1 4045
imp 1958 37366
imp 9065 37520
all 37521
all 37522
imp 37523 89
imp 37352 37524
imp 37525 89
spec 37332 17 4045
mp 37352 4045 4045
= 255 2128
imp 37529 89
all 37530
imp 37531 89
imp 37532 89
imp 2126 37533
imp 37534 89
= 142 2128
imp 37536 89
all 37537
imp 37538 89
imp 37539 89
imp 2126 37540
imp 37541 89
imp 37535 37542
imp 3149 37543
= 255 1919
imp 37545 89
all 37546
imp 37547 89
imp 37548 89
imp 1917 37549
imp 37550 89
imp 37433 37551
imp 2562 37552
all 37553
spec 37554 5 4045
spec 37544 1 37555
mp 9065 37556 4045
imp 1607 37535
imp 3149 37558
imp 2684 37433
imp 2562 37560
all 37561
spec 37562 5 4045
spec 37559 1 37563
mp 9065 37564 4045
mp 1958 37565 4045
mp 37359 37557 37566
intro 37567
intro 37568
gen 37569
gen 37570
mp 37523 37528 37571
intro 37572
mp 37526 37527 37573
intro 37574
mp 37334 37519 37575
intro 37576
intro 37577
mp 37370 4045 4045
intro 37579
intro 37580
mp 37372 4045 37581
intro 37582
dne 37583
mp 37370 37578 37584
intro 37585
intro 37528
intro 37587
mp 37372 4045 37588
intro 37589
dne 37590
mp 37352 37586 37591
intro 37592
mp 37373 37593 4045
mp 37518 4045 37594
intro 37595
gen 37596
mp 37375 37493 37597
intro 37598
dne 37599
mp 37337 4045 37600
intro 37601
gen 37602
mp 37242 37324 37603
intro 37604
dne 37605
intro 37606
mp 37200 4045 4045
intro 37608
intro 37609
mp 37202 4045 37610
intro 37611
dne 37612
mp 37200 37607 37613
intro 37614
mp 37195 4045 4045
intro 37616
intro 37617
mp 37202 4045 37618
intro 37619
dne 37620
mp 37195 37615 37621
intro 37622
mp 37203 4045 4045
intro 37624
intro 37625
mp 37205 4045 37626
intro 37627
dne 37628
mp 37203 37623 37629
intro 37630
mp 587 4045 4045
intro 37632
intro 37633
mp 37205 4045 37634
intro 37635
dne 37636
mp 587 37631 37637
intro 37638
mp 37206 37639 4045
mp 37236 4045 37640
intro 37641
gen 37642
mp 37208 37224 37643
intro 37644
dne 37645
gen 37646
gen 37647
gen 37648
gen 37649
mp 1943 37192 37650
intro 37651
imp 1926 37366
imp 1396 37653
all 37654
all 37655
imp 37656 89
all 37657
imp 37658 89
imp 1705 37659
all 37660
= 25 17
imp 37662 89
all 37663
imp 37664 89
spec 37660 5 4045
spec 107 5 4045
mp 37665 37666 37667
intro 37668
imp 3376 37653
all 37670
all 37671
imp 37672 89
all 37673
imp 37674 89
imp 1078 37675
imp 37660 37676
all 37677
imp 4493 1894
all 37679
all 37680
imp 37681 89
all 37682
imp 37683 89
imp 8202 37684
ind 37660
imp 2575 36406
imp 4493 37687
all 37688
all 37689
spec 37682 0 4045
mp 37690 37691 36447
intro 37692
intro 37693
mp 37685 37686 37694
mp 1705 4045 4045
imp 1958 1860
imp 21359 37697
all 37698
all 37699
imp 37700 89
all 37701
imp 37702 89
imp 2135 89
all 37704
spec 35941 5 35954
imp 3418 37440
imp 21073 37707
all 37708
all 37709
imp 37710 89
all 37711
imp 37712 89
= 5 32931
imp 37714 89
all 37715
imp 37716 89
imp 37717 89
imp 32930 37718
imp 37719 89
imp 37551 37440
imp 1911 37721
all 37722
all 37723
imp 37724 89
imp 37720 37725
imp 37726 89
imp 37727 89
all 37728
= 583 255
imp 37730 89
all 37731
imp 37732 89
imp 30440 1467
imp 587 37734
all 37735
= 5 33744
imp 37737 89
all 37738
imp 37739 89
imp 37740 89
imp 33743 37741
imp 37742 89
= 650 1951
imp 37744 89
all 37745
imp 37746 89
imp 37747 89
imp 1949 37748
imp 37749 89
= 127 1951
imp 37751 89
all 37752
imp 37753 89
imp 37754 89
imp 1949 37755
imp 37756 89
imp 37750 37757
imp 9065 37758
all 37759
all 37760
imp 37761 89
imp 37743 37762
imp 37763 89
imp 37764 89
all 37765
imp 37766 89
imp 30440 37767
imp 37736 37768
imp 37733 37769
= 583 650
imp 37771 89
all 37772
imp 37773 89
imp 1705 15559
imp 587 37775
all 37776
= 5 33675
imp 37778 89
all 37779
imp 37780 89
imp 37781 89
imp 33674 37782
imp 37783 89
= 405 3411
imp 37785 89
all 37786
imp 37787 89
imp 37788 89
imp 3409 37789
imp 37790 89
= 127 3411
imp 37792 89
all 37793
imp 37794 89
imp 37795 89
imp 3409 37796
imp 37797 89
imp 37791 37798
imp 1853 37799
all 37800
all 37801
imp 37802 89
imp 37784 37803
imp 37804 89
imp 37805 89
all 37806
imp 37807 89
imp 12888 37808
imp 37777 37809
imp 37774 37810
all 37811
= 412 1640
imp 37813 89
all 37814
imp 37815 89
imp 37816 89
imp 1638 37817
imp 37818 89
imp 37819 1860
imp 1853 37820
all 37821
all 37822
imp 37823 89
imp 1849 37824
imp 37825 89
imp 37826 89
all 37827
imp 37828 89
imp 1705 37829
imp 1842 37830
imp 1098 37831
all 37832
all 37833
spec 1876 5 4045
spec 37834 127 37835
spec 37812 17 37836
spec 37770 1 37837
mp 1392 37838 4045
= 8 405
imp 37840 89
all 37841
imp 37842 89
imp 37843 1467
imp 587 37844
spec 37845 1 4045
mp 587 37846 4045
= 143 650
imp 37848 89
all 37849
imp 37850 89
= 25 255
imp 37852 89
all 37853
imp 37854 89
imp 21090 123
imp 37855 37856
spec 140 1 4045
spec 139 127 37858
spec 37857 255 37859
mp 1750 37860 4045
mp 37851 37861 4045
mp 12888 37847 37862
intro 37863
intro 37864
gen 37865
mp 1753 37839 37866
= 2015 142
imp 37868 89
all 37869
imp 37870 89
imp 37270 123
imp 36797 37872
spec 139 650 37858
spec 37873 127 37874
imp 2273 33958
= 8 477
imp 37877 89
all 37878
imp 37879 89
imp 1958 37880
all 37881
= 8 671
imp 37883 89
all 37884
imp 37885 89
imp 37071 37886
all 37887
all 37888
spec 1881 650 4045
spec 37889 255 37890
spec 37882 17 37891
spec 37876 1 37892
mp 2135 37893 4045
mp 37843 37875 37894
mp 37871 37895 4045
mp 1750 37867 37896
imp 2684 37757
imp 12876 37898
all 37899
all 37900
imp 37901 89
all 37902
imp 37903 89
spec 37902 1 4045
imp 22333 89
= 650 617
imp 37907 89
all 37908
imp 37909 89
imp 37910 89
imp 615 37911
imp 37912 89
= 142 617
imp 37914 89
all 37915
imp 37916 89
imp 37917 89
imp 615 37918
imp 37919 89
imp 37913 37920
imp 2013 37921
= 255 3411
imp 37923 89
all 37924
imp 37925 89
imp 37926 89
imp 3409 37927
imp 37928 89
imp 37791 37929
imp 3658 37930
all 37931
spec 37932 5 4045
spec 37922 1 37933
mp 1911 37934 4045
imp 687 37913
imp 2013 37936
imp 3174 37791
imp 3658 37938
all 37939
spec 37940 5 4045
spec 37937 1 37941
mp 1911 37942 4045
mp 3418 37943 4045
mp 37551 37935 37944
intro 37945
= 25 650
imp 37947 89
all 37948
imp 37949 89
spec 36799 255 36800
spec 36802 255 36803
mp 21073 37952 4045
mp 37950 37951 37953
mp 37906 37954 4045
mp 1911 37946 37955
mp 37440 4045 37956
intro 37957
= 142 2031
imp 37959 89
all 37960
imp 37961 89
imp 37962 89
imp 2029 37963
imp 37964 89
subst 1116 5 255 4045 4888
* 651 477
s 37967
= 7 37968
imp 37969 89
all 37970
imp 37971 89
* 1 37968
+ 37973 5
= 671 37974
imp 37975 89
all 37976
imp 37977 89
imp 37978 89
imp 37972 37979
imp 37980 89
* 3663 412
s 37982
= 7 37983
imp 37984 89
all 37985
imp 37986 89
* 1 37983
+ 37988 5
= 142 37989
imp 37990 89
all 37991
imp 37992 89
imp 37993 89
imp 37987 37994
imp 37995 89
= 254 37968
imp 37997 89
all 37998
imp 37999 89
+ 37973 142
= 671 38001
imp 38002 89
all 38003
imp 38004 89
imp 38005 89
imp 38000 38006
imp 38007 89
* 3663 671
s 38009
= 3426 38010
imp 38011 89
all 38012
imp 38013 89
* 1 38010
+ 38015 255
= 678 38016
imp 38017 89
all 38018
imp 38019 89
imp 38020 89
imp 38014 38021
imp 38022 89
= 7 38010
imp 38024 89
all 38025
imp 38026 89
+ 38015 5
= 678 38028
imp 38029 89
all 38030
imp 38031 89
imp 38032 89
imp 38027 38033
imp 38034 89
imp 38035 28072
imp 38023 38036
= 184 30697
imp 38038 89
all 38039
imp 38040 89
+ 30702 17
= 491 38042
imp 38043 89
all 38044
imp 38045 89
imp 38046 89
imp 38041 38047
imp 38048 89
= 7 30697
imp 38050 89
all 38051
imp 38052 89
+ 30702 5
= 491 38054
imp 38055 89
all 38056
imp 38057 89
imp 38058 89
imp 38053 38059
imp 38060 89
imp 38061 119
imp 38049 38062
all 38063
spec 30341 255 30362
spec 38064 127 38065
spec 38037 1 38066
mp 38008 38067 4045
mp 37981 38068 4045
subst 37996 127 1 38069 4045
intro 38070
subst 15560 255 5 37966 23759
subst 35840 5 255 38072 4045
mp 37981 38071 38073
subst 37965 255 5 37966 38074
mp 37440 4045 38075
intro 38076
mp 37906 37958 38077
intro 38078
dne 38079
intro 38080
intro 38081
gen 38082
gen 38083
mp 37710 37905 38084
intro 38085
intro 38086
mp 37724 4045 4045
intro 38088
intro 38089
mp 37726 4045 38090
intro 38091
dne 38092
mp 37724 38087 38093
intro 38094
mp 37720 4045 4045
intro 38096
intro 38097
mp 37726 4045 38098
intro 38099
dne 38100
mp 37720 38095 38101
intro 38102
mp 37727 38103 4045
mp 37904 4045 38104
intro 38105
gen 38106
mp 37729 37897 38107
intro 38108
dne 38109
mp 37713 4045 38110
intro 38111
gen 38112
mp 37705 37706 38113
intro 38114
dne 38115
mp 37703 4045 38116
intro 38117
gen 38118
mp 37658 37696 38119
intro 38120
dne 38121
intro 38122
imp 201 123
imp 36459 38124
spec 139 208 37858
spec 38125 17 38126
mp 117 38127 21310
mp 1078 38128 4045
mp 1705 38123 38129
intro 38130
intro 38131
gen 38132
mp 37678 37695 38133
mp 37661 37669 38134
intro 38135
intro 38136
intro 38137
gen 38138
gen 38139
gen 38140
gen 38141
mp 1907 37652 38142
intro 38143
mp 319 4045 4045
intro 38145
intro 38146
mp 321 4045 38147
intro 38148
dne 38149
+ 5 314
= 38151 142
spec 37853 314 4045
* 5 338
+ 17 38154
= 38155 1
subst 8162 142 315 4045 23763
spec 34566 314 34567
subst 38156 315 142 38157 38158
mp 38152 38153 38159
intro 38160
mp 37855 4045 38161
intro 38162
gen 38163
mp 318 38150 38164
intro 38165
dne 38166
intro 38167
gen 38168
gen 38169
gen 38170
gen 38171
mp 1882 38144 38172
intro 38173
* 36363 1
* 714 17
s 38176
= 38175 38177
imp 38178 89
all 38179
imp 38180 89
imp 832 38181
all 38182
imp 38183 89
all 38184
imp 219 1276
imp 587 38186
all 38187
* 1985 1
* 2122 17
s 38190
= 38189 38191
imp 38192 89
all 38193
imp 38194 89
imp 1078 38195
all 38196
imp 38197 89
all 38198
imp 38199 89
imp 38188 38200
imp 1392 38201
spec 1805 17 4045
spec 38202 5 38203
mp 1098 38204 4045
mp 1842 38205 4045
= 5 33803
imp 38207 89
all 38208
imp 38209 89
imp 38210 89
imp 33802 38211
imp 38212 89
imp 1926 37440
imp 1911 38214
all 38215
all 38216
imp 38217 89
imp 38213 38218
imp 38219 89
imp 38220 89
all 38221
imp 38222 89
* 338 5
s 38224
* 337 255
+ 38226 17
* 38225 38227
+ 255 38228
= 38229 344
imp 38230 89
all 38231
imp 38232 89
imp 38233 89
imp 342 38234
imp 38235 89
* 986 127
s 38237
* 985 405
+ 38239 142
* 38238 38240
+ 405 38241
= 38242 1640
imp 38243 89
all 38244
imp 38245 89
imp 38246 89
imp 1638 38247
imp 38248 89
imp 1647 38249
imp 1853 38250
all 38251
all 38252
imp 38253 89
imp 38236 38254
imp 38255 89
s 323
* 308 142
+ 38258 5
* 38257 38259
+ 142 38260
spec 38221 38261 4045
= 25 337
imp 38263 89
all 38264
imp 38265 89
imp 136 15518
spec 190 5 4045
spec 38267 308 38268
= 143 337
imp 38270 89
all 38271
imp 38272 89
= 25 142
imp 38274 89
all 38275
imp 38276 89
= 128 255
imp 38278 89
all 38279
imp 38280 89
imp 21090 136
imp 38281 38282
imp 123 1886
imp 35911 38284
all 38285
spec 140 5 4045
spec 38286 127 38287
spec 38283 308 38288
mp 38277 38289 4045
+ 33604 1
= 38291 337
imp 38292 89
all 38293
imp 38294 89
= 143 33604
imp 38296 89
all 38297
imp 38298 89
= 1974 22692
imp 38300 89
all 38301
imp 38302 89
+ 22692 1
= 38304 5
imp 38305 89
all 38306
imp 38307 89
imp 38308 21090
imp 38303 38309
= 21113 17
imp 38311 89
all 38312
imp 38313 89
imp 123 21117
imp 38314 38315
all 38316
spec 140 127 4045
spec 38317 33581 38318
spec 38310 308 38319
= 127 33581
imp 28072 21090
spec 125 127 4045
spec 38322 33581 38323
= 1 33604
spec 56 127 4045
refl 33581
law 38327
subst 38325 33581 127 38326 38328
mp 38321 38324 38329
mp 38299 38320 38330
= 143 142
imp 38332 89
all 38333
imp 38334 89
= 583 253
imp 38336 89
all 38337
imp 38338 89
= 38304 261
imp 38340 89
all 38341
imp 38342 89
imp 21090 38343
imp 38339 38344
= 583 256
imp 38346 89
all 38347
imp 38348 89
+ 33619 1
= 38350 2163
imp 38351 89
all 38352
imp 38353 89
imp 123 38354
imp 38349 38355
all 38356
= 38350 163
imp 38358 89
all 38359
imp 38360 89
imp 123 38361
imp 1098 38362
all 38363
all 38364
spec 172 51 4045
spec 38365 183 38366
spec 38357 127 38367
spec 38345 127 38368
spec 1061 17 4045
mp 8190 38369 38370
spec 107 127 4045
mp 38335 38371 38372
mp 38295 38331 38373
mp 38273 38290 38374
mp 38266 38269 38375
mp 342 4045 38376
* 1 38259
+ 38378 142
* 38379 309
+ 38380 5
= 38261 38381
spec 38231 38379 4045
s 1820
* 38384 38227
+ 255 38385
* 1 38227
+ 38387 255
* 38388 338
+ 38389 17
= 38386 38390
* 714 1
s 38392
* 713 650
+ 38394 5
* 38393 38395
+ 650 38396
* 1 38395
+ 38398 650
* 38399 714
+ 38400 5
= 38397 38401
all 38402
* 986 1
s 38404
* 985 17
+ 38406 5
* 38405 38407
+ 17 38408
* 1 38407
+ 38410 17
* 38411 986
+ 38412 5
= 38409 38413
all 38414
all 38415
spec 1818 308 4045
spec 38416 142 38417
spec 38403 5 38418
spec 38391 1 38419
mp 38382 38383 38420
intro 38421
mp 38233 38377 38422
intro 38423
mp 38236 4045 38424
* 1634 1
= 38426 38241
imp 38427 89
all 38428
imp 38429 89
* 407 1
= 38431 5
imp 38432 89
all 38433
imp 38434 89
+ 412 5
= 38436 33675
imp 38437 89
all 38438
imp 38439 89
imp 38440 89
imp 33674 38441
imp 38442 89
imp 38435 38443
imp 33682 38444
+ 38394 127
* 38177 38446
= 184 472
imp 38448 89
all 38449
imp 38450 89
+ 478 17
= 477 38452
imp 38453 89
all 38454
imp 38455 89
imp 38456 89
imp 38451 38457
imp 38458 89
* 472 1
= 38460 5
imp 38461 89
all 38462
imp 38463 89
+ 477 5
= 38465 38452
imp 38466 89
all 38467
imp 38468 89
imp 38469 89
imp 38451 38470
imp 38471 89
imp 38464 38472
imp 38459 38473
all 38474
* 1594 1
= 38476 5
imp 38477 89
all 38478
imp 38479 89
+ 671 5
= 38481 36121
imp 38482 89
all 38483
imp 38484 89
imp 38485 89
imp 36120 38486
imp 38487 89
imp 38480 38488
imp 36128 38489
all 38490
all 38491
= 678 344
imp 38493 89
all 38494
imp 38495 89
imp 38496 89
imp 342 38497
imp 38498 89
+ 678 5
= 38500 344
imp 38501 89
all 38502
imp 38503 89
imp 38504 89
imp 342 38505
imp 38506 89
imp 1824 38507
imp 38499 38508
all 38509
all 38510
all 38511
spec 1838 650 4045
spec 38512 255 38513
spec 38492 5 38514
spec 38475 1 38515
spec 38445 38447 38516
mp 1647 38517 4045
= 38426 38238
imp 38519 89
all 38520
imp 38521 89
* 32904 142
s 38523
= 38431 38524
imp 38525 89
all 38526
imp 38527 89
* 38524 5
= 38431 38529
imp 38530 89
all 38531
imp 38532 89
imp 38528 38533
= 38460 17
imp 38535 89
all 38536
imp 38537 89
= 38460 69
imp 38539 89
all 38540
imp 38541 89
imp 38538 38542
all 38543
spec 1528 36363 4045
spec 38544 38177 38545
spec 38534 38446 38546
* 35757 1
= 38548 38524
imp 38549 89
all 38550
imp 38551 89
imp 2181 38552
spec 38553 5 4045
mp 1853 38554 4045
mp 38522 38547 38555
mp 38430 38518 38556
intro 38557
intro 38558
gen 38559
gen 38560
mp 38253 38425 38561
intro 38562
mp 38256 38262 38563
intro 38564
mp 38223 4045 38565
intro 38566
gen 38567
mp 38185 38206 38568
intro 38569
dne 38570
intro 38571
intro 38572
intro 38573
gen 38574
gen 38575
gen 38576
gen 38577
mp 1877 38174 38578
intro 38579
mp 342 4045 4045
intro 38581
intro 38582
mp 350 4045 38583
intro 38584
dne 38585
mp 342 4045 38586
mp 348 4045 4045
intro 38588
intro 38589
mp 350 4045 38590
intro 38591
dne 38592
= 28690 33803
imp 38594 89
all 38595
imp 38596 89
= 38392 17
imp 38598 89
all 38599
+ 405 127
+ 991 142
= 38601 38602
imp 38603 89
all 38604
imp 38605 89
* 8 714
+ 38607 127
= 28690 38608
spec 38604 8 4045
* 18 986
+ 38611 142
= 34539 38612
* 5 714
+ 38614 127
refl 650
law 38616
subst 33643 650 38615 4045 38617
* 17 986
+ 38619 142
+ 38620 1
= 38621 38612
* 986 5
= 1 38623
refl 38392
law 38625
subst 38624 38392 17 4045 38626
subst 1093 17 38392 38627 6787
+ 38620 38623
= 38629 1
* 1 8098
* 5 8098
+ 29400 127
+ 38632 38633
+ 5 38634
+ 8126 38635
+ 38631 38636
+ 1 38637
= 1 38612
= 38612 1
+ 38632 29400
+ 5 38641
+ 8126 38642
+ 38631 38643
+ 1 38644
+ 38645 127
* 255 650
* 5 38647
* 17 38647
+ 38649 29404
+ 17 38650
+ 25894 38651
+ 38648 38652
+ 5 38653
+ 38654 142
= 38655 1
+ 38644 127
+ 1 38657
+ 38653 142
+ 5 38659
= 38660 8
= 38659 1
+ 38643 127
+ 38631 38663
+ 38652 142
+ 38648 38665
+ 38648 1
= 38666 38667
= 38665 1
+ 38642 127
+ 8126 38670
+ 38651 142
+ 25894 38672
= 38673 29341
= 38672 1
+ 38641 127
+ 5 38676
+ 38650 142
+ 17 38678
= 38679 25
+ 38650 1
+ 38649 29409
= 38681 38682
* 650 405
* 127 38684
+ 38685 5
+ 38686 1
+ 38685 8
= 38687 38688
all 38689
spec 23 38632 4045
spec 38690 29400 38691
spec 38683 127 38692
refl 38677
law 38694
subst 38680 38676 38634 38693 38695
+ 38651 1
+ 17 38681
= 38697 38698
+ 127 8
= 174 38700
all 38701
spec 23 5 4045
spec 38702 38641 38703
spec 38699 127 38704
subst 38675 38677 38635 38696 38705
refl 38671
law 38707
subst 38674 38670 38635 38706 38708
+ 38652 1
+ 25894 38697
= 38710 38711
+ 25955 5
+ 38713 1
+ 25955 8
= 38714 38715
all 38716
spec 23 8126 4045
spec 38717 38642 38718
spec 38712 127 38719
subst 38669 38671 38636 38709 38720
refl 38664
law 38722
subst 38668 38663 38636 38721 38723
+ 38653 1
+ 38648 38710
= 38725 38726
* 17 38684
+ 38728 5
+ 38729 1
+ 38728 8
= 38730 38731
all 38732
spec 23 38631 4045
spec 38733 38643 38734
spec 38727 127 38735
subst 38662 38664 38637 38724 38736
refl 38658
law 38738
subst 38661 38657 38637 38737 38739
+ 38654 1
+ 5 38725
= 38741 38742
spec 23 1 4045
spec 22 38644 38744
spec 38743 127 38745
subst 38656 38658 38638 38740 38746
= 38612 29355
= 38611 1
+ 8098 255
+ 51 38750
* 13 38751
+ 5 17
+ 38647 650
+ 51 38754
* 38753 38755
= 38756 1
+ 38631 8126
+ 1 38758
+ 38759 38642
+ 38648 25894
+ 5 38761
+ 38762 38651
= 38763 1
+ 38758 38642
+ 1 38765
+ 38761 38651
+ 5 38767
= 38768 8
+ 38761 1
+ 38648 29341
= 38770 38771
spec 38733 8126 38734
spec 38772 38642 38773
refl 38766
law 38775
subst 38769 38765 38644 38774 38776
+ 38762 1
+ 5 38770
= 38778 38779
spec 22 38758 38744
spec 38780 38642 38781
subst 38764 38766 38645 38777 38782
* 1 38751
* 5 38751
+ 38784 38785
* 5 38755
* 17 38755
+ 38787 38788
= 38789 1
+ 38759 38785
+ 38762 38788
= 38792 38778
= 38788 1
* 5 51
* 5 38750
+ 38795 38796
* 17 38754
+ 4890 38798
= 38799 1
+ 5 38796
+ 17 38798
= 38802 25
+ 38647 1
* 17 38804
+ 38649 70
= 38805 38806
* 127 8
+ 163 493
= 38808 38809
all 38810
spec 74 5 4045
spec 38811 8098 38812
spec 38807 255 38813
refl 38801
law 38815
subst 38803 38796 38641 38814 38816
+ 1 38798
= 38799 38818
spec 53 5 4045
refl 38797
law 38821
subst 38819 38795 5 38820 38822
subst 38800 38801 38642 38817 38823
* 17 583
+ 4890 70
= 38825 38826
spec 38811 51 38812
spec 38827 38750 38828
subst 38794 38797 38642 38824 38829
refl 38791
law 38831
subst 38793 38785 38642 38830 38832
+ 1 38788
= 38789 38834
= 38787 1
* 1 38750
+ 52 38837
* 5 38754
+ 38795 38839
= 38840 1
+ 1 38837
+ 5 38839
= 38843 8
* 5 38804
+ 38648 59
= 38845 38846
spec 74 1 4045
spec 73 8098 38848
spec 38847 255 38849
refl 38842
law 38851
subst 38844 38837 38758 38850 38852
+ 1 38839
= 38840 38854
spec 53 1 4045
refl 38838
law 38857
subst 38855 52 1 38856 38858
subst 38841 38842 38759 38853 38859
* 5 583
+ 38795 59
= 38861 38862
spec 73 51 38848
spec 38863 38750 38864
subst 38836 38838 38759 38860 38865
refl 38786
law 38867
subst 38835 38784 38759 38866 38868
subst 38790 38791 38760 38833 38869
* 38753 1
+ 59 70
= 38871 38872
spec 80 1 4045
spec 79 5 38874
spec 38873 38751 38875
subst 38757 38786 38760 38870 38876
subst 38757 38760 38645 38783 38877
* 13 714
* 38753 986
= 38880 38871
= 986 1
+ 38750 51
+ 38754 51
= 38884 1
+ 51 255
+ 8098 38886
+ 38647 583
+ 51 38804
= 38888 38889
+ 38684 8
+ 38684 1
+ 5 38892
= 38891 38893
all 38894
spec 34 8098 4045
spec 38895 51 38896
spec 38890 255 38897
+ 255 51
+ 8098 38899
+ 650 51
+ 38647 38901
= 38902 38804
+ 1 650
= 21113 38904
spec 15 255 4045
spec 38905 51 38906
refl 38900
law 38908
subst 38903 38899 38886 38907 38909
+ 38754 1
+ 38647 21113
= 38911 38912
+ 38684 5
+ 38914 1
= 38915 38891
all 38916
spec 23 8098 4045
spec 38917 255 38918
spec 38913 51 38919
subst 38885 38900 38887 38910 38920
subst 38885 38887 38751 38898 38921
s 38750
= 1 38884
+ 38750 0
s 38925
+ 38754 0
s 38927
= 38928 208
add0 38750
law 38930
refl 38926
law 38932
subst 38929 38925 38750 38931 38933
addS 38750 0
law 38935
subst 38885 38926 38923 38934 38936
refl 38883
law 38938
subst 38924 38883 38923 38937 38939
= 986 208
= 985 1
+ 51 142
* 38943 255
* 38886 650
= 38945 1
+ 255 8098
spec 38905 8098 38906
+ 22692 8098
* 51 650
+ 38950 38647
+ 1 38647
= 38951 38952
spec 56 255 4045
refl 38949
law 38955
subst 38953 22692 255 38954 38956
* 38886 1
+ 55 1208
= 38958 38959
spec 34557 142 34558
spec 38960 255 38961
subst 38946 38949 38947 38957 38962
subst 38946 38947 38750 38948 38963
= 985 25913
= 256 1
+ 142 51
spec 29421 51 29422
= 1 38899
= 38899 1
+ 142 0
s 38971
+ 255 0
s 38973
= 38974 208
add0 142
law 38976
refl 38972
law 38978
subst 38975 38971 142 38977 38979
addS 142 0
law 38981
subst 38970 38972 253 38980 38982
refl 38967
law 38984
subst 38969 38967 253 38983 38985
subst 38966 38967 38943 38968 38986
refl 713
law 38988
subst 38965 253 38943 38987 38989
subst 38942 38944 38750 38964 38990
refl 714
law 38992
subst 38941 713 38750 38991 38993
subst 38882 38923 38883 38940 38994
subst 38882 38883 38751 38922 38995
refl 38879
law 38997
subst 38881 714 38751 38996 38998
= 38611 991
spec 34566 1 34567
refl 38607
law 39002
subst 39000 8 13 39001 39003
subst 38749 38879 38752 38999 39004
subst 38749 38752 38645 38878 39005
refl 38608
law 39007
subst 38748 38607 38645 39006 39008
subst 38640 38646 38638 38747 39009
subst 38639 38608 38638 39010 39008
+ 38635 38759
+ 29404 142
+ 38649 39013
+ 17 39014
+ 39015 38762
= 39016 1
+ 8126 38634
+ 38631 39018
+ 1 39019
+ 5 39020
+ 25894 39014
+ 38648 39022
+ 5 39023
+ 17 39024
= 39025 1
+ 5 39019
+ 1 39027
+ 17 39023
+ 5 39029
= 39030 8
= 39029 1
+ 5 39018
+ 38631 39033
+ 17 39022
+ 38648 39035
= 39036 38667
+ 17 29341
+ 25894 25
= 39038 39039
+ 5 128
= 38700 39041
all 39042
spec 34 5 4045
spec 39043 8126 39044
spec 39040 38634 39045
refl 39034
law 39047
subst 39037 39033 38636 39046 39048
+ 17 38667
+ 38648 25
= 39050 39051
spec 39043 38631 39044
spec 39052 39018 39053
subst 39032 39034 38637 39049 39054
refl 39028
law 39056
subst 39031 39027 38637 39055 39057
spec 39043 1 39044
spec 32 39019 39059
subst 39026 39028 38638 39058 39060
+ 38634 38759
+ 5 39062
+ 39014 38762
+ 17 39064
= 39065 25
= 39064 1
+ 8126 38633
+ 38631 39068
+ 1 39069
+ 38632 39070
+ 25894 39013
+ 38648 39072
+ 5 39073
+ 38649 39074
= 39075 1
+ 38632 39069
+ 1 39077
+ 38649 39073
+ 5 39079
= 39080 8
= 39079 1
+ 38632 39068
+ 38631 39083
+ 38649 39072
+ 38648 39085
= 39086 38667
+ 38649 29341
+ 38649 1
+ 25894 39089
= 39088 39090
+ 38685 1
+ 5 39092
= 38688 39093
all 39094
spec 34 38632 4045
spec 39095 8126 39096
spec 39091 38633 39097
refl 39084
law 39099
subst 39087 39083 39018 39098 39100
+ 38649 38667
+ 38648 39089
= 39102 39103
spec 39095 38631 39096
spec 39104 39068 39105
subst 39082 39084 39019 39101 39106
refl 39078
law 39108
subst 39081 39077 39019 39107 39109
+ 38649 8
+ 5 39089
= 39111 39112
spec 39095 1 39096
spec 39113 39069 39114
subst 39076 39078 39020 39110 39115
+ 38633 38759
+ 38632 39117
+ 39013 38762
+ 38649 39119
= 39120 39089
= 39119 1
+ 38631 29339
+ 1 39123
+ 29400 39124
+ 25894 142
+ 38648 39126
+ 5 39127
+ 29404 39128
= 39129 1
+ 29400 39123
+ 1 39131
+ 29404 39127
+ 5 39133
= 39134 8
= 39133 1
+ 29400 29339
+ 38631 39137
+ 29404 39126
+ 38648 39139
= 39140 38667
+ 29404 29341
+ 25894 29409
= 39142 39143
* 127 405
+ 39145 8
+ 39145 1
+ 5 39147
= 39146 39148
all 39149
spec 34 29400 4045
spec 39150 8126 39151
spec 39144 127 39152
refl 39138
law 39154
subst 39141 39137 39068 39153 39155
+ 29404 38667
+ 38648 29409
= 39157 39158
spec 39150 38631 39151
spec 39159 29339 39160
subst 39136 39138 39069 39156 39161
refl 39132
law 39163
subst 39135 39131 39069 39162 39164
+ 29404 8
+ 5 29409
= 39166 39167
spec 39150 1 39151
spec 39168 39123 39169
subst 39130 39132 39070 39165 39170
+ 127 38759
+ 29400 39172
+ 142 38762
+ 29404 39174
= 39175 29409
= 39174 1
+ 127 38758
+ 1 39178
+ 142 38761
+ 5 39180
= 39181 8
= 39180 1
+ 38631 29354
+ 38648 29376
= 39185 38667
refl 39184
law 39187
subst 39186 29354 29339 29358 39188
+ 142 38667
+ 38648 143
= 39190 39191
+ 255 8
+ 5 1974
= 39193 39194
all 39195
spec 34 127 4045
spec 39196 38631 39197
spec 39192 8126 39198
subst 39183 39184 39123 39189 39199
refl 39179
law 39201
subst 39182 39178 39123 39200 39202
spec 39196 1 39197
spec 29347 38758 39204
subst 39177 39179 39124 39203 39205
refl 39173
law 39207
subst 39176 39172 39124 39206 39208
+ 39013 1
+ 29404 143
= 39210 39211
+ 39145 5
+ 39213 1
= 39214 39146
all 39215
spec 23 29400 4045
spec 39216 127 39217
spec 39212 38759 39218
subst 39122 39173 39125 39209 39219
subst 39122 39125 39070 39171 39220
refl 39118
law 39222
subst 39121 39117 39070 39221 39223
+ 39014 1
+ 38649 39210
= 39225 39226
spec 38690 38633 38691
spec 39227 38759 39228
subst 39067 39118 39071 39224 39229
subst 39067 39071 39020 39116 39230
refl 39063
law 39232
subst 39066 39062 39020 39231 39233
+ 39015 1
+ 17 39225
= 39235 39236
spec 38702 38634 38703
spec 39237 38759 39238
subst 39017 39063 39021 39234 39239
subst 39017 39021 38638 39061 39240
+ 38635 38392
+ 39015 38623
= 39243 39235
= 38623 1
* 38751 1
* 38755 5
= 39247 1
* 38750 1
+ 55 39249
* 38754 5
+ 373 39251
= 39252 1
+ 1 39249
+ 5 39251
= 39255 8
= 39251 1
* 8098 1
+ 39258 1208
* 38647 5
+ 39260 2370
= 39261 1
+ 38631 1208
+ 38648 2370
= 39264 38667
refl 39263
law 39266
subst 39265 1208 8126 29362 39267
+ 1 2370
= 39261 39269
= 39260 1
* 142 8126
* 255 25894
= 39273 1
* 1 142
* 39275 255
* 29400 1
* 5 1208
= 39277 39278
spec 85 142 25919
spec 39279 255 39280
* 512 255
* 1206 650
= 39283 25913
spec 8148 1 8149
refl 39282
law 39286
subst 39284 512 39275 39285 39287
= 1 39283
= 25998 25896
all 39290
spec 86 142 4045
spec 39291 1 39292
spec 8117 255 39293
subst 39289 39282 39272 39294 39287
subst 39274 39282 39276 39288 39295
subst 39274 39276 38631 39281 39296
* 142 1208
* 255 2370
= 39299 1208
refl 39298
law 39301
subst 39300 1208 8126 29362 39302
* 38647 1
* 255 2372
= 39304 39305
spec 39291 255 39292
spec 39306 1 39307
subst 39271 39298 39272 39303 39308
subst 39271 39272 38631 39297 39309
refl 39259
law 39311
subst 39270 39258 38631 39310 39312
subst 39262 39263 38758 39268 39313
* 38754 1
+ 39304 2372
= 39315 39316
* 38914 1
* 38684 1
+ 39319 59
= 39318 39320
all 39321
spec 80 8098 4045
spec 39322 255 39323
spec 39317 1 39324
subst 39257 39259 38758 39314 39325
refl 39254
law 39327
subst 39256 39249 38758 39326 39328
+ 1 39251
= 39252 39330
spec 56 1 4045
refl 39250
law 39333
subst 39331 55 1 39332 39334
subst 39253 39254 38759 39329 39335
* 38755 1
+ 55 39315
= 39337 39338
spec 34557 38750 34558
spec 39339 1 39340
subst 39248 39250 38759 39336 39341
= 38623 64
subst 39343 714 38751 38996 38626
subst 39245 39246 38759 39342 39344
refl 39242
law 39346
subst 39244 38392 38759 39345 39347
+ 1 38623
= 38629 39349
= 38620 1
= 38620 29355
= 38619 1
= 38619 70
refl 38614
law 39355
subst 39354 714 38751 38996 39356
subst 39353 38785 38642 38830 39357
refl 38615
law 39359
subst 39352 38614 38642 39358 39360
subst 39351 38670 38635 38706 39361
+ 38615 38392
refl 39363
law 39364
subst 39350 38615 38635 39362 39365
subst 38630 39242 39012 39348 39366
subst 38630 39012 38638 39241 39367
subst 38630 38638 38608 39011 39368
subst 38622 38392 17 38628 39369
subst 38613 38615 650 38618 39370
mp 38609 38610 39371
intro 39372
mp 38606 4045 39373
intro 39374
gen 39375
mp 38600 4045 39376
intro 39377
dne 39378
mp 38597 4045 39379
intro 39380
gen 39381
mp 347 38593 39382
intro 39383
dne 39384
mp 1829 38587 39385
intro 39386
intro 39387
intro 39388
gen 39389
gen 39390
gen 39391
gen 39392
gen 39393
mp 1839 38580 39394
intro 39395
* 1579 1334
+ 127 39397
= 39398 1
* 5 127
* 1 39400
* 1 1487
* 17 29679
* 1 39403
+ 17 1487
+ 5 39405
+ 39404 39406
+ 39402 39407
+ 39401 39408
+ 64 39409
* 5 1334
+ 39411 127
* 39412 253
+ 39413 17
= 1 39414
= 39414 1
+ 39404 39405
+ 39402 39417
+ 39401 39418
+ 64 39419
+ 39420 5
* 5 1482
* 5 8096
* 127 29706
* 5 39424
+ 127 8096
+ 39425 39426
+ 39423 39427
+ 39422 39428
+ 25900 39429
+ 39430 17
= 39431 1
+ 39419 5
+ 64 39433
+ 39429 17
+ 25900 39435
= 39436 34785
= 39435 1
+ 39418 5
+ 39401 39439
+ 39428 17
+ 39422 39441
+ 39422 1
= 39442 39443
= 39441 1
+ 39417 5
+ 39402 39446
+ 39427 17
+ 39423 39448
+ 39423 1
= 39449 39450
= 39448 1
+ 39405 5
+ 39404 39453
+ 39426 17
+ 39425 39455
+ 39425 1
= 39456 39457
= 39455 1
+ 17 34773
+ 127 25
+ 17 128
= 39461 39462
spec 29348 5 29349
spec 39463 1487 39464
+ 1487 5
+ 17 39466
+ 8096 17
+ 127 39468
= 39469 128
+ 8096 1
+ 1 8096
= 39471 39472
spec 15 1487 4045
spec 39473 5 39474
refl 39467
law 39476
subst 39470 39466 34773 39475 39477
+ 39426 1
+ 127 39471
= 39479 39480
spec 29387 1487 29388
spec 39481 5 39482
subst 39459 39467 39460 39478 39483
subst 39459 39460 39406 39465 39484
refl 39454
law 39486
subst 39458 39453 39406 39485 39487
+ 39427 1
+ 39425 39479
= 39489 39490
* 255 255
* 142 39492
* 17 39493
+ 39494 5
+ 39495 1
+ 39494 8
= 39496 39497
all 39498
spec 23 39404 4045
spec 39499 39405 39500
spec 39491 5 39501
subst 39452 39454 39407 39488 39502
refl 39447
law 39504
subst 39451 39446 39407 39503 39505
+ 39428 1
+ 39423 39489
= 39507 39508
* 17 8098
+ 39510 5
+ 39511 1
+ 39510 8
= 39512 39513
all 39514
spec 23 39402 4045
spec 39515 39417 39516
spec 39509 5 39517
subst 39445 39447 39408 39506 39518
refl 39440
law 39520
subst 39444 39439 39408 39519 39521
+ 39429 1
+ 39422 39507
= 39523 39524
* 127 255
* 17 39526
+ 39527 5
+ 39528 1
+ 39527 8
= 39529 39530
all 39531
spec 23 39401 4045
spec 39532 39418 39533
spec 39525 5 39534
subst 39438 39440 39409 39522 39535
refl 39434
law 39537
subst 39437 39433 39409 39536 39538
+ 39430 1
+ 25900 39523
= 39540 39541
+ 39466 1
+ 1487 8
= 39543 39544
all 39545
spec 23 64 4045
spec 39546 39419 39547
spec 39542 5 39548
subst 39432 39434 39410 39539 39549
= 39414 42
= 39413 1
+ 39402 17
+ 64 39553
+ 51 127
* 39554 39555
+ 39423 127
+ 25900 39557
* 39558 38943
= 39559 1
+ 64 39401
+ 39561 39418
+ 25900 39422
+ 39563 1
+ 25900 39443
= 39564 39565
spec 39546 39401 39547
spec 39566 39418 39567
* 64 39555
* 39553 39555
+ 39569 39570
* 25900 38943
* 39557 38943
+ 39572 39573
= 39574 1
+ 39561 39570
+ 39563 39573
= 39577 39564
= 39573 1
+ 39402 39404
+ 39580 39405
+ 39423 39425
+ 39582 1
+ 39423 39457
= 39583 39584
spec 39515 39404 39516
spec 39585 39405 39586
* 39402 39555
* 17 39555
+ 39588 39589
* 39423 38943
* 127 38943
+ 39591 39592
= 39593 1
+ 39580 39589
+ 39582 39592
= 39596 39583
= 39592 1
+ 4890 1487
+ 4891 8096
= 39600 39472
refl 39599
law 39602
subst 39601 4890 17 4893 39603
* 127 583
+ 4891 493
= 39605 39606
* 142 8
+ 510 512
= 39608 39609
all 39610
spec 74 17 4045
spec 39611 51 39612
spec 39607 127 39613
subst 39598 39599 39405 39604 39614
refl 39595
law 39616
subst 39597 39589 39405 39615 39617
+ 1 39592
= 39593 39619
= 39591 1
* 39402 51
* 39402 127
+ 39622 39623
* 39423 51
* 39423 142
+ 39625 39626
= 39627 1
+ 39402 39623
+ 39423 39626
= 39630 39450
= 39626 1
* 1487 127
* 1 39633
* 8096 142
* 5 39635
= 39636 59
* 8096 1
* 127 512
= 39638 39639
* 510 1
* 142 59
= 39641 39642
all 39643
spec 86 17 4045
spec 39644 127 39645
spec 39640 127 39646
refl 39634
law 39648
subst 39637 39633 39403 39647 39649
* 39423 1
* 5 39638
= 39651 39652
spec 85 1487 25919
spec 39653 127 39654
subst 39632 39634 39404 39650 39655
refl 39629
law 39657
subst 39631 39623 39404 39656 39658
+ 1 39626
= 39627 39660
spec 53 39402 4045
refl 39624
law 39663
subst 39661 39622 39402 39662 39664
subst 39628 39629 39580 39659 39665
* 39423 583
+ 39625 39651
= 39667 39668
* 39510 8
* 39510 5
* 39510 1
+ 39671 39672
= 39670 39673
all 39674
spec 74 39402 4045
spec 39675 51 39676
spec 39669 127 39677
subst 39621 39624 39580 39666 39678
refl 39590
law 39680
subst 39620 39588 39580 39679 39681
subst 39594 39595 39581 39618 39682
* 39557 1
+ 39651 493
= 39684 39685
* 39511 1
+ 39672 59
= 39687 39688
all 39689
spec 80 39402 4045
spec 39690 17 39691
spec 39686 39555 39692
subst 39579 39590 39581 39683 39693
subst 39579 39581 39418 39587 39694
refl 39576
law 39696
subst 39578 39570 39418 39695 39697
+ 1 39573
= 39574 39699
= 39572 1
* 64 51
* 64 127
+ 39702 39703
* 25900 51
* 25900 142
+ 39705 39706
= 39707 1
+ 64 39703
+ 25900 39706
= 39710 34785
spec 25964 127 25965
refl 39709
law 39713
subst 39711 39703 39401 39712 39714
+ 1 39706
= 39707 39716
spec 53 64 4045
refl 39704
law 39719
subst 39717 39702 64 39718 39720
subst 39708 39709 39561 39715 39721
* 25900 583
+ 39705 25962
= 39723 39724
* 1487 8
* 1487 5
* 1487 1
+ 39727 39728
= 39726 39729
all 39730
spec 74 64 4045
spec 39731 51 39732
spec 39725 127 39733
subst 39701 39704 39561 39722 39734
refl 39571
law 39736
subst 39700 39569 39561 39735 39737
subst 39575 39576 39562 39698 39738
* 39558 1
+ 25962 39684
= 39740 39741
* 39466 1
+ 39728 59
= 39743 39744
all 39745
spec 80 64 4045
spec 39746 39553 39747
spec 39742 39555 39748
subst 39560 39571 39562 39739 39749
subst 39560 39562 39420 39568 39750
* 39554 276
* 39558 253
= 39753 39740
= 253 1
+ 127 51
spec 29356 51 29357
= 1 38967
= 38967 1
+ 127 0
s 39760
= 38972 208
add0 127
law 39763
refl 39761
law 39765
subst 39762 39760 127 39764 39766
addS 127 0
law 39768
subst 39759 39761 276 39767 39769
refl 39756
law 39771
subst 39758 39756 276 39770 39772
subst 39755 39756 39555 39757 39773
refl 39752
law 39775
subst 39754 276 39555 39774 39776
* 1 253
= 39413 39778
= 39412 1
+ 64 39402
+ 39781 17
+ 25900 39423
+ 39783 1
+ 25900 39450
= 39784 39785
spec 39546 39402 39547
spec 39786 17 39787
= 39412 34539
= 39411 1
* 1 34773
* 5 25
+ 25900 59
= 39792 39793
spec 73 5 38848
spec 39794 1487 39795
= 39411 59
= 1334 1
= 1334 42
= 512 39275
spec 66 127 4045
spec 39800 17 39801
refl 1808
law 39803
subst 39799 1301 1487 39802 39804
subst 39798 39466 34773 39475 39805
refl 1811
law 39807
subst 39797 1808 34773 39806 39808
subst 39790 39791 39781 39796 39809
refl 1812
law 39811
subst 39789 1811 39781 39810 39812
subst 39780 39782 39554 39788 39813
refl 1813
law 39815
subst 39779 1812 39554 39814 39816
subst 39552 39752 39556 39777 39817
subst 39552 39556 39420 39751 39818
refl 1814
law 39820
subst 39551 1813 39420 39819 39821
subst 39416 39421 39410 39550 39822
subst 39415 1814 39410 39823 39821
+ 39404 34773
+ 39402 39825
+ 39401 39826
+ 64 39827
+ 17 39828
+ 17 8096
+ 39425 39830
+ 39423 39831
+ 39422 39832
+ 25900 39833
+ 127 39834
= 39835 1
+ 17 39827
+ 64 39837
+ 127 39833
+ 25900 39839
= 39840 34785
= 39839 1
+ 17 39826
+ 39401 39843
+ 127 39832
+ 39422 39845
= 39846 39443
= 39845 1
+ 17 39825
+ 39402 39849
+ 127 39831
+ 39423 39851
= 39852 39450
= 39851 1
+ 39404 39460
+ 127 39830
+ 39425 39856
= 39857 39457
refl 39855
law 39859
subst 39858 39460 39406 39465 39860
+ 127 39457
+ 39425 128
= 39862 39863
spec 29348 39404 29349
spec 39864 34773 39865
subst 39854 39855 39407 39861 39866
refl 39850
law 39868
subst 39853 39849 39407 39867 39869
+ 127 39450
+ 39423 128
= 39871 39872
spec 29348 39402 29349
spec 39873 39825 39874
subst 39848 39850 39408 39870 39875
refl 39844
law 39877
subst 39847 39843 39408 39876 39878
+ 127 39443
+ 39422 128
= 39880 39881
spec 29348 39401 29349
spec 39882 39826 39883
subst 39842 39844 39409 39879 39884
refl 39838
law 39886
subst 39841 39837 39409 39885 39887
+ 127 34785
+ 25900 128
= 39889 39890
spec 29348 64 29349
spec 39891 39827 39892
subst 39836 39838 39410 39888 39893
= 39398 128
= 39397 1
+ 1 23765
+ 51 39897
* 39898 34773
* 5 142
+ 5 39900
+ 51 39901
* 39902 39830
= 39903 1
+ 39401 39580
+ 64 39905
+ 34773 39906
+ 39422 39582
+ 25900 39908
+ 39830 39909
= 39910 1
+ 39404 1487
+ 39402 39912
+ 39401 39913
+ 64 39914
+ 5 39915
+ 39425 8096
+ 39423 39917
+ 39422 39918
+ 25900 39919
+ 17 39920
= 39921 1
+ 5 39914
+ 64 39923
+ 17 39919
+ 25900 39925
= 39926 34785
= 39925 1
+ 5 39913
+ 39401 39929
+ 17 39918
+ 39422 39931
= 39932 39443
= 39931 1
+ 5 39912
+ 39402 39935
+ 17 39917
+ 39423 39937
= 39938 39450
+ 17 39457
+ 39425 25
= 39940 39941
spec 39043 39404 39044
spec 39942 1487 39943
refl 39936
law 39945
subst 39939 39935 39825 39944 39946
+ 17 39450
+ 39423 25
= 39948 39949
spec 39043 39402 39044
spec 39950 39912 39951
subst 39934 39936 39826 39947 39952
refl 39930
law 39954
subst 39933 39929 39826 39953 39955
+ 17 39443
+ 39422 25
= 39957 39958
spec 39043 39401 39044
spec 39959 39913 39960
subst 39928 39930 39827 39956 39961
refl 39924
law 39963
subst 39927 39923 39827 39962 39964
+ 17 34785
+ 25900 25
= 39966 39967
spec 39043 64 39044
spec 39968 39914 39969
subst 39922 39924 39828 39965 39970
+ 1487 39906
+ 5 39972
+ 8096 39909
+ 17 39974
= 39975 25
= 39974 1
+ 1487 39905
+ 64 39978
+ 8096 39908
+ 25900 39980
= 39981 34785
= 39980 1
+ 1487 39580
+ 39401 39984
+ 8096 39582
+ 39422 39986
= 39987 39443
= 39986 1
+ 1487 39404
+ 39402 39990
+ 8096 39425
+ 39423 39992
= 39993 39450
spec 39473 39404 39474
refl 39991
law 39996
subst 39994 39990 39912 39995 39997
+ 8096 39450
+ 39423 39471
= 39999 40000
+ 8098 8
+ 8098 1
+ 5 40003
= 40002 40004
all 40005
spec 34 1487 4045
spec 40006 39402 40007
spec 40001 39404 40008
subst 39989 39991 39913 39998 40009
refl 39985
law 40011
subst 39988 39984 39913 40010 40012
+ 8096 39443
+ 39422 39471
= 40014 40015
spec 40006 39401 40007
spec 40016 39580 40017
subst 39983 39985 39914 40013 40018
refl 39979
law 40020
subst 39982 39978 39914 40019 40021
+ 8096 34785
+ 25900 39471
= 40023 40024
spec 40006 64 40007
spec 40025 39905 40026
subst 39977 39979 39915 40022 40027
refl 39973
law 40029
subst 39976 39972 39915 40028 40030
+ 39830 1
+ 17 39471
= 40032 40033
spec 38702 1487 38703
spec 40034 39906 40035
subst 39911 39973 39916 40031 40036
subst 39911 39916 39828 39971 40037
* 51 34773
* 39897 34773
+ 40039 40040
* 51 39830
* 39901 39830
+ 40042 40043
= 40044 1
+ 34773 40040
+ 39830 40043
= 40047 40032
= 40043 1
+ 39401 39404
+ 39781 40050
+ 39422 39425
+ 39783 40052
= 40053 1
+ 39402 40050
+ 64 40055
+ 39423 40052
+ 25900 40057
= 40058 34785
+ 39423 39443
+ 39422 39450
= 40060 40061
+ 39510 1
+ 5 40063
= 39513 40064
all 40065
spec 34 39402 4045
spec 40066 39401 40067
spec 40062 39404 40068
refl 40056
law 40070
subst 40059 40055 39905 40069 40071
spec 39786 40050 39787
subst 40054 40056 39906 40072 40073
* 23765 34773
+ 39791 40075
* 5 39830
* 39900 39830
+ 40077 40078
= 40079 1
+ 39781 40075
+ 39783 40078
= 40082 39784
= 40078 1
* 23765 5
* 23765 1487
+ 40085 40086
* 39900 17
* 39900 8096
+ 40088 40089
= 40090 1
+ 39401 40086
+ 39422 40089
= 40093 39443
= 40089 1
* 127 1487
* 1 40096
* 142 8096
* 5 40098
= 40099 59
= 40098 1
* 1301 127
* 1333 142
= 40103 39275
refl 40102
law 40105
subst 40104 1301 1487 39802 40106
= 1 40103
* 1333 1
* 142 493
= 40109 40110
spec 8118 17 8119
spec 40111 127 40112
subst 40108 40102 40096 40113 40106
subst 40101 40102 39633 40107 40114
subst 40101 39633 39403 39647 40115
refl 40097
law 40117
subst 40100 40096 39403 40116 40118
* 39900 1
* 5 512
= 40120 40121
spec 85 127 25919
spec 40122 1487 40123
subst 40095 40097 39404 40119 40124
refl 40092
law 40126
subst 40094 40086 39404 40125 40127
+ 1 40089
= 40090 40129
= 40088 1
* 1 163
* 5 161
= 40133 59
spec 39800 5 39801
refl 40132
law 40136
subst 40134 163 39400 40135 40137
spec 40122 5 40123
subst 40131 40132 39401 40138 40139
refl 40087
law 40141
subst 40130 40085 39401 40140 40142
subst 40091 40092 40050 40128 40143
* 39900 25
+ 40088 40120
= 40145 40146
* 1477 8
* 1477 5
* 1477 1
+ 40149 40150
= 40148 40151
all 40152
spec 74 23765 4045
spec 40153 5 40154
spec 40147 1487 40155
subst 40084 40087 40050 40144 40156
refl 40081
law 40158
subst 40083 40075 40050 40157 40159
+ 1 40078
= 40079 40161
refl 40076
law 40163
subst 40162 39791 39781 39796 40164
subst 40080 40081 40051 40160 40165
* 39901 1
+ 59 40120
= 40167 40168
spec 79 23765 38874
spec 40169 34773 40170
subst 40049 40076 40051 40166 40171
subst 40049 40051 39906 40074 40172
refl 40046
law 40174
subst 40048 40040 39906 40173 40175
+ 1 40043
= 40044 40177
= 40042 1
* 51 1487
+ 373 40180
* 51 8096
+ 33619 40182
= 40183 1
+ 5 40180
+ 17 40182
= 40186 25
spec 56 1487 4045
refl 40185
law 40189
subst 40187 40180 1487 40188 40190
+ 1 40182
= 40183 40192
spec 56 5 4045
refl 40181
law 40195
subst 40193 373 5 40194 40196
subst 40184 40185 34773 40191 40197
* 51 25
+ 33619 55
= 40199 40200
* 51 8
+ 373 55
= 40202 40203
all 40204
spec 74 51 4045
spec 40205 5 40206
spec 40201 1487 40207
subst 40179 40181 34773 40198 40208
refl 40041
law 40210
subst 40178 40039 34773 40209 40211
subst 40045 40046 39907 40176 40212
* 39902 1
+ 55 40167
= 40214 40215
spec 34557 39897 34558
spec 40216 34773 40217
subst 39904 40041 39907 40213 40218
subst 39904 39907 39828 40038 40219
* 39898 1808
* 39902 1334
= 40222 40214
refl 40221
law 40224
subst 40223 1808 34773 39806 40225
* 1 1334
= 39397 40227
= 1579 1
+ 39897 51
+ 39901 51
= 40231 1
+ 51 23765
+ 1 40233
+ 5 583
+ 51 8
= 40235 40236
spec 34 1 4045
spec 33 51 40238
spec 40237 23765 40239
+ 23765 51
+ 1 40241
+ 39900 51
+ 5 40243
= 40244 8
+ 39900 1
+ 1 39900
= 40246 40247
spec 15 23765 4045
spec 40248 51 40249
refl 40242
law 40251
subst 40245 40241 40233 40250 40252
+ 39901 1
+ 5 40246
= 40254 40255
spec 22 23765 38744
spec 40256 51 40257
subst 40232 40242 40234 40253 40258
subst 40232 40234 39898 40240 40259
s 39897
= 1 40231
+ 39897 0
s 40263
+ 39901 0
s 40265
= 40266 208
add0 39897
law 40268
refl 40264
law 40270
subst 40267 40263 39897 40269 40271
addS 39897 0
law 40273
subst 40232 40264 40261 40272 40274
refl 40230
law 40276
subst 40262 40230 40261 40275 40277
= 1579 208
= 261 1
* 39555 1
* 38943 5
= 40282 1
+ 55 493
+ 373 510
= 40285 1
+ 1 493
+ 5 510
= 40288 8
spec 39800 1 39801
refl 40287
law 40291
subst 40289 493 23765 40290 40292
+ 1 510
= 40285 40294
refl 40284
law 40296
subst 40295 55 1 39332 40297
subst 40286 40287 39897 40293 40298
* 38943 1
+ 55 512
= 40300 40301
spec 34557 127 34558
spec 40302 1 40303
subst 40283 40284 39897 40299 40304
= 261 64
refl 281
law 40307
subst 40306 276 39555 39774 40308
subst 40280 40281 39897 40305 40309
refl 1807
law 40311
subst 40279 281 39897 40310 40312
subst 40229 40261 40230 40278 40313
subst 40229 40230 39898 40260 40314
refl 1809
law 40316
subst 40228 1807 39898 40315 40317
subst 39896 40221 39899 40226 40318
subst 39896 39899 39828 40220 40319
refl 1810
law 40321
subst 39895 1809 39828 40320 40322
subst 39399 39829 39410 39894 40323
subst 39399 39410 1814 39824 40324
gen 40325
gen 40326
gen 40327
gen 40328
mp 1819 39396 40329
intro 40330
imp 1078 38181
all 40332
imp 40333 89
all 40334
imp 40335 89
imp 219 40336
all 40337
spec 40337 1 4045
spec 107 1 4045
mp 107 40339 40340
intro 40341
imp 293 38181
all 40343
imp 40344 89
all 40345
imp 40346 89
imp 249 40347
imp 40337 40348
all 40349
imp 404 1797
all 40351
imp 40352 89
all 40353
imp 40354 89
imp 112 40355
ind 40337
* 6 127
s 40358
* 40359 1
* 309 0
s 40361
= 40360 40362
imp 40363 89
all 40364
imp 40365 89
imp 404 40366
all 40367
spec 40353 0 4045
mp 40368 40369 35115
intro 40370
intro 40371
mp 40356 40357 40372
spec 38125 5 38126
mp 117 40374 21310
mp 249 40375 4045
mp 219 4045 40376
* 986 17
s 40378
= 38189 40379
imp 40380 89
all 40381
imp 40382 89
imp 8236 40383
all 40384
imp 40385 89
all 40386
imp 40387 89
* 1758 5
= 40389 38393
imp 40390 89
all 40391
imp 40392 89
imp 40393 89
all 40394
= 128 127
imp 40396 89
all 40397
imp 40398 89
* 1634 5
= 40400 38405
imp 40401 89
all 40402
imp 40403 89
imp 40404 89
all 40405
imp 40406 89
imp 832 40407
imp 38335 40408
imp 37736 40409
imp 37733 40410
imp 12888 15559
imp 587 40412
all 40413
* 1913 5
s 38431
= 40415 40416
imp 40417 89
all 40418
imp 40419 89
imp 40420 89
all 40421
imp 40422 89
imp 249 40423
imp 37855 40424
imp 40414 40425
imp 37774 40426
all 40427
= 583 405
imp 40429 89
all 40430
imp 40431 89
= 59 412
imp 40433 89
all 40434
imp 40435 89
imp 1750 40436
imp 587 40437
all 40438
* 1945 5
* 611 1
s 40441
= 40440 40442
imp 40443 89
all 40444
imp 40445 89
imp 40446 89
all 40447
imp 40448 89
imp 249 40449
imp 1426 40450
imp 40439 40451
imp 40432 40452
all 40453
all 40454
spec 1774 127 4045
spec 40455 17 40456
spec 40428 17 40457
spec 40411 5 40458
mp 1392 40459 4045
mp 1753 40460 4045
spec 107 17 4045
mp 40399 40461 40462
mp 794 40463 4045
* 32904 17
s 40465
= 38548 40466
imp 40467 89
all 40468
imp 40469 89
imp 609 40470
all 40471
imp 40472 89
all 40473
imp 40474 89
* 2025 1
* 37983 17
s 40477
= 40476 40478
imp 40479 89
all 40480
imp 40481 89
imp 2217 40482
all 40483
imp 40484 89
all 40485
imp 40486 89
* 142 40466
+ 40488 17
* 32904 40489
s 40490
= 38548 40491
imp 40492 89
all 40493
imp 40494 89
imp 609 40495
all 40496
* 17 38393
+ 40498 1
spec 40485 40499 4045
* 1945 1
= 40501 5
imp 40502 89
all 40503
imp 40504 89
s 38623
* 38238 40506
* 127 40506
+ 40508 5
* 986 40509
s 40510
= 1 40491
* 32904 1
s 40513
* 142 40514
+ 40515 1
* 32904 40516
s 40517
* 38524 40514
= 40518 40519
* 37983 1
s 40521
* 5 40522
+ 40523 1
* 37983 40524
s 40525
* 37983 5
s 40527
* 40528 40522
= 40526 40529
all 40530
spec 1784 986 4045
spec 40531 127 40532
spec 40520 5 40533
refl 40511
law 40535
subst 40512 40511 40507 40534 40536
imp 4150 89
* 38524 40466
= 38548 40539
imp 40540 89
all 40541
imp 40542 89
* 37983 255
s 40544
= 40501 40545
imp 40546 89
all 40547
imp 40548 89
* 40545 5
= 40501 40550
imp 40551 89
all 40552
imp 40553 89
imp 40549 40554
= 38476 17
imp 40556 89
all 40557
imp 40558 89
= 38476 69
imp 40560 89
all 40561
imp 40562 89
imp 40559 40563
all 40564
* 208 650
s 40566
spec 1528 40567 4045
spec 40565 38238 40568
spec 40555 40506 40569
= 40476 40545
imp 40571 89
all 40572
imp 40573 89
imp 2181 40574
spec 40575 1 4045
spec 224 142 33959
spec 1139 142 33961
mp 609 40578 4045
mp 30440 40577 40579
mp 40538 40580 4045
mp 1342 40576 40581
mp 38552 40570 40582
mp 40543 4045 40583
intro 40584
* 37983 127
s 40586
* 40545 40587
= 40476 40588
imp 40589 89
all 40590
imp 40591 89
subst 755 1 142 4045 13034
* 651 412
s 40594
* 40595 1
= 40596 5
imp 40597 89
all 40598
imp 40599 89
* 40506 38238
= 1 40539
* 38524 1
* 1 38524
= 40603 40604
spec 66 38238 4045
spec 40605 40506 40606
refl 40507
law 40608
subst 40602 40507 40601 40607 40609
* 37094 1
= 40611 40466
imp 40612 89
all 40613
imp 40614 89
= 40596 40587
imp 40616 89
all 40617
imp 40618 89
* 40587 5
= 40596 40620
imp 40621 89
all 40622
imp 40623 89
imp 40619 40624
* 3663 477
s 40626
* 40627 1
= 40628 17
imp 40629 89
all 40630
imp 40631 89
= 40628 69
imp 40633 89
all 40634
imp 40635 89
imp 40632 40636
all 40637
spec 1528 34917 4045
spec 40638 40506 40639
spec 40625 38238 40640
* 34917 17
= 40642 40506
spec 40613 17 4045
mp 40643 40644 4045
intro 40645
mp 40615 40641 40646
subst 40600 40601 40507 40610 40647
subst 40592 142 1 40593 40648
mp 40543 4045 40649
intro 40650
mp 40538 40585 40651
intro 40652
dne 40653
subst 40505 40507 40511 40537 40654
intro 40655
gen 40656
mp 40497 40500 40657
intro 40658
mp 40487 4045 40659
intro 40660
gen 40661
mp 40392 4045 40662
intro 40663
dne 40664
mp 40475 4045 40665
intro 40666
gen 40667
mp 40395 40464 40668
intro 40669
dne 40670
mp 40388 4045 40671
intro 40672
gen 40673
mp 40335 40377 40674
intro 40675
dne 40676
intro 40677
intro 40678
gen 40679
mp 40350 40373 40680
mp 40338 40342 40681
intro 40682
intro 40683
gen 40684
gen 40685
mp 1806 40331 40686
intro 40687
* 17 33811
+ 40689 5
* 127 40690
s 40691
= 40692 1
* 5 509
* 1 40694
+ 25924 25900
+ 40695 40696
+ 51 40697
s 1301
* 40699 33811
= 1 40700
= 40700 1
+ 51 25900
+ 51 25924
* 40703 40704
+ 51 1487
+ 51 39400
* 40706 40707
= 40708 1
+ 40695 25900
+ 40704 40710
* 5 39403
+ 40712 1487
+ 40707 40713
= 40714 1
+ 25924 40710
+ 51 40716
+ 39400 40713
+ 51 40718
= 40719 583
+ 40712 1
+ 39400 40721
+ 39400 1
+ 40712 40723
= 40722 40724
+ 1482 8
+ 1482 1
+ 5 40727
= 40726 40728
all 40729
spec 34 25924 4045
spec 40730 40695 40731
spec 40725 25900 40732
refl 40717
law 40734
subst 40720 40716 40697 40733 40735
+ 40707 1
+ 51 40723
= 40737 40738
+ 34534 1
= 40740 40236
all 40741
spec 23 51 4045
spec 40742 25924 40743
spec 40739 40710 40744
subst 40715 40717 40698 40736 40745
* 51 40704
* 25900 40704
+ 40747 40748
* 51 40707
* 1487 40707
+ 40750 40751
= 40752 1
+ 40704 40748
+ 40707 40751
= 40755 40737
= 40751 1
+ 25900 40695
spec 34786 40695 34787
* 25900 25924
+ 39705 40760
* 1487 51
* 1487 39400
+ 40762 40763
= 40764 1
+ 25900 40760
+ 1487 40763
= 40767 34505
= 40763 1
* 1 509
* 5 40770
* 5 29679
* 17 40772
= 40773 1
* 64 509
spec 25964 509 25965
* 59 509
* 69 29679
* 1 29679
= 40778 40779
refl 40777
law 40781
subst 40780 59 64 25948 40782
= 1 40778
spec 84 509 25979
subst 40784 40777 40771 40785 40782
subst 40774 40777 40775 40783 40786
subst 40774 40775 40695 40776 40787
* 17 25924
* 5 40789
* 127 39400
* 17 40791
= 40792 70
= 40791 1
* 25924 17
* 39400 1
* 5 493
= 40796 40797
spec 85 17 25919
spec 40798 17 40799
* 70 17
* 163 127
= 40802 23765
spec 34762 1 34763
refl 40801
law 40805
subst 40803 70 25924 40804 40806
= 1 40802
spec 39644 1 39645
spec 25976 17 40809
subst 40808 40801 40789 40810 40806
subst 40794 40801 40795 40807 40811
subst 40794 40795 40770 40800 40812
refl 40790
law 40814
subst 40793 40789 40770 40813 40815
* 17 493
= 39728 40817
spec 25977 17 25978
spec 40818 25924 40819
subst 40769 40790 40771 40816 40820
subst 40769 40771 40695 40788 40821
refl 40766
law 40823
subst 40768 40760 40695 40822 40824
+ 1 40763
= 40764 40826
spec 53 25900 4045
refl 40761
law 40829
subst 40827 39705 25900 40828 40830
subst 40765 40766 40758 40825 40831
* 1487 583
+ 40762 39728
= 40833 40834
* 8096 8
* 8096 5
+ 40837 39638
= 40836 40838
all 40839
spec 74 25900 4045
spec 40840 51 40841
spec 40835 25924 40842
subst 40757 40761 40758 40832 40843
subst 40757 40758 40710 40759 40844
refl 40754
law 40846
subst 40756 40748 40710 40845 40847
+ 1 40751
= 40752 40849
= 40750 1
* 51 25924
+ 34967 40852
* 51 39400
+ 34967 40854
= 40855 1
+ 51 40852
+ 51 40854
= 40858 583
spec 56 25924 4045
refl 40857
law 40861
subst 40859 40852 25924 40860 40862
+ 1 40854
= 40855 40864
refl 40853
law 40866
subst 40865 34967 51 35058 40867
subst 40856 40857 40704 40863 40868
* 51 583
+ 34967 55
= 40870 40871
spec 40205 51 40206
spec 40872 25924 40873
subst 40851 40853 40704 40869 40874
refl 40749
law 40876
subst 40850 40747 40704 40875 40877
subst 40753 40754 40711 40848 40878
* 40706 1
+ 55 39728
= 40880 40881
spec 34557 25900 34558
spec 40882 40704 40883
subst 40709 40749 40711 40879 40884
subst 40709 40711 40698 40746 40885
* 40703 1776
* 40706 33811
= 40888 40880
= 33811 1
+ 25924 51
+ 1 39400
= 40723 40892
spec 15 25924 4045
spec 40893 51 40894
s 25924
+ 39400 51
= 1 40897
= 40897 1
+ 25924 0
s 40900
+ 39400 0
s 40902
= 40903 208
add0 25924
law 40905
refl 40901
law 40907
subst 40904 40900 25924 40906 40908
addS 25924 0
law 40910
subst 40899 40901 40896 40909 40911
refl 40891
law 40913
subst 40898 40891 40896 40912 40914
= 33811 208
refl 1776
law 40917
subst 40916 70 25924 40804 40918
subst 40890 40896 40891 40915 40919
subst 40890 40891 40704 40895 40920
refl 40887
law 40922
subst 40889 1776 40704 40921 40923
* 1 33811
= 40700 40925
= 40699 1
+ 25900 51
spec 34786 51 34787
s 25900
+ 1487 51
= 1 40931
= 40931 1
+ 25900 0
s 40934
+ 1487 0
s 40936
= 40937 208
add0 25900
law 40939
refl 40935
law 40941
subst 40938 40934 25900 40940 40942
addS 25900 0
law 40944
subst 40933 40935 40930 40943 40945
refl 40928
law 40947
subst 40932 40928 40930 40946 40948
= 40699 208
refl 422
law 40951
subst 40950 69 25900 34764 40952
subst 40927 40930 40928 40949 40953
subst 40927 40928 40703 40929 40954
refl 1781
law 40956
subst 40926 422 40703 40955 40957
subst 40702 40887 40705 40924 40958
subst 40702 40705 40698 40886 40959
subst 40701 1781 40698 40960 40957
+ 40697 51
+ 39400 1487
+ 40712 40963
+ 40964 51
= 40965 1
+ 51 40696
+ 40695 40967
+ 40712 583
+ 51 40721
= 40969 40970
* 17 39424
+ 40972 8
+ 40972 1
+ 5 40974
= 40973 40975
all 40976
spec 34 40695 4045
spec 40977 51 40978
spec 40971 40696 40979
+ 40696 51
+ 40695 40981
+ 40963 51
+ 40712 40983
= 40984 40721
= 40983 1
+ 25924 40703
+ 39400 583
= 40988 40738
spec 40730 51 40731
spec 40989 25900 40990
+ 25924 40928
+ 39400 40931
= 40993 40723
refl 40992
law 40995
subst 40994 40928 40703 40929 40996
+ 40963 1
+ 39400 34505
= 40998 40999
+ 1482 5
+ 41001 1
= 41002 40726
all 41003
spec 23 25924 4045
spec 41004 25900 41005
spec 41000 51 41006
subst 40986 40992 40987 40997 41007
subst 40986 40987 40967 40991 41008
refl 40982
law 41010
subst 40985 40981 40967 41009 41011
+ 40964 1
+ 40712 40998
= 41013 41014
+ 40972 5
+ 41016 1
= 41017 40973
all 41018
spec 23 40695 4045
spec 41019 40696 41020
spec 41015 51 41021
subst 40966 40982 40968 41012 41022
subst 40966 40968 40698 40980 41023
s 40697
= 1 40965
+ 40697 0
s 41027
+ 40964 0
s 41029
= 41030 208
add0 40697
law 41032
refl 41028
law 41034
subst 41031 41027 40697 41033 41035
addS 40697 0
law 41037
subst 40966 41028 41025 41036 41038
refl 40962
law 41040
subst 41026 40962 41025 41039 41041
= 40692 208
= 40691 1
* 1 25900
+ 41045 5
+ 1 41046
* 17 41047
* 5 1487
+ 41049 17
+ 5 41050
* 127 41051
= 41052 1
* 17 41046
+ 70 41054
* 127 41050
+ 163 41056
= 41057 1
+ 25924 41054
+ 39400 41056
= 41060 40723
= 41056 1
* 17 41045
+ 41063 69
* 127 41049
+ 41065 1301
= 41066 1
+ 40695 69
+ 40712 1301
= 41069 40721
refl 41068
law 41071
subst 41070 69 25900 34764 41072
+ 1 1301
= 41066 41074
= 41065 1
* 17 25900
* 1 41077
* 5 40096
= 41079 59
= 40096 1
* 25900 17
spec 40818 17 40819
* 69 17
= 40102 23765
refl 41084
law 41086
subst 41085 69 25900 34764 41087
= 1 40102
* 127 70
= 1441 41090
spec 39644 5 39645
spec 41091 17 41092
subst 41089 41084 41077 41093 41087
subst 41081 41084 41082 41088 41094
subst 41081 41082 40694 41083 41095
refl 41078
law 41097
subst 41080 41077 40694 41096 41098
* 25924 25900
spec 40798 25900 40799
* 70 25900
* 163 1487
= 41103 39402
refl 41102
law 41105
subst 41104 70 25924 40804 41106
= 1 41103
spec 25976 25900 40809
subst 41108 41102 41063 41109 41106
subst 41076 41102 41100 41107 41110
subst 41076 41100 41078 41101 41111
subst 41076 41078 40695 41099 41112
refl 41064
law 41114
subst 41075 41063 40695 41113 41115
subst 41067 41068 40710 41073 41116
+ 41049 1
* 127 41118
+ 41065 493
= 41119 41120
spec 39611 41045 39612
spec 41121 5 41122
subst 41062 41064 40710 41117 41123
refl 41059
law 41125
subst 41061 41054 40710 41124 41126
+ 1 41056
= 41057 41128
refl 41055
law 41130
subst 41129 70 25924 40804 41131
subst 41058 41059 40716 41127 41132
spec 39611 1 39612
spec 38810 41046 41134
subst 41053 41055 40716 41133 41135
subst 41053 40716 40697 40733 41136
= 40691 493
= 40690 1
+ 41046 1
+ 41050 5
= 41141 1
+ 41045 13
+ 41049 8
+ 5 41118
= 41144 41145
* 17 8096
+ 41147 8
+ 41147 1
+ 5 41149
= 41148 41150
all 41151
spec 34 41045 4045
spec 41152 1 41153
spec 41146 5 41154
+ 41045 8
+ 41049 18
= 41157 41118
refl 41156
law 41159
subst 41158 8 13 39001 41160
+ 41050 1
+ 41049 25
= 41162 41163
+ 41147 5
+ 41165 1
= 41166 41148
all 41167
spec 23 41045 4045
spec 41168 5 41169
spec 41164 1 41170
subst 41142 41156 41143 41161 41171
subst 41142 41143 41047 41155 41172
= 40690 13
= 40689 1
* 5 40704
* 17 40707
= 41177 1
+ 5 41045
spec 34566 41045 34567
* 5 25924
+ 38795 41181
* 17 39400
+ 4890 41183
= 41184 1
+ 5 41181
+ 17 41183
= 41187 25
= 41183 1
* 64 17
spec 25964 17 25965
* 59 17
* 69 127
= 41193 23765
refl 41192
law 41195
subst 41194 59 64 25948 41196
= 1 41193
spec 84 17 25979
subst 41198 41192 41181 41199 41196
subst 41189 41192 41190 41197 41200
subst 41189 41190 41045 41191 41201
refl 41186
law 41203
subst 41188 41181 41045 41202 41204
+ 1 41183
= 41184 41206
refl 41182
law 41208
subst 41207 38795 5 38820 41209
subst 41185 41186 41179 41205 41210
spec 38827 25924 38828
subst 41178 41182 41179 41211 41212
subst 41178 41179 41046 41180 41213
= 40689 70
refl 1777
law 41216
subst 41215 1776 40704 40921 41217
subst 41175 41176 41046 41214 41218
refl 1778
law 41220
subst 41174 1777 41046 41219 41221
subst 41139 41140 41047 41173 41222
refl 1779
law 41224
subst 41138 1778 41047 41223 41225
subst 41044 41048 40697 41137 41226
refl 1780
law 41228
subst 41043 1779 40697 41227 41229
subst 40693 41025 40962 41042 41230
subst 40693 40962 40698 41024 41231
subst 40693 40698 1781 40961 41232
gen 41233
gen 41234
gen 41235
mp 1785 40688 41236
intro 41237
* 2122 5
* 34917 1
s 41240
= 41239 41241
imp 41242 89
all 41243
imp 41244 89
imp 41245 89
all 41246
imp 41247 89
= 58 255
imp 41249 89
all 41250
spec 37735 208 4045
spec 1061 1 4045
mp 1061 41252 41253
= 128 142
imp 41255 89
all 41256
imp 41257 89
imp 1886 201
imp 1396 41259
spec 35104 17 35105
spec 41260 127 41261
+ 208 5
= 41263 17
spec 1076 5 4045
+ 6 17
= 41266 1
+ 51 13
+ 183 5
= 1 41269
= 41269 1
+ 4167 5
= 41272 1
+ 51 18
= 41274 583
refl 40236
law 41276
subst 41275 8 13 39001 41277
+ 4167 1
+ 51 25
= 41279 41280
spec 40742 5 40743
spec 41281 1 41282
subst 41273 40236 41268 41278 41283
= 41269 13
refl 7
law 41286
subst 41285 6 34534 34588 41287
subst 41271 40740 41268 41284 41288
subst 41270 7 41268 41289 41287
+ 583 5
spec 40742 1 40743
spec 40741 5 41292
= 41266 42
= 6 1
spec 15 1 4045
spec 14 51 41296
= 1 34565
= 34565 1
+ 1 0
s 41300
= 34573 208
add0 1
law 41303
refl 41301
law 41305
subst 41302 41300 1 41304 41306
addS 1 0
law 41308
subst 41299 41301 208 41307 41309
refl 35075
law 41311
subst 41298 35075 208 41310 41312
subst 41295 35075 583 41297 41313
refl 41263
law 41315
subst 41294 208 583 41314 41316
subst 41267 41291 41268 41293 41317
subst 41267 41268 7 41290 41318
subst 41267 7 17 4045 41319
mp 41264 41265 41320
intro 41321
mp 1078 41262 41322
mp 41258 41323 4045
mp 832 41254 41324
* 2260 5
s 40611
= 41326 41327
imp 41328 89
all 41329
imp 41330 89
imp 41331 89
all 41332
imp 41333 89
* 2122 1
* 2121 2121
* 2121 41336
s 41337
= 41335 41338
imp 41339 89
all 41340
= 583 2121
imp 41342 89
all 41343
imp 41344 89
spec 1738 1754 4045
= 583 261
imp 41347 89
all 41348
imp 41349 89
imp 587 41350
imp 38339 41351
spec 1700 183 4045
spec 41352 255 41353
mp 8190 41354 38370
mp 37774 41355 4045
mp 41345 41346 41356
* 3096 5
s 40596
= 41358 41359
imp 41360 89
all 41361
imp 41362 89
imp 41363 89
all 41364
imp 41365 89
* 253 17
* 253 2259
* 41367 41368
+ 41369 5
* 2260 41370
= 41371 41327
imp 41372 89
all 41373
imp 41374 89
* 276 2121
* 814 41376
+ 41377 1
spec 41364 41378 4045
* 2122 41378
* 34917 41377
s 41381
= 41380 41382
spec 41373 41377 4045
= 41371 1
* 2122 41377
+ 41386 41335
* 2260 41369
+ 41388 41326
= 41389 1
+ 41386 41338
* 2259 2259
* 2259 41392
s 41393
+ 41388 41394
= 41395 1
* 1633 41377
s 41397
+ 41386 41398
* 406 41369
s 41400
+ 41388 41401
= 41402 1
+ 2122 1633
* 41404 41377
s 41405
+ 2260 406
* 41407 41369
s 41408
* 1 41369
s 41410
= 41409 41411
= 1 37094
= 37094 1
+ 276 183
* 41415 650
s 41416
+ 253 276
* 41418 405
s 41419
= 41420 1
+ 2121 1633
s 41422
= 1 41407
+ 2260 1
+ 2259 1
s 41426
= 41425 41427
spec 11 2121 4045
spec 41428 1633 41429
refl 41404
law 41431
subst 41424 41404 41423 41430 41432
= 41420 208
* 41418 1
+ 264 281
= 41435 41436
+ 256 5
* 41438 1
* 256 1
+ 41440 59
= 41439 41441
all 41442
spec 80 276 4045
spec 41443 183 41444
spec 41437 650 41445
refl 41417
law 41447
subst 41434 41416 41422 41446 41448
subst 41421 41423 41404 41433 41449
s 25906
= 37094 41451
+ 276 17
s 41453
= 1 41418
addS 276 17
law 41456
refl 41415
law 41458
subst 41455 41415 41454 41457 41459
= 256 208
+ 253 127
= 1 41462
refl 41453
law 41464
subst 41463 41453 142 4045 41465
refl 253
law 41467
subst 41461 142 41453 41466 41468
subst 38966 41454 41415 41460 41469
refl 34917
law 41471
subst 41452 253 41415 41470 41472
subst 41414 41417 41404 41450 41473
subst 41413 34917 41404 41474 41472
refl 41406
law 41476
subst 41412 41404 34917 41475 41477
+ 41386 41397
s 41479
+ 41388 41400
s 41481
= 41482 208
= 1 41408
* 41407 1
* 2260 1
* 406 1
+ 41486 41487
= 41485 41488
+ 3096 5
* 41490 1
* 3096 1
+ 41492 59
= 41491 41493
all 41494
spec 80 2122 4045
spec 41495 1633 41496
spec 41489 41377 41497
refl 41405
law 41499
subst 41484 41405 41479 41498 41500
refl 41480
law 41502
subst 41483 41479 41405 41501 41503
addS 41386 41397
law 41505
subst 41403 41480 41406 41504 41506
subst 41403 41406 41382 41478 41507
+ 41388 208
= 41395 41509
= 1 41400
= 41400 1
* 183 814
* 650 41376
* 41513 41514
* 405 41368
* 1 41516
= 41517 41393
* 276 41367
= 1 41519
= 41519 1
* 183 5
* 276 41522
* 276 17
* 253 41524
= 41525 264
refl 41523
law 41527
subst 41526 41522 650 4045 41528
+ 41049 39400
+ 25900 41530
+ 5 41531
= 1 41525
= 41525 1
+ 5 25900
* 39555 41535
* 38943 39405
= 41537 1
+ 41535 41530
+ 39405 1
+ 17 34505
= 41540 41541
spec 38702 25900 38703
spec 41542 41530 41543
* 51 41535
* 127 41535
+ 41545 41546
* 51 39405
* 142 39405
+ 41548 41549
= 41550 1
+ 41535 41546
+ 39405 41549
= 41553 41540
= 41549 1
+ 39400 41049
+ 1 1482
= 40727 41557
spec 15 39400 4045
spec 41558 41049 41559
* 127 25900
+ 163 41561
* 142 1487
+ 161 41563
= 41564 1
+ 39400 41561
+ 1482 41563
= 41567 40727
= 41563 1
* 5 1301
* 17 1333
= 41571 70
refl 41570
law 41573
subst 41572 1301 1487 39802 41574
* 39400 17
* 1482 1
* 17 512
= 41577 41578
spec 25977 127 25978
spec 41579 17 41580
* 163 17
* 161 127
= 41583 23765
refl 41582
law 41585
subst 41584 163 39400 40135 41586
= 1 41583
* 161 1
* 142 70
= 41589 41590
spec 8118 5 8119
spec 41591 17 41592
subst 41588 41582 41561 41593 41586
subst 41569 41582 41576 41587 41594
subst 41569 41576 41570 41581 41595
subst 41569 41570 41049 41575 41596
refl 41566
law 41598
subst 41568 41561 41049 41597 41599
+ 1 41563
= 41564 41601
refl 41562
law 41603
subst 41602 163 39400 40135 41604
subst 41565 41566 41556 41600 41605
* 142 25
+ 161 512
= 41607 41608
* 255 8
+ 1206 1208
= 41610 41611
all 41612
spec 74 127 4045
spec 41613 5 41614
spec 41609 25900 41615
subst 41555 41562 41556 41606 41616
subst 41555 41556 41530 41560 41617
refl 41552
law 41619
subst 41554 41546 41530 41618 41620
+ 1 41549
= 41550 41622
= 41548 1
* 51 25900
+ 373 41625
+ 33619 40180
= 41627 1
+ 5 41625
+ 17 40180
= 41630 25
spec 56 25900 4045
refl 41629
law 41633
subst 41631 41625 25900 41632 41634
+ 1 40180
= 41627 41636
refl 41626
law 41638
subst 41637 373 5 40194 41639
subst 41628 41629 41535 41635 41640
spec 40201 25900 40207
subst 41624 41626 41535 41641 41642
refl 41547
law 41644
subst 41623 41545 41535 41643 41645
subst 41551 41552 41539 41621 41646
spec 40302 41535 40303
subst 41538 41547 41539 41647 41648
subst 41538 41539 41532 41544 41649
* 39555 41522
* 38943 41524
= 41652 40300
= 41524 1
* 4167 5
* 39555 17
= 41656 1
+ 373 69
+ 33619 1301
= 41659 1
+ 5 69
+ 17 1301
= 41662 25
refl 41661
law 41664
subst 41663 69 25900 34764 41665
= 41659 41074
refl 41658
law 41668
subst 41667 373 5 40194 41669
subst 41660 41661 41535 41666 41670
= 40281 40284
spec 34557 17 34558
spec 41672 5 41673
subst 41657 41658 41535 41671 41674
= 41524 25924
= 276 1
spec 34540 51 34541
= 1 39756
= 39756 1
= 39761 208
add0 17
law 41682
refl 34575
law 41684
subst 41681 34574 17 41683 41685
addS 17 0
law 41687
subst 41680 34575 183 41686 41688
refl 34569
law 41690
subst 41679 34569 183 41689 41691
subst 41677 34569 4167 41678 41692
refl 41522
law 41694
subst 41676 183 4167 41693 41695
subst 41654 41655 41535 41675 41696
refl 41651
law 41698
subst 41653 41522 41535 41697 41699
* 1 41524
= 41525 41701
subst 41702 276 39555 39774 41528
subst 41534 41651 41536 41700 41703
subst 41534 41536 41532 41650 41704
subst 41533 41523 41532 41705 41528
+ 5 39400
* 4167 41707
+ 17 1482
* 39555 41709
= 41710 1
+ 25900 41049
+ 41707 41712
+ 1487 41147
+ 41709 41714
= 41715 1
+ 39400 41712
+ 5 41717
+ 1482 41714
+ 17 41719
= 41720 25
= 41719 1
+ 25900 41556
+ 1482 41147
+ 1487 41724
= 41725 34505
refl 41723
law 41727
subst 41726 41556 41530 41560 41728
+ 1482 34505
+ 1487 40727
= 41730 41731
+ 39526 8
+ 39526 1
+ 5 41734
= 41733 41735
all 41736
spec 34 39400 4045
spec 41737 25900 41738
spec 41732 41049 41739
subst 41722 41723 41531 41729 41740
refl 41718
law 41742
subst 41721 41717 41531 41741 41743
+ 41709 1
+ 17 40727
= 41745 41746
spec 38702 39400 38703
spec 41747 41712 41748
subst 41716 41718 41532 41744 41749
* 51 41707
* 17 41707
+ 41751 41752
* 51 41709
* 127 41709
+ 41754 41755
= 41756 1
+ 41707 41752
+ 41709 41755
= 41759 41745
= 41755 1
+ 69 41183
* 127 1482
+ 1301 41763
= 41764 1
+ 25900 41183
+ 1487 41763
= 41767 34505
= 41763 1
* 25900 127
spec 40818 127 40819
* 1301 142
= 41772 39275
refl 41193
law 41774
subst 41773 69 25900 34764 41775
= 1 41772
spec 41091 127 41092
subst 41777 41193 41183 41778 41775
subst 41769 41193 41770 41776 41779
subst 41769 41770 41049 41771 41780
refl 41766
law 41782
subst 41768 41183 41049 41781 41783
+ 1 41763
= 41764 41785
refl 41762
law 41787
subst 41786 69 25900 34764 41788
subst 41765 41766 41712 41784 41789
* 127 25
+ 1301 493
= 41791 41792
spec 39611 5 39612
spec 41793 39400 41794
subst 41761 41762 41712 41790 41795
refl 41758
law 41797
subst 41760 41752 41712 41796 41798
+ 1 41755
= 41756 41800
= 41754 1
+ 373 40854
* 51 1482
+ 33619 41804
= 41805 1
+ 5 40854
+ 17 41804
= 41808 25
spec 56 39400 4045
refl 41807
law 41811
subst 41809 40854 39400 41810 41812
+ 1 41804
= 41805 41814
refl 41803
law 41816
subst 41815 373 5 40194 41817
subst 41806 41807 41707 41813 41818
spec 40201 39400 40207
subst 41802 41803 41707 41819 41820
refl 41753
law 41822
subst 41801 41751 41707 41821 41823
subst 41757 41758 41713 41799 41824
spec 41672 41707 41673
subst 41711 41753 41713 41825 41826
subst 41711 41713 41532 41750 41827
* 4167 814
* 39555 41367
= 41830 40281
= 41367 1
* 39555 5
* 38943 17
= 41834 1
+ 373 163
+ 33619 161
= 41837 1
+ 5 163
+ 17 161
= 41840 25
refl 41839
law 41842
subst 41841 163 39400 40135 41843
+ 1 161
= 41837 41845
refl 41836
law 41847
subst 41846 373 5 40194 41848
subst 41838 41839 41707 41844 41849
spec 40302 5 40303
subst 41835 41836 41707 41850 41851
= 41367 25924
refl 814
law 41854
subst 41853 276 39555 39774 41855
subst 41832 41833 41707 41852 41856
refl 41829
law 41858
subst 41831 814 41707 41857 41859
* 1 41367
= 41519 41861
refl 41513
law 41863
subst 41862 183 4167 41693 41864
subst 41521 41829 41708 41860 41865
subst 41521 41708 41532 41828 41866
subst 41521 41532 41523 41706 41867
subst 41521 41523 2121 41529 41868
subst 41520 41513 2121 41869 41864
* 2259 1
= 41871 41393
= 1 41516
= 41516 1
* 650 276
* 41875 2121
* 405 253
* 41877 2259
* 1 2259
= 41878 41879
spec 25907 276 25908
refl 41876
law 41882
subst 41880 41875 2121 41881 41883
= 1 41878
* 41877 1
* 405 264
= 41886 41887
spec 25937 276 25938
spec 41888 2121 41889
subst 41885 41876 41514 41890 41883
subst 41874 41876 41336 41884 41891
refl 41514
law 41893
subst 41873 41514 41336 41892 41894
refl 41337
law 41896
subst 41872 41336 41514 41895 41897
subst 41518 2121 41513 41870 41898
* 41367 1
* 406 41900
* 41519 2384
= 41901 41902
* 471 59
* 261 2938
= 41904 41905
all 41906
* 256 17
* 41908 59
* 2163 70
= 41909 41910
all 41911
all 41912
spec 1745 183 4045
spec 41913 650 41914
spec 41907 814 41915
spec 41903 41376 41916
subst 41512 41515 41337 41899 41917
refl 41397
law 41919
subst 41511 41397 41337 41918 41920
refl 41391
law 41922
subst 41510 41337 41397 41921 41923
subst 41396 41399 41382 41508 41924
+ 41388 1
= 41389 41926
refl 41387
law 41928
subst 41927 41335 41338 4045 41929
subst 41390 41391 41382 41925 41930
+ 41369 1
* 2260 41932
+ 41388 41486
= 41933 41934
* 3096 8
+ 41358 41492
= 41936 41937
all 41938
spec 74 2122 4045
spec 41939 41377 41940
spec 41935 1 41941
subst 41385 41387 41382 41931 41942
mp 41383 41384 41943
intro 41944
mp 41375 41379 41945
intro 41946
mp 41366 4045 41947
intro 41948
gen 41949
mp 41341 41357 41950
intro 41951
dne 41952
mp 41334 4045 41953
intro 41954
gen 41955
mp 41251 41325 41956
intro 41957
dne 41958
mp 41248 4045 41959
intro 41960
gen 41961
mp 248 4045 41962
intro 41963
dne 41964
intro 41965
intro 41966
intro 41967
intro 41968
gen 41969
gen 41970
gen 41971
gen 41972
mp 1775 41238 41973
intro 41974
* 1333 69
= 41976 1
* 127 83
* 127 69
* 142 41979
= 41980 1
* 127 25963
* 161 163
= 1 41983
spec 41591 70 41592
refl 1741
law 41986
subst 41984 1741 41982 41985 41987
= 41980 512
= 41979 1
* 17 163
= 1 41991
= 41991 1
= 41991 70
refl 25963
law 41995
subst 41994 70 25924 40804 41996
subst 41993 41181 41045 41202 41997
subst 41992 25963 41045 41998 41996
* 17 64
= 41561 1
* 1 69
= 41570 59
refl 42002
law 42004
subst 42003 69 25900 34764 42005
* 25924 5
spec 40798 5 40799
* 70 5
= 41582 25924
refl 42009
law 42011
subst 42010 70 25924 40804 42012
= 1 41582
spec 25976 5 40809
subst 42014 42009 42000 42015 42012
subst 42001 42009 42007 42013 42016
subst 42001 42007 42002 42008 42017
subst 42001 42002 41045 42006 42018
= 41979 493
refl 83
law 42021
subst 42020 59 64 25948 42022
subst 41990 42000 41045 42019 42023
subst 41990 41045 25963 41999 42024
refl 41978
law 42026
subst 41989 83 25963 42025 42027
subst 41981 41982 1741 41988 42028
spec 40111 59 40112
subst 41977 41978 1741 42029 42030
gen 42031
gen 42032
gen 42033
gen 42034
mp 1746 41975 42035
intro 42036
spec 588 1 4045
mp 587 42038 4045
* 183 1
* 17 509
s 42041
= 42040 42042
imp 42043 89
all 42044
imp 42045 89
s 59
* 6 42047
= 42048 1733
spec 42044 42047 4045
s 64
* 208 42051
* 1 29752
s 42053
= 42052 42054
subst 1116 5 208 4045 4888
s 6
* 6 5
s 42058
* 42057 42059
= 42060 1
+ 29752 42053
+ 29752 42062
+ 29752 42063
+ 1 42064
+ 1 42065
+ 1 42066
+ 51 42067
+ 51 42068
* 208 208
* 208 42070
s 42071
* 6 6
* 6 42073
s 42074
= 1 42075
= 42075 1
+ 42068 51
+ 1731 1732
+ 1731 42079
+ 1731 42080
+ 5 42081
+ 5 42082
+ 5 42083
+ 51 42084
+ 42085 51
= 42086 1
+ 42067 51
+ 51 42088
+ 42084 51
+ 51 42090
= 42091 583
= 42090 1
+ 51 42066
+ 1 42094
spec 40237 42066 40239
+ 42066 51
+ 1 42097
+ 42083 51
+ 5 42099
= 42100 8
= 42099 1
+ 51 42065
+ 1 42103
spec 40237 42065 40239
+ 42065 51
+ 1 42106
+ 42082 51
+ 5 42108
= 42109 8
= 42108 1
+ 51 42064
+ 1 42112
spec 40237 42064 40239
+ 42064 51
+ 1 42115
+ 42081 51
+ 5 42117
= 42118 8
= 42117 1
+ 51 42063
+ 29752 42121
+ 1731 583
+ 1731 1
+ 51 42124
= 42123 42125
+ 509 8
+ 509 1
+ 5 42128
= 42127 42129
all 42130
spec 34 29752 4045
spec 42131 51 42132
spec 42126 42063 42133
+ 42063 51
+ 29752 42135
+ 42080 51
+ 1731 42137
= 42138 42124
= 42137 1
+ 51 42062
+ 29752 42141
spec 42126 42062 42133
+ 42062 51
+ 29752 42144
+ 42079 51
+ 1731 42146
= 42147 42124
= 42146 1
+ 51 42053
+ 29752 42150
spec 42126 42053 42133
+ 42053 51
+ 29752 42153
+ 1732 51
+ 1731 42155
= 42156 42124
+ 1732 1
+ 1 1732
= 42158 42159
spec 15 42053 4045
spec 42160 51 42161
refl 42154
law 42163
subst 42157 42153 42150 42162 42164
+ 42079 1
+ 1731 42158
= 42166 42167
+ 509 5
+ 42169 1
= 42170 42127
all 42171
spec 23 29752 4045
spec 42172 42053 42173
spec 42168 51 42174
subst 42149 42154 42151 42165 42175
subst 42149 42151 42141 42152 42176
refl 42145
law 42178
subst 42148 42144 42141 42177 42179
+ 42080 1
+ 1731 42166
= 42181 42182
spec 42172 42062 42173
spec 42183 51 42184
subst 42140 42145 42142 42180 42185
subst 42140 42142 42121 42143 42186
refl 42136
law 42188
subst 42139 42135 42121 42187 42189
+ 42081 1
+ 1731 42181
= 42191 42192
spec 42172 42063 42173
spec 42193 51 42194
subst 42120 42136 42122 42190 42195
subst 42120 42122 42112 42134 42196
refl 42116
law 42198
subst 42119 42115 42112 42197 42199
+ 42082 1
+ 5 42191
= 42201 42202
spec 22 42064 38744
spec 42203 51 42204
subst 42111 42116 42113 42200 42205
subst 42111 42113 42103 42114 42206
refl 42107
law 42208
subst 42110 42106 42103 42207 42209
+ 42083 1
+ 5 42201
= 42211 42212
spec 22 42065 38744
spec 42213 51 42214
subst 42102 42107 42104 42210 42215
subst 42102 42104 42094 42105 42216
refl 42098
law 42218
subst 42101 42097 42094 42217 42219
+ 42084 1
+ 5 42211
= 42221 42222
spec 22 42066 38744
spec 42223 51 42224
subst 42093 42098 42095 42220 42225
subst 42093 42095 42068 42096 42226
refl 42089
law 42228
subst 42092 42088 42068 42227 42229
+ 42085 1
+ 51 42221
= 42231 42232
spec 40742 42067 40743
spec 42233 51 42234
subst 42087 42089 42069 42230 42235
s 42068
= 1 42086
+ 42068 0
s 42239
+ 42085 0
s 42241
= 42242 208
add0 42068
law 42244
refl 42240
law 42246
subst 42243 42239 42068 42245 42247
addS 42068 0
law 42249
subst 42087 42240 42237 42248 42250
refl 42078
law 42252
subst 42238 42078 42237 42251 42253
= 42075 208
= 42074 1
+ 1 29752
+ 1 42257
+ 51 42258
* 583 42259
+ 5 1731
+ 5 42261
+ 51 42262
* 34534 42263
= 42264 1
+ 1 42063
+ 42259 42266
+ 5 42080
+ 42263 42268
= 42269 1
+ 42258 42266
+ 51 42271
+ 42262 42268
+ 51 42273
= 42274 583
= 42273 1
+ 42257 42266
+ 1 42277
+ 42261 42268
+ 5 42279
= 42280 8
= 42279 1
+ 29752 42266
+ 1 42283
+ 1731 42268
+ 5 42285
= 42286 8
+ 1731 8
+ 5 42124
= 42288 42289
spec 42131 1 42132
spec 42290 42063 42291
refl 42284
law 42293
subst 42287 42283 42065 42292 42294
+ 42261 1
= 42296 42289
spec 22 29752 38744
spec 42297 42266 42298
subst 42282 42284 42066 42295 42299
refl 42278
law 42301
subst 42281 42277 42066 42300 42302
+ 42262 1
+ 5 42296
= 42304 42305
spec 22 42257 38744
spec 42306 42266 42307
subst 42276 42278 42067 42303 42308
refl 42272
law 42310
subst 42275 42271 42067 42309 42311
+ 42263 1
+ 51 42304
= 42313 42314
spec 40742 42258 40743
spec 42315 42266 42316
subst 42270 42272 42068 42312 42317
* 51 42259
* 1 42259
+ 42319 42320
* 51 42263
* 5 42263
+ 42322 42323
= 42324 1
+ 42259 42320
+ 42263 42323
= 42327 42313
= 42323 1
* 1 42258
+ 52 42330
* 5 42262
+ 38795 42332
= 42333 1
+ 1 42330
+ 5 42332
= 42336 8
= 42332 1
* 1 42257
+ 29752 42339
* 5 42261
+ 1731 42341
= 42342 42124
* 5 8
+ 1731 59
= 42344 42345
spec 73 1 38848
spec 42346 29752 42347
refl 42340
law 42349
subst 42343 42339 42062 42348 42350
spec 42346 42257 42347
subst 42338 42340 42063 42351 42352
refl 42335
law 42354
subst 42337 42330 42063 42353 42355
+ 1 42332
= 42333 42357
refl 42331
law 42359
subst 42358 52 1 38856 42360
subst 42334 42335 42266 42356 42361
spec 38863 42258 38864
subst 42329 42331 42266 42362 42363
refl 42326
law 42365
subst 42328 42320 42266 42364 42366
+ 1 42323
= 42324 42368
= 42322 1
* 51 42258
+ 34967 42371
* 51 42262
+ 34967 42373
= 42374 1
+ 51 42371
+ 51 42373
= 42377 583
= 42373 1
* 51 42257
+ 55 42380
* 51 42261
+ 373 42382
= 42383 1
+ 1 42380
+ 5 42382
= 42386 8
= 42382 1
* 51 29752
+ 55 42389
* 51 1731
+ 373 42391
= 42392 1
+ 1 42389
+ 5 42391
= 42395 8
spec 56 29752 4045
refl 42394
law 42398
subst 42396 42389 29752 42397 42399
+ 1 42391
= 42392 42401
refl 42390
law 42403
subst 42402 55 1 39332 42404
subst 42393 42394 42257 42400 42405
spec 40205 1 40206
spec 40204 29752 42407
subst 42388 42390 42257 42406 42408
refl 42385
law 42410
subst 42387 42380 42257 42409 42411
+ 1 42382
= 42383 42413
refl 42381
law 42415
subst 42414 55 1 39332 42416
subst 42384 42385 42258 42412 42417
spec 40204 42257 42407
subst 42379 42381 42258 42418 42419
refl 42376
law 42421
subst 42378 42371 42258 42420 42422
+ 1 42373
= 42374 42424
refl 42372
law 42426
subst 42425 34967 51 35058 42427
subst 42375 42376 42259 42423 42428
spec 40872 42258 40873
subst 42370 42372 42259 42429 42430
refl 42321
law 42432
subst 42369 42319 42259 42431 42433
subst 42325 42326 42267 42367 42434
spec 34557 1 34558
spec 34556 42259 42436
subst 42265 42321 42267 42435 42437
subst 42265 42267 42068 42318 42438
* 583 42070
* 34534 42073
= 42441 34554
= 42073 1
* 583 583
* 34534 34534
= 42445 1
+ 583 42257
spec 40741 42257 41292
* 1 583
+ 40870 42449
* 51 34534
* 5 34534
+ 42451 42452
= 42453 1
+ 583 42449
+ 34534 42452
= 42456 40740
= 42452 1
+ 52 29752
+ 38795 1731
+ 1 1731
= 42460 42461
refl 42459
law 42463
subst 42462 52 1 38856 42464
spec 38863 1 38864
subst 42458 42459 42257 42465 42466
refl 42455
law 42468
subst 42457 42449 42257 42467 42469
+ 1 42452
= 42453 42471
= 42451 1
+ 34967 373
= 42474 1
+ 51 55
+ 51 373
= 42477 583
refl 42476
law 42479
subst 42478 55 1 39332 42480
+ 1 373
= 42474 42482
refl 40871
law 42484
subst 42483 34967 51 35058 42485
subst 42475 42476 583 42481 42486
spec 40872 1 40873
subst 42473 40871 583 42487 42488
refl 42450
law 42490
subst 42472 40870 583 42489 42491
subst 42454 42455 42447 42470 42492
spec 34556 583 42436
subst 42446 42450 42447 42493 42494
subst 42446 42447 42259 42448 42495
* 583 208
* 34534 6
= 42498 34554
refl 42497
law 42500
subst 42499 208 583 41314 42501
* 1 6
= 42073 42503
refl 42070
law 42505
subst 42504 208 583 41314 42506
subst 42443 42497 42444 42502 42507
subst 42443 42444 42259 42496 42508
refl 42440
law 42510
subst 42442 42070 42259 42509 42511
* 1 42073
= 42074 42513
refl 42071
law 42515
subst 42514 208 583 41314 42516
subst 42256 42440 42260 42512 42517
subst 42256 42260 42068 42439 42518
refl 42072
law 42520
subst 42255 42071 42068 42519 42521
subst 42077 42237 42078 42254 42522
subst 42077 42078 42069 42236 42523
subst 42076 42072 42069 42524 42521
+ 51 583
+ 51 42257
* 42526 42527
+ 51 34534
+ 51 42261
* 42529 42530
= 42531 1
+ 1 42266
+ 51 42533
+ 42527 42534
+ 5 42268
+ 51 42536
+ 42530 42537
= 42538 1
+ 42257 42534
+ 51 42540
+ 42261 42537
+ 51 42542
= 42543 583
= 42542 1
+ 29752 42534
+ 1 42546
+ 1731 42537
+ 5 42548
= 42549 8
= 42548 1
+ 29752 42533
+ 51 42552
+ 1731 42536
+ 51 42554
= 42555 583
= 42554 1
spec 42290 42266 42291
subst 42557 42284 42066 42295 42558
refl 42553
law 42560
subst 42556 42552 42066 42559 42561
spec 42126 42533 42133
subst 42551 42553 42094 42562 42563
refl 42547
law 42565
subst 42550 42546 42094 42564 42566
spec 42297 42534 42298
subst 42545 42547 42095 42567 42568
subst 42545 42095 42068 42096 42569
refl 42541
law 42571
subst 42544 42540 42068 42570 42572
+ 42530 1
+ 51 42296
= 42574 42575
spec 40742 42257 40743
spec 42576 42534 42577
subst 42539 42541 42069 42573 42578
* 51 42527
* 583 42527
+ 42580 42581
* 51 42530
* 34534 42530
+ 42583 42584
= 42585 1
+ 42527 42581
+ 42530 42584
= 42588 42574
= 42584 1
+ 1 42062
+ 42527 42591
+ 5 42079
+ 42530 42593
= 42594 1
+ 42257 42591
+ 51 42596
+ 42261 42593
+ 51 42598
= 42599 583
= 42598 1
+ 29752 42591
+ 1 42602
+ 1731 42593
+ 5 42604
= 42605 8
spec 42290 42062 42291
refl 42603
law 42608
subst 42606 42602 42266 42607 42609
spec 42297 42591 42298
subst 42601 42603 42533 42610 42611
refl 42597
law 42613
subst 42600 42596 42533 42612 42614
spec 42576 42591 42577
subst 42595 42597 42534 42615 42616
* 1 42527
+ 42580 42618
* 5 42530
+ 42583 42620
= 42621 1
+ 42527 42618
+ 42530 42620
= 42624 42574
= 42620 1
+ 52 42339
+ 38795 42341
= 42628 1
+ 1 42339
+ 5 42341
= 42631 8
refl 42630
law 42633
subst 42632 42339 42062 42348 42634
+ 1 42341
= 42628 42636
refl 42627
law 42638
subst 42637 52 1 38856 42639
subst 42629 42630 42591 42635 42640
spec 38863 42257 38864
subst 42626 42627 42591 42641 42642
refl 42623
law 42644
subst 42625 42618 42591 42643 42645
+ 1 42620
= 42621 42647
= 42583 1
+ 34967 42380
+ 34967 42382
= 42651 1
+ 51 42380
+ 51 42382
= 42654 583
refl 42653
law 42656
subst 42655 42380 42257 42409 42657
= 42651 42413
refl 42650
law 42660
subst 42659 34967 51 35058 42661
subst 42652 42653 42527 42658 42662
spec 40872 42257 40873
subst 42649 42650 42527 42663 42664
refl 42619
law 42666
subst 42648 42580 42527 42665 42667
subst 42622 42623 42592 42646 42668
spec 34556 42527 42436
subst 42590 42619 42592 42669 42670
subst 42590 42592 42534 42617 42671
refl 42587
law 42673
subst 42589 42581 42534 42672 42674
+ 1 42584
= 42585 42676
refl 42582
law 42678
subst 42677 42580 42527 42665 42679
subst 42586 42587 42535 42675 42680
* 42529 1
+ 55 34554
= 42682 42683
spec 34557 583 34558
spec 42684 42527 42685
subst 42532 42582 42535 42681 42686
subst 42532 42535 42069 42579 42687
* 208 1
s 42689
* 42526 42690
* 42529 42059
= 42692 42682
= 42059 1
+ 42257 51
+ 42261 51
= 42696 1
+ 51 29752
+ 1 42698
spec 40237 29752 40239
+ 29752 51
+ 1 42701
+ 1731 51
+ 5 42703
= 42704 8
= 42124 42461
spec 15 29752 4045
spec 42706 51 42707
refl 42702
law 42709
subst 42705 42701 42698 42708 42710
spec 42297 51 42298
subst 42697 42702 42699 42711 42712
subst 42697 42699 42527 42700 42713
s 42257
= 1 42696
+ 42257 0
s 42717
+ 42261 0
s 42719
= 42720 208
add0 42257
law 42722
refl 42718
law 42724
subst 42721 42717 42257 42723 42725
addS 42257 0
law 42727
subst 42697 42718 42715 42726 42728
refl 42695
law 42730
subst 42716 42695 42715 42729 42731
= 42059 208
= 42058 1
* 583 1
* 34534 5
= 42736 1
+ 55 29752
+ 373 1731
= 42739 42461
refl 42738
law 42741
subst 42740 55 1 39332 42742
spec 34556 1 42436
subst 42737 42738 42257 42743 42744
= 42058 64
refl 42689
law 42747
subst 42746 208 583 41314 42748
subst 42734 42735 42257 42745 42749
refl 42690
law 42751
subst 42733 42689 42257 42750 42752
subst 42694 42715 42695 42732 42753
subst 42694 42695 42527 42714 42754
refl 42691
law 42756
subst 42693 42690 42527 42755 42757
* 1 42059
= 42060 42759
s 208
= 42057 1
+ 583 51
+ 34534 51
= 42764 1
+ 51 35075
+ 51 34565
= 42767 583
refl 42766
law 42769
subst 42768 35075 583 41297 42770
spec 40741 51 41292
subst 42765 42766 42526 42771 42772
s 583
= 1 42764
+ 583 0
s 42776
+ 34534 0
s 42778
= 42779 208
add0 583
law 42781
refl 42777
law 42783
subst 42780 42776 583 42782 42784
addS 583 0
law 42786
subst 42765 42777 42774 42785 42787
refl 42763
law 42789
subst 42775 42763 42774 42788 42790
= 42057 208
refl 42761
law 42793
subst 42792 208 583 41314 42794
subst 42762 42774 42763 42791 42795
subst 42762 42763 42526 42773 42796
* 42761 42690
refl 42798
law 42799
subst 42760 42761 42526 42797 42800
subst 42061 42691 42528 42758 42801
subst 42061 42528 42069 42688 42802
subst 42061 42069 42072 42525 42803
subst 42055 208 5 42056 42804
mp 42049 42050 42805
intro 42806
mp 42046 4045 42807
intro 42808
gen 42809
mp 211 42039 42810
intro 42811
dne 42812
intro 42813
gen 42814
mp 1739 42037 42815
intro 42816
imp 331 89
all 42818
+ 1820 5
= 42820 17
imp 42821 89
all 42822
imp 42823 89
imp 42824 89
imp 355 42825
imp 42826 89
imp 42827 89
all 42828
imp 42829 89
* 208 5
spec 1073 42831 4045
spec 42830 17 42832
imp 32838 89
spec 32837 1 4045
= 42820 255
imp 42836 89
all 42837
imp 42838 89
imp 42839 89
imp 355 42840
imp 42841 89
imp 42842 363
* 1755 1
+ 42844 5
= 42845 650
imp 42846 89
all 42847
imp 42848 89
imp 42849 89
imp 2566 42850
imp 42851 89
imp 42852 2575
all 42853
= 324 405
imp 42855 89
all 42856
imp 42857 89
imp 42858 89
imp 313 42859
imp 42860 89
imp 42861 32848
all 42862
all 42863
spec 1723 127 4045
spec 42864 17 42865
spec 42854 5 42866
spec 42843 1 42867
mp 331 42868 4045
mp 322 42835 42869
intro 42870
mp 42834 4045 42871
intro 42872
gen 42873
mp 42819 42833 42874
intro 42875
dne 42876
gen 42877
gen 42878
gen 42879
mp 1730 42817 42880
intro 42881
mp 313 4045 4045
intro 42883
intro 42884
mp 330 4045 42885
intro 42886
dne 42887
mp 313 4045 42888
mp 328 4045 4045
intro 42890
intro 42891
mp 330 4045 42892
intro 42893
dne 42894
spec 346 1 4045
+ 38224 17
= 42897 42
= 1820 343
spec 66 309 4045
spec 42899 1 42900
refl 324
law 42902
subst 42898 323 314 42901 42903
= 1 42897
subst 42905 324 142 4045 42903
subst 22756 324 315 42904 42906
mp 316 42896 42907
intro 42908
mp 348 4045 42909
intro 42910
gen 42911
mp 327 42895 42912
intro 42913
dne 42914
mp 319 42889 42915
intro 42916
intro 42917
gen 42918
gen 42919
gen 42920
gen 42921
mp 1724 42882 42922
intro 42923
= 8 276
imp 42925 89
all 42926
imp 42927 89
imp 42928 753
imp 587 42929
all 42930
imp 42931 1709
imp 42932 89
imp 42933 89
imp 587 42934
imp 42935 89
imp 42936 89
all 42937
imp 42938 89
imp 1717 42939
all 42940
imp 1045 753
imp 587 42942
all 42943
imp 42944 215
imp 42945 89
imp 42946 89
imp 587 42947
imp 42948 89
imp 42949 89
all 42950
imp 42951 89
ind 1717
= 59 183
imp 42954 89
all 42955
imp 42956 89
imp 1045 42957
imp 587 42958
all 42959
imp 117 89
imp 42960 42961
imp 42962 89
imp 42963 89
imp 1061 42964
imp 42965 89
spec 42950 208 4045
mp 1061 4045 41253
= 583 0
imp 42969 89
all 42970
imp 42971 89
spec 196 0 4045
spec 8195 1 8196
spec 8194 0 42974
mp 587 42975 4045
mp 1045 42976 4045
mp 42972 42973 42977
intro 42978
dne 42979
intro 42980
intro 42981
gen 42982
mp 42960 4045 42983
mp 117 42984 21310
intro 42985
mp 42963 42968 42986
intro 42987
mp 42966 42967 42988
intro 42989
mp 42952 42953 42990
= 8 253
imp 42992 89
all 42993
imp 42994 89
imp 42995 753
imp 587 42996
all 42997
imp 1886 89
imp 42998 42999
imp 43000 89
imp 43001 89
imp 587 43002
imp 43003 89
imp 43004 89
all 43005
imp 43006 89
* 5 183
= 583 43008
imp 43009 89
all 43010
imp 43011 89
* 17 276
= 59 43013
imp 43014 89
all 43015
imp 43016 89
imp 42928 43017
imp 587 43018
all 43019
= 128 43008
imp 43021 89
all 43022
imp 43023 89
imp 43024 89
imp 43020 43025
imp 43026 89
imp 43027 89
imp 43012 43028
imp 43029 89
spec 43005 42503 4045
spec 1700 1 4045
spec 1699 6 43032
mp 587 43033 4045
spec 1061 5 4045
mp 8186 43034 43035
mp 43012 4045 43036
imp 1979 89
= 70 127
imp 43039 89
all 43040
imp 43041 89
= 70 163
imp 43043 89
all 43044
imp 43045 89
imp 43042 43046
spec 1528 1 4045
spec 1527 5 43048
spec 43047 183 43049
imp 1750 1145
imp 587 43051
spec 43052 1 4045
mp 587 43053 4045
spec 1139 17 33961
spec 224 183 33959
mp 42928 43056 4045
mp 43038 43057 4045
mp 293 43055 43058
mp 1705 43054 43059
mp 753 43050 43060
mp 43017 4045 43061
intro 43062
= 64 43008
spec 43015 5 4045
= 25924 43013
subst 755 1 183 4045 13034
* 1 276
= 281 43068
spec 66 183 4045
spec 43069 5 43070
subst 43066 183 1 43067 43071
mp 43064 43065 43072
intro 43073
mp 43017 4045 43074
intro 43075
mp 43038 43063 43076
intro 43077
dne 43078
intro 43079
intro 43080
gen 43081
mp 43020 4045 43082
= 8 43008
imp 43084 89
all 43085
imp 43086 89
spec 37482 1 37483
spec 38285 42503 43088
mp 136 43089 4045
spec 769 1 4045
spec 768 6 43091
mp 8186 43092 43035
mp 43087 43090 43093
mp 43024 43083 43094
intro 43095
mp 43027 43037 43096
intro 43097
mp 43030 43031 43098
intro 43099
intro 43100
mp 136 4045 4045
intro 43102
intro 43103
mp 1710 4045 43104
intro 43105
dne 43106
mp 136 43101 43107
intro 43108
mp 1708 4045 4045
intro 43110
intro 43111
mp 1710 4045 43112
intro 43113
dne 43114
mp 1708 43109 43115
intro 43116
mp 1711 4045 4045
intro 43118
intro 43119
mp 1713 4045 43120
intro 43121
dne 43122
mp 1711 43117 43123
intro 43124
mp 1713 4045 37634
intro 43126
dne 43127
mp 587 43125 43128
intro 43129
mp 1714 43130 4045
mp 43007 4045 43131
intro 43132
gen 43133
mp 1716 4045 43134
intro 43135
dne 43136
intro 43137
gen 43138
mp 42941 42991 43139
gen 43140
mp 1719 42924 43141
intro 43142
+ 34967 1
= 43144 69
imp 43145 89
all 43146
imp 43147 89
= 583 34967
imp 43149 89
all 43150
imp 43151 89
= 43144 5
imp 43153 89
all 43154
imp 43155 89
imp 43156 587
imp 43152 43157
spec 8195 34967 8196
spec 43158 59 43159
= 51 34967
= 51 1
imp 43162 587
spec 125 51 4045
spec 43163 34967 43164
= 1 34967
refl 34967
law 43167
subst 43166 34967 51 35058 43168
mp 43161 43165 43169
mp 43152 43160 43170
= 43144 163
imp 43172 89
all 43173
imp 43174 89
imp 587 43175
imp 1098 43176
= 38350 510
imp 43178 89
all 43179
imp 43180 89
imp 123 43181
imp 1392 43182
all 43183
spec 38365 5 38366
spec 43184 51 43185
spec 43177 1 43186
mp 1121 43187 4045
mp 587 43188 4045
mp 43148 43171 43189
intro 43190
intro 43191
gen 43192
gen 43193
mp 1701 43143 43194
intro 43195
mp 1682 4045 4045
intro 43197
intro 43198
mp 1684 4045 43199
intro 43200
dne 43201
spec 1681 1 43202
mp 753 43203 4045
mp 754 43204 4045
subst 755 1 5 43205 13034
intro 43206
mp 781 4045 43207
subst 1116 5 1 4045 4888
spec 92 1 4045
subst 505 1 5 43209 43210
intro 43211
mp 1686 43208 43212
intro 43213
intro 43214
intro 43215
gen 43216
gen 43217
mp 1693 43196 43218
intro 43219
imp 609 1618
all 43221
imp 43222 89
imp 605 43223
imp 43224 89
imp 43225 89
imp 387 43226
imp 43227 89
imp 43228 89
all 43229
imp 43230 89
imp 43231 89
all 43232
imp 43233 89
imp 3376 1655
imp 43235 89
imp 43236 89
all 43237
imp 43238 89
imp 43239 89
all 43240
imp 43241 89
imp 1183 43242
imp 43242 1183
imp 43244 89
imp 43243 43245
imp 43246 89
imp 43234 43247
all 43248
imp 1670 43249
all 43250
imp 2575 22440
imp 43252 89
imp 43253 89
imp 4493 43254
imp 43255 89
imp 43256 89
all 43257
imp 43258 89
imp 43259 89
all 43260
imp 43261 89
imp 505 43262
imp 43262 505
imp 43264 89
imp 43263 43265
imp 43266 89
imp 31909 43267
all 43268
ind 1670
spec 762 5 4045
mp 1685 43271 4045
= 70 51
imp 43273 89
all 43274
imp 43275 89
spec 789 5 4045
subst 1183 1 51 31972 4045
mp 43276 43277 43278
mp 2396 43272 43279
intro 43280
dne 43281
intro 43282
mp 43263 4045 43283
mp 22438 4045 4045
intro 43285
intro 43286
mp 43252 4045 43287
intro 43288
dne 43289
mp 22438 36442 43290
intro 43291
mp 2575 4045 4045
intro 43293
intro 43294
mp 43252 4045 43295
intro 43296
dne 43297
mp 2575 43292 43298
intro 43299
mp 43253 4045 4045
intro 43301
intro 43302
mp 43255 4045 43303
intro 43304
dne 43305
mp 43253 43300 43306
intro 43307
mp 4493 4045 4045
intro 43309
intro 43310
mp 43255 4045 43311
intro 43312
dne 43313
mp 4493 43308 43314
intro 43315
mp 43256 43316 4045
mp 89 4045 43317
intro 43318
gen 43319
mp 43258 4045 43320
intro 43321
dne 43322
mp 89 4045 43323
intro 43324
gen 43325
mp 43261 4045 43326
intro 43327
dne 43328
intro 43329
dne 43330
intro 43331
mp 43264 43284 43332
intro 43333
intro 43334
gen 43335
mp 43269 43270 43336
imp 670 9922
all 43338
imp 43339 89
imp 666 43340
imp 43341 89
imp 43342 89
imp 387 43343
imp 43344 89
imp 43345 89
all 43346
imp 43347 89
imp 43348 89
all 43349
imp 43350 89
imp 34930 729
imp 43352 89
imp 43353 89
imp 43351 43354
imp 43355 89
imp 43356 89
all 43357
imp 43358 89
imp 43359 89
all 43360
imp 2217 698
all 43362
imp 43363 89
imp 32820 43364
imp 43365 89
imp 43366 89
imp 387 43367
imp 43368 89
imp 43369 89
all 43370
imp 43371 89
imp 43372 89
all 43373
imp 43374 89
imp 8492 2738
all 43376
imp 43377 89
imp 14844 43378
imp 43379 89
imp 43380 89
imp 387 43381
imp 43382 89
imp 43383 89
all 43384
imp 43385 89
imp 43386 89
all 43387
imp 43388 89
imp 37119 729
imp 43390 89
imp 43391 89
imp 43389 43392
imp 43393 89
imp 43394 89
all 43395
imp 43396 89
imp 43397 89
all 43398
imp 43399 89
imp 43375 43400
imp 609 9922
all 43402
imp 43403 89
imp 605 43404
imp 43405 89
imp 43406 89
imp 387 43407
imp 43408 89
imp 43409 89
all 43410
imp 43411 89
imp 43412 89
all 43413
imp 43414 89
imp 670 3826
all 43416
imp 43417 89
imp 666 43418
imp 43419 89
imp 43420 89
imp 387 43421
imp 43422 89
imp 43423 89
all 43424
imp 43425 89
imp 43426 89
all 43427
imp 43428 89
imp 486 729
imp 43430 89
imp 43431 89
imp 43429 43432
imp 43433 89
imp 43434 89
all 43435
imp 43436 89
imp 43437 89
all 43438
imp 43439 89
imp 43415 43440
all 43441
= 489 617
imp 43443 89
all 43444
imp 43445 89
imp 43446 89
imp 615 43447
imp 43448 89
imp 43449 440
imp 43450 89
imp 43451 89
imp 351 43452
imp 43453 89
imp 43454 89
all 43455
imp 43456 89
imp 43457 89
all 43458
imp 43459 89
imp 609 43460
all 43461
imp 43462 89
imp 605 43463
imp 43464 89
imp 43465 89
imp 387 43466
imp 43467 89
imp 43468 89
all 43469
imp 43470 89
imp 43471 89
all 43472
imp 43473 89
= 935 680
imp 43475 89
all 43476
imp 43477 89
imp 43478 89
imp 677 43479
imp 43480 89
imp 43481 440
imp 43482 89
imp 43483 89
imp 351 43484
imp 43485 89
imp 43486 89
all 43487
imp 43488 89
imp 43489 89
all 43490
imp 43491 89
imp 670 43492
all 43493
imp 43494 89
imp 666 43495
imp 43496 89
imp 43497 89
imp 387 43498
imp 43499 89
imp 43500 89
all 43501
imp 43502 89
imp 43503 89
all 43504
imp 43505 89
imp 33155 729
imp 43507 89
imp 43508 89
imp 43506 43509
imp 43510 89
imp 43511 89
all 43512
imp 43513 89
imp 43514 89
all 43515
imp 43516 89
imp 43474 43517
all 43518
all 43519
spec 744 142 4045
spec 43520 127 43521
spec 43442 5 43522
spec 43401 1 43523
mp 43234 43524 4045
= 512 17
imp 43526 89
all 43527
imp 43528 89
imp 1926 2935
imp 43530 89
imp 43531 89
imp 21359 43532
imp 43533 89
imp 43534 89
all 43535
imp 43536 89
imp 43537 89
all 43538
imp 43539 89
imp 43529 43540
imp 43540 43529
imp 43542 89
imp 43541 43543
imp 43544 89
imp 1958 7911
imp 43546 89
imp 43547 89
imp 21073 43548
imp 43549 89
imp 43550 89
all 43551
imp 43552 89
imp 43553 89
all 43554
imp 43555 89
imp 2869 43556
imp 43556 2869
imp 43558 89
imp 43557 43559
imp 43560 89
= 1208 17
imp 43562 89
all 43563
imp 43564 89
imp 43565 89
= 3426 256
imp 43567 89
all 43568
imp 43569 89
imp 37119 2935
imp 43571 89
imp 43572 89
imp 43570 43573
imp 43574 89
imp 43575 89
all 43576
imp 43577 89
spec 43554 127 4045
= 254 253
imp 43580 89
all 43581
imp 43582 89
imp 34930 1652
imp 43584 89
imp 43585 89
imp 43583 43586
imp 43587 89
spec 43576 1 4045
spec 107 276 4045
mp 43583 4045 43590
mp 34930 4045 4045
= 1208 69
imp 43593 89
all 43594
imp 43595 89
imp 43566 1651
imp 43596 43597
imp 43597 43596
imp 43599 89
imp 43598 43600
= 372 255
imp 43602 89
all 43603
imp 43604 89
imp 754 8162
imp 1467 43606
all 43607
imp 43608 89
imp 43605 43609
imp 43610 89
= 2372 163
imp 43612 89
all 43613
imp 43614 89
= 2372 127
imp 43616 89
all 43617
imp 43618 89
imp 43619 89
imp 43620 2933
imp 43615 43621
imp 43621 43615
imp 43623 89
imp 43622 43624
imp 43625 89
imp 15566 43626
= 372 405
imp 43628 89
all 43629
imp 43630 89
imp 754 33643
imp 40436 43632
all 43633
imp 43634 89
imp 43631 43635
imp 43636 89
= 2384 69
imp 43638 89
all 43639
imp 43640 89
imp 28719 7910
imp 43641 43642
imp 43642 43641
imp 43644 89
imp 43643 43645
imp 43646 89
imp 43637 43647
all 43648
spec 1577 142 4045
spec 43649 5 43650
spec 43627 1 43651
mp 43611 43652 4045
mp 43598 4045 4045
intro 43654
intro 43655
mp 43601 43653 43656
intro 43657
dne 43658
subst 2933 17 59 4045 4045
mp 43596 43659 43660
mp 43566 43661 4045
mp 1651 43592 43662
intro 43663
mp 43585 43591 43664
intro 43665
mp 43588 43589 43666
intro 43667
mp 43578 43579 43668
intro 43669
mp 43556 4045 43670
intro 43671
imp 1911 43548
imp 43673 89
imp 43674 89
all 43675
imp 43676 89
imp 43677 89
all 43678
imp 43679 89
imp 43565 43680
imp 43680 43565
imp 43682 89
imp 43681 43683
imp 8488 43378
imp 43685 89
imp 43686 89
imp 387 43687
imp 43688 89
imp 43689 89
all 43690
imp 43691 89
imp 43692 89
all 43693
imp 43694 89
imp 3418 7948
imp 43696 89
imp 43697 89
imp 9065 43698
imp 43699 89
imp 43700 89
all 43701
imp 43702 89
imp 43703 89
all 43704
imp 43705 89
imp 2933 43706
imp 43706 2933
imp 43708 89
imp 43707 43709
imp 43710 89
imp 43695 43711
spec 43712 5 4045
mp 43351 43713 4045
mp 43681 4045 4045
intro 43715
intro 43716
mp 43684 43714 43717
intro 43718
dne 43719
mp 43565 43720 4045
imp 12876 43698
imp 43722 89
imp 43723 89
all 43724
imp 43725 89
imp 43726 89
all 43727
imp 43728 89
imp 2684 23804
imp 43730 89
imp 43731 89
imp 12892 43732
imp 43733 89
imp 43734 89
all 43735
imp 43736 89
imp 43737 89
all 43738
imp 43739 89
= 388 3663
imp 43741 89
all 43742
imp 43743 89
imp 1607 7948
imp 43745 89
imp 43746 89
imp 43744 43747
imp 43748 89
imp 43749 89
all 43750
imp 43751 89
spec 43738 5 4045
spec 43750 1 4045
= 21113 651
imp 43755 89
all 43756
imp 43757 89
imp 21148 3361
imp 2013 43759
spec 21370 255 21371
spec 43760 256 43761
mp 1911 43762 4045
spec 117 255 4045
mp 43758 43763 43764
mp 21073 4045 43765
mp 1958 4045 4045
mp 7910 43767 4045
intro 43768
mp 43547 43766 43769
intro 43770
mp 43550 43754 43771
intro 43772
mp 43752 43753 43773
intro 43774
intro 43775
mp 7910 4045 4045
intro 43777
intro 43778
mp 43546 4045 43779
intro 43780
dne 43781
mp 7910 43776 43782
intro 43783
intro 43767
intro 43785
mp 43546 4045 43786
intro 43787
dne 43788
mp 1958 43784 43789
intro 43790
mp 43547 4045 4045
intro 43792
intro 43793
mp 43673 4045 43794
intro 43795
dne 43796
mp 43547 43791 43797
intro 43798
mp 1911 4045 4045
intro 43800
intro 43801
mp 43673 4045 43802
intro 43803
dne 43804
mp 1911 43799 43805
intro 43806
mp 43674 43807 4045
mp 43740 4045 43808
intro 43809
gen 43810
mp 43676 4045 43811
intro 43812
dne 43813
mp 43729 4045 43814
intro 43815
gen 43816
mp 43679 43721 43817
intro 43818
dne 43819
mp 43556 4045 43820
intro 43821
mp 43566 43672 43822
intro 43823
dne 43824
intro 43825
mp 43557 4045 43826
= 2372 142
imp 43828 89
all 43829
imp 43830 89
= 2384 255
imp 43832 89
all 43833
imp 43834 89
subst 8162 142 1301 4045 23763
= 2384 142
imp 43837 89
all 43838
imp 43839 89
imp 43840 89
= 2384 127
imp 43842 89
all 43843
imp 43844 89
imp 43841 43845
= 2384 1333
imp 43847 89
all 43848
imp 43849 89
imp 43850 43846
imp 43846 43850
imp 43852 89
imp 43851 43853
= 372 412
imp 43855 89
all 43856
imp 43857 89
= 59 477
imp 43859 89
all 43860
imp 43861 89
imp 754 17666
imp 43862 43863
all 43864
imp 43865 89
imp 43858 43866
imp 43867 89
= 2938 1206
imp 43869 89
all 43870
imp 43871 89
= 2938 255
imp 43873 89
all 43874
imp 43875 89
imp 43876 89
imp 43877 7947
imp 43872 43878
imp 43878 43872
imp 43880 89
imp 43879 43881
imp 43882 89
imp 43868 43883
= 372 477
imp 43885 89
all 43886
imp 43887 89
= 59 671
imp 43889 89
all 43890
imp 43891 89
imp 754 8085
imp 43892 43893
all 43894
imp 43895 89
imp 43888 43896
imp 43897 89
= 8799 69
imp 43899 89
all 43900
imp 43901 89
= 8799 17
imp 43903 89
all 43904
imp 43905 89
imp 43906 89
imp 43907 23802
imp 43902 43908
imp 43908 43902
imp 43910 89
imp 43909 43911
imp 43912 89
imp 43898 43913
all 43914
spec 1577 650 4045
spec 43915 127 43916
spec 43884 17 43917
mp 43637 43918 4045
mp 43852 4045 4045
intro 43920
intro 43921
mp 43854 43919 43922
intro 43923
dne 43924
imp 3658 43732
imp 43926 89
imp 43927 89
all 43928
imp 43929 89
imp 43930 89
all 43931
imp 43932 89
imp 43840 43933
imp 43933 43840
imp 43935 89
imp 43934 43936
= 3717 3783
imp 43938 89
all 43939
imp 43940 89
+ 3788 650
= 17 43942
imp 43943 89
all 43944
imp 43945 89
imp 43946 89
imp 43941 43947
imp 43948 89
imp 43949 3829
imp 43950 89
imp 43951 89
imp 387 43952
imp 43953 89
imp 43954 89
all 43955
imp 43956 89
imp 43957 89
all 43958
imp 43959 89
imp 3174 23891
imp 43961 89
imp 43962 89
imp 2562 43963
imp 43964 89
imp 43965 89
all 43966
imp 43967 89
imp 43968 89
all 43969
imp 43970 89
imp 7947 43971
imp 43971 7947
imp 43973 89
imp 43972 43974
imp 43975 89
imp 6775 43976
spec 43977 127 4045
mp 43960 43978 4045
mp 43935 4045 4045
intro 43980
intro 43981
mp 43937 43979 43982
intro 43983
dne 43984
imp 2013 43747
imp 43986 89
imp 43987 89
all 43988
imp 43989 89
spec 43931 5 4045
spec 43988 1 4045
mp 1911 4045 37955
mp 43547 43993 43769
intro 43994
mp 43674 43992 43995
intro 43996
mp 43990 43991 43997
intro 43998
mp 43933 43985 43999
mp 43840 4045 44000
intro 44001
dne 44002
intro 44003
mp 43846 43925 44004
subst 7947 1301 142 43836 44005
mp 43835 4045 44006
intro 44007
= 7 40595
imp 44009 89
all 44010
imp 44011 89
* 1 40595
+ 44013 5
= 477 44014
imp 44015 89
all 44016
imp 44017 89
imp 44018 89
imp 44012 44019
imp 44020 89
= 388 40595
imp 44022 89
all 44023
imp 44024 89
+ 44013 127
= 477 44026
imp 44027 89
all 44028
imp 44029 89
imp 44030 89
imp 44025 44031
imp 44032 89
= 254 40627
imp 44034 89
all 44035
imp 44036 89
* 1 40627
+ 44038 142
= 671 44039
imp 44040 89
all 44041
imp 44042 89
imp 44043 89
imp 44037 44044
imp 44045 89
= 7 40627
imp 44047 89
all 44048
imp 44049 89
+ 44038 5
= 671 44051
imp 44052 89
all 44053
imp 44054 89
imp 44055 89
imp 44050 44056
imp 44057 89
imp 44058 5162
imp 44046 44059
* 3781 671
s 44061
= 184 44062
imp 44063 89
all 44064
imp 44065 89
* 1 44062
+ 44067 17
= 678 44068
imp 44069 89
all 44070
imp 44071 89
imp 44072 89
imp 44066 44073
imp 44074 89
= 7 44062
imp 44076 89
all 44077
imp 44078 89
+ 44067 5
= 678 44080
imp 44081 89
all 44082
imp 44083 89
imp 44084 89
imp 44079 44085
imp 44086 89
imp 44087 119
imp 44075 44088
all 44089
= 184 9898
imp 44091 89
all 44092
imp 44093 89
+ 9903 17
= 491 44095
imp 44096 89
all 44097
imp 44098 89
imp 44099 89
imp 44094 44100
imp 44101 89
imp 9911 119
imp 44102 44103
all 44104
all 44105
= 489 344
imp 44107 89
all 44108
imp 44109 89
imp 44110 89
imp 342 44111
imp 44112 89
= 489 356
imp 44114 89
all 44115
imp 44116 89
imp 44117 89
imp 355 44118
imp 44119 89
imp 44120 119
imp 44113 44121
all 44122
all 44123
all 44124
spec 369 412 4045
spec 44125 405 44126
spec 44106 255 44127
spec 44090 17 44128
spec 44060 1 44129
mp 44033 44130 4045
mp 44021 44131 4045
subst 1093 17 1 44132 6787
subst 7947 1 17 44133 4045
intro 44134
subst 35801 5 255 4045 4045
mp 44021 44135 44136
intro 44137
mp 43846 43925 44138
subst 7947 1301 142 43836 44139
mp 43835 4045 44140
intro 44141
mp 37906 44008 44142
intro 44143
dne 44144
intro 44145
mp 7910 44146 43782
intro 44147
mp 1958 44148 43789
intro 44149
mp 43549 4045 43794
intro 44151
dne 44152
mp 43547 44150 44153
intro 44154
mp 21073 4045 4045
intro 44156
intro 44157
mp 43549 4045 44158
intro 44159
dne 44160
mp 21073 44155 44161
intro 44162
mp 43550 44163 4045
mp 43835 4045 44164
intro 44165
gen 44166
mp 43552 4045 44167
intro 44168
dne 44169
mp 43831 4045 44170
intro 44171
gen 44172
mp 43555 4045 44173
intro 44174
dne 44175
intro 44176
mp 43558 43827 44177
intro 44178
intro 44179
mp 728 4045 4045
intro 44181
intro 44182
mp 43352 4045 44183
intro 44184
dne 44185
mp 728 44180 44186
intro 44187
intro 43592
intro 44189
mp 43352 4045 44190
intro 44191
dne 44192
mp 34930 44188 44193
intro 44194
mp 43353 4045 4045
intro 44196
intro 44197
mp 43355 4045 44198
intro 44199
dne 44200
mp 43353 44195 44201
intro 44202
mp 43351 4045 4045
intro 44204
intro 44205
mp 43355 4045 44206
intro 44207
dne 44208
mp 43351 44203 44209
intro 44210
mp 43356 44211 4045
mp 43561 4045 44212
intro 44213
gen 44214
mp 43358 4045 44215
intro 44216
dne 44217
mp 43545 4045 44218
intro 44219
gen 44220
mp 43361 43525 44221
intro 44222
dne 44223
intro 44224
gen 44225
intro 44226
gen 44227
mp 43251 43337 44228
intro 44229
gen 44230
gen 44231
gen 44232
mp 1675 43220 44233
intro 44234
imp 1525 1183
imp 1183 1525
imp 44237 89
imp 44236 44238
imp 1149 1530
all 44240
imp 1276 466
imp 753 44242
all 44243
= 59 161
imp 44245 89
all 44246
imp 44247 89
imp 44248 753
imp 753 44248
imp 44250 89
imp 44249 44251
imp 44252 89
imp 44244 44253
all 44254
spec 1556 5 4045
spec 44255 1 44256
spec 1554 17 44257
mp 4153 4045 4045
intro 44259
intro 44260
mp 4155 4045 44261
intro 44262
dne 44263
spec 4152 1 44264
mp 1149 44265 4045
mp 754 44266 4045
subst 1149 1 127 44267 4045
mp 1263 4045 44268
intro 44269
dne 44270
intro 44271
intro 44272
gen 44273
mp 44241 44258 44274
mp 44236 4045 4045
intro 44276
intro 44277
mp 44239 44275 44278
intro 44279
dne 44280
mp 1525 44281 4045
intro 44282
intro 44283
mp 1570 4045 44284
subst 4019 59 64 25948 28575
= 512 69
imp 44287 89
all 44288
imp 44289 89
imp 43529 44290
imp 43565 43596
all 44292
spec 1528 17 4045
spec 44293 1 44294
spec 44291 5 44295
mp 1568 4045 4045
mp 1183 44296 44297
subst 22438 64 59 44286 44298
mp 1525 4045 44299
intro 44300
= 512 163
imp 44302 89
all 44303
imp 44304 89
imp 1263 44305
spec 44293 5 44294
spec 44306 1 44307
mp 1175 44308 4045
mp 1525 4045 44309
intro 44310
mp 1568 44301 44311
intro 44312
dne 44313
intro 44314
mp 1571 44285 44315
intro 44316
intro 44317
gen 44318
gen 44319
gen 44320
mp 1578 44235 44321
intro 44322
imp 1491 753
imp 753 1491
imp 44325 89
imp 44324 44326
= 59 8096
imp 44328 89
all 44329
imp 44330 89
imp 44331 1145
imp 1145 44331
imp 44333 89
imp 44332 44334
imp 44335 89
imp 44244 44336
imp 44248 1149
imp 1149 44248
imp 44339 89
imp 44338 44340
imp 44341 89
imp 1532 44342
all 44343
spec 1544 5 4045
spec 44344 17 44345
spec 44337 1 44346
mp 1548 44347 4045
mp 44324 4045 4045
intro 44349
intro 44350
mp 44327 44348 44351
intro 44352
dne 44353
subst 505 69 25900 34764 4045
mp 1491 44354 44355
intro 44356
mp 1549 4045 44357
= 1 1301
refl 69
law 44360
subst 44359 69 25900 34764 44361
spec 43047 17 43049
mp 753 44363 4045
subst 505 25900 69 44362 44364
intro 44365
mp 1550 44358 44366
intro 44367
intro 44368
gen 44369
gen 44370
gen 44371
mp 1557 44323 44372
intro 44373
= 59 163
imp 44375 89
all 44376
imp 44377 89
imp 1145 788
imp 753 44379
all 44380
imp 44381 89
imp 1509 44382
imp 44383 89
imp 44384 89
imp 97 44385
imp 44386 89
= 55 127
imp 44388 89
all 44389
imp 44390 89
imp 1149 788
imp 1145 44392
all 44393
imp 44394 89
imp 44391 44395
imp 44396 89
imp 44397 89
imp 1509 44398
imp 44399 89
= 59 1333
imp 44401 89
all 44402
imp 44403 89
= 59 22694
imp 44405 89
all 44406
imp 44407 89
imp 44404 44408
imp 44248 44409
imp 44400 44410
= 55 142
imp 44412 89
all 44413
imp 44414 89
imp 1276 788
imp 1149 44416
all 44417
imp 44418 89
imp 44415 44419
imp 44420 89
imp 44421 89
imp 44391 44422
imp 44423 89
= 59 4890
imp 44425 89
all 44426
imp 44427 89
imp 1486 44428
imp 1491 44429
imp 44424 44430
all 44431
imp 1467 1149
imp 1276 44433
all 44434
imp 44435 89
imp 1459 44436
imp 44437 89
imp 44438 89
imp 1463 44439
imp 44440 89
imp 1481 1491
imp 1486 44442
imp 44441 44443
all 44444
all 44445
spec 1498 1 4045
spec 1497 5 44447
spec 44446 51 44448
spec 44432 17 44449
spec 44411 1 44450
spec 1520 1 4045
spec 1519 5 44452
mp 1532 44453 4045
mp 44387 44451 44454
= 25924 70
spec 44376 17 4045
= 1 163
refl 70
law 44459
subst 44458 70 25924 40804 44460
mp 44456 44457 44461
intro 44462
mp 44378 44455 44463
mp 1536 44464 4045
subst 505 4890 17 4893 44465
intro 44466
mp 1537 4045 44467
= 70 142
imp 44469 89
all 44470
imp 44471 89
= 70 510
imp 44473 89
all 44474
imp 44475 89
imp 44472 44476
spec 1527 17 43048
spec 44477 5 44478
mp 1145 44479 4045
intro 44480
mp 1538 44468 44481
intro 44482
intro 44483
gen 44484
gen 44485
gen 44486
mp 1545 44374 44487
intro 44488
= 512 1301
imp 44490 89
all 44491
imp 44492 89
* 127 64
= 44494 69
spec 44491 64 4045
* 142 25900
= 44497 1
* 493 5
* 510 17
= 44500 25924
refl 44499
law 44502
subst 44501 493 17 4045 44503
= 1 44500
spec 8118 1 8119
spec 39643 5 44506
subst 44505 44499 44494 44507 44503
subst 44498 44499 69 44504 44508
mp 44495 44496 44509
intro 44510
mp 44493 4045 44511
intro 44512
gen 44513
mp 1174 4045 44514
intro 44515
dne 44516
intro 44517
gen 44518
gen 44519
gen 44520
mp 1529 44489 44521
intro 44522
spec 97 5 4045
mp 1509 4045 44524
spec 97 1 4045
mp 97 4045 44526
spec 1501 1 4045
spec 1500 51 44528
spec 44240 1 4045
mp 1145 44530 4045
mp 753 44531 4045
mp 466 44529 44532
intro 44533
intro 44534
gen 44535
mp 1512 44527 44536
intro 44537
mp 1515 44525 44538
intro 44539
intro 44540
gen 44541
gen 44542
mp 1521 44523 44543
intro 44544
spec 92 5 4045
subst 1183 5 1 4045 44546
intro 44547
gen 44548
gen 44549
mp 1502 44545 44550
intro 44551
* 127 650
= 59 44553
imp 44554 89
all 44555
imp 44556 89
= 59 39526
imp 44558 89
all 44559
imp 44560 89
* 142 405
= 59 44562
imp 44563 89
all 44564
imp 44565 89
* 142 650
= 59 44567
imp 44568 89
all 44569
imp 44570 89
imp 44571 753
imp 44566 44572
all 44573
imp 44574 89
imp 44561 44575
imp 44576 89
imp 44577 89
imp 44557 44578
imp 44579 89
imp 44580 89
all 44581
* 255 412
= 59 44583
imp 44584 89
all 44585
imp 44586 89
imp 44587 1150
all 44588
imp 44589 89
imp 753 44590
imp 44591 89
imp 44592 89
imp 44566 44593
imp 44594 89
imp 44595 89
all 44596
imp 44597 89
spec 1434 39900 4045
spec 44598 39400 44599
= 70 8096
imp 44601 89
all 44602
imp 44603 89
= 493 39526
imp 44605 89
all 44606
imp 44607 89
= 493 44553
imp 44609 89
all 44610
imp 44611 89
mp 44577 4045 4045
intro 44613
intro 44614
mp 44579 4045 44615
intro 44616
dne 44617
mp 44574 4045 4045
intro 44619
intro 44620
mp 44576 44618 44621
intro 44622
dne 44623
spec 44573 17 44624
= 1477 1477
spec 44610 255 4045
refl 1477
law 44628
mp 44626 44627 44629
intro 44630
mp 44612 44625 44631
= 1482 1482
spec 44606 142 4045
refl 1482
law 44635
mp 44633 44634 44636
intro 44637
mp 44608 44632 44638
= 493 8098
imp 44640 89
all 44641
imp 44642 89
= 70 8098
imp 44644 89
all 44645
imp 44646 89
imp 1183 22438
imp 1263 44648
imp 505 1651
imp 43565 44650
all 44651
spec 1439 17 4045
spec 44652 5 44653
spec 44649 8096 44654
= 493 44567
imp 44656 89
all 44657
imp 44658 89
= 493 44562
imp 44660 89
all 44661
imp 44662 89
* 255 405
= 59 44664
imp 44665 89
all 44666
imp 44667 89
imp 44668 1145
imp 44587 44669
= 70 44567
imp 44671 89
all 44672
imp 44673 89
all 44670
imp 44675 89
imp 44674 44676
= 70 44562
imp 44678 89
all 44679
imp 44680 89
imp 44677 89
imp 44682 89
imp 44681 44683
mp 44682 4045 4045
intro 44685
intro 44686
mp 44684 4045 44687
intro 44688
dne 44689
mp 44675 4045 4045
intro 44691
intro 44692
mp 44677 44690 44693
intro 44694
dne 44695
spec 44670 17 44696
mp 44663 44697 4045
mp 44659 44698 4045
mp 1175 44655 44699
= 59 38647
imp 44701 89
all 44702
imp 44703 89
* 255 17
* 44705 1
= 44706 1206
imp 44707 89
all 44708
imp 44709 89
imp 505 44710
* 29300 1
= 44712 2370
imp 44713 89
all 44714
imp 44715 89
imp 505 44716
all 44717
spec 1448 127 4045
spec 44718 1 44719
spec 44711 142 44720
imp 15559 1467
imp 40436 44722
= 1208 650
imp 44724 89
all 44725
imp 44726 89
all 44723
imp 44728 89
imp 44727 44729
= 1208 405
imp 44731 89
all 44732
imp 44733 89
imp 44730 89
imp 44735 89
imp 44734 44736
mp 44735 4045 4045
intro 44738
intro 44739
mp 44737 4045 44740
intro 44741
dne 44742
mp 44728 4045 4045
intro 44744
intro 44745
mp 44730 44743 44746
intro 44747
dne 44748
spec 44723 1 44749
= 39641 44562
imp 44751 89
all 44752
imp 44753 89
imp 44710 505
imp 2919 44755
imp 44716 505
imp 25498 44757
all 44758
spec 1454 127 4045
spec 44759 1 44760
spec 44756 650 44761
mp 2369 44762 4045
= 1 510
refl 493
law 44765
subst 44764 493 5 4045 44766
mp 44681 4045 4045
intro 44768
intro 44769
mp 44684 4045 44770
intro 44771
dne 44772
subst 44587 5 493 44767 44773
mp 44754 44763 44774
mp 15559 44750 44775
= 39641 44567
imp 44777 89
all 44778
imp 44779 89
spec 44756 255 44761
mp 2369 44781 4045
mp 44674 4045 4045
intro 44783
intro 44784
mp 44677 44690 44785
intro 44786
dne 44787
subst 44668 5 493 44767 44788
mp 44780 44782 44789
mp 1467 44776 44790
mp 1276 44721 44791
subst 44704 493 5 4045 44792
mp 44647 44700 44793
mp 44643 4045 44794
intro 44795
gen 44796
mp 1182 44639 44797
intro 44798
dne 44799
mp 44604 4045 44800
intro 44801
gen 44802
mp 44582 44600 44803
intro 44804
dne 44805
mp 1491 4045 44806
intro 44807
= 1 1487
= 23765 0
subst 1116 5 0 4045 4888
spec 49 17 4045
subst 44810 0 5 44811 44812
refl 25900
law 44814
subst 44809 25900 0 44813 44815
spec 102 1 4045
subst 505 0 25900 44816 44817
mp 1491 4045 44818
intro 44819
mp 22372 44808 44820
intro 44821
dne 44822
intro 44823
intro 44824
intro 44825
gen 44826
gen 44827
gen 44828
gen 44829
gen 44830
mp 1499 44552 44831
intro 44832
spec 1173 1 4045
= 142 208
imp 44835 89
all 44836
spec 213 127 4045
mp 2369 44838 4045
= 163 17
* 163 208
= 44841 235
* 161 208
= 44843 14667
= 161 127
imp 44844 44845
* 22086 208
= 44847 236
= 22086 5
imp 44848 44849
all 44850
spec 244 163 4045
spec 44851 17 44852
spec 44846 1 44853
= 41589 493
* 161 255
= 44856 1
* 1333 5
* 7797 17
= 44859 1
subst 44860 161 1482 26857 4045
= 1 44859
* 8098 17
= 44863 1
* 127 39900
* 142 1477
= 44866 1
* 39400 142
spec 41579 142 41580
* 163 142
= 44856 8126
refl 44870
law 44872
subst 44871 163 39400 40135 44873
= 1 44856
spec 41591 142 41592
subst 44875 44870 44865 44876 44873
subst 44867 44870 44868 44874 44877
subst 44867 44868 39423 44869 44878
* 127 510
* 142 44705
= 44881 512
spec 8148 5 8149
refl 44880
law 44884
subst 44882 510 39900 44883 44885
= 39258 39298
spec 8118 142 8119
spec 44887 5 44888
subst 44864 44880 44865 44886 44889
subst 44864 44865 39423 44879 44890
= 44859 25924
refl 44858
law 44893
subst 44892 1333 8096 8150 44894
subst 44860 40837 39423 44891 44895
subst 44862 44858 39423 44896 44894
subst 44857 44868 39423 44869 44874
subst 44857 39423 44858 44897 44898
subst 44857 44858 1482 44861 44899
subst 44855 142 208 4045 44900
mp 44842 44854 44901
mp 44840 4045 44902
intro 44903
gen 44904
mp 44837 44839 44905
intro 44906
dne 44907
mp 502 44834 44908
intro 44909
mp 1175 4045 44910
intro 44911
gen 44912
mp 1444 4045 44913
intro 44914
dne 44915
intro 44916
intro 44917
gen 44918
gen 44919
gen 44920
mp 1455 44833 44921
intro 44922
= 40109 161
imp 44924 89
all 44925
imp 44926 89
spec 44925 1 4045
= 44858 1
* 142 163
= 44930 512
refl 41090
law 44932
subst 44931 70 5 4045 44933
= 1 44930
= 44930 1
* 127 25924
* 142 39400
= 44938 1
* 1 1301
* 5 1333
= 44941 59
refl 44940
law 44943
subst 44942 1301 1487 39802 44944
* 23765 17
spec 40122 17 40123
* 493 17
* 510 127
= 44949 23765
refl 44948
law 44951
subst 44950 493 23765 40290 44952
= 1 44949
spec 39643 17 44506
subst 44954 44948 44937 44955 44952
subst 44939 44948 44946 44953 44956
subst 44939 44946 44940 44947 44957
subst 44939 44940 39402 44945 44958
subst 44931 70 25924 40804 44933
subst 44936 44937 39402 44959 44960
subst 44935 41090 39402 44961 44933
= 40837 1
* 17 23765
= 44865 1
* 25924 127
spec 40798 127 40799
* 70 127
= 44870 39275
refl 44968
law 44970
subst 44969 70 25924 40804 44971
= 1 44870
spec 25976 127 40809
subst 44973 44968 44964 44974 44971
subst 44965 44968 44966 44972 44975
subst 44965 44966 39402 44967 44976
= 44880 493
refl 40817
law 44979
subst 44978 493 23765 40290 44980
spec 39640 1 39646
subst 44963 40817 44964 44981 44982
subst 44963 44964 39402 44977 44983
= 44858 64
refl 1441
law 44986
subst 44985 1301 1487 39802 44987
subst 44929 39728 39402 44984 44988
subst 44929 39402 41090 44962 44989
subst 44929 41090 163 44934 44990
mp 1442 44928 44991
intro 44992
mp 44927 4045 44993
intro 44994
gen 44995
mp 504 4045 44996
intro 44997
dne 44998
intro 44999
gen 45000
gen 45001
gen 45002
mp 1449 44923 45003
intro 45004
= 39642 17
spec 2867 59 4045
* 255 69
= 45008 1
* 44705 5
= 45010 1
= 45010 64
refl 39641
law 45013
subst 45012 510 127 4045 45014
subst 45011 493 17 4045 45015
= 1 45010
* 255 70
= 44706 45018
spec 39291 5 39292
spec 45019 1 45020
subst 45017 39641 39642 45021 45014
subst 45009 39641 17 45016 45022
mp 45006 45007 45023
intro 45024
mp 2869 4045 45025
intro 45026
gen 45027
mp 1174 4045 45028
intro 45029
dne 45030
mp 43529 4045 45031
intro 45032
gen 45033
mp 1174 4045 45034
intro 45035
dne 45036
intro 45037
intro 45038
gen 45039
gen 45040
gen 45041
mp 1440 45005 45042
intro 45043
imp 1276 1150
all 45045
imp 45046 89
imp 753 45047
imp 45048 89
imp 45049 89
imp 1149 45050
imp 45051 89
imp 45052 89
all 45053
imp 45054 89
imp 40399 45055
imp 38277 1429
all 45057
spec 1432 5 4045
spec 45058 5 45059
spec 45056 1 45060
mp 37665 45061 37667
gen 45062
gen 45063
mp 1435 45044 45064
intro 45065
= 25 276
imp 45067 89
all 45068
imp 45069 89
imp 45070 1429
all 45071
all 45072
imp 1432 45073
all 45074
= 25 0
imp 45076 89
all 45077
imp 45078 89
imp 45079 1429
all 45080
all 45081
ind 1432
imp 1145 1048
all 45084
imp 45085 89
imp 92 45086
imp 45087 89
imp 45088 89
imp 753 45089
imp 45090 89
spec 1427 1 4045
= 70 17
imp 45093 89
all 45094
imp 45095 89
imp 1145 1145
imp 753 45097
all 45098
imp 45099 89
imp 45096 45100
imp 45101 89
imp 45102 89
imp 505 45103
imp 45104 89
spec 1046 5 4045
mp 45079 45106 4045
subst 1116 5 0 45107 4888
spec 1056 1 4045
subst 45105 0 5 45108 45109
mp 45091 45092 45110
intro 45111
intro 45112
gen 45113
gen 45114
mp 45082 45083 45115
imp 506 755
= 1099 17
imp 45118 89
all 45119
imp 45120 89
imp 45121 89
imp 1078 45122
imp 45123 89
imp 1098 45124
imp 45125 89
imp 45117 45126
imp 45127 89
imp 45128 89
all 45129
spec 1137 1 4045
spec 1136 5 45131
imp 1416 89
all 45133
imp 45134 89
imp 1293 89
all 45136
imp 37855 1429
imp 37950 1429
all 45139
spec 45140 1 4045
spec 45138 17 45141
spec 1139 127 33961
= 128 253
imp 45144 89
all 45145
imp 45146 89
spec 41260 276 41261
mp 45125 4045 4045
intro 45149
intro 45150
mp 45127 4045 45151
intro 45152
dne 45153
mp 1098 45154 34391
mp 1078 4045 4045
intro 45156
intro 45157
mp 45123 45155 45158
intro 45159
dne 45160
mp 1078 45148 45161
mp 45147 45162 4045
mp 8236 45143 45163
mp 1750 45142 45164
imp 1467 1277
all 45166
imp 45167 89
imp 1149 45168
imp 45169 89
imp 45170 89
imp 1276 45171
imp 45172 89
imp 45173 89
all 45174
imp 45175 89
spec 45174 1 4045
imp 2917 25195
+ 1208 127
= 45179 142
imp 45180 89
all 45181
imp 45182 89
imp 45183 89
imp 1332 45184
imp 45185 89
imp 37733 45186
imp 45187 89
imp 45178 45188
imp 45189 89
imp 1467 753
imp 1149 45191
all 45192
imp 45193 89
imp 1276 45194
imp 45195 89
imp 45196 89
imp 1145 45197
imp 45198 89
imp 45199 45173
imp 45190 45200
imp 22346 21122
+ 2372 17
= 45203 255
imp 45204 89
all 45205
imp 45206 89
imp 45207 89
imp 1911 45208
imp 45209 89
imp 37774 45210
imp 45211 89
imp 45202 45212
imp 45213 89
imp 15559 753
imp 1145 45215
all 45216
imp 45217 89
imp 1467 45218
imp 45219 89
imp 45220 89
imp 753 45221
imp 45222 89
imp 15559 45191
all 45224
imp 45225 89
imp 1276 45226
imp 45227 89
imp 45228 89
imp 1467 45229
imp 45230 89
imp 45223 45231
imp 45214 45232
all 45233
imp 22348 1387
+ 2384 17
= 45236 127
imp 45237 89
all 45238
imp 45239 89
imp 45240 89
imp 9065 45241
imp 45242 89
imp 40432 45243
imp 45244 89
imp 45235 45245
imp 45246 89
imp 40436 753
imp 1145 45248
all 45249
imp 45250 89
imp 15559 45251
imp 45252 89
imp 45253 89
imp 753 45254
imp 45255 89
imp 40436 1159
all 45257
imp 45258 89
imp 1145 45259
imp 45260 89
imp 45261 89
imp 15559 45262
imp 45263 89
imp 45256 45264
imp 45247 45265
all 45266
all 45267
spec 1421 127 4045
spec 45268 17 45269
spec 45234 5 45270
spec 45201 1 45271
mp 1408 45272 4045
mp 1293 45273 4045
mp 1416 45177 45274
intro 45275
mp 45176 4045 45276
intro 45277
gen 45278
mp 45137 45165 45279
intro 45280
dne 45281
mp 45135 4045 45282
intro 45283
gen 45284
mp 45130 45132 45285
intro 45286
dne 45287
mp 1429 4045 45288
intro 45289
subst 45105 0 5 44811 45109
mp 45091 45092 45291
intro 45292
mp 1429 4045 45293
intro 45294
mp 22372 45290 45295
intro 45296
dne 45297
intro 45298
gen 45299
gen 45300
intro 45301
gen 45302
mp 45075 45116 45303
mp 1433 45066 45304
intro 45305
imp 1276 45191
all 45307
imp 45308 89
imp 1276 45309
imp 45310 89
imp 45311 89
imp 1149 45312
imp 45313 89
imp 45314 45173
imp 1467 1150
all 45316
imp 45317 89
imp 753 45318
imp 45319 89
imp 45320 89
imp 1276 45321
imp 45322 89
imp 1145 45191
all 45324
imp 45325 89
imp 1276 45326
imp 45327 89
imp 45328 89
imp 753 45329
imp 45330 89
imp 45323 45331
all 45332
spec 1170 17 4045
spec 45333 127 45334
spec 45315 1 45335
= 29312 29681
imp 45337 89
all 45338
imp 45339 89
imp 45340 89
all 45341
imp 45342 89
imp 45199 45314
imp 45343 45344
+ 255 2382
= 45346 2385
imp 45347 89
all 45348
imp 45349 89
imp 45350 89
all 45351
imp 45352 89
imp 1276 45215
all 45354
imp 45355 89
imp 1467 45356
imp 45357 89
imp 45358 89
imp 1149 45359
imp 45360 89
imp 45361 45223
imp 45353 45362
all 45363
imp 1149 45248
all 45365
imp 45366 89
imp 15559 45367
imp 45368 89
imp 45369 89
imp 1145 45370
imp 45371 89
imp 45372 45256
imp 29740 45373
all 45374
all 45375
spec 1298 127 4045
spec 45376 5 45377
spec 45364 17 45378
spec 45345 1 45379
imp 2917 1093
+ 1208 5
= 45382 142
imp 45383 89
all 45384
imp 45385 89
imp 45386 89
imp 1342 45387
imp 45388 89
imp 37733 45389
imp 45390 89
imp 45381 45391
imp 45392 89
imp 45393 29813
imp 487 4150
= 1122 255
imp 45396 89
all 45397
imp 45398 89
imp 45399 89
imp 249 45400
imp 45401 89
imp 1121 45402
imp 45403 89
imp 45395 45404
imp 45405 89
+ 650 493
= 1194 45407
imp 45408 89
all 45409
imp 45410 89
imp 45411 89
all 45412
imp 45413 89
imp 45406 45414
all 45415
spec 1384 17 4045
spec 45416 127 45417
spec 45394 5 45418
mp 1408 45419 4045
mp 29786 45380 45420
mp 1293 45421 4045
mp 1285 45336 45422
intro 45423
intro 45424
gen 45425
gen 45426
gen 45427
gen 45428
mp 1422 45306 45429
intro 45430
+ 163 1
= 45432 142
imp 45433 89
imp 832 45434
imp 45435 89
imp 45436 89
all 45437
imp 45438 89
imp 1098 45439
imp 45440 89
imp 22473 45441
imp 45442 89
imp 45443 89
all 45444
= 1079 255
imp 45446 89
imp 1078 45447
imp 45448 89
imp 45449 89
all 45450
imp 45451 89
imp 1121 45452
imp 45453 89
imp 1319 45454
imp 45455 89
imp 45456 89
all 45457
imp 45458 89
spec 1327 17 4045
spec 45459 5 45460
+ 255 512
= 1239 45462
imp 45463 89
all 45464
imp 45465 89
imp 45466 89
all 45467
imp 45468 89
spec 45467 1 4045
+ 5 70
+ 127 34752
= 45471 45472
spec 1376 0 4045
= 1194 1
+ 163 17
= 45476 1
+ 142 34744
= 1 45478
= 45478 1
= 45478 143
refl 45472
law 45482
subst 45481 34752 0 34778 45483
subst 45480 39760 127 39764 45484
subst 45479 45472 127 45485 45483
imp 506 21095
+ 493 17
= 45488 142
imp 45489 89
all 45490
imp 45491 89
imp 45492 89
imp 794 45493
imp 45494 89
imp 1098 45495
imp 45496 89
imp 45487 45497
imp 45498 89
= 162 255
imp 45500 89
imp 1342 45501
imp 45502 89
imp 45503 89
all 45504
imp 45505 89
imp 1392 45506
imp 45507 89
imp 7802 45508
imp 45509 89
imp 1386 4150
+ 512 5
= 45512 255
imp 45513 89
all 45514
imp 45515 89
imp 45516 89
imp 832 45517
imp 45518 89
imp 1392 45519
imp 45520 89
imp 45511 45521
imp 45522 89
imp 45523 45433
imp 45510 45524
+ 44705 1
= 45526 650
imp 45527 89
imp 2181 45528
imp 45529 89
imp 45530 89
all 45531
imp 45532 89
imp 37733 45533
imp 45534 89
imp 2918 45535
imp 45536 89
imp 2917 8162
= 45382 650
imp 45539 89
all 45540
imp 45541 89
imp 45542 89
imp 1342 45543
imp 45544 89
imp 37733 45545
imp 45546 89
imp 45538 45547
imp 45548 89
imp 45549 1344
imp 45537 45550
all 45551
= 1302 405
imp 45553 89
imp 832 45554
imp 45555 89
imp 45556 89
all 45557
imp 45558 89
imp 1098 45559
imp 45560 89
imp 1300 45561
imp 45562 89
imp 506 15560
= 1099 405
imp 45565 89
all 45566
imp 45567 89
imp 45568 89
imp 1078 45569
imp 45570 89
imp 1098 45571
imp 45572 89
imp 45564 45573
imp 45574 89
= 1079 650
imp 45575 45576
imp 45563 45577
all 45578
all 45579
spec 1372 127 4045
spec 45580 17 45581
spec 45552 1 45582
spec 45525 5 45583
mp 45443 45584 4045
mp 45499 45585 4045
subst 45477 127 45472 45486 45586
+ 25924 5
= 1 45476
= 45476 42
refl 1122
law 45591
subst 45590 70 25924 40804 45592
subst 45589 1122 45588 45593 45592
+ 5 25924
spec 34566 25924 34567
= 1194 25
refl 45471
law 45598
subst 45597 70 25924 40804 45599
subst 45475 45595 45588 45596 45600
subst 45475 45588 1122 45594 45601
subst 45475 1122 45472 45587 45602
mp 45473 45474 45603
intro 45604
mp 1378 45470 45605
intro 45606
mp 45469 4045 45607
intro 45608
gen 45609
mp 45445 45461 45610
intro 45611
dne 45612
intro 45613
gen 45614
gen 45615
gen 45616
mp 1385 45431 45617
intro 45618
+ 1333 1
= 45620 255
imp 45621 89
imp 1342 45622
imp 45623 89
imp 45624 89
all 45625
imp 45626 89
imp 1392 45627
imp 45628 89
imp 3110 45629
imp 45630 89
imp 45523 1306
imp 45631 45632
imp 1392 45633
imp 45549 1347
imp 45537 45635
imp 37733 45636
all 45637
imp 45576 89
imp 1078 45639
imp 45640 89
imp 45575 45641
imp 45563 45642
imp 1098 45643
all 45644
all 45645
spec 1366 127 4045
spec 45646 17 45647
spec 45638 5 45648
spec 45634 1 45649
mp 1098 45650 34391
mp 1313 45651 4045
mp 1110 45652 4045
mp 1080 4045 4045
intro 45654
intro 45655
mp 1082 45653 45656
intro 45657
dne 45658
mp 1080 4045 45659
intro 45660
mp 1094 4045 4045
intro 45662
intro 45663
mp 1109 4045 45664
intro 45665
dne 45666
mp 506 45667 4045
spec 3 1 4045
= 1301 1
* 0 5
spec 49 5 4045
= 1301 25924
subst 45673 17 0 4045 44361
subst 45670 45671 0 45672 45674
subst 34789 69 0 45675 34791
subst 34784 2 1 45669 45676
subst 34784 1 127 45668 45677
mp 1080 4045 45678
intro 45679
mp 1450 45661 45680
intro 45681
dne 45682
intro 45683
intro 45684
gen 45685
gen 45686
gen 45687
gen 45688
mp 1373 45619 45689
intro 45690
mp 1310 4045 4045
intro 45692
intro 45693
mp 1312 4045 45694
intro 45695
dne 45696
mp 1098 45697 4045
= 1808 142
imp 45699 89
imp 1396 45700
imp 45701 89
= 1397 255
imp 45703 89
all 45704
imp 45705 89
imp 45706 89
imp 1396 45707
imp 45708 89
imp 1332 45704
imp 45710 89
+ 7797 1
= 45712 650
imp 45713 89
imp 2181 45714
imp 45715 89
imp 1387 89
imp 5162 45717
+ 1333 5
= 45719 255
imp 45720 89
imp 1853 45721
imp 45722 89
+ 7797 17
= 45724 650
imp 45725 89
imp 2099 45726
imp 45727 89
+ 1206 1
= 45729 650
imp 45730 89
imp 2181 45731
imp 45732 89
= 142 5
imp 45734 1350
imp 45735 89
imp 45733 45736
imp 45728 45737
+ 7799 127
= 45739 405
imp 45740 89
imp 36063 45741
imp 45742 89
+ 2370 1
= 45744 405
imp 45745 89
imp 670 45746
imp 45747 89
= 255 5
imp 5162 89
imp 45749 45750
imp 45751 89
imp 45748 45752
imp 45743 45753
all 45754
+ 3778 17
= 45756 412
imp 45757 89
imp 3149 45758
imp 45759 89
+ 2382 1
= 45761 412
imp 45762 89
imp 8492 45763
imp 45764 89
= 650 5
imp 45766 1350
imp 45767 89
imp 45765 45768
imp 45760 45769
all 45770
all 45771
= 34650 477
imp 45773 89
imp 8323 45774
imp 45775 89
+ 2936 1
= 45777 477
imp 45778 89
imp 3800 45779
imp 45780 89
imp 45781 1352
imp 45776 45782
all 45783
all 45784
all 45785
= 1334 671
imp 45787 89
imp 1332 45788
imp 45789 89
= 1343 671
imp 45791 89
imp 1342 45792
imp 45793 89
imp 45794 1352
imp 45790 45795
all 45796
all 45797
all 45798
all 45799
spec 1359 255 4045
spec 45800 142 45801
spec 45786 127 45802
spec 45772 5 45803
spec 45755 1 45804
spec 45738 17 45805
mp 45723 45806 4045
mp 45711 45807 4045
mp 1387 4045 4045
intro 45809
intro 45810
mp 45718 45808 45811
intro 45812
dne 45813
subst 45716 5 17 45814 4045
intro 45815
mp 1332 4045 4045
mp 45703 45817 4045
intro 45818
mp 45711 45816 45819
mp 1338 4045 45820
intro 45821
gen 45822
mp 45705 4045 45823
intro 45824
dne 45825
intro 45826
mp 45706 4045 4045
intro 45828
intro 45829
mp 45708 4045 45830
intro 45831
dne 45832
mp 45706 45827 45833
intro 45834
mp 1396 4045 4045
intro 45836
intro 45837
mp 45708 4045 45838
intro 45839
dne 45840
mp 1396 45835 45841
intro 45842
imp 1386 21122
imp 1392 45709
imp 45845 89
imp 45844 45846
mp 45845 4045 4045
intro 45848
intro 45849
mp 45847 4045 45850
intro 45851
dne 45852
mp 1392 45853 4045
mp 45709 45843 45854
intro 45855
mp 1303 4045 4045
intro 45857
intro 45858
mp 1305 4045 45859
intro 45860
dne 45861
mp 1303 45856 45862
intro 45863
mp 832 4045 4045
intro 45865
intro 45866
mp 1305 4045 45867
intro 45868
dne 45869
mp 832 45864 45870
intro 45871
mp 1306 45872 4045
mp 45702 4045 45873
intro 45874
gen 45875
mp 1308 45698 45876
intro 45877
dne 45878
intro 45879
intro 45880
intro 45881
gen 45882
gen 45883
gen 45884
gen 45885
mp 1367 45691 45886
intro 45887
= 255 208
imp 45889 89
all 45890
spec 588 142 4045
imp 15529 587
imp 38339 45893
spec 8195 183 8196
spec 45894 142 45895
spec 8203 17 8204
mp 34379 45897 34384
mp 8190 45896 45898
intro 45817
intro 45900
mp 1337 4045 45901
intro 45902
dne 45903
mp 1332 45899 45904
mp 37733 45892 45905
imp 1348 89
imp 25349 45907
imp 45908 89
* 208 142
+ 45910 127
= 45911 650
imp 45912 89
imp 15522 45913
imp 45914 89
* 208 17
+ 45916 5
= 45917 650
imp 45918 89
imp 188 45919
imp 45920 89
spec 22758 17 22759
= 388 183
imp 45923 89
all 45924
imp 45925 89
+ 40358 17
= 45927 405
+ 58 142
= 45929 405
imp 45930 1750
imp 45928 45931
imp 45926 45932
= 254 276
imp 45934 89
all 45935
imp 45936 89
+ 41522 127
= 45938 412
+ 42040 255
= 45940 412
imp 45941 219
imp 45939 45942
imp 45937 45943
all 45944
= 3426 253
imp 45946 89
all 45947
imp 45948 89
+ 814 142
= 45950 477
= 282 477
imp 45952 219
imp 45951 45953
imp 45949 45954
all 45955
all 45956
= 262 671
= 265 671
imp 45959 219
imp 45958 45960
imp 260 45961
all 45962
all 45963
all 45964
= 262 678
= 265 678
imp 45967 219
imp 45966 45968
imp 260 45969
all 45970
all 45971
all 45972
all 45973
spec 274 650 4045
spec 45974 1 45975
spec 45965 5 45976
spec 45957 127 45977
spec 45945 17 45978
spec 45933 142 45979
mp 188 45980 4045
mp 45918 45981 4045
mp 45912 45982 4045
mp 1978 45922 45983
= 3426 183
imp 45985 89
all 45986
imp 45987 89
+ 36362 142
= 45989 405
+ 58 17
= 45991 405
imp 45992 12888
imp 45990 45993
imp 45988 45994
= 3717 276
imp 45996 89
all 45997
imp 45998 89
+ 41522 255
= 46000 412
+ 42040 127
= 46002 412
imp 46003 219
imp 46001 46004
imp 45999 46005
all 46006
= 3664 253
imp 46008 89
all 46009
imp 46010 89
+ 814 650
= 46012 477
imp 46013 45953
imp 46011 46014
all 46015
all 46016
spec 45965 127 45976
spec 46017 5 46018
spec 46007 142 46019
spec 45995 17 46020
mp 15522 46021 4045
mp 45912 46022 4045
mp 45918 46023 4045
mp 38281 45984 46024
mp 25349 4045 46025
+ 45910 5
= 45911 46027
= 29355 42
imp 46029 25349
= 29420 13
imp 46031 45749
all 46032
spec 46 127 4045
spec 46033 5 46034
spec 46030 45910 46035
= 45989 1
= 45927 45991
subst 8162 142 17 46025 23763
refl 45917
law 46040
subst 46038 17 142 46039 46041
= 1 45927
subst 46043 45917 650 4045 46041
subst 22572 45917 46027 46042 46044
subst 46037 650 46027 46045 4045
mp 46028 46036 46046
mp 1348 46026 46047
intro 46048
intro 46049
mp 45918 4045 4045
intro 46051
intro 46052
mp 45920 4045 46053
intro 46054
dne 46055
mp 45918 46050 46056
intro 46057
mp 188 4045 4045
intro 46059
intro 46060
mp 45920 4045 46061
intro 46062
dne 46063
mp 188 46058 46064
intro 46065
+ 23765 17
= 46067 405
imp 46068 89
imp 3361 46069
imp 46070 89
subst 46071 255 208 4045 4045
mp 45921 46066 46072
intro 46073
mp 45912 4045 4045
intro 46075
intro 46076
mp 45914 4045 46077
intro 46078
dne 46079
mp 45912 46074 46080
intro 46081
mp 15522 4045 4045
intro 46083
intro 46084
mp 45914 4045 46085
intro 46086
dne 46087
mp 15522 46082 46088
intro 46089
+ 8126 142
= 46091 405
imp 46092 89
imp 21136 46093
imp 46094 89
subst 46095 255 208 4045 4045
mp 45915 46090 46096
mp 45909 4045 46097
intro 46098
gen 46099
mp 45891 45906 46100
intro 46101
dne 46102
intro 46103
intro 46104
gen 46105
gen 46106
gen 46107
gen 46108
gen 46109
gen 46110
mp 1360 45888 46111
intro 46112
= 1079 142
imp 46114 89
imp 1078 46115
imp 46116 89
imp 46117 89
all 46118
imp 46119 89
imp 46120 89
all 46121
imp 46122 89
imp 587 46123
spec 1091 5 4045
spec 46124 1 46125
spec 34381 1 34382
mp 112 46127 35109
subst 206 0 1 4045 34387
mp 206 4045 46129
intro 46130
mp 29977 46128 46131
mp 587 46126 46132
imp 45445 89
imp 1347 89
all 46135
imp 46136 89
imp 1392 46137
imp 46138 89
imp 2368 46139
imp 46140 89
imp 46141 89
all 46142
imp 46143 89
spec 46142 5 4045
imp 1306 45631
imp 1347 45537
all 46147
imp 45641 45563
all 46149
all 46150
spec 1317 127 4045
spec 46151 17 46152
spec 46148 5 46153
spec 46146 1 46154
mp 1083 46155 4045
mp 1313 46145 46156
intro 46157
mp 46144 4045 46158
intro 46159
gen 46160
mp 1085 4045 46161
intro 46162
dne 46163
mp 46134 4045 46164
intro 46165
gen 46166
mp 1088 46133 46167
intro 46168
dne 46169
mp 1326 4045 46170
intro 46171
imp 206 34690
* 5 0
+ 46174 1
= 46175 17
imp 46176 89
imp 249 46177
imp 46178 89
imp 46179 89
all 46180
imp 46181 89
imp 587 46182
imp 46183 89
imp 46173 46184
imp 46185 89
spec 1324 0 4045
mp 46173 4045 34724
mp 587 29980 4045
mp 29976 46189 29995
intro 46190
dne 46191
intro 46192
mp 46183 46188 46193
intro 46194
mp 46186 46187 46195
intro 46196
mp 1326 4045 46197
intro 46198
mp 207 46172 46199
intro 46200
dne 46201
gen 46202
gen 46203
mp 1328 46113 46204
intro 46205
spec 29978 17 29979
imp 201 587
imp 8186 46208
spec 8195 208 8196
spec 46209 17 46210
spec 8203 1 8204
mp 112 46212 35109
mp 1061 46211 46213
mp 1082 4045 45158
intro 46215
dne 46216
mp 1078 46214 46217
mp 1098 46207 46218
subst 1093 17 0 4045 6787
mp 34374 46219 46220
intro 46221
dne 46222
intro 46223
mp 1300 4045 46224
spec 1307 1 4045
mp 1083 46226 4045
intro 46227
intro 46228
mp 1310 46225 46229
intro 46230
intro 46231
gen 46232
gen 46233
gen 46234
gen 46235
mp 1318 46206 46236
intro 46237
+ 127 69
+ 0 70
= 46239 46240
imp 46241 89
all 46242
imp 46243 89
imp 46244 89
all 46245
imp 46246 89
spec 1204 1 4045
spec 1203 5 46248
+ 142 69
= 46250 46240
imp 46251 89
all 46252
imp 46253 89
imp 46254 89
all 46255
imp 46256 89
+ 142 70
= 46239 46258
imp 46259 89
all 46260
imp 46261 89
imp 46262 89
all 46263
imp 46264 89
+ 142 163
+ 255 493
= 46266 46267
imp 46268 89
all 46269
imp 46270 89
imp 46271 89
all 46272
imp 46273 89
+ 255 163
+ 17 493
= 46275 46276
imp 46277 89
all 46278
imp 46279 89
imp 46280 89
all 46281
imp 46282 89
= 46266 46276
imp 46284 89
all 46285
imp 46286 89
imp 46287 89
all 46288
imp 46289 89
imp 46283 46290
imp 46274 46291
= 4046 513
imp 46293 89
all 46294
imp 46295 89
imp 46296 89
all 46297
imp 46298 89
= 4046 1240
imp 46300 89
all 46301
imp 46302 89
imp 46303 89
all 46304
imp 46305 89
imp 1247 46306
imp 46299 46307
all 46308
spec 1237 1 4045
spec 1236 5 46310
spec 46309 17 46311
spec 46292 0 46312
+ 127 70
= 46250 46314
imp 46315 89
all 46316
imp 46317 89
imp 46318 89
all 46319
imp 46320 89
= 1194 46267
imp 46322 89
all 46323
imp 46324 89
imp 46325 89
all 46326
imp 46327 89
imp 46283 46328
spec 1258 1 4045
spec 1257 17 46330
spec 46329 5 46331
= 70 255
imp 46333 89
all 46334
imp 46335 89
imp 29696 46283
imp 46336 46337
= 493 650
imp 46339 89
all 46340
imp 46341 89
imp 29722 1247
imp 46342 46343
all 46344
spec 1268 1 4045
spec 1267 127 46346
spec 46345 17 46347
spec 46338 5 46348
mp 1282 4045 4045
intro 46350
intro 46351
mp 1284 4045 46352
intro 46353
dne 46354
mp 1149 4045 4045
intro 46356
intro 46357
mp 1281 46355 46358
intro 46359
dne 46360
mp 1149 46349 46361
mp 1216 46362 4045
mp 46321 46332 46363
mp 46265 46313 46364
spec 1271 1 4045
spec 1270 17 46366
mp 1145 4045 4045
intro 46368
intro 46369
mp 1284 4045 46370
intro 46371
dne 46372
mp 1145 46367 46373
mp 46257 46365 46374
mp 46247 46249 46375
mp 753 4045 46376
mp 1149 4045 46361
imp 1467 1145
imp 1276 46379
all 46380
imp 46381 89
imp 46336 46382
imp 46383 89
imp 46384 89
imp 44472 46385
mp 46384 4045 4045
intro 46387
intro 46388
mp 46386 4045 46389
intro 46390
dne 46391
mp 46381 4045 4045
intro 46393
intro 46394
mp 46383 46392 46395
intro 46396
dne 46397
spec 46380 1 46398
+ 255 69
= 46400 46240
imp 46401 89
all 46402
imp 46403 89
imp 46404 89
all 46405
imp 46406 89
spec 1203 127 46248
= 46400 46258
imp 46409 89
all 46410
imp 46411 89
imp 46412 89
all 46413
imp 46414 89
+ 650 163
= 46416 46267
imp 46417 89
all 46418
imp 46419 89
imp 46420 89
all 46421
imp 46422 89
= 46416 46276
imp 46424 89
all 46425
imp 46426 89
imp 46427 89
all 46428
imp 46429 89
imp 46283 46430
imp 46423 46431
+ 405 510
= 46433 513
imp 46434 89
all 46435
imp 46436 89
imp 46437 89
all 46438
imp 46439 89
= 46433 1240
imp 46441 89
all 46442
imp 46443 89
imp 46444 89
all 46445
imp 46446 89
imp 1247 46447
imp 46440 46448
all 46449
spec 1236 127 46310
spec 46450 17 46451
spec 46432 0 46452
+ 255 70
= 46250 46454
imp 46455 89
all 46456
imp 46457 89
imp 46458 89
all 46459
imp 46460 89
spec 46329 127 46331
= 70 650
imp 46463 89
all 46464
imp 46465 89
= 45346 29513
imp 46467 89
all 46468
imp 46469 89
imp 46470 89
all 46471
imp 46472 89
imp 46473 46283
imp 46466 46474
= 493 405
imp 46476 89
all 46477
imp 46478 89
imp 28749 1247
imp 46479 46480
all 46481
spec 1267 142 46346
spec 46482 17 46483
spec 46475 127 46484
mp 1276 46485 4045
= 29815 2845
imp 46487 89
all 46488
imp 46489 89
imp 46490 89
all 46491
imp 46492 89
imp 29520 46493
spec 34636 127 34637
spec 46494 17 46495
mp 2838 46496 4045
mp 45343 46486 46497
mp 46461 46462 46498
mp 46415 46453 46499
mp 1145 46367 4045
mp 46257 46500 46501
mp 46407 46408 46502
mp 1149 46399 46503
mp 1276 46504 4045
intro 46505
intro 46506
gen 46507
mp 1287 46378 46508
intro 46509
mp 1290 46377 46510
intro 46511
intro 46512
intro 46513
gen 46514
gen 46515
gen 46516
gen 46517
mp 1299 46238 46518
intro 46519
+ 17 34744
= 46521 1195
imp 46522 89
all 46523
imp 46524 89
spec 29868 0 4045
+ 5 34752
= 46527 46240
spec 46523 1 4045
= 46521 1
= 163 1
+ 0 163
= 1 46532
= 46532 1
+ 0 25924
spec 3 25924 4045
= 46532 2
refl 46240
law 46538
subst 46537 70 25924 40804 46539
subst 46534 46535 25924 46536 46540
subst 46533 46240 25924 46541 46539
subst 46531 25924 46240 46542 40804
subst 44458 70 5 4045 44460
subst 1349 70 46240 46543 46544
= 46521 25
refl 46527
law 46547
subst 46546 34752 0 34778 46548
subst 46530 34572 5 34578 46549
subst 46530 5 46240 46545 46550
mp 46528 46529 46551
intro 46552
mp 46525 46526 46553
intro 46554
mp 29870 4045 46555
intro 46556
gen 46557
mp 504 4045 46558
intro 46559
dne 46560
intro 46561
gen 46562
gen 46563
mp 1272 46520 46564
intro 46565
+ 142 2384
= 45346 46567
imp 46568 89
all 46569
imp 46570 89
imp 46571 89
all 46572
imp 46573 89
+ 255 2938
= 25499 46575
imp 46576 89
all 46577
imp 46578 89
imp 46579 89
all 46580
imp 46581 89
* 405 1301
+ 255 46583
= 46584 46567
imp 46585 89
all 46586
imp 46587 89
spec 46580 69 4045
* 650 69
+ 142 46590
* 650 70
+ 127 46592
= 46591 46593
spec 46586 70 4045
= 46584 1
* 29300 5
+ 142 46597
* 29317 17
+ 255 46599
= 46600 1
+ 127 44712
* 29317 5
+ 142 46603
= 46604 1
* 1 29404
+ 46606 127
* 405 163
+ 142 46608
= 1 46609
= 46609 1
+ 127 46606
spec 29356 46606 29357
= 46609 143
= 46608 1
* 650 25924
* 405 39400
= 46617 1
* 1 29300
* 5 29317
= 46620 59
spec 25907 17 25908
refl 46619
law 46623
subst 46621 29300 29404 46622 46624
* 25913 17
spec 25918 17 25920
* 2372 17
* 2382 127
= 46629 23765
refl 46628
law 46631
subst 46630 2372 25913 25926 46632
= 1 46629
spec 25933 17 25939
subst 46634 46628 46616 46635 46632
subst 46618 46628 46626 46633 46636
subst 46618 46626 46619 46627 46637
subst 46618 46619 46606 46625 46638
= 46608 2384
refl 46592
law 46641
subst 46640 70 25924 40804 46642
subst 46615 46616 46606 46639 46643
refl 46593
law 46645
subst 46614 46592 46606 46644 46646
subst 46611 46612 46607 46613 46647
subst 46610 46593 46607 46648 46646
= 46604 143
= 46603 1
* 29404 1
* 39145 5
= 46653 1
* 17 25913
* 127 25915
= 46656 1
* 25924 650
spec 40798 650 40799
* 70 650
* 163 405
= 46661 25906
refl 46660
law 46663
subst 46662 70 25924 40804 46664
= 1 46661
spec 25976 650 40809
subst 46666 46660 46655 46667 46664
subst 46657 46660 46658 46665 46668
subst 46657 46658 46606 46659 46669
* 17 2372
* 127 2382
= 46672 493
refl 46671
law 46674
subst 46673 2372 25913 25926 46675
* 39145 1
* 127 2384
= 46677 46678
spec 39644 650 39645
spec 46679 1 46680
subst 46654 46671 46655 46676 46681
subst 46654 46655 46606 46670 46682
= 46603 64
refl 44712
law 46685
subst 46684 29300 29404 46622 46686
subst 46651 46652 46606 46683 46687
refl 46602
law 46689
subst 46650 44712 46606 46688 46690
subst 46605 46612 46607 46613 46691
subst 46605 46607 46593 46649 46692
+ 142 64
= 29312 46694
= 1 29317
refl 29300
law 46697
subst 46696 29300 255 4045 46698
subst 46695 255 29300 46699 29364
subst 29353 46602 46593 46693 46700
subst 29442 1209 46593 46701 4045
+ 255 25924
= 46600 46703
refl 46598
law 46705
subst 46704 29300 255 4045 46706
subst 46601 1207 46593 46702 46707
* 5 29404
+ 46709 142
= 1 46600
+ 142 46709
spec 29421 46709 29422
= 46600 1974
= 46599 1
* 29404 5
* 39145 17
= 46717 1
* 17 25894
* 127 25955
= 46720 1
* 25900 650
spec 40818 650 40819
* 69 650
* 1301 405
= 46725 25906
refl 46724
law 46727
subst 46726 69 25900 34764 46728
= 1 46725
spec 41091 650 41092
subst 46730 46724 46719 46731 46728
subst 46721 46724 46722 46729 46732
subst 46721 46722 46709 46723 46733
* 17 2370
* 127 25289
= 46736 493
refl 46735
law 46738
subst 46737 2370 25894 25909 46739
spec 46679 5 46680
subst 46718 46735 46719 46740 46741
subst 46718 46719 46709 46734 46742
= 46599 25924
refl 46597
law 46745
subst 46744 29300 29404 46622 46746
subst 46715 46716 46709 46743 46747
subst 46714 46597 46709 46748 46706
subst 46601 46712 46710 46713 46749
subst 46711 46598 46710 46750 46706
= 46584 1974
= 46583 1
* 650 25900
* 405 1487
= 46755 1
* 5 29300
* 17 29317
= 46758 70
refl 46757
law 46760
subst 46759 29300 29404 46622 46761
* 25894 17
spec 25992 17 25993
* 2370 17
* 25289 127
= 46766 23765
refl 46765
law 46768
subst 46767 2370 25894 25909 46769
= 1 46766
* 405 70
= 25290 46772
spec 25937 5 25938
spec 46773 17 46774
subst 46771 46765 46754 46775 46769
subst 46756 46765 46763 46770 46776
subst 46756 46763 46757 46764 46777
subst 46756 46757 46709 46762 46778
= 46583 2384
refl 46590
law 46781
subst 46780 69 25900 34764 46782
subst 46753 46754 46709 46779 46783
refl 46591
law 46785
subst 46752 46590 46709 46784 46786
subst 46596 46712 46710 46713 46787
subst 46596 46710 46598 46751 46788
subst 46596 46598 46593 46708 46789
mp 46594 46595 46790
intro 46791
mp 46588 46589 46792
intro 46793
mp 46582 4045 46794
intro 46795
gen 46796
mp 1212 4045 46797
intro 46798
dne 46799
mp 46574 4045 46800
intro 46801
gen 46802
mp 1215 4045 46803
intro 46804
dne 46805
mp 29879 4045 46806
intro 46807
gen 46808
mp 1262 4045 46809
intro 46810
dne 46811
intro 46812
intro 46813
gen 46814
gen 46815
gen 46816
gen 46817
mp 1269 46566 46818
intro 46819
spec 45341 1 4045
= 1240 1239
spec 29781 5 4045
+ 142 44705
= 1 46824
refl 1239
law 46826
subst 46825 1239 1240 4045 46827
mp 46822 46823 46828
intro 46829
mp 29783 46821 46830
intro 46831
mp 45343 4045 46832
intro 46833
gen 46834
mp 1243 4045 46835
intro 46836
dne 46837
mp 29786 4045 46838
intro 46839
gen 46840
mp 1246 4045 46841
intro 46842
dne 46843
intro 46844
gen 46845
gen 46846
gen 46847
mp 1259 46820 46848
intro 46849
= 2920 46567
imp 46851 89
all 46852
imp 46853 89
imp 46854 89
all 46855
imp 46856 89
= 28689 46575
imp 46858 89
all 46859
imp 46860 89
imp 46861 89
all 46862
imp 46863 89
+ 650 8799
= 29105 46865
imp 46866 89
all 46867
imp 46868 89
imp 46869 89
all 46870
imp 46871 89
* 412 148
+ 405 46873
= 46874 46575
imp 46875 89
all 46876
imp 46877 89
spec 46870 150 4045
* 405 150
+ 650 46880
* 405 25
+ 142 46882
= 46881 46883
spec 46876 25 4045
= 46874 1
+ 29318 2382
* 412 142
+ 405 46888
* 412 17
+ 46889 46890
= 46891 1
+ 255 25289
+ 46893 2382
+ 650 34649
+ 46895 46890
= 46896 1
+ 45346 25289
+ 650 46890
+ 46899 34649
= 46900 1
+ 46567 25289
+ 255 2936
+ 46903 34649
= 46904 1
+ 25955 142
+ 25906 46906
* 412 150
+ 255 46908
= 1 46909
= 46909 1
+ 25906 25955
+ 142 46912
* 127 412
+ 4079 46914
+ 255 46915
= 46916 1
+ 142 25955
+ 25906 46918
+ 255 46914
+ 4079 46920
+ 4079 1
= 46921 46922
spec 29421 25955 29422
refl 46919
law 46925
subst 46923 46918 46906 46924 46926
+ 255 46922
+ 4079 1974
= 46928 46929
+ 650 8
+ 5 21113
= 46931 46932
all 46933
spec 34 142 4045
spec 46934 25906 46935
spec 46930 25955 46936
subst 46917 46919 46907 46927 46937
= 46909 1974
= 46908 1
* 405 42
+ 5 127
* 412 46942
= 46943 1
+ 2384 25289
+ 2936 34649
= 46946 1
+ 25906 25289
+ 4079 34649
= 46949 46922
= 2938 19267
spec 66 405 4045
spec 46951 17 46952
refl 46948
law 46954
subst 46950 25289 25955 46953 46955
+ 1 34649
= 46946 46957
spec 46951 1 46952
refl 46945
law 46960
subst 46958 2384 25906 46959 46961
subst 46947 46948 46912 46956 46962
* 412 8
+ 2936 2938
= 46964 46965
* 477 8
+ 8792 8799
= 46967 46968
all 46969
spec 74 405 4045
spec 46970 1 46971
spec 46966 17 46972
subst 46944 46945 46912 46963 46973
= 46908 2938
spec 34540 1 34541
refl 46882
law 46977
subst 46975 25 42 46976 46978
subst 46940 46941 46912 46974 46979
refl 46883
law 46981
subst 46939 46882 46912 46980 46982
subst 46911 46913 46907 46938 46983
subst 46910 46883 46907 46984 46982
+ 25906 142
+ 46986 25955
+ 4079 255
+ 46988 46914
= 46989 1
+ 46988 1
= 46991 46929
* 17 477
+ 46993 5
+ 46994 1
+ 46993 8
= 46995 46996
all 46997
spec 23 25906 4045
spec 46998 142 46999
spec 46992 25955 47000
subst 46990 46919 46907 46927 47001
+ 46986 25289
+ 46988 34649
= 47004 46991
refl 47003
law 47006
subst 47005 25289 25955 46953 47007
= 46904 46957
= 46903 1
+ 142 25906
spec 29421 25906 29422
= 46903 1974
refl 46567
law 47014
subst 47013 2384 25906 46959 47015
subst 47010 47011 46986 47012 47016
refl 46902
law 47018
subst 47009 46567 46986 47017 47019
subst 46905 47003 46987 47008 47020
subst 46905 46987 46907 47002 47021
subst 46905 46907 46883 46985 47022
= 46900 46957
refl 46898
law 47025
subst 47024 45346 46567 4045 47026
subst 46901 46902 46883 47023 47027
+ 25955 255
+ 25915 47029
= 1 46900
+ 25915 255
+ 47032 25955
* 17 412
+ 47034 650
+ 47035 46914
= 47036 1
+ 255 25955
+ 25915 47038
+ 650 46914
+ 47034 47040
+ 47034 1
= 47041 47042
spec 38905 25955 38906
refl 47039
law 47045
subst 47043 47038 47029 47044 47046
+ 47035 1
+ 47034 21113
= 47048 47049
+ 8109 5
+ 47051 1
+ 8109 8
= 47052 47053
all 47054
spec 23 25915 4045
spec 47055 255 47056
spec 47050 25955 47057
subst 47037 47039 47030 47047 47058
+ 47032 25289
+ 47035 34649
= 47061 47048
refl 47060
law 47063
subst 47062 25289 25955 46953 47064
= 46899 1
+ 255 25915
spec 38905 25915 38906
= 46899 21113
spec 46951 5 46952
refl 45346
law 47071
subst 47069 2382 25915 47070 47072
subst 47066 47067 47032 47068 47073
subst 47024 45346 47032 47074 47026
subst 46901 47060 47033 47065 47075
subst 46901 47033 47030 47059 47076
subst 47031 46898 47030 47077 47026
+ 47029 25915
+ 46914 650
+ 47080 47034
= 47081 1
+ 25955 47032
+ 46914 47042
+ 46914 1
+ 47034 47085
= 47084 47086
+ 8092 8
+ 8092 1
+ 5 47089
= 47088 47090
all 47091
spec 34 25955 4045
spec 47092 25915 47093
spec 47087 255 47094
+ 25955 47067
+ 650 47034
+ 46914 47097
= 47098 47085
refl 47096
law 47100
subst 47099 47067 47032 47068 47101
+ 47080 1
+ 46914 21113
= 47103 47104
+ 8092 5
+ 47106 1
= 47107 47088
all 47108
spec 23 25955 4045
spec 47109 255 47110
spec 47105 25915 47111
subst 47082 47096 47083 47102 47112
subst 47082 47083 47030 47095 47113
+ 47029 2382
+ 47080 46890
= 47116 47103
refl 47115
law 47118
subst 47117 2382 25915 47070 47119
+ 1 46890
= 46896 47121
= 46895 1
= 46895 21113
refl 46893
law 47125
subst 47124 25289 25955 46953 47126
subst 47123 47038 47029 47044 47127
refl 46894
law 47129
subst 47122 46893 47029 47128 47130
subst 46897 47115 47079 47120 47131
subst 46897 47079 47030 47114 47132
subst 46897 47030 46898 47078 47133
subst 46897 46898 46883 47028 47134
= 46891 47121
refl 46887
law 47137
subst 47136 29318 46893 4045 47138
subst 46892 46894 46883 47135 47139
+ 39145 650
+ 25915 47141
= 1 46891
+ 47141 25915
* 142 412
+ 47145 405
+ 47146 47034
= 47147 1
+ 25915 650
+ 39145 47149
+ 47145 47042
+ 47145 1
+ 47034 47152
= 47151 47153
* 255 477
+ 47155 8
+ 47155 1
+ 5 47157
= 47156 47158
all 47159
spec 34 39145 4045
spec 47160 25915 47161
spec 47154 650 47162
+ 650 25915
+ 39145 47164
+ 405 47034
+ 47145 47166
= 47167 47152
+ 1 405
= 2015 47169
spec 15 650 4045
spec 47170 25915 47171
refl 47165
law 47173
subst 47168 47164 47149 47172 47174
+ 47146 1
+ 47145 2015
= 47176 47177
+ 47155 5
+ 47179 1
= 47180 47156
all 47181
spec 23 39145 4045
spec 47182 650 47183
spec 47178 25915 47184
subst 47148 47165 47150 47175 47185
subst 47148 47150 47142 47163 47186
+ 47141 2382
+ 47146 46890
= 47189 47176
refl 47188
law 47191
subst 47190 2382 25915 47070 47192
= 46889 1
+ 650 39145
spec 47170 39145 47171
= 46889 2015
spec 46951 127 46952
refl 29318
law 47199
subst 47197 29317 39145 47198 47200
subst 47194 47195 47141 47196 47201
subst 47136 29318 47141 47202 47138
subst 46892 47188 47144 47193 47203
subst 46892 47144 47142 47187 47204
subst 47143 46887 47142 47205 47138
+ 25915 39145
+ 650 47207
+ 47034 47145
+ 405 47209
= 47210 1
+ 25915 47195
+ 405 47145
+ 47034 47213
= 47214 47042
refl 47212
law 47216
subst 47215 47195 47141 47196 47217
+ 405 47042
+ 47034 2015
= 47219 47220
+ 412 8
+ 5 3151
= 47222 47223
all 47224
spec 34 650 4045
spec 47225 25915 47226
spec 47221 39145 47227
subst 47211 47212 47142 47218 47228
= 46874 2015
= 46873 1
* 405 46942
* 412 2901
= 47233 1
+ 2382 29317
+ 46890 46888
= 47236 1
+ 25915 29317
+ 47034 46888
= 47239 47042
refl 47238
law 47241
subst 47240 29317 39145 47198 47242
+ 1 46888
= 47236 47244
refl 47235
law 47246
subst 47245 2382 25915 47070 47247
subst 47237 47238 47207 47243 47248
* 412 25
+ 46890 2938
= 47250 47251
spec 46970 5 46971
spec 47252 127 47253
subst 47234 47235 47207 47249 47254
= 46873 2938
spec 29356 5 29357
refl 46880
law 47258
subst 47256 150 46942 47257 47259
subst 47231 47232 47207 47255 47260
refl 46881
law 47262
subst 47230 46880 47207 47261 47263
subst 46886 47208 47142 47229 47264
subst 46886 47142 46887 47206 47265
subst 46886 46887 46883 47140 47266
mp 46884 46885 47267
intro 47268
mp 46878 46879 47269
intro 47270
mp 46872 4045 47271
intro 47272
gen 47273
mp 46570 4045 47274
intro 47275
dne 47276
mp 46864 4045 47277
intro 47278
gen 47279
mp 46573 4045 47280
intro 47281
dne 47282
mp 46857 4045 47283
intro 47284
gen 47285
mp 1212 4045 47286
intro 47287
dne 47288
mp 29944 4045 47289
intro 47290
gen 47291
mp 1215 4045 47292
intro 47293
dne 47294
intro 47295
intro 47296
gen 47297
gen 47298
gen 47299
gen 47300
mp 1238 46850 47301
intro 47302
+ 127 161
= 512 47304
imp 47305 89
all 47306
imp 47307 89
= 512 161
imp 47309 89
all 47310
imp 47311 89
= 1208 29171
imp 47313 89
all 47314
imp 47315 89
imp 47316 2842
imp 1651 47317
= 2372 18
imp 47319 89
all 47320
imp 47321 89
imp 47322 34430
imp 2933 47323
all 47324
spec 1192 127 4045
spec 47325 17 47326
spec 47318 163 47327
= 163 163
spec 47310 5 4045
refl 163
law 47331
mp 47329 47330 47332
intro 47333
mp 47312 47328 47334
= 493 1194
spec 47306 1 4045
= 510 1
= 1 47304
refl 1194
law 47340
subst 47339 1194 1195 4045 47341
+ 0 510
= 1 47343
= 47343 1
+ 0 23765
spec 3 23765 4045
= 47343 2
refl 1195
law 47349
subst 47348 493 23765 40290 47350
subst 47345 47346 23765 47347 47351
subst 47344 1195 23765 47352 47350
subst 47338 23765 1195 47353 40290
subst 47338 1195 1194 47342 47354
mp 47336 47337 47355
intro 47356
mp 47308 47335 47357
mp 1263 4045 47358
intro 47359
gen 47360
mp 1198 4045 47361
intro 47362
dne 47363
mp 1175 4045 47364
intro 47365
gen 47366
mp 1201 4045 47367
intro 47368
dne 47369
intro 47370
gen 47371
gen 47372
mp 1205 47303 47373
intro 47374
= 493 38753
imp 47376 89
all 47377
imp 47378 89
= 512 18
imp 47380 89
all 47381
imp 47382 89
imp 47383 22438
imp 43529 47384
= 1208 18
imp 47386 89
all 47387
imp 47388 89
imp 47389 1651
imp 43565 47390
all 47391
spec 1187 17 4045
spec 47392 1 47393
spec 47385 5 47394
mp 1183 47395 4045
subst 22438 8 13 39001 4045
mp 47379 47396 47397
intro 47398
intro 47399
gen 47400
gen 47401
gen 47402
mp 1193 47375 47403
intro 47404
= 512 34692
imp 47406 89
all 47407
+ 142 127
+ 47409 1
= 47410 142
imp 47411 89
all 47412
imp 47413 89
spec 102 142 4045
subst 2933 0 17 46220 47415
intro 47416
= 128 0
imp 47418 89
all 47419
imp 47420 89
spec 1046 17 4045
+ 0 142
= 29382 47423
imp 47424 89
all 47425
imp 47426 89
+ 0 5
= 29385 47428
imp 47429 89
all 47430
imp 47431 89
imp 47432 30092
+ 1825 1
= 47434 18
imp 47435 89
all 47436
imp 47437 89
imp 47438 21060
all 47439
spec 181 17 4045
spec 47440 0 47441
spec 47433 127 47442
= 47410 47423
imp 47444 89
all 47445
imp 47446 89
= 29382 47409
imp 47448 89
all 47449
imp 47450 89
+ 142 255
+ 47452 1
+ 255 142
= 47453 47454
imp 47455 89
all 47456
imp 47457 89
+ 47454 1
= 47459 5
imp 47460 89
all 47461
imp 47462 89
= 47453 5
imp 47464 89
all 47465
imp 47466 89
imp 47463 47467
imp 47458 47468
+ 0 127
+ 255 650
+ 47471 1
= 47472 17
imp 47473 89
all 47474
imp 47475 89
= 47472 5
imp 47477 89
all 47478
imp 47479 89
imp 123 47480
imp 47476 47481
all 47482
spec 140 2903 4045
spec 47483 34692 47484
spec 47469 47470 47485
= 2903 34692
= 29332 1
imp 47488 47467
spec 125 2903 4045
spec 47489 34692 47490
= 1 47409
spec 29356 17 29357
refl 34692
law 47494
subst 47492 34692 2903 47493 47495
mp 47487 47491 47496
mp 47451 47486 47497
= 143 47423
imp 47499 89
all 47500
imp 47501 89
= 47459 255
imp 47503 89
all 47504
imp 47505 89
imp 21090 47463
imp 47506 47507
+ 650 255
+ 47509 1
= 47510 17
imp 47511 89
all 47512
imp 47513 89
= 47510 5
imp 47515 89
all 47516
imp 47517 89
imp 123 47518
imp 47514 47519
all 47520
spec 140 34692 4045
spec 47521 127 47522
spec 47508 47470 47523
mp 47414 47524 4045
= 127 47470
spec 38322 47470 38323
= 1 47423
spec 3 127 4045
refl 47470
law 47530
subst 47528 47470 127 47529 47531
mp 47526 47527 47532
mp 47502 47525 47533
mp 47447 47498 47534
mp 47427 47443 47535
mp 47421 47422 47536
mp 506 47417 47537
intro 47538
= 45729 142
imp 47540 89
all 47541
imp 47542 89
= 47410 1206
imp 47544 89
all 47545
imp 47546 89
= 47459 29300
imp 47548 89
all 47549
imp 47550 89
+ 29300 1
= 47552 5
imp 47553 89
all 47554
imp 47555 89
imp 47556 47463
imp 47551 47557
spec 47521 512 47522
spec 47558 127 47559
= 34692 512
= 47409 1
imp 47562 47463
spec 125 34692 4045
spec 47563 512 47564
= 1 1206
refl 512
law 47567
subst 47566 512 34692 4045 47568
mp 47561 47565 47569
mp 47547 47560 47570
= 45526 142
imp 47572 89
all 47573
imp 47574 89
= 45729 44705
imp 47576 89
all 47577
imp 47578 89
* 650 127
= 47552 47580
imp 47581 89
all 47582
imp 47583 89
+ 47580 1
= 47585 5
imp 47586 89
all 47587
imp 47588 89
imp 47589 47556
imp 47584 47590
+ 29317 1
= 47592 17
imp 47593 89
all 47594
imp 47595 89
= 47592 5
imp 47597 89
all 47598
imp 47599 89
imp 123 47600
imp 47596 47601
all 47602
spec 140 512 4045
spec 47603 510 47604
spec 47591 127 47605
= 1974 255
imp 47607 89
all 47608
imp 47609 89
= 21113 650
imp 47611 89
all 47612
imp 47613 89
= 47552 2370
imp 47615 89
all 47616
imp 47617 89
imp 123 47618
imp 47614 47619
= 2015 405
imp 47621 89
all 47622
imp 47623 89
+ 25289 1
= 47625 2382
imp 47626 89
all 47627
imp 47628 89
imp 123 47629
imp 47624 47630
all 47631
+ 46890 1
= 47633 163
imp 47634 89
all 47635
imp 47636 89
imp 123 47637
imp 3155 47638
all 47639
all 47640
spec 172 142 4045
spec 47641 142 47642
spec 47632 1 47643
spec 47620 5 47644
spec 107 142 4045
mp 47610 47645 47646
imp 1709 1705
spec 221 5 4045
spec 47648 1 47649
mp 215 47650 4045
mp 219 47647 47651
mp 47579 47606 47652
= 510 127
= 44705 1
imp 47655 47589
spec 125 510 4045
spec 47656 127 47657
mp 47654 47658 4045
mp 47575 47653 47659
mp 47543 47571 47660
mp 47414 47539 47661
mp 2869 4045 47662
intro 47663
spec 43829 1 4045
= 2330 47409
= 39269 29355
= 2370 142
imp 47667 47668
+ 1 25289
= 47670 13
= 25289 5
imp 47671 47672
all 47673
spec 46 1208 4045
spec 47674 127 47675
spec 47669 142 47676
= 2371 1
+ 44705 1208
+ 47580 2370
= 47680 1
* 255 25
* 650 150
= 47683 1
= 47683 2372
refl 47682
law 47686
subst 47685 25 5 4045 47687
subst 47684 1206 47409 4045 47688
= 1 47683
* 650 128
+ 47580 2372
= 47691 47692
* 405 8
+ 2382 2384
= 47694 47695
all 47696
spec 74 255 4045
spec 47697 17 47698
spec 47693 1 47699
subst 47690 47682 47679 47700 47687
subst 47681 47682 47409 47689 47701
= 2371 39269
= 1 47580
refl 44705
law 47705
subst 47704 44705 142 4045 47706
refl 2330
law 47708
subst 47703 142 44705 47707 47709
subst 47678 47679 47409 47702 47710
mp 47666 47677 47711
mp 2866 47665 47712
intro 47713
mp 43831 4045 47714
intro 47715
gen 47716
mp 122 4045 47717
intro 47718
dne 47719
mp 2869 4045 47720
intro 47721
mp 215 47664 47722
intro 47723
dne 47724
mp 2869 4045 47725
intro 47726
gen 47727
mp 47408 4045 47728
intro 47729
dne 47730
mp 43529 4045 47731
intro 47732
gen 47733
mp 1174 4045 47734
intro 47735
dne 47736
intro 47737
intro 47738
gen 47739
gen 47740
gen 47741
mp 1188 47405 47742
intro 47743
mp 1155 4045 4045
intro 47745
intro 47746
mp 1157 4045 47747
intro 47748
dne 47749
mp 753 4045 4045
intro 47751
intro 47752
mp 1154 47750 47753
intro 47754
dne 47755
mp 753 4045 47756
mp 1157 4045 46370
intro 47758
dne 47759
mp 1145 4045 47760
imp 1149 1145
imp 1276 47762
all 47763
imp 47764 89
imp 43042 47765
imp 47766 89
imp 47767 89
imp 44472 47768
mp 47767 4045 4045
intro 47770
intro 47771
mp 47769 4045 47772
intro 47773
dne 47774
mp 47764 4045 4045
intro 47776
intro 47777
mp 47766 47775 47778
intro 47779
dne 47780
spec 47763 1 47781
mp 1149 47782 4045
mp 1145 47783 4045
intro 47784
intro 47785
gen 47786
mp 1161 47761 47787
intro 47788
mp 1164 47757 47789
intro 47790
intro 47791
gen 47792
gen 47793
gen 47794
mp 1171 47744 47795
intro 47796
+ 34569 1
= 47798 34565
imp 47799 89
all 47800
imp 47801 89
= 29385 18
imp 47803 89
all 47804
imp 47805 89
imp 47806 35911
all 47807
spec 181 5 4045
spec 47808 1 47809
spec 179 51 47810
= 184 34565
imp 47812 89
all 47813
imp 47814 89
= 47798 183
imp 47816 89
all 47817
imp 47818 89
+ 39756 1
= 47820 276
imp 47821 89
all 47822
imp 47823 89
= 47820 5
imp 47825 89
all 47826
imp 47827 89
imp 3361 47828
imp 47824 47829
+ 38967 1
= 47831 17
imp 47832 89
all 47833
imp 47834 89
= 47831 5
imp 47836 89
all 47837
imp 47838 89
imp 123 47839
imp 47835 47840
all 47841
spec 140 34565 4045
spec 47842 6 47843
spec 47830 35075 47844
= 34565 6
imp 34571 47828
spec 125 34565 4045
spec 47847 6 47848
refl 6
law 47850
subst 1979 6 34534 34588 47851
subst 34571 34534 6 47852 34568
mp 47846 47849 47853
mp 47819 47845 47854
= 7 34565
imp 47856 89
all 47857
imp 47858 89
imp 201 3361
imp 45926 47860
spec 21370 208 21371
spec 47861 35075 47862
mp 188 47863 4045
= 208 35075
imp 41295 201
spec 125 208 4045
spec 47866 35075 47867
subst 41298 35075 583 41297 41312
subst 41295 583 35075 47869 41314
mp 47865 47868 47870
mp 47859 47864 47871
mp 47815 47855 47872
mp 47802 47811 47873
intro 47874
gen 47875
gen 47876
mp 1141 47797 47877
intro 47878
imp 1110 89
all 47880
imp 47881 89
imp 45523 89
all 47883
imp 47884 89
spec 47883 1 4045
imp 1306 45523
imp 1347 45549
all 47888
imp 45641 45575
all 47890
all 47891
spec 1114 127 4045
spec 47892 17 47893
spec 47889 5 47894
spec 47887 1 47895
mp 1083 47896 4045
mp 1110 47886 47897
intro 47898
mp 47885 4045 47899
intro 47900
gen 47901
mp 1085 4045 47902
intro 47903
dne 47904
mp 47882 4045 47905
intro 47906
gen 47907
mp 1088 46133 47908
intro 47909
dne 47910
mp 1136 4045 47911
intro 47912
imp 206 26582
+ 59 17
= 47915 17
imp 47916 89
all 47917
imp 47918 89
imp 47919 89
imp 201 47920
imp 47921 89
imp 587 47922
imp 47923 89
imp 47914 47924
imp 47925 89
spec 1134 5 4045
mp 47914 4045 26635
mp 47923 47928 46193
intro 47929
mp 47926 47927 47930
intro 47931
mp 1136 4045 47932
intro 47933
mp 207 47913 47934
intro 47935
dne 47936
gen 47937
gen 47938
mp 1138 47879 47939
intro 47940
mp 1094 4045 46224
mp 1078 4045 46217
spec 1101 5 4045
mp 1082 4045 45656
intro 47945
dne 47946
mp 1080 47944 47947
intro 47948
mp 1103 47943 47949
intro 47950
intro 47951
mp 1107 47942 47952
intro 47953
intro 47954
gen 47955
gen 47956
gen 47957
gen 47958
mp 1115 47941 47959
intro 47960
imp 45439 89
all 47962
imp 47963 89
imp 45452 89
all 47965
imp 47966 89
+ 42040 5
= 47968 142
imp 47969 89
all 47970
imp 47971 89
imp 47972 89
imp 21242 47973
imp 47974 89
imp 47975 89
all 47976
spec 1073 1 4045
spec 1072 17 47978
+ 814 1
= 47980 255
imp 47981 89
imp 8236 47982
imp 47983 89
imp 47984 89
all 47985
imp 47986 89
imp 47987 89
all 47988
imp 47989 89
+ 261 1
= 47991 650
imp 47992 89
imp 609 47993
imp 47994 89
imp 47995 89
all 47996
imp 47997 89
imp 47998 89
all 47999
imp 48000 89
spec 47999 1 4045
imp 280 47970
imp 48003 89
spec 47985 5 4045
mp 280 4045 4045
mp 47969 48006 4045
intro 48007
mp 48004 48005 48008
intro 48009
mp 47987 48002 48010
intro 48011
mp 48001 4045 48012
intro 48013
gen 48014
mp 47971 4045 48015
intro 48016
dne 48017
intro 48018
mp 47972 4045 4045
intro 48020
intro 48021
mp 47974 4045 48022
intro 48023
dne 48024
mp 47972 48019 48025
intro 48026
mp 21242 4045 4045
intro 48028
intro 48029
mp 47974 4045 48030
intro 48031
dne 48032
mp 21242 48027 48033
intro 48034
mp 47975 48035 4045
mp 47990 4045 48036
intro 48037
gen 48038
mp 47977 47979 48039
intro 48040
dne 48041
subst 47967 208 5 42056 48042
mp 47964 4045 48043
intro 48044
gen 48045
mp 211 42039 48046
intro 48047
dne 48048
intro 48049
gen 48050
gen 48051
mp 1092 47961 48052
intro 48053
= 294 183
imp 48055 89
all 48056
imp 48057 89
imp 48058 89
imp 293 48059
imp 48060 89
imp 48061 89
all 48062
imp 48063 89
imp 1072 48064
all 48065
= 47968 0
imp 48067 89
all 48068
imp 48069 89
imp 48070 89
imp 21242 48071
imp 48072 89
imp 48073 89
all 48074
imp 48075 89
ind 1072
+ 58 0
= 48078 0
imp 48079 89
all 48080
imp 48081 89
imp 48082 89
imp 1061 48083
imp 48084 89
spec 48074 0 4045
* 208 0
+ 48087 0
= 48088 0
spec 48080 0 4045
* 6 0
+ 48091 0
= 48092 1
mul0 208
law 48094
add0 48087
law 48096
subst 48093 48087 0 48095 48097
mp 48089 48090 48098
intro 48099
mp 48082 42968 48100
intro 48101
mp 48085 48086 48102
intro 48103
mp 48076 48077 48104
+ 264 5
= 48106 276
imp 48107 89
all 48108
imp 48109 89
imp 48110 89
imp 8236 48111
imp 48112 89
imp 48113 89
all 48114
imp 48115 89
mp 1066 4045 4045
intro 48117
intro 48118
mp 1068 4045 48119
intro 48120
dne 48121
+ 41440 5
= 48123 253
imp 48124 89
all 48125
imp 48126 89
imp 48127 89
imp 609 48128
imp 48129 89
imp 48130 89
all 48131
imp 48132 89
= 6 276
imp 48134 89
+ 4082 1
= 48136 253
imp 48137 89
all 48138
imp 48139 89
+ 264 183
= 48141 276
imp 48142 89
all 48143
imp 48144 89
imp 48145 89
imp 48140 48146
imp 48147 89
spec 48131 6 4045
imp 34564 89
= 21263 5
imp 48151 89
all 48152
imp 48153 89
imp 48150 48154
imp 3361 48155
spec 225 6 4045
spec 48156 276 48157
mp 3376 48158 4045
mp 48135 48159 4045
mp 48140 4045 48160
+ 281 6
= 48162 183
spec 48143 1 4045
+ 261 183
= 48165 1
s 294
+ 261 17
s 48168
= 48169 208
refl 48167
law 48171
subst 48170 294 17 4045 48172
addS 281 5
law 48174
subst 48166 48167 183 48173 48175
mp 48163 48164 48176
intro 48177
mp 48145 48161 48178
intro 48179
mp 48148 48149 48180
intro 48181
mp 48133 4045 48182
intro 48183
+ 264 0
= 48185 276
imp 48186 89
all 48187
imp 48188 89
imp 48189 89
imp 38339 48190
imp 48191 89
spec 48131 0 4045
spec 1061 127 4045
mp 38339 4045 48194
* 276 208
+ 48196 0
= 48197 183
spec 48187 208 4045
* 253 6
+ 48200 0
= 48201 1
+ 281 276
+ 261 253
= 48204 1
+ 64 1
+ 64 183
= 48206 48207
subst 1979 6 276 4045 47851
refl 276
law 48210
subst 35957 276 6 48209 48211
+ 58 6
refl 48213
law 48214
subst 48208 6 276 48212 48215
subst 48205 48162 183 48176 48216
mulS 276 1
law 48218
add0 48196
law 48220
subst 48202 48196 48203 48219 48221
subst 48202 48203 183 48217 48222
mp 48198 48199 48223
intro 48224
mp 48189 48195 48225
intro 48226
mp 48192 48193 48227
intro 48228
mp 48133 4045 48229
intro 48230
mp 48135 48184 48231
intro 48232
dne 48233
mp 48133 4045 48234
intro 48235
gen 48236
mp 1065 48122 48237
intro 48238
dne 48239
intro 48240
mp 293 4045 4045
intro 48242
intro 48243
mp 1068 4045 48244
intro 48245
dne 48246
mp 293 48241 48247
mp 48116 4045 48248
intro 48249
gen 48250
mp 1071 4045 48251
intro 48252
dne 48253
intro 48254
gen 48255
mp 48066 48105 48256
gen 48257
mp 1074 48054 48258
intro 48259
gen 46213
mp 1062 48260 48261
intro 48262
mp 102 4045 44817
mp 92 4045 43210
intro 4045
intro 48266
gen 48267
mp 1050 48265 48268
intro 48269
mp 1053 48264 48270
intro 48271
gen 48272
mp 1057 48263 48273
intro 48274
spec 229 1 4045
spec 228 0 48276
mp 1045 48277 4045
mp 112 48278 35109
intro 48279
gen 48280
mp 1047 48275 48281
intro 48282
imp 32922 21596
imp 48284 89
imp 48285 89
imp 33050 48286
imp 48287 89
imp 48288 89
all 48289
imp 48290 89
imp 48291 89
all 48292
imp 48293 89
= 254 3783
imp 48295 89
all 48296
imp 48297 89
+ 3788 142
= 17 48299
imp 48300 89
all 48301
imp 48302 89
imp 48303 89
imp 48298 48304
imp 48305 89
imp 3800 16044
all 48307
imp 48308 89
imp 48306 48309
imp 48310 89
imp 48311 89
imp 387 48312
imp 48313 89
imp 48314 89
all 48315
imp 48316 89
imp 48317 89
all 48318
imp 48319 89
= 477 37989
imp 48321 89
all 48322
imp 48323 89
imp 48324 89
imp 37987 48325
imp 48326 89
imp 48327 546
imp 48328 89
imp 48329 89
all 48330
imp 48331 89
imp 48332 16614
imp 48333 89
imp 48334 89
imp 48320 48335
imp 48336 89
imp 48337 89
all 48338
imp 48339 89
imp 48340 89
all 48341
imp 48342 89
* 651 127
s 48344
= 184 48345
imp 48346 89
all 48347
imp 48348 89
* 1 48345
+ 48350 17
= 142 48351
imp 48352 89
all 48353
imp 48354 89
imp 48355 89
imp 48349 48356
imp 48357 89
* 32961 127
s 48359
= 423 48360
imp 48361 89
all 48362
imp 48363 89
* 1 48360
+ 48365 69
= 142 48366
imp 48367 89
all 48368
imp 48369 89
imp 48370 89
imp 48364 48371
imp 48372 89
imp 48373 89
imp 48332 48374
imp 48375 89
imp 48376 89
imp 48358 48377
imp 48378 89
imp 48379 89
all 48380
imp 48381 89
imp 48382 89
all 48383
spec 904 127 4045
mp 43583 48385 43590
imp 2599 16365
all 48387
imp 48388 89
imp 2595 48389
imp 48390 89
imp 48391 89
imp 387 48392
imp 48393 89
imp 48394 89
all 48395
imp 48396 89
imp 48397 89
all 48398
imp 48399 89
= 7 35580
imp 48401 89
all 48402
imp 48403 89
+ 35585 5
= 671 48405
imp 48406 89
all 48407
imp 48408 89
imp 48409 89
imp 48404 48410
imp 48411 89
imp 48412 887
imp 48413 89
imp 48414 89
all 48415
imp 48416 89
imp 48417 6919
imp 48418 89
imp 48419 89
imp 48400 48420
imp 48421 89
imp 48422 89
all 48423
imp 48424 89
imp 48425 89
all 48426
imp 48427 89
= 254 4950
imp 48429 89
all 48430
imp 48431 89
+ 4955 142
= 17 48433
imp 48434 89
all 48435
imp 48436 89
imp 48437 89
imp 48432 48438
imp 48439 89
imp 4967 21634
all 48441
imp 48442 89
imp 48440 48443
imp 48444 89
imp 48445 89
imp 387 48446
imp 48447 89
imp 48448 89
all 48449
imp 48450 89
imp 48451 89
all 48452
imp 48453 89
imp 34160 2458
imp 48455 89
imp 48456 89
all 48457
imp 48458 89
= 650 59
imp 48460 89
imp 48459 48461
imp 48462 89
imp 48463 89
imp 48454 48464
imp 48465 89
imp 48466 89
all 48467
imp 48468 89
imp 48469 89
all 48470
imp 48471 89
imp 3852 48389
imp 48473 89
imp 48474 89
imp 387 48475
imp 48476 89
imp 48477 89
all 48478
imp 48479 89
imp 48480 89
all 48481
imp 48482 89
= 255 70
imp 48484 89
imp 48417 48485
imp 48486 89
imp 48487 89
imp 48483 48488
imp 48489 89
imp 48490 89
all 48491
imp 48492 89
spec 48470 5 4045
spec 48491 1 4045
= 255 380
imp 48496 89
all 48497
imp 48498 89
imp 48499 89
imp 378 48500
imp 48501 89
= 255 8481
imp 48503 89
all 48504
imp 48505 89
imp 48506 89
imp 8479 48507
imp 48508 89
= 412 432
imp 48510 89
all 48511
imp 48512 89
imp 48513 89
imp 430 48514
imp 48515 89
imp 48516 89
imp 27193 48517
imp 48518 89
imp 48519 89
imp 36954 48520
imp 48521 89
imp 48522 89
all 48523
imp 48524 89
imp 48525 89
all 48526
imp 48527 89
imp 8492 48528
all 48529
imp 48530 89
imp 48509 48531
imp 48532 89
imp 48533 89
imp 48502 48534
imp 48535 89
imp 48536 89
all 48537
imp 48538 89
spec 48318 127 4045
imp 959 33660
imp 48541 89
imp 48542 89
imp 21178 48543
imp 48544 89
imp 48545 89
all 48546
imp 48547 89
imp 48548 89
all 48549
imp 48550 89
imp 670 48551
all 48552
imp 48553 89
imp 48358 48554
imp 48555 89
imp 48556 89
imp 33595 48557
imp 48558 89
spec 48537 17 4045
mp 33595 4045 4045
mp 48358 4045 4045
imp 27193 33698
imp 48563 89
imp 48564 89
imp 33682 48565
imp 48566 89
imp 48567 89
all 48568
imp 48569 89
imp 48570 89
all 48571
imp 48572 89
imp 13125 48573
spec 48574 1 4045
= 2015 3663
imp 48576 89
all 48577
imp 48578 89
imp 37270 201
imp 3658 48580
spec 35104 650 35105
spec 48581 651 48582
mp 670 48583 4045
spec 117 650 4045
mp 48579 48584 48585
mp 32980 48575 48586
intro 48587
gen 48588
mp 48553 48562 48589
intro 48590
mp 48556 48561 48591
intro 48592
mp 48559 48560 48593
intro 48594
mp 48539 48540 48595
intro 48596
mp 48320 4045 48597
mp 48332 4045 4045
= 3426 48360
imp 48600 89
all 48601
imp 48602 89
+ 48365 255
= 142 48604
imp 48605 89
all 48606
imp 48607 89
imp 48608 89
imp 48603 48609
imp 48610 89
* 13106 142
s 48612
= 3717 48613
imp 48614 89
all 48615
imp 48616 89
* 1 48613
+ 48618 650
= 255 48619
imp 48620 89
all 48621
imp 48622 89
imp 48623 89
imp 48617 48624
imp 48625 89
= 7 48613
imp 48627 89
all 48628
imp 48629 89
+ 48618 5
= 255 48631
imp 48632 89
all 48633
imp 48634 89
imp 48635 89
imp 48630 48636
imp 48637 89
imp 48638 22756
imp 48626 48639
* 13336 255
s 48641
= 184 48642
imp 48643 89
all 48644
imp 48645 89
* 1 48642
+ 48647 17
= 650 48648
imp 48649 89
all 48650
imp 48651 89
imp 48652 89
imp 48646 48653
imp 48654 89
= 7 48642
imp 48656 89
all 48657
imp 48658 89
+ 48647 5
= 650 48660
imp 48661 89
all 48662
imp 48663 89
imp 48664 89
imp 48659 48665
imp 48666 89
imp 48667 119
imp 48655 48668
all 48669
spec 36947 256 36968
spec 48670 142 48671
spec 48640 59 48672
mp 48611 48673 4045
mp 48373 48674 4045
mp 16613 48599 48675
intro 48676
mp 48334 48598 48677
intro 48678
mp 48337 48495 48679
intro 48680
mp 48493 48494 48681
intro 48682
intro 48683
mp 48373 4045 4045
intro 48685
intro 48686
mp 48375 4045 48687
intro 48688
dne 48689
mp 48373 48684 48690
intro 48691
intro 48599
intro 48693
mp 48375 4045 48694
intro 48695
dne 48696
mp 48332 48692 48697
intro 48698
mp 48376 4045 4045
intro 48700
intro 48701
mp 48378 4045 48702
intro 48703
dne 48704
mp 48376 48699 48705
intro 48706
intro 48562
intro 48708
mp 48378 4045 48709
intro 48710
dne 48711
mp 48358 48707 48712
intro 48713
mp 48379 48714 4045
mp 48472 4045 48715
intro 48716
gen 48717
mp 48381 4045 48718
intro 48719
dne 48720
mp 48428 4045 48721
intro 48722
gen 48723
mp 48384 48386 48724
intro 48725
dne 48726
intro 48727
mp 905 4045 4045
intro 48729
intro 48730
mp 907 4045 48731
intro 48732
dne 48733
mp 905 48728 48734
intro 48735
mp 605 4045 4045
intro 48737
intro 48738
mp 907 4045 48739
intro 48740
dne 48741
mp 605 48736 48742
intro 48743
mp 908 4045 4045
intro 48745
intro 48746
mp 910 4045 48747
intro 48748
dne 48749
mp 908 48744 48750
intro 48751
mp 910 4045 34340
intro 48753
dne 48754
mp 387 48752 48755
intro 48756
mp 911 48757 4045
mp 48343 4045 48758
intro 48759
gen 48760
mp 913 4045 48761
intro 48762
dne 48763
mp 48294 4045 48764
intro 48765
gen 48766
mp 916 4045 48767
intro 48768
dne 48769
intro 48770
gen 48771
gen 48772
gen 48773
gen 48774
gen 48775
gen 48776
mp 1042 48283 48777
intro 48778
mp 587 42038 46132
imp 280 3387
all 48781
all 48782
= 372 8219
imp 48784 89
all 48785
imp 48786 89
+ 8224 51
= 17 48788
imp 48789 89
all 48790
imp 48791 89
imp 48792 89
imp 48787 48793
imp 48794 89
imp 8236 635
all 48796
imp 48797 89
imp 48795 48798
imp 48799 89
imp 48800 89
imp 387 48801
imp 48802 89
imp 48803 89
all 48804
imp 48805 89
imp 48806 89
all 48807
imp 48808 89
imp 2181 698
all 48810
imp 48811 89
imp 2177 48812
imp 48813 89
imp 48814 89
imp 387 48815
imp 48816 89
imp 48817 89
all 48818
imp 48819 89
imp 48820 89
all 48821
imp 48822 89
= 51 59
imp 48824 89
imp 21353 48825
imp 48826 89
imp 48827 89
imp 48823 48828
imp 48829 89
imp 48830 89
all 48831
imp 48832 89
imp 48833 89
all 48834
imp 43361 89
imp 43234 48836
imp 609 698
all 48838
imp 48839 89
imp 605 48840
imp 48841 89
imp 48842 89
imp 387 48843
imp 48844 89
imp 48845 89
all 48846
imp 48847 89
imp 48848 89
all 48849
imp 48850 89
imp 666 18553
imp 48852 89
imp 48853 89
imp 387 48854
imp 48855 89
imp 48856 89
all 48857
imp 48858 89
imp 48859 89
all 48860
imp 48861 89
imp 2273 729
imp 48863 89
imp 48864 89
imp 48862 48865
imp 48866 89
imp 48867 89
all 48868
imp 48869 89
imp 48870 89
all 48871
imp 48872 89
imp 48851 48873
all 48874
imp 15124 440
imp 48876 89
imp 48877 89
imp 351 48878
imp 48879 89
imp 48880 89
all 48881
imp 48882 89
imp 48883 89
all 48884
imp 48885 89
imp 609 48886
all 48887
imp 48888 89
imp 605 48889
imp 48890 89
imp 48891 89
imp 387 48892
imp 48893 89
imp 48894 89
all 48895
imp 48896 89
imp 48897 89
all 48898
imp 48899 89
imp 666 18706
imp 48901 89
imp 48902 89
imp 387 48903
imp 48904 89
imp 48905 89
all 48906
imp 48907 89
imp 48908 89
all 48909
imp 48910 89
= 477 720
imp 48912 89
all 48913
imp 48914 89
imp 48915 89
imp 718 48916
imp 48917 89
imp 48918 729
imp 48919 89
imp 48920 89
imp 48911 48921
imp 48922 89
imp 48923 89
all 48924
imp 48925 89
imp 48926 89
all 48927
imp 48928 89
imp 48900 48929
all 48930
all 48931
spec 744 127 4045
spec 48932 17 48933
spec 48875 1 48934
spec 48837 51 48935
mp 48809 48936 4045
spec 762 1 4045
mp 761 48938 4045
spec 789 1 4045
subst 466 51 59 4045 34860
= 64 59
= 59 69
imp 48943 89
spec 48944 5 4045
mp 48942 48945 44286
intro 48946
subst 505 59 51 48941 48947
mp 788 48940 48948
mp 466 48939 48949
intro 48950
imp 34930 761
imp 43583 48952
imp 21359 3377
all 48954
spec 48955 17 4045
spec 48953 1 48956
mp 36512 48957 36518
mp 21353 48958 4045
mp 761 48951 48959
intro 48960
mp 48824 4045 4045
intro 48962
intro 48963
mp 48826 4045 48964
intro 48965
dne 48966
mp 48824 48961 48967
intro 48968
mp 21353 4045 4045
intro 48970
intro 48971
mp 48826 4045 48972
intro 48973
dne 48974
mp 21353 48969 48975
intro 48976
mp 48827 4045 4045
intro 48978
intro 48979
mp 48829 4045 48980
intro 48981
dne 48982
mp 48827 48977 48983
intro 48984
mp 48823 4045 4045
intro 48986
intro 48987
mp 48829 4045 48988
intro 48989
dne 48990
mp 48823 48985 48991
intro 48992
mp 48830 48993 4045
mp 89 4045 48994
intro 48995
gen 48996
mp 48832 4045 48997
intro 48998
dne 48999
mp 89 4045 49000
intro 49001
gen 49002
mp 48835 48937 49003
intro 49004
dne 49005
intro 49006
imp 832 1618
all 49008
imp 49009 89
imp 828 49010
imp 49011 89
imp 49012 89
imp 387 49013
imp 49014 89
imp 49015 89
all 49016
imp 49017 89
imp 49018 89
all 49019
imp 49020 89
subst 49021 5 208 4045 4045
mp 48809 49007 49022
intro 49023
imp 794 9161
all 49025
all 49026
subst 49027 5 208 4045 4045
mp 48783 49024 49028
mp 89 4045 49029
intro 49030
gen 49031
mp 211 48780 49032
intro 49033
dne 49034
intro 49035
dne 49036
mp 206 4045 49037
intro 49038
mp 206 4045 4045
intro 49040
mp 207 49039 49041
intro 49042
dne 49043
intro 49044
intro 49045
gen 49046
gen 49047
gen 49048
mp 851 48779 49049
intro 49050
spec 783 1 4045
spec 782 51 49052
mp 788 49053 4045
mp 97 49054 44526
intro 49055
gen 49056
mp 790 49051 49057
intro 49058
imp 1705 1349
imp 136 49060
spec 229 5 4045
spec 49061 1 49062
imp 207 136
imp 1183 49064
spec 773 5 4045
spec 49065 1 49066
mp 505 49067 4045
mp 207 49068 4045
mp 123 49063 49069
spec 773 1 4045
spec 772 5 49071
mp 753 49072 4045
mp 22372 49073 4045
mp 219 49070 49074
mp 119 4045 49075
intro 49076
subst 119 0 5 44811 4045
intro 49078
= 48 17
imp 49080 89
all 49081
imp 49082 89
spec 779 5 4045
subst 1145 1 0 4045 4045
mp 49083 49084 49085
mp 487 49079 49086
subst 755 1 5 49087 13034
mp 119 4045 49088
intro 49089
mp 207 49077 49090
intro 49091
dne 49092
mp 119 4045 49093
intro 49094
subst 1349 0 1 29995 4045
intro 49096
spec 779 1 4045
subst 753 5 0 4045 4045
mp 778 49098 49099
mp 206 49097 49100
mp 119 4045 49101
intro 49102
mp 22372 49095 49103
intro 49104
dne 49105
intro 49106
intro 49107
gen 49108
gen 49109
mp 784 49059 49110
intro 49111
spec 49 1 4045
= 1 45671
refl 48
law 49115
subst 49114 48 5 4045 49116
subst 1349 48 0 49113 49117
mp 487 4045 49118
intro 49119
gen 49120
mp 777 4045 49121
intro 49122
dne 49123
intro 49124
gen 49125
mp 780 49112 49126
intro 49127
= 45432 17
imp 49129 89
all 49130
imp 49131 89
= 128 163
imp 49133 89
all 49134
imp 49135 89
= 143 161
imp 49137 89
all 49138
imp 49139 89
= 162 5
imp 49141 89
all 49142
imp 49143 89
imp 49144 1886
imp 49140 49145
spec 37482 70 37483
spec 49146 5 49147
= 143 510
imp 49149 89
all 49150
imp 49151 89
imp 587 49152
spec 769 17 4045
spec 49153 1 49154
mp 587 49155 46132
mp 49136 49148 49156
imp 46531 49144
spec 125 70 4045
spec 49158 5 49159
mp 502 49160 4045
mp 49132 49157 49161
intro 49162
= 163 493
subst 49164 1 0 4045 44460
subst 46531 34752 0 34778 49165
subst 1349 70 0 49166 46544
mp 487 4045 49167
intro 49168
mp 207 49163 49169
mp 132 4045 49170
intro 49171
gen 49172
mp 504 4045 49173
intro 49174
dne 49175
intro 49176
intro 49177
gen 49178
gen 49179
mp 774 49128 49180
intro 49181
+ 4890 1
= 49183 69
imp 49184 89
all 49185
imp 49186 89
= 25 4890
imp 49188 89
all 49189
imp 49190 89
= 128 4891
imp 49192 89
all 49193
imp 49194 89
+ 4891 1
= 49196 5
imp 49197 89
all 49198
imp 49199 89
imp 49200 136
imp 49195 49201
spec 38286 38795 38287
spec 49202 59 49203
= 5 38795
imp 1349 136
spec 125 5 4045
spec 49206 38795 49207
= 1 4890
refl 38795
law 49210
subst 49209 38795 5 38820 49211
mp 49205 49208 49212
mp 49191 49204 49213
= 49196 163
imp 49215 89
all 49216
imp 49217 89
imp 587 49218
imp 40399 49219
= 162 510
imp 49221 89
all 49222
imp 49223 89
imp 123 49224
imp 38335 49225
all 49226
= 45526 163
imp 49228 89
all 49229
imp 49230 89
imp 123 49231
imp 1978 49232
all 49233
all 49234
spec 172 5 4045
spec 49235 5 49236
spec 49227 51 49237
spec 49220 1 49238
mp 37665 49239 37667
mp 587 49240 4045
mp 49187 49214 49241
intro 49242
gen 49243
gen 49244
mp 770 49182 49245
intro 49246
imp 43162 89
imp 749 49248
spec 204 51 4045
spec 49249 1 49250
mp 749 49251 29992
subst 755 1 51 4045 13034
mp 43162 49252 49253
intro 49254
intro 49255
gen 49256
mp 763 49247 49257
intro 49258
imp 999 21596
imp 49260 89
imp 49261 89
imp 35232 49262
imp 49263 89
imp 49264 89
all 49265
imp 49266 89
imp 49267 89
all 49268
imp 49269 89
imp 3800 2738
all 49271
imp 49272 89
imp 48306 49273
imp 49274 89
imp 49275 89
imp 387 49276
imp 49277 89
imp 49278 89
all 49279
imp 49280 89
imp 49281 89
all 49282
imp 49283 89
imp 32917 16614
imp 49285 89
imp 49286 89
imp 49284 49287
imp 49288 89
imp 49289 89
all 49290
imp 49291 89
imp 49292 89
all 49293
imp 49294 89
imp 32917 48374
imp 49296 89
imp 49297 89
imp 48358 49298
imp 49299 89
imp 49300 89
all 49301
imp 49302 89
imp 49303 89
all 49304
spec 636 127 4045
mp 43583 49306 43590
imp 2599 3826
all 49308
imp 49309 89
imp 2595 49310
imp 49311 89
imp 49312 89
imp 387 49313
imp 49314 89
imp 49315 89
all 49316
imp 49317 89
imp 49318 89
all 49319
imp 49320 89
imp 48327 6919
imp 49322 89
imp 49323 89
imp 49321 49324
imp 49325 89
imp 49326 89
all 49327
imp 49328 89
imp 49329 89
all 49330
imp 49331 89
imp 4967 5045
all 49333
imp 49334 89
imp 48440 49335
imp 49336 89
imp 49337 89
imp 387 49338
imp 49339 89
imp 49340 89
all 49341
imp 49342 89
imp 49343 89
all 49344
imp 49345 89
imp 48412 48461
imp 49347 89
imp 49348 89
imp 49346 49349
imp 49350 89
imp 49351 89
all 49352
imp 49353 89
imp 49354 89
all 49355
imp 49356 89
imp 3852 49310
imp 49358 89
imp 49359 89
imp 387 49360
imp 49361 89
imp 49362 89
all 49363
imp 49364 89
imp 49365 89
all 49366
imp 49367 89
imp 48327 48485
imp 49369 89
imp 49370 89
imp 49368 49371
imp 49372 89
imp 49373 89
all 49374
imp 49375 89
spec 49355 5 4045
spec 49374 1 4045
imp 9911 48517
imp 49379 89
imp 49380 89
imp 36954 49381
imp 49382 89
imp 49383 89
all 49384
imp 49385 89
imp 49386 89
all 49387
imp 49388 89
imp 8492 49389
all 49390
imp 49391 89
imp 48509 49392
imp 49393 89
imp 49394 89
imp 48502 49395
imp 49396 89
imp 49397 89
all 49398
imp 49399 89
spec 49282 127 4045
imp 687 33660
imp 49402 89
imp 49403 89
imp 21178 49404
imp 49405 89
imp 49406 89
all 49407
imp 49408 89
imp 49409 89
all 49410
imp 49411 89
imp 670 49412
all 49413
imp 49414 89
imp 48358 49415
imp 49416 89
imp 49417 89
imp 33595 49418
imp 49419 89
spec 49398 17 4045
imp 9911 33698
imp 49422 89
imp 49423 89
imp 33682 49424
imp 49425 89
imp 49426 89
all 49427
imp 49428 89
imp 49429 89
all 49430
imp 49431 89
imp 13125 49432
spec 49433 1 4045
mp 32980 49434 48586
intro 49435
gen 49436
mp 49414 48562 49437
intro 49438
mp 49417 48561 49439
intro 49440
mp 49420 49421 49441
intro 49442
mp 49400 49401 49443
intro 49444
mp 49284 4045 49445
mp 32917 4045 4045
mp 16613 49447 48675
intro 49448
mp 49286 49446 49449
intro 49450
mp 49289 49378 49451
intro 49452
mp 49376 49377 49453
intro 49454
intro 49455
mp 49296 4045 48687
intro 49457
dne 49458
mp 48373 49456 49459
intro 49460
intro 49447
intro 49462
mp 49296 4045 49463
intro 49464
dne 49465
mp 32917 49461 49466
intro 49467
mp 49297 4045 4045
intro 49469
intro 49470
mp 49299 4045 49471
intro 49472
dne 49473
mp 49297 49468 49474
intro 49475
mp 49299 4045 48709
intro 49477
dne 49478
mp 48358 49476 49479
intro 49480
mp 49300 49481 4045
mp 49357 4045 49482
intro 49483
gen 49484
mp 49302 4045 49485
intro 49486
dne 49487
mp 49332 4045 49488
intro 49489
gen 49490
mp 49305 49307 49491
intro 49492
dne 49493
intro 49494
mp 637 4045 4045
intro 49496
intro 49497
mp 639 4045 49498
intro 49499
dne 49500
mp 637 49495 49501
intro 49502
mp 639 4045 48739
intro 49504
dne 49505
mp 605 49503 49506
intro 49507
mp 640 4045 4045
intro 49509
intro 49510
mp 642 4045 49511
intro 49512
dne 49513
mp 640 49508 49514
intro 49515
mp 642 4045 34340
intro 49517
dne 49518
mp 387 49516 49519
intro 49520
mp 643 49521 4045
mp 49295 4045 49522
intro 49523
gen 49524
mp 645 4045 49525
intro 49526
dne 49527
mp 49270 4045 49528
intro 49529
gen 49530
mp 648 4045 49531
intro 49532
dne 49533
intro 49534
gen 49535
gen 49536
gen 49537
gen 49538
mp 745 49259 49539
intro 49540
spec 213 1 4045
mp 207 49542 46191
intro 49543
gen 49544
mp 589 49541 49545
intro 49546
= 254 33620
imp 49548 89
all 49549
imp 49550 89
+ 33625 142
= 127 49552
imp 49553 89
all 49554
imp 49555 89
imp 49556 89
imp 49551 49557
imp 49558 89
imp 33633 5162
imp 49559 49560
= 184 33582
imp 49562 89
all 49563
imp 49564 89
+ 33587 17
= 142 49566
imp 49567 89
all 49568
imp 49569 89
imp 49570 89
imp 49565 49571
imp 49572 89
= 7 33582
imp 49574 89
all 49575
imp 49576 89
+ 33587 5
= 142 49578
imp 49579 89
all 49580
imp 49581 89
imp 49582 89
imp 49577 49583
imp 49584 89
imp 49585 119
imp 49573 49586
all 49587
imp 36031 119
imp 33548 49589
all 49590
all 49591
all 49592
spec 369 5 4045
spec 49593 1 49594
spec 367 0 49595
spec 49588 17 49596
spec 49561 51 49597
mp 400 49598 4045
mp 387 49599 4045
intro 49600
mp 564 4045 4045
intro 49602
intro 49603
mp 566 4045 49604
intro 49605
dne 49606
mp 564 49601 49607
intro 49608
mp 400 4045 4045
intro 49610
intro 49611
mp 566 4045 49612
intro 49613
dne 49614
mp 400 49609 49615
intro 49616
mp 567 4045 4045
intro 49618
intro 49619
mp 569 4045 49620
intro 49621
dne 49622
mp 567 49617 49623
intro 49624
mp 569 4045 34340
intro 49626
dne 49627
mp 387 49625 49628
intro 49629
mp 570 49630 4045
mp 524 4045 49631
intro 49632
gen 49633
mp 572 4045 49634
intro 49635
dne 49636
mp 2396 4045 49637
intro 49638
gen 49639
mp 575 4045 49640
intro 49641
dne 49642
intro 49643
gen 49644
gen 49645
gen 49646
gen 49647
gen 49648
mp 582 49547 49649
intro 49650
mp 453 4045 4045
intro 49652
intro 49653
mp 455 4045 49654
intro 49655
dne 49656
mp 453 49601 49657
intro 49658
mp 455 4045 49612
intro 49660
dne 49661
mp 400 49659 49662
intro 49663
mp 456 4045 4045
intro 49665
intro 49666
mp 458 4045 49667
intro 49668
dne 49669
mp 456 49664 49670
intro 49671
mp 458 4045 34340
intro 49673
dne 49674
mp 387 49672 49675
intro 49676
mp 459 49677 4045
mp 524 4045 49678
intro 49679
gen 49680
mp 461 4045 49681
intro 49682
dne 49683
mp 2396 4045 49684
intro 49685
gen 49686
mp 464 4045 49687
intro 49688
dne 49689
intro 49690
gen 49691
gen 49692
gen 49693
mp 470 49651 49694
intro 49695
+ 1820 17
= 49697 255
imp 49698 89
all 49699
imp 49700 89
imp 49701 89
imp 342 49702
imp 49703 89
+ 38392 127
= 49705 650
imp 49706 89
all 49707
imp 49708 89
imp 49709 89
imp 33802 49710
imp 49711 89
+ 38392 5
= 49713 650
imp 49714 89
all 49715
imp 49716 89
imp 49717 89
imp 718 49718
imp 49719 89
imp 49720 1349
imp 49712 49721
+ 38404 17
= 49723 405
imp 49724 89
all 49725
imp 49726 89
imp 49727 89
imp 33743 49728
imp 49729 89
+ 38404 5
= 49731 405
imp 49732 89
all 49733
imp 49734 89
imp 49735 89
imp 990 49736
imp 49737 89
imp 49738 119
imp 49730 49739
all 49740
= 282 412
imp 49742 89
all 49743
imp 49744 89
imp 49745 89
imp 280 49746
imp 49747 89
= 294 412
imp 49749 89
all 49750
imp 49751 89
imp 49752 89
imp 293 49753
imp 49754 89
imp 49755 119
imp 49748 49756
all 49757
all 49758
spec 306 142 4045
spec 49759 308 49760
spec 49741 5 49761
spec 49722 1 49762
imp 727 49720
+ 38426 5
= 49765 405
imp 49766 89
all 49767
imp 49768 89
imp 49769 89
imp 1638 49770
imp 49771 89
imp 1647 49772
all 49773
= 412 315
imp 49775 89
all 49776
imp 49777 89
imp 49778 89
imp 313 49779
imp 49780 89
= 324 412
imp 49782 89
all 49783
imp 49784 89
imp 49785 89
imp 313 49786
imp 49787 89
imp 49781 49788
all 49789
all 49790
spec 335 142 4045
spec 49791 127 49792
spec 49774 17 49793
spec 49764 5 49794
mp 351 49795 4045
mp 49704 49763 49796
spec 49764 1 49794
mp 363 49798 4045
mp 42842 49797 49799
intro 49800
intro 49801
gen 49802
gen 49803
gen 49804
gen 49805
gen 49806
mp 370 49696 49807
intro 49808
mp 321 4045 42885
intro 49810
dne 49811
mp 313 4045 49812
spec 49699 1 4045
= 42897 1
subst 49815 315 142 38157 42904
mp 325 49814 49816
intro 49817
mp 49701 4045 49818
intro 49819
gen 49820
mp 318 38150 49821
intro 49822
dne 49823
mp 328 49813 49824
intro 49825
intro 49826
gen 49827
gen 49828
gen 49829
gen 49830
mp 336 49809 49831
intro 49832
imp 266 89
all 49834
= 262 48168
= 29355 34539
imp 49837 17429
spec 46033 17 46034
spec 49838 261 49839
+ 41908 142
= 49841 1
= 650 1
+ 41440 127
+ 41908 127
= 49844 49845
= 388 256
imp 49847 89
all 49848
imp 49849 89
= 254 651
imp 49851 89
all 49852
imp 49853 89
+ 2163 127
= 49855 650
+ 41440 142
= 49857 650
imp 49858 219
imp 49856 49859
imp 49854 49860
= 3426 3663
imp 49862 89
all 49863
imp 49864 89
+ 652 142
= 49866 405
* 651 1
+ 49868 255
= 49869 405
imp 49870 219
imp 49867 49871
imp 49865 49872
all 49873
= 3717 3781
imp 49875 89
all 49876
imp 49877 89
+ 8474 255
= 49879 412
* 3663 1
+ 49881 17
= 49882 412
imp 49883 219
imp 49880 49884
imp 49878 49885
all 49886
all 49887
= 254 2580
imp 49889 89
all 49890
imp 49891 89
+ 3782 127
= 49893 477
* 3781 1
+ 49895 17
= 49896 477
imp 49897 219
imp 49894 49898
imp 49892 49899
all 49900
all 49901
all 49902
all 45965
spec 274 255 4045
spec 49904 142 49905
spec 49903 17 49906
spec 49888 127 49907
spec 49874 1 49908
spec 49861 5 49909
mp 49850 49910 4045
mp 266 49911 4045
mp 263 49912 4045
mp 123 49063 49913
= 3426 651
imp 49915 89
all 49916
imp 49917 89
= 49841 650
= 49844 650
imp 49920 1705
imp 49919 49921
imp 49918 49922
= 3717 3663
imp 49924 89
all 49925
imp 49926 89
+ 652 255
= 49928 405
+ 49868 142
= 49930 405
imp 49931 219
imp 49929 49932
imp 49927 49933
all 49934
= 3664 3781
imp 49936 89
all 49937
imp 49938 89
+ 8474 650
= 49940 412
imp 49941 49884
imp 49939 49942
all 49943
all 49944
spec 49903 127 49906
spec 49945 17 49946
spec 49935 5 49947
spec 49923 1 49948
mp 260 49949 4045
mp 263 49950 4045
mp 266 49951 4045
mp 219 49914 49952
subst 1116 5 1 49953 4888
subst 755 1 5 49954 13034
refl 48168
law 49956
subst 49846 5 1 49955 49957
= 1 49855
refl 265
law 49960
subst 49959 265 255 4045 49961
subst 49843 265 48168 49958 49962
subst 49842 255 48168 49963 4045
mp 49836 49840 49964
mp 16823 4045 49965
intro 49966
gen 49967
mp 49835 4045 49968
intro 49969
dne 49970
mp 37 4045 49971
intro 49972
gen 49973
mp 285 4045 49974
intro 49975
dne 49976
intro 49977
mp 298 4045 4045
intro 49979
intro 49980
mp 300 4045 49981
intro 49982
dne 49983
mp 298 49978 49984
intro 49985
mp 300 4045 48244
intro 49987
dne 49988
mp 293 49986 49989
intro 49990
mp 301 49991 4045
intro 49992
mp 286 4045 4045
intro 49994
intro 49995
mp 288 4045 49996
intro 49997
dne 49998
mp 286 49993 49999
intro 50000
intro 48006
intro 50002
mp 288 4045 50003
intro 50004
dne 50005
mp 280 50001 50006
intro 50007
mp 289 50008 4045
intro 50009
intro 50010
gen 50011
gen 50012
gen 50013
gen 50014
mp 307 49833 50015
intro 50016
s 49841
+ 50018 1
= 50019 49841
imp 50020 89
all 50021
imp 50022 89
spec 196 262 4045
+ 49855 1
= 50025 49841
imp 50026 89
all 50027
imp 50028 89
= 50019 49855
imp 50030 89
all 50031
imp 50032 89
+ 48344 255
s 50034
+ 50035 1
* 651 17
+ 50037 142
= 50036 50038
imp 50039 89
all 50040
imp 50041 89
+ 50038 1
= 50043 5
imp 50044 89
all 50045
imp 50046 89
= 50036 5
imp 50048 89
all 50049
imp 50050 89
imp 50047 50051
imp 50042 50052
* 3663 142
+ 50054 650
s 50055
+ 50056 1
= 50057 17
imp 50058 89
all 50059
imp 50060 89
= 50057 5
imp 50062 89
all 50063
imp 50064 89
imp 123 50065
imp 50061 50066
all 50067
s 262
spec 140 50069 4045
spec 50068 265 50070
spec 50053 262 50071
+ 41908 256
+ 50073 1
= 50074 49855
imp 50075 89
all 50076
imp 50077 89
= 50019 50073
imp 50079 89
all 50080
imp 50081 89
+ 48344 651
= 50036 50083
imp 50084 89
all 50085
imp 50086 89
+ 50083 1
= 50088 5
imp 50089 89
all 50090
imp 50091 89
imp 50092 50051
imp 50087 50093
spec 50068 48204 50070
spec 50094 265 50095
+ 41908 253
+ 50097 1
= 50098 50073
imp 50099 89
all 50100
imp 50101 89
= 50019 50097
imp 50103 89
all 50104
imp 50105 89
+ 48344 256
= 50036 50107
imp 50108 89
all 50109
imp 50110 89
+ 50107 1
= 50112 5
imp 50113 89
all 50114
imp 50115 89
imp 50116 50051
imp 50111 50117
+ 261 276
spec 50068 50119 50070
spec 50118 48204 50120
= 50069 50119
= 50018 1
imp 50123 50051
spec 125 50069 4045
spec 50124 50119 50125
= 1 50097
addS 261 127
law 50128
refl 50119
law 50130
subst 50127 50119 50069 50129 50131
mp 50122 50126 50132
mp 50106 50121 50133
+ 41908 1
= 50135 41908
imp 50136 89
all 50137
imp 50138 89
+ 48344 1
= 50140 48344
imp 50141 89
all 50142
imp 50143 89
+ 48344 5
= 50112 50145
imp 50146 89
all 50147
imp 50148 89
imp 21136 50149
imp 50144 50150
+ 50054 1
= 50152 50054
imp 50153 89
all 50154
imp 50155 89
+ 50054 17
+ 50157 1
+ 50054 5
= 50158 50159
imp 50160 89
all 50161
imp 50162 89
imp 123 50163
imp 50156 50164
all 50165
* 3781 255
+ 50167 1
= 50168 127
imp 50169 89
all 50170
imp 50171 89
+ 50167 17
+ 50173 1
= 50174 150
imp 50175 89
all 50176
imp 50177 89
imp 123 50178
imp 50172 50179
all 50180
all 50181
spec 159 261 4045
spec 50182 261 50183
spec 50166 276 50184
spec 50151 253 50185
spec 107 261 4045
mp 50139 50186 50187
mp 260 50188 4045
mp 50102 50134 50189
mp 50082 50096 50190
+ 2163 1
= 50192 49855
imp 50193 89
all 50194
imp 50195 89
= 50074 2163
imp 50197 89
all 50198
imp 50199 89
= 50088 50037
imp 50201 89
all 50202
imp 50203 89
+ 50037 1
= 50205 5
imp 50206 89
all 50207
imp 50208 89
imp 50209 50092
imp 50204 50210
+ 50054 3663
+ 50212 1
= 50213 17
imp 50214 89
all 50215
imp 50216 89
= 50213 5
imp 50218 89
all 50219
imp 50220 89
imp 123 50221
imp 50217 50222
all 50223
spec 140 48204 4045
spec 50224 264 50225
spec 50211 265 50226
* 256 183
+ 50228 1
= 50229 2163
imp 50230 89
all 50231
imp 50232 89
= 50074 50228
imp 50234 89
all 50235
imp 50236 89
* 651 276
= 50088 50238
imp 50239 89
all 50240
imp 50241 89
+ 50238 1
= 50243 5
imp 50244 89
all 50245
imp 50246 89
imp 50247 50092
imp 50242 50248
spec 50224 48200 50225
spec 50249 264 50250
= 48204 48200
= 50073 1
imp 50253 50092
spec 125 48204 4045
spec 50254 48200 50255
= 1 50228
mulS 253 5
law 50258
refl 48200
law 50260
subst 50257 48200 48204 50259 50261
mp 50252 50256 50262
mp 50237 50251 50263
= 3717 651
imp 50265 89
all 50266
imp 50267 89
= 50243 652
imp 50269 89
all 50270
imp 50271 89
imp 3361 50272
imp 50268 50273
= 3664 3663
imp 50275 89
all 50276
imp 50277 89
* 3663 17
+ 50279 1
= 50280 8474
imp 50281 89
all 50282
imp 50283 89
imp 123 50284
imp 50278 50285
all 50286
= 4947 127
imp 50288 89
all 50289
imp 50290 89
+ 34131 1
= 50292 163
imp 50293 89
all 50294
imp 50295 89
imp 123 50296
imp 50291 50297
all 50298
all 50299
spec 172 253 4045
spec 50300 253 50301
spec 50287 6 50302
spec 50274 1 50303
spec 107 253 4045
mp 43570 50304 50305
mp 201 50306 4045
mp 50233 50264 50307
mp 50200 50227 50308
= 265 265
spec 50194 17 4045
mp 50310 50311 49961
intro 50312
mp 50196 50309 50313
mp 50078 50191 50314
mp 50033 50072 50315
= 265 262
= 49855 1
imp 50318 50047
spec 125 265 4045
spec 50319 262 50320
= 1 49841
refl 262
law 50323
subst 50322 262 255 4045 50324
subst 50318 255 262 50325 4045
mp 50317 50321 50326
mp 50029 50316 50327
mp 50023 50024 50328
intro 50329
mp 201 50330 36339
intro 50331
dne 50332
intro 50333
intro 50334
intro 50335
gen 50336
gen 50337
gen 50338
gen 50339
gen 50340
gen 50341
mp 275 50017 50342
intro 50343
imp 755 89
spec 224 5 33959
mp 219 50346 47651
spec 49206 1 49207
subst 755 1 5 4045 13034
mp 119 50348 50349
mp 123 4045 50350
intro 50351
mp 50345 50347 50352
intro 50353
gen 50354
gen 50355
mp 252 50344 50356
intro 50357
imp 132 89
= 236 235
= 235 14667
imp 50361 25195
imp 41258 50362
= 14667 236
imp 50364 1348
imp 35911 50365
all 50366
spec 241 5 4045
spec 50367 17 50368
spec 50363 1 50369
imp 42999 1750
spec 221 17 4045
spec 50371 5 50372
mp 50359 50373 4045
mp 1426 50370 50374
* 127 6
= 1 50376
refl 235
law 50378
subst 50377 235 236 4045 50379
mp 50360 50375 50380
subst 1116 5 17 50381 4888
mp 37 4045 50382
intro 50383
= 14667 235
imp 50385 16823
imp 147 50386
* 142 208
= 50388 236
imp 50389 45734
imp 21060 50390
all 50391
spec 241 17 4045
spec 50392 5 50393
spec 50387 1 50394
mp 132 50395 4045
mp 237 50396 4045
mp 37 4045 50397
intro 50398
mp 50359 50384 50399
intro 50400
dne 50401
intro 50402
gen 50403
gen 50404
gen 50405
mp 245 50358 50406
intro 50407
= 42503 0
= 142 143
= 1 38971
refl 39760
law 50412
subst 50411 39760 127 39764 50413
subst 50410 0 1 29995 50414
subst 28072 128 17 4045 50415
intro 50416
= 48206 0
= 34785 0
imp 50419 206
spec 233 64 4045
spec 50420 1 50421
+ 25900 5
= 50423 1
= 1 43008
mulS 1 5
law 50426
refl 42503
law 50428
subst 50425 42503 48206 50427 50429
subst 50424 42503 0 4045 50430
mp 50418 50422 50431
mp 206 50417 50432
intro 50433
+ 50376 42503
+ 50376 0
= 50435 50436
+ 1 43008
= 50438 41300
= 43008 0
imp 50439 50440
+ 1 43013
= 50442 13
= 43013 5
imp 50443 50444
all 50445
spec 46 42503 4045
spec 50446 0 50447
spec 50441 50376 50448
* 142 183
+ 50450 43008
= 50451 1
* 128 6
* 29171 183
= 50454 1
* 17 6
* 127 183
= 50457 1
+ 50450 0
= 1 50459
add0 50376
law 50461
refl 50436
law 50463
subst 50460 50436 50376 50462 50464
= 1 50450
refl 50376
law 50467
subst 50466 50376 50456 4045 50468
subst 50458 50376 50436 50465 50469
* 1 183
= 50454 50471
refl 50453
law 50473
subst 50472 128 17 4045 50474
subst 50455 50456 50436 50470 50475
+ 39400 127
+ 64 50477
+ 1 50478
= 1 50454
* 34539 34534
+ 5 142
* 50482 4167
= 50483 1
+ 1 64
+ 50485 50477
+ 41535 1
+ 5 34785
= 50487 50488
spec 22 64 38744
spec 50489 50477 50490
* 1 34534
* 127 34534
+ 50492 50493
* 5 4167
* 142 4167
+ 50495 50496
= 50497 1
+ 50485 50493
+ 41535 50496
= 50500 50487
= 50496 1
+ 127 39400
spec 29356 39400 29357
+ 4891 163
+ 22694 161
= 50506 1
+ 127 163
+ 142 161
= 50509 143
refl 50508
law 50511
subst 50510 163 39400 40135 50512
= 50506 41845
spec 53 127 4045
refl 50505
law 50516
subst 50514 4891 127 50515 50517
subst 50507 50508 50503 50513 50518
* 142 583
+ 22694 512
= 50520 50521
spec 41613 51 41614
spec 50522 5 50523
subst 50502 50505 50503 50519 50524
subst 50502 50503 50477 50504 50525
refl 50499
law 50527
subst 50501 50493 50477 50526 50528
+ 1 50496
= 50497 50530
= 50495 1
+ 52 64
+ 38795 25900
= 50534 34758
refl 50533
law 50536
subst 50535 52 1 38856 50537
spec 38863 5 38864
subst 50532 50533 50485 50538 50539
refl 50494
law 50541
subst 50531 50492 50485 50540 50542
subst 50498 50499 50486 50529 50543
* 50482 1
+ 59 512
= 50545 50546
spec 79 127 38874
spec 50547 34534 50548
subst 50484 50494 50486 50544 50549
subst 50484 50486 50479 50491 50550
* 34539 6
* 50482 183
= 50553 50545
refl 50552
law 50555
subst 50554 6 34534 34588 50556
spec 29356 1 29357
subst 50472 128 34539 50558 50474
subst 50455 50552 50481 50557 50559
subst 50455 50481 50479 50551 50560
subst 50480 50453 50479 50561 50474
+ 50477 50485
+ 1482 142
+ 50564 41535
= 50565 1
+ 64 127
+ 1 50567
+ 39400 50568
+ 25900 142
+ 5 50570
+ 1482 50571
= 50572 1
+ 39400 50567
+ 1 50574
+ 1482 50570
+ 5 50576
= 50577 8
+ 1482 34785
+ 25900 40727
= 50579 50580
spec 41737 64 41738
spec 50581 127 50582
refl 50575
law 50584
subst 50578 50574 50478 50583 50585
spec 41737 1 41738
spec 40729 50567 50587
subst 50573 50575 50479 50586 50588
+ 127 50485
+ 39400 50590
+ 142 41535
+ 1482 50592
= 50593 40727
= 50592 1
+ 127 64
+ 1 50596
+ 142 25900
+ 5 50598
= 50599 8
spec 29356 64 29357
refl 50597
law 50602
subst 50600 50596 50567 50601 50603
spec 29347 64 39204
subst 50595 50597 50568 50604 50605
refl 50591
law 50607
subst 50594 50590 50568 50606 50608
+ 50564 1
+ 1482 143
= 50610 50611
+ 39526 5
+ 50613 1
= 50614 41733
all 50615
spec 23 39400 4045
spec 50616 127 50617
spec 50612 50485 50618
subst 50566 50591 50569 50609 50619
subst 50566 50569 50479 50589 50620
+ 50477 42503
+ 50564 43008
= 50623 50610
= 43008 1
= 43008 59
subst 50626 6 34534 34588 50429
subst 50625 50492 50485 50540 50627
refl 50622
law 50629
subst 50624 42503 50485 50628 50630
= 50451 50438
= 50450 1
= 50450 512
subst 50634 6 34534 34588 50468
subst 50633 50493 50477 50526 50635
refl 50435
law 50637
subst 50632 50376 50477 50636 50638
subst 50452 50622 50563 50631 50639
subst 50452 50563 50479 50621 50640
subst 50452 50479 50453 50562 50641
subst 50452 50453 50436 50476 50642
mp 50437 50449 50643
mp 50409 50434 50644
mp 16823 4045 50645
intro 50646
gen 50647
mp 131 4045 50648
intro 50649
dne 50650
intro 50651
intro 50652
gen 50653
gen 50654
gen 50655
mp 242 50408 50656
intro 50657
+ 5 208
= 50659 0
= 208 0
imp 50660 50661
imp 232 50662
all 50663
= 41300 0
imp 50665 34690
ind 232
mp 50666 50667 34724
= 9 0
nz 8
law 50670
s 18
= 50672 1
+ 17 6
= 1 50674
addS 5 1
law 50676
refl 50659
law 50678
subst 50675 50659 9 50677 50679
subst 50673 50659 0 4045 50680
mp 50669 50671 50681
intro 50682
dne 50683
intro 50684
intro 50685
gen 50686
mp 50664 50668 50687
gen 50688
mp 234 50658 50689
intro 50690
spec 21370 1 21371
spec 35103 5 50692
spec 36799 1 36800
mp 123 50694 4045
mp 202 50695 4045
mp 201 50693 50696
mp 219 50697 4045
mp 26640 26641 50698
intro 50699
dne 50700
intro 50701
intro 50702
gen 50703
gen 50704
mp 230 50691 50705
intro 50706
mp 207 49542 4045
= 254 127
imp 50709 89
all 50710
imp 50711 89
spec 50710 1 4045
+ 253 5
= 50714 1
= 1 148
refl 150
law 50717
subst 50716 150 17 4045 50718
subst 1093 17 150 50719 6787
= 50714 143
+ 51 34539
+ 127 208
+ 142 6
= 1 50724
= 50724 1
+ 127 583
+ 142 34534
= 50728 1
+ 51 128
+ 51 29171
= 50731 583
refl 50730
law 50733
subst 50732 128 34539 50558 50734
+ 142 583
+ 51 143
= 50736 50737
spec 39196 51 39197
spec 50738 1 50739
subst 50729 50730 50722 50735 50740
= 50724 143
refl 50723
law 50743
subst 50742 208 583 41314 50744
subst 50726 50727 50722 50741 50745
subst 50725 50723 50722 50746 50744
+ 39555 1
+ 38943 5
= 50749 1
+ 38943 1
= 50751 50737
spec 40742 127 40743
spec 50752 1 50753
subst 50750 50730 50722 50735 50754
= 50714 13
refl 388
law 50757
subst 50756 276 39555 39774 50758
subst 50715 50748 50722 50755 50759
subst 50715 50722 50723 50747 50760
subst 50721 208 5 42056 50761
subst 50715 150 17 50720 50762
mp 35098 50713 50763
intro 50764
mp 50712 4045 50765
intro 50766
gen 50767
mp 211 50708 50768
intro 50769
dne 50770
mp 35101 4045 50771
intro 50772
= 127 128
= 1 39760
refl 34574
law 50776
subst 50775 34574 17 41683 50777
subst 50774 0 1 29995 50778
subst 5162 25 5 4045 50779
mp 37 4045 50780
intro 50781
dne 50782
mp 35101 4045 50783
intro 50784
mp 207 50773 50785
intro 50786
dne 50787
mp 35101 4045 50788
intro 50789
gen 50790
mp 122 4045 50791
intro 50792
dne 50793
intro 50794
intro 50795
gen 50796
gen 50797
mp 226 50707 50798
intro 50799
= 8 183
imp 50801 89
all 50802
imp 50803 89
imp 2060 50804
all 50805
imp 221 50806
all 50807
imp 112 89
imp 50809 1045
all 50810
ind 221
mp 112 4045 35109
intro 50813
dne 50814
intro 50815
gen 50816
mp 50811 50812 50817
spec 190 1 4045
spec 189 17 50819
spec 50371 1 4045
imp 1886 15522
spec 190 17 4045
spec 50822 1 50823
mp 136 50824 4045
subst 15529 208 5 42056 50825
mp 35101 4045 50826
intro 50827
mp 1709 50821 50828
mp 1705 50820 50829
subst 42995 208 5 42056 50830
mp 45070 4045 50831
intro 50832
gen 50833
mp 211 50708 50834
intro 50835
dne 50836
mp 50804 4045 50837
intro 50838
spec 112 6 4045
subst 42928 0 1 29995 50840
mp 50804 4045 50841
intro 50842
mp 207 50839 50843
intro 50844
dne 50845
intro 50846
gen 50847
intro 50848
gen 50849
mp 50808 50818 50850
mp 222 50800 50851
intro 50852
imp 50661 89
= 6 208
imp 50855 89
all 50856
imp 50857 89
imp 50854 50858
imp 213 50859
all 50860
imp 34690 89
= 0 208
imp 50863 89
all 50864
imp 50865 89
imp 50862 50866
ind 213
mp 34690 4045 34387
intro 50869
dne 50870
intro 50871
mp 50867 50868 50872
spec 50856 1 4045
mp 36282 50874 36300
intro 50875
intro 50876
intro 50877
gen 50878
mp 50861 50873 50879
mp 214 50853 50880
intro 50881
mp 201 50693 4045
spec 125 1 4045
spec 124 5 50884
mp 755 50885 43209
mp 219 50883 50886
mp 26640 26641 50887
intro 50888
intro 50889
gen 50890
gen 50891
mp 205 50882 50892
intro 50893
nz 1
law 50895
= 50659 34572
+ 1 6
= 50898 41300
= 6 0
imp 50899 50900
+ 1 183
= 50902 13
= 183 5
imp 50903 50904
all 50905
spec 46 208 4045
spec 50906 0 50907
spec 50901 5 50908
= 50674 1
= 1 34574
refl 34572
law 50912
subst 50911 34572 5 34578 50913
subst 41271 5 34572 50914 4045
+ 17 34534
= 50916 1
+ 17 583
= 50918 41280
spec 39043 51 39044
spec 50919 1 50920
subst 50917 40236 41268 41278 50921
= 50674 25
subst 50923 208 583 41314 50679
subst 50910 40235 41268 50922 50924
subst 50910 41268 7 41290 50925
subst 50910 7 34572 50915 50926
mp 50897 50909 50927
mp 50661 50896 50928
mp 89 4045 50929
intro 50930
gen 50931
mp 194 4045 50932
intro 50933
dne 50934
intro 50935
gen 50936
mp 197 50894 50937
intro 50938
spec 45924 1 4045
+ 276 5
= 50941 208
= 1 150
refl 25
law 50944
subst 50943 25 5 4045 50945
subst 1116 5 25 50946 4888
= 50941 1
+ 51 42
s 25
s 150
= 1 50951
= 50951 1
+ 42 51
+ 46942 51
= 50955 1
+ 1 4167
spec 40237 17 40239
+ 1 34569
+ 5 39756
= 50960 8
refl 50959
law 50962
subst 50961 34569 4167 41678 50963
+ 46942 1
= 50965 39041
spec 22 17 38744
spec 50966 51 50967
subst 50956 50959 50957 50964 50968
subst 50956 50957 50949 50958 50969
s 42
= 1 50955
+ 42 0
s 50973
+ 46942 0
s 50975
= 50976 208
add0 42
law 50978
refl 50974
law 50980
subst 50977 50973 42 50979 50981
addS 42 0
law 50983
subst 50956 50974 50971 50982 50984
refl 50954
law 50986
subst 50972 50954 50971 50985 50987
= 50951 208
refl 50950
law 50990
subst 50989 25 42 46976 50991
subst 50953 50971 50954 50988 50992
subst 50953 50954 50949 50970 50993
subst 50952 50950 50949 50994 50991
+ 39555 5
= 50996 1
+ 51 150
= 50998 583
refl 41280
law 51000
subst 50999 25 42 46976 51001
= 50748 50730
spec 40742 17 40743
spec 51003 1 51004
subst 50997 41280 50949 51002 51005
= 50941 13
refl 184
law 51008
subst 51007 183 4167 41693 51009
subst 50948 41279 50949 51006 51010
subst 50948 50949 50950 50995 51011
subst 50942 25 5 50947 51012
mp 185 50940 51013
intro 51014
mp 45926 4045 51015
intro 51016
gen 51017
mp 122 4045 51018
intro 51019
dne 51020
intro 51021
gen 51022
gen 51023
mp 191 50939 51024
intro 51025
spec 145 1 4045
+ 128 5
= 51028 18
= 29385 128
= 29171 127
imp 51030 51031
= 37196 8
= 2921 5
imp 51033 51034
all 51035
spec 40 128 4045
spec 51036 17 51037
spec 51032 5 51038
+ 29171 17
= 51040 1
+ 1 46942
+ 148 5
= 1 51043
= 51043 1
+ 2901 5
= 51046 1
+ 5 34539
spec 32 127 39059
+ 17 29171
= 51050 25
refl 39041
law 51052
subst 51051 128 34539 50558 51053
+ 2901 1
+ 17 143
= 51055 51056
spec 38702 127 38703
spec 51057 1 51058
subst 51047 39041 51048 51054 51059
subst 51047 51048 51042 51049 51060
= 51043 13
refl 174
law 51063
subst 51062 150 46942 47257 51064
subst 51045 50965 51042 51061 51065
subst 51044 174 51042 51066 51064
+ 34539 5
+ 50482 17
= 51069 1
+ 1 150
+ 5 148
= 51072 8
refl 51071
law 51074
subst 51073 150 46942 47257 51075
+ 50482 1
= 51077 29346
spec 22 127 38744
spec 51078 5 51079
subst 51070 51071 51042 51076 51080
= 51040 42
refl 51028
law 51083
subst 51082 128 34539 50558 51084
subst 51041 51068 51042 51081 51085
subst 51041 51042 174 51067 51086
subst 51041 174 18 4045 51087
mp 51029 51039 51088
mp 129 51027 51089
intro 51090
mp 147 4045 51091
intro 51092
gen 51093
mp 177 4045 51094
intro 51095
dne 51096
intro 51097
gen 51098
gen 51099
gen 51100
mp 182 51026 51101
intro 51102
+ 22086 1
= 51104 161
imp 51105 89
all 51106
imp 51107 89
+ 23754 1
= 51109 22086
imp 51110 89
all 51111
imp 51112 89
+ 39400 512
+ 22086 51114
= 51115 161
spec 51111 51114 4045
+ 1482 64
+ 23754 51118
= 51119 23765
= 1 28690
refl 1825
law 51122
subst 51121 1825 142 4045 51123
subst 8162 142 1825 51124 23763
* 28690 5
+ 1482 51126
+ 23754 51127
* 28690 1
= 51128 51129
= 1 29171
refl 128
law 51132
subst 51131 128 17 4045 51133
subst 1093 17 128 51134 6787
= 51128 1
+ 39400 39526
+ 8126 51137
+ 64 51138
* 1825 128
* 28690 29171
= 1 51141
= 51141 1
+ 5 255
* 51144 34539
+ 17 650
* 51146 50482
= 51147 1
+ 64 39400
+ 8126 39526
+ 51149 51150
+ 25900 1482
+ 25894 44567
+ 51152 51153
= 51154 1
+ 39400 51150
+ 64 51156
+ 1482 51153
+ 25900 51158
= 51159 34785
+ 1482 29341
+ 25894 40727
= 51161 51162
spec 41737 8126 41738
spec 51163 39526 51164
refl 51157
law 51166
subst 51160 51156 51138 51165 51167
+ 51152 1
= 51169 50580
spec 39546 39400 39547
spec 51170 51150 51171
subst 51155 51157 51139 51168 51172
* 5 34539
* 255 34539
+ 51174 51175
* 17 50482
* 650 50482
+ 51177 51178
= 51179 1
+ 51149 51175
+ 51152 51178
= 51182 51169
= 51178 1
+ 1208 22086
+ 2370 23754
= 51186 1
+ 8126 22086
+ 25894 23754
= 51189 29341
spec 29360 127 29361
refl 51188
law 51192
subst 51190 22086 39526 51191 51193
+ 1 23754
= 51186 51195
refl 51185
law 51197
subst 51196 1208 8126 29362 51198
subst 51187 51188 51150 51194 51199
* 650 8
+ 2370 2372
= 51201 51202
spec 47697 1 47698
spec 51203 127 51204
subst 51184 51185 51150 51200 51205
refl 51181
law 51207
subst 51183 51175 51150 51206 51208
+ 1 51178
= 51179 51210
= 51177 1
+ 59 39400
+ 69 1482
= 51214 41557
refl 51213
law 51216
subst 51215 59 64 25948 51217
spec 38811 1 38812
spec 72 127 51219
subst 51212 51213 51149 51218 51220
refl 51176
law 51222
subst 51211 51174 51149 51221 51223
subst 51180 51181 51151 51209 51224
* 51146 1
+ 70 2372
= 51226 51227
* 150 1
+ 493 59
= 51229 51230
all 51231
spec 80 5 4045
spec 51232 255 51233
spec 51228 34539 51234
subst 51148 51176 51151 51225 51235
subst 51148 51151 51139 51173 51236
* 51144 128
* 51146 29171
= 51239 51226
refl 51238
law 51241
subst 51240 128 34539 50558 51242
* 1 29171
= 51141 51244
spec 38905 5 38906
refl 51140
law 51247
subst 51245 1825 51144 51246 51248
subst 51143 51238 51145 51243 51249
subst 51143 51145 51139 51237 51250
subst 51142 51140 51139 51251 51248
+ 8126 39400
+ 64 51253
+ 39526 51254
+ 25894 1482
+ 25900 51256
+ 44567 51257
= 51258 1
+ 39526 51253
+ 64 51260
+ 44567 51256
+ 25900 51262
= 51263 34785
= 51262 1
+ 39526 39400
+ 8126 51266
+ 44567 1482
+ 25894 51268
= 51269 29341
+ 44567 1
+ 1 44567
= 51271 51272
spec 15 39526 4045
spec 51273 39400 51274
refl 51267
law 51276
subst 51270 51266 51137 51275 51277
+ 44567 29341
+ 25894 51271
= 51279 51280
+ 44664 8
+ 44664 1
+ 5 51283
= 51282 51284
all 51285
spec 34 39526 4045
spec 51286 8126 51287
spec 51281 39400 51288
subst 51265 51267 51138 51278 51289
refl 51261
law 51291
subst 51264 51260 51138 51290 51292
+ 44567 34785
+ 25900 51271
= 51294 51295
spec 51286 64 51287
spec 51296 51253 51297
subst 51259 51261 51139 51293 51298
* 1825 1
+ 39400 51300
+ 39526 51301
+ 44567 51127
= 51303 51271
= 51127 1
+ 64 8126
+ 39400 51306
+ 25900 25894
+ 1482 51308
= 51309 1
+ 39400 8126
+ 64 51311
+ 1482 25894
+ 25900 51313
= 51314 34785
spec 41558 8126 41559
refl 51312
law 51317
subst 51315 51311 51253 51316 51318
spec 50581 8126 50582
subst 51310 51312 51254 51319 51320
= 51127 40727
= 51126 1
* 51144 1
* 51146 5
= 51325 1
+ 59 1208
+ 69 2370
= 51328 1
+ 64 1208
+ 25900 2370
= 51331 34785
refl 51330
law 51333
subst 51332 1208 8126 29362 51334
= 51328 39269
refl 51327
law 51337
subst 51336 59 64 25948 51338
subst 51329 51330 51306 51335 51339
spec 51228 1 51234
subst 51326 51327 51306 51340 51341
= 51126 64
refl 51300
law 51344
subst 51343 1825 51144 51246 51345
subst 51323 51324 51306 51342 51346
refl 51301
law 51348
subst 51322 51300 51306 51347 51349
subst 51305 51307 51254 51321 51350
refl 51302
law 51352
subst 51304 51301 51254 51351 51353
+ 1 51127
= 51128 51355
+ 22086 51301
refl 51357
law 51358
subst 51356 22086 39526 51191 51359
subst 51136 51302 51255 51354 51360
subst 51136 51255 51139 51299 51361
subst 51136 51139 51140 51252 51362
subst 51130 128 17 51135 51363
subst 51120 1825 142 51125 51364
mp 51116 51117 51365
intro 51366
mp 51113 4045 51367
intro 51368
gen 51369
mp 131 4045 51370
intro 51371
dne 51372
mp 51108 4045 51373
intro 51374
gen 51375
mp 146 4045 51376
intro 51377
dne 51378
intro 51379
intro 51380
gen 51381
gen 51382
gen 51383
gen 51384
mp 173 51103 51385
intro 51386
+ 255 127
+ 51388 1
= 51389 148
imp 51390 89
all 51391
imp 51392 89
+ 650 142
+ 51394 1
= 51395 51388
imp 51396 89
all 51397
imp 51398 89
+ 51388 8
= 51400 148
spec 51397 8 4045
+ 51394 18
= 51403 34539
+ 28690 1
= 51403 51405
= 51403 1
+ 5 29329
+ 1 51408
+ 1825 128
+ 28690 29171
= 1 51411
= 51411 1
+ 51144 34539
+ 51146 50482
= 51415 1
+ 1 29329
+ 5 51417
spec 32 29329 39059
+ 255 34539
+ 5 51420
+ 650 50482
+ 17 51422
= 51423 25
= 51422 1
+ 1 51388
+ 5 51394
= 51427 8
spec 38905 127 38906
refl 51426
law 51430
subst 51428 51388 29329 51429 51431
+ 405 8
+ 5 2015
= 51433 51434
all 51435
spec 34 255 4045
spec 51436 1 51437
spec 46933 127 51438
subst 51425 51426 51417 51432 51439
refl 51421
law 51441
subst 51424 51420 51417 51440 51442
+ 51146 1
+ 17 21113
= 51444 51445
spec 38702 255 38703
spec 51446 34539 51447
subst 51416 51421 51418 51443 51448
subst 51416 51418 51409 51419 51449
+ 51144 128
+ 51146 29171
= 51452 51444
refl 51451
law 51454
subst 51453 128 34539 50558 51455
+ 1 29171
= 51411 51457
refl 51410
law 51459
subst 51458 1825 51144 51246 51460
subst 51413 51451 51414 51456 51461
subst 51413 51414 51409 51450 51462
subst 51412 51410 51409 51463 51460
+ 29329 13
+ 142 650
+ 51466 38753
= 51467 1
+ 1 51144
+ 127 51469
+ 5 51146
+ 142 51471
= 51472 1
+ 127 51144
+ 1 51474
+ 142 51146
+ 5 51476
= 51477 8
+ 142 25
= 51479 51056
spec 39196 5 39197
spec 51480 255 51481
refl 51475
law 51483
subst 51478 51474 51408 51482 51484
spec 29347 51144 39204
subst 51473 51475 51409 51485 51486
+ 255 13
+ 127 51488
+ 650 38753
+ 142 51490
= 51491 143
= 51490 1
+ 1 1825
+ 5 28690
= 51495 8
refl 51494
law 51497
subst 51496 1825 51144 51246 51498
spec 46933 5 51438
subst 51493 51494 51469 51499 51500
refl 51489
law 51502
subst 51492 51488 51469 51501 51503
+ 51466 1
+ 142 21113
= 51505 51506
= 47434 39193
all 51508
spec 23 127 4045
spec 51509 255 51510
spec 51507 13 51511
subst 51468 51489 51470 51504 51512
subst 51468 51470 51409 51487 51513
+ 29329 8
+ 51466 18
= 51516 51505
refl 51515
law 51518
subst 51517 8 13 39001 51519
+ 1 18
= 51403 51521
refl 51400
law 51523
subst 51522 51388 29329 51429 51524
subst 51407 51515 51465 51520 51525
subst 51407 51465 51409 51514 51526
subst 51407 51409 51410 51464 51527
subst 51406 128 17 51135 51528
subst 51404 1825 142 51125 51529
mp 51401 51402 51530
intro 51531
mp 51399 4045 51532
intro 51533
gen 51534
mp 131 4045 51535
intro 51536
dne 51537
mp 51393 4045 51538
intro 51539
gen 51540
mp 146 4045 51541
intro 51542
dne 51543
intro 51544
intro 51545
gen 51546
gen 51547
gen 51548
gen 51549
mp 160 51387 51550
intro 51551
= 29345 17
spec 1976 8 4045
+ 255 18
= 51555 1
= 51555 13
= 1 2921
subst 51558 29171 127 4045 37319
subst 4150 127 29171 51559 6778
+ 1 50482
+ 2921 5
= 1 51562
= 51562 1
+ 29043 5
= 51565 1
+ 5 29355
spec 32 142 39059
+ 17 1825
= 51569 25
spec 29421 1 29422
refl 29346
law 51572
subst 51570 143 29355 51571 51573
+ 29043 1
+ 17 1974
= 51575 51576
spec 38702 142 38703
spec 51577 1 51578
subst 51566 29346 51567 51574 51579
subst 51566 51567 51561 51568 51580
= 51562 13
spec 29421 5 29422
refl 29385
law 51584
subst 51582 29171 50482 51583 51585
subst 51564 51077 51561 51581 51586
subst 51563 29385 51561 51587 51585
+ 142 13
+ 255 38753
= 51590 1
+ 5 2921
= 51592 8
refl 51457
law 51594
subst 51593 29171 50482 51583 51595
spec 46934 1 46935
spec 39195 5 51597
subst 51591 51457 51561 51596 51598
= 51555 1974
refl 29345
law 51601
subst 51600 8 13 39001 51602
subst 51556 51589 51561 51599 51603
subst 51556 51561 29385 51588 51604
subst 51557 29171 127 51560 51605
subst 51556 128 17 51135 51606
mp 51553 51554 51607
intro 51608
mp 1978 4045 51609
intro 51610
gen 51611
mp 131 4045 51612
intro 51613
dne 51614
mp 35911 4045 51615
intro 51616
gen 51617
mp 131 4045 51618
intro 51619
dne 51620
intro 51621
intro 51622
gen 51623
gen 51624
gen 51625
mp 141 51552 51626
intro 51627
= 34572 1
spec 121 0 4045
= 34574 1
subst 51631 5 1 4045 34578
mp 51629 51630 51632
intro 51633
intro 51634
gen 51635
gen 51636
mp 126 51628 51637
intro 51638
= 35075 208
spec 115 51 4045
subst 2065 208 583 41314 36300
subst 41299 583 208 51642 41297
mp 51640 51641 51643
intro 51644
gen 51645
mp 118 51639 51646
intro 51647
spec 110 1 4045
mp 3 51649 45669
intro 51650
gen 51651
mp 113 51648 51652
intro 51653
= 41300 1
spec 105 0 4045
mp 51655 51656 41304
intro 51657
gen 51658
mp 108 51654 51659
intro 51660
* 1 0
= 51662 0
spec 100 0 4045
mul0 1
law 51665
mp 51663 51664 51666
intro 51667
gen 51668
mp 103 51661 51669
intro 51670
spec 95 1 4045
mp 56 51672 39332
intro 51673
gen 51674
mp 98 51671 51675
intro 51676
spec 90 51 4045
mp 53 51678 38856
intro 51679
gen 51680
mp 93 51677 51681
intro 51682
* 69 208
* 17 236
= 51684 51685
imp 84 51686
all 51687
* 59 0
* 5 51662
= 51689 51690
ind 84
* 69 0
= 51693 1
= 34752 70
= 1 46174
refl 51662
law 51697
subst 51696 51662 0 51666 51698
refl 46174
law 51700
subst 51695 0 51662 51699 51701
= 1 34752
mul0 5
law 51704
subst 51703 46174 0 51705 51701
subst 29976 46174 51690 51702 51706
mul0 59
law 51708
subst 51694 0 51690 51707 51709
mp 51691 51692 51710
* 1301 6
= 51712 1
+ 82 69
* 1301 5
+ 51715 1301
= 51716 1
+ 83 69
+ 41979 1301
= 51719 1
+ 59 5
* 17 51721
+ 69 17
* 127 51723
= 51724 493
= 1 50456
mulS 5 1
law 51727
refl 236
law 51729
subst 51726 236 51721 51728 51730
refl 51722
law 51732
subst 51725 51721 236 51731 51733
= 1 51724
* 127 1079
+ 41979 493
= 51736 51737
spec 39611 59 39612
spec 51738 5 51739
subst 51735 51722 51718 51740 51733
subst 51720 51722 51685 51734 51741
= 51716 41074
refl 51714
law 51744
subst 51743 82 83 4045 51745
subst 51717 51718 51685 51742 51746
mulS 69 1
law 51748
subst 51713 51714 51685 51747 51749
intro 51750
gen 51751
mp 51688 51711 51752
gen 51753
gen 51754
mp 87 51683 51755
intro 51756
* 34692 5
= 51758 1
* 1 18
* 5 34692
= 51761 1
+ 25924 64
+ 39400 25900
= 51764 1
+ 70 64
+ 163 25900
= 51767 45432
spec 66 1 4045
spec 65 5 51769
refl 51766
law 51771
subst 51768 64 59 51770 51772
= 51764 34758
spec 65 17 51769
refl 51763
law 51776
subst 51774 25924 70 51775 51777
subst 51765 51766 77 51773 51778
* 5 128
+ 39400 59
= 51780 51781
spec 73 17 38848
spec 51782 5 51783
subst 51762 51763 77 51779 51784
* 34692 1
* 1 34692
= 51786 51787
spec 66 18 4045
spec 51788 1 51789
subst 51759 51760 77 51785 51790
gen 51791
gen 51792
gen 51793
mp 81 51757 51794
intro 51795
* 17 50659
+ 69 235
= 51797 51798
imp 72 51799
all 51800
* 5 41300
+ 59 46174
= 51802 51803
ind 72
* 17 34572
= 51806 1
= 69 1
+ 59 0
+ 69 0
= 51810 1079
refl 51809
law 51812
subst 51811 0 46174 51706 51813
= 1 51810
add0 59
law 51816
subst 51815 51809 59 51817 51813
subst 51808 51809 51803 51814 51818
= 51806 70
refl 51802
law 51821
subst 51820 41300 1 41304 51822
subst 51807 59 51803 51819 51823
mp 51804 51805 51824
* 127 50674
= 51826 1
* 17 9
* 127 50672
= 51829 1
+ 68 17
* 127 18
+ 51832 127
= 51833 1
+ 71 17
+ 1301 163
+ 51836 127
= 51837 1
+ 70 17
+ 69 51839
+ 163 127
+ 1301 51841
= 51842 1302
mulS 17 1
law 51844
subst 50377 235 51839 51845 50379
refl 51840
law 51847
subst 51843 51839 235 51846 51848
+ 51836 1
+ 1301 45432
= 51850 51851
+ 45719 1
+ 1333 8
= 51853 51854
all 51855
spec 23 69 4045
spec 51856 70 51857
spec 51852 17 51858
subst 51838 51840 51798 51849 51859
= 51833 34539
refl 51831
law 51862
subst 51861 68 71 4045 51863
subst 51834 51835 51798 51860 51864
mulS 17 8
law 51866
subst 51830 51831 51798 51865 51867
= 51826 493
refl 51797
law 51870
subst 51869 50659 9 50677 51871
subst 51827 51828 51798 51868 51872
intro 51873
gen 51874
mp 51801 51825 51875
gen 51876
gen 51877
mp 75 51796 51878
intro 51879
= 236 42831
imp 65 51881
all 51882
= 51662 48
ind 65
= 46174 1
subst 49114 48 0 49113 49116
subst 51886 0 48 51887 51666
mp 51884 51885 51888
= 50456 1
= 51723 1
+ 64 5
= 1 34532
spec 62 1 4045
spec 61 5 51894
refl 42831
law 51896
subst 51893 42831 51892 51895 51897
= 51723 42
refl 51721
law 51900
subst 51899 59 64 4045 51901
subst 51891 51892 42831 51898 51902
subst 51890 51721 42831 51903 51728
intro 51904
gen 51905
mp 51883 51889 51906
gen 51907
mp 67 51880 51908
intro 51909
* 6 208
+ 236 208
= 51911 51912
imp 61 51913
all 51914
+ 51662 0
= 48087 51916
ind 61
= 48091 1
+ 46174 0
= 1 51920
add0 51662
law 51922
refl 51916
law 51924
subst 51921 51916 51662 51923 51925
subst 29976 51662 51916 51926 51699
subst 51919 0 51916 51927 48095
mp 51917 51918 51928
* 183 6
= 51930 1
+ 41522 183
= 51932 1
+ 60 6
+ 69 5
+ 51935 183
= 51936 1
+ 60 5
s 51938
+ 51935 17
s 51940
= 51941 1
+ 51721 1
s 51943
+ 51723 5
s 51945
= 51946 1
+ 51721 208
+ 51723 6
= 51949 50898
refl 51948
law 51951
subst 51950 51721 236 51731 51952
= 1 51949
addS 51721 1
law 51955
subst 51954 51948 51944 51956 51952
subst 51947 51948 51912 51953 51957
= 51941 208
+ 51935 1
+ 1079 5
= 51960 51961
+ 1808 1
+ 1302 5
= 51963 51964
all 51965
spec 29 59 4045
spec 51966 1 51967
spec 51962 5 51968
refl 51939
law 51970
subst 51959 51938 51943 51969 51971
subst 51942 51944 51912 51958 51972
addS 60 5
law 51974
subst 51937 51939 51912 51973 51975
= 51932 50902
subst 51977 58 60 4045 48215
subst 51933 51934 51912 51976 51978
mulS 6 1
law 51980
subst 51931 48213 51912 51979 51981
intro 51982
gen 51983
mp 51915 51929 51984
gen 51985
mp 63 51910 51986
intro 51987
* 51 208
= 51989 208
imp 56 51990
all 51991
* 51 0
= 51993 0
ind 56
mul0 51
law 51996
mp 51994 51995 51997
* 51 6
= 51999 1
+ 55 51
+ 373 51
= 52002 1
+ 55 0
s 52004
+ 373 0
s 52006
= 52007 1
s 55
= 374 208
refl 52009
law 52011
subst 52010 55 1 4045 52012
= 52007 208
add0 55
law 52015
refl 52005
law 52017
subst 52014 52004 55 52016 52018
subst 52008 52009 208 52013 52019
addS 55 0
law 52021
subst 52003 52005 208 52020 52022
mulS 51 1
law 52024
subst 52000 52001 208 52023 52025
intro 52026
gen 52027
mp 51992 51998 52028
mp 57 51988 52029
intro 52030
= 38795 1
+ 51662 1
+ 46174 5
= 52034 1
= 52034 13
refl 52033
law 52037
subst 52036 51662 0 51666 52038
subst 52035 2 1 45669 52039
mulS 1 0
law 52041
subst 52032 52033 1 52040 52042
gen 52043
mp 54 52031 52044
intro 52045
* 0 208
= 52047 0
imp 49 52048
all 52049
* 0 0
= 52051 0
ind 49
mul0 0
law 52054
mp 52052 52053 52055
* 0 6
= 52057 1
+ 48 0
+ 45671 0
= 52060 1
add0 48
law 52062
subst 52061 48 0 4045 52063
mulS 0 1
law 52065
subst 52058 52059 0 52064 52066
intro 52067
gen 52068
mp 52050 52056 52069
mp 50 52046 52070
intro 52071
= 128 25
imp 52073 16823
= 143 8
imp 52075 45734
all 52076
spec 40 17 4045
spec 52077 5 52078
spec 52074 1 52079
= 150 1
= 46942 1
spec 14 5 41296
subst 52082 13 8 52083 4045
subst 52081 42 8 52084 46976
mp 36 52080 52085
intro 52086
gen 52087
gen 52088
gen 52089
mp 47 52072 52090
intro 52091
+ 17 208
= 52093 50659
imp 52094 37
imp 38 52095
all 52096
= 34572 41300
imp 52098 119
ind 38
subst 51631 41300 1 41304 4045
subst 1349 34572 1 52101 50914
intro 52102
mp 52099 52100 52103
= 50950 9
inj 25 8
law 52106
+ 127 6
= 52108 1
subst 52109 50659 9 50677 4045
= 1 52108
addS 17 1
law 52112
refl 52093
law 52114
subst 52111 52093 50950 52113 52115
subst 50953 52093 9 52110 52116
mp 52105 52107 52117
mp 36 4045 52118
intro 52119
intro 52120
gen 52121
mp 52097 52104 52122
gen 52123
gen 52124
mp 41 52092 52125
intro 52126
+ 127 18
= 52128 1
+ 34692 5
= 52130 1
+ 38753 1
+ 2903 1
= 52133 39462
spec 38702 17 38703
spec 52134 1 52135
= 52130 13
spec 34540 5 34541
refl 19
law 52139
subst 52137 18 38753 52138 52140
subst 52131 52132 31 52136 52141
= 1 52130
+ 34692 1
= 52144 39461
spec 29387 5 29388
spec 52145 1 52146
subst 52143 19 20 52147 52140
subst 52129 19 31 52142 52148
gen 52149
gen 52150
gen 52151
mp 35 52127 52152
intro 52153
+ 17 13
+ 150 17
= 1 52156
spec 29387 1 29388
spec 38701 5 52158
refl 26
law 52160
subst 52157 26 52155 52159 52161
= 52128 128
refl 20
law 52164
subst 52163 8 13 39001 52165
subst 52129 52155 26 52162 52166
subst 52131 20 26 52167 52147
gen 52168
gen 52169
gen 52170
mp 30 52154 52171
intro 52172
+ 18 208
+ 17 50659
= 52174 52175
imp 21 52176
all 52177
+ 8 0
+ 5 41300
= 52179 52180
ind 21
+ 18 0
= 52183 1
= 18 25
= 1 34572
refl 41300
law 52187
subst 52186 41300 1 41304 52188
refl 8
law 52190
subst 52185 1 41300 52189 52191
add0 8
law 52193
subst 52184 8 52180 52192 52194
mp 52181 52182 52195
+ 34692 6
= 52197 1
s 19
s 52130
= 52200 1
s 20
s 52128
= 52203 1
+ 17 9
+ 127 50672
= 52206 128
refl 52205
law 52208
subst 52207 9 50659 50680 52209
= 1 52206
addS 17 8
law 52212
subst 52211 52205 52202 52213 52209
subst 52204 52205 52175 52210 52214
= 52200 208
refl 52199
law 52217
subst 52216 19 20 4045 52218
subst 52201 52202 52175 52215 52219
addS 18 1
law 52221
subst 52198 52199 52175 52220 52222
intro 52223
gen 52224
mp 52178 52196 52225
gen 52226
gen 52227
mp 24 52173 52228
intro 52229
= 50659 41263
imp 14 52231
all 52232
= 41300 2
ind 14
= 1 47428
refl 2
law 52237
subst 52236 2 1 45669 52238
subst 51629 1 2 52239 41304
mp 52234 52235 52240
s 13
= 1 41266
spec 11 1 4045
spec 10 5 52244
subst 52243 41263 52242 52245 41316
= 50672 208
refl 9
law 52248
subst 52247 8 13 4045 52249
subst 50673 52242 41263 52246 52250
subst 50910 9 41263 52251 50677
intro 52252
gen 52253
mp 52233 52241 52254
gen 52255
mp 16 52230 52256
intro 52257
+ 6 208
s 50659
= 52259 52260
imp 10 52261
all 52262
+ 208 0
= 52264 41301
ind 10
+ 6 0
= 52267 1
subst 50855 1 41300 52189 36300
add0 208
law 52270
subst 52268 208 41301 52269 52271
mp 52265 52266 52272
+ 183 6
= 52274 1
s 7
s 41269
= 52277 1
s 9
s 50672
= 52280 208
refl 52279
law 52282
subst 52281 9 50659 50680 52283
= 52277 208
refl 52276
law 52286
subst 52285 7 9 4045 52287
subst 52278 52279 52260 52284 52288
addS 6 1
law 52290
subst 52275 52276 52260 52289 52291
intro 52292
gen 52293
mp 52263 52273 52294
gen 52295
mp 12 52258 52296
intro 52297
+ 0 208
= 52299 208
imp 3 52300
all 52301
+ 0 0
= 52303 0
ind 3
add0 0
law 52306
mp 52304 52305 52307
+ 0 6
= 52309 1
s 2
s 47428
= 52312 208
refl 52311
law 52314
subst 52313 2 1 4045 52315
addS 0 1
law 52317
subst 52310 52311 208 52316 52318
intro 52319
gen 52320
mp 52302 52308 52321
mp 4 52298 52322"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n9) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n4))) → False)) → False) → (((∀ n18 : Nat, ((n3 = ((n18 * (Nat.succ ((Nat.succ n16) * n4))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False))))) → ((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n6))) → False)) → False) → (((∀ n18 : Nat, ((n5 = ((n18 * (Nat.succ ((Nat.succ n16) * n6))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False))))) → ((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n8))) → False)) → False) → (((∀ n18 : Nat, ((n7 = ((n18 * (Nat.succ ((Nat.succ n16) * n8))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False))))) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n11) + n18) = (Nat.succ ((Nat.succ n9) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n9) * n17))) + n11)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n9) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n18) * n4))) → False)) → False) → (((∀ n21 : Nat, ((n3 = ((n21 * (Nat.succ ((Nat.succ n18) * n4))) + n20)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n12)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n2) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n18) * n6))) → False)) → False) → (((∀ n21 : Nat, ((n5 = ((n21 * (Nat.succ ((Nat.succ n18) * n6))) + n20)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ (n11 * n12)) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + (n11 * n12))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n10) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n18) * n8))) → False)) → False) → (((∀ n21 : Nat, ((n7 = ((n21 * (Nat.succ ((Nat.succ n18) * n8))) + n20)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n9) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n9) * n17))) + n13)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n9) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n18) * n4))) → False)) → False) → (((∀ n22 : Nat, ((n3 = ((n22 * (Nat.succ ((Nat.succ n18) * n4))) + n21)) → False)) → False) → False)) → False) → (((((n21 = 0) → (n20 = 0)) → ((((n21 = 0) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, (((∀ n24 : Nat, (((n0 + (n21 * n23)) = ((n1 + n22) + (n21 * n24))) → False)) → False) → False)) → False) → ((((((∀ n23 : Nat, (((n21 * n23) = n22) → False)) → False) → (n20 = 0)) → (((((∀ n23 : Nat, (((n21 * n23) = n22) → False)) → False) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25))) → False)) → False) → False)) → False) → False)) → False) → (n20 = (Nat.succ 0))) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25))) → False)) → False) → False)) → False) → False)) → False) → False) → (n20 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n14)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n2) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n18) * n6))) → False)) → False) → (((∀ n22 : Nat, ((n5 = ((n22 * (Nat.succ ((Nat.succ n18) * n6))) + n21)) → False)) → False) → False)) → False) → (((((n21 = 0) → (n20 = 0)) → ((((n21 = 0) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, (((∀ n24 : Nat, (((n0 + (n21 * n23)) = ((n1 + n22) + (n21 * n24))) → False)) → False) → False)) → False) → ((((((∀ n23 : Nat, (((n21 * n23) = n22) → False)) → False) → (n20 = 0)) → (((((∀ n23 : Nat, (((n21 * n23) = n22) → False)) → False) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25))) → False)) → False) → False)) → False) → False)) → False) → (n20 = (Nat.succ 0))) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25))) → False)) → False) → False)) → False) → False)) → False) → False) → (n20 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n10) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n18) * n8))) → False)) → False) → (((∀ n22 : Nat, ((n7 = ((n22 * (Nat.succ ((Nat.succ n18) * n8))) + n21)) → False)) → False) → False)) → False) → (((((n21 = 0) → (n20 = 0)) → ((((n21 = 0) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, (((∀ n24 : Nat, (((n0 + (n21 * n23)) = ((n1 + n22) + (n21 * n24))) → False)) → False) → False)) → False) → ((((((∀ n23 : Nat, (((n21 * n23) = n22) → False)) → False) → (n20 = 0)) → (((((∀ n23 : Nat, (((n21 * n23) = n22) → False)) → False) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25))) → False)) → False) → False)) → False) → False)) → False) → (n20 = (Nat.succ 0))) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25))) → False)) → False) → False)) → False) → False)) → False) → False) → (n20 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n15 = (n13 * n14))))))))))))))))))))))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n9)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n4)))) ∧ (∃ n18 : Nat, (n3 = ((n18 * (Nat.succ ((Nat.succ n16) * n4))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17))))))))) → ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n6)))) ∧ (∃ n18 : Nat, (n5 = ((n18 * (Nat.succ ((Nat.succ n16) * n6))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17))))))))) → ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n8)))) ∧ (∃ n18 : Nat, (n7 = ((n18 * (Nat.succ ((Nat.succ n16) * n8))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ n11) + n18) = (Nat.succ ((Nat.succ n9) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n9) * n17))) + n11)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n9)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n18) * n4)))) ∧ (∃ n21 : Nat, (n3 = ((n21 * (Nat.succ ((Nat.succ n18) * n4))) + n20)))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n12)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n2)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n18) * n6)))) ∧ (∃ n21 : Nat, (n5 = ((n21 * (Nat.succ ((Nat.succ n18) * n6))) + n20)))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ (n11 * n12)) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + (n11 * n12))))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n10)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n18) * n8)))) ∧ (∃ n21 : Nat, (n7 = ((n21 * (Nat.succ ((Nat.succ n18) * n8))) + n20)))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n9) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n9) * n17))) + n13)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n9)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n18) * n4)))) ∧ (∃ n22 : Nat, (n3 = ((n22 * (Nat.succ ((Nat.succ n18) * n4))) + n21)))) ∧ (((n21 = 0) → (n20 = 0)) ∧ (((n21 = 0) → False) → (∃ n22 : Nat, ((∃ n23 : Nat, (∃ n24 : Nat, ((n0 + (n21 * n23)) = ((n1 + n22) + (n21 * n24))))) ∧ (((∃ n23 : Nat, ((n21 * n23) = n22)) → (n20 = 0)) ∧ (((∃ n23 : Nat, ((n21 * n23) = n22)) → False) → (((∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25)))))) → (n20 = (Nat.succ 0))) ∧ (((∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25)))))) → False) → (n20 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n14)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n2)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n18) * n6)))) ∧ (∃ n22 : Nat, (n5 = ((n22 * (Nat.succ ((Nat.succ n18) * n6))) + n21)))) ∧ (((n21 = 0) → (n20 = 0)) ∧ (((n21 = 0) → False) → (∃ n22 : Nat, ((∃ n23 : Nat, (∃ n24 : Nat, ((n0 + (n21 * n23)) = ((n1 + n22) + (n21 * n24))))) ∧ (((∃ n23 : Nat, ((n21 * n23) = n22)) → (n20 = 0)) ∧ (((∃ n23 : Nat, ((n21 * n23) = n22)) → False) → (((∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25)))))) → (n20 = (Nat.succ 0))) ∧ (((∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25)))))) → False) → (n20 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n10)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n18) * n8)))) ∧ (∃ n22 : Nat, (n7 = ((n22 * (Nat.succ ((Nat.succ n18) * n8))) + n21)))) ∧ (((n21 = 0) → (n20 = 0)) ∧ (((n21 = 0) → False) → (∃ n22 : Nat, ((∃ n23 : Nat, (∃ n24 : Nat, ((n0 + (n21 * n23)) = ((n1 + n22) + (n21 * n24))))) ∧ (((∃ n23 : Nat, ((n21 * n23) = n22)) → (n20 = 0)) ∧ (((∃ n23 : Nat, ((n21 * n23) = n22)) → False) → (((∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25)))))) → (n20 = (Nat.succ 0))) ∧ (((∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n23 * n23) + (n21 * n24)) = (n22 + (n21 * n25)))))) → False) → (n20 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n20))))))))))))))) → (n15 = (n13 * n14))))))))))))))))))))))))))))) :=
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
