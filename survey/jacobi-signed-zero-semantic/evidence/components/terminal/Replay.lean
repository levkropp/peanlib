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
= 25 104
imp 348 10
all 349
imp 350 10
* 24 26
s 352
= 32 353
imp 354 10
all 355
imp 356 10
* 2 353
+ 358 6
= 33 359
imp 360 10
all 361
imp 362 10
imp 363 10
imp 357 364
imp 365 10
= 85 6
imp 367 10
all 368
imp 369 10
= 90 14
imp 371 10
all 372
imp 373 10
= 2 6
imp 96 375
imp 374 376
all 377
imp 378 10
imp 370 379
imp 380 10
imp 366 381
imp 351 382
all 383
all 384
+ 5 2
s 104
* 387 6
s 388
= 386 389
imp 390 10
all 391
imp 392 10
* 2 389
+ 394 4
= 14 395
imp 396 10
all 397
imp 398 10
imp 399 10
imp 393 400
imp 401 10
= 32 26
imp 403 10
all 404
imp 405 10
* 1 4
s 407
= 25 408
imp 409 10
all 410
imp 411 10
* 2 408
+ 413 14
= 104 414
imp 415 10
all 416
imp 417 10
imp 418 10
imp 412 419
imp 420 10
v n10
* 5 422
s 423
= 32 424
imp 425 10
all 426
imp 427 10
v n11
* 2 424
+ 430 6
= 429 431
imp 432 10
all 433
imp 434 10
imp 435 10
imp 428 436
imp 437 10
= 2 82
imp 439 118
imp 439 10
v n15
* 0 6
+ 442 443
v n14
+ 445 14
* 0 2
+ 446 447
= 444 448
imp 449 10
all 450
imp 451 10
imp 452 10
all 453
imp 454 10
* 14 2
= 456 6
imp 457 10
all 458
imp 459 10
imp 460 266
imp 460 10
+ 192 105
+ 0 107
= 463 464
imp 465 10
all 466
imp 467 10
imp 468 10
all 469
imp 470 10
imp 471 10
all 472
imp 473 10
= 14 83
imp 474 475
imp 474 10
= 14 84
imp 477 478
imp 479 10
imp 476 480
imp 481 10
imp 462 482
imp 483 10
imp 461 484
imp 485 10
imp 486 10
imp 455 487
imp 488 10
imp 489 10
all 490
imp 491 10
imp 441 492
imp 493 10
imp 440 494
imp 495 10
imp 496 10
imp 438 497
imp 498 10
imp 499 10
all 500
imp 501 10
* 14 6
s 503
+ 504 2
s 1
* 506 4
s 507
= 505 508
imp 509 10
all 510
imp 511 10
* 2 508
+ 513 503
= 104 514
imp 515 10
all 516
imp 517 10
imp 518 10
imp 512 519
imp 520 10
imp 521 10
imp 502 522
imp 523 10
imp 524 10
imp 421 525
imp 526 10
imp 527 10
all 528
imp 529 10
imp 530 10
all 531
imp 532 10
imp 406 533
all 534
imp 535 10
imp 402 536
imp 537 10
imp 538 10
imp 156 539
imp 540 10
imp 541 10
all 542
imp 543 10
imp 544 10
all 545
imp 546 10
= 3 389
imp 548 10
all 549
imp 550 10
+ 394 0
= 14 552
imp 553 10
all 554
imp 555 10
imp 556 10
imp 551 557
imp 558 10
* 1 282
s 560
= 32 561
imp 562 10
all 563
imp 564 10
* 2 561
+ 566 6
= 422 567
imp 568 10
all 569
imp 570 10
imp 571 10
imp 565 572
imp 573 10
imp 574 522
imp 575 10
imp 576 10
imp 421 577
imp 578 10
imp 579 10
all 580
imp 581 10
imp 582 10
all 583
imp 584 10
imp 406 585
all 586
imp 587 10
imp 559 588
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
s 84
* 600 6
+ 0 601
* 600 2
+ 82 603
= 602 604
imp 605 10
all 606
imp 607 10
imp 608 10
all 609
imp 610 10
+ 282 503
+ 40 456
= 612 613
imp 614 10
all 615
imp 616 10
imp 617 10
all 618
imp 619 10
imp 620 10
imp 374 621
imp 622 10
imp 623 10
imp 381 624
imp 625 10
imp 626 10
all 627
imp 628 10
imp 611 629
imp 629 611
imp 631 10
imp 630 632
imp 633 10
imp 599 634
imp 547 635
imp 385 636
all 637
all 638
all 639
all 640
all 641
all 642
all 643
imp 644 10
imp 81 645
imp 646 10
imp 347 647"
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
s 51
+ 246 1
= 247 5
imp 248 89
all 249
imp 250 89
= 59 17
imp 252 89
all 253
imp 254 89
= 1 51
imp 256 89
= 1 5
imp 257 258
imp 255 259
all 260
imp 261 89
imp 251 262
imp 263 89
imp 264 257
all 265
+ 51 1
= 267 5
imp 268 89
all 269
imp 270 89
= 25 69
imp 272 89
all 273
imp 274 89
imp 271 275
all 276
all 277
= 70 5
imp 279 89
all 280
imp 281 89
imp 207 123
imp 282 283
all 284
all 285
= 48 5
imp 287 89
all 288
imp 289 89
imp 290 206
all 291
imp 255 119
imp 282 293
all 294
all 295
= 59 51
imp 297 89
all 298
imp 299 89
imp 300 256
all 301
= 7 17
imp 303 89
all 304
imp 305 89
imp 215 306
all 307
all 308
s 142
+ 310 1
v n5
s 312
= 311 313
imp 314 89
all 315
imp 316 89
* 310 5
+ 318 127
= 319 312
* 310 1
+ 321 17
= 322 312
imp 323 219
imp 320 324
imp 317 325
all 326
all 327
all 328
all 329
all 330
all 331
s 127
= 184 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 17
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
= 7 333
imp 347 89
all 348
imp 349 89
+ 338 5
= 351 142
imp 352 89
all 353
imp 354 89
imp 355 89
imp 350 356
imp 357 89
imp 358 119
imp 346 359
all 360
all 361
all 362
all 363
* 183 127
s 365
= 7 366
imp 367 89
all 368
imp 369 89
* 1 366
+ 371 5
= 142 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
* 366 1
+ 380 5
= 381 142
imp 382 89
all 383
imp 384 89
imp 385 89
imp 370 386
imp 387 89
imp 379 388
all 389
all 390
all 391
all 392
* 333 142
s 394
= 184 395
imp 396 89
all 397
imp 398 89
* 1 395
+ 400 17
= 312 401
imp 402 89
all 403
imp 404 89
imp 405 89
imp 399 406
imp 407 89
= 7 395
imp 409 89
all 410
imp 411 89
+ 400 5
= 312 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 420 119
imp 408 421
all 422
all 423
all 424
all 425
all 426
* 51 5
s 428
= 247 429
imp 430 89
all 431
imp 432 89
* 1 429
+ 434 51
= 17 435
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
+ 333 1
= 443 429
imp 444 89
all 445
imp 446 89
+ 434 127
= 17 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 447 453
imp 454 89
= 7 0
imp 456 89
all 457
imp 458 89
v n8
* 310 460
s 461
= 7 462
imp 463 89
all 464
imp 465 89
v n9
* 1 462
+ 468 5
= 467 469
imp 470 89
all 471
imp 472 89
imp 473 89
imp 466 474
imp 475 89
= 5 0
imp 206 477
v n13
+ 479 163
v n12
+ 481 17
* 127 1
+ 482 483
= 480 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
= 17 0
imp 282 492
imp 282 89
* 17 17
* 142 5
+ 495 496
* 142 1
+ 127 498
= 497 499
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 506 89
all 507
imp 508 89
= 17 51
imp 509 510
imp 509 89
= 17 246
imp 512 513
imp 514 89
imp 511 515
imp 516 89
imp 494 517
imp 518 89
imp 493 519
imp 520 89
imp 521 89
imp 491 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 207 527
imp 528 89
imp 478 529
imp 530 89
imp 531 89
imp 476 532
imp 533 89
imp 534 89
all 535
imp 536 89
s 69
+ 538 1
s 333
* 540 142
s 541
= 539 542
imp 543 89
all 544
imp 545 89
* 1 542
+ 547 69
= 312 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
imp 555 89
imp 537 556
imp 557 89
imp 558 89
imp 408 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 459 567
all 568
imp 569 89
imp 455 570
imp 571 89
imp 572 89
imp 442 573
imp 574 89
imp 575 89
all 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 256
all 582
all 583
all 584
all 585
all 586
s 310
* 588 5
s 589
= 443 590
imp 591 89
all 592
imp 593 89
* 1 590
+ 595 127
= 17 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 594 601
imp 602 89
= 7 313
imp 604 89
all 605
imp 606 89
* 310 467
s 608
= 7 609
imp 610 89
all 611
imp 612 89
v n10
* 1 609
+ 615 5
= 614 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 613 621
imp 622 89
v n14
+ 624 163
+ 479 17
+ 626 483
= 625 627
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 522
imp 635 89
imp 636 89
all 637
imp 638 89
imp 207 639
imp 640 89
imp 478 641
imp 642 89
imp 643 89
imp 623 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 649 556
imp 650 89
imp 651 89
imp 408 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 607 660
all 661
imp 662 89
imp 603 663
imp 664 89
imp 665 89
imp 442 666
imp 667 89
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
imp 673 89
v n6
s 675
* 676 5
s 677
= 311 678
imp 679 89
all 680
imp 681 89
* 1 678
+ 683 142
= 17 684
imp 685 89
all 686
imp 687 89
imp 688 89
imp 682 689
imp 690 89
v n7
= 7 692
imp 693 89
all 694
imp 695 89
v n11
* 310 697
s 698
= 7 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 5
= 481 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
v n16
+ 713 163
v n15
+ 715 17
+ 716 483
= 714 717
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 522
imp 725 89
imp 726 89
all 727
imp 728 89
imp 207 729
imp 730 89
imp 478 731
imp 732 89
imp 733 89
imp 712 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 556
imp 740 89
imp 741 89
imp 408 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 696 750
all 751
imp 752 89
imp 691 753
imp 754 89
imp 755 89
imp 442 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
* 313 675
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 692 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
+ 697 163
+ 614 17
+ 781 483
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 522
imp 790 89
imp 791 89
all 792
imp 793 89
imp 207 794
imp 795 89
imp 478 796
imp 797 89
imp 798 89
imp 779 799
imp 800 89
imp 801 89
all 802
imp 803 89
= 17 59
imp 805 89
imp 804 806
imp 807 89
imp 808 89
imp 764 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 674 817
all 818
all 819
all 820
all 821
all 822
all 823
imp 231 89
all 825
imp 826 89
imp 827 206
all 828
imp 255 255
imp 102 830
all 831
imp 832 89
imp 92 833
imp 834 89
imp 835 89
imp 102 836
imp 837 89
all 838
imp 271 212
all 840
= 267 6
imp 842 89
all 843
imp 844 89
all 845
= 351 17
imp 847 89
all 848
imp 849 89
imp 850 89
imp 350 851
imp 852 89
imp 853 89
all 854
imp 855 89
all 856
all 857
= 7 127
imp 859 89
all 860
imp 861 89
+ 69 1
= 863 127
imp 864 89
imp 862 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 271 873
all 874
all 875
= 1 127
imp 492 877
= 267 127
imp 879 89
all 880
imp 881 89
+ 483 5
= 883 142
imp 884 89
all 885
imp 886 89
imp 887 89
imp 862 888
imp 889 89
imp 882 890
imp 891 89
imp 878 892
imp 893 89
imp 867 894
all 895
all 896
all 897
all 898
= 1 17
imp 477 900
= 267 17
imp 902 89
all 903
imp 904 89
+ 70 5
= 906 127
imp 907 89
all 908
imp 909 89
imp 910 89
imp 306 911
imp 912 89
imp 905 913
imp 914 89
imp 901 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 188 123
all 923
all 924
= 59 127
imp 926 89
all 927
imp 928 89
= 59 142
imp 930 89
all 931
imp 932 89
imp 929 255
imp 933 934
all 935
imp 936 89
imp 255 937
imp 938 89
imp 939 89
imp 929 940
imp 941 89
imp 933 255
imp 929 943
all 944
imp 945 89
imp 929 946
imp 947 89
imp 948 89
imp 255 949
imp 950 89
imp 942 951
all 952
all 953
all 954
= 483 17
imp 956 89
all 957
imp 958 89
= 483 18
imp 960 89
all 961
imp 962 89
= 483 5
imp 964 89
all 965
imp 966 89
imp 963 967
imp 959 968
all 969
all 970
all 971
imp 963 959
imp 967 973
all 974
all 975
all 976
+ 17 163
+ 0 483
= 978 979
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 986 282
all 987
all 988
* 312 5
+ 142 990
* 312 1
+ 127 992
= 991 993
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
+ 127 990
+ 17 992
= 1001 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
= 991 1002
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1009 1016
imp 1000 1017
all 1018
all 1019
all 1020
all 1021
+ 127 496
+ 17 498
= 1023 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
+ 17 496
= 1032 499
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1031 1039
all 1040
all 1041
all 1042
= 498 127
imp 1044 89
all 1045
imp 1046 89
imp 1031 1009
imp 1047 1048
all 1049
all 1050
all 1051
all 1052
imp 282 986
all 1054
all 1055
= 59 312
imp 1057 89
all 1058
imp 1059 89
imp 1060 255
imp 933 1061
all 1062
imp 1063 89
imp 933 1064
imp 1065 89
imp 1066 89
imp 929 1067
imp 1068 89
imp 929 1061
all 1070
imp 1071 89
imp 933 1072
imp 1073 89
imp 1074 89
imp 255 1075
imp 1076 89
imp 1069 1077
imp 1000 1078
all 1079
all 1080
all 1081
all 1082
imp 492 477
= 7 142
imp 1085 89
all 1086
imp 1087 89
* 127 17
+ 1089 1
= 1090 142
imp 1091 89
imp 1088 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 882 1097
imp 1098 89
imp 1084 1099
imp 1100 89
imp 867 1101
all 1102
all 1103
all 1104
all 1105
imp 477 206
imp 905 870
imp 1108 89
imp 1107 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
all 1114
all 1115
= 443 312
imp 1117 89
all 1118
imp 1119 89
* 142 127
+ 1121 17
= 1122 312
imp 1123 89
imp 1120 1124
imp 1125 89
= 7 312
imp 1127 89
all 1128
imp 1129 89
+ 496 1
= 1131 312
imp 1132 89
imp 1130 1133
imp 1134 89
= 127 5
= 17 1
imp 1137 89
imp 1136 1138
imp 1139 89
imp 1135 1140
imp 1126 1141
all 1142
all 1143
all 1144
all 1145
all 1146
all 1147
imp 894 867
imp 1101 1149
imp 882 1150
all 1151
all 1152
all 1153
all 1154
imp 894 864
imp 1101 1156
all 1157
all 1158
all 1159
all 1160
+ 142 483
= 978 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 917 1169
all 1170
all 1171
all 1172
= 127 0
= 5 17
imp 1174 1175
= 267 142
imp 1177 89
all 1178
imp 1179 89
= 184 142
imp 1181 89
all 1182
imp 1183 89
+ 498 17
= 1185 127
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1180 1192
imp 1193 89
imp 1176 1194
imp 1195 89
imp 1060 943
all 1197
imp 1198 89
imp 929 1199
imp 1200 89
imp 1201 89
imp 933 1202
imp 1203 89
imp 1077 1204
imp 1196 1205
all 1206
all 1207
all 1208
all 1209
= 25 127
imp 1211 89
all 1212
imp 1213 89
imp 942 89
all 1215
imp 1216 89
imp 1214 1217
all 1218
all 1219
all 1220
all 1217
all 1222
imp 282 967
imp 959 1224
all 1225
all 1226
all 1227
* 1089 1
= 1229 163
imp 1230 89
all 1231
imp 1232 89
imp 282 1233
all 1234
all 1235
all 1236
imp 492 89
imp 1233 282
imp 1238 1239
all 1240
all 1241
all 1242
= 483 312
imp 1244 89
all 1245
imp 1246 89
= 483 142
imp 1248 89
all 1249
imp 1250 89
= 59 675
imp 1252 89
all 1253
imp 1254 89
imp 1060 933
imp 1255 1256
all 1257
imp 1258 89
imp 1251 1259
imp 1260 89
imp 1261 89
imp 1247 1262
imp 1263 89
* 17 312
= 59 1265
imp 1266 89
all 1267
imp 1268 89
* 17 142
= 59 1270
imp 1271 89
all 1272
imp 1273 89
* 17 127
= 59 1275
imp 1276 89
all 1277
imp 1278 89
imp 1274 1279
imp 1269 1280
imp 1264 1281
all 1282
all 1283
all 1284
all 1285
all 1286
imp 119 282
all 1288
all 1289
imp 255 256
imp 929 1291
all 1292
= 55 17
imp 1294 89
all 1295
imp 1296 89
imp 255 300
imp 929 1298
all 1299
imp 1300 89
imp 97 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1293 1306
all 1307
all 1308
= 483 69
imp 1310 89
all 1311
imp 1312 89
imp 959 1313
all 1314
all 1315
all 1316
imp 929 256
imp 255 1318
all 1319
= 59 1089
imp 1321 89
all 1322
imp 1323 89
imp 1324 929
imp 929 1324
imp 1326 89
imp 1325 1327
imp 1328 89
imp 1320 1329
all 1330
all 1331
all 1332
imp 933 256
imp 255 1334
all 1335
imp 1324 255
imp 255 1324
imp 1338 89
imp 1337 1339
imp 1340 89
imp 1336 1341
all 1342
all 1343
all 1344
= 247 127
imp 1346 89
all 1347
imp 1348 89
imp 257 877
imp 933 1350
all 1351
imp 1352 89
imp 1349 1353
imp 1354 89
imp 959 89
imp 1356 967
imp 1313 1357
imp 1357 1313
imp 1359 89
imp 1358 1360
imp 1361 89
imp 1355 1362
all 1363
all 1364
all 1365
imp 959 967
imp 967 959
imp 1368 89
imp 1367 1369
imp 1370 89
imp 1031 1371
all 1372
all 1373
all 1374
+ 495 990
+ 142 992
= 1376 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
= 1376 993
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1387 1397
imp 1397 1387
imp 1399 89
imp 1398 1400
imp 1401 89
imp 1031 1402
all 1403
all 1404
all 1405
* 675 5
+ 312 1407
* 675 1
+ 142 1409
= 1408 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
= 992 142
imp 1418 89
all 1419
imp 1420 89
imp 1421 477
imp 1421 89
* 692 5
+ 495 1424
* 692 1
+ 675 1426
= 1425 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
= 5 51
imp 1437 1438
imp 1437 89
= 5 246
imp 1440 1441
imp 1442 89
imp 1439 1443
imp 1444 89
imp 1423 1445
imp 1446 89
imp 1422 1447
imp 1448 89
= 992 127
imp 1450 89
all 1451
imp 1452 89
imp 1453 206
imp 1453 89
+ 312 1426
= 1425 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 256
imp 1466 89
= 1 246
imp 1468 1469
imp 1470 89
imp 1467 1471
imp 1472 89
imp 1455 1473
imp 1474 89
imp 1454 1475
imp 1476 89
imp 1477 119
imp 1449 1478
imp 1417 1479
all 1480
all 1481
all 1482
all 1483
all 1484
+ 17 142
+ 1486 990
+ 17 127
+ 1488 992
= 1487 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 1000
all 1497
all 1498
all 1499
all 1500
= 142 0
imp 1502 477
imp 1502 89
+ 675 1424
+ 312 17
+ 1506 1426
= 1505 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
= 1409 5
imp 1515 89
all 1516
imp 1517 89
imp 1518 492
imp 1518 89
* 460 5
+ 495 1521
* 460 1
+ 127 1523
= 1522 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 510
imp 1534 89
imp 1536 513
imp 1537 89
imp 1535 1538
imp 1539 89
imp 1520 1540
imp 1541 89
imp 1519 1542
imp 1543 89
imp 1544 89
imp 1514 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1504 1550
imp 1551 89
imp 1503 1552
imp 1553 89
imp 1502 206
imp 1518 477
imp 1534 1438
imp 1536 1441
imp 1558 89
imp 1557 1559
imp 1560 89
imp 1520 1561
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 89
imp 1514 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1504 1571
imp 1572 89
imp 1555 1573
imp 1574 89
imp 1575 119
imp 1554 1576
all 1577
all 1578
all 1579
all 1580
all 1581
s 318
= 443 1583
imp 1584 89
all 1585
imp 1586 89
* 1 1583
+ 1588 127
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1587 1594
imp 1595 89
* 310 614
s 1597
= 7 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 5
= 697 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
+ 715 163
+ 624 17
+ 1613 483
= 1612 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 522
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 207 1626
imp 1627 89
imp 478 1628
imp 1629 89
imp 1630 89
imp 1611 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 556
imp 1637 89
imp 1638 89
imp 408 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1130 1647
all 1648
imp 1649 89
imp 1596 1650
imp 1651 89
imp 1652 89
imp 442 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
* 333 692
s 1662
= 7 1663
imp 1664 89
all 1665
imp 1666 89
* 1 1663
+ 1668 5
= 460 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1667 1674
imp 1675 89
+ 481 163
+ 697 17
+ 1678 483
= 1677 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 522
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 207 1691
imp 1692 89
imp 478 1693
imp 1694 89
imp 1695 89
imp 1676 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
= 992 5
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1701 1706
imp 1707 89
imp 1708 89
imp 1184 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 967 1717
imp 1717 967
imp 1719 89
imp 1718 1720
imp 1721 89
imp 1661 1722
all 1723
all 1724
imp 264 1725
all 1726
all 1727
all 1728
all 1729
all 1730
* 0 0
+ 1732 1
= 1733 0
imp 1734 89
all 1735
imp 1736 89
* 51 51
= 267 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
imp 201 89
imp 1746 219
all 1747
all 1748
* 5 5
s 1750
+ 1751 1
* 6 6
= 1752 1753
imp 1754 89
all 1755
imp 1756 89
all 1757
+ 1750 1
= 1759 1750
imp 1760 89
all 1761
imp 1762 89
imp 1757 89
imp 1763 1764
imp 1765 89
all 1766
= 1759 17
imp 1768 89
all 1769
imp 1770 89
= 184 1753
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1771 1776
imp 1777 89
= 1759 333
imp 1779 89
all 1780
imp 1781 89
+ 540 1
= 1783 1753
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1778 1793
all 1794
all 1795
imp 1778 89
all 1797
imp 1798 89
all 1799
imp 1438 89
imp 264 89
imp 202 1802
imp 1801 1803
imp 282 1804
all 1805
all 1806
= 247 17
imp 1808 89
all 1809
imp 1810 89
imp 201 1802
imp 1811 1812
imp 282 1813
all 1814
all 1815
= 311 127
imp 1817 89
all 1818
imp 1819 89
s 161
+ 1821 1
= 1822 163
imp 1823 89
all 1824
imp 1825 89
imp 123 1826
imp 905 1827
imp 1820 1828
all 1829
all 1830
all 1831
all 1832
= 7 1750
imp 1834 89
all 1835
imp 1836 89
imp 251 1837
all 1838
imp 1778 306
imp 1811 1840
all 1841
all 1842
all 1840
imp 251 1844
all 1845
imp 258 89
imp 1847 89
imp 257 1848
imp 1849 89
imp 1850 89
imp 255 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1802 1856
imp 251 1857
all 1858
imp 477 89
imp 207 1860
imp 282 1861
all 1862
all 1863
imp 306 89
imp 251 1865
imp 1866 89
imp 1867 89
imp 255 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1802 1873
imp 251 1874
all 1875
+ 495 1
= 1877 127
imp 1878 89
all 1879
imp 1880 89
= 1759 127
imp 1882 89
all 1883
imp 1884 89
= 443 1753
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1885 1890
imp 1891 89
imp 1892 123
imp 1881 1893
all 1894
all 1895
all 1896
all 1893
imp 255 89
imp 1898 1899
imp 251 1900
all 1901
imp 1902 89
imp 251 1903
imp 1904 89
imp 264 1905
imp 1905 264
imp 1907 89
imp 1906 1908
imp 1909 89
all 1910
imp 929 89
imp 219 1912
imp 251 1913
all 1914
imp 257 900
imp 929 1916
all 1917
imp 1918 89
imp 1811 1919
imp 1920 89
imp 1915 1921
imp 1775 1922
imp 1811 1923
all 1924
all 1925
s 246
= 247 1927
imp 1928 89
all 1929
imp 1930 89
= 59 1927
imp 1932 89
all 1933
imp 1934 89
= 1 1927
imp 257 1936
imp 1935 1937
all 1938
imp 1939 89
imp 1931 1940
imp 1941 89
imp 1676 556
imp 1943 89
imp 1944 89
imp 408 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 459 1953
all 1954
imp 1955 89
imp 455 1956
imp 1957 89
imp 1958 89
imp 442 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 256
all 1968
all 1969
all 1970
* 333 460
s 1972
= 7 1973
imp 1974 89
all 1975
imp 1976 89
* 1 1973
+ 1978 5
= 467 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1977 1984
imp 1985 89
imp 1986 556
imp 1987 89
imp 1988 89
imp 408 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 607 1997
all 1998
imp 1999 89
imp 603 2000
imp 2001 89
imp 2002 89
imp 442 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
* 333 614
s 2012
= 7 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 5
= 697 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
imp 2026 556
imp 2027 89
imp 2028 89
imp 408 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 696 2037
all 2038
imp 2039 89
imp 691 2040
imp 2041 89
imp 2042 89
imp 442 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
* 310 312
s 2052
= 7 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 5
= 675 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 806
imp 2067 89
imp 2068 89
imp 2051 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2011 2077
all 2078
all 2079
all 2080
all 2081
* 333 467
s 2083
= 7 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 5
= 614 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 2097 556
imp 2098 89
imp 2099 89
imp 408 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 1130 2108
all 2109
imp 2110 89
imp 1596 2111
imp 2112 89
imp 2113 89
imp 442 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
* 183 675
s 2123
= 7 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 5
= 692 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 1706
imp 2138 89
imp 2139 89
imp 1184 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 967 2148
imp 2148 967
imp 2150 89
imp 2149 2151
imp 2152 89
imp 2122 2153
all 2154
all 2155
imp 264 2156
all 2157
all 2158
all 2159
imp 264 207
all 2161
imp 1000 1496
all 2163
all 2164
all 2165
all 2166
+ 127 17
+ 2168 992
= 991 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
= 498 5
imp 2177 89
all 2178
imp 2179 89
imp 2180 1000
imp 1000 2180
imp 2182 89
imp 2181 2183
imp 2184 89
imp 2176 2185
all 2186
all 2187
all 2188
all 2189
imp 959 206
imp 1387 256
imp 1387 89
imp 2193 1469
imp 2194 89
imp 2192 2195
imp 2196 89
imp 1356 2197
imp 2198 89
imp 2191 2199
imp 2200 89
* 1927 1
= 2202 5
imp 2203 89
all 2204
imp 2205 89
imp 2206 959
imp 959 2206
imp 2208 89
imp 2207 2209
imp 2210 89
imp 2201 2211
all 2212
all 2213
all 2214
= 247 142
imp 2216 89
all 2217
imp 2218 89
= 1 142
imp 257 2220
imp 1060 2221
all 2222
imp 2223 89
imp 2219 2224
imp 2225 89
imp 1174 206
imp 1174 89
+ 148 1409
= 1408 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 1705 477
+ 127 1426
= 1425 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 1438
imp 2248 89
imp 2250 1441
imp 2251 89
imp 2249 2252
imp 2253 89
imp 1706 2254
imp 2255 89
imp 2237 2256
imp 2257 89
imp 2258 89
imp 2236 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2228 2264
imp 2265 89
imp 2227 2266
imp 2267 89
imp 2206 1000
imp 1000 2206
imp 2270 89
imp 2269 2271
imp 2272 89
imp 2268 2273
imp 2226 2274
all 2275
all 2276
all 2277
all 2278
imp 119 255
imp 2280 89
imp 293 2281
imp 2282 89
imp 257 2283
imp 1921 2284
all 2285
all 2286
imp 2201 89
all 2288
imp 2289 89
all 2290
all 2291
+ 1122 496
= 2293 1024
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
all 2300
all 2301
all 2302
imp 2268 89
all 2304
imp 2305 89
all 2306
all 2307
all 2308
= 184 312
imp 2310 89
all 2311
imp 2312 89
imp 2137 264
imp 2313 2314
all 2315
all 2316
* 313 5
s 2318
= 311 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 142
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
= 7 675
imp 2333 89
all 2334
imp 2335 89
imp 2336 1647
all 2337
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 442 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
= 443 2319
imp 2351 89
all 2352
imp 2353 89
+ 2324 127
= 17 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2336 2108
all 2363
imp 2364 89
imp 2362 2365
imp 2366 89
imp 2367 89
imp 442 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
* 1927 5
+ 127 2377
+ 0 2202
= 2378 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
+ 467 69
+ 460 70
= 2387 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 255 2396
imp 2397 89
imp 2398 89
imp 264 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2386 2404
imp 2404 2386
imp 2406 89
imp 2405 2407
imp 2408 89
imp 2376 2409
imp 2350 2410
imp 2317 2411
all 2412
all 2413
all 2414
all 2415
all 2416
all 2417
all 2418
= 184 675
imp 2420 89
all 2421
imp 2422 89
* 183 692
s 2424
= 7 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 5
= 460 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2438 379
imp 2423 2439
all 2440
all 2441
imp 2442 89
imp 1596 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
all 2451
all 2452
all 2453
all 2454
hyp
+ 312 496
+ 0 498
= 2457 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
= 246 0
imp 2467 477
= 267 246
imp 2469 89
all 2470
imp 2471 89
= 7 246
imp 2473 89
all 2474
imp 2475 89
* 246 17
+ 2477 1
= 2478 127
imp 2479 89
imp 2476 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2472 2485
imp 2486 89
imp 2468 2487
imp 2488 89
* 5 460
s 2490
+ 2491 1
s 183
* 2493 127
s 2494
= 2492 2495
imp 2496 89
all 2497
imp 2498 89
* 1 2495
+ 2500 2490
= 142 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2499 2506
imp 2507 89
imp 379 2508
imp 2423 2509
all 2510
all 2511
imp 1596 89
imp 2512 2513
imp 2514 89
imp 2515 89
imp 442 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
+ 675 992
= 1376 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
+ 51 498
= 1032 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2535 2543
imp 2543 2535
imp 2545 89
imp 2544 2546
imp 2547 89
imp 2524 2548
imp 2489 2549
imp 2466 2550
imp 1355 2551
all 2552
all 2553
all 2554
all 2555
+ 675 990
+ 0 992
= 2557 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
+ 51 17
= 2567 127
imp 1180 2568
= 143 51
imp 2570 89
all 2571
imp 2572 89
imp 2573 492
imp 2574 89
imp 2569 2575
imp 2576 89
= 2478 142
imp 2578 89
imp 2476 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2472 2584
imp 2585 89
imp 2468 2586
imp 2587 89
* 5 467
s 2589
+ 2590 1
= 2591 2495
imp 2592 89
all 2593
imp 2594 89
+ 2500 2589
= 142 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
imp 379 2603
imp 2423 2604
all 2605
all 2606
imp 2607 2513
imp 2608 89
imp 2609 89
imp 442 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
+ 17 990
= 2619 1377
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
+ 51 992
= 2619 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2627 2635
imp 2618 2636
imp 2588 2637
imp 2577 2638
imp 2566 2639
imp 2226 2640
all 2641
all 2642
all 2643
all 2644
all 2645
imp 2646 89
imp 2556 2647
imp 2648 89
imp 2649 89
imp 2455 2650
mp 2455 2456 2456
intro 2652
intro 2653
mp 2651 2456 2654
intro 2655
dne 2656
mp 2455 2456 2657
imp 2438 264
imp 2423 2659
all 2660
all 2661
+ 313 1
= 2663 678
imp 2664 89
all 2665
imp 2666 89
+ 683 312
= 17 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
imp 2675 753
imp 2676 89
imp 2677 89
imp 442 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
= 443 678
imp 2687 89
all 2688
imp 2689 89
+ 683 127
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2690 2696
imp 2697 89
imp 2698 2040
imp 2699 89
imp 2700 89
imp 442 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
+ 142 2377
= 2710 2379
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
+ 614 69
+ 467 70
= 2718 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 255 2727
imp 2728 89
imp 2729 89
imp 264 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2717 2735
imp 2735 2717
imp 2737 89
imp 2736 2738
imp 2739 89
imp 2709 2740
imp 2686 2741
imp 2662 2742
= 184 692
imp 2744 89
all 2745
imp 2746 89
* 183 460
s 2748
= 7 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 5
= 467 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
imp 2762 264
imp 2747 2763
all 2764
all 2765
s 692
* 2767 5
s 2768
= 311 2769
imp 2770 89
all 2771
imp 2772 89
* 1 2769
+ 2774 142
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2773 2780
imp 2781 89
= 7 460
imp 2783 89
all 2784
imp 2785 89
* 310 481
s 2787
= 7 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 5
= 479 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
v n17
+ 2802 163
+ 713 17
+ 2804 483
= 2803 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 522
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 207 2817
imp 2818 89
imp 478 2819
imp 2820 89
imp 2821 89
imp 2801 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 556
imp 2828 89
imp 2829 89
imp 408 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2786 2838
all 2839
imp 2840 89
imp 2782 2841
imp 2842 89
imp 2843 89
imp 442 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
= 443 2769
imp 2853 89
all 2854
imp 2855 89
+ 2774 127
= 17 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
* 333 697
s 2865
= 7 2866
imp 2867 89
all 2868
imp 2869 89
* 1 2866
+ 2871 5
= 481 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2870 2877
imp 2878 89
imp 2879 556
imp 2880 89
imp 2881 89
imp 408 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2786 2890
all 2891
imp 2892 89
imp 2864 2893
imp 2894 89
imp 2895 89
imp 442 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
+ 697 69
+ 614 70
= 2905 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 255 2914
imp 2915 89
imp 2916 89
imp 264 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2386 2922
imp 2922 2386
imp 2924 89
imp 2923 2925
imp 2926 89
imp 2904 2927
imp 2852 2928
imp 2766 2929
all 2930
* 183 467
s 2932
= 7 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 5
= 614 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
imp 2946 264
imp 2313 2947
all 2948
all 2949
* 310 479
s 2951
= 7 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 5
= 624 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
v n18
+ 2966 163
+ 2802 17
+ 2968 483
= 2967 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 522
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 207 2981
imp 2982 89
imp 478 2983
imp 2984 89
imp 2985 89
imp 2965 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 556
imp 2992 89
imp 2993 89
imp 408 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2336 3002
all 3003
imp 3004 89
imp 2332 3005
imp 3006 89
imp 3007 89
imp 442 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
* 333 481
s 3017
= 7 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 5
= 479 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
imp 3031 556
imp 3032 89
imp 3033 89
imp 408 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 2336 3042
all 3043
imp 3044 89
imp 2362 3045
imp 3046 89
imp 3047 89
imp 442 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
+ 481 69
+ 697 70
= 3057 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 255 3066
imp 3067 89
imp 3068 89
imp 264 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 2386 3074
imp 3074 2386
imp 3076 89
imp 3075 3077
imp 3078 89
imp 3056 3079
imp 3016 3080
imp 2950 3081
all 3082
all 3083
= 697 2130
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 2128 3089
imp 3090 89
imp 3091 264
imp 2313 3092
all 3093
all 3094
= 715 1604
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 1602 3100
imp 3101 89
v n19
+ 3103 163
+ 2966 17
+ 3105 483
= 3104 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 522
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 207 3118
imp 3119 89
imp 478 3120
imp 3121 89
imp 3122 89
imp 3102 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 556
imp 3129 89
imp 3130 89
imp 408 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 2336 3139
all 3140
imp 3141 89
imp 2332 3142
imp 3143 89
imp 3144 89
imp 442 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
= 624 2090
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 2088 3158
imp 3159 89
imp 3160 556
imp 3161 89
imp 3162 89
imp 408 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 2336 3171
all 3172
imp 3173 89
imp 2362 3174
imp 3175 89
imp 3176 89
imp 442 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
+ 479 69
+ 481 70
= 3186 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 255 3195
imp 3196 89
imp 3197 89
imp 264 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 2386 3203
imp 3203 2386
imp 3205 89
imp 3204 3206
imp 3207 89
imp 3185 3208
imp 3153 3209
imp 3095 3210
all 3211
all 3212
all 3213
v n20
+ 3215 163
+ 3103 17
+ 3217 483
= 3216 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 522
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 207 3230
imp 3231 89
imp 478 3232
imp 3233 89
imp 3234 89
imp 1611 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 556
imp 3241 89
imp 3242 89
imp 408 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 2336 3251
all 3252
imp 3253 89
imp 2332 3254
imp 3255 89
imp 3256 89
imp 442 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
+ 624 69
+ 479 70
= 3266 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 255 3275
imp 3276 89
imp 3277 89
imp 264 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 2386 3283
imp 3283 2386
imp 3285 89
imp 3284 3286
imp 3287 89
imp 2376 3288
imp 3265 3289
imp 2317 3290
all 3291
all 3292
all 3293
all 3294
v n21
+ 3296 163
= 3297 1614
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 522
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 207 3309
imp 3310 89
imp 478 3311
imp 3312 89
imp 3313 89
imp 1611 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 556
imp 3320 89
imp 3321 89
imp 408 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 2336 3330
all 3331
imp 3332 89
imp 2332 3333
imp 3334 89
imp 3335 89
imp 442 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
+ 715 69
= 3345 2388
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 255 3353
imp 3354 89
imp 3355 89
imp 264 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 2386 3361
imp 3361 2386
imp 3363 89
imp 3362 3364
imp 3365 89
imp 2376 3366
imp 3344 3367
imp 2317 3368
all 3369
all 3370
all 3371
all 3372
all 3373
spec 2418 675 2456
spec 3374 312 3375
spec 3295 142 3376
spec 3214 127 3377
spec 3084 17 3378
spec 2931 5 3379
spec 2743 1 3380
mp 2317 3381 2456
mp 2350 3382 2456
mp 2376 3383 2456
intro 3384
intro 3385
intro 3386
gen 3387
gen 3388
gen 3389
gen 3390
gen 3391
gen 3392
gen 3393
mp 2419 2658 3394
intro 3395
intro 3396
intro 3397
imp 2206 89
imp 1701 3399
imp 3400 89
imp 3401 89
imp 2313 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 929 2727
imp 3411 89
imp 3412 89
imp 264 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 933 2914
imp 3419 89
imp 3420 89
imp 264 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 1060 3066
imp 3427 89
imp 3428 89
imp 264 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
spec 3432 1 2456
mp 264 2456 2456
= 184 460
imp 3437 89
all 3438
imp 3439 89
imp 967 89
imp 2946 3441
imp 3442 89
imp 3443 89
imp 3440 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 933 3452
imp 3452 933
imp 3454 89
imp 3453 3455
+ 676 1
s 460
* 3458 5
s 3459
= 3457 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 675
= 17 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
= 7 467
imp 3474 89
all 3475
imp 3476 89
imp 3477 3042
all 3478
imp 3479 89
imp 3473 3480
imp 3481 89
imp 3482 89
imp 442 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
s 467
* 3492 5
s 3493
= 443 3494
imp 3495 89
all 3496
imp 3497 89
* 1 3494
+ 3499 127
= 17 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3498 3505
imp 3506 89
= 7 614
imp 3508 89
all 3509
imp 3510 89
* 333 479
s 3512
= 7 3513
imp 3514 89
all 3515
imp 3516 89
* 1 3513
+ 3518 5
= 624 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3517 3524
imp 3525 89
imp 3526 556
imp 3527 89
imp 3528 89
imp 408 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3511 3537
all 3538
imp 3539 89
imp 3507 3540
imp 3541 89
imp 3542 89
imp 442 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
= 184 467
imp 3552 89
all 3553
imp 3554 89
* 183 614
s 3556
= 7 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 5
= 697 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
imp 2180 89
imp 3570 3571
imp 3572 89
imp 3573 89
imp 3555 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 282 3582
imp 3582 282
imp 3584 89
imp 3583 3585
imp 3586 89
imp 3551 3587
* 333 624
s 3589
= 7 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 5
= 715 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
imp 3603 556
imp 3604 89
imp 3605 89
imp 408 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 1130 3614
all 3615
imp 3616 89
imp 1596 3617
imp 3618 89
imp 3619 89
imp 442 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
* 183 697
s 3629
= 7 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 5
= 481 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3643 1706
imp 3644 89
imp 3645 89
imp 1184 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 967 3654
imp 3654 967
imp 3656 89
imp 3655 3657
imp 3658 89
imp 3628 3659
all 3660
* 333 715
s 3662
= 7 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 5
= 713 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 556
imp 3677 89
imp 3678 89
imp 408 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 1130 3687
all 3688
imp 3689 89
imp 1596 3690
imp 3691 89
imp 3692 89
imp 442 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
* 183 481
s 3702
= 7 3703
imp 3704 89
all 3705
imp 3706 89
* 1 3703
+ 3708 5
= 479 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3707 3714
imp 3715 89
imp 3716 1706
imp 3717 89
imp 3718 89
imp 1184 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 967 3727
imp 3727 967
imp 3729 89
imp 3728 3730
imp 3731 89
imp 3701 3732
all 3733
all 3734
imp 264 3735
= 2802 2090
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 2088 3741
imp 3742 89
imp 3743 556
imp 3744 89
imp 3745 89
imp 408 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 1130 3754
all 3755
imp 3756 89
imp 1596 3757
imp 3758 89
imp 3759 89
imp 442 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
= 624 2130
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 2128 3773
imp 3774 89
imp 3775 1706
imp 3776 89
imp 3777 89
imp 1184 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 967 3786
imp 3786 967
imp 3788 89
imp 3787 3789
imp 3790 89
imp 3768 3791
all 3792
all 3793
imp 264 3794
all 3795
spec 2159 692 2456
spec 3796 675 3797
spec 3736 1 3798
mp 264 3799 2456
spec 3661 312 3800
spec 3588 127 3801
mp 3491 3802 2456
mp 3454 2456 2456
intro 3804
intro 3805
mp 3456 3803 3806
intro 3807
dne 3808
= 311 692
imp 3810 89
all 3811
imp 3812 89
imp 476 494
imp 3814 89
imp 3815 89
imp 3813 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
spec 3450 17 2456
= 443 675
imp 3823 89
all 3824
imp 3825 89
imp 92 89
imp 1676 3827
imp 3828 89
imp 3829 89
imp 3826 3830
imp 3831 89
spec 3819 1 2456
mp 3826 2456 2456
mp 1676 2456 2456
spec 92 1 2456
mp 92 3835 3836
intro 3837
mp 3829 3834 3838
intro 3839
mp 3832 3833 3840
intro 3841
mp 3821 3822 3842
intro 3843
mp 3452 3809 3844
mp 933 2456 3845
= 2202 17
imp 3847 89
all 3848
imp 3849 89
imp 3850 2913
imp 2913 3850
imp 3852 89
imp 3851 3853
+ 479 496
+ 482 498
= 3855 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 967 477
imp 1397 1438
imp 1397 89
imp 3866 1441
imp 3867 89
imp 3865 3868
imp 3869 89
imp 3441 3870
imp 3871 89
imp 3864 3872
imp 3873 89
imp 3874 89
imp 3863 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 1860 3880
imp 3881 89
imp 1107 3882
imp 3883 89
+ 697 483
= 1677 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 2206 3892
imp 3892 2206
imp 3894 89
imp 3893 3895
imp 3896 89
imp 3884 3897
imp 1921 3898
imp 492 206
+ 624 990
+ 148 992
= 3901 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 2180 477
+ 495 1407
+ 127 1409
= 3911 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 1438
imp 3922 89
imp 3924 1441
imp 3925 89
imp 3923 3926
imp 3927 89
imp 3571 3928
imp 3929 89
imp 3910 3930
imp 3931 89
imp 3932 89
imp 3909 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 1238 3938
imp 3939 89
imp 3900 3940
imp 3941 89
= 3855 499
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 2206 3949
imp 3949 2206
imp 3951 89
imp 3950 3952
imp 3953 89
imp 3942 3954
imp 1355 3955
all 3956
spec 2278 1 2456
spec 2277 467 3958
spec 3957 460 3959
spec 3899 5 3960
mp 264 3961 2456
mp 1695 3962 2456
mp 3851 2456 2456
intro 3964
intro 3965
mp 3854 3963 3966
intro 3967
dne 3968
mp 3850 3969 2456
mp 2913 3846 3970
intro 3971
mp 3420 3436 3972
intro 3973
mp 3423 3435 3974
intro 3975
intro 3976
imp 476 264
imp 3813 3978
imp 3440 2947
all 3980
spec 3981 17 2456
spec 3979 1 3982
mp 3826 3983 2456
mp 1676 3984 2456
mp 264 3977 3985
intro 3986
mp 1695 2456 2456
intro 3988
intro 3989
mp 1697 2456 3990
intro 3991
dne 3992
mp 1695 3987 3993
intro 3994
intro 3835
intro 3996
mp 1697 2456 3997
intro 3998
dne 3999
mp 1676 3995 4000
intro 4001
mp 1698 4002 2456
mp 3434 2456 4003
intro 4004
gen 4005
mp 1700 2456 4006
intro 4007
dne 4008
intro 4009
mp 2206 2456 2456
intro 4011
intro 4012
mp 3400 2456 4013
intro 4014
dne 4015
mp 2206 4010 4016
intro 4017
mp 1701 2456 2456
intro 4019
intro 4020
mp 3400 2456 4021
intro 4022
dne 4023
mp 1701 4018 4024
intro 4025
mp 3401 2456 2456
intro 4027
intro 4028
mp 3403 2456 4029
intro 4030
dne 4031
mp 3401 4026 4032
intro 4033
mp 2313 2456 2456
intro 4035
intro 4036
mp 3403 2456 4037
intro 4038
dne 4039
mp 2313 4034 4040
intro 4041
mp 3404 4042 2456
mp 3426 2456 4043
intro 4044
gen 4045
mp 3406 2456 4046
intro 4047
dne 4048
mp 3418 2456 4049
intro 4050
gen 4051
mp 3409 2456 4052
intro 4053
dne 4054
intro 4055
imp 3850 3410
imp 3410 3850
imp 4058 89
imp 4057 4059
imp 2698 753
imp 4061 89
imp 4062 89
imp 442 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 1986 532
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 3399
imp 4077 89
imp 4078 89
imp 2423 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 2206 4087
imp 4087 2206
imp 4089 89
imp 4088 4090
imp 4091 89
imp 4071 4092
imp 1130 2838
all 4094
imp 4095 89
imp 1596 4096
imp 4097 89
imp 4098 89
imp 442 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 2097 644
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 3399
imp 4113 89
imp 4114 89
imp 1184 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 2206 4123
imp 4123 2206
imp 4125 89
imp 4124 4126
imp 4127 89
imp 4107 4128
all 4129
imp 1130 3002
all 4131
imp 4132 89
imp 1596 4133
imp 4134 89
imp 4135 89
imp 442 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 2026 1631
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 1706
imp 4150 89
imp 4151 89
imp 1184 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 967 4160
imp 4160 967
imp 4162 89
imp 4161 4163
imp 4164 89
imp 4144 4165
all 4166
all 4167
imp 264 4168
imp 1130 3139
all 4170
imp 4171 89
imp 1596 4172
imp 4173 89
imp 4174 89
imp 442 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
= 481 1669
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 1667 4188
imp 4189 89
imp 4190 734
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 1706
imp 4196 89
imp 4197 89
imp 1184 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 967 4206
imp 4206 967
imp 4208 89
imp 4207 4209
imp 4210 89
imp 4183 4211
all 4212
all 4213
imp 264 4214
all 4215
imp 1130 3251
all 4217
imp 4218 89
imp 1596 4219
imp 4220 89
imp 4221 89
imp 442 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 1676 2822
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 1706
imp 4236 89
imp 4237 89
imp 1184 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 967 4246
imp 4246 967
imp 4248 89
imp 4247 4249
imp 4250 89
imp 4230 4251
all 4252
all 4253
imp 264 4254
all 4255
all 4256
imp 1130 3330
all 4258
imp 4259 89
imp 1596 4260
imp 4261 89
imp 4262 89
imp 442 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
= 2967 1679
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 522
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 207 4283
imp 4284 89
imp 478 4285
imp 4286 89
imp 4287 89
imp 1676 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 1706
imp 4294 89
imp 4295 89
imp 1184 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 967 4304
imp 4304 967
imp 4306 89
imp 4305 4307
imp 4308 89
imp 4271 4309
all 4310
all 4311
imp 264 4312
all 4313
all 4314
all 4315
spec 1730 675 2456
spec 4316 312 4317
spec 4257 142 4318
spec 4216 127 4319
spec 4169 1927 4320
mp 1942 4321 2456
spec 4130 17 4322
spec 4093 5 4323
mp 2350 4324 2456
mp 4057 2456 2456
intro 4326
intro 4327
mp 4060 4325 4328
intro 4329
dne 4330
+ 17 2377
= 4332 2379
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 2206
spec 988 1927 2456
spec 4340 5 4341
mp 2386 4342 2456
mp 3850 4331 4343
mp 3410 4056 4344
intro 4345
mp 2405 2456 4346
imp 2206 4339
spec 1055 1927 2456
spec 4348 5 4349
mp 4058 2456 2456
intro 4351
intro 4352
mp 4060 4325 4353
intro 4354
dne 4355
imp 2438 3441
imp 4357 89
imp 4358 89
imp 2423 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 255 4367
imp 4367 255
imp 4369 89
imp 4368 4370
imp 2762 3571
imp 4372 89
imp 4373 89
imp 2747 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 282 4382
imp 4382 282
imp 4384 89
imp 4383 4385
imp 4386 89
imp 2904 4387
imp 1130 3042
all 4389
imp 4390 89
imp 1596 4391
imp 4392 89
imp 4393 89
imp 442 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 2946 1706
imp 4403 89
imp 4404 89
imp 1184 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 967 4413
imp 4413 967
imp 4415 89
imp 4414 4416
imp 4417 89
imp 4402 4418
all 4419
imp 1130 3537
all 4421
imp 4422 89
imp 1596 4423
imp 4424 89
imp 4425 89
imp 442 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 3570 1706
imp 4435 89
imp 4436 89
imp 1184 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 967 4445
imp 4445 967
imp 4447 89
imp 4446 4448
imp 4449 89
imp 4434 4450
all 4451
all 4452
imp 264 4453
= 715 2090
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 2088 4459
imp 4460 89
imp 4461 556
imp 4462 89
imp 4463 89
imp 408 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 1130 4472
all 4473
imp 4474 89
imp 1596 4475
imp 4476 89
imp 4477 89
imp 442 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
= 481 2130
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 2128 4491
imp 4492 89
imp 4493 1706
imp 4494 89
imp 4495 89
imp 1184 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 967 4504
imp 4504 967
imp 4506 89
imp 4505 4507
imp 4508 89
imp 4486 4509
all 4510
all 4511
imp 264 4512
all 4513
spec 2159 312 2456
spec 4514 142 4515
spec 4454 1 4516
mp 264 4517 2456
spec 4420 127 4518
spec 4388 5 4519
mp 2051 4520 2456
mp 4368 2456 2456
intro 4522
intro 4523
mp 4371 4521 4524
intro 4525
dne 4526
mp 255 4527 2456
imp 2747 4115
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4149 3399
imp 4537 89
imp 4538 89
imp 3440 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 3884 89
all 4548
imp 3942 89
all 4550
imp 4551 89
spec 2308 1 2456
spec 2307 467 4553
spec 4552 460 4554
imp 2879 734
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 3399
imp 4561 89
imp 4562 89
imp 3555 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
= 311 460
imp 4572 89
all 4573
imp 4574 89
* 313 614
s 4576
= 7 4577
imp 4578 89
all 4579
imp 4580 89
* 1 4577
+ 4582 5
= 697 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4581 4588
imp 4589 89
imp 4590 1631
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 3399
imp 4596 89
imp 4597 89
imp 4575 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
spec 4569 17 2456
= 443 692
imp 4605 89
all 4606
imp 4607 89
imp 649 3399
imp 4609 89
imp 4610 89
imp 4608 4611
imp 4612 89
spec 4601 1 2456
mp 4608 2456 2456
= 184 1973
imp 4616 89
all 4617
imp 4618 89
+ 1978 17
= 467 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 4548
imp 4628 89
spec 647 5 2456
mp 4627 2456 2456
mp 3884 4631 2456
intro 4632
mp 4629 4630 4633
intro 4634
mp 649 2456 4635
+ 626 992
= 3901 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 3933
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 1238 4649
imp 4650 89
imp 3900 4651
imp 4652 89
+ 481 498
= 3855 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 2206 4661
imp 4661 2206
imp 4663 89
imp 4662 4664
imp 4665 89
imp 4653 4666
imp 1355 4667
+ 715 1407
= 4669 2229
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 2259
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 2228 4681
imp 4682 89
imp 2227 4683
imp 4684 89
= 3901 993
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 2206 4692
imp 4692 2206
imp 4694 89
imp 4693 4695
imp 4696 89
imp 4685 4697
imp 2226 4698
all 4699
= 247 312
imp 4701 89
all 4702
imp 4703 89
= 1 312
imp 257 4705
imp 1255 4706
all 4707
imp 4708 89
imp 4704 4709
imp 4710 89
+ 312 1424
+ 148 1426
= 4712 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 1566
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 1504 4725
imp 4726 89
imp 1555 4727
imp 4728 89
+ 142 1407
= 4730 3912
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 2206 4737
imp 4737 2206
imp 4739 89
imp 4738 4740
imp 4741 89
imp 4729 4742
imp 4711 4743
all 4744
all 4745
spec 2278 5 2456
spec 4746 614 4747
spec 4700 467 4748
spec 4668 1 4749
mp 1921 4750 2456
mp 3884 4751 2456
mp 3894 2456 2456
intro 4753
intro 4754
mp 3896 4752 4755
intro 4756
dne 4757
refl 5
law 4759
subst 900 5 127 2456 4760
subst 3194 127 5 4761 2456
mp 3892 4758 4762
mp 2206 4636 4763
intro 4764
mp 4610 4615 4765
intro 4766
mp 4613 4614 4767
intro 4768
mp 4603 4604 4769
intro 4770
mp 4571 2456 4771
intro 4772
gen 4773
mp 4549 4555 4774
intro 4775
dne 4776
intro 4777
imp 967 900
imp 900 967
imp 4780 89
imp 4779 4781
imp 510 89
spec 2286 1 2456
spec 2285 17 4784
mp 264 4785 2456
spec 265 17 2456
mp 1355 4787 2456
mp 4783 4786 4788
mp 4779 2456 2456
intro 4790
intro 4791
mp 4782 4789 4792
intro 4793
dne 4794
mp 967 4795 2456
mp 900 4778 4796
intro 4797
imp 1986 264
imp 4608 4799
spec 3981 5 2456
spec 4800 1 4801
mp 2423 4802 2456
mp 2438 4803 2456
mp 264 4798 4804
intro 4805
mp 967 2456 2456
intro 4807
intro 4808
mp 4357 2456 4809
intro 4810
dne 4811
mp 967 4806 4812
intro 4813
mp 2438 2456 2456
intro 4815
intro 4816
mp 4357 2456 4817
intro 4818
dne 4819
mp 2438 4814 4820
intro 4821
mp 4358 2456 2456
intro 4823
intro 4824
mp 4360 2456 4825
intro 4826
dne 4827
mp 4358 4822 4828
intro 4829
mp 2423 2456 2456
intro 4831
intro 4832
mp 4360 2456 4833
intro 4834
dne 4835
mp 2423 4830 4836
intro 4837
mp 4361 4838 2456
mp 4547 2456 4839
intro 4840
gen 4841
mp 4363 2456 4842
intro 4843
dne 4844
mp 4536 2456 4845
intro 4846
gen 4847
mp 4366 4528 4848
intro 4849
dne 4850
intro 4851
mp 2395 2456 2456
intro 4853
intro 4854
mp 2397 2456 4855
intro 4856
dne 4857
mp 2395 4852 4858
intro 4859
mp 255 2456 2456
intro 4861
intro 4862
mp 2397 2456 4863
intro 4864
dne 4865
mp 255 4860 4866
intro 4867
mp 2398 2456 2456
intro 4869
intro 4870
mp 2400 2456 4871
intro 4872
dne 4873
mp 2398 4868 4874
intro 4875
intro 3436
intro 4877
mp 2400 2456 4878
intro 4879
dne 4880
mp 264 4876 4881
intro 4882
mp 2401 4883 2456
mp 4087 2456 4884
intro 4885
gen 4886
mp 2403 2456 4887
intro 4888
dne 4889
mp 3410 4356 4890
mp 3850 4350 4891
intro 4892
mp 2406 4347 4893
intro 4894
intro 4895
intro 4896
intro 4897
gen 4898
gen 4899
gen 4900
gen 4901
gen 4902
gen 4903
gen 4904
mp 2419 3398 4905
intro 4906
= 127 208
imp 4908 89
all 4909
spec 840 17 2456
= 0 17
imp 4912 89
= 2 127
imp 4914 89
all 4915
imp 4916 89
= 0 1
imp 4918 89
imp 4919 271
imp 112 4920
spec 225 0 2456
spec 4921 17 4922
spec 112 17 2456
mp 4917 4923 4924
refl 0
law 4926
subst 206 0 17 2456 4927
mp 492 2456 4928
intro 4929
mp 4913 4925 4930
mp 882 4911 4931
imp 1575 89
all 4933
imp 4934 89
+ 142 1275
= 992 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 206
imp 4940 89
* 142 312
+ 675 4943
+ 4944 1426
= 1425 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 256
imp 4955 89
imp 4957 1469
imp 4958 89
imp 4956 4959
imp 4960 89
imp 4942 4961
imp 4962 89
imp 4941 4963
imp 4964 89
imp 4965 89
all 4966
= 1409 17
imp 4968 89
all 4969
imp 4970 89
imp 4971 206
imp 4971 89
+ 142 1523
= 1522 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 256
imp 4984 89
imp 4986 1469
imp 4987 89
imp 4985 4988
imp 4989 89
imp 4973 4990
imp 4991 89
imp 4972 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
+ 17 64
spec 2291 127 2456
spec 4997 4998 4999
= 312 0
imp 5001 206
imp 5001 89
+ 692 1521
+ 675 17
+ 5005 1523
= 5004 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
= 1426 5
imp 5014 89
all 5015
imp 5016 89
imp 5017 477
imp 5017 89
* 467 5
+ 495 5020
* 467 1
+ 127 5022
= 5021 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 1438
imp 5033 89
imp 5035 1441
imp 5036 89
imp 5034 5037
imp 5038 89
imp 5019 5039
imp 5040 89
imp 5018 5041
imp 5042 89
imp 5043 89
imp 5013 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5003 5049
imp 5050 89
imp 5002 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
spec 5054 1 2456
mp 1502 2456 2456
intro 5058
dne 5059
intro 5060
mp 1555 2456 5061
* 127 142
+ 312 5063
+ 142 5064
+ 5065 1409
= 1408 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 4966
imp 5074 89
* 5 17
+ 127 5076
spec 1569 5077 2456
+ 17 1426
= 1505 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
+ 161 127
+ 17 5077
* 1 127
+ 5089 142
+ 127 4936
= 5090 5091
refl 142
law 5093
subst 4705 142 6 2456 5094
+ 365 142
= 5096 1
+ 5076 1488
= 1 5091
= 5091 1
+ 5076 127
+ 17 5101
+ 1275 1
+ 127 5103
+ 1275 128
= 5104 5105
+ 142 8
+ 5 143
= 5107 5108
all 5109
spec 34 17 2456
spec 5110 5076 5111
spec 5106 127 5112
= 5091 128
+ 1 142
= 143 5115
spec 15 127 2456
spec 5116 5076 5117
refl 5088
law 5119
subst 5114 5077 5101 5118 5120
subst 5100 5102 5098 5113 5121
subst 5099 5088 5098 5122 5120
+ 5076 17
+ 5124 127
+ 1275 127
+ 5126 1
= 5127 5105
+ 5063 5
+ 5129 1
+ 5063 8
= 5130 5131
all 5132
spec 23 5076 2456
spec 5133 17 5134
spec 5128 127 5135
= 5096 5115
* 6 17
= 365 1
+ 51 5
* 5140 17
* 2567 127
= 5142 1
+ 17 5076
+ 1 127
= 128 5145
spec 15 17 2456
spec 5146 5076 5147
* 51 17
+ 5149 5076
* 51 127
+ 5151 1275
+ 1 1275
= 5152 5153
spec 56 17 2456
refl 5150
law 5156
subst 5154 5149 17 5155 5157
* 2567 1
+ 55 70
= 5159 5160
* 5140 1
+ 55 59
= 5162 5163
all 5164
spec 80 51 2456
spec 5165 5 5166
spec 5161 17 5167
subst 5143 5150 5144 5158 5168
subst 5143 5144 5124 5148 5169
= 365 5089
= 183 1
+ 5 51
= 25 42
spec 15 5 2456
spec 5174 51 5175
+ 17 51
= 1 5177
= 5177 1
+ 5 0
s 5180
+ 17 0
s 5182
= 5183 208
add0 5
law 5185
refl 5181
law 5187
subst 5184 5180 5 5186 5188
addS 5 0
law 5190
subst 5179 5181 6 5189 5191
refl 5173
law 5193
subst 5178 5173 6 5192 5194
subst 5172 5173 5140 5176 5195
refl 5138
law 5197
subst 5171 6 5140 5196 5198
subst 5139 5141 5124 5170 5199
+ 5138 127
refl 5201
law 5202
subst 5137 5138 5124 5200 5203
subst 5097 5125 5098 5136 5204
subst 5097 5098 5088 5123 5205
subst 5092 6 142 5095 5206
+ 17 1424
* 692 312
+ 5209 675
+ 5210 1426
= 5208 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
refl 127
law 5219
* 675 142
+ 5221 312
+ 5222 1407
+ 312 1409
= 5223 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
+ 5210 1424
= 5232 5079
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 5218
+ 127 1521
+ 17 1523
= 5241 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
+ 17 1521
= 5250 1524
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5249 5257
all 5258
spec 1042 142 2456
spec 5259 5087 5260
spec 5240 127 5261
+ 5209 17
+ 5263 1424
= 5264 5079
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
* 460 127
+ 5272 17
+ 5273 1521
= 5274 5242
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
all 5281
spec 2302 142 2456
spec 5282 17 5283
spec 5271 127 5284
mp 5231 5262 5285
subst 5218 127 127 5220 5286
subst 5086 5087 5088 5207 5287
mp 5073 2456 5288
mp 4965 5289 2456
intro 5290
mp 5075 5078 5291
intro 5292
intro 5293
mp 1572 5062 5294
intro 5295
mp 1575 5057 5296
intro 5297
mp 5056 2456 5298
intro 5299
gen 5300
mp 4967 5000 5301
intro 5302
dne 5303
mp 4935 2456 5304
intro 5305
gen 5306
mp 4910 4932 5307
intro 5308
dne 5309
mp 2306 2456 5310
intro 5311
= 0 0
imp 492 5313
imp 2180 5313
= 0 51
imp 3922 5316
= 0 246
imp 3924 5318
imp 5319 89
imp 5317 5320
imp 5321 89
imp 3571 5322
imp 5323 89
imp 5315 5324
imp 5325 89
imp 5326 89
imp 2176 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 1238 5332
imp 5333 89
imp 5314 5334
imp 5335 89
spec 2304 0 2456
intro 4927
mp 5314 2456 5338
mp 492 2456 2456
intro 5340
dne 5341
intro 5342
mp 5333 5339 5343
intro 5344
mp 5336 5337 5345
intro 5346
mp 2306 2456 5347
intro 5348
mp 1238 5312 5349
intro 5350
dne 5351
gen 5352
gen 5353
gen 5354
mp 2309 4907 5355
intro 5356
+ 1089 5
* 127 0
+ 5358 5359
+ 5 483
= 5360 5361
imp 5362 89
all 5363
imp 5364 89
spec 2298 0 2456
* 17 0
+ 863 5367
+ 1 69
= 5368 5369
spec 5363 5 2456
= 5360 1
+ 1 5076
+ 5 1089
= 1 5374
= 5374 8
= 483 5089
spec 66 17 2456
spec 5377 5 5378
refl 5369
law 5380
subst 5376 69 5076 5379 5381
subst 5375 5369 5373 5382 5381
+ 5373 0
add0 5373
law 5385
+ 5373 5367
+ 5 1275
+ 5388 5359
+ 5388 1
= 5389 5390
mul0 17
law 5392
refl 5387
law 5394
subst 5391 5367 0 5393 5395
+ 1 5359
= 5360 5397
= 5358 1
+ 5076 1
= 5103 5153
spec 15 5076 2456
spec 5401 1 5402
= 5358 13
refl 863
law 5405
subst 5404 69 5076 5379 5406
subst 5399 5400 5373 5403 5407
refl 5368
law 5409
subst 5398 863 5373 5408 5410
subst 5372 5387 5384 5396 5411
subst 5372 5384 5373 5386 5412
subst 5372 5373 5369 5383 5413
mp 5370 5371 5414
intro 5415
mp 5365 5366 5416
intro 5417
gen 5418
gen 5419
gen 5420
mp 2303 5357 5421
intro 5422
imp 282 2467
= 246 51
imp 509 5425
= 246 246
imp 512 5427
imp 5428 89
imp 5426 5429
imp 5430 89
imp 494 5431
imp 5432 89
imp 5424 5433
imp 5434 89
spec 2288 246 2456
mp 282 2456 2456
intro 5437
dne 5438
intro 5439
mp 5424 2456 5440
mp 509 2456 2456
intro 5442
dne 5443
intro 5444
mp 5426 2456 5445
refl 246
law 5447
intro 5448
mp 5428 5446 5449
intro 5450
intro 5451
mp 5432 5441 5452
intro 5453
mp 5435 5436 5454
intro 5455
mp 2290 2456 5456
intro 5457
= 51 0
imp 282 5459
= 51 51
imp 509 5461
= 51 246
imp 512 5463
imp 5464 89
imp 5462 5465
imp 5466 89
imp 494 5467
imp 5468 89
imp 5460 5469
imp 5470 89
spec 2288 51 2456
mp 5460 2456 5440
refl 51
law 5474
intro 5475
mp 5462 2456 5476
mp 5464 5477 5445
intro 5478
intro 5479
mp 5468 5473 5480
intro 5481
mp 5471 5472 5482
intro 5483
mp 2290 2456 5484
intro 5485
mp 512 5458 5486
intro 5487
dne 5488
mp 2290 2456 5489
intro 5490
imp 282 5313
imp 509 5316
imp 512 5318
imp 5494 89
imp 5493 5495
imp 5496 89
imp 494 5497
imp 5498 89
imp 5492 5499
imp 5500 89
spec 2288 0 2456
mp 5492 2456 5338
mp 5498 5503 5440
intro 5504
mp 5501 5502 5505
intro 5506
mp 2290 2456 5507
intro 5508
mp 494 5491 5509
intro 5510
dne 5511
gen 5512
gen 5513
mp 2292 5423 5514
intro 5515
mp 1918 2456 2456
intro 5517
intro 5518
mp 1920 2456 5519
intro 5520
dne 5521
spec 1917 1 5522
mp 255 5523 2456
mp 257 5524 2456
refl 1
law 5526
subst 258 1 5 5525 5527
intro 5528
mp 293 2456 5529
subst 900 5 1 2456 4760
subst 282 1 5 5531 3836
intro 5532
mp 2280 5530 5533
intro 5534
intro 5535
intro 5536
gen 5537
gen 5538
mp 2287 5516 5539
intro 5540
mp 2265 2456 2456
intro 5542
intro 5543
mp 2267 2456 5544
intro 5545
dne 5546
mp 2228 5547 2456
imp 3850 1417
imp 1417 3850
imp 5550 89
imp 5549 5551
imp 5552 89
imp 1705 1417
imp 1417 1705
imp 5555 89
imp 5554 5556
= 1505 1456
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 1518 5564
imp 5564 1518
imp 5566 89
imp 5565 5567
imp 5568 89
imp 1514 5569
+ 2168 1523
= 5004 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
= 5004 1524
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5017 5585
imp 5585 5017
imp 5587 89
imp 5586 5588
imp 5589 89
imp 5578 5590
all 5591
+ 142 5020
+ 2168 5022
= 5593 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
= 1523 5
imp 5602 89
all 5603
imp 5604 89
= 5593 5023
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5605 5612
imp 5612 5605
imp 5614 89
imp 5613 5615
imp 5616 89
imp 5601 5617
all 5618
all 5619
spec 2189 142 2456
spec 5620 127 5621
spec 5592 17 5622
spec 5570 1 5623
mp 2236 5624 2456
mp 5554 2456 2456
intro 5626
intro 5627
mp 5557 5625 5628
intro 5629
dne 5630
imp 3850 1705
imp 1705 3850
imp 5633 89
imp 5632 5634
imp 2206 4971
imp 4971 2206
imp 5637 89
imp 5636 5638
imp 5639 89
imp 4994 5640
= 1426 17
imp 5642 89
all 5643
imp 5644 89
imp 5645 206
imp 5645 89
+ 142 5022
= 5021 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 256
imp 5658 89
imp 5660 1469
imp 5661 89
imp 5659 5662
imp 5663 89
imp 5647 5664
imp 5665 89
imp 5646 5666
imp 5667 89
imp 2206 5645
imp 5645 2206
imp 5670 89
imp 5669 5671
imp 5672 89
imp 5668 5673
all 5674
spec 2214 142 2456
spec 5675 1 5676
spec 5641 5 5677
mp 2258 5678 2456
mp 5632 2456 2456
intro 5680
intro 5681
mp 5635 5679 5682
intro 5683
dne 5684
mp 3850 5685 2456
mp 1705 5631 5686
intro 5687
mp 5549 2456 5688
mp 5633 2456 2456
intro 5690
intro 5691
mp 5635 5679 5692
intro 5693
dne 5694
mp 5555 2456 2456
intro 5696
intro 5697
mp 5557 5625 5698
intro 5699
dne 5700
mp 1417 5701 2456
mp 1705 5695 5702
intro 5703
mp 5550 5689 5704
intro 5705
intro 5706
mp 2258 2456 2456
intro 5708
intro 5709
mp 2260 2456 5710
intro 5711
dne 5712
mp 2258 5707 5713
intro 5714
mp 2236 2456 2456
intro 5716
intro 5717
mp 2260 2456 5718
intro 5719
dne 5720
mp 2236 5715 5721
intro 5722
mp 2261 5723 2456
mp 5553 2456 5724
intro 5725
gen 5726
mp 2263 5548 5727
intro 5728
dne 5729
intro 5730
spec 2161 127 2456
mp 2226 5732 2456
mp 2228 5731 5733
intro 5734
intro 5735
gen 5736
gen 5737
gen 5738
gen 5739
mp 2279 5541 5740
intro 5741
+ 1927 1
= 5743 246
imp 5744 89
all 5745
imp 5746 89
spec 196 246 2456
= 5743 1927
imp 5749 89
all 5750
imp 5751 89
= 5743 5
imp 5753 89
all 5754
imp 5755 89
imp 5756 5756
imp 5752 5757
= 5743 17
imp 5759 89
all 5760
imp 5761 89
imp 123 5756
imp 5762 5763
all 5764
spec 140 1927 2456
spec 5765 1927 5766
spec 5758 246 5767
spec 107 1927 2456
mp 5752 5768 5769
imp 2467 89
= 2202 246
imp 5772 89
all 5773
imp 5774 89
imp 207 5756
imp 2206 5776
spec 285 1927 2456
spec 5777 246 5778
mp 2198 2456 2456
intro 5780
intro 5781
mp 2200 2456 5782
intro 5783
dne 5784
mp 1356 5785 2456
mp 2194 2456 2456
intro 5787
intro 5788
mp 2196 5786 5789
intro 5790
dne 5791
mp 2193 5792 2456
subst 2206 1 246 5793 2456
mp 5775 5779 5794
nz 51
law 5796
mp 5771 5795 5797
mp 5747 5770 5798
mp 5747 5748 5799
mp 89 2456 5800
intro 5801
= 247 51
imp 5803 89
all 5804
imp 5805 89
spec 196 51 2456
= 5743 51
imp 5808 89
all 5809
imp 5810 89
imp 5756 251
imp 1931 5812
imp 123 251
imp 1811 5814
all 5815
spec 140 246 2456
spec 5816 1927 5817
spec 5813 51 5818
spec 5813 1927 5818
spec 117 246 2456
mp 1931 5820 5821
mp 5752 5822 5769
mp 1931 5819 5823
imp 5459 89
= 2202 51
imp 5826 89
all 5827
imp 5828 89
spec 5777 51 5778
mp 2192 2456 2456
intro 5831
intro 5832
mp 2196 5786 5833
intro 5834
dne 5835
mp 1387 5836 2456
subst 2206 1 51 5837 2456
mp 5829 5830 5838
nz 0
law 5840
mp 5825 5839 5841
mp 5811 5824 5842
mp 5806 5807 5843
mp 89 2456 5844
intro 5845
mp 2193 5802 5846
intro 5847
dne 5848
intro 5849
dne 5850
intro 5851
mp 2207 2456 5852
mp 2191 2456 2456
intro 5854
intro 5855
mp 2200 2456 5856
intro 5857
dne 5858
mp 959 5859 2456
subst 258 1 0 5860 5527
spec 102 1927 2456
subst 2206 0 1 5861 5862
intro 5863
mp 2208 5853 5864
intro 5865
intro 5866
gen 5867
gen 5868
gen 5869
mp 2215 5742 5870
intro 5871
+ 2168 990
= 5873 993
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
+ 142 127
+ 5881 1409
= 1408 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
+ 5881 1407
+ 17 1409
= 5890 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
= 1408 5891
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5898 5905
imp 5889 5906
= 1505 2238
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
+ 127 1424
= 5915 5079
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 5086
imp 5914 5923
all 5924
+ 142 1521
= 5926 1524
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
= 5926 5242
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5249 5940
imp 5933 5941
all 5942
all 5943
spec 1021 127 2456
spec 5944 17 5945
spec 5925 8 5946
spec 5907 5 5947
mp 2176 5948 2456
+ 17 1407
+ 142 0
+ 5951 1409
= 5950 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
refl 8
law 5960
= 2619 2558
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
+ 127 1407
+ 0 1409
= 5969 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
+ 1488 1407
+ 5182 1409
= 5978 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5977 5986
+ 142 1424
= 5988 2238
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
+ 1486 1424
+ 1488 1426
= 5996 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 5995 6004
all 6005
+ 1486 1521
+ 1488 1523
= 6007 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 5933 6015
all 6016
all 6017
spec 2166 127 2456
spec 6018 1 6019
spec 6006 0 6020
spec 5987 5 6021
= 5950 5970
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 1705 6029
spec 1055 127 2456
spec 6030 1 6031
mp 2180 6032 2456
mp 5968 6022 6033
subst 5959 8 8 5961 6034
subst 5898 5180 5 5186 6035
mp 5880 5949 6036
intro 6037
mp 2181 2456 6038
imp 6029 1705
spec 988 127 2456
spec 6040 1 6041
+ 127 0
+ 6043 992
= 5873 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 5986 5977
imp 6004 5995
all 6053
imp 6015 5933
all 6055
all 6056
spec 1500 127 2456
spec 6057 1 6058
spec 6054 0 6059
spec 6052 5 6060
= 1 5182
refl 5180
law 6063
subst 6062 5180 5 5186 6064
= 5950 1410
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
= 5873 1377
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
= 5890 5224
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 5905 5898
imp 6086 6087
+ 312 142
+ 6089 1424
= 6090 2238
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
= 6090 5079
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 5922 6104
imp 6097 6105
all 6106
spec 5944 8 5945
spec 6107 17 6108
spec 6088 5 6109
= 5950 5224
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 5905 6117
= 5208 2238
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 5922 6125
all 6126
spec 1042 127 2456
spec 6127 17 6128
spec 6118 8 6129
mp 2176 6130 2456
mp 6079 6110 6131
mp 1000 6132 2456
subst 6072 8 8 5961 6133
subst 5898 5 5180 6065 6134
mp 6051 6061 6135
mp 5968 6042 6136
intro 6137
mp 2182 6039 6138
intro 6139
intro 6140
gen 6141
gen 6142
gen 6143
gen 6144
mp 2190 5872 6145
intro 6146
+ 127 312
+ 6148 1407
+ 127 142
+ 6150 1409
= 6149 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
+ 142 675
+ 6159 1424
+ 142 312
+ 6161 1426
= 6160 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
* 675 17
+ 6148 6170
= 6171 6151
imp 6172 89
all 6173
imp 6174 89
spec 6167 5 2456
spec 6173 1 2456
= 6171 1
+ 17 991
+ 312 6170
+ 127 6180
= 6181 1
+ 17 993
+ 127 4730
= 6184 1
* 1 312
+ 6186 1488
+ 6150 1407
= 1 6188
= 6188 1
+ 1488 6186
* 5 675
+ 6150 6192
= 6193 1
+ 6186 127
+ 17 6195
+ 6192 1
+ 127 6197
+ 6192 128
= 6198 6199
spec 5110 6186 5111
spec 6200 127 6201
+ 127 6186
+ 17 6203
+ 142 6192
+ 127 6205
= 6206 128
spec 5116 6186 5117
refl 6204
law 6209
subst 6207 6203 6195 6208 6210
+ 6150 1
+ 127 143
= 6212 6213
+ 142 5
+ 6215 1
= 6216 5107
all 6217
spec 23 17 2456
spec 6218 127 6219
spec 6214 6186 6220
subst 6194 6204 6196 6211 6221
subst 6194 6196 6187 6202 6222
= 6188 6212
* 1 675
= 1409 6225
spec 66 312 2456
spec 6226 1 6227
refl 1489
law 6229
subst 6224 992 6186 6228 6230
subst 6190 6191 6187 6223 6231
subst 6189 1489 6187 6232 6230
= 6184 128
= 4730 1
= 4730 143
refl 993
law 6237
subst 6236 992 6186 6228 6238
subst 6235 6203 6195 6208 6239
refl 6183
law 6241
subst 6234 993 6195 6240 6242
subst 6185 6196 6187 6202 6243
subst 6185 6187 1489 6233 6244
= 6181 128
refl 6179
law 6247
subst 6246 991 993 2456 6248
subst 6182 6183 1489 6245 6249
* 5 312
+ 6251 1486
= 1 6181
+ 6251 142
+ 17 6254
* 17 675
+ 6256 1
+ 127 6257
+ 6256 128
= 6258 6259
spec 5110 6251 5111
spec 6260 142 6261
= 6180 1
+ 142 6251
+ 312 1
+ 1 312
= 6265 6266
spec 15 142 2456
spec 6267 6251 6268
= 6180 6265
spec 6226 5 6227
refl 991
law 6272
subst 6270 990 6251 6271 6273
subst 6263 6264 6254 6269 6274
subst 6246 991 6254 6275 6248
subst 6182 6255 6252 6262 6276
subst 6253 6179 6252 6277 6248
+ 1486 6251
+ 6148 6256
= 6280 1
+ 17 6264
+ 312 6256
+ 127 6283
= 6284 128
refl 6282
law 6286
subst 6285 6264 6254 6269 6287
+ 6148 1
+ 127 6265
= 6289 6290
spec 6218 142 6219
spec 6291 6251 6292
subst 6281 6282 6255 6288 6293
subst 6281 6255 6252 6262 6294
= 6171 6289
refl 1487
law 6297
subst 6296 990 6251 6271 6298
subst 6178 6279 6252 6295 6299
subst 6178 6252 6179 6278 6300
subst 6178 6179 1489 6250 6301
mp 1490 6177 6302
intro 6303
mp 6175 6176 6304
intro 6305
mp 6169 2456 6306
intro 6307
gen 6308
mp 996 2456 6309
intro 6310
dne 6311
mp 6158 2456 6312
intro 6313
gen 6314
mp 999 2456 6315
intro 6316
dne 6317
intro 6318
gen 6319
gen 6320
gen 6321
gen 6322
mp 2167 6147 6323
intro 6324
imp 271 4919
spec 204 0 2456
spec 6326 1 6327
imp 251 271
imp 2472 6329
imp 123 271
imp 905 6331
all 6332
spec 140 51 2456
spec 6333 246 6334
spec 6330 1 6335
spec 117 51 2456
mp 2472 6336 6337
mp 251 2456 2456
intro 6339
intro 6340
mp 263 2456 6341
intro 6342
dne 6343
mp 251 6338 6344
mp 271 6328 6345
subst 258 1 0 2456 5527
mp 4918 6346 6347
intro 6348
intro 6349
gen 6350
mp 2162 6325 6351
intro 6352
imp 607 2108
all 6354
imp 6355 89
imp 603 6356
imp 6357 89
imp 6358 89
imp 442 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
= 184 310
imp 6368 89
all 6369
imp 6370 89
imp 6371 2140
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 967 6379
imp 6379 967
imp 6381 89
imp 6380 6382
imp 6383 89
imp 6367 6384
all 6385
imp 2155 6386
all 6387
imp 459 1997
all 6389
imp 6390 89
imp 455 6391
imp 6392 89
imp 6393 89
imp 442 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
= 184 0
imp 6403 89
all 6404
imp 6405 89
* 183 312
s 6407
= 7 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 5
= 675 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 3571
imp 6422 89
imp 6423 89
imp 6406 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 282 6432
imp 6432 282
imp 6434 89
imp 6433 6435
imp 6436 89
imp 6402 6437
all 6438
ind 2155
spec 265 5 2456
mp 1921 6441 2456
= 70 51
imp 6443 89
all 6444
imp 6445 89
spec 301 5 2456
imp 459 2108
all 6448
imp 6449 89
imp 455 6450
imp 6451 89
imp 6452 89
imp 442 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 256
= 697 1669
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 1667 6467
imp 6468 89
imp 6469 556
imp 6470 89
imp 6471 89
imp 408 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 459 6480
all 6481
imp 6482 89
imp 455 6483
imp 6484 89
imp 6485 89
imp 442 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 256
all 6495
spec 1970 127 2456
spec 6496 17 6497
spec 6462 1 6498
mp 6402 6499 2456
subst 967 1 51 6500 2456
mp 6446 6447 6501
mp 1438 6442 6502
intro 6503
dne 6504
intro 6505
mp 6433 2456 6506
= 184 17
imp 6508 89
all 6509
imp 6510 89
spec 196 5 2456
= 2 17
imp 6513 89
all 6514
imp 6515 89
= 443 0
imp 6517 89
all 6518
imp 6519 89
= 443 5
imp 6521 89
all 6522
imp 6523 89
imp 112 6524
imp 6520 6525
= 311 17
imp 6527 89
all 6528
imp 6529 89
= 311 5
imp 6531 89
all 6532
imp 6533 89
imp 123 6534
imp 6530 6535
all 6536
spec 140 6 2456
spec 6537 0 6538
spec 6526 5 6539
mp 6406 6540 2456
spec 112 5 2456
mp 6516 6541 6542
mp 6511 6512 6543
intro 6544
mp 2180 2456 2456
intro 6546
intro 6547
mp 6422 2456 6548
intro 6549
dne 6550
mp 2180 6545 6551
intro 6552
mp 6421 2456 2456
intro 6554
intro 6555
mp 6422 2456 6556
intro 6557
dne 6558
mp 6421 6553 6559
intro 6560
mp 6423 2456 2456
intro 6562
intro 6563
mp 6425 2456 6564
intro 6565
dne 6566
mp 6423 6561 6567
intro 6568
mp 6406 2456 2456
intro 6570
intro 6571
mp 6425 2456 6572
intro 6573
dne 6574
mp 6406 6569 6575
intro 6576
mp 6426 6577 2456
mp 89 2456 6578
intro 6579
gen 6580
mp 6428 2456 6581
intro 6582
dne 6583
mp 89 2456 6584
intro 6585
gen 6586
mp 6431 2456 6587
intro 6588
dne 6589
intro 6590
dne 6591
intro 6592
mp 6434 6507 6593
intro 6594
intro 6595
gen 6596
mp 6439 6440 6597
imp 696 2890
all 6599
imp 6600 89
imp 691 6601
imp 6602 89
imp 6603 89
imp 442 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
* 310 675
s 6613
= 7 6614
imp 6615 89
all 6616
imp 6617 89
* 1 6614
+ 6619 5
= 692 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6618 6625
imp 6626 89
imp 6627 806
imp 6628 89
imp 6629 89
imp 6612 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
s 313
* 6638 5
s 6639
= 443 6640
imp 6641 89
all 6642
imp 6643 89
* 1 6640
+ 6645 127
= 17 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6644 6651
imp 6652 89
= 7 676
imp 6654 89
all 6655
imp 6656 89
imp 6657 2037
all 6658
imp 6659 89
imp 6653 6660
imp 6661 89
imp 6662 89
imp 442 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 2786 3042
all 6672
imp 6673 89
imp 2782 6674
imp 6675 89
imp 6676 89
imp 442 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
* 313 692
s 6686
= 7 6687
imp 6688 89
all 6689
imp 6690 89
* 1 6687
+ 6692 5
= 460 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6691 6698
imp 6699 89
imp 6700 806
imp 6701 89
imp 6702 89
imp 6685 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6671 6711
imp 607 2890
all 6713
imp 6714 89
imp 603 6715
imp 6716 89
imp 6717 89
imp 442 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 696 3537
all 6727
imp 6728 89
imp 691 6729
imp 6730 89
imp 6731 89
imp 442 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 476 806
imp 6741 89
imp 6742 89
imp 6740 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6726 6751
all 6752
= 479 1979
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 1977 6758
imp 6759 89
imp 6760 556
imp 6761 89
imp 6762 89
imp 408 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 607 6771
all 6772
imp 6773 89
imp 603 6774
imp 6775 89
imp 6776 89
imp 442 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
= 715 2019
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 2017 6790
imp 6791 89
imp 6792 556
imp 6793 89
imp 6794 89
imp 408 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 696 6803
all 6804
imp 6805 89
imp 691 6806
imp 6807 89
imp 6808 89
imp 442 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
= 614 2059
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 2057 6822
imp 6823 89
imp 6824 806
imp 6825 89
imp 6826 89
imp 6817 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6785 6835
all 6836
all 6837
spec 2081 142 2456
spec 6838 127 6839
spec 6753 5 6840
spec 6712 1 6841
mp 6367 6842 2456
= 498 17
imp 6844 89
all 6845
imp 6846 89
= 184 313
imp 6848 89
all 6849
imp 6850 89
imp 2438 1520
imp 6852 89
imp 6853 89
imp 6851 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6847 6862
imp 6862 6847
imp 6864 89
imp 6863 6865
imp 6866 89
= 184 676
imp 6868 89
all 6869
imp 6870 89
imp 2762 5019
imp 6872 89
imp 6873 89
imp 6871 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 1453 6882
imp 6882 1453
imp 6884 89
imp 6883 6885
imp 6886 89
= 992 17
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
= 2663 313
imp 6893 89
all 6894
imp 6895 89
imp 6700 1520
imp 6897 89
imp 6898 89
imp 6896 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
spec 6880 127 2456
= 311 310
imp 6906 89
all 6907
imp 6908 89
imp 6627 1706
imp 6910 89
imp 6911 89
imp 6909 6912
imp 6913 89
spec 6902 1 2456
spec 107 333 2456
mp 6909 2456 6916
mp 6627 2456 2456
= 992 69
imp 6919 89
all 6920
imp 6921 89
imp 6892 1705
imp 6922 6923
imp 6923 6922
imp 6925 89
imp 6924 6926
= 247 675
imp 6928 89
all 6929
imp 6930 89
= 59 692
imp 6932 89
all 6933
imp 6934 89
= 1 675
imp 257 6936
imp 6935 6937
all 6938
imp 6939 89
imp 6931 6940
imp 6941 89
= 1409 163
imp 6943 89
all 6944
imp 6945 89
= 1409 127
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6951 1518
imp 6946 6952
imp 6952 6946
imp 6954 89
imp 6953 6955
imp 6956 89
imp 6942 6957
= 247 692
imp 6959 89
all 6960
imp 6961 89
= 59 460
imp 6963 89
all 6964
imp 6965 89
= 1 692
imp 257 6967
imp 6966 6968
all 6969
imp 6970 89
imp 6962 6971
imp 6972 89
= 1426 69
imp 6974 89
all 6975
imp 6976 89
imp 5647 5017
imp 6977 6978
imp 6978 6977
imp 6980 89
imp 6979 6981
imp 6982 89
imp 6973 6983
all 6984
spec 1365 142 2456
spec 6985 5 6986
spec 6958 1 6987
mp 4711 6988 2456
mp 6924 2456 2456
intro 6990
intro 6991
mp 6927 6989 6992
intro 6993
dne 6994
subst 1518 17 59 2456 2456
mp 6922 6995 6996
mp 6892 6997 2456
mp 1705 6918 6998
intro 6999
mp 6911 6917 7000
intro 7001
mp 6914 6915 7002
intro 7003
mp 6904 6905 7004
intro 7005
mp 6882 2456 7006
intro 7007
imp 2423 6874
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 6891 7016
imp 7016 6891
imp 7018 89
imp 7017 7019
imp 2864 6674
imp 7021 89
imp 7022 89
imp 442 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 5605 89
imp 2946 7032
imp 7033 89
imp 7034 89
imp 2747 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 1518 7043
imp 7043 1518
imp 7045 89
imp 7044 7046
imp 7047 89
imp 7031 7048
spec 7049 5 2456
mp 6612 7050 2456
mp 7017 2456 2456
intro 7052
intro 7053
mp 7020 7051 7054
intro 7055
dne 7056
mp 6891 7057 2456
= 184 2767
imp 7059 89
all 7060
imp 7061 89
imp 7062 7035
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
= 184 3458
imp 7071 89
all 7072
imp 7073 89
= 5022 5
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 3570 7079
imp 7080 89
imp 7081 89
imp 7074 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
= 443 2767
imp 7091 89
all 7092
imp 7093 89
imp 2097 7032
imp 7095 89
imp 7096 89
imp 7094 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
spec 7088 5 2456
spec 7100 1 2456
+ 675 1
= 7105 676
imp 7106 89
all 7107
imp 7108 89
+ 692 1
= 7110 5
imp 7111 89
all 7112
imp 7113 89
imp 7114 6524
imp 4608 7115
spec 6537 312 6538
spec 7116 313 7117
mp 2423 7118 2456
spec 117 312 2456
mp 7109 7119 7120
mp 6871 2456 7121
mp 2762 2456 2456
mp 5017 7123 2456
intro 7124
mp 6873 7122 7125
intro 7126
mp 6876 7104 7127
intro 7128
mp 7102 7103 7129
intro 7130
intro 7131
mp 5017 2456 2456
intro 7133
intro 7134
mp 6872 2456 7135
intro 7136
dne 7137
mp 5017 7132 7138
intro 7139
intro 7123
intro 7141
mp 6872 2456 7142
intro 7143
dne 7144
mp 2762 7140 7145
intro 7146
mp 6873 2456 2456
intro 7148
intro 7149
mp 7009 2456 7150
intro 7151
dne 7152
mp 6873 7147 7153
intro 7154
mp 7009 2456 4833
intro 7156
dne 7157
mp 2423 7155 7158
intro 7159
mp 7010 7160 2456
mp 7090 2456 7161
intro 7162
gen 7163
mp 7012 2456 7164
intro 7165
dne 7166
mp 7070 2456 7167
intro 7168
gen 7169
mp 7015 7058 7170
intro 7171
dne 7172
mp 6882 2456 7173
intro 7174
mp 6892 7008 7175
intro 7176
dne 7177
intro 7178
mp 6883 2456 7179
= 1409 142
imp 7181 89
all 7182
imp 7183 89
= 1426 312
imp 7185 89
all 7186
imp 7187 89
= 5 312
imp 7189 89
subst 4705 142 1089 2456 5094
= 1426 142
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
= 1426 127
imp 7197 89
all 7198
imp 7199 89
imp 7196 7200
= 1426 1121
imp 7202 89
all 7203
imp 7204 89
imp 7205 7201
imp 7201 7205
imp 7207 89
imp 7206 7208
= 247 460
imp 7210 89
all 7211
imp 7212 89
= 59 467
imp 7214 89
all 7215
imp 7216 89
= 1 460
imp 257 7218
imp 7217 7219
all 7220
imp 7221 89
imp 7213 7222
imp 7223 89
= 1523 990
imp 7225 89
all 7226
imp 7227 89
= 1523 312
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7233 5605
imp 7228 7234
imp 7234 7228
imp 7236 89
imp 7235 7237
imp 7238 89
imp 7224 7239
= 247 467
imp 7241 89
all 7242
imp 7243 89
= 59 614
imp 7245 89
all 7246
imp 7247 89
= 1 467
imp 257 7249
imp 7248 7250
all 7251
imp 7252 89
imp 7244 7253
imp 7254 89
= 5022 69
imp 7256 89
all 7257
imp 7258 89
= 5022 17
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7264 7078
imp 7259 7265
imp 7265 7259
imp 7267 89
imp 7266 7268
imp 7269 89
imp 7255 7270
all 7271
spec 1365 675 2456
spec 7272 127 7273
spec 7240 17 7274
mp 6973 7275 2456
mp 7207 2456 2456
intro 7277
intro 7278
mp 7209 7276 7279
intro 7280
dne 7281
imp 3440 7082
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7195 7290
imp 7290 7195
imp 7292 89
imp 7291 7293
imp 3477 3537
all 7295
imp 7296 89
imp 3473 7297
imp 7298 89
imp 7299 89
imp 442 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 3511 3614
all 7309
imp 7310 89
imp 3507 7311
imp 7312 89
imp 7313 89
imp 442 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
* 614 1
= 7323 5
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 3643 7328
imp 7329 89
imp 7330 89
imp 3555 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 5605 7339
imp 7339 5605
imp 7341 89
imp 7340 7342
imp 7343 89
imp 7322 7344
spec 7345 127 2456
mp 7308 7346 2456
mp 7292 2456 2456
intro 7348
intro 7349
mp 7294 7347 7350
intro 7351
dne 7352
imp 4608 7097
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
spec 7288 5 2456
spec 7356 1 2456
= 25 675
imp 7361 89
all 7362
imp 7363 89
imp 1138 6524
imp 136 7365
spec 225 5 2456
spec 7366 312 7367
= 443 6
imp 7369 89
all 7370
imp 7371 89
imp 7372 136
spec 924 5 2456
spec 7373 312 7374
mp 6871 7375 2456
mp 7364 7368 7376
mp 7190 7377 2456
mp 2423 2456 7378
mp 6873 7379 7125
intro 7380
mp 7010 7360 7381
intro 7382
mp 7358 7359 7383
intro 7384
mp 7290 7353 7385
mp 7195 2456 7386
intro 7387
dne 7388
intro 7389
mp 7201 7282 7390
subst 5605 1089 142 7191 7391
mp 7188 2456 7392
intro 7393
* 676 460
s 7395
= 7 7396
imp 7397 89
all 7398
imp 7399 89
* 1 7396
+ 7401 5
= 467 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7400 7407
imp 7408 89
= 443 7396
imp 7410 89
all 7411
imp 7412 89
+ 7401 127
= 467 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7413 7419
imp 7420 89
* 2767 467
s 7422
= 311 7423
imp 7424 89
all 7425
imp 7426 89
* 1 7423
+ 7428 142
= 614 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
= 7 7423
imp 7437 89
all 7438
imp 7439 89
+ 7428 5
= 614 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
= 127 1
imp 7448 7449
imp 7436 7450
* 3458 614
s 7452
= 184 7453
imp 7454 89
all 7455
imp 7456 89
* 1 7453
+ 7458 17
= 697 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7457 7464
imp 7465 89
= 7 7453
imp 7467 89
all 7468
imp 7469 89
+ 7458 5
= 697 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 7478 119
imp 7466 7479
all 7480
= 184 2866
imp 7482 89
all 7483
imp 7484 89
+ 2871 17
= 481 7486
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7485 7491
imp 7492 89
imp 2879 119
imp 7493 7494
all 7495
all 7496
= 479 401
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 399 7502
imp 7503 89
= 479 413
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 412 7509
imp 7510 89
imp 7511 119
imp 7504 7512
all 7513
all 7514
all 7515
spec 426 460 2456
spec 7516 692 7517
spec 7497 312 7518
spec 7481 17 7519
spec 7451 1 7520
mp 7421 7521 2456
mp 7409 7522 2456
refl 17
law 7524
subst 877 17 1 7523 7525
subst 5605 1 17 7526 2456
intro 7527
* 6 467
s 7529
= 184 7530
imp 7531 89
all 7532
imp 7533 89
* 1 7530
+ 7535 17
= 614 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7534 7541
imp 7542 89
subst 7543 5 312 2456 2456
mp 7409 7528 7544
intro 7545
mp 7201 7282 7546
subst 5605 1089 142 7191 7547
mp 7188 2456 7548
intro 7549
mp 7190 7394 7550
intro 7551
dne 7552
intro 7553
mp 5017 7554 7138
intro 7555
mp 2762 7556 7145
intro 7557
mp 6875 2456 7150
intro 7559
dne 7560
mp 6873 7558 7561
intro 7562
mp 6871 2456 2456
intro 7564
intro 7565
mp 6875 2456 7566
intro 7567
dne 7568
mp 6871 7563 7569
intro 7570
mp 6876 7571 2456
mp 7188 2456 7572
intro 7573
gen 7574
mp 6878 2456 7575
intro 7576
dne 7577
mp 7184 2456 7578
intro 7579
gen 7580
mp 6881 2456 7581
intro 7582
dne 7583
intro 7584
mp 6884 7180 7585
intro 7586
intro 7587
mp 805 2456 2456
intro 7589
intro 7590
mp 6628 2456 7591
intro 7592
dne 7593
mp 805 7588 7594
intro 7595
intro 6918
intro 7597
mp 6628 2456 7598
intro 7599
dne 7600
mp 6627 7596 7601
intro 7602
mp 6629 2456 2456
intro 7604
intro 7605
mp 6631 2456 7606
intro 7607
dne 7608
mp 6629 7603 7609
intro 7610
mp 6612 2456 2456
intro 7612
intro 7613
mp 6631 2456 7614
intro 7615
dne 7616
mp 6612 7611 7617
intro 7618
mp 6632 7619 2456
mp 6887 2456 7620
intro 7621
gen 7622
mp 6634 2456 7623
intro 7624
dne 7625
mp 6867 2456 7626
intro 7627
gen 7628
mp 6637 6843 7629
intro 7630
dne 7631
intro 7632
gen 7633
intro 7634
gen 7635
mp 6388 6598 7636
intro 7637
gen 7638
gen 7639
gen 7640
mp 2160 6353 7641
intro 7642
imp 2782 2893
imp 7644 89
imp 7645 89
imp 442 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
= 127 59
imp 7655 89
imp 779 7656
imp 7657 89
imp 7658 89
imp 7654 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
= 311 3460
imp 7668 89
all 7669
imp 7670 89
+ 3465 142
= 17 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7671 7677
imp 7678 89
imp 7679 3480
imp 7680 89
imp 7681 89
imp 442 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
* 676 692
s 7691
= 7 7692
imp 7693 89
all 7694
imp 7695 89
* 1 7692
+ 7697 5
= 460 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7696 7703
imp 7704 89
= 142 59
imp 7706 89
imp 7705 7707
imp 7708 89
imp 7709 89
imp 7690 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
* 676 127
s 7719
= 184 7720
imp 7721 89
all 7722
imp 7723 89
* 1 7720
+ 7725 17
= 142 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
s 676
* 7734 127
s 7735
= 539 7736
imp 7737 89
all 7738
imp 7739 89
* 1 7736
+ 7741 69
= 142 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
imp 7749 89
imp 7705 7750
imp 7751 89
imp 7752 89
imp 7733 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
spec 1998 127 2456
mp 6909 7761 6916
= 311 3494
imp 7763 89
all 7764
imp 7765 89
+ 3499 142
= 17 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7766 7772
imp 7773 89
imp 7774 3540
imp 7775 89
imp 7776 89
imp 442 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
* 2767 460
s 7786
= 7 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 5
= 467 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
= 312 59
imp 7801 89
imp 7800 7802
imp 7803 89
imp 7804 89
imp 7785 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
s 614
* 7814 5
s 7815
= 311 7816
imp 7817 89
all 7818
imp 7819 89
* 1 7816
+ 7821 142
= 17 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7820 7827
imp 7828 89
= 7 697
imp 7830 89
all 7831
imp 7832 89
imp 7833 3614
all 7834
imp 7835 89
imp 7829 7836
imp 7837 89
imp 7838 89
imp 442 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
* 3458 467
s 7848
= 7 7849
imp 7850 89
all 7851
imp 7852 89
* 1 7849
+ 7854 5
= 614 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7853 7860
imp 7861 89
= 675 59
imp 7863 89
imp 7862 7864
imp 7865 89
imp 7866 89
imp 7847 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
= 2663 3494
imp 7876 89
all 7877
imp 7878 89
+ 3499 312
= 17 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7879 7885
imp 7886 89
imp 7887 3540
imp 7888 89
imp 7889 89
imp 442 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
= 312 70
imp 7899 89
imp 7800 7900
imp 7901 89
imp 7902 89
imp 7898 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
spec 7873 5 2456
spec 7906 1 2456
= 312 435
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 433 7915
imp 7916 89
= 312 2857
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 2856 7922
imp 7923 89
= 460 401
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 399 7929
imp 7930 89
= 460 548
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 546 7936
imp 7937 89
imp 7938 89
imp 2879 7939
imp 7940 89
imp 7941 89
imp 7931 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 2786 7950
all 7951
imp 7952 89
imp 7924 7953
imp 7954 89
imp 7955 89
imp 7917 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
spec 7688 127 2456
s 5151
= 247 7963
imp 7964 89
all 7965
imp 7966 89
* 1 7963
+ 7968 51
= 142 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7967 7974
imp 7975 89
* 333 675
s 7977
= 184 7978
imp 7979 89
all 7980
imp 7981 89
* 1 7978
+ 7983 17
= 692 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7982 7989
imp 7990 89
* 540 675
s 7992
= 539 7993
imp 7994 89
all 7995
imp 7996 89
* 1 7993
+ 7998 69
= 692 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7997 8004
imp 8005 89
imp 8006 89
imp 2026 8007
imp 8008 89
imp 8009 89
imp 7991 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 696 8018
all 8019
imp 8020 89
imp 7733 8021
imp 8022 89
imp 8023 89
imp 7976 8024
imp 8025 89
spec 7959 17 2456
mp 7976 2456 2456
mp 7733 2456 2456
= 7 2767
imp 8030 89
all 8031
imp 8032 89
= 7 3458
imp 8034 89
all 8035
imp 8036 89
= 184 1663
imp 8038 89
all 8039
imp 8040 89
+ 1668 17
= 460 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8041 8047
imp 8048 89
* 540 692
s 8050
= 539 8051
imp 8052 89
all 8053
imp 8054 89
* 1 8051
+ 8056 69
= 460 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8055 8062
imp 8063 89
imp 8064 89
imp 2879 8065
imp 8066 89
imp 8067 89
imp 8049 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8037 8076
spec 8077 1 2456
= 7110 2767
imp 8079 89
all 8080
imp 8081 89
+ 460 1
= 8083 5
imp 8084 89
all 8085
imp 8086 89
imp 8087 201
imp 3440 8088
= 443 17
imp 8090 89
all 8091
imp 8092 89
imp 123 6524
imp 8093 8094
all 8095
spec 140 208 2456
spec 8096 675 8097
spec 8089 676 8098
mp 696 8099 2456
spec 117 675 2456
mp 8082 8100 8101
mp 8033 8078 8102
intro 8103
gen 8104
mp 8020 8029 8105
intro 8106
mp 8023 8028 8107
intro 8108
mp 8026 8027 8109
intro 8110
mp 7961 7962 8111
intro 8112
mp 7690 2456 8113
mp 7705 2456 2456
= 2663 7736
imp 8116 89
all 8117
imp 8118 89
+ 7741 312
= 142 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8119 8125
imp 8126 89
s 2767
* 8128 142
s 8129
= 3457 8130
imp 8131 89
all 8132
imp 8133 89
* 1 8130
+ 8135 675
= 312 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8134 8141
imp 8142 89
= 7 8130
imp 8144 89
all 8145
imp 8146 89
+ 8135 5
= 312 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
= 312 1
imp 8155 8156
imp 8143 8157
s 3458
* 8159 312
s 8160
= 184 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 17
= 675 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
= 7 8161
imp 8175 89
all 8176
imp 8177 89
+ 8166 5
= 675 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 8186 119
imp 8174 8187
all 8188
= 7 7978
imp 8190 89
all 8191
imp 8192 89
+ 7983 5
= 692 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8193 8199
imp 8200 89
imp 8201 119
imp 7991 8202
all 8203
all 8204
= 460 413
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 412 8210
imp 8211 89
imp 8212 119
imp 7931 8213
all 8214
all 8215
all 8216
spec 426 127 2456
spec 8217 17 8218
spec 8205 313 8219
spec 8189 142 8220
spec 8158 59 8221
mp 8127 8222 2456
mp 7749 8223 2456
mp 7706 8115 8224
intro 8225
mp 7709 8114 8226
intro 8227
mp 7712 7910 8228
intro 8229
mp 7908 7909 8230
intro 8231
intro 8232
mp 7749 2456 2456
intro 8234
intro 8235
mp 7751 2456 8236
intro 8237
dne 8238
mp 7749 8233 8239
intro 8240
intro 8115
intro 8242
mp 7751 2456 8243
intro 8244
dne 8245
mp 7705 8241 8246
intro 8247
mp 7752 2456 2456
intro 8249
intro 8250
mp 7754 2456 8251
intro 8252
dne 8253
mp 7752 8248 8254
intro 8255
intro 8029
intro 8257
mp 7754 2456 8258
intro 8259
dne 8260
mp 7733 8256 8261
intro 8262
mp 7755 8263 2456
mp 7875 2456 8264
intro 8265
gen 8266
mp 7757 2456 8267
intro 8268
dne 8269
mp 7813 2456 8270
intro 8271
gen 8272
mp 7760 7762 8273
intro 8274
dne 8275
intro 8276
mp 1999 2456 2456
intro 8278
intro 8279
mp 2001 2456 8280
intro 8281
dne 8282
mp 1999 8277 8283
intro 8284
mp 603 2456 2456
intro 8286
intro 8287
mp 2001 2456 8288
intro 8289
dne 8290
mp 603 8285 8291
intro 8292
mp 2002 2456 2456
intro 8294
intro 8295
mp 2004 2456 8296
intro 8297
dne 8298
mp 2002 8293 8299
intro 8300
mp 442 2456 2456
intro 8302
intro 8303
mp 2004 2456 8304
intro 8305
dne 8306
mp 442 8301 8307
intro 8308
mp 2005 8309 2456
mp 7718 2456 8310
intro 8311
gen 8312
mp 2007 2456 8313
intro 8314
dne 8315
mp 7667 2456 8316
intro 8317
gen 8318
mp 2010 2456 8319
intro 8320
dne 8321
intro 8322
gen 8323
gen 8324
gen 8325
gen 8326
mp 2082 7643 8327
intro 8328
s 5149
= 311 8330
imp 8331 89
all 8332
imp 8333 89
* 1 8330
+ 8335 142
= 127 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
= 7 8330
imp 8344 89
all 8345
imp 8346 89
+ 8335 5
= 127 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8347 8353
imp 8354 89
imp 8355 7449
imp 8343 8356
= 184 7963
imp 8358 89
all 8359
imp 8360 89
+ 7968 17
= 142 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8361 8367
imp 8368 89
= 7 7963
imp 8370 89
all 8371
imp 8372 89
+ 7968 5
= 142 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8373 8379
imp 8380 89
imp 8381 119
imp 8369 8382
all 8383
= 675 401
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 399 8389
imp 8390 89
= 675 413
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 412 8396
imp 8397 89
imp 8398 119
imp 8391 8399
all 8400
all 8401
all 8402
spec 426 5 2456
spec 8403 1 8404
spec 424 0 8405
spec 8384 17 8406
spec 8357 51 8407
mp 455 8408 2456
mp 442 8409 2456
intro 8410
mp 1955 2456 2456
intro 8412
intro 8413
mp 1957 2456 8414
intro 8415
dne 8416
mp 1955 8411 8417
intro 8418
mp 455 2456 2456
intro 8420
intro 8421
mp 1957 2456 8422
intro 8423
dne 8424
mp 455 8419 8425
intro 8426
mp 1958 2456 2456
intro 8428
intro 8429
mp 1960 2456 8430
intro 8431
dne 8432
mp 1958 8427 8433
intro 8434
mp 1960 2456 8304
intro 8436
dne 8437
mp 442 8435 8438
intro 8439
mp 1961 8440 2456
mp 510 2456 8441
intro 8442
gen 8443
mp 1963 2456 8444
intro 8445
dne 8446
mp 1438 2456 8447
intro 8448
gen 8449
mp 1966 2456 8450
intro 8451
dne 8452
intro 8453
gen 8454
gen 8455
gen 8456
mp 1971 8329 8457
intro 8458
= 8 51
imp 8460 89
all 8461
imp 8462 89
imp 1935 89
imp 8463 8464
imp 251 8465
all 8466
s 1927
+ 8468 1
* 246 246
= 8469 8470
imp 8471 89
all 8472
imp 8473 89
= 8469 1753
imp 8475 89
all 8476
imp 8477 89
imp 219 8464
imp 251 8479
all 8480
imp 8481 1942
imp 8478 8482
imp 1931 8483
spec 1925 1927 2456
spec 8484 51 8485
+ 246 51
= 8487 1927
spec 1929 51 2456
= 8487 1
+ 51 51
+ 51 8491
= 1927 1
+ 8491 51
+ 8491 1
+ 51 267
= 8495 8496
+ 5140 1
+ 51 8
= 8498 8499
all 8500
spec 23 51 2456
spec 8501 51 8502
spec 8497 51 8503
s 8491
= 1 8494
= 8494 1
+ 8491 0
s 8508
= 8509 208
add0 8491
law 8511
refl 8509
law 8513
subst 8510 8508 8491 8512 8514
addS 8491 0
law 8516
subst 8507 8509 8505 8515 8517
refl 8494
law 8519
subst 8506 8494 8505 8518 8520
= 1927 208
= 1 8491
= 8491 1
+ 51 0
s 8525
= 8526 208
add0 51
law 8528
refl 8526
law 8530
subst 8527 8525 51 8529 8531
addS 51 0
law 8533
subst 8524 8526 246 8532 8534
refl 8491
law 8536
subst 8523 8491 246 8535 8537
refl 1927
law 8539
subst 8522 246 8491 8538 8540
subst 8493 8505 8494 8521 8541
subst 8493 8494 8492 8504 8542
subst 1936 1927 8492 8543 8540
+ 1 51
= 8487 8545
refl 8487
law 8547
subst 8546 246 8491 8538 8548
subst 8490 8494 8492 8504 8549
subst 8490 8492 1927 8544 8550
mp 8488 8489 8551
intro 8552
mp 1931 8486 8553
+ 8468 0
= 8555 8470
spec 8472 0 2456
= 8555 1
+ 51 8492
= 1 8470
= 8470 1
* 8491 8491
= 8562 1
+ 8491 8491
spec 8497 8491 8503
* 51 8491
+ 8566 8566
= 8567 1
+ 8491 8566
= 8569 8495
= 8566 1
+ 1738 1738
= 8572 1
+ 51 1738
= 8574 267
spec 56 51 2456
refl 8574
law 8577
subst 8575 1738 51 8576 8578
+ 1 1738
= 8572 8580
refl 8572
law 8582
subst 8581 1738 51 8576 8583
subst 8573 8574 8491 8579 8584
* 51 267
+ 1738 55
= 8586 8587
* 51 8
+ 428 55
= 8589 8590
all 8591
spec 74 51 2456
spec 8592 51 8593
spec 8588 51 8594
subst 8571 8572 8491 8585 8595
refl 8569
law 8597
subst 8570 8566 8491 8596 8598
+ 1 8566
= 8567 8600
refl 8567
law 8602
subst 8601 8566 8491 8596 8603
subst 8568 8569 8564 8599 8604
* 8491 1
+ 55 55
= 8606 8607
spec 5165 51 5166
spec 8608 8491 8609
subst 8563 8567 8564 8605 8610
subst 8563 8564 8559 8565 8611
* 8491 246
= 8613 8606
refl 8613
law 8615
subst 8614 246 8491 8538 8616
* 1 246
= 8470 8618
refl 8470
law 8620
subst 8619 246 8491 8538 8621
subst 8561 8613 8562 8617 8622
subst 8561 8562 8559 8612 8623
subst 8560 8470 8559 8624 8621
+ 8559 0
add0 8559
law 8627
+ 1 0
= 8555 8629
= 8468 1
+ 8492 51
= 8632 1
+ 51 8494
= 8634 267
refl 8634
law 8636
subst 8635 8494 8492 8504 8637
+ 8492 1
+ 51 8495
= 8639 8640
spec 8501 8491 8502
spec 8641 51 8642
subst 8633 8634 8559 8638 8643
s 8492
= 1 8632
+ 8492 0
s 8647
= 8648 208
add0 8492
law 8650
refl 8648
law 8652
subst 8649 8647 8492 8651 8653
addS 8492 0
law 8655
subst 8633 8648 8645 8654 8656
refl 8632
law 8658
subst 8646 8632 8645 8657 8659
= 8468 208
refl 8468
law 8662
subst 8661 1927 8492 8543 8663
subst 8631 8645 8632 8660 8664
subst 8631 8632 8559 8644 8665
refl 8555
law 8667
subst 8630 8468 8559 8666 8668
subst 8558 8626 8559 8628 8669
subst 8558 8559 8470 8625 8670
mp 8556 8557 8671
intro 8672
mp 8474 8554 8673
spec 5816 1 5817
spec 5815 51 8675
mp 251 8676 2456
mp 8463 8677 2456
mp 5806 5807 8678
intro 8679
intro 8680
intro 8681
gen 8682
mp 8467 8674 8683
mp 1942 8459 8684
intro 8685
= 1759 142
imp 8687 89
all 8688
imp 8689 89
= 311 1753
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8690 8695
imp 8696 89
imp 8697 123
all 8698
imp 8699 1912
imp 251 8700
all 8701
imp 8702 89
imp 1811 8703
imp 8704 89
imp 1921 8705
imp 8705 1921
imp 8707 89
imp 8706 8708
spec 1910 5 2456
mp 8707 2456 2456
intro 8711
intro 8712
mp 8709 8710 8713
intro 8714
dne 8715
mp 1811 2456 2456
= 8 127
imp 8718 89
all 8719
imp 8720 89
imp 933 89
imp 8721 8722
imp 251 8723
spec 8724 1 2456
mp 251 8725 2456
imp 6524 89
imp 8727 8721
spec 1748 5 2456
spec 8728 1 8729
imp 8697 89
all 8731
spec 1799 17 2456
= 311 142
imp 8734 89
all 8735
imp 8736 89
spec 196 127 2456
* 333 333
+ 8739 1
= 8740 142
imp 8741 89
all 8742
imp 8743 89
= 311 8739
imp 8745 89
all 8746
imp 8747 89
* 310 310
= 2663 8749
imp 8750 89
all 8751
imp 8752 89
+ 8749 1
= 8754 5
imp 8755 89
all 8756
imp 8757 89
= 2663 5
imp 8759 89
all 8760
imp 8761 89
imp 8758 8762
imp 8753 8763
= 3457 17
imp 8765 89
all 8766
imp 8767 89
= 3457 5
imp 8769 89
all 8770
imp 8771 89
imp 123 8772
imp 8768 8773
all 8774
* 183 183
spec 140 333 2456
spec 8775 8776 8777
spec 8764 127 8778
mp 8748 8779 2456
= 8740 1750
imp 8781 89
all 8782
imp 8783 89
= 8754 495
imp 8785 89
all 8786
imp 8787 89
= 1877 5
imp 8789 89
all 8790
imp 8791 89
imp 8792 8758
imp 8788 8793
* 313 313
+ 8795 1
= 8796 17
imp 8797 89
all 8798
imp 8799 89
= 8796 5
imp 8801 89
all 8802
imp 8803 89
imp 123 8804
imp 8800 8805
all 8806
* 1 1
spec 140 8776 2456
spec 8807 8808 8809
spec 8794 127 8810
= 8754 69
imp 8812 89
all 8813
imp 8814 89
imp 6534 8815
imp 6530 8816
= 2663 127
imp 8818 89
all 8819
imp 8820 89
* 313 17
+ 8822 1
= 8823 163
imp 8824 89
all 8825
imp 8826 89
imp 123 8827
imp 8821 8828
all 8829
= 3457 127
imp 8831 89
all 8832
imp 8833 89
* 676 17
+ 8835 1
= 8836 163
imp 8837 89
all 8838
imp 8839 89
imp 123 8840
imp 8834 8841
all 8842
all 8843
spec 172 183 2456
spec 8844 1 8845
spec 8830 183 8846
spec 8817 1 8847
imp 136 6534
imp 1820 8849
= 2663 17
imp 8851 89
all 8852
imp 8853 89
imp 123 8762
imp 8854 8855
all 8856
spec 140 183 2456
spec 8857 5 8858
spec 8850 1 8859
mp 8093 8860 2456
= 1759 312
imp 8862 89
all 8863
imp 8864 89
= 2663 1753
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 8865 8870
imp 8871 89
imp 8872 136
spec 8873 1 2456
mp 8697 8874 2456
mp 123 8861 8875
mp 6524 8848 8876
mp 6524 8877 8876
mp 8784 8811 8878
mp 8690 2456 2456
intro 8880
intro 8881
mp 8696 2456 8882
intro 8883
dne 8884
mp 8690 8879 8885
mp 8744 8780 8886
mp 8737 8738 8887
mp 89 2456 8888
intro 8889
gen 8890
mp 8732 8733 8891
intro 8892
dne 8893
intro 8894
mp 1746 8730 8895
mp 219 8726 8896
mp 929 8897 2456
intro 8898
intro 8899
intro 8900
gen 8901
mp 8702 8717 8902
intro 8903
mp 8705 8716 8904
intro 8905
intro 8906
intro 8907
gen 8908
gen 8909
mp 1926 8686 8910
intro 8911
mp 251 2456 6344
imp 1892 89
all 8914
spec 1799 5 2456
= 184 127
imp 8917 89
all 8918
imp 8919 89
= 70 127
imp 8921 89
all 8922
imp 8923 89
imp 6524 1802
imp 1349 8925
imp 967 8926
spec 1815 5 2456
spec 8927 17 8928
mp 8924 8929 2456
mp 1811 8930 2456
= 443 183
imp 8932 89
all 8933
imp 8934 89
imp 201 6524
imp 8935 8936
spec 6537 208 6538
spec 8937 17 8938
imp 136 7372
spec 190 5 2456
spec 8940 1 8941
imp 8697 136
spec 8943 1 2456
mp 1892 8944 2456
mp 123 8942 8945
mp 188 8939 8946
imp 8697 1088
spec 1845 17 2456
mp 1349 2456 2456
intro 8950
intro 8951
mp 1354 2456 8952
intro 8953
dne 8954
mp 1349 8949 8955
spec 8948 1 8956
mp 1892 8957 2456
mp 862 8947 8958
mp 8920 8931 8959
mp 1355 8960 2456
mp 89 2456 8961
intro 8962
gen 8963
mp 8915 8916 8964
intro 8965
dne 8966
intro 8967
intro 8968
intro 8969
gen 8970
mp 1902 8913 8971
intro 8972
intro 8973
mp 1906 2456 8974
spec 1875 1 2456
mp 251 8976 2456
mp 1802 8977 2456
imp 8872 123
all 8979
imp 8980 8722
imp 251 8981
spec 8982 1 2456
= 51 1
imp 8984 89
imp 8985 251
imp 271 8986
spec 225 51 2456
spec 8987 1 8988
spec 4921 1 4922
spec 112 1 2456
mp 112 8990 8991
spec 1863 1 2456
spec 1862 17 8993
= 64 17
spec 927 5 2456
= 5076 1
= 1 69
* 1 17
= 70 8999
spec 66 5 2456
spec 9000 1 9001
refl 59
law 9003
subst 8998 59 64 9002 9004
subst 8997 59 17 2456 9005
mp 8995 8996 9006
intro 9007
mp 929 8994 9008
spec 6326 17 6327
spec 6330 17 6335
mp 2472 9011 6337
mp 1349 9012 2456
mp 882 9010 9013
subst 877 17 0 2456 7525
mp 4912 9014 9015
intro 9016
mp 1238 9009 9017
subst 206 0 1 2456 4927
mp 206 9018 9019
intro 9020
mp 4919 8992 9021
mp 271 8989 9022
imp 6524 1138
spec 204 5 2456
spec 9024 17 9025
mp 8920 9026 2456
= 70 17
subst 258 1 51 2456 5527
spec 53 5 2456
subst 9028 51 1 9029 9030
subst 8998 59 5 9031 9004
subst 1137 59 17 2456 9032
mp 1175 9027 9033
intro 9034
subst 256 51 1 2456 5475
mp 256 9035 9036
intro 9037
mp 8985 9023 9038
mp 251 8983 9039
= 1877 142
imp 9041 89
all 9042
imp 9043 89
* 127 127
+ 9045 1
= 9046 312
imp 9047 89
all 9048
imp 9049 89
imp 9050 8873
= 1877 675
imp 9052 89
all 9053
imp 9054 89
= 1759 675
imp 9056 89
all 9057
imp 9058 89
= 3457 1753
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9059 9064
imp 9065 89
imp 9066 123
imp 9055 9067
all 9068
spec 1896 127 2456
spec 9069 5 9070
spec 9051 1 9071
all 1092
imp 9073 89
= 1877 1089
imp 9075 89
all 9076
imp 9077 89
= 9046 1121
imp 9079 89
all 9080
imp 9081 89
+ 1121 1
= 9083 5
imp 9084 89
all 9085
imp 9086 89
= 9046 5
imp 9088 89
all 9089
imp 9090 89
imp 9087 9091
imp 9082 9092
* 142 142
+ 9094 1
= 9095 17
imp 9096 89
all 9097
imp 9098 89
= 9095 5
imp 9100 89
all 9101
imp 9102 89
imp 123 9103
imp 9099 9104
all 9105
spec 140 1750 2456
spec 9106 69 9107
spec 9093 127 9108
= 25 17
imp 9110 89
all 9111
imp 9112 89
= 128 142
imp 9114 89
all 9115
imp 9116 89
= 9046 496
imp 9118 89
all 9119
imp 9120 89
imp 136 9121
imp 9117 9122
= 143 312
imp 9124 89
all 9125
imp 9126 89
= 162 990
imp 9128 89
all 9129
imp 9130 89
imp 123 9131
imp 9127 9132
all 9133
= 6265 127
imp 9135 89
all 9136
imp 9137 89
* 312 17
+ 9139 1
= 9140 163
imp 9141 89
all 9142
imp 9143 89
imp 123 9144
imp 9138 9145
all 9146
all 9147
spec 172 5 2456
spec 9148 17 9149
spec 9134 5 9150
spec 9123 5 9151
imp 132 89
= 143 5
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
= 8 142
imp 9159 89
all 9160
imp 9161 89
imp 9158 9162
spec 221 17 2456
spec 9163 5 9164
mp 9153 9165 2456
mp 1214 9152 9166
spec 107 5 2456
mp 9113 9167 9168
mp 9078 9109 9169
= 69 127
= 1089 1
imp 9172 9087
spec 125 69 2456
spec 9173 127 9174
mp 9171 9175 2456
mp 9074 9170 9176
mp 9044 9072 9177
mp 8697 9178 2456
intro 9179
gen 9180
mp 8699 9040 9181
mp 929 9182 9008
mp 89 2456 9183
intro 9184
all 8943
spec 8982 5 2456
mp 1811 9187 2456
= 9046 142
imp 9189 89
all 9190
imp 9191 89
= 9095 312
imp 9193 89
all 9194
imp 9195 89
imp 8872 9157
imp 9196 9197
spec 9069 17 9070
spec 9198 1 9199
= 9046 1089
imp 9201 89
all 9202
imp 9203 89
= 9095 1121
imp 9205 89
all 9206
imp 9207 89
imp 9087 9103
imp 9208 9209
* 312 312
+ 9211 1
= 9212 17
imp 9213 89
all 9214
imp 9215 89
= 9212 5
imp 9217 89
all 9218
imp 9219 89
imp 123 9220
imp 9216 9221
all 9222
spec 140 495 2456
spec 9223 69 9224
spec 9210 127 9225
= 128 127
imp 9227 89
all 9228
imp 9229 89
= 143 142
imp 9231 89
all 9232
imp 9233 89
= 9095 496
imp 9235 89
all 9236
imp 9237 89
imp 9157 9238
imp 9234 9239
= 6265 312
imp 9241 89
all 9242
imp 9243 89
= 9140 990
imp 9245 89
all 9246
imp 9247 89
imp 123 9248
imp 9244 9249
all 9250
= 7105 127
imp 9252 89
all 9253
imp 9254 89
+ 6170 1
= 9256 163
imp 9257 89
all 9258
imp 9259 89
imp 123 9260
imp 9255 9261
all 9262
all 9263
spec 172 17 2456
spec 9264 17 9265
spec 9251 17 9266
spec 9240 5 9267
spec 107 17 2456
mp 9230 9268 9269
mp 132 9270 2456
mp 9204 9226 9271
mp 9074 9272 9176
mp 9192 9200 9273
mp 8697 9274 2456
intro 9275
gen 9276
mp 9186 9188 9277
mp 8924 9278 2456
mp 89 2456 9279
intro 9280
mp 215 9185 9281
intro 9282
dne 9283
mp 89 2456 9284
intro 9285
gen 9286
mp 254 2456 9287
intro 9288
dne 9289
intro 9290
mp 306 2456 2456
intro 9292
intro 9293
mp 1866 2456 9294
intro 9295
dne 9296
mp 306 9291 9297
intro 9298
mp 1866 2456 6341
intro 9300
dne 9301
mp 251 9299 9302
intro 9303
mp 1867 2456 2456
intro 9305
intro 9306
mp 1869 2456 9307
intro 9308
dne 9309
mp 1867 9304 9310
intro 9311
mp 1869 2456 4863
intro 9313
dne 9314
mp 255 9312 9315
intro 9316
mp 1870 9317 2456
mp 89 2456 9318
intro 9319
gen 9320
mp 1872 8978 9321
intro 9322
dne 9323
intro 9324
dne 9325
intro 9326
mp 1902 2456 2456
intro 9328
intro 9329
mp 1904 2456 9330
intro 9331
dne 9332
mp 1902 9327 9333
intro 9334
mp 1904 2456 6341
intro 9336
dne 9337
mp 251 9335 9338
intro 9339
mp 1905 9340 2456
intro 9341
mp 1907 8975 9342
intro 9343
gen 9344
mp 1911 8912 9345
intro 9346
spec 1748 1 2456
spec 1747 5 9348
= 443 127
imp 9350 89
all 9351
imp 9352 89
spec 196 17 2456
+ 1753 1
= 9355 127
imp 9356 89
all 9357
imp 9358 89
= 311 8776
imp 9360 89
all 9361
imp 9362 89
+ 8776 1
= 9364 5
imp 9365 89
all 9366
imp 9367 89
imp 9368 6534
imp 9363 9369
* 208 208
spec 8857 9371 8858
spec 9370 17 9372
mp 1889 2456 2456
intro 9374
intro 9375
mp 1891 2456 9376
intro 9377
dne 9378
mp 1889 9373 9379
= 9355 495
imp 9381 89
all 9382
imp 9383 89
= 9364 9045
imp 9385 89
all 9386
imp 9387 89
imp 9091 9368
imp 9388 9389
= 8740 17
imp 9391 89
all 9392
imp 9393 89
= 8740 5
imp 9395 89
all 9396
imp 9397 89
imp 123 9398
imp 9394 9399
all 9400
spec 140 9371 2456
spec 9401 1750 9402
spec 9390 17 9403
= 9364 163
imp 9405 89
all 9406
imp 9407 89
imp 201 9408
imp 8920 9409
= 443 142
imp 9411 89
all 9412
imp 9413 89
* 333 17
+ 9415 1
= 9416 496
imp 9417 89
all 9418
imp 9419 89
imp 123 9420
imp 9414 9421
all 9422
* 310 17
+ 9424 1
= 9425 163
imp 9426 89
all 9427
imp 9428 89
imp 123 9429
imp 1820 9430
all 9431
all 9432
spec 172 208 2456
spec 9433 5 9434
spec 9423 208 9435
spec 9410 5 9436
mp 306 9437 2456
mp 306 9438 2456
mp 9384 9404 9439
mp 1881 9440 2456
mp 9359 9380 9441
mp 9353 9354 9442
intro 9443
mp 1865 9349 9444
intro 9445
intro 9446
gen 9447
gen 9448
gen 9449
mp 1897 9347 9450
intro 9451
spec 1858 1 2456
mp 251 9453 2456
mp 1802 9454 2456
imp 862 89
imp 251 9456
imp 9457 89
imp 9458 89
imp 929 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
spec 9462 1 2456
spec 1862 5 8993
mp 255 9466 2456
= 0 5
spec 6326 5 6327
spec 6330 5 6335
mp 2472 9470 6337
mp 1811 9471 2456
mp 905 9469 9472
subst 900 5 0 2456 4760
mp 9468 9473 9474
intro 9475
mp 1860 9467 9476
mp 206 9477 9019
intro 9478
mp 4919 8992 9479
mp 271 8989 9480
mp 256 2456 9036
intro 9482
mp 8985 9481 9483
mp 251 2456 9484
spec 225 1 2456
spec 224 5 9486
spec 285 1 2456
spec 284 5 9488
mp 255 9489 2456
mp 1860 9490 9476
mp 219 9487 9491
mp 1847 9492 2456
mp 306 9485 9493
intro 9494
mp 1867 4861 9495
intro 9496
mp 1870 9465 9497
intro 9498
intro 9499
mp 1847 2456 2456
intro 9501
intro 9502
mp 1849 2456 9503
intro 9504
dne 9505
mp 1847 9500 9506
intro 9507
mp 257 2456 2456
intro 9509
intro 9510
mp 1849 2456 9511
intro 9512
dne 9513
mp 257 9508 9514
intro 9515
mp 1850 2456 2456
intro 9517
intro 9518
mp 1852 2456 9519
intro 9520
dne 9521
mp 1850 9516 9522
intro 9523
mp 1852 2456 4863
intro 9525
dne 9526
mp 255 9524 9527
intro 9528
mp 1853 9529 2456
mp 9464 2456 9530
intro 9531
gen 9532
mp 1855 9455 9533
intro 9534
dne 9535
intro 9536
intro 9537
gen 9538
mp 1876 9452 9539
intro 9540
spec 291 1 2456
subst 255 5 0 2456 2456
mp 290 9542 9543
mp 206 2456 9544
intro 9545
intro 9546
intro 9547
gen 9548
gen 9549
mp 1864 9541 9550
intro 9551
imp 900 89
imp 9553 89
imp 257 9554
imp 9555 89
imp 9556 89
imp 929 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
spec 9560 1 2456
mp 1847 9509 2456
intro 9564
mp 1850 4861 9565
intro 9566
mp 1853 9563 9567
intro 9568
mp 9562 2456 9569
intro 9570
dne 9571
intro 9572
intro 9573
gen 9574
mp 261 6339 9575
intro 9576
mp 264 2456 9577
intro 9578
dne 9579
intro 9580
intro 9581
gen 9582
mp 1859 9552 9583
intro 9584
imp 1892 862
imp 1349 9586
spec 1842 5 2456
spec 9587 1 9588
mp 1811 9589 2456
mp 1778 9590 2456
intro 9591
gen 9592
intro 9593
gen 9594
mp 1846 9585 9595
intro 9596
imp 136 89
imp 9598 862
spec 308 5 2456
spec 9599 1 9600
= 1877 17
imp 9602 89
all 9603
imp 9604 89
= 184 495
imp 9606 89
all 9607
imp 9608 89
= 443 9045
imp 9610 89
all 9611
imp 9612 89
imp 9091 6524
imp 9613 9614
spec 6537 1750 6538
spec 9615 5 9616
spec 1838 5 2456
mp 1811 9618 2456
mp 9609 9617 9619
= 1877 1750
imp 9621 89
all 9622
imp 9623 89
= 9046 495
imp 9625 89
all 9626
imp 9627 89
imp 8792 9091
imp 9628 9629
spec 9106 8808 9107
spec 9630 5 9631
= 9046 69
imp 9633 89
all 9634
imp 9635 89
imp 136 9636
imp 132 9637
spec 9148 1 9149
spec 170 5 9639
spec 9638 1 9640
mp 123 9641 2456
mp 123 9642 2456
mp 9624 9632 9643
mp 1771 2456 2456
intro 9645
intro 9646
mp 1777 2456 9647
intro 9648
dne 9649
mp 1771 9644 9650
mp 9605 9620 9651
mp 6511 6512 9652
intro 9653
mp 215 9601 9654
intro 9655
intro 9656
gen 9657
gen 9658
mp 1843 9597 9659
intro 9660
+ 429 1
= 9662 1750
imp 9663 89
all 9664
imp 9665 89
= 7 429
imp 9667 89
all 9668
imp 9669 89
= 184 8330
imp 9671 89
all 9672
imp 9673 89
+ 8330 1
= 9675 5
imp 9676 89
all 9677
imp 9678 89
imp 9679 201
imp 9674 9680
s 55
spec 8096 9682 8097
spec 9681 8808 9683
= 208 9682
= 6 1
imp 9686 201
spec 125 208 2456
spec 9687 9682 9688
= 1 429
= 429 1
spec 15 1 2456
spec 14 51 9692
= 1 5173
= 5173 1
s 8629
= 5181 208
add0 1
law 9698
refl 9696
law 9700
subst 9697 8629 1 9699 9701
addS 1 0
law 9703
subst 9695 9696 208 9702 9704
refl 8545
law 9706
subst 9694 8545 208 9705 9707
= 429 208
spec 56 1 2456
refl 9682
law 9711
subst 9709 55 1 9710 9712
subst 9691 208 8545 9708 9713
subst 9691 8545 267 9693 9714
subst 9690 9682 267 9715 9712
subst 9686 8545 267 9693 9708
subst 9686 267 9682 9716 9717
mp 9685 9689 9718
mp 9670 9684 9719
= 9675 495
imp 9721 89
all 9722
imp 9723 89
imp 8792 9679
imp 9724 9725
+ 7963 1
= 9727 17
imp 9728 89
all 9729
imp 9730 89
= 9727 5
imp 9732 89
all 9733
imp 9734 89
imp 123 9735
imp 9731 9736
all 9737
spec 140 9682 2456
spec 9738 8808 9739
spec 9726 8808 9740
= 9675 69
imp 9742 89
all 9743
imp 9744 89
imp 123 9745
imp 905 9746
imp 1811 9747
= 9675 163
imp 9749 89
all 9750
imp 9751 89
imp 123 9752
imp 905 9753
imp 1349 9754
all 9755
all 9756
spec 1832 51 2456
spec 9757 1 9758
spec 9756 1 9759
spec 9748 1 9760
mp 251 9761 2456
mp 251 6338 2456
mp 271 9762 9763
spec 107 1 2456
mp 107 9764 9765
mp 9666 9741 9766
= 8808 8808
= 1750 1
imp 9769 8792
spec 125 8808 2456
spec 9770 8808 9771
refl 8808
law 9773
mp 9768 9772 9774
mp 1763 9767 9775
mp 9666 9720 9776
intro 9777
gen 9778
mp 1839 9661 9779
intro 9780
= 1822 9424
imp 9782 89
all 9783
imp 9784 89
* 312 127
s 9786
+ 9787 1
* 313 127
= 9788 9789
imp 9790 89
all 9791
imp 9792 89
+ 9789 1
= 9794 5
imp 9795 89
all 9796
imp 9797 89
= 9788 5
imp 9799 89
all 9800
imp 9801 89
imp 9798 9802
imp 9793 9803
s 5221
+ 9805 1
= 9806 17
imp 9807 89
all 9808
imp 9809 89
= 9806 5
imp 9811 89
all 9812
imp 9813 89
imp 123 9814
imp 9810 9815
all 9816
* 333 5
s 163
spec 140 9819 2456
spec 9817 9818 9820
spec 9804 70 9821
+ 161 51
+ 9823 1
= 9824 9424
imp 9825 89
all 9826
imp 9827 89
= 1822 9823
imp 9829 89
all 9830
imp 9831 89
+ 9786 51
= 9788 9833
imp 9834 89
all 9835
imp 9836 89
+ 9833 1
= 9838 5
imp 9839 89
all 9840
imp 9841 89
imp 9842 9802
imp 9837 9843
+ 163 51
spec 9817 9845 9820
spec 9844 9818 9846
= 9819 9845
= 1821 1
imp 9849 9802
spec 125 9819 2456
spec 9850 9845 9851
* 5 127
+ 51 9853
= 1 9823
= 9823 1
+ 9853 51
+ 1270 1
+ 1 1270
= 9858 9859
spec 15 9853 2456
spec 9860 51 9861
= 9823 8545
* 1 142
= 498 9864
spec 66 127 2456
spec 9865 5 9866
refl 9845
law 9868
subst 9863 163 9853 9867 9869
subst 9856 9857 9854 9862 9870
subst 9855 9845 9854 9871 9869
s 9853
+ 1270 51
= 1 9874
= 9874 1
+ 9853 0
s 9877
+ 1270 0
s 9879
= 9880 208
add0 9853
law 9882
refl 9878
law 9884
subst 9881 9877 9853 9883 9885
addS 9853 0
law 9887
subst 9876 9878 9873 9886 9888
refl 9857
law 9890
subst 9875 9857 9873 9889 9891
= 1821 208
refl 9819
law 9894
subst 9893 163 9853 9867 9895
subst 9849 9873 9857 9892 9896
subst 9849 9857 9854 9862 9897
subst 9849 9854 9845 9872 9898
mp 9848 9852 9899
mp 9832 9847 9900
+ 161 17
+ 9902 1
= 9903 9424
imp 9904 89
all 9905
imp 9906 89
= 9824 9902
imp 9908 89
all 9909
imp 9910 89
+ 9786 127
= 9838 9912
imp 9913 89
all 9914
imp 9915 89
+ 9912 1
= 9917 5
imp 9918 89
all 9919
imp 9920 89
imp 9921 9842
imp 9916 9922
+ 5221 51
+ 9924 1
= 9925 17
imp 9926 89
all 9927
imp 9928 89
= 9925 5
imp 9930 89
all 9931
imp 9932 89
imp 123 9933
imp 9929 9934
all 9935
+ 163 5
spec 140 9845 2456
spec 9936 9937 9938
spec 9923 9818 9939
= 162 161
imp 9941 89
all 9942
imp 9943 89
+ 9786 1
= 9945 9786
imp 9946 89
all 9947
imp 9948 89
+ 9786 5
= 9838 9950
imp 9951 89
all 9952
imp 9953 89
imp 271 9954
imp 9949 9955
+ 5221 1
= 9957 5221
imp 9958 89
all 9959
imp 9960 89
+ 5221 17
+ 9962 1
+ 5221 5
= 9963 9964
imp 9965 89
all 9966
imp 9967 89
imp 123 9968
imp 9961 9969
all 9970
+ 5209 1
= 9972 127
imp 9973 89
all 9974
imp 9975 89
+ 5263 1
= 9977 150
imp 9978 89
all 9979
imp 9980 89
imp 123 9981
imp 9976 9982
all 9983
all 9984
spec 159 163 2456
spec 9985 163 9986
spec 9971 51 9987
spec 9956 5 9988
spec 107 163 2456
mp 9944 9989 9990
mp 905 9991 2456
mp 9911 9940 9992
= 9937 9818
= 9902 1
imp 9995 9921
spec 125 9937 2456
spec 9996 9818 9997
+ 5 9853
= 1 9424
= 9424 1
+ 51 127
* 10002 5
+ 51 142
* 10004 17
= 10005 1
+ 428 163
+ 5149 161
= 10008 1
+ 5 163
+ 17 161
= 10011 25
refl 10010
law 10013
subst 10012 163 9853 9867 10014
+ 1 161
= 10008 10016
spec 56 5 2456
refl 10007
law 10019
subst 10017 428 5 10018 10020
subst 10009 10010 9999 10015 10021
* 10004 1
+ 55 498
= 10023 10024
spec 5165 127 5166
spec 10025 5 10026
subst 10006 10007 9999 10022 10027
= 9424 8999
= 310 1
+ 127 51
spec 5116 51 5117
+ 142 51
= 1 10033
= 10033 1
s 6043
s 5951
= 10037 208
add0 127
law 10039
refl 10036
law 10041
subst 10038 6043 127 10040 10042
addS 127 0
law 10044
subst 10035 10036 333 10043 10045
refl 10031
law 10047
subst 10034 10031 333 10046 10048
subst 10030 10031 10002 10032 10049
refl 9818
law 10051
subst 10029 333 10002 10050 10052
subst 10001 10003 9999 10028 10053
subst 10000 9818 9999 10054 10052
+ 9853 5
spec 9860 5 9861
= 9902 42
refl 9937
law 10059
subst 10058 163 9853 9867 10060
subst 9995 10056 9999 10057 10061
subst 9995 9999 9818 10055 10062
mp 9994 9998 10063
mp 9907 9993 10064
mp 9828 9901 10065
mp 9785 9822 10066
= 2663 142
imp 10068 89
all 10069
imp 10070 89
= 9794 496
imp 10072 89
all 10073
imp 10074 89
imp 136 10075
imp 10071 10076
= 3457 312
imp 10078 89
all 10079
imp 10080 89
= 8836 990
imp 10082 89
all 10083
imp 10084 89
imp 123 10085
imp 10081 10086
all 10087
+ 2767 1
= 10089 127
imp 10090 89
all 10091
imp 10092 89
* 2767 17
+ 10094 1
= 10095 163
imp 10096 89
all 10097
imp 10098 89
imp 123 10099
imp 10093 10100
all 10101
all 10102
spec 172 333 2456
spec 10103 17 10104
spec 10088 5 10105
spec 10077 1 10106
mp 1820 10107 2456
mp 123 10108 2456
mp 9429 10067 10109
intro 10110
intro 10111
intro 10112
gen 10113
gen 10114
gen 10115
gen 10116
mp 1833 9781 10117
intro 10118
imp 1138 1802
imp 4783 10120
imp 967 10121
spec 1806 5 2456
spec 10122 1 10123
mp 282 10124 2456
= 51 5
imp 251 8985
spec 204 51 2456
spec 10127 5 10128
mp 1811 10129 2456
subst 900 5 51 2456 4760
mp 10126 10130 10131
intro 10132
mp 1801 10125 10133
spec 9024 1 9025
mp 201 10135 2456
mp 202 10134 10136
intro 10137
intro 10138
intro 10139
gen 10140
gen 10141
mp 1816 10119 10142
intro 10143
mp 261 2456 2456
intro 10145
intro 10146
mp 263 2456 10147
intro 10148
dne 10149
spec 260 5 10150
mp 282 10151 2456
mp 1801 10152 2456
mp 119 2456 10153
intro 10154
intro 10155
intro 10156
intro 10157
gen 10158
gen 10159
mp 1807 10144 10160
intro 10161
= 1759 183
imp 10163 89
all 10164
imp 10165 89
+ 2493 1
= 10167 1753
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 10166 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 1799 10177
all 10178
= 1759 0
imp 10180 89
all 10181
imp 10182 89
= 267 1753
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 10183 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
ind 1799
spec 10191 0 2456
mp 1745 10195 2456
intro 10196
mp 10193 10194 10197
= 1759 310
imp 10199 89
all 10200
imp 10201 89
+ 588 1
= 10203 1753
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10202 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 1892 10213
spec 1795 5 2456
spec 10214 1 10215
mp 1778 10216 2456
mp 1793 2456 10217
intro 10218
gen 10219
mp 1798 2456 10220
intro 10221
dne 10222
intro 10223
gen 10224
mp 10179 10198 10225
mp 1800 10162 10226
intro 10227
= 9355 183
imp 10229 89
all 10230
imp 10231 89
s 6
* 10233 10233
= 10167 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10232 10239
imp 10240 89
spec 1791 208 2456
* 2493 2493
= 7 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 9368 10248
imp 10249 89
= 8 8776
imp 10251 89
all 10252
imp 10253 89
= 1753 1
imp 10254 10255
imp 9368 10256
spec 229 9371 2456
spec 10257 6 10258
= 1783 5
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
= 8 333
imp 10265 89
all 10266
imp 10267 89
imp 10264 10268
spec 1748 6 2456
spec 10269 9371 10270
mp 10172 10271 2456
mp 10232 10259 10272
mp 1775 2456 2456
intro 10274
intro 10275
mp 1777 2456 10276
intro 10277
dne 10278
mp 1775 10273 10279
spec 1766 208 2456
subst 10250 9371 6 10280 10281
mp 10241 10242 10282
intro 10283
mp 1793 2456 10284
intro 10285
spec 1791 1 2456
= 25 183
imp 10288 89
all 10289
imp 10290 89
imp 136 8792
imp 1881 10292
= 9046 17
imp 10294 89
all 10295
imp 10296 89
imp 123 9091
imp 10297 10298
all 10299
spec 140 8808 2456
spec 10300 5 10301
spec 10293 6 10302
mp 1771 10303 9650
spec 117 5 2456
mp 10291 10304 10305
mp 10166 2456 10306
mp 10171 10307 2456
intro 10308
mp 10174 10287 10309
intro 10310
mp 1793 2456 10311
intro 10312
mp 10172 10286 10313
intro 10314
dne 10315
intro 10316
gen 10317
gen 10318
mp 1796 10228 10319
intro 10320
spec 107 8808 2456
mp 1763 2456 10322
spec 1757 1 2456
mp 1757 10323 10324
intro 10325
gen 10326
mp 1767 10321 10327
intro 10328
s 8808
+ 1 1
+ 10330 10331
= 10332 9371
spec 1755 10331 2456
+ 5 5
+ 1751 10335
= 10336 1
+ 1 8808
+ 1 10338
+ 51 10339
= 1 1753
* 267 267
* 5140 5140
= 10343 1
+ 267 10338
spec 8501 1 8502
spec 8500 10338 10346
* 1 267
+ 8586 10348
* 51 5140
* 5 5140
+ 10350 10351
= 10352 1
+ 267 10348
+ 5140 10351
= 10355 8498
= 10351 1
+ 52 8808
* 5 51
+ 10359 1750
+ 1 1750
= 10360 10361
spec 53 1 2456
refl 10358
law 10364
subst 10362 52 1 10363 10365
* 5 267
+ 10359 59
= 10367 10368
spec 74 1 2456
spec 73 51 10370
spec 10369 1 10371
subst 10357 10358 10338 10366 10372
refl 10354
law 10374
subst 10356 10348 10338 10373 10375
+ 1 10351
= 10352 10377
= 10350 1
+ 1738 428
= 10380 1
+ 51 55
+ 51 428
= 10383 267
refl 10382
law 10385
subst 10384 55 1 9710 10386
+ 1 428
= 10380 10388
refl 8587
law 10390
subst 10389 1738 51 8576 10391
subst 10381 10382 267 10387 10392
spec 8588 1 8594
subst 10379 8587 267 10393 10394
refl 10349
law 10396
subst 10378 8586 267 10395 10397
subst 10353 10354 10345 10376 10398
spec 5165 1 5166
spec 5164 267 10400
subst 10344 10349 10345 10399 10401
subst 10344 10345 10340 10347 10402
* 267 208
* 5140 6
= 10405 5162
refl 10404
law 10407
subst 10406 208 267 9717 10408
* 1 6
= 1753 10410
refl 9371
law 10412
subst 10411 208 267 9717 10413
subst 10255 10404 10342 10409 10414
subst 10255 10342 10340 10403 10415
subst 10341 9371 10340 10416 10413
+ 51 8808
+ 10418 10331
+ 51 1750
+ 10420 10335
= 10421 1
+ 8808 10331
+ 51 10423
+ 1750 10335
+ 51 10425
= 10426 267
= 10425 1
+ 8808 1
+ 1 10429
+ 1750 5
+ 5 10431
= 10432 8
= 1759 10361
spec 15 8808 2456
spec 10434 1 10435
refl 10430
law 10437
subst 10433 10429 10338 10436 10438
+ 1750 8
+ 5 1759
= 10440 10441
+ 495 8
+ 5 1877
= 10443 10444
all 10445
spec 34 8808 2456
spec 10446 1 10447
spec 10442 1 10448
subst 10428 10430 10339 10439 10449
refl 10424
law 10451
subst 10427 10423 10339 10450 10452
+ 10420 1
+ 51 1759
= 10454 10455
spec 8501 8808 8502
spec 10456 10331 10457
subst 10422 10424 10340 10453 10458
+ 1 10335
= 10336 10460
= 1751 1
+ 8808 51
spec 10434 51 10435
+ 1750 51
= 1 10465
= 10465 1
+ 8808 0
s 10468
+ 1750 0
s 10470
= 10471 208
add0 8808
law 10473
refl 10469
law 10475
subst 10472 10468 8808 10474 10476
addS 8808 0
law 10478
subst 10467 10469 10330 10477 10479
refl 10463
law 10481
subst 10466 10463 10330 10480 10482
subst 10462 10463 10418 10464 10483
refl 10332
law 10485
subst 10461 10330 10418 10484 10486
subst 10337 10419 10340 10459 10487
subst 10337 10340 9371 10417 10488
mp 10333 10334 10489
intro 10490
gen 10491
mp 1758 10329 10492
intro 10493
imp 219 89
spec 308 1 2456
spec 307 5 10496
mp 10495 10497 2456
mp 201 2456 10498
intro 10499
dne 10500
intro 10501
gen 10502
gen 10503
mp 1749 10494 10504
intro 10505
+ 1732 0
= 10507 0
spec 1735 0 2456
= 10507 1
+ 0 0
add0 0
law 10512
= 10507 8629
mul0 0
law 10515
refl 10507
law 10517
subst 10514 1732 0 10516 10518
subst 10510 10511 0 10513 10519
mp 10508 10509 10520
intro 10521
mp 1737 2456 10522
= 8525 1738
spec 1740 0 2456
= 8525 1
= 1 1738
refl 1738
law 10528
subst 10527 1738 51 8576 10529
subst 10526 51 1738 10530 8529
mp 10524 10525 10531
intro 10532
mp 1742 10523 10533
intro 10534
mp 1745 10506 10535
intro 10536
imp 607 1647
all 10538
imp 10539 89
imp 603 10540
imp 10541 89
imp 10542 89
imp 442 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 6371 1709
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 967 10559
imp 10559 967
imp 10561 89
imp 10560 10562
imp 10563 89
imp 10551 10564
all 10565
imp 1724 10566
all 10567
imp 459 660
all 10569
imp 10570 89
imp 455 10571
imp 10572 89
imp 10573 89
imp 442 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 8201 799
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 3571
imp 10588 89
imp 10589 89
imp 6406 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 282 10598
imp 10598 282
imp 10600 89
imp 10599 10601
imp 10602 89
imp 10582 10603
all 10604
ind 1724
imp 459 1647
all 10607
imp 10608 89
imp 455 10609
imp 10610 89
imp 10611 89
imp 442 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 256
= 481 469
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 466 10626
imp 10627 89
imp 10628 734
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 556
imp 10634 89
imp 10635 89
imp 408 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 459 10644
all 10645
imp 10646 89
imp 455 10647
imp 10648 89
imp 10649 89
imp 442 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 256
all 10659
imp 476 2822
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 556
imp 10666 89
imp 10667 89
imp 408 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 459 10676
all 10677
imp 10678 89
imp 455 10679
imp 10680 89
imp 10681 89
imp 442 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 256
all 10691
all 10692
= 2967 484
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 522
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 207 10705
imp 10706 89
imp 478 10707
imp 10708 89
imp 10709 89
imp 476 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 556
imp 10716 89
imp 10717 89
imp 408 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 459 10726
all 10727
imp 10728 89
imp 455 10729
imp 10730 89
imp 10731 89
imp 442 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 256
all 10741
all 10742
all 10743
spec 586 312 2456
spec 10744 142 10745
spec 10693 127 10746
spec 10660 17 10747
spec 10621 1 10748
mp 10582 10749 2456
subst 967 1 51 10750 2456
mp 6446 6447 10751
mp 1438 6442 10752
intro 10753
dne 10754
intro 10755
mp 10599 2456 10756
mp 10588 2456 6548
intro 10758
dne 10759
mp 2180 6545 10760
intro 10761
mp 10587 2456 2456
intro 10763
intro 10764
mp 10588 2456 10765
intro 10766
dne 10767
mp 10587 10762 10768
intro 10769
mp 10589 2456 2456
intro 10771
intro 10772
mp 10591 2456 10773
intro 10774
dne 10775
mp 10589 10770 10776
intro 10777
mp 10591 2456 6572
intro 10779
dne 10780
mp 6406 10778 10781
intro 10782
mp 10592 10783 2456
mp 89 2456 10784
intro 10785
gen 10786
mp 10594 2456 10787
intro 10788
dne 10789
mp 89 2456 10790
intro 10791
gen 10792
mp 10597 2456 10793
intro 10794
dne 10795
intro 10796
dne 10797
intro 10798
mp 10600 10757 10799
intro 10800
intro 10801
gen 10802
mp 10605 10606 10803
imp 696 2838
all 10805
imp 10806 89
imp 691 10807
imp 10808 89
imp 10809 89
imp 442 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 6700 1696
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 806
imp 10824 89
imp 10825 89
imp 10818 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 6657 750
all 10834
imp 10835 89
imp 6653 10836
imp 10837 89
imp 10838 89
imp 442 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 2786 3002
all 10848
imp 10849 89
imp 2782 10850
imp 10851 89
imp 10852 89
imp 442 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 7409 532
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 806
imp 10867 89
imp 10868 89
imp 10861 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10847 10877
imp 607 2838
all 10879
imp 10880 89
imp 603 10881
imp 10882 89
imp 10883 89
imp 442 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
* 310 624
s 10893
= 7 10894
imp 10895 89
all 10896
imp 10897 89
* 1 10894
+ 10899 5
= 715 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 10898 10905
imp 10906 89
imp 10907 3123
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 556
imp 10913 89
imp 10914 89
imp 408 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 696 10923
all 10924
imp 10925 89
imp 691 10926
imp 10927 89
imp 10928 89
imp 442 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
* 313 467
s 10938
= 7 10939
imp 10940 89
all 10941
imp 10942 89
* 1 10939
+ 10944 5
= 614 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10943 10950
imp 10951 89
imp 10952 644
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 806
imp 10958 89
imp 10959 89
imp 10937 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10892 10968
all 10969
= 624 616
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 613 10975
imp 10976 89
imp 10977 2986
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 556
imp 10983 89
imp 10984 89
imp 408 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 607 10993
all 10994
imp 10995 89
imp 603 10996
imp 10997 89
imp 10998 89
imp 442 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
= 713 705
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 703 11012
imp 11013 89
imp 11014 3235
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 556
imp 11020 89
imp 11021 89
imp 408 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 696 11030
all 11031
imp 11032 89
imp 691 11033
imp 11034 89
imp 11035 89
imp 442 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
= 697 772
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 770 11049
imp 11050 89
imp 11051 1631
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 806
imp 11057 89
imp 11058 89
imp 11044 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 11007 11067
all 11068
all 11069
imp 623 3123
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 556
imp 11076 89
imp 11077 89
imp 408 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 607 11086
all 11087
imp 11088 89
imp 603 11089
imp 11090 89
imp 11091 89
imp 442 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
+ 3215 17
+ 11101 483
= 3297 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 522
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 207 11114
imp 11115 89
imp 478 11116
imp 11117 89
imp 11118 89
imp 712 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 556
imp 11125 89
imp 11126 89
imp 408 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 696 11135
all 11136
imp 11137 89
imp 691 11138
imp 11139 89
imp 11140 89
imp 442 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 779 734
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 806
imp 11155 89
imp 11156 89
imp 11149 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11100 11165
all 11166
all 11167
all 11168
= 3216 627
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 522
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 207 11181
imp 11182 89
imp 478 11183
imp 11184 89
imp 11185 89
imp 623 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 11191 556
imp 11192 89
imp 11193 89
imp 408 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 607 11202
all 11203
imp 11204 89
imp 603 11205
imp 11206 89
imp 11207 89
imp 442 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
v n22
+ 11217 163
= 11218 717
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 522
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 207 11230
imp 11231 89
imp 478 11232
imp 11233 89
imp 11234 89
imp 712 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 556
imp 11241 89
imp 11242 89
imp 408 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 696 11251
all 11252
imp 11253 89
imp 691 11254
imp 11255 89
imp 11256 89
imp 442 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
= 2803 782
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 522
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 207 11277
imp 11278 89
imp 478 11279
imp 11280 89
imp 11281 89
imp 779 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 806
imp 11288 89
imp 11289 89
imp 11265 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11216 11298
all 11299
all 11300
all 11301
all 11302
spec 823 675 2456
spec 11303 312 11304
spec 11169 142 11305
spec 11070 127 11306
spec 10970 5 11307
spec 10878 1 11308
mp 10551 11309 2456
imp 4076 1520
imp 11311 89
imp 11312 89
imp 6851 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 6847 11321
imp 11321 6847
imp 11323 89
imp 11322 11324
imp 11325 89
imp 4112 5019
imp 11327 89
imp 11328 89
imp 6871 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 1453 11337
imp 11337 1453
imp 11339 89
imp 11338 11340
imp 11341 89
imp 10866 1520
imp 11343 89
imp 11344 89
imp 6896 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
spec 11335 127 2456
imp 10823 1706
imp 11352 89
imp 11353 89
imp 6909 11354
imp 11355 89
spec 11348 1 2456
mp 10823 2456 2456
mp 1705 11358 6998
intro 11359
mp 11353 6917 11360
intro 11361
mp 11356 11357 11362
intro 11363
mp 11350 11351 11364
intro 11365
mp 11337 2456 11366
intro 11367
imp 2423 11329
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 6891 11376
imp 11376 6891
imp 11378 89
imp 11377 11379
imp 2864 10850
imp 11381 89
imp 11382 89
imp 442 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 4149 7032
imp 11392 89
imp 11393 89
imp 2747 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 1518 11402
imp 11402 1518
imp 11404 89
imp 11403 11405
imp 11406 89
imp 11391 11407
spec 11408 5 2456
mp 10818 11409 2456
mp 11377 2456 2456
intro 11411
intro 11412
mp 11380 11410 11413
intro 11414
dne 11415
mp 6891 11416 2456
imp 7062 11394
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 4560 7079
imp 11426 89
imp 11427 89
imp 7074 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 1636 7032
imp 11437 89
imp 11438 89
imp 7094 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
spec 11434 5 2456
spec 11442 1 2456
mp 4112 2456 2456
mp 5017 11447 2456
intro 11448
mp 11328 7122 11449
intro 11450
mp 11331 11446 11451
intro 11452
mp 11444 11445 11453
intro 11454
intro 11455
mp 11327 2456 7135
intro 11457
dne 11458
mp 5017 11456 11459
intro 11460
intro 11447
intro 11462
mp 11327 2456 11463
intro 11464
dne 11465
mp 4112 11461 11466
intro 11467
mp 11328 2456 2456
intro 11469
intro 11470
mp 11369 2456 11471
intro 11472
dne 11473
mp 11328 11468 11474
intro 11475
mp 11369 2456 4833
intro 11477
dne 11478
mp 2423 11476 11479
intro 11480
mp 11370 11481 2456
mp 11436 2456 11482
intro 11483
gen 11484
mp 11372 2456 11485
intro 11486
dne 11487
mp 11425 2456 11488
intro 11489
gen 11490
mp 11375 11417 11491
intro 11492
dne 11493
mp 11337 2456 11494
intro 11495
mp 6892 11368 11496
intro 11497
dne 11498
intro 11499
mp 11338 2456 11500
imp 3440 11428
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 7195 11509
imp 11509 7195
imp 11511 89
imp 11510 11512
imp 3477 10923
all 11514
imp 11515 89
imp 3473 11516
imp 11517 89
imp 11518 89
imp 442 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
* 310 715
s 11528
= 7 11529
imp 11530 89
all 11531
imp 11532 89
* 1 11529
+ 11534 5
= 713 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11533 11540
imp 11541 89
imp 11542 3235
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 556
imp 11548 89
imp 11549 89
imp 408 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 3511 11558
all 11559
imp 11560 89
imp 3507 11561
imp 11562 89
imp 11563 89
imp 442 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 3031 2822
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 7328
imp 11578 89
imp 11579 89
imp 3555 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 5605 11588
imp 11588 5605
imp 11590 89
imp 11589 11591
imp 11592 89
imp 11572 11593
spec 11594 127 2456
mp 11527 11595 2456
mp 11511 2456 2456
intro 11597
intro 11598
mp 11513 11596 11599
intro 11600
dne 11601
imp 4608 11439
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
spec 11507 5 2456
spec 11605 1 2456
mp 11328 7379 11449
intro 11610
mp 11370 11609 11611
intro 11612
mp 11607 11608 11613
intro 11614
mp 11509 11602 11615
mp 7195 2456 11616
intro 11617
dne 11618
intro 11619
mp 7201 7282 11620
subst 5605 1089 142 7191 11621
mp 7188 2456 11622
intro 11623
imp 7448 644
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 206 1174
imp 282 1502
= 142 51
imp 509 11632
= 142 246
imp 512 11634
imp 11635 89
imp 11633 11636
imp 11637 89
imp 494 11638
imp 11639 89
imp 11631 11640
imp 11641 89
imp 11642 89
imp 634 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 207 11648
imp 11649 89
imp 11630 11650
imp 11651 89
imp 11652 89
imp 7448 11653
imp 11654 89
imp 11655 89
all 11656
imp 206 492
imp 282 1174
= 127 51
imp 509 11660
= 127 246
imp 512 11662
imp 11663 89
imp 11661 11664
imp 11665 89
imp 494 11666
imp 11667 89
imp 11659 11668
imp 11669 89
imp 11670 89
imp 1621 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 207 11676
imp 11677 89
imp 11658 11678
imp 11679 89
imp 11680 89
imp 7478 11681
imp 11682 89
imp 11683 89
all 11684
= 142 17
imp 477 492
+ 715 496
+ 1613 498
= 11688 11689
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 967 1174
imp 1397 11660
imp 3866 11662
imp 11699 89
imp 11698 11700
imp 11701 89
imp 3441 11702
imp 11703 89
imp 11697 11704
imp 11705 89
imp 11706 89
imp 11696 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 1860 11712
imp 11713 89
imp 11687 11714
imp 11715 89
imp 477 1502
imp 967 5001
= 312 51
imp 1397 11719
= 312 246
imp 3866 11721
imp 11722 89
imp 11720 11723
imp 11724 89
imp 3441 11725
imp 11726 89
imp 11718 11727
imp 11728 89
imp 11729 89
imp 11696 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 1860 11735
imp 11736 89
imp 11717 11737
imp 11738 89
imp 492 5001
+ 713 990
+ 716 992
= 11741 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
= 675 0
imp 2180 11750
= 675 51
imp 3922 11752
= 675 246
imp 3924 11754
imp 11755 89
imp 11753 11756
imp 11757 89
imp 3571 11758
imp 11759 89
imp 11751 11760
imp 11761 89
imp 11762 89
imp 11749 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 1238 11768
imp 11769 89
imp 11740 11770
imp 11771 89
imp 11749 3933
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 1238 11777
imp 11778 89
imp 3900 11779
imp 11780 89
imp 11781 8156
imp 11772 11782
imp 1174 477
+ 2802 1407
+ 2804 1409
= 11785 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 1705 492
imp 2248 510
imp 2250 513
imp 11796 89
imp 11795 11797
imp 11798 89
imp 1706 11799
imp 11800 89
imp 11794 11801
imp 11802 89
imp 11803 89
imp 11793 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 2228 11809
imp 11810 89
imp 11784 11811
imp 11812 89
imp 11793 2259
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 2228 11818
imp 11819 89
imp 2227 11820
imp 11821 89
imp 11822 119
imp 11813 11823
all 11824
+ 2966 1424
= 11826 1507
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 1545
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 1504 11838
imp 11839 89
imp 1503 11840
imp 11841 89
imp 11833 1566
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 1504 11847
imp 11848 89
imp 1555 11849
imp 11850 89
imp 11851 119
imp 11842 11852
all 11853
all 11854
imp 5001 477
+ 675 1521
+ 1506 1523
= 11857 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 5017 492
imp 5033 510
imp 5035 513
imp 11868 89
imp 11867 11869
imp 11870 89
imp 5019 11871
imp 11872 89
imp 11866 11873
imp 11874 89
imp 11875 89
imp 11865 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 5003 11881
imp 11882 89
imp 11856 11883
imp 11884 89
imp 11865 5044
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 5003 11890
imp 11891 89
imp 5002 11892
imp 11893 89
imp 11894 119
imp 11885 11895
all 11896
all 11897
all 11898
spec 1581 5 2456
spec 11899 481 11900
spec 11855 697 11901
spec 11825 142 11902
spec 11783 17 11903
mp 11739 11904 2456
mp 11716 11905 2456
intro 11906
imp 724 11643
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 207 11912
imp 11913 89
imp 11630 11914
imp 11915 89
* 3492 697
s 11917
= 184 11918
imp 11919 89
all 11920
imp 11921 89
* 1 11918
+ 11923 17
= 481 11924
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 11922 11929
imp 11930 89
= 7 11918
imp 11932 89
all 11933
imp 11934 89
+ 11923 5
= 481 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11935 11941
imp 11942 89
imp 11943 119
imp 11931 11944
* 7814 481
s 11946
= 184 11947
imp 11948 89
all 11949
imp 11950 89
* 1 11947
+ 11952 17
= 479 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11951 11958
imp 11959 89
= 7 11947
imp 11961 89
all 11962
imp 11963 89
+ 11952 5
= 479 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11964 11970
imp 11971 89
imp 11972 119
imp 11960 11973
all 11974
= 184 3513
imp 11976 89
all 11977
imp 11978 89
+ 3518 17
= 624 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11979 11985
imp 11986 89
imp 3526 119
imp 11987 11988
all 11989
all 11990
= 715 401
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 399 11996
imp 11997 89
= 715 413
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 412 12003
imp 12004 89
imp 12005 119
imp 11998 12006
all 12007
all 12008
all 12009
spec 426 614 2456
spec 12010 467 12011
spec 11991 692 12012
spec 11975 1 12013
spec 11945 5 12014
mp 7478 12015 2456
mp 7466 12016 2456
subst 11916 1 5 12017 2456
mp 11716 11907 12018
intro 12019
mp 11680 2456 2456
intro 12021
intro 12022
mp 11682 2456 12023
intro 12024
dne 12025
mp 11680 12020 12026
intro 12027
mp 7478 2456 2456
intro 12029
intro 12030
mp 11682 2456 12031
intro 12032
dne 12033
mp 7478 12028 12034
intro 12035
mp 11683 12036 2456
mp 11686 2456 12037
intro 12038
gen 12039
mp 11685 2456 12040
intro 12041
dne 12042
intro 12043
mp 11652 2456 2456
intro 12045
intro 12046
mp 11654 2456 12047
intro 12048
dne 12049
mp 11652 12044 12050
intro 12051
mp 7448 2456 2456
intro 12053
intro 12054
mp 11654 2456 12055
intro 12056
dne 12057
mp 7448 12052 12058
intro 12059
mp 11655 12060 2456
mp 1136 2456 12061
intro 12062
gen 12063
mp 11657 2456 12064
intro 12065
dne 12066
subst 877 17 1 12067 7525
subst 5605 1 17 12068 2456
intro 12069
imp 3570 11681
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
subst 12075 5 312 2456 2456
mp 11629 12070 12076
intro 12077
mp 7201 7282 12078
subst 5605 1089 142 7191 12079
mp 7188 2456 12080
intro 12081
mp 7190 11624 12082
intro 12083
dne 12084
intro 12085
mp 5017 12086 11459
intro 12087
mp 4112 12088 11466
intro 12089
mp 11330 2456 11471
intro 12091
dne 12092
mp 11328 12090 12093
intro 12094
mp 11330 2456 7566
intro 12096
dne 12097
mp 6871 12095 12098
intro 12099
mp 11331 12100 2456
mp 7188 2456 12101
intro 12102
gen 12103
mp 11333 2456 12104
intro 12105
dne 12106
mp 7184 2456 12107
intro 12108
gen 12109
mp 11336 2456 12110
intro 12111
dne 12112
intro 12113
mp 11339 11501 12114
intro 12115
intro 12116
mp 10824 2456 7591
intro 12118
dne 12119
mp 805 12117 12120
intro 12121
intro 11358
intro 12123
mp 10824 2456 12124
intro 12125
dne 12126
mp 10823 12122 12127
intro 12128
mp 10825 2456 2456
intro 12130
intro 12131
mp 10827 2456 12132
intro 12133
dne 12134
mp 10825 12129 12135
intro 12136
mp 10818 2456 2456
intro 12138
intro 12139
mp 10827 2456 12140
intro 12141
dne 12142
mp 10818 12137 12143
intro 12144
mp 10828 12145 2456
mp 11342 2456 12146
intro 12147
gen 12148
mp 10830 2456 12149
intro 12150
dne 12151
mp 11326 2456 12152
intro 12153
gen 12154
mp 10833 11310 12155
intro 12156
dne 12157
intro 12158
gen 12159
intro 12160
gen 12161
mp 10568 10804 12162
intro 12163
gen 12164
gen 12165
gen 12166
gen 12167
gen 12168
mp 1731 10537 12169
intro 12170
mp 1551 2456 2456
intro 12172
intro 12173
mp 1553 2456 12174
intro 12175
dne 12176
mp 1504 12177 2456
imp 5013 11876
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 5003 12183
imp 12184 89
imp 11856 12185
mp 12184 2456 2456
intro 12187
intro 12188
mp 12186 2456 12189
intro 12190
dne 12191
mp 5003 12192 2456
= 127 17
imp 5645 1174
imp 5658 11660
imp 5660 11662
imp 12197 89
imp 12196 12198
imp 12199 89
imp 5647 12200
imp 12201 89
imp 12195 12202
imp 12203 89
= 1523 127
imp 12205 89
all 12206
imp 12207 89
imp 12208 1502
imp 12208 89
* 614 5
+ 495 12211
+ 312 7323
= 12212 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 12223 11632
imp 12223 89
imp 12225 11634
imp 12226 89
imp 12224 12227
imp 12228 89
imp 12210 12229
imp 12230 89
imp 12209 12231
imp 12232 89
= 1523 17
imp 12234 89
all 12235
imp 12236 89
imp 12237 206
imp 12237 89
+ 142 7323
= 12212 12240
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 256
imp 12250 89
imp 12252 1469
imp 12253 89
imp 12251 12254
imp 12255 89
imp 12239 12256
imp 12257 89
imp 12238 12258
imp 12259 89
= 142 1
imp 12260 12261
imp 12233 12262
imp 5612 12263
+ 312 12211
= 12265 12240
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
= 5022 142
imp 12273 89
all 12274
imp 12275 89
imp 12276 477
imp 12276 89
* 697 5
+ 495 12279
* 697 1
+ 675 12281
= 12280 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 1438
imp 12292 89
imp 12294 1441
imp 12295 89
imp 12293 12296
imp 12297 89
imp 12278 12298
imp 12299 89
imp 12277 12300
imp 12301 89
= 5022 127
imp 12303 89
all 12304
imp 12305 89
imp 12306 206
imp 12306 89
+ 312 12281
= 12280 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 256
imp 12319 89
imp 12321 1469
imp 12322 89
imp 12320 12323
imp 12324 89
imp 12308 12325
imp 12326 89
imp 12307 12327
imp 12328 89
imp 12329 119
imp 12302 12330
imp 12272 12331
all 12332
+ 675 12279
+ 142 12281
= 12334 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
= 7323 312
imp 12343 89
all 12344
imp 12345 89
imp 12346 477
imp 12346 89
* 481 5
+ 495 12349
* 481 1
+ 692 12351
= 12350 12352
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 1438
imp 12362 89
imp 12364 1441
imp 12365 89
imp 12363 12366
imp 12367 89
imp 12348 12368
imp 12369 89
imp 12347 12370
imp 12371 89
= 7323 127
imp 12373 89
all 12374
imp 12375 89
imp 12376 206
imp 12376 89
+ 312 12351
= 12350 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 256
imp 12389 89
imp 12391 1469
imp 12392 89
imp 12390 12393
imp 12394 89
imp 12378 12395
imp 12396 89
imp 12377 12397
imp 12398 89
imp 12399 119
imp 12372 12400
imp 12342 12401
all 12402
all 12403
+ 312 12349
+ 142 12351
= 12405 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
= 12281 142
imp 12414 89
all 12415
imp 12416 89
imp 12417 477
imp 12417 89
* 479 5
+ 495 12420
* 479 1
+ 675 12422
= 12421 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 1438
imp 12433 89
imp 12435 1441
imp 12436 89
imp 12434 12437
imp 12438 89
imp 12419 12439
imp 12440 89
imp 12418 12441
imp 12442 89
= 12281 127
imp 12444 89
all 12445
imp 12446 89
imp 12447 206
imp 12447 89
+ 312 12422
= 12421 12450
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12460 256
imp 12460 89
imp 12462 1469
imp 12463 89
imp 12461 12464
imp 12465 89
imp 12449 12466
imp 12467 89
imp 12448 12468
imp 12469 89
imp 12470 119
imp 12443 12471
imp 12413 12472
all 12473
all 12474
all 12475
spec 1484 675 2456
spec 12476 5 12477
spec 12404 1 12478
spec 12333 127 12479
spec 12264 17 12480
+ 675 127
+ 12482 1521
= 12483 5006
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
+ 1486 5020
+ 1488 5022
= 12491 12492
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 5612
+ 17 312
+ 12501 12211
+ 1488 7323
= 12502 12503
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
+ 127 7323
= 12265 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12510 12518
all 12519
+ 1486 12279
+ 1488 12281
= 12521 12522
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
+ 142 12279
+ 127 12281
= 12530 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12529 12538
all 12539
all 12540
spec 1500 675 2456
spec 12541 5 12542
spec 12520 1 12543
spec 12500 142 12544
+ 692 1523
= 12483 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
+ 692 142
+ 12554 5020
+ 460 5022
= 12555 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
+ 460 5020
+ 17 5022
= 12564 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
= 12555 12565
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12572 12579
imp 12563 12580
+ 460 312
+ 12582 12211
= 12583 12511
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
+ 127 12211
+ 17 7323
= 12591 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
= 12583 12592
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12599 12606
imp 12590 12607
all 12608
+ 127 12279
+ 17 12281
= 12610 12611
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
= 12530 12611
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12618 12625
imp 12538 12626
all 12627
all 12628
spec 1021 675 2456
spec 12629 6215 12630
spec 12609 312 12631
spec 12581 143 12632
+ 12482 1523
= 5004 12634
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
+ 17 5020
= 12642 12556
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12572 12649
+ 17 12211
= 12651 12511
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12599 12658
all 12659
spec 1042 675 2456
spec 12660 312 12661
spec 12650 6215 12662
mp 12641 12663 2456
mp 12553 12633 12664
mp 5013 12665 2456
mp 12490 12545 12666
mp 5249 12481 12667
mp 12204 12668 2456
mp 11875 12669 2456
intro 12670
mp 11875 2456 2456
intro 12672
intro 12673
mp 12179 2456 12674
intro 12675
dne 12676
mp 11875 12671 12677
intro 12678
mp 5013 2456 2456
intro 12680
intro 12681
mp 12179 2456 12682
intro 12683
dne 12684
mp 5013 12679 12685
intro 12686
mp 12180 12687 2456
mp 12194 2456 12688
intro 12689
gen 12690
mp 12182 12193 12691
intro 12692
dne 12693
intro 12694
mp 1544 2456 2456
intro 12696
intro 12697
mp 1546 2456 12698
intro 12699
dne 12700
mp 1544 12695 12701
intro 12702
mp 1514 2456 2456
intro 12704
intro 12705
mp 1546 2456 12706
intro 12707
dne 12708
mp 1514 12703 12709
intro 12710
mp 1547 12711 2456
mp 37 2456 12712
intro 12713
gen 12714
mp 1549 12178 12715
intro 12716
dne 12717
mp 119 2456 12718
intro 12719
mp 1555 2456 2456
intro 12721
intro 12722
mp 1574 2456 12723
intro 12724
dne 12725
mp 1502 12726 2456
subst 258 1 0 12727 5527
mp 1503 2456 2456
intro 12729
intro 12730
mp 1553 2456 12731
intro 12732
dne 12733
mp 1502 12734 2456
subst 1137 0 1 12728 12735
mp 119 2456 12736
intro 12737
mp 1504 12720 12738
intro 12739
dne 12740
intro 12741
intro 12742
gen 12743
gen 12744
gen 12745
gen 12746
gen 12747
mp 1582 12171 12748
intro 12749
= 6180 1410
imp 12751 89
all 12752
imp 12753 89
spec 5562 5 2456
spec 12752 1 2456
= 6179 6183
+ 1 6180
+ 1 4730
= 12758 12759
= 6180 4730
imp 12760 12761
* 692 127
+ 675 12763
+ 1 12764
= 12765 13
= 12764 5
imp 12766 12767
all 12768
spec 46 991 2456
spec 12769 993 12770
spec 12762 17 12771
= 1 6184
subst 12773 6183 6187 6244 6242
subst 6190 6187 6183 12774 6232
subst 6178 1489 6183 12775 2456
= 1 6171
subst 12777 1487 6252 6300 6298
subst 6182 6252 1487 12778 6277
subst 6182 1487 6183 12776 12779
mp 12757 12772 12780
mp 994 12756 12781
intro 12782
mp 12754 12755 12783
intro 12784
mp 5564 2456 12785
intro 12786
gen 12787
mp 1492 2456 12788
intro 12789
dne 12790
mp 1417 2456 12791
intro 12792
gen 12793
mp 1495 2456 12794
intro 12795
dne 12796
intro 12797
gen 12798
gen 12799
gen 12800
gen 12801
mp 1501 12750 12802
intro 12803
mp 1474 2456 2456
intro 12805
intro 12806
mp 1476 2456 12807
intro 12808
dne 12809
mp 1455 12810 2456
mp 1470 2456 2456
intro 12812
intro 12813
mp 1472 12811 12814
intro 12815
dne 12816
mp 1468 12817 2456
subst 258 1 246 12818 5527
mp 1446 2456 2456
intro 12820
intro 12821
mp 1448 2456 12822
intro 12823
dne 12824
mp 1423 12825 2456
mp 1442 2456 2456
intro 12827
intro 12828
mp 1444 12826 12829
intro 12830
dne 12831
mp 1440 12832 2456
subst 1137 246 1 12819 12833
intro 12834
imp 1437 1466
imp 1466 1437
imp 12837 89
imp 12836 12838
= 1522 12546
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 1534
imp 1534 12849
imp 12851 89
imp 12850 12852
imp 12853 89
imp 5086 12854
imp 5658 5033
imp 5033 5658
imp 12857 89
imp 12856 12858
imp 12859 89
imp 5249 12860
all 12861
spec 1405 142 2456
spec 12862 127 12863
spec 12855 17 12864
mp 1417 12865 2456
mp 12837 2456 2456
intro 12867
intro 12868
mp 12839 12866 12869
intro 12870
dne 12871
mp 1466 12872 2456
mp 1437 2456 12873
intro 12874
mp 1468 12835 12875
mp 119 2456 12876
intro 12877
mp 1467 2456 2456
intro 12879
intro 12880
mp 1472 12811 12881
intro 12882
dne 12883
mp 1466 12884 2456
subst 258 1 51 12885 5527
mp 1439 2456 2456
intro 12887
intro 12888
mp 1444 12826 12889
intro 12890
dne 12891
mp 1437 12892 2456
subst 1137 51 1 12886 12893
intro 12894
mp 12836 2456 2456
intro 12896
intro 12897
mp 12839 12866 12898
intro 12899
dne 12900
mp 1437 12901 2456
mp 1466 12895 12902
mp 119 2456 12903
intro 12904
mp 1440 12878 12905
intro 12906
dne 12907
intro 12908
imp 1421 1453
imp 1453 1421
imp 12911 89
imp 12910 12912
= 1409 312
imp 12914 89
all 12915
imp 12916 89
imp 12917 1518
imp 1518 12917
imp 12919 89
imp 12918 12920
imp 12921 89
imp 5086 12922
imp 5645 5017
imp 5017 5645
imp 12925 89
imp 12924 12926
imp 12927 89
imp 5249 12928
all 12929
spec 1374 142 2456
spec 12930 127 12931
spec 12923 17 12932
mp 1417 12933 2456
mp 12911 2456 2456
intro 12935
intro 12936
mp 12913 12934 12937
intro 12938
dne 12939
mp 1453 12940 2456
mp 1421 2456 12941
intro 12942
mp 1455 12909 12943
mp 119 2456 12944
intro 12945
mp 1454 2456 2456
intro 12947
intro 12948
mp 1476 2456 12949
intro 12950
dne 12951
mp 1453 12952 2456
subst 258 1 0 12953 5527
mp 1422 2456 2456
intro 12955
intro 12956
mp 1448 2456 12957
intro 12958
dne 12959
mp 1421 12960 2456
subst 1137 0 1 12954 12961
intro 12962
mp 12910 2456 2456
intro 12964
intro 12965
mp 12913 12934 12966
intro 12967
dne 12968
mp 1421 12969 2456
mp 1453 12963 12970
mp 119 2456 12971
intro 12972
mp 1423 12946 12973
intro 12974
dne 12975
intro 12976
intro 12977
intro 12978
gen 12979
gen 12980
gen 12981
gen 12982
gen 12983
mp 1485 12804 12984
intro 12985
= 3911 1410
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
spec 12994 1 2456
+ 9045 1407
= 12998 5224
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
= 12998 5891
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 5905 13012
imp 13005 13013
+ 9094 1424
= 13015 2238
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
= 13015 5079
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 5922 13029
imp 13022 13030
all 13031
spec 5944 8808 5945
spec 13032 17 13033
spec 13014 5 13034
mp 1384 13035 2456
mp 1000 13036 2456
mp 1394 12997 13037
intro 13038
mp 12996 2456 13039
intro 13040
gen 13041
mp 1386 2456 13042
intro 13043
dne 13044
intro 13045
mp 1398 2456 13046
= 3911 5224
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
spec 13055 1 2456
= 1001 1377
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
= 12998 1410
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
= 4730 5891
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 13012
imp 13072 13080
spec 13032 5 13033
spec 13081 17 13082
mp 1394 13083 2456
spec 6118 5 6129
mp 1000 13085 2456
mp 13065 13084 13086
mp 1384 13058 13087
intro 13088
mp 13057 2456 13089
intro 13090
gen 13091
mp 1396 2456 13092
intro 13093
dne 13094
intro 13095
mp 1399 13047 13096
intro 13097
intro 13098
gen 13099
gen 13100
gen 13101
mp 1406 12986 13102
intro 13103
= 1032 2458
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 5968 2180
spec 988 17 2456
spec 13112 1 13113
= 1023 2458
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 1016 1009
imp 13065 13122
= 5969 5891
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 13079
imp 4737 13131
all 13132
= 5988 5079
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 5922 13140
imp 5995 13141
all 13142
all 13143
spec 1021 17 2456
spec 13144 1 13145
spec 13133 5 13146
spec 13123 0 13147
imp 1016 2626
= 5950 3912
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13130 13156
all 13157
spec 1042 17 2456
spec 13158 5 13159
spec 13149 1 13160
mp 1031 13161 2456
mp 1039 13148 13162
imp 2180 5968
spec 1055 17 2456
spec 13164 5 13165
mp 959 13166 2456
mp 13121 13163 13167
mp 13111 13114 13168
intro 13169
mp 1367 2456 13170
spec 13112 5 13113
= 1408 3912
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13130 5905
imp 13179 13180
all 13181
spec 13144 5 13145
spec 13182 1 13183
spec 1018 0 13184
= 2619 993
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 1009 13192
spec 13158 1 13159
spec 13193 5 13194
mp 1039 13195 13162
mp 1031 13185 13196
spec 13164 1 13165
mp 967 13198 2456
mp 13111 13197 13199
mp 13121 13172 13200
intro 13201
mp 1368 13171 13202
intro 13203
intro 13204
gen 13205
gen 13206
gen 13207
mp 1375 13104 13208
intro 13209
imp 1313 967
imp 967 1313
imp 13212 89
imp 13211 13213
imp 933 1318
all 13215
imp 1060 256
imp 255 13217
all 13218
= 59 161
imp 13220 89
all 13221
imp 13222 89
imp 13223 255
imp 255 13223
imp 13225 89
imp 13224 13226
imp 13227 89
imp 13219 13228
all 13229
spec 1344 5 2456
spec 13230 1 13231
spec 1342 17 13232
mp 2223 2456 2456
intro 13234
intro 13235
mp 2225 2456 13236
intro 13237
dne 13238
spec 2222 1 13239
mp 933 13240 2456
mp 257 13241 2456
subst 933 1 127 13242 2456
mp 1047 2456 13243
intro 13244
dne 13245
intro 13246
intro 13247
gen 13248
mp 13216 13233 13249
mp 13211 2456 2456
intro 13251
intro 13252
mp 13214 13250 13253
intro 13254
dne 13255
mp 1313 13256 2456
intro 13257
intro 13258
mp 1358 2456 13259
= 498 69
imp 13261 89
all 13262
imp 13263 89
imp 6847 13264
imp 6891 6922
all 13266
spec 1316 17 2456
spec 13267 1 13268
spec 13265 5 13269
mp 1356 2456 2456
mp 967 13270 13271
subst 2180 64 59 9005 13272
mp 1313 2456 13273
intro 13274
= 498 163
imp 13276 89
all 13277
imp 13278 89
imp 1047 13279
spec 13267 5 13268
spec 13280 1 13281
mp 959 13282 2456
mp 1313 2456 13283
intro 13284
mp 1356 13275 13285
intro 13286
dne 13287
intro 13288
mp 1359 13260 13289
intro 13290
intro 13291
gen 13292
gen 13293
gen 13294
mp 1366 13210 13295
intro 13296
imp 1279 255
imp 255 1279
imp 13299 89
imp 13298 13300
= 59 5063
imp 13302 89
all 13303
imp 13304 89
imp 13305 929
imp 929 13305
imp 13307 89
imp 13306 13308
imp 13309 89
imp 13219 13310
imp 13223 933
imp 933 13223
imp 13313 89
imp 13312 13314
imp 13315 89
imp 1320 13316
all 13317
spec 1332 5 2456
spec 13318 17 13319
spec 13311 1 13320
mp 1336 13321 2456
mp 13298 2456 2456
intro 13323
intro 13324
mp 13301 13322 13325
intro 13326
dne 13327
subst 282 69 5076 5379 2456
mp 1279 13328 13329
intro 13330
mp 1337 2456 13331
= 1 1089
refl 69
law 13334
subst 13333 69 5076 5379 13335
= 70 163
imp 13337 89
all 13338
imp 13339 89
imp 8924 13340
spec 1316 1 2456
spec 1315 5 13342
spec 13341 17 13343
mp 255 13344 2456
subst 282 5076 69 13336 13345
intro 13346
mp 1338 13332 13347
intro 13348
intro 13349
gen 13350
gen 13351
gen 13352
mp 1345 13297 13353
intro 13354
* 17 51
spec 53 17 2456
= 59 163
imp 13358 89
all 13359
imp 13360 89
imp 929 300
imp 255 13362
all 13363
imp 13364 89
imp 1297 13365
imp 13366 89
imp 13367 89
imp 97 13368
imp 13369 89
= 55 127
imp 13371 89
all 13372
imp 13373 89
imp 933 300
imp 929 13375
all 13376
imp 13377 89
imp 13374 13378
imp 13379 89
imp 13380 89
imp 1297 13381
imp 13382 89
= 59 1121
imp 13384 89
all 13385
imp 13386 89
* 142 51
= 59 13388
imp 13389 89
all 13390
imp 13391 89
imp 13387 13392
imp 13223 13393
imp 13383 13394
= 55 142
imp 13396 89
all 13397
imp 13398 89
imp 1060 300
imp 933 13400
all 13401
imp 13402 89
imp 13399 13403
imp 13404 89
imp 13405 89
imp 13374 13406
imp 13407 89
= 59 13356
imp 13409 89
all 13410
imp 13411 89
imp 1274 13412
imp 1279 13413
imp 13408 13414
all 13415
imp 1255 933
imp 1060 13417
all 13418
imp 13419 89
imp 1247 13420
imp 13421 89
imp 13422 89
imp 1251 13423
imp 13424 89
imp 1269 1279
imp 1274 13426
imp 13425 13427
all 13428
all 13429
spec 1286 1 2456
spec 1285 5 13431
spec 13430 51 13432
spec 13416 17 13433
spec 13395 1 13434
spec 1308 1 2456
spec 1307 5 13436
mp 1320 13437 2456
mp 13370 13435 13438
= 8999 70
spec 13359 17 2456
= 1 163
spec 5377 1 5378
refl 70
law 13444
subst 13442 70 8999 13443 13445
mp 13440 13441 13446
intro 13447
mp 13361 13439 13448
mp 1324 13449 2456
subst 282 13356 17 13357 13450
intro 13451
mp 1325 2456 13452
= 70 142
imp 13454 89
all 13455
imp 13456 89
= 70 496
imp 13458 89
all 13459
imp 13460 89
imp 13457 13461
spec 1315 17 13342
spec 13462 5 13463
mp 929 13464 2456
intro 13465
mp 1326 13453 13466
intro 13467
intro 13468
gen 13469
gen 13470
gen 13471
mp 1333 13355 13472
intro 13473
= 498 1089
imp 13475 89
all 13476
imp 13477 89
* 127 64
= 13479 69
spec 13476 64 2456
* 142 5076
= 13482 1
* 483 5
* 496 17
= 13485 8999
refl 13484
law 13487
subst 13486 483 17 2456 13488
= 1 13485
* 496 1
* 142 59
= 13491 13492
* 990 1
* 312 59
= 13494 13495
all 13496
spec 86 127 2456
spec 13497 1 13498
spec 13493 5 13499
subst 13490 13484 13479 13500 13488
subst 13483 13484 69 13489 13501
mp 13480 13481 13502
intro 13503
mp 13478 2456 13504
intro 13505
gen 13506
mp 958 2456 13507
intro 13508
dne 13509
intro 13510
gen 13511
gen 13512
gen 13513
mp 1317 13474 13514
intro 13515
spec 97 5 2456
mp 1297 2456 13517
spec 97 1 2456
mp 97 2456 13519
spec 1289 1 2456
spec 1288 51 13521
spec 13215 1 2456
mp 929 13523 2456
mp 255 13524 2456
mp 256 13522 13525
intro 13526
intro 13527
gen 13528
mp 1300 13520 13529
intro 13530
mp 1303 13518 13531
intro 13532
intro 13533
gen 13534
gen 13535
mp 1309 13516 13536
intro 13537
spec 92 5 2456
subst 967 5 1 2456 13539
intro 13540
gen 13541
gen 13542
mp 1290 13538 13543
intro 13544
* 127 675
= 59 13546
imp 13547 89
all 13548
imp 13549 89
* 127 312
= 59 13551
imp 13552 89
all 13553
imp 13554 89
* 142 692
= 59 13556
imp 13557 89
all 13558
imp 13559 89
* 142 675
= 59 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 255
imp 13560 13566
all 13567
imp 13568 89
imp 13555 13569
imp 13570 89
imp 13571 89
imp 13550 13572
imp 13573 89
imp 13574 89
all 13575
* 312 460
= 59 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 934
all 13582
imp 13583 89
imp 255 13584
imp 13585 89
imp 13586 89
imp 13560 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
* 5 142
spec 1222 13593 2456
spec 13592 9853 13594
= 70 5063
imp 13596 89
all 13597
imp 13598 89
= 483 13551
imp 13600 89
all 13601
imp 13602 89
= 483 13546
imp 13604 89
all 13605
imp 13606 89
mp 13571 2456 2456
intro 13608
intro 13609
mp 13573 2456 13610
intro 13611
dne 13612
mp 13568 2456 2456
intro 13614
intro 13615
mp 13570 13613 13616
intro 13617
dne 13618
spec 13567 17 13619
= 1265 1265
spec 13605 312 2456
refl 1265
law 13623
mp 13621 13622 13624
intro 13625
mp 13607 13620 13626
= 1270 1270
spec 13601 142 2456
refl 1270
law 13630
mp 13628 13629 13631
intro 13632
mp 13603 13627 13633
= 483 4943
imp 13635 89
all 13636
imp 13637 89
= 70 4943
imp 13639 89
all 13640
imp 13641 89
imp 967 2180
imp 1047 13643
imp 282 1705
imp 6891 13645
all 13646
spec 1227 17 2456
spec 13647 5 13648
spec 13644 5063 13649
= 483 13561
imp 13651 89
all 13652
imp 13653 89
= 483 13556
imp 13655 89
all 13656
imp 13657 89
* 312 692
= 59 13659
imp 13660 89
all 13661
imp 13662 89
imp 13663 929
imp 13581 13664
= 70 13561
imp 13666 89
all 13667
imp 13668 89
all 13665
imp 13670 89
imp 13669 13671
= 70 13556
imp 13673 89
all 13674
imp 13675 89
imp 13672 89
imp 13677 89
imp 13676 13678
mp 13677 2456 2456
intro 13680
intro 13681
mp 13679 2456 13682
intro 13683
dne 13684
mp 13670 2456 2456
intro 13686
intro 13687
mp 13672 13685 13688
intro 13689
dne 13690
spec 13665 17 13691
mp 13658 13692 2456
mp 13654 13693 2456
mp 959 13650 13694
* 312 675
= 59 13696
imp 13697 89
all 13698
imp 13699 89
* 9139 1
= 13701 990
imp 13702 89
all 13703
imp 13704 89
imp 282 13705
* 6170 1
= 13707 1407
imp 13708 89
all 13709
imp 13710 89
imp 282 13711
all 13712
spec 1236 127 2456
spec 13713 1 13714
spec 13706 142 13715
imp 6935 1255
imp 6966 13717
= 992 675
imp 13719 89
all 13720
imp 13721 89
all 13718
imp 13723 89
imp 13722 13724
= 992 692
imp 13726 89
all 13727
imp 13728 89
imp 13725 89
imp 13730 89
imp 13729 13731
mp 13730 2456 2456
intro 13733
intro 13734
mp 13732 2456 13735
intro 13736
dne 13737
mp 13723 2456 2456
intro 13739
intro 13740
mp 13725 13738 13741
intro 13742
dne 13743
spec 13718 1 13744
= 13491 13556
imp 13746 89
all 13747
imp 13748 89
imp 13705 282
imp 1504 13750
imp 13711 282
imp 5003 13752
all 13753
spec 1242 127 2456
spec 13754 1 13755
spec 13751 675 13756
mp 2228 13757 2456
= 1 496
refl 483
law 13760
subst 13759 483 5 2456 13761
mp 13676 2456 2456
intro 13763
intro 13764
mp 13679 2456 13765
intro 13766
dne 13767
subst 13581 5 483 13762 13768
mp 13749 13758 13769
mp 6935 13745 13770
= 13491 13561
imp 13772 89
all 13773
imp 13774 89
spec 13751 312 13756
mp 2228 13776 2456
mp 13669 2456 2456
intro 13778
intro 13779
mp 13672 13685 13780
intro 13781
dne 13782
subst 13663 5 483 13762 13783
mp 13775 13777 13784
mp 1255 13771 13785
mp 1060 13716 13786
subst 13700 483 5 2456 13787
mp 13642 13695 13788
mp 13638 2456 13789
intro 13790
gen 13791
mp 966 13634 13792
intro 13793
dne 13794
mp 13599 2456 13795
intro 13796
gen 13797
mp 13576 13595 13798
intro 13799
dne 13800
mp 1279 2456 13801
intro 13802
= 1 1275
= 5089 0
spec 49 17 2456
subst 13805 0 5 9474 13806
refl 5076
law 13808
subst 13804 5076 0 13807 13809
spec 102 1 2456
subst 282 0 5076 13810 13811
mp 1279 2456 13812
intro 13813
mp 1860 13803 13814
intro 13815
dne 13816
intro 13817
intro 13818
intro 13819
gen 13820
gen 13821
gen 13822
gen 13823
gen 13824
mp 1287 13545 13825
intro 13826
spec 957 1 2456
= 142 208
imp 13829 89
all 13830
spec 213 127 2456
mp 2228 13832 2456
= 163 17
* 163 208
= 13835 235
* 161 208
* 127 208
= 13837 13838
= 161 127
imp 13839 13840
* 9786 208
= 13842 236
= 9786 5
imp 13843 13844
all 13845
spec 244 163 2456
spec 13846 17 13847
spec 13841 1 13848
* 161 1
= 13850 483
* 161 312
= 13852 1
* 1121 5
* 312 142
* 13855 17
= 13856 1
= 992 6186
spec 66 142 2456
spec 13858 17 13859
subst 13857 161 1270 13860 2456
* 5 5063
= 1 13856
* 5063 5
* 4943 17
= 13865 1
* 127 13593
* 142 1265
= 13868 1
* 9853 142
* 1270 1
* 17 498
= 13871 13872
* 163 1
* 127 59
= 13874 13875
all 13876
spec 86 5 2456
spec 13877 127 13878
spec 13873 142 13879
* 163 142
= 13852 6186
refl 13881
law 13883
subst 13882 163 9853 9867 13884
= 1 13852
* 142 70
= 13850 13887
spec 13497 5 13498
spec 13888 142 13889
subst 13886 13881 13867 13890 13884
subst 13869 13881 13870 13885 13891
subst 13869 13870 13862 13880 13892
* 127 496
* 142 9139
= 13895 498
spec 13858 5 13859
refl 13894
law 13898
subst 13896 496 13593 13897 13899
* 4943 1
* 142 992
= 13901 13902
spec 13497 142 13498
spec 13903 5 13904
subst 13866 13894 13867 13900 13905
subst 13866 13867 13862 13893 13906
= 13856 8999
spec 13858 127 13859
refl 13854
law 13910
subst 13908 1121 5063 13909 13911
subst 13857 13864 13862 13907 13912
subst 13863 13854 13862 13913 13911
subst 13853 13870 13862 13880 13885
subst 13853 13862 13854 13914 13915
subst 13853 13854 1270 13861 13916
subst 13851 142 208 2456 13917
mp 13836 13849 13918
mp 13834 2456 13919
intro 13920
gen 13921
mp 13831 13833 13922
intro 13923
dne 13924
mp 279 13828 13925
intro 13926
mp 959 2456 13927
intro 13928
gen 13929
mp 1232 2456 13930
intro 13931
dne 13932
intro 13933
intro 13934
gen 13935
gen 13936
gen 13937
mp 1243 13827 13938
intro 13939
* 1121 1
= 13941 161
imp 13942 89
all 13943
imp 13944 89
spec 13943 1 2456
= 13854 1
* 127 70
* 142 163
= 13949 498
refl 13948
law 13951
subst 13950 70 5 2456 13952
* 1 1275
= 1 13949
= 13949 1
* 127 8999
* 142 9853
= 13958 1
* 1 1089
* 5 1121
= 13961 59
spec 9865 17 9866
refl 13960
law 13964
subst 13962 1089 1275 13963 13965
* 5089 17
* 13593 1
* 5 498
= 13968 13969
spec 86 1 2456
spec 85 127 13971
spec 13970 17 13972
* 483 17
* 496 127
= 13975 5089
spec 9865 1 9866
refl 13974
law 13978
subst 13976 483 5089 13977 13979
= 1 13975
spec 13493 17 13499
subst 13981 13974 13957 13982 13979
subst 13959 13974 13967 13980 13983
subst 13959 13967 13960 13973 13984
subst 13959 13960 13954 13966 13985
subst 13950 70 8999 13443 13952
subst 13956 13957 13954 13986 13987
subst 13955 13948 13954 13988 13952
* 1275 1
= 13864 1
* 17 5089
= 13867 1
* 8999 127
* 9853 1
* 5 483
= 13995 13996
spec 85 17 13971
spec 13997 127 13998
* 70 127
= 13881 9864
refl 14000
law 14002
subst 14001 70 8999 13443 14003
= 1 13881
all 13493
spec 86 17 2456
spec 14006 1 14007
spec 13876 127 14008
subst 14005 14000 13992 14009 14003
subst 13993 14000 13994 14004 14010
subst 13993 13994 13954 13999 14011
* 17 483
= 13894 483
refl 14013
law 14015
subst 14014 483 5089 13977 14016
* 5063 1
* 127 498
= 14018 14019
spec 14006 127 14007
spec 14020 1 14021
subst 13991 14013 13992 14017 14022
subst 13991 13992 13954 14012 14023
= 13854 64
refl 1229
law 14026
subst 14025 1089 1275 13963 14027
subst 13947 13990 13954 14024 14028
subst 13947 13954 13948 13989 14029
subst 13947 13948 163 13953 14030
mp 1230 13946 14031
intro 14032
mp 13945 2456 14033
intro 14034
gen 14035
mp 281 2456 14036
intro 14037
dne 14038
intro 14039
gen 14040
gen 14041
gen 14042
mp 1237 13940 14043
intro 14044
= 13492 17
spec 1451 59 2456
* 312 69
= 14048 1
* 9139 5
= 14050 1
= 14050 64
refl 13491
law 14053
subst 14052 496 127 2456 14054
subst 14051 483 17 2456 14055
= 1 14050
* 312 70
= 13701 14058
* 1407 1
* 675 59
= 14060 14061
all 14062
spec 86 142 2456
spec 14063 5 14064
spec 14059 1 14065
subst 14057 13491 13492 14066 14054
subst 14049 13491 17 14056 14067
mp 14046 14047 14068
intro 14069
mp 1453 2456 14070
intro 14071
gen 14072
mp 958 2456 14073
intro 14074
dne 14075
mp 6847 2456 14076
intro 14077
gen 14078
mp 958 2456 14079
intro 14080
dne 14081
intro 14082
intro 14083
gen 14084
gen 14085
gen 14086
mp 1228 14045 14087
intro 14088
imp 1060 934
all 14090
imp 14091 89
imp 255 14092
imp 14093 89
imp 14094 89
imp 933 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 9230 14100
= 25 142
imp 14102 89
all 14103
imp 14104 89
imp 14105 1217
all 14106
spec 1220 5 2456
spec 14107 5 14108
spec 14101 1 14109
mp 9113 14110 9168
gen 14111
gen 14112
mp 1223 14089 14113
intro 14114
= 25 333
imp 14116 89
all 14117
imp 14118 89
imp 14119 1217
all 14120
all 14121
imp 1220 14122
all 14123
= 25 0
imp 14125 89
all 14126
imp 14127 89
imp 14128 1217
all 14129
all 14130
ind 1220
imp 929 830
all 14133
imp 14134 89
imp 92 14135
imp 14136 89
imp 14137 89
imp 255 14138
imp 14139 89
spec 1215 1 2456
imp 9028 89
all 14142
imp 14143 89
imp 929 929
imp 255 14145
all 14146
imp 14147 89
imp 14144 14148
imp 14149 89
imp 14150 89
imp 282 14151
imp 14152 89
spec 828 5 2456
mp 14128 14154 2456
subst 900 5 0 14155 4760
spec 838 1 2456
subst 14153 0 5 14156 14157
mp 14140 14141 14158
intro 14159
intro 14160
gen 14161
gen 14162
mp 14131 14132 14163
imp 492 258
= 883 17
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 862 14170
imp 14171 89
imp 882 14172
imp 14173 89
imp 14165 14174
imp 14175 89
imp 14176 89
all 14177
spec 921 1 2456
spec 920 5 14179
imp 1204 89
all 14181
imp 14182 89
imp 1077 89
all 14184
= 25 312
imp 14186 89
all 14187
imp 14188 89
imp 14189 1217
imp 7364 1217
all 14191
spec 14192 1 2456
spec 14190 17 14193
= 7 310
imp 14195 89
all 14196
imp 14197 89
spec 924 1 2456
spec 923 127 14199
= 128 310
imp 14201 89
all 14202
imp 14203 89
imp 9157 201
imp 1184 14205
spec 8096 17 8097
spec 14206 333 14207
mp 14173 2456 2456
intro 14209
intro 14210
mp 14175 2456 14211
intro 14212
dne 14213
mp 882 14214 4931
mp 862 2456 2456
intro 14216
intro 14217
mp 14171 14215 14218
intro 14219
dne 14220
mp 862 14208 14221
mp 14204 14222 2456
mp 14198 14200 14223
mp 9162 14194 14224
imp 1255 1061
all 14226
imp 14227 89
imp 933 14228
imp 14229 89
imp 14230 89
imp 1060 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
spec 14234 1 2456
= 17 127
imp 1502 14238
= 267 312
imp 14240 89
all 14241
imp 14242 89
+ 992 127
= 14244 142
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 1120 14249
imp 14250 89
imp 14243 14251
imp 14252 89
imp 14239 14253
imp 14254 89
imp 1255 255
imp 933 14256
all 14257
imp 14258 89
imp 1060 14259
imp 14260 89
imp 14261 89
imp 929 14262
imp 14263 89
imp 14264 14233
imp 14255 14265
= 5 142
imp 5001 14267
= 267 675
imp 14269 89
all 14270
imp 14271 89
+ 1409 17
= 14273 312
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 2423 14278
imp 14279 89
imp 14272 14280
imp 14281 89
imp 14268 14282
imp 14283 89
imp 6935 255
imp 929 14285
all 14286
imp 14287 89
imp 1255 14288
imp 14289 89
imp 14290 89
imp 255 14291
imp 14292 89
imp 6935 14256
all 14294
imp 14295 89
imp 1060 14296
imp 14297 89
imp 14298 89
imp 1255 14299
imp 14300 89
imp 14293 14301
imp 14284 14302
all 14303
imp 11750 1175
= 267 692
imp 14306 89
all 14307
imp 14308 89
+ 1426 17
= 14310 127
imp 14311 89
all 14312
imp 14313 89
imp 14314 89
imp 2747 14315
imp 14316 89
imp 14309 14317
imp 14318 89
imp 14305 14319
imp 14320 89
imp 6966 255
imp 929 14322
all 14323
imp 14324 89
imp 6935 14325
imp 14326 89
imp 14327 89
imp 255 14328
imp 14329 89
imp 6966 943
all 14331
imp 14332 89
imp 929 14333
imp 14334 89
imp 14335 89
imp 6935 14336
imp 14337 89
imp 14330 14338
imp 14321 14339
all 14340
all 14341
spec 1209 127 2456
spec 14342 17 14343
spec 14304 5 14344
spec 14266 1 14345
mp 1196 14346 2456
mp 1077 14347 2456
mp 1204 14237 14348
intro 14349
mp 14236 2456 14350
intro 14351
gen 14352
mp 14185 14225 14353
intro 14354
dne 14355
mp 14183 2456 14356
intro 14357
gen 14358
mp 14178 14180 14359
intro 14360
dne 14361
mp 1217 2456 14362
intro 14363
subst 14153 0 5 9474 14157
mp 14140 14141 14365
intro 14366
mp 1217 2456 14367
intro 14368
mp 1860 14364 14369
intro 14370
dne 14371
intro 14372
gen 14373
gen 14374
intro 14375
gen 14376
mp 14124 14164 14377
mp 1221 14115 14378
intro 14379
imp 1060 14256
all 14381
imp 14382 89
imp 1060 14383
imp 14384 89
imp 14385 89
imp 933 14386
imp 14387 89
imp 14388 14233
imp 1255 934
all 14390
imp 14391 89
imp 255 14392
imp 14393 89
imp 14394 89
imp 1060 14395
imp 14396 89
imp 929 14256
all 14398
imp 14399 89
imp 1060 14400
imp 14401 89
imp 14402 89
imp 255 14403
imp 14404 89
imp 14397 14405
all 14406
spec 954 17 2456
spec 14407 127 14408
spec 14389 1 14409
= 4730 5224
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14264 14388
imp 14417 14418
= 4712 2238
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 1060 14285
all 14427
imp 14428 89
imp 1255 14429
imp 14430 89
imp 14431 89
imp 933 14432
imp 14433 89
imp 14434 14293
imp 14426 14435
all 14436
imp 933 14322
all 14438
imp 14439 89
imp 6935 14440
imp 14441 89
imp 14442 89
imp 929 14443
imp 14444 89
imp 14445 14330
imp 5933 14446
all 14447
all 14448
spec 1082 127 2456
spec 14449 5 14450
spec 14437 17 14451
spec 14419 1 14452
imp 1502 877
+ 992 5
= 14455 142
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 1130 14460
imp 14461 89
imp 14243 14462
imp 14463 89
imp 14454 14464
imp 14465 89
imp 14466 6117
imp 477 2220
= 906 312
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 306 14473
imp 14474 89
imp 905 14475
imp 14476 89
imp 14468 14477
imp 14478 89
+ 675 483
= 978 14480
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14479 14487
all 14488
spec 1172 17 2456
spec 14489 127 14490
spec 14467 5 14491
mp 1196 14492 2456
mp 13065 14453 14493
mp 1077 14494 2456
mp 1069 14410 14495
intro 14496
intro 14497
gen 14498
gen 14499
gen 14500
gen 14501
mp 1210 14380 14502
intro 14503
+ 163 1
= 14505 142
imp 14506 89
imp 1088 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 882 14512
imp 14513 89
imp 3900 14514
imp 14515 89
imp 14516 89
all 14517
= 863 312
imp 14519 89
imp 862 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 905 14525
imp 14526 89
imp 1107 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
spec 1115 17 2456
spec 14532 5 14533
+ 312 498
= 1023 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
spec 14540 1 2456
+ 5 70
+ 127 5367
= 14544 14545
spec 1164 0 2456
= 978 1
+ 163 17
= 14549 1
+ 142 5359
= 1 14551
= 14551 1
= 14551 143
refl 14545
law 14555
subst 14554 5367 0 5393 14556
subst 14553 6043 127 10040 14557
subst 14552 14545 127 14558 14556
= 5 127
imp 492 14560
+ 483 17
= 14562 142
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 8920 14567
imp 14568 89
imp 882 14569
imp 14570 89
imp 14561 14571
imp 14572 89
= 162 312
imp 14574 89
imp 1130 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 1180 14580
imp 14581 89
imp 11784 14582
imp 14583 89
imp 1174 2220
+ 498 5
= 14586 312
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 1088 14591
imp 14592 89
imp 1180 14593
imp 14594 89
imp 14585 14595
imp 14596 89
imp 14597 14506
imp 14584 14598
= 9140 675
imp 14600 89
imp 2336 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14243 14606
imp 14607 89
imp 1503 14608
imp 14609 89
imp 1502 4705
= 14455 675
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 1130 14616
imp 14617 89
imp 14243 14618
imp 14619 89
imp 14611 14620
imp 14621 89
imp 14622 1132
imp 14610 14623
all 14624
= 1090 692
imp 14626 89
imp 1088 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 882 14632
imp 14633 89
imp 1084 14634
imp 14635 89
imp 492 6936
= 883 692
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 862 14642
imp 14643 89
imp 882 14644
imp 14645 89
imp 14637 14646
imp 14647 89
= 863 675
imp 14648 14649
imp 14636 14650
all 14651
all 14652
spec 1160 127 2456
spec 14653 17 14654
spec 14625 1 14655
spec 14599 5 14656
mp 14516 14657 2456
mp 14573 14658 2456
subst 14550 127 14545 14559 14659
+ 8999 5
= 1 14549
= 14549 42
refl 906
law 14664
subst 14663 70 8999 13443 14665
subst 14662 906 14661 14666 14665
+ 5 8999
spec 5174 8999 5175
= 978 25
refl 14544
law 14671
subst 14670 70 8999 13443 14672
subst 14548 14668 14661 14669 14673
subst 14548 14661 906 14667 14674
subst 14548 906 14545 14660 14675
mp 14546 14547 14676
intro 14677
mp 1166 14543 14678
intro 14679
mp 14542 2456 14680
intro 14681
gen 14682
mp 14518 14534 14683
intro 14684
dne 14685
intro 14686
gen 14687
gen 14688
gen 14689
mp 1173 14504 14690
intro 14691
imp 1174 492
= 9083 312
imp 14694 89
imp 1130 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 1180 14700
imp 14701 89
imp 14693 14702
imp 14703 89
imp 14597 1094
imp 14704 14705
imp 1180 14706
imp 14622 1135
imp 14610 14708
imp 14243 14709
all 14710
imp 14649 89
imp 862 14712
imp 14713 89
imp 14648 14714
imp 14636 14715
imp 882 14716
all 14717
all 14718
spec 1154 127 2456
spec 14719 17 14720
spec 14711 5 14721
spec 14707 1 14722
mp 882 14723 4931
mp 1101 14724 2456
mp 894 14725 2456
mp 864 2456 2456
intro 14727
intro 14728
mp 866 14726 14729
intro 14730
dne 14731
mp 864 2456 14732
intro 14733
mp 878 2456 2456
intro 14735
intro 14736
mp 893 2456 14737
intro 14738
dne 14739
mp 492 14740 2456
spec 3 1 2456
* 0 5
spec 49 5 2456
= 1089 8999
subst 14745 17 0 2456 13335
subst 9172 14743 0 14744 14746
subst 5404 69 0 14747 5406
subst 5399 2 1 14742 14748
subst 5399 1 127 14741 14749
mp 864 2456 14750
intro 14751
mp 1238 14734 14752
intro 14753
dne 14754
intro 14755
intro 14756
gen 14757
gen 14758
gen 14759
gen 14760
mp 1161 14692 14761
intro 14762
mp 1098 2456 2456
intro 14764
intro 14765
mp 1100 2456 14766
intro 14767
dne 14768
mp 882 14769 2456
= 5358 142
imp 14771 89
imp 1184 14772
imp 14773 89
= 1185 312
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 1184 14779
imp 14780 89
imp 1120 14776
imp 14782 89
+ 13855 1
= 14784 675
imp 14785 89
imp 2336 14786
imp 14787 89
imp 1175 89
imp 7449 14789
+ 1121 5
= 14791 312
imp 14792 89
imp 2313 14793
imp 14794 89
+ 13855 17
= 14796 675
imp 14797 89
imp 3826 14798
imp 14799 89
+ 990 1
= 14801 675
imp 14802 89
imp 2336 14803
imp 14804 89
= 142 5
imp 14806 1138
imp 14807 89
imp 14805 14808
imp 14800 14809
* 675 312
+ 14811 127
= 14812 692
imp 14813 89
imp 3813 14814
imp 14815 89
+ 1407 1
= 14817 692
imp 14818 89
imp 696 14819
imp 14820 89
= 312 5
imp 7449 89
imp 14822 14823
imp 14824 89
imp 14821 14825
imp 14816 14826
all 14827
= 443 460
imp 14829 89
all 14830
imp 14831 89
* 692 675
+ 14833 17
= 14834 460
imp 14835 89
imp 14832 14836
imp 14837 89
+ 1424 1
= 14839 460
imp 14840 89
imp 2786 14841
imp 14842 89
= 675 5
imp 14844 1138
imp 14845 89
imp 14843 14846
imp 14838 14847
all 14848
all 14849
= 443 467
imp 14851 89
all 14852
imp 14853 89
= 5273 467
imp 14855 89
imp 14854 14856
imp 14857 89
+ 1521 1
= 14859 467
imp 14860 89
imp 3477 14861
imp 14862 89
imp 14863 1140
imp 14858 14864
all 14865
all 14866
all 14867
= 1122 614
imp 14869 89
imp 1120 14870
imp 14871 89
= 1131 614
imp 14873 89
imp 1130 14874
imp 14875 89
imp 14876 1140
imp 14872 14877
all 14878
all 14879
all 14880
all 14881
spec 1147 312 2456
spec 14882 142 14883
spec 14868 127 14884
spec 14850 5 14885
spec 14828 1 14886
spec 14810 17 14887
mp 14795 14888 2456
mp 14783 14889 2456
mp 1175 2456 2456
intro 14891
intro 14892
mp 14790 14890 14893
intro 14894
dne 14895
subst 14788 5 17 14896 2456
intro 14897
mp 1120 2456 2456
mp 14775 14899 2456
intro 14900
mp 14783 14898 14901
mp 1126 2456 14902
intro 14903
gen 14904
mp 14777 2456 14905
intro 14906
dne 14907
intro 14908
mp 14778 2456 2456
intro 14910
intro 14911
mp 14780 2456 14912
intro 14913
dne 14914
mp 14778 14909 14915
intro 14916
mp 1184 2456 2456
intro 14918
intro 14919
mp 14780 2456 14920
intro 14921
dne 14922
mp 1184 14917 14923
intro 14924
imp 1174 14267
imp 1180 14781
imp 14927 89
imp 14926 14928
mp 14927 2456 2456
intro 14930
intro 14931
mp 14929 2456 14932
intro 14933
dne 14934
mp 1180 14935 2456
mp 14781 14925 14936
intro 14937
mp 1091 2456 2456
intro 14939
intro 14940
mp 1093 2456 14941
intro 14942
dne 14943
mp 1091 14938 14944
intro 14945
mp 1088 2456 2456
intro 14947
intro 14948
mp 1093 2456 14949
intro 14950
dne 14951
mp 1088 14946 14952
intro 14953
mp 1094 14954 2456
mp 14774 2456 14955
intro 14956
gen 14957
mp 1096 14770 14958
intro 14959
dne 14960
intro 14961
intro 14962
intro 14963
gen 14964
gen 14965
gen 14966
gen 14967
mp 1155 14763 14968
intro 14969
= 312 208
imp 14971 89
all 14972
spec 840 142 2456
= 267 333
imp 14975 89
all 14976
imp 14977 89
= 267 310
imp 14979 89
all 14980
imp 14981 89
imp 6534 271
imp 14982 14983
spec 6333 183 6334
spec 14984 142 14985
imp 112 845
spec 190 0 2456
spec 14987 17 14988
mp 4917 14989 4924
mp 14978 14986 14990
intro 14899
intro 14992
mp 1125 2456 14993
intro 14994
dne 14995
mp 1120 14991 14996
mp 14243 14974 14997
imp 1136 89
imp 11686 14999
imp 15000 89
= 311 6
imp 15002 89
all 15003
imp 15004 89
* 208 142
+ 15006 127
= 15007 675
imp 15008 89
imp 15005 15009
imp 15010 89
* 208 17
+ 15012 5
= 15013 675
imp 15014 89
imp 188 15015
imp 15016 89
= 128 312
imp 15018 89
all 15019
imp 15020 89
= 7105 5
imp 15022 89
all 15023
imp 15024 89
= 8 675
imp 15026 89
all 15027
imp 15028 89
imp 15029 8156
imp 15025 15030
spec 229 142 2456
spec 15031 17 15032
* 6 127
+ 15034 17
= 15035 692
+ 58 142
= 15037 692
imp 15038 9162
imp 15036 15039
imp 8935 15040
= 311 333
imp 15042 89
all 15043
imp 15044 89
* 183 5
+ 15046 127
= 15047 460
* 183 1
+ 15049 312
= 15050 460
imp 15051 219
imp 15048 15052
imp 15045 15053
all 15054
= 2663 310
imp 15056 89
all 15057
imp 15058 89
+ 9818 142
= 15060 467
= 339 467
imp 15062 219
imp 15061 15063
imp 15059 15064
all 15065
all 15066
= 319 614
= 322 614
imp 15069 219
imp 15068 15070
imp 317 15071
all 15072
all 15073
all 15074
= 319 697
= 322 697
imp 15077 219
imp 15076 15078
imp 317 15079
all 15080
all 15081
all 15082
all 15083
spec 331 675 2456
spec 15084 1 15085
spec 15075 5 15086
spec 15067 127 15087
spec 15055 17 15088
spec 15041 142 15089
mp 188 15090 2456
mp 15014 15091 2456
mp 15008 15092 2456
mp 9138 15033 15093
= 2663 183
imp 15095 89
all 15096
imp 15097 89
* 6 312
+ 15099 142
= 15100 692
+ 58 17
= 15102 692
imp 15103 15029
imp 15101 15104
imp 15098 15105
= 3457 333
imp 15107 89
all 15108
imp 15109 89
+ 15046 312
= 15111 460
+ 15049 127
= 15113 460
imp 15114 219
imp 15112 15115
imp 15110 15116
all 15117
= 10089 310
imp 15119 89
all 15120
imp 15121 89
+ 9818 675
= 15123 467
imp 15124 15063
imp 15122 15125
all 15126
all 15127
spec 15075 127 15086
spec 15128 5 15129
spec 15118 142 15130
spec 15106 17 15131
mp 15005 15132 2456
mp 15008 15133 2456
mp 15014 15134 2456
mp 15021 15094 15135
mp 11686 2456 15136
+ 15006 5
= 15007 15138
= 5115 42
imp 15140 11686
= 6266 13
imp 15142 14822
all 15143
spec 46 127 2456
spec 15144 5 15145
spec 15141 15006 15146
= 15100 1
= 692 1
= 15035 15102
subst 4705 142 17 15136 5094
refl 15013
law 15152
subst 15150 17 142 15151 15153
= 1 15035
subst 15155 15013 675 2456 15153
subst 15149 15013 15138 15154 15156
subst 15148 675 15138 15157 2456
mp 15139 15147 15158
mp 1136 15137 15159
intro 15160
intro 15161
mp 15014 2456 2456
intro 15163
intro 15164
mp 15016 2456 15165
intro 15166
dne 15167
mp 15014 15162 15168
intro 15169
mp 188 2456 2456
intro 15171
intro 15172
mp 15016 2456 15173
intro 15174
dne 15175
mp 188 15170 15176
intro 15177
+ 5089 17
= 15179 692
imp 15180 89
imp 6524 15181
imp 15182 89
subst 15183 312 208 2456 2456
mp 15017 15178 15184
intro 15185
mp 15008 2456 2456
intro 15187
intro 15188
mp 15010 2456 15189
intro 15190
dne 15191
mp 15008 15186 15192
intro 15193
mp 15005 2456 2456
intro 15195
intro 15196
mp 15010 2456 15197
intro 15198
dne 15199
mp 15005 15194 15200
intro 15201
+ 6186 142
= 15203 692
imp 15204 89
imp 8762 15205
imp 15206 89
subst 15207 312 208 2456 2456
mp 15011 15202 15208
mp 15001 2456 15209
intro 15210
gen 15211
mp 14973 14998 15212
intro 15213
dne 15214
intro 15215
intro 15216
gen 15217
gen 15218
gen 15219
gen 15220
gen 15221
gen 15222
mp 1148 14970 15223
intro 15224
= 863 142
imp 15226 89
imp 862 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 271 15235
spec 875 5 2456
spec 15236 1 15237
mp 206 2456 9019
intro 15239
mp 4919 8992 15240
mp 271 15238 15241
imp 14518 89
imp 1135 89
all 15244
imp 15245 89
imp 1180 15246
imp 15247 89
imp 2227 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
spec 15251 5 2456
imp 1094 14704
imp 1135 14610
all 15256
imp 14714 14636
all 15258
all 15259
spec 1105 127 2456
spec 15260 17 15261
spec 15257 5 15262
spec 15255 1 15263
mp 867 15264 2456
mp 1101 15254 15265
intro 15266
mp 15253 2456 15267
intro 15268
gen 15269
mp 869 2456 15270
intro 15271
dne 15272
mp 15243 2456 15273
intro 15274
gen 15275
mp 872 15242 15276
intro 15277
dne 15278
mp 1114 2456 15279
intro 15280
imp 206 5313
* 5 0
+ 15283 1
= 15284 17
imp 15285 89
imp 306 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 271 15291
imp 15292 89
imp 15282 15293
imp 15294 89
spec 1112 0 2456
mp 15282 2456 5338
mp 271 6328 2456
mp 4918 15298 6347
intro 15299
dne 15300
intro 15301
mp 15292 15297 15302
intro 15303
mp 15295 15296 15304
intro 15305
mp 1114 2456 15306
intro 15307
mp 207 15281 15308
intro 15309
dne 15310
gen 15311
gen 15312
mp 1116 15225 15313
intro 15314
= 267 183
imp 15316 89
all 15317
imp 15318 89
imp 201 271
imp 15319 15320
spec 6333 208 6334
spec 15321 17 15322
spec 14987 1 14988
mp 112 15324 8991
mp 845 15323 15325
mp 866 2456 14218
intro 15327
dne 15328
mp 862 15326 15329
mp 882 9010 15330
mp 4912 15331 9015
intro 15332
dne 15333
intro 15334
mp 1084 2456 15335
spec 1095 1 2456
mp 867 15337 2456
intro 15338
intro 15339
mp 1098 15336 15340
intro 15341
intro 15342
gen 15343
gen 15344
gen 15345
gen 15346
mp 1106 15315 15347
intro 15348
+ 127 69
+ 0 70
= 15350 15351
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
spec 988 1 2456
spec 987 5 15359
+ 142 69
= 15361 15351
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
+ 142 70
= 15350 15369
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
+ 142 163
+ 312 483
= 15377 15378
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
+ 312 163
+ 17 483
= 15386 15387
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
= 15377 15387
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15394 15401
imp 15385 15402
= 2457 499
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
= 2457 1024
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
imp 1031 15417
imp 15410 15418
all 15419
spec 1021 1 2456
spec 1020 5 15421
spec 15420 17 15422
spec 15403 0 15423
+ 127 70
= 15361 15425
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
= 978 15378
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
imp 15394 15439
spec 1042 1 2456
spec 1041 17 15441
spec 15440 5 15442
= 70 312
imp 15444 89
all 15445
imp 15446 89
imp 5905 15394
imp 15447 15448
= 483 675
imp 15450 89
all 15451
imp 15452 89
imp 5922 1031
imp 15453 15454
all 15455
spec 1052 1 2456
spec 1051 127 15457
spec 15456 17 15458
spec 15449 5 15459
mp 1066 2456 2456
intro 15461
intro 15462
mp 1068 2456 15463
intro 15464
dne 15465
mp 933 2456 2456
intro 15467
intro 15468
mp 1065 15466 15469
intro 15470
dne 15471
mp 933 15460 15472
mp 1000 15473 2456
mp 15432 15443 15474
mp 15376 15424 15475
spec 1055 1 2456
spec 1054 17 15477
mp 929 2456 2456
intro 15479
intro 15480
mp 1068 2456 15481
intro 15482
dne 15483
mp 929 15478 15484
mp 15368 15476 15485
mp 15358 15360 15486
mp 255 2456 15487
mp 933 2456 15472
imp 1255 929
imp 1060 15490
all 15491
imp 15492 89
imp 15447 15493
imp 15494 89
imp 15495 89
imp 13457 15496
mp 15495 2456 2456
intro 15498
intro 15499
mp 15497 2456 15500
intro 15501
dne 15502
mp 15492 2456 2456
intro 15504
intro 15505
mp 15494 15503 15506
intro 15507
dne 15508
spec 15491 1 15509
+ 312 69
= 15511 15351
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
spec 987 127 15359
= 15511 15369
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
+ 675 163
= 15527 15378
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
= 15527 15387
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15394 15541
imp 15534 15542
+ 692 496
= 15544 499
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
= 15544 1024
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 1031 15558
imp 15551 15559
all 15560
spec 1020 127 15421
spec 15561 17 15562
spec 15543 0 15563
+ 312 70
= 15361 15565
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
spec 15440 127 15442
= 70 675
imp 15574 89
all 15575
imp 15576 89
= 4712 5079
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 15394
imp 15577 15585
= 483 692
imp 15587 89
all 15588
imp 15589 89
imp 5249 1031
imp 15590 15591
all 15592
spec 1051 142 15457
spec 15593 17 15594
spec 15586 127 15595
mp 1060 15596 2456
= 5208 1427
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 5086 15604
spec 5259 127 5260
spec 15605 17 15606
mp 1417 15607 2456
mp 14417 15597 15608
mp 15572 15573 15609
mp 15526 15564 15610
mp 929 15478 2456
mp 15368 15611 15612
mp 15518 15519 15613
mp 933 15510 15614
mp 1060 15615 2456
intro 15616
intro 15617
gen 15618
mp 1071 15489 15619
intro 15620
mp 1074 15488 15621
intro 15622
intro 15623
intro 15624
gen 15625
gen 15626
gen 15627
gen 15628
mp 1083 15349 15629
intro 15630
+ 17 5359
= 15632 979
imp 15633 89
all 15634
imp 15635 89
spec 13119 0 2456
+ 5 5367
= 15638 15351
spec 15634 1 2456
= 15632 1
= 163 1
+ 0 163
= 1 15643
= 15643 1
+ 0 8999
spec 3 8999 2456
= 15643 2
refl 15351
law 15649
subst 15648 70 8999 13443 15650
subst 15645 15646 8999 15647 15651
subst 15644 15351 8999 15652 15650
subst 15642 8999 15351 15653 13443
subst 13442 70 5 2456 13445
subst 1137 70 15351 15654 15655
= 15632 25
refl 15638
law 15658
subst 15657 5367 0 5393 15659
subst 15641 5180 5 5186 15660
subst 15641 5 15351 15656 15661
mp 15639 15640 15662
intro 15663
mp 15636 15637 15664
intro 15665
mp 13121 2456 15666
intro 15667
gen 15668
mp 281 2456 15669
intro 15670
dne 15671
intro 15672
gen 15673
gen 15674
mp 1056 15631 15675
intro 15676
+ 142 1426
= 4712 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
+ 312 1523
= 11857 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
* 692 1089
+ 312 15694
= 15695 15678
imp 15696 89
all 15697
imp 15698 89
spec 15691 69 2456
* 675 69
+ 142 15701
* 675 70
+ 127 15703
= 15702 15704
spec 15697 70 2456
= 15695 1
* 6170 5
+ 142 15708
* 12763 17
+ 312 15710
= 15711 1
+ 127 13707
* 12763 5
+ 142 15714
= 15715 1
* 1 6256
+ 15717 127
* 692 163
+ 142 15719
= 1 15720
= 15720 1
+ 127 15717
spec 5116 15717 5117
= 15720 143
= 15719 1
* 675 8999
* 692 9853
= 15728 1
* 1 6170
* 5 12763
= 15731 59
* 1 692
= 1426 15733
spec 66 675 2456
spec 15734 17 15735
refl 15730
law 15737
subst 15732 6170 6256 15736 15738
* 6225 17
* 5 692
* 15741 1
* 5 1426
= 15742 15743
spec 85 675 13971
spec 15744 17 15745
* 1409 17
* 1424 127
= 15748 5089
spec 15734 1 15735
refl 15747
law 15751
subst 15749 1409 6225 15750 15752
= 1 15748
* 1424 1
* 692 59
= 15755 15756
* 1521 1
* 460 59
= 15758 15759
all 15760
spec 86 675 2456
spec 15761 1 15762
spec 15757 17 15763
subst 15754 15747 15727 15764 15752
subst 15729 15747 15740 15753 15765
subst 15729 15740 15730 15746 15766
subst 15729 15730 15717 15739 15767
= 15719 1426
refl 15703
law 15770
subst 15769 70 8999 13443 15771
subst 15726 15727 15717 15768 15772
refl 15704
law 15774
subst 15725 15703 15717 15773 15775
subst 15722 15723 15718 15724 15776
subst 15721 15704 15718 15777 15775
= 15715 143
= 15714 1
* 6256 1
* 127 692
* 15782 5
= 15783 1
* 17 6225
* 127 15741
= 15786 1
* 8999 675
spec 13997 675 13998
* 70 675
* 163 692
= 15791 15733
refl 15790
law 15793
subst 15792 70 8999 13443 15794
= 1 15791
spec 13876 675 14008
subst 15796 15790 15785 15797 15794
subst 15787 15790 15788 15795 15798
subst 15787 15788 15717 15789 15799
* 17 1409
* 127 1424
= 15802 483
refl 15801
law 15804
subst 15803 1409 6225 15750 15805
* 15782 1
* 127 1426
= 15807 15808
spec 14006 675 14007
spec 15809 1 15810
subst 15784 15801 15785 15806 15811
subst 15784 15785 15717 15800 15812
= 15714 64
refl 13707
law 15815
subst 15814 6170 6256 15736 15816
subst 15780 15781 15717 15813 15817
refl 15713
law 15819
subst 15779 13707 15717 15818 15820
subst 15716 15723 15718 15724 15821
subst 15716 15718 15704 15778 15822
+ 142 64
= 4730 15824
= 1 12763
refl 6170
law 15827
subst 15826 6170 312 2456 15828
subst 15825 312 6170 15829 6238
subst 6235 15713 15704 15823 15830
subst 6263 993 15704 15831 2456
+ 312 8999
= 15711 15833
refl 15709
law 15835
subst 15834 6170 312 2456 15836
subst 15712 991 15704 15832 15837
* 5 6256
+ 15839 142
= 1 15711
+ 142 15839
spec 6267 15839 6268
= 15711 6265
= 15710 1
* 6256 5
* 15782 17
= 15847 1
* 17 6192
* 17 692
* 127 15850
= 15851 1
* 5076 675
= 13990 14013
spec 13877 17 13878
spec 15854 675 15855
* 69 675
* 1089 692
= 15858 15733
refl 15857
law 15860
subst 15859 69 5076 5379 15861
= 1 15858
= 1229 13948
spec 14006 5 14007
spec 15864 675 15865
subst 15863 15857 15849 15866 15861
subst 15852 15857 15853 15862 15867
subst 15852 15853 15839 15856 15868
* 17 1407
* 692 17
* 127 15871
= 15872 483
spec 15734 5 15735
refl 15870
law 15875
subst 15873 1407 6192 15874 15876
spec 15809 5 15810
subst 15848 15870 15849 15877 15878
subst 15848 15849 15839 15869 15879
= 15710 8999
refl 15708
law 15882
subst 15881 6170 6256 15736 15883
subst 15845 15846 15839 15880 15884
subst 15844 15708 15839 15885 15836
subst 15712 15842 15840 15843 15886
subst 15841 15709 15840 15887 15836
= 15695 6265
= 15694 1
* 675 5076
* 692 1275
= 15892 1
* 5 6170
* 17 12763
= 15895 70
refl 15894
law 15897
subst 15896 6170 6256 15736 15898
* 6192 17
* 15850 1
* 17 1426
= 15901 15902
spec 13877 675 13878
spec 15903 17 15904
* 1407 17
* 15871 127
= 15907 5089
refl 15906
law 15909
subst 15908 1407 6192 15874 15910
= 1 15907
* 15871 1
* 692 70
= 15913 15914
spec 15761 5 15762
spec 15915 17 15916
subst 15912 15906 15891 15917 15910
subst 15893 15906 15900 15911 15918
subst 15893 15900 15894 15905 15919
subst 15893 15894 15839 15899 15920
= 15694 1426
refl 15701
law 15923
subst 15922 69 5076 5379 15924
subst 15890 15891 15839 15921 15925
refl 15702
law 15927
subst 15889 15701 15839 15926 15928
subst 15707 15842 15840 15843 15929
subst 15707 15840 15709 15888 15930
subst 15707 15709 15704 15838 15931
mp 15705 15706 15932
intro 15933
mp 15699 15700 15934
intro 15935
mp 15693 2456 15936
intro 15937
gen 15938
mp 996 2456 15939
intro 15940
dne 15941
mp 15685 2456 15942
intro 15943
gen 15944
mp 999 2456 15945
intro 15946
dne 15947
mp 4737 2456 15948
intro 15949
gen 15950
mp 1046 2456 15951
intro 15952
dne 15953
intro 15954
intro 15955
gen 15956
gen 15957
gen 15958
gen 15959
mp 1053 15677 15960
intro 15961
spec 14415 1 2456
= 1024 1023
spec 13060 5 2456
+ 142 9139
= 1 15966
refl 1023
law 15968
subst 15967 1023 1024 2456 15969
mp 15964 15965 15970
intro 15971
mp 13062 15963 15972
intro 15973
mp 14417 2456 15974
intro 15975
gen 15976
mp 1027 2456 15977
intro 15978
dne 15979
mp 13065 2456 15980
intro 15981
gen 15982
mp 1030 2456 15983
intro 15984
dne 15985
intro 15986
gen 15987
gen 15988
gen 15989
mp 1043 15962 15990
intro 15991
= 1505 15678
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
= 5004 15686
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
+ 675 5022
= 12564 16007
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
* 460 148
+ 692 16015
= 16016 15686
imp 16017 89
all 16018
imp 16019 89
spec 16012 150 2456
* 692 150
+ 675 16022
* 692 25
+ 142 16024
= 16023 16025
spec 16018 25 2456
= 16016 1
+ 12764 1424
* 460 142
+ 692 16030
* 460 17
+ 16031 16032
= 16033 1
+ 312 15871
+ 16035 1424
+ 675 5272
+ 16037 16032
= 16038 1
+ 4712 15871
+ 675 16032
+ 16041 5272
= 16042 1
+ 15678 15871
+ 312 1521
+ 16045 5272
= 16046 1
+ 15850 142
+ 15733 16048
* 460 150
+ 312 16050
= 1 16051
= 16051 1
+ 15733 15850
+ 142 16054
* 127 460
+ 2490 16056
+ 312 16057
= 16058 1
+ 142 15850
+ 15733 16060
+ 312 16056
+ 2490 16062
+ 2490 1
= 16063 16064
spec 6267 15850 6268
refl 16061
law 16067
subst 16065 16060 16048 16066 16068
+ 312 16064
+ 2490 6265
= 16070 16071
+ 675 8
+ 5 7105
= 16073 16074
all 16075
spec 34 142 2456
spec 16076 15733 16077
spec 16072 15850 16078
subst 16059 16061 16049 16069 16079
= 16051 6265
= 16050 1
* 692 42
+ 5 127
* 460 16084
= 16085 1
+ 1426 15871
+ 1521 5272
= 16088 1
+ 15733 15871
+ 2490 5272
= 16091 16064
* 1 460
= 1523 16093
spec 66 692 2456
spec 16094 17 16095
refl 16090
law 16097
subst 16092 15871 15850 16096 16098
+ 1 5272
= 16088 16100
spec 16094 1 16095
refl 16087
law 16103
subst 16101 1426 15733 16102 16104
subst 16089 16090 16054 16099 16105
* 460 8
+ 1521 1523
= 16107 16108
* 467 8
+ 5020 5022
= 16110 16111
all 16112
spec 74 692 2456
spec 16113 1 16114
spec 16109 17 16115
subst 16086 16087 16054 16106 16116
= 16050 1523
spec 5146 1 5147
refl 16024
law 16120
subst 16118 25 42 16119 16121
subst 16082 16083 16054 16117 16122
refl 16025
law 16124
subst 16081 16024 16054 16123 16125
subst 16053 16055 16049 16080 16126
subst 16052 16025 16049 16127 16125
+ 15733 142
+ 16129 15850
+ 2490 312
+ 16131 16056
= 16132 1
+ 16131 1
= 16134 16071
* 17 467
+ 16136 5
+ 16137 1
+ 16136 8
= 16138 16139
all 16140
spec 23 15733 2456
spec 16141 142 16142
spec 16135 15850 16143
subst 16133 16061 16049 16069 16144
+ 16129 15871
+ 16131 5272
= 16147 16134
refl 16146
law 16149
subst 16148 15871 15850 16096 16150
= 16046 16100
= 16045 1
+ 142 15733
spec 6267 15733 6268
= 16045 6265
refl 15678
law 16157
subst 16156 1426 15733 16102 16158
subst 16153 16154 16129 16155 16159
refl 16044
law 16161
subst 16152 15678 16129 16160 16162
subst 16047 16146 16130 16151 16163
subst 16047 16130 16049 16145 16164
subst 16047 16049 16025 16128 16165
= 16042 16100
refl 16040
law 16168
subst 16167 4712 15678 2456 16169
subst 16043 16044 16025 16166 16170
+ 15850 312
+ 15741 16172
= 1 16042
+ 15741 312
+ 16175 15850
* 17 460
+ 16177 675
+ 16178 16056
= 16179 1
+ 312 15850
+ 15741 16181
+ 675 16056
+ 16177 16183
+ 16177 1
= 16184 16185
+ 1 675
= 7105 16187
spec 15 312 2456
spec 16188 15850 16189
refl 16182
law 16191
subst 16186 16181 16172 16190 16192
+ 16178 1
+ 16177 7105
= 16194 16195
* 127 467
+ 16197 5
+ 16198 1
+ 16197 8
= 16199 16200
all 16201
spec 23 15741 2456
spec 16202 312 16203
spec 16196 15850 16204
subst 16180 16182 16173 16193 16205
+ 16175 15871
+ 16178 5272
= 16208 16194
refl 16207
law 16210
subst 16209 15871 15850 16096 16211
= 16041 1
+ 312 15741
spec 16188 15741 16189
= 16041 7105
spec 16094 5 16095
refl 4712
law 16218
subst 16216 1424 15741 16217 16219
subst 16213 16214 16175 16215 16220
subst 16167 4712 16175 16221 16169
subst 16043 16207 16176 16212 16222
subst 16043 16176 16173 16206 16223
subst 16174 16040 16173 16224 16169
+ 16172 15741
+ 16056 675
+ 16227 16177
= 16228 1
+ 15850 16175
+ 16056 16185
+ 16056 1
+ 16177 16232
= 16231 16233
* 142 467
+ 16235 8
+ 16235 1
+ 5 16237
= 16236 16238
all 16239
spec 34 15850 2456
spec 16240 15741 16241
spec 16234 312 16242
+ 15850 16214
+ 675 16177
+ 16056 16245
= 16246 16232
refl 16244
law 16248
subst 16247 16214 16175 16215 16249
+ 16227 1
+ 16056 7105
= 16251 16252
+ 16235 5
+ 16254 1
= 16255 16236
all 16256
spec 23 15850 2456
spec 16257 312 16258
spec 16253 15741 16259
subst 16229 16244 16230 16250 16260
subst 16229 16230 16173 16243 16261
+ 16172 1424
+ 16227 16032
= 16264 16251
refl 16263
law 16266
subst 16265 1424 15741 16217 16267
+ 1 16032
= 16038 16269
= 16037 1
= 16037 7105
refl 16035
law 16273
subst 16272 15871 15850 16096 16274
subst 16271 16181 16172 16190 16275
refl 16036
law 16277
subst 16270 16035 16172 16276 16278
subst 16039 16263 16226 16268 16279
subst 16039 16226 16173 16262 16280
subst 16039 16173 16040 16225 16281
subst 16039 16040 16025 16171 16282
= 16033 16269
refl 16029
law 16285
subst 16284 12764 16035 2456 16286
subst 16034 16036 16025 16283 16287
+ 15782 675
+ 15741 16289
= 1 16033
+ 16289 15741
* 142 460
+ 16293 692
+ 16294 16177
= 16295 1
+ 15741 675
+ 15782 16297
+ 16293 16185
+ 16293 1
+ 16177 16300
= 16299 16301
* 312 467
+ 16303 8
+ 16303 1
+ 5 16305
= 16304 16306
all 16307
spec 34 15782 2456
spec 16308 15741 16309
spec 16302 675 16310
+ 675 15741
+ 15782 16312
+ 692 16177
+ 16293 16314
= 16315 16300
+ 1 692
= 7110 16317
spec 15 675 2456
spec 16318 15741 16319
refl 16313
law 16321
subst 16316 16312 16297 16320 16322
+ 16294 1
+ 16293 7110
= 16324 16325
+ 16303 5
+ 16327 1
= 16328 16304
all 16329
spec 23 15782 2456
spec 16330 675 16331
spec 16326 15741 16332
subst 16296 16313 16298 16323 16333
subst 16296 16298 16290 16311 16334
+ 16289 1424
+ 16294 16032
= 16337 16324
refl 16336
law 16339
subst 16338 1424 15741 16217 16340
= 16031 1
+ 675 15782
spec 16318 15782 16319
= 16031 7110
spec 16094 127 16095
refl 12764
law 16347
subst 16345 12763 15782 16346 16348
subst 16342 16343 16289 16344 16349
subst 16284 12764 16289 16350 16286
subst 16034 16336 16292 16341 16351
subst 16034 16292 16290 16335 16352
subst 16291 16029 16290 16353 16286
+ 15741 15782
+ 675 16355
+ 16177 16293
+ 692 16357
= 16358 1
+ 15741 16343
+ 692 16293
+ 16177 16361
= 16362 16185
refl 16360
law 16364
subst 16363 16343 16289 16344 16365
+ 692 16185
+ 16177 7110
= 16367 16368
+ 460 8
+ 5 8083
= 16370 16371
all 16372
spec 34 675 2456
spec 16373 15741 16374
spec 16369 15782 16375
subst 16359 16360 16290 16366 16376
= 16016 7110
= 16015 1
* 692 16084
* 460 1486
= 16381 1
+ 1424 12763
+ 16032 16030
= 16384 1
+ 15741 12763
+ 16177 16030
= 16387 16185
refl 16386
law 16389
subst 16388 12763 15782 16346 16390
+ 1 16030
= 16384 16392
refl 16383
law 16394
subst 16393 1424 15741 16217 16395
subst 16385 16386 16355 16391 16396
* 460 25
+ 16032 1523
= 16398 16399
spec 16113 5 16114
spec 16400 127 16401
subst 16382 16383 16355 16397 16402
= 16015 1523
spec 5116 5 5117
refl 16022
law 16406
subst 16404 150 16084 16405 16407
subst 16379 16380 16355 16403 16408
refl 16023
law 16410
subst 16378 16022 16355 16409 16411
subst 16028 16356 16290 16377 16412
subst 16028 16290 16029 16354 16413
subst 16028 16029 16025 16288 16414
mp 16026 16027 16415
intro 16416
mp 16020 16021 16417
intro 16418
mp 16014 2456 16419
intro 16420
gen 16421
mp 15681 2456 16422
intro 16423
dne 16424
mp 16006 2456 16425
intro 16426
gen 16427
mp 15684 2456 16428
intro 16429
dne 16430
mp 15999 2456 16431
intro 16432
gen 16433
mp 996 2456 16434
intro 16435
dne 16436
mp 13179 2456 16437
intro 16438
gen 16439
mp 999 2456 16440
intro 16441
dne 16442
intro 16443
intro 16444
gen 16445
gen 16446
gen 16447
gen 16448
mp 1022 15992 16449
intro 16450
+ 127 161
= 498 16452
imp 16453 89
all 16454
imp 16455 89
= 498 161
imp 16457 89
all 16458
imp 16459 89
= 992 6215
imp 16461 89
all 16462
imp 16463 89
imp 16464 1421
imp 1705 16465
= 1409 18
imp 16467 89
all 16468
imp 16469 89
imp 16470 4971
imp 1518 16471
all 16472
spec 976 127 2456
spec 16473 17 16474
spec 16466 163 16475
= 163 163
spec 16458 5 2456
refl 163
law 16479
mp 16477 16478 16480
intro 16481
mp 16460 16476 16482
= 483 978
spec 16454 1 2456
= 496 1
= 1 16452
refl 978
law 16488
subst 16487 978 979 2456 16489
+ 0 496
= 1 16491
= 16491 1
+ 0 5089
spec 3 5089 2456
= 16491 2
refl 979
law 16497
subst 16496 483 5089 13977 16498
subst 16493 16494 5089 16495 16499
subst 16492 979 5089 16500 16498
subst 16486 5089 979 16501 13977
subst 16486 979 978 16490 16502
mp 16484 16485 16503
intro 16504
mp 16456 16483 16505
mp 1047 2456 16506
intro 16507
gen 16508
mp 982 2456 16509
intro 16510
dne 16511
mp 959 2456 16512
intro 16513
gen 16514
mp 985 2456 16515
intro 16516
dne 16517
intro 16518
gen 16519
gen 16520
mp 989 16451 16521
intro 16522
+ 5 17
= 483 16524
imp 16525 89
all 16526
imp 16527 89
= 498 18
imp 16529 89
all 16530
imp 16531 89
imp 16532 2180
imp 6847 16533
= 992 18
imp 16535 89
all 16536
imp 16537 89
imp 16538 1705
imp 6891 16539
all 16540
spec 971 17 2456
spec 16541 1 16542
spec 16534 5 16543
mp 967 16544 2456
spec 5174 1 5175
subst 2180 8 13 16546 2456
mp 16528 16545 16547
intro 16548
intro 16549
gen 16550
gen 16551
gen 16552
mp 977 16523 16553
intro 16554
= 498 2168
imp 16556 89
all 16557
+ 5881 1
= 16559 142
imp 16560 89
all 16561
imp 16562 89
spec 102 142 2456
subst 1518 0 17 9015 16564
intro 16565
= 128 0
imp 16567 89
all 16568
imp 16569 89
spec 828 17 2456
+ 0 142
= 6212 16572
imp 16573 89
all 16574
imp 16575 89
+ 0 5
= 6216 16577
imp 16578 89
all 16579
imp 16580 89
= 143 0
imp 16582 89
all 16583
imp 16584 89
imp 16581 16585
+ 312 5
+ 16587 1
= 16588 18
imp 16589 89
all 16590
imp 16591 89
= 6265 17
imp 16593 89
all 16594
imp 16595 89
imp 16592 16596
all 16597
spec 181 17 2456
spec 16598 0 16599
spec 16586 127 16600
= 16559 16572
imp 16602 89
all 16603
imp 16604 89
= 6212 5881
imp 16606 89
all 16607
imp 16608 89
+ 6161 1
= 16610 6089
imp 16611 89
all 16612
imp 16613 89
+ 6089 1
= 16615 5
imp 16616 89
all 16617
imp 16618 89
= 16610 5
imp 16620 89
all 16621
imp 16622 89
imp 16619 16623
imp 16614 16624
+ 0 127
+ 312 675
+ 16627 1
= 16628 17
imp 16629 89
all 16630
imp 16631 89
= 16628 5
imp 16633 89
all 16634
imp 16635 89
imp 123 16636
imp 16632 16637
all 16638
spec 140 1488 2456
spec 16639 2168 16640
spec 16625 16626 16641
= 1488 2168
= 6150 1
imp 16644 16623
spec 125 1488 2456
spec 16645 2168 16646
= 1 5881
spec 5116 17 5117
refl 2168
law 16650
subst 16648 2168 1488 16649 16651
mp 16643 16647 16652
mp 16609 16642 16653
= 143 16572
imp 16655 89
all 16656
imp 16657 89
= 16615 312
imp 16659 89
all 16660
imp 16661 89
= 6265 5
imp 16663 89
all 16664
imp 16665 89
imp 16666 16619
imp 16662 16667
+ 675 312
+ 16669 1
= 16670 17
imp 16671 89
all 16672
imp 16673 89
= 16670 5
imp 16675 89
all 16676
imp 16677 89
imp 123 16678
imp 16674 16679
all 16680
spec 140 2168 2456
spec 16681 127 16682
spec 16668 16626 16683
mp 16563 16684 2456
= 127 16626
imp 12261 16666
spec 125 127 2456
spec 16687 16626 16688
= 1 16572
spec 3 127 2456
refl 16626
law 16692
subst 16690 16626 127 16691 16693
mp 16686 16689 16694
mp 16658 16685 16695
mp 16605 16654 16696
mp 16576 16601 16697
mp 16570 16571 16698
mp 492 16566 16699
intro 16700
= 14801 142
imp 16702 89
all 16703
imp 16704 89
= 16559 990
imp 16706 89
all 16707
imp 16708 89
= 16615 6170
imp 16710 89
all 16711
imp 16712 89
= 9256 5
imp 16714 89
all 16715
imp 16716 89
imp 16717 16619
imp 16713 16718
spec 16681 498 16682
spec 16719 127 16720
= 2168 498
= 5881 1
imp 16723 16619
spec 125 2168 2456
spec 16724 498 16725
= 1 990
refl 498
law 16728
subst 16727 498 2168 2456 16729
mp 16722 16726 16730
mp 16709 16721 16731
= 9140 142
imp 16733 89
all 16734
imp 16735 89
= 14801 9139
imp 16737 89
all 16738
imp 16739 89
* 675 127
= 9256 16741
imp 16742 89
all 16743
imp 16744 89
+ 16741 1
= 16746 5
imp 16747 89
all 16748
imp 16749 89
imp 16750 16717
imp 16745 16751
+ 12763 1
= 16753 17
imp 16754 89
all 16755
imp 16756 89
= 16753 5
imp 16758 89
all 16759
imp 16760 89
imp 123 16761
imp 16757 16762
all 16763
spec 140 498 2456
spec 16764 496 16765
spec 16752 127 16766
= 7105 675
imp 16768 89
all 16769
imp 16770 89
= 9256 1407
imp 16772 89
all 16773
imp 16774 89
imp 123 16775
imp 16771 16776
= 7110 692
imp 16778 89
all 16779
imp 16780 89
+ 15871 1
= 16782 1424
imp 16783 89
all 16784
imp 16785 89
imp 123 16786
imp 16781 16787
all 16788
= 8083 127
imp 16790 89
all 16791
imp 16792 89
+ 16032 1
= 16794 163
imp 16795 89
all 16796
imp 16797 89
imp 123 16798
imp 16793 16799
all 16800
all 16801
spec 172 142 2456
spec 16802 142 16803
spec 16789 1 16804
spec 16777 5 16805
spec 107 142 2456
mp 9244 16806 16807
imp 9598 8721
spec 221 5 2456
spec 16809 1 16810
mp 215 16811 2456
mp 219 16808 16812
mp 16740 16767 16813
= 496 127
= 9139 1
imp 16816 16750
spec 125 496 2456
spec 16817 127 16818
mp 16815 16819 2456
mp 16736 16814 16820
mp 16705 16732 16821
mp 16563 16701 16822
mp 1453 2456 16823
intro 16824
spec 7182 1 2456
= 1377 5881
+ 1 1407
= 16828 5115
= 1407 142
imp 16829 16830
+ 1 15871
= 16832 13
= 15871 5
imp 16833 16834
all 16835
spec 46 992 2456
spec 16836 127 16837
spec 16831 142 16838
= 1408 1
+ 9139 992
+ 16741 1407
= 16842 1
* 312 25
* 675 150
= 16845 1
= 16845 1409
refl 16844
law 16848
subst 16847 25 5 2456 16849
subst 16846 990 5881 2456 16850
= 1 16845
* 675 128
+ 16741 1409
= 16853 16854
* 692 8
+ 1424 1426
= 16856 16857
all 16858
spec 74 312 2456
spec 16859 17 16860
spec 16855 1 16861
subst 16852 16844 16841 16862 16849
subst 16843 16844 5881 16851 16863
= 1408 16828
= 1 16741
refl 9139
law 16867
subst 16866 9139 142 2456 16868
refl 1377
law 16870
subst 16865 142 9139 16869 16871
subst 16840 16841 5881 16864 16872
mp 16827 16839 16873
mp 1450 16826 16874
intro 16875
mp 7184 2456 16876
intro 16877
gen 16878
mp 122 2456 16879
intro 16880
dne 16881
mp 1453 2456 16882
intro 16883
mp 215 16825 16884
intro 16885
dne 16886
mp 1453 2456 16887
intro 16888
gen 16889
mp 16558 2456 16890
intro 16891
dne 16892
mp 6847 2456 16893
intro 16894
gen 16895
mp 958 2456 16896
intro 16897
dne 16898
intro 16899
intro 16900
gen 16901
gen 16902
gen 16903
mp 972 16555 16904
intro 16905
mp 939 2456 2456
intro 16907
intro 16908
mp 941 2456 16909
intro 16910
dne 16911
mp 938 16912 4863
intro 16913
dne 16914
mp 255 2456 16915
mp 941 2456 15481
intro 16917
dne 16918
mp 929 2456 16919
imp 933 929
imp 1060 16921
all 16922
imp 16923 89
imp 8924 16924
imp 16925 89
imp 16926 89
imp 13457 16927
mp 16926 2456 2456
intro 16929
intro 16930
mp 16928 2456 16931
intro 16932
dne 16933
mp 16923 2456 2456
intro 16935
intro 16936
mp 16925 16934 16937
intro 16938
dne 16939
spec 16922 1 16940
mp 933 16941 2456
mp 929 16942 2456
intro 16943
intro 16944
gen 16945
mp 945 16920 16946
intro 16947
mp 948 16916 16948
intro 16949
intro 16950
gen 16951
gen 16952
gen 16953
mp 955 16906 16954
intro 16955
+ 5177 1
= 16957 5173
imp 16958 89
all 16959
imp 16960 89
= 6216 18
imp 16962 89
all 16963
imp 16964 89
= 143 17
imp 16966 89
all 16967
imp 16968 89
imp 16965 16969
all 16970
spec 181 5 2456
spec 16971 1 16972
spec 179 51 16973
= 184 5173
imp 16975 89
all 16976
imp 16977 89
= 16957 183
imp 16979 89
all 16980
imp 16981 89
+ 10031 1
= 16983 333
imp 16984 89
all 16985
imp 16986 89
= 16983 5
imp 16988 89
all 16989
imp 16990 89
imp 6524 16991
imp 16987 16992
+ 10033 1
= 16994 17
imp 16995 89
all 16996
imp 16997 89
= 16994 5
imp 16999 89
all 17000
imp 17001 89
imp 123 17002
imp 16998 17003
all 17004
spec 140 5173 2456
spec 17005 6 17006
spec 16993 8545 17007
= 5173 6
imp 5179 16991
spec 125 5173 2456
spec 17010 6 17011
= 1 183
refl 6
law 17014
subst 17013 6 5140 5196 17015
subst 5179 5140 6 17016 5176
mp 17009 17012 17017
mp 16982 17008 17018
= 7 5173
imp 17020 89
all 17021
imp 17022 89
spec 8937 8545 8938
mp 188 17024 2456
= 208 8545
spec 9687 8545 9688
subst 9694 8545 267 9693 9707
subst 9686 267 8545 17028 9717
mp 17026 17027 17029
mp 17023 17025 17030
mp 16978 17019 17031
mp 16961 16974 17032
intro 17033
gen 17034
gen 17035
mp 925 16956 17036
intro 17037
imp 894 89
all 17039
imp 17040 89
imp 14597 89
all 17042
imp 17043 89
spec 17042 1 2456
imp 1094 14597
imp 1135 14622
all 17047
imp 14714 14648
all 17049
all 17050
spec 898 127 2456
spec 17051 17 17052
spec 17048 5 17053
spec 17046 1 17054
mp 867 17055 2456
mp 894 17045 17056
intro 17057
mp 17044 2456 17058
intro 17059
gen 17060
mp 869 2456 17061
intro 17062
dne 17063
mp 17041 2456 17064
intro 17065
gen 17066
mp 872 15242 17067
intro 17068
dne 17069
mp 920 2456 17070
intro 17071
= 5 5
imp 206 17073
+ 59 17
= 17075 17
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 201 17080
imp 17081 89
imp 271 17082
imp 17083 89
imp 17074 17084
imp 17085 89
spec 918 5 2456
intro 4760
mp 17074 2456 17088
mp 17083 17089 15302
intro 17090
mp 17086 17087 17091
intro 17092
mp 920 2456 17093
intro 17094
mp 207 17072 17095
intro 17096
dne 17097
gen 17098
gen 17099
mp 922 17038 17100
intro 17101
mp 878 2456 15335
mp 862 2456 15329
spec 885 5 2456
mp 866 2456 14729
intro 17106
dne 17107
mp 864 17105 17108
intro 17109
mp 887 17104 17110
intro 17111
intro 17112
mp 891 17103 17113
intro 17114
intro 17115
gen 17116
gen 17117
gen 17118
gen 17119
mp 899 17102 17120
intro 17121
spec 840 1 2456
mp 271 17123 2456
imp 14512 89
all 17125
imp 17126 89
imp 14525 89
all 17128
imp 17129 89
subst 900 5 208 2456 4760
= 7 183
imp 17132 89
all 17133
imp 17134 89
+ 15049 5
= 17136 142
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
imp 17135 17141
imp 17142 89
imp 17143 89
all 17144
spec 857 1 2456
spec 856 17 17146
+ 9818 1
= 17148 312
imp 17149 89
imp 14198 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
+ 318 1
= 17159 675
imp 17160 89
imp 607 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
spec 17167 1 2456
imp 337 17138
imp 17171 89
spec 17153 5 2456
mp 337 2456 2456
mp 17137 17174 2456
intro 17175
mp 17172 17173 17176
intro 17177
mp 17155 17170 17178
intro 17179
mp 17169 2456 17180
intro 17181
gen 17182
mp 17139 2456 17183
intro 17184
dne 17185
intro 17186
mp 17140 2456 2456
intro 17188
intro 17189
mp 17142 2456 17190
intro 17191
dne 17192
mp 17140 17187 17193
intro 17194
mp 17135 2456 2456
intro 17196
intro 17197
mp 17142 2456 17198
intro 17199
dne 17200
mp 17135 17195 17201
intro 17202
mp 17143 17203 2456
mp 17158 2456 17204
intro 17205
gen 17206
mp 17145 17147 17207
intro 17208
dne 17209
subst 17130 208 5 17131 17210
mp 17127 2456 17211
intro 17212
gen 17213
mp 211 17124 17214
intro 17215
dne 17216
intro 17217
gen 17218
gen 17219
mp 876 17122 17220
intro 17221
= 351 183
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
imp 350 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
imp 856 17232
all 17233
= 17136 0
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17135 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
ind 856
+ 58 0
= 17246 0
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 845 17251
imp 17252 89
spec 17242 0 2456
spec 845 1 2456
mp 845 2456 17255
* 208 0
+ 17257 0
= 17258 0
spec 17248 0 2456
* 6 0
+ 17261 0
= 17262 1
mul0 208
law 17264
add0 17257
law 17266
subst 17263 17257 0 17265 17267
mp 17259 17260 17268
intro 17269
mp 17250 17256 17270
intro 17271
mp 17253 17254 17272
intro 17273
mp 17244 17245 17274
+ 321 5
= 17276 333
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 14198 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
mp 850 2456 2456
intro 17287
intro 17288
mp 852 2456 17289
intro 17290
dne 17291
* 313 1
+ 17293 5
= 17294 310
imp 17295 89
all 17296
imp 17297 89
imp 17298 89
imp 607 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
= 6 333
imp 17305 89
= 10167 310
imp 17307 89
all 17308
imp 17309 89
+ 321 183
= 17311 333
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 17310 17316
imp 17317 89
spec 17302 6 2456
imp 5172 89
imp 17320 10263
imp 6524 17321
spec 225 6 2456
spec 17322 333 17323
mp 6371 17324 2456
mp 17306 17325 2456
mp 17310 2456 17326
+ 338 6
= 17328 183
spec 17313 1 2456
+ 318 183
= 17331 1
s 351
+ 318 17
s 17334
= 17335 208
refl 17333
law 17337
subst 17336 351 17 2456 17338
addS 338 5
law 17340
subst 17332 17333 183 17339 17341
mp 17329 17330 17342
intro 17343
mp 17315 17327 17344
intro 17345
mp 17318 17319 17346
intro 17347
mp 17304 2456 17348
intro 17349
+ 321 0
= 17351 333
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 14982 17356
imp 17357 89
spec 17302 0 2456
spec 845 127 2456
mp 14982 2456 17360
* 333 208
+ 17362 0
= 17363 183
spec 17353 208 2456
* 310 6
+ 17366 0
= 17367 1
+ 338 333
+ 318 310
= 17370 1
+ 64 1
+ 64 183
= 17372 17373
= 1 310
subst 17013 6 333 2456 17015
refl 333
law 17377
subst 17375 333 6 17376 17378
+ 58 6
refl 17380
law 17381
subst 17374 6 333 17379 17382
subst 17371 17328 183 17342 17383
mulS 333 1
law 17385
add0 17362
law 17387
subst 17368 17362 17369 17386 17388
subst 17368 17369 183 17384 17389
mp 17364 17365 17390
intro 17391
mp 17355 17361 17392
intro 17393
mp 17358 17359 17394
intro 17395
mp 17304 2456 17396
intro 17397
mp 17306 17350 17398
intro 17399
dne 17400
mp 17304 2456 17401
intro 17402
gen 17403
mp 849 17292 17404
intro 17405
dne 17406
intro 17407
mp 350 2456 2456
intro 17409
intro 17410
mp 852 2456 17411
intro 17412
dne 17413
mp 350 17408 17414
mp 17286 2456 17415
intro 17416
gen 17417
mp 855 2456 17418
intro 17419
dne 17420
intro 17421
gen 17422
mp 17234 17275 17423
gen 17424
mp 858 17222 17425
intro 17426
gen 15325
mp 846 17427 17428
intro 17429
spec 213 1 2456
mp 207 17431 15300
intro 17432
gen 17433
mp 841 17430 17434
intro 17435
mp 102 2456 13811
mp 92 2456 3836
intro 2456
intro 17439
gen 17440
mp 832 17438 17441
intro 17442
mp 835 17437 17443
intro 17444
gen 17445
mp 839 17436 17446
intro 17447
spec 229 1 2456
spec 228 0 17449
mp 827 17450 2456
mp 112 17451 8991
intro 17452
gen 17453
mp 829 17448 17454
intro 17455
imp 7705 1696
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 7656
imp 17462 89
imp 17463 89
imp 2852 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 3477 3002
all 17473
imp 17474 89
imp 7679 17475
imp 17476 89
imp 17477 89
imp 442 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 7800 532
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 7707
imp 17492 89
imp 17493 89
imp 17486 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17491 7750
imp 17503 89
imp 17504 89
imp 7733 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
spec 661 127 2456
mp 6909 17513 6916
imp 3511 10923
all 17515
imp 17516 89
imp 7774 17517
imp 17518 89
imp 17519 89
imp 442 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 7862 644
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 17533 7802
imp 17534 89
imp 17535 89
imp 17528 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 7833 11558
all 17545
imp 17546 89
imp 7829 17547
imp 17548 89
imp 17549 89
imp 442 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
* 3492 614
s 17559
= 7 17560
imp 17561 89
all 17562
imp 17563 89
* 1 17560
+ 17565 5
= 697 17566
imp 17567 89
all 17568
imp 17569 89
imp 17570 89
imp 17564 17571
imp 17572 89
imp 17573 1631
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
imp 17578 7864
imp 17579 89
imp 17580 89
imp 17558 17581
imp 17582 89
imp 17583 89
all 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 7887 17517
imp 17590 89
imp 17591 89
imp 442 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17533 7900
imp 17601 89
imp 17602 89
imp 17600 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
spec 17587 5 2456
spec 17606 1 2456
imp 2827 7939
imp 17611 89
imp 17612 89
imp 7931 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 2786 17621
all 17622
imp 17623 89
imp 7924 17624
imp 17625 89
imp 17626 89
imp 7917 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
spec 17484 127 2456
imp 739 8007
imp 17634 89
imp 17635 89
imp 7991 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 696 17644
all 17645
imp 17646 89
imp 7733 17647
imp 17648 89
imp 17649 89
imp 7976 17650
imp 17651 89
spec 17630 17 2456
imp 2827 8065
imp 17654 89
imp 17655 89
imp 8049 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 8037 17664
spec 17665 1 2456
mp 8033 17666 8102
intro 17667
gen 17668
mp 17646 8029 17669
intro 17670
mp 17649 8028 17671
intro 17672
mp 17652 17653 17673
intro 17674
mp 17632 17633 17675
intro 17676
mp 17486 2456 17677
mp 17491 2456 2456
mp 7706 17679 8224
intro 17680
mp 17493 17678 17681
intro 17682
mp 17496 17610 17683
intro 17684
mp 17608 17609 17685
intro 17686
intro 17687
mp 17503 2456 8236
intro 17689
dne 17690
mp 7749 17688 17691
intro 17692
intro 17679
intro 17694
mp 17503 2456 17695
intro 17696
dne 17697
mp 17491 17693 17698
intro 17699
mp 17504 2456 2456
intro 17701
intro 17702
mp 17506 2456 17703
intro 17704
dne 17705
mp 17504 17700 17706
intro 17707
mp 17506 2456 8258
intro 17709
dne 17710
mp 7733 17708 17711
intro 17712
mp 17507 17713 2456
mp 17589 2456 17714
intro 17715
gen 17716
mp 17509 2456 17717
intro 17718
dne 17719
mp 17544 2456 17720
intro 17721
gen 17722
mp 17512 17514 17723
intro 17724
dne 17725
intro 17726
mp 662 2456 2456
intro 17728
intro 17729
mp 664 2456 17730
intro 17731
dne 17732
mp 662 17727 17733
intro 17734
mp 664 2456 8288
intro 17736
dne 17737
mp 603 17735 17738
intro 17739
mp 665 2456 2456
intro 17741
intro 17742
mp 667 2456 17743
intro 17744
dne 17745
mp 665 17740 17746
intro 17747
mp 667 2456 8304
intro 17749
dne 17750
mp 442 17748 17751
intro 17752
mp 668 17753 2456
mp 17502 2456 17754
intro 17755
gen 17756
mp 670 2456 17757
intro 17758
dne 17759
mp 17472 2456 17760
intro 17761
gen 17762
mp 673 2456 17763
intro 17764
dne 17765
intro 17766
gen 17767
gen 17768
gen 17769
gen 17770
gen 17771
gen 17772
mp 824 17456 17773
intro 17774
mp 569 2456 2456
intro 17776
intro 17777
mp 571 2456 17778
intro 17779
dne 17780
mp 569 8411 17781
intro 17782
mp 571 2456 8422
intro 17784
dne 17785
mp 455 17783 17786
intro 17787
mp 572 2456 2456
intro 17789
intro 17790
mp 574 2456 17791
intro 17792
dne 17793
mp 572 17788 17794
intro 17795
mp 574 2456 8304
intro 17797
dne 17798
mp 442 17796 17799
intro 17800
mp 575 17801 2456
mp 510 2456 17802
intro 17803
gen 17804
mp 577 2456 17805
intro 17806
dne 17807
mp 1438 2456 17808
intro 17809
gen 17810
mp 580 2456 17811
intro 17812
dne 17813
intro 17814
gen 17815
gen 17816
gen 17817
gen 17818
gen 17819
mp 587 17775 17820
intro 17821
* 395 1
+ 17823 5
= 17824 312
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
imp 412 17829
imp 17830 89
+ 17823 17
= 17832 312
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 399 17837
imp 17838 89
= 443 2053
imp 17840 89
all 17841
imp 17842 89
* 2053 1
+ 17844 127
= 17845 675
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
imp 17843 17850
imp 17851 89
+ 17844 5
= 17853 675
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 2057 17858
imp 17859 89
imp 17860 1137
imp 17852 17861
= 184 766
imp 17863 89
all 17864
imp 17865 89
* 766 1
+ 17867 17
= 17868 692
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
imp 17866 17873
imp 17874 89
+ 17867 5
= 17876 692
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
imp 770 17881
imp 17882 89
imp 17883 119
imp 17875 17884
all 17885
= 339 460
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
imp 337 17891
imp 17892 89
= 351 460
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
imp 350 17898
imp 17899 89
imp 17900 119
imp 17893 17901
all 17902
all 17903
spec 363 142 2456
spec 17904 365 17905
spec 17886 5 17906
spec 17862 1 17907
imp 2066 17860
* 2124 1
+ 17910 5
= 17911 692
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
imp 2128 17916
imp 17917 89
imp 2137 17918
all 17919
= 460 372
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
imp 370 17925
imp 17926 89
= 381 460
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 370 17932
imp 17933 89
imp 17927 17934
all 17935
all 17936
spec 392 142 2456
spec 17937 127 17938
spec 17920 17 17939
spec 17909 5 17940
mp 408 17941 2456
mp 17839 17908 17942
spec 17909 1 17940
mp 420 17944 2456
mp 17831 17943 17945
intro 17946
intro 17947
gen 17948
gen 17949
gen 17950
gen 17951
gen 17952
mp 427 17822 17953
intro 17954
mp 370 2456 2456
intro 17956
intro 17957
mp 378 2456 17958
intro 17959
dne 17960
mp 370 2456 17961
mp 376 2456 2456
intro 17963
intro 17964
mp 378 2456 17965
intro 17966
dne 17967
spec 17834 1 2456
* 395 5
+ 17970 17
= 17971 1
subst 4705 142 372 2456 5094
= 17971 42
= 17823 400
spec 66 366 2456
spec 17975 1 17976
refl 381
law 17978
subst 17974 380 371 17977 17979
subst 17972 372 142 17973 17980
mp 382 17969 17981
intro 17982
mp 17836 2456 17983
intro 17984
gen 17985
mp 375 17968 17986
intro 17987
dne 17988
mp 385 17962 17989
intro 17990
intro 17991
gen 17992
gen 17993
gen 17994
gen 17995
mp 393 17955 17996
intro 17997
imp 323 89
all 17999
= 319 17334
= 5115 5145
= 142 127
imp 18002 18003
spec 15144 17 15145
spec 18004 318 18005
+ 8822 142
= 18007 1
= 675 1
+ 17293 127
+ 8822 127
= 18010 18011
imp 8721 1137
imp 136 18013
spec 229 5 2456
spec 18014 1 18015
= 443 313
imp 18017 89
all 18018
imp 18019 89
= 311 676
imp 18021 89
all 18022
imp 18023 89
+ 2318 127
= 18025 675
+ 17293 142
= 18027 675
imp 18028 219
imp 18026 18029
imp 18024 18030
= 2663 2767
imp 18032 89
all 18033
imp 18034 89
+ 677 142
= 18036 692
* 676 1
+ 18038 312
= 18039 692
imp 18040 219
imp 18037 18041
imp 18035 18042
all 18043
= 3457 3458
imp 18045 89
all 18046
imp 18047 89
+ 2768 312
= 18049 460
* 2767 1
+ 18051 17
= 18052 460
imp 18053 219
imp 18050 18054
imp 18048 18055
all 18056
all 18057
= 311 3492
imp 18059 89
all 18060
imp 18061 89
+ 3459 127
= 18063 467
* 3458 1
+ 18065 17
= 18066 467
imp 18067 219
imp 18064 18068
imp 18062 18069
all 18070
all 18071
all 18072
all 15075
spec 331 312 2456
spec 18074 142 18075
spec 18073 17 18076
spec 18058 127 18077
spec 18044 1 18078
spec 18031 5 18079
mp 18020 18080 2456
mp 323 18081 2456
mp 320 18082 2456
mp 123 18016 18083
= 2663 676
imp 18085 89
all 18086
imp 18087 89
= 18007 675
= 18010 675
imp 18090 8721
imp 18089 18091
imp 18088 18092
= 3457 2767
imp 18094 89
all 18095
imp 18096 89
+ 677 312
= 18098 692
+ 18038 142
= 18100 692
imp 18101 219
imp 18099 18102
imp 18097 18103
all 18104
= 10089 3458
imp 18106 89
all 18107
imp 18108 89
+ 2768 675
= 18110 460
imp 18111 18054
imp 18109 18112
all 18113
all 18114
spec 18073 127 18076
spec 18115 17 18116
spec 18105 5 18117
spec 18093 1 18118
mp 317 18119 2456
mp 320 18120 2456
mp 323 18121 2456
mp 219 18084 18122
subst 900 5 1 18123 4760
subst 258 1 5 18124 5527
refl 17334
law 18126
subst 18012 5 1 18125 18127
= 1 18025
refl 322
law 18130
subst 18129 322 312 2456 18131
subst 18009 322 17334 18128 18132
subst 18008 312 17334 18133 2456
mp 18001 18006 18134
mp 12194 2456 18135
intro 18136
gen 18137
mp 18000 2456 18138
intro 18139
dne 18140
mp 37 2456 18141
intro 18142
gen 18143
mp 342 2456 18144
intro 18145
dne 18146
intro 18147
mp 355 2456 2456
intro 18149
intro 18150
mp 357 2456 18151
intro 18152
dne 18153
mp 355 18148 18154
intro 18155
mp 357 2456 17411
intro 18157
dne 18158
mp 350 18156 18159
intro 18160
mp 358 18161 2456
intro 18162
mp 343 2456 2456
intro 18164
intro 18165
mp 345 2456 18166
intro 18167
dne 18168
mp 343 18163 18169
intro 18170
intro 17174
intro 18172
mp 345 2456 18173
intro 18174
dne 18175
mp 337 18171 18176
intro 18177
mp 346 18178 2456
intro 18179
intro 18180
gen 18181
gen 18182
gen 18183
gen 18184
mp 364 17998 18185
intro 18186
s 18007
+ 18188 1
= 18189 18007
imp 18190 89
all 18191
imp 18192 89
spec 196 319 2456
+ 18025 1
= 18195 18007
imp 18196 89
all 18197
imp 18198 89
= 18189 18025
imp 18200 89
all 18201
imp 18202 89
+ 7719 312
s 18204
+ 18205 1
+ 8835 142
= 18206 18207
imp 18208 89
all 18209
imp 18210 89
+ 18207 1
= 18212 5
imp 18213 89
all 18214
imp 18215 89
= 18206 5
imp 18217 89
all 18218
imp 18219 89
imp 18216 18220
imp 18211 18221
* 2767 142
+ 18223 675
s 18224
+ 18225 1
= 18226 17
imp 18227 89
all 18228
imp 18229 89
= 18226 5
imp 18231 89
all 18232
imp 18233 89
imp 123 18234
imp 18230 18235
all 18236
s 319
spec 140 18238 2456
spec 18237 322 18239
spec 18222 319 18240
+ 8822 313
+ 18242 1
= 18243 18025
imp 18244 89
all 18245
imp 18246 89
= 18189 18242
imp 18248 89
all 18249
imp 18250 89
+ 7719 676
= 18206 18252
imp 18253 89
all 18254
imp 18255 89
+ 18252 1
= 18257 5
imp 18258 89
all 18259
imp 18260 89
imp 18261 18220
imp 18256 18262
spec 18237 17370 18239
spec 18263 322 18264
+ 8822 310
+ 18266 1
= 18267 18242
imp 18268 89
all 18269
imp 18270 89
= 18189 18266
imp 18272 89
all 18273
imp 18274 89
+ 7719 313
= 18206 18276
imp 18277 89
all 18278
imp 18279 89
+ 18276 1
= 18281 5
imp 18282 89
all 18283
imp 18284 89
imp 18285 18220
imp 18280 18286
+ 318 333
spec 18237 18288 18239
spec 18287 17370 18289
= 18238 18288
= 18188 1
imp 18292 18220
spec 125 18238 2456
spec 18293 18288 18294
= 1 18266
addS 318 127
law 18297
refl 18288
law 18299
subst 18296 18288 18238 18298 18300
mp 18291 18295 18301
mp 18275 18290 18302
= 8823 8822
imp 18304 89
all 18305
imp 18306 89
+ 7719 1
= 18308 7719
imp 18309 89
all 18310
imp 18311 89
+ 7719 5
= 18281 18313
imp 18314 89
all 18315
imp 18316 89
imp 8762 18317
imp 18312 18318
+ 18223 1
= 18320 18223
imp 18321 89
all 18322
imp 18323 89
+ 18223 17
+ 18325 1
+ 18223 5
= 18326 18327
imp 18328 89
all 18329
imp 18330 89
imp 123 18331
imp 18324 18332
all 18333
* 3458 312
+ 18335 1
= 18336 127
imp 18337 89
all 18338
imp 18339 89
+ 18335 17
+ 18341 1
= 18342 150
imp 18343 89
all 18344
imp 18345 89
imp 123 18346
imp 18340 18347
all 18348
all 18349
spec 159 318 2456
spec 18350 318 18351
spec 18334 333 18352
spec 18319 310 18353
spec 107 318 2456
mp 18307 18354 18355
mp 317 18356 2456
mp 18271 18303 18357
mp 18251 18265 18358
+ 2318 1
= 18360 18025
imp 18361 89
all 18362
imp 18363 89
= 18243 2318
imp 18365 89
all 18366
imp 18367 89
= 18257 8835
imp 18369 89
all 18370
imp 18371 89
= 8836 5
imp 18373 89
all 18374
imp 18375 89
imp 18376 18261
imp 18372 18377
+ 18223 2767
+ 18379 1
= 18380 17
imp 18381 89
all 18382
imp 18383 89
= 18380 5
imp 18385 89
all 18386
imp 18387 89
imp 123 18388
imp 18384 18389
all 18390
spec 140 17370 2456
spec 18391 321 18392
spec 18378 322 18393
* 313 183
+ 18395 1
= 18396 2318
imp 18397 89
all 18398
imp 18399 89
= 18243 18395
imp 18401 89
all 18402
imp 18403 89
* 676 333
= 18257 18405
imp 18406 89
all 18407
imp 18408 89
+ 18405 1
= 18410 5
imp 18411 89
all 18412
imp 18413 89
imp 18414 18261
imp 18409 18415
spec 18391 17366 18392
spec 18416 321 18417
= 17370 17366
= 18242 1
imp 18420 18261
spec 125 17370 2456
spec 18421 17366 18422
= 1 18395
mulS 310 5
law 18425
refl 17366
law 18427
subst 18424 17366 17370 18426 18428
mp 18419 18423 18429
mp 18404 18418 18430
= 3457 676
imp 18432 89
all 18433
imp 18434 89
= 18410 677
imp 18436 89
all 18437
imp 18438 89
imp 6524 18439
imp 18435 18440
= 10089 2767
imp 18442 89
all 18443
imp 18444 89
= 10095 2768
imp 18446 89
all 18447
imp 18448 89
imp 123 18449
imp 18445 18450
all 18451
+ 3458 1
= 18453 127
imp 18454 89
all 18455
imp 18456 89
* 3458 17
+ 18458 1
= 18459 163
imp 18460 89
all 18461
imp 18462 89
imp 123 18463
imp 18457 18464
all 18465
all 18466
spec 172 310 2456
spec 18467 310 18468
spec 18452 6 18469
spec 18441 1 18470
spec 107 310 2456
mp 6896 18471 18472
mp 201 18473 2456
mp 18400 18431 18474
mp 18368 18394 18475
= 322 322
spec 18362 17 2456
mp 18477 18478 18131
intro 18479
mp 18364 18476 18480
mp 18247 18359 18481
mp 18203 18241 18482
= 322 319
= 18025 1
imp 18485 18216
spec 125 322 2456
spec 18486 319 18487
= 1 18007
refl 319
law 18490
subst 18489 319 312 2456 18491
subst 18485 312 319 18492 2456
mp 18484 18488 18493
mp 18199 18483 18494
mp 18193 18194 18495
intro 18496
mp 201 18497 10498
intro 18498
dne 18499
intro 18500
intro 18501
intro 18502
gen 18503
gen 18504
gen 18505
gen 18506
gen 18507
gen 18508
mp 332 18187 18509
intro 18510
mp 219 9487 16812
imp 1137 136
spec 125 5 2456
spec 18513 1 18514
subst 258 1 5 2456 5527
mp 119 18515 18516
mp 123 2456 18517
intro 18518
mp 1847 18512 18519
intro 18520
gen 18521
gen 18522
mp 309 18511 18523
intro 18524
spec 295 1 2456
spec 294 51 18526
mp 300 18527 2456
mp 97 18528 13519
intro 18529
gen 18530
mp 302 18525 18531
intro 18532
imp 207 136
imp 967 18534
spec 285 5 2456
spec 18535 1 18536
mp 282 18537 2456
mp 207 18538 2456
mp 123 18016 18539
mp 1860 9490 2456
mp 219 18540 18541
mp 119 2456 18542
intro 18543
subst 119 0 5 9474 2456
intro 18545
= 48 17
imp 18547 89
all 18548
imp 18549 89
spec 291 5 2456
subst 929 1 0 2456 2456
mp 18550 18551 18552
mp 477 18546 18553
subst 258 1 5 18554 5527
mp 119 2456 18555
intro 18556
mp 207 18544 18557
intro 18558
dne 18559
mp 119 2456 18560
intro 18561
subst 1137 0 1 6347 2456
intro 18563
mp 206 18564 9544
mp 119 2456 18565
intro 18566
mp 1860 18562 18567
intro 18568
dne 18569
intro 18570
intro 18571
gen 18572
gen 18573
mp 296 18533 18574
intro 18575
spec 49 1 2456
= 1 14743
refl 48
law 18579
subst 18578 48 5 2456 18580
subst 1137 48 0 18577 18581
mp 477 2456 18582
intro 18583
gen 18584
mp 289 2456 18585
intro 18586
dne 18587
intro 18588
gen 18589
mp 292 18576 18590
intro 18591
= 14505 17
imp 18593 89
all 18594
imp 18595 89
= 128 163
imp 18597 89
all 18598
imp 18599 89
= 143 161
imp 18601 89
all 18602
imp 18603 89
= 162 5
imp 18605 89
all 18606
imp 18607 89
imp 18608 9157
imp 18604 18609
imp 123 16666
imp 16596 18611
all 18612
spec 140 17 2456
spec 18613 70 18614
spec 18610 5 18615
= 143 496
imp 18617 89
all 18618
imp 18619 89
imp 271 18620
spec 277 17 2456
spec 18621 1 18622
mp 271 18623 15241
mp 18600 18616 18624
imp 15642 18608
spec 125 70 2456
spec 18626 5 18627
mp 279 18628 2456
mp 18596 18625 18629
intro 18630
= 163 483
subst 18632 1 0 2456 13445
subst 15642 5367 0 5393 18633
subst 1137 70 0 18634 15655
mp 477 2456 18635
intro 18636
mp 207 18631 18637
mp 132 2456 18638
intro 18639
gen 18640
mp 281 2456 18641
intro 18642
dne 18643
intro 18644
intro 18645
gen 18646
gen 18647
mp 286 18592 18648
intro 18649
+ 13356 1
= 18651 69
imp 18652 89
all 18653
imp 18654 89
= 25 13356
imp 18656 89
all 18657
imp 18658 89
* 127 51
= 128 18660
imp 18661 89
all 18662
imp 18663 89
+ 18660 1
= 18665 5
imp 18666 89
all 18667
imp 18668 89
imp 18669 136
imp 18664 18670
imp 123 9157
imp 16969 18672
all 18673
spec 140 5 2456
spec 18674 10359 18675
spec 18671 59 18676
= 5 10359
spec 18513 10359 18514
= 1 13356
refl 10359
law 18681
subst 18680 10359 5 9030 18682
mp 18678 18679 18683
mp 18659 18677 18684
= 18665 163
imp 18686 89
all 18687
imp 18688 89
imp 271 18689
imp 9230 18690
= 162 496
imp 18692 89
all 18693
imp 18694 89
imp 123 18695
imp 9234 18696
all 18697
spec 9148 5 9149
spec 18698 51 18699
spec 18691 1 18700
mp 9113 18701 9168
mp 271 18702 2456
mp 18655 18685 18703
intro 18704
gen 18705
gen 18706
mp 278 18650 18707
intro 18708
spec 10127 1 10128
mp 251 18710 6344
mp 8984 18711 9029
intro 18712
intro 18713
gen 18714
mp 266 18709 18715
intro 18716
= 236 235
= 235 13838
imp 18719 14238
imp 9117 18720
= 13838 236
imp 18722 1136
imp 16969 18723
all 18724
spec 241 5 2456
spec 18725 17 18726
spec 18721 1 18727
mp 1214 18728 9166
* 127 6
= 1 18730
refl 235
law 18732
subst 18731 235 236 2456 18733
mp 18718 18729 18734
subst 900 5 17 18735 4760
mp 37 2456 18736
intro 18737
= 13838 235
imp 18739 12194
imp 147 18740
* 142 208
= 18742 236
imp 18743 14806
imp 16596 18744
all 18745
spec 241 17 2456
spec 18746 5 18747
spec 18741 1 18748
mp 132 18749 2456
mp 237 18750 2456
mp 37 2456 18751
intro 18752
mp 9153 18738 18753
intro 18754
dne 18755
intro 18756
gen 18757
gen 18758
gen 18759
mp 245 18717 18760
intro 18761
= 10410 0
= 142 143
= 1 5951
refl 6043
law 18766
subst 18765 6043 127 10040 18767
subst 18764 0 1 6347 18768
subst 12261 128 17 2456 18769
intro 18770
= 17372 0
= 5400 0
imp 18773 206
spec 233 64 2456
spec 18774 1 18775
+ 5076 5
= 18777 1
* 5 183
= 1 18779
mulS 1 5
law 18781
refl 10410
law 18783
subst 18780 10410 17372 18782 18784
subst 18778 10410 0 2456 18785
mp 18772 18776 18786
mp 206 18771 18787
intro 18788
+ 18730 10410
+ 18730 0
= 18790 18791
+ 1 18779
= 18793 8629
= 18779 0
imp 18794 18795
* 17 333
+ 1 18797
= 18798 13
= 18797 5
imp 18799 18800
all 18801
spec 46 10410 2456
spec 18802 0 18803
spec 18796 18730 18804
* 142 183
+ 18806 18779
= 18807 1
* 128 6
* 6215 183
= 18810 1
* 17 6
* 127 183
= 18813 1
+ 18806 0
= 1 18815
add0 18730
law 18817
refl 18791
law 18819
subst 18816 18791 18730 18818 18820
= 1 18806
refl 18730
law 18823
subst 18822 18730 18812 2456 18824
subst 18814 18730 18791 18821 18825
* 1 183
= 18810 18827
refl 18809
law 18829
subst 18828 128 17 2456 18830
subst 18811 18812 18791 18826 18831
+ 9853 127
+ 64 18833
+ 1 18834
= 1 18810
* 5145 5140
+ 5 142
* 18838 2567
= 18839 1
+ 1 64
+ 18841 18833
+ 5 5076
+ 18843 1
+ 5 5400
= 18844 18845
spec 23 1 2456
spec 22 64 18847
spec 18846 18833 18848
* 1 5140
* 127 5140
+ 18850 18851
* 5 2567
* 142 2567
+ 18853 18854
= 18855 1
+ 18841 18851
+ 18843 18854
= 18858 18844
= 18854 1
+ 127 9853
spec 5116 9853 5117
+ 18660 163
+ 13388 161
= 18864 1
+ 127 163
+ 142 161
= 18867 143
refl 18866
law 18869
subst 18868 163 9853 9867 18870
= 18864 10016
spec 53 127 2456
refl 18863
law 18874
subst 18872 18660 127 18873 18875
subst 18865 18866 18861 18871 18876
* 142 267
+ 13388 498
= 18878 18879
* 312 8
+ 990 992
= 18881 18882
all 18883
spec 74 127 2456
spec 18884 51 18885
spec 18880 5 18886
subst 18860 18863 18861 18877 18887
subst 18860 18861 18833 18862 18888
refl 18857
law 18890
subst 18859 18851 18833 18889 18891
+ 1 18854
= 18855 18893
= 18853 1
+ 52 64
+ 10359 5076
= 18897 5373
refl 18896
law 18899
subst 18898 52 1 10363 18900
spec 10369 5 10371
subst 18895 18896 18841 18901 18902
refl 18852
law 18904
subst 18894 18850 18841 18903 18905
subst 18856 18857 18842 18892 18906
* 18838 1
+ 59 498
= 18908 18909
spec 80 1 2456
spec 79 127 18911
spec 18910 5140 18912
subst 18840 18852 18842 18907 18913
subst 18840 18842 18835 18849 18914
* 5145 6
* 18838 183
= 18917 18908
refl 18916
law 18919
subst 18918 6 5140 5196 18920
spec 5116 1 5117
subst 18828 128 5145 18922 18830
subst 18811 18916 18837 18921 18923
subst 18811 18837 18835 18915 18924
subst 18836 18809 18835 18925 18830
+ 18833 18841
+ 1270 142
+ 18928 18843
= 18929 1
+ 64 127
+ 1 18931
+ 9853 18932
+ 5076 142
+ 5 18934
+ 1270 18935
= 18936 1
+ 9853 18931
+ 1 18938
+ 1270 18934
+ 5 18940
= 18941 8
+ 1270 5400
+ 5076 9858
= 18943 18944
+ 13551 8
+ 13551 1
+ 5 18947
= 18946 18948
all 18949
spec 34 9853 2456
spec 18950 64 18951
spec 18945 127 18952
refl 18939
law 18954
subst 18942 18938 18834 18953 18955
+ 1270 8
+ 5 9858
= 18957 18958
spec 18950 1 18951
spec 18959 18931 18960
subst 18937 18939 18835 18956 18961
+ 127 18841
+ 9853 18963
+ 142 18843
+ 1270 18965
= 18966 9858
= 18965 1
+ 127 64
+ 1 18969
+ 142 5076
+ 5 18971
= 18972 8
spec 5116 64 5117
refl 18970
law 18975
subst 18973 18969 18931 18974 18976
+ 312 8
+ 5 6265
= 18978 18979
all 18980
spec 34 127 2456
spec 18981 1 18982
spec 5109 64 18983
subst 18968 18970 18932 18977 18984
refl 18964
law 18986
subst 18967 18963 18932 18985 18987
+ 18928 1
+ 1270 143
= 18989 18990
+ 13551 5
+ 18992 1
= 18993 18946
all 18994
spec 23 9853 2456
spec 18995 127 18996
spec 18991 18841 18997
subst 18930 18964 18933 18988 18998
subst 18930 18933 18835 18962 18999
+ 18833 10410
+ 18928 18779
= 19002 18989
= 18779 1
= 18779 59
subst 19005 6 5140 5196 18784
subst 19004 18850 18841 18903 19006
refl 19001
law 19008
subst 19003 10410 18841 19007 19009
= 18807 18793
= 18806 1
= 18806 498
subst 19013 6 5140 5196 18824
subst 19012 18851 18833 18889 19014
refl 18790
law 19016
subst 19011 18730 18833 19015 19017
subst 18808 19001 18927 19010 19018
subst 18808 18927 18835 19000 19019
subst 18808 18835 18809 18926 19020
subst 18808 18809 18791 18832 19021
mp 18792 18805 19022
mp 18763 18789 19023
mp 12194 2456 19024
intro 19025
gen 19026
mp 131 2456 19027
intro 19028
dne 19029
intro 19030
intro 19031
gen 19032
gen 19033
gen 19034
mp 242 18762 19035
intro 19036
+ 5 208
= 19038 0
= 208 0
imp 19039 19040
imp 232 19041
all 19042
= 8629 0
imp 19044 5313
ind 232
mp 19045 19046 5338
= 9 0
nz 8
law 19049
s 18
= 19051 1
+ 17 6
= 1 19053
addS 5 1
law 19055
refl 19038
law 19057
subst 19054 19038 9 19056 19058
subst 19052 19038 0 2456 19059
mp 19048 19050 19060
intro 19061
dne 19062
intro 19063
intro 19064
gen 19065
mp 19043 19047 19066
gen 19067
mp 234 19037 19068
intro 19069
spec 6537 1 6538
spec 8095 5 19071
spec 7366 1 7367
mp 123 19073 2456
mp 202 19074 2456
mp 201 19072 19075
mp 219 19076 2456
mp 6511 6512 19077
intro 19078
dne 19079
intro 19080
intro 19081
gen 19082
gen 19083
mp 230 19070 19084
intro 19085
mp 207 17431 2456
spec 1818 1 2456
+ 310 5
= 19089 1
= 1 148
refl 150
law 19092
subst 19091 150 17 2456 19093
subst 877 17 150 19094 7525
= 19089 143
+ 51 5145
+ 127 208
+ 142 6
= 1 19099
= 19099 1
+ 127 267
+ 142 5140
= 19103 1
+ 51 128
+ 51 6215
= 19106 267
refl 19105
law 19108
subst 19107 128 5145 18922 19109
+ 142 267
+ 51 143
= 19111 19112
spec 18981 51 18982
spec 19113 1 19114
subst 19104 19105 19097 19110 19115
= 19099 143
refl 19098
law 19118
subst 19117 208 267 9717 19119
subst 19101 19102 19097 19116 19120
subst 19100 19098 19097 19121 19119
+ 10002 1
+ 10004 5
= 19124 1
+ 10004 1
= 19126 19112
spec 8501 127 8502
spec 19127 1 19128
subst 19125 19105 19097 19110 19129
= 19089 13
refl 443
law 19132
subst 19131 333 10002 10050 19133
subst 19090 19123 19097 19130 19134
subst 19090 19097 19098 19122 19135
subst 19096 208 5 17131 19136
subst 19090 150 17 19095 19137
mp 8090 19088 19138
intro 19139
mp 1820 2456 19140
intro 19141
gen 19142
mp 211 19087 19143
intro 19144
dne 19145
mp 8093 2456 19146
intro 19147
= 127 128
= 1 6043
add0 17
law 19151
refl 5182
law 19153
subst 19150 5182 17 19152 19154
subst 19149 0 1 6347 19155
subst 7449 25 5 2456 19156
mp 37 2456 19157
intro 19158
dne 19159
mp 8093 2456 19160
intro 19161
mp 207 19148 19162
intro 19163
dne 19164
mp 8093 2456 19165
intro 19166
gen 19167
mp 122 2456 19168
intro 19169
dne 19170
intro 19171
intro 19172
gen 19173
gen 19174
mp 226 19086 19175
intro 19176
= 8 183
imp 19178 89
all 19179
imp 19180 89
imp 1746 19181
all 19182
imp 221 19183
all 19184
imp 112 89
imp 19186 827
all 19187
ind 221
mp 112 2456 8991
intro 19190
dne 19191
intro 19192
gen 19193
mp 19188 19189 19194
= 8 310
imp 19196 89
all 19197
imp 19198 89
spec 190 1 2456
spec 189 17 19200
spec 9163 1 2456
imp 9157 15005
spec 190 17 2456
spec 19203 1 19204
mp 136 19205 2456
subst 6534 208 5 17131 19206
mp 8093 2456 19207
intro 19208
mp 9598 19202 19209
mp 8721 19201 19210
subst 19199 208 5 17131 19211
mp 14119 2456 19212
intro 19213
gen 19214
mp 211 19087 19215
intro 19216
dne 19217
mp 19181 2456 19218
intro 19219
spec 112 6 2456
subst 10268 0 1 6347 19221
mp 19181 2456 19222
intro 19223
mp 207 19220 19224
intro 19225
dne 19226
intro 19227
gen 19228
intro 19229
gen 19230
mp 19185 19195 19231
mp 222 19177 19232
intro 19233
imp 19040 89
= 6 208
imp 19236 89
all 19237
imp 19238 89
imp 19235 19239
imp 213 19240
all 19241
imp 5313 89
= 0 208
imp 19244 89
all 19245
imp 19246 89
imp 19243 19247
ind 213
mp 5313 2456 4927
intro 19250
dne 19251
intro 19252
mp 19248 19249 19253
= 208 208
spec 19237 1 2456
refl 208
law 19257
mp 19255 19256 19258
intro 19259
intro 19260
intro 19261
gen 19262
mp 19242 19254 19263
mp 214 19234 19264
intro 19265
mp 201 19072 2456
spec 125 1 2456
spec 124 5 19268
mp 258 19269 5531
mp 219 19267 19270
mp 6511 6512 19271
intro 19272
intro 19273
gen 19274
gen 19275
mp 205 19266 19276
intro 19277
nz 1
law 19279
= 19038 5180
+ 1 6
= 19282 8629
= 6 0
imp 19283 19284
+ 1 183
= 19286 13
= 183 5
imp 19287 19288
all 19289
spec 46 208 2456
spec 19290 0 19291
spec 19285 5 19292
= 19053 1
+ 183 5
= 19295 1
subst 19296 5 5180 6065 2456
+ 51 13
= 1 19295
+ 2567 5
= 19300 1
+ 51 18
= 19302 267
refl 8499
law 19304
subst 19303 8 13 16546 19305
+ 2567 1
+ 51 25
= 19307 19308
spec 8501 5 8502
spec 19309 1 19310
subst 19301 8499 19298 19306 19311
= 19295 13
refl 7
law 19314
subst 19313 6 5140 5196 19315
subst 19296 8498 19298 19312 19316
subst 19299 7 19298 19317 19315
+ 5 267
+ 17 5140
= 19320 1
+ 17 267
= 19322 19308
+ 127 8
+ 5 128
= 19324 19325
all 19326
spec 34 5 2456
spec 19327 51 19328
spec 19323 1 19329
subst 19321 8499 19298 19306 19330
= 19053 25
subst 19332 208 267 9717 19058
subst 19294 19319 19298 19331 19333
subst 19294 19298 7 19318 19334
subst 19294 7 5180 19297 19335
mp 19281 19293 19336
mp 19040 19280 19337
mp 89 2456 19338
intro 19339
gen 19340
mp 194 2456 19341
intro 19342
dne 19343
intro 19344
gen 19345
mp 197 19278 19346
intro 19347
spec 8933 1 2456
+ 333 5
= 19350 208
= 1 150
refl 25
law 19353
subst 19352 25 5 2456 19354
subst 900 5 25 19355 4760
= 19350 1
+ 51 42
s 25
s 150
= 1 19360
= 19360 1
+ 42 51
+ 16084 51
= 19364 1
+ 1 2567
= 19319 8499
spec 34 1 2456
spec 33 51 19368
spec 19367 17 19369
+ 1 5177
+ 5 10031
= 19372 8
spec 5146 51 5147
refl 19371
law 19375
subst 19373 5177 2567 19374 19376
+ 16084 1
= 19378 19325
spec 22 17 18847
spec 19379 51 19380
subst 19365 19371 19366 19377 19381
subst 19365 19366 19358 19370 19382
s 42
= 1 19364
+ 42 0
s 19386
+ 16084 0
s 19388
= 19389 208
add0 42
law 19391
refl 19387
law 19393
subst 19390 19386 42 19392 19394
addS 42 0
law 19396
subst 19365 19387 19384 19395 19397
refl 19363
law 19399
subst 19385 19363 19384 19398 19400
= 19360 208
refl 19359
law 19403
subst 19402 25 42 16119 19404
subst 19362 19384 19363 19401 19405
subst 19362 19363 19358 19383 19406
subst 19361 19359 19358 19407 19404
+ 10002 5
= 19409 1
+ 51 150
= 19411 267
refl 19308
law 19413
subst 19412 25 42 16119 19414
= 19123 19105
spec 8501 17 8502
spec 19416 1 19417
subst 19410 19308 19358 19415 19418
= 19350 13
= 333 1
= 1 10031
= 10031 1
= 10036 208
refl 5183
law 19425
subst 19424 5182 17 19152 19426
addS 17 0
law 19428
subst 19423 5183 183 19427 19429
refl 5177
law 19431
subst 19422 5177 183 19430 19432
subst 19421 5177 2567 19374 19433
refl 184
law 19435
subst 19420 183 2567 19434 19436
subst 19357 19307 19358 19419 19437
subst 19357 19358 19359 19408 19438
subst 19351 25 5 19356 19439
mp 185 19349 19440
intro 19441
mp 8935 2456 19442
intro 19443
gen 19444
mp 122 2456 19445
intro 19446
dne 19447
intro 19448
gen 19449
gen 19450
mp 191 19348 19451
intro 19452
spec 145 1 2456
+ 128 5
= 19455 18
= 6216 128
= 6215 127
imp 19457 19458
+ 1506 1
= 19460 8
= 1506 5
imp 19461 19462
all 19463
spec 40 128 2456
spec 19464 17 19465
spec 19459 5 19466
+ 6215 17
= 19468 1
+ 1 16084
+ 148 5
= 1 19471
= 19471 1
+ 1486 5
= 19474 1
+ 5 5145
spec 19327 1 19328
spec 32 127 19477
+ 17 6215
= 19479 25
refl 19325
law 19481
subst 19480 128 5145 18922 19482
+ 1486 1
+ 17 143
= 19484 19485
= 174 19324
all 19487
spec 23 5 2456
spec 19488 127 19489
spec 19486 1 19490
subst 19475 19325 19476 19483 19491
subst 19475 19476 19470 19478 19492
= 19471 13
refl 174
law 19495
subst 19494 150 16084 16405 19496
subst 19473 19378 19470 19493 19497
subst 19472 174 19470 19498 19496
+ 5145 5
+ 18838 17
= 19501 1
+ 1 150
+ 5 148
= 19504 8
refl 19503
law 19506
subst 19505 150 16084 16405 19507
+ 18838 1
= 19509 5108
spec 22 127 18847
spec 19510 5 19511
subst 19502 19503 19470 19508 19512
= 19468 42
refl 19455
law 19515
subst 19514 128 5145 18922 19516
subst 19469 19500 19470 19513 19517
subst 19469 19470 174 19499 19518
subst 19469 174 18 2456 19519
mp 19456 19467 19520
mp 129 19454 19521
intro 19522
mp 147 2456 19523
intro 19524
gen 19525
mp 177 2456 19526
intro 19527
dne 19528
intro 19529
gen 19530
gen 19531
gen 19532
mp 182 19453 19533
intro 19534
= 9945 161
imp 19536 89
all 19537
imp 19538 89
= 9957 9786
imp 19540 89
all 19541
imp 19542 89
+ 9853 498
+ 9786 19544
= 19545 161
spec 19541 19544 2456
+ 1270 64
+ 5221 19548
= 19549 5089
= 1 5005
refl 16587
law 19552
subst 19551 16587 142 2456 19553
subst 4705 142 16587 19554 5094
* 5005 5
+ 1270 19556
+ 5221 19557
* 5005 1
= 19558 19559
= 1 6215
refl 128
law 19562
subst 19561 128 17 2456 19563
subst 877 17 128 19564 7525
= 19558 1
+ 9853 13551
+ 6186 19567
+ 64 19568
* 16587 128
* 5005 6215
= 1 19571
= 19571 1
+ 5 312
* 19574 5145
+ 17 675
* 19576 18838
= 19577 1
+ 64 9853
+ 6186 13551
+ 19579 19580
+ 5076 1270
+ 6192 13561
+ 19582 19583
= 19584 1
+ 9853 19580
+ 64 19586
+ 1270 19583
+ 5076 19588
= 19589 5400
+ 1270 6197
+ 6192 9858
= 19591 19592
spec 18950 6186 18951
spec 19593 13551 19594
refl 19587
law 19596
subst 19590 19586 19568 19595 19597
+ 19582 1
= 19599 18944
+ 1275 5
+ 19601 1
+ 1275 8
= 19602 19603
all 19604
spec 23 64 2456
spec 19605 9853 19606
spec 19600 19580 19607
subst 19585 19587 19569 19598 19608
* 5 5145
* 312 5145
+ 19610 19611
* 17 18838
* 675 18838
+ 19613 19614
= 19615 1
+ 19579 19611
+ 19582 19614
= 19618 19599
= 19614 1
+ 992 9786
+ 1407 5221
= 19622 1
+ 6186 9786
+ 6192 5221
= 19625 6197
spec 6226 127 6227
refl 19624
law 19628
subst 19626 9786 13551 19627 19629
+ 1 5221
= 19622 19631
refl 19621
law 19633
subst 19632 992 6186 6228 19634
subst 19623 19624 19580 19630 19635
* 675 8
+ 1407 1409
= 19637 19638
spec 16859 1 16860
spec 19639 127 19640
subst 19620 19621 19580 19636 19641
refl 19617
law 19643
subst 19619 19611 19580 19642 19644
+ 1 19614
= 19615 19646
= 19613 1
+ 59 9853
+ 69 1270
= 19650 9859
refl 19649
law 19652
subst 19651 59 64 9002 19653
* 127 8
+ 163 483
= 19655 19656
all 19657
spec 74 5 2456
spec 19658 1 19659
spec 72 127 19660
subst 19648 19649 19579 19654 19661
refl 19612
law 19663
subst 19647 19610 19579 19662 19664
subst 19616 19617 19581 19645 19665
* 19576 1
+ 70 1409
= 19667 19668
* 150 1
+ 483 59
= 19670 19671
all 19672
spec 80 5 2456
spec 19673 312 19674
spec 19669 5145 19675
subst 19578 19612 19581 19666 19676
subst 19578 19581 19569 19609 19677
* 19574 128
* 19576 6215
= 19680 19667
refl 19679
law 19682
subst 19681 128 5145 18922 19683
* 1 6215
= 19571 19685
spec 16188 5 16189
refl 19570
law 19688
subst 19686 16587 19574 19687 19689
subst 19573 19679 19575 19684 19690
subst 19573 19575 19569 19678 19691
subst 19572 19570 19569 19692 19689
+ 6186 9853
+ 64 19694
+ 13551 19695
+ 6192 1270
+ 5076 19697
+ 13561 19698
= 19699 1
+ 13551 19694
+ 64 19701
+ 13561 19697
+ 5076 19703
= 19704 5400
= 19703 1
+ 13551 9853
+ 6186 19707
+ 13561 1270
+ 6192 19709
= 19710 6197
+ 13561 1
+ 1 13561
= 19712 19713
spec 15 13551 2456
spec 19714 9853 19715
refl 19708
law 19717
subst 19711 19707 19567 19716 19718
+ 13561 6197
+ 6192 19712
= 19720 19721
+ 13659 8
+ 13659 1
+ 5 19724
= 19723 19725
all 19726
spec 34 13551 2456
spec 19727 6186 19728
spec 19722 9853 19729
subst 19706 19708 19568 19719 19730
refl 19702
law 19732
subst 19705 19701 19568 19731 19733
+ 13561 5400
+ 5076 19712
= 19735 19736
spec 19727 64 19728
spec 19737 19694 19738
subst 19700 19702 19569 19734 19739
* 16587 1
+ 9853 19741
+ 13551 19742
+ 13561 19557
= 19744 19712
= 19557 1
+ 64 6186
+ 9853 19747
+ 5076 6192
+ 1270 19749
= 19750 1
+ 9853 6186
+ 64 19752
+ 1270 6192
+ 5076 19754
= 19755 5400
spec 9860 6186 9861
refl 19753
law 19758
subst 19756 19752 19694 19757 19759
spec 18945 6186 18952
subst 19751 19753 19695 19760 19761
= 19557 9858
= 19556 1
* 19574 1
* 19576 5
= 19766 1
+ 59 992
+ 69 1407
= 19769 1
+ 64 992
+ 5076 1407
= 19772 5400
refl 19771
law 19774
subst 19773 992 6186 6228 19775
= 19769 16828
refl 19768
law 19778
subst 19777 59 64 9002 19779
subst 19770 19771 19747 19776 19780
spec 19669 1 19675
subst 19767 19768 19747 19781 19782
= 19556 64
refl 19741
law 19785
subst 19784 16587 19574 19687 19786
subst 19764 19765 19747 19783 19787
refl 19742
law 19789
subst 19763 19741 19747 19788 19790
subst 19746 19748 19695 19762 19791
refl 19743
law 19793
subst 19745 19742 19695 19792 19794
+ 1 19557
= 19558 19796
+ 9786 19742
refl 19798
law 19799
subst 19797 9786 13551 19627 19800
subst 19566 19743 19696 19795 19801
subst 19566 19696 19569 19740 19802
subst 19566 19569 19570 19693 19803
subst 19560 128 17 19565 19804
subst 19550 16587 142 19555 19805
mp 19546 19547 19806
intro 19807
mp 19543 2456 19808
intro 19809
gen 19810
mp 131 2456 19811
intro 19812
dne 19813
mp 19539 2456 19814
intro 19815
gen 19816
mp 146 2456 19817
intro 19818
dne 19819
intro 19820
intro 19821
gen 19822
gen 19823
gen 19824
gen 19825
mp 173 19535 19826
intro 19827
+ 312 127
+ 19829 1
= 19830 148
imp 19831 89
all 19832
imp 19833 89
+ 675 142
+ 19835 1
= 19836 19829
imp 19837 89
all 19838
imp 19839 89
+ 19829 8
= 19841 148
spec 19838 8 2456
+ 19835 18
= 19844 5145
+ 5005 1
= 19844 19846
= 19844 1
+ 5 6148
+ 1 19849
+ 16587 128
+ 5005 6215
= 1 19852
= 19852 1
+ 19574 5145
+ 19576 18838
= 19856 1
+ 1 6148
+ 5 19858
spec 32 6148 19477
+ 312 5145
+ 5 19861
+ 675 18838
+ 17 19863
= 19864 25
= 19863 1
+ 1 19829
+ 5 19835
= 19868 8
spec 16188 127 16189
refl 19867
law 19871
subst 19869 19829 6148 19870 19872
+ 692 8
+ 5 7110
= 19874 19875
all 19876
spec 34 312 2456
spec 19877 1 19878
spec 16075 127 19879
subst 19866 19867 19858 19873 19880
refl 19862
law 19882
subst 19865 19861 19858 19881 19883
+ 19576 1
+ 17 7105
= 19885 19886
spec 19488 312 19489
spec 19887 5145 19888
subst 19857 19862 19859 19884 19889
subst 19857 19859 19850 19860 19890
+ 19574 128
+ 19576 6215
= 19893 19885
refl 19892
law 19895
subst 19894 128 5145 18922 19896
+ 1 6215
= 19852 19898
refl 19851
law 19900
subst 19899 16587 19574 19687 19901
subst 19854 19892 19855 19897 19902
subst 19854 19855 19850 19891 19903
subst 19853 19851 19850 19904 19901
+ 6148 13
+ 6159 16524
= 19907 1
+ 1 19574
+ 127 19909
+ 5 19576
+ 142 19911
= 19912 1
+ 127 19574
+ 1 19914
+ 142 19576
+ 5 19916
= 19917 8
+ 142 25
= 19919 19485
spec 18981 5 18982
spec 19920 312 19921
refl 19915
law 19923
subst 19918 19914 19849 19922 19924
spec 5109 19574 18983
subst 19913 19915 19850 19925 19926
+ 312 13
+ 127 19928
+ 675 16524
+ 142 19930
= 19931 143
= 19930 1
+ 1 16587
+ 5 5005
= 19935 8
refl 19934
law 19937
subst 19936 16587 19574 19687 19938
spec 16075 5 19879
subst 19933 19934 19909 19939 19940
refl 19929
law 19942
subst 19932 19928 19909 19941 19943
+ 6159 1
+ 142 7105
= 19945 19946
= 16588 18978
all 19948
spec 23 127 2456
spec 19949 312 19950
spec 19947 13 19951
subst 19908 19929 19910 19944 19952
subst 19908 19910 19850 19927 19953
+ 6148 8
+ 6159 18
= 19956 19945
refl 19955
law 19958
subst 19957 8 13 16546 19959
+ 1 18
= 19844 19961
refl 19841
law 19963
subst 19962 19829 6148 19870 19964
subst 19848 19955 19906 19960 19965
subst 19848 19906 19850 19954 19966
subst 19848 19850 19851 19905 19967
subst 19847 128 17 19565 19968
subst 19845 16587 142 19555 19969
mp 19842 19843 19970
intro 19971
mp 19840 2456 19972
intro 19973
gen 19974
mp 131 2456 19975
intro 19976
dne 19977
mp 19834 2456 19978
intro 19979
gen 19980
mp 146 2456 19981
intro 19982
dne 19983
intro 19984
intro 19985
gen 19986
gen 19987
gen 19988
gen 19989
mp 160 19828 19990
intro 19991
= 5107 17
spec 9136 8 2456
+ 312 18
= 19995 1
= 19995 13
= 1 1506
refl 6215
law 19999
subst 19998 6215 127 2456 20000
subst 2220 127 6215 20001 5220
+ 1 18838
+ 1506 5
= 1 20004
= 20004 1
+ 12501 5
= 20007 1
+ 5 5115
spec 32 142 19477
+ 17 16587
= 20011 25
spec 6267 1 6268
refl 5108
law 20014
subst 20012 143 5115 20013 20015
+ 12501 1
+ 17 6265
= 20017 20018
spec 19488 142 19489
spec 20019 1 20020
subst 20008 5108 20009 20016 20021
subst 20008 20009 20003 20010 20022
= 20004 13
spec 6267 5 6268
refl 6216
law 20026
subst 20024 6215 18838 20025 20027
subst 20006 19509 20003 20023 20028
subst 20005 6216 20003 20029 20027
+ 142 13
+ 312 16524
= 20032 1
+ 5 1506
= 20034 8
refl 19898
law 20036
subst 20035 6215 18838 20025 20037
spec 16076 1 16077
spec 18980 5 20039
subst 20033 19898 20003 20038 20040
= 19995 6265
refl 5107
law 20043
subst 20042 8 13 16546 20044
subst 19996 20031 20003 20041 20045
subst 19996 20003 6216 20030 20046
subst 19997 6215 127 20002 20047
subst 19996 128 17 19565 20048
mp 19993 19994 20049
intro 20050
mp 9138 2456 20051
intro 20052
gen 20053
mp 131 2456 20054
intro 20055
dne 20056
mp 16969 2456 20057
intro 20058
gen 20059
mp 131 2456 20060
intro 20061
dne 20062
intro 20063
intro 20064
gen 20065
gen 20066
gen 20067
mp 141 19992 20068
intro 20069
= 5180 1
spec 121 0 2456
= 5182 1
subst 20073 5 1 2456 5186
mp 20071 20072 20074
intro 20075
intro 20076
gen 20077
gen 20078
mp 126 20070 20079
intro 20080
= 8545 208
spec 115 51 2456
= 1 6
subst 20084 208 267 9717 19258
subst 9695 267 208 20085 9693
mp 20082 20083 20086
intro 20087
gen 20088
mp 118 20081 20089
intro 20090
spec 110 1 2456
mp 3 20092 14742
intro 20093
gen 20094
mp 113 20091 20095
intro 20096
= 8629 1
spec 105 0 2456
mp 20098 20099 9699
intro 20100
gen 20101
mp 108 20097 20102
intro 20103
* 1 0
= 20105 0
spec 100 0 2456
mul0 1
law 20108
mp 20106 20107 20109
intro 20110
gen 20111
mp 103 20104 20112
intro 20113
spec 95 1 2456
mp 56 20115 9710
intro 20116
gen 20117
mp 98 20114 20118
intro 20119
spec 90 51 2456
mp 53 20121 10363
intro 20122
gen 20123
mp 93 20120 20124
intro 20125
* 69 208
* 17 236
= 20127 20128
imp 84 20129
all 20130
* 59 0
* 5 20105
= 20132 20133
ind 84
* 69 0
= 20136 1
= 5367 70
= 1 15283
refl 20105
law 20140
subst 20139 20105 0 20109 20141
refl 15283
law 20143
subst 20138 0 20105 20142 20144
= 1 5367
mul0 5
law 20147
subst 20146 15283 0 20148 20144
subst 4918 15283 20133 20145 20149
mul0 59
law 20151
subst 20137 0 20133 20150 20152
mp 20134 20135 20153
* 1089 6
= 20155 1
+ 82 69
* 1089 5
+ 20158 1089
= 20159 1
+ 83 69
* 127 69
+ 20162 1089
= 20163 1
+ 59 5
* 17 20165
+ 69 17
* 127 20167
= 20168 483
= 1 18812
mulS 5 1
law 20171
refl 236
law 20173
subst 20170 236 20165 20172 20174
refl 20166
law 20176
subst 20169 20165 236 20175 20177
= 1 20168
* 127 863
+ 20162 483
= 20180 20181
* 142 8
+ 496 498
= 20183 20184
all 20185
spec 74 17 2456
spec 20186 59 20187
spec 20182 5 20188
subst 20179 20166 20161 20189 20177
subst 20164 20166 20128 20178 20190
+ 1 1089
= 20159 20192
refl 20157
law 20194
subst 20193 82 83 2456 20195
subst 20160 20161 20128 20191 20196
mulS 69 1
law 20198
subst 20156 20157 20128 20197 20199
intro 20200
gen 20201
mp 20131 20154 20202
gen 20203
gen 20204
mp 87 20126 20205
intro 20206
* 2168 5
= 20208 1
* 1 18
* 5 2168
= 20211 1
+ 8999 64
+ 9853 5076
= 20214 1
+ 70 64
+ 163 5076
= 20217 14505
spec 66 1 2456
spec 65 5 20219
refl 20216
law 20221
subst 20218 64 59 20220 20222
= 20214 5373
spec 65 17 20219
refl 20213
law 20226
subst 20224 8999 70 20225 20227
subst 20215 20216 77 20223 20228
* 5 128
+ 9853 59
= 20230 20231
spec 73 17 10370
spec 20232 5 20233
subst 20212 20213 77 20229 20234
* 2168 1
* 1 2168
= 20236 20237
spec 66 18 2456
spec 20238 1 20239
subst 20209 20210 77 20235 20240
gen 20241
gen 20242
gen 20243
mp 81 20207 20244
intro 20245
* 17 19038
+ 69 235
= 20247 20248
imp 72 20249
all 20250
* 5 8629
+ 59 15283
= 20252 20253
ind 72
* 17 5180
= 20256 1
= 69 1
+ 59 0
+ 69 0
= 20260 863
refl 20259
law 20262
subst 20261 0 15283 20149 20263
= 1 20260
add0 59
law 20266
subst 20265 20259 59 20267 20263
subst 20258 20259 20253 20264 20268
= 20256 70
refl 20252
law 20271
subst 20270 8629 1 9699 20272
subst 20257 59 20253 20269 20273
mp 20254 20255 20274
* 127 19053
= 20276 1
* 17 9
* 127 19051
= 20279 1
+ 68 17
* 127 18
+ 20282 127
= 20283 1
+ 71 17
+ 1089 163
+ 20286 127
= 20287 1
+ 70 17
+ 69 20289
+ 163 127
+ 1089 20291
= 20292 1090
mulS 17 1
law 20294
subst 18731 235 20289 20295 18733
refl 20290
law 20297
subst 20293 20289 235 20296 20298
+ 20286 1
+ 1089 14505
= 20300 20301
+ 14791 1
+ 1121 8
= 20303 20304
all 20305
spec 23 69 2456
spec 20306 70 20307
spec 20302 17 20308
subst 20288 20290 20248 20299 20309
= 20283 5145
refl 20281
law 20312
subst 20311 68 71 2456 20313
subst 20284 20285 20248 20310 20314
mulS 17 8
law 20316
subst 20280 20281 20248 20315 20317
= 20276 483
refl 20247
law 20320
subst 20319 19038 9 19056 20321
subst 20277 20278 20248 20318 20322
intro 20323
gen 20324
mp 20251 20275 20325
gen 20326
gen 20327
mp 75 20246 20328
intro 20329
* 208 5
= 236 20331
imp 65 20332
all 20333
= 20105 48
ind 65
= 15283 1
subst 18578 48 0 18577 18580
subst 20337 0 48 20338 20109
mp 20335 20336 20339
= 18812 1
= 20167 1
+ 64 5
= 1 5138
spec 62 1 2456
spec 61 5 20345
refl 20331
law 20347
subst 20344 20331 20343 20346 20348
= 20167 42
refl 20165
law 20351
subst 20350 59 64 2456 20352
subst 20342 20343 20331 20349 20353
subst 20341 20165 20331 20354 20172
intro 20355
gen 20356
mp 20334 20340 20357
gen 20358
mp 67 20330 20359
intro 20360
* 6 208
+ 236 208
= 20362 20363
imp 61 20364
all 20365
+ 20105 0
= 17257 20367
ind 61
= 17261 1
+ 15283 0
= 1 20371
add0 20105
law 20373
refl 20367
law 20375
subst 20372 20367 20105 20374 20376
subst 4918 20105 20367 20377 20142
subst 20370 0 20367 20378 17265
mp 20368 20369 20379
* 183 6
= 20381 1
+ 15046 183
= 20383 1
+ 60 6
+ 69 5
+ 20386 183
= 20387 1
+ 60 5
s 20389
+ 20386 17
s 20391
= 20392 1
+ 20165 1
s 20394
+ 20167 5
s 20396
= 20397 1
+ 20165 208
+ 20167 6
= 20400 19282
refl 20399
law 20402
subst 20401 20165 236 20175 20403
= 1 20400
addS 20165 1
law 20406
subst 20405 20399 20395 20407 20403
subst 20398 20399 20363 20404 20408
= 20392 208
+ 20386 1
+ 863 5
= 20411 20412
+ 5358 1
+ 1090 5
= 20414 20415
all 20416
spec 29 59 2456
spec 20417 1 20418
spec 20413 5 20419
refl 20390
law 20421
subst 20410 20389 20394 20420 20422
subst 20393 20395 20363 20409 20423
addS 60 5
law 20425
subst 20388 20390 20363 20424 20426
= 20383 19286
subst 20428 58 60 2456 17382
subst 20384 20385 20363 20427 20429
mulS 6 1
law 20431
subst 20382 17380 20363 20430 20432
intro 20433
gen 20434
mp 20366 20380 20435
gen 20436
mp 63 20361 20437
intro 20438
* 51 208
= 20440 208
imp 56 20441
all 20442
* 51 0
= 20444 0
ind 56
mul0 51
law 20447
mp 20445 20446 20448
* 51 6
= 20450 1
+ 55 51
+ 428 51
= 20453 1
+ 55 0
s 20455
+ 428 0
s 20457
= 20458 1
subst 9709 55 1 2456 9712
= 20458 208
add0 55
law 20462
refl 20456
law 20464
subst 20461 20455 55 20463 20465
subst 20459 9682 208 20460 20466
addS 55 0
law 20468
subst 20454 20456 208 20467 20469
mulS 51 1
law 20471
subst 20451 20452 208 20470 20472
intro 20473
gen 20474
mp 20443 20449 20475
mp 57 20439 20476
intro 20477
= 10359 1
+ 20105 1
+ 15283 5
= 20481 1
= 20481 13
refl 20480
law 20484
subst 20483 20105 0 20109 20485
subst 20482 2 1 14742 20486
mulS 1 0
law 20488
subst 20479 20480 1 20487 20489
gen 20490
mp 54 20478 20491
intro 20492
* 0 208
= 20494 0
imp 49 20495
all 20496
= 1732 0
ind 49
mp 20498 20499 10516
* 0 6
= 20501 1
+ 48 0
+ 14743 0
= 20504 1
add0 48
law 20506
subst 20505 48 0 2456 20507
mulS 0 1
law 20509
subst 20502 20503 0 20508 20510
intro 20511
gen 20512
mp 20497 20500 20513
mp 50 20493 20514
intro 20515
= 128 25
imp 20517 12194
= 143 8
imp 20519 14806
all 20520
spec 40 17 2456
spec 20521 5 20522
spec 20518 1 20523
= 150 1
= 16084 1
spec 14 5 9692
subst 20526 13 8 20527 2456
subst 20525 42 8 20528 16119
mp 36 20524 20529
intro 20530
gen 20531
gen 20532
gen 20533
mp 47 20516 20534
intro 20535
+ 17 208
= 20537 19038
imp 20538 37
imp 38 20539
all 20540
= 5180 8629
imp 20542 119
ind 38
subst 20073 8629 1 9699 2456
subst 1137 5180 1 20545 6065
intro 20546
mp 20543 20544 20547
= 19359 9
inj 25 8
law 20550
+ 127 6
= 20552 1
subst 20553 19038 9 19056 2456
= 1 20552
addS 17 1
law 20556
refl 20537
law 20558
subst 20555 20537 19359 20557 20559
subst 19362 20537 9 20554 20560
mp 20549 20551 20561
mp 36 2456 20562
intro 20563
intro 20564
gen 20565
mp 20541 20548 20566
gen 20567
gen 20568
mp 41 20536 20569
intro 20570
+ 127 18
= 20572 1
+ 2168 5
= 20574 1
+ 16524 1
+ 1488 1
+ 17 128
= 20577 20578
spec 19488 17 19489
spec 20579 1 20580
= 20574 13
spec 5146 5 5147
refl 19
law 20584
subst 20582 18 16524 20583 20585
subst 20575 20576 31 20581 20586
= 1 20574
+ 2168 1
+ 127 25
= 20589 20590
spec 6218 5 6219
spec 20591 1 20592
subst 20588 19 20 20593 20585
subst 20573 19 31 20587 20594
gen 20595
gen 20596
gen 20597
mp 35 20571 20598
intro 20599
+ 17 13
+ 150 17
= 1 20602
spec 6218 1 6219
spec 19487 5 20604
refl 26
law 20606
subst 20603 26 20601 20605 20607
= 20572 128
refl 20
law 20610
subst 20609 8 13 16546 20611
subst 20573 20601 26 20608 20612
subst 20575 20 26 20613 20593
gen 20614
gen 20615
gen 20616
mp 30 20600 20617
intro 20618
+ 18 208
+ 17 19038
= 20620 20621
imp 21 20622
all 20623
+ 8 0
+ 5 8629
= 20625 20626
ind 21
+ 18 0
= 20629 1
= 18 25
= 1 5180
refl 8629
law 20633
subst 20632 8629 1 9699 20634
subst 20631 1 8629 20635 5961
add0 8
law 20637
subst 20630 8 20626 20636 20638
mp 20627 20628 20639
+ 2168 6
= 20641 1
s 19
s 20574
= 20644 1
s 20
s 20572
= 20647 1
+ 17 9
+ 127 19051
= 20650 128
refl 20649
law 20652
subst 20651 9 19038 19059 20653
= 1 20650
addS 17 8
law 20656
subst 20655 20649 20646 20657 20653
subst 20648 20649 20621 20654 20658
= 20644 208
refl 20643
law 20661
subst 20660 19 20 2456 20662
subst 20645 20646 20621 20659 20663
addS 18 1
law 20665
subst 20642 20643 20621 20664 20666
intro 20667
gen 20668
mp 20624 20640 20669
gen 20670
gen 20671
mp 24 20619 20672
intro 20673
+ 208 5
= 19038 20675
imp 14 20676
all 20677
= 8629 2
ind 14
= 1 16577
refl 2
law 20682
subst 20681 2 1 14742 20683
subst 20071 1 2 20684 9699
mp 20679 20680 20685
s 13
+ 6 17
= 1 20688
spec 11 1 2456
spec 10 5 20690
refl 20675
law 20692
subst 20689 20675 20687 20691 20693
= 19051 208
refl 9
law 20696
subst 20695 8 13 2456 20697
subst 19052 20687 20675 20694 20698
subst 19294 9 20675 20699 19056
intro 20700
gen 20701
mp 20678 20686 20702
gen 20703
mp 16 20674 20704
intro 20705
+ 6 208
s 19038
= 20707 20708
imp 10 20709
all 20710
+ 208 0
= 20712 9696
ind 10
+ 6 0
= 20715 1
subst 19236 1 8629 20635 19258
add0 208
law 20718
subst 20716 208 9696 20717 20719
mp 20713 20714 20720
+ 183 6
= 20722 1
s 7
s 19295
= 20725 1
s 9
s 19051
= 20728 208
refl 20727
law 20730
subst 20729 9 19038 19059 20731
= 20725 208
refl 20724
law 20734
subst 20733 7 9 2456 20735
subst 20726 20727 20708 20732 20736
addS 6 1
law 20738
subst 20723 20724 20708 20737 20739
intro 20740
gen 20741
mp 20711 20721 20742
gen 20743
mp 12 20706 20744
intro 20745
+ 0 208
= 20747 208
imp 3 20748
all 20749
= 10511 0
ind 3
mp 20751 20752 10513
+ 0 6
= 20754 1
s 2
s 16577
= 20757 208
refl 20756
law 20759
subst 20758 2 1 2456 20760
addS 0 1
law 20762
subst 20755 20756 208 20761 20763
intro 20764
gen 20765
mp 20750 20753 20766
mp 4 20746 20767"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n12)) → False)) → False) → False)) → False) → (((((n12 = 0) → (n11 = 0)) → ((((n12 = 0) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((n0 + (n12 * n14)) = ((n1 + n13) + (n12 * n15))) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, (((n12 * n14) = n13) → False)) → False) → (n11 = 0)) → (((((∀ n14 : Nat, (((n12 * n14) = n13) → False)) → False) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n12 * n15)) = (n13 + (n12 * n16))) → False)) → False) → False)) → False) → False)) → False) → (n11 = (Nat.succ 0))) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n12 * n15)) = (n13 + (n12 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → (n11 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)) = (0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7)))) → False)) → False) → (((((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n0 + (n7 * n8)) = (n1 + (n7 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7)))) → False)) → False) → (((((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n0 + (n7 * n8)) = (n1 + (n7 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)) = (0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8))) → False)) → False) → False)) → False)) → False)) → False))))))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n4)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n12)))) ∧ (((n12 = 0) → (n11 = 0)) ∧ (((n12 = 0) → False) → (∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, ((n0 + (n12 * n14)) = ((n1 + n13) + (n12 * n15))))) ∧ (((∃ n14 : Nat, ((n12 * n14) = n13)) → (n11 = 0)) ∧ (((∃ n14 : Nat, ((n12 * n14) = n13)) → False) → (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n12 * n15)) = (n13 + (n12 * n16)))))) → (n11 = (Nat.succ 0))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n12 * n15)) = (n13 + (n12 * n16)))))) → False) → (n11 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n11))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n4)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n11))))))))))))))) → (((∃ n7 : Nat, (∃ n8 : Nat, ((n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)) = (0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8))))) → (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n7)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7))))) ∧ ((∃ n8 : Nat, ((n7 * n8) = n6)) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n0 + (n7 * n8)) = (n1 + (n7 * n9))))))))) ∧ ((∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n7)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7))))) ∧ ((∃ n8 : Nat, ((n7 * n8) = n6)) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n0 + (n7 * n8)) = (n1 + (n7 * n9)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)) = (0 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8))))))))))))))))))) :=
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
