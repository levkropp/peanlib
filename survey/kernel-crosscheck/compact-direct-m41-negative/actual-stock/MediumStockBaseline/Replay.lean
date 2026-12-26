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
s 2
s 3
= 4 0
v n0
v n1
* 2 7
+ 8 1
* 9 9
= 6 10
imp 5 11
+ 1 6
= 13 4
bot
imp 14 15
all 16
imp 17 15
s 7
+ 19 6
= 20 4
imp 21 15
all 22
imp 23 15
* 4 6
+ 25 7
v n2
* 2 27
+ 28 1
* 29 29
= 26 30
imp 31 15
all 32
imp 33 15
imp 34 15
imp 24 35
imp 36 15
imp 18 37
imp 38 15
imp 12 39
imp 40 15
= 6 1
imp 41 42
all 43
all 44
= 13 30
imp 46 15
all 47
imp 48 15
= 13 10
imp 49 50
+ 30 6
= 52 1
imp 53 15
all 54
imp 55 15
= 6 0
imp 56 57
imp 58 15
imp 51 59
imp 60 15
s 4
s 62
s 63
s 64
* 65 6
= 66 7
imp 67 15
all 68
imp 69 15
imp 61 70
all 71
all 72
imp 73 15
imp 45 74
imp 75 15"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 7 17
imp 228 89
all 229
imp 230 89
imp 205 231
all 232
all 233
s 132
+ 235 1
v n5
s 237
= 236 238
imp 239 89
all 240
imp 241 89
* 235 5
+ 243 117
= 244 237
* 235 1
+ 246 17
= 247 237
imp 248 209
imp 245 249
imp 242 250
all 251
all 252
all 253
all 254
all 255
all 256
s 117
+ 258 1
= 259 237
imp 260 89
all 261
imp 262 89
* 132 117
+ 264 17
= 265 237
imp 266 89
imp 263 267
imp 268 89
= 7 237
imp 270 89
all 271
imp 272 89
* 132 5
+ 274 1
= 275 237
imp 276 89
imp 273 277
imp 278 89
= 117 5
= 17 1
imp 281 89
imp 280 282
imp 283 89
imp 279 284
imp 269 285
all 286
all 287
all 288
all 289
all 290
all 291
= 17 0
= 5 117
imp 293 294
= 221 117
imp 296 89
all 297
imp 298 89
= 174 117
imp 300 89
all 301
imp 302 89
* 117 1
+ 304 17
= 305 132
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
imp 299 312
imp 313 89
imp 295 314
imp 315 89
= 1 117
imp 293 317
= 7 117
imp 319 89
all 320
imp 321 89
+ 304 5
= 323 132
imp 324 89
all 325
imp 326 89
imp 327 89
imp 322 328
imp 329 89
imp 299 330
imp 331 89
imp 318 332
imp 333 89
imp 334 109
imp 316 335
all 336
all 337
all 338
all 339
+ 1 1
= 5 341
imp 342 89
all 343
imp 344 89
s 51
* 346 1
= 347 5
imp 348 89
all 349
imp 350 89
imp 345 351
imp 351 345
imp 353 89
imp 352 354
imp 355 89
all 356
imp 178 113
all 358
all 359
= 221 6
imp 361 89
all 362
imp 363 89
all 364
= 346 0
= 1 5
imp 366 367
= 221 346
imp 369 89
all 370
imp 371 89
= 7 346
imp 373 89
all 374
imp 375 89
+ 347 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
imp 372 384
imp 385 89
imp 368 386
imp 387 89
= 1 51
imp 197 389
imp 388 390
all 391
all 392
= 8 0
imp 394 89
all 395
imp 396 89
imp 397 196
all 398
= 304 17
imp 400 89
all 401
imp 402 89
= 304 18
imp 404 89
all 405
imp 406 89
= 304 5
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
all 415
imp 407 403
imp 411 417
all 418
all 419
all 420
+ 17 153
+ 0 304
= 422 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 70 5
imp 431 89
all 432
imp 433 89
imp 430 434
all 435
all 436
+ 117 274
* 132 1
+ 17 439
= 438 440
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
+ 17 274
+ 117 439
= 448 449
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 447 456
all 457
all 458
all 459
= 7 258
imp 461 89
all 462
imp 463 89
* 258 1
+ 465 5
= 466 17
imp 467 89
all 468
imp 469 89
imp 470 89
imp 464 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
+ 69 1
= 479 117
imp 480 89
imp 322 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 225 489
all 490
all 491
= 5 0
imp 293 493
= 7 132
imp 495 89
all 496
imp 497 89
* 117 17
+ 499 1
= 500 132
imp 501 89
imp 498 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 299 507
imp 508 89
imp 494 509
imp 510 89
imp 483 511
all 512
all 513
all 514
all 515
imp 493 196
= 221 17
imp 518 89
all 519
imp 520 89
imp 521 486
imp 522 89
imp 517 523
imp 524 89
imp 525 89
all 526
imp 527 89
all 528
all 529
imp 334 483
imp 511 531
imp 299 532
all 533
all 534
all 535
all 536
imp 334 480
imp 511 538
all 539
all 540
all 541
all 542
= 1 17
imp 493 544
+ 70 5
= 546 117
imp 547 89
all 548
imp 549 89
imp 550 89
imp 231 551
imp 552 89
imp 521 553
imp 554 89
imp 545 555
imp 556 89
+ 132 304
= 422 558
imp 559 89
all 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 557 565
all 566
all 567
all 568
imp 483 334
all 570
all 571
all 572
all 573
imp 557 89
all 575
imp 576 89
all 577
all 578
= 25 69
imp 580 89
all 581
imp 582 89
imp 225 583
all 584
all 585
imp 197 113
imp 434 587
all 588
all 589
+ 17 132
* 237 5
+ 591 592
+ 17 117
* 237 1
+ 594 595
= 593 596
imp 597 89
all 598
imp 599 89
imp 600 89
all 601
imp 602 89
+ 132 592
+ 117 595
= 604 605
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 603 612
all 613
all 614
all 615
all 616
imp 612 603
all 618
all 619
all 620
all 621
imp 434 430
all 623
all 624
+ 117 17
+ 626 439
= 438 627
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 411
imp 411 634
imp 636 89
imp 635 637
imp 638 89
all 639
all 640
all 641
+ 594 1
= 643 5
imp 644 89
all 645
imp 646 89
imp 191 647
imp 447 648
all 649
all 650
all 651
+ 5 117
= 174 653
imp 654 89
all 655
imp 656 89
imp 657 113
imp 447 658
all 659
all 660
all 661
imp 322 109
imp 303 663
imp 447 664
all 665
all 666
all 667
+ 117 592
+ 17 595
= 669 670
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
= 604 670
imp 678 89
all 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 677 684
imp 612 685
all 686
all 687
all 688
all 689
+ 17 304
= 422 691
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
all 698
all 699
* 0 5
+ 117 701
+ 17 48
= 702 703
imp 704 89
all 705
imp 706 89
imp 707 89
all 708
imp 709 89
imp 710 109
imp 109 710
imp 712 89
imp 711 713
imp 714 89
all 715
all 716
= 132 0
imp 718 294
= 221 237
imp 720 89
all 721
imp 722 89
= 174 237
imp 724 89
all 725
imp 726 89
+ 595 17
= 728 132
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
imp 723 735
imp 736 89
imp 719 737
imp 738 89
imp 718 544
+ 595 5
= 741 117
imp 742 89
all 743
imp 744 89
imp 745 89
imp 273 746
imp 747 89
imp 723 748
imp 749 89
imp 740 750
imp 751 89
v n6
* 753 5
+ 237 754
* 753 1
+ 132 756
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 109
imp 109 764
imp 766 89
imp 765 767
imp 768 89
imp 752 769
imp 739 770
all 771
all 772
all 773
all 774
all 775
= 546 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 231 781
imp 782 89
imp 521 783
imp 784 89
imp 517 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 557 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 493 317
= 546 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 231 818
imp 819 89
imp 521 820
imp 821 89
imp 813 822
imp 823 89
imp 824 544
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 388 196
all 832
imp 345 833
imp 833 345
imp 835 89
imp 834 836
imp 837 89
all 838
imp 345 89
imp 388 389
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
+ 151 592
+ 499 595
= 849 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 612 857
all 858
all 859
all 860
all 861
* 17 132
+ 863 592
* 17 117
+ 865 595
= 864 866
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 612 873
all 874
all 875
all 876
all 877
+ 117 754
+ 17 756
= 879 880
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
* 237 117
+ 888 754
+ 151 756
= 889 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 887 897
imp 764 898
all 899
all 900
all 901
all 902
all 903
imp 366 544
= 377 117
imp 906 89
all 907
imp 908 89
imp 909 89
imp 376 910
imp 911 89
imp 372 912
imp 913 89
imp 905 914
imp 915 89
imp 916 389
all 917
= 1 69
imp 366 919
= 377 499
imp 921 89
all 922
imp 923 89
imp 924 89
imp 376 925
imp 926 89
imp 372 927
imp 928 89
imp 920 929
imp 930 89
imp 931 389
all 932
imp 842 933
imp 918 934
all 935
all 936
= 69 341
imp 938 89
all 939
imp 940 89
= 17 341
imp 942 89
all 943
imp 944 89
imp 945 89
imp 946 345
imp 941 947
imp 947 941
imp 949 89
imp 948 950
imp 951 89
all 952
all 953
= 51 341
imp 955 89
all 956
imp 957 89
imp 958 89
* 346 5
+ 117 960
+ 17 347
= 961 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 945 345
imp 345 945
imp 971 89
imp 970 972
imp 973 89
imp 969 974
imp 974 969
imp 976 89
imp 975 977
imp 978 89
all 979
all 980
+ 138 592
+ 626 595
= 982 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 612
all 991
all 992
all 993
all 994
imp 612 990
all 996
all 997
all 998
all 999
= 18 341
imp 1001 89
all 1002
imp 1003 89
imp 1004 974
imp 974 1004
imp 1006 89
imp 1005 1007
imp 1008 89
all 1009
all 1010
+ 5 51
= 1012 341
imp 1013 89
all 1014
imp 1015 89
imp 1016 840
imp 840 1016
imp 1018 89
imp 1017 1019
imp 1020 89
all 1021
* 5 1012
= 1023 341
imp 1024 89
all 1025
imp 1026 89
all 1027
= 347 1023
imp 1029 89
all 1030
imp 1031 89
all 1032
+ 960 51
* 1034 1034
s 346
s 1036
s 1037
s 1038
s 1039
s 1040
* 1041 1
+ 1042 51
= 1035 1043
imp 1044 89
all 1045
imp 1046 89
all 1047
= 1037 0
= 1 1035
imp 1049 1050
= 221 1037
imp 1052 89
all 1053
imp 1054 89
= 7 1037
imp 1056 89
all 1057
imp 1058 89
* 1037 1
+ 1060 5
* 346 17
+ 1062 51
* 1063 1063
= 1061 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1059 1069
imp 1070 89
imp 1055 1071
imp 1072 89
imp 1051 1073
imp 1074 89
imp 1075 389
all 1076
all 1077
= 221 1064
imp 1079 89
all 1080
imp 1081 89
= 221 1035
imp 1082 1083
+ 1064 1
= 1085 51
imp 1086 89
all 1087
imp 1088 89
imp 1089 196
imp 1090 89
imp 1084 1091
imp 1092 89
= 1042 5
imp 1094 89
all 1095
imp 1096 89
imp 1093 1097
all 1098
all 1099
hyp
mp 1078 1101 1101
mp 1100 1102 1101
intro 1103
intro 1104
= 1064 1043
imp 1106 89
all 1107
spec 1047 5 1101
= 1042 17
imp 1110 89
all 1111
imp 1112 89
spec 1111 1 1101
+ 51 1042
+ 51 5
= 1115 1116
* 1041 5
+ 1 1118
= 1119 42
= 1118 17
imp 1120 1121
* 1041 17
+ 1 1123
= 1124 13
= 1123 5
imp 1125 1126
all 1127
spec 46 1042 1101
spec 1128 5 1129
spec 1122 51 1130
+ 51 1118
= 1132 1
+ 51 17
= 1 1134
* 346 117
+ 1136 51
* 1137 1137
= 221 1138
imp 1139 89
all 1140
imp 1141 89
= 1116 1064
imp 1142 1143
+ 1138 1
= 1145 51
imp 1146 89
all 1147
imp 1148 89
imp 1149 493
imp 1150 89
imp 1144 1151
mp 1144 1101 1101
intro 1153
intro 1154
mp 1152 1101 1155
intro 1156
dne 1157
= 1115 1064
spec 1140 1042 1101
= 1 1138
refl 1064
law 1162
subst 1161 1064 1043 1101 1163
+ 1 341
+ 1 1165
+ 1 1166
+ 1 1167
+ 1 1168
+ 1 1169
+ 51 1170
+ 1118 51
= 1 1172
= 1172 1
+ 1170 51
+ 5 5
+ 5 1176
+ 5 1177
+ 5 1178
+ 5 1179
+ 5 1180
+ 5 1181
+ 1182 51
= 1183 1
+ 51 1169
+ 1 1185
+ 5 221
+ 51 8
= 1187 1188
spec 34 1 1101
spec 33 51 1190
spec 1189 1169 1191
+ 1169 51
+ 1 1193
+ 1181 51
+ 5 1195
= 1196 8
= 1195 1
+ 51 1168
+ 1 1199
spec 1189 1168 1191
+ 1168 51
+ 1 1202
+ 1180 51
+ 5 1204
= 1205 8
= 1204 1
+ 51 1167
+ 1 1208
spec 1189 1167 1191
+ 1167 51
+ 1 1211
+ 1179 51
+ 5 1213
= 1214 8
= 1213 1
+ 51 1166
+ 1 1217
spec 1189 1166 1191
+ 1166 51
+ 1 1220
+ 1178 51
+ 5 1222
= 1223 8
= 1222 1
+ 51 1165
+ 1 1226
spec 1189 1165 1191
+ 1165 51
+ 1 1229
+ 1177 51
+ 5 1231
= 1232 8
= 1231 1
+ 51 341
+ 1 1235
spec 1189 341 1191
+ 341 51
+ 1 1238
+ 1176 51
+ 5 1240
= 1241 8
= 1240 1
+ 1 221
spec 1189 1 1191
+ 1 51
+ 1 1246
+ 5 1012
= 1248 8
spec 15 1 1101
spec 14 51 1250
refl 1247
law 1252
subst 1249 1246 221 1251 1253
+ 1176 1
+ 5 8
= 1255 1256
spec 23 1 1101
spec 22 1 1258
spec 1257 51 1259
subst 1243 1247 1244 1254 1260
subst 1243 1244 1235 1245 1261
refl 1239
law 1263
subst 1242 1238 1235 1262 1264
+ 1177 1
+ 5 1255
= 1266 1267
spec 22 341 1258
spec 1268 51 1269
subst 1234 1239 1236 1265 1270
subst 1234 1236 1226 1237 1271
refl 1230
law 1273
subst 1233 1229 1226 1272 1274
+ 1178 1
+ 5 1266
= 1276 1277
spec 22 1165 1258
spec 1278 51 1279
subst 1225 1230 1227 1275 1280
subst 1225 1227 1217 1228 1281
refl 1221
law 1283
subst 1224 1220 1217 1282 1284
+ 1179 1
+ 5 1276
= 1286 1287
spec 22 1166 1258
spec 1288 51 1289
subst 1216 1221 1218 1285 1290
subst 1216 1218 1208 1219 1291
refl 1212
law 1293
subst 1215 1211 1208 1292 1294
+ 1180 1
+ 5 1286
= 1296 1297
spec 22 1167 1258
spec 1298 51 1299
subst 1207 1212 1209 1295 1300
subst 1207 1209 1199 1210 1301
refl 1203
law 1303
subst 1206 1202 1199 1302 1304
+ 1181 1
+ 5 1296
= 1306 1307
spec 22 1168 1258
spec 1308 51 1309
subst 1198 1203 1200 1305 1310
subst 1198 1200 1185 1201 1311
refl 1194
law 1313
subst 1197 1193 1185 1312 1314
+ 1182 1
+ 5 1306
= 1316 1317
spec 22 1169 1258
spec 1318 51 1319
subst 1184 1194 1186 1315 1320
subst 1184 1186 1171 1192 1321
= 1172 1246
= 1118 1
+ 51 51
+ 51 1325
+ 51 1326
+ 51 1327
+ 51 1328
+ 51 1329
+ 51 1330
* 1331 1
* 1331 5
= 1333 1
* 1330 1
+ 55 1335
* 51 5
* 1330 5
+ 1337 1338
= 1339 1
+ 1 1335
+ 5 1338
= 1342 8
= 1338 1
* 1329 1
+ 55 1345
* 1329 5
+ 1337 1347
= 1348 1
+ 1 1345
+ 5 1347
= 1351 8
= 1347 1
* 1328 1
+ 55 1354
* 1328 5
+ 1337 1356
= 1357 1
+ 1 1354
+ 5 1356
= 1360 8
= 1356 1
* 1327 1
+ 55 1363
* 1327 5
+ 1337 1365
= 1366 1
+ 1 1363
+ 5 1365
= 1369 8
= 1365 1
* 1326 1
+ 55 1372
* 1326 5
+ 1337 1374
= 1375 1
+ 1 1372
+ 5 1374
= 1378 8
= 1374 1
* 1325 1
+ 55 1381
* 1325 5
+ 1337 1383
= 1384 1
+ 1 1381
+ 5 1383
= 1387 8
= 1383 1
+ 55 55
+ 1337 1337
= 1391 1
+ 1 55
+ 5 1337
= 1394 8
spec 56 1 1101
refl 1393
law 1397
subst 1395 55 1 1396 1398
+ 1 1337
= 1391 1400
refl 1390
law 1402
subst 1401 55 1 1396 1403
subst 1392 1393 341 1399 1404
= 1381 1390
* 1116 1
+ 55 59
= 1407 1408
all 1409
spec 80 51 1101
spec 1410 51 1411
spec 1406 1 1412
subst 1389 1390 341 1405 1413
refl 1386
law 1415
subst 1388 1381 341 1414 1416
+ 1 1383
= 1384 1418
refl 1382
law 1420
subst 1419 55 1 1396 1421
subst 1385 1386 1165 1417 1422
= 1372 1382
spec 1410 1325 1411
spec 1424 1 1425
subst 1380 1382 1165 1423 1426
refl 1377
law 1428
subst 1379 1372 1165 1427 1429
+ 1 1374
= 1375 1431
refl 1373
law 1433
subst 1432 55 1 1396 1434
subst 1376 1377 1166 1430 1435
= 1363 1373
spec 1410 1326 1411
spec 1437 1 1438
subst 1371 1373 1166 1436 1439
refl 1368
law 1441
subst 1370 1363 1166 1440 1442
+ 1 1365
= 1366 1444
refl 1364
law 1446
subst 1445 55 1 1396 1447
subst 1367 1368 1167 1443 1448
= 1354 1364
spec 1410 1327 1411
spec 1450 1 1451
subst 1362 1364 1167 1449 1452
refl 1359
law 1454
subst 1361 1354 1167 1453 1455
+ 1 1356
= 1357 1457
refl 1355
law 1459
subst 1458 55 1 1396 1460
subst 1358 1359 1168 1456 1461
= 1345 1355
spec 1410 1328 1411
spec 1463 1 1464
subst 1353 1355 1168 1462 1465
refl 1350
law 1467
subst 1352 1345 1168 1466 1468
+ 1 1347
= 1348 1470
refl 1346
law 1472
subst 1471 55 1 1396 1473
subst 1349 1350 1169 1469 1474
= 1335 1346
spec 1410 1329 1411
spec 1476 1 1477
subst 1344 1346 1169 1475 1478
refl 1341
law 1480
subst 1343 1335 1169 1479 1481
+ 1 1338
= 1339 1483
refl 1336
law 1485
subst 1484 55 1 1396 1486
subst 1340 1341 1170 1482 1487
= 1332 1336
spec 1410 1330 1411
spec 1489 1 1490
subst 1334 1336 1170 1488 1491
= 1118 64
= 1041 1
+ 1330 51
= 1495 1
+ 1329 51
+ 51 1497
= 1498 221
= 1497 1
+ 1328 51
+ 51 1501
= 1502 221
= 1501 1
+ 1327 51
+ 51 1505
= 1506 221
= 1505 1
+ 1326 51
+ 51 1509
= 1510 221
= 1509 1
+ 1325 51
+ 51 1513
= 1514 221
+ 1325 1
+ 51 221
= 1516 1517
+ 1116 1
= 1519 1188
all 1520
spec 23 51 1101
spec 1521 51 1522
spec 1518 51 1523
refl 1514
law 1525
subst 1515 1513 1326 1524 1526
+ 1326 1
+ 51 1516
= 1528 1529
spec 1521 1325 1522
spec 1530 51 1531
subst 1512 1514 1327 1527 1532
refl 1510
law 1534
subst 1511 1509 1327 1533 1535
+ 1327 1
+ 51 1528
= 1537 1538
spec 1521 1326 1522
spec 1539 51 1540
subst 1508 1510 1328 1536 1541
refl 1506
law 1543
subst 1507 1505 1328 1542 1544
+ 1328 1
+ 51 1537
= 1546 1547
spec 1521 1327 1522
spec 1548 51 1549
subst 1504 1506 1329 1545 1550
refl 1502
law 1552
subst 1503 1501 1329 1551 1553
+ 1329 1
+ 51 1546
= 1555 1556
spec 1521 1328 1522
spec 1557 51 1558
subst 1500 1502 1330 1554 1559
refl 1498
law 1561
subst 1499 1497 1330 1560 1562
+ 1330 1
+ 51 1555
= 1564 1565
spec 1521 1329 1522
spec 1566 51 1567
subst 1496 1498 1331 1563 1568
s 1330
= 1 1495
+ 1330 0
s 1572
= 1573 198
add0 1330
law 1575
refl 1573
law 1577
subst 1574 1572 1330 1576 1578
addS 1330 0
law 1580
subst 1496 1573 1570 1579 1581
refl 1495
law 1583
subst 1571 1495 1570 1582 1584
= 1041 198
= 1040 1
s 1329
= 1 1497
+ 1329 0
s 1590
= 1591 198
add0 1329
law 1593
refl 1591
law 1595
subst 1592 1590 1329 1594 1596
addS 1329 0
law 1598
subst 1500 1591 1588 1597 1599
refl 1497
law 1601
subst 1589 1497 1588 1600 1602
= 1040 198
= 1039 1
s 1328
= 1 1501
+ 1328 0
s 1608
= 1609 198
add0 1328
law 1611
refl 1609
law 1613
subst 1610 1608 1328 1612 1614
addS 1328 0
law 1616
subst 1504 1609 1606 1615 1617
refl 1501
law 1619
subst 1607 1501 1606 1618 1620
= 1039 198
= 1038 1
s 1327
= 1 1505
+ 1327 0
s 1626
= 1627 198
add0 1327
law 1629
refl 1627
law 1631
subst 1628 1626 1327 1630 1632
addS 1327 0
law 1634
subst 1508 1627 1624 1633 1635
refl 1505
law 1637
subst 1625 1505 1624 1636 1638
= 1038 198
= 1037 1
s 1326
= 1 1509
+ 1326 0
s 1644
= 1645 198
add0 1326
law 1647
refl 1645
law 1649
subst 1646 1644 1326 1648 1650
addS 1326 0
law 1652
subst 1512 1645 1642 1651 1653
refl 1509
law 1655
subst 1643 1509 1642 1654 1656
= 1037 198
= 1036 1
s 1325
= 1 1513
= 1513 1
+ 1325 0
s 1663
= 1664 198
add0 1325
law 1666
refl 1664
law 1668
subst 1665 1663 1325 1667 1669
addS 1325 0
law 1671
subst 1662 1664 1660 1670 1672
refl 1513
law 1674
subst 1661 1513 1660 1673 1675
= 1036 198
= 1 1325
= 1325 1
+ 51 0
s 1680
= 1681 198
add0 51
law 1683
refl 1681
law 1685
subst 1682 1680 51 1684 1686
addS 51 0
law 1688
subst 1679 1681 346 1687 1689
refl 1325
law 1691
subst 1678 1325 346 1690 1692
refl 1036
law 1694
subst 1677 346 1325 1693 1695
subst 1659 1660 1513 1676 1696
subst 1659 1513 1326 1524 1697
refl 1037
law 1699
subst 1658 1036 1326 1698 1700
subst 1641 1642 1509 1657 1701
subst 1641 1509 1327 1533 1702
refl 1038
law 1704
subst 1640 1037 1327 1703 1705
subst 1623 1624 1505 1639 1706
subst 1623 1505 1328 1542 1707
refl 1039
law 1709
subst 1622 1038 1328 1708 1710
subst 1605 1606 1501 1621 1711
subst 1605 1501 1329 1551 1712
refl 1040
law 1714
subst 1604 1039 1329 1713 1715
subst 1587 1588 1497 1603 1716
subst 1587 1497 1330 1560 1717
refl 1041
law 1719
subst 1586 1040 1330 1718 1720
subst 1494 1570 1495 1585 1721
subst 1494 1495 1331 1569 1722
refl 1042
law 1724
subst 1493 1041 1331 1723 1725
subst 1324 1332 1170 1492 1726
refl 1043
law 1728
subst 1323 1042 1170 1727 1729
subst 1174 1175 1171 1322 1730
subst 1173 1043 1171 1731 1729
= 1132 221
refl 1115
law 1734
subst 1733 1042 1170 1727 1735
subst 1133 1171 1043 1732 1736
subst 1133 1043 1064 1164 1737
mp 1159 1160 1738
intro 1739
mp 1142 1158 1740
refl 1116
law 1742
subst 1135 1116 1064 1741 1743
subst 1133 1064 1116 1744 1738
mp 1117 1131 1745
mp 1094 1114 1746
intro 1747
mp 1113 1101 1748
intro 1749
gen 1750
mp 1108 1109 1751
intro 1752
dne 1753
intro 1754
gen 1755
gen 1756
mp 1100 1105 1757
intro 1758
= 51 1035
imp 1049 1760
+ 346 1
= 1762 1037
imp 1763 89
all 1764
imp 1765 89
+ 1060 51
= 1767 1064
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 1055 1774
imp 1775 89
imp 1761 1776
imp 1777 89
= 5 1064
imp 1049 1779
= 174 1037
imp 1781 89
all 1782
imp 1783 89
+ 1060 17
= 1785 1138
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 1055 1792
imp 1793 89
imp 1780 1794
imp 1795 89
= 1 1064
imp 1049 1797
= 1061 1138
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1059 1803
imp 1804 89
imp 1055 1805
imp 1806 89
imp 1798 1807
imp 1808 89
imp 1809 109
imp 1796 1810
= 5 1138
imp 1049 1812
* 346 132
+ 1814 51
* 1815 1815
= 1785 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1784 1821
imp 1822 89
imp 1055 1823
imp 1824 89
imp 1813 1825
imp 1826 89
imp 1049 1161
= 1061 1816
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1059 1833
imp 1834 89
imp 1055 1835
imp 1836 89
imp 1828 1837
imp 1838 89
imp 1839 109
imp 1827 1840
all 1841
= 5 1816
imp 293 1843
* 346 237
+ 1845 51
* 1846 1846
= 305 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 303 1852
imp 1853 89
imp 299 1854
imp 1855 89
imp 1844 1856
imp 1857 89
= 1 1816
imp 293 1859
= 323 1847
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 322 1865
imp 1866 89
imp 299 1867
imp 1868 89
imp 1860 1869
imp 1870 89
imp 1871 109
imp 1858 1872
all 1873
all 1874
spec 339 1035 1101
spec 1875 1037 1876
spec 1842 1 1877
spec 1811 51 1878
mp 1075 1879 1101
= 51 1064
imp 1049 1881
= 1767 1138
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1766 1887
imp 1888 89
imp 1055 1889
imp 1890 89
imp 1882 1891
imp 1892 89
* 1037 347
+ 1894 51
= 1895 1064
imp 1896 89
imp 1766 1897
imp 1898 89
* 1037 960
+ 1900 1
= 1901 1138
imp 1902 89
imp 1059 1903
imp 1904 89
imp 1905 1839
* 1037 5
+ 1907 1
= 1908 1816
imp 1909 89
imp 1059 1910
imp 1911 89
imp 1049 1859
= 1061 1847
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1059 1918
imp 1919 89
imp 1055 1920
imp 1921 89
imp 1913 1922
imp 1923 89
imp 1912 1924
all 1925
= 479 1847
imp 1927 89
imp 322 1928
imp 1929 89
= 1 1847
imp 293 1931
* 346 753
+ 1933 51
* 1934 1934
= 323 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 322 1940
imp 1941 89
imp 299 1942
imp 1943 89
imp 1932 1944
imp 1945 89
imp 1930 1946
all 1947
all 1948
spec 573 1064 1101
spec 1949 1037 1950
spec 1926 347 1951
spec 1906 51 1952
+ 346 346
= 1954 1037
spec 1764 346 1101
= 1954 1
= 1 1037
subst 1958 1037 1327 1703 1700
+ 1325 1325
spec 1518 1325 1523
+ 1325 346
= 1962 1516
refl 1962
law 1964
subst 1963 346 1325 1693 1965
+ 1 346
= 1954 1967
refl 1954
law 1969
subst 1968 346 1325 1693 1970
subst 1957 1962 1960 1966 1971
subst 1957 1960 1327 1961 1972
subst 1957 1327 1037 1959 1973
mp 1955 1956 1974
intro 1975
mp 1766 1101 1976
+ 1900 51
= 1978 1
= 1978 1246
= 1900 1
* 1327 341
* 1327 1176
= 1983 1
+ 341 1168
spec 1257 1168 1259
* 51 341
* 1326 341
+ 1987 1988
* 51 1176
* 1326 1176
+ 1990 1991
= 1992 1
+ 341 1988
+ 1176 1991
= 1995 1255
= 1991 1
+ 341 1166
spec 1257 1166 1259
* 1325 341
+ 1987 2000
* 1325 1176
+ 1990 2002
= 2003 1
+ 341 2000
+ 1176 2002
= 2006 1255
= 2002 1
+ 341 341
spec 1257 341 1259
+ 1987 1987
+ 1990 1990
= 2012 1
+ 341 1987
+ 1176 1990
= 2015 1255
= 1990 1
* 51 8
+ 1337 55
= 2018 2019
all 2020
spec 74 51 1101
spec 2021 1 2022
spec 2020 1 2023
subst 2017 1390 341 1405 2024
refl 2014
law 2026
subst 2016 1987 341 2025 2027
+ 1 1990
= 2012 2029
refl 2011
law 2031
subst 2030 1987 341 2025 2032
subst 2013 2014 2009 2028 2033
spec 1406 341 1412
subst 2008 2011 2009 2034 2035
subst 2008 2009 1166 2010 2036
refl 2005
law 2038
subst 2007 2000 1166 2037 2039
+ 1 2002
= 2003 2041
refl 2001
law 2043
subst 2042 1987 341 2025 2044
subst 2004 2005 1998 2040 2045
spec 1424 341 1425
subst 1997 2001 1998 2046 2047
subst 1997 1998 1168 1999 2048
refl 1994
law 2050
subst 1996 1988 1168 2049 2051
+ 1 1991
= 1992 2053
refl 1989
law 2055
subst 2054 1987 341 2025 2056
subst 1993 1994 1985 2052 2057
spec 1437 341 1438
subst 1984 1989 1985 2058 2059
subst 1984 1985 1170 1986 2060
* 1327 347
* 1327 960
= 2063 1363
= 960 1
= 960 64
refl 347
law 2067
subst 2066 346 1325 1693 2068
subst 2065 1381 341 1414 2069
refl 2062
law 2071
subst 2064 347 341 2070 2072
* 1 960
= 1900 2074
refl 1894
law 2076
subst 2075 1037 1327 1703 2077
subst 1981 2062 1982 2073 2078
subst 1981 1982 1170 2061 2079
refl 1895
law 2081
subst 1980 1894 1170 2080 2082
subst 1979 1175 1171 1322 2083
subst 1979 1171 1043 1732 2084
subst 1979 1043 1064 1164 2085
mp 1896 1977 2086
intro 2087
mp 1899 1953 2088
mp 1893 1101 2089
intro 2090
gen 2091
mp 1108 1109 2092
intro 2093
dne 2094
mp 1778 1880 2095
intro 2096
gen 2097
gen 2098
mp 1078 1759 2099
intro 2100
spec 1032 1 1101
imp 1108 89
spec 1107 1 1101
= 1064 1
* 1037 1023
+ 2106 51
+ 17 51
* 17 2108
* 1037 2109
+ 2110 51
= 2111 1
= 2111 1767
= 1 960
subst 2114 347 1023 1101 2068
refl 2107
law 2116
subst 2113 1023 347 2115 2117
subst 2112 1895 1043 2085 2118
* 5 5
+ 2120 2120
+ 2120 2121
+ 2120 2122
+ 5 2123
+ 5 2124
+ 5 2125
+ 5 2126
+ 51 2127
= 1 2111
+ 2127 51
* 17 17
+ 2131 2131
+ 2131 2132
+ 2131 2133
+ 17 2134
+ 17 2135
+ 17 2136
+ 17 2137
+ 2138 51
= 2139 1
+ 51 2126
+ 5 2141
+ 17 221
+ 51 25
= 2143 2144
+ 117 8
+ 5 118
= 2146 2147
all 2148
spec 34 5 1101
spec 2149 51 2150
spec 2145 2126 2151
+ 2126 51
+ 5 2153
+ 2137 51
+ 17 2155
= 2156 25
= 2155 1
+ 51 2125
+ 5 2159
spec 2145 2125 2151
+ 2125 51
+ 5 2162
+ 2136 51
+ 17 2164
= 2165 25
= 2164 1
+ 51 2124
+ 5 2168
spec 2145 2124 2151
+ 2124 51
+ 5 2171
+ 2135 51
+ 17 2173
= 2174 25
= 2173 1
+ 51 2123
+ 5 2177
spec 2145 2123 2151
+ 2123 51
+ 5 2180
+ 2134 51
+ 17 2182
= 2183 25
= 2182 1
+ 51 2122
+ 2120 2186
+ 2131 221
+ 2131 1
+ 51 2189
= 2188 2190
* 117 117
+ 2192 8
+ 2192 1
+ 5 2194
= 2193 2195
all 2196
spec 34 2120 1101
spec 2197 51 2198
spec 2191 2122 2199
+ 2122 51
+ 2120 2201
+ 2133 51
+ 2131 2203
= 2204 2189
= 2203 1
+ 51 2121
+ 2120 2207
spec 2191 2121 2199
+ 2121 51
+ 2120 2210
+ 2132 51
+ 2131 2212
= 2213 2189
= 2212 1
+ 51 2120
+ 2120 2216
spec 2191 2120 2199
+ 2120 51
+ 2120 2219
+ 2131 51
+ 2131 2221
= 2222 2189
+ 1 2131
= 2189 2224
spec 15 2120 1101
spec 2225 51 2226
refl 2220
law 2228
subst 2223 2219 2216 2227 2229
+ 2132 1
+ 2131 2189
= 2231 2232
+ 2192 5
+ 2234 1
= 2235 2193
all 2236
spec 23 2120 1101
spec 2237 2120 2238
spec 2233 51 2239
subst 2215 2220 2217 2230 2240
subst 2215 2217 2207 2218 2241
refl 2211
law 2243
subst 2214 2210 2207 2242 2244
+ 2133 1
+ 2131 2231
= 2246 2247
spec 2237 2121 2238
spec 2248 51 2249
subst 2206 2211 2208 2245 2250
subst 2206 2208 2186 2209 2251
refl 2202
law 2253
subst 2205 2201 2186 2252 2254
+ 2134 1
+ 2131 2246
= 2256 2257
spec 2237 2122 2238
spec 2258 51 2259
subst 2185 2202 2187 2255 2260
subst 2185 2187 2177 2200 2261
refl 2181
law 2263
subst 2184 2180 2177 2262 2264
+ 2135 1
+ 17 2256
= 2266 2267
= 164 2146
all 2269
spec 23 5 1101
spec 2270 2123 2271
spec 2268 51 2272
subst 2176 2181 2178 2265 2273
subst 2176 2178 2168 2179 2274
refl 2172
law 2276
subst 2175 2171 2168 2275 2277
+ 2136 1
+ 17 2266
= 2279 2280
spec 2270 2124 2271
spec 2281 51 2282
subst 2167 2172 2169 2278 2283
subst 2167 2169 2159 2170 2284
refl 2163
law 2286
subst 2166 2162 2159 2285 2287
+ 2137 1
+ 17 2279
= 2289 2290
spec 2270 2125 2271
spec 2291 51 2292
subst 2158 2163 2160 2288 2293
subst 2158 2160 2141 2161 2294
refl 2154
law 2296
subst 2157 2153 2141 2295 2297
+ 2138 1
+ 17 2289
= 2299 2300
spec 2270 2126 2271
spec 2301 51 2302
subst 2140 2154 2142 2298 2303
subst 2140 2142 2128 2152 2304
= 2111 1246
= 2110 1
+ 5 2120
* 1327 2308
+ 17 2131
* 1327 2310
= 2311 1
+ 5 2122
+ 5 2313
+ 5 2314
+ 2308 2315
+ 17 2133
+ 17 2317
+ 17 2318
+ 2310 2319
= 2320 1
+ 2120 2315
+ 5 2322
+ 2131 2319
+ 17 2324
= 2325 25
= 2324 1
+ 2120 2314
+ 5 2328
+ 2131 2318
+ 17 2330
= 2331 25
= 2330 1
+ 2120 2313
+ 5 2334
+ 2131 2317
+ 17 2336
= 2337 25
+ 2131 25
+ 17 2189
= 2339 2340
spec 2197 5 2198
spec 2341 2122 2342
refl 2335
law 2344
subst 2338 2334 2124 2343 2345
spec 2341 2313 2342
subst 2333 2335 2125 2346 2347
refl 2329
law 2349
subst 2332 2328 2125 2348 2350
spec 2341 2314 2342
subst 2327 2329 2126 2351 2352
refl 2323
law 2354
subst 2326 2322 2126 2353 2355
+ 2310 1
= 2357 2340
spec 2270 2120 2271
spec 2358 2315 2359
subst 2321 2323 2127 2356 2360
* 51 2308
* 1326 2308
+ 2362 2363
* 51 2310
* 1326 2310
+ 2365 2366
= 2367 1
+ 2308 2363
+ 2310 2366
= 2370 2357
= 2366 1
+ 5 2121
+ 5 2373
+ 2308 2374
+ 17 2132
+ 17 2376
+ 2310 2377
= 2378 1
+ 2120 2374
+ 5 2380
+ 2131 2377
+ 17 2382
= 2383 25
= 2382 1
+ 2120 2373
+ 5 2386
+ 2131 2376
+ 17 2388
= 2389 25
spec 2341 2121 2342
refl 2387
law 2392
subst 2390 2386 2313 2391 2393
spec 2341 2373 2342
subst 2385 2387 2314 2394 2395
refl 2381
law 2397
subst 2384 2380 2314 2396 2398
spec 2358 2374 2359
subst 2379 2381 2315 2399 2400
* 1325 2308
+ 2362 2402
* 1325 2310
+ 2365 2404
= 2405 1
+ 2308 2402
+ 2310 2404
= 2408 2357
= 2404 1
+ 2308 2308
+ 2310 2310
= 2412 1
+ 2120 2308
+ 5 2414
+ 2131 2310
+ 17 2416
= 2417 25
spec 2341 2120 2342
refl 2415
law 2420
subst 2418 2414 2373 2419 2421
spec 2358 2308 2359
subst 2413 2415 2374 2422 2423
+ 2362 2362
+ 2365 2365
= 2426 1
+ 2308 2362
+ 2310 2365
= 2429 2357
= 2365 1
* 51 2120
+ 1337 2432
* 51 17
* 51 2131
+ 2434 2435
= 2436 1
+ 5 2432
+ 17 2435
= 2439 25
spec 56 2120 1101
refl 2438
law 2442
subst 2440 2432 2120 2441 2443
+ 1 2435
= 2436 2445
spec 56 5 1101
refl 2433
law 2448
subst 2446 1337 5 2447 2449
subst 2437 2438 2308 2444 2450
* 51 25
+ 2434 55
= 2452 2453
spec 2021 5 2022
spec 2454 2120 2455
subst 2431 2433 2308 2451 2456
refl 2428
law 2458
subst 2430 2362 2308 2457 2459
+ 1 2365
= 2426 2461
refl 2425
law 2463
subst 2462 2362 2308 2457 2464
subst 2427 2428 2411 2460 2465
spec 1406 2308 1412
subst 2410 2425 2411 2466 2467
subst 2410 2411 2374 2424 2468
refl 2407
law 2470
subst 2409 2402 2374 2469 2471
+ 1 2404
= 2405 2473
refl 2403
law 2475
subst 2474 2362 2308 2457 2476
subst 2406 2407 2375 2472 2477
spec 1424 2308 1425
subst 2372 2403 2375 2478 2479
subst 2372 2375 2315 2401 2480
refl 2369
law 2482
subst 2371 2363 2315 2481 2483
+ 1 2366
= 2367 2485
refl 2364
law 2487
subst 2486 2362 2308 2457 2488
subst 2368 2369 2316 2484 2489
spec 1437 2308 1438
subst 2312 2364 2316 2490 2491
subst 2312 2316 2127 2361 2492
* 1327 1023
* 1327 2109
= 2495 1363
= 2109 1
* 5 1116
* 17 1134
= 2499 1
* 5 51
+ 2501 2120
* 17 51
+ 2503 2131
= 2504 2224
spec 53 5 1101
refl 2502
law 2507
subst 2505 2501 5 2506 2508
* 17 221
+ 2503 70
= 2510 2511
* 117 8
+ 153 304
= 2513 2514
all 2515
spec 74 5 1101
spec 2516 51 2517
spec 2512 5 2518
subst 2500 2502 2308 2509 2519
= 2109 70
= 25 42
spec 15 5 1101
spec 2522 51 2523
refl 1023
law 2525
subst 2521 1012 1116 2524 2526
subst 2497 2498 2308 2520 2527
refl 2494
law 2529
subst 2496 1023 2308 2528 2530
* 1 2109
= 2110 2532
refl 2106
law 2534
subst 2533 1037 1327 1703 2535
subst 2307 2494 2309 2531 2536
subst 2307 2309 2127 2493 2537
subst 2306 2106 2127 2538 2117
subst 2112 2130 2128 2305 2539
subst 2129 2107 2128 2540 2117
+ 51 1176
* 2542 2542
+ 17 17
+ 51 2544
* 2545 2545
= 2546 1
+ 2542 2125
+ 2545 2136
= 2549 1
+ 1176 2125
+ 51 2551
+ 2544 2136
+ 51 2553
= 2554 221
+ 2544 1
+ 17 25
= 2556 2557
spec 2270 5 2271
spec 2558 2125 2559
refl 2552
law 2561
subst 2555 2551 2127 2560 2562
+ 2545 1
+ 51 2556
= 2564 2565
spec 1521 1176 1522
spec 2566 2125 2567
subst 2550 2552 2128 2563 2568
* 51 2542
* 1176 2542
+ 2570 2571
* 51 2545
* 2544 2545
+ 2573 2574
= 2575 1
+ 2542 2571
+ 2545 2574
= 2578 2564
= 2574 1
+ 2373 2373
+ 2376 2376
= 2582 1
+ 2121 2373
+ 5 2584
+ 2132 2376
+ 17 2586
= 2587 25
= 2586 1
+ 2120 2386
+ 2131 2388
= 2591 2189
refl 2590
law 2593
subst 2592 2386 2313 2391 2594
spec 2233 2373 2239
subst 2589 2590 2334 2595 2596
subst 2589 2334 2124 2343 2597
refl 2585
law 2599
subst 2588 2584 2124 2598 2600
+ 2376 1
+ 17 2231
= 2602 2603
spec 2270 2121 2271
spec 2604 2373 2605
subst 2583 2585 2125 2601 2606
* 5 2542
+ 2608 2608
* 17 2545
+ 2610 2610
= 2611 1
+ 2373 2608
+ 2376 2610
= 2614 2602
= 2610 1
* 5 1176
+ 2501 2617
* 17 2544
+ 2503 2619
= 2620 1
+ 5 2617
+ 17 2619
= 2623 25
* 17 25
+ 2131 70
= 2625 2626
spec 2516 5 2517
spec 2627 5 2628
refl 2622
law 2630
subst 2624 2617 2121 2629 2631
+ 1 2619
= 2620 2633
refl 2618
law 2635
subst 2634 2501 5 2506 2636
subst 2621 2622 2373 2632 2637
spec 2512 1176 2518
subst 2616 2618 2373 2638 2639
refl 2613
law 2641
subst 2615 2608 2373 2640 2642
+ 1 2610
= 2611 2644
refl 2609
law 2646
subst 2645 2608 2373 2640 2647
subst 2612 2613 2581 2643 2648
* 2544 1
+ 70 70
= 2650 2651
* 140 1
+ 304 59
= 2653 2654
all 2655
spec 80 5 1101
spec 2656 5 2657
spec 2652 2542 2658
subst 2580 2609 2581 2649 2659
subst 2580 2581 2125 2607 2660
refl 2577
law 2662
subst 2579 2571 2125 2661 2663
+ 1 2574
= 2575 2665
= 2573 1
* 51 51
+ 2668 1990
* 51 2544
+ 2668 2670
= 2671 1
+ 51 1990
+ 51 2670
= 2674 221
= 2670 1
+ 2434 2434
= 2677 1
+ 17 2434
= 2679 25
refl 1394
law 2681
subst 2680 1337 5 2447 2682
+ 1 2434
= 2677 2684
refl 1391
law 2686
subst 2685 1337 5 2447 2687
subst 2678 1394 1176 2683 2688
spec 2454 5 2455
subst 2676 1391 1176 2689 2690
refl 2673
law 2692
subst 2675 1990 1176 2691 2693
+ 1 2670
= 2671 2695
spec 56 51 1101
refl 2669
law 2698
subst 2696 2668 51 2697 2699
subst 2672 2673 2542 2694 2700
* 51 221
+ 2668 55
= 2702 2703
spec 2021 51 2022
spec 2704 1176 2705
subst 2667 2669 2542 2701 2706
refl 2572
law 2708
subst 2666 2570 2542 2707 2709
subst 2576 2577 2548 2664 2710
* 2545 1
+ 55 2650
= 2712 2713
spec 1410 1176 1411
spec 2714 2542 2715
subst 2547 2572 2548 2711 2716
subst 2547 2548 2128 2569 2717
* 2542 1034
* 2545 1063
= 2720 2712
= 1063 1
+ 2544 51
= 2723 1
+ 5 1116
spec 2145 5 2151
+ 17 2108
= 2727 25
refl 1248
law 2729
subst 2728 1012 1116 2524 2730
spec 2558 51 2559
subst 2724 1248 2725 2731 2732
subst 2724 2725 2542 2726 2733
= 1063 1246
= 1062 1
* 1325 17
= 2737 1
spec 1406 5 1412
subst 2738 1391 1176 2689 2739
* 1 17
= 1062 2741
refl 960
law 2743
subst 2742 346 1325 1693 2744
subst 2736 1383 1176 2740 2745
refl 1034
law 2747
subst 2735 960 1176 2746 2748
subst 2722 1240 2542 2734 2749
refl 2719
law 2751
subst 2721 1034 2542 2750 2752
* 1 1063
= 1064 2754
refl 1035
law 2756
subst 2755 1034 2542 2750 2757
subst 2105 2719 2543 2753 2758
subst 2105 2543 2128 2718 2759
subst 2105 2128 2107 2541 2760
subst 2105 2107 1043 2119 2761
mp 1044 2104 2762
intro 2763
mp 2103 1101 2764
intro 2765
gen 2766
mp 1031 2102 2767
intro 2768
dne 2769
gen 2770
mp 1048 2101 2771
intro 2772
imp 1027 1032
imp 1032 1027
imp 2775 89
imp 2774 2776
* 1 1246
spec 356 2778 1101
mp 2774 1101 1101
intro 2780
intro 2781
mp 2777 2779 2782
intro 2783
dne 2784
spec 1027 1 1101
mp 1027 2785 2786
gen 2787
mp 1033 2773 2788
intro 2789
imp 1027 1018
imp 1018 1027
imp 2792 89
imp 2791 2793
spec 953 1 1101
spec 952 1246 2795
mp 2792 1101 1101
intro 2797
intro 2798
mp 2794 2796 2799
intro 2800
dne 2801
spec 1021 1 1101
mp 1018 1101 1101
intro 2804
intro 2805
mp 1020 2803 2806
intro 2807
dne 2808
mp 840 2809 1101
intro 2810
mp 1018 2802 2811
gen 2812
mp 1028 2790 2813
intro 2814
imp 345 958
imp 958 345
imp 2817 89
imp 2816 2818
imp 2819 89
imp 1016 2820
imp 2820 1016
imp 2822 89
imp 2821 2823
spec 1010 1 1101
spec 1009 51 2825
mp 2821 1101 1101
intro 2827
intro 2828
mp 2824 2826 2829
intro 2830
dne 2831
mp 1016 2832 1101
mp 2816 1101 1101
intro 2834
intro 2835
mp 2819 2833 2836
intro 2837
dne 2838
mp 345 2839 1101
mp 958 1101 2840
intro 2841
intro 2842
mp 1017 1101 2843
mp 2822 1101 1101
intro 2845
intro 2846
mp 2824 2826 2847
intro 2848
dne 2849
mp 345 1101 1101
intro 2851
dne 2852
intro 2853
mp 2816 1101 2854
mp 958 1101 1101
intro 2856
dne 2857
intro 2858
mp 2817 2855 2859
intro 2860
mp 2820 2850 2861
intro 2862
mp 1018 2844 2863
intro 2864
gen 2865
mp 1022 2815 2866
intro 2867
+ 132 960
= 2869 962
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
= 117 341
imp 2877 89
all 2878
imp 2879 89
imp 2880 345
imp 345 2880
imp 2882 89
imp 2881 2883
imp 2884 89
imp 2876 2885
imp 2885 2876
imp 2887 89
imp 2886 2888
imp 2889 89
spec 980 5 1101
spec 2890 1 2891
mp 975 1101 1101
intro 2893
intro 2894
mp 978 2892 2895
intro 2896
dne 2897
+ 626 960
+ 2544 347
= 2899 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
+ 138 960
+ 626 347
= 2908 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
+ 117 347
= 2869 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2916 2924
+ 237 17
+ 2926 960
= 2927 2909
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
+ 237 960
= 2935 2917
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2934 2942
all 2943
all 2925
all 2945
spec 994 346 1101
spec 2946 5 2947
spec 2944 1 2948
spec 2925 1 2949
+ 0 960
= 2951 2900
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
+ 0 347
= 2899 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
+ 132 117
+ 2967 960
= 2968 2959
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
= 2951 962
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
= 2968 962
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2982 2989
imp 2975 2990
+ 237 132
+ 2992 960
= 2993 2917
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 2993 962
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 969 3007
imp 3000 3008
all 3009
imp 969 2876
imp 2924 3011
all 3012
all 3013
spec 689 346 1101
spec 3014 8 3015
spec 3010 0 3016
spec 2991 341 3017
= 347 18
imp 3019 89
all 3020
imp 3021 89
+ 17 960
= 3023 2959
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 351 3030
spec 624 346 1101
spec 3031 8 3032
imp 1004 3022
imp 3022 1004
imp 3035 89
imp 3034 3036
spec 356 8 1101
mp 3034 1101 1101
intro 3039
intro 3040
mp 3037 3038 3041
intro 3042
dne 3043
mp 1004 3044 1101
mp 3022 3033 3045
mp 2966 3018 3046
+ 2544 960
= 3048 2959
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
+ 117 117
+ 3056 960
= 3057 962
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
+ 3056 347
= 3023 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3064 3072
= 3023 2917
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 969 3080
all 3081
spec 459 346 1101
spec 3082 341 3083
spec 3073 0 3084
= 347 1176
imp 3086 89
all 3087
imp 3088 89
spec 3031 341 3032
= 1176 341
imp 3091 89
all 3092
imp 3093 89
imp 3094 3089
imp 3089 3094
imp 3096 89
imp 3095 3097
spec 356 341 1101
mp 3095 1101 1101
intro 3100
intro 3101
mp 3098 3099 3102
intro 3103
dne 3104
= 341 341
spec 3092 1 1101
refl 341
law 3108
mp 3106 3107 3109
intro 3110
mp 3094 3105 3111
mp 3089 3090 3112
mp 3055 3085 3113
mp 2958 3047 3114
mp 2907 2950 3115
mp 969 2898 3116
intro 3117
mp 1005 1101 3118
mp 3035 1101 1101
intro 3120
intro 3121
mp 3037 3038 3122
intro 3123
dne 3124
imp 3030 351
spec 436 346 1101
spec 3126 8 3127
= 2968 3065
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3064 2989
imp 3135 3136
spec 3010 341 3016
spec 3137 0 3138
imp 2924 2916
imp 2942 2934
all 3141
all 3140
all 3143
spec 999 346 1101
spec 3144 5 3145
spec 3142 1 3146
spec 3140 1 3147
mp 976 1101 1101
intro 3149
intro 3150
mp 978 2892 3151
intro 3152
dne 3153
mp 974 3154 1101
mp 969 3148 3155
mp 2907 3139 3156
mp 3055 3157 3113
mp 2966 3128 3158
mp 3022 3125 3159
intro 3160
mp 1006 3119 3161
intro 3162
gen 3163
gen 3164
mp 1011 2868 3165
intro 3166
+ 237 117
+ 3168 754
+ 2967 756
= 3169 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
+ 753 132
v n7
* 3179 5
+ 3178 3180
* 3179 1
+ 2992 3182
= 3181 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
* 753 17
+ 3168 3191
= 3192 3170
imp 3193 89
all 3194
imp 3195 89
spec 3188 5 1101
spec 3194 1 1101
= 3192 1
+ 604 17
+ 237 3191
+ 3201 117
= 3202 1
+ 605 17
+ 132 754
+ 3205 117
= 3206 1
* 1 237
+ 3208 594
+ 2967 754
= 1 3210
= 3210 1
+ 594 3208
+ 117 132
* 5 753
+ 3214 3215
= 3216 1
+ 3208 117
+ 17 3218
+ 3215 1
+ 117 3220
+ 3215 118
= 3221 3222
+ 132 8
+ 5 133
= 3224 3225
all 3226
spec 34 17 1101
spec 3227 3208 3228
spec 3223 117 3229
+ 117 3208
+ 17 3231
+ 132 3215
+ 117 3233
= 3234 118
+ 1 132
= 133 3236
spec 15 117 1101
spec 3237 3208 3238
refl 3232
law 3240
subst 3235 3231 3218 3239 3241
+ 3214 1
+ 117 133
= 3243 3244
+ 132 5
+ 3246 1
= 3247 3224
all 3248
spec 23 17 1101
spec 3249 117 3250
spec 3245 3208 3251
subst 3217 3232 3219 3242 3252
subst 3217 3219 3209 3230 3253
+ 3214 754
= 3255 3243
* 1 753
= 756 3257
spec 66 237 1101
spec 3258 1 3259
refl 596
law 3261
subst 3256 595 3208 3260 3262
+ 1 754
= 3210 3264
spec 3237 17 3238
refl 983
law 3267
subst 3265 626 594 3266 3268
subst 3212 596 3213 3263 3269
subst 3212 3213 3209 3254 3270
subst 3211 983 3209 3271 3268
+ 3218 17
+ 3215 132
+ 3274 117
= 3275 1
+ 3208 626
+ 3215 2967
= 3278 3220
refl 3277
law 3280
subst 3279 626 594 3266 3281
+ 3274 1
+ 3215 133
= 3283 3284
* 17 3179
+ 3286 5
+ 3287 1
+ 3286 8
= 3288 3289
all 3290
spec 23 3208 1101
spec 3291 117 3292
spec 3285 17 3293
subst 3276 3277 3209 3282 3294
+ 1 117
= 3206 3296
= 3205 1
= 3205 133
refl 605
law 3300
subst 3299 595 3208 3260 3301
subst 3298 3231 3218 3239 3302
refl 3204
law 3304
subst 3297 605 3218 3303 3305
subst 3207 3273 3209 3295 3306
subst 3207 3209 983 3272 3307
= 3202 3296
refl 3200
law 3310
subst 3309 604 605 1101 3311
subst 3203 3204 983 3308 3312
* 5 237
+ 3314 591
= 1 3202
+ 3314 132
+ 3317 17
* 17 753
+ 3319 237
+ 3320 117
= 3321 1
+ 3314 138
+ 3319 3168
+ 3319 1
= 3324 3325
+ 237 1
+ 1 237
= 3327 3328
spec 15 132 1101
spec 3329 17 3330
refl 3323
law 3332
subst 3326 138 591 3331 3333
+ 3320 1
+ 3319 3327
= 3335 3336
* 117 3179
+ 3338 5
+ 3339 1
+ 3338 8
= 3340 3341
all 3342
spec 23 3314 1101
spec 3343 132 3344
spec 3337 17 3345
subst 3322 3323 3315 3334 3346
= 3201 1
+ 132 3314
spec 3329 3314 3330
= 3201 3327
spec 3258 5 3259
refl 604
law 3353
subst 3351 592 3314 3352 3354
subst 3348 3349 3317 3350 3355
subst 3309 604 3317 3356 3311
subst 3203 3318 3315 3347 3357
subst 3316 3200 3315 3358 3311
+ 591 3314
+ 117 237
+ 3361 3319
= 3362 1
+ 17 3317
+ 117 3325
+ 3319 118
= 3365 3366
spec 3227 3314 3228
spec 3367 132 3368
+ 17 3349
+ 237 3319
+ 117 3371
= 3372 118
refl 3370
law 3374
subst 3373 3349 3317 3350 3375
+ 3361 1
+ 117 3327
= 3377 3378
spec 3249 132 3250
spec 3379 3314 3380
subst 3363 3370 3364 3376 3381
subst 3363 3364 3315 3369 3382
+ 3361 3191
= 3384 3377
refl 593
law 3386
subst 3385 592 3314 3352 3387
+ 1 3191
= 3192 3389
refl 982
law 3391
subst 3390 138 591 3331 3392
subst 3199 593 3360 3388 3393
subst 3199 3360 3315 3383 3394
subst 3199 3315 3200 3359 3395
subst 3199 3200 983 3313 3396
mp 984 3198 3397
intro 3398
mp 3196 3197 3399
intro 3400
mp 3190 1101 3401
intro 3402
gen 3403
mp 608 1101 3404
intro 3405
dne 3406
mp 3177 1101 3407
intro 3408
gen 3409
mp 611 1101 3410
intro 3411
dne 3412
intro 3413
gen 3414
gen 3415
gen 3416
gen 3417
mp 1000 3167 3418
intro 3419
+ 753 3180
+ 237 3182
= 3421 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
= 3201 757
imp 3430 89
all 3431
imp 3432 89
spec 3427 5 1101
spec 3431 1 1101
+ 17 604
+ 17 605
= 3436 3437
+ 1 3201
+ 1 3205
= 3439 3440
= 3201 3205
imp 3441 3442
* 3179 117
+ 753 3444
+ 1 3445
= 3446 13
= 3445 5
imp 3447 3448
all 3449
spec 46 604 1101
spec 3450 605 3451
spec 3443 17 3452
+ 117 3201
= 3454 1
+ 117 3205
= 1 3456
= 3456 1
= 3456 118
refl 3437
law 3460
subst 3459 605 3218 3303 3461
subst 3458 3219 3209 3230 3462
subst 3457 3437 3209 3463 3461
subst 3212 3209 3437 3464 3271
subst 3199 983 3437 3465 1101
= 1 3192
subst 3467 982 3315 3395 3392
= 3454 118
refl 3436
law 3470
subst 3469 604 3317 3356 3471
subst 3455 3364 3315 3369 3472
subst 3455 3315 982 3468 3473
subst 3455 982 3437 3466 3474
mp 3438 3453 3475
mp 606 3435 3476
intro 3477
mp 3433 3434 3478
intro 3479
mp 3429 1101 3480
intro 3481
gen 3482
mp 986 1101 3483
intro 3484
dne 3485
mp 764 1101 3486
intro 3487
gen 3488
mp 989 1101 3489
intro 3490
dne 3491
intro 3492
gen 3493
gen 3494
gen 3495
gen 3496
mp 995 3420 3497
intro 3498
spec 356 1 1101
mp 353 1101 1101
intro 3501
intro 3502
mp 355 3500 3503
intro 3504
dne 3505
spec 3126 1 3127
= 961 2959
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
+ 132 347
= 961 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 2876 969
imp 3522 3523
spec 3014 1 3015
spec 3013 5 3525
spec 3524 0 3526
= 3023 3515
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 2876 3534
spec 3082 5 3083
spec 3535 1 3536
mp 969 3537 1101
mp 3080 3527 3538
= 347 17
imp 3540 89
all 3541
imp 3542 89
spec 3031 5 3032
imp 945 3543
imp 3543 945
imp 3546 89
imp 3545 3547
spec 356 5 1101
mp 3545 1101 1101
intro 3550
intro 3551
mp 3548 3549 3552
intro 3553
dne 3554
mp 945 3555 1101
mp 3543 3544 3556
mp 3514 3539 3557
mp 3030 3507 3558
mp 351 3506 3559
intro 3560
mp 970 1101 3561
mp 3546 1101 1101
intro 3563
intro 3564
mp 3548 3549 3565
intro 3566
dne 3567
spec 3126 5 3127
= 2935 962
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 969 3576
imp 2942 3577
all 3578
spec 3014 5 3015
spec 3579 1 3580
spec 3012 0 3581
spec 3082 1 3083
spec 3081 5 3583
mp 3080 3584 3538
mp 969 3582 3585
spec 3031 1 3032
mp 352 1101 1101
intro 3588
intro 3589
mp 355 3500 3590
intro 3591
dne 3592
mp 345 3593 1101
mp 351 3587 3594
mp 3030 3586 3595
mp 3514 3569 3596
mp 3543 3568 3597
intro 3598
mp 971 3562 3599
intro 3600
intro 3601
mp 975 1101 3602
+ 51 960
= 3604 962
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
+ 51 347
= 961 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
= 2869 3612
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3611 2876
imp 3626 3627
spec 3579 51 3580
spec 3628 1 3629
imp 916 89
all 3631
imp 824 89
all 3633
imp 3634 89
spec 578 5 1101
spec 3635 346 3636
imp 366 317
= 377 132
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 376 3643
imp 3644 89
imp 372 3645
imp 3646 89
imp 3638 3647
imp 3648 89
imp 3649 389
imp 2880 89
all 3650
imp 3651 3652
imp 3652 3651
imp 3654 89
imp 3653 3655
spec 847 17 1101
mp 3653 1101 1101
intro 3658
intro 3659
mp 3656 3657 3660
intro 3661
dne 3662
mp 3651 3663 1101
spec 3650 1 3664
mp 916 3665 1101
spec 3081 17 3583
+ 237 347
= 3023 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3649 3675
= 1 132
imp 493 3677
= 546 237
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 231 3683
imp 3684 89
imp 521 3685
imp 3686 89
imp 3678 3687
imp 3688 89
+ 753 304
= 422 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3689 3697
all 3698
spec 568 17 1101
spec 3699 346 3700
spec 3676 1 3701
mp 916 3702 1101
mp 3534 3667 3703
subst 3576 1 51 3666 3704
mp 3626 1101 3705
intro 3706
gen 3707
mp 3632 3637 3708
intro 3709
dne 3710
mp 3619 3630 3711
= 3023 3612
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
spec 3081 51 3583
imp 388 89
all 3721
spec 578 1 1101
spec 577 346 3723
imp 946 918
imp 918 946
imp 3726 89
imp 3725 3727
spec 847 5 1101
mp 3725 1101 1101
intro 3730
intro 3731
mp 3728 3729 3732
intro 3733
dne 3734
imp 2880 945
imp 945 2880
imp 3737 89
imp 3736 3738
mp 3737 1101 1101
intro 3740
intro 3741
mp 3739 1101 3742
intro 3743
dne 3744
mp 945 3745 1101
mp 2880 1101 3746
intro 3747
mp 946 3735 3748
spec 917 1 3749
mp 388 3750 1101
imp 916 3534
+ 237 304
= 422 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 824 3760
all 3761
spec 568 5 1101
spec 3762 346 3763
spec 3752 1 3764
mp 388 3765 1101
mp 3080 3584 3766
subst 2876 1 51 3751 3767
mp 3619 1101 3768
intro 3769
gen 3770
mp 3722 3724 3771
intro 3772
dne 3773
mp 3719 3720 3774
mp 3611 3712 3775
mp 969 1101 3776
intro 3777
= 2869 2959
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 2982 2876
imp 3785 3786
spec 3579 0 3580
spec 3787 1 3788
mp 3514 3789 3557
spec 3081 0 3583
mp 970 1101 1101
intro 3792
intro 3793
mp 973 1101 3794
intro 3795
dne 3796
mp 945 3797 1101
mp 345 3593 3798
mp 351 3587 3799
mp 3030 3791 3800
mp 2982 3790 3801
mp 969 1101 3802
intro 3803
mp 946 3778 3804
intro 3805
dne 3806
intro 3807
mp 976 3603 3808
intro 3809
gen 3810
gen 3811
mp 981 3499 3812
intro 3813
imp 366 389
= 377 51
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 376 3820
imp 3821 89
imp 372 3822
imp 3823 89
imp 3815 3824
imp 3825 89
imp 3826 389
all 3827
imp 959 3828
imp 3828 959
imp 3830 89
imp 3829 3831
spec 847 51 1101
mp 3830 1101 1101
intro 3834
intro 3835
mp 3832 3833 3836
intro 3837
dne 3838
= 1762 346
imp 3840 89
all 3841
imp 3842 89
= 3604 3612
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
+ 51 69
+ 51 70
= 3851 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
= 1762 5
imp 3860 89
all 3861
imp 3862 89
imp 493 389
= 546 51
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 231 3869
imp 3870 89
imp 521 3871
imp 3872 89
imp 3864 3873
imp 3874 89
imp 3875 389
all 3876
imp 3863 3877
imp 3859 3878
= 3851 805
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3875 544
all 3887
imp 191 3888
imp 3886 3889
all 3890
spec 830 51 1101
spec 3891 51 3892
spec 3879 346 3893
= 3023 962
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
spec 699 346 1101
spec 3901 51 3902
mp 3850 3894 3903
+ 346 0
= 3905 346
spec 3841 0 1101
= 3905 1
= 1 346
refl 346
law 3910
subst 3909 346 1325 1693 3911
+ 1 0
= 3905 3913
refl 3905
law 3915
subst 3914 346 1325 1693 3916
subst 3908 1663 1325 1667 3917
subst 3908 1325 346 3912 3918
mp 3906 3907 3919
intro 3920
mp 3843 3904 3921
mp 3828 3839 3922
mp 959 3814 3923
intro 3924
imp 941 89
imp 3926 933
imp 933 3926
imp 3928 89
imp 3927 3929
spec 847 59 1101
mp 3928 1101 1101
intro 3932
intro 3933
mp 3930 3931 3934
intro 3935
dne 3936
= 1 153
imp 366 3938
= 377 151
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 376 3944
imp 3945 89
imp 372 3946
imp 3947 89
imp 3939 3948
imp 3949 89
imp 3950 389
all 3951
imp 842 3952
imp 3652 3953
spec 936 5 1101
spec 3954 1 3955
mp 946 3735 1101
mp 918 3956 3957
spec 847 1 1101
mp 843 1101 1101
intro 3960
intro 3961
mp 846 3959 3962
intro 3963
dne 3964
mp 840 3965 1101
mp 842 3958 3966
mp 933 3937 3967
mp 941 3968 1101
intro 3969
dne 3970
intro 3971
intro 3972
mp 948 1101 3973
= 499 341
imp 3975 89
all 3976
imp 3977 89
= 347 499
imp 3979 89
all 3980
imp 3981 89
imp 3978 3982
imp 3982 3978
imp 3984 89
imp 3983 3985
spec 356 69 1101
mp 3984 1101 1101
intro 3988
intro 3989
mp 3986 3987 3990
intro 3991
dne 3992
* 346 2741
= 3994 69
spec 3980 2741 1101
* 5 117
* 346 3997
= 3998 1
* 17 347
* 117 960
= 4001 304
refl 4000
law 4003
subst 4002 347 5 1101 4004
+ 2741 2741
= 1 4001
= 4001 1
* 17 341
* 117 1176
= 4010 1
+ 153 153
= 4012 1
+ 2741 70
+ 3997 153
+ 3997 1
= 4015 4016
* 1 117
= 304 4018
spec 66 17 1101
spec 4019 1 4020
refl 4014
law 4022
subst 4017 70 2741 4021 4023
+ 1 153
= 4012 4025
refl 2651
law 4027
subst 4026 70 2741 4021 4028
subst 4013 4014 4006 4024 4029
* 132 8
+ 274 439
= 4031 4032
all 4033
spec 74 17 1101
spec 4034 1 4035
spec 2515 1 4036
subst 4011 2651 4006 4030 4037
subst 4002 347 341 2070 4004
subst 4008 4009 4006 4038 4039
subst 4007 4000 4006 4040 4004
* 1325 2741
* 1325 3997
= 4043 1
* 51 2741
+ 4045 4045
* 51 3997
+ 4047 4047
= 4048 1
+ 2741 4045
+ 3997 4047
= 4051 4016
spec 56 2741 1101
refl 4050
law 4054
subst 4052 4045 2741 4053 4055
+ 1 4047
= 4048 4057
refl 4046
law 4059
subst 4058 4045 2741 4053 4060
subst 4049 4050 4006 4056 4061
spec 1406 2741 1412
subst 4044 4046 4006 4062 4063
* 1 3997
= 3998 4065
refl 3994
law 4067
subst 4066 346 1325 1693 4068
subst 3999 4042 4006 4064 4069
subst 3999 4006 4000 4041 4070
subst 3999 4000 69 4005 4071
mp 3995 3996 4072
intro 4073
mp 3982 3993 4074
mp 3978 1101 4075
intro 4076
gen 4077
mp 350 3594 4078
intro 4079
dne 4080
intro 4081
mp 946 1101 1101
mp 345 4082 4083
mp 941 1101 4084
intro 4085
* 346 64
= 4087 69
spec 3980 64 1101
* 5 17
* 346 4090
= 4091 1
* 347 5
* 960 17
= 4094 2741
refl 4093
law 4096
subst 4095 347 17 1101 4097
+ 64 64
= 1 4094
= 4094 1
* 341 5
* 1176 1
+ 59 59
= 4103 4104
spec 80 1 1101
spec 79 1 4106
spec 4105 5 4107
subst 4095 347 341 2070 4097
subst 4101 4102 4099 4108 4109
subst 4100 4093 4099 4110 4097
* 1325 64
* 1325 4090
= 4113 1
* 51 64
+ 4115 4115
* 51 4090
+ 4117 4117
= 4118 1
+ 64 4115
+ 4090 4117
+ 4090 1
= 4121 4122
spec 56 64 1101
refl 4120
law 4125
subst 4123 4115 64 4124 4126
+ 1 4117
= 4118 4128
refl 4116
law 4130
subst 4129 4115 64 4124 4131
subst 4119 4120 4099 4127 4132
spec 1406 64 1412
subst 4114 4116 4099 4133 4134
* 1 4090
= 4091 4136
refl 4087
law 4138
subst 4137 346 1325 1693 4139
subst 4092 4112 4099 4135 4140
subst 4092 4099 4093 4111 4141
subst 4092 4093 69 4098 4142
mp 4088 4089 4143
intro 4144
mp 3982 3993 4145
mp 3978 1101 4146
intro 4147
gen 4148
mp 3542 3556 4149
intro 4150
dne 4151
mp 941 1101 4152
intro 4153
mp 946 4086 4154
intro 4155
dne 4156
intro 4157
mp 949 3974 4158
intro 4159
gen 4160
gen 4161
mp 954 3925 4162
intro 4163
+ 499 960
= 4165 3612
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
+ 264 69
= 4173 3852
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
= 1 499
imp 493 4181
= 546 264
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 231 4187
imp 4188 89
imp 521 4189
imp 4190 89
imp 4182 4191
imp 4192 89
imp 4193 389
all 4194
imp 3863 4195
imp 4180 4196
* 237 132
+ 4198 69
= 4199 805
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
= 1 264
imp 493 4207
= 546 4198
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 231 4213
imp 4214 89
imp 521 4215
imp 4216 89
imp 4208 4217
imp 4218 89
imp 4219 544
all 4220
imp 191 4221
imp 4206 4222
all 4223
spec 830 59 1101
spec 4224 51 4225
spec 4197 346 4226
+ 264 960
= 4228 962
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
+ 2668 347
= 3023 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
refl 59
law 4244
+ 2434 347
= 4228 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 969 4253
imp 3626 4254
= 2935 3612
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
+ 888 960
= 4263 4246
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 969 4270
imp 4262 4271
all 4272
+ 753 960
= 4274 3515
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
* 753 117
+ 4282 960
+ 151 347
= 4283 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 969 4291
imp 4281 4292
all 4293
all 4294
= 2935 3515
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
= 4263 4284
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 969 4309
imp 4302 4310
all 4311
all 4312
all 4313
spec 903 346 1101
spec 4314 5 4315
spec 4295 51 4316
spec 4273 1 4317
spec 4255 51 4318
spec 3650 1 1101
mp 916 4320 1101
subst 3576 1 51 4321 3704
mp 3626 1101 4322
intro 4323
gen 4324
mp 3632 3637 4325
intro 4326
dne 4327
mp 3619 4319 4328
spec 917 1 1101
mp 388 4330 1101
subst 2876 1 51 4331 3767
mp 3619 1101 4332
intro 4333
gen 4334
mp 3722 3724 4335
intro 4336
dne 4337
mp 3719 4329 4338
subst 4243 59 59 4245 4339
subst 4235 2668 51 2697 4340
mp 4172 4227 4341
mp 3843 4342 3921
intro 4343
intro 4344
gen 4345
gen 4346
mp 937 4164 4347
intro 4348
+ 264 754
= 4350 890
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
+ 264 756
= 889 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
* 753 132
+ 4366 3180
+ 4198 3182
= 4367 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
+ 4198 3180
+ 17 3182
= 4376 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
= 4367 4377
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4384 4391
imp 4375 4392
* 3179 237
v n8
* 4395 5
+ 4394 4396
* 4395 1
+ 117 4398
= 4397 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
+ 117 4396
+ 17 4398
= 4407 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
= 4397 4408
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4415 4422
imp 4406 4423
all 4424
v n9
* 4426 5
+ 132 4427
* 4426 1
+ 117 4429
= 4428 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
+ 117 4427
+ 17 4429
= 4438 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
= 4428 4439
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4446 4453
imp 4437 4454
all 4455
all 4456
spec 689 132 1101
spec 4457 153 4458
spec 4425 69 4459
spec 4393 70 4460
+ 3191 3180
* 237 17
+ 4463 3182
= 4462 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 3429 4471
+ 3179 4396
= 4473 4399
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
* 3179 17
+ 4481 4396
+ 499 4398
= 4482 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4480 4490
all 4491
+ 151 4427
+ 499 4429
= 4493 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4437 4501
all 4502
all 4503
spec 861 132 1101
spec 4504 117 4505
spec 4492 17 4506
spec 4472 5 4507
mp 764 4508 1101
mp 4365 4461 4509
+ 132 3180
+ 117 3182
= 4511 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
+ 863 3180
+ 865 3182
= 4520 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4519 4528
+ 237 4396
= 4530 4399
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
* 17 237
+ 4538 4396
+ 865 4398
= 4539 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4537 4547
all 4548
+ 863 4427
+ 865 4429
= 4550 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4437 4558
all 4559
all 4560
spec 877 132 1101
spec 4561 5 4562
spec 4549 1 4563
spec 4529 17 4564
mp 887 4565 1101
mp 4357 4510 4566
intro 4567
intro 4568
gen 4569
gen 4570
gen 4571
gen 4572
gen 4573
mp 904 4349 4574
intro 4575
* 117 237
+ 4577 754
* 117 132
+ 4579 756
= 4578 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
* 132 753
+ 4588 3180
* 132 237
+ 4590 3182
= 4589 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
* 753 499
+ 4577 4599
= 4600 4580
imp 4601 89
all 4602
imp 4603 89
spec 4596 69 1101
* 237 69
+ 863 4606
* 237 70
+ 865 4608
= 4607 4609
spec 4602 70 1101
= 4600 1
* 17 604
* 117 3201
= 4614 1
* 17 605
* 117 3205
= 4617 1
* 1 4538
+ 4619 865
* 753 153
+ 4579 4621
= 1 4622
= 4622 1
+ 865 4619
+ 4579 1
+ 1 4579
= 4626 4627
spec 15 865 1101
spec 4628 4619 4629
= 4622 4626
= 4621 1
* 237 2741
* 753 3997
= 4634 1
* 1 4463
* 5 4282
= 4637 59
spec 3258 17 3259
refl 4636
law 4640
subst 4638 4463 4538 4639 4641
* 3208 17
* 3215 1
* 5 756
= 4644 4645
spec 86 1 1101
spec 85 237 4647
spec 4646 17 4648
* 595 17
* 754 117
= 4651 4018
refl 4650
law 4653
subst 4652 595 3208 3260 4654
= 1 4651
* 754 1
* 753 59
= 4657 4658
* 3180 1
* 3179 59
= 4660 4661
all 4662
spec 86 237 1101
spec 4663 1 4664
spec 4659 17 4665
subst 4656 4650 4633 4666 4654
subst 4635 4650 4643 4655 4667
subst 4635 4643 4636 4649 4668
subst 4635 4636 4619 4642 4669
= 4621 756
refl 4608
law 4672
subst 4671 70 2741 4021 4673
subst 4632 4633 4619 4670 4674
refl 4609
law 4676
subst 4631 4608 4619 4675 4677
subst 4624 4625 4620 4630 4678
subst 4623 4609 4620 4679 4677
* 17 3218
* 117 3274
= 4682 1
* 17 3208
+ 4684 865
* 117 3215
+ 4686 4579
= 4687 4627
= 4686 1
* 2741 237
* 3997 1
* 5 304
= 4691 4692
spec 85 17 4647
spec 4693 237 4694
* 70 237
* 153 753
= 4697 3257
refl 4696
law 4699
subst 4698 70 2741 4021 4700
= 1 4697
* 153 1
* 117 59
= 4703 4704
* 274 1
* 132 59
= 4706 4707
all 4708
spec 86 17 1101
spec 4709 1 4710
spec 4705 237 4711
subst 4702 4696 4684 4712 4700
subst 4689 4696 4690 4701 4713
subst 4689 4690 4619 4695 4714
refl 4685
law 4716
subst 4688 4684 4619 4715 4717
* 117 3220
+ 4686 304
= 4719 4720
spec 4034 3208 4035
spec 4721 117 4722
subst 4683 4685 4620 4718 4723
= 4617 304
refl 4616
law 4726
subst 4725 605 3218 3303 4727
subst 4618 4681 4620 4724 4728
subst 4618 4620 4609 4680 4729
= 4614 304
refl 4613
law 4732
subst 4731 604 605 1101 4733
subst 4615 4616 4609 4730 4734
* 5 4538
+ 4736 863
= 1 4614
* 17 3317
* 117 3320
= 4740 1
* 17 3314
+ 4742 863
* 117 3319
+ 4744 4577
+ 1 4577
= 4745 4746
= 4744 1
* 4090 237
* 865 1
* 17 304
= 4750 4751
all 4705
spec 86 5 1101
spec 4753 17 4754
spec 4752 237 4755
* 69 237
* 499 753
= 4758 3257
spec 4019 5 4020
refl 4757
law 4761
subst 4759 69 4090 4760 4762
= 1 4758
* 499 1
* 117 70
= 4765 4766
spec 4709 5 4710
spec 4767 237 4768
subst 4764 4757 4742 4769 4762
subst 4748 4757 4749 4763 4770
subst 4748 4749 4736 4756 4771
refl 4743
law 4773
subst 4747 4742 4736 4772 4774
* 117 3325
+ 4744 304
= 4776 4777
spec 4034 3314 4035
spec 4778 132 4779
subst 4741 4743 4737 4775 4780
subst 4731 604 3317 3356 4733
subst 4615 4739 4737 4781 4782
subst 4738 4613 4737 4783 4733
+ 863 4736
+ 4577 1
= 4786 4746
spec 15 863 1101
spec 4787 4736 4788
= 4600 4786
= 4599 1
* 237 4090
* 753 865
= 4793 1
* 5 4463
* 17 4282
= 4796 70
refl 4795
law 4798
subst 4797 4463 4538 4639 4799
* 3314 17
* 3319 1
* 17 756
= 4802 4803
spec 4753 237 4754
spec 4804 17 4805
* 592 17
* 3191 117
= 4808 4018
refl 4807
law 4810
subst 4809 592 3314 3352 4811
= 1 4808
* 3191 1
* 753 70
= 4814 4815
spec 4663 5 4664
spec 4816 17 4817
subst 4813 4807 4792 4818 4811
subst 4794 4807 4801 4812 4819
subst 4794 4801 4795 4806 4820
subst 4794 4795 4736 4800 4821
= 4599 756
refl 4606
law 4824
subst 4823 69 4090 4760 4825
subst 4791 4792 4736 4822 4826
refl 4607
law 4828
subst 4790 4606 4736 4827 4829
subst 4612 4785 4737 4789 4830
subst 4612 4737 4613 4784 4831
subst 4612 4613 4609 4735 4832
mp 4610 4611 4833
intro 4834
mp 4604 4605 4835
intro 4836
mp 4598 1101 4837
intro 4838
gen 4839
mp 608 1101 4840
intro 4841
dne 4842
mp 4587 1101 4843
intro 4844
gen 4845
mp 611 1101 4846
intro 4847
dne 4848
intro 4849
gen 4850
gen 4851
gen 4852
gen 4853
mp 878 4576 4854
intro 4855
+ 888 4599
= 4857 4358
imp 4858 89
all 4859
imp 4860 89
spec 4373 69 1101
+ 151 4606
+ 499 4608
= 4863 4864
spec 4859 70 1101
= 4857 1
* 604 17
* 3201 117
= 4869 1
* 605 17
* 3205 117
= 4872 1
+ 264 4621
= 1 4874
= 4874 1
+ 1 4621
= 4874 4877
* 1 132
= 439 4879
spec 66 117 1101
spec 4880 17 4881
refl 4864
law 4883
subst 4878 499 865 4882 4884
subst 4876 4609 4625 4678 4885
subst 4876 4625 4620 4630 4886
subst 4875 4864 4620 4887 4884
* 3218 17
* 3274 117
= 4890 1
+ 4643 499
* 3215 117
+ 4893 264
= 4894 1
+ 4619 499
* 117 753
* 5 4897
+ 4898 264
+ 4898 1
= 4899 4900
refl 4896
law 4902
subst 4901 499 865 4882 4903
+ 1 264
= 4894 4905
= 4893 1
subst 4907 4636 4619 4642 4649
refl 4892
law 4909
subst 4906 4643 4619 4908 4910
subst 4895 4896 4620 4904 4911
* 3274 1
+ 4644 439
= 4913 4914
* 3287 1
* 3286 1
+ 4917 59
= 4916 4918
all 4919
spec 80 3208 1101
spec 4920 117 4921
spec 4915 17 4922
subst 4891 4892 4620 4912 4923
= 4872 4018
refl 4871
law 4926
subst 4925 605 3218 3303 4927
subst 4873 4889 4620 4924 4928
subst 4873 4620 4864 4888 4929
= 4869 4018
refl 4868
law 4932
subst 4931 604 605 1101 4933
subst 4870 4871 4864 4930 4934
= 1 4869
* 3317 17
* 3320 117
= 4938 1
+ 4801 151
* 3319 117
+ 4941 888
= 4942 1
+ 4736 151
* 17 4897
+ 4945 888
+ 4945 1
= 4946 4947
= 595 3208
spec 66 132 1101
spec 4949 17 4950
refl 4944
law 4952
subst 4948 151 863 4951 4953
+ 1 888
= 4942 4955
= 4941 1
subst 4957 4795 4736 4800 4806
refl 4940
law 4959
subst 4956 4801 4736 4958 4960
subst 4943 4944 4737 4954 4961
* 3320 1
+ 4802 595
= 4963 4964
* 3339 1
* 3338 1
+ 4967 59
= 4966 4968
all 4969
spec 80 3314 1101
spec 4970 132 4971
spec 4965 17 4972
subst 4939 4940 4737 4962 4973
subst 4931 604 3317 3356 4933
subst 4870 4937 4737 4974 4975
subst 4936 4868 4737 4976 4933
+ 1 4599
= 4857 4978
refl 4863
law 4980
subst 4979 151 863 4951 4981
subst 4867 4607 4785 4830 4982
subst 4867 4785 4737 4789 4983
subst 4867 4737 4868 4977 4984
subst 4867 4868 4864 4935 4985
mp 4865 4866 4986
intro 4987
mp 4861 4862 4988
intro 4989
mp 4375 1101 4990
intro 4991
gen 4992
mp 608 1101 4993
intro 4994
dne 4995
mp 4365 1101 4996
intro 4997
gen 4998
mp 611 1101 4999
intro 5000
dne 5001
intro 5002
gen 5003
gen 5004
gen 5005
gen 5006
mp 862 4856 5007
intro 5008
imp 916 390
spec 392 5 1101
spec 5010 1 5011
mp 388 5012 1101
imp 196 3543
imp 3543 196
imp 5015 89
imp 5014 5016
= 347 117
imp 5018 89
all 5019
imp 5020 89
imp 196 5021
imp 5021 196
imp 5023 89
imp 5022 5024
imp 5025 89
imp 916 5026
= 70 132
imp 5028 89
all 5029
imp 5030 89
imp 196 5031
imp 5031 196
imp 5033 89
imp 5032 5034
imp 5035 89
imp 824 5036
all 5037
spec 802 5 1101
spec 5038 346 5039
spec 5027 1 5040
mp 388 5041 1101
mp 5014 1101 1101
intro 5043
intro 5044
mp 5017 5042 5045
intro 5046
dne 5047
mp 196 5048 1101
mp 3543 3568 5049
mp 945 1101 5050
intro 5051
mp 197 5013 5052
intro 5053
gen 5054
intro 5055
mp 843 1101 5056
= 0 51
= 221 51
imp 5059 89
all 5060
imp 5061 89
= 0 1
imp 5063 89
imp 225 5064
spec 194 0 1101
spec 5065 51 5066
spec 364 0 1101
mp 5062 5067 5068
imp 916 196
all 5070
imp 945 5071
imp 5071 945
imp 5073 89
imp 5072 5074
spec 838 5 1101
mp 5072 1101 1101
intro 5077
intro 5078
mp 5075 5076 5079
intro 5080
dne 5081
mp 945 5082 1101
spec 5070 1 5083
mp 388 5084 1101
refl 1
law 5086
subst 367 1 0 5085 5087
subst 5063 1 51 4331 5088
mp 5058 5069 5089
mp 89 1101 5090
intro 5091
gen 5092
mp 3722 3724 5093
intro 5094
dne 5095
intro 5096
intro 5097
mp 844 5057 5098
intro 5099
gen 5100
mp 848 5009 5101
intro 5102
+ 117 69
+ 0 70
= 5104 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 557 196
all 5113
imp 225 5114
imp 5112 5115
spec 830 1 1101
spec 829 0 5117
spec 5116 346 5118
mp 3030 5119 3595
= 1325 346
spec 370 51 1101
mp 5121 5122 3912
intro 5123
mp 372 5120 5124
intro 5125
mp 834 1101 5126
spec 5070 1 1101
mp 388 5128 1101
subst 2876 1 0 5129 3767
mp 3514 1101 5130
intro 5131
gen 5132
mp 3722 3724 5133
intro 5134
dne 5135
mp 3030 3507 5136
mp 351 3506 5137
intro 5138
mp 835 5127 5139
intro 5140
gen 5141
mp 839 5103 5142
intro 5143
= 259 17
imp 5145 89
all 5146
imp 5147 89
= 174 132
imp 5149 89
all 5150
imp 5151 89
imp 498 109
imp 5152 5153
imp 677 5154
all 5155
spec 667 5 1101
spec 5156 1 5157
spec 665 17 5158
+ 237 153
= 5160 558
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
+ 753 439
= 438 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
+ 753 274
= 5176 440
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 447
imp 5175 5184
+ 117 756
= 3205 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
= 3205 880
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 887 5200
imp 5193 5201
all 5202
all 5203
spec 689 5 1101
spec 5204 1 5205
spec 687 117 5206
spec 5185 17 5207
imp 293 3677
= 323 237
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 322 5214
imp 5215 89
imp 299 5216
imp 5217 89
imp 5209 5218
imp 5219 89
= 448 5168
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5220 5227
= 1 237
imp 493 5229
= 546 753
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 231 5235
imp 5236 89
imp 521 5237
imp 5238 89
imp 5230 5239
imp 5240 89
+ 3179 304
= 422 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5241 5249
all 5250
spec 568 117 1101
spec 5251 5 5252
spec 5228 1 5253
mp 824 5254 1101
mp 3760 5208 5255
mp 5167 5256 1101
mp 565 5159 5257
mp 821 1101 1101
intro 5259
intro 5260
mp 823 1101 5261
intro 5262
dne 5263
= 221 258
imp 5265 89
all 5266
imp 5267 89
= 221 235
imp 5269 89
all 5270
imp 5271 89
= 236 5
imp 5273 89
all 5274
imp 5275 89
imp 5276 225
imp 5272 5277
imp 113 225
imp 521 5279
all 5280
spec 130 51 1101
spec 5281 173 5282
spec 5278 5 5283
= 2 117
imp 5285 89
all 5286
imp 5287 89
imp 102 364
spec 180 0 1101
spec 5289 17 5290
spec 102 17 1101
mp 5288 5291 5292
mp 5268 5284 5293
mp 5148 5294 1101
mp 521 5264 5295
mp 231 1101 1101
intro 5297
intro 5298
mp 819 5296 5299
intro 5300
dne 5301
mp 231 5258 5302
mp 5148 5303 1101
intro 5304
gen 5305
intro 5306
intro 5307
gen 5308
gen 5309
gen 5310
mp 831 5144 5311
intro 5312
+ 132 153
= 5314 423
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
+ 0 439
= 448 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 411
spec 436 5 1101
spec 5330 17 5331
+ 237 274
= 5333 440
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
+ 17 592
= 5341 605
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 677 5348
all 5349
spec 459 5 1101
spec 5350 1 5351
spec 457 17 5352
+ 237 439
= 448 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 334 5361
spec 3699 5 3700
spec 5362 1 5363
mp 557 5364 1101
mp 565 5353 5365
subst 5340 1 0 1101 5366
mp 5321 5332 5367
intro 5368
mp 795 1101 5369
imp 293 196
= 323 0
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 322 5376
imp 5377 89
imp 299 5378
imp 5379 89
imp 5371 5380
imp 5381 89
imp 5382 89
all 5383
imp 787 89
all 5385
imp 5386 89
spec 578 0 1101
spec 5387 5 5388
= 117 0
imp 5390 196
= 221 132
imp 5392 89
all 5393
imp 5394 89
+ 439 5
= 5396 0
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 498 5401
imp 5402 89
imp 5395 5403
imp 5404 89
imp 5391 5405
imp 5406 89
imp 5407 196
spec 789 17 1101
spec 5408 1 5409
mp 5382 5410 1101
= 5333 5322
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 109
imp 109 5418
imp 5420 89
imp 5419 5421
= 17 132
imp 5390 5423
= 259 132
imp 5425 89
all 5426
imp 5427 89
+ 439 117
= 5429 237
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
imp 5395 5436
imp 5437 89
imp 5424 5438
imp 5439 89
+ 753 592
+ 0 595
= 5441 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 281
imp 281 5449
imp 5451 89
imp 5450 5452
imp 5453 89
imp 5407 5454
imp 5440 5455
= 5 237
imp 718 5457
= 728 753
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 727 5463
imp 5464 89
imp 723 5465
imp 5466 89
imp 5458 5467
imp 5468 89
imp 718 196
= 741 0
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 273 5475
imp 5476 89
imp 723 5477
imp 5478 89
imp 5470 5479
imp 5480 89
+ 3179 754
+ 0 756
= 5482 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 109
imp 109 5490
imp 5492 89
imp 5491 5493
imp 5494 89
imp 5481 5495
imp 5469 5496
all 5497
= 237 0
= 5 753
imp 5499 5500
= 221 753
imp 5502 89
all 5503
imp 5504 89
= 174 753
imp 5506 89
all 5507
imp 5508 89
+ 756 17
= 5510 3179
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5509 5515
imp 5516 89
imp 5505 5517
imp 5518 89
imp 5501 5519
imp 5520 89
imp 5499 544
= 7 753
imp 5523 89
all 5524
imp 5525 89
+ 756 5
= 5527 117
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5505 5534
imp 5535 89
imp 5522 5536
imp 5537 89
+ 4395 3180
+ 132 3182
= 5539 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 109
imp 109 5547
imp 5549 89
imp 5548 5550
imp 5551 89
imp 5538 5552
imp 5521 5553
all 5554
all 5555
= 753 0
imp 5557 294
= 221 3179
imp 5559 89
all 5560
imp 5561 89
= 174 3179
imp 5563 89
all 5564
imp 5565 89
+ 3182 17
= 5567 132
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5566 5572
imp 5573 89
imp 5562 5574
imp 5575 89
imp 5558 5576
imp 5577 89
imp 5557 544
= 7 3179
imp 5580 89
all 5581
imp 5582 89
+ 3182 5
= 5584 117
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5562 5591
imp 5592 89
imp 5579 5593
imp 5594 89
+ 132 4398
= 4530 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 109
imp 109 5603
imp 5605 89
imp 5604 5606
imp 5607 89
imp 5595 5608
imp 5578 5609
all 5610
all 5611
all 5612
spec 775 17 1101
spec 5613 117 5614
spec 5556 0 5615
spec 5498 5 5616
spec 5456 1 5617
mp 316 5618 1101
mp 5382 5619 1101
mp 5419 1101 1101
intro 5621
intro 5622
mp 5422 5620 5623
intro 5624
dne 5625
= 304 132
imp 5627 89
all 5628
imp 5629 89
= 439 5
imp 5631 89
all 5632
imp 5633 89
= 5341 5442
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5634 5641
spec 624 17 1101
spec 5642 117 5643
mp 5630 5644 1101
mp 5418 5626 5645
subst 281 1 0 5411 5646
mp 493 1101 5647
intro 5648
gen 5649
mp 5384 5389 5650
intro 5651
dne 5652
intro 5653
mp 796 5370 5654
intro 5655
intro 5656
gen 5657
gen 5658
gen 5659
mp 803 5313 5660
intro 5661
= 0 0
imp 493 5663
+ 70 0
= 5665 0
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 521 5670
imp 5671 89
imp 521 5672
imp 5673 89
imp 5664 5674
imp 5675 89
= 305 0
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 303 5681
imp 5682 89
imp 299 5683
imp 5684 89
imp 494 5685
imp 5686 89
imp 5382 109
imp 5687 5688
imp 5390 493
+ 439 17
= 5691 0
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5152 5696
imp 5697 89
imp 5395 5698
imp 5699 89
imp 5690 5700
imp 5701 89
imp 5407 109
imp 5702 5703
all 5704
all 5689
all 5706
spec 339 0 1101
spec 5707 5 5708
spec 5705 1 5709
spec 5689 0 5710
mp 787 5711 1101
refl 0
law 5713
intro 5714
mp 5664 1101 5715
mp 521 1101 1101
* 5 0
+ 5718 0
= 5719 0
spec 5667 0 1101
* 17 0
+ 5722 0
= 5723 1
+ 0 0
add0 0
law 5726
= 5723 3913
mul0 5
law 5729
refl 5719
law 5731
subst 5728 5718 0 5730 5732
subst 5724 5725 0 5727 5733
mp 5720 5721 5734
intro 5735
mp 5669 5717 5736
intro 5737
intro 5738
mp 5673 5716 5739
intro 5740
mp 5676 5712 5741
intro 5742
gen 5743
gen 5744
mp 790 5662 5745
intro 5746
imp 718 89
= 4511 4377
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
= 259 753
imp 5756 89
all 5757
imp 5758 89
imp 5526 281
imp 5759 5760
imp 5755 5761
imp 5583 109
imp 5566 5763
imp 4415 5764
all 5765
spec 667 132 1101
spec 5766 5 5767
spec 5762 1 5768
= 755 880
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
+ 237 756
= 879 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
+ 753 3182
= 4511 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
= 3421 4377
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 5755
imp 5792 5800
= 4530 4408
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 4415 5808
imp 4537 5809
all 5810
spec 4457 5 4458
spec 5811 117 5812
spec 5801 1 5813
imp 5499 3677
= 5527 237
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5526 5820
imp 5821 89
imp 5505 5822
imp 5823 89
imp 5815 5824
imp 5825 89
+ 17 3180
= 5827 5785
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5826 5834
spec 5251 132 5252
spec 5835 5 5836
mp 739 5837 1101
mp 5784 5814 5838
+ 237 3180
= 5840 4377
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 5799
imp 3429 5848
= 4473 4408
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 4415 5856
imp 4480 5857
all 5858
spec 4457 117 4458
spec 5859 17 5860
spec 5849 1 5861
mp 764 5862 1101
+ 17 754
= 5864 757
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 117 3180
= 5872 4377
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
= 5827 4512
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5879 5886
+ 17 4396
= 5888 4399
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 4415 5895
all 5896
spec 459 132 1101
spec 5897 1 5898
spec 5887 17 5899
imp 5499 317
= 5527 132
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5526 5906
imp 5907 89
imp 5505 5908
imp 5909 89
imp 5901 5910
imp 5911 89
= 5827 3422
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5912 5919
spec 3699 132 3700
spec 5920 1 5921
mp 752 5922 1101
mp 5871 5900 5923
mp 5200 5863 5924
mp 5776 5839 5925
mp 887 5769 5926
mp 736 1101 1101
intro 5928
intro 5929
mp 738 1101 5930
intro 5931
dne 5932
= 0 132
imp 5934 89
= 2 237
imp 5936 89
all 5937
imp 5938 89
imp 5064 225
imp 102 5940
spec 215 0 1101
spec 5941 132 5942
spec 102 132 1101
mp 5939 5943 5944
subst 196 0 132 1101 5714
mp 718 1101 5946
intro 5947
mp 5935 5945 5948
mp 723 5933 5949
mp 727 1101 1101
intro 5951
intro 5952
mp 734 5950 5953
intro 5954
dne 5955
mp 727 5927 5956
mp 749 1101 1101
intro 5958
intro 5959
mp 751 1101 5960
intro 5961
dne 5962
mp 723 5963 5949
mp 273 1101 1101
intro 5965
intro 5966
mp 747 5964 5967
intro 5968
dne 5969
mp 273 5957 5970
mp 109 1101 5971
intro 5972
= 132 1
mp 740 1101 1101
intro 5975
intro 5976
mp 751 1101 5977
intro 5978
dne 5979
mp 718 5980 1101
subst 367 1 17 5981 5087
+ 237 701
+ 132 48
= 5983 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
= 117 17
imp 5991 5992
imp 5992 5991
imp 5994 89
imp 5993 5995
+ 753 701
= 5997 703
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 5974
imp 5974 6004
imp 6006 89
imp 6005 6007
imp 6008 89
spec 716 117 1101
spec 6009 17 6010
mp 5993 1101 1101
intro 6012
intro 6013
mp 5996 6011 6014
intro 6015
dne 6016
+ 753 69
+ 237 70
= 6018 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
subst 6026 132 0 1101 1101
mp 5991 6017 6027
subst 5974 17 1 5982 6028
mp 719 1101 1101
intro 6030
intro 6031
mp 738 1101 6032
intro 6033
dne 6034
mp 718 6035 1101
subst 281 117 1 6029 6036
mp 109 1101 6037
intro 6038
mp 5748 5973 6039
intro 6040
dne 6041
intro 6042
mp 765 1101 6043
= 879 757
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
= 755 5186
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
= 3421 5540
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 5755 5799
imp 6065 6066
spec 5859 5 5860
spec 6067 17 6068
= 5827 5540
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 5755 6076
spec 5897 5 5898
spec 6077 117 6078
mp 5784 6079 5838
mp 6058 6069 6080
refl 5
law 6082
subst 544 5 1 1101 6083
subst 5919 1 5 6084 5923
mp 6051 6081 6085
intro 6086
mp 766 6044 6087
intro 6088
intro 6089
intro 6090
gen 6091
gen 6092
gen 6093
gen 6094
gen 6095
mp 776 5747 6096
intro 6097
* 0 17
+ 132 6099
= 6100 1
= 702 1
+ 17 0
add0 17
law 6104
= 702 118
spec 49 1 1101
refl 703
law 6108
subst 6106 48 0 6107 6109
subst 6102 6103 17 6105 6110
subst 6101 703 17 6111 1101
= 1 6100
+ 117 0
add0 117
law 6115
= 6100 133
spec 49 5 1101
refl 702
law 6119
subst 6117 701 0 6118 6120
subst 6101 6114 117 6116 6121
subst 6113 702 117 6122 6120
subst 5974 702 17 6112 6123
mp 5992 1101 6124
intro 6125
gen 6126
mp 706 1101 6127
intro 6128
dne 6129
mp 37 1101 6130
intro 6131
gen 6132
mp 709 1101 6133
intro 6134
dne 6135
intro 6136
mp 711 1101 6137
+ 132 701
= 6139 703
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
+ 17 701
= 6147 703
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
spec 699 0 1101
spec 6154 5 6155
subst 6146 5 1 1101 6156
intro 6157
mp 712 6138 6158
intro 6159
gen 6160
gen 6161
mp 717 6098 6162
intro 6163
+ 5 5722
+ 5 70
= 6165 6166
imp 6167 89
all 6168
imp 6169 89
spec 696 0 1101
+ 1 5718
= 6172 6172
spec 6168 0 1101
refl 6172
law 6175
mp 6173 6174 6176
intro 6177
mp 6170 6171 6178
intro 6179
gen 6180
gen 6181
mp 700 6164 6182
intro 6183
= 5840 5540
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
+ 237 4398
= 4473 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
+ 4395 4427
+ 753 4429
= 6199 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
* 4395 138
+ 3179 6208
= 6209 6191
imp 6210 89
all 6211
imp 6212 89
spec 6205 140 1101
* 3179 140
+ 753 6215
* 3179 25
+ 132 6217
= 6216 6218
spec 6211 25 1101
= 6209 1
+ 3445 3180
* 4395 132
+ 3179 6223
* 4395 17
+ 6224 6225
= 6226 1
+ 237 4481
+ 6228 3180
* 4395 117
+ 753 6230
+ 6231 6225
= 6232 1
+ 5840 4481
+ 753 6225
+ 6235 6230
= 6236 1
+ 5540 4481
+ 4530 6230
= 6239 1
* 1 3179
+ 3286 132
+ 6241 6242
* 4395 140
+ 237 6244
= 1 6245
= 6245 1
+ 6241 3286
+ 132 6248
* 5 4395
* 117 4395
+ 6250 6251
+ 237 6252
= 6253 1
+ 132 3286
+ 6241 6255
+ 237 6251
+ 6250 6257
+ 6250 1
= 6258 6259
spec 3329 3286 3330
refl 6256
law 6262
subst 6260 6255 6242 6261 6263
+ 237 6259
+ 6250 3327
= 6265 6266
+ 753 8
+ 753 1
+ 5 6269
= 6268 6270
all 6271
spec 34 132 1101
spec 6272 6241 6273
spec 6267 3286 6274
subst 6254 6256 6243 6264 6275
= 6245 3327
= 6244 1
* 3179 42
* 4395 653
= 6280 1
+ 3182 4481
+ 4396 6230
= 6283 1
+ 6241 4481
+ 6250 6230
= 6286 6259
* 1 4395
= 4398 6288
spec 66 3179 1101
spec 6289 17 6290
refl 6285
law 6292
subst 6287 4481 3286 6291 6293
+ 1 6230
= 6283 6295
spec 6289 1 6290
refl 6282
law 6298
subst 6296 3182 6241 6297 6299
subst 6284 6285 6248 6294 6300
* 4395 8
+ 4396 4398
= 6302 6303
* 4426 8
+ 4427 4429
= 6305 6306
all 6307
spec 74 3179 1101
spec 6308 1 6309
spec 6304 17 6310
subst 6281 6282 6248 6301 6311
= 6244 4398
= 118 3296
spec 15 17 1101
spec 6314 1 6315
refl 6217
law 6317
subst 6313 25 42 6316 6318
subst 6278 6279 6248 6312 6319
refl 6218
law 6321
subst 6277 6217 6248 6320 6322
subst 6247 6249 6243 6276 6323
subst 6246 6218 6243 6324 6322
+ 6241 132
+ 6326 3286
+ 6250 237
+ 6328 6251
= 6329 1
+ 6328 1
= 6331 6266
* 17 4426
+ 6333 5
+ 6334 1
+ 6333 8
= 6335 6336
all 6337
spec 23 6241 1101
spec 6338 132 6339
spec 6332 3286 6340
subst 6330 6256 6243 6264 6341
+ 6326 4481
+ 6328 6230
= 6344 6331
refl 6343
law 6346
subst 6345 4481 3286 6291 6347
= 6239 6295
= 4530 1
+ 132 6241
spec 3329 6241 3330
= 4530 3327
refl 5540
law 6354
subst 6353 3182 6241 6297 6355
subst 6350 6351 6326 6352 6356
refl 6238
law 6358
subst 6349 5540 6326 6357 6359
subst 6240 6343 6327 6348 6360
subst 6240 6327 6243 6342 6361
subst 6240 6243 6218 6325 6362
= 6236 6295
refl 6234
law 6365
subst 6364 5840 5540 1101 6366
subst 6237 6238 6218 6363 6367
* 5 3179
+ 3286 237
+ 6369 6370
= 1 6236
+ 6369 237
+ 6373 3286
* 17 4395
+ 6375 753
+ 6376 6251
= 6377 1
+ 237 3286
+ 6369 6379
+ 753 6251
+ 6375 6381
+ 6375 1
= 6382 6383
+ 1 753
= 6269 6385
spec 15 237 1101
spec 6386 3286 6387
refl 6380
law 6389
subst 6384 6379 6370 6388 6390
+ 6376 1
+ 6375 6269
= 6392 6393
* 117 4426
+ 6395 5
+ 6396 1
+ 6395 8
= 6397 6398
all 6399
spec 23 6369 1101
spec 6400 237 6401
spec 6394 3286 6402
subst 6378 6380 6371 6391 6403
+ 6373 4481
+ 6376 6230
= 6406 6392
refl 6405
law 6408
subst 6407 4481 3286 6291 6409
= 6235 1
+ 237 6369
spec 6386 6369 6387
= 6235 6269
spec 6289 5 6290
refl 5840
law 6416
subst 6414 3180 6369 6415 6417
subst 6411 6412 6373 6413 6418
subst 6364 5840 6373 6419 6366
subst 6237 6405 6374 6410 6420
subst 6237 6374 6371 6404 6421
subst 6372 6234 6371 6422 6366
+ 6370 6369
+ 6251 753
+ 6425 6375
= 6426 1
+ 3286 6373
+ 6251 6383
+ 6251 1
+ 6375 6430
= 6429 6431
* 132 4426
+ 6433 8
+ 6433 1
+ 5 6435
= 6434 6436
all 6437
spec 34 3286 1101
spec 6438 6369 6439
spec 6432 237 6440
+ 3286 6412
+ 753 6375
+ 6251 6443
= 6444 6430
refl 6442
law 6446
subst 6445 6412 6373 6413 6447
+ 6425 1
+ 6251 6269
= 6449 6450
+ 6433 5
+ 6452 1
= 6453 6434
all 6454
spec 23 3286 1101
spec 6455 237 6456
spec 6451 6369 6457
subst 6427 6442 6428 6448 6458
subst 6427 6428 6371 6441 6459
+ 6370 3180
+ 6425 6225
= 6462 6449
refl 6461
law 6464
subst 6463 3180 6369 6415 6465
+ 1 6225
= 6232 6467
= 6231 1
= 6231 6269
refl 6228
law 6471
subst 6470 4481 3286 6291 6472
subst 6469 6379 6370 6388 6473
refl 6229
law 6475
subst 6468 6228 6370 6474 6476
subst 6233 6461 6424 6466 6477
subst 6233 6424 6371 6460 6478
subst 6233 6371 6234 6423 6479
subst 6233 6234 6218 6368 6480
= 6226 6467
refl 6222
law 6483
subst 6482 3445 6228 1101 6484
subst 6227 6229 6218 6481 6485
+ 3338 753
+ 6369 6487
= 1 6226
+ 6487 6369
* 132 4395
+ 6491 3179
+ 6492 6375
= 6493 1
+ 6369 753
+ 3338 6495
+ 6491 6383
+ 6491 1
+ 6375 6498
= 6497 6499
* 237 4426
+ 6501 8
+ 6501 1
+ 5 6503
= 6502 6504
all 6505
spec 34 3338 1101
spec 6506 6369 6507
spec 6500 753 6508
+ 753 6369
+ 3338 6510
+ 3179 6375
+ 6491 6512
= 6513 6498
+ 3179 1
+ 1 3179
= 6515 6516
spec 15 753 1101
spec 6517 6369 6518
refl 6511
law 6520
subst 6514 6510 6495 6519 6521
+ 6492 1
+ 6491 6515
= 6523 6524
+ 6501 5
+ 6526 1
= 6527 6502
all 6528
spec 23 3338 1101
spec 6529 753 6530
spec 6525 6369 6531
subst 6494 6511 6496 6522 6532
subst 6494 6496 6488 6509 6533
+ 6487 3180
+ 6492 6225
= 6536 6523
refl 6535
law 6538
subst 6537 3180 6369 6415 6539
= 6224 1
+ 753 3338
spec 6517 3338 6518
= 6224 6515
spec 6289 117 6290
refl 3445
law 6546
subst 6544 3444 3338 6545 6547
subst 6541 6542 6487 6543 6548
subst 6482 3445 6487 6549 6484
subst 6227 6535 6490 6540 6550
subst 6227 6490 6488 6534 6551
subst 6489 6222 6488 6552 6484
+ 6369 3338
+ 753 6554
+ 6375 6491
+ 3179 6556
= 6557 1
+ 6369 6542
+ 3179 6491
+ 6375 6560
= 6561 6383
refl 6559
law 6563
subst 6562 6542 6487 6543 6564
+ 3179 6383
+ 6375 6515
= 6566 6567
+ 4395 8
+ 4395 1
+ 5 6570
= 6569 6571
all 6572
spec 34 753 1101
spec 6573 6369 6574
spec 6568 3338 6575
subst 6558 6559 6488 6565 6576
= 6209 6515
= 6208 1
* 3179 653
* 4395 591
= 6581 1
+ 3180 3444
+ 6225 6223
= 6584 1
+ 6369 3444
+ 6375 6223
= 6587 6383
refl 6586
law 6589
subst 6588 3444 3338 6545 6590
+ 1 6223
= 6584 6592
refl 6583
law 6594
subst 6593 3180 6369 6415 6595
subst 6585 6586 6554 6591 6596
* 4395 25
+ 6225 4398
= 6598 6599
spec 6308 5 6309
spec 6600 117 6601
subst 6582 6583 6554 6597 6602
= 6208 4398
spec 3237 5 3238
refl 6215
law 6606
subst 6604 140 653 6605 6607
subst 6579 6580 6554 6603 6608
refl 6216
law 6610
subst 6578 6215 6554 6609 6611
subst 6221 6555 6488 6577 6612
subst 6221 6488 6222 6553 6613
subst 6221 6222 6218 6486 6614
mp 6219 6220 6615
intro 6616
mp 6213 6214 6617
intro 6618
mp 6207 1101 6619
intro 6620
gen 6621
mp 6187 1101 6622
intro 6623
dne 6624
mp 6198 1101 6625
intro 6626
gen 6627
mp 6190 1101 6628
intro 6629
dne 6630
mp 6065 1101 6631
intro 6632
gen 6633
mp 608 1101 6634
intro 6635
dne 6636
mp 6058 1101 6637
intro 6638
gen 6639
mp 611 1101 6640
intro 6641
dne 6642
intro 6643
intro 6644
gen 6645
gen 6646
gen 6647
gen 6648
mp 690 6184 6649
intro 6650
= 8 117
imp 6652 89
all 6653
imp 6654 89
imp 6655 281
imp 126 6656
spec 219 5 1101
spec 6657 1 6658
+ 5 132
= 259 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 126
imp 684 6665
+ 5 237
= 174 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 113
imp 887 6672
all 6673
spec 661 17 1101
spec 6674 5 6675
spec 6666 1 6676
mp 447 6677 1101
= 118 653
imp 6679 89
all 6680
imp 6681 89
= 133 5
imp 6683 89
all 6684
imp 6685 89
= 259 5
imp 6687 89
all 6688
imp 6689 89
imp 6686 6690
imp 5428 6691
= 236 17
imp 6693 89
all 6694
imp 6695 89
imp 113 5276
imp 6696 6697
all 6698
spec 130 6 1101
spec 6699 17 6700
spec 6692 42 6701
mp 303 6702 1101
spec 6680 1 1101
mp 2522 6704 6316
intro 6705
mp 6682 6703 6706
mp 657 6678 6707
mp 113 6659 6708
= 7 594
imp 6710 89
all 6711
imp 6712 89
= 174 6660
imp 6714 89
all 6715
imp 6716 89
imp 6717 113
imp 677 6718
spec 6674 1 6675
spec 6719 5 6720
+ 132 595
= 5341 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 684 6729
= 5864 5186
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 887 6737
all 6738
spec 459 17 1101
spec 6739 5 6740
spec 6730 1 6741
mp 447 6742 1101
mp 456 6721 6743
= 118 594
imp 6745 89
all 6746
imp 6747 89
imp 6686 191
imp 5152 6749
+ 5 17
imp 113 6690
imp 5148 6752
all 6753
spec 130 198 1101
spec 6754 17 6755
spec 6750 6751 6756
mp 322 6757 1101
= 18 6751
spec 6746 5 1101
spec 6314 5 6315
mp 6759 6760 6761
intro 6762
mp 6748 6758 6763
mp 6713 6744 6764
mp 209 6709 6765
intro 6766
intro 6767
intro 6768
gen 6769
gen 6770
gen 6771
mp 668 6651 6772
intro 6773
= 174 17
imp 6775 89
all 6776
imp 6777 89
spec 186 5 1101
+ 653 1
= 6780 17
imp 6781 89
all 6782
imp 6783 89
= 259 591
imp 6785 89
all 6786
imp 6787 89
+ 591 1
= 6789 5
imp 6790 89
all 6791
imp 6792 89
imp 6793 6690
imp 6788 6794
spec 6699 42 6700
spec 6795 5 6796
mp 657 6797 1101
imp 191 6793
imp 677 6799
+ 17 237
+ 6801 1
= 6802 5
imp 6803 89
all 6804
imp 6805 89
imp 191 6806
imp 887 6807
all 6808
spec 651 17 1101
spec 6809 1 6810
spec 6800 5 6811
mp 456 6812 6743
imp 126 89
imp 6814 322
spec 233 5 1101
spec 6815 1 6816
mp 205 6817 1101
mp 231 6813 6818
mp 6784 6798 6819
mp 6778 6779 6820
intro 6821
dne 6822
intro 6823
intro 6824
gen 6825
gen 6826
gen 6827
mp 662 6774 6828
intro 6829
= 25 173
imp 6831 89
all 6832
imp 6833 89
= 118 258
imp 6835 89
all 6836
imp 6837 89
imp 6690 126
imp 6838 6839
= 133 17
imp 6841 89
all 6842
imp 6843 89
imp 113 6686
imp 6844 6845
all 6846
spec 130 5 1101
spec 6847 6 6848
spec 6840 1 6849
spec 107 5 1101
mp 6834 6850 6851
mp 191 6852 1101
= 3243 17
imp 6854 89
all 6855
imp 6856 89
= 164 17
imp 6858 89
all 6859
imp 6860 89
= 3243 140
imp 6862 89
all 6863
imp 6864 89
+ 132 237
+ 6866 1
= 6867 138
imp 6868 89
all 6869
imp 6870 89
= 139 5
imp 6872 89
all 6873
imp 6874 89
= 6867 5
imp 6876 89
all 6877
imp 6878 89
imp 6875 6879
imp 6871 6880
+ 237 753
+ 6882 1
= 6883 17
imp 6884 89
all 6885
imp 6886 89
= 6883 5
imp 6888 89
all 6889
imp 6890 89
imp 113 6891
imp 6887 6892
all 6893
spec 130 594 1101
spec 6894 25 6895
spec 6881 5 6896
= 118 117
imp 6898 89
all 6899
imp 6900 89
= 133 132
imp 6902 89
all 6903
imp 6904 89
= 3327 5
imp 6906 89
all 6907
imp 6908 89
= 6867 3246
imp 6910 89
all 6911
imp 6912 89
imp 6909 6913
imp 6905 6914
= 3327 237
imp 6916 89
all 6917
imp 6918 89
+ 2926 1
+ 237 5
= 6920 6921
imp 6922 89
all 6923
imp 6924 89
imp 113 6925
imp 6919 6926
all 6927
= 6269 117
imp 6929 89
all 6930
imp 6931 89
+ 753 17
+ 6933 1
= 6934 140
imp 6935 89
all 6936
imp 6937 89
imp 113 6938
imp 6932 6939
all 6940
all 6941
spec 149 17 1101
spec 6942 17 6943
spec 6928 117 6944
spec 6915 1 6945
spec 97 17 1101
mp 6901 6946 6947
= 595 5
imp 6949 89
all 6950
imp 6951 89
imp 197 6909
imp 6952 6953
spec 589 117 1101
spec 6954 1 6955
+ 138 595
= 604 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 5634
imp 5634 6964
imp 6966 89
imp 6965 6967
+ 2926 756
= 755 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 6952
imp 6952 6976
imp 6978 89
imp 6977 6979
imp 6980 89
+ 626 3182
= 5872 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
= 756 5
imp 6990 89
all 6991
imp 6992 89
imp 6989 6993
imp 6993 6989
imp 6995 89
imp 6994 6996
imp 6997 89
all 6998
spec 641 117 1101
spec 6999 17 7000
spec 6981 1 7001
mp 6965 1101 1101
intro 7003
intro 7004
mp 6968 7002 7005
intro 7006
dne 7007
= 1 140
refl 25
law 7010
subst 7009 25 5 1101 7011
subst 5776 5 25 7012 1101
mp 6964 7008 7013
mp 5634 6956 7014
mp 197 7015 1101
mp 6686 6948 7016
mp 6865 6897 7017
= 140 1
imp 7019 6875
spec 115 25 1101
spec 7020 5 7021
mp 110 7022 1101
mp 6861 7018 7023
intro 7024
= 117 1
imp 7026 89
imp 5276 7027
spec 194 17 1101
spec 7028 5 7029
mp 5148 7030 1101
= 6114 1
= 6114 118
subst 367 1 0 1101 5087
refl 6103
law 7035
subst 7033 0 1 7034 7036
subst 7032 25 5 1101 7037
= 1 6114
subst 7039 6103 17 6105 7036
subst 7026 6103 5 7038 7040
mp 37 7031 7041
intro 7042
mp 197 7025 7043
mp 6857 1101 7044
intro 7045
gen 7046
mp 112 6853 7047
intro 7048
dne 7049
intro 7050
intro 7051
gen 7052
gen 7053
gen 7054
mp 652 6830 7055
intro 7056
imp 5641 5634
spec 436 17 1101
spec 7058 1 7059
+ 626 274
+ 6114 439
= 7061 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
+ 594 592
+ 6103 595
= 7070 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
= 669 5442
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7078 7085
+ 591 754
+ 594 756
= 7087 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 5193
all 7096
+ 591 3180
+ 594 3182
= 7098 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 4519
all 7107
all 7108
spec 616 17 1101
spec 7109 1 7110
spec 7097 0 7111
spec 7086 5 7112
+ 2967 592
= 7114 670
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
+ 5 0
= 1 6103
add0 5
law 7124
refl 7122
law 7126
subst 7123 7122 5 7125 7127
refl 8
law 7129
spec 6730 8 6741
mp 634 7131 1101
subst 6729 8 8 7130 7132
subst 7121 5 7122 7128 7133
mp 7069 7113 7134
mp 5329 7060 7135
intro 7136
mp 635 1101 7137
= 7061 449
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
+ 2967 595
= 5341 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7121 7153
spec 6739 8 6740
spec 7154 5 7155
+ 132 0
+ 7157 595
= 5341 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7085 7078
imp 5193 7095
all 7167
imp 4519 7106
all 7169
all 7170
spec 621 17 1101
spec 7171 1 7172
spec 7168 0 7173
spec 7166 5 7174
spec 5642 1 5643
mp 411 7176 1101
mp 5329 7175 7177
subst 7165 8 8 7130 7178
subst 7121 7122 5 7125 7179
mp 7145 7156 7180
intro 7181
mp 636 7138 7182
intro 7183
gen 7184
gen 7185
gen 7186
mp 642 7057 7187
intro 7188
= 438 5322
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
* 117 0
+ 17 7197
= 7198 423
imp 7199 89
all 7200
imp 7201 89
spec 7194 0 1101
= 6165 5105
spec 7200 1 1101
= 7198 1
= 153 1
+ 0 153
= 1 7208
= 7208 1
+ 0 2741
spec 3 2741 1101
= 7208 2
refl 5105
law 7214
subst 7213 70 2741 4021 7215
subst 7210 7211 2741 7212 7216
subst 7209 5105 2741 7217 7215
subst 7207 2741 5105 7218 4021
refl 70
law 7220
subst 3938 70 5 1101 7221
subst 281 70 5105 7219 7222
= 7198 25
mul0 17
law 7225
refl 6165
law 7227
subst 7224 5722 0 7226 7228
subst 7206 7122 5 7125 7229
subst 7206 5 5105 7223 7230
mp 7204 7205 7231
intro 7232
mp 7202 7203 7233
intro 7234
mp 7196 1101 7235
intro 7236
gen 7237
mp 433 1101 7238
intro 7239
dne 7240
intro 7241
gen 7242
gen 7243
mp 625 7189 7244
intro 7245
+ 3361 754
+ 3214 756
= 7247 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
+ 132 753
+ 7256 3180
+ 6866 3182
= 7257 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
= 3384 7248
imp 7266 89
all 7267
imp 7268 89
spec 7263 5 1101
spec 7267 1 1101
= 3384 1
= 1 3255
= 3255 1
subst 7274 3213 3209 3254 3263
subst 7273 596 3209 7275 3262
subst 3458 3209 596 7276 3463
subst 3469 604 605 1101 3471
subst 3455 3437 596 7277 7278
= 1 3454
subst 7280 3436 3315 3473 3471
subst 7272 3360 3315 3383 3388
subst 7272 3315 3436 7281 7282
subst 7272 3436 596 7279 7283
mp 597 7271 7284
intro 7285
mp 7269 7270 7286
intro 7287
mp 7265 1101 7288
intro 7289
gen 7290
mp 608 1101 7291
intro 7292
dne 7293
mp 7255 1101 7294
intro 7295
gen 7296
mp 611 1101 7297
intro 7298
dne 7299
intro 7300
gen 7301
gen 7302
gen 7303
gen 7304
mp 622 7246 7305
intro 7306
subst 7274 3209 3437 3464 7275
subst 7272 596 3437 7308 1101
= 1 3384
subst 7310 593 3315 7282 3387
subst 3455 3315 593 7311 3473
subst 3455 593 3437 7309 7312
mp 3438 3453 7313
mp 606 3435 7314
intro 7315
mp 3433 3434 7316
intro 7317
mp 3429 1101 7318
intro 7319
gen 7320
mp 599 1101 7321
intro 7322
dne 7323
mp 764 1101 7324
intro 7325
gen 7326
mp 602 1101 7327
intro 7328
dne 7329
intro 7330
gen 7331
gen 7332
gen 7333
gen 7334
mp 617 7307 7335
intro 7336
+ 153 1
= 7338 17
imp 7339 89
all 7340
imp 7341 89
= 118 153
imp 7343 89
all 7344
imp 7345 89
= 133 151
imp 7347 89
all 7348
imp 7349 89
= 152 5
imp 7351 89
all 7352
imp 7353 89
imp 7354 6686
imp 7350 7355
= 3327 17
imp 7357 89
all 7358
imp 7359 89
imp 113 6909
imp 7360 7361
all 7362
spec 130 17 1101
spec 7363 70 7364
spec 7356 5 7365
= 133 274
imp 7367 89
all 7368
imp 7369 89
imp 225 7370
spec 585 17 1101
spec 7371 1 7372
spec 5941 1 5942
spec 102 1 1101
mp 102 7374 7375
subst 196 0 1 1101 5714
mp 196 1101 7377
intro 7378
mp 5064 7376 7379
mp 225 7373 7380
mp 7346 7366 7381
imp 7207 7354
spec 115 70 1101
spec 7383 5 7384
mp 431 7385 1101
mp 7342 7382 7386
intro 7387
= 153 304
subst 7389 1 0 1101 7221
subst 7207 5722 0 7226 7390
subst 281 70 0 7391 7222
mp 493 1101 7392
intro 7393
mp 197 7388 7394
mp 122 1101 7395
intro 7396
gen 7397
mp 433 1101 7398
intro 7399
dne 7400
intro 7401
intro 7402
gen 7403
gen 7404
mp 590 7337 7405
intro 7406
+ 2503 1
= 7408 69
imp 7409 89
all 7410
imp 7411 89
= 25 2503
imp 7413 89
all 7414
imp 7415 89
* 117 51
= 118 7417
imp 7418 89
all 7419
imp 7420 89
+ 7417 1
= 7422 5
imp 7423 89
all 7424
imp 7425 89
imp 7426 126
imp 7421 7427
spec 6847 2501 6848
spec 7428 59 7429
= 5 2501
imp 281 126
spec 115 5 1101
spec 7432 2501 7433
= 1 2503
refl 2501
law 7436
subst 7435 2501 5 2506 7437
mp 7431 7434 7438
mp 7416 7430 7439
= 25 17
imp 7441 89
all 7442
imp 7443 89
= 7422 153
imp 7445 89
all 7446
imp 7447 89
imp 225 7448
imp 6901 7449
= 152 274
imp 7451 89
all 7452
imp 7453 89
imp 113 7454
imp 6905 7455
all 7456
= 3327 117
imp 7458 89
all 7459
imp 7460 89
+ 4463 1
= 7462 153
imp 7463 89
all 7464
imp 7465 89
imp 113 7466
imp 7461 7467
all 7468
all 7469
spec 162 5 1101
spec 7470 5 7471
spec 7457 51 7472
spec 7450 1 7473
spec 97 5 1101
mp 7444 7474 7475
mp 225 7476 1101
mp 7412 7440 7477
intro 7478
gen 7479
gen 7480
mp 586 7407 7481
intro 7482
= 479 132
imp 7484 89
imp 322 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 225 7493
spec 491 5 1101
spec 7494 1 7495
mp 225 7496 7380
imp 334 89
all 7498
imp 7499 89
imp 5390 3677
= 5396 237
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 498 7506
imp 7507 89
imp 5395 7508
imp 7509 89
imp 7501 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
spec 7513 1 1101
imp 504 7512
imp 718 5229
= 741 753
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 273 7523
imp 7524 89
imp 723 7525
imp 7526 89
imp 7518 7527
imp 7528 89
imp 279 7529
all 7530
= 479 753
imp 7532 89
imp 322 7533
imp 7534 89
= 1 753
imp 293 7536
= 323 3179
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 322 7542
imp 7543 89
imp 299 7544
imp 7545 89
imp 7537 7546
imp 7547 89
imp 7535 7548
all 7549
all 7550
spec 573 117 1101
spec 7551 17 7552
spec 7531 5 7553
spec 7517 1 7554
mp 483 7555 1101
mp 334 7516 7556
intro 7557
mp 7515 1101 7558
intro 7559
gen 7560
mp 485 1101 7561
intro 7562
dne 7563
mp 7500 1101 7564
intro 7565
gen 7566
mp 488 7497 7567
intro 7568
dne 7569
mp 577 1101 7570
intro 7571
= 5 5
imp 196 7573
+ 59 17
= 7575 17
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 191 7580
imp 7581 89
imp 225 7582
imp 7583 89
imp 7574 7584
imp 7585 89
spec 575 5 1101
intro 6083
mp 7574 1101 7588
spec 5065 1 5066
mp 225 7590 1101
mp 5063 7591 7034
intro 7592
dne 7593
intro 7594
mp 7583 7589 7595
intro 7596
mp 7586 7587 7597
intro 7598
mp 577 1101 7599
intro 7600
mp 197 7572 7601
intro 7602
dne 7603
gen 7604
gen 7605
mp 579 7483 7606
intro 7607
= 0 17
spec 5065 17 5066
= 221 173
imp 7611 89
all 7612
imp 7613 89
imp 191 225
imp 7614 7615
spec 5281 198 5282
spec 7616 17 7617
spec 5289 1 5290
mp 102 7619 7375
mp 364 7618 7620
mp 322 1101 1101
intro 7622
intro 7623
mp 482 1101 7624
intro 7625
dne 7626
mp 322 7621 7627
mp 299 7610 7628
refl 17
law 7630
subst 317 17 0 1101 7631
mp 7609 7629 7632
intro 7633
dne 7634
intro 7635
mp 318 1101 7636
mp 322 1101 7627
spec 325 5 1101
mp 480 1101 1101
intro 7640
intro 7641
mp 482 1101 7642
intro 7643
dne 7644
mp 480 7639 7645
intro 7646
mp 327 7638 7647
intro 7648
intro 7649
mp 331 7637 7650
intro 7651
intro 7652
gen 7653
gen 7654
gen 7655
gen 7656
mp 574 7608 7657
intro 7658
= 7338 132
imp 7660 89
imp 498 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 299 7666
imp 7667 89
imp 5371 7668
imp 7669 89
imp 7670 89
all 7671
= 479 237
imp 7673 89
imp 322 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 521 7679
imp 7680 89
imp 517 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
spec 529 17 1101
spec 7686 5 7687
= 438 5354
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
spec 7693 1 1101
+ 117 5722
= 6166 7697
spec 560 0 1101
= 422 1
+ 153 17
= 7701 1
+ 132 7197
= 1 7703
= 7703 1
= 7703 133
refl 7697
law 7707
subst 7706 5722 0 7226 7708
subst 7705 6114 117 6116 7709
subst 7704 7697 117 7710 7708
= 152 237
imp 7712 89
imp 273 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 5395 7718
imp 7719 89
imp 5690 7720
imp 7721 89
imp 7512 7660
imp 7722 7723
imp 718 493
= 7462 753
imp 7726 89
imp 5526 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 723 7732
imp 7733 89
imp 7725 7734
imp 7735 89
imp 7529 276
imp 7736 7737
all 7738
= 500 3179
imp 7740 89
imp 498 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 299 7746
imp 7747 89
imp 494 7748
imp 7749 89
imp 7548 7532
imp 7750 7751
all 7752
all 7753
spec 542 117 1101
spec 7754 17 7755
spec 7739 1 7756
spec 7724 5 7757
mp 7670 7758 1101
mp 316 7759 1101
subst 7702 117 7697 7711 7760
+ 2741 5
= 1 7701
= 7701 42
refl 546
law 7765
subst 7764 70 2741 4021 7766
subst 7763 546 7762 7767 7766
+ 5 2741
spec 2522 2741 2523
= 422 25
refl 6166
law 7772
subst 7771 70 2741 4021 7773
subst 7700 7769 7762 7770 7774
subst 7700 7762 546 7768 7775
subst 7700 546 7697 7761 7776
mp 7698 7699 7777
intro 7778
mp 562 7696 7779
intro 7780
mp 7695 1101 7781
intro 7782
gen 7783
mp 7672 7688 7784
intro 7785
dne 7786
intro 7787
gen 7788
gen 7789
gen 7790
mp 569 7659 7791
intro 7792
imp 293 89
imp 5390 293
+ 264 1
= 7796 237
imp 7797 89
imp 273 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 5395 7803
imp 7804 89
imp 7795 7805
imp 7806 89
imp 7512 504
imp 7807 7808
imp 5395 7809
imp 7529 279
imp 7736 7811
imp 723 7812
all 7813
imp 7548 7535
imp 7750 7815
imp 299 7816
all 7817
all 7818
spec 536 117 1101
spec 7819 17 7820
spec 7814 5 7821
spec 7810 1 7822
imp 7609 89
spec 5941 17 5942
mp 5288 7825 5292
subst 196 0 17 1101 5714
mp 293 1101 7827
intro 7828
mp 7824 7826 7829
mp 299 7823 7830
mp 511 7831 1101
mp 334 7832 1101
mp 482 7833 7642
intro 7834
dne 7835
mp 480 1101 7836
intro 7837
+ 499 5
= 7839 1
mp 318 1101 1101
intro 7841
intro 7842
mp 333 1101 7843
intro 7844
dne 7845
mp 293 7846 1101
spec 3 1 1101
= 7839 13
= 499 1
= 499 2741
refl 69
law 7852
subst 7851 17 0 1101 7853
subst 7850 701 0 6118 7854
refl 479
law 7856
subst 7849 69 0 7855 7857
subst 7840 2 1 7848 7858
subst 7840 1 117 7847 7859
mp 480 1101 7860
intro 7861
mp 7794 7838 7862
intro 7863
dne 7864
intro 7865
intro 7866
gen 7867
gen 7868
gen 7869
gen 7870
mp 543 7793 7871
intro 7872
mp 508 1101 1101
intro 7874
intro 7875
mp 510 1101 7876
intro 7877
dne 7878
mp 299 7879 1101
= 7839 132
imp 7881 89
imp 5152 7882
imp 7883 89
= 5691 237
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 5152 7889
imp 7890 89
imp 263 7886
imp 7892 89
+ 4198 1
= 7894 753
imp 7895 89
imp 5526 7896
imp 7897 89
= 5 17
imp 7899 89
imp 7026 7900
+ 264 5
= 7902 237
imp 7903 89
imp 727 7904
imp 7905 89
+ 4198 17
= 7907 753
imp 7908 89
imp 5759 7909
imp 7910 89
+ 592 1
= 7912 753
imp 7913 89
imp 5526 7914
imp 7915 89
= 132 5
imp 7917 282
imp 7918 89
imp 7916 7919
imp 7911 7920
= 236 3179
imp 7922 89
all 7923
imp 7924 89
* 753 237
+ 7926 117
= 7927 3179
imp 7928 89
imp 7925 7929
imp 7930 89
+ 754 1
= 7932 3179
imp 7933 89
imp 5583 7934
imp 7935 89
= 237 5
imp 7937 7027
imp 7938 89
imp 7936 7939
imp 7931 7940
all 7941
= 259 4395
imp 7943 89
all 7944
imp 7945 89
* 3179 753
+ 7947 17
= 7948 4395
imp 7949 89
imp 7946 7950
imp 7951 89
= 7 4395
imp 7953 89
all 7954
imp 7955 89
+ 3180 1
= 7957 4395
imp 7958 89
imp 7956 7959
imp 7960 89
= 753 5
imp 7962 282
imp 7963 89
imp 7961 7964
imp 7952 7965
all 7966
all 7967
= 259 4426
imp 7969 89
all 7970
imp 7971 89
+ 6230 17
= 7973 4426
imp 7974 89
imp 7972 7975
imp 7976 89
= 7 4426
imp 7978 89
all 7979
imp 7980 89
+ 4396 1
= 7982 4426
imp 7983 89
imp 7981 7984
imp 7985 89
imp 7986 284
imp 7977 7987
all 7988
all 7989
all 7990
v n10
= 265 7992
imp 7993 89
imp 263 7994
imp 7995 89
= 275 7992
imp 7997 89
imp 273 7998
imp 7999 89
imp 8000 284
imp 7996 8001
all 8002
all 8003
all 8004
all 8005
spec 291 237 1101
spec 8006 132 8007
spec 7991 117 8008
spec 7968 5 8009
spec 7942 1 8010
spec 7921 17 8011
mp 7906 8012 1101
mp 7893 8013 1101
mp 7899 1101 1101
intro 8015
intro 8016
mp 7901 8014 8017
intro 8018
dne 8019
subst 7898 5 17 8020 1101
intro 8021
mp 263 1101 1101
mp 7885 8023 1101
intro 8024
mp 7893 8022 8025
mp 269 1101 8026
intro 8027
gen 8028
mp 7887 1101 8029
intro 8030
dne 8031
intro 8032
mp 7888 1101 1101
intro 8034
intro 8035
mp 7890 1101 8036
intro 8037
dne 8038
mp 7888 8033 8039
intro 8040
mp 5152 1101 1101
intro 8042
intro 8043
mp 7890 1101 8044
intro 8045
dne 8046
mp 5152 8041 8047
intro 8048
= 5 132
imp 5390 8050
imp 5395 7891
imp 8052 89
imp 8051 8053
mp 8052 1101 1101
intro 8055
intro 8056
mp 8054 1101 8057
intro 8058
dne 8059
mp 5395 8060 1101
mp 7891 8049 8061
intro 8062
mp 501 1101 1101
intro 8064
intro 8065
mp 503 1101 8066
intro 8067
dne 8068
mp 501 8063 8069
intro 8070
mp 498 1101 1101
intro 8072
intro 8073
mp 503 1101 8074
intro 8075
dne 8076
mp 498 8071 8077
intro 8078
mp 504 8079 1101
mp 7884 1101 8080
intro 8081
gen 8082
mp 506 7880 8083
intro 8084
dne 8085
intro 8086
intro 8087
intro 8088
gen 8089
gen 8090
gen 8091
gen 8092
mp 537 7873 8093
intro 8094
imp 7672 89
imp 279 89
all 8097
imp 8098 89
imp 5395 8099
imp 8100 89
imp 5391 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
spec 8104 5 1101
imp 504 7807
imp 279 7736
all 8109
imp 7535 7750
all 8111
all 8112
spec 515 117 1101
spec 8113 17 8114
spec 8110 5 8115
spec 8108 1 8116
mp 483 8117 1101
mp 511 8107 8118
intro 8119
mp 8106 1101 8120
intro 8121
gen 8122
mp 485 1101 8123
intro 8124
dne 8125
mp 8096 1101 8126
intro 8127
gen 8128
mp 488 7497 8129
intro 8130
dne 8131
mp 528 1101 8132
intro 8133
imp 196 5663
+ 5718 1
= 8136 17
imp 8137 89
imp 231 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 225 8143
imp 8144 89
imp 8135 8145
imp 8146 89
spec 526 0 1101
mp 8135 1101 5715
mp 8144 8149 7595
intro 8150
mp 8147 8148 8151
intro 8152
mp 528 1101 8153
intro 8154
mp 197 8134 8155
intro 8156
dne 8157
gen 8158
gen 8159
mp 530 8095 8160
intro 8161
mp 494 1101 7636
spec 505 1 1101
mp 483 8164 1101
intro 8165
intro 8166
mp 508 8163 8167
intro 8168
intro 8169
gen 8170
gen 8171
gen 8172
gen 8173
mp 516 8162 8174
intro 8175
spec 226 1 1101
mp 225 8177 1101
imp 7666 89
all 8179
imp 8180 89
imp 7679 89
all 8182
imp 8183 89
subst 544 5 198 1101 6083
= 7 173
imp 8186 89
all 8187
imp 8188 89
* 173 1
+ 8190 5
= 8191 132
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
imp 8198 89
all 8199
spec 477 1 1101
spec 476 17 8201
= 7 235
imp 8203 89
all 8204
imp 8205 89
* 258 5
+ 8207 1
= 8208 237
imp 8209 89
imp 8206 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
= 7 238
imp 8219 89
all 8220
imp 8221 89
+ 243 1
= 8223 753
imp 8224 89
imp 8222 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
spec 8231 1 1101
= 174 258
imp 8235 89
all 8236
imp 8237 89
imp 8238 8193
imp 8239 89
spec 8213 5 1101
mp 8238 1101 1101
mp 8192 8242 1101
intro 8243
mp 8240 8241 8244
intro 8245
mp 8215 8234 8246
intro 8247
mp 8233 1101 8248
intro 8249
gen 8250
mp 8194 1101 8251
intro 8252
dne 8253
intro 8254
mp 8195 1101 1101
intro 8256
intro 8257
mp 8197 1101 8258
intro 8259
dne 8260
mp 8195 8255 8261
intro 8262
mp 8189 1101 1101
intro 8264
intro 8265
mp 8197 1101 8266
intro 8267
dne 8268
mp 8189 8263 8269
intro 8270
mp 8198 8271 1101
mp 8218 1101 8272
intro 8273
gen 8274
mp 8200 8202 8275
intro 8276
dne 8277
subst 8184 198 5 8185 8278
mp 8181 1101 8279
intro 8280
gen 8281
mp 201 8178 8282
intro 8283
dne 8284
intro 8285
gen 8286
gen 8287
mp 492 8176 8288
intro 8289
= 466 173
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 464 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 476 8300
all 8301
= 8191 0
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8189 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
ind 476
+ 58 0
= 8314 0
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 364 8319
imp 8320 89
spec 8310 0 1101
spec 364 1 1101
mp 364 1101 8323
* 198 0
+ 8325 0
= 8326 0
spec 8316 0 1101
* 6 0
+ 8329 0
= 8330 1
mul0 198
law 8332
add0 8325
law 8334
subst 8331 8325 0 8333 8335
mp 8327 8328 8336
intro 8337
mp 8318 8324 8338
intro 8339
mp 8321 8322 8340
intro 8341
mp 8312 8313 8342
+ 246 5
= 8344 258
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 8206 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
mp 470 1101 1101
intro 8355
intro 8356
mp 472 1101 8357
intro 8358
dne 8359
* 238 1
+ 8361 5
= 8362 235
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8222 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
= 6 258
imp 8373 89
s 173
+ 8375 1
= 8376 235
imp 8377 89
all 8378
imp 8379 89
+ 246 173
= 8381 258
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8380 8386
imp 8387 89
spec 8370 6 1101
= 174 235
imp 8390 89
all 8391
imp 8392 89
= 173 1
imp 8394 89
s 258
+ 8396 1
= 8397 5
imp 8398 89
all 8399
imp 8400 89
imp 8395 8401
imp 6690 8402
spec 215 6 1101
spec 8403 258 8404
mp 8393 8405 1101
mp 8374 8406 1101
mp 8380 1101 8407
+ 465 6
= 8409 173
spec 8383 1 1101
+ 243 173
= 8412 1
s 466
+ 243 17
s 8415
= 8416 198
refl 8414
law 8418
subst 8417 466 17 1101 8419
addS 465 5
law 8421
subst 8413 8414 173 8420 8422
mp 8410 8411 8423
intro 8424
mp 8385 8408 8425
intro 8426
mp 8388 8389 8427
intro 8428
mp 8372 1101 8429
intro 8430
+ 246 0
= 8432 258
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 5272 8437
imp 8438 89
spec 8370 0 1101
spec 364 117 1101
mp 5272 1101 8441
* 258 198
+ 8443 0
= 8444 173
spec 8434 198 1101
* 235 6
+ 8447 0
= 8448 1
+ 465 258
+ 243 235
= 8451 1
+ 64 1
+ 64 173
= 8453 8454
= 1 235
= 1 173
refl 6
law 8458
subst 8457 6 258 1101 8459
refl 258
law 8461
subst 8456 258 6 8460 8462
+ 58 6
refl 8464
law 8465
subst 8455 6 258 8463 8466
subst 8452 8409 173 8423 8467
mulS 258 1
law 8469
add0 8443
law 8471
subst 8449 8443 8450 8470 8472
subst 8449 8450 173 8468 8473
mp 8445 8446 8474
intro 8475
mp 8436 8442 8476
intro 8477
mp 8439 8440 8478
intro 8479
mp 8372 1101 8480
intro 8481
mp 8374 8431 8482
intro 8483
dne 8484
mp 8372 1101 8485
intro 8486
gen 8487
mp 469 8360 8488
intro 8489
dne 8490
intro 8491
mp 464 1101 1101
intro 8493
intro 8494
mp 472 1101 8495
intro 8496
dne 8497
mp 464 8492 8498
mp 8354 1101 8499
intro 8500
gen 8501
mp 475 1101 8502
intro 8503
dne 8504
intro 8505
gen 8506
mp 8302 8343 8507
gen 8508
mp 478 8290 8509
intro 8510
= 669 6722
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
= 3205 5777
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
spec 8523 1 1101
= 440 438
spec 8513 5 1101
+ 132 4463
= 1 8529
refl 438
law 8531
subst 8530 438 440 1101 8532
mp 8527 8528 8533
intro 8534
mp 8515 8526 8535
intro 8536
mp 8525 1101 8537
intro 8538
gen 8539
mp 443 1101 8540
intro 8541
dne 8542
mp 8518 1101 8543
intro 8544
gen 8545
mp 446 1101 8546
intro 8547
dne 8548
intro 8549
gen 8550
gen 8551
gen 8552
mp 460 8511 8553
intro 8554
= 439 117
imp 8556 89
all 8557
imp 8558 89
+ 117 151
= 439 8560
imp 8561 89
all 8562
imp 8563 89
= 439 151
imp 8565 89
all 8566
imp 8567 89
= 595 3246
imp 8569 89
all 8570
imp 8571 89
= 595 132
imp 8573 89
all 8574
imp 8575 89
imp 8572 8576
imp 6952 8577
= 756 18
imp 8579 89
all 8580
imp 8581 89
= 756 17
imp 8583 89
all 8584
imp 8585 89
imp 8582 8586
imp 6993 8587
all 8588
spec 420 117 1101
spec 8589 17 8590
spec 8578 153 8591
= 153 153
spec 8566 5 1101
refl 153
law 8595
mp 8593 8594 8596
intro 8597
mp 8568 8592 8598
= 304 422
spec 8562 1 1101
= 274 1
= 1 8560
refl 422
law 8604
subst 8603 422 423 1101 8605
+ 0 274
= 1 8607
= 8607 1
+ 0 4018
spec 3 4018 1101
= 8607 2
spec 4880 1 4881
refl 423
law 8614
subst 8612 304 4018 8613 8615
subst 8609 8610 4018 8611 8616
subst 8608 423 4018 8617 8615
subst 8602 4018 423 8618 8613
subst 8602 423 422 8606 8619
mp 8600 8601 8620
intro 8621
mp 8564 8599 8622
mp 8559 1101 8623
intro 8624
gen 8625
mp 426 1101 8626
intro 8627
dne 8628
mp 403 1101 8629
intro 8630
gen 8631
mp 429 1101 8632
intro 8633
dne 8634
intro 8635
gen 8636
gen 8637
mp 437 8555 8638
intro 8639
= 304 6751
imp 8641 89
all 8642
imp 8643 89
= 439 17
imp 8645 89
all 8646
imp 8647 89
= 439 18
imp 8649 89
all 8650
imp 8651 89
imp 8652 5634
imp 8648 8653
= 595 17
imp 8655 89
all 8656
imp 8657 89
= 595 18
imp 8659 89
all 8660
imp 8661 89
imp 8662 6952
imp 8658 8663
all 8664
spec 415 17 1101
spec 8665 1 8666
spec 8654 5 8667
mp 411 8668 1101
spec 2522 1 2523
subst 5634 8 13 8670 1101
mp 8644 8669 8671
intro 8672
intro 8673
gen 8674
gen 8675
gen 8676
mp 421 8640 8677
intro 8678
= 439 626
imp 8680 89
all 8681
= 595 117
imp 8683 89
all 8684
imp 8685 89
+ 2967 1
= 8687 132
imp 8688 89
all 8689
imp 8690 89
spec 92 132 1101
subst 6993 0 17 7632 8692
intro 8693
= 118 0
imp 8695 89
all 8696
imp 8697 89
spec 398 17 1101
+ 0 132
= 3243 8700
imp 8701 89
all 8702
imp 8703 89
+ 0 5
= 3247 8705
imp 8706 89
all 8707
imp 8708 89
= 133 0
imp 8710 89
all 8711
imp 8712 89
imp 8709 8713
+ 6921 1
= 8715 18
imp 8716 89
all 8717
imp 8718 89
imp 8719 7360
all 8720
spec 171 17 1101
spec 8721 0 8722
spec 8714 117 8723
= 8687 8700
imp 8725 89
all 8726
imp 8727 89
= 3243 2967
imp 8729 89
all 8730
imp 8731 89
= 6867 2992
imp 8733 89
all 8734
imp 8735 89
+ 2992 1
= 8737 5
imp 8738 89
all 8739
imp 8740 89
imp 8741 6879
imp 8736 8742
+ 0 117
spec 6894 626 6895
spec 8743 8744 8745
= 594 626
= 3214 1
imp 8748 6879
spec 115 594 1101
spec 8749 626 8750
= 1 2967
refl 626
law 8753
subst 8752 626 594 3266 8754
mp 8747 8751 8755
mp 8732 8746 8756
= 133 8700
imp 8758 89
all 8759
imp 8760 89
= 8737 237
imp 8762 89
all 8763
imp 8764 89
imp 6909 8741
imp 8765 8766
+ 753 237
+ 8768 1
= 8769 17
imp 8770 89
all 8771
imp 8772 89
= 8769 5
imp 8774 89
all 8775
imp 8776 89
imp 113 8777
imp 8773 8778
all 8779
spec 130 626 1101
spec 8780 117 8781
spec 8767 8744 8782
mp 8691 8783 1101
= 117 8744
imp 5974 6909
spec 115 117 1101
spec 8786 8744 8787
= 1 8700
spec 3 117 1101
refl 8744
law 8791
subst 8789 8744 117 8790 8792
mp 8785 8788 8793
mp 8761 8784 8794
mp 8728 8757 8795
mp 8704 8724 8796
mp 8698 8699 8797
mp 293 8694 8798
intro 8799
= 7912 132
imp 8801 89
all 8802
imp 8803 89
= 8687 592
imp 8805 89
all 8806
imp 8807 89
= 8737 3191
imp 8809 89
all 8810
imp 8811 89
+ 3191 1
= 8813 5
imp 8814 89
all 8815
imp 8816 89
imp 8817 8741
imp 8812 8818
spec 8780 439 8781
spec 8819 117 8820
= 626 439
= 2967 1
imp 8823 8741
spec 115 626 1101
spec 8824 439 8825
= 1 592
refl 439
law 8828
subst 8827 439 626 1101 8829
mp 8822 8826 8830
mp 8808 8821 8831
= 7462 132
imp 8833 89
all 8834
imp 8835 89
= 7912 4463
imp 8837 89
all 8838
imp 8839 89
= 8813 4282
imp 8841 89
all 8842
imp 8843 89
+ 4282 1
= 8845 5
imp 8846 89
all 8847
imp 8848 89
imp 8849 8817
imp 8844 8850
+ 3444 1
= 8852 17
imp 8853 89
all 8854
imp 8855 89
= 8852 5
imp 8857 89
all 8858
imp 8859 89
imp 113 8860
imp 8856 8861
all 8862
spec 130 439 1101
spec 8863 274 8864
spec 8851 117 8865
= 6269 753
imp 8867 89
all 8868
imp 8869 89
= 8813 754
imp 8871 89
all 8872
imp 8873 89
imp 113 8874
imp 8870 8875
= 6515 3179
imp 8877 89
all 8878
imp 8879 89
+ 4481 1
= 8881 3180
imp 8882 89
all 8883
imp 8884 89
imp 113 8885
imp 8880 8886
all 8887
= 6570 117
imp 8889 89
all 8890
imp 8891 89
+ 6225 1
= 8893 153
imp 8894 89
all 8895
imp 8896 89
imp 113 8897
imp 8892 8898
all 8899
all 8900
spec 162 132 1101
spec 8901 132 8902
spec 8888 1 8903
spec 8876 5 8904
spec 97 132 1101
mp 6919 8905 8906
imp 6814 6655
spec 211 5 1101
spec 8908 1 8909
mp 205 8910 1101
mp 209 8907 8911
mp 8840 8866 8912
= 274 117
= 4463 1
imp 8915 8849
spec 115 274 1101
spec 8916 117 8917
mp 8914 8918 1101
mp 8836 8913 8919
mp 8804 8832 8920
mp 8691 8800 8921
mp 8686 1101 8922
intro 8923
= 756 132
imp 8925 89
all 8926
imp 8927 89
spec 8926 1 1101
= 6722 2967
= 3264 3236
= 754 132
imp 8931 8932
+ 1 4481
= 8934 13
= 4481 5
imp 8935 8936
all 8937
spec 46 595 1101
spec 8938 117 8939
spec 8933 132 8940
= 755 1
+ 4463 595
+ 4282 754
= 8944 1
* 237 25
* 753 140
= 8947 1
= 8947 756
refl 8946
law 8950
subst 8949 25 5 1101 8951
subst 8948 592 2967 1101 8952
= 1 8947
* 753 118
+ 4282 756
= 8955 8956
* 3179 8
+ 3180 3182
= 8958 8959
all 8960
spec 74 237 1101
spec 8961 17 8962
spec 8957 1 8963
subst 8954 8946 8943 8964 8951
subst 8945 8946 2967 8953 8965
= 755 3264
= 1 4282
refl 4463
law 8969
subst 8968 4463 132 1101 8970
refl 6722
law 8972
subst 8967 132 4463 8971 8973
subst 8942 8943 2967 8966 8974
mp 8930 8941 8975
mp 8683 8929 8976
intro 8977
mp 8928 1101 8978
intro 8979
gen 8980
mp 112 1101 8981
intro 8982
dne 8983
mp 8686 1101 8984
intro 8985
mp 205 8924 8986
intro 8987
dne 8988
mp 8686 1101 8989
intro 8990
gen 8991
mp 8682 1101 8992
intro 8993
dne 8994
mp 8648 1101 8995
intro 8996
gen 8997
mp 402 1101 8998
intro 8999
dne 9000
intro 9001
intro 9002
gen 9003
gen 9004
gen 9005
mp 416 8679 9006
intro 9007
spec 219 1 1101
spec 218 0 9009
mp 397 9010 1101
mp 102 9011 7375
intro 9012
gen 9013
mp 399 9008 9014
intro 9015
= 8 51
imp 9017 89
all 9018
imp 9019 89
spec 218 51 9009
spec 359 1 1101
spec 358 51 9022
mp 385 1101 1101
intro 9024
intro 9025
mp 387 1101 9026
intro 9027
dne 9028
spec 364 51 1101
mp 372 9029 9030
mp 376 1101 1101
intro 9032
intro 9033
mp 383 9031 9034
intro 9035
dne 9036
mp 376 9023 9037
mp 9020 9021 9038
mp 225 9039 7380
intro 9040
intro 9041
gen 9042
gen 9043
mp 393 9016 9044
intro 9045
gen 7620
mp 365 9046 9047
intro 9048
+ 2108 1
= 9050 1012
imp 9051 89
all 9052
imp 9053 89
= 3247 18
imp 9055 89
all 9056
imp 9057 89
imp 9058 6844
all 9059
spec 171 5 1101
spec 9060 1 9061
spec 169 51 9062
= 174 1012
imp 9064 89
all 9065
imp 9066 89
= 9050 173
imp 9068 89
all 9069
imp 9070 89
+ 117 51
+ 9072 1
= 9073 258
imp 9074 89
all 9075
imp 9076 89
= 9073 5
imp 9078 89
all 9079
imp 9080 89
imp 6690 9081
imp 9077 9082
+ 132 51
+ 9084 1
= 9085 17
imp 9086 89
all 9087
imp 9088 89
= 9085 5
imp 9090 89
all 9091
imp 9092 89
imp 113 9093
imp 9089 9094
all 9095
spec 130 1012 1101
spec 9096 6 9097
spec 9083 1246 9098
= 1012 6
= 2108 1
imp 9101 9081
spec 115 1012 1101
spec 9102 6 9103
= 1 2108
s 7122
s 6103
= 9107 198
refl 9106
law 9109
subst 9108 7122 5 7125 9110
addS 5 0
law 9112
subst 9101 9106 6 9111 9113
refl 1012
law 9115
subst 9105 1012 6 9114 9116
subst 8394 1012 1116 2524 9117
subst 8457 6 1116 9118 8459
subst 9101 1116 6 9119 2524
mp 9100 9104 9120
mp 9071 9099 9121
= 7 1012
imp 9123 89
all 9124
imp 9125 89
= 259 173
imp 9127 89
all 9128
imp 9129 89
imp 191 6690
imp 9130 9131
spec 6699 198 6700
spec 9132 1246 9133
mp 178 9134 1101
= 198 1246
= 6 1
imp 9137 191
spec 115 198 1101
spec 9138 1246 9139
= 1 1012
refl 1246
law 9142
subst 9141 1246 221 1251 9143
= 1012 1
s 3913
= 9106 198
add0 1
law 9148
refl 9146
law 9150
subst 9147 3913 1 9149 9151
addS 1 0
law 9153
subst 9145 9146 198 9152 9154
subst 9141 1246 198 9155 9143
subst 9137 1246 221 1251 9156
subst 9137 221 1246 9144 9157
mp 9136 9140 9158
mp 9126 9135 9159
mp 9067 9122 9160
mp 9054 9063 9161
intro 9162
gen 9163
gen 9164
mp 360 9049 9165
intro 9166
spec 3541 1 1101
subst 544 5 341 1101 6083
subst 2065 341 5 9169 2070
mp 348 9168 9170
intro 9171
mp 3543 1101 9172
intro 9173
gen 9174
mp 344 1101 9175
intro 9176
dne 9177
intro 9178
mp 352 1101 9179
spec 943 1 1101
subst 2114 347 5 1101 2068
subst 281 347 341 2070 9182
mp 342 9181 9183
intro 9184
mp 945 1101 9185
intro 9186
gen 9187
mp 350 1101 9188
intro 9189
dne 9190
intro 9191
mp 353 9180 9192
intro 9193
gen 9194
mp 357 9167 9195
intro 9196
imp 5428 307
imp 9198 89
imp 5992 89
imp 109 9200
= 236 237
imp 9202 89
all 9203
imp 9204 89
+ 274 117
= 9206 237
imp 9207 89
imp 9205 9208
imp 9209 89
+ 238 1
= 9211 753
imp 9212 89
all 9213
imp 9214 89
+ 4463 132
= 9216 753
imp 9217 89
imp 9215 9218
imp 9219 89
imp 5974 89
imp 37 9221
imp 9222 89
imp 7916 9223
imp 9220 9224
s 753
+ 9226 1
= 9227 3179
imp 9228 89
all 9229
imp 9230 89
+ 4282 237
= 9232 3179
imp 9233 89
imp 9231 9234
imp 9235 89
= 237 1
imp 9237 89
imp 280 9238
imp 9239 89
imp 7936 9240
imp 9236 9241
all 9242
* 3179 132
+ 9244 17
= 9245 4395
imp 9246 89
imp 7946 9247
imp 9248 89
imp 7961 7919
imp 9249 9250
all 9251
all 9252
spec 7991 5 8008
spec 9253 117 9254
spec 9243 1 9255
spec 9225 17 9256
mp 9210 9257 1101
mp 7893 9258 1101
mp 5992 1101 1101
intro 9260
intro 9261
mp 9201 9259 9262
intro 9263
dne 9264
intro 9265
mp 7893 9266 8025
mp 5992 1101 9267
intro 9268
gen 9269
mp 7887 1101 9270
intro 9271
dne 9272
intro 9273
mp 7888 9274 8039
intro 9275
mp 5152 9276 8047
intro 9277
= 0 117
imp 9279 89
= 2 132
imp 9281 89
all 9282
imp 9283 89
spec 5941 117 5942
spec 102 117 1101
mp 9284 9285 9286
subst 196 0 117 1101 5714
mp 5390 1101 9288
intro 9289
mp 9280 9287 9290
mp 5395 8060 9291
mp 7891 9278 9292
intro 9293
mp 5428 1101 1101
mp 306 9295 1101
intro 9296
mp 9199 9294 9297
mp 37 1101 9298
intro 9299
gen 9300
mp 308 1101 9301
intro 9302
dne 9303
intro 9304
mp 309 1101 1101
intro 9306
intro 9307
mp 311 1101 9308
intro 9309
dne 9310
mp 309 9305 9311
intro 9312
mp 303 1101 1101
intro 9314
intro 9315
mp 311 1101 9316
intro 9317
dne 9318
mp 303 9313 9319
intro 9320
mp 313 1101 1101
intro 9322
intro 9323
mp 315 1101 9324
intro 9325
dne 9326
mp 299 9327 7830
mp 312 9321 9328
mp 109 1101 9329
intro 9330
subst 367 1 117 7847 5087
mp 295 1101 1101
intro 9333
intro 9334
mp 315 1101 9335
intro 9336
dne 9337
mp 293 9338 1101
subst 281 117 1 9332 9339
mp 109 1101 9340
intro 9341
mp 7794 9331 9342
intro 9343
dne 9344
intro 9345
intro 9346
gen 9347
gen 9348
gen 9349
gen 9350
mp 340 9197 9351
intro 9352
= 237 198
imp 9354 89
all 9355
spec 226 132 1101
spec 5278 132 5283
mp 5268 9358 5293
intro 8023
intro 9360
mp 268 1101 9361
intro 9362
dne 9363
mp 263 9359 9364
mp 723 9357 9365
= 132 17
imp 280 89
imp 9367 9368
imp 9369 89
= 236 6
imp 9371 89
all 9372
imp 9373 89
* 198 132
+ 9375 117
= 9376 753
imp 9377 89
imp 9374 9378
imp 9379 89
* 198 17
+ 9381 5
= 9382 753
imp 9383 89
imp 178 9384
imp 9385 89
= 118 237
imp 9387 89
all 9388
imp 9389 89
= 6269 5
imp 9391 89
all 9392
imp 9393 89
= 8 753
imp 9395 89
all 9396
imp 9397 89
imp 9398 9237
imp 9394 9399
spec 219 132 1101
spec 9400 17 9401
* 6 117
+ 9403 17
= 9404 3179
+ 58 132
= 9406 3179
= 8 132
imp 9408 89
all 9409
imp 9410 89
imp 9407 9411
imp 9405 9412
imp 9130 9413
= 236 258
imp 9415 89
all 9416
imp 9417 89
* 173 5
+ 9419 117
= 9420 4395
+ 8190 237
= 9422 4395
imp 9423 209
imp 9421 9424
imp 9418 9425
all 9426
= 9211 235
imp 9428 89
all 9429
imp 9430 89
+ 8207 132
= 9432 4426
+ 465 17
= 9434 4426
imp 9435 209
imp 9433 9436
imp 9431 9437
all 9438
all 9439
= 244 7992
= 247 7992
imp 9442 209
imp 9441 9443
imp 242 9444
all 9445
all 9446
all 9447
v n11
= 244 9449
= 247 9449
imp 9451 209
imp 9450 9452
imp 242 9453
all 9454
all 9455
all 9456
all 9457
spec 256 753 1101
spec 9458 1 9459
spec 9448 5 9460
spec 9440 117 9461
spec 9427 17 9462
spec 9414 132 9463
mp 178 9464 1101
mp 9383 9465 1101
mp 9377 9466 1101
mp 7461 9402 9467
= 9211 173
imp 9469 89
all 9470
imp 9471 89
* 6 237
+ 9473 132
= 9474 3179
+ 58 17
= 9476 3179
imp 9477 9398
imp 9475 9478
imp 9472 9479
= 9227 258
imp 9481 89
all 9482
imp 9483 89
+ 9419 237
= 9485 4395
+ 8190 117
= 9487 4395
imp 9488 209
imp 9486 9489
imp 9484 9490
all 9491
s 3179
+ 9493 1
= 9494 235
imp 9495 89
all 9496
imp 9497 89
+ 8207 753
= 9499 4426
imp 9500 9436
imp 9498 9501
all 9502
all 9503
spec 9448 117 9460
spec 9504 5 9505
spec 9492 132 9506
spec 9480 17 9507
mp 9374 9508 1101
mp 9377 9509 1101
mp 9383 9510 1101
mp 9390 9468 9511
mp 9367 1101 9512
+ 9375 5
= 9376 9514
= 3236 42
imp 9516 9367
= 3328 13
imp 9518 7937
all 9519
spec 46 117 1101
spec 9520 5 9521
spec 9517 9375 9522
= 9474 1
= 3179 1
= 9404 9476
refl 132
law 9527
subst 5229 132 17 9512 9528
refl 9382
law 9530
subst 9526 17 132 9529 9531
= 1 9404
subst 9533 9382 753 1101 9531
subst 9525 9382 9514 9532 9534
subst 9524 753 9514 9535 1101
mp 9515 9523 9536
mp 280 9513 9537
intro 9538
intro 9539
mp 9383 1101 1101
intro 9541
intro 9542
mp 9385 1101 9543
intro 9544
dne 9545
mp 9383 9540 9546
intro 9547
mp 178 1101 1101
intro 9549
intro 9550
mp 9385 1101 9551
intro 9552
dne 9553
mp 178 9548 9554
intro 9555
+ 4018 17
= 9557 3179
imp 9558 89
imp 6690 9559
imp 9560 89
subst 9561 237 198 1101 1101
mp 9386 9556 9562
intro 9563
mp 9377 1101 1101
intro 9565
intro 9566
mp 9379 1101 9567
intro 9568
dne 9569
mp 9377 9564 9570
intro 9571
mp 9374 1101 1101
intro 9573
intro 9574
mp 9379 1101 9575
intro 9576
dne 9577
mp 9374 9572 9578
intro 9579
= 9211 5
imp 9581 89
all 9582
imp 9583 89
+ 3208 132
= 9585 3179
imp 9586 89
imp 9584 9587
imp 9588 89
subst 9589 237 198 1101 1101
mp 9380 9580 9590
mp 9370 1101 9591
intro 9592
gen 9593
mp 9356 9366 9594
intro 9595
dne 9596
intro 9597
intro 9598
gen 9599
gen 9600
gen 9601
gen 9602
gen 9603
gen 9604
mp 292 9353 9605
intro 9606
* 238 17
+ 9608 132
s 9609
+ 9610 1
= 9611 9609
imp 9612 89
all 9613
imp 9614 89
spec 186 244 1101
* 238 5
+ 9617 117
+ 9618 1
= 9619 9609
imp 9620 89
all 9621
imp 9622 89
= 9611 9618
imp 9624 89
all 9625
imp 9626 89
* 9226 117
+ 9628 237
s 9629
+ 9630 1
* 9226 17
+ 9632 132
= 9631 9633
imp 9634 89
all 9635
imp 9636 89
+ 9633 1
= 9638 5
imp 9639 89
all 9640
imp 9641 89
= 9631 5
imp 9643 89
all 9644
imp 9645 89
imp 9642 9646
imp 9637 9647
* 9493 132
+ 9649 753
s 9650
+ 9651 1
= 9652 17
imp 9653 89
all 9654
imp 9655 89
= 9652 5
imp 9657 89
all 9658
imp 9659 89
imp 113 9660
imp 9656 9661
all 9662
s 244
spec 130 9664 1101
spec 9663 247 9665
spec 9648 244 9666
+ 9608 238
+ 9668 1
= 9669 9618
imp 9670 89
all 9671
imp 9672 89
= 9611 9668
imp 9674 89
all 9675
imp 9676 89
+ 9628 9226
= 9631 9678
imp 9679 89
all 9680
imp 9681 89
+ 9678 1
= 9683 5
imp 9684 89
all 9685
imp 9686 89
imp 9687 9646
imp 9682 9688
spec 9663 8451 9665
spec 9689 247 9690
+ 9608 235
+ 9692 1
= 9693 9668
imp 9694 89
all 9695
imp 9696 89
= 9611 9692
imp 9698 89
all 9699
imp 9700 89
+ 9628 238
= 9631 9702
imp 9703 89
all 9704
imp 9705 89
+ 9702 1
= 9707 5
imp 9708 89
all 9709
imp 9710 89
imp 9711 9646
imp 9706 9712
+ 243 258
spec 9663 9714 9665
spec 9713 8451 9715
= 9664 9714
= 9610 1
imp 9718 9646
spec 115 9664 1101
spec 9719 9714 9720
= 1 9692
addS 243 117
law 9723
refl 9714
law 9725
subst 9722 9714 9664 9724 9726
mp 9717 9721 9727
mp 9701 9716 9728
+ 9608 1
= 9730 9608
imp 9731 89
all 9732
imp 9733 89
+ 9628 1
= 9735 9628
imp 9736 89
all 9737
imp 9738 89
+ 9628 5
= 9707 9740
imp 9741 89
all 9742
imp 9743 89
imp 9584 9744
imp 9739 9745
+ 9649 1
= 9747 9649
imp 9748 89
all 9749
imp 9750 89
+ 9649 17
+ 9752 1
+ 9649 5
= 9753 9754
imp 9755 89
all 9756
imp 9757 89
imp 113 9758
imp 9751 9759
all 9760
s 4395
* 9762 237
+ 9763 1
= 9764 117
imp 9765 89
all 9766
imp 9767 89
+ 9763 17
+ 9769 1
= 9770 140
imp 9771 89
all 9772
imp 9773 89
imp 113 9774
imp 9768 9775
all 9776
all 9777
spec 149 243 1101
spec 9778 243 9779
spec 9761 258 9780
spec 9746 235 9781
spec 97 243 1101
mp 9734 9782 9783
mp 242 9784 1101
mp 9697 9729 9785
mp 9677 9691 9786
+ 9617 1
= 9788 9618
imp 9789 89
all 9790
imp 9791 89
= 9669 9617
imp 9793 89
all 9794
imp 9795 89
= 9683 9632
imp 9797 89
all 9798
imp 9799 89
+ 9632 1
= 9801 5
imp 9802 89
all 9803
imp 9804 89
imp 9805 9687
imp 9800 9806
+ 9649 9493
+ 9808 1
= 9809 17
imp 9810 89
all 9811
imp 9812 89
= 9809 5
imp 9814 89
all 9815
imp 9816 89
imp 113 9817
imp 9813 9818
all 9819
spec 130 8451 1101
spec 9820 246 9821
spec 9807 247 9822
* 238 173
+ 9824 1
= 9825 9617
imp 9826 89
all 9827
imp 9828 89
= 9669 9824
imp 9830 89
all 9831
imp 9832 89
* 9226 258
= 9683 9834
imp 9835 89
all 9836
imp 9837 89
+ 9834 1
= 9839 5
imp 9840 89
all 9841
imp 9842 89
imp 9843 9687
imp 9838 9844
spec 9820 8447 9821
spec 9845 246 9846
= 8451 8447
= 9668 1
imp 9849 9687
spec 115 8451 1101
spec 9850 8447 9851
= 1 9824
mulS 235 5
law 9854
refl 8447
law 9856
subst 9853 8447 8451 9855 9857
mp 9848 9852 9858
mp 9833 9847 9859
= 9211 238
imp 9861 89
all 9862
imp 9863 89
= 9227 9226
imp 9865 89
all 9866
imp 9867 89
* 9226 5
= 9839 9869
imp 9870 89
all 9871
imp 9872 89
imp 6690 9873
imp 9868 9874
= 9494 9493
imp 9876 89
all 9877
imp 9878 89
* 9493 17
+ 9880 1
* 9493 5
= 9881 9882
imp 9883 89
all 9884
imp 9885 89
imp 113 9886
imp 9879 9887
all 9888
+ 9762 1
= 9890 117
imp 9891 89
all 9892
imp 9893 89
* 9762 17
+ 9895 1
= 9896 153
imp 9897 89
all 9898
imp 9899 89
imp 113 9900
imp 9894 9901
all 9902
all 9903
spec 162 235 1101
spec 9904 235 9905
spec 9889 6 9906
spec 9875 1 9907
spec 97 235 1101
mp 9864 9908 9909
mp 191 9910 1101
mp 9829 9860 9911
mp 9796 9823 9912
= 247 247
spec 9790 17 1101
refl 247
law 9916
mp 9914 9915 9917
intro 9918
mp 9792 9913 9919
mp 9673 9787 9920
mp 9627 9667 9921
= 247 244
= 9618 1
imp 9924 9642
spec 115 247 1101
spec 9925 244 9926
= 1 9609
refl 244
law 9929
subst 9928 244 237 1101 9930
subst 9924 237 244 9931 1101
mp 9923 9927 9932
mp 9623 9922 9933
mp 9615 9616 9934
intro 9935
imp 209 89
spec 233 1 1101
spec 232 5 9938
mp 9937 9939 1101
mp 191 9936 9940
intro 9941
dne 9942
intro 9943
intro 9944
intro 9945
gen 9946
gen 9947
gen 9948
gen 9949
gen 9950
gen 9951
mp 257 9607 9952
intro 9953
imp 367 89
spec 215 1 1101
spec 214 5 9956
mp 209 9957 8911
spec 7432 1 7433
subst 367 1 5 1101 5087
mp 109 9959 9960
mp 113 1101 9961
intro 9962
mp 9955 9958 9963
intro 9964
gen 9965
gen 9966
mp 234 9954 9967
intro 9968
spec 203 1 1101
mp 197 9970 7593
intro 9971
gen 9972
mp 227 9969 9973
intro 9974
spec 6699 1 6700
spec 6753 5 9976
imp 282 6690
imp 126 9978
spec 215 5 1101
spec 9979 1 9980
mp 113 9981 1101
mp 192 9982 1101
mp 191 9977 9983
mp 209 9984 1101
mp 6778 6779 9985
intro 9986
dne 9987
intro 9988
intro 9989
gen 9990
gen 9991
mp 220 9975 9992
intro 9993
mp 197 9970 1101
= 236 117
imp 9996 89
all 9997
imp 9998 89
spec 9997 1 1101
+ 235 5
= 10001 1
= 1 138
refl 140
law 10004
subst 10003 140 17 1101 10005
subst 317 17 140 10006 7631
= 10001 133
+ 51 3296
+ 117 198
+ 132 6
= 1 10011
= 10011 1
+ 117 221
+ 132 1116
= 10015 1
+ 51 118
+ 51 3246
= 10018 221
spec 3237 1 3238
refl 10017
law 10021
subst 10019 118 3296 10020 10022
+ 132 221
+ 51 133
= 10024 10025
+ 237 8
+ 5 3327
= 10027 10028
all 10029
spec 34 117 1101
spec 10030 51 10031
spec 10026 1 10032
subst 10016 10017 10009 10023 10033
= 10011 133
refl 10010
law 10036
subst 10035 198 221 9157 10037
subst 10013 10014 10009 10034 10038
subst 10012 10010 10009 10039 10037
+ 51 117
+ 10041 1
+ 51 132
+ 10043 5
= 10044 1
+ 10043 1
= 10046 10025
spec 1521 117 1522
spec 10047 1 10048
subst 10045 10017 10009 10023 10049
= 10001 13
= 235 1
spec 3237 51 3238
= 1 9084
= 9084 1
s 6114
s 7157
= 10057 198
refl 10056
law 10059
subst 10058 6114 117 6116 10060
addS 117 0
law 10062
subst 10055 10056 258 10061 10063
refl 9072
law 10065
subst 10054 9072 258 10064 10066
subst 10052 9072 10041 10053 10067
refl 259
law 10069
subst 10051 258 10041 10068 10070
subst 10002 10042 10009 10050 10071
subst 10002 10009 10010 10040 10072
subst 10008 198 5 8185 10073
subst 10002 140 17 10007 10074
mp 5145 10000 10075
intro 10076
mp 9999 1101 10077
intro 10078
gen 10079
mp 201 9995 10080
intro 10081
dne 10082
mp 5148 1101 10083
intro 10084
= 117 118
subst 10086 0 1 7034 7040
subst 7026 25 5 1101 10087
mp 37 1101 10088
intro 10089
dne 10090
mp 5148 1101 10091
intro 10092
mp 197 10085 10093
intro 10094
dne 10095
mp 5148 1101 10096
intro 10097
gen 10098
mp 112 1101 10099
intro 10100
dne 10101
intro 10102
intro 10103
gen 10104
gen 10105
mp 216 9994 10106
intro 10107
imp 191 89
= 8 173
imp 10110 89
all 10111
imp 10112 89
imp 10109 10113
all 10114
imp 211 10115
all 10116
imp 102 89
imp 10118 397
all 10119
ind 211
mp 102 1101 7375
intro 10122
dne 10123
intro 10124
gen 10125
mp 10120 10121 10126
= 25 258
imp 10128 89
all 10129
imp 10130 89
= 8 235
imp 10132 89
all 10133
imp 10134 89
spec 180 1 1101
spec 179 17 10136
imp 6686 89
imp 10138 9411
spec 10139 1 1101
imp 6686 9374
spec 180 17 1101
spec 10141 1 10142
mp 126 10143 1101
subst 5276 198 5 8185 10144
mp 5148 1101 10145
intro 10146
mp 6814 10140 10147
mp 6655 10137 10148
subst 10135 198 5 8185 10149
mp 10131 1101 10150
intro 10151
gen 10152
mp 201 9995 10153
intro 10154
dne 10155
mp 10113 1101 10156
intro 10157
= 8 258
imp 10159 89
all 10160
imp 10161 89
spec 102 6 1101
subst 10162 0 1 7034 10163
mp 10113 1101 10164
intro 10165
mp 197 10158 10166
intro 10167
dne 10168
intro 10169
gen 10170
intro 10171
gen 10172
mp 10117 10127 10173
mp 212 10108 10174
intro 10175
= 198 0
imp 10177 89
= 6 198
imp 10179 89
all 10180
imp 10181 89
imp 10178 10182
imp 203 10183
all 10184
imp 5663 89
= 0 198
imp 10187 89
all 10188
imp 10189 89
imp 10186 10190
ind 203
mp 5663 1101 5714
intro 10193
dne 10194
intro 10195
mp 10191 10192 10196
= 198 198
spec 10180 1 1101
refl 198
law 10200
mp 10198 10199 10201
intro 10202
intro 10203
intro 10204
gen 10205
mp 10185 10197 10206
mp 204 10176 10207
intro 10208
mp 191 9977 1101
spec 115 1 1101
spec 114 5 10211
mp 367 10212 6084
mp 209 10210 10213
mp 6778 6779 10214
intro 10215
intro 10216
gen 10217
gen 10218
mp 195 10209 10219
intro 10220
nz 1
law 10222
+ 5 198
= 10224 7122
+ 1 6
= 10226 3913
= 6 0
imp 10227 10228
+ 1 173
= 10230 13
= 173 5
imp 10231 10232
all 10233
spec 46 198 1101
spec 10234 0 10235
spec 10229 5 10236
+ 17 6
= 10238 1
+ 173 5
= 10240 1
subst 10241 5 7122 7128 1101
+ 51 13
= 1 10240
+ 1134 5
= 10245 1
+ 51 18
= 10247 221
refl 1188
law 10249
subst 10248 8 13 8670 10250
+ 1134 1
= 10252 2144
spec 1521 5 1522
spec 10253 1 10254
subst 10246 1188 10243 10251 10255
= 10240 13
refl 7
law 10258
subst 10257 6 1116 9118 10259
subst 10241 1519 10243 10256 10260
subst 10244 7 10243 10261 10259
+ 17 1116
= 10263 1
spec 2145 1 2151
subst 10264 1188 10243 10251 10265
= 10238 25
refl 10224
law 10268
subst 10267 198 221 9157 10269
subst 10239 1187 10243 10266 10270
subst 10239 10243 7 10262 10271
subst 10239 7 7122 10242 10272
mp 10225 10237 10273
mp 10177 10223 10274
mp 89 1101 10275
intro 10276
gen 10277
mp 184 1101 10278
intro 10279
dne 10280
intro 10281
gen 10282
mp 187 10221 10283
intro 10284
spec 9128 1 1101
+ 258 5
= 10287 198
subst 544 5 25 7012 6083
= 10287 1
+ 51 42
s 25
s 140
= 1 10293
= 10293 1
+ 42 51
+ 653 51
= 10297 1
+ 1 1134
spec 1189 17 1191
+ 1 2108
+ 5 9072
= 10302 8
spec 6314 51 6315
refl 10301
law 10305
subst 10303 2108 1134 10304 10306
= 6780 2147
spec 22 17 1258
spec 10308 51 10309
subst 10298 10301 10299 10307 10310
subst 10298 10299 10291 10300 10311
s 42
= 1 10297
+ 42 0
s 10315
+ 653 0
s 10317
= 10318 198
add0 42
law 10320
refl 10316
law 10322
subst 10319 10315 42 10321 10323
addS 42 0
law 10325
subst 10298 10316 10313 10324 10326
refl 10296
law 10328
subst 10314 10296 10313 10327 10329
= 10293 198
refl 10292
law 10332
subst 10331 25 42 6316 10333
subst 10295 10313 10296 10330 10334
subst 10295 10296 10291 10312 10335
subst 10294 10292 10291 10336 10333
+ 10041 5
= 10338 1
+ 51 140
= 10340 221
refl 2144
law 10342
subst 10341 25 42 6316 10343
= 10042 10017
spec 1521 17 1522
spec 10345 1 10346
subst 10339 2144 10291 10344 10347
= 10287 13
= 258 1
= 1 9072
= 9072 1
= 10056 198
refl 9107
law 10354
subst 10353 6103 17 6105 10355
addS 17 0
law 10357
subst 10352 9107 173 10356 10358
refl 2108
law 10360
subst 10351 2108 173 10359 10361
subst 10350 2108 1134 10304 10362
refl 174
law 10364
subst 10349 173 1134 10363 10365
subst 10290 10252 10291 10348 10366
subst 10290 10291 10292 10337 10367
subst 10288 25 5 10289 10368
mp 175 10286 10369
intro 10370
mp 9130 1101 10371
intro 10372
gen 10373
mp 112 1101 10374
intro 10375
dne 10376
intro 10377
gen 10378
gen 10379
mp 181 10285 10380
intro 10381
spec 135 1 1101
+ 118 5
= 10384 18
= 3247 118
= 3246 117
imp 10386 10387
= 6920 8
= 2926 5
imp 10389 10390
all 10391
spec 40 118 1101
spec 10392 17 10393
spec 10388 5 10394
+ 3246 17
= 10396 1
+ 1 653
+ 138 5
= 1 10399
= 10399 1
+ 591 5
= 10402 1
+ 5 3296
spec 2149 1 2150
spec 32 117 10405
+ 17 3246
= 10407 25
refl 2147
law 10409
subst 10408 118 3296 10020 10410
+ 17 133
= 6789 10412
spec 2270 117 2271
spec 10413 1 10414
subst 10403 2147 10404 10411 10415
subst 10403 10404 10398 10406 10416
= 10399 13
refl 164
law 10419
subst 10418 140 653 6605 10420
subst 10401 6780 10398 10417 10421
subst 10400 164 10398 10422 10420
+ 3296 5
+ 6660 17
= 10425 1
+ 1 140
+ 5 138
= 10428 8
refl 10427
law 10430
subst 10429 140 653 6605 10431
+ 6660 1
= 10433 3225
spec 22 117 1258
spec 10434 5 10435
subst 10426 10427 10398 10432 10436
= 10396 42
refl 10384
law 10439
subst 10438 118 3296 10020 10440
subst 10397 10424 10398 10437 10441
subst 10397 10398 164 10423 10442
subst 10397 164 18 1101 10443
mp 10385 10395 10444
mp 119 10383 10445
intro 10446
mp 137 1101 10447
intro 10448
gen 10449
mp 167 1101 10450
intro 10451
dne 10452
intro 10453
gen 10454
gen 10455
gen 10456
mp 172 10382 10457
intro 10458
+ 888 1
= 10460 151
imp 10461 89
all 10462
imp 10463 89
+ 4366 1
= 10465 888
imp 10466 89
all 10467
imp 10468 89
+ 3997 439
+ 888 10470
= 10471 151
spec 10467 10470 1101
+ 863 64
+ 4366 10474
= 10475 4018
= 1 6933
refl 6921
law 10478
subst 10477 6921 132 1101 10479
subst 5229 132 6921 10480 9528
* 6933 5
+ 863 10482
+ 4366 10483
* 6933 1
= 10484 10485
= 1 3246
refl 118
law 10488
subst 10487 118 17 1101 10489
subst 317 17 118 10490 7631
= 10484 1
+ 3997 4577
+ 3208 10493
+ 64 10494
* 6921 118
* 6933 3246
= 1 10497
= 10497 1
* 6667 3296
+ 17 753
* 10501 6660
= 10502 1
+ 64 3997
+ 3208 4577
+ 10504 10505
+ 4090 863
+ 3215 4588
+ 10507 10508
= 10509 1
+ 3997 10505
+ 64 10511
+ 863 10508
+ 4090 10513
= 10514 4122
+ 863 3220
+ 863 1
+ 3215 10517
= 10516 10518
+ 4577 8
+ 5 4786
= 10520 10521
all 10522
spec 34 3997 1101
spec 10523 3208 10524
spec 10519 4577 10525
refl 10512
law 10527
subst 10515 10511 10494 10526 10528
+ 10507 1
+ 4090 10517
= 10530 10531
+ 865 5
+ 10533 1
+ 865 8
= 10534 10535
all 10536
spec 23 64 1101
spec 10537 3997 10538
spec 10532 10505 10539
subst 10510 10512 10495 10529 10540
* 5 3296
* 237 3296
+ 10542 10543
* 17 6660
* 753 6660
+ 10545 10546
= 10547 1
+ 10504 10543
+ 10507 10546
= 10550 10530
= 10546 1
+ 595 888
+ 754 4366
= 10554 1
+ 3208 888
+ 3215 4366
= 10557 3220
spec 3258 117 3259
refl 10556
law 10560
subst 10558 888 4577 10559 10561
+ 1 4366
= 10554 10563
refl 10553
law 10565
subst 10564 595 3208 3260 10566
subst 10555 10556 10505 10562 10567
* 753 8
+ 754 756
= 10569 10570
spec 8961 1 8962
spec 10571 117 10572
subst 10552 10553 10505 10568 10573
refl 10549
law 10575
subst 10551 10543 10505 10574 10576
+ 1 10546
= 10547 10578
= 10545 1
+ 59 3997
+ 69 863
+ 1 863
= 10582 10583
= 70 2741
spec 66 5 1101
spec 10585 1 10586
refl 10581
law 10588
subst 10584 59 64 10587 10589
spec 2516 1 2517
spec 72 117 10591
subst 10580 10581 10504 10590 10592
refl 10544
law 10594
subst 10579 10542 10504 10593 10595
subst 10548 10549 10506 10577 10596
* 10501 1
+ 70 756
= 10598 10599
spec 2656 237 2657
spec 10600 3296 10601
subst 10503 10544 10506 10597 10602
subst 10503 10506 10495 10541 10603
* 6667 118
* 10501 3246
= 10606 10598
refl 10605
law 10608
subst 10607 118 3296 10020 10609
* 1 3246
= 10497 10611
spec 6386 5 6387
refl 10496
law 10614
subst 10612 6921 6667 10613 10615
subst 10499 10605 10500 10610 10616
subst 10499 10500 10495 10604 10617
subst 10498 10496 10495 10618 10615
+ 3208 3997
+ 64 10620
+ 4577 10621
+ 3215 863
+ 4090 10623
+ 4588 10624
= 10625 1
+ 4577 10620
+ 64 10627
+ 4588 10623
+ 4090 10629
= 10630 4122
= 10629 1
+ 4577 3997
+ 3208 10633
+ 4588 863
+ 3215 10635
= 10636 3220
+ 4588 1
+ 1 4588
= 10638 10639
spec 15 4577 1101
spec 10640 3997 10641
refl 10634
law 10643
subst 10637 10633 10493 10642 10644
+ 4588 3220
+ 3215 10638
= 10646 10647
* 237 3179
+ 10649 8
+ 10649 1
+ 5 10651
= 10650 10652
all 10653
spec 34 4577 1101
spec 10654 3208 10655
spec 10648 3997 10656
subst 10632 10634 10494 10645 10657
refl 10628
law 10659
subst 10631 10627 10494 10658 10660
+ 4588 4122
+ 4090 10638
= 10662 10663
spec 10654 64 10655
spec 10664 10620 10665
subst 10626 10628 10495 10661 10666
* 6921 1
+ 3997 10668
+ 4577 10669
+ 4588 10483
= 10671 10638
= 10483 1
+ 64 3208
+ 3997 10674
+ 4090 3215
+ 863 10676
= 10677 1
+ 3997 3208
+ 64 10679
+ 863 3215
+ 4090 10681
= 10682 4122
= 10517 10583
spec 15 3997 1101
spec 10684 3208 10685
refl 10680
law 10687
subst 10683 10679 10620 10686 10688
+ 863 4122
= 10690 10531
spec 10523 64 10524
spec 10691 3208 10692
subst 10678 10680 10621 10689 10693
= 10483 10517
= 10482 1
* 6667 1
* 10501 5
= 10698 1
+ 59 595
+ 69 754
= 10701 1
+ 64 595
+ 4090 754
= 10704 4122
refl 10703
law 10706
subst 10705 595 3208 3260 10707
= 10701 3264
refl 10700
law 10710
subst 10709 59 64 10587 10711
subst 10702 10703 10674 10708 10712
spec 10600 1 10601
subst 10699 10700 10674 10713 10714
= 10482 64
refl 10668
law 10717
subst 10716 6921 6667 10613 10718
subst 10696 10697 10674 10715 10719
refl 10669
law 10721
subst 10695 10668 10674 10720 10722
subst 10673 10675 10621 10694 10723
refl 10670
law 10725
subst 10672 10669 10621 10724 10726
+ 1 10483
= 10484 10728
+ 888 10669
refl 10730
law 10731
subst 10729 888 4577 10559 10732
subst 10492 10670 10622 10727 10733
subst 10492 10622 10495 10667 10734
subst 10492 10495 10496 10619 10735
subst 10486 118 17 10491 10736
subst 10476 6921 132 10481 10737
mp 10472 10473 10738
intro 10739
mp 10469 1101 10740
intro 10741
gen 10742
mp 121 1101 10743
intro 10744
dne 10745
mp 10464 1101 10746
intro 10747
gen 10748
mp 136 1101 10749
intro 10750
dne 10751
intro 10752
intro 10753
gen 10754
gen 10755
gen 10756
gen 10757
mp 163 10459 10758
intro 10759
+ 3168 1
= 10761 138
imp 10762 89
all 10763
imp 10764 89
+ 3178 1
= 10766 3168
imp 10767 89
all 10768
imp 10769 89
+ 3168 8
= 10771 138
spec 10768 8 1101
+ 3178 18
= 10774 3296
= 10774 6934
= 10774 1
+ 5 3361
+ 1 10778
+ 6921 118
+ 6933 3246
= 1 10781
= 10781 1
+ 6667 3296
+ 10501 6660
= 10785 1
+ 1 3361
+ 5 10787
spec 32 3361 10405
+ 237 3296
+ 5 10790
+ 753 6660
+ 17 10792
= 10793 25
= 10792 1
+ 1 3168
+ 5 3178
= 10797 8
spec 6386 117 6387
refl 10796
law 10800
subst 10798 3168 3361 10799 10801
+ 3179 8
+ 5 6515
= 10803 10804
all 10805
spec 34 237 1101
spec 10806 1 10807
spec 6271 117 10808
subst 10795 10796 10787 10802 10809
refl 10791
law 10811
subst 10794 10790 10787 10810 10812
+ 10501 1
+ 17 6269
= 10814 10815
spec 2270 237 2271
spec 10816 3296 10817
subst 10786 10791 10788 10813 10818
subst 10786 10788 10779 10789 10819
+ 6667 118
+ 10501 3246
= 10822 10814
refl 10821
law 10824
subst 10823 118 3296 10020 10825
+ 1 3246
= 10781 10827
refl 10780
law 10829
subst 10828 6921 6667 10613 10830
subst 10783 10821 10784 10826 10831
subst 10783 10784 10779 10820 10832
subst 10782 10780 10779 10833 10830
+ 3361 13
+ 7256 6751
= 10836 1
+ 1 6667
+ 117 10838
+ 5 10501
+ 132 10840
= 10841 1
+ 117 6667
+ 1 10843
+ 132 10501
+ 5 10845
= 10846 8
+ 132 25
= 10848 10412
spec 10030 5 10031
spec 10849 237 10850
refl 10844
law 10852
subst 10847 10843 10778 10851 10853
spec 10030 1 10031
spec 3226 6667 10855
subst 10842 10844 10779 10854 10856
+ 237 13
+ 117 10858
+ 753 6751
+ 132 10860
= 10861 133
= 10860 1
+ 1 6921
+ 5 6933
= 10865 8
refl 10864
law 10867
subst 10866 6921 6667 10613 10868
spec 6271 5 10808
subst 10863 10864 10838 10869 10870
refl 10859
law 10872
subst 10862 10858 10838 10871 10873
+ 7256 1
+ 132 6269
= 10875 10876
= 8715 10027
all 10878
spec 23 117 1101
spec 10879 237 10880
spec 10877 13 10881
subst 10837 10859 10839 10874 10882
subst 10837 10839 10779 10857 10883
+ 3361 8
+ 7256 18
= 10886 10875
refl 10885
law 10888
subst 10887 8 13 8670 10889
+ 1 18
= 10774 10891
refl 10771
law 10893
subst 10892 3168 3361 10799 10894
subst 10777 10885 10835 10890 10895
subst 10777 10835 10779 10884 10896
subst 10777 10779 10780 10834 10897
subst 10776 118 17 10491 10898
subst 10775 6921 132 10481 10899
mp 10772 10773 10900
intro 10901
mp 10770 1101 10902
intro 10903
gen 10904
mp 121 1101 10905
intro 10906
dne 10907
mp 10765 1101 10908
intro 10909
gen 10910
mp 136 1101 10911
intro 10912
dne 10913
intro 10914
intro 10915
gen 10916
gen 10917
gen 10918
gen 10919
mp 150 10760 10920
intro 10921
= 3224 17
spec 7459 8 1101
+ 237 18
= 10925 1
= 10925 13
= 1 2926
refl 3246
law 10929
subst 10928 3246 117 1101 10930
refl 117
law 10932
subst 3677 117 3246 10931 10933
+ 1 6660
+ 2926 5
= 1 10936
= 10936 1
+ 6801 5
= 10939 1
+ 5 3236
spec 32 132 10405
+ 17 6921
= 10943 25
spec 3329 1 3330
refl 3225
law 10946
subst 10944 133 3236 10945 10947
+ 17 3327
= 6802 10949
spec 2270 132 2271
spec 10950 1 10951
subst 10940 3225 10941 10948 10952
subst 10940 10941 10935 10942 10953
= 10936 13
spec 3329 5 3330
refl 3247
law 10957
subst 10955 3246 6660 10956 10958
subst 10938 10433 10935 10954 10959
subst 10937 3247 10935 10960 10958
+ 132 13
+ 237 6751
= 10963 1
+ 5 2926
= 10965 8
refl 10827
law 10967
subst 10966 3246 6660 10956 10968
spec 6272 1 6273
spec 10029 5 10970
subst 10964 10827 10935 10969 10971
= 10925 3327
refl 3224
law 10974
subst 10973 8 13 8670 10975
subst 10926 10962 10935 10972 10976
subst 10926 10935 3247 10961 10977
subst 10927 3246 117 10934 10978
subst 10926 118 17 10491 10979
mp 10923 10924 10980
intro 10981
mp 7461 1101 10982
intro 10983
gen 10984
mp 121 1101 10985
intro 10986
dne 10987
mp 6844 1101 10988
intro 10989
gen 10990
mp 121 1101 10991
intro 10992
dne 10993
intro 10994
intro 10995
gen 10996
gen 10997
gen 10998
mp 131 10922 10999
intro 11000
= 7122 1
spec 111 0 1101
= 6103 1
subst 11004 5 1 1101 7125
mp 11002 11003 11005
intro 11006
intro 11007
gen 11008
gen 11009
mp 116 11001 11010
intro 11011
= 1246 198
spec 105 51 1101
= 1 6
subst 11015 198 221 9157 10201
subst 9145 221 198 11016 1251
mp 11013 11014 11017
intro 11018
gen 11019
mp 108 11012 11020
intro 11021
spec 100 1 1101
mp 3 11023 7848
intro 11024
gen 11025
mp 103 11022 11026
intro 11027
= 3913 1
spec 95 0 1101
mp 11029 11030 9149
intro 11031
gen 11032
mp 98 11028 11033
intro 11034
* 1 0
= 11036 0
spec 90 0 1101
mul0 1
law 11039
mp 11037 11038 11040
intro 11041
gen 11042
mp 93 11035 11043
intro 11044
* 69 198
* 5 198
* 17 11047
= 11046 11048
imp 84 11049
all 11050
* 59 0
* 5 11036
= 11052 11053
ind 84
* 69 0
= 11056 1
= 5722 70
= 1 5718
refl 11036
law 11060
subst 11059 11036 0 11040 11061
refl 5718
law 11063
subst 11058 0 11036 11062 11064
= 1 5722
subst 11066 5718 0 5730 11064
subst 5063 5718 11053 11065 11067
mul0 59
law 11069
subst 11057 0 11053 11068 11070
mp 11054 11055 11071
* 499 6
= 11073 1
+ 82 69
* 499 5
+ 11076 499
= 11077 1
+ 83 69
* 117 69
+ 11080 499
= 11081 1
+ 59 5
* 17 11083
+ 69 17
* 117 11085
= 11086 304
* 17 6
= 1 11088
mulS 5 1
law 11090
refl 11047
law 11092
subst 11089 11047 11083 11091 11093
refl 11084
law 11095
subst 11087 11083 11047 11094 11096
= 1 11086
* 117 479
+ 11080 304
= 11099 11100
spec 4034 59 4035
spec 11101 5 11102
subst 11098 11084 11079 11103 11096
subst 11082 11084 11048 11097 11104
+ 1 499
= 11077 11106
refl 11075
law 11108
subst 11107 82 83 1101 11109
subst 11078 11079 11048 11105 11110
mulS 69 1
law 11112
subst 11074 11075 11048 11111 11113
intro 11114
gen 11115
mp 11051 11072 11116
gen 11117
gen 11118
mp 87 11045 11119
intro 11120
* 626 5
= 11122 1
* 1 18
* 5 626
= 11125 1
+ 2741 64
+ 3997 4090
= 11128 1
+ 70 64
+ 153 4090
= 11131 7338
spec 66 1 1101
spec 65 5 11133
refl 11130
law 11135
subst 11132 64 59 11134 11136
+ 1 4090
= 11128 11138
spec 65 17 11133
refl 11127
law 11141
subst 11139 2741 70 11140 11142
subst 11129 11130 77 11137 11143
* 5 118
+ 3997 59
= 11145 11146
spec 74 1 1101
spec 73 17 11148
spec 11147 5 11149
subst 11126 11127 77 11144 11150
* 626 1
* 1 626
= 11152 11153
spec 66 18 1101
spec 11154 1 11155
subst 11123 11124 77 11151 11156
gen 11157
gen 11158
gen 11159
mp 81 11121 11160
intro 11161
* 17 10224
* 17 198
+ 69 11164
= 11163 11165
imp 72 11166
all 11167
* 5 3913
+ 59 5718
= 11169 11170
ind 72
* 17 7122
= 11173 1
= 69 1
+ 59 0
+ 69 0
= 11177 479
refl 11176
law 11179
subst 11178 0 5718 11067 11180
= 1 11177
add0 59
law 11183
subst 11182 11176 59 11184 11180
subst 11175 11176 11170 11181 11185
= 11173 70
refl 11169
law 11188
subst 11187 3913 1 9149 11189
subst 11174 59 11170 11186 11190
mp 11171 11172 11191
* 117 10238
= 11193 1
* 17 9
s 18
* 117 11196
= 11197 1
+ 68 17
* 117 18
+ 11200 117
= 11201 1
+ 71 17
+ 499 153
+ 11204 117
= 11205 1
+ 70 17
+ 69 11207
+ 153 117
+ 499 11209
= 11210 500
* 117 6
= 1 11212
mulS 17 1
law 11214
refl 11164
law 11216
subst 11213 11164 11207 11215 11217
refl 11208
law 11219
subst 11211 11207 11164 11218 11220
+ 11204 1
+ 499 7338
= 11222 11223
+ 7902 1
+ 264 8
= 11225 11226
all 11227
spec 23 69 1101
spec 11228 70 11229
spec 11224 17 11230
subst 11206 11208 11165 11221 11231
= 11201 3296
refl 11199
law 11234
subst 11233 68 71 1101 11235
subst 11202 11203 11165 11232 11236
mulS 17 8
law 11238
subst 11198 11199 11165 11237 11239
= 11193 304
addS 5 1
law 11242
refl 11163
law 11244
subst 11241 10224 9 11243 11245
subst 11194 11195 11165 11240 11246
intro 11247
gen 11248
mp 11168 11192 11249
gen 11250
gen 11251
mp 75 11162 11252
intro 11253
* 198 5
= 11047 11255
imp 65 11256
all 11257
= 11036 48
ind 65
= 5718 1
= 1 701
refl 48
law 11263
subst 11262 48 0 6107 11264
subst 11261 0 48 11265 11040
mp 11259 11260 11266
= 11088 1
= 11085 1
+ 64 5
* 6 17
= 1 11271
spec 62 1 1101
spec 61 5 11273
refl 11255
law 11275
subst 11272 11255 11270 11274 11276
= 11085 42
refl 11083
law 11279
subst 11278 59 64 1101 11280
subst 11269 11270 11255 11277 11281
subst 11268 11083 11255 11282 11091
intro 11283
gen 11284
mp 11258 11267 11285
gen 11286
mp 67 11254 11287
intro 11288
* 6 198
+ 11047 198
= 11290 11291
imp 61 11292
all 11293
+ 11036 0
= 8325 11295
ind 61
= 8329 1
= 1 5719
add0 11036
law 11300
refl 11295
law 11302
subst 11299 11295 11036 11301 11303
subst 5063 11036 11295 11304 11062
subst 11298 0 11295 11305 8333
mp 11296 11297 11306
* 173 6
= 11308 1
+ 9419 173
= 11310 1
+ 60 6
+ 69 5
+ 11313 173
= 11314 1
+ 60 5
s 11316
+ 11313 17
s 11318
= 11319 1
+ 11083 1
s 11321
+ 11085 5
s 11323
= 11324 1
+ 11083 198
+ 11085 6
= 11327 10226
refl 11326
law 11329
subst 11328 11083 11047 11094 11330
= 1 11327
addS 11083 1
law 11333
subst 11332 11326 11322 11334 11330
subst 11325 11326 11291 11331 11335
= 11319 198
+ 11313 1
+ 479 5
= 11338 11339
+ 7839 1
+ 500 5
= 11341 11342
all 11343
spec 29 59 1101
spec 11344 1 11345
spec 11340 5 11346
refl 11317
law 11348
subst 11337 11316 11321 11347 11349
subst 11320 11322 11291 11336 11350
addS 60 5
law 11352
subst 11315 11317 11291 11351 11353
= 11310 10230
subst 11355 58 60 1101 8466
subst 11311 11312 11291 11354 11356
mulS 6 1
law 11358
subst 11309 8464 11291 11357 11359
intro 11360
gen 11361
mp 11294 11307 11362
gen 11363
mp 63 11289 11364
intro 11365
* 51 198
= 11367 198
imp 56 11368
all 11369
* 51 0
= 11371 0
ind 56
mul0 51
law 11374
mp 11372 11373 11375
* 51 6
= 11377 1
+ 55 51
+ 1337 51
= 11380 1
+ 55 0
s 11382
+ 1337 0
s 11384
= 11385 1
s 55
s 1337
= 11388 198
refl 11387
law 11390
subst 11389 55 1 1101 11391
= 11385 198
add0 55
law 11394
refl 11383
law 11396
subst 11393 11382 55 11395 11397
subst 11386 11387 198 11392 11398
addS 55 0
law 11400
subst 11381 11383 198 11399 11401
mulS 51 1
law 11403
subst 11378 11379 198 11402 11404
intro 11405
gen 11406
mp 11370 11376 11407
mp 57 11366 11408
intro 11409
= 2501 1
+ 11036 1
+ 5718 5
= 11413 1
= 11413 13
refl 11412
law 11416
subst 11415 11036 0 11040 11417
subst 11414 2 1 7848 11418
mulS 1 0
law 11420
subst 11411 11412 1 11419 11421
gen 11422
mp 54 11410 11423
intro 11424
* 0 198
= 11426 0
imp 49 11427
all 11428
* 0 0
= 11430 0
ind 49
mul0 0
law 11433
mp 11431 11432 11434
* 0 6
= 11436 1
+ 48 0
+ 701 0
= 11439 1
add0 48
law 11441
subst 11440 48 0 1101 11442
mulS 0 1
law 11444
subst 11437 11438 0 11443 11445
intro 11446
gen 11447
mp 11429 11435 11448
mp 50 11425 11449
intro 11450
= 118 25
imp 11452 5992
= 133 8
imp 11454 7917
all 11455
spec 40 17 1101
spec 11456 5 11457
spec 11453 1 11458
= 653 1
spec 14 5 1250
subst 11460 13 8 11461 1101
subst 7019 42 8 11462 6316
mp 36 11459 11463
intro 11464
gen 11465
gen 11466
gen 11467
mp 47 11451 11468
intro 11469
+ 17 198
= 11471 10224
imp 11472 37
imp 38 11473
all 11474
= 7122 3913
imp 11476 109
ind 38
subst 11004 3913 1 9149 1101
subst 281 7122 1 11479 7128
intro 11480
mp 11477 11478 11481
= 10292 9
inj 25 8
law 11484
+ 117 6
= 11486 1
subst 11487 10224 9 11243 1101
= 1 11486
addS 17 1
law 11490
refl 11471
law 11492
subst 11489 11471 10292 11491 11493
subst 10295 11471 9 11488 11494
mp 11483 11485 11495
mp 36 1101 11496
intro 11497
intro 11498
gen 11499
mp 11475 11482 11500
gen 11501
gen 11502
mp 41 11470 11503
intro 11504
+ 117 18
= 11506 1
+ 626 5
= 11508 1
+ 6751 1
+ 17 118
= 643 11511
spec 2270 17 2271
spec 11512 1 11513
= 11508 13
refl 19
law 11516
subst 11515 18 6751 6761 11517
subst 11509 11510 31 11514 11518
= 1 11508
+ 626 1
+ 117 25
= 11521 11522
spec 3249 5 3250
spec 11523 1 11524
subst 11520 19 20 11525 11517
subst 11507 19 31 11519 11526
gen 11527
gen 11528
gen 11529
mp 35 11505 11530
intro 11531
+ 17 13
+ 140 17
= 1 11534
spec 3249 1 3250
spec 2269 5 11536
refl 26
law 11538
subst 11535 26 11533 11537 11539
= 11506 118
refl 20
law 11542
subst 11541 8 13 8670 11543
subst 11507 11533 26 11540 11544
subst 11509 20 26 11545 11525
gen 11546
gen 11547
gen 11548
mp 30 11532 11549
intro 11550
+ 18 198
+ 17 10224
= 11552 11553
imp 21 11554
all 11555
+ 8 0
+ 5 3913
= 11557 11558
ind 21
+ 18 0
= 11561 1
= 18 25
= 1 7122
refl 3913
law 11565
subst 11564 3913 1 9149 11566
subst 11563 1 3913 11567 7130
add0 8
law 11569
subst 11562 8 11558 11568 11570
mp 11559 11560 11571
+ 626 6
= 11573 1
s 19
s 11508
= 11576 1
s 20
s 11506
= 11579 1
+ 17 9
+ 117 11196
= 11582 118
= 1 10238
subst 11584 10224 9 11243 10269
refl 11581
law 11586
subst 11583 9 10224 11585 11587
= 1 11582
addS 17 8
law 11590
subst 11589 11581 11578 11591 11587
subst 11580 11581 11553 11588 11592
= 11576 198
refl 11575
law 11595
subst 11594 19 20 1101 11596
subst 11577 11578 11553 11593 11597
addS 18 1
law 11599
subst 11574 11575 11553 11598 11600
intro 11601
gen 11602
mp 11556 11572 11603
gen 11604
gen 11605
mp 24 11551 11606
intro 11607
+ 198 5
= 10224 11609
imp 14 11610
all 11611
= 3913 2
ind 14
= 1 8705
refl 2
law 11616
subst 11615 2 1 7848 11617
subst 11002 1 2 11618 9149
mp 11613 11614 11619
= 11196 1
s 13
+ 6 17
= 1 11623
spec 11 1 1101
spec 10 5 11625
refl 11609
law 11627
subst 11624 11609 11622 11626 11628
= 11196 198
refl 9
law 11631
subst 11630 8 13 1101 11632
subst 11621 11622 11609 11629 11633
subst 10239 9 11609 11634 11243
intro 11635
gen 11636
mp 11612 11620 11637
gen 11638
mp 16 11608 11639
intro 11640
+ 6 198
s 10224
= 11642 11643
imp 10 11644
all 11645
+ 198 0
= 11647 9146
ind 10
+ 6 0
= 11650 1
subst 10179 1 3913 11567 10201
add0 198
law 11653
subst 11651 198 9146 11652 11654
mp 11648 11649 11655
+ 173 6
= 11657 1
s 7
s 10240
= 11660 1
s 9
s 11196
= 11663 198
refl 11662
law 11665
subst 11664 9 10224 11585 11666
= 11660 198
refl 11659
law 11669
subst 11668 7 9 1101 11670
subst 11661 11662 11643 11667 11671
addS 6 1
law 11673
subst 11658 11659 11643 11672 11674
intro 11675
gen 11676
mp 11646 11656 11677
gen 11678
mp 12 11641 11679
intro 11680
+ 0 198
= 11682 198
imp 3 11683
all 11684
= 5725 0
ind 3
mp 11686 11687 5727
+ 0 6
= 11689 1
s 2
s 8705
= 11692 198
refl 11691
law 11694
subst 11693 2 1 1101 11695
addS 0 1
law 11697
subst 11690 11691 198 11696 11698
intro 11699
gen 11700
mp 11685 11688 11701
mp 4 11681 11702"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → False)) → False) → (((Nat.succ 0) + n1) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) = n1) → False)) → False)))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) → (((Nat.succ 0) + n1) = ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))) ∧ ((∃ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n2) = (Nat.succ 0))) → (n1 = 0))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2) = n1)))))) :=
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
