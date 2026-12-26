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
v n5
= 85 86
imp 87 10
all 88
imp 89 10
* 6 2
= 91 26
imp 92 10
all 93
imp 94 10
= 2 83
imp 96 10
= 2 86
imp 97 98
imp 95 99
all 100
imp 101 10
imp 90 102
imp 103 10
* 83 0
s 105
= 85 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 83
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
= 3 86
imp 120 10
all 121
imp 122 10
* 1 26
s 124
= 25 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 14
= 33 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
s 1
* 139 26
s 140
= 32 141
imp 142 10
all 143
imp 144 10
* 2 141
+ 146 6
= 33 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 145 152
imp 153 10
* 1 2
= 155 6
imp 156 10
all 157
imp 158 10
* 14 2
= 160 6
imp 161 10
all 162
imp 163 10
* 5 2
= 165 6
imp 166 10
all 167
imp 168 10
* 0 2
= 170 6
imp 171 10
all 172
imp 173 10
imp 174 164
imp 169 175
all 176
imp 177 10
imp 164 178
imp 179 10
imp 180 10
imp 159 181
imp 182 10
imp 154 183
imp 138 184
imp 123 185
all 186
all 187
all 188
* 86 2
= 190 6
imp 191 10
all 192
imp 193 10
+ 86 2
= 195 14
imp 196 10
all 197
imp 198 10
imp 194 199
imp 199 194
imp 201 10
imp 200 202
imp 203 10
imp 189 204
imp 64 205
imp 119 206
imp 104 207
all 208
all 209
all 210
all 211
all 212
* 83 4
s 214
= 85 215
imp 216 10
all 217
imp 218 10
* 2 215
+ 220 83
= 86 221
imp 222 10
all 223
imp 224 10
imp 225 10
imp 219 226
imp 227 10
* 1 4
s 229
= 25 230
imp 231 10
all 232
imp 233 10
* 2 230
+ 235 14
= 86 236
imp 237 10
all 238
imp 239 10
imp 240 10
imp 234 241
imp 242 10
= 3 26
imp 244 10
all 245
imp 246 10
* 1 33
s 248
= 25 249
imp 250 10
all 251
imp 252 10
* 2 249
+ 254 14
= 40 255
imp 256 10
all 257
imp 258 10
imp 259 10
imp 253 260
imp 261 10
* 139 33
s 263
= 32 264
imp 265 10
all 266
imp 267 10
* 2 264
+ 269 6
= 40 270
imp 271 10
all 272
imp 273 10
imp 274 10
imp 268 275
imp 276 10
imp 277 183
imp 262 278
imp 247 279
all 280
all 281
all 282
* 83 6
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 14 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
= 25 33
imp 299 10
all 300
imp 301 10
* 24 6
s 303
+ 304 2
s 24
* 306 0
s 307
= 305 308
imp 309 10
all 310
imp 311 10
* 2 308
+ 313 303
= 4 314
imp 315 10
all 316
imp 317 10
imp 318 10
imp 312 319
imp 320 10
imp 64 321
imp 302 322
all 323
all 324
s 86
* 326 6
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
imp 325 342
imp 343 10
imp 344 10
imp 298 345
imp 346 10
imp 347 10
all 348
imp 349 10
imp 350 10
all 351
imp 352 10
+ 83 2
= 354 14
imp 355 10
all 356
imp 357 10
imp 353 358
imp 283 359
imp 243 360
imp 228 361
all 362
all 363
all 364
all 365
all 366
imp 367 10
imp 213 368
imp 369 10
imp 370 10
imp 81 371
imp 372 10"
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
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 70 5
imp 747 89
all 748
imp 749 89
imp 207 123
imp 750 751
all 752
all 753
= 48 5
imp 755 89
all 756
imp 757 89
imp 758 206
all 759
imp 298 119
imp 750 761
all 762
all 763
= 59 51
imp 765 89
all 766
imp 767 89
= 1 51
imp 768 769
all 770
s 51
+ 772 1
= 773 5
imp 774 89
all 775
imp 776 89
imp 769 89
= 1 5
imp 778 779
imp 298 780
all 781
imp 782 89
imp 777 783
imp 784 89
imp 768 89
imp 785 786
all 787
imp 231 89
all 789
imp 790 89
imp 791 206
all 792
imp 298 298
imp 102 794
all 795
imp 796 89
imp 92 797
imp 798 89
imp 799 89
imp 102 800
imp 801 89
all 802
+ 69 1
= 804 127
imp 805 89
imp 453 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 259 814
all 815
all 816
= 17 0
= 1 127
imp 818 819
+ 268 5
= 821 142
imp 822 89
all 823
imp 824 89
imp 825 89
imp 453 826
imp 827 89
imp 523 828
imp 829 89
imp 820 830
imp 831 89
imp 808 832
all 833
all 834
all 835
all 836
= 5 0
= 1 17
imp 838 839
+ 70 5
= 841 127
imp 842 89
all 843
imp 844 89
imp 845 89
imp 409 846
imp 847 89
imp 255 848
imp 849 89
imp 840 850
imp 851 89
imp 852 89
all 853
imp 854 89
all 855
all 856
imp 446 298
imp 527 858
all 859
imp 860 89
imp 298 861
imp 862 89
imp 863 89
imp 446 864
imp 865 89
imp 527 298
imp 446 867
all 868
imp 869 89
imp 446 870
imp 871 89
imp 872 89
imp 298 873
imp 874 89
imp 866 875
all 876
all 877
all 878
= 268 18
imp 880 89
all 881
imp 882 89
= 268 5
imp 884 89
all 885
imp 886 89
imp 883 887
imp 272 888
all 889
all 890
all 891
imp 883 272
imp 887 893
all 894
all 895
all 896
+ 17 163
+ 0 268
= 898 899
imp 900 89
all 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 750
all 907
all 908
* 394 5
+ 142 910
* 394 1
+ 127 912
= 911 913
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
+ 127 910
+ 17 912
= 921 922
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
= 911 922
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 929 936
imp 920 937
all 938
all 939
all 940
all 941
* 142 5
+ 127 943
* 142 1
+ 17 945
= 944 946
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
+ 17 943
+ 127 945
= 954 955
imp 956 89
all 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 953 962
all 963
all 964
all 965
= 945 127
imp 967 89
all 968
imp 969 89
imp 953 929
imp 970 971
all 972
all 973
all 974
all 975
imp 750 906
all 977
all 978
imp 398 298
imp 527 980
all 981
imp 982 89
imp 527 983
imp 984 89
imp 985 89
imp 446 986
imp 987 89
imp 446 980
all 989
imp 990 89
imp 527 991
imp 992 89
imp 993 89
imp 298 994
imp 995 89
imp 988 996
imp 920 997
all 998
all 999
all 1000
all 1001
imp 818 838
= 7 142
imp 1004 89
all 1005
imp 1006 89
+ 378 1
= 1008 142
imp 1009 89
imp 1007 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 523 1015
imp 1016 89
imp 1003 1017
imp 1018 89
imp 808 1019
all 1020
all 1021
all 1022
all 1023
imp 838 206
imp 255 811
imp 1026 89
imp 1025 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
all 1032
all 1033
= 695 394
imp 1035 89
all 1036
imp 1037 89
* 142 127
+ 1039 17
= 1040 394
imp 1041 89
imp 1038 1042
imp 1043 89
= 7 394
imp 1045 89
all 1046
imp 1047 89
+ 943 1
= 1049 394
imp 1050 89
imp 1048 1051
imp 1052 89
= 127 5
= 17 1
imp 1055 89
imp 1054 1056
imp 1057 89
imp 1053 1058
imp 1044 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
imp 832 808
imp 1019 1067
imp 523 1068
all 1069
all 1070
all 1071
all 1072
imp 832 805
imp 1019 1074
all 1075
all 1076
all 1077
all 1078
+ 142 268
= 898 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 852 1087
all 1088
all 1089
all 1090
= 127 0
= 5 17
imp 1092 1093
= 184 142
imp 1095 89
all 1096
imp 1097 89
+ 945 17
= 1099 127
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1098 1104
imp 1105 89
imp 389 1106
imp 1107 89
imp 1094 1108
imp 1109 89
imp 398 867
all 1111
imp 1112 89
imp 446 1113
imp 1114 89
imp 1115 89
imp 527 1116
imp 1117 89
imp 996 1118
imp 1110 1119
all 1120
all 1121
all 1122
all 1123
imp 866 89
all 1125
imp 1126 89
imp 405 1127
all 1128
all 1129
all 1130
all 1127
all 1132
imp 750 887
imp 272 1134
all 1135
all 1136
all 1137
* 378 1
= 1139 163
imp 1140 89
all 1141
imp 1142 89
imp 750 1143
all 1144
all 1145
all 1146
imp 818 89
imp 1143 750
imp 1148 1149
all 1150
all 1151
all 1152
= 268 394
imp 1154 89
all 1155
imp 1156 89
= 268 142
imp 1158 89
all 1159
imp 1160 89
= 59 542
imp 1162 89
all 1163
imp 1164 89
imp 398 527
imp 1165 1166
all 1167
imp 1168 89
imp 1161 1169
imp 1170 89
imp 1171 89
imp 1157 1172
imp 1173 89
* 17 394
= 59 1175
imp 1176 89
all 1177
imp 1178 89
* 17 142
= 59 1180
imp 1181 89
all 1182
imp 1183 89
* 17 127
= 59 1185
imp 1186 89
all 1187
imp 1188 89
imp 1184 1189
imp 1179 1190
imp 1174 1191
all 1192
all 1193
all 1194
all 1195
all 1196
imp 119 750
all 1198
all 1199
imp 298 769
imp 446 1201
all 1202
= 55 17
imp 1204 89
all 1205
imp 1206 89
imp 298 768
imp 446 1208
all 1209
imp 1210 89
imp 97 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1203 1216
all 1217
all 1218
imp 446 769
imp 298 1220
all 1221
= 59 378
imp 1223 89
all 1224
imp 1225 89
imp 1226 446
imp 446 1226
imp 1228 89
imp 1227 1229
imp 1230 89
imp 1222 1231
all 1232
all 1233
all 1234
imp 527 769
imp 298 1236
all 1237
imp 1226 298
imp 298 1226
imp 1240 89
imp 1239 1241
imp 1242 89
imp 1238 1243
all 1244
all 1245
all 1246
= 773 127
imp 1248 89
all 1249
imp 1250 89
imp 778 819
imp 527 1252
all 1253
imp 1254 89
imp 1251 1255
imp 1256 89
imp 272 89
imp 1258 887
imp 276 1259
imp 1259 276
imp 1261 89
imp 1260 1262
imp 1263 89
imp 1257 1264
all 1265
all 1266
all 1267
= 945 17
imp 1269 89
all 1270
imp 1271 89
= 912 5
imp 1273 89
all 1274
imp 1275 89
= 945 5
imp 1277 89
all 1278
imp 1279 89
imp 1280 887
imp 1276 1281
all 1282
imp 1283 89
imp 272 1284
imp 1285 89
imp 1286 89
imp 1272 1287
imp 1288 89
imp 887 750
imp 1280 1290
imp 1289 1291
all 1292
all 1293
all 1294
all 1295
all 1291
imp 1297 89
imp 750 1298
imp 1299 89
imp 1300 89
imp 887 1301
imp 1302 89
imp 1303 750
all 1304
all 1305
all 1306
imp 1303 887
all 1308
all 1309
all 1310
* 51 142
s 1312
= 773 1313
imp 1314 89
all 1315
imp 1316 89
* 1 1313
+ 1318 51
= 394 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1317 1324
imp 1325 89
= 695 542
imp 1327 89
all 1328
imp 1329 89
* 313 549
s 1331
= 184 1332
imp 1333 89
all 1334
imp 1335 89
* 1 1332
+ 1337 17
= 720 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1336 1343
imp 1344 89
s 313
* 1346 549
s 1347
= 7 1348
imp 1349 89
all 1350
imp 1351 89
* 1 1348
+ 1353 5
= 720 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1352 1359
imp 1360 89
= 318 5
imp 1362 89
all 1363
imp 1364 89
= 601 5
imp 1366 89
all 1367
imp 1368 89
imp 1369 1290
all 1370
imp 1371 89
imp 750 1372
imp 1373 89
imp 1374 89
imp 1365 1375
imp 1376 89
imp 1361 1377
imp 1345 1378
imp 1330 1379
all 1380
all 1381
all 1382
imp 1383 300
imp 499 1384
imp 1326 1385
all 1386
all 1387
all 1388
all 1389
all 1390
= 773 394
imp 1392 89
all 1393
imp 1394 89
= 1 394
imp 778 1396
imp 1165 1397
all 1398
imp 1399 89
imp 1395 1400
imp 1401 89
* 51 127
s 1403
= 773 1404
imp 1405 89
all 1406
imp 1407 89
* 1 1404
+ 1409 51
= 142 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1408 1415
imp 1416 89
* 313 542
s 1418
= 184 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 17
= 549 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
* 1346 542
s 1433
= 7 1434
imp 1435 89
all 1436
imp 1437 89
* 1 1434
+ 1439 5
= 549 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1438 1445
imp 1446 89
imp 1447 1377
imp 1432 1448
imp 1038 1449
all 1450
all 1451
all 1452
+ 394 1
= 1454 17
imp 1455 89
all 1456
imp 1457 89
imp 1276 1458
imp 1458 1276
imp 1460 89
imp 1459 1461
imp 1462 89
imp 1453 1463
imp 355 1464
imp 1417 1465
imp 1402 1466
all 1467
all 1468
all 1469
all 1470
all 1471
* 51 5
s 1473
= 773 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 51
= 17 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
= 184 0
imp 1488 89
all 1489
imp 1490 89
* 183 5
s 1492
+ 1493 1
s 183
* 1495 127
s 1496
= 1494 1497
imp 1498 89
all 1499
imp 1500 89
* 1 1497
+ 1502 1492
= 142 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1501 1508
imp 1509 89
imp 355 1510
imp 1491 1511
all 1512
all 1513
= 695 1474
imp 1515 89
all 1516
imp 1517 89
+ 1479 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 89
imp 1514 1527
imp 1528 89
imp 1529 89
imp 1487 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 769
all 1539
s 542
= 184 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 1511
all 1546
all 1547
s 591
* 1549 5
s 1550
= 695 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 127
= 17 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
imp 1564 89
imp 1548 1565
imp 1566 89
imp 1567 89
imp 1487 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 184 549
imp 1577 89
all 1578
imp 1579 89
imp 1580 1511
all 1581
all 1582
* 593 5
s 1584
= 695 1585
imp 1586 89
all 1587
imp 1588 89
* 1 1585
+ 1590 127
= 17 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
imp 1598 89
imp 1583 1599
imp 1600 89
imp 1601 89
imp 1487 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
* 183 1
= 5 1611
imp 1612 89
imp 1610 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1576 1618
all 1619
all 1620
imp 713 1511
all 1622
all 1623
imp 709 89
imp 1624 1625
imp 1626 89
imp 1627 89
imp 1487 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 259
all 1637
all 1638
imp 393 298
imp 259 1640
all 1641
imp 1642 750
imp 1383 1643
imp 499 1644
imp 1326 1645
all 1646
all 1647
all 1648
all 1649
all 1650
imp 1487 89
imp 1514 1652
imp 1653 89
imp 1654 89
imp 1487 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
* 183 720
s 1664
= 7 1665
imp 1666 89
all 1667
imp 1668 89
v n9
* 1 1665
+ 1671 5
= 1670 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1669 1677
imp 1678 89
imp 1679 558
imp 541 1680
all 1681
all 1682
= 184 127
imp 1684 89
all 1685
imp 1686 89
= 394 673
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 671 1692
imp 1693 89
imp 1694 558
imp 1687 1695
imp 1683 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
* 591 127
s 1705
+ 1706 1
= 1707 1551
imp 1708 89
all 1709
imp 1710 89
+ 1556 1705
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1719 89
imp 1548 1720
imp 1721 89
imp 1722 89
imp 1487 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1636 1731
all 1732
all 1733
imp 1636 89
all 1735
imp 1736 89
all 1737
imp 1636 750
imp 255 1739
all 1740
all 1741
= 592 1585
imp 1743 89
all 1744
imp 1745 89
+ 1590 142
= 17 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1746 1752
imp 1753 89
imp 1754 89
imp 1583 1755
imp 1756 89
imp 1757 89
imp 1487 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1610 119
imp 1766 1767
all 1768
all 1769
all 1770
+ 720 542
= 184 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 1511
all 1777
all 1778
+ 542 142
s 1780
* 1781 5
s 1782
= 695 1783
imp 1784 89
all 1785
imp 1786 89
* 1 1783
+ 1788 127
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1787 1794
imp 1795 89
imp 1796 89
imp 1779 1797
imp 1798 89
imp 1799 89
imp 1487 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 887
all 1809
all 1810
imp 1636 1811
all 1812
all 1813
= 184 720
imp 1815 89
all 1816
imp 1817 89
imp 1818 1511
all 1819
all 1820
* 1541 5
s 1822
= 592 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 142
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1836 89
imp 1821 1837
imp 1838 89
imp 1839 89
imp 1487 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1610 750
imp 1848 1849
all 1850
all 1851
imp 123 1852
all 1853
all 1854
imp 1636 887
all 1856
imp 123 1857
imp 255 1858
all 1859
all 1860
imp 1383 1849
imp 499 1862
imp 1326 1863
all 1864
all 1865
all 1866
all 1867
all 1868
imp 1610 255
imp 1383 1870
imp 499 1871
imp 1326 1872
all 1873
all 1874
all 1875
all 1876
all 1877
imp 1878 89
imp 1472 1879
imp 1880 89
hyp
mp 746 1882 1882
mp 1472 1882 1882
mp 1878 1884 1882
intro 1885
mp 1881 1883 1886
intro 1887
intro 1888
= 0 5
imp 1890 89
= 2 17
imp 1892 89
all 1893
imp 1894 89
= 0 1
imp 1896 89
imp 1897 259
imp 112 1898
spec 225 0 1882
spec 1899 5 1900
spec 112 5 1882
mp 1895 1901 1902
imp 259 1897
spec 204 0 1882
spec 1904 1 1905
= 695 1823
imp 1907 89
all 1908
imp 1909 89
+ 1828 127
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1821 1919
imp 1920 89
imp 1921 89
imp 1487 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 259
spec 1638 17 1882
spec 1931 1 1932
mp 1610 1933 1882
mp 259 1906 1934
refl 1
law 1936
subst 779 1 0 1882 1937
mp 1896 1935 1938
intro 1939
spec 759 1 1882
* 51 394
s 1942
= 773 1943
imp 1944 89
all 1945
imp 1946 89
* 1 1943
+ 1948 51
= 542 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1947 1954
imp 1955 89
* 591 394
s 1957
= 695 1958
imp 1959 89
all 1960
imp 1961 89
* 1 1958
+ 1963 127
= 542 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1962 1969
imp 1970 89
= 695 549
imp 1972 89
all 1973
imp 1974 89
* 313 720
s 1976
= 184 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 17
= 1670 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
* 1346 720
s 1991
= 7 1992
imp 1993 89
all 1994
imp 1995 89
* 1 1992
+ 1997 5
= 1670 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1996 2003
imp 2004 89
imp 2005 1377
imp 1990 2006
imp 1975 2007
all 2008
all 2009
all 2010
imp 1930 887
imp 2011 2012
imp 1971 2013
imp 1956 2014
* 51 542
s 2016
= 773 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 51
= 549 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
* 593 542
s 2031
= 184 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 17
= 549 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
= 695 720
imp 2046 89
all 2047
imp 2048 89
* 313 1670
s 2050
= 184 2051
imp 2052 89
all 2053
imp 2054 89
v n10
* 1 2051
+ 2057 17
= 2056 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2055 2063
imp 2064 89
* 1346 1670
s 2066
= 7 2067
imp 2068 89
all 2069
imp 2070 89
* 1 2067
+ 2072 5
= 2056 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2071 2078
imp 2079 89
imp 2080 1377
imp 2065 2081
imp 2049 2082
all 2083
all 2084
all 2085
= 184 1670
imp 2087 89
all 2088
imp 2089 89
imp 2090 1511
all 2091
all 2092
s 549
* 2094 5
s 2095
= 695 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 127
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
imp 2109 89
imp 2093 2110
imp 2111 89
imp 2112 89
imp 1487 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 750
imp 2086 2122
imp 2045 2123
imp 2030 2124
all 2125
* 51 549
s 2127
= 773 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 51
= 720 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
* 313 2056
s 2142
= 184 2143
imp 2144 89
all 2145
imp 2146 89
v n11
* 1 2143
+ 2149 17
= 2148 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2147 2155
imp 2156 89
* 1346 2056
s 2158
= 7 2159
imp 2160 89
all 2161
imp 2162 89
* 1 2159
+ 2164 5
= 2148 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2163 2170
imp 2171 89
imp 2172 1377
imp 2157 2173
imp 1330 2174
all 2175
all 2176
all 2177
imp 2178 1849
imp 1345 2179
imp 2141 2180
all 2181
all 2182
= 1670 1319
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 1317 2188
imp 2189 89
= 1670 492
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 490 2195
imp 2196 89
v n12
= 2198 1338
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 1336 2203
imp 2204 89
= 2198 1354
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 1352 2210
imp 2211 89
imp 2212 1377
imp 2205 2213
imp 1330 2214
all 2215
all 2216
all 2217
imp 2218 1849
imp 2197 2219
imp 2190 2220
all 2221
all 2222
all 2223
spec 1868 142 1882
spec 2224 127 2225
spec 2183 17 2226
spec 2126 5 2227
spec 2015 1 2228
mp 1326 2229 1882
mp 499 2230 1882
mp 1383 2231 1882
mp 1610 2232 1882
subst 298 5 0 1882 2233
mp 758 1941 2234
mp 206 1940 2235
intro 2236
refl 0
law 2238
subst 206 0 5 1882 2239
mp 838 2237 2240
intro 2241
mp 1891 1903 2242
intro 2243
intro 2244
intro 2245
intro 2246
gen 2247
gen 2248
gen 2249
gen 2250
gen 2251
mp 1878 1889 2252
intro 2253
= 8 394
imp 2255 89
all 2256
imp 2257 89
imp 2258 298
imp 259 2259
all 2260
imp 2261 887
imp 2011 2262
imp 1971 2263
imp 1956 2264
= 8 542
imp 2266 89
all 2267
imp 2268 89
imp 2269 298
imp 259 2270
all 2271
imp 2272 750
imp 2086 2273
imp 2045 2274
imp 2030 2275
all 2276
imp 2178 1643
imp 1345 2278
imp 2141 2279
all 2280
all 2281
imp 2218 1643
imp 2197 2283
imp 2190 2284
all 2285
all 2286
all 2287
spec 1650 142 1882
spec 2288 127 2289
spec 2282 17 2290
spec 2277 5 2291
spec 2265 1 2292
mp 1326 2293 1882
mp 499 2294 1882
mp 1383 2295 1882
spec 1860 1 1882
spec 1859 127 2297
mp 259 2298 1882
mp 393 2299 1882
spec 2122 5 2300
mp 1848 2301 1882
intro 2302
intro 2303
gen 2304
mp 1642 2296 2305
intro 2306
intro 2307
intro 2308
intro 2309
gen 2310
gen 2311
gen 2312
gen 2313
gen 2314
mp 1869 2254 2315
intro 2316
imp 1930 89
all 2318
spec 1737 17 1882
= 912 17
imp 2321 89
all 2322
imp 2323 89
imp 750 1276
imp 2324 2325
* 542 1
= 2327 17
imp 2328 89
all 2329
imp 2330 89
= 2327 5
imp 2332 89
all 2333
imp 2334 89
imp 750 2335
imp 2331 2336
all 2337
spec 1137 127 1882
spec 2338 1 2339
spec 2326 5 2340
= 246 394
imp 2342 89
all 2343
imp 2344 89
imp 2121 1276
imp 2345 2346
spec 1741 127 1882
spec 2347 1 2348
mp 389 2349 1882
mp 1930 2350 1882
mp 1280 2341 2351
= 592 2096
imp 2353 89
all 2354
imp 2355 89
+ 2101 142
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 2093 2365
imp 2366 89
imp 2367 89
imp 1487 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 1930 750
imp 2376 2377
= 184 2056
imp 2379 89
all 2380
imp 2381 89
imp 2382 1511
all 2383
all 2384
s 720
* 2386 5
s 2387
= 592 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 142
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 89
imp 2385 2402
imp 2403 89
imp 2404 89
imp 1487 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 2122
all 2414
= 1454 5
imp 2416 89
all 2417
imp 2418 89
= 184 2148
imp 2420 89
all 2421
imp 2422 89
imp 2423 1511
all 2424
all 2425
s 1670
* 2427 5
s 2428
= 592 2429
imp 2430 89
all 2431
imp 2432 89
* 1 2429
+ 2434 142
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
imp 2442 89
imp 2426 2443
imp 2444 89
imp 2445 89
imp 1487 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 1849
all 2455
all 2456
imp 2419 2457
spec 1854 127 1882
spec 2458 17 2459
mp 147 2460 1882
spec 2415 1 2461
spec 2378 5 2462
mp 1930 2463 1882
mp 1766 2464 1882
mp 298 2352 2465
mp 1272 1882 2466
intro 2467
gen 2468
mp 2319 2320 2469
intro 2470
dne 2471
intro 2472
gen 2473
intro 2474
intro 2475
gen 2476
gen 2477
mp 1861 2317 2478
intro 2479
+ 1670 394
= 184 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 1511
all 2486
all 2487
+ 549 127
s 2489
* 2490 5
s 2491
= 592 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 142
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 89
imp 2488 2506
imp 2507 89
imp 2508 89
imp 1487 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
+ 2056 542
= 184 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 1511
all 2523
all 2524
+ 720 142
s 2526
* 2527 5
s 2528
= 695 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 127
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
imp 2542 89
imp 2525 2543
imp 2544 89
imp 2545 89
imp 1487 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 1280
+ 2148 542
= 184 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 1511
all 2561
all 2562
+ 1670 142
s 2564
* 2565 5
s 2566
= 695 2567
imp 2568 89
all 2569
imp 2570 89
* 1 2567
+ 2572 127
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2571 2578
imp 2579 89
imp 2580 89
imp 2563 2581
imp 2582 89
imp 2583 89
imp 1487 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 1276
all 2593
+ 593 1
= 2595 2096
imp 2596 89
all 2597
imp 2598 89
+ 2101 394
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 2093 2608
imp 2609 89
imp 2610 89
imp 1487 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
= 695 2388
imp 2620 89
all 2621
imp 2622 89
+ 2393 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 2385 2632
imp 2633 89
imp 2634 89
imp 1487 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
+ 2198 542
= 184 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 1511
all 2649
all 2650
+ 2056 142
s 2652
* 2653 5
s 2654
= 695 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 127
= 17 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
imp 2668 89
imp 2651 2669
imp 2670 89
imp 2671 89
imp 1487 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 887
all 2681
all 2682
imp 2643 2683
spec 1813 142 1882
spec 2684 17 2685
mp 2619 2686 1882
spec 2594 1 2687
spec 2555 5 2688
imp 541 1511
all 2690
all 2691
* 313 5
s 2693
= 2595 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 394
= 17 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
imp 2707 89
imp 2692 2708
imp 2709 89
imp 2710 89
imp 1487 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
= 1 505
refl 143
law 2721
subst 2720 143 127 1882 2722
subst 2719 127 143 2723 1882
mp 2517 2689 2724
mp 272 1882 2725
intro 2726
gen 2727
mp 146 1882 2728
intro 2729
dne 2730
intro 2731
intro 2732
gen 2733
gen 2734
intro 2735
gen 2736
gen 2737
mp 1855 2480 2738
intro 2739
+ 720 1541
= 184 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 1511
all 2746
all 2747
+ 542 591
s 2749
* 2750 5
s 2751
= 695 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 127
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2748 2766
imp 2767 89
imp 2768 89
imp 1487 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 887
all 2778
imp 1810 2779
all 2780
+ 549 0
= 184 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 1511
all 2787
all 2788
+ 394 0
s 2790
* 2791 5
s 2792
= 695 2793
imp 2794 89
all 2795
imp 2796 89
* 1 2793
+ 2798 127
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2797 2804
imp 2805 89
imp 2806 89
imp 2789 2807
imp 2808 89
imp 2809 89
imp 1487 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 750
all 2819
ind 1810
imp 1055 887
spec 1199 5 1882
spec 2822 1 2823
= 2595 1823
imp 2825 89
all 2826
imp 2827 89
+ 1828 394
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 2836 89
imp 1821 2837
imp 2838 89
imp 2839 89
imp 1487 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 1930 1055
imp 2848 2849
imp 2121 119
imp 2376 2851
all 2852
spec 1770 17 1882
spec 2853 5 2854
spec 2850 1 2855
mp 1766 2856 1882
= 592 2694
imp 2858 89
all 2859
imp 2860 89
+ 2699 142
= 17 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2861 2867
imp 2868 89
imp 2869 89
imp 2692 2870
imp 2871 89
imp 2872 89
imp 1487 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
+ 17 0
add0 17
law 2883
subst 2881 2882 17 2884 1882
mp 1610 2857 2885
mp 119 2824 2886
intro 2887
gen 2888
mp 2820 2821 2889
+ 1670 549
= 184 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 1511
all 2896
all 2897
+ 549 394
s 2899
* 2900 5
s 2901
= 695 2902
imp 2903 89
all 2904
imp 2905 89
* 1 2902
+ 2907 127
= 17 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2906 2913
imp 2914 89
imp 2915 89
imp 2898 2916
imp 2917 89
imp 2918 89
imp 1487 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
s 148
* 2928 1
= 5 2929
imp 2930 89
imp 2927 2931
imp 2932 89
imp 2933 89
all 2934
s 1772
= 184 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 1511
all 2941
all 2942
s 1781
* 2944 5
s 2945
= 695 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 127
= 17 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
imp 2959 89
imp 2943 2960
imp 2961 89
imp 2962 89
imp 1487 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
s 2891
= 184 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 1511
all 2977
all 2978
s 2900
* 2980 5
s 2981
= 695 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 127
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
imp 2995 89
imp 2979 2996
imp 2997 89
imp 2998 89
imp 1487 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
+ 2056 720
= 184 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 1511
all 3013
all 3014
* 2936 5
s 3016
= 695 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 127
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 89
imp 3015 3031
imp 3032 89
imp 3033 89
imp 1487 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
+ 394 127
s 3043
* 3044 1
= 5 3045
imp 3046 89
imp 3042 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3007 3052
spec 1620 150 1882
spec 3053 1 3054
+ 127 6
s 150
+ 142 183
= 3058 1
+ 5 127
+ 51 3060
= 1 2928
= 2928 1
+ 3060 51
+ 17 142
+ 3065 51
= 3066 1
+ 51 127
+ 5 3068
+ 17 246
+ 51 25
= 3070 3071
+ 127 8
+ 5 128
= 3073 3074
all 3075
spec 34 5 1882
spec 3076 51 3077
spec 3072 127 3078
+ 127 51
+ 5 3080
+ 142 51
+ 17 3082
= 3083 25
+ 1 142
= 143 3085
spec 15 127 1882
spec 3086 51 3087
refl 3081
law 3089
subst 3084 3080 3068 3088 3090
+ 3065 1
+ 17 143
= 3092 3093
= 174 3073
all 3095
spec 23 5 1882
spec 3096 127 3097
spec 3094 51 3098
subst 3067 3081 3069 3091 3099
subst 3067 3069 3061 3079 3100
s 3060
= 1 3066
+ 3060 0
s 3104
+ 3065 0
s 3106
= 3107 208
add0 3060
law 3109
refl 3105
law 3111
subst 3108 3104 3060 3110 3112
addS 3060 0
law 3114
subst 3067 3105 3102 3113 3115
refl 3064
law 3117
subst 3103 3064 3102 3116 3118
= 2928 208
spec 3086 5 3087
refl 3057
law 3122
subst 3120 150 3060 3121 3123
subst 3063 3102 3064 3119 3124
subst 3063 3064 3061 3101 3125
subst 3062 3057 3061 3126 3123
+ 51 5
+ 127 3128
+ 51 17
+ 142 3130
= 3131 1
+ 51 150
+ 51 148
= 3134 246
refl 3133
law 3136
subst 3135 150 3060 3121 3137
+ 142 246
+ 51 143
= 3139 3140
+ 394 8
+ 5 1454
= 3142 3143
all 3144
spec 34 127 1882
spec 3145 51 3146
spec 3141 5 3147
subst 3132 3133 3061 3138 3148
= 3058 143
= 183 1
+ 5 51
= 25 42
spec 15 5 1882
spec 3153 51 3154
+ 17 51
= 1 3156
= 3156 1
+ 5 0
s 3159
s 2882
= 3161 208
add0 5
law 3163
refl 3160
law 3165
subst 3162 3159 5 3164 3166
addS 5 0
law 3168
subst 3158 3160 6 3167 3169
refl 3152
law 3171
subst 3157 3152 6 3170 3172
subst 3151 3152 3128 3155 3173
refl 3056
law 3175
subst 3150 6 3128 3174 3176
subst 3059 3129 3061 3149 3177
subst 3059 3061 3057 3127 3178
subst 2881 3056 3057 3179 1882
mp 2971 3055 3180
refl 5
law 3182
subst 839 5 2929 1882 3183
* 1 2928
* 5 3044
= 3186 1
* 1 17
* 1 142
+ 3188 3189
+ 1 3190
* 3044 5
= 1 3192
= 3192 1
+ 51 3065
* 3195 1
+ 127 394
+ 51 3197
* 3198 5
= 3199 1
* 3065 1
+ 55 3201
* 3197 5
+ 1473 3203
= 3204 1
+ 1 3201
+ 5 3203
= 3207 8
= 3203 1
+ 70 945
+ 163 910
= 3211 1
+ 3188 945
* 5 127
+ 3214 910
+ 3214 1
= 3215 3216
* 1 394
= 912 3218
spec 66 142 1882
spec 3219 1 3220
refl 3213
law 3222
subst 3217 945 3189 3221 3223
+ 1 910
= 3211 3225
* 1 127
= 268 3227
spec 66 17 1882
spec 3228 1 3229
refl 3210
law 3231
subst 3226 70 3188 3230 3232
subst 3212 3213 3190 3224 3233
* 3197 1
+ 268 912
= 3235 3236
+ 142 5
* 3238 1
+ 945 59
= 3239 3240
all 3241
spec 80 17 1882
spec 3242 142 3243
spec 3237 1 3244
subst 3209 3210 3190 3234 3245
refl 3206
law 3247
subst 3208 3201 3190 3246 3248
+ 1 3203
= 3204 3250
spec 56 1 1882
refl 3202
law 3253
subst 3251 55 1 3252 3254
subst 3205 3206 3191 3249 3255
* 3198 1
+ 55 3235
= 3257 3258
* 3128 1
+ 55 59
= 3260 3261
all 3262
spec 80 51 1882
spec 3263 3065 3264
spec 3259 1 3265
subst 3200 3202 3191 3256 3266
= 3192 64
= 3044 1
+ 3197 51
= 3270 1
+ 51 142
+ 17 3272
+ 127 246
+ 51 128
= 3274 3275
+ 142 8
+ 5 143
= 3277 3278
all 3279
spec 34 17 1882
spec 3280 51 3281
spec 3276 142 3282
+ 394 51
+ 127 3284
= 3285 128
+ 1 394
= 1454 3287
spec 15 142 1882
spec 3288 51 3289
refl 3083
law 3291
subst 3286 3082 3272 3290 3292
+ 3197 1
+ 127 1454
= 3294 3295
+ 3238 1
= 3297 3277
all 3298
spec 23 17 1882
spec 3299 142 3300
spec 3296 51 3301
subst 3271 3083 3273 3293 3302
subst 3271 3273 3195 3283 3303
s 3065
= 1 3270
+ 3197 0
s 3307
= 3308 208
add0 3065
law 3310
refl 3107
law 3312
subst 3309 3106 3065 3311 3313
addS 3065 0
law 3315
subst 3271 3107 3305 3314 3316
refl 3066
law 3318
subst 3306 3066 3305 3317 3319
= 3044 208
spec 3288 17 3289
refl 2928
law 3323
subst 3321 148 3065 3322 3324
subst 3269 3305 3066 3320 3325
subst 3269 3066 3195 3304 3326
refl 2929
law 3328
subst 3268 2928 3195 3327 3329
subst 3194 3196 3191 3267 3330
subst 3193 2929 3191 3331 3329
* 1 3195
* 5 3198
= 3334 1
* 1 3065
+ 52 3336
* 5 51
* 5 3197
+ 3338 3339
= 3340 1
+ 1 3336
+ 5 3339
= 3343 8
* 5 128
+ 3214 59
= 3345 3346
spec 74 1 1882
spec 73 17 3348
spec 3347 142 3349
refl 3342
law 3351
subst 3344 3336 3190 3350 3352
+ 1 3339
= 3340 3354
spec 53 1 1882
refl 3337
law 3357
subst 3355 52 1 3356 3358
subst 3341 3342 3191 3353 3359
* 5 246
+ 3338 59
= 3361 3362
spec 73 51 3348
spec 3363 3065 3364
subst 3335 3337 3191 3360 3365
= 3186 59
refl 3185
law 3368
subst 3367 2928 3195 3327 3369
subst 3187 3333 3191 3366 3370
subst 3187 3191 2929 3332 3371
= 912 69
imp 3373 89
all 3374
imp 3375 89
imp 2324 3376
= 2327 69
imp 3378 89
all 3379
imp 3380 89
imp 2331 3381
all 3382
spec 279 127 1882
spec 3383 1 3384
spec 3377 2928 3385
imp 3042 1276
spec 3387 1 1882
mp 2927 3388 1882
mp 1280 3386 3389
subst 1276 3185 2929 3372 3390
subst 1276 2929 5 3184 3391
intro 3392
mp 2930 1882 1882
intro 3394
intro 3395
mp 2932 1882 3396
intro 3397
dne 3398
mp 2930 3393 3399
intro 3400
mp 2927 1882 1882
intro 3402
intro 3403
mp 2932 1882 3404
intro 3405
dne 3406
mp 2927 3401 3407
intro 3408
mp 2933 3409 1882
mp 1272 1882 3410
intro 3411
gen 3412
mp 2935 3181 3413
intro 3414
dne 3415
intro 3416
gen 3417
intro 3418
gen 3419
mp 2781 2890 3420
intro 3421
gen 3422
gen 3423
mp 1814 2740 3424
intro 3425
= 184 2094
imp 3427 89
all 3428
imp 3429 89
imp 3430 1511
all 3431
all 3432
s 593
* 3434 5
s 3435
= 592 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 142
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
imp 3449 89
imp 3433 3450
imp 3451 89
imp 3452 89
imp 1487 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
= 695 3436
imp 3462 89
all 3463
imp 3464 89
+ 3441 127
= 17 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3465 3471
imp 3472 89
imp 3473 89
imp 3433 3474
imp 3475 89
imp 3476 89
imp 1487 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 119
imp 3461 3486
all 3487
all 3488
imp 1770 3489
all 3490
= 592 1474
imp 3492 89
all 3493
imp 3494 89
+ 1479 142
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3495 3501
imp 3502 89
imp 3503 89
imp 1514 3504
imp 3505 89
imp 3506 89
imp 1487 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 1538 119
imp 3515 3516
all 3517
all 3518
ind 1770
spec 1539 1 1882
mp 1538 3521 1882
subst 779 1 51 3522 1937
spec 1539 5 1882
mp 3515 3524 1882
subst 1055 51 1 3523 3525
intro 3526
intro 3527
gen 3528
gen 3529
mp 3519 3520 3530
= 17 318
imp 3532 89
imp 1930 3533
imp 3534 89
imp 3535 89
all 3536
= 184 2386
imp 3538 89
all 3539
imp 3540 89
imp 3541 1511
all 3542
all 3543
s 1541
* 3545 5
s 3546
= 695 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 127
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
imp 3560 89
imp 3544 3561
imp 3562 89
imp 3563 89
imp 1487 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
= 5 601
imp 3573 89
imp 2121 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3572 3579
spec 1620 17 1882
spec 3580 5 3581
mp 3461 3582 1882
= 17 601
imp 3584 89
imp 2121 3585
imp 3586 89
imp 3587 89
all 3588
= 592 3547
imp 3590 89
all 3591
imp 3592 89
+ 3552 142
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 3544 3602
imp 3603 89
imp 3604 89
imp 1487 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
= 184 2427
imp 3614 89
all 3615
imp 3616 89
imp 3617 1511
all 3618
all 3619
s 2094
* 3621 5
s 3622
= 695 3623
imp 3624 89
all 3625
imp 3626 89
* 1 3623
+ 3628 127
= 17 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3627 3634
imp 3635 89
imp 3636 89
imp 3620 3637
imp 3638 89
imp 3639 89
imp 1487 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
* 593 1
= 5 3649
imp 3650 89
imp 2643 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3648 3656
spec 1620 127 1882
spec 3657 5 3658
mp 3613 3659 1882
= 127 17
= 142 1
* 593 17
= 3663 1
mp 3584 1882 1882
intro 3665
intro 3666
mp 3586 1882 3667
intro 3668
dne 3669
refl 17
law 3671
subst 819 17 601 3670 3672
= 3663 3649
= 2595 2388
imp 3675 89
all 3676
imp 3677 89
+ 2393 394
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 3686 89
imp 2385 3687
imp 3688 89
imp 3689 89
imp 1487 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 2643 1055
imp 3698 3699
= 695 2429
imp 3701 89
all 3702
imp 3703 89
+ 2434 127
= 17 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3704 3710
imp 3711 89
imp 3712 89
imp 2426 3713
imp 3714 89
imp 3715 89
imp 1487 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 119
imp 2454 3725
all 3726
spec 3727 5 1882
spec 3700 1 3728
= 127 598
imp 3730 89
imp 2376 3731
mp 2376 1882 1882
intro 3733
intro 3734
mp 3732 1882 3735
intro 3736
dne 3737
mp 2376 3729 3738
mp 2121 1882 1882
intro 3740
intro 3741
mp 3586 1882 3742
intro 3743
dne 3744
mp 2121 3739 3745
refl 598
law 3747
subst 3674 5 1 3746 3748
subst 3664 601 17 3673 3749
mp 3730 1882 1882
intro 3751
intro 3752
mp 3732 1882 3753
intro 3754
dne 3755
subst 3662 598 17 3750 3756
mp 3661 1882 3757
intro 3758
gen 3759
mp 3589 3660 3760
intro 3761
dne 3762
mp 37 1882 3763
intro 3764
gen 3765
mp 3537 3583 3766
intro 3767
dne 3768
intro 3769
intro 3770
gen 3771
gen 3772
intro 3773
gen 3774
mp 3491 3531 3775
mp 1771 3426 3776
intro 3777
= 17 208
imp 3779 89
all 3780
spec 367 5 1882
mp 255 3782 1882
= 17 58
imp 3784 89
imp 1636 3785
imp 3786 89
imp 3787 89
all 3788
= 184 593
imp 3790 89
all 3791
imp 3792 89
imp 3793 1511
all 3794
all 3795
* 1346 5
s 3797
= 592 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 142
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3796 3812
imp 3813 89
imp 3814 89
imp 1487 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
spec 1620 1 1882
spec 1619 5 3824
subst 2719 17 208 1882 1882
mp 3823 3825 3826
spec 968 1 1882
= 943 1
subst 819 17 58 1882 3672
= 943 64
refl 268
law 3832
subst 3831 127 6 1882 3833
subst 3829 58 17 3830 3834
mp 269 3828 3835
intro 3836
intro 3837
mp 3784 1882 1882
intro 3839
intro 3840
mp 3786 1882 3841
intro 3842
dne 3843
mp 3784 3838 3844
intro 3845
mp 1636 1882 1882
intro 3847
intro 3848
mp 3786 1882 3849
intro 3850
dne 3851
mp 1636 3846 3852
intro 3853
mp 3787 3854 1882
mp 970 1882 3855
intro 3856
gen 3857
mp 3789 3827 3858
intro 3859
dne 3860
mp 272 1882 3861
intro 3862
gen 3863
mp 3781 3783 3864
intro 3865
dne 3866
intro 3867
intro 3868
gen 3869
gen 3870
mp 1742 3778 3871
intro 3872
imp 1576 89
all 3874
imp 3875 89
imp 1737 3876
all 3877
imp 1538 89
all 3879
imp 3880 89
ind 1737
spec 3879 51 1882
mp 1663 3883 1882
intro 3884
mp 3881 3882 3885
imp 3485 89
all 3887
imp 3888 89
spec 3887 58 1882
* 593 127
s 3891
+ 3892 1
= 3893 3436
imp 3894 89
all 3895
imp 3896 89
+ 3441 3891
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3897 3903
imp 3904 89
imp 3905 89
imp 3433 3906
imp 3907 89
imp 3908 89
imp 1487 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 1610 3917
spec 1733 5 1882
spec 3918 1 3919
mp 1636 3920 1882
mp 1731 3890 3921
intro 3922
mp 3889 1882 3923
intro 3924
gen 3925
mp 1736 1882 3926
intro 3927
dne 3928
intro 3929
gen 3930
mp 3878 3886 3931
mp 1738 3873 3932
intro 3933
* 593 142
s 3935
+ 3936 1
= 3937 3436
imp 3938 89
all 3939
imp 3940 89
+ 3441 3935
= 17 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3941 3947
imp 3948 89
imp 3949 89
imp 3433 3950
imp 3951 89
imp 3952 89
imp 1487 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
* 1541 394
s 3962
+ 3963 1
= 3964 3547
imp 3965 89
all 3966
imp 3967 89
+ 3552 3962
= 17 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 3968 3974
imp 3975 89
imp 3976 89
imp 3544 3977
imp 3978 89
imp 3979 89
imp 1487 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
= 7 411
imp 3989 89
all 3990
imp 3991 89
* 1 411
+ 3993 5
= 542 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
imp 4001 355
imp 3541 4002
all 4003
all 4004
imp 4005 89
imp 3976 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 558 355
imp 3617 4014
all 4015
all 4016
imp 4017 89
imp 3636 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
* 313 17
= 1670 722
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 719 4032
imp 4033 89
imp 4034 355
imp 713 4035
all 4036
all 4037
imp 4038 89
imp 709 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
all 4047
all 4048
spec 745 5 1882
spec 4049 1 4050
spec 743 313 4051
spec 4026 4027 4052
* 2094 542
s 4054
+ 4055 1
= 4056 3623
imp 4057 89
all 4058
imp 4059 89
+ 3628 4054
= 17 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4060 4066
imp 4067 89
imp 4068 89
imp 3620 4069
imp 4070 89
imp 4071 89
imp 1487 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
s 2056
= 184 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 1511
all 4086
all 4087
* 2386 549
s 4089
+ 4090 1
s 2386
* 4092 5
s 4093
= 4091 4094
imp 4095 89
all 4096
imp 4097 89
* 1 4094
+ 4099 4089
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4098 4105
imp 4106 89
imp 4107 89
imp 4088 4108
imp 4109 89
imp 4110 89
imp 1487 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
= 127 1480
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 1478 4124
imp 4125 89
= 394 348
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 337 4131
imp 4132 89
= 394 1503
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 1501 4138
imp 4139 89
imp 4133 4140
imp 3617 4141
all 4142
all 4143
= 127 4061
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4060 4149
imp 4150 89
imp 4151 89
imp 4144 4152
imp 4153 89
imp 4154 89
imp 4126 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
spec 4117 5 1882
spec 4158 1 1882
= 246 1541
imp 4163 89
all 4164
imp 4165 89
= 246 2094
imp 4167 89
all 4168
imp 4169 89
= 7 1313
imp 4171 89
all 4172
imp 4173 89
+ 1318 5
= 394 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
* 51 17
s 4183
= 7 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 5
= 127 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 4182 4197
imp 4170 4198
spec 4004 0 1882
spec 4199 51 4200
spec 250 394 1882
mp 4166 4201 4202
mp 1417 4203 1882
mp 1487 1882 4204
= 5 549
imp 4206 89
* 1495 394
s 4208
= 1494 4209
imp 4210 89
all 4211
imp 4212 89
* 1 4209
+ 4214 1492
= 542 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4213 4220
imp 4221 89
+ 1495 1
= 4223 2386
imp 4224 89
all 4225
imp 4226 89
+ 1346 1
= 4228 2427
imp 4229 89
all 4230
imp 4231 89
* 1346 142
s 4233
= 7 4234
imp 4235 89
all 4236
imp 4237 89
* 1 4234
+ 4239 5
= 394 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4238 4245
imp 4246 89
imp 1447 4247
imp 4232 4248
imp 729 4001
imp 4085 4250
all 4251
spec 4252 6 1882
spec 4249 58 4253
= 695 5
imp 4255 89
all 4256
imp 4257 89
= 4228 6
imp 4259 89
all 4260
imp 4261 89
imp 4258 4262
spec 190 6 1882
spec 4263 549 4264
mp 1818 4265 1882
mp 4227 4254 4266
= 695 1670
imp 4268 89
all 4269
imp 4270 89
= 7 1419
imp 4272 89
all 4273
imp 4274 89
+ 1424 5
= 549 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
+ 2694 1
= 4284 1434
imp 4285 89
all 4286
imp 4287 89
+ 1439 2693
= 549 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4288 4294
imp 4295 89
imp 4283 4296
imp 4271 4297
* 1495 549
s 4299
= 1494 4300
imp 4301 89
all 4302
imp 4303 89
* 1 4300
+ 4305 1492
= 720 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 4304 4311
imp 4312 89
imp 729 4313
imp 2382 4314
all 4315
spec 4316 5 1882
spec 4298 1 4317
mp 1818 4318 1882
all 4252
s 2148
= 184 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 1680
all 4326
all 4327
= 695 2427
imp 4329 89
all 4330
imp 4331 89
imp 654 4283
imp 4332 4333
imp 4328 4334
s 2198
= 184 4336
imp 4337 89
all 4338
imp 4339 89
* 183 1670
s 4341
= 7 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 5
= 2056 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 729
imp 4340 4356
all 4357
all 4358
imp 4001 729
imp 4085 4360
imp 4359 4361
all 4362
* 183 2056
s 4364
= 7 4365
imp 4366 89
all 4367
imp 4368 89
* 1 4365
+ 4370 5
= 2148 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4369 4376
imp 4377 89
imp 4378 1679
imp 541 4379
all 4380
all 4381
imp 558 1679
imp 1687 4383
imp 4382 4384
all 4385
all 4386
* 183 2148
s 4388
= 7 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 5
= 2198 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
= 2056 551
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 548 4407
imp 4408 89
imp 4402 4409
imp 541 4410
all 4411
all 4412
= 720 673
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 671 4418
imp 4419 89
imp 4420 4355
imp 1687 4421
imp 4413 4422
all 4423
all 4424
all 4425
* 183 2198
s 4427
= 7 4428
imp 4429 89
all 4430
imp 4431 89
v n13
* 1 4428
+ 4434 5
= 4433 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4432 4440
imp 4441 89
imp 4442 558
imp 541 4443
all 4444
all 4445
imp 1694 4378
imp 1687 4447
imp 4446 4448
all 4449
all 4450
all 4451
all 4452
v n14
= 4454 1672
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 1669 4459
imp 4460 89
imp 4461 558
imp 541 4462
all 4463
all 4464
= 2198 551
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 548 4470
imp 4471 89
imp 1694 4472
imp 1687 4473
imp 4465 4474
all 4475
all 4476
all 4477
all 4478
all 4479
spec 1703 394 1882
spec 4480 142 4481
spec 4453 127 4482
spec 4426 17 4483
spec 4387 2094 4484
spec 4363 5 4485
spec 4335 1 4486
mp 4320 4487 1882
mp 3541 4488 1882
mp 355 4489 1882
mp 4001 4319 4490
mp 4222 4267 4491
intro 4492
= 25 720
imp 4494 89
all 4495
imp 4496 89
imp 1056 4258
imp 136 4498
spec 225 5 1882
spec 4499 549 4500
= 695 6
imp 4502 89
all 4503
imp 4504 89
imp 4505 136
spec 282 5 1882
spec 4506 549 4507
mp 3541 4508 1882
mp 4497 4501 4509
mp 4207 4510 1882
mp 1818 4493 4511
mp 1510 1882 4512
intro 4513
* 6 17
s 4515
+ 4516 1
s 6
* 4518 142
s 4519
= 4517 4520
imp 4521 89
all 4522
imp 4523 89
* 1 4520
+ 4525 4515
= 394 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4524 4531
imp 4532 89
subst 839 5 549 1882 3183
+ 2429 1
s 2427
* 4536 142
s 4537
= 4535 4538
imp 4539 89
all 4540
imp 4541 89
* 1 4538
+ 4543 2428
= 394 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
* 2386 127
s 4552
= 7 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 5
= 142 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
+ 2094 1
= 4567 4553
imp 4568 89
all 4569
imp 4570 89
+ 4558 549
= 142 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
+ 2386 1
* 2427 142
s 4581
= 4580 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 720
= 394 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
= 7 4582
imp 4596 89
all 4597
imp 4598 89
+ 4587 5
= 394 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4599 4605
imp 4606 89
= 549 1
imp 4607 4608
imp 4595 4609
* 4081 394
s 4611
= 184 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 17
= 542 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
= 7 4612
imp 4626 89
all 4627
imp 4628 89
+ 4617 5
= 542 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4629 4635
imp 4636 89
imp 4637 119
imp 4625 4638
all 4639
imp 4283 119
imp 1432 4641
all 4642
all 4643
= 720 492
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 490 4649
imp 4650 89
= 720 647
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 646 4656
imp 4657 89
imp 4658 119
imp 4651 4659
all 4660
all 4661
all 4662
spec 660 127 1882
spec 4663 17 4664
spec 4644 549 4665
spec 4640 542 4666
spec 4610 1 4667
* 2386 394
s 4669
= 4567 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 549
= 542 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
= 4580 2386
imp 4684 89
all 4685
imp 4686 89
+ 2427 1
= 4688 2427
imp 4689 89
all 4690
imp 4691 89
* 2427 542
s 4693
= 7 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 5
= 549 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
imp 4707 4607
imp 4692 4708
spec 4252 549 1882
spec 4709 542 4710
spec 107 2094 1882
mp 4687 4711 4712
mp 4683 4713 1882
mp 4579 4668 4714
= 184 455
imp 4716 89
all 4717
imp 4718 89
* 1 455
+ 4720 17
= 394 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4719 4726
imp 4727 89
subst 4728 5 549 1882 1882
mp 4566 4715 4729
subst 4551 542 1 4730 1882
subst 4533 549 5 4534 4731
mp 1510 1882 4732
intro 4733
mp 4207 4514 4734
intro 4735
dne 4736
intro 4737
intro 4738
gen 4739
gen 4740
mp 3544 1882 4741
mp 3976 4742 1882
intro 4743
mp 3979 4205 4744
intro 4745
mp 3982 4162 4746
intro 4747
mp 4160 4161 4748
intro 4749
intro 4750
mp 4005 1882 1882
intro 4752
intro 4753
mp 4007 1882 4754
intro 4755
dne 4756
mp 4005 4751 4757
intro 4758
mp 3976 1882 1882
intro 4760
intro 4761
mp 4007 1882 4762
intro 4763
dne 4764
mp 3976 4759 4765
intro 4766
mp 4008 4767 1882
mp 4119 1882 4768
intro 4769
gen 4770
mp 4010 1882 4771
intro 4772
dne 4773
mp 4080 1882 4774
intro 4775
gen 4776
mp 4013 4053 4777
intro 4778
dne 4779
intro 4780
mp 709 1882 1882
intro 4782
intro 4783
mp 1626 1882 4784
intro 4785
dne 4786
mp 709 4781 4787
intro 4788
mp 1624 1882 1882
intro 4790
intro 4791
mp 1626 1882 4792
intro 4793
dne 4794
mp 1624 4789 4795
intro 4796
mp 1627 1882 1882
intro 4798
intro 4799
mp 1629 1882 4800
intro 4801
dne 4802
mp 1627 4797 4803
intro 4804
mp 1487 1882 1882
intro 4806
intro 4807
mp 1629 1882 4808
intro 4809
dne 4810
mp 1487 4805 4811
intro 4812
mp 1630 4813 1882
mp 3988 1882 4814
intro 4815
gen 4816
mp 1632 1882 4817
intro 4818
dne 4819
mp 3961 1882 4820
intro 4821
gen 4822
mp 1635 1882 4823
intro 4824
dne 4825
intro 4826
gen 4827
gen 4828
mp 1734 3934 4829
intro 4830
= 7 1332
imp 4832 89
all 4833
imp 4834 89
+ 1337 5
= 720 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 89
all 4844
imp 1679 89
all 4846
imp 4847 89
= 2056 348
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 337 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
all 4858
spec 365 542 1882
spec 4859 394 4860
spec 4848 5 4861
* 591 720
s 4863
= 7 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 5
= 1670 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
= 184 414
imp 4878 89
all 4879
imp 4880 89
* 1 414
+ 4882 17
= 542 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4881 4888
imp 4889 89
= 7 414
imp 4891 89
all 4892
imp 4893 89
+ 4882 5
= 542 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4894 4900
imp 4901 89
* 591 542
s 4903
= 184 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 17
= 549 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
= 7 4904
imp 4918 89
all 4919
imp 4920 89
+ 4909 5
= 549 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 119
imp 4917 4930
* 593 549
s 4932
= 184 4933
imp 4934 89
all 4935
imp 4936 89
* 1 4933
+ 4938 17
= 720 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4937 4944
imp 4945 89
= 7 4933
imp 4947 89
all 4948
imp 4949 89
+ 4938 5
= 720 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 119
imp 4946 4959
all 4960
= 7 1977
imp 4962 89
all 4963
imp 4964 89
+ 1982 5
= 1670 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4965 4971
imp 4972 89
imp 4973 119
imp 1990 4974
all 4975
all 4976
= 2056 492
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 490 4982
imp 4983 89
= 2056 647
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 646 4989
imp 4990 89
imp 4991 119
imp 4984 4992
all 4993
all 4994
all 4995
spec 660 394 1882
spec 4996 142 4997
spec 4977 17 4998
spec 4961 1 4999
spec 4931 5 5000
= 695 142
imp 5002 89
all 5003
imp 5004 89
= 592 394
imp 5006 89
all 5007
imp 5008 89
imp 4877 4929
imp 5009 5010
imp 713 4356
all 5012
spec 5013 17 1882
spec 5011 1 5014
mp 5005 5015 1882
mp 4843 5016 1882
mp 4902 5001 5017
mp 4890 5018 1882
subst 4877 1 5 5019 1882
mp 1345 1882 5020
intro 5021
gen 5022
mp 4845 4862 5023
intro 5024
dne 5025
intro 5026
intro 5027
intro 5028
gen 5029
gen 5030
gen 5031
gen 5032
gen 5033
gen 5034
gen 5035
mp 1704 4831 5036
intro 5037
= 51 1480
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 1478 5043
imp 5044 89
= 51 348
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 337 5050
imp 5051 89
= 51 1503
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 1501 5057
imp 5058 89
imp 5052 5059
imp 1491 5060
all 5061
all 5062
imp 5045 89
imp 5063 5064
imp 5065 89
imp 5066 89
imp 5045 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
spec 1661 51 1882
* 51 51
s 5074
= 773 5075
imp 5076 89
all 5077
imp 5078 89
* 1 5075
+ 5080 51
= 51 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5079 5086
imp 5087 89
* 183 51
s 5089
= 7 5090
imp 5091 89
all 5092
imp 5093 89
* 1 5090
+ 5095 5
= 51 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5094 5101
imp 5102 89
* 1495 51
s 5104
= 1494 5105
imp 5106 89
all 5107
imp 5108 89
* 1 5105
+ 5110 1492
= 51 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5109 5116
imp 5117 89
imp 5103 5118
imp 1491 5119
all 5120
all 5121
imp 5088 89
imp 5122 5123
imp 5124 89
imp 5125 89
imp 5088 5126
imp 5127 89
spec 5070 51 1882
+ 772 0
= 5130 5075
spec 5077 0 1882
= 5130 1
+ 51 51
= 1 5075
= 5075 1
= 1 5134
= 5134 1
+ 51 0
s 5139
= 5140 208
add0 51
law 5142
refl 5140
law 5144
subst 5141 5139 51 5143 5145
addS 51 0
law 5147
subst 5138 5140 772 5146 5148
refl 5134
law 5150
subst 5137 5134 772 5149 5151
= 5075 208
spec 56 51 1882
refl 5075
law 5155
subst 5153 5074 51 5154 5156
subst 5136 772 5134 5152 5157
subst 5135 5075 5134 5158 5156
+ 5134 0
add0 5134
law 5161
+ 1 0
= 5130 5163
refl 5130
law 5165
subst 5164 772 5134 5152 5166
subst 5133 5160 5134 5162 5167
subst 5133 5134 5075 5159 5168
mp 5131 5132 5169
intro 5170
mp 5079 1882 5171
* 0 5075
+ 5173 51
= 51 5174
spec 5083 0 1882
= 1 5174
= 5174 1
+ 0 51
spec 3 51 1882
+ 1 51
= 5174 5181
= 5173 1
* 0 5134
spec 49 5134 1882
= 5173 48
refl 5173
law 5187
subst 5186 5075 5134 5158 5188
subst 5183 5184 0 5185 5189
refl 5174
law 5191
subst 5182 5173 0 5190 5192
subst 5178 5179 51 5180 5193
subst 5177 5174 51 5194 5192
mp 5175 5176 5195
intro 5196
mp 5085 5172 5197
intro 5198
mp 5088 1882 5199
= 184 17
imp 5201 89
all 5202
imp 5203 89
spec 196 5 1882
= 695 0
imp 5206 89
all 5207
imp 5208 89
imp 112 4258
imp 5209 5210
= 592 17
imp 5212 89
all 5213
imp 5214 89
= 592 5
imp 5216 89
all 5217
imp 5218 89
imp 123 5219
imp 5215 5220
all 5221
spec 140 6 1882
spec 5222 0 5223
spec 5211 5 5224
mp 1491 5225 1882
mp 1895 5226 1902
mp 5204 5205 5227
intro 5228
dne 5229
intro 5230
intro 5231
gen 5232
gen 5233
mp 5122 1882 5234
mp 5088 5235 5199
intro 5236
mp 5125 5200 5237
intro 5238
mp 5128 5129 5239
intro 5240
mp 5072 5073 5241
intro 5242
mp 1663 5038 5243
intro 5244
= 128 127
imp 5246 89
all 5247
imp 5248 89
= 143 142
imp 5250 89
all 5251
imp 5252 89
= 7 1958
imp 5254 89
all 5255
imp 5256 89
+ 1963 5
= 542 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 298
imp 5253 5266
= 25 394
imp 5268 89
all 5269
imp 5270 89
imp 558 446
imp 5271 5272
all 5273
* 1495 542
s 5275
= 7 5276
imp 5277 89
all 5278
imp 5279 89
* 1 5276
+ 5281 5
= 549 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5280 5287
imp 5288 89
imp 5289 446
imp 541 5290
all 5291
imp 5274 5292
all 5293
= 2 142
imp 5295 89
all 5296
imp 5297 89
= 7 1943
imp 5299 89
all 5300
imp 5301 89
+ 1948 5
= 542 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5302 5308
imp 5309 89
imp 5310 298
imp 5298 5311
all 5312
ind 5274
= 184 2017
imp 5315 89
all 5316
imp 5317 89
+ 2022 17
= 549 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5318 5324
imp 5325 89
= 7 2017
imp 5327 89
all 5328
imp 5329 89
+ 2022 5
= 549 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
imp 5338 119
imp 5326 5339
= 184 2128
imp 5341 89
all 5342
imp 5343 89
+ 2133 17
= 720 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
= 7 2128
imp 5353 89
all 5354
imp 5355 89
+ 2133 5
= 720 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 119
imp 5352 5365
all 5366
spec 4977 0 4998
spec 5367 1 5368
spec 5340 51 5369
mp 5310 5370 1882
mp 1956 5371 1882
subst 779 1 51 5372 1937
spec 97 5 1882
subst 446 51 1 5373 5374
intro 5375
intro 5376
gen 5377
mp 5313 5314 5378
= 70 142
imp 5380 89
all 5381
imp 5382 89
= 318 142
imp 5384 89
all 5385
imp 5386 89
= 318 17
imp 5388 89
all 5389
imp 5390 89
imp 1369 1134
all 5392
imp 5393 89
imp 298 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
= 601 127
imp 5400 89
all 5401
imp 5402 89
= 70 127
imp 5404 89
all 5405
imp 5406 89
= 3649 5
imp 5408 89
all 5409
imp 5410 89
imp 887 1280
imp 5411 5412
all 5413
imp 5414 89
imp 5407 5415
imp 5416 89
imp 5417 89
imp 5403 5418
imp 5419 89
imp 5420 5392
= 3649 17
imp 5422 89
all 5423
imp 5424 89
* 1541 1
= 5426 5
imp 5427 89
all 5428
imp 5429 89
imp 5430 1281
all 5431
imp 5432 89
imp 272 5433
imp 5434 89
imp 5435 89
imp 5425 5436
imp 5437 89
imp 5411 1290
imp 5438 5439
all 5440
= 5426 17
imp 5442 89
all 5443
imp 5444 89
* 2094 1
= 5446 5
imp 5447 89
all 5448
imp 5449 89
imp 5450 1281
all 5451
imp 5452 89
imp 272 5453
imp 5454 89
imp 5455 89
imp 5445 5456
imp 5457 89
imp 5430 1290
imp 5458 5459
all 5460
all 5461
spec 1295 183 1882
spec 5462 1 5463
spec 5441 5 5464
spec 5421 127 5465
= 184 1348
imp 5467 89
all 5468
imp 5469 89
+ 1353 17
= 720 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
= 592 549
imp 5479 89
all 5480
imp 5481 89
= 184 4864
imp 5483 89
all 5484
imp 5485 89
+ 4869 17
= 1670 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
* 1549 720
s 5495
= 7 5496
imp 5497 89
all 5498
imp 5499 89
* 1 5496
+ 5501 5
= 1670 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5500 5507
imp 5508 89
all 5439
imp 5510 89
imp 750 5511
imp 5512 89
imp 5513 89
imp 1369 5514
imp 5515 89
imp 5509 5516
imp 5494 5517
imp 5482 5518
= 2595 720
imp 5520 89
all 5521
imp 5522 89
* 593 1670
s 5524
= 184 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 17
= 2056 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
* 3434 1670
s 5539
= 7 5540
imp 5541 89
all 5542
imp 5543 89
* 1 5540
+ 5545 5
= 2056 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5544 5551
imp 5552 89
all 5459
imp 5554 89
imp 750 5555
imp 5556 89
imp 5557 89
imp 5411 5558
imp 5559 89
imp 5553 5560
imp 5538 5561
imp 5523 5562
all 5563
imp 4271 2174
all 5565
all 5566
spec 5567 17 1882
spec 5564 1 5568
spec 5519 5 5569
mp 1330 5570 1882
mp 4843 5571 1882
mp 5478 5572 1882
mp 5399 5466 5573
= 246 313
imp 5575 89
all 5576
imp 5577 89
= 8 549
imp 5579 89
all 5580
imp 5581 89
imp 5582 398
imp 259 5583
spec 5584 183 1882
spec 250 17 1882
mp 5578 5585 5586
mp 1330 5587 1882
mp 5387 5574 5588
= 128 542
imp 5590 89
all 5591
imp 5592 89
= 143 549
imp 5594 89
all 5595
imp 5596 89
imp 4877 398
imp 5597 5598
spec 5599 1 1882
= 128 313
imp 5601 89
all 5602
imp 5603 89
= 143 591
imp 5605 89
all 5606
imp 5607 89
imp 5219 665
imp 5608 5609
imp 123 2419
imp 1458 5611
all 5612
spec 140 17 1882
spec 5613 183 5614
spec 5610 394 5615
spec 117 17 1882
mp 5604 5616 5617
mp 1330 5618 1882
mp 5593 5600 5619
mp 4843 5620 1882
mp 527 5589 5621
mp 5383 1882 5622
intro 5623
gen 5624
mp 4845 4862 5625
intro 5626
dne 5627
intro 5628
intro 5629
gen 5630
intro 5631
gen 5632
mp 5294 5379 5633
spec 5274 17 5634
spec 5267 5 5635
spec 107 17 1882
mp 5249 5636 5637
mp 499 5638 1882
intro 5639
intro 5640
intro 5641
intro 5642
gen 5643
gen 5644
gen 5645
gen 5646
gen 5647
mp 1651 5245 5648
intro 5649
imp 1576 259
all 5651
imp 1638 5652
all 5653
imp 1538 259
all 5655
ind 1638
spec 250 0 1882
subst 259 51 1 3523 5658
intro 5659
gen 5660
mp 5656 5657 5661
= 5 318
imp 5663 89
imp 1930 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 3485 5669
spec 1620 5 1882
spec 5670 1 5671
mp 1576 5672 1882
subst 839 5 1611 1882 3183
= 246 591
imp 5675 89
all 5676
imp 5677 89
= 246 598
imp 5679 89
all 5680
imp 5681 89
imp 259 5682
imp 5678 5683
spec 266 183 1882
spec 5684 1 5685
mp 5578 5686 5586
spec 1931 1 1882
mp 1610 5688 1882
mp 259 5687 5689
subst 259 1611 5 5674 5690
intro 5691
mp 1612 1882 1882
intro 5693
intro 5694
mp 1614 1882 5695
intro 5696
dne 5697
mp 1612 5692 5698
intro 5699
mp 1610 1882 1882
intro 5701
intro 5702
mp 1614 1882 5703
intro 5704
dne 5705
mp 1610 5700 5706
intro 5707
mp 1615 5708 1882
mp 255 1882 5709
intro 5710
gen 5711
mp 1617 5673 5712
intro 5713
dne 5714
intro 5715
gen 5716
intro 5717
gen 5718
mp 5654 5662 5719
mp 1639 5650 5720
intro 5721
imp 3537 89
= 127 601
imp 5724 89
imp 2121 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
s 3663
= 7 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 5
= 127 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
imp 5744 89
all 5745
imp 4133 89
all 5747
imp 5748 89
all 5749
spec 365 5 1882
spec 5750 1 5751
spec 363 127 5752
= 142 3649
imp 5754 89
imp 2643 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
spec 5758 1 1882
= 142 1480
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 1478 5766
imp 5767 89
= 542 348
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 337 5773
imp 5774 89
= 542 1503
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 1501 5780
imp 5781 89
imp 5775 5782
imp 1818 5783
all 5784
all 5785
= 184 1823
imp 5787 89
all 5788
imp 5789 89
+ 1828 17
= 142 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
imp 5798 89
imp 5786 5799
imp 5800 89
imp 5801 89
imp 5768 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
spec 2119 17 1882
= 773 4184
imp 5809 89
all 5810
imp 5811 89
+ 4189 51
= 127 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5812 5818
imp 5819 89
* 1495 142
s 5821
= 1494 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 1492
= 394 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
imp 1694 5835
imp 1580 5836
all 5837
all 5838
imp 5839 5745
imp 5840 89
imp 5841 89
imp 5820 5842
imp 5843 89
spec 5805 5 1882
mp 5820 1882 1882
= 695 2386
imp 5847 89
all 5848
imp 5849 89
* 1346 394
s 5851
= 4284 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 2693
= 542 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
imp 4902 5865
imp 5850 5866
= 1494 5276
imp 5868 89
all 5869
imp 5870 89
+ 5281 1492
= 549 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5871 5877
imp 5878 89
imp 558 5879
imp 3617 5880
all 5881
spec 5882 5 1882
spec 5867 1 5883
+ 549 1
= 5885 2094
imp 5886 89
all 5887
imp 5888 89
+ 720 1
= 5890 5
imp 5891 89
all 5892
imp 5893 89
imp 5894 4258
imp 2049 5895
spec 5222 542 5223
spec 5896 1541 5897
mp 1580 5898 1882
spec 117 542 1882
mp 5889 5899 5900
mp 3430 5884 5901
mp 1694 5902 1882
intro 5903
intro 5904
gen 5905
gen 5906
mp 5839 1882 5907
mp 5744 5908 1882
intro 5909
mp 5841 5846 5910
intro 5911
mp 5844 5845 5912
intro 5913
mp 5807 5808 5914
intro 5915
mp 2121 1882 5916
+ 1585 1
* 3434 17
s 5919
= 5918 5920
imp 5921 89
all 5922
imp 5923 89
* 1 5920
+ 5925 1584
= 127 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
= 592 5920
imp 5934 89
all 5935
imp 5936 89
+ 5925 142
= 127 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
* 3545 127
s 5946
= 2595 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 394
= 142 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
= 7 5947
imp 5961 89
all 5962
imp 5963 89
+ 5952 5
= 142 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5964 5970
imp 5971 89
imp 5972 3662
imp 5960 5973
* 3621 142
s 5975
= 184 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 17
= 394 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
= 7 5976
imp 5990 89
all 5991
imp 5992 89
+ 5981 5
= 394 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5993 5999
imp 6000 89
imp 6001 119
imp 5989 6002
all 6003
imp 4902 119
imp 4890 6005
all 6006
all 6007
= 549 492
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 490 6013
imp 6014 89
= 549 647
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 646 6020
imp 6021 89
imp 6022 119
imp 6015 6023
all 6024
all 6025
all 6026
spec 660 17 1882
spec 6027 5 6028
spec 6008 591 6029
spec 6004 127 6030
spec 5974 601 6031
mp 5945 6032 1882
= 2595 593
imp 6034 89
all 6035
imp 6036 89
+ 1541 1
= 6038 1541
imp 6039 89
all 6040
imp 6041 89
* 1541 127
s 6043
= 7 6044
imp 6045 89
all 6046
imp 6047 89
* 1 6044
+ 6049 5
= 142 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6048 6055
imp 6056 89
+ 1823 1
= 6058 5947
imp 6059 89
all 6060
imp 6061 89
+ 5952 1822
= 142 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
imp 6057 6070
imp 6042 6071
imp 3430 5836
all 6073
spec 6074 142 1882
spec 6072 1 6075
spec 107 591 1882
mp 6037 6076 6077
mp 5744 6078 1882
mp 5933 6033 6079
mp 5724 5917 6080
intro 6081
mp 5727 5761 6082
intro 6083
mp 5760 1882 6084
intro 6085
gen 6086
mp 5746 5753 6087
intro 6088
dne 6089
intro 6090
mp 1564 1882 1882
intro 6092
intro 6093
mp 1566 1882 6094
intro 6095
dne 6096
mp 1564 6091 6097
intro 6098
mp 1548 1882 1882
intro 6100
intro 6101
mp 1566 1882 6102
intro 6103
dne 6104
mp 1548 6099 6105
intro 6106
mp 1567 1882 1882
intro 6108
intro 6109
mp 1569 1882 6110
intro 6111
dne 6112
mp 1567 6107 6113
intro 6114
mp 1569 1882 4808
intro 6116
dne 6117
mp 1487 6115 6118
intro 6119
mp 1570 6120 1882
mp 5730 1882 6121
intro 6122
gen 6123
mp 1572 1882 6124
intro 6125
dne 6126
mp 5723 1882 6127
intro 6128
gen 6129
mp 1575 1882 6130
intro 6131
dne 6132
intro 6133
gen 6134
gen 6135
mp 1621 5722 6136
intro 6137
= 5 51
= 17 51
= 592 4184
imp 6141 89
all 6142
imp 6143 89
+ 4189 142
= 127 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6144 6150
imp 6151 89
= 127 1
imp 4197 6153
imp 6152 6154
= 184 1404
imp 6156 89
all 6157
imp 6158 89
+ 1409 17
= 142 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6159 6165
imp 6166 89
= 7 1404
imp 6168 89
all 6169
imp 6170 89
+ 1409 5
= 142 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
imp 6179 119
imp 6167 6180
all 6181
= 542 492
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 490 6187
imp 6188 89
= 542 647
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 646 6194
imp 6195 89
imp 6196 119
imp 6189 6197
all 6198
all 6199
all 6200
spec 660 5 1882
spec 6201 1 6202
spec 658 0 6203
spec 6182 17 6204
spec 6155 51 6205
mp 1526 6206 1882
mp 1487 6207 1882
intro 6208
mp 1526 1882 1882
intro 6210
intro 6211
mp 1528 1882 6212
intro 6213
dne 6214
mp 1526 6209 6215
intro 6216
mp 1514 1882 1882
intro 6218
intro 6219
mp 1528 1882 6220
intro 6221
dne 6222
mp 1514 6217 6223
intro 6224
mp 1529 1882 1882
intro 6226
intro 6227
mp 1531 1882 6228
intro 6229
dne 6230
mp 1529 6225 6231
intro 6232
mp 1531 1882 4808
intro 6234
dne 6235
mp 1487 6233 6236
intro 6237
mp 1532 6238 1882
mp 6140 1882 6239
intro 6240
gen 6241
mp 1534 1882 6242
intro 6243
dne 6244
mp 6139 1882 6245
intro 6246
gen 6247
mp 1537 1882 6248
intro 6249
dne 6250
intro 6251
gen 6252
mp 1540 6138 6253
intro 6254
= 25 17
imp 6256 89
all 6257
imp 6258 89
+ 542 1
= 6260 127
imp 6261 89
all 6262
imp 6263 89
imp 2335 6264
imp 654 6265
imp 5249 6266
= 25 142
imp 6268 89
all 6269
imp 6270 89
* 549 1
= 6272 5
imp 6273 89
all 6274
imp 6275 89
= 5885 17
imp 6277 89
all 6278
imp 6279 89
imp 6276 6280
imp 4001 6281
imp 6271 6282
all 6283
= 7 4209
imp 6285 89
all 6286
imp 6287 89
+ 4214 5
= 542 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
= 5885 183
imp 6297 89
all 6298
imp 6299 89
imp 6276 6300
imp 6296 6301
imp 1098 6302
all 6303
imp 6284 6304
all 6305
= 2 127
imp 6307 89
all 6308
imp 6309 89
= 6260 0
imp 6311 89
all 6312
imp 6313 89
imp 2335 6314
imp 4182 6315
imp 6310 6316
all 6317
ind 6284
= 2327 51
imp 6320 89
all 6321
imp 6322 89
= 773 542
imp 6324 89
all 6325
imp 6326 89
= 59 549
imp 6328 89
all 6329
imp 6330 89
= 1 542
imp 778 6332
imp 6331 6333
all 6334
imp 6335 89
imp 6327 6336
imp 6337 89
spec 787 394 1882
mp 6338 6339 1882
= 184 1943
imp 6341 89
all 6342
imp 6343 89
+ 1948 17
= 542 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6344 6350
imp 6351 89
imp 5310 119
imp 6352 6353
all 5340
imp 4843 119
imp 1345 6356
all 6357
all 6358
= 1670 647
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 646 6364
imp 6365 89
imp 6366 119
imp 2197 6367
all 6368
all 6369
all 6370
spec 660 142 1882
spec 6371 127 6372
spec 6359 0 6373
spec 6355 1 6374
spec 6354 51 6375
mp 4182 6376 1882
mp 1326 6377 1882
subst 6276 1 51 6378 1882
mp 6323 6340 6379
intro 6380
dne 6381
intro 6382
intro 6383
intro 6384
gen 6385
mp 6318 6319 6386
imp 4283 89
all 6388
imp 729 89
all 6390
imp 6391 89
= 1670 348
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 337 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
all 6402
spec 365 394 1882
spec 6403 142 6404
spec 6392 5 6405
= 5890 313
imp 6407 89
all 6408
imp 6409 89
* 720 1
= 6411 313
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
= 5890 127
imp 6417 89
all 6418
imp 6419 89
+ 1670 1
= 6421 142
imp 6422 89
all 6423
imp 6424 89
= 6421 5
imp 6426 89
all 6427
imp 6428 89
imp 665 6429
imp 6425 6430
+ 2056 1
= 6432 17
imp 6433 89
all 6434
imp 6435 89
= 6432 5
imp 6437 89
all 6438
imp 6439 89
imp 123 6440
imp 6436 6441
all 6442
spec 140 549 1882
spec 6443 17 6444
spec 6431 183 6445
= 6411 5
imp 6447 89
all 6448
imp 6449 89
= 128 394
imp 6451 89
all 6452
imp 6453 89
= 143 542
imp 6455 89
all 6456
imp 6457 89
* 591 549
s 6459
= 7 6460
imp 6461 89
all 6462
imp 6463 89
* 1 6460
+ 6465 5
= 720 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
* 1670 1
= 6474 5
imp 6475 89
all 6476
imp 6477 89
imp 6478 6425
imp 6473 6479
imp 6458 6480
spec 6481 1 1882
spec 5610 142 5615
mp 5604 6483 5617
mp 1038 6484 1882
mp 6454 6482 6485
mp 4283 6486 1882
= 6411 2693
imp 6488 89
all 6489
imp 6490 89
imp 6416 6450
imp 6491 6492
imp 6492 6491
imp 6494 89
imp 6493 6495
= 773 720
imp 6497 89
all 6498
imp 6499 89
= 59 1670
imp 6501 89
all 6502
imp 6503 89
= 1 720
imp 778 6505
imp 6504 6506
all 6507
imp 6508 89
imp 6500 6509
imp 6510 89
= 773 1670
imp 6512 89
all 6513
imp 6514 89
= 59 2056
imp 6516 89
all 6517
imp 6518 89
= 1 1670
imp 778 6520
imp 6519 6521
all 6522
imp 6523 89
imp 6515 6524
imp 6525 89
= 6474 598
imp 6527 89
all 6528
imp 6529 89
= 6474 591
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6535 6478
imp 6530 6536
imp 6536 6530
imp 6538 89
imp 6537 6539
imp 6540 89
imp 6526 6541
= 773 2056
imp 6543 89
all 6544
imp 6545 89
= 59 2148
imp 6547 89
all 6548
imp 6549 89
= 1 2056
imp 778 6551
imp 6550 6552
all 6553
imp 6554 89
imp 6546 6555
imp 6556 89
* 2056 1
= 6558 69
imp 6559 89
all 6560
imp 6561 89
= 6558 17
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
= 6558 5
imp 6568 89
all 6569
imp 6570 89
imp 6567 6571
imp 6562 6572
imp 6572 6562
imp 6574 89
imp 6573 6575
imp 6576 89
imp 6557 6577
all 6578
spec 1267 549 1882
spec 6579 183 6580
spec 6542 1 6581
mp 6511 6582 1882
mp 6493 1882 1882
intro 6584
intro 6585
mp 6496 6583 6586
intro 6587
dne 6588
= 70 2693
imp 6590 89
all 6591
imp 6592 89
= 6411 17
imp 6594 89
all 6595
imp 6596 89
= 6474 127
imp 6598 89
all 6599
imp 6600 89
imp 887 6478
imp 6601 6602
imp 750 6571
imp 6566 6604
all 6605
spec 1137 549 1882
spec 6606 5 6607
spec 6603 1611 6608
mp 6597 6609 1882
= 59 2693
imp 6611 89
all 6612
imp 6613 89
= 318 2693
imp 6615 89
all 6616
imp 6617 89
spec 5421 1611 5465
= 184 1434
imp 6620 89
all 6621
imp 6622 89
+ 1439 17
= 549 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6623 6629
imp 6630 89
= 592 542
imp 6632 89
all 6633
imp 6634 89
= 184 6460
imp 6636 89
all 6637
imp 6638 89
+ 6465 17
= 720 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6639 6645
imp 6646 89
* 1549 549
s 6648
= 7 6649
imp 6650 89
all 6651
imp 6652 89
* 1 6649
+ 6654 5
= 720 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6653 6660
imp 6661 89
imp 6662 5516
imp 6647 6663
imp 6635 6664
= 2595 549
imp 6666 89
all 6667
imp 6668 89
* 593 720
s 6670
= 184 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 17
= 1670 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
* 3434 720
s 6685
= 7 6686
imp 6687 89
all 6688
imp 6689 89
* 1 6686
+ 6691 5
= 1670 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6690 6697
imp 6698 89
imp 6699 5560
imp 6684 6700
imp 6669 6701
all 6702
spec 2085 17 1882
spec 6703 1 6704
spec 6665 5 6705
mp 1038 6706 1882
mp 4283 6707 1882
mp 6631 6708 1882
mp 5399 6619 6709
= 1611 1611
spec 6616 1 1882
refl 1611
law 6713
mp 6711 6712 6714
intro 6715
mp 6618 6710 6716
* 1 183
= 6718 1611
spec 6612 183 1882
* 5 313
= 6721 1
+ 1 3188
= 1 2693
= 2693 1
* 3130 1
* 3068 5
= 6727 1
+ 55 70
+ 1473 163
= 6730 1
+ 1 70
+ 5 163
= 6733 8
refl 6732
law 6735
subst 6734 70 3188 3230 6736
+ 1 163
= 6730 6738
refl 6729
law 6740
subst 6739 55 1 3252 6741
subst 6731 6732 6723 6737 6742
* 3068 1
+ 55 268
= 6744 6745
spec 3263 17 3264
spec 6746 1 6747
subst 6728 6729 6723 6743 6748
= 2693 64
= 313 1
+ 1 127
= 128 6752
spec 15 17 1882
spec 6753 51 6754
= 1 3080
= 3080 1
+ 127 0
s 6758
= 6759 208
refl 3161
law 6761
subst 6760 2882 17 2884 6762
addS 17 0
law 6764
subst 6757 3161 183 6763 6765
refl 3156
law 6767
subst 6756 3156 183 6766 6768
subst 6751 3156 3130 6755 6769
subst 6750 183 3130 6770 6714
subst 6725 6726 6723 6749 6771
subst 6724 1611 6723 6772 6714
* 1 3130
* 5 3068
= 6775 1
+ 52 3188
+ 3338 3214
+ 1 3214
= 6778 6779
refl 6777
law 6781
subst 6780 52 1 3356 6782
spec 3363 17 3364
subst 6776 6777 6723 6783 6784
= 6721 59
refl 6718
law 6787
subst 6786 183 3130 6770 6788
subst 6722 6774 6723 6785 6789
subst 6722 6723 1611 6773 6790
mp 6719 6720 6791
intro 6792
mp 6614 6717 6793
mp 6593 6610 6794
mp 6491 6589 6795
mp 6416 6796 1882
mp 6450 6487 6797
mp 6420 6446 6798
mp 5604 6799 5617
mp 6410 1882 6800
intro 6801
= 183 0
imp 6803 89
imp 207 6429
imp 6478 6805
spec 753 549 1882
spec 6806 183 6807
mp 6415 6808 1882
= 0 183
spec 1904 183 1905
mp 5578 6811 5586
= 1 313
refl 183
law 6814
subst 6813 183 0 1882 6815
mp 6810 6812 6816
intro 6817
mp 6804 6809 6818
mp 6410 1882 6819
intro 6820
mp 6416 6802 6821
intro 6822
dne 6823
mp 6410 1882 6824
intro 6825
gen 6826
mp 6389 6406 6827
intro 6828
dne 6829
intro 6830
intro 6831
intro 6832
gen 6833
intro 6834
gen 6835
mp 6306 6387 6836
spec 6284 5 6837
spec 6267 1 6838
spec 107 5 1882
mp 6259 6839 6840
mp 355 6841 1882
mp 1276 6842 1882
intro 6843
mp 1459 1882 6844
= 184 1958
imp 6846 89
all 6847
imp 6848 89
+ 1963 17
= 542 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6849 6855
imp 6856 89
imp 2011 1641
imp 6857 6858
imp 1956 6859
all 6860
imp 1330 2082
all 6862
all 6863
all 6864
imp 6865 300
imp 1432 6866
imp 2030 6867
all 6868
all 6869
= 720 1319
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 1317 6875
imp 6876 89
= 2148 1338
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 1336 6882
imp 6883 89
= 2148 1354
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 1352 6889
imp 6890 89
imp 6891 1377
imp 6884 6892
imp 1330 6893
all 6894
all 6895
all 6896
imp 6897 300
imp 4651 6898
imp 6877 6899
all 6900
all 6901
all 6902
spec 1390 127 1882
spec 6903 17 6904
spec 6870 5 6905
spec 6861 1 6906
spec 1386 142 6907
mp 1417 6908 1882
mp 355 6909 1882
mp 1453 6910 1882
= 246 772
imp 6912 89
all 6913
imp 6914 89
imp 777 259
imp 6915 6916
imp 123 259
imp 255 6918
all 6919
spec 140 51 1882
spec 6920 772 6921
spec 6917 142 6922
spec 117 51 1882
mp 6915 6923 6924
mp 1395 1882 1882
intro 6926
intro 6927
mp 1401 1882 6928
intro 6929
dne 6930
mp 1395 6925 6931
mp 2345 6911 6932
mp 1458 6933 1882
intro 6934
mp 1460 6845 6935
intro 6936
intro 6937
intro 6938
intro 6939
intro 6940
gen 6941
gen 6942
gen 6943
gen 6944
gen 6945
mp 1472 6255 6946
intro 6947
imp 6271 750
imp 5265 6949
imp 5253 6950
imp 132 887
imp 558 6952
imp 5271 6953
all 6954
= 128 183
imp 6956 89
all 6957
imp 6958 89
imp 6959 887
imp 5289 6960
imp 541 6961
all 6962
imp 6955 6963
all 6964
= 25 0
imp 6966 89
all 6967
imp 6968 89
imp 6969 750
imp 5310 6970
imp 5298 6971
all 6972
ind 6955
= 246 0
imp 6975 89
all 6976
imp 6977 89
spec 196 0 1882
imp 136 259
imp 523 6980
spec 6920 5 6921
spec 6981 0 6982
mp 255 6983 1882
mp 6969 6984 1882
mp 6978 6979 6985
intro 6986
dne 6987
intro 6988
intro 6989
intro 6990
gen 6991
mp 6973 6974 6992
= 127 183
imp 6994 89
= 1454 142
imp 6996 89
all 6997
imp 6998 89
imp 6999 1276
imp 4877 7000
imp 5597 7001
spec 7002 1 1882
mp 5593 7003 5619
mp 4843 7004 1882
= 592 313
imp 7006 89
all 7007
imp 7008 89
= 2595 6
imp 7010 89
all 7011
imp 7012 89
imp 7013 2419
spec 282 127 1882
spec 7014 17 7015
= 143 313
imp 7017 89
all 7018
imp 7019 89
imp 3662 89
= 2595 5
imp 7022 89
all 7023
imp 7024 89
imp 7021 7025
imp 2419 7026
spec 225 127 1882
spec 7027 183 7028
mp 7020 7029 1882
mp 6995 7030 1882
mp 7009 7016 7031
mp 147 7005 7032
mp 1280 2341 7033
imp 5516 750
imp 5560 750
all 7036
spec 1306 183 1882
spec 7037 1 7038
spec 7035 5 7039
mp 5399 7040 5573
mp 298 7034 7041
mp 1272 1882 7042
intro 7043
= 1 142
refl 127
law 7046
subst 7045 127 183 1882 7047
imp 5516 1369
imp 5560 5411
all 7050
spec 1310 183 1882
spec 7051 1 7052
spec 7049 5 7053
mp 5399 7054 5573
subst 446 183 127 7048 7055
mp 1272 1882 7056
intro 7057
mp 6995 7044 7058
intro 7059
dne 7060
mp 1272 1882 7061
intro 7062
gen 7063
mp 4845 4862 7064
intro 7065
dne 7066
intro 7067
intro 7068
intro 7069
gen 7070
intro 7071
gen 7072
mp 6965 6993 7073
spec 6955 17 7074
spec 6951 5 7075
mp 5249 7076 5637
mp 499 7077 1882
mp 294 7078 1882
intro 7079
intro 7080
intro 7081
intro 7082
intro 7083
gen 7084
gen 7085
gen 7086
gen 7087
gen 7088
mp 1391 6948 7089
intro 7090
mp 887 1882 1882
intro 7092
intro 7093
mp 1302 1882 7094
intro 7095
dne 7096
intro 7097
gen 7098
gen 7099
gen 7100
mp 1311 7091 7101
intro 7102
mp 1300 1882 1882
intro 7104
intro 7105
mp 1302 1882 7106
intro 7107
dne 7108
mp 750 1882 1882
intro 7110
intro 7111
mp 1299 7109 7112
intro 7113
dne 7114
intro 7115
gen 7116
gen 7117
gen 7118
mp 1307 7103 7119
intro 7120
mp 1286 1882 1882
intro 7122
intro 7123
mp 1288 1882 7124
intro 7125
dne 7126
mp 1283 1882 1882
intro 7128
intro 7129
mp 1285 7127 7130
intro 7131
dne 7132
spec 1282 1 7133
mp 1280 7134 1882
mp 887 7135 1882
intro 7136
intro 7137
intro 7138
gen 7139
gen 7140
gen 7141
gen 7142
mp 1296 7121 7143
intro 7144
imp 276 887
imp 887 276
imp 7147 89
imp 7146 7148
imp 527 1220
all 7150
imp 398 769
imp 298 7152
all 7153
= 59 161
imp 7155 89
all 7156
imp 7157 89
imp 7158 298
imp 298 7158
imp 7160 89
imp 7159 7161
imp 7162 89
imp 7154 7163
all 7164
spec 1246 5 1882
spec 7165 1 7166
spec 1244 17 7167
imp 778 7045
imp 398 7169
= 773 142
imp 7171 89
all 7172
imp 7173 89
all 7170
imp 7175 89
imp 7174 7176
mp 7175 1882 1882
intro 7178
intro 7179
mp 7177 1882 7180
intro 7181
dne 7182
spec 7170 1 7183
mp 527 7184 1882
mp 778 7185 1882
subst 527 1 127 7186 1882
mp 970 1882 7187
intro 7188
dne 7189
intro 7190
intro 7191
gen 7192
mp 7151 7168 7193
mp 7146 1882 1882
intro 7195
intro 7196
mp 7149 7194 7197
intro 7198
dne 7199
mp 276 7200 1882
intro 7201
intro 7202
mp 1260 1882 7203
= 1 69
= 70 3188
spec 66 5 1882
spec 7206 1 7207
refl 59
law 7209
subst 7205 59 64 7208 7210
= 945 69
imp 7212 89
all 7213
imp 7214 89
imp 1272 7215
all 3377
spec 279 17 1882
spec 7217 1 7218
spec 7216 5 7219
mp 1258 1882 1882
mp 887 7220 7221
subst 1280 64 59 7211 7222
mp 276 1882 7223
intro 7224
= 945 163
imp 7226 89
all 7227
imp 7228 89
imp 970 7229
spec 7217 5 7218
spec 7230 1 7231
mp 272 7232 1882
mp 276 1882 7233
intro 7234
mp 1258 7225 7235
intro 7236
dne 7237
intro 7238
mp 1261 7204 7239
intro 7240
intro 7241
gen 7242
gen 7243
gen 7244
mp 1268 7145 7245
intro 7246
imp 1189 298
imp 298 1189
imp 7249 89
imp 7248 7250
* 127 142
= 59 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 446
imp 446 7256
imp 7258 89
imp 7257 7259
imp 7260 89
imp 7154 7261
imp 7158 527
imp 527 7158
imp 7264 89
imp 7263 7265
imp 7266 89
imp 1222 7267
all 7268
spec 1234 5 1882
spec 7269 17 7270
spec 7262 1 7271
mp 1238 7272 1882
mp 7248 1882 1882
intro 7274
intro 7275
mp 7251 7273 7276
intro 7277
dne 7278
* 5 17
spec 3228 5 3229
subst 750 69 7280 7281 1882
mp 1189 7279 7282
intro 7283
mp 1239 1882 7284
= 1 378
refl 69
law 7287
subst 7286 69 7280 7281 7288
= 70 163
imp 7290 89
all 7291
imp 7292 89
imp 5407 7293
spec 279 1 1882
spec 278 5 7295
spec 7294 17 7296
mp 298 7297 1882
subst 750 7280 69 7289 7298
intro 7299
mp 1240 7285 7300
intro 7301
intro 7302
gen 7303
gen 7304
gen 7305
mp 1247 7247 7306
intro 7307
* 17 51
spec 53 17 1882
= 59 163
imp 7311 89
all 7312
imp 7313 89
imp 446 768
imp 298 7315
all 7316
imp 7317 89
imp 1207 7318
imp 7319 89
imp 7320 89
imp 97 7321
imp 7322 89
= 55 127
imp 7324 89
all 7325
imp 7326 89
imp 527 768
imp 446 7328
all 7329
imp 7330 89
imp 7327 7331
imp 7332 89
imp 7333 89
imp 1207 7334
imp 7335 89
= 59 1039
imp 7337 89
all 7338
imp 7339 89
* 142 51
= 59 7341
imp 7342 89
all 7343
imp 7344 89
imp 7340 7345
imp 7158 7346
imp 7336 7347
= 55 142
imp 7349 89
all 7350
imp 7351 89
imp 398 768
imp 527 7353
all 7354
imp 7355 89
imp 7352 7356
imp 7357 89
imp 7358 89
imp 7327 7359
imp 7360 89
= 59 7309
imp 7362 89
all 7363
imp 7364 89
imp 1184 7365
imp 1189 7366
imp 7361 7367
all 7368
imp 1165 527
imp 398 7370
all 7371
imp 7372 89
imp 1157 7373
imp 7374 89
imp 7375 89
imp 1161 7376
imp 7377 89
imp 1179 1189
imp 1184 7379
imp 7378 7380
all 7381
all 7382
spec 1196 1 1882
spec 1195 5 7384
spec 7383 51 7385
spec 7369 17 7386
spec 7348 1 7387
spec 1218 1 1882
spec 1217 5 7389
mp 1222 7390 1882
mp 7323 7388 7391
= 3188 70
spec 7312 17 1882
= 1 163
refl 70
law 7396
subst 7395 70 3188 3230 7397
mp 7393 7394 7398
intro 7399
mp 7314 7392 7400
mp 1226 7401 1882
subst 750 7309 17 7310 7402
intro 7403
mp 1227 1882 7404
= 70 943
imp 7406 89
all 7407
imp 7408 89
imp 5383 7409
spec 278 17 7295
spec 7410 5 7411
mp 446 7412 1882
intro 7413
mp 1228 7405 7414
intro 7415
intro 7416
gen 7417
gen 7418
gen 7419
mp 1235 7308 7420
intro 7421
mp 1207 1882 5374
spec 97 1 1882
mp 97 1882 7424
spec 1199 1 1882
spec 1198 51 7426
spec 7150 1 1882
mp 446 7428 1882
mp 298 7429 1882
mp 769 7427 7430
intro 7431
intro 7432
gen 7433
mp 1210 7425 7434
intro 7435
mp 1213 7423 7436
intro 7437
intro 7438
gen 7439
gen 7440
mp 1219 7422 7441
intro 7442
spec 92 5 1882
subst 887 5 1 1882 7444
intro 7445
gen 7446
gen 7447
mp 1200 7443 7448
intro 7449
imp 838 89
* 127 542
= 59 7452
imp 7453 89
all 7454
imp 7455 89
* 127 394
= 59 7457
imp 7458 89
all 7459
imp 7460 89
* 142 549
= 59 7462
imp 7463 89
all 7464
imp 7465 89
* 142 542
= 59 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 298
imp 7466 7472
all 7473
imp 7474 89
imp 7461 7475
imp 7476 89
imp 7477 89
imp 7456 7478
imp 7479 89
imp 7480 89
all 7481
* 394 720
= 59 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 858
all 7488
imp 7489 89
imp 298 7490
imp 7491 89
imp 7492 89
imp 7466 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
* 5 142
spec 1132 7499 1882
spec 7498 3214 7500
= 70 7252
imp 7502 89
all 7503
imp 7504 89
= 268 7457
imp 7506 89
all 7507
imp 7508 89
= 268 7452
imp 7510 89
all 7511
imp 7512 89
mp 7477 1882 1882
intro 7514
intro 7515
mp 7479 1882 7516
intro 7517
dne 7518
mp 7474 1882 1882
intro 7520
intro 7521
mp 7476 7519 7522
intro 7523
dne 7524
spec 7473 17 7525
= 1175 1175
spec 7511 394 1882
refl 1175
law 7529
mp 7527 7528 7530
intro 7531
mp 7513 7526 7532
= 1180 1180
spec 7507 142 1882
refl 1180
law 7536
mp 7534 7535 7537
intro 7538
mp 7509 7533 7539
* 142 394
= 268 7541
imp 7542 89
all 7543
imp 7544 89
= 70 7541
imp 7546 89
all 7547
imp 7548 89
imp 970 5412
all 2326
spec 1137 17 1882
spec 7551 5 7552
spec 7550 7252 7553
= 268 7467
imp 7555 89
all 7556
imp 7557 89
= 268 7462
imp 7559 89
all 7560
imp 7561 89
* 394 549
= 59 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 446
imp 7487 7568
= 70 7467
imp 7570 89
all 7571
imp 7572 89
all 7569
imp 7574 89
imp 7573 7575
= 70 7462
imp 7577 89
all 7578
imp 7579 89
imp 7576 89
imp 7581 89
imp 7580 7582
mp 7581 1882 1882
intro 7584
intro 7585
mp 7583 1882 7586
intro 7587
dne 7588
mp 7574 1882 1882
intro 7590
intro 7591
mp 7576 7589 7592
intro 7593
dne 7594
spec 7569 17 7595
mp 7562 7596 1882
mp 7558 7597 1882
mp 272 7554 7598
* 394 542
= 59 7600
imp 7601 89
all 7602
imp 7603 89
* 394 17
* 7605 1
= 7606 910
imp 7607 89
all 7608
imp 7609 89
imp 750 7610
* 542 17
* 7612 1
* 542 5
= 7613 7614
imp 7615 89
all 7616
imp 7617 89
imp 750 7618
all 7619
spec 1146 127 1882
spec 7620 1 7621
spec 7611 142 7622
= 59 720
imp 7624 89
all 7625
imp 7626 89
imp 6331 1165
imp 7627 7628
= 912 542
imp 7630 89
all 7631
imp 7632 89
all 7629
imp 7634 89
imp 7633 7635
= 912 549
imp 7637 89
all 7638
imp 7639 89
imp 7636 89
imp 7641 89
imp 7640 7642
mp 7641 1882 1882
intro 7644
intro 7645
mp 7643 1882 7646
intro 7647
dne 7648
mp 7634 1882 1882
intro 7650
intro 7651
mp 7636 7649 7652
intro 7653
dne 7654
spec 7629 1 7655
* 943 1
= 7657 7462
imp 7658 89
all 7659
imp 7660 89
imp 1092 89
= 142 0
imp 7663 89
imp 7610 750
imp 7664 7665
= 394 0
imp 7667 89
imp 7618 750
imp 7668 7669
all 7670
spec 1152 127 1882
spec 7671 1 7672
spec 7666 542 7673
mp 7662 7674 1882
= 1 943
subst 7676 268 5 1882 3833
mp 7580 1882 1882
intro 7678
intro 7679
mp 7583 1882 7680
intro 7681
dne 7682
subst 7487 5 268 7677 7683
mp 7661 7675 7684
mp 6331 7656 7685
= 7657 7467
imp 7687 89
all 7688
imp 7689 89
spec 7666 394 7673
mp 7662 7691 1882
mp 7573 1882 1882
intro 7693
intro 7694
mp 7576 7589 7695
intro 7696
dne 7697
subst 7567 5 268 7677 7698
mp 7690 7692 7699
mp 1165 7686 7700
mp 398 7623 7701
subst 7604 268 5 1882 7702
mp 7549 7599 7703
mp 7545 1882 7704
intro 7705
gen 7706
mp 886 7540 7707
intro 7708
dne 7709
mp 7505 1882 7710
intro 7711
gen 7712
mp 7482 7501 7713
intro 7714
dne 7715
mp 1189 1882 7716
intro 7717
= 1 1185
= 3227 0
subst 839 5 0 1882 3183
spec 49 17 1882
subst 7720 0 5 7721 7722
refl 7280
law 7724
subst 7719 7280 0 7723 7725
spec 102 1 1882
subst 750 0 7280 7726 7727
mp 1189 1882 7728
intro 7729
mp 7451 7718 7730
intro 7731
dne 7732
intro 7733
intro 7734
intro 7735
gen 7736
gen 7737
gen 7738
gen 7739
gen 7740
mp 1197 7450 7741
intro 7742
spec 270 1 1882
= 142 208
imp 7745 89
all 7746
spec 213 127 1882
mp 7662 7748 1882
= 163 17
* 163 208
= 7751 235
* 161 208
* 127 208
= 7753 7754
= 161 127
imp 7755 7756
* 394 127
* 7758 208
= 7759 236
= 7758 5
imp 7760 7761
all 7762
spec 244 163 1882
spec 7763 17 7764
spec 7757 1 7765
* 161 1
= 7767 268
* 161 394
= 7769 1
* 1039 5
* 394 142
* 7772 17
= 7773 1
spec 3219 17 3220
subst 7774 161 1180 7775 1882
* 5 7252
= 1 7773
* 7252 5
* 7541 17
= 7780 1
* 127 7499
* 142 1175
= 7783 1
* 3214 142
* 1180 1
* 17 945
= 7786 7787
* 163 1
* 127 59
= 7789 7790
all 7791
spec 86 5 1882
spec 7792 127 7793
spec 7788 142 7794
* 163 142
= 7769 3218
= 945 3189
spec 66 127 1882
spec 7798 5 7799
refl 7796
law 7801
subst 7797 163 3214 7800 7802
= 1 7769
* 142 70
= 7767 7805
* 910 1
* 394 59
= 7807 7808
all 7809
spec 86 127 1882
spec 7810 5 7811
spec 7806 142 7812
subst 7804 7796 7782 7813 7802
subst 7784 7796 7785 7803 7814
subst 7784 7785 7777 7795 7815
* 127 943
* 142 7605
= 7818 945
spec 3219 5 3220
refl 7817
law 7821
subst 7819 943 7499 7820 7822
* 7541 1
* 142 912
= 7824 7825
spec 7810 142 7811
spec 7826 5 7827
subst 7781 7817 7782 7823 7828
subst 7781 7782 7777 7816 7829
= 7773 3188
spec 3219 127 3220
refl 7771
law 7833
subst 7831 1039 7252 7832 7834
subst 7774 7779 7777 7830 7835
subst 7778 7771 7777 7836 7834
subst 7770 7785 7777 7795 7803
subst 7770 7777 7771 7837 7838
subst 7770 7771 1180 7776 7839
subst 7768 142 208 1882 7840
mp 7752 7766 7841
mp 7750 1882 7842
intro 7843
gen 7844
mp 7747 7749 7845
intro 7846
dne 7847
mp 747 7744 7848
intro 7849
mp 272 1882 7850
intro 7851
gen 7852
mp 1142 1882 7853
intro 7854
dne 7855
intro 7856
intro 7857
gen 7858
gen 7859
gen 7860
mp 1153 7743 7861
intro 7862
* 1039 1
= 7864 161
imp 7865 89
all 7866
imp 7867 89
spec 7866 1 1882
= 7771 1
* 127 70
* 142 163
= 7872 945
refl 7871
law 7874
subst 7873 70 5 1882 7875
* 1 1185
= 1 7872
= 7872 1
* 127 3188
* 142 3214
= 7881 1
* 1 378
* 5 1039
= 7884 59
spec 7798 17 7799
refl 7883
law 7887
subst 7885 378 1185 7886 7888
* 3227 17
* 7499 1
* 5 945
= 7891 7892
spec 86 1 1882
spec 85 127 7894
spec 7893 17 7895
* 268 17
* 943 127
= 7898 3227
spec 7798 1 7799
refl 7897
law 7901
subst 7899 268 3227 7900 7902
= 1 7898
* 142 59
= 7657 7905
spec 7810 1 7811
spec 7906 17 7907
subst 7904 7897 7880 7908 7902
subst 7882 7897 7890 7903 7909
subst 7882 7890 7883 7896 7910
subst 7882 7883 7877 7889 7911
subst 7873 70 3188 3230 7875
subst 7879 7880 7877 7912 7913
subst 7878 7871 7877 7914 7875
* 1185 1
= 7779 1
* 17 3227
= 7782 1
* 3188 127
* 3214 1
* 5 268
= 7921 7922
spec 85 17 7894
spec 7923 127 7924
* 70 127
= 7796 3189
refl 7926
law 7928
subst 7927 70 3188 3230 7929
= 1 7796
all 7906
spec 86 17 1882
spec 7932 1 7933
spec 7791 127 7934
subst 7931 7926 7918 7935 7929
subst 7919 7926 7920 7930 7936
subst 7919 7920 7877 7925 7937
* 17 268
= 7817 268
refl 7939
law 7941
subst 7940 268 3227 7900 7942
* 7252 1
* 127 945
= 7944 7945
spec 7932 127 7933
spec 7946 1 7947
subst 7917 7939 7918 7943 7948
subst 7917 7918 7877 7938 7949
= 7771 64
refl 1139
law 7952
subst 7951 378 1185 7886 7953
subst 7870 7916 7877 7950 7954
subst 7870 7877 7871 7915 7955
subst 7870 7871 163 7876 7956
mp 1140 7869 7957
intro 7958
mp 7868 1882 7959
intro 7960
gen 7961
mp 749 1882 7962
intro 7963
dne 7964
intro 7965
gen 7966
gen 7967
gen 7968
mp 1147 7863 7969
intro 7970
= 912 127
imp 7972 89
all 7973
imp 7974 89
= 7905 17
spec 7973 59 1882
* 394 69
= 7978 1
* 7605 5
= 7980 1
= 7980 64
refl 7657
law 7983
subst 7982 943 127 1882 7984
subst 7981 268 17 1882 7985
= 1 7980
* 394 70
= 7606 7988
* 7614 1
* 542 59
= 7990 7991
all 7992
spec 86 142 1882
spec 7993 5 7994
spec 7989 1 7995
subst 7987 7657 7905 7996 7984
subst 7979 7657 17 7986 7997
mp 7976 7977 7998
intro 7999
mp 7975 1882 8000
intro 8001
gen 8002
mp 271 1882 8003
intro 8004
dne 8005
mp 1272 1882 8006
intro 8007
gen 8008
mp 271 1882 8009
intro 8010
dne 8011
intro 8012
intro 8013
gen 8014
gen 8015
gen 8016
mp 1138 7971 8017
intro 8018
imp 398 858
all 8020
imp 8021 89
imp 298 8022
imp 8023 89
imp 8024 89
imp 527 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 5249 8030
imp 6271 1127
all 8032
spec 1130 5 1882
spec 8033 5 8034
spec 8031 1 8035
mp 6259 8036 6840
gen 8037
gen 8038
mp 1133 8019 8039
intro 8040
= 25 313
imp 8042 89
all 8043
imp 8044 89
imp 8045 1127
all 8046
all 8047
imp 1130 8048
all 8049
imp 6969 1127
all 8051
all 8052
ind 1130
imp 446 794
all 8055
imp 8056 89
imp 92 8057
imp 8058 89
imp 8059 89
imp 298 8060
imp 8061 89
spec 1125 1 1882
= 70 17
imp 8064 89
all 8065
imp 8066 89
imp 446 446
imp 298 8068
all 8069
imp 8070 89
imp 8067 8071
imp 8072 89
imp 8073 89
imp 750 8074
imp 8075 89
spec 792 5 1882
mp 6969 8077 1882
subst 839 5 0 8078 3183
spec 802 1 1882
subst 8076 0 5 8079 8080
mp 8062 8063 8081
intro 8082
intro 8083
gen 8084
gen 8085
mp 8053 8054 8086
imp 818 779
= 821 17
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 453 8093
imp 8094 89
imp 523 8095
imp 8096 89
imp 8088 8097
imp 8098 89
imp 8099 89
all 8100
spec 856 1 1882
spec 855 5 8102
imp 1118 89
all 8104
imp 8105 89
imp 996 89
all 8107
imp 5271 1127
= 25 542
imp 8110 89
all 8111
imp 8112 89
imp 8113 1127
all 8114
spec 8115 1 1882
spec 8109 17 8116
= 7 591
imp 8118 89
all 8119
imp 8120 89
spec 282 1 1882
spec 281 127 8122
= 128 591
imp 8124 89
all 8125
imp 8126 89
imp 665 201
imp 1098 8128
= 695 17
imp 8130 89
all 8131
imp 8132 89
imp 123 4258
imp 8133 8134
all 8135
spec 140 208 1882
spec 8136 17 8137
spec 8129 313 8138
mp 8096 1882 1882
intro 8140
intro 8141
mp 8098 1882 8142
intro 8143
dne 8144
= 0 17
imp 8146 89
spec 1899 17 1900
spec 112 17 1882
mp 6310 8148 8149
subst 206 0 17 1882 2239
mp 818 1882 8151
intro 8152
mp 8147 8150 8153
mp 523 8145 8154
mp 453 1882 1882
intro 8156
intro 8157
mp 8094 8155 8158
intro 8159
dne 8160
mp 453 8139 8161
mp 8127 8162 1882
mp 8121 8123 8163
mp 393 8117 8164
imp 1165 980
all 8166
imp 8167 89
imp 527 8168
imp 8169 89
imp 8170 89
imp 398 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
spec 8174 1 1882
= 17 127
imp 7663 8178
+ 912 127
= 8180 142
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 1038 8185
imp 8186 89
imp 2345 8187
imp 8188 89
imp 8179 8189
imp 8190 89
imp 1165 298
imp 527 8192
all 8193
imp 8194 89
imp 398 8195
imp 8196 89
imp 8197 89
imp 446 8198
imp 8199 89
imp 8200 8173
imp 8191 8201
= 5 142
imp 7667 8203
= 246 542
imp 8205 89
all 8206
imp 8207 89
+ 2327 17
= 8209 394
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 713 8214
imp 8215 89
imp 8208 8216
imp 8217 89
imp 8204 8218
imp 8219 89
imp 6331 298
imp 446 8221
all 8222
imp 8223 89
imp 1165 8224
imp 8225 89
imp 8226 89
imp 298 8227
imp 8228 89
imp 6331 8192
all 8230
imp 8231 89
imp 398 8232
imp 8233 89
imp 8234 89
imp 1165 8235
imp 8236 89
imp 8229 8237
imp 8220 8238
all 8239
= 542 0
imp 8241 1093
= 246 549
imp 8243 89
all 8244
imp 8245 89
+ 6272 17
= 8247 127
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 1580 8252
imp 8253 89
imp 8246 8254
imp 8255 89
imp 8242 8256
imp 8257 89
imp 7627 298
imp 446 8259
all 8260
imp 8261 89
imp 6331 8262
imp 8263 89
imp 8264 89
imp 298 8265
imp 8266 89
imp 7627 867
all 8268
imp 8269 89
imp 446 8270
imp 8271 89
imp 8272 89
imp 6331 8273
imp 8274 89
imp 8267 8275
imp 8258 8276
all 8277
all 8278
spec 1123 127 1882
spec 8279 17 8280
spec 8240 5 8281
spec 8202 1 8282
mp 1110 8283 1882
mp 996 8284 1882
mp 1118 8177 8285
intro 8286
mp 8176 1882 8287
intro 8288
gen 8289
mp 8108 8165 8290
intro 8291
dne 8292
mp 8106 1882 8293
intro 8294
gen 8295
mp 8101 8103 8296
intro 8297
dne 8298
mp 1127 1882 8299
intro 8300
subst 8076 0 5 7721 8080
mp 8062 8063 8302
intro 8303
mp 1127 1882 8304
intro 8305
mp 7451 8301 8306
intro 8307
dne 8308
intro 8309
gen 8310
gen 8311
intro 8312
gen 8313
mp 8050 8087 8314
mp 1131 8041 8315
intro 8316
imp 398 8192
all 8318
imp 8319 89
imp 398 8320
imp 8321 89
imp 8322 89
imp 527 8323
imp 8324 89
imp 8325 8173
imp 1165 858
all 8327
imp 8328 89
imp 298 8329
imp 8330 89
imp 8331 89
imp 398 8332
imp 8333 89
imp 446 8192
all 8335
imp 8336 89
imp 398 8337
imp 8338 89
imp 8339 89
imp 298 8340
imp 8341 89
imp 8334 8342
all 8343
spec 878 17 1882
spec 8344 127 8345
spec 8326 1 8346
+ 142 912
= 921 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
+ 142 7614
+ 394 2327
= 8356 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8200 8325
imp 8364 8365
* 549 5
+ 394 8367
+ 127 6272
= 8368 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 398 8221
all 8377
imp 8378 89
imp 1165 8379
imp 8380 89
imp 8381 89
imp 527 8382
imp 8383 89
imp 8384 8229
imp 8376 8385
all 8386
* 720 5
+ 142 8388
+ 127 6411
= 8389 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 527 8259
all 8398
imp 8399 89
imp 6331 8400
imp 8401 89
imp 8402 89
imp 446 8403
imp 8404 89
imp 8405 8267
imp 8397 8406
all 8407
all 8408
spec 1001 127 1882
spec 8409 5 8410
spec 8387 17 8411
spec 8366 1 8412
imp 7663 819
+ 912 5
= 8415 142
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 1048 8420
imp 8421 89
imp 2345 8422
imp 8423 89
imp 8414 8424
imp 8425 89
+ 17 7614
= 8427 8357
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8426 8434
imp 838 7045
= 841 394
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 409 8441
imp 8442 89
imp 255 8443
imp 8444 89
imp 8436 8445
imp 8446 89
+ 542 268
= 898 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8447 8455
all 8456
spec 1090 17 1882
spec 8457 127 8458
spec 8435 5 8459
mp 1110 8460 1882
mp 8355 8413 8461
mp 996 8462 1882
mp 988 8347 8463
intro 8464
intro 8465
gen 8466
gen 8467
gen 8468
gen 8469
mp 1124 8317 8470
intro 8471
imp 818 206
+ 163 1
= 8474 142
imp 8475 89
imp 1007 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 523 8481
imp 8482 89
imp 8473 8483
imp 8484 89
imp 8485 89
all 8486
= 804 394
imp 8488 89
imp 453 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 255 8494
imp 8495 89
imp 1025 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
spec 1033 17 1882
spec 8501 5 8502
+ 394 945
= 944 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
spec 8509 1 1882
+ 5 70
* 17 0
+ 127 8514
= 8513 8515
spec 1082 0 1882
= 898 1
+ 163 17
= 8519 1
* 127 0
+ 142 8521
= 1 8522
= 8522 1
add0 127
law 8525
= 8522 143
mul0 17
law 8528
refl 8515
law 8530
subst 8527 8514 0 8529 8531
subst 8524 6758 127 8526 8532
subst 8523 8515 127 8533 8531
= 5 127
imp 818 8535
+ 268 17
= 8537 142
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 1687 8542
imp 8543 89
imp 523 8544
imp 8545 89
imp 8536 8546
imp 8547 89
imp 1092 838
= 162 394
imp 8550 89
imp 1048 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 389 8556
imp 8557 89
imp 8549 8558
imp 8559 89
imp 1092 7045
+ 945 5
= 8562 394
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 1007 8567
imp 8568 89
imp 389 8569
imp 8570 89
imp 8561 8571
imp 8572 89
imp 8573 8475
imp 8560 8574
imp 7663 838
= 7 542
imp 8577 89
all 8578
imp 8579 89
+ 7605 1
= 8581 542
imp 8582 89
imp 8580 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 2345 8588
imp 8589 89
imp 8576 8590
imp 8591 89
imp 7663 1396
= 8415 542
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 1048 8598
imp 8599 89
imp 2345 8600
imp 8601 89
imp 8593 8602
imp 8603 89
imp 8604 1050
imp 8592 8605
all 8606
= 1008 549
imp 8608 89
imp 1007 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 523 8614
imp 8615 89
imp 1003 8616
imp 8617 89
imp 818 6332
= 821 549
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 453 8624
imp 8625 89
imp 523 8626
imp 8627 89
imp 8619 8628
imp 8629 89
= 804 542
imp 8630 8631
imp 8618 8632
all 8633
all 8634
spec 1078 127 1882
spec 8635 17 8636
spec 8607 1 8637
spec 8575 5 8638
mp 8485 8639 1882
mp 8548 8640 1882
subst 8520 127 8515 8534 8641
+ 3188 5
= 1 8519
= 8519 42
refl 841
law 8646
subst 8645 70 3188 3230 8647
subst 8644 841 8643 8648 8647
+ 5 3188
spec 3153 3188 3154
= 898 25
refl 8513
law 8653
subst 8652 70 3188 3230 8654
subst 8518 8650 8643 8651 8655
subst 8518 8643 841 8649 8656
subst 8518 841 8515 8642 8657
mp 8516 8517 8658
intro 8659
mp 1084 8512 8660
intro 8661
mp 8511 1882 8662
intro 8663
gen 8664
mp 8487 8503 8665
intro 8666
dne 8667
intro 8668
gen 8669
gen 8670
gen 8671
mp 1091 8472 8672
intro 8673
imp 1092 818
+ 1039 1
= 8676 394
imp 8677 89
imp 1048 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 389 8683
imp 8684 89
imp 8675 8685
imp 8686 89
imp 8573 1012
imp 8687 8688
imp 389 8689
imp 8604 1053
imp 8592 8691
imp 2345 8692
all 8693
imp 8631 89
imp 453 8695
imp 8696 89
imp 8630 8697
imp 8618 8698
imp 523 8699
all 8700
all 8701
spec 1072 127 1882
spec 8702 17 8703
spec 8694 5 8704
spec 8690 1 8705
mp 523 8706 8154
mp 1019 8707 1882
mp 832 8708 1882
mp 805 1882 1882
intro 8710
intro 8711
mp 807 8709 8712
intro 8713
dne 8714
mp 805 1882 8715
intro 8716
= 475 1
mp 820 1882 1882
intro 8719
intro 8720
mp 831 1882 8721
intro 8722
dne 8723
mp 818 8724 1882
spec 3 1 1882
= 475 13
= 378 1
* 0 5
spec 49 5 1882
= 378 3188
subst 8731 17 0 1882 7288
subst 8728 8729 0 8730 8732
refl 804
law 8734
subst 8727 69 0 8733 8735
subst 8718 2 1 8726 8736
subst 8718 1 127 8725 8737
mp 805 1882 8738
intro 8739
mp 1148 8717 8740
intro 8741
dne 8742
intro 8743
intro 8744
gen 8745
gen 8746
gen 8747
gen 8748
mp 1079 8674 8749
intro 8750
mp 1016 1882 1882
intro 8752
intro 8753
mp 1018 1882 8754
intro 8755
dne 8756
mp 523 8757 1882
= 475 142
imp 8759 89
imp 1098 8760
imp 8761 89
= 1099 394
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 1098 8767
imp 8768 89
imp 1038 8764
imp 8770 89
+ 7772 1
= 8772 542
imp 8773 89
imp 8580 8774
imp 8775 89
imp 1093 89
imp 6153 8777
+ 1039 5
= 8779 394
imp 8780 89
imp 541 8781
imp 8782 89
+ 7772 17
= 8784 542
imp 8785 89
imp 1330 8786
imp 8787 89
+ 910 1
= 8789 542
imp 8790 89
imp 8580 8791
imp 8792 89
= 142 5
imp 8794 1056
imp 8795 89
imp 8793 8796
imp 8788 8797
* 542 394
+ 8799 127
= 8800 549
imp 8801 89
imp 5482 8802
imp 8803 89
= 7 549
imp 8805 89
all 8806
imp 8807 89
+ 7614 1
= 8809 549
imp 8810 89
imp 8808 8811
imp 8812 89
= 394 5
imp 6153 89
imp 8814 8815
imp 8816 89
imp 8813 8817
imp 8804 8818
all 8819
* 549 542
+ 8821 17
= 8822 720
imp 8823 89
imp 2049 8824
imp 8825 89
= 7 720
imp 8827 89
all 8828
imp 8829 89
+ 8367 1
= 8831 720
imp 8832 89
imp 8830 8833
imp 8834 89
= 542 5
imp 8836 1056
imp 8837 89
imp 8835 8838
imp 8826 8839
all 8840
all 8841
* 720 127
+ 8843 17
= 8844 1670
imp 8845 89
imp 4271 8846
imp 8847 89
= 7 1670
imp 8849 89
all 8850
imp 8851 89
+ 8388 1
= 8853 1670
imp 8854 89
imp 8852 8855
imp 8856 89
imp 8857 1058
imp 8848 8858
all 8859
all 8860
all 8861
= 1040 2056
imp 8863 89
imp 1038 8864
imp 8865 89
= 1049 2056
imp 8867 89
imp 1048 8868
imp 8869 89
imp 8870 1058
imp 8866 8871
all 8872
all 8873
all 8874
all 8875
spec 1065 394 1882
spec 8876 142 8877
spec 8862 127 8878
spec 8842 5 8879
spec 8820 1 8880
spec 8798 17 8881
mp 8783 8882 1882
mp 8771 8883 1882
mp 1093 1882 1882
intro 8885
intro 8886
mp 8778 8884 8887
intro 8888
dne 8889
subst 8776 5 17 8890 1882
intro 8891
mp 1038 1882 1882
mp 8763 8893 1882
intro 8894
mp 8771 8892 8895
mp 1044 1882 8896
intro 8897
gen 8898
mp 8765 1882 8899
intro 8900
dne 8901
intro 8902
mp 8766 1882 1882
intro 8904
intro 8905
mp 8768 1882 8906
intro 8907
dne 8908
mp 8766 8903 8909
intro 8910
mp 1098 1882 1882
intro 8912
intro 8913
mp 8768 1882 8914
intro 8915
dne 8916
mp 1098 8911 8917
intro 8918
imp 1092 8203
imp 389 8769
imp 8921 89
imp 8920 8922
mp 8921 1882 1882
intro 8924
intro 8925
mp 8923 1882 8926
intro 8927
dne 8928
mp 389 8929 1882
mp 8769 8919 8930
intro 8931
mp 1009 1882 1882
intro 8933
intro 8934
mp 1011 1882 8935
intro 8936
dne 8937
mp 1009 8932 8938
intro 8939
mp 1007 1882 1882
intro 8941
intro 8942
mp 1011 1882 8943
intro 8944
dne 8945
mp 1007 8940 8946
intro 8947
mp 1012 8948 1882
mp 8762 1882 8949
intro 8950
gen 8951
mp 1014 8758 8952
intro 8953
dne 8954
intro 8955
intro 8956
intro 8957
gen 8958
gen 8959
gen 8960
gen 8961
mp 1073 8751 8962
intro 8963
= 394 208
imp 8965 89
all 8966
spec 367 142 1882
imp 5219 259
imp 5678 8969
spec 6920 183 6921
spec 8970 142 8971
imp 112 250
spec 190 0 1882
spec 8973 17 8974
mp 6310 8975 8149
mp 5578 8972 8976
intro 8893
intro 8978
mp 1043 1882 8979
intro 8980
dne 8981
mp 1038 8977 8982
mp 2345 8968 8983
= 142 17
imp 1054 89
imp 8985 8986
imp 8987 89
= 592 6
imp 8989 89
all 8990
imp 8991 89
* 208 142
+ 8993 127
= 8994 542
imp 8995 89
imp 8992 8996
imp 8997 89
* 208 17
+ 8999 5
= 9000 542
imp 9001 89
imp 188 9002
imp 9003 89
= 1454 127
imp 9005 89
all 9006
imp 9007 89
= 6260 5
imp 9009 89
all 9010
imp 9011 89
= 394 1
imp 2269 9013
imp 9012 9014
spec 229 142 1882
spec 9015 17 9016
= 695 183
imp 9018 89
all 9019
imp 9020 89
* 6 127
+ 9022 17
= 9023 549
+ 58 142
= 9025 549
imp 9026 393
imp 9024 9027
imp 9021 9028
+ 1492 127
= 9030 720
+ 1611 394
= 9032 720
imp 9033 219
imp 9031 9034
imp 7009 9035
all 9036
= 2595 591
imp 9038 89
all 9039
imp 9040 89
+ 2693 142
= 9042 1670
= 617 1670
imp 9044 219
imp 9043 9045
imp 9041 9046
all 9047
all 9048
= 599 2056
= 602 2056
imp 9051 219
imp 9050 9052
imp 597 9053
all 9054
all 9055
all 9056
= 599 2148
= 602 2148
imp 9059 219
imp 9058 9060
imp 597 9061
all 9062
all 9063
all 9064
all 9065
spec 611 542 1882
spec 9066 1 9067
spec 9057 5 9068
spec 9049 127 9069
spec 9037 17 9070
spec 9029 142 9071
mp 188 9072 1882
mp 9001 9073 1882
mp 8995 9074 1882
mp 9008 9017 9075
= 2595 183
imp 9077 89
all 9078
imp 9079 89
* 6 394
+ 9081 142
= 9082 549
+ 58 17
= 9084 549
imp 9085 2269
imp 9083 9086
imp 9080 9087
= 6038 313
imp 9089 89
all 9090
imp 9091 89
+ 1492 394
= 9093 720
+ 1611 127
= 9095 720
imp 9096 219
imp 9094 9097
imp 9092 9098
all 9099
= 4567 591
imp 9101 89
all 9102
imp 9103 89
+ 2693 542
= 9105 1670
imp 9106 9045
imp 9104 9107
all 9108
all 9109
spec 9057 127 9068
spec 9110 5 9111
spec 9100 142 9112
spec 9088 17 9113
mp 8992 9114 1882
mp 8995 9115 1882
mp 9001 9116 1882
mp 6454 9076 9117
mp 8985 1882 9118
+ 8993 5
= 8994 9120
= 3085 42
imp 9122 8985
= 3287 13
imp 9124 8814
all 9125
spec 46 127 1882
spec 9126 5 9127
spec 9123 8993 9128
= 9082 1
= 9023 9084
refl 142
law 9132
subst 1396 142 17 9118 9133
refl 9000
law 9135
subst 9131 17 142 9134 9136
= 1 9023
subst 9138 9000 542 1882 9136
subst 4608 9000 9120 9137 9139
subst 9130 542 9120 9140 1882
mp 9121 9129 9141
mp 1054 9119 9142
intro 9143
intro 9144
mp 9001 1882 1882
intro 9146
intro 9147
mp 9003 1882 9148
intro 9149
dne 9150
mp 9001 9145 9151
intro 9152
mp 188 1882 1882
intro 9154
intro 9155
mp 9003 1882 9156
intro 9157
dne 9158
mp 188 9153 9159
intro 9160
+ 3227 17
= 9162 549
imp 9163 89
imp 4258 9164
imp 9165 89
subst 9166 394 208 1882 1882
mp 9004 9161 9167
intro 9168
mp 8995 1882 1882
intro 9170
intro 9171
mp 8997 1882 9172
intro 9173
dne 9174
mp 8995 9169 9175
intro 9176
mp 8992 1882 1882
intro 9178
intro 9179
mp 8997 1882 9180
intro 9181
dne 9182
mp 8992 9177 9183
intro 9184
+ 3218 142
= 9186 549
imp 9187 89
imp 7025 9188
imp 9189 89
subst 9190 394 208 1882 1882
mp 8998 9185 9191
mp 8988 1882 9192
intro 9193
gen 9194
mp 8967 8984 9195
intro 9196
dne 9197
intro 9198
intro 9199
gen 9200
gen 9201
gen 9202
gen 9203
gen 9204
gen 9205
mp 1066 8964 9206
intro 9207
= 804 142
imp 9209 89
imp 453 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 259 9218
spec 816 5 1882
spec 9219 1 9220
spec 1899 1 1900
spec 112 1 1882
mp 112 9222 9223
subst 206 0 1 1882 2239
mp 206 1882 9225
intro 9226
mp 1897 9224 9227
mp 259 9221 9228
imp 8487 89
imp 1092 206
imp 1053 89
all 9232
imp 9233 89
imp 389 9234
imp 9235 89
imp 9231 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
spec 9239 5 1882
imp 1012 8687
imp 1053 8592
all 9244
imp 8697 8618
all 9246
all 9247
spec 1023 127 1882
spec 9248 17 9249
spec 9245 5 9250
spec 9243 1 9251
mp 808 9252 1882
mp 1019 9242 9253
intro 9254
mp 9241 1882 9255
intro 9256
gen 9257
mp 810 1882 9258
intro 9259
dne 9260
mp 9230 1882 9261
intro 9262
gen 9263
mp 813 9229 9264
intro 9265
dne 9266
mp 1032 1882 9267
intro 9268
= 0 0
imp 206 9270
* 5 0
+ 9272 1
= 9273 17
imp 9274 89
imp 409 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 259 9280
imp 9281 89
imp 9271 9282
imp 9283 89
spec 1030 0 1882
intro 2239
mp 9271 1882 9286
mp 259 1906 1882
mp 1896 9288 1938
intro 9289
dne 9290
intro 9291
mp 9281 9287 9292
intro 9293
mp 9284 9285 9294
intro 9295
mp 1032 1882 9296
intro 9297
mp 207 9269 9298
intro 9299
dne 9300
gen 9301
gen 9302
mp 1034 9208 9303
intro 9304
spec 1904 17 1905
= 246 183
imp 9307 89
all 9308
imp 9309 89
imp 201 259
imp 9310 9311
spec 6920 208 6921
spec 9312 17 9313
spec 8973 1 8974
mp 112 9315 9223
mp 250 9314 9316
mp 807 1882 8158
intro 9318
dne 9319
mp 453 9317 9320
mp 523 9306 9321
subst 819 17 0 1882 3672
mp 8146 9322 9323
intro 9324
dne 9325
intro 9326
mp 1003 1882 9327
spec 1013 1 1882
mp 808 9329 1882
intro 9330
intro 9331
mp 1016 9328 9332
intro 9333
intro 9334
gen 9335
gen 9336
gen 9337
gen 9338
mp 1024 9305 9339
intro 9340
+ 127 69
+ 0 70
= 9342 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
spec 908 1 1882
spec 907 5 9351
+ 142 69
= 9353 9343
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
+ 142 70
= 9342 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
+ 142 163
+ 394 268
= 9369 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
+ 394 163
+ 17 268
= 9378 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
= 9369 9379
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9386 9393
imp 9377 9394
+ 394 943
= 9396 955
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
= 9396 946
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 953 9410
imp 9403 9411
all 9412
spec 941 1 1882
spec 940 5 9414
spec 9413 17 9415
spec 9395 0 9416
+ 127 70
= 9353 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
= 898 9370
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9386 9432
spec 965 1 1882
spec 964 17 9434
spec 9433 5 9435
= 70 394
imp 9437 89
all 9438
imp 9439 89
+ 394 7614
+ 17 2327
= 9441 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 9386
imp 9440 9450
= 268 542
imp 9452 89
all 9453
imp 9454 89
+ 127 8367
+ 17 6272
= 9456 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 953
imp 9455 9465
all 9466
spec 975 1 1882
spec 974 127 9468
spec 9467 17 9469
spec 9451 5 9470
mp 985 1882 1882
intro 9472
intro 9473
mp 987 1882 9474
intro 9475
dne 9476
mp 527 1882 1882
intro 9478
intro 9479
mp 984 9477 9480
intro 9481
dne 9482
mp 527 9471 9483
mp 920 9484 1882
mp 9425 9436 9485
mp 9368 9417 9486
spec 978 1 1882
spec 977 17 9488
mp 446 1882 1882
intro 9490
intro 9491
mp 987 1882 9492
intro 9493
dne 9494
mp 446 9489 9495
mp 9360 9487 9496
mp 9350 9352 9497
mp 298 1882 9498
mp 527 1882 9483
imp 1165 446
imp 398 9501
all 9502
imp 9503 89
imp 9440 9504
imp 9505 89
imp 9506 89
imp 5383 9507
mp 9506 1882 1882
intro 9509
intro 9510
mp 9508 1882 9511
intro 9512
dne 9513
mp 9503 1882 1882
intro 9515
intro 9516
mp 9505 9514 9517
intro 9518
dne 9519
spec 9502 1 9520
+ 394 69
= 9522 9343
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
spec 907 127 9351
= 9522 9361
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
+ 542 163
= 9538 9370
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
= 9538 9379
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9386 9552
imp 9545 9553
+ 549 943
= 9555 955
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
= 9555 946
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 953 9569
imp 9562 9570
all 9571
spec 940 127 9414
spec 9572 17 9573
spec 9554 0 9574
+ 394 70
= 9353 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
spec 9433 127 9435
= 70 542
imp 9585 89
all 9586
imp 9587 89
= 8368 9457
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 9386
imp 9588 9596
= 268 549
imp 9598 89
all 9599
imp 9600 89
+ 127 8388
+ 17 6411
= 9602 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 953
imp 9601 9611
all 9612
spec 974 142 9468
spec 9613 17 9614
spec 9597 127 9615
mp 398 9616 1882
+ 142 2327
= 9441 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
+ 542 8367
= 9626 9457
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
+ 17 8367
+ 542 6272
= 9634 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9633 9642
+ 17 8388
= 9644 8390
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9610 9651
all 9652
spec 965 142 1882
spec 9653 127 9654
spec 9643 17 9655
mp 9625 9656 1882
mp 8364 9617 9657
mp 9583 9584 9658
mp 9537 9575 9659
mp 446 9489 1882
mp 9360 9660 9661
mp 9529 9530 9662
mp 527 9521 9663
mp 398 9664 1882
intro 9665
intro 9666
gen 9667
mp 990 9500 9668
intro 9669
mp 993 9499 9670
intro 9671
intro 9672
intro 9673
gen 9674
gen 9675
gen 9676
gen 9677
mp 1002 9341 9678
intro 9679
+ 0 945
= 944 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
+ 17 8521
= 9689 899
imp 9690 89
all 9691
imp 9692 89
spec 9686 0 1882
+ 5 8514
= 9695 9343
spec 9691 1 1882
= 9689 1
= 163 1
+ 0 163
= 1 9700
= 9700 1
+ 0 3188
spec 3 3188 1882
= 9700 2
refl 9343
law 9706
subst 9705 70 3188 3230 9707
subst 9702 9703 3188 9704 9708
subst 9701 9343 3188 9709 9707
subst 9699 3188 9343 9710 3230
subst 7395 70 5 1882 7397
subst 1055 70 9343 9711 9712
= 9689 25
refl 9695
law 9715
subst 9714 8514 0 8529 9716
subst 9698 3159 5 3164 9717
subst 9698 5 9343 9713 9718
mp 9696 9697 9719
intro 9720
mp 9693 9694 9721
intro 9722
mp 9688 1882 9723
intro 9724
gen 9725
mp 749 1882 9726
intro 9727
dne 9728
intro 9729
gen 9730
gen 9731
mp 979 9680 9732
intro 9733
+ 127 2327
= 8356 9735
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
+ 142 6272
= 8368 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
+ 542 8388
+ 394 6411
= 9751 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
* 549 378
+ 394 9760
= 9761 9743
imp 9762 89
all 9763
imp 9764 89
spec 9757 69 1882
* 542 69
+ 142 9767
* 542 70
+ 127 9769
= 9768 9770
spec 9763 70 1882
= 9761 1
* 7612 5
+ 142 9774
* 549 127
* 9776 17
+ 394 9777
= 9778 1
+ 394 7612
= 9780 1
= 8356 1
+ 127 7613
* 9776 5
+ 142 9784
= 9785 1
* 17 542
* 1 9787
+ 9788 127
* 549 163
+ 142 9790
= 1 9791
= 9791 1
+ 127 9788
spec 3086 9788 3087
= 9791 143
= 9790 1
* 542 3188
* 549 3214
= 9799 1
* 1 7612
* 5 9776
= 9802 59
* 1 549
= 6272 9804
spec 66 542 1882
spec 9805 17 9806
refl 9801
law 9808
subst 9803 7612 9787 9807 9809
* 1 542
* 9811 17
* 5 549
* 9813 1
* 5 6272
= 9814 9815
spec 85 542 7894
spec 9816 17 9817
* 2327 17
* 8367 127
= 9820 3227
spec 9805 1 9806
refl 9819
law 9823
subst 9821 2327 9811 9822 9824
= 1 9820
* 8367 1
* 549 59
= 9827 9828
* 8388 1
* 720 59
= 9830 9831
all 9832
spec 86 542 1882
spec 9833 1 9834
spec 9829 17 9835
subst 9826 9819 9798 9836 9824
subst 9800 9819 9812 9825 9837
subst 9800 9812 9801 9818 9838
subst 9800 9801 9788 9810 9839
= 9790 6272
refl 9769
law 9842
subst 9841 70 3188 3230 9843
subst 9797 9798 9788 9840 9844
refl 9770
law 9846
subst 9796 9769 9788 9845 9847
subst 9793 9794 9789 9795 9848
subst 9792 9770 9789 9849 9847
= 9785 143
= 9784 1
* 9787 1
* 127 549
* 9854 5
= 9855 1
* 17 9811
* 127 9813
= 9858 1
* 3188 542
spec 7923 542 7924
* 70 542
* 163 549
= 9863 9804
refl 9862
law 9865
subst 9864 70 3188 3230 9866
= 1 9863
spec 7791 542 7934
subst 9868 9862 9857 9869 9866
subst 9859 9862 9860 9867 9870
subst 9859 9860 9788 9861 9871
* 17 2327
* 127 8367
= 9874 268
refl 9873
law 9876
subst 9875 2327 9811 9822 9877
* 9854 1
* 127 6272
= 9879 9880
spec 7932 542 7933
spec 9881 1 9882
subst 9856 9873 9857 9878 9883
subst 9856 9857 9788 9872 9884
= 9784 64
refl 7613
law 9887
subst 9886 7612 9787 9807 9888
subst 9852 9853 9788 9885 9889
refl 9783
law 9891
subst 9851 7613 9788 9890 9892
subst 9786 9794 9789 9795 9893
subst 9786 9789 9770 9850 9894
+ 142 64
= 8356 9896
= 1 9776
refl 7612
law 9899
subst 9898 7612 394 1882 9900
refl 913
law 9902
subst 9897 394 7612 9901 9903
subst 9782 9783 9770 9895 9904
subst 9781 913 9770 9905 1882
+ 394 3188
= 9778 9907
refl 9775
law 9909
subst 9908 7612 394 1882 9910
subst 9779 911 9770 9906 9911
* 5 9787
+ 9913 142
= 1 9778
+ 142 9913
spec 3288 9913 3289
= 9778 1454
= 9777 1
* 9787 5
* 9854 17
= 9921 1
* 5 542
* 17 9923
* 17 549
* 127 9925
= 9926 1
* 7280 542
= 7916 7939
spec 7792 17 7793
spec 9929 542 9930
* 69 542
* 378 549
= 9933 9804
refl 9932
law 9935
subst 9934 69 7280 7281 9936
= 1 9933
= 1139 7871
spec 7932 5 7933
spec 9939 542 9940
subst 9938 9932 9924 9941 9936
subst 9927 9932 9928 9937 9942
subst 9927 9928 9913 9931 9943
* 17 7614
* 549 17
* 127 9946
= 9947 268
spec 9805 5 9806
refl 9945
law 9950
subst 9948 7614 9923 9949 9951
spec 9881 5 9882
subst 9922 9945 9924 9952 9953
subst 9922 9924 9913 9944 9954
= 9777 3188
refl 9774
law 9957
subst 9956 7612 9787 9807 9958
subst 9919 9920 9913 9955 9959
subst 9918 9774 9913 9960 9910
subst 9779 9916 9914 9917 9961
subst 9915 9775 9914 9962 9910
= 9761 1454
= 9760 1
* 542 7280
* 549 1185
= 9967 1
* 5 7612
* 17 9776
= 9970 70
refl 9969
law 9972
subst 9971 7612 9787 9807 9973
* 9923 17
* 9925 1
* 17 6272
= 9976 9977
spec 7792 542 7793
spec 9978 17 9979
* 7614 17
* 9946 127
= 9982 3227
refl 9981
law 9984
subst 9983 7614 9923 9949 9985
= 1 9982
* 9946 1
* 549 70
= 9988 9989
spec 9833 5 9834
spec 9990 17 9991
subst 9987 9981 9966 9992 9985
subst 9968 9981 9975 9986 9993
subst 9968 9975 9969 9980 9994
subst 9968 9969 9913 9974 9995
= 9760 6272
refl 9767
law 9998
subst 9997 69 7280 7281 9999
subst 9965 9966 9913 9996 10000
refl 9768
law 10002
subst 9964 9767 9913 10001 10003
subst 9773 9916 9914 9917 10004
subst 9773 9914 9775 9963 10005
subst 9773 9775 9770 9912 10006
mp 9771 9772 10007
intro 10008
mp 9765 9766 10009
intro 10010
mp 9759 1882 10011
intro 10012
gen 10013
mp 916 1882 10014
intro 10015
dne 10016
mp 9750 1882 10017
intro 10018
gen 10019
mp 919 1882 10020
intro 10021
dne 10022
mp 9742 1882 10023
intro 10024
gen 10025
mp 969 1882 10026
intro 10027
dne 10028
intro 10029
intro 10030
gen 10031
gen 10032
gen 10033
gen 10034
mp 976 9734 10035
intro 10036
spec 8362 1 1882
= 946 944
spec 8350 5 1882
+ 142 7605
= 1 10041
refl 944
law 10043
subst 10042 944 946 1882 10044
mp 10039 10040 10045
intro 10046
mp 8352 10038 10047
intro 10048
mp 8364 1882 10049
intro 10050
gen 10051
mp 949 1882 10052
intro 10053
dne 10054
mp 8355 1882 10055
intro 10056
gen 10057
mp 952 1882 10058
intro 10059
dne 10060
intro 10061
gen 10062
gen 10063
gen 10064
mp 966 10037 10065
intro 10066
= 9441 9735
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
= 9626 9743
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
+ 549 8388
= 10082 9752
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
* 1670 5
+ 720 10090
+ 542 6474
= 10091 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
* 720 148
+ 549 10100
= 10101 9752
imp 10102 89
all 10103
imp 10104 89
spec 10097 150 1882
* 549 150
+ 542 10107
* 549 25
+ 142 10109
= 10108 10110
spec 10103 25 1882
= 10101 1
+ 542 9776
+ 10114 8367
* 720 142
+ 549 10116
* 720 17
+ 10117 10118
= 10119 1
+ 394 9946
+ 10121 8367
+ 542 8843
+ 10123 10118
= 10124 1
+ 8368 9946
+ 542 10118
+ 10127 8843
= 10128 1
+ 9743 9946
+ 394 8388
+ 10131 8843
= 10132 1
+ 9925 142
+ 9804 10134
* 720 150
+ 394 10136
= 1 10137
= 10137 1
+ 9804 9925
+ 142 10140
* 5 720
* 127 720
+ 10142 10143
+ 394 10144
= 10145 1
+ 142 9925
+ 9804 10147
+ 394 10143
+ 10142 10149
+ 10142 1
= 10150 10151
spec 3288 9925 3289
refl 10148
law 10154
subst 10152 10147 10134 10153 10155
+ 394 10151
+ 10142 1454
= 10157 10158
+ 542 8
+ 5 6260
= 10160 10161
all 10162
spec 34 142 1882
spec 10163 9804 10164
spec 10159 9925 10165
subst 10146 10148 10135 10156 10166
= 10137 1454
= 10136 1
* 549 42
* 720 3060
= 10171 1
+ 6272 9946
+ 8388 8843
= 10174 1
+ 9804 9946
+ 10142 8843
= 10177 10151
* 1 720
= 6411 10179
spec 66 549 1882
spec 10180 17 10181
refl 10176
law 10183
subst 10178 9946 9925 10182 10184
+ 1 8843
= 10174 10186
spec 10180 1 10181
refl 10173
law 10189
subst 10187 6272 9804 10188 10190
subst 10175 10176 10140 10185 10191
* 720 8
+ 8388 6411
= 10193 10194
* 1670 8
+ 10090 6474
= 10196 10197
all 10198
spec 74 549 1882
spec 10199 1 10200
spec 10195 17 10201
subst 10172 10173 10140 10192 10202
= 10136 6411
spec 6753 1 6754
refl 10109
law 10206
subst 10204 25 42 10205 10207
subst 10169 10170 10140 10203 10208
refl 10110
law 10210
subst 10168 10109 10140 10209 10211
subst 10139 10141 10135 10167 10212
subst 10138 10110 10135 10213 10211
+ 9804 142
+ 10215 9925
+ 10142 394
+ 10217 10143
= 10218 1
+ 10217 1
= 10220 10158
* 17 1670
+ 10222 5
+ 10223 1
+ 10222 8
= 10224 10225
all 10226
spec 23 9804 1882
spec 10227 142 10228
spec 10221 9925 10229
subst 10219 10148 10135 10156 10230
+ 10215 9946
+ 10217 8843
= 10233 10220
refl 10232
law 10235
subst 10234 9946 9925 10182 10236
= 10132 10186
= 10131 1
+ 142 9804
spec 3288 9804 3289
= 10131 1454
refl 9743
law 10243
subst 10242 6272 9804 10188 10244
subst 10239 10240 10215 10241 10245
refl 10130
law 10247
subst 10238 9743 10215 10246 10248
subst 10133 10232 10216 10237 10249
subst 10133 10216 10135 10231 10250
subst 10133 10135 10110 10214 10251
= 10128 10186
refl 10126
law 10254
subst 10253 8368 9743 1882 10255
subst 10129 10130 10110 10252 10256
+ 9925 394
+ 9813 10258
= 1 10128
+ 9813 394
+ 10261 9925
* 17 720
+ 10263 542
+ 10264 10143
= 10265 1
+ 394 9925
+ 9813 10267
+ 542 10143
+ 10263 10269
+ 10263 1
= 10270 10271
+ 1 542
= 6260 10273
spec 15 394 1882
spec 10274 9925 10275
refl 10268
law 10277
subst 10272 10267 10258 10276 10278
+ 10264 1
+ 10263 6260
= 10280 10281
* 127 1670
+ 10283 5
+ 10284 1
+ 10283 8
= 10285 10286
all 10287
spec 23 9813 1882
spec 10288 394 10289
spec 10282 9925 10290
subst 10266 10268 10259 10279 10291
+ 10261 9946
+ 10264 8843
= 10294 10280
refl 10293
law 10296
subst 10295 9946 9925 10182 10297
= 10127 1
+ 394 9813
spec 10274 9813 10275
= 10127 6260
spec 10180 5 10181
refl 8368
law 10304
subst 10302 8367 9813 10303 10305
subst 10299 10300 10261 10301 10306
subst 10253 8368 10261 10307 10255
subst 10129 10293 10262 10298 10308
subst 10129 10262 10259 10292 10309
subst 10260 10126 10259 10310 10255
+ 10258 9813
+ 10143 542
+ 10313 10263
= 10314 1
+ 9925 10261
+ 10143 10271
+ 10143 1
+ 10263 10318
= 10317 10319
* 142 1670
+ 10321 8
+ 10321 1
+ 5 10323
= 10322 10324
all 10325
spec 34 9925 1882
spec 10326 9813 10327
spec 10320 394 10328
+ 9925 10300
+ 542 10263
+ 10143 10331
= 10332 10318
refl 10330
law 10334
subst 10333 10300 10261 10301 10335
+ 10313 1
+ 10143 6260
= 10337 10338
+ 10321 5
+ 10340 1
= 10341 10322
all 10342
spec 23 9925 1882
spec 10343 394 10344
spec 10339 9813 10345
subst 10315 10330 10316 10336 10346
subst 10315 10316 10259 10329 10347
+ 10258 8367
+ 10313 10118
= 10350 10337
refl 10349
law 10352
subst 10351 8367 9813 10303 10353
+ 1 10118
= 10124 10355
= 10123 1
= 10123 6260
refl 10121
law 10359
subst 10358 9946 9925 10182 10360
subst 10357 10267 10258 10276 10361
refl 10122
law 10363
subst 10356 10121 10258 10362 10364
subst 10125 10349 10312 10354 10365
subst 10125 10312 10259 10348 10366
subst 10125 10259 10126 10311 10367
subst 10125 10126 10110 10257 10368
= 10119 10355
refl 10115
law 10371
subst 10370 10114 10121 1882 10372
subst 10120 10122 10110 10369 10373
+ 9854 542
+ 9813 10375
= 1 10119
+ 10375 9813
* 142 720
+ 10379 549
+ 10380 10263
= 10381 1
+ 9813 542
+ 9854 10383
+ 10379 10271
+ 10379 1
+ 10263 10386
= 10385 10387
* 394 1670
+ 10389 8
+ 10389 1
+ 5 10391
= 10390 10392
all 10393
spec 34 9854 1882
spec 10394 9813 10395
spec 10388 542 10396
+ 542 9813
+ 9854 10398
+ 549 10263
+ 10379 10400
= 10401 10386
+ 1 549
= 5885 10403
spec 15 542 1882
spec 10404 9813 10405
refl 10399
law 10407
subst 10402 10398 10383 10406 10408
+ 10380 1
+ 10379 5885
= 10410 10411
+ 10389 5
+ 10413 1
= 10414 10390
all 10415
spec 23 9854 1882
spec 10416 542 10417
spec 10412 9813 10418
subst 10382 10399 10384 10409 10419
subst 10382 10384 10376 10397 10420
+ 10375 8367
+ 10380 10118
= 10423 10410
refl 10422
law 10425
subst 10424 8367 9813 10303 10426
= 10117 1
+ 542 9854
spec 10404 9854 10405
= 10117 5885
spec 10180 127 10181
refl 10114
law 10433
subst 10431 9776 9854 10432 10434
subst 10428 10429 10375 10430 10435
subst 10370 10114 10375 10436 10372
subst 10120 10422 10378 10427 10437
subst 10120 10378 10376 10421 10438
subst 10377 10115 10376 10439 10372
+ 9813 9854
+ 542 10441
+ 10263 10379
+ 549 10443
= 10444 1
+ 9813 10429
+ 549 10379
+ 10263 10447
= 10448 10271
refl 10446
law 10450
subst 10449 10429 10375 10430 10451
+ 549 10271
+ 10263 5885
= 10453 10454
+ 720 8
+ 5 5890
= 10456 10457
all 10458
spec 34 542 1882
spec 10459 9813 10460
spec 10455 9854 10461
subst 10445 10446 10376 10452 10462
= 10101 5885
= 10100 1
* 549 3060
* 720 3065
= 10467 1
+ 8367 9776
+ 10118 10116
= 10470 1
+ 9813 9776
+ 10263 10116
= 10473 10271
refl 10472
law 10475
subst 10474 9776 9854 10432 10476
+ 1 10116
= 10470 10478
refl 10469
law 10480
subst 10479 8367 9813 10303 10481
subst 10471 10472 10441 10477 10482
* 720 25
+ 10118 6411
= 10484 10485
spec 10199 5 10200
spec 10486 127 10487
subst 10468 10469 10441 10483 10488
= 10100 6411
refl 10107
law 10491
subst 10490 150 3060 3121 10492
subst 10465 10466 10441 10489 10493
refl 10108
law 10495
subst 10464 10107 10441 10494 10496
subst 10113 10442 10376 10463 10497
subst 10113 10376 10115 10440 10498
subst 10113 10115 10110 10374 10499
mp 10111 10112 10500
intro 10501
mp 10105 10106 10502
intro 10503
mp 10099 1882 10504
intro 10505
gen 10506
mp 9746 1882 10507
intro 10508
dne 10509
mp 10089 1882 10510
intro 10511
gen 10512
mp 9749 1882 10513
intro 10514
dne 10515
mp 10081 1882 10516
intro 10517
gen 10518
mp 916 1882 10519
intro 10520
dne 10521
mp 10074 1882 10522
intro 10523
gen 10524
mp 919 1882 10525
intro 10526
dne 10527
intro 10528
intro 10529
gen 10530
gen 10531
gen 10532
gen 10533
mp 942 10067 10534
intro 10535
+ 127 161
= 945 10537
imp 10538 89
all 10539
imp 10540 89
= 945 161
imp 10542 89
all 10543
imp 10544 89
= 912 3238
imp 10546 89
all 10547
imp 10548 89
= 912 142
imp 10550 89
all 10551
imp 10552 89
imp 10549 10553
imp 1276 10554
= 2327 18
imp 10556 89
all 10557
imp 10558 89
imp 10559 2331
imp 2335 10560
all 10561
spec 896 127 1882
spec 10562 17 10563
spec 10555 163 10564
= 163 163
spec 10543 5 1882
refl 163
law 10568
mp 10566 10567 10569
intro 10570
mp 10545 10565 10571
= 268 898
spec 10539 1 1882
= 1 10537
refl 898
law 10576
subst 10575 898 899 1882 10577
+ 0 943
= 1 10579
= 10579 1
+ 0 3227
spec 3 3227 1882
= 10579 2
refl 899
law 10585
subst 10584 268 3227 7900 10586
subst 10581 10582 3227 10583 10587
subst 10580 899 3227 10588 10586
subst 3829 3227 899 10589 7900
subst 3829 899 898 10578 10590
mp 10573 10574 10591
intro 10592
mp 10541 10572 10593
mp 970 1882 10594
intro 10595
gen 10596
mp 902 1882 10597
intro 10598
dne 10599
mp 272 1882 10600
intro 10601
gen 10602
mp 905 1882 10603
intro 10604
dne 10605
intro 10606
gen 10607
gen 10608
mp 909 10536 10609
intro 10610
+ 5 17
= 268 10612
imp 10613 89
all 10614
imp 10615 89
= 945 18
imp 10617 89
all 10618
imp 10619 89
imp 10620 1280
imp 1272 10621
= 912 18
imp 10623 89
all 10624
imp 10625 89
imp 10626 1276
imp 2324 10627
all 10628
spec 891 17 1882
spec 10629 1 10630
spec 10622 5 10631
mp 887 10632 1882
spec 3153 1 3154
subst 1280 8 13 10634 1882
mp 10616 10633 10635
intro 10636
intro 10637
gen 10638
gen 10639
gen 10640
mp 897 10611 10641
intro 10642
+ 127 17
= 945 10644
imp 10645 89
all 10646
+ 142 127
+ 10648 1
= 10649 142
imp 10650 89
all 10651
imp 10652 89
spec 102 142 1882
subst 2335 0 17 9323 10654
intro 10655
= 128 0
imp 10657 89
all 10658
imp 10659 89
spec 792 17 1882
+ 127 142
+ 10662 1
+ 0 142
= 10663 10664
imp 10665 89
all 10666
imp 10667 89
+ 0 5
= 3297 10669
imp 10670 89
all 10671
imp 10672 89
= 143 0
imp 10674 89
all 10675
imp 10676 89
imp 10673 10677
+ 505 1
= 10679 18
imp 10680 89
all 10681
imp 10682 89
imp 10683 1458
all 10684
spec 181 17 1882
spec 10685 0 10686
spec 10678 127 10687
= 10649 10664
imp 10689 89
all 10690
imp 10691 89
= 10663 10648
imp 10693 89
all 10694
imp 10695 89
+ 142 394
+ 10697 1
+ 394 142
= 10698 10699
imp 10700 89
all 10701
imp 10702 89
+ 10699 1
= 10704 5
imp 10705 89
all 10706
imp 10707 89
= 10698 5
imp 10709 89
all 10710
imp 10711 89
imp 10708 10712
imp 10703 10713
+ 0 127
+ 394 542
+ 10716 1
= 10717 17
imp 10718 89
all 10719
imp 10720 89
= 10717 5
imp 10722 89
all 10723
imp 10724 89
imp 123 10725
imp 10721 10726
all 10727
+ 17 127
spec 140 10729 1882
spec 10728 10644 10730
spec 10714 10715 10731
= 10729 10644
= 10662 1
imp 10734 10712
spec 125 10729 1882
spec 10735 10644 10736
= 1 10648
spec 3086 17 3087
refl 10644
law 10740
subst 10738 10644 10729 10739 10741
mp 10733 10737 10742
mp 10696 10732 10743
= 143 10664
imp 10745 89
all 10746
imp 10747 89
= 10704 394
imp 10749 89
all 10750
imp 10751 89
imp 2419 10708
imp 10752 10753
+ 542 394
+ 10755 1
= 10756 17
imp 10757 89
all 10758
imp 10759 89
= 10756 5
imp 10761 89
all 10762
imp 10763 89
imp 123 10764
imp 10760 10765
all 10766
spec 140 10644 1882
spec 10767 127 10768
spec 10754 10715 10769
mp 10653 10770 1882
= 127 10715
imp 3662 2419
spec 125 127 1882
spec 10773 10715 10774
= 1 10664
spec 3 127 1882
refl 10715
law 10778
subst 10776 10715 127 10777 10779
mp 10772 10775 10780
mp 10748 10771 10781
mp 10692 10744 10782
mp 10668 10688 10783
mp 10660 10661 10784
mp 818 10656 10785
intro 10786
= 8789 142
imp 10788 89
all 10789
imp 10790 89
= 10649 910
imp 10792 89
all 10793
imp 10794 89
= 10704 7612
imp 10796 89
all 10797
imp 10798 89
+ 7612 1
= 10800 5
imp 10801 89
all 10802
imp 10803 89
imp 10804 10708
imp 10799 10805
spec 10767 945 10768
spec 10806 127 10807
= 10644 945
= 10648 1
imp 10810 10708
spec 125 10644 1882
spec 10811 945 10812
= 1 910
refl 945
law 10815
subst 10814 945 10644 1882 10816
mp 10809 10813 10817
mp 10795 10808 10818
= 8581 142
imp 10820 89
all 10821
imp 10822 89
= 8789 7605
imp 10824 89
all 10825
imp 10826 89
* 542 127
= 10800 10828
imp 10829 89
all 10830
imp 10831 89
+ 10828 1
= 10833 5
imp 10834 89
all 10835
imp 10836 89
imp 10837 10804
imp 10832 10838
+ 9776 1
= 10840 17
imp 10841 89
all 10842
imp 10843 89
= 10840 5
imp 10845 89
all 10846
imp 10847 89
imp 123 10848
imp 10844 10849
all 10850
spec 140 945 1882
spec 10851 943 10852
spec 10839 127 10853
= 1454 394
imp 10855 89
all 10856
imp 10857 89
= 6260 542
imp 10859 89
all 10860
imp 10861 89
= 10800 7614
imp 10863 89
all 10864
imp 10865 89
imp 123 10866
imp 10862 10867
= 5885 549
imp 10869 89
all 10870
imp 10871 89
+ 9946 1
= 10873 8367
imp 10874 89
all 10875
imp 10876 89
imp 123 10877
imp 10872 10878
all 10879
+ 10118 1
= 10881 163
imp 10882 89
all 10883
imp 10884 89
imp 123 10885
imp 6420 10886
all 10887
all 10888
spec 172 142 1882
spec 10889 142 10890
spec 10880 1 10891
spec 10868 5 10892
spec 107 142 1882
mp 10858 10893 10894
imp 302 294
spec 221 5 1882
spec 10896 1 10897
mp 215 10898 1882
mp 219 10895 10899
mp 10827 10854 10900
= 943 127
= 7605 1
imp 10903 10837
spec 125 943 1882
spec 10904 127 10905
mp 10902 10906 1882
mp 10823 10901 10907
mp 10791 10819 10908
mp 10653 10787 10909
mp 7975 1882 10910
intro 10911
= 2327 142
imp 10913 89
all 10914
imp 10915 89
spec 10914 1 1882
= 8348 10648
+ 1 7614
= 10919 3085
= 7614 142
imp 10920 10921
+ 1 9946
= 10923 13
= 9946 5
imp 10924 10925
all 10926
spec 46 912 1882
spec 10927 127 10928
spec 10922 142 10929
= 9441 1
+ 7605 912
+ 10828 7614
= 10933 1
* 394 25
* 542 150
= 10936 1
= 10936 2327
refl 10935
law 10939
subst 10938 25 5 1882 10940
subst 10937 910 10648 1882 10941
= 1 10936
* 542 128
+ 10828 2327
= 10944 10945
* 549 8
+ 8367 6272
= 10947 10948
all 10949
spec 74 394 1882
spec 10950 17 10951
spec 10946 1 10952
subst 10943 10935 10932 10953 10940
subst 10934 10935 10648 10942 10954
= 9441 10919
= 1 10828
refl 7605
law 10958
subst 10957 7605 142 1882 10959
refl 8348
law 10961
subst 10956 142 7605 10960 10962
subst 10931 10932 10648 10955 10963
mp 10918 10930 10964
mp 7972 10917 10965
intro 10966
mp 10916 1882 10967
intro 10968
gen 10969
mp 122 1882 10970
intro 10971
dne 10972
mp 7975 1882 10973
intro 10974
mp 215 10912 10975
intro 10976
dne 10977
mp 7975 1882 10978
intro 10979
gen 10980
mp 10647 1882 10981
intro 10982
dne 10983
mp 1272 1882 10984
intro 10985
gen 10986
mp 271 1882 10987
intro 10988
dne 10989
intro 10990
intro 10991
gen 10992
gen 10993
gen 10994
mp 892 10643 10995
intro 10996
mp 863 1882 1882
intro 10998
intro 10999
mp 865 1882 11000
intro 11001
dne 11002
mp 298 1882 1882
intro 11004
intro 11005
mp 862 11003 11006
intro 11007
dne 11008
mp 298 1882 11009
mp 865 1882 9492
intro 11011
dne 11012
mp 446 1882 11013
imp 527 446
imp 398 11015
all 11016
imp 11017 89
imp 5407 11018
imp 11019 89
imp 11020 89
imp 5383 11021
mp 11020 1882 1882
intro 11023
intro 11024
mp 11022 1882 11025
intro 11026
dne 11027
mp 11017 1882 1882
intro 11029
intro 11030
mp 11019 11028 11031
intro 11032
dne 11033
spec 11016 1 11034
mp 527 11035 1882
mp 446 11036 1882
intro 11037
intro 11038
gen 11039
mp 869 11014 11040
intro 11041
mp 872 11010 11042
intro 11043
intro 11044
gen 11045
gen 11046
gen 11047
mp 879 10997 11048
intro 11049
imp 832 89
all 11051
imp 11052 89
imp 8573 89
all 11054
imp 11055 89
spec 11054 1 1882
imp 1012 8573
imp 1053 8604
all 11059
imp 8697 8630
all 11061
all 11062
spec 836 127 1882
spec 11063 17 11064
spec 11060 5 11065
spec 11058 1 11066
mp 808 11067 1882
mp 832 11057 11068
intro 11069
mp 11056 1882 11070
intro 11071
gen 11072
mp 810 1882 11073
intro 11074
dne 11075
mp 11053 1882 11076
intro 11077
gen 11078
mp 813 9229 11079
intro 11080
dne 11081
mp 855 1882 11082
intro 11083
= 5 5
imp 206 11085
+ 59 17
= 11087 17
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 201 11092
imp 11093 89
imp 259 11094
imp 11095 89
imp 11086 11096
imp 11097 89
spec 853 5 1882
intro 3183
mp 11086 1882 11100
mp 11095 11101 9292
intro 11102
mp 11098 11099 11103
intro 11104
mp 855 1882 11105
intro 11106
mp 207 11084 11107
intro 11108
dne 11109
gen 11110
gen 11111
mp 857 11050 11112
intro 11113
mp 820 1882 9327
mp 453 1882 9320
spec 823 5 1882
mp 807 1882 8712
intro 11118
dne 11119
mp 805 11117 11120
intro 11121
mp 825 11116 11122
intro 11123
intro 11124
mp 829 11115 11125
intro 11126
intro 11127
gen 11128
gen 11129
gen 11130
gen 11131
mp 837 11114 11132
intro 11133
spec 367 1 1882
mp 259 11135 1882
imp 8481 89
all 11137
imp 11138 89
imp 8494 89
all 11140
imp 11141 89
subst 839 5 208 1882 3183
= 7 183
imp 11144 89
all 11145
imp 11146 89
+ 1611 5
= 11148 142
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 11147 11153
imp 11154 89
imp 11155 89
all 11156
spec 330 1 1882
spec 329 17 11158
+ 2693 1
= 11160 394
imp 11161 89
imp 8121 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
= 7 593
imp 11171 89
all 11172
imp 11173 89
+ 598 1
= 11175 542
imp 11176 89
imp 11174 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
spec 11183 1 1882
imp 616 11150
imp 11187 89
spec 11165 5 1882
mp 616 1882 1882
mp 11149 11190 1882
intro 11191
mp 11188 11189 11192
intro 11193
mp 11167 11186 11194
intro 11195
mp 11185 1882 11196
intro 11197
gen 11198
mp 11151 1882 11199
intro 11200
dne 11201
intro 11202
mp 11152 1882 1882
intro 11204
intro 11205
mp 11154 1882 11206
intro 11207
dne 11208
mp 11152 11203 11209
intro 11210
mp 11147 1882 1882
intro 11212
intro 11213
mp 11154 1882 11214
intro 11215
dne 11216
mp 11147 11211 11217
intro 11218
mp 11155 11219 1882
mp 11170 1882 11220
intro 11221
gen 11222
mp 11157 11159 11223
intro 11224
dne 11225
subst 11142 208 5 11143 11226
mp 11139 1882 11227
intro 11228
gen 11229
mp 211 11136 11230
intro 11231
dne 11232
intro 11233
gen 11234
gen 11235
mp 817 11134 11236
intro 11237
mp 102 1882 7727
spec 92 1 1882
mp 92 1882 11240
intro 1882
intro 11242
gen 11243
mp 796 11241 11244
intro 11245
mp 799 11239 11246
intro 11247
gen 11248
mp 803 11238 11249
intro 11250
spec 229 1 1882
spec 228 0 11252
mp 791 11253 1882
mp 112 11254 9223
intro 11255
gen 11256
mp 793 11251 11257
intro 11258
= 51 1
imp 11260 89
imp 777 11261
spec 204 51 1882
spec 11262 1 11263
mp 777 1882 1882
intro 11265
intro 11266
mp 784 1882 11267
intro 11268
dne 11269
mp 777 11264 11270
subst 779 1 51 1882 1937
mp 11260 11271 11272
intro 11273
spec 770 1 1882
mp 768 11275 1882
mp 769 11274 11276
intro 11277
intro 11278
gen 11279
mp 788 11259 11280
intro 11281
spec 763 1 1882
spec 762 51 11283
mp 768 11284 1882
mp 97 11285 7424
intro 11286
gen 11287
mp 771 11282 11288
intro 11289
imp 294 1055
imp 136 11291
spec 229 5 1882
spec 11292 1 11293
imp 207 136
imp 887 11295
spec 753 5 1882
spec 11296 1 11297
mp 750 11298 1882
mp 207 11299 1882
mp 123 11294 11300
spec 753 1 1882
spec 752 5 11302
mp 298 11303 1882
mp 7451 11304 1882
mp 219 11301 11305
mp 119 1882 11306
intro 11307
subst 119 0 5 7721 1882
intro 11309
= 48 17
imp 11311 89
all 11312
imp 11313 89
spec 759 5 1882
subst 446 1 0 1882 1882
mp 11314 11315 11316
mp 838 11310 11317
subst 779 1 5 11318 1937
mp 119 1882 11319
intro 11320
mp 207 11308 11321
intro 11322
dne 11323
mp 119 1882 11324
intro 11325
subst 1055 0 1 1938 1882
intro 11327
subst 298 5 0 1882 1882
mp 758 1941 11329
mp 206 11328 11330
mp 119 1882 11331
intro 11332
mp 7451 11326 11333
intro 11334
dne 11335
intro 11336
intro 11337
gen 11338
gen 11339
mp 764 11290 11340
intro 11341
spec 49 1 1882
= 1 8729
refl 48
law 11345
subst 11344 48 5 1882 11346
subst 1055 48 0 11343 11347
mp 838 1882 11348
intro 11349
gen 11350
mp 757 1882 11351
intro 11352
dne 11353
intro 11354
gen 11355
mp 760 11342 11356
intro 11357
= 8474 17
imp 11359 89
all 11360
imp 11361 89
= 128 163
imp 11363 89
all 11364
imp 11365 89
= 143 161
imp 11367 89
all 11368
imp 11369 89
= 162 5
imp 11371 89
all 11372
imp 11373 89
imp 11374 665
imp 11370 11375
spec 5613 70 5614
spec 11376 5 11377
= 143 943
imp 11379 89
all 11380
imp 11381 89
imp 259 11382
spec 289 17 1882
spec 11383 1 11384
mp 259 11385 9228
mp 11366 11378 11386
imp 9699 11374
spec 125 70 1882
spec 11388 5 11389
mp 747 11390 1882
mp 11362 11387 11391
intro 11392
= 163 268
subst 11394 1 0 1882 7397
subst 9699 8514 0 8529 11395
subst 1055 70 0 11396 9712
mp 838 1882 11397
intro 11398
mp 207 11393 11399
mp 132 1882 11400
intro 11401
gen 11402
mp 749 1882 11403
intro 11404
dne 11405
intro 11406
intro 11407
gen 11408
gen 11409
mp 754 11358 11410
intro 11411
+ 394 17
+ 11413 1
= 11414 5
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 1642 11419
imp 11420 89
imp 11421 89
imp 259 11422
imp 11423 89
imp 11424 89
all 11425
+ 542 127
+ 11427 1
= 11428 5
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 301 11433
imp 11434 89
imp 11435 89
imp 259 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
spec 311 128 1882
spec 11441 5 11442
imp 1679 355
imp 1580 11444
all 11445
all 11446
imp 11447 89
imp 1754 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 729 680
imp 713 11457
all 11458
all 11459
imp 11460 89
all 11461
imp 1679 680
imp 1580 11463
all 11464
all 11465
imp 11466 89
all 11467
imp 11468 89
imp 9012 11469
imp 2261 11470
imp 259 11471
= 5885 5
imp 11473 89
all 11474
imp 11475 89
imp 4355 680
imp 541 11477
all 11478
all 11479
imp 11480 89
all 11481
imp 11482 89
imp 11476 11483
imp 301 11484
imp 259 11485
all 11486
= 2148 551
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 548 11492
imp 11493 89
imp 11494 680
imp 541 11495
all 11496
all 11497
imp 11498 89
all 11499
imp 11500 89
imp 5894 11501
imp 301 11502
imp 259 11503
all 11504
all 11505
spec 693 142 1882
spec 11506 127 11507
spec 11487 17 11508
spec 11472 1 11509
mp 259 11510 1882
mp 1642 11511 1882
= 1454 11413
imp 11513 89
all 11514
imp 11515 89
= 6260 11427
imp 11517 89
all 11518
imp 11519 89
imp 11432 9012
imp 11520 11521
imp 123 11476
imp 6280 11523
all 11524
spec 140 142 1882
spec 11525 3238 11526
spec 11522 1 11527
= 3238 3238
spec 11514 5 1882
refl 3238
law 11531
mp 11529 11530 11532
intro 11533
mp 11516 11528 11534
mp 11418 11535 1882
mp 2419 11512 11536
imp 4355 355
imp 1818 11538
all 11539
all 11540
imp 11541 89
imp 2836 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
= 592 3892
imp 11551 89
all 11552
imp 11553 89
* 1 3892
+ 11555 142
= 5 11556
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 11554 11561
imp 11562 89
= 142 3994
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 3992 11568
imp 11569 89
= 127 3994
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 3992 11575
imp 11576 89
imp 11570 11577
imp 1580 11578
all 11579
all 11580
imp 11581 89
imp 11563 11582
imp 11583 89
imp 11584 89
all 11585
imp 2258 446
imp 259 11587
all 11588
imp 2269 527
imp 259 11590
all 11591
* 1541 142
s 11593
= 184 11594
imp 11595 89
all 11596
imp 11597 89
* 1 11594
+ 11599 17
= 5 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 11598 11605
imp 11606 89
= 394 551
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 548 11612
imp 11613 89
imp 11614 565
imp 1818 11615
all 11616
all 11617
imp 11618 89
imp 11607 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 294 11624
imp 11592 11625
imp 523 11626
imp 294 398
imp 259 11628
all 11629
= 5 4883
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 4881 11635
imp 11636 89
= 542 722
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 719 11642
imp 11643 89
= 127 722
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 719 11649
imp 11650 89
imp 11644 11651
imp 541 11652
all 11653
all 11654
imp 11655 89
imp 11637 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 393 11661
imp 11630 11662
imp 389 11663
all 11664
spec 581 1 1882
spec 580 5 11666
spec 11665 127 11667
spec 11627 17 11668
mp 255 11669 1882
mp 11589 11670 1882
= 11428 17
imp 11672 89
all 11673
imp 11674 89
= 128 11427
imp 11676 89
all 11677
imp 11678 89
+ 549 142
= 143 11680
imp 11681 89
all 11682
imp 11683 89
+ 11680 1
= 11685 5
imp 11686 89
all 11687
imp 11688 89
imp 11689 665
imp 11684 11690
spec 5613 11413 5614
spec 11691 5 11692
+ 17 394
= 11694 11413
spec 11677 394 1882
spec 6753 394 6754
mp 11695 11696 11697
intro 11698
mp 11679 11693 11699
mp 11675 11700 1882
mp 132 11671 11701
= 6038 2096
imp 11703 89
all 11704
imp 11705 89
+ 2101 542
= 17 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11706 11712
imp 11713 89
imp 4378 355
imp 2090 11715
all 11716
all 11717
imp 11718 89
imp 11714 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
spec 11725 1 1882
imp 1679 11577
imp 1580 11729
all 11730
all 11731
imp 11732 89
imp 11563 11733
imp 11734 89
spec 11545 17 1882
mp 11563 1882 1882
= 394 4276
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 4275 11742
imp 11743 89
= 142 4276
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 4275 11749
imp 11750 89
imp 11744 11751
imp 2049 11752
= 394 722
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 719 11758
imp 11759 89
imp 11644 11760
imp 2090 11761
all 11762
spec 11763 5 1882
spec 11753 1 11764
mp 1580 11765 1882
= 7 2051
imp 11767 89
all 11768
imp 11769 89
+ 2057 5
= 2056 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11770 11776
imp 11777 89
imp 11778 11744
imp 2049 11779
imp 4378 11644
imp 2090 11781
all 11782
spec 11783 5 1882
spec 11780 1 11784
mp 1580 11785 1882
mp 1679 11786 1882
mp 11570 11766 11787
intro 11788
intro 11789
gen 11790
gen 11791
mp 11732 11737 11792
intro 11793
mp 11735 11736 11794
intro 11795
mp 11547 11728 11796
intro 11797
intro 11798
mp 11581 1882 1882
intro 11800
intro 11801
mp 11583 1882 11802
intro 11803
dne 11804
mp 11581 11799 11805
intro 11806
intro 11737
intro 11808
mp 11583 1882 11809
intro 11810
dne 11811
mp 11563 11807 11812
intro 11813
mp 11584 11814 1882
mp 11727 1882 11815
intro 11816
gen 11817
mp 11586 11702 11818
intro 11819
dne 11820
mp 11550 1882 11821
intro 11822
gen 11823
mp 11462 11537 11824
intro 11825
dne 11826
intro 11827
mp 11418 1882 1882
intro 11829
intro 11830
mp 11420 1882 11831
intro 11832
dne 11833
mp 11418 11828 11834
intro 11835
mp 1642 1882 1882
intro 11837
intro 11838
mp 11420 1882 11839
intro 11840
dne 11841
mp 1642 11836 11842
intro 11843
mp 11421 1882 1882
intro 11845
intro 11846
mp 11423 1882 11847
intro 11848
dne 11849
mp 11421 11844 11850
intro 11851
mp 259 1882 1882
intro 11853
intro 11854
mp 11423 1882 11855
intro 11856
dne 11857
mp 259 11852 11858
intro 11859
mp 11424 11860 1882
mp 11456 1882 11861
intro 11862
gen 11863
mp 11426 11443 11864
intro 11865
dne 11866
gen 11867
gen 11868
gen 11869
gen 11870
mp 746 11412 11871
intro 11872
imp 729 11577
imp 1098 11874
all 11875
all 11876
imp 11877 89
all 11878
imp 11879 89
imp 294 11880
all 11881
spec 11881 5 1882
mp 6259 11883 6840
intro 11884
= 184 591
imp 11886 89
all 11887
imp 11888 89
imp 11889 11874
all 11890
all 11891
imp 11892 89
all 11893
imp 11894 89
imp 453 11895
imp 11881 11896
all 11897
imp 1491 681
all 11899
all 11900
imp 11901 89
all 11902
imp 11903 89
imp 1895 11904
ind 11881
= 0 348
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 337 11911
imp 11912 89
imp 4001 11913
imp 1491 11914
all 11915
all 11916
spec 11902 0 1882
mp 11917 11918 5234
intro 11919
intro 11920
mp 11905 11906 11921
mp 294 1882 1882
imp 1679 565
imp 3793 11924
all 11925
all 11926
imp 11927 89
all 11928
imp 11929 89
imp 4355 11651
imp 1545 11931
all 11932
all 11933
imp 11934 89
all 11935
imp 11936 89
= 5 6850
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 6849 11942
imp 11943 89
imp 11760 11651
imp 713 11945
all 11946
all 11947
imp 11948 89
imp 11944 11949
imp 11950 89
imp 11951 89
all 11952
imp 2258 1165
imp 259 11954
all 11955
= 5 2038
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 2036 11961
imp 11962 89
= 542 1672
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 1669 11968
imp 11969 89
= 127 1672
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 1669 11975
imp 11976 89
imp 11970 11977
imp 1580 11978
all 11979
all 11980
imp 11981 89
imp 11963 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 2258 11987
imp 11956 11988
imp 2345 11989
imp 294 6331
imp 259 11991
all 11992
= 5 1338
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 1336 11998
imp 11999 89
= 549 4348
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 4346 12005
imp 12006 89
= 127 4348
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 4346 12012
imp 12013 89
imp 12007 12014
imp 541 12015
all 12016
all 12017
imp 12018 89
imp 12000 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 2269 12024
imp 11993 12025
imp 8208 12026
all 12027
= 720 551
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 548 12033
imp 12034 89
imp 12035 565
imp 541 12036
all 12037
all 12038
imp 12039 89
imp 537 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 294 12045
imp 530 12046
imp 523 12047
all 12048
all 12049
spec 581 5 1882
spec 12050 127 12051
spec 12028 17 12052
spec 11990 1 12053
mp 389 12054 1882
imp 5582 1165
imp 259 12056
spec 12057 1 1882
mp 259 12058 1882
imp 2419 123
imp 5271 12060
spec 140 1 1882
spec 139 127 12062
spec 12061 394 12063
mp 393 12064 1882
mp 6458 12065 1882
mp 2269 12059 12066
intro 12067
intro 12068
gen 12069
mp 401 12055 12070
= 5885 142
imp 12072 89
all 12073
imp 12074 89
imp 5894 123
imp 4497 12076
spec 139 542 12062
spec 12077 127 12078
= 8 720
imp 12080 89
all 12081
imp 12082 89
imp 6473 12083
= 8 1670
imp 12085 89
all 12086
imp 12087 89
imp 1679 12088
all 12089
= 8 2056
imp 12091 89
all 12092
imp 12093 89
imp 4855 12094
all 12095
all 12096
spec 586 542 1882
spec 12097 394 12098
spec 12090 17 12099
spec 12084 1 12100
mp 4283 12101 1882
mp 5582 12079 12102
mp 12075 12103 1882
mp 393 12071 12104
imp 4378 11977
imp 3430 12106
all 12107
all 12108
imp 12109 89
all 12110
imp 12111 89
spec 12110 1 1882
= 5 394
imp 12114 89
= 542 4966
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 4965 12120
imp 12121 89
= 142 4966
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 4965 12127
imp 12128 89
imp 12122 12129
imp 1975 12130
= 394 4348
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 4346 12136
imp 12137 89
imp 12007 12138
imp 1818 12139
all 12140
spec 12141 5 1882
spec 12131 1 12142
mp 713 12143 1882
= 7 2143
imp 12145 89
all 12146
imp 12147 89
+ 2149 5
= 2148 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 12148 12154
imp 12155 89
imp 12156 12122
imp 1975 12157
imp 4402 12007
imp 1818 12159
all 12160
spec 12161 5 1882
spec 12158 1 12162
mp 713 12163 1882
mp 4355 12164 1882
mp 11760 12144 12165
intro 12166
spec 4499 394 4500
spec 4506 394 4507
mp 1545 12169 1882
mp 8113 12168 12170
mp 12115 12171 1882
mp 713 12167 12172
mp 11651 1882 12173
intro 12174
* 6 720
s 12176
= 184 12177
imp 12178 89
all 12179
imp 12180 89
* 1 12177
+ 12182 17
= 142 12183
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 12181 12188
imp 12189 89
subst 839 5 394 1882 3183
* 1541 1670
s 12192
= 7 12193
imp 12194 89
all 12195
imp 12196 89
* 1 12193
+ 12198 5
= 2056 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12197 12204
imp 12205 89
* 2094 720
s 12207
= 7 12208
imp 12209 89
all 12210
imp 12211 89
* 1 12208
+ 12213 5
= 142 12214
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 12212 12219
imp 12220 89
= 592 12193
imp 12222 89
all 12223
imp 12224 89
+ 12198 142
= 2056 12226
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
imp 12225 12231
imp 12232 89
* 2094 2056
s 12234
= 2595 12235
imp 12236 89
all 12237
imp 12238 89
* 1 12235
+ 12240 394
= 2148 12241
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 12239 12246
imp 12247 89
= 7 12235
imp 12249 89
all 12250
imp 12251 89
+ 12240 5
= 2148 12253
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 12252 12258
imp 12259 89
imp 12260 3662
imp 12248 12261
* 2386 2148
s 12263
= 184 12264
imp 12265 89
all 12266
imp 12267 89
* 1 12264
+ 12269 17
= 2198 12270
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 12268 12275
imp 12276 89
= 7 12264
imp 12278 89
all 12279
imp 12280 89
+ 12269 5
= 2198 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12281 12287
imp 12288 89
imp 12289 119
imp 12277 12290
all 12291
* 313 2198
s 12293
= 184 12294
imp 12295 89
all 12296
imp 12297 89
* 1 12294
+ 12299 17
= 4433 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12298 12305
imp 12306 89
= 7 12294
imp 12308 89
all 12309
imp 12310 89
+ 12299 5
= 4433 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 12311 12317
imp 12318 89
imp 12319 119
imp 12307 12320
all 12321
all 12322
= 4454 492
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 490 12328
imp 12329 89
= 4454 647
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 646 12335
imp 12336 89
imp 12337 119
imp 12330 12338
all 12339
all 12340
all 12341
spec 660 1670 1882
spec 12342 720 12343
spec 12323 394 12344
spec 12292 127 12345
spec 12262 1 12346
mp 12233 12347 1882
mp 12206 12348 1882
subst 12221 127 1 12349 1882
intro 12350
* 6 2056
s 12352
= 184 12353
imp 12354 89
all 12355
imp 12356 89
* 1 12353
+ 12358 17
= 2148 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12357 12364
imp 12365 89
refl 394
law 12367
subst 6332 394 5 12191 12368
subst 12366 5 394 12369 1882
mp 12206 12351 12370
subst 12190 394 5 12191 12371
mp 11651 1882 12372
intro 12373
mp 12115 12175 12374
intro 12375
dne 12376
intro 12377
intro 12378
gen 12379
gen 12380
mp 11934 12113 12381
intro 12382
intro 12383
mp 11948 1882 1882
intro 12385
intro 12386
mp 11950 1882 12387
intro 12388
dne 12389
mp 11948 12384 12390
intro 12391
mp 11944 1882 1882
intro 12393
intro 12394
mp 11950 1882 12395
intro 12396
dne 12397
mp 11944 12392 12398
intro 12399
mp 11951 12400 1882
mp 12112 1882 12401
intro 12402
gen 12403
mp 11953 12105 12404
intro 12405
dne 12406
mp 11937 1882 12407
intro 12408
gen 12409
mp 6389 6406 12410
intro 12411
dne 12412
mp 11930 1882 12413
intro 12414
gen 12415
mp 11879 11923 12416
intro 12417
dne 12418
intro 12419
= 25 183
imp 12421 89
all 12422
imp 12423 89
imp 201 123
imp 12424 12425
spec 139 208 12062
spec 12426 17 12427
spec 117 1 1882
mp 117 12428 12429
mp 453 12430 1882
mp 294 12420 12431
intro 12432
intro 12433
gen 12434
mp 11898 11922 12435
mp 11882 11885 12436
intro 12437
intro 12438
intro 12439
gen 12440
gen 12441
gen 12442
gen 12443
mp 694 11873 12444
intro 12445
+ 500 5
= 12447 394
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 646 12452
imp 12453 89
+ 500 17
= 12455 394
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 490 12460
imp 12461 89
* 1958 1
+ 12463 127
= 12464 542
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 1962 12469
imp 12470 89
+ 12463 5
= 12472 542
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 5257 12477
imp 12478 89
imp 12479 1055
imp 12471 12480
* 2032 1
+ 12482 17
= 12483 549
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
imp 2036 12488
imp 12489 89
= 7 2032
imp 12491 89
all 12492
imp 12493 89
+ 12482 5
= 12495 549
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 12494 12500
imp 12501 89
imp 12502 119
imp 12490 12503
all 12504
= 617 720
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 616 12510
imp 12511 89
= 319 720
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 317 12517
imp 12518 89
imp 12519 119
imp 12512 12520
all 12521
all 12522
spec 636 142 1882
spec 12523 332 12524
spec 12505 5 12525
spec 12481 1 12526
imp 5265 12479
* 544 1
+ 12529 5
= 12530 549
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 548 12535
imp 12536 89
imp 558 12537
all 12538
= 720 348
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 337 12544
imp 12545 89
= 339 720
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 337 12551
imp 12552 89
imp 12546 12553
all 12554
all 12555
spec 641 142 1882
spec 12556 127 12557
spec 12539 17 12558
spec 12528 5 12559
mp 499 12560 1882
mp 12462 12527 12561
spec 12528 1 12559
mp 654 12563 1882
mp 12454 12562 12564
intro 12565
intro 12566
gen 12567
gen 12568
gen 12569
gen 12570
gen 12571
mp 661 12446 12572
intro 12573
mp 337 1882 1882
intro 12575
intro 12576
mp 354 1882 12577
intro 12578
dne 12579
mp 337 1882 12580
mp 352 1882 1882
intro 12582
intro 12583
mp 354 1882 12584
intro 12585
dne 12586
spec 12457 1 1882
* 458 5
+ 12589 17
= 12590 1
subst 1396 142 348 1882 9133
= 12590 42
= 500 491
spec 66 333 1882
spec 12594 1 12595
refl 339
law 12597
subst 12593 338 347 12596 12598
subst 12591 348 142 12592 12599
mp 340 12588 12600
intro 12601
mp 12459 1882 12602
intro 12603
gen 12604
mp 351 12587 12605
intro 12606
dne 12607
mp 343 12581 12608
intro 12609
intro 12610
gen 12611
gen 12612
gen 12613
gen 12614
mp 642 12574 12615
intro 12616
imp 603 89
all 12618
+ 598 17
= 599 12620
= 3085 6752
= 142 127
imp 12622 12623
spec 9126 17 9127
spec 12624 598 12625
+ 3663 142
= 12627 1
= 542 1
+ 3649 127
+ 3663 127
= 12630 12631
= 695 593
imp 12633 89
all 12634
imp 12635 89
= 592 1541
imp 12637 89
all 12638
imp 12639 89
+ 1584 127
= 12641 542
+ 3649 142
= 12643 542
imp 12644 219
imp 12642 12645
imp 12640 12646
= 2595 2094
imp 12648 89
all 12649
imp 12650 89
+ 1822 142
= 12652 549
+ 5426 394
= 12654 549
imp 12655 219
imp 12653 12656
imp 12651 12657
all 12658
= 6038 2386
imp 12660 89
all 12661
imp 12662 89
+ 2095 394
= 12664 720
+ 5446 17
= 12666 720
imp 12667 219
imp 12665 12668
imp 12663 12669
all 12670
all 12671
= 592 2427
imp 12673 89
all 12674
imp 12675 89
+ 2387 127
= 12677 1670
* 2386 1
+ 12679 17
= 12680 1670
imp 12681 219
imp 12678 12682
imp 12676 12683
all 12684
all 12685
all 12686
all 9057
spec 611 394 1882
spec 12688 142 12689
spec 12687 17 12690
spec 12672 127 12691
spec 12659 1 12692
spec 12647 5 12693
mp 12636 12694 1882
mp 603 12695 1882
mp 600 12696 1882
mp 123 11294 12697
= 2595 1541
imp 12699 89
all 12700
imp 12701 89
= 12627 542
= 12630 542
imp 12704 294
imp 12703 12705
imp 12702 12706
= 6038 2094
imp 12708 89
all 12709
imp 12710 89
+ 1822 394
= 12712 549
+ 5426 142
= 12714 549
imp 12715 219
imp 12713 12716
imp 12711 12717
all 12718
= 4567 2386
imp 12720 89
all 12721
imp 12722 89
+ 2095 542
= 12724 720
imp 12725 12668
imp 12723 12726
all 12727
all 12728
spec 12687 127 12690
spec 12729 17 12730
spec 12719 5 12731
spec 12707 1 12732
mp 597 12733 1882
mp 600 12734 1882
mp 603 12735 1882
mp 219 12698 12736
subst 839 5 1 12737 3183
subst 779 1 5 12738 1937
refl 12620
law 12740
subst 12632 5 1 12739 12741
= 1 12641
refl 602
law 12744
subst 12743 602 394 1882 12745
subst 12629 602 12620 12742 12746
subst 12628 394 12620 12747 1882
mp 12621 12626 12748
mp 3661 1882 12749
intro 12750
gen 12751
mp 12619 1882 12752
intro 12753
dne 12754
mp 37 1882 12755
intro 12756
gen 12757
mp 620 1882 12758
intro 12759
dne 12760
intro 12761
mp 628 1882 1882
intro 12763
intro 12764
mp 630 1882 12765
intro 12766
dne 12767
mp 628 12762 12768
intro 12769
mp 317 1882 1882
intro 12771
intro 12772
mp 630 1882 12773
intro 12774
dne 12775
mp 317 12770 12776
intro 12777
mp 631 12778 1882
intro 12779
mp 621 1882 1882
intro 12781
intro 12782
mp 623 1882 12783
intro 12784
dne 12785
mp 621 12780 12786
intro 12787
intro 11190
intro 12789
mp 623 1882 12790
intro 12791
dne 12792
mp 616 12788 12793
intro 12794
mp 624 12795 1882
intro 12796
intro 12797
gen 12798
gen 12799
gen 12800
gen 12801
mp 637 12617 12802
intro 12803
s 12627
+ 12805 1
= 12806 12627
imp 12807 89
all 12808
imp 12809 89
spec 196 599 1882
+ 12641 1
= 12812 12627
imp 12813 89
all 12814
imp 12815 89
= 12806 12641
imp 12817 89
all 12818
imp 12819 89
+ 6043 394
s 12821
+ 12822 1
* 1541 17
+ 12824 142
= 12823 12825
imp 12826 89
all 12827
imp 12828 89
+ 12825 1
= 12830 5
imp 12831 89
all 12832
imp 12833 89
= 12823 5
imp 12835 89
all 12836
imp 12837 89
imp 12834 12838
imp 12829 12839
* 2094 142
+ 12841 542
s 12842
+ 12843 1
= 12844 17
imp 12845 89
all 12846
imp 12847 89
= 12844 5
imp 12849 89
all 12850
imp 12851 89
imp 123 12852
imp 12848 12853
all 12854
s 599
spec 140 12856 1882
spec 12855 602 12857
spec 12840 599 12858
+ 3663 593
+ 12860 1
= 12861 12641
imp 12862 89
all 12863
imp 12864 89
= 12806 12860
imp 12866 89
all 12867
imp 12868 89
+ 6043 1541
= 12823 12870
imp 12871 89
all 12872
imp 12873 89
+ 12870 1
= 12875 5
imp 12876 89
all 12877
imp 12878 89
imp 12879 12838
imp 12874 12880
+ 598 591
spec 12855 12882 12857
spec 12881 602 12883
+ 3663 591
+ 12885 1
= 12886 12860
imp 12887 89
all 12888
imp 12889 89
= 12806 12885
imp 12891 89
all 12892
imp 12893 89
+ 6043 593
= 12823 12895
imp 12896 89
all 12897
imp 12898 89
+ 12895 1
= 12900 5
imp 12901 89
all 12902
imp 12903 89
imp 12904 12838
imp 12899 12905
+ 598 313
spec 12855 12907 12857
spec 12906 12882 12908
= 12856 12907
= 12805 1
imp 12911 12838
spec 125 12856 1882
spec 12912 12907 12913
= 1 12885
addS 598 127
law 12916
refl 12907
law 12918
subst 12915 12907 12856 12917 12919
mp 12910 12914 12920
mp 12894 12909 12921
+ 3663 1
= 12923 3663
imp 12924 89
all 12925
imp 12926 89
+ 6043 1
= 12928 6043
imp 12929 89
all 12930
imp 12931 89
+ 6043 5
= 12900 12933
imp 12934 89
all 12935
imp 12936 89
imp 7025 12937
imp 12932 12938
+ 12841 1
= 12940 12841
imp 12941 89
all 12942
imp 12943 89
+ 12841 17
+ 12945 1
+ 12841 5
= 12946 12947
imp 12948 89
all 12949
imp 12950 89
imp 123 12951
imp 12944 12952
all 12953
+ 4669 1
= 12955 127
imp 12956 89
all 12957
imp 12958 89
+ 4669 17
+ 12960 1
= 12961 150
imp 12962 89
all 12963
imp 12964 89
imp 123 12965
imp 12959 12966
all 12967
all 12968
spec 159 598 1882
spec 12969 598 12970
spec 12954 313 12971
spec 12939 591 12972
spec 107 598 1882
mp 12927 12973 12974
mp 597 12975 1882
mp 12890 12922 12976
mp 12869 12884 12977
+ 1584 1
= 12979 12641
imp 12980 89
all 12981
imp 12982 89
= 12861 1584
imp 12984 89
all 12985
imp 12986 89
= 12875 12824
imp 12988 89
all 12989
imp 12990 89
+ 12824 1
= 12992 5
imp 12993 89
all 12994
imp 12995 89
imp 12996 12879
imp 12991 12997
+ 12841 2094
+ 12999 1
= 13000 17
imp 13001 89
all 13002
imp 13003 89
= 13000 5
imp 13005 89
all 13006
imp 13007 89
imp 123 13008
imp 13004 13009
all 13010
spec 140 12882 1882
spec 13011 601 13012
spec 12998 602 13013
* 593 183
+ 13015 1
= 13016 1584
imp 13017 89
all 13018
imp 13019 89
= 12861 13015
imp 13021 89
all 13022
imp 13023 89
* 1541 313
= 12875 13025
imp 13026 89
all 13027
imp 13028 89
+ 13025 1
= 13030 5
imp 13031 89
all 13032
imp 13033 89
imp 13034 12879
imp 13029 13035
* 591 6
spec 13011 13037 13012
spec 13036 601 13038
= 12882 13037
= 12860 1
imp 13041 12879
spec 125 12882 1882
spec 13042 13037 13043
= 1 13015
mulS 591 5
law 13046
refl 13037
law 13048
subst 13045 13037 12882 13047 13049
mp 13040 13044 13050
mp 13024 13039 13051
= 13030 1822
imp 13053 89
all 13054
imp 13055 89
imp 4258 13056
imp 6042 13057
= 4567 2094
imp 13059 89
all 13060
imp 13061 89
* 2094 17
+ 13063 1
= 13064 2095
imp 13065 89
all 13066
imp 13067 89
imp 123 13068
imp 13062 13069
all 13070
= 4580 127
imp 13072 89
all 13073
imp 13074 89
* 2386 17
+ 13076 1
= 13077 163
imp 13078 89
all 13079
imp 13080 89
imp 123 13081
imp 13075 13082
all 13083
all 13084
spec 172 591 1882
spec 13085 591 13086
spec 13071 6 13087
spec 13058 1 13088
mp 6037 13089 6077
mp 201 13090 1882
mp 13020 13052 13091
mp 12987 13014 13092
= 602 602
spec 12981 17 1882
mp 13094 13095 12745
intro 13096
mp 12983 13093 13097
mp 12865 12978 13098
mp 12820 12859 13099
= 602 599
= 12641 1
imp 13102 12834
spec 125 602 1882
spec 13103 599 13104
= 1 12627
refl 599
law 13107
subst 13106 599 394 1882 13108
subst 13102 394 599 13109 1882
mp 13101 13105 13110
mp 12816 13100 13111
mp 12810 12811 13112
intro 13113
imp 219 89
spec 589 1 1882
spec 588 5 13116
mp 13115 13117 1882
mp 201 13114 13118
intro 13119
dne 13120
intro 13121
intro 13122
intro 13123
gen 13124
gen 13125
gen 13126
gen 13127
gen 13128
gen 13129
mp 612 12804 13130
intro 13131
imp 779 89
spec 225 1 1882
spec 224 5 13134
mp 219 13135 10899
imp 1055 136
spec 125 5 1882
spec 13137 1 13138
subst 779 1 5 1882 1937
mp 119 13139 13140
mp 123 1882 13141
intro 13142
mp 13133 13136 13143
intro 13144
gen 13145
gen 13146
mp 590 13132 13147
intro 13148
+ 5 347
= 13150 142
spec 5269 347 1882
* 5 458
+ 17 13153
= 13154 1
spec 3153 347 3154
subst 13155 348 142 12592 13156
mp 13151 13152 13157
intro 13158
mp 5271 1882 13159
intro 13160
gen 13161
mp 351 12587 13162
intro 13163
dne 13164
intro 13165
gen 13166
gen 13167
gen 13168
gen 13169
mp 587 13149 13170
intro 13171
s 9081
* 13173 1
* 1958 17
s 13175
= 13174 13176
imp 13177 89
all 13178
imp 13179 89
imp 1007 13180
all 13181
imp 13182 89
all 13183
imp 219 398
imp 259 13185
all 13186
* 6 542
s 13188
* 13189 1
* 1419 17
s 13191
= 13190 13192
imp 13193 89
all 13194
imp 13195 89
imp 453 13196
all 13197
imp 13198 89
all 13199
imp 13200 89
imp 13187 13201
imp 389 13202
spec 472 17 1882
spec 13203 5 13204
mp 523 13205 1882
mp 530 13206 1882
= 5 1964
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 1962 13212
imp 13213 89
imp 729 11651
imp 713 13215
all 13216
all 13217
imp 13218 89
imp 13214 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
s 12589
* 457 394
+ 13226 17
* 13225 13227
+ 394 13228
= 13229 492
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 490 13234
imp 13235 89
* 2032 127
s 13237
* 2031 549
+ 13239 142
* 13238 13240
+ 549 13241
= 13242 551
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
imp 548 13247
imp 13248 89
imp 558 13249
imp 541 13250
all 13251
all 13252
imp 13253 89
imp 13236 13254
imp 13255 89
s 338
* 332 142
+ 13258 5
* 13257 13259
+ 142 13260
spec 13222 13261 1882
= 25 457
imp 13263 89
all 13264
imp 13265 89
imp 136 4505
spec 190 5 1882
spec 13267 332 13268
= 143 457
imp 13270 89
all 13271
imp 13272 89
imp 2419 136
imp 6454 13274
= 143 17
imp 13276 89
all 13277
imp 13278 89
imp 123 665
imp 13279 13280
all 13281
spec 140 5 1882
spec 13282 127 13283
spec 13275 332 13284
mp 6271 13285 1882
+ 1312 1
= 13287 457
imp 13288 89
all 13289
imp 13290 89
= 143 1312
imp 13292 89
all 13293
imp 13294 89
= 1454 1942
imp 13296 89
all 13297
imp 13298 89
+ 1942 1
= 13300 5
imp 13301 89
all 13302
imp 13303 89
imp 13304 2419
imp 13299 13305
= 6260 17
imp 13307 89
all 13308
imp 13309 89
imp 123 9012
imp 13310 13311
all 13312
spec 140 127 1882
spec 13313 1403 13314
spec 13306 332 13315
= 127 1403
spec 10773 1403 10774
= 1 1312
spec 56 127 1882
refl 1403
law 13321
subst 13319 1403 127 13320 13322
mp 13317 13318 13323
mp 13295 13316 13324
= 13300 598
imp 13326 89
all 13327
imp 13328 89
imp 2419 13329
imp 5678 13330
= 246 593
imp 13332 89
all 13333
imp 13334 89
+ 4183 1
= 13336 1584
imp 13337 89
all 13338
imp 13339 89
imp 123 13340
imp 13335 13341
all 13342
= 13336 163
imp 13344 89
all 13345
imp 13346 89
imp 123 13347
imp 523 13348
all 13349
all 13350
spec 172 51 1882
spec 13351 183 13352
spec 13343 127 13353
spec 13331 127 13354
mp 5578 13355 5586
spec 107 127 1882
mp 5253 13356 13357
mp 13291 13325 13358
mp 13273 13286 13359
mp 13266 13269 13360
mp 490 1882 13361
* 1 13259
+ 13363 142
* 13364 333
+ 13365 5
= 13261 13366
spec 13231 13364 1882
s 500
* 13369 13227
+ 394 13370
* 1 13227
+ 13372 394
* 13373 458
+ 13374 17
= 13371 13375
s 12463
* 1957 542
+ 13378 5
* 13377 13379
+ 542 13380
* 1 13379
+ 13382 542
* 13383 1958
+ 13384 5
= 13381 13385
all 13386
s 12482
* 2031 17
+ 13389 5
* 13388 13390
+ 17 13391
* 1 13390
+ 13393 17
* 13394 2032
+ 13395 5
= 13392 13396
all 13397
all 13398
spec 485 332 1882
spec 13399 142 13400
spec 13387 5 13401
spec 13376 1 13402
mp 13367 13368 13403
intro 13404
mp 13233 13362 13405
intro 13406
mp 13236 1882 13407
= 12529 13241
imp 13409 89
all 13410
imp 13411 89
* 1332 1
= 13413 5
imp 13414 89
all 13415
imp 13416 89
+ 720 5
= 13418 1338
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 1336 13423
imp 13424 89
imp 13417 13425
imp 1345 13426
+ 13378 127
* 13176 13428
* 4864 1
= 13430 5
imp 13431 89
all 13432
imp 13433 89
+ 1670 5
= 13435 5487
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 5486 13440
imp 13441 89
imp 13434 13442
imp 5494 13443
all 13444
* 2051 1
= 13446 5
imp 13447 89
all 13448
imp 13449 89
+ 2056 5
= 13451 2058
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 2055 13456
imp 13457 89
imp 13450 13458
imp 2065 13459
all 13460
all 13461
= 2148 492
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 490 13467
imp 13468 89
+ 2148 5
= 13470 492
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 490 13475
imp 13476 89
imp 504 13477
imp 13469 13478
all 13479
all 13480
all 13481
spec 518 542 1882
spec 13482 394 13483
spec 13462 5 13484
spec 13445 1 13485
spec 13427 13429 13486
mp 558 13487 1882
= 12529 13238
imp 13489 89
all 13490
imp 13491 89
* 1541 549
s 13493
* 13494 142
s 13495
= 13413 13496
imp 13497 89
all 13498
imp 13499 89
* 13496 5
= 13413 13501
imp 13502 89
all 13503
imp 13504 89
imp 13500 13505
= 13430 17
imp 13507 89
all 13508
imp 13509 89
= 13430 69
imp 13511 89
all 13512
imp 13513 89
imp 13510 13514
all 13515
spec 279 13173 1882
spec 13516 13176 13517
spec 13506 13428 13518
* 6 549
s 13520
* 13521 1
= 13522 13496
imp 13523 89
all 13524
imp 13525 89
imp 8580 13526
spec 13527 5 1882
mp 541 13528 1882
mp 13492 13519 13529
mp 13412 13488 13530
intro 13531
intro 13532
gen 13533
gen 13534
mp 13253 13408 13535
intro 13536
mp 13256 13262 13537
intro 13538
mp 13224 1882 13539
intro 13540
gen 13541
mp 13184 13207 13542
intro 13543
dne 13544
intro 13545
intro 13546
intro 13547
gen 13548
gen 13549
gen 13550
gen 13551
mp 582 13172 13552
intro 13553
mp 490 1882 1882
intro 13555
intro 13556
mp 498 1882 13557
intro 13558
dne 13559
mp 490 1882 13560
mp 496 1882 1882
intro 13562
intro 13563
mp 498 1882 13564
intro 13565
dne 13566
+ 542 17
= 13568 1964
imp 13569 89
all 13570
imp 13571 89
= 12463 17
imp 13573 89
all 13574
+ 2037 142
= 2489 13576
imp 13577 89
all 13578
imp 13579 89
* 8 1958
+ 13581 127
= 13568 13582
spec 13578 8 1882
* 18 2032
+ 13585 142
= 6752 13586
* 5 1958
+ 13588 127
= 1 549
refl 542
law 13591
subst 13590 542 13589 1882 13592
* 17 2032
+ 13594 142
+ 13595 1
= 13596 13586
* 2032 5
= 1 13598
refl 12463
law 13600
subst 13599 12463 17 1882 13601
subst 819 17 12463 13602 3672
+ 13595 13598
= 13604 1
* 1 7541
* 5 7541
* 5 394
+ 13608 127
+ 13607 13609
+ 5 13610
+ 3218 13611
+ 13606 13612
+ 1 13613
= 1 13586
= 13586 1
+ 13607 13608
+ 5 13617
+ 3218 13618
+ 13606 13619
+ 1 13620
+ 13621 127
* 5 7600
* 17 7600
+ 13624 9787
+ 17 13625
+ 9923 13626
+ 13623 13627
+ 5 13628
+ 13629 142
= 13630 1
+ 13620 127
+ 1 13632
+ 13628 142
+ 5 13634
= 13635 8
= 13634 1
+ 13619 127
+ 13606 13638
+ 13627 142
+ 13623 13640
+ 13623 1
= 13641 13642
= 13640 1
+ 13618 127
+ 3218 13645
+ 13626 142
+ 9923 13647
+ 9923 1
= 13648 13649
= 13647 1
+ 13617 127
+ 5 13652
+ 13625 142
+ 17 13654
= 13655 25
+ 13625 1
+ 9787 1
+ 13624 13658
= 13657 13659
* 542 549
* 127 13661
+ 13662 5
+ 13663 1
+ 13662 8
= 13664 13665
all 13666
spec 23 13607 1882
spec 13667 13608 13668
spec 13660 127 13669
refl 13653
law 13671
subst 13656 13652 13610 13670 13672
+ 13626 1
+ 17 13657
= 13674 13675
spec 3096 13617 3097
spec 13676 127 13677
subst 13651 13653 13611 13673 13678
refl 13646
law 13680
subst 13650 13645 13611 13679 13681
+ 13627 1
+ 9923 13674
= 13683 13684
+ 9925 5
+ 13686 1
+ 9925 8
= 13687 13688
all 13689
spec 23 3218 1882
spec 13690 13618 13691
spec 13685 127 13692
subst 13644 13646 13612 13682 13693
refl 13639
law 13695
subst 13643 13638 13612 13694 13696
+ 13628 1
+ 13623 13683
= 13698 13699
* 17 13661
+ 13701 5
+ 13702 1
+ 13701 8
= 13703 13704
all 13705
spec 23 13606 1882
spec 13706 13619 13707
spec 13700 127 13708
subst 13637 13639 13613 13697 13709
refl 13633
law 13711
subst 13636 13632 13613 13710 13712
+ 13629 1
+ 5 13698
= 13714 13715
spec 23 1 1882
spec 22 13620 13717
spec 13716 127 13718
subst 13631 13633 13614 13713 13719
= 13586 3085
= 13585 1
+ 7541 394
+ 51 13723
* 13 13724
+ 7600 542
+ 51 13726
* 10612 13727
= 13728 1
+ 13606 3218
+ 1 13730
+ 13731 13618
+ 13623 9923
+ 5 13733
+ 13734 13626
= 13735 1
+ 13730 13618
+ 1 13737
+ 13733 13626
+ 5 13739
= 13740 8
+ 13733 1
+ 13623 13649
= 13742 13743
spec 13706 3218 13707
spec 13744 13618 13745
refl 13738
law 13747
subst 13741 13737 13620 13746 13748
+ 13734 1
+ 5 13742
= 13750 13751
spec 22 13730 13717
spec 13752 13618 13753
subst 13736 13738 13621 13749 13754
* 1 13724
* 5 13724
+ 13756 13757
* 5 13727
* 17 13727
+ 13759 13760
= 13761 1
+ 13731 13757
+ 13734 13760
= 13764 13750
= 13760 1
* 5 13723
+ 3338 13767
* 17 13726
+ 7309 13769
= 13770 1
+ 5 13767
+ 17 13769
= 13773 25
+ 7600 1
* 17 13775
+ 13624 70
= 13776 13777
* 127 8
+ 163 268
= 13779 13780
all 13781
spec 74 5 1882
spec 13782 7541 13783
spec 13778 394 13784
refl 13772
law 13786
subst 13774 13767 13617 13785 13787
+ 1 13769
= 13770 13789
spec 53 5 1882
refl 13768
law 13792
subst 13790 3338 5 13791 13793
subst 13771 13772 13618 13788 13794
* 17 246
+ 7309 70
= 13796 13797
spec 13782 51 13783
spec 13798 13723 13799
subst 13766 13768 13618 13795 13800
refl 13763
law 13802
subst 13765 13757 13618 13801 13803
+ 1 13760
= 13761 13805
= 13759 1
* 1 13723
+ 52 13808
* 5 13726
+ 3338 13810
= 13811 1
+ 1 13808
+ 5 13810
= 13814 8
* 5 13775
+ 13623 59
= 13816 13817
spec 73 7541 3348
spec 13818 394 13819
refl 13813
law 13821
subst 13815 13808 13730 13820 13822
+ 1 13810
= 13811 13824
refl 13809
law 13826
subst 13825 52 1 3356 13827
subst 13812 13813 13731 13823 13828
spec 3363 13723 3364
subst 13807 13809 13731 13829 13830
refl 13758
law 13832
subst 13806 13756 13731 13831 13833
subst 13762 13763 13732 13804 13834
* 10612 1
+ 59 70
= 13836 13837
spec 80 1 1882
spec 79 5 13839
spec 13838 13724 13840
subst 13729 13758 13732 13835 13841
subst 13729 13732 13621 13755 13842
* 13 1958
* 10612 2032
= 13845 13836
= 2032 1
+ 13723 51
+ 13726 51
= 13849 1
+ 51 394
+ 7541 13851
+ 7600 246
+ 51 13775
= 13853 13854
+ 13661 8
+ 13661 1
+ 5 13857
= 13856 13858
all 13859
spec 34 7541 1882
spec 13860 51 13861
spec 13855 394 13862
+ 7541 3284
+ 542 51
+ 7600 13865
= 13866 13775
spec 10274 51 10275
refl 13864
law 13869
subst 13867 3284 13851 13868 13870
+ 13726 1
+ 7600 6260
= 13872 13873
+ 13661 5
+ 13875 1
= 13876 13856
all 13877
spec 23 7541 1882
spec 13878 394 13879
spec 13874 51 13880
subst 13850 13864 13852 13871 13881
subst 13850 13852 13724 13863 13882
s 13723
= 1 13849
+ 13723 0
s 13886
+ 13726 0
s 13888
= 13889 208
add0 13723
law 13891
refl 13887
law 13893
subst 13890 13886 13723 13892 13894
addS 13723 0
law 13896
subst 13850 13887 13884 13895 13897
refl 13848
law 13899
subst 13885 13848 13884 13898 13900
= 2032 208
= 2031 1
* 3272 394
* 13851 542
= 13905 1
+ 394 7541
spec 10274 7541 10275
+ 1942 7541
+ 2016 7600
+ 1 7600
= 13910 13911
spec 56 394 1882
refl 13909
law 13914
subst 13912 1942 394 13913 13915
* 13851 1
+ 55 912
= 13917 13918
spec 3263 142 3264
spec 13919 394 13920
subst 13906 13909 13907 13916 13921
subst 13906 13907 13723 13908 13922
= 2031 9811
= 593 1
= 1 3284
= 3284 1
+ 142 0
s 13928
= 2791 208
add0 142
law 13931
refl 13929
law 13933
subst 13930 13928 142 13932 13934
addS 142 0
law 13936
subst 13927 13929 591 13935 13937
refl 3082
law 13939
subst 13926 3082 591 13938 13940
subst 13925 3082 3272 3290 13941
refl 1957
law 13943
subst 13924 591 3272 13942 13944
subst 13903 13904 13723 13923 13945
refl 1958
law 13947
subst 13902 1957 13723 13946 13948
subst 13847 13884 13848 13901 13949
subst 13847 13848 13724 13883 13950
refl 13844
law 13952
subst 13846 1958 13724 13951 13953
= 13585 2037
refl 13581
law 13956
subst 13955 8 13 10634 13957
subst 13722 13844 13725 13954 13958
subst 13722 13725 13621 13843 13959
refl 13582
law 13961
subst 13721 13581 13621 13960 13962
subst 13616 13622 13614 13720 13963
subst 13615 13582 13614 13964 13962
+ 13611 13731
+ 9787 142
+ 13624 13967
+ 17 13968
+ 13969 13734
= 13970 1
+ 3218 13610
+ 13606 13972
+ 1 13973
+ 5 13974
+ 9923 13968
+ 13623 13976
+ 5 13977
+ 17 13978
= 13979 1
+ 5 13973
+ 1 13981
+ 17 13977
+ 5 13983
= 13984 8
= 13983 1
+ 5 13972
+ 13606 13987
+ 17 13976
+ 13623 13989
= 13990 13642
+ 17 13649
+ 9923 25
= 13992 13993
spec 3076 3218 3077
spec 13994 13610 13995
refl 13988
law 13997
subst 13991 13987 13612 13996 13998
+ 17 13642
+ 13623 25
= 14000 14001
spec 3076 13606 3077
spec 14002 13972 14003
subst 13986 13988 13613 13999 14004
refl 13982
law 14006
subst 13985 13981 13613 14005 14007
spec 3076 1 3077
spec 32 13973 14009
subst 13980 13982 13614 14008 14010
+ 13610 13731
+ 5 14012
+ 13968 13734
+ 17 14014
= 14015 25
= 14014 1
+ 3218 13609
+ 13606 14018
+ 1 14019
+ 13607 14020
+ 9923 13967
+ 13623 14022
+ 5 14023
+ 13624 14024
= 14025 1
+ 13607 14019
+ 1 14027
+ 13624 14023
+ 5 14029
= 14030 8
= 14029 1
+ 13607 14018
+ 13606 14033
+ 13624 14022
+ 13623 14035
= 14036 13642
+ 13624 13649
+ 13624 1
+ 9923 14039
= 14038 14040
+ 13662 1
+ 5 14042
= 13665 14043
all 14044
spec 34 13607 1882
spec 14045 3218 14046
spec 14041 13609 14047
refl 14034
law 14049
subst 14037 14033 13972 14048 14050
+ 13624 13642
+ 13623 14039
= 14052 14053
spec 14045 13606 14046
spec 14054 14018 14055
subst 14032 14034 13973 14051 14056
refl 14028
law 14058
subst 14031 14027 13973 14057 14059
+ 13624 8
+ 5 14039
= 14061 14062
spec 14045 1 14046
spec 14063 14019 14064
subst 14026 14028 13974 14060 14065
+ 13609 13731
+ 13607 14067
+ 13967 13734
+ 13624 14069
= 14070 14039
= 14069 1
+ 3218 127
+ 13606 14073
+ 1 14074
+ 13608 14075
+ 9923 142
+ 13623 14077
+ 5 14078
+ 9787 14079
= 14080 1
+ 13608 14074
+ 1 14082
+ 9787 14078
+ 5 14084
= 14085 8
= 14084 1
+ 13608 14073
+ 13606 14088
+ 9787 14077
+ 13623 14090
= 14091 13642
+ 9787 13649
+ 9923 13658
= 14093 14094
+ 9854 8
+ 9854 1
+ 5 14097
= 14096 14098
all 14099
spec 34 13608 1882
spec 14100 3218 14101
spec 14095 127 14102
refl 14089
law 14104
subst 14092 14088 14018 14103 14105
+ 9787 13642
+ 13623 13658
= 14107 14108
spec 14100 13606 14101
spec 14109 14073 14110
subst 14087 14089 14019 14106 14111
refl 14083
law 14113
subst 14086 14082 14019 14112 14114
+ 9787 8
+ 5 13658
= 14116 14117
spec 14100 1 14101
spec 14118 14074 14119
subst 14081 14083 14020 14115 14120
+ 127 13731
+ 13608 14122
+ 142 13734
+ 9787 14124
= 14125 13658
= 14124 1
+ 127 13730
+ 1 14128
+ 142 13733
+ 5 14130
= 14131 8
= 14130 1
+ 127 3218
+ 13606 14134
+ 142 9923
+ 13623 14136
= 14137 13642
spec 3086 3218 3087
refl 14135
law 14140
subst 14138 14134 14073 14139 14141
+ 142 13642
+ 13623 143
= 14143 14144
spec 3145 13606 3146
spec 14145 3218 14146
subst 14133 14135 14074 14142 14147
refl 14129
law 14149
subst 14132 14128 14074 14148 14150
spec 3145 1 3146
spec 3279 13730 14152
subst 14127 14129 14075 14151 14153
refl 14123
law 14155
subst 14126 14122 14075 14154 14156
+ 13967 1
+ 9787 143
= 14158 14159
+ 9854 5
+ 14161 1
= 14162 14096
all 14163
spec 23 13608 1882
spec 14164 127 14165
spec 14160 13731 14166
subst 14072 14123 14076 14157 14167
subst 14072 14076 14020 14121 14168
refl 14068
law 14170
subst 14071 14067 14020 14169 14171
+ 13968 1
+ 13624 14158
= 14173 14174
spec 13667 13609 13668
spec 14175 13731 14176
subst 14017 14068 14021 14172 14177
subst 14017 14021 13974 14066 14178
refl 14013
law 14180
subst 14016 14012 13974 14179 14181
+ 13969 1
+ 17 14173
= 14183 14184
spec 3096 13610 3097
spec 14185 13731 14186
subst 13971 14013 13975 14182 14187
subst 13971 13975 13614 14011 14188
+ 13611 12463
+ 13969 13598
= 14191 14183
= 13598 1
* 13724 1
* 13727 5
= 14195 1
* 13723 1
+ 55 14197
* 13726 5
+ 1473 14199
= 14200 1
+ 1 14197
+ 5 14199
= 14203 8
= 14199 1
+ 7824 912
* 7600 5
+ 14207 7614
= 14208 1
+ 13606 912
+ 13623 7614
= 14211 13642
= 2327 9811
spec 66 394 1882
spec 14213 1 14214
refl 14210
law 14216
subst 14212 912 3218 14215 14217
= 14208 10919
= 14207 1
* 142 3218
* 394 9923
= 14222 1
* 3189 394
* 13608 1
* 5 912
= 14225 14226
spec 85 142 7894
spec 14227 394 14228
* 945 394
* 910 542
= 14231 9811
refl 14230
law 14233
subst 14232 945 3189 3221 14234
= 1 14231
spec 7993 1 7994
spec 7809 394 14237
subst 14236 14230 14221 14238 14234
subst 14223 14230 14224 14235 14239
subst 14223 14224 13606 14229 14240
* 394 7614
= 14242 912
refl 7825
law 14244
subst 14243 912 3218 14215 14245
* 7600 1
* 394 2327
= 14247 14248
spec 7993 394 7994
spec 14249 1 14250
subst 14220 7825 14221 14246 14251
subst 14220 14221 13606 14241 14252
refl 14206
law 14254
subst 14219 7824 13606 14253 14255
subst 14209 14210 13730 14218 14256
* 13726 1
+ 14247 2327
= 14258 14259
* 13875 1
* 13661 1
+ 14262 59
= 14261 14263
all 14264
spec 80 7541 1882
spec 14265 394 14266
spec 14260 1 14267
subst 14205 14206 13730 14257 14268
refl 14202
law 14270
subst 14204 14197 13730 14269 14271
+ 1 14199
= 14200 14273
refl 14198
law 14275
subst 14274 55 1 3252 14276
subst 14201 14202 13731 14272 14277
* 13727 1
+ 55 14258
= 14279 14280
spec 3263 13723 3264
spec 14281 1 14282
subst 14196 14198 13731 14278 14283
= 13598 64
subst 14285 1958 13724 13951 13601
subst 14193 14194 13731 14284 14286
refl 14190
law 14288
subst 14192 12463 13731 14287 14289
+ 1 13598
= 13604 14291
= 13595 1
= 13595 3085
= 13594 1
= 13594 70
refl 13588
law 14297
subst 14296 1958 13724 13951 14298
subst 14295 13757 13618 13801 14299
refl 13589
law 14301
subst 14294 13588 13618 14300 14302
subst 14293 13645 13611 13679 14303
+ 13589 12463
refl 14305
law 14306
subst 14292 13589 13611 14304 14307
subst 13605 14190 13966 14290 14308
subst 13605 13966 13614 14189 14309
subst 13605 13614 13582 13965 14310
subst 13597 12463 17 13603 14311
subst 13587 13589 542 13593 14312
mp 13583 13584 14313
intro 14314
mp 13580 1882 14315
intro 14316
gen 14317
mp 13575 1882 14318
intro 14319
dne 14320
mp 13572 1882 14321
intro 14322
gen 14323
mp 495 13567 14324
intro 14325
dne 14326
mp 509 13561 14327
intro 14328
intro 14329
intro 14330
gen 14331
gen 14332
gen 14333
gen 14334
gen 14335
mp 519 13554 14336
intro 14337
* 696 1040
+ 127 14339
= 14340 1
* 1 3214
* 127 127
* 17 14343
* 1 14344
+ 17 1185
+ 5 14346
+ 14345 14347
+ 7877 14348
+ 14342 14349
+ 64 14350
* 5 1040
+ 14352 127
* 14353 591
+ 14354 17
= 1 14355
= 14355 1
+ 14345 14346
+ 7877 14358
+ 14342 14359
+ 64 14360
+ 14361 5
* 5 1180
* 142 142
* 127 14364
* 5 14365
+ 127 7252
+ 14366 14367
+ 7777 14368
+ 14363 14369
+ 7280 14370
+ 14371 17
= 14372 1
+ 14360 5
+ 64 14374
+ 14370 17
+ 7280 14376
+ 7280 1
= 14377 14378
= 14376 1
+ 14359 5
+ 14342 14381
+ 14369 17
+ 14363 14383
+ 14363 1
= 14384 14385
= 14383 1
+ 14358 5
+ 7877 14388
+ 14368 17
+ 7777 14390
+ 7777 1
= 14391 14392
= 14390 1
+ 14346 5
+ 14345 14395
+ 14367 17
+ 14366 14397
+ 14366 1
= 14398 14399
= 14397 1
+ 5 1185
+ 17 14402
+ 127 25
+ 17 128
= 14404 14405
spec 3280 5 3281
spec 14406 1185 14407
+ 1185 5
+ 17 14409
+ 7252 17
+ 127 14411
= 14412 128
+ 7252 1
+ 1 7252
= 14414 14415
spec 15 1185 1882
spec 14416 5 14417
refl 14410
law 14419
subst 14413 14409 14402 14418 14420
+ 14367 1
+ 127 14414
= 14422 14423
spec 3299 1185 3300
spec 14424 5 14425
subst 14401 14410 14403 14421 14426
subst 14401 14403 14347 14408 14427
refl 14396
law 14429
subst 14400 14395 14347 14428 14430
+ 14368 1
+ 14366 14422
= 14432 14433
* 394 394
* 142 14435
* 17 14436
+ 14437 5
+ 14438 1
+ 14437 8
= 14439 14440
all 14441
spec 23 14345 1882
spec 14442 14346 14443
spec 14434 5 14444
subst 14394 14396 14348 14431 14445
refl 14389
law 14447
subst 14393 14388 14348 14446 14448
+ 14369 1
+ 7777 14432
= 14450 14451
* 17 7541
+ 14453 5
+ 14454 1
+ 14453 8
= 14455 14456
all 14457
spec 23 7877 1882
spec 14458 14358 14459
spec 14452 5 14460
subst 14387 14389 14349 14449 14461
refl 14382
law 14463
subst 14386 14381 14349 14462 14464
+ 14370 1
+ 14363 14450
= 14466 14467
* 17 7457
+ 14469 5
+ 14470 1
+ 14469 8
= 14471 14472
all 14473
spec 23 14342 1882
spec 14474 14359 14475
spec 14468 5 14476
subst 14380 14382 14350 14465 14477
refl 14375
law 14479
subst 14379 14374 14350 14478 14480
+ 14371 1
+ 7280 14466
= 14482 14483
+ 14409 1
+ 1185 8
= 14485 14486
all 14487
spec 23 64 1882
spec 14488 14360 14489
spec 14484 5 14490
subst 14373 14375 14351 14481 14491
= 14355 42
= 14354 1
+ 7877 17
+ 64 14495
* 14496 3068
+ 7777 127
+ 7280 14498
* 14499 3272
= 14500 1
+ 64 14342
+ 14502 14359
+ 7280 14363
+ 14504 1
+ 7280 14385
= 14505 14506
spec 14488 14342 14489
spec 14507 14359 14508
* 64 3068
* 14495 3068
+ 14510 14511
* 7280 3272
* 14498 3272
+ 14513 14514
= 14515 1
+ 14502 14511
+ 14504 14514
= 14518 14505
= 14514 1
+ 7877 14345
+ 14521 14346
+ 7777 14366
+ 14523 1
+ 7777 14399
= 14524 14525
spec 14458 14345 14459
spec 14526 14346 14527
* 7877 3068
* 17 3068
+ 14529 14530
* 7777 3272
* 127 3272
+ 14532 14533
= 14534 1
+ 14521 14530
+ 14523 14533
= 14537 14524
= 14533 1
+ 7309 1185
* 127 51
+ 14541 7252
= 14542 14415
refl 14540
law 14544
subst 14543 7309 17 7310 14545
* 127 246
+ 14541 268
= 14547 14548
* 142 8
+ 943 945
= 14550 14551
all 14552
spec 74 17 1882
spec 14553 51 14554
spec 14549 127 14555
subst 14539 14540 14346 14546 14556
refl 14536
law 14558
subst 14538 14530 14346 14557 14559
+ 1 14533
= 14534 14561
= 14532 1
* 7877 51
* 7877 127
+ 14564 14565
* 7777 51
* 7777 142
+ 14567 14568
= 14569 1
+ 7877 14565
+ 7777 14568
= 14572 14392
= 14568 1
* 1185 127
* 1 14575
* 7252 142
* 5 14577
= 14578 59
spec 7946 127 7947
refl 14576
law 14581
subst 14579 14575 14344 14580 14582
* 7777 1
* 5 7944
= 14584 14585
spec 85 1185 7894
spec 14586 127 14587
subst 14574 14576 14345 14583 14588
refl 14571
law 14590
subst 14573 14565 14345 14589 14591
+ 1 14568
= 14569 14593
spec 53 7877 1882
refl 14566
law 14596
subst 14594 14564 7877 14595 14597
subst 14570 14571 14521 14592 14598
* 7777 246
+ 14567 14584
= 14600 14601
* 14453 8
* 14453 5
* 14453 1
+ 14604 14605
= 14603 14606
all 14607
spec 74 7877 1882
spec 14608 51 14609
spec 14602 127 14610
subst 14563 14566 14521 14599 14611
refl 14531
law 14613
subst 14562 14529 14521 14612 14614
subst 14535 14536 14522 14560 14615
* 14498 1
+ 14584 268
= 14617 14618
* 14454 1
+ 14605 59
= 14620 14621
all 14622
spec 80 7877 1882
spec 14623 17 14624
spec 14619 3068 14625
subst 14520 14531 14522 14616 14626
subst 14520 14522 14359 14528 14627
refl 14517
law 14629
subst 14519 14511 14359 14628 14630
+ 1 14514
= 14515 14632
= 14513 1
* 64 51
* 64 127
+ 14635 14636
* 7280 51
* 7280 142
+ 14638 14639
= 14640 1
+ 64 14636
+ 7280 14639
= 14643 14378
* 7280 1
* 5 70
= 14645 14646
spec 85 5 7894
spec 14647 127 14648
refl 14642
law 14650
subst 14644 14636 14342 14649 14651
+ 1 14639
= 14640 14653
spec 53 64 1882
refl 14637
law 14656
subst 14654 14635 64 14655 14657
subst 14641 14642 14502 14652 14658
* 7280 246
+ 14638 14645
= 14660 14661
* 1185 8
* 1185 5
+ 14664 7916
= 14663 14665
all 14666
spec 74 64 1882
spec 14667 51 14668
spec 14662 127 14669
subst 14634 14637 14502 14659 14670
refl 14512
law 14672
subst 14633 14510 14502 14671 14673
subst 14516 14517 14503 14631 14674
* 14499 1
+ 14645 14617
= 14676 14677
* 14409 1
+ 7916 59
= 14679 14680
all 14681
spec 80 64 1882
spec 14682 14495 14683
spec 14678 3068 14684
subst 14501 14512 14503 14675 14685
subst 14501 14503 14361 14509 14686
* 14496 313
* 14499 591
= 14689 14676
= 591 1
= 1 3082
= 3082 1
= 13929 208
refl 6759
law 14695
subst 14694 6758 127 8526 14696
addS 127 0
law 14698
subst 14693 6759 313 14697 14699
refl 3080
law 14701
subst 14692 3080 313 14700 14702
subst 14691 3080 3068 3088 14703
refl 14688
law 14705
subst 14690 313 3068 14704 14706
* 1 591
= 14354 14708
= 14353 1
+ 64 7877
+ 14711 17
+ 7280 7777
+ 14713 1
+ 7280 14392
= 14714 14715
spec 14488 7877 14489
spec 14716 17 14717
= 14353 6752
= 14352 1
* 1 14402
* 5 25
+ 7280 59
= 14722 14723
spec 73 5 3348
spec 14724 1185 14725
= 14352 59
= 1040 1
= 1040 42
refl 475
law 14730
subst 14729 378 1185 7886 14731
subst 14728 14409 14402 14418 14732
refl 478
law 14734
subst 14727 475 14402 14733 14735
subst 14720 14721 14711 14726 14736
refl 479
law 14738
subst 14719 478 14711 14737 14739
subst 14710 14712 14496 14718 14740
refl 480
law 14742
subst 14709 479 14496 14741 14743
subst 14494 14688 14497 14707 14744
subst 14494 14497 14361 14687 14745
refl 481
law 14747
subst 14493 480 14361 14746 14748
subst 14357 14362 14351 14492 14749
subst 14356 481 14351 14750 14748
+ 14345 14402
+ 7877 14752
+ 14342 14753
+ 64 14754
+ 17 14755
+ 17 7252
+ 14366 14757
+ 7777 14758
+ 14363 14759
+ 7280 14760
+ 127 14761
= 14762 1
+ 17 14754
+ 64 14764
+ 127 14760
+ 7280 14766
= 14767 14378
= 14766 1
+ 17 14753
+ 14342 14770
+ 127 14759
+ 14363 14772
= 14773 14385
= 14772 1
+ 17 14752
+ 7877 14776
+ 127 14758
+ 7777 14778
= 14779 14392
= 14778 1
+ 14345 14403
+ 127 14757
+ 14366 14783
= 14784 14399
refl 14782
law 14786
subst 14785 14403 14347 14408 14787
+ 127 14399
+ 14366 128
= 14789 14790
spec 3280 14345 3281
spec 14791 14402 14792
subst 14781 14782 14348 14788 14793
refl 14777
law 14795
subst 14780 14776 14348 14794 14796
+ 127 14392
+ 7777 128
= 14798 14799
spec 3280 7877 3281
spec 14800 14752 14801
subst 14775 14777 14349 14797 14802
refl 14771
law 14804
subst 14774 14770 14349 14803 14805
+ 127 14385
+ 14363 128
= 14807 14808
spec 3280 14342 3281
spec 14809 14753 14810
subst 14769 14771 14350 14806 14811
refl 14765
law 14813
subst 14768 14764 14350 14812 14814
+ 127 14378
+ 7280 128
= 14816 14817
spec 3280 64 3281
spec 14818 14754 14819
subst 14763 14765 14351 14815 14820
= 14340 128
= 14339 1
+ 1 3227
+ 51 14824
* 14825 14402
+ 5 7499
+ 51 14827
* 14828 14757
= 14829 1
+ 14342 14521
+ 64 14831
+ 14402 14832
+ 14363 14523
+ 7280 14834
+ 14757 14835
= 14836 1
+ 14345 1185
+ 7877 14838
+ 14342 14839
+ 64 14840
+ 5 14841
+ 14366 7252
+ 7777 14843
+ 14363 14844
+ 7280 14845
+ 17 14846
= 14847 1
+ 5 14840
+ 64 14849
+ 17 14845
+ 7280 14851
= 14852 14378
= 14851 1
+ 5 14839
+ 14342 14855
+ 17 14844
+ 14363 14857
= 14858 14385
= 14857 1
+ 5 14838
+ 7877 14861
+ 17 14843
+ 7777 14863
= 14864 14392
+ 17 14399
+ 14366 25
= 14866 14867
spec 3076 14345 3077
spec 14868 1185 14869
refl 14862
law 14871
subst 14865 14861 14752 14870 14872
+ 17 14392
+ 7777 25
= 14874 14875
spec 3076 7877 3077
spec 14876 14838 14877
subst 14860 14862 14753 14873 14878
refl 14856
law 14880
subst 14859 14855 14753 14879 14881
+ 17 14385
+ 14363 25
= 14883 14884
spec 3076 14342 3077
spec 14885 14839 14886
subst 14854 14856 14754 14882 14887
refl 14850
law 14889
subst 14853 14849 14754 14888 14890
+ 17 14378
+ 7280 25
= 14892 14893
spec 3076 64 3077
spec 14894 14840 14895
subst 14848 14850 14755 14891 14896
+ 1185 14832
+ 5 14898
+ 7252 14835
+ 17 14900
= 14901 25
= 14900 1
+ 1185 14831
+ 64 14904
+ 7252 14834
+ 7280 14906
= 14907 14378
= 14906 1
+ 1185 14521
+ 14342 14910
+ 7252 14523
+ 14363 14912
= 14913 14385
= 14912 1
+ 1185 14345
+ 7877 14916
+ 7252 14366
+ 7777 14918
= 14919 14392
spec 14416 14345 14417
refl 14917
law 14922
subst 14920 14916 14838 14921 14923
+ 7252 14392
+ 7777 14414
= 14925 14926
+ 7541 8
+ 7541 1
+ 5 14929
= 14928 14930
all 14931
spec 34 1185 1882
spec 14932 7877 14933
spec 14927 14345 14934
subst 14915 14917 14839 14924 14935
refl 14911
law 14937
subst 14914 14910 14839 14936 14938
+ 7252 14385
+ 14363 14414
= 14940 14941
spec 14932 14342 14933
spec 14942 14521 14943
subst 14909 14911 14840 14939 14944
refl 14905
law 14946
subst 14908 14904 14840 14945 14947
+ 7252 14378
+ 7280 14414
= 14949 14950
spec 14932 64 14933
spec 14951 14831 14952
subst 14903 14905 14841 14948 14953
refl 14899
law 14955
subst 14902 14898 14841 14954 14956
+ 14757 1
+ 17 14414
= 14958 14959
spec 3096 1185 3097
spec 14960 14832 14961
subst 14837 14899 14842 14957 14962
subst 14837 14842 14755 14897 14963
* 51 14402
* 14824 14402
+ 14965 14966
* 51 14757
* 14827 14757
+ 14968 14969
= 14970 1
+ 14402 14966
+ 14757 14969
= 14973 14958
= 14969 1
+ 14342 14345
+ 14711 14976
+ 14363 14366
+ 14713 14978
= 14979 1
+ 7877 14976
+ 64 14981
+ 7777 14978
+ 7280 14983
= 14984 14378
+ 7777 14385
+ 14363 14392
= 14986 14987
+ 14453 1
+ 5 14989
= 14456 14990
all 14991
spec 34 7877 1882
spec 14992 14342 14993
spec 14988 14345 14994
refl 14982
law 14996
subst 14985 14981 14831 14995 14997
spec 14716 14976 14717
subst 14980 14982 14832 14998 14999
* 3227 14402
+ 14721 15001
* 5 14757
* 7499 14757
+ 15003 15004
= 15005 1
+ 14711 15001
+ 14713 15004
= 15008 14714
= 15004 1
* 3227 5
* 3227 1185
+ 15011 15012
* 7499 17
* 7499 7252
+ 15014 15015
= 15016 1
+ 14342 15012
+ 14363 15015
= 15019 14385
= 15015 1
* 127 1185
* 1 15022
* 142 7252
* 5 15024
= 15025 59
= 15024 1
* 378 127
* 1039 142
= 15029 3189
refl 15028
law 15031
subst 15030 378 1185 7886 15032
= 1 15029
* 142 268
= 7864 15035
spec 7810 17 7811
spec 15036 127 15037
subst 15034 15028 15022 15038 15032
subst 15027 15028 14575 15033 15039
subst 15027 14575 14344 14580 15040
refl 15023
law 15042
subst 15026 15022 14344 15041 15043
spec 7893 1185 7895
subst 15021 15023 14345 15044 15045
refl 15018
law 15047
subst 15020 15012 14345 15046 15048
+ 1 15015
= 15016 15050
= 15014 1
* 1 163
* 5 161
= 15054 59
refl 15053
law 15056
subst 15055 163 3214 7800 15057
spec 7893 5 7895
subst 15052 15053 14342 15058 15059
refl 15013
law 15061
subst 15051 15011 14342 15060 15062
subst 15017 15018 14976 15049 15063
* 7499 25
+ 15014 7891
= 15065 15066
* 1175 8
* 1175 5
* 1175 1
+ 15069 15070
= 15068 15071
all 15072
spec 74 3227 1882
spec 15073 5 15074
spec 15067 1185 15075
subst 15010 15013 14976 15064 15076
refl 15007
law 15078
subst 15009 15001 14976 15077 15079
+ 1 15004
= 15005 15081
refl 15002
law 15083
subst 15082 14721 14711 14726 15084
subst 15006 15007 14977 15080 15085
* 14827 1
+ 59 7891
= 15087 15088
spec 79 3227 13839
spec 15089 14402 15090
subst 14975 15002 14977 15086 15091
subst 14975 14977 14832 15000 15092
refl 14972
law 15094
subst 14974 14966 14832 15093 15095
+ 1 14969
= 14970 15097
= 14968 1
* 51 1185
+ 1473 15100
* 51 7252
+ 4183 15102
= 15103 1
+ 5 15100
+ 17 15102
= 15106 25
spec 56 1185 1882
refl 15105
law 15109
subst 15107 15100 1185 15108 15110
+ 1 15102
= 15103 15112
spec 56 5 1882
refl 15101
law 15115
subst 15113 1473 5 15114 15116
subst 15104 15105 14402 15111 15117
* 51 25
+ 4183 55
= 15119 15120
* 51 8
+ 1473 55
= 15122 15123
all 15124
spec 74 51 1882
spec 15125 5 15126
spec 15121 1185 15127
subst 15099 15101 14402 15118 15128
refl 14967
law 15130
subst 15098 14965 14402 15129 15131
subst 14971 14972 14833 15096 15132
* 14828 1
+ 55 15087
= 15134 15135
spec 3263 14824 3264
spec 15136 14402 15137
subst 14830 14967 14833 15133 15138
subst 14830 14833 14755 14964 15139
* 14825 475
* 14828 1040
= 15142 15134
refl 15141
law 15144
subst 15143 475 14402 14733 15145
* 1 1040
= 14339 15147
= 696 1
+ 14824 51
+ 14827 51
= 15151 1
+ 51 3227
+ 1 15153
+ 5 246
+ 51 8
= 15155 15156
spec 34 1 1882
spec 33 51 15158
spec 15157 3227 15159
+ 3227 51
+ 1 15161
+ 7499 51
+ 5 15163
= 15164 8
+ 7499 1
+ 1 7499
= 15166 15167
spec 15 3227 1882
spec 15168 51 15169
refl 15162
law 15171
subst 15165 15161 15153 15170 15172
+ 14827 1
+ 5 15166
= 15174 15175
spec 22 3227 13717
spec 15176 51 15177
subst 15152 15162 15154 15173 15178
subst 15152 15154 14825 15160 15179
s 14824
= 1 15151
+ 14824 0
s 15183
+ 14827 0
s 15185
= 15186 208
add0 14824
law 15188
refl 15184
law 15190
subst 15187 15183 14824 15189 15191
addS 14824 0
law 15193
subst 15152 15184 15181 15192 15194
refl 15150
law 15196
subst 15182 15150 15181 15195 15197
= 696 208
= 598 1
* 3272 5
= 15201 1
+ 1473 943
= 15203 1
+ 1 268
+ 5 943
= 15206 8
refl 15205
law 15208
subst 15207 268 3227 7900 15209
+ 1 943
= 15203 15211
refl 6745
law 15213
subst 15212 55 1 3252 15214
subst 15204 15205 14824 15210 15215
* 3272 1
+ 55 945
= 15217 15218
spec 3263 127 3264
spec 15219 1 15220
subst 15202 6745 14824 15216 15221
= 598 64
refl 318
law 15224
subst 15223 313 3068 14704 15225
subst 15200 6744 14824 15222 15226
refl 474
law 15228
subst 15199 318 14824 15227 15229
subst 15149 15181 15150 15198 15230
subst 15149 15150 14825 15180 15231
refl 476
law 15233
subst 15148 474 14825 15232 15234
subst 14823 15141 14826 15146 15235
subst 14823 14826 14755 15140 15236
refl 477
law 15238
subst 14822 476 14755 15237 15239
subst 14341 14756 14351 14821 15240
subst 14341 14351 481 14751 15241
gen 15242
gen 15243
gen 15244
gen 15245
mp 486 14338 15246
intro 15247
imp 453 13180
all 15249
imp 15250 89
all 15251
imp 15252 89
imp 219 15253
all 15254
spec 15254 1 1882
spec 107 1 1882
mp 107 15256 15257
intro 15258
imp 317 13180
all 15260
imp 15261 89
all 15262
imp 15263 89
imp 409 15264
imp 15254 15265
all 15266
= 7 0
imp 15268 89
all 15269
imp 15270 89
imp 15271 464
all 15272
imp 15273 89
all 15274
imp 15275 89
imp 112 15276
ind 15254
s 9022
* 15279 1
* 333 0
s 15281
= 15280 15282
imp 15283 89
all 15284
imp 15285 89
imp 15271 15286
all 15287
spec 15274 0 1882
spec 196 1 1882
imp 112 201
imp 1491 15291
spec 8136 0 8137
spec 15292 1 15293
mp 15271 15294 1882
mp 112 15295 9223
mp 195 15290 15296
intro 15297
dne 15298
intro 15299
gen 15300
mp 15288 15289 15301
intro 15302
intro 15303
mp 15277 15278 15304
spec 12426 5 12427
mp 117 15306 12429
mp 409 15307 1882
mp 219 1882 15308
* 2032 17
s 15310
= 13190 15311
imp 15312 89
all 15313
imp 15314 89
imp 8121 15315
all 15316
imp 15317 89
all 15318
imp 15319 89
* 414 5
= 15321 13377
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
* 544 5
= 15328 13388
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 1007 15335
imp 5253 15336
imp 11956 15337
imp 2345 15338
imp 2269 6331
imp 259 15340
all 15341
* 715 5
s 13413
= 15343 15344
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 409 15351
imp 5271 15352
imp 15342 15353
imp 8208 15354
all 15355
imp 393 7627
imp 259 15357
all 15358
* 1665 5
* 1977 1
s 15361
= 15360 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 409 15369
imp 405 15370
imp 15359 15371
imp 8246 15372
all 15373
all 15374
spec 430 127 1882
spec 15375 17 15376
spec 15356 17 15377
spec 15339 5 15378
mp 389 15379 1882
mp 401 15380 1882
mp 5249 15381 5637
mp 1687 15382 1882
* 13494 17
s 15384
= 13522 15385
imp 15386 89
all 15387
imp 15388 89
imp 11174 15389
all 15390
imp 15391 89
all 15392
imp 15393 89
= 7 1541
imp 15395 89
all 15396
imp 15397 89
* 12177 1
* 12208 17
s 15400
= 15399 15401
imp 15402 89
all 15403
imp 15404 89
imp 15398 15405
all 15406
imp 15407 89
all 15408
imp 15409 89
* 142 15385
+ 15411 17
* 13494 15412
s 15413
= 13522 15414
imp 15415 89
all 15416
imp 15417 89
imp 11174 15418
all 15419
* 17 13377
+ 15421 1
spec 15408 15422 1882
* 1665 1
= 15424 5
imp 15425 89
all 15426
imp 15427 89
s 13598
* 13238 15429
* 127 15429
+ 15431 5
* 2032 15432
s 15433
= 1 15414
* 13494 1
s 15436
* 142 15437
+ 15438 1
* 13494 15439
s 15440
* 13496 15437
= 15441 15442
* 12208 1
s 15444
* 5 15445
+ 15446 1
* 12208 15447
s 15448
* 12208 5
s 15450
* 15451 15445
= 15449 15452
all 15453
spec 441 2032 1882
spec 15454 127 15455
spec 15443 5 15456
refl 15434
law 15458
subst 15435 15434 15430 15457 15459
imp 7045 89
* 13496 15385
= 13522 15462
imp 15463 89
all 15464
imp 15465 89
* 12208 394
s 15467
= 15424 15468
imp 15469 89
all 15470
imp 15471 89
* 15468 5
= 15424 15473
imp 15474 89
all 15475
imp 15476 89
imp 15472 15477
= 13446 17
imp 15479 89
all 15480
imp 15481 89
= 13446 69
imp 15483 89
all 15484
imp 15485 89
imp 15482 15486
all 15487
* 208 542
s 15489
spec 279 15490 1882
spec 15488 13238 15491
spec 15478 15429 15492
= 15399 15468
imp 15494 89
all 15495
imp 15496 89
imp 8580 15497
spec 15498 1 1882
spec 224 142 13134
spec 281 142 8122
mp 11174 15501 1882
mp 2258 15500 15502
mp 15461 15503 1882
mp 1048 15499 15504
mp 13526 15493 15505
mp 15466 1882 15506
intro 15507
* 12208 127
s 15509
* 15468 15510
= 15399 15511
imp 15512 89
all 15513
imp 15514 89
subst 779 1 142 1882 1937
* 1541 720
s 15517
* 15518 1
= 15519 5
imp 15520 89
all 15521
imp 15522 89
* 15429 13238
= 1 15462
* 13496 1
* 1 13496
= 15526 15527
spec 66 13238 1882
spec 15528 15429 15529
refl 15430
law 15531
subst 15525 15430 15524 15530 15532
* 4933 1
= 15534 15385
imp 15535 89
all 15536
imp 15537 89
= 15519 15510
imp 15539 89
all 15540
imp 15541 89
* 15510 5
= 15519 15543
imp 15544 89
all 15545
imp 15546 89
imp 15542 15547
* 2094 1670
s 15549
* 15550 1
= 15551 17
imp 15552 89
all 15553
imp 15554 89
= 15551 69
imp 15556 89
all 15557
imp 15558 89
imp 15555 15559
all 15560
spec 279 4904 1882
spec 15561 15429 15562
spec 15548 13238 15563
* 4904 17
= 15565 15429
spec 15536 17 1882
mp 15566 15567 1882
intro 15568
mp 15538 15564 15569
subst 15523 15524 15430 15533 15570
subst 15515 142 1 15516 15571
mp 15466 1882 15572
intro 15573
mp 15461 15508 15574
intro 15575
dne 15576
subst 15428 15430 15434 15460 15577
intro 15578
gen 15579
mp 15420 15423 15580
intro 15581
mp 15410 1882 15582
intro 15583
gen 15584
mp 15324 1882 15585
intro 15586
dne 15587
mp 15394 1882 15588
intro 15589
gen 15590
mp 15327 15383 15591
intro 15592
dne 15593
mp 15320 1882 15594
intro 15595
gen 15596
mp 15252 15309 15597
intro 15598
dne 15599
intro 15600
intro 15601
gen 15602
mp 15267 15305 15603
mp 15255 15259 15604
intro 15605
intro 15606
gen 15607
gen 15608
mp 473 15248 15609
intro 15610
s 163
* 17 15612
+ 15613 5
* 127 15614
s 15615
= 15616 1
* 17 17
* 5 15618
* 1 15619
+ 3188 7280
+ 15620 15621
+ 51 15622
s 378
* 15624 15612
= 1 15625
= 15625 1
+ 51 7280
+ 51 3188
* 15628 15629
+ 51 1185
+ 51 3214
* 15631 15632
= 15633 1
+ 15620 7280
+ 15629 15635
* 5 14344
+ 15637 1185
+ 15632 15638
= 15639 1
+ 3188 15635
+ 51 15641
+ 3214 15638
+ 51 15643
= 15644 246
+ 15637 1
+ 3214 15646
+ 15637 3216
= 15647 15648
+ 1180 8
+ 1180 1
+ 5 15651
= 15650 15652
all 15653
spec 34 3188 1882
spec 15654 15620 15655
spec 15649 7280 15656
refl 15642
law 15658
subst 15645 15641 15622 15657 15659
+ 15632 1
+ 51 3216
= 15661 15662
+ 3128 1
= 15664 15156
all 15665
spec 23 51 1882
spec 15666 3188 15667
spec 15663 15635 15668
subst 15640 15642 15623 15660 15669
* 51 15629
* 7280 15629
+ 15671 15672
* 51 15632
* 1185 15632
+ 15674 15675
= 15676 1
+ 15629 15672
+ 15632 15675
= 15679 15661
= 15675 1
+ 7280 15620
+ 1185 1
+ 1 1185
= 15683 15684
spec 15 7280 1882
spec 15685 15620 15686
* 7280 3188
+ 14638 15688
* 1185 51
* 1185 3214
+ 15690 15691
= 15692 1
+ 7280 15688
+ 1185 15691
= 15695 15683
= 15691 1
* 1 15618
* 5 15698
* 5 14343
* 17 15700
= 15701 1
* 64 15618
spec 14647 15618 14648
* 59 15618
* 69 14343
* 1 14343
= 15706 15707
refl 15705
law 15709
subst 15708 59 64 7208 15710
= 1 15706
spec 7792 1 7793
spec 84 15618 15713
subst 15712 15705 15699 15714 15710
subst 15702 15705 15703 15711 15715
subst 15702 15703 15620 15704 15716
* 17 3188
* 5 15718
* 127 3214
* 17 15720
= 15721 70
= 15720 1
* 3188 17
spec 7923 17 7924
* 70 17
* 163 127
= 15727 3227
refl 15726
law 15729
subst 15728 70 3188 3230 15730
= 1 15727
spec 7791 17 7934
subst 15732 15726 15718 15733 15730
subst 15723 15726 15724 15731 15734
subst 15723 15724 15698 15725 15735
refl 15719
law 15737
subst 15722 15718 15698 15736 15738
spec 9929 3188 9930
subst 15697 15719 15699 15739 15740
subst 15697 15699 15620 15717 15741
refl 15694
law 15743
subst 15696 15688 15620 15742 15744
+ 1 15691
= 15692 15746
spec 53 7280 1882
refl 15689
law 15749
subst 15747 14638 7280 15748 15750
subst 15693 15694 15682 15745 15751
* 1185 246
+ 15690 7916
= 15753 15754
* 7252 8
+ 7779 7944
= 15756 15757
all 15758
spec 74 7280 1882
spec 15759 51 15760
spec 15755 3188 15761
subst 15681 15689 15682 15752 15762
subst 15681 15682 15635 15687 15763
refl 15678
law 15765
subst 15680 15672 15635 15764 15766
+ 1 15675
= 15676 15768
= 15674 1
* 51 3188
+ 5074 15771
* 51 3214
+ 5074 15773
= 15774 1
+ 51 15771
+ 51 15773
= 15777 246
spec 56 3188 1882
refl 15776
law 15780
subst 15778 15771 3188 15779 15781
+ 1 15773
= 15774 15783
refl 15772
law 15785
subst 15784 5074 51 5154 15786
subst 15775 15776 15629 15782 15787
* 51 246
+ 5074 55
= 15789 15790
spec 15125 51 15126
spec 15791 3188 15792
subst 15770 15772 15629 15788 15793
refl 15673
law 15795
subst 15769 15671 15629 15794 15796
subst 15677 15678 15636 15767 15797
* 15631 1
+ 55 7916
= 15799 15800
spec 3263 7280 3264
spec 15801 15629 15802
subst 15634 15673 15636 15798 15803
subst 15634 15636 15623 15670 15804
* 15628 432
* 15631 15612
= 15807 15799
= 15612 1
+ 3188 51
= 3216 6779
spec 15 3188 1882
spec 15811 51 15812
s 3188
+ 3214 51
= 1 15815
= 15815 1
+ 3188 0
s 15818
+ 3214 0
s 15820
= 15821 208
add0 3188
law 15823
refl 15819
law 15825
subst 15822 15818 3188 15824 15826
addS 3188 0
law 15828
subst 15817 15819 15814 15827 15829
refl 15810
law 15831
subst 15816 15810 15814 15830 15832
= 15612 208
refl 432
law 15835
subst 15834 70 3188 3230 15836
subst 15809 15814 15810 15833 15837
subst 15809 15810 15629 15813 15838
refl 15806
law 15840
subst 15808 432 15629 15839 15841
* 1 15612
= 15625 15843
= 15624 1
+ 7280 51
spec 15685 51 15686
s 7280
+ 1185 51
= 1 15849
= 15849 1
+ 7280 0
s 15852
+ 1185 0
s 15854
= 15855 208
add0 7280
law 15857
refl 15853
law 15859
subst 15856 15852 7280 15858 15860
addS 7280 0
law 15862
subst 15851 15853 15848 15861 15863
refl 15846
law 15865
subst 15850 15846 15848 15864 15866
= 15624 208
refl 437
law 15869
subst 15868 69 7280 7281 15870
subst 15845 15848 15846 15867 15871
subst 15845 15846 15628 15847 15872
refl 438
law 15874
subst 15844 437 15628 15873 15875
subst 15627 15806 15630 15842 15876
subst 15627 15630 15623 15805 15877
subst 15626 438 15623 15878 15875
+ 15622 51
+ 3214 1185
+ 15637 15881
+ 15882 51
= 15883 1
+ 51 15621
+ 15620 15885
+ 15637 246
+ 51 15646
= 15887 15888
* 17 14365
+ 15890 8
+ 15890 1
+ 5 15892
= 15891 15893
all 15894
spec 34 15620 1882
spec 15895 51 15896
spec 15889 15621 15897
+ 15621 51
+ 15620 15899
+ 15881 51
+ 15637 15901
= 15902 15646
= 15901 1
+ 3188 15628
+ 3214 246
= 15906 15662
spec 15654 51 15655
spec 15907 7280 15908
+ 3188 15846
+ 3214 15849
= 15911 3216
refl 15910
law 15913
subst 15912 15846 15628 15847 15914
+ 15881 1
+ 3214 15683
= 15916 15917
+ 1180 5
+ 15919 1
= 15920 15650
all 15921
spec 23 3188 1882
spec 15922 7280 15923
spec 15918 51 15924
subst 15904 15910 15905 15915 15925
subst 15904 15905 15885 15909 15926
refl 15900
law 15928
subst 15903 15899 15885 15927 15929
+ 15882 1
+ 15637 15916
= 15931 15932
+ 15890 5
+ 15934 1
= 15935 15891
all 15936
spec 23 15620 1882
spec 15937 15621 15938
spec 15933 51 15939
subst 15884 15900 15886 15930 15940
subst 15884 15886 15623 15898 15941
s 15622
= 1 15883
+ 15622 0
s 15945
+ 15882 0
s 15947
= 15948 208
add0 15622
law 15950
refl 15946
law 15952
subst 15949 15945 15622 15951 15953
addS 15622 0
law 15955
subst 15884 15946 15943 15954 15956
refl 15880
law 15958
subst 15944 15880 15943 15957 15959
= 15616 208
= 15615 1
* 1 7280
+ 15963 5
+ 1 15964
* 17 15965
* 5 1185
+ 15967 17
+ 5 15968
* 127 15969
= 15970 1
* 17 15964
+ 70 15972
* 127 15968
+ 163 15974
= 15975 1
+ 3188 15972
+ 3214 15974
= 15978 3216
= 15974 1
* 17 15963
+ 15981 69
* 127 15967
+ 15983 378
= 15984 1
+ 15620 69
+ 15637 378
= 15987 15646
refl 15986
law 15989
subst 15988 69 7280 7281 15990
+ 1 378
= 15984 15992
= 15983 1
* 17 7280
* 1 15995
* 5 15022
= 15997 59
= 15022 1
* 7280 17
spec 9929 17 9930
* 69 17
= 15028 3227
refl 16002
law 16004
subst 16003 69 7280 7281 16005
= 1 15028
spec 9939 17 9940
subst 16007 16002 15995 16008 16005
subst 15999 16002 16000 16006 16009
subst 15999 16000 15619 16001 16010
refl 15996
law 16012
subst 15998 15995 15619 16011 16013
* 3188 7280
spec 7923 7280 7924
* 70 7280
* 163 1185
= 16018 7877
refl 16017
law 16020
subst 16019 70 3188 3230 16021
= 1 16018
spec 7791 7280 7934
subst 16023 16017 15981 16024 16021
subst 15994 16017 16015 16022 16025
subst 15994 16015 15996 16016 16026
subst 15994 15996 15620 16014 16027
refl 15982
law 16029
subst 15993 15981 15620 16028 16030
subst 15985 15986 15635 15991 16031
+ 15967 1
* 127 16033
+ 15983 268
= 16034 16035
spec 14553 15963 14554
spec 16036 5 16037
subst 15980 15982 15635 16032 16038
refl 15977
law 16040
subst 15979 15972 15635 16039 16041
+ 1 15974
= 15975 16043
refl 15973
law 16045
subst 16044 70 3188 3230 16046
subst 15976 15977 15641 16042 16047
spec 14553 1 14554
spec 13781 15964 16049
subst 15971 15973 15641 16048 16050
subst 15971 15641 15622 15657 16051
= 15615 268
= 15614 1
+ 15964 1
+ 15968 5
= 16056 1
+ 15963 13
+ 15967 8
+ 5 16033
= 16059 16060
* 17 7252
+ 16062 8
+ 16062 1
+ 5 16064
= 16063 16065
all 16066
spec 34 15963 1882
spec 16067 1 16068
spec 16061 5 16069
+ 15963 8
+ 15967 18
= 16072 16033
refl 16071
law 16074
subst 16073 8 13 10634 16075
+ 15968 1
+ 15967 25
= 16077 16078
+ 16062 5
+ 16080 1
= 16081 16063
all 16082
spec 23 15963 1882
spec 16083 5 16084
spec 16079 1 16085
subst 16057 16071 16058 16076 16086
subst 16057 16058 15965 16070 16087
= 15614 13
= 15613 1
* 5 15629
* 17 15632
= 16092 1
+ 5 15963
spec 3153 15963 3154
* 5 3188
+ 3338 16096
* 17 3214
+ 7309 16098
= 16099 1
+ 5 16096
+ 17 16098
= 16102 25
= 16098 1
* 64 17
spec 14647 17 14648
* 59 17
* 69 127
= 16108 3227
refl 16107
law 16110
subst 16109 59 64 7208 16111
= 1 16108
spec 84 17 15713
subst 16113 16107 16096 16114 16111
subst 16104 16107 16105 16112 16115
subst 16104 16105 15963 16106 16116
refl 16101
law 16118
subst 16103 16096 15963 16117 16119
+ 1 16098
= 16099 16121
refl 16097
law 16123
subst 16122 3338 5 13791 16124
subst 16100 16101 16094 16120 16125
spec 13798 3188 13799
subst 16093 16097 16094 16126 16127
subst 16093 16094 15964 16095 16128
= 15613 70
refl 433
law 16131
subst 16130 432 15629 15839 16132
subst 16090 16091 15964 16129 16133
refl 434
law 16135
subst 16089 433 15964 16134 16136
subst 16054 16055 15965 16088 16137
refl 435
law 16139
subst 16053 434 15965 16138 16140
subst 15962 15966 15622 16052 16141
refl 436
law 16143
subst 15961 435 15622 16142 16144
subst 15617 15943 15880 15960 16145
subst 15617 15880 15623 15942 16146
subst 15617 15623 438 15879 16147
gen 16148
gen 16149
gen 16150
mp 442 15611 16151
intro 16152
* 1419 5
* 4904 1
s 16155
= 16154 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
= 58 394
imp 16164 89
all 16165
spec 11955 208 1882
spec 250 1 1882
mp 250 16167 16168
= 128 142
imp 16170 89
all 16171
imp 16172 89
spec 8129 127 8138
+ 208 5
= 16175 17
spec 451 5 1882
+ 6 17
= 16178 1
+ 51 13
+ 183 5
= 1 16181
= 16181 1
+ 3130 5
= 16184 1
+ 51 18
= 16186 246
refl 15156
law 16188
subst 16187 8 13 10634 16189
+ 3130 1
= 16191 3071
spec 15666 5 15667
spec 16192 1 16193
subst 16185 15156 16180 16190 16194
= 16181 13
refl 7
law 16197
subst 16196 6 3128 3174 16198
subst 16183 15664 16180 16195 16199
subst 16182 7 16180 16200 16198
+ 246 5
spec 15666 1 15667
spec 15665 5 16203
= 16178 42
= 6 1
spec 15 1 1882
spec 14 51 16207
= 1 3152
= 3152 1
s 5163
= 3160 208
add0 1
law 16213
refl 16211
law 16215
subst 16212 5163 1 16214 16216
addS 1 0
law 16218
subst 16210 16211 208 16217 16219
refl 5181
law 16221
subst 16209 5181 208 16220 16222
subst 16206 5181 246 16208 16223
refl 16175
law 16225
subst 16205 208 246 16224 16226
subst 16179 16202 16180 16204 16227
subst 16179 16180 7 16201 16228
subst 16179 7 17 1882 16229
mp 16176 16177 16230
intro 16231
mp 453 16174 16232
mp 16173 16233 1882
mp 1007 16169 16234
* 6460 5
s 15534
= 16236 16237
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
* 1419 1
* 1418 1418
* 1418 16246
s 16247
= 16245 16248
imp 16249 89
all 16250
= 246 1418
imp 16252 89
all 16253
imp 16254 89
spec 376 410 1882
spec 5684 394 5685
mp 5578 16257 5586
mp 8208 16258 1882
mp 16255 16256 16259
* 6671 5
s 15519
= 16261 16262
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
* 591 17
* 591 6459
* 16270 16271
+ 16272 5
* 6460 16273
= 16274 16237
imp 16275 89
all 16276
imp 16277 89
* 313 1418
* 2693 16279
+ 16280 1
spec 16267 16281 1882
* 1419 16281
* 4904 16280
s 16284
= 16283 16285
spec 16276 16280 1882
= 16274 1
* 1419 16280
+ 16289 16245
* 6460 16272
+ 16291 16236
= 16292 1
+ 16289 16248
* 6459 6459
* 6459 16295
s 16296
+ 16291 16297
= 16298 1
* 543 16280
s 16300
+ 16289 16301
* 1331 16272
s 16303
+ 16291 16304
= 16305 1
+ 1419 543
* 16307 16280
s 16308
+ 6460 1331
* 16310 16272
s 16311
* 1 16272
s 16313
= 16312 16314
= 1 4933
= 4933 1
+ 313 183
* 16318 542
s 16319
+ 591 313
* 16321 549
s 16322
= 16323 1
+ 1418 543
s 16325
= 1 16310
+ 6460 1
+ 6459 1
s 16329
= 16328 16330
spec 11 1418 1882
spec 16331 543 16332
refl 16307
law 16334
subst 16327 16307 16326 16333 16335
= 16323 208
* 16321 1
+ 601 318
= 16338 16339
+ 593 5
* 16341 1
+ 3649 59
= 16342 16343
all 16344
spec 80 313 1882
spec 16345 183 16346
spec 16340 542 16347
refl 16320
law 16349
subst 16337 16319 16325 16348 16350
subst 16324 16326 16307 16336 16351
s 9804
= 4933 16353
+ 313 17
s 16355
= 1 16321
addS 313 17
law 16358
refl 16318
law 16360
subst 16357 16318 16356 16359 16361
= 593 208
+ 591 127
= 1 16364
refl 16355
law 16366
subst 16365 16355 142 1882 16367
refl 591
law 16369
subst 16363 142 16355 16368 16370
subst 13925 16356 16318 16362 16371
refl 4904
law 16373
subst 16354 591 16318 16372 16374
subst 16317 16320 16307 16352 16375
subst 16316 4904 16307 16376 16374
refl 16309
law 16378
subst 16315 16307 4904 16377 16379
+ 16289 16300
s 16381
+ 16291 16303
s 16383
= 16384 208
= 1 16311
* 16310 1
* 6460 1
* 1331 1
+ 16388 16389
= 16387 16390
+ 6671 5
* 16392 1
* 6671 1
+ 16394 59
= 16393 16395
all 16396
spec 80 1419 1882
spec 16397 543 16398
spec 16391 16280 16399
refl 16308
law 16401
subst 16386 16308 16381 16400 16402
refl 16382
law 16404
subst 16385 16381 16308 16403 16405
addS 16289 16300
law 16407
subst 16306 16382 16309 16406 16408
subst 16306 16309 16285 16380 16409
+ 16291 208
= 16298 16411
= 1 16303
= 16303 1
* 183 2693
* 542 16279
* 16415 16416
* 549 16271
* 1 16418
= 16419 16296
* 313 16270
= 1 16421
= 16421 1
* 313 1492
* 591 4027
= 16425 601
refl 16424
law 16427
subst 16426 1492 542 1882 16428
+ 15967 3214
+ 7280 16430
+ 5 16431
= 1 16425
= 16425 1
+ 5 7280
* 3068 16435
* 3272 14346
= 16437 1
+ 16435 16430
+ 14346 1
+ 17 15683
= 16440 16441
spec 3096 7280 3097
spec 16442 16430 16443
* 51 16435
* 127 16435
+ 16445 16446
* 51 14346
* 142 14346
+ 16448 16449
= 16450 1
+ 16435 16446
+ 14346 16449
= 16453 16440
= 16449 1
+ 3214 15967
+ 1 1180
= 15651 16457
spec 15 3214 1882
spec 16458 15967 16459
* 127 7280
+ 163 16461
* 142 1185
+ 161 16463
= 16464 1
+ 3214 16461
+ 1180 16463
= 16467 15651
= 16463 1
* 5 378
* 17 1039
= 16471 70
refl 16470
law 16473
subst 16472 378 1185 7886 16474
* 3214 17
spec 7788 17 7794
* 163 17
* 161 127
= 16479 3227
refl 16478
law 16481
subst 16480 163 3214 7800 16482
= 1 16479
spec 7806 17 7812
subst 16484 16478 16461 16485 16482
subst 16469 16478 16476 16483 16486
subst 16469 16476 16470 16477 16487
subst 16469 16470 15967 16475 16488
refl 16466
law 16490
subst 16468 16461 15967 16489 16491
+ 1 16463
= 16464 16493
refl 16462
law 16495
subst 16494 163 3214 7800 16496
subst 16465 16466 16456 16492 16497
* 142 25
+ 161 945
= 16499 16500
* 394 8
+ 910 912
= 16502 16503
all 16504
spec 74 127 1882
spec 16505 5 16506
spec 16501 7280 16507
subst 16455 16462 16456 16498 16508
subst 16455 16456 16430 16460 16509
refl 16452
law 16511
subst 16454 16446 16430 16510 16512
+ 1 16449
= 16450 16514
= 16448 1
* 51 7280
+ 1473 16517
+ 4183 15100
= 16519 1
+ 5 16517
+ 17 15100
= 16522 25
spec 56 7280 1882
refl 16521
law 16525
subst 16523 16517 7280 16524 16526
+ 1 15100
= 16519 16528
refl 16518
law 16530
subst 16529 1473 5 15114 16531
subst 16520 16521 16435 16527 16532
spec 15121 7280 15127
subst 16516 16518 16435 16533 16534
refl 16447
law 16536
subst 16515 16445 16435 16535 16537
subst 16451 16452 16439 16513 16538
spec 15219 16435 15220
subst 16438 16447 16439 16539 16540
subst 16438 16439 16432 16444 16541
* 3068 1492
* 3272 4027
= 16544 15217
= 4027 1
* 3130 5
* 3068 17
= 16548 1
+ 1473 69
+ 4183 378
= 16551 1
+ 5 69
+ 17 378
= 16554 25
refl 16553
law 16556
subst 16555 69 7280 7281 16557
= 16551 15992
refl 16550
law 16560
subst 16559 1473 5 15114 16561
subst 16552 16553 16435 16558 16562
spec 6746 5 6747
subst 16549 16550 16435 16563 16564
= 4027 3188
refl 1492
law 16567
subst 16566 183 3130 6770 16568
subst 16546 16547 16435 16565 16569
refl 16543
law 16571
subst 16545 1492 16435 16570 16572
* 1 4027
= 16425 16574
subst 16575 313 3068 14704 16428
subst 16434 16543 16436 16573 16576
subst 16434 16436 16432 16542 16577
subst 16433 16424 16432 16578 16428
+ 5 3214
* 3130 16580
+ 17 1180
* 3068 16582
= 16583 1
+ 7280 15967
+ 16580 16585
+ 1185 16062
+ 16582 16587
= 16588 1
+ 3214 16585
+ 5 16590
+ 1180 16587
+ 17 16592
= 16593 25
= 16592 1
+ 7280 16456
+ 1180 16062
+ 1185 16597
= 16598 15683
refl 16596
law 16600
subst 16599 16456 16430 16460 16601
+ 1180 15683
+ 1185 15651
= 16603 16604
+ 7457 8
+ 7457 1
+ 5 16607
= 16606 16608
all 16609
spec 34 3214 1882
spec 16610 7280 16611
spec 16605 15967 16612
subst 16595 16596 16431 16602 16613
refl 16591
law 16615
subst 16594 16590 16431 16614 16616
+ 16582 1
+ 17 15651
= 16618 16619
spec 3096 3214 3097
spec 16620 16585 16621
subst 16589 16591 16432 16617 16622
* 51 16580
* 17 16580
+ 16624 16625
* 51 16582
* 127 16582
+ 16627 16628
= 16629 1
+ 16580 16625
+ 16582 16628
= 16632 16618
= 16628 1
+ 69 16098
* 127 1180
+ 378 16636
= 16637 1
+ 7280 16098
+ 1185 16636
= 16640 15683
= 16636 1
* 7280 127
spec 9929 127 9930
* 378 142
= 16645 3189
refl 16108
law 16647
subst 16646 69 7280 7281 16648
= 1 16645
spec 9939 127 9940
subst 16650 16108 16098 16651 16648
subst 16642 16108 16643 16649 16652
subst 16642 16643 15967 16644 16653
refl 16639
law 16655
subst 16641 16098 15967 16654 16656
+ 1 16636
= 16637 16658
refl 16635
law 16660
subst 16659 69 7280 7281 16661
subst 16638 16639 16585 16657 16662
* 127 25
+ 378 268
= 16664 16665
spec 14553 5 14554
spec 16666 3214 16667
subst 16634 16635 16585 16663 16668
refl 16631
law 16670
subst 16633 16625 16585 16669 16671
+ 1 16628
= 16629 16673
= 16627 1
+ 1473 15773
* 51 1180
+ 4183 16677
= 16678 1
+ 5 15773
+ 17 16677
= 16681 25
spec 56 3214 1882
refl 16680
law 16684
subst 16682 15773 3214 16683 16685
+ 1 16677
= 16678 16687
refl 16676
law 16689
subst 16688 1473 5 15114 16690
subst 16679 16680 16580 16686 16691
spec 15121 3214 15127
subst 16675 16676 16580 16692 16693
refl 16626
law 16695
subst 16674 16624 16580 16694 16696
subst 16630 16631 16586 16672 16697
spec 6746 16580 6747
subst 16584 16626 16586 16698 16699
subst 16584 16586 16432 16623 16700
* 3130 2693
* 3068 16270
= 16703 6744
= 16270 1
* 3272 17
= 16706 1
+ 4183 161
= 16708 1
+ 17 161
= 16710 25
refl 6733
law 16712
subst 16711 163 3214 7800 16713
+ 1 161
= 16708 16715
refl 6730
law 16717
subst 16716 1473 5 15114 16718
subst 16709 6733 16580 16714 16719
spec 15219 5 15220
subst 16707 6730 16580 16720 16721
= 16270 3188
refl 2693
law 16724
subst 16723 313 3068 14704 16725
subst 16705 6727 16580 16722 16726
refl 16702
law 16728
subst 16704 2693 16580 16727 16729
* 1 16270
= 16421 16731
refl 16415
law 16733
subst 16732 183 3130 6770 16734
subst 16423 16702 16581 16730 16735
subst 16423 16581 16432 16701 16736
subst 16423 16432 16424 16579 16737
subst 16423 16424 1418 16429 16738
subst 16422 16415 1418 16739 16734
* 6459 1
= 16741 16296
= 1 16418
= 16418 1
* 542 313
* 16745 1418
* 549 591
* 16747 6459
* 1 6459
= 16748 16749
spec 9805 313 9806
refl 16746
law 16752
subst 16750 16745 1418 16751 16753
= 1 16748
* 16747 1
* 549 601
= 16756 16757
spec 9833 313 9834
spec 16758 1418 16759
subst 16755 16746 16416 16760 16753
subst 16744 16746 16246 16754 16761
refl 16416
law 16763
subst 16743 16416 16246 16762 16764
refl 16247
law 16766
subst 16742 16246 16416 16765 16767
subst 16420 1418 16415 16740 16768
* 16270 1
* 1331 16770
* 16421 6272
= 16771 16772
* 4863 59
* 598 6411
= 16774 16775
all 16776
* 3663 59
* 1584 70
= 16778 16779
all 16780
all 16781
spec 384 183 1882
spec 16782 542 16783
spec 16777 2693 16784
spec 16773 16279 16785
subst 16414 16417 16247 16769 16786
refl 16300
law 16788
subst 16413 16300 16247 16787 16789
refl 16294
law 16791
subst 16412 16247 16300 16790 16792
subst 16299 16302 16285 16410 16793
+ 16291 1
= 16292 16795
refl 16290
law 16797
subst 16796 16245 16248 1882 16798
subst 16293 16294 16285 16794 16799
+ 16272 1
* 6460 16801
+ 16291 16388
= 16802 16803
* 6671 8
+ 16261 16394
= 16805 16806
all 16807
spec 74 1419 1882
spec 16808 16280 16809
spec 16804 1 16810
subst 16288 16290 16285 16800 16811
mp 16286 16287 16812
intro 16813
mp 16278 16282 16814
intro 16815
mp 16269 1882 16816
intro 16817
gen 16818
mp 16251 16260 16819
intro 16820
dne 16821
mp 16244 1882 16822
intro 16823
gen 16824
mp 16166 16235 16825
intro 16826
dne 16827
mp 16163 1882 16828
intro 16829
gen 16830
mp 408 1882 16831
intro 16832
dne 16833
intro 16834
intro 16835
intro 16836
intro 16837
gen 16838
gen 16839
gen 16840
gen 16841
mp 431 16153 16842
intro 16843
* 1039 69
= 16845 1
* 127 83
* 127 69
* 142 16848
= 16849 1
* 127 14646
* 161 163
= 1 16852
spec 7806 70 7812
refl 380
law 16855
subst 16853 380 16851 16854 16856
= 16849 945
= 16848 1
* 17 163
= 1 16860
= 16860 1
= 16860 70
refl 14646
law 16864
subst 16863 70 3188 3230 16865
subst 16862 16096 15963 16117 16866
subst 16861 14646 15963 16867 16865
* 17 64
= 16461 1
* 1 69
= 16470 59
refl 16871
law 16873
subst 16872 69 7280 7281 16874
* 3188 5
spec 7923 5 7924
* 70 5
= 16478 3188
refl 16878
law 16880
subst 16879 70 3188 3230 16881
= 1 16478
spec 7791 5 7934
subst 16883 16878 16869 16884 16881
subst 16870 16878 16876 16882 16885
subst 16870 16876 16871 16877 16886
subst 16870 16871 15963 16875 16887
= 16848 268
refl 83
law 16890
subst 16889 59 64 7208 16891
subst 16859 16869 15963 16888 16892
subst 16859 15963 14646 16868 16893
refl 16847
law 16895
subst 16858 83 14646 16894 16896
subst 16850 16851 380 16857 16897
spec 15036 59 15037
subst 16846 16847 380 16898 16899
gen 16900
gen 16901
gen 16902
gen 16903
mp 385 16844 16904
intro 16905
* 17 15618
s 16907
= 1611 16908
imp 16909 89
all 16910
imp 16911 89
s 59
* 6 16913
= 16914 371
spec 16910 16913 1882
s 64
* 208 16917
* 1 1
* 1 16919
s 16920
= 16918 16921
* 6 5
s 16923
* 4518 16924
= 16925 1
+ 16919 16920
+ 16919 16927
+ 16919 16928
+ 1 16929
+ 1 16930
+ 1 16931
+ 51 16932
+ 51 16933
* 208 208
* 208 16935
s 16936
* 6 6
* 6 16938
s 16939
= 1 16940
= 16940 1
+ 16933 51
+ 369 370
+ 369 16944
+ 369 16945
+ 5 16946
+ 5 16947
+ 5 16948
+ 51 16949
+ 16950 51
= 16951 1
+ 16932 51
+ 51 16953
+ 16949 51
+ 51 16955
= 16956 246
= 16955 1
+ 51 16931
+ 1 16959
spec 15157 16931 15159
+ 16931 51
+ 1 16962
+ 16948 51
+ 5 16964
= 16965 8
= 16964 1
+ 51 16930
+ 1 16968
spec 15157 16930 15159
+ 16930 51
+ 1 16971
+ 16947 51
+ 5 16973
= 16974 8
= 16973 1
+ 51 16929
+ 1 16977
spec 15157 16929 15159
+ 16929 51
+ 1 16980
+ 16946 51
+ 5 16982
= 16983 8
= 16982 1
+ 51 16928
+ 16919 16986
+ 369 246
+ 369 1
+ 51 16989
= 16988 16990
+ 15618 8
+ 15618 1
+ 5 16993
= 16992 16994
all 16995
spec 34 16919 1882
spec 16996 51 16997
spec 16991 16928 16998
+ 16928 51
+ 16919 17000
+ 16945 51
+ 369 17002
= 17003 16989
= 17002 1
+ 51 16927
+ 16919 17006
spec 16991 16927 16998
+ 16927 51
+ 16919 17009
+ 16944 51
+ 369 17011
= 17012 16989
= 17011 1
+ 51 16920
+ 16919 17015
spec 16991 16920 16998
+ 16920 51
+ 16919 17018
+ 370 51
+ 369 17020
= 17021 16989
+ 370 1
+ 1 370
= 17023 17024
spec 15 16920 1882
spec 17025 51 17026
refl 17019
law 17028
subst 17022 17018 17015 17027 17029
+ 16944 1
+ 369 17023
= 17031 17032
+ 15618 5
+ 17034 1
= 17035 16992
all 17036
spec 23 16919 1882
spec 17037 16920 17038
spec 17033 51 17039
subst 17014 17019 17016 17030 17040
subst 17014 17016 17006 17017 17041
refl 17010
law 17043
subst 17013 17009 17006 17042 17044
+ 16945 1
+ 369 17031
= 17046 17047
spec 17037 16927 17038
spec 17048 51 17049
subst 17005 17010 17007 17045 17050
subst 17005 17007 16986 17008 17051
refl 17001
law 17053
subst 17004 17000 16986 17052 17054
+ 16946 1
+ 369 17046
= 17056 17057
spec 17037 16928 17038
spec 17058 51 17059
subst 16985 17001 16987 17055 17060
subst 16985 16987 16977 16999 17061
refl 16981
law 17063
subst 16984 16980 16977 17062 17064
+ 16947 1
+ 5 17056
= 17066 17067
spec 22 16929 13717
spec 17068 51 17069
subst 16976 16981 16978 17065 17070
subst 16976 16978 16968 16979 17071
refl 16972
law 17073
subst 16975 16971 16968 17072 17074
+ 16948 1
+ 5 17066
= 17076 17077
spec 22 16930 13717
spec 17078 51 17079
subst 16967 16972 16969 17075 17080
subst 16967 16969 16959 16970 17081
refl 16963
law 17083
subst 16966 16962 16959 17082 17084
+ 16949 1
+ 5 17076
= 17086 17087
spec 22 16931 13717
spec 17088 51 17089
subst 16958 16963 16960 17085 17090
subst 16958 16960 16933 16961 17091
refl 16954
law 17093
subst 16957 16953 16933 17092 17094
+ 16950 1
+ 51 17086
= 17096 17097
spec 15666 16932 15667
spec 17098 51 17099
subst 16952 16954 16934 17095 17100
s 16933
= 1 16951
+ 16933 0
s 17104
+ 16950 0
s 17106
= 17107 208
add0 16933
law 17109
refl 17105
law 17111
subst 17108 17104 16933 17110 17112
addS 16933 0
law 17114
subst 16952 17105 17102 17113 17115
refl 16943
law 17117
subst 17103 16943 17102 17116 17118
= 16940 208
= 16939 1
+ 1 16919
+ 1 17122
+ 51 17123
* 246 17124
+ 5 369
+ 5 17126
+ 51 17127
* 3128 17128
= 17129 1
+ 1 16928
+ 17124 17131
+ 5 16945
+ 17128 17133
= 17134 1
+ 17123 17131
+ 51 17136
+ 17127 17133
+ 51 17138
= 17139 246
= 17138 1
+ 17122 17131
+ 1 17142
+ 17126 17133
+ 5 17144
= 17145 8
= 17144 1
+ 16919 17131
+ 1 17148
+ 369 17133
+ 5 17150
= 17151 8
+ 369 8
+ 5 16989
= 17153 17154
spec 16996 1 16997
spec 17155 16928 17156
refl 17149
law 17158
subst 17152 17148 16930 17157 17159
+ 17126 1
= 17161 17154
spec 22 16919 13717
spec 17162 17131 17163
subst 17147 17149 16931 17160 17164
refl 17143
law 17166
subst 17146 17142 16931 17165 17167
+ 17127 1
+ 5 17161
= 17169 17170
spec 22 17122 13717
spec 17171 17131 17172
subst 17141 17143 16932 17168 17173
refl 17137
law 17175
subst 17140 17136 16932 17174 17176
+ 17128 1
+ 51 17169
= 17178 17179
spec 15666 17123 15667
spec 17180 17131 17181
subst 17135 17137 16933 17177 17182
* 51 17124
* 1 17124
+ 17184 17185
* 51 17128
* 5 17128
+ 17187 17188
= 17189 1
+ 17124 17185
+ 17128 17188
= 17192 17178
= 17188 1
* 1 17123
+ 52 17195
* 5 17127
+ 3338 17197
= 17198 1
+ 1 17195
+ 5 17197
= 17201 8
= 17197 1
* 1 17122
+ 16919 17204
* 5 17126
+ 369 17206
= 17207 16989
* 5 8
+ 369 59
= 17209 17210
spec 73 1 3348
spec 17211 16919 17212
refl 17205
law 17214
subst 17208 17204 16927 17213 17215
spec 17211 17122 17212
subst 17203 17205 16928 17216 17217
refl 17200
law 17219
subst 17202 17195 16928 17218 17220
+ 1 17197
= 17198 17222
refl 17196
law 17224
subst 17223 52 1 3356 17225
subst 17199 17200 17131 17221 17226
spec 3363 17123 3364
subst 17194 17196 17131 17227 17228
refl 17191
law 17230
subst 17193 17185 17131 17229 17231
+ 1 17188
= 17189 17233
= 17187 1
* 51 17123
+ 5074 17236
* 51 17127
+ 5074 17238
= 17239 1
+ 51 17236
+ 51 17238
= 17242 246
= 17238 1
* 51 17122
+ 55 17245
* 51 17126
+ 1473 17247
= 17248 1
+ 1 17245
+ 5 17247
= 17251 8
= 17247 1
* 51 16919
+ 55 17254
* 51 369
+ 1473 17256
= 17257 1
+ 1 17254
+ 5 17256
= 17260 8
spec 56 16919 1882
refl 17259
law 17263
subst 17261 17254 16919 17262 17264
+ 1 17256
= 17257 17266
refl 17255
law 17268
subst 17267 55 1 3252 17269
subst 17258 17259 17122 17265 17270
spec 15125 1 15126
spec 15124 16919 17272
subst 17253 17255 17122 17271 17273
refl 17250
law 17275
subst 17252 17245 17122 17274 17276
+ 1 17247
= 17248 17278
refl 17246
law 17280
subst 17279 55 1 3252 17281
subst 17249 17250 17123 17277 17282
spec 15124 17122 17272
subst 17244 17246 17123 17283 17284
refl 17241
law 17286
subst 17243 17236 17123 17285 17287
+ 1 17238
= 17239 17289
refl 17237
law 17291
subst 17290 5074 51 5154 17292
subst 17240 17241 17124 17288 17293
spec 15791 17123 15792
subst 17235 17237 17124 17294 17295
refl 17186
law 17297
subst 17234 17184 17124 17296 17298
subst 17190 17191 17132 17232 17299
spec 3263 1 3264
spec 3262 17124 17301
subst 17130 17186 17132 17300 17302
subst 17130 17132 16933 17183 17303
* 246 16935
* 3128 16938
= 17306 3260
= 16938 1
* 246 246
* 3128 3128
= 17310 1
+ 246 17122
spec 15665 17122 16203
* 1 246
+ 15789 17314
* 51 3128
* 5 3128
+ 17316 17317
= 17318 1
+ 246 17314
+ 3128 17317
= 17321 15664
= 17317 1
+ 52 16919
+ 3338 369
+ 1 369
= 17325 17326
refl 17324
law 17328
subst 17327 52 1 3356 17329
spec 3363 1 3364
subst 17323 17324 17122 17330 17331
refl 17320
law 17333
subst 17322 17314 17122 17332 17334
+ 1 17317
= 17318 17336
= 17316 1
+ 5074 1473
= 17339 1
+ 51 55
+ 51 1473
= 17342 246
refl 17341
law 17344
subst 17343 55 1 3252 17345
+ 1 1473
= 17339 17347
refl 15790
law 17349
subst 17348 5074 51 5154 17350
subst 17340 17341 246 17346 17351
spec 15791 1 15792
subst 17338 15790 246 17352 17353
refl 17315
law 17355
subst 17337 15789 246 17354 17356
subst 17319 17320 17312 17335 17357
spec 3262 246 17301
subst 17311 17315 17312 17358 17359
subst 17311 17312 17124 17313 17360
* 246 208
* 3128 6
= 17363 3260
refl 17362
law 17365
subst 17364 208 246 16224 17366
* 1 6
= 16938 17368
refl 16935
law 17370
subst 17369 208 246 16224 17371
subst 17308 17362 17309 17367 17372
subst 17308 17309 17124 17361 17373
refl 17305
law 17375
subst 17307 16935 17124 17374 17376
* 1 16938
= 16939 17378
refl 16936
law 17380
subst 17379 208 246 16224 17381
subst 17121 17305 17125 17377 17382
subst 17121 17125 16933 17304 17383
refl 16937
law 17385
subst 17120 16936 16933 17384 17386
subst 16942 17102 16943 17119 17387
subst 16942 16943 16934 17101 17388
subst 16941 16937 16934 17389 17386
+ 51 246
+ 51 17122
* 17391 17392
+ 51 3128
+ 51 17126
* 17394 17395
= 17396 1
+ 1 17131
+ 51 17398
+ 17392 17399
+ 5 17133
+ 51 17401
+ 17395 17402
= 17403 1
+ 17122 17399
+ 51 17405
+ 17126 17402
+ 51 17407
= 17408 246
= 17407 1
+ 16919 17399
+ 1 17411
+ 369 17402
+ 5 17413
= 17414 8
= 17413 1
+ 16919 17398
+ 51 17417
+ 369 17401
+ 51 17419
= 17420 246
= 17419 1
spec 17155 17131 17156
subst 17422 17149 16931 17160 17423
refl 17418
law 17425
subst 17421 17417 16931 17424 17426
spec 16991 17398 16998
subst 17416 17418 16959 17427 17428
refl 17412
law 17430
subst 17415 17411 16959 17429 17431
spec 17162 17399 17163
subst 17410 17412 16960 17432 17433
subst 17410 16960 16933 16961 17434
refl 17406
law 17436
subst 17409 17405 16933 17435 17437
+ 17395 1
+ 51 17161
= 17439 17440
spec 15666 17122 15667
spec 17441 17399 17442
subst 17404 17406 16934 17438 17443
* 51 17392
* 246 17392
+ 17445 17446
* 51 17395
* 3128 17395
+ 17448 17449
= 17450 1
+ 17392 17446
+ 17395 17449
= 17453 17439
= 17449 1
+ 1 16927
+ 17392 17456
+ 5 16944
+ 17395 17458
= 17459 1
+ 17122 17456
+ 51 17461
+ 17126 17458
+ 51 17463
= 17464 246
= 17463 1
+ 16919 17456
+ 1 17467
+ 369 17458
+ 5 17469
= 17470 8
spec 17155 16927 17156
refl 17468
law 17473
subst 17471 17467 17131 17472 17474
spec 17162 17456 17163
subst 17466 17468 17398 17475 17476
refl 17462
law 17478
subst 17465 17461 17398 17477 17479
spec 17441 17456 17442
subst 17460 17462 17399 17480 17481
* 1 17392
+ 17445 17483
* 5 17395
+ 17448 17485
= 17486 1
+ 17392 17483
+ 17395 17485
= 17489 17439
= 17485 1
+ 52 17204
+ 3338 17206
= 17493 1
+ 1 17204
+ 5 17206
= 17496 8
refl 17495
law 17498
subst 17497 17204 16927 17213 17499
+ 1 17206
= 17493 17501
refl 17492
law 17503
subst 17502 52 1 3356 17504
subst 17494 17495 17456 17500 17505
spec 3363 17122 3364
subst 17491 17492 17456 17506 17507
refl 17488
law 17509
subst 17490 17483 17456 17508 17510
+ 1 17485
= 17486 17512
= 17448 1
+ 5074 17245
+ 5074 17247
= 17516 1
+ 51 17245
+ 51 17247
= 17519 246
refl 17518
law 17521
subst 17520 17245 17122 17274 17522
= 17516 17278
refl 17515
law 17525
subst 17524 5074 51 5154 17526
subst 17517 17518 17392 17523 17527
spec 15791 17122 15792
subst 17514 17515 17392 17528 17529
refl 17484
law 17531
subst 17513 17445 17392 17530 17532
subst 17487 17488 17457 17511 17533
spec 3262 17392 17301
subst 17455 17484 17457 17534 17535
subst 17455 17457 17399 17482 17536
refl 17452
law 17538
subst 17454 17446 17399 17537 17539
+ 1 17449
= 17450 17541
refl 17447
law 17543
subst 17542 17445 17392 17530 17544
subst 17451 17452 17400 17540 17545
* 17394 1
+ 55 3260
= 17547 17548
spec 3263 246 3264
spec 17549 17392 17550
subst 17397 17447 17400 17546 17551
subst 17397 17400 16934 17444 17552
* 208 1
s 17554
* 17391 17555
* 17394 16924
= 17557 17547
= 16924 1
+ 17122 51
+ 17126 51
= 17561 1
+ 51 16919
+ 1 17563
spec 15157 16919 15159
+ 16919 51
+ 1 17566
+ 369 51
+ 5 17568
= 17569 8
= 16989 17326
spec 15 16919 1882
spec 17571 51 17572
refl 17567
law 17574
subst 17570 17566 17563 17573 17575
spec 17162 51 17163
subst 17562 17567 17564 17576 17577
subst 17562 17564 17392 17565 17578
s 17122
= 1 17561
+ 17122 0
s 17582
+ 17126 0
s 17584
= 17585 208
add0 17122
law 17587
refl 17583
law 17589
subst 17586 17582 17122 17588 17590
addS 17122 0
law 17592
subst 17562 17583 17580 17591 17593
refl 17560
law 17595
subst 17581 17560 17580 17594 17596
= 16924 208
= 16923 1
* 246 1
* 3128 5
= 17601 1
+ 55 16919
+ 1473 369
= 17604 17326
refl 17603
law 17606
subst 17605 55 1 3252 17607
spec 3262 1 17301
subst 17602 17603 17122 17608 17609
= 16923 64
refl 17554
law 17612
subst 17611 208 246 16224 17613
subst 17599 17600 17122 17610 17614
refl 17555
law 17616
subst 17598 17554 17122 17615 17617
subst 17559 17580 17560 17597 17618
subst 17559 17560 17392 17579 17619
refl 17556
law 17621
subst 17558 17555 17392 17620 17622
* 1 16924
= 16925 17624
s 208
= 4518 1
+ 246 51
+ 3128 51
= 17629 1
+ 51 5181
+ 51 3152
= 17632 246
refl 17631
law 17634
subst 17633 5181 246 16208 17635
spec 15665 51 16203
subst 17630 17631 17391 17636 17637
s 246
= 1 17629
+ 246 0
s 17641
+ 3128 0
s 17643
= 17644 208
add0 246
law 17646
refl 17642
law 17648
subst 17645 17641 246 17647 17649
addS 246 0
law 17651
subst 17630 17642 17639 17650 17652
refl 17628
law 17654
subst 17640 17628 17639 17653 17655
= 4518 208
refl 17626
law 17658
subst 17657 208 246 16224 17659
subst 17627 17639 17628 17656 17660
subst 17627 17628 17391 17638 17661
* 17626 17555
refl 17663
law 17664
subst 17625 17626 17391 17662 17665
subst 16926 17556 17393 17623 17666
subst 16926 17393 16934 17553 17667
subst 16926 16934 16937 17390 17668
subst 16922 208 5 11143 17669
mp 16915 16916 17670
intro 17671
mp 16912 1882 17672
intro 17673
gen 17674
mp 211 11136 17675
intro 17676
dne 17677
intro 17678
gen 17679
mp 377 16906 17680
intro 17681
spec 213 1 1882
mp 207 17683 9290
intro 17684
gen 17685
mp 368 17682 17686
intro 17687
imp 346 89
all 17689
= 12447 17
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
imp 646 17695
imp 17696 89
imp 17697 89
all 17698
imp 17699 89
* 208 5
spec 330 17701 1882
spec 17700 17 17702
imp 654 89
all 17704
imp 17705 89
spec 17704 1 1882
imp 12454 654
* 411 1
+ 17709 5
= 17710 542
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 3992 17715
imp 17716 89
imp 17717 4001
all 17718
= 339 549
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
imp 337 17724
imp 17725 89
= 549 348
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
imp 337 17731
imp 17732 89
imp 17726 17733
all 17734
all 17735
spec 359 127 1882
spec 17736 17 17737
spec 17719 5 17738
spec 17708 1 17739
mp 346 17740 1882
mp 355 17707 17741
intro 17742
mp 17706 1882 17743
intro 17744
gen 17745
mp 17690 17703 17746
intro 17747
dne 17748
gen 17749
gen 17750
gen 17751
mp 366 17688 17752
intro 17753
mp 345 1882 12577
intro 17755
dne 17756
mp 337 1882 17757
mp 343 1882 1882
intro 17759
intro 17760
mp 345 1882 17761
intro 17762
dne 17763
spec 494 1 1882
= 1 12590
subst 17766 339 142 1882 12598
subst 9013 339 348 12599 17767
mp 349 17765 17768
intro 17769
mp 496 1882 17770
intro 17771
gen 17772
mp 342 17764 17773
intro 17774
dne 17775
mp 352 17758 17776
intro 17777
intro 17778
gen 17779
gen 17780
gen 17781
gen 17782
mp 360 17754 17783
intro 17784
= 319 183
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 317 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 329 17795
all 17796
= 11148 0
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
imp 11147 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
ind 329
+ 58 0
= 17809 0
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
imp 250 17814
imp 17815 89
spec 17805 0 1882
mp 250 1882 16168
* 208 0
+ 17819 0
= 17820 0
spec 17811 0 1882
* 6 0
+ 17823 0
= 17824 1
mul0 208
law 17826
add0 17819
law 17828
subst 17825 17819 0 17827 17829
mp 17821 17822 17830
intro 17831
mp 17813 17818 17832
intro 17833
mp 17816 17817 17834
intro 17835
mp 17807 17808 17836
+ 601 5
= 17838 313
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
imp 8121 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
mp 323 1882 1882
intro 17849
intro 17850
mp 325 1882 17851
intro 17852
dne 17853
+ 3649 5
= 17855 591
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 11174 17860
imp 17861 89
imp 17862 89
all 17863
imp 17864 89
= 6 313
imp 17866 89
= 4223 591
imp 17868 89
all 17869
imp 17870 89
+ 601 183
= 17872 313
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
imp 17871 17877
imp 17878 89
spec 17863 6 1882
imp 3151 89
= 4228 5
imp 17882 89
all 17883
imp 17884 89
imp 17881 17885
imp 4258 17886
spec 225 6 1882
spec 17887 313 17888
mp 11889 17889 1882
mp 17867 17890 1882
mp 17871 1882 17891
+ 318 6
= 17893 183
spec 17874 1 1882
+ 598 183
= 17896 1
s 319
s 12620
= 17899 208
refl 17898
law 17901
subst 17900 319 17 1882 17902
addS 318 5
law 17904
subst 17897 17898 183 17903 17905
mp 17894 17895 17906
intro 17907
mp 17876 17892 17908
intro 17909
mp 17879 17880 17910
intro 17911
mp 17865 1882 17912
intro 17913
+ 601 0
= 17915 313
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
imp 5678 17920
imp 17921 89
spec 17863 0 1882
spec 250 127 1882
mp 5678 1882 17924
* 313 208
+ 17926 0
= 17927 183
spec 17917 208 1882
+ 13037 0
= 17930 1
+ 318 313
= 12882 1
+ 64 1
+ 64 183
= 17934 17935
= 1 591
= 1 183
refl 6
law 17939
subst 17938 6 313 1882 17940
refl 313
law 17942
subst 17937 313 6 17941 17943
+ 58 6
refl 17945
law 17946
subst 17936 6 313 17944 17947
subst 17933 17893 183 17906 17948
mulS 313 1
law 17950
add0 17926
law 17952
subst 17931 17926 17932 17951 17953
subst 17931 17932 183 17949 17954
mp 17928 17929 17955
intro 17956
mp 17919 17925 17957
intro 17958
mp 17922 17923 17959
intro 17960
mp 17865 1882 17961
intro 17962
mp 17867 17914 17963
intro 17964
dne 17965
mp 17865 1882 17966
intro 17967
gen 17968
mp 322 17854 17969
intro 17970
dne 17971
intro 17972
mp 325 1882 12773
intro 17974
dne 17975
mp 317 17973 17976
mp 17848 1882 17977
intro 17978
gen 17979
mp 328 1882 17980
intro 17981
dne 17982
intro 17983
gen 17984
mp 17797 17837 17985
gen 17986
mp 331 17785 17987
intro 17988
= 8 313
imp 17990 89
all 17991
imp 17992 89
imp 17993 298
imp 259 17994
all 17995
imp 17996 302
imp 17997 89
imp 17998 89
imp 259 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 310 18004
all 18005
imp 791 298
imp 259 18007
all 18008
imp 18009 215
imp 18010 89
imp 18011 89
imp 259 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
ind 310
= 59 183
imp 18019 89
all 18020
imp 18021 89
imp 791 18022
imp 259 18023
all 18024
imp 117 89
imp 18025 18026
imp 18027 89
imp 18028 89
imp 250 18029
imp 18030 89
spec 18015 208 1882
spec 6920 1 6921
spec 6919 0 18033
mp 259 18034 1882
mp 791 18035 1882
mp 6978 6979 18036
intro 18037
dne 18038
intro 18039
intro 18040
gen 18041
mp 18025 1882 18042
mp 117 18043 12429
intro 18044
mp 18028 17818 18045
intro 18046
mp 18031 18032 18047
intro 18048
mp 18017 18018 18049
= 8 591
imp 18051 89
all 18052
imp 18053 89
imp 18054 298
imp 259 18055
all 18056
imp 665 89
imp 18057 18058
imp 18059 89
imp 18060 89
imp 259 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
* 5 183
= 246 18067
imp 18068 89
all 18069
imp 18070 89
* 17 313
= 59 18072
imp 18073 89
all 18074
imp 18075 89
imp 17993 18076
imp 259 18077
all 18078
= 128 18067
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
imp 18079 18084
imp 18085 89
imp 18086 89
imp 18071 18087
imp 18088 89
spec 18064 17368 1882
spec 266 1 1882
spec 265 6 18091
mp 259 18092 1882
spec 250 5 1882
mp 9310 18093 18094
mp 18071 1882 18095
imp 17938 89
spec 7294 183 7296
imp 393 446
imp 259 18099
spec 18100 1 1882
mp 259 18101 1882
spec 281 17 8122
spec 224 183 13134
mp 17993 18104 1882
mp 18097 18105 1882
mp 317 18103 18106
mp 294 18102 18107
mp 298 18098 18108
mp 18076 1882 18109
intro 18110
= 64 18067
spec 18074 5 1882
= 3188 18072
subst 779 1 183 1882 1937
* 1 313
= 318 18116
spec 66 183 1882
spec 18117 5 18118
subst 18114 183 1 18115 18119
mp 18112 18113 18120
intro 18121
mp 18076 1882 18122
intro 18123
mp 18097 18111 18124
intro 18125
dne 18126
intro 18127
intro 18128
gen 18129
mp 18079 1882 18130
= 8 18067
imp 18132 89
all 18133
imp 18134 89
spec 5613 1 5614
spec 13281 17368 18136
mp 136 18137 1882
spec 289 1 1882
spec 288 6 18139
mp 9310 18140 18094
mp 18135 18138 18141
mp 18083 18131 18142
intro 18143
mp 18086 18096 18144
intro 18145
mp 18089 18090 18146
intro 18147
intro 18148
mp 136 1882 1882
intro 18150
intro 18151
mp 303 1882 18152
intro 18153
dne 18154
mp 136 18149 18155
intro 18156
mp 301 1882 1882
intro 18158
intro 18159
mp 303 1882 18160
intro 18161
dne 18162
mp 301 18157 18163
intro 18164
mp 304 1882 1882
intro 18166
intro 18167
mp 306 1882 18168
intro 18169
dne 18170
mp 304 18165 18171
intro 18172
mp 306 1882 11855
intro 18174
dne 18175
mp 259 18173 18176
intro 18177
mp 307 18178 1882
mp 18066 1882 18179
intro 18180
gen 18181
mp 309 1882 18182
intro 18183
dne 18184
intro 18185
gen 18186
mp 18006 18050 18187
gen 18188
mp 312 17989 18189
intro 18190
+ 7309 1
= 18192 69
imp 18193 89
all 18194
imp 18195 89
= 25 7309
imp 18197 89
all 18198
imp 18199 89
= 128 14541
imp 18201 89
all 18202
imp 18203 89
+ 14541 1
= 18205 5
imp 18206 89
all 18207
imp 18208 89
imp 18209 136
imp 18204 18210
spec 13282 3338 13283
spec 18211 59 18212
= 5 3338
spec 13137 3338 13138
= 1 7309
refl 3338
law 18217
subst 18216 3338 5 13791 18218
mp 18214 18215 18219
mp 18200 18213 18220
= 18205 163
imp 18222 89
all 18223
imp 18224 89
imp 259 18225
imp 5249 18226
= 162 943
imp 18228 89
all 18229
imp 18230 89
imp 123 18231
imp 5253 18232
all 18233
= 8581 163
imp 18235 89
all 18236
imp 18237 89
imp 123 18238
imp 9008 18239
all 18240
all 18241
spec 172 5 1882
spec 18242 5 18243
spec 18234 51 18244
spec 18227 1 18245
mp 6259 18246 6840
mp 259 18247 1882
mp 18196 18221 18248
intro 18249
gen 18250
gen 18251
mp 290 18191 18252
intro 18253
+ 3156 1
= 18255 3152
imp 18256 89
all 18257
imp 18258 89
= 3297 18
imp 18260 89
all 18261
imp 18262 89
imp 18263 13279
all 18264
spec 181 5 1882
spec 18265 1 18266
spec 179 51 18267
= 184 3152
imp 18269 89
all 18270
imp 18271 89
= 18255 183
imp 18273 89
all 18274
imp 18275 89
+ 3080 1
= 18277 313
imp 18278 89
all 18279
imp 18280 89
= 18277 5
imp 18282 89
all 18283
imp 18284 89
imp 4258 18285
imp 18281 18286
+ 3082 1
= 18288 17
imp 18289 89
all 18290
imp 18291 89
= 18288 5
imp 18293 89
all 18294
imp 18295 89
imp 123 18296
imp 18292 18297
all 18298
spec 140 3152 1882
spec 18299 6 18300
spec 18287 5181 18301
= 3152 6
imp 3158 18285
spec 125 3152 1882
spec 18304 6 18305
subst 17938 6 3128 3174 17940
subst 3158 3128 6 18307 3155
mp 18303 18306 18308
mp 18276 18302 18309
= 7 3152
imp 18311 89
all 18312
imp 18313 89
imp 201 4258
imp 9021 18315
spec 5222 208 5223
spec 18316 5181 18317
mp 188 18318 1882
= 208 5181
imp 16206 201
spec 125 208 1882
spec 18321 5181 18322
subst 16209 5181 246 16208 16222
subst 16206 246 5181 18324 16224
mp 18320 18323 18325
mp 18314 18319 18326
mp 18272 18310 18327
mp 18259 18268 18328
intro 18329
gen 18330
gen 18331
mp 283 18254 18332
intro 18333
= 945 378
imp 18335 89
all 18336
imp 18337 89
* 127 64
= 18339 69
spec 18336 64 1882
* 142 7280
= 18342 1
* 268 5
* 943 17
= 18345 3188
refl 18344
law 18347
subst 18346 268 17 1882 18348
= 1 18345
spec 7906 5 7907
subst 18350 18344 18339 18351 18348
subst 18343 18344 69 18349 18352
mp 18340 18341 18353
intro 18354
mp 18338 1882 18355
intro 18356
gen 18357
mp 271 1882 18358
intro 18359
dne 18360
intro 18361
gen 18362
gen 18363
gen 18364
mp 280 18334 18365
intro 18366
+ 5074 1
= 18368 69
imp 18369 89
all 18370
imp 18371 89
= 246 5074
imp 18373 89
all 18374
imp 18375 89
= 18368 5
imp 18377 89
all 18378
imp 18379 89
imp 18380 259
imp 18376 18381
spec 6920 5074 6921
spec 18382 59 18383
= 51 5074
imp 11260 259
spec 125 51 1882
spec 18386 5074 18387
= 1 5074
refl 5074
law 18390
subst 18389 5074 51 5154 18391
mp 18385 18388 18392
mp 18376 18384 18393
= 18368 163
imp 18395 89
all 18396
imp 18397 89
imp 259 18398
imp 523 18399
= 13336 943
imp 18401 89
all 18402
imp 18403 89
imp 123 18404
imp 389 18405
all 18406
spec 13351 5 13352
spec 18407 51 18408
spec 18400 1 18409
mp 255 18410 1882
mp 259 18411 1882
mp 18372 18394 18412
intro 18413
intro 18414
gen 18415
gen 18416
mp 267 18367 18417
intro 18418
gen 9316
mp 251 18419 18420
intro 18421
imp 132 89
= 236 235
= 235 7754
imp 18425 8178
imp 16173 18426
= 7754 236
imp 18428 1054
imp 13279 18429
all 18430
spec 241 5 1882
spec 18431 17 18432
spec 18427 1 18433
imp 18058 393
spec 221 17 1882
spec 18435 5 18436
mp 18423 18437 1882
mp 405 18434 18438
* 127 6
= 1 18440
refl 235
law 18442
subst 18441 235 236 1882 18443
mp 18424 18439 18444
subst 839 5 17 18445 3183
mp 37 1882 18446
intro 18447
= 7754 235
imp 18449 3661
imp 147 18450
* 142 208
= 18452 236
imp 18453 8794
imp 1458 18454
all 18455
spec 241 17 1882
spec 18456 5 18457
spec 18451 1 18458
mp 132 18459 1882
mp 237 18460 1882
mp 37 1882 18461
intro 18462
mp 18423 18448 18463
intro 18464
dne 18465
intro 18466
gen 18467
gen 18468
gen 18469
mp 245 18422 18470
intro 18471
= 17368 0
= 142 143
= 1 13928
refl 6758
law 18476
subst 18475 6758 127 8526 18477
subst 18474 0 1 1938 18478
subst 3662 128 17 1882 18479
intro 18480
= 17934 0
= 14378 0
imp 18483 206
spec 233 64 1882
spec 18484 1 18485
+ 7280 5
= 18487 1
= 1 18067
mulS 1 5
law 18490
refl 17368
law 18492
subst 18489 17368 17934 18491 18493
subst 18488 17368 0 1882 18494
mp 18482 18486 18495
mp 206 18481 18496
intro 18497
+ 18440 17368
+ 18440 0
= 18499 18500
+ 1 18067
= 18502 5163
= 18067 0
imp 18503 18504
+ 1 18072
= 18506 13
= 18072 5
imp 18507 18508
all 18509
spec 46 17368 1882
spec 18510 0 18511
spec 18505 18440 18512
* 142 183
+ 18514 18067
= 18515 1
* 128 6
* 3238 183
= 18518 1
* 17 6
* 127 183
= 18521 1
+ 18514 0
= 1 18523
add0 18440
law 18525
refl 18500
law 18527
subst 18524 18500 18440 18526 18528
= 1 18514
refl 18440
law 18531
subst 18530 18440 18520 1882 18532
subst 18522 18440 18500 18529 18533
= 18518 6718
refl 18517
law 18536
subst 18535 128 17 1882 18537
subst 18519 18520 18500 18534 18538
+ 3214 127
+ 64 18540
+ 1 18541
= 1 18518
* 6752 3128
+ 5 142
* 18545 3130
= 18546 1
+ 1 64
+ 18548 18540
+ 16435 1
+ 5 14378
= 18550 18551
spec 22 64 13717
spec 18552 18540 18553
* 1 3128
* 127 3128
+ 18555 18556
* 5 3130
* 142 3130
+ 18558 18559
= 18560 1
+ 18548 18556
+ 16435 18559
= 18563 18550
= 18559 1
+ 127 3214
spec 3086 3214 3087
+ 14541 163
+ 7341 161
= 18569 1
+ 127 163
+ 142 161
= 18572 143
refl 18571
law 18574
subst 18573 163 3214 7800 18575
= 18569 16715
spec 53 127 1882
refl 18568
law 18579
subst 18577 14541 127 18578 18580
subst 18570 18571 18566 18576 18581
* 142 246
+ 7341 945
= 18583 18584
spec 16505 51 16506
spec 18585 5 18586
subst 18565 18568 18566 18582 18587
subst 18565 18566 18540 18567 18588
refl 18562
law 18590
subst 18564 18556 18540 18589 18591
+ 1 18559
= 18560 18593
= 18558 1
+ 52 64
+ 3338 7280
+ 1 7280
= 18597 18598
refl 18596
law 18600
subst 18599 52 1 3356 18601
spec 3363 5 3364
subst 18595 18596 18548 18602 18603
refl 18557
law 18605
subst 18594 18555 18548 18604 18606
subst 18561 18562 18549 18592 18607
* 18545 1
+ 59 945
= 18609 18610
spec 79 127 13839
spec 18611 3128 18612
subst 18547 18557 18549 18608 18613
subst 18547 18549 18542 18554 18614
* 6752 6
* 18545 183
= 18617 18609
refl 18616
law 18619
subst 18618 6 3128 3174 18620
spec 3086 1 3087
subst 18535 128 6752 18622 18537
subst 18519 18616 18544 18621 18623
subst 18519 18544 18542 18615 18624
subst 18543 18517 18542 18625 18537
+ 18540 18548
+ 1180 142
+ 18628 16435
= 18629 1
+ 64 127
+ 1 18631
+ 3214 18632
+ 7280 142
+ 5 18634
+ 1180 18635
= 18636 1
+ 3214 18631
+ 1 18638
+ 1180 18634
+ 5 18640
= 18641 8
+ 1180 14378
+ 7280 15651
= 18643 18644
spec 16610 64 16611
spec 18645 127 18646
refl 18639
law 18648
subst 18642 18638 18541 18647 18649
spec 16610 1 16611
spec 15653 18631 18651
subst 18637 18639 18542 18650 18652
+ 127 18548
+ 3214 18654
+ 142 16435
+ 1180 18656
= 18657 15651
= 18656 1
+ 127 64
+ 1 18660
+ 142 7280
+ 5 18662
= 18663 8
spec 3086 64 3087
refl 18661
law 18666
subst 18664 18660 18631 18665 18667
spec 3279 64 14152
subst 18659 18661 18632 18668 18669
refl 18655
law 18671
subst 18658 18654 18632 18670 18672
+ 18628 1
+ 1180 143
= 18674 18675
+ 7457 5
+ 18677 1
= 18678 16606
all 18679
spec 23 3214 1882
spec 18680 127 18681
spec 18676 18548 18682
subst 18630 18655 18633 18673 18683
subst 18630 18633 18542 18653 18684
+ 18540 17368
+ 18628 18067
= 18687 18674
= 18067 1
= 18067 59
subst 18690 6 3128 3174 18493
subst 18689 18555 18548 18604 18691
refl 18686
law 18693
subst 18688 17368 18548 18692 18694
= 18515 18502
= 18514 1
= 18514 945
subst 18698 6 3128 3174 18532
subst 18697 18556 18540 18589 18699
refl 18499
law 18701
subst 18696 18440 18540 18700 18702
subst 18516 18686 18627 18695 18703
subst 18516 18627 18542 18685 18704
subst 18516 18542 18517 18626 18705
subst 18516 18517 18500 18539 18706
mp 18501 18513 18707
mp 18473 18498 18708
mp 3661 1882 18709
intro 18710
gen 18711
mp 131 1882 18712
intro 18713
dne 18714
intro 18715
intro 18716
gen 18717
gen 18718
gen 18719
mp 242 18472 18720
intro 18721
+ 5 208
= 18723 0
= 208 0
imp 18724 18725
imp 232 18726
all 18727
= 5163 0
imp 18729 9270
ind 232
mp 18730 18731 9286
= 9 0
nz 8
law 18734
s 18
= 18736 1
+ 17 6
= 1 18738
addS 5 1
law 18740
refl 18723
law 18742
subst 18739 18723 9 18741 18743
subst 18737 18723 0 1882 18744
mp 18733 18735 18745
intro 18746
dne 18747
intro 18748
intro 18749
gen 18750
mp 18728 18732 18751
gen 18752
mp 234 18722 18753
intro 18754
spec 5222 1 5223
spec 8135 5 18756
spec 4499 1 4500
mp 123 18758 1882
mp 202 18759 1882
mp 201 18757 18760
mp 219 18761 1882
mp 5204 5205 18762
intro 18763
dne 18764
intro 18765
intro 18766
gen 18767
gen 18768
mp 230 18755 18769
intro 18770
mp 207 17683 1882
= 592 127
imp 18773 89
all 18774
imp 18775 89
spec 18774 1 1882
+ 591 5
= 18778 1
= 1 148
refl 150
law 18781
subst 18780 150 17 1882 18782
subst 819 17 150 18783 3672
= 18778 143
+ 51 6752
+ 127 208
+ 142 6
= 1 18788
= 18788 1
+ 142 3128
= 18791 1
+ 51 3238
= 18793 246
refl 3275
law 18795
subst 18794 128 6752 18622 18796
spec 3141 1 3147
subst 18792 3275 18786 18797 18798
= 18788 143
refl 18787
law 18801
subst 18800 208 246 16224 18802
subst 18790 3274 18786 18799 18803
subst 18789 18787 18786 18804 18802
+ 3068 1
+ 3272 5
= 18807 1
+ 3272 1
= 18809 3140
spec 15666 127 15667
spec 18810 1 18811
subst 18808 3275 18786 18797 18812
= 18778 13
refl 695
law 18815
subst 18814 313 3068 14704 18816
subst 18779 18806 18786 18813 18817
subst 18779 18786 18787 18805 18818
subst 18785 208 5 11143 18819
subst 18779 150 17 18784 18820
mp 8130 18777 18821
intro 18822
mp 18776 1882 18823
intro 18824
gen 18825
mp 211 18772 18826
intro 18827
dne 18828
mp 8133 1882 18829
intro 18830
= 127 128
= 1 6758
refl 2882
law 18834
subst 18833 2882 17 2884 18835
subst 18832 0 1 1938 18836
subst 6153 25 5 1882 18837
mp 37 1882 18838
intro 18839
dne 18840
mp 8133 1882 18841
intro 18842
mp 207 18831 18843
intro 18844
dne 18845
mp 8133 1882 18846
intro 18847
gen 18848
mp 122 1882 18849
intro 18850
dne 18851
intro 18852
intro 18853
gen 18854
gen 18855
mp 226 18771 18856
intro 18857
imp 201 89
= 8 183
imp 18860 89
all 18861
imp 18862 89
imp 18859 18863
all 18864
imp 221 18865
all 18866
imp 112 89
imp 18868 791
all 18869
ind 221
mp 112 1882 9223
intro 18872
dne 18873
intro 18874
gen 18875
mp 18870 18871 18876
spec 190 1 1882
spec 189 17 18878
spec 18435 1 1882
imp 665 8992
spec 190 17 1882
spec 18881 1 18882
mp 136 18883 1882
subst 5219 208 5 11143 18884
mp 8133 1882 18885
intro 18886
mp 302 18880 18887
mp 294 18879 18888
subst 18054 208 5 11143 18889
mp 8045 1882 18890
intro 18891
gen 18892
mp 211 18772 18893
intro 18894
dne 18895
mp 18863 1882 18896
intro 18897
spec 112 6 1882
subst 17993 0 1 1938 18899
mp 18863 1882 18900
intro 18901
mp 207 18898 18902
intro 18903
dne 18904
intro 18905
gen 18906
intro 18907
gen 18908
mp 18867 18877 18909
mp 222 18858 18910
intro 18911
imp 18725 89
= 6 208
imp 18914 89
all 18915
imp 18916 89
imp 18913 18917
imp 213 18918
all 18919
imp 9270 89
= 0 208
imp 18922 89
all 18923
imp 18924 89
imp 18921 18925
ind 213
mp 9270 1882 2239
intro 18928
dne 18929
intro 18930
mp 18926 18927 18931
= 208 208
spec 18915 1 1882
refl 208
law 18935
mp 18933 18934 18936
intro 18937
intro 18938
intro 18939
gen 18940
mp 18920 18932 18941
mp 214 18912 18942
intro 18943
mp 201 18757 1882
spec 125 1 1882
spec 124 5 18946
subst 839 5 1 1882 3183
mp 779 18947 18948
mp 219 18945 18949
mp 5204 5205 18950
intro 18951
intro 18952
gen 18953
gen 18954
mp 205 18944 18955
intro 18956
nz 1
law 18958
= 18723 3159
+ 1 6
= 18961 5163
= 6 0
imp 18962 18963
+ 1 183
= 18965 13
= 183 5
imp 18966 18967
all 18968
spec 46 208 1882
spec 18969 0 18970
spec 18964 5 18971
= 18738 1
= 1 2882
refl 3159
law 18975
subst 18974 3159 5 3164 18976
subst 16183 5 3159 18977 1882
+ 17 3128
= 18979 1
spec 3072 1 3078
subst 18980 15156 16180 16190 18981
= 18738 25
subst 18983 208 246 16224 18743
subst 18973 15155 16180 18982 18984
subst 18973 16180 7 16201 18985
subst 18973 7 3159 18978 18986
mp 18960 18972 18987
mp 18725 18959 18988
mp 89 1882 18989
intro 18990
gen 18991
mp 194 1882 18992
intro 18993
dne 18994
intro 18995
gen 18996
mp 197 18957 18997
intro 18998
spec 9019 1 1882
+ 313 5
= 19001 208
= 1 150
refl 25
law 19004
subst 19003 25 5 1882 19005
subst 839 5 25 19006 3183
= 19001 1
+ 51 42
s 25
= 1 3057
= 3057 1
+ 42 51
= 3064 1
+ 1 3130
spec 15157 17 15159
+ 1 3156
= 3081 8
refl 19017
law 19019
subst 19018 3156 3130 6755 19020
+ 3060 1
= 19022 3074
spec 22 17 13717
spec 19023 51 19024
subst 19014 19017 19015 19021 19025
subst 19014 19015 19009 19016 19026
s 42
= 1 3064
+ 42 0
s 19030
= 3105 208
add0 42
law 19033
refl 19031
law 19035
subst 19032 19030 42 19034 19036
addS 42 0
law 19038
subst 19014 19031 19028 19037 19039
refl 19013
law 19041
subst 19029 19013 19028 19040 19042
= 3057 208
refl 19010
law 19045
subst 19044 25 42 10205 19046
subst 19012 19028 19013 19043 19047
subst 19012 19013 19009 19027 19048
subst 19011 19010 19009 19049 19046
+ 3068 5
= 19051 1
= 3133 246
refl 3071
law 19054
subst 19053 25 42 10205 19055
= 18806 3275
spec 15666 17 15667
spec 19057 1 19058
subst 19052 3071 19009 19056 19059
= 19001 13
refl 184
law 19062
subst 19061 183 3130 6770 19063
subst 19008 16191 19009 19060 19064
subst 19008 19009 19010 19050 19065
subst 19002 25 5 19007 19066
mp 185 19000 19067
intro 19068
mp 9021 1882 19069
intro 19070
gen 19071
mp 122 1882 19072
intro 19073
dne 19074
intro 19075
gen 19076
gen 19077
mp 191 18999 19078
intro 19079
spec 145 1 1882
+ 128 5
= 19082 18
= 3297 128
= 3238 127
imp 19084 19085
= 11414 8
= 11413 5
imp 19087 19088
all 19089
spec 40 128 1882
spec 19090 17 19091
spec 19086 5 19092
+ 3238 17
= 19094 1
+ 1 3060
+ 148 5
= 1 19097
= 19097 1
+ 3065 5
= 19100 1
+ 5 6752
spec 32 127 14009
+ 17 3238
= 19104 25
refl 3074
law 19106
subst 19105 128 6752 18622 19107
spec 3094 1 3098
subst 19101 3074 19102 19108 19109
subst 19101 19102 19096 19103 19110
= 19097 13
refl 174
law 19113
subst 19112 150 3060 3121 19114
subst 19099 19022 19096 19111 19115
subst 19098 174 19096 19116 19114
+ 6752 5
+ 18545 17
= 19119 1
+ 1 150
+ 5 148
= 19122 8
refl 19121
law 19124
subst 19123 150 3060 3121 19125
+ 18545 1
= 19127 3278
spec 22 127 13717
spec 19128 5 19129
subst 19120 19121 19096 19126 19130
= 19094 42
refl 19082
law 19133
subst 19132 128 6752 18622 19134
subst 19095 19118 19096 19131 19135
subst 19095 19096 174 19117 19136
subst 19095 174 18 1882 19137
mp 19083 19093 19138
mp 129 19081 19139
intro 19140
mp 147 1882 19141
intro 19142
gen 19143
mp 177 1882 19144
intro 19145
dne 19146
intro 19147
gen 19148
gen 19149
gen 19150
mp 182 19080 19151
intro 19152
+ 7758 1
= 19154 161
imp 19155 89
all 19156
imp 19157 89
* 542 142
+ 19159 1
= 19160 7758
imp 19161 89
all 19162
imp 19163 89
+ 3214 945
+ 7758 19165
= 19166 161
spec 19162 19165 1882
+ 1180 64
+ 19159 19169
= 19170 3227
= 1 13568
refl 505
law 19173
subst 19172 505 142 1882 19174
subst 1396 142 505 19175 9133
* 13568 5
+ 1180 19177
+ 19159 19178
* 13568 1
= 19179 19180
= 1 3238
refl 128
law 19183
subst 19182 128 17 1882 19184
subst 819 17 128 19185 3672
= 19179 1
+ 3214 7457
+ 3218 19188
+ 64 19189
* 505 128
* 13568 3238
= 1 19192
= 19192 1
+ 5 394
* 19195 6752
+ 17 542
* 19197 18545
= 19198 1
+ 64 3214
+ 3218 7457
+ 19200 19201
+ 7280 1180
+ 9923 7467
+ 19203 19204
= 19205 1
+ 3214 19201
+ 64 19207
+ 1180 19204
+ 7280 19209
= 19210 14378
+ 1180 13649
+ 9923 15651
= 19212 19213
spec 16610 3218 16611
spec 19214 7457 19215
refl 19208
law 19217
subst 19211 19207 19189 19216 19218
+ 19203 1
= 19220 18644
spec 14488 3214 14489
spec 19221 19201 19222
subst 19206 19208 19190 19219 19223
* 5 6752
* 394 6752
+ 19225 19226
* 17 18545
* 542 18545
+ 19228 19229
= 19230 1
+ 19200 19226
+ 19203 19229
= 19233 19220
= 19229 1
+ 912 7758
+ 7614 19159
= 19237 1
+ 3218 7758
+ 9923 19159
= 19240 13649
spec 14213 127 14214
refl 19239
law 19243
subst 19241 7758 7457 19242 19244
+ 1 19159
= 19237 19246
refl 19236
law 19248
subst 19247 912 3218 14215 19249
subst 19238 19239 19201 19245 19250
* 542 8
+ 7614 2327
= 19252 19253
spec 10950 1 10951
spec 19254 127 19255
subst 19235 19236 19201 19251 19256
refl 19232
law 19258
subst 19234 19226 19201 19257 19259
+ 1 19229
= 19230 19261
= 19228 1
+ 59 3214
+ 69 1180
= 19265 16457
refl 19264
law 19267
subst 19266 59 64 7208 19268
spec 13782 1 13783
spec 72 127 19270
subst 19263 19264 19200 19269 19271
refl 19227
law 19273
subst 19262 19225 19200 19272 19274
subst 19231 19232 19202 19260 19275
* 19197 1
+ 70 2327
= 19277 19278
* 150 1
+ 268 59
= 19280 19281
all 19282
spec 80 5 1882
spec 19283 394 19284
spec 19279 6752 19285
subst 19199 19227 19202 19276 19286
subst 19199 19202 19190 19224 19287
* 19195 128
* 19197 3238
= 19290 19277
refl 19289
law 19292
subst 19291 128 6752 18622 19293
* 1 3238
= 19192 19295
spec 10274 5 10275
refl 19191
law 19298
subst 19296 505 19195 19297 19299
subst 19194 19289 19196 19294 19300
subst 19194 19196 19190 19288 19301
subst 19193 19191 19190 19302 19299
+ 3218 3214
+ 64 19304
+ 7457 19305
+ 9923 1180
+ 7280 19307
+ 7467 19308
= 19309 1
+ 7457 19304
+ 64 19311
+ 7467 19307
+ 7280 19313
= 19314 14378
= 19313 1
+ 7457 3214
+ 3218 19317
+ 7467 1180
+ 9923 19319
= 19320 13649
+ 7467 1
+ 1 7467
= 19322 19323
spec 15 7457 1882
spec 19324 3214 19325
refl 19318
law 19327
subst 19321 19317 19188 19326 19328
+ 7467 13649
+ 9923 19322
= 19330 19331
+ 7563 8
+ 7563 1
+ 5 19334
= 19333 19335
all 19336
spec 34 7457 1882
spec 19337 3218 19338
spec 19332 3214 19339
subst 19316 19318 19189 19329 19340
refl 19312
law 19342
subst 19315 19311 19189 19341 19343
+ 7467 14378
+ 7280 19322
= 19345 19346
spec 19337 64 19338
spec 19347 19304 19348
subst 19310 19312 19190 19344 19349
* 505 1
+ 3214 19351
+ 7457 19352
+ 7467 19178
= 19354 19322
= 19178 1
+ 64 3218
+ 3214 19357
+ 7280 9923
+ 1180 19359
= 19360 1
+ 3214 3218
+ 64 19362
+ 1180 9923
+ 7280 19364
= 19365 14378
spec 16458 3218 16459
refl 19363
law 19368
subst 19366 19362 19304 19367 19369
spec 18645 3218 18646
subst 19361 19363 19305 19370 19371
= 19178 15651
= 19177 1
* 19195 1
* 19197 5
= 19376 1
+ 59 912
+ 69 7614
= 19379 1
+ 64 912
+ 7280 7614
= 19382 14378
refl 19381
law 19384
subst 19383 912 3218 14215 19385
= 19379 10919
refl 19378
law 19388
subst 19387 59 64 7208 19389
subst 19380 19381 19357 19386 19390
spec 19279 1 19285
subst 19377 19378 19357 19391 19392
= 19177 64
refl 19351
law 19395
subst 19394 505 19195 19297 19396
subst 19374 19375 19357 19393 19397
refl 19352
law 19399
subst 19373 19351 19357 19398 19400
subst 19356 19358 19305 19372 19401
refl 19353
law 19403
subst 19355 19352 19305 19402 19404
+ 1 19178
= 19179 19406
+ 7758 19352
refl 19408
law 19409
subst 19407 7758 7457 19242 19410
subst 19187 19353 19306 19405 19411
subst 19187 19306 19190 19350 19412
subst 19187 19190 19191 19303 19413
subst 19181 128 17 19186 19414
subst 19171 505 142 19176 19415
mp 19167 19168 19416
intro 19417
mp 19164 1882 19418
intro 19419
gen 19420
mp 131 1882 19421
intro 19422
dne 19423
mp 19158 1882 19424
intro 19425
gen 19426
mp 146 1882 19427
intro 19428
dne 19429
intro 19430
intro 19431
gen 19432
gen 19433
gen 19434
gen 19435
mp 173 19153 19436
intro 19437
+ 3043 1
= 19439 148
imp 19440 89
all 19441
imp 19442 89
+ 1780 1
= 19444 3043
imp 19445 89
all 19446
imp 19447 89
+ 3043 8
= 19449 148
spec 19446 8 1882
+ 1780 18
= 19452 6752
+ 13568 1
= 19452 19454
= 19452 1
+ 5 3197
+ 1 19457
+ 505 128
+ 13568 3238
= 1 19460
= 19460 1
+ 19195 6752
+ 19197 18545
= 19464 1
+ 1 3197
+ 5 19466
spec 32 3197 14009
+ 394 6752
+ 5 19469
+ 542 18545
+ 17 19471
= 19472 25
= 19471 1
+ 1 3043
+ 5 1780
= 19476 8
spec 10274 127 10275
refl 19475
law 19479
subst 19477 3043 3197 19478 19480
+ 549 8
+ 5 5885
= 19482 19483
all 19484
spec 34 394 1882
spec 19485 1 19486
spec 10162 127 19487
subst 19474 19475 19466 19481 19488
refl 19470
law 19490
subst 19473 19469 19466 19489 19491
+ 19197 1
+ 17 6260
= 19493 19494
spec 3096 394 3097
spec 19495 6752 19496
subst 19465 19470 19467 19492 19497
subst 19465 19467 19458 19468 19498
+ 19195 128
+ 19197 3238
= 19501 19493
refl 19500
law 19503
subst 19502 128 6752 18622 19504
+ 1 3238
= 19460 19506
refl 19459
law 19508
subst 19507 505 19195 19297 19509
subst 19462 19500 19463 19505 19510
subst 19462 19463 19458 19499 19511
subst 19461 19459 19458 19512 19509
+ 3197 13
+ 142 542
+ 19515 10612
= 19516 1
+ 1 19195
+ 127 19518
+ 5 19197
+ 142 19520
= 19521 1
+ 127 19195
+ 1 19523
+ 142 19197
+ 5 19525
= 19526 8
+ 142 25
= 19528 3093
spec 3145 5 3146
spec 19529 394 19530
refl 19524
law 19532
subst 19527 19523 19457 19531 19533
spec 3279 19195 14152
subst 19522 19524 19458 19534 19535
+ 394 13
+ 127 19537
+ 542 10612
+ 142 19539
= 19540 143
= 19539 1
+ 1 505
+ 5 13568
= 19544 8
refl 19543
law 19546
subst 19545 505 19195 19297 19547
spec 10162 5 19487
subst 19542 19543 19518 19548 19549
refl 19538
law 19551
subst 19541 19537 19518 19550 19552
+ 19515 1
+ 142 6260
= 19554 19555
= 10679 3142
all 19557
spec 23 127 1882
spec 19558 394 19559
spec 19556 13 19560
subst 19517 19538 19519 19553 19561
subst 19517 19519 19458 19536 19562
+ 3197 8
+ 19515 18
= 19565 19554
refl 19564
law 19567
subst 19566 8 13 10634 19568
+ 1 18
= 19452 19570
refl 19449
law 19572
subst 19571 3043 3197 19478 19573
subst 19456 19564 19514 19569 19574
subst 19456 19514 19458 19563 19575
subst 19456 19458 19459 19513 19576
subst 19455 128 17 19186 19577
subst 19453 505 142 19176 19578
mp 19450 19451 19579
intro 19580
mp 19448 1882 19581
intro 19582
gen 19583
mp 131 1882 19584
intro 19585
dne 19586
mp 19443 1882 19587
intro 19588
gen 19589
mp 146 1882 19590
intro 19591
dne 19592
intro 19593
intro 19594
gen 19595
gen 19596
gen 19597
gen 19598
mp 160 19438 19599
intro 19600
= 3277 17
spec 9006 8 1882
+ 394 18
= 19604 1
= 19604 13
= 1 11413
subst 19607 3238 127 1882 11532
subst 7045 127 3238 19608 7047
+ 1 18545
+ 11413 5
= 1 19611
= 19611 1
+ 11694 5
= 19614 1
+ 5 3085
spec 32 142 14009
+ 17 505
= 19618 25
spec 3288 1 3289
refl 3278
law 19621
subst 19619 143 3085 19620 19622
+ 11694 1
+ 17 1454
= 19624 19625
spec 3096 142 3097
spec 19626 1 19627
subst 19615 3278 19616 19623 19628
subst 19615 19616 19610 19617 19629
= 19611 13
spec 3288 5 3289
refl 3297
law 19633
subst 19631 3238 18545 19632 19634
subst 19613 19127 19610 19630 19635
subst 19612 3297 19610 19636 19634
+ 142 13
+ 394 10612
= 19639 1
+ 5 11413
= 19641 8
refl 19506
law 19643
subst 19642 3238 18545 19632 19644
spec 10163 1 10164
spec 3144 5 19646
subst 19640 19506 19610 19645 19647
= 19604 1454
refl 3277
law 19650
subst 19649 8 13 10634 19651
subst 19605 19638 19610 19648 19652
subst 19605 19610 3297 19637 19653
subst 19606 3238 127 19609 19654
subst 19605 128 17 19186 19655
mp 19602 19603 19656
intro 19657
mp 9008 1882 19658
intro 19659
gen 19660
mp 131 1882 19661
intro 19662
dne 19663
mp 13279 1882 19664
intro 19665
gen 19666
mp 131 1882 19667
intro 19668
dne 19669
intro 19670
intro 19671
gen 19672
gen 19673
gen 19674
mp 141 19601 19675
intro 19676
= 3159 1
spec 121 0 1882
= 2882 1
subst 19680 5 1 1882 3164
mp 19678 19679 19681
intro 19682
intro 19683
gen 19684
gen 19685
mp 126 19677 19686
intro 19687
= 5181 208
spec 115 51 1882
= 1 6
subst 19691 208 246 16224 18936
subst 16210 246 208 19692 16208
mp 19689 19690 19693
intro 19694
gen 19695
mp 118 19688 19696
intro 19697
spec 110 1 1882
mp 3 19699 8726
intro 19700
gen 19701
mp 113 19698 19702
intro 19703
= 5163 1
spec 105 0 1882
mp 19705 19706 16214
intro 19707
gen 19708
mp 108 19704 19709
intro 19710
* 1 0
= 19712 0
spec 100 0 1882
mul0 1
law 19715
mp 19713 19714 19716
intro 19717
gen 19718
mp 103 19711 19719
intro 19720
spec 95 1 1882
mp 56 19722 3252
intro 19723
gen 19724
mp 98 19721 19725
intro 19726
spec 90 51 1882
mp 53 19728 3356
intro 19729
gen 19730
mp 93 19727 19731
intro 19732
* 69 208
* 17 236
= 19734 19735
imp 84 19736
all 19737
* 59 0
* 5 19712
= 19739 19740
ind 84
* 69 0
= 19743 1
= 8514 70
= 1 9272
refl 19712
law 19747
subst 19746 19712 0 19716 19748
refl 9272
law 19750
subst 19745 0 19712 19749 19751
= 1 8514
mul0 5
law 19754
subst 19753 9272 0 19755 19751
subst 1896 9272 19740 19752 19756
mul0 59
law 19758
subst 19744 0 19740 19757 19759
mp 19741 19742 19760
* 378 6
= 19762 1
+ 82 69
* 378 5
+ 19765 378
= 19766 1
+ 83 69
+ 16848 378
= 19769 1
+ 59 5
* 17 19771
+ 69 17
* 127 19773
= 19774 268
= 1 18520
mulS 5 1
law 19777
refl 236
law 19779
subst 19776 236 19771 19778 19780
refl 19772
law 19782
subst 19775 19771 236 19781 19783
= 1 19774
* 127 804
+ 16848 268
= 19786 19787
spec 14553 59 14554
spec 19788 5 19789
subst 19785 19772 19768 19790 19783
subst 19770 19772 19735 19784 19791
= 19766 15992
refl 19764
law 19794
subst 19793 82 83 1882 19795
subst 19767 19768 19735 19792 19796
mulS 69 1
law 19798
subst 19763 19764 19735 19797 19799
intro 19800
gen 19801
mp 19738 19761 19802
gen 19803
gen 19804
mp 87 19733 19805
intro 19806
* 10644 5
= 19808 1
* 1 18
* 5 10644
= 19811 1
+ 3188 64
+ 3214 7280
= 19814 1
+ 70 64
+ 163 7280
= 19817 8474
spec 66 1 1882
spec 65 5 19819
refl 19816
law 19821
subst 19818 64 59 19820 19822
= 19814 18598
spec 65 17 19819
refl 19813
law 19826
subst 19824 3188 70 19825 19827
subst 19815 19816 77 19823 19828
spec 3347 5 3349
subst 19812 19813 77 19829 19830
* 10644 1
* 1 10644
= 19832 19833
spec 66 18 1882
spec 19834 1 19835
subst 19809 19810 77 19831 19836
gen 19837
gen 19838
gen 19839
mp 81 19807 19840
intro 19841
* 17 18723
+ 69 235
= 19843 19844
imp 72 19845
all 19846
* 5 5163
+ 59 9272
= 19848 19849
ind 72
* 17 3159
= 19852 1
= 69 1
+ 59 0
+ 69 0
= 19856 804
refl 19855
law 19858
subst 19857 0 9272 19756 19859
= 1 19856
add0 59
law 19862
subst 19861 19855 59 19863 19859
subst 19854 19855 19849 19860 19864
= 19852 70
refl 19848
law 19867
subst 19866 5163 1 16214 19868
subst 19853 59 19849 19865 19869
mp 19850 19851 19870
* 127 18738
= 19872 1
* 17 9
* 127 18736
= 19875 1
+ 68 17
* 127 18
+ 19878 127
= 19879 1
+ 71 17
+ 378 163
+ 19882 127
= 19883 1
+ 70 17
+ 69 19885
+ 163 127
+ 378 19887
= 19888 1008
mulS 17 1
law 19890
subst 18441 235 19885 19891 18443
refl 19886
law 19893
subst 19889 19885 235 19892 19894
+ 19882 1
+ 378 8474
= 19896 19897
+ 8779 1
+ 1039 8
= 19899 19900
all 19901
spec 23 69 1882
spec 19902 70 19903
spec 19898 17 19904
subst 19884 19886 19844 19895 19905
= 19879 6752
refl 19877
law 19908
subst 19907 68 71 1882 19909
subst 19880 19881 19844 19906 19910
mulS 17 8
law 19912
subst 19876 19877 19844 19911 19913
= 19872 268
refl 19843
law 19916
subst 19915 18723 9 18741 19917
subst 19873 19874 19844 19914 19918
intro 19919
gen 19920
mp 19847 19871 19921
gen 19922
gen 19923
mp 75 19842 19924
intro 19925
= 236 17701
imp 65 19927
all 19928
= 19712 48
ind 65
= 9272 1
subst 11344 48 0 11343 11346
subst 19932 0 48 19933 19716
mp 19930 19931 19934
= 18520 1
= 19773 1
+ 64 5
= 1 4515
spec 62 1 1882
spec 61 5 19940
refl 17701
law 19942
subst 19939 17701 19938 19941 19943
= 19773 42
refl 19771
law 19946
subst 19945 59 64 1882 19947
subst 19937 19938 17701 19944 19948
subst 19936 19771 17701 19949 19778
intro 19950
gen 19951
mp 19929 19935 19952
gen 19953
mp 67 19926 19954
intro 19955
* 6 208
+ 236 208
= 19957 19958
imp 61 19959
all 19960
+ 19712 0
= 17819 19962
ind 61
= 17823 1
+ 9272 0
= 1 19966
add0 19712
law 19968
refl 19962
law 19970
subst 19967 19962 19712 19969 19971
subst 1896 19712 19962 19972 19749
subst 19965 0 19962 19973 17827
mp 19963 19964 19974
* 183 6
= 19976 1
+ 1492 183
= 19978 1
+ 60 6
+ 69 5
+ 19981 183
= 19982 1
+ 60 5
s 19984
+ 19981 17
s 19986
= 19987 1
+ 19771 1
s 19989
+ 19773 5
s 19991
= 19992 1
+ 19771 208
+ 19773 6
= 19995 18961
refl 19994
law 19997
subst 19996 19771 236 19781 19998
= 1 19995
addS 19771 1
law 20001
subst 20000 19994 19990 20002 19998
subst 19993 19994 19958 19999 20003
= 19987 208
+ 19981 1
+ 804 5
= 20006 20007
+ 475 1
+ 1008 5
= 20009 20010
all 20011
spec 29 59 1882
spec 20012 1 20013
spec 20008 5 20014
refl 19985
law 20016
subst 20005 19984 19989 20015 20017
subst 19988 19990 19958 20004 20018
addS 60 5
law 20020
subst 19983 19985 19958 20019 20021
= 19978 18965
subst 20023 58 60 1882 17947
subst 19979 19980 19958 20022 20024
mulS 6 1
law 20026
subst 19977 17945 19958 20025 20027
intro 20028
gen 20029
mp 19961 19975 20030
gen 20031
mp 63 19956 20032
intro 20033
* 51 208
= 20035 208
imp 56 20036
all 20037
* 51 0
= 20039 0
ind 56
mul0 51
law 20042
mp 20040 20041 20043
* 51 6
= 20045 1
+ 55 51
+ 1473 51
= 20048 1
+ 55 0
s 20050
+ 1473 0
s 20052
= 20053 1
s 55
= 1474 208
refl 20055
law 20057
subst 20056 55 1 1882 20058
= 20053 208
add0 55
law 20061
refl 20051
law 20063
subst 20060 20050 55 20062 20064
subst 20054 20055 208 20059 20065
addS 55 0
law 20067
subst 20049 20051 208 20066 20068
mulS 51 1
law 20070
subst 20046 20047 208 20069 20071
intro 20072
gen 20073
mp 20038 20044 20074
mp 57 20034 20075
intro 20076
= 3338 1
+ 19712 1
+ 9272 5
= 20080 1
= 20080 13
refl 20079
law 20083
subst 20082 19712 0 19716 20084
subst 20081 2 1 8726 20085
mulS 1 0
law 20087
subst 20078 20079 1 20086 20088
gen 20089
mp 54 20077 20090
intro 20091
* 0 208
= 20093 0
imp 49 20094
all 20095
* 0 0
= 20097 0
ind 49
mul0 0
law 20100
mp 20098 20099 20101
* 0 6
= 20103 1
+ 48 0
+ 8729 0
= 20106 1
add0 48
law 20108
subst 20107 48 0 1882 20109
mulS 0 1
law 20111
subst 20104 20105 0 20110 20112
intro 20113
gen 20114
mp 20096 20102 20115
mp 50 20092 20116
intro 20117
= 128 25
imp 20119 3661
= 143 8
imp 20121 8794
all 20122
spec 40 17 1882
spec 20123 5 20124
spec 20120 1 20125
= 150 1
= 3060 1
spec 14 5 16207
subst 20128 13 8 20129 1882
subst 20127 42 8 20130 10205
mp 36 20126 20131
intro 20132
gen 20133
gen 20134
gen 20135
mp 47 20118 20136
intro 20137
+ 17 208
= 20139 18723
imp 20140 37
imp 38 20141
all 20142
= 3159 5163
imp 20144 119
ind 38
subst 19680 5163 1 16214 1882
subst 1055 3159 1 20147 18977
intro 20148
mp 20145 20146 20149
= 19010 9
inj 25 8
law 20152
= 3056 1
subst 20154 18723 9 18741 1882
= 1 3056
addS 17 1
law 20157
refl 20139
law 20159
subst 20156 20139 19010 20158 20160
subst 19012 20139 9 20155 20161
mp 20151 20153 20162
mp 36 1882 20163
intro 20164
intro 20165
gen 20166
mp 20143 20150 20167
gen 20168
gen 20169
mp 41 20138 20170
intro 20171
+ 127 18
= 20173 1
+ 10644 5
= 20175 1
+ 10612 1
+ 10729 1
= 20178 14405
spec 3096 17 3097
spec 20179 1 20180
= 20175 13
spec 6753 5 6754
refl 19
law 20184
subst 20182 18 10612 20183 20185
subst 20176 20177 31 20181 20186
= 1 20175
+ 10644 1
= 20189 14404
spec 3299 5 3300
spec 20190 1 20191
subst 20188 19 20 20192 20185
subst 20174 19 31 20187 20193
gen 20194
gen 20195
gen 20196
mp 35 20172 20197
intro 20198
+ 17 13
+ 150 17
= 1 20201
spec 3299 1 3300
spec 3095 5 20203
refl 26
law 20205
subst 20202 26 20200 20204 20206
= 20173 128
refl 20
law 20209
subst 20208 8 13 10634 20210
subst 20174 20200 26 20207 20211
subst 20176 20 26 20212 20192
gen 20213
gen 20214
gen 20215
mp 30 20199 20216
intro 20217
+ 18 208
+ 17 18723
= 20219 20220
imp 21 20221
all 20222
+ 8 0
+ 5 5163
= 20224 20225
ind 21
+ 18 0
= 20228 1
= 18 25
= 1 3159
refl 5163
law 20232
subst 20231 5163 1 16214 20233
refl 8
law 20235
subst 20230 1 5163 20234 20236
add0 8
law 20238
subst 20229 8 20225 20237 20239
mp 20226 20227 20240
+ 10644 6
= 20242 1
s 19
s 20175
= 20245 1
s 20
s 20173
= 20248 1
+ 17 9
+ 127 18736
= 20251 128
refl 20250
law 20253
subst 20252 9 18723 18744 20254
= 1 20251
addS 17 8
law 20257
subst 20256 20250 20247 20258 20254
subst 20249 20250 20220 20255 20259
= 20245 208
refl 20244
law 20262
subst 20261 19 20 1882 20263
subst 20246 20247 20220 20260 20264
addS 18 1
law 20266
subst 20243 20244 20220 20265 20267
intro 20268
gen 20269
mp 20223 20241 20270
gen 20271
gen 20272
mp 24 20218 20273
intro 20274
= 18723 16175
imp 14 20276
all 20277
= 5163 2
ind 14
= 1 10669
refl 2
law 20282
subst 20281 2 1 8726 20283
subst 19678 1 2 20284 16214
mp 20279 20280 20285
s 13
= 1 16178
spec 11 1 1882
spec 10 5 20289
subst 20288 16175 20287 20290 16226
= 18736 208
refl 9
law 20293
subst 20292 8 13 1882 20294
subst 18737 20287 16175 20291 20295
subst 18973 9 16175 20296 18741
intro 20297
gen 20298
mp 20278 20286 20299
gen 20300
mp 16 20275 20301
intro 20302
+ 6 208
s 18723
= 20304 20305
imp 10 20306
all 20307
+ 208 0
= 20309 16211
ind 10
+ 6 0
= 20312 1
subst 18914 1 5163 20234 18936
add0 208
law 20315
subst 20313 208 16211 20314 20316
mp 20310 20311 20317
+ 183 6
= 20319 1
s 7
s 16181
= 20322 1
s 9
s 18736
= 20325 208
refl 20324
law 20327
subst 20326 9 18723 18744 20328
= 20322 208
refl 20321
law 20331
subst 20330 7 9 1882 20332
subst 20323 20324 20305 20329 20333
addS 6 1
law 20335
subst 20320 20321 20305 20334 20336
intro 20337
gen 20338
mp 20308 20318 20339
gen 20340
mp 12 20303 20341
intro 20342
+ 0 208
= 20344 208
imp 3 20345
all 20346
+ 0 0
= 20348 0
ind 3
add0 0
law 20351
mp 20349 20350 20352
+ 0 6
= 20354 1
s 2
s 10669
= 20357 208
refl 20356
law 20359
subst 20358 2 1 1882 20360
addS 0 1
law 20362
subst 20355 20356 208 20361 20363
intro 20364
gen 20365
mp 20347 20353 20366
mp 4 20343 20367"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n2))) → False)) → False) → (((∀ n8 : Nat, ((n1 = ((n8 * (Nat.succ ((Nat.succ n5) * n2))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) → False)) → False) → (((∀ n8 : Nat, ((n1 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n7) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) * n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((n6 * n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((n7 * n9) = n8) → False)) → False)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n0 + n5) = n3) → False)) → False)) → ((((∀ n5 : Nat, (((n0 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False)) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n7) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) * n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((n6 * n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((n7 * n9) = n8) → False)) → False)))) → False)) → False) → False)) → False))))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False)))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n2)))) ∧ (∃ n8 : Nat, (n1 = ((n8 * (Nat.succ ((Nat.succ n5) * n2))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n2)))) ∧ (∃ n8 : Nat, (n1 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n5) * n8) = n7)) ∧ ((∃ n8 : Nat, ((n6 * n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) * n9) = n8)) → ((∃ n9 : Nat, ((n6 * n9) = n8)) → (∃ n9 : Nat, ((n7 * n9) = n8))))))))))))) → (((∃ n5 : Nat, ((n0 * n5) = n4)) → (∃ n5 : Nat, ((n0 + n5) = n3))) ∧ ((∃ n5 : Nat, ((n0 + n5) = n3)) → (∃ n5 : Nat, ((n0 * n5) = n4))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n5) * n8) = n7)) ∧ ((∃ n8 : Nat, ((n6 * n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) * n9) = n8)) → ((∃ n9 : Nat, ((n6 * n9) = n8)) → (∃ n9 : Nat, ((n7 * n9) = n8))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ 0) + n5) = n3))))))))))))) :=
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
