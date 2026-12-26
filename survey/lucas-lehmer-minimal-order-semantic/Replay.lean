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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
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
s 2
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 5 3
v n4
= 33 34
imp 35 7
all 36
imp 37 7
= 4 34
imp 39 7
all 40
imp 41 7
v n2
+ 2 43
v n3
= 44 45
imp 42 46
+ 34 3
= 48 2
imp 49 7
all 50
imp 51 7
= 43 0
imp 52 53
imp 54 7
imp 47 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
s 43
+ 73 3
= 74 13
imp 75 7
all 76
imp 77 7
s 11
+ 79 3
* 73 45
s 81
= 80 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 11
= 34 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
* 11 2
s 96
+ 97 3
s 73
* 99 45
s 100
= 98 101
imp 102 7
all 103
imp 104 7
* 3 101
+ 106 96
= 34 107
imp 108 7
all 109
imp 110 7
imp 111 7
imp 105 112
imp 113 7
imp 95 114
imp 78 115
all 116
all 117
s 45
+ 119 3
s 34
* 121 11
s 122
= 120 123
imp 124 7
all 125
imp 126 7
* 3 123
+ 128 45
= 43 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 118 137
imp 138 7
imp 139 7
imp 72 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
= 13 0
s 27
= 43 150
imp 149 151
+ 1 3
v n7
= 153 154
imp 155 7
all 156
imp 157 7
= 120 154
imp 159 7
all 160
imp 161 7
* 154 3
+ 163 45
= 164 150
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 158 171
imp 172 7
imp 152 173
imp 174 7
= 120 59
imp 176 7
all 177
imp 178 7
+ 64 45
= 43 180
imp 181 7
all 182
imp 183 7
imp 184 7
imp 179 185
imp 186 7
= 74 154
imp 188 7
all 189
imp 190 7
v n9
= 192 0
* 11 11
v n8
+ 194 195
= 3 196
imp 193 197
v n10
= 153 199
imp 200 7
all 201
imp 202 7
= 80 199
imp 204 7
all 205
imp 206 7
* 199 3
+ 208 11
* 43 43
+ 210 192
= 209 211
imp 212 7
all 213
imp 214 7
imp 215 7
imp 207 216
imp 217 7
imp 203 218
imp 219 7
imp 198 220
imp 221 7
s 119
* 223 34
s 224
= 80 225
imp 226 7
all 227
imp 228 7
* 3 225
+ 230 11
= 5 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 222 239
imp 240 7
imp 241 7
all 242
imp 243 7
imp 95 244
imp 191 245
all 246
all 247
s 5
* 249 11
s 250
= 153 251
imp 252 7
all 253
imp 254 7
* 3 251
+ 256 0
= 43 257
imp 258 7
all 259
imp 260 7
imp 261 7
imp 255 262
imp 263 7
imp 264 7
imp 248 265
imp 266 7
imp 267 7
imp 187 268
imp 269 7
imp 270 7
imp 175 271
imp 272 7
imp 273 7
all 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
* 1 45
s 283
= 4 284
imp 285 7
all 286
imp 287 7
* 3 284
+ 289 1
= 34 290
imp 291 7
all 292
imp 293 7
imp 294 7
imp 288 295
imp 296 7
= 153 59
imp 298 7
all 299
imp 300 7
+ 64 0
= 43 302
imp 303 7
all 304
imp 305 7
imp 306 7
imp 301 307
imp 308 7
+ 249 3
* 150 199
= 310 311
imp 312 7
all 313
imp 314 7
+ 121 3
* 249 195
s 317
= 316 318
imp 319 7
all 320
imp 321 7
* 3 318
+ 323 34
= 192 324
imp 325 7
all 326
imp 327 7
imp 328 7
imp 322 329
imp 330 7
* 249 13
s 332
= 120 333
imp 334 7
all 335
imp 336 7
* 3 333
+ 338 45
= 154 339
imp 340 7
all 341
imp 342 7
imp 343 7
imp 337 344
imp 345 7
s 249
* 347 195
s 348
= 74 349
imp 350 7
all 351
imp 352 7
* 3 349
+ 354 43
= 192 355
imp 356 7
all 357
imp 358 7
imp 359 7
imp 353 360
imp 361 7
* 347 13
s 363
= 80 364
imp 365 7
all 366
imp 367 7
* 3 364
+ 369 11
= 154 370
imp 371 7
all 372
imp 373 7
imp 374 7
imp 368 375
imp 376 7
v n14
= 74 378
imp 379 7
all 380
imp 381 7
= 80 378
imp 383 7
all 384
imp 385 7
imp 386 7
imp 382 387
imp 388 7
* 2 5
* 27 34
+ 390 391
v n15
* 393 11
+ 392 394
* 393 3
+ 45 396
= 395 397
imp 398 7
all 399
imp 400 7
imp 401 7
all 402
imp 403 7
* 2 34
+ 5 405
+ 406 394
+ 43 396
= 407 408
imp 409 7
all 410
imp 411 7
imp 412 7
all 413
imp 414 7
imp 415 7
imp 404 416
imp 417 7
imp 418 7
imp 389 419
imp 420 7
imp 377 421
imp 362 422
imp 346 423
imp 331 424
imp 315 425
all 426
all 427
all 428
all 429
all 430
* 150 5
s 432
* 433 45
s 434
= 4 435
imp 436 7
all 437
imp 438 7
* 3 435
+ 440 1
= 34 441
imp 442 7
all 443
imp 444 7
imp 445 7
imp 439 446
imp 447 7
* 433 11
s 449
= 153 450
imp 451 7
all 452
imp 453 7
* 3 450
+ 455 0
= 43 456
imp 457 7
all 458
imp 459 7
imp 460 7
imp 454 461
imp 462 7
imp 463 7
imp 448 464
imp 465 7
imp 466 7
imp 431 467
imp 468 7
imp 469 7
imp 309 470
imp 471 7
imp 472 7
imp 297 473
imp 474 7
imp 475 7
all 476
imp 477 7
imp 478 7
all 479
imp 480 7
imp 481 7
all 482
imp 483 7
imp 484 7
all 485
imp 486 7
* 2 199
= 310 488
imp 489 7
all 490
imp 491 7
imp 492 425
all 493
all 494
all 495
all 496
all 497
s 390
* 499 45
s 500
= 4 501
imp 502 7
all 503
imp 504 7
* 3 501
+ 506 1
= 34 507
imp 508 7
all 509
imp 510 7
imp 511 7
imp 505 512
imp 513 7
* 499 11
s 515
= 153 516
imp 517 7
all 518
imp 519 7
* 3 516
+ 521 0
= 43 522
imp 523 7
all 524
imp 525 7
imp 526 7
imp 520 527
imp 528 7
imp 529 7
imp 514 530
imp 531 7
imp 532 7
imp 498 533
imp 534 7
imp 535 7
imp 309 536
imp 537 7
imp 538 7
imp 297 539
imp 540 7
imp 541 7
all 542
imp 543 7
imp 544 7
all 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
imp 554 7
imp 487 555
imp 556 7
imp 282 557
imp 148 558
imp 57 559
imp 42 560
imp 38 561
imp 32 562
imp 26 563
all 564
all 565
all 566
all 567
all 568
imp 191 115
all 570
all 571
= 316 251
imp 573 7
all 574
imp 575 7
+ 256 34
= 43 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 576 582
imp 583 7
imp 584 7
imp 572 585
imp 586 7
imp 587 7
imp 72 588
imp 589 7
imp 590 7
all 591
imp 592 7
imp 593 7
all 594
imp 595 7
s 154
= 74 597
imp 598 7
all 599
imp 600 7
imp 601 115
all 602
all 603
* 347 11
s 605
= 120 606
imp 607 7
all 608
imp 609 7
* 3 606
+ 611 45
= 43 612
imp 613 7
all 614
imp 615 7
imp 616 7
imp 610 617
imp 618 7
imp 619 7
imp 604 620
imp 621 7
imp 622 7
imp 72 623
imp 624 7
imp 625 7
all 626
imp 627 7
imp 628 7
all 629
imp 630 7
= 310 199
imp 632 7
all 633
imp 634 7
v n13
= 74 636
imp 637 7
all 638
imp 639 7
= 80 636
imp 641 7
all 642
imp 643 7
imp 644 7
imp 640 645
imp 646 7
* 378 11
+ 392 648
* 378 3
+ 45 650
= 649 651
imp 652 7
all 653
imp 654 7
imp 655 7
all 656
imp 657 7
+ 406 648
+ 43 650
= 659 660
imp 661 7
all 662
imp 663 7
imp 664 7
all 665
imp 666 7
imp 667 7
imp 658 668
imp 669 7
imp 670 7
imp 647 671
imp 672 7
imp 377 673
imp 362 674
imp 346 675
imp 331 676
imp 635 677
all 678
all 679
all 680
all 681
all 682
* 249 45
s 684
= 4 685
imp 686 7
all 687
imp 688 7
* 3 685
+ 690 1
= 34 691
imp 692 7
all 693
imp 694 7
imp 695 7
imp 689 696
imp 697 7
imp 698 265
imp 699 7
imp 700 7
imp 683 701
imp 702 7
imp 703 7
imp 309 704
imp 705 7
imp 706 7
imp 297 707
imp 708 7
imp 709 7
all 710
imp 711 7
imp 712 7
all 713
imp 714 7
imp 715 7
all 716
imp 717 7
imp 718 7
all 719
imp 720 7
v n11
= 310 722
imp 723 7
all 724
imp 725 7
imp 726 677
all 727
all 728
all 729
all 730
all 731
s 13
* 733 45
s 734
= 4 735
imp 736 7
all 737
imp 738 7
* 3 735
+ 740 1
= 34 741
imp 742 7
all 743
imp 744 7
imp 745 7
imp 739 746
imp 747 7
* 733 11
s 749
= 153 750
imp 751 7
all 752
imp 753 7
* 3 750
+ 755 0
= 43 756
imp 757 7
all 758
imp 759 7
imp 760 7
imp 754 761
imp 762 7
imp 763 7
imp 748 764
imp 765 7
imp 766 7
imp 732 767
imp 768 7
imp 769 7
imp 309 770
imp 771 7
imp 772 7
imp 297 773
imp 774 7
imp 775 7
all 776
imp 777 7
imp 778 7
all 779
imp 780 7
imp 781 7
all 782
imp 783 7
imp 784 7
all 785
imp 786 7
imp 787 7
= 153 11
imp 789 7
all 790
imp 791 7
= 80 43
imp 793 7
all 794
imp 795 7
imp 635 425
all 797
all 798
all 799
all 800
all 801
imp 802 701
imp 803 7
imp 804 7
imp 309 805
imp 806 7
imp 807 7
imp 297 808
imp 809 7
imp 810 7
all 811
imp 812 7
imp 813 7
all 814
imp 815 7
imp 816 7
all 817
imp 818 7
imp 819 7
all 820
imp 821 7
imp 822 7
imp 796 823
imp 792 824
all 825
imp 788 826
imp 721 827
imp 631 828
imp 596 829
imp 42 830
all 831
all 832
all 833
all 834
= 74 199
imp 836 7
all 837
imp 838 7
imp 839 115
all 840
all 841
+ 597 3
s 195
* 844 11
s 845
= 843 846
imp 847 7
all 848
imp 849 7
* 3 846
+ 851 154
= 43 852
imp 853 7
all 854
imp 855 7
imp 856 7
imp 850 857
imp 858 7
imp 859 7
imp 842 860
imp 861 7
imp 862 7
imp 72 863
imp 864 7
imp 865 7
all 866
imp 867 7
imp 868 7
all 869
imp 870 7
s 199
s 872
= 74 873
imp 874 7
all 875
imp 876 7
imp 877 115
all 878
all 879
+ 733 3
s 844
s 882
* 883 11
s 884
= 881 885
imp 886 7
all 887
imp 888 7
* 3 885
+ 890 13
= 43 891
imp 892 7
all 893
imp 894 7
imp 895 7
imp 889 896
imp 897 7
imp 898 7
imp 880 899
imp 900 7
imp 901 7
imp 72 902
imp 903 7
imp 904 7
all 905
imp 906 7
imp 907 7
all 908
imp 909 7
+ 43 1
= 911 45
= 4 45
imp 913 7
all 914
imp 915 7
+ 2 11
= 917 43
imp 916 918
+ 45 3
= 920 2
imp 921 7
all 922
imp 923 7
= 11 0
imp 924 925
imp 926 7
imp 919 927
imp 928 7
= 5 0
imp 930 151
= 153 13
imp 932 7
all 933
imp 934 7
= 120 13
imp 936 7
all 937
imp 938 7
* 13 3
+ 940 45
= 941 150
imp 942 7
all 943
imp 944 7
imp 945 7
imp 939 946
imp 947 7
imp 935 948
imp 949 7
imp 931 950
imp 951 7
= 74 722
imp 953 7
all 954
imp 955 7
= 195 0
+ 194 154
= 3 958
imp 957 959
= 153 192
imp 961 7
all 962
imp 963 7
= 80 192
imp 965 7
all 966
imp 967 7
* 192 3
+ 969 11
+ 210 195
= 970 971
imp 972 7
all 973
imp 974 7
imp 975 7
imp 968 976
imp 977 7
imp 964 978
imp 979 7
imp 960 980
imp 981 7
imp 982 239
imp 983 7
imp 984 7
all 985
imp 986 7
imp 95 987
imp 956 988
all 989
all 990
s 192
* 992 11
s 993
= 153 994
imp 995 7
all 996
imp 997 7
* 3 994
+ 999 0
= 43 1000
imp 1001 7
all 1002
imp 1003 7
imp 1004 7
imp 998 1005
imp 1006 7
imp 1007 7
imp 991 1008
imp 1009 7
imp 1010 7
imp 187 1011
imp 1012 7
imp 1013 7
imp 952 1014
imp 1015 7
imp 1016 7
all 1017
imp 1018 7
imp 1019 7
all 1020
imp 1021 7
imp 1022 7
all 1023
imp 1024 7
= 43 1
imp 1026 18
imp 1026 7
= 4 11
imp 1029 7
all 1030
imp 1031 7
= 12 45
imp 1033 7
all 1034
imp 1035 7
= 12 34
imp 1037 7
all 1038
imp 1039 7
imp 1040 7
imp 796 1041
imp 1032 1042
all 1043
imp 1044 7
imp 1036 1045
imp 1046 7
imp 1047 7
imp 1032 1048
imp 1049 7
imp 1028 1050
imp 1051 7
imp 1027 1052
imp 1053 7
= 310 636
imp 1055 7
all 1056
imp 1057 7
imp 207 7
imp 839 1059
imp 1060 7
* 722 11
+ 392 1062
* 722 3
+ 45 1064
= 1063 1065
imp 1066 7
all 1067
imp 1068 7
imp 1069 7
all 1070
imp 1071 7
+ 406 1062
+ 43 1064
= 1073 1074
imp 1075 7
all 1076
imp 1077 7
imp 1078 7
all 1079
imp 1080 7
imp 1081 7
imp 1072 1082
imp 1083 7
imp 1084 7
imp 1061 1085
imp 1086 7
imp 377 1087
imp 362 1088
imp 346 1089
imp 331 1090
imp 1058 1091
all 1092
all 1093
all 1094
all 1095
all 1096
* 844 45
s 1098
= 4 1099
imp 1100 7
all 1101
imp 1102 7
* 3 1099
+ 1104 1
= 34 1105
imp 1106 7
all 1107
imp 1108 7
imp 1109 7
imp 1103 1110
imp 1111 7
= 153 846
imp 1113 7
all 1114
imp 1115 7
+ 851 0
= 43 1117
imp 1118 7
all 1119
imp 1120 7
imp 1121 7
imp 1116 1122
imp 1123 7
imp 1124 7
imp 1112 1125
imp 1126 7
imp 1127 7
imp 1097 1128
imp 1129 7
imp 1130 7
imp 309 1131
imp 1132 7
imp 1133 7
imp 297 1134
imp 1135 7
imp 1136 7
all 1137
imp 1138 7
imp 1139 7
all 1140
imp 1141 7
imp 1142 7
all 1143
imp 1144 7
imp 1145 7
all 1146
imp 1147 7
= 80 5
imp 1149 7
all 1150
imp 1151 7
= 80 722
imp 1153 7
all 1154
imp 1155 7
imp 1156 7
imp 956 1157
imp 1158 7
v n12
* 1160 11
+ 392 1161
* 1160 3
+ 45 1163
= 1162 1164
imp 1165 7
all 1166
imp 1167 7
imp 1168 7
all 1169
imp 1170 7
+ 406 1161
+ 43 1163
= 1172 1173
imp 1174 7
all 1175
imp 1176 7
imp 1177 7
all 1178
imp 1179 7
imp 1180 7
imp 1171 1181
imp 1182 7
imp 1183 7
imp 1159 1184
imp 1185 7
imp 377 1186
imp 362 1187
imp 346 1188
imp 331 1189
imp 635 1190
all 1191
all 1192
all 1193
all 1194
all 1195
imp 1196 701
imp 1197 7
imp 1198 7
imp 309 1199
imp 1200 7
imp 1201 7
imp 297 1202
imp 1203 7
imp 1204 7
all 1205
imp 1206 7
imp 1207 7
all 1208
imp 1209 7
imp 1210 7
all 1211
imp 1212 7
imp 1213 7
all 1214
imp 1215 7
imp 1216 7
imp 1152 1217
imp 792 1218
all 1219
imp 1220 7
imp 1148 1221
imp 1222 7
imp 1054 1223
imp 1025 1224
imp 929 1225
imp 912 1226
imp 910 1227
imp 871 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
imp 835 1235
imp 569 1236"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 70 5
imp 226 89
all 227
imp 228 89
= 5 51
imp 230 89
s 51
+ 232 1
= 233 5
imp 234 89
all 235
imp 236 89
= 59 17
imp 238 89
all 239
imp 240 89
= 1 51
imp 242 89
= 1 5
imp 243 244
imp 241 245
all 246
imp 247 89
imp 237 248
imp 249 89
imp 250 89
imp 197 251
imp 231 252
imp 229 253
all 254
all 255
= 233 17
imp 257 89
all 258
imp 259 89
imp 196 251
imp 260 261
imp 229 262
all 263
all 264
imp 244 89
imp 266 89
imp 243 267
imp 268 89
imp 269 89
imp 241 270
imp 271 89
imp 272 89
all 273
imp 274 89
imp 251 275
imp 237 276
all 277
= 48 5
imp 279 89
all 280
imp 281 89
imp 282 201
all 283
= 5 0
imp 285 89
imp 202 286
imp 229 287
all 288
all 289
+ 51 1
= 291 5
imp 292 89
all 293
imp 294 89
= 25 69
imp 296 89
all 297
imp 298 89
imp 295 299
all 300
all 301
imp 202 118
imp 229 303
all 304
all 305
= 7 17
imp 307 89
all 308
imp 309 89
imp 310 89
imp 237 311
imp 312 89
imp 313 89
imp 241 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 251 319
imp 237 320
all 321
imp 241 89
imp 310 323
imp 237 324
all 325
imp 326 89
imp 237 327
imp 328 89
imp 250 329
imp 329 250
imp 331 89
imp 330 332
imp 333 89
all 334
* 122 1
= 336 17
imp 337 89
all 338
imp 339 89
= 336 5
imp 341 89
all 342
imp 343 89
imp 229 344
imp 340 345
all 346
all 347
all 348
= 59 122
imp 350 89
all 351
imp 352 89
imp 353 89
imp 310 354
imp 237 355
all 356
imp 357 89
imp 241 358
imp 359 89
imp 360 89
imp 237 361
imp 362 89
imp 363 250
all 364
all 365
imp 230 242
imp 231 363
imp 368 89
imp 367 369
imp 370 89
imp 371 250
all 372
imp 243 373
all 374
imp 183 118
all 376
all 377
* 51 5
s 379
= 233 380
imp 381 89
all 382
imp 383 89
* 1 380
+ 385 51
= 17 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
= 179 0
imp 394 89
all 395
imp 396 89
* 178 122
s 398
= 7 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 5
= 137 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
v n5
* 5 413
s 414
+ 415 1
s 178
* 417 122
s 418
= 416 419
imp 420 89
all 421
imp 422 89
* 1 419
+ 424 414
= 137 425
imp 426 89
all 427
imp 428 89
imp 429 89
imp 423 430
imp 431 89
imp 412 432
imp 397 433
all 434
all 435
imp 393 89
imp 436 437
imp 438 89
imp 439 89
imp 393 440
imp 441 89
imp 442 89
all 443
imp 444 89
imp 445 89
all 446
imp 447 89
all 448
= 291 6
imp 450 89
all 451
imp 452 89
all 453
= 291 17
imp 455 89
all 456
imp 457 89
= 291 69
imp 459 89
all 460
imp 461 89
imp 295 462
imp 458 463
all 464
all 465
= 336 69
imp 467 89
all 468
imp 469 89
imp 340 470
all 471
all 472
all 473
= 8 122
imp 475 89
all 476
imp 477 89
imp 478 241
imp 295 479
all 480
imp 131 89
imp 481 482
imp 483 89
imp 484 89
imp 295 485
imp 486 89
imp 487 89
all 488
imp 489 89
all 490
all 491
s 122
= 7 493
imp 494 89
all 495
imp 496 89
* 493 1
+ 498 5
= 499 17
imp 500 89
all 501
imp 502 89
imp 503 89
imp 497 504
imp 505 89
imp 506 89
all 507
imp 508 89
all 509
all 510
* 399 1
+ 512 5
= 513 137
imp 514 89
all 515
imp 516 89
imp 517 89
imp 403 518
imp 519 89
imp 520 412
all 521
all 522
all 523
all 524
imp 412 89
all 526
imp 527 89
all 528
all 529
all 530
imp 295 207
all 532
* 5 5
* 5 534
s 535
= 58 536
imp 537 89
all 538
imp 539 89
imp 295 540
all 541
* 122 17
* 543 59
* 158 70
= 544 545
all 546
all 547
all 548
all 549
= 291 137
imp 551 89
all 552
imp 553 89
= 8 137
imp 555 89
all 556
imp 557 89
= 59 413
imp 559 89
all 560
imp 561 89
imp 558 562
imp 295 563
all 564
= 25 122
imp 566 89
all 567
imp 568 89
* 178 413
s 570
* 571 5
* 493 413
s 573
* 574 1
s 575
= 572 576
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 310 583
imp 569 584
imp 565 585
imp 554 586
all 587
all 588
all 589
all 590
s 70
* 5 592
+ 593 1
* 17 594
s 595
s 69
* 597 592
= 596 598
all 599
all 600
all 601
imp 214 353
imp 295 603
all 604
= 7 122
imp 606 89
all 607
imp 608 89
* 6 137
s 610
* 611 1
* 493 137
s 613
* 614 17
s 615
= 612 616
imp 617 89
all 618
imp 619 89
imp 609 620
all 621
imp 622 89
all 623
imp 624 89
imp 605 625
imp 458 626
all 627
all 628
s 498
+ 543 5
* 630 631
+ 17 632
* 1 631
+ 634 17
* 635 493
+ 636 5
= 633 637
all 638
all 639
all 640
all 641
= 179 614
imp 643 89
all 644
imp 645 89
* 1 614
+ 647 17
= 413 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
* 614 1
= 656 5
imp 657 89
all 658
imp 659 89
+ 413 5
= 661 648
imp 662 89
all 663
imp 664 89
imp 665 89
imp 646 666
imp 667 89
imp 660 668
imp 655 669
all 670
all 671
all 672
all 673
all 674
= 291 122
imp 676 89
all 677
imp 678 89
= 59 137
imp 680 89
all 681
imp 682 89
imp 478 683
imp 295 684
all 685
= 5 648
imp 687 89
all 688
imp 689 89
imp 690 89
imp 646 691
imp 692 89
= 179 413
imp 694 89
all 695
imp 696 89
v n6
* 178 698
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n7
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
= 122 707
imp 715 89
all 716
imp 717 89
imp 718 89
imp 704 719
imp 720 89
imp 714 721
imp 697 722
all 723
all 724
imp 725 89
imp 693 726
imp 727 89
imp 728 89
all 729
imp 730 89
imp 478 731
imp 686 732
imp 679 733
all 734
all 735
all 736
all 737
imp 412 558
all 739
all 740
all 741
all 742
imp 210 310
all 744
all 745
s 137
+ 747 1
s 413
= 748 749
imp 750 89
all 751
imp 752 89
* 747 5
+ 754 122
= 755 413
* 747 1
+ 757 17
= 758 413
imp 759 214
imp 756 760
imp 753 761
all 762
all 763
all 764
all 765
all 766
all 767
= 179 493
imp 769 89
all 770
imp 771 89
+ 498 17
= 773 137
imp 774 89
all 775
imp 776 89
imp 777 89
imp 772 778
imp 779 89
= 499 137
imp 781 89
all 782
imp 783 89
imp 784 89
imp 497 785
imp 786 89
imp 787 114
imp 780 788
all 789
all 790
all 791
all 792
imp 412 520
all 794
all 795
all 796
all 797
= 7 614
imp 799 89
all 800
imp 801 89
+ 647 5
= 413 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 802 808
imp 809 89
imp 810 114
imp 655 811
all 812
all 813
all 814
all 815
all 816
= 138 5
imp 818 89
all 819
imp 820 89
* 178 137
s 822
= 7 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 5
= 122 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 714 836
imp 697 837
all 838
all 839
imp 840 89
all 841
imp 842 89
imp 821 843
imp 481 844
imp 295 845
all 846
all 847
all 848
all 849
+ 493 1
s 754
= 851 852
imp 853 89
all 854
imp 855 89
* 1 852
+ 857 122
= 17 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 856 863
imp 864 89
= 179 698
imp 866 89
all 867
imp 868 89
* 178 705
s 870
= 7 871
imp 872 89
all 873
imp 874 89
v n8
* 1 871
+ 877 5
= 876 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 875 883
imp 884 89
imp 885 412
imp 869 886
all 887
all 888
imp 889 89
imp 865 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
all 898
all 899
all 900
all 901
* 178 876
s 903
= 7 904
imp 905 89
all 906
imp 907 89
v n9
* 1 904
+ 910 5
= 909 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 908 916
imp 917 89
imp 918 714
imp 697 919
all 920
all 921
= 179 122
imp 923 89
all 924
imp 925 89
= 413 829
imp 927 89
all 928
imp 929 89
imp 930 89
imp 827 931
imp 932 89
imp 933 714
imp 926 934
imp 922 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
* 5 705
s 944
+ 945 1
= 946 419
imp 947 89
all 948
imp 949 89
+ 424 944
= 137 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 950 956
imp 957 89
imp 412 958
imp 869 959
all 960
all 961
imp 865 89
imp 962 963
imp 964 89
imp 965 89
imp 393 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
s 698
= 179 975
imp 976 89
all 977
imp 978 89
imp 979 959
all 980
all 981
* 122 413
s 983
+ 984 1
s 747
* 986 5
s 987
= 985 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 983
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
imp 1001 89
imp 982 1002
imp 1003 89
imp 1004 89
imp 393 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 974 1013
all 1014
all 1015
all 1016
imp 974 89
all 1018
imp 1019 89
all 1020
all 1021
* 5 698
s 1023
+ 1024 1
= 1025 419
imp 1026 89
all 1027
imp 1028 89
+ 424 1023
= 137 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1029 1035
imp 1036 89
imp 412 1037
imp 397 1038
all 1039
all 1040
= 851 380
imp 1042 89
all 1043
imp 1044 89
+ 385 122
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 1053 89
imp 1041 1054
imp 1055 89
imp 1056 89
imp 393 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 242
all 1066
all 1067
= 851 988
imp 1069 89
all 1070
imp 1071 89
+ 993 122
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 982 1081
imp 1082 89
imp 1083 89
imp 393 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 179 705
imp 1093 89
all 1094
imp 1095 89
* 5 876
s 1097
+ 1098 1
= 1099 419
imp 1100 89
all 1101
imp 1102 89
+ 424 1097
= 137 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1103 1109
imp 1110 89
imp 412 1111
imp 1096 1112
all 1113
all 1114
* 749 5
s 1116
= 851 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 122
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1115 1131
imp 1132 89
imp 1133 89
imp 393 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
* 1 122
= 5 1143
imp 1144 89
imp 1142 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1092 1150
all 1151
all 1152
all 1153
= 748 1117
imp 1155 89
all 1156
imp 1157 89
+ 1122 137
= 17 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 1166 89
imp 1115 1167
imp 1168 89
imp 1169 89
imp 393 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1142 114
imp 1178 1179
all 1180
all 1181
all 1182
all 1183
* 5 909
s 1185
+ 1186 1
= 1187 419
imp 1188 89
all 1189
imp 1190 89
+ 424 1185
= 137 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
imp 412 1199
imp 869 1200
all 1201
all 1202
imp 1203 963
imp 1204 89
imp 1205 89
imp 393 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
+ 876 698
= 179 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 1200
all 1220
all 1221
* 413 122
s 1223
+ 1224 1
+ 698 137
s 1226
* 1227 5
s 1228
= 1225 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 1223
= 17 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
imp 1242 89
imp 1222 1243
imp 1244 89
imp 1245 89
imp 393 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1214 1254
all 1255
all 1256
imp 974 1257
all 1258
all 1259
all 1260
= 179 876
imp 1262 89
all 1263
imp 1264 89
imp 1265 1200
all 1266
all 1267
* 975 5
s 1269
= 748 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 137
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1268 1284
imp 1285 89
imp 1286 89
imp 393 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1096 1200
all 1296
all 1297
imp 1298 1131
imp 1299 89
imp 1300 89
imp 393 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 229
imp 1295 1310
imp 142 1311
all 1312
all 1313
all 1314
all 1315
all 1316
imp 974 295
all 1318
all 1319
imp 295 1320
all 1321
= 291 413
imp 1323 89
all 1324
imp 1325 89
imp 1309 118
imp 1295 1327
imp 142 1328
imp 1326 1329
all 1330
all 1331
all 1332
all 1333
all 1334
= 179 51
imp 1336 89
all 1337
imp 1338 89
imp 1339 433
all 1340
all 1341
* 232 5
s 1343
= 851 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 122
= 17 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
imp 1357 89
imp 1342 1358
imp 1359 89
imp 1360 89
imp 393 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
all 1369
= 179 232
imp 1371 89
all 1372
imp 1373 89
imp 1374 433
all 1375
all 1376
* 122 122
s 1378
+ 1379 1
s 232
* 1381 5
s 1382
= 1380 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 1378
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 89
imp 1377 1397
imp 1398 89
imp 1399 89
imp 393 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
all 1408
imp 371 241
all 1410
all 1411
imp 241 114
imp 229 1413
all 1414
all 1415
= 59 51
imp 1417 89
all 1418
imp 1419 89
imp 1420 242
all 1421
= 8 0
imp 1423 89
all 1424
imp 1425 89
imp 1426 201
all 1427
= 336 18
imp 1429 89
all 1430
imp 1431 89
imp 1432 344
imp 340 1433
all 1434
all 1435
all 1436
= 7 413
imp 1438 89
all 1439
imp 1440 89
* 51 122
s 1442
= 233 1443
imp 1444 89
all 1445
imp 1446 89
* 1 1443
+ 1448 51
= 137 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1447 1454
imp 1455 89
= 291 380
imp 1457 89
all 1458
imp 1459 89
+ 385 0
= 17 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1460 1466
imp 1467 89
+ 749 1
v n10
= 1469 1470
imp 1471 89
all 1472
imp 1473 89
* 749 876
s 1475
= 748 1476
imp 1477 89
all 1478
imp 1479 89
* 1 1476
+ 1481 137
= 909 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1480 1487
imp 1488 89
* 749 698
s 1490
= 851 1491
imp 1492 89
all 1493
imp 1494 89
* 1 1491
+ 1496 122
= 705 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1495 1502
imp 1503 89
s 749
* 1505 876
s 1506
= 179 1507
imp 1508 89
all 1509
imp 1510 89
* 1 1507
+ 1512 17
= 909 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1511 1518
imp 1519 89
* 1505 698
s 1521
= 7 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 5
= 705 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
v n11
= 179 1536
imp 1537 89
all 1538
imp 1539 89
= 7 1536
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1540 1545
imp 1546 89
* 232 413
* 1381 137
+ 1548 1549
v n12
* 1551 5
+ 1550 1552
* 1551 1
+ 122 1554
= 1553 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
* 232 137
+ 413 1563
+ 1564 1552
+ 17 1554
= 1565 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1562 1574
imp 1575 89
imp 1576 89
imp 1547 1577
imp 1578 89
imp 1535 1579
imp 1520 1580
imp 1504 1581
imp 1489 1582
imp 1474 1583
all 1584
all 1585
all 1586
all 1587
all 1588
* 749 122
s 1590
= 233 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 51
= 137 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
= 291 1117
imp 1605 89
all 1606
imp 1607 89
+ 1122 0
= 17 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 1616 89
imp 1604 1617
imp 1618 89
imp 1619 89
imp 1589 1620
imp 1621 89
imp 1622 89
imp 1468 1623
imp 1624 89
imp 1625 89
imp 1456 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1441 1641
imp 295 1642
all 1643
v n13
= 1469 1645
imp 1646 89
all 1647
imp 1648 89
= 179 1470
imp 1650 89
all 1651
imp 1652 89
= 7 1470
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1653 1658
imp 1659 89
* 1536 5
+ 1550 1661
* 1536 1
+ 122 1663
= 1662 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
+ 1564 1661
+ 17 1663
= 1672 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1671 1681
imp 1682 89
imp 1683 89
imp 1660 1684
imp 1685 89
imp 1535 1686
imp 1520 1687
imp 1504 1688
imp 1489 1689
imp 1649 1690
all 1691
all 1692
all 1693
all 1694
all 1695
s 876
* 1697 122
s 1698
= 233 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 51
= 137 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
* 1697 5
s 1713
= 291 1714
imp 1715 89
all 1716
imp 1717 89
* 1 1714
+ 1719 0
= 17 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1718 1725
imp 1726 89
imp 1727 89
imp 1712 1728
imp 1729 89
imp 1730 89
imp 1696 1731
imp 1732 89
imp 1733 89
imp 1468 1734
imp 1735 89
imp 1736 89
imp 1456 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
hyp
s 1381
* 1753 137
s 1470
s 1755
= 179 1756
imp 1757 89
all 1758
imp 1759 89
* 5 232
s 1761
+ 1762 1
= 1763 419
imp 1764 89
all 1765
imp 1766 89
+ 424 1761
= 137 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1767 1773
imp 1774 89
imp 412 1775
imp 1760 1776
all 1777
all 1778
+ 975 1
s 1697
s 1781
* 1782 5
s 1783
= 1780 1784
imp 1785 89
all 1786
imp 1787 89
* 1 1784
+ 1789 698
= 17 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1788 1795
imp 1796 89
imp 1797 89
imp 1779 1798
imp 1799 89
imp 1800 89
imp 393 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
* 1753 705
s 1810
+ 1811 1
= 1812 1784
imp 1813 89
all 1814
imp 1815 89
+ 1789 1810
= 17 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1816 1822
imp 1823 89
imp 1824 89
imp 1779 1825
imp 1826 89
imp 1827 89
imp 393 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
s 1536
s 1837
= 179 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 1776
all 1843
all 1844
* 1753 876
s 1846
+ 1847 1
s 909
s 1849
s 1850
* 1851 5
s 1852
= 1848 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 1846
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 89
imp 393 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 851 1853
imp 1879 89
all 1880
imp 1881 89
+ 1858 122
= 17 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 1890 89
imp 1845 1891
imp 1892 89
imp 1893 89
imp 393 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
* 1753 413
= 1903 1
imp 1902 1904
imp 1878 1905
s 1551
s 1907
= 179 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 1776
all 1913
all 1914
s 1756
* 1916 5
s 1917
= 748 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 137
= 17 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
imp 1915 1932
imp 1933 89
imp 1934 89
imp 393 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
= 851 1918
imp 1944 89
all 1945
imp 1946 89
+ 1923 122
= 17 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1947 1953
imp 1954 89
imp 1955 89
imp 1915 1956
imp 1957 89
imp 1958 89
imp 393 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 114
imp 1943 1968
all 1969
imp 1096 1776
all 1971
all 1972
imp 1973 1167
imp 1974 89
imp 1975 89
imp 393 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1973 1131
imp 1985 89
imp 1986 89
imp 393 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 114
imp 1984 1996
all 1997
all 1998
spec 1183 232 1752
spec 1999 1505 2000
spec 1970 1754 2001
spec 1906 122 2002
* 1563 232
* 1548 232
= 2005 1
+ 137 137
+ 137 2007
+ 137 2008
= 1 1903
+ 51 51
+ 51 2011
+ 51 2012
* 2013 137
* 2013 413
= 2015 1
* 51 137
* 2012 137
+ 2017 2018
* 51 413
* 2012 413
+ 2020 2021
= 2022 1
+ 137 2018
+ 413 2021
+ 413 1
= 2025 2026
= 2021 1
* 2011 137
+ 2017 2029
* 2011 413
+ 2020 2031
= 2032 1
+ 137 2029
+ 413 2031
= 2035 2026
= 2031 1
+ 2017 2017
+ 2020 2020
= 2039 1
+ 137 2017
+ 413 2020
= 2042 2026
spec 56 137 1752
refl 2041
law 2045
subst 2043 2017 137 2044 2046
+ 1 2020
= 2039 2048
refl 2038
law 2050
subst 2049 2017 137 2044 2051
subst 2040 2041 2007 2047 2052
* 2011 1
+ 55 55
= 2054 2055
+ 51 5
* 2057 1
+ 55 59
= 2058 2059
all 2060
spec 80 51 1752
spec 2061 51 2062
spec 2056 137 2063
subst 2037 2038 2007 2053 2064
refl 2034
law 2066
subst 2036 2029 2007 2065 2067
+ 1 2031
= 2032 2069
refl 2030
law 2071
subst 2070 2017 137 2044 2072
subst 2033 2034 2008 2068 2073
* 2012 1
+ 55 2054
= 2075 2076
spec 2061 2011 2062
spec 2077 137 2078
subst 2028 2030 2008 2074 2079
refl 2024
law 2081
subst 2027 2018 2008 2080 2082
+ 1 2021
= 2022 2084
refl 2019
law 2086
subst 2085 2017 137 2044 2087
subst 2023 2024 2009 2083 2088
* 2013 1
+ 55 2075
= 2090 2091
spec 2061 2012 2062
spec 2092 137 2093
subst 2016 2019 2009 2089 2094
* 1 413
= 1903 2096
= 1753 1
+ 2012 51
= 2099 1
+ 2011 51
+ 51 2101
= 2102 291
+ 2011 1
+ 51 291
= 2104 2105
+ 2057 1
+ 51 8
= 2107 2108
all 2109
spec 23 51 1752
spec 2110 51 2111
spec 2106 51 2112
refl 2102
law 2114
subst 2103 2101 2012 2113 2115
+ 2012 1
+ 51 2104
= 2117 2118
spec 2110 2011 2111
spec 2119 51 2120
subst 2100 2102 2013 2116 2121
s 2012
= 1 2099
+ 2012 0
s 2125
= 2126 203
add0 2012
law 2128
refl 2126
law 2130
subst 2127 2125 2012 2129 2131
addS 2012 0
law 2133
subst 2100 2126 2123 2132 2134
refl 2099
law 2136
subst 2124 2099 2123 2135 2137
= 1753 203
= 1381 1
s 2011
= 1 2101
= 2101 1
+ 2011 0
s 2144
= 2145 203
add0 2011
law 2147
refl 2145
law 2149
subst 2146 2144 2011 2148 2150
addS 2011 0
law 2152
subst 2143 2145 2141 2151 2153
refl 2101
law 2155
subst 2142 2101 2141 2154 2156
= 1381 203
= 1 2011
= 2011 1
+ 51 0
s 2161
= 2162 203
add0 51
law 2164
refl 2162
law 2166
subst 2163 2161 51 2165 2167
addS 51 0
law 2169
subst 2160 2162 232 2168 2170
refl 2011
law 2172
subst 2159 2011 232 2171 2173
refl 1381
law 2175
subst 2158 232 2011 2174 2176
subst 2140 2141 2101 2157 2177
subst 2140 2101 2012 2113 2178
refl 1753
law 2180
subst 2139 1381 2012 2179 2181
subst 2098 2123 2099 2138 2182
subst 2098 2099 2013 2122 2183
refl 1754
law 2185
subst 2097 1753 2013 2184 2186
subst 1904 2014 2009 2095 2187
subst 2010 1754 2009 2188 2186
* 2007 2011
+ 413 413
* 2191 2011
= 2192 1
+ 2007 2007
+ 2191 1
+ 413 2026
= 2195 2196
+ 698 5
+ 2198 1
+ 698 8
= 2199 2200
all 2201
spec 23 137 1752
spec 2202 137 2203
spec 2197 2007 2204
* 137 2011
+ 2206 2206
* 413 2011
+ 2208 2208
= 2209 1
+ 2007 2206
+ 2191 2208
= 2212 2195
= 2208 1
* 137 51
+ 2215 2215
* 413 51
+ 2217 2217
= 2218 1
+ 137 2215
+ 413 2217
= 2221 2026
spec 53 137 1752
refl 2220
law 2224
subst 2222 2215 137 2223 2225
+ 1 2217
= 2218 2227
refl 2216
law 2229
subst 2228 2215 137 2223 2230
subst 2219 2220 2007 2226 2231
* 413 291
* 413 1
+ 2217 2234
= 2233 2235
* 698 8
* 698 5
* 698 1
+ 2238 2239
= 2237 2240
all 2241
spec 74 137 1752
spec 2242 51 2243
spec 2236 51 2244
subst 2214 2216 2007 2232 2245
refl 2211
law 2247
subst 2213 2206 2007 2246 2248
+ 1 2208
= 2209 2250
refl 2207
law 2252
subst 2251 2206 2007 2246 2253
subst 2210 2211 2194 2249 2254
* 2191 1
+ 2234 2234
= 2256 2257
* 2198 1
+ 2239 59
= 2259 2260
all 2261
spec 80 137 1752
spec 2262 137 2263
spec 2258 2011 2264
subst 2193 2207 2194 2255 2265
subst 2193 2194 2009 2205 2266
* 2007 232
* 2191 232
= 2269 2256
refl 2268
law 2271
subst 2270 232 2011 2174 2272
* 1 232
= 2005 2274
= 1548 1
= 1548 2096
refl 1563
law 2278
subst 2277 232 2011 2174 2279
subst 2276 2029 2007 2065 2280
refl 2004
law 2282
subst 2275 1563 2007 2281 2283
subst 2006 2268 2190 2273 2284
subst 2006 2190 2009 2267 2285
subst 2006 2009 1754 2189 2286
= 179 1755
imp 2288 89
all 2289
imp 2290 89
imp 2291 1776
all 2292
all 2293
* 232 705
s 2295
+ 2296 1
* 1781 5
s 2298
= 2297 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 2295
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
imp 2312 89
imp 2294 2313
imp 2314 89
imp 2315 89
imp 393 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
= 179 1837
imp 2325 89
all 2326
imp 2327 89
imp 2328 1776
all 2329
all 2330
* 1850 5
s 2332
= 851 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 122
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2331 2347
imp 2348 89
imp 2349 89
imp 393 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
* 122 232
s 2359
+ 2360 1
= 2361 1853
imp 2362 89
all 2363
imp 2364 89
+ 1858 2359
= 17 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2373 89
imp 1845 2374
imp 2375 89
imp 2376 89
imp 393 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2358 2385
imp 869 1776
all 2387
all 2388
imp 2389 963
imp 2390 89
imp 2391 89
imp 393 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 979 1776
all 2401
all 2402
= 2361 988
imp 2404 89
all 2405
imp 2406 89
+ 993 2359
= 17 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
imp 2415 89
imp 2403 2416
imp 2417 89
imp 2418 89
imp 393 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2400 2427
all 2428
spec 1016 232 1752
spec 2429 749 2430
spec 2386 1563 2431
* 137 232
* 413 232
= 2434 1
= 1 1548
subst 2436 1563 2007 2281 2279
= 2434 2234
refl 2433
law 2439
subst 2438 232 2011 2174 2440
subst 2435 2206 2007 2246 2441
subst 2435 2007 1563 2437 2442
imp 1653 1776
all 2444
all 2445
s 705
+ 2447 1
= 2448 1714
imp 2449 89
all 2450
imp 2451 89
+ 1719 705
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 89
imp 2446 2461
imp 2462 89
imp 2463 89
imp 393 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 1540 1776
all 2473
all 2474
* 1849 5
s 2476
= 851 2477
imp 2478 89
all 2479
imp 2480 89
* 1 2477
+ 2482 122
= 17 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2481 2488
imp 2489 89
imp 2490 89
imp 2475 2491
imp 2492 89
imp 2493 89
imp 393 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
= 2361 2333
imp 2503 89
all 2504
imp 2505 89
+ 2338 2359
= 17 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2506 2512
imp 2513 89
imp 2514 89
imp 2331 2515
imp 2516 89
imp 2517 89
imp 393 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2502 2526
spec 2429 413 2430
spec 2527 137 2528
mp 2472 2529 1752
subst 2358 2433 1563 2443 2530
mp 2324 2432 2531
subst 1902 2004 1754 2287 2532
mp 1836 2003 2533
mp 1809 2534 1752
v n14
* 1753 2536
= 1469 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 1690
all 2542
all 2543
all 2544
all 2545
all 2546
* 1753 909
s 2548
* 2549 122
s 2550
= 233 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 51
= 137 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
* 2549 5
s 2565
= 291 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 0
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2579 89
imp 2564 2580
imp 2581 89
imp 2582 89
imp 2547 2583
imp 2584 89
imp 2585 89
imp 1468 2586
imp 2587 89
imp 2588 89
imp 1456 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
* 232 2536
= 1469 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 1690
all 2609
all 2610
all 2611
all 2612
all 2613
* 232 909
s 2615
* 2616 122
s 2617
= 233 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 51
= 137 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
* 2616 5
s 2632
= 291 2633
imp 2634 89
all 2635
imp 2636 89
* 1 2633
+ 2638 0
= 17 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2637 2644
imp 2645 89
imp 2646 89
imp 2631 2647
imp 2648 89
imp 2649 89
imp 2614 2650
imp 2651 89
imp 2652 89
imp 1468 2653
imp 2654 89
imp 2655 89
imp 1456 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2671 89
imp 2603 2672
= 413 0
= 17 1753
imp 2674 2675
= 291 698
imp 2677 89
all 2678
imp 2679 89
= 851 698
imp 2681 89
all 2682
imp 2683 89
+ 2239 122
= 2685 1753
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2684 2690
imp 2691 89
imp 2680 2692
imp 2693 89
imp 2676 2694
imp 2695 89
= 876 0
+ 534 705
= 1 2698
imp 2697 2699
= 291 909
imp 2701 89
all 2702
imp 2703 89
= 7 909
imp 2705 89
all 2706
imp 2707 89
* 909 1
+ 2709 5
* 17 17
+ 2711 876
= 2710 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2708 2717
imp 2718 89
imp 2704 2719
imp 2720 89
imp 2700 2721
imp 2722 89
s 493
* 2724 137
s 2725
= 7 2726
imp 2727 89
all 2728
imp 2729 89
* 1 2726
+ 2731 5
= 413 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2730 2737
imp 2738 89
imp 2739 89
imp 2723 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 412 2745
imp 1540 2746
all 2747
all 2748
= 291 2477
imp 2750 89
all 2751
imp 2752 89
+ 2482 0
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2753 2759
imp 2760 89
imp 2761 89
imp 2749 2762
imp 2763 89
imp 2764 89
imp 1053 2765
imp 2766 89
imp 2767 89
imp 2696 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
= 233 122
imp 2780 89
all 2781
imp 2782 89
+ 232 5
= 2784 17
imp 2783 2785
= 123 232
imp 2787 89
all 2788
imp 2789 89
imp 2790 285
imp 2791 89
imp 2786 2792
imp 2793 89
+ 1381 1
= 2795 5
imp 2796 89
all 2797
imp 2798 89
= 1 17
imp 243 2800
imp 353 2801
all 2802
imp 2803 89
imp 260 2804
imp 2805 89
= 2795 17
imp 2807 89
all 2808
imp 2809 89
= 70 137
imp 2811 89
all 2812
imp 2813 89
= 233 137
imp 2815 89
all 2816
imp 2817 89
+ 232 17
= 2819 122
imp 2818 2820
= 138 232
imp 2822 89
all 2823
imp 2824 89
= 17 0
imp 2825 2826
imp 2827 89
imp 2821 2828
imp 2829 89
= 698 0
imp 2831 2675
= 291 705
imp 2833 89
all 2834
imp 2835 89
= 851 705
imp 2837 89
all 2838
imp 2839 89
* 705 1
+ 2841 122
= 2842 1753
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
imp 2836 2849
imp 2850 89
imp 2832 2851
imp 2852 89
= 179 1551
imp 2854 89
all 2855
imp 2856 89
= 909 0
+ 534 876
= 1 2859
imp 2858 2860
= 291 1470
imp 2862 89
all 2863
imp 2864 89
* 1470 1
+ 2866 5
+ 2711 909
= 2867 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 1657 2873
imp 2874 89
imp 2865 2875
imp 2876 89
imp 2861 2877
imp 2878 89
imp 2879 2740
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 412 2884
imp 2857 2885
all 2886
all 2887
* 1755 5
s 2889
= 291 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 0
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
imp 2903 89
imp 2888 2904
imp 2905 89
imp 2906 89
imp 1053 2907
imp 2908 89
imp 2909 89
imp 2853 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
* 1753 1470
= 1469 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 1583
all 2927
all 2928
all 2929
all 2930
all 2931
s 1903
* 2933 122
s 2934
= 233 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 51
= 137 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
* 2933 5
s 2949
= 291 2950
imp 2951 89
all 2952
imp 2953 89
* 1 2950
+ 2955 0
= 17 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
imp 2963 89
imp 2948 2964
imp 2965 89
imp 2966 89
imp 2932 2967
imp 2968 89
imp 2969 89
imp 1468 2970
imp 2971 89
imp 2972 89
imp 1456 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
* 232 1470
= 1469 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 1583
all 2993
all 2994
all 2995
all 2996
all 2997
s 1548
* 2999 122
s 3000
= 233 3001
imp 3002 89
all 3003
imp 3004 89
* 1 3001
+ 3006 51
= 137 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3005 3012
imp 3013 89
* 2999 5
s 3015
= 291 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 0
= 17 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
imp 3029 89
imp 3014 3030
imp 3031 89
imp 3032 89
imp 2998 3033
imp 3034 89
imp 3035 89
imp 1468 3036
imp 3037 89
imp 3038 89
imp 1456 3039
imp 3040 89
imp 3041 89
all 3042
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
imp 3053 89
imp 3054 89
imp 2987 3055
imp 3056 89
imp 2921 3057
imp 2502 3058
imp 2830 3059
imp 2818 3060
imp 2814 3061
imp 2810 3062
imp 2806 3063
= 1 122
imp 243 3065
imp 683 3066
all 3067
imp 3068 89
imp 2783 3069
imp 3070 89
= 2795 122
imp 3072 89
all 3073
imp 3074 89
= 336 413
imp 3076 89
all 3077
imp 3078 89
= 233 413
imp 3080 89
all 3081
imp 3082 89
+ 232 122
= 3084 137
imp 3083 3085
= 2026 232
imp 3087 89
all 3088
imp 3089 89
= 122 0
imp 3090 3091
imp 3092 89
imp 3086 3093
imp 3094 89
= 705 0
imp 3096 2675
= 291 876
imp 3098 89
all 3099
imp 3100 89
= 851 876
imp 3102 89
all 3103
imp 3104 89
* 876 1
+ 3106 122
= 3107 1753
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3105 3112
imp 3113 89
imp 3101 3114
imp 3115 89
imp 3097 3116
imp 3117 89
= 1470 0
+ 534 909
= 1 3120
imp 3119 3121
= 291 1536
imp 3123 89
all 3124
imp 3125 89
+ 1663 5
+ 2711 1470
= 3127 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 1544 3133
imp 3134 89
imp 3126 3135
imp 3136 89
imp 3122 3137
imp 3138 89
imp 3139 2740
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 412 3144
imp 1096 3145
all 3146
all 3147
imp 3148 1617
imp 3149 89
imp 3150 89
imp 1053 3151
imp 3152 89
imp 3153 89
imp 3118 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 7 1551
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 2857 3170
imp 3171 89
* 1645 5
+ 1550 3173
* 1645 1
+ 122 3175
= 3174 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
+ 1564 3173
+ 17 3175
= 3184 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3183 3193
imp 3194 89
imp 3195 89
imp 3172 3196
imp 3197 89
imp 1535 3198
imp 1520 3199
imp 1504 3200
imp 1489 3201
imp 2926 3202
all 3203
all 3204
all 3205
all 3206
all 3207
imp 3208 2967
imp 3209 89
imp 3210 89
imp 1468 3211
imp 3212 89
imp 3213 89
imp 1456 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 2992 3202
all 3229
all 3230
all 3231
all 3232
all 3233
imp 3234 3033
imp 3235 89
imp 3236 89
imp 1468 3237
imp 3238 89
imp 3239 89
imp 1456 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3255 89
imp 3228 3256
imp 3257 89
imp 3165 3258
imp 2400 3259
imp 3095 3260
imp 3083 3261
imp 3079 3262
imp 3075 3263
imp 3071 3264
all 3265
= 1 137
imp 243 3267
imp 562 3268
all 3269
imp 3270 89
imp 2818 3271
imp 3272 89
= 2795 137
imp 3274 89
all 3275
imp 3276 89
* 137 1
= 3278 698
imp 3279 89
all 3280
imp 3281 89
= 233 698
imp 3283 89
all 3284
imp 3285 89
= 2819 413
imp 3286 3287
+ 698 1
= 3289 232
imp 3290 89
all 3291
imp 3292 89
imp 3293 2826
imp 3294 89
imp 3288 3295
imp 3296 89
imp 2697 2675
= 851 909
imp 3299 89
all 3300
imp 3301 89
+ 2709 122
= 3303 1753
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 2704 3310
imp 3311 89
imp 3298 3312
imp 3313 89
= 1536 0
imp 3315 2860
= 291 1551
imp 3317 89
all 3318
imp 3319 89
+ 1554 5
= 3321 2868
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3169 3326
imp 3327 89
imp 3320 3328
imp 3329 89
imp 3316 3330
imp 3331 89
imp 3332 2740
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 412 3337
imp 1096 3338
all 3339
all 3340
imp 3341 1617
imp 3342 89
imp 3343 89
imp 1053 3344
imp 3345 89
imp 3346 89
imp 3314 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
= 179 1645
imp 3359 89
all 3360
imp 3361 89
= 7 1645
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3362 3367
imp 3368 89
* 2536 5
+ 1550 3370
* 2536 1
+ 122 3372
= 3371 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
+ 1564 3370
+ 17 3372
= 3381 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3380 3390
imp 3391 89
imp 3392 89
imp 3369 3393
imp 3394 89
imp 1535 3395
imp 1520 3396
imp 1504 3397
imp 1489 3398
imp 2926 3399
all 3400
all 3401
all 3402
all 3403
all 3404
imp 3405 2967
imp 3406 89
imp 3407 89
imp 1468 3408
imp 3409 89
imp 3410 89
imp 1456 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 2992 3399
all 3426
all 3427
all 3428
all 3429
all 3430
imp 3431 3033
imp 3432 89
imp 3433 89
imp 1468 3434
imp 3435 89
imp 3436 89
imp 1456 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3452 89
imp 3425 3453
imp 3454 89
imp 3358 3455
imp 2400 3456
imp 3297 3457
imp 3286 3458
imp 3282 3459
imp 3277 3460
imp 3273 3461
all 3462
all 3463
= 59 698
imp 3465 89
all 3466
imp 3467 89
= 1 413
imp 243 3469
imp 3468 3470
all 3471
imp 3472 89
imp 3083 3473
imp 3474 89
= 2795 413
imp 3476 89
all 3477
imp 3478 89
= 2234 137
imp 3480 89
all 3481
imp 3482 89
imp 1096 2885
all 3484
all 3485
imp 3486 1617
imp 3487 89
imp 3488 89
imp 1053 3489
imp 3490 89
imp 3491 89
imp 2853 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
= 179 2536
imp 3504 89
all 3505
imp 3506 89
= 7 2536
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3507 3512
imp 3513 89
v n15
* 3515 5
+ 1550 3516
* 3515 1
+ 122 3518
= 3517 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
+ 1564 3516
+ 17 3518
= 3527 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3526 3536
imp 3537 89
imp 3538 89
imp 3514 3539
imp 3540 89
imp 1535 3541
imp 1520 3542
imp 1504 3543
imp 1489 3544
imp 2926 3545
all 3546
all 3547
all 3548
all 3549
all 3550
imp 3551 2967
imp 3552 89
imp 3553 89
imp 1468 3554
imp 3555 89
imp 3556 89
imp 1456 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 2992 3545
all 3572
all 3573
all 3574
all 3575
all 3576
imp 3577 3033
imp 3578 89
imp 3579 89
imp 1468 3580
imp 3581 89
imp 3582 89
imp 1456 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3598 89
imp 3571 3599
imp 3600 89
imp 3503 3601
imp 2400 3602
imp 2830 3603
imp 2818 3604
imp 3483 3605
imp 3479 3606
imp 3475 3607
all 3608
all 3609
all 3610
all 3611
spec 3612 1 1752
spec 3611 17 3613
spec 3464 5 3614
spec 3266 413 3615
spec 3064 137 3616
mp 250 3617 1752
= 232 1
imp 3619 89
imp 3620 2799
imp 237 3621
spec 220 232 1752
spec 3622 1 3623
mp 237 1752 1752
intro 3625
intro 3626
mp 249 1752 3627
intro 3628
dne 3629
mp 237 3624 3630
= 51 232
= 233 232
imp 3633 89
all 3634
imp 3635 89
= 51 1
imp 3637 89
imp 237 3638
spec 199 51 1752
spec 3639 232 3640
+ 232 0
= 3642 232
spec 3634 0 1752
= 3642 1
= 1 232
refl 232
law 3647
subst 3646 232 2011 2174 3648
+ 1 0
= 3642 3650
refl 3642
law 3652
subst 3651 232 2011 2174 3653
subst 3645 2144 2011 2148 3654
subst 3645 2011 232 3649 3655
mp 3643 3644 3656
intro 3657
mp 3636 3641 3658
* 232 1
= 3660 51
imp 3661 89
all 3662
imp 3663 89
spec 1421 232 1752
+ 122 51
= 3660 3666
imp 3667 89
all 3668
imp 3669 89
= 3660 122
imp 3671 89
all 3672
imp 3673 89
= 3660 137
imp 3675 89
all 3676
imp 3677 89
+ 137 5
= 3660 3679
imp 3680 89
all 3681
imp 3682 89
= 3660 5
imp 3684 89
all 3685
imp 3686 89
imp 3683 3687
imp 3678 3688
= 3660 17
imp 3690 89
all 3691
imp 3692 89
= 3660 18
imp 3694 89
all 3695
imp 3696 89
imp 3697 3687
imp 3693 3698
all 3699
spec 1436 232 1752
spec 3700 17 3701
spec 3689 51 3702
subst 3646 232 1 1752 3648
subst 683 1 232 3704 1752
mp 3674 3703 3705
+ 17 51
= 1 3666
refl 3707
law 3709
subst 3708 3707 122 1752 3710
imp 1339 1776
all 3712
all 3713
= 2795 1344
imp 3715 89
all 3716
imp 3717 89
+ 1349 232
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 3714 3727
imp 3728 89
imp 3729 89
imp 393 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
s 975
= 291 3739
imp 3740 89
all 3741
imp 3742 89
s 2447
= 291 3744
imp 3745 89
all 3746
imp 3747 89
imp 1902 3687
imp 3738 3749
imp 3748 3750
= 291 1781
imp 3752 89
all 3753
imp 3754 89
= 748 1344
imp 3756 89
all 3757
imp 3758 89
+ 1349 137
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3759 3765
imp 3766 89
imp 3767 89
imp 3714 3768
imp 3769 89
imp 3770 89
imp 393 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 1967 229
imp 3779 3780
imp 3755 3781
all 3782
imp 1995 229
imp 3779 3784
imp 679 3785
all 3786
all 3787
imp 1265 1776
all 3789
all 3790
imp 3791 1284
imp 3792 89
imp 3793 89
imp 393 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 3784
imp 142 3803
all 3804
all 3805
all 3806
spec 1316 232 1752
spec 3807 51 3808
spec 3788 1505 3809
spec 3783 232 3810
spec 3751 122 3811
= 2 975
imp 3813 89
all 3814
imp 3815 89
imp 107 453
spec 185 0 1752
spec 3817 749 3818
spec 107 749 1752
mp 3816 3819 3820
mp 3743 3812 3821
spec 1369 232 1752
mp 3738 3822 3823
mp 1809 3824 1752
subst 3687 122 3707 3711 3825
mp 3670 3706 3826
mp 3664 3665 3827
subst 3646 232 51 3828 3648
mp 3632 3659 3829
intro 3830
mp 3620 3631 3831
mp 2799 3618 3832
mp 353 3833 1752
= 233 1381
imp 3835 89
all 3836
imp 3837 89
imp 2799 237
imp 3838 3839
imp 118 237
imp 260 3841
all 3842
spec 135 232 1752
spec 3843 1381 3844
spec 3840 17 3845
+ 232 51
= 3847 1381
spec 3836 51 1752
= 3847 1
= 1 1381
subst 3851 1381 2012 2179 2176
+ 1 51
= 3847 3853
refl 3847
law 3855
subst 3854 232 2011 2174 3856
subst 3850 2101 2012 2113 3857
subst 3850 2012 1381 3852 3858
mp 3848 3849 3859
intro 3860
mp 3838 3846 3861
+ 1753 1
= 3863 493
imp 3864 89
all 3865
imp 3866 89
= 3863 6
imp 3868 89
all 3869
imp 3870 89
imp 3871 2799
spec 377 1381 1752
spec 3872 17 3873
= 3863 5
imp 3875 89
all 3876
imp 3877 89
= 137 1
= 3666 1
+ 51 17
= 1 493
= 493 1
+ 1 122
= 123 3884
spec 15 17 1752
spec 3885 51 3886
+ 17 0
s 3888
+ 122 0
s 3890
= 3891 203
add0 17
law 3893
refl 3889
law 3895
subst 3892 3888 17 3894 3896
addS 17 0
law 3898
subst 3880 3889 178 3897 3899
subst 3708 3707 178 3900 3710
subst 3883 3707 3881 3887 3901
refl 178
law 3903
subst 3882 178 3881 3902 3904
subst 3880 3881 178 3905 3887
subst 3879 3707 178 3906 3711
imp 1374 1776
all 3908
all 3909
s 1753
+ 3911 1
= 3912 1383
imp 3913 89
all 3914
imp 3915 89
+ 1388 1753
= 17 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3916 3922
imp 3923 89
imp 3924 89
imp 3910 3925
imp 3926 89
imp 3927 89
imp 393 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
= 233 3739
imp 3937 89
all 3938
imp 3939 89
= 291 232
imp 3941 89
all 3942
imp 3943 89
= 233 3744
imp 3945 89
all 3946
imp 3947 89
imp 1902 3878
imp 3936 3949
imp 3948 3950
imp 3944 3951
= 233 1781
imp 3953 89
all 3954
imp 3955 89
= 748 1383
imp 3957 89
all 3958
imp 3959 89
+ 1388 137
= 17 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3960 3966
imp 3967 89
imp 3968 89
imp 3910 3969
imp 3970 89
imp 3971 89
imp 393 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 1967 118
imp 3980 3981
imp 3956 3982
imp 3944 3983
all 3984
imp 1995 118
imp 3980 3986
imp 2783 3987
imp 3944 3988
all 3989
all 3990
imp 3802 3986
imp 142 3992
imp 3944 3993
all 3994
all 3995
all 3996
spec 1334 232 1752
spec 3997 232 3998
spec 3991 1505 3999
spec 3985 1753 4000
spec 3952 122 4001
spec 453 51 1752
mp 3944 4002 4003
= 291 975
imp 4005 89
all 4006
imp 4007 89
= 233 6
imp 4009 89
all 4010
imp 4011 89
imp 295 4012
spec 185 51 1752
spec 4013 749 4014
= 2 698
imp 4016 89
all 4017
imp 4018 89
spec 3817 413 3818
spec 107 413 1752
mp 4019 4020 4021
mp 4008 4015 4022
mp 3940 4004 4023
= 851 1383
imp 4025 89
all 4026
imp 4027 89
+ 1388 122
= 17 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4028 4034
imp 4035 89
imp 4036 89
imp 3910 4037
imp 4038 89
imp 4039 89
imp 393 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
* 232 232
= 4049 1
= 1 1753
subst 4051 1753 2013 2184 2181
* 2011 2011
= 4053 1
+ 2011 2011
spec 2106 2011 2112
* 51 2011
+ 4057 4057
= 4058 1
+ 2011 4057
= 4060 2104
= 4057 1
* 51 51
+ 4063 4063
= 4064 1
+ 51 4063
= 4066 291
spec 56 51 1752
refl 4066
law 4069
subst 4067 4063 51 4068 4070
+ 1 4063
= 4064 4072
refl 4064
law 4074
subst 4073 4063 51 4068 4075
subst 4065 4066 2011 4071 4076
* 51 291
+ 4063 55
= 4078 4079
* 51 8
+ 379 55
= 4081 4082
all 4083
spec 74 51 1752
spec 4084 51 4085
spec 4080 51 4086
subst 4062 4064 2011 4077 4087
refl 4060
law 4089
subst 4061 4057 2011 4088 4090
+ 1 4057
= 4058 4092
refl 4058
law 4094
subst 4093 4057 2011 4088 4095
subst 4059 4060 4055 4091 4096
spec 2056 2011 2063
subst 4054 4058 4055 4097 4098
subst 4054 4055 2013 4056 4099
* 2011 232
= 4101 2054
refl 4101
law 4103
subst 4102 232 2011 2174 4104
= 4049 2274
refl 4049
law 4107
subst 4106 232 2011 2174 4108
subst 4050 4101 4053 4105 4109
subst 4050 4053 2013 4100 4110
subst 4050 2013 1753 4052 4111
spec 1408 232 1752
subst 4048 4049 1753 4112 4113
mp 3936 4024 4114
mp 1809 4115 1752
subst 3878 122 178 3907 4116
mp 3867 3874 4117
mp 3075 3862 4118
mp 2783 3834 4119
mp 2794 4120 1752
mp 2472 4121 1752
mp 2779 4122 1752
mp 2603 1752 1752
intro 4124
intro 4125
mp 2673 4123 4126
intro 4127
dne 4128
subst 1640 1754 122 2535 4129
mp 1751 1752 4130
* 232 876
s 4132
+ 4133 1
= 4134 2333
imp 4135 89
all 4136
imp 4137 89
+ 2338 4132
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4138 4144
imp 4145 89
imp 4146 89
imp 2331 4147
imp 4148 89
imp 4149 89
imp 393 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
* 232 3515
= 1469 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 1583
all 4164
all 4165
all 4166
all 4167
all 4168
s 2988
* 4170 122
s 4171
= 233 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 51
= 137 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
* 4170 5
s 4186
= 291 4187
imp 4188 89
all 4189
imp 4190 89
* 1 4187
+ 4192 0
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4191 4198
imp 4199 89
imp 4200 89
imp 4185 4201
imp 4202 89
imp 4203 89
imp 4169 4204
imp 4205 89
imp 4206 89
imp 1468 4207
imp 4208 89
imp 4209 89
imp 1456 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 1474 3202
all 4226
all 4227
all 4228
all 4229
all 4230
imp 4231 1620
imp 4232 89
imp 4233 89
imp 1468 4234
imp 4235 89
imp 4236 89
imp 1456 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 310 4252
imp 295 4253
all 4254
imp 4225 4255
imp 1640 4256
imp 1902 4257
imp 4158 4258
imp 260 4259
= 179 1907
imp 4261 89
all 4262
imp 4263 89
imp 4264 1776
all 4265
all 4266
* 1756 5
s 4268
= 748 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 137
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
imp 4282 89
imp 4267 4283
imp 4284 89
imp 4285 89
imp 393 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
= 1469 1536
imp 4295 89
all 4296
imp 4297 89
imp 4298 3202
all 4299
all 4300
all 4301
all 4302
all 4303
* 975 122
s 4305
= 233 4306
imp 4307 89
all 4308
imp 4309 89
* 1 4306
+ 4311 51
= 137 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4310 4317
imp 4318 89
= 291 1270
imp 4320 89
all 4321
imp 4322 89
+ 1275 0
= 17 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4323 4329
imp 4330 89
imp 4331 89
imp 4319 4332
imp 4333 89
imp 4334 89
imp 4304 4335
imp 4336 89
imp 4337 89
imp 1468 4338
imp 4339 89
imp 4340 89
imp 1456 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 1474 3399
all 4357
all 4358
all 4359
all 4360
all 4361
imp 4362 1620
imp 4363 89
imp 4364 89
imp 1468 4365
imp 4366 89
imp 4367 89
imp 1456 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 310 4383
imp 295 4384
all 4385
imp 4356 4386
imp 4251 4387
imp 1967 4388
imp 4294 4389
imp 2783 4390
all 4391
= 179 2447
imp 4393 89
all 4394
imp 4395 89
imp 4396 1776
all 4397
all 4398
* 1505 5
s 4400
= 851 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 122
= 17 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
imp 4414 89
imp 4399 4415
imp 4416 89
imp 4417 89
imp 393 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4298 3399
all 4427
all 4428
all 4429
all 4430
all 4431
imp 4432 4335
imp 4433 89
imp 4434 89
imp 1468 4435
imp 4436 89
imp 4437 89
imp 1456 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 1474 3545
all 4454
all 4455
all 4456
all 4457
all 4458
imp 4459 1620
imp 4460 89
imp 4461 89
imp 1468 4462
imp 4463 89
imp 4464 89
imp 1456 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 310 4480
imp 295 4481
all 4482
imp 4453 4483
imp 4382 4484
imp 4426 4485
imp 1984 4486
imp 2818 4487
all 4488
all 4489
all 4490
spec 4491 1 1752
spec 4490 749 4492
spec 4392 1563 4493
spec 4260 122 4494
imp 237 237
imp 3636 4496
spec 3843 232 3844
spec 4497 1 4498
spec 102 232 1752
mp 3636 4499 4500
spec 3840 1 3845
spec 112 232 1752
mp 3838 4502 4503
mp 2799 4504 3832
mp 237 4501 4505
mp 237 4495 4506
mp 2324 4507 2531
mp 1809 4508 1752
mp 1751 4509 4130
mp 2671 1752 1752
intro 4511
intro 4512
mp 2673 4123 4513
intro 4514
dne 4515
mp 2671 4510 4516
mp 1644 4131 4517
intro 4518
intro 4519
= 17 51
imp 4521 242
imp 4521 89
imp 683 89
imp 310 4524
imp 237 4525
all 4526
imp 4527 89
imp 353 4528
imp 4529 89
imp 4530 89
imp 237 4531
imp 4532 89
imp 4523 4533
imp 4534 89
imp 4522 4535
imp 4536 89
= 122 51
imp 4538 242
imp 4538 89
imp 562 89
imp 310 4541
imp 237 4542
all 4543
imp 4544 89
imp 683 4545
imp 4546 89
imp 4547 89
imp 237 4548
imp 4549 89
imp 4540 4550
imp 4551 89
imp 4539 4552
imp 4553 89
imp 4554 683
spec 1411 17 1752
spec 4555 1 4556
mp 4537 4557 1752
mp 353 4520 4558
intro 4559
imp 4554 250
spec 374 17 1752
= 233 51
imp 4563 89
all 4564
imp 4565 89
spec 191 51 1752
subst 237 17 51 1752 4119
mp 4566 4567 4568
intro 4569
mp 4523 4562 4570
spec 4561 1 4571
mp 4537 4572 1752
mp 250 4560 4573
intro 4574
intro 4575
intro 4576
intro 4577
intro 4578
intro 4579
gen 4580
gen 4581
gen 4582
gen 4583
gen 4584
gen 4585
intro 4586
intro 4587
intro 4588
= 3278 17
imp 4590 89
all 4591
imp 4592 89
+ 122 17
= 3278 4594
imp 4595 89
all 4596
= 2234 122
imp 4598 89
all 4599
imp 4600 89
+ 137 122
+ 4602 1
= 4603 137
imp 4604 89
all 4605
imp 4606 89
= 2239 5
imp 4608 89
all 4609
imp 4610 89
refl 17
law 4612
subst 3065 17 0 1752 4613
spec 97 137 1752
subst 4611 0 17 4614 4615
intro 4616
= 123 0
imp 4618 89
all 4619
imp 4620 89
spec 1427 17 1752
+ 122 137
+ 4623 1
+ 0 137
= 4624 4625
imp 4626 89
all 4627
imp 4628 89
+ 3679 1
+ 0 5
= 4630 4631
imp 4632 89
all 4633
imp 4634 89
= 138 0
imp 4636 89
all 4637
imp 4638 89
imp 4635 4639
+ 661 1
= 4641 18
imp 4642 89
all 4643
imp 4644 89
= 2026 17
imp 4646 89
all 4647
imp 4648 89
imp 4645 4649
all 4650
spec 176 17 1752
spec 4651 0 4652
spec 4640 122 4653
= 4603 4625
imp 4655 89
all 4656
imp 4657 89
= 4624 4602
imp 4659 89
all 4660
imp 4661 89
+ 137 413
+ 4663 1
+ 413 137
= 4664 4665
imp 4666 89
all 4667
imp 4668 89
+ 4665 1
= 4670 5
imp 4671 89
all 4672
imp 4673 89
= 4664 5
imp 4675 89
all 4676
imp 4677 89
imp 4674 4678
imp 4669 4679
+ 0 122
+ 413 698
+ 4682 1
= 4683 17
imp 4684 89
all 4685
imp 4686 89
= 4683 5
imp 4688 89
all 4689
imp 4690 89
imp 118 4691
imp 4687 4692
all 4693
+ 17 122
spec 135 4695 1752
spec 4694 4594 4696
spec 4680 4681 4697
= 4695 4594
= 4623 1
imp 4700 4678
spec 120 4695 1752
spec 4701 4594 4702
= 1 4602
+ 1 137
= 138 4705
spec 15 122 1752
spec 4706 17 4707
refl 4594
law 4709
subst 4704 4594 4695 4708 4710
mp 4699 4703 4711
mp 4662 4698 4712
= 138 4625
imp 4714 89
all 4715
imp 4716 89
= 4670 413
imp 4718 89
all 4719
imp 4720 89
= 2026 5
imp 4722 89
all 4723
imp 4724 89
imp 4725 4674
imp 4721 4726
+ 698 413
+ 4728 1
= 4729 17
imp 4730 89
all 4731
imp 4732 89
= 4729 5
imp 4734 89
all 4735
imp 4736 89
imp 118 4737
imp 4733 4738
all 4739
spec 135 4594 1752
spec 4740 122 4741
spec 4727 4681 4742
mp 4607 4743 1752
= 122 4681
imp 3879 4725
spec 120 122 1752
spec 4746 4681 4747
= 1 4625
spec 3 122 1752
refl 4681
law 4751
subst 4749 4681 122 4750 4752
mp 4745 4748 4753
mp 4717 4744 4754
mp 4658 4713 4755
mp 4629 4654 4756
mp 4621 4622 4757
mp 2826 4617 4758
intro 4759
* 413 5
+ 4761 1
= 4762 137
imp 4763 89
all 4764
imp 4765 89
= 4603 4761
imp 4767 89
all 4768
imp 4769 89
* 698 17
= 4670 4771
imp 4772 89
all 4773
imp 4774 89
+ 4771 1
= 4776 5
imp 4777 89
all 4778
imp 4779 89
imp 4780 4674
imp 4775 4781
spec 4740 3278 4741
spec 4782 122 4783
= 4594 3278
= 4602 1
imp 4786 4674
spec 120 4594 1752
spec 4787 3278 4788
= 1 4761
refl 3278
law 4791
subst 4790 3278 4594 1752 4792
mp 4785 4789 4793
mp 4770 4784 4794
* 413 17
+ 4796 1
= 4797 137
imp 4798 89
all 4799
imp 4800 89
= 4762 4796
imp 4802 89
all 4803
imp 4804 89
* 698 122
= 4776 4806
imp 4807 89
all 4808
imp 4809 89
+ 4806 1
= 4811 5
imp 4812 89
all 4813
imp 4814 89
imp 4815 4780
imp 4810 4816
* 705 122
+ 4818 1
= 4819 17
imp 4820 89
all 4821
imp 4822 89
= 4819 5
imp 4824 89
all 4825
imp 4826 89
imp 118 4827
imp 4823 4828
all 4829
* 137 5
spec 135 3278 1752
spec 4830 4831 4832
spec 4817 122 4833
= 2026 413
imp 4835 89
all 4836
imp 4837 89
= 3289 698
imp 4839 89
all 4840
imp 4841 89
= 4776 2238
imp 4843 89
all 4844
imp 4845 89
imp 118 4846
imp 4842 4847
+ 705 1
= 4849 705
imp 4850 89
all 4851
imp 4852 89
* 705 17
+ 4854 1
* 705 5
= 4855 4856
imp 4857 89
all 4858
imp 4859 89
imp 118 4860
imp 4853 4861
all 4862
+ 876 1
= 4864 122
imp 4865 89
all 4866
imp 4867 89
* 876 17
+ 4869 1
= 4870 158
imp 4871 89
all 4872
imp 4873 89
imp 118 4874
imp 4868 4875
all 4876
all 4877
spec 167 137 1752
spec 4878 137 4879
spec 4863 1 4880
spec 4848 5 4881
spec 102 137 1752
mp 4838 4882 4883
imp 482 478
spec 216 5 1752
spec 4885 1 4886
mp 210 4887 1752
mp 214 4884 4888
mp 4805 4834 4889
= 4831 122
= 4796 1
imp 4892 4815
spec 120 4831 1752
spec 4893 122 4894
mp 4891 4895 1752
mp 4801 4890 4896
mp 4766 4795 4897
mp 4607 4760 4898
mp 4601 1752 4899
intro 4900
= 2239 137
imp 4902 89
all 4903
imp 4904 89
spec 4903 1 1752
+ 137 2234
= 4907 4602
+ 1 2238
= 4909 4705
= 2238 137
imp 4910 4911
+ 1 4854
= 4913 13
= 4854 5
imp 4914 4915
all 4916
spec 46 2234 1752
spec 4917 122 4918
spec 4912 137 4919
+ 413 2238
= 4921 1
+ 4796 2234
+ 4806 2238
= 4924 1
* 413 25
* 698 145
= 4927 1
= 4927 2239
refl 4926
law 4930
subst 4929 25 5 1752 4931
subst 4928 4761 4602 1752 4932
= 1 4927
* 698 123
+ 4806 2239
= 4935 4936
* 705 8
+ 4856 2841
= 4938 4939
all 4940
spec 74 413 1752
spec 4941 17 4942
spec 4937 1 4943
subst 4934 4926 4923 4944 4931
subst 4925 4926 4602 4933 4945
= 4921 4909
= 1 4806
refl 4796
law 4949
subst 4948 4796 137 1752 4950
refl 4907
law 4952
subst 4947 137 4796 4951 4953
subst 4922 4923 4602 4946 4954
mp 4908 4920 4955
mp 4598 4906 4956
intro 4957
mp 4905 1752 4958
intro 4959
gen 4960
mp 117 1752 4961
intro 4962
dne 4963
mp 4601 1752 4964
intro 4965
mp 210 4901 4966
intro 4967
dne 4968
mp 4601 1752 4969
intro 4970
gen 4971
mp 4597 1752 4972
intro 4973
dne 4974
mp 4593 1752 4975
intro 4976
gen 4977
mp 339 1752 4978
intro 4979
dne 4980
intro 4981
intro 4982
gen 4983
gen 4984
gen 4985
mp 1437 4589 4986
intro 4987
spec 224 1 1752
spec 223 0 4989
mp 1426 4990 1752
spec 107 1 1752
mp 107 4991 4992
intro 4993
gen 4994
mp 1428 4988 4995
intro 4996
spec 1415 1 1752
spec 1414 51 4998
mp 1420 4999 1752
spec 92 1 1752
mp 92 5000 5001
intro 5002
gen 5003
mp 1422 4997 5004
intro 5005
= 17 1
imp 478 5007
imp 131 5008
spec 224 5 1752
spec 5009 1 5010
imp 202 131
imp 344 5012
spec 305 5 1752
spec 5013 1 5014
mp 229 5015 1752
mp 202 5016 1752
mp 118 5011 5017
spec 305 1 1752
spec 304 5 5019
mp 241 5020 1752
mp 286 5021 1752
mp 214 5018 5022
mp 114 1752 5023
intro 5024
refl 5
law 5026
subst 2800 5 0 1752 5027
subst 114 0 5 5028 1752
intro 5029
= 48 17
imp 5031 89
all 5032
imp 5033 89
spec 283 5 1752
subst 353 1 0 1752 1752
mp 5034 5035 5036
mp 285 5030 5037
refl 1
law 5039
subst 244 1 5 5038 5040
mp 114 1752 5041
intro 5042
mp 202 5025 5043
intro 5044
dne 5045
mp 114 1752 5046
intro 5047
subst 244 1 0 1752 5040
subst 5007 0 1 5049 1752
intro 5050
spec 283 1 1752
subst 241 5 0 1752 1752
mp 282 5052 5053
mp 201 5051 5054
mp 114 1752 5055
intro 5056
mp 286 5048 5057
intro 5058
dne 5059
intro 5060
intro 5061
gen 5062
gen 5063
mp 1416 5006 5064
intro 5065
mp 368 1752 1752
intro 5067
intro 5068
mp 370 1752 5069
intro 5070
dne 5071
mp 231 5072 1752
mp 360 1752 1752
intro 5074
intro 5075
mp 362 5073 5076
intro 5077
dne 5078
mp 241 1752 1752
intro 5080
intro 5081
mp 359 5079 5082
intro 5083
dne 5084
mp 241 1752 5085
intro 5086
mp 367 1752 1752
intro 5088
intro 5089
mp 370 1752 5090
intro 5091
dne 5092
mp 230 5093 1752
subst 244 1 51 5094 5040
spec 92 5 1752
subst 353 51 1 5095 5096
mp 241 1752 5097
intro 5098
mp 231 5087 5099
intro 5100
dne 5101
intro 5102
gen 5103
gen 5104
mp 1412 5066 5105
intro 5106
imp 1339 1038
all 5108
all 5109
imp 5110 1358
imp 5111 89
imp 5112 89
imp 393 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 1374 1038
all 5122
all 5123
* 122 137
s 5125
+ 5126 1
= 5127 1383
imp 5128 89
all 5129
imp 5130 89
+ 1388 5125
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 89
imp 5124 5140
imp 5141 89
imp 5142 89
imp 393 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5121 5151
spec 1016 1 1752
spec 1015 51 5153
spec 5152 1 5154
spec 1369 1 1752
mp 1369 5155 5156
gen 5157
mp 1409 5107 5158
intro 5159
spec 56 1 1752
= 5127 1344
imp 5162 89
all 5163
imp 5164 89
+ 1349 5125
= 17 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5165 5171
imp 5172 89
imp 5173 89
imp 5110 5174
imp 5175 89
imp 5176 89
imp 393 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 1065 5185
spec 1015 0 5153
spec 5186 51 5187
spec 448 1 1752
mp 448 5188 5189
subst 5121 55 1 5161 5190
gen 5191
mp 1370 5160 5192
intro 5193
= 2026 137
imp 5195 89
all 5196
imp 5197 89
= 179 909
imp 5199 89
all 5200
imp 5201 89
* 5 1470
s 5203
+ 5204 1
= 5205 419
imp 5206 89
all 5207
imp 5208 89
+ 424 5203
= 137 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 412 5217
imp 5202 5218
all 5219
all 5220
* 2447 5
s 5222
= 1469 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 413
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
imp 5221 5237
imp 5238 89
imp 5239 89
imp 393 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 1265 5218
all 5249
all 5250
= 851 1270
imp 5252 89
all 5253
imp 5254 89
+ 1275 122
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 89
imp 5251 5264
imp 5265 89
imp 5266 89
imp 393 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 344
imp 5248 5276
imp 5198 5277
= 3289 413
imp 5279 89
all 5280
imp 5281 89
* 5 1536
s 5283
+ 5284 1
= 5285 419
imp 5286 89
all 5287
imp 5288 89
+ 424 5283
= 137 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5289 5295
imp 5296 89
imp 412 5297
imp 1653 5298
all 5299
all 5300
= 748 1714
imp 5302 89
all 5303
imp 5304 89
+ 1719 137
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 89
imp 5301 5314
imp 5315 89
imp 5316 89
imp 393 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5202 5298
all 5326
all 5327
= 851 5223
imp 5329 89
all 5330
imp 5331 89
+ 5228 122
= 17 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
imp 5340 89
imp 5328 5341
imp 5342 89
imp 5343 89
imp 393 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 229
imp 5325 5353
imp 5282 5354
all 5355
= 4849 122
imp 5357 89
all 5358
imp 5359 89
* 5 1551
s 5361
+ 5362 1
= 5363 419
imp 5364 89
all 5365
imp 5366 89
+ 424 5361
= 137 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 412 5375
imp 1540 5376
all 5377
all 5378
= 748 2477
imp 5380 89
all 5381
imp 5382 89
+ 2482 137
= 17 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
imp 5391 89
imp 5379 5392
imp 5393 89
imp 5394 89
imp 393 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 1096 5376
all 5404
all 5405
imp 5406 1131
imp 5407 89
imp 5408 89
imp 393 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 229
imp 5403 5418
imp 5360 5419
all 5420
all 5421
* 5 1645
s 5423
+ 5424 1
= 5425 419
imp 5426 89
all 5427
imp 5428 89
+ 424 5423
= 137 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 412 5437
imp 1265 5438
all 5439
all 5440
imp 5441 1284
imp 5442 89
imp 5443 89
imp 393 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 1096 5438
all 5453
all 5454
imp 5455 1131
imp 5456 89
imp 5457 89
imp 393 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 229
imp 5452 5467
imp 142 5468
all 5469
all 5470
all 5471
spec 1316 137 1752
spec 5472 122 5473
spec 5422 17 5474
spec 5356 5 5475
spec 5278 1 5476
mp 142 5477 1752
mp 1295 5478 1752
mp 1309 5479 1752
mp 229 5015 5480
= 0 1
imp 5482 89
imp 295 5483
spec 199 0 1752
spec 5484 1 5485
imp 5275 295
imp 869 5298
all 5488
all 5489
imp 5490 963
imp 5491 89
imp 5492 89
imp 393 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 295
all 5502
spec 1321 137 1752
mp 1326 5504 1752
spec 5503 17 5505
spec 5487 1 5506
mp 1309 5507 1752
mp 295 5486 5508
mp 5482 5509 5049
intro 5510
mp 202 5481 5511
intro 5512
intro 5513
intro 5514
intro 5515
gen 5516
gen 5517
gen 5518
gen 5519
gen 5520
mp 1335 5194 5521
intro 5522
imp 1092 295
all 5524
imp 1319 5525
all 5526
imp 1065 295
all 5528
ind 1319
imp 397 959
all 5531
all 5532
imp 5533 1054
imp 5534 89
imp 5535 89
imp 393 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 242
spec 1067 5 1752
spec 5545 1 5546
mp 1065 5547 1752
subst 244 1 51 5548 5040
spec 102 51 1752
subst 295 51 1 5549 5550
intro 5551
gen 5552
mp 5529 5530 5553
imp 4396 1112
all 5555
all 5556
imp 5557 4415
imp 5558 89
imp 5559 89
imp 393 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 1268 5264
imp 5569 89
imp 5570 89
imp 393 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
* 1 137
= 5 5580
imp 5581 89
imp 5579 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5568 5587
imp 979 1200
all 5589
all 5590
imp 5591 1081
imp 5592 89
imp 5593 89
imp 393 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 1096 5218
all 5603
all 5604
imp 5605 1131
imp 5606 89
imp 5607 89
imp 393 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
= 5 2096
imp 5617 89
imp 5616 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5602 5623
all 5624
spec 1153 17 1752
spec 5625 5 5626
spec 5588 1 5627
mp 1092 5628 1752
mp 1144 1752 1752
intro 5630
intro 5631
mp 1146 1752 5632
intro 5633
dne 5634
subst 2800 5 1143 5635 5027
spec 465 1 1752
spec 464 122 5637
imp 5579 295
spec 5639 1 1752
mp 1142 1752 1752
intro 5641
intro 5642
mp 1146 1752 5643
intro 5644
dne 5645
mp 1142 5640 5646
mp 295 5638 5647
mp 554 5648 1752
subst 295 1143 5 5636 5649
mp 458 1752 5650
intro 5651
gen 5652
mp 1149 5629 5653
intro 5654
dne 5655
intro 5656
gen 5657
intro 5658
gen 5659
mp 5527 5554 5660
intro 5661
gen 5662
mp 1322 5523 5663
intro 5664
imp 5501 89
all 5666
imp 869 5376
all 5668
all 5669
imp 5670 963
imp 5671 89
imp 5672 89
imp 393 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
spec 1021 413 1752
spec 5684 1 5685
= 3278 122
imp 5687 89
all 5688
imp 5689 89
= 2234 5
imp 5691 89
all 5692
imp 5693 89
imp 5328 5237
imp 5695 89
imp 5696 89
imp 393 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
s 4806
+ 5706 1
= 5707 5223
imp 5708 89
all 5709
imp 5710 89
+ 5228 4806
= 17 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
imp 5719 89
imp 5328 5720
imp 5721 89
imp 5722 89
imp 393 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 1653 5376
all 5732
all 5733
* 705 137
s 5735
+ 5736 1
= 5737 1714
imp 5738 89
all 5739
imp 5740 89
+ 1719 5735
= 17 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5741 5747
imp 5748 89
imp 5749 89
imp 5734 5750
imp 5751 89
imp 5752 89
imp 393 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
= 851 1714
imp 5762 89
all 5763
imp 5764 89
+ 1719 122
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 5734 5774
imp 5775 89
imp 5776 89
imp 393 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
= 4831 1
imp 5785 5786
imp 5761 5787
imp 1540 5438
all 5789
all 5790
imp 5791 5392
imp 5792 89
imp 5793 89
imp 393 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5791 2491
imp 5803 89
imp 5804 89
imp 393 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 114
imp 5802 5814
all 5815
* 5 2536
s 5817
+ 5818 1
= 5819 419
imp 5820 89
all 5821
imp 5822 89
+ 424 5817
= 137 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5823 5829
imp 5830 89
imp 412 5831
imp 1096 5832
all 5833
all 5834
imp 5835 1167
imp 5836 89
imp 5837 89
imp 393 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5835 1131
imp 5847 89
imp 5848 89
imp 393 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 114
imp 5846 5858
all 5859
all 5860
spec 1183 698 1752
spec 5861 137 5862
spec 5816 336 5863
spec 5788 17 5864
imp 697 5376
all 5866
all 5867
* 493 5
s 5869
= 5737 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 5735
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 5883 89
imp 5868 5884
imp 5885 89
imp 5886 89
imp 393 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
+ 1536 705
= 179 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 5376
all 5901
all 5902
s 4818
+ 5904 1
+ 909 413
s 5906
* 5907 5
s 5908
= 5905 5909
imp 5910 89
all 5911
imp 5912 89
* 1 5909
+ 5914 4818
= 17 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5913 5920
imp 5921 89
imp 5922 89
imp 5903 5923
imp 5924 89
imp 5925 89
imp 393 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5417 5934
imp 869 5438
all 5936
all 5937
imp 5938 963
imp 5939 89
imp 5940 89
imp 393 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
+ 1551 698
= 179 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 5438
all 5955
all 5956
* 876 122
s 5958
+ 5959 1
+ 1470 137
s 5961
* 5962 5
s 5963
= 5960 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 5958
= 17 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
imp 5977 89
imp 5957 5978
imp 5979 89
imp 5980 89
imp 393 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5949 5989
all 5990
= 1780 1714
imp 5992 89
all 5993
imp 5994 89
+ 1719 698
= 17 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5995 6001
imp 6002 89
imp 6003 89
imp 5301 6004
imp 6005 89
imp 6006 89
imp 393 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 5379 2491
imp 6016 89
imp 6017 89
imp 393 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 869 5832
all 6027
all 6028
imp 6029 963
imp 6030 89
imp 6031 89
imp 393 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
+ 1645 698
= 179 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 5832
all 6046
all 6047
+ 1536 137
s 6049
* 6050 5
s 6051
= 1225 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 1223
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
imp 6065 89
imp 6048 6066
imp 6067 89
imp 6068 89
imp 393 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6040 6077
all 6078
all 6079
imp 6026 6080
* 5 3515
s 6082
+ 6083 1
= 6084 419
imp 6085 89
all 6086
imp 6087 89
+ 424 6082
= 137 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 412 6096
imp 869 6097
all 6098
all 6099
imp 6100 963
imp 6101 89
imp 6102 89
imp 393 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 1219 6097
all 6112
all 6113
imp 6114 1243
imp 6115 89
imp 6116 89
imp 393 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6111 6125
all 6126
all 6127
imp 5949 6128
all 6129
spec 1260 698 1752
spec 6130 413 6131
spec 6081 122 6132
mp 6015 6133 1752
spec 5991 5 6134
spec 5935 1 6135
mp 5501 6136 1752
subst 5895 661 137 1752 6137
mp 5731 5865 6138
mp 5705 6139 1752
= 336 336
= 3278 4831
imp 6142 89
spec 6143 1 1752
refl 336
law 6145
mp 6141 6144 6146
intro 6147
subst 5694 336 17 6140 6148
mp 5690 1752 6149
intro 6150
gen 6151
mp 5667 5686 6152
intro 6153
dne 6154
mp 340 1752 6155
intro 6156
gen 6157
mp 141 1752 6158
intro 6159
dne 6160
intro 6161
intro 6162
intro 6163
gen 6164
gen 6165
gen 6166
gen 6167
gen 6168
mp 1317 5665 6169
intro 6170
+ 876 975
= 179 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 1200
all 6177
all 6178
+ 698 747
s 6180
* 6181 5
s 6182
= 1225 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 1223
= 17 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
imp 6196 89
imp 6179 6197
imp 6198 89
imp 6199 89
imp 393 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 5602 6208
all 6209
imp 1256 6210
all 6211
imp 397 1112
all 6213
all 6214
imp 6215 1054
imp 6216 89
imp 6217 89
imp 393 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
+ 705 0
= 179 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 1112
all 6232
all 6233
* 137 122
s 6235
+ 6236 1
+ 413 0
s 6238
* 6239 5
s 6240
= 6237 6241
imp 6242 89
all 6243
imp 6244 89
* 1 6241
+ 6246 6235
= 17 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6245 6252
imp 6253 89
imp 6254 89
imp 6234 6255
imp 6256 89
imp 6257 89
imp 393 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6226 6266
all 6267
ind 1256
+ 876 0
= 179 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 1200
all 6275
all 6276
+ 698 0
s 6278
* 6279 5
s 6280
= 851 6281
imp 6282 89
all 6283
imp 6284 89
* 1 6281
+ 6286 122
= 17 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6285 6292
imp 6293 89
imp 6294 89
imp 6277 6295
imp 6296 89
imp 6297 89
imp 393 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
= 1 69
= 70 17
imp 397 1200
all 6309
all 6310
imp 6311 1054
imp 6312 89
imp 6313 89
imp 393 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 242
spec 1067 122 1752
spec 6323 1 6324
mp 6226 6325 1752
subst 244 1 51 6326 5040
spec 53 5 1752
subst 6308 51 1 6327 6328
refl 59
law 6330
subst 6307 59 5 6329 6331
imp 697 1200
all 6333
all 6334
= 1469 5870
imp 6336 89
all 6337
imp 6338 89
+ 5875 413
= 17 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6339 6345
imp 6346 89
imp 6347 89
imp 6335 6348
imp 6349 89
imp 6350 89
imp 393 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
= 1 3890
refl 3888
law 6361
subst 6360 3888 17 3894 6362
subst 6359 17 3888 6363 1752
subst 6306 5 59 6332 6364
intro 6365
gen 6366
mp 6268 6269 6367
imp 4396 5218
all 6369
all 6370
imp 6371 4415
imp 6372 89
imp 6373 89
imp 393 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 1265 5298
all 6383
all 6384
imp 6385 5264
imp 6386 89
imp 6387 89
imp 393 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
* 1 698
= 5 6397
imp 6398 89
imp 6396 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6382 6404
imp 979 5298
all 6406
all 6407
imp 6408 1081
imp 6409 89
imp 6410 89
imp 393 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
* 1 705
= 5 6420
imp 6421 89
imp 5417 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6419 6427
all 6428
spec 1153 137 1752
spec 6429 5 6430
spec 6405 1 6431
mp 5602 6432 1752
+ 909 2447
= 179 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 5218
all 6439
all 6440
* 698 137
s 6442
+ 6443 1
+ 705 749
s 6445
* 6446 5
s 6447
= 6444 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 6442
= 17 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
imp 6461 89
imp 6441 6462
imp 6463 89
imp 6464 89
imp 393 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
+ 1470 1697
= 179 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 5298
all 6479
all 6480
s 6172
* 6482 5
s 6483
= 851 6484
imp 6485 89
all 6486
imp 6487 89
* 1 6484
+ 6489 122
= 17 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6488 6495
imp 6496 89
imp 6497 89
imp 6481 6498
imp 6499 89
imp 6500 89
imp 393 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
* 336 413
* 4831 698
= 6511 1
* 122 2096
* 137 1023
= 6514 3278
subst 2800 5 2096 1752 5027
refl 6513
law 6517
subst 6515 2096 5 6516 6518
* 1 983
= 1 6514
= 6514 1
* 1143 413
* 5 137
* 6524 1
* 5 3278
= 6525 6526
spec 86 1 1752
spec 85 122 6528
spec 6527 413 6529
= 6511 6397
= 3278 5580
spec 66 122 1752
spec 6532 1 6533
refl 6510
law 6535
subst 6531 336 1143 6534 6536
= 1 6511
* 4831 1
* 137 59
= 6539 6540
* 4761 1
* 413 59
= 6542 6543
all 6544
spec 86 122 1752
spec 6545 1 6546
spec 6541 413 6547
subst 6538 6510 6513 6548 6536
subst 6522 6510 6523 6537 6549
subst 6522 6523 6520 6530 6550
subst 6521 6513 6520 6551 6518
subst 6512 6523 6520 6530 6537
subst 6512 6520 6513 6552 6553
subst 6512 6513 158 6519 6554
imp 697 5298
all 6556
all 6557
* 5735 909
s 6559
+ 6560 1
= 6561 5870
imp 6562 89
all 6563
imp 6564 89
+ 5875 6559
= 17 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6565 6571
imp 6572 89
imp 6573 89
imp 6558 6574
imp 6575 89
imp 6576 89
imp 393 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
s 143
+ 137 178
+ 413 122
s 6588
= 6589 1
+ 17 137
+ 51 6591
+ 413 493
= 1 6593
= 6593 1
+ 137 3881
+ 51 122
+ 413 6597
= 6598 1
+ 51 143
+ 51 6588
= 6601 291
+ 1 413
= 2026 6603
spec 15 137 1752
spec 6604 17 6605
refl 6600
law 6607
subst 6602 143 6591 6606 6608
+ 413 291
+ 51 2026
= 6610 6611
+ 5 3289
= 2200 6613
all 6614
spec 34 137 1752
spec 6615 51 6616
spec 6612 17 6617
subst 6599 6600 6592 6609 6618
= 6593 2026
refl 6587
law 6621
subst 6620 178 3881 3902 6622
subst 6595 6596 6592 6619 6623
subst 6594 6587 6592 6624 6622
+ 6591 51
+ 122 413
+ 6627 51
= 6628 1
+ 51 137
+ 17 6630
+ 122 291
+ 51 123
= 6632 6633
+ 137 8
+ 5 138
= 6635 6636
all 6637
spec 34 17 1752
spec 6638 51 6639
spec 6634 137 6640
+ 137 51
+ 17 6642
+ 413 51
+ 122 6644
= 6645 123
spec 6604 51 6605
refl 6643
law 6648
subst 6646 6642 6630 6647 6649
+ 6627 1
+ 122 2026
= 6651 6652
= 4630 6635
all 6654
spec 23 17 1752
spec 6655 137 6656
spec 6653 51 6657
subst 6629 6643 6631 6650 6658
subst 6629 6631 6592 6641 6659
s 6591
= 1 6628
+ 6591 0
s 6663
+ 6627 0
s 6665
= 6666 203
add0 6591
law 6668
refl 6664
law 6670
subst 6667 6663 6591 6669 6671
addS 6591 0
law 6673
subst 6629 6664 6661 6672 6674
refl 6626
law 6676
subst 6662 6626 6661 6675 6677
= 6589 203
refl 6586
law 6680
subst 6679 143 6591 6606 6681
subst 6590 6661 6626 6678 6682
subst 6590 6626 6592 6660 6683
subst 6590 6592 6587 6625 6684
+ 909 705
= 179 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 5218
all 6691
all 6692
+ 705 413
s 6694
* 6695 5
s 6696
= 5707 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 4806
= 17 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
imp 6710 89
imp 6693 6711
imp 6712 89
imp 6713 89
imp 393 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
+ 1470 876
= 179 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 5298
all 6728
all 6729
s 1215
* 6731 5
s 6732
= 851 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 122
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
imp 6746 89
imp 6730 6747
imp 6748 89
imp 6749 89
imp 393 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
s 6723
= 179 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 5298
all 6764
all 6765
* 122 909
s 6767
+ 6768 1
s 6731
* 6770 5
s 6771
= 6769 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 6767
= 17 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
imp 6785 89
imp 6766 6786
imp 6787 89
imp 6788 89
imp 393 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6758 6797
imp 979 5376
all 6799
all 6800
* 122 1470
s 6802
+ 6803 1
= 6804 988
imp 6805 89
all 6806
imp 6807 89
+ 993 6802
= 17 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6808 6814
imp 6815 89
imp 6816 89
imp 6801 6817
imp 6818 89
imp 6819 89
imp 393 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 5681 6828
all 6829
spec 1016 413 1752
spec 6830 143 6831
spec 6798 336 6832
= 5905 6733
imp 6834 89
all 6835
imp 6836 89
+ 6738 4818
= 17 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6837 6843
imp 6844 89
imp 6845 89
imp 6730 6846
imp 6847 89
imp 6848 89
imp 393 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6396 6857
spec 6858 1 1752
mp 5616 6859 1752
mp 6722 6833 6860
subst 6585 6586 6587 6685 6861
subst 6509 6510 158 6555 6862
intro 6863
mp 5617 1752 1752
intro 6865
intro 6866
mp 5619 1752 6867
intro 6868
dne 6869
mp 5617 6864 6870
intro 6871
mp 5616 1752 1752
intro 6873
intro 6874
mp 5619 1752 6875
intro 6876
dne 6877
mp 5616 6872 6878
intro 6879
mp 5620 6880 1752
mp 6473 1752 6881
intro 6882
gen 6883
mp 5622 6433 6884
intro 6885
dne 6886
intro 6887
gen 6888
intro 6889
gen 6890
mp 6212 6368 6891
intro 6892
gen 6893
gen 6894
gen 6895
mp 1261 6171 6896
intro 6897
= 748 4401
imp 6899 89
all 6900
imp 6901 89
+ 4406 137
= 17 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6902 6908
imp 6909 89
imp 6910 89
imp 5557 6911
imp 6912 89
imp 6913 89
imp 393 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 5568 114
imp 6922 6923
all 6924
all 6925
imp 1182 6926
all 6927
= 748 380
imp 6929 89
all 6930
imp 6931 89
+ 385 137
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 5533 6941
imp 6942 89
imp 6943 89
imp 393 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 5544 114
imp 6952 6953
all 6954
all 6955
ind 1182
imp 6226 242
spec 1067 17 1752
spec 6958 1 6959
mp 5544 6960 1752
subst 244 1 51 6961 5040
spec 6958 5 6959
mp 6952 6963 1752
subst 5007 51 1 6962 6964
intro 6965
intro 6966
gen 6967
gen 6968
mp 6956 6957 6969
= 17 5580
imp 6971 89
imp 5579 6972
imp 6973 89
imp 6974 89
all 6975
= 179 1697
imp 6977 89
all 6978
imp 6979 89
imp 6980 1200
all 6981
all 6982
* 3739 5
s 6984
= 851 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 122
= 17 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
imp 6998 89
imp 6983 6999
imp 7000 89
imp 7001 89
imp 393 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 5221 5341
imp 7011 89
imp 7012 89
imp 393 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 5618
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7010 7026
imp 979 5218
all 7028
all 7029
imp 7030 1081
imp 7031 89
imp 7032 89
imp 393 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 1096 5298
all 7042
all 7043
imp 7044 1131
imp 7045 89
imp 7046 89
imp 393 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 6399
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7041 7060
all 7061
spec 1153 122 1752
spec 7062 17 7063
spec 7027 5 7064
mp 6922 7065 1752
= 17 2096
imp 7067 89
imp 7021 7068
imp 7069 89
imp 7070 89
all 7071
= 748 6985
imp 7073 89
all 7074
imp 7075 89
+ 6990 137
= 17 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7076 7082
imp 7083 89
imp 7084 89
imp 6983 7085
imp 7086 89
imp 7087 89
imp 393 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
= 179 1849
imp 7097 89
all 7098
imp 7099 89
imp 7100 5218
all 7101
all 7102
* 3744 5
s 7104
= 851 7105
imp 7106 89
all 7107
imp 7108 89
* 1 7105
+ 7110 122
= 17 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7109 7116
imp 7117 89
imp 7118 89
imp 7103 7119
imp 7120 89
imp 7121 89
imp 393 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 5301 5774
imp 7131 89
imp 7132 89
imp 393 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 6399
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7130 7146
spec 6429 122 6430
spec 7147 5 7148
mp 7096 7149 1752
= 122 17
* 17 698
= 7152 1
mp 7067 1752 1752
intro 7154
intro 7155
mp 7069 1752 7156
intro 7157
dne 7158
subst 3065 17 2096 7159 4613
= 7152 6397
= 748 5223
imp 7162 89
all 7163
imp 7164 89
+ 5228 137
= 17 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7165 7171
imp 7172 89
imp 7173 89
imp 5221 7174
imp 7175 89
imp 7176 89
imp 393 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
= 1469 1714
imp 7186 89
all 7187
imp 7188 89
+ 1719 413
= 17 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7189 7195
imp 7196 89
imp 7197 89
imp 5301 7198
imp 7199 89
imp 7200 89
imp 393 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7141 5007
imp 7209 7210
imp 6026 114
imp 5403 7212
all 7213
spec 7214 5 1752
spec 7211 1 7215
= 122 414
imp 7217 89
imp 7185 7218
mp 7185 1752 1752
intro 7220
intro 7221
mp 7219 1752 7222
intro 7223
dne 7224
mp 7185 7216 7225
mp 7021 1752 1752
intro 7227
intro 7228
mp 7069 1752 7229
intro 7230
dne 7231
mp 7021 7226 7232
refl 414
law 7234
subst 7161 5 1 7233 7235
subst 7153 2096 17 7160 7236
mp 7217 1752 1752
intro 7238
intro 7239
mp 7219 1752 7240
intro 7241
dne 7242
subst 3879 414 17 7237 7243
mp 7151 1752 7244
intro 7245
gen 7246
mp 7072 7150 7247
intro 7248
dne 7249
mp 37 1752 7250
intro 7251
gen 7252
mp 6976 7066 7253
intro 7254
dne 7255
intro 7256
intro 7257
gen 7258
gen 7259
intro 7260
gen 7261
mp 6928 6970 7262
gen 7263
mp 1184 6898 7264
intro 7265
imp 6976 89
= 122 2096
imp 7268 89
imp 7021 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
* 749 17
s 7275
= 7 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 5
= 122 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
imp 7289 89
all 7290
= 413 405
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 403 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
all 7301
spec 530 5 1752
spec 7302 1 7303
spec 528 122 7304
= 137 6397
imp 7306 89
imp 7141 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
spec 7310 1 1752
= 137 386
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 384 7318
imp 7319 89
= 698 405
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 403 7325
imp 7326 89
= 698 1192
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 1191 7332
imp 7333 89
imp 7327 7334
imp 1265 7335
all 7336
all 7337
= 179 1270
imp 7339 89
all 7340
imp 7341 89
+ 1275 17
= 137 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7342 7348
imp 7349 89
imp 7350 89
imp 7338 7351
imp 7352 89
imp 7353 89
imp 7320 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
spec 7019 17 1752
* 51 17
s 7361
= 233 7362
imp 7363 89
all 7364
imp 7365 89
* 1 7362
+ 7367 51
= 122 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
* 417 137
s 7376
= 1099 7377
imp 7378 89
all 7379
imp 7380 89
* 1 7377
+ 7382 1097
= 413 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7381 7388
imp 7389 89
imp 933 7390
imp 1096 7391
all 7392
all 7393
imp 7394 7290
imp 7395 89
imp 7396 89
imp 7375 7397
imp 7398 89
spec 7357 5 1752
mp 7375 1752 1752
= 851 1697
imp 7402 89
all 7403
imp 7404 89
= 7 574
imp 7406 89
all 7407
imp 7408 89
* 1 574
+ 7410 5
= 698 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7409 7416
imp 7417 89
* 2724 413
s 7419
= 1187 7420
imp 7421 89
all 7422
imp 7423 89
* 1 7420
+ 7425 1185
= 698 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7424 7431
imp 7432 89
imp 7418 7433
imp 7405 7434
* 417 698
s 7436
= 5205 7437
imp 7438 89
all 7439
imp 7440 89
* 1 7437
+ 7442 5203
= 705 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7441 7448
imp 7449 89
imp 714 7450
imp 7100 7451
all 7452
spec 7453 5 1752
spec 7435 1 7454
= 4849 2447
imp 7456 89
all 7457
imp 7458 89
= 4864 5
imp 7460 89
all 7461
imp 7462 89
= 851 5
imp 7464 89
all 7465
imp 7466 89
imp 7463 7467
imp 3105 7468
= 748 17
imp 7470 89
all 7471
imp 7472 89
= 748 5
imp 7474 89
all 7475
imp 7476 89
imp 118 7477
imp 7473 7478
all 7479
spec 135 6 1752
spec 7480 698 7481
spec 7469 975 7482
mp 1096 7483 1752
spec 112 698 1752
mp 7459 7484 7485
mp 4396 7455 7486
mp 933 7487 1752
intro 7488
intro 7489
gen 7490
gen 7491
mp 7394 1752 7492
mp 7289 7493 1752
intro 7494
mp 7396 7401 7495
intro 7496
mp 7399 7400 7497
intro 7498
mp 7359 7360 7499
intro 7500
mp 7021 1752 7501
* 1505 17
s 7503
= 1025 7504
imp 7505 89
all 7506
imp 7507 89
* 1 7504
+ 7509 1023
= 122 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7508 7515
imp 7516 89
= 748 7504
imp 7518 89
all 7519
imp 7520 89
+ 7509 137
= 122 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
* 3739 122
s 7530
= 1469 7531
imp 7532 89
all 7533
imp 7534 89
* 1 7531
+ 7536 413
= 137 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7535 7542
imp 7543 89
= 7 7531
imp 7545 89
all 7546
imp 7547 89
+ 7536 5
= 137 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7548 7554
imp 7555 89
imp 7556 3879
imp 7544 7557
* 3744 137
s 7559
= 179 7560
imp 7561 89
all 7562
imp 7563 89
* 1 7560
+ 7565 17
= 413 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7564 7571
imp 7572 89
= 7 7560
imp 7574 89
all 7575
imp 7576 89
+ 7565 5
= 413 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7577 7583
imp 7584 89
imp 7585 114
imp 7573 7586
all 7587
= 179 574
imp 7589 89
all 7590
imp 7591 89
+ 7410 17
= 698 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7592 7598
imp 7599 89
imp 7418 114
imp 7600 7601
all 7602
all 7603
= 705 648
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 646 7609
imp 7610 89
= 705 803
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 802 7616
imp 7617 89
imp 7618 114
imp 7611 7619
all 7620
all 7621
all 7622
spec 816 17 1752
spec 7623 5 7624
spec 7604 747 7625
spec 7588 122 7626
spec 7558 2096 7627
mp 7529 7628 1752
= 1469 749
imp 7630 89
all 7631
imp 7632 89
= 1780 975
imp 7634 89
all 7635
imp 7636 89
= 7 4306
imp 7638 89
all 7639
imp 7640 89
+ 4311 5
= 137 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7641 7647
imp 7648 89
= 946 7531
imp 7650 89
all 7651
imp 7652 89
+ 7536 944
= 137 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7653 7659
imp 7660 89
imp 7649 7661
imp 7637 7662
imp 4396 7391
all 7664
spec 7665 137 1752
spec 7663 1 7666
spec 102 747 1752
mp 7633 7667 7668
mp 7289 7669 1752
mp 7517 7629 7670
mp 7268 7502 7671
intro 7672
mp 7271 7313 7673
intro 7674
mp 7312 1752 7675
intro 7676
gen 7677
mp 7291 7305 7678
intro 7679
dne 7680
intro 7681
mp 1080 1752 1752
intro 7683
intro 7684
mp 1082 1752 7685
intro 7686
dne 7687
mp 1080 7682 7688
intro 7689
mp 982 1752 1752
intro 7691
intro 7692
mp 1082 1752 7693
intro 7694
dne 7695
mp 982 7690 7696
intro 7697
mp 1083 1752 1752
intro 7699
intro 7700
mp 1085 1752 7701
intro 7702
dne 7703
mp 1083 7698 7704
intro 7705
mp 393 1752 1752
intro 7707
intro 7708
mp 1085 1752 7709
intro 7710
dne 7711
mp 393 7706 7712
intro 7713
mp 1086 7714 1752
mp 7274 1752 7715
intro 7716
gen 7717
mp 1088 1752 7718
intro 7719
dne 7720
mp 7267 1752 7721
intro 7722
gen 7723
mp 1091 1752 7724
intro 7725
dne 7726
intro 7727
gen 7728
gen 7729
gen 7730
mp 1154 7266 7731
intro 7732
= 748 7362
imp 7734 89
all 7735
imp 7736 89
+ 7367 137
= 122 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
= 7 7362
imp 7746 89
all 7747
imp 7748 89
+ 7367 5
= 122 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7749 7755
imp 7756 89
= 122 1
imp 7757 7758
imp 7745 7759
= 179 1443
imp 7761 89
all 7762
imp 7763 89
+ 1448 17
= 137 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
= 7 1443
imp 7773 89
all 7774
imp 7775 89
+ 1448 5
= 137 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7776 7782
imp 7783 89
imp 7784 114
imp 7772 7785
all 7786
= 698 648
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 646 7792
imp 7793 89
= 698 803
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 802 7799
imp 7800 89
imp 7801 114
imp 7794 7802
all 7803
all 7804
all 7805
spec 816 5 1752
spec 7806 1 7807
spec 814 0 7808
spec 7787 17 7809
spec 7760 51 7810
mp 1053 7811 1752
mp 393 7812 1752
intro 7813
mp 1053 1752 1752
intro 7815
intro 7816
mp 1055 1752 7817
intro 7818
dne 7819
mp 1053 7814 7820
intro 7821
mp 1041 1752 1752
intro 7823
intro 7824
mp 1055 1752 7825
intro 7826
dne 7827
mp 1041 7822 7828
intro 7829
mp 1056 1752 1752
intro 7831
intro 7832
mp 1058 1752 7833
intro 7834
dne 7835
mp 1056 7830 7836
intro 7837
mp 1058 1752 7709
intro 7839
dne 7840
mp 393 7838 7841
intro 7842
mp 1059 7843 1752
mp 4521 1752 7844
intro 7845
gen 7846
mp 1061 1752 7847
intro 7848
dne 7849
mp 230 1752 7850
intro 7851
gen 7852
mp 1064 1752 7853
intro 7854
dne 7855
intro 7856
gen 7857
gen 7858
mp 1068 7733 7859
intro 7860
imp 1092 89
all 7862
imp 7863 89
imp 1020 7864
all 7865
imp 1065 89
all 7867
imp 7868 89
ind 1020
spec 7867 51 1752
mp 448 7871 5189
intro 7872
mp 7869 7870 7873
imp 5568 89
all 7875
imp 7876 89
* 1 17
spec 7875 7878 1752
* 122 698
s 7880
+ 7881 1
= 7882 4401
imp 7883 89
all 7884
imp 7885 89
+ 4406 7880
= 17 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
imp 7894 89
imp 5557 7895
imp 7896 89
imp 7897 89
imp 393 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 1142 7906
* 122 705
s 7908
+ 7909 1
= 7910 988
imp 7911 89
all 7912
imp 7913 89
+ 993 7908
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
imp 7922 89
imp 5591 7923
imp 7924 89
imp 7925 89
imp 393 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 1214 7934
all 7935
spec 1016 17 1752
spec 7936 5 7937
spec 7907 1 7938
mp 974 7939 1752
mp 1013 7879 7940
intro 7941
mp 7877 1752 7942
intro 7943
gen 7944
mp 1019 1752 7945
intro 7946
dne 7947
intro 7948
gen 7949
mp 7866 7874 7950
gen 7951
mp 1022 7861 7952
intro 7953
* 137 698
s 7955
+ 7956 1
= 7957 4401
imp 7958 89
all 7959
imp 7960 89
+ 4406 7955
= 17 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
imp 5557 7970
imp 7971 89
imp 7972 89
imp 393 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
* 413 705
s 7982
+ 7983 1
= 7984 6985
imp 7985 89
all 7986
imp 7987 89
+ 6990 7982
= 17 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 7988 7994
imp 7995 89
imp 7996 89
imp 6983 7997
imp 7998 89
imp 7999 89
imp 393 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
= 7 571
imp 8009 89
all 8010
imp 8011 89
* 1 571
+ 8013 5
= 698 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
imp 8021 412
imp 6980 8022
all 8023
all 8024
imp 8025 89
imp 7996 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 714 412
imp 7100 8034
all 8035
all 8036
imp 8037 89
imp 7118 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
* 17 137
= 909 878
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 875 8052
imp 8053 89
imp 8054 412
imp 869 8055
all 8056
all 8057
imp 8058 89
imp 865 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
all 8067
all 8068
spec 901 5 1752
spec 8069 1 8070
spec 899 493 8071
spec 8046 8047 8072
* 698 876
s 8074
+ 8075 1
= 8076 7105
imp 8077 89
all 8078
imp 8079 89
+ 7110 8074
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
imp 8088 89
imp 7103 8089
imp 8090 89
imp 8091 89
imp 393 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 2291 5298
all 8101
all 8102
* 705 909
s 8104
+ 8105 1
= 8106 2299
imp 8107 89
all 8108
imp 8109 89
+ 2304 8104
= 17 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8110 8116
imp 8117 89
imp 8118 89
imp 8103 8119
imp 8120 89
imp 8121 89
imp 393 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
= 122 386
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 384 8135
imp 8136 89
= 413 5210
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 5209 8142
imp 8143 89
imp 7298 8144
imp 7100 8145
all 8146
all 8147
= 122 8081
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
imp 8080 8153
imp 8154 89
imp 8155 89
imp 8148 8156
imp 8157 89
imp 8158 89
imp 8137 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
spec 8128 5 1752
spec 8162 1 1752
= 291 2447
imp 8167 89
all 8168
imp 8169 89
s 2017
= 7 8171
imp 8172 89
all 8173
imp 8174 89
* 1 8171
+ 8176 5
= 413 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8175 8182
imp 8183 89
imp 8184 7757
imp 8170 8185
spec 8024 0 1752
spec 8186 51 8187
spec 453 413 1752
mp 4008 8188 8189
mp 1456 8190 1752
mp 393 1752 8191
= 5 705
imp 8193 89
* 417 413
s 8195
= 1187 8196
imp 8197 89
all 8198
imp 8199 89
* 1 8196
+ 8201 1185
= 698 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8200 8207
imp 8208 89
+ 417 1
= 8210 1697
imp 8211 89
all 8212
imp 8213 89
+ 2724 1
= 8215 1849
imp 8216 89
all 8217
imp 8218 89
* 2724 698
s 8220
= 7 8221
imp 8222 89
all 8223
imp 8224 89
* 1 8221
+ 8226 5
= 705 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8225 8232
imp 8233 89
imp 8234 2739
imp 8219 8235
* 1 876
imp 885 8021
imp 2291 8238
all 8239
spec 8240 6 1752
spec 8236 8237 8241
= 8215 6
imp 8243 89
all 8244
imp 8245 89
imp 7467 8246
spec 185 6 1752
spec 8247 705 8248
mp 1265 8249 1752
mp 8214 8242 8250
* 493 698
s 8252
= 7 8253
imp 8254 89
all 8255
imp 8256 89
* 1 8253
+ 8258 5
= 705 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8257 8264
imp 8265 89
= 5205 8221
imp 8267 89
all 8268
imp 8269 89
+ 8226 5203
= 705 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8270 8276
imp 8277 89
imp 8266 8278
imp 3302 8279
* 417 705
s 8281
= 5285 8282
imp 8283 89
all 8284
imp 8285 89
* 1 8282
+ 8287 5283
= 876 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8286 8293
imp 8294 89
imp 885 8295
imp 1653 8296
all 8297
spec 8298 5 1752
spec 8280 1 8299
mp 1265 8300 1752
all 8240
imp 2328 919
all 8303
all 8304
= 851 1849
imp 8306 89
all 8307
imp 8308 89
imp 810 8266
imp 8309 8310
imp 8305 8311
* 178 909
s 8313
= 7 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 5
= 1470 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
imp 8327 885
imp 4264 8328
all 8329
all 8330
imp 8021 885
imp 2291 8332
imp 8331 8333
all 8334
* 178 1470
s 8336
= 7 8337
imp 8338 89
all 8339
imp 8340 89
* 1 8337
+ 8342 5
= 1536 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8341 8348
imp 8349 89
imp 8350 918
imp 697 8351
all 8352
all 8353
imp 714 918
imp 926 8355
imp 8354 8356
all 8357
all 8358
* 178 1536
s 8360
= 7 8361
imp 8362 89
all 8363
imp 8364 89
* 1 8361
+ 8366 5
= 1551 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8365 8372
imp 8373 89
= 1470 707
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 704 8379
imp 8380 89
imp 8374 8381
imp 697 8382
all 8383
all 8384
= 876 829
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 827 8390
imp 8391 89
imp 8392 8327
imp 926 8393
imp 8385 8394
all 8395
all 8396
all 8397
* 178 1551
s 8399
= 7 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 5
= 1645 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
imp 8413 714
imp 697 8414
all 8415
all 8416
imp 933 8350
imp 926 8418
imp 8417 8419
all 8420
all 8421
all 8422
all 8423
= 2536 911
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 908 8429
imp 8430 89
imp 8431 714
imp 697 8432
all 8433
all 8434
= 1551 707
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 704 8440
imp 8441 89
imp 933 8442
imp 926 8443
imp 8435 8444
all 8445
all 8446
all 8447
all 8448
all 8449
spec 942 413 1752
spec 8450 137 8451
spec 8424 122 8452
spec 8398 17 8453
spec 8359 2447 8454
spec 8335 5 8455
spec 8312 1 8456
mp 8302 8457 1752
mp 6980 8458 1752
mp 412 8459 1752
mp 8021 8301 8460
mp 8209 8251 8461
intro 8462
= 25 876
imp 8464 89
all 8465
imp 8466 89
imp 5007 89
imp 8468 7467
imp 131 8469
spec 220 5 1752
spec 8470 705 8471
= 851 6
imp 8473 89
all 8474
imp 8475 89
imp 8476 131
spec 377 5 1752
spec 8477 705 8478
mp 6980 8479 1752
mp 8467 8472 8480
mp 8194 8481 1752
mp 1265 8463 8482
mp 1199 1752 8483
intro 8484
* 17 1470
s 8486
+ 8487 1
s 6
* 8489 137
s 8490
= 8488 8491
imp 8492 89
all 8493
imp 8494 89
* 1 8491
+ 8496 8486
= 413 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8495 8502
imp 8503 89
subst 2800 5 705 1752 5027
* 1850 137
s 8506
= 5205 8507
imp 8508 89
all 8509
imp 8510 89
* 1 8507
+ 8512 5203
= 413 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8511 8518
imp 8519 89
= 7 1699
imp 8521 89
all 8522
imp 8523 89
+ 1704 5
= 137 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8524 8530
imp 8531 89
= 2448 1699
imp 8533 89
all 8534
imp 8535 89
+ 1704 705
= 137 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8536 8542
imp 8543 89
+ 1697 1
* 1849 137
s 8546
= 8545 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 876
= 413 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
= 7 8547
imp 8561 89
all 8562
imp 8563 89
+ 8552 5
= 413 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8564 8570
imp 8571 89
= 705 1
imp 8572 8573
imp 8560 8574
* 1755 413
s 8576
= 179 8577
imp 8578 89
all 8579
imp 8580 89
* 1 8577
+ 8582 17
= 698 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8581 8588
imp 8589 89
= 7 8577
imp 8591 89
all 8592
imp 8593 89
+ 8582 5
= 698 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
imp 8602 114
imp 8590 8603
all 8604
= 179 8253
imp 8606 89
all 8607
imp 8608 89
+ 8258 17
= 705 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8266 114
imp 8617 8618
all 8619
all 8620
= 876 648
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 646 8626
imp 8627 89
= 876 803
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 802 8633
imp 8634 89
imp 8635 114
imp 8628 8636
all 8637
all 8638
all 8639
spec 816 122 1752
spec 8640 17 8641
spec 8621 705 8642
spec 8605 698 8643
spec 8575 1 8644
* 1697 413
s 8646
= 2448 8647
imp 8648 89
all 8649
imp 8650 89
* 1 8647
+ 8652 705
= 698 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 8651 8658
imp 8659 89
= 8545 1697
imp 8661 89
all 8662
imp 8663 89
+ 1849 1
= 8665 1849
imp 8666 89
all 8667
imp 8668 89
* 1849 698
s 8670
= 7 8671
imp 8672 89
all 8673
imp 8674 89
* 1 8671
+ 8676 5
= 705 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8675 8682
imp 8683 89
imp 8684 8572
imp 8669 8685
spec 8240 705 1752
spec 8686 698 8687
spec 102 2447 1752
mp 8664 8688 8689
mp 8660 8690 1752
mp 8544 8645 8691
= 179 611
imp 8693 89
all 8694
imp 8695 89
* 1 611
+ 8697 17
= 413 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
subst 8705 5 705 1752 1752
mp 8532 8692 8706
subst 8520 698 1 8707 1752
subst 8504 705 5 8505 8708
mp 1199 1752 8709
intro 8710
mp 8194 8485 8711
intro 8712
dne 8713
intro 8714
intro 8715
gen 8716
gen 8717
mp 6983 1752 8718
mp 7996 8719 1752
intro 8720
mp 7999 8192 8721
intro 8722
mp 8002 8166 8723
intro 8724
mp 8164 8165 8725
intro 8726
intro 8727
mp 8025 1752 1752
intro 8729
intro 8730
mp 8027 1752 8731
intro 8732
dne 8733
mp 8025 8728 8734
intro 8735
mp 7996 1752 1752
intro 8737
intro 8738
mp 8027 1752 8739
intro 8740
dne 8741
mp 7996 8736 8742
intro 8743
mp 8028 8744 1752
mp 8130 1752 8745
intro 8746
gen 8747
mp 8030 1752 8748
intro 8749
dne 8750
mp 8100 1752 8751
intro 8752
gen 8753
mp 8033 8073 8754
intro 8755
dne 8756
intro 8757
mp 865 1752 1752
intro 8759
intro 8760
mp 964 1752 8761
intro 8762
dne 8763
mp 865 8758 8764
intro 8765
mp 962 1752 1752
intro 8767
intro 8768
mp 964 1752 8769
intro 8770
dne 8771
mp 962 8766 8772
intro 8773
mp 965 1752 1752
intro 8775
intro 8776
mp 967 1752 8777
intro 8778
dne 8779
mp 965 8774 8780
intro 8781
mp 967 1752 7709
intro 8783
dne 8784
mp 393 8782 8785
intro 8786
mp 968 8787 1752
mp 8008 1752 8788
intro 8789
gen 8790
mp 970 1752 8791
intro 8792
dne 8793
mp 7981 1752 8794
intro 8795
gen 8796
mp 973 1752 8797
intro 8798
dne 8799
intro 8800
gen 8801
gen 8802
gen 8803
mp 1017 7954 8804
intro 8805
* 493 705
s 8807
= 7 8808
imp 8809 89
all 8810
imp 8811 89
* 1 8808
+ 8813 5
= 876 8814
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8812 8819
imp 8820 89
imp 8821 89
all 8822
imp 918 89
all 8824
imp 8825 89
= 1470 405
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 403 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
all 8836
spec 530 698 1752
spec 8837 413 8838
spec 8826 5 8839
= 179 8808
imp 8841 89
all 8842
imp 8843 89
+ 8813 17
= 876 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 8844 8850
imp 8851 89
* 747 876
s 8853
= 7 8854
imp 8855 89
all 8856
imp 8857 89
* 1 8854
+ 8859 5
= 909 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8858 8865
imp 8866 89
* 747 698
s 8868
= 179 8869
imp 8870 89
all 8871
imp 8872 89
* 1 8869
+ 8874 17
= 705 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8873 8880
imp 8881 89
= 7 8869
imp 8883 89
all 8884
imp 8885 89
+ 8874 5
= 705 8887
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
imp 8886 8892
imp 8893 89
imp 8894 114
imp 8882 8895
* 749 705
s 8897
= 179 8898
imp 8899 89
all 8900
imp 8901 89
* 1 8898
+ 8903 17
= 876 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8902 8909
imp 8910 89
= 7 8898
imp 8912 89
all 8913
imp 8914 89
+ 8903 5
= 876 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 8915 8921
imp 8922 89
imp 8923 114
imp 8911 8924
all 8925
* 493 876
s 8927
= 179 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 17
= 909 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
= 7 8928
imp 8942 89
all 8943
imp 8944 89
+ 8933 5
= 909 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8945 8951
imp 8952 89
imp 8953 114
imp 8941 8954
all 8955
all 8956
= 1470 648
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 646 8962
imp 8963 89
= 1470 803
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 802 8969
imp 8970 89
imp 8971 114
imp 8964 8972
all 8973
all 8974
all 8975
spec 816 413 1752
spec 8976 137 8977
spec 8957 17 8978
spec 8926 1 8979
spec 8896 5 8980
= 851 137
imp 8982 89
all 8983
imp 8984 89
= 748 413
imp 8986 89
all 8987
imp 8988 89
imp 8867 8894
imp 8989 8990
imp 869 8328
all 8992
spec 8993 17 1752
spec 8991 1 8994
mp 8985 8995 1752
mp 8821 8996 1752
mp 7418 8981 8997
mp 7600 8998 1752
subst 8867 1 5 8999 1752
mp 8852 1752 9000
intro 9001
gen 9002
mp 8823 8840 9003
intro 9004
dne 9005
intro 9006
intro 9007
intro 9008
gen 9009
gen 9010
gen 9011
gen 9012
gen 9013
gen 9014
gen 9015
mp 943 8806 9016
intro 9017
imp 558 241
imp 295 9019
all 9020
+ 413 17
+ 9022 1
= 9023 5
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 9021 9028
imp 9029 89
imp 9030 89
imp 295 9031
imp 9032 89
imp 9033 89
all 9034
+ 698 122
+ 9036 1
= 9037 5
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 481 9042
imp 9043 89
imp 9044 89
imp 295 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
spec 491 123 1752
spec 9050 5 9051
imp 918 412
imp 1096 9053
all 9054
all 9055
imp 9056 89
imp 1166 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 885 836
imp 869 9066
all 9067
all 9068
imp 9069 89
all 9070
= 8 413
imp 9072 89
all 9073
imp 9074 89
imp 9075 241
imp 295 9076
all 9077
= 3289 5
imp 9079 89
all 9080
imp 9081 89
imp 918 836
imp 1096 9083
all 9084
all 9085
imp 9086 89
all 9087
imp 9088 89
imp 9082 9089
imp 9078 9090
imp 295 9091
= 4849 5
imp 9093 89
all 9094
imp 9095 89
imp 8327 836
imp 697 9097
all 9098
all 9099
imp 9100 89
all 9101
imp 9102 89
imp 9096 9103
imp 481 9104
imp 295 9105
all 9106
= 1536 707
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 704 9112
imp 9113 89
imp 9114 836
imp 697 9115
all 9116
all 9117
imp 9118 89
all 9119
imp 9120 89
imp 7463 9121
imp 481 9122
imp 295 9123
all 9124
all 9125
spec 849 137 1752
spec 9126 122 9127
spec 9107 17 9128
spec 9092 1 9129
mp 295 9130 1752
mp 9021 9131 1752
= 2026 9022
imp 9133 89
all 9134
imp 9135 89
= 3289 9036
imp 9137 89
all 9138
imp 9139 89
imp 9041 9082
imp 9140 9141
= 4849 17
imp 9143 89
all 9144
imp 9145 89
imp 118 9096
imp 9146 9147
all 9148
spec 135 137 1752
spec 9149 3679 9150
spec 9142 1 9151
= 3679 3679
spec 9134 5 1752
refl 3679
law 9155
mp 9153 9154 9156
intro 9157
mp 9136 9152 9158
mp 9027 9159 1752
mp 4725 9132 9160
= 1469 1270
imp 9162 89
all 9163
imp 9164 89
+ 1275 413
= 17 9166
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 9165 9171
imp 9172 89
imp 8327 412
imp 1265 9174
all 9175
all 9176
imp 9177 89
imp 9173 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
= 748 1591
imp 9187 89
all 9188
imp 9189 89
+ 1596 137
= 5 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9190 9196
imp 9197 89
= 137 8014
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 8012 9203
imp 9204 89
= 122 8014
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 8012 9210
imp 9211 89
imp 9205 9212
imp 1096 9213
all 9214
all 9215
imp 9216 89
imp 9198 9217
imp 9218 89
imp 9219 89
all 9220
imp 9075 353
imp 295 9222
all 9223
= 8 698
imp 9225 89
all 9226
imp 9227 89
imp 9228 683
imp 295 9229
all 9230
* 975 137
s 9232
= 179 9233
imp 9234 89
all 9235
imp 9236 89
* 1 9233
+ 9238 17
= 5 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 9237 9244
imp 9245 89
= 413 707
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 704 9251
imp 9252 89
imp 9253 721
imp 1265 9254
all 9255
all 9256
imp 9257 89
imp 9246 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 478 9263
imp 9231 9264
imp 679 9265
imp 478 562
imp 295 9267
all 9268
= 5 7593
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 7592 9274
imp 9275 89
= 698 878
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 875 9281
imp 9282 89
= 122 878
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 875 9288
imp 9289 89
imp 9283 9290
imp 697 9291
all 9292
all 9293
imp 9294 89
imp 9276 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 558 9300
imp 9269 9301
imp 554 9302
all 9303
spec 737 1 1752
spec 736 5 9305
spec 9304 122 9306
spec 9266 17 9307
mp 458 9308 1752
mp 9224 9309 1752
= 9037 17
imp 9311 89
all 9312
imp 9313 89
= 123 9036
imp 9315 89
all 9316
imp 9317 89
+ 705 137
= 138 9319
imp 9320 89
all 9321
imp 9322 89
+ 9319 1
= 9324 5
imp 9325 89
all 9326
imp 9327 89
imp 9328 821
imp 9323 9329
imp 118 4725
imp 4649 9331
all 9332
spec 135 17 1752
spec 9333 9022 9334
spec 9330 5 9335
+ 17 413
= 9337 9022
spec 9316 413 1752
spec 3885 413 3886
mp 9338 9339 9340
intro 9341
mp 9318 9336 9342
mp 9314 9343 1752
mp 127 9310 9344
= 1780 5223
imp 9346 89
all 9347
imp 9348 89
+ 5228 698
= 17 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9349 9355
imp 9356 89
imp 8350 412
imp 5202 9358
all 9359
all 9360
imp 9361 89
imp 9357 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
spec 9368 1 1752
imp 918 9212
imp 1096 9372
all 9373
all 9374
imp 9375 89
imp 9198 9376
imp 9377 89
spec 9181 17 1752
mp 9198 1752 1752
= 413 8259
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 8257 9385
imp 9386 89
= 137 8259
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 8257 9392
imp 9393 89
imp 9387 9394
imp 3105 9395
= 413 878
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 875 9401
imp 9402 89
imp 9283 9403
imp 5202 9404
all 9405
spec 9406 5 1752
spec 9396 1 9407
mp 1096 9408 1752
* 493 909
s 9410
= 7 9411
imp 9412 89
all 9413
imp 9414 89
* 1 9411
+ 9416 5
= 1470 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9415 9422
imp 9423 89
imp 9424 9387
imp 3105 9425
imp 8350 9283
imp 5202 9427
all 9428
spec 9429 5 1752
spec 9426 1 9430
mp 1096 9431 1752
mp 918 9432 1752
mp 9205 9409 9433
intro 9434
intro 9435
gen 9436
gen 9437
mp 9375 9380 9438
intro 9439
mp 9378 9379 9440
intro 9441
mp 9183 9371 9442
intro 9443
intro 9444
mp 9216 1752 1752
intro 9446
intro 9447
mp 9218 1752 9448
intro 9449
dne 9450
mp 9216 9445 9451
intro 9452
intro 9380
intro 9454
mp 9218 1752 9455
intro 9456
dne 9457
mp 9198 9453 9458
intro 9459
mp 9219 9460 1752
mp 9370 1752 9461
intro 9462
gen 9463
mp 9221 9345 9464
intro 9465
dne 9466
mp 9186 1752 9467
intro 9468
gen 9469
mp 9071 9161 9470
intro 9471
dne 9472
intro 9473
mp 9027 1752 1752
intro 9475
intro 9476
mp 9029 1752 9477
intro 9478
dne 9479
mp 9027 9474 9480
intro 9481
mp 9021 1752 1752
intro 9483
intro 9484
mp 9029 1752 9485
intro 9486
dne 9487
mp 9021 9482 9488
intro 9489
mp 9030 1752 1752
intro 9491
intro 9492
mp 9032 1752 9493
intro 9494
dne 9495
mp 9030 9490 9496
intro 9497
mp 295 1752 1752
intro 9499
intro 9500
mp 9032 1752 9501
intro 9502
dne 9503
mp 295 9498 9504
intro 9505
mp 9033 9506 1752
mp 9065 1752 9507
intro 9508
gen 9509
mp 9035 9052 9510
intro 9511
dne 9512
gen 9513
gen 9514
gen 9515
gen 9516
mp 902 9018 9517
intro 9518
= 179 137
imp 9520 89
all 9521
imp 9522 89
imp 885 9212
imp 9523 9524
all 9525
all 9526
imp 9527 89
all 9528
imp 9529 89
imp 478 9530
all 9531
= 25 17
imp 9533 89
all 9534
imp 9535 89
spec 9531 5 1752
spec 102 5 1752
mp 9536 9537 9538
intro 9539
= 179 747
imp 9541 89
all 9542
imp 9543 89
imp 9544 9524
all 9545
all 9546
imp 9547 89
all 9548
imp 9549 89
imp 609 9550
imp 9531 9551
all 9552
= 2 17
imp 9554 89
all 9555
imp 9556 89
imp 397 837
all 9558
all 9559
imp 9560 89
all 9561
imp 9562 89
imp 9557 9563
ind 9531
= 0 405
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 403 9570
imp 9571 89
imp 8021 9572
imp 397 9573
all 9574
all 9575
spec 9561 0 1752
= 179 17
imp 9578 89
all 9579
imp 9580 89
spec 191 5 1752
= 851 0
imp 9583 89
all 9584
imp 9585 89
imp 107 7467
imp 9586 9587
spec 7480 0 7481
spec 9588 5 9589
mp 397 9590 1752
spec 107 5 1752
mp 9557 9591 9592
mp 9581 9582 9593
intro 9594
dne 9595
intro 9596
intro 9597
gen 9598
gen 9599
mp 9576 9577 9600
intro 9601
intro 9602
mp 9564 9565 9603
mp 478 1752 1752
= 179 749
imp 9606 89
all 9607
imp 9608 89
imp 918 721
imp 9609 9610
all 9611
all 9612
imp 9613 89
all 9614
imp 9615 89
imp 8266 89
all 9617
imp 885 89
all 9619
imp 9620 89
= 909 405
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 403 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
all 9631
spec 530 413 1752
spec 9632 137 9633
spec 9621 5 9634
imp 8327 9290
imp 979 9636
all 9637
all 9638
imp 9639 89
all 9640
imp 9641 89
* 747 413
s 9643
= 179 9644
imp 9645 89
all 9646
imp 9647 89
* 1 9644
+ 9649 17
= 5 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9648 9655
imp 9656 89
imp 9403 9290
imp 869 9658
all 9659
all 9660
imp 9661 89
imp 9657 9662
imp 9663 89
imp 9664 89
all 9665
imp 9075 3468
imp 295 9667
all 9668
= 179 1491
imp 9670 89
all 9671
imp 9672 89
+ 1496 17
= 5 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9673 9679
imp 9680 89
= 698 911
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 908 9686
imp 9687 89
= 122 911
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 908 9693
imp 9694 89
imp 9688 9695
imp 1096 9696
all 9697
all 9698
imp 9699 89
imp 9681 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9075 9705
imp 9669 9706
imp 1326 9707
= 59 705
imp 9709 89
all 9710
imp 9711 89
imp 478 9712
imp 295 9713
all 9714
= 5 8845
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 8844 9720
imp 9721 89
= 705 8320
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 8318 9727
imp 9728 89
= 122 8320
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 8318 9734
imp 9735 89
imp 9729 9736
imp 697 9737
all 9738
all 9739
imp 9740 89
imp 9722 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9228 9746
imp 9715 9747
imp 2680 9748
all 9749
= 876 707
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 704 9755
imp 9756 89
imp 9757 721
imp 697 9758
all 9759
all 9760
imp 9761 89
imp 693 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 478 9767
imp 686 9768
imp 679 9769
all 9770
all 9771
spec 737 5 1752
spec 9772 122 9773
spec 9750 17 9774
spec 9708 1 9775
mp 554 9776 1752
= 8 705
imp 9778 89
all 9779
imp 9780 89
imp 9781 3468
imp 295 9782
spec 9783 1 1752
mp 295 9784 1752
= 138 698
imp 9786 89
all 9787
imp 9788 89
= 25 413
imp 9790 89
all 9791
imp 9792 89
imp 4725 118
imp 9793 9794
spec 135 1 1752
spec 134 122 9796
spec 9795 413 9797
mp 558 9798 1752
mp 9789 9799 1752
mp 9228 9785 9800
intro 9801
intro 9802
gen 9803
mp 565 9777 9804
= 4849 137
imp 9806 89
all 9807
imp 9808 89
imp 7463 118
imp 8467 9810
spec 134 698 9796
spec 9811 122 9812
* 747 705
s 9814
= 7 9815
imp 9816 89
all 9817
imp 9818 89
* 1 9815
+ 9820 5
= 876 9821
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 9819 9826
imp 9827 89
= 8 876
imp 9829 89
all 9830
imp 9831 89
imp 9828 9832
= 8 909
imp 9834 89
all 9835
imp 9836 89
imp 918 9837
all 9838
= 8 1470
imp 9840 89
all 9841
imp 9842 89
imp 8833 9843
all 9844
all 9845
spec 742 698 1752
spec 9846 413 9847
spec 9839 17 9848
spec 9833 1 9849
mp 8266 9850 1752
mp 9781 9813 9851
mp 9809 9852 1752
mp 558 9805 9853
imp 8350 9695
imp 4396 9855
all 9856
all 9857
imp 9858 89
all 9859
imp 9860 89
spec 9859 1 1752
= 5 413
imp 9863 89
= 698 8946
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 8945 9869
imp 9870 89
= 137 8946
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 8945 9876
imp 9877 89
imp 9871 9878
imp 2840 9879
= 413 8320
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 8318 9885
imp 9886 89
imp 9729 9887
imp 1265 9888
all 9889
spec 9890 5 1752
spec 9880 1 9891
mp 869 9892 1752
* 493 1470
s 9894
= 7 9895
imp 9896 89
all 9897
imp 9898 89
* 1 9895
+ 9900 5
= 1536 9901
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9899 9906
imp 9907 89
imp 9908 9871
imp 2840 9909
imp 8374 9729
imp 1265 9911
all 9912
spec 9913 5 1752
spec 9910 1 9914
mp 869 9915 1752
mp 8327 9916 1752
mp 9403 9893 9917
intro 9918
= 25 698
imp 9920 89
all 9921
imp 9922 89
spec 8470 413 8471
spec 8477 413 8478
mp 979 9925 1752
mp 9923 9924 9926
mp 9864 9927 1752
mp 869 9919 9928
mp 9290 1752 9929
intro 9930
* 6 876
s 9932
= 179 9933
imp 9934 89
all 9935
imp 9936 89
* 1 9933
+ 9938 17
= 137 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9937 9944
imp 9945 89
subst 2800 5 413 1752 5027
* 975 909
s 9948
= 7 9949
imp 9950 89
all 9951
imp 9952 89
* 1 9949
+ 9954 5
= 1470 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9953 9960
imp 9961 89
* 2447 876
s 9963
= 7 9964
imp 9965 89
all 9966
imp 9967 89
* 1 9964
+ 9969 5
= 137 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9968 9975
imp 9976 89
= 748 9949
imp 9978 89
all 9979
imp 9980 89
+ 9954 137
= 1470 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9981 9987
imp 9988 89
* 2447 1470
s 9990
= 1469 9991
imp 9992 89
all 9993
imp 9994 89
* 1 9991
+ 9996 413
= 1536 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 9995 10002
imp 10003 89
= 7 9991
imp 10005 89
all 10006
imp 10007 89
+ 9996 5
= 1536 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
imp 10016 3879
imp 10004 10017
* 1697 1536
s 10019
= 179 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 17
= 1551 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
= 7 10020
imp 10034 89
all 10035
imp 10036 89
+ 10025 5
= 1551 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 10037 10043
imp 10044 89
imp 10045 114
imp 10033 10046
all 10047
* 493 1551
s 10049
= 179 10050
imp 10051 89
all 10052
imp 10053 89
* 1 10050
+ 10055 17
= 1645 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10054 10061
imp 10062 89
= 7 10050
imp 10064 89
all 10065
imp 10066 89
+ 10055 5
= 1645 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10067 10073
imp 10074 89
imp 10075 114
imp 10063 10076
all 10077
all 10078
= 2536 648
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 646 10084
imp 10085 89
= 2536 803
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 802 10091
imp 10092 89
imp 10093 114
imp 10086 10094
all 10095
all 10096
all 10097
spec 816 909 1752
spec 10098 876 10099
spec 10079 413 10100
spec 10048 122 10101
spec 10018 1 10102
mp 9989 10103 1752
mp 9962 10104 1752
subst 9977 122 1 10105 1752
intro 10106
* 6 1470
s 10108
= 179 10109
imp 10110 89
all 10111
imp 10112 89
* 1 10109
+ 10114 17
= 1536 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10113 10120
imp 10121 89
= 1 698
refl 413
law 10124
subst 10123 413 5 9947 10125
subst 10122 5 413 10126 1752
mp 9962 10107 10127
subst 9946 413 5 9947 10128
mp 9290 1752 10129
intro 10130
mp 9864 9931 10131
intro 10132
dne 10133
intro 10134
intro 10135
gen 10136
gen 10137
mp 9639 9862 10138
intro 10139
intro 10140
mp 9661 1752 1752
intro 10142
intro 10143
mp 9663 1752 10144
intro 10145
dne 10146
mp 9661 10141 10147
intro 10148
mp 9657 1752 1752
intro 10150
intro 10151
mp 9663 1752 10152
intro 10153
dne 10154
mp 9657 10149 10155
intro 10156
mp 9664 10157 1752
mp 9861 1752 10158
intro 10159
gen 10160
mp 9666 9854 10161
intro 10162
dne 10163
mp 9642 1752 10164
intro 10165
gen 10166
mp 9618 9635 10167
intro 10168
dne 10169
mp 9616 1752 10170
intro 10171
gen 10172
mp 9529 9605 10173
intro 10174
dne 10175
intro 10176
= 25 178
imp 10178 89
all 10179
imp 10180 89
imp 196 118
imp 10181 10182
spec 134 203 9796
spec 10183 17 10184
spec 112 1 1752
mp 112 10185 10186
mp 609 10187 1752
mp 478 10177 10188
intro 10189
intro 10190
gen 10191
mp 9553 9604 10192
mp 9532 9540 10193
intro 10194
intro 10195
intro 10196
gen 10197
gen 10198
gen 10199
gen 10200
mp 850 9519 10201
intro 10202
+ 656 5
= 10204 413
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 802 10209
imp 10210 89
+ 656 17
= 10212 413
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 646 10217
imp 10218 89
= 851 9644
imp 10220 89
all 10221
imp 10222 89
* 9644 1
+ 10224 122
= 10225 698
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 10223 10230
imp 10231 89
= 7 9644
imp 10233 89
all 10234
imp 10235 89
+ 10224 5
= 10237 698
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10236 10242
imp 10243 89
imp 10244 5007
imp 10232 10245
* 1491 1
+ 10247 17
= 10248 705
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 9673 10253
imp 10254 89
= 7 1491
imp 10256 89
all 10257
imp 10258 89
+ 10247 5
= 10260 705
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10259 10265
imp 10266 89
imp 10267 114
imp 10255 10268
all 10269
= 773 876
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 772 10275
imp 10276 89
= 499 876
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 497 10282
imp 10283 89
imp 10284 114
imp 10277 10285
all 10286
all 10287
spec 792 137 1752
spec 10288 398 10289
spec 10270 5 10290
spec 10246 1 10291
+ 9649 5
= 698 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10236 10298
imp 10299 89
imp 10300 10244
* 700 1
+ 10302 5
= 10303 705
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
imp 704 10308
imp 10309 89
imp 714 10310
all 10311
= 876 405
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 403 10317
imp 10318 89
= 513 876
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 403 10324
imp 10325 89
imp 10319 10326
all 10327
all 10328
spec 797 137 1752
spec 10329 122 10330
spec 10312 17 10331
spec 10301 5 10332
mp 655 10333 1752
mp 10219 10292 10334
spec 10301 1 10332
mp 810 10336 1752
mp 10211 10335 10337
intro 10338
intro 10339
gen 10340
gen 10341
gen 10342
gen 10343
gen 10344
mp 817 10203 10345
intro 10346
mp 403 1752 1752
intro 10348
intro 10349
mp 411 1752 10350
intro 10351
dne 10352
mp 403 1752 10353
mp 409 1752 1752
intro 10355
intro 10356
mp 411 1752 10357
intro 10358
dne 10359
spec 10214 1 1752
* 614 5
+ 10362 17
= 10363 1
refl 137
law 10365
subst 3469 137 405 1752 10366
= 10363 42
= 656 647
spec 66 399 1752
spec 10369 1 10370
refl 513
law 10372
subst 10368 512 404 10371 10373
subst 10364 405 137 10367 10374
mp 514 10361 10375
intro 10376
mp 10216 1752 10377
intro 10378
gen 10379
mp 408 10360 10380
intro 10381
dne 10382
mp 517 10354 10383
intro 10384
intro 10385
gen 10386
gen 10387
gen 10388
gen 10389
mp 798 10347 10390
intro 10391
imp 759 89
all 10393
+ 754 17
= 755 10395
= 4705 3884
= 137 122
imp 10397 10398
= 6603 13
= 413 5
imp 10400 10401
all 10402
spec 46 122 1752
spec 10403 17 10404
spec 10399 754 10405
+ 7275 137
= 10407 1
= 698 1
* 749 1
+ 10410 122
+ 7275 122
= 10411 10412
= 851 749
imp 10414 89
all 10415
imp 10416 89
= 748 975
imp 10418 89
all 10419
imp 10420 89
+ 1116 122
= 10422 698
+ 10410 137
= 10424 698
imp 10425 214
imp 10423 10426
imp 10421 10427
= 1469 2447
imp 10429 89
all 10430
imp 10431 89
+ 1269 137
= 10433 705
* 975 1
+ 10435 413
= 10436 705
imp 10437 214
imp 10434 10438
imp 10432 10439
all 10440
= 1780 1697
imp 10442 89
all 10443
imp 10444 89
+ 5222 413
= 10446 876
* 2447 1
+ 10448 17
= 10449 876
imp 10450 214
imp 10447 10451
imp 10445 10452
all 10453
all 10454
= 748 1849
imp 10456 89
all 10457
imp 10458 89
+ 1713 122
= 10460 909
* 1697 1
+ 10462 17
= 10463 909
imp 10464 214
imp 10461 10465
imp 10459 10466
all 10467
all 10468
all 10469
= 755 1470
= 758 1470
imp 10472 214
imp 10471 10473
imp 753 10474
all 10475
all 10476
all 10477
all 10478
spec 767 413 1752
spec 10479 137 10480
spec 10470 17 10481
spec 10455 122 10482
spec 10441 1 10483
spec 10428 5 10484
mp 10417 10485 1752
mp 759 10486 1752
mp 756 10487 1752
mp 118 5011 10488
= 1469 975
imp 10490 89
all 10491
imp 10492 89
= 10407 698
= 10411 698
imp 10495 478
imp 10494 10496
imp 10493 10497
= 1780 2447
imp 10499 89
all 10500
imp 10501 89
+ 1269 413
= 10503 705
+ 10435 137
= 10505 705
imp 10506 214
imp 10504 10507
imp 10502 10508
all 10509
= 2448 1697
imp 10511 89
all 10512
imp 10513 89
+ 5222 698
= 10515 876
imp 10516 10451
imp 10514 10517
all 10518
all 10519
spec 10470 122 10481
spec 10520 17 10521
spec 10510 5 10522
spec 10498 1 10523
mp 753 10524 1752
mp 756 10525 1752
mp 759 10526 1752
mp 214 10489 10527
subst 2800 5 1 10528 5027
subst 244 1 5 10529 5040
refl 10395
law 10531
subst 10413 5 1 10530 10532
= 1 10422
refl 758
law 10535
subst 10534 758 413 1752 10536
subst 10409 758 10395 10533 10537
subst 10408 413 10395 10538 1752
mp 10396 10406 10539
mp 7151 1752 10540
intro 10541
gen 10542
mp 10394 1752 10543
intro 10544
dne 10545
mp 37 1752 10546
intro 10547
gen 10548
mp 776 1752 10549
intro 10550
dne 10551
intro 10552
mp 784 1752 1752
intro 10554
intro 10555
mp 786 1752 10556
intro 10557
dne 10558
mp 784 10553 10559
intro 10560
mp 497 1752 1752
intro 10562
intro 10563
mp 786 1752 10564
intro 10565
dne 10566
mp 497 10561 10567
intro 10568
mp 787 10569 1752
intro 10570
mp 777 1752 1752
intro 10572
intro 10573
mp 779 1752 10574
intro 10575
dne 10576
mp 777 10571 10577
intro 10578
mp 772 1752 1752
intro 10580
intro 10581
mp 779 1752 10582
intro 10583
dne 10584
mp 772 10579 10585
intro 10586
mp 780 10587 1752
intro 10588
intro 10589
gen 10590
gen 10591
gen 10592
gen 10593
mp 793 10392 10594
intro 10595
s 10407
+ 10597 1
= 10598 10407
imp 10599 89
all 10600
imp 10601 89
spec 191 755 1752
+ 10422 1
= 10604 10407
imp 10605 89
all 10606
imp 10607 89
= 10598 10422
imp 10609 89
all 10610
imp 10611 89
+ 4305 413
s 10613
+ 10614 1
* 975 17
+ 10616 137
= 10615 10617
imp 10618 89
all 10619
imp 10620 89
+ 10617 1
= 10622 5
imp 10623 89
all 10624
imp 10625 89
= 10615 5
imp 10627 89
all 10628
imp 10629 89
imp 10626 10630
imp 10621 10631
* 2447 137
+ 10633 698
s 10634
+ 10635 1
= 10636 17
imp 10637 89
all 10638
imp 10639 89
= 10636 5
imp 10641 89
all 10642
imp 10643 89
imp 118 10644
imp 10640 10645
all 10646
s 755
spec 135 10648 1752
spec 10647 758 10649
spec 10632 755 10650
+ 7275 749
+ 10652 1
= 10653 10422
imp 10654 89
all 10655
imp 10656 89
= 10598 10652
imp 10658 89
all 10659
imp 10660 89
+ 4305 975
= 10615 10662
imp 10663 89
all 10664
imp 10665 89
+ 10662 1
= 10667 5
imp 10668 89
all 10669
imp 10670 89
imp 10671 10630
imp 10666 10672
+ 754 747
spec 10647 10674 10649
spec 10673 758 10675
+ 7275 747
+ 10677 1
= 10678 10652
imp 10679 89
all 10680
imp 10681 89
= 10598 10677
imp 10683 89
all 10684
imp 10685 89
+ 4305 749
= 10615 10687
imp 10688 89
all 10689
imp 10690 89
+ 10687 1
= 10692 5
imp 10693 89
all 10694
imp 10695 89
imp 10696 10630
imp 10691 10697
+ 754 493
spec 10647 10699 10649
spec 10698 10674 10700
= 10648 10699
= 10597 1
imp 10703 10630
spec 120 10648 1752
spec 10704 10699 10705
= 1 10677
addS 754 122
law 10708
refl 10699
law 10710
subst 10707 10699 10648 10709 10711
mp 10702 10706 10712
mp 10686 10701 10713
+ 7275 1
= 10715 7275
imp 10716 89
all 10717
imp 10718 89
+ 4305 1
= 10720 4305
imp 10721 89
all 10722
imp 10723 89
= 1469 5
imp 10725 89
all 10726
imp 10727 89
+ 4305 5
= 10692 10729
imp 10730 89
all 10731
imp 10732 89
imp 10728 10733
imp 10724 10734
+ 10633 1
= 10736 10633
imp 10737 89
all 10738
imp 10739 89
+ 10633 17
+ 10741 1
+ 10633 5
= 10742 10743
imp 10744 89
all 10745
imp 10746 89
imp 118 10747
imp 10740 10748
all 10749
+ 8646 1
= 10751 122
imp 10752 89
all 10753
imp 10754 89
+ 8646 17
+ 10756 1
= 10757 145
imp 10758 89
all 10759
imp 10760 89
imp 118 10761
imp 10755 10762
all 10763
all 10764
spec 154 754 1752
spec 10765 754 10766
spec 10750 493 10767
spec 10735 747 10768
spec 102 754 1752
mp 10719 10769 10770
mp 753 10771 1752
mp 10682 10714 10772
mp 10661 10676 10773
+ 1116 1
= 10775 10422
imp 10776 89
all 10777
imp 10778 89
= 10653 1116
imp 10780 89
all 10781
imp 10782 89
= 10667 10616
imp 10784 89
all 10785
imp 10786 89
+ 10616 1
= 10788 5
imp 10789 89
all 10790
imp 10791 89
imp 10792 10671
imp 10787 10793
+ 10633 2447
+ 10795 1
= 10796 17
imp 10797 89
all 10798
imp 10799 89
= 10796 5
imp 10801 89
all 10802
imp 10803 89
imp 118 10804
imp 10800 10805
all 10806
spec 135 10674 1752
spec 10807 757 10808
spec 10794 758 10809
* 749 178
+ 10811 1
= 10812 1116
imp 10813 89
all 10814
imp 10815 89
= 10653 10811
imp 10817 89
all 10818
imp 10819 89
* 975 493
= 10667 10821
imp 10822 89
all 10823
imp 10824 89
+ 10821 1
= 10826 5
imp 10827 89
all 10828
imp 10829 89
imp 10830 10671
imp 10825 10831
* 747 6
spec 10807 10833 10808
spec 10832 757 10834
= 10674 10833
= 10652 1
imp 10837 10671
spec 120 10674 1752
spec 10838 10833 10839
= 1 10811
mulS 747 5
law 10842
refl 10833
law 10844
subst 10841 10833 10674 10843 10845
mp 10836 10840 10846
mp 10820 10835 10847
= 10826 1269
imp 10849 89
all 10850
imp 10851 89
imp 7467 10852
imp 7637 10853
= 2448 2447
imp 10855 89
all 10856
imp 10857 89
* 2447 17
+ 10859 1
= 10860 5222
imp 10861 89
all 10862
imp 10863 89
imp 118 10864
imp 10858 10865
all 10866
= 8545 122
imp 10868 89
all 10869
imp 10870 89
* 1697 17
+ 10872 1
= 10873 158
imp 10874 89
all 10875
imp 10876 89
imp 118 10877
imp 10871 10878
all 10879
all 10880
spec 167 747 1752
spec 10881 747 10882
spec 10867 6 10883
spec 10854 1 10884
mp 7633 10885 7668
mp 196 10886 1752
mp 10816 10848 10887
mp 10783 10810 10888
= 758 758
spec 10777 17 1752
mp 10890 10891 10536
intro 10892
mp 10779 10889 10893
mp 10657 10774 10894
mp 10612 10651 10895
= 758 755
= 10422 1
imp 10898 10626
spec 120 758 1752
spec 10899 755 10900
= 1 10407
refl 755
law 10903
subst 10902 755 413 1752 10904
subst 10898 413 755 10905 1752
mp 10897 10901 10906
mp 10608 10896 10907
mp 10602 10603 10908
intro 10909
imp 214 89
spec 745 1 1752
spec 744 5 10912
mp 10911 10913 1752
mp 196 10910 10914
intro 10915
dne 10916
intro 10917
intro 10918
intro 10919
gen 10920
gen 10921
gen 10922
gen 10923
gen 10924
gen 10925
mp 768 10596 10926
intro 10927
spec 220 1 1752
spec 219 5 10929
mp 214 10930 4888
imp 5007 131
spec 120 5 1752
spec 10932 1 10933
subst 244 1 5 1752 5040
mp 114 10934 10935
mp 118 1752 10936
intro 10937
mp 266 10931 10938
intro 10939
gen 10940
gen 10941
mp 746 10928 10942
intro 10943
+ 5 404
= 10945 137
spec 9791 404 1752
* 5 614
+ 17 10948
= 10949 1
= 25 42
spec 15 5 1752
spec 10951 404 10952
subst 10950 405 137 10367 10953
mp 10946 10947 10954
intro 10955
mp 9793 1752 10956
intro 10957
gen 10958
mp 408 10360 10959
intro 10960
dne 10961
intro 10962
gen 10963
gen 10964
gen 10965
gen 10966
mp 743 10944 10967
intro 10968
= 7 137
imp 10970 89
all 10971
imp 10972 89
* 6 413
s 10974
* 10975 1
* 9644 17
s 10977
= 10976 10978
imp 10979 89
all 10980
imp 10981 89
imp 10973 10982
all 10983
imp 10984 89
all 10985
imp 214 562
imp 295 10987
all 10988
* 6 698
s 10990
* 10991 1
* 8253 17
s 10993
= 10992 10994
imp 10995 89
all 10996
imp 10997 89
imp 609 10998
all 10999
imp 11000 89
all 11001
imp 11002 89
imp 10989 11003
imp 554 11004
spec 628 17 1752
spec 11005 5 11006
mp 679 11007 1752
mp 686 11008 1752
+ 9649 122
= 5 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 10223 11015
imp 11016 89
imp 885 9290
imp 869 11018
all 11019
all 11020
imp 11021 89
imp 11017 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
s 10362
* 613 413
+ 11029 17
* 11028 11030
+ 413 11031
= 11032 648
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 646 11037
imp 11038 89
* 1491 122
s 11040
* 1490 705
+ 11042 137
* 11041 11043
+ 705 11044
= 11045 707
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 704 11050
imp 11051 89
imp 714 11052
imp 697 11053
all 11054
all 11055
imp 11056 89
imp 11039 11057
imp 11058 89
s 512
* 398 137
+ 11061 5
* 11060 11062
+ 137 11063
spec 11025 11064 1752
= 25 613
imp 11066 89
all 11067
imp 11068 89
imp 131 8476
spec 185 5 1752
spec 11070 398 11071
= 138 613
imp 11073 89
all 11074
imp 11075 89
= 25 137
imp 11077 89
all 11078
imp 11079 89
= 123 413
imp 11081 89
all 11082
imp 11083 89
imp 4725 131
imp 11084 11085
= 138 17
imp 11087 89
all 11088
imp 11089 89
imp 118 821
imp 11090 11091
all 11092
spec 135 5 1752
spec 11093 122 11094
spec 11086 398 11095
mp 11080 11096 1752
+ 2017 1
= 11098 613
imp 11099 89
all 11100
imp 11101 89
= 138 2017
imp 11103 89
all 11104
imp 11105 89
= 2026 2020
imp 11107 89
all 11108
imp 11109 89
+ 2020 1
= 11111 5
imp 11112 89
all 11113
imp 11114 89
imp 11115 4725
imp 11110 11116
= 3289 17
imp 11118 89
all 11119
imp 11120 89
imp 118 9082
imp 11121 11122
all 11123
spec 135 122 1752
spec 11124 1442 11125
spec 11117 398 11126
= 122 1442
spec 4746 1442 4747
= 1 2017
spec 56 122 1752
refl 1442
law 11132
subst 11130 1442 122 11131 11133
mp 11128 11129 11134
mp 11106 11127 11135
= 138 137
imp 11137 89
all 11138
imp 11139 89
= 291 493
imp 11141 89
all 11142
imp 11143 89
= 291 747
imp 11145 89
all 11146
imp 11147 89
= 11111 754
imp 11149 89
all 11150
imp 11151 89
imp 4725 11152
imp 11148 11153
= 291 749
imp 11155 89
all 11156
imp 11157 89
+ 7361 1
= 11159 1116
imp 11160 89
all 11161
imp 11162 89
imp 118 11163
imp 11158 11164
all 11165
= 11159 158
imp 11167 89
all 11168
imp 11169 89
imp 118 11170
imp 679 11171
all 11172
all 11173
spec 167 51 1752
spec 11174 178 11175
spec 11166 122 11176
spec 11154 122 11177
spec 453 17 1752
mp 11144 11178 11179
spec 102 122 1752
mp 11140 11180 11181
mp 11102 11136 11182
mp 11076 11097 11183
mp 11069 11072 11184
mp 646 1752 11185
* 1 11062
+ 11187 137
* 11188 399
+ 11189 5
= 11064 11190
spec 11034 11188 1752
s 656
* 11193 11030
+ 413 11194
* 1 11030
+ 11196 413
* 11197 614
+ 11198 17
= 11195 11199
s 10224
* 9643 698
+ 11202 5
* 11201 11203
+ 698 11204
* 1 11203
+ 11206 698
* 11207 9644
+ 11208 5
= 11205 11209
all 11210
s 10247
* 1490 17
+ 11213 5
* 11212 11214
+ 17 11215
* 1 11214
+ 11217 17
* 11218 1491
+ 11219 5
= 11216 11220
all 11221
all 11222
spec 641 398 1752
spec 11223 137 11224
spec 11211 5 11225
spec 11200 1 11226
mp 11191 11192 11227
intro 11228
mp 11036 11186 11229
intro 11230
mp 11039 1752 11231
= 10302 11044
imp 11233 89
all 11234
imp 11235 89
* 8808 1
= 11237 5
imp 11238 89
all 11239
imp 11240 89
+ 876 5
= 11242 8845
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 8844 11247
imp 11248 89
imp 11241 11249
imp 8852 11250
+ 11202 122
* 10978 11252
= 179 8854
imp 11254 89
all 11255
imp 11256 89
+ 8859 17
= 909 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
* 8854 1
= 11266 5
imp 11267 89
all 11268
imp 11269 89
+ 909 5
= 11271 11258
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 11257 11276
imp 11277 89
imp 11270 11278
imp 11265 11279
all 11280
= 179 9411
imp 11282 89
all 11283
imp 11284 89
+ 9416 17
= 1470 11286
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
imp 11285 11291
imp 11292 89
* 9411 1
= 11294 5
imp 11295 89
all 11296
imp 11297 89
+ 1470 5
= 11299 11286
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11285 11304
imp 11305 89
imp 11298 11306
imp 11293 11307
all 11308
all 11309
= 1536 648
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 646 11315
imp 11316 89
+ 1536 5
= 11318 648
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 646 11323
imp 11324 89
imp 660 11325
imp 11317 11326
all 11327
all 11328
all 11329
spec 674 698 1752
spec 11330 413 11331
spec 11310 5 11332
spec 11281 1 11333
spec 11251 11253 11334
mp 714 11335 1752
= 10302 11041
imp 11337 89
all 11338
imp 11339 89
* 975 705
s 11341
* 11342 137
s 11343
= 11237 11344
imp 11345 89
all 11346
imp 11347 89
* 11344 5
= 11237 11349
imp 11350 89
all 11351
imp 11352 89
imp 11348 11353
= 11266 17
imp 11355 89
all 11356
imp 11357 89
= 11266 69
imp 11359 89
all 11360
imp 11361 89
imp 11358 11362
all 11363
spec 473 10975 1752
spec 11364 10978 11365
spec 11354 11252 11366
= 7 698
imp 11368 89
all 11369
imp 11370 89
* 6 705
s 11372
* 11373 1
= 11374 11344
imp 11375 89
all 11376
imp 11377 89
imp 11371 11378
spec 11379 5 1752
mp 697 11380 1752
mp 11340 11367 11381
mp 11236 11336 11382
intro 11383
intro 11384
gen 11385
gen 11386
mp 11056 11232 11387
intro 11388
mp 11059 11065 11389
intro 11390
mp 11027 1752 11391
intro 11392
gen 11393
mp 10986 11009 11394
intro 11395
dne 11396
intro 11397
intro 11398
intro 11399
gen 11400
gen 11401
gen 11402
gen 11403
mp 738 10969 11404
intro 11405
mp 646 1752 1752
intro 11407
intro 11408
mp 654 1752 11409
intro 11410
dne 11411
mp 646 1752 11412
mp 652 1752 1752
intro 11414
intro 11415
mp 654 1752 11416
intro 11417
dne 11418
+ 698 17
= 11420 11010
imp 11421 89
all 11422
imp 11423 89
= 10224 17
imp 11425 89
all 11426
+ 705 122
+ 1496 137
= 11428 11429
imp 11430 89
all 11431
imp 11432 89
* 8 9644
+ 11434 122
= 11420 11435
spec 11431 8 1752
* 18 1491
+ 11438 137
= 3884 11439
* 5 9644
+ 11441 122
= 1 705
refl 698
law 11444
subst 11443 698 11442 1752 11445
* 17 1491
+ 11447 137
+ 11448 1
= 11449 11439
* 1491 5
= 1 11451
refl 10224
law 11453
subst 11452 10224 17 1752 11454
subst 3065 17 10224 11455 4613
+ 11448 11451
= 11457 1
* 137 413
* 1 11459
* 5 11459
+ 414 122
+ 11461 11462
+ 5 11463
+ 2096 11464
+ 11460 11465
+ 1 11466
= 1 11439
= 11439 1
+ 11461 414
+ 5 11470
+ 2096 11471
+ 11460 11472
+ 1 11473
+ 11474 122
* 413 698
* 5 11476
* 17 11476
+ 11478 7152
+ 17 11479
+ 1023 11480
+ 11477 11481
+ 5 11482
+ 11483 137
= 11484 1
+ 11473 122
+ 1 11486
+ 11482 137
+ 5 11488
= 11489 8
= 11488 1
+ 11472 122
+ 11460 11492
+ 11481 137
+ 11477 11494
+ 11477 1
= 11495 11496
= 11494 1
+ 11471 122
+ 2096 11499
+ 11480 137
+ 1023 11501
+ 1023 1
= 11502 11503
= 11501 1
+ 11470 122
+ 5 11506
+ 11479 137
+ 17 11508
= 11509 25
+ 11479 1
+ 7152 1
+ 11478 11512
= 11511 11513
* 698 705
* 122 11515
+ 11516 5
+ 11517 1
+ 11516 8
= 11518 11519
all 11520
spec 23 11461 1752
spec 11521 414 11522
spec 11514 122 11523
refl 11507
law 11525
subst 11510 11506 11463 11524 11526
+ 11480 1
+ 17 11511
= 11528 11529
+ 122 8
= 169 11531
all 11532
spec 23 5 1752
spec 11533 11470 11534
spec 11530 122 11535
subst 11505 11507 11464 11527 11536
refl 11500
law 11538
subst 11504 11499 11464 11537 11539
+ 11481 1
+ 1023 11528
= 11541 11542
* 17 705
+ 11544 5
+ 11545 1
+ 11544 8
= 11546 11547
all 11548
spec 23 2096 1752
spec 11549 11471 11550
spec 11543 122 11551
subst 11498 11500 11465 11540 11552
refl 11493
law 11554
subst 11497 11492 11465 11553 11555
+ 11482 1
+ 11477 11541
= 11557 11558
* 17 11515
+ 11560 5
+ 11561 1
+ 11560 8
= 11562 11563
all 11564
spec 23 11460 1752
spec 11565 11472 11566
spec 11559 122 11567
subst 11491 11493 11466 11556 11568
refl 11487
law 11570
subst 11490 11486 11466 11569 11571
+ 11483 1
+ 5 11557
= 11573 11574
spec 23 1 1752
spec 22 11473 11576
spec 11575 122 11577
subst 11485 11487 11467 11572 11578
= 11439 4705
= 11438 1
+ 11459 413
+ 51 11582
* 13 11583
+ 5 17
+ 11476 698
+ 51 11586
* 11585 11587
= 11588 1
+ 11460 2096
+ 1 11590
+ 11591 11471
+ 11477 1023
+ 5 11593
+ 11594 11480
= 11595 1
+ 11590 11471
+ 1 11597
+ 11593 11480
+ 5 11599
= 11600 8
+ 11593 1
+ 11477 11503
= 11602 11603
spec 11565 2096 11566
spec 11604 11471 11605
refl 11598
law 11607
subst 11601 11597 11473 11606 11608
+ 11594 1
+ 5 11602
= 11610 11611
spec 22 11590 11576
spec 11612 11471 11613
subst 11596 11598 11474 11609 11614
* 1 11583
* 5 11583
+ 11616 11617
* 5 11587
* 17 11587
+ 11619 11620
= 11621 1
+ 11591 11617
+ 11594 11620
= 11624 11610
= 11620 1
* 5 51
* 5 11582
+ 11627 11628
* 17 51
* 17 11586
+ 11630 11631
= 11632 1
+ 5 11628
+ 17 11631
= 11635 25
+ 11476 1
* 17 11637
+ 11478 70
= 11638 11639
* 122 8
+ 158 336
= 11641 11642
all 11643
spec 74 5 1752
spec 11644 11459 11645
spec 11640 413 11646
refl 11634
law 11648
subst 11636 11628 11470 11647 11649
+ 1 11631
= 11632 11651
refl 11629
law 11653
subst 11652 11627 5 6328 11654
subst 11633 11634 11471 11650 11655
* 17 291
+ 11630 70
= 11657 11658
spec 11644 51 11645
spec 11659 11582 11660
subst 11626 11629 11471 11656 11661
refl 11623
law 11663
subst 11625 11617 11471 11662 11664
+ 1 11620
= 11621 11666
= 11619 1
* 1 11582
+ 52 11669
* 5 11586
+ 11627 11671
= 11672 1
+ 1 11669
+ 5 11671
= 11675 8
* 5 11637
+ 11477 59
= 11677 11678
spec 74 1 1752
spec 73 11459 11680
spec 11679 413 11681
refl 11674
law 11683
subst 11676 11669 11590 11682 11684
+ 1 11671
= 11672 11686
spec 53 1 1752
refl 11670
law 11689
subst 11687 52 1 11688 11690
subst 11673 11674 11591 11685 11691
* 5 291
+ 11627 59
= 11693 11694
spec 73 51 11680
spec 11695 11582 11696
subst 11668 11670 11591 11692 11697
refl 11618
law 11699
subst 11667 11616 11591 11698 11700
subst 11622 11623 11592 11665 11701
* 11585 1
+ 59 70
= 11703 11704
spec 80 1 1752
spec 79 5 11706
spec 11705 11583 11707
subst 11589 11618 11592 11702 11708
subst 11589 11592 11474 11615 11709
* 13 9644
* 11585 1491
= 11712 11703
= 1491 1
+ 11582 51
+ 11586 51
= 11716 1
+ 51 413
+ 11459 11718
+ 11476 291
+ 51 11637
= 11720 11721
+ 11515 8
+ 11515 1
+ 5 11724
= 11723 11725
all 11726
spec 34 11459 1752
spec 11727 51 11728
spec 11722 413 11729
+ 11459 6644
+ 698 51
+ 11476 11732
= 11733 11637
+ 1 698
= 3289 11735
spec 15 413 1752
spec 11736 51 11737
refl 11731
law 11739
subst 11734 6644 11718 11738 11740
+ 11586 1
+ 11476 3289
= 11742 11743
+ 11515 5
+ 11745 1
= 11746 11723
all 11747
spec 23 11459 1752
spec 11748 413 11749
spec 11744 51 11750
subst 11717 11731 11719 11741 11751
subst 11717 11719 11583 11730 11752
s 11582
= 1 11716
+ 11582 0
s 11756
+ 11586 0
s 11758
= 11759 203
add0 11582
law 11761
refl 11757
law 11763
subst 11760 11756 11582 11762 11764
addS 11582 0
law 11766
subst 11717 11757 11754 11765 11767
refl 11715
law 11769
subst 11755 11715 11754 11768 11770
= 1491 203
= 1490 1
* 6630 413
* 11718 698
= 11775 1
+ 413 11459
spec 11736 11459 11737
+ 2020 11459
* 51 698
+ 11780 11476
+ 1 11476
= 11781 11782
spec 56 413 1752
refl 11779
law 11785
subst 11783 2020 413 11784 11786
* 11718 1
+ 55 2234
= 11788 11789
spec 2061 137 2062
spec 11790 413 11791
subst 11776 11779 11777 11787 11792
subst 11776 11777 11582 11778 11793
= 1490 6397
= 749 1
= 1 6644
= 6644 1
+ 137 0
s 11799
= 6239 203
add0 137
law 11802
refl 11800
law 11804
subst 11801 11799 137 11803 11805
addS 137 0
law 11807
subst 11798 11800 747 11806 11808
refl 6642
law 11810
subst 11797 6642 747 11809 11811
subst 11796 6642 6630 6647 11812
refl 9643
law 11814
subst 11795 747 6630 11813 11815
subst 11773 11774 11582 11794 11816
refl 9644
law 11818
subst 11772 9643 11582 11817 11819
subst 11714 11754 11715 11771 11820
subst 11714 11715 11583 11753 11821
refl 11711
law 11823
subst 11713 9644 11583 11822 11824
= 11438 1496
spec 10951 1 10952
refl 11434
law 11828
subst 11826 8 13 11827 11829
subst 11581 11711 11584 11825 11830
subst 11581 11584 11474 11710 11831
refl 11435
law 11833
subst 11580 11434 11474 11832 11834
subst 11469 11475 11467 11579 11835
subst 11468 11435 11467 11836 11834
+ 11464 11591
+ 7152 137
+ 11478 11839
+ 17 11840
+ 11841 11594
= 11842 1
+ 2096 11463
+ 11460 11844
+ 1 11845
+ 5 11846
+ 1023 11840
+ 11477 11848
+ 5 11849
+ 17 11850
= 11851 1
+ 5 11845
+ 1 11853
+ 17 11849
+ 5 11855
= 11856 8
= 11855 1
+ 5 11844
+ 11460 11859
+ 17 11848
+ 11477 11861
= 11862 11496
+ 17 11503
+ 1023 25
= 11864 11865
+ 5 123
= 11531 11867
all 11868
spec 34 5 1752
spec 11869 2096 11870
spec 11866 11463 11871
refl 11860
law 11873
subst 11863 11859 11465 11872 11874
+ 17 11496
+ 11477 25
= 11876 11877
spec 11869 11460 11870
spec 11878 11844 11879
subst 11858 11860 11466 11875 11880
refl 11854
law 11882
subst 11857 11853 11466 11881 11883
spec 11869 1 11870
spec 32 11845 11885
subst 11852 11854 11467 11884 11886
+ 11463 11591
+ 5 11888
+ 11840 11594
+ 17 11890
= 11891 25
= 11890 1
+ 2096 11462
+ 11460 11894
+ 1 11895
+ 11461 11896
+ 1023 11839
+ 11477 11898
+ 5 11899
+ 11478 11900
= 11901 1
+ 11461 11895
+ 1 11903
+ 11478 11899
+ 5 11905
= 11906 8
= 11905 1
+ 11461 11894
+ 11460 11909
+ 11478 11898
+ 11477 11911
= 11912 11496
+ 11478 11503
+ 11478 1
+ 1023 11915
= 11914 11916
+ 11516 1
+ 5 11918
= 11519 11919
all 11920
spec 34 11461 1752
spec 11921 2096 11922
spec 11917 11462 11923
refl 11910
law 11925
subst 11913 11909 11844 11924 11926
+ 11478 11496
+ 11477 11915
= 11928 11929
spec 11921 11460 11922
spec 11930 11894 11931
subst 11908 11910 11845 11927 11932
refl 11904
law 11934
subst 11907 11903 11845 11933 11935
+ 11478 8
+ 5 11915
= 11937 11938
spec 11921 1 11922
spec 11939 11895 11940
subst 11902 11904 11846 11936 11941
+ 11462 11591
+ 11461 11943
+ 11839 11594
+ 11478 11945
= 11946 11915
= 11945 1
+ 2096 122
+ 11460 11949
+ 1 11950
+ 414 11951
+ 1023 137
+ 11477 11953
+ 5 11954
+ 7152 11955
= 11956 1
+ 414 11950
+ 1 11958
+ 7152 11954
+ 5 11960
= 11961 8
= 11960 1
+ 414 11949
+ 11460 11964
+ 7152 11953
+ 11477 11966
= 11967 11496
+ 7152 11503
+ 1023 11512
= 11969 11970
+ 7908 8
+ 7908 1
+ 5 11973
= 11972 11974
all 11975
spec 34 414 1752
spec 11976 2096 11977
spec 11971 122 11978
refl 11965
law 11980
subst 11968 11964 11894 11979 11981
+ 7152 11496
+ 11477 11512
= 11983 11984
spec 11976 11460 11977
spec 11985 11949 11986
subst 11963 11965 11895 11982 11987
refl 11959
law 11989
subst 11962 11958 11895 11988 11990
+ 7152 8
+ 5 11512
= 11992 11993
spec 11976 1 11977
spec 11994 11950 11995
subst 11957 11959 11896 11991 11996
+ 122 11591
+ 414 11998
+ 137 11594
+ 7152 12000
= 12001 11512
= 12000 1
+ 122 11590
+ 1 12004
+ 137 11593
+ 5 12006
= 12007 8
= 12006 1
+ 122 2096
+ 11460 12010
+ 137 1023
+ 11477 12012
= 12013 11496
spec 4706 2096 4707
refl 12011
law 12016
subst 12014 12010 11949 12015 12017
+ 137 11496
+ 11477 138
= 12019 12020
+ 413 8
+ 5 2026
= 12022 12023
all 12024
spec 34 122 1752
spec 12025 11460 12026
spec 12021 2096 12027
subst 12009 12011 11950 12018 12028
refl 12005
law 12030
subst 12008 12004 11950 12029 12031
spec 12025 1 12026
spec 6637 11590 12033
subst 12003 12005 11951 12032 12034
refl 11999
law 12036
subst 12002 11998 11951 12035 12037
+ 11839 1
+ 7152 138
= 12039 12040
+ 7908 5
+ 12042 1
= 12043 11972
all 12044
spec 23 414 1752
spec 12045 122 12046
spec 12041 11591 12047
subst 11948 11999 11952 12038 12048
subst 11948 11952 11896 11997 12049
refl 11944
law 12051
subst 11947 11943 11896 12050 12052
+ 11840 1
+ 11478 12039
= 12054 12055
spec 11521 11462 11522
spec 12056 11591 12057
subst 11893 11944 11897 12053 12058
subst 11893 11897 11846 11942 12059
refl 11889
law 12061
subst 11892 11888 11846 12060 12062
+ 11841 1
+ 17 12054
= 12064 12065
spec 11533 11463 11534
spec 12066 11591 12067
subst 11843 11889 11847 12063 12068
subst 11843 11847 11467 11887 12069
+ 11464 10224
+ 11841 11451
= 12072 12064
= 11451 1
* 11583 1
* 11587 5
= 12076 1
* 11582 1
+ 55 12078
* 11586 5
+ 379 12080
= 12081 1
+ 1 12078
+ 5 12080
= 12084 8
= 12080 1
* 11459 1
+ 12087 2234
* 11476 5
+ 12089 2238
= 12090 1
+ 11460 2234
+ 11477 2238
= 12093 11496
= 2239 6397
spec 66 413 1752
spec 12095 1 12096
refl 12092
law 12098
subst 12094 2234 2096 12097 12099
= 12090 4909
= 12089 1
* 137 2096
* 413 1023
= 12104 1
* 5580 413
* 414 1
* 5 2234
= 12107 12108
spec 85 137 6528
spec 12109 413 12110
* 3278 413
* 4761 698
= 12113 6397
= 2234 2096
spec 66 137 1752
spec 12115 1 12116
refl 12112
law 12118
subst 12114 3278 5580 12117 12119
= 1 12113
* 2238 1
* 698 59
= 12122 12123
all 12124
spec 86 137 1752
spec 12125 1 12126
spec 6544 413 12127
subst 12121 12112 12103 12128 12119
subst 12105 12112 12106 12120 12129
subst 12105 12106 11460 12111 12130
* 137 2234
* 413 2238
= 12133 2234
refl 12132
law 12135
subst 12134 2234 2096 12097 12136
* 11476 1
* 413 2239
= 12138 12139
spec 12125 413 12126
spec 12140 1 12141
subst 12102 12132 12103 12137 12142
subst 12102 12103 11460 12131 12143
refl 12088
law 12145
subst 12101 12087 11460 12144 12146
subst 12091 12092 11590 12100 12147
* 11586 1
+ 12138 2239
= 12149 12150
* 11745 1
* 11515 1
+ 12153 59
= 12152 12154
all 12155
spec 80 11459 1752
spec 12156 413 12157
spec 12151 1 12158
subst 12086 12088 11590 12148 12159
refl 12083
law 12161
subst 12085 12078 11590 12160 12162
+ 1 12080
= 12081 12164
refl 12079
law 12166
subst 12165 55 1 5161 12167
subst 12082 12083 11591 12163 12168
* 11587 1
+ 55 12149
= 12170 12171
spec 2061 11582 2062
spec 12172 1 12173
subst 12077 12079 11591 12169 12174
= 11451 64
subst 12176 9644 11583 11822 11454
subst 12074 12075 11591 12175 12177
refl 12071
law 12179
subst 12073 10224 11591 12178 12180
+ 1 11451
= 11457 12182
= 11448 1
= 11448 4705
= 11447 1
= 11447 70
refl 11441
law 12188
subst 12187 9644 11583 11822 12189
subst 12186 11617 11471 11662 12190
refl 11442
law 12192
subst 12185 11441 11471 12191 12193
subst 12184 11499 11464 11537 12194
+ 11442 10224
refl 12196
law 12197
subst 12183 11442 11464 12195 12198
subst 11458 12071 11838 12181 12199
subst 11458 11838 11467 12070 12200
subst 11458 11467 11435 11837 12201
subst 11450 10224 17 11456 12202
subst 11440 11442 698 11446 12203
mp 11436 11437 12204
intro 12205
mp 11433 1752 12206
intro 12207
gen 12208
mp 11427 1752 12209
intro 12210
dne 12211
mp 11424 1752 12212
intro 12213
gen 12214
mp 651 11419 12215
intro 12216
dne 12217
mp 665 11413 12218
intro 12219
intro 12220
intro 12221
gen 12222
gen 12223
gen 12224
gen 12225
gen 12226
mp 675 11406 12227
intro 12228
+ 6235 17
* 852 12230
+ 122 12231
= 12232 1
* 5 122
* 1 12234
* 17 122
* 1 12236
* 17 1378
* 1 12238
+ 17 12236
+ 5 12240
+ 12239 12241
+ 12237 12242
+ 12235 12243
+ 64 12244
* 5 12230
+ 12246 122
* 12247 747
+ 12248 17
= 1 12249
= 12249 1
+ 12239 12240
+ 12237 12252
+ 12235 12253
+ 64 12254
+ 12255 5
* 5 17
* 5 8047
* 5 5125
* 137 137
* 122 12260
* 5 12261
+ 122 5125
+ 12262 12263
+ 12259 12264
+ 12258 12265
+ 12257 12266
+ 12267 17
= 12268 1
+ 12254 5
+ 64 12270
+ 12266 17
+ 12257 12272
+ 12257 1
= 12273 12274
= 12272 1
+ 12253 5
+ 12235 12277
+ 12265 17
+ 12258 12279
+ 12258 1
= 12280 12281
= 12279 1
+ 12252 5
+ 12237 12284
+ 12264 17
+ 12259 12286
+ 12259 1
= 12287 12288
= 12286 1
+ 12240 5
+ 12239 12291
+ 12263 17
+ 12262 12293
+ 12262 1
= 12294 12295
= 12293 1
+ 5 12236
+ 17 12298
+ 122 25
+ 17 123
= 12300 12301
spec 6638 5 6639
spec 12302 12236 12303
+ 12236 5
+ 17 12305
+ 5125 17
+ 122 12307
= 12308 123
+ 5125 1
+ 1 5125
= 12310 12311
spec 15 12236 1752
spec 12312 5 12313
refl 12306
law 12315
subst 12309 12305 12298 12314 12316
+ 12263 1
+ 122 12310
= 12318 12319
spec 6655 12236 6656
spec 12320 5 12321
subst 12297 12306 12299 12317 12322
subst 12297 12299 12241 12304 12323
refl 12292
law 12325
subst 12296 12291 12241 12324 12326
+ 12264 1
+ 12262 12318
= 12328 12329
* 413 413
* 137 12331
* 17 12332
+ 12333 5
+ 12334 1
+ 12333 8
= 12335 12336
all 12337
spec 23 12239 1752
spec 12338 12240 12339
spec 12330 5 12340
subst 12290 12292 12242 12327 12341
refl 12285
law 12343
subst 12289 12284 12242 12342 12344
+ 12265 1
+ 12259 12328
= 12346 12347
* 17 11459
+ 12349 5
+ 12350 1
+ 12349 8
= 12351 12352
all 12353
spec 23 12237 1752
spec 12354 12252 12355
spec 12348 5 12356
subst 12283 12285 12243 12345 12357
refl 12278
law 12359
subst 12282 12277 12243 12358 12360
+ 12266 1
+ 12258 12346
= 12362 12363
* 17 983
+ 12365 5
+ 12366 1
+ 12365 8
= 12367 12368
all 12369
spec 23 12235 1752
spec 12370 12253 12371
spec 12364 5 12372
subst 12276 12278 12244 12361 12373
refl 12271
law 12375
subst 12275 12270 12244 12374 12376
+ 12267 1
+ 12257 12362
= 12378 12379
+ 12305 1
+ 12236 8
= 12381 12382
all 12383
spec 23 64 1752
spec 12384 12254 12385
spec 12380 5 12386
subst 12269 12271 12245 12377 12387
= 12249 42
= 12248 1
+ 12237 17
+ 64 12391
* 12392 6597
+ 12259 122
+ 12257 12394
* 12395 6630
= 12396 1
+ 64 12235
+ 12398 12253
+ 12257 12258
+ 12400 1
+ 12257 12281
= 12401 12402
spec 12384 12235 12385
spec 12403 12253 12404
* 64 6597
* 12391 6597
+ 12406 12407
* 12257 6630
* 12394 6630
+ 12409 12410
= 12411 1
+ 12398 12407
+ 12400 12410
= 12414 12401
= 12410 1
+ 12237 12239
+ 12417 12240
+ 12259 12262
+ 12419 1
+ 12259 12295
= 12420 12421
spec 12354 12239 12355
spec 12422 12240 12423
* 12237 6597
* 17 6597
+ 12425 12426
* 12259 6630
* 122 6630
+ 12428 12429
= 12430 1
+ 12417 12426
+ 12419 12429
= 12433 12420
= 12429 1
+ 11630 12236
* 122 51
+ 12437 5125
= 12438 12311
spec 53 17 1752
refl 12436
law 12441
subst 12439 11630 17 12440 12442
* 122 291
+ 12437 336
= 12444 12445
* 137 8
+ 4831 3278
= 12447 12448
all 12449
spec 74 17 1752
spec 12450 51 12451
spec 12446 122 12452
subst 12435 12436 12240 12443 12453
refl 12432
law 12455
subst 12434 12426 12240 12454 12456
+ 1 12429
= 12430 12458
= 12428 1
* 12237 51
* 12237 122
+ 12461 12462
* 12259 51
* 12259 137
+ 12464 12465
= 12466 1
+ 12237 12462
+ 12259 12465
= 12469 12288
= 12465 1
* 12236 122
* 1 12472
* 5125 137
* 5 12474
= 12475 59
* 5125 1
* 122 3278
= 12477 12478
all 6541
spec 86 17 1752
spec 12480 122 12481
spec 12479 122 12482
refl 12473
law 12484
subst 12476 12472 12238 12483 12485
* 12259 1
* 5 12477
= 12487 12488
spec 85 12236 6528
spec 12489 122 12490
subst 12471 12473 12239 12486 12491
refl 12468
law 12493
subst 12470 12462 12239 12492 12494
+ 1 12465
= 12466 12496
spec 53 12237 1752
refl 12463
law 12499
subst 12497 12461 12237 12498 12500
subst 12467 12468 12417 12495 12501
* 12259 291
+ 12464 12487
= 12503 12504
* 12349 8
* 12349 5
* 12349 1
+ 12507 12508
= 12506 12509
all 12510
spec 74 12237 1752
spec 12511 51 12512
spec 12505 122 12513
subst 12460 12463 12417 12502 12514
refl 12427
law 12516
subst 12459 12425 12417 12515 12517
subst 12431 12432 12418 12457 12518
* 12394 1
+ 12487 336
= 12520 12521
* 12350 1
+ 12508 59
= 12523 12524
all 12525
spec 80 12237 1752
spec 12526 17 12527
spec 12522 6597 12528
subst 12416 12427 12418 12519 12529
subst 12416 12418 12253 12424 12530
refl 12413
law 12532
subst 12415 12407 12253 12531 12533
+ 1 12410
= 12411 12535
= 12409 1
* 64 51
* 64 122
+ 12538 12539
* 12257 51
* 12257 137
+ 12541 12542
= 12543 1
+ 64 12539
+ 12257 12542
= 12546 12274
* 12257 1
* 5 70
= 12548 12549
spec 85 5 6528
spec 12550 122 12551
refl 12545
law 12553
subst 12547 12539 12235 12552 12554
+ 1 12542
= 12543 12556
spec 53 64 1752
refl 12540
law 12559
subst 12557 12538 64 12558 12560
subst 12544 12545 12398 12555 12561
* 12257 291
+ 12541 12548
= 12563 12564
* 12236 8
* 12236 5
* 12236 1
+ 12567 12568
= 12566 12569
all 12570
spec 74 64 1752
spec 12571 51 12572
spec 12565 122 12573
subst 12537 12540 12398 12562 12574
refl 12408
law 12576
subst 12536 12406 12398 12575 12577
subst 12412 12413 12399 12534 12578
* 12395 1
+ 12548 12520
= 12580 12581
* 12305 1
+ 12568 59
= 12583 12584
all 12585
spec 80 64 1752
spec 12586 12391 12587
spec 12582 6597 12588
subst 12397 12408 12399 12579 12589
subst 12397 12399 12255 12405 12590
* 12392 493
* 12395 747
= 12593 12580
= 747 1
spec 4706 51 4707
= 1 6642
= 6642 1
= 11800 203
add0 122
law 12600
refl 3891
law 12602
subst 12599 3890 122 12601 12603
addS 122 0
law 12605
subst 12598 3891 493 12604 12606
refl 3666
law 12608
subst 12597 3666 493 12607 12609
subst 12595 3666 6597 12596 12610
refl 12592
law 12612
subst 12594 493 6597 12611 12613
* 1 747
= 12248 12615
= 12247 1
+ 64 12237
+ 12618 17
+ 12257 12259
+ 12620 1
+ 12257 12288
= 12621 12622
spec 12384 12237 12385
spec 12623 17 12624
= 12247 3884
= 12246 1
* 1 12298
* 5 25
+ 12257 59
= 12629 12630
spec 73 5 11680
spec 12631 12236 12632
= 12246 59
= 12230 1
= 12230 42
spec 6532 17 6533
refl 631
law 12638
subst 12636 543 12236 12637 12639
subst 12635 12305 12298 12314 12640
refl 634
law 12642
subst 12634 631 12298 12641 12643
subst 12627 12628 12618 12633 12644
refl 635
law 12646
subst 12626 634 12618 12645 12647
subst 12617 12619 12392 12625 12648
refl 636
law 12650
subst 12616 635 12392 12649 12651
subst 12390 12592 12393 12614 12652
subst 12390 12393 12255 12591 12653
refl 637
law 12655
subst 12389 636 12255 12654 12656
subst 12251 12256 12245 12388 12657
subst 12250 637 12245 12658 12656
+ 12239 12298
+ 12237 12660
+ 12235 12661
+ 64 12662
+ 17 12663
+ 17 5125
+ 12262 12665
+ 12259 12666
+ 12258 12667
+ 12257 12668
+ 122 12669
= 12670 1
+ 17 12662
+ 64 12672
+ 122 12668
+ 12257 12674
= 12675 12274
= 12674 1
+ 17 12661
+ 12235 12678
+ 122 12667
+ 12258 12680
= 12681 12281
= 12680 1
+ 17 12660
+ 12237 12684
+ 122 12666
+ 12259 12686
= 12687 12288
= 12686 1
+ 12239 12299
+ 122 12665
+ 12262 12691
= 12692 12295
refl 12690
law 12694
subst 12693 12299 12241 12304 12695
+ 122 12295
+ 12262 123
= 12697 12698
spec 6638 12239 6639
spec 12699 12298 12700
subst 12689 12690 12242 12696 12701
refl 12685
law 12703
subst 12688 12684 12242 12702 12704
+ 122 12288
+ 12259 123
= 12706 12707
spec 6638 12237 6639
spec 12708 12660 12709
subst 12683 12685 12243 12705 12710
refl 12679
law 12712
subst 12682 12678 12243 12711 12713
+ 122 12281
+ 12258 123
= 12715 12716
spec 6638 12235 6639
spec 12717 12661 12718
subst 12677 12679 12244 12714 12719
refl 12673
law 12721
subst 12676 12672 12244 12720 12722
+ 122 12274
+ 12257 123
= 12724 12725
spec 6638 64 6639
spec 12726 12662 12727
subst 12671 12673 12245 12723 12728
= 12232 123
= 12231 1
+ 1 1143
+ 51 12732
* 12733 12298
+ 5 6524
+ 51 12735
* 12736 12665
= 12737 1
+ 12235 12417
+ 64 12739
+ 12298 12740
+ 12258 12419
+ 12257 12742
+ 12665 12743
= 12744 1
+ 12239 12236
+ 12237 12746
+ 12235 12747
+ 64 12748
+ 5 12749
+ 12262 5125
+ 12259 12751
+ 12258 12752
+ 12257 12753
+ 17 12754
= 12755 1
+ 5 12748
+ 64 12757
+ 17 12753
+ 12257 12759
= 12760 12274
= 12759 1
+ 5 12747
+ 12235 12763
+ 17 12752
+ 12258 12765
= 12766 12281
= 12765 1
+ 5 12746
+ 12237 12769
+ 17 12751
+ 12259 12771
= 12772 12288
+ 17 12295
+ 12262 25
= 12774 12775
spec 11869 12239 11870
spec 12776 12236 12777
refl 12770
law 12779
subst 12773 12769 12660 12778 12780
+ 17 12288
+ 12259 25
= 12782 12783
spec 11869 12237 11870
spec 12784 12746 12785
subst 12768 12770 12661 12781 12786
refl 12764
law 12788
subst 12767 12763 12661 12787 12789
+ 17 12281
+ 12258 25
= 12791 12792
spec 11869 12235 11870
spec 12793 12747 12794
subst 12762 12764 12662 12790 12795
refl 12758
law 12797
subst 12761 12757 12662 12796 12798
+ 17 12274
+ 12257 25
= 12800 12801
spec 11869 64 11870
spec 12802 12748 12803
subst 12756 12758 12663 12799 12804
+ 12236 12740
+ 5 12806
+ 5125 12743
+ 17 12808
= 12809 25
= 12808 1
+ 12236 12739
+ 64 12812
+ 5125 12742
+ 12257 12814
= 12815 12274
= 12814 1
+ 12236 12417
+ 12235 12818
+ 5125 12419
+ 12258 12820
= 12821 12281
= 12820 1
+ 12236 12239
+ 12237 12824
+ 5125 12262
+ 12259 12826
= 12827 12288
spec 12312 12239 12313
refl 12825
law 12830
subst 12828 12824 12746 12829 12831
+ 5125 12288
+ 12259 12310
= 12833 12834
+ 11459 8
+ 11459 1
+ 5 12837
= 12836 12838
all 12839
spec 34 12236 1752
spec 12840 12237 12841
spec 12835 12239 12842
subst 12823 12825 12747 12832 12843
refl 12819
law 12845
subst 12822 12818 12747 12844 12846
+ 5125 12281
+ 12258 12310
= 12848 12849
spec 12840 12235 12841
spec 12850 12417 12851
subst 12817 12819 12748 12847 12852
refl 12813
law 12854
subst 12816 12812 12748 12853 12855
+ 5125 12274
+ 12257 12310
= 12857 12858
spec 12840 64 12841
spec 12859 12739 12860
subst 12811 12813 12749 12856 12861
refl 12807
law 12863
subst 12810 12806 12749 12862 12864
+ 12665 1
+ 17 12310
= 12866 12867
spec 11533 12236 11534
spec 12868 12740 12869
subst 12745 12807 12750 12865 12870
subst 12745 12750 12663 12805 12871
* 51 12298
* 12732 12298
+ 12873 12874
* 51 12665
* 12735 12665
+ 12876 12877
= 12878 1
+ 12298 12874
+ 12665 12877
= 12881 12866
= 12877 1
+ 12235 12239
+ 12618 12884
+ 12258 12262
+ 12620 12886
= 12887 1
+ 12237 12884
+ 64 12889
+ 12259 12886
+ 12257 12891
= 12892 12274
+ 12259 12281
+ 12258 12288
= 12894 12895
+ 12349 1
+ 5 12897
= 12352 12898
all 12899
spec 34 12237 1752
spec 12900 12235 12901
spec 12896 12239 12902
refl 12890
law 12904
subst 12893 12889 12739 12903 12905
spec 12623 12884 12624
subst 12888 12890 12740 12906 12907
* 1143 12298
+ 12628 12909
* 5 12665
* 6524 12665
+ 12911 12912
= 12913 1
+ 12618 12909
+ 12620 12912
= 12916 12621
= 12912 1
* 1143 5
* 1143 12236
+ 12919 12920
* 6524 17
* 6524 5125
+ 12922 12923
= 12924 1
+ 12235 12920
+ 12258 12923
= 12927 12281
= 12923 1
* 122 12236
* 1 12930
* 137 5125
* 5 12932
= 12933 59
= 12932 1
* 543 122
* 6235 137
= 12937 5580
refl 12936
law 12939
subst 12938 543 12236 12637 12940
= 1 12937
* 6235 1
* 137 336
= 12943 12944
spec 6545 17 6546
spec 12945 122 12946
subst 12942 12936 12930 12947 12940
subst 12935 12936 12472 12941 12948
subst 12935 12472 12238 12483 12949
refl 12931
law 12951
subst 12934 12930 12238 12950 12952
spec 6527 12236 6529
subst 12929 12931 12239 12953 12954
refl 12926
law 12956
subst 12928 12920 12239 12955 12957
+ 1 12923
= 12924 12959
= 12922 1
* 1 158
* 5 156
= 12963 59
spec 6532 5 6533
refl 12962
law 12966
subst 12964 158 12234 12965 12967
spec 6527 5 6529
subst 12961 12962 12235 12968 12969
refl 12921
law 12971
subst 12960 12919 12235 12970 12972
subst 12925 12926 12884 12958 12973
* 6524 25
+ 12922 6525
= 12975 12976
* 17 413
* 12978 8
* 12978 5
* 12978 1
+ 12980 12981
= 12979 12982
all 12983
spec 74 1143 1752
spec 12984 5 12985
spec 12977 12236 12986
subst 12918 12921 12884 12974 12987
refl 12915
law 12989
subst 12917 12909 12884 12988 12990
+ 1 12912
= 12913 12992
refl 12910
law 12994
subst 12993 12628 12618 12633 12995
subst 12914 12915 12885 12991 12996
* 12735 1
+ 59 6525
= 12998 12999
spec 79 1143 11706
spec 13000 12298 13001
subst 12883 12910 12885 12997 13002
subst 12883 12885 12740 12908 13003
refl 12880
law 13005
subst 12882 12874 12740 13004 13006
+ 1 12877
= 12878 13008
= 12876 1
* 51 12236
+ 379 13011
* 51 5125
+ 7361 13013
= 13014 1
+ 5 13011
+ 17 13013
= 13017 25
spec 56 12236 1752
refl 13016
law 13020
subst 13018 13011 12236 13019 13021
+ 1 13013
= 13014 13023
spec 56 5 1752
refl 13012
law 13026
subst 13024 379 5 13025 13027
subst 13015 13016 12298 13022 13028
* 51 25
+ 7361 55
= 13030 13031
spec 4084 5 4085
spec 13032 12236 13033
subst 13010 13012 12298 13029 13034
refl 12875
law 13036
subst 13009 12873 12298 13035 13037
subst 12879 12880 12741 13007 13038
* 12736 1
+ 55 12998
= 13040 13041
spec 2061 12732 2062
spec 13042 12298 13043
subst 12738 12875 12741 13039 13044
subst 12738 12741 12663 12872 13045
* 12733 631
* 12736 12230
= 13048 13040
refl 13047
law 13050
subst 13049 631 12298 12641 13051
* 1 12230
= 12231 13053
= 852 1
+ 12732 51
+ 12735 51
= 13057 1
+ 51 1143
+ 1 13059
+ 5 291
= 13061 2108
spec 34 1 1752
spec 33 51 13063
spec 13062 1143 13064
+ 1143 51
+ 1 13066
+ 6524 51
+ 5 13068
= 13069 8
+ 6524 1
+ 1 6524
= 13071 13072
spec 15 1143 1752
spec 13073 51 13074
refl 13067
law 13076
subst 13070 13066 13059 13075 13077
+ 12735 1
+ 5 13071
= 13079 13080
spec 22 1143 11576
spec 13081 51 13082
subst 13058 13067 13060 13078 13083
subst 13058 13060 12733 13065 13084
s 12732
= 1 13057
+ 12732 0
s 13088
+ 12735 0
s 13090
= 13091 203
add0 12732
law 13093
refl 13089
law 13095
subst 13092 13088 12732 13094 13096
addS 12732 0
law 13098
subst 13058 13089 13086 13097 13099
refl 13056
law 13101
subst 13087 13056 13086 13100 13102
= 852 203
= 754 1
* 6597 1
* 6630 5
= 13107 1
+ 55 336
+ 379 4831
= 13110 1
+ 1 336
+ 5 4831
= 13113 8
refl 13112
law 13115
subst 13114 336 1143 6534 13116
+ 1 4831
= 13110 13118
refl 13109
law 13120
subst 13119 55 1 5161 13121
subst 13111 13112 12732 13117 13122
* 6630 1
+ 55 3278
= 13124 13125
spec 2061 122 2062
spec 13126 1 13127
subst 13108 13109 12732 13123 13128
= 754 64
refl 498
law 13131
subst 13130 493 6597 12611 13132
subst 13105 13106 12732 13129 13133
refl 630
law 13135
subst 13104 498 12732 13134 13136
subst 13055 13086 13056 13103 13137
subst 13055 13056 12733 13085 13138
refl 632
law 13140
subst 13054 630 12733 13139 13141
subst 12731 13047 12734 13052 13142
subst 12731 12734 12663 13046 13143
refl 633
law 13145
subst 12730 632 12663 13144 13146
subst 12233 12664 12245 12729 13147
subst 12233 12245 637 12659 13148
gen 13149
gen 13150
gen 13151
gen 13152
mp 642 12229 13153
intro 13154
imp 609 10982
all 13156
imp 13157 89
all 13158
imp 13159 89
imp 214 13160
all 13161
spec 13161 1 1752
spec 102 1 1752
mp 102 13163 13164
intro 13165
imp 497 10982
all 13167
imp 13168 89
all 13169
imp 13170 89
imp 310 13171
imp 13161 13172
all 13173
= 7 0
imp 13175 89
all 13176
imp 13177 89
imp 13178 620
all 13179
imp 13180 89
all 13181
imp 13182 89
imp 107 13183
ind 13161
* 6 122
s 13186
* 13187 1
* 399 0
s 13189
= 13188 13190
imp 13191 89
all 13192
imp 13193 89
imp 13178 13194
all 13195
spec 13181 0 1752
spec 191 1 1752
imp 107 196
imp 397 13199
= 851 17
imp 13201 89
all 13202
imp 13203 89
imp 118 7467
imp 13204 13205
all 13206
spec 135 203 1752
spec 13207 0 13208
spec 13200 1 13209
mp 13178 13210 1752
mp 107 13211 4992
mp 190 13198 13212
intro 13213
dne 13214
intro 13215
gen 13216
mp 13196 13197 13217
intro 13218
intro 13219
mp 13184 13185 13220
spec 10183 5 10184
mp 112 13222 10186
mp 310 13223 1752
mp 214 1752 13224
= 7 747
imp 13226 89
all 13227
imp 13228 89
* 1491 17
s 13230
= 10992 13231
imp 13232 89
all 13233
imp 13234 89
imp 13229 13235
all 13236
imp 13237 89
all 13238
imp 13239 89
* 574 5
= 13241 11201
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
= 123 122
imp 13248 89
all 13249
imp 13250 89
* 700 5
= 13252 11212
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 10973 13259
imp 11140 13260
imp 9669 13261
imp 1326 13262
imp 9228 9712
imp 295 13264
all 13265
* 871 5
s 11237
= 13267 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 310 13275
imp 9793 13276
imp 13266 13277
imp 2680 13278
all 13279
= 59 876
imp 13281 89
all 13282
imp 13283 89
imp 558 13284
imp 295 13285
all 13286
* 904 5
* 8928 1
s 13289
= 13288 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 310 13297
imp 569 13298
imp 13287 13299
imp 2836 13300
all 13301
all 13302
spec 590 122 1752
spec 13303 17 13304
spec 13280 17 13305
spec 13263 5 13306
mp 554 13307 1752
mp 565 13308 1752
spec 102 17 1752
mp 13251 13309 13310
mp 926 13311 1752
= 7 749
imp 13313 89
all 13314
imp 13315 89
* 11342 17
s 13317
= 11374 13318
imp 13319 89
all 13320
imp 13321 89
imp 13316 13322
all 13323
imp 13324 89
all 13325
imp 13326 89
= 7 975
imp 13328 89
all 13329
imp 13330 89
* 9933 1
* 9964 17
s 13333
= 13332 13334
imp 13335 89
all 13336
imp 13337 89
imp 13331 13338
all 13339
imp 13340 89
all 13341
imp 13342 89
* 137 13318
+ 13344 17
* 11342 13345
s 13346
= 11374 13347
imp 13348 89
all 13349
imp 13350 89
imp 13316 13351
all 13352
* 17 11201
+ 13354 1
spec 13341 13355 1752
* 904 1
= 13357 5
imp 13358 89
all 13359
imp 13360 89
s 11451
* 11041 13362
* 122 13362
+ 13364 5
* 1491 13365
s 13366
= 1 13347
* 11342 1
s 13369
* 137 13370
+ 13371 1
* 11342 13372
s 13373
* 11344 13370
= 13374 13375
* 9964 1
s 13377
* 5 13378
+ 13379 1
* 9964 13380
s 13381
* 9964 5
s 13383
* 13384 13378
= 13382 13385
all 13386
spec 601 1491 1752
spec 13387 122 13388
spec 13376 5 13389
refl 13367
law 13391
subst 13368 13367 13363 13390 13392
imp 3267 89
* 11344 13318
= 11374 13395
imp 13396 89
all 13397
imp 13398 89
* 9964 413
s 13400
= 13357 13401
imp 13402 89
all 13403
imp 13404 89
* 13401 5
= 13357 13406
imp 13407 89
all 13408
imp 13409 89
imp 13405 13410
= 11294 17
imp 13412 89
all 13413
imp 13414 89
= 11294 69
imp 13416 89
all 13417
imp 13418 89
imp 13415 13419
all 13420
* 203 698
s 13422
spec 473 13423 1752
spec 13421 11041 13424
spec 13411 13362 13425
= 13332 13401
imp 13427 89
all 13428
imp 13429 89
imp 11371 13430
spec 13431 1 1752
spec 219 137 10929
spec 377 1 1752
spec 376 137 13434
mp 13316 13435 1752
mp 9075 13433 13436
mp 13394 13437 1752
mp 1441 13432 13438
mp 11378 13426 13439
mp 13399 1752 13440
intro 13441
* 9964 122
s 13443
* 13401 13444
= 13332 13445
imp 13446 89
all 13447
imp 13448 89
subst 244 1 137 1752 5040
* 975 876
s 13451
* 13452 1
= 13453 5
imp 13454 89
all 13455
imp 13456 89
* 13362 11041
= 1 13395
* 11344 1
* 1 11344
= 13460 13461
spec 66 11041 1752
spec 13462 13362 13463
refl 13363
law 13465
subst 13459 13363 13458 13464 13466
* 8898 1
= 13468 13318
imp 13469 89
all 13470
imp 13471 89
= 13453 13444
imp 13473 89
all 13474
imp 13475 89
* 13444 5
= 13453 13477
imp 13478 89
all 13479
imp 13480 89
imp 13476 13481
* 2447 909
s 13483
* 13484 1
= 13485 17
imp 13486 89
all 13487
imp 13488 89
= 13485 69
imp 13490 89
all 13491
imp 13492 89
imp 13489 13493
all 13494
spec 473 8869 1752
spec 13495 13362 13496
spec 13482 11041 13497
* 8869 17
= 13499 13362
spec 13470 17 1752
mp 13500 13501 1752
intro 13502
mp 13472 13498 13503
subst 13457 13458 13363 13467 13504
subst 13449 137 1 13450 13505
mp 13399 1752 13506
intro 13507
mp 13394 13442 13508
intro 13509
dne 13510
subst 13361 13363 13367 13393 13511
intro 13512
gen 13513
mp 13353 13356 13514
intro 13515
mp 13343 1752 13516
intro 13517
gen 13518
mp 13244 1752 13519
intro 13520
dne 13521
mp 13327 1752 13522
intro 13523
gen 13524
mp 13247 13312 13525
intro 13526
dne 13527
mp 13240 1752 13528
intro 13529
gen 13530
mp 13159 13225 13531
intro 13532
dne 13533
intro 13534
intro 13535
gen 13536
mp 13174 13221 13537
mp 13162 13166 13538
intro 13539
intro 13540
gen 13541
gen 13542
mp 629 13155 13543
intro 13544
s 158
* 17 13546
+ 13547 5
* 122 13548
s 13549
= 13550 1
* 5 2711
* 1 13552
+ 7878 12257
+ 13553 13554
+ 51 13555
s 543
* 13557 13546
= 1 13558
= 13558 1
+ 51 12257
+ 51 7878
* 13561 13562
+ 51 12236
+ 51 12234
* 13564 13565
= 13566 1
+ 13553 12257
+ 13562 13568
* 5 12238
+ 13570 12236
+ 13565 13571
= 13572 1
+ 7878 13568
+ 51 13574
+ 12234 13571
+ 51 13576
= 13577 291
+ 13570 1
+ 12234 13579
+ 12234 1
+ 13570 13581
= 13580 13582
+ 8047 8
+ 8047 1
+ 5 13585
= 13584 13586
all 13587
spec 34 7878 1752
spec 13588 13553 13589
spec 13583 12257 13590
refl 13575
law 13592
subst 13578 13574 13555 13591 13593
+ 13565 1
+ 51 13581
= 13595 13596
spec 2110 7878 2111
spec 13597 13568 13598
subst 13573 13575 13556 13594 13599
* 51 13562
* 12257 13562
+ 13601 13602
* 51 13565
* 12236 13565
+ 13604 13605
= 13606 1
+ 13562 13602
+ 13565 13605
= 13609 13595
= 13605 1
+ 12257 13553
+ 12236 1
+ 1 12236
= 13613 13614
spec 15 12257 1752
spec 13615 13553 13616
* 12257 7878
+ 12541 13618
* 12236 51
* 12236 12234
+ 13620 13621
= 13622 1
+ 12257 13618
+ 12236 13621
= 13625 13613
= 13621 1
* 1 2711
* 5 13628
* 5 1378
* 17 13630
= 13631 1
* 64 2711
spec 12550 2711 12551
* 59 2711
* 69 1378
* 1 1378
= 13636 13637
= 70 7878
spec 66 5 1752
spec 13639 1 13640
refl 13635
law 13642
subst 13638 59 64 13641 13643
= 1 13636
* 158 1
* 122 59
= 13646 13647
all 13648
spec 86 5 1752
spec 13649 1 13650
spec 84 2711 13651
subst 13645 13635 13629 13652 13643
subst 13632 13635 13633 13644 13653
subst 13632 13633 13553 13634 13654
* 17 7878
* 5 13656
* 122 12234
* 17 13658
= 13659 70
= 13658 1
* 7878 17
* 12234 1
* 5 336
= 13663 13664
spec 85 17 6528
spec 13665 17 13666
* 70 17
* 158 122
= 13669 1143
= 336 1143
spec 66 17 1752
spec 13671 1 13672
refl 13668
law 13674
subst 13670 70 7878 13673 13675
= 1 13669
spec 12480 1 12481
spec 13648 17 13678
subst 13677 13668 13656 13679 13675
subst 13661 13668 13662 13676 13680
subst 13661 13662 13628 13667 13681
refl 13657
law 13683
subst 13660 13656 13628 13682 13684
* 17 336
= 12568 13686
spec 13649 17 13650
spec 13687 7878 13688
subst 13627 13657 13629 13685 13689
subst 13627 13629 13553 13655 13690
refl 13624
law 13692
subst 13626 13618 13553 13691 13693
+ 1 13621
= 13622 13695
spec 53 12257 1752
refl 13619
law 13698
subst 13696 12541 12257 13697 13699
subst 13623 13624 13612 13694 13700
* 12236 291
+ 13620 12568
= 13702 13703
* 5125 8
* 5125 5
+ 13706 12477
= 13705 13707
all 13708
spec 74 12257 1752
spec 13709 51 13710
spec 13704 7878 13711
subst 13611 13619 13612 13701 13712
subst 13611 13612 13568 13617 13713
refl 13608
law 13715
subst 13610 13602 13568 13714 13716
+ 1 13605
= 13606 13718
= 13604 1
* 51 7878
+ 4063 13721
* 51 12234
+ 4063 13723
= 13724 1
+ 51 13721
+ 51 13723
= 13727 291
spec 56 7878 1752
refl 13726
law 13730
subst 13728 13721 7878 13729 13731
+ 1 13723
= 13724 13733
refl 13722
law 13735
subst 13734 4063 51 4068 13736
subst 13725 13726 13562 13732 13737
spec 4080 7878 4086
subst 13720 13722 13562 13738 13739
refl 13603
law 13741
subst 13719 13601 13562 13740 13742
subst 13607 13608 13569 13717 13743
* 13564 1
+ 55 12568
= 13745 13746
spec 2061 12257 2062
spec 13747 13562 13748
subst 13567 13603 13569 13744 13749
subst 13567 13569 13556 13600 13750
* 13561 592
* 13564 13546
= 13753 13745
= 13546 1
+ 7878 51
+ 1 12234
= 13581 13757
spec 15 7878 1752
spec 13758 51 13759
s 7878
+ 12234 51
= 1 13762
= 13762 1
+ 7878 0
s 13765
+ 12234 0
s 13767
= 13768 203
add0 7878
law 13770
refl 13766
law 13772
subst 13769 13765 7878 13771 13773
addS 7878 0
law 13775
subst 13764 13766 13761 13774 13776
refl 13756
law 13778
subst 13763 13756 13761 13777 13779
= 13546 203
refl 592
law 13782
subst 13781 70 7878 13673 13783
subst 13755 13761 13756 13780 13784
subst 13755 13756 13562 13760 13785
refl 13752
law 13787
subst 13754 592 13562 13786 13788
* 1 13546
= 13558 13790
= 13557 1
+ 12257 51
spec 13615 51 13616
s 12257
+ 12236 51
= 1 13796
= 13796 1
+ 12257 0
s 13799
+ 12236 0
s 13801
= 13802 203
add0 12257
law 13804
refl 13800
law 13806
subst 13803 13799 12257 13805 13807
addS 12257 0
law 13809
subst 13798 13800 13795 13808 13810
refl 13793
law 13812
subst 13797 13793 13795 13811 13813
= 13557 203
spec 13671 5 13672
refl 597
law 13817
subst 13815 69 12257 13816 13818
subst 13792 13795 13793 13814 13819
subst 13792 13793 13561 13794 13820
refl 598
law 13822
subst 13791 597 13561 13821 13823
subst 13560 13752 13563 13789 13824
subst 13560 13563 13556 13751 13825
subst 13559 598 13556 13826 13823
+ 13555 51
+ 12234 12236
+ 13570 13829
+ 13830 51
= 13831 1
+ 51 13554
+ 13553 13833
+ 13570 291
+ 51 13579
= 13835 13836
* 17 12261
+ 13838 8
+ 13838 1
+ 5 13840
= 13839 13841
all 13842
spec 34 13553 1752
spec 13843 51 13844
spec 13837 13554 13845
+ 13554 51
+ 13553 13847
+ 13829 51
+ 13570 13849
= 13850 13579
= 13849 1
+ 7878 13561
+ 12234 291
= 13854 13596
spec 13588 51 13589
spec 13855 12257 13856
+ 7878 13793
+ 12234 13796
= 13859 13581
refl 13858
law 13861
subst 13860 13793 13561 13794 13862
+ 13829 1
+ 12234 13613
= 13864 13865
+ 8047 5
+ 13867 1
= 13868 13584
all 13869
spec 23 7878 1752
spec 13870 12257 13871
spec 13866 51 13872
subst 13852 13858 13853 13863 13873
subst 13852 13853 13833 13857 13874
refl 13848
law 13876
subst 13851 13847 13833 13875 13877
+ 13830 1
+ 13570 13864
= 13879 13880
+ 13838 5
+ 13882 1
= 13883 13839
all 13884
spec 23 13553 1752
spec 13885 13554 13886
spec 13881 51 13887
subst 13832 13848 13834 13878 13888
subst 13832 13834 13556 13846 13889
s 13555
= 1 13831
+ 13555 0
s 13893
+ 13830 0
s 13895
= 13896 203
add0 13555
law 13898
refl 13894
law 13900
subst 13897 13893 13555 13899 13901
addS 13555 0
law 13903
subst 13832 13894 13891 13902 13904
refl 13828
law 13906
subst 13892 13828 13891 13905 13907
= 13550 203
= 13549 1
* 1 12257
+ 13911 5
+ 1 13912
* 17 13913
* 5 12236
+ 13915 17
+ 5 13916
* 122 13917
= 13918 1
* 17 13912
+ 70 13920
* 122 13916
+ 158 13922
= 13923 1
+ 7878 13920
+ 12234 13922
= 13926 13581
= 13922 1
* 17 13911
+ 13929 69
* 122 13915
+ 13931 543
= 13932 1
+ 13553 69
+ 13570 543
= 13935 13579
refl 13934
law 13937
subst 13936 69 12257 13816 13938
+ 1 543
= 13932 13940
= 13931 1
* 17 12257
* 1 13943
* 5 12930
= 13945 59
= 12930 1
* 12257 17
spec 13687 17 13688
* 69 17
= 12936 1143
refl 13950
law 13952
subst 13951 69 12257 13816 13953
= 1 12936
* 543 1
* 122 70
= 13956 13957
spec 12480 5 12481
spec 13958 17 13959
subst 13955 13950 13943 13960 13953
subst 13947 13950 13948 13954 13961
subst 13947 13948 13552 13949 13962
refl 13944
law 13964
subst 13946 13943 13552 13963 13965
* 7878 12257
spec 13665 12257 13666
* 70 12257
* 158 12236
= 13970 12237
refl 13969
law 13972
subst 13971 70 7878 13673 13973
= 1 13970
spec 13648 12257 13678
subst 13975 13969 13929 13976 13973
subst 13942 13969 13967 13974 13977
subst 13942 13967 13944 13968 13978
subst 13942 13944 13553 13966 13979
refl 13930
law 13981
subst 13941 13929 13553 13980 13982
subst 13933 13934 13568 13939 13983
+ 13915 1
* 122 13985
+ 13931 336
= 13986 13987
spec 12450 13911 12451
spec 13988 5 13989
subst 13928 13930 13568 13984 13990
refl 13925
law 13992
subst 13927 13920 13568 13991 13993
+ 1 13922
= 13923 13995
refl 13921
law 13997
subst 13996 70 7878 13673 13998
subst 13924 13925 13574 13994 13999
spec 12450 1 12451
spec 11643 13912 14001
subst 13919 13921 13574 14000 14002
subst 13919 13574 13555 13591 14003
= 13549 336
= 13548 1
+ 13912 1
+ 13916 5
= 14008 1
+ 13911 13
+ 13915 8
+ 5 13985
= 14011 14012
* 17 5125
+ 14014 8
+ 14014 1
+ 5 14016
= 14015 14017
all 14018
spec 34 13911 1752
spec 14019 1 14020
spec 14013 5 14021
+ 13911 8
+ 13915 18
= 14024 13985
refl 14023
law 14026
subst 14025 8 13 11827 14027
+ 13916 1
+ 13915 25
= 14029 14030
+ 14014 5
+ 14032 1
= 14033 14015
all 14034
spec 23 13911 1752
spec 14035 5 14036
spec 14031 1 14037
subst 14009 14023 14010 14028 14038
subst 14009 14010 13913 14022 14039
= 13548 13
= 13547 1
* 5 13562
* 17 13565
= 14044 1
+ 5 13911
spec 10951 13911 10952
* 5 7878
+ 11627 14048
* 17 12234
+ 11630 14050
= 14051 1
+ 5 14048
+ 17 14050
= 14054 25
= 14050 1
* 64 17
spec 12550 17 12551
* 59 17
* 69 122
= 14060 1143
refl 14059
law 14062
subst 14061 59 64 13641 14063
= 1 14060
spec 84 17 13651
subst 14065 14059 14048 14066 14063
subst 14056 14059 14057 14064 14067
subst 14056 14057 13911 14058 14068
refl 14053
law 14070
subst 14055 14048 13911 14069 14071
+ 1 14050
= 14051 14073
refl 14049
law 14075
subst 14074 11627 5 6328 14076
subst 14052 14053 14046 14072 14077
spec 11659 7878 11660
subst 14045 14049 14046 14078 14079
subst 14045 14046 13912 14047 14080
= 13547 70
refl 593
law 14083
subst 14082 592 13562 13786 14084
subst 14042 14043 13912 14081 14085
refl 594
law 14087
subst 14041 593 13912 14086 14088
subst 14006 14007 13913 14040 14089
refl 595
law 14091
subst 14005 594 13913 14090 14092
subst 13910 13914 13555 14004 14093
refl 596
law 14095
subst 13909 595 13555 14094 14096
subst 13551 13891 13828 13908 14097
subst 13551 13828 13556 13890 14098
subst 13551 13556 598 13827 14099
gen 14100
gen 14101
gen 14102
mp 602 13545 14103
intro 14104
* 8253 5
* 8869 1
s 14107
= 14106 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
= 58 413
imp 14116 89
all 14117
spec 9668 203 1752
spec 453 1 1752
mp 453 14119 14120
= 123 137
imp 14122 89
all 14123
imp 14124 89
imp 821 196
imp 9523 14126
spec 13207 17 13208
spec 14127 122 14128
+ 203 5
= 14130 17
spec 607 5 1752
+ 6 17
= 14133 1
+ 51 13
+ 178 5
= 1 14136
= 14136 1
+ 3881 5
= 14139 1
+ 51 18
= 14141 291
refl 2108
law 14143
subst 14142 8 13 11827 14144
+ 3881 1
+ 51 25
= 14146 14147
spec 2110 5 2111
spec 14148 1 14149
subst 14140 2108 14135 14145 14150
= 14136 13
= 178 1
+ 5 51
spec 10951 51 10952
= 1 3707
= 3707 1
+ 5 0
s 14158
= 3889 203
add0 5
law 14161
refl 14159
law 14163
subst 14160 14158 5 14162 14164
addS 5 0
law 14166
subst 14157 14159 6 14165 14167
refl 14154
law 14169
subst 14156 14154 6 14168 14170
subst 14153 14154 2057 14155 14171
refl 7
law 14173
subst 14152 6 2057 14172 14174
subst 14138 2107 14135 14151 14175
subst 14137 7 14135 14176 14174
+ 291 5
spec 2110 1 2111
spec 2109 5 14179
= 14133 42
= 6 1
spec 15 1 1752
spec 14 51 14183
= 1 14154
= 14154 1
s 3650
= 14159 203
add0 1
law 14189
refl 14187
law 14191
subst 14188 3650 1 14190 14192
addS 1 0
law 14194
subst 14186 14187 203 14193 14195
refl 3853
law 14197
subst 14185 3853 203 14196 14198
subst 14182 3853 291 14184 14199
refl 14130
law 14201
subst 14181 203 291 14200 14202
subst 14134 14178 14135 14180 14203
subst 14134 14135 7 14177 14204
subst 14134 7 17 1752 14205
mp 14131 14132 14206
intro 14207
mp 609 14129 14208
mp 14125 14209 1752
mp 10973 14121 14210
* 9815 5
s 13468
= 14212 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
* 8253 1
* 8252 8252
* 8252 14222
s 14223
= 14221 14224
imp 14225 89
all 14226
= 291 8252
imp 14228 89
all 14229
imp 14230 89
spec 541 570 1752
= 291 754
imp 14233 89
all 14234
imp 14235 89
imp 295 14236
imp 11148 14237
spec 465 178 1752
spec 14238 413 14239
mp 11144 14240 11179
mp 2680 14241 1752
mp 14231 14232 14242
* 1476 5
s 13453
= 14244 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
* 747 17
* 747 9814
* 14253 14254
+ 14255 5
* 9815 14256
= 14257 14213
imp 14258 89
all 14259
imp 14260 89
* 493 8252
* 5869 14262
+ 14263 1
spec 14250 14264 1752
* 8253 14264
* 8869 14263
s 14267
= 14266 14268
spec 14259 14263 1752
= 14257 1
* 8253 14263
+ 14272 14221
* 9815 14255
+ 14274 14212
= 14275 1
+ 14272 14224
* 9814 9814
* 9814 14278
s 14279
+ 14274 14280
= 14281 1
* 699 14263
s 14283
+ 14272 14284
* 8807 14255
s 14286
+ 14274 14287
= 14288 1
+ 8253 699
* 14290 14263
s 14291
+ 9815 8807
* 14293 14255
s 14294
* 1 14255
s 14296
= 14295 14297
= 1 8898
= 8898 1
+ 493 178
* 14301 698
s 14302
+ 747 493
* 14304 705
s 14305
= 14306 1
+ 8252 699
s 14308
= 1 14293
+ 9815 1
+ 9814 1
s 14312
= 14311 14313
spec 11 8252 1752
spec 14314 699 14315
refl 14290
law 14317
subst 14310 14290 14309 14316 14318
= 14306 203
* 14304 1
+ 757 498
= 14321 14322
+ 749 5
* 14324 1
+ 10410 59
= 14325 14326
all 14327
spec 80 493 1752
spec 14328 178 14329
spec 14323 698 14330
refl 14303
law 14332
subst 14320 14302 14308 14331 14333
subst 14307 14309 14290 14319 14334
s 6420
= 8898 14336
+ 493 17
s 14338
= 1 14304
addS 493 17
law 14341
refl 14301
law 14343
subst 14340 14301 14339 14342 14344
= 749 203
+ 747 122
= 1 14347
refl 14338
law 14349
subst 14348 14338 137 1752 14350
refl 747
law 14352
subst 14346 137 14338 14351 14353
subst 11796 14339 14301 14345 14354
refl 8869
law 14356
subst 14337 747 14301 14355 14357
subst 14300 14303 14290 14335 14358
subst 14299 8869 14290 14359 14357
refl 14292
law 14361
subst 14298 14290 8869 14360 14362
+ 14272 14283
s 14364
+ 14274 14286
s 14366
= 14367 203
= 1 14294
* 14293 1
* 9815 1
* 8807 1
+ 14371 14372
= 14370 14373
+ 1476 5
* 14375 1
* 1476 1
+ 14377 59
= 14376 14378
all 14379
spec 80 8253 1752
spec 14380 699 14381
spec 14374 14263 14382
refl 14291
law 14384
subst 14369 14291 14364 14383 14385
refl 14365
law 14387
subst 14368 14364 14291 14386 14388
addS 14272 14283
law 14390
subst 14289 14365 14292 14389 14391
subst 14289 14292 14268 14363 14392
+ 14274 203
= 14281 14394
= 1 14286
= 14286 1
* 178 5869
* 698 14262
* 14398 14399
* 705 14254
* 1 14401
= 14402 14279
* 493 14253
= 1 14404
= 14404 1
* 178 5
* 493 14407
* 493 17
* 747 14409
= 14410 757
refl 14408
law 14412
subst 14411 14407 698 1752 14413
+ 13915 12234
+ 12257 14415
+ 5 14416
= 1 14410
= 14410 1
+ 5 12257
* 6597 14420
* 6630 12240
= 14422 1
+ 14420 14415
+ 12240 1
+ 17 13613
= 14425 14426
spec 11533 12257 11534
spec 14427 14415 14428
* 51 14420
* 122 14420
+ 14430 14431
* 51 12240
* 137 12240
+ 14433 14434
= 14435 1
+ 14420 14431
+ 12240 14434
= 14438 14425
= 14434 1
+ 12234 13915
+ 1 8047
= 13585 14442
spec 15 12234 1752
spec 14443 13915 14444
* 122 12257
+ 158 14446
* 137 12236
+ 156 14448
= 14449 1
+ 12234 14446
+ 8047 14448
= 14452 13585
= 14448 1
* 5 543
* 17 6235
= 14456 70
refl 14455
law 14458
subst 14457 543 12236 12637 14459
* 12234 17
* 8047 1
* 17 3278
= 14462 14463
spec 13649 122 13650
spec 14464 17 14465
* 158 17
* 156 122
= 14468 1143
refl 14467
law 14470
subst 14469 158 12234 12965 14471
= 1 14468
* 156 1
* 137 70
= 14474 14475
spec 6545 5 6546
spec 14476 17 14477
subst 14473 14467 14446 14478 14471
subst 14454 14467 14461 14472 14479
subst 14454 14461 14455 14466 14480
subst 14454 14455 13915 14460 14481
refl 14451
law 14483
subst 14453 14446 13915 14482 14484
+ 1 14448
= 14449 14486
refl 14447
law 14488
subst 14487 158 12234 12965 14489
subst 14450 14451 14441 14485 14490
* 137 25
+ 156 3278
= 14492 14493
* 413 8
+ 4761 2234
= 14495 14496
all 14497
spec 74 122 1752
spec 14498 5 14499
spec 14494 12257 14500
subst 14440 14447 14441 14491 14501
subst 14440 14441 14415 14445 14502
refl 14437
law 14504
subst 14439 14431 14415 14503 14505
+ 1 14434
= 14435 14507
= 14433 1
* 51 12257
+ 379 14510
+ 7361 13011
= 14512 1
+ 5 14510
+ 17 13011
= 14515 25
spec 56 12257 1752
refl 14514
law 14518
subst 14516 14510 12257 14517 14519
+ 1 13011
= 14512 14521
refl 14511
law 14523
subst 14522 379 5 13025 14524
subst 14513 14514 14420 14520 14525
spec 13032 12257 13033
subst 14509 14511 14420 14526 14527
refl 14432
law 14529
subst 14508 14430 14420 14528 14530
subst 14436 14437 14424 14506 14531
spec 13126 14420 13127
subst 14423 14432 14424 14532 14533
subst 14423 14424 14417 14429 14534
* 6597 14407
* 6630 14409
= 14537 13124
= 14409 1
* 3881 5
* 6597 17
= 14541 1
+ 379 69
+ 7361 543
= 14544 1
+ 5 69
+ 17 543
= 14547 25
refl 14546
law 14549
subst 14548 69 12257 13816 14550
= 14544 13940
refl 14543
law 14553
subst 14552 379 5 13025 14554
subst 14545 14546 14420 14551 14555
= 13106 13109
spec 2061 17 2062
spec 14557 5 14558
subst 14542 14543 14420 14556 14559
= 14409 7878
refl 14407
law 14562
subst 14561 178 3881 3902 14563
subst 14539 14540 14420 14560 14564
refl 14536
law 14566
subst 14538 14407 14420 14565 14567
* 1 14409
= 14410 14569
subst 14570 493 6597 12611 14413
subst 14419 14536 14421 14568 14571
subst 14419 14421 14417 14535 14572
subst 14418 14408 14417 14573 14413
+ 5 12234
* 3881 14575
+ 17 8047
* 6597 14577
= 14578 1
+ 12257 13915
+ 14575 14580
+ 12236 14014
+ 14577 14582
= 14583 1
+ 12234 14580
+ 5 14585
+ 8047 14582
+ 17 14587
= 14588 25
= 14587 1
+ 12257 14441
+ 8047 14014
+ 12236 14592
= 14593 13613
refl 14591
law 14595
subst 14594 14441 14415 14445 14596
+ 8047 13613
+ 12236 13585
= 14598 14599
+ 983 8
+ 983 1
+ 5 14602
= 14601 14603
all 14604
spec 34 12234 1752
spec 14605 12257 14606
spec 14600 13915 14607
subst 14590 14591 14416 14597 14608
refl 14586
law 14610
subst 14589 14585 14416 14609 14611
+ 14577 1
+ 17 13585
= 14613 14614
spec 11533 12234 11534
spec 14615 14580 14616
subst 14584 14586 14417 14612 14617
* 51 14575
* 17 14575
+ 14619 14620
* 51 14577
* 122 14577
+ 14622 14623
= 14624 1
+ 14575 14620
+ 14577 14623
= 14627 14613
= 14623 1
+ 69 14050
* 122 8047
+ 543 14631
= 14632 1
+ 12257 14050
+ 12236 14631
= 14635 13613
= 14631 1
* 12257 122
spec 13687 122 13688
* 543 137
= 14640 5580
refl 14060
law 14642
subst 14641 69 12257 13816 14643
= 1 14640
spec 13958 122 13959
subst 14645 14060 14050 14646 14643
subst 14637 14060 14638 14644 14647
subst 14637 14638 13915 14639 14648
refl 14634
law 14650
subst 14636 14050 13915 14649 14651
+ 1 14631
= 14632 14653
refl 14630
law 14655
subst 14654 69 12257 13816 14656
subst 14633 14634 14580 14652 14657
* 122 25
+ 543 336
= 14659 14660
spec 12450 5 12451
spec 14661 12234 14662
subst 14629 14630 14580 14658 14663
refl 14626
law 14665
subst 14628 14620 14580 14664 14666
+ 1 14623
= 14624 14668
= 14622 1
+ 379 13723
* 51 8047
+ 7361 14672
= 14673 1
+ 5 13723
+ 17 14672
= 14676 25
spec 56 12234 1752
refl 14675
law 14679
subst 14677 13723 12234 14678 14680
+ 1 14672
= 14673 14682
refl 14671
law 14684
subst 14683 379 5 13025 14685
subst 14674 14675 14575 14681 14686
spec 13032 12234 13033
subst 14670 14671 14575 14687 14688
refl 14621
law 14690
subst 14669 14619 14575 14689 14691
subst 14625 14626 14581 14667 14692
spec 14557 14575 14558
subst 14579 14621 14581 14693 14694
subst 14579 14581 14417 14618 14695
* 3881 5869
* 6597 14253
= 14698 13106
= 14253 1
* 6597 5
* 6630 17
= 14702 1
+ 379 158
+ 7361 156
= 14705 1
+ 5 158
+ 17 156
= 14708 25
refl 14707
law 14710
subst 14709 158 12234 12965 14711
+ 1 156
= 14705 14713
refl 14704
law 14715
subst 14714 379 5 13025 14716
subst 14706 14707 14575 14712 14717
spec 13126 5 13127
subst 14703 14704 14575 14718 14719
= 14253 7878
refl 5869
law 14722
subst 14721 493 6597 12611 14723
subst 14700 14701 14575 14720 14724
refl 14697
law 14726
subst 14699 5869 14575 14725 14727
* 1 14253
= 14404 14729
refl 14398
law 14731
subst 14730 178 3881 3902 14732
subst 14406 14697 14576 14728 14733
subst 14406 14576 14417 14696 14734
subst 14406 14417 14408 14574 14735
subst 14406 14408 8252 14414 14736
subst 14405 14398 8252 14737 14732
* 9814 1
= 14739 14279
= 1 14401
= 14401 1
* 698 493
* 14743 8252
* 705 747
* 14745 9814
* 1 9814
= 14746 14747
= 2841 6420
spec 66 698 1752
spec 14749 493 14750
refl 14744
law 14752
subst 14748 14743 8252 14751 14753
= 1 14746
* 14745 1
* 705 757
= 14756 14757
* 876 5
* 14759 1
* 876 59
= 14760 14761
all 14762
spec 86 698 1752
spec 14763 493 14764
spec 14758 8252 14765
subst 14755 14744 14399 14766 14753
subst 14742 14744 14222 14754 14767
refl 14399
law 14769
subst 14741 14399 14222 14768 14770
refl 14223
law 14772
subst 14740 14222 14399 14771 14773
subst 14403 8252 14398 14738 14774
* 14253 1
* 8807 14776
* 14404 2841
= 14777 14778
* 8853 59
* 754 3106
= 14780 14781
all 14782
* 7275 59
* 1116 70
= 14784 14785
all 14786
all 14787
spec 549 178 1752
spec 14788 698 14789
spec 14783 5869 14790
spec 14779 14262 14791
subst 14397 14400 14223 14775 14792
refl 14283
law 14794
subst 14396 14283 14223 14793 14795
refl 14277
law 14797
subst 14395 14223 14283 14796 14798
subst 14282 14285 14268 14393 14799
+ 14274 1
= 14275 14801
refl 14273
law 14803
subst 14802 14221 14224 1752 14804
subst 14276 14277 14268 14800 14805
+ 14255 1
* 9815 14807
+ 14274 14371
= 14808 14809
* 1476 8
+ 14244 14377
= 14811 14812
all 14813
spec 74 8253 1752
spec 14814 14263 14815
spec 14810 1 14816
subst 14271 14273 14268 14806 14817
mp 14269 14270 14818
intro 14819
mp 14261 14265 14820
intro 14821
mp 14252 1752 14822
intro 14823
gen 14824
mp 14227 14243 14825
intro 14826
dne 14827
mp 14220 1752 14828
intro 14829
gen 14830
mp 14118 14211 14831
intro 14832
dne 14833
mp 14115 1752 14834
intro 14835
gen 14836
mp 309 1752 14837
intro 14838
dne 14839
intro 14840
intro 14841
intro 14842
intro 14843
gen 14844
gen 14845
gen 14846
gen 14847
mp 591 14105 14848
intro 14849
* 6235 69
= 14851 1
* 122 83
* 122 69
* 137 14854
= 14855 1
* 122 12549
* 156 158
= 1 14858
spec 14476 70 14477
refl 545
law 14861
subst 14859 545 14857 14860 14862
= 14855 3278
= 14854 1
* 17 158
= 1 14866
= 14866 1
= 14866 70
refl 12549
law 14870
subst 14869 70 7878 13673 14871
subst 14868 14048 13911 14069 14872
subst 14867 12549 13911 14873 14871
* 17 64
= 14446 1
* 1 69
= 14455 59
refl 14877
law 14879
subst 14878 69 12257 13816 14880
* 7878 5
spec 13665 5 13666
* 70 5
= 14467 7878
refl 14884
law 14886
subst 14885 70 7878 13673 14887
= 1 14467
spec 13648 5 13678
subst 14889 14884 14875 14890 14887
subst 14876 14884 14882 14888 14891
subst 14876 14882 14877 14883 14892
subst 14876 14877 13911 14881 14893
= 14854 336
refl 83
law 14896
subst 14895 59 64 13641 14897
subst 14865 14875 13911 14894 14898
subst 14865 13911 12549 14874 14899
refl 14853
law 14901
subst 14864 83 12549 14900 14902
subst 14856 14857 545 14863 14903
spec 12945 59 12946
subst 14852 14853 545 14904 14905
gen 14906
gen 14907
gen 14908
gen 14909
mp 550 14850 14910
intro 14911
spec 532 1 1752
mp 295 14913 1752
* 178 1
* 17 2711
s 14916
= 14915 14917
imp 14918 89
all 14919
imp 14920 89
s 59
* 6 14922
= 14923 536
spec 14919 14922 1752
s 64
* 203 14926
* 1 1
* 1 14928
s 14929
= 14927 14930
subst 2800 5 203 1752 5027
* 6 5
s 14933
* 8489 14934
= 14935 1
+ 14928 14929
+ 14928 14937
+ 14928 14938
+ 1 14939
+ 1 14940
+ 1 14941
+ 51 14942
+ 51 14943
* 203 203
* 203 14945
s 14946
* 6 6
* 6 14948
s 14949
= 1 14950
= 14950 1
+ 14943 51
+ 534 535
+ 534 14954
+ 534 14955
+ 5 14956
+ 5 14957
+ 5 14958
+ 51 14959
+ 14960 51
= 14961 1
+ 14942 51
+ 51 14963
+ 14959 51
+ 51 14965
= 14966 291
= 14965 1
+ 51 14941
+ 1 14969
spec 13062 14941 13064
+ 14941 51
+ 1 14972
+ 14958 51
+ 5 14974
= 14975 8
= 14974 1
+ 51 14940
+ 1 14978
spec 13062 14940 13064
+ 14940 51
+ 1 14981
+ 14957 51
+ 5 14983
= 14984 8
= 14983 1
+ 51 14939
+ 1 14987
spec 13062 14939 13064
+ 14939 51
+ 1 14990
+ 14956 51
+ 5 14992
= 14993 8
= 14992 1
+ 51 14938
+ 14928 14996
+ 534 291
+ 534 1
+ 51 14999
= 14998 15000
+ 2711 8
+ 2711 1
+ 5 15003
= 15002 15004
all 15005
spec 34 14928 1752
spec 15006 51 15007
spec 15001 14938 15008
+ 14938 51
+ 14928 15010
+ 14955 51
+ 534 15012
= 15013 14999
= 15012 1
+ 51 14937
+ 14928 15016
spec 15001 14937 15008
+ 14937 51
+ 14928 15019
+ 14954 51
+ 534 15021
= 15022 14999
= 15021 1
+ 51 14929
+ 14928 15025
spec 15001 14929 15008
+ 14929 51
+ 14928 15028
+ 535 51
+ 534 15030
= 15031 14999
+ 535 1
+ 1 535
= 15033 15034
spec 15 14929 1752
spec 15035 51 15036
refl 15029
law 15038
subst 15032 15028 15025 15037 15039
+ 14954 1
+ 534 15033
= 15041 15042
+ 2711 5
+ 15044 1
= 15045 15002
all 15046
spec 23 14928 1752
spec 15047 14929 15048
spec 15043 51 15049
subst 15024 15029 15026 15040 15050
subst 15024 15026 15016 15027 15051
refl 15020
law 15053
subst 15023 15019 15016 15052 15054
+ 14955 1
+ 534 15041
= 15056 15057
spec 15047 14937 15048
spec 15058 51 15059
subst 15015 15020 15017 15055 15060
subst 15015 15017 14996 15018 15061
refl 15011
law 15063
subst 15014 15010 14996 15062 15064
+ 14956 1
+ 534 15056
= 15066 15067
spec 15047 14938 15048
spec 15068 51 15069
subst 14995 15011 14997 15065 15070
subst 14995 14997 14987 15009 15071
refl 14991
law 15073
subst 14994 14990 14987 15072 15074
+ 14957 1
+ 5 15066
= 15076 15077
spec 22 14939 11576
spec 15078 51 15079
subst 14986 14991 14988 15075 15080
subst 14986 14988 14978 14989 15081
refl 14982
law 15083
subst 14985 14981 14978 15082 15084
+ 14958 1
+ 5 15076
= 15086 15087
spec 22 14940 11576
spec 15088 51 15089
subst 14977 14982 14979 15085 15090
subst 14977 14979 14969 14980 15091
refl 14973
law 15093
subst 14976 14972 14969 15092 15094
+ 14959 1
+ 5 15086
= 15096 15097
spec 22 14941 11576
spec 15098 51 15099
subst 14968 14973 14970 15095 15100
subst 14968 14970 14943 14971 15101
refl 14964
law 15103
subst 14967 14963 14943 15102 15104
+ 14960 1
+ 51 15096
= 15106 15107
spec 2110 14942 2111
spec 15108 51 15109
subst 14962 14964 14944 15105 15110
s 14943
= 1 14961
+ 14943 0
s 15114
+ 14960 0
s 15116
= 15117 203
add0 14943
law 15119
refl 15115
law 15121
subst 15118 15114 14943 15120 15122
addS 14943 0
law 15124
subst 14962 15115 15112 15123 15125
refl 14953
law 15127
subst 15113 14953 15112 15126 15128
= 14950 203
= 14949 1
+ 1 14928
+ 1 15132
+ 51 15133
* 291 15134
+ 5 534
+ 5 15136
+ 51 15137
* 2057 15138
= 15139 1
+ 1 14938
+ 15134 15141
+ 5 14955
+ 15138 15143
= 15144 1
+ 15133 15141
+ 51 15146
+ 15137 15143
+ 51 15148
= 15149 291
= 15148 1
+ 15132 15141
+ 1 15152
+ 15136 15143
+ 5 15154
= 15155 8
= 15154 1
+ 14928 15141
+ 1 15158
+ 534 15143
+ 5 15160
= 15161 8
+ 534 8
+ 5 14999
= 15163 15164
spec 15006 1 15007
spec 15165 14938 15166
refl 15159
law 15168
subst 15162 15158 14940 15167 15169
+ 15136 1
= 15171 15164
spec 22 14928 11576
spec 15172 15141 15173
subst 15157 15159 14941 15170 15174
refl 15153
law 15176
subst 15156 15152 14941 15175 15177
+ 15137 1
+ 5 15171
= 15179 15180
spec 22 15132 11576
spec 15181 15141 15182
subst 15151 15153 14942 15178 15183
refl 15147
law 15185
subst 15150 15146 14942 15184 15186
+ 15138 1
+ 51 15179
= 15188 15189
spec 2110 15133 2111
spec 15190 15141 15191
subst 15145 15147 14943 15187 15192
* 51 15134
* 1 15134
+ 15194 15195
* 51 15138
* 5 15138
+ 15197 15198
= 15199 1
+ 15134 15195
+ 15138 15198
= 15202 15188
= 15198 1
* 1 15133
+ 52 15205
* 5 15137
+ 11627 15207
= 15208 1
+ 1 15205
+ 5 15207
= 15211 8
= 15207 1
* 1 15132
+ 14928 15214
* 5 15136
+ 534 15216
= 15217 14999
* 5 8
+ 534 59
= 15219 15220
spec 73 1 11680
spec 15221 14928 15222
refl 15215
law 15224
subst 15218 15214 14937 15223 15225
spec 15221 15132 15222
subst 15213 15215 14938 15226 15227
refl 15210
law 15229
subst 15212 15205 14938 15228 15230
+ 1 15207
= 15208 15232
refl 15206
law 15234
subst 15233 52 1 11688 15235
subst 15209 15210 15141 15231 15236
spec 11695 15133 11696
subst 15204 15206 15141 15237 15238
refl 15201
law 15240
subst 15203 15195 15141 15239 15241
+ 1 15198
= 15199 15243
= 15197 1
* 51 15133
+ 4063 15246
* 51 15137
+ 4063 15248
= 15249 1
+ 51 15246
+ 51 15248
= 15252 291
= 15248 1
* 51 15132
+ 55 15255
* 51 15136
+ 379 15257
= 15258 1
+ 1 15255
+ 5 15257
= 15261 8
= 15257 1
* 51 14928
+ 55 15264
* 51 534
+ 379 15266
= 15267 1
+ 1 15264
+ 5 15266
= 15270 8
spec 56 14928 1752
refl 15269
law 15273
subst 15271 15264 14928 15272 15274
+ 1 15266
= 15267 15276
refl 15265
law 15278
subst 15277 55 1 5161 15279
subst 15268 15269 15132 15275 15280
spec 4084 1 4085
spec 4083 14928 15282
subst 15263 15265 15132 15281 15283
refl 15260
law 15285
subst 15262 15255 15132 15284 15286
+ 1 15257
= 15258 15288
refl 15256
law 15290
subst 15289 55 1 5161 15291
subst 15259 15260 15133 15287 15292
spec 4083 15132 15282
subst 15254 15256 15133 15293 15294
refl 15251
law 15296
subst 15253 15246 15133 15295 15297
+ 1 15248
= 15249 15299
refl 15247
law 15301
subst 15300 4063 51 4068 15302
subst 15250 15251 15134 15298 15303
spec 4080 15133 4086
subst 15245 15247 15134 15304 15305
refl 15196
law 15307
subst 15244 15194 15134 15306 15308
subst 15200 15201 15142 15242 15309
spec 2061 1 2062
spec 2060 15134 15311
subst 15140 15196 15142 15310 15312
subst 15140 15142 14943 15193 15313
* 291 14945
* 2057 14948
= 15316 2058
= 14948 1
* 291 291
* 2057 2057
= 15320 1
+ 291 15132
spec 2109 15132 14179
* 1 291
+ 4078 15324
* 51 2057
* 5 2057
+ 15326 15327
= 15328 1
+ 291 15324
+ 2057 15327
= 15331 2107
= 15327 1
+ 52 14928
+ 11627 534
+ 1 534
= 15335 15336
refl 15334
law 15338
subst 15337 52 1 11688 15339
spec 11695 1 11696
subst 15333 15334 15132 15340 15341
refl 15330
law 15343
subst 15332 15324 15132 15342 15344
+ 1 15327
= 15328 15346
= 15326 1
+ 4063 379
= 15349 1
+ 51 55
+ 51 379
= 15352 291
refl 15351
law 15354
subst 15353 55 1 5161 15355
+ 1 379
= 15349 15357
refl 4079
law 15359
subst 15358 4063 51 4068 15360
subst 15350 15351 291 15356 15361
spec 4080 1 4086
subst 15348 4079 291 15362 15363
refl 15325
law 15365
subst 15347 4078 291 15364 15366
subst 15329 15330 15322 15345 15367
spec 2060 291 15311
subst 15321 15325 15322 15368 15369
subst 15321 15322 15134 15323 15370
* 291 203
* 2057 6
= 15373 2058
refl 15372
law 15375
subst 15374 203 291 14200 15376
* 1 6
= 14948 15378
refl 14945
law 15380
subst 15379 203 291 14200 15381
subst 15318 15372 15319 15377 15382
subst 15318 15319 15134 15371 15383
refl 15315
law 15385
subst 15317 14945 15134 15384 15386
* 1 14948
= 14949 15388
refl 14946
law 15390
subst 15389 203 291 14200 15391
subst 15131 15315 15135 15387 15392
subst 15131 15135 14943 15314 15393
refl 14947
law 15395
subst 15130 14946 14943 15394 15396
subst 14952 15112 14953 15129 15397
subst 14952 14953 14944 15111 15398
subst 14951 14947 14944 15399 15396
+ 51 15132
* 2105 15401
+ 51 2057
+ 51 15136
* 15403 15404
= 15405 1
+ 1 15141
+ 51 15407
+ 15401 15408
+ 5 15143
+ 51 15410
+ 15404 15411
= 15412 1
+ 15132 15408
+ 51 15414
+ 15136 15411
+ 51 15416
= 15417 291
= 15416 1
+ 14928 15408
+ 1 15420
+ 534 15411
+ 5 15422
= 15423 8
= 15422 1
+ 14928 15407
+ 51 15426
+ 534 15410
+ 51 15428
= 15429 291
= 15428 1
spec 15165 15141 15166
subst 15431 15159 14941 15170 15432
refl 15427
law 15434
subst 15430 15426 14941 15433 15435
spec 15001 15407 15008
subst 15425 15427 14969 15436 15437
refl 15421
law 15439
subst 15424 15420 14969 15438 15440
spec 15172 15408 15173
subst 15419 15421 14970 15441 15442
subst 15419 14970 14943 14971 15443
refl 15415
law 15445
subst 15418 15414 14943 15444 15446
+ 15404 1
+ 51 15171
= 15448 15449
spec 2110 15132 2111
spec 15450 15408 15451
subst 15413 15415 14944 15447 15452
* 51 15401
* 291 15401
+ 15454 15455
* 51 15404
* 2057 15404
+ 15457 15458
= 15459 1
+ 15401 15455
+ 15404 15458
= 15462 15448
= 15458 1
+ 1 14937
+ 15401 15465
+ 5 14954
+ 15404 15467
= 15468 1
+ 15132 15465
+ 51 15470
+ 15136 15467
+ 51 15472
= 15473 291
= 15472 1
+ 14928 15465
+ 1 15476
+ 534 15467
+ 5 15478
= 15479 8
spec 15165 14937 15166
refl 15477
law 15482
subst 15480 15476 15141 15481 15483
spec 15172 15465 15173
subst 15475 15477 15407 15484 15485
refl 15471
law 15487
subst 15474 15470 15407 15486 15488
spec 15450 15465 15451
subst 15469 15471 15408 15489 15490
* 1 15401
+ 15454 15492
* 5 15404
+ 15457 15494
= 15495 1
+ 15401 15492
+ 15404 15494
= 15498 15448
= 15494 1
+ 52 15214
+ 11627 15216
= 15502 1
+ 1 15214
+ 5 15216
= 15505 8
refl 15504
law 15507
subst 15506 15214 14937 15223 15508
+ 1 15216
= 15502 15510
refl 15501
law 15512
subst 15511 52 1 11688 15513
subst 15503 15504 15465 15509 15514
spec 11695 15132 11696
subst 15500 15501 15465 15515 15516
refl 15497
law 15518
subst 15499 15492 15465 15517 15519
+ 1 15494
= 15495 15521
= 15457 1
+ 4063 15255
+ 4063 15257
= 15525 1
+ 51 15255
+ 51 15257
= 15528 291
refl 15527
law 15530
subst 15529 15255 15132 15284 15531
= 15525 15288
refl 15524
law 15534
subst 15533 4063 51 4068 15535
subst 15526 15527 15401 15532 15536
spec 4080 15132 4086
subst 15523 15524 15401 15537 15538
refl 15493
law 15540
subst 15522 15454 15401 15539 15541
subst 15496 15497 15466 15520 15542
spec 2060 15401 15311
subst 15464 15493 15466 15543 15544
subst 15464 15466 15408 15491 15545
refl 15461
law 15547
subst 15463 15455 15408 15546 15548
+ 1 15458
= 15459 15550
refl 15456
law 15552
subst 15551 15454 15401 15539 15553
subst 15460 15461 15409 15549 15554
* 15403 1
+ 55 2058
= 15556 15557
spec 2061 291 2062
spec 15558 15401 15559
subst 15406 15456 15409 15555 15560
subst 15406 15409 14944 15453 15561
* 203 1
s 15563
* 2105 15564
* 15403 14934
= 15566 15556
= 14934 1
+ 15132 51
+ 15136 51
= 15570 1
+ 51 14928
+ 1 15572
spec 13062 14928 13064
+ 14928 51
+ 1 15575
+ 534 51
+ 5 15577
= 15578 8
= 14999 15336
spec 15 14928 1752
spec 15580 51 15581
refl 15576
law 15583
subst 15579 15575 15572 15582 15584
spec 15172 51 15173
subst 15571 15576 15573 15585 15586
subst 15571 15573 15401 15574 15587
s 15132
= 1 15570
+ 15132 0
s 15591
+ 15136 0
s 15593
= 15594 203
add0 15132
law 15596
refl 15592
law 15598
subst 15595 15591 15132 15597 15599
addS 15132 0
law 15601
subst 15571 15592 15589 15600 15602
refl 15569
law 15604
subst 15590 15569 15589 15603 15605
= 14934 203
= 14933 1
* 291 1
* 2057 5
= 15610 1
+ 55 14928
+ 379 534
= 15613 15336
refl 15612
law 15615
subst 15614 55 1 5161 15616
spec 2060 1 15311
subst 15611 15612 15132 15617 15618
= 14933 64
refl 15563
law 15621
subst 15620 203 291 14200 15622
subst 15608 15609 15132 15619 15623
refl 15564
law 15625
subst 15607 15563 15132 15624 15626
subst 15568 15589 15569 15606 15627
subst 15568 15569 15401 15588 15628
refl 15565
law 15630
subst 15567 15564 15401 15629 15631
* 1 14934
= 14935 15633
s 203
= 8489 1
+ 291 51
+ 2057 51
= 15638 1
+ 51 3853
+ 51 14154
= 15641 291
refl 15640
law 15643
subst 15642 3853 291 14184 15644
spec 2109 51 14179
subst 15639 15640 2105 15645 15646
s 291
= 1 15638
+ 291 0
s 15650
+ 2057 0
s 15652
= 15653 203
add0 291
law 15655
refl 15651
law 15657
subst 15654 15650 291 15656 15658
addS 291 0
law 15660
subst 15639 15651 15648 15659 15661
refl 15637
law 15663
subst 15649 15637 15648 15662 15664
= 8489 203
refl 15635
law 15667
subst 15666 203 291 14200 15668
subst 15636 15648 15637 15665 15669
subst 15636 15637 2105 15647 15670
* 15635 15564
refl 15672
law 15673
subst 15634 15635 2105 15671 15674
subst 14936 15565 15402 15632 15675
subst 14936 15402 14944 15562 15676
subst 14936 14944 14947 15400 15677
subst 14931 203 5 14932 15678
mp 14924 14925 15679
intro 15680
mp 14921 1752 15681
intro 15682
gen 15683
mp 206 14914 15684
intro 15685
dne 15686
intro 15687
gen 15688
mp 542 14912 15689
intro 15690
spec 208 1 1752
mp 295 5486 1752
mp 5482 15693 5049
intro 15694
mp 202 15692 15695
intro 15696
gen 15697
mp 533 15691 15698
intro 15699
imp 520 89
all 15701
= 10204 17
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 802 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
* 203 5
spec 510 15713 1752
spec 15712 17 15714
imp 810 89
all 15716
imp 15717 89
spec 15716 1 1752
imp 10211 810
* 571 1
+ 15721 5
= 15722 698
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 8012 15727
imp 15728 89
imp 15729 8021
all 15730
= 513 705
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 403 15736
imp 15737 89
= 705 405
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 403 15743
imp 15744 89
imp 15738 15745
all 15746
all 15747
spec 524 122 1752
spec 15748 17 15749
spec 15731 5 15750
spec 15720 1 15751
mp 520 15752 1752
mp 412 15719 15753
intro 15754
mp 15718 1752 15755
intro 15756
gen 15757
mp 15702 15715 15758
intro 15759
dne 15760
gen 15761
gen 15762
gen 15763
mp 531 15700 15764
intro 15765
mp 519 1752 10350
intro 15767
dne 15768
mp 403 1752 15769
mp 517 1752 1752
intro 15771
intro 15772
mp 519 1752 15773
intro 15774
dne 15775
spec 650 1 1752
= 413 1
= 1 10363
subst 15779 513 137 1752 10373
subst 15778 513 405 10374 15780
mp 406 15777 15781
intro 15782
mp 652 1752 15783
intro 15784
gen 15785
mp 516 15776 15786
intro 15787
dne 15788
mp 409 15770 15789
intro 15790
intro 15791
gen 15792
gen 15793
gen 15794
gen 15795
mp 525 15766 15796
intro 15797
= 499 178
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 497 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 509 15808
all 15809
= 7 178
imp 15811 89
all 15812
imp 15813 89
+ 14915 5
= 15815 0
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
imp 15814 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
ind 509
+ 58 0
= 15827 0
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 453 15832
imp 15833 89
spec 15823 0 1752
mp 453 1752 14120
* 203 0
+ 15837 0
= 15838 0
spec 15829 0 1752
* 6 0
+ 15841 0
= 15842 1
mul0 203
law 15844
add0 15837
law 15846
subst 15843 15837 0 15845 15847
mp 15839 15840 15848
intro 15849
mp 15831 15836 15850
intro 15851
mp 15834 15835 15852
intro 15853
mp 15825 15826 15854
+ 757 5
= 15856 493
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 13229 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
mp 503 1752 1752
intro 15867
intro 15868
mp 505 1752 15869
intro 15870
dne 15871
+ 10410 5
= 15873 747
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 13316 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
= 6 493
imp 15884 89
= 8210 747
imp 15886 89
all 15887
imp 15888 89
+ 757 178
= 15890 493
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
imp 15889 15895
imp 15896 89
spec 15881 6 1752
imp 14153 89
= 8215 5
imp 15900 89
all 15901
imp 15902 89
imp 15899 15903
imp 7467 15904
spec 220 6 1752
spec 15905 493 15906
mp 9544 15907 1752
mp 15885 15908 1752
mp 15889 1752 15909
+ 498 6
= 15911 178
spec 15892 1 1752
+ 754 178
= 15914 1
s 499
s 10395
= 15917 203
refl 15916
law 15919
subst 15918 499 17 1752 15920
addS 498 5
law 15922
subst 15915 15916 178 15921 15923
mp 15912 15913 15924
intro 15925
mp 15894 15910 15926
intro 15927
mp 15897 15898 15928
intro 15929
mp 15883 1752 15930
intro 15931
+ 757 0
= 15933 493
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 11148 15938
imp 15939 89
spec 15881 0 1752
spec 453 122 1752
mp 11148 1752 15942
* 493 203
+ 15944 0
= 15945 178
spec 15935 203 1752
+ 10833 0
= 15948 1
+ 498 493
= 10674 1
+ 64 1
+ 64 178
= 15952 15953
= 1 747
= 1 178
refl 6
law 15957
subst 15956 6 493 1752 15958
refl 493
law 15960
subst 15955 493 6 15959 15961
+ 58 6
refl 15963
law 15964
subst 15954 6 493 15962 15965
subst 15951 15911 178 15924 15966
mulS 493 1
law 15968
add0 15944
law 15970
subst 15949 15944 15950 15969 15971
subst 15949 15950 178 15967 15972
mp 15946 15947 15973
intro 15974
mp 15937 15943 15975
intro 15976
mp 15940 15941 15977
intro 15978
mp 15883 1752 15979
intro 15980
mp 15885 15932 15981
intro 15982
dne 15983
mp 15883 1752 15984
intro 15985
gen 15986
mp 502 15872 15987
intro 15988
dne 15989
intro 15990
mp 505 1752 10564
intro 15992
dne 15993
mp 497 15991 15994
mp 15866 1752 15995
intro 15996
gen 15997
mp 508 1752 15998
intro 15999
dne 16000
intro 16001
gen 16002
mp 15810 15855 16003
gen 16004
mp 511 15798 16005
intro 16006
= 8 493
imp 16008 89
all 16009
imp 16010 89
imp 16011 241
imp 295 16012
all 16013
imp 16014 482
imp 16015 89
imp 16016 89
imp 295 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 490 16022
all 16023
imp 1426 241
imp 295 16025
all 16026
imp 16027 210
imp 16028 89
imp 16029 89
imp 295 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
ind 490
= 59 178
imp 16037 89
all 16038
imp 16039 89
imp 1426 16040
imp 295 16041
all 16042
imp 112 89
imp 16043 16044
imp 16045 89
imp 16046 89
imp 453 16047
imp 16048 89
spec 16033 203 1752
= 291 0
imp 16051 89
all 16052
imp 16053 89
spec 191 0 1752
imp 118 295
imp 458 16056
all 16057
spec 135 51 1752
spec 16058 1 16059
spec 16057 0 16060
mp 295 16061 1752
mp 1426 16062 1752
mp 16054 16055 16063
intro 16064
dne 16065
intro 16066
intro 16067
gen 16068
mp 16043 1752 16069
mp 112 16070 10186
intro 16071
mp 16046 15836 16072
intro 16073
mp 16049 16050 16074
intro 16075
mp 16035 16036 16076
= 8 747
imp 16078 89
all 16079
imp 16080 89
imp 16081 241
imp 295 16082
all 16083
imp 821 89
imp 16084 16085
imp 16086 89
imp 16087 89
imp 295 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
* 5 178
= 291 16094
imp 16095 89
all 16096
imp 16097 89
* 17 493
= 59 16099
imp 16100 89
all 16101
imp 16102 89
imp 16011 16103
imp 295 16104
all 16105
= 123 16094
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 16106 16111
imp 16112 89
imp 16113 89
imp 16098 16114
imp 16115 89
spec 16091 15378 1752
= 291 178
imp 16118 89
all 16119
imp 16120 89
spec 464 6 5637
mp 295 16122 1752
spec 453 5 1752
mp 16121 16123 16124
mp 16098 1752 16125
imp 15956 89
= 70 122
imp 16128 89
all 16129
imp 16130 89
= 70 158
imp 16132 89
all 16133
imp 16134 89
imp 16131 16135
spec 473 1 1752
spec 472 5 16137
spec 16136 178 16138
imp 558 353
imp 295 16140
spec 16141 1 1752
mp 295 16142 1752
spec 376 17 13434
spec 219 178 10929
mp 16011 16145 1752
mp 16127 16146 1752
mp 497 16144 16147
mp 478 16143 16148
mp 241 16139 16149
mp 16103 1752 16150
intro 16151
= 64 16094
spec 16101 5 1752
= 7878 16099
subst 244 1 178 1752 5040
* 1 493
= 498 16157
spec 66 178 1752
spec 16158 5 16159
subst 16155 178 1 16156 16160
mp 16153 16154 16161
intro 16162
mp 16103 1752 16163
intro 16164
mp 16127 16152 16165
intro 16166
dne 16167
intro 16168
intro 16169
gen 16170
mp 16106 1752 16171
= 8 16094
imp 16173 89
all 16174
imp 16175 89
spec 9333 1 9334
spec 11092 15378 16177
mp 131 16178 1752
spec 301 1 1752
spec 300 6 16180
mp 16121 16181 16124
mp 16176 16179 16182
mp 16110 16172 16183
intro 16184
mp 16113 16126 16185
intro 16186
mp 16116 16117 16187
intro 16188
intro 16189
mp 131 1752 1752
intro 16191
intro 16192
mp 483 1752 16193
intro 16194
dne 16195
mp 131 16190 16196
intro 16197
mp 481 1752 1752
intro 16199
intro 16200
mp 483 1752 16201
intro 16202
dne 16203
mp 481 16198 16204
intro 16205
mp 484 1752 1752
intro 16207
intro 16208
mp 486 1752 16209
intro 16210
dne 16211
mp 484 16206 16212
intro 16213
mp 486 1752 9501
intro 16215
dne 16216
mp 295 16214 16217
intro 16218
mp 487 16219 1752
mp 16093 1752 16220
intro 16221
gen 16222
mp 489 1752 16223
intro 16224
dne 16225
intro 16226
gen 16227
mp 16024 16077 16228
gen 16229
mp 492 16007 16230
intro 16231
= 3278 543
imp 16233 89
all 16234
imp 16235 89
* 122 64
= 16237 69
spec 16234 64 1752
* 137 12257
= 16240 1
* 336 5
* 4831 17
= 16243 7878
refl 16242
law 16245
subst 16244 336 17 1752 16246
= 1 16243
spec 6541 5 6547
subst 16248 16242 16237 16249 16246
subst 16241 16242 69 16247 16250
mp 16238 16239 16251
intro 16252
mp 16236 1752 16253
intro 16254
gen 16255
mp 339 1752 16256
intro 16257
dne 16258
intro 16259
gen 16260
gen 16261
gen 16262
mp 474 16232 16263
intro 16264
+ 4063 1
= 16266 69
imp 16267 89
all 16268
imp 16269 89
= 291 4063
imp 16271 89
all 16272
imp 16273 89
= 16266 5
imp 16275 89
all 16276
imp 16277 89
imp 16278 295
imp 16274 16279
spec 16058 4063 16059
spec 16280 59 16281
= 51 4063
imp 3637 295
spec 120 51 1752
spec 16284 4063 16285
= 1 4063
refl 4063
law 16288
subst 16287 4063 51 4068 16289
mp 16283 16286 16290
mp 16274 16282 16291
= 16266 158
imp 16293 89
all 16294
imp 16295 89
imp 295 16296
imp 679 16297
= 11159 4831
imp 16299 89
all 16300
imp 16301 89
imp 118 16302
imp 554 16303
all 16304
spec 11174 5 11175
spec 16305 51 16306
spec 16298 1 16307
mp 458 16308 1752
mp 295 16309 1752
mp 16270 16292 16310
intro 16311
intro 16312
gen 16313
gen 16314
mp 466 16265 16315
intro 16316
spec 3817 1 3818
mp 107 16318 4992
gen 16319
mp 454 16317 16320
intro 16321
= 51 386
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 384 16327
imp 16328 89
= 51 405
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
imp 403 16334
imp 16335 89
s 6524
+ 16337 1
= 16338 419
imp 16339 89
all 16340
imp 16341 89
+ 424 6524
= 51 16343
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 16342 16348
imp 16349 89
imp 16336 16350
imp 397 16351
all 16352
all 16353
imp 16329 89
imp 16354 16355
imp 16356 89
imp 16357 89
imp 16329 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
spec 446 51 1752
s 4063
= 233 16365
imp 16366 89
all 16367
imp 16368 89
* 1 16365
+ 16370 51
= 51 16371
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
imp 16369 16376
imp 16377 89
* 178 51
s 16379
= 7 16380
imp 16381 89
all 16382
imp 16383 89
* 1 16380
+ 16385 5
= 51 16386
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 16384 16391
imp 16392 89
s 12234
+ 16394 1
* 417 51
s 16396
= 16395 16397
imp 16398 89
all 16399
imp 16400 89
* 1 16397
+ 16402 12234
= 51 16403
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 16401 16408
imp 16409 89
imp 16393 16410
imp 397 16411
all 16412
all 16413
imp 16378 89
imp 16414 16415
imp 16416 89
imp 16417 89
imp 16378 16418
imp 16419 89
spec 16361 51 1752
= 3642 16365
spec 16367 0 1752
= 1 16365
= 16365 1
= 16365 203
refl 16365
law 16427
subst 16426 4063 51 4068 16428
subst 16425 232 2011 2174 16429
subst 16424 16365 2011 16430 16428
subst 3645 2011 16365 16431 3655
mp 16422 16423 16432
intro 16433
mp 16369 1752 16434
* 0 16365
+ 16436 51
= 51 16437
spec 16373 0 1752
= 1 16437
= 16437 1
+ 0 51
spec 3 51 1752
= 16437 3853
= 16436 1
* 0 2011
spec 49 2011 1752
= 16436 48
refl 16436
law 16449
subst 16448 16365 2011 16430 16450
subst 16445 16446 0 16447 16451
refl 16437
law 16453
subst 16444 16436 0 16452 16454
subst 16441 16442 51 16443 16455
subst 16440 16437 51 16456 16454
mp 16438 16439 16457
intro 16458
mp 16375 16435 16459
intro 16460
mp 16378 1752 16461
mp 16414 1752 9600
mp 16378 16463 16461
intro 16464
mp 16417 16462 16465
intro 16466
mp 16420 16421 16467
intro 16468
mp 16363 16364 16469
intro 16470
gen 16471
mp 449 16322 16472
intro 16473
+ 3707 1
= 16475 14154
imp 16476 89
all 16477
imp 16478 89
= 4630 18
imp 16480 89
all 16481
imp 16482 89
imp 16483 11090
all 16484
spec 176 5 1752
spec 16485 1 16486
spec 174 51 16487
= 179 14154
imp 16489 89
all 16490
imp 16491 89
= 16475 178
imp 16493 89
all 16494
imp 16495 89
+ 3666 1
= 16497 493
imp 16498 89
all 16499
imp 16500 89
= 16497 5
imp 16502 89
all 16503
imp 16504 89
imp 7467 16505
imp 16501 16506
+ 6642 1
= 16508 17
imp 16509 89
all 16510
imp 16511 89
= 16508 5
imp 16513 89
all 16514
imp 16515 89
imp 118 16516
imp 16512 16517
all 16518
spec 135 14154 1752
spec 16519 6 16520
spec 16507 3853 16521
= 14154 6
imp 14157 16505
spec 120 14154 1752
spec 16524 6 16525
subst 15956 6 2057 14172 15958
subst 14157 2057 6 16527 14155
mp 16523 16526 16528
mp 16496 16522 16529
= 7 14154
imp 16531 89
all 16532
imp 16533 89
= 851 178
imp 16535 89
all 16536
imp 16537 89
imp 196 7467
imp 16538 16539
spec 7480 203 7481
spec 16540 3853 16541
mp 183 16542 1752
= 203 3853
imp 14182 196
spec 120 203 1752
spec 16545 3853 16546
subst 14185 3853 291 14184 14198
subst 14182 291 3853 16548 14200
mp 16544 16547 16549
mp 16534 16543 16550
mp 16492 16530 16551
mp 16479 16488 16552
intro 16553
gen 16554
gen 16555
mp 378 16474 16556
intro 16557
imp 4533 250
spec 365 5 1752
spec 16559 1 16560
mp 363 16561 5073
intro 16562
gen 16563
intro 16564
gen 16565
mp 375 16558 16566
intro 16567
spec 334 1 1752
mp 331 1752 1752
intro 16570
intro 16571
mp 333 16569 16572
intro 16573
dne 16574
imp 609 4524
imp 237 16576
all 16577
imp 16578 89
imp 16131 16579
imp 16580 89
imp 16581 89
imp 260 16582
mp 16581 1752 1752
intro 16584
intro 16585
mp 16583 1752 16586
intro 16587
dne 16588
mp 16578 1752 1752
intro 16590
intro 16591
mp 16580 16589 16592
intro 16593
dne 16594
spec 16577 1 16595
mp 237 16596 1752
mp 310 16597 1752
imp 344 229
imp 16131 16599
spec 348 1 1752
spec 347 5 16601
spec 16600 17 16602
mp 241 16603 1752
mp 16131 16604 1752
mp 353 16598 16605
intro 16606
intro 16607
intro 16608
gen 16609
mp 326 3625 16610
intro 16611
mp 329 16575 16612
intro 16613
mp 357 1752 1752
intro 16615
intro 16616
mp 359 1752 16617
intro 16618
dne 16619
mp 357 16614 16620
intro 16621
mp 359 1752 5082
intro 16623
dne 16624
mp 241 16622 16625
intro 16626
mp 362 1752 5076
intro 16628
dne 16629
mp 360 16627 16630
intro 16631
mp 362 1752 3627
intro 16633
dne 16634
mp 237 16632 16635
intro 16636
mp 363 16637 1752
intro 16638
gen 16639
gen 16640
mp 366 16568 16641
intro 16642
= 6540 17
spec 4599 59 1752
* 413 69
= 16646 1
* 4796 5
= 16648 1
= 16648 64
refl 6539
law 16651
subst 16650 4831 122 1752 16652
subst 16649 336 17 1752 16653
= 1 16648
* 4796 1
* 413 70
= 16656 16657
spec 12125 5 12126
spec 16658 1 16659
subst 16655 6539 6540 16660 16652
subst 16647 6539 17 16654 16661
mp 16644 16645 16662
intro 16663
mp 4601 1752 16664
intro 16665
gen 16666
mp 339 1752 16667
intro 16668
dne 16669
mp 4593 1752 16670
intro 16671
gen 16672
mp 339 1752 16673
intro 16674
dne 16675
intro 16676
intro 16677
gen 16678
gen 16679
gen 16680
mp 349 16643 16681
intro 16682
mp 237 1752 3630
spec 264 1 1752
spec 263 5 16685
mp 241 16686 1752
mp 237 16687 1752
mp 310 16688 1752
mp 2806 16689 1752
intro 16690
intro 16691
intro 16692
gen 16693
mp 326 16684 16694
intro 16695
intro 16696
mp 330 1752 16697
spec 321 1 1752
mp 237 16699 1752
mp 251 16700 1752
imp 609 354
imp 237 16702
spec 16703 1 1752
mp 237 16704 1752
mp 310 16705 1752
mp 241 16706 1752
intro 16707
mp 310 1752 1752
intro 16709
intro 16710
mp 312 1752 16711
intro 16712
dne 16713
mp 310 16708 16714
intro 16715
mp 312 1752 3627
intro 16717
dne 16718
mp 237 16716 16719
intro 16720
mp 313 1752 1752
intro 16722
intro 16723
mp 315 1752 16724
intro 16725
dne 16726
mp 313 16721 16727
intro 16728
mp 315 1752 5082
intro 16730
dne 16731
mp 241 16729 16732
intro 16733
mp 316 16734 1752
mp 89 1752 16735
intro 16736
gen 16737
mp 318 16701 16738
intro 16739
dne 16740
intro 16741
dne 16742
intro 16743
mp 326 1752 1752
intro 16745
intro 16746
mp 328 1752 16747
intro 16748
dne 16749
mp 326 16744 16750
intro 16751
mp 328 1752 3627
intro 16753
dne 16754
mp 237 16752 16755
intro 16756
mp 329 16757 1752
intro 16758
mp 331 16698 16759
intro 16760
gen 16761
mp 335 16683 16762
intro 16763
spec 277 1 1752
mp 237 16765 1752
mp 251 16766 1752
imp 609 89
imp 237 16768
imp 16769 89
imp 16770 89
imp 353 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
spec 16774 1 1752
imp 3638 237
imp 295 16778
spec 220 51 1752
spec 16779 1 16780
imp 5483 295
imp 107 16782
spec 220 0 1752
spec 16783 1 16784
mp 107 16785 4992
spec 289 1 1752
spec 288 5 16787
mp 241 16788 1752
= 0 5
spec 5484 5 5485
imp 237 295
imp 3944 16792
spec 16058 232 16059
spec 16793 5 16794
spec 112 51 1752
mp 3944 16795 16796
mp 260 16797 1752
mp 458 16791 16798
mp 16790 16799 5028
intro 16800
mp 286 16789 16801
refl 0
law 16803
subst 201 0 1 1752 16804
mp 201 16802 16805
intro 16806
mp 5483 16786 16807
mp 295 16781 16808
refl 51
law 16810
subst 242 51 1 1752 16811
mp 242 1752 16812
intro 16813
mp 3638 16809 16814
mp 237 1752 16815
mp 286 5021 16801
mp 214 10930 16817
mp 266 16818 1752
mp 310 16816 16819
intro 16820
mp 313 5080 16821
intro 16822
mp 316 16777 16823
intro 16824
intro 16825
mp 266 1752 1752
intro 16827
intro 16828
mp 268 1752 16829
intro 16830
dne 16831
mp 266 16826 16832
intro 16833
mp 243 1752 1752
intro 16835
intro 16836
mp 268 1752 16837
intro 16838
dne 16839
mp 243 16834 16840
intro 16841
mp 269 1752 1752
intro 16843
intro 16844
mp 271 1752 16845
intro 16846
dne 16847
mp 269 16842 16848
intro 16849
mp 271 1752 5082
intro 16851
dne 16852
mp 241 16850 16853
intro 16854
mp 272 16855 1752
mp 16776 1752 16856
intro 16857
gen 16858
mp 274 16767 16859
intro 16860
dne 16861
intro 16862
intro 16863
gen 16864
mp 322 16764 16865
intro 16866
+ 158 1
= 16868 17
imp 16869 89
all 16870
imp 16871 89
= 123 158
imp 16873 89
all 16874
imp 16875 89
= 138 156
imp 16877 89
all 16878
imp 16879 89
= 157 5
imp 16881 89
all 16882
imp 16883 89
imp 16884 821
imp 16880 16885
spec 9333 70 9334
spec 16886 5 16887
= 138 4831
imp 16889 89
all 16890
imp 16891 89
imp 295 16892
spec 301 17 1752
spec 16893 1 16894
mp 201 1752 16805
intro 16896
mp 5483 16786 16897
mp 295 16895 16898
mp 16876 16888 16899
= 158 1
imp 16901 16884
spec 120 70 1752
spec 16902 5 16903
mp 226 16904 1752
mp 16872 16900 16905
intro 16906
* 17 0
mul0 17
law 16909
= 158 336
refl 70
law 16912
subst 16911 1 0 1752 16913
subst 16901 16908 0 16910 16914
= 1 158
subst 16916 70 5 1752 16913
subst 5007 70 0 16915 16917
mp 285 1752 16918
intro 16919
mp 202 16907 16920
mp 127 1752 16921
intro 16922
gen 16923
mp 228 1752 16924
intro 16925
dne 16926
intro 16927
intro 16928
gen 16929
gen 16930
mp 306 16867 16931
intro 16932
+ 11630 1
= 16934 69
imp 16935 89
all 16936
imp 16937 89
= 25 11630
imp 16939 89
all 16940
imp 16941 89
= 123 12437
imp 16943 89
all 16944
imp 16945 89
+ 12437 1
= 16947 5
imp 16948 89
all 16949
imp 16950 89
imp 16951 131
imp 16946 16952
spec 11093 11627 11094
spec 16953 59 16954
= 5 11627
spec 10932 11627 10933
= 1 11630
refl 11627
law 16959
subst 16958 11627 5 6328 16960
mp 16956 16957 16961
mp 16942 16955 16962
= 16947 158
imp 16964 89
all 16965
imp 16966 89
imp 295 16967
imp 13251 16968
= 157 4831
imp 16970 89
all 16971
imp 16972 89
imp 118 16973
imp 11140 16974
all 16975
= 2026 122
imp 16977 89
all 16978
imp 16979 89
= 4797 158
imp 16981 89
all 16982
imp 16983 89
imp 118 16984
imp 16980 16985
all 16986
all 16987
spec 167 5 1752
spec 16988 5 16989
spec 16976 51 16990
spec 16969 1 16991
mp 9536 16992 9538
mp 295 16993 1752
mp 16938 16963 16994
intro 16995
gen 16996
gen 16997
mp 302 16933 16998
intro 16999
mp 201 1752 5054
intro 17001
intro 17002
intro 17003
gen 17004
gen 17005
mp 290 17000 17006
intro 17007
spec 49 1 1752
* 0 5
= 1 17010
refl 48
law 17012
subst 17011 48 5 1752 17013
subst 5007 48 0 17009 17014
mp 285 1752 17015
intro 17016
gen 17017
mp 281 1752 17018
intro 17019
dne 17020
intro 17021
gen 17022
mp 284 17008 17023
intro 17024
imp 2800 89
imp 17026 89
imp 243 17027
imp 17028 89
imp 17029 89
imp 353 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
spec 17033 1 1752
mp 266 16835 1752
intro 17037
mp 269 5080 17038
intro 17039
mp 272 17036 17040
intro 17041
mp 17035 1752 17042
intro 17043
dne 17044
intro 17045
intro 17046
gen 17047
mp 247 3625 17048
intro 17049
mp 250 1752 17050
intro 17051
dne 17052
intro 17053
intro 17054
gen 17055
mp 278 17025 17056
intro 17057
imp 8468 251
imp 4523 17059
imp 344 17060
spec 255 5 1752
spec 17061 1 17062
mp 229 17063 1752
= 51 5
spec 3639 5 3640
mp 260 17066 1752
subst 2800 5 51 1752 5027
mp 17065 17067 17068
intro 17069
mp 231 17064 17070
imp 7467 8468
spec 199 5 1752
spec 17072 1 17073
mp 196 17074 1752
mp 197 17071 17075
intro 17076
intro 17077
intro 17078
gen 17079
gen 17080
mp 265 17058 17081
intro 17082
mp 247 1752 1752
intro 17084
intro 17085
mp 249 1752 17086
intro 17087
dne 17088
spec 246 5 17089
mp 229 17090 1752
mp 231 17091 1752
mp 114 1752 17092
intro 17093
intro 17094
intro 17095
intro 17096
gen 17097
gen 17098
mp 256 17083 17099
intro 17100
spec 7480 1 7481
spec 13206 5 17102
spec 8470 1 8471
mp 118 17104 1752
mp 197 17105 1752
mp 196 17103 17106
mp 214 17107 1752
mp 9581 9582 17108
intro 17109
dne 17110
intro 17111
intro 17112
gen 17113
gen 17114
mp 225 17101 17115
intro 17116
mp 202 15692 1752
= 748 122
imp 17119 89
all 17120
imp 17121 89
spec 17120 1 1752
+ 747 5
= 17124 1
= 1 143
refl 145
law 17127
subst 17126 145 17 1752 17128
subst 3065 17 145 17129 4613
= 17124 138
+ 51 3884
+ 122 203
+ 137 6
= 1 17134
= 17134 1
+ 137 2057
= 17137 1
+ 51 3679
= 17139 291
spec 4706 1 4707
refl 6633
law 17142
subst 17140 123 3884 17141 17143
+ 137 291
+ 51 138
= 17145 17146
spec 12025 51 12026
spec 17147 1 17148
subst 17138 6633 17132 17144 17149
= 17134 138
refl 17133
law 17152
subst 17151 203 291 14200 17153
subst 17136 6632 17132 17150 17154
subst 17135 17133 17132 17155 17153
+ 6597 1
+ 6630 5
= 17158 1
+ 6630 1
= 17160 17146
spec 2110 122 2111
spec 17161 1 17162
subst 17159 6633 17132 17144 17163
= 17124 13
refl 851
law 17166
subst 17165 493 6597 12611 17167
subst 17125 17157 17132 17164 17168
subst 17125 17132 17133 17156 17169
subst 17131 203 5 14932 17170
subst 17125 145 17 17130 17171
mp 13201 17123 17172
intro 17173
mp 17122 1752 17174
intro 17175
gen 17176
mp 206 17118 17177
intro 17178
dne 17179
mp 13204 1752 17180
intro 17181
= 122 123
subst 17183 0 1 5049 6363
subst 7758 25 5 1752 17184
mp 37 1752 17185
intro 17186
dne 17187
mp 13204 1752 17188
intro 17189
mp 202 17182 17190
intro 17191
dne 17192
mp 13204 1752 17193
intro 17194
gen 17195
mp 117 1752 17196
intro 17197
dne 17198
intro 17199
intro 17200
gen 17201
gen 17202
mp 221 17117 17203
intro 17204
imp 196 89
= 8 178
imp 17207 89
all 17208
imp 17209 89
imp 17206 17210
all 17211
imp 216 17212
all 17213
imp 107 89
imp 17215 1426
all 17216
ind 216
mp 107 1752 4992
intro 17219
dne 17220
intro 17221
gen 17222
mp 17217 17218 17223
= 25 493
imp 17225 89
all 17226
imp 17227 89
spec 185 1 1752
spec 184 17 17229
imp 16085 558
spec 17231 1 1752
= 748 6
imp 17233 89
all 17234
imp 17235 89
imp 821 17236
spec 185 17 1752
spec 17237 1 17238
mp 131 17239 1752
subst 7477 203 5 14932 17240
mp 13204 1752 17241
intro 17242
mp 482 17232 17243
mp 478 17230 17244
subst 16081 203 5 14932 17245
mp 17228 1752 17246
intro 17247
gen 17248
mp 206 17118 17249
intro 17250
dne 17251
mp 17210 1752 17252
intro 17253
spec 107 6 1752
subst 16011 0 1 5049 17255
mp 17210 1752 17256
intro 17257
mp 202 17254 17258
intro 17259
dne 17260
intro 17261
gen 17262
intro 17263
gen 17264
mp 17214 17224 17265
mp 217 17205 17266
intro 17267
= 203 0
imp 17269 89
= 6 203
imp 17271 89
all 17272
imp 17273 89
imp 17270 17274
imp 208 17275
all 17276
= 0 0
imp 17278 89
= 0 203
imp 17280 89
all 17281
imp 17282 89
imp 17279 17283
ind 208
mp 17278 1752 16804
intro 17286
dne 17287
intro 17288
mp 17284 17285 17289
= 203 203
spec 17272 1 1752
refl 203
law 17293
mp 17291 17292 17294
intro 17295
intro 17296
intro 17297
gen 17298
mp 17277 17290 17299
mp 209 17268 17300
intro 17301
mp 196 17103 1752
spec 120 1 1752
spec 119 5 17304
subst 2800 5 1 1752 5027
mp 244 17305 17306
mp 214 17303 17307
mp 9581 9582 17308
intro 17309
intro 17310
gen 17311
gen 17312
mp 200 17302 17313
intro 17314
nz 1
law 17316
+ 5 203
= 17318 14158
+ 1 6
= 17320 3650
= 6 0
imp 17321 17322
+ 1 178
= 17324 13
= 178 5
imp 17325 17326
all 17327
spec 46 203 1752
spec 17328 0 17329
spec 17323 5 17330
+ 17 6
= 17332 1
= 1 3888
refl 14158
law 17335
subst 17334 14158 5 14162 17336
subst 14138 5 14158 17337 1752
+ 17 2057
= 17339 1
+ 17 291
= 17341 14147
spec 11869 51 11870
spec 17342 1 17343
subst 17340 2108 14135 14145 17344
= 17332 25
refl 17318
law 17347
subst 17346 203 291 14200 17348
subst 17333 13061 14135 17345 17349
subst 17333 14135 7 14177 17350
subst 17333 7 14158 17338 17351
mp 17319 17331 17352
mp 17269 17317 17353
mp 89 1752 17354
intro 17355
gen 17356
mp 189 1752 17357
intro 17358
dne 17359
intro 17360
gen 17361
mp 192 17315 17362
intro 17363
spec 16536 1 1752
+ 493 5
= 17366 203
= 1 145
refl 25
law 17369
subst 17368 25 5 1752 17370
subst 2800 5 25 17371 5027
= 17366 1
+ 51 42
s 25
s 145
= 1 17376
= 17376 1
+ 42 51
+ 5 122
+ 17380 51
= 17381 1
+ 1 3881
spec 13062 17 13064
+ 1 3707
+ 5 3666
= 17386 8
refl 17385
law 17388
subst 17387 3707 3881 3887 17389
+ 17380 1
= 17391 11867
spec 22 17 11576
spec 17392 51 17393
subst 17382 17385 17383 17390 17394
subst 17382 17383 17374 17384 17395
s 42
= 1 17381
+ 42 0
s 17399
+ 17380 0
s 17401
= 17402 203
add0 42
law 17404
refl 17400
law 17406
subst 17403 17399 42 17405 17407
addS 42 0
law 17409
subst 17382 17400 17397 17408 17410
refl 17379
law 17412
subst 17398 17379 17397 17411 17413
= 17376 203
spec 3885 1 3886
refl 17375
law 17417
subst 17415 25 42 17416 17418
subst 17378 17397 17379 17414 17419
subst 17378 17379 17374 17396 17420
subst 17377 17375 17374 17421 17418
+ 6597 5
= 17423 1
+ 51 145
= 17425 291
refl 14147
law 17427
subst 17426 25 42 17416 17428
= 17157 6633
spec 2110 17 2111
spec 17430 1 17431
subst 17424 14147 17374 17429 17432
= 17366 13
refl 179
law 17435
subst 17434 178 3881 3902 17436
subst 17373 14146 17374 17433 17437
subst 17373 17374 17375 17422 17438
subst 17367 25 5 17372 17439
mp 180 17365 17440
intro 17441
mp 16538 1752 17442
intro 17443
gen 17444
mp 117 1752 17445
intro 17446
dne 17447
intro 17448
gen 17449
gen 17450
mp 186 17364 17451
intro 17452
spec 140 1 1752
+ 123 5
= 17455 18
= 4630 123
= 3679 122
imp 17457 17458
= 9023 8
= 9022 5
imp 17460 17461
all 17462
spec 40 123 1752
spec 17463 17 17464
spec 17459 5 17465
+ 3679 17
= 17467 1
+ 1 17380
+ 143 5
= 1 17470
= 17470 1
+ 6591 5
= 17473 1
+ 5 3884
spec 32 122 11885
+ 17 3679
= 17477 25
refl 11867
law 17479
subst 17478 123 3884 17141 17480
+ 6591 1
+ 17 138
= 17482 17483
spec 11533 122 11534
spec 17484 1 17485
subst 17474 11867 17475 17481 17486
subst 17474 17475 17469 17476 17487
= 17470 13
spec 4706 5 4707
refl 169
law 17491
subst 17489 145 17380 17490 17492
subst 17472 17391 17469 17488 17493
subst 17471 169 17469 17494 17492
+ 3884 5
+ 5 137
+ 17497 17
= 17498 1
+ 1 145
+ 5 143
= 17501 8
refl 17500
law 17503
subst 17502 145 17380 17490 17504
+ 17497 1
= 17506 6636
spec 22 122 11576
spec 17507 5 17508
subst 17499 17500 17469 17505 17509
= 17467 42
refl 17455
law 17512
subst 17511 123 3884 17141 17513
subst 17468 17496 17469 17510 17514
subst 17468 17469 169 17495 17515
subst 17468 169 18 1752 17516
mp 17456 17466 17517
mp 124 17454 17518
intro 17519
mp 142 1752 17520
intro 17521
gen 17522
mp 172 1752 17523
intro 17524
dne 17525
intro 17526
gen 17527
gen 17528
gen 17529
mp 177 17453 17530
intro 17531
+ 1223 1
= 17533 156
imp 17534 89
all 17535
imp 17536 89
+ 6442 1
= 17538 1223
imp 17539 89
all 17540
imp 17541 89
+ 12234 3278
+ 1223 17543
= 17544 156
spec 17540 17543 1752
+ 8047 64
+ 6442 17547
= 17548 1143
= 1 11420
refl 661
law 17551
subst 17550 661 137 1752 17552
subst 3469 137 661 17553 10366
* 11420 5
+ 8047 17555
+ 6442 17556
* 11420 1
= 17557 17558
= 1 3679
refl 123
law 17561
subst 17560 123 17 1752 17562
subst 3065 17 123 17563 4613
= 17557 1
+ 12234 983
+ 2096 17566
+ 64 17567
* 661 123
* 11420 3679
= 1 17570
= 17570 1
+ 5 413
* 17573 3884
+ 17 698
* 17575 17497
= 17576 1
+ 64 12234
+ 2096 983
+ 17578 17579
+ 12257 8047
+ 1023 7955
+ 17581 17582
= 17583 1
+ 12234 17579
+ 64 17585
+ 8047 17582
+ 12257 17587
= 17588 12274
+ 8047 11503
+ 1023 13585
= 17590 17591
spec 14605 2096 14606
spec 17592 983 17593
refl 17586
law 17595
subst 17589 17585 17567 17594 17596
+ 17581 1
+ 12257 13585
= 17598 17599
spec 12384 12234 12385
spec 17600 17579 17601
subst 17584 17586 17568 17597 17602
* 5 3884
* 413 3884
+ 17604 17605
* 17 17497
* 698 17497
+ 17607 17608
= 17609 1
+ 17578 17605
+ 17581 17608
= 17612 17598
= 17608 1
+ 2234 1223
+ 2238 6442
= 17616 1
+ 2096 1223
+ 1023 6442
= 17619 11503
spec 12095 122 12096
refl 17618
law 17622
subst 17620 1223 983 17621 17623
+ 1 6442
= 17616 17625
refl 17615
law 17627
subst 17626 2234 2096 12097 17628
subst 17617 17618 17579 17624 17629
spec 4941 1 4942
spec 2241 122 17631
subst 17614 17615 17579 17630 17632
refl 17611
law 17634
subst 17613 17605 17579 17633 17635
+ 1 17608
= 17609 17637
= 17607 1
+ 59 12234
+ 69 8047
= 17641 14442
refl 17640
law 17643
subst 17642 59 64 13641 17644
spec 11644 1 11645
spec 72 122 17646
subst 17639 17640 17578 17645 17647
refl 17606
law 17649
subst 17638 17604 17578 17648 17650
subst 17610 17611 17580 17636 17651
* 17575 1
+ 70 2239
= 17653 17654
* 145 1
+ 336 59
= 17656 17657
all 17658
spec 80 5 1752
spec 17659 413 17660
spec 17655 3884 17661
subst 17577 17606 17580 17652 17662
subst 17577 17580 17568 17603 17663
* 17573 123
* 17575 3679
= 17666 17653
refl 17665
law 17668
subst 17667 123 3884 17141 17669
* 1 3679
= 17570 17671
spec 11736 5 11737
refl 17569
law 17674
subst 17672 661 17573 17673 17675
subst 17572 17665 17574 17670 17676
subst 17572 17574 17568 17664 17677
subst 17571 17569 17568 17678 17675
+ 2096 12234
+ 64 17680
+ 983 17681
+ 1023 8047
+ 12257 17683
+ 7955 17684
= 17685 1
+ 983 17680
+ 64 17687
+ 7955 17683
+ 12257 17689
= 17690 12274
= 17689 1
+ 983 12234
+ 2096 17693
+ 7955 8047
+ 1023 17695
= 17696 11503
+ 7955 1
+ 1 7955
= 17698 17699
spec 15 983 1752
spec 17700 12234 17701
refl 17694
law 17703
subst 17697 17693 17566 17702 17704
+ 7955 11503
+ 1023 17698
= 17706 17707
+ 7982 8
+ 7982 1
+ 5 17710
= 17709 17711
all 17712
spec 34 983 1752
spec 17713 2096 17714
spec 17708 12234 17715
subst 17692 17694 17567 17705 17716
refl 17688
law 17718
subst 17691 17687 17567 17717 17719
+ 7955 12274
+ 12257 17698
= 17721 17722
spec 17713 64 17714
spec 17723 17680 17724
subst 17686 17688 17568 17720 17725
* 661 1
+ 12234 17727
+ 983 17728
+ 7955 17556
= 17730 17698
= 17556 1
+ 64 2096
+ 12234 17733
+ 12257 1023
+ 8047 17735
= 17736 1
+ 12234 2096
+ 64 17738
+ 8047 1023
+ 12257 17740
= 17741 12274
spec 14443 2096 14444
refl 17739
law 17744
subst 17742 17738 17680 17743 17745
+ 8047 12274
= 17747 17599
spec 14605 64 14606
spec 17748 2096 17749
subst 17737 17739 17681 17746 17750
= 17556 13585
= 17555 1
* 17573 1
* 17575 5
= 17755 1
+ 59 2234
+ 69 2238
= 17758 1
+ 64 2234
+ 12257 2238
= 17761 12274
refl 17760
law 17763
subst 17762 2234 2096 12097 17764
= 17758 4909
refl 17757
law 17767
subst 17766 59 64 13641 17768
subst 17759 17760 17733 17765 17769
spec 17655 1 17661
subst 17756 17757 17733 17770 17771
= 17555 64
refl 17727
law 17774
subst 17773 661 17573 17673 17775
subst 17753 17754 17733 17772 17776
refl 17728
law 17778
subst 17752 17727 17733 17777 17779
subst 17732 17734 17681 17751 17780
refl 17729
law 17782
subst 17731 17728 17681 17781 17783
+ 1 17556
= 17557 17785
+ 1223 17728
refl 17787
law 17788
subst 17786 1223 983 17621 17789
subst 17565 17729 17682 17784 17790
subst 17565 17682 17568 17726 17791
subst 17565 17568 17569 17679 17792
subst 17559 123 17 17564 17793
subst 17549 661 137 17554 17794
mp 17545 17546 17795
intro 17796
mp 17542 1752 17797
intro 17798
gen 17799
mp 126 1752 17800
intro 17801
dne 17802
mp 17537 1752 17803
intro 17804
gen 17805
mp 141 1752 17806
intro 17807
dne 17808
intro 17809
intro 17810
gen 17811
gen 17812
gen 17813
gen 17814
mp 168 17532 17815
intro 17816
+ 6588 1
= 17818 143
imp 17819 89
all 17820
imp 17821 89
+ 1226 1
= 17823 6588
imp 17824 89
all 17825
imp 17826 89
+ 6588 8
= 17828 143
spec 17825 8 1752
+ 1226 18
= 17831 3884
+ 11420 1
= 17831 17833
= 17831 1
+ 5 6627
+ 1 17836
+ 661 123
+ 11420 3679
= 1 17839
= 17839 1
+ 17573 3884
+ 17575 17497
= 17843 1
+ 1 6627
+ 5 17845
spec 32 6627 11885
+ 413 3884
+ 5 17848
+ 698 17497
+ 17 17850
= 17851 25
= 17850 1
+ 1 6588
+ 5 1226
= 17855 8
spec 11736 122 11737
refl 17854
law 17858
subst 17856 6588 6627 17857 17859
+ 705 8
+ 5 4849
= 17861 17862
all 17863
spec 34 413 1752
spec 17864 1 17865
spec 6614 122 17866
subst 17853 17854 17845 17860 17867
refl 17849
law 17869
subst 17852 17848 17845 17868 17870
+ 17575 1
+ 17 3289
= 17872 17873
spec 11533 413 11534
spec 17874 3884 17875
subst 17844 17849 17846 17871 17876
subst 17844 17846 17837 17847 17877
+ 17573 123
+ 17575 3679
= 17880 17872
refl 17879
law 17882
subst 17881 123 3884 17141 17883
+ 1 3679
= 17839 17885
refl 17838
law 17887
subst 17886 661 17573 17673 17888
subst 17841 17879 17842 17884 17889
subst 17841 17842 17837 17878 17890
subst 17840 17838 17837 17891 17888
+ 6627 13
+ 137 698
+ 17894 11585
= 17895 1
+ 1 17573
+ 122 17897
+ 5 17575
+ 137 17899
= 17900 1
+ 122 17573
+ 1 17902
+ 137 17575
+ 5 17904
= 17905 8
+ 137 25
= 17907 17483
spec 12025 5 12026
spec 17908 413 17909
refl 17903
law 17911
subst 17906 17902 17836 17910 17912
spec 6637 17573 12033
subst 17901 17903 17837 17913 17914
+ 413 13
+ 122 17916
+ 698 11585
+ 137 17918
= 17919 138
= 17918 1
+ 1 661
+ 5 11420
= 17923 8
refl 17922
law 17925
subst 17924 661 17573 17673 17926
spec 6614 5 17866
subst 17921 17922 17897 17927 17928
refl 17917
law 17930
subst 17920 17916 17897 17929 17931
+ 17894 1
+ 137 3289
= 17933 17934
= 4641 12022
all 17936
spec 23 122 1752
spec 17937 413 17938
spec 17935 13 17939
subst 17896 17917 17898 17932 17940
subst 17896 17898 17837 17915 17941
+ 6627 8
+ 17894 18
= 17944 17933
refl 17943
law 17946
subst 17945 8 13 11827 17947
+ 1 18
= 17831 17949
refl 17828
law 17951
subst 17950 6588 6627 17857 17952
subst 17835 17943 17893 17948 17953
subst 17835 17893 17837 17942 17954
subst 17835 17837 17838 17892 17955
subst 17834 123 17 17564 17956
subst 17832 661 137 17554 17957
mp 17829 17830 17958
intro 17959
mp 17827 1752 17960
intro 17961
gen 17962
mp 126 1752 17963
intro 17964
dne 17965
mp 17822 1752 17966
intro 17967
gen 17968
mp 141 1752 17969
intro 17970
dne 17971
intro 17972
intro 17973
gen 17974
gen 17975
gen 17976
gen 17977
mp 155 17817 17978
intro 17979
= 6635 17
spec 16978 8 1752
+ 413 18
= 17983 1
= 17983 13
= 1 9022
subst 17986 3679 122 1752 9156
refl 122
law 17988
subst 3267 122 3679 17987 17989
+ 1 17497
+ 9022 5
= 1 17992
= 17992 1
+ 9337 5
= 17995 1
+ 5 4705
spec 32 137 11885
+ 17 661
= 17999 25
spec 6604 1 6605
refl 6636
law 18002
subst 18000 138 4705 18001 18003
+ 9337 1
+ 17 2026
= 18005 18006
spec 11533 137 11534
spec 18007 1 18008
subst 17996 6636 17997 18004 18009
subst 17996 17997 17991 17998 18010
= 17992 13
spec 6604 5 6605
refl 4630
law 18014
subst 18012 3679 17497 18013 18015
subst 17994 17506 17991 18011 18016
subst 17993 4630 17991 18017 18015
+ 137 13
+ 413 11585
= 18020 1
+ 5 9022
= 18022 8
refl 17885
law 18024
subst 18023 3679 17497 18013 18025
spec 6615 1 6616
spec 12024 5 18027
subst 18021 17885 17991 18026 18028
= 17983 2026
refl 6635
law 18031
subst 18030 8 13 11827 18032
subst 17984 18019 17991 18029 18033
subst 17984 17991 4630 18018 18034
subst 17985 3679 122 17990 18035
subst 17984 123 17 17564 18036
mp 17981 17982 18037
intro 18038
mp 16980 1752 18039
intro 18040
gen 18041
mp 126 1752 18042
intro 18043
dne 18044
mp 11090 1752 18045
intro 18046
gen 18047
mp 126 1752 18048
intro 18049
dne 18050
intro 18051
intro 18052
gen 18053
gen 18054
gen 18055
mp 136 17980 18056
intro 18057
= 14158 1
spec 116 0 1752
= 3888 1
subst 18061 5 1 1752 14162
mp 18059 18060 18062
intro 18063
intro 18064
gen 18065
gen 18066
mp 121 18058 18067
intro 18068
= 3853 203
spec 110 51 1752
= 1 6
subst 18072 203 291 14200 17294
subst 14186 291 203 18073 14184
mp 18070 18071 18074
intro 18075
gen 18076
mp 113 18069 18077
intro 18078
spec 105 1 1752
spec 3 1 1752
mp 3 18080 18081
intro 18082
gen 18083
mp 108 18079 18084
intro 18085
= 3650 1
spec 100 0 1752
mp 18087 18088 14190
intro 18089
gen 18090
mp 103 18086 18091
intro 18092
* 1 0
= 18094 0
spec 95 0 1752
mul0 1
law 18097
mp 18095 18096 18098
intro 18099
gen 18100
mp 98 18093 18101
intro 18102
spec 90 1 1752
mp 56 18104 5161
intro 18105
gen 18106
mp 93 18103 18107
intro 18108
* 69 203
* 5 203
* 17 18111
= 18110 18112
imp 84 18113
all 18114
* 59 0
* 5 18094
= 18116 18117
ind 84
* 69 0
= 18120 1
* 5 0
= 16908 70
= 1 18122
refl 18094
law 18125
subst 18124 18094 0 18098 18126
refl 18122
law 18128
subst 18123 0 18094 18127 18129
= 1 16908
mul0 5
law 18132
subst 18131 18122 0 18133 18129
subst 5482 18122 18117 18130 18134
mul0 59
law 18136
subst 18121 0 18117 18135 18137
mp 18118 18119 18138
* 543 6
= 18140 1
+ 82 69
* 543 5
+ 18143 543
= 18144 1
+ 83 69
+ 14854 543
= 18147 1
+ 59 5
* 17 18149
+ 69 17
* 122 18151
= 18152 336
* 17 6
= 1 18154
mulS 5 1
law 18156
refl 18111
law 18158
subst 18155 18111 18149 18157 18159
refl 18150
law 18161
subst 18153 18149 18111 18160 18162
= 1 18152
+ 69 1
* 122 18165
+ 14854 336
= 18166 18167
spec 12450 59 12451
spec 18168 5 18169
subst 18164 18150 18146 18170 18162
subst 18148 18150 18112 18163 18171
= 18144 13940
refl 18142
law 18174
subst 18173 82 83 1752 18175
subst 18145 18146 18112 18172 18176
mulS 69 1
law 18178
subst 18141 18142 18112 18177 18179
intro 18180
gen 18181
mp 18115 18139 18182
gen 18183
gen 18184
mp 87 18109 18185
intro 18186
* 4594 5
= 18188 1
* 1 18
* 5 4594
= 18191 1
+ 7878 64
+ 12234 12257
= 18194 1
+ 70 64
+ 158 12257
= 18197 16868
spec 66 1 1752
spec 65 5 18199
refl 18196
law 18201
subst 18198 64 59 18200 18202
+ 1 12257
= 18194 18204
spec 65 17 18199
refl 18193
law 18207
subst 18205 7878 70 18206 18208
subst 18195 18196 77 18203 18209
* 5 123
+ 12234 59
= 18211 18212
spec 73 17 11680
spec 18213 5 18214
subst 18192 18193 77 18210 18215
* 4594 1
* 1 4594
= 18217 18218
spec 66 18 1752
spec 18219 1 18220
subst 18189 18190 77 18216 18221
gen 18222
gen 18223
gen 18224
mp 81 18187 18225
intro 18226
* 17 17318
* 17 203
+ 69 18229
= 18228 18230
imp 72 18231
all 18232
* 5 3650
+ 59 18122
= 18234 18235
ind 72
* 17 14158
= 18238 1
= 69 1
+ 59 0
+ 69 0
= 18242 18165
refl 18241
law 18244
subst 18243 0 18122 18134 18245
= 1 18242
add0 59
law 18248
subst 18247 18241 59 18249 18245
subst 18240 18241 18235 18246 18250
= 18238 70
refl 18234
law 18253
subst 18252 3650 1 14190 18254
subst 18239 59 18235 18251 18255
mp 18236 18237 18256
* 122 17332
= 18258 1
* 17 9
s 18
* 122 18261
= 18262 1
+ 68 17
* 122 18
+ 18265 122
= 18266 1
+ 71 17
+ 543 158
+ 18269 122
= 18270 1
+ 70 17
+ 69 18272
+ 158 122
+ 543 18274
+ 543 1
= 18275 18276
* 122 6
= 1 18278
mulS 17 1
law 18280
refl 18229
law 18282
subst 18279 18229 18272 18281 18283
refl 18273
law 18285
subst 18277 18272 18229 18284 18286
+ 18269 1
+ 543 16868
= 18288 18289
+ 6235 5
+ 18291 1
+ 6235 8
= 18292 18293
all 18294
spec 23 69 1752
spec 18295 70 18296
spec 18290 17 18297
subst 18271 18273 18230 18287 18298
= 18266 3884
refl 18264
law 18301
subst 18300 68 71 1752 18302
subst 18267 18268 18230 18299 18303
mulS 17 8
law 18305
subst 18263 18264 18230 18304 18306
= 18258 336
addS 5 1
law 18309
refl 18228
law 18311
subst 18308 17318 9 18310 18312
subst 18259 18260 18230 18307 18313
intro 18314
gen 18315
mp 18233 18257 18316
gen 18317
gen 18318
mp 75 18227 18319
intro 18320
= 18111 15713
imp 65 18322
all 18323
= 18094 48
ind 65
= 18122 1
subst 17011 48 0 17009 17013
subst 18327 0 48 18328 18098
mp 18325 18326 18329
= 18154 1
= 18151 1
+ 64 5
* 6 17
= 1 18334
spec 62 1 1752
spec 61 5 18336
refl 15713
law 18338
subst 18335 15713 18333 18337 18339
= 18151 42
refl 18149
law 18342
subst 18341 59 64 1752 18343
subst 18332 18333 15713 18340 18344
subst 18331 18149 15713 18345 18157
intro 18346
gen 18347
mp 18324 18330 18348
gen 18349
mp 67 18321 18350
intro 18351
* 6 203
+ 18111 203
= 18353 18354
imp 61 18355
all 18356
+ 18094 0
= 15837 18358
ind 61
= 15841 1
+ 18122 0
= 1 18362
add0 18094
law 18364
refl 18358
law 18366
subst 18363 18358 18094 18365 18367
subst 5482 18094 18358 18368 18127
subst 18361 0 18358 18369 15845
mp 18359 18360 18370
* 178 6
= 18372 1
+ 14407 178
= 18374 1
+ 60 6
+ 69 5
+ 18377 178
= 18378 1
+ 60 5
s 18380
+ 18377 17
s 18382
= 18383 1
+ 18149 1
s 18385
+ 18151 5
s 18387
= 18388 1
+ 18149 203
+ 18151 6
= 18391 17320
refl 18390
law 18393
subst 18392 18149 18111 18160 18394
= 1 18391
addS 18149 1
law 18397
subst 18396 18390 18386 18398 18394
subst 18389 18390 18354 18395 18399
= 18383 203
+ 18377 1
+ 18165 5
= 18402 18403
+ 631 1
+ 18276 5
= 18405 18406
all 18407
spec 29 59 1752
spec 18408 1 18409
spec 18404 5 18410
refl 18381
law 18412
subst 18401 18380 18385 18411 18413
subst 18384 18386 18354 18400 18414
addS 60 5
law 18416
subst 18379 18381 18354 18415 18417
= 18374 17324
subst 18419 58 60 1752 15965
subst 18375 18376 18354 18418 18420
mulS 6 1
law 18422
subst 18373 15963 18354 18421 18423
intro 18424
gen 18425
mp 18357 18371 18426
gen 18427
mp 63 18352 18428
intro 18429
* 51 203
= 18431 203
imp 56 18432
all 18433
* 51 0
= 18435 0
ind 56
mul0 51
law 18438
mp 18436 18437 18439
* 51 6
= 18441 1
+ 55 51
+ 379 51
= 18444 1
+ 55 0
s 18446
+ 379 0
s 18448
= 18449 1
s 55
= 380 203
refl 18451
law 18453
subst 18452 55 1 1752 18454
= 18449 203
add0 55
law 18457
refl 18447
law 18459
subst 18456 18446 55 18458 18460
subst 18450 18451 203 18455 18461
addS 55 0
law 18463
subst 18445 18447 203 18462 18464
mulS 51 1
law 18466
subst 18442 18443 203 18465 18467
intro 18468
gen 18469
mp 18434 18440 18470
mp 57 18430 18471
intro 18472
= 11627 1
+ 18094 1
+ 18122 5
= 18476 1
= 18476 13
refl 18475
law 18479
subst 18478 18094 0 18098 18480
subst 18477 2 1 18081 18481
mulS 1 0
law 18483
subst 18474 18475 1 18482 18484
gen 18485
mp 54 18473 18486
intro 18487
* 0 203
= 18489 0
imp 49 18490
all 18491
* 0 0
= 18493 0
ind 49
mul0 0
law 18496
mp 18494 18495 18497
* 0 6
= 18499 1
+ 48 0
+ 17010 0
= 18502 1
add0 48
law 18504
subst 18503 48 0 1752 18505
mulS 0 1
law 18507
subst 18500 18501 0 18506 18508
intro 18509
gen 18510
mp 18492 18498 18511
mp 50 18488 18512
intro 18513
= 123 25
imp 18515 7151
= 138 8
= 137 5
imp 18517 18518
all 18519
spec 40 17 1752
spec 18520 5 18521
spec 18516 1 18522
= 145 1
= 17380 1
spec 14 5 14183
subst 18525 13 8 18526 1752
subst 18524 42 8 18527 17416
mp 36 18523 18528
intro 18529
gen 18530
gen 18531
gen 18532
mp 47 18514 18533
intro 18534
+ 17 203
= 18536 17318
imp 18537 37
imp 38 18538
all 18539
= 14158 3650
imp 18541 114
ind 38
subst 18061 3650 1 14190 1752
subst 5007 14158 1 18544 17337
intro 18545
mp 18542 18543 18546
= 17375 9
inj 25 8
law 18549
+ 122 6
= 18551 1
subst 18552 17318 9 18310 1752
= 1 18551
addS 17 1
law 18555
refl 18536
law 18557
subst 18554 18536 17375 18556 18558
subst 17378 18536 9 18553 18559
mp 18548 18550 18560
mp 36 1752 18561
intro 18562
intro 18563
gen 18564
mp 18540 18547 18565
gen 18566
gen 18567
mp 41 18535 18568
intro 18569
+ 122 18
= 18571 1
+ 4594 5
= 18573 1
+ 11585 1
+ 4695 1
= 18576 12301
spec 11533 17 11534
spec 18577 1 18578
= 18573 13
spec 3885 5 3886
refl 19
law 18582
subst 18580 18 11585 18581 18583
subst 18574 18575 31 18579 18584
= 1 18573
+ 4594 1
= 18587 12300
spec 6655 5 6656
spec 18588 1 18589
subst 18586 19 20 18590 18583
subst 18572 19 31 18585 18591
gen 18592
gen 18593
gen 18594
mp 35 18570 18595
intro 18596
+ 17 13
+ 145 17
= 1 18599
spec 6655 1 6656
spec 11532 5 18601
refl 26
law 18603
subst 18600 26 18598 18602 18604
= 18571 123
refl 20
law 18607
subst 18606 8 13 11827 18608
subst 18572 18598 26 18605 18609
subst 18574 20 26 18610 18590
gen 18611
gen 18612
gen 18613
mp 30 18597 18614
intro 18615
+ 18 203
+ 17 17318
= 18617 18618
imp 21 18619
all 18620
+ 8 0
+ 5 3650
= 18622 18623
ind 21
+ 18 0
= 18626 1
= 18 25
= 1 14158
refl 3650
law 18630
subst 18629 3650 1 14190 18631
refl 8
law 18633
subst 18628 1 3650 18632 18634
add0 8
law 18636
subst 18627 8 18623 18635 18637
mp 18624 18625 18638
+ 4594 6
= 18640 1
s 19
s 18573
= 18643 1
s 20
s 18571
= 18646 1
+ 17 9
+ 122 18261
= 18649 123
= 1 17332
subst 18651 17318 9 18310 17348
refl 18648
law 18653
subst 18650 9 17318 18652 18654
= 1 18649
addS 17 8
law 18657
subst 18656 18648 18645 18658 18654
subst 18647 18648 18618 18655 18659
= 18643 203
refl 18642
law 18662
subst 18661 19 20 1752 18663
subst 18644 18645 18618 18660 18664
addS 18 1
law 18666
subst 18641 18642 18618 18665 18667
intro 18668
gen 18669
mp 18621 18639 18670
gen 18671
gen 18672
mp 24 18616 18673
intro 18674
= 17318 14130
imp 14 18676
all 18677
= 3650 2
ind 14
= 1 4631
refl 2
law 18682
subst 18681 2 1 18081 18683
subst 18059 1 2 18684 14190
mp 18679 18680 18685
= 18261 1
s 13
= 1 14133
spec 11 1 1752
spec 10 5 18690
subst 18689 14130 18688 18691 14202
= 18261 203
refl 9
law 18694
subst 18693 8 13 1752 18695
subst 18687 18688 14130 18692 18696
subst 17333 9 14130 18697 18310
intro 18698
gen 18699
mp 18678 18686 18700
gen 18701
mp 16 18675 18702
intro 18703
+ 6 203
s 17318
= 18705 18706
imp 10 18707
all 18708
+ 203 0
= 18710 14187
ind 10
+ 6 0
= 18713 1
subst 17271 1 3650 18632 17294
add0 203
law 18716
subst 18714 203 14187 18715 18717
mp 18711 18712 18718
+ 178 6
= 18720 1
s 7
s 14136
= 18723 1
s 9
s 18261
= 18726 203
refl 18725
law 18728
subst 18727 9 17318 18652 18729
= 18723 203
refl 18722
law 18732
subst 18731 7 9 1752 18733
subst 18724 18725 18706 18730 18734
addS 6 1
law 18736
subst 18721 18722 18706 18735 18737
intro 18738
gen 18739
mp 18709 18719 18740
gen 18741
mp 12 18704 18742
intro 18743
+ 0 203
= 18745 203
imp 3 18746
all 18747
+ 0 0
= 18749 0
ind 3
add0 0
law 18752
mp 18750 18751 18753
+ 0 6
= 18755 1
s 2
s 4631
= 18758 203
refl 18757
law 18760
subst 18759 2 1 1752 18761
addS 0 1
law 18763
subst 18756 18757 203 18762 18764
intro 18765
gen 18766
mp 18748 18754 18767
mp 4 18744 18768"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((n1 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((∀ n8 : Nat, ((((n1 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((n1 = 0) → (n10 = ((n9 * n9) + n2))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n1) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → (((∀ n11 : Nat, ((((n1 * n11) + n10) = ((n9 * n9) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 + (Nat.succ 0)) = n2) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((((∀ n6 : Nat, (((n3 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((n3 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n3) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((n3 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n3 = 0) → (n11 = ((n10 * n10) + n4))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n3) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n3) → False)) → False) → (((∀ n12 : Nat, ((((n3 * n12) + n11) = ((n10 * n10) + n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = (Nat.succ 0)) → (n5 = (Nat.succ 0))) → ((((n3 = (Nat.succ 0)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n5) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n5) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n5 * n15)) = (n13 + (n5 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n5 * n15)) = (n14 + (n5 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n2) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n5) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n5) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n5 * n16)) = (n14 + (n5 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n5 * n16)) = (n15 + (n5 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n6) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n6) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n0)) → ((∃ n5 : Nat, ((n0 * n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n1 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) ∧ (∃ n8 : Nat, (((n1 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((((n1 = 0) → (n10 = ((n9 * n9) + n2))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n1)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n1)) ∧ (∃ n11 : Nat, (((n1 * n11) + n10) = ((n9 * n9) + n2)))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) + 0)))))))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ 0)) * n4))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) + 0)))))))))))) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)))))))))))) → False) → (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)))))))))))) → False))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n1)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ n0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n7))) + n2)))))))) → (((n3 + (Nat.succ 0)) = n2) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) → (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = (Nat.succ (Nat.succ 0)))) → (n4 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n3 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n3)) ∧ (∃ n9 : Nat, (((n3 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (∃ n11 : Nat, ((((n3 = 0) → (n11 = ((n10 * n10) + n4))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n3)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n3)) ∧ (∃ n12 : Nat, (((n3 * n12) + n11) = ((n10 * n10) + n4)))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + 0)))))))))) → ((((n3 = (Nat.succ 0)) → (n5 = (Nat.succ 0))) ∧ (((n3 = (Nat.succ 0)) → False) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) ∧ ((∃ n6 : Nat, ((n5 * n6) = n3)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n5)) → ((∃ n7 : Nat, ((n6 * n7) = n3)) → False)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n5))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n5 * n15)) = (n13 + (n5 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n5 * n15)) = (n14 + (n5 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n2) * n7))) + (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + 0)))))))))))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n5)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n5))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n5 * n16)) = (n14 + (n5 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n5 * n16)) = (n15 + (n5 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n6) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n6) * n8))) + (Nat.succ 0))))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + 0)))))))))))) → False))))))))))))))))))) :=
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
