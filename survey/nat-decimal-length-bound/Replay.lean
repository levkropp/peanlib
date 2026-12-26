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
  peanis_table% "v n4
v n3
* 0 1
v n2
+ 2 3
v n1
= 4 5
s 3
v n0
+ 7 8
v n5
* 10 5
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 0
+ 17 8
= 18 5
imp 19 13
all 20
imp 21 13
imp 16 22
imp 6 23
all 24
all 25
all 26
all 27
all 28"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 1 0
imp 156 76
s 1
= 5 158
imp 159 76
all 160
imp 161 76
imp 157 162
all 163
imp 90 76
= 8 17
imp 166 76
all 167
imp 168 76
imp 165 169
all 170
all 171
imp 86 76
= 142 5
imp 174 76
all 175
imp 176 76
imp 173 177
imp 90 178
all 179
all 180
= 7 17
imp 182 76
all 183
imp 184 76
imp 165 185
all 186
all 187
s 130
+ 189 1
= 190 62
imp 191 76
all 192
imp 193 76
s 94
+ 195 1
= 196 17
imp 197 76
all 198
imp 199 76
imp 194 200
all 201
all 202
all 203
v n5
* 109 205
s 206
+ 207 1
* 5 205
= 208 209
imp 210 76
all 211
imp 212 76
* 205 5
s 214
+ 215 1
= 216 62
imp 217 76
all 218
imp 219 76
s 205
+ 221 1
= 222 17
imp 223 76
all 224
imp 225 76
imp 220 226
v n6
* 228 5
s 229
+ 230 1
= 231 62
imp 232 76
all 233
imp 234 76
s 228
+ 236 1
= 237 17
imp 238 76
all 239
imp 240 76
imp 235 241
all 242
hyp
spec 203 94 244
spec 243 1 245
spec 227 109 246
* 205 228
s 248
+ 249 1
= 250 5
imp 251 76
all 252
imp 253 76
* 109 1
* 1 109
* 205 1
* 1 205
= 257 258
spec 59 109 244
spec 259 1 260
= 142 214
imp 262 76
all 263
imp 264 76
= 208 141
imp 266 76
all 267
imp 268 76
= 250 195
imp 270 76
all 271
imp 272 76
= 196 5
imp 274 76
all 275
imp 276 76
imp 277 254
imp 273 278
v n7
* 228 280
s 281
+ 282 1
= 283 17
imp 284 76
all 285
imp 286 76
= 283 5
imp 288 76
all 289
imp 290 76
imp 90 291
imp 287 292
all 293
* 94 109
s 295
spec 107 296 244
spec 294 6 297
spec 279 255 298
+ 206 1
= 300 17
imp 301 76
all 302
imp 303 76
+ 248 1
= 305 5
imp 306 76
all 307
imp 308 76
= 250 6
imp 310 76
all 311
imp 312 76
imp 309 313
spec 148 295 244
spec 314 5 315
* 205 109
+ 317 0
+ 318 1
= 319 17
imp 320 76
all 321
imp 322 76
= 300 318
imp 324 76
all 325
imp 326 76
* 228 205
+ 328 0
= 305 329
imp 330 76
all 331
imp 332 76
+ 329 1
= 334 5
imp 335 76
all 336
imp 337 76
imp 338 309
imp 333 339
+ 281 1
= 341 17
imp 342 76
all 343
imp 344 76
= 341 5
imp 346 76
all 347
imp 348 76
imp 90 349
imp 345 350
all 351
* 109 94
+ 353 0
spec 107 295 244
spec 352 354 355
spec 340 5 356
= 295 354
= 206 1
imp 359 309
spec 92 295 244
spec 360 354 361
= 1 318
= 318 1
+ 295 0
add0 295
law 366
+ 1 0
= 318 368
spec 259 94 260
refl 354
law 371
subst 369 353 295 370 372
subst 364 365 295 367 373
subst 363 354 295 374 372
mp 358 362 375
mp 327 357 376
+ 317 94
+ 378 1
= 379 17
imp 380 76
all 381
imp 382 76
= 319 378
imp 384 76
all 385
imp 386 76
+ 328 109
= 334 388
imp 389 76
all 390
imp 391 76
+ 388 1
= 393 5
imp 394 76
all 395
imp 396 76
imp 397 338
imp 392 398
* 280 228
+ 400 0
+ 401 1
= 402 17
imp 403 76
all 404
imp 405 76
= 402 5
imp 407 76
all 408
imp 409 76
imp 90 410
imp 406 411
all 412
+ 353 17
spec 107 354 244
spec 413 414 415
spec 399 5 416
= 2 94
imp 418 76
all 419
imp 420 76
+ 317 1
= 422 317
imp 423 76
all 424
imp 425 76
+ 328 1
= 427 328
imp 428 76
all 429
imp 430 76
+ 328 5
= 334 432
imp 433 76
all 434
imp 435 76
imp 84 436
imp 431 437
+ 400 1
= 439 400
imp 440 76
all 441
imp 442 76
+ 400 17
+ 444 1
+ 400 5
= 445 446
imp 447 76
all 448
imp 449 76
imp 90 450
imp 443 451
all 452
v n8
* 454 280
+ 455 1
= 456 94
imp 457 76
all 458
imp 459 76
+ 455 17
+ 461 1
= 462 117
imp 463 76
all 464
imp 465 76
imp 90 466
imp 460 467
all 468
all 469
spec 126 353 244
spec 470 353 471
spec 453 0 472
spec 438 17 473
spec 79 353 244
mp 426 474 475
spec 84 17 244
mp 421 476 477
mp 387 417 478
= 414 5
= 378 1
imp 481 397
spec 92 414 244
spec 482 5 483
mp 480 484 244
mp 383 479 485
mp 323 377 486
mp 304 316 487
mp 269 299 488
mp 265 489 244
subst 254 255 256 261 490
mp 213 247 491
intro 492
intro 493
gen 494
gen 495
gen 496
gen 497
gen 498
intro 499
= 25 94
imp 501 76
all 502
imp 503 76
imp 504 76
imp 103 76
= 7 94
imp 507 76
all 508
imp 509 76
imp 506 510
spec 187 5 244
spec 511 17 512
= 190 130
imp 514 76
all 515
imp 516 76
spec 154 63 244
+ 62 1
= 519 130
imp 520 76
all 521
imp 522 76
s 128
+ 524 1
* 94 17
= 525 526
imp 527 76
all 528
imp 529 76
+ 526 1
= 531 5
imp 532 76
all 533
imp 534 76
= 525 5
imp 536 76
all 537
imp 538 76
imp 535 539
imp 530 540
* 205 94
s 542
+ 543 1
= 544 17
imp 545 76
all 546
imp 547 76
= 544 5
imp 549 76
all 550
imp 551 76
imp 90 552
imp 548 553
all 554
s 63
spec 107 556 244
spec 555 52 557
spec 541 63 558
mp 194 559 244
= 95 109
imp 561 76
all 562
imp 563 76
* 109 5
= 531 565
imp 566 76
all 567
imp 568 76
imp 90 569
imp 564 570
= 110 205
imp 572 76
all 573
imp 574 76
= 129 214
imp 576 76
all 577
imp 578 76
imp 90 579
imp 575 580
all 581
+ 205 1
= 583 94
imp 584 76
all 585
imp 586 76
* 205 17
+ 588 1
= 589 130
imp 590 76
all 591
imp 592 76
imp 90 593
imp 587 594
all 595
all 596
spec 139 5 244
spec 597 17 598
spec 582 1 599
spec 571 1 600
mp 504 601 244
spec 79 1 244
mp 79 602 603
mp 523 560 604
mp 517 518 605
intro 606
mp 505 513 607
intro 608
gen 609
gen 610
gen 611
mp 204 500 612
intro 613
= 1 5
imp 615 76
spec 180 1 244
spec 179 5 617
= 8 94
imp 619 76
all 620
imp 621 76
imp 506 622
spec 171 5 244
spec 623 1 624
mp 165 625 244
mp 169 618 626
= 17 1
imp 628 103
spec 92 5 244
spec 629 1 630
refl 1
law 632
subst 615 1 5 244 633
mp 86 631 634
mp 90 244 635
intro 636
mp 616 627 637
intro 638
gen 639
gen 640
mp 188 614 641
intro 642
spec 163 1 244
mp 157 644 244
s 109
+ 646 1
= 647 94
imp 648 76
all 649
imp 650 76
spec 649 1 244
+ 646 5
= 653 1
= 1 94
= 1 115
refl 117
law 657
subst 656 117 17 244 658
refl 17
law 660
subst 655 17 117 659 661
= 653 110
= 1 17
refl 5
law 665
subst 664 5 158 244 666
s 0
+ 1 94
+ 668 669
+ 94 158
+ 109 6
= 1 672
= 672 1
+ 668 1
+ 94 675
+ 668 5
+ 109 677
= 678 1
+ 668 95
+ 109 5
+ 668 681
= 682 675
+ 1 109
= 110 684
spec 15 94 244
spec 685 1 686
refl 680
law 688
subst 683 95 669 687 689
+ 109 675
+ 668 110
= 691 692
+ 205 8
+ 5 583
= 694 695
all 696
spec 34 94 244
spec 697 668 698
spec 693 1 699
subst 679 680 670 690 700
= 672 110
= 6 1
+ 1 668
spec 15 1 244
spec 14 668 705
+ 5 668
= 1 707
= 707 1
s 368
+ 5 0
s 711
= 712 158
add0 1
law 714
refl 710
law 716
subst 713 368 1 715 717
addS 1 0
law 719
subst 709 710 158 718 720
refl 704
law 722
subst 708 704 158 721 723
subst 703 704 675 706 724
refl 671
law 726
subst 702 158 675 725 727
subst 674 676 670 701 728
subst 673 671 670 729 727
+ 668 94
+ 731 1
+ 668 109
+ 733 5
= 734 1
+ 733 1
= 736 692
+ 677 1
+ 668 8
= 738 739
all 740
spec 23 668 244
spec 741 94 742
spec 737 1 743
subst 735 680 670 690 744
= 653 13
= 646 1
+ 94 668
spec 685 668 686
+ 109 668
= 1 750
= 750 1
+ 94 0
s 753
+ 109 0
s 755
= 756 158
add0 94
law 758
refl 754
law 760
subst 757 753 94 759 761
addS 94 0
law 763
subst 752 754 195 762 764
refl 748
law 766
subst 751 748 195 765 767
subst 747 748 731 749 768
refl 196
law 770
subst 746 195 731 769 771
subst 654 732 670 745 772
subst 654 670 671 730 773
subst 663 158 5 667 774
subst 654 117 17 662 775
mp 197 652 776
intro 777
mp 651 244 778
intro 779
gen 780
mp 161 645 781
intro 782
dne 783
mp 200 244 784
intro 785
= 94 1
= 94 95
subst 615 1 0 244 633
= 1 753
+ 17 0
add0 17
law 792
refl 791
law 794
subst 790 791 17 793 795
subst 788 0 1 789 796
subst 787 25 5 244 797
mp 37 244 798
intro 799
dne 800
mp 200 244 801
intro 802
mp 157 786 803
intro 804
dne 805
mp 200 244 806
intro 807
gen 808
mp 89 244 809
intro 810
dne 811
intro 812
intro 813
gen 814
gen 815
mp 181 643 816
intro 817
imp 177 76
= 8 141
imp 820 76
all 821
imp 822 76
imp 819 823
all 824
imp 171 825
all 826
imp 84 76
= 8 0
imp 829 76
all 830
imp 831 76
imp 828 832
all 833
ind 171
spec 84 1 244
mp 84 244 836
intro 837
dne 838
intro 839
gen 840
mp 834 835 841
= 25 195
imp 843 76
all 844
imp 845 76
= 8 646
imp 847 76
all 848
imp 849 76
spec 148 1 244
spec 147 17 851
= 110 5
imp 853 76
all 854
imp 855 76
imp 856 76
= 8 109
imp 858 76
all 859
imp 860 76
imp 857 861
spec 862 1 244
= 647 5
imp 864 76
all 865
imp 866 76
= 647 6
imp 868 76
all 869
imp 870 76
imp 856 871
spec 148 17 244
spec 872 1 873
mp 103 874 244
subst 867 158 5 667 875
mp 200 244 876
intro 877
mp 506 863 878
mp 622 852 879
subst 850 158 5 667 880
mp 846 244 881
intro 882
gen 883
mp 161 645 884
intro 885
dne 886
mp 823 244 887
intro 888
= 8 195
imp 890 76
all 891
imp 892 76
spec 84 6 244
subst 893 0 1 789 894
mp 823 244 895
intro 896
mp 157 889 897
intro 898
dne 899
intro 900
gen 901
intro 902
gen 903
mp 827 842 904
mp 172 818 905
intro 906
= 158 0
imp 908 76
= 6 158
imp 910 76
all 911
imp 912 76
imp 909 913
imp 163 914
all 915
= 0 0
imp 917 76
= 0 158
imp 919 76
all 920
imp 921 76
imp 918 922
ind 163
refl 0
law 925
mp 917 244 926
intro 927
dne 928
intro 929
mp 923 924 930
= 158 158
spec 911 1 244
refl 158
law 934
mp 932 933 935
intro 936
intro 937
intro 938
gen 939
mp 916 931 940
mp 164 907 941
intro 942
nz 1
law 944
+ 5 158
= 946 711
+ 1 6
= 948 368
= 6 0
imp 949 950
+ 1 141
= 952 13
= 141 5
imp 953 954
all 955
spec 46 158 244
spec 956 0 957
spec 951 5 958
+ 17 6
= 960 1
+ 141 5
= 962 1
= 1 791
add0 5
law 965
refl 711
law 967
subst 964 711 5 966 968
subst 963 5 711 969 244
+ 668 13
= 1 962
+ 668 17
+ 973 5
= 974 1
+ 668 18
= 976 675
= 25 42
spec 15 5 244
spec 978 1 979
refl 739
law 981
subst 977 8 13 980 982
+ 973 1
+ 668 25
= 984 985
spec 741 5 742
spec 986 1 987
subst 975 739 971 983 988
= 962 13
= 141 1
spec 978 668 979
+ 17 668
= 1 993
= 993 1
s 791
= 996 158
refl 712
law 998
subst 997 711 5 966 999
addS 5 0
law 1001
subst 995 712 6 1000 1002
refl 707
law 1004
subst 994 707 6 1003 1005
subst 991 707 677 992 1006
refl 7
law 1008
subst 990 6 677 1007 1009
subst 963 738 971 989 1010
subst 972 7 971 1011 1009
+ 5 675
+ 17 677
= 1014 1
+ 17 675
= 1016 985
+ 94 8
+ 5 95
= 1018 1019
all 1020
spec 34 5 244
spec 1021 668 1022
spec 1017 1 1023
subst 1015 739 971 983 1024
= 960 25
refl 946
law 1027
subst 1026 158 675 725 1028
subst 961 1013 971 1025 1029
subst 961 971 7 1012 1030
subst 961 7 711 970 1031
mp 947 959 1032
mp 908 945 1033
mp 76 244 1034
intro 1035
gen 1036
mp 152 244 1037
intro 1038
dne 1039
intro 1040
gen 1041
mp 155 943 1042
intro 1043
= 196 141
imp 1045 76
all 1046
imp 1047 76
spec 1046 1 244
+ 195 5
= 1050 158
= 1 117
refl 25
law 1053
subst 1052 25 5 244 1054
subst 664 5 25 1055 666
= 1050 1
+ 668 42
s 25
s 117
= 1 1060
= 1060 1
+ 42 668
+ 5 94
+ 1064 668
= 1065 1
+ 1 973
= 1013 739
spec 34 1 244
spec 33 668 1069
spec 1068 17 1070
+ 1 993
+ 5 748
= 1073 8
= 95 669
spec 15 17 244
spec 1075 668 1076
refl 1072
law 1078
subst 1074 993 973 1077 1079
+ 1064 1
= 1081 1019
spec 23 1 244
spec 22 17 1083
spec 1082 668 1084
subst 1066 1072 1067 1080 1085
subst 1066 1067 1058 1071 1086
s 42
= 1 1065
+ 42 0
s 1090
+ 1064 0
s 1092
= 1093 158
add0 42
law 1095
refl 1091
law 1097
subst 1094 1090 42 1096 1098
addS 42 0
law 1100
subst 1066 1091 1088 1099 1101
refl 1063
law 1103
subst 1089 1063 1088 1102 1104
= 1060 158
spec 1075 1 1076
refl 1059
law 1108
subst 1106 25 42 1107 1109
subst 1062 1088 1063 1105 1110
subst 1062 1063 1058 1087 1111
subst 1061 1059 1058 1112 1109
+ 731 5
= 1114 1
+ 668 117
= 1116 675
refl 985
law 1118
subst 1117 25 42 1107 1119
= 732 680
spec 741 17 742
spec 1121 1 1122
subst 1115 985 1058 1120 1123
= 1050 13
= 195 1
= 1 748
= 748 1
= 754 158
refl 996
law 1130
subst 1129 791 17 793 1131
addS 17 0
law 1133
subst 1128 996 141 1132 1134
refl 993
law 1136
subst 1127 993 141 1135 1137
subst 1126 993 973 1077 1138
refl 142
law 1140
subst 1125 141 973 1139 1141
subst 1057 984 1058 1124 1142
subst 1057 1058 1059 1113 1143
subst 1051 25 5 1056 1144
mp 143 1049 1145
intro 1146
mp 1048 244 1147
intro 1148
gen 1149
mp 89 244 1150
intro 1151
dne 1152
intro 1153
gen 1154
gen 1155
mp 149 1044 1156
intro 1157
+ 542 1
= 1159 128
imp 1160 76
all 1161
imp 1162 76
* 228 109
+ 1164 1
= 1165 542
imp 1166 76
all 1167
imp 1168 76
* 5 94
+ 1170 255
+ 542 1171
= 1172 128
spec 1167 1171 244
* 17 109
+ 1175 57
+ 1164 1176
* 1 94
= 1177 1178
+ 205 5
= 1 205
+ 228 17
= 1 1182
refl 1180
law 1184
subst 1183 1180 109 244 1185
refl 109
law 1187
subst 1181 109 1180 1186 1188
* 1182 5
+ 1175 1190
+ 1164 1191
* 1182 1
= 1192 1193
= 1 681
refl 95
law 1196
subst 1195 95 17 244 1197
subst 655 17 95 1198 661
= 1192 1
* 94 205
+ 1170 1201
+ 258 1202
+ 57 1203
* 1180 95
* 1182 681
= 1 1206
= 1206 1
+ 5 205
* 1209 669
+ 17 228
+ 5 109
* 1211 1212
= 1213 1
+ 57 1170
+ 258 1201
+ 1215 1216
* 5 17
+ 1218 1175
* 5 228
* 109 228
+ 1220 1221
+ 1219 1222
= 1223 1
+ 1170 1216
+ 57 1225
+ 1175 1222
+ 1218 1227
+ 1218 1
= 1228 1229
+ 1220 1
+ 1175 1231
+ 1175 1
+ 1220 1233
= 1232 1234
+ 1201 8
+ 1201 1
+ 5 1237
= 1236 1238
all 1239
spec 34 1170 244
spec 1240 258 1241
spec 1235 1201 1242
refl 1226
law 1244
subst 1230 1225 1203 1243 1245
+ 1219 1
+ 1218 1233
= 1247 1248
* 17 94
+ 1250 5
+ 1251 1
+ 1250 8
= 1252 1253
all 1254
spec 23 57 244
spec 1255 1170 1256
spec 1249 1216 1257
subst 1224 1226 1204 1246 1258
* 5 669
* 205 669
+ 1260 1261
* 17 1212
* 228 1212
+ 1263 1264
= 1265 1
+ 1215 1261
+ 1219 1264
= 1268 1247
= 1264 1
+ 257 542
+ 229 1164
= 1272 1
+ 258 542
+ 1220 1164
= 1275 1231
* 228 1
* 1 228
= 1277 1278
spec 59 205 244
spec 1279 94 1280
refl 1274
law 1282
subst 1276 542 1201 1281 1283
+ 1 1164
= 1272 1285
spec 1279 1 1280
refl 1271
law 1288
subst 1286 257 258 1287 1289
subst 1273 1274 1216 1284 1290
* 228 8
+ 229 1277
= 1292 1293
* 280 8
* 280 5
* 280 1
+ 1296 1297
= 1295 1298
all 1299
spec 67 205 244
spec 1300 1 1301
spec 1294 94 1302
subst 1270 1271 1216 1291 1303
refl 1267
law 1305
subst 1269 1261 1216 1304 1306
+ 1 1264
= 1265 1308
= 1263 1
+ 52 1170
+ 62 1175
+ 1 1175
= 1312 1313
* 1 17
= 63 1315
spec 59 5 244
spec 1316 1 1317
refl 1311
law 1319
subst 1314 52 57 1318 1320
* 94 8
* 94 1
+ 130 1323
= 1322 1324
all 1325
spec 67 5 244
spec 1326 1 1327
spec 65 94 1328
subst 1310 1311 1215 1321 1329
refl 1262
law 1331
subst 1309 1260 1215 1330 1332
subst 1266 1267 1217 1307 1333
* 1211 1
+ 63 1277
= 1335 1336
* 117 1
+ 1323 52
= 1338 1339
all 1340
spec 73 5 244
spec 1341 205 1342
spec 1337 669 1343
subst 1214 1262 1217 1334 1344
subst 1214 1217 1204 1259 1345
* 1209 95
* 1211 681
= 1348 1335
refl 1347
law 1350
subst 1349 95 669 687 1351
* 1 681
= 1206 1353
+ 228 1
+ 1 228
= 1355 1356
spec 15 205 244
spec 1357 5 1358
refl 1205
law 1360
subst 1354 1180 1209 1359 1361
subst 1208 1347 1210 1352 1362
subst 1208 1210 1204 1346 1363
subst 1207 1205 1204 1364 1361
+ 258 1170
+ 57 1366
+ 1201 1367
+ 1220 1175
+ 1218 1369
+ 1221 1370
= 1371 1
+ 1201 1366
+ 57 1373
+ 1221 1369
+ 1218 1375
= 1376 1229
= 1375 1
+ 1201 1170
+ 258 1379
+ 1221 1175
+ 1220 1381
= 1382 1231
+ 1221 1
+ 1 1221
= 1384 1385
spec 15 1201 244
spec 1386 1170 1387
refl 1380
law 1389
subst 1383 1379 1202 1388 1390
+ 1221 1231
+ 1220 1384
= 1392 1393
* 205 280
+ 1395 8
+ 1395 1
+ 5 1397
= 1396 1398
all 1399
spec 34 1201 244
spec 1400 258 1401
spec 1394 1170 1402
subst 1378 1380 1203 1391 1403
refl 1374
law 1405
subst 1377 1373 1203 1404 1406
+ 1221 1229
+ 1218 1384
= 1408 1409
spec 1400 57 1401
spec 1410 1366 1411
subst 1372 1374 1204 1407 1412
* 1180 1
+ 1170 1414
+ 1201 1415
+ 1221 1191
= 1417 1384
= 1191 1
+ 57 258
+ 1170 1420
+ 1218 1220
+ 1175 1422
= 1423 1
+ 1170 258
+ 57 1425
+ 1175 1220
+ 1218 1427
= 1428 1229
= 1233 1313
spec 15 1170 244
spec 1430 258 1431
refl 1426
law 1433
subst 1429 1425 1366 1432 1434
+ 1175 1229
= 1436 1248
spec 1240 57 1241
spec 1437 258 1438
subst 1424 1426 1367 1435 1439
= 1191 1233
= 1190 1
* 1209 1
* 1211 5
= 1444 1
+ 52 257
+ 62 229
= 1447 1
+ 57 257
+ 1218 229
= 1450 1229
refl 1449
law 1452
subst 1451 257 258 1287 1453
+ 1 229
= 1447 1455
refl 1446
law 1457
subst 1456 52 57 1318 1458
subst 1448 1449 1420 1454 1459
spec 1337 1 1343
subst 1445 1446 1420 1460 1461
= 1190 57
refl 1414
law 1464
subst 1463 1180 1209 1359 1465
subst 1442 1443 1420 1462 1466
refl 1415
law 1468
subst 1441 1414 1420 1467 1469
subst 1419 1421 1367 1440 1470
refl 1416
law 1472
subst 1418 1415 1367 1471 1473
+ 1 1191
= 1192 1475
+ 542 1415
refl 1477
law 1478
subst 1476 542 1201 1281 1479
subst 1200 1416 1368 1474 1480
subst 1200 1368 1204 1413 1481
subst 1200 1204 1205 1365 1482
subst 1194 95 17 1199 1483
subst 1179 1180 109 1189 1484
mp 1173 1174 1485
intro 1486
mp 1169 244 1487
intro 1488
gen 1489
mp 98 244 1490
intro 1491
dne 1492
mp 1163 244 1493
intro 1494
gen 1495
mp 113 244 1496
intro 1497
dne 1498
intro 1499
intro 1500
gen 1501
gen 1502
gen 1503
gen 1504
mp 140 1158 1505
intro 1506
+ 205 94
+ 1508 1
= 1509 115
imp 1510 76
all 1511
imp 1512 76
+ 228 109
+ 1514 1
= 1515 1508
imp 1516 76
all 1517
imp 1518 76
+ 1508 8
= 1520 115
spec 1517 8 244
+ 1514 18
= 1523 669
+ 1182 1
= 1523 1525
= 1523 1
+ 94 205
+ 5 1528
+ 1 1529
+ 1180 95
+ 1182 681
= 1 1532
= 1532 1
+ 1209 669
+ 1211 1212
= 1536 1
+ 1 1528
+ 5 1538
spec 1021 1 1022
spec 32 1528 1540
+ 205 669
+ 5 1542
+ 228 1212
+ 17 1544
= 1545 25
= 1544 1
+ 1 1508
+ 5 1514
= 1549 8
spec 1357 94 1358
refl 1548
law 1552
subst 1550 1508 1528 1551 1553
+ 228 8
+ 5 1355
= 1555 1556
+ 280 8
+ 280 1
+ 5 1559
= 1558 1560
all 1561
spec 34 205 244
spec 1562 1 1563
spec 1557 94 1564
subst 1547 1548 1538 1554 1565
refl 1543
law 1567
subst 1546 1542 1538 1566 1568
+ 1211 1
+ 17 1355
= 1570 1571
+ 117 1
= 1573 1018
all 1574
spec 23 5 244
spec 1575 205 1576
spec 1572 669 1577
subst 1537 1543 1539 1569 1578
subst 1537 1539 1530 1541 1579
+ 1209 95
+ 1211 681
= 1582 1570
refl 1581
law 1584
subst 1583 95 669 687 1585
+ 1 681
= 1532 1587
refl 1531
law 1589
subst 1588 1180 1209 1359 1590
subst 1534 1581 1535 1586 1591
subst 1534 1535 1530 1580 1592
subst 1533 1531 1530 1593 1590
+ 1528 13
+ 109 228
+ 5 17
+ 1596 1597
= 1598 1
+ 1 1209
+ 94 1600
+ 5 1211
+ 109 1602
= 1603 1
+ 94 1209
+ 1 1605
+ 109 1211
+ 5 1607
= 1608 8
+ 109 25
+ 17 110
= 1610 1611
spec 697 5 698
spec 1612 205 1613
refl 1606
law 1615
subst 1609 1605 1529 1614 1616
+ 109 8
+ 5 110
= 1618 1619
spec 697 1 698
spec 1620 1209 1621
subst 1604 1606 1530 1617 1622
+ 205 13
+ 94 1624
+ 228 1597
+ 109 1626
= 1627 110
= 1626 1
+ 1 1180
+ 5 1182
= 1631 8
refl 1630
law 1633
subst 1632 1180 1209 1359 1634
spec 1557 5 1564
subst 1629 1630 1600 1635 1636
refl 1625
law 1638
subst 1628 1624 1600 1637 1639
+ 1596 1
+ 109 1355
= 1641 1642
+ 1180 1
= 1644 694
all 1645
spec 23 94 244
spec 1646 205 1647
spec 1643 13 1648
subst 1599 1625 1601 1640 1649
subst 1599 1601 1530 1623 1650
+ 1528 8
+ 1596 18
= 1653 1641
refl 1652
law 1655
subst 1654 8 13 980 1656
+ 1 18
= 1523 1658
refl 1520
law 1660
subst 1659 1508 1528 1551 1661
subst 1527 1652 1595 1657 1662
subst 1527 1595 1530 1651 1663
subst 1527 1530 1531 1594 1664
subst 1526 95 17 1199 1665
subst 1524 1180 109 1189 1666
mp 1521 1522 1667
intro 1668
mp 1519 244 1669
intro 1670
gen 1671
mp 98 244 1672
intro 1673
dne 1674
mp 1513 244 1675
intro 1676
gen 1677
mp 113 244 1678
intro 1679
dne 1680
intro 1681
intro 1682
gen 1683
gen 1684
gen 1685
gen 1686
mp 127 1507 1687
intro 1688
= 110 17
imp 1690 76
all 1691
imp 1692 76
= 1618 17
spec 585 8 244
+ 205 18
= 1696 1
= 1696 13
= 1 109
+ 205 17
= 1 1700
refl 681
law 1702
subst 1701 681 94 244 1703
refl 94
law 1705
subst 1699 94 681 1704 1706
+ 1 1212
+ 681 1
+ 1700 5
= 1 1710
= 1710 1
+ 1212 1
+ 17 205
+ 1714 5
= 1715 1
+ 5 684
spec 32 109 1540
+ 17 1180
= 1719 25
+ 1 205
= 583 1721
spec 15 109 244
spec 1722 1 1723
refl 1619
law 1725
subst 1720 110 684 1724 1726
+ 1714 1
+ 17 583
= 1728 1729
spec 1575 109 1576
spec 1730 1 1731
subst 1716 1619 1717 1727 1732
subst 1716 1717 1708 1718 1733
= 1710 13
spec 1722 5 1723
refl 1709
law 1737
subst 1735 681 1212 1736 1738
subst 1712 1713 1708 1734 1739
subst 1711 1709 1708 1740 1738
+ 109 13
+ 205 1597
= 1743 1
+ 5 1700
= 1745 8
refl 1587
law 1747
subst 1746 681 1212 1736 1748
all 1557
spec 34 109 244
spec 1750 1 1751
spec 696 5 1752
subst 1744 1587 1708 1749 1753
= 1696 583
refl 1618
law 1756
subst 1755 8 13 980 1757
subst 1697 1742 1708 1754 1758
subst 1697 1708 1709 1741 1759
subst 1698 681 94 1707 1760
subst 1697 95 17 1199 1761
mp 1694 1695 1762
intro 1763
mp 587 244 1764
intro 1765
gen 1766
mp 98 244 1767
intro 1768
dne 1769
mp 1693 244 1770
intro 1771
gen 1772
mp 98 244 1773
intro 1774
dne 1775
intro 1776
intro 1777
gen 1778
gen 1779
gen 1780
mp 108 1689 1781
intro 1782
= 711 1
spec 88 0 244
= 791 1
subst 1786 5 1 244 966
mp 1784 1785 1787
intro 1788
intro 1789
gen 1790
gen 1791
mp 93 1783 1792
intro 1793
spec 82 1 244
spec 3 1 244
mp 3 1795 1796
intro 1797
gen 1798
mp 85 1794 1799
intro 1800
= 368 1
spec 77 0 244
mp 1802 1803 715
intro 1804
gen 1805
mp 80 1801 1806
intro 1807
+ 94 17
* 1809 5
= 1810 1
* 1 18
* 5 1809
= 1813 1
+ 1315 57
+ 1170 1218
= 1816 1
+ 63 57
+ 130 1218
+ 130 1
= 1819 1820
spec 59 1 244
spec 58 5 1822
refl 1818
law 1824
subst 1821 57 52 1823 1825
+ 1 1218
= 1816 1827
spec 58 17 1822
refl 1815
law 1830
subst 1828 1315 63 1829 1831
subst 1817 1818 70 1826 1832
* 5 95
+ 1170 52
= 1834 1835
spec 67 1 244
spec 66 17 1837
spec 1836 5 1838
subst 1814 1815 70 1833 1839
* 1809 1
* 1 1809
= 1841 1842
spec 59 18 244
spec 1843 1 1844
subst 1811 1812 70 1840 1845
gen 1846
gen 1847
gen 1848
mp 74 1808 1849
intro 1850
* 17 946
* 17 158
+ 62 1853
= 1852 1854
imp 65 1855
all 1856
* 5 368
* 5 0
+ 52 1859
= 1858 1860
ind 65
* 17 711
= 1863 1
= 62 1
+ 52 0
+ 62 0
= 1867 519
* 17 0
= 1 1869
mul0 5
law 1871
refl 1859
law 1873
subst 1870 1859 0 1872 1874
refl 1866
law 1876
subst 1868 0 1859 1875 1877
= 1 1867
add0 52
law 1880
subst 1879 1866 52 1881 1877
subst 1865 1866 1860 1878 1882
= 1863 63
refl 1858
law 1885
subst 1884 368 1 715 1886
subst 1864 52 1860 1883 1887
mp 1861 1862 1888
* 94 960
= 1890 1
* 17 9
s 18
* 94 1893
= 1894 1
+ 61 17
* 94 18
+ 1897 94
= 1898 1
+ 64 17
+ 526 130
+ 1901 94
= 1902 1
+ 63 17
+ 62 1904
+ 130 94
+ 526 1906
= 1907 531
* 94 6
= 1 1909
mulS 17 1
law 1911
refl 1853
law 1913
subst 1910 1853 1904 1912 1914
refl 1905
law 1916
subst 1908 1904 1853 1915 1917
+ 1901 1
+ 526 1820
= 1919 1920
+ 353 5
+ 1922 1
+ 353 8
= 1923 1924
all 1925
spec 23 62 244
spec 1926 63 1927
spec 1921 17 1928
subst 1903 1905 1854 1918 1929
= 1898 669
refl 1896
law 1932
subst 1931 61 64 244 1933
subst 1899 1900 1854 1930 1934
mulS 17 8
law 1936
subst 1895 1896 1854 1935 1937
= 1890 1323
addS 5 1
law 1940
refl 1852
law 1942
subst 1939 946 9 1941 1943
subst 1891 1892 1854 1938 1944
intro 1945
gen 1946
mp 1857 1889 1947
gen 1948
gen 1949
mp 68 1851 1950
intro 1951
* 5 158
* 158 5
= 1953 1954
imp 58 1955
all 1956
* 1 0
= 1958 48
ind 58
= 1859 1
* 0 5
= 1 1962
spec 49 1 244
refl 48
law 1965
subst 1963 48 0 1964 1966
mul0 1
law 1968
subst 1961 0 48 1967 1969
mp 1959 1960 1970
* 17 6
= 1972 1
+ 52 5
+ 62 17
= 1975 1
+ 57 5
* 6 17
= 1 1978
spec 55 1 244
spec 54 5 1980
refl 1954
law 1982
subst 1979 1954 1977 1981 1983
= 1975 42
refl 1974
law 1986
subst 1985 52 57 244 1987
subst 1976 1977 1954 1984 1988
mulS 5 1
law 1990
subst 1973 1974 1954 1989 1991
intro 1992
gen 1993
mp 1957 1971 1994
gen 1995
mp 60 1952 1996
intro 1997
* 6 158
+ 1953 158
= 1999 2000
imp 54 2001
all 2002
* 158 0
+ 1958 0
= 2004 2005
ind 54
* 6 0
= 2008 1
= 0 1
+ 1859 0
= 1 2011
add0 1958
law 2013
refl 2005
law 2015
subst 2012 2005 1958 2014 2016
= 1 1859
refl 1958
law 2019
subst 2018 1958 0 1969 2020
subst 2010 1958 2005 2017 2021
mul0 158
law 2023
subst 2009 0 2005 2022 2024
mp 2006 2007 2025
* 141 6
= 2027 1
+ 51 6
* 141 5
+ 2030 141
= 2031 1
+ 53 6
+ 62 5
+ 2034 141
= 2035 1
+ 53 5
s 2037
+ 2034 17
s 2039
= 2040 1
+ 1974 1
s 2042
+ 1975 5
s 2044
= 2045 1
+ 1974 158
+ 1975 6
= 2048 948
= 1 1972
refl 1953
law 2051
subst 2050 1953 1974 1991 2052
refl 2047
law 2054
subst 2049 1974 1953 2053 2055
= 1 2048
addS 1974 1
law 2058
subst 2057 2047 2043 2059 2055
subst 2046 2047 2000 2056 2060
= 2040 158
+ 2034 1
+ 519 5
= 2063 2064
+ 526 5
+ 2066 1
+ 531 5
= 2067 2068
all 2069
spec 29 52 244
spec 2070 1 2071
spec 2065 5 2072
refl 2038
law 2074
subst 2062 2037 2042 2073 2075
subst 2041 2043 2000 2061 2076
addS 53 5
law 2078
subst 2036 2038 2000 2077 2079
= 2031 952
refl 2029
law 2082
subst 2081 51 53 244 2083
subst 2032 2033 2000 2080 2084
mulS 6 1
law 2086
subst 2028 2029 2000 2085 2087
intro 2088
gen 2089
mp 2003 2026 2090
gen 2091
mp 56 1998 2092
intro 2093
* 0 158
= 2095 0
imp 49 2096
all 2097
* 0 0
= 2099 0
ind 49
mul0 0
law 2102
mp 2100 2101 2103
* 0 6
= 2105 1
+ 48 0
+ 1962 0
= 2108 1
add0 48
law 2110
subst 2109 48 0 244 2111
mulS 0 1
law 2113
subst 2106 2107 0 2112 2114
intro 2115
gen 2116
mp 2098 2104 2117
mp 50 2094 2118
intro 2119
= 95 25
= 94 17
imp 2121 2122
= 110 8
= 109 5
imp 2124 2125
all 2126
spec 40 17 244
spec 2127 5 2128
spec 2123 1 2129
= 117 1
= 1064 1
spec 14 5 705
subst 2132 13 8 2133 244
subst 2131 42 8 2134 1107
mp 36 2130 2135
intro 2136
gen 2137
gen 2138
gen 2139
mp 47 2120 2140
intro 2141
+ 17 158
= 2143 946
imp 2144 37
imp 38 2145
all 2146
= 711 368
imp 2148 86
ind 38
subst 1786 368 1 715 244
subst 628 711 1 2151 969
intro 2152
mp 2149 2150 2153
= 1059 9
inj 25 8
law 2156
+ 94 6
= 2158 1
subst 2159 946 9 1941 244
= 1 2158
addS 17 1
law 2162
refl 2143
law 2164
subst 2161 2143 1059 2163 2165
subst 1062 2143 9 2160 2166
mp 2155 2157 2167
mp 36 244 2168
intro 2169
intro 2170
gen 2171
mp 2147 2154 2172
gen 2173
gen 2174
mp 41 2142 2175
intro 2176
+ 94 18
= 2178 1
+ 1809 5
= 2180 1
+ 1597 1
+ 17 94
+ 2183 1
+ 17 95
= 2184 2185
spec 1575 17 1576
spec 2186 1 2187
= 2180 13
spec 1075 5 1076
refl 19
law 2191
subst 2189 18 1597 2190 2192
subst 2181 2182 31 2188 2193
= 1 2180
+ 1809 1
+ 94 25
= 2196 2197
= 1709 1618
all 2199
spec 23 17 244
spec 2200 5 2201
spec 2198 1 2202
subst 2195 19 20 2203 2192
subst 2179 19 31 2194 2204
gen 2205
gen 2206
gen 2207
mp 35 2177 2208
intro 2209
+ 17 13
+ 117 17
= 1 2212
spec 2200 1 2201
spec 1574 5 2214
refl 26
law 2216
subst 2213 26 2211 2215 2217
= 2178 95
refl 20
law 2220
subst 2219 8 13 980 2221
subst 2179 2211 26 2218 2222
subst 2181 20 26 2223 2203
gen 2224
gen 2225
gen 2226
mp 30 2210 2227
intro 2228
+ 18 158
+ 17 946
= 2230 2231
imp 21 2232
all 2233
+ 8 0
+ 5 368
= 2235 2236
ind 21
+ 18 0
= 2239 1
= 18 25
= 1 711
refl 368
law 2243
subst 2242 368 1 715 2244
refl 8
law 2246
subst 2241 1 368 2245 2247
add0 8
law 2249
subst 2240 8 2236 2248 2250
mp 2237 2238 2251
+ 1809 6
= 2253 1
s 19
s 2180
= 2256 1
s 20
s 2178
= 2259 1
+ 17 9
+ 94 1893
= 2262 95
= 1 960
subst 2264 946 9 1941 1028
refl 2261
law 2266
subst 2263 9 946 2265 2267
= 1 2262
addS 17 8
law 2270
subst 2269 2261 2258 2271 2267
subst 2260 2261 2231 2268 2272
= 2256 158
refl 2255
law 2275
subst 2274 19 20 244 2276
subst 2257 2258 2231 2273 2277
addS 18 1
law 2279
subst 2254 2255 2231 2278 2280
intro 2281
gen 2282
mp 2234 2252 2283
gen 2284
gen 2285
mp 24 2229 2286
intro 2287
+ 158 5
= 946 2289
imp 14 2290
all 2291
= 368 2
ind 14
+ 0 5
= 1 2295
refl 2
law 2297
subst 2296 2 1 1796 2298
subst 1784 1 2 2299 715
mp 2293 2294 2300
= 1893 1
s 13
+ 6 17
= 1 2304
spec 11 1 244
spec 10 5 2306
refl 2289
law 2308
subst 2305 2289 2303 2307 2309
= 1893 158
refl 9
law 2312
subst 2311 8 13 244 2313
subst 2302 2303 2289 2310 2314
subst 961 9 2289 2315 1941
intro 2316
gen 2317
mp 2292 2301 2318
gen 2319
mp 16 2288 2320
intro 2321
+ 6 158
s 946
= 2323 2324
imp 10 2325
all 2326
+ 158 0
= 2328 710
ind 10
+ 6 0
= 2331 1
subst 910 1 368 2245 935
add0 158
law 2334
subst 2332 158 710 2333 2335
mp 2329 2330 2336
+ 141 6
= 2338 1
s 7
s 962
= 2341 1
s 9
s 1893
= 2344 158
refl 2343
law 2346
subst 2345 9 946 2265 2347
= 2341 158
refl 2340
law 2350
subst 2349 7 9 244 2351
subst 2342 2343 2324 2348 2352
addS 6 1
law 2354
subst 2339 2340 2324 2353 2355
intro 2356
gen 2357
mp 2327 2337 2358
gen 2359
mp 12 2322 2360
intro 2361
+ 0 158
= 2363 158
imp 3 2364
all 2365
+ 0 0
= 2367 0
ind 3
add0 0
law 2370
mp 2368 2369 2371
+ 0 6
= 2373 1
s 2
s 2295
= 2376 158
refl 2375
law 2378
subst 2377 2 1 244 2379
addS 0 1
law 2381
subst 2374 2375 158 2380 2382
intro 2383
gen 2384
mp 2366 2372 2385
mp 4 2362 2386"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n1) + n2) = n3) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 * n4)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n4) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n1) + n2) = n3) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 * n4))) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n4))))))))) :=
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
