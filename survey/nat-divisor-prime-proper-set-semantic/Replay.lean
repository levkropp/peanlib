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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n0
* 0 5
v n2
= 6 7
imp 8 3
all 9
imp 10 3
imp 11 3
imp 4 12
imp 13 3
s 1
+ 15 5
= 16 0
imp 17 3
all 18
imp 19 3
+ 0 5
= 21 7
imp 22 3
all 23
imp 24 3
imp 25 12
imp 26 3
imp 27 3
imp 20 28
imp 29 3
imp 14 30
all 31
all 32
imp 30 14
all 34
all 35
s 15
+ 37 5
= 38 0
imp 39 3
all 40
imp 41 3
= 5 15
imp 43 3
= 5 0
imp 44 45
imp 11 46
all 47
imp 48 3
imp 42 49
imp 50 3
imp 30 46
imp 46 30
imp 53 3
imp 52 54
imp 55 3
all 56
imp 51 57
all 58
s 0
+ 60 5
= 61 7
imp 62 3
all 63
imp 64 3
imp 65 3
imp 30 66
imp 67 3
imp 68 43
imp 43 68
imp 70 3
imp 69 71
imp 72 3
all 73
imp 51 74
all 75
imp 74 51
imp 75 3
imp 77 78
imp 79 3
all 80
imp 30 3
imp 51 82
imp 83 3
imp 84 45
imp 45 84
imp 86 3
imp 85 87
imp 88 3
all 89
imp 51 90
all 91
imp 51 3
imp 30 93
imp 94 3
imp 84 95
imp 95 84
imp 97 3
imp 96 98
imp 99 3
all 100
all 101
v n3
= 21 103
imp 104 3
all 105
imp 106 3
= 6 103
imp 108 3
all 109
imp 110 3
imp 111 3
imp 107 112
imp 113 3
imp 114 3
imp 20 115
imp 116 3
imp 117 3
imp 51 118
imp 119 3
imp 120 12
imp 121 3
imp 122 84
imp 84 122
imp 124 3
imp 123 125
imp 126 3
all 127
imp 11 128
imp 4 129
all 130
all 131
= 21 1
imp 133 3
all 134
imp 135 3
= 6 1
imp 137 3
all 138
imp 139 3
imp 140 3
imp 136 141
imp 142 3
imp 143 3
imp 20 144
imp 145 3
imp 146 3
imp 51 147
imp 148 3
imp 149 3
all 150
= 21 15
imp 152 3
all 153
imp 154 3
= 6 15
imp 156 3
all 157
imp 158 3
imp 159 3
imp 155 160
imp 161 3
imp 162 3
imp 20 163
imp 164 3
imp 165 3
imp 51 166
imp 167 3
imp 168 3
all 169
imp 84 3
all 171
= 5 1
imp 173 3
imp 174 43
imp 172 175
imp 175 172
imp 177 3
imp 176 178
imp 179 3
all 180
imp 181 3
imp 170 182
imp 183 3
imp 184 3
imp 151 185
imp 186 3
imp 187 3
imp 132 188
imp 189 3
imp 190 3
imp 102 191
imp 192 3
imp 193 3
imp 92 194
imp 195 3
imp 196 3
imp 81 197
imp 198 3
imp 199 3
imp 76 200
imp 201 3
imp 202 3
imp 59 203
imp 204 3
imp 205 3
imp 36 206
imp 207 3
imp 208 3
imp 33 209
imp 210 3"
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
= 48 5
imp 231 89
all 232
imp 233 89
imp 234 206
all 235
+ 51 1
= 237 5
imp 238 89
all 239
imp 240 89
= 25 69
imp 242 89
all 243
imp 244 89
imp 241 245
all 246
all 247
= 70 5
imp 249 89
all 250
imp 251 89
imp 207 123
imp 252 253
all 254
all 255
= 5 0
imp 257 89
= 59 17
imp 259 89
all 260
imp 261 89
imp 262 89
imp 258 263
imp 264 89
imp 219 263
imp 266 89
imp 267 89
imp 241 268
imp 269 89
imp 265 270
all 271
all 272
imp 270 265
all 274
all 275
s 51
+ 277 1
= 278 17
imp 279 89
all 280
imp 281 89
= 59 127
imp 283 89
all 284
imp 285 89
= 1 51
imp 287 89
= 1 17
imp 288 289
imp 286 290
all 291
imp 292 89
imp 282 293
imp 294 89
= 1 5
imp 288 296
imp 262 297
imp 297 262
imp 299 89
imp 298 300
imp 301 89
imp 295 302
all 303
all 304
= 278 5
imp 306 89
all 307
imp 308 89
all 298
imp 310 89
imp 309 311
imp 312 89
imp 270 297
imp 297 270
imp 315 89
imp 314 316
imp 317 89
all 318
imp 313 319
all 320
= 7 17
imp 322 89
all 323
imp 324 89
imp 325 89
imp 270 326
imp 327 89
imp 328 287
imp 287 328
imp 330 89
imp 329 331
imp 332 89
all 333
imp 313 334
all 335
imp 334 313
imp 335 89
imp 337 338
imp 339 89
all 340
imp 270 89
imp 313 342
imp 343 89
imp 344 296
imp 296 344
imp 346 89
imp 345 347
imp 348 89
all 349
imp 313 350
all 351
imp 313 89
imp 270 353
imp 354 89
imp 344 355
imp 355 344
imp 357 89
imp 356 358
imp 359 89
all 360
all 361
* 127 1
= 363 17
imp 364 89
all 365
imp 366 89
= 363 5
imp 368 89
all 369
imp 370 89
imp 252 371
imp 367 372
all 373
all 374
all 375
= 8 127
imp 377 89
all 378
imp 379 89
imp 286 89
imp 380 381
imp 382 89
imp 383 89
imp 241 384
imp 385 89
imp 386 89
imp 313 387
imp 388 89
imp 389 263
imp 390 89
imp 391 344
imp 344 391
imp 393 89
imp 392 394
imp 395 89
all 396
imp 262 397
imp 258 398
all 399
all 400
= 8 0
imp 402 89
all 403
imp 404 89
imp 102 89
imp 405 406
imp 407 89
imp 408 89
imp 241 409
imp 410 89
imp 411 89
imp 313 412
imp 413 89
imp 414 89
all 415
imp 262 119
imp 252 417
all 418
all 419
= 59 51
imp 421 89
all 422
imp 423 89
imp 424 287
all 425
imp 424 89
imp 313 427
all 428
= 8 51
imp 430 89
all 431
imp 432 89
imp 433 427
imp 434 89
imp 435 89
imp 241 436
imp 437 89
imp 438 89
imp 313 439
imp 440 89
imp 441 89
all 442
imp 188 123
all 444
all 445
imp 296 89
imp 447 89
imp 288 448
imp 449 89
imp 450 89
imp 262 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 353 456
imp 309 457
all 458
imp 207 258
imp 252 460
all 461
all 462
imp 309 326
imp 464 89
imp 465 89
imp 262 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 353 471
imp 309 472
all 473
* 0 0
+ 475 1
= 476 0
imp 477 89
all 478
imp 479 89
* 51 51
= 237 481
imp 482 89
all 483
imp 484 89
imp 485 89
imp 480 486
imp 487 89
imp 215 325
all 489
all 490
imp 201 89
imp 492 219
all 493
all 494
* 5 5
s 496
+ 497 1
* 6 6
= 498 499
imp 500 89
all 501
imp 502 89
all 503
+ 496 1
= 505 496
imp 506 89
all 507
imp 508 89
imp 503 89
imp 509 510
imp 511 89
all 512
= 505 17
imp 514 89
all 515
imp 516 89
= 184 499
imp 518 89
all 519
imp 520 89
imp 521 89
imp 517 522
imp 523 89
s 127
= 505 525
imp 526 89
all 527
imp 528 89
s 525
+ 530 1
= 531 499
imp 532 89
all 533
imp 534 89
imp 535 89
imp 529 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 524 541
all 542
all 543
imp 524 89
all 545
imp 546 89
all 547
= 5 51
imp 549 89
imp 202 353
imp 550 551
imp 252 552
all 553
all 554
imp 201 353
imp 282 556
imp 252 557
all 558
all 559
s 142
+ 561 1
= 562 127
imp 563 89
all 564
imp 565 89
= 237 17
imp 567 89
all 568
imp 569 89
s 161
+ 571 1
= 572 163
imp 573 89
all 574
imp 575 89
imp 123 576
imp 570 577
imp 566 578
all 579
all 580
all 581
all 582
= 7 496
imp 584 89
all 585
imp 586 89
imp 309 587
all 588
imp 524 325
imp 282 590
all 591
all 592
all 590
imp 309 594
all 595
* 17 17
+ 597 1
= 598 127
imp 599 89
all 600
imp 601 89
= 505 127
imp 603 89
all 604
imp 605 89
+ 525 1
= 607 499
imp 608 89
all 609
imp 610 89
imp 611 89
imp 606 612
imp 613 89
imp 614 123
imp 602 615
all 616
all 617
all 618
all 615
imp 620 263
imp 309 621
all 622
imp 623 89
imp 309 624
imp 625 89
imp 313 626
imp 626 313
imp 628 89
imp 627 629
imp 630 89
all 631
imp 219 381
imp 309 633
all 634
imp 635 295
imp 521 636
imp 282 637
all 638
all 639
= 278 277
imp 641 89
all 642
imp 643 89
= 59 277
imp 645 89
all 646
imp 647 89
= 1 277
imp 288 649
imp 648 650
all 651
imp 652 89
imp 644 653
imp 654 89
imp 313 263
imp 656 89
imp 657 89
all 658
imp 659 89
imp 288 660
all 661
imp 344 89
all 663
imp 207 287
imp 664 665
imp 665 664
imp 667 89
imp 666 668
imp 669 89
all 670
imp 671 89
imp 443 672
imp 673 89
imp 674 89
imp 416 675
imp 676 89
imp 677 89
imp 401 678
imp 679 89
imp 680 89
imp 362 681
imp 682 89
imp 683 89
imp 352 684
imp 685 89
imp 686 89
imp 341 687
imp 688 89
imp 689 89
imp 336 690
imp 691 89
imp 692 89
imp 321 693
imp 694 89
imp 695 89
imp 276 696
imp 697 89
hyp
mp 273 699 699
mp 276 699 699
mp 321 699 699
mp 336 699 699
mp 341 699 699
mp 352 699 699
mp 362 699 699
mp 401 699 699
mp 416 699 699
mp 443 699 699
mp 671 709 699
intro 710
mp 674 708 711
intro 712
mp 677 707 713
intro 714
mp 680 706 715
intro 716
mp 683 705 717
intro 718
mp 686 704 719
intro 720
mp 689 703 721
intro 722
mp 692 702 723
intro 724
mp 695 701 725
intro 726
mp 698 700 727
intro 728
intro 729
spec 661 1 699
mp 288 731 699
imp 389 89
spec 733 1 699
mp 313 699 699
= 17 0
imp 736 89
imp 737 381
imp 738 89
imp 739 386
spec 272 5 699
spec 740 1 741
mp 258 699 699
mp 262 743 699
intro 744
mp 265 742 745
mp 270 735 746
intro 747
mp 344 734 748
intro 749
mp 262 699 699
intro 751
intro 752
mp 656 699 753
intro 754
dne 755
mp 262 750 756
intro 757
intro 735
intro 759
mp 656 699 760
intro 761
dne 762
mp 313 758 763
intro 764
mp 657 765 699
mp 89 699 766
intro 767
gen 768
mp 659 732 769
intro 770
dne 771
intro 772
dne 773
intro 774
intro 775
mp 666 699 776
mp 207 699 699
refl 1
law 779
subst 296 1 51 778 780
subst 664 51 1 781 699
mp 664 699 782
intro 783
subst 296 1 0 699 780
subst 664 0 1 785 699
mp 664 699 786
intro 787
mp 207 784 788
intro 789
dne 790
intro 791
mp 667 777 792
intro 793
gen 794
mp 671 730 795
intro 796
imp 325 661
all 798
all 799
= 7 6
imp 801 89
all 802
imp 803 89
= 7 183
imp 805 89
all 806
imp 807 89
imp 808 661
spec 799 208 699
spec 809 1 810
spec 107 208 699
mp 804 811 812
gen 813
intro 814
all 809
imp 799 816
all 817
= 7 0
imp 819 89
all 820
imp 821 89
imp 822 661
all 823
ind 799
spec 196 1 699
= 184 0
imp 827 89
all 828
imp 829 89
imp 112 201
imp 830 831
= 607 17
imp 833 89
all 834
imp 835 89
= 607 5
imp 837 89
all 838
imp 839 89
imp 123 840
imp 836 841
all 842
spec 140 208 699
spec 843 0 844
spec 832 1 845
mp 822 846 699
spec 112 1 699
mp 112 847 848
mp 195 826 849
intro 850
dne 851
intro 852
gen 853
mp 824 825 854
spec 473 1 699
= 51 1
imp 857 89
imp 858 309
imp 241 859
spec 225 51 699
spec 860 1 861
= 0 1
imp 863 89
imp 864 241
imp 112 865
spec 225 0 699
spec 866 1 867
mp 112 868 848
refl 0
law 870
subst 206 0 1 699 871
mp 206 699 872
intro 873
mp 864 869 874
mp 241 862 875
refl 51
law 877
subst 287 51 1 699 878
mp 287 699 879
intro 880
mp 858 876 881
mp 309 856 882
mp 353 883 699
imp 313 381
imp 885 89
imp 886 89
all 887
imp 888 89
= 7 127
imp 890 89
all 891
imp 892 89
imp 893 661
spec 894 1 699
mp 325 895 699
imp 309 858
spec 204 51 699
spec 897 1 898
mp 309 899 699
subst 296 1 51 699 780
mp 857 900 901
intro 902
mp 288 896 903
= 59 142
imp 905 89
all 906
imp 907 89
imp 908 89
imp 313 909
imp 910 89
imp 911 89
all 912
imp 913 89
spec 912 1 699
= 70 127
imp 916 89
all 917
imp 918 89
imp 371 252
imp 919 920
spec 375 1 699
spec 374 5 922
spec 921 17 923
mp 262 924 699
mp 919 925 699
mp 286 735 926
intro 927
mp 886 915 928
intro 929
intro 930
mp 262 931 756
intro 932
mp 313 933 763
intro 934
mp 657 935 699
mp 914 699 936
intro 937
gen 938
mp 659 904 939
intro 940
dne 941
intro 942
mp 325 699 699
intro 944
intro 945
mp 464 699 946
intro 947
dne 948
mp 325 943 949
intro 950
mp 309 699 699
intro 952
intro 953
mp 464 699 954
intro 955
dne 956
mp 309 951 957
intro 958
mp 465 699 699
intro 960
intro 961
mp 467 699 962
intro 963
dne 964
mp 465 959 965
intro 966
mp 467 699 753
intro 968
dne 969
mp 262 967 970
intro 971
mp 468 972 699
mp 889 699 973
intro 974
gen 975
mp 470 884 976
intro 977
dne 978
mp 660 699 979
intro 980
imp 92 89
imp 313 982
imp 983 89
spec 658 1 699
spec 92 1 699
mp 92 735 986
intro 987
mp 984 985 988
intro 989
mp 660 699 990
intro 991
mp 353 981 992
intro 993
dne 994
mp 660 699 995
intro 996
* 277 1
= 998 5
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 655 1003
imp 1004 89
spec 658 277 699
mp 655 699 699
spec 102 277 699
subst 1002 0 1 785 1008
mp 1002 1007 1009
intro 1010
mp 1005 1006 1011
intro 1012
mp 660 699 1013
intro 1014
mp 207 997 1015
intro 1016
dne 1017
intro 1018
intro 1019
= 7 142
imp 1021 89
all 1022
imp 1023 89
imp 1024 661
spec 1025 1 699
= 25 127
imp 1027 89
all 1028
imp 1029 89
= 184 127
imp 1031 89
all 1032
imp 1033 89
imp 136 201
imp 1034 1035
spec 843 5 844
spec 1036 17 1037
mp 325 1038 699
= 184 525
imp 1040 89
all 1041
imp 1042 89
= 607 6
imp 1044 89
all 1045
imp 1046 89
imp 1047 136
spec 445 5 699
spec 1048 17 1049
mp 1043 1050 699
mp 1030 1039 1051
mp 893 1026 1052
intro 1053
gen 1054
mp 799 1020 1055
intro 1056
gen 1057
intro 1058
gen 1059
mp 818 855 1060
mp 800 815 1061
mp 662 797 1062
intro 1063
imp 648 89
imp 433 1065
imp 309 1066
all 1067
s 277
+ 1069 1
* 277 277
= 1070 1071
imp 1072 89
all 1073
imp 1074 89
= 1070 499
imp 1076 89
all 1077
imp 1078 89
imp 219 1065
imp 309 1080
all 1081
imp 1082 655
imp 1079 1083
imp 644 1084
spec 639 277 699
spec 1085 51 1086
+ 277 0
= 1088 277
spec 642 0 699
= 1088 1
+ 51 51
= 1 1092
= 1092 1
+ 51 0
s 1095
= 1096 208
add0 51
law 1098
refl 1096
law 1100
subst 1097 1095 51 1099 1101
addS 51 0
law 1103
subst 1094 1096 277 1102 1104
refl 1092
law 1106
subst 1093 1092 277 1105 1107
refl 277
law 1109
subst 649 277 1092 1108 1110
+ 1092 0
add0 1092
law 1113
+ 1 0
= 1088 1115
refl 1088
law 1117
subst 1116 277 1092 1108 1118
subst 1091 1112 1092 1114 1119
subst 1091 1092 277 1111 1120
mp 1089 1090 1121
intro 1122
mp 644 1087 1123
+ 1069 51
= 1125 1071
spec 1073 51 699
= 1125 1
+ 51 1092
+ 51 1129
= 1 1071
= 1071 1
* 1092 1092
= 1133 1
+ 1092 1092
+ 1092 1
+ 51 237
= 1136 1137
+ 51 5
+ 1139 1
+ 51 8
= 1140 1141
all 1142
spec 23 51 699
spec 1143 51 1144
spec 1138 1092 1145
* 51 1092
+ 1147 1147
= 1148 1
+ 1092 1147
= 1150 1136
= 1147 1
+ 481 481
= 1153 1
+ 51 481
= 1155 237
spec 56 51 699
refl 1155
law 1158
subst 1156 481 51 1157 1159
+ 1 481
= 1153 1161
refl 1153
law 1163
subst 1162 481 51 1157 1164
subst 1154 1155 1092 1160 1165
* 51 237
+ 481 55
= 1167 1168
* 51 8
* 51 5
+ 1171 55
= 1170 1172
all 1173
spec 74 51 699
spec 1174 51 1175
spec 1169 51 1176
subst 1152 1153 1092 1166 1177
refl 1150
law 1179
subst 1151 1147 1092 1178 1180
+ 1 1147
= 1148 1182
refl 1148
law 1184
subst 1183 1147 1092 1178 1185
subst 1149 1150 1135 1181 1186
* 1092 1
+ 55 55
= 1188 1189
* 1139 1
+ 55 59
= 1191 1192
all 1193
spec 80 51 699
spec 1194 51 1195
spec 1190 1092 1196
subst 1134 1148 1135 1187 1197
subst 1134 1135 1130 1146 1198
* 1092 277
= 1200 1188
refl 1200
law 1202
subst 1201 277 1092 1108 1203
* 1 277
= 1071 1205
refl 1071
law 1207
subst 1206 277 1092 1108 1208
subst 1132 1200 1133 1204 1209
subst 1132 1133 1130 1199 1210
subst 1131 1071 1130 1211 1208
+ 1129 51
= 1213 1
+ 1092 51
+ 51 1215
= 1216 237
spec 1138 51 1145
refl 1216
law 1219
subst 1217 1215 1129 1218 1220
+ 1129 1
+ 51 1136
= 1222 1223
spec 1143 1092 1144
spec 1224 51 1225
subst 1214 1216 1130 1221 1226
+ 1 51
= 1125 1228
= 1069 1
s 1092
= 1 1215
= 1215 1
s 1112
= 1234 208
refl 1234
law 1236
subst 1235 1112 1092 1114 1237
addS 1092 0
law 1239
subst 1233 1234 1231 1238 1240
refl 1215
law 1242
subst 1232 1215 1231 1241 1243
= 1069 208
refl 1069
law 1246
subst 1245 277 1092 1108 1247
subst 1230 1231 1215 1244 1248
subst 1230 1215 1129 1218 1249
refl 1125
law 1251
subst 1229 1069 1129 1250 1252
subst 1128 1213 1130 1227 1253
subst 1128 1130 1071 1212 1254
mp 1126 1127 1255
intro 1256
mp 1075 1124 1257
= 278 51
imp 1259 89
all 1260
imp 1261 89
spec 196 51 699
imp 123 309
imp 282 1264
all 1265
spec 140 277 699
spec 1266 1 1267
spec 1265 51 1268
mp 309 1269 699
mp 433 1270 699
mp 1262 1263 1271
intro 1272
intro 1273
intro 1274
gen 1275
mp 1068 1258 1276
mp 655 1064 1277
intro 1278
= 505 142
imp 1280 89
all 1281
imp 1282 89
= 562 499
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1283 1288
imp 1289 89
imp 1290 123
all 1291
imp 1292 381
imp 309 1293
all 1294
imp 1295 89
imp 282 1296
imp 1297 89
imp 295 1298
imp 1298 295
imp 1300 89
imp 1299 1301
spec 631 5 699
mp 1300 699 699
intro 1304
intro 1305
mp 1302 1303 1306
intro 1307
dne 1308
mp 282 699 699
imp 380 909
imp 309 1311
spec 1312 1 699
mp 309 1313 699
imp 840 89
imp 1315 380
spec 494 5 699
spec 1316 1 1317
imp 1290 89
all 1319
spec 547 17 699
= 562 142
imp 1322 89
all 1323
imp 1324 89
spec 196 127 699
* 525 525
+ 1327 1
= 1328 142
imp 1329 89
all 1330
imp 1331 89
= 562 1327
imp 1333 89
all 1334
imp 1335 89
v n5
s 1337
+ 1338 1
* 561 561
= 1339 1340
imp 1341 89
all 1342
imp 1343 89
+ 1340 1
= 1345 5
imp 1346 89
all 1347
imp 1348 89
= 1339 5
imp 1350 89
all 1351
imp 1352 89
imp 1349 1353
imp 1344 1354
v n6
s 1356
+ 1357 1
= 1358 17
imp 1359 89
all 1360
imp 1361 89
= 1358 5
imp 1363 89
all 1364
imp 1365 89
imp 123 1366
imp 1362 1367
all 1368
* 183 183
spec 140 525 699
spec 1369 1370 1371
spec 1355 127 1372
mp 1336 1373 699
= 1328 496
imp 1375 89
all 1376
imp 1377 89
= 1345 597
imp 1379 89
all 1380
imp 1381 89
= 598 5
imp 1383 89
all 1384
imp 1385 89
imp 1386 1349
imp 1382 1387
* 1338 1338
+ 1389 1
= 1390 17
imp 1391 89
all 1392
imp 1393 89
= 1390 5
imp 1395 89
all 1396
imp 1397 89
imp 123 1398
imp 1394 1399
all 1400
* 1 1
spec 140 1370 699
spec 1401 1402 1403
spec 1388 127 1404
= 562 17
imp 1406 89
all 1407
imp 1408 89
= 562 5
imp 1410 89
all 1411
imp 1412 89
= 1345 69
imp 1414 89
all 1415
imp 1416 89
imp 1413 1417
imp 1409 1418
= 1339 127
imp 1420 89
all 1421
imp 1422 89
* 1338 17
+ 1424 1
= 1425 163
imp 1426 89
all 1427
imp 1428 89
imp 123 1429
imp 1423 1430
all 1431
= 1358 127
imp 1433 89
all 1434
imp 1435 89
* 1357 17
+ 1437 1
= 1438 163
imp 1439 89
all 1440
imp 1441 89
imp 123 1442
imp 1436 1443
all 1444
all 1445
spec 172 183 699
spec 1446 1 1447
spec 1432 183 1448
spec 1419 1 1449
imp 136 1413
imp 566 1451
= 1339 17
imp 1453 89
all 1454
imp 1455 89
imp 123 1353
imp 1456 1457
all 1458
spec 140 183 699
spec 1459 5 1460
spec 1452 1 1461
mp 836 1462 699
= 505 1337
imp 1464 89
all 1465
imp 1466 89
= 1339 499
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1467 1472
imp 1473 89
imp 1474 136
spec 1475 1 699
mp 1290 1476 699
mp 123 1463 1477
mp 840 1450 1478
mp 840 1479 1478
mp 1378 1405 1480
mp 1283 699 699
intro 1482
intro 1483
mp 1289 699 1484
intro 1485
dne 1486
mp 1283 1481 1487
mp 1332 1374 1488
mp 1325 1326 1489
mp 89 699 1490
intro 1491
gen 1492
mp 1320 1321 1493
intro 1494
dne 1495
intro 1496
mp 492 1318 1497
mp 219 1314 1498
mp 286 1499 699
intro 1500
intro 1501
intro 1502
gen 1503
mp 1295 1310 1504
intro 1505
mp 1298 1309 1506
intro 1507
intro 1508
intro 1509
gen 1510
gen 1511
mp 640 1279 1512
intro 1513
mp 312 699 954
intro 1515
dne 1516
mp 309 699 1517
imp 614 89
all 1519
spec 547 5 699
= 278 127
imp 1522 89
all 1523
imp 1524 89
= 1 127
imp 288 1526
imp 908 1527
all 1528
imp 1529 89
imp 1525 1530
imp 1531 89
imp 840 353
imp 1525 1533
imp 371 1534
spec 559 5 699
spec 1535 17 1536
mp 919 1537 699
mp 282 1538 699
= 607 183
imp 1540 89
all 1541
imp 1542 89
imp 201 840
imp 1543 1544
imp 123 1413
imp 1409 1546
all 1547
spec 140 6 699
spec 1548 208 1549
spec 1545 17 1550
imp 136 1047
spec 190 5 699
spec 1552 1 1553
imp 1290 136
spec 1555 1 699
mp 614 1556 699
mp 123 1554 1557
mp 188 1551 1558
imp 1290 1024
spec 595 17 699
mp 1525 699 699
intro 1562
intro 1563
mp 1531 699 1564
intro 1565
dne 1566
mp 1525 1561 1567
spec 1560 1 1568
mp 614 1569 699
mp 893 1559 1570
mp 1034 1539 1571
mp 1532 1572 699
mp 89 699 1573
intro 1574
gen 1575
mp 1520 1521 1576
intro 1577
dne 1578
intro 1579
intro 1580
intro 1581
gen 1582
mp 623 1518 1583
intro 1584
intro 1585
mp 627 699 1586
mp 309 856 699
mp 353 1588 699
imp 1474 123
all 1590
imp 1591 909
imp 309 1592
spec 1593 1 699
spec 462 1 699
spec 461 17 1595
= 64 17
spec 284 5 699
* 5 17
= 1599 1
= 1 69
* 1 17
= 70 1602
spec 66 5 699
spec 1603 1 1604
refl 59
law 1606
subst 1601 59 64 1605 1607
subst 1600 59 17 699 1608
mp 1597 1598 1609
intro 1610
mp 286 1596 1611
= 0 17
= 237 127
imp 1614 89
all 1615
imp 1616 89
imp 241 864
spec 204 0 699
spec 1618 17 1619
= 237 277
imp 1621 89
all 1622
imp 1623 89
imp 309 241
imp 1624 1625
imp 123 241
imp 570 1627
all 1628
spec 140 51 699
spec 1629 277 1630
spec 1626 17 1631
spec 117 51 699
mp 1624 1632 1633
mp 1525 1634 699
mp 1617 1620 1635
refl 17
law 1637
subst 1526 17 0 699 1638
mp 1613 1636 1639
intro 1640
mp 737 1612 1641
mp 206 1642 872
intro 1643
mp 864 869 1644
mp 241 862 1645
= 5 17
= 17 1
imp 1648 89
imp 840 1649
spec 204 5 699
spec 1650 17 1651
mp 1034 1652 699
= 70 17
spec 53 5 699
subst 1654 51 1 901 1655
subst 1601 59 5 1656 1607
subst 1648 59 17 699 1657
mp 1647 1653 1658
intro 1659
mp 287 1660 879
intro 1661
mp 858 1646 1662
mp 309 1594 1663
= 598 142
imp 1665 89
all 1666
imp 1667 89
* 127 127
+ 1669 1
= 1670 1337
imp 1671 89
all 1672
imp 1673 89
imp 1674 1475
= 598 1356
imp 1676 89
all 1677
imp 1678 89
= 505 1356
imp 1680 89
all 1681
imp 1682 89
= 1358 499
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1683 1688
imp 1689 89
imp 1690 123
imp 1679 1691
all 1692
spec 618 127 699
spec 1693 5 1694
spec 1675 1 1695
* 127 17
+ 1697 1
= 1698 142
imp 1699 89
all 1700
imp 1701 89
= 598 1697
imp 1703 89
all 1704
imp 1705 89
* 142 127
= 1670 1707
imp 1708 89
all 1709
imp 1710 89
+ 1707 1
= 1712 5
imp 1713 89
all 1714
imp 1715 89
= 1670 5
imp 1717 89
all 1718
imp 1719 89
imp 1716 1720
imp 1711 1721
* 142 142
+ 1723 1
= 1724 17
imp 1725 89
all 1726
imp 1727 89
= 1724 5
imp 1729 89
all 1730
imp 1731 89
imp 123 1732
imp 1728 1733
all 1734
spec 140 496 699
spec 1735 69 1736
spec 1722 127 1737
= 25 17
imp 1739 89
all 1740
imp 1741 89
= 128 142
imp 1743 89
all 1744
imp 1745 89
* 142 5
= 1670 1747
imp 1748 89
all 1749
imp 1750 89
imp 136 1751
imp 1746 1752
= 143 1337
imp 1754 89
all 1755
imp 1756 89
* 1337 5
= 162 1758
imp 1759 89
all 1760
imp 1761 89
imp 123 1762
imp 1757 1763
all 1764
+ 1337 1
= 1766 127
imp 1767 89
all 1768
imp 1769 89
* 1337 17
+ 1771 1
= 1772 163
imp 1773 89
all 1774
imp 1775 89
imp 123 1776
imp 1770 1777
all 1778
all 1779
spec 172 5 699
spec 1780 17 1781
spec 1765 5 1782
spec 1753 5 1783
imp 132 89
= 143 5
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
= 8 142
imp 1791 89
all 1792
imp 1793 89
imp 1790 1794
spec 221 17 699
spec 1795 5 1796
mp 1785 1797 699
mp 1030 1784 1798
spec 107 5 699
mp 1742 1799 1800
mp 1706 1738 1801
= 69 127
= 1697 1
imp 1804 1716
spec 125 69 699
spec 1805 127 1806
mp 1803 1807 699
mp 1702 1802 1808
mp 1668 1696 1809
mp 1290 1810 699
intro 1811
gen 1812
mp 1292 1664 1813
mp 286 1814 1611
mp 89 699 1815
intro 1816
all 1555
spec 1593 5 699
mp 282 1819 699
= 1670 142
imp 1821 89
all 1822
imp 1823 89
= 1724 1337
imp 1825 89
all 1826
imp 1827 89
imp 1474 1789
imp 1828 1829
spec 1693 17 1694
spec 1830 1 1831
= 1670 1697
imp 1833 89
all 1834
imp 1835 89
= 1724 1707
imp 1837 89
all 1838
imp 1839 89
imp 1716 1732
imp 1840 1841
* 1337 1337
+ 1843 1
= 1844 17
imp 1845 89
all 1846
imp 1847 89
= 1844 5
imp 1849 89
all 1850
imp 1851 89
imp 123 1852
imp 1848 1853
all 1854
spec 140 597 699
spec 1855 69 1856
spec 1842 127 1857
= 128 127
imp 1859 89
all 1860
imp 1861 89
= 143 142
imp 1863 89
all 1864
imp 1865 89
= 1724 1747
imp 1867 89
all 1868
imp 1869 89
imp 1789 1870
imp 1866 1871
= 1766 1337
imp 1873 89
all 1874
imp 1875 89
= 1772 1758
imp 1877 89
all 1878
imp 1879 89
imp 123 1880
imp 1876 1881
all 1882
+ 1356 1
= 1884 127
imp 1885 89
all 1886
imp 1887 89
* 1356 17
+ 1889 1
= 1890 163
imp 1891 89
all 1892
imp 1893 89
imp 123 1894
imp 1888 1895
all 1896
all 1897
spec 172 17 699
spec 1898 17 1899
spec 1883 17 1900
spec 1872 5 1901
spec 107 17 699
mp 1862 1902 1903
mp 132 1904 699
mp 1836 1858 1905
mp 1702 1906 1808
mp 1824 1832 1907
mp 1290 1908 699
intro 1909
gen 1910
mp 1818 1820 1911
mp 919 1912 699
mp 89 699 1913
intro 1914
mp 215 1817 1915
intro 1916
dne 1917
mp 89 699 1918
intro 1919
gen 1920
mp 261 699 1921
intro 1922
dne 1923
intro 1924
mp 325 1925 949
intro 1926
mp 309 1927 957
intro 1928
mp 465 1929 965
intro 1930
mp 262 1931 970
intro 1932
mp 468 1933 699
mp 89 699 1934
intro 1935
gen 1936
mp 470 1589 1937
intro 1938
dne 1939
intro 1940
dne 1941
intro 1942
mp 623 699 699
intro 1944
intro 1945
mp 625 699 1946
intro 1947
dne 1948
mp 623 1943 1949
intro 1950
mp 625 699 954
intro 1952
dne 1953
mp 309 1951 1954
intro 1955
mp 626 1956 699
intro 1957
mp 628 1587 1958
intro 1959
gen 1960
mp 632 1514 1961
intro 1962
spec 494 1 699
spec 493 5 1964
= 607 127
imp 1966 89
all 1967
imp 1968 89
spec 196 17 699
+ 499 1
= 1971 127
imp 1972 89
all 1973
imp 1974 89
= 562 1370
imp 1976 89
all 1977
imp 1978 89
+ 1370 1
= 1980 5
imp 1981 89
all 1982
imp 1983 89
imp 1984 1413
imp 1979 1985
* 208 208
spec 1459 1987 1460
spec 1986 17 1988
mp 611 699 699
intro 1990
intro 1991
mp 613 699 1992
intro 1993
dne 1994
mp 611 1989 1995
= 1971 597
imp 1997 89
all 1998
imp 1999 89
= 1980 1669
imp 2001 89
all 2002
imp 2003 89
imp 1720 1984
imp 2004 2005
= 1328 17
imp 2007 89
all 2008
imp 2009 89
= 1328 5
imp 2011 89
all 2012
imp 2013 89
imp 123 2014
imp 2010 2015
all 2016
spec 140 1987 699
spec 2017 496 2018
spec 2006 17 2019
= 1980 163
imp 2021 89
all 2022
imp 2023 89
imp 201 2024
imp 1034 2025
= 607 142
imp 2027 89
all 2028
imp 2029 89
* 525 17
+ 2031 1
= 2032 1747
imp 2033 89
all 2034
imp 2035 89
imp 123 2036
imp 2030 2037
all 2038
* 561 17
+ 2040 1
= 2041 163
imp 2042 89
all 2043
imp 2044 89
imp 123 2045
imp 566 2046
all 2047
all 2048
spec 172 208 699
spec 2049 5 2050
spec 2039 208 2051
spec 2026 5 2052
mp 325 2053 699
mp 325 2054 699
mp 2000 2020 2055
mp 602 2056 699
mp 1975 1996 2057
mp 1969 1970 2058
intro 2059
mp 326 1965 2060
intro 2061
intro 2062
gen 2063
gen 2064
gen 2065
mp 619 1963 2066
intro 2067
imp 614 893
imp 1525 2069
spec 592 5 699
spec 2070 1 2071
mp 282 2072 699
mp 524 2073 699
intro 2074
gen 2075
intro 2076
gen 2077
mp 596 2068 2078
intro 2079
imp 136 89
imp 2081 893
spec 490 5 699
spec 2082 1 2083
= 184 17
imp 2085 89
all 2086
imp 2087 89
spec 196 5 699
= 598 17
imp 2090 89
all 2091
imp 2092 89
= 184 597
imp 2094 89
all 2095
imp 2096 89
= 607 1669
imp 2098 89
all 2099
imp 2100 89
imp 1720 840
imp 2101 2102
spec 1548 496 1549
spec 2103 5 2104
spec 588 5 699
mp 282 2106 699
mp 2097 2105 2107
= 598 496
imp 2109 89
all 2110
imp 2111 89
= 1670 597
imp 2113 89
all 2114
imp 2115 89
imp 1386 1720
imp 2116 2117
spec 1735 1402 1736
spec 2118 5 2119
= 1670 69
imp 2121 89
all 2122
imp 2123 89
imp 136 2124
imp 132 2125
spec 1780 1 1781
spec 170 5 2127
spec 2126 1 2128
mp 123 2129 699
mp 123 2130 699
mp 2112 2120 2131
mp 517 699 699
intro 2133
intro 2134
mp 523 699 2135
intro 2136
dne 2137
mp 517 2132 2138
mp 2093 2108 2139
mp 2088 2089 2140
intro 2141
mp 215 2084 2142
intro 2143
intro 2144
gen 2145
gen 2146
mp 593 2080 2147
intro 2148
s 1171
+ 2150 1
= 2151 496
imp 2152 89
all 2153
imp 2154 89
= 7 2150
imp 2156 89
all 2157
imp 2158 89
* 51 17
s 2160
= 184 2161
imp 2162 89
all 2163
imp 2164 89
+ 2161 1
= 2166 5
imp 2167 89
all 2168
imp 2169 89
imp 2170 201
imp 2165 2171
s 55
spec 843 2173 844
spec 2172 1402 2174
= 208 2173
= 6 1
imp 2177 201
spec 125 208 699
spec 2178 2173 2179
= 1 2150
= 2150 1
spec 15 1 699
spec 14 51 2183
+ 5 51
= 1 2185
= 2185 1
s 1115
+ 5 0
s 2189
= 2190 208
add0 1
law 2192
refl 2188
law 2194
subst 2191 1115 1 2193 2195
addS 1 0
law 2197
subst 2187 2188 208 2196 2198
refl 1228
law 2200
subst 2186 1228 208 2199 2201
= 2150 208
spec 56 1 699
refl 2173
law 2205
subst 2203 55 1 2204 2206
subst 2182 208 1228 2202 2207
subst 2182 1228 237 2184 2208
subst 2181 2173 237 2209 2206
subst 2177 1228 237 2184 2202
subst 2177 237 2173 2210 2211
mp 2176 2180 2212
mp 2159 2175 2213
= 2166 597
imp 2215 89
all 2216
imp 2217 89
imp 1386 2170
imp 2218 2219
* 51 127
s 2221
+ 2222 1
= 2223 17
imp 2224 89
all 2225
imp 2226 89
= 2223 5
imp 2228 89
all 2229
imp 2230 89
imp 123 2231
imp 2227 2232
all 2233
spec 140 2173 699
spec 2234 1402 2235
spec 2220 1402 2236
= 2166 69
imp 2238 89
all 2239
imp 2240 89
imp 123 2241
imp 570 2242
imp 282 2243
= 2166 163
imp 2245 89
all 2246
imp 2247 89
imp 123 2248
imp 570 2249
imp 1525 2250
all 2251
all 2252
spec 582 51 699
spec 2253 1 2254
spec 2252 1 2255
spec 2244 1 2256
mp 309 2257 699
spec 1626 1 1631
mp 1624 2259 1633
mp 309 2260 699
mp 241 2258 2261
spec 107 1 699
mp 107 2262 2263
mp 2155 2237 2264
= 1402 1402
= 496 1
imp 2267 1386
spec 125 1402 699
spec 2268 1402 2269
refl 1402
law 2271
mp 2266 2270 2272
mp 509 2265 2273
mp 2155 2214 2274
intro 2275
gen 2276
mp 589 2149 2277
intro 2278
= 572 2040
imp 2280 89
all 2281
imp 2282 89
* 1337 127
s 2284
+ 2285 1
* 1338 127
= 2286 2287
imp 2288 89
all 2289
imp 2290 89
+ 2287 1
= 2292 5
imp 2293 89
all 2294
imp 2295 89
= 2286 5
imp 2297 89
all 2298
imp 2299 89
imp 2296 2300
imp 2291 2301
* 1356 142
s 2303
+ 2304 1
= 2305 17
imp 2306 89
all 2307
imp 2308 89
= 2305 5
imp 2310 89
all 2311
imp 2312 89
imp 123 2313
imp 2309 2314
all 2315
* 525 5
s 163
spec 140 2318 699
spec 2316 2317 2319
spec 2302 70 2320
+ 161 51
+ 2322 1
= 2323 2040
imp 2324 89
all 2325
imp 2326 89
= 572 2322
imp 2328 89
all 2329
imp 2330 89
+ 2284 51
= 2286 2332
imp 2333 89
all 2334
imp 2335 89
+ 2332 1
= 2337 5
imp 2338 89
all 2339
imp 2340 89
imp 2341 2300
imp 2336 2342
+ 163 51
spec 2316 2344 2319
spec 2343 2317 2345
= 2318 2344
= 571 1
imp 2348 2300
spec 125 2318 699
spec 2349 2344 2350
* 5 127
+ 51 2352
= 1 2322
= 2322 1
+ 2352 51
* 17 142
+ 2357 1
+ 1 2357
= 2358 2359
spec 15 2352 699
spec 2360 51 2361
= 2322 1228
* 142 1
* 1 142
= 2364 2365
spec 66 127 699
spec 2366 5 2367
refl 2344
law 2369
subst 2363 163 2352 2368 2370
subst 2355 2356 2353 2362 2371
subst 2354 2344 2353 2372 2370
s 2352
+ 2357 51
= 1 2375
= 2375 1
+ 2352 0
s 2378
+ 2357 0
s 2380
= 2381 208
add0 2352
law 2383
refl 2379
law 2385
subst 2382 2378 2352 2384 2386
addS 2352 0
law 2388
subst 2377 2379 2374 2387 2389
refl 2356
law 2391
subst 2376 2356 2374 2390 2392
= 571 208
refl 2318
law 2395
subst 2394 163 2352 2368 2396
subst 2348 2374 2356 2393 2397
subst 2348 2356 2353 2362 2398
subst 2348 2353 2344 2373 2399
mp 2347 2351 2400
mp 2331 2346 2401
+ 161 17
+ 2403 1
= 2404 2040
imp 2405 89
all 2406
imp 2407 89
= 2323 2403
imp 2409 89
all 2410
imp 2411 89
+ 2284 127
= 2337 2413
imp 2414 89
all 2415
imp 2416 89
+ 2413 1
= 2418 5
imp 2419 89
all 2420
imp 2421 89
imp 2422 2341
imp 2417 2423
+ 2303 51
+ 2425 1
= 2426 17
imp 2427 89
all 2428
imp 2429 89
= 2426 5
imp 2431 89
all 2432
imp 2433 89
imp 123 2434
imp 2430 2435
all 2436
+ 163 5
spec 140 2344 699
spec 2437 2438 2439
spec 2424 2317 2440
= 162 161
imp 2442 89
all 2443
imp 2444 89
+ 2284 1
= 2446 2284
imp 2447 89
all 2448
imp 2449 89
+ 2284 5
= 2337 2451
imp 2452 89
all 2453
imp 2454 89
imp 241 2455
imp 2450 2456
+ 2303 1
= 2458 2303
imp 2459 89
all 2460
imp 2461 89
+ 2303 17
+ 2463 1
+ 2303 5
= 2464 2465
imp 2466 89
all 2467
imp 2468 89
imp 123 2469
imp 2462 2470
all 2471
v n7
* 2473 1337
+ 2474 1
= 2475 127
imp 2476 89
all 2477
imp 2478 89
+ 2474 17
+ 2480 1
= 2481 150
imp 2482 89
all 2483
imp 2484 89
imp 123 2485
imp 2479 2486
all 2487
all 2488
spec 159 163 699
spec 2489 163 2490
spec 2472 51 2491
spec 2457 5 2492
spec 107 163 699
mp 2445 2493 2494
mp 570 2495 699
mp 2412 2441 2496
= 2438 2317
= 2403 1
imp 2499 2422
spec 125 2438 699
spec 2500 2317 2501
+ 5 2352
= 1 2040
= 2040 1
+ 51 127
* 2506 5
+ 51 142
* 2508 17
= 2509 1
+ 1171 163
+ 2160 161
= 2512 1
+ 5 163
+ 17 161
= 2515 25
refl 2514
law 2517
subst 2516 163 2352 2368 2518
+ 1 161
= 2512 2520
spec 56 5 699
refl 2511
law 2523
subst 2521 1171 5 2522 2524
subst 2513 2514 2503 2519 2525
* 2508 1
+ 55 2364
= 2527 2528
spec 1194 127 1195
spec 2529 5 2530
subst 2510 2511 2503 2526 2531
= 2040 1602
= 561 1
+ 127 51
+ 1 142
= 143 2536
spec 15 127 699
spec 2537 51 2538
+ 142 51
= 1 2540
= 2540 1
+ 127 0
s 2543
+ 142 0
s 2545
= 2546 208
add0 127
law 2548
refl 2544
law 2550
subst 2547 2543 127 2549 2551
addS 127 0
law 2553
subst 2542 2544 525 2552 2554
refl 2535
law 2556
subst 2541 2535 525 2555 2557
subst 2534 2535 2506 2539 2558
refl 2317
law 2560
subst 2533 525 2506 2559 2561
subst 2505 2507 2503 2532 2562
subst 2504 2317 2503 2563 2561
+ 2352 5
spec 2360 5 2361
= 2403 42
refl 2438
law 2568
subst 2567 163 2352 2368 2569
subst 2499 2565 2503 2566 2570
subst 2499 2503 2317 2564 2571
mp 2498 2502 2572
mp 2408 2497 2573
mp 2327 2402 2574
mp 2283 2321 2575
= 1339 142
imp 2577 89
all 2578
imp 2579 89
= 2292 1747
imp 2581 89
all 2582
imp 2583 89
imp 136 2584
imp 2580 2585
= 1358 1337
imp 2587 89
all 2588
imp 2589 89
= 1438 1758
imp 2591 89
all 2592
imp 2593 89
imp 123 2594
imp 2590 2595
all 2596
s 2473
+ 2598 1
= 2599 127
imp 2600 89
all 2601
imp 2602 89
* 2598 17
+ 2604 1
= 2605 163
imp 2606 89
all 2607
imp 2608 89
imp 123 2609
imp 2603 2610
all 2611
all 2612
spec 172 525 699
spec 2613 17 2614
spec 2597 5 2615
spec 2586 1 2616
mp 566 2617 699
mp 123 2618 699
mp 2045 2576 2619
intro 2620
intro 2621
intro 2622
gen 2623
gen 2624
gen 2625
gen 2626
mp 583 2279 2627
intro 2628
= 17 51
imp 2630 89
imp 1649 353
imp 2631 2632
imp 371 2633
spec 554 5 699
spec 2634 1 2635
mp 252 2636 699
= 51 5
spec 897 5 898
mp 282 2639 699
refl 5
law 2641
subst 289 5 51 699 2642
mp 2638 2640 2643
intro 2644
mp 550 2637 2645
spec 1650 1 1651
mp 201 2647 699
mp 202 2646 2648
intro 2649
intro 2650
intro 2651
gen 2652
gen 2653
mp 560 2629 2654
intro 2655
mp 310 699 699
intro 2657
intro 2658
mp 312 699 2659
intro 2660
dne 2661
spec 298 5 2662
mp 252 2663 699
mp 550 2664 699
mp 119 699 2665
intro 2666
intro 2667
intro 2668
intro 2669
gen 2670
gen 2671
mp 555 2656 2672
intro 2673
= 505 183
imp 2675 89
all 2676
imp 2677 89
s 183
+ 2679 1
= 2680 499
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 547 2690
all 2691
= 505 0
imp 2693 89
all 2694
imp 2695 89
= 237 499
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2696 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
ind 547
spec 2704 0 699
mp 488 2708 699
intro 2709
mp 2706 2707 2710
= 505 561
imp 2712 89
all 2713
imp 2714 89
s 561
+ 2716 1
= 2717 499
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 614 2727
spec 543 5 699
spec 2728 1 2729
mp 524 2730 699
mp 541 699 2731
intro 2732
gen 2733
mp 546 699 2734
intro 2735
dne 2736
intro 2737
gen 2738
mp 2692 2711 2739
mp 548 2674 2740
intro 2741
= 1971 183
imp 2743 89
all 2744
imp 2745 89
s 6
* 2747 2747
= 2680 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2746 2753
imp 2754 89
spec 539 208 699
* 2679 2679
= 7 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 1984 2762
imp 2763 89
= 8 1370
imp 2765 89
all 2766
imp 2767 89
= 499 1
imp 2768 2769
imp 1984 2770
spec 229 1987 699
spec 2771 6 2772
= 531 5
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
= 8 525
imp 2779 89
all 2780
imp 2781 89
imp 2778 2782
spec 494 6 699
spec 2783 1987 2784
mp 2685 2785 699
mp 2746 2773 2786
mp 521 699 699
intro 2788
intro 2789
mp 523 699 2790
intro 2791
dne 2792
mp 521 2787 2793
spec 512 208 699
subst 2764 1987 6 2794 2795
mp 2755 2756 2796
intro 2797
mp 541 699 2798
intro 2799
spec 539 1 699
= 25 183
imp 2802 89
all 2803
imp 2804 89
imp 136 1386
imp 602 2806
= 1670 17
imp 2808 89
all 2809
imp 2810 89
imp 123 1720
imp 2811 2812
all 2813
spec 140 1402 699
spec 2814 5 2815
spec 2807 6 2816
mp 517 2817 2138
spec 117 5 699
mp 2805 2818 2819
mp 2678 699 2820
mp 2684 2821 699
intro 2822
mp 2687 2801 2823
intro 2824
mp 541 699 2825
intro 2826
mp 2685 2800 2827
intro 2828
dne 2829
intro 2830
gen 2831
gen 2832
mp 544 2742 2833
intro 2834
spec 107 1402 699
mp 509 699 2836
spec 503 1 699
mp 503 2837 2838
intro 2839
gen 2840
mp 513 2835 2841
intro 2842
s 1402
+ 1 1
+ 2844 2845
= 2846 1987
spec 501 2845 699
+ 5 5
+ 497 2849
= 2850 1
+ 1 1402
+ 1 2852
+ 51 2853
= 1 499
* 237 237
* 1139 1139
= 2857 1
+ 237 2852
spec 1143 1 1144
spec 1142 2852 2860
* 1 237
+ 1167 2862
* 51 1139
* 5 1139
+ 2864 2865
= 2866 1
+ 237 2862
+ 1139 2865
= 2869 1140
= 2865 1
+ 52 1402
* 5 51
+ 2873 496
+ 1 496
= 2874 2875
spec 53 1 699
refl 2872
law 2878
subst 2876 52 1 2877 2879
* 5 237
+ 2873 59
= 2881 2882
spec 74 1 699
spec 73 51 2884
spec 2883 1 2885
subst 2871 2872 2852 2880 2886
refl 2868
law 2888
subst 2870 2862 2852 2887 2889
+ 1 2865
= 2866 2891
= 2864 1
+ 481 1171
= 2894 1
+ 51 55
+ 51 1171
= 2897 237
refl 2896
law 2899
subst 2898 55 1 2204 2900
+ 1 1171
= 2894 2902
refl 1168
law 2904
subst 2903 481 51 1157 2905
subst 2895 2896 237 2901 2906
spec 1169 1 1176
subst 2893 1168 237 2907 2908
refl 2863
law 2910
subst 2892 1167 237 2909 2911
subst 2867 2868 2859 2890 2912
spec 1194 1 1195
spec 1193 237 2914
subst 2858 2863 2859 2913 2915
subst 2858 2859 2854 2861 2916
* 237 208
* 1139 6
= 2919 1191
refl 2918
law 2921
subst 2920 208 237 2211 2922
* 1 6
= 499 2924
refl 1987
law 2926
subst 2925 208 237 2211 2927
subst 2769 2918 2856 2923 2928
subst 2769 2856 2854 2917 2929
subst 2855 1987 2854 2930 2927
+ 51 1402
+ 2932 2845
+ 51 496
+ 2934 2849
= 2935 1
+ 1402 2845
+ 51 2937
+ 496 2849
+ 51 2939
= 2940 237
= 2939 1
+ 1402 1
+ 1 2943
+ 496 5
+ 5 2945
= 2946 8
= 505 2875
spec 15 1402 699
spec 2948 1 2949
refl 2944
law 2951
subst 2947 2943 2852 2950 2952
+ 496 8
+ 5 505
= 2954 2955
+ 597 8
+ 5 598
= 2957 2958
all 2959
spec 34 1402 699
spec 2960 1 2961
spec 2956 1 2962
subst 2942 2944 2853 2953 2963
refl 2938
law 2965
subst 2941 2937 2853 2964 2966
+ 2934 1
+ 51 505
= 2968 2969
spec 1143 1402 1144
spec 2970 2845 2971
subst 2936 2938 2854 2967 2972
+ 1 2849
= 2850 2974
= 497 1
+ 1402 51
spec 2948 51 2949
+ 496 51
= 1 2979
= 2979 1
+ 1402 0
s 2982
+ 496 0
s 2984
= 2985 208
add0 1402
law 2987
refl 2983
law 2989
subst 2986 2982 1402 2988 2990
addS 1402 0
law 2992
subst 2981 2983 2844 2991 2993
refl 2977
law 2995
subst 2980 2977 2844 2994 2996
subst 2976 2977 2932 2978 2997
refl 2846
law 2999
subst 2975 2844 2932 2998 3000
subst 2851 2933 2854 2973 3001
subst 2851 2854 1987 2931 3002
mp 2847 2848 3003
intro 3004
gen 3005
mp 504 2843 3006
intro 3007
imp 219 89
spec 490 1 699
spec 489 5 3010
mp 3009 3011 699
mp 201 699 3012
intro 3013
dne 3014
intro 3015
gen 3016
gen 3017
mp 495 3008 3018
intro 3019
spec 225 1 699
spec 224 5 3021
imp 2081 380
spec 221 5 699
spec 3023 1 3024
mp 215 3025 699
mp 219 3022 3026
imp 1648 136
spec 125 5 699
spec 3028 1 3029
subst 296 1 5 699 780
mp 119 3030 3031
mp 123 699 3032
intro 3033
mp 447 3027 3034
intro 3035
gen 3036
gen 3037
mp 491 3020 3038
intro 3039
+ 475 0
= 3041 0
spec 478 0 699
= 3041 1
+ 0 0
add0 0
law 3046
= 3041 1115
mul0 0
law 3049
refl 3041
law 3051
subst 3048 475 0 3050 3052
subst 3044 3045 0 3047 3053
mp 3042 3043 3054
intro 3055
mp 480 699 3056
= 1095 481
spec 483 0 699
= 1095 1
= 1 481
refl 481
law 3062
subst 3061 481 51 1157 3063
subst 3060 51 481 3064 1099
mp 3058 3059 3065
intro 3066
mp 485 3057 3067
intro 3068
mp 488 3040 3069
intro 3070
spec 458 1 699
mp 309 3072 699
mp 353 3073 699
imp 893 89
imp 309 3075
imp 3076 89
imp 3077 89
imp 286 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
spec 3081 1 699
spec 461 5 1595
mp 262 3085 699
= 0 5
spec 1618 5 1619
spec 1626 5 1631
mp 1624 3089 1633
mp 282 3090 699
mp 570 3088 3091
subst 289 5 0 699 2642
mp 3087 3092 3093
intro 3094
mp 258 3086 3095
mp 206 3096 872
intro 3097
mp 864 869 3098
mp 241 862 3099
mp 858 3100 881
mp 309 699 3101
spec 255 1 699
spec 254 5 3103
mp 262 3104 699
mp 258 3105 3095
mp 219 3022 3106
mp 447 3107 699
mp 325 3102 3108
intro 3109
mp 465 751 3110
intro 3111
mp 468 3084 3112
intro 3113
intro 3114
mp 447 699 699
intro 3116
intro 3117
mp 449 699 3118
intro 3119
dne 3120
mp 447 3115 3121
intro 3122
mp 288 699 699
intro 3124
intro 3125
mp 449 699 3126
intro 3127
dne 3128
mp 288 3123 3129
intro 3130
mp 450 699 699
intro 3132
intro 3133
mp 452 699 3134
intro 3135
dne 3136
mp 450 3131 3137
intro 3138
mp 452 699 753
intro 3140
dne 3141
mp 262 3139 3142
intro 3143
mp 453 3144 699
mp 3083 699 3145
intro 3146
gen 3147
mp 455 3074 3148
intro 3149
dne 3150
intro 3151
intro 3152
gen 3153
mp 474 3071 3154
intro 3155
spec 235 1 699
subst 262 5 0 699 699
mp 234 3157 3158
mp 206 699 3159
intro 3160
intro 3161
intro 3162
gen 3163
gen 3164
mp 463 3156 3165
intro 3166
imp 289 89
imp 3168 89
imp 288 3169
imp 3170 89
imp 3171 89
imp 286 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
spec 3175 1 699
mp 447 3124 699
intro 3179
mp 450 751 3180
intro 3181
mp 453 3178 3182
intro 3183
mp 3177 699 3184
intro 3185
dne 3186
intro 3187
intro 3188
gen 3189
mp 310 952 3190
intro 3191
mp 313 699 3192
intro 3193
dne 3194
intro 3195
intro 3196
gen 3197
mp 459 3167 3198
intro 3199
+ 17 51
+ 3201 1
= 3202 2185
imp 3203 89
all 3204
imp 3205 89
+ 142 5
+ 3207 1
= 3208 18
imp 3209 89
all 3210
imp 3211 89
= 143 17
imp 3213 89
all 3214
imp 3215 89
imp 3212 3216
all 3217
spec 181 5 699
spec 3218 1 3219
spec 179 51 3220
= 184 2185
imp 3222 89
all 3223
imp 3224 89
= 3202 183
imp 3226 89
all 3227
imp 3228 89
+ 2535 1
= 3230 525
imp 3231 89
all 3232
imp 3233 89
= 3230 5
imp 3235 89
all 3236
imp 3237 89
imp 840 3238
imp 3234 3239
+ 2540 1
= 3241 17
imp 3242 89
all 3243
imp 3244 89
= 3241 5
imp 3246 89
all 3247
imp 3248 89
imp 123 3249
imp 3245 3250
all 3251
spec 140 2185 699
spec 3252 6 3253
spec 3240 1228 3254
= 2185 6
= 3201 1
imp 3257 3238
spec 125 2185 699
spec 3258 6 3259
= 1 183
= 183 1
= 25 42
spec 15 5 699
spec 3263 51 3264
= 1 3201
+ 17 0
s 3267
= 3268 208
add0 5
law 3270
refl 2190
law 3272
subst 3269 2189 5 3271 3273
addS 5 0
law 3275
subst 3257 2190 6 3274 3276
refl 2185
law 3278
subst 3266 2185 6 3277 3279
subst 3262 2185 1139 3265 3280
refl 6
law 3282
subst 3261 6 1139 3281 3283
subst 3257 1139 6 3284 3265
mp 3256 3260 3285
mp 3229 3255 3286
= 7 2185
imp 3288 89
all 3289
imp 3290 89
spec 1545 1228 1550
mp 188 3292 699
= 208 1228
spec 2178 1228 2179
subst 2186 1228 237 2184 2201
subst 2177 237 1228 3296 2211
mp 3294 3295 3297
mp 3291 3293 3298
mp 3225 3287 3299
mp 3206 3221 3300
intro 3301
gen 3302
gen 3303
mp 446 3200 3304
intro 3305
spec 428 1 699
mp 440 699 760
intro 3308
dne 3309
mp 313 3307 3310
= 51 0
imp 3312 89
imp 3313 427
imp 3314 89
imp 438 3315
spec 275 51 699
spec 3316 1 3317
mp 438 699 699
intro 3319
intro 3320
mp 440 699 3321
intro 3322
dne 3323
mp 438 3318 3324
mp 424 699 699
intro 3326
intro 3327
mp 3314 3325 3328
intro 3329
dne 3330
mp 424 3311 3331
intro 3332
gen 3333
mp 443 3306 3334
intro 3335
mp 309 899 1517
mp 857 3337 901
intro 3338
spec 425 1 699
mp 424 3340 699
mp 287 3339 3341
intro 3342
intro 3343
gen 3344
mp 429 3336 3345
intro 3346
spec 419 1 699
spec 418 51 3348
mp 424 3349 699
spec 97 1 699
mp 97 3350 3351
intro 3352
gen 3353
mp 426 3347 3354
intro 3355
imp 380 1648
imp 136 3357
spec 229 5 699
spec 3358 1 3359
imp 207 136
imp 371 3361
spec 255 5 699
spec 3362 1 3363
mp 252 3364 699
mp 207 3365 699
mp 123 3360 3366
mp 258 3105 699
mp 219 3367 3368
mp 119 699 3369
intro 3370
subst 119 0 5 3093 699
intro 3372
= 48 17
imp 3374 89
all 3375
imp 3376 89
spec 235 5 699
subst 286 1 0 699 699
mp 3377 3378 3379
mp 257 3373 3380
subst 296 1 5 3381 780
mp 119 699 3382
intro 3383
mp 207 3371 3384
intro 3385
dne 3386
mp 119 699 3387
intro 3388
subst 1648 0 1 785 699
intro 3390
mp 206 3391 3159
mp 119 699 3392
intro 3393
mp 258 3389 3394
intro 3395
dne 3396
intro 3397
intro 3398
gen 3399
gen 3400
mp 420 3356 3401
intro 3402
= 0 0
imp 3404 89
imp 3405 406
imp 3406 89
imp 411 3407
spec 275 0 699
spec 3408 1 3409
mp 411 699 699
intro 3411
intro 3412
mp 413 699 3413
intro 3414
dne 3415
mp 411 3410 3416
mp 3405 699 699
intro 3418
intro 3419
mp 3406 3417 3420
intro 3421
dne 3422
mp 3404 3423 871
intro 3424
gen 3425
mp 416 3403 3426
intro 3427
mp 389 699 699
intro 3429
intro 3430
mp 390 699 3431
intro 3432
dne 3433
mp 388 3434 760
intro 3435
dne 3436
mp 313 699 3437
= 48 127
imp 3439 89
all 3440
imp 3441 89
spec 235 17 699
subst 908 5 0 699 699
mp 3442 3443 3444
mp 736 699 3445
intro 3446
mp 258 699 3447
mp 390 699 753
intro 3449
dne 3450
mp 262 3448 3451
intro 3452
mp 265 742 3453
mp 270 3438 3454
intro 3455
intro 3456
mp 392 699 3457
mp 343 699 760
intro 3459
dne 3460
mp 313 699 3461
= 127 0
imp 3463 89
imp 3464 909
imp 3465 89
imp 1794 909
imp 3467 89
imp 3468 89
imp 241 3469
imp 3470 89
imp 3466 3471
spec 272 17 699
spec 3472 1 3473
mp 737 699 699
mp 286 3475 926
intro 3476
mp 739 3474 3477
mp 386 3462 3478
intro 3479
mp 389 699 3480
mp 262 3481 699
intro 3482
intro 3483
imp 386 739
spec 275 5 699
spec 3485 1 3486
mp 270 3487 699
mp 264 3488 753
intro 3489
dne 3490
mp 262 3484 3491
intro 3492
mp 270 699 699
intro 3494
intro 3495
mp 343 699 3496
intro 3497
dne 3498
mp 270 3493 3499
intro 3500
mp 393 3458 3501
intro 3502
gen 3503
intro 3504
intro 3505
gen 3506
gen 3507
mp 401 3428 3508
intro 3509
= 2364 17
imp 3511 89
all 3512
imp 3513 89
* 1337 1
= 3515 127
imp 3516 89
all 3517
imp 3518 89
* 142 59
= 3520 17
spec 3517 59 699
* 1337 69
= 3523 1
* 1747 1
* 1771 5
= 3526 1
= 3526 64
refl 3525
law 3529
subst 3528 1747 127 699 3530
subst 3527 363 17 699 3531
= 1 3526
* 1771 1
* 1337 70
= 3534 3535
* 1356 5
* 3537 1
* 1356 59
= 3538 3539
all 3540
spec 86 142 699
spec 3541 5 3542
spec 3536 1 3543
subst 3533 3525 3520 3544 3530
subst 3524 3525 17 3532 3545
mp 3521 3522 3546
intro 3547
mp 3519 699 3548
intro 3549
gen 3550
mp 366 699 3551
intro 3552
dne 3553
mp 3514 699 3554
intro 3555
gen 3556
mp 366 699 3557
intro 3558
dne 3559
intro 3560
intro 3561
gen 3562
gen 3563
gen 3564
mp 376 3510 3565
intro 3566
mp 270 699 3499
mp 313 3568 3461
intro 3569
intro 3570
mp 356 699 3571
mp 354 699 760
intro 3573
dne 3574
mp 313 699 3575
mp 354 699 3496
intro 3577
dne 3578
mp 270 3576 3579
intro 3580
intro 3581
mp 357 3572 3582
intro 3583
gen 3584
gen 3585
mp 362 3567 3586
intro 3587
mp 292 699 699
intro 3589
intro 3590
mp 294 699 3591
intro 3592
dne 3593
spec 291 1 3594
mp 270 3487 3499
mp 264 3596 753
intro 3597
dne 3598
mp 262 3595 3599
mp 312 3461 954
intro 3601
dne 3602
mp 309 899 3603
mp 857 3604 901
intro 3605
mp 288 3600 3606
intro 3607
mp 345 699 3608
imp 1654 89
all 3610
imp 3611 89
imp 3612 89
imp 1742 3613
imp 3614 89
imp 3615 89
imp 570 3616
imp 3617 89
mp 295 699 699
imp 258 3613
imp 3620 89
spec 740 5 741
intro 1310
intro 3623
mp 294 699 3624
intro 3625
dne 3626
mp 282 3090 3627
mp 570 3088 3628
mp 3087 3629 3093
intro 3630
mp 258 699 3631
spec 92 5 699
mp 3612 3632 3633
intro 3634
mp 3621 3622 3635
mp 3618 3619 3636
intro 3637
subst 389 5 1 3031 3638
intro 3639
mp 346 3609 3640
intro 3641
gen 3642
intro 3643
gen 3644
mp 352 3588 3645
intro 3646
imp 386 3075
imp 3648 89
imp 3649 287
imp 287 3649
imp 3651 89
imp 3650 3652
imp 3653 89
spec 3654 1 699
mp 329 699 699
intro 3656
intro 3657
mp 332 3655 3658
intro 3659
dne 3660
mp 270 699 746
mp 219 3022 3368
mp 447 3663 699
mp 325 3662 3664
intro 3665
mp 328 3661 3666
mp 287 699 3667
intro 3668
dne 3669
intro 3670
intro 3671
gen 3672
mp 310 952 3673
intro 3674
intro 3675
= 2 51
imp 3677 89
all 3678
imp 3679 89
= 278 0
imp 3681 89
all 3682
imp 3683 89
imp 112 309
imp 3684 3685
spec 1266 0 1267
spec 3686 51 3687
subst 309 1 0 699 699
mp 3684 3688 3689
spec 112 51 699
mp 3680 3690 3691
mp 1262 1263 3692
intro 3693
mp 207 3676 3694
intro 3695
= 237 51
imp 3697 89
all 3698
imp 3699 89
imp 97 89
imp 241 3701
imp 3702 89
imp 3703 89
imp 3700 3704
imp 3705 89
imp 309 89
imp 3706 3707
= 51 51
imp 3708 89
imp 3710 3709
imp 3709 3710
imp 3712 89
imp 3711 3713
spec 333 51 699
mp 3712 699 699
intro 3716
intro 3717
mp 3714 3715 3718
intro 3719
dne 3720
mp 3709 3721 878
mp 3708 3722 954
intro 3723
dne 3724
mp 309 3696 3725
intro 3726
mp 337 699 3727
spec 335 1 699
mp 313 3729 699
intro 3730
mp 335 3728 3731
intro 3732
gen 3733
mp 341 3647 3734
intro 3735
mp 327 699 946
intro 3737
dne 3738
subst 201 5 1 3031 3739
mp 195 826 3740
intro 3741
mp 327 699 3496
intro 3743
dne 3744
mp 270 3487 3745
mp 264 3746 753
intro 3747
dne 3748
mp 262 3595 3749
mp 288 3750 699
mp 296 3742 3751
intro 3752
dne 3753
mp 287 699 3754
intro 3755
mp 287 699 699
intro 3757
mp 288 3756 3758
intro 3759
dne 3760
intro 3761
mp 329 699 3762
spec 97 5 699
subst 286 51 1 901 3764
mp 262 3632 3765
intro 3766
mp 265 742 3767
mp 270 699 3768
subst 893 51 1 901 3627
mp 325 3769 3770
intro 3771
intro 3772
mp 330 3763 3773
intro 3774
gen 3775
intro 3776
gen 3777
mp 336 3736 3778
intro 3779
imp 290 286
imp 3781 89
imp 291 3782
imp 3783 89
imp 1532 3784
spec 304 5 699
spec 3785 1 3786
mp 295 3787 699
mp 298 699 699
intro 3789
intro 3790
mp 301 3788 3791
intro 3792
dne 3793
mp 262 3794 3491
intro 3795
mp 314 699 3796
mp 299 699 699
intro 3798
intro 3799
mp 301 3788 3800
intro 3801
dne 3802
mp 297 3803 699
mp 262 3632 3804
intro 3805
mp 265 742 3806
intro 3807
mp 315 3797 3808
intro 3809
gen 3810
intro 3811
gen 3812
mp 321 3780 3813
intro 3814
mp 262 3595 699
intro 3816
mp 298 699 3817
subst 252 1 5 3124 986
mp 262 699 3819
intro 3820
mp 262 699 3765
intro 3822
mp 288 3821 3823
intro 3824
dne 3825
intro 3826
mp 299 3818 3827
intro 3828
intro 3829
gen 3830
gen 3831
mp 305 3815 3832
intro 3833
= 237 0
imp 3835 89
all 3836
imp 3837 89
spec 196 0 699
spec 1629 1 1630
spec 1628 0 3840
mp 241 699 699
intro 3842
intro 3843
mp 269 699 3844
intro 3845
dne 3846
mp 241 3841 3847
mp 267 699 699
intro 3849
intro 3850
mp 269 699 3851
intro 3852
dne 3853
mp 219 699 699
intro 3855
intro 3856
mp 266 3854 3857
intro 3858
dne 3859
subst 123 5 0 699 3860
mp 405 3848 3861
mp 3838 3839 3862
intro 3863
mp 258 699 3864
mp 266 3854 753
intro 3866
dne 3867
mp 262 3865 3868
intro 3869
intro 3870
gen 3871
gen 3872
mp 276 3834 3873
intro 3874
mp 257 699 3380
intro 3876
mp 206 3877 872
intro 3878
mp 864 869 3879
mp 241 699 3880
mp 219 699 3368
mp 262 3882 699
intro 3883
mp 267 3881 3884
intro 3885
intro 3886
mp 264 699 753
intro 3888
dne 3889
mp 262 3887 3890
intro 3891
intro 743
intro 3893
mp 264 699 3894
intro 3895
dne 3896
mp 258 3892 3897
intro 3898
gen 3899
gen 3900
mp 273 3875 3901
intro 3902
+ 163 1
= 3904 17
imp 3905 89
all 3906
imp 3907 89
= 128 163
imp 3909 89
all 3910
imp 3911 89
= 143 161
imp 3913 89
all 3914
imp 3915 89
= 162 5
imp 3917 89
all 3918
imp 3919 89
imp 3920 1789
imp 3916 3921
= 1766 17
imp 3923 89
all 3924
imp 3925 89
= 1766 5
imp 3927 89
all 3928
imp 3929 89
imp 123 3930
imp 3926 3931
all 3932
spec 140 17 699
spec 3933 70 3934
spec 3922 5 3935
= 143 1747
imp 3937 89
all 3938
imp 3939 89
imp 241 3940
spec 247 17 699
spec 3941 1 3942
mp 241 3943 875
mp 3912 3936 3944
= 163 1
imp 3946 3920
spec 125 70 699
spec 3947 5 3948
mp 249 3949 699
mp 3908 3945 3950
intro 3951
* 17 0
mul0 17
law 3954
= 163 363
refl 70
law 3957
subst 3956 1 0 699 3958
subst 3946 3953 0 3955 3959
= 1 163
subst 3961 70 5 699 3958
subst 1648 70 0 3960 3962
mp 257 699 3963
intro 3964
mp 207 3952 3965
mp 132 699 3966
intro 3967
gen 3968
mp 251 699 3969
intro 3970
dne 3971
intro 3972
intro 3973
gen 3974
gen 3975
mp 256 3903 3976
intro 3977
* 17 51
+ 3979 1
= 3980 69
imp 3981 89
all 3982
imp 3983 89
= 25 3979
imp 3985 89
all 3986
imp 3987 89
* 127 51
= 128 3989
imp 3990 89
all 3991
imp 3992 89
+ 3989 1
= 3994 5
imp 3995 89
all 3996
imp 3997 89
imp 3998 136
imp 3993 3999
imp 123 1789
imp 3216 4001
all 4002
spec 140 5 699
spec 4003 2873 4004
spec 4000 59 4005
= 5 2873
spec 3028 2873 3029
= 1 3979
refl 2873
law 4010
subst 4009 2873 5 1655 4011
mp 4007 4008 4012
mp 3988 4006 4013
= 3994 163
imp 4015 89
all 4016
imp 4017 89
imp 241 4018
imp 1862 4019
= 162 1747
imp 4021 89
all 4022
imp 4023 89
imp 123 4024
imp 1866 4025
all 4026
spec 1780 5 1781
spec 4027 51 4028
spec 4020 1 4029
mp 1742 4030 1800
mp 241 4031 699
mp 3984 4014 4032
intro 4033
gen 4034
gen 4035
mp 248 3978 4036
intro 4037
spec 49 1 699
* 0 5
= 1 4040
refl 48
law 4042
subst 4041 48 5 699 4043
subst 1648 48 0 4039 4044
mp 257 699 4045
intro 4046
gen 4047
mp 233 699 4048
intro 4049
dne 4050
intro 4051
gen 4052
mp 236 4038 4053
intro 4054
spec 1548 1 1549
spec 842 5 4056
imp 1649 840
imp 136 4058
spec 225 5 699
spec 4059 1 4060
mp 123 4061 699
mp 202 4062 699
mp 201 4057 4063
mp 219 4064 699
mp 2088 2089 4065
intro 4066
dne 4067
intro 4068
intro 4069
gen 4070
gen 4071
mp 230 4055 4072
intro 4073
spec 213 1 699
mp 207 4075 699
spec 564 1 699
+ 561 5
= 4078 1
= 1 148
refl 150
law 4081
subst 4080 150 17 699 4082
subst 1526 17 150 4083 1638
= 4078 143
subst 289 5 208 699 2642
+ 1 127
+ 51 4087
+ 127 208
+ 142 6
= 1 4090
= 4090 1
+ 127 237
+ 142 1139
= 4094 1
+ 51 128
+ 51 3207
= 4097 237
spec 2537 1 2538
refl 4096
law 4100
subst 4098 128 4087 4099 4101
+ 142 237
+ 51 143
= 4103 4104
+ 1337 8
+ 5 1766
= 4106 4107
all 4108
spec 34 127 699
spec 4109 51 4110
spec 4105 1 4111
subst 4095 4096 4088 4102 4112
= 4090 143
refl 4089
law 4115
subst 4114 208 237 2211 4116
subst 4092 4093 4088 4113 4117
subst 4091 4089 4088 4118 4116
+ 2506 1
+ 2508 5
= 4121 1
+ 2508 1
= 4123 4104
spec 1143 127 1144
spec 4124 1 4125
subst 4122 4096 4088 4102 4126
= 4078 13
refl 607
law 4129
subst 4128 525 2506 2559 4130
subst 4079 4120 4088 4127 4131
subst 4079 4088 4089 4119 4132
subst 4085 208 5 4086 4133
subst 4079 150 17 4084 4134
mp 833 4077 4135
intro 4136
mp 566 699 4137
intro 4138
gen 4139
mp 211 4076 4140
intro 4141
dne 4142
mp 836 699 4143
intro 4144
= 127 1
= 127 128
= 1 2543
add0 17
law 4149
refl 3267
law 4151
subst 4148 3267 17 4150 4152
subst 4147 0 1 785 4153
subst 4146 25 5 699 4154
mp 37 699 4155
intro 4156
dne 4157
mp 836 699 4158
intro 4159
mp 207 4145 4160
intro 4161
dne 4162
mp 836 699 4163
intro 4164
gen 4165
mp 122 699 4166
intro 4167
dne 4168
intro 4169
intro 4170
gen 4171
gen 4172
mp 226 4074 4173
intro 4174
= 8 183
imp 4176 89
all 4177
imp 4178 89
imp 492 4179
all 4180
imp 221 4181
all 4182
imp 112 89
imp 4184 405
all 4185
ind 221
mp 112 699 848
intro 4188
dne 4189
intro 4190
gen 4191
mp 4186 4187 4192
= 25 525
imp 4194 89
all 4195
imp 4196 89
= 8 561
imp 4198 89
all 4199
imp 4200 89
spec 190 1 699
spec 189 17 4202
spec 1795 1 699
= 562 6
imp 4205 89
all 4206
imp 4207 89
imp 1789 4208
spec 190 17 699
spec 4209 1 4210
mp 136 4211 699
subst 1413 208 5 4086 4212
mp 836 699 4213
intro 4214
mp 2081 4204 4215
mp 380 4203 4216
subst 4201 208 5 4086 4217
mp 4197 699 4218
intro 4219
gen 4220
mp 211 4076 4221
intro 4222
dne 4223
mp 4179 699 4224
intro 4225
spec 112 6 699
subst 2782 0 1 785 4227
mp 4179 699 4228
intro 4229
mp 207 4226 4230
intro 4231
dne 4232
intro 4233
gen 4234
intro 4235
gen 4236
mp 4183 4193 4237
mp 222 4175 4238
intro 4239
= 208 0
imp 4241 89
= 6 208
imp 4243 89
all 4244
imp 4245 89
imp 4242 4246
imp 213 4247
all 4248
= 0 208
imp 4250 89
all 4251
imp 4252 89
imp 3405 4253
ind 213
mp 3404 699 871
intro 4256
dne 4257
intro 4258
mp 4254 4255 4259
= 208 208
spec 4244 1 699
refl 208
law 4263
mp 4261 4262 4264
intro 4265
intro 4266
intro 4267
gen 4268
mp 4249 4260 4269
mp 214 4240 4270
intro 4271
mp 201 4057 699
spec 125 1 699
spec 124 5 4274
subst 289 5 1 699 2642
mp 296 4275 4276
mp 219 4273 4277
mp 2088 2089 4278
intro 4279
intro 4280
gen 4281
gen 4282
mp 205 4272 4283
intro 4284
nz 1
law 4286
+ 5 208
= 4288 2189
+ 1 6
= 4290 1115
= 6 0
imp 4291 4292
+ 1 183
= 4294 13
= 183 5
imp 4295 4296
all 4297
spec 46 208 699
spec 4298 0 4299
spec 4293 5 4300
+ 17 6
= 4302 1
+ 183 5
= 4304 1
= 1 3267
refl 2189
law 4307
subst 4306 2189 5 3271 4308
subst 4305 5 2189 4309 699
+ 51 13
= 1 4304
+ 51 17
+ 4313 5
= 4314 1
+ 51 18
= 4316 237
spec 3263 1 3264
refl 1141
law 4319
subst 4317 8 13 4318 4320
+ 4313 1
+ 51 25
= 4322 4323
spec 1143 5 1144
spec 4324 1 4325
subst 4315 1141 4311 4321 4326
= 4304 13
refl 7
law 4329
subst 4328 6 1139 3281 4330
subst 4305 1140 4311 4327 4331
subst 4312 7 4311 4332 4330
+ 5 237
+ 17 1139
= 4335 1
+ 17 237
= 4337 4323
+ 127 8
+ 5 128
= 4339 4340
all 4341
spec 34 5 699
spec 4342 51 4343
spec 4338 1 4344
subst 4336 1141 4311 4321 4345
= 4302 25
refl 4288
law 4348
subst 4347 208 237 2211 4349
subst 4303 4334 4311 4346 4350
subst 4303 4311 7 4333 4351
subst 4303 7 2189 4310 4352
mp 4289 4301 4353
mp 4241 4287 4354
mp 89 699 4355
intro 4356
gen 4357
mp 194 699 4358
intro 4359
dne 4360
intro 4361
gen 4362
mp 197 4285 4363
intro 4364
spec 1541 1 699
+ 525 5
= 4367 208
= 1 150
refl 25
law 4370
subst 4369 25 5 699 4371
subst 289 5 25 4372 2642
= 4367 1
+ 51 42
s 25
s 150
= 1 4377
= 4377 1
+ 42 51
+ 5 127
+ 4381 51
= 4382 1
+ 1 4313
= 4334 1141
spec 34 1 699
spec 33 51 4386
spec 4385 17 4387
+ 1 3201
+ 5 2535
= 4390 8
= 128 4087
spec 15 17 699
spec 4392 51 4393
refl 4389
law 4395
subst 4391 3201 4313 4394 4396
+ 4381 1
= 4398 4340
spec 23 1 699
spec 22 17 4400
spec 4399 51 4401
subst 4383 4389 4384 4397 4402
subst 4383 4384 4375 4388 4403
s 42
= 1 4382
+ 42 0
s 4407
+ 4381 0
s 4409
= 4410 208
add0 42
law 4412
refl 4408
law 4414
subst 4411 4407 42 4413 4415
addS 42 0
law 4417
subst 4383 4408 4405 4416 4418
refl 4380
law 4420
subst 4406 4380 4405 4419 4421
= 4377 208
spec 4392 1 4393
refl 4376
law 4425
subst 4423 25 42 4424 4426
subst 4379 4405 4380 4422 4427
subst 4379 4380 4375 4404 4428
subst 4378 4376 4375 4429 4426
+ 2506 5
= 4431 1
+ 51 150
= 4433 237
refl 4323
law 4435
subst 4434 25 42 4424 4436
= 4120 4096
spec 1143 17 1144
spec 4438 1 4439
subst 4432 4323 4375 4437 4440
= 4367 13
= 525 1
= 1 2535
= 2535 1
= 2544 208
refl 3268
law 4447
subst 4446 3267 17 4150 4448
addS 17 0
law 4450
subst 4445 3268 183 4449 4451
refl 3201
law 4453
subst 4444 3201 183 4452 4454
subst 4443 3201 4313 4394 4455
refl 184
law 4457
subst 4442 183 4313 4456 4458
subst 4374 4322 4375 4441 4459
subst 4374 4375 4376 4430 4460
subst 4368 25 5 4373 4461
mp 185 4366 4462
intro 4463
mp 1543 699 4464
intro 4465
gen 4466
mp 122 699 4467
intro 4468
dne 4469
intro 4470
gen 4471
gen 4472
mp 191 4365 4473
intro 4474
spec 145 1 699
+ 128 5
= 4477 18
= 3208 128
= 3207 127
imp 4479 4480
+ 1337 17
+ 4482 1
= 4483 8
= 4482 5
imp 4484 4485
all 4486
spec 40 128 699
spec 4487 17 4488
spec 4481 5 4489
+ 3207 17
= 4491 1
+ 1 4381
+ 148 5
= 1 4494
= 4494 1
+ 17 142
+ 4497 5
= 4498 1
+ 5 4087
spec 4342 1 4343
spec 32 127 4501
+ 17 3207
= 4503 25
refl 4340
law 4505
subst 4504 128 4087 4099 4506
+ 4497 1
+ 17 143
= 4508 4509
= 174 4339
all 4511
spec 23 5 699
spec 4512 127 4513
spec 4510 1 4514
subst 4499 4340 4500 4507 4515
subst 4499 4500 4493 4502 4516
= 4494 13
spec 2537 5 2538
refl 174
law 4520
subst 4518 150 4381 4519 4521
subst 4496 4398 4493 4517 4522
subst 4495 174 4493 4523 4521
+ 4087 5
+ 5 142
+ 4526 17
= 4527 1
+ 1 150
+ 5 148
= 4530 8
refl 4529
law 4532
subst 4531 150 4381 4519 4533
+ 4526 1
+ 5 143
= 4535 4536
spec 22 127 4400
spec 4537 5 4538
subst 4528 4529 4493 4534 4539
= 4491 42
refl 4477
law 4542
subst 4541 128 4087 4099 4543
subst 4492 4525 4493 4540 4544
subst 4492 4493 174 4524 4545
subst 4492 174 18 699 4546
mp 4478 4490 4547
mp 129 4476 4548
intro 4549
mp 147 699 4550
intro 4551
gen 4552
mp 177 699 4553
intro 4554
dne 4555
intro 4556
gen 4557
gen 4558
gen 4559
mp 182 4475 4560
intro 4561
= 2446 161
imp 4563 89
all 4564
imp 4565 89
= 2458 2284
imp 4567 89
all 4568
imp 4569 89
+ 2352 2364
+ 2284 4571
= 4572 161
spec 4568 4571 699
+ 2357 64
+ 2303 4575
* 1 127
= 4576 4577
+ 1337 5
= 1 1337
+ 1356 17
= 1 4581
refl 4579
law 4583
subst 4582 4579 142 699 4584
refl 142
law 4586
subst 4580 142 4579 4585 4587
* 4581 5
+ 2357 4589
+ 2303 4590
* 4581 1
= 4591 4592
= 1 3207
refl 128
law 4595
subst 4594 128 17 699 4596
subst 1526 17 128 4597 1638
= 4591 1
* 1 1337
* 127 1337
+ 2352 4601
+ 4600 4602
+ 64 4603
* 4579 128
* 4581 3207
= 1 4606
= 4606 1
+ 5 1337
* 4609 4087
+ 17 1356
* 4611 4526
= 4612 1
+ 64 2352
+ 4600 4601
+ 4614 4615
+ 1599 2357
* 5 1356
* 142 1356
+ 4618 4619
+ 4617 4620
= 4621 1
+ 2352 4615
+ 64 4623
+ 2357 4620
+ 1599 4625
+ 1599 1
= 4626 4627
+ 4618 1
+ 2357 4629
+ 4618 2358
= 4630 4631
+ 4601 8
+ 4601 1
+ 5 4634
= 4633 4635
all 4636
spec 34 2352 699
spec 4637 4600 4638
spec 4632 4601 4639
refl 4624
law 4641
subst 4628 4623 4603 4640 4642
+ 4617 1
+ 1599 2358
= 4644 4645
* 17 127
+ 4647 5
+ 4648 1
+ 4647 8
= 4649 4650
all 4651
spec 23 64 699
spec 4652 2352 4653
spec 4646 4615 4654
subst 4622 4624 4604 4643 4655
* 5 4087
* 1337 4087
+ 4657 4658
* 17 4526
* 1356 4526
+ 4660 4661
= 4662 1
+ 4614 4658
+ 4617 4661
= 4665 4644
= 4661 1
+ 3515 2284
+ 3537 2303
= 4669 1
+ 4600 2284
+ 4618 2303
= 4672 4629
* 1356 1
* 1 1356
= 4674 4675
spec 66 1337 699
spec 4676 127 4677
refl 4671
law 4679
subst 4673 2284 4601 4678 4680
+ 1 2303
= 4669 4682
spec 4676 1 4677
refl 4668
law 4685
subst 4683 3515 4600 4684 4686
subst 4670 4671 4615 4681 4687
* 1356 8
+ 3537 4674
= 4689 4690
* 2473 8
* 2473 5
* 2473 1
+ 4693 4694
= 4692 4695
all 4696
spec 74 1337 699
spec 4697 1 4698
spec 4691 127 4699
subst 4667 4668 4615 4688 4700
refl 4664
law 4702
subst 4666 4658 4615 4701 4703
+ 1 4661
= 4662 4705
= 4660 1
+ 59 2352
+ 69 2357
= 4709 2359
refl 4708
law 4711
subst 4710 59 64 1605 4712
* 127 8
+ 163 363
= 4714 4715
all 4716
spec 74 5 699
spec 4717 1 4718
spec 72 127 4719
subst 4707 4708 4614 4713 4720
refl 4659
law 4722
subst 4706 4657 4614 4721 4723
subst 4663 4664 4616 4704 4724
* 4611 1
+ 70 4674
= 4726 4727
* 150 1
+ 363 59
= 4729 4730
all 4731
spec 80 5 699
spec 4732 1337 4733
spec 4728 4087 4734
subst 4613 4659 4616 4725 4735
subst 4613 4616 4604 4656 4736
* 4609 128
* 4611 3207
= 4739 4726
refl 4738
law 4741
subst 4740 128 4087 4099 4742
* 1 3207
= 4606 4744
+ 1 1356
= 1884 4746
spec 15 1337 699
spec 4747 5 4748
refl 4605
law 4750
subst 4745 4579 4609 4749 4751
subst 4608 4738 4610 4743 4752
subst 4608 4610 4604 4737 4753
subst 4607 4605 4604 4754 4751
+ 4600 2352
+ 64 4756
+ 4601 4757
+ 4618 2357
+ 1599 4759
+ 4619 4760
= 4761 1
+ 4601 4756
+ 64 4763
+ 4619 4759
+ 1599 4765
= 4766 4627
= 4765 1
+ 4601 2352
+ 4600 4769
+ 4619 2357
+ 4618 4771
= 4772 4629
+ 4619 1
+ 1 4619
= 4774 4775
spec 15 4601 699
spec 4776 2352 4777
refl 4770
law 4779
subst 4773 4769 4602 4778 4780
+ 4619 4629
+ 4618 4774
= 4782 4783
* 1337 2473
+ 4785 8
+ 4785 1
+ 5 4787
= 4786 4788
all 4789
spec 34 4601 699
spec 4790 4600 4791
spec 4784 2352 4792
subst 4768 4770 4603 4781 4793
refl 4764
law 4795
subst 4767 4763 4603 4794 4796
+ 4619 4627
+ 1599 4774
= 4798 4799
spec 4790 64 4791
spec 4800 4756 4801
subst 4762 4764 4604 4797 4802
* 4579 1
+ 2352 4804
+ 4601 4805
+ 4619 4590
= 4807 4774
= 4590 1
+ 64 4600
+ 2352 4810
+ 1599 4618
+ 2357 4812
= 4813 1
+ 2352 4600
+ 64 4815
+ 2357 4618
+ 1599 4817
= 4818 4627
spec 2360 4600 2361
refl 4816
law 4821
subst 4819 4815 4756 4820 4822
+ 2357 4627
= 4824 4645
spec 4637 64 4638
spec 4825 4600 4826
subst 4814 4816 4757 4823 4827
= 4590 2358
= 4589 1
* 4609 1
* 4611 5
= 4832 1
+ 59 3515
+ 69 3537
= 4835 1
+ 64 3515
+ 1599 3537
= 4838 4627
refl 4837
law 4840
subst 4839 3515 4600 4684 4841
+ 1 3537
= 4835 4843
refl 4834
law 4845
subst 4844 59 64 1605 4846
subst 4836 4837 4810 4842 4847
spec 4728 1 4734
subst 4833 4834 4810 4848 4849
= 4589 64
refl 4804
law 4852
subst 4851 4579 4609 4749 4853
subst 4830 4831 4810 4850 4854
refl 4805
law 4856
subst 4829 4804 4810 4855 4857
subst 4809 4811 4757 4828 4858
refl 4806
law 4860
subst 4808 4805 4757 4859 4861
+ 1 4590
= 4591 4863
+ 2284 4805
refl 4865
law 4866
subst 4864 2284 4601 4678 4867
subst 4599 4806 4758 4862 4868
subst 4599 4758 4604 4803 4869
subst 4599 4604 4605 4755 4870
subst 4593 128 17 4598 4871
subst 4578 4579 142 4588 4872
mp 4573 4574 4873
intro 4874
mp 4570 699 4875
intro 4876
gen 4877
mp 131 699 4878
intro 4879
dne 4880
mp 4566 699 4881
intro 4882
gen 4883
mp 146 699 4884
intro 4885
dne 4886
intro 4887
intro 4888
gen 4889
gen 4890
gen 4891
gen 4892
mp 173 4562 4893
intro 4894
+ 1337 127
+ 4896 1
= 4897 148
imp 4898 89
all 4899
imp 4900 89
+ 1356 142
+ 4902 1
= 4903 4896
imp 4904 89
all 4905
imp 4906 89
+ 4896 8
= 4908 148
spec 4905 8 699
+ 4902 18
= 4911 4087
+ 4581 1
= 4911 4913
= 4911 1
+ 127 1337
+ 5 4916
+ 1 4917
+ 4579 128
+ 4581 3207
= 1 4920
= 4920 1
+ 4609 4087
+ 4611 4526
= 4924 1
+ 1 4916
+ 5 4926
spec 32 4916 4501
+ 1337 4087
+ 5 4929
+ 1356 4526
+ 17 4931
= 4932 25
= 4931 1
+ 1 4896
+ 5 4902
= 4936 8
spec 4747 127 4748
refl 4935
law 4939
subst 4937 4896 4916 4938 4940
+ 1356 8
+ 5 1884
= 4942 4943
+ 2473 8
+ 2473 1
+ 5 4946
= 4945 4947
all 4948
spec 34 1337 699
spec 4949 1 4950
spec 4944 127 4951
subst 4934 4935 4926 4941 4952
refl 4930
law 4954
subst 4933 4929 4926 4953 4955
+ 4611 1
+ 17 1884
= 4957 4958
spec 4512 1337 4513
spec 4959 4087 4960
subst 4925 4930 4927 4956 4961
subst 4925 4927 4918 4928 4962
+ 4609 128
+ 4611 3207
= 4965 4957
refl 4964
law 4967
subst 4966 128 4087 4099 4968
+ 1 3207
= 4920 4970
refl 4919
law 4972
subst 4971 4579 4609 4749 4973
subst 4922 4964 4923 4969 4974
subst 4922 4923 4918 4963 4975
subst 4921 4919 4918 4976 4973
+ 4916 13
+ 142 1356
+ 5 17
+ 4979 4980
= 4981 1
+ 1 4609
+ 127 4983
+ 5 4611
+ 142 4985
= 4986 1
+ 127 4609
+ 1 4988
+ 142 4611
+ 5 4990
= 4991 8
+ 142 25
= 4993 4509
spec 4109 5 4110
spec 4994 1337 4995
refl 4989
law 4997
subst 4992 4988 4917 4996 4998
+ 142 8
= 5000 4536
spec 4109 1 4110
spec 5001 4609 5002
subst 4987 4989 4918 4999 5003
+ 1337 13
+ 127 5005
+ 1356 4980
+ 142 5007
= 5008 143
= 5007 1
+ 1 4579
+ 5 4581
= 5012 8
refl 5011
law 5014
subst 5013 4579 4609 4749 5015
spec 4944 5 4951
subst 5010 5011 4983 5016 5017
refl 5006
law 5019
subst 5009 5005 4983 5018 5020
+ 4979 1
+ 142 1884
= 5022 5023
+ 4579 1
= 5025 4106
all 5026
spec 23 127 699
spec 5027 1337 5028
spec 5024 13 5029
subst 4982 5006 4984 5021 5030
subst 4982 4984 4918 5004 5031
+ 4916 8
+ 4979 18
= 5034 5022
refl 5033
law 5036
subst 5035 8 13 4318 5037
+ 1 18
= 4911 5039
refl 4908
law 5041
subst 5040 4896 4916 4938 5042
subst 4915 5033 4978 5038 5043
subst 4915 4978 4918 5032 5044
subst 4915 4918 4919 4977 5045
subst 4914 128 17 4598 5046
subst 4912 4579 142 4588 5047
mp 4909 4910 5048
intro 5049
mp 4907 699 5050
intro 5051
gen 5052
mp 131 699 5053
intro 5054
dne 5055
mp 4901 699 5056
intro 5057
gen 5058
mp 146 699 5059
intro 5060
dne 5061
intro 5062
intro 5063
gen 5064
gen 5065
gen 5066
gen 5067
mp 160 4895 5068
intro 5069
= 5000 17
spec 1768 8 699
+ 1337 18
= 5073 1
= 5073 13
= 1 142
= 1 4482
refl 3207
law 5078
subst 5077 3207 127 699 5079
refl 127
law 5081
subst 5076 127 3207 5080 5082
+ 1 4526
+ 4482 5
= 1 5085
= 5085 1
+ 17 1337
+ 5088 5
= 5089 1
+ 5 2536
spec 32 142 4501
+ 17 4579
= 5093 25
+ 1 1337
= 1766 5095
spec 15 142 699
spec 5096 1 5097
refl 4536
law 5099
subst 5094 143 2536 5098 5100
+ 5088 1
+ 17 1766
= 5102 5103
spec 4512 142 4513
spec 5104 1 5105
subst 5090 4536 5091 5101 5106
subst 5090 5091 5084 5092 5107
= 5085 13
spec 5096 5 5097
refl 3208
law 5111
subst 5109 3207 4526 5110 5112
subst 5087 4535 5084 5108 5113
subst 5086 3208 5084 5114 5112
+ 142 13
+ 1337 4980
= 5117 1
+ 5 4482
= 5119 8
refl 4970
law 5121
subst 5120 3207 4526 5110 5122
all 4944
spec 34 142 699
spec 5124 1 5125
spec 4108 5 5126
subst 5118 4970 5084 5123 5127
= 5073 1766
refl 5000
law 5130
subst 5129 8 13 4318 5131
subst 5074 5116 5084 5128 5132
subst 5074 5084 3208 5115 5133
subst 5075 3207 127 5083 5134
subst 5074 128 17 4598 5135
mp 5071 5072 5136
intro 5137
mp 1770 699 5138
intro 5139
gen 5140
mp 131 699 5141
intro 5142
dne 5143
mp 3216 699 5144
intro 5145
gen 5146
mp 131 699 5147
intro 5148
dne 5149
intro 5150
intro 5151
gen 5152
gen 5153
gen 5154
mp 141 5070 5155
intro 5156
= 2189 1
spec 121 0 699
= 3267 1
subst 5160 5 1 699 3271
mp 5158 5159 5161
intro 5162
intro 5163
gen 5164
gen 5165
mp 126 5157 5166
intro 5167
= 1228 208
spec 115 51 699
= 1 6
subst 5171 208 237 2211 4264
subst 2187 237 208 5172 2184
mp 5169 5170 5173
intro 5174
gen 5175
mp 118 5168 5176
intro 5177
spec 110 1 699
spec 3 1 699
mp 3 5179 5180
intro 5181
gen 5182
mp 113 5178 5183
intro 5184
= 1115 1
spec 105 0 699
mp 5186 5187 2193
intro 5188
gen 5189
mp 108 5185 5190
intro 5191
* 1 0
= 5193 0
spec 100 0 699
mul0 1
law 5196
mp 5194 5195 5197
intro 5198
gen 5199
mp 103 5192 5200
intro 5201
spec 95 1 699
mp 56 5203 2204
intro 5204
gen 5205
mp 98 5202 5206
intro 5207
spec 90 51 699
mp 53 5209 2877
intro 5210
gen 5211
mp 93 5208 5212
intro 5213
* 69 208
* 5 208
* 17 5216
= 5215 5217
imp 84 5218
all 5219
* 59 0
* 5 5193
= 5221 5222
ind 84
* 69 0
= 5225 1
* 5 0
= 3953 70
= 1 5227
refl 5193
law 5230
subst 5229 5193 0 5197 5231
refl 5227
law 5233
subst 5228 0 5193 5232 5234
= 1 3953
mul0 5
law 5237
subst 5236 5227 0 5238 5234
subst 863 5227 5222 5235 5239
mul0 59
law 5241
subst 5226 0 5222 5240 5242
mp 5223 5224 5243
* 1697 6
= 5245 1
+ 82 69
* 1697 5
+ 5248 1697
= 5249 1
+ 83 69
* 127 69
+ 5252 1697
= 5253 1
+ 59 5
* 17 5255
+ 69 17
* 127 5257
= 5258 363
* 17 6
= 1 5260
mulS 5 1
law 5262
refl 5216
law 5264
subst 5261 5216 5255 5263 5265
refl 5256
law 5267
subst 5259 5255 5216 5266 5268
= 1 5258
+ 69 1
* 127 5271
+ 5252 363
= 5272 5273
* 142 8
+ 1747 2364
= 5275 5276
all 5277
spec 74 17 699
spec 5278 59 5279
spec 5274 5 5280
subst 5270 5256 5251 5281 5268
subst 5254 5256 5217 5269 5282
+ 1 1697
= 5249 5284
refl 5247
law 5286
subst 5285 82 83 699 5287
subst 5250 5251 5217 5283 5288
mulS 69 1
law 5290
subst 5246 5247 5217 5289 5291
intro 5292
gen 5293
mp 5220 5244 5294
gen 5295
gen 5296
mp 87 5214 5297
intro 5298
+ 127 17
* 5300 5
= 5301 1
* 1 18
* 5 5300
= 5304 1
+ 1602 64
+ 2352 1599
= 5307 1
+ 70 64
+ 163 1599
= 5310 3904
spec 66 1 699
spec 65 5 5312
refl 5309
law 5314
subst 5311 64 59 5313 5315
+ 1 1599
= 5307 5317
spec 65 17 5312
refl 5306
law 5320
subst 5318 1602 70 5319 5321
subst 5308 5309 77 5316 5322
* 5 128
+ 2352 59
= 5324 5325
spec 73 17 2884
spec 5326 5 5327
subst 5305 5306 77 5323 5328
* 5300 1
* 1 5300
= 5330 5331
spec 66 18 699
spec 5332 1 5333
subst 5302 5303 77 5329 5334
gen 5335
gen 5336
gen 5337
mp 81 5299 5338
intro 5339
* 17 4288
* 17 208
+ 69 5342
= 5341 5343
imp 72 5344
all 5345
* 5 1115
+ 59 5227
= 5347 5348
ind 72
* 17 2189
= 5351 1
= 69 1
+ 59 0
+ 69 0
= 5355 5271
refl 5354
law 5357
subst 5356 0 5227 5239 5358
= 1 5355
add0 59
law 5361
subst 5360 5354 59 5362 5358
subst 5353 5354 5348 5359 5363
= 5351 70
refl 5347
law 5366
subst 5365 1115 1 2193 5367
subst 5352 59 5348 5364 5368
mp 5349 5350 5369
* 127 4302
= 5371 1
* 17 9
s 18
* 127 5374
= 5375 1
+ 68 17
* 127 18
+ 5378 127
= 5379 1
+ 71 17
+ 1697 163
+ 5382 127
= 5383 1
+ 70 17
+ 69 5385
+ 163 127
+ 1697 5387
= 5388 1698
* 127 6
= 1 5390
mulS 17 1
law 5392
refl 5342
law 5394
subst 5391 5342 5385 5393 5395
refl 5386
law 5397
subst 5389 5385 5342 5396 5398
+ 5382 1
+ 1697 3904
= 5400 5401
+ 1707 5
+ 5403 1
+ 1707 8
= 5404 5405
all 5406
spec 23 69 699
spec 5407 70 5408
spec 5402 17 5409
subst 5384 5386 5343 5399 5410
= 5379 4087
refl 5377
law 5413
subst 5412 68 71 699 5414
subst 5380 5381 5343 5411 5415
mulS 17 8
law 5417
subst 5376 5377 5343 5416 5418
= 5371 363
addS 5 1
law 5421
refl 5341
law 5423
subst 5420 4288 9 5422 5424
subst 5372 5373 5343 5419 5425
intro 5426
gen 5427
mp 5346 5370 5428
gen 5429
gen 5430
mp 75 5340 5431
intro 5432
* 208 5
= 5216 5434
imp 65 5435
all 5436
= 5193 48
ind 65
= 5227 1
subst 4041 48 0 4039 4043
subst 5440 0 48 5441 5197
mp 5438 5439 5442
= 5260 1
= 5257 1
+ 64 5
* 6 17
= 1 5447
spec 62 1 699
spec 61 5 5449
refl 5434
law 5451
subst 5448 5434 5446 5450 5452
= 5257 42
refl 5255
law 5455
subst 5454 59 64 699 5456
subst 5445 5446 5434 5453 5457
subst 5444 5255 5434 5458 5263
intro 5459
gen 5460
mp 5437 5443 5461
gen 5462
mp 67 5433 5463
intro 5464
* 6 208
+ 5216 208
= 5466 5467
imp 61 5468
all 5469
* 208 0
+ 5193 0
= 5471 5472
ind 61
* 6 0
= 5475 1
+ 5227 0
= 1 5477
add0 5193
law 5479
refl 5472
law 5481
subst 5478 5472 5193 5480 5482
subst 863 5193 5472 5483 5232
mul0 208
law 5485
subst 5476 0 5472 5484 5486
mp 5473 5474 5487
* 183 6
= 5489 1
+ 58 6
* 183 5
+ 5492 183
= 5493 1
+ 60 6
+ 69 5
+ 5496 183
= 5497 1
+ 60 5
s 5499
+ 5496 17
s 5501
= 5502 1
+ 5255 1
s 5504
+ 5257 5
s 5506
= 5507 1
+ 5255 208
+ 5257 6
= 5510 4290
refl 5509
law 5512
subst 5511 5255 5216 5266 5513
= 1 5510
addS 5255 1
law 5516
subst 5515 5509 5505 5517 5513
subst 5508 5509 5467 5514 5518
= 5502 208
+ 5496 1
+ 5271 5
= 5521 5522
+ 1697 5
+ 5524 1
+ 1698 5
= 5525 5526
all 5527
spec 29 59 699
spec 5528 1 5529
spec 5523 5 5530
refl 5500
law 5532
subst 5520 5499 5504 5531 5533
subst 5503 5505 5467 5519 5534
addS 60 5
law 5536
subst 5498 5500 5467 5535 5537
= 5493 4294
refl 5491
law 5540
subst 5539 58 60 699 5541
subst 5494 5495 5467 5538 5542
mulS 6 1
law 5544
subst 5490 5491 5467 5543 5545
intro 5546
gen 5547
mp 5470 5488 5548
gen 5549
mp 63 5465 5550
intro 5551
* 51 208
= 5553 208
imp 56 5554
all 5555
* 51 0
= 5557 0
ind 56
mul0 51
law 5560
mp 5558 5559 5561
* 51 6
= 5563 1
+ 55 51
+ 1171 51
= 5566 1
+ 55 0
s 5568
+ 1171 0
s 5570
= 5571 1
subst 2203 55 1 699 2206
= 5571 208
add0 55
law 5575
refl 5569
law 5577
subst 5574 5568 55 5576 5578
subst 5572 2173 208 5573 5579
addS 55 0
law 5581
subst 5567 5569 208 5580 5582
mulS 51 1
law 5584
subst 5564 5565 208 5583 5585
intro 5586
gen 5587
mp 5556 5562 5588
mp 57 5552 5589
intro 5590
= 2873 1
+ 5193 1
+ 5227 5
= 5594 1
= 5594 13
refl 5593
law 5597
subst 5596 5193 0 5197 5598
subst 5595 2 1 5180 5599
mulS 1 0
law 5601
subst 5592 5593 1 5600 5602
gen 5603
mp 54 5591 5604
intro 5605
* 0 208
= 5607 0
imp 49 5608
all 5609
= 475 0
ind 49
mp 5611 5612 3050
* 0 6
= 5614 1
+ 48 0
+ 4040 0
= 5617 1
add0 48
law 5619
subst 5618 48 0 699 5620
mulS 0 1
law 5622
subst 5615 5616 0 5621 5623
intro 5624
gen 5625
mp 5610 5613 5626
mp 50 5606 5627
intro 5628
= 128 25
= 127 17
imp 5630 5631
= 143 8
= 142 5
imp 5633 5634
all 5635
spec 40 17 699
spec 5636 5 5637
spec 5632 1 5638
= 150 1
= 4381 1
spec 14 5 2183
subst 5641 13 8 5642 699
subst 5640 42 8 5643 4424
mp 36 5639 5644
intro 5645
gen 5646
gen 5647
gen 5648
mp 47 5629 5649
intro 5650
+ 17 208
= 5652 4288
imp 5653 37
imp 38 5654
all 5655
= 2189 1115
imp 5657 119
ind 38
subst 5160 1115 1 2193 699
subst 1648 2189 1 5660 4309
intro 5661
mp 5658 5659 5662
= 4376 9
inj 25 8
law 5665
+ 127 6
= 5667 1
subst 5668 4288 9 5422 699
= 1 5667
addS 17 1
law 5671
refl 5652
law 5673
subst 5670 5652 4376 5672 5674
subst 4379 5652 9 5669 5675
mp 5664 5666 5676
mp 36 699 5677
intro 5678
intro 5679
gen 5680
mp 5656 5663 5681
gen 5682
gen 5683
mp 41 5651 5684
intro 5685
+ 127 18
= 5687 1
+ 5300 5
= 5689 1
+ 4980 1
+ 17 127
+ 5692 1
+ 17 128
= 5693 5694
spec 4512 17 4513
spec 5695 1 5696
= 5689 13
spec 4392 5 4393
refl 19
law 5700
subst 5698 18 4980 5699 5701
subst 5690 5691 31 5697 5702
= 1 5689
+ 5300 1
+ 127 25
= 5705 5706
= 3208 5000
all 5708
spec 23 17 699
spec 5709 5 5710
spec 5707 1 5711
subst 5704 19 20 5712 5701
subst 5688 19 31 5703 5713
gen 5714
gen 5715
gen 5716
mp 35 5686 5717
intro 5718
+ 17 13
+ 150 17
= 1 5721
spec 5709 1 5710
spec 4511 5 5723
refl 26
law 5725
subst 5722 26 5720 5724 5726
= 5687 128
refl 20
law 5729
subst 5728 8 13 4318 5730
subst 5688 5720 26 5727 5731
subst 5690 20 26 5732 5712
gen 5733
gen 5734
gen 5735
mp 30 5719 5736
intro 5737
+ 18 208
+ 17 4288
= 5739 5740
imp 21 5741
all 5742
+ 8 0
+ 5 1115
= 5744 5745
ind 21
+ 18 0
= 5748 1
= 18 25
= 1 2189
refl 1115
law 5752
subst 5751 1115 1 2193 5753
refl 8
law 5755
subst 5750 1 1115 5754 5756
add0 8
law 5758
subst 5749 8 5745 5757 5759
mp 5746 5747 5760
+ 5300 6
= 5762 1
s 19
s 5689
= 5765 1
s 20
s 5687
= 5768 1
+ 17 9
+ 127 5374
= 5771 128
= 1 4302
subst 5773 4288 9 5422 4349
refl 5770
law 5775
subst 5772 9 4288 5774 5776
= 1 5771
addS 17 8
law 5779
subst 5778 5770 5767 5780 5776
subst 5769 5770 5740 5777 5781
= 5765 208
refl 5764
law 5784
subst 5783 19 20 699 5785
subst 5766 5767 5740 5782 5786
addS 18 1
law 5788
subst 5763 5764 5740 5787 5789
intro 5790
gen 5791
mp 5743 5761 5792
gen 5793
gen 5794
mp 24 5738 5795
intro 5796
+ 208 5
= 4288 5798
imp 14 5799
all 5800
= 1115 2
ind 14
+ 0 5
= 1 5804
refl 2
law 5806
subst 5805 2 1 5180 5807
subst 5158 1 2 5808 2193
mp 5802 5803 5809
= 5374 1
s 13
+ 6 17
= 1 5813
spec 11 1 699
spec 10 5 5815
refl 5798
law 5817
subst 5814 5798 5812 5816 5818
= 5374 208
refl 9
law 5821
subst 5820 8 13 699 5822
subst 5811 5812 5798 5819 5823
subst 4303 9 5798 5824 5422
intro 5825
gen 5826
mp 5801 5810 5827
gen 5828
mp 16 5797 5829
intro 5830
+ 6 208
s 4288
= 5832 5833
imp 10 5834
all 5835
+ 208 0
= 5837 2188
ind 10
+ 6 0
= 5840 1
subst 4243 1 1115 5754 4264
add0 208
law 5843
subst 5841 208 2188 5842 5844
mp 5838 5839 5845
+ 183 6
= 5847 1
s 7
s 4304
= 5850 1
s 9
s 5374
= 5853 208
refl 5852
law 5855
subst 5854 9 4288 5774 5856
= 5850 208
refl 5849
law 5859
subst 5858 7 9 699 5860
subst 5851 5852 5833 5857 5861
addS 6 1
law 5863
subst 5848 5849 5833 5862 5864
intro 5865
gen 5866
mp 5836 5846 5867
gen 5868
mp 12 5831 5869
intro 5870
+ 0 208
= 5872 208
imp 3 5873
all 5874
= 3045 0
ind 3
mp 5876 5877 3047
+ 0 6
= 5879 1
s 2
s 5804
= 5882 208
refl 5881
law 5884
subst 5883 2 1 699 5885
addS 0 1
law 5887
subst 5880 5881 208 5886 5888
intro 5889
gen 5890
mp 5875 5878 5891
mp 4 5871 5892"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))) → (((((n1 = (Nat.succ 0)) → False) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))) → (((n1 = (Nat.succ 0)) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))) → (((n1 = (Nat.succ 0)) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))) → (((n1 = (Nat.succ 0)) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False))) → False)) → False)) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n0)) → (((n1 = n0) → ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False)) → False)) → ((((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (∀ n2 : Nat, (((((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → ((((∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → ((∀ n0 : Nat, ((((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) → (((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))) ∧ ((((n1 = (Nat.succ 0)) → False) → (n1 = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))) → (n1 = (Nat.succ 0))) ∧ ((n1 = (Nat.succ 0)) → (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))))))) ∧ ((∀ n0 : Nat, (((∀ n1 : Nat, (((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))) → (n1 = (Nat.succ 0))) ∧ ((n1 = (Nat.succ 0)) → (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))) ∧ (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))) → (n1 = (Nat.succ 0))) ∧ ((n1 = (Nat.succ 0)) → (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))) → (n1 = n0)) ∧ ((n1 = n0) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))) → (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∀ n2 : Nat, ((((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0))))) ∧ (∃ n3 : Nat, ((n2 * n3) = n1))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1))))) → ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0))))) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))))))))) ∧ ((∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n1 : Nat, ((n0 + n1) = 0)) ∧ (∃ n1 : Nat, ((n0 * n1) = 0))))) → False)) ∧ ((∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) ∧ (∃ n1 : Nat, ((n0 * n1) = (Nat.succ 0)))))) → False)) ∧ (∀ n0 : Nat, (((∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))) → False)) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) ∧ ((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))) → False))))))))))))))) :=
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
