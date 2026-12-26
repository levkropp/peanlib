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
= 4 13
imp 108 9
all 109
imp 110 9
* 5 3
= 112 32
imp 113 9
all 114
imp 115 9
= 3 1
imp 117 9
= 3 13
imp 118 119
imp 116 120
all 121
imp 122 9
imp 111 123
imp 124 9
+ 32 3
= 126 1
imp 127 9
all 128
imp 129 9
= 5 0
imp 130 131
= 0 0
imp 133 131
= 24 49
imp 135 9
all 136
imp 137 9
v n8
* 5 139
s 140
+ 141 3
= 142 55
imp 143 9
all 144
imp 145 9
+ 60 140
= 39 147
imp 148 9
all 149
imp 150 9
imp 151 9
imp 146 152
imp 153 9
imp 48 154
imp 138 155
all 156
all 157
v n5
s 159
* 160 5
s 161
= 74 162
imp 163 9
all 164
imp 165 9
* 3 162
+ 167 32
= 13 168
imp 169 9
all 170
imp 171 9
imp 172 9
imp 166 173
imp 174 9
imp 175 9
imp 158 176
imp 177 9
imp 178 9
imp 22 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 9
all 185
imp 186 9
* 3 5
= 188 0
imp 189 9
imp 187 190
imp 191 9
imp 192 9
all 193
imp 194 9
= 4 32
imp 196 9
all 197
imp 198 9
imp 133 9
* 32 3
= 201 5
imp 202 9
all 203
imp 204 9
imp 205 9
imp 200 206
imp 199 207
imp 208 9
imp 195 209
imp 210 9
imp 211 9
imp 134 212
imp 213 9
imp 214 9
imp 132 215
imp 216 9
imp 217 9
all 218
imp 219 9
imp 125 220
imp 125 9
= 3 0
imp 222 223
imp 224 9
imp 221 225
imp 226 9
imp 227 223
all 228
all 229
= 1 0
imp 231 131
= 188 1
imp 233 9
imp 187 234
imp 235 9
imp 236 9
all 237
imp 238 9
imp 231 9
imp 240 206
imp 199 241
imp 242 9
imp 239 243
imp 244 9
imp 245 9
imp 232 246
imp 247 9
imp 248 9
imp 132 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 125 254
imp 255 225
imp 256 9
imp 257 223
all 258
all 259
imp 131 9
imp 223 9
= 4 25
imp 263 9
all 264
imp 265 9
= 112 49
imp 267 9
all 268
imp 269 9
= 3 25
imp 118 271
imp 270 272
all 273
imp 274 9
imp 266 275
imp 276 9
+ 49 3
= 278 1
imp 279 9
all 280
imp 281 9
= 32 0
imp 282 283
* 159 39
= 285 0
imp 286 283
v n9
= 24 288
imp 289 9
all 290
imp 291 9
v n12
* 5 293
s 294
+ 295 3
= 296 55
imp 297 9
all 298
imp 299 9
+ 60 294
= 39 301
imp 302 9
all 303
imp 304 9
imp 305 9
imp 300 306
imp 307 9
imp 48 308
imp 292 309
all 310
all 311
s 49
* 313 5
s 314
= 74 315
imp 316 9
all 317
imp 318 9
* 3 315
+ 320 32
= 13 321
imp 322 9
all 323
imp 324 9
imp 325 9
imp 319 326
imp 327 9
imp 328 9
imp 312 329
imp 330 9
imp 331 9
imp 22 332
imp 333 9
imp 334 9
all 335
imp 336 9
imp 337 9
all 338
imp 339 9
* 25 159
= 188 341
imp 342 9
imp 340 343
imp 344 9
imp 345 9
all 346
imp 347 9
= 4 49
imp 349 9
all 350
imp 351 9
imp 286 9
* 49 3
= 354 5
imp 355 9
all 356
imp 357 9
imp 358 9
imp 353 359
imp 352 360
imp 361 9
imp 348 362
imp 363 9
imp 364 9
imp 287 365
imp 366 9
imp 367 9
imp 284 368
imp 369 9
imp 370 9
all 371
imp 372 9
imp 277 373
imp 277 9
= 13 0
imp 375 376
imp 377 9
imp 374 378
imp 379 9
imp 282 376
= 159 0
imp 382 376
= 24 139
imp 384 9
all 385
imp 386 9
imp 387 309
all 388
all 389
s 25
* 391 5
s 392
= 74 393
imp 394 9
all 395
imp 396 9
* 3 393
+ 398 32
= 13 399
imp 400 9
all 401
imp 402 9
imp 403 9
imp 397 404
imp 405 9
imp 406 9
imp 390 407
imp 408 9
imp 409 9
imp 22 410
imp 411 9
imp 412 9
all 413
imp 414 9
imp 415 9
all 416
imp 417 9
= 188 25
imp 419 9
imp 418 420
imp 421 9
imp 422 9
all 423
imp 424 9
imp 382 9
imp 426 359
imp 352 427
imp 428 9
imp 425 429
imp 430 9
imp 431 9
imp 383 432
imp 433 9
imp 434 9
imp 381 435
imp 436 9
imp 437 9
all 438
imp 439 9
imp 277 440
imp 375 131
imp 442 9
imp 441 443
imp 444 9
imp 282 131
= 39 0
imp 447 131
imp 138 309
all 449
all 450
imp 451 176
imp 452 9
imp 453 9
imp 22 454
imp 455 9
imp 456 9
all 457
imp 458 9
imp 459 9
all 460
imp 461 9
= 188 159
imp 463 9
imp 462 464
imp 465 9
imp 466 9
all 467
imp 468 9
imp 447 9
imp 470 359
imp 352 471
imp 472 9
imp 469 473
imp 474 9
imp 475 9
imp 448 476
imp 477 9
imp 478 9
imp 446 479
imp 480 9
imp 481 9
all 482
imp 483 9
imp 277 484
imp 375 223
imp 486 9
imp 485 487
imp 488 9
+ 5 3
= 13 490
imp 489 491
imp 445 492
imp 380 493
all 494
all 495
all 496
imp 262 497
imp 261 498
all 499
all 500
all 501
imp 283 131
= 188 39
imp 504 9
imp 187 505
imp 506 9
imp 507 9
all 508
imp 509 9
imp 283 9
imp 511 206
imp 199 512
imp 513 9
imp 510 514
imp 515 9
imp 516 9
imp 503 517
imp 518 9
imp 519 9
imp 132 520
imp 521 9
imp 522 9
all 523
imp 524 9
imp 125 525
imp 526 225
imp 527 9
v n10
* 5 529
s 530
+ 531 3
= 532 55
imp 533 9
all 534
imp 535 9
+ 60 530
= 39 537
imp 538 9
all 539
imp 540 9
imp 541 9
imp 536 542
imp 543 9
imp 48 544
imp 138 545
all 546
all 547
+ 75 3
= 549 162
imp 550 9
all 551
imp 552 9
+ 167 39
= 13 554
imp 555 9
all 556
imp 557 9
imp 558 9
imp 553 559
imp 560 9
imp 561 9
imp 548 562
imp 563 9
imp 564 9
imp 22 565
imp 566 9
imp 567 9
all 568
imp 569 9
imp 570 9
all 571
imp 572 9
= 4 159
imp 574 9
all 575
imp 576 9
= 112 25
imp 578 9
all 579
imp 580 9
= 3 159
imp 118 582
imp 581 583
all 584
imp 585 9
imp 577 586
imp 587 9
+ 25 3
= 589 1
imp 590 9
all 591
imp 592 9
imp 593 131
imp 376 131
v n11
* 5 596
s 597
+ 598 3
= 599 55
imp 600 9
all 601
imp 602 9
+ 60 597
= 39 604
imp 605 9
all 606
imp 607 9
imp 608 9
imp 603 609
imp 610 9
imp 48 611
imp 138 612
all 613
all 614
imp 615 176
imp 616 9
imp 617 9
imp 22 618
imp 619 9
imp 620 9
all 621
imp 622 9
imp 623 9
all 624
imp 625 9
= 188 32
imp 627 9
imp 626 628
imp 629 9
imp 630 9
all 631
imp 632 9
imp 376 9
* 25 3
= 635 5
imp 636 9
all 637
imp 638 9
imp 639 9
imp 634 640
imp 266 641
imp 642 9
imp 633 643
imp 644 9
imp 645 9
imp 595 646
imp 647 9
imp 648 9
imp 594 649
imp 650 9
imp 651 9
all 652
imp 653 9
imp 588 654
imp 588 9
imp 656 223
imp 657 9
imp 655 658
imp 659 9
* 13 32
= 3 661
imp 660 662
imp 573 663
all 664
all 665
all 666
imp 528 667
all 668
all 669
all 670
= 112 39
imp 672 9
all 673
imp 674 9
= 3 32
imp 118 676
imp 675 677
all 678
imp 679 9
imp 199 680
imp 681 9
+ 39 3
= 683 1
imp 684 9
all 685
imp 686 9
imp 687 376
* 5 288
s 689
+ 690 3
= 691 55
imp 692 9
all 693
imp 694 9
+ 60 689
= 39 696
imp 697 9
all 698
imp 699 9
imp 700 9
imp 695 701
imp 702 9
imp 48 703
imp 387 704
all 705
all 706
imp 707 407
imp 708 9
imp 709 9
imp 22 710
imp 711 9
imp 712 9
all 713
imp 714 9
imp 715 9
all 716
imp 717 9
imp 718 420
imp 719 9
imp 720 9
all 721
imp 722 9
= 4 39
imp 724 9
all 725
imp 726 9
* 39 3
= 728 5
imp 729 9
all 730
imp 731 9
imp 732 9
imp 426 733
imp 727 734
imp 735 9
imp 723 736
imp 737 9
imp 738 9
imp 383 739
imp 740 9
imp 741 9
imp 688 742
imp 743 9
imp 744 9
all 745
imp 746 9
imp 682 747
imp 682 9
imp 749 131
imp 750 9
imp 748 751
imp 752 9
imp 687 131
imp 138 704
all 755
all 756
imp 757 176
imp 758 9
imp 759 9
imp 22 760
imp 761 9
imp 762 9
all 763
imp 764 9
imp 765 9
all 766
imp 767 9
imp 768 464
imp 769 9
imp 770 9
all 771
imp 772 9
imp 470 733
imp 727 774
imp 775 9
imp 773 776
imp 777 9
imp 778 9
imp 448 779
imp 780 9
imp 781 9
imp 754 782
imp 783 9
imp 784 9
all 785
imp 786 9
imp 682 787
imp 749 223
imp 789 9
imp 788 790
imp 791 9
= 5 3
imp 792 793
imp 753 794
all 795
all 796
all 797
imp 798 793
imp 262 799
imp 261 800
all 801
all 802
imp 528 223
all 804
all 805
imp 262 117
imp 806 807
imp 807 806
imp 809 9
imp 808 810
imp 811 9
all 812
* 13 3
= 814 32
imp 815 9
all 816
imp 817 9
imp 634 9
imp 818 819
imp 820 9
imp 821 9
imp 125 822
imp 823 9
imp 262 824
imp 824 262
imp 826 9
imp 825 827
imp 828 9
imp 528 829
all 830
all 831
all 832
imp 833 9
imp 813 834
imp 835 9
imp 836 9
imp 803 837
imp 838 9
imp 839 9
imp 671 840
imp 841 9
imp 842 9
imp 502 843
imp 844 9
imp 845 9
imp 260 846
imp 847 9
imp 848 9
imp 230 849
imp 850 9
imp 851 9
imp 107 852
imp 853 9"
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
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 128 51
imp 924 89
all 925
imp 926 89
= 5 0
imp 927 928
= 0 0
imp 930 928
= 184 606
imp 932 89
all 933
imp 934 89
* 5 777
s 936
+ 937 1
= 938 288
imp 939 89
all 940
imp 941 89
+ 293 936
= 142 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 942 948
imp 949 89
imp 281 950
imp 935 951
all 952
all 953
* 650 5
s 955
= 752 956
imp 957 89
all 958
imp 959 89
* 1 956
+ 961 127
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 960 967
imp 968 89
imp 969 89
imp 954 970
imp 971 89
imp 972 89
imp 262 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
= 64 0
imp 982 89
imp 981 983
imp 984 89
imp 985 89
all 986
imp 987 89
= 247 127
imp 989 89
all 990
imp 991 89
imp 930 89
= 341 5
imp 994 89
all 995
imp 996 89
imp 997 89
imp 993 998
imp 992 999
imp 1000 89
imp 988 1001
imp 1002 89
imp 1003 89
imp 931 1004
imp 1005 89
imp 1006 89
imp 929 1007
imp 1008 89
imp 1009 928
all 1010
all 1011
all 1012
imp 1009 89
all 1014
imp 1015 89
imp 1016 206
all 1017
all 1018
= 247 17
imp 1020 89
all 1021
imp 1022 89
= 1 51
imp 1024 89
= 1 17
imp 1025 1026
imp 503 1027
all 1028
imp 1029 89
imp 1023 1030
imp 1031 89
imp 1032 1016
imp 1032 89
imp 1034 206
imp 1035 89
imp 1033 1036
imp 1037 89
imp 1038 206
all 1039
all 1040
= 70 5
imp 1042 89
all 1043
imp 1044 89
imp 1045 997
imp 345 1046
all 1047
all 1048
all 1049
* 5 599
s 1051
+ 1052 1
= 1053 288
imp 1054 89
all 1055
imp 1056 89
+ 293 1051
= 142 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
imp 281 1065
imp 266 1066
all 1067
all 1068
= 752 249
imp 1070 89
all 1071
imp 1072 89
+ 254 127
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1069 1082
imp 1083 89
imp 1084 89
imp 262 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 1024
all 1094
all 1095
= 752 889
imp 1097 89
all 1098
imp 1099 89
+ 894 127
= 17 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1100 1106
imp 1107 89
imp 1108 89
imp 883 1109
imp 1110 89
imp 1111 89
imp 262 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
* 1 127
= 5 1121
imp 1122 89
imp 981 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1120 1128
all 1129
all 1130
all 1131
= 649 956
imp 1133 89
all 1134
imp 1135 89
+ 961 142
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 89
imp 954 1145
imp 1146 89
imp 1147 89
imp 262 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 981 119
imp 1156 1157
all 1158
all 1159
all 1160
all 1161
* 5 810
s 1163
+ 1164 1
= 1165 288
imp 1166 89
all 1167
imp 1168 89
+ 293 1163
= 142 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1169 1175
imp 1176 89
imp 281 1177
imp 770 1178
all 1179
all 1180
imp 1181 864
imp 1182 89
imp 1183 89
imp 262 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
+ 777 599
= 184 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 1178
all 1198
all 1199
* 282 127
s 1201
+ 1202 1
+ 599 142
s 1204
* 1205 5
s 1206
= 1203 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 1201
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1200 1221
imp 1222 89
imp 1223 89
imp 262 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1192 1232
all 1233
all 1234
imp 875 1235
all 1236
all 1237
all 1238
= 184 777
imp 1240 89
all 1241
imp 1242 89
imp 1243 1178
all 1244
all 1245
* 876 5
s 1247
= 649 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 142
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
imp 1246 1262
imp 1263 89
imp 1264 89
imp 262 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 935 1178
all 1274
all 1275
imp 1276 970
imp 1277 89
imp 1278 89
imp 262 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 1045
imp 1273 1288
imp 147 1289
all 1290
all 1291
all 1292
all 1293
all 1294
= 17 0
imp 1296 89
* 436 1
= 1298 163
imp 1299 89
all 1300
imp 1301 89
imp 1302 1045
imp 1297 1303
all 1304
all 1305
all 1306
= 247 282
imp 1308 89
all 1309
imp 1310 89
v n10
* 5 1312
s 1313
+ 1314 1
= 1315 288
imp 1316 89
all 1317
imp 1318 89
+ 293 1313
= 142 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 281 1327
imp 935 1328
all 1329
all 1330
imp 1331 970
imp 1332 89
imp 1333 89
imp 262 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
= 64 127
imp 1342 1343
all 1344
* 282 1
= 1346 5
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
= 184 810
imp 1352 89
all 1353
imp 1354 89
imp 1355 1328
all 1356
all 1357
s 606
* 1359 5
s 1360
= 752 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 127
= 17 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
imp 1374 89
imp 1358 1375
imp 1376 89
imp 1377 89
imp 262 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 584
all 1387
= 143 17
imp 1389 89
all 1390
imp 1391 89
imp 1388 1392
imp 1392 1388
imp 1394 89
imp 1393 1395
imp 1396 89
imp 1351 1397
imp 1345 1398
imp 1297 1399
imp 1311 1400
all 1401
all 1402
all 1403
all 1404
all 1405
+ 282 1
= 1407 51
imp 1408 89
all 1409
imp 1410 89
imp 1411 1296
= 127 0
imp 1413 1296
imp 1243 1328
all 1415
all 1416
= 752 1248
imp 1418 89
all 1419
imp 1420 89
+ 1253 127
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 1417 1430
imp 1431 89
imp 1432 89
imp 262 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
* 1 17
= 1442 142
imp 1443 89
imp 1441 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1413 89
= 1346 17
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1450 1455
imp 1311 1456
imp 1457 89
imp 1449 1458
imp 1459 89
imp 1460 89
imp 1414 1461
imp 1462 89
imp 1463 89
imp 1412 1464
imp 1465 89
imp 1287 1343
imp 1466 1467
all 1468
all 1469
all 1470
all 1471
all 1472
= 143 51
imp 1474 89
all 1475
imp 1476 89
imp 1477 928
imp 1296 928
imp 1343 89
imp 1287 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
= 247 142
imp 1486 89
all 1487
imp 1488 89
* 142 1
= 1490 5
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1297 1495
imp 1489 1496
imp 1497 89
imp 1485 1498
imp 1499 89
imp 1500 89
imp 1479 1501
imp 1502 89
imp 1503 89
imp 1478 1504
imp 1505 89
all 1467
imp 1506 1507
all 1508
all 1509
all 1510
all 1511
imp 1506 1497
all 1513
all 1514
all 1515
all 1516
imp 1287 584
all 1518
imp 1506 1519
all 1520
all 1521
all 1522
all 1523
imp 1506 1478
all 1525
all 1526
all 1527
all 1528
+ 599 1
= 1530 51
imp 1531 89
all 1532
imp 1533 89
imp 1534 1413
= 142 0
imp 1536 1413
v n11
* 5 1538
s 1539
+ 1540 1
= 1541 288
imp 1542 89
all 1543
imp 1544 89
+ 293 1539
= 142 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 281 1553
imp 1355 1554
all 1555
all 1556
imp 1557 1375
imp 1558 89
imp 1559 89
imp 262 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
= 1121 282
imp 1569 89
imp 1568 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
= 247 599
imp 1576 89
all 1577
imp 1578 89
imp 1536 89
* 599 1
= 1581 127
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1580 1586
imp 1579 1587
imp 1588 89
imp 1575 1589
imp 1590 89
imp 1591 89
imp 1537 1592
imp 1593 89
imp 1594 89
imp 1535 1595
imp 1596 89
imp 1534 928
imp 1536 928
imp 935 1554
all 1600
all 1601
imp 1602 970
imp 1603 89
imp 1604 89
imp 262 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 64 282
imp 1614 89
imp 1613 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
= 1581 5
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1580 1625
imp 1579 1626
imp 1627 89
imp 1620 1628
imp 1629 89
imp 1630 89
imp 1599 1631
imp 1632 89
imp 1633 89
imp 1598 1634
imp 1635 89
= 127 5
imp 1636 1637
imp 1597 1638
all 1639
all 1640
all 1641
all 1642
all 1643
all 1644
imp 1045 89
imp 1506 89
all 1647
imp 1648 89
imp 1649 206
all 1650
imp 1646 1651
all 1652
all 1653
imp 207 123
imp 1045 1655
all 1656
all 1657
= 48 5
imp 1659 89
all 1660
imp 1661 89
imp 1662 206
all 1663
imp 371 119
imp 1045 1665
all 1666
all 1667
= 59 51
imp 1669 89
all 1670
imp 1671 89
imp 1672 1024
all 1673
= 25 51
imp 1675 89
all 1676
imp 1677 89
imp 1678 1651
all 1679
all 1680
= 51 0
imp 1682 928
= 64 51
imp 1684 89
imp 981 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1682 89
imp 1691 998
imp 992 1692
imp 1693 89
imp 1690 1694
imp 1695 89
imp 1696 89
imp 1683 1697
imp 1698 89
imp 1699 89
imp 929 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 206
all 1706
all 1707
imp 1032 1705
imp 1709 1036
imp 1710 89
imp 1711 206
all 1712
all 1713
imp 1636 89
all 1715
imp 1716 89
imp 1717 1026
all 1718
imp 1506 1719
all 1720
all 1721
all 1722
all 1723
imp 231 89
all 1725
imp 1726 89
imp 1727 206
all 1728
imp 371 371
imp 102 1730
all 1731
imp 1732 89
imp 92 1733
imp 1734 89
imp 1735 89
imp 102 1736
imp 1737 89
all 1738
+ 69 1
= 1740 127
imp 1741 89
imp 510 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 332 1750
all 1751
all 1752
= 1 127
imp 1296 1754
+ 341 5
= 1756 142
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 510 1761
imp 1762 89
imp 580 1763
imp 1764 89
imp 1755 1765
imp 1766 89
imp 1744 1767
all 1768
all 1769
all 1770
all 1771
imp 928 1026
+ 70 5
= 1774 127
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 466 1779
imp 1780 89
imp 328 1781
imp 1782 89
imp 1773 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
all 1788
all 1789
imp 503 371
imp 584 1791
all 1792
imp 1793 89
imp 371 1794
imp 1795 89
imp 1796 89
imp 503 1797
imp 1798 89
imp 584 371
imp 503 1800
all 1801
imp 1802 89
imp 503 1803
imp 1804 89
imp 1805 89
imp 371 1806
imp 1807 89
imp 1799 1808
all 1809
all 1810
all 1811
= 341 18
imp 1813 89
all 1814
imp 1815 89
imp 1816 997
imp 345 1817
all 1818
all 1819
all 1820
imp 1816 345
imp 997 1822
all 1823
all 1824
all 1825
+ 17 163
+ 0 341
= 1827 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 1045
all 1836
all 1837
* 282 5
+ 142 1839
+ 127 1346
= 1840 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
+ 127 1839
+ 17 1346
= 1849 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
= 1840 1850
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1857 1864
imp 1848 1865
all 1866
all 1867
all 1868
all 1869
* 142 5
+ 127 1871
+ 17 1490
= 1872 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
+ 17 1871
+ 127 1490
= 1881 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1880 1889
all 1890
all 1891
all 1892
= 1490 127
imp 1894 89
all 1895
imp 1896 89
imp 1880 1857
imp 1897 1898
all 1899
all 1900
all 1901
all 1902
imp 1045 1835
all 1904
all 1905
imp 455 371
imp 584 1907
all 1908
imp 1909 89
imp 584 1910
imp 1911 89
imp 1912 89
imp 503 1913
imp 1914 89
imp 503 1907
all 1916
imp 1917 89
imp 584 1918
imp 1919 89
imp 1920 89
imp 371 1921
imp 1922 89
imp 1915 1923
imp 1848 1924
all 1925
all 1926
all 1927
all 1928
= 7 142
imp 1930 89
all 1931
imp 1932 89
+ 436 1
= 1934 142
imp 1935 89
imp 1933 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 580 1941
imp 1942 89
imp 1479 1943
imp 1944 89
imp 1744 1945
all 1946
all 1947
all 1948
all 1949
imp 928 206
imp 328 1747
imp 1952 89
imp 1951 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
all 1958
all 1959
= 752 282
imp 1961 89
all 1962
imp 1963 89
* 142 127
+ 1965 17
= 1966 282
imp 1967 89
imp 1964 1968
imp 1969 89
= 7 282
imp 1971 89
all 1972
imp 1973 89
+ 1871 1
= 1975 282
imp 1976 89
imp 1974 1977
imp 1978 89
= 17 1
imp 1980 89
imp 1637 1981
imp 1982 89
imp 1979 1983
imp 1970 1984
all 1985
all 1986
all 1987
all 1988
all 1989
all 1990
imp 1767 1744
imp 1945 1992
imp 580 1993
all 1994
all 1995
all 1996
all 1997
imp 1767 1741
imp 1945 1999
all 2000
all 2001
all 2002
all 2003
+ 142 341
= 1827 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1785 2012
all 2013
all 2014
all 2015
= 5 17
imp 1413 2017
= 184 142
imp 2019 89
all 2020
imp 2021 89
+ 1490 17
= 2023 127
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 447 2030
imp 2031 89
imp 2018 2032
imp 2033 89
imp 455 1800
all 2035
imp 2036 89
imp 503 2037
imp 2038 89
imp 2039 89
imp 584 2040
imp 2041 89
imp 1923 2042
imp 2034 2043
all 2044
all 2045
all 2046
all 2047
imp 1799 89
all 2049
imp 2050 89
imp 462 2051
all 2052
all 2053
all 2054
all 2051
all 2056
imp 1045 1302
all 2058
all 2059
all 2060
= 341 282
imp 2062 89
all 2063
imp 2064 89
= 341 142
imp 2066 89
all 2067
imp 2068 89
= 59 599
imp 2070 89
all 2071
imp 2072 89
imp 455 584
imp 2073 2074
all 2075
imp 2076 89
imp 2069 2077
imp 2078 89
imp 2079 89
imp 2065 2080
imp 2081 89
* 17 282
= 59 2083
imp 2084 89
all 2085
imp 2086 89
* 17 142
= 59 2088
imp 2089 89
all 2090
imp 2091 89
* 17 127
= 59 2093
imp 2094 89
all 2095
imp 2096 89
imp 2092 2097
imp 2087 2098
imp 2082 2099
all 2100
all 2101
all 2102
all 2103
all 2104
imp 119 1045
all 2106
all 2107
imp 371 1024
imp 503 2109
all 2110
= 55 17
imp 2112 89
all 2113
imp 2114 89
imp 371 1672
imp 503 2116
all 2117
imp 2118 89
imp 97 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2111 2124
all 2125
all 2126
imp 503 1024
imp 371 2128
all 2129
= 59 436
imp 2131 89
all 2132
imp 2133 89
imp 2134 503
imp 503 2134
imp 2136 89
imp 2135 2137
imp 2138 89
imp 2130 2139
all 2140
all 2141
all 2142
imp 584 1024
imp 371 2144
all 2145
imp 2134 371
imp 371 2134
imp 2148 89
imp 2147 2149
imp 2150 89
imp 2146 2151
all 2152
all 2153
all 2154
imp 1025 1754
imp 584 2156
all 2157
imp 2158 89
imp 992 2159
imp 2160 89
imp 345 89
imp 349 89
imp 998 2163
imp 2162 2164
imp 2161 2165
all 2166
all 2167
all 2168
= 247 606
imp 2170 89
all 2171
imp 2172 89
= 59 777
imp 2174 89
all 2175
imp 2176 89
= 1 606
imp 1025 2178
imp 2177 2179
all 2180
imp 2181 89
imp 2173 2182
imp 2183 89
= 282 0
imp 2185 89
+ 606 1
= 2187 51
imp 2188 89
all 2189
imp 2190 89
imp 2191 1413
imp 2185 1413
v n12
* 5 2194
s 2195
+ 2196 1
= 2197 288
imp 2198 89
all 2199
imp 2200 89
+ 293 2195
= 142 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2201 2207
imp 2208 89
imp 281 2209
imp 1355 2210
all 2211
all 2212
imp 2213 1375
imp 2214 89
imp 2215 89
imp 262 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
= 1442 599
imp 2225 89
imp 2224 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
* 606 1
= 2232 17
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2186 2237
imp 2173 2238
imp 2239 89
imp 2231 2240
imp 2241 89
imp 2242 89
imp 2193 2243
imp 2244 89
imp 2245 89
imp 2192 2246
imp 2247 89
imp 2191 1296
imp 1536 1296
imp 1243 2210
all 2251
all 2252
imp 2253 1430
imp 2254 89
imp 2255 89
imp 262 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 1615
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
= 2232 5
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 1580 2274
imp 2173 2275
imp 2276 89
imp 2269 2277
imp 2278 89
imp 2279 89
imp 2250 2280
imp 2281 89
imp 2282 89
imp 2249 2283
imp 2284 89
+ 127 17
= 2286 0
imp 2191 2287
* 282 142
= 2289 0
imp 2290 2287
+ 810 777
= 184 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 2210
all 2297
all 2298
+ 606 599
s 2300
* 2301 5
s 2302
= 752 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 127
= 17 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
imp 2316 89
imp 2299 2317
imp 2318 89
imp 2319 89
imp 262 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
* 1 69
* 599 282
= 2329 2330
imp 2331 89
imp 2328 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2290 89
= 2232 69
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2338 2343
imp 2173 2344
imp 2345 89
imp 2337 2346
imp 2347 89
imp 2348 89
imp 2291 2349
imp 2350 89
imp 2351 89
imp 2288 2352
imp 2353 89
imp 2285 2354
imp 2248 2355
imp 1580 2356
imp 2186 2357
imp 2184 2358
all 2359
all 2360
all 2361
all 2362
all 2363
all 2364
all 2365
imp 928 89
imp 2290 1413
= 64 2330
imp 2369 89
imp 2224 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2338 2274
imp 2173 2376
imp 2377 89
imp 2375 2378
imp 2379 89
imp 2380 89
imp 2368 2381
imp 2382 89
imp 2383 89
imp 2192 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2185 1296
= 64 599
imp 2391 89
imp 2264 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2186 2274
imp 2173 2398
imp 2399 89
imp 2397 2400
imp 2401 89
imp 2402 89
imp 2390 2403
imp 2404 89
imp 2405 89
imp 2249 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2191 928
imp 935 2210
all 2413
all 2414
imp 2415 970
imp 2416 89
imp 2417 89
imp 262 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 1615
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 2277
imp 2432 89
imp 2433 89
imp 1599 2434
imp 2435 89
imp 2436 89
imp 2412 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
= 17 8
imp 2442 2443
imp 2411 2444
imp 2389 2445
all 2446
all 2447
all 2448
imp 207 2449
imp 2367 2450
imp 2161 2451
all 2452
all 2453
all 2454
= 59 606
imp 2456 89
all 2457
imp 2458 89
= 1 599
imp 1025 2460
imp 2459 2461
all 2462
imp 2463 89
imp 1579 2464
imp 2465 89
imp 2466 2389
imp 2466 89
imp 2468 1296
imp 2469 89
imp 2467 2470
imp 2471 89
imp 2466 2411
imp 2468 928
imp 2474 89
imp 2473 2475
imp 2476 89
imp 2466 2442
imp 2468 206
imp 2479 89
imp 2478 2480
imp 2481 89
imp 2482 2443
imp 2477 2483
imp 2472 2484
all 2485
all 2486
all 2487
imp 207 2488
imp 2367 2489
all 2490
all 2491
all 2492
= 649 127
imp 2494 89
all 2495
imp 2496 89
s 161
+ 2498 1
= 2499 163
imp 2500 89
all 2501
imp 2502 89
imp 123 2503
imp 328 2504
imp 2497 2505
all 2506
all 2507
all 2508
all 2509
imp 1649 89
all 2511
imp 2512 89
all 2513
all 2514
imp 1413 928
= 64 142
imp 2517 89
imp 981 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 1450 998
imp 992 2524
imp 2525 89
imp 2523 2526
imp 2527 89
imp 2528 89
imp 2516 2529
imp 2530 89
imp 2531 89
imp 929 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 1032 2537
imp 2538 1036
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
all 2543
all 2544
imp 875 332
all 2546
all 2547
imp 332 2548
all 2549
* 5 0
s 2551
+ 2552 1
= 2553 288
imp 2554 89
all 2555
imp 2556 89
+ 293 2551
= 142 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2557 2563
imp 2564 89
imp 281 2565
imp 880 2566
all 2567
all 2568
imp 2569 1109
imp 2570 89
imp 2571 89
imp 262 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 206
all 2581
all 2582
imp 1331 1145
imp 2584 89
imp 2585 89
imp 262 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 1 282
imp 1025 2595
imp 2073 2596
all 2597
imp 2598 89
imp 1311 2599
imp 2600 89
imp 1613 1480
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 1297 1625
imp 1579 2607
imp 2608 89
imp 2606 2609
imp 2610 89
imp 2611 89
imp 1479 2612
imp 2613 89
imp 2614 89
imp 1598 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2601 2620
imp 2601 89
imp 2622 206
imp 2623 89
imp 2621 2624
imp 2625 89
= 1 2093
imp 2626 2627
imp 2594 2628
all 2629
all 2630
all 2631
imp 2540 2632
all 2633
all 2634
all 2635
= 247 5
imp 2637 89
all 2638
imp 2639 89
= 1 5
imp 1025 2641
imp 371 2642
all 2643
imp 2644 89
imp 2640 2645
imp 2646 89
imp 2647 89
imp 2641 89
imp 2649 89
imp 1025 2650
imp 2651 89
imp 2652 89
imp 371 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2648 2658
imp 2640 2659
all 2660
imp 207 2367
imp 1045 2662
all 2663
all 2664
imp 466 89
imp 2640 2666
imp 2667 89
imp 2668 89
imp 371 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2648 2674
imp 2640 2675
all 2676
* 0 0
+ 2678 1
= 2679 0
imp 2680 89
all 2681
imp 2682 89
* 51 51
= 319 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 201 89
imp 2692 219
all 2693
all 2694
s 427
+ 2696 1
* 6 6
= 2697 2698
imp 2699 89
all 2700
imp 2701 89
all 2702
+ 427 1
= 2704 427
imp 2705 89
all 2706
imp 2707 89
imp 2702 89
imp 2708 2709
imp 2710 89
all 2711
= 2704 17
imp 2713 89
all 2714
imp 2715 89
= 184 2698
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2716 2721
imp 2722 89
= 2704 386
imp 2724 89
all 2725
imp 2726 89
s 386
+ 2728 1
= 2729 2698
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2723 2739
all 2740
all 2741
imp 2723 89
all 2743
imp 2744 89
all 2745
= 5 51
imp 2747 89
imp 202 2648
imp 2748 2749
imp 1045 2750
all 2751
all 2752
imp 201 2648
imp 1023 2754
imp 1045 2755
all 2756
all 2757
= 7 427
imp 2759 89
all 2760
imp 2761 89
imp 2640 2762
all 2763
imp 2723 466
imp 1023 2765
all 2766
all 2767
all 2765
imp 2640 2769
all 2770
* 17 17
+ 2772 1
= 2773 127
imp 2774 89
all 2775
imp 2776 89
= 2704 127
imp 2778 89
all 2779
imp 2780 89
= 752 2698
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2781 2786
imp 2787 89
imp 2788 123
imp 2777 2789
all 2790
all 2791
all 2792
all 2789
imp 371 89
imp 2794 2795
imp 2640 2796
all 2797
imp 2798 89
imp 2640 2799
imp 2800 89
imp 2647 2801
imp 2801 2647
imp 2803 89
imp 2802 2804
imp 2805 89
all 2806
imp 503 89
imp 219 2808
imp 2640 2809
all 2810
imp 2811 1032
imp 2720 2812
imp 1023 2813
all 2814
all 2815
= 247 246
imp 2817 89
all 2818
imp 2819 89
= 59 246
imp 2821 89
all 2822
imp 2823 89
= 1 246
imp 1025 2825
imp 2824 2826
all 2827
imp 2828 89
imp 2820 2829
imp 2830 89
imp 2647 2795
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 1025 2836
all 2837
imp 2540 206
all 2839
imp 2795 2840
all 2841
all 2842
imp 2540 332
all 2844
imp 2845 371
all 2846
all 2847
imp 981 371
all 2849
imp 1411 928
imp 1342 1480
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 1297 1351
imp 1311 2857
imp 2858 89
imp 2856 2859
imp 2860 89
imp 2861 89
imp 1479 2862
imp 2863 89
imp 2864 89
imp 2851 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 136
all 2871
imp 2850 2872
imp 2872 2850
imp 2874 89
imp 2873 2875
imp 2876 89
imp 207 2877
imp 992 2878
all 2879
all 2880
all 2881
imp 1441 2518
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 1450 1351
imp 1311 2888
imp 2889 89
imp 2887 2890
imp 2891 89
imp 2892 89
imp 1414 2893
imp 2894 89
imp 2895 89
imp 1412 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 1342 2518
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 2890
imp 2907 89
imp 2908 89
imp 2516 2909
imp 2910 89
imp 2911 89
imp 2851 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 119
imp 2901 2918
all 2919
all 2920
all 2921
all 2922
= 1 142
imp 1025 2924
imp 455 2925
all 2926
imp 2927 89
imp 1489 2928
imp 2929 89
imp 2930 2870
imp 2930 89
imp 2932 206
imp 2933 89
imp 2931 2934
imp 2935 89
imp 2936 136
all 2937
imp 2850 2938
imp 2938 2850
imp 2940 89
imp 2939 2941
imp 2942 89
imp 207 2943
imp 2161 2944
all 2945
all 2946
all 2947
= 184 51
imp 2949 89
all 2950
imp 2951 89
imp 2952 302
all 2953
all 2954
* 246 5
s 2956
= 752 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 127
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 2970 89
imp 2955 2971
imp 2972 89
imp 2973 89
imp 262 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
all 2982
imp 2161 1649
imp 2161 89
imp 2985 206
imp 2986 89
imp 2984 2987
imp 2988 89
imp 2989 332
all 2990
imp 1045 2991
imp 2991 1045
imp 2993 89
imp 2992 2994
imp 2995 89
imp 207 2996
imp 1032 2997
all 2998
all 2999
imp 371 2845
imp 2367 3001
imp 2647 3002
all 3003
all 3004
imp 1477 1296
imp 1246 1430
imp 3007 89
imp 3008 89
imp 262 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 2392
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 2186 1495
imp 1489 3023
imp 3024 89
imp 3022 3025
imp 3026 89
imp 3027 89
imp 2390 3028
imp 3029 89
imp 3030 89
imp 3006 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 2161 3036
imp 2985 928
imp 3038 89
imp 3037 3039
imp 3040 89
imp 1287 1615
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 1580 1495
imp 1489 3047
imp 3048 89
imp 3046 3049
imp 3050 89
imp 3051 89
imp 1599 3052
imp 3053 89
imp 3054 89
imp 1478 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 2161 3060
imp 3061 2987
imp 3062 89
imp 3063 123
imp 3041 3064
all 3065
all 3066
imp 2647 3067
all 3068
imp 3069 1045
imp 207 3070
all 3071
imp 207 3072
all 3073
imp 3017 1615
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 3049
imp 3080 89
imp 3081 89
imp 2250 3082
imp 3083 89
imp 3084 89
imp 3006 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 2161 3090
imp 3091 3039
imp 3092 89
imp 875 584
imp 3093 3094
all 3095
all 3096
all 3097
all 3098
imp 1534 1296
imp 1243 1554
all 3101
all 3102
imp 3103 1430
imp 3104 89
imp 3105 89
imp 262 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 1615
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 1628
imp 3120 89
imp 3121 89
imp 2250 3122
imp 3123 89
imp 3124 89
imp 3100 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 2601 3130
imp 2622 928
imp 3132 89
imp 3131 3133
imp 3134 89
imp 1613 2518
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 1450 1625
imp 1579 3141
imp 3142 89
imp 3140 3143
imp 3144 89
imp 3145 89
imp 2516 3146
imp 3147 89
imp 3148 89
imp 1598 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 2601 3154
imp 3155 2624
imp 3156 89
imp 3157 123
imp 3135 3158
all 3159
all 3160
imp 207 3161
imp 2367 3162
imp 1045 3163
all 3164
all 3165
all 3166
imp 1045 3069
imp 3168 89
imp 3070 3169
imp 3170 89
imp 207 3171
imp 2367 3172
all 3173
all 3174
imp 3063 119
imp 3041 3176
all 3177
all 3178
all 3179
imp 3180 119
imp 207 3181
imp 2367 3182
all 3183
all 3184
all 2840
imp 207 1024
imp 3186 3187
imp 3187 3186
imp 3189 89
imp 3188 3190
imp 3191 89
all 3192
imp 2648 2840
all 3194
all 3195
imp 2540 207
all 3197
imp 3198 371
all 3199
all 3200
imp 3093 3176
all 3202
all 3203
all 3204
all 3205
= 70 127
imp 3207 89
all 3208
imp 3209 89
imp 1297 89
imp 3210 3211
imp 3212 89
imp 3213 89
imp 1032 3214
imp 3215 89
imp 207 3216
imp 3216 207
imp 3218 89
imp 3217 3219
imp 3220 89
imp 2540 3221
all 3222
all 3223
all 3224
imp 3225 89
imp 3193 3226
imp 3227 89
imp 3228 89
imp 3185 3229
imp 3230 89
imp 3231 89
imp 2636 3232
imp 3233 89
imp 3234 89
imp 2493 3235
imp 3236 89
imp 3237 89
imp 1714 3238
imp 3239 89
imp 3240 89
imp 1041 3241
imp 3242 89
hyp
mp 923 3244 3244
mp 1041 3244 3244
mp 1714 3244 3244
mp 2493 3244 3244
mp 2636 3244 3244
mp 3185 3244 3244
mp 3193 3244 3244
mp 3225 3251 3244
intro 3252
mp 3228 3250 3253
intro 3254
mp 3231 3249 3255
intro 3256
mp 3234 3248 3257
intro 3258
mp 3237 3247 3259
intro 3260
mp 3240 3246 3261
intro 3262
mp 3243 3245 3263
intro 3264
intro 3265
imp 3063 206
imp 2185 928
imp 981 2392
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 2186 998
imp 992 3274
imp 3275 89
imp 3273 3276
imp 3277 89
imp 3278 89
imp 3268 3279
imp 3280 89
imp 3281 89
imp 929 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 1032 3287
imp 3288 1036
imp 3289 89
imp 3290 206
all 3291
imp 2648 3292
spec 3195 17 3244
spec 3293 5 3294
mp 1034 3295 3244
spec 3267 1 3296
mp 2540 3297 3244
mp 206 3244 3298
intro 3299
dne 3300
mp 1032 3244 3301
imp 3063 207
all 3303
imp 3290 207
all 3305
imp 3306 584
spec 3200 17 3244
spec 3307 5 3308
imp 1411 1413
imp 1386 2392
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 2186 1351
imp 1311 3316
imp 3317 89
imp 3315 3318
imp 3319 89
imp 3320 89
imp 2193 3321
imp 3322 89
imp 3323 89
imp 3310 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 2930 3329
imp 2932 1296
imp 3331 89
imp 3330 3332
imp 3333 89
imp 1342 2392
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 3318
imp 3340 89
imp 3341 89
imp 3268 3342
imp 3343 89
imp 3344 89
imp 2851 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 2930 3350
imp 3351 2934
imp 3352 89
imp 3353 1980
imp 3334 3354
= 599 0
imp 3356 1296
= 64 606
imp 3358 89
imp 3114 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3356 89
imp 3365 1625
imp 1579 3366
imp 3367 89
imp 3364 3368
imp 3369 89
imp 3370 89
imp 3357 3371
imp 3372 89
imp 3373 89
imp 3100 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2601 3379
imp 3380 3133
imp 3381 89
imp 3356 928
imp 1613 3359
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 3368
imp 3389 89
imp 3390 89
imp 3383 3391
imp 3392 89
imp 3393 89
imp 1598 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 2601 3399
imp 3400 2624
imp 3401 89
imp 3402 119
imp 3382 3403
all 3404
= 606 0
imp 3406 1296
= 64 777
imp 3408 89
imp 3017 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3406 89
imp 3415 1495
imp 1489 3416
imp 3417 89
imp 3414 3418
imp 3419 89
imp 3420 89
imp 3407 3421
imp 3422 89
imp 3423 89
imp 3006 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 2161 3429
imp 3430 3039
imp 3431 89
imp 3406 928
imp 1287 3409
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 3418
imp 3439 89
imp 3440 89
imp 3433 3441
imp 3442 89
imp 3443 89
imp 1478 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 2161 3449
imp 3450 2987
imp 3451 89
imp 3452 119
imp 3432 3453
all 3454
all 3455
spec 3205 127 3244
spec 3456 17 3457
spec 3405 5 3458
spec 3355 1 3459
mp 3093 3460 3244
mp 3063 3461 3244
subst 207 5 1 3462 3244
intro 3463
gen 3464
mp 3304 3309 3465
mp 3210 3244 3466
imp 1287 983
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 993 1495
imp 1489 3473
imp 3474 89
imp 3472 3475
imp 3476 89
imp 3477 89
imp 931 3478
imp 3479 89
imp 3480 89
imp 1478 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 2161 3486
imp 3487 2987
imp 3488 89
imp 3489 206
spec 1040 5 3244
spec 3490 1 3491
imp 928 1296
= 64 17
imp 3494 89
imp 3017 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 2367 1495
imp 1489 3501
imp 3502 89
imp 3500 3503
imp 3504 89
imp 3505 89
imp 3493 3506
imp 3507 89
imp 3508 89
imp 3006 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 2161 3514
imp 3515 3039
imp 3516 89
subst 3517 17 0 3244 3244
mp 1038 3492 3518
mp 206 3244 3519
intro 3520
mp 1297 3467 3521
intro 3522
mp 3213 3302 3523
intro 3524
intro 3525
mp 3217 3244 3526
= 0 1
imp 3528 89
imp 332 3529
spec 204 0 3244
spec 3530 1 3531
imp 3063 332
imp 3290 332
all 3534
imp 584 3535
imp 1450 3536
imp 2647 3537
spec 3004 17 3244
spec 3538 5 3539
mp 1032 3540 3244
mp 1297 3541 3244
mp 3210 3542 3244
spec 3533 1 3543
mp 2540 3544 3244
mp 332 3532 3545
refl 1
law 3547
subst 2641 1 0 3244 3548
mp 3528 3546 3549
intro 3550
intro 3551
mp 1297 3244 3244
intro 3553
intro 3554
mp 3212 3244 3555
intro 3556
dne 3557
mp 1297 3552 3558
intro 3559
mp 3210 3244 3244
intro 3561
intro 3562
mp 3212 3244 3563
intro 3564
dne 3565
mp 3210 3560 3566
intro 3567
mp 3213 3244 3244
intro 3569
intro 3570
mp 3215 3244 3571
intro 3572
dne 3573
mp 3213 3568 3574
intro 3575
mp 1032 3244 3244
intro 3577
intro 3578
mp 3215 3244 3579
intro 3580
dne 3581
mp 1032 3576 3582
intro 3583
mp 3216 3584 3244
intro 3585
mp 3218 3527 3586
intro 3587
intro 3588
gen 3589
gen 3590
gen 3591
mp 3225 3266 3592
intro 3593
mp 2986 3244 3244
intro 3595
intro 3596
mp 3062 3244 3597
intro 3598
dne 3599
mp 2985 3600 3244
subst 2641 1 0 3601 3548
mp 3038 3244 3244
intro 3603
intro 3604
mp 3092 3244 3605
intro 3606
dne 3607
mp 2985 3608 3244
subst 1980 0 1 3602 3609
mp 119 3244 3610
intro 3611
imp 3350 1980
imp 3329 3613
imp 3399 119
imp 3379 3615
all 3616
imp 2264 2518
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 1450 2274
imp 2173 3623
imp 3624 89
imp 3622 3625
imp 3626 89
imp 3627 89
imp 1414 3628
imp 3629 89
imp 3630 89
imp 2249 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 2426 2518
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 3625
imp 3642 89
imp 3643 89
imp 2516 3644
imp 3645 89
imp 3646 89
imp 2412 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 119
imp 3636 3653
all 3654
all 3655
spec 2922 17 3244
spec 3656 127 3657
spec 3617 5 3658
spec 3614 1 3659
mp 3091 3244 3244
intro 3661
intro 3662
mp 3092 3244 3663
intro 3664
dne 3665
mp 2161 3666 3244
mp 3090 3660 3667
mp 3061 3244 3244
intro 3669
intro 3670
mp 3062 3244 3671
intro 3672
dne 3673
mp 2161 3674 3244
mp 3060 3668 3675
mp 119 3244 3676
intro 3677
mp 2985 3612 3678
intro 3679
dne 3680
intro 3681
intro 3682
gen 3683
gen 3684
gen 3685
gen 3686
mp 3206 3594 3687
intro 3688
imp 981 1615
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 1580 998
imp 992 3695
imp 3696 89
imp 3694 3697
imp 3698 89
imp 3699 89
imp 1599 3700
imp 3701 89
imp 3702 89
imp 929 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 1032 3708
imp 3709 1036
imp 3710 89
imp 3711 332
all 3712
imp 3713 503
spec 2847 5 3244
spec 3714 1 3715
imp 3529 332
imp 112 3717
spec 225 0 3244
spec 3718 1 3719
spec 112 1 3244
mp 112 3720 3721
spec 3303 1 3244
mp 2540 3723 3244
refl 0
law 3725
subst 206 0 1 3244 3726
mp 206 3724 3727
intro 3728
mp 3529 3722 3729
intro 3730
gen 3731
mp 2845 3716 3732
intro 3733
gen 3734
gen 3735
mp 3201 3689 3736
intro 3737
mp 1035 3244 3244
intro 3739
intro 3740
mp 2539 3244 3741
intro 3742
dne 3743
mp 1034 3744 3244
intro 3745
gen 3746
intro 3747
gen 3748
gen 3749
mp 3196 3738 3750
intro 3751
spec 2837 1 3244
mp 1025 3753 3244
imp 3711 89
all 3755
imp 3756 89
spec 2544 5 3244
spec 3757 1 3758
spec 3292 5 3244
spec 3267 1 3760
mp 2540 3761 3244
subst 2641 1 0 3762 3548
mp 3528 3546 3763
mp 89 3244 3764
intro 3765
gen 3766
mp 2542 3759 3767
intro 3768
dne 3769
intro 3770
mp 371 3244 3244
intro 3772
intro 3773
mp 2832 3244 3774
intro 3775
dne 3776
mp 371 3771 3777
intro 3778
mp 2647 3244 3244
intro 3780
intro 3781
mp 2832 3244 3782
intro 3783
dne 3784
mp 2647 3779 3785
intro 3786
mp 2833 3787 3244
mp 89 3244 3788
intro 3789
gen 3790
mp 2835 3754 3791
intro 3792
dne 3793
intro 3794
dne 3795
intro 3796
intro 3797
mp 3188 3244 3798
mp 207 3244 3244
subst 2641 1 51 3800 3548
spec 1713 1 3244
gen 3802
subst 3186 51 1 3801 3803
mp 3186 3244 3804
intro 3805
spec 1040 1 3244
gen 3807
subst 3186 0 1 3549 3808
mp 3186 3244 3809
intro 3810
mp 207 3806 3811
intro 3812
dne 3813
intro 3814
mp 3189 3799 3815
intro 3816
gen 3817
mp 3193 3752 3818
intro 3819
imp 503 1980
imp 997 3821
spec 1667 5 3244
spec 3822 1 3823
imp 3017 3359
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3365 1495
imp 1489 3830
imp 3831 89
imp 3829 3832
imp 3833 89
imp 3834 89
imp 3357 3835
imp 3836 89
imp 3837 89
imp 3006 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 2161 3843
imp 3844 3039
imp 3845 89
imp 3846 3064
all 3847
all 3848
imp 2647 3849
all 3850
imp 3851 997
imp 997 3851
imp 3853 89
imp 3852 3854
imp 3855 89
imp 207 3856
imp 1297 3857
spec 3174 5 3244
spec 3858 1 3859
mp 2367 3860 3244
mp 207 3861 3244
mp 3070 3244 3244
intro 3863
intro 3864
mp 3170 3862 3865
intro 3866
dne 3867
imp 1980 136
spec 125 5 3244
spec 3869 1 3870
imp 3356 1413
imp 1386 3359
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3365 1351
imp 1311 3878
imp 3879 89
imp 3877 3880
imp 3881 89
imp 3882 89
imp 3872 3883
imp 3884 89
imp 3885 89
imp 3310 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 2930 3891
imp 3892 3332
imp 3893 89
imp 3894 3354
imp 3114 3409
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3415 1625
imp 1579 3901
imp 3902 89
imp 3900 3903
imp 3904 89
imp 3905 89
imp 3407 3906
imp 3907 89
imp 3908 89
imp 3100 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 2601 3914
imp 3915 3133
imp 3916 89
imp 3917 3403
all 3918
= 777 0
imp 3920 1296
= 64 810
imp 3922 89
imp 3017 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3920 89
imp 3929 1495
imp 1489 3930
imp 3931 89
imp 3928 3932
imp 3933 89
imp 3934 89
imp 3921 3935
imp 3936 89
imp 3937 89
imp 3006 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 2161 3943
imp 3944 3039
imp 3945 89
imp 3946 3453
all 3947
all 3948
spec 3949 17 3244
spec 3919 5 3950
spec 3895 1 3951
mp 3041 3952 3244
mp 3063 3953 3244
mp 119 3871 3954
intro 3955
intro 3956
gen 3957
gen 3958
intro 3959
gen 3960
mp 3069 3868 3961
mp 1045 3824 3962
imp 1287 2392
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 3025
imp 3969 89
imp 3970 89
imp 3268 3971
imp 3972 89
imp 3973 89
imp 1478 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 2161 3979
imp 3980 2987
imp 3981 89
imp 3982 123
imp 3093 3983
all 3984
all 3985
imp 2647 3986
all 3987
imp 3988 371
imp 371 3988
imp 3990 89
imp 3989 3991
spec 3174 1 3244
spec 3173 5 3993
mp 207 3994 3244
mp 2367 3995 3244
mp 3989 3244 3244
intro 3997
intro 3998
mp 3992 3996 3999
intro 4000
dne 4001
imp 1441 3359
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 3880
imp 4008 89
imp 4009 89
imp 3357 4010
imp 4011 89
imp 4012 89
imp 1412 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 2930 4018
imp 2932 928
imp 4020 89
imp 4019 4021
imp 4022 89
imp 3353 119
imp 4023 4024
spec 3919 1 3950
spec 4025 5 4026
mp 3982 4027 3244
mp 3093 4028 3244
subst 2641 1 5 4029 3548
mp 119 3871 4030
intro 4031
intro 4032
gen 4033
gen 4034
intro 4035
gen 4036
mp 3988 4002 4037
mp 371 3963 4038
intro 4039
intro 4040
intro 4041
gen 4042
gen 4043
mp 3185 3820 4044
intro 4045
imp 207 3852
spec 3073 5 3244
mp 2367 4048 3244
spec 4047 1 4049
mp 207 4050 3244
mp 3069 4051 3244
intro 4052
mp 3070 3244 4053
imp 2930 2917
imp 4055 2934
imp 4056 89
imp 4057 123
imp 4023 4058
all 4059
all 4060
imp 207 4061
imp 1450 4062
imp 1494 4063
spec 3166 1 3244
spec 3165 17 4065
spec 4064 5 4066
mp 345 4067 3244
mp 1297 4068 3244
mp 2367 4069 3244
intro 4070
gen 4071
intro 4072
mp 3168 4054 4073
intro 4074
intro 4075
intro 4076
gen 4077
gen 4078
mp 3175 4046 4079
intro 4080
mp 2623 3244 3244
intro 4082
intro 4083
mp 3156 3244 4084
intro 4085
dne 4086
mp 2622 4087 3244
subst 2641 1 0 4088 3548
mp 3132 3244 3244
intro 4090
intro 4091
mp 3134 3244 4092
intro 4093
dne 4094
mp 2622 4095 3244
subst 1980 0 1 4089 4096
mp 119 3871 4097
mp 123 3244 4098
intro 4099
imp 2442 136
imp 1342 584
all 4102
all 4101
imp 4103 4104
imp 4104 4103
imp 4106 89
imp 4105 4107
imp 3114 371
all 4109
+ 777 1
= 4111 51
imp 4112 89
all 4113
imp 4114 89
imp 4115 928
v n13
* 5 4117
s 4118
+ 4119 1
= 4120 288
imp 4121 89
all 4122
imp 4123 89
+ 293 4118
= 142 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 281 4132
imp 935 4133
all 4134
all 4135
imp 4136 970
imp 4137 89
imp 4138 89
imp 262 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 1480
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
= 247 777
imp 4153 89
all 4154
imp 4155 89
* 777 1
= 4157 5
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 1297 4162
imp 4156 4163
imp 4164 89
imp 4152 4165
imp 4166 89
imp 4167 89
imp 1479 4168
imp 4169 89
imp 4170 89
imp 4116 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 722
all 4177
imp 4110 4178
imp 4178 4110
imp 4180 89
imp 4179 4181
imp 4182 89
imp 207 4183
imp 1579 4184
imp 2426 371
all 4186
+ 810 1
= 4188 51
imp 4189 89
all 4190
imp 4191 89
imp 4192 928
v n14
* 5 4194
s 4195
+ 4196 1
= 4197 288
imp 4198 89
all 4199
imp 4200 89
+ 293 4195
= 142 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4201 4207
imp 4208 89
imp 281 4209
imp 935 4210
all 4211
all 4212
imp 4213 970
imp 4214 89
imp 4215 89
imp 262 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 1480
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
= 247 810
imp 4230 89
all 4231
imp 4232 89
* 810 1
= 4234 5
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 1297 4239
imp 4233 4240
imp 4241 89
imp 4229 4242
imp 4243 89
imp 4244 89
imp 1479 4245
imp 4246 89
imp 4247 89
imp 4193 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 136
all 4254
imp 4187 4255
imp 4255 4187
imp 4257 89
imp 4256 4258
imp 4259 89
imp 207 4260
imp 2173 4261
all 4262
spec 2881 142 3244
spec 4263 5 4264
spec 4185 17 4265
mp 1311 3244 3244
intro 4267
intro 4268
mp 2600 3244 4269
intro 4270
dne 4271
mp 1311 4266 4272
mp 1297 4273 3244
mp 4105 3244 3244
intro 4275
intro 4276
mp 4108 4274 4277
intro 4278
dne 4279
= 1346 142
imp 4281 89
all 4282
imp 4283 89
= 70 599
imp 4285 89
all 4286
imp 4287 89
imp 1624 1045
imp 4288 4289
spec 1049 1 3244
spec 1048 142 4291
spec 4290 127 4292
imp 2224 2392
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 2400
imp 4299 89
imp 4300 89
imp 2193 4301
imp 4302 89
imp 4303 89
imp 2192 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 2466 4309
imp 4310 2470
imp 4311 89
imp 4115 1536
imp 3356 1536
= 184 1312
imp 4315 89
all 4316
imp 4317 89
imp 4318 4133
all 4319
all 4320
s 777
* 4322 5
s 4323
= 752 4324
imp 4325 89
all 4326
imp 4327 89
* 1 4324
+ 4329 127
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4328 4335
imp 4336 89
imp 4337 89
imp 4321 4338
imp 4339 89
imp 4340 89
imp 262 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 3359
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 3365 4162
imp 4156 4355
imp 4356 89
imp 4354 4357
imp 4358 89
imp 4359 89
imp 4314 4360
imp 4361 89
imp 4362 89
imp 4313 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 2184 4368
imp 2184 89
imp 4370 1413
imp 4371 89
imp 4369 4372
imp 4373 89
imp 3114 2073
imp 4374 4375
= 59 810
imp 4377 89
all 4378
imp 4379 89
= 1 777
imp 1025 4381
imp 4380 4382
all 4383
imp 4384 89
imp 4156 4385
imp 4386 89
imp 4192 1296
imp 1243 4210
all 4389
all 4390
imp 4391 1430
imp 4392 89
imp 4393 89
imp 262 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 3409
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 3415 4239
imp 4233 4408
imp 4409 89
imp 4407 4410
imp 4411 89
imp 4412 89
imp 3407 4413
imp 4414 89
imp 4415 89
imp 4388 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4387 4421
imp 4387 89
imp 4423 928
imp 4424 89
imp 4422 4425
imp 4426 89
imp 770 2210
all 4428
all 4429
imp 4430 864
imp 4431 89
imp 4432 89
imp 262 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 2459
imp 4427 4442
all 4443
imp 875 2177
imp 3946 4445
all 4446
all 4447
spec 3098 142 3244
spec 4448 282 4449
spec 4444 17 4450
spec 4376 1 4451
mp 4312 4452 3244
mp 1342 4453 3244
mp 455 4293 4454
mp 4284 4455 3244
intro 4456
gen 4457
mp 4103 4280 4458
spec 4101 1 4459
mp 3155 3244 3244
intro 4461
intro 4462
mp 3156 3244 4463
intro 4464
dne 4465
mp 2601 4466 3244
mp 3154 4460 4467
mp 123 3244 4468
intro 4469
mp 2622 4100 4470
intro 4471
dne 4472
intro 4473
intro 4474
gen 4475
gen 4476
intro 4477
intro 4478
intro 4479
gen 4480
gen 4481
gen 4482
mp 3167 4081 4483
intro 4484
imp 266 860
all 4486
all 4487
imp 4488 1082
imp 4489 89
imp 4490 89
imp 262 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 266 951
all 4500
all 4501
imp 4502 1082
imp 4503 89
imp 4504 89
imp 262 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 1024
spec 1095 17 3244
spec 4514 1 4515
imp 598 951
all 4517
all 4518
* 386 5
s 4520
= 649 4521
imp 4522 89
all 4523
imp 4524 89
* 1 4521
+ 4526 142
= 17 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4525 4532
imp 4533 89
imp 4534 89
imp 4519 4535
imp 4536 89
imp 4537 89
imp 262 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
subst 4546 5 0 3609 3244
mp 4499 4516 4547
subst 2641 1 51 4548 3548
spec 97 127 3244
subst 455 51 1 4549 4550
mp 584 3244 4551
intro 4552
= 70 282
imp 4554 89
all 4555
imp 4556 89
spec 4555 1 3244
imp 1386 2226
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 2186 1455
imp 1311 4564
imp 4565 89
imp 4563 4566
imp 4567 89
imp 4568 89
imp 2193 4569
imp 4570 89
imp 4571 89
imp 3310 4572
imp 4573 89
imp 3017 1614
imp 4574 4575
imp 1534 1536
imp 4318 1554
all 4578
all 4579
imp 4580 4338
imp 4581 89
imp 4582 89
imp 262 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
= 1442 606
imp 4592 89
imp 4591 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
= 1581 17
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 3365 4603
imp 1579 4604
imp 4605 89
imp 4598 4606
imp 4607 89
imp 4608 89
imp 4314 4609
imp 4610 89
imp 4611 89
imp 4577 4612
imp 4613 89
imp 1386 2391
imp 4614 4615
all 4616
= 1442 777
imp 4618 89
imp 2264 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 3415 2237
imp 2173 4625
imp 4626 89
imp 4624 4627
imp 4628 89
imp 4629 89
imp 3407 4630
imp 4631 89
imp 4632 89
imp 2249 4633
imp 4634 89
imp 1613 3358
imp 4635 4636
all 4637
all 4638
imp 4115 1296
imp 1243 4133
all 4641
all 4642
imp 4643 1430
imp 4644 89
imp 4645 89
imp 262 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 1444
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
= 4157 17
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 1450 4664
imp 4156 4665
imp 4666 89
imp 4659 4667
imp 4668 89
imp 4669 89
imp 1414 4670
imp 4671 89
imp 4672 89
imp 4640 4673
imp 4674 89
imp 2426 1343
imp 4675 4676
all 4677
all 4678
all 4679
spec 1472 127 3244
spec 4680 142 4681
spec 4639 17 4682
spec 4617 1 4683
spec 4576 5 4684
mp 3087 4685 3244
mp 1156 4686 3244
mp 581 4558 4687
intro 4688
mp 4557 3244 4689
intro 4690
gen 4691
mp 3089 3667 4692
intro 4693
dne 4694
mp 584 3244 4695
intro 4696
mp 2985 4553 4697
intro 4698
dne 4699
intro 4700
intro 4701
gen 4702
gen 4703
gen 4704
gen 4705
mp 3099 4485 4706
intro 4707
imp 466 3073
all 4709
all 4710
= 7 6
imp 4712 89
all 4713
imp 4714 89
= 7 183
imp 4716 89
all 4717
imp 4718 89
imp 4719 3073
spec 4710 208 3244
spec 4720 1 4721
spec 107 208 3244
mp 4715 4722 4723
gen 4724
intro 4725
all 4720
imp 4710 4727
all 4728
= 7 0
imp 4730 89
all 4731
imp 4732 89
imp 4733 3073
all 4734
ind 4710
spec 196 1 3244
imp 112 201
imp 266 4738
= 752 17
imp 4740 89
all 4741
imp 4742 89
= 752 5
imp 4744 89
all 4745
imp 4746 89
imp 123 4747
imp 4743 4748
all 4749
spec 140 208 3244
spec 4750 0 4751
spec 4739 1 4752
mp 4733 4753 3244
mp 112 4754 3721
mp 195 4737 4755
intro 4756
dne 4757
intro 4758
gen 4759
mp 4735 4736 4760
imp 2647 2808
imp 4762 89
imp 4763 89
all 4764
spec 2837 5 3244
mp 2748 4766 3244
all 3533
imp 3535 584
spec 2847 17 3244
spec 4769 5 4770
imp 1342 3359
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 3880
imp 4777 89
imp 4778 89
imp 3383 4779
imp 4780 89
imp 4781 89
imp 2851 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 2930 4787
imp 4788 2934
imp 4789 89
imp 4790 89
all 4791
imp 981 3409
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 3415 998
imp 992 4798
imp 4799 89
imp 4797 4800
imp 4801 89
imp 4802 89
imp 3433 4803
imp 4804 89
imp 4805 89
imp 929 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 1032 4811
imp 4812 1036
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
spec 2544 142 3244
spec 4817 17 4818
imp 123 332
imp 328 4820
all 4821
spec 140 51 3244
spec 4822 1 4823
spec 4821 5 4824
imp 1613 3409
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 3903
imp 4831 89
imp 4832 89
imp 3433 4833
imp 4834 89
imp 4835 89
imp 1598 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 2601 4841
imp 4842 2624
imp 4843 89
imp 4844 332
= 1490 599
imp 4846 89
all 4847
imp 4848 89
imp 3920 928
imp 981 3923
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 3929 998
imp 992 4856
imp 4857 89
imp 4855 4858
imp 4859 89
imp 4860 89
imp 4850 4861
imp 4862 89
imp 4863 89
imp 929 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 1032 4869
imp 4870 1036
imp 4871 89
imp 4872 332
all 4873
imp 2459 4874
imp 3365 4875
imp 2647 4876
spec 3004 282 3244
spec 4877 127 4878
mp 2930 4879 3244
mp 2186 4880 3244
mp 4849 4881 3244
spec 4845 1 4882
mp 4790 4883 3244
mp 332 4825 4884
imp 1441 2392
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 3318
imp 4891 89
imp 4892 89
imp 2390 4893
imp 4894 89
imp 4895 89
imp 1412 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 2930 4901
imp 4902 4021
imp 4903 89
imp 3402 123
imp 3917 4905
imp 2264 3923
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 3929 2274
imp 2173 4912
imp 4913 89
imp 4911 4914
imp 4915 89
imp 4916 89
imp 3921 4917
imp 4918 89
imp 4919 89
imp 2249 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 2466 4925
imp 4926 2475
imp 4927 89
imp 2426 3409
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 3415 2274
imp 2173 4934
imp 4935 89
imp 4933 4936
imp 4937 89
imp 4938 89
imp 3433 4939
imp 4940 89
imp 4941 89
imp 2412 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 2466 4947
imp 4948 2480
imp 4949 89
imp 4950 123
imp 4928 4951
all 4952
= 810 0
imp 4954 1296
= 64 1312
imp 4956 89
imp 3017 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4954 89
imp 4963 1495
imp 1489 4964
imp 4965 89
imp 4962 4966
imp 4967 89
imp 4968 89
imp 4955 4969
imp 4970 89
imp 4971 89
imp 3006 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 2161 4977
imp 4978 3039
imp 4979 89
imp 1287 3923
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 3932
imp 4986 89
imp 4987 89
imp 4850 4988
imp 4989 89
imp 4990 89
imp 1478 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 2161 4996
imp 4997 2987
imp 4998 89
imp 4999 123
imp 4980 5000
all 5001
all 5002
imp 2647 5003
spec 5004 127 3244
mp 2930 5005 3244
spec 4953 1 5006
spec 4906 5 5007
mp 4790 5008 3244
mp 4904 5009 3244
mp 219 4885 5010
mp 328 3244 5011
intro 5012
gen 5013
mp 4792 4819 5014
intro 5015
dne 5016
intro 5017
gen 5018
mp 4768 4771 5019
= 7 599
imp 5021 89
all 5022
imp 5023 89
imp 5024 3073
spec 5025 5 3244
= 7 1965
imp 5027 89
all 5028
imp 5029 89
spec 56 5 3244
= 25 17
imp 5032 89
all 5033
imp 5034 89
* 51 127
s 5036
+ 5037 1
= 5038 1871
imp 5039 89
all 5040
imp 5041 89
imp 136 5042
imp 580 5043
imp 1489 5044
* 51 17
s 5046
+ 5047 1
= 5048 1839
imp 5049 89
all 5050
imp 5051 89
imp 123 5052
imp 328 5053
imp 1311 5054
all 5055
= 5048 163
imp 5057 89
all 5058
imp 5059 89
imp 123 5060
imp 328 5061
imp 992 5062
all 5063
all 5064
spec 2509 51 3244
spec 5065 17 5066
spec 5056 5 5067
spec 5045 5 5068
mp 992 3244 3244
intro 5070
intro 5071
mp 2160 3244 5072
intro 5073
dne 5074
mp 992 5069 5075
= 0 5
imp 5077 89
= 2 17
imp 5079 89
all 5080
imp 5081 89
spec 3718 5 3719
spec 112 5 3244
mp 5082 5083 5084
= 282 1
= 436 1
* 17 0
mul0 17
law 5089
= 436 341
refl 69
law 5092
subst 5091 5 0 3244 5093
subst 5087 5088 0 5090 5094
= 1 436
subst 5096 69 142 3244 5093
subst 5086 69 0 5095 5097
mp 1536 3244 5098
intro 5099
subst 206 0 5 3244 3726
mp 928 5100 5101
intro 5102
mp 5078 5085 5103
mp 328 5076 5104
spec 107 5 3244
mp 5035 5105 5106
subst 5030 248 5 5031 5107
subst 4747 69 142 3244 5108
mp 598 5026 5109
mp 2367 5110 5100
spec 4047 1 5111
= 142 1
= 163 1
= 163 341
refl 70
law 5116
subst 5115 1 0 3244 5117
subst 5114 5088 0 5090 5118
= 1 163
subst 5120 70 127 3244 5117
subst 5113 70 0 5119 5121
mp 1413 3244 5122
intro 5123
mp 207 5112 5124
imp 1342 3409
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 3415 1351
imp 1311 5131
imp 5132 89
imp 5130 5133
imp 5134 89
imp 5135 89
imp 3433 5136
imp 5137 89
imp 5138 89
imp 2851 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 2930 5144
imp 5145 2934
imp 5146 89
imp 5147 89
all 5148
imp 4872 89
all 5150
imp 5151 89
spec 2544 282 3244
spec 5152 17 5153
= 1312 0
imp 5155 928
= 64 1538
imp 5157 89
imp 1613 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5155 89
imp 5164 1625
imp 1579 5165
imp 5166 89
imp 5163 5167
imp 5168 89
imp 5169 89
imp 5156 5170
imp 5171 89
imp 5172 89
imp 1598 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 2601 5178
imp 5179 2624
imp 5180 89
imp 5181 89
all 5182
= 1538 0
imp 5184 928
= 64 2194
imp 5186 89
imp 981 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5184 89
imp 5193 998
imp 992 5194
imp 5195 89
imp 5192 5196
imp 5197 89
imp 5198 89
imp 5185 5199
imp 5200 89
imp 5201 89
imp 929 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 1032 5207
imp 5208 1036
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
spec 2544 777 3244
spec 5213 127 5214
imp 2426 5158
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5164 2274
imp 2173 5221
imp 5222 89
imp 5220 5223
imp 5224 89
imp 5225 89
imp 5156 5226
imp 5227 89
imp 5228 89
imp 2412 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 2466 5234
imp 5235 2480
imp 5236 89
imp 5237 89
all 5238
spec 5213 142 5214
= 1407 142
imp 5241 89
all 5242
imp 5243 89
+ 282 127
+ 5245 1
+ 142 127
= 5246 5247
imp 5248 89
all 5249
imp 5250 89
+ 599 5
+ 5252 1
= 5253 562
imp 5254 89
all 5255
imp 5256 89
= 1530 282
imp 5258 89
all 5259
imp 5260 89
imp 5257 5261
+ 606 5
+ 5263 1
= 5264 18
imp 5265 89
all 5266
imp 5267 89
= 2187 17
imp 5269 89
all 5270
imp 5271 89
imp 5268 5272
all 5273
spec 181 142 3244
spec 5274 127 5275
spec 5262 17 5276
+ 127 282
+ 5278 1
= 5279 5247
imp 5280 89
all 5281
imp 5282 89
= 5246 5278
imp 5284 89
all 5285
imp 5286 89
+ 1204 1
+ 142 599
= 5288 5289
imp 5290 89
all 5291
imp 5292 89
+ 5289 1
= 5294 5
imp 5295 89
all 5296
imp 5297 89
= 5288 5
imp 5299 89
all 5300
imp 5301 89
imp 5298 5302
imp 5293 5303
+ 606 282
+ 5305 1
= 5306 17
imp 5307 89
all 5308
imp 5309 89
= 5306 5
imp 5311 89
all 5312
imp 5313 89
imp 123 5314
imp 5310 5315
all 5316
+ 17 142
spec 140 148 3244
spec 5317 5318 5319
spec 5304 2286 5320
= 148 5318
= 5245 1
imp 5323 5302
spec 125 148 3244
spec 5324 5318 5325
+ 1 282
= 1407 5327
spec 15 142 3244
spec 5328 17 5329
mp 5322 5326 5330
mp 5287 5321 5331
+ 127 142
+ 5333 1
= 5334 5247
imp 5335 89
all 5336
imp 5337 89
= 5279 5333
imp 5339 89
all 5340
imp 5341 89
+ 142 282
= 5294 5343
imp 5344 89
all 5345
imp 5346 89
+ 5343 1
= 5348 5
imp 5349 89
all 5350
imp 5351 89
imp 5352 5298
imp 5347 5353
+ 282 606
+ 5355 1
= 5356 17
imp 5357 89
all 5358
imp 5359 89
= 5356 5
imp 5361 89
all 5362
imp 5363 89
imp 123 5364
imp 5360 5365
all 5366
+ 17 127
spec 140 5318 3244
spec 5367 5368 5369
spec 5354 2286 5370
imp 2191 1536
imp 3406 1536
imp 4318 2210
all 5374
all 5375
imp 5376 4338
imp 5377 89
imp 5378 89
imp 262 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 3409
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 4936
imp 5393 89
imp 5394 89
imp 5373 5395
imp 5396 89
imp 5397 89
imp 5372 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 2466 5403
imp 2468 1413
imp 5405 89
imp 5404 5406
imp 5407 89
imp 4954 1413
imp 2224 4957
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 4963 2274
imp 2173 5415
imp 5416 89
imp 5414 5417
imp 5418 89
imp 5419 89
imp 5409 5420
imp 5421 89
imp 5422 89
imp 2192 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 2466 5428
imp 5429 2470
imp 5430 89
* 810 606
= 5432 0
imp 5433 928
* 1312 777
= 64 5435
imp 5436 89
imp 2426 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5433 89
imp 5443 2274
imp 2173 5444
imp 5445 89
imp 5442 5446
imp 5447 89
imp 5448 89
imp 5434 5449
imp 5450 89
imp 5451 89
imp 2412 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 2466 5457
imp 5458 2480
imp 5459 89
= 5435 0
imp 5461 1296
* 1538 810
= 64 5463
imp 5464 89
imp 4654 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5461 89
imp 5471 4162
imp 4156 5472
imp 5473 89
imp 5470 5474
imp 5475 89
imp 5476 89
imp 5462 5477
imp 5478 89
imp 5479 89
imp 4640 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 2184 5485
imp 4370 928
imp 5487 89
imp 5486 5488
imp 5489 89
imp 5155 1536
imp 4349 5158
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5164 4162
imp 4156 5497
imp 5498 89
imp 5496 5499
imp 5500 89
imp 5501 89
imp 5491 5502
imp 5503 89
imp 5504 89
imp 4313 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 2184 5510
imp 5511 4372
imp 5512 89
imp 4147 3923
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 3929 4162
imp 4156 5519
imp 5520 89
imp 5518 5521
imp 5522 89
imp 5523 89
imp 4850 5524
imp 5525 89
imp 5526 89
imp 4116 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 2184 5532
imp 4370 206
imp 5534 89
imp 5533 5535
imp 5536 89
= 5 128
imp 5537 5538
imp 5513 5539
imp 5490 5540
imp 4192 1413
= 5463 0
imp 5543 1413
imp 1355 4210
all 5545
all 5546
imp 5547 1375
imp 5548 89
imp 5549 89
imp 262 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
* 2194 1312
= 64 5559
imp 5560 89
imp 5558 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5543 89
imp 5567 4239
imp 4233 5568
imp 5569 89
imp 5566 5570
imp 5571 89
imp 5572 89
imp 5544 5573
imp 5574 89
imp 5575 89
imp 5542 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 4387 5581
imp 4423 1296
imp 5583 89
imp 5582 5584
imp 5585 89
imp 5184 1296
imp 4402 5187
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5193 4239
imp 4233 5593
imp 5594 89
imp 5592 5595
imp 5596 89
imp 5597 89
imp 5587 5598
imp 5599 89
imp 5600 89
imp 4388 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 4387 5606
imp 5607 4425
imp 5608 89
imp 4954 928
imp 4224 4957
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 4963 4239
imp 4233 5616
imp 5617 89
imp 5615 5618
imp 5619 89
imp 5620 89
imp 5610 5621
imp 5622 89
imp 5623 89
imp 4193 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 4387 5629
imp 4423 206
imp 5631 89
imp 5630 5632
imp 5633 89
imp 5634 2443
imp 5609 5635
imp 5586 5636
all 5637
= 59 1312
imp 5639 89
all 5640
imp 5641 89
= 1 810
imp 1025 5643
imp 5642 5644
all 5645
imp 5646 89
imp 4233 5647
imp 5648 89
+ 1312 1
= 5650 51
imp 5651 89
all 5652
imp 5653 89
imp 5654 1413
= 5559 0
imp 5656 1413
v n15
* 5 5658
s 5659
+ 5660 1
= 5661 288
imp 5662 89
all 5663
imp 5664 89
+ 293 5659
= 142 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5665 5671
imp 5672 89
imp 281 5673
imp 1355 5674
all 5675
all 5676
imp 5677 1375
imp 5678 89
imp 5679 89
imp 262 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
* 4117 1538
= 64 5689
imp 5690 89
imp 5688 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
= 247 1312
imp 5697 89
all 5698
imp 5699 89
imp 5656 89
* 1312 1
= 5702 5
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5700 5708
imp 5709 89
imp 5696 5710
imp 5711 89
imp 5712 89
imp 5657 5713
imp 5714 89
imp 5715 89
imp 5655 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5649 5721
imp 5649 89
imp 5723 1296
imp 5724 89
imp 5722 5725
imp 5726 89
imp 5654 1296
= 2194 0
imp 5729 1296
imp 1243 5674
all 5731
all 5732
imp 5733 1430
imp 5734 89
imp 5735 89
imp 262 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
= 64 4117
imp 5745 89
imp 5744 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5729 89
imp 5752 5707
imp 5700 5753
imp 5754 89
imp 5751 5755
imp 5756 89
imp 5757 89
imp 5730 5758
imp 5759 89
imp 5760 89
imp 5728 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5649 5766
imp 5723 928
imp 5768 89
imp 5767 5769
imp 5770 89
imp 5654 928
imp 935 5674
all 5773
all 5774
imp 5775 970
imp 5776 89
imp 5777 89
imp 262 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 5158
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5164 5707
imp 5700 5792
imp 5793 89
imp 5791 5794
imp 5795 89
imp 5796 89
imp 5156 5797
imp 5798 89
imp 5799 89
imp 5772 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5649 5805
imp 5723 206
imp 5807 89
imp 5806 5808
imp 5809 89
imp 5810 2443
imp 5771 5811
imp 5727 5812
all 5813
all 5814
= 59 1538
imp 5816 89
all 5817
imp 5818 89
= 1 1312
imp 1025 5820
imp 5819 5821
all 5822
imp 5823 89
imp 5700 5824
imp 5825 89
+ 1538 1
= 5827 51
imp 5828 89
all 5829
imp 5830 89
imp 5831 1413
* 4117 142
= 5833 0
imp 5834 1413
v n16
* 5 5836
s 5837
+ 5838 1
= 5839 288
imp 5840 89
all 5841
imp 5842 89
+ 293 5837
= 142 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5843 5849
imp 5850 89
imp 281 5851
imp 1355 5852
all 5853
all 5854
imp 5855 1375
imp 5856 89
imp 5857 89
imp 262 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
* 4194 282
= 64 5867
imp 5868 89
imp 5866 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
= 247 1538
imp 5875 89
all 5876
imp 5877 89
imp 5834 89
* 1538 1
= 5880 5
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5879 5885
imp 5878 5886
imp 5887 89
imp 5874 5888
imp 5889 89
imp 5890 89
imp 5835 5891
imp 5892 89
imp 5893 89
imp 5832 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5826 5899
imp 5826 89
imp 5901 1296
imp 5902 89
imp 5900 5903
imp 5904 89
imp 5831 1296
= 4117 0
imp 5907 1296
imp 1243 5852
all 5909
all 5910
imp 5911 1430
imp 5912 89
imp 5913 89
imp 262 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
= 64 4194
imp 5923 89
imp 5922 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5907 89
imp 5930 5885
imp 5878 5931
imp 5932 89
imp 5929 5933
imp 5934 89
imp 5935 89
imp 5908 5936
imp 5937 89
imp 5938 89
imp 5906 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5826 5944
imp 5901 928
imp 5946 89
imp 5945 5947
imp 5948 89
imp 5831 928
imp 935 5852
all 5951
all 5952
imp 5953 970
imp 5954 89
imp 5955 89
imp 262 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 1615
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 1580 5885
imp 5878 5970
imp 5971 89
imp 5969 5972
imp 5973 89
imp 5974 89
imp 1599 5975
imp 5976 89
imp 5977 89
imp 5950 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5826 5983
imp 5901 206
imp 5985 89
imp 5984 5986
imp 5987 89
imp 5988 2443
imp 5949 5989
imp 5905 5990
all 5991
all 5992
all 5993
imp 207 5994
imp 4963 5995
= 59 2194
imp 5997 89
all 5998
imp 5999 89
= 1 1538
imp 1025 6001
imp 6000 6002
all 6003
imp 6004 89
imp 5878 6005
imp 6006 89
+ 2194 1
= 6008 51
imp 6009 89
all 6010
imp 6011 89
imp 6012 1413
v n17
* 5 6014
s 6015
+ 6016 1
= 6017 288
imp 6018 89
all 6019
imp 6020 89
+ 293 6015
= 142 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6021 6027
imp 6028 89
imp 281 6029
imp 1355 6030
all 6031
all 6032
imp 6033 1375
imp 6034 89
imp 6035 89
imp 262 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 2370
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
= 247 2194
imp 6050 89
all 6051
imp 6052 89
* 2194 1
= 6054 5
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 2338 6059
imp 6053 6060
imp 6061 89
imp 6049 6062
imp 6063 89
imp 6064 89
imp 2368 6065
imp 6066 89
imp 6067 89
imp 6013 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6007 6073
imp 6007 89
imp 6075 1296
imp 6076 89
imp 6074 6077
imp 6078 89
imp 6012 1296
imp 1243 6030
all 6081
all 6082
imp 6083 1430
imp 6084 89
imp 6085 89
imp 262 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 2392
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 2186 6059
imp 6053 6100
imp 6101 89
imp 6099 6102
imp 6103 89
imp 6104 89
imp 2390 6105
imp 6106 89
imp 6107 89
imp 6080 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6007 6113
imp 6075 928
imp 6115 89
imp 6114 6116
imp 6117 89
imp 6012 928
imp 935 6030
all 6120
all 6121
imp 6122 970
imp 6123 89
imp 6124 89
imp 262 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 1615
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 1580 6059
imp 6053 6139
imp 6140 89
imp 6138 6141
imp 6142 89
imp 6143 89
imp 1599 6144
imp 6145 89
imp 6146 89
imp 6119 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6007 6152
imp 6075 206
imp 6154 89
imp 6153 6155
imp 6156 89
imp 6157 2443
imp 6118 6158
imp 6079 6159
all 6160
all 6161
all 6162
imp 207 6163
imp 2367 6164
all 6165
spec 2492 282 3244
spec 6166 777 6167
spec 5996 599 6168
= 0 777
= 319 810
imp 6171 89
all 6172
imp 6173 89
spec 3530 777 3531
= 319 246
imp 6176 89
all 6177
imp 6178 89
imp 2640 332
imp 6179 6180
spec 4822 246 4823
spec 6181 777 6182
spec 117 51 3244
mp 6179 6183 6184
mp 4233 3244 3244
intro 6186
intro 6187
mp 5648 3244 6188
intro 6189
dne 6190
mp 4233 6185 6191
mp 6174 6175 6192
refl 777
law 6194
subst 5643 777 0 3244 6195
mp 6170 6193 6196
intro 6197
mp 3929 6169 6198
= 1312 1
* 777 599
= 5432 1
* 777 0
mul0 777
law 6204
= 5432 4234
refl 6201
law 6207
subst 6206 599 0 3244 6208
subst 6202 6203 0 6205 6209
= 1 5432
subst 6211 6201 810 3244 6208
subst 6200 6201 0 6210 6212
mp 4954 3244 6213
intro 6214
mp 3365 6199 6215
spec 5815 1 6216
spec 5638 17 6217
spec 5541 127 6218
imp 4654 3495
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 2367 4162
imp 4156 6225
imp 6226 89
imp 6224 6227
imp 6228 89
imp 6229 89
imp 3493 6230
imp 6231 89
imp 6232 89
imp 4640 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 2184 6238
imp 6239 5488
imp 6240 89
subst 6241 810 6201 6212 3244
mp 5460 6219 6242
mp 5431 6243 3244
mp 5408 6244 3244
imp 2191 2185
imp 3920 2185
= 184 1538
imp 6248 89
all 6249
imp 6250 89
imp 6251 2210
all 6252
all 6253
s 810
* 6255 5
s 6256
= 752 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 127
= 17 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
imp 6270 89
imp 6254 6271
imp 6272 89
imp 6273 89
imp 262 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 3923
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 4914
imp 6288 89
imp 6289 89
imp 6247 6290
imp 6291 89
imp 6292 89
imp 6246 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 2466 6298
imp 2468 1536
imp 6300 89
imp 6299 6301
imp 6302 89
* 810 777
= 6304 0
imp 6305 1296
* 1312 810
= 64 6307
imp 6308 89
imp 2264 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6305 89
imp 6315 2274
imp 2173 6316
imp 6317 89
imp 6314 6318
imp 6319 89
imp 6320 89
imp 6306 6321
imp 6322 89
imp 6323 89
imp 2249 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 2466 6329
imp 6330 2475
imp 6331 89
imp 4115 1413
= 6307 0
imp 6334 1413
imp 1355 4133
all 6336
all 6337
imp 6338 1375
imp 6339 89
imp 6340 89
imp 262 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
* 1538 1312
= 64 6350
imp 6351 89
imp 6349 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6334 89
imp 6358 4162
imp 4156 6359
imp 6360 89
imp 6357 6361
imp 6362 89
imp 6363 89
imp 6335 6364
imp 6365 89
imp 6366 89
imp 6333 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 2184 6372
imp 4370 1296
imp 6374 89
imp 6373 6375
imp 6376 89
imp 4147 4957
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 4963 4162
imp 4156 6383
imp 6384 89
imp 6382 6385
imp 6386 89
imp 6387 89
imp 5610 6388
imp 6389 89
imp 6390 89
imp 4116 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 2184 6396
imp 6397 5535
imp 6398 89
= 17 128
imp 6399 6400
imp 5513 6401
imp 6377 6402
imp 4192 1536
= 6350 0
imp 6405 1536
imp 4318 4210
all 6407
all 6408
imp 6409 4338
imp 6410 89
imp 6411 89
imp 262 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
* 2194 1538
= 64 6421
imp 6422 89
imp 6420 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6405 89
imp 6429 4239
imp 4233 6430
imp 6431 89
imp 6428 6432
imp 6433 89
imp 6434 89
imp 6406 6435
imp 6436 89
imp 6437 89
imp 6404 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 4387 6443
imp 4423 1413
imp 6445 89
imp 6444 6446
imp 6447 89
imp 4224 5158
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 5164 4239
imp 4233 6454
imp 6455 89
imp 6453 6456
imp 6457 89
imp 6458 89
imp 5156 6459
imp 6460 89
imp 6461 89
imp 4193 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 4387 6467
imp 6468 5632
imp 6469 89
= 127 8
imp 6470 6471
imp 5609 6472
imp 6448 6473
all 6474
= 6421 0
imp 6476 1413
* 4117 2194
= 64 6478
imp 6479 89
imp 5688 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6476 89
imp 6486 5707
imp 5700 6487
imp 6488 89
imp 6485 6489
imp 6490 89
imp 6491 89
imp 6477 6492
imp 6493 89
imp 6494 89
imp 5655 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 5649 6500
imp 6501 5725
imp 6502 89
imp 5786 5187
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 5193 5707
imp 5700 6509
imp 6510 89
imp 6508 6511
imp 6512 89
imp 6513 89
imp 5185 6514
imp 6515 89
imp 6516 89
imp 5772 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 5649 6522
imp 6523 5808
imp 6524 89
imp 6525 2443
imp 5771 6526
imp 6503 6527
all 6528
all 6529
spec 5996 606 6168
mp 3929 6531 6198
= 1538 1
* 777 606
= 6304 1
= 6304 4234
refl 6534
law 6537
subst 6536 606 0 3244 6538
subst 6535 6203 0 6205 6539
= 1 6304
subst 6541 6534 1312 3244 6538
subst 6533 6534 0 6540 6542
mp 5155 3244 6543
intro 6544
mp 3415 6532 6545
spec 6530 5 6546
spec 6475 17 6547
spec 6403 142 6548
imp 928 1413
imp 6349 3495
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 6227
imp 6556 89
imp 6557 89
imp 6550 6558
imp 6559 89
imp 6560 89
imp 6333 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 2184 6566
imp 6567 6375
imp 6568 89
subst 6569 1312 6534 6542 3244
mp 6332 6549 6570
mp 5431 6571 3244
mp 6303 6572 3244
imp 2264 5187
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 5193 2274
imp 2173 6579
imp 6580 89
imp 6578 6581
imp 6582 89
imp 6583 89
imp 5587 6584
imp 6585 89
imp 6586 89
imp 2249 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 2466 6592
imp 6593 2475
imp 6594 89
imp 5729 1413
imp 6349 5746
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 5752 4162
imp 4156 6602
imp 6603 89
imp 6601 6604
imp 6605 89
imp 6606 89
imp 6596 6607
imp 6608 89
imp 6609 89
imp 6333 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 2184 6615
imp 6616 6375
imp 6617 89
imp 4147 5187
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 5193 4162
imp 4156 6624
imp 6625 89
imp 6623 6626
imp 6627 89
imp 6628 89
imp 5185 6629
imp 6630 89
imp 6631 89
imp 4116 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 2184 6637
imp 6638 5535
imp 6639 89
imp 6640 136
imp 6618 6641
imp 4402 5924
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 5930 4239
imp 4233 6648
imp 6649 89
imp 6647 6650
imp 6651 89
imp 6652 89
imp 5908 6653
imp 6654 89
imp 6655 89
imp 4388 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 4387 6661
imp 6662 4425
imp 6663 89
imp 5729 928
imp 4224 5746
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 5752 4239
imp 4233 6671
imp 6672 89
imp 6670 6673
imp 6674 89
imp 6675 89
imp 6665 6676
imp 6677 89
imp 6678 89
imp 4193 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 4387 6684
imp 6685 5632
imp 6686 89
imp 6687 123
imp 6664 6688
all 6689
= 4194 0
imp 6691 1296
= 64 5658
imp 6693 89
imp 3017 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6691 89
imp 6700 1495
imp 1489 6701
imp 6702 89
imp 6699 6703
imp 6704 89
imp 6705 89
imp 6692 6706
imp 6707 89
imp 6708 89
imp 3006 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 2161 6714
imp 6715 3039
imp 6716 89
imp 5907 928
imp 1287 5924
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 5930 1495
imp 1489 6724
imp 6725 89
imp 6723 6726
imp 6727 89
imp 6728 89
imp 6718 6729
imp 6730 89
imp 6731 89
imp 1478 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 2161 6737
imp 6738 2987
imp 6739 89
imp 6740 123
imp 6717 6741
all 6742
all 6743
imp 2647 6744
spec 6745 282 3244
mp 2466 6746 3244
spec 6690 5 6747
spec 6642 1 6748
mp 6595 6749 3244
mp 5237 6750 3244
subst 219 5 5318 6573 6751
subst 5298 1 5368 6245 6752
mp 5342 5371 6753
= 5368 2286
= 5333 1
imp 6756 5352
spec 125 5368 3244
spec 6757 2286 6758
= 1 5247
+ 1 142
= 143 6761
spec 15 127 3244
spec 6762 17 6763
refl 2286
law 6765
subst 6760 2286 5368 6764 6766
mp 6755 6759 6767
mp 5338 6754 6768
mp 5283 5332 6769
mp 5251 5277 6770
mp 5244 3244 6771
intro 6772
gen 6773
mp 5239 5240 6774
intro 6775
dne 6776
mp 147 3244 6777
intro 6778
gen 6779
mp 5183 5215 6780
intro 6781
dne 6782
mp 132 3244 6783
intro 6784
gen 6785
mp 5149 5154 6786
intro 6787
dne 6788
intro 6789
intro 6790
gen 6791
gen 6792
intro 6793
gen 6794
mp 3069 5125 6795
= 1581 282
imp 6797 89
all 6798
imp 6799 89
spec 6798 1 3244
* 599 5
= 6802 1
* 1965 5
= 6804 1
* 127 70
* 142 163
= 6807 1
= 6807 1490
refl 6806
law 6810
subst 6809 70 5 3244 6811
subst 6808 163 142 3244 6812
* 1 2093
= 1 6807
* 127 1442
* 5 127
* 142 6817
= 6818 1
* 1 436
* 5 1965
= 6821 59
* 1 142
= 1490 6823
spec 66 127 3244
spec 6824 17 6825
refl 6820
law 6827
subst 6822 436 2093 6826 6828
* 1121 17
* 5 142
* 6831 1
* 5 1490
= 6832 6833
spec 86 1 3244
spec 85 127 6835
spec 6834 17 6836
* 341 17
* 1871 127
= 6839 1121
spec 6824 1 6825
refl 6838
law 6842
subst 6840 341 1121 6841 6843
= 1 6839
* 1871 1
* 142 59
= 6846 6847
* 1839 1
* 282 59
= 6849 6850
all 6851
spec 86 127 3244
spec 6852 1 6853
spec 6848 17 6854
subst 6845 6838 6816 6855 6843
subst 6819 6838 6830 6844 6856
subst 6819 6830 6820 6837 6857
subst 6819 6820 6814 6829 6858
= 341 1121
spec 66 17 3244
spec 6860 1 6861
subst 6809 70 1442 6862 6811
subst 6808 6816 6814 6859 6863
subst 6815 6806 6814 6864 6811
* 2093 1
* 127 142
* 6867 5
= 6868 1
* 17 1121
* 127 6831
= 6871 1
* 1442 127
* 6817 1
* 5 341
= 6874 6875
spec 85 17 6835
spec 6876 127 6877
* 70 127
* 163 142
= 6880 6823
refl 6879
law 6882
subst 6881 70 1442 6862 6883
= 1 6880
* 163 1
* 127 59
= 6886 6887
all 6848
spec 86 17 3244
spec 6889 1 6890
spec 6888 127 6891
subst 6885 6879 6870 6892 6883
subst 6872 6879 6873 6884 6893
subst 6872 6873 6814 6878 6894
* 17 341
* 127 1871
= 6897 341
refl 6896
law 6899
subst 6898 341 1121 6841 6900
* 6867 1
* 127 1490
= 6902 6903
spec 6889 127 6890
spec 6904 1 6905
subst 6869 6896 6870 6901 6906
subst 6869 6870 6814 6895 6907
= 6804 64
refl 1298
law 6910
subst 6909 436 2093 6826 6911
subst 6805 6866 6814 6908 6912
subst 6805 6814 6806 6865 6913
subst 6805 6806 142 6813 6914
= 6802 64
= 1 1965
refl 436
law 6918
subst 6917 436 282 3244 6919
refl 1346
law 6921
subst 6916 282 436 6920 6922
subst 6803 1298 142 6915 6923
mp 4281 6801 6924
intro 6925
mp 6800 3244 6926
intro 6927
gen 6928
mp 1044 6796 6929
intro 6930
dne 6931
mp 4284 3244 6932
intro 6933
gen 6934
mp 3209 5020 6935
intro 6936
dne 6937
mp 1897 3244 6938
intro 6939
gen 6940
mp 502 3244 6941
intro 6942
dne 6943
intro 6944
mp 503 3244 3244
intro 6946
intro 6947
mp 4762 3244 6948
intro 6949
dne 6950
mp 503 6945 6951
intro 6952
mp 4762 3244 3782
intro 6954
dne 6955
mp 2647 6953 6956
intro 6957
mp 4763 6958 3244
mp 345 3244 6959
intro 6960
gen 6961
mp 4765 4767 6962
intro 6963
dne 6964
mp 1045 3244 6965
intro 6966
refl 5
law 6968
subst 1026 5 51 3244 6969
spec 97 1 3244
subst 371 51 5 6970 6971
mp 1045 3244 6972
intro 6973
mp 2748 6967 6974
intro 6975
dne 6976
intro 6977
intro 6978
gen 6979
intro 6980
intro 6981
imp 1933 3073
spec 6983 1 3244
imp 136 201
imp 827 6985
spec 4750 5 4751
spec 6986 17 6987
mp 466 6988 3244
= 752 6
imp 6990 89
all 6991
imp 6992 89
imp 6993 136
spec 355 5 3244
spec 6994 17 6995
mp 673 6996 3244
mp 462 6989 6997
mp 510 6984 6998
intro 6999
gen 7000
mp 4710 6982 7001
intro 7002
gen 7003
intro 7004
gen 7005
mp 4729 4761 7006
mp 4711 4726 7007
mp 3074 4708 7008
intro 7009
imp 2846 89
imp 3001 7011
spec 2999 1 3244
spec 2998 5 7013
mp 2647 7014 3244
mp 2367 7015 3244
mp 3001 3244 3244
intro 7017
intro 7018
mp 7012 7016 7019
intro 7020
dne 7021
mp 371 7022 3244
intro 7023
intro 7024
intro 7025
gen 7026
gen 7027
mp 3005 7010 7028
intro 7029
imp 2952 860
all 7031
all 7032
imp 7033 2971
imp 7034 89
imp 7035 89
imp 262 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 371
all 7045
imp 7046 2991
imp 2991 7046
imp 7048 89
imp 7047 7049
imp 2952 951
all 7051
all 7052
imp 7053 2971
imp 7054 89
imp 7055 89
imp 262 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 371
all 7065
imp 2936 332
all 7067
imp 7066 7068
imp 7068 7066
imp 7070 89
imp 7069 7071
imp 7072 89
imp 207 7073
imp 2161 7074
imp 1287 371
all 7076
imp 2626 136
all 7078
imp 7077 7079
imp 7079 7077
imp 7081 89
imp 7080 7082
imp 7083 89
imp 207 7084
imp 2930 7085
all 7086
spec 2947 5 3244
spec 7087 51 7088
spec 7075 1 7089
mp 1032 7090 3244
mp 207 7091 3244
mp 7047 3244 3244
intro 7093
intro 7094
mp 7050 7092 7095
intro 7096
dne 7097
+ 650 1
= 7099 2957
imp 7100 89
all 7101
imp 7102 89
+ 2962 282
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 7111 89
imp 7033 7112
imp 7113 89
imp 7114 89
imp 262 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
= 649 2957
imp 7124 89
all 7125
imp 7126 89
+ 2962 142
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 7135 89
imp 7053 7136
imp 7137 89
imp 7138 89
imp 262 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7064 119
imp 7147 7148
imp 2952 1178
all 7150
all 7151
imp 7152 7136
imp 7153 89
imp 7154 89
imp 262 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7152 2971
imp 7164 89
imp 7165 89
imp 262 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 119
imp 7163 7175
all 7176
imp 1342 119
imp 2594 7178
all 7179
all 7180
spec 1161 17 3244
spec 7181 51 7182
spec 7177 1 7183
spec 7149 17 7184
mp 7044 7185 3244
spec 2982 17 3244
mp 7123 7186 7187
subst 2641 1 17 7188 3548
subst 503 17 1 7189 3244
intro 7190
gen 7191
mp 7046 7098 7192
intro 7193
mp 2992 3244 7194
imp 2952 1066
all 7196
all 7197
imp 7198 7136
imp 7199 89
imp 7200 89
imp 262 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
mp 7048 3244 3244
intro 7210
intro 7211
mp 7050 7092 7212
intro 7213
dne 7214
mp 2991 7215 3244
spec 7045 5 7216
spec 2982 5 3244
mp 7209 7217 7218
intro 7219
mp 2993 7195 7220
intro 7221
intro 7222
intro 7223
gen 7224
gen 7225
mp 3000 7030 7226
intro 7227
imp 7198 2971
imp 7229 89
imp 7230 89
imp 262 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
spec 56 1 3244
s 6867
+ 7241 1
= 7242 2957
imp 7243 89
all 7244
imp 7245 89
+ 2962 6867
= 17 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7246 7252
imp 7253 89
imp 7254 89
imp 7198 7255
imp 7256 89
imp 7257 89
imp 262 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 1093 7266
spec 917 1 3244
spec 916 0 7268
spec 7267 51 7269
spec 317 1 3244
mp 317 7270 7271
subst 7239 55 1 7240 7272
gen 7273
mp 2983 7228 7274
intro 7275
imp 3154 722
spec 7277 1 3244
mp 2931 3244 3244
intro 7279
intro 7280
mp 2935 3244 7281
intro 7282
dne 7283
mp 2930 7284 3244
mp 2870 7278 7285
intro 7286
gen 7287
intro 7288
imp 3017 371
all 7290
imp 2620 722
all 7292
imp 7291 7293
imp 7293 7291
imp 7295 89
imp 7294 7296
imp 7297 89
imp 207 7298
imp 1489 7299
imp 1342 371
all 7301
imp 2426 1480
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 1297 2274
imp 2173 7308
imp 7309 89
imp 7307 7310
imp 7311 89
imp 7312 89
imp 1479 7313
imp 7314 89
imp 7315 89
imp 2412 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 136
all 7322
imp 7302 7323
imp 7323 7302
imp 7325 89
imp 7324 7326
imp 7327 89
imp 207 7328
imp 1311 7329
all 7330
spec 2881 17 3244
spec 7331 5 7332
spec 7300 1 7333
mp 992 7334 5075
mp 207 7335 3244
mp 2873 3244 3244
intro 7337
intro 7338
mp 2876 7336 7339
intro 7340
dne 7341
mp 2850 7342 3244
mp 2872 7289 7343
intro 7344
mp 2939 3244 7345
mp 2874 3244 3244
intro 7347
intro 7348
mp 2876 7336 7349
intro 7350
dne 7351
imp 3157 89
all 7353
spec 3757 127 3758
= 1407 5
imp 7356 89
all 7357
imp 7358 89
imp 3114 2518
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 3143
imp 7365 89
imp 7366 89
imp 1414 7367
imp 7368 89
imp 7369 89
imp 3100 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 2285 89
all 7376
imp 7377 89
imp 2442 119
imp 7378 7379
imp 4654 2392
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 2186 4162
imp 4156 7386
imp 7387 89
imp 7385 7388
imp 7389 89
imp 7390 89
imp 2390 7391
imp 7392 89
imp 7393 89
imp 4640 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 4147 2392
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 7388
imp 7405 89
imp 7406 89
imp 3268 7407
imp 7408 89
imp 7409 89
imp 4116 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 119
imp 7399 7416
all 7417
imp 4402 2518
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 1450 4239
imp 4233 7424
imp 7425 89
imp 7423 7426
imp 7427 89
imp 7428 89
imp 1414 7429
imp 7430 89
imp 7431 89
imp 4388 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 4224 2518
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 7426
imp 7443 89
imp 7444 89
imp 2516 7445
imp 7446 89
imp 7447 89
imp 4193 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 119
imp 7437 7454
all 7455
all 7456
spec 2922 142 3244
spec 7457 17 7458
spec 7418 1 7459
spec 7380 5 7460
mp 3154 7461 4467
mp 7375 7462 3244
imp 2482 7359
spec 7464 1 3244
mp 3157 7465 3244
subst 7359 1 5 7463 7466
mp 1392 3244 7467
intro 7468
gen 7469
mp 7354 7355 7470
intro 7471
dne 7472
intro 7473
gen 7474
mp 2872 7352 7475
intro 7476
mp 2940 7346 7477
intro 7478
intro 7479
intro 7480
gen 7481
gen 7482
gen 7483
mp 2948 7276 7484
intro 7485
= 127 17
= 1442 282
imp 7488 89
imp 1568 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 1580 4603
imp 1579 7495
imp 7496 89
imp 7494 7497
imp 7498 89
imp 7499 89
imp 1537 7500
imp 7501 89
imp 7502 89
imp 1535 7503
imp 7504 89
imp 2185 1536
= 1121 599
imp 7507 89
imp 5387 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
= 2232 127
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 2186 7518
imp 2173 7519
imp 7520 89
imp 7513 7521
imp 7522 89
imp 7523 89
imp 7506 7524
imp 7525 89
imp 7526 89
imp 5372 7527
imp 7528 89
= 142 127
imp 4306 7530
imp 7529 7531
imp 4115 2185
imp 3356 2185
imp 6251 4133
all 7535
all 7536
imp 7537 6271
imp 7538 89
imp 7539 89
imp 262 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
= 6823 606
imp 7549 89
imp 7548 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
= 4157 142
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 3365 7560
imp 4156 7561
imp 7562 89
imp 7555 7563
imp 7564 89
imp 7565 89
imp 7534 7566
imp 7567 89
imp 7568 89
imp 7533 7569
imp 7570 89
imp 4147 3359
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 4357
imp 7577 89
imp 7578 89
imp 3383 7579
imp 7580 89
imp 7581 89
imp 4116 7582
imp 7583 89
= 282 5
imp 7584 7585
imp 7571 7586
all 7587
imp 4192 3356
imp 3406 3356
= 184 2194
imp 7591 89
all 7592
imp 7593 89
imp 7594 4210
all 7595
all 7596
s 1312
* 7598 5
s 7599
= 752 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 127
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
imp 7613 89
imp 7597 7614
imp 7615 89
imp 7616 89
imp 262 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
= 1121 777
imp 7626 89
imp 7625 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
= 4234 127
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 3415 7637
imp 4233 7638
imp 7639 89
imp 7632 7640
imp 7641 89
imp 7642 89
imp 7590 7643
imp 7644 89
imp 7645 89
imp 7589 7646
imp 7647 89
imp 4224 3409
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 4410
imp 7654 89
imp 7655 89
imp 3433 7656
imp 7657 89
imp 7658 89
imp 4193 7659
imp 7660 89
= 599 5
imp 7661 7662
imp 7648 7663
all 7664
all 7665
imp 3920 1413
= 1121 810
imp 7668 89
imp 5688 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
= 5702 127
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 3929 7679
imp 5700 7680
imp 7681 89
imp 7674 7682
imp 7683 89
imp 7684 89
imp 7667 7685
imp 7686 89
imp 7687 89
imp 5655 7688
imp 7689 89
imp 5786 3923
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 3929 5707
imp 5700 7696
imp 7697 89
imp 7695 7698
imp 7699 89
imp 7700 89
imp 4850 7701
imp 7702 89
imp 7703 89
imp 5772 7704
imp 7705 89
imp 7706 1637
imp 7690 7707
all 7708
all 7709
all 7710
imp 5866 1570
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
= 5880 127
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 1580 7721
imp 5878 7722
imp 7723 89
imp 7716 7724
imp 7725 89
imp 7726 89
imp 1537 7727
imp 7728 89
imp 7729 89
imp 5832 7730
imp 7731 89
imp 5980 1637
imp 7732 7733
all 7734
all 7735
all 7736
all 7737
spec 1644 282 3244
spec 7738 142 7739
spec 7711 127 7740
spec 7666 5 7741
spec 7588 17 7742
spec 7532 1 7743
mp 7505 7744 3244
mp 3127 7745 3244
mp 7487 3244 7746
intro 7747
gen 7748
mp 3129 3244 7749
intro 7750
dne 7751
mp 37 3244 7752
intro 7753
gen 7754
mp 2900 3244 7755
intro 7756
dne 7757
intro 7758
intro 7759
gen 7760
gen 7761
gen 7762
gen 7763
mp 2923 7486 7764
intro 7765
imp 3114 2517
all 7767
imp 4591 455
all 7769
= 1407 127
imp 7771 89
all 7772
imp 7773 89
imp 7770 7774
imp 7774 7770
imp 7776 89
imp 7775 7777
imp 7778 89
imp 1625 7779
imp 7768 7780
imp 1450 7781
imp 1579 7782
imp 2426 1614
all 7784
imp 6282 2073
all 7786
= 1530 17
imp 7788 89
all 7789
imp 7790 89
imp 7787 7791
imp 7791 7787
imp 7793 89
imp 7792 7794
imp 7795 89
imp 2274 7796
imp 7785 7797
imp 1580 7798
imp 2173 7799
all 7800
imp 4147 1343
all 7802
imp 7594 4133
all 7804
all 7805
imp 7806 7614
imp 7807 89
imp 7808 89
imp 262 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 584
all 7818
imp 7819 5272
imp 5272 7819
imp 7821 89
imp 7820 7822
imp 7823 89
imp 4162 7824
imp 7803 7825
imp 1297 7826
imp 4156 7827
all 7828
all 7829
imp 4224 1343
all 7831
imp 5558 584
all 7833
imp 7834 1392
imp 1392 7834
imp 7836 89
imp 7835 7837
imp 7838 89
imp 4239 7839
imp 7832 7840
imp 1297 7841
imp 4233 7842
all 7843
all 7844
all 7845
spec 1405 142 3244
spec 7846 127 7847
spec 7830 17 7848
spec 7801 5 7849
spec 7783 1 7850
mp 1311 7851 3244
mp 1297 7852 3244
imp 7372 7768
imp 2439 7785
all 7855
imp 4173 7803
all 7857
all 7858
spec 1511 142 3244
spec 7859 17 7860
spec 7856 5 7861
spec 7854 1 7862
mp 2867 7863 3244
mp 1345 7853 7864
imp 7372 3142
imp 2439 2276
all 7867
imp 4173 4164
all 7869
all 7870
spec 1516 142 3244
spec 7871 17 7872
spec 7868 5 7873
spec 7866 1 7874
mp 2867 7875 3244
mp 1311 7876 3244
mp 1297 7877 3244
mp 1351 7865 7878
mp 1393 3244 3244
intro 7880
intro 7881
mp 1396 7879 7882
intro 7883
dne 7884
mp 1388 7885 3244
mp 1392 3244 7886
intro 7887
gen 7888
mp 2869 3244 7889
intro 7890
dne 7891
intro 7892
gen 7893
intro 7894
mp 2873 3244 7895
imp 2870 89
all 7897
imp 2620 89
all 7899
imp 7900 89
spec 2514 17 3244
spec 7901 1 7902
imp 3017 503
all 7904
mp 1394 3244 3244
intro 7906
intro 7907
mp 1396 7879 7908
intro 7909
dne 7910
imp 2442 7359
spec 7912 5 3244
spec 7373 1 3244
mp 2867 7914 3244
intro 7915
mp 7375 7913 7916
mp 1392 7911 7917
mp 1388 3244 7918
intro 7919
gen 7920
mp 2869 3244 7921
intro 7922
dne 7923
mp 7905 3244 7924
intro 7925
gen 7926
mp 7898 7903 7927
intro 7928
dne 7929
intro 7930
mp 2874 7896 7931
intro 7932
intro 7933
intro 7934
gen 7935
gen 7936
gen 7937
mp 2882 7766 7938
intro 7939
spec 3533 1 3244
mp 2540 7941 3244
mp 332 3532 7942
imp 3210 89
imp 584 89
imp 7945 3292
spec 2842 17 3244
spec 7946 5 7947
mp 7944 7948 3244
spec 3267 1 7949
mp 2540 7950 3244
subst 2641 1 0 7951 3548
mp 3528 7943 7952
mp 89 3244 7953
intro 7954
gen 7955
mp 2542 3759 7956
intro 7957
dne 7958
intro 7959
dne 7960
intro 7961
gen 7962
gen 7963
mp 2848 7940 7964
intro 7965
mp 206 3244 3745
intro 7967
imp 3060 206
imp 2870 206
all 7970
imp 998 7971
spec 1653 5 3244
spec 7972 17 7973
mp 7944 7974 3244
spec 7969 1 7975
mp 2538 3244 3244
intro 7977
intro 7978
mp 2539 3244 7979
intro 7980
dne 7981
mp 1032 7982 3244
mp 2537 7976 7983
mp 206 3244 7984
intro 7985
mp 1034 7968 7986
intro 7987
dne 7988
intro 7989
gen 7990
intro 7991
gen 7992
gen 7993
mp 2843 7966 7994
intro 7995
imp 466 2837
all 7997
all 7998
imp 4719 2837
spec 7998 208 3244
spec 8000 1 8001
mp 4715 8002 4723
gen 8003
intro 8004
all 8000
imp 7998 8006
all 8007
imp 4733 2837
all 8009
ind 7998
mp 8010 8011 4760
spec 2676 1 3244
= 51 1
imp 8014 89
imp 8015 2640
imp 332 8016
spec 225 51 3244
spec 8017 1 8018
mp 206 3244 3727
intro 8020
mp 3529 3722 8021
mp 332 8019 8022
refl 51
law 8024
subst 1024 51 1 3244 8025
mp 1024 3244 8026
intro 8027
mp 8015 8023 8028
mp 2640 8013 8029
mp 2648 8030 3244
imp 4765 89
imp 510 2837
spec 8033 1 3244
mp 466 8034 3244
imp 2640 8015
spec 204 51 3244
spec 8036 1 8037
mp 2640 8038 3244
subst 2641 1 51 3244 3548
mp 8014 8039 8040
intro 8041
mp 1025 8035 8042
imp 2647 7945
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
spec 8046 1 3244
imp 997 1045
imp 3210 8050
spec 1048 5 4291
spec 8051 17 8052
mp 371 8053 3244
mp 3210 8054 3244
mp 503 3780 8055
intro 8056
mp 4763 8049 8057
intro 8058
intro 8059
mp 371 8060 3777
intro 8061
mp 2647 8062 3785
intro 8063
mp 2833 8064 3244
mp 8048 3244 8065
intro 8066
gen 8067
mp 2835 8043 8068
intro 8069
dne 8070
intro 8071
mp 466 3244 3244
intro 8073
intro 8074
mp 2667 3244 8075
intro 8076
dne 8077
mp 466 8072 8078
intro 8079
mp 2640 3244 3244
intro 8081
intro 8082
mp 2667 3244 8083
intro 8084
dne 8085
mp 2640 8080 8086
intro 8087
mp 2668 3244 3244
intro 8089
intro 8090
mp 2670 3244 8091
intro 8092
dne 8093
mp 2668 8088 8094
intro 8095
mp 2670 3244 3774
intro 8097
dne 8098
mp 371 8096 8099
intro 8100
mp 2671 8101 3244
mp 8032 3244 8102
intro 8103
gen 8104
mp 2673 8031 8105
intro 8106
dne 8107
mp 2836 3244 8108
intro 8109
imp 92 89
imp 2647 8111
imp 8112 89
spec 2834 1 3244
spec 92 1 3244
mp 92 3780 8115
intro 8116
mp 8113 8114 8117
intro 8118
mp 2836 3244 8119
intro 8120
mp 2648 8110 8121
intro 8122
dne 8123
mp 2836 3244 8124
intro 8125
* 246 1
= 8127 5
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 2831 8132
imp 8133 89
spec 2834 246 3244
mp 2831 3244 3244
spec 102 246 3244
subst 8131 0 1 3549 8137
mp 8131 8136 8138
intro 8139
mp 8134 8135 8140
intro 8141
mp 2836 3244 8142
intro 8143
mp 207 8126 8144
intro 8145
dne 8146
intro 8147
intro 8148
imp 1933 2837
spec 8150 1 3244
mp 510 8151 6998
intro 8152
gen 8153
mp 7998 8149 8154
intro 8155
gen 8156
intro 8157
gen 8158
mp 8008 8012 8159
mp 7999 8005 8160
mp 2838 7996 8161
intro 8162
= 8 51
imp 8164 89
all 8165
imp 8166 89
imp 2824 89
imp 8167 8168
imp 2640 8169
all 8170
s 246
+ 8172 1
* 246 246
= 8173 8174
imp 8175 89
all 8176
imp 8177 89
= 8173 2698
imp 8179 89
all 8180
imp 8181 89
imp 219 8168
imp 2640 8183
all 8184
imp 8185 2831
imp 8182 8186
imp 2820 8187
spec 2815 246 3244
spec 8188 51 8189
+ 246 0
= 8191 246
spec 2818 0 3244
= 8191 1
+ 51 51
= 1 8195
= 8195 1
+ 51 0
s 8198
= 8199 208
add0 51
law 8201
refl 8199
law 8203
subst 8200 8198 51 8202 8204
addS 51 0
law 8206
subst 8197 8199 246 8205 8207
refl 8195
law 8209
subst 8196 8195 246 8208 8210
refl 246
law 8212
subst 2825 246 8195 8211 8213
+ 8195 0
add0 8195
law 8216
+ 1 0
= 8191 8218
refl 8191
law 8220
subst 8219 246 8195 8211 8221
subst 8194 8215 8195 8217 8222
subst 8194 8195 246 8214 8223
mp 8192 8193 8224
intro 8225
mp 2820 8190 8226
+ 8172 51
= 8228 8174
spec 8176 51 3244
= 8228 1
+ 51 8195
+ 51 8232
= 1 8174
= 8174 1
* 8195 8195
= 8236 1
+ 8195 8195
+ 8195 1
+ 51 319
= 8239 8240
+ 51 5
+ 8242 1
+ 51 8
= 8243 8244
all 8245
spec 23 51 3244
spec 8246 51 8247
spec 8241 8195 8248
* 51 8195
+ 8250 8250
= 8251 1
+ 8195 8250
= 8253 8239
= 8250 1
+ 2684 2684
= 8256 1
+ 51 2684
= 8258 319
spec 56 51 3244
refl 8258
law 8261
subst 8259 2684 51 8260 8262
+ 1 2684
= 8256 8264
refl 8256
law 8266
subst 8265 2684 51 8260 8267
subst 8257 8258 8195 8263 8268
* 51 319
+ 2684 55
= 8270 8271
* 51 8
+ 248 55
= 8273 8274
all 8275
spec 74 51 3244
spec 8276 51 8277
spec 8272 51 8278
subst 8255 8256 8195 8269 8279
refl 8253
law 8281
subst 8254 8250 8195 8280 8282
+ 1 8250
= 8251 8284
refl 8251
law 8286
subst 8285 8250 8195 8280 8287
subst 8252 8253 8238 8283 8288
* 8195 1
+ 55 55
= 8290 8291
* 8242 1
+ 55 59
= 8293 8294
all 8295
spec 80 51 3244
spec 8296 51 8297
spec 8292 8195 8298
subst 8237 8251 8238 8289 8299
subst 8237 8238 8233 8249 8300
* 8195 246
= 8302 8290
refl 8302
law 8304
subst 8303 246 8195 8211 8305
* 1 246
= 8174 8307
refl 8174
law 8309
subst 8308 246 8195 8211 8310
subst 8235 8302 8236 8306 8311
subst 8235 8236 8233 8301 8312
subst 8234 8174 8233 8313 8310
+ 8232 51
= 8315 1
+ 8195 51
+ 51 8317
= 8318 319
spec 8241 51 8248
refl 8318
law 8321
subst 8319 8317 8232 8320 8322
+ 8232 1
+ 51 8239
= 8324 8325
spec 8246 8195 8247
spec 8326 51 8327
subst 8316 8318 8233 8323 8328
+ 1 51
= 8228 8330
= 8172 1
s 8195
= 1 8317
= 8317 1
s 8215
= 8336 208
refl 8336
law 8338
subst 8337 8215 8195 8217 8339
addS 8195 0
law 8341
subst 8335 8336 8333 8340 8342
refl 8317
law 8344
subst 8334 8317 8333 8343 8345
= 8172 208
refl 8172
law 8348
subst 8347 246 8195 8211 8349
subst 8332 8333 8317 8346 8350
subst 8332 8317 8232 8320 8351
refl 8228
law 8353
subst 8331 8172 8232 8352 8354
subst 8231 8315 8233 8329 8355
subst 8231 8233 8174 8314 8356
mp 8229 8230 8357
intro 8358
mp 8178 8227 8359
= 247 51
imp 8361 89
all 8362
imp 8363 89
spec 196 51 3244
imp 123 2640
imp 1023 8366
all 8367
spec 140 246 3244
spec 8368 1 8369
spec 8367 51 8370
mp 2640 8371 3244
mp 8167 8372 3244
mp 8364 8365 8373
intro 8374
intro 8375
intro 8376
gen 8377
mp 8171 8360 8378
mp 2831 8163 8379
intro 8380
= 2704 142
imp 8382 89
all 8383
imp 8384 89
= 649 2698
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8385 8390
imp 8391 89
imp 8392 123
all 8393
imp 8394 2808
imp 2640 8395
all 8396
imp 8397 89
imp 1023 8398
imp 8399 89
imp 1032 8400
imp 8400 1032
imp 8402 89
imp 8401 8403
spec 2806 5 3244
mp 8402 3244 3244
intro 8406
intro 8407
mp 8404 8405 8408
intro 8409
dne 8410
mp 1023 3244 3244
imp 367 7945
imp 2640 8413
spec 8414 1 3244
mp 2640 8415 3244
imp 4747 89
imp 8417 367
spec 2694 5 3244
spec 8418 1 8419
imp 8392 89
all 8421
spec 2745 17 3244
= 649 142
imp 8424 89
all 8425
imp 8426 89
spec 196 127 3244
* 386 386
+ 8429 1
= 8430 142
imp 8431 89
all 8432
imp 8433 89
= 649 8429
imp 8435 89
all 8436
imp 8437 89
* 648 648
= 7099 8439
imp 8440 89
all 8441
imp 8442 89
+ 8439 1
= 8444 5
imp 8445 89
all 8446
imp 8447 89
= 7099 5
imp 8449 89
all 8450
imp 8451 89
imp 8448 8452
imp 8443 8453
+ 876 1
= 8455 17
imp 8456 89
all 8457
imp 8458 89
= 8455 5
imp 8460 89
all 8461
imp 8462 89
imp 123 8463
imp 8459 8464
all 8465
* 183 183
spec 140 386 3244
spec 8466 8467 8468
spec 8454 127 8469
mp 8438 8470 3244
= 8430 427
imp 8472 89
all 8473
imp 8474 89
= 8444 2772
imp 8476 89
all 8477
imp 8478 89
= 2773 5
imp 8480 89
all 8481
imp 8482 89
imp 8483 8448
imp 8479 8484
* 650 650
+ 8486 1
= 8487 17
imp 8488 89
all 8489
imp 8490 89
= 8487 5
imp 8492 89
all 8493
imp 8494 89
imp 123 8495
imp 8491 8496
all 8497
* 1 1
spec 140 8467 3244
spec 8498 8499 8500
spec 8485 127 8501
= 649 17
imp 8503 89
all 8504
imp 8505 89
= 649 5
imp 8507 89
all 8508
imp 8509 89
= 8444 69
imp 8511 89
all 8512
imp 8513 89
imp 8510 8514
imp 8506 8515
= 7099 127
imp 8517 89
all 8518
imp 8519 89
* 650 17
+ 8521 1
= 8522 163
imp 8523 89
all 8524
imp 8525 89
imp 123 8526
imp 8520 8527
all 8528
= 8455 127
imp 8530 89
all 8531
imp 8532 89
* 876 17
+ 8534 1
= 8535 163
imp 8536 89
all 8537
imp 8538 89
imp 123 8539
imp 8533 8540
all 8541
all 8542
spec 172 183 3244
spec 8543 1 8544
spec 8529 183 8545
spec 8516 1 8546
imp 136 8510
imp 2497 8548
= 7099 17
imp 8550 89
all 8551
imp 8552 89
imp 123 8452
imp 8553 8554
all 8555
spec 140 183 3244
spec 8556 5 8557
spec 8549 1 8558
mp 4743 8559 3244
= 2704 282
imp 8561 89
all 8562
imp 8563 89
= 7099 2698
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8564 8569
imp 8570 89
imp 8571 136
spec 8572 1 3244
mp 8392 8573 3244
mp 123 8560 8574
mp 4747 8547 8575
mp 4747 8576 8575
mp 8475 8502 8577
mp 8385 3244 3244
intro 8579
intro 8580
mp 8391 3244 8581
intro 8582
dne 8583
mp 8385 8578 8584
mp 8434 8471 8585
mp 8427 8428 8586
mp 89 3244 8587
intro 8588
gen 8589
mp 8422 8423 8590
intro 8591
dne 8592
intro 8593
mp 2692 8420 8594
mp 219 8416 8595
mp 503 8596 3244
intro 8597
intro 8598
intro 8599
gen 8600
mp 8397 8412 8601
intro 8602
mp 8400 8411 8603
intro 8604
intro 8605
intro 8606
gen 8607
gen 8608
mp 2816 8381 8609
intro 8610
mp 2646 3244 8083
intro 8612
dne 8613
mp 2640 3244 8614
imp 2788 89
all 8616
spec 2745 5 3244
imp 4747 2648
imp 992 8619
imp 997 8620
spec 2757 5 3244
spec 8621 17 8622
mp 3210 8623 3244
mp 1023 8624 3244
= 752 183
imp 8626 89
all 8627
imp 8628 89
imp 201 4747
imp 8629 8630
imp 123 8510
imp 8506 8632
all 8633
spec 140 6 3244
spec 8634 208 8635
spec 8631 17 8636
imp 136 6993
spec 190 5 3244
spec 8638 1 8639
imp 8392 136
spec 8641 1 3244
mp 2788 8642 3244
mp 123 8640 8643
mp 188 8637 8644
imp 8392 1933
spec 2770 17 3244
mp 992 8647 5075
spec 8646 1 8648
mp 2788 8649 3244
mp 510 8645 8650
mp 827 8625 8651
mp 2161 8652 3244
mp 89 3244 8653
intro 8654
gen 8655
mp 8617 8618 8656
intro 8657
dne 8658
intro 8659
intro 8660
intro 8661
gen 8662
mp 2798 8615 8663
intro 8664
intro 8665
mp 2802 3244 8666
mp 2640 8013 3244
mp 2648 8668 3244
imp 8571 123
all 8670
imp 8671 7945
imp 2640 8672
spec 8673 1 3244
spec 2664 1 3244
spec 2663 17 8675
spec 501 5 3244
* 5 17
= 8678 1
= 1 69
= 70 1442
spec 66 5 3244
spec 8681 1 8682
refl 59
law 8684
subst 8680 59 64 8683 8685
subst 8679 59 17 3244 8686
mp 3494 8677 8687
intro 8688
mp 503 8676 8689
= 0 17
spec 3530 17 3531
spec 6181 17 6182
mp 6179 8693 6184
mp 992 8694 3244
mp 580 8692 8695
refl 17
law 8697
subst 1754 17 0 3244 8698
mp 8691 8696 8699
intro 8700
mp 1297 8690 8701
mp 206 8702 3727
intro 8703
mp 3529 3722 8704
mp 332 8019 8705
imp 4747 1981
spec 204 5 3244
spec 8707 17 8708
mp 827 8709 3244
= 70 17
spec 53 5 3244
subst 8711 51 1 8040 8712
subst 8680 59 5 8713 8685
subst 1980 59 17 3244 8714
mp 2017 8710 8715
intro 8716
mp 1024 8717 8026
intro 8718
mp 8015 8706 8719
mp 2640 8674 8720
= 2773 142
imp 8722 89
all 8723
imp 8724 89
* 127 127
+ 8726 1
= 8727 282
imp 8728 89
all 8729
imp 8730 89
imp 8731 8572
= 2773 599
imp 8733 89
all 8734
imp 8735 89
= 2704 599
imp 8737 89
all 8738
imp 8739 89
= 8455 2698
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8740 8745
imp 8746 89
imp 8747 123
imp 8736 8748
all 8749
spec 2792 127 3244
spec 8750 5 8751
spec 8732 1 8752
all 1936
imp 8754 89
= 2773 436
imp 8756 89
all 8757
imp 8758 89
= 8727 1965
imp 8760 89
all 8761
imp 8762 89
+ 1965 1
= 8764 5
imp 8765 89
all 8766
imp 8767 89
= 8727 5
imp 8769 89
all 8770
imp 8771 89
imp 8768 8772
imp 8763 8773
* 142 142
+ 8775 1
= 8776 17
imp 8777 89
all 8778
imp 8779 89
= 8776 5
imp 8781 89
all 8782
imp 8783 89
imp 123 8784
imp 8780 8785
all 8786
spec 140 427 3244
spec 8787 69 8788
spec 8774 127 8789
= 128 142
imp 8791 89
all 8792
imp 8793 89
= 8727 1871
imp 8795 89
all 8796
imp 8797 89
imp 136 8798
imp 8794 8799
= 143 282
imp 8801 89
all 8802
imp 8803 89
= 162 1839
imp 8805 89
all 8806
imp 8807 89
imp 123 8808
imp 8804 8809
all 8810
* 282 17
+ 8812 1
= 8813 163
imp 8814 89
all 8815
imp 8816 89
imp 123 8817
imp 7774 8818
all 8819
all 8820
spec 172 5 3244
spec 8821 17 8822
spec 8811 5 8823
spec 8800 5 8824
imp 132 89
imp 722 89
imp 8827 451
spec 221 17 3244
spec 8828 5 8829
mp 8826 8830 3244
mp 462 8825 8831
mp 5035 8832 5106
mp 8759 8790 8833
= 69 127
imp 5087 8768
spec 125 69 3244
spec 8836 127 8837
mp 8835 8838 3244
mp 8755 8834 8839
mp 8725 8753 8840
mp 8392 8841 3244
intro 8842
gen 8843
mp 8394 8721 8844
mp 503 8845 8689
mp 89 3244 8846
intro 8847
all 8641
spec 8673 5 3244
mp 1023 8850 3244
= 8727 142
imp 8852 89
all 8853
imp 8854 89
= 8776 282
imp 8856 89
all 8857
imp 8858 89
imp 8571 722
imp 8859 8860
spec 8750 17 8751
spec 8861 1 8862
= 8727 436
imp 8864 89
all 8865
imp 8866 89
= 8776 1965
imp 8868 89
all 8869
imp 8870 89
imp 8768 8784
imp 8871 8872
* 282 282
+ 8874 1
= 8875 17
imp 8876 89
all 8877
imp 8878 89
= 8875 5
imp 8880 89
all 8881
imp 8882 89
imp 123 8883
imp 8879 8884
all 8885
spec 140 2772 3244
spec 8886 69 8887
spec 8873 127 8888
= 128 127
imp 8890 89
all 8891
imp 8892 89
= 143 142
imp 8894 89
all 8895
imp 8896 89
= 8776 1871
imp 8898 89
all 8899
imp 8900 89
imp 722 8901
imp 8897 8902
= 1407 282
imp 8904 89
all 8905
imp 8906 89
= 8813 1839
imp 8908 89
all 8909
imp 8910 89
imp 123 8911
imp 8907 8912
all 8913
= 1530 127
imp 8915 89
all 8916
imp 8917 89
* 599 17
+ 8919 1
= 8920 163
imp 8921 89
all 8922
imp 8923 89
imp 123 8924
imp 8918 8925
all 8926
all 8927
spec 172 17 3244
spec 8928 17 8929
spec 8914 17 8930
spec 8903 5 8931
spec 107 17 3244
mp 8893 8932 8933
mp 132 8934 3244
mp 8867 8889 8935
mp 8755 8936 8839
mp 8855 8863 8937
mp 8392 8938 3244
intro 8939
gen 8940
mp 8849 8851 8941
mp 3210 8942 3244
mp 89 3244 8943
intro 8944
mp 215 8848 8945
intro 8946
dne 8947
mp 89 3244 8948
intro 8949
gen 8950
mp 370 3244 8951
intro 8952
dne 8953
intro 8954
mp 466 8955 8078
intro 8956
mp 2640 8957 8086
intro 8958
mp 2668 8959 8094
intro 8960
mp 371 8961 8099
intro 8962
mp 2671 8963 3244
mp 89 3244 8964
intro 8965
gen 8966
mp 2673 8669 8967
intro 8968
dne 8969
intro 8970
dne 8971
intro 8972
mp 2798 3244 3244
intro 8974
intro 8975
mp 2800 3244 8976
intro 8977
dne 8978
mp 2798 8973 8979
intro 8980
mp 2800 3244 8083
intro 8982
dne 8983
mp 2640 8981 8984
intro 8985
mp 2801 8986 3244
intro 8987
mp 2803 8667 8988
intro 8989
gen 8990
mp 2807 8611 8991
intro 8992
spec 2694 1 3244
spec 2693 5 8994
= 752 127
imp 8996 89
all 8997
imp 8998 89
spec 196 17 3244
+ 2698 1
= 9001 127
imp 9002 89
all 9003
imp 9004 89
= 649 8467
imp 9006 89
all 9007
imp 9008 89
+ 8467 1
= 9010 5
imp 9011 89
all 9012
imp 9013 89
imp 9014 8510
imp 9009 9015
* 208 208
spec 8556 9017 8557
spec 9016 17 9018
mp 2785 3244 3244
intro 9020
intro 9021
mp 2787 3244 9022
intro 9023
dne 9024
mp 2785 9019 9025
= 9001 2772
imp 9027 89
all 9028
imp 9029 89
= 9010 8726
imp 9031 89
all 9032
imp 9033 89
imp 8772 9014
imp 9034 9035
= 8430 17
imp 9037 89
all 9038
imp 9039 89
= 8430 5
imp 9041 89
all 9042
imp 9043 89
imp 123 9044
imp 9040 9045
all 9046
spec 140 9017 3244
spec 9047 427 9048
spec 9036 17 9049
= 9010 163
imp 9051 89
all 9052
imp 9053 89
imp 201 9054
imp 827 9055
= 752 142
imp 9057 89
all 9058
imp 9059 89
* 386 17
+ 9061 1
= 9062 1871
imp 9063 89
all 9064
imp 9065 89
imp 123 9066
imp 9060 9067
all 9068
* 648 17
+ 9070 1
= 9071 163
imp 9072 89
all 9073
imp 9074 89
imp 123 9075
imp 2497 9076
all 9077
all 9078
spec 172 208 3244
spec 9079 5 9080
spec 9069 208 9081
spec 9056 5 9082
mp 466 9083 3244
mp 466 9084 3244
mp 9030 9050 9085
mp 2777 9086 3244
mp 9005 9026 9087
mp 8999 9000 9088
intro 9089
mp 2666 8995 9090
intro 9091
intro 9092
gen 9093
gen 9094
gen 9095
mp 2793 8993 9096
intro 9097
imp 2788 510
imp 992 9099
spec 2767 5 3244
spec 9100 1 9101
mp 1023 9102 3244
mp 2723 9103 3244
intro 9104
gen 9105
intro 9106
gen 9107
mp 2771 9098 9108
intro 9109
imp 375 510
spec 646 5 3244
spec 9111 1 9112
= 184 17
imp 9114 89
all 9115
imp 9116 89
spec 196 5 3244
= 2773 17
imp 9119 89
all 9120
imp 9121 89
= 184 2772
imp 9123 89
all 9124
imp 9125 89
= 752 8726
imp 9127 89
all 9128
imp 9129 89
imp 8772 4747
imp 9130 9131
spec 8634 427 8635
spec 9132 5 9133
spec 2763 5 3244
mp 1023 9135 3244
mp 9126 9134 9136
= 2773 427
imp 9138 89
all 9139
imp 9140 89
= 8727 2772
imp 9142 89
all 9143
imp 9144 89
imp 8483 8772
imp 9145 9146
spec 8787 8499 8788
spec 9147 5 9148
= 8727 69
imp 9150 89
all 9151
imp 9152 89
imp 136 9153
imp 132 9154
spec 8821 1 8822
spec 170 5 9156
spec 9155 1 9157
mp 123 9158 3244
mp 123 9159 3244
mp 9141 9149 9160
mp 2716 3244 3244
intro 9162
intro 9163
mp 2722 3244 9164
intro 9165
dne 9166
mp 2716 9161 9167
mp 9122 9137 9168
mp 9117 9118 9169
intro 9170
mp 215 9113 9171
intro 9172
intro 9173
gen 9174
gen 9175
mp 2768 9110 9176
intro 9177
+ 249 1
= 9179 427
imp 9180 89
all 9181
imp 9182 89
= 7 249
imp 9184 89
all 9185
imp 9186 89
= 184 5047
imp 9188 89
all 9189
imp 9190 89
= 5048 5
imp 9192 89
all 9193
imp 9194 89
imp 9195 201
imp 9191 9196
s 55
spec 4750 9198 4751
spec 9197 8499 9199
= 208 9198
= 6 1
imp 9202 201
spec 125 208 3244
spec 9203 9198 9204
= 1 249
= 249 1
spec 15 1 3244
spec 14 51 9208
+ 5 51
= 1 9210
= 9210 1
s 8218
+ 5 0
s 9214
= 9215 208
add0 1
law 9217
refl 9213
law 9219
subst 9216 8218 1 9218 9220
addS 1 0
law 9222
subst 9212 9213 208 9221 9223
refl 8330
law 9225
subst 9211 8330 208 9224 9226
= 249 208
refl 9198
law 9229
subst 9228 55 1 7240 9230
subst 9207 208 8330 9227 9231
subst 9207 8330 319 9209 9232
subst 9206 9198 319 9233 9230
subst 9202 8330 319 9209 9227
subst 9202 319 9198 9234 9235
mp 9201 9205 9236
mp 9187 9200 9237
= 5048 2772
imp 9239 89
all 9240
imp 9241 89
imp 8483 9195
imp 9242 9243
= 5038 17
imp 9245 89
all 9246
imp 9247 89
= 5038 5
imp 9249 89
all 9250
imp 9251 89
imp 123 9252
imp 9248 9253
all 9254
spec 140 9198 3244
spec 9255 8499 9256
spec 9244 8499 9257
= 5048 69
imp 9259 89
all 9260
imp 9261 89
imp 123 9262
imp 328 9263
imp 1023 9264
spec 5065 1 5066
spec 5064 1 9266
spec 9265 1 9267
mp 2640 9268 3244
spec 6181 1 6182
mp 6179 9270 6184
mp 2640 9271 3244
mp 332 9269 9272
spec 107 1 3244
mp 107 9273 9274
mp 9183 9258 9275
= 8499 8499
= 427 1
imp 9278 8483
spec 125 8499 3244
spec 9279 8499 9280
refl 8499
law 9282
mp 9277 9281 9283
mp 2708 9276 9284
mp 9183 9238 9285
intro 9286
gen 9287
mp 2764 9178 9288
intro 9289
= 17 51
imp 9291 89
imp 1981 2648
imp 9292 9293
imp 997 9294
spec 2752 5 3244
spec 9295 1 9296
mp 1045 9297 3244
= 51 5
spec 8036 5 8037
mp 1023 9300 3244
mp 9299 9301 6970
intro 9302
mp 2748 9298 9303
spec 8707 1 8708
mp 201 9305 3244
mp 202 9304 9306
intro 9307
intro 9308
intro 9309
gen 9310
gen 9311
mp 2758 9290 9312
intro 9313
mp 2644 3244 3244
intro 9315
intro 9316
mp 2646 3244 9317
intro 9318
dne 9319
spec 2643 5 9320
mp 1045 9321 3244
mp 2748 9322 3244
mp 119 3244 9323
intro 9324
intro 9325
intro 9326
intro 9327
gen 9328
gen 9329
mp 2753 9314 9330
intro 9331
= 2704 183
imp 9333 89
all 9334
imp 9335 89
+ 286 1
= 9337 2698
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9336 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 2745 9347
all 9348
= 2704 0
imp 9350 89
all 9351
imp 9352 89
= 319 2698
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9353 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
ind 2745
spec 9361 0 3244
mp 2691 9365 3244
intro 9366
mp 9363 9364 9367
= 2704 648
imp 9369 89
all 9370
imp 9371 89
+ 887 1
= 9373 2698
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9372 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 2788 9383
spec 2741 5 3244
spec 9384 1 9385
mp 2723 9386 3244
mp 2739 3244 9387
intro 9388
gen 9389
mp 2744 3244 9390
intro 9391
dne 9392
intro 9393
gen 9394
mp 9349 9368 9395
mp 2746 9332 9396
intro 9397
= 9001 183
imp 9399 89
all 9400
imp 9401 89
s 6
* 9403 9403
= 9337 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9402 9409
imp 9410 89
spec 2737 208 3244
* 286 286
= 7 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 9014 9418
imp 9419 89
= 8 8467
imp 9421 89
all 9422
imp 9423 89
= 2698 1
imp 9424 9425
imp 9014 9426
spec 229 9017 3244
spec 9427 6 9428
= 2729 5
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
= 8 386
imp 9435 89
all 9436
imp 9437 89
imp 9434 9438
spec 2694 6 3244
spec 9439 9017 9440
mp 9342 9441 3244
mp 9402 9429 9442
mp 2720 3244 3244
intro 9444
intro 9445
mp 2722 3244 9446
intro 9447
dne 9448
mp 2720 9443 9449
spec 2711 208 3244
subst 9420 9017 6 9450 9451
mp 9411 9412 9452
intro 9453
mp 2739 3244 9454
intro 9455
spec 2737 1 3244
= 25 183
imp 9458 89
all 9459
imp 9460 89
imp 136 8483
imp 2777 9462
= 8727 17
imp 9464 89
all 9465
imp 9466 89
imp 123 8772
imp 9467 9468
all 9469
spec 140 8499 3244
spec 9470 5 9471
spec 9463 6 9472
mp 2716 9473 9167
spec 117 5 3244
mp 9461 9474 9475
mp 9336 3244 9476
mp 9341 9477 3244
intro 9478
mp 9344 9457 9479
intro 9480
mp 2739 3244 9481
intro 9482
mp 9342 9456 9483
intro 9484
dne 9485
intro 9486
gen 9487
gen 9488
mp 2742 9398 9489
intro 9490
spec 107 8499 3244
mp 2708 3244 9492
spec 2702 1 3244
mp 2702 9493 9494
intro 9495
gen 9496
mp 2712 9491 9497
intro 9498
s 8499
+ 1 1
+ 9500 9501
= 9502 9017
spec 2700 9501 3244
+ 5 5
+ 2696 9505
= 9506 1
+ 1 8499
+ 1 9508
+ 51 9509
= 1 2698
* 319 319
* 8242 8242
= 9513 1
+ 319 9508
spec 8246 1 8247
spec 8245 9508 9516
* 1 319
+ 8270 9518
* 51 8242
* 5 8242
+ 9520 9521
= 9522 1
+ 319 9518
+ 8242 9521
= 9525 8243
= 9521 1
+ 52 8499
* 5 51
+ 9529 427
+ 1 427
= 9530 9531
spec 53 1 3244
refl 9528
law 9534
subst 9532 52 1 9533 9535
* 5 319
+ 9529 59
= 9537 9538
spec 74 1 3244
spec 73 51 9540
spec 9539 1 9541
subst 9527 9528 9508 9536 9542
refl 9524
law 9544
subst 9526 9518 9508 9543 9545
+ 1 9521
= 9522 9547
= 9520 1
+ 2684 248
= 9550 1
+ 51 55
+ 51 248
= 9553 319
refl 9552
law 9555
subst 9554 55 1 7240 9556
+ 1 248
= 9550 9558
refl 8271
law 9560
subst 9559 2684 51 8260 9561
subst 9551 9552 319 9557 9562
spec 8272 1 8278
subst 9549 8271 319 9563 9564
refl 9519
law 9566
subst 9548 8270 319 9565 9567
subst 9523 9524 9515 9546 9568
spec 8296 1 8297
spec 8295 319 9570
subst 9514 9519 9515 9569 9571
subst 9514 9515 9510 9517 9572
* 319 208
* 8242 6
= 9575 8293
refl 9574
law 9577
subst 9576 208 319 9235 9578
* 1 6
= 2698 9580
refl 9017
law 9582
subst 9581 208 319 9235 9583
subst 9425 9574 9512 9579 9584
subst 9425 9512 9510 9573 9585
subst 9511 9017 9510 9586 9583
+ 51 8499
+ 9588 9501
+ 51 427
+ 9590 9505
= 9591 1
+ 8499 9501
+ 51 9593
+ 427 9505
+ 51 9595
= 9596 319
= 9595 1
+ 8499 1
+ 1 9599
+ 427 5
+ 5 9601
= 9602 8
= 2704 9531
spec 15 8499 3244
spec 9604 1 9605
refl 9600
law 9607
subst 9603 9599 9508 9606 9608
+ 427 8
+ 5 2704
= 9610 9611
+ 2772 8
+ 5 2773
= 9613 9614
all 9615
spec 34 8499 3244
spec 9616 1 9617
spec 9612 1 9618
subst 9598 9600 9509 9609 9619
refl 9594
law 9621
subst 9597 9593 9509 9620 9622
+ 9590 1
+ 51 2704
= 9624 9625
spec 8246 8499 8247
spec 9626 9501 9627
subst 9592 9594 9510 9623 9628
+ 1 9505
= 9506 9630
= 2696 1
+ 8499 51
spec 9604 51 9605
+ 427 51
= 1 9635
= 9635 1
+ 8499 0
s 9638
+ 427 0
s 9640
= 9641 208
add0 8499
law 9643
refl 9639
law 9645
subst 9642 9638 8499 9644 9646
addS 8499 0
law 9648
subst 9637 9639 9500 9647 9649
refl 9633
law 9651
subst 9636 9633 9500 9650 9652
subst 9632 9633 9588 9634 9653
refl 9502
law 9655
subst 9631 9500 9588 9654 9656
subst 9507 9589 9510 9629 9657
subst 9507 9510 9017 9587 9658
mp 9503 9504 9659
intro 9660
gen 9661
mp 2703 9499 9662
intro 9663
imp 219 89
spec 646 1 3244
spec 645 5 9666
mp 9665 9667 3244
mp 201 3244 9668
intro 9669
dne 9670
intro 9671
gen 9672
gen 9673
mp 2695 9664 9674
intro 9675
+ 2678 0
= 9677 0
spec 2681 0 3244
= 9677 1
+ 0 0
add0 0
law 9682
= 9677 8218
mul0 0
law 9685
refl 9677
law 9687
subst 9684 2678 0 9686 9688
subst 9680 9681 0 9683 9689
mp 9678 9679 9690
intro 9691
mp 2683 3244 9692
= 8198 2684
spec 2686 0 3244
= 8198 1
= 1 2684
refl 2684
law 9698
subst 9697 2684 51 8260 9699
subst 9696 51 2684 9700 8202
mp 9694 9695 9701
intro 9702
mp 2688 9693 9703
intro 9704
mp 2691 9676 9705
intro 9706
spec 2660 1 3244
mp 2640 9708 3244
mp 2648 9709 3244
imp 510 89
imp 2640 9711
imp 9712 89
imp 9713 89
imp 503 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
spec 9717 1 3244
spec 2663 5 8675
mp 371 9721 3244
spec 3530 5 3531
spec 6181 5 6182
mp 6179 9724 6184
mp 1023 9725 3244
mp 328 9723 9726
subst 1026 5 0 3244 6969
mp 5077 9727 9728
intro 9729
mp 2367 9722 9730
mp 206 9731 3727
intro 9732
mp 3529 3722 9733
mp 332 8019 9734
mp 8015 9735 8028
mp 2640 3244 9736
spec 225 1 3244
spec 224 5 9738
spec 1657 1 3244
spec 1656 5 9740
mp 371 9741 3244
mp 2367 9742 9730
mp 219 9739 9743
mp 2649 9744 3244
mp 466 9737 9745
intro 9746
mp 2668 3772 9747
intro 9748
mp 2671 9720 9749
intro 9750
intro 9751
mp 2649 3244 3244
intro 9753
intro 9754
mp 2651 3244 9755
intro 9756
dne 9757
mp 2649 9752 9758
intro 9759
mp 1025 3244 3244
intro 9761
intro 9762
mp 2651 3244 9763
intro 9764
dne 9765
mp 1025 9760 9766
intro 9767
mp 2652 3244 3244
intro 9769
intro 9770
mp 2654 3244 9771
intro 9772
dne 9773
mp 2652 9768 9774
intro 9775
mp 2654 3244 3774
intro 9777
dne 9778
mp 371 9776 9779
intro 9780
mp 2655 9781 3244
mp 9719 3244 9782
intro 9783
gen 9784
mp 2657 9710 9785
intro 9786
dne 9787
intro 9788
intro 9789
gen 9790
mp 2677 9707 9791
intro 9792
spec 1663 1 3244
subst 371 5 0 3244 3244
mp 1662 9794 9795
mp 206 3244 9796
intro 9797
intro 9798
intro 9799
gen 9800
gen 9801
mp 2665 9793 9802
intro 9803
imp 1026 89
imp 9805 89
imp 1025 9806
imp 9807 89
imp 9808 89
imp 503 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
spec 9812 1 3244
mp 2649 9761 3244
intro 9816
mp 2652 3772 9817
intro 9818
mp 2655 9815 9819
intro 9820
mp 9814 3244 9821
intro 9822
dne 9823
intro 9824
intro 9825
gen 9826
mp 2644 8081 9827
intro 9828
mp 2647 3244 9829
intro 9830
dne 9831
intro 9832
intro 9833
gen 9834
mp 2661 9804 9835
intro 9836
= 184 1359
imp 9838 89
all 9839
imp 9840 89
imp 9841 1328
all 9842
all 9843
s 650
* 9845 5
s 9846
= 649 9847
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
imp 9844 9861
imp 9862 89
imp 9863 89
imp 262 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
= 1 267
imp 2626 9873
imp 9872 9874
all 9875
all 9876
imp 2631 9877
all 9878
imp 266 1178
all 9880
all 9881
= 649 249
imp 9883 89
all 9884
imp 9885 89
+ 254 142
= 17 9887
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
imp 9886 9892
imp 9893 89
imp 9894 89
imp 9882 9895
imp 9896 89
imp 9897 89
imp 262 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
* 0 17
= 1 9907
imp 2936 9908
imp 9906 9909
all 9910
all 9911
ind 2631
* 0 127
= 1 9914
spec 49 17 3244
refl 9907
law 9917
subst 9915 9907 0 9916 9918
imp 1342 1685
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 1691 1351
imp 1311 9925
imp 9926 89
imp 9924 9927
imp 9928 89
imp 9929 89
imp 1683 9930
imp 9931 89
imp 9932 89
imp 2851 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 2930 9938
imp 9939 2934
imp 9940 89
imp 1613 1685
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 1691 1625
imp 1579 9947
imp 9948 89
imp 9946 9949
imp 9950 89
imp 9951 89
imp 1683 9952
imp 9953 89
imp 9954 89
imp 1598 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 2601 9960
imp 9961 2624
imp 9962 89
imp 9963 206
spec 1713 127 3244
spec 9964 1 9965
imp 3114 3495
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 2367 1625
imp 1579 9972
imp 9973 89
imp 9971 9974
imp 9975 89
imp 9976 89
imp 3493 9977
imp 9978 89
imp 9979 89
imp 3100 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 2601 9985
imp 9986 3133
imp 9987 89
imp 266 1328
all 9989
all 9990
imp 9991 1082
imp 9992 89
imp 9993 89
imp 262 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 1024
spec 1095 142 3244
spec 10003 5 10004
mp 9906 10005 3244
subst 9988 5 51 10006 3244
mp 9941 9966 10007
subst 119 0 9907 9919 10008
intro 10009
intro 10010
gen 10011
gen 10012
mp 9912 9913 10013
* 1 599
= 17 10015
imp 10016 89
imp 3114 10017
imp 10018 89
imp 10019 89
all 10020
= 184 4322
imp 10022 89
all 10023
imp 10024 89
imp 10025 1554
all 10026
all 10027
s 876
* 10029 5
s 10030
= 752 10031
imp 10032 89
all 10033
imp 10034 89
* 1 10031
+ 10036 127
= 17 10037
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10035 10042
imp 10043 89
imp 10044 89
imp 10028 10045
imp 10046 89
imp 10047 89
imp 262 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
* 1 606
= 5 10057
imp 10058 89
imp 2224 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10056 10064
imp 880 2210
all 10066
all 10067
imp 10068 1109
imp 10069 89
imp 10070 89
imp 262 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
* 1 777
= 5 10080
imp 10081 89
imp 4147 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10079 10087
all 10088
spec 1131 282 3244
spec 10089 17 10090
spec 10065 5 10091
mp 9872 10092 3244
= 5 514
imp 2184 4176
imp 10095 5535
imp 10096 89
imp 10097 89
all 10098
spec 2544 1 3244
spec 2543 282 10100
* 648 282
= 17 10102
= 127 1
+ 5 599
= 10105 1
* 142 282
+ 10107 282
* 650 599
= 1 10109
= 10109 1
+ 51 142
* 10112 282
+ 51 282
* 10114 599
= 10115 1
+ 282 10107
+ 1 599
= 1530 10118
spec 15 282 3244
spec 10119 10107 10120
* 51 282
+ 10122 10107
* 51 599
* 282 599
+ 10124 10125
+ 1 10125
= 10126 10127
spec 56 282 3244
refl 10123
law 10130
subst 10128 10122 282 10129 10131
* 10114 1
+ 55 1346
= 10133 10134
spec 8296 142 8297
spec 10135 282 10136
subst 10116 10123 10117 10132 10137
subst 10116 10117 10108 10121 10138
= 10109 10015
= 650 1
+ 142 51
spec 5328 51 5329
+ 282 51
= 1 10144
= 10144 1
+ 142 0
s 10147
+ 282 0
s 10149
= 10150 208
add0 142
law 10152
refl 10148
law 10154
subst 10151 10147 142 10153 10155
addS 142 0
law 10157
subst 10146 10148 648 10156 10158
refl 10142
law 10160
subst 10145 10142 648 10159 10161
subst 10141 10142 10112 10143 10162
refl 10102
law 10164
subst 10140 648 10112 10163 10165
subst 10111 10113 10108 10139 10166
subst 10110 10102 10108 10167 10165
= 10105 10118
= 649 1361
imp 10170 89
all 10171
imp 10172 89
+ 1366 142
= 17 10174
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10173 10179
imp 10180 89
imp 10181 89
imp 2213 10182
imp 10183 89
imp 10184 89
imp 262 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
= 7099 4324
imp 10194 89
all 10195
imp 10196 89
+ 4329 282
= 17 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10197 10203
imp 10204 89
imp 10205 89
imp 4321 10206
imp 10207 89
imp 10208 89
imp 262 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 4387 7453
imp 10218 5632
imp 10219 89
= 1 10125
imp 10220 10221
imp 10217 10222
imp 6251 4210
all 10224
all 10225
= 649 6257
imp 10227 89
all 10228
imp 10229 89
+ 6262 142
= 17 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10230 10236
imp 10237 89
imp 10238 89
imp 10226 10239
imp 10240 89
imp 10241 89
imp 262 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 5786 1480
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 1297 5707
imp 5700 10256
imp 10257 89
imp 10255 10258
imp 10259 89
imp 10260 89
imp 1479 10261
imp 10262 89
imp 10263 89
imp 5772 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 5649 10269
imp 10270 5808
imp 10271 89
* 599 606
= 1 10273
imp 10272 10274
imp 10250 10275
all 10276
spec 10277 5 3244
spec 10223 1 10278
mp 10193 10279 3244
mp 10097 10280 3244
refl 5327
law 10282
subst 10169 1 10107 10281 10283
subst 10106 10108 10102 10168 10284
imp 4115 3356
imp 3920 3356
imp 7817 3923
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 5521
imp 10293 89
imp 10294 89
imp 10287 10295
imp 10296 89
imp 10297 89
imp 10286 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 2184 10303
imp 4370 2185
imp 10305 89
imp 10304 10306
imp 10307 89
* 17 777
= 10309 0
imp 10310 1413
* 127 810
= 64 10312
imp 10313 89
imp 6349 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10310 89
imp 10320 4162
imp 4156 10321
imp 10322 89
imp 10319 10323
imp 10324 89
imp 10325 89
imp 10311 10326
imp 10327 89
imp 10328 89
imp 6333 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 2184 10334
imp 10335 6375
imp 10336 89
= 10312 0
imp 10338 1536
* 142 1312
= 64 10340
imp 10341 89
imp 6420 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10338 89
imp 10348 4239
imp 4233 10349
imp 10350 89
imp 10347 10351
imp 10352 89
imp 10353 89
imp 10339 10354
imp 10355 89
imp 10356 89
imp 6404 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 4387 10362
imp 10363 6446
imp 10364 89
imp 4387 7437
imp 10366 4425
imp 10367 89
imp 5634 6471
imp 10368 10369
imp 10365 10370
imp 5654 2185
= 10340 0
imp 10373 2185
imp 6251 5674
all 10375
all 10376
imp 10377 6271
imp 10378 89
imp 10379 89
imp 262 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
* 282 1538
= 64 10389
imp 10390 89
imp 10388 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10373 89
imp 10397 5707
imp 5700 10398
imp 10399 89
imp 10396 10400
imp 10401 89
imp 10402 89
imp 10374 10403
imp 10404 89
imp 10405 89
imp 10372 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 5649 10411
imp 5723 1536
imp 10413 89
imp 10412 10414
imp 10415 89
imp 5744 1615
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 1580 5707
imp 5700 10422
imp 10423 89
imp 10421 10424
imp 10425 89
imp 10426 89
imp 2250 10427
imp 10428 89
imp 10429 89
imp 5728 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 5649 10435
imp 10436 5769
imp 10437 89
= 142 8
imp 5810 10439
imp 10438 10440
imp 10416 10441
all 10442
= 10389 0
imp 10444 1413
* 599 2194
= 64 10446
imp 10447 89
imp 5866 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10444 89
imp 10454 5885
imp 5878 10455
imp 10456 89
imp 10453 10457
imp 10458 89
imp 10459 89
imp 10445 10460
imp 10461 89
imp 10462 89
imp 5832 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 5826 10468
imp 10469 5903
imp 10470 89
imp 5922 2392
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 2186 5885
imp 5878 10477
imp 10478 89
imp 10476 10479
imp 10480 89
imp 10481 89
imp 2390 10482
imp 10483 89
imp 10484 89
imp 5906 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 5826 10490
imp 10491 5947
imp 10492 89
imp 5964 5187
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 5193 5885
imp 5878 10499
imp 10500 89
imp 10498 10501
imp 10502 89
imp 10503 89
imp 5185 10504
imp 10505 89
imp 10506 89
imp 5950 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 5826 10512
imp 10513 5986
imp 10514 89
imp 10515 2443
imp 10493 10516
imp 10471 10517
all 10518
all 10519
* 599 142
= 10521 0
imp 10522 1413
* 606 282
= 64 10524
imp 10525 89
imp 6044 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10522 89
imp 10532 6059
imp 6053 10533
imp 10534 89
imp 10531 10535
imp 10536 89
imp 10537 89
imp 10523 10538
imp 10539 89
imp 10540 89
imp 6013 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 6007 10546
imp 10547 6077
imp 10548 89
imp 6094 3359
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 3365 6059
imp 6053 10555
imp 10556 89
imp 10554 10557
imp 10558 89
imp 10559 89
imp 3357 10560
imp 10561 89
imp 10562 89
imp 6080 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 6007 10568
imp 10569 6116
imp 10570 89
imp 10571 6158
imp 10549 10572
all 10573
all 10574
all 10575
imp 207 10576
imp 1297 10577
= 59 4117
imp 10579 89
all 10580
imp 10581 89
= 1 2194
imp 1025 10583
imp 10582 10584
all 10585
imp 10586 89
imp 6053 10587
imp 10588 89
+ 4117 1
= 10590 51
imp 10591 89
all 10592
imp 10593 89
imp 10594 1413
v n18
* 5 10596
s 10597
+ 10598 1
= 10599 288
imp 10600 89
all 10601
imp 10602 89
+ 293 10597
= 142 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 10603 10609
imp 10610 89
imp 281 10611
imp 1355 10612
all 10613
all 10614
imp 10615 1375
imp 10616 89
imp 10617 89
imp 262 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 2370
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
= 247 4117
imp 10632 89
all 10633
imp 10634 89
* 4117 1
= 10636 5
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 2338 10641
imp 10635 10642
imp 10643 89
imp 10631 10644
imp 10645 89
imp 10646 89
imp 2368 10647
imp 10648 89
imp 10649 89
imp 10595 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10589 10655
imp 10589 89
imp 10657 1296
imp 10658 89
imp 10656 10659
imp 10660 89
imp 10594 1296
imp 1243 10612
all 10663
all 10664
imp 10665 1430
imp 10666 89
imp 10667 89
imp 262 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 2392
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 2186 10641
imp 10635 10682
imp 10683 89
imp 10681 10684
imp 10685 89
imp 10686 89
imp 2390 10687
imp 10688 89
imp 10689 89
imp 10662 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10589 10695
imp 10657 928
imp 10697 89
imp 10696 10698
imp 10699 89
imp 10594 928
imp 935 10612
all 10702
all 10703
imp 10704 970
imp 10705 89
imp 10706 89
imp 262 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 1615
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 1580 10641
imp 10635 10721
imp 10722 89
imp 10720 10723
imp 10724 89
imp 10725 89
imp 1599 10726
imp 10727 89
imp 10728 89
imp 10701 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10589 10734
imp 10657 206
imp 10736 89
imp 10735 10737
imp 10738 89
imp 10739 2443
imp 10700 10740
imp 10661 10741
all 10742
all 10743
all 10744
imp 207 10745
imp 2367 10746
all 10747
spec 2492 599 3244
spec 10748 5 10749
spec 10578 606 10750
imp 4349 332
imp 770 4210
all 10753
all 10754
imp 10755 864
imp 10756 89
imp 10757 89
imp 262 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 332
all 10767
= 319 777
imp 10769 89
all 10770
imp 10771 89
spec 2549 606 3244
= 0 606
imp 10774 89
= 2 777
imp 10776 89
all 10777
imp 10778 89
spec 3718 606 3719
spec 112 606 3244
mp 10779 10780 10781
subst 206 0 606 3244 3726
mp 3406 3244 10783
intro 10784
mp 10775 10782 10785
mp 10772 10773 10786
spec 10768 142 10787
spec 10752 5 10788
mp 10193 10789 3244
mp 328 9723 10790
mp 5077 10791 9728
intro 10792
mp 2367 10751 10793
mp 3415 10794 3244
spec 10520 17 10795
spec 10443 1 10796
spec 10371 282 10797
imp 928 1536
imp 6420 3495
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 2367 4239
imp 4233 10805
imp 10806 89
imp 10804 10807
imp 10808 89
imp 10809 89
imp 10799 10810
imp 10811 89
imp 10812 89
imp 6404 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 4387 10818
imp 10819 6446
imp 10820 89
subst 10821 127 845 3244 3244
mp 10337 10798 10822
mp 10097 10823 3244
mp 10308 10824 3244
subst 10104 5327 10102 10285 10825
mp 10103 3244 10826
intro 10827
gen 10828
mp 10099 10101 10829
intro 10830
dne 10831
intro 10832
mp 10016 3244 3244
intro 10834
intro 10835
mp 10018 3244 10836
intro 10837
dne 10838
mp 10016 10833 10839
intro 10840
mp 3114 3244 3244
intro 10842
intro 10843
mp 10018 3244 10844
intro 10845
dne 10846
mp 3114 10841 10847
intro 10848
mp 10019 10849 3244
mp 10094 3244 10850
intro 10851
gen 10852
mp 10021 10093 10853
intro 10854
dne 10855
mp 9873 3244 10856
intro 10857
* 183 0
* 386 0
= 10860 391
imp 930 1536
imp 4591 983
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 993 1625
imp 1579 10868
imp 10869 89
imp 10867 10870
imp 10871 89
imp 10872 89
imp 10862 10873
imp 10874 89
imp 10875 89
imp 4577 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 2601 10881
imp 2622 1413
imp 10883 89
imp 10882 10884
imp 10885 89
imp 2426 983
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 993 2274
imp 2173 10892
imp 10893 89
imp 10891 10894
imp 10895 89
imp 10896 89
imp 931 10897
imp 10898 89
imp 10899 89
imp 2412 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 2466 10905
imp 10906 2480
imp 10907 89
imp 10908 206
spec 1040 142 3244
spec 10909 127 10910
imp 928 2185
imp 6282 3495
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 2367 2274
imp 2173 10918
imp 10919 89
imp 10917 10920
imp 10921 89
imp 10922 89
imp 10912 10923
imp 10924 89
imp 10925 89
imp 6246 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 2466 10931
imp 10932 6301
imp 10933 89
subst 10934 282 0 3244 3244
mp 10886 10911 10935
refl 127
law 10937
subst 2924 127 0 10936 10938
refl 10859
law 10940
subst 10861 0 127 10939 10941
= 1 10860
= 10860 1
+ 51 17
* 10945 0
mul0 10945
law 10947
* 1 0
= 10860 10949
= 386 1
+ 17 51
+ 1 127
= 128 10953
spec 15 17 3244
spec 10954 51 10955
+ 127 51
= 1 10957
= 10957 1
+ 17 0
s 10960
+ 127 0
s 10962
= 10963 208
add0 17
law 10965
refl 10961
law 10967
subst 10964 10960 17 10966 10968
addS 17 0
law 10970
subst 10959 10961 183 10969 10971
refl 10952
law 10973
subst 10958 10952 183 10972 10974
subst 10951 10952 10945 10956 10975
subst 10950 183 10945 10976 10941
subst 10944 10946 0 10948 10977
subst 10943 10859 0 10978 10941
subst 3528 10859 267 10942 10979
imp 1613 983
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 10870
imp 10986 89
imp 10987 89
imp 931 10988
imp 10989 89
imp 10990 89
imp 1598 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 2601 10996
imp 10997 2624
imp 10998 89
spec 10909 1 10910
imp 2264 3495
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 10920
imp 11006 89
imp 11007 89
imp 3493 11008
imp 11009 89
imp 11010 89
imp 2249 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 2466 11016
imp 11017 2475
imp 11018 89
imp 9841 2566
all 11020
all 11021
imp 11022 9861
imp 11023 89
imp 11024 89
imp 262 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 10025 2566
all 11034
all 11035
imp 11036 10045
imp 11037 89
imp 11038 89
imp 262 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 206
spec 2582 17 3244
spec 11048 5 11049
imp 10025 302
all 11051
all 11052
= 7099 10031
imp 11054 89
all 11055
imp 11056 89
+ 10036 282
= 17 11058
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 11057 11063
imp 11064 89
imp 11065 89
imp 11053 11066
imp 11067 89
imp 11068 89
imp 262 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
subst 11077 282 0 3244 3244
mp 11033 11050 11078
subst 11019 5 0 11079 3244
mp 10999 11000 11080
subst 119 0 267 10980 11081
mp 9873 3244 11082
intro 11083
mp 2186 10858 11084
intro 11085
dne 11086
intro 11087
intro 11088
gen 11089
gen 11090
intro 11091
gen 11092
mp 9879 10014 11093
intro 11094
gen 11095
gen 11096
gen 11097
mp 2636 9837 11098
intro 11099
imp 935 2566
all 11101
all 11102
imp 11103 970
imp 11104 89
imp 11105 89
imp 262 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
= 5 10949
imp 11115 89
imp 11114 11116
imp 11117 89
imp 11118 89
all 11119
= 752 9847
imp 11121 89
all 11122
imp 11123 89
+ 9852 127
= 17 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11124 11130
imp 11131 89
imp 11132 89
imp 11022 11133
imp 11134 89
imp 11135 89
imp 262 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 1243 2566
all 11145
all 11146
imp 11147 1430
imp 11148 89
imp 11149 89
imp 262 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11158 11116
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11144 11163
imp 11120 89
imp 2580 11165
all 11166
spec 1131 0 3244
spec 11167 5 11168
spec 11164 1 11169
mp 2580 11170 3244
mul0 1
law 11172
subst 1980 10949 0 11173 3244
intro 11174
mp 11115 3244 3244
intro 11176
intro 11177
mp 11117 3244 11178
intro 11179
dne 11180
mp 11115 11175 11181
intro 11182
mp 11114 3244 3244
intro 11184
intro 11185
mp 11117 3244 11186
intro 11187
dne 11188
mp 11114 11183 11189
intro 11190
mp 11118 11191 3244
mp 928 3244 11192
intro 11193
gen 11194
mp 11120 11171 11195
intro 11196
dne 11197
intro 11198
gen 11199
gen 11200
mp 2583 11100 11201
intro 11202
imp 1120 332
all 11204
imp 2547 11205
all 11206
imp 1093 332
all 11208
ind 2547
imp 4499 1024
spec 1095 5 3244
spec 11211 1 11212
mp 1093 11213 3244
subst 2641 1 51 11214 3548
spec 107 51 3244
subst 332 51 1 11215 11216
intro 11217
gen 11218
mp 11209 11210 11219
imp 9841 951
all 11221
all 11222
imp 11223 11133
imp 11224 89
imp 11225 89
imp 262 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
= 5 6823
imp 11235 89
imp 3017 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11234 11241
imp 880 1178
all 11243
all 11244
imp 11245 1109
imp 11246 89
imp 11247 89
imp 262 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
* 1 282
= 5 11257
imp 11258 89
imp 1342 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11256 11264
all 11265
spec 1131 17 3244
spec 11266 5 11267
spec 11242 1 11268
mp 1120 11269 3244
mp 1122 3244 3244
intro 11271
intro 11272
mp 1124 3244 11273
intro 11274
dne 11275
subst 1026 5 1121 11276 6969
spec 339 1 3244
spec 338 127 11278
imp 3017 332
spec 11280 1 3244
mp 981 3244 3244
intro 11282
intro 11283
mp 1124 3244 11284
intro 11285
dne 11286
mp 981 11281 11287
mp 332 11279 11288
mp 447 11289 3244
subst 332 1121 5 11277 11290
mp 328 3244 11291
intro 11292
gen 11293
mp 1127 11270 11294
intro 11295
dne 11296
intro 11297
gen 11298
intro 11299
gen 11300
mp 11207 11220 11301
intro 11302
gen 11303
mp 2550 11203 11304
intro 11305
imp 1678 930
imp 1296 930
imp 4499 1480
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 1297 1646
imp 1023 11314
imp 11315 89
imp 11313 11316
imp 11317 89
imp 11318 89
imp 11308 11319
imp 11320 89
imp 11321 89
imp 11307 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 2647 11327
imp 2648 930
imp 11329 89
imp 11328 11330
imp 11331 89
spec 2541 0 3244
dne 3781
intro 11334
mp 11328 3244 11335
intro 3726
mp 11329 11336 11337
intro 11338
mp 11332 11333 11339
intro 11340
mp 2543 3244 11341
intro 11342
imp 2537 89
all 11344
spec 2514 1 3244
spec 2513 5 11346
imp 3063 89
all 11348
imp 11349 89
spec 11348 1 3244
intro 3244
mp 2538 3244 11352
dne 3578
intro 11354
mp 1035 11353 11355
intro 11356
mp 2540 11351 11357
intro 11358
mp 11350 3244 11359
intro 11360
gen 11361
mp 11345 11347 11362
intro 11363
dne 11364
mp 2543 3244 11365
intro 11366
mp 2648 11343 11367
intro 11368
dne 11369
gen 11370
gen 11371
mp 2545 11306 11372
intro 11373
imp 7898 89
spec 2514 5 3244
spec 11375 1 11376
imp 2917 89
all 11378
imp 11379 89
imp 1717 89
all 11381
imp 11382 89
spec 11381 5 3244
spec 2899 1 3244
mp 1506 11385 3244
intro 11386
mp 2901 11384 11387
intro 11388
mp 11383 3244 11389
intro 11390
gen 11391
mp 1648 3244 11392
intro 11393
dne 11394
mp 11380 3244 11395
intro 11396
gen 11397
mp 2512 11377 11398
intro 11399
dne 11400
gen 11401
gen 11402
mp 2515 11374 11403
intro 11404
imp 466 11375
all 11406
all 11407
imp 4719 11375
imp 466 7901
all 11410
spec 11411 208 3244
spec 11409 1 11412
mp 4715 11413 4723
gen 11414
intro 11415
all 11409
imp 11407 11417
all 11418
imp 4733 2513
all 11420
ind 11407
mp 11421 11422 4760
imp 927 89
imp 1477 930
imp 928 930
imp 9882 1082
imp 11427 89
imp 11428 89
imp 262 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 3495
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11442 3503
imp 11443 89
imp 11444 89
imp 11426 11445
imp 11446 89
imp 11447 89
imp 11425 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
spec 7897 0 3244
imp 927 930
imp 206 930
= 64 5
imp 11457 89
imp 4513 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 207 998
imp 992 11464
imp 11465 89
imp 11463 11466
imp 11467 89
imp 11468 89
imp 11456 11469
imp 11470 89
imp 11471 89
imp 11455 11472
imp 11473 89
spec 11451 1 3244
mp 11455 3244 11337
mp 11456 3244 11337
imp 4488 306
imp 11478 89
imp 11479 89
imp 262 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 56 89
imp 11488 11489
imp 11490 89
spec 11461 51 3244
spec 317 17 3244
mp 11488 3244 11493
mp 56 11494 7240
intro 11495
mp 11491 11492 11496
intro 11497
mp 11463 3244 11498
intro 11352
mp 11465 11499 11500
intro 11501
mp 11468 11477 11502
intro 11503
mp 11471 11476 11504
intro 11505
mp 11474 11475 11506
intro 11507
mp 11453 11454 11508
intro 11509
mp 11375 3244 11510
intro 11511
imp 3154 89
all 11513
imp 11514 89
imp 7321 89
all 11516
imp 11517 89
imp 510 11518
spec 11519 1 3244
= 9179 17
imp 11521 89
all 11522
imp 11523 89
spec 9197 5 9199
mp 9187 11525 9237
= 1975 17
imp 11527 89
all 11528
imp 11529 89
= 9179 1871
imp 11531 89
all 11532
imp 11533 89
= 5048 8812
imp 11535 89
all 11536
imp 11537 89
= 8813 5
imp 11539 89
all 11540
imp 11541 89
imp 11542 9195
imp 11538 11543
spec 9255 341 9256
spec 11544 5 11545
= 5048 6802
imp 11547 89
all 11548
imp 11549 89
imp 123 11550
imp 328 11551
imp 1579 11552
all 11553
spec 5065 127 5066
spec 11554 1 11555
spec 5055 1 11556
imp 1477 89
imp 7359 89
imp 11559 1974
spec 646 127 3244
spec 11560 51 11561
mp 11558 11562 3244
mp 1489 11557 11563
= 1490 0
mul0 127
law 11566
subst 11565 0 1 3549 11567
= 1 1871
refl 341
law 11570
subst 11569 341 5 3244 11571
subst 1980 341 0 11568 11572
mp 928 3244 11573
intro 11574
mp 206 11575 3727
intro 11576
mp 3529 3722 11577
mp 332 11564 11578
mp 107 11579 9274
mp 11534 11546 11580
= 1871 1
imp 11582 11542
spec 125 341 3244
spec 11583 5 11584
mp 994 11585 3244
mp 11530 11581 11586
mp 11524 11526 11587
mp 466 11520 11588
imp 2442 89
all 11590
imp 11591 89
imp 7415 89
all 11593
imp 11594 89
imp 4224 3359
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 3365 4239
imp 4233 11601
imp 11602 89
imp 11600 11603
imp 11604 89
imp 11605 89
imp 3383 11606
imp 11607 89
imp 11608 89
imp 4193 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
= 386 0
imp 4115 11618
imp 2185 11618
= 184 6255
imp 11621 89
all 11622
imp 11623 89
imp 11624 4133
all 11625
all 11626
s 1359
* 11628 5
s 11629
= 752 11630
imp 11631 89
all 11632
imp 11633 89
* 1 11630
+ 11635 127
= 17 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11634 11641
imp 11642 89
imp 11643 89
imp 11627 11644
imp 11645 89
imp 11646 89
imp 262 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 2392
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11660 7388
imp 11661 89
imp 11662 89
imp 11620 11663
imp 11664 89
imp 11665 89
imp 11619 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
spec 11615 183 3244
= 183 0
imp 2191 11673
imp 1536 11673
imp 10025 2210
all 11676
all 11677
imp 11678 10045
imp 11679 89
imp 11680 89
imp 262 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 7489
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 1580 2237
imp 2173 11695
imp 11696 89
imp 11694 11697
imp 11698 89
imp 11699 89
imp 11675 11700
imp 11701 89
imp 11702 89
imp 11674 11703
imp 11704 89
spec 11669 5 3244
mp 2191 3244 3244
intro 11707
dne 11708
intro 11709
mp 11674 3244 11710
mp 1536 3244 3244
intro 11712
dne 11713
intro 11714
mp 11675 3244 11715
imp 9841 1554
all 11717
all 11718
s 10312
+ 11720 1
= 11721 9847
imp 11722 89
all 11723
imp 11724 89
+ 9852 10312
= 17 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11725 11731
imp 11732 89
imp 11733 89
imp 11719 11734
imp 11735 89
imp 11736 89
imp 262 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
* 10015 5
= 11746 142
imp 11747 89
imp 11745 11748
imp 11749 89
spec 11692 10015 3244
* 127 1312
s 11752
+ 11753 1
= 11754 10031
imp 11755 89
all 11756
imp 11757 89
+ 10036 11752
= 17 11759
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 11758 11764
imp 11765 89
imp 11766 89
imp 11678 11767
imp 11768 89
imp 11769 89
imp 262 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 2264 11778
imp 770 4133
all 11780
all 11781
imp 11782 864
imp 11783 89
imp 11784 89
imp 262 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 880 4133
all 11794
all 11795
* 127 1538
s 11797
+ 11798 1
= 11799 889
imp 11800 89
all 11801
imp 11802 89
+ 894 11797
= 17 11804
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 11803 11809
imp 11810 89
imp 11811 89
imp 11796 11812
imp 11813 89
imp 11814 89
imp 262 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11793 11823
all 11824
spec 917 599 3244
spec 11825 17 11826
spec 11779 1 11827
mp 1613 11828 3244
mp 11745 3244 11829
* 845 17
= 11831 1
* 599 64
* 606 8678
= 11834 1
* 599 127
= 11834 2232
refl 11833
law 11838
subst 11837 64 127 3244 11839
subst 11835 11836 142 3244 11840
* 1 1051
= 1 11834
* 1 6802
* 606 17
* 5 11845
= 11846 59
= 2232 10057
spec 66 599 3244
spec 11848 5 11849
refl 11844
law 11851
subst 11847 6802 1051 11850 11852
* 845 1
* 5 2232
= 11854 11855
spec 85 599 6835
spec 11856 5 11857
* 1581 5
* 606 5
* 11860 17
= 11861 1442
spec 11848 1 11849
refl 11859
law 11864
subst 11862 1581 10015 11863 11865
= 1 11861
* 11860 1
* 606 59
= 11868 11869
* 777 5
* 11871 1
* 777 59
= 11872 11873
all 11874
spec 86 599 3244
spec 11875 1 11876
spec 11870 5 11877
subst 11867 11859 11833 11878 11865
subst 11835 11859 11746 11866 11879
subst 11835 11746 11844 11858 11880
subst 11835 11844 11842 11853 11881
subst 11843 11833 11842 11882 11839
subst 11832 11844 11842 11853 11858
subst 11832 11842 11833 11883 11884
subst 11832 11833 142 11841 11885
mp 11747 11830 11886
intro 11887
mp 11750 11751 11888
intro 11889
mp 11694 3244 11890
mp 2173 3244 3244
= 2232 0
subst 2924 127 0 3244 10938
mul0 599
law 11895
subst 11893 0 127 11894 11896
* 606 142
= 1 11898
refl 11836
law 11900
subst 11899 11836 142 3244 11901
subst 5086 11836 0 11897 11902
mp 1536 3244 11903
intro 11904
mp 1450 11892 11905
intro 11906
intro 11907
mp 11696 11891 11908
intro 11909
mp 11699 11716 11910
intro 11911
mp 11702 11711 11912
intro 11913
mp 11705 11706 11914
intro 11915
mp 11671 11672 11916
intro 11917
intro 11918
mp 1343 3244 3244
intro 11920
intro 11921
mp 2602 3244 11922
intro 11923
dne 11924
mp 1343 11919 11925
intro 11926
mp 1613 3244 3244
intro 11928
intro 11929
mp 2602 3244 11930
intro 11931
dne 11932
mp 1613 11927 11933
intro 11934
mp 2603 11935 3244
mp 11617 3244 11936
intro 11937
gen 11938
mp 2605 3244 11939
intro 11940
dne 11941
intro 11942
mp 2608 3244 3244
intro 11944
intro 11945
mp 2610 3244 11946
intro 11947
dne 11948
mp 2608 11943 11949
intro 11950
mp 2606 3244 3244
intro 11952
intro 11953
mp 2610 3244 11954
intro 11955
dne 11956
mp 2606 11951 11957
intro 11958
mp 2611 3244 3244
intro 11960
intro 11961
mp 2613 3244 11962
intro 11963
dne 11964
mp 2611 11959 11965
intro 11966
mp 1479 3244 3244
intro 11968
intro 11969
mp 2613 3244 11970
intro 11971
dne 11972
mp 1479 11967 11973
intro 11974
mp 2614 3244 3244
intro 11976
intro 11977
mp 2616 3244 11978
intro 11979
dne 11980
mp 2614 11975 11981
intro 11982
mp 1598 3244 3244
intro 11984
intro 11985
mp 2616 3244 11986
intro 11987
dne 11988
mp 1598 11983 11989
intro 11990
mp 2617 11991 3244
mp 11595 3244 11992
intro 11993
gen 11994
mp 2619 3244 11995
intro 11996
dne 11997
mp 11592 3244 11998
intro 11999
gen 12000
mp 7900 11589 12001
intro 12002
dne 12003
mp 11515 3244 12004
intro 12005
gen 12006
mp 996 3244 12007
intro 12008
dne 12009
mp 11375 3244 12010
intro 12011
mp 998 11512 12012
intro 12013
dne 12014
mp 11375 3244 12015
intro 12016
mp 206 3244 3244
intro 12018
dne 12019
intro 12020
intro 12021
mp 11465 11499 12022
intro 12023
mp 11468 11477 12024
intro 12025
mp 11471 11476 12026
intro 12027
mp 11474 11475 12028
intro 12029
mp 11453 11454 12030
intro 12031
mp 11375 3244 12032
intro 12033
mp 207 12017 12034
intro 12035
dne 12036
mp 11375 3244 12037
intro 12038
imp 722 2640
imp 1489 12040
spec 8368 17 8369
spec 12041 51 12042
mp 992 12043 3244
mp 927 12044 3244
mp 8364 8365 12045
intro 12046
dne 12047
intro 12048
intro 12049
mp 11465 11499 12050
intro 12051
mp 11468 11477 12052
intro 12053
mp 11471 11476 12054
intro 12055
mp 11474 11475 12056
intro 12057
mp 11453 11454 12058
intro 12059
mp 11375 3244 12060
intro 12061
mp 11424 12039 12062
intro 12063
dne 12064
intro 12065
imp 1933 11518
spec 12067 1 3244
mp 510 12068 6998
intro 12069
gen 12070
mp 11411 12066 12071
intro 12072
gen 12073
intro 12074
gen 12075
mp 11419 11423 12076
mp 11408 11416 12077
gen 12078
mp 2515 11405 12079
intro 12080
= 2499 9070
imp 12082 89
all 12083
imp 12084 89
* 650 127
= 1203 12086
imp 12087 89
all 12088
imp 12089 89
+ 12086 1
= 12091 5
imp 12092 89
all 12093
imp 12094 89
= 1203 5
imp 12096 89
all 12097
imp 12098 89
imp 12095 12099
imp 12090 12100
s 10521
+ 12102 1
= 12103 17
imp 12104 89
all 12105
imp 12106 89
= 12103 5
imp 12108 89
all 12109
imp 12110 89
imp 123 12111
imp 12107 12112
all 12113
s 163
spec 140 12115 3244
spec 12114 4520 12116
spec 12101 70 12117
+ 161 51
+ 12119 1
= 12120 9070
imp 12121 89
all 12122
imp 12123 89
= 2499 12119
imp 12125 89
all 12126
imp 12127 89
+ 1201 51
= 1203 12129
imp 12130 89
all 12131
imp 12132 89
+ 12129 1
= 12134 5
imp 12135 89
all 12136
imp 12137 89
imp 12138 12099
imp 12133 12139
+ 163 51
spec 12114 12141 12116
spec 12140 4520 12142
= 12115 12141
= 2498 1
imp 12145 12099
spec 125 12115 3244
spec 12146 12141 12147
+ 51 6817
= 1 12119
= 12119 1
+ 6817 51
+ 2088 1
+ 1 2088
= 12153 12154
spec 15 6817 3244
spec 12155 51 12156
= 12119 8330
spec 6824 5 6825
refl 12141
law 12160
subst 12158 163 6817 12159 12161
subst 12151 12152 12149 12157 12162
subst 12150 12141 12149 12163 12161
s 6817
+ 2088 51
= 1 12166
= 12166 1
+ 6817 0
s 12169
+ 2088 0
s 12171
= 12172 208
add0 6817
law 12174
refl 12170
law 12176
subst 12173 12169 6817 12175 12177
addS 6817 0
law 12179
subst 12168 12170 12165 12178 12180
refl 12152
law 12182
subst 12167 12152 12165 12181 12183
= 2498 208
refl 12115
law 12186
subst 12185 163 6817 12159 12187
subst 12145 12165 12152 12184 12188
subst 12145 12152 12149 12157 12189
subst 12145 12149 12141 12164 12190
mp 12144 12148 12191
mp 12128 12143 12192
+ 161 17
+ 12194 1
= 12195 9070
imp 12196 89
all 12197
imp 12198 89
= 12120 12194
imp 12200 89
all 12201
imp 12202 89
+ 1201 127
= 12134 12204
imp 12205 89
all 12206
imp 12207 89
+ 12204 1
= 12209 5
imp 12210 89
all 12211
imp 12212 89
imp 12213 12138
imp 12208 12214
+ 10521 51
+ 12216 1
= 12217 17
imp 12218 89
all 12219
imp 12220 89
= 12217 5
imp 12222 89
all 12223
imp 12224 89
imp 123 12225
imp 12221 12226
all 12227
+ 163 5
spec 140 12141 3244
spec 12228 12229 12230
spec 12215 4520 12231
= 162 161
imp 12233 89
all 12234
imp 12235 89
+ 1201 1
= 12237 1201
imp 12238 89
all 12239
imp 12240 89
+ 1201 5
= 12134 12242
imp 12243 89
all 12244
imp 12245 89
imp 332 12246
imp 12241 12247
+ 10521 1
= 12249 10521
imp 12250 89
all 12251
imp 12252 89
+ 10521 17
+ 12254 1
+ 10521 5
= 12255 12256
imp 12257 89
all 12258
imp 12259 89
imp 123 12260
imp 12253 12261
all 12262
+ 10524 1
= 12264 127
imp 12265 89
all 12266
imp 12267 89
+ 10524 17
+ 12269 1
= 12270 150
imp 12271 89
all 12272
imp 12273 89
imp 123 12274
imp 12268 12275
all 12276
all 12277
spec 159 163 3244
spec 12278 163 12279
spec 12263 51 12280
spec 12248 5 12281
spec 107 163 3244
mp 12236 12282 12283
mp 328 12284 3244
mp 12203 12232 12285
= 12229 4520
= 12194 1
imp 12288 12213
spec 125 12229 3244
spec 12289 4520 12290
+ 5 6817
= 1 9070
= 9070 1
+ 51 127
* 12295 5
* 10112 17
= 12297 1
+ 248 163
+ 5046 161
= 12300 1
+ 5 163
+ 17 161
= 12303 25
refl 12302
law 12305
subst 12304 163 6817 12159 12306
+ 1 161
= 12300 12308
refl 12299
law 12310
subst 12309 248 5 5031 12311
subst 12301 12302 12292 12307 12312
* 10112 1
+ 55 1490
= 12314 12315
spec 8296 127 8297
spec 12316 5 12317
subst 12298 12299 12292 12313 12318
= 9070 1442
= 648 1
spec 6762 51 6763
= 1 10142
= 10142 1
= 10148 208
add0 127
law 12326
refl 10963
law 12328
subst 12325 10962 127 12327 12329
addS 127 0
law 12331
subst 12324 10963 386 12330 12332
refl 10957
law 12334
subst 12323 10957 386 12333 12335
subst 12321 10957 12295 12322 12336
refl 4520
law 12338
subst 12320 386 12295 12337 12339
subst 12294 12296 12292 12319 12340
subst 12293 4520 12292 12341 12339
+ 6817 5
spec 12155 5 12156
= 12194 42
refl 12229
law 12346
subst 12345 163 6817 12159 12347
subst 12288 12343 12292 12344 12348
subst 12288 12292 4520 12342 12349
mp 12287 12291 12350
mp 12199 12286 12351
mp 12124 12193 12352
mp 12085 12118 12353
= 7099 142
imp 12355 89
all 12356
imp 12357 89
= 12091 1871
imp 12359 89
all 12360
imp 12361 89
imp 136 12362
imp 12358 12363
= 8455 282
imp 12365 89
all 12366
imp 12367 89
= 8535 1839
imp 12369 89
all 12370
imp 12371 89
imp 123 12372
imp 12368 12373
all 12374
+ 1359 1
= 12376 127
imp 12377 89
all 12378
imp 12379 89
* 1359 17
+ 12381 1
= 12382 163
imp 12383 89
all 12384
imp 12385 89
imp 123 12386
imp 12380 12387
all 12388
all 12389
spec 172 386 3244
spec 12390 17 12391
spec 12375 5 12392
spec 12364 1 12393
mp 2497 12394 3244
mp 123 12395 3244
mp 9075 12354 12396
intro 12397
intro 12398
intro 12399
gen 12400
gen 12401
gen 12402
gen 12403
mp 2510 12081 12404
intro 12405
= 1 18
= 13 0
mp 2474 3244 3244
intro 12409
intro 12410
mp 2476 3244 12411
intro 12412
dne 12413
mp 2468 12414 3244
subst 1026 5 0 12415 6969
= 2 0
mp 2479 3244 3244
intro 12418
intro 12419
mp 2481 3244 12420
intro 12421
dne 12422
mp 2468 12423 3244
subst 2641 1 0 12424 3548
subst 12417 0 1 12425 9683
subst 12408 0 5 12416 12426
refl 8
law 12428
subst 12407 8 0 12427 12429
mp 2469 3244 3244
intro 12431
intro 12432
mp 2471 3244 12433
intro 12434
dne 12435
mp 2468 12436 3244
subst 10104 0 8 12430 12437
mp 2443 3244 12438
intro 12439
= 2330 0
imp 12441 1536
* 606 599
= 64 12443
imp 12444 89
imp 4349 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12441 89
imp 12451 4162
imp 4156 12452
imp 12453 89
imp 12450 12454
imp 12455 89
imp 12456 89
imp 12442 12457
imp 12458 89
imp 12459 89
imp 4313 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 6349 3359
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 4357
imp 12471 89
imp 12472 89
imp 3872 12473
imp 12474 89
imp 12475 89
imp 6333 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
= 127 25
imp 7415 12482
imp 12481 12483
imp 12465 12484
imp 4192 2185
= 12443 0
imp 12487 2185
imp 10226 6271
imp 12489 89
imp 12490 89
imp 262 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
= 64 6534
imp 12500 89
imp 12499 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12487 89
imp 12507 4239
imp 4233 12508
imp 12509 89
imp 12506 12510
imp 12511 89
imp 12512 89
imp 12488 12513
imp 12514 89
imp 12515 89
imp 12486 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 11614 10439
imp 4421 12522
imp 12521 12523
all 12524
= 6534 0
imp 12526 1413
= 64 6304
imp 12528 89
imp 5688 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12526 89
imp 12535 5707
imp 5700 12536
imp 12537 89
imp 12534 12538
imp 12539 89
imp 12540 89
imp 12527 12541
imp 12542 89
imp 12543 89
imp 5655 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 5744 3923
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12554 7698
imp 12555 89
imp 12556 89
imp 3921 12557
imp 12558 89
imp 12559 89
imp 5728 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 5786 3409
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 3415 5707
imp 5700 12571
imp 12572 89
imp 12570 12573
imp 12574 89
imp 12575 89
imp 3433 12576
imp 12577 89
imp 12578 89
imp 5772 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 2443
imp 12565 12585
imp 12549 12586
all 12587
all 12588
* 810 142
= 12590 0
imp 12591 1413
* 1312 282
= 64 12593
imp 12594 89
imp 5866 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12591 89
imp 12601 5885
imp 5878 12602
imp 12603 89
imp 12600 12604
imp 12605 89
imp 12606 89
imp 12592 12607
imp 12608 89
imp 12609 89
imp 5832 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 5922 4957
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 4963 5885
imp 5878 12621
imp 12622 89
imp 12620 12623
imp 12624 89
imp 12625 89
imp 4955 12626
imp 12627 89
imp 12628 89
imp 5906 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 5983 2443
imp 12634 12635
imp 12615 12636
all 12637
all 12638
all 12639
imp 207 12640
imp 2186 12641
imp 2184 12642
imp 6152 2443
imp 6113 12644
imp 6073 12645
all 12646
all 12647
all 12648
imp 207 12649
imp 2367 12650
imp 4387 12651
all 12652
spec 2454 282 3244
spec 12653 142 12654
spec 12643 127 12655
mp 2466 12656 3244
mp 1580 12657 3244
mp 1450 12658 3244
spec 12589 17 12659
spec 12525 5 12660
spec 12485 1 12661
mp 2467 3244 3244
intro 12663
intro 12664
mp 2471 3244 12665
intro 12666
dne 12667
mp 2466 12668 3244
mp 2389 12662 12669
mp 2473 3244 3244
intro 12671
intro 12672
mp 2476 3244 12673
intro 12674
dne 12675
mp 2466 12676 3244
mp 2411 12670 12677
mp 2478 3244 3244
intro 12679
intro 12680
mp 2481 3244 12681
intro 12682
dne 12683
mp 2466 12684 3244
mp 2442 12678 12685
mp 2443 3244 12686
intro 12687
mp 2468 12440 12688
intro 12689
dne 12690
intro 12691
intro 12692
intro 12693
gen 12694
gen 12695
gen 12696
intro 12697
intro 12698
gen 12699
gen 12700
gen 12701
mp 2493 12406 12702
intro 12703
= 127 18
= 142 2286
imp 12526 928
imp 5786 12529
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 12538
imp 12713 89
imp 12714 89
imp 12707 12715
imp 12716 89
imp 12717 89
imp 5772 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 6760
imp 4115 2287
imp 12441 2287
imp 2296 4133
all 12727
all 12728
imp 12729 2317
imp 12730 89
imp 12731 89
imp 262 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
= 2329 12443
imp 12741 89
imp 12740 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
= 4157 69
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12451 12752
imp 4156 12753
imp 12754 89
imp 12747 12755
imp 12756 89
imp 12757 89
imp 12726 12758
imp 12759 89
imp 12760 89
imp 12725 12761
imp 12762 89
= 5247 0
imp 4192 12764
imp 12487 12764
+ 1312 810
= 184 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 4210
all 12772
all 12773
+ 777 606
s 12775
* 12776 5
s 12777
= 752 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 127
= 17 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
imp 12791 89
imp 12774 12792
imp 12793 89
imp 12794 89
imp 262 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 12501
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12808 12510
imp 12809 89
imp 12810 89
imp 12766 12811
imp 12812 89
imp 12813 89
imp 12765 12814
imp 12815 89
imp 6305 928
imp 5964 6309
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
imp 6315 5885
imp 5878 12823
imp 12824 89
imp 12822 12825
imp 12826 89
imp 12827 89
imp 12817 12828
imp 12829 89
imp 12830 89
imp 5950 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
+ 282 142
= 1 12837
imp 12836 12838
all 12839
imp 12816 12840
imp 6334 928
imp 6133 6352
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 6358 6059
imp 6053 12848
imp 12849 89
imp 12847 12850
imp 12851 89
imp 12852 89
imp 12842 12853
imp 12854 89
imp 12855 89
imp 6119 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 1026
all 12862
imp 12720 12863
all 12864
imp 5964 1480
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 1297 5885
imp 5878 12871
imp 12872 89
imp 12870 12873
imp 12874 89
imp 12875 89
imp 1479 12876
imp 12877 89
imp 12878 89
imp 5950 12879
imp 12880 89
imp 10734 1026
all 12882
imp 12881 12883
all 12884
all 12885
spec 1723 606 3244
spec 12886 2330 12887
spec 12865 2286 12888
spec 12841 59 12889
imp 6349 4593
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 3365 4664
imp 4156 12896
imp 12897 89
imp 12895 12898
imp 12899 89
imp 12900 89
imp 3872 12901
imp 12902 89
imp 12903 89
imp 6333 12904
imp 12905 89
imp 6420 7627
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 7640
imp 12912 89
imp 12913 89
imp 5373 12914
imp 12915 89
imp 12916 89
imp 6404 12917
imp 12918 89
imp 5558 3359
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 11603
imp 12925 89
imp 12926 89
imp 3872 12927
imp 12928 89
imp 12929 89
imp 5542 12930
imp 12931 89
* 1 163
= 12933 6534
imp 12934 89
imp 12803 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
= 4234 163
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12507 12945
imp 4233 12946
imp 12947 89
imp 12940 12948
imp 12949 89
imp 12950 89
imp 12766 12951
imp 12952 89
imp 12953 89
imp 12765 12954
imp 12955 89
imp 12932 12956
imp 12919 12957
imp 3365 12958
imp 3415 12959
imp 5649 12960
= 1442 810
imp 12962 89
imp 10388 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
= 5702 17
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 3929 12973
imp 5700 12974
imp 12975 89
imp 12968 12976
imp 12977 89
imp 12978 89
imp 6247 12979
imp 12980 89
imp 12981 89
imp 10372 12982
imp 12983 89
imp 5654 1536
imp 4318 5674
all 12986
all 12987
imp 12988 4338
imp 12989 89
imp 12990 89
imp 262 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 3409
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 12573
imp 13005 89
imp 13006 89
imp 5373 13007
imp 13008 89
imp 13009 89
imp 12985 13010
imp 13011 89
= 12837 0
imp 5654 13013
imp 12526 13013
+ 1538 1312
= 184 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 5674
all 13021
all 13022
s 2292
* 13024 5
s 13025
= 752 13026
imp 13027 89
all 13028
imp 13029 89
* 1 13026
+ 13031 127
= 17 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13030 13037
imp 13038 89
imp 13039 89
imp 13023 13040
imp 13041 89
imp 13042 89
imp 262 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
= 2329 6304
imp 13052 89
imp 13051 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
= 5702 69
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 12535 13063
imp 5700 13064
imp 13065 89
imp 13058 13066
imp 13067 89
imp 13068 89
imp 13015 13069
imp 13070 89
imp 13071 89
imp 13014 13072
imp 13073 89
imp 13012 13074
imp 12984 13075
imp 3415 13076
imp 3929 13077
imp 5826 13078
all 13079
imp 5831 3356
imp 4954 3356
imp 7594 5852
all 13083
all 13084
imp 13085 7614
imp 13086 89
imp 13087 89
imp 262 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
= 1442 1312
imp 13097 89
imp 13096 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
= 5880 17
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 4963 13108
imp 5878 13109
imp 13110 89
imp 13103 13111
imp 13112 89
imp 13113 89
imp 13082 13114
imp 13115 89
imp 13116 89
imp 13081 13117
imp 13118 89
imp 5922 3923
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 3929 5885
imp 5878 13125
imp 13126 89
imp 13124 13127
imp 13128 89
imp 13129 89
imp 3921 13130
imp 13131 89
imp 13132 89
imp 5906 13133
imp 13134 89
+ 599 17
= 13136 0
imp 5831 13137
imp 6305 13137
+ 2194 777
= 184 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 5852
all 13145
all 13146
+ 1312 599
s 13148
* 13149 5
s 13150
= 752 13151
imp 13152 89
all 13153
imp 13154 89
* 1 13151
+ 13156 127
= 17 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13155 13162
imp 13163 89
imp 13164 89
imp 13147 13165
imp 13166 89
imp 13167 89
imp 262 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
= 2329 6307
imp 13177 89
imp 13176 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
= 5880 69
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 6315 13188
imp 5878 13189
imp 13190 89
imp 13183 13191
imp 13192 89
imp 13193 89
imp 13139 13194
imp 13195 89
imp 13196 89
imp 13138 13197
imp 13198 89
imp 13135 13199
imp 13119 13200
imp 3929 13201
imp 4963 13202
imp 6007 13203
all 13204
all 13205
imp 5155 1413
= 1442 1538
imp 13208 89
imp 6044 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
= 6054 17
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 5164 13219
imp 6053 13220
imp 13221 89
imp 13214 13222
imp 13223 89
imp 13224 89
imp 13207 13225
imp 13226 89
imp 13227 89
imp 6013 13228
imp 13229 89
imp 6094 4957
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 4963 6059
imp 6053 13236
imp 13237 89
imp 13235 13238
imp 13239 89
imp 13240 89
imp 4955 13241
imp 13242 89
imp 13243 89
imp 6080 13244
imp 13245 89
imp 6012 2287
imp 6334 2287
imp 2296 6030
all 13249
all 13250
imp 13251 2317
imp 13252 89
imp 13253 89
imp 262 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
= 2329 6350
imp 13263 89
imp 13262 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
= 6054 69
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 6358 13274
imp 6053 13275
imp 13276 89
imp 13269 13277
imp 13278 89
imp 13279 89
imp 13248 13280
imp 13281 89
imp 13282 89
imp 13247 13283
imp 13284 89
imp 13246 13285
imp 13230 13286
imp 4963 13287
imp 5164 13288
imp 10589 13289
all 13290
all 13291
all 13292
= 59 4194
imp 13294 89
all 13295
imp 13296 89
= 1 4117
imp 1025 13298
imp 13297 13299
all 13300
imp 13301 89
imp 10635 13302
imp 13303 89
imp 5184 1413
= 1442 2194
imp 13306 89
imp 10626 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
= 10636 17
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 5193 13317
imp 10635 13318
imp 13319 89
imp 13312 13320
imp 13321 89
imp 13322 89
imp 13305 13323
imp 13324 89
imp 13325 89
imp 10595 13326
imp 13327 89
imp 10676 1615
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 10723
imp 13334 89
imp 13335 89
imp 2250 13336
imp 13337 89
imp 13338 89
imp 10662 13339
imp 13340 89
imp 10594 2287
* 1538 142
= 13343 0
imp 13344 2287
imp 2296 10612
all 13346
all 13347
imp 13348 2317
imp 13349 89
imp 13350 89
imp 262 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
* 2194 282
= 2329 13360
imp 13361 89
imp 13359 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 13344 89
= 10636 69
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13368 13373
imp 10635 13374
imp 13375 89
imp 13367 13376
imp 13377 89
imp 13378 89
imp 13345 13379
imp 13380 89
imp 13381 89
imp 13342 13382
imp 13383 89
imp 13341 13384
imp 13328 13385
imp 1580 13386
imp 5193 13387
imp 13304 13388
all 13389
all 13390
all 13391
all 13392
= 247 4194
imp 13394 89
all 13395
imp 13396 89
= 59 5658
imp 13398 89
all 13399
imp 13400 89
= 1 4194
imp 1025 13402
imp 13401 13403
all 13404
imp 13405 89
imp 13397 13406
imp 13407 89
+ 4194 1
= 13409 51
imp 13410 89
all 13411
imp 13412 89
imp 13413 1413
v n19
* 5 13415
s 13416
+ 13417 1
= 13418 288
imp 13419 89
all 13420
imp 13421 89
+ 293 13416
= 142 13423
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 13422 13428
imp 13429 89
imp 281 13430
imp 1355 13431
all 13432
all 13433
imp 13434 1375
imp 13435 89
imp 13436 89
imp 262 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13445 2226
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
* 4194 1
= 13451 17
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 2186 13456
imp 13397 13457
imp 13458 89
imp 13450 13459
imp 13460 89
imp 13461 89
imp 2193 13462
imp 13463 89
imp 13464 89
imp 13414 13465
imp 13466 89
imp 13413 1296
imp 1243 13431
all 13469
all 13470
imp 13471 1430
imp 13472 89
imp 13473 89
imp 262 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 1615
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
= 13451 5
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 1580 13492
imp 13397 13493
imp 13494 89
imp 13487 13495
imp 13496 89
imp 13497 89
imp 2250 13498
imp 13499 89
imp 13500 89
imp 13468 13501
imp 13502 89
imp 13413 2287
imp 2296 13431
all 13505
all 13506
imp 13507 2317
imp 13508 89
imp 13509 89
imp 262 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 2332
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
= 13451 69
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 2338 13528
imp 13397 13529
imp 13530 89
imp 13523 13531
imp 13532 89
imp 13533 89
imp 2291 13534
imp 13535 89
imp 13536 89
imp 13504 13537
imp 13538 89
imp 13503 13539
imp 13467 13540
imp 1580 13541
imp 2186 13542
imp 13408 13543
all 13544
all 13545
all 13546
all 13547
all 13548
spec 2365 606 3244
spec 13549 599 13550
spec 13393 282 13551
spec 13293 127 13552
spec 13206 17 13553
spec 13080 5 13554
spec 12961 1 13555
mp 4387 13556 3244
mp 3365 13557 3244
mp 2186 13558 3244
mp 12906 13559 3244
mp 7396 13560 3244
mp 12763 12890 13561
spec 12724 142 13562
mp 12521 13563 3244
mp 12706 3244 13564
intro 13565
gen 13566
mp 7398 3244 13567
intro 13568
dne 13569
mp 12705 3244 13570
intro 13571
gen 13572
mp 2410 3244 13573
intro 13574
dne 13575
intro 13576
intro 13577
intro 13578
gen 13579
gen 13580
gen 13581
intro 13582
intro 13583
intro 13584
gen 13585
gen 13586
gen 13587
mp 2455 12704 13588
intro 13589
imp 4115 12764
imp 12441 12764
imp 12771 4133
all 13593
all 13594
imp 13595 12792
imp 13596 89
imp 13597 89
imp 262 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
= 6820 12443
imp 13607 89
imp 13606 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
= 4157 436
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 12451 13618
imp 4156 13619
imp 13620 89
imp 13613 13621
imp 13622 89
imp 13623 89
imp 13592 13624
imp 13625 89
imp 13626 89
imp 13591 13627
imp 13628 89
imp 6349 2226
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 2186 4664
imp 4156 13635
imp 13636 89
imp 13634 13637
imp 13638 89
imp 13639 89
imp 2193 13640
imp 13641 89
imp 13642 89
imp 6333 13643
imp 13644 89
imp 4192 13013
imp 12487 13013
imp 13020 4210
all 13648
all 13649
imp 13650 13040
imp 13651 89
imp 13652 89
imp 262 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
* 1 1965
= 13662 6534
imp 13663 89
imp 13661 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
= 4234 1965
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 12507 13674
imp 4233 13675
imp 13676 89
imp 13669 13677
imp 13678 89
imp 13679 89
imp 13647 13680
imp 13681 89
imp 13682 89
imp 13646 13683
imp 13684 89
= 5650 5
imp 13686 89
all 13687
imp 13688 89
imp 13689 2640
imp 5700 13690
spec 8368 777 8369
spec 13691 51 13692
mp 4233 13693 6191
mp 4192 13694 3244
mp 8364 8365 13695
intro 13696
dne 13697
intro 13698
mp 13646 3244 13699
= 0 12443
= 319 6534
imp 13702 89
all 13703
imp 13704 89
spec 3530 12443 3531
= 319 606
imp 13707 89
all 13708
imp 13709 89
* 810 5
= 319 13711
imp 13712 89
all 13713
imp 13714 89
imp 332 13715
imp 6174 13716
spec 339 606 3244
spec 13717 599 13718
mp 10772 13719 10786
= 0 599
imp 13721 89
= 2 606
imp 13723 89
all 13724
imp 13725 89
spec 3718 599 3719
spec 112 599 3244
mp 13726 13727 13728
subst 206 0 599 3244 3726
mp 3356 3244 13730
intro 13731
mp 13722 13729 13732
mp 13710 13720 13733
mp 13705 13706 13734
= 1 6534
refl 12443
law 13737
subst 13736 12443 0 3244 13738
mp 13701 13735 13739
intro 13740
mp 12487 13741 3244
intro 13742
dne 13743
intro 13744
mp 13647 3244 13745
s 1965
+ 13747 1
= 13748 12778
imp 13749 89
all 13750
imp 13751 89
+ 12783 1965
= 17 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13752 13758
imp 13759 89
imp 13760 89
imp 13595 13761
imp 13762 89
imp 13763 89
imp 262 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
* 59 436
= 13773 12443
imp 13774 89
imp 13772 13775
imp 13776 89
spec 13667 59 3244
= 1203 13026
imp 13779 89
all 13780
imp 13781 89
+ 13031 1201
= 17 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13782 13788
imp 13789 89
imp 13790 89
imp 13650 13791
imp 13792 89
imp 13793 89
imp 262 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 6420 13802
imp 770 5674
all 13804
all 13805
imp 13806 864
imp 13807 89
imp 13808 89
imp 262 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
+ 2194 599
= 184 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 5674
all 13823
all 13824
s 11836
+ 13826 1
+ 1312 142
s 13828
* 13829 5
s 13830
= 13827 13831
imp 13832 89
all 13833
imp 13834 89
* 1 13831
+ 13836 11836
= 17 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13835 13842
imp 13843 89
imp 13844 89
imp 13825 13845
imp 13846 89
imp 13847 89
imp 262 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
imp 13817 13856
all 13857
= 649 4324
imp 13859 89
all 13860
imp 13861 89
+ 4329 142
= 17 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13862 13868
imp 13869 89
imp 13870 89
imp 4321 13871
imp 13872 89
imp 13873 89
imp 262 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 770 5852
all 13883
all 13884
imp 13885 864
imp 13886 89
imp 13887 89
imp 262 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
+ 4117 599
= 184 13897
imp 13898 89
all 13899
imp 13900 89
imp 13901 5852
all 13902
all 13903
+ 1538 142
s 13905
* 13906 5
s 13907
= 1203 13908
imp 13909 89
all 13910
imp 13911 89
* 1 13908
+ 13913 1201
= 17 13914
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 13912 13919
imp 13920 89
imp 13921 89
imp 13904 13922
imp 13923 89
imp 13924 89
imp 262 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13896 13933
all 13934
all 13935
imp 12499 13936
imp 770 6030
all 13938
all 13939
imp 13940 864
imp 13941 89
imp 13942 89
imp 262 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 1197 6030
all 13952
all 13953
imp 13954 1221
imp 13955 89
imp 13956 89
imp 262 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13951 13965
all 13966
all 13967
imp 13817 13968
all 13969
spec 1238 777 3244
spec 13970 282 13971
spec 13937 5 13972
mp 13882 13973 3244
spec 13858 142 13974
spec 13803 1 13975
mp 6349 13976 3244
mp 13772 3244 13977
* 69 1965
= 13979 1
* 6817 1442
* 2088 6817
= 13982 1
* 606 1442
* 777 6817
= 13985 4157
refl 13984
law 13987
subst 13986 1442 599 3244 13988
* 1 6817
= 13982 13990
refl 13981
law 13992
subst 13991 6817 606 3244 13993
subst 13983 13984 12443 13989 13994
* 5 2093
* 1 13996
= 1 13982
* 5 6814
* 5 6867
* 17 14000
= 14001 1
* 64 2093
* 8678 1
* 5 70
= 14004 14005
spec 85 5 6835
spec 14006 2093 14007
* 59 2093
* 69 6867
* 1 6867
= 14010 14011
refl 14009
law 14013
subst 14012 59 64 8683 14014
= 1 14010
all 6888
spec 86 5 3244
spec 14017 1 14018
spec 84 2093 14019
subst 14016 14009 13999 14020 14014
subst 14002 14009 14003 14015 14021
subst 14002 14003 13997 14008 14022
* 5 6816
* 17 6818
= 14025 70
refl 14024
law 14027
subst 14026 6816 6814 6859 14028
* 2088 1
* 17 1490
= 14030 14031
spec 14017 127 14018
spec 14032 1442 14033
subst 13983 14024 13999 14029 14034
subst 13983 13999 13997 14023 14035
subst 13998 13981 13997 14036 13993
* 64 436
* 8678 1965
= 14039 14004
refl 14038
law 14041
subst 14040 436 2093 6826 14042
= 13979 13662
refl 13773
law 14045
subst 14044 59 64 8683 14046
subst 13980 14038 14003 14043 14047
subst 13980 14003 13997 14008 14048
subst 13980 13997 13981 14037 14049
subst 13980 13981 12443 13995 14050
mp 13774 13978 14051
intro 14052
mp 13777 13778 14053
intro 14054
mp 13669 3244 14055
= 4234 142
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
= 5702 282
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
= 5702 1839
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 5707 14071
imp 14066 14072
imp 5826 14073
imp 5885 13188
imp 13108 14075
imp 6007 14076
all 14077
spec 2168 777 3244
spec 14078 127 14079
spec 14074 17 14080
mp 5649 14081 3244
imp 3406 2185
= 6823 777
imp 14084 89
imp 12499 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 3415 14061
imp 4233 14091
imp 14092 89
imp 14090 14093
imp 14094 89
imp 14095 89
imp 14083 14096
imp 14097 89
imp 14098 89
imp 12486 14099
imp 14100 89
imp 5654 3356
imp 7594 5674
all 14103
all 14104
imp 14105 7614
imp 14106 89
imp 14107 89
imp 262 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
imp 14116 3923
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 7698
imp 14122 89
imp 14123 89
imp 10287 14124
imp 14125 89
imp 14126 89
imp 14102 14127
imp 14128 89
imp 14129 7697
imp 5964 4957
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 12623
imp 14136 89
imp 14137 89
imp 5610 14138
imp 14139 89
imp 14140 89
imp 5950 14141
imp 14142 89
imp 14143 12622
all 14144
imp 6133 1480
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
imp 1297 6059
imp 6053 14151
imp 14152 89
imp 14150 14153
imp 14154 89
imp 14155 89
imp 1479 14156
imp 14157 89
imp 14158 89
imp 6119 14159
imp 14160 89
imp 14161 14152
all 14162
all 14163
spec 1516 777 3244
spec 14164 606 14165
spec 14145 282 14166
spec 14130 127 14167
mp 14101 14168 3244
mp 4233 14169 6191
mp 3415 14170 3244
mp 14061 14082 14171
= 1121 606
imp 14173 89
imp 6420 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 3365 7637
imp 4233 14180
imp 14181 89
imp 14179 14182
imp 14183 89
imp 14184 89
imp 4314 14185
imp 14186 89
imp 14187 89
imp 6404 14188
imp 14189 89
imp 10388 3409
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 12573
imp 14196 89
imp 14197 89
imp 14083 14198
imp 14199 89
imp 14200 89
imp 10372 14201
imp 14202 89
imp 14203 12572
imp 5964 3923
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 13127
imp 14210 89
imp 14211 89
imp 4850 14212
imp 14213 89
imp 14214 89
imp 5950 14215
imp 14216 89
imp 14217 13126
all 14218
spec 14164 599 14165
spec 14219 142 14220
spec 14204 17 14221
mp 14190 14222 3244
mp 4233 14223 6191
mp 3365 14224 3244
mp 7637 14172 14225
intro 14226
intro 14227
mp 13676 14056 14228
intro 14229
mp 13679 13746 14230
intro 14231
mp 13682 13700 14232
intro 14233
intro 14234
mp 2225 3244 3244
intro 14236
intro 14237
mp 13630 3244 14238
intro 14239
dne 14240
mp 2225 14235 14241
intro 14242
mp 6349 3244 3244
intro 14244
intro 14245
mp 13630 3244 14246
intro 14247
dne 14248
mp 6349 14243 14249
intro 14250
mp 13631 14251 3244
mp 13685 3244 14252
intro 14253
gen 14254
mp 13633 3244 14255
intro 14256
dne 14257
intro 14258
mp 13636 3244 3244
intro 14260
intro 14261
mp 13638 3244 14262
intro 14263
dne 14264
mp 13636 14259 14265
intro 14266
mp 13634 3244 3244
intro 14268
intro 14269
mp 13638 3244 14270
intro 14271
dne 14272
mp 13634 14267 14273
intro 14274
mp 13639 3244 3244
intro 14276
intro 14277
mp 13641 3244 14278
intro 14279
dne 14280
mp 13639 14275 14281
intro 14282
mp 2193 3244 3244
intro 14284
intro 14285
mp 13641 3244 14286
intro 14287
dne 14288
mp 2193 14283 14289
intro 14290
mp 13642 3244 3244
intro 14292
intro 14293
mp 13644 3244 14294
intro 14295
dne 14296
mp 13642 14291 14297
intro 14298
mp 6333 3244 3244
intro 14300
intro 14301
mp 13644 3244 14302
intro 14303
dne 14304
mp 6333 14299 14305
intro 14306
mp 13645 14307 3244
intro 14308
mp 2227 3244 14238
intro 14310
dne 14311
mp 2225 14309 14312
intro 14313
mp 2224 3244 3244
intro 14315
intro 14316
mp 2227 3244 14317
intro 14318
dne 14319
mp 2224 14314 14320
intro 14321
mp 2228 14322 3244
mp 13629 3244 14323
intro 14324
gen 14325
mp 2230 3244 14326
intro 14327
dne 14328
intro 14329
mp 2239 3244 3244
intro 14331
intro 14332
mp 2241 3244 14333
intro 14334
dne 14335
mp 2239 14330 14336
intro 14337
mp 2231 3244 3244
intro 14339
intro 14340
mp 2241 3244 14341
intro 14342
dne 14343
mp 2231 14338 14344
intro 14345
mp 2242 3244 3244
intro 14347
intro 14348
mp 2244 3244 14349
intro 14350
dne 14351
mp 2242 14346 14352
intro 14353
mp 2244 3244 14286
intro 14355
dne 14356
mp 2193 14354 14357
intro 14358
mp 2245 3244 3244
intro 14360
intro 14361
mp 2247 3244 14362
intro 14363
dne 14364
mp 2245 14359 14365
intro 14366
mp 2192 3244 3244
intro 14368
intro 14369
mp 2247 3244 14370
intro 14371
dne 14372
mp 2192 14367 14373
intro 14374
mp 2248 14375 3244
intro 14376
intro 14377
intro 14378
intro 14379
intro 14380
gen 14381
gen 14382
gen 14383
gen 14384
gen 14385
gen 14386
gen 14387
mp 2366 13590 14388
intro 14389
imp 349 997
imp 997 349
imp 14392 89
imp 14391 14393
imp 584 2128
all 14395
imp 455 1024
imp 371 14397
all 14398
= 59 161
imp 14400 89
all 14401
imp 14402 89
imp 14403 371
imp 371 14403
imp 14405 89
imp 14404 14406
imp 14407 89
imp 14399 14408
all 14409
spec 2154 5 3244
spec 14410 1 14411
spec 2152 17 14412
mp 2927 3244 3244
intro 14414
intro 14415
mp 2929 3244 14416
intro 14417
dne 14418
spec 2926 1 14419
mp 584 14420 3244
mp 1025 14421 3244
subst 584 1 127 14422 3244
mp 1897 3244 14423
intro 14424
dne 14425
intro 14426
intro 14427
gen 14428
mp 14396 14413 14429
mp 14391 3244 3244
intro 14431
intro 14432
mp 14394 14430 14433
intro 14434
dne 14435
mp 349 14436 3244
mp 997 3244 14437
intro 14438
intro 14439
intro 14440
intro 14441
gen 14442
gen 14443
gen 14444
mp 2169 14390 14445
intro 14446
imp 2097 371
imp 371 2097
imp 14449 89
imp 14448 14450
= 59 6867
imp 14452 89
all 14453
imp 14454 89
imp 14455 503
imp 503 14455
imp 14457 89
imp 14456 14458
imp 14459 89
imp 14399 14460
imp 14403 584
imp 584 14403
imp 14463 89
imp 14462 14464
imp 14465 89
imp 2130 14466
all 14467
spec 2142 5 3244
spec 14468 17 14469
spec 14461 1 14470
mp 2146 14471 3244
mp 14448 3244 3244
intro 14473
intro 14474
mp 14451 14472 14475
intro 14476
dne 14477
spec 6860 5 6861
subst 1045 69 8678 14479 3244
mp 2097 14478 14480
intro 14481
mp 2147 3244 14482
subst 5096 69 8678 14479 5093
= 70 163
imp 14485 89
all 14486
imp 14487 89
imp 3210 14488
spec 352 1 3244
spec 351 5 14490
spec 14489 17 14491
mp 371 14492 3244
subst 1045 8678 69 14484 14493
intro 14494
mp 2148 14483 14495
intro 14496
intro 14497
gen 14498
gen 14499
gen 14500
mp 2155 14447 14501
intro 14502
* 17 51
spec 53 17 3244
= 59 163
imp 14506 89
all 14507
imp 14508 89
imp 503 1672
imp 371 14510
all 14511
imp 14512 89
imp 2115 14513
imp 14514 89
imp 14515 89
imp 97 14516
imp 14517 89
= 55 127
imp 14519 89
all 14520
imp 14521 89
imp 584 1672
imp 503 14523
all 14524
imp 14525 89
imp 14522 14526
imp 14527 89
imp 14528 89
imp 2115 14529
imp 14530 89
= 59 1965
imp 14532 89
all 14533
imp 14534 89
* 142 51
= 59 14536
imp 14537 89
all 14538
imp 14539 89
imp 14535 14540
imp 14403 14541
imp 14531 14542
= 55 142
imp 14544 89
all 14545
imp 14546 89
imp 455 1672
imp 584 14548
all 14549
imp 14550 89
imp 14547 14551
imp 14552 89
imp 14553 89
imp 14522 14554
imp 14555 89
= 59 14504
imp 14557 89
all 14558
imp 14559 89
imp 2092 14560
imp 2097 14561
imp 14556 14562
all 14563
imp 2073 584
imp 455 14565
all 14566
imp 14567 89
imp 2065 14568
imp 14569 89
imp 14570 89
imp 2069 14571
imp 14572 89
imp 2087 2097
imp 2092 14574
imp 14573 14575
all 14576
all 14577
spec 2104 1 3244
spec 2103 5 14579
spec 14578 51 14580
spec 14564 17 14581
spec 14543 1 14582
spec 2126 1 3244
spec 2125 5 14584
mp 2130 14585 3244
mp 14518 14583 14586
= 1442 70
spec 14507 17 3244
subst 5120 70 1442 6862 5117
mp 14588 14589 14590
intro 14591
mp 14509 14587 14592
mp 2134 14593 3244
subst 1045 14504 17 14505 14594
intro 14595
mp 2135 3244 14596
= 70 142
imp 14598 89
all 14599
imp 14600 89
= 70 1871
imp 14602 89
all 14603
imp 14604 89
imp 14601 14605
spec 351 17 14490
spec 14606 5 14607
mp 503 14608 3244
intro 14609
mp 2136 14597 14610
intro 14611
intro 14612
gen 14613
gen 14614
gen 14615
mp 2143 14503 14616
intro 14617
spec 97 5 3244
mp 2115 3244 14619
mp 97 3244 6971
spec 2107 1 3244
spec 2106 51 14622
spec 14395 1 3244
mp 503 14624 3244
mp 371 14625 3244
mp 1024 14623 14626
intro 14627
intro 14628
gen 14629
mp 2118 14621 14630
intro 14631
mp 2121 14620 14632
intro 14633
intro 14634
gen 14635
gen 14636
mp 2127 14618 14637
intro 14638
spec 92 5 3244
subst 997 5 1 3244 14640
intro 14641
gen 14642
gen 14643
mp 2108 14639 14644
intro 14645
* 127 599
= 59 14647
imp 14648 89
all 14649
imp 14650 89
= 59 884
imp 14652 89
all 14653
imp 14654 89
* 142 606
= 59 14656
imp 14657 89
all 14658
imp 14659 89
* 142 599
= 59 14661
imp 14662 89
all 14663
imp 14664 89
imp 14665 371
imp 14660 14666
all 14667
imp 14668 89
imp 14655 14669
imp 14670 89
imp 14671 89
imp 14651 14672
imp 14673 89
imp 14674 89
all 14675
* 282 777
= 59 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 1791
all 14682
imp 14683 89
imp 371 14684
imp 14685 89
imp 14686 89
imp 14660 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
spec 2056 6831 3244
spec 14692 6817 14693
= 70 6867
imp 14695 89
all 14696
imp 14697 89
= 341 884
imp 14699 89
all 14700
imp 14701 89
= 341 14647
imp 14703 89
all 14704
imp 14705 89
mp 14671 3244 3244
intro 14707
intro 14708
mp 14673 3244 14709
intro 14710
dne 14711
mp 14668 3244 3244
intro 14713
intro 14714
mp 14670 14712 14715
intro 14716
dne 14717
spec 14667 17 14718
= 2083 2083
spec 14704 282 3244
refl 2083
law 14722
mp 14720 14721 14723
intro 14724
mp 14706 14719 14725
= 2088 2088
spec 14700 142 3244
refl 2088
law 14729
mp 14727 14728 14730
intro 14731
mp 14702 14726 14732
= 341 10107
imp 14734 89
all 14735
imp 14736 89
= 70 10107
imp 14738 89
all 14739
imp 14740 89
imp 997 1494
imp 1897 14742
imp 1045 1350
imp 1454 14744
all 14745
spec 1049 17 3244
spec 14746 5 14747
spec 14743 6867 14748
= 341 14661
imp 14750 89
all 14751
imp 14752 89
= 341 14656
imp 14754 89
all 14755
imp 14756 89
* 282 606
= 59 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 503
imp 14681 14763
= 70 14661
imp 14765 89
all 14766
imp 14767 89
all 14764
imp 14769 89
imp 14768 14770
= 70 14656
imp 14772 89
all 14773
imp 14774 89
imp 14771 89
imp 14776 89
imp 14775 14777
mp 14776 3244 3244
intro 14779
intro 14780
mp 14778 3244 14781
intro 14782
dne 14783
mp 14769 3244 3244
intro 14785
intro 14786
mp 14771 14784 14787
intro 14788
dne 14789
spec 14764 17 14790
mp 14757 14791 3244
mp 14753 14792 3244
mp 345 14749 14793
= 59 10125
imp 14795 89
all 14796
imp 14797 89
* 8812 1
= 14799 1839
imp 14800 89
all 14801
imp 14802 89
imp 1045 14803
* 8919 1
= 14805 6802
imp 14806 89
all 14807
imp 14808 89
imp 1045 14809
all 14810
spec 2060 127 3244
spec 14811 1 14812
spec 14804 142 14813
imp 2459 2073
imp 2177 14815
= 1346 599
imp 14817 89
all 14818
imp 14819 89
all 14816
imp 14821 89
imp 14820 14822
= 1346 606
imp 14824 89
all 14825
imp 14826 89
imp 14823 89
imp 14828 89
imp 14827 14829
mp 14828 3244 3244
intro 14831
intro 14832
mp 14830 3244 14833
intro 14834
dne 14835
mp 14821 3244 3244
intro 14837
intro 14838
mp 14823 14836 14839
intro 14840
dne 14841
spec 14816 1 14842
= 6846 14656
imp 14844 89
all 14845
imp 14846 89
imp 14803 1045
imp 1580 14848
imp 14809 1045
imp 2186 14850
all 14851
spec 1306 127 3244
spec 14852 1 14853
spec 14849 599 14854
mp 1450 14855 3244
mp 14775 3244 3244
intro 14857
intro 14858
mp 14778 3244 14859
intro 14860
dne 14861
subst 14681 5 341 11572 14862
mp 14847 14856 14863
mp 2459 14843 14864
= 6846 14661
imp 14866 89
all 14867
imp 14868 89
spec 14849 282 14854
mp 1450 14870 3244
mp 14768 3244 3244
intro 14872
intro 14873
mp 14771 14784 14874
intro 14875
dne 14876
subst 14762 5 341 11572 14877
mp 14869 14871 14878
mp 2073 14865 14879
mp 455 14814 14880
subst 14798 341 5 3244 14881
mp 14741 14794 14882
mp 14737 3244 14883
intro 14884
gen 14885
mp 996 14733 14886
intro 14887
dne 14888
mp 14698 3244 14889
intro 14890
gen 14891
mp 14676 14694 14892
intro 14893
dne 14894
mp 2097 3244 14895
intro 14896
= 1121 0
subst 14898 0 5 9728 9916
refl 8678
law 14900
subst 2627 8678 0 14899 14901
spec 102 1 3244
subst 1045 0 8678 14902 14903
mp 2097 3244 14904
intro 14905
mp 2367 14897 14906
intro 14907
dne 14908
intro 14909
intro 14910
intro 14911
gen 14912
gen 14913
gen 14914
gen 14915
gen 14916
mp 2105 14646 14917
intro 14918
* 1965 1
= 14920 161
imp 14921 89
all 14922
imp 14923 89
spec 14922 1 3244
subst 6805 6806 163 6812 6914
mp 1299 14925 14926
intro 14927
mp 14924 3244 14928
intro 14929
gen 14930
mp 1044 3244 14931
intro 14932
dne 14933
intro 14934
gen 14935
gen 14936
gen 14937
mp 2061 14919 14938
intro 14939
imp 455 1791
all 14941
imp 14942 89
imp 371 14943
imp 14944 89
imp 14945 89
imp 584 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 8893 14951
= 25 142
imp 14953 89
all 14954
imp 14955 89
imp 14956 2051
all 14957
spec 2054 5 3244
spec 14958 5 14959
spec 14952 1 14960
mp 5035 14961 5106
gen 14962
gen 14963
mp 2057 14940 14964
intro 14965
= 25 386
imp 14967 89
all 14968
imp 14969 89
imp 14970 2051
all 14971
all 14972
imp 2054 14973
all 14974
= 25 0
imp 14976 89
all 14977
imp 14978 89
imp 14979 2051
all 14980
all 14981
ind 2054
imp 503 1730
all 14984
imp 14985 89
imp 92 14986
imp 14987 89
imp 14988 89
imp 371 14989
imp 14990 89
spec 2049 1 3244
imp 8711 89
all 14993
imp 14994 89
imp 503 503
imp 371 14996
all 14997
imp 14998 89
imp 14995 14999
imp 15000 89
imp 15001 89
imp 1045 15002
imp 15003 89
spec 1728 5 3244
mp 14979 15005 3244
subst 1026 5 0 15006 6969
spec 1738 1 3244
subst 15004 0 5 15007 15008
mp 14991 14992 15009
intro 15010
intro 15011
gen 15012
gen 15013
mp 14982 14983 15014
imp 1296 2641
= 1756 17
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 510 15021
imp 15022 89
imp 580 15023
imp 15024 89
imp 15016 15025
imp 15026 89
imp 15027 89
all 15028
spec 1789 1 3244
spec 1788 5 15030
imp 2042 89
all 15032
imp 15033 89
imp 1923 89
all 15035
= 25 282
imp 15037 89
all 15038
imp 15039 89
imp 15040 2051
= 25 599
imp 15042 89
all 15043
imp 15044 89
imp 15045 2051
all 15046
spec 15047 1 3244
spec 15041 17 15048
= 7 648
imp 15050 89
all 15051
imp 15052 89
spec 355 1 3244
spec 354 127 15054
= 128 648
imp 15056 89
all 15057
imp 15058 89
imp 722 201
imp 2022 15060
spec 4750 17 4751
spec 15061 386 15062
mp 15024 3244 3244
intro 15064
intro 15065
mp 15026 3244 15066
intro 15067
dne 15068
imp 8691 89
= 2 127
imp 15071 89
all 15072
imp 15073 89
spec 3718 17 3719
spec 112 17 3244
mp 15074 15075 15076
subst 206 0 17 3244 3726
mp 1296 3244 15078
intro 15079
mp 15070 15077 15080
mp 580 15069 15081
mp 510 3244 3244
intro 15083
intro 15084
mp 15022 15082 15085
intro 15086
dne 15087
mp 510 15063 15088
mp 15059 15089 3244
mp 15053 15055 15090
mp 451 15049 15091
imp 2073 1907
all 15093
imp 15094 89
imp 584 15095
imp 15096 89
imp 15097 89
imp 455 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
spec 15101 1 3244
= 17 127
imp 1536 15105
= 319 282
imp 15107 89
all 15108
imp 15109 89
+ 1346 127
= 15111 142
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 1964 15116
imp 15117 89
imp 15110 15118
imp 15119 89
imp 15106 15120
imp 15121 89
imp 2073 371
imp 584 15123
all 15124
imp 15125 89
imp 455 15126
imp 15127 89
imp 15128 89
imp 503 15129
imp 15130 89
imp 15131 15100
imp 15122 15132
= 5 142
imp 2185 15134
= 319 599
imp 15136 89
all 15137
imp 15138 89
+ 1581 17
= 15140 282
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 770 15145
imp 15146 89
imp 15139 15147
imp 15148 89
imp 15135 15149
imp 15150 89
imp 2459 371
imp 503 15152
all 15153
imp 15154 89
imp 2073 15155
imp 15156 89
imp 15157 89
imp 371 15158
imp 15159 89
imp 2459 15123
all 15161
imp 15162 89
imp 455 15163
imp 15164 89
imp 15165 89
imp 2073 15166
imp 15167 89
imp 15160 15168
imp 15151 15169
all 15170
imp 3356 2017
+ 2232 17
= 15173 127
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 935 15178
imp 15179 89
imp 13710 15180
imp 15181 89
imp 15172 15182
imp 15183 89
imp 2177 371
imp 503 15185
all 15186
imp 15187 89
imp 2459 15188
imp 15189 89
imp 15190 89
imp 371 15191
imp 15192 89
imp 2177 1800
all 15194
imp 15195 89
imp 503 15196
imp 15197 89
imp 15198 89
imp 2459 15199
imp 15200 89
imp 15193 15201
imp 15184 15202
all 15203
all 15204
spec 2047 127 3244
spec 15205 17 15206
spec 15171 5 15207
spec 15133 1 15208
mp 2034 15209 3244
mp 1923 15210 3244
mp 2042 15104 15211
intro 15212
mp 15103 3244 15213
intro 15214
gen 15215
mp 15036 15092 15216
intro 15217
dne 15218
mp 15034 3244 15219
intro 15220
gen 15221
mp 15029 15031 15222
intro 15223
dne 15224
mp 2051 3244 15225
intro 15226
subst 15004 0 5 9728 15008
mp 14991 14992 15228
intro 15229
mp 2051 3244 15230
intro 15231
mp 2367 15227 15232
intro 15233
dne 15234
intro 15235
gen 15236
gen 15237
intro 15238
gen 15239
mp 14975 15015 15240
mp 2055 14966 15241
intro 15242
imp 455 15123
all 15244
imp 15245 89
imp 455 15246
imp 15247 89
imp 15248 89
imp 584 15249
imp 15250 89
imp 15251 15100
imp 2073 1791
all 15253
imp 15254 89
imp 371 15255
imp 15256 89
imp 15257 89
imp 455 15258
imp 15259 89
imp 503 15123
all 15261
imp 15262 89
imp 455 15263
imp 15264 89
imp 15265 89
imp 371 15266
imp 15267 89
imp 15260 15268
all 15269
spec 1811 17 3244
spec 15270 127 15271
spec 15252 1 15272
+ 142 1346
= 1849 15274
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
+ 142 6802
+ 282 1581
= 15282 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15131 15251
imp 15290 15291
+ 282 11860
+ 127 2232
= 15293 15294
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 455 15152
all 15302
imp 15303 89
imp 2073 15304
imp 15305 89
imp 15306 89
imp 584 15307
imp 15308 89
imp 15309 15160
imp 15301 15310
all 15311
+ 142 11871
+ 127 4157
= 15313 15314
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 584 15185
all 15322
imp 15323 89
imp 2459 15324
imp 15325 89
imp 15326 89
imp 503 15327
imp 15328 89
imp 15329 15193
imp 15321 15330
all 15331
all 15332
spec 1928 127 3244
spec 15333 5 15334
spec 15312 17 15335
spec 15292 1 15336
imp 1536 1754
+ 1346 5
= 15339 142
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 1974 15344
imp 15345 89
imp 15110 15346
imp 15347 89
imp 15338 15348
imp 15349 89
+ 17 6802
= 15351 15283
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15350 15358
imp 928 2924
= 1774 282
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 466 15365
imp 15366 89
imp 328 15367
imp 15368 89
imp 15360 15369
imp 15370 89
+ 599 341
= 1827 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15371 15379
all 15380
spec 2015 17 3244
spec 15381 127 15382
spec 15359 5 15383
mp 2034 15384 3244
mp 15281 15337 15385
mp 1923 15386 3244
mp 1915 15273 15387
intro 15388
intro 15389
gen 15390
gen 15391
gen 15392
gen 15393
mp 2048 15243 15394
intro 15395
imp 1296 206
+ 163 1
= 15398 142
imp 15399 89
imp 1933 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 580 15405
imp 15406 89
imp 15397 15407
imp 15408 89
imp 15409 89
all 15410
= 1740 282
imp 15412 89
imp 510 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 328 15418
imp 15419 89
imp 1951 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
spec 1959 17 3244
spec 15425 5 15426
+ 282 1490
= 1872 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
spec 15433 1 3244
+ 5 70
+ 127 5088
= 15437 15438
spec 2007 0 3244
= 1827 1
+ 163 17
= 15442 1
* 127 0
+ 142 15444
= 1 15445
= 15445 1
= 15445 143
refl 15438
law 15449
subst 15448 5088 0 5090 15450
subst 15447 10962 127 12327 15451
subst 15446 15438 127 15452 15450
= 5 127
imp 1296 15454
+ 341 17
= 15456 142
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
imp 827 15461
imp 15462 89
imp 580 15463
imp 15464 89
imp 15455 15465
imp 15466 89
= 162 282
imp 15468 89
imp 1974 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 447 15474
imp 15475 89
imp 2516 15476
imp 15477 89
imp 1413 2924
+ 1490 5
= 15480 282
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 1933 15485
imp 15486 89
imp 447 15487
imp 15488 89
imp 15479 15489
imp 15490 89
imp 15491 15399
imp 15478 15492
= 8813 599
imp 15494 89
imp 5024 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 15110 15500
imp 15501 89
imp 1599 15502
imp 15503 89
imp 1536 2595
= 15339 599
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 1974 15510
imp 15511 89
imp 15110 15512
imp 15513 89
imp 15505 15514
imp 15515 89
imp 15516 1976
imp 15504 15517
all 15518
= 1934 606
imp 15520 89
imp 1933 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 580 15526
imp 15527 89
imp 1479 15528
imp 15529 89
imp 1296 2460
= 1756 606
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 510 15536
imp 15537 89
imp 580 15538
imp 15539 89
imp 15531 15540
imp 15541 89
= 1740 599
imp 15542 15543
imp 15530 15544
all 15545
all 15546
spec 2003 127 3244
spec 15547 17 15548
spec 15519 1 15549
spec 15493 5 15550
mp 15409 15551 3244
mp 15467 15552 3244
subst 15443 127 15438 15453 15553
+ 1442 5
= 1 15442
= 15442 42
refl 1774
law 15558
subst 15557 70 1442 6862 15559
subst 15556 1774 15555 15560 15559
+ 5 1442
= 25 42
spec 15 5 3244
spec 15563 1442 15564
= 1827 25
refl 15437
law 15567
subst 15566 70 1442 6862 15568
subst 15441 15562 15555 15565 15569
subst 15441 15555 1774 15561 15570
subst 15441 1774 15438 15554 15571
mp 15439 15440 15572
intro 15573
mp 2009 15436 15574
intro 15575
mp 15435 3244 15576
intro 15577
gen 15578
mp 15411 15427 15579
intro 15580
dne 15581
intro 15582
gen 15583
gen 15584
gen 15585
mp 2016 15396 15586
intro 15587
= 8764 282
imp 15589 89
imp 1974 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 447 15595
imp 15596 89
imp 1414 15597
imp 15598 89
imp 15491 1938
imp 15599 15600
imp 447 15601
imp 15516 1979
imp 15504 15603
imp 15110 15604
all 15605
imp 15543 89
imp 510 15607
imp 15608 89
imp 15542 15609
imp 15530 15610
imp 580 15611
all 15612
all 15613
spec 1997 127 3244
spec 15614 17 15615
spec 15606 5 15616
spec 15602 1 15617
mp 580 15618 15081
mp 1945 15619 3244
mp 1767 15620 3244
mp 1741 3244 3244
intro 15622
intro 15623
mp 1743 15621 15624
intro 15625
dne 15626
mp 1741 3244 15627
intro 15628
= 532 1
mp 1755 3244 3244
intro 15631
intro 15632
mp 1766 3244 15633
intro 15634
dne 15635
mp 1296 15636 3244
spec 3 1 3244
= 532 13
* 0 5
spec 49 5 3244
= 436 1442
subst 15642 17 0 3244 5093
subst 5087 15640 0 15641 15643
refl 1740
law 15645
subst 15639 69 0 15644 15646
subst 15630 2 1 15638 15647
subst 15630 1 127 15637 15648
mp 1741 3244 15649
intro 15650
mp 1297 15629 15651
intro 15652
dne 15653
intro 15654
intro 15655
gen 15656
gen 15657
gen 15658
gen 15659
mp 2004 15588 15660
intro 15661
mp 1942 3244 3244
intro 15663
intro 15664
mp 1944 3244 15665
intro 15666
dne 15667
mp 580 15668 3244
= 532 142
imp 15670 89
imp 2022 15671
imp 15672 89
= 2023 282
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
imp 2022 15678
imp 15679 89
imp 1964 15675
imp 15681 89
+ 2289 1
= 15683 599
imp 15684 89
imp 5024 15685
imp 15686 89
imp 2017 89
imp 10104 15688
+ 1965 5
= 15690 282
imp 15691 89
imp 598 15692
imp 15693 89
= 752 599
imp 15695 89
all 15696
imp 15697 89
+ 2289 17
= 15699 599
imp 15700 89
imp 15698 15701
imp 15702 89
+ 1839 1
= 15704 599
imp 15705 89
imp 5024 15706
imp 15707 89
= 142 5
imp 15709 1981
imp 15710 89
imp 15708 15711
imp 15703 15712
= 649 606
imp 15714 89
all 15715
imp 15716 89
+ 2330 127
= 15718 606
imp 15719 89
imp 15717 15720
imp 15721 89
= 7 606
imp 15723 89
all 15724
imp 15725 89
+ 6802 1
= 15727 606
imp 15728 89
imp 15726 15729
imp 15730 89
imp 10104 89
imp 7585 15732
imp 15733 89
imp 15731 15734
imp 15722 15735
all 15736
= 752 777
imp 15738 89
all 15739
imp 15740 89
+ 12443 17
= 15742 777
imp 15743 89
imp 15741 15744
imp 15745 89
= 7 777
imp 15747 89
all 15748
imp 15749 89
+ 11860 1
= 15751 777
imp 15752 89
imp 15750 15753
imp 15754 89
imp 7662 1981
imp 15756 89
imp 15755 15757
imp 15746 15758
all 15759
all 15760
= 752 810
imp 15762 89
all 15763
imp 15764 89
* 777 127
+ 15766 17
= 15767 810
imp 15768 89
imp 15765 15769
imp 15770 89
= 7 810
imp 15772 89
all 15773
imp 15774 89
+ 11871 1
= 15776 810
imp 15777 89
imp 15775 15778
imp 15779 89
imp 15780 1983
imp 15771 15781
all 15782
all 15783
all 15784
= 1966 1312
imp 15786 89
imp 1964 15787
imp 15788 89
= 1975 1312
imp 15790 89
imp 1974 15791
imp 15792 89
imp 15793 1983
imp 15789 15794
all 15795
all 15796
all 15797
all 15798
spec 1990 282 3244
spec 15799 142 15800
spec 15785 127 15801
spec 15761 5 15802
spec 15737 1 15803
spec 15713 17 15804
mp 15694 15805 3244
mp 15682 15806 3244
mp 2017 3244 3244
intro 15808
intro 15809
mp 15689 15807 15810
intro 15811
dne 15812
subst 15687 5 17 15813 3244
intro 15814
mp 1964 3244 3244
mp 15674 15816 3244
intro 15817
mp 15682 15815 15818
mp 1970 3244 15819
intro 15820
gen 15821
mp 15676 3244 15822
intro 15823
dne 15824
intro 15825
mp 15677 3244 3244
intro 15827
intro 15828
mp 15679 3244 15829
intro 15830
dne 15831
mp 15677 15826 15832
intro 15833
mp 2022 3244 3244
intro 15835
intro 15836
mp 15679 3244 15837
intro 15838
dne 15839
mp 2022 15834 15840
intro 15841
imp 1413 15134
imp 447 15680
imp 15844 89
imp 15843 15845
mp 15844 3244 3244
intro 15847
intro 15848
mp 15846 3244 15849
intro 15850
dne 15851
mp 447 15852 3244
mp 15680 15842 15853
intro 15854
mp 1935 3244 3244
intro 15856
intro 15857
mp 1937 3244 15858
intro 15859
dne 15860
mp 1935 15855 15861
intro 15862
mp 1933 3244 3244
intro 15864
intro 15865
mp 1937 3244 15866
intro 15867
dne 15868
mp 1933 15863 15869
intro 15870
mp 1938 15871 3244
mp 15673 3244 15872
intro 15873
gen 15874
mp 1940 15669 15875
intro 15876
dne 15877
intro 15878
intro 15879
intro 15880
gen 15881
gen 15882
gen 15883
gen 15884
mp 1998 15662 15885
intro 15886
= 282 208
imp 15888 89
all 15889
spec 425 142 3244
= 319 386
imp 15892 89
all 15893
imp 15894 89
= 319 648
imp 15896 89
all 15897
imp 15898 89
imp 8510 332
imp 15899 15900
spec 4822 183 4823
spec 15901 142 15902
imp 112 323
spec 190 0 3244
spec 15904 17 15905
mp 15074 15906 15076
mp 15895 15903 15907
intro 15816
intro 15909
mp 1969 3244 15910
intro 15911
dne 15912
mp 1964 15908 15913
mp 15110 15891 15914
= 142 17
imp 1637 89
imp 15916 15917
imp 15918 89
= 649 6
imp 15920 89
all 15921
imp 15922 89
* 208 142
+ 15924 127
= 15925 599
imp 15926 89
imp 15923 15927
imp 15928 89
* 208 17
+ 15930 5
= 15931 599
imp 15932 89
imp 188 15933
imp 15934 89
= 128 282
imp 15936 89
all 15937
imp 15938 89
= 1530 5
imp 15940 89
all 15941
imp 15942 89
= 8 599
imp 15944 89
all 15945
imp 15946 89
imp 15947 5086
imp 15943 15948
spec 229 142 3244
spec 15949 17 15950
* 6 127
+ 15952 17
= 15953 606
+ 58 142
= 15955 606
imp 15956 451
imp 15954 15957
imp 8629 15958
= 649 386
imp 15960 89
all 15961
imp 15962 89
* 183 5
+ 15964 127
= 15965 777
* 183 1
+ 15967 282
= 15968 777
imp 15969 219
imp 15966 15970
imp 15963 15971
all 15972
= 7099 648
imp 15974 89
all 15975
imp 15976 89
+ 4520 142
= 15978 810
= 674 810
imp 15980 219
imp 15979 15981
imp 15977 15982
all 15983
all 15984
= 656 1312
= 659 1312
imp 15987 219
imp 15986 15988
imp 654 15989
all 15990
all 15991
all 15992
= 656 1538
= 659 1538
imp 15995 219
imp 15994 15996
imp 654 15997
all 15998
all 15999
all 16000
all 16001
spec 668 599 3244
spec 16002 1 16003
spec 15993 5 16004
spec 15985 127 16005
spec 15973 17 16006
spec 15959 142 16007
mp 188 16008 3244
mp 15932 16009 3244
mp 15926 16010 3244
mp 7774 15951 16011
= 7099 183
imp 16013 89
all 16014
imp 16015 89
* 6 282
+ 16017 142
= 16018 606
+ 58 17
= 16020 606
imp 16021 15947
imp 16019 16022
imp 16016 16023
= 8455 386
imp 16025 89
all 16026
imp 16027 89
+ 15964 282
= 16029 777
+ 15967 127
= 16031 777
imp 16032 219
imp 16030 16033
imp 16028 16034
all 16035
= 12376 648
imp 16037 89
all 16038
imp 16039 89
+ 4520 599
= 16041 810
imp 16042 15981
imp 16040 16043
all 16044
all 16045
spec 15993 127 16004
spec 16046 5 16047
spec 16036 142 16048
spec 16024 17 16049
mp 15923 16050 3244
mp 15926 16051 3244
mp 15932 16052 3244
mp 15939 16012 16053
mp 15916 3244 16054
+ 15924 5
= 15925 16056
= 6761 42
imp 16058 15916
= 5327 13
imp 16060 7585
all 16061
spec 46 127 3244
spec 16062 5 16063
spec 16059 15924 16064
= 16018 1
= 606 1
= 15953 16020
refl 142
law 16069
subst 2595 142 17 16054 16070
refl 15931
law 16072
subst 16068 17 142 16071 16073
= 1 15953
subst 16075 15931 599 3244 16073
subst 16067 15931 16056 16074 16076
subst 16066 599 16056 16077 3244
mp 16057 16065 16078
mp 1637 16055 16079
intro 16080
intro 16081
mp 15932 3244 3244
intro 16083
intro 16084
mp 15934 3244 16085
intro 16086
dne 16087
mp 15932 16082 16088
intro 16089
mp 188 3244 3244
intro 16091
intro 16092
mp 15934 3244 16093
intro 16094
dne 16095
mp 188 16090 16096
intro 16097
+ 1121 17
= 16099 606
imp 16100 89
imp 4747 16101
imp 16102 89
subst 16103 282 208 3244 3244
mp 15935 16098 16104
intro 16105
mp 15926 3244 3244
intro 16107
intro 16108
mp 15928 3244 16109
intro 16110
dne 16111
mp 15926 16106 16112
intro 16113
mp 15923 3244 3244
intro 16115
intro 16116
mp 15928 3244 16117
intro 16118
dne 16119
mp 15923 16114 16120
intro 16121
+ 11257 142
= 16123 606
imp 16124 89
imp 8452 16125
imp 16126 89
subst 16127 282 208 3244 3244
mp 15929 16122 16128
mp 15919 3244 16129
intro 16130
gen 16131
mp 15890 15915 16132
intro 16133
dne 16134
intro 16135
intro 16136
gen 16137
gen 16138
gen 16139
gen 16140
gen 16141
gen 16142
mp 1991 15887 16143
intro 16144
= 1740 142
imp 16146 89
imp 510 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 332 16155
spec 1752 5 3244
spec 16156 1 16157
mp 332 16158 8022
imp 15411 89
imp 1413 206
imp 1979 89
all 16162
imp 16163 89
imp 447 16164
imp 16165 89
imp 16161 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
spec 16169 5 3244
imp 1938 15599
imp 1979 15504
all 16174
imp 15609 15530
all 16176
all 16177
spec 1949 127 3244
spec 16178 17 16179
spec 16175 5 16180
spec 16173 1 16181
mp 1744 16182 3244
mp 1945 16172 16183
intro 16184
mp 16171 3244 16185
intro 16186
gen 16187
mp 1746 3244 16188
intro 16189
dne 16190
mp 16160 3244 16191
intro 16192
gen 16193
mp 1749 16159 16194
intro 16195
dne 16196
mp 1958 3244 16197
intro 16198
+ 2551 1
= 16200 17
imp 16201 89
imp 466 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 332 16207
imp 16208 89
imp 11456 16209
imp 16210 89
spec 1956 0 3244
mp 332 3532 3244
mp 3528 16213 3549
intro 16214
dne 16215
intro 16216
mp 16208 11477 16217
intro 16218
mp 16211 16212 16219
intro 16220
mp 1958 3244 16221
intro 16222
mp 207 16199 16223
intro 16224
dne 16225
gen 16226
gen 16227
mp 1960 16145 16228
intro 16229
= 319 183
imp 16231 89
all 16232
imp 16233 89
imp 201 332
imp 16234 16235
spec 4822 208 4823
spec 16236 17 16237
spec 15904 1 15905
mp 112 16239 3721
mp 323 16238 16240
mp 1743 3244 15085
intro 16242
dne 16243
mp 510 16241 16244
mp 580 8692 16245
mp 8691 16246 8699
intro 16247
dne 16248
intro 16249
mp 1479 3244 16250
spec 1939 1 3244
mp 1744 16252 3244
intro 16253
intro 16254
mp 1942 16251 16255
intro 16256
intro 16257
gen 16258
gen 16259
gen 16260
gen 16261
mp 1950 16230 16262
intro 16263
+ 127 69
+ 0 70
= 16265 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
spec 1837 1 3244
spec 1836 5 16274
+ 142 69
= 16276 16266
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
+ 142 70
= 16265 16284
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
+ 142 163
+ 282 341
= 16292 16293
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
+ 282 163
+ 17 341
= 16301 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
= 16292 16302
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 16309 16316
imp 16300 16317
+ 282 1871
= 16319 1882
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
= 16319 1873
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
imp 1880 16333
imp 16326 16334
all 16335
spec 1869 1 3244
spec 1868 5 16337
spec 16336 17 16338
spec 16318 0 16339
+ 127 70
= 16276 16341
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
= 1827 16293
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16309 16355
spec 1892 1 3244
spec 1891 17 16357
spec 16356 5 16358
+ 282 6802
+ 17 1581
= 16360 16361
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 16368 16309
imp 4557 16369
= 341 599
imp 16371 89
all 16372
imp 16373 89
+ 127 11860
+ 17 2232
= 16375 16376
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 1880
imp 16374 16384
all 16385
spec 1902 1 3244
spec 1901 127 16387
spec 16386 17 16388
spec 16370 5 16389
mp 1912 3244 3244
intro 16391
intro 16392
mp 1914 3244 16393
intro 16394
dne 16395
mp 584 3244 3244
intro 16397
intro 16398
mp 1911 16396 16399
intro 16400
dne 16401
mp 584 16390 16402
mp 1848 16403 3244
mp 16348 16359 16404
mp 16291 16340 16405
spec 1905 1 3244
spec 1904 17 16407
mp 1914 3244 6948
intro 16409
dne 16410
mp 503 16408 16411
mp 16283 16406 16412
mp 16273 16275 16413
mp 371 3244 16414
mp 584 3244 16402
imp 2073 503
imp 455 16417
all 16418
imp 16419 89
imp 4557 16420
imp 16421 89
imp 16422 89
imp 14601 16423
mp 16422 3244 3244
intro 16425
intro 16426
mp 16424 3244 16427
intro 16428
dne 16429
mp 16419 3244 3244
intro 16431
intro 16432
mp 16421 16430 16433
intro 16434
dne 16435
spec 16418 1 16436
+ 282 69
= 16438 16266
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
spec 1836 127 16274
= 16438 16284
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
+ 599 163
= 16454 16293
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
= 16454 16302
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16309 16468
imp 16461 16469
+ 606 1871
= 16471 1882
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
= 16471 1873
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 1880 16485
imp 16478 16486
all 16487
spec 1868 127 16337
spec 16488 17 16489
spec 16470 0 16490
+ 282 70
= 16276 16492
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
spec 16356 127 16358
= 15293 16376
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16507 16309
imp 4288 16508
= 341 606
imp 16510 89
all 16511
imp 16512 89
+ 127 11871
+ 17 4157
= 16514 16515
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16522 1880
imp 16513 16523
all 16524
spec 1901 142 16387
spec 16525 17 16526
spec 16509 127 16527
mp 455 16528 3244
+ 142 1581
= 16360 16530
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
+ 599 11860
= 16538 16376
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
+ 17 11860
+ 599 2232
= 16546 16547
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16545 16554
+ 17 11871
= 16556 15314
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16522 16563
all 16564
spec 1892 142 3244
spec 16565 127 16566
spec 16555 17 16567
mp 16537 16568 3244
mp 15290 16529 16569
mp 16499 16500 16570
mp 16453 16491 16571
mp 503 16408 3244
mp 16283 16572 16573
mp 16445 16446 16574
mp 584 16437 16575
mp 455 16576 3244
intro 16577
intro 16578
gen 16579
mp 1917 16416 16580
intro 16581
mp 1920 16415 16582
intro 16583
intro 16584
intro 16585
gen 16586
gen 16587
gen 16588
gen 16589
mp 1929 16264 16590
intro 16591
+ 0 1490
= 1872 16593
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
+ 17 15444
= 16601 1828
imp 16602 89
all 16603
imp 16604 89
spec 16598 0 3244
+ 5 5088
= 16607 16266
spec 16603 1 3244
= 16601 1
+ 0 163
= 1 16611
= 16611 1
+ 0 1442
spec 3 1442 3244
= 16611 2
refl 16266
law 16617
subst 16616 70 1442 6862 16618
subst 16613 16614 1442 16615 16619
subst 16612 16266 1442 16620 16618
subst 5114 1442 16266 16621 6862
subst 5120 70 5 3244 5117
subst 1980 70 16266 16622 16623
add0 5
law 16625
= 16601 25
refl 16607
law 16628
subst 16627 5088 0 5090 16629
subst 16610 9214 5 16626 16630
subst 16610 5 16266 16624 16631
mp 16608 16609 16632
intro 16633
mp 16605 16606 16634
intro 16635
mp 16600 3244 16636
intro 16637
gen 16638
mp 1044 3244 16639
intro 16640
dne 16641
intro 16642
gen 16643
gen 16644
mp 1906 16592 16645
intro 16646
+ 127 1581
= 15282 16648
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
+ 142 2232
= 15293 16656
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
+ 599 11871
+ 282 4157
= 16664 16665
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
* 606 436
+ 282 16673
= 16674 16656
imp 16675 89
all 16676
imp 16677 89
spec 16670 69 3244
* 599 69
+ 142 16680
* 599 70
+ 127 16682
= 16681 16683
spec 16676 70 3244
= 16674 1
* 8919 5
+ 142 16687
* 606 127
* 16689 17
+ 282 16690
= 16691 1
+ 282 8919
= 16693 1
= 15282 1
+ 127 14805
* 16689 5
+ 142 16697
= 16698 1
* 17 599
* 1 16700
+ 16701 127
* 606 163
+ 142 16703
= 1 16704
= 16704 1
+ 127 16701
spec 6762 16701 6763
= 16704 143
= 16703 1
* 599 1442
* 606 6817
= 16712 1
* 1 8919
* 5 16689
= 16715 59
spec 11848 17 11849
refl 16714
law 16718
subst 16716 8919 16700 16717 16719
* 10015 17
spec 11856 17 11857
* 1581 17
* 11860 127
= 16724 1121
refl 16723
law 16726
subst 16725 1581 10015 11863 16727
= 1 16724
spec 11870 17 11877
subst 16729 16723 16711 16730 16727
subst 16713 16723 16721 16728 16731
subst 16713 16721 16714 16722 16732
subst 16713 16714 16701 16720 16733
= 16703 2232
refl 16682
law 16736
subst 16735 70 1442 6862 16737
subst 16710 16711 16701 16734 16738
refl 16683
law 16740
subst 16709 16682 16701 16739 16741
subst 16706 16707 16702 16708 16742
subst 16705 16683 16702 16743 16741
= 16698 143
= 16697 1
* 16700 1
* 127 606
* 16748 5
= 16749 1
* 17 10015
* 127 845
= 16752 1
* 1442 599
spec 6876 599 6877
* 70 599
* 163 606
= 16757 10057
refl 16756
law 16759
subst 16758 70 1442 6862 16760
= 1 16757
spec 6888 599 6891
subst 16762 16756 16751 16763 16760
subst 16753 16756 16754 16761 16764
subst 16753 16754 16701 16755 16765
* 17 1581
* 127 11860
= 16768 341
refl 16767
law 16770
subst 16769 1581 10015 11863 16771
* 16748 1
* 127 2232
= 16773 16774
spec 6889 599 6890
spec 16775 1 16776
subst 16750 16767 16751 16772 16777
subst 16750 16751 16701 16766 16778
= 16697 64
refl 14805
law 16781
subst 16780 8919 16700 16717 16782
subst 16746 16747 16701 16779 16783
refl 16696
law 16785
subst 16745 14805 16701 16784 16786
subst 16699 16707 16702 16708 16787
subst 16699 16702 16683 16744 16788
+ 142 64
= 15282 16790
= 1 16689
refl 8919
law 16793
subst 16792 8919 282 3244 16794
refl 1841
law 16796
subst 16791 282 8919 16795 16797
subst 16695 16696 16683 16789 16798
subst 16694 1841 16683 16799 3244
+ 282 1442
= 16691 16801
refl 16688
law 16803
subst 16802 8919 282 3244 16804
subst 16692 1840 16683 16800 16805
* 5 16700
+ 16807 142
= 1 16691
+ 142 16807
spec 5328 16807 5329
= 16691 1407
= 16690 1
* 16700 5
* 16748 17
= 16815 1
* 17 1051
* 17 606
* 127 16818
= 16819 1
* 8678 599
= 6866 6896
spec 14017 17 14018
spec 16822 599 16823
* 69 599
* 436 606
= 16826 10057
refl 16825
law 16828
subst 16827 69 8678 14479 16829
= 1 16826
= 1298 6806
spec 6889 5 6890
spec 16832 599 16833
subst 16831 16825 16817 16834 16829
subst 16820 16825 16821 16830 16835
subst 16820 16821 16807 16824 16836
* 17 6802
* 127 11845
= 16839 341
refl 16838
law 16841
subst 16840 6802 1051 11850 16842
spec 16775 5 16776
subst 16816 16838 16817 16843 16844
subst 16816 16817 16807 16837 16845
= 16690 1442
refl 16687
law 16848
subst 16847 8919 16700 16717 16849
subst 16813 16814 16807 16846 16850
subst 16812 16687 16807 16851 16804
subst 16692 16810 16808 16811 16852
subst 16809 16688 16808 16853 16804
= 16674 1407
= 16673 1
* 599 8678
* 606 2093
= 16858 1
* 5 8919
* 17 16689
= 16861 70
refl 16860
law 16863
subst 16862 8919 16700 16717 16864
* 1051 17
* 16818 1
* 17 2232
= 16867 16868
spec 14017 599 14018
spec 16869 17 16870
* 6802 17
* 11845 127
= 16873 1121
refl 16872
law 16875
subst 16874 6802 1051 11850 16876
= 1 16873
* 11845 1
* 606 70
= 16879 16880
spec 11875 5 11876
spec 16881 17 16882
subst 16878 16872 16857 16883 16876
subst 16859 16872 16866 16877 16884
subst 16859 16866 16860 16871 16885
subst 16859 16860 16807 16865 16886
= 16673 2232
refl 16680
law 16889
subst 16888 69 8678 14479 16890
subst 16856 16857 16807 16887 16891
refl 16681
law 16893
subst 16855 16680 16807 16892 16894
subst 16686 16810 16808 16811 16895
subst 16686 16808 16688 16854 16896
subst 16686 16688 16683 16806 16897
mp 16684 16685 16898
intro 16899
mp 16678 16679 16900
intro 16901
mp 16672 3244 16902
intro 16903
gen 16904
mp 1844 3244 16905
intro 16906
dne 16907
mp 16663 3244 16908
intro 16909
gen 16910
mp 1847 3244 16911
intro 16912
dne 16913
mp 16655 3244 16914
intro 16915
gen 16916
mp 1896 3244 16917
intro 16918
dne 16919
intro 16920
intro 16921
gen 16922
gen 16923
gen 16924
gen 16925
mp 1903 16647 16926
intro 16927
spec 15288 1 3244
= 1873 1872
spec 15276 5 3244
+ 142 8812
= 1 16932
refl 1872
law 16934
subst 16933 1872 1873 3244 16935
mp 16930 16931 16936
intro 16937
mp 15278 16929 16938
intro 16939
mp 15290 3244 16940
intro 16941
gen 16942
mp 1876 3244 16943
intro 16944
dne 16945
mp 15281 3244 16946
intro 16947
gen 16948
mp 1879 3244 16949
intro 16950
dne 16951
intro 16952
gen 16953
gen 16954
gen 16955
mp 1893 16928 16956
intro 16957
= 16360 16648
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
= 16538 16656
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
+ 606 11871
= 16973 16665
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
+ 777 13711
+ 599 4234
= 16981 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
* 777 148
+ 606 16990
= 16991 16665
imp 16992 89
all 16993
imp 16994 89
spec 16987 150 3244
* 606 150
+ 599 16997
* 606 25
+ 142 16999
= 16998 17000
spec 16993 25 3244
= 16991 1
+ 599 16689
+ 17004 11860
* 777 142
+ 606 17006
* 777 17
+ 17007 17008
= 17009 1
+ 282 11845
+ 17011 11860
+ 599 15766
+ 17013 17008
= 17014 1
+ 15293 11845
+ 599 17008
+ 17017 15766
= 17018 1
+ 16656 11845
+ 282 11871
+ 17021 15766
= 17022 1
+ 16818 142
+ 10057 17024
* 777 150
+ 282 17026
= 1 17027
= 17027 1
+ 10057 16818
+ 142 17030
* 127 777
+ 936 17032
+ 282 17033
= 17034 1
+ 142 16818
+ 10057 17036
+ 282 17032
+ 936 17038
+ 936 1
= 17039 17040
spec 5328 16818 5329
refl 17037
law 17043
subst 17041 17036 17024 17042 17044
+ 282 17040
+ 936 1407
= 17046 17047
+ 599 8
+ 5 1530
= 17049 17050
all 17051
spec 34 142 3244
spec 17052 10057 17053
spec 17048 16818 17054
subst 17035 17037 17025 17045 17055
= 17027 1407
= 17026 1
* 606 42
+ 5 127
* 777 17060
= 17061 1
+ 2232 11845
+ 11871 15766
= 17064 1
+ 10057 11845
+ 936 15766
= 17067 17040
= 4157 10080
spec 66 606 3244
spec 17069 17 17070
refl 17066
law 17072
subst 17068 11845 16818 17071 17073
+ 1 15766
= 17064 17075
spec 17069 1 17070
refl 17063
law 17078
subst 17076 2232 10057 17077 17079
subst 17065 17066 17030 17074 17080
* 777 8
+ 11871 4157
= 17082 17083
* 810 8
+ 13711 4234
= 17085 17086
all 17087
spec 74 606 3244
spec 17088 1 17089
spec 17084 17 17090
subst 17062 17063 17030 17081 17091
= 17026 4157
spec 10954 1 10955
refl 16999
law 17095
subst 17093 25 42 17094 17096
subst 17058 17059 17030 17092 17097
refl 17000
law 17099
subst 17057 16999 17030 17098 17100
subst 17029 17031 17025 17056 17101
subst 17028 17000 17025 17102 17100
+ 10057 142
+ 17104 16818
+ 936 282
+ 17106 17032
= 17107 1
+ 17106 1
= 17109 17047
* 17 810
+ 17111 5
+ 17112 1
+ 17111 8
= 17113 17114
all 17115
spec 23 10057 3244
spec 17116 142 17117
spec 17110 16818 17118
subst 17108 17037 17025 17045 17119
+ 17104 11845
+ 17106 15766
= 17122 17109
refl 17121
law 17124
subst 17123 11845 16818 17071 17125
= 17022 17075
= 17021 1
+ 142 10057
spec 5328 10057 5329
= 17021 1407
refl 16656
law 17132
subst 17131 2232 10057 17077 17133
subst 17128 17129 17104 17130 17134
refl 17020
law 17136
subst 17127 16656 17104 17135 17137
subst 17023 17121 17105 17126 17138
subst 17023 17105 17025 17120 17139
subst 17023 17025 17000 17103 17140
= 17018 17075
refl 17016
law 17143
subst 17142 15293 16656 3244 17144
subst 17019 17020 17000 17141 17145
+ 16818 282
+ 845 17147
= 1 17018
+ 845 282
+ 17150 16818
+ 10309 599
+ 17152 17032
= 17153 1
+ 282 16818
+ 845 17155
+ 599 17032
+ 10309 17157
+ 10309 1
= 17158 17159
spec 10119 16818 10120
refl 17156
law 17162
subst 17160 17155 17147 17161 17163
+ 17152 1
+ 10309 1530
= 17165 17166
+ 10312 5
+ 17168 1
+ 10312 8
= 17169 17170
all 17171
spec 23 845 3244
spec 17172 282 17173
spec 17167 16818 17174
subst 17154 17156 17148 17164 17175
+ 17150 11845
+ 17152 15766
= 17178 17165
refl 17177
law 17180
subst 17179 11845 16818 17071 17181
= 17017 1
+ 282 845
spec 10119 845 10120
= 17017 1530
spec 17069 5 17070
refl 15293
law 17188
subst 17186 11860 845 17187 17189
subst 17183 17184 17150 17185 17190
subst 17142 15293 17150 17191 17144
subst 17019 17177 17151 17182 17192
subst 17019 17151 17148 17176 17193
subst 17149 17016 17148 17194 17144
+ 17147 845
+ 17032 599
+ 17197 10309
= 17198 1
+ 16818 17150
+ 17032 17159
+ 17032 1
+ 10309 17202
= 17201 17203
* 142 810
+ 17205 8
+ 17205 1
+ 5 17207
= 17206 17208
all 17209
spec 34 16818 3244
spec 17210 845 17211
spec 17204 282 17212
+ 16818 17184
+ 599 10309
+ 17032 17215
= 17216 17202
refl 17214
law 17218
subst 17217 17184 17150 17185 17219
+ 17197 1
+ 17032 1530
= 17221 17222
+ 17205 5
+ 17224 1
= 17225 17206
all 17226
spec 23 16818 3244
spec 17227 282 17228
spec 17223 845 17229
subst 17199 17214 17200 17220 17230
subst 17199 17200 17148 17213 17231
+ 17147 11860
+ 17197 17008
= 17234 17221
refl 17233
law 17236
subst 17235 11860 845 17187 17237
+ 1 17008
= 17014 17239
= 17013 1
= 17013 1530
refl 17011
law 17243
subst 17242 11845 16818 17071 17244
subst 17241 17155 17147 17161 17245
refl 17012
law 17247
subst 17240 17011 17147 17246 17248
subst 17015 17233 17196 17238 17249
subst 17015 17196 17148 17232 17250
subst 17015 17148 17016 17195 17251
subst 17015 17016 17000 17146 17252
= 17009 17239
refl 17005
law 17255
subst 17254 17004 17011 3244 17256
subst 17010 17012 17000 17253 17257
+ 16748 599
+ 845 17259
= 1 17009
+ 17259 845
* 142 777
+ 17263 606
+ 17264 10309
= 17265 1
+ 845 599
+ 16748 17267
+ 17263 17159
+ 17263 1
+ 10309 17270
= 17269 17271
* 282 810
+ 17273 8
+ 17273 1
+ 5 17275
= 17274 17276
all 17277
spec 34 16748 3244
spec 17278 845 17279
spec 17272 599 17280
+ 599 845
+ 16748 17282
+ 606 10309
+ 17263 17284
= 17285 17270
+ 1 606
= 2187 17287
spec 15 599 3244
spec 17288 845 17289
refl 17283
law 17291
subst 17286 17282 17267 17290 17292
+ 17264 1
+ 17263 2187
= 17294 17295
+ 17273 5
+ 17297 1
= 17298 17274
all 17299
spec 23 16748 3244
spec 17300 599 17301
spec 17296 845 17302
subst 17266 17283 17268 17293 17303
subst 17266 17268 17260 17281 17304
+ 17259 11860
+ 17264 17008
= 17307 17294
refl 17306
law 17309
subst 17308 11860 845 17187 17310
= 17007 1
+ 599 16748
spec 17288 16748 17289
= 17007 2187
spec 17069 127 17070
refl 17004
law 17317
subst 17315 16689 16748 17316 17318
subst 17312 17313 17259 17314 17319
subst 17254 17004 17259 17320 17256
subst 17010 17306 17262 17311 17321
subst 17010 17262 17260 17305 17322
subst 17261 17005 17260 17323 17256
+ 845 16748
+ 599 17325
+ 10309 17263
+ 606 17327
= 17328 1
+ 845 17313
+ 606 17263
+ 10309 17331
= 17332 17159
refl 17330
law 17334
subst 17333 17313 17259 17314 17335
+ 606 17159
+ 10309 2187
= 17337 17338
+ 777 8
+ 5 4111
= 17340 17341
all 17342
spec 34 599 3244
spec 17343 845 17344
spec 17339 16748 17345
subst 17329 17330 17260 17336 17346
= 16991 2187
= 16990 1
* 606 17060
* 777 5318
= 17351 1
+ 11860 16689
+ 17008 17006
= 17354 1
+ 845 16689
+ 10309 17006
= 17357 17159
refl 17356
law 17359
subst 17358 16689 16748 17316 17360
+ 1 17006
= 17354 17362
refl 17353
law 17364
subst 17363 11860 845 17187 17365
subst 17355 17356 17325 17361 17366
* 777 25
+ 17008 4157
= 17368 17369
spec 17088 5 17089
spec 17370 127 17371
subst 17352 17353 17325 17367 17372
= 16990 4157
spec 6762 5 6763
refl 16997
law 17376
subst 17374 150 17060 17375 17377
subst 17349 17350 17325 17373 17378
refl 16998
law 17380
subst 17348 16997 17325 17379 17381
subst 17003 17326 17260 17347 17382
subst 17003 17260 17005 17324 17383
subst 17003 17005 17000 17258 17384
mp 17001 17002 17385
intro 17386
mp 16995 16996 17387
intro 17388
mp 16989 3244 17389
intro 17390
gen 17391
mp 16659 3244 17392
intro 17393
dne 17394
mp 16980 3244 17395
intro 17396
gen 17397
mp 16662 3244 17398
intro 17399
dne 17400
mp 16972 3244 17401
intro 17402
gen 17403
mp 1844 3244 17404
intro 17405
dne 17406
mp 16965 3244 17407
intro 17408
gen 17409
mp 1847 3244 17410
intro 17411
dne 17412
intro 17413
intro 17414
gen 17415
gen 17416
gen 17417
gen 17418
mp 1870 16958 17419
intro 17420
+ 127 161
= 1490 17422
imp 17423 89
all 17424
imp 17425 89
= 1490 161
imp 17427 89
all 17428
imp 17429 89
+ 142 5
= 1346 17431
imp 17432 89
all 17433
imp 17434 89
imp 17435 4284
imp 1350 17436
= 1581 18
imp 17438 89
all 17439
imp 17440 89
imp 17441 4602
imp 1624 17442
all 17443
spec 1825 127 3244
spec 17444 17 17445
spec 17437 163 17446
= 163 163
spec 17428 5 3244
refl 163
law 17450
mp 17448 17449 17451
intro 17452
mp 17430 17447 17453
= 341 1827
spec 17424 1 3244
= 1 17422
refl 1827
law 17458
subst 17457 1827 1828 3244 17459
+ 0 1871
= 1 17461
= 17461 1
+ 0 1121
spec 3 1121 3244
= 17461 2
refl 1828
law 17467
subst 17466 341 1121 6841 17468
subst 17463 17464 1121 17465 17469
subst 17462 1828 1121 17470 17468
subst 11582 1121 1828 17471 6841
subst 11582 1828 1827 17460 17472
mp 17455 17456 17473
intro 17474
mp 17426 17454 17475
mp 1897 3244 17476
intro 17477
gen 17478
mp 1831 3244 17479
intro 17480
dne 17481
mp 345 3244 17482
intro 17483
gen 17484
mp 1834 3244 17485
intro 17486
dne 17487
intro 17488
gen 17489
gen 17490
mp 1838 17421 17491
intro 17492
+ 5 17
= 341 17494
imp 17495 89
all 17496
imp 17497 89
= 1490 17
imp 17499 89
all 17500
imp 17501 89
= 1490 18
imp 17503 89
all 17504
imp 17505 89
imp 17506 1494
imp 17502 17507
= 1346 18
imp 17509 89
all 17510
imp 17511 89
imp 17512 1350
imp 1454 17513
all 17514
spec 1820 17 3244
spec 17515 1 17516
spec 17508 5 17517
mp 997 17518 3244
spec 15563 1 15564
subst 1494 8 13 17520 3244
mp 17498 17519 17521
intro 17522
intro 17523
gen 17524
gen 17525
gen 17526
mp 1826 17493 17527
intro 17528
= 1490 2286
imp 17530 89
all 17531
= 1346 127
imp 17533 89
all 17534
imp 17535 89
+ 5247 1
= 17537 142
imp 17538 89
all 17539
imp 17540 89
spec 102 142 3244
subst 1624 0 17 8699 17542
intro 17543
= 128 0
imp 17545 89
all 17546
imp 17547 89
spec 1728 17 3244
+ 0 142
= 5334 17550
imp 17551 89
all 17552
imp 17553 89
+ 17431 1
+ 0 5
= 17555 17556
imp 17557 89
all 17558
imp 17559 89
= 143 0
imp 17561 89
all 17562
imp 17563 89
imp 17560 17564
+ 562 1
= 17566 18
imp 17567 89
all 17568
imp 17569 89
= 1407 17
imp 17571 89
all 17572
imp 17573 89
imp 17570 17574
all 17575
spec 181 17 3244
spec 17576 0 17577
spec 17565 127 17578
= 17537 17550
imp 17580 89
all 17581
imp 17582 89
= 5348 12837
imp 17584 89
all 17585
imp 17586 89
+ 12837 1
= 17588 5
imp 17589 89
all 17590
imp 17591 89
imp 17592 5352
imp 17587 17593
+ 0 127
+ 282 599
+ 17596 1
= 17597 17
imp 17598 89
all 17599
imp 17600 89
= 17597 5
imp 17602 89
all 17603
imp 17604 89
imp 123 17605
imp 17601 17606
all 17607
spec 140 5368 3244
spec 17608 2286 17609
spec 17594 17595 17610
mp 5338 17611 6768
= 143 17550
imp 17613 89
all 17614
imp 17615 89
= 17588 282
imp 17617 89
all 17618
imp 17619 89
imp 7359 17592
imp 17620 17621
+ 599 282
+ 17623 1
= 17624 17
imp 17625 89
all 17626
imp 17627 89
= 17624 5
imp 17629 89
all 17630
imp 17631 89
imp 123 17632
imp 17628 17633
all 17634
spec 140 2286 3244
spec 17635 127 17636
spec 17622 17595 17637
mp 17541 17638 3244
= 127 17595
imp 5113 7359
spec 125 127 3244
spec 17641 17595 17642
= 1 17550
spec 3 127 3244
refl 17595
law 17646
subst 17644 17595 127 17645 17647
mp 17640 17643 17648
mp 17616 17639 17649
mp 17583 17612 17650
mp 17554 17579 17651
mp 17548 17549 17652
mp 1296 17544 17653
intro 17654
= 15704 142
imp 17656 89
all 17657
imp 17658 89
= 17537 1839
imp 17660 89
all 17661
imp 17662 89
= 17588 8919
imp 17664 89
all 17665
imp 17666 89
= 8920 5
imp 17668 89
all 17669
imp 17670 89
imp 17671 17592
imp 17667 17672
spec 17635 1490 17636
spec 17673 127 17674
= 2286 1490
= 5247 1
imp 17677 17592
spec 125 2286 3244
spec 17678 1490 17679
= 1 1839
refl 1490
law 17682
subst 17681 1490 2286 3244 17683
mp 17676 17680 17684
mp 17663 17675 17685
= 8813 142
imp 17687 89
all 17688
imp 17689 89
= 15704 8812
imp 17691 89
all 17692
imp 17693 89
= 8920 11836
imp 17695 89
all 17696
imp 17697 89
+ 11836 1
= 17699 5
imp 17700 89
all 17701
imp 17702 89
imp 17703 17671
imp 17698 17704
+ 16689 1
= 17706 17
imp 17707 89
all 17708
imp 17709 89
= 17706 5
imp 17711 89
all 17712
imp 17713 89
imp 123 17714
imp 17710 17715
all 17716
spec 140 1490 3244
spec 17717 1871 17718
spec 17705 127 17719
= 1530 599
imp 17721 89
all 17722
imp 17723 89
= 8920 6802
imp 17725 89
all 17726
imp 17727 89
imp 123 17728
imp 17724 17729
= 2187 606
imp 17731 89
all 17732
imp 17733 89
+ 11845 1
= 17735 11860
imp 17736 89
all 17737
imp 17738 89
imp 123 17739
imp 17734 17740
all 17741
= 4111 127
imp 17743 89
all 17744
imp 17745 89
+ 17008 1
= 17747 163
imp 17748 89
all 17749
imp 17750 89
imp 123 17751
imp 17746 17752
all 17753
all 17754
spec 172 142 3244
spec 17755 142 17756
spec 17742 1 17757
spec 17730 5 17758
spec 107 142 3244
mp 8907 17759 17760
imp 375 367
spec 221 5 3244
spec 17762 1 17763
mp 215 17764 3244
mp 219 17761 17765
mp 17694 17720 17766
= 1871 127
= 8812 1
imp 17769 17703
spec 125 1871 3244
spec 17770 127 17771
mp 17768 17772 3244
mp 17690 17767 17773
mp 17659 17686 17774
mp 17541 17655 17775
mp 17536 3244 17776
intro 17777
= 1581 142
imp 17779 89
all 17780
imp 17781 89
spec 17780 1 3244
= 15274 5247
+ 1 6802
= 17785 6761
= 6802 142
imp 17786 17787
+ 1 11845
= 17789 13
= 11845 5
imp 17790 17791
all 17792
spec 46 1346 3244
spec 17793 127 17794
spec 17788 142 17795
= 16360 1
+ 8812 1346
+ 11836 6802
= 17799 1
* 282 25
* 599 150
= 17802 1
= 17802 1581
refl 17801
law 17805
subst 17804 25 5 3244 17806
subst 17803 1839 5247 3244 17807
= 1 17802
* 599 128
+ 11836 1581
= 17810 17811
* 606 8
+ 11860 2232
= 17813 17814
all 17815
spec 74 282 3244
spec 17816 17 17817
spec 17812 1 17818
subst 17809 17801 17798 17819 17806
subst 17800 17801 5247 17808 17820
= 16360 17785
= 1 11836
refl 8812
law 17824
subst 17823 8812 142 3244 17825
refl 15274
law 17827
subst 17822 142 8812 17826 17828
subst 17797 17798 5247 17821 17829
mp 17784 17796 17830
mp 17533 17783 17831
intro 17832
mp 17782 3244 17833
intro 17834
gen 17835
mp 122 3244 17836
intro 17837
dne 17838
mp 17536 3244 17839
intro 17840
mp 215 17778 17841
intro 17842
dne 17843
mp 17536 3244 17844
intro 17845
gen 17846
mp 17532 3244 17847
intro 17848
dne 17849
mp 17502 3244 17850
intro 17851
gen 17852
mp 344 3244 17853
intro 17854
dne 17855
intro 17856
intro 17857
gen 17858
gen 17859
gen 17860
mp 1821 17529 17861
intro 17862
mp 1796 3244 3244
intro 17864
intro 17865
mp 1798 3244 17866
intro 17867
dne 17868
mp 1795 17869 3774
intro 17870
dne 17871
mp 371 3244 17872
mp 1798 3244 6948
intro 17874
dne 17875
mp 503 3244 17876
imp 584 503
imp 455 17878
all 17879
imp 17880 89
imp 3210 17881
imp 17882 89
imp 17883 89
imp 14601 17884
mp 17883 3244 3244
intro 17886
intro 17887
mp 17885 3244 17888
intro 17889
dne 17890
mp 17880 3244 3244
intro 17892
intro 17893
mp 17882 17891 17894
intro 17895
dne 17896
spec 17879 1 17897
mp 584 17898 3244
mp 503 17899 3244
intro 17900
intro 17901
gen 17902
mp 1802 17877 17903
intro 17904
mp 1805 17873 17905
intro 17906
intro 17907
gen 17908
gen 17909
gen 17910
mp 1812 17863 17911
intro 17912
imp 1767 89
all 17914
imp 17915 89
imp 15491 89
all 17917
imp 17918 89
spec 17917 1 3244
imp 1938 15491
imp 1979 15516
all 17922
imp 15609 15542
all 17924
all 17925
spec 1771 127 3244
spec 17926 17 17927
spec 17923 5 17928
spec 17921 1 17929
mp 1744 17930 3244
mp 1767 17920 17931
intro 17932
mp 17919 3244 17933
intro 17934
gen 17935
mp 1746 3244 17936
intro 17937
dne 17938
mp 17916 3244 17939
intro 17940
gen 17941
mp 1749 16159 17942
intro 17943
dne 17944
mp 1788 3244 17945
intro 17946
= 5 5
imp 206 17948
+ 59 17
= 17950 17
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 201 17955
imp 17956 89
imp 332 17957
imp 17958 89
imp 17949 17959
imp 17960 89
spec 1786 5 3244
intro 6969
mp 17949 3244 17963
mp 17958 17964 16217
intro 17965
mp 17961 17962 17966
intro 17967
mp 1788 3244 17968
intro 17969
mp 207 17947 17970
intro 17971
dne 17972
gen 17973
gen 17974
mp 1790 17913 17975
intro 17976
mp 1755 3244 16250
mp 510 3244 16244
spec 1758 5 3244
mp 1743 3244 15624
intro 17981
dne 17982
mp 1741 17980 17983
intro 17984
mp 1760 17979 17985
intro 17986
intro 17987
mp 1764 17978 17988
intro 17989
intro 17990
gen 17991
gen 17992
gen 17993
gen 17994
mp 1772 17977 17995
intro 17996
spec 425 1 3244
mp 332 17998 3244
imp 15405 89
all 18000
imp 18001 89
imp 15418 89
all 18003
imp 18004 89
subst 1026 5 208 3244 6969
+ 15967 5
= 18007 142
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 4719 18012
imp 18013 89
imp 18014 89
all 18015
spec 403 1 3244
spec 402 17 18017
+ 4520 1
= 18019 282
imp 18020 89
imp 15053 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
= 7 650
imp 18030 89
all 18031
imp 18032 89
+ 655 1
= 18034 599
imp 18035 89
imp 18033 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
spec 18042 1 3244
imp 673 18009
imp 18046 89
spec 18024 5 3244
mp 673 3244 3244
mp 18008 18049 3244
intro 18050
mp 18047 18048 18051
intro 18052
mp 18026 18045 18053
intro 18054
mp 18044 3244 18055
intro 18056
gen 18057
mp 18010 3244 18058
intro 18059
dne 18060
intro 18061
mp 18011 3244 3244
intro 18063
intro 18064
mp 18013 3244 18065
intro 18066
dne 18067
mp 18011 18062 18068
intro 18069
mp 4719 3244 3244
intro 18071
intro 18072
mp 18013 3244 18073
intro 18074
dne 18075
mp 4719 18070 18076
intro 18077
mp 18014 18078 3244
mp 18029 3244 18079
intro 18080
gen 18081
mp 18016 18018 18082
intro 18083
dne 18084
subst 18005 208 5 18006 18085
mp 18002 3244 18086
intro 18087
gen 18088
mp 211 17999 18089
intro 18090
dne 18091
intro 18092
gen 18093
gen 18094
mp 1753 17997 18095
intro 18096
mp 102 3244 14903
mp 92 3244 8115
gen 11500
mp 1732 18099 18100
intro 18101
mp 1735 18098 18102
intro 18103
gen 18104
mp 1739 18097 18105
intro 18106
spec 229 1 3244
spec 228 0 18108
mp 1727 18109 3244
mp 112 18110 3721
intro 18111
gen 18112
mp 1729 18107 18113
intro 18114
imp 2264 2226
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 18120 2240
imp 18121 89
imp 18122 89
imp 2390 18123
imp 18124 89
imp 18125 89
imp 2249 18126
imp 18127 89
imp 5387 2392
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 2400
imp 18134 89
imp 18135 89
imp 7506 18136
imp 18137 89
imp 18138 89
imp 5372 18139
imp 18140 89
= 17 142
imp 18141 18142
imp 18128 18143
imp 6349 14174
imp 18145 89
imp 18146 89
all 18147
imp 18148 89
= 4157 127
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
imp 3365 18154
imp 4156 18155
imp 18156 89
imp 18149 18157
imp 18158 89
imp 18159 89
imp 3872 18160
imp 18161 89
imp 18162 89
imp 6333 18163
imp 18164 89
imp 7584 1637
imp 18165 18166
all 18167
imp 7661 15709
imp 12919 18169
all 18170
all 18171
spec 7711 5 7740
spec 18172 1 18173
spec 18168 127 18174
spec 18144 17 18175
mp 1636 18176 3244
mp 1597 18177 3244
mp 15454 3244 18178
intro 18179
gen 18180
mp 1716 3244 18181
intro 18182
dne 18183
intro 18184
gen 18185
intro 18186
gen 18187
gen 18188
gen 18189
gen 18190
mp 1724 18115 18191
intro 18192
mp 1710 3244 3741
intro 18194
dne 18195
mp 1034 18196 3244
mp 206 3244 18197
intro 18198
imp 1287 1685
imp 18200 89
imp 18201 89
all 18202
imp 18203 89
imp 1691 1495
imp 1489 18205
imp 18206 89
imp 18204 18207
imp 18208 89
imp 18209 89
imp 1683 18210
imp 18211 89
imp 18212 89
imp 1478 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18218 206
spec 1707 5 3244
spec 18219 1 18220
mp 1709 3244 3244
intro 18222
intro 18223
mp 1710 3244 18224
intro 18225
dne 18226
mp 1032 18227 3244
mp 1705 18221 18228
mp 206 3244 18229
intro 18230
mp 1034 18199 18231
intro 18232
dne 18233
intro 18234
gen 18235
gen 18236
mp 1714 18193 18237
intro 18238
imp 8167 89
imp 1672 89
spec 1653 1 3244
spec 1652 51 18242
spec 125 1 3244
spec 124 51 18244
spec 1673 1 3244
mp 1672 18246 3244
mp 1024 18245 18247
mp 8167 3244 18248
intro 18249
mp 18241 18243 18250
mp 1707 3244 18251
intro 18252
spec 1680 1 3244
spec 1679 51 18254
mp 8167 18255 3244
mp 1707 3244 18256
intro 18257
mp 18240 18253 18258
intro 18259
dne 18260
gen 18261
mp 1708 18239 18262
intro 18263
imp 2898 1412
imp 1636 1598
all 18266
imp 7318 2412
all 18268
all 18269
spec 1528 127 3244
spec 18270 17 18271
spec 18267 5 18272
spec 18265 1 18273
mp 1506 18274 3244
mp 1477 18275 3244
mp 928 3244 18276
intro 18277
gen 18278
mp 1648 3244 18279
intro 18280
dne 18281
intro 18282
gen 18283
intro 18284
gen 18285
gen 18286
mp 1681 18264 18287
intro 18288
spec 1667 1 3244
spec 1666 51 18290
mp 1672 18291 3244
mp 97 18292 6971
intro 18293
gen 18294
mp 1674 18289 18295
intro 18296
imp 367 1980
imp 136 18298
spec 229 5 3244
spec 18299 1 18300
imp 207 136
imp 997 18302
spec 1657 5 3244
spec 18303 1 18304
mp 1045 18305 3244
mp 207 18306 3244
mp 123 18301 18307
mp 2367 9742 3244
mp 219 18308 18309
mp 119 3244 18310
intro 18311
subst 119 0 5 9728 3244
intro 18313
= 48 17
imp 18315 89
all 18316
imp 18317 89
spec 1663 5 3244
subst 503 1 0 3244 3244
mp 18318 18319 18320
mp 928 18314 18321
subst 2641 1 5 18322 3548
mp 119 3244 18323
intro 18324
mp 207 18312 18325
intro 18326
dne 18327
mp 119 3244 18328
intro 18329
subst 1980 0 1 3549 3244
intro 18331
mp 206 18332 9796
mp 119 3244 18333
intro 18334
mp 2367 18330 18335
intro 18336
dne 18337
intro 18338
intro 18339
gen 18340
gen 18341
mp 1668 18297 18342
intro 18343
spec 49 1 3244
= 1 15640
refl 48
law 18347
subst 18346 48 5 3244 18348
subst 1980 48 0 18345 18349
mp 928 3244 18350
intro 18351
gen 18352
mp 1661 3244 18353
intro 18354
dne 18355
intro 18356
gen 18357
mp 1664 18344 18358
intro 18359
= 15398 17
imp 18361 89
all 18362
imp 18363 89
= 128 163
imp 18365 89
all 18366
imp 18367 89
= 143 161
imp 18369 89
all 18370
imp 18371 89
= 162 5
imp 18373 89
all 18374
imp 18375 89
imp 18376 722
imp 18372 18377
imp 123 7359
imp 17574 18379
all 18380
spec 140 17 3244
spec 18381 70 18382
spec 18378 5 18383
= 143 1871
imp 18385 89
all 18386
imp 18387 89
imp 332 18388
spec 362 17 3244
spec 18389 1 18390
mp 332 18391 8022
mp 18368 18384 18392
imp 5114 18376
spec 125 70 3244
spec 18394 5 18395
mp 1042 18396 3244
mp 18364 18393 18397
intro 18398
subst 1980 70 0 5119 16623
mp 928 3244 18400
intro 18401
mp 207 18399 18402
mp 132 3244 18403
intro 18404
gen 18405
mp 1044 3244 18406
intro 18407
dne 18408
intro 18409
intro 18410
gen 18411
gen 18412
mp 1658 18360 18413
intro 18414
= 1121 127
imp 18416 89
imp 11437 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 1897 89
imp 1297 18423
imp 1489 18424
imp 18425 89
imp 18422 18426
imp 18427 89
imp 18428 89
imp 11308 18429
imp 18430 89
imp 18431 89
imp 11425 18432
imp 18433 89
imp 1411 930
imp 1413 930
imp 10002 2518
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 2890
imp 18442 89
imp 18443 89
imp 18436 18444
imp 18445 89
imp 18446 89
imp 18435 18447
imp 18448 89
imp 18449 1296
imp 1466 18450
imp 2426 2392
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18456 2400
imp 18457 89
imp 18458 89
imp 3268 18459
imp 18460 89
imp 18461 89
imp 2412 18462
imp 18463 89
imp 18464 15709
imp 7529 18465
all 18466
all 18467
all 18168
all 18469
imp 5558 1570
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 1580 7637
imp 4233 18476
imp 18477 89
imp 18475 18478
imp 18479 89
imp 18480 89
imp 1537 18481
imp 18482 89
imp 18483 89
imp 5542 18484
imp 18485 89
imp 4224 1615
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 1580 4239
imp 4233 18492
imp 18493 89
imp 18491 18494
imp 18495 89
imp 18496 89
imp 1599 18497
imp 18498 89
imp 18499 89
imp 4193 18500
imp 18501 89
imp 18502 1637
imp 18486 18503
all 18504
all 18505
all 18506
all 18507
spec 1644 127 3244
spec 18508 17 18509
spec 18470 5 18510
spec 18468 1 18511
spec 1640 0 18512
spec 18451 17 18513
mp 1506 18514 3244
mp 11425 3244 11337
mp 11308 3244 11337
imp 4502 306
imp 18518 89
imp 18519 89
imp 262 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
= 5046 17
imp 18529 89
imp 18528 18530
imp 18531 89
spec 18420 51 3244
spec 317 127 3244
mp 18528 3244 18534
spec 56 17 3244
mp 18529 18535 18536
intro 18537
mp 18532 18533 18538
intro 18539
mp 18422 3244 18540
mp 18425 18541 11500
intro 18542
mp 18428 18517 18543
intro 18544
mp 18431 18516 18545
intro 18546
mp 18434 18515 18547
mp 928 3244 18548
intro 18549
gen 18550
mp 1648 3244 18551
intro 18552
dne 18553
intro 18554
gen 18555
intro 18556
gen 18557
gen 18558
mp 1654 18415 18559
intro 18560
imp 1534 89
= 8 282
imp 18563 89
all 18564
imp 18565 89
imp 18566 5113
imp 7359 18567
spec 229 127 3244
spec 18568 5 18569
imp 1568 2073
all 18571
imp 18572 1392
imp 1392 18572
imp 18574 89
imp 18573 18575
imp 1613 1614
all 18577
imp 2264 2391
all 18579
imp 5387 2459
all 18581
imp 18582 7774
imp 7774 18582
imp 18584 89
imp 18583 18585
imp 18586 89
imp 2274 18587
imp 18580 18588
imp 2186 18589
imp 2173 18590
imp 4147 3358
all 18592
imp 7548 2177
all 18594
imp 18595 7791
imp 7791 18595
imp 18597 89
imp 18596 18598
imp 18599 89
imp 4162 18600
imp 18593 18601
imp 3365 18602
imp 4156 18603
all 18604
imp 7625 584
all 18606
imp 18607 5272
imp 5272 18607
imp 18609 89
imp 18608 18610
imp 18611 89
imp 4239 18612
imp 7832 18613
imp 1297 18614
imp 4233 18615
all 18616
all 18617
imp 5786 1343
all 18619
imp 5688 584
all 18621
imp 18622 1392
imp 1392 18622
imp 18624 89
imp 18623 18625
imp 18626 89
imp 5707 18627
imp 18620 18628
imp 1297 18629
imp 5700 18630
all 18631
all 18632
all 18633
spec 1405 282 3244
spec 18634 127 18635
spec 18618 142 18636
spec 18605 5 18637
spec 18591 1 18638
= 2187 5
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18644 15726
spec 646 282 3244
spec 18645 51 18646
mp 18562 18647 3244
mp 1579 18639 18648
mp 1580 18649 3244
imp 2408 18580
imp 7584 18593
all 18652
imp 4250 7832
all 18654
all 18655
spec 1511 282 3244
spec 18656 142 18657
spec 18653 5 18658
spec 18651 1 18659
mp 1636 18660 3244
mp 18578 18650 18661
imp 2408 2399
imp 7584 4356
all 18664
imp 4250 4241
all 18666
all 18667
spec 1516 282 3244
spec 18668 142 18669
spec 18665 5 18670
spec 18663 1 18671
mp 1636 18672 3244
mp 1579 18673 18648
mp 1580 18674 3244
mp 1625 18662 18675
mp 18573 3244 3244
intro 18677
intro 18678
mp 18576 18676 18679
intro 18680
dne 18681
imp 18141 18582
imp 4147 2177
all 18684
imp 7584 18685
all 18686
imp 4224 584
all 18688
imp 4250 18689
all 18690
all 18691
spec 1523 282 3244
spec 18692 142 18693
spec 18687 127 18694
spec 18683 17 18695
mp 1597 18696 3244
mp 18572 18682 18697
mp 1392 18570 18698
imp 1613 2073
all 18700
imp 18701 14956
imp 14956 18701
imp 18703 89
imp 18702 18704
imp 1568 1569
all 18706
imp 5387 2391
all 18708
imp 2264 2459
all 18710
imp 18711 15939
imp 15939 18711
imp 18713 89
imp 18712 18714
imp 18715 89
imp 2274 18716
imp 18709 18717
imp 2186 18718
imp 2173 18719
imp 6349 2177
all 18721
imp 18722 1392
imp 1392 18722
imp 18724 89
imp 18723 18725
imp 18726 89
imp 4162 18727
imp 18593 18728
imp 3365 18729
imp 4156 18730
all 18731
imp 6420 584
all 18733
imp 18734 17574
imp 17574 18734
imp 18736 89
imp 18735 18737
imp 18738 89
imp 4239 18739
imp 7832 18740
imp 1297 18741
imp 4233 18742
all 18743
all 18744
spec 18634 5 18635
spec 18745 142 18746
spec 18732 127 18747
spec 18720 17 18748
mp 1579 18749 18648
mp 1580 18750 3244
imp 18141 18709
spec 18653 127 18658
spec 18752 17 18753
mp 1597 18754 3244
mp 18707 18751 18755
imp 18141 2399
spec 18665 127 18670
spec 18757 17 18758
mp 1597 18759 3244
mp 1579 18760 18648
mp 1580 18761 3244
mp 1586 18756 18762
mp 18702 3244 3244
intro 18764
intro 18765
mp 18705 18763 18766
intro 18767
dne 18768
imp 2408 18711
spec 18687 5 18694
spec 18770 1 18771
mp 1636 18772 3244
mp 18701 18769 18773
mp 14956 18699 18774
mp 1637 3244 18775
intro 18776
imp 930 1296
imp 2264 983
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 18783 10894
imp 18784 89
imp 18785 89
imp 18778 18786
imp 18787 89
imp 18788 89
imp 2249 18789
imp 18790 89
imp 18791 1296
imp 4147 983
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 993 4162
imp 4156 18798
imp 18799 89
imp 18797 18800
imp 18801 89
imp 18802 89
imp 931 18803
imp 18804 89
imp 18805 89
imp 4116 18806
imp 18807 89
imp 18808 928
all 18809
spec 1012 282 3244
spec 18810 5 18811
spec 18792 1 18812
imp 206 1296
= 1442 5
imp 18815 89
imp 2264 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
imp 207 2237
imp 2173 18822
imp 18823 89
imp 18821 18824
imp 18825 89
imp 18826 89
imp 18814 18827
imp 18828 89
imp 18829 89
imp 2249 18830
imp 18831 89
subst 18832 142 0 3244 3244
mp 10993 18813 18833
subst 1026 5 0 18834 6969
imp 930 1413
imp 14898 89
imp 1568 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 993 1586
imp 1579 18843
imp 18844 89
imp 18842 18845
imp 18846 89
imp 18847 89
imp 18836 18848
imp 18849 89
imp 18850 89
imp 1535 18851
imp 18852 89
imp 5387 983
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 18858 10894
imp 18859 89
imp 18860 89
imp 10862 18861
imp 18862 89
imp 18863 89
imp 5372 18864
imp 18865 89
imp 18866 1536
spec 18810 127 18811
spec 18867 17 18868
imp 206 1536
= 6823 5
imp 18871 89
imp 5387 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
= 2232 142
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
imp 207 18882
imp 2173 18883
imp 18884 89
imp 18877 18885
imp 18886 89
imp 18887 89
imp 18870 18888
imp 18889 89
imp 18890 89
imp 5372 18891
imp 18892 89
subst 18893 142 0 3244 3244
mp 18853 18869 18894
subst 5113 0 5 18835 18895
mp 1637 3244 18896
intro 18897
mp 1580 18777 18898
intro 18899
dne 18900
mp 1637 3244 18901
intro 18902
imp 2408 2249
imp 7584 4116
all 18905
imp 4250 4193
all 18907
all 18908
spec 1528 282 3244
spec 18909 142 18910
spec 18906 5 18911
spec 18904 1 18912
mp 1636 18913 3244
mp 1534 18914 3244
subst 1026 5 0 18915 6969
imp 18141 5372
spec 18906 127 18911
spec 18917 17 18918
mp 1597 18919 3244
mp 1534 18920 3244
subst 5113 0 5 18916 18921
mp 1637 3244 18922
intro 18923
mp 18562 18903 18924
intro 18925
dne 18926
intro 18927
intro 18928
gen 18929
gen 18930
gen 18931
gen 18932
gen 18933
gen 18934
mp 1645 18561 18935
intro 18936
mp 1477 3244 3244
intro 18938
mp 1497 3244 3244
intro 18940
intro 18941
mp 1499 3244 18942
intro 18943
dne 18944
mp 1497 18939 18945
intro 18946
mp 1485 3244 3244
intro 18948
intro 18949
mp 1499 3244 18950
intro 18951
dne 18952
mp 1485 18947 18953
intro 18954
mp 1500 3244 3244
intro 18956
intro 18957
mp 1502 3244 18958
intro 18959
dne 18960
mp 1500 18955 18961
intro 18962
mp 1502 3244 11970
intro 18964
dne 18965
mp 1479 18963 18966
intro 18967
mp 1503 3244 3244
intro 18969
intro 18970
mp 1505 3244 18971
intro 18972
dne 18973
mp 1503 18968 18974
intro 18975
mp 1478 3244 3244
intro 18977
intro 18978
mp 1505 3244 18979
intro 18980
dne 18981
mp 1478 18976 18982
intro 18983
mp 1506 18984 3244
intro 18985
intro 18986
gen 18987
gen 18988
gen 18989
gen 18990
mp 1529 18937 18991
intro 18992
spec 582 5 3244
imp 1441 1443
imp 1597 18995
imp 5387 2226
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 2240
imp 19002 89
imp 19003 89
imp 7506 19004
imp 19005 89
imp 19006 89
imp 5372 19007
imp 19008 89
imp 1568 1614
imp 19009 19010
all 19011
imp 4654 4593
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19017 12898
imp 19018 89
imp 19019 89
imp 3357 19020
imp 19021 89
imp 19022 89
imp 4640 19023
imp 19024 89
imp 2426 2391
imp 19025 19026
all 19027
all 19028
imp 4402 1444
imp 19030 89
imp 19031 89
all 19032
imp 19033 89
= 4234 17
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
imp 1450 19039
imp 4233 19040
imp 19041 89
imp 19034 19042
imp 19043 89
imp 19044 89
imp 1414 19045
imp 19046 89
imp 19047 89
imp 4388 19048
imp 19049 89
imp 19050 7802
all 19051
all 19052
all 19053
spec 1472 142 3244
spec 19054 127 19055
spec 19029 17 19056
spec 19012 5 19057
spec 18996 1 19058
mp 1466 19059 3244
mp 1287 19060 3244
mp 1343 18994 19061
intro 19062
intro 19063
gen 19064
intro 19065
gen 19066
gen 19067
gen 19068
gen 19069
mp 1524 18993 19070
intro 19071
mp 1489 3244 3244
mp 1297 19073 3244
intro 19074
mp 1497 19075 18945
intro 19076
mp 1485 19077 18953
intro 19078
mp 1500 19079 18961
intro 19080
mp 1479 19081 18966
intro 19082
mp 1503 19083 18974
intro 19084
mp 1478 19085 18982
intro 19086
mp 1506 19087 3244
intro 19088
intro 19089
intro 19090
gen 19091
gen 19092
gen 19093
gen 19094
mp 1517 19072 19095
intro 19096
intro 19061
gen 19098
intro 19099
gen 19100
gen 19101
gen 19102
gen 19103
mp 1512 19097 19104
intro 19105
= 8678 142
imp 1417 1262
imp 19108 89
imp 19109 89
imp 262 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 1557 10182
imp 19119 89
imp 19120 89
imp 262 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
imp 1568 119
imp 19129 19130
imp 5376 13871
imp 19132 89
imp 19133 89
imp 262 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
imp 5387 119
imp 19142 19143
all 19144
imp 4136 1145
imp 19146 89
imp 19147 89
imp 262 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 4147 119
imp 19156 19157
all 19158
all 19159
spec 1161 282 3244
spec 19160 127 19161
spec 19145 1 19162
spec 19131 5 19163
mp 1441 19164 3244
mp 19118 19165 3244
subst 1569 1 5 19166 3244
intro 19167
mp 1443 3244 3244
intro 19169
intro 19170
mp 1445 3244 19171
intro 19172
dne 19173
mp 1443 19168 19174
intro 19175
mp 1441 3244 3244
intro 19177
intro 19178
mp 1445 3244 19179
intro 19180
dne 19181
mp 1441 19176 19182
intro 19183
mp 1446 19184 3244
mp 19107 3244 19185
intro 19186
gen 19187
mp 1448 3244 19188
intro 19189
dne 19190
intro 19191
mp 1457 3244 3244
intro 19193
intro 19194
mp 1459 3244 19195
intro 19196
dne 19197
mp 1457 19192 19198
intro 19199
mp 1449 3244 3244
intro 19201
intro 19202
mp 1459 3244 19203
intro 19204
dne 19205
mp 1449 19200 19206
intro 19207
mp 1460 3244 3244
intro 19209
intro 19210
mp 1462 3244 19211
intro 19212
dne 19213
mp 1460 19208 19214
intro 19215
mp 1414 3244 3244
intro 19217
intro 19218
mp 1462 3244 19219
intro 19220
dne 19221
mp 1414 19216 19222
intro 19223
mp 1463 3244 3244
intro 19225
intro 19226
mp 1465 3244 19227
intro 19228
dne 19229
mp 1463 19224 19230
intro 19231
mp 1412 3244 3244
intro 19233
intro 19234
mp 1465 3244 19235
intro 19236
dne 19237
mp 1412 19232 19238
intro 19239
mp 1466 19240 3244
intro 19241
intro 19242
gen 19243
gen 19244
gen 19245
gen 19246
gen 19247
mp 1473 19106 19248
intro 19249
imp 1342 89
all 19251
imp 770 1554
all 19253
all 19254
imp 19255 864
imp 19256 89
imp 19257 89
imp 262 19258
imp 19259 89
imp 19260 89
all 19261
imp 19262 89
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
all 19267
imp 19268 89
spec 922 142 3244
spec 19269 5 19270
imp 4591 89
all 19272
imp 4441 89
all 19274
imp 19275 89
spec 922 282 3244
spec 19276 142 19277
= 16867 282
imp 19279 89
all 19280
imp 19281 89
= 16867 2093
imp 19283 89
all 19284
imp 19285 89
* 17032 1
= 19287 163
imp 19288 89
all 19289
imp 19290 89
imp 19291 4161
imp 1297 19292
* 161 1
= 19294 1871
imp 19295 89
all 19296
imp 19297 89
imp 19298 1045
imp 1450 19299
all 19300
spec 1306 5 3244
spec 19301 599 19302
spec 19293 17 19303
subst 2627 8678 142 3244 14901
subst 5086 8678 0 14899 19305
mp 1536 3244 19306
intro 19307
mp 2367 19304 19308
= 19287 5
imp 19310 89
all 19311
imp 19312 89
subst 19313 142 8678 19305 3244
mp 19286 19309 19314
mp 7517 3244 19315
intro 19316
= 16867 5
imp 19318 89
all 19319
imp 19320 89
= 19287 17
imp 19322 89
all 19323
imp 19324 89
imp 1045 19313
imp 19325 19326
* 17205 1
= 19328 17
imp 19329 89
all 19330
imp 19331 89
= 19328 5
imp 19333 89
all 19334
imp 19335 89
imp 1045 19336
imp 19332 19337
all 19338
spec 1049 1051 3244
spec 19339 1 19340
spec 19327 142 19341
s 17205
+ 19343 1
= 19344 10031
imp 19345 89
all 19346
imp 19347 89
+ 10036 17205
= 17 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19348 19354
imp 19355 89
imp 19356 89
imp 10028 19357
imp 19358 89
imp 19359 89
imp 262 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
= 649 599
imp 19369 89
all 19370
imp 19371 89
= 7099 606
imp 19373 89
all 19374
imp 19375 89
imp 11624 2210
all 19377
all 19378
* 282 1312
s 19380
+ 19381 1
= 19382 11630
imp 19383 89
all 19384
imp 19385 89
+ 11635 19380
= 17 19387
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
imp 19386 19392
imp 19393 89
imp 19394 89
imp 19379 19395
imp 19396 89
imp 19397 89
imp 262 19398
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 6282 19313
imp 19406 19407
imp 19376 19408
= 8455 777
imp 19410 89
all 19411
imp 19412 89
= 184 7598
imp 19414 89
all 19415
imp 19416 89
imp 19417 4133
all 19418
all 19419
s 4322
* 19421 5
s 19422
= 649 19423
imp 19424 89
all 19425
imp 19426 89
* 1 19423
+ 19428 142
= 17 19429
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 19427 19434
imp 19435 89
imp 19436 89
imp 19420 19437
imp 19438 89
imp 19439 89
imp 262 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 7817 1045
imp 19448 19449
imp 19413 19450
all 19451
s 1538
= 184 19453
imp 19454 89
all 19455
imp 19456 89
imp 19457 4210
all 19458
all 19459
s 6255
* 19461 5
s 19462
= 649 19463
imp 19464 89
all 19465
imp 19466 89
* 1 19463
+ 19468 142
= 17 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 19467 19474
imp 19475 89
imp 19476 89
imp 19460 19477
imp 19478 89
imp 19479 89
imp 262 19480
imp 19481 89
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
imp 4224 1045
imp 19488 19489
imp 12380 19490
all 19491
all 19492
imp 5733 1262
imp 19494 89
imp 19495 89
imp 262 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
imp 5786 1045
imp 19504 19505
imp 147 19506
all 19507
all 19508
all 19509
spec 1294 599 3244
spec 19510 386 19511
spec 19493 282 19512
spec 19452 1051 19513
spec 19409 1 19514
= 1530 142
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
spec 18645 127 18646
mp 19520 19521 3244
mp 19372 19515 19522
imp 3103 1262
imp 19524 89
imp 19525 89
imp 262 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
= 11754 11630
imp 19535 89
all 19536
imp 19537 89
+ 11635 11752
= 17 19539
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
imp 19538 19544
imp 19545 89
imp 19546 89
imp 19379 19547
imp 19548 89
imp 19549 89
imp 262 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 2224 19558
spec 11825 127 11826
spec 19559 5 19560
mp 19534 19561 3244
mp 19368 19523 19562
mp 4591 19563 3244
mp 19321 19342 19564
spec 7786 1 3244
mp 4591 19566 3244
mp 455 19565 19567
mp 19282 19317 19568
intro 19569
imp 2224 1569
spec 19571 5 3244
mp 19534 19572 3244
mp 19107 19570 19573
mp 89 3244 19574
intro 19575
gen 19576
mp 19273 19278 19577
intro 19578
dne 19579
mp 89 3244 19580
intro 19581
gen 19582
mp 19252 19271 19583
intro 19584
dne 19585
intro 19586
dne 19587
intro 19588
mp 1393 3244 19589
imp 3114 89
all 19591
spec 19276 17 19277
imp 1045 1494
imp 17502 19594
all 19595
spec 1049 5 3244
spec 19596 1 19597
spec 1047 142 19598
imp 4580 13871
imp 19600 89
imp 19601 89
imp 262 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
= 2187 282
imp 19611 89
all 19612
imp 19613 89
= 7099 6257
imp 19615 89
all 19616
imp 19617 89
+ 6262 282
= 17 19619
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
imp 19618 19624
imp 19625 89
imp 19626 89
imp 6254 19627
imp 19628 89
imp 19629 89
imp 262 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
all 19636
imp 19637 89
imp 2224 997
imp 19638 19639
imp 19614 19640
= 4111 599
imp 19642 89
all 19643
imp 19644 89
= 649 7600
imp 19646 89
all 19647
imp 19648 89
+ 7605 142
= 17 19650
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
imp 19649 19655
imp 19656 89
imp 19657 89
imp 7806 19658
imp 19659 89
imp 19660 89
imp 262 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 4349 1045
imp 19669 19670
imp 19645 19671
all 19672
= 4188 127
imp 19674 89
all 19675
imp 19676 89
= 184 4117
imp 19678 89
all 19679
imp 19680 89
imp 19681 4210
all 19682
all 19683
* 19453 5
s 19685
= 649 19686
imp 19687 89
all 19688
imp 19689 89
* 1 19686
+ 19691 142
= 17 19692
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
imp 19690 19697
imp 19698 89
imp 19699 89
imp 19684 19700
imp 19701 89
imp 19702 89
imp 262 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 19489
imp 19677 19712
all 19713
all 19714
spec 19510 282 19511
spec 19715 127 19716
spec 19673 5 19717
spec 19641 1 19718
mp 19519 19719 3244
mp 19610 19720 3244
mp 3114 19721 3244
mp 1045 19599 19722
spec 453 17 3244
spec 19571 1 3244
mp 3114 19725 3244
mp 1443 19724 19726
intro 19727
mp 455 19723 19728
mp 4557 3244 19729
intro 19730
gen 19731
mp 19592 19593 19732
intro 19733
dne 19734
intro 19735
gen 19736
intro 19737
mp 1394 19590 19738
intro 19739
intro 19740
intro 19741
intro 19742
intro 19743
gen 19744
gen 19745
gen 19746
gen 19747
gen 19748
mp 1406 19250 19749
intro 19750
spec 343 1 3244
= 142 208
imp 19753 89
all 19754
spec 213 127 3244
mp 1450 19756 3244
= 163 17
* 163 208
= 19759 235
* 161 208
* 127 208
= 19761 19762
= 161 127
imp 19763 19764
* 1201 208
= 19766 236
= 1201 5
imp 19767 19768
all 19769
spec 244 163 3244
spec 19770 17 19771
spec 19765 1 19772
= 19294 341
* 161 282
= 19775 1
* 2289 17
= 19777 1
= 1346 11257
spec 66 142 3244
spec 19779 17 19780
subst 19778 161 2088 19781 3244
= 1 19777
* 10107 17
= 19784 1
* 142 2083
= 19786 1
* 6817 142
spec 14032 142 14033
= 19775 11257
refl 6880
law 19791
subst 19790 163 6817 12159 19792
= 1 19775
* 142 70
= 19294 19795
spec 6852 5 6853
spec 19796 142 19797
subst 19794 6880 6871 19798 19792
subst 19787 6880 19788 19793 19799
subst 19787 19788 14000 19789 19800
* 142 8812
= 19802 1490
spec 19779 5 19780
refl 6897
law 19805
subst 19803 1871 6831 19804 19806
* 10107 1
* 142 1346
= 19808 19809
spec 6852 142 6853
spec 19810 5 19811
subst 19785 6897 6871 19807 19812
subst 19785 6871 14000 19801 19813
= 19777 1442
spec 19779 127 19780
refl 6804
law 19817
subst 19815 1965 6867 19816 19818
subst 19778 6868 14000 19814 19819
subst 19783 6804 14000 19820 19818
subst 19776 19788 14000 19789 19793
subst 19776 14000 6804 19821 19822
subst 19776 6804 2088 19782 19823
subst 19774 142 208 3244 19824
mp 19760 19773 19825
mp 19758 3244 19826
intro 19827
gen 19828
mp 19755 19757 19829
intro 19830
dne 19831
mp 1042 19752 19832
intro 19833
mp 345 3244 19834
intro 19835
gen 19836
mp 1301 3244 19837
intro 19838
dne 19839
intro 19840
intro 19841
gen 19842
gen 19843
gen 19844
mp 1307 19751 19845
intro 19846
spec 19276 1 19277
= 7099 1361
imp 19849 89
all 19850
imp 19851 89
+ 1366 282
= 17 19853
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
imp 19852 19858
imp 19859 89
imp 19860 89
imp 1557 19861
imp 19862 89
imp 19863 89
imp 262 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
all 19870
imp 19871 89
= 13827 1361
imp 19873 89
all 19874
imp 19875 89
+ 1366 11836
= 17 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 19876 19882
imp 19883 89
imp 19884 89
imp 1557 19885
imp 19886 89
imp 19887 89
imp 262 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
s 11898
+ 19897 1
= 19898 4324
imp 19899 89
all 19900
imp 19901 89
+ 4329 11898
= 17 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 19902 19908
imp 19909 89
imp 19910 89
imp 5376 19911
imp 19912 89
imp 19913 89
imp 262 19914
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 5387 11582
imp 19922 19923
imp 7537 10239
imp 19925 89
imp 19926 89
imp 262 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 7548 119
imp 19935 19936
all 19937
imp 4213 1145
imp 19939 89
imp 19940 89
imp 262 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
all 19947
imp 19948 89
imp 4224 119
imp 19949 19950
all 19951
all 19952
spec 1161 599 3244
spec 19953 142 19954
spec 19938 341 19955
spec 19924 17 19956
imp 598 2210
all 19958
all 19959
= 19898 4521
imp 19961 89
all 19962
imp 19963 89
+ 4526 11898
= 17 19965
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
imp 19964 19970
imp 19971 89
imp 19972 89
imp 19960 19973
imp 19974 89
imp 19975 89
imp 262 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
+ 1538 606
= 184 19985
imp 19986 89
all 19987
imp 19988 89
imp 19989 2210
all 19990
all 19991
s 16689
+ 19993 1
+ 810 282
s 19995
* 19996 5
s 19997
= 19994 19998
imp 19999 89
all 20000
imp 20001 89
* 1 19998
+ 20003 16689
= 17 20004
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
imp 20002 20009
imp 20010 89
imp 20011 89
imp 19992 20012
imp 20013 89
imp 20014 89
imp 262 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 2426 20023
imp 13822 4133
all 20025
all 20026
s 15766
+ 20028 1
= 20029 13831
imp 20030 89
all 20031
imp 20032 89
+ 13836 15766
= 17 20034
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
imp 20033 20039
imp 20040 89
imp 20041 89
imp 20027 20042
imp 20043 89
imp 20044 89
imp 262 20045
imp 20046 89
imp 20047 89
all 20048
imp 20049 89
imp 20050 89
all 20051
imp 20052 89
imp 11793 20053
all 20054
= 8455 4324
imp 20056 89
all 20057
imp 20058 89
+ 4329 599
= 17 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20059 20065
imp 20066 89
imp 20067 89
imp 4580 20068
imp 20069 89
imp 20070 89
imp 262 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 13901 4210
all 20080
all 20081
imp 20082 13922
imp 20083 89
imp 20084 89
imp 262 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
imp 10766 20093
all 20094
all 20095
imp 6282 20096
imp 1197 5674
all 20098
all 20099
imp 20100 1221
imp 20101 89
imp 20102 89
imp 262 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 13817 20111
all 20112
all 20113
imp 11793 20114
all 20115
spec 1238 599 3244
spec 20116 282 20117
spec 20097 127 20118
mp 20079 20119 3244
spec 20055 5 20120
spec 20024 1 20121
mp 19266 20122 3244
subst 19984 562 142 3244 20123
mp 19896 19957 20124
mp 19872 20125 3244
= 341 341
= 1490 1871
imp 20128 89
spec 20129 1 3244
mp 20127 20130 11571
intro 20131
subst 1350 341 17 20126 20132
mp 1897 3244 20133
intro 20134
gen 20135
mp 19268 19848 20136
intro 20137
dne 20138
mp 345 3244 20139
intro 20140
gen 20141
mp 146 3244 20142
intro 20143
dne 20144
intro 20145
intro 20146
intro 20147
gen 20148
gen 20149
gen 20150
gen 20151
gen 20152
mp 1295 19847 20153
intro 20154
+ 777 876
= 184 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 1178
all 20161
all 20162
+ 599 648
s 20164
* 20165 5
s 20166
= 1203 20167
imp 20168 89
all 20169
imp 20170 89
* 1 20167
+ 20172 1201
= 17 20173
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
imp 20171 20178
imp 20179 89
imp 20180 89
imp 20163 20181
imp 20182 89
imp 20183 89
imp 262 20184
imp 20185 89
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
all 20190
imp 20191 89
imp 11256 20192
all 20193
imp 1234 20194
all 20195
+ 606 0
= 184 20197
imp 20198 89
all 20199
imp 20200 89
imp 20201 951
all 20202
all 20203
* 10150 5
s 20205
= 13748 20206
imp 20207 89
all 20208
imp 20209 89
* 1 20206
+ 20211 1965
= 17 20212
imp 20213 89
all 20214
imp 20215 89
imp 20216 89
imp 20210 20217
imp 20218 89
imp 20219 89
imp 20204 20220
imp 20221 89
imp 20222 89
imp 262 20223
imp 20224 89
imp 20225 89
all 20226
imp 20227 89
imp 20228 89
all 20229
imp 20230 89
imp 4513 20231
all 20232
ind 1234
+ 777 0
= 184 20235
imp 20236 89
all 20237
imp 20238 89
imp 20239 1178
all 20240
all 20241
+ 599 0
s 20243
* 20244 5
s 20245
= 752 20246
imp 20247 89
all 20248
imp 20249 89
* 1 20246
+ 20251 127
= 17 20252
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
imp 20250 20257
imp 20258 89
imp 20259 89
imp 20242 20260
imp 20261 89
imp 20262 89
imp 262 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 11437 1024
spec 1095 127 3244
spec 20272 1 20273
mp 4513 20274 3244
subst 2641 1 51 20275 3548
subst 8711 51 1 20276 8712
subst 8680 59 5 20277 8685
imp 598 1178
all 20279
all 20280
= 7099 4521
imp 20282 89
all 20283
imp 20284 89
+ 4526 282
= 17 20286
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
imp 20285 20291
imp 20292 89
imp 20293 89
imp 20281 20294
imp 20295 89
imp 20296 89
imp 262 20297
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
imp 20302 89
all 20303
imp 20304 89
= 1 10962
refl 10960
law 20307
subst 20306 10960 17 10966 20308
subst 20305 17 10960 20309 3244
subst 20271 5 59 20278 20310
intro 20311
gen 20312
mp 20233 20234 20313
imp 9844 11133
imp 20315 89
imp 20316 89
imp 262 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
= 5 10015
imp 20326 89
imp 3114 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 20325 20332
imp 880 1554
all 20334
all 20335
imp 20336 1109
imp 20337 89
imp 20338 89
imp 262 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 2426 10059
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 20347 20352
all 20353
spec 1131 142 3244
spec 20354 5 20355
spec 20333 1 20356
mp 11256 20357 3244
+ 810 1359
= 184 20359
imp 20360 89
all 20361
imp 20362 89
imp 20363 1328
all 20364
all 20365
+ 606 650
s 20367
* 20368 5
s 20369
= 12103 20370
imp 20371 89
all 20372
imp 20373 89
* 1 20370
+ 20375 10521
= 17 20376
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
imp 20374 20381
imp 20382 89
imp 20383 89
imp 20366 20384
imp 20385 89
imp 20386 89
imp 262 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
+ 1312 4322
= 184 20396
imp 20397 89
all 20398
imp 20399 89
imp 20400 1554
all 20401
all 20402
s 20156
* 20404 5
s 20405
= 752 20406
imp 20407 89
all 20408
imp 20409 89
* 1 20406
+ 20411 127
= 17 20412
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
imp 20410 20417
imp 20418 89
imp 20419 89
imp 20403 20420
imp 20421 89
imp 20422 89
imp 262 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
* 341 282
* 1871 599
= 20433 1
* 127 11257
* 142 1051
= 20436 1490
subst 1026 5 11257 3244 6969
refl 20435
law 20439
subst 20437 11257 5 20438 20440
* 1 884
= 1 20436
= 20436 1
* 1121 282
spec 6834 282 6836
= 20433 10015
refl 20432
law 20448
subst 20447 341 1121 6841 20449
= 1 20433
spec 6848 282 6854
subst 20451 20432 20435 20452 20449
subst 20444 20432 20445 20450 20453
subst 20444 20445 20442 20446 20454
subst 20443 20435 20442 20455 20440
subst 20434 20445 20442 20446 20450
subst 20434 20442 20435 20456 20457
subst 20434 20435 163 20441 20458
imp 598 1554
all 20460
all 20461
* 11898 810
s 20463
+ 20464 1
= 20465 4521
imp 20466 89
all 20467
imp 20468 89
+ 4526 20463
= 17 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20469 20475
imp 20476 89
imp 20477 89
imp 20462 20478
imp 20479 89
imp 20480 89
imp 262 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
s 148
+ 142 183
s 5245
= 20492 1
+ 51 5318
+ 282 386
= 1 20495
= 20495 1
+ 142 10945
+ 282 12295
= 20499 1
+ 51 148
+ 51 5245
= 20502 319
refl 20501
law 20504
subst 20503 148 5318 5330 20505
+ 282 319
+ 51 1407
= 20507 20508
spec 17052 51 17053
spec 20509 17 20510
subst 20500 20501 20494 20506 20511
= 20495 1407
refl 20491
law 20514
subst 20513 183 10945 10976 20515
subst 20497 20498 20494 20512 20516
subst 20496 20491 20494 20517 20515
+ 5318 51
+ 5278 51
= 20520 1
+ 17 10112
+ 127 319
+ 51 128
= 20523 20524
+ 142 8
+ 5 143
= 20526 20527
all 20528
spec 34 17 3244
spec 20529 51 20530
spec 20525 142 20531
+ 17 10142
+ 127 10144
= 20534 128
refl 20533
law 20536
subst 20535 10142 10112 10143 20537
+ 127 1407
= 5279 20539
= 17555 20526
all 20541
spec 23 17 3244
spec 20542 142 20543
spec 20540 51 20544
subst 20521 20533 20522 20538 20545
subst 20521 20522 20494 20532 20546
s 5318
= 1 20520
+ 5318 0
s 20550
+ 5278 0
s 20552
= 20553 208
add0 5318
law 20555
refl 20551
law 20557
subst 20554 20550 5318 20556 20558
addS 5318 0
law 20560
subst 20521 20551 20548 20559 20561
refl 20519
law 20563
subst 20549 20519 20548 20562 20564
= 20492 208
refl 20490
law 20567
subst 20566 148 5318 5330 20568
subst 20493 20548 20519 20565 20569
subst 20493 20519 20494 20547 20570
subst 20493 20494 20491 20518 20571
+ 810 606
= 184 20573
imp 20574 89
all 20575
imp 20576 89
imp 20577 1328
all 20578
all 20579
s 5305
* 20581 5
s 20582
= 13827 20583
imp 20584 89
all 20585
imp 20586 89
* 1 20583
+ 20588 11836
= 17 20589
imp 20590 89
all 20591
imp 20592 89
imp 20593 89
imp 20587 20594
imp 20595 89
imp 20596 89
imp 20580 20597
imp 20598 89
imp 20599 89
imp 262 20600
imp 20601 89
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
+ 1312 777
= 184 20609
imp 20610 89
all 20611
imp 20612 89
imp 20613 1554
all 20614
all 20615
s 1193
* 20617 5
s 20618
= 752 20619
imp 20620 89
all 20621
imp 20622 89
* 1 20619
+ 20624 127
= 17 20625
imp 20626 89
all 20627
imp 20628 89
imp 20629 89
imp 20623 20630
imp 20631 89
imp 20632 89
imp 20616 20633
imp 20634 89
imp 20635 89
imp 262 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
s 20609
= 184 20645
imp 20646 89
all 20647
imp 20648 89
imp 20649 1554
all 20650
all 20651
s 20617
* 20653 5
s 20654
= 11721 20655
imp 20656 89
all 20657
imp 20658 89
* 1 20655
+ 20660 10312
= 17 20661
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 20659 20666
imp 20667 89
imp 20668 89
imp 20652 20669
imp 20670 89
imp 20671 89
imp 262 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
all 20678
imp 20679 89
imp 20644 20680
= 11754 889
imp 20682 89
all 20683
imp 20684 89
+ 894 11752
= 17 20686
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
imp 20685 20691
imp 20692 89
imp 20693 89
imp 10068 20694
imp 20695 89
imp 20696 89
imp 262 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 4441 20705
all 20706
spec 917 282 3244
spec 20707 148 20708
spec 20681 341 20709
= 19994 20619
imp 20711 89
all 20712
imp 20713 89
+ 20624 16689
= 17 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
imp 20722 89
imp 20616 20723
imp 20724 89
imp 20725 89
imp 262 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
imp 3114 20734
spec 20735 1 3244
mp 1342 20736 3244
mp 20608 20710 20737
subst 20489 20490 20491 20572 20738
subst 20431 20432 163 20459 20739
intro 20740
mp 11258 3244 3244
intro 20742
intro 20743
mp 11260 3244 20744
intro 20745
dne 20746
mp 11258 20741 20747
intro 20748
mp 1342 3244 3244
intro 20750
intro 20751
mp 11260 3244 20752
intro 20753
dne 20754
mp 1342 20749 20755
intro 20756
mp 11261 20757 3244
mp 20395 3244 20758
intro 20759
gen 20760
mp 11263 20358 20761
intro 20762
dne 20763
intro 20764
gen 20765
intro 20766
gen 20767
mp 20196 20314 20768
intro 20769
gen 20770
gen 20771
gen 20772
mp 1239 20155 20773
intro 20774
imp 11223 9861
imp 20776 89
imp 20777 89
imp 262 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 11234 119
imp 20786 20787
all 20788
all 20789
imp 1160 20790
all 20791
imp 4488 9895
imp 20793 89
imp 20794 89
imp 262 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 4499 119
imp 20803 20804
all 20805
all 20806
ind 1160
mp 4499 4516 3244
subst 2641 1 51 20809 3548
spec 4514 5 4515
mp 20803 20811 3244
subst 1980 51 1 20810 20812
intro 20813
intro 20814
gen 20815
gen 20816
mp 20807 20808 20817
= 17 6823
imp 20819 89
imp 3017 20820
imp 20821 89
imp 20822 89
all 20823
imp 10025 1178
all 20825
all 20826
imp 20827 10045
imp 20828 89
imp 20829 89
imp 262 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 1386 11259
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
imp 20838 20843
imp 880 1328
all 20845
all 20846
imp 20847 1109
imp 20848 89
imp 20849 89
imp 262 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 1613 20327
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 20858 20863
all 20864
spec 1131 127 3244
spec 20865 17 20866
spec 20844 5 20867
mp 20786 20868 3244
= 17 11257
imp 20870 89
imp 1386 20871
imp 20872 89
imp 20873 89
all 20874
= 649 10031
imp 20876 89
all 20877
imp 20878 89
+ 10036 142
= 17 20880
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
imp 20879 20885
imp 20886 89
imp 20887 89
imp 20827 20888
imp 20889 89
imp 20890 89
imp 262 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 11624 1328
all 20900
all 20901
imp 20902 11644
imp 20903 89
imp 20904 89
imp 262 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 4591 20327
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
imp 20913 20918
spec 20354 127 20355
spec 20919 5 20920
mp 20899 20921 3244
= 16700 1
mp 20870 3244 3244
intro 20924
intro 20925
mp 20872 3244 20926
intro 20927
dne 20928
subst 1754 17 11257 20929 8698
= 16700 10015
imp 1358 10182
imp 20932 89
imp 20933 89
imp 262 20934
imp 20935 89
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 4580 10206
imp 20943 89
imp 20944 89
imp 262 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
imp 4591 1980
imp 20953 20954
imp 6254 10239
imp 20956 89
imp 20957 89
imp 262 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 6282 119
imp 20966 20967
all 20968
spec 20969 5 3244
spec 20955 1 20970
= 127 283
imp 20972 89
imp 20942 20973
mp 20942 3244 3244
intro 20975
intro 20976
mp 20974 3244 20977
intro 20978
dne 20979
mp 20942 20971 20980
mp 1386 3244 3244
intro 20982
intro 20983
mp 20872 3244 20984
intro 20985
dne 20986
mp 1386 20981 20987
refl 283
law 20989
subst 20931 5 1 20988 20990
subst 20923 11257 17 20930 20991
mp 20972 3244 3244
intro 20993
intro 20994
mp 20974 3244 20995
intro 20996
dne 20997
subst 5113 283 17 20992 20998
mp 7487 3244 20999
intro 21000
gen 21001
mp 20875 20922 21002
intro 21003
dne 21004
mp 37 3244 21005
intro 21006
gen 21007
mp 20824 20869 21008
intro 21009
dne 21010
intro 21011
intro 21012
gen 21013
gen 21014
intro 21015
gen 21016
mp 20792 20818 21017
gen 21018
mp 1162 20775 21019
intro 21020
imp 20824 89
= 127 11257
imp 21023 89
imp 1386 21024
imp 21025 89
imp 21026 89
all 21027
imp 21028 89
s 8521
= 7 21030
imp 21031 89
all 21032
imp 21033 89
* 1 21030
+ 21035 5
= 127 21036
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
imp 21034 21041
imp 21042 89
imp 21043 89
all 21044
= 282 274
imp 21046 89
all 21047
imp 21048 89
imp 21049 89
imp 272 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
all 21055
spec 423 5 3244
spec 21056 1 21057
spec 421 127 21058
= 142 10015
imp 21060 89
imp 4591 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
spec 21064 1 3244
= 142 255
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
imp 253 21072
imp 21073 89
= 599 274
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
imp 272 21079
imp 21080 89
= 599 1170
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
imp 1169 21086
imp 21087 89
imp 21081 21088
imp 1243 21089
all 21090
all 21091
= 184 1248
imp 21093 89
all 21094
imp 21095 89
+ 1253 17
= 142 21097
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
imp 21096 21102
imp 21103 89
imp 21104 89
imp 21092 21105
imp 21106 89
imp 21107 89
imp 21074 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
spec 1384 17 3244
= 247 5047
imp 21115 89
all 21116
imp 21117 89
* 1 5047
+ 21119 51
= 127 21120
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 21118 21125
imp 21126 89
* 286 142
s 21128
= 938 21129
imp 21130 89
all 21131
imp 21132 89
* 1 21129
+ 21134 936
= 282 21135
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
imp 21133 21140
imp 21141 89
imp 834 21142
imp 935 21143
all 21144
all 21145
imp 21146 21044
imp 21147 89
imp 21148 89
imp 21127 21149
imp 21150 89
spec 21111 5 3244
mp 21127 3244 3244
= 752 4322
imp 21154 89
all 21155
imp 21156 89
= 7 471
imp 21158 89
all 21159
imp 21160 89
* 1 471
+ 21162 5
= 599 21163
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
imp 21161 21168
imp 21169 89
* 2728 282
s 21171
= 1165 21172
imp 21173 89
all 21174
imp 21175 89
* 1 21172
+ 21177 1163
= 599 21178
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
imp 21176 21183
imp 21184 89
imp 21170 21185
imp 21157 21186
* 286 599
s 21188
= 1315 21189
imp 21190 89
all 21191
imp 21192 89
* 1 21189
+ 21194 1313
= 606 21195
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
imp 21193 21200
imp 21201 89
imp 615 21202
imp 11624 21203
all 21204
spec 21205 5 3244
spec 21187 1 21206
= 2187 1359
imp 21208 89
all 21209
imp 21210 89
= 4111 5
imp 21212 89
all 21213
imp 21214 89
imp 21215 4747
imp 15741 21216
spec 8634 599 8635
spec 21217 876 21218
mp 935 21219 3244
spec 117 599 3244
mp 21211 21220 21221
mp 9841 21207 21222
mp 834 21223 3244
intro 21224
intro 21225
gen 21226
gen 21227
mp 21146 3244 21228
mp 21043 21229 3244
intro 21230
mp 21148 21153 21231
intro 21232
mp 21151 21152 21233
intro 21234
mp 21113 21114 21235
intro 21236
mp 1386 3244 21237
* 9845 17
s 21239
= 1053 21240
imp 21241 89
all 21242
imp 21243 89
* 1 21240
+ 21245 1051
= 127 21246
imp 21247 89
all 21248
imp 21249 89
imp 21250 89
imp 21244 21251
imp 21252 89
= 649 21240
imp 21254 89
all 21255
imp 21256 89
+ 21245 142
= 127 21258
imp 21259 89
all 21260
imp 21261 89
imp 21262 89
imp 21257 21263
imp 21264 89
* 10029 127
s 21266
= 7099 21267
imp 21268 89
all 21269
imp 21270 89
* 1 21267
+ 21272 282
= 142 21273
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
imp 21271 21278
imp 21279 89
= 7 21267
imp 21281 89
all 21282
imp 21283 89
+ 21272 5
= 142 21285
imp 21286 89
all 21287
imp 21288 89
imp 21289 89
imp 21284 21290
imp 21291 89
imp 21292 5113
imp 21280 21293
* 11628 142
s 21295
= 184 21296
imp 21297 89
all 21298
imp 21299 89
* 1 21296
+ 21301 17
= 282 21302
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
imp 21300 21307
imp 21308 89
= 7 21296
imp 21310 89
all 21311
imp 21312 89
+ 21301 5
= 282 21314
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
imp 21313 21319
imp 21320 89
imp 21321 119
imp 21309 21322
all 21323
= 184 471
imp 21325 89
all 21326
imp 21327 89
+ 21162 17
= 599 21329
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
imp 21328 21334
imp 21335 89
imp 21170 119
imp 21336 21337
all 21338
all 21339
= 606 549
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
imp 547 21345
imp 21346 89
= 606 704
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
imp 703 21352
imp 21353 89
imp 21354 119
imp 21347 21355
all 21356
all 21357
all 21358
spec 717 17 3244
spec 21359 5 21360
spec 21340 648 21361
spec 21324 127 21362
spec 21294 11257 21363
mp 21265 21364 3244
= 7099 650
imp 21366 89
all 21367
imp 21368 89
= 8455 876
imp 21370 89
all 21371
imp 21372 89
* 876 127
s 21374
= 7 21375
imp 21376 89
all 21377
imp 21378 89
* 1 21375
+ 21380 5
= 142 21381
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
imp 21379 21386
imp 21387 89
= 847 21267
imp 21389 89
all 21390
imp 21391 89
+ 21272 845
= 142 21393
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
imp 21392 21398
imp 21399 89
imp 21388 21400
imp 21373 21401
imp 9841 21143
all 21403
spec 21404 142 3244
spec 21402 1 21405
spec 107 648 3244
mp 21369 21406 21407
mp 21043 21408 3244
mp 21253 21365 21409
mp 21023 21238 21410
intro 21411
mp 21026 21067 21412
intro 21413
mp 21066 3244 21414
intro 21415
gen 21416
mp 21045 21059 21417
intro 21418
dne 21419
intro 21420
mp 1108 3244 3244
intro 21422
intro 21423
mp 1110 3244 21424
intro 21425
dne 21426
mp 1108 21421 21427
intro 21428
mp 883 3244 3244
intro 21430
intro 21431
mp 1110 3244 21432
intro 21433
dne 21434
mp 883 21429 21435
intro 21436
mp 1111 3244 3244
intro 21438
intro 21439
mp 1113 3244 21440
intro 21441
dne 21442
mp 1111 21437 21443
intro 21444
mp 262 3244 3244
intro 21446
intro 21447
mp 1113 3244 21448
intro 21449
dne 21450
mp 262 21445 21451
intro 21452
mp 1114 21453 3244
mp 21029 3244 21454
intro 21455
gen 21456
mp 1116 3244 21457
intro 21458
dne 21459
mp 21022 3244 21460
intro 21461
gen 21462
mp 1119 3244 21463
intro 21464
dne 21465
intro 21466
gen 21467
gen 21468
gen 21469
mp 1132 21021 21470
intro 21471
= 649 5047
imp 21473 89
all 21474
imp 21475 89
+ 21119 142
= 127 21477
imp 21478 89
all 21479
imp 21480 89
imp 21481 89
imp 21476 21482
imp 21483 89
= 7 5047
imp 21485 89
all 21486
imp 21487 89
+ 21119 5
= 127 21489
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
imp 21488 21494
imp 21495 89
imp 21496 10104
imp 21484 21497
= 184 5037
imp 21499 89
all 21500
imp 21501 89
* 1 5037
+ 21503 17
= 142 21504
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
imp 21502 21509
imp 21510 89
= 7 5037
imp 21512 89
all 21513
imp 21514 89
+ 21503 5
= 142 21516
imp 21517 89
all 21518
imp 21519 89
imp 21520 89
imp 21515 21521
imp 21522 89
imp 21523 119
imp 21511 21524
all 21525
= 599 549
imp 21527 89
all 21528
imp 21529 89
imp 21530 89
imp 547 21531
imp 21532 89
= 599 704
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
imp 703 21538
imp 21539 89
imp 21540 119
imp 21533 21541
all 21542
all 21543
all 21544
spec 717 5 3244
spec 21545 1 21546
spec 715 0 21547
spec 21526 17 21548
spec 21498 51 21549
mp 1081 21550 3244
mp 262 21551 3244
intro 21552
mp 1081 3244 3244
intro 21554
intro 21555
mp 1083 3244 21556
intro 21557
dne 21558
mp 1081 21553 21559
intro 21560
mp 1069 3244 3244
intro 21562
intro 21563
mp 1083 3244 21564
intro 21565
dne 21566
mp 1069 21561 21567
intro 21568
mp 1084 3244 3244
intro 21570
intro 21571
mp 1086 3244 21572
intro 21573
dne 21574
mp 1084 21569 21575
intro 21576
mp 1086 3244 21448
intro 21578
dne 21579
mp 262 21577 21580
intro 21581
mp 1087 21582 3244
mp 9291 3244 21583
intro 21584
gen 21585
mp 1089 3244 21586
intro 21587
dne 21588
mp 2747 3244 21589
intro 21590
gen 21591
mp 1092 3244 21592
intro 21593
dne 21594
intro 21595
gen 21596
gen 21597
mp 1096 21472 21598
intro 21599
= 6847 17
spec 17534 59 3244
* 282 69
= 21603 1
* 8812 5
= 21605 1
= 21605 64
refl 6846
law 21608
subst 21607 1871 127 3244 21609
subst 21606 341 17 3244 21610
= 1 21605
* 282 70
= 14799 21613
* 6802 1
* 599 59
= 21615 21616
all 21617
spec 86 142 3244
spec 21618 5 21619
spec 21614 1 21620
subst 21612 6846 6847 21621 21609
subst 21604 6846 17 21611 21622
mp 21601 21602 21623
intro 21624
mp 17536 3244 21625
intro 21626
gen 21627
mp 344 3244 21628
intro 21629
dne 21630
mp 17502 3244 21631
intro 21632
gen 21633
mp 344 3244 21634
intro 21635
dne 21636
intro 21637
intro 21638
gen 21639
gen 21640
gen 21641
mp 1050 21600 21642
intro 21643
mp 1037 3244 3741
intro 21645
dne 21646
mp 1034 21647 3244
mp 206 3244 21648
intro 21649
imp 3486 206
spec 1018 5 3244
spec 21651 1 21652
mp 1033 3244 3244
intro 21654
intro 21655
mp 1037 3244 21656
intro 21657
dne 21658
mp 1032 21659 3244
mp 1016 21653 21660
mp 206 3244 21661
intro 21662
mp 1034 21650 21663
intro 21664
dne 21665
intro 21666
gen 21667
gen 21668
mp 1041 21644 21669
intro 21670
imp 3017 983
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 21676 3475
imp 21677 89
imp 21678 89
imp 18778 21679
imp 21680 89
imp 21681 89
imp 3006 21682
imp 21683 89
imp 21684 1296
imp 1342 983
imp 21686 89
imp 21687 89
all 21688
imp 21689 89
imp 993 1351
imp 1311 21691
imp 21692 89
imp 21690 21693
imp 21694 89
imp 21695 89
imp 931 21696
imp 21697 89
imp 21698 89
imp 2851 21699
imp 21700 89
imp 21701 928
all 21702
spec 1012 17 3244
spec 21703 5 21704
spec 21685 1 21705
mp 1009 21706 3244
mp 928 3244 21707
intro 21708
gen 21709
mp 1015 3244 21710
intro 21711
dne 21712
intro 21713
gen 21714
gen 21715
mp 1019 21671 21716
intro 21717
mp 930 3244 3726
intro 21719
mp 1000 3244 3244
intro 21721
intro 21722
mp 1002 3244 21723
intro 21724
dne 21725
mp 1000 21720 21726
intro 21727
mp 988 3244 3244
intro 21729
intro 21730
mp 1002 3244 21731
intro 21732
dne 21733
mp 988 21728 21734
intro 21735
mp 1003 3244 3244
intro 21737
intro 21738
mp 1005 3244 21739
intro 21740
dne 21741
mp 1003 21736 21742
intro 21743
mp 931 3244 3244
intro 21745
intro 21746
mp 1005 3244 21747
intro 21748
dne 21749
mp 931 21744 21750
intro 21751
mp 1006 3244 3244
intro 21753
intro 21754
mp 1008 3244 21755
intro 21756
dne 21757
mp 1006 21752 21758
intro 21759
mp 929 3244 3244
intro 21761
intro 21762
mp 1008 3244 21763
intro 21764
dne 21765
mp 929 21760 21766
intro 21767
mp 1009 21768 3244
intro 21769
gen 21770
gen 21771
gen 21772
mp 1013 21718 21773
intro 21774
imp 1120 89
all 21776
imp 21777 89
imp 921 21778
all 21779
imp 1093 89
all 21781
imp 21782 89
ind 921
spec 21781 51 3244
mp 317 21785 7271
intro 21786
mp 21783 21784 21787
imp 11234 89
all 21789
imp 21790 89
spec 21789 1442 3244
s 14647
+ 21793 1
= 21794 9847
imp 21795 89
all 21796
imp 21797 89
+ 9852 14647
= 17 21799
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 21798 21804
imp 21805 89
imp 21806 89
imp 11223 21807
imp 21808 89
imp 21809 89
imp 262 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
all 21816
imp 21817 89
imp 981 21818
s 16748
+ 21820 1
= 21821 889
imp 21822 89
all 21823
imp 21824 89
+ 894 16748
= 17 21826
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
imp 21825 21831
imp 21832 89
imp 21833 89
imp 11245 21834
imp 21835 89
imp 21836 89
imp 262 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 1192 21845
all 21846
spec 917 17 3244
spec 21847 5 21848
spec 21819 1 21849
mp 875 21850 3244
mp 914 21792 21851
intro 21852
mp 21791 3244 21853
intro 21854
gen 21855
mp 920 3244 21856
intro 21857
dne 21858
intro 21859
gen 21860
mp 21780 21788 21861
gen 21862
mp 923 21775 21863
intro 21864
s 14661
+ 21866 1
= 21867 9847
imp 21868 89
all 21869
imp 21870 89
+ 9852 14661
= 17 21872
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
imp 21871 21877
imp 21878 89
imp 21879 89
imp 11223 21880
imp 21881 89
imp 21882 89
imp 262 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
s 14758
+ 21892 1
= 21893 10031
imp 21894 89
all 21895
imp 21896 89
+ 10036 14758
= 17 21898
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
imp 21897 21903
imp 21904 89
imp 21905 89
imp 20827 21906
imp 21907 89
imp 21908 89
imp 262 21909
imp 21910 89
imp 21911 89
all 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
= 7 468
imp 21918 89
all 21919
imp 21920 89
* 1 468
+ 21922 5
= 599 21923
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
imp 21921 21928
imp 21929 89
imp 21930 281
imp 10025 21931
all 21932
all 21933
imp 21934 89
imp 21905 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
all 21941
imp 615 281
imp 11624 21943
all 21944
all 21945
imp 21946 89
imp 11643 21947
imp 21948 89
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
= 810 779
imp 21956 89
all 21957
imp 21958 89
imp 21959 89
imp 776 21960
imp 21961 89
imp 21962 281
imp 770 21963
all 21964
all 21965
imp 21966 89
imp 766 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
all 21975
all 21976
spec 802 5 3244
spec 21977 1 21978
spec 800 386 21979
spec 21955 2088 21980
* 599 777
s 21982
+ 21983 1
= 21984 11630
imp 21985 89
all 21986
imp 21987 89
+ 11635 21982
= 17 21989
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
imp 21988 21994
imp 21995 89
imp 21996 89
imp 20902 21997
imp 21998 89
imp 21999 89
imp 262 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 19417 1554
all 22009
all 22010
* 606 810
s 22012
+ 22013 1
= 22014 19423
imp 22015 89
all 22016
imp 22017 89
+ 19428 22012
= 17 22019
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 22018 22024
imp 22025 89
imp 22026 89
imp 22011 22027
imp 22028 89
imp 22029 89
imp 262 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
= 127 255
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
imp 253 22043
imp 22044 89
= 282 1320
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 1319 22050
imp 22051 89
imp 21052 22052
imp 11624 22053
all 22054
all 22055
= 127 21989
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
imp 21988 22061
imp 22062 89
imp 22063 89
imp 22056 22064
imp 22065 89
imp 22066 89
imp 22045 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
spec 22036 5 3244
spec 22070 1 3244
= 247 5037
imp 22075 89
all 22076
imp 22077 89
+ 21503 51
= 142 22079
imp 22080 89
all 22081
imp 22082 89
imp 22083 89
imp 22078 22084
imp 22085 89
= 319 876
imp 22087 89
all 22088
imp 22089 89
= 319 1359
imp 22091 89
all 22092
imp 22093 89
* 51 142
s 22095
= 7 22096
imp 22097 89
all 22098
imp 22099 89
* 1 22096
+ 22101 5
= 282 22102
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
imp 22100 22107
imp 22108 89
imp 22109 21496
imp 22094 22110
spec 21933 0 3244
spec 22111 51 22112
spec 323 282 3244
mp 22090 22113 22114
mp 22086 22115 3244
mp 262 3244 22116
= 5 606
imp 22118 89
* 286 282
s 22120
= 1165 22121
imp 22122 89
all 22123
imp 22124 89
* 1 22121
+ 22126 1163
= 599 22127
imp 22128 89
all 22129
imp 22130 89
imp 22131 89
imp 22125 22132
imp 22133 89
= 9337 4322
imp 22135 89
all 22136
imp 22137 89
= 2729 6255
imp 22139 89
all 22140
imp 22141 89
* 2728 599
s 22143
= 7 22144
imp 22145 89
all 22146
imp 22147 89
* 1 22144
+ 22149 5
= 606 22150
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
imp 22148 22155
imp 22156 89
* 2728 142
s 22158
= 7 22159
imp 22160 89
all 22161
imp 22162 89
* 1 22159
+ 22164 5
= 282 22165
imp 22166 89
all 22167
imp 22168 89
imp 22169 89
imp 22163 22170
imp 22171 89
imp 22157 22172
imp 22142 22173
imp 786 21930
imp 19417 22175
all 22176
spec 22177 6 3244
spec 22174 10080 22178
= 2729 6
imp 22180 89
all 22181
imp 22182 89
imp 4747 22183
spec 190 6 3244
spec 22184 606 22185
mp 1243 22186 3244
mp 22138 22179 22187
* 386 599
s 22189
= 7 22190
imp 22191 89
all 22192
imp 22193 89
* 1 22190
+ 22195 5
= 606 22196
imp 22197 89
all 22198
imp 22199 89
imp 22200 89
imp 22194 22201
imp 22202 89
= 1315 22144
imp 22204 89
all 22205
imp 22206 89
+ 22149 1313
= 606 22208
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
imp 22207 22213
imp 22214 89
imp 22203 22215
imp 15765 22216
* 286 606
s 22218
= 1541 22219
imp 22220 89
all 22221
imp 22222 89
* 1 22219
+ 22224 1539
= 777 22225
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
imp 22223 22230
imp 22231 89
imp 786 22232
imp 4318 22233
all 22234
spec 22235 5 3244
spec 22217 1 22236
mp 1243 22237 3244
all 22177
imp 19457 820
all 22240
all 22241
= 752 6255
imp 22243 89
all 22244
imp 22245 89
imp 711 22203
imp 22246 22247
imp 22242 22248
s 2194
= 184 22250
imp 22251 89
all 22252
imp 22253 89
* 183 810
s 22255
= 7 22256
imp 22257 89
all 22258
imp 22259 89
* 1 22256
+ 22261 5
= 1312 22262
imp 22263 89
all 22264
imp 22265 89
imp 22266 89
imp 22260 22267
imp 22268 89
imp 22269 786
imp 22254 22270
all 22271
all 22272
imp 21930 786
imp 19417 22274
imp 22273 22275
all 22276
* 183 1312
s 22278
= 7 22279
imp 22280 89
all 22281
imp 22282 89
* 1 22279
+ 22284 5
= 1538 22285
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
imp 22283 22290
imp 22291 89
imp 22292 819
imp 598 22293
all 22294
all 22295
imp 615 819
imp 827 22297
imp 22296 22298
all 22299
all 22300
* 183 1538
s 22302
= 7 22303
imp 22304 89
all 22305
imp 22306 89
* 1 22303
+ 22308 5
= 2194 22309
imp 22310 89
all 22311
imp 22312 89
imp 22313 89
imp 22307 22314
imp 22315 89
= 1312 608
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
imp 605 22321
imp 22322 89
imp 22316 22323
imp 598 22324
all 22325
all 22326
= 777 730
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
imp 728 22332
imp 22333 89
imp 22334 22269
imp 827 22335
imp 22327 22336
all 22337
all 22338
all 22339
* 183 2194
s 22341
= 7 22342
imp 22343 89
all 22344
imp 22345 89
* 1 22342
+ 22347 5
= 4117 22348
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
imp 22346 22353
imp 22354 89
imp 22355 615
imp 598 22356
all 22357
all 22358
imp 834 22292
imp 827 22360
imp 22359 22361
all 22362
all 22363
all 22364
all 22365
= 4194 812
imp 22367 89
all 22368
imp 22369 89
imp 22370 89
imp 809 22371
imp 22372 89
imp 22373 615
imp 598 22374
all 22375
all 22376
= 2194 608
imp 22378 89
all 22379
imp 22380 89
imp 22381 89
imp 605 22382
imp 22383 89
imp 834 22384
imp 827 22385
imp 22377 22386
all 22387
all 22388
all 22389
all 22390
all 22391
spec 843 282 3244
spec 22392 142 22393
spec 22366 127 22394
spec 22340 17 22395
spec 22301 1359 22396
spec 22277 5 22397
spec 22249 1 22398
mp 22239 22399 3244
mp 10025 22400 3244
mp 281 22401 3244
mp 21930 22238 22402
mp 22134 22188 22403
intro 22404
= 25 777
imp 22406 89
all 22407
imp 22408 89
imp 1981 4747
imp 136 22410
spec 225 5 3244
spec 22411 606 22412
spec 6994 606 6995
mp 10025 22414 3244
mp 22409 22413 22415
mp 22119 22416 3244
mp 1243 22405 22417
mp 1177 3244 22418
intro 22419
* 17 1312
s 22421
+ 22422 1
* 9403 142
s 22424
= 22423 22425
imp 22426 89
all 22427
imp 22428 89
* 1 22425
+ 22430 22421
= 282 22431
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
imp 22429 22436
imp 22437 89
subst 1026 5 606 3244 6969
* 19461 142
s 22440
= 1315 22441
imp 22442 89
all 22443
imp 22444 89
* 1 22441
+ 22446 1313
= 282 22447
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
imp 22445 22452
imp 22453 89
* 4322 127
s 22455
= 7 22456
imp 22457 89
all 22458
imp 22459 89
* 1 22456
+ 22461 5
= 142 22462
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
imp 22460 22467
imp 22468 89
= 12376 22456
imp 22470 89
all 22471
imp 22472 89
+ 22461 606
= 142 22474
imp 22475 89
all 22476
imp 22477 89
imp 22478 89
imp 22473 22479
imp 22480 89
+ 4322 1
* 6255 142
s 22483
= 22482 22484
imp 22485 89
all 22486
imp 22487 89
* 1 22484
+ 22489 777
= 282 22490
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22488 22495
imp 22496 89
= 7 22484
imp 22498 89
all 22499
imp 22500 89
+ 22489 5
= 282 22502
imp 22503 89
all 22504
imp 22505 89
imp 22506 89
imp 22501 22507
imp 22508 89
imp 22509 16067
imp 22497 22510
* 7598 282
s 22512
= 184 22513
imp 22514 89
all 22515
imp 22516 89
* 1 22513
+ 22518 17
= 599 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
imp 22517 22524
imp 22525 89
= 7 22513
imp 22527 89
all 22528
imp 22529 89
+ 22518 5
= 599 22531
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
imp 22530 22536
imp 22537 89
imp 22538 119
imp 22526 22539
all 22540
= 184 22190
imp 22542 89
all 22543
imp 22544 89
+ 22195 17
= 606 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22545 22551
imp 22552 89
imp 22203 119
imp 22553 22554
all 22555
all 22556
= 777 549
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
imp 547 22562
imp 22563 89
= 777 704
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
imp 703 22569
imp 22570 89
imp 22571 119
imp 22564 22572
all 22573
all 22574
all 22575
spec 717 127 3244
spec 22576 17 22577
spec 22557 606 22578
spec 22541 599 22579
spec 22511 1 22580
* 4322 282
s 22582
= 12376 22583
imp 22584 89
all 22585
imp 22586 89
* 1 22583
+ 22588 606
= 599 22589
imp 22590 89
all 22591
imp 22592 89
imp 22593 89
imp 22587 22594
imp 22595 89
= 22482 4322
imp 22597 89
all 22598
imp 22599 89
+ 6255 1
= 22601 6255
imp 22602 89
all 22603
imp 22604 89
* 6255 599
s 22606
= 7 22607
imp 22608 89
all 22609
imp 22610 89
* 1 22607
+ 22612 5
= 606 22613
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
imp 22611 22618
imp 22619 89
imp 22620 22509
imp 22605 22621
spec 22177 606 3244
spec 22622 599 22623
spec 107 1359 3244
mp 22600 22624 22625
mp 22596 22626 3244
mp 22481 22581 22627
= 184 512
imp 22629 89
all 22630
imp 22631 89
* 1 512
+ 22633 17
= 282 22634
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 22632 22639
imp 22640 89
subst 22641 5 606 3244 3244
mp 22469 22628 22642
subst 22454 599 1 22643 3244
subst 22438 606 5 22439 22644
mp 1177 3244 22645
intro 22646
mp 22119 22420 22647
intro 22648
dne 22649
intro 22650
intro 22651
gen 22652
gen 22653
mp 20827 3244 22654
mp 21905 22655 3244
intro 22656
mp 21908 22117 22657
intro 22658
mp 21911 22074 22659
intro 22660
mp 22072 22073 22661
intro 22662
intro 22663
mp 21934 3244 3244
intro 22665
intro 22666
mp 21936 3244 22667
intro 22668
dne 22669
mp 21934 22664 22670
intro 22671
mp 21905 3244 3244
intro 22673
intro 22674
mp 21936 3244 22675
intro 22676
dne 22677
mp 21905 22672 22678
intro 22679
mp 21937 22680 3244
mp 22038 3244 22681
intro 22682
gen 22683
mp 21939 3244 22684
intro 22685
dne 22686
mp 22008 3244 22687
intro 22688
gen 22689
mp 21942 21981 22690
intro 22691
dne 22692
intro 22693
mp 766 3244 3244
intro 22695
intro 22696
mp 865 3244 22697
intro 22698
dne 22699
mp 766 22694 22700
intro 22701
mp 863 3244 3244
intro 22703
intro 22704
mp 865 3244 22705
intro 22706
dne 22707
mp 863 22702 22708
intro 22709
mp 866 3244 3244
intro 22711
intro 22712
mp 868 3244 22713
intro 22714
dne 22715
mp 866 22710 22716
intro 22717
mp 868 3244 21448
intro 22719
dne 22720
mp 262 22718 22721
intro 22722
mp 869 22723 3244
mp 21917 3244 22724
intro 22725
gen 22726
mp 871 3244 22727
intro 22728
dne 22729
mp 21891 3244 22730
intro 22731
gen 22732
mp 874 3244 22733
intro 22734
dne 22735
intro 22736
gen 22737
gen 22738
gen 22739
mp 918 21865 22740
intro 22741
* 386 606
s 22743
= 7 22744
imp 22745 89
all 22746
imp 22747 89
* 1 22744
+ 22749 5
= 777 22750
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
imp 22748 22755
imp 22756 89
imp 22757 89
all 22758
imp 819 89
all 22760
imp 22761 89
= 1312 274
imp 22763 89
all 22764
imp 22765 89
imp 22766 89
imp 272 22767
imp 22768 89
imp 22769 89
all 22770
imp 22771 89
all 22772
spec 423 599 3244
spec 22773 282 22774
spec 22762 5 22775
= 184 22744
imp 22777 89
all 22778
imp 22779 89
+ 22749 17
= 777 22781
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
imp 22780 22786
imp 22787 89
* 648 777
s 22789
= 7 22790
imp 22791 89
all 22792
imp 22793 89
* 1 22790
+ 22795 5
= 810 22796
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
imp 22794 22801
imp 22802 89
* 648 599
s 22804
= 184 22805
imp 22806 89
all 22807
imp 22808 89
* 1 22805
+ 22810 17
= 606 22811
imp 22812 89
all 22813
imp 22814 89
imp 22815 89
imp 22809 22816
imp 22817 89
= 7 22805
imp 22819 89
all 22820
imp 22821 89
+ 22810 5
= 606 22823
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
imp 22822 22828
imp 22829 89
imp 22830 119
imp 22818 22831
* 650 606
s 22833
= 184 22834
imp 22835 89
all 22836
imp 22837 89
* 1 22834
+ 22839 17
= 777 22840
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
imp 22838 22845
imp 22846 89
= 7 22834
imp 22848 89
all 22849
imp 22850 89
+ 22839 5
= 777 22852
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
imp 22851 22857
imp 22858 89
imp 22859 119
imp 22847 22860
all 22861
* 386 777
s 22863
= 184 22864
imp 22865 89
all 22866
imp 22867 89
* 1 22864
+ 22869 17
= 810 22870
imp 22871 89
all 22872
imp 22873 89
imp 22874 89
imp 22868 22875
imp 22876 89
= 7 22864
imp 22878 89
all 22879
imp 22880 89
+ 22869 5
= 810 22882
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
imp 22881 22887
imp 22888 89
imp 22889 119
imp 22877 22890
all 22891
all 22892
= 1312 549
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
imp 547 22898
imp 22899 89
= 1312 704
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
imp 703 22905
imp 22906 89
imp 22907 119
imp 22900 22908
all 22909
all 22910
all 22911
spec 717 282 3244
spec 22912 142 22913
spec 22893 17 22914
spec 22862 1 22915
spec 22832 5 22916
= 649 282
imp 22918 89
all 22919
imp 22920 89
imp 22803 22830
imp 22921 22922
imp 770 22270
all 22924
spec 22925 17 3244
spec 22923 1 22926
mp 9060 22927 3244
mp 22757 22928 3244
mp 21170 22917 22929
mp 21336 22930 3244
subst 22803 1 5 22931 3244
mp 22788 3244 22932
intro 22933
gen 22934
mp 22759 22776 22935
intro 22936
dne 22937
intro 22938
intro 22939
intro 22940
gen 22941
gen 22942
gen 22943
gen 22944
gen 22945
gen 22946
gen 22947
mp 844 22742 22948
intro 22949
imp 451 371
imp 332 22951
all 22952
+ 282 17
+ 22954 1
= 22955 5
imp 22956 89
all 22957
imp 22958 89
imp 22959 89
imp 22953 22960
imp 22961 89
imp 22962 89
imp 332 22963
imp 22964 89
imp 22965 89
all 22966
+ 599 127
+ 22968 1
= 22969 5
imp 22970 89
all 22971
imp 22972 89
imp 22973 89
imp 374 22974
imp 22975 89
imp 22976 89
imp 332 22977
imp 22978 89
imp 22979 89
all 22980
imp 22981 89
spec 384 128 3244
spec 22982 5 22983
imp 819 281
imp 935 22985
all 22986
all 22987
imp 22988 89
imp 1144 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
all 22995
imp 22996 89
imp 786 737
imp 770 22998
all 22999
all 23000
imp 23001 89
all 23002
imp 18566 371
imp 332 23004
all 23005
imp 819 737
imp 935 23007
all 23008
all 23009
imp 23010 89
all 23011
imp 23012 89
imp 15943 23013
imp 23006 23014
imp 332 23015
imp 22269 737
imp 598 23017
all 23018
all 23019
imp 23020 89
all 23021
imp 23022 89
imp 18643 23023
imp 374 23024
imp 332 23025
all 23026
= 1538 608
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
imp 605 23032
imp 23033 89
imp 23034 737
imp 598 23035
all 23036
all 23037
imp 23038 89
all 23039
imp 23040 89
imp 21215 23041
imp 374 23042
imp 332 23043
all 23044
all 23045
spec 750 142 3244
spec 23046 127 23047
spec 23027 17 23048
spec 23016 1 23049
mp 332 23050 3244
mp 22953 23051 3244
= 1407 22954
imp 23053 89
all 23054
imp 23055 89
= 1530 22968
imp 23057 89
all 23058
imp 23059 89
imp 22973 15943
imp 23060 23061
imp 123 18643
imp 5272 23063
all 23064
spec 140 142 3244
spec 23065 17431 23066
spec 23062 1 23067
= 17431 17431
spec 23054 5 3244
refl 17431
law 23071
mp 23069 23070 23072
intro 23073
mp 23056 23068 23074
mp 22959 23075 3244
mp 7359 23052 23076
= 7099 1248
imp 23078 89
all 23079
imp 23080 89
+ 1253 282
= 17 23082
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
imp 23081 23087
imp 23088 89
imp 22269 281
imp 1243 23090
all 23091
all 23092
imp 23093 89
imp 23089 23094
imp 23095 89
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
all 23100
imp 23101 89
s 12086
= 649 23103
imp 23104 89
all 23105
imp 23106 89
* 1 23103
+ 23108 142
= 5 23109
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
imp 23107 23114
imp 23115 89
= 142 21923
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
imp 21921 23121
imp 23122 89
= 127 21923
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
imp 21921 23128
imp 23129 89
imp 23123 23130
imp 935 23131
all 23132
all 23133
imp 23134 89
imp 23116 23135
imp 23136 89
imp 23137 89
all 23138
imp 18566 503
imp 332 23140
all 23141
imp 15947 584
imp 332 23143
all 23144
* 876 142
s 23146
= 184 23147
imp 23148 89
all 23149
imp 23150 89
* 1 23147
+ 23152 17
= 5 23153
imp 23154 89
all 23155
imp 23156 89
imp 23157 89
imp 23151 23158
imp 23159 89
= 282 608
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
imp 605 23165
imp 23166 89
imp 23167 622
imp 1243 23168
all 23169
all 23170
imp 23171 89
imp 23160 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
imp 367 23177
imp 23145 23178
imp 580 23179
imp 367 455
imp 332 23181
all 23182
= 5 21329
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
imp 21328 23188
imp 23189 89
= 599 779
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
imp 776 23195
imp 23196 89
= 127 779
imp 23198 89
all 23199
imp 23200 89
imp 23201 89
imp 776 23202
imp 23203 89
imp 23197 23204
imp 598 23205
all 23206
all 23207
imp 23208 89
imp 23190 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
imp 451 23214
imp 23183 23215
imp 447 23216
all 23217
spec 638 1 3244
spec 637 5 23219
spec 23218 127 23220
spec 23180 17 23221
mp 328 23222 3244
mp 23142 23223 3244
= 22969 17
imp 23225 89
all 23226
imp 23227 89
= 128 22968
imp 23229 89
all 23230
imp 23231 89
+ 606 142
= 143 23233
imp 23234 89
all 23235
imp 23236 89
+ 23233 1
= 23238 5
imp 23239 89
all 23240
imp 23241 89
imp 23242 722
imp 23237 23243
spec 18381 22954 18382
spec 23244 5 23245
+ 17 282
= 23247 22954
spec 23230 282 3244
spec 10954 282 10955
mp 23248 23249 23250
intro 23251
mp 23232 23246 23252
mp 23228 23253 3244
mp 132 23224 23254
= 8455 1361
imp 23256 89
all 23257
imp 23258 89
+ 1366 599
= 17 23260
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
imp 23259 23265
imp 23266 89
imp 22292 281
imp 1355 23268
all 23269
all 23270
imp 23271 89
imp 23267 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
all 23278
imp 23279 89
spec 23278 1 3244
imp 819 23130
imp 935 23282
all 23283
all 23284
imp 23285 89
imp 23116 23286
imp 23287 89
spec 23097 17 3244
mp 23116 3244 3244
= 282 22196
imp 23291 89
all 23292
imp 23293 89
imp 23294 89
imp 22194 23295
imp 23296 89
= 142 22196
imp 23298 89
all 23299
imp 23300 89
imp 23301 89
imp 22194 23302
imp 23303 89
imp 23297 23304
imp 15741 23305
= 282 779
imp 23307 89
all 23308
imp 23309 89
imp 23310 89
imp 776 23311
imp 23312 89
imp 23197 23313
imp 1355 23314
all 23315
spec 23316 5 3244
spec 23306 1 23317
mp 935 23318 3244
* 386 810
s 23320
= 7 23321
imp 23322 89
all 23323
imp 23324 89
* 1 23321
+ 23326 5
= 1312 23327
imp 23328 89
all 23329
imp 23330 89
imp 23331 89
imp 23325 23332
imp 23333 89
imp 23334 23297
imp 15741 23335
imp 22292 23197
imp 1355 23337
all 23338
spec 23339 5 3244
spec 23336 1 23340
mp 935 23341 3244
mp 819 23342 3244
mp 23123 23319 23343
intro 23344
intro 23345
gen 23346
gen 23347
mp 23285 23290 23348
intro 23349
mp 23288 23289 23350
intro 23351
mp 23099 23281 23352
intro 23353
intro 23354
mp 23134 3244 3244
intro 23356
intro 23357
mp 23136 3244 23358
intro 23359
dne 23360
mp 23134 23355 23361
intro 23362
intro 23290
intro 23364
mp 23136 3244 23365
intro 23366
dne 23367
mp 23116 23363 23368
intro 23369
mp 23137 23370 3244
mp 23280 3244 23371
intro 23372
gen 23373
mp 23139 23255 23374
intro 23375
dne 23376
mp 23102 3244 23377
intro 23378
gen 23379
mp 23003 23077 23380
intro 23381
dne 23382
intro 23383
mp 22959 3244 3244
intro 23385
intro 23386
mp 22961 3244 23387
intro 23388
dne 23389
mp 22959 23384 23390
intro 23391
mp 22953 3244 3244
intro 23393
intro 23394
mp 22961 3244 23395
intro 23396
dne 23397
mp 22953 23392 23398
intro 23399
mp 22962 3244 3244
intro 23401
intro 23402
mp 22964 3244 23403
intro 23404
dne 23405
mp 22962 23400 23406
intro 23407
mp 332 3244 3244
intro 23409
intro 23410
mp 22964 3244 23411
intro 23412
dne 23413
mp 332 23408 23414
intro 23415
mp 22965 23416 3244
mp 22997 3244 23417
intro 23418
gen 23419
mp 22967 22984 23420
intro 23421
dne 23422
gen 23423
gen 23424
gen 23425
gen 23426
mp 803 22950 23427
intro 23428
imp 786 23130
imp 2022 23430
all 23431
all 23432
imp 23433 89
all 23434
imp 23435 89
imp 367 23436
all 23437
spec 23437 5 3244
mp 5035 23439 5106
intro 23440
= 184 648
imp 23442 89
all 23443
imp 23444 89
imp 23445 23430
all 23446
all 23447
imp 23448 89
all 23449
imp 23450 89
imp 510 23451
imp 23437 23452
all 23453
imp 266 738
all 23455
all 23456
imp 23457 89
all 23458
imp 23459 89
imp 5082 23460
ind 23437
= 0 274
imp 23463 89
all 23464
imp 23465 89
imp 23466 89
imp 272 23467
imp 23468 89
imp 21930 23469
imp 266 23470
all 23471
all 23472
spec 23458 0 3244
= 752 0
imp 23475 89
all 23476
imp 23477 89
imp 112 4747
imp 23478 23479
spec 8634 0 8635
spec 23480 5 23481
mp 266 23482 3244
mp 5082 23483 5084
mp 9117 9118 23484
intro 23485
dne 23486
intro 23487
intro 23488
gen 23489
gen 23490
mp 23473 23474 23491
intro 23492
intro 23493
mp 23461 23462 23494
mp 367 3244 3244
= 184 650
imp 23497 89
all 23498
imp 23499 89
imp 819 622
imp 23500 23501
all 23502
all 23503
imp 23504 89
all 23505
imp 23506 89
imp 22203 89
all 23508
imp 786 89
all 23510
imp 23511 89
= 810 274
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
imp 272 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
all 23522
spec 423 282 3244
spec 23523 142 23524
spec 23512 5 23525
imp 22269 23204
imp 880 23527
all 23528
all 23529
imp 23530 89
all 23531
imp 23532 89
s 10102
= 184 23534
imp 23535 89
all 23536
imp 23537 89
* 1 23534
+ 23539 17
= 5 23540
imp 23541 89
all 23542
imp 23543 89
imp 23544 89
imp 23538 23545
imp 23546 89
imp 23313 23204
imp 770 23548
all 23549
all 23550
imp 23551 89
imp 23547 23552
imp 23553 89
imp 23554 89
all 23555
imp 18566 2073
imp 332 23557
all 23558
s 10109
= 184 23560
imp 23561 89
all 23562
imp 23563 89
* 1 23560
+ 23565 17
= 5 23566
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
imp 23564 23571
imp 23572 89
= 599 812
imp 23574 89
all 23575
imp 23576 89
imp 23577 89
imp 809 23578
imp 23579 89
= 127 812
imp 23581 89
all 23582
imp 23583 89
imp 23584 89
imp 809 23585
imp 23586 89
imp 23580 23587
imp 935 23588
all 23589
all 23590
imp 23591 89
imp 23573 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
imp 18566 23597
imp 23559 23598
imp 15110 23599
imp 367 2459
imp 332 23601
all 23602
= 5 22781
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
imp 22780 23608
imp 23609 89
= 606 22262
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
imp 22260 23615
imp 23616 89
= 127 22262
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 22260 23622
imp 23623 89
imp 23617 23624
imp 598 23625
all 23626
all 23627
imp 23628 89
imp 23610 23629
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
imp 15947 23634
imp 23603 23635
imp 15139 23636
all 23637
= 777 608
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
imp 605 23643
imp 23644 89
imp 23645 622
imp 598 23646
all 23647
all 23648
imp 23649 89
imp 594 23650
imp 23651 89
imp 23652 89
all 23653
imp 23654 89
imp 367 23655
imp 587 23656
imp 580 23657
all 23658
all 23659
spec 638 5 3244
spec 23660 127 23661
spec 23638 17 23662
spec 23600 1 23663
mp 447 23664 3244
= 8 606
imp 23666 89
all 23667
imp 23668 89
imp 23669 2073
imp 332 23670
spec 23671 1 3244
mp 332 23672 3244
= 143 599
imp 23674 89
all 23675
imp 23676 89
imp 7359 123
imp 15040 23678
spec 140 1 3244
spec 139 127 23680
spec 23679 282 23681
mp 451 23682 3244
mp 23677 23683 3244
mp 15947 23673 23684
intro 23685
intro 23686
gen 23687
mp 458 23665 23688
= 2187 142
imp 23690 89
all 23691
imp 23692 89
imp 21215 123
imp 22409 23694
spec 139 599 23680
spec 23695 127 23696
* 648 606
s 23698
= 7 23699
imp 23700 89
all 23701
imp 23702 89
* 1 23699
+ 23704 5
= 777 23705
imp 23706 89
all 23707
imp 23708 89
imp 23709 89
imp 23703 23710
imp 23711 89
= 8 777
imp 23713 89
all 23714
imp 23715 89
imp 23712 23716
= 8 810
imp 23718 89
all 23719
imp 23720 89
imp 819 23721
all 23722
= 8 1312
imp 23724 89
all 23725
imp 23726 89
imp 22769 23727
all 23728
all 23729
spec 643 599 3244
spec 23730 282 23731
spec 23723 17 23732
spec 23717 1 23733
mp 22203 23734 3244
mp 23669 23697 23735
mp 23693 23736 3244
mp 451 23689 23737
imp 22292 23587
imp 9841 23739
all 23740
all 23741
imp 23742 89
all 23743
imp 23744 89
spec 23743 1 3244
= 5 282
imp 23747 89
= 752 606
imp 23749 89
all 23750
imp 23751 89
= 599 22882
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
imp 22881 23757
imp 23758 89
= 142 22882
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
imp 22881 23764
imp 23765 89
imp 23759 23766
imp 23752 23767
= 282 22262
imp 23769 89
all 23770
imp 23771 89
imp 23772 89
imp 22260 23773
imp 23774 89
imp 23617 23775
imp 1243 23776
all 23777
spec 23778 5 3244
spec 23768 1 23779
mp 770 23780 3244
* 386 1312
s 23782
= 7 23783
imp 23784 89
all 23785
imp 23786 89
* 1 23783
+ 23788 5
= 1538 23789
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 23787 23794
imp 23795 89
imp 23796 23759
imp 23752 23797
imp 22316 23617
imp 1243 23799
all 23800
spec 23801 5 3244
spec 23798 1 23802
mp 770 23803 3244
mp 22269 23804 3244
mp 23313 23781 23805
intro 23806
spec 22411 282 22412
spec 6994 282 6995
mp 880 23809 3244
mp 15045 23808 23810
mp 23748 23811 3244
mp 770 23807 23812
mp 23204 3244 23813
intro 23814
* 6 777
s 23816
= 184 23817
imp 23818 89
all 23819
imp 23820 89
* 1 23817
+ 23822 17
= 142 23823
imp 23824 89
all 23825
imp 23826 89
imp 23827 89
imp 23821 23828
imp 23829 89
subst 1026 5 282 3244 6969
* 876 810
s 23832
= 7 23833
imp 23834 89
all 23835
imp 23836 89
* 1 23833
+ 23838 5
= 1312 23839
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
imp 23837 23844
imp 23845 89
* 1359 777
s 23847
= 7 23848
imp 23849 89
all 23850
imp 23851 89
* 1 23848
+ 23853 5
= 142 23854
imp 23855 89
all 23856
imp 23857 89
imp 23858 89
imp 23852 23859
imp 23860 89
= 649 23833
imp 23862 89
all 23863
imp 23864 89
+ 23838 142
= 1312 23866
imp 23867 89
all 23868
imp 23869 89
imp 23870 89
imp 23865 23871
imp 23872 89
* 1359 1312
s 23874
= 7099 23875
imp 23876 89
all 23877
imp 23878 89
* 1 23875
+ 23880 282
= 1538 23881
imp 23882 89
all 23883
imp 23884 89
imp 23885 89
imp 23879 23886
imp 23887 89
= 7 23875
imp 23889 89
all 23890
imp 23891 89
+ 23880 5
= 1538 23893
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
imp 23892 23898
imp 23899 89
imp 23900 5113
imp 23888 23901
* 4322 1538
s 23903
= 184 23904
imp 23905 89
all 23906
imp 23907 89
* 1 23904
+ 23909 17
= 2194 23910
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
imp 23908 23915
imp 23916 89
= 7 23904
imp 23918 89
all 23919
imp 23920 89
+ 23909 5
= 2194 23922
imp 23923 89
all 23924
imp 23925 89
imp 23926 89
imp 23921 23927
imp 23928 89
imp 23929 119
imp 23917 23930
all 23931
* 386 2194
s 23933
= 184 23934
imp 23935 89
all 23936
imp 23937 89
* 1 23934
+ 23939 17
= 4117 23940
imp 23941 89
all 23942
imp 23943 89
imp 23944 89
imp 23938 23945
imp 23946 89
= 7 23934
imp 23948 89
all 23949
imp 23950 89
+ 23939 5
= 4117 23952
imp 23953 89
all 23954
imp 23955 89
imp 23956 89
imp 23951 23957
imp 23958 89
imp 23959 119
imp 23947 23960
all 23961
all 23962
= 4194 549
imp 23964 89
all 23965
imp 23966 89
imp 23967 89
imp 547 23968
imp 23969 89
= 4194 704
imp 23971 89
all 23972
imp 23973 89
imp 23974 89
imp 703 23975
imp 23976 89
imp 23977 119
imp 23970 23978
all 23979
all 23980
all 23981
spec 717 810 3244
spec 23982 777 23983
spec 23963 282 23984
spec 23932 127 23985
spec 23902 1 23986
mp 23873 23987 3244
mp 23846 23988 3244
subst 23861 127 1 23989 3244
intro 23990
* 6 1312
s 23992
= 184 23993
imp 23994 89
all 23995
imp 23996 89
* 1 23993
+ 23998 17
= 1538 23999
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
imp 23997 24004
imp 24005 89
refl 282
law 24007
subst 2460 282 5 23831 24008
subst 24006 5 282 24009 3244
mp 23846 23991 24010
subst 23830 282 5 23831 24011
mp 23204 3244 24012
intro 24013
mp 23748 23815 24014
intro 24015
dne 24016
intro 24017
intro 24018
gen 24019
gen 24020
mp 23530 23746 24021
intro 24022
intro 24023
mp 23551 3244 3244
intro 24025
intro 24026
mp 23553 3244 24027
intro 24028
dne 24029
mp 23551 24024 24030
intro 24031
mp 23547 3244 3244
intro 24033
intro 24034
mp 23553 3244 24035
intro 24036
dne 24037
mp 23547 24032 24038
intro 24039
mp 23554 24040 3244
mp 23745 3244 24041
intro 24042
gen 24043
mp 23556 23738 24044
intro 24045
dne 24046
mp 23533 3244 24047
intro 24048
gen 24049
mp 23509 23526 24050
intro 24051
dne 24052
mp 23507 3244 24053
intro 24054
gen 24055
mp 23435 23496 24056
intro 24057
dne 24058
intro 24059
imp 201 123
imp 9461 24061
spec 139 208 23680
spec 24062 17 24063
spec 117 1 3244
mp 117 24064 24065
mp 510 24066 3244
mp 367 24060 24067
intro 24068
intro 24069
gen 24070
mp 23454 23495 24071
mp 23438 23441 24072
intro 24073
intro 24074
intro 24075
gen 24076
gen 24077
gen 24078
gen 24079
mp 751 23429 24080
intro 24081
+ 557 5
= 24083 282
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
imp 703 24088
imp 24089 89
+ 557 17
= 24091 282
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
imp 547 24096
imp 24097 89
= 752 23534
imp 24099 89
all 24100
imp 24101 89
* 23534 1
+ 24103 127
= 24104 599
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
imp 24102 24109
imp 24110 89
= 7 23534
imp 24112 89
all 24113
imp 24114 89
+ 24103 5
= 24116 599
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 24115 24121
imp 24122 89
imp 24123 1980
imp 24111 24124
* 23560 1
+ 24126 17
= 24127 606
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
imp 23564 24132
imp 24133 89
= 7 23560
imp 24135 89
all 24136
imp 24137 89
+ 24126 5
= 24139 606
imp 24140 89
all 24141
imp 24142 89
imp 24143 89
imp 24138 24144
imp 24145 89
imp 24146 119
imp 24134 24147
all 24148
= 674 777
imp 24150 89
all 24151
imp 24152 89
imp 24153 89
imp 673 24154
imp 24155 89
= 392 777
imp 24157 89
all 24158
imp 24159 89
imp 24160 89
imp 390 24161
imp 24162 89
imp 24163 119
imp 24156 24164
all 24165
all 24166
spec 693 142 3244
spec 24167 267 24168
spec 24149 5 24169
spec 24125 1 24170
+ 23539 5
= 599 24172
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
imp 24115 24177
imp 24178 89
imp 24179 24123
* 601 1
+ 24181 5
= 24182 606
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 605 24187
imp 24188 89
imp 615 24189
all 24190
= 777 274
imp 24192 89
all 24193
imp 24194 89
imp 24195 89
imp 272 24196
imp 24197 89
= 406 777
imp 24199 89
all 24200
imp 24201 89
imp 24202 89
imp 272 24203
imp 24204 89
imp 24198 24205
all 24206
all 24207
spec 698 142 3244
spec 24208 127 24209
spec 24191 17 24210
spec 24180 5 24211
mp 556 24212 3244
mp 24098 24171 24213
spec 24180 1 24211
mp 711 24215 3244
mp 24090 24214 24216
intro 24217
intro 24218
gen 24219
gen 24220
gen 24221
gen 24222
gen 24223
mp 718 24082 24224
intro 24225
mp 272 3244 3244
intro 24227
intro 24228
mp 280 3244 24229
intro 24230
dne 24231
mp 272 3244 24232
mp 278 3244 3244
intro 24234
intro 24235
mp 280 3244 24236
intro 24237
dne 24238
spec 24093 1 3244
* 515 5
+ 24241 17
= 24242 1
subst 2595 142 274 3244 16070
= 24242 42
= 557 548
spec 66 268 3244
spec 24246 1 24247
refl 406
law 24249
subst 24245 405 273 24248 24250
subst 24243 274 142 24244 24251
mp 407 24240 24252
intro 24253
mp 24095 3244 24254
intro 24255
gen 24256
mp 277 24239 24257
intro 24258
dne 24259
mp 410 24233 24260
intro 24261
intro 24262
gen 24263
gen 24264
gen 24265
gen 24266
mp 699 24226 24267
intro 24268
imp 660 89
all 24270
+ 655 17
= 656 24272
= 6761 10953
imp 24274 7530
spec 16062 17 16063
spec 24275 655 24276
+ 8521 142
= 24278 1
= 599 1
* 650 1
+ 24281 127
+ 8521 127
= 24282 24283
= 752 650
imp 24285 89
all 24286
imp 24287 89
= 649 876
imp 24289 89
all 24290
imp 24291 89
+ 955 127
= 24293 599
+ 24281 142
= 24295 599
imp 24296 219
imp 24294 24297
imp 24292 24298
= 7099 1359
imp 24300 89
all 24301
imp 24302 89
+ 1247 142
= 24304 606
* 876 1
+ 24306 282
= 24307 606
imp 24308 219
imp 24305 24309
imp 24303 24310
all 24311
= 8455 4322
imp 24313 89
all 24314
imp 24315 89
+ 1360 282
= 24317 777
* 1359 1
+ 24319 17
= 24320 777
imp 24321 219
imp 24318 24322
imp 24316 24323
all 24324
all 24325
= 649 6255
imp 24327 89
all 24328
imp 24329 89
+ 4323 127
= 24331 810
* 4322 1
+ 24333 17
= 24334 810
imp 24335 219
imp 24332 24336
imp 24330 24337
all 24338
all 24339
all 24340
all 15993
spec 668 282 3244
spec 24342 142 24343
spec 24341 17 24344
spec 24326 127 24345
spec 24312 1 24346
spec 24299 5 24347
mp 24288 24348 3244
mp 660 24349 3244
mp 657 24350 3244
mp 123 18301 24351
= 7099 876
imp 24353 89
all 24354
imp 24355 89
= 24278 599
= 24282 599
imp 24358 367
imp 24357 24359
imp 24356 24360
= 8455 1359
imp 24362 89
all 24363
imp 24364 89
+ 1247 282
= 24366 606
+ 24306 142
= 24368 606
imp 24369 219
imp 24367 24370
imp 24365 24371
all 24372
= 12376 4322
imp 24374 89
all 24375
imp 24376 89
+ 1360 599
= 24378 777
imp 24379 24322
imp 24377 24380
all 24381
all 24382
spec 24341 127 24344
spec 24383 17 24384
spec 24373 5 24385
spec 24361 1 24386
mp 654 24387 3244
mp 657 24388 3244
mp 660 24389 3244
mp 219 24352 24390
subst 1026 5 1 24391 6969
subst 2641 1 5 24392 3548
refl 24272
law 24394
subst 24284 5 1 24393 24395
= 1 24293
refl 659
law 24398
subst 24397 659 282 3244 24399
subst 24280 659 24272 24396 24400
subst 24279 282 24272 24401 3244
mp 24273 24277 24402
mp 7487 3244 24403
intro 24404
gen 24405
mp 24271 3244 24406
intro 24407
dne 24408
mp 37 3244 24409
intro 24410
gen 24411
mp 677 3244 24412
intro 24413
dne 24414
intro 24415
mp 685 3244 3244
intro 24417
intro 24418
mp 687 3244 24419
intro 24420
dne 24421
mp 685 24416 24422
intro 24423
mp 390 3244 3244
intro 24425
intro 24426
mp 687 3244 24427
intro 24428
dne 24429
mp 390 24424 24430
intro 24431
mp 688 24432 3244
intro 24433
mp 678 3244 3244
intro 24435
intro 24436
mp 680 3244 24437
intro 24438
dne 24439
mp 678 24434 24440
intro 24441
intro 18049
intro 24443
mp 680 3244 24444
intro 24445
dne 24446
mp 673 24442 24447
intro 24448
mp 681 24449 3244
intro 24450
intro 24451
gen 24452
gen 24453
gen 24454
gen 24455
mp 694 24269 24456
intro 24457
s 24278
+ 24459 1
= 24460 24278
imp 24461 89
all 24462
imp 24463 89
spec 196 656 3244
+ 24293 1
= 24466 24278
imp 24467 89
all 24468
imp 24469 89
= 24460 24293
imp 24471 89
all 24472
imp 24473 89
+ 21374 282
s 24475
+ 24476 1
+ 8534 142
= 24477 24478
imp 24479 89
all 24480
imp 24481 89
+ 24478 1
= 24483 5
imp 24484 89
all 24485
imp 24486 89
= 24477 5
imp 24488 89
all 24489
imp 24490 89
imp 24487 24491
imp 24482 24492
* 1359 142
+ 24494 599
s 24495
+ 24496 1
= 24497 17
imp 24498 89
all 24499
imp 24500 89
= 24497 5
imp 24502 89
all 24503
imp 24504 89
imp 123 24505
imp 24501 24506
all 24507
s 656
spec 140 24509 3244
spec 24508 659 24510
spec 24493 656 24511
+ 8521 650
+ 24513 1
= 24514 24293
imp 24515 89
all 24516
imp 24517 89
= 24460 24513
imp 24519 89
all 24520
imp 24521 89
+ 21374 876
= 24477 24523
imp 24524 89
all 24525
imp 24526 89
+ 24523 1
= 24528 5
imp 24529 89
all 24530
imp 24531 89
imp 24532 24491
imp 24527 24533
+ 655 648
spec 24508 24535 24510
spec 24534 659 24536
+ 8521 648
+ 24538 1
= 24539 24513
imp 24540 89
all 24541
imp 24542 89
= 24460 24538
imp 24544 89
all 24545
imp 24546 89
+ 21374 650
= 24477 24548
imp 24549 89
all 24550
imp 24551 89
+ 24548 1
= 24553 5
imp 24554 89
all 24555
imp 24556 89
imp 24557 24491
imp 24552 24558
+ 655 386
spec 24508 24560 24510
spec 24559 24535 24561
= 24509 24560
= 24459 1
imp 24564 24491
spec 125 24509 3244
spec 24565 24560 24566
= 1 24538
addS 655 127
law 24569
refl 24560
law 24571
subst 24568 24560 24509 24570 24572
mp 24563 24567 24573
mp 24547 24562 24574
= 8522 8521
imp 24576 89
all 24577
imp 24578 89
+ 21374 1
= 24580 21374
imp 24581 89
all 24582
imp 24583 89
+ 21374 5
= 24553 24585
imp 24586 89
all 24587
imp 24588 89
imp 8452 24589
imp 24584 24590
+ 24494 1
= 24592 24494
imp 24593 89
all 24594
imp 24595 89
+ 24494 17
+ 24597 1
+ 24494 5
= 24598 24599
imp 24600 89
all 24601
imp 24602 89
imp 123 24603
imp 24596 24604
all 24605
+ 22582 1
= 24607 127
imp 24608 89
all 24609
imp 24610 89
+ 22582 17
+ 24612 1
= 24613 150
imp 24614 89
all 24615
imp 24616 89
imp 123 24617
imp 24611 24618
all 24619
all 24620
spec 159 655 3244
spec 24621 655 24622
spec 24606 386 24623
spec 24591 648 24624
spec 107 655 3244
mp 24579 24625 24626
mp 654 24627 3244
mp 24543 24575 24628
mp 24522 24537 24629
+ 955 1
= 24631 24293
imp 24632 89
all 24633
imp 24634 89
= 24514 955
imp 24636 89
all 24637
imp 24638 89
= 24528 8534
imp 24640 89
all 24641
imp 24642 89
= 8535 5
imp 24644 89
all 24645
imp 24646 89
imp 24647 24532
imp 24643 24648
+ 24494 1359
+ 24650 1
= 24651 17
imp 24652 89
all 24653
imp 24654 89
= 24651 5
imp 24656 89
all 24657
imp 24658 89
imp 123 24659
imp 24655 24660
all 24661
spec 140 24535 3244
spec 24662 658 24663
spec 24649 659 24664
* 650 183
+ 24666 1
= 24667 955
imp 24668 89
all 24669
imp 24670 89
= 24514 24666
imp 24672 89
all 24673
imp 24674 89
* 876 386
= 24528 24676
imp 24677 89
all 24678
imp 24679 89
+ 24676 1
= 24681 5
imp 24682 89
all 24683
imp 24684 89
imp 24685 24532
imp 24680 24686
* 648 6
spec 24662 24688 24663
spec 24687 658 24689
= 24535 24688
= 24513 1
imp 24692 24532
spec 125 24535 3244
spec 24693 24688 24694
= 1 24666
mulS 648 5
law 24697
refl 24688
law 24699
subst 24696 24688 24535 24698 24700
mp 24691 24695 24701
mp 24675 24690 24702
= 24681 1247
imp 24704 89
all 24705
imp 24706 89
imp 4747 24707
imp 21373 24708
= 12376 1359
imp 24710 89
all 24711
imp 24712 89
= 12382 1360
imp 24714 89
all 24715
imp 24716 89
imp 123 24717
imp 24713 24718
all 24719
= 22482 127
imp 24721 89
all 24722
imp 24723 89
* 4322 17
+ 24725 1
= 24726 163
imp 24727 89
all 24728
imp 24729 89
imp 123 24730
imp 24724 24731
all 24732
all 24733
spec 172 648 3244
spec 24734 648 24735
spec 24720 6 24736
spec 24709 1 24737
mp 21369 24738 21407
mp 201 24739 3244
mp 24671 24703 24740
mp 24639 24665 24741
= 659 659
spec 24633 17 3244
mp 24743 24744 24399
intro 24745
mp 24635 24742 24746
mp 24518 24630 24747
mp 24474 24512 24748
= 659 656
= 24293 1
imp 24751 24487
spec 125 659 3244
spec 24752 656 24753
= 1 24278
refl 656
law 24756
subst 24755 656 282 3244 24757
subst 24751 282 656 24758 3244
mp 24750 24754 24759
mp 24470 24749 24760
mp 24464 24465 24761
intro 24762
mp 201 24763 9668
intro 24764
dne 24765
intro 24766
intro 24767
intro 24768
gen 24769
gen 24770
gen 24771
gen 24772
gen 24773
gen 24774
mp 669 24458 24775
intro 24776
mp 219 9739 17765
subst 2641 1 5 3244 3548
mp 119 3871 24779
mp 123 3244 24780
intro 24781
mp 2649 24778 24782
intro 24783
gen 24784
gen 24785
mp 647 24777 24786
intro 24787
+ 5 273
= 24789 142
spec 15038 273 3244
* 5 515
+ 17 24792
= 24793 1
spec 15563 273 15564
subst 24794 274 142 24244 24795
mp 24790 24791 24796
intro 24797
mp 15040 3244 24798
intro 24799
gen 24800
mp 277 24239 24801
intro 24802
dne 24803
intro 24804
gen 24805
gen 24806
gen 24807
gen 24808
mp 644 24788 24809
intro 24810
s 16017
* 24812 1
* 23534 17
s 24814
= 24813 24815
imp 24816 89
all 24817
imp 24818 89
imp 1933 24819
all 24820
imp 24821 89
all 24822
imp 219 455
imp 332 24824
all 24825
* 6 599
s 24827
* 24828 1
* 22190 17
s 24830
= 24829 24831
imp 24832 89
all 24833
imp 24834 89
imp 510 24835
all 24836
imp 24837 89
all 24838
imp 24839 89
imp 24826 24840
imp 447 24841
spec 529 17 3244
spec 24842 5 24843
mp 580 24844 3244
mp 587 24845 3244
+ 23539 127
= 5 24847
imp 24848 89
all 24849
imp 24850 89
imp 24851 89
imp 24102 24852
imp 24853 89
imp 786 23204
imp 770 24855
all 24856
all 24857
imp 24858 89
imp 24854 24859
imp 24860 89
imp 24861 89
all 24862
imp 24863 89
s 24241
* 514 282
+ 24866 17
* 24865 24867
+ 282 24868
= 24869 549
imp 24870 89
all 24871
imp 24872 89
imp 24873 89
imp 547 24874
imp 24875 89
* 23560 127
s 24877
* 10109 606
+ 24879 142
* 24878 24880
+ 606 24881
= 24882 608
imp 24883 89
all 24884
imp 24885 89
imp 24886 89
imp 605 24887
imp 24888 89
imp 615 24889
imp 598 24890
all 24891
all 24892
imp 24893 89
imp 24876 24894
imp 24895 89
s 405
* 267 142
+ 24898 5
* 24897 24899
+ 142 24900
spec 24862 24901 3244
= 25 514
imp 24903 89
all 24904
imp 24905 89
spec 8638 267 8639
= 143 514
imp 24908 89
all 24909
imp 24910 89
imp 7359 136
imp 15939 24912
imp 123 722
imp 1392 24914
all 24915
spec 140 5 3244
spec 24916 127 24917
spec 24913 267 24918
mp 14956 24919 3244
+ 22095 1
= 24921 514
imp 24922 89
all 24923
imp 24924 89
= 143 22095
imp 24926 89
all 24927
imp 24928 89
= 1407 10122
imp 24930 89
all 24931
imp 24932 89
+ 10122 1
= 24934 5
imp 24935 89
all 24936
imp 24937 89
imp 24938 7359
imp 24933 24939
imp 123 15943
imp 7791 24941
all 24942
spec 140 127 3244
spec 24943 5036 24944
spec 24940 267 24945
= 127 5036
spec 17641 5036 17642
= 1 22095
spec 56 127 3244
refl 5036
law 24951
subst 24949 5036 127 24950 24952
mp 24947 24948 24953
mp 24929 24946 24954
= 24934 655
imp 24956 89
all 24957
imp 24958 89
imp 7359 24959
imp 15899 24960
= 319 650
imp 24962 89
all 24963
imp 24964 89
+ 5046 1
= 24966 955
imp 24967 89
all 24968
imp 24969 89
imp 123 24970
imp 24965 24971
all 24972
= 24966 163
imp 24974 89
all 24975
imp 24976 89
imp 123 24977
imp 580 24978
all 24979
all 24980
spec 172 51 3244
spec 24981 183 24982
spec 24973 127 24983
spec 24961 127 24984
spec 323 17 3244
mp 15895 24985 24986
spec 107 127 3244
mp 8897 24987 24988
mp 24925 24955 24989
mp 24911 24920 24990
mp 24906 24907 24991
mp 547 3244 24992
* 1 24899
+ 24994 142
* 24995 268
+ 24996 5
= 24901 24997
spec 24871 24995 3244
s 557
* 25000 24867
+ 282 25001
* 1 24867
+ 25003 282
* 25004 515
+ 25005 17
= 25002 25006
s 24103
* 10102 599
+ 25009 5
* 25008 25010
+ 599 25011
* 1 25010
+ 25013 599
* 25014 23534
+ 25015 5
= 25012 25016
all 25017
s 24126
* 10109 17
+ 25020 5
* 25019 25021
+ 17 25022
* 1 25021
+ 25024 17
* 25025 23560
+ 25026 5
= 25023 25027
all 25028
all 25029
spec 542 267 3244
spec 25030 142 25031
spec 25018 5 25032
spec 25007 1 25033
mp 24998 24999 25034
intro 25035
mp 24873 24993 25036
intro 25037
mp 24876 3244 25038
= 24181 24881
imp 25040 89
all 25041
imp 25042 89
* 22744 1
= 25044 5
imp 25045 89
all 25046
imp 25047 89
+ 777 5
= 25049 22781
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
imp 22780 25054
imp 25055 89
imp 25048 25056
imp 22788 25057
+ 25009 127
* 24815 25059
= 184 22790
imp 25061 89
all 25062
imp 25063 89
+ 22795 17
= 810 25065
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 25064 25070
imp 25071 89
* 22790 1
= 25073 5
imp 25074 89
all 25075
imp 25076 89
+ 810 5
= 25078 25065
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
imp 25064 25083
imp 25084 89
imp 25077 25085
imp 25072 25086
all 25087
= 184 23321
imp 25089 89
all 25090
imp 25091 89
+ 23326 17
= 1312 25093
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
imp 25092 25098
imp 25099 89
* 23321 1
= 25101 5
imp 25102 89
all 25103
imp 25104 89
+ 1312 5
= 25106 25093
imp 25107 89
all 25108
imp 25109 89
imp 25110 89
imp 25092 25111
imp 25112 89
imp 25105 25113
imp 25100 25114
all 25115
all 25116
= 1538 549
imp 25118 89
all 25119
imp 25120 89
imp 25121 89
imp 547 25122
imp 25123 89
+ 1538 5
= 25125 549
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
imp 547 25130
imp 25131 89
imp 561 25132
imp 25124 25133
all 25134
all 25135
all 25136
spec 575 599 3244
spec 25137 282 25138
spec 25117 5 25139
spec 25088 1 25140
spec 25058 25060 25141
mp 615 25142 3244
= 24181 24878
imp 25144 89
all 25145
imp 25146 89
* 876 606
s 25148
* 25149 142
s 25150
= 25044 25151
imp 25152 89
all 25153
imp 25154 89
* 25151 5
= 25044 25156
imp 25157 89
all 25158
imp 25159 89
imp 25155 25160
= 25073 17
imp 25162 89
all 25163
imp 25164 89
= 25073 69
imp 25166 89
all 25167
imp 25168 89
imp 25165 25169
all 25170
spec 352 24812 3244
spec 25171 24815 25172
spec 25161 25059 25173
* 6 606
s 25175
* 25176 1
= 25177 25151
imp 25178 89
all 25179
imp 25180 89
imp 5024 25181
spec 25182 5 3244
mp 598 25183 3244
mp 25147 25174 25184
mp 25043 25143 25185
intro 25186
intro 25187
gen 25188
gen 25189
mp 24893 25039 25190
intro 25191
mp 24896 24902 25192
intro 25193
mp 24864 3244 25194
intro 25195
gen 25196
mp 24823 24846 25197
intro 25198
dne 25199
intro 25200
intro 25201
intro 25202
gen 25203
gen 25204
gen 25205
gen 25206
mp 639 24811 25207
intro 25208
mp 547 3244 3244
intro 25210
intro 25211
mp 555 3244 25212
intro 25213
dne 25214
mp 547 3244 25215
mp 553 3244 3244
intro 25217
intro 25218
mp 555 3244 25219
intro 25220
dne 25221
= 13136 24847
imp 25223 89
all 25224
imp 25225 89
= 24103 17
imp 25227 89
all 25228
+ 606 127
+ 23565 142
= 25230 25231
imp 25232 89
all 25233
imp 25234 89
* 8 23534
+ 25236 127
= 13136 25237
spec 25233 8 3244
* 18 23560
+ 25240 142
= 10953 25241
* 5 23534
+ 25243 127
refl 599
law 25245
subst 2178 599 25244 3244 25246
* 17 23560
+ 25248 142
+ 25249 1
= 25250 25241
* 23560 5
= 1 25252
refl 24103
law 25254
subst 25253 24103 17 3244 25255
subst 1754 17 24103 25256 8698
+ 25249 25252
= 25258 1
* 1 10107
* 5 10107
+ 283 127
+ 25261 25262
+ 5 25263
+ 11257 25264
+ 25260 25265
+ 1 25266
= 1 25241
= 25241 1
+ 25261 283
+ 5 25270
+ 11257 25271
+ 25260 25272
+ 1 25273
+ 25274 127
* 5 10125
* 17 10125
+ 25277 16700
+ 17 25278
+ 1051 25279
+ 25276 25280
+ 5 25281
+ 25282 142
= 25283 1
+ 25273 127
+ 1 25285
+ 25281 142
+ 5 25287
= 25288 8
= 25287 1
+ 25272 127
+ 25260 25291
+ 25280 142
+ 25276 25293
+ 25276 1
= 25294 25295
= 25293 1
+ 25271 127
+ 11257 25298
+ 25279 142
+ 1051 25300
+ 1051 1
= 25301 25302
= 25300 1
+ 25270 127
+ 5 25305
+ 25278 142
+ 17 25307
= 25308 25
+ 25278 1
+ 16700 1
+ 25277 25311
= 25310 25312
* 127 10273
+ 25314 5
+ 25315 1
+ 25314 8
= 25316 25317
all 25318
spec 23 25261 3244
spec 25319 283 25320
spec 25313 127 25321
refl 25306
law 25323
subst 25309 25305 25263 25322 25324
+ 25279 1
+ 17 25310
= 25326 25327
+ 127 8
= 174 25329
all 25330
spec 23 5 3244
spec 25331 25270 25332
spec 25328 127 25333
subst 25304 25306 25264 25325 25334
refl 25299
law 25336
subst 25303 25298 25264 25335 25337
+ 25280 1
+ 1051 25326
= 25339 25340
+ 16818 5
+ 25342 1
+ 16818 8
= 25343 25344
all 25345
spec 23 11257 3244
spec 25346 25271 25347
spec 25341 127 25348
subst 25297 25299 25265 25338 25349
refl 25292
law 25351
subst 25296 25291 25265 25350 25352
+ 25281 1
+ 25276 25339
= 25354 25355
* 17 10273
+ 25357 5
+ 25358 1
+ 25357 8
= 25359 25360
all 25361
spec 23 25260 3244
spec 25362 25272 25363
spec 25356 127 25364
subst 25290 25292 25266 25353 25365
refl 25286
law 25367
subst 25289 25285 25266 25366 25368
+ 25282 1
+ 5 25354
= 25370 25371
spec 23 1 3244
spec 22 25273 25373
spec 25372 127 25374
subst 25284 25286 25267 25369 25375
= 25241 6761
= 25240 1
+ 51 10108
* 13 25379
+ 10125 599
+ 51 25381
* 17494 25382
= 25383 1
+ 25260 11257
+ 1 25385
+ 25386 25271
+ 25276 1051
+ 5 25388
+ 25389 25279
= 25390 1
+ 25385 25271
+ 1 25392
+ 25388 25279
+ 5 25394
= 25395 8
+ 25388 1
+ 25276 25302
= 25397 25398
spec 25362 11257 25363
spec 25399 25271 25400
refl 25393
law 25402
subst 25396 25392 25273 25401 25403
+ 25389 1
+ 5 25397
= 25405 25406
spec 22 25385 25373
spec 25407 25271 25408
subst 25391 25393 25274 25404 25409
* 1 25379
* 5 25379
+ 25411 25412
* 5 25382
* 17 25382
+ 25414 25415
= 25416 1
+ 25386 25412
+ 25389 25415
= 25419 25405
= 25415 1
* 5 10108
+ 9529 25422
* 17 25381
+ 14504 25424
= 25425 1
+ 5 25422
+ 17 25424
= 25428 25
+ 10125 1
* 17 25430
+ 25277 70
= 25431 25432
* 127 8
+ 163 341
= 25434 25435
all 25436
spec 74 5 3244
spec 25437 10107 25438
spec 25433 282 25439
refl 25427
law 25441
subst 25429 25422 25270 25440 25442
+ 1 25424
= 25425 25444
refl 25423
law 25446
subst 25445 9529 5 8712 25447
subst 25426 25427 25271 25443 25448
* 17 319
+ 14504 70
= 25450 25451
spec 25437 51 25438
spec 25452 10108 25453
subst 25421 25423 25271 25449 25454
refl 25418
law 25456
subst 25420 25412 25271 25455 25457
+ 1 25415
= 25416 25459
= 25414 1
* 1 10108
+ 52 25462
* 5 25381
+ 9529 25464
= 25465 1
+ 1 25462
+ 5 25464
= 25468 8
* 5 25430
+ 25276 59
= 25470 25471
spec 73 10107 9540
spec 25472 282 25473
refl 25467
law 25475
subst 25469 25462 25385 25474 25476
+ 1 25464
= 25465 25478
refl 25463
law 25480
subst 25479 52 1 9533 25481
subst 25466 25467 25386 25477 25482
spec 9539 10108 9541
subst 25461 25463 25386 25483 25484
refl 25413
law 25486
subst 25460 25411 25386 25485 25487
subst 25417 25418 25387 25458 25488
* 17494 1
+ 59 70
= 25490 25491
spec 80 1 3244
spec 79 5 25493
spec 25492 25379 25494
subst 25384 25413 25387 25489 25495
subst 25384 25387 25274 25410 25496
* 13 23534
* 17494 23560
= 25499 25490
= 23560 1
+ 10108 51
+ 25381 51
= 25503 1
+ 10107 10114
+ 10125 319
+ 51 25430
= 25506 25507
+ 10273 8
+ 10273 1
+ 5 25510
= 25509 25511
all 25512
spec 34 10107 3244
spec 25513 51 25514
spec 25508 282 25515
+ 10107 10144
+ 599 51
+ 10125 25518
= 25519 25430
spec 10119 51 10120
refl 25517
law 25522
subst 25520 10144 10114 25521 25523
+ 25381 1
+ 10125 1530
= 25525 25526
+ 10273 5
+ 25528 1
= 25529 25509
all 25530
spec 23 10107 3244
spec 25531 282 25532
spec 25527 51 25533
subst 25504 25517 25505 25524 25534
subst 25504 25505 25379 25516 25535
s 10108
= 1 25503
+ 10108 0
s 25539
+ 25381 0
s 25541
= 25542 208
add0 10108
law 25544
refl 25540
law 25546
subst 25543 25539 10108 25545 25547
addS 10108 0
law 25549
subst 25504 25540 25537 25548 25550
refl 25502
law 25552
subst 25538 25502 25537 25551 25553
= 23560 208
refl 23534
law 25556
subst 25555 10102 10108 10167 25557
subst 25501 25537 25502 25554 25558
subst 25501 25502 25379 25536 25559
refl 25498
law 25561
subst 25500 23534 25379 25560 25562
= 25240 23565
refl 25236
law 25565
subst 25564 8 13 17520 25566
subst 25378 25498 25380 25563 25567
subst 25378 25380 25274 25497 25568
refl 25237
law 25570
subst 25377 25236 25274 25569 25571
subst 25269 25275 25267 25376 25572
subst 25268 25237 25267 25573 25571
+ 25264 25386
+ 16700 142
+ 25277 25576
+ 17 25577
+ 25578 25389
= 25579 1
+ 11257 25263
+ 25260 25581
+ 1 25582
+ 5 25583
+ 1051 25577
+ 25276 25585
+ 5 25586
+ 17 25587
= 25588 1
+ 5 25582
+ 1 25590
+ 17 25586
+ 5 25592
= 25593 8
= 25592 1
+ 5 25581
+ 25260 25596
+ 17 25585
+ 25276 25598
= 25599 25295
+ 17 25302
+ 1051 25
= 25601 25602
+ 5 128
= 25329 25604
all 25605
spec 34 5 3244
spec 25606 11257 25607
spec 25603 25263 25608
refl 25597
law 25610
subst 25600 25596 25265 25609 25611
+ 17 25295
+ 25276 25
= 25613 25614
spec 25606 25260 25607
spec 25615 25581 25616
subst 25595 25597 25266 25612 25617
refl 25591
law 25619
subst 25594 25590 25266 25618 25620
spec 25606 1 25607
spec 32 25582 25622
subst 25589 25591 25267 25621 25623
+ 25263 25386
+ 5 25625
+ 25577 25389
+ 17 25627
= 25628 25
= 25627 1
+ 11257 25262
+ 25260 25631
+ 1 25632
+ 25261 25633
+ 1051 25576
+ 25276 25635
+ 5 25636
+ 25277 25637
= 25638 1
+ 25261 25632
+ 1 25640
+ 25277 25636
+ 5 25642
= 25643 8
= 25642 1
+ 25261 25631
+ 25260 25646
+ 25277 25635
+ 25276 25648
= 25649 25295
+ 25277 25302
+ 25277 1
+ 1051 25652
= 25651 25653
+ 25314 1
+ 5 25655
= 25317 25656
all 25657
spec 34 25261 3244
spec 25658 11257 25659
spec 25654 25262 25660
refl 25647
law 25662
subst 25650 25646 25581 25661 25663
+ 25277 25295
+ 25276 25652
= 25665 25666
spec 25658 25260 25659
spec 25667 25631 25668
subst 25645 25647 25582 25664 25669
refl 25641
law 25671
subst 25644 25640 25582 25670 25672
+ 25277 8
+ 5 25652
= 25674 25675
spec 25658 1 25659
spec 25676 25632 25677
subst 25639 25641 25583 25673 25678
+ 25262 25386
+ 25261 25680
+ 25576 25389
+ 25277 25682
= 25683 25652
= 25682 1
+ 11257 127
+ 25260 25686
+ 1 25687
+ 283 25688
+ 1051 142
+ 25276 25690
+ 5 25691
+ 16700 25692
= 25693 1
+ 283 25687
+ 1 25695
+ 16700 25691
+ 5 25697
= 25698 8
= 25697 1
+ 283 25686
+ 25260 25701
+ 16700 25690
+ 25276 25703
= 25704 25295
+ 16700 25302
+ 1051 25311
= 25706 25707
+ 16748 8
+ 16748 1
+ 5 25710
= 25709 25711
all 25712
spec 34 283 3244
spec 25713 11257 25714
spec 25708 127 25715
refl 25702
law 25717
subst 25705 25701 25631 25716 25718
+ 16700 25295
+ 25276 25311
= 25720 25721
spec 25713 25260 25714
spec 25722 25686 25723
subst 25700 25702 25632 25719 25724
refl 25696
law 25726
subst 25699 25695 25632 25725 25727
+ 16700 8
+ 5 25311
= 25729 25730
spec 25713 1 25714
spec 25731 25687 25732
subst 25694 25696 25633 25728 25733
+ 127 25386
+ 283 25735
+ 142 25389
+ 16700 25737
= 25738 25311
= 25737 1
+ 127 25385
+ 1 25741
+ 142 25388
+ 5 25743
= 25744 8
= 25743 1
+ 127 11257
+ 25260 25747
+ 142 1051
+ 25276 25749
= 25750 25295
spec 6762 11257 6763
refl 25748
law 25753
subst 25751 25747 25686 25752 25754
+ 142 25295
+ 25276 143
= 25756 25757
+ 282 8
+ 5 1407
= 25759 25760
all 25761
spec 34 127 3244
spec 25762 25260 25763
spec 25758 11257 25764
subst 25746 25748 25687 25755 25765
refl 25742
law 25767
subst 25745 25741 25687 25766 25768
spec 25762 1 25763
spec 20528 25385 25770
subst 25740 25742 25688 25769 25771
refl 25736
law 25773
subst 25739 25735 25688 25772 25774
+ 25576 1
+ 16700 143
= 25776 25777
+ 16748 5
+ 25779 1
= 25780 25709
all 25781
spec 23 283 3244
spec 25782 127 25783
spec 25778 25386 25784
subst 25685 25736 25689 25775 25785
subst 25685 25689 25633 25734 25786
refl 25681
law 25788
subst 25684 25680 25633 25787 25789
+ 25577 1
+ 25277 25776
= 25791 25792
spec 25319 25262 25320
spec 25793 25386 25794
subst 25630 25681 25634 25790 25795
subst 25630 25634 25583 25679 25796
refl 25626
law 25798
subst 25629 25625 25583 25797 25799
+ 25578 1
+ 17 25791
= 25801 25802
spec 25331 25263 25332
spec 25803 25386 25804
subst 25580 25626 25584 25800 25805
subst 25580 25584 25267 25624 25806
+ 25264 24103
+ 25578 25252
= 25809 25801
= 25252 1
* 25379 1
* 25382 5
= 25813 1
* 10108 1
+ 55 25815
* 25381 5
+ 248 25817
= 25818 1
+ 1 25815
+ 5 25817
= 25821 8
= 25817 1
+ 19808 1346
* 10125 5
+ 25825 6802
= 25826 1
+ 25260 1346
+ 25276 6802
= 25829 25295
= 1581 10015
spec 66 282 3244
spec 25831 1 25832
refl 25828
law 25834
subst 25830 1346 11257 25833 25835
= 25826 17785
= 25825 1
* 142 11257
* 282 1051
= 25840 1
* 6823 282
* 283 1
* 5 1346
= 25843 25844
spec 85 142 6835
spec 25845 282 25846
* 1490 282
* 1839 599
= 25849 10015
spec 19779 1 19780
refl 25848
law 25852
subst 25850 1490 6823 25851 25853
= 1 25849
spec 21618 1 21619
spec 6851 282 25856
subst 25855 25848 25839 25857 25853
subst 25841 25848 25842 25854 25858
subst 25841 25842 25260 25847 25859
* 282 6802
= 25861 1346
refl 19809
law 25863
subst 25862 1346 11257 25833 25864
* 10125 1
* 282 1581
= 25866 25867
spec 21618 282 21619
spec 25868 1 25869
subst 25838 19809 25839 25865 25870
subst 25838 25839 25260 25860 25871
refl 25824
law 25873
subst 25837 19808 25260 25872 25874
subst 25827 25828 25385 25836 25875
* 25381 1
+ 25866 1581
= 25877 25878
* 25528 1
* 10273 1
+ 25881 59
= 25880 25882
all 25883
spec 80 10107 3244
spec 25884 282 25885
spec 25879 1 25886
subst 25823 25824 25385 25876 25887
refl 25820
law 25889
subst 25822 25815 25385 25888 25890
+ 1 25817
= 25818 25892
refl 25816
law 25894
subst 25893 55 1 7240 25895
subst 25819 25820 25386 25891 25896
* 25382 1
+ 55 25877
= 25898 25899
spec 8296 10108 8297
spec 25900 1 25901
subst 25814 25816 25386 25897 25902
= 25252 64
subst 25904 23534 25379 25560 25255
subst 25811 25812 25386 25903 25905
refl 25808
law 25907
subst 25810 24103 25386 25906 25908
+ 1 25252
= 25258 25910
= 25249 1
= 25249 6761
= 25248 1
= 25248 70
refl 25243
law 25916
subst 25915 23534 25379 25560 25917
subst 25914 25412 25271 25455 25918
refl 25244
law 25920
subst 25913 25243 25271 25919 25921
subst 25912 25298 25264 25335 25922
+ 25244 24103
refl 25924
law 25925
subst 25911 25244 25264 25923 25926
subst 25259 25808 25575 25909 25927
subst 25259 25575 25267 25807 25928
subst 25259 25267 25237 25574 25929
subst 25251 24103 17 25257 25930
subst 25242 25244 599 25247 25931
mp 25238 25239 25932
intro 25933
mp 25235 3244 25934
intro 25935
gen 25936
mp 25229 3244 25937
intro 25938
dne 25939
mp 25226 3244 25940
intro 25941
gen 25942
mp 552 25222 25943
intro 25944
dne 25945
mp 566 25216 25946
intro 25947
intro 25948
intro 25949
gen 25950
gen 25951
gen 25952
gen 25953
gen 25954
mp 576 25209 25955
intro 25956
* 753 1966
+ 127 25958
= 25959 1
* 17 8726
* 1 25961
+ 17 2093
+ 5 25963
+ 25962 25964
+ 6814 25965
+ 13990 25966
+ 64 25967
* 5 1966
+ 25969 127
* 25970 648
+ 25971 17
= 1 25972
= 25972 1
+ 25962 25963
+ 6814 25975
+ 13990 25976
+ 64 25977
+ 25978 5
* 5 2088
* 127 8775
* 5 25981
+ 127 6867
+ 25982 25983
+ 14000 25984
+ 25980 25985
+ 8678 25986
+ 25987 17
= 25988 1
+ 25977 5
+ 64 25990
+ 25986 17
+ 8678 25992
+ 8678 1
= 25993 25994
= 25992 1
+ 25976 5
+ 13990 25997
+ 25985 17
+ 25980 25999
+ 25980 1
= 26000 26001
= 25999 1
+ 25975 5
+ 6814 26004
+ 25984 17
+ 14000 26006
+ 14000 1
= 26007 26008
= 26006 1
+ 25963 5
+ 25962 26011
+ 25983 17
+ 25982 26013
+ 25982 1
= 26014 26015
= 26013 1
+ 5 2093
+ 17 26018
+ 127 25
+ 17 128
= 26020 26021
spec 20529 5 20530
spec 26022 2093 26023
+ 2093 5
+ 17 26025
+ 6867 17
+ 127 26027
= 26028 128
+ 6867 1
+ 1 6867
= 26030 26031
spec 15 2093 3244
spec 26032 5 26033
refl 26026
law 26035
subst 26029 26025 26018 26034 26036
+ 25983 1
+ 127 26030
= 26038 26039
spec 20542 2093 20543
spec 26040 5 26041
subst 26017 26026 26019 26037 26042
subst 26017 26019 25964 26024 26043
refl 26012
law 26045
subst 26016 26011 25964 26044 26046
+ 25984 1
+ 25982 26038
= 26048 26049
* 142 8874
* 17 26051
+ 26052 5
+ 26053 1
+ 26052 8
= 26054 26055
all 26056
spec 23 25962 3244
spec 26057 25963 26058
spec 26050 5 26059
subst 26010 26012 25965 26047 26060
refl 26005
law 26062
subst 26009 26004 25965 26061 26063
+ 25985 1
+ 14000 26048
= 26065 26066
* 17 10107
+ 26068 5
+ 26069 1
+ 26068 8
= 26070 26071
all 26072
spec 23 6814 3244
spec 26073 25975 26074
spec 26067 5 26075
subst 26003 26005 25966 26064 26076
refl 25998
law 26078
subst 26002 25997 25966 26077 26079
+ 25986 1
+ 25980 26065
= 26081 26082
* 17 884
+ 26084 5
+ 26085 1
+ 26084 8
= 26086 26087
all 26088
spec 23 13990 3244
spec 26089 25976 26090
spec 26083 5 26091
subst 25996 25998 25967 26080 26092
refl 25991
law 26094
subst 25995 25990 25967 26093 26095
+ 25987 1
+ 8678 26081
= 26097 26098
+ 26025 1
+ 2093 8
= 26100 26101
all 26102
spec 23 64 3244
spec 26103 25977 26104
spec 26099 5 26105
subst 25989 25991 25968 26096 26106
= 25972 42
= 25971 1
+ 6814 17
+ 64 26110
* 26111 12295
+ 14000 127
+ 8678 26113
* 26114 10112
= 26115 1
+ 64 13990
+ 26117 25976
+ 8678 25980
+ 26119 1
+ 8678 26001
= 26120 26121
spec 26103 13990 26104
spec 26122 25976 26123
* 64 12295
* 26110 12295
+ 26125 26126
* 8678 10112
* 26113 10112
+ 26128 26129
= 26130 1
+ 26117 26126
+ 26119 26129
= 26133 26120
= 26129 1
+ 6814 25962
+ 26136 25963
+ 14000 25982
+ 26138 1
+ 14000 26015
= 26139 26140
spec 26073 25962 26074
spec 26141 25963 26142
* 6814 12295
* 17 12295
+ 26144 26145
* 14000 10112
* 127 10112
+ 26147 26148
= 26149 1
+ 26136 26145
+ 26138 26148
= 26152 26139
= 26148 1
+ 14504 2093
* 127 51
+ 26156 6867
= 26157 26031
refl 26155
law 26159
subst 26158 14504 17 14505 26160
* 127 319
+ 26156 341
= 26162 26163
* 142 8
+ 1871 1490
= 26165 26166
all 26167
spec 74 17 3244
spec 26168 51 26169
spec 26164 127 26170
subst 26154 26155 25963 26161 26171
refl 26151
law 26173
subst 26153 26145 25963 26172 26174
+ 1 26148
= 26149 26176
= 26147 1
* 6814 51
* 6814 127
+ 26179 26180
* 14000 51
* 14000 142
+ 26182 26183
= 26184 1
+ 6814 26180
+ 14000 26183
= 26187 26008
= 26183 1
* 2093 127
* 1 26190
* 6867 142
* 5 26192
= 26193 59
spec 6904 127 6905
refl 26191
law 26196
subst 26194 26190 25961 26195 26197
* 14000 1
* 5 6902
= 26199 26200
spec 85 2093 6835
spec 26201 127 26202
subst 26189 26191 25962 26198 26203
refl 26186
law 26205
subst 26188 26180 25962 26204 26206
+ 1 26183
= 26184 26208
spec 53 6814 3244
refl 26181
law 26211
subst 26209 26179 6814 26210 26212
subst 26185 26186 26136 26207 26213
* 14000 319
+ 26182 26199
= 26215 26216
* 26068 8
* 26068 5
* 26068 1
+ 26219 26220
= 26218 26221
all 26222
spec 74 6814 3244
spec 26223 51 26224
spec 26217 127 26225
subst 26178 26181 26136 26214 26226
refl 26146
law 26228
subst 26177 26144 26136 26227 26229
subst 26150 26151 26137 26175 26230
* 26113 1
+ 26199 341
= 26232 26233
* 26069 1
+ 26220 59
= 26235 26236
all 26237
spec 80 6814 3244
spec 26238 17 26239
spec 26234 12295 26240
subst 26135 26146 26137 26231 26241
subst 26135 26137 25976 26143 26242
refl 26132
law 26244
subst 26134 26126 25976 26243 26245
+ 1 26129
= 26130 26247
= 26128 1
* 64 51
* 64 127
+ 26250 26251
* 8678 51
* 8678 142
+ 26253 26254
= 26255 1
+ 64 26251
+ 8678 26254
= 26258 25994
spec 14006 127 14007
refl 26257
law 26261
subst 26259 26251 13990 26260 26262
+ 1 26254
= 26255 26264
spec 53 64 3244
refl 26252
law 26267
subst 26265 26250 64 26266 26268
subst 26256 26257 26117 26263 26269
* 8678 319
+ 26253 14004
= 26271 26272
* 2093 8
* 2093 5
+ 26275 6866
= 26274 26276
all 26277
spec 74 64 3244
spec 26278 51 26279
spec 26273 127 26280
subst 26249 26252 26117 26270 26281
refl 26127
law 26283
subst 26248 26125 26117 26282 26284
subst 26131 26132 26118 26246 26285
* 26114 1
+ 14004 26232
= 26287 26288
* 26025 1
+ 6866 59
= 26290 26291
all 26292
spec 80 64 3244
spec 26293 26110 26294
spec 26289 12295 26295
subst 26116 26127 26118 26286 26296
subst 26116 26118 25978 26124 26297
* 26111 386
* 26114 648
= 26300 26287
refl 26299
law 26302
subst 26301 386 12295 12337 26303
* 1 648
= 25971 26305
= 25970 1
+ 64 6814
+ 26308 17
+ 8678 14000
+ 26310 1
+ 8678 26008
= 26311 26312
spec 26103 6814 26104
spec 26313 17 26314
= 25970 10953
= 25969 1
* 1 26018
* 5 25
+ 8678 59
= 26319 26320
spec 73 5 9540
spec 26321 2093 26322
= 25969 59
= 1966 1
= 1966 42
refl 532
law 26327
subst 26326 436 2093 6826 26328
subst 26325 26025 26018 26034 26329
refl 535
law 26331
subst 26324 532 26018 26330 26332
subst 26317 26318 26308 26323 26333
refl 536
law 26335
subst 26316 535 26308 26334 26336
subst 26307 26309 26111 26315 26337
refl 537
law 26339
subst 26306 536 26111 26338 26340
subst 26109 26299 26112 26304 26341
subst 26109 26112 25978 26298 26342
refl 538
law 26344
subst 26108 537 25978 26343 26345
subst 25974 25979 25968 26107 26346
subst 25973 538 25968 26347 26345
+ 25962 26018
+ 6814 26349
+ 13990 26350
+ 64 26351
+ 17 26352
+ 17 6867
+ 25982 26354
+ 14000 26355
+ 25980 26356
+ 8678 26357
+ 127 26358
= 26359 1
+ 17 26351
+ 64 26361
+ 127 26357
+ 8678 26363
= 26364 25994
= 26363 1
+ 17 26350
+ 13990 26367
+ 127 26356
+ 25980 26369
= 26370 26001
= 26369 1
+ 17 26349
+ 6814 26373
+ 127 26355
+ 14000 26375
= 26376 26008
= 26375 1
+ 25962 26019
+ 127 26354
+ 25982 26380
= 26381 26015
refl 26379
law 26383
subst 26382 26019 25964 26024 26384
+ 127 26015
+ 25982 128
= 26386 26387
spec 20529 25962 20530
spec 26388 26018 26389
subst 26378 26379 25965 26385 26390
refl 26374
law 26392
subst 26377 26373 25965 26391 26393
+ 127 26008
+ 14000 128
= 26395 26396
spec 20529 6814 20530
spec 26397 26349 26398
subst 26372 26374 25966 26394 26399
refl 26368
law 26401
subst 26371 26367 25966 26400 26402
+ 127 26001
+ 25980 128
= 26404 26405
spec 20529 13990 20530
spec 26406 26350 26407
subst 26366 26368 25967 26403 26408
refl 26362
law 26410
subst 26365 26361 25967 26409 26411
+ 127 25994
+ 8678 128
= 26413 26414
spec 20529 64 20530
spec 26415 26351 26416
subst 26360 26362 25968 26412 26417
= 25959 128
= 25958 1
+ 1 1121
+ 51 26421
* 26422 26018
+ 5 6831
+ 51 26424
* 26425 26354
= 26426 1
+ 13990 26136
+ 64 26428
+ 26018 26429
+ 25980 26138
+ 8678 26431
+ 26354 26432
= 26433 1
+ 25962 2093
+ 6814 26435
+ 13990 26436
+ 64 26437
+ 5 26438
+ 25982 6867
+ 14000 26440
+ 25980 26441
+ 8678 26442
+ 17 26443
= 26444 1
+ 5 26437
+ 64 26446
+ 17 26442
+ 8678 26448
= 26449 25994
= 26448 1
+ 5 26436
+ 13990 26452
+ 17 26441
+ 25980 26454
= 26455 26001
= 26454 1
+ 5 26435
+ 6814 26458
+ 17 26440
+ 14000 26460
= 26461 26008
+ 17 26015
+ 25982 25
= 26463 26464
spec 25606 25962 25607
spec 26465 2093 26466
refl 26459
law 26468
subst 26462 26458 26349 26467 26469
+ 17 26008
+ 14000 25
= 26471 26472
spec 25606 6814 25607
spec 26473 26435 26474
subst 26457 26459 26350 26470 26475
refl 26453
law 26477
subst 26456 26452 26350 26476 26478
+ 17 26001
+ 25980 25
= 26480 26481
spec 25606 13990 25607
spec 26482 26436 26483
subst 26451 26453 26351 26479 26484
refl 26447
law 26486
subst 26450 26446 26351 26485 26487
+ 17 25994
+ 8678 25
= 26489 26490
spec 25606 64 25607
spec 26491 26437 26492
subst 26445 26447 26352 26488 26493
+ 2093 26429
+ 5 26495
+ 6867 26432
+ 17 26497
= 26498 25
= 26497 1
+ 2093 26428
+ 64 26501
+ 6867 26431
+ 8678 26503
= 26504 25994
= 26503 1
+ 2093 26136
+ 13990 26507
+ 6867 26138
+ 25980 26509
= 26510 26001
= 26509 1
+ 2093 25962
+ 6814 26513
+ 6867 25982
+ 14000 26515
= 26516 26008
spec 26032 25962 26033
refl 26514
law 26519
subst 26517 26513 26435 26518 26520
+ 6867 26008
+ 14000 26030
= 26522 26523
+ 10107 8
+ 10107 1
+ 5 26526
= 26525 26527
all 26528
spec 34 2093 3244
spec 26529 6814 26530
spec 26524 25962 26531
subst 26512 26514 26436 26521 26532
refl 26508
law 26534
subst 26511 26507 26436 26533 26535
+ 6867 26001
+ 25980 26030
= 26537 26538
spec 26529 13990 26530
spec 26539 26136 26540
subst 26506 26508 26437 26536 26541
refl 26502
law 26543
subst 26505 26501 26437 26542 26544
+ 6867 25994
+ 8678 26030
= 26546 26547
spec 26529 64 26530
spec 26548 26428 26549
subst 26500 26502 26438 26545 26550
refl 26496
law 26552
subst 26499 26495 26438 26551 26553
+ 26354 1
+ 17 26030
= 26555 26556
spec 25331 2093 25332
spec 26557 26429 26558
subst 26434 26496 26439 26554 26559
subst 26434 26439 26352 26494 26560
* 51 26018
* 26421 26018
+ 26562 26563
* 51 26354
* 26424 26354
+ 26565 26566
= 26567 1
+ 26018 26563
+ 26354 26566
= 26570 26555
= 26566 1
+ 13990 25962
+ 26308 26573
+ 25980 25982
+ 26310 26575
= 26576 1
+ 6814 26573
+ 64 26578
+ 14000 26575
+ 8678 26580
= 26581 25994
+ 14000 26001
+ 25980 26008
= 26583 26584
+ 26068 1
+ 5 26586
= 26071 26587
all 26588
spec 34 6814 3244
spec 26589 13990 26590
spec 26585 25962 26591
refl 26579
law 26593
subst 26582 26578 26428 26592 26594
spec 26313 26573 26314
subst 26577 26579 26429 26595 26596
* 1121 26018
+ 26318 26598
* 5 26354
* 6831 26354
+ 26600 26601
= 26602 1
+ 26308 26598
+ 26310 26601
= 26605 26311
= 26601 1
* 1121 5
* 1121 2093
+ 26608 26609
* 6831 17
* 6831 6867
+ 26611 26612
= 26613 1
+ 13990 26609
+ 25980 26612
= 26616 26001
= 26612 1
* 127 2093
* 1 26619
* 142 6867
* 5 26621
= 26622 59
= 26621 1
* 436 127
* 1965 142
= 26626 6823
refl 26625
law 26628
subst 26627 436 2093 6826 26629
= 1 26626
* 142 341
= 14920 26632
spec 6852 17 6853
spec 26633 127 26634
subst 26631 26625 26619 26635 26629
subst 26624 26625 26190 26630 26636
subst 26624 26190 25961 26195 26637
refl 26620
law 26639
subst 26623 26619 25961 26638 26640
spec 6834 2093 6836
subst 26618 26620 25962 26641 26642
refl 26615
law 26644
subst 26617 26609 25962 26643 26645
+ 1 26612
= 26613 26647
= 26611 1
* 5 161
= 26650 59
refl 12933
law 26652
subst 26651 163 6817 12159 26653
spec 6834 5 6836
subst 26649 12933 13990 26654 26655
refl 26610
law 26657
subst 26648 26608 13990 26656 26658
subst 26614 26615 26573 26646 26659
* 6831 25
+ 26611 6832
= 26661 26662
* 2083 8
* 2083 5
* 2083 1
+ 26665 26666
= 26664 26667
all 26668
spec 74 1121 3244
spec 26669 5 26670
spec 26663 2093 26671
subst 26607 26610 26573 26660 26672
refl 26604
law 26674
subst 26606 26598 26573 26673 26675
+ 1 26601
= 26602 26677
refl 26599
law 26679
subst 26678 26318 26308 26323 26680
subst 26603 26604 26574 26676 26681
* 26424 1
+ 59 6832
= 26683 26684
spec 79 1121 25493
spec 26685 26018 26686
subst 26572 26599 26574 26682 26687
subst 26572 26574 26429 26597 26688
refl 26569
law 26690
subst 26571 26563 26429 26689 26691
+ 1 26566
= 26567 26693
= 26565 1
* 51 2093
+ 248 26696
* 51 6867
+ 5046 26698
= 26699 1
+ 5 26696
+ 17 26698
= 26702 25
spec 56 2093 3244
refl 26701
law 26705
subst 26703 26696 2093 26704 26706
+ 1 26698
= 26699 26708
refl 26697
law 26710
subst 26709 248 5 5031 26711
subst 26700 26701 26018 26707 26712
* 51 25
+ 5046 55
= 26714 26715
spec 8276 5 8277
spec 26716 2093 26717
subst 26695 26697 26018 26713 26718
refl 26564
law 26720
subst 26694 26562 26018 26719 26721
subst 26568 26569 26430 26692 26722
* 26425 1
+ 55 26683
= 26724 26725
spec 8296 26421 8297
spec 26726 26018 26727
subst 26427 26564 26430 26723 26728
subst 26427 26430 26352 26561 26729
* 26422 532
* 26425 1966
= 26732 26724
refl 26731
law 26734
subst 26733 532 26018 26330 26735
* 1 1966
= 25958 26737
= 753 1
+ 26421 51
+ 26424 51
= 26741 1
+ 51 1121
+ 1 26743
+ 5 319
= 26745 8244
spec 34 1 3244
spec 33 51 26747
spec 26746 1121 26748
+ 1121 51
+ 1 26750
+ 6831 51
+ 5 26752
= 26753 8
+ 6831 1
+ 1 6831
= 26755 26756
spec 15 1121 3244
spec 26757 51 26758
refl 26751
law 26760
subst 26754 26750 26743 26759 26761
+ 26424 1
+ 5 26755
= 26763 26764
spec 22 1121 25373
spec 26765 51 26766
subst 26742 26751 26744 26762 26767
subst 26742 26744 26422 26749 26768
s 26421
= 1 26741
+ 26421 0
s 26772
+ 26424 0
s 26774
= 26775 208
add0 26421
law 26777
refl 26773
law 26779
subst 26776 26772 26421 26778 26780
addS 26421 0
law 26782
subst 26742 26773 26770 26781 26783
refl 26740
law 26785
subst 26771 26740 26770 26784 26786
= 753 208
= 655 1
* 12295 1
* 10112 5
= 26791 1
+ 55 341
+ 248 1871
= 26794 1
+ 1 341
+ 5 1871
= 26797 8
refl 26796
law 26799
subst 26798 341 1121 6841 26800
+ 1 1871
= 26794 26802
refl 26793
law 26804
subst 26803 55 1 7240 26805
subst 26795 26796 26421 26801 26806
spec 12316 1 12317
subst 26792 26793 26421 26807 26808
= 655 64
refl 391
law 26811
subst 26810 386 12295 12337 26812
subst 26789 26790 26421 26809 26813
refl 531
law 26815
subst 26788 391 26421 26814 26816
subst 26739 26770 26740 26787 26817
subst 26739 26740 26422 26769 26818
refl 533
law 26820
subst 26738 531 26422 26819 26821
subst 26420 26731 26423 26736 26822
subst 26420 26423 26352 26730 26823
refl 534
law 26825
subst 26419 533 26352 26824 26826
subst 25960 26353 25968 26418 26827
subst 25960 25968 538 26348 26828
gen 26829
gen 26830
gen 26831
gen 26832
mp 543 25957 26833
intro 26834
imp 510 24819
all 26836
imp 26837 89
all 26838
imp 26839 89
imp 219 26840
all 26841
spec 26841 1 3244
mp 107 26843 9274
intro 26844
imp 390 24819
all 26846
imp 26847 89
all 26848
imp 26849 89
imp 466 26850
imp 26841 26851
all 26852
imp 4733 521
all 26854
imp 26855 89
all 26856
imp 26857 89
imp 112 26858
ind 26841
s 15952
* 26861 1
* 268 0
s 26863
= 26862 26864
imp 26865 89
all 26866
imp 26867 89
imp 4733 26868
all 26869
spec 26856 0 3244
mp 26870 26871 4760
intro 26872
intro 26873
mp 26859 26860 26874
spec 24062 5 24063
mp 117 26876 24065
mp 466 26877 3244
mp 219 3244 26878
* 23560 17
s 26880
= 24829 26881
imp 26882 89
all 26883
imp 26884 89
imp 15053 26885
all 26886
imp 26887 89
all 26888
imp 26889 89
* 471 5
= 26891 25008
imp 26892 89
all 26893
imp 26894 89
imp 26895 89
all 26896
* 601 5
= 26898 25019
imp 26899 89
all 26900
imp 26901 89
imp 26902 89
all 26903
imp 26904 89
imp 1933 26905
imp 8897 26906
imp 23559 26907
imp 15110 26908
imp 15947 2459
imp 332 26910
all 26911
* 772 5
s 25044
= 26913 26914
imp 26915 89
all 26916
imp 26917 89
imp 26918 89
all 26919
imp 26920 89
imp 466 26921
imp 15040 26922
imp 26912 26923
imp 15139 26924
all 26925
imp 451 2177
imp 332 26927
all 26928
* 805 5
* 22864 1
s 26931
= 26930 26932
imp 26933 89
all 26934
imp 26935 89
imp 26936 89
all 26937
imp 26938 89
imp 466 26939
imp 462 26940
imp 26929 26941
imp 13710 26942
all 26943
all 26944
spec 487 127 3244
spec 26945 17 26946
spec 26926 17 26947
spec 26909 5 26948
mp 447 26949 3244
mp 458 26950 3244
mp 8893 26951 8933
mp 827 26952 3244
* 25149 17
s 26954
= 25177 26955
imp 26956 89
all 26957
imp 26958 89
imp 18033 26959
all 26960
imp 26961 89
all 26962
imp 26963 89
= 7 876
imp 26965 89
all 26966
imp 26967 89
* 23817 1
* 23848 17
s 26970
= 26969 26971
imp 26972 89
all 26973
imp 26974 89
imp 26968 26975
all 26976
imp 26977 89
all 26978
imp 26979 89
* 142 26955
+ 26981 17
* 25149 26982
s 26983
= 25177 26984
imp 26985 89
all 26986
imp 26987 89
imp 18033 26988
all 26989
* 17 25008
+ 26991 1
spec 26978 26992 3244
* 805 1
= 26994 5
imp 26995 89
all 26996
imp 26997 89
s 25252
* 24878 26999
* 127 26999
+ 27001 5
* 23560 27002
s 27003
= 1 26984
* 25149 1
s 27006
* 142 27007
+ 27008 1
* 25149 27009
s 27010
* 25151 27007
= 27011 27012
* 23848 1
s 27014
* 5 27015
+ 27016 1
* 23848 27017
s 27018
* 23848 5
s 27020
* 27021 27015
= 27019 27022
all 27023
spec 498 23560 3244
spec 27024 127 27025
spec 27013 5 27026
refl 27004
law 27028
subst 27005 27004 27000 27027 27029
imp 2924 89
* 25151 26955
= 25177 27032
imp 27033 89
all 27034
imp 27035 89
* 23848 282
s 27037
= 26994 27038
imp 27039 89
all 27040
imp 27041 89
* 27038 5
= 26994 27043
imp 27044 89
all 27045
imp 27046 89
imp 27042 27047
= 25101 17
imp 27049 89
all 27050
imp 27051 89
= 25101 69
imp 27053 89
all 27054
imp 27055 89
imp 27052 27056
all 27057
* 208 599
s 27059
spec 352 27060 3244
spec 27058 24878 27061
spec 27048 26999 27062
= 26969 27038
imp 27064 89
all 27065
imp 27066 89
imp 5024 27067
spec 27068 1 3244
spec 224 142 9738
spec 354 142 15054
mp 18033 27071 3244
mp 18566 27070 27072
mp 27031 27073 3244
mp 1974 27069 27074
mp 25181 27063 27075
mp 27036 3244 27076
intro 27077
* 23848 127
s 27079
* 27038 27080
= 26969 27081
imp 27082 89
all 27083
imp 27084 89
subst 2641 1 142 3244 3548
* 876 777
s 27087
* 27088 1
= 27089 5
imp 27090 89
all 27091
imp 27092 89
* 26999 24878
= 1 27032
* 25151 1
* 1 25151
= 27096 27097
spec 66 24878 3244
spec 27098 26999 27099
refl 27000
law 27101
subst 27095 27000 27094 27100 27102
* 22834 1
= 27104 26955
imp 27105 89
all 27106
imp 27107 89
= 27089 27080
imp 27109 89
all 27110
imp 27111 89
* 27080 5
= 27089 27113
imp 27114 89
all 27115
imp 27116 89
imp 27112 27117
* 1359 810
s 27119
* 27120 1
= 27121 17
imp 27122 89
all 27123
imp 27124 89
= 27121 69
imp 27126 89
all 27127
imp 27128 89
imp 27125 27129
all 27130
spec 352 22805 3244
spec 27131 26999 27132
spec 27118 24878 27133
* 22805 17
= 27135 26999
spec 27106 17 3244
mp 27136 27137 3244
intro 27138
mp 27108 27134 27139
subst 27093 27094 27000 27103 27140
subst 27085 142 1 27086 27141
mp 27036 3244 27142
intro 27143
mp 27031 27078 27144
intro 27145
dne 27146
subst 26998 27000 27004 27030 27147
intro 27148
gen 27149
mp 26990 26993 27150
intro 27151
mp 26980 3244 27152
intro 27153
gen 27154
mp 26894 3244 27155
intro 27156
dne 27157
mp 26964 3244 27158
intro 27159
gen 27160
mp 26897 26953 27161
intro 27162
dne 27163
mp 26890 3244 27164
intro 27165
gen 27166
mp 26839 26879 27167
intro 27168
dne 27169
intro 27170
intro 27171
gen 27172
mp 26853 26875 27173
mp 26842 26845 27174
intro 27175
intro 27176
gen 27177
gen 27178
mp 530 26835 27179
intro 27180
* 17 12115
+ 27182 5
* 127 27183
s 27184
= 27185 1
* 5 2772
* 1 27187
+ 1442 8678
+ 27188 27189
+ 51 27190
s 436
* 27192 12115
= 1 27193
= 27193 1
+ 51 8678
+ 51 1442
* 27196 27197
+ 51 2093
* 27199 12149
= 27200 1
+ 27188 8678
+ 27197 27202
* 5 25961
+ 27204 2093
+ 12149 27205
= 27206 1
+ 1442 27202
+ 51 27208
+ 6817 27205
+ 51 27210
= 27211 319
+ 27204 1
+ 6817 27213
+ 6817 1
+ 27204 27215
= 27214 27216
+ 2088 8
+ 5 12153
= 27218 27219
all 27220
spec 34 1442 3244
spec 27221 27188 27222
spec 27217 8678 27223
refl 27209
law 27225
subst 27212 27208 27190 27224 27226
+ 12149 1
+ 51 27215
= 27228 27229
spec 8246 1442 8247
spec 27230 27202 27231
subst 27207 27209 27191 27227 27232
* 51 27197
* 8678 27197
+ 27234 27235
* 51 12149
* 2093 12149
+ 27237 27238
= 27239 1
+ 27197 27235
+ 12149 27238
= 27242 27228
= 27238 1
+ 8678 27188
+ 2093 1
+ 1 2093
= 27246 27247
spec 15 8678 3244
spec 27248 27188 27249
* 8678 1442
+ 26253 27251
* 2093 51
* 2093 6817
+ 27253 27254
= 27255 1
+ 8678 27251
+ 2093 27254
= 27258 27246
= 27254 1
* 1 2772
* 5 27261
* 5 8726
* 17 27263
= 27264 1
* 64 2772
spec 14006 2772 14007
* 59 2772
* 69 8726
* 1 8726
= 27269 27270
refl 27268
law 27272
subst 27271 59 64 8683 27273
= 1 27269
spec 84 2772 14019
subst 27275 27268 27262 27276 27273
subst 27265 27268 27266 27274 27277
subst 27265 27266 27188 27267 27278
* 17 1442
* 5 27280
* 127 6817
* 17 27282
= 27283 70
= 27282 1
* 1442 17
spec 6876 17 6877
* 70 17
* 163 127
= 27289 1121
refl 27288
law 27291
subst 27290 70 1442 6862 27292
= 1 27289
spec 6888 17 6891
subst 27294 27288 27280 27295 27292
subst 27285 27288 27286 27293 27296
subst 27285 27286 27261 27287 27297
refl 27281
law 27299
subst 27284 27280 27261 27298 27300
spec 16822 1442 16823
subst 27260 27281 27262 27301 27302
subst 27260 27262 27188 27279 27303
refl 27257
law 27305
subst 27259 27251 27188 27304 27306
+ 1 27254
= 27255 27308
spec 53 8678 3244
refl 27252
law 27311
subst 27309 26253 8678 27310 27312
subst 27256 27257 27245 27307 27313
* 2093 319
+ 27253 6866
= 27315 27316
* 6867 8
+ 6868 6902
= 27318 27319
all 27320
spec 74 8678 3244
spec 27321 51 27322
spec 27317 1442 27323
subst 27244 27252 27245 27314 27324
subst 27244 27245 27202 27250 27325
refl 27241
law 27327
subst 27243 27235 27202 27326 27328
+ 1 27238
= 27239 27330
= 27237 1
* 51 1442
+ 2684 27333
* 51 6817
+ 2684 27335
= 27336 1
+ 51 27333
+ 51 27335
= 27339 319
spec 56 1442 3244
refl 27338
law 27342
subst 27340 27333 1442 27341 27343
+ 1 27335
= 27336 27345
refl 27334
law 27347
subst 27346 2684 51 8260 27348
subst 27337 27338 27197 27344 27349
spec 8272 1442 8278
subst 27332 27334 27197 27350 27351
refl 27236
law 27353
subst 27331 27234 27197 27352 27354
subst 27240 27241 27203 27329 27355
* 27199 1
+ 55 6866
= 27357 27358
spec 8296 8678 8297
spec 27359 27197 27360
subst 27201 27236 27203 27356 27361
subst 27201 27203 27191 27233 27362
* 27196 489
* 27199 12115
= 27365 27357
= 12115 1
+ 1442 51
+ 1 6817
= 27215 27369
spec 15 1442 3244
spec 27370 51 27371
s 1442
= 1 12152
= 12152 1
+ 1442 0
s 27376
= 12170 208
add0 1442
law 27379
refl 27377
law 27381
subst 27378 27376 1442 27380 27382
addS 1442 0
law 27384
subst 27375 27377 27373 27383 27385
refl 27368
law 27387
subst 27374 27368 27373 27386 27388
= 12115 208
refl 489
law 27391
subst 27390 70 1442 6862 27392
subst 27367 27373 27368 27389 27393
subst 27367 27368 27197 27372 27394
refl 27364
law 27396
subst 27366 489 27197 27395 27397
* 1 12115
= 27193 27399
= 27192 1
+ 8678 51
spec 27248 51 27249
s 8678
+ 2093 51
= 1 27405
= 27405 1
+ 8678 0
s 27408
+ 2093 0
s 27410
= 27411 208
add0 8678
law 27413
refl 27409
law 27415
subst 27412 27408 8678 27414 27416
addS 8678 0
law 27418
subst 27407 27409 27404 27417 27419
refl 27402
law 27421
subst 27406 27402 27404 27420 27422
= 27192 208
refl 494
law 27425
subst 27424 69 8678 14479 27426
subst 27401 27404 27402 27423 27427
subst 27401 27402 27196 27403 27428
refl 495
law 27430
subst 27400 494 27196 27429 27431
subst 27195 27364 27198 27398 27432
subst 27195 27198 27191 27363 27433
subst 27194 495 27191 27434 27431
+ 27190 51
+ 6817 2093
+ 27204 27437
+ 27438 51
= 27439 1
+ 51 27189
+ 27188 27441
+ 27204 319
+ 51 27213
= 27443 27444
* 17 25981
+ 27446 8
+ 27446 1
+ 5 27448
= 27447 27449
all 27450
spec 34 27188 3244
spec 27451 51 27452
spec 27445 27189 27453
+ 27189 51
+ 27188 27455
+ 27437 51
+ 27204 27457
= 27458 27213
= 27457 1
+ 1442 27196
+ 6817 319
= 27462 27229
spec 27221 51 27222
spec 27463 8678 27464
+ 1442 27402
+ 6817 27405
= 27467 27215
refl 27466
law 27469
subst 27468 27402 27196 27403 27470
+ 27437 1
+ 6817 27246
= 27472 27473
+ 2088 5
+ 27475 1
= 27476 27218
all 27477
spec 23 1442 3244
spec 27478 8678 27479
spec 27474 51 27480
subst 27460 27466 27461 27471 27481
subst 27460 27461 27441 27465 27482
refl 27456
law 27484
subst 27459 27455 27441 27483 27485
+ 27438 1
+ 27204 27472
= 27487 27488
+ 27446 5
+ 27490 1
= 27491 27447
all 27492
spec 23 27188 3244
spec 27493 27189 27494
spec 27489 51 27495
subst 27440 27456 27442 27486 27496
subst 27440 27442 27191 27454 27497
s 27190
= 1 27439
+ 27190 0
s 27501
+ 27438 0
s 27503
= 27504 208
add0 27190
law 27506
refl 27502
law 27508
subst 27505 27501 27190 27507 27509
addS 27190 0
law 27511
subst 27440 27502 27499 27510 27512
refl 27436
law 27514
subst 27500 27436 27499 27513 27515
= 27185 208
= 27184 1
* 1 8678
+ 27519 5
+ 1 27520
* 17 27521
+ 13996 17
+ 5 27523
* 127 27524
= 27525 1
* 17 27520
+ 70 27527
* 127 27523
+ 163 27529
= 27530 1
+ 1442 27527
+ 6817 27529
= 27533 27215
= 27529 1
* 17 27519
+ 27536 69
* 127 13996
+ 27538 436
= 27539 1
+ 27188 69
+ 27204 436
= 27542 27213
refl 27541
law 27544
subst 27543 69 8678 14479 27545
+ 1 436
= 27539 27547
= 27538 1
* 17 8678
* 1 27550
* 5 26619
= 27552 59
= 26619 1
* 8678 17
spec 16822 17 16823
* 69 17
= 26625 1121
refl 27557
law 27559
subst 27558 69 8678 14479 27560
= 1 26625
spec 16832 17 16833
subst 27562 27557 27550 27563 27560
subst 27554 27557 27555 27561 27564
subst 27554 27555 27187 27556 27565
refl 27551
law 27567
subst 27553 27550 27187 27566 27568
* 1442 8678
spec 6876 8678 6877
* 70 8678
* 163 2093
= 27573 6814
refl 27572
law 27575
subst 27574 70 1442 6862 27576
= 1 27573
spec 6888 8678 6891
subst 27578 27572 27536 27579 27576
subst 27549 27572 27570 27577 27580
subst 27549 27570 27551 27571 27581
subst 27549 27551 27188 27569 27582
refl 27537
law 27584
subst 27548 27536 27188 27583 27585
subst 27540 27541 27202 27546 27586
+ 13996 1
* 127 27588
+ 27538 341
= 27589 27590
spec 26168 27519 26169
spec 27591 5 27592
subst 27535 27537 27202 27587 27593
refl 27532
law 27595
subst 27534 27527 27202 27594 27596
+ 1 27529
= 27530 27598
refl 27528
law 27600
subst 27599 70 1442 6862 27601
subst 27531 27532 27208 27597 27602
spec 26168 1 26169
spec 25436 27520 27604
subst 27526 27528 27208 27603 27605
subst 27526 27208 27190 27224 27606
= 27184 341
= 27183 1
+ 27520 1
+ 27523 5
= 27611 1
+ 27519 13
+ 13996 8
+ 5 27588
= 27614 27615
* 17 6867
+ 27617 8
+ 27617 1
+ 5 27619
= 27618 27620
all 27621
spec 34 27519 3244
spec 27622 1 27623
spec 27616 5 27624
+ 27519 8
+ 13996 18
= 27627 27588
refl 27626
law 27629
subst 27628 8 13 17520 27630
+ 27523 1
+ 13996 25
= 27632 27633
+ 27617 5
+ 27635 1
= 27636 27618
all 27637
spec 23 27519 3244
spec 27638 5 27639
spec 27634 1 27640
subst 27612 27626 27613 27631 27641
subst 27612 27613 27521 27625 27642
= 27183 13
= 27182 1
* 5 27197
* 17 12149
= 27647 1
+ 5 27519
spec 15563 27519 15564
* 5 1442
+ 9529 27651
* 17 6817
+ 14504 27653
= 27654 1
+ 5 27651
+ 17 27653
= 27657 25
= 27653 1
* 64 17
spec 14006 17 14007
* 59 17
* 69 127
= 27663 1121
refl 27662
law 27665
subst 27664 59 64 8683 27666
= 1 27663
spec 84 17 14019
subst 27668 27662 27651 27669 27666
subst 27659 27662 27660 27667 27670
subst 27659 27660 27519 27661 27671
refl 27656
law 27673
subst 27658 27651 27519 27672 27674
+ 1 27653
= 27654 27676
refl 27652
law 27678
subst 27677 9529 5 8712 27679
subst 27655 27656 27649 27675 27680
spec 25452 1442 25453
subst 27648 27652 27649 27681 27682
subst 27648 27649 27520 27650 27683
= 27182 70
refl 490
law 27686
subst 27685 489 27197 27395 27687
subst 27645 27646 27520 27684 27688
refl 491
law 27690
subst 27644 490 27520 27689 27691
subst 27609 27610 27521 27643 27692
refl 492
law 27694
subst 27608 491 27521 27693 27695
subst 27518 27522 27190 27607 27696
refl 493
law 27698
subst 27517 492 27190 27697 27699
subst 27186 27499 27436 27516 27700
subst 27186 27436 27191 27498 27701
subst 27186 27191 495 27435 27702
gen 27703
gen 27704
gen 27705
mp 499 27181 27706
intro 27707
* 22190 5
* 22805 1
s 27710
= 27709 27711
imp 27712 89
all 27713
imp 27714 89
imp 27715 89
all 27716
imp 27717 89
= 58 282
imp 27719 89
all 27720
spec 23558 208 3244
spec 323 1 3244
mp 323 27722 27723
spec 15061 127 15062
+ 208 5
= 27726 17
spec 508 5 3244
+ 6 17
= 27729 1
+ 51 13
+ 183 5
= 1 27732
= 27732 1
+ 10945 5
= 27735 1
+ 51 18
= 27737 319
refl 8244
law 27739
subst 27738 8 13 17520 27740
+ 10945 1
+ 51 25
= 27742 27743
spec 8246 5 8247
spec 27744 1 27745
subst 27736 8244 27731 27741 27746
= 27732 13
= 183 1
spec 15563 51 15564
= 1 10952
= 10952 1
= 10961 208
refl 9215
law 27754
subst 27753 9214 5 16626 27755
addS 5 0
law 27757
subst 27752 9215 6 27756 27758
refl 9210
law 27760
subst 27751 9210 6 27759 27761
subst 27749 9210 8242 27750 27762
refl 7
law 27764
subst 27748 6 8242 27763 27765
subst 27734 8243 27731 27747 27766
subst 27733 7 27731 27767 27765
+ 319 5
spec 8245 5 9516
= 27729 42
refl 27726
law 27772
subst 27771 208 319 9235 27773
subst 27730 27769 27731 27770 27774
subst 27730 27731 7 27768 27775
subst 27730 7 17 3244 27776
mp 27727 27728 27777
intro 27778
mp 510 27725 27779
mp 8794 27780 3244
mp 1933 27724 27781
* 23699 5
s 27104
= 27783 27784
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
all 27789
imp 27790 89
* 22190 1
* 22189 22189
* 22189 27793
s 27794
= 27792 27795
imp 27796 89
all 27797
= 319 22189
imp 27799 89
all 27800
imp 27801 89
spec 434 467 3244
= 319 655
imp 27804 89
all 27805
imp 27806 89
imp 332 27807
imp 15899 27808
spec 339 183 3244
spec 27809 282 27810
mp 15895 27811 24986
mp 15139 27812 3244
mp 27802 27803 27813
* 650 777
s 27815
* 27816 5
s 27089
= 27817 27818
imp 27819 89
all 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
* 648 23698
* 9070 27826
+ 27827 5
* 23699 27828
= 27829 27784
imp 27830 89
all 27831
imp 27832 89
* 386 22189
* 4520 27834
+ 27835 1
spec 27823 27836 3244
* 22190 27836
* 22805 27835
s 27839
= 27838 27840
spec 27831 27835 3244
= 27829 1
* 22190 27835
+ 27844 27792
* 23699 27827
+ 27846 27783
= 27847 1
+ 27844 27795
* 23698 23698
* 23698 27850
s 27851
+ 27846 27852
= 27853 1
* 600 27835
s 27855
+ 27844 27856
* 22743 27827
s 27858
+ 27846 27859
= 27860 1
+ 22190 600
* 27862 27835
s 27863
+ 23699 22743
* 27865 27827
s 27866
* 1 27827
s 27868
= 27867 27869
= 1 22834
= 22834 1
+ 386 183
* 27873 599
s 27874
+ 648 386
* 27876 606
s 27877
= 27878 1
+ 22189 600
s 27880
= 1 27865
+ 23699 1
+ 23698 1
s 27884
= 27883 27885
spec 11 22189 3244
spec 27886 600 27887
refl 27862
law 27889
subst 27882 27862 27881 27888 27890
= 27878 208
* 27876 1
+ 658 391
= 27893 27894
+ 650 5
* 27896 1
+ 24281 59
= 27897 27898
all 27899
spec 80 386 3244
spec 27900 183 27901
spec 27895 599 27902
refl 27875
law 27904
subst 27892 27874 27880 27903 27905
subst 27879 27881 27862 27891 27906
s 10057
= 22834 27908
+ 386 17
s 27910
= 1 27876
addS 386 17
law 27913
refl 27873
law 27915
subst 27912 27873 27911 27914 27916
= 650 208
+ 648 127
= 1 27919
refl 27910
law 27921
subst 27920 27910 142 3244 27922
refl 648
law 27924
subst 27918 142 27910 27923 27925
subst 10141 27911 27873 27917 27926
refl 22805
law 27928
subst 27909 648 27873 27927 27929
subst 27872 27875 27862 27907 27930
subst 27871 22805 27862 27931 27929
refl 27864
law 27933
subst 27870 27862 22805 27932 27934
+ 27844 27855
s 27936
+ 27846 27858
s 27938
= 27939 208
= 1 27866
* 27865 1
* 23699 1
* 22743 1
+ 27943 27944
= 27942 27945
+ 27816 5
* 27947 1
* 27816 1
+ 27949 59
= 27948 27950
all 27951
spec 80 22190 3244
spec 27952 600 27953
spec 27946 27835 27954
refl 27863
law 27956
subst 27941 27863 27936 27955 27957
refl 27937
law 27959
subst 27940 27936 27863 27958 27960
addS 27844 27855
law 27962
subst 27861 27937 27864 27961 27963
subst 27861 27864 27840 27935 27964
+ 27846 208
= 27853 27966
= 1 27858
= 27858 1
* 183 4520
* 599 27834
* 27970 27971
* 606 27826
* 1 27973
= 27974 27851
* 386 9070
= 1 27976
= 27976 1
* 386 15964
* 648 9061
= 27980 658
refl 27979
law 27982
subst 27981 15964 599 3244 27983
+ 13996 6817
+ 8678 27985
+ 5 27986
= 1 27980
= 27980 1
+ 5 8678
* 12295 27990
* 10112 25963
= 27992 1
+ 27990 27985
+ 25963 1
+ 17 27246
= 27995 27996
spec 25331 8678 25332
spec 27997 27985 27998
* 51 27990
* 127 27990
+ 28000 28001
* 51 25963
* 142 25963
+ 28003 28004
= 28005 1
+ 27990 28001
+ 25963 28004
= 28008 27995
= 28004 1
+ 6817 13996
spec 12155 13996 12156
* 127 8678
+ 163 28013
* 142 2093
+ 161 28015
= 28016 1
+ 6817 28013
+ 2088 28015
= 28019 12153
= 28015 1
* 5 436
* 17 1965
= 28023 70
refl 28022
law 28025
subst 28024 436 2093 6826 28026
* 6817 17
spec 14032 17 14033
* 163 17
* 161 127
= 28031 1121
refl 28030
law 28033
subst 28032 163 6817 12159 28034
= 1 28031
spec 19796 17 19797
subst 28036 28030 28013 28037 28034
subst 28021 28030 28028 28035 28038
subst 28021 28028 28022 28029 28039
subst 28021 28022 13996 28027 28040
refl 28018
law 28042
subst 28020 28013 13996 28041 28043
+ 1 28015
= 28016 28045
refl 28014
law 28047
subst 28046 163 6817 12159 28048
subst 28017 28018 28011 28044 28049
* 142 25
+ 161 1490
= 28051 28052
* 282 8
+ 1839 1346
= 28054 28055
all 28056
spec 74 127 3244
spec 28057 5 28058
spec 28053 8678 28059
subst 28010 28014 28011 28050 28060
subst 28010 28011 27985 28012 28061
refl 28007
law 28063
subst 28009 28001 27985 28062 28064
+ 1 28004
= 28005 28066
= 28003 1
* 51 8678
+ 248 28069
+ 5046 26696
= 28071 1
+ 5 28069
+ 17 26696
= 28074 25
spec 56 8678 3244
refl 28073
law 28077
subst 28075 28069 8678 28076 28078
+ 1 26696
= 28071 28080
refl 28070
law 28082
subst 28081 248 5 5031 28083
subst 28072 28073 27990 28079 28084
spec 26716 8678 26717
subst 28068 28070 27990 28085 28086
refl 28002
law 28088
subst 28067 28000 27990 28087 28089
subst 28006 28007 27994 28065 28090
spec 12316 27990 12317
subst 27993 28002 27994 28091 28092
subst 27993 27994 27987 27999 28093
* 12295 15964
* 10112 9061
= 28096 12314
= 9061 1
* 10945 5
* 12295 17
= 28100 1
+ 248 69
+ 5046 436
= 28103 1
+ 5 69
+ 17 436
= 28106 25
refl 28105
law 28108
subst 28107 69 8678 14479 28109
= 28103 27547
refl 28102
law 28112
subst 28111 248 5 5031 28113
subst 28104 28105 27990 28110 28114
= 26790 26793
spec 8296 17 8297
spec 28116 5 28117
subst 28101 28102 27990 28115 28118
= 9061 1442
refl 15964
law 28121
subst 28120 183 10945 10976 28122
subst 28098 28099 27990 28119 28123
refl 28095
law 28125
subst 28097 15964 27990 28124 28126
* 1 9061
= 27980 28128
subst 28129 386 12295 12337 27983
subst 27989 28095 27991 28127 28130
subst 27989 27991 27987 28094 28131
subst 27988 27979 27987 28132 27983
* 10945 12292
+ 17 2088
* 12295 28135
= 28136 1
+ 8678 13996
+ 12292 28138
+ 2093 27617
+ 28135 28140
= 28141 1
+ 6817 28138
+ 5 28143
+ 2088 28140
+ 17 28145
= 28146 25
= 28145 1
+ 8678 28011
+ 2088 27617
+ 2093 28150
= 28151 27246
refl 28149
law 28153
subst 28152 28011 27985 28012 28154
+ 2088 27246
+ 2093 12153
= 28156 28157
+ 884 8
+ 884 1
+ 5 28160
= 28159 28161
all 28162
spec 34 6817 3244
spec 28163 8678 28164
spec 28158 13996 28165
subst 28148 28149 27986 28155 28166
refl 28144
law 28168
subst 28147 28143 27986 28167 28169
+ 28135 1
+ 17 12153
= 28171 28172
spec 25331 6817 25332
spec 28173 28138 28174
subst 28142 28144 27987 28170 28175
* 51 12292
* 17 12292
+ 28177 28178
* 51 28135
* 127 28135
+ 28180 28181
= 28182 1
+ 12292 28178
+ 28135 28181
= 28185 28171
= 28181 1
+ 69 27653
* 127 2088
+ 436 28189
= 28190 1
+ 8678 27653
+ 2093 28189
= 28193 27246
= 28189 1
* 8678 127
spec 16822 127 16823
* 436 142
= 28198 6823
refl 27663
law 28200
subst 28199 69 8678 14479 28201
= 1 28198
spec 16832 127 16833
subst 28203 27663 27653 28204 28201
subst 28195 27663 28196 28202 28205
subst 28195 28196 13996 28197 28206
refl 28192
law 28208
subst 28194 27653 13996 28207 28209
+ 1 28189
= 28190 28211
refl 28188
law 28213
subst 28212 69 8678 14479 28214
subst 28191 28192 28138 28210 28215
* 127 25
+ 436 341
= 28217 28218
spec 26168 5 26169
spec 28219 6817 28220
subst 28187 28188 28138 28216 28221
refl 28184
law 28223
subst 28186 28178 28138 28222 28224
+ 1 28181
= 28182 28226
= 28180 1
+ 248 27335
* 51 2088
+ 5046 28230
= 28231 1
+ 5 27335
+ 17 28230
= 28234 25
spec 56 6817 3244
refl 28233
law 28237
subst 28235 27335 6817 28236 28238
+ 1 28230
= 28231 28240
refl 28229
law 28242
subst 28241 248 5 5031 28243
subst 28232 28233 12292 28239 28244
spec 26716 6817 26717
subst 28228 28229 12292 28245 28246
refl 28179
law 28248
subst 28227 28177 12292 28247 28249
subst 28183 28184 28139 28225 28250
spec 28116 12292 28117
subst 28137 28179 28139 28251 28252
subst 28137 28139 27987 28176 28253
* 10945 4520
* 12295 9070
= 28256 26790
refl 28255
law 28258
subst 28257 4520 12292 12341 28259
* 1 9070
= 27976 28261
refl 27970
law 28263
subst 28262 183 10945 10976 28264
subst 27978 28255 28134 28260 28265
subst 27978 28134 27987 28254 28266
subst 27978 27987 27979 28133 28267
subst 27978 27979 22189 27984 28268
subst 27977 27970 22189 28269 28264
* 23698 1
= 28271 27851
= 1 27973
= 27973 1
* 599 386
* 28275 22189
* 606 648
* 28277 23698
* 1 23698
= 28278 28279
spec 11848 386 11849
refl 28276
law 28282
subst 28280 28275 22189 28281 28283
= 1 28278
* 28277 1
* 606 658
= 28286 28287
spec 11875 386 11876
spec 28288 22189 28289
subst 28285 28276 27971 28290 28283
subst 28274 28276 27793 28284 28291
refl 27971
law 28293
subst 28273 27971 27793 28292 28294
refl 27794
law 28296
subst 28272 27793 27971 28295 28297
subst 27975 22189 27970 28270 28298
* 9070 1
* 22743 28300
* 27976 2232
= 28301 28302
* 22789 59
* 655 4157
= 28304 28305
all 28306
* 8521 59
* 955 70
= 28308 28309
all 28310
all 28311
spec 442 183 3244
spec 28312 599 28313
spec 28307 4520 28314
spec 28303 27834 28315
subst 27969 27972 27794 28299 28316
refl 27855
law 28318
subst 27968 27855 27794 28317 28319
refl 27849
law 28321
subst 27967 27794 27855 28320 28322
subst 27854 27857 27840 27965 28323
+ 27846 1
= 27847 28325
refl 27845
law 28327
subst 28326 27792 27795 3244 28328
subst 27848 27849 27840 28324 28329
+ 27827 1
* 23699 28331
+ 27846 27943
= 28332 28333
* 27816 8
+ 27817 27949
= 28335 28336
all 28337
spec 74 22190 3244
spec 28338 27835 28339
spec 28334 1 28340
subst 27843 27845 27840 28330 28341
mp 27841 27842 28342
intro 28343
mp 27833 27837 28344
intro 28345
mp 27825 3244 28346
intro 28347
gen 28348
mp 27798 27814 28349
intro 28350
dne 28351
mp 27791 3244 28352
intro 28353
gen 28354
mp 27721 27782 28355
intro 28356
dne 28357
mp 27718 3244 28358
intro 28359
gen 28360
mp 465 3244 28361
intro 28362
dne 28363
intro 28364
intro 28365
intro 28366
intro 28367
gen 28368
gen 28369
gen 28370
gen 28371
mp 488 27708 28372
intro 28373
* 1965 69
= 28375 1
* 127 83
* 127 69
* 142 28378
= 28379 1
* 127 14005
* 161 163
= 1 28382
spec 19796 70 19797
refl 438
law 28385
subst 28383 438 28381 28384 28386
= 28379 1490
= 28378 1
* 17 163
= 1 28390
= 28390 1
= 28390 70
refl 14005
law 28394
subst 28393 70 1442 6862 28395
subst 28392 27651 27519 27672 28396
subst 28391 14005 27519 28397 28395
* 17 64
= 28013 1
= 28022 59
refl 2329
law 28402
subst 28401 69 8678 14479 28403
* 1442 5
spec 6876 5 6877
* 70 5
= 28030 1442
refl 28407
law 28409
subst 28408 70 1442 6862 28410
= 1 28030
spec 6888 5 6891
subst 28412 28407 28399 28413 28410
subst 28400 28407 28405 28411 28414
subst 28400 28405 2329 28406 28415
subst 28400 2329 27519 28404 28416
= 28378 341
refl 83
law 28419
subst 28418 59 64 8683 28420
subst 28389 28399 27519 28417 28421
subst 28389 27519 14005 28398 28422
refl 28377
law 28424
subst 28388 83 14005 28423 28425
subst 28380 28381 438 28387 28426
spec 26633 59 26634
subst 28376 28377 438 28427 28428
gen 28429
gen 28430
gen 28431
gen 28432
mp 443 28374 28433
intro 28434
* 17 2772
s 28436
= 15967 28437
imp 28438 89
all 28439
imp 28440 89
s 59
* 6 28442
= 28443 429
spec 28439 28442 3244
s 64
* 208 28446
* 1 8499
s 28448
= 28447 28449
* 6 5
s 28451
* 9403 28452
= 28453 1
+ 8499 28448
+ 8499 28455
+ 8499 28456
+ 1 28457
+ 1 28458
+ 1 28459
+ 51 28460
+ 51 28461
* 208 9017
s 28463
* 6 2698
s 28465
= 1 28466
= 28466 1
+ 28461 51
+ 427 428
+ 427 28470
+ 427 28471
+ 5 28472
+ 5 28473
+ 5 28474
+ 51 28475
+ 28476 51
= 28477 1
+ 28460 51
+ 51 28479
+ 28475 51
+ 51 28481
= 28482 319
= 28481 1
+ 51 28459
+ 1 28485
spec 26746 28459 26748
+ 28459 51
+ 1 28488
+ 28474 51
+ 5 28490
= 28491 8
= 28490 1
+ 51 28458
+ 1 28494
spec 26746 28458 26748
+ 28458 51
+ 1 28497
+ 28473 51
+ 5 28499
= 28500 8
= 28499 1
+ 51 28457
+ 1 28503
spec 26746 28457 26748
+ 28457 51
+ 1 28506
+ 28472 51
+ 5 28508
= 28509 8
= 28508 1
+ 51 28456
+ 8499 28512
+ 427 319
= 28514 9625
spec 9616 51 9617
spec 28515 28456 28516
+ 28456 51
+ 8499 28518
+ 28471 51
+ 427 28520
= 28521 2704
= 28520 1
+ 51 28455
+ 8499 28524
spec 28515 28455 28516
+ 28455 51
+ 8499 28527
+ 28470 51
+ 427 28529
= 28530 2704
= 28529 1
+ 51 28448
+ 8499 28533
spec 28515 28448 28516
+ 28448 51
+ 8499 28536
+ 428 51
+ 427 28538
= 28539 2704
+ 428 1
+ 1 428
= 28541 28542
spec 15 28448 3244
spec 28543 51 28544
refl 28537
law 28546
subst 28540 28536 28533 28545 28547
+ 28470 1
+ 427 28541
= 28549 28550
+ 2772 5
+ 28552 1
= 28553 9613
all 28554
spec 23 8499 3244
spec 28555 28448 28556
spec 28551 51 28557
subst 28532 28537 28534 28548 28558
subst 28532 28534 28524 28535 28559
refl 28528
law 28561
subst 28531 28527 28524 28560 28562
+ 28471 1
+ 427 28549
= 28564 28565
spec 28555 28455 28556
spec 28566 51 28567
subst 28523 28528 28525 28563 28568
subst 28523 28525 28512 28526 28569
refl 28519
law 28571
subst 28522 28518 28512 28570 28572
+ 28472 1
+ 427 28564
= 28574 28575
spec 28555 28456 28556
spec 28576 51 28577
subst 28511 28519 28513 28573 28578
subst 28511 28513 28503 28517 28579
refl 28507
law 28581
subst 28510 28506 28503 28580 28582
+ 28473 1
+ 5 28574
= 28584 28585
spec 22 28457 25373
spec 28586 51 28587
subst 28502 28507 28504 28583 28588
subst 28502 28504 28494 28505 28589
refl 28498
law 28591
subst 28501 28497 28494 28590 28592
+ 28474 1
+ 5 28584
= 28594 28595
spec 22 28458 25373
spec 28596 51 28597
subst 28493 28498 28495 28593 28598
subst 28493 28495 28485 28496 28599
refl 28489
law 28601
subst 28492 28488 28485 28600 28602
+ 28475 1
+ 5 28594
= 28604 28605
spec 22 28459 25373
spec 28606 51 28607
subst 28484 28489 28486 28603 28608
subst 28484 28486 28461 28487 28609
refl 28480
law 28611
subst 28483 28479 28461 28610 28612
+ 28476 1
+ 51 28604
= 28614 28615
spec 8246 28460 8247
spec 28616 51 28617
subst 28478 28480 28462 28613 28618
s 28461
= 1 28477
+ 28461 0
s 28622
+ 28476 0
s 28624
= 28625 208
add0 28461
law 28627
refl 28623
law 28629
subst 28626 28622 28461 28628 28630
addS 28461 0
law 28632
subst 28478 28623 28620 28631 28633
refl 28469
law 28635
subst 28621 28469 28620 28634 28636
= 28466 208
= 28465 1
* 319 9510
+ 5 427
+ 5 28641
+ 51 28642
* 8242 28643
= 28644 1
+ 1 28456
+ 9510 28646
+ 5 28471
+ 28643 28648
= 28649 1
+ 9509 28646
+ 51 28651
+ 28642 28648
+ 51 28653
= 28654 319
= 28653 1
+ 9508 28646
+ 1 28657
+ 28641 28648
+ 5 28659
= 28660 8
= 28659 1
+ 8499 28646
+ 1 28663
+ 427 28648
+ 5 28665
= 28666 8
spec 9612 28456 9618
refl 28664
law 28669
subst 28667 28663 28458 28668 28670
+ 28641 1
= 28672 9611
spec 22 8499 25373
spec 28673 28646 28674
subst 28662 28664 28459 28671 28675
refl 28658
law 28677
subst 28661 28657 28459 28676 28678
+ 28642 1
+ 5 28672
= 28680 28681
spec 22 9508 25373
spec 28682 28646 28683
subst 28656 28658 28460 28679 28684
refl 28652
law 28686
subst 28655 28651 28460 28685 28687
+ 28643 1
+ 51 28680
= 28689 28690
spec 8246 9509 8247
spec 28691 28646 28692
subst 28650 28652 28461 28688 28693
* 51 9510
* 1 9510
+ 28695 28696
* 51 28643
* 5 28643
+ 28698 28699
= 28700 1
+ 9510 28696
+ 28643 28699
= 28703 28689
= 28699 1
* 1 9509
+ 52 28706
* 5 28642
+ 9529 28708
= 28709 1
+ 1 28706
+ 5 28708
= 28712 8
= 28708 1
* 1 9508
+ 8499 28715
* 5 28641
+ 427 28717
= 28718 2704
* 5 8
+ 427 59
= 28720 28721
spec 73 1 9540
spec 28722 8499 28723
refl 28716
law 28725
subst 28719 28715 28455 28724 28726
spec 28722 9508 28723
subst 28714 28716 28456 28727 28728
refl 28711
law 28730
subst 28713 28706 28456 28729 28731
+ 1 28708
= 28709 28733
refl 28707
law 28735
subst 28734 52 1 9533 28736
subst 28710 28711 28646 28732 28737
spec 9539 9509 9541
subst 28705 28707 28646 28738 28739
refl 28702
law 28741
subst 28704 28696 28646 28740 28742
+ 1 28699
= 28700 28744
= 28698 1
* 51 9509
+ 2684 28747
* 51 28642
+ 2684 28749
= 28750 1
+ 51 28747
+ 51 28749
= 28753 319
= 28749 1
* 51 9508
+ 55 28756
* 51 28641
+ 248 28758
= 28759 1
+ 1 28756
+ 5 28758
= 28762 8
= 28758 1
* 51 8499
+ 55 28765
* 51 427
+ 248 28767
= 28768 1
+ 1 28765
+ 5 28767
= 28771 8
spec 56 8499 3244
refl 28770
law 28774
subst 28772 28765 8499 28773 28775
+ 1 28767
= 28768 28777
refl 28766
law 28779
subst 28778 55 1 7240 28780
subst 28769 28770 9508 28776 28781
spec 8276 1 8277
spec 8275 8499 28783
subst 28764 28766 9508 28782 28784
refl 28761
law 28786
subst 28763 28756 9508 28785 28787
+ 1 28758
= 28759 28789
refl 28757
law 28791
subst 28790 55 1 7240 28792
subst 28760 28761 9509 28788 28793
spec 8275 9508 28783
subst 28755 28757 9509 28794 28795
refl 28752
law 28797
subst 28754 28747 9509 28796 28798
+ 1 28749
= 28750 28800
refl 28748
law 28802
subst 28801 2684 51 8260 28803
subst 28751 28752 9510 28799 28804
spec 8272 9509 8278
subst 28746 28748 9510 28805 28806
refl 28697
law 28808
subst 28745 28695 9510 28807 28809
subst 28701 28702 28647 28743 28810
spec 8295 9510 9570
subst 28645 28697 28647 28811 28812
subst 28645 28647 28461 28694 28813
* 319 9017
* 8242 2698
= 28816 8293
refl 28815
law 28818
subst 28817 9017 9510 9586 28819
* 1 2698
= 28465 28821
refl 28463
law 28823
subst 28822 208 319 9235 28824
subst 28639 28815 28640 28820 28825
subst 28639 28640 28461 28814 28826
refl 28464
law 28828
subst 28638 28463 28461 28827 28829
subst 28468 28620 28469 28637 28830
subst 28468 28469 28462 28619 28831
subst 28467 28464 28462 28832 28829
+ 51 9508
* 8240 28834
+ 51 8242
+ 51 28641
* 28836 28837
= 28838 1
+ 1 28646
+ 51 28840
+ 28834 28841
+ 5 28648
+ 51 28843
+ 28837 28844
= 28845 1
+ 9508 28841
+ 51 28847
+ 28641 28844
+ 51 28849
= 28850 319
= 28849 1
+ 8499 28841
+ 1 28853
+ 427 28844
+ 5 28855
= 28856 8
= 28855 1
+ 8499 28840
+ 51 28859
+ 427 28843
+ 51 28861
= 28862 319
= 28861 1
spec 9612 28646 9618
subst 28864 28664 28459 28671 28865
refl 28860
law 28867
subst 28863 28859 28459 28866 28868
spec 28515 28840 28516
subst 28858 28860 28485 28869 28870
refl 28854
law 28872
subst 28857 28853 28485 28871 28873
spec 28673 28841 28674
subst 28852 28854 28486 28874 28875
subst 28852 28486 28461 28487 28876
refl 28848
law 28878
subst 28851 28847 28461 28877 28879
+ 28837 1
+ 51 28672
= 28881 28882
spec 8246 9508 8247
spec 28883 28841 28884
subst 28846 28848 28462 28880 28885
* 51 28834
* 319 28834
+ 28887 28888
* 51 28837
* 8242 28837
+ 28890 28891
= 28892 1
+ 28834 28888
+ 28837 28891
= 28895 28881
= 28891 1
+ 1 28455
+ 28834 28898
+ 5 28470
+ 28837 28900
= 28901 1
+ 9508 28898
+ 51 28903
+ 28641 28900
+ 51 28905
= 28906 319
= 28905 1
+ 8499 28898
+ 1 28909
+ 427 28900
+ 5 28911
= 28912 8
spec 9612 28455 9618
refl 28910
law 28915
subst 28913 28909 28646 28914 28916
spec 28673 28898 28674
subst 28908 28910 28840 28917 28918
refl 28904
law 28920
subst 28907 28903 28840 28919 28921
spec 28883 28898 28884
subst 28902 28904 28841 28922 28923
* 1 28834
+ 28887 28925
* 5 28837
+ 28890 28927
= 28928 1
+ 28834 28925
+ 28837 28927
= 28931 28881
= 28927 1
+ 52 28715
+ 9529 28717
= 28935 1
+ 1 28715
+ 5 28717
= 28938 8
refl 28937
law 28940
subst 28939 28715 28455 28724 28941
+ 1 28717
= 28935 28943
refl 28934
law 28945
subst 28944 52 1 9533 28946
subst 28936 28937 28898 28942 28947
spec 9539 9508 9541
subst 28933 28934 28898 28948 28949
refl 28930
law 28951
subst 28932 28925 28898 28950 28952
+ 1 28927
= 28928 28954
= 28890 1
+ 2684 28756
+ 2684 28758
= 28958 1
+ 51 28756
+ 51 28758
= 28961 319
refl 28960
law 28963
subst 28962 28756 9508 28785 28964
= 28958 28789
refl 28957
law 28967
subst 28966 2684 51 8260 28968
subst 28959 28960 28834 28965 28969
spec 8272 9508 8278
subst 28956 28957 28834 28970 28971
refl 28926
law 28973
subst 28955 28887 28834 28972 28974
subst 28929 28930 28899 28953 28975
spec 8295 28834 9570
subst 28897 28926 28899 28976 28977
subst 28897 28899 28841 28924 28978
refl 28894
law 28980
subst 28896 28888 28841 28979 28981
+ 1 28891
= 28892 28983
refl 28889
law 28985
subst 28984 28887 28834 28972 28986
subst 28893 28894 28842 28982 28987
* 28836 1
+ 55 8293
= 28989 28990
spec 8296 319 8297
spec 28991 28834 28992
subst 28839 28889 28842 28988 28993
subst 28839 28842 28462 28886 28994
* 208 1
s 28996
* 8240 28997
* 28836 28452
= 28999 28989
= 28452 1
+ 9508 51
+ 28641 51
= 29003 1
+ 1 9588
spec 26746 8499 26748
+ 1 9633
+ 5 9635
= 29008 8
refl 29007
law 29010
subst 29009 9633 9588 9634 29011
spec 28673 51 28674
subst 29004 29007 29005 29012 29013
subst 29004 29005 28834 29006 29014
s 9508
= 1 29003
+ 9508 0
s 29018
+ 28641 0
s 29020
= 29021 208
add0 9508
law 29023
refl 29019
law 29025
subst 29022 29018 9508 29024 29026
addS 9508 0
law 29028
subst 29004 29019 29016 29027 29029
refl 29002
law 29031
subst 29017 29002 29016 29030 29032
= 28452 208
= 28451 1
* 319 1
* 8242 5
= 29037 1
+ 55 8499
+ 248 427
= 29040 9531
refl 29039
law 29042
subst 29041 55 1 7240 29043
spec 8295 1 9570
subst 29038 29039 9508 29044 29045
= 28451 64
refl 28996
law 29048
subst 29047 208 319 9235 29049
subst 29035 29036 9508 29046 29050
refl 28997
law 29052
subst 29034 28996 9508 29051 29053
subst 29001 29016 29002 29033 29054
subst 29001 29002 28834 29015 29055
refl 28998
law 29057
subst 29000 28997 28834 29056 29058
* 1 28452
= 28453 29060
s 208
= 9403 1
+ 319 51
+ 8242 51
= 29065 1
+ 51 8330
+ 51 9210
= 29068 319
refl 29067
law 29070
subst 29069 8330 319 9209 29071
spec 8245 51 9516
subst 29066 29067 8240 29072 29073
s 319
= 1 29065
+ 319 0
s 29077
+ 8242 0
s 29079
= 29080 208
add0 319
law 29082
refl 29078
law 29084
subst 29081 29077 319 29083 29085
addS 319 0
law 29087
subst 29066 29078 29075 29086 29088
refl 29064
law 29090
subst 29076 29064 29075 29089 29091
= 9403 208
refl 29062
law 29094
subst 29093 208 319 9235 29095
subst 29063 29075 29064 29092 29096
subst 29063 29064 8240 29074 29097
* 29062 28997
refl 29099
law 29100
subst 29061 29062 8240 29098 29101
subst 28454 28998 28835 29059 29102
subst 28454 28835 28462 28995 29103
subst 28454 28462 28464 28833 29104
subst 28450 208 5 18006 29105
mp 28444 28445 29106
intro 29107
mp 28441 3244 29108
intro 29109
gen 29110
mp 211 17999 29111
intro 29112
dne 29113
intro 29114
gen 29115
mp 435 28435 29116
intro 29117
spec 213 1 3244
mp 207 29119 16215
intro 29120
gen 29121
mp 426 29118 29122
intro 29123
imp 413 89
all 29125
= 24083 17
imp 29127 89
all 29128
imp 29129 89
imp 29130 89
imp 703 29131
imp 29132 89
imp 29133 89
all 29134
imp 29135 89
* 208 5
spec 403 29137 3244
spec 29136 17 29138
imp 711 89
all 29140
imp 29141 89
spec 29140 1 3244
imp 24090 711
* 468 1
+ 29145 5
= 29146 599
imp 29147 89
all 29148
imp 29149 89
imp 29150 89
imp 21921 29151
imp 29152 89
imp 29153 21930
all 29154
= 406 606
imp 29156 89
all 29157
imp 29158 89
imp 29159 89
imp 272 29160
imp 29161 89
= 606 274
imp 29163 89
all 29164
imp 29165 89
imp 29166 89
imp 272 29167
imp 29168 89
imp 29162 29169
all 29170
all 29171
spec 417 127 3244
spec 29172 17 29173
spec 29155 5 29174
spec 29144 1 29175
mp 413 29176 3244
mp 281 29143 29177
intro 29178
mp 29142 3244 29179
intro 29180
gen 29181
mp 29126 29139 29182
intro 29183
dne 29184
gen 29185
gen 29186
gen 29187
mp 424 29124 29188
intro 29189
mp 412 3244 24229
intro 29191
dne 29192
mp 272 3244 29193
mp 410 3244 3244
intro 29195
intro 29196
mp 412 3244 29197
intro 29198
dne 29199
spec 551 1 3244
= 1 24242
subst 29202 406 142 3244 24250
subst 5086 406 274 24251 29203
mp 275 29201 29204
intro 29205
mp 553 3244 29206
intro 29207
gen 29208
mp 409 29200 29209
intro 29210
dne 29211
mp 278 29194 29212
intro 29213
intro 29214
gen 29215
gen 29216
gen 29217
gen 29218
mp 418 29190 29219
intro 29220
= 392 183
imp 29222 89
all 29223
imp 29224 89
imp 29225 89
imp 390 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
imp 402 29231
all 29232
= 18007 0
imp 29234 89
all 29235
imp 29236 89
imp 29237 89
imp 4719 29238
imp 29239 89
imp 29240 89
all 29241
imp 29242 89
ind 402
+ 58 0
= 29245 0
imp 29246 89
all 29247
imp 29248 89
imp 29249 89
imp 323 29250
imp 29251 89
spec 29241 0 3244
mp 323 3244 27723
* 208 0
+ 29255 0
= 29256 0
spec 29247 0 3244
* 6 0
+ 29259 0
= 29260 1
mul0 208
law 29262
add0 29255
law 29264
subst 29261 29255 0 29263 29265
mp 29257 29258 29266
intro 29267
mp 29249 29254 29268
intro 29269
mp 29252 29253 29270
intro 29271
mp 29243 29244 29272
+ 658 5
= 29274 386
imp 29275 89
all 29276
imp 29277 89
imp 29278 89
imp 15053 29279
imp 29280 89
imp 29281 89
all 29282
imp 29283 89
mp 396 3244 3244
intro 29285
intro 29286
mp 398 3244 29287
intro 29288
dne 29289
+ 24281 5
= 29291 648
imp 29292 89
all 29293
imp 29294 89
imp 29295 89
imp 18033 29296
imp 29297 89
imp 29298 89
all 29299
imp 29300 89
= 6 386
imp 29302 89
= 9337 648
imp 29304 89
all 29305
imp 29306 89
+ 658 183
= 29308 386
imp 29309 89
all 29310
imp 29311 89
imp 29312 89
imp 29307 29313
imp 29314 89
spec 29299 6 3244
imp 27749 89
imp 29317 9433
imp 4747 29318
spec 225 6 3244
spec 29319 386 29320
mp 23445 29321 3244
mp 29303 29322 3244
mp 29307 3244 29323
+ 391 6
= 29325 183
spec 29310 1 3244
+ 655 183
= 29328 1
s 392
s 24272
= 29331 208
refl 29330
law 29333
subst 29332 392 17 3244 29334
addS 391 5
law 29336
subst 29329 29330 183 29335 29337
mp 29326 29327 29338
intro 29339
mp 29312 29324 29340
intro 29341
mp 29315 29316 29342
intro 29343
mp 29301 3244 29344
intro 29345
+ 658 0
= 29347 386
imp 29348 89
all 29349
imp 29350 89
imp 29351 89
imp 15899 29352
imp 29353 89
spec 29299 0 3244
spec 323 127 3244
mp 15899 3244 29356
* 386 208
+ 29358 0
= 29359 183
spec 29349 208 3244
+ 24688 0
= 29362 1
+ 391 386
= 24535 1
+ 64 1
+ 64 183
= 29366 29367
= 1 648
= 1 183
refl 6
law 29371
subst 29370 6 386 3244 29372
refl 386
law 29374
subst 29369 386 6 29373 29375
+ 58 6
refl 29377
law 29378
subst 29368 6 386 29376 29379
subst 29365 29325 183 29338 29380
mulS 386 1
law 29382
add0 29358
law 29384
subst 29363 29358 29364 29383 29385
subst 29363 29364 183 29381 29386
mp 29360 29361 29387
intro 29388
mp 29351 29357 29389
intro 29390
mp 29354 29355 29391
intro 29392
mp 29301 3244 29393
intro 29394
mp 29303 29346 29395
intro 29396
dne 29397
mp 29301 3244 29398
intro 29399
gen 29400
mp 395 29290 29401
intro 29402
dne 29403
intro 29404
mp 398 3244 24427
intro 29406
dne 29407
mp 390 29405 29408
mp 29284 3244 29409
intro 29410
gen 29411
mp 401 3244 29412
intro 29413
dne 29414
intro 29415
gen 29416
mp 29233 29273 29417
gen 29418
mp 404 29221 29419
intro 29420
imp 9438 371
imp 332 29422
all 29423
imp 29424 375
imp 29425 89
imp 29426 89
imp 332 29427
imp 29428 89
imp 29429 89
all 29430
imp 29431 89
imp 383 29432
all 29433
imp 1727 371
imp 332 29435
all 29436
imp 29437 215
imp 29438 89
imp 29439 89
imp 332 29440
imp 29441 89
imp 29442 89
all 29443
imp 29444 89
ind 383
= 59 183
imp 29447 89
all 29448
imp 29449 89
imp 1727 29450
imp 332 29451
all 29452
imp 117 89
imp 29453 29454
imp 29455 89
imp 29456 89
imp 323 29457
imp 29458 89
spec 29443 208 3244
= 319 0
imp 29461 89
all 29462
imp 29463 89
spec 196 0 3244
spec 4821 0 4824
mp 332 29466 3244
mp 1727 29467 3244
mp 29464 29465 29468
intro 29469
dne 29470
intro 29471
intro 29472
gen 29473
mp 29453 3244 29474
mp 117 29475 24065
intro 29476
mp 29456 29254 29477
intro 29478
mp 29459 29460 29479
intro 29480
mp 29445 29446 29481
= 8 648
imp 29483 89
all 29484
imp 29485 89
imp 29486 371
imp 332 29487
all 29488
imp 29489 8827
imp 29490 89
imp 29491 89
imp 332 29492
imp 29493 89
imp 29494 89
all 29495
imp 29496 89
* 5 183
= 319 29498
imp 29499 89
all 29500
imp 29501 89
* 17 386
= 59 29503
imp 29504 89
all 29505
imp 29506 89
imp 9438 29507
imp 332 29508
all 29509
= 128 29498
imp 29511 89
all 29512
imp 29513 89
imp 29514 89
imp 29510 29515
imp 29516 89
imp 29517 89
imp 29502 29518
imp 29519 89
spec 29495 9580 3244
spec 338 6 11278
mp 332 29522 3244
spec 323 5 3244
mp 16234 29523 29524
mp 29502 3244 29525
imp 29370 89
spec 14489 183 14491
imp 451 503
imp 332 29529
spec 29530 1 3244
mp 332 29531 3244
spec 354 17 15054
spec 224 183 9738
mp 9438 29534 3244
mp 29527 29535 3244
mp 390 29533 29536
mp 367 29532 29537
mp 371 29528 29538
mp 29507 3244 29539
intro 29540
= 64 29498
spec 29505 5 3244
= 1442 29503
subst 2641 1 183 3244 3548
* 1 386
= 391 29546
spec 66 183 3244
spec 29547 5 29548
subst 29544 183 1 29545 29549
mp 29542 29543 29550
intro 29551
mp 29507 3244 29552
intro 29553
mp 29527 29541 29554
intro 29555
dne 29556
intro 29557
intro 29558
gen 29559
mp 29510 3244 29560
= 8 29498
imp 29562 89
all 29563
imp 29564 89
spec 18381 1 18382
spec 24915 9580 29566
mp 136 29567 3244
spec 362 1 3244
spec 361 6 29569
mp 16234 29570 29524
mp 29565 29568 29571
mp 29514 29561 29572
intro 29573
mp 29517 29526 29574
intro 29575
mp 29520 29521 29576
intro 29577
intro 29578
mp 136 3244 3244
intro 29580
intro 29581
mp 376 3244 29582
intro 29583
dne 29584
mp 136 29579 29585
intro 29586
mp 374 3244 3244
intro 29588
intro 29589
mp 376 3244 29590
intro 29591
dne 29592
mp 374 29587 29593
intro 29594
mp 377 3244 3244
intro 29596
intro 29597
mp 379 3244 29598
intro 29599
dne 29600
mp 377 29595 29601
intro 29602
mp 379 3244 23411
intro 29604
dne 29605
mp 332 29603 29606
intro 29607
mp 380 29608 3244
mp 29497 3244 29609
intro 29610
gen 29611
mp 382 3244 29612
intro 29613
dne 29614
intro 29615
gen 29616
mp 29434 29482 29617
gen 29618
mp 385 29421 29619
intro 29620
+ 14504 1
= 29622 69
imp 29623 89
all 29624
imp 29625 89
= 25 14504
imp 29627 89
all 29628
imp 29629 89
= 128 26156
imp 29631 89
all 29632
imp 29633 89
+ 26156 1
= 29635 5
imp 29636 89
all 29637
imp 29638 89
imp 29639 136
imp 29634 29640
spec 24916 9529 24917
spec 29641 59 29642
= 5 9529
spec 3869 9529 3870
= 1 14504
refl 9529
law 29647
subst 29646 9529 5 8712 29648
mp 29644 29645 29649
mp 29630 29643 29650
= 29635 163
imp 29652 89
all 29653
imp 29654 89
imp 332 29655
imp 8893 29656
= 162 1871
imp 29658 89
all 29659
imp 29660 89
imp 123 29661
imp 8897 29662
all 29663
spec 8821 5 8822
spec 29664 51 29665
spec 29657 1 29666
mp 5035 29667 5106
mp 332 29668 3244
mp 29626 29651 29669
intro 29670
gen 29671
gen 29672
mp 363 29621 29673
intro 29674
+ 10952 1
= 29676 9210
imp 29677 89
all 29678
imp 29679 89
= 17555 18
imp 29681 89
all 29682
imp 29683 89
imp 29684 1392
all 29685
spec 181 5 3244
spec 29686 1 29687
spec 179 51 29688
= 184 9210
imp 29690 89
all 29691
imp 29692 89
= 29676 183
imp 29694 89
all 29695
imp 29696 89
+ 10957 1
= 29698 386
imp 29699 89
all 29700
imp 29701 89
= 29698 5
imp 29703 89
all 29704
imp 29705 89
imp 4747 29706
imp 29702 29707
+ 10142 1
= 29709 17
imp 29710 89
all 29711
imp 29712 89
= 29709 5
imp 29714 89
all 29715
imp 29716 89
imp 123 29717
imp 29713 29718
all 29719
spec 140 9210 3244
spec 29720 6 29721
spec 29708 8330 29722
= 9210 6
imp 27752 29706
spec 125 9210 3244
spec 29725 6 29726
subst 29370 6 8242 27763 29372
subst 27752 8242 6 29728 27750
mp 29724 29727 29729
mp 29697 29723 29730
= 7 9210
imp 29732 89
all 29733
imp 29734 89
spec 8631 8330 8636
mp 188 29736 3244
= 208 8330
spec 9203 8330 9204
subst 9211 8330 319 9209 9226
subst 9202 319 8330 29740 9235
mp 29738 29739 29741
mp 29735 29737 29742
mp 29693 29731 29743
mp 29680 29689 29744
intro 29745
gen 29746
gen 29747
mp 356 29675 29748
intro 29749
= 1490 436
imp 29751 89
all 29752
imp 29753 89
* 127 64
= 29755 69
spec 29752 64 3244
* 142 8678
= 29758 1
* 341 5
* 1871 17
= 29761 1442
refl 29760
law 29763
subst 29762 341 17 3244 29764
= 1 29761
spec 6848 5 6854
subst 29766 29760 29755 29767 29764
subst 29759 29760 69 29765 29768
mp 29756 29757 29769
intro 29770
mp 29754 3244 29771
intro 29772
gen 29773
mp 344 3244 29774
intro 29775
dne 29776
intro 29777
gen 29778
gen 29779
gen 29780
mp 353 29750 29781
intro 29782
+ 2684 1
= 29784 69
imp 29785 89
all 29786
imp 29787 89
= 29784 5
imp 29789 89
all 29790
imp 29791 89
imp 29792 332
imp 2688 29793
spec 4822 2684 4823
spec 29794 59 29795
= 51 2684
imp 8014 332
spec 125 51 3244
spec 29798 2684 29799
mp 29797 29800 9700
mp 2688 29796 29801
= 29784 163
imp 29803 89
all 29804
imp 29805 89
imp 332 29806
imp 580 29807
= 24966 1871
imp 29809 89
all 29810
imp 29811 89
imp 123 29812
imp 447 29813
all 29814
spec 24981 5 24982
spec 29815 51 29816
spec 29808 1 29817
mp 328 29818 3244
mp 332 29819 3244
mp 29788 29802 29820
intro 29821
intro 29822
gen 29823
gen 29824
mp 340 29783 29825
intro 29826
gen 16240
mp 324 29827 29828
intro 29829
= 51 255
imp 29831 89
all 29832
imp 29833 89
imp 29834 89
imp 253 29835
imp 29836 89
= 51 274
imp 29838 89
all 29839
imp 29840 89
imp 29841 89
imp 272 29842
imp 29843 89
s 6831
+ 29845 1
= 29846 288
imp 29847 89
all 29848
imp 29849 89
+ 293 6831
= 51 29851
imp 29852 89
all 29853
imp 29854 89
imp 29855 89
imp 29850 29856
imp 29857 89
imp 29844 29858
imp 266 29859
all 29860
all 29861
imp 29837 89
imp 29862 29863
imp 29864 89
imp 29865 89
imp 29837 29866
imp 29867 89
imp 29868 89
all 29869
imp 29870 89
spec 315 51 3244
s 2684
= 247 29873
imp 29874 89
all 29875
imp 29876 89
* 1 29873
+ 29878 51
= 51 29879
imp 29880 89
all 29881
imp 29882 89
imp 29883 89
imp 29877 29884
imp 29885 89
* 183 51
s 29887
= 7 29888
imp 29889 89
all 29890
imp 29891 89
* 1 29888
+ 29893 5
= 51 29894
imp 29895 89
all 29896
imp 29897 89
imp 29898 89
imp 29892 29899
imp 29900 89
+ 12165 1
* 286 51
s 29903
= 29902 29904
imp 29905 89
all 29906
imp 29907 89
* 1 29904
+ 29909 6817
= 51 29910
imp 29911 89
all 29912
imp 29913 89
imp 29914 89
imp 29908 29915
imp 29916 89
imp 29901 29917
imp 266 29918
all 29919
all 29920
imp 29886 89
imp 29921 29922
imp 29923 89
imp 29924 89
imp 29886 29925
imp 29926 89
spec 29869 51 3244
= 8191 29873
spec 29875 0 3244
= 1 29873
= 29873 1
= 29873 208
refl 29873
law 29934
subst 29933 2684 51 8260 29935
subst 29932 246 8195 8211 29936
subst 29931 29873 8195 29937 29935
subst 8194 8195 29873 29938 8223
mp 29929 29930 29939
intro 29940
mp 29877 3244 29941
* 0 29873
+ 29943 51
= 51 29944
spec 29881 0 3244
= 1 29944
= 29944 1
+ 0 51
spec 3 51 3244
= 29944 8330
= 29943 1
* 0 8195
spec 49 8195 3244
= 29943 48
refl 29943
law 29956
subst 29955 29873 8195 29937 29957
subst 29952 29953 0 29954 29958
refl 29944
law 29960
subst 29951 29943 0 29959 29961
subst 29948 29949 51 29950 29962
subst 29947 29944 51 29963 29961
mp 29945 29946 29964
intro 29965
mp 29883 29942 29966
intro 29967
mp 29886 3244 29968
mp 29921 3244 23491
mp 29886 29970 29968
intro 29971
mp 29924 29969 29972
intro 29973
mp 29927 29928 29974
intro 29975
mp 29871 29872 29976
intro 29977
gen 29978
mp 318 29830 29979
intro 29980
= 236 235
= 235 19762
imp 29983 15105
imp 8794 29984
= 19762 236
imp 29986 1637
imp 1392 29987
all 29988
spec 241 5 3244
spec 29989 17 29990
spec 29985 1 29991
mp 462 29992 8831
* 127 6
= 1 29994
refl 235
law 29996
subst 29995 235 236 3244 29997
mp 29982 29993 29998
subst 1026 5 17 29999 6969
mp 37 3244 30000
intro 30001
= 19762 235
imp 30003 7487
imp 147 30004
* 142 208
= 30006 236
imp 30007 15709
imp 17574 30008
all 30009
spec 241 17 3244
spec 30010 5 30011
spec 30005 1 30012
mp 132 30013 3244
mp 237 30014 3244
mp 37 3244 30015
intro 30016
mp 8826 30002 30017
intro 30018
dne 30019
intro 30020
gen 30021
gen 30022
gen 30023
mp 245 29981 30024
intro 30025
= 9580 0
= 142 143
= 1 10147
refl 10962
law 30030
subst 30029 10962 127 12327 30031
subst 30028 0 1 3549 30032
subst 5113 128 17 3244 30033
intro 30034
= 29366 0
= 25994 0
imp 30037 206
spec 233 64 3244
spec 30038 1 30039
+ 8678 5
= 30041 1
= 1 29498
mulS 1 5
law 30044
refl 9580
law 30046
subst 30043 9580 29366 30045 30047
subst 30042 9580 0 3244 30048
mp 30036 30040 30049
mp 206 30035 30050
intro 30051
+ 29994 9580
+ 29994 0
= 30053 30054
+ 1 29498
= 30056 8218
= 29498 0
imp 30057 30058
+ 1 29503
= 30060 13
= 29503 5
imp 30061 30062
all 30063
spec 46 9580 3244
spec 30064 0 30065
spec 30059 29994 30066
* 142 183
+ 30068 29498
= 30069 1
* 128 6
* 17431 183
= 30072 1
* 17 6
* 127 183
= 30075 1
+ 30068 0
= 1 30077
add0 29994
law 30079
refl 30054
law 30081
subst 30078 30054 29994 30080 30082
= 1 30068
refl 29994
law 30085
subst 30084 29994 30074 3244 30086
subst 30076 29994 30054 30083 30087
* 1 183
= 30072 30089
refl 30071
law 30091
subst 30090 128 17 3244 30092
subst 30073 30074 30054 30088 30093
+ 6817 127
+ 64 30095
+ 1 30096
= 1 30072
* 10953 8242
+ 5 142
* 30100 10945
= 30101 1
+ 1 64
+ 30103 30095
+ 27990 1
+ 5 25994
= 30105 30106
spec 22 64 25373
spec 30107 30095 30108
* 1 8242
* 127 8242
+ 30110 30111
* 5 10945
* 142 10945
+ 30113 30114
= 30115 1
+ 30103 30111
+ 27990 30114
= 30118 30105
= 30114 1
+ 127 6817
spec 6762 6817 6763
+ 26156 163
+ 14536 161
= 30124 1
+ 127 163
+ 142 161
= 30127 143
refl 30126
law 30129
subst 30128 163 6817 12159 30130
= 30124 12308
spec 53 127 3244
refl 30123
law 30134
subst 30132 26156 127 30133 30135
subst 30125 30126 30121 30131 30136
* 142 319
+ 14536 1490
= 30138 30139
spec 28057 51 28058
spec 30140 5 30141
subst 30120 30123 30121 30137 30142
subst 30120 30121 30095 30122 30143
refl 30117
law 30145
subst 30119 30111 30095 30144 30146
+ 1 30114
= 30115 30148
= 30113 1
+ 52 64
+ 9529 8678
+ 1 8678
= 30152 30153
refl 30151
law 30155
subst 30154 52 1 9533 30156
spec 9539 5 9541
subst 30150 30151 30103 30157 30158
refl 30112
law 30160
subst 30149 30110 30103 30159 30161
subst 30116 30117 30104 30147 30162
* 30100 1
+ 59 1490
= 30164 30165
spec 79 127 25493
spec 30166 8242 30167
subst 30102 30112 30104 30163 30168
subst 30102 30104 30097 30109 30169
* 10953 6
* 30100 183
= 30172 30164
refl 30171
law 30174
subst 30173 6 8242 27763 30175
spec 6762 1 6763
subst 30090 128 10953 30177 30092
subst 30073 30171 30099 30176 30178
subst 30073 30099 30097 30170 30179
subst 30098 30071 30097 30180 30092
+ 30095 30103
+ 2088 142
+ 30183 27990
= 30184 1
+ 64 127
+ 1 30186
+ 6817 30187
+ 8678 142
+ 5 30189
+ 2088 30190
= 30191 1
+ 6817 30186
+ 1 30193
+ 2088 30189
+ 5 30195
= 30196 8
+ 2088 25994
+ 8678 12153
= 30198 30199
spec 28163 64 28164
spec 30200 127 30201
refl 30194
law 30203
subst 30197 30193 30096 30202 30204
spec 28163 1 28164
spec 27220 30186 30206
subst 30192 30194 30097 30205 30207
+ 127 30103
+ 6817 30209
+ 142 27990
+ 2088 30211
= 30212 12153
= 30211 1
+ 127 64
+ 1 30215
+ 142 8678
+ 5 30217
= 30218 8
spec 6762 64 6763
refl 30216
law 30221
subst 30219 30215 30186 30220 30222
spec 20528 64 25770
subst 30214 30216 30187 30223 30224
refl 30210
law 30226
subst 30213 30209 30187 30225 30227
+ 30183 1
+ 2088 143
= 30229 30230
+ 884 5
+ 30232 1
= 30233 28159
all 30234
spec 23 6817 3244
spec 30235 127 30236
spec 30231 30103 30237
subst 30185 30210 30188 30228 30238
subst 30185 30188 30097 30208 30239
+ 30095 9580
+ 30183 29498
= 30242 30229
= 29498 1
= 29498 59
subst 30245 6 8242 27763 30047
subst 30244 30110 30103 30159 30246
refl 30241
law 30248
subst 30243 9580 30103 30247 30249
= 30069 30056
= 30068 1
= 30068 1490
subst 30253 6 8242 27763 30086
subst 30252 30111 30095 30144 30254
refl 30053
law 30256
subst 30251 29994 30095 30255 30257
subst 30070 30241 30182 30250 30258
subst 30070 30182 30097 30240 30259
subst 30070 30097 30071 30181 30260
subst 30070 30071 30054 30094 30261
mp 30055 30067 30262
mp 30027 30052 30263
mp 7487 3244 30264
intro 30265
gen 30266
mp 131 3244 30267
intro 30268
dne 30269
intro 30270
intro 30271
gen 30272
gen 30273
gen 30274
mp 242 30026 30275
intro 30276
+ 5 208
= 30278 0
= 208 0
imp 30279 30280
imp 232 30281
all 30282
= 8218 0
imp 30284 930
ind 232
mp 30285 30286 11337
= 9 0
nz 8
law 30289
s 18
= 30291 1
+ 17 6
= 1 30293
addS 5 1
law 30295
refl 30278
law 30297
subst 30294 30278 9 30296 30298
subst 30292 30278 0 3244 30299
mp 30288 30290 30300
intro 30301
dne 30302
intro 30303
intro 30304
gen 30305
mp 30283 30287 30306
gen 30307
mp 234 30277 30308
intro 30309
spec 8634 1 8635
spec 4749 5 30311
spec 22411 1 22412
mp 123 30313 3244
mp 202 30314 3244
mp 201 30312 30315
mp 219 30316 3244
mp 9117 9118 30317
intro 30318
dne 30319
intro 30320
intro 30321
gen 30322
gen 30323
mp 230 30310 30324
intro 30325
mp 207 29119 3244
spec 2495 1 3244
+ 648 5
= 30329 1
= 1 148
refl 150
law 30332
subst 30331 150 17 3244 30333
subst 1754 17 150 30334 8698
= 30329 143
+ 51 10953
+ 127 208
+ 142 6
= 1 30339
= 30339 1
+ 142 8242
= 30342 1
+ 51 17431
= 30344 319
refl 20524
law 30346
subst 30345 128 10953 30177 30347
+ 142 319
+ 51 143
= 30349 30350
spec 25762 51 25763
spec 30351 1 30352
subst 30343 20524 30337 30348 30353
= 30339 143
refl 30338
law 30356
subst 30355 208 319 9235 30357
subst 30341 20523 30337 30354 30358
subst 30340 30338 30337 30359 30357
+ 12295 1
+ 10112 5
= 30362 1
+ 10112 1
= 30364 30350
spec 8246 127 8247
spec 30365 1 30366
subst 30363 20524 30337 30348 30367
= 30329 13
refl 752
law 30370
subst 30369 386 12295 12337 30371
subst 30330 30361 30337 30368 30372
subst 30330 30337 30338 30360 30373
subst 30336 208 5 18006 30374
subst 30330 150 17 30335 30375
mp 4740 30328 30376
intro 30377
mp 2497 3244 30378
intro 30379
gen 30380
mp 211 30327 30381
intro 30382
dne 30383
mp 4743 3244 30384
intro 30385
= 127 128
subst 30387 0 1 3549 20309
subst 10104 25 5 3244 30388
mp 37 3244 30389
intro 30390
dne 30391
mp 4743 3244 30392
intro 30393
mp 207 30386 30394
intro 30395
dne 30396
mp 4743 3244 30397
intro 30398
gen 30399
mp 122 3244 30400
intro 30401
dne 30402
intro 30403
intro 30404
gen 30405
gen 30406
mp 226 30326 30407
intro 30408
= 8 183
imp 30410 89
all 30411
imp 30412 89
imp 2692 30413
all 30414
imp 221 30415
all 30416
imp 112 89
imp 30418 1727
all 30419
ind 221
mp 112 3244 3721
intro 30422
dne 30423
intro 30424
gen 30425
mp 30420 30421 30426
spec 190 1 3244
spec 189 17 30428
spec 8828 1 3244
imp 722 15923
spec 190 17 3244
spec 30431 1 30432
mp 136 30433 3244
subst 8510 208 5 18006 30434
mp 4743 3244 30435
intro 30436
mp 375 30430 30437
mp 367 30429 30438
subst 29486 208 5 18006 30439
mp 14970 3244 30440
intro 30441
gen 30442
mp 211 30327 30443
intro 30444
dne 30445
mp 30413 3244 30446
intro 30447
spec 112 6 3244
subst 9438 0 1 3549 30449
mp 30413 3244 30450
intro 30451
mp 207 30448 30452
intro 30453
dne 30454
intro 30455
gen 30456
intro 30457
gen 30458
mp 30417 30427 30459
mp 222 30409 30460
intro 30461
imp 30280 89
= 6 208
imp 30464 89
all 30465
imp 30466 89
imp 30463 30467
imp 213 30468
all 30469
= 0 208
imp 30471 89
all 30472
imp 30473 89
imp 993 30474
ind 213
dne 21720
intro 30477
mp 30475 30476 30478
= 208 208
spec 30465 1 3244
refl 208
law 30482
mp 30480 30481 30483
intro 30484
intro 30485
intro 30486
gen 30487
mp 30470 30479 30488
mp 214 30462 30489
intro 30490
mp 201 30312 3244
spec 124 5 18244
subst 1026 5 1 3244 6969
mp 2641 30493 30494
mp 219 30492 30495
mp 9117 9118 30496
intro 30497
intro 30498
gen 30499
gen 30500
mp 205 30491 30501
intro 30502
nz 1
law 30504
= 30278 9214
+ 1 6
= 30507 8218
= 6 0
imp 30508 30509
+ 1 183
= 30511 13
= 183 5
imp 30512 30513
all 30514
spec 46 208 3244
spec 30515 0 30516
spec 30510 5 30517
= 30293 1
= 1 10960
refl 9214
law 30521
subst 30520 9214 5 16626 30522
subst 27734 5 9214 30523 3244
+ 17 8242
= 30525 1
+ 17 319
= 30527 27743
spec 25606 51 25607
spec 30528 1 30529
subst 30526 8244 27731 27741 30530
= 30293 25
subst 30532 208 319 9235 30298
subst 30519 26745 27731 30531 30533
subst 30519 27731 7 27768 30534
subst 30519 7 9214 30524 30535
mp 30506 30518 30536
mp 30280 30505 30537
mp 89 3244 30538
intro 30539
gen 30540
mp 194 3244 30541
intro 30542
dne 30543
intro 30544
gen 30545
mp 197 30503 30546
intro 30547
spec 8627 1 3244
+ 386 5
= 30550 208
= 1 150
refl 25
law 30553
subst 30552 25 5 3244 30554
subst 1026 5 25 30555 6969
= 30550 1
+ 51 42
s 25
s 150
= 1 30560
= 30560 1
+ 42 51
+ 17060 51
= 30564 1
+ 1 10945
spec 26746 17 26748
+ 1 10952
+ 5 10957
= 30569 8
refl 30568
law 30571
subst 30570 10952 10945 10956 30572
+ 17060 1
= 30574 25604
spec 22 17 25373
spec 30575 51 30576
subst 30565 30568 30566 30573 30577
subst 30565 30566 30558 30567 30578
s 42
= 1 30564
+ 42 0
s 30582
+ 17060 0
s 30584
= 30585 208
add0 42
law 30587
refl 30583
law 30589
subst 30586 30582 42 30588 30590
addS 42 0
law 30592
subst 30565 30583 30580 30591 30593
refl 30563
law 30595
subst 30581 30563 30580 30594 30596
= 30560 208
refl 30559
law 30599
subst 30598 25 42 17094 30600
subst 30562 30580 30563 30597 30601
subst 30562 30563 30558 30579 30602
subst 30561 30559 30558 30603 30600
+ 12295 5
= 30605 1
+ 51 150
= 30607 319
refl 27743
law 30609
subst 30608 25 42 17094 30610
= 30361 20524
spec 8246 17 8247
spec 30612 1 30613
subst 30606 27743 30558 30611 30614
= 30550 13
refl 184
law 30617
subst 30616 183 10945 10976 30618
subst 30557 27742 30558 30615 30619
subst 30557 30558 30559 30604 30620
subst 30551 25 5 30556 30621
mp 185 30549 30622
intro 30623
mp 8629 3244 30624
intro 30625
gen 30626
mp 122 3244 30627
intro 30628
dne 30629
intro 30630
gen 30631
gen 30632
mp 191 30548 30633
intro 30634
spec 145 1 3244
+ 128 5
= 30637 18
= 17555 128
= 17431 127
imp 30639 30640
= 22955 8
= 22954 5
imp 30642 30643
all 30644
spec 40 128 3244
spec 30645 17 30646
spec 30641 5 30647
+ 17431 17
= 30649 1
+ 1 17060
+ 148 5
= 1 30652
= 30652 1
+ 5318 5
= 30655 1
+ 5 10953
spec 32 127 25622
+ 17 17431
= 30659 25
refl 25604
law 30661
subst 30660 128 10953 30177 30662
+ 5318 1
+ 17 143
= 30664 30665
spec 25331 127 25332
spec 30666 1 30667
subst 30656 25604 30657 30663 30668
subst 30656 30657 30651 30658 30669
= 30652 13
refl 174
law 30672
subst 30671 150 17060 17375 30673
subst 30654 30574 30651 30670 30674
subst 30653 174 30651 30675 30673
+ 10953 5
+ 30100 17
= 30678 1
+ 1 150
+ 5 148
= 30681 8
refl 30680
law 30683
subst 30682 150 17060 17375 30684
+ 30100 1
= 30686 20527
spec 22 127 25373
spec 30687 5 30688
subst 30679 30680 30651 30685 30689
= 30649 42
refl 30637
law 30692
subst 30691 128 10953 30177 30693
subst 30650 30677 30651 30690 30694
subst 30650 30651 174 30676 30695
subst 30650 174 18 3244 30696
mp 30638 30648 30697
mp 129 30636 30698
intro 30699
mp 147 3244 30700
intro 30701
gen 30702
mp 177 3244 30703
intro 30704
dne 30705
intro 30706
gen 30707
gen 30708
gen 30709
mp 182 30635 30710
intro 30711
= 12237 161
imp 30713 89
all 30714
imp 30715 89
= 12249 1201
imp 30717 89
all 30718
imp 30719 89
+ 6817 1490
+ 1201 30721
= 30722 161
spec 30718 30721 3244
+ 2088 64
+ 10521 30725
= 30726 1121
= 1 13136
refl 562
law 30729
subst 30728 562 142 3244 30730
subst 2595 142 562 30731 16070
* 13136 5
+ 2088 30733
+ 10521 30734
* 13136 1
= 30735 30736
= 1 17431
refl 128
law 30739
subst 30738 128 17 3244 30740
subst 1754 17 128 30741 8698
= 30735 1
+ 6817 884
+ 11257 30744
+ 64 30745
* 562 128
* 13136 17431
= 1 30748
= 30748 1
+ 5 282
* 30751 10953
+ 17 599
* 30753 30100
= 30754 1
+ 64 6817
+ 11257 884
+ 30756 30757
+ 8678 2088
+ 1051 14661
+ 30759 30760
= 30761 1
+ 6817 30757
+ 64 30763
+ 2088 30760
+ 8678 30765
= 30766 25994
+ 2088 25302
+ 1051 12153
= 30768 30769
spec 28163 11257 28164
spec 30770 884 30771
refl 30764
law 30773
subst 30767 30763 30745 30772 30774
+ 30759 1
= 30776 30199
spec 26103 6817 26104
spec 30777 30757 30778
subst 30762 30764 30746 30775 30779
* 5 10953
* 282 10953
+ 30781 30782
* 17 30100
* 599 30100
+ 30784 30785
= 30786 1
+ 30756 30782
+ 30759 30785
= 30789 30776
= 30785 1
+ 1346 1201
+ 6802 10521
= 30793 1
+ 11257 1201
+ 1051 10521
= 30796 25302
spec 25831 127 25832
refl 30795
law 30799
subst 30797 1201 884 30798 30800
+ 1 10521
= 30793 30802
refl 30792
law 30804
subst 30803 1346 11257 25833 30805
subst 30794 30795 30757 30801 30806
* 599 8
+ 6802 1581
= 30808 30809
spec 17816 1 17817
spec 30810 127 30811
subst 30791 30792 30757 30807 30812
refl 30788
law 30814
subst 30790 30782 30757 30813 30815
+ 1 30785
= 30786 30817
= 30784 1
+ 59 6817
+ 69 2088
= 30821 12154
refl 30820
law 30823
subst 30822 59 64 8683 30824
spec 25437 1 25438
spec 72 127 30826
subst 30819 30820 30756 30825 30827
refl 30783
law 30829
subst 30818 30781 30756 30828 30830
subst 30787 30788 30758 30816 30831
* 30753 1
+ 70 1581
= 30833 30834
* 150 1
+ 341 59
= 30836 30837
all 30838
spec 80 5 3244
spec 30839 282 30840
spec 30835 10953 30841
subst 30755 30783 30758 30832 30842
subst 30755 30758 30746 30780 30843
* 30751 128
* 30753 17431
= 30846 30833
refl 30845
law 30848
subst 30847 128 10953 30177 30849
* 1 17431
= 30748 30851
spec 10119 5 10120
refl 30747
law 30854
subst 30852 562 30751 30853 30855
subst 30750 30845 30752 30850 30856
subst 30750 30752 30746 30844 30857
subst 30749 30747 30746 30858 30855
+ 11257 6817
+ 64 30860
+ 884 30861
+ 1051 2088
+ 8678 30863
+ 14661 30864
= 30865 1
+ 884 30860
+ 64 30867
+ 14661 30863
+ 8678 30869
= 30870 25994
= 30869 1
+ 884 6817
+ 11257 30873
+ 14661 2088
+ 1051 30875
= 30876 25302
+ 14661 1
+ 1 14661
= 30878 30879
spec 15 884 3244
spec 30880 6817 30881
refl 30874
law 30883
subst 30877 30873 30744 30882 30884
+ 14661 25302
+ 1051 30878
= 30886 30887
+ 14758 8
+ 14758 1
+ 5 30890
= 30889 30891
all 30892
spec 34 884 3244
spec 30893 11257 30894
spec 30888 6817 30895
subst 30872 30874 30745 30885 30896
refl 30868
law 30898
subst 30871 30867 30745 30897 30899
+ 14661 25994
+ 8678 30878
= 30901 30902
spec 30893 64 30894
spec 30903 30860 30904
subst 30866 30868 30746 30900 30905
* 562 1
+ 6817 30907
+ 884 30908
+ 14661 30734
= 30910 30878
= 30734 1
+ 64 11257
+ 6817 30913
+ 8678 1051
+ 2088 30915
= 30916 1
+ 6817 11257
+ 64 30918
+ 2088 1051
+ 8678 30920
= 30921 25994
spec 12155 11257 12156
refl 30919
law 30924
subst 30922 30918 30860 30923 30925
spec 30200 11257 30201
subst 30917 30919 30861 30926 30927
= 30734 12153
= 30733 1
* 30751 1
* 30753 5
= 30932 1
+ 59 1346
+ 69 6802
= 30935 1
+ 64 1346
+ 8678 6802
= 30938 25994
refl 30937
law 30940
subst 30939 1346 11257 25833 30941
= 30935 17785
refl 30934
law 30944
subst 30943 59 64 8683 30945
subst 30936 30937 30913 30942 30946
spec 30835 1 30841
subst 30933 30934 30913 30947 30948
= 30733 64
refl 30907
law 30951
subst 30950 562 30751 30853 30952
subst 30930 30931 30913 30949 30953
refl 30908
law 30955
subst 30929 30907 30913 30954 30956
subst 30912 30914 30861 30928 30957
refl 30909
law 30959
subst 30911 30908 30861 30958 30960
+ 1 30734
= 30735 30962
+ 1201 30908
refl 30964
law 30965
subst 30963 1201 884 30798 30966
subst 30743 30909 30862 30961 30967
subst 30743 30862 30746 30906 30968
subst 30743 30746 30747 30859 30969
subst 30737 128 17 30742 30970
subst 30727 562 142 30732 30971
mp 30723 30724 30972
intro 30973
mp 30720 3244 30974
intro 30975
gen 30976
mp 131 3244 30977
intro 30978
dne 30979
mp 30716 3244 30980
intro 30981
gen 30982
mp 146 3244 30983
intro 30984
dne 30985
intro 30986
intro 30987
gen 30988
gen 30989
gen 30990
gen 30991
mp 173 30712 30992
intro 30993
= 5246 148
imp 30995 89
all 30996
imp 30997 89
= 5288 5245
imp 30999 89
all 31000
imp 31001 89
+ 5245 8
= 31003 148
spec 31000 8 3244
+ 1204 18
= 31006 10953
+ 13136 1
= 31006 31008
= 31006 1
+ 5 5278
+ 1 31011
+ 562 128
+ 13136 17431
= 1 31014
= 31014 1
+ 30751 10953
+ 30753 30100
= 31018 1
+ 1 5278
+ 5 31020
spec 32 5278 25622
+ 282 10953
+ 5 31023
+ 599 30100
+ 17 31025
= 31026 25
= 31025 1
+ 1 5245
+ 5 1204
= 31030 8
spec 10119 127 10120
refl 31029
law 31033
subst 31031 5245 5278 31032 31034
+ 606 8
+ 5 2187
= 31036 31037
all 31038
spec 34 282 3244
spec 31039 1 31040
spec 17051 127 31041
subst 31028 31029 31020 31035 31042
refl 31024
law 31044
subst 31027 31023 31020 31043 31045
+ 30753 1
+ 17 1530
= 31047 31048
spec 25331 282 25332
spec 31049 10953 31050
subst 31019 31024 31021 31046 31051
subst 31019 31021 31012 31022 31052
+ 30751 128
+ 30753 17431
= 31055 31047
refl 31054
law 31057
subst 31056 128 10953 30177 31058
+ 1 17431
= 31014 31060
refl 31013
law 31062
subst 31061 562 30751 30853 31063
subst 31016 31054 31017 31059 31064
subst 31016 31017 31012 31053 31065
subst 31015 31013 31012 31066 31063
+ 5278 13
+ 5289 17494
= 31069 1
+ 1 30751
+ 127 31071
+ 5 30753
+ 142 31073
= 31074 1
+ 127 30751
+ 1 31076
+ 142 30753
+ 5 31078
= 31079 8
+ 142 25
= 31081 30665
spec 25762 5 25763
spec 31082 282 31083
refl 31077
law 31085
subst 31080 31076 31011 31084 31086
spec 20528 30751 25770
subst 31075 31077 31012 31087 31088
+ 282 13
+ 127 31090
+ 599 17494
+ 142 31092
= 31093 143
= 31092 1
+ 1 562
+ 5 13136
= 31097 8
refl 31096
law 31099
subst 31098 562 30751 30853 31100
spec 17051 5 31041
subst 31095 31096 31071 31101 31102
refl 31091
law 31104
subst 31094 31090 31071 31103 31105
+ 142 1530
= 5294 31107
= 17566 25759
all 31109
spec 23 127 3244
spec 31110 282 31111
spec 31108 13 31112
subst 31070 31091 31072 31106 31113
subst 31070 31072 31012 31089 31114
+ 5278 8
+ 5289 18
= 31117 5294
refl 31116
law 31119
subst 31118 8 13 17520 31120
+ 1 18
= 31006 31122
refl 31003
law 31124
subst 31123 5245 5278 31032 31125
subst 31010 31116 31068 31121 31126
subst 31010 31068 31012 31115 31127
subst 31010 31012 31013 31067 31128
subst 31009 128 17 30742 31129
subst 31007 562 142 30732 31130
mp 31004 31005 31131
intro 31132
mp 31002 3244 31133
intro 31134
gen 31135
mp 131 3244 31136
intro 31137
dne 31138
mp 30998 3244 31139
intro 31140
gen 31141
mp 146 3244 31142
intro 31143
dne 31144
intro 31145
intro 31146
gen 31147
gen 31148
gen 31149
gen 31150
mp 160 30994 31151
intro 31152
= 20526 17
spec 7772 8 3244
+ 282 18
= 31156 1
= 31156 13
= 1 22954
subst 31159 17431 127 3244 23072
subst 2924 127 17431 31160 10938
+ 1 30100
+ 22954 5
= 1 31163
= 31163 1
+ 23247 5
= 31166 1
+ 5 6761
spec 32 142 25622
+ 17 562
= 31170 25
spec 5328 1 5329
refl 20527
law 31173
subst 31171 143 6761 31172 31174
+ 23247 1
+ 17 1407
= 31176 31177
spec 25331 142 25332
spec 31178 1 31179
subst 31167 20527 31168 31175 31180
subst 31167 31168 31162 31169 31181
= 31163 13
spec 5328 5 5329
refl 17555
law 31185
subst 31183 17431 30100 31184 31186
subst 31165 30686 31162 31182 31187
subst 31164 17555 31162 31188 31186
+ 142 13
+ 282 17494
= 31191 1
+ 5 22954
= 31193 8
refl 31060
law 31195
subst 31194 17431 30100 31184 31196
spec 17052 1 17053
spec 25761 5 31198
subst 31192 31060 31162 31197 31199
= 31156 1407
refl 20526
law 31202
subst 31201 8 13 17520 31203
subst 31157 31190 31162 31200 31204
subst 31157 31162 17555 31189 31205
subst 31158 17431 127 31161 31206
subst 31157 128 17 30742 31207
mp 31154 31155 31208
intro 31209
mp 7774 3244 31210
intro 31211
gen 31212
mp 131 3244 31213
intro 31214
dne 31215
mp 1392 3244 31216
intro 31217
gen 31218
mp 131 3244 31219
intro 31220
dne 31221
intro 31222
intro 31223
gen 31224
gen 31225
gen 31226
mp 141 31153 31227
intro 31228
= 9214 1
spec 121 0 3244
= 10960 1
subst 31232 5 1 3244 16626
mp 31230 31231 31233
intro 31234
intro 31235
gen 31236
gen 31237
mp 126 31229 31238
intro 31239
= 8330 208
spec 115 51 3244
= 1 6
subst 31243 208 319 9235 30483
subst 9212 319 208 31244 9209
mp 31241 31242 31245
intro 31246
gen 31247
mp 118 31240 31248
intro 31249
spec 110 1 3244
mp 3 31251 15638
intro 31252
gen 31253
mp 113 31250 31254
intro 31255
= 8218 1
spec 105 0 3244
mp 31257 31258 9218
intro 31259
gen 31260
mp 108 31256 31261
intro 31262
= 10949 0
spec 100 0 3244
mp 31264 31265 11173
intro 31266
gen 31267
mp 103 31263 31268
intro 31269
spec 95 1 3244
mp 56 31271 7240
intro 31272
gen 31273
mp 98 31270 31274
intro 31275
spec 90 51 3244
mp 53 31277 9533
intro 31278
gen 31279
mp 93 31276 31280
intro 31281
* 69 208
* 17 236
= 31283 31284
imp 84 31285
all 31286
* 59 0
* 5 10949
= 31288 31289
ind 84
* 69 0
= 31292 1
= 5088 70
= 1 2551
refl 10949
law 31296
subst 31295 10949 0 11173 31297
refl 2551
law 31299
subst 31294 0 10949 31298 31300
= 1 5088
mul0 5
law 31303
subst 31302 2551 0 31304 31300
subst 3528 2551 31289 31301 31305
mul0 59
law 31307
subst 31293 0 31289 31306 31308
mp 31290 31291 31309
* 436 6
= 31311 1
+ 82 69
* 436 5
+ 31314 436
= 31315 1
+ 83 69
+ 28378 436
= 31318 1
+ 59 5
* 17 31320
+ 69 17
* 127 31322
= 31323 341
= 1 30074
mulS 5 1
law 31326
refl 236
law 31328
subst 31325 236 31320 31327 31329
refl 31321
law 31331
subst 31324 31320 236 31330 31332
= 1 31323
* 127 1740
+ 28378 341
= 31335 31336
spec 26168 59 26169
spec 31337 5 31338
subst 31334 31321 31317 31339 31332
subst 31319 31321 31284 31333 31340
= 31315 27547
refl 31313
law 31343
subst 31342 82 83 3244 31344
subst 31316 31317 31284 31341 31345
mulS 69 1
law 31347
subst 31312 31313 31284 31346 31348
intro 31349
gen 31350
mp 31287 31310 31351
gen 31352
gen 31353
mp 87 31282 31354
intro 31355
* 2286 5
= 31357 1
* 1 18
* 5 2286
= 31360 1
+ 1442 64
+ 6817 8678
= 31363 1
+ 70 64
+ 163 8678
= 31366 15398
spec 66 1 3244
spec 65 5 31368
refl 31365
law 31370
subst 31367 64 59 31369 31371
= 31363 30153
spec 65 17 31368
refl 31362
law 31375
subst 31373 1442 70 31374 31376
subst 31364 31365 77 31372 31377
* 5 128
+ 6817 59
= 31379 31380
spec 73 17 9540
spec 31381 5 31382
subst 31361 31362 77 31378 31383
* 2286 1
* 1 2286
= 31385 31386
spec 66 18 3244
spec 31387 1 31388
subst 31358 31359 77 31384 31389
gen 31390
gen 31391
gen 31392
mp 81 31356 31393
intro 31394
* 17 30278
+ 69 235
= 31396 31397
imp 72 31398
all 31399
* 5 8218
+ 59 2551
= 31401 31402
ind 72
* 17 9214
= 31405 1
= 69 1
+ 59 0
+ 69 0
= 31409 1740
refl 31408
law 31411
subst 31410 0 2551 31305 31412
= 1 31409
add0 59
law 31415
subst 31414 31408 59 31416 31412
subst 31407 31408 31402 31413 31417
= 31405 70
refl 31401
law 31420
subst 31419 8218 1 9218 31421
subst 31406 59 31402 31418 31422
mp 31403 31404 31423
* 127 30293
= 31425 1
* 17 9
* 127 30291
= 31428 1
+ 68 17
* 127 18
+ 31431 127
= 31432 1
+ 71 17
+ 436 163
+ 31435 127
= 31436 1
+ 70 17
+ 69 31438
+ 163 127
+ 436 31440
= 31441 1934
mulS 17 1
law 31443
subst 29995 235 31438 31444 29997
refl 31439
law 31446
subst 31442 31438 235 31445 31447
+ 31435 1
+ 436 15398
= 31449 31450
+ 15690 1
+ 1965 8
= 31452 31453
all 31454
spec 23 69 3244
spec 31455 70 31456
spec 31451 17 31457
subst 31437 31439 31397 31448 31458
= 31432 10953
refl 31430
law 31461
subst 31460 68 71 3244 31462
subst 31433 31434 31397 31459 31463
mulS 17 8
law 31465
subst 31429 31430 31397 31464 31466
= 31425 341
refl 31396
law 31469
subst 31468 30278 9 30296 31470
subst 31426 31427 31397 31467 31471
intro 31472
gen 31473
mp 31400 31424 31474
gen 31475
gen 31476
mp 75 31395 31477
intro 31478
= 236 29137
imp 65 31480
all 31481
= 10949 48
ind 65
= 2551 1
subst 18346 48 0 18345 18348
subst 31485 0 48 31486 11173
mp 31483 31484 31487
= 30074 1
= 31322 1
+ 64 5
* 6 17
= 1 31492
spec 62 1 3244
spec 61 5 31494
refl 29137
law 31496
subst 31493 29137 31491 31495 31497
= 31322 42
refl 31320
law 31500
subst 31499 59 64 3244 31501
subst 31490 31491 29137 31498 31502
subst 31489 31320 29137 31503 31327
intro 31504
gen 31505
mp 31482 31488 31506
gen 31507
mp 67 31479 31508
intro 31509
* 6 208
+ 236 208
= 31511 31512
imp 61 31513
all 31514
+ 10949 0
= 29255 31516
ind 61
= 29259 1
+ 2551 0
= 1 31520
add0 10949
law 31522
refl 31516
law 31524
subst 31521 31516 10949 31523 31525
subst 3528 10949 31516 31526 31298
subst 31519 0 31516 31527 29263
mp 31517 31518 31528
* 183 6
= 31530 1
+ 15964 183
= 31532 1
+ 60 6
+ 69 5
+ 31535 183
= 31536 1
+ 60 5
s 31538
+ 31535 17
s 31540
= 31541 1
+ 31320 1
s 31543
+ 31322 5
s 31545
= 31546 1
+ 31320 208
+ 31322 6
= 31549 30507
refl 31548
law 31551
subst 31550 31320 236 31330 31552
= 1 31549
addS 31320 1
law 31555
subst 31554 31548 31544 31556 31552
subst 31547 31548 31512 31553 31557
= 31541 208
+ 31535 1
+ 1740 5
= 31560 31561
+ 532 1
+ 1934 5
= 31563 31564
all 31565
spec 29 59 3244
spec 31566 1 31567
spec 31562 5 31568
refl 31539
law 31570
subst 31559 31538 31543 31569 31571
subst 31542 31544 31512 31558 31572
addS 60 5
law 31574
subst 31537 31539 31512 31573 31575
= 31532 30511
subst 31577 58 60 3244 29379
subst 31533 31534 31512 31576 31578
mulS 6 1
law 31580
subst 31531 29377 31512 31579 31581
intro 31582
gen 31583
mp 31515 31529 31584
gen 31585
mp 63 31510 31586
intro 31587
* 51 208
= 31589 208
imp 56 31590
all 31591
* 51 0
= 31593 0
ind 56
mul0 51
law 31596
mp 31594 31595 31597
* 51 6
= 31599 1
+ 55 51
+ 248 51
= 31602 1
+ 55 0
s 31604
+ 248 0
s 31606
= 31607 1
subst 9228 55 1 3244 9230
= 31607 208
add0 55
law 31611
refl 31605
law 31613
subst 31610 31604 55 31612 31614
subst 31608 9198 208 31609 31615
addS 55 0
law 31617
subst 31603 31605 208 31616 31618
mulS 51 1
law 31620
subst 31600 31601 208 31619 31621
intro 31622
gen 31623
mp 31592 31598 31624
mp 57 31588 31625
intro 31626
= 9529 1
+ 10949 1
+ 2551 5
= 31630 1
= 31630 13
refl 31629
law 31633
subst 31632 10949 0 11173 31634
subst 31631 2 1 15638 31635
mulS 1 0
law 31637
subst 31628 31629 1 31636 31638
gen 31639
mp 54 31627 31640
intro 31641
* 0 208
= 31643 0
imp 49 31644
all 31645
= 2678 0
ind 49
mp 31647 31648 9686
* 0 6
= 31650 1
+ 48 0
+ 15640 0
= 31653 1
add0 48
law 31655
subst 31654 48 0 3244 31656
mulS 0 1
law 31658
subst 31651 31652 0 31657 31659
intro 31660
gen 31661
mp 31646 31649 31662
mp 50 31642 31663
intro 31664
= 128 25
imp 31666 7487
= 143 8
imp 31668 15709
all 31669
spec 40 17 3244
spec 31670 5 31671
spec 31667 1 31672
= 150 1
= 17060 1
spec 14 5 9208
subst 31675 13 8 31676 3244
subst 31674 42 8 31677 17094
mp 36 31673 31678
intro 31679
gen 31680
gen 31681
gen 31682
mp 47 31665 31683
intro 31684
+ 17 208
= 31686 30278
imp 31687 37
imp 38 31688
all 31689
= 9214 8218
imp 31691 119
ind 38
subst 31232 8218 1 9218 3244
subst 1980 9214 1 31694 30523
intro 31695
mp 31692 31693 31696
= 30559 9
inj 25 8
law 31699
+ 127 6
= 31701 1
subst 31702 30278 9 30296 3244
= 1 31701
addS 17 1
law 31705
refl 31686
law 31707
subst 31704 31686 30559 31706 31708
subst 30562 31686 9 31703 31709
mp 31698 31700 31710
mp 36 3244 31711
intro 31712
intro 31713
gen 31714
mp 31690 31697 31715
gen 31716
gen 31717
mp 41 31685 31718
intro 31719
+ 127 18
= 31721 1
+ 2286 5
= 31723 1
+ 17494 1
+ 5368 1
= 31726 26021
spec 25331 17 25332
spec 31727 1 31728
= 31723 13
spec 10954 5 10955
refl 19
law 31732
subst 31730 18 17494 31731 31733
subst 31724 31725 31 31729 31734
= 1 31723
+ 2286 1
= 31737 26020
spec 20542 5 20543
spec 31738 1 31739
subst 31736 19 20 31740 31733
subst 31722 19 31 31735 31741
gen 31742
gen 31743
gen 31744
mp 35 31720 31745
intro 31746
+ 17 13
+ 150 17
= 1 31749
spec 20542 1 20543
spec 25330 5 31751
refl 26
law 31753
subst 31750 26 31748 31752 31754
= 31721 128
refl 20
law 31757
subst 31756 8 13 17520 31758
subst 31722 31748 26 31755 31759
subst 31724 20 26 31760 31740
gen 31761
gen 31762
gen 31763
mp 30 31747 31764
intro 31765
+ 18 208
+ 17 30278
= 31767 31768
imp 21 31769
all 31770
+ 8 0
+ 5 8218
= 31772 31773
ind 21
+ 18 0
= 31776 1
= 18 25
= 1 9214
refl 8218
law 31780
subst 31779 8218 1 9218 31781
subst 31778 1 8218 31782 12429
add0 8
law 31784
subst 31777 8 31773 31783 31785
mp 31774 31775 31786
+ 2286 6
= 31788 1
s 19
s 31723
= 31791 1
s 20
s 31721
= 31794 1
+ 17 9
+ 127 30291
= 31797 128
refl 31796
law 31799
subst 31798 9 30278 30299 31800
= 1 31797
addS 17 8
law 31803
subst 31802 31796 31793 31804 31800
subst 31795 31796 31768 31801 31805
= 31791 208
refl 31790
law 31808
subst 31807 19 20 3244 31809
subst 31792 31793 31768 31806 31810
addS 18 1
law 31812
subst 31789 31790 31768 31811 31813
intro 31814
gen 31815
mp 31771 31787 31816
gen 31817
gen 31818
mp 24 31766 31819
intro 31820
= 30278 27726
imp 14 31822
all 31823
= 8218 2
ind 14
= 1 17556
refl 2
law 31828
subst 31827 2 1 15638 31829
subst 31230 1 2 31830 9218
mp 31825 31826 31831
s 13
= 1 27729
spec 11 1 3244
spec 10 5 31835
subst 31834 27726 31833 31836 27773
= 30291 208
refl 9
law 31839
subst 31838 8 13 3244 31840
subst 30292 31833 27726 31837 31841
subst 30519 9 27726 31842 30296
intro 31843
gen 31844
mp 31824 31832 31845
gen 31846
mp 16 31821 31847
intro 31848
+ 6 208
s 30278
= 31850 31851
imp 10 31852
all 31853
+ 208 0
= 31855 9213
ind 10
+ 6 0
= 31858 1
subst 30464 1 8218 31782 30483
add0 208
law 31861
subst 31859 208 9213 31860 31862
mp 31856 31857 31863
+ 183 6
= 31865 1
s 7
s 27732
= 31868 1
s 9
s 30291
= 31871 208
refl 31870
law 31873
subst 31872 9 30278 30299 31874
= 31868 208
refl 31867
law 31877
subst 31876 7 9 3244 31878
subst 31869 31870 31851 31875 31879
addS 6 1
law 31881
subst 31866 31867 31851 31880 31882
intro 31883
gen 31884
mp 31854 31864 31885
gen 31886
mp 12 31849 31887
intro 31888
+ 0 208
= 31890 208
imp 3 31891
all 31892
= 9681 0
ind 3
mp 31894 31895 9683
+ 0 6
= 31897 1
s 2
s 17556
= 31900 208
refl 31899
law 31902
subst 31901 2 1 3244 31903
addS 0 1
law 31905
subst 31898 31899 208 31904 31906
intro 31907
gen 31908
mp 31893 31896 31909
mp 4 31889 31910"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = 0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → False) → (n1 = 0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((((Nat.succ 0) = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = (Nat.succ 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((((Nat.succ 0) = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → False) → (n1 = 0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 * n2) = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n1 * n2)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 * n2) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (n3 = (n4 + n5))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n1 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n4) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → (((n4 = 0) → False) → (((∀ n7 : Nat, (((n1 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (n5 = (n3 * n2))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (n3 = n4)))))) → (n0 = n1)))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) → (((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (∀ n1 : Nat, (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0))))) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((((n2 = 0) → False) → ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((n0 = 0) → False) → False)) → False) → False)) → False)) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((n0 = 0) → False) → False)) → False) → False)) → False) → ((n2 = 0) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = 0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False)))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → False) → (n1 = 0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ ((((Nat.succ 0) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((Nat.succ 0) = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False)))))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → False) → (n1 = 0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 * n2) = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n1 * n2)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n1 * n2) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n3 = 0))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n4 = 0))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n5 = 0))) → (n3 = (n4 + n5))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n1 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n4))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) → (((n4 = 0) → False) → ((∃ n7 : Nat, ((n1 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) → False) → (n5 = 0))) → (n5 = (n3 * n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n4 = 0))) → (n3 = n4)))))) → (n0 = n1)))))) ∧ ((∀ n0 : Nat, (((∀ n1 : Nat, (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0)))) ∧ ((((n0 = 0) → False) → (n0 = (Nat.succ 0))) → (∀ n1 : Nat, (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (((((n2 = 0) → False) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) ∧ ((n0 = 0) → False)))) → ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) ∧ ((n0 = 0) → False))) ∧ (n2 = 0))) → False)))))))))))) :=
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
