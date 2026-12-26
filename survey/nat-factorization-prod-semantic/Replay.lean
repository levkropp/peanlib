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
v n11
= 24 108
imp 109 9
all 110
imp 111 9
v n9
* 23 113
s 114
= 31 115
imp 116 9
all 117
imp 118 9
v n10
* 3 115
+ 121 5
= 120 122
imp 123 9
all 124
imp 125 9
imp 126 9
imp 119 127
imp 128 9
= 3 0
imp 130 9
imp 129 131
imp 112 132
all 133
all 134
v n5
* 1 136
s 137
= 4 138
imp 139 9
all 140
imp 141 9
* 3 138
+ 143 1
= 25 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
+ 1 3
* 1 32
s 153
= 152 154
imp 155 9
all 156
imp 157 9
* 3 154
+ 159 0
= 39 160
imp 161 9
all 162
imp 163 9
imp 164 9
imp 158 165
imp 166 9
s 49
+ 168 3
v n16
= 169 170
imp 171 9
all 172
imp 173 9
s 25
+ 175 3
v n14
* 168 177
s 178
= 176 179
imp 180 9
all 181
imp 182 9
v n15
* 3 179
+ 185 25
= 184 186
imp 187 9
all 188
imp 189 9
imp 190 9
imp 183 191
imp 192 9
v n17
= 4 194
imp 195 9
all 196
imp 197 9
* 5 3
v n18
= 199 200
imp 201 9
all 202
imp 203 9
= 3 1
imp 205 9
= 3 194
imp 206 207
imp 204 208
all 209
imp 210 9
imp 198 211
imp 212 9
+ 200 3
= 214 1
imp 215 9
all 216
imp 217 9
= 136 0
imp 218 219
= 25 0
imp 221 219
v n23
* 5 223
s 224
+ 225 3
= 226 55
imp 227 9
all 228
imp 229 9
+ 60 224
= 39 231
imp 232 9
all 233
imp 234 9
imp 235 9
imp 230 236
imp 237 9
imp 48 238
imp 112 239
all 240
all 241
s 113
* 243 5
s 244
= 74 245
imp 246 9
all 247
imp 248 9
* 3 245
+ 250 32
= 13 251
imp 252 9
all 253
imp 254 9
imp 255 9
imp 249 256
imp 257 9
imp 258 9
imp 242 259
imp 260 9
imp 261 9
imp 22 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
all 268
imp 269 9
* 3 5
= 271 49
imp 272 9
imp 270 273
imp 274 9
imp 275 9
all 276
imp 277 9
= 4 200
imp 279 9
all 280
imp 281 9
imp 221 9
* 200 3
= 284 5
imp 285 9
all 286
imp 287 9
imp 288 9
imp 283 289
imp 282 290
imp 291 9
imp 278 292
imp 293 9
imp 294 9
imp 222 295
imp 296 9
imp 297 9
imp 220 298
imp 299 9
imp 300 9
all 301
imp 302 9
imp 213 303
imp 213 9
= 39 0
imp 305 306
imp 307 9
imp 304 308
imp 309 9
+ 75 3
v n12
* 168 312
s 313
= 311 314
imp 315 9
all 316
imp 317 9
v n13
* 3 314
+ 320 39
= 319 321
imp 322 9
all 323
imp 324 9
imp 325 9
imp 318 326
imp 327 9
s 168
* 329 312
s 330
= 74 331
imp 332 9
all 333
imp 334 9
* 3 331
+ 336 32
= 319 337
imp 338 9
all 339
imp 340 9
imp 341 9
imp 335 342
imp 343 9
* 168 120
s 345
= 24 346
imp 347 9
all 348
imp 349 9
* 3 346
+ 351 13
= 108 352
imp 353 9
all 354
imp 355 9
imp 356 9
imp 350 357
imp 358 9
* 329 120
s 360
= 31 361
imp 362 9
all 363
imp 364 9
* 3 361
+ 366 5
= 108 367
imp 368 9
all 369
imp 370 9
imp 371 9
imp 365 372
imp 373 9
* 32 136
= 13 375
+ 5 39
= 3 377
imp 378 9
imp 376 379
imp 380 9
imp 374 381
imp 359 382
imp 344 383
imp 328 384
imp 310 385
imp 193 386
imp 174 387
all 388
all 389
all 390
all 391
all 392
all 393
all 394
* 243 136
s 396
= 24 397
imp 398 9
all 399
imp 400 9
* 3 397
+ 402 13
= 25 403
imp 404 9
all 405
imp 406 9
imp 407 9
imp 401 408
imp 409 9
* 243 32
s 411
= 31 412
imp 413 9
all 414
imp 415 9
* 3 412
+ 417 5
= 39 418
imp 419 9
all 420
imp 421 9
imp 422 9
imp 416 423
imp 424 9
= 4 120
imp 426 9
all 427
imp 428 9
= 199 108
imp 430 9
all 431
imp 432 9
= 3 120
imp 206 434
imp 433 435
all 436
imp 437 9
imp 429 438
imp 439 9
+ 108 3
= 441 1
imp 442 9
all 443
imp 444 9
= 5 0
imp 445 446
= 13 0
imp 448 446
= 24 49
imp 450 9
all 451
imp 452 9
* 5 170
s 454
+ 455 3
= 456 55
imp 457 9
all 458
imp 459 9
+ 60 454
= 39 461
imp 462 9
all 463
imp 464 9
imp 465 9
imp 460 466
imp 467 9
imp 48 468
imp 453 469
all 470
all 471
s 136
* 473 5
s 474
= 74 475
imp 476 9
all 477
imp 478 9
* 3 475
+ 480 32
= 13 481
imp 482 9
all 483
imp 484 9
imp 485 9
imp 479 486
imp 487 9
imp 488 9
imp 472 489
imp 490 9
imp 491 9
imp 22 492
imp 493 9
imp 494 9
all 495
imp 496 9
imp 497 9
all 498
imp 499 9
= 271 32
imp 501 9
imp 500 502
imp 503 9
imp 504 9
all 505
imp 506 9
= 4 108
imp 508 9
all 509
imp 510 9
imp 448 9
* 108 3
= 513 5
imp 514 9
all 515
imp 516 9
imp 517 9
imp 512 518
imp 511 519
imp 520 9
imp 507 521
imp 522 9
imp 523 9
imp 449 524
imp 525 9
imp 526 9
imp 447 527
imp 528 9
imp 529 9
all 530
imp 531 9
imp 440 532
imp 440 9
imp 534 130
imp 535 9
imp 533 536
imp 537 9
imp 425 538
imp 410 539
imp 395 540
imp 167 541
imp 151 542
imp 135 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
* 23 49
s 555
= 31 556
imp 557 9
all 558
imp 559 9
v n8
* 3 556
+ 562 5
= 561 563
imp 564 9
all 565
imp 566 9
imp 567 9
imp 560 568
imp 569 9
imp 570 48
imp 29 571
all 572
all 573
imp 574 9
imp 90 575
imp 576 9
imp 577 9
all 578
imp 579 9
imp 580 9
all 581
imp 582 9
all 583
all 584
all 585
all 586
imp 587 9
imp 554 588
imp 589 9
imp 590 9
imp 107 591
imp 592 9"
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
= 649 127
imp 924 89
all 925
imp 926 89
s 161
+ 928 1
= 929 163
imp 930 89
all 931
imp 932 89
imp 123 933
imp 328 934
imp 927 935
all 936
all 937
all 938
all 939
= 143 51
imp 941 89
all 942
imp 943 89
= 5 0
imp 944 945
= 17 0
imp 947 945
= 184 606
imp 949 89
all 950
imp 951 89
* 5 810
s 953
+ 954 1
= 955 288
imp 956 89
all 957
imp 958 89
+ 293 953
= 142 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 281 967
imp 952 968
all 969
all 970
* 650 5
s 972
= 752 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 127
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 89
imp 971 987
imp 988 89
imp 989 89
imp 262 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
= 64 127
imp 999 89
imp 998 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
= 247 142
imp 1006 89
all 1007
imp 1008 89
imp 947 89
* 142 1
= 1011 5
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1009 1017
imp 1018 89
imp 1005 1019
imp 1020 89
imp 1021 89
imp 948 1022
imp 1023 89
imp 1024 89
imp 946 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
all 1033
all 1034
= 247 17
imp 1036 89
all 1037
imp 1038 89
= 1 51
imp 1040 89
= 1 17
imp 1041 1042
imp 503 1043
all 1044
imp 1045 89
imp 1039 1046
imp 1047 89
= 128 51
imp 1049 89
all 1050
imp 1051 89
imp 1052 945
= 127 0
imp 1054 945
* 5 777
s 1056
+ 1057 1
= 1058 288
imp 1059 89
all 1060
imp 1061 89
+ 293 1056
= 142 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1062 1068
imp 1069 89
imp 281 1070
imp 952 1071
all 1072
all 1073
imp 1074 987
imp 1075 89
imp 1076 89
imp 262 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
= 64 142
imp 1086 89
imp 1085 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 247 127
imp 1093 89
all 1094
imp 1095 89
imp 1054 89
= 341 5
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1097 1102
imp 1096 1103
imp 1104 89
imp 1092 1105
imp 1106 89
imp 1107 89
imp 1055 1108
imp 1109 89
imp 1110 89
imp 1053 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1048 1116
imp 1048 89
imp 1118 206
imp 1119 89
imp 1117 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
all 1125
all 1126
= 70 5
imp 1128 89
all 1129
imp 1130 89
imp 1131 1101
imp 345 1132
all 1133
all 1134
all 1135
* 5 599
s 1137
+ 1138 1
= 1139 288
imp 1140 89
all 1141
imp 1142 89
+ 293 1137
= 142 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1143 1149
imp 1150 89
imp 281 1151
imp 266 1152
all 1153
all 1154
= 752 249
imp 1156 89
all 1157
imp 1158 89
+ 254 127
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1159 1165
imp 1166 89
imp 1167 89
imp 1155 1168
imp 1169 89
imp 1170 89
imp 262 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 1040
all 1180
all 1181
= 752 889
imp 1183 89
all 1184
imp 1185 89
+ 894 127
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1186 1192
imp 1193 89
imp 1194 89
imp 883 1195
imp 1196 89
imp 1197 89
imp 262 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
* 1 127
= 5 1207
imp 1208 89
imp 1085 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1206 1214
all 1215
all 1216
all 1217
= 649 973
imp 1219 89
all 1220
imp 1221 89
+ 978 142
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
imp 1230 89
imp 1074 1231
imp 1232 89
imp 1233 89
imp 262 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1085 119
imp 1242 1243
all 1244
all 1245
all 1246
all 1247
imp 770 968
all 1249
all 1250
imp 1251 864
imp 1252 89
imp 1253 89
imp 262 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
+ 777 599
= 184 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 968
all 1268
all 1269
* 282 127
s 1271
+ 1272 1
+ 599 142
s 1274
* 1275 5
s 1276
= 1273 1277
imp 1278 89
all 1279
imp 1280 89
* 1 1277
+ 1282 1271
= 17 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1281 1288
imp 1289 89
imp 1290 89
imp 1270 1291
imp 1292 89
imp 1293 89
imp 262 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1262 1302
all 1303
all 1304
imp 875 1305
all 1306
all 1307
all 1308
= 184 777
imp 1310 89
all 1311
imp 1312 89
imp 1313 968
all 1314
all 1315
* 876 5
s 1317
= 649 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 142
= 17 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
imp 1331 89
imp 1316 1332
imp 1333 89
imp 1334 89
imp 262 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 998 1131
imp 1343 1344
imp 147 1345
all 1346
all 1347
all 1348
all 1349
all 1350
* 436 1
= 1352 163
imp 1353 89
all 1354
imp 1355 89
imp 1356 1131
imp 1010 1357
all 1358
all 1359
all 1360
= 247 282
imp 1362 89
all 1363
imp 1364 89
v n10
* 5 1366
s 1367
+ 1368 1
= 1369 288
imp 1370 89
all 1371
imp 1372 89
+ 293 1367
= 142 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1373 1379
imp 1380 89
imp 281 1381
imp 952 1382
all 1383
all 1384
imp 1385 987
imp 1386 89
imp 1387 89
imp 262 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 999
all 1397
* 282 1
= 1399 5
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
= 184 810
imp 1405 89
all 1406
imp 1407 89
imp 1408 1382
all 1409
all 1410
s 606
* 1412 5
s 1413
= 752 1414
imp 1415 89
all 1416
imp 1417 89
* 1 1414
+ 1419 127
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
imp 1427 89
imp 1411 1428
imp 1429 89
imp 1430 89
imp 262 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 584
all 1440
= 143 17
imp 1442 89
all 1443
imp 1444 89
imp 1441 1445
imp 1445 1441
imp 1447 89
imp 1446 1448
imp 1449 89
imp 1404 1450
imp 1398 1451
imp 1010 1452
imp 1365 1453
all 1454
all 1455
all 1456
all 1457
all 1458
+ 282 1
= 1460 51
imp 1461 89
all 1462
imp 1463 89
imp 1464 947
imp 1054 947
imp 1313 1382
all 1467
all 1468
= 752 1318
imp 1470 89
all 1471
imp 1472 89
+ 1323 127
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1473 1479
imp 1480 89
imp 1481 89
imp 1469 1482
imp 1483 89
imp 1484 89
imp 262 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
* 1 17
= 1494 142
imp 1495 89
imp 1493 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
= 1399 17
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1097 1506
imp 1365 1507
imp 1508 89
imp 1501 1509
imp 1510 89
imp 1511 89
imp 1466 1512
imp 1513 89
imp 1514 89
imp 1465 1515
imp 1516 89
imp 998 999
imp 1517 1518
all 1519
all 1520
all 1521
all 1522
all 1523
all 1518
imp 1027 1525
all 1526
all 1527
all 1528
all 1529
imp 1027 1018
all 1531
all 1532
all 1533
all 1534
imp 998 584
all 1536
imp 1027 1537
all 1538
all 1539
all 1540
all 1541
= 0 0
imp 1543 945
= 64 0
imp 1545 89
imp 1085 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1543 89
imp 1552 1102
imp 1096 1553
imp 1554 89
imp 1551 1555
imp 1556 89
imp 1557 89
imp 1544 1558
imp 1559 89
imp 1560 89
imp 1053 1561
imp 1562 89
imp 1563 945
all 1564
all 1565
all 1566
imp 1027 946
all 1568
all 1569
all 1570
all 1571
+ 599 1
= 1573 51
imp 1574 89
all 1575
imp 1576 89
imp 1577 1054
= 142 0
imp 1579 1054
v n11
* 5 1581
s 1582
+ 1583 1
= 1584 288
imp 1585 89
all 1586
imp 1587 89
+ 293 1582
= 142 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 281 1596
imp 1408 1597
all 1598
all 1599
imp 1600 1428
imp 1601 89
imp 1602 89
imp 262 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
= 1207 282
imp 1612 89
imp 1611 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 247 599
imp 1619 89
all 1620
imp 1621 89
imp 1579 89
* 599 1
= 1624 127
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1622 1630
imp 1631 89
imp 1618 1632
imp 1633 89
imp 1634 89
imp 1580 1635
imp 1636 89
imp 1637 89
imp 1578 1638
imp 1639 89
imp 1577 945
imp 1579 945
imp 952 1597
all 1643
all 1644
imp 1645 987
imp 1646 89
imp 1647 89
imp 262 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
= 64 282
imp 1657 89
imp 1656 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 1624 5
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1623 1668
imp 1622 1669
imp 1670 89
imp 1663 1671
imp 1672 89
imp 1673 89
imp 1642 1674
imp 1675 89
imp 1676 89
imp 1641 1677
imp 1678 89
= 127 5
imp 1679 1680
imp 1640 1681
all 1682
all 1683
all 1684
all 1685
all 1686
all 1687
imp 1131 89
imp 1030 206
all 1690
imp 1689 1691
all 1692
all 1693
imp 207 123
imp 1131 1695
all 1696
all 1697
= 48 5
imp 1699 89
all 1700
imp 1701 89
imp 1702 206
all 1703
imp 371 119
imp 1131 1705
all 1706
all 1707
= 59 51
imp 1709 89
all 1710
imp 1711 89
imp 1712 1040
all 1713
= 25 51
imp 1715 89
all 1716
imp 1717 89
imp 1718 1691
all 1719
all 1720
= 51 0
imp 1722 945
= 64 51
imp 1724 89
imp 1085 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1722 89
imp 1731 1102
imp 1096 1732
imp 1733 89
imp 1730 1734
imp 1735 89
imp 1736 89
imp 1723 1737
imp 1738 89
imp 1739 89
imp 1053 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 206
all 1746
all 1747
imp 1048 1745
imp 1749 1120
imp 1750 89
imp 1751 206
all 1752
all 1753
imp 1679 89
all 1755
imp 1756 89
imp 1757 1042
all 1758
imp 1027 1759
all 1760
all 1761
all 1762
all 1763
imp 231 89
all 1765
imp 1766 89
imp 1767 206
all 1768
imp 371 371
imp 102 1770
all 1771
imp 1772 89
imp 92 1773
imp 1774 89
imp 1775 89
imp 102 1776
imp 1777 89
all 1778
+ 69 1
= 1780 127
imp 1781 89
imp 510 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 332 1790
all 1791
all 1792
= 1 127
imp 947 1794
+ 341 5
= 1796 142
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 510 1801
imp 1802 89
imp 580 1803
imp 1804 89
imp 1795 1805
imp 1806 89
imp 1784 1807
all 1808
all 1809
all 1810
all 1811
imp 945 1042
+ 70 5
= 1814 127
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 466 1819
imp 1820 89
imp 328 1821
imp 1822 89
imp 1813 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
all 1828
all 1829
imp 503 371
imp 584 1831
all 1832
imp 1833 89
imp 371 1834
imp 1835 89
imp 1836 89
imp 503 1837
imp 1838 89
imp 584 371
imp 503 1840
all 1841
imp 1842 89
imp 503 1843
imp 1844 89
imp 1845 89
imp 371 1846
imp 1847 89
imp 1839 1848
all 1849
all 1850
all 1851
= 341 18
imp 1853 89
all 1854
imp 1855 89
imp 1856 1101
imp 345 1857
all 1858
all 1859
all 1860
imp 1856 345
imp 1101 1862
all 1863
all 1864
all 1865
+ 17 163
+ 0 341
= 1867 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 1131
all 1876
all 1877
* 282 5
+ 142 1879
+ 127 1399
= 1880 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
+ 127 1879
+ 17 1399
= 1889 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
= 1880 1890
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1897 1904
imp 1888 1905
all 1906
all 1907
all 1908
all 1909
* 142 5
+ 127 1911
+ 17 1011
= 1912 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
+ 17 1911
+ 127 1011
= 1921 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1920 1929
all 1930
all 1931
all 1932
= 1011 127
imp 1934 89
all 1935
imp 1936 89
imp 1920 1897
imp 1937 1938
all 1939
all 1940
all 1941
all 1942
imp 1131 1875
all 1944
all 1945
imp 455 371
imp 584 1947
all 1948
imp 1949 89
imp 584 1950
imp 1951 89
imp 1952 89
imp 503 1953
imp 1954 89
imp 503 1947
all 1956
imp 1957 89
imp 584 1958
imp 1959 89
imp 1960 89
imp 371 1961
imp 1962 89
imp 1955 1963
imp 1888 1964
all 1965
all 1966
all 1967
all 1968
= 7 142
imp 1970 89
all 1971
imp 1972 89
+ 436 1
= 1974 142
imp 1975 89
imp 1973 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 580 1981
imp 1982 89
imp 948 1983
imp 1984 89
imp 1784 1985
all 1986
all 1987
all 1988
all 1989
imp 945 206
imp 328 1787
imp 1992 89
imp 1991 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
all 1998
all 1999
= 752 282
imp 2001 89
all 2002
imp 2003 89
* 142 127
+ 2005 17
= 2006 282
imp 2007 89
imp 2004 2008
imp 2009 89
= 7 282
imp 2011 89
all 2012
imp 2013 89
+ 1911 1
= 2015 282
imp 2016 89
imp 2014 2017
imp 2018 89
= 17 1
imp 2020 89
imp 1680 2021
imp 2022 89
imp 2019 2023
imp 2010 2024
all 2025
all 2026
all 2027
all 2028
all 2029
all 2030
imp 1807 1784
imp 1985 2032
imp 580 2033
all 2034
all 2035
all 2036
all 2037
imp 1807 1781
imp 1985 2039
all 2040
all 2041
all 2042
all 2043
+ 142 341
= 1867 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1825 2052
all 2053
all 2054
all 2055
= 5 17
imp 1054 2057
= 184 142
imp 2059 89
all 2060
imp 2061 89
+ 1011 17
= 2063 127
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2062 2068
imp 2069 89
imp 447 2070
imp 2071 89
imp 2058 2072
imp 2073 89
imp 455 1840
all 2075
imp 2076 89
imp 503 2077
imp 2078 89
imp 2079 89
imp 584 2080
imp 2081 89
imp 1963 2082
imp 2074 2083
all 2084
all 2085
all 2086
all 2087
imp 1839 89
all 2089
imp 2090 89
imp 462 2091
all 2092
all 2093
all 2094
all 2091
all 2096
imp 1131 1356
all 2098
all 2099
all 2100
= 341 282
imp 2102 89
all 2103
imp 2104 89
= 341 142
imp 2106 89
all 2107
imp 2108 89
= 59 599
imp 2110 89
all 2111
imp 2112 89
imp 455 584
imp 2113 2114
all 2115
imp 2116 89
imp 2109 2117
imp 2118 89
imp 2119 89
imp 2105 2120
imp 2121 89
* 17 282
= 59 2123
imp 2124 89
all 2125
imp 2126 89
* 17 142
= 59 2128
imp 2129 89
all 2130
imp 2131 89
* 17 127
= 59 2133
imp 2134 89
all 2135
imp 2136 89
imp 2132 2137
imp 2127 2138
imp 2122 2139
all 2140
all 2141
all 2142
all 2143
all 2144
imp 119 1131
all 2146
all 2147
imp 371 1040
imp 503 2149
all 2150
= 55 17
imp 2152 89
all 2153
imp 2154 89
imp 371 1712
imp 503 2156
all 2157
imp 2158 89
imp 97 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2151 2164
all 2165
all 2166
imp 503 1040
imp 371 2168
all 2169
= 59 436
imp 2171 89
all 2172
imp 2173 89
imp 2174 503
imp 503 2174
imp 2176 89
imp 2175 2177
imp 2178 89
imp 2170 2179
all 2180
all 2181
all 2182
imp 584 1040
imp 371 2184
all 2185
imp 2174 371
imp 371 2174
imp 2188 89
imp 2187 2189
imp 2190 89
imp 2186 2191
all 2192
all 2193
all 2194
imp 1041 1794
imp 584 2196
all 2197
imp 2198 89
imp 1096 2199
imp 2200 89
imp 345 89
imp 349 89
imp 1102 2203
imp 2202 2204
imp 2201 2205
all 2206
all 2207
all 2208
= 247 606
imp 2210 89
all 2211
imp 2212 89
= 59 777
imp 2214 89
all 2215
imp 2216 89
= 1 606
imp 1041 2218
imp 2217 2219
all 2220
imp 2221 89
imp 2213 2222
imp 2223 89
= 282 0
imp 2225 89
+ 606 1
= 2227 51
imp 2228 89
all 2229
imp 2230 89
imp 2231 1054
imp 2225 1054
v n12
* 5 2234
s 2235
+ 2236 1
= 2237 288
imp 2238 89
all 2239
imp 2240 89
+ 293 2235
= 142 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2241 2247
imp 2248 89
imp 281 2249
imp 1408 2250
all 2251
all 2252
imp 2253 1428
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
= 1494 599
imp 2265 89
imp 2264 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
* 606 1
= 2272 17
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2226 2277
imp 2213 2278
imp 2279 89
imp 2271 2280
imp 2281 89
imp 2282 89
imp 2233 2283
imp 2284 89
imp 2285 89
imp 2232 2286
imp 2287 89
imp 2231 947
imp 1579 947
imp 1313 2250
all 2291
all 2292
imp 2293 1482
imp 2294 89
imp 2295 89
imp 262 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 1658
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
= 2272 5
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 1623 2314
imp 2213 2315
imp 2316 89
imp 2309 2317
imp 2318 89
imp 2319 89
imp 2290 2320
imp 2321 89
imp 2322 89
imp 2289 2323
imp 2324 89
+ 127 17
= 2326 0
imp 2231 2327
* 282 142
= 2329 0
imp 2330 2327
+ 810 777
= 184 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 2250
all 2337
all 2338
+ 606 599
s 2340
* 2341 5
s 2342
= 752 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 127
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 89
imp 2339 2357
imp 2358 89
imp 2359 89
imp 262 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
* 1 69
* 599 282
= 2369 2370
imp 2371 89
imp 2368 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2330 89
= 2272 69
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2378 2383
imp 2213 2384
imp 2385 89
imp 2377 2386
imp 2387 89
imp 2388 89
imp 2331 2389
imp 2390 89
imp 2391 89
imp 2328 2392
imp 2393 89
imp 2325 2394
imp 2288 2395
imp 1623 2396
imp 2226 2397
imp 2224 2398
all 2399
all 2400
all 2401
all 2402
all 2403
all 2404
all 2405
imp 945 89
imp 2330 1054
= 64 2370
imp 2409 89
imp 2264 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2378 2314
imp 2213 2416
imp 2417 89
imp 2415 2418
imp 2419 89
imp 2420 89
imp 2408 2421
imp 2422 89
imp 2423 89
imp 2232 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2225 947
= 64 599
imp 2431 89
imp 2304 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2226 2314
imp 2213 2438
imp 2439 89
imp 2437 2440
imp 2441 89
imp 2442 89
imp 2430 2443
imp 2444 89
imp 2445 89
imp 2289 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2231 945
imp 952 2250
all 2453
all 2454
imp 2455 987
imp 2456 89
imp 2457 89
imp 262 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 1658
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 2317
imp 2472 89
imp 2473 89
imp 1642 2474
imp 2475 89
imp 2476 89
imp 2452 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
= 17 8
imp 2482 2483
imp 2451 2484
imp 2429 2485
all 2486
all 2487
all 2488
imp 207 2489
imp 2407 2490
imp 2201 2491
all 2492
all 2493
all 2494
= 59 606
imp 2496 89
all 2497
imp 2498 89
= 1 599
imp 1041 2500
imp 2499 2501
all 2502
imp 2503 89
imp 1622 2504
imp 2505 89
imp 2506 2429
imp 2506 89
imp 2508 947
imp 2509 89
imp 2507 2510
imp 2511 89
imp 2506 2451
imp 2508 945
imp 2514 89
imp 2513 2515
imp 2516 89
imp 2506 2482
imp 2508 206
imp 2519 89
imp 2518 2520
imp 2521 89
imp 2522 2483
imp 2517 2523
imp 2512 2524
all 2525
all 2526
all 2527
imp 207 2528
imp 2407 2529
all 2530
all 2531
all 2532
imp 786 207
imp 1408 2534
all 2535
all 2536
* 51 127
s 2538
= 247 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 51
= 142 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
= 319 249
imp 2553 89
all 2554
imp 2555 89
+ 254 0
= 17 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2556 2562
imp 2563 89
+ 1412 1
v n14
= 2565 2566
imp 2567 89
all 2568
imp 2569 89
+ 876 1
* 1412 2234
s 2572
= 2571 2573
imp 2574 89
all 2575
imp 2576 89
v n13
* 1 2573
+ 2579 599
= 2578 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2577 2585
imp 2586 89
v n15
= 247 2588
imp 2589 89
all 2590
imp 2591 89
v n16
= 59 2593
imp 2594 89
all 2595
imp 2596 89
= 1 2588
imp 1041 2598
imp 2597 2599
all 2600
imp 2601 89
imp 2592 2602
imp 2603 89
+ 2593 1
= 2605 51
imp 2606 89
all 2607
imp 2608 89
imp 2609 2225
= 599 0
imp 2611 2225
= 184 1581
imp 2613 89
all 2614
imp 2615 89
v n21
* 5 2617
s 2618
+ 2619 1
= 2620 288
imp 2621 89
all 2622
imp 2623 89
+ 293 2618
= 142 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 281 2632
imp 2616 2633
all 2634
all 2635
s 810
* 2637 5
s 2638
= 752 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 127
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
imp 2636 2653
imp 2654 89
imp 2655 89
imp 262 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 64 606
imp 2665 89
imp 2664 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
= 247 2593
imp 2672 89
all 2673
imp 2674 89
imp 2611 89
* 2593 1
= 2677 5
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2676 2682
imp 2675 2683
imp 2684 89
imp 2671 2685
imp 2686 89
imp 2687 89
imp 2612 2688
imp 2689 89
imp 2690 89
imp 2610 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2604 2696
imp 2604 89
imp 2698 1579
imp 2699 89
imp 2697 2700
imp 2701 89
* 1412 1366
s 2703
= 649 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 142
= 1581 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
s 1412
* 2718 1366
s 2719
= 752 2720
imp 2721 89
all 2722
imp 2723 89
* 1 2720
+ 2725 127
= 1581 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2724 2731
imp 2732 89
* 1412 777
s 2734
= 184 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 17
= 810 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
* 2718 777
s 2749
= 7 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 5
= 810 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
= 17 884
+ 5 142
= 1 2765
imp 2766 89
imp 2764 2767
imp 2768 89
imp 2763 2769
imp 2748 2770
imp 2733 2771
imp 2717 2772
imp 2702 2773
imp 2587 2774
imp 2570 2775
all 2776
all 2777
all 2778
all 2779
all 2780
all 2781
all 2782
= 128 1366
imp 2784 89
all 2785
imp 2786 89
* 386 599
s 2788
= 184 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 17
= 606 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
= 247 1581
imp 2803 89
all 2804
imp 2805 89
= 59 2234
imp 2807 89
all 2808
imp 2809 89
= 1 1581
imp 1041 2811
imp 2810 2812
all 2813
imp 2814 89
imp 2806 2815
imp 2816 89
+ 2234 1
= 2818 51
imp 2819 89
all 2820
imp 2821 89
imp 2822 945
v n17
* 5 2824
s 2825
+ 2826 1
= 2827 288
imp 2828 89
all 2829
imp 2830 89
+ 293 2825
= 142 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
imp 281 2839
imp 952 2840
all 2841
all 2842
imp 2843 987
imp 2844 89
imp 2845 89
imp 262 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 1000
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
= 247 2234
imp 2860 89
all 2861
imp 2862 89
* 2234 1
= 2864 5
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 1010 2869
imp 2863 2870
imp 2871 89
imp 2859 2872
imp 2873 89
imp 2874 89
imp 948 2875
imp 2876 89
imp 2877 89
imp 2823 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2817 2883
imp 2817 89
imp 2885 206
imp 2886 89
imp 2884 2887
imp 2888 89
imp 2889 89
imp 2407 2890
imp 2891 89
imp 711 2892
imp 2802 2893
imp 2787 2894
all 2895
all 2896
all 2897
imp 2783 2898
imp 2564 2899
imp 2552 2900
imp 2537 2901
all 2902
all 2903
all 2904
all 2905
all 2906
all 2907
all 2908
all 2909
* 183 810
s 2911
= 7 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 5
= 1366 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
imp 2925 207
imp 2616 2926
all 2927
all 2928
* 51 282
s 2930
= 247 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 51
= 599 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
= 319 2539
imp 2945 89
all 2946
imp 2947 89
+ 2544 0
= 142 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2948 2954
imp 2955 89
= 2565 2593
imp 2957 89
all 2958
imp 2959 89
* 1412 2566
s 2961
= 2571 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 599
= 2588 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
= 247 2824
imp 2976 89
all 2977
imp 2978 89
v n18
= 59 2980
imp 2981 89
all 2982
imp 2983 89
= 1 2824
imp 1041 2985
imp 2984 2986
all 2987
imp 2988 89
imp 2979 2989
imp 2990 89
+ 2980 1
= 2992 51
imp 2993 89
all 2994
imp 2995 89
imp 2996 2225
v n23
* 5 2998
s 2999
+ 3000 1
= 3001 288
imp 3002 89
all 3003
imp 3004 89
+ 293 2999
= 142 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 281 3013
imp 2616 3014
all 3015
all 3016
imp 3017 2653
imp 3018 89
imp 3019 89
imp 262 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 2666
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
= 247 2980
imp 3034 89
all 3035
imp 3036 89
* 2980 1
= 3038 5
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 2676 3043
imp 3037 3044
imp 3045 89
imp 3033 3046
imp 3047 89
imp 3048 89
imp 2612 3049
imp 3050 89
imp 3051 89
imp 2997 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 2991 3057
imp 2991 89
imp 3059 1579
imp 3060 89
imp 3058 3061
imp 3062 89
= 649 2573
imp 3064 89
all 3065
imp 3066 89
+ 2579 142
= 2578 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
* 2718 2234
s 3076
= 752 3077
imp 3078 89
all 3079
imp 3080 89
* 1 3077
+ 3082 127
= 2578 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
= 184 2704
imp 3091 89
all 3092
imp 3093 89
+ 2709 17
= 1581 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
= 7 2720
imp 3103 89
all 3104
imp 3105 89
+ 2725 5
= 1581 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3106 3112
imp 3113 89
imp 3114 2769
imp 3102 3115
imp 3090 3116
imp 3075 3117
imp 3063 3118
imp 2975 3119
imp 2960 3120
all 3121
all 3122
all 3123
all 3124
all 3125
all 3126
all 3127
* 2637 282
s 3129
= 184 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 17
= 599 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
* 2637 127
s 3144
= 7 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 5
= 142 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
= 247 1366
imp 3159 89
all 3160
imp 3161 89
= 59 1581
imp 3163 89
all 3164
imp 3165 89
= 1 1366
imp 1041 3167
imp 3166 3168
all 3169
imp 3170 89
imp 3162 3171
imp 3172 89
+ 1581 1
= 3174 51
imp 3175 89
all 3176
imp 3177 89
imp 3178 945
* 5 2593
s 3180
+ 3181 1
= 3182 288
imp 3183 89
all 3184
imp 3185 89
+ 293 3180
= 142 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 281 3194
imp 952 3195
all 3196
all 3197
imp 3198 987
imp 3199 89
imp 3200 89
imp 262 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 1000
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
* 1581 1
= 3215 5
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 1010 3220
imp 2806 3221
imp 3222 89
imp 3214 3223
imp 3224 89
imp 3225 89
imp 948 3226
imp 3227 89
imp 3228 89
imp 3179 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3173 3234
imp 3173 89
imp 3236 206
imp 3237 89
imp 3235 3238
imp 3239 89
imp 3158 3240
imp 3143 3241
imp 3128 3242
imp 2956 3243
imp 2944 3244
imp 2929 3245
all 3246
all 3247
all 3248
all 3249
all 3250
all 3251
all 3252
all 3253
all 3254
all 3255
imp 803 89
imp 3256 3257
imp 3258 89
hyp
mp 923 3260 3260
mp 3256 3260 3260
mp 803 3262 3260
intro 3263
mp 3259 3261 3264
intro 3265
intro 3266
imp 3240 89
imp 2407 3268
+ 810 1
= 3270 810
imp 3271 89
all 3272
imp 3273 89
+ 1366 1
= 3275 1366
imp 3276 89
all 3277
imp 3278 89
s 1366
* 3280 599
s 3281
= 752 3282
imp 3283 89
all 3284
imp 3285 89
* 1 3282
+ 3287 127
= 606 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3286 3293
imp 3294 89
* 3280 142
s 3296
= 7 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 5
= 282 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 2854 1087
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 1097 2869
imp 2863 3316
imp 3317 89
imp 3315 3318
imp 3319 89
imp 3320 89
imp 1055 3321
imp 3322 89
imp 3323 89
imp 2823 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 2817 3329
imp 3330 2887
imp 3331 89
imp 3332 89
imp 1010 3333
imp 3334 89
imp 3310 3335
imp 3295 3336
imp 3279 3337
= 3174 1581
imp 3339 89
all 3340
imp 3341 89
s 1581
* 3343 606
s 3344
= 184 3345
imp 3346 89
all 3347
imp 3348 89
* 1 3345
+ 3350 17
= 777 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3349 3356
imp 3357 89
* 3343 282
s 3359
= 7 3360
imp 3361 89
all 3362
imp 3363 89
* 1 3360
+ 3365 5
= 599 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3364 3371
imp 3372 89
= 59 2578
imp 3374 89
all 3375
imp 3376 89
= 1 2234
imp 1041 3378
imp 3377 3379
all 3380
imp 3381 89
imp 2863 3382
imp 3383 89
+ 2578 1
= 3385 51
imp 3386 89
all 3387
imp 3388 89
imp 3389 945
* 5 2980
s 3391
+ 3392 1
= 3393 288
imp 3394 89
all 3395
imp 3396 89
+ 293 3391
= 142 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 281 3405
imp 952 3406
all 3407
all 3408
imp 3409 987
imp 3410 89
imp 3411 89
imp 262 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 1000
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
= 247 2578
imp 3426 89
all 3427
imp 3428 89
* 2578 1
= 3430 5
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 1010 3435
imp 3429 3436
imp 3437 89
imp 3425 3438
imp 3439 89
imp 3440 89
imp 948 3441
imp 3442 89
imp 3443 89
imp 3390 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3384 3449
imp 3384 89
imp 3451 206
imp 3452 89
imp 3450 3453
imp 3454 89
imp 3455 89
imp 2407 3456
imp 3457 89
imp 3373 3458
imp 3358 3459
imp 3342 3460
all 3461
= 128 2234
imp 3463 89
all 3464
imp 3465 89
* 386 777
s 3467
= 184 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 17
= 810 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
= 7 2789
imp 3482 89
all 3483
imp 3484 89
+ 2794 5
= 606 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3485 3491
imp 3492 89
= 59 2566
imp 3494 89
all 3495
imp 3496 89
= 1 2578
imp 1041 3498
imp 3497 3499
all 3500
imp 3501 89
imp 3429 3502
imp 3503 89
+ 2566 1
= 3505 51
imp 3506 89
all 3507
imp 3508 89
imp 3509 945
v n19
* 5 3511
s 3512
+ 3513 1
= 3514 288
imp 3515 89
all 3516
imp 3517 89
+ 293 3512
= 142 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 281 3526
imp 952 3527
all 3528
all 3529
imp 3530 987
imp 3531 89
imp 3532 89
imp 262 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 1000
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
= 247 2566
imp 3547 89
all 3548
imp 3549 89
* 2566 1
= 3551 5
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 1010 3556
imp 3550 3557
imp 3558 89
imp 3546 3559
imp 3560 89
imp 3561 89
imp 948 3562
imp 3563 89
imp 3564 89
imp 3510 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3504 3570
imp 3504 89
imp 3572 206
imp 3573 89
imp 3571 3574
imp 3575 89
imp 3576 89
imp 2407 3577
imp 3578 89
imp 3493 3579
imp 3481 3580
imp 3466 3581
all 3582
all 3583
= 184 2234
imp 3585 89
all 3586
imp 3587 89
* 183 1366
s 3589
= 7 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 5
= 1581 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
imp 3603 207
imp 3588 3604
all 3605
all 3606
* 51 599
s 3608
= 247 3609
imp 3610 89
all 3611
imp 3612 89
* 1 3609
+ 3614 51
= 606 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3613 3620
imp 3621 89
= 282 2557
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 2556 3627
imp 3628 89
= 2565 2824
imp 3630 89
all 3631
imp 3632 89
* 1412 2588
s 3634
= 2571 3635
imp 3636 89
all 3637
imp 3638 89
* 1 3635
+ 3640 599
= 2593 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3639 3646
imp 3647 89
= 59 3511
imp 3649 89
all 3650
imp 3651 89
= 1 2980
imp 1041 3653
imp 3652 3654
all 3655
imp 3656 89
imp 3037 3657
imp 3658 89
+ 3511 1
= 3660 51
imp 3661 89
all 3662
imp 3663 89
imp 3664 2225
v n24
* 5 3666
s 3667
+ 3668 1
= 3669 288
imp 3670 89
all 3671
imp 3672 89
+ 293 3667
= 142 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 281 3681
imp 2616 3682
all 3683
all 3684
imp 3685 2653
imp 3686 89
imp 3687 89
imp 262 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 2666
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
= 247 3511
imp 3702 89
all 3703
imp 3704 89
* 3511 1
= 3706 5
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 2676 3711
imp 3705 3712
imp 3713 89
imp 3701 3714
imp 3715 89
imp 3716 89
imp 2612 3717
imp 3718 89
imp 3719 89
imp 3665 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3659 3725
imp 3659 89
imp 3727 1579
imp 3728 89
imp 3726 3729
imp 3730 89
* 1412 2578
s 3732
= 649 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 142
= 2566 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
* 2718 2578
s 3747
= 752 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 127
= 2566 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
= 2234 2741
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 2739 3766
imp 3767 89
= 2234 2756
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 2754 3773
imp 3774 89
imp 3775 2769
imp 3768 3776
imp 3761 3777
imp 3746 3778
imp 3731 3779
imp 3648 3780
imp 3633 3781
all 3782
all 3783
all 3784
all 3785
all 3786
all 3787
all 3788
= 128 2578
imp 3790 89
all 3791
imp 3792 89
* 386 810
s 3794
= 184 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 17
= 1366 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
= 777 704
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 703 3813
imp 3814 89
= 59 2588
imp 3816 89
all 3817
imp 3818 89
= 1 2566
imp 1041 3820
imp 3819 3821
all 3822
imp 3823 89
imp 3550 3824
imp 3825 89
+ 2588 1
= 3827 51
imp 3828 89
all 3829
imp 3830 89
imp 3831 945
v n20
* 5 3833
s 3834
+ 3835 1
= 3836 288
imp 3837 89
all 3838
imp 3839 89
+ 293 3834
= 142 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3840 3846
imp 3847 89
imp 281 3848
imp 952 3849
all 3850
all 3851
imp 3852 987
imp 3853 89
imp 3854 89
imp 262 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 1000
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
* 2588 1
= 3869 5
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 1010 3874
imp 2592 3875
imp 3876 89
imp 3868 3877
imp 3878 89
imp 3879 89
imp 948 3880
imp 3881 89
imp 3882 89
imp 3832 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3826 3888
imp 3826 89
imp 3890 206
imp 3891 89
imp 3889 3892
imp 3893 89
imp 3894 89
imp 2407 3895
imp 3896 89
imp 3815 3897
imp 3808 3898
imp 3793 3899
all 3900
all 3901
all 3902
imp 3789 3903
imp 3629 3904
imp 3622 3905
imp 3607 3906
= 184 2578
imp 3908 89
all 3909
imp 3910 89
* 183 1581
s 3912
= 7 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 5
= 2234 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3926 207
imp 3911 3927
all 3928
all 3929
* 51 606
s 3931
= 247 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 51
= 777 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
= 2565 2980
imp 3946 89
all 3947
imp 3948 89
* 1412 2593
s 3950
= 2571 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 599
= 2824 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
= 59 3833
imp 3965 89
all 3966
imp 3967 89
= 1 3511
imp 1041 3969
imp 3968 3970
all 3971
imp 3972 89
imp 3705 3973
imp 3974 89
+ 3833 1
= 3976 51
imp 3977 89
all 3978
imp 3979 89
imp 3980 2225
v n25
* 5 3982
s 3983
+ 3984 1
= 3985 288
imp 3986 89
all 3987
imp 3988 89
+ 293 3983
= 142 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 281 3997
imp 2616 3998
all 3999
all 4000
imp 4001 2653
imp 4002 89
imp 4003 89
imp 262 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 2666
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
= 247 3833
imp 4018 89
all 4019
imp 4020 89
* 3833 1
= 4022 5
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 2676 4027
imp 4021 4028
imp 4029 89
imp 4017 4030
imp 4031 89
imp 4032 89
imp 2612 4033
imp 4034 89
imp 4035 89
imp 3981 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 3975 4041
imp 3975 89
imp 4043 1579
imp 4044 89
imp 4042 4045
imp 4046 89
= 649 2962
imp 4048 89
all 4049
imp 4050 89
+ 2967 142
= 2588 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
* 2718 2566
s 4060
= 752 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 127
= 2588 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
imp 4074 2771
imp 4059 4075
imp 4047 4076
imp 3964 4077
imp 3949 4078
all 4079
all 4080
all 4081
all 4082
all 4083
all 4084
all 4085
= 128 2566
imp 4087 89
all 4088
imp 4089 89
* 386 1366
s 4091
= 184 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 17
= 1581 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 2609 945
imp 952 2633
all 4107
all 4108
imp 4109 987
imp 4110 89
imp 4111 89
imp 262 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 1000
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 1010 2682
imp 2675 4126
imp 4127 89
imp 4125 4128
imp 4129 89
imp 4130 89
imp 948 4131
imp 4132 89
imp 4133 89
imp 4106 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 2604 4139
imp 2698 206
imp 4141 89
imp 4140 4142
imp 4143 89
imp 4144 89
imp 2407 4145
imp 4146 89
imp 711 4147
imp 4105 4148
imp 4090 4149
all 4150
all 4151
all 4152
imp 4086 4153
imp 2564 4154
imp 3945 4155
imp 3930 4156
all 4157
= 184 2566
imp 4159 89
all 4160
imp 4161 89
* 183 2234
s 4163
= 7 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 5
= 2578 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
imp 4177 207
imp 4162 4178
all 4179
all 4180
= 810 2545
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 2543 4186
imp 4187 89
= 2565 3511
imp 4189 89
all 4190
imp 4191 89
* 1412 2824
s 4193
= 2571 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 599
= 2980 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
= 59 2617
imp 4208 89
all 4209
imp 4210 89
= 1 3833
imp 1041 4212
imp 4211 4213
all 4214
imp 4215 89
imp 4021 4216
imp 4217 89
+ 2617 1
= 4219 51
imp 4220 89
all 4221
imp 4222 89
imp 4223 2225
v n26
* 5 4225
s 4226
+ 4227 1
= 4228 288
imp 4229 89
all 4230
imp 4231 89
+ 293 4226
= 142 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 281 4240
imp 2616 4241
all 4242
all 4243
imp 4244 2653
imp 4245 89
imp 4246 89
imp 262 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 2666
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 247 2617
imp 4261 89
all 4262
imp 4263 89
* 2617 1
= 4265 5
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 2676 4270
imp 4264 4271
imp 4272 89
imp 4260 4273
imp 4274 89
imp 4275 89
imp 2612 4276
imp 4277 89
imp 4278 89
imp 4224 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4218 4284
imp 4218 89
imp 4286 1579
imp 4287 89
imp 4285 4288
imp 4289 89
= 2593 2710
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 2708 4295
imp 4296 89
= 2593 2726
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 2724 4302
imp 4303 89
imp 4304 2771
imp 4297 4305
imp 4290 4306
imp 4207 4307
imp 4192 4308
all 4309
all 4310
all 4311
all 4312
all 4313
all 4314
all 4315
= 128 2588
imp 4317 89
all 4318
imp 4319 89
= 2234 2795
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 2793 4325
imp 4326 89
= 59 2824
imp 4328 89
all 4329
imp 4330 89
= 1 2593
imp 1041 4332
imp 4331 4333
all 4334
imp 4335 89
imp 2675 4336
imp 4337 89
+ 2824 1
= 4339 51
imp 4340 89
all 4341
imp 4342 89
imp 4343 945
v n22
* 5 4345
s 4346
+ 4347 1
= 4348 288
imp 4349 89
all 4350
imp 4351 89
+ 293 4346
= 142 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4352 4358
imp 4359 89
imp 281 4360
imp 952 4361
all 4362
all 4363
imp 4364 987
imp 4365 89
imp 4366 89
imp 262 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 1000
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
* 2824 1
= 4381 5
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 1010 4386
imp 2979 4387
imp 4388 89
imp 4380 4389
imp 4390 89
imp 4391 89
imp 948 4392
imp 4393 89
imp 4394 89
imp 4344 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4338 4400
imp 4338 89
imp 4402 206
imp 4403 89
imp 4401 4404
imp 4405 89
imp 4406 89
imp 2407 4407
imp 4408 89
imp 711 4409
imp 4327 4410
imp 4320 4411
all 4412
all 4413
all 4414
imp 4316 4415
imp 2564 4416
imp 4188 4417
imp 4181 4418
all 4419
all 4420
= 184 2588
imp 4422 89
all 4423
imp 4424 89
* 183 2578
s 4426
= 7 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 5
= 2566 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 207
imp 4425 4441
all 4442
all 4443
= 2565 3833
imp 4445 89
all 4446
imp 4447 89
* 1412 2980
s 4449
= 2571 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 599
= 3511 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
= 59 4345
imp 4464 89
all 4465
imp 4466 89
= 1 2617
imp 1041 4468
imp 4467 4469
all 4470
imp 4471 89
imp 4264 4472
imp 4473 89
+ 4345 1
= 4475 51
imp 4476 89
all 4477
imp 4478 89
imp 4479 2225
v n27
* 5 4481
s 4482
+ 4483 1
= 4484 288
imp 4485 89
all 4486
imp 4487 89
+ 293 4482
= 142 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
imp 281 4496
imp 2616 4497
all 4498
all 4499
imp 4500 2653
imp 4501 89
imp 4502 89
imp 262 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 2666
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
= 247 4345
imp 4517 89
all 4518
imp 4519 89
* 4345 1
= 4521 5
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 2676 4526
imp 4520 4527
imp 4528 89
imp 4516 4529
imp 4530 89
imp 4531 89
imp 2612 4532
imp 4533 89
imp 4534 89
imp 4480 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4474 4540
imp 4474 89
imp 4542 1579
imp 4543 89
imp 4541 4544
imp 4545 89
imp 4546 2773
imp 4463 4547
imp 4448 4548
all 4549
all 4550
all 4551
all 4552
all 4553
all 4554
all 4555
= 128 2593
imp 4557 89
all 4558
imp 4559 89
imp 2996 945
imp 952 3014
all 4562
all 4563
imp 4564 987
imp 4565 89
imp 4566 89
imp 262 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 1000
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 1010 3043
imp 3037 4581
imp 4582 89
imp 4580 4583
imp 4584 89
imp 4585 89
imp 948 4586
imp 4587 89
imp 4588 89
imp 4561 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 2991 4594
imp 3059 206
imp 4596 89
imp 4595 4597
imp 4598 89
imp 4599 89
imp 2407 4600
imp 4601 89
imp 711 4602
imp 2802 4603
imp 4560 4604
all 4605
all 4606
all 4607
imp 4556 4608
imp 2564 4609
imp 2552 4610
imp 4444 4611
all 4612
all 4613
all 4614
= 184 2593
imp 4616 89
all 4617
imp 4618 89
= 2588 779
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 776 4624
imp 4625 89
imp 4626 207
imp 4619 4627
all 4628
all 4629
= 2565 2617
imp 4631 89
all 4632
imp 4633 89
= 3833 2580
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 2577 4639
imp 4640 89
= 59 2998
imp 4642 89
all 4643
imp 4644 89
= 1 4345
imp 1041 4646
imp 4645 4647
all 4648
imp 4649 89
imp 4520 4650
imp 4651 89
+ 2998 1
= 4653 51
imp 4654 89
all 4655
imp 4656 89
imp 4657 2225
v n28
* 5 4659
s 4660
+ 4661 1
= 4662 288
imp 4663 89
all 4664
imp 4665 89
+ 293 4660
= 142 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
imp 281 4674
imp 2616 4675
all 4676
all 4677
imp 4678 2653
imp 4679 89
imp 4680 89
imp 262 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 2666
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
= 247 2998
imp 4695 89
all 4696
imp 4697 89
* 2998 1
= 4699 5
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 2676 4704
imp 4698 4705
imp 4706 89
imp 4694 4707
imp 4708 89
imp 4709 89
imp 2612 4710
imp 4711 89
imp 4712 89
imp 4658 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4652 4718
imp 4652 89
imp 4720 1579
imp 4721 89
imp 4719 4722
imp 4723 89
imp 4724 2773
imp 4641 4725
imp 4634 4726
all 4727
all 4728
all 4729
all 4730
all 4731
all 4732
all 4733
= 128 2824
imp 4735 89
all 4736
imp 4737 89
imp 3664 945
imp 952 3682
all 4740
all 4741
imp 4742 987
imp 4743 89
imp 4744 89
imp 262 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 1000
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 1010 3711
imp 3705 4759
imp 4760 89
imp 4758 4761
imp 4762 89
imp 4763 89
imp 948 4764
imp 4765 89
imp 4766 89
imp 4739 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 3659 4772
imp 3727 206
imp 4774 89
imp 4773 4775
imp 4776 89
imp 4777 89
imp 2407 4778
imp 4779 89
imp 711 4780
imp 2802 4781
imp 4738 4782
all 4783
all 4784
all 4785
imp 4734 4786
imp 2564 4787
imp 2552 4788
imp 4630 4789
all 4790
all 4791
all 4792
all 4793
= 184 2824
imp 4795 89
all 4796
imp 4797 89
imp 4798 2534
all 4799
all 4800
= 2565 4345
imp 4802 89
all 4803
imp 4804 89
= 59 3666
imp 4806 89
all 4807
imp 4808 89
= 1 2998
imp 1041 4810
imp 4809 4811
all 4812
imp 4813 89
imp 4698 4814
imp 4815 89
+ 3666 1
= 4817 51
imp 4818 89
all 4819
imp 4820 89
imp 4821 2225
v n29
* 5 4823
s 4824
+ 4825 1
= 4826 288
imp 4827 89
all 4828
imp 4829 89
+ 293 4824
= 142 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4830 4836
imp 4837 89
imp 281 4838
imp 2616 4839
all 4840
all 4841
imp 4842 2653
imp 4843 89
imp 4844 89
imp 262 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 2666
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
= 247 3666
imp 4859 89
all 4860
imp 4861 89
* 3666 1
= 4863 5
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 2676 4868
imp 4862 4869
imp 4870 89
imp 4858 4871
imp 4872 89
imp 4873 89
imp 2612 4874
imp 4875 89
imp 4876 89
imp 4822 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4816 4882
imp 4816 89
imp 4884 1579
imp 4885 89
imp 4883 4886
imp 4887 89
imp 4888 2773
imp 2587 4889
imp 4805 4890
all 4891
all 4892
all 4893
all 4894
all 4895
all 4896
all 4897
= 128 2980
imp 4899 89
all 4900
imp 4901 89
imp 3980 945
imp 952 3998
all 4904
all 4905
imp 4906 987
imp 4907 89
imp 4908 89
imp 262 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 1000
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 1010 4027
imp 4021 4923
imp 4924 89
imp 4922 4925
imp 4926 89
imp 4927 89
imp 948 4928
imp 4929 89
imp 4930 89
imp 4903 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 3975 4936
imp 4043 206
imp 4938 89
imp 4937 4939
imp 4940 89
imp 4941 89
imp 2407 4942
imp 4943 89
imp 711 4944
imp 2802 4945
imp 4902 4946
all 4947
all 4948
all 4949
imp 4898 4950
imp 2564 4951
imp 2552 4952
imp 4801 4953
all 4954
all 4955
all 4956
all 4957
all 4958
= 59 3982
imp 4960 89
all 4961
imp 4962 89
= 1 3666
imp 1041 4964
imp 4963 4965
all 4966
imp 4967 89
imp 4862 4968
imp 4969 89
+ 3982 1
= 4971 51
imp 4972 89
all 4973
imp 4974 89
imp 4975 2225
v n30
* 5 4977
s 4978
+ 4979 1
= 4980 288
imp 4981 89
all 4982
imp 4983 89
+ 293 4978
= 142 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 281 4992
imp 2616 4993
all 4994
all 4995
imp 4996 2653
imp 4997 89
imp 4998 89
imp 262 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 2666
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
= 247 3982
imp 5013 89
all 5014
imp 5015 89
* 3982 1
= 5017 5
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 2676 5022
imp 5016 5023
imp 5024 89
imp 5012 5025
imp 5026 89
imp 5027 89
imp 2612 5028
imp 5029 89
imp 5030 89
imp 4976 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 4970 5036
imp 4970 89
imp 5038 1579
imp 5039 89
imp 5037 5040
imp 5041 89
imp 5042 2773
imp 2587 5043
imp 2570 5044
all 5045
all 5046
all 5047
all 5048
all 5049
all 5050
all 5051
imp 4223 945
imp 952 4241
all 5054
all 5055
imp 5056 987
imp 5057 89
imp 5058 89
imp 262 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 1000
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 1010 4270
imp 4264 5073
imp 5074 89
imp 5072 5075
imp 5076 89
imp 5077 89
imp 948 5078
imp 5079 89
imp 5080 89
imp 5053 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 4218 5086
imp 4286 206
imp 5088 89
imp 5087 5089
imp 5090 89
imp 5091 89
imp 2407 5092
imp 5093 89
imp 711 5094
imp 2802 5095
imp 2787 5096
all 5097
all 5098
all 5099
imp 5052 5100
imp 2564 5101
imp 2552 5102
imp 2537 5103
all 5104
all 5105
all 5106
all 5107
all 5108
all 5109
spec 2909 810 3260
spec 5110 777 5111
spec 4959 606 5112
spec 4794 599 5113
spec 4615 282 5114
spec 4421 142 5115
spec 4158 127 5116
spec 3907 17 5117
mp 2929 5118 3260
mp 2944 5119 3260
mp 2956 5120 3260
mp 3128 5121 3260
spec 3584 777 5122
spec 3462 5 5123
spec 3338 1 5124
spec 107 777 3260
mp 3274 5125 5126
mp 3143 5127 3260
mp 3158 5128 3260
mp 3240 3260 3260
intro 5130
intro 5131
mp 3269 5129 5132
intro 5133
dne 5134
intro 5135
intro 5136
intro 5137
intro 5138
intro 5139
intro 5140
gen 5141
gen 5142
gen 5143
gen 5144
gen 5145
gen 5146
gen 5147
gen 5148
gen 5149
gen 5150
mp 3256 3267 5151
intro 5152
= 752 1366
imp 5154 89
all 5155
imp 5156 89
s 386
* 5158 599
s 5159
= 184 5160
imp 5161 89
all 5162
imp 5163 89
* 1 5160
+ 5165 17
= 606 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
* 5158 142
s 5174
= 7 5175
imp 5176 89
all 5177
imp 5178 89
* 1 5175
+ 5180 5
= 282 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5179 5186
imp 5187 89
imp 5188 2892
imp 5173 5189
imp 5157 5190
all 5191
all 5192
imp 2897 5193
all 5194
= 2 810
imp 5196 89
all 5197
imp 5198 89
= 184 2931
imp 5200 89
all 5201
imp 5202 89
+ 2936 17
= 599 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
= 7 2539
imp 5212 89
all 5213
imp 5214 89
+ 2544 5
= 142 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 3269 89
imp 5223 5224
imp 5211 5225
imp 5199 5226
all 5227
all 5228
ind 2897
imp 2822 947
imp 945 947
imp 1313 2840
all 5233
all 5234
imp 5235 1482
imp 5236 89
imp 5237 89
imp 262 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
= 64 17
imp 5247 89
imp 5246 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 2407 2869
imp 2863 5254
imp 5255 89
imp 5253 5256
imp 5257 89
imp 5258 89
imp 5232 5259
imp 5260 89
imp 5261 89
imp 5231 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 2817 5267
imp 2885 945
imp 5269 89
imp 5268 5270
imp 5271 89
imp 5272 89
imp 207 5273
imp 5274 89
= 752 3609
imp 5276 89
all 5277
imp 5278 89
+ 3614 127
= 606 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
= 7 3609
imp 5288 89
all 5289
imp 5290 89
+ 3614 5
= 606 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5291 5297
imp 5298 89
imp 5299 2020
imp 5287 5300
= 184 3932
imp 5302 89
all 5303
imp 5304 89
+ 3937 17
= 777 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
= 7 3932
imp 5314 89
all 5315
imp 5316 89
+ 3937 5
= 777 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
imp 5325 119
imp 5313 5326
all 5327
= 7 3468
imp 5329 89
all 5330
imp 5331 89
+ 3473 5
= 810 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
imp 5340 119
imp 3481 5341
all 5342
all 5343
= 1366 549
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 547 5349
imp 5350 89
= 1366 704
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 703 5356
imp 5357 89
imp 5358 119
imp 5351 5359
all 5360
all 5361
all 5362
spec 717 282 3260
spec 5363 142 5364
spec 5344 0 5365
spec 5328 5 5366
spec 5301 51 5367
mp 5211 5368 3260
mp 2944 5369 3260
refl 5
law 5371
subst 1042 5 51 5370 5372
imp 2854 1725
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 1731 2869
imp 2863 5379
imp 5380 89
imp 5378 5381
imp 5382 89
imp 5383 89
imp 1723 5384
imp 5385 89
imp 5386 89
imp 2823 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 2817 5392
imp 5393 2887
imp 5394 89
imp 5395 89
imp 1731 5396
imp 5397 89
= 1 5
* 51 142
s 5400
= 184 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 17
= 282 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
= 7 5401
imp 5415 89
all 5416
imp 5417 89
+ 5406 5
= 282 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
imp 5426 119
imp 5414 5427
= 7 2931
imp 5429 89
all 5430
imp 5431 89
+ 2936 5
= 599 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5432 5438
imp 5439 89
imp 5440 119
imp 5211 5441
all 5442
imp 3493 119
imp 2802 5444
all 5445
all 5446
= 777 549
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 547 5452
imp 5453 89
imp 3815 119
imp 5454 5455
all 5456
all 5457
all 5458
spec 717 127 3260
spec 5459 17 5460
spec 5447 0 5461
spec 5443 1 5462
spec 5428 0 5463
mp 5223 5464 3260
mp 2956 5465 3260
refl 1
law 5467
subst 5399 1 0 5466 5468
imp 3178 1543
imp 1722 1543
imp 266 3195
all 5472
all 5473
imp 5474 1168
imp 5475 89
imp 5476 89
imp 262 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 1725
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 1731 3220
imp 2806 5491
imp 5492 89
imp 5490 5493
imp 5494 89
imp 5495 89
imp 5471 5496
imp 5497 89
imp 5498 89
imp 5470 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 3173 5504
imp 3236 1543
imp 5506 89
imp 5505 5507
imp 5508 89
= 0 51
= 319 51
imp 5511 89
all 5512
imp 5513 89
= 0 1
imp 5515 89
imp 332 5516
spec 204 0 3260
spec 5517 51 5518
spec 323 0 3260
mp 5514 5519 5520
refl 51
law 5522
subst 1040 51 0 3260 5523
mp 5510 5521 5524
intro 5525
mp 1731 3260 5526
all 5396
imp 1751 89
all 5529
imp 5530 89
spec 1126 51 3260
spec 5531 810 5532
imp 2822 1543
imp 266 2840
all 5535
all 5536
imp 5537 1168
imp 5538 89
imp 5539 89
imp 262 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 1725
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 5381
imp 5554 89
imp 5555 89
imp 5471 5556
imp 5557 89
imp 5558 89
imp 5534 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 2817 5564
imp 2885 1543
imp 5566 89
imp 5565 5567
imp 5568 89
imp 3420 1725
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 1731 3435
imp 3429 5575
imp 5576 89
imp 5574 5577
imp 5578 89
imp 5579 89
imp 1723 5580
imp 5581 89
imp 5582 89
imp 3390 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 3384 5588
imp 5589 3453
imp 5590 89
imp 5591 206
spec 1753 1366 3260
spec 5592 1 5593
mp 5395 5594 3260
subst 5591 1 0 5595 3260
mp 5569 3260 5596
intro 5597
gen 5598
mp 5528 5533 5599
intro 5600
dne 5601
mp 5509 5527 5602
intro 5603
subst 5398 0 1 5469 5604
subst 5275 51 5 5373 5605
intro 5606
intro 5607
intro 5608
gen 5609
gen 5610
mp 5229 5230 5611
* 648 606
s 5613
= 7 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 5
= 777 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5627 89
all 5628
imp 819 89
all 5630
imp 5631 89
= 1366 274
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 272 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
all 5642
spec 423 599 3260
spec 5643 282 5644
spec 5632 17 5645
imp 3389 947
imp 1313 3406
all 5648
all 5649
imp 5650 1482
imp 5651 89
imp 5652 89
imp 262 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 1087
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 1097 3435
imp 3429 5667
imp 5668 89
imp 5666 5669
imp 5670 89
imp 5671 89
imp 1466 5672
imp 5673 89
imp 5674 89
imp 5647 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 3384 5680
imp 3451 945
imp 5682 89
imp 5681 5683
imp 5684 89
imp 5685 89
imp 1010 5686
imp 5687 89
* 650 599
s 5689
= 7 5690
imp 5691 89
all 5692
imp 5693 89
* 1 5690
+ 5695 5
= 606 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5694 5701
imp 5702 89
imp 5703 89
all 5704
imp 786 89
all 5706
imp 5707 89
= 810 274
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 272 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
all 5718
spec 423 282 3260
spec 5719 142 5720
spec 5708 127 5721
imp 3509 1054
imp 1408 3527
all 5724
all 5725
imp 5726 1428
imp 5727 89
imp 5728 89
imp 262 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 1658
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 1623 3556
imp 3550 5743
imp 5744 89
imp 5742 5745
imp 5746 89
imp 5747 89
imp 1580 5748
imp 5749 89
imp 5750 89
imp 5723 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 3504 5756
imp 3572 947
imp 5758 89
imp 5757 5759
imp 5760 89
imp 5761 89
imp 1097 5762
imp 5763 89
* 876 1581
s 5765
= 7 5766
imp 5767 89
all 5768
imp 5769 89
* 1 5766
+ 5771 5
= 2234 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5770 5777
imp 5778 89
imp 5779 89
all 5780
imp 4177 89
all 5782
imp 5783 89
= 2566 274
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 272 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
all 5794
spec 423 1366 3260
spec 5795 810 5796
spec 5784 142 5797
imp 3831 1579
imp 2225 1579
= 184 1366
imp 5801 89
all 5802
imp 5803 89
imp 5804 3849
all 5805
all 5806
s 777
* 5808 5
s 5809
= 752 5810
imp 5811 89
all 5812
imp 5813 89
* 1 5810
+ 5815 127
= 17 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
imp 5823 89
imp 5807 5824
imp 5825 89
imp 5826 89
imp 262 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 2432
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 2226 3874
imp 2592 5841
imp 5842 89
imp 5840 5843
imp 5844 89
imp 5845 89
imp 5800 5846
imp 5847 89
imp 5848 89
imp 5799 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 3826 5854
imp 3890 1054
imp 5856 89
imp 5855 5857
imp 5858 89
imp 5859 89
imp 1623 5860
imp 5861 89
all 4145
spec 1126 1 3260
spec 1125 2578 5864
imp 2702 89
imp 2226 5866
imp 5867 89
imp 2609 1054
imp 1408 2633
all 5870
all 5871
imp 5872 1428
imp 5873 89
imp 5874 89
imp 262 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 1658
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 1623 2682
imp 2675 5889
imp 5890 89
imp 5888 5891
imp 5892 89
imp 5893 89
imp 1580 5894
imp 5895 89
imp 5896 89
imp 5869 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 2604 5902
imp 2698 947
imp 5904 89
imp 5903 5905
imp 5906 89
imp 5907 89
imp 1097 5908
imp 5909 89
= 282 163
= 142 25
imp 5912 89
imp 5911 5913
imp 5914 89
refl 282
law 5916
subst 2500 282 163 3260 5917
= 0 163
= 319 161
imp 5920 89
all 5921
imp 5922 89
spec 5517 163 5518
= 319 282
imp 5925 89
all 5926
imp 5927 89
= 319 1879
imp 5929 89
all 5930
imp 5931 89
imp 332 5932
imp 5928 5933
spec 339 127 3260
spec 5934 5 5935
= 0 127
imp 5937 89
= 2 142
imp 5939 89
all 5940
imp 5941 89
imp 5516 332
imp 112 5943
spec 225 0 3260
spec 5944 127 5945
spec 112 127 3260
mp 5942 5946 5947
refl 0
law 5949
subst 206 0 127 3260 5950
mp 1054 3260 5951
intro 5952
mp 5938 5948 5953
mp 447 5936 5954
= 0 5
imp 5956 89
= 2 17
imp 5958 89
all 5959
imp 5960 89
spec 5944 5 5945
spec 112 5 3260
mp 5961 5962 5963
subst 206 0 5 3260 5950
mp 945 3260 5965
intro 5966
mp 5957 5964 5967
mp 328 5955 5968
mp 5923 5924 5969
= 1 161
refl 163
law 5972
subst 5971 163 0 3260 5973
mp 5919 5970 5974
intro 5975
subst 207 163 282 5918 5976
mp 2226 3260 5977
= 606 0
imp 5979 945
= 64 777
imp 5981 89
imp 4375 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5979 89
imp 5988 4386
imp 2979 5989
imp 5990 89
imp 5987 5991
imp 5992 89
imp 5993 89
imp 5980 5994
imp 5995 89
imp 5996 89
imp 4344 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 4338 6002
imp 6003 4404
imp 6004 89
imp 6005 89
all 6006
= 777 0
imp 6008 945
= 64 810
imp 6010 89
imp 1085 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6008 89
imp 6017 1102
imp 1096 6018
imp 6019 89
imp 6016 6020
imp 6021 89
imp 6022 89
imp 6009 6023
imp 6024 89
imp 6025 89
imp 1053 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 1048 6031
imp 6032 1120
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
spec 1126 282 3260
spec 6037 2566 6038
imp 4343 2611
imp 5979 2611
imp 3588 4361
all 6042
all 6043
* 3280 5
s 6045
= 752 6046
imp 6047 89
all 6048
imp 6049 89
* 1 6046
+ 6051 127
= 17 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6050 6057
imp 6058 89
imp 6059 89
imp 6044 6060
imp 6061 89
imp 6062 89
imp 262 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 5982
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 5991
imp 6077 89
imp 6078 89
imp 6041 6079
imp 6080 89
imp 6081 89
imp 6040 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 4338 6087
imp 4402 2225
imp 6089 89
imp 6088 6090
imp 6091 89
imp 4575 6011
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6017 3043
imp 3037 6098
imp 6099 89
imp 6097 6100
imp 6101 89
imp 6102 89
imp 6009 6103
imp 6104 89
imp 6105 89
imp 4561 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 2991 6111
imp 6112 4597
imp 6113 89
subst 2500 282 150 3260 5917
imp 4343 947
imp 1313 4361
all 6117
all 6118
imp 6119 1482
imp 6120 89
imp 6121 89
imp 262 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 1087
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 1097 4386
imp 2979 6136
imp 6137 89
imp 6135 6138
imp 6139 89
imp 6140 89
imp 1466 6141
imp 6142 89
imp 6143 89
imp 6116 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 4338 6149
imp 4402 945
imp 6151 89
imp 6150 6152
imp 6153 89
imp 4343 1579
imp 5804 4361
all 6156
all 6157
imp 6158 5824
imp 6159 89
imp 6160 89
imp 262 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 2432
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 2226 4386
imp 2979 6175
imp 6176 89
imp 6174 6177
imp 6178 89
imp 6179 89
imp 5800 6180
imp 6181 89
imp 6182 89
imp 6155 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 4338 6188
imp 4402 1054
imp 6190 89
imp 6189 6191
imp 6192 89
= 1271 0
imp 6194 945
* 599 142
= 64 6196
imp 6197 89
imp 4375 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6194 89
imp 6204 4386
imp 2979 6205
imp 6206 89
imp 6203 6207
imp 6208 89
imp 6209 89
imp 6195 6210
imp 6211 89
imp 6212 89
imp 4344 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 4338 6218
imp 6219 4404
imp 6220 89
imp 2996 947
= 6196 0
imp 6223 947
imp 1313 3014
all 6225
all 6226
imp 6227 1482
imp 6228 89
imp 6229 89
imp 262 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
* 606 282
= 64 6239
imp 6240 89
imp 6238 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6223 89
imp 6247 3043
imp 3037 6248
imp 6249 89
imp 6246 6250
imp 6251 89
imp 6252 89
imp 6224 6253
imp 6254 89
imp 6255 89
imp 6222 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 2991 6261
imp 3059 945
imp 6263 89
imp 6262 6264
imp 6265 89
imp 4575 1658
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 1623 3043
imp 3037 6272
imp 6273 89
imp 6271 6274
imp 6275 89
imp 6276 89
imp 1642 6277
imp 6278 89
imp 6279 89
imp 4561 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 2991 6285
imp 6286 4597
imp 6287 89
= 5 143
imp 6288 6289
imp 3063 6290
imp 6266 6291
imp 3664 1054
= 6239 0
imp 6294 1054
imp 1408 3682
all 6296
all 6297
imp 6298 1428
imp 6299 89
imp 6300 89
imp 262 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
* 777 599
= 64 6310
imp 6311 89
imp 6309 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6294 89
imp 6318 3711
imp 3705 6319
imp 6320 89
imp 6317 6321
imp 6322 89
imp 6323 89
imp 6295 6324
imp 6325 89
imp 6326 89
imp 6293 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 3659 6332
imp 3727 947
imp 6334 89
imp 6333 6335
imp 6336 89
imp 3664 947
imp 5979 947
imp 1313 3682
all 6340
all 6341
imp 6342 1482
imp 6343 89
imp 6344 89
imp 262 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 5982
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 5988 3711
imp 3705 6359
imp 6360 89
imp 6358 6361
imp 6362 89
imp 6363 89
imp 6339 6364
imp 6365 89
imp 6366 89
imp 6338 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 3659 6372
imp 3727 945
imp 6374 89
imp 6373 6375
imp 6376 89
imp 2225 945
imp 4753 2432
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 2226 3711
imp 3705 6384
imp 6385 89
imp 6383 6386
imp 6387 89
imp 6388 89
imp 6378 6389
imp 6390 89
imp 6391 89
imp 4739 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 3659 6397
imp 6398 4775
imp 6399 89
imp 6400 2483
imp 6377 6401
imp 6337 6402
all 6403
imp 3980 1054
= 6310 0
imp 6406 1054
imp 1408 3998
all 6408
all 6409
imp 6410 1428
imp 6411 89
imp 6412 89
imp 262 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
* 810 606
= 64 6422
imp 6423 89
imp 6421 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6406 89
imp 6430 4027
imp 4021 6431
imp 6432 89
imp 6429 6433
imp 6434 89
imp 6435 89
imp 6407 6436
imp 6437 89
imp 6438 89
imp 6405 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 3975 6444
imp 4043 947
imp 6446 89
imp 6445 6447
imp 6448 89
imp 3980 947
imp 6008 947
imp 1313 3998
all 6452
all 6453
imp 6454 1482
imp 6455 89
imp 6456 89
imp 262 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 6011
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6017 4027
imp 4021 6471
imp 6472 89
imp 6470 6473
imp 6474 89
imp 6475 89
imp 6451 6476
imp 6477 89
imp 6478 89
imp 6450 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 3975 6484
imp 4043 945
imp 6486 89
imp 6485 6487
imp 6488 89
imp 2611 945
imp 4917 2666
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 4030
imp 6496 89
imp 6497 89
imp 6490 6498
imp 6499 89
imp 6500 89
imp 4903 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 3975 6506
imp 6507 4939
imp 6508 89
imp 6509 2483
imp 6489 6510
imp 6449 6511
all 6512
all 6513
imp 4223 1054
* 810 142
= 6516 0
imp 6517 1054
imp 1408 4241
all 6519
all 6520
imp 6521 1428
imp 6522 89
imp 6523 89
imp 262 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
* 1366 282
= 64 6533
imp 6534 89
imp 6532 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6517 89
imp 6541 4270
imp 4264 6542
imp 6543 89
imp 6540 6544
imp 6545 89
imp 6546 89
imp 6518 6547
imp 6548 89
imp 6549 89
imp 6515 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 4218 6555
imp 4286 947
imp 6557 89
imp 6556 6558
imp 6559 89
imp 4223 947
= 810 0
imp 6562 947
imp 1313 4241
all 6564
all 6565
imp 6566 1482
imp 6567 89
imp 6568 89
imp 262 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
= 64 1366
imp 6578 89
imp 6577 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6562 89
imp 6585 4270
imp 4264 6586
imp 6587 89
imp 6584 6588
imp 6589 89
imp 6590 89
imp 6563 6591
imp 6592 89
imp 6593 89
imp 6561 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 4218 6599
imp 4286 945
imp 6601 89
imp 6600 6602
imp 6603 89
imp 5067 1658
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 1623 4270
imp 4264 6610
imp 6611 89
imp 6609 6612
imp 6613 89
imp 6614 89
imp 1642 6615
imp 6616 89
imp 6617 89
imp 5053 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 4218 6623
imp 6624 5089
imp 6625 89
imp 6626 2483
imp 6604 6627
imp 6560 6628
all 6629
all 6630
all 6631
imp 207 6632
imp 2226 6633
imp 4479 1054
imp 1408 4497
all 6636
all 6637
imp 6638 1428
imp 6639 89
imp 6640 89
imp 262 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 2410
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 2378 4526
imp 4520 6655
imp 6656 89
imp 6654 6657
imp 6658 89
imp 6659 89
imp 2408 6660
imp 6661 89
imp 6662 89
imp 6635 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 4474 6668
imp 4542 947
imp 6670 89
imp 6669 6671
imp 6672 89
imp 4479 947
imp 1313 4497
all 6675
all 6676
imp 6677 1482
imp 6678 89
imp 6679 89
imp 262 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 2432
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 2226 4526
imp 4520 6694
imp 6695 89
imp 6693 6696
imp 6697 89
imp 6698 89
imp 2430 6699
imp 6700 89
imp 6701 89
imp 6674 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 4474 6707
imp 4542 945
imp 6709 89
imp 6708 6710
imp 6711 89
imp 4479 945
imp 952 4497
all 6714
all 6715
imp 6716 987
imp 6717 89
imp 6718 89
imp 262 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 1658
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 1623 4526
imp 4520 6733
imp 6734 89
imp 6732 6735
imp 6736 89
imp 6737 89
imp 1642 6738
imp 6739 89
imp 6740 89
imp 6713 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 4474 6746
imp 4542 206
imp 6748 89
imp 6747 6749
imp 6750 89
imp 6751 2483
imp 6712 6752
imp 6673 6753
all 6754
all 6755
all 6756
imp 207 6757
imp 2407 6758
all 6759
spec 2532 2588 3260
spec 6760 142 6761
spec 6634 17 6762
mp 1623 6763 3260
mp 1010 6764 3260
spec 6514 1 6765
spec 6404 127 6766
spec 6292 5 6767
imp 6238 5248
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 2407 3043
imp 3037 6774
imp 6775 89
imp 6773 6776
imp 6777 89
imp 6778 89
imp 5232 6779
imp 6780 89
imp 6781 89
imp 6222 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 2991 6787
imp 6788 6264
imp 6789 89
subst 6790 599 161 3260 3260
mp 6221 6768 6791
mp 6193 6792 3260
mp 6154 6793 3260
subst 119 150 282 6115 6794
subst 6114 1 282 6795 3260
mp 6092 3260 6796
intro 6797
gen 6798
mp 6007 6039 6799
intro 6800
dne 6801
mp 2702 5978 6802
intro 6803
intro 6804
mp 5912 3260 3260
intro 6806
intro 6807
mp 5914 3260 6808
intro 6809
dne 6810
mp 5912 6805 6811
intro 6812
mp 5911 3260 3260
intro 6814
intro 6815
mp 5914 3260 6816
intro 6817
dne 6818
mp 5911 6813 6819
intro 6820
+ 650 1
= 6822 2750
imp 6823 89
all 6824
imp 6825 89
+ 2755 282
= 810 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6826 6832
imp 6833 89
= 752 2735
imp 6835 89
all 6836
imp 6837 89
+ 2740 127
= 810 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6838 6844
imp 6845 89
= 2571 2720
imp 6847 89
all 6848
imp 6849 89
+ 2725 599
= 1581 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
= 184 2573
imp 6859 89
all 6860
imp 6861 89
+ 2579 17
= 2578 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6862 6868
imp 6869 89
+ 5808 1
= 6871 2588
imp 6872 89
all 6873
imp 6874 89
* 5808 2578
s 6876
= 752 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 127
= 2566 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
* 5808 1581
s 6891
= 6822 6892
imp 6893 89
all 6894
imp 6895 89
* 1 6892
+ 6897 282
= 2234 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6896 6903
imp 6904 89
s 5808
* 6906 1581
s 6907
= 2565 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 606
= 2234 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
* 5808 810
s 6922
= 649 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 142
= 1366 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
* 6906 810
s 6937
= 7 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 5
= 1366 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
= 599 161
= 1 150
imp 6953 89
imp 6952 6954
imp 6955 89
imp 6951 6956
imp 6936 6957
imp 6921 6958
imp 6905 6959
imp 6154 6960
imp 6890 6961
imp 6875 6962
+ 2637 1
= 6964 2593
imp 6965 89
all 6966
imp 6967 89
* 2637 2566
s 6969
= 649 6970
imp 6971 89
all 6972
imp 6973 89
* 1 6970
+ 6975 142
= 2588 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 6974 6981
imp 6982 89
imp 2996 1054
imp 1408 3014
all 6985
all 6986
imp 6987 1428
imp 6988 89
imp 6989 89
imp 262 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 1658
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 6274
imp 7004 89
imp 7005 89
imp 1580 7006
imp 7007 89
imp 7008 89
imp 6984 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 2991 7014
imp 3059 947
imp 7016 89
imp 7015 7017
imp 7018 89
* 2637 2234
s 7020
= 2571 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 599
= 2578 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
s 2637
* 7035 2234
s 7036
= 6871 7037
imp 7038 89
all 7039
imp 7040 89
* 1 7037
+ 7042 777
= 2578 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7041 7048
imp 7049 89
* 2637 1366
s 7051
= 184 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 17
= 1581 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
* 7035 1366
s 7066
= 7 7067
imp 7068 89
all 7069
imp 7070 89
* 1 7067
+ 7072 5
= 1581 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7071 7078
imp 7079 89
= 606 1271
+ 5 17
= 1 7082
imp 7083 89
imp 7081 7084
imp 7085 89
imp 7080 7086
imp 7065 7087
imp 7050 7088
imp 7034 7089
imp 7019 7090
imp 6983 7091
imp 6968 7092
all 7093
+ 3280 1
= 7095 2824
imp 7096 89
all 7097
imp 7098 89
* 3280 2588
s 7100
= 6822 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 282
= 2593 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
imp 3664 1579
imp 5804 3682
all 7116
all 7117
imp 7118 5824
imp 7119 89
imp 7120 89
imp 262 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 2432
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 6386
imp 7135 89
imp 7136 89
imp 5800 7137
imp 7138 89
imp 7139 89
imp 7115 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 3659 7145
imp 3727 1054
imp 7147 89
imp 7146 7148
imp 7149 89
* 3280 2578
s 7151
= 2565 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 606
= 2566 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
s 3280
* 7166 2578
s 7167
= 752 7168
imp 7169 89
all 7170
imp 7171 89
* 1 7168
+ 7173 127
= 2566 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7172 7179
imp 7180 89
* 3280 1581
s 7182
= 184 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 17
= 2234 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
* 7166 1581
s 7197
= 7 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 5
= 2234 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
= 17 6196
+ 5 127
= 1 7213
imp 7214 89
imp 7212 7215
imp 7216 89
imp 7211 7217
imp 7196 7218
imp 7181 7219
imp 7165 7220
imp 7150 7221
imp 7114 7222
imp 7099 7223
all 7224
all 7225
+ 3343 1
= 7227 2980
imp 7228 89
all 7229
imp 7230 89
* 3343 2593
s 7232
= 2571 7233
imp 7234 89
all 7235
imp 7236 89
* 1 7233
+ 7238 599
= 2824 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7237 7244
imp 7245 89
* 3343 2566
s 7247
= 649 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 142
= 2588 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
s 3343
* 7262 2566
s 7263
= 752 7264
imp 7265 89
all 7266
imp 7267 89
* 1 7264
+ 7269 127
= 2588 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
* 3343 2234
s 7278
= 184 7279
imp 7280 89
all 7281
imp 7282 89
* 1 7279
+ 7284 17
= 2578 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7283 7290
imp 7291 89
* 7262 2234
s 7293
= 7 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 5
= 2578 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
imp 7307 2769
imp 7292 7308
imp 7277 7309
imp 7261 7310
imp 4047 7311
imp 7246 7312
imp 7231 7313
all 7314
all 7315
all 7316
s 2234
+ 7318 1
= 7319 3511
imp 7320 89
all 7321
imp 7322 89
* 7318 2824
s 7324
= 2565 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 606
= 2980 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
imp 5979 2225
imp 4255 5982
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 5988 4270
imp 4264 7345
imp 7346 89
imp 7344 7347
imp 7348 89
imp 7349 89
imp 7339 7350
imp 7351 89
imp 7352 89
imp 4224 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 4218 7358
imp 7359 4288
imp 7360 89
* 7318 2588
s 7362
= 649 7363
imp 7364 89
all 7365
imp 7366 89
* 1 7363
+ 7368 142
= 2593 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7367 7374
imp 7375 89
s 7318
* 7377 2588
s 7378
= 752 7379
imp 7380 89
all 7381
imp 7382 89
* 1 7379
+ 7384 127
= 2593 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7383 7390
imp 7391 89
* 7318 2578
s 7393
= 184 7394
imp 7395 89
all 7396
imp 7397 89
* 1 7394
+ 7399 17
= 2566 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
* 7377 2578
s 7408
= 7 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 5
= 2566 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
* 127 599
= 17 7423
imp 7424 2767
imp 7425 89
imp 7422 7426
imp 7407 7427
imp 7392 7428
imp 7376 7429
imp 7361 7430
imp 7338 7431
imp 7323 7432
all 7433
all 7434
all 7435
all 7436
s 2578
+ 7438 1
= 7439 3833
imp 7440 89
all 7441
imp 7442 89
* 7438 2980
s 7444
= 2571 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 599
= 3511 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
* 7438 2593
s 7459
= 649 7460
imp 7461 89
all 7462
imp 7463 89
* 1 7460
+ 7465 142
= 2824 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7464 7471
imp 7472 89
s 7438
* 7474 2593
s 7475
= 752 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 127
= 2824 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
* 7438 2566
s 7490
= 184 7491
imp 7492 89
all 7493
imp 7494 89
* 1 7491
+ 7496 17
= 2588 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
* 7474 2566
s 7505
= 7 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 5
= 2588 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
imp 7519 2769
imp 7504 7520
imp 7489 7521
imp 7473 7522
imp 4546 7523
imp 7458 7524
imp 7443 7525
all 7526
all 7527
all 7528
all 7529
all 7530
* 1412 3511
s 7532
= 2571 7533
imp 7534 89
all 7535
imp 7536 89
* 1 7533
+ 7538 599
= 3833 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7537 7544
imp 7545 89
= 649 4194
imp 7547 89
all 7548
imp 7549 89
+ 4199 142
= 2980 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7550 7556
imp 7557 89
* 2718 2824
s 7559
= 752 7560
imp 7561 89
all 7562
imp 7563 89
* 1 7560
+ 7565 127
= 2980 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7564 7571
imp 7572 89
= 184 3635
imp 7574 89
all 7575
imp 7576 89
+ 3640 17
= 2593 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7577 7583
imp 7584 89
* 2718 2588
s 7586
= 7 7587
imp 7588 89
all 7589
imp 7590 89
* 1 7587
+ 7592 5
= 2593 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7591 7598
imp 7599 89
imp 7600 2769
imp 7585 7601
imp 7573 7602
imp 7558 7603
imp 4724 7604
imp 7546 7605
imp 4634 7606
all 7607
all 7608
all 7609
all 7610
all 7611
all 7612
spec 7613 599 3260
spec 7531 5 7614
spec 7437 1 7615
spec 7317 127 7616
spec 7226 282 7617
spec 7094 17 7618
spec 6963 142 7619
mp 2570 7620 3260
mp 6870 7621 3260
mp 4144 7622 3260
mp 2717 7623 3260
mp 6858 7624 3260
mp 6846 7625 3260
mp 6834 7626 3260
mp 5915 6821 7627
intro 7628
= 7 6877
imp 7630 89
all 7631
imp 7632 89
+ 6882 5
= 2566 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7633 7639
imp 7640 89
imp 7641 207
imp 6875 7642
* 183 2566
s 7644
= 7 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 5
= 2588 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
imp 7658 207
imp 4619 7659
all 7660
spec 7661 599 3260
spec 7643 5 7662
mp 2570 7663 3260
mp 6870 7664 3260
mp 2407 7629 7665
intro 7666
mp 5907 3260 3260
intro 7668
intro 7669
mp 5909 3260 7670
intro 7671
dne 7672
mp 5907 7667 7673
intro 7674
mp 1097 3260 3260
intro 7676
intro 7677
mp 5909 3260 7678
intro 7679
dne 7680
mp 1097 7675 7681
intro 7682
= 2227 2566
imp 7684 89
all 7685
imp 7686 89
+ 777 1
= 7688 2588
imp 7689 89
all 7690
imp 7691 89
= 7 6923
imp 7693 89
all 7694
imp 7695 89
+ 6928 5
= 1366 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7696 7702
imp 7703 89
imp 4375 2432
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 6177
imp 7710 89
imp 7711 89
imp 6378 7712
imp 7713 89
imp 7714 89
imp 4344 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 4338 7720
imp 7721 4404
imp 7722 89
imp 7723 89
imp 1623 7724
imp 7725 89
imp 7704 7726
imp 6905 7727
imp 7692 7728
= 3270 2593
imp 7730 89
all 7731
imp 7732 89
= 184 7021
imp 7734 89
all 7735
imp 7736 89
+ 7026 17
= 2578 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
= 7 7052
imp 7746 89
all 7747
imp 7748 89
+ 7057 5
= 1581 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7749 7755
imp 7756 89
imp 7757 4602
imp 7745 7758
imp 7733 7759
all 7760
spec 7761 127 3260
spec 7729 17 7762
= 2227 1412
imp 7764 89
all 7765
imp 7766 89
= 7688 5808
imp 7768 89
all 7769
imp 7770 89
= 6871 5
imp 7772 89
all 7773
imp 7774 89
= 7688 5
imp 7776 89
all 7777
imp 7778 89
imp 7775 7779
imp 7771 7780
= 3270 17
imp 7782 89
all 7783
imp 7784 89
= 3270 5
imp 7786 89
all 7787
imp 7788 89
imp 123 7789
imp 7785 7790
all 7791
spec 140 599 3260
spec 7792 876 7793
spec 7781 2578 7794
spec 117 599 3260
mp 7767 7795 7796
mp 2570 7797 3260
mp 7687 7763 7798
mp 2717 7799 3260
mp 6846 7800 3260
mp 5910 7683 7801
mp 5868 3260 7802
intro 7803
gen 7804
mp 5863 5865 7805
intro 7806
dne 7807
mp 5862 3260 7808
intro 7809
gen 7810
mp 5781 5798 7811
intro 7812
dne 7813
mp 5764 3260 7814
intro 7815
gen 7816
mp 5705 5722 7817
intro 7818
dne 7819
mp 5688 3260 7820
intro 7821
gen 7822
mp 5629 5646 7823
intro 7824
dne 7825
intro 7826
mp 5157 7827 3260
intro 7828
intro 7829
intro 7830
gen 7831
gen 7832
intro 7833
gen 7834
mp 5195 5612 7835
intro 7836
intro 7837
intro 7838
intro 7839
gen 7840
gen 7841
gen 7842
gen 7843
gen 7844
gen 7845
gen 7846
gen 7847
mp 2910 5153 7848
intro 7849
= 127 1
= 1 18
= 13 0
mp 2514 3260 3260
intro 7854
intro 7855
mp 2516 3260 7856
intro 7857
dne 7858
mp 2508 7859 3260
subst 1042 5 0 7860 5372
= 2 0
mp 2519 3260 3260
intro 7863
intro 7864
mp 2521 3260 7865
intro 7866
dne 7867
mp 2508 7868 3260
subst 5399 1 0 7869 5468
add0 0
law 7871
subst 7862 0 1 7870 7872
subst 7853 0 5 7861 7873
refl 8
law 7875
subst 7852 8 0 7874 7876
mp 2509 3260 3260
intro 7878
intro 7879
mp 2511 3260 7880
intro 7881
dne 7882
mp 2508 7883 3260
subst 7851 0 8 7877 7884
mp 2483 3260 7885
intro 7886
= 7688 51
imp 7888 89
all 7889
imp 7890 89
imp 7891 1579
= 2370 0
imp 7893 1579
* 5 2578
s 7895
+ 7896 1
= 7897 288
imp 7898 89
all 7899
imp 7900 89
+ 293 7895
= 142 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
imp 281 7909
imp 5804 7910
all 7911
all 7912
imp 7913 5824
imp 7914 89
imp 7915 89
imp 262 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
* 606 599
= 64 7925
imp 7926 89
imp 7924 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
= 247 777
imp 7933 89
all 7934
imp 7935 89
imp 7893 89
* 777 1
= 7938 5
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7937 7943
imp 7936 7944
imp 7945 89
imp 7932 7946
imp 7947 89
imp 7948 89
imp 7894 7949
imp 7950 89
imp 7951 89
imp 7892 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7891 1054
imp 2611 1054
imp 1408 7910
all 7960
all 7961
imp 7962 1428
imp 7963 89
imp 7964 89
imp 262 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 2666
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 2676 7943
imp 7936 7979
imp 7980 89
imp 7978 7981
imp 7982 89
imp 7983 89
imp 7959 7984
imp 7985 89
imp 7986 89
imp 7958 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7891 945
imp 952 7910
all 7994
all 7995
imp 7996 987
imp 7997 89
imp 7998 89
imp 262 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 2432
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 2226 7943
imp 7936 8013
imp 8014 89
imp 8012 8015
imp 8016 89
imp 8017 89
imp 6378 8018
imp 8019 89
imp 8020 89
imp 7993 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
= 127 25
imp 8026 8027
imp 7992 8028
imp 7957 8029
= 3270 51
imp 8031 89
all 8032
imp 8033 89
imp 8034 2225
= 7925 0
imp 8036 2225
* 5 2566
s 8038
+ 8039 1
= 8040 288
imp 8041 89
all 8042
imp 8043 89
+ 293 8038
= 142 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8044 8050
imp 8051 89
imp 281 8052
imp 2616 8053
all 8054
all 8055
imp 8056 2653
imp 8057 89
imp 8058 89
imp 262 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
* 777 606
= 64 8068
imp 8069 89
imp 8067 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
= 247 810
imp 8076 89
all 8077
imp 8078 89
imp 8036 89
* 810 1
= 8081 5
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8079 8087
imp 8088 89
imp 8075 8089
imp 8090 89
imp 8091 89
imp 8037 8092
imp 8093 89
imp 8094 89
imp 8035 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8034 947
imp 1313 8053
all 8102
all 8103
imp 8104 1482
imp 8105 89
imp 8106 89
imp 262 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 5982
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 5988 8086
imp 8079 8121
imp 8122 89
imp 8120 8123
imp 8124 89
imp 8125 89
imp 6339 8126
imp 8127 89
imp 8128 89
imp 8101 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8034 945
imp 952 8053
all 8136
all 8137
imp 8138 987
imp 8139 89
imp 8140 89
imp 262 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 2666
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 2676 8086
imp 8079 8155
imp 8156 89
imp 8154 8157
imp 8158 89
imp 8159 89
imp 6490 8160
imp 8161 89
imp 8162 89
imp 8135 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
= 142 8
imp 8168 8169
imp 8134 8170
imp 8100 8171
all 8172
= 3275 51
imp 8174 89
all 8175
imp 8176 89
imp 8177 1054
= 8068 0
imp 8179 1054
* 5 2588
s 8181
+ 8182 1
= 8183 288
imp 8184 89
all 8185
imp 8186 89
+ 293 8181
= 142 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8187 8193
imp 8194 89
imp 281 8195
imp 1408 8196
all 8197
all 8198
imp 8199 1428
imp 8200 89
imp 8201 89
imp 262 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
* 810 777
= 64 8211
imp 8212 89
imp 8210 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8179 89
* 1366 1
= 8220 5
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8219 8225
imp 3162 8226
imp 8227 89
imp 8218 8228
imp 8229 89
imp 8230 89
imp 8180 8231
imp 8232 89
imp 8233 89
imp 8178 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8177 947
imp 1313 8196
all 8241
all 8242
imp 8243 1482
imp 8244 89
imp 8245 89
imp 262 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 6011
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 6017 8225
imp 3162 8260
imp 8261 89
imp 8259 8262
imp 8263 89
imp 8264 89
imp 6451 8265
imp 8266 89
imp 8267 89
imp 8240 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8177 945
imp 952 8196
all 8275
all 8276
imp 8277 987
imp 8278 89
imp 8279 89
imp 262 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 5982
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 5988 8225
imp 3162 8294
imp 8295 89
imp 8293 8296
imp 8297 89
imp 8298 89
imp 5980 8299
imp 8300 89
imp 8301 89
imp 8274 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 2483
imp 8273 8308
imp 8239 8309
all 8310
all 8311
imp 3178 1054
imp 1408 3195
all 8314
all 8315
imp 8316 1428
imp 8317 89
imp 8318 89
imp 262 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 6535
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 6541 3220
imp 2806 8333
imp 8334 89
imp 8332 8335
imp 8336 89
imp 8337 89
imp 6518 8338
imp 8339 89
imp 8340 89
imp 8313 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 3178 947
imp 1313 3195
all 8348
all 8349
imp 8350 1482
imp 8351 89
imp 8352 89
imp 262 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 6579
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 6585 3220
imp 2806 8367
imp 8368 89
imp 8366 8369
imp 8370 89
imp 8371 89
imp 6563 8372
imp 8373 89
imp 8374 89
imp 8347 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 3209 1658
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 1623 3220
imp 2806 8386
imp 8387 89
imp 8385 8388
imp 8389 89
imp 8390 89
imp 1642 8391
imp 8392 89
imp 8393 89
imp 3179 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 2483
imp 8380 8400
imp 8346 8401
all 8402
all 8403
all 8404
imp 207 8405
imp 2226 8406
imp 2224 8407
= 59 810
imp 8409 89
all 8410
imp 8411 89
= 1 777
imp 1041 8413
imp 8412 8414
all 8415
imp 8416 89
imp 7936 8417
imp 8418 89
imp 2822 1054
imp 1408 2840
all 8421
all 8422
imp 8423 1428
imp 8424 89
imp 8425 89
imp 262 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 2410
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 2378 2869
imp 2863 8440
imp 8441 89
imp 8439 8442
imp 8443 89
imp 8444 89
imp 2408 8445
imp 8446 89
imp 8447 89
imp 8420 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 5246 2432
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 2226 2869
imp 2863 8459
imp 8460 89
imp 8458 8461
imp 8462 89
imp 8463 89
imp 2430 8464
imp 8465 89
imp 8466 89
imp 5231 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 2854 1658
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 1623 2869
imp 2863 8478
imp 8479 89
imp 8477 8480
imp 8481 89
imp 8482 89
imp 1642 8483
imp 8484 89
imp 8485 89
imp 2823 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 2483
imp 8472 8492
imp 8453 8493
all 8494
all 8495
all 8496
imp 207 8497
imp 2407 8498
imp 8419 8499
all 8500
spec 2494 282 3260
spec 8501 142 8502
spec 8408 127 8503
mp 2506 8504 3260
mp 1623 8505 3260
mp 1097 8506 3260
spec 8312 17 8507
spec 8173 5 8508
spec 8030 1 8509
mp 2507 3260 3260
intro 8511
intro 8512
mp 2511 3260 8513
intro 8514
dne 8515
mp 2506 8516 3260
mp 2429 8510 8517
mp 2513 3260 3260
intro 8519
intro 8520
mp 2516 3260 8521
intro 8522
dne 8523
mp 2506 8524 3260
mp 2451 8518 8525
mp 2518 3260 3260
intro 8527
intro 8528
mp 2521 3260 8529
intro 8530
dne 8531
mp 2506 8532 3260
mp 2482 8526 8533
mp 2483 3260 8534
intro 8535
mp 2508 7887 8536
intro 8537
dne 8538
intro 8539
intro 8540
intro 8541
gen 8542
gen 8543
gen 8544
intro 8545
intro 8546
gen 8547
gen 8548
gen 8549
mp 2533 7850 8550
intro 8551
= 127 18
imp 7891 947
imp 1313 7910
all 8555
all 8556
imp 8557 1482
imp 8558 89
imp 8559 89
imp 262 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 2432
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 8015
imp 8574 89
imp 8575 89
imp 2430 8576
imp 8577 89
imp 8578 89
imp 8554 8579
imp 8580 89
imp 8581 89
all 8582
= 142 2326
imp 8179 945
imp 8288 8213
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 8228
imp 8591 89
imp 8592 89
imp 8585 8593
imp 8594 89
imp 8595 89
imp 8274 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
+ 142 127
= 1 8602
imp 8601 8603
imp 7891 2327
imp 7893 2327
imp 2336 7910
all 8607
all 8608
imp 8609 2357
imp 8610 89
imp 8611 89
imp 262 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
= 2369 7925
imp 8621 89
imp 8620 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
= 7938 69
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 7937 8632
imp 7936 8633
imp 8634 89
imp 8627 8635
imp 8636 89
imp 8637 89
imp 8606 8638
imp 8639 89
imp 8640 89
imp 8605 8641
imp 8642 89
= 8602 0
imp 8034 8644
imp 8036 8644
+ 1366 810
= 184 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 8053
all 8652
all 8653
+ 777 606
s 8655
* 8656 5
s 8657
= 752 8658
imp 8659 89
all 8660
imp 8661 89
* 1 8658
+ 8663 127
= 17 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8662 8669
imp 8670 89
imp 8671 89
imp 8654 8672
imp 8673 89
imp 8674 89
imp 262 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 8070
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 8089
imp 8689 89
imp 8690 89
imp 8646 8691
imp 8692 89
imp 8693 89
imp 8645 8694
imp 8695 89
= 8211 0
imp 8697 945
* 1366 810
= 64 8699
imp 8700 89
imp 3209 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8697 89
imp 8707 3220
imp 2806 8708
imp 8709 89
imp 8706 8710
imp 8711 89
imp 8712 89
imp 8698 8713
imp 8714 89
imp 8715 89
imp 3179 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
+ 282 142
= 1 8722
imp 8721 8723
all 8724
imp 8696 8725
= 8699 0
imp 8727 945
* 1581 1366
= 64 8729
imp 8730 89
imp 2854 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8727 89
imp 8737 2869
imp 2863 8738
imp 8739 89
imp 8736 8740
imp 8741 89
imp 8742 89
imp 8728 8743
imp 8744 89
imp 8745 89
imp 2823 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 1042
all 8752
imp 8598 8753
all 8754
imp 3420 1658
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 1623 3435
imp 3429 8761
imp 8762 89
imp 8760 8763
imp 8764 89
imp 8765 89
imp 1642 8766
imp 8767 89
imp 8768 89
imp 3390 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 1042
all 8775
imp 3231 8776
all 8777
all 8778
spec 1763 606 3260
spec 8779 2370 8780
spec 8755 2326 8781
spec 8726 59 8782
= 1494 606
imp 8784 89
imp 7973 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
= 7938 17
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 2676 8795
imp 7936 8796
imp 8797 89
imp 8790 8798
imp 8799 89
imp 8800 89
imp 7959 8801
imp 8802 89
imp 8803 89
imp 7958 8804
imp 8805 89
= 59 1366
imp 8807 89
all 8808
imp 8809 89
= 1 810
imp 1041 8811
imp 8810 8812
all 8813
imp 8814 89
imp 8079 8815
imp 8816 89
imp 8034 1579
imp 5979 1579
imp 5804 8053
all 8820
all 8821
imp 8822 5824
imp 8823 89
imp 8824 89
imp 262 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
= 1207 777
imp 8834 89
imp 8833 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
= 8081 127
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 5988 8845
imp 8079 8846
imp 8847 89
imp 8840 8848
imp 8849 89
imp 8850 89
imp 8819 8851
imp 8852 89
imp 8853 89
imp 8818 8854
imp 8855 89
imp 8034 1054
imp 1408 8053
all 8858
all 8859
imp 8860 1428
imp 8861 89
imp 8862 89
imp 262 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 2666
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 8157
imp 8877 89
imp 8878 89
imp 7959 8879
imp 8880 89
imp 8881 89
imp 8857 8882
imp 8883 89
* 1 163
= 8885 8068
imp 8886 89
imp 8683 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
= 8081 163
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8080 8897
imp 8079 8898
imp 8899 89
imp 8892 8900
imp 8901 89
imp 8902 89
imp 8646 8903
imp 8904 89
imp 8905 89
imp 8645 8906
imp 8907 89
imp 8884 8908
imp 8856 8909
imp 2676 8910
imp 5988 8911
imp 8817 8912
imp 8177 2225
imp 6008 2225
imp 2616 8196
all 8916
all 8917
imp 8918 2653
imp 8919 89
imp 8920 89
imp 262 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
= 1494 810
imp 8930 89
imp 8929 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
= 8220 17
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 6017 8941
imp 3162 8942
imp 8943 89
imp 8936 8944
imp 8945 89
imp 8946 89
imp 8915 8947
imp 8948 89
imp 8949 89
imp 8914 8950
imp 8951 89
imp 8177 1579
imp 5804 8196
all 8954
all 8955
imp 8956 5824
imp 8957 89
imp 8958 89
imp 262 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 5982
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 8296
imp 8973 89
imp 8974 89
imp 8819 8975
imp 8976 89
imp 8977 89
imp 8953 8978
imp 8979 89
= 8722 0
imp 8177 8981
imp 8179 8981
+ 1581 1366
= 184 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 8196
all 8989
all 8990
s 2332
* 8992 5
s 8993
= 752 8994
imp 8995 89
all 8996
imp 8997 89
* 1 8994
+ 8999 127
= 17 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8998 9005
imp 9006 89
imp 9007 89
imp 8991 9008
imp 9009 89
imp 9010 89
imp 262 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
= 2369 8211
imp 9020 89
imp 9019 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
= 8220 69
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 8219 9031
imp 3162 9032
imp 9033 89
imp 9026 9034
imp 9035 89
imp 9036 89
imp 8983 9037
imp 9038 89
imp 9039 89
imp 8982 9040
imp 9041 89
imp 8980 9042
imp 8952 9043
imp 5988 9044
imp 6017 9045
imp 3173 9046
all 9047
imp 3178 2611
imp 6562 2611
imp 3588 3195
all 9051
all 9052
imp 9053 6060
imp 9054 89
imp 9055 89
imp 262 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
= 1494 1366
imp 9065 89
imp 9064 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
= 3215 17
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 6585 9076
imp 2806 9077
imp 9078 89
imp 9071 9079
imp 9080 89
imp 9081 89
imp 9050 9082
imp 9083 89
imp 9084 89
imp 9049 9085
imp 9086 89
imp 8361 6011
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 6017 3220
imp 2806 9093
imp 9094 89
imp 9092 9095
imp 9096 89
imp 9097 89
imp 6451 9098
imp 9099 89
imp 9100 89
imp 8347 9101
imp 9102 89
+ 599 17
= 9104 0
imp 3178 9105
imp 8697 9105
+ 2234 777
= 184 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 3195
all 9113
all 9114
+ 1366 599
s 9116
* 9117 5
s 9118
= 752 9119
imp 9120 89
all 9121
imp 9122 89
* 1 9119
+ 9124 127
= 17 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 9123 9130
imp 9131 89
imp 9132 89
imp 9115 9133
imp 9134 89
imp 9135 89
imp 262 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
= 2369 8699
imp 9145 89
imp 9144 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
= 3215 69
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 8707 9156
imp 2806 9157
imp 9158 89
imp 9151 9159
imp 9160 89
imp 9161 89
imp 9107 9162
imp 9163 89
imp 9164 89
imp 9106 9165
imp 9166 89
imp 9103 9167
imp 9087 9168
imp 6017 9169
imp 6585 9170
imp 2817 9171
all 9172
all 9173
= 1366 0
imp 9175 89
imp 9175 1054
= 1494 1581
imp 9178 89
imp 8434 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
= 2864 17
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 9176 9189
imp 2863 9190
imp 9191 89
imp 9184 9192
imp 9193 89
imp 9194 89
imp 9177 9195
imp 9196 89
imp 9197 89
imp 8420 9198
imp 9199 89
imp 5246 6579
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 6585 2869
imp 2863 9206
imp 9207 89
imp 9205 9208
imp 9209 89
imp 9210 89
imp 6563 9211
imp 9212 89
imp 9213 89
imp 5231 9214
imp 9215 89
imp 2822 2327
imp 8727 2327
imp 2336 2840
all 9219
all 9220
imp 9221 2357
imp 9222 89
imp 9223 89
imp 262 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
= 2369 8729
imp 9233 89
imp 9232 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
= 2864 69
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 8737 9244
imp 2863 9245
imp 9246 89
imp 9239 9247
imp 9248 89
imp 9249 89
imp 9218 9250
imp 9251 89
imp 9252 89
imp 9217 9253
imp 9254 89
imp 9216 9255
imp 9200 9256
imp 6585 9257
imp 9176 9258
imp 3384 9259
all 9260
all 9261
all 9262
= 1581 0
imp 9264 89
imp 3389 1054
imp 9264 1054
imp 1408 3406
all 9268
all 9269
imp 9270 1428
imp 9271 89
imp 9272 89
imp 262 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
= 1494 2234
imp 9282 89
imp 9281 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
= 3430 17
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9265 9293
imp 3429 9294
imp 9295 89
imp 9288 9296
imp 9297 89
imp 9298 89
imp 9267 9299
imp 9300 89
imp 9301 89
imp 9266 9302
imp 9303 89
imp 5661 1658
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 8763
imp 9310 89
imp 9311 89
imp 2290 9312
imp 9313 89
imp 9314 89
imp 5647 9315
imp 9316 89
imp 3389 2327
* 1581 142
= 9319 0
imp 9320 2327
imp 2336 3406
all 9322
all 9323
imp 9324 2357
imp 9325 89
imp 9326 89
imp 262 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
* 2234 282
= 2369 9336
imp 9337 89
imp 9335 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9320 89
= 3430 69
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9344 9349
imp 3429 9350
imp 9351 89
imp 9343 9352
imp 9353 89
imp 9354 89
imp 9321 9355
imp 9356 89
imp 9357 89
imp 9318 9358
imp 9359 89
imp 9317 9360
imp 9304 9361
imp 1623 9362
imp 9265 9363
imp 3504 9364
all 9365
all 9366
all 9367
all 9368
imp 5737 2266
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
= 3551 17
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 2226 9379
imp 3550 9380
imp 9381 89
imp 9374 9382
imp 9383 89
imp 9384 89
imp 2233 9385
imp 9386 89
imp 9387 89
imp 5723 9388
imp 9389 89
imp 3509 947
imp 1313 3527
all 9392
all 9393
imp 9394 1482
imp 9395 89
imp 9396 89
imp 262 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 1658
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 5745
imp 9411 89
imp 9412 89
imp 2290 9413
imp 9414 89
imp 9415 89
imp 9391 9416
imp 9417 89
imp 3509 2327
imp 2336 3527
all 9420
all 9421
imp 9422 2357
imp 9423 89
imp 9424 89
imp 262 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 2372
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
= 3551 69
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 2378 9443
imp 3550 9444
imp 9445 89
imp 9438 9446
imp 9447 89
imp 9448 89
imp 2331 9449
imp 9450 89
imp 9451 89
imp 9419 9452
imp 9453 89
imp 9418 9454
imp 9390 9455
imp 1623 9456
imp 2226 9457
imp 3826 9458
all 9459
all 9460
all 9461
all 9462
all 9463
spec 2405 606 3260
spec 9464 599 9465
spec 9369 282 9466
spec 9263 127 9467
spec 9174 17 9468
spec 9048 5 9469
spec 8913 1 9470
mp 8419 9471 3260
mp 2676 9472 3260
mp 2226 9473 3260
mp 8806 9474 3260
mp 8581 9475 3260
mp 8643 8783 9476
spec 8604 142 9477
mp 8100 9478 3260
mp 8584 3260 9479
intro 9480
gen 9481
mp 8583 3260 9482
intro 9483
dne 9484
mp 8553 3260 9485
intro 9486
gen 9487
mp 2450 3260 9488
intro 9489
dne 9490
intro 9491
intro 9492
intro 9493
gen 9494
gen 9495
gen 9496
intro 9497
intro 9498
intro 9499
gen 9500
gen 9501
gen 9502
mp 2495 8552 9503
intro 9504
imp 7891 8644
imp 7893 8644
imp 8651 7910
all 9508
all 9509
imp 9510 8672
imp 9511 89
imp 9512 89
imp 262 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
* 1 436
= 9522 7925
imp 9523 89
imp 9521 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
= 7938 436
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 7937 9534
imp 7936 9535
imp 9536 89
imp 9529 9537
imp 9538 89
imp 9539 89
imp 9507 9540
imp 9541 89
imp 9542 89
imp 9506 9543
imp 9544 89
imp 7973 2266
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 2226 8795
imp 7936 9551
imp 9552 89
imp 9550 9553
imp 9554 89
imp 9555 89
imp 2233 9556
imp 9557 89
imp 9558 89
imp 7958 9559
imp 9560 89
imp 8034 8981
imp 8036 8981
imp 8988 8053
all 9564
all 9565
imp 9566 9008
imp 9567 89
imp 9568 89
imp 262 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
* 1 2005
= 9578 8068
imp 9579 89
imp 9577 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 8081 2005
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 8080 9590
imp 8079 9591
imp 9592 89
imp 9585 9593
imp 9594 89
imp 9595 89
imp 9563 9596
imp 9597 89
imp 9598 89
imp 9562 9599
imp 9600 89
= 247 51
imp 9602 89
all 9603
imp 9604 89
spec 196 51 3260
= 3275 5
imp 9607 89
all 9608
imp 9609 89
= 247 5
imp 9611 89
all 9612
imp 9613 89
imp 9610 9614
imp 3162 9615
imp 123 9614
imp 1039 9617
all 9618
spec 140 246 3260
spec 9619 777 9620
spec 9616 51 9621
mp 8079 3260 3260
intro 9623
intro 9624
mp 8816 3260 9625
intro 9626
dne 9627
mp 8079 9622 9628
mp 8034 9629 3260
mp 9605 9606 9630
intro 9631
dne 9632
intro 9633
mp 9562 3260 9634
= 0 7925
= 319 8068
imp 9637 89
all 9638
imp 9639 89
spec 5517 7925 5518
= 319 606
imp 9642 89
all 9643
imp 9644 89
= 319 777
imp 9646 89
all 9647
imp 9648 89
= 319 810
imp 9650 89
all 9651
imp 9652 89
* 810 5
= 319 9654
imp 9655 89
all 9656
imp 9657 89
imp 332 9658
imp 9653 9659
spec 339 606 3260
spec 9660 599 9661
= 0 606
imp 9663 89
= 2 777
imp 9665 89
all 9666
imp 9667 89
spec 5944 606 5945
spec 112 606 3260
mp 9668 9669 9670
subst 206 0 606 3260 5950
mp 5979 3260 9672
intro 9673
mp 9664 9671 9674
mp 9649 9662 9675
= 0 599
imp 9677 89
= 2 606
imp 9679 89
all 9680
imp 9681 89
spec 5944 599 5945
spec 112 599 3260
mp 9682 9683 9684
subst 206 0 599 3260 5950
mp 2611 3260 9686
intro 9687
mp 9678 9685 9688
mp 9645 9676 9689
mp 9640 9641 9690
= 1 8068
refl 7925
law 9693
subst 9692 7925 0 3260 9694
mp 9636 9691 9695
intro 9696
mp 8036 9697 3260
intro 9698
dne 9699
intro 9700
mp 9563 3260 9701
s 2005
+ 9703 1
= 9704 8658
imp 9705 89
all 9706
imp 9707 89
+ 8663 2005
= 17 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
imp 9716 89
imp 9510 9717
imp 9718 89
imp 9719 89
imp 262 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
* 59 436
= 9729 7925
imp 9730 89
imp 9728 9731
imp 9732 89
spec 9583 59 3260
= 1273 8994
imp 9735 89
all 9736
imp 9737 89
+ 8999 1271
= 17 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9738 9744
imp 9745 89
imp 9746 89
imp 9566 9747
imp 9748 89
imp 9749 89
imp 262 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 8833 9758
imp 770 8196
all 9760
all 9761
imp 9762 864
imp 9763 89
imp 9764 89
imp 262 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
+ 2234 599
= 184 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 8196
all 9779
all 9780
* 599 127
s 9782
+ 9783 1
+ 1366 142
s 9785
* 9786 5
s 9787
= 9784 9788
imp 9789 89
all 9790
imp 9791 89
* 1 9788
+ 9793 9782
= 17 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 9792 9799
imp 9800 89
imp 9801 89
imp 9781 9802
imp 9803 89
imp 9804 89
imp 262 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9773 9813
all 9814
= 649 5810
imp 9816 89
all 9817
imp 9818 89
+ 5815 142
= 17 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9819 9825
imp 9826 89
imp 9827 89
imp 7913 9828
imp 9829 89
imp 9830 89
imp 262 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 770 3195
all 9840
all 9841
imp 9842 864
imp 9843 89
imp 9844 89
imp 262 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
+ 2578 599
= 184 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 3195
all 9859
all 9860
+ 1581 142
s 9862
* 9863 5
s 9864
= 1273 9865
imp 9866 89
all 9867
imp 9868 89
* 1 9865
+ 9870 1271
= 17 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9869 9876
imp 9877 89
imp 9878 89
imp 9861 9879
imp 9880 89
imp 9881 89
imp 262 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9853 9890
all 9891
all 9892
imp 8067 9893
imp 770 2840
all 9895
all 9896
imp 9897 864
imp 9898 89
imp 9899 89
imp 262 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 1267 2840
all 9909
all 9910
imp 9911 1291
imp 9912 89
imp 9913 89
imp 262 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9908 9922
all 9923
all 9924
imp 9773 9925
all 9926
spec 1308 777 3260
spec 9927 282 9928
spec 9894 5 9929
mp 9839 9930 3260
spec 9815 142 9931
spec 9759 1 9932
mp 7973 9933 3260
mp 9728 3260 9934
* 69 2005
= 9936 1
* 5 127
* 9938 1494
* 2128 9938
= 9940 1
* 606 1494
* 777 9938
= 9943 7938
refl 9942
law 9945
subst 9944 1494 599 3260 9946
* 1 9938
= 9940 9948
refl 9939
law 9950
subst 9949 9938 606 3260 9951
subst 9941 9942 7925 9947 9952
* 5 2133
* 1 9954
= 1 9940
* 1 2133
* 5 9957
* 127 142
* 5 9959
* 17 9960
= 9961 1
* 64 2133
* 5 17
* 9964 1
* 5 70
= 9965 9966
spec 86 1 3260
spec 85 5 9968
spec 9967 2133 9969
* 59 2133
* 69 9959
* 1 9959
= 9972 9973
= 70 1494
spec 66 5 3260
spec 9975 1 9976
refl 9971
law 9978
subst 9974 59 64 9977 9979
= 1 9972
* 163 1
* 127 59
= 9982 9983
all 9984
spec 86 5 3260
spec 9985 1 9986
spec 84 2133 9987
subst 9981 9971 9958 9988 9979
subst 9962 9971 9963 9980 9989
subst 9962 9963 9955 9970 9990
* 127 1494
* 5 9992
* 142 9938
* 17 9994
= 9995 70
= 9994 1
* 5 2005
= 9998 59
* 1 142
= 1011 10000
spec 66 127 3260
spec 10001 17 10002
refl 9522
law 10004
subst 9999 436 2133 10003 10005
* 1207 17
* 5 142
* 10008 1
* 5 1011
= 10009 10010
spec 85 127 9968
spec 10011 17 10012
* 341 17
* 1911 127
= 10015 1207
spec 10001 1 10002
refl 10014
law 10018
subst 10016 341 1207 10017 10019
= 1 10015
* 1911 1
* 142 59
= 10022 10023
* 1879 1
* 282 59
= 10025 10026
all 10027
spec 86 127 3260
spec 10028 1 10029
spec 10024 17 10030
subst 10021 10014 9992 10031 10019
subst 9997 10014 10007 10020 10032
subst 9997 10007 9522 10013 10033
subst 9997 9522 9957 10006 10034
refl 9993
law 10036
subst 9996 9992 9957 10035 10037
* 2128 1
* 17 1011
= 10039 10040
spec 9985 127 9986
spec 10041 1494 10042
subst 9941 9993 9958 10038 10043
subst 9941 9958 9955 9991 10044
subst 9956 9939 9955 10045 9951
* 64 436
* 9964 2005
= 10048 9965
refl 10047
law 10050
subst 10049 436 2133 10003 10051
= 9936 9578
refl 9729
law 10054
subst 10053 59 64 9977 10055
subst 9937 10047 9963 10052 10056
subst 9937 9963 9955 9970 10057
subst 9937 9955 9939 10046 10058
subst 9937 9939 7925 9953 10059
mp 9730 9935 10060
intro 10061
mp 9733 9734 10062
intro 10063
mp 9585 3260 10064
= 8081 142
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
= 8220 282
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
= 8220 1879
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 8225 10080
imp 10075 10081
imp 3173 10082
imp 3220 9156
imp 9076 10084
imp 2817 10085
all 10086
spec 2208 777 3260
spec 10087 127 10088
spec 10083 17 10089
mp 8817 10090 3260
= 10000 777
imp 10092 89
imp 8067 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 5988 10070
imp 8079 10099
imp 10100 89
imp 10098 10101
imp 10102 89
imp 10103 89
imp 7339 10104
imp 10105 89
imp 10106 89
imp 8035 10107
imp 10108 89
imp 8177 2611
imp 6008 2611
imp 3588 8196
all 10112
all 10113
imp 10114 6060
imp 10115 89
imp 10116 89
imp 262 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 6011
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 8262
imp 10131 89
imp 10132 89
imp 10111 10133
imp 10134 89
imp 10135 89
imp 10110 10136
imp 10137 89
imp 10138 8261
imp 6562 945
imp 3209 6579
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 8369
imp 10146 89
imp 10147 89
imp 10140 10148
imp 10149 89
imp 10150 89
imp 3179 10151
imp 10152 89
imp 10153 8368
all 10154
imp 2880 2871
all 10156
all 10157
spec 1534 777 3260
spec 10158 606 10159
spec 10155 282 10160
spec 10139 127 10161
mp 10109 10162 3260
mp 8079 10163 9628
mp 5988 10164 3260
mp 10070 10091 10165
imp 2611 1579
= 1207 606
imp 10168 89
imp 8833 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 2676 8845
imp 8079 10175
imp 10176 89
imp 10174 10177
imp 10178 89
imp 10179 89
imp 10167 10180
imp 10181 89
imp 10182 89
imp 8818 10183
imp 10184 89
imp 8929 5982
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 8296
imp 10191 89
imp 10192 89
imp 7339 10193
imp 10194 89
imp 10195 89
imp 8914 10196
imp 10197 89
imp 10198 8295
imp 3209 6011
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 9095
imp 10205 89
imp 10206 89
imp 6009 10207
imp 10208 89
imp 10209 89
imp 3179 10210
imp 10211 89
imp 10212 9094
all 10213
spec 10158 599 10159
spec 10214 142 10215
spec 10199 17 10216
mp 10185 10217 3260
mp 8079 10218 9628
mp 2676 10219 3260
mp 8845 10166 10220
intro 10221
intro 10222
mp 9592 10065 10223
intro 10224
mp 9595 9702 10225
intro 10226
mp 9598 9635 10227
intro 10228
intro 10229
mp 2265 3260 3260
intro 10231
intro 10232
mp 9546 3260 10233
intro 10234
dne 10235
mp 2265 10230 10236
intro 10237
mp 7973 3260 3260
intro 10239
intro 10240
mp 9546 3260 10241
intro 10242
dne 10243
mp 7973 10238 10244
intro 10245
mp 9547 10246 3260
mp 9601 3260 10247
intro 10248
gen 10249
mp 9549 3260 10250
intro 10251
dne 10252
intro 10253
mp 9552 3260 3260
intro 10255
intro 10256
mp 9554 3260 10257
intro 10258
dne 10259
mp 9552 10254 10260
intro 10261
mp 9550 3260 3260
intro 10263
intro 10264
mp 9554 3260 10265
intro 10266
dne 10267
mp 9550 10262 10268
intro 10269
mp 9555 3260 3260
intro 10271
intro 10272
mp 9557 3260 10273
intro 10274
dne 10275
mp 9555 10270 10276
intro 10277
mp 2233 3260 3260
intro 10279
intro 10280
mp 9557 3260 10281
intro 10282
dne 10283
mp 2233 10278 10284
intro 10285
mp 9558 3260 3260
intro 10287
intro 10288
mp 9560 3260 10289
intro 10290
dne 10291
mp 9558 10286 10292
intro 10293
mp 7958 3260 3260
intro 10295
intro 10296
mp 9560 3260 10297
intro 10298
dne 10299
mp 7958 10294 10300
intro 10301
mp 9561 10302 3260
intro 10303
mp 2267 3260 10233
intro 10305
dne 10306
mp 2265 10304 10307
intro 10308
mp 2264 3260 3260
intro 10310
intro 10311
mp 2267 3260 10312
intro 10313
dne 10314
mp 2264 10309 10315
intro 10316
mp 2268 10317 3260
mp 9545 3260 10318
intro 10319
gen 10320
mp 2270 3260 10321
intro 10322
dne 10323
intro 10324
mp 2279 3260 3260
intro 10326
intro 10327
mp 2281 3260 10328
intro 10329
dne 10330
mp 2279 10325 10331
intro 10332
mp 2271 3260 3260
intro 10334
intro 10335
mp 2281 3260 10336
intro 10337
dne 10338
mp 2271 10333 10339
intro 10340
mp 2282 3260 3260
intro 10342
intro 10343
mp 2284 3260 10344
intro 10345
dne 10346
mp 2282 10341 10347
intro 10348
mp 2284 3260 10281
intro 10350
dne 10351
mp 2233 10349 10352
intro 10353
mp 2285 3260 3260
intro 10355
intro 10356
mp 2287 3260 10357
intro 10358
dne 10359
mp 2285 10354 10360
intro 10361
mp 2232 3260 3260
intro 10363
intro 10364
mp 2287 3260 10365
intro 10366
dne 10367
mp 2232 10362 10368
intro 10369
mp 2288 10370 3260
intro 10371
intro 10372
intro 10373
intro 10374
intro 10375
gen 10376
gen 10377
gen 10378
gen 10379
gen 10380
gen 10381
gen 10382
mp 2406 9505 10383
intro 10384
imp 349 1101
imp 1101 349
imp 10387 89
imp 10386 10388
imp 584 2168
all 10390
imp 455 1040
imp 371 10392
all 10393
= 59 161
imp 10395 89
all 10396
imp 10397 89
imp 10398 371
imp 371 10398
imp 10400 89
imp 10399 10401
imp 10402 89
imp 10394 10403
all 10404
spec 2194 5 3260
spec 10405 1 10406
spec 2192 17 10407
= 1 142
imp 1041 10409
imp 455 10410
all 10411
imp 10412 89
imp 1009 10413
mp 10412 3260 3260
intro 10415
intro 10416
mp 10414 3260 10417
intro 10418
dne 10419
spec 10411 1 10420
mp 584 10421 3260
mp 1041 10422 3260
subst 584 1 127 10423 3260
mp 1937 3260 10424
intro 10425
dne 10426
intro 10427
intro 10428
gen 10429
mp 10391 10408 10430
mp 10386 3260 3260
intro 10432
intro 10433
mp 10389 10431 10434
intro 10435
dne 10436
mp 349 10437 3260
mp 1101 3260 10438
intro 10439
intro 10440
intro 10441
intro 10442
gen 10443
gen 10444
gen 10445
mp 2209 10385 10446
intro 10447
imp 2137 371
imp 371 2137
imp 10450 89
imp 10449 10451
= 59 9959
imp 10453 89
all 10454
imp 10455 89
imp 10456 503
imp 503 10456
imp 10458 89
imp 10457 10459
imp 10460 89
imp 10394 10461
imp 10398 584
imp 584 10398
imp 10464 89
imp 10463 10465
imp 10466 89
imp 2170 10467
all 10468
spec 2182 5 3260
spec 10469 17 10470
spec 10462 1 10471
mp 2186 10472 3260
mp 10449 3260 3260
intro 10474
intro 10475
mp 10452 10473 10476
intro 10477
dne 10478
= 341 1207
spec 66 17 3260
spec 10480 5 10481
subst 1131 69 9964 10482 3260
mp 2137 10479 10483
intro 10484
mp 2187 3260 10485
= 1 436
refl 69
law 10488
subst 10487 69 9964 10482 10489
= 70 127
imp 10491 89
all 10492
imp 10493 89
= 70 163
imp 10495 89
all 10496
imp 10497 89
imp 10494 10498
spec 352 1 3260
spec 351 5 10500
spec 10499 17 10501
mp 371 10502 3260
subst 1131 9964 69 10490 10503
intro 10504
mp 2188 10486 10505
intro 10506
intro 10507
gen 10508
gen 10509
gen 10510
mp 2195 10448 10511
intro 10512
* 17 51
spec 53 17 3260
= 59 163
imp 10516 89
all 10517
imp 10518 89
imp 503 1712
imp 371 10520
all 10521
imp 10522 89
imp 2155 10523
imp 10524 89
imp 10525 89
imp 97 10526
imp 10527 89
= 55 127
imp 10529 89
all 10530
imp 10531 89
imp 584 1712
imp 503 10533
all 10534
imp 10535 89
imp 10532 10536
imp 10537 89
imp 10538 89
imp 2155 10539
imp 10540 89
= 59 2005
imp 10542 89
all 10543
imp 10544 89
* 142 51
= 59 10546
imp 10547 89
all 10548
imp 10549 89
imp 10545 10550
imp 10398 10551
imp 10541 10552
= 55 142
imp 10554 89
all 10555
imp 10556 89
imp 455 1712
imp 584 10558
all 10559
imp 10560 89
imp 10557 10561
imp 10562 89
imp 10563 89
imp 10532 10564
imp 10565 89
= 59 10514
imp 10567 89
all 10568
imp 10569 89
imp 2132 10570
imp 2137 10571
imp 10566 10572
all 10573
imp 2113 584
imp 455 10575
all 10576
imp 10577 89
imp 2105 10578
imp 10579 89
imp 10580 89
imp 2109 10581
imp 10582 89
imp 2127 2137
imp 2132 10584
imp 10583 10585
all 10586
all 10587
spec 2144 1 3260
spec 2143 5 10589
spec 10588 51 10590
spec 10574 17 10591
spec 10553 1 10592
spec 2166 1 3260
spec 2165 5 10594
mp 2170 10595 3260
mp 10528 10593 10596
= 1494 70
spec 10517 17 3260
= 1 163
spec 10480 1 10481
refl 70
law 10602
subst 10600 70 1494 10601 10603
mp 10598 10599 10604
intro 10605
mp 10519 10597 10606
mp 2174 10607 3260
subst 1131 10514 17 10515 10608
intro 10609
mp 2175 3260 10610
= 70 142
imp 10612 89
all 10613
imp 10614 89
= 70 1911
imp 10616 89
all 10617
imp 10618 89
imp 10615 10619
spec 351 17 10500
spec 10620 5 10621
mp 503 10622 3260
intro 10623
mp 2176 10611 10624
intro 10625
intro 10626
gen 10627
gen 10628
gen 10629
mp 2183 10513 10630
intro 10631
spec 97 5 3260
mp 2155 3260 10633
spec 97 1 3260
mp 97 3260 10635
spec 2147 1 3260
spec 2146 51 10637
spec 10390 1 3260
mp 503 10639 3260
mp 371 10640 3260
mp 1040 10638 10641
intro 10642
intro 10643
gen 10644
mp 2158 10636 10645
intro 10646
mp 2161 10634 10647
intro 10648
intro 10649
gen 10650
gen 10651
mp 2167 10632 10652
intro 10653
spec 92 5 3260
subst 1101 5 1 3260 10655
intro 10656
gen 10657
gen 10658
mp 2148 10654 10659
intro 10660
= 59 7423
imp 10662 89
all 10663
imp 10664 89
= 59 884
imp 10666 89
all 10667
imp 10668 89
* 142 606
= 59 10670
imp 10671 89
all 10672
imp 10673 89
* 142 599
= 59 10675
imp 10676 89
all 10677
imp 10678 89
imp 10679 371
imp 10674 10680
all 10681
imp 10682 89
imp 10669 10683
imp 10684 89
imp 10685 89
imp 10665 10686
imp 10687 89
imp 10688 89
all 10689
* 282 777
= 59 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 1831
all 10696
imp 10697 89
imp 371 10698
imp 10699 89
imp 10700 89
imp 10674 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
spec 2096 10008 3260
spec 10706 9938 10707
= 70 9959
imp 10709 89
all 10710
imp 10711 89
= 341 884
imp 10713 89
all 10714
imp 10715 89
= 341 7423
imp 10717 89
all 10718
imp 10719 89
mp 10685 3260 3260
intro 10721
intro 10722
mp 10687 3260 10723
intro 10724
dne 10725
mp 10682 3260 3260
intro 10727
intro 10728
mp 10684 10726 10729
intro 10730
dne 10731
spec 10681 17 10732
= 2123 2123
spec 10718 282 3260
refl 2123
law 10736
mp 10734 10735 10737
intro 10738
mp 10720 10733 10739
= 2128 2128
spec 10714 142 3260
refl 2128
law 10743
mp 10741 10742 10744
intro 10745
mp 10716 10740 10746
* 142 282
= 341 10748
imp 10749 89
all 10750
imp 10751 89
= 70 10748
imp 10753 89
all 10754
imp 10755 89
imp 1101 1015
imp 1937 10757
imp 1131 1403
imp 1505 10759
all 10760
spec 1135 17 3260
spec 10761 5 10762
spec 10758 9959 10763
= 341 10675
imp 10765 89
all 10766
imp 10767 89
= 341 10670
imp 10769 89
all 10770
imp 10771 89
* 282 606
= 59 10773
imp 10774 89
all 10775
imp 10776 89
imp 10777 503
imp 10695 10778
= 70 10675
imp 10780 89
all 10781
imp 10782 89
all 10779
imp 10784 89
imp 10783 10785
= 70 10670
imp 10787 89
all 10788
imp 10789 89
imp 10786 89
imp 10791 89
imp 10790 10792
mp 10791 3260 3260
intro 10794
intro 10795
mp 10793 3260 10796
intro 10797
dne 10798
mp 10784 3260 3260
intro 10800
intro 10801
mp 10786 10799 10802
intro 10803
dne 10804
spec 10779 17 10805
mp 10772 10806 3260
mp 10768 10807 3260
mp 345 10764 10808
* 282 599
= 59 10810
imp 10811 89
all 10812
imp 10813 89
* 282 17
* 10815 1
= 10816 1879
imp 10817 89
all 10818
imp 10819 89
imp 1131 10820
* 599 17
* 10822 1
* 599 5
= 10823 10824
imp 10825 89
all 10826
imp 10827 89
imp 1131 10828
all 10829
spec 2100 127 3260
spec 10830 1 10831
spec 10821 142 10832
imp 2499 2113
imp 2217 10834
= 1399 599
imp 10836 89
all 10837
imp 10838 89
all 10835
imp 10840 89
imp 10839 10841
= 1399 606
imp 10843 89
all 10844
imp 10845 89
imp 10842 89
imp 10847 89
imp 10846 10848
mp 10847 3260 3260
intro 10850
intro 10851
mp 10849 3260 10852
intro 10853
dne 10854
mp 10840 3260 3260
intro 10856
intro 10857
mp 10842 10855 10858
intro 10859
dne 10860
spec 10835 1 10861
= 10022 10670
imp 10863 89
all 10864
imp 10865 89
imp 10820 1131
imp 1623 10867
imp 10828 1131
imp 2226 10869
all 10870
spec 1360 127 3260
spec 10871 1 10872
spec 10868 599 10873
mp 1097 10874 3260
= 1 1911
refl 341
law 10877
subst 10876 341 5 3260 10878
mp 10790 3260 3260
intro 10880
intro 10881
mp 10793 3260 10882
intro 10883
dne 10884
subst 10695 5 341 10879 10885
mp 10866 10875 10886
mp 2499 10862 10887
= 10022 10675
imp 10889 89
all 10890
imp 10891 89
spec 10868 282 10873
mp 1097 10893 3260
mp 10783 3260 3260
intro 10895
intro 10896
mp 10786 10799 10897
intro 10898
dne 10899
subst 10777 5 341 10879 10900
mp 10892 10894 10901
mp 2113 10888 10902
mp 455 10833 10903
subst 10814 341 5 3260 10904
mp 10756 10809 10905
mp 10752 3260 10906
intro 10907
gen 10908
mp 1100 10747 10909
intro 10910
dne 10911
mp 10712 3260 10912
intro 10913
gen 10914
mp 10690 10708 10915
intro 10916
dne 10917
mp 2137 3260 10918
intro 10919
= 1 2133
= 1207 0
subst 1042 5 0 3260 5372
spec 49 17 3260
subst 10922 0 5 10923 10924
refl 9964
law 10926
subst 10921 9964 0 10925 10927
spec 102 1 3260
subst 1131 0 9964 10928 10929
mp 2137 3260 10930
intro 10931
mp 2407 10920 10932
intro 10933
dne 10934
intro 10935
intro 10936
intro 10937
gen 10938
gen 10939
gen 10940
gen 10941
gen 10942
mp 2145 10661 10943
intro 10944
* 2005 1
= 10946 161
imp 10947 89
all 10948
imp 10949 89
spec 10948 1 3260
* 2005 5
= 10952 1
* 127 70
* 142 163
= 10955 1011
refl 10954
law 10957
subst 10956 70 5 3260 10958
= 1 10955
= 10955 1
subst 10956 70 1494 10601 10958
subst 10961 9992 9957 10035 10962
subst 10960 10954 9957 10963 10958
* 2133 1
* 9959 5
= 10966 1
* 17 1207
* 127 10008
= 10969 1
* 1494 127
* 9938 1
* 5 341
= 10972 10973
spec 85 17 9968
spec 10974 127 10975
* 70 127
* 163 142
= 10978 10000
refl 10977
law 10980
subst 10979 70 1494 10601 10981
= 1 10978
all 10024
spec 86 17 3260
spec 10984 1 10985
spec 9984 127 10986
subst 10983 10977 10968 10987 10981
subst 10970 10977 10971 10982 10988
subst 10970 10971 9957 10976 10989
* 17 341
* 127 1911
= 10992 341
refl 10991
law 10994
subst 10993 341 1207 10017 10995
* 9959 1
* 127 1011
= 10997 10998
spec 10984 127 10985
spec 10999 1 11000
subst 10967 10991 10968 10996 11001
subst 10967 10968 9957 10990 11002
= 10952 64
refl 1352
law 11005
subst 11004 436 2133 10003 11006
subst 10953 10965 9957 11003 11007
subst 10953 9957 10954 10964 11008
subst 10953 10954 163 10959 11009
mp 1353 10951 11010
intro 11011
mp 10950 3260 11012
intro 11013
gen 11014
mp 1130 3260 11015
intro 11016
dne 11017
intro 11018
gen 11019
gen 11020
gen 11021
mp 2101 10945 11022
intro 11023
= 25 17
imp 11025 89
all 11026
imp 11027 89
= 128 127
imp 11029 89
all 11030
imp 11031 89
imp 455 1831
all 11033
imp 11034 89
imp 371 11035
imp 11036 89
imp 11037 89
imp 584 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11032 11043
= 25 142
imp 11045 89
all 11046
imp 11047 89
imp 11048 2091
all 11049
spec 2094 5 3260
spec 11050 5 11051
spec 11044 1 11052
spec 107 5 3260
mp 11028 11053 11054
gen 11055
gen 11056
mp 2097 11024 11057
intro 11058
= 25 386
imp 11060 89
all 11061
imp 11062 89
imp 11063 2091
all 11064
all 11065
imp 2094 11066
all 11067
= 25 0
imp 11069 89
all 11070
imp 11071 89
imp 11072 2091
all 11073
all 11074
ind 2094
imp 503 1770
all 11077
imp 11078 89
imp 92 11079
imp 11080 89
imp 11081 89
imp 371 11082
imp 11083 89
spec 2089 1 3260
= 70 17
imp 11086 89
all 11087
imp 11088 89
imp 503 503
imp 371 11090
all 11091
imp 11092 89
imp 11089 11093
imp 11094 89
imp 11095 89
imp 1131 11096
imp 11097 89
spec 1768 5 3260
mp 11072 11099 3260
subst 1042 5 0 11100 5372
spec 1778 1 3260
subst 11098 0 5 11101 11102
mp 11084 11085 11103
intro 11104
intro 11105
gen 11106
gen 11107
mp 11075 11076 11108
imp 947 5399
= 1796 17
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 510 11115
imp 11116 89
imp 580 11117
imp 11118 89
imp 11110 11119
imp 11120 89
imp 11121 89
all 11122
spec 1829 1 3260
spec 1828 5 11124
imp 2082 89
all 11126
imp 11127 89
imp 1963 89
all 11129
= 25 282
imp 11131 89
all 11132
imp 11133 89
imp 11134 2091
= 25 599
imp 11136 89
all 11137
imp 11138 89
imp 11139 2091
all 11140
spec 11141 1 3260
spec 11135 17 11142
= 7 648
imp 11144 89
all 11145
imp 11146 89
spec 355 1 3260
spec 354 127 11148
= 128 648
imp 11150 89
all 11151
imp 11152 89
imp 722 201
imp 2062 11154
= 752 17
imp 11156 89
all 11157
imp 11158 89
= 752 5
imp 11160 89
all 11161
imp 11162 89
imp 123 11163
imp 11159 11164
all 11165
spec 140 208 3260
spec 11166 17 11167
spec 11155 386 11168
mp 11118 3260 3260
intro 11170
intro 11171
mp 11120 3260 11172
intro 11173
dne 11174
= 0 17
imp 11176 89
= 2 127
imp 11178 89
all 11179
imp 11180 89
spec 5944 17 5945
spec 112 17 3260
mp 11181 11182 11183
subst 206 0 17 3260 5950
mp 947 3260 11185
intro 11186
mp 11177 11184 11187
mp 580 11175 11188
mp 510 3260 3260
intro 11190
intro 11191
mp 11116 11189 11192
intro 11193
dne 11194
mp 510 11169 11195
mp 11153 11196 3260
mp 11147 11149 11197
mp 451 11143 11198
imp 2113 1947
all 11200
imp 11201 89
imp 584 11202
imp 11203 89
imp 11204 89
imp 455 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
spec 11208 1 3260
= 17 127
imp 1579 11212
+ 1399 127
= 11214 142
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 2004 11219
imp 11220 89
imp 5928 11221
imp 11222 89
imp 11213 11223
imp 11224 89
imp 2113 371
imp 584 11226
all 11227
imp 11228 89
imp 455 11229
imp 11230 89
imp 11231 89
imp 503 11232
imp 11233 89
imp 11234 11207
imp 11225 11235
= 5 142
imp 2225 11237
= 319 599
imp 11239 89
all 11240
imp 11241 89
+ 1624 17
= 11243 282
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 770 11248
imp 11249 89
imp 11242 11250
imp 11251 89
imp 11238 11252
imp 11253 89
imp 2499 371
imp 503 11255
all 11256
imp 11257 89
imp 2113 11258
imp 11259 89
imp 11260 89
imp 371 11261
imp 11262 89
imp 2499 11226
all 11264
imp 11265 89
imp 455 11266
imp 11267 89
imp 11268 89
imp 2113 11269
imp 11270 89
imp 11263 11271
imp 11254 11272
all 11273
imp 2611 2057
+ 2272 17
= 11276 127
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 952 11281
imp 11282 89
imp 9645 11283
imp 11284 89
imp 11275 11285
imp 11286 89
imp 2217 371
imp 503 11288
all 11289
imp 11290 89
imp 2499 11291
imp 11292 89
imp 11293 89
imp 371 11294
imp 11295 89
imp 2217 1840
all 11297
imp 11298 89
imp 503 11299
imp 11300 89
imp 11301 89
imp 2499 11302
imp 11303 89
imp 11296 11304
imp 11287 11305
all 11306
all 11307
spec 2087 127 3260
spec 11308 17 11309
spec 11274 5 11310
spec 11236 1 11311
mp 2074 11312 3260
mp 1963 11313 3260
mp 2082 11211 11314
intro 11315
mp 11210 3260 11316
intro 11317
gen 11318
mp 11130 11199 11319
intro 11320
dne 11321
mp 11128 3260 11322
intro 11323
gen 11324
mp 11123 11125 11325
intro 11326
dne 11327
mp 2091 3260 11328
intro 11329
subst 11098 0 5 10923 11102
mp 11084 11085 11331
intro 11332
mp 2091 3260 11333
intro 11334
mp 2407 11330 11335
intro 11336
dne 11337
intro 11338
gen 11339
gen 11340
intro 11341
gen 11342
mp 11068 11109 11343
mp 2095 11059 11344
intro 11345
imp 455 11226
all 11347
imp 11348 89
imp 455 11349
imp 11350 89
imp 11351 89
imp 584 11352
imp 11353 89
imp 11354 11207
imp 2113 1831
all 11356
imp 11357 89
imp 371 11358
imp 11359 89
imp 11360 89
imp 455 11361
imp 11362 89
imp 503 11226
all 11364
imp 11365 89
imp 455 11366
imp 11367 89
imp 11368 89
imp 371 11369
imp 11370 89
imp 11363 11371
all 11372
spec 1851 17 3260
spec 11373 127 11374
spec 11355 1 11375
+ 142 1399
= 1889 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
+ 142 10824
+ 282 1624
= 11385 11386
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11234 11354
imp 11393 11394
* 606 5
+ 282 11396
+ 127 2272
= 11397 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 455 11255
all 11406
imp 11407 89
imp 2113 11408
imp 11409 89
imp 11410 89
imp 584 11411
imp 11412 89
imp 11413 11263
imp 11405 11414
all 11415
* 777 5
+ 142 11417
+ 127 7938
= 11418 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 584 11288
all 11427
imp 11428 89
imp 2499 11429
imp 11430 89
imp 11431 89
imp 503 11432
imp 11433 89
imp 11434 11296
imp 11426 11435
all 11436
all 11437
spec 1968 127 3260
spec 11438 5 11439
spec 11416 17 11440
spec 11395 1 11441
imp 1579 1794
+ 1399 5
= 11444 142
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 2014 11449
imp 11450 89
imp 5928 11451
imp 11452 89
imp 11443 11453
imp 11454 89
+ 17 10824
= 11456 11386
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11455 11463
imp 945 10409
= 1814 282
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 466 11470
imp 11471 89
imp 328 11472
imp 11473 89
imp 11465 11474
imp 11475 89
+ 599 341
= 1867 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11476 11484
all 11485
spec 2055 17 3260
spec 11486 127 11487
spec 11464 5 11488
mp 2074 11489 3260
mp 11384 11442 11490
mp 1963 11491 3260
mp 1955 11376 11492
intro 11493
intro 11494
gen 11495
gen 11496
gen 11497
gen 11498
mp 2088 11346 11499
intro 11500
imp 947 206
+ 163 1
= 11503 142
imp 11504 89
imp 1973 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 580 11510
imp 11511 89
imp 11502 11512
imp 11513 89
imp 11514 89
all 11515
= 1780 282
imp 11517 89
imp 510 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 328 11523
imp 11524 89
imp 1991 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
spec 1999 17 3260
spec 11530 5 11531
+ 282 1011
= 1912 11533
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
spec 11538 1 3260
+ 5 70
* 17 0
+ 127 11543
= 11542 11544
spec 2047 0 3260
= 1867 1
+ 163 17
= 11548 1
* 127 0
+ 142 11550
= 1 11551
= 11551 1
+ 127 0
add0 127
law 11555
= 11551 143
mul0 17
law 11558
refl 11544
law 11560
subst 11557 11543 0 11559 11561
subst 11553 11554 127 11556 11562
subst 11552 11544 127 11563 11561
= 5 127
imp 947 11565
+ 341 17
= 11567 142
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 827 11572
imp 11573 89
imp 580 11574
imp 11575 89
imp 11566 11576
imp 11577 89
= 162 282
imp 11579 89
imp 2014 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 447 11585
imp 11586 89
imp 1055 11587
imp 11588 89
imp 1054 10409
+ 1011 5
= 11591 282
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 1973 11596
imp 11597 89
imp 447 11598
imp 11599 89
imp 11590 11600
imp 11601 89
imp 11602 11504
imp 11589 11603
= 7 599
imp 11605 89
all 11606
imp 11607 89
+ 10815 1
= 11609 599
imp 11610 89
imp 11608 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 5928 11616
imp 11617 89
imp 1642 11618
imp 11619 89
= 1 282
imp 1579 11621
= 11444 599
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 2014 11627
imp 11628 89
imp 5928 11629
imp 11630 89
imp 11622 11631
imp 11632 89
imp 11633 2016
imp 11620 11634
all 11635
= 1974 606
imp 11637 89
imp 1973 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 580 11643
imp 11644 89
imp 948 11645
imp 11646 89
imp 947 2500
= 1796 606
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 510 11653
imp 11654 89
imp 580 11655
imp 11656 89
imp 11648 11657
imp 11658 89
= 1780 599
imp 11659 11660
imp 11647 11661
all 11662
all 11663
spec 2043 127 3260
spec 11664 17 11665
spec 11636 1 11666
spec 11604 5 11667
mp 11514 11668 3260
mp 11578 11669 3260
subst 11549 127 11544 11564 11670
+ 1494 5
= 1 11548
= 11548 42
refl 1814
law 11675
subst 11674 70 1494 10601 11676
subst 11673 1814 11672 11677 11676
+ 5 1494
= 25 42
spec 15 5 3260
spec 11680 1494 11681
= 1867 25
refl 11542
law 11684
subst 11683 70 1494 10601 11685
subst 11547 11679 11672 11682 11686
subst 11547 11672 1814 11678 11687
subst 11547 1814 11544 11671 11688
mp 11545 11546 11689
intro 11690
mp 2049 11541 11691
intro 11692
mp 11540 3260 11693
intro 11694
gen 11695
mp 11516 11532 11696
intro 11697
dne 11698
intro 11699
gen 11700
gen 11701
gen 11702
mp 2056 11501 11703
intro 11704
+ 2005 1
= 11706 282
imp 11707 89
imp 2014 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 447 11713
imp 11714 89
imp 1466 11715
imp 11716 89
imp 11602 1978
imp 11717 11718
imp 447 11719
imp 11633 2019
imp 11620 11721
imp 5928 11722
all 11723
imp 11660 89
imp 510 11725
imp 11726 89
imp 11659 11727
imp 11647 11728
imp 580 11729
all 11730
all 11731
spec 2037 127 3260
spec 11732 17 11733
spec 11724 5 11734
spec 11720 1 11735
mp 580 11736 11188
mp 1985 11737 3260
mp 1807 11738 3260
mp 1781 3260 3260
intro 11740
intro 11741
mp 1783 11739 11742
intro 11743
dne 11744
mp 1781 3260 11745
intro 11746
= 532 1
mp 1795 3260 3260
intro 11749
intro 11750
mp 1806 3260 11751
intro 11752
dne 11753
mp 947 11754 3260
spec 3 1 3260
= 532 13
= 436 1
* 0 5
spec 49 5 3260
= 436 1494
subst 11761 17 0 3260 10489
subst 11758 11759 0 11760 11762
refl 1780
law 11764
subst 11757 69 0 11763 11765
subst 11748 2 1 11756 11766
subst 11748 1 127 11755 11767
mp 1781 3260 11768
intro 11769
mp 1010 11747 11770
intro 11771
dne 11772
intro 11773
intro 11774
gen 11775
gen 11776
gen 11777
gen 11778
mp 2044 11705 11779
intro 11780
mp 1982 3260 3260
intro 11782
intro 11783
mp 1984 3260 11784
intro 11785
dne 11786
mp 580 11787 3260
= 532 142
imp 11789 89
imp 2062 11790
imp 11791 89
= 2063 282
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 2062 11797
imp 11798 89
imp 2004 11794
imp 11800 89
+ 2329 1
= 11802 599
imp 11803 89
imp 11608 11804
imp 11805 89
imp 2057 89
imp 7851 11807
+ 2005 5
= 11809 282
imp 11810 89
imp 598 11811
imp 11812 89
= 752 599
imp 11814 89
all 11815
imp 11816 89
+ 2329 17
= 11818 599
imp 11819 89
imp 11817 11820
imp 11821 89
+ 1879 1
= 11823 599
imp 11824 89
imp 11608 11825
imp 11826 89
= 142 5
imp 11828 2021
imp 11829 89
imp 11827 11830
imp 11822 11831
= 649 606
imp 11833 89
all 11834
imp 11835 89
+ 2370 127
= 11837 606
imp 11838 89
imp 11836 11839
imp 11840 89
= 7 606
imp 11842 89
all 11843
imp 11844 89
+ 10824 1
= 11846 606
imp 11847 89
imp 11845 11848
imp 11849 89
= 282 5
imp 7851 89
imp 11851 11852
imp 11853 89
imp 11850 11854
imp 11841 11855
all 11856
= 752 777
imp 11858 89
all 11859
imp 11860 89
+ 7925 17
= 11862 777
imp 11863 89
imp 11861 11864
imp 11865 89
= 7 777
imp 11867 89
all 11868
imp 11869 89
+ 11396 1
= 11871 777
imp 11872 89
imp 11870 11873
imp 11874 89
= 599 5
imp 11876 2021
imp 11877 89
imp 11875 11878
imp 11866 11879
all 11880
all 11881
= 752 810
imp 11883 89
all 11884
imp 11885 89
* 777 127
+ 11887 17
= 11888 810
imp 11889 89
imp 11886 11890
imp 11891 89
= 7 810
imp 11893 89
all 11894
imp 11895 89
+ 11417 1
= 11897 810
imp 11898 89
imp 11896 11899
imp 11900 89
imp 11901 2023
imp 11892 11902
all 11903
all 11904
all 11905
= 2006 1366
imp 11907 89
imp 2004 11908
imp 11909 89
= 2015 1366
imp 11911 89
imp 2014 11912
imp 11913 89
imp 11914 2023
imp 11910 11915
all 11916
all 11917
all 11918
all 11919
spec 2030 282 3260
spec 11920 142 11921
spec 11906 127 11922
spec 11882 5 11923
spec 11857 1 11924
spec 11832 17 11925
mp 11813 11926 3260
mp 11801 11927 3260
mp 2057 3260 3260
intro 11929
intro 11930
mp 11808 11928 11931
intro 11932
dne 11933
subst 11806 5 17 11934 3260
intro 11935
mp 2004 3260 3260
mp 11793 11937 3260
intro 11938
mp 11801 11936 11939
mp 2010 3260 11940
intro 11941
gen 11942
mp 11795 3260 11943
intro 11944
dne 11945
intro 11946
mp 11796 3260 3260
intro 11948
intro 11949
mp 11798 3260 11950
intro 11951
dne 11952
mp 11796 11947 11953
intro 11954
mp 2062 3260 3260
intro 11956
intro 11957
mp 11798 3260 11958
intro 11959
dne 11960
mp 2062 11955 11961
intro 11962
imp 1054 11237
imp 447 11799
imp 11965 89
imp 11964 11966
mp 11965 3260 3260
intro 11968
intro 11969
mp 11967 3260 11970
intro 11971
dne 11972
mp 447 11973 3260
mp 11799 11963 11974
intro 11975
mp 1975 3260 3260
intro 11977
intro 11978
mp 1977 3260 11979
intro 11980
dne 11981
mp 1975 11976 11982
intro 11983
mp 1973 3260 3260
intro 11985
intro 11986
mp 1977 3260 11987
intro 11988
dne 11989
mp 1973 11984 11990
intro 11991
mp 1978 11992 3260
mp 11792 3260 11993
intro 11994
gen 11995
mp 1980 11788 11996
intro 11997
dne 11998
intro 11999
intro 12000
intro 12001
gen 12002
gen 12003
gen 12004
gen 12005
mp 2038 11781 12006
intro 12007
= 282 208
imp 12009 89
all 12010
spec 425 142 3260
= 319 386
imp 12013 89
all 12014
imp 12015 89
= 319 648
imp 12017 89
all 12018
imp 12019 89
= 649 5
imp 12021 89
all 12022
imp 12023 89
imp 12024 332
imp 12020 12025
imp 123 332
imp 328 12027
all 12028
spec 140 51 3260
spec 12029 183 12030
spec 12026 142 12031
imp 112 323
spec 190 0 3260
spec 12033 17 12034
mp 11181 12035 11183
mp 12016 12032 12036
intro 11937
intro 12038
mp 2009 3260 12039
intro 12040
dne 12041
mp 2004 12037 12042
mp 5928 12012 12043
= 142 17
imp 1680 89
imp 12045 12046
imp 12047 89
= 649 6
imp 12049 89
all 12050
imp 12051 89
* 208 142
+ 12053 127
= 12054 599
imp 12055 89
imp 12052 12056
imp 12057 89
* 208 17
+ 12059 5
= 12060 599
imp 12061 89
imp 188 12062
imp 12063 89
= 128 282
imp 12065 89
all 12066
imp 12067 89
= 1460 127
imp 12069 89
all 12070
imp 12071 89
= 1573 5
imp 12073 89
all 12074
imp 12075 89
= 8 599
imp 12077 89
all 12078
imp 12079 89
= 282 1
imp 12080 12081
imp 12076 12082
spec 229 142 3260
spec 12083 17 12084
= 752 183
imp 12086 89
all 12087
imp 12088 89
* 6 127
+ 12090 17
= 12091 606
+ 58 142
= 12093 606
imp 12094 451
imp 12092 12095
imp 12089 12096
= 649 386
imp 12098 89
all 12099
imp 12100 89
* 183 5
+ 12102 127
= 12103 777
* 183 1
+ 12105 282
= 12106 777
imp 12107 219
imp 12104 12108
imp 12101 12109
all 12110
= 6822 648
imp 12112 89
all 12113
imp 12114 89
* 386 5
+ 12116 142
= 12117 810
= 674 810
imp 12119 219
imp 12118 12120
imp 12115 12121
all 12122
all 12123
= 656 1366
= 659 1366
imp 12126 219
imp 12125 12127
imp 654 12128
all 12129
all 12130
all 12131
= 656 1581
= 659 1581
imp 12134 219
imp 12133 12135
imp 654 12136
all 12137
all 12138
all 12139
all 12140
spec 668 599 3260
spec 12141 1 12142
spec 12132 5 12143
spec 12124 127 12144
spec 12111 17 12145
spec 12097 142 12146
mp 188 12147 3260
mp 12061 12148 3260
mp 12055 12149 3260
mp 12072 12085 12150
= 6822 183
imp 12152 89
all 12153
imp 12154 89
* 6 282
+ 12156 142
= 12157 606
+ 58 17
= 12159 606
imp 12160 12080
imp 12158 12161
imp 12155 12162
= 2571 386
imp 12164 89
all 12165
imp 12166 89
+ 12102 282
= 12168 777
+ 12105 127
= 12170 777
imp 12171 219
imp 12169 12172
imp 12167 12173
all 12174
= 2565 648
imp 12176 89
all 12177
imp 12178 89
+ 12116 599
= 12180 810
imp 12181 12120
imp 12179 12182
all 12183
all 12184
spec 12132 127 12143
spec 12185 5 12186
spec 12175 142 12187
spec 12163 17 12188
mp 12052 12189 3260
mp 12055 12190 3260
mp 12061 12191 3260
mp 12068 12151 12192
mp 12045 3260 12193
+ 12053 5
= 12054 12195
+ 1 142
= 12197 42
imp 12198 12045
+ 1 282
= 12200 13
imp 12201 11851
all 12202
spec 46 127 3260
spec 12203 5 12204
spec 12199 12053 12205
= 12157 1
= 606 1
= 12091 12159
refl 142
law 12210
subst 11621 142 17 12193 12211
refl 12060
law 12213
subst 12209 17 142 12212 12214
= 1 12091
subst 12216 12060 599 3260 12214
subst 12208 12060 12195 12215 12217
subst 12207 599 12195 12218 3260
mp 12196 12206 12219
mp 1680 12194 12220
intro 12221
intro 12222
mp 12061 3260 3260
intro 12224
intro 12225
mp 12063 3260 12226
intro 12227
dne 12228
mp 12061 12223 12229
intro 12230
mp 188 3260 3260
intro 12232
intro 12233
mp 12063 3260 12234
intro 12235
dne 12236
mp 188 12231 12237
intro 12238
+ 1207 17
= 12240 606
imp 12241 89
imp 11163 12242
imp 12243 89
subst 12244 282 208 3260 3260
mp 12064 12239 12245
intro 12246
mp 12055 3260 3260
intro 12248
intro 12249
mp 12057 3260 12250
intro 12251
dne 12252
mp 12055 12247 12253
intro 12254
mp 12052 3260 3260
intro 12256
intro 12257
mp 12057 3260 12258
intro 12259
dne 12260
mp 12052 12255 12261
intro 12262
= 6822 5
imp 12264 89
all 12265
imp 12266 89
* 1 282
+ 12268 142
= 12269 606
imp 12270 89
imp 12267 12271
imp 12272 89
subst 12273 282 208 3260 3260
mp 12058 12263 12274
mp 12048 3260 12275
intro 12276
gen 12277
mp 12011 12044 12278
intro 12279
dne 12280
intro 12281
intro 12282
gen 12283
gen 12284
gen 12285
gen 12286
gen 12287
gen 12288
mp 2031 12008 12289
intro 12290
= 1780 142
imp 12292 89
imp 510 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 332 12301
spec 1792 5 3260
spec 12302 1 12303
spec 5944 1 5945
spec 112 1 3260
mp 112 12305 12306
subst 206 0 1 3260 5950
mp 206 3260 12308
intro 12309
mp 5516 12307 12310
mp 332 12304 12311
imp 11516 89
imp 1054 206
imp 2019 89
all 12315
imp 12316 89
imp 447 12317
imp 12318 89
imp 12314 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
spec 12322 5 3260
imp 1978 11717
imp 2019 11620
all 12327
imp 11727 11647
all 12329
all 12330
spec 1989 127 3260
spec 12331 17 12332
spec 12328 5 12333
spec 12326 1 12334
mp 1784 12335 3260
mp 1985 12325 12336
intro 12337
mp 12324 3260 12338
intro 12339
gen 12340
mp 1786 3260 12341
intro 12342
dne 12343
mp 12313 3260 12344
intro 12345
gen 12346
mp 1789 12312 12347
intro 12348
dne 12349
mp 1998 3260 12350
intro 12351
imp 206 1543
* 5 0
+ 12354 1
= 12355 17
imp 12356 89
imp 466 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 332 12362
imp 12363 89
imp 12353 12364
imp 12365 89
spec 1996 0 3260
intro 5950
mp 12353 3260 12368
spec 5517 1 5518
mp 332 12370 3260
subst 5399 1 0 3260 5468
mp 5515 12371 12372
intro 12373
dne 12374
intro 12375
mp 12363 12369 12376
intro 12377
mp 12366 12367 12378
intro 12379
mp 1998 3260 12380
intro 12381
mp 207 12352 12382
intro 12383
dne 12384
gen 12385
gen 12386
mp 2000 12291 12387
intro 12388
spec 5517 17 5518
= 319 183
imp 12391 89
all 12392
imp 12393 89
imp 201 332
imp 12394 12395
spec 12029 208 12030
spec 12396 17 12397
spec 12033 1 12034
mp 112 12399 12306
mp 323 12398 12400
mp 1783 3260 11192
intro 12402
dne 12403
mp 510 12401 12404
mp 580 12390 12405
refl 17
law 12407
subst 1794 17 0 3260 12408
mp 11176 12406 12409
intro 12410
dne 12411
intro 12412
mp 948 3260 12413
spec 1979 1 3260
mp 1784 12415 3260
intro 12416
intro 12417
mp 1982 12414 12418
intro 12419
intro 12420
gen 12421
gen 12422
gen 12423
gen 12424
mp 1990 12389 12425
intro 12426
+ 127 69
+ 0 70
= 12428 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
spec 1877 1 3260
spec 1876 5 12437
+ 142 69
= 12439 12429
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
+ 142 70
= 12428 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
+ 142 163
+ 282 341
= 12455 12456
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
+ 282 163
+ 17 341
= 12464 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
= 12455 12465
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12472 12479
imp 12463 12480
+ 282 1911
= 12482 1922
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
= 12482 1913
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 1920 12496
imp 12489 12497
all 12498
spec 1909 1 3260
spec 1908 5 12500
spec 12499 17 12501
spec 12481 0 12502
+ 127 70
= 12439 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
= 1867 12456
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12472 12518
spec 1932 1 3260
spec 1931 17 12520
spec 12519 5 12521
= 70 282
imp 12523 89
all 12524
imp 12525 89
+ 282 10824
+ 17 1624
= 12527 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 12472
imp 12526 12536
= 341 599
imp 12538 89
all 12539
imp 12540 89
+ 127 11396
+ 17 2272
= 12542 12543
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 1920
imp 12541 12551
all 12552
spec 1942 1 3260
spec 1941 127 12554
spec 12553 17 12555
spec 12537 5 12556
mp 1952 3260 3260
intro 12558
intro 12559
mp 1954 3260 12560
intro 12561
dne 12562
mp 584 3260 3260
intro 12564
intro 12565
mp 1951 12563 12566
intro 12567
dne 12568
mp 584 12557 12569
mp 1888 12570 3260
mp 12511 12522 12571
mp 12454 12503 12572
spec 1945 1 3260
spec 1944 17 12574
mp 503 3260 3260
intro 12576
intro 12577
mp 1954 3260 12578
intro 12579
dne 12580
mp 503 12575 12581
mp 12446 12573 12582
mp 12436 12438 12583
mp 371 3260 12584
mp 584 3260 12569
imp 2113 503
imp 455 12587
all 12588
imp 12589 89
imp 12526 12590
imp 12591 89
imp 12592 89
imp 10615 12593
mp 12592 3260 3260
intro 12595
intro 12596
mp 12594 3260 12597
intro 12598
dne 12599
mp 12589 3260 3260
intro 12601
intro 12602
mp 12591 12600 12603
intro 12604
dne 12605
spec 12588 1 12606
+ 282 69
= 12608 12429
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
spec 1876 127 12437
= 12608 12447
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
+ 599 163
= 12624 12456
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
= 12624 12465
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12472 12638
imp 12631 12639
+ 606 1911
= 12641 1922
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
= 12641 1913
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 1920 12655
imp 12648 12656
all 12657
spec 1908 127 12500
spec 12658 17 12659
spec 12640 0 12660
+ 282 70
= 12439 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
spec 12519 127 12521
= 70 599
imp 12671 89
all 12672
imp 12673 89
= 11397 12543
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 12472
imp 12674 12682
= 341 606
imp 12684 89
all 12685
imp 12686 89
+ 127 11417
+ 17 7938
= 12688 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 1920
imp 12687 12697
all 12698
spec 1941 142 12554
spec 12699 17 12700
spec 12683 127 12701
mp 455 12702 3260
+ 142 1624
= 12527 12704
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
+ 599 11396
= 12712 12543
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
+ 17 11396
+ 599 2272
= 12720 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 12719 12728
+ 17 11417
= 12730 11419
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12696 12737
all 12738
spec 1932 142 3260
spec 12739 127 12740
spec 12729 17 12741
mp 12711 12742 3260
mp 11393 12703 12743
mp 12669 12670 12744
mp 12623 12661 12745
mp 503 12575 3260
mp 12446 12746 12747
mp 12615 12616 12748
mp 584 12607 12749
mp 455 12750 3260
intro 12751
intro 12752
gen 12753
mp 1957 12586 12754
intro 12755
mp 1960 12585 12756
intro 12757
intro 12758
intro 12759
gen 12760
gen 12761
gen 12762
gen 12763
mp 1969 12427 12764
intro 12765
+ 0 1011
= 1912 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
+ 17 11550
= 12775 1868
imp 12776 89
all 12777
imp 12778 89
spec 12772 0 3260
+ 5 11543
= 12781 12429
spec 12777 1 3260
= 12775 1
= 163 1
+ 0 163
= 1 12786
= 12786 1
+ 0 1494
spec 3 1494 3260
= 12786 2
refl 12429
law 12792
subst 12791 70 1494 10601 12793
subst 12788 12789 1494 12790 12794
subst 12787 12429 1494 12795 12793
subst 12785 1494 12429 12796 10601
subst 10600 70 5 3260 10603
subst 2020 70 12429 12797 12798
+ 5 0
add0 5
law 12801
= 12775 25
refl 12781
law 12804
subst 12803 11543 0 11559 12805
subst 12784 12800 5 12802 12806
subst 12784 5 12429 12799 12807
mp 12782 12783 12808
intro 12809
mp 12779 12780 12810
intro 12811
mp 12774 3260 12812
intro 12813
gen 12814
mp 1130 3260 12815
intro 12816
dne 12817
intro 12818
gen 12819
gen 12820
mp 1946 12766 12821
intro 12822
+ 127 1624
= 11385 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
+ 142 2272
= 11397 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
+ 599 11417
+ 282 7938
= 12840 12841
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
* 606 436
+ 282 12849
= 12850 12832
imp 12851 89
all 12852
imp 12853 89
spec 12846 69 3260
* 599 69
+ 142 12856
* 599 70
+ 127 12858
= 12857 12859
spec 12852 70 3260
= 12850 1
* 10822 5
+ 142 12863
* 606 127
* 12865 17
+ 282 12866
= 12867 1
+ 282 10822
= 12869 1
= 11385 1
+ 127 10823
* 12865 5
+ 142 12873
= 12874 1
* 17 599
* 1 12876
+ 12877 127
* 606 163
+ 142 12879
= 1 12880
= 12880 1
+ 127 12877
= 143 12197
spec 15 127 3260
spec 12884 12877 12885
= 12880 143
= 12879 1
* 599 1494
* 606 9938
= 12890 1
* 1 10822
* 5 12865
= 12893 59
* 1 606
= 2272 12895
spec 66 599 3260
spec 12896 17 12897
refl 12892
law 12899
subst 12894 10822 12876 12898 12900
* 1 599
* 12902 17
* 845 1
* 5 2272
= 12904 12905
spec 85 599 9968
spec 12906 17 12907
* 1624 17
* 11396 127
= 12910 1207
spec 12896 1 12897
refl 12909
law 12913
subst 12911 1624 12902 12912 12914
= 1 12910
* 11396 1
* 606 59
= 12917 12918
* 11417 1
* 777 59
= 12920 12921
all 12922
spec 86 599 3260
spec 12923 1 12924
spec 12919 17 12925
subst 12916 12909 12889 12926 12914
subst 12891 12909 12903 12915 12927
subst 12891 12903 12892 12908 12928
subst 12891 12892 12877 12901 12929
= 12879 2272
refl 12858
law 12932
subst 12931 70 1494 10601 12933
subst 12888 12889 12877 12930 12934
refl 12859
law 12936
subst 12887 12858 12877 12935 12937
subst 12882 12883 12878 12886 12938
subst 12881 12859 12878 12939 12937
= 12874 143
= 12873 1
* 12876 1
* 127 606
* 12944 5
= 12945 1
* 17 12902
* 127 845
= 12948 1
* 1494 599
spec 10974 599 10975
* 70 599
* 163 606
= 12953 12895
refl 12952
law 12955
subst 12954 70 1494 10601 12956
= 1 12953
spec 9984 599 10986
subst 12958 12952 12947 12959 12956
subst 12949 12952 12950 12957 12960
subst 12949 12950 12877 12951 12961
* 17 1624
* 127 11396
= 12964 341
refl 12963
law 12966
subst 12965 1624 12902 12912 12967
* 12944 1
* 127 2272
= 12969 12970
spec 10984 599 10985
spec 12971 1 12972
subst 12946 12963 12947 12968 12973
subst 12946 12947 12877 12962 12974
= 12873 64
refl 10823
law 12977
subst 12976 10822 12876 12898 12978
subst 12942 12943 12877 12975 12979
refl 12872
law 12981
subst 12941 10823 12877 12980 12982
subst 12875 12883 12878 12886 12983
subst 12875 12878 12859 12940 12984
+ 142 64
= 11385 12986
= 1 12865
refl 10822
law 12989
subst 12988 10822 282 3260 12990
refl 1881
law 12992
subst 12987 282 10822 12991 12993
subst 12871 12872 12859 12985 12994
subst 12870 1881 12859 12995 3260
+ 282 1494
= 12867 12997
refl 12864
law 12999
subst 12998 10822 282 3260 13000
subst 12868 1880 12859 12996 13001
* 5 12876
+ 13003 142
= 1 12867
+ 142 13003
= 1460 12200
spec 15 142 3260
spec 13007 13003 13008
= 12867 1460
= 12866 1
* 12876 5
* 12944 17
= 13013 1
* 17 1137
* 17 606
* 127 13016
= 13017 1
* 9964 599
= 10965 10991
spec 9985 17 9986
spec 13020 599 13021
* 69 599
* 436 606
= 13024 12895
refl 13023
law 13026
subst 13025 69 9964 10482 13027
= 1 13024
= 1352 10954
spec 10984 5 10985
spec 13030 599 13031
subst 13029 13023 13015 13032 13027
subst 13018 13023 13019 13028 13033
subst 13018 13019 13003 13022 13034
* 17 10824
* 606 17
* 127 13037
= 13038 341
spec 12896 5 12897
refl 13036
law 13041
subst 13039 10824 1137 13040 13042
spec 12971 5 12972
subst 13014 13036 13015 13043 13044
subst 13014 13015 13003 13035 13045
= 12866 1494
refl 12863
law 13048
subst 13047 10822 12876 12898 13049
subst 13011 13012 13003 13046 13050
subst 13010 12863 13003 13051 13000
subst 12868 13006 13004 13009 13052
subst 13005 12864 13004 13053 13000
= 12850 1460
= 12849 1
* 599 9964
* 606 2133
= 13058 1
* 5 10822
* 17 12865
= 13061 70
refl 13060
law 13063
subst 13062 10822 12876 12898 13064
* 1137 17
* 13016 1
* 17 2272
= 13067 13068
spec 9985 599 9986
spec 13069 17 13070
* 10824 17
* 13037 127
= 13073 1207
refl 13072
law 13075
subst 13074 10824 1137 13040 13076
= 1 13073
* 13037 1
* 606 70
= 13079 13080
spec 12923 5 12924
spec 13081 17 13082
subst 13078 13072 13057 13083 13076
subst 13059 13072 13066 13077 13084
subst 13059 13066 13060 13071 13085
subst 13059 13060 13003 13065 13086
= 12849 2272
refl 12856
law 13089
subst 13088 69 9964 10482 13090
subst 13056 13057 13003 13087 13091
refl 12857
law 13093
subst 13055 12856 13003 13092 13094
subst 12862 13006 13004 13009 13095
subst 12862 13004 12864 13054 13096
subst 12862 12864 12859 13002 13097
mp 12860 12861 13098
intro 13099
mp 12854 12855 13100
intro 13101
mp 12848 3260 13102
intro 13103
gen 13104
mp 1884 3260 13105
intro 13106
dne 13107
mp 12839 3260 13108
intro 13109
gen 13110
mp 1887 3260 13111
intro 13112
dne 13113
mp 12831 3260 13114
intro 13115
gen 13116
mp 1936 3260 13117
intro 13118
dne 13119
intro 13120
intro 13121
gen 13122
gen 13123
gen 13124
gen 13125
mp 1943 12823 13126
intro 13127
spec 11391 1 3260
= 1913 1912
spec 11379 5 3260
+ 142 10815
= 1 13132
refl 1912
law 13134
subst 13133 1912 1913 3260 13135
mp 13130 13131 13136
intro 13137
mp 11381 13129 13138
intro 13139
mp 11393 3260 13140
intro 13141
gen 13142
mp 1916 3260 13143
intro 13144
dne 13145
mp 11384 3260 13146
intro 13147
gen 13148
mp 1919 3260 13149
intro 13150
dne 13151
intro 13152
gen 13153
gen 13154
gen 13155
mp 1933 13128 13156
intro 13157
= 12527 12824
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
= 12712 12832
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
+ 606 11417
= 13173 12841
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
+ 777 9654
+ 599 8081
= 13181 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
* 777 148
+ 606 13190
= 13191 12841
imp 13192 89
all 13193
imp 13194 89
spec 13187 150 3260
* 606 150
+ 599 13197
* 606 25
+ 142 13199
= 13198 13200
spec 13193 25 3260
= 13191 1
+ 599 12865
+ 13204 11396
* 777 142
+ 606 13206
* 777 17
+ 13207 13208
= 13209 1
+ 282 13037
+ 13211 11396
+ 599 11887
+ 13213 13208
= 13214 1
+ 11397 13037
+ 599 13208
+ 13217 11887
= 13218 1
+ 12832 13037
+ 282 11417
+ 13221 11887
= 13222 1
+ 13016 142
+ 12895 13224
* 777 150
+ 282 13226
= 1 13227
= 13227 1
+ 12895 13016
+ 142 13230
* 127 777
+ 1056 13232
+ 282 13233
= 13234 1
+ 142 13016
+ 12895 13236
+ 282 13232
+ 1056 13238
+ 1056 1
= 13239 13240
spec 13007 13016 13008
refl 13237
law 13243
subst 13241 13236 13224 13242 13244
+ 282 13240
+ 1056 1460
= 13246 13247
+ 599 8
+ 5 1573
= 13249 13250
all 13251
spec 34 142 3260
spec 13252 12895 13253
spec 13248 13016 13254
subst 13235 13237 13225 13245 13255
= 13227 1460
= 13226 1
* 606 42
* 777 7213
= 13260 1
+ 2272 13037
+ 11417 11887
= 13263 1
+ 12895 13037
+ 1056 11887
= 13266 13240
* 1 777
= 7938 13268
spec 66 606 3260
spec 13269 17 13270
refl 13265
law 13272
subst 13267 13037 13016 13271 13273
+ 1 11887
= 13263 13275
spec 13269 1 13270
refl 13262
law 13278
subst 13276 2272 12895 13277 13279
subst 13264 13265 13230 13274 13280
* 777 8
+ 11417 7938
= 13282 13283
* 810 8
+ 9654 8081
= 13285 13286
all 13287
spec 74 606 3260
spec 13288 1 13289
spec 13284 17 13290
subst 13261 13262 13230 13281 13291
= 13226 7938
+ 1 127
= 128 13294
spec 15 17 3260
spec 13295 1 13296
refl 13199
law 13298
subst 13293 25 42 13297 13299
subst 13258 13259 13230 13292 13300
refl 13200
law 13302
subst 13257 13199 13230 13301 13303
subst 13229 13231 13225 13256 13304
subst 13228 13200 13225 13305 13303
+ 12895 142
+ 13307 13016
+ 1056 282
+ 13309 13232
= 13310 1
+ 13309 1
= 13312 13247
* 17 810
+ 13314 5
+ 13315 1
+ 13314 8
= 13316 13317
all 13318
spec 23 12895 3260
spec 13319 142 13320
spec 13313 13016 13321
subst 13311 13237 13225 13245 13322
+ 13307 13037
+ 13309 11887
= 13325 13312
refl 13324
law 13327
subst 13326 13037 13016 13271 13328
= 13222 13275
= 13221 1
+ 142 12895
spec 13007 12895 13008
= 13221 1460
refl 12832
law 13335
subst 13334 2272 12895 13277 13336
subst 13331 13332 13307 13333 13337
refl 13220
law 13339
subst 13330 12832 13307 13338 13340
subst 13223 13324 13308 13329 13341
subst 13223 13308 13225 13323 13342
subst 13223 13225 13200 13306 13343
= 13218 13275
refl 13216
law 13346
subst 13345 11397 12832 3260 13347
subst 13219 13220 13200 13344 13348
+ 13016 282
+ 845 13350
= 1 13218
+ 845 282
+ 13353 13016
* 17 777
+ 13355 599
+ 13356 13232
= 13357 1
+ 282 13016
+ 845 13359
+ 599 13232
+ 13355 13361
+ 13355 1
= 13362 13363
+ 1 599
= 1573 13365
spec 15 282 3260
spec 13366 13016 13367
refl 13360
law 13369
subst 13364 13359 13350 13368 13370
+ 13356 1
+ 13355 1573
= 13372 13373
* 127 810
+ 13375 5
+ 13376 1
+ 13375 8
= 13377 13378
all 13379
spec 23 845 3260
spec 13380 282 13381
spec 13374 13016 13382
subst 13358 13360 13351 13371 13383
+ 13353 13037
+ 13356 11887
= 13386 13372
refl 13385
law 13388
subst 13387 13037 13016 13271 13389
= 13217 1
+ 282 845
spec 13366 845 13367
= 13217 1573
spec 13269 5 13270
refl 11397
law 13396
subst 13394 11396 845 13395 13397
subst 13391 13392 13353 13393 13398
subst 13345 11397 13353 13399 13347
subst 13219 13385 13354 13390 13400
subst 13219 13354 13351 13384 13401
subst 13352 13216 13351 13402 13347
+ 13350 845
+ 13232 599
+ 13405 13355
= 13406 1
+ 13016 13353
+ 13232 13363
+ 13232 1
+ 13355 13410
= 13409 13411
* 142 810
+ 13413 8
+ 13413 1
+ 5 13415
= 13414 13416
all 13417
spec 34 13016 3260
spec 13418 845 13419
spec 13412 282 13420
+ 13016 13392
+ 599 13355
+ 13232 13423
= 13424 13410
refl 13422
law 13426
subst 13425 13392 13353 13393 13427
+ 13405 1
+ 13232 1573
= 13429 13430
+ 13413 5
+ 13432 1
= 13433 13414
all 13434
spec 23 13016 3260
spec 13435 282 13436
spec 13431 845 13437
subst 13407 13422 13408 13428 13438
subst 13407 13408 13351 13421 13439
+ 13350 11396
+ 13405 13208
= 13442 13429
refl 13441
law 13444
subst 13443 11396 845 13395 13445
+ 1 13208
= 13214 13447
= 13213 1
= 13213 1573
refl 13211
law 13451
subst 13450 13037 13016 13271 13452
subst 13449 13359 13350 13368 13453
refl 13212
law 13455
subst 13448 13211 13350 13454 13456
subst 13215 13441 13404 13446 13457
subst 13215 13404 13351 13440 13458
subst 13215 13351 13216 13403 13459
subst 13215 13216 13200 13349 13460
= 13209 13447
refl 13205
law 13463
subst 13462 13204 13211 3260 13464
subst 13210 13212 13200 13461 13465
+ 12944 599
+ 845 13467
= 1 13209
+ 13467 845
* 142 777
+ 13471 606
+ 13472 13355
= 13473 1
+ 845 599
+ 12944 13475
+ 13471 13363
+ 13471 1
+ 13355 13478
= 13477 13479
* 282 810
+ 13481 8
+ 13481 1
+ 5 13483
= 13482 13484
all 13485
spec 34 12944 3260
spec 13486 845 13487
spec 13480 599 13488
+ 599 845
+ 12944 13490
+ 606 13355
+ 13471 13492
= 13493 13478
+ 1 606
= 2227 13495
spec 15 599 3260
spec 13496 845 13497
refl 13491
law 13499
subst 13494 13490 13475 13498 13500
+ 13472 1
+ 13471 2227
= 13502 13503
+ 13481 5
+ 13505 1
= 13506 13482
all 13507
spec 23 12944 3260
spec 13508 599 13509
spec 13504 845 13510
subst 13474 13491 13476 13501 13511
subst 13474 13476 13468 13489 13512
+ 13467 11396
+ 13472 13208
= 13515 13502
refl 13514
law 13517
subst 13516 11396 845 13395 13518
= 13207 1
+ 599 12944
spec 13496 12944 13497
= 13207 2227
spec 13269 127 13270
refl 13204
law 13525
subst 13523 12865 12944 13524 13526
subst 13520 13521 13467 13522 13527
subst 13462 13204 13467 13528 13464
subst 13210 13514 13470 13519 13529
subst 13210 13470 13468 13513 13530
subst 13469 13205 13468 13531 13464
+ 845 12944
+ 599 13533
+ 13355 13471
+ 606 13535
= 13536 1
+ 845 13521
+ 606 13471
+ 13355 13539
= 13540 13363
refl 13538
law 13542
subst 13541 13521 13467 13522 13543
+ 606 13363
+ 13355 2227
= 13545 13546
+ 777 8
+ 5 7688
= 13548 13549
all 13550
spec 34 599 3260
spec 13551 845 13552
spec 13547 12944 13553
subst 13537 13538 13468 13544 13554
= 13191 2227
= 13190 1
* 606 7213
+ 17 142
* 777 13559
= 13560 1
+ 11396 12865
+ 13208 13206
= 13563 1
+ 845 12865
+ 13355 13206
= 13566 13363
refl 13565
law 13568
subst 13567 12865 12944 13524 13569
+ 1 13206
= 13563 13571
refl 13562
law 13573
subst 13572 11396 845 13395 13574
subst 13564 13565 13533 13570 13575
* 777 25
+ 13208 7938
= 13577 13578
spec 13288 5 13289
spec 13579 127 13580
subst 13561 13562 13533 13576 13581
= 13190 7938
spec 12884 5 12885
refl 13197
law 13585
subst 13583 150 7213 13584 13586
subst 13557 13558 13533 13582 13587
refl 13198
law 13589
subst 13556 13197 13533 13588 13590
subst 13203 13534 13468 13555 13591
subst 13203 13468 13205 13532 13592
subst 13203 13205 13200 13466 13593
mp 13201 13202 13594
intro 13595
mp 13195 13196 13596
intro 13597
mp 13189 3260 13598
intro 13599
gen 13600
mp 12835 3260 13601
intro 13602
dne 13603
mp 13180 3260 13604
intro 13605
gen 13606
mp 12838 3260 13607
intro 13608
dne 13609
mp 13172 3260 13610
intro 13611
gen 13612
mp 1884 3260 13613
intro 13614
dne 13615
mp 13165 3260 13616
intro 13617
gen 13618
mp 1887 3260 13619
intro 13620
dne 13621
intro 13622
intro 13623
gen 13624
gen 13625
gen 13626
gen 13627
mp 1910 13158 13628
intro 13629
+ 127 161
= 1011 13631
imp 13632 89
all 13633
imp 13634 89
= 1011 161
imp 13636 89
all 13637
imp 13638 89
+ 142 5
= 1399 13640
imp 13641 89
all 13642
imp 13643 89
= 1399 142
imp 13645 89
all 13646
imp 13647 89
imp 13644 13648
imp 1403 13649
= 1624 18
imp 13651 89
all 13652
imp 13653 89
= 1624 17
imp 13655 89
all 13656
imp 13657 89
imp 13654 13658
imp 1667 13659
all 13660
spec 1865 127 3260
spec 13661 17 13662
spec 13650 163 13663
= 163 163
spec 13637 5 3260
mp 13665 13666 5973
intro 13667
mp 13639 13664 13668
= 341 1867
spec 13633 1 3260
= 1911 1
= 1 13631
refl 1867
law 13674
subst 13673 1867 1868 3260 13675
+ 0 1911
= 1 13677
= 13677 1
+ 0 1207
spec 3 1207 3260
= 13677 2
refl 1868
law 13683
subst 13682 341 1207 10017 13684
subst 13679 13680 1207 13681 13685
subst 13678 1868 1207 13686 13684
subst 13672 1207 1868 13687 10017
subst 13672 1868 1867 13676 13688
mp 13670 13671 13689
intro 13690
mp 13635 13669 13691
mp 1937 3260 13692
intro 13693
gen 13694
mp 1871 3260 13695
intro 13696
dne 13697
mp 345 3260 13698
intro 13699
gen 13700
mp 1874 3260 13701
intro 13702
dne 13703
intro 13704
gen 13705
gen 13706
mp 1878 13630 13707
intro 13708
= 341 7082
imp 13710 89
all 13711
imp 13712 89
= 1011 17
imp 13714 89
all 13715
imp 13716 89
= 1011 18
imp 13718 89
all 13719
imp 13720 89
imp 13721 1015
imp 13717 13722
= 1399 18
imp 13724 89
all 13725
imp 13726 89
imp 13727 1403
imp 1505 13728
all 13729
spec 1860 17 3260
spec 13730 1 13731
spec 13723 5 13732
mp 1101 13733 3260
spec 11680 1 11681
subst 1015 8 13 13735 3260
mp 13713 13734 13736
intro 13737
intro 13738
gen 13739
gen 13740
gen 13741
mp 1866 13709 13742
intro 13743
= 1011 2326
imp 13745 89
all 13746
= 1399 127
imp 13748 89
all 13749
imp 13750 89
+ 8602 1
= 13752 142
imp 13753 89
all 13754
imp 13755 89
spec 102 142 3260
subst 1667 0 17 12409 13757
intro 13758
= 128 0
imp 13760 89
all 13761
imp 13762 89
spec 1768 17 3260
+ 127 142
+ 13765 1
+ 0 142
= 13766 13767
imp 13768 89
all 13769
imp 13770 89
+ 13640 1
+ 0 5
= 13772 13773
imp 13774 89
all 13775
imp 13776 89
= 143 0
imp 13778 89
all 13779
imp 13780 89
imp 13777 13781
+ 562 1
= 13783 18
imp 13784 89
all 13785
imp 13786 89
= 1460 17
imp 13788 89
all 13789
imp 13790 89
imp 13787 13791
all 13792
spec 181 17 3260
spec 13793 0 13794
spec 13782 127 13795
= 13752 13767
imp 13797 89
all 13798
imp 13799 89
= 13766 8602
imp 13801 89
all 13802
imp 13803 89
+ 142 282
+ 13805 1
= 13806 8722
imp 13807 89
all 13808
imp 13809 89
+ 8722 1
= 13811 5
imp 13812 89
all 13813
imp 13814 89
= 13806 5
imp 13816 89
all 13817
imp 13818 89
imp 13815 13819
imp 13810 13820
+ 0 127
+ 282 599
+ 13823 1
= 13824 17
imp 13825 89
all 13826
imp 13827 89
= 13824 5
imp 13829 89
all 13830
imp 13831 89
imp 123 13832
imp 13828 13833
all 13834
+ 17 127
spec 140 13836 3260
spec 13835 2326 13837
spec 13821 13822 13838
= 13836 2326
= 13765 1
imp 13841 13819
spec 125 13836 3260
spec 13842 2326 13843
spec 12884 17 12885
refl 2326
law 13846
subst 8603 2326 13836 13845 13847
mp 13840 13844 13848
mp 13804 13839 13849
= 143 13767
imp 13851 89
all 13852
imp 13853 89
= 13811 282
imp 13855 89
all 13856
imp 13857 89
= 1460 5
imp 13859 89
all 13860
imp 13861 89
imp 13862 13815
imp 13858 13863
+ 599 282
+ 13865 1
= 13866 17
imp 13867 89
all 13868
imp 13869 89
= 13866 5
imp 13871 89
all 13872
imp 13873 89
imp 123 13874
imp 13870 13875
all 13876
spec 140 2326 3260
spec 13877 127 13878
spec 13864 13822 13879
mp 13756 13880 3260
= 127 13822
= 142 1
imp 13883 13862
spec 125 127 3260
spec 13884 13822 13885
= 1 13767
spec 3 127 3260
refl 13822
law 13889
subst 13887 13822 127 13888 13890
mp 13882 13886 13891
mp 13854 13881 13892
mp 13800 13850 13893
mp 13771 13796 13894
mp 13763 13764 13895
mp 947 13759 13896
intro 13897
= 11823 142
imp 13899 89
all 13900
imp 13901 89
= 13752 1879
imp 13903 89
all 13904
imp 13905 89
= 13811 10822
imp 13907 89
all 13908
imp 13909 89
+ 10822 1
= 13911 5
imp 13912 89
all 13913
imp 13914 89
imp 13915 13815
imp 13910 13916
spec 13877 1011 13878
spec 13917 127 13918
= 2326 1011
= 8602 1
imp 13921 13815
spec 125 2326 3260
spec 13922 1011 13923
= 1 1879
refl 1011
law 13926
subst 13925 1011 2326 3260 13927
mp 13920 13924 13928
mp 13906 13919 13929
= 11609 142
imp 13931 89
all 13932
imp 13933 89
= 11823 10815
imp 13935 89
all 13936
imp 13937 89
= 13911 9782
imp 13939 89
all 13940
imp 13941 89
+ 9782 1
= 13943 5
imp 13944 89
all 13945
imp 13946 89
imp 13947 13915
imp 13942 13948
+ 12865 1
= 13950 17
imp 13951 89
all 13952
imp 13953 89
= 13950 5
imp 13955 89
all 13956
imp 13957 89
imp 123 13958
imp 13954 13959
all 13960
spec 140 1011 3260
spec 13961 1911 13962
spec 13949 127 13963
= 1460 282
imp 13965 89
all 13966
imp 13967 89
= 1573 599
imp 13969 89
all 13970
imp 13971 89
= 13911 10824
imp 13973 89
all 13974
imp 13975 89
imp 123 13976
imp 13972 13977
= 2227 606
imp 13979 89
all 13980
imp 13981 89
+ 13037 1
= 13983 11396
imp 13984 89
all 13985
imp 13986 89
imp 123 13987
imp 13982 13988
all 13989
= 7688 127
imp 13991 89
all 13992
imp 13993 89
+ 13208 1
= 13995 163
imp 13996 89
all 13997
imp 13998 89
imp 123 13999
imp 13994 14000
all 14001
all 14002
spec 172 142 3260
spec 14003 142 14004
spec 13990 1 14005
spec 13978 5 14006
spec 107 142 3260
mp 13968 14007 14008
imp 375 367
spec 221 5 3260
spec 14010 1 14011
mp 215 14012 3260
mp 219 14009 14013
mp 13938 13964 14014
= 1911 127
= 10815 1
imp 14017 13947
spec 125 1911 3260
spec 14018 127 14019
mp 14016 14020 3260
mp 13934 14015 14021
mp 13902 13930 14022
mp 13756 13898 14023
mp 13751 3260 14024
intro 14025
= 1624 142
imp 14027 89
all 14028
imp 14029 89
spec 14028 1 3260
= 11377 8602
+ 1 10824
= 14033 12197
= 10824 142
imp 14034 14035
+ 1 13037
= 14037 13
= 13037 5
imp 14038 14039
all 14040
spec 46 1399 3260
spec 14041 127 14042
spec 14036 142 14043
= 12527 1
+ 10815 1399
+ 9782 10824
= 14047 1
* 282 25
* 599 150
= 14050 1
= 14050 1624
refl 14049
law 14053
subst 14052 25 5 3260 14054
subst 14051 1879 8602 3260 14055
= 1 14050
* 599 128
+ 9782 1624
= 14058 14059
* 606 8
+ 11396 2272
= 14061 14062
all 14063
spec 74 282 3260
spec 14064 17 14065
spec 14060 1 14066
subst 14057 14049 14046 14067 14054
subst 14048 14049 8602 14056 14068
= 12527 14033
= 1 9782
refl 10815
law 14072
subst 14071 10815 142 3260 14073
refl 11377
law 14075
subst 14070 142 10815 14074 14076
subst 14045 14046 8602 14069 14077
mp 14032 14044 14078
mp 13748 14031 14079
intro 14080
mp 14030 3260 14081
intro 14082
gen 14083
mp 122 3260 14084
intro 14085
dne 14086
mp 13751 3260 14087
intro 14088
mp 215 14026 14089
intro 14090
dne 14091
mp 13751 3260 14092
intro 14093
gen 14094
mp 13747 3260 14095
intro 14096
dne 14097
mp 13717 3260 14098
intro 14099
gen 14100
mp 344 3260 14101
intro 14102
dne 14103
intro 14104
intro 14105
gen 14106
gen 14107
gen 14108
mp 1861 13744 14109
intro 14110
mp 1836 3260 3260
intro 14112
intro 14113
mp 1838 3260 14114
intro 14115
dne 14116
mp 371 3260 3260
intro 14118
intro 14119
mp 1835 14117 14120
intro 14121
dne 14122
mp 371 3260 14123
mp 1838 3260 12578
intro 14125
dne 14126
mp 503 3260 14127
imp 584 503
imp 455 14129
all 14130
imp 14131 89
imp 10494 14132
imp 14133 89
imp 14134 89
imp 10615 14135
mp 14134 3260 3260
intro 14137
intro 14138
mp 14136 3260 14139
intro 14140
dne 14141
mp 14131 3260 3260
intro 14143
intro 14144
mp 14133 14142 14145
intro 14146
dne 14147
spec 14130 1 14148
mp 584 14149 3260
mp 503 14150 3260
intro 14151
intro 14152
gen 14153
mp 1842 14128 14154
intro 14155
mp 1845 14124 14156
intro 14157
intro 14158
gen 14159
gen 14160
gen 14161
mp 1852 14111 14162
intro 14163
imp 1807 89
all 14165
imp 14166 89
imp 11602 89
all 14168
imp 14169 89
spec 14168 1 3260
imp 1978 11602
imp 2019 11633
all 14173
imp 11727 11659
all 14175
all 14176
spec 1811 127 3260
spec 14177 17 14178
spec 14174 5 14179
spec 14172 1 14180
mp 1784 14181 3260
mp 1807 14171 14182
intro 14183
mp 14170 3260 14184
intro 14185
gen 14186
mp 1786 3260 14187
intro 14188
dne 14189
mp 14167 3260 14190
intro 14191
gen 14192
mp 1789 12312 14193
intro 14194
dne 14195
mp 1828 3260 14196
intro 14197
= 5 5
imp 206 14199
+ 59 17
= 14201 17
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 201 14206
imp 14207 89
imp 332 14208
imp 14209 89
imp 14200 14210
imp 14211 89
spec 1826 5 3260
intro 5372
mp 14200 3260 14214
mp 14209 14215 12376
intro 14216
mp 14212 14213 14217
intro 14218
mp 1828 3260 14219
intro 14220
mp 207 14198 14221
intro 14222
dne 14223
gen 14224
gen 14225
mp 1830 14164 14226
intro 14227
mp 1795 3260 12413
mp 510 3260 12404
spec 1798 5 3260
mp 1783 3260 11742
intro 14232
dne 14233
mp 1781 14231 14234
intro 14235
mp 1800 14230 14236
intro 14237
intro 14238
mp 1804 14229 14239
intro 14240
intro 14241
gen 14242
gen 14243
gen 14244
gen 14245
mp 1812 14228 14246
intro 14247
spec 425 1 3260
mp 332 14249 3260
imp 11510 89
all 14251
imp 14252 89
imp 11523 89
all 14254
imp 14255 89
subst 1042 5 208 3260 5372
= 7 183
imp 14258 89
all 14259
imp 14260 89
+ 12105 5
= 14262 142
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14261 14267
imp 14268 89
imp 14269 89
all 14270
spec 403 1 3260
spec 402 17 14272
+ 12116 1
= 14274 282
imp 14275 89
imp 11147 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
= 7 650
imp 14285 89
all 14286
imp 14287 89
+ 655 1
= 14289 599
imp 14290 89
imp 14288 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
spec 14297 1 3260
imp 673 14264
imp 14301 89
spec 14279 5 3260
mp 673 3260 3260
mp 14263 14304 3260
intro 14305
mp 14302 14303 14306
intro 14307
mp 14281 14300 14308
intro 14309
mp 14299 3260 14310
intro 14311
gen 14312
mp 14265 3260 14313
intro 14314
dne 14315
intro 14316
mp 14266 3260 3260
intro 14318
intro 14319
mp 14268 3260 14320
intro 14321
dne 14322
mp 14266 14317 14323
intro 14324
mp 14261 3260 3260
intro 14326
intro 14327
mp 14268 3260 14328
intro 14329
dne 14330
mp 14261 14325 14331
intro 14332
mp 14269 14333 3260
mp 14284 3260 14334
intro 14335
gen 14336
mp 14271 14273 14337
intro 14338
dne 14339
subst 14256 208 5 14257 14340
mp 14253 3260 14341
intro 14342
gen 14343
mp 211 14250 14344
intro 14345
dne 14346
intro 14347
gen 14348
gen 14349
mp 1793 14248 14350
intro 14351
mp 102 3260 10929
spec 92 1 3260
mp 92 3260 14354
intro 3260
intro 14356
gen 14357
mp 1772 14355 14358
intro 14359
mp 1775 14353 14360
intro 14361
gen 14362
mp 1779 14352 14363
intro 14364
spec 229 1 3260
spec 228 0 14366
mp 1767 14367 3260
mp 112 14368 12306
intro 14369
gen 14370
mp 1769 14365 14371
intro 14372
imp 2304 2266
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
imp 14378 2280
imp 14379 89
imp 14380 89
imp 2430 14381
imp 14382 89
imp 14383 89
imp 2289 14384
imp 14385 89
imp 2231 1579
imp 5804 2250
all 14388
all 14389
imp 14390 5824
imp 14391 89
imp 14392 89
imp 262 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 2432
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14406 2440
imp 14407 89
imp 14408 89
imp 5800 14409
imp 14410 89
imp 14411 89
imp 14387 14412
imp 14413 89
= 17 142
imp 14414 14415
imp 14386 14416
imp 7973 10169
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
= 7938 127
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 2676 14427
imp 7936 14428
imp 14429 89
imp 14422 14430
imp 14431 89
imp 14432 89
imp 7959 14433
imp 14434 89
imp 14435 89
imp 7958 14436
imp 14437 89
imp 8007 2666
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 7981
imp 14444 89
imp 14445 89
imp 6490 14446
imp 14447 89
imp 14448 89
imp 7993 14449
imp 14450 89
imp 14451 1680
imp 14438 14452
all 14453
imp 8149 5982
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 8123
imp 14460 89
imp 14461 89
imp 5980 14462
imp 14463 89
imp 14464 89
imp 8135 14465
imp 14466 89
imp 14467 11828
imp 8856 14468
all 14469
all 14470
imp 6008 1054
= 1207 810
imp 14473 89
imp 8210 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
= 8220 127
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
imp 6017 14484
imp 3162 14485
imp 14486 89
imp 14479 14487
imp 14488 89
imp 14489 89
imp 14472 14490
imp 14491 89
imp 14492 89
imp 8178 14493
imp 14494 89
imp 8288 6011
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 14500 8262
imp 14501 89
imp 14502 89
imp 6009 14503
imp 14504 89
imp 14505 89
imp 8274 14506
imp 14507 89
imp 14508 1680
imp 14495 14509
all 14510
all 14511
all 14512
imp 8327 1613
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
= 3215 127
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 1623 14523
imp 2806 14524
imp 14525 89
imp 14518 14526
imp 14527 89
imp 14528 89
imp 1580 14529
imp 14530 89
imp 14531 89
imp 8313 14532
imp 14533 89
imp 8396 1680
imp 14534 14535
all 14536
all 14537
all 14538
all 14539
spec 1687 282 3260
spec 14540 142 14541
spec 14513 5 14542
spec 14471 1 14543
spec 14454 127 14544
spec 14417 17 14545
mp 1679 14546 3260
mp 1640 14547 3260
mp 11565 3260 14548
intro 14549
gen 14550
mp 1756 3260 14551
intro 14552
dne 14553
intro 14554
gen 14555
intro 14556
gen 14557
gen 14558
gen 14559
gen 14560
mp 1764 14373 14561
intro 14562
mp 1119 3260 3260
intro 14564
intro 14565
mp 1750 3260 14566
intro 14567
dne 14568
mp 1118 14569 3260
mp 206 3260 14570
intro 14571
imp 998 1725
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 1731 1016
imp 1009 14578
imp 14579 89
imp 14577 14580
imp 14581 89
imp 14582 89
imp 1723 14583
imp 14584 89
imp 14585 89
imp 946 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14591 206
spec 1747 5 3260
spec 14592 1 14593
mp 1749 3260 3260
intro 14595
intro 14596
mp 1750 3260 14597
intro 14598
dne 14599
mp 1048 14600 3260
mp 1745 14594 14601
mp 206 3260 14602
intro 14603
mp 1118 14572 14604
intro 14605
dne 14606
intro 14607
gen 14608
gen 14609
mp 1754 14563 14610
intro 14611
= 8 51
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 1712 89
spec 1693 1 3260
spec 1692 51 14619
spec 125 1 3260
spec 124 51 14621
spec 1713 1 3260
mp 1712 14623 3260
mp 1040 14622 14624
mp 14616 3260 14625
intro 14626
mp 14618 14620 14627
mp 1747 3260 14628
intro 14629
spec 1720 1 3260
spec 1719 51 14631
mp 14616 14632 3260
mp 1747 3260 14633
intro 14634
mp 14617 14630 14635
intro 14636
dne 14637
gen 14638
mp 1748 14612 14639
intro 14640
imp 1493 1087
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 1097 1404
imp 1365 14647
imp 14648 89
imp 14646 14649
imp 14650 89
imp 14651 89
imp 1466 14652
imp 14653 89
imp 14654 89
imp 1465 14655
imp 14656 89
imp 14657 1465
imp 1679 1641
all 14659
imp 2466 1000
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 1010 2314
imp 2213 14666
imp 14667 89
imp 14665 14668
imp 14669 89
imp 14670 89
imp 948 14671
imp 14672 89
imp 14673 89
imp 2452 14674
imp 14675 89
imp 14676 2452
all 14677
all 14678
spec 1571 127 3260
spec 14679 17 14680
spec 14660 5 14681
spec 14658 1 14682
mp 1027 14683 3260
mp 944 14684 3260
mp 945 3260 14685
intro 14686
gen 14687
mp 1029 3260 14688
intro 14689
dne 14690
intro 14691
gen 14692
intro 14693
gen 14694
gen 14695
mp 1721 14641 14696
intro 14697
spec 1707 1 3260
spec 1706 51 14699
mp 1712 14700 3260
mp 97 14701 10635
intro 14702
gen 14703
mp 1714 14698 14704
intro 14705
imp 367 2020
imp 136 14707
spec 229 5 3260
spec 14708 1 14709
imp 207 136
imp 1101 14711
spec 1697 5 3260
spec 14712 1 14713
mp 1131 14714 3260
mp 207 14715 3260
mp 123 14710 14716
spec 1697 1 3260
spec 1696 5 14718
mp 371 14719 3260
mp 2407 14720 3260
mp 219 14717 14721
mp 119 3260 14722
intro 14723
subst 119 0 5 10923 3260
intro 14725
= 48 17
imp 14727 89
all 14728
imp 14729 89
spec 1703 5 3260
subst 503 1 0 3260 3260
mp 14730 14731 14732
mp 945 14726 14733
subst 5399 1 5 14734 5468
mp 119 3260 14735
intro 14736
mp 207 14724 14737
intro 14738
dne 14739
mp 119 3260 14740
intro 14741
subst 2020 0 1 12372 3260
intro 14743
spec 1703 1 3260
subst 371 5 0 3260 3260
mp 1702 14745 14746
mp 206 14744 14747
mp 119 3260 14748
intro 14749
mp 2407 14742 14750
intro 14751
dne 14752
intro 14753
intro 14754
gen 14755
gen 14756
mp 1708 14706 14757
intro 14758
spec 49 1 3260
= 1 11759
refl 48
law 14762
subst 14761 48 5 3260 14763
subst 2020 48 0 14760 14764
mp 945 3260 14765
intro 14766
gen 14767
mp 1701 3260 14768
intro 14769
dne 14770
intro 14771
gen 14772
mp 1704 14759 14773
intro 14774
= 11503 17
imp 14776 89
all 14777
imp 14778 89
= 128 163
imp 14780 89
all 14781
imp 14782 89
= 143 161
imp 14784 89
all 14785
imp 14786 89
= 162 5
imp 14788 89
all 14789
imp 14790 89
imp 14791 722
imp 14787 14792
imp 123 13862
imp 13791 14794
all 14795
spec 140 17 3260
spec 14796 70 14797
spec 14793 5 14798
= 143 1911
imp 14800 89
all 14801
imp 14802 89
imp 332 14803
spec 362 17 3260
spec 14804 1 14805
mp 332 14806 12311
mp 14783 14799 14807
imp 12785 14791
spec 125 70 3260
spec 14809 5 14810
mp 1128 14811 3260
mp 14779 14808 14812
intro 14813
= 163 341
subst 14815 1 0 3260 10603
subst 12785 11543 0 11559 14816
subst 2020 70 0 14817 12798
mp 945 3260 14818
intro 14819
mp 207 14814 14820
mp 132 3260 14821
intro 14822
gen 14823
mp 1130 3260 14824
intro 14825
dne 14826
intro 14827
intro 14828
gen 14829
gen 14830
mp 1698 14775 14831
intro 14832
imp 944 1543
imp 947 1543
imp 266 968
all 14836
all 14837
imp 14838 1168
imp 14839 89
imp 14840 89
imp 262 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
= 1207 127
imp 14850 89
imp 14849 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 1937 89
imp 1010 14857
imp 1009 14858
imp 14859 89
imp 14856 14860
imp 14861 89
imp 14862 89
imp 14835 14863
imp 14864 89
imp 14865 89
imp 14834 14866
imp 14867 89
imp 1464 1543
imp 1054 1543
imp 266 1382
all 14871
all 14872
imp 14873 1168
imp 14874 89
imp 14875 89
imp 262 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 1087
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 14889 14649
imp 14890 89
imp 14891 89
imp 14870 14892
imp 14893 89
imp 14894 89
imp 14869 14895
imp 14896 89
imp 14897 947
imp 1517 14898
= 1207 599
imp 14900 89
imp 14401 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
= 2272 127
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 2226 14911
imp 2213 14912
imp 14913 89
imp 14906 14914
imp 14915 89
imp 14916 89
imp 5800 14917
imp 14918 89
imp 14919 89
imp 14387 14920
imp 14921 89
imp 2466 2432
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 14927 2440
imp 14928 89
imp 14929 89
imp 6378 14930
imp 14931 89
imp 14932 89
imp 2452 14933
imp 14934 89
imp 14935 11828
imp 14922 14936
all 14937
all 14938
all 14454
all 14940
imp 8871 1613
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 1623 8845
imp 8079 14947
imp 14948 89
imp 14946 14949
imp 14950 89
imp 14951 89
imp 1580 14952
imp 14953 89
imp 14954 89
imp 8857 14955
imp 14956 89
imp 8149 1658
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 1623 8086
imp 8079 14963
imp 14964 89
imp 14962 14965
imp 14966 89
imp 14967 89
imp 1642 14968
imp 14969 89
imp 14970 89
imp 8135 14971
imp 14972 89
imp 14973 1680
imp 14957 14974
all 14975
all 14976
all 14977
all 14978
spec 1687 127 3260
spec 14979 17 14980
spec 14941 5 14981
spec 14939 1 14982
spec 1683 0 14983
spec 14899 17 14984
mp 1027 14985 3260
mp 14834 3260 12368
mp 14835 3260 12368
imp 266 1071
all 14989
all 14990
imp 14991 306
imp 14992 89
imp 14993 89
imp 262 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
* 51 17
= 15003 17
imp 15004 89
imp 15002 15005
imp 15006 89
spec 14854 51 3260
spec 317 127 3260
mp 15002 3260 15009
spec 56 17 3260
mp 15004 15010 15011
intro 15012
mp 15007 15008 15013
intro 15014
mp 14856 3260 15015
mp 14859 15016 14357
intro 15017
mp 14862 14988 15018
intro 15019
mp 14865 14987 15020
intro 15021
mp 14868 14986 15022
mp 945 3260 15023
intro 15024
gen 15025
mp 1029 3260 15026
intro 15027
dne 15028
intro 15029
gen 15030
intro 15031
gen 15032
gen 15033
mp 1694 14833 15034
intro 15035
imp 1577 89
= 8 282
imp 15038 89
all 15039
imp 15040 89
imp 15041 13883
imp 13862 15042
spec 229 127 3260
spec 15043 5 15044
imp 1611 2113
all 15046
imp 15047 1445
imp 1445 15047
imp 15049 89
imp 15048 15050
imp 1656 1657
all 15052
imp 2304 2431
all 15054
imp 14401 2499
all 15056
imp 15057 12072
imp 12072 15057
imp 15059 89
imp 15058 15060
imp 15061 89
imp 2314 15062
imp 15055 15063
imp 2226 15064
imp 2213 15065
imp 8007 2665
all 15067
imp 2616 7910
all 15069
all 15070
imp 15071 2653
imp 15072 89
imp 15073 89
imp 262 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 2217
all 15083
= 1573 17
imp 15085 89
all 15086
imp 15087 89
imp 15084 15088
imp 15088 15084
imp 15090 89
imp 15089 15091
imp 15092 89
imp 7943 15093
imp 15068 15094
imp 2676 15095
imp 7936 15096
all 15097
imp 8149 999
all 15099
imp 3588 8053
all 15101
all 15102
imp 15103 6060
imp 15104 89
imp 15105 89
imp 262 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 584
all 15115
= 2227 17
imp 15117 89
all 15118
imp 15119 89
imp 15116 15120
imp 15120 15116
imp 15122 89
imp 15121 15123
imp 15124 89
imp 8086 15125
imp 15100 15126
imp 1010 15127
imp 8079 15128
all 15129
all 15130
imp 8288 999
all 15132
imp 8210 584
all 15134
imp 15135 1445
imp 1445 15135
imp 15137 89
imp 15136 15138
imp 15139 89
imp 8225 15140
imp 15133 15141
imp 1010 15142
imp 3162 15143
all 15144
all 15145
all 15146
spec 1458 282 3260
spec 15147 127 15148
spec 15131 142 15149
spec 15098 5 15150
spec 15066 1 15151
= 2227 5
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15157 11845
spec 646 282 3260
spec 15158 51 15159
mp 15037 15160 3260
mp 1622 15152 15161
mp 1623 15162 3260
imp 2448 15055
imp 14451 15068
all 15165
imp 8149 1000
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 1010 8086
imp 8079 15172
imp 15173 89
imp 15171 15174
imp 15175 89
imp 15176 89
imp 948 15177
imp 15178 89
imp 15179 89
imp 8135 15180
imp 15181 89
imp 15182 15100
all 15183
all 15184
spec 1529 282 3260
spec 15185 142 15186
spec 15166 5 15187
spec 15164 1 15188
mp 1679 15189 3260
mp 15053 15163 15190
imp 2448 2439
imp 14451 7980
all 15193
imp 15182 15173
all 15195
all 15196
spec 1534 282 3260
spec 15197 142 15198
spec 15194 5 15199
spec 15192 1 15200
mp 1679 15201 3260
mp 1622 15202 15161
mp 1623 15203 3260
mp 1668 15191 15204
mp 15048 3260 3260
intro 15206
intro 15207
mp 15051 15205 15208
intro 15209
dne 15210
imp 14414 15057
imp 8007 2217
all 15213
imp 14451 15214
all 15215
imp 8149 584
all 15217
imp 15182 15218
all 15219
all 15220
spec 1541 282 3260
spec 15221 142 15222
spec 15216 127 15223
spec 15212 17 15224
mp 1640 15225 3260
mp 15047 15211 15226
mp 1445 15045 15227
imp 1656 2113
all 15229
imp 15230 11048
imp 11048 15230
imp 15232 89
imp 15231 15233
imp 1611 1612
all 15235
imp 14401 2431
all 15237
imp 2304 2499
all 15239
imp 15240 12068
imp 12068 15240
imp 15242 89
imp 15241 15243
imp 15244 89
imp 2314 15245
imp 15238 15246
imp 2226 15247
imp 2213 15248
imp 7973 2217
all 15250
imp 15251 1445
imp 1445 15251
imp 15253 89
imp 15252 15254
imp 15255 89
imp 7943 15256
imp 15068 15257
imp 2676 15258
imp 7936 15259
all 15260
imp 8833 584
all 15262
imp 15263 13791
imp 13791 15263
imp 15265 89
imp 15264 15266
imp 15267 89
imp 8086 15268
imp 15100 15269
imp 1010 15270
imp 8079 15271
all 15272
all 15273
spec 15147 5 15148
spec 15274 142 15275
spec 15261 127 15276
spec 15249 17 15277
mp 1622 15278 15161
mp 1623 15279 3260
imp 14414 15238
spec 15166 127 15187
spec 15281 17 15282
mp 1640 15283 3260
mp 15236 15280 15284
imp 14414 2439
spec 15194 127 15199
spec 15286 17 15287
mp 1640 15288 3260
mp 1622 15289 15161
mp 1623 15290 3260
mp 1629 15285 15291
mp 15231 3260 3260
intro 15293
intro 15294
mp 15234 15292 15295
intro 15296
dne 15297
imp 2448 15240
spec 15216 5 15223
spec 15299 1 15300
mp 1679 15301 3260
mp 15230 15298 15302
mp 11048 15228 15303
mp 1680 3260 15304
intro 15305
imp 1656 1546
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 1552 1668
imp 1622 15312
imp 15313 89
imp 15311 15314
imp 15315 89
imp 15316 89
imp 1544 15317
imp 15318 89
imp 15319 89
imp 1641 15320
imp 15321 89
imp 1543 947
imp 2304 1546
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 1552 2314
imp 2213 15329
imp 15330 89
imp 15328 15331
imp 15332 89
imp 15333 89
imp 15323 15334
imp 15335 89
imp 15336 89
imp 2289 15337
imp 15338 89
imp 15339 947
imp 8007 1546
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 1552 7943
imp 7936 15346
imp 15347 89
imp 15345 15348
imp 15349 89
imp 15350 89
imp 1544 15351
imp 15352 89
imp 15353 89
imp 7993 15354
imp 15355 89
imp 15356 945
all 15357
spec 1566 282 3260
spec 15358 5 15359
spec 15340 1 15360
imp 206 947
= 1494 5
imp 15363 89
imp 2304 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 207 2277
imp 2213 15370
imp 15371 89
imp 15369 15372
imp 15373 89
imp 15374 89
imp 15362 15375
imp 15376 89
imp 15377 89
imp 2289 15378
imp 15379 89
subst 15380 142 0 3260 3260
mp 15322 15361 15381
subst 1042 5 0 15382 5372
imp 1543 1054
imp 10922 89
imp 1611 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 1552 1629
imp 1622 15391
imp 15392 89
imp 15390 15393
imp 15394 89
imp 15395 89
imp 15384 15396
imp 15397 89
imp 15398 89
imp 1578 15399
imp 15400 89
imp 1543 1579
imp 14401 1546
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 15407 15331
imp 15408 89
imp 15409 89
imp 15402 15410
imp 15411 89
imp 15412 89
imp 14387 15413
imp 15414 89
imp 15415 1579
spec 15358 127 15359
spec 15416 17 15417
imp 206 1579
= 10000 5
imp 15420 89
imp 14401 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
= 2272 142
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 207 15431
imp 2213 15432
imp 15433 89
imp 15426 15434
imp 15435 89
imp 15436 89
imp 15419 15437
imp 15438 89
imp 15439 89
imp 14387 15440
imp 15441 89
subst 15442 142 0 3260 3260
mp 15401 15418 15443
subst 13883 0 5 15383 15444
mp 1680 3260 15445
intro 15446
mp 1623 15306 15447
intro 15448
dne 15449
mp 1680 3260 15450
intro 15451
imp 2448 2289
imp 14451 7993
all 15454
imp 15182 8135
all 15456
all 15457
spec 1571 282 3260
spec 15458 142 15459
spec 15455 5 15460
spec 15453 1 15461
mp 1679 15462 3260
mp 1577 15463 3260
subst 1042 5 0 15464 5372
imp 14414 14387
spec 15455 127 15460
spec 15466 17 15467
mp 1640 15468 3260
mp 1577 15469 3260
subst 13883 0 5 15465 15470
mp 1680 3260 15471
intro 15472
mp 15037 15452 15473
intro 15474
dne 15475
intro 15476
intro 15477
gen 15478
gen 15479
gen 15480
gen 15481
gen 15482
gen 15483
mp 1688 15036 15484
intro 15485
mp 944 3260 3260
intro 15487
mp 1018 3260 3260
intro 15489
intro 15490
mp 1020 3260 15491
intro 15492
dne 15493
mp 1018 15488 15494
intro 15495
mp 1005 3260 3260
intro 15497
intro 15498
mp 1020 3260 15499
intro 15500
dne 15501
mp 1005 15496 15502
intro 15503
mp 1021 3260 3260
intro 15505
intro 15506
mp 1023 3260 15507
intro 15508
dne 15509
mp 1021 15504 15510
intro 15511
mp 948 3260 3260
intro 15513
intro 15514
mp 1023 3260 15515
intro 15516
dne 15517
mp 948 15512 15518
intro 15519
mp 1024 3260 3260
intro 15521
intro 15522
mp 1026 3260 15523
intro 15524
dne 15525
mp 1024 15520 15526
intro 15527
mp 946 3260 3260
intro 15529
intro 15530
mp 1026 3260 15531
intro 15532
dne 15533
mp 946 15528 15534
intro 15535
mp 1027 15536 3260
intro 15537
intro 15538
gen 15539
gen 15540
gen 15541
gen 15542
mp 1572 15486 15543
intro 15544
mp 1543 3260 5950
intro 15546
mp 1554 3260 3260
intro 15548
intro 15549
mp 1556 3260 15550
intro 15551
dne 15552
mp 1554 15547 15553
intro 15554
mp 1551 3260 3260
intro 15556
intro 15557
mp 1556 3260 15558
intro 15559
dne 15560
mp 1551 15555 15561
intro 15562
mp 1557 3260 3260
intro 15564
intro 15565
mp 1559 3260 15566
intro 15567
dne 15568
mp 1557 15563 15569
intro 15570
mp 1544 3260 3260
intro 15572
intro 15573
mp 1559 3260 15574
intro 15575
dne 15576
mp 1544 15571 15577
intro 15578
mp 1560 3260 3260
intro 15580
intro 15581
mp 1562 3260 15582
intro 15583
dne 15584
mp 1560 15579 15585
intro 15586
mp 1053 3260 3260
intro 15588
intro 15589
mp 1562 3260 15590
intro 15591
dne 15592
mp 1053 15587 15593
intro 15594
mp 1563 15595 3260
intro 15596
gen 15597
gen 15598
gen 15599
mp 1567 15545 15600
intro 15601
spec 582 5 3260
imp 1493 1495
imp 1640 15604
imp 14401 2266
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 2280
imp 15611 89
imp 15612 89
imp 5800 15613
imp 15614 89
imp 15615 89
imp 14387 15616
imp 15617 89
imp 1611 1657
imp 15618 15619
all 15620
imp 2611 947
imp 8568 8785
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 15627 8798
imp 15628 89
imp 15629 89
imp 15622 15630
imp 15631 89
imp 15632 89
imp 8554 15633
imp 15634 89
imp 2466 2431
imp 15635 15636
all 15637
all 15638
imp 8115 1496
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
= 8081 17
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 1097 15649
imp 8079 15650
imp 15651 89
imp 15644 15652
imp 15653 89
imp 15654 89
imp 1466 15655
imp 15656 89
imp 15657 89
imp 8101 15658
imp 15659 89
imp 8007 999
imp 15660 15661
all 15662
all 15663
all 15664
spec 1523 142 3260
spec 15665 127 15666
spec 15639 17 15667
spec 15621 5 15668
spec 15605 1 15669
mp 1517 15670 3260
mp 998 15671 3260
mp 999 15603 15672
intro 15673
intro 15674
gen 15675
intro 15676
gen 15677
gen 15678
gen 15679
gen 15680
mp 1542 15602 15681
intro 15682
mp 1009 3260 3260
mp 1010 15684 3260
intro 15685
mp 1018 15686 15494
intro 15687
mp 1005 15688 15502
intro 15689
mp 1021 15690 15510
intro 15691
mp 948 15692 15518
intro 15693
mp 1024 15694 15526
intro 15695
mp 946 15696 15534
intro 15697
mp 1027 15698 3260
intro 15699
intro 15700
intro 15701
gen 15702
gen 15703
gen 15704
gen 15705
mp 1535 15683 15706
intro 15707
intro 15672
gen 15709
intro 15710
gen 15711
gen 15712
gen 15713
gen 15714
mp 1530 15708 15715
intro 15716
= 9964 142
imp 1469 1332
imp 15719 89
imp 15720 89
imp 262 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
= 649 1414
imp 15730 89
all 15731
imp 15732 89
+ 1419 142
= 17 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 15733 15739
imp 15740 89
imp 15741 89
imp 1600 15742
imp 15743 89
imp 15744 89
imp 262 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 1611 119
imp 15753 15754
imp 14390 9828
imp 15756 89
imp 15757 89
imp 262 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
imp 14401 119
imp 15766 15767
all 15768
imp 7996 1231
imp 15770 89
imp 15771 89
imp 262 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 8007 119
imp 15780 15781
all 15782
all 15783
spec 1247 282 3260
spec 15784 127 15785
spec 15769 1 15786
spec 15755 5 15787
mp 1493 15788 3260
mp 15729 15789 3260
subst 1612 1 5 15790 3260
intro 15791
mp 1495 3260 3260
intro 15793
intro 15794
mp 1497 3260 15795
intro 15796
dne 15797
mp 1495 15792 15798
intro 15799
mp 1493 3260 3260
intro 15801
intro 15802
mp 1497 3260 15803
intro 15804
dne 15805
mp 1493 15800 15806
intro 15807
mp 1498 15808 3260
mp 15718 3260 15809
intro 15810
gen 15811
mp 1500 3260 15812
intro 15813
dne 15814
intro 15815
mp 1508 3260 3260
intro 15817
intro 15818
mp 1510 3260 15819
intro 15820
dne 15821
mp 1508 15816 15822
intro 15823
mp 1501 3260 3260
intro 15825
intro 15826
mp 1510 3260 15827
intro 15828
dne 15829
mp 1501 15824 15830
intro 15831
mp 1511 3260 3260
intro 15833
intro 15834
mp 1513 3260 15835
intro 15836
dne 15837
mp 1511 15832 15838
intro 15839
mp 1466 3260 3260
intro 15841
intro 15842
mp 1513 3260 15843
intro 15844
dne 15845
mp 1466 15840 15846
intro 15847
mp 1514 3260 3260
intro 15849
intro 15850
mp 1516 3260 15851
intro 15852
dne 15853
mp 1514 15848 15854
intro 15855
mp 1465 3260 3260
intro 15857
intro 15858
mp 1516 3260 15859
intro 15860
dne 15861
mp 1465 15856 15862
intro 15863
mp 1517 15864 3260
intro 15865
intro 15866
gen 15867
gen 15868
gen 15869
gen 15870
gen 15871
mp 1524 15717 15872
intro 15873
imp 1396 89
all 15875
imp 770 1597
all 15877
all 15878
imp 15879 864
imp 15880 89
imp 15881 89
imp 262 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
spec 922 142 3260
spec 15893 5 15894
imp 5804 1597
all 15896
all 15897
imp 15898 5824
imp 15899 89
imp 15900 89
imp 262 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
all 15910
imp 770 2250
all 15912
all 15913
imp 15914 864
imp 15915 89
imp 15916 89
imp 262 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
spec 922 282 3260
spec 15928 142 15929
= 13067 282
imp 15931 89
all 15932
imp 15933 89
= 13067 2133
imp 15935 89
all 15936
imp 15937 89
* 13232 1
= 15939 163
imp 15940 89
all 15941
imp 15942 89
imp 15943 7942
imp 1010 15944
* 161 1
= 15946 1911
imp 15947 89
all 15948
imp 15949 89
imp 15950 1131
imp 1097 15951
all 15952
spec 1360 5 3260
spec 15953 599 15954
spec 15945 17 15955
subst 10921 9964 142 3260 10927
subst 12081 9964 0 10925 15957
mp 1579 3260 15958
intro 15959
mp 2407 15956 15960
= 15939 5
imp 15962 89
all 15963
imp 15964 89
subst 15965 142 9964 15957 3260
mp 15938 15961 15966
mp 14910 3260 15967
intro 15968
= 13067 5
imp 15970 89
all 15971
imp 15972 89
= 15939 17
imp 15974 89
all 15975
imp 15976 89
imp 1131 15965
imp 15977 15978
* 13413 1
= 15980 17
imp 15981 89
all 15982
imp 15983 89
= 15980 5
imp 15985 89
all 15986
imp 15987 89
imp 1131 15988
imp 15984 15989
all 15990
spec 1135 1137 3260
spec 15991 1 15992
spec 15979 142 15993
= 184 5808
imp 15995 89
all 15996
imp 15997 89
imp 15998 1597
all 15999
all 16000
s 13413
+ 16002 1
s 876
* 16004 5
s 16005
= 16003 16006
imp 16007 89
all 16008
imp 16009 89
* 1 16006
+ 16011 13413
= 17 16012
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
imp 16010 16017
imp 16018 89
imp 16019 89
imp 16001 16020
imp 16021 89
imp 16022 89
imp 262 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
= 649 599
imp 16032 89
all 16033
imp 16034 89
= 6822 606
imp 16036 89
all 16037
imp 16038 89
= 184 2637
imp 16040 89
all 16041
imp 16042 89
imp 16043 2250
all 16044
all 16045
* 282 1366
s 16047
+ 16048 1
* 2718 5
s 16050
= 16049 16051
imp 16052 89
all 16053
imp 16054 89
* 1 16051
+ 16056 16047
= 17 16057
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 16055 16062
imp 16063 89
imp 16064 89
imp 16046 16065
imp 16066 89
imp 16067 89
imp 262 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 2616 2250
all 16077
all 16078
imp 16079 2653
imp 16080 89
imp 16081 89
imp 262 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
imp 16090 15965
imp 16076 16091
imp 16039 16092
= 2571 777
imp 16094 89
all 16095
imp 16096 89
= 184 3280
imp 16098 89
all 16099
imp 16100 89
imp 16101 7910
all 16102
all 16103
* 6906 5
s 16105
= 649 16106
imp 16107 89
all 16108
imp 16109 89
* 1 16106
+ 16111 142
= 17 16112
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 16110 16117
imp 16118 89
imp 16119 89
imp 16104 16120
imp 16121 89
imp 16122 89
imp 262 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 3588 7910
all 16132
all 16133
imp 16134 6060
imp 16135 89
imp 16136 89
imp 262 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
imp 16145 1131
imp 16131 16146
imp 16097 16147
all 16148
= 2565 127
imp 16150 89
all 16151
imp 16152 89
= 184 3343
imp 16154 89
all 16155
imp 16156 89
imp 16157 8053
all 16158
all 16159
* 7035 5
s 16161
= 649 16162
imp 16163 89
all 16164
imp 16165 89
* 1 16162
+ 16167 142
= 17 16168
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 16166 16173
imp 16174 89
imp 16175 89
imp 16160 16176
imp 16177 89
imp 16178 89
imp 262 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 8149 1131
imp 16187 16188
imp 16153 16189
all 16190
all 16191
imp 8243 1332
imp 16193 89
imp 16194 89
imp 262 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 8288 1131
imp 16203 16204
imp 147 16205
all 16206
all 16207
all 16208
spec 1350 599 3260
spec 16209 386 16210
spec 16192 282 16211
spec 16149 1137 16212
spec 16093 1 16213
= 1573 142
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
spec 15158 127 15159
mp 16219 16220 3260
mp 16035 16214 16221
imp 1313 1597
all 16223
all 16224
imp 16225 1332
imp 16226 89
imp 16227 89
imp 262 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
* 127 1366
s 16237
+ 16238 1
= 16239 16051
imp 16240 89
all 16241
imp 16242 89
+ 16056 16237
= 17 16244
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 16243 16249
imp 16250 89
imp 16251 89
imp 16046 16252
imp 16253 89
imp 16254 89
imp 262 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 2264 16263
imp 770 7910
all 16265
all 16266
imp 16267 864
imp 16268 89
imp 16269 89
imp 262 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 880 7910
all 16279
all 16280
* 127 1581
s 16282
+ 16283 1
= 16284 889
imp 16285 89
all 16286
imp 16287 89
+ 894 16282
= 17 16289
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
imp 16288 16294
imp 16295 89
imp 16296 89
imp 16281 16297
imp 16298 89
imp 16299 89
imp 262 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16278 16308
all 16309
spec 917 599 3260
spec 16310 127 16311
spec 16264 5 16312
mp 16236 16313 3260
mp 16031 16222 16314
mp 15909 16315 3260
mp 15973 15994 16316
imp 16090 2113
spec 16318 1 3260
mp 15909 16319 3260
mp 455 16317 16320
mp 15934 15969 16321
intro 16322
imp 2264 1612
spec 16324 5 3260
mp 16236 16325 3260
mp 15718 16323 16326
mp 89 3260 16327
intro 16328
gen 16329
mp 15911 15930 16330
intro 16331
dne 16332
mp 89 3260 16333
intro 16334
gen 16335
mp 15876 15895 16336
intro 16337
dne 16338
intro 16339
dne 16340
intro 16341
mp 1446 3260 16342
imp 16225 1482
imp 16344 89
imp 16345 89
imp 262 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
spec 15928 17 15929
imp 1131 1015
imp 13717 16358
all 16359
spec 1135 5 3260
spec 16360 1 16361
spec 1133 142 16362
imp 15898 9828
imp 16364 89
imp 16365 89
imp 262 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
= 2227 282
imp 16375 89
all 16376
imp 16377 89
= 6822 2639
imp 16379 89
all 16380
imp 16381 89
+ 2644 282
= 17 16383
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 16382 16388
imp 16389 89
imp 16390 89
imp 16079 16391
imp 16392 89
imp 16393 89
imp 262 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 2264 1101
imp 16402 16403
imp 16378 16404
= 7688 599
imp 16406 89
all 16407
imp 16408 89
= 649 6046
imp 16410 89
all 16411
imp 16412 89
+ 6051 142
= 17 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 16413 16419
imp 16420 89
imp 16421 89
imp 16134 16422
imp 16423 89
imp 16424 89
imp 262 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 7924 1131
imp 16433 16434
imp 16409 16435
all 16436
= 3270 127
imp 16438 89
all 16439
imp 16440 89
imp 3911 8053
all 16442
all 16443
* 3343 5
s 16445
= 649 16446
imp 16447 89
all 16448
imp 16449 89
* 1 16446
+ 16451 142
= 17 16452
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 16450 16457
imp 16458 89
imp 16459 89
imp 16444 16460
imp 16461 89
imp 16462 89
imp 262 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 16188
imp 16441 16472
all 16473
all 16474
spec 16209 282 16210
spec 16475 127 16476
spec 16437 5 16477
spec 16405 1 16478
mp 16218 16479 3260
mp 16374 16480 3260
mp 16354 16481 3260
mp 1131 16363 16482
spec 453 17 3260
spec 16324 1 3260
mp 16354 16485 3260
mp 1495 16484 16486
intro 16487
mp 455 16483 16488
mp 12526 3260 16489
intro 16490
gen 16491
mp 16356 16357 16492
intro 16493
dne 16494
intro 16495
gen 16496
intro 16497
mp 1447 16343 16498
intro 16499
intro 16500
intro 16501
intro 16502
intro 16503
gen 16504
gen 16505
gen 16506
gen 16507
gen 16508
mp 1459 15874 16509
intro 16510
spec 343 1 3260
= 142 208
imp 16513 89
all 16514
spec 213 127 3260
mp 1097 16516 3260
= 163 17
* 163 208
= 16519 235
* 161 208
* 127 208
= 16521 16522
= 161 127
imp 16523 16524
* 1271 208
= 16526 236
= 1271 5
imp 16527 16528
all 16529
spec 244 163 3260
spec 16530 17 16531
spec 16525 1 16532
= 15946 341
* 161 282
= 16535 1
* 2329 17
= 16537 1
= 1399 12268
spec 66 142 3260
spec 16539 17 16540
subst 16538 161 2128 16541 3260
= 1 16537
* 10748 17
= 16544 1
* 142 2123
= 16546 1
* 9938 142
spec 10041 142 10042
= 16535 12268
spec 10001 5 10002
refl 10978
law 16552
subst 16550 163 9938 16551 16553
= 1 16535
* 142 70
= 15946 16556
spec 10028 5 10029
spec 16557 142 16558
subst 16555 10978 10969 16559 16553
subst 16547 10978 16548 16554 16560
subst 16547 16548 9960 16549 16561
* 142 10815
= 16563 1011
spec 16539 5 16540
refl 10992
law 16566
subst 16564 1911 10008 16565 16567
* 10748 1
* 142 1399
= 16569 16570
spec 10028 142 10029
spec 16571 5 16572
subst 16545 10992 10969 16568 16573
subst 16545 10969 9960 16562 16574
= 16537 1494
spec 16539 127 16540
refl 10952
law 16578
subst 16576 2005 9959 16577 16579
subst 16538 10966 9960 16575 16580
subst 16543 10952 9960 16581 16579
subst 16536 16548 9960 16549 16554
subst 16536 9960 10952 16582 16583
subst 16536 10952 2128 16542 16584
subst 16534 142 208 3260 16585
mp 16520 16533 16586
mp 16518 3260 16587
intro 16588
gen 16589
mp 16515 16517 16590
intro 16591
dne 16592
mp 1128 16512 16593
intro 16594
mp 345 3260 16595
intro 16596
gen 16597
mp 1355 3260 16598
intro 16599
dne 16600
intro 16601
intro 16602
gen 16603
gen 16604
gen 16605
mp 1361 16511 16606
intro 16607
spec 15928 1 15929
= 6822 1414
imp 16610 89
all 16611
imp 16612 89
+ 1419 282
= 17 16614
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 16613 16619
imp 16620 89
imp 16621 89
imp 1600 16622
imp 16623 89
imp 16624 89
imp 262 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
= 9784 1414
imp 16634 89
all 16635
imp 16636 89
+ 1419 9782
= 17 16638
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 16637 16643
imp 16644 89
imp 16645 89
imp 1600 16646
imp 16647 89
imp 16648 89
imp 262 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
* 606 142
s 16658
+ 16659 1
= 16660 5810
imp 16661 89
all 16662
imp 16663 89
+ 5815 16658
= 17 16665
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
imp 16664 16670
imp 16671 89
imp 16672 89
imp 14390 16673
imp 16674 89
imp 16675 89
imp 262 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 14401 13672
imp 16684 16685
= 649 2639
imp 16687 89
all 16688
imp 16689 89
+ 2644 142
= 17 16691
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
imp 16690 16696
imp 16697 89
imp 16698 89
imp 15071 16699
imp 16700 89
imp 16701 89
imp 262 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 15082 119
imp 16710 16711
all 16712
imp 8138 1231
imp 16714 89
imp 16715 89
imp 262 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 8149 119
imp 16724 16725
all 16726
all 16727
spec 1247 599 3260
spec 16728 142 16729
spec 16713 341 16730
spec 16686 17 16731
imp 598 2250
all 16733
all 16734
s 12116
= 16660 16736
imp 16737 89
all 16738
imp 16739 89
* 1 16736
+ 16741 16658
= 17 16742
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 16740 16747
imp 16748 89
imp 16749 89
imp 16735 16750
imp 16751 89
imp 16752 89
imp 262 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
+ 1581 606
= 184 16762
imp 16763 89
all 16764
imp 16765 89
imp 16766 2250
all 16767
all 16768
s 12865
+ 16770 1
+ 810 282
s 16772
* 16773 5
s 16774
= 16771 16775
imp 16776 89
all 16777
imp 16778 89
* 1 16775
+ 16780 12865
= 17 16781
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 16779 16786
imp 16787 89
imp 16788 89
imp 16769 16789
imp 16790 89
imp 16791 89
imp 262 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
imp 2466 16800
imp 9778 7910
all 16802
all 16803
s 11887
+ 16805 1
= 16806 9788
imp 16807 89
all 16808
imp 16809 89
+ 9793 11887
= 17 16811
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 16810 16816
imp 16817 89
imp 16818 89
imp 16804 16819
imp 16820 89
imp 16821 89
imp 262 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16278 16830
all 16831
= 2571 5810
imp 16833 89
all 16834
imp 16835 89
+ 5815 599
= 17 16837
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
imp 16836 16842
imp 16843 89
imp 16844 89
imp 15898 16845
imp 16846 89
imp 16847 89
imp 262 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 770 8053
all 16857
all 16858
imp 16859 864
imp 16860 89
imp 16861 89
imp 262 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 9858 8053
all 16871
all 16872
imp 16873 9879
imp 16874 89
imp 16875 89
imp 262 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16870 16884
all 16885
all 16886
imp 16090 16887
imp 1267 8196
all 16889
all 16890
imp 16891 1291
imp 16892 89
imp 16893 89
imp 262 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 9773 16902
all 16903
all 16904
imp 16278 16905
all 16906
spec 1308 599 3260
spec 16907 282 16908
spec 16888 127 16909
mp 16856 16910 3260
spec 16832 5 16911
spec 16801 1 16912
mp 15890 16913 3260
subst 16761 562 142 3260 16914
mp 16657 16732 16915
mp 16633 16916 3260
= 341 341
= 1011 1911
imp 16919 89
spec 16920 1 3260
mp 16918 16921 10878
intro 16922
subst 1403 341 17 16917 16923
mp 1937 3260 16924
intro 16925
gen 16926
mp 15892 16609 16927
intro 16928
dne 16929
mp 345 3260 16930
intro 16931
gen 16932
mp 146 3260 16933
intro 16934
dne 16935
intro 16936
intro 16937
intro 16938
gen 16939
gen 16940
gen 16941
gen 16942
gen 16943
mp 1351 16608 16944
intro 16945
imp 880 968
all 16947
all 16948
imp 16949 1195
imp 16950 89
imp 16951 89
imp 262 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
+ 777 876
= 184 16961
imp 16962 89
all 16963
imp 16964 89
imp 16965 968
all 16966
all 16967
+ 599 648
s 16969
* 16970 5
s 16971
= 1273 16972
imp 16973 89
all 16974
imp 16975 89
* 1 16972
+ 16977 1271
= 17 16978
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16976 16983
imp 16984 89
imp 16985 89
imp 16968 16986
imp 16987 89
imp 16988 89
imp 262 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16960 16997
all 16998
imp 1304 16999
all 17000
imp 14991 1168
imp 17002 89
imp 17003 89
imp 262 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
+ 606 0
= 184 17013
imp 17014 89
all 17015
imp 17016 89
imp 17017 1071
all 17018
all 17019
+ 282 0
s 17021
* 17022 5
s 17023
= 9704 17024
imp 17025 89
all 17026
imp 17027 89
* 1 17024
+ 17029 2005
= 17 17030
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
imp 17028 17035
imp 17036 89
imp 17037 89
imp 17020 17038
imp 17039 89
imp 17040 89
imp 262 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 17012 17049
all 17050
ind 1304
+ 777 0
= 184 17053
imp 17054 89
all 17055
imp 17056 89
imp 17057 968
all 17058
all 17059
+ 599 0
s 17061
* 17062 5
s 17063
= 752 17064
imp 17065 89
all 17066
imp 17067 89
* 1 17064
+ 17069 127
= 17 17070
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 17068 17075
imp 17076 89
imp 17077 89
imp 17060 17078
imp 17079 89
imp 17080 89
imp 262 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
= 1 69
imp 14849 1040
spec 1181 127 3260
spec 17091 1 17092
mp 17012 17093 3260
subst 5399 1 51 17094 5468
spec 53 5 3260
subst 11086 51 1 17095 17096
refl 59
law 17098
subst 17090 59 5 17097 17099
imp 598 968
all 17101
all 17102
= 6822 16736
imp 17104 89
all 17105
imp 17106 89
+ 16741 282
= 17 17108
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 17107 17113
imp 17114 89
imp 17115 89
imp 17103 17116
imp 17117 89
imp 17118 89
imp 262 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
+ 17 0
= 1 11554
add0 17
law 17130
refl 17128
law 17132
subst 17129 17128 17 17131 17133
subst 17127 17 17128 17134 3260
subst 17089 5 59 17100 17135
intro 17136
gen 17137
mp 17051 17052 17138
= 5 12268
imp 17140 89
imp 1396 17141
imp 17142 89
imp 17143 89
all 17144
= 184 1412
imp 17146 89
all 17147
imp 17148 89
imp 17149 1382
all 17150
all 17151
s 650
* 17153 5
s 17154
= 752 17155
imp 17156 89
all 17157
imp 17158 89
* 1 17155
+ 17160 127
= 17 17161
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
imp 17159 17166
imp 17167 89
imp 17168 89
imp 17152 17169
imp 17170 89
imp 17171 89
imp 262 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
= 5 12902
imp 17181 89
imp 16354 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17180 17187
imp 880 1597
all 17189
all 17190
imp 17191 1195
imp 17192 89
imp 17193 89
imp 262 17194
imp 17195 89
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
all 17200
imp 17201 89
= 5 12895
imp 17203 89
imp 2466 17204
imp 17205 89
imp 17206 89
all 17207
imp 17208 89
imp 17202 17209
all 17210
spec 1217 142 3260
spec 17211 5 17212
spec 17188 1 17213
mp 16960 17214 3260
+ 810 1412
= 184 17216
imp 17217 89
all 17218
imp 17219 89
imp 17220 1382
all 17221
all 17222
s 6196
+ 17224 1
+ 606 650
s 17226
* 17227 5
s 17228
= 17225 17229
imp 17230 89
all 17231
imp 17232 89
* 1 17229
+ 17234 6196
= 17 17235
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
imp 17233 17240
imp 17241 89
imp 17242 89
imp 17223 17243
imp 17244 89
imp 17245 89
imp 262 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
+ 1366 5808
= 184 17255
imp 17256 89
all 17257
imp 17258 89
imp 17259 1597
all 17260
all 17261
s 16961
* 17263 5
s 17264
= 752 17265
imp 17266 89
all 17267
imp 17268 89
* 1 17265
+ 17270 127
= 17 17271
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
imp 17269 17276
imp 17277 89
imp 17278 89
imp 17262 17279
imp 17280 89
imp 17281 89
imp 262 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
* 341 282
* 1911 599
= 17292 1
* 127 12268
* 142 1137
= 17295 1011
subst 1042 5 12268 3260 5372
refl 17294
law 17298
subst 17296 12268 5 17297 17299
* 1 884
= 1 17295
= 17295 1
* 1207 282
spec 10011 282 10012
= 17292 12902
refl 17291
law 17307
subst 17306 341 1207 10017 17308
= 1 17292
spec 10024 282 10030
subst 17310 17291 17294 17311 17308
subst 17303 17291 17304 17309 17312
subst 17303 17304 17301 17305 17313
subst 17302 17294 17301 17314 17299
subst 17293 17304 17301 17305 17309
subst 17293 17301 17294 17315 17316
subst 17293 17294 163 17300 17317
imp 598 1597
all 17319
all 17320
* 16658 810
s 17322
+ 17323 1
= 17324 16736
imp 17325 89
all 17326
imp 17327 89
+ 16741 17322
= 17 17329
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
imp 17328 17334
imp 17335 89
imp 17336 89
imp 17321 17337
imp 17338 89
imp 17339 89
imp 262 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
s 148
+ 142 183
+ 282 127
s 17351
= 17352 1
+ 51 13559
+ 282 386
= 1 17355
= 17355 1
+ 51 17
+ 142 17358
+ 51 127
+ 282 17360
= 17361 1
+ 51 148
+ 51 17351
= 17364 319
spec 13007 17 13008
refl 17363
law 17367
subst 17365 148 13559 17366 17368
+ 282 319
+ 51 1460
= 17370 17371
spec 13252 51 13253
spec 17372 17 17373
subst 17362 17363 17354 17369 17374
= 17355 1460
= 386 1
+ 17 51
spec 13295 51 13296
+ 127 51
= 1 17380
= 17380 1
s 17128
s 11554
= 17384 208
refl 17383
law 17386
subst 17385 17128 17 17131 17387
addS 17 0
law 17389
subst 17382 17383 183 17388 17390
refl 17378
law 17392
subst 17381 17378 183 17391 17393
subst 17377 17378 17358 17379 17394
refl 17350
law 17396
subst 17376 183 17358 17395 17397
subst 17357 17359 17354 17375 17398
subst 17356 17350 17354 17399 17397
+ 13559 51
+ 127 282
+ 17402 51
= 17403 1
+ 51 142
+ 17 17405
+ 127 319
+ 51 128
= 17407 17408
+ 142 8
+ 5 143
= 17410 17411
all 17412
spec 34 17 3260
spec 17413 51 17414
spec 17409 142 17415
+ 142 51
+ 17 17417
+ 282 51
+ 127 17419
= 17420 128
spec 13007 51 13008
refl 17418
law 17423
subst 17421 17417 17405 17422 17424
+ 17402 1
+ 127 1460
= 17426 17427
= 13772 17410
all 17429
spec 23 17 3260
spec 17430 142 17431
spec 17428 51 17432
subst 17404 17418 17406 17425 17433
subst 17404 17406 17354 17416 17434
s 13559
= 1 17403
+ 13559 0
s 17438
+ 17402 0
s 17440
= 17441 208
add0 13559
law 17443
refl 17439
law 17445
subst 17442 17438 13559 17444 17446
addS 13559 0
law 17448
subst 17404 17439 17436 17447 17449
refl 17401
law 17451
subst 17437 17401 17436 17450 17452
= 17352 208
refl 17349
law 17455
subst 17454 148 13559 17366 17456
subst 17353 17436 17401 17453 17457
subst 17353 17401 17354 17435 17458
subst 17353 17354 17350 17400 17459
+ 810 606
= 184 17461
imp 17462 89
all 17463
imp 17464 89
imp 17465 1382
all 17466
all 17467
+ 606 282
s 17469
* 17470 5
s 17471
= 9784 17472
imp 17473 89
all 17474
imp 17475 89
* 1 17472
+ 17477 9782
= 17 17478
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
imp 17476 17483
imp 17484 89
imp 17485 89
imp 17468 17486
imp 17487 89
imp 17488 89
imp 262 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
+ 1366 777
= 184 17498
imp 17499 89
all 17500
imp 17501 89
imp 17502 1597
all 17503
all 17504
s 1263
* 17506 5
s 17507
= 752 17508
imp 17509 89
all 17510
imp 17511 89
* 1 17508
+ 17513 127
= 17 17514
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 17512 17519
imp 17520 89
imp 17521 89
imp 17505 17522
imp 17523 89
imp 17524 89
imp 262 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
s 17498
= 184 17534
imp 17535 89
all 17536
imp 17537 89
imp 17538 1597
all 17539
all 17540
s 13375
+ 17542 1
s 17506
* 17544 5
s 17545
= 17543 17546
imp 17547 89
all 17548
imp 17549 89
* 1 17546
+ 17551 13375
= 17 17552
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
imp 17550 17557
imp 17558 89
imp 17559 89
imp 17541 17560
imp 17561 89
imp 17562 89
imp 262 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 17533 17571
imp 880 2250
all 17573
all 17574
= 16239 889
imp 17576 89
all 17577
imp 17578 89
+ 894 16237
= 17 17580
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 17579 17585
imp 17586 89
imp 17587 89
imp 17575 17588
imp 17589 89
imp 17590 89
imp 262 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 15925 17599
all 17600
spec 917 282 3260
spec 17601 148 17602
spec 17572 341 17603
= 16771 17508
imp 17605 89
all 17606
imp 17607 89
+ 17513 12865
= 17 17609
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 17608 17614
imp 17615 89
imp 17616 89
imp 17505 17617
imp 17618 89
imp 17619 89
imp 262 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 16354 17628
spec 17629 1 3260
mp 1396 17630 3260
mp 17497 17604 17631
subst 17348 17349 17350 17460 17632
subst 17290 17291 163 17318 17633
intro 17634
mp 17140 3260 3260
intro 17636
intro 17637
mp 17142 3260 17638
intro 17639
dne 17640
mp 17140 17635 17641
intro 17642
mp 1396 3260 3260
intro 17644
intro 17645
mp 17142 3260 17646
intro 17647
dne 17648
mp 1396 17643 17649
intro 17650
mp 17143 17651 3260
mp 17254 3260 17652
intro 17653
gen 17654
mp 17145 17215 17655
intro 17656
dne 17657
intro 17658
gen 17659
intro 17660
gen 17661
mp 17001 17139 17662
intro 17663
gen 17664
gen 17665
gen 17666
mp 1309 16946 17667
intro 17668
imp 17149 1071
all 17670
all 17671
= 649 17155
imp 17673 89
all 17674
imp 17675 89
+ 17160 142
= 17 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 17676 17682
imp 17683 89
imp 17684 89
imp 17672 17685
imp 17686 89
imp 17687 89
imp 262 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17672 17169
imp 17697 89
imp 17698 89
imp 262 17699
imp 17700 89
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 17707 119
imp 17696 17708
all 17709
all 17710
imp 1246 17711
all 17712
imp 266 860
all 17714
all 17715
= 649 249
imp 17717 89
all 17718
imp 17719 89
+ 254 142
= 17 17721
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
imp 17720 17726
imp 17727 89
imp 17728 89
imp 17716 17729
imp 17730 89
imp 17731 89
imp 262 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17716 1168
imp 17741 89
imp 17742 89
imp 262 17743
imp 17744 89
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 119
imp 17740 17752
all 17753
all 17754
ind 1246
imp 17012 1040
spec 1181 17 3260
spec 17757 1 17758
mp 17751 17759 3260
subst 5399 1 51 17760 5468
spec 17757 5 17758
mp 17740 17762 3260
subst 2020 51 1 17761 17763
intro 17764
intro 17765
gen 17766
gen 17767
mp 17755 17756 17768
imp 1316 1482
imp 17770 89
imp 17771 89
imp 262 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
= 17 10000
imp 17781 89
imp 17780 17782
imp 17783 89
imp 17784 89
all 17785
imp 15998 968
all 17787
all 17788
= 752 16006
imp 17790 89
all 17791
imp 17792 89
+ 16011 127
= 17 17794
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 17793 17799
imp 17800 89
imp 17801 89
imp 17789 17802
imp 17803 89
imp 17804 89
imp 262 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 1439 17141
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 17813 17818
imp 880 1382
all 17820
all 17821
imp 17822 1195
imp 17823 89
imp 17824 89
imp 262 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 1656 17182
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17833 17838
all 17839
spec 1217 127 3260
spec 17840 17 17841
spec 17819 5 17842
mp 17696 17843 3260
= 17 12268
imp 17845 89
imp 1439 17846
imp 17847 89
imp 17848 89
all 17849
= 649 16006
imp 17851 89
all 17852
imp 17853 89
+ 16011 142
= 17 17855
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 17854 17860
imp 17861 89
imp 17862 89
imp 17789 17863
imp 17864 89
imp 17865 89
imp 262 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 16043 1382
all 17875
all 17876
= 752 16051
imp 17878 89
all 17879
imp 17880 89
+ 16056 127
= 17 17882
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 17881 17887
imp 17888 89
imp 17889 89
imp 17877 17890
imp 17891 89
imp 17892 89
imp 262 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 15909 17182
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 17901 17906
spec 17211 127 17212
spec 17907 5 17908
mp 17874 17909 3260
= 127 17
= 12876 1
mp 17845 3260 3260
intro 17913
intro 17914
mp 17847 3260 17915
intro 17916
dne 17917
subst 1794 17 12268 17918 12408
= 12876 12902
imp 1411 15742
imp 17921 89
imp 17922 89
imp 262 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
= 6822 5810
imp 17932 89
all 17933
imp 17934 89
+ 5815 282
= 17 17936
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
imp 17935 17941
imp 17942 89
imp 17943 89
imp 15898 17944
imp 17945 89
imp 17946 89
imp 262 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 15909 2020
imp 17955 17956
imp 16079 16699
imp 17958 89
imp 17959 89
imp 262 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
all 17966
imp 17967 89
imp 16090 119
imp 17968 17969
all 17970
spec 17971 5 3260
spec 17957 1 17972
= 127 283
imp 17974 89
imp 17931 17975
mp 17931 3260 3260
intro 17977
intro 17978
mp 17976 3260 17979
intro 17980
dne 17981
mp 17931 17973 17982
mp 1439 3260 3260
intro 17984
intro 17985
mp 17847 3260 17986
intro 17987
dne 17988
mp 1439 17983 17989
refl 283
law 17991
subst 17920 5 1 17990 17992
subst 17912 12268 17 17919 17993
mp 17974 3260 3260
intro 17995
intro 17996
mp 17976 3260 17997
intro 17998
dne 17999
subst 13883 283 17 17994 18000
mp 17911 3260 18001
intro 18002
gen 18003
mp 17850 17910 18004
intro 18005
dne 18006
mp 37 3260 18007
intro 18008
gen 18009
mp 17786 17844 18010
intro 18011
dne 18012
intro 18013
intro 18014
gen 18015
gen 18016
intro 18017
gen 18018
mp 17713 17769 18019
gen 18020
mp 1248 17669 18021
intro 18022
imp 17786 89
= 127 12268
imp 18025 89
imp 1439 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
* 650 17
s 18032
= 7 18033
imp 18034 89
all 18035
imp 18036 89
* 1 18033
+ 18038 5
= 127 18039
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
imp 18037 18044
imp 18045 89
imp 18046 89
all 18047
= 282 274
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
imp 272 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
all 18058
spec 423 5 3260
spec 18059 1 18060
spec 421 127 18061
= 142 12902
imp 18063 89
imp 15909 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
spec 18067 1 3260
= 142 255
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 253 18075
imp 18076 89
= 599 274
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
imp 272 18082
imp 18083 89
= 599 960
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 959 18089
imp 18090 89
imp 18084 18091
imp 1313 18092
all 18093
all 18094
= 184 1318
imp 18096 89
all 18097
imp 18098 89
+ 1323 17
= 142 18100
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
imp 18099 18105
imp 18106 89
imp 18107 89
imp 18095 18108
imp 18109 89
imp 18110 89
imp 18077 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
spec 1437 17 3260
s 15003
= 247 18118
imp 18119 89
all 18120
imp 18121 89
* 1 18118
+ 18123 51
= 127 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18122 18129
imp 18130 89
* 286 142
s 18132
= 1058 18133
imp 18134 89
all 18135
imp 18136 89
* 1 18133
+ 18138 1056
= 282 18139
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
imp 18137 18144
imp 18145 89
imp 834 18146
imp 952 18147
all 18148
all 18149
imp 18150 18047
imp 18151 89
imp 18152 89
imp 18131 18153
imp 18154 89
spec 18114 5 3260
mp 18131 3260 3260
= 752 5808
imp 18158 89
all 18159
imp 18160 89
= 7 471
imp 18162 89
all 18163
imp 18164 89
* 1 471
+ 18166 5
= 599 18167
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 18165 18172
imp 18173 89
* 5158 282
s 18175
= 955 18176
imp 18177 89
all 18178
imp 18179 89
* 1 18176
+ 18181 953
= 599 18182
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 18180 18187
imp 18188 89
imp 18174 18189
imp 18161 18190
* 286 599
s 18192
= 1369 18193
imp 18194 89
all 18195
imp 18196 89
* 1 18193
+ 18198 1367
= 606 18199
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
imp 18197 18204
imp 18205 89
imp 615 18206
imp 16043 18207
all 18208
spec 18209 5 3260
spec 18191 1 18210
imp 7779 11163
imp 11861 18212
= 649 17
imp 18214 89
all 18215
imp 18216 89
imp 123 12024
imp 18217 18218
all 18219
spec 140 6 3260
spec 18220 599 18221
spec 18213 876 18222
mp 952 18223 3260
mp 7767 18224 7796
mp 17149 18211 18225
mp 834 18226 3260
intro 18227
intro 18228
gen 18229
gen 18230
mp 18150 3260 18231
mp 18046 18232 3260
intro 18233
mp 18152 18157 18234
intro 18235
mp 18155 18156 18236
intro 18237
mp 18116 18117 18238
intro 18239
mp 1439 3260 18240
* 17153 17
s 18242
= 1139 18243
imp 18244 89
all 18245
imp 18246 89
* 1 18243
+ 18248 1137
= 127 18249
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
imp 18247 18254
imp 18255 89
= 649 18243
imp 18257 89
all 18258
imp 18259 89
+ 18248 142
= 127 18261
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
imp 18260 18266
imp 18267 89
* 16004 127
s 18269
= 6822 18270
imp 18271 89
all 18272
imp 18273 89
* 1 18270
+ 18275 282
= 142 18276
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 18274 18281
imp 18282 89
= 7 18270
imp 18284 89
all 18285
imp 18286 89
+ 18275 5
= 142 18288
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
imp 18287 18293
imp 18294 89
imp 18295 13883
imp 18283 18296
* 2718 142
s 18298
= 184 18299
imp 18300 89
all 18301
imp 18302 89
* 1 18299
+ 18304 17
= 282 18305
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
imp 18303 18310
imp 18311 89
= 7 18299
imp 18313 89
all 18314
imp 18315 89
+ 18304 5
= 282 18317
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 18316 18322
imp 18323 89
imp 18324 119
imp 18312 18325
all 18326
= 184 471
imp 18328 89
all 18329
imp 18330 89
+ 18166 17
= 599 18332
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 18331 18337
imp 18338 89
imp 18174 119
imp 18339 18340
all 18341
all 18342
= 606 549
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
imp 547 18348
imp 18349 89
= 606 704
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 703 18355
imp 18356 89
imp 18357 119
imp 18350 18358
all 18359
all 18360
all 18361
spec 717 17 3260
spec 18362 5 18363
spec 18343 648 18364
spec 18327 127 18365
spec 18297 12268 18366
mp 18268 18367 3260
= 6822 650
imp 18369 89
all 18370
imp 18371 89
= 2571 876
imp 18373 89
all 18374
imp 18375 89
* 876 127
s 18377
= 7 18378
imp 18379 89
all 18380
imp 18381 89
* 1 18378
+ 18383 5
= 142 18384
imp 18385 89
all 18386
imp 18387 89
imp 18388 89
imp 18382 18389
imp 18390 89
= 847 18270
imp 18392 89
all 18393
imp 18394 89
+ 18275 845
= 142 18396
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
imp 18395 18401
imp 18402 89
imp 18391 18403
imp 18376 18404
imp 17149 18147
all 18406
spec 18407 142 3260
spec 18405 1 18408
spec 107 648 3260
mp 18372 18409 18410
mp 18046 18411 3260
mp 18256 18368 18412
mp 18025 18241 18413
intro 18414
mp 18028 18070 18415
intro 18416
mp 18069 3260 18417
intro 18418
gen 18419
mp 18048 18062 18420
intro 18421
dne 18422
intro 18423
mp 1194 3260 3260
intro 18425
intro 18426
mp 1196 3260 18427
intro 18428
dne 18429
mp 1194 18424 18430
intro 18431
mp 883 3260 3260
intro 18433
intro 18434
mp 1196 3260 18435
intro 18436
dne 18437
mp 883 18432 18438
intro 18439
mp 1197 3260 3260
intro 18441
intro 18442
mp 1199 3260 18443
intro 18444
dne 18445
mp 1197 18440 18446
intro 18447
mp 262 3260 3260
intro 18449
intro 18450
mp 1199 3260 18451
intro 18452
dne 18453
mp 262 18448 18454
intro 18455
mp 1200 18456 3260
mp 18031 3260 18457
intro 18458
gen 18459
mp 1202 3260 18460
intro 18461
dne 18462
mp 18024 3260 18463
intro 18464
gen 18465
mp 1205 3260 18466
intro 18467
dne 18468
intro 18469
gen 18470
gen 18471
gen 18472
mp 1218 18023 18473
intro 18474
= 5 51
= 17 51
= 649 18118
imp 18478 89
all 18479
imp 18480 89
+ 18123 142
= 127 18482
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
imp 18481 18487
imp 18488 89
= 7 18118
imp 18490 89
all 18491
imp 18492 89
+ 18123 5
= 127 18494
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 18493 18499
imp 18500 89
imp 18501 7851
imp 18489 18502
= 184 2539
imp 18504 89
all 18505
imp 18506 89
+ 2544 17
= 142 18508
imp 18509 89
all 18510
imp 18511 89
imp 18512 89
imp 18507 18513
imp 18514 89
imp 5223 119
imp 18515 18516
all 18517
= 599 549
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 547 18523
imp 18524 89
= 599 704
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 703 18530
imp 18531 89
imp 18532 119
imp 18525 18533
all 18534
all 18535
all 18536
spec 717 5 3260
spec 18537 1 18538
spec 715 0 18539
spec 18518 17 18540
spec 18503 51 18541
mp 1167 18542 3260
mp 262 18543 3260
intro 18544
mp 1167 3260 3260
intro 18546
intro 18547
mp 1169 3260 18548
intro 18549
dne 18550
mp 1167 18545 18551
intro 18552
mp 1155 3260 3260
intro 18554
intro 18555
mp 1169 3260 18556
intro 18557
dne 18558
mp 1155 18553 18559
intro 18560
mp 1170 3260 3260
intro 18562
intro 18563
mp 1172 3260 18564
intro 18565
dne 18566
mp 1170 18561 18567
intro 18568
mp 1172 3260 18451
intro 18570
dne 18571
mp 262 18569 18572
intro 18573
mp 1173 18574 3260
mp 18477 3260 18575
intro 18576
gen 18577
mp 1175 3260 18578
intro 18579
dne 18580
mp 18476 3260 18581
intro 18582
gen 18583
mp 1178 3260 18584
intro 18585
dne 18586
intro 18587
gen 18588
gen 18589
mp 1182 18475 18590
intro 18591
= 10023 17
spec 13749 59 3260
* 282 69
= 18595 1
* 10815 5
= 18597 1
= 18597 64
refl 10022
law 18600
subst 18599 1911 127 3260 18601
subst 18598 341 17 3260 18602
= 1 18597
* 282 70
= 10816 18605
* 10824 1
* 599 59
= 18607 18608
all 18609
spec 86 142 3260
spec 18610 5 18611
spec 18606 1 18612
subst 18604 10022 10023 18613 18601
subst 18596 10022 17 18603 18614
mp 18593 18594 18615
intro 18616
mp 13751 3260 18617
intro 18618
gen 18619
mp 344 3260 18620
intro 18621
dne 18622
mp 13717 3260 18623
intro 18624
gen 18625
mp 344 3260 18626
intro 18627
dne 18628
intro 18629
intro 18630
gen 18631
gen 18632
gen 18633
mp 1136 18592 18634
intro 18635
imp 1041 5399
imp 371 18637
all 18638
imp 18639 89
imp 9614 18640
imp 18641 89
imp 18642 89
imp 1718 1543
imp 17751 1000
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 1010 1689
imp 1039 18650
imp 18651 89
imp 18649 18652
imp 18653 89
imp 18654 89
imp 14835 18655
imp 18656 89
imp 18657 89
imp 18644 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18642 18663
imp 18643 1543
imp 18665 89
imp 18664 18666
imp 18667 89
spec 1123 0 3260
mp 18642 3260 3260
intro 18670
dne 18671
intro 18672
mp 18664 3260 18673
mp 18665 18674 12368
intro 18675
mp 18668 18669 18676
intro 18677
mp 1125 3260 18678
intro 18679
imp 1116 89
all 18681
spec 1034 1 3260
spec 1033 5 18683
imp 998 1658
imp 18685 89
imp 18686 89
all 18687
imp 18688 89
imp 1623 1016
imp 1009 18690
imp 18691 89
imp 18689 18692
imp 18693 89
imp 18694 89
imp 1642 18695
imp 18696 89
imp 18697 89
imp 946 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 2201 18703
imp 2201 89
imp 18705 206
imp 18706 89
imp 18704 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
spec 18710 1 3260
mp 1117 3260 14356
mp 1048 3260 3260
intro 18715
dne 18716
intro 18717
mp 1119 18714 18718
intro 18719
mp 1122 18713 18720
intro 18721
mp 18712 3260 18722
intro 18723
gen 18724
mp 18682 18684 18725
intro 18726
dne 18727
mp 1125 3260 18728
intro 18729
mp 18643 18680 18730
intro 18731
dne 18732
gen 18733
gen 18734
mp 1127 18636 18735
intro 18736
imp 1464 945
imp 1396 1000
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
imp 1010 1404
imp 1365 18744
imp 18745 89
imp 18743 18746
imp 18747 89
imp 18748 89
imp 948 18749
imp 18750 89
imp 18751 89
imp 18738 18752
imp 18753 89
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
spec 1034 5 3260
spec 18760 1 18761
imp 1396 1087
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 18767 14649
imp 18768 89
imp 18769 89
imp 1055 18770
imp 18771 89
imp 18772 89
imp 18738 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 1757 89
all 18782
imp 18783 89
imp 14657 89
all 18785
imp 18786 89
spec 18782 5 3260
spec 18785 1 3260
mp 1027 18789 3260
intro 18790
mp 18787 18788 18791
intro 18792
mp 18784 3260 18793
intro 18794
gen 18795
mp 1029 3260 18796
intro 18797
dne 18798
mp 18781 3260 18799
intro 18800
gen 18801
mp 1032 18762 18802
intro 18803
dne 18804
gen 18805
gen 18806
mp 1035 18737 18807
intro 18808
imp 466 18760
all 18810
all 18811
= 7 6
imp 18813 89
all 18814
imp 18815 89
imp 14261 18760
imp 1656 1000
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
imp 1010 1668
imp 1622 18823
imp 18824 89
imp 18822 18825
imp 18826 89
imp 18827 89
imp 948 18828
imp 18829 89
imp 18830 89
imp 1641 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 466 18839
all 18840
spec 18841 208 3260
spec 18817 1 18842
spec 107 208 3260
mp 18816 18843 18844
gen 18845
intro 18846
all 18817
imp 18811 18848
all 18849
= 7 0
imp 18851 89
all 18852
imp 18853 89
imp 18854 1033
all 18855
ind 18811
spec 196 1 3260
imp 112 201
imp 266 18859
spec 11166 0 11167
spec 18860 1 18861
mp 18854 18862 3260
mp 112 18863 12306
mp 195 18858 18864
intro 18865
dne 18866
intro 18867
gen 18868
mp 18856 18857 18869
imp 1052 89
imp 945 1543
imp 14849 5248
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 2407 1016
imp 1009 18878
imp 18879 89
imp 18877 18880
imp 18881 89
imp 18882 89
imp 18872 18883
imp 18884 89
imp 18885 89
imp 14834 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
spec 18758 0 3260
imp 1052 1543
= 64 5
imp 18894 89
imp 17012 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 207 1102
imp 1096 18901
imp 18902 89
imp 18900 18903
imp 18904 89
imp 18905 89
imp 12353 18906
imp 18907 89
imp 18908 89
imp 18893 18909
imp 18910 89
spec 18889 1 3260
mp 18893 3260 12368
imp 17716 306
imp 18914 89
imp 18915 89
imp 262 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 56 89
imp 18924 18925
imp 18926 89
spec 18898 51 3260
spec 317 17 3260
mp 18924 3260 18929
spec 56 1 3260
mp 56 18930 18931
intro 18932
mp 18927 18928 18933
intro 18934
mp 18900 3260 18935
mp 18902 18936 14357
intro 18937
mp 18905 12369 18938
intro 18939
mp 18908 18913 18940
intro 18941
mp 18911 18912 18942
intro 18943
mp 18891 18892 18944
intro 18945
mp 18760 3260 18946
intro 18947
imp 1656 1087
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 1097 1668
imp 1622 18954
imp 18955 89
imp 18953 18956
imp 18957 89
imp 18958 89
imp 1055 18959
imp 18960 89
imp 18961 89
imp 1641 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 14676 89
all 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 510 18976
spec 18977 1 3260
+ 249 1
= 18979 17
imp 18980 89
all 18981
imp 18982 89
= 7 249
imp 18984 89
all 18985
imp 18986 89
= 184 18118
imp 18988 89
all 18989
imp 18990 89
+ 18118 1
= 18992 5
imp 18993 89
all 18994
imp 18995 89
imp 18996 201
imp 18991 18997
s 55
spec 11166 18999 11167
spec 18998 5 19000
= 208 18999
= 6 1
imp 19003 201
spec 125 208 3260
spec 19004 18999 19005
= 1 249
= 249 1
+ 1 51
spec 15 1 3260
spec 14 51 19010
+ 5 51
= 1 19012
= 19012 1
+ 1 0
s 19015
s 12800
= 19017 208
add0 1
law 19019
refl 19016
law 19021
subst 19018 19015 1 19020 19022
addS 1 0
law 19024
subst 19014 19016 208 19023 19025
refl 19009
law 19027
subst 19013 19009 208 19026 19028
= 249 208
refl 18999
law 19031
subst 19030 55 1 18931 19032
subst 19008 208 19009 19029 19033
subst 19008 19009 319 19011 19034
subst 19007 18999 319 19035 19032
subst 19003 19009 319 19011 19029
subst 19003 319 18999 19036 19037
mp 19002 19006 19038
mp 18987 19001 19039
= 2015 17
imp 19041 89
all 19042
imp 19043 89
= 18979 1911
imp 19045 89
all 19046
imp 19047 89
= 18992 10815
imp 19049 89
all 19050
imp 19051 89
= 11609 5
imp 19053 89
all 19054
imp 19055 89
imp 19056 18996
imp 19052 19057
+ 2539 1
= 19059 17
imp 19060 89
all 19061
imp 19062 89
= 19059 5
imp 19064 89
all 19065
imp 19066 89
imp 123 19067
imp 19063 19068
all 19069
spec 140 18999 3260
spec 19070 341 19071
spec 19058 5 19072
= 18992 1879
imp 19074 89
all 19075
imp 19076 89
imp 123 19077
imp 328 19078
imp 1365 19079
= 18992 10824
imp 19081 89
all 19082
imp 19083 89
imp 123 19084
imp 328 19085
imp 1622 19086
all 19087
= 18992 163
imp 19089 89
all 19090
imp 19091 89
imp 123 19092
imp 328 19093
imp 1096 19094
all 19095
all 19096
spec 939 51 3260
spec 19097 127 19098
spec 19088 1 19099
spec 19080 1 19100
imp 944 89
imp 13862 89
imp 19103 2014
spec 646 127 3260
spec 19104 51 19105
mp 19102 19106 3260
mp 1009 19101 19107
= 1011 0
mul0 127
law 19110
subst 19109 0 1 12372 19111
subst 2020 341 0 19112 10879
mp 945 3260 19113
intro 19114
mp 206 19115 12308
intro 19116
mp 5516 12307 19117
mp 332 19108 19118
spec 107 1 3260
mp 107 19119 19120
mp 19048 19073 19121
imp 13672 19056
spec 125 341 3260
spec 19123 5 19124
mp 1098 19125 3260
mp 19044 19122 19126
mp 18983 19040 19127
mp 466 18978 19128
imp 2482 89
all 19130
imp 19131 89
imp 8026 89
all 19133
imp 19134 89
imp 8168 89
all 19136
imp 19137 89
= 386 0
imp 7891 19139
imp 2225 19139
imp 16043 7910
all 19142
all 19143
imp 19144 17890
imp 19145 89
imp 19146 89
imp 262 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19155 2432
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
imp 19160 8015
imp 19161 89
imp 19162 89
imp 19141 19163
imp 19164 89
imp 19165 89
imp 19140 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
spec 19136 183 3260
= 183 0
imp 2231 19173
imp 1579 19173
imp 15998 2250
all 19176
all 19177
imp 19178 17802
imp 19179 89
imp 19180 89
imp 262 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
= 1494 282
imp 19190 89
imp 19189 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 1623 2277
imp 2213 19197
imp 19198 89
imp 19196 19199
imp 19200 89
imp 19201 89
imp 19175 19202
imp 19203 89
imp 19204 89
imp 19174 19205
imp 19206 89
spec 19169 5 3260
mp 2231 3260 3260
intro 19209
dne 19210
intro 19211
mp 19174 3260 19212
mp 1579 3260 3260
intro 19214
dne 19215
intro 19216
mp 19175 3260 19217
imp 17149 1597
all 19219
all 19220
= 17543 17155
imp 19222 89
all 19223
imp 19224 89
+ 17160 13375
= 17 19226
imp 19227 89
all 19228
imp 19229 89
imp 19230 89
imp 19225 19231
imp 19232 89
imp 19233 89
imp 19221 19234
imp 19235 89
imp 19236 89
imp 262 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
* 12902 5
= 19246 142
imp 19247 89
imp 19245 19248
imp 19249 89
spec 19194 12902 3260
= 16239 16006
imp 19252 89
all 19253
imp 19254 89
+ 16011 16237
= 17 19256
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 19255 19261
imp 19262 89
imp 19263 89
imp 19178 19264
imp 19265 89
imp 19266 89
imp 262 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
imp 2304 19275
spec 16310 17 16311
spec 19276 1 19277
mp 1656 19278 3260
mp 19245 3260 19279
* 845 17
= 19281 1
* 599 64
* 606 9964
= 19284 1
= 19284 2272
refl 19283
law 19287
subst 19286 64 127 3260 19288
subst 19285 9782 142 3260 19289
* 1 1137
= 1 19284
* 1 10824
* 5 13037
= 19294 59
refl 19293
law 19296
subst 19295 10824 1137 13040 19297
spec 12906 5 12907
* 1624 5
* 11396 17
= 19301 1494
refl 19300
law 19303
subst 19302 1624 12902 12912 19304
= 1 19301
spec 12919 5 12925
subst 19306 19300 19283 19307 19304
subst 19285 19300 19246 19305 19308
subst 19285 19246 19293 19299 19309
subst 19285 19293 19291 19298 19310
subst 19292 19283 19291 19311 19288
subst 19282 19293 19291 19298 19299
subst 19282 19291 19283 19312 19313
subst 19282 19283 142 19290 19314
mp 19247 19280 19315
intro 19316
mp 19250 19251 19317
intro 19318
mp 19196 3260 19319
mp 2213 3260 3260
= 2272 0
refl 127
law 19323
subst 10409 127 0 3260 19324
mul0 599
law 19326
subst 19322 0 127 19325 19327
= 1 16658
refl 9782
law 19330
subst 19329 9782 142 3260 19331
subst 12081 9782 0 19328 19332
mp 1579 3260 19333
intro 19334
mp 1097 19321 19335
intro 19336
intro 19337
mp 19198 19320 19338
intro 19339
mp 19201 19218 19340
intro 19341
mp 19204 19213 19342
intro 19343
mp 19207 19208 19344
intro 19345
mp 19171 19172 19346
intro 19347
intro 19348
mp 999 3260 3260
intro 19350
intro 19351
mp 18818 3260 19352
intro 19353
dne 19354
mp 999 19349 19355
intro 19356
mp 1656 3260 3260
intro 19358
intro 19359
mp 18818 3260 19360
intro 19361
dne 19362
mp 1656 19357 19363
intro 19364
mp 18819 19365 3260
mp 19138 3260 19366
intro 19367
gen 19368
mp 18821 3260 19369
intro 19370
dne 19371
intro 19372
mp 18824 3260 3260
intro 19374
intro 19375
mp 18826 3260 19376
intro 19377
dne 19378
mp 18824 19373 19379
intro 19380
mp 18822 3260 3260
intro 19382
intro 19383
mp 18826 3260 19384
intro 19385
dne 19386
mp 18822 19381 19387
intro 19388
mp 18827 3260 3260
intro 19390
intro 19391
mp 18829 3260 19392
intro 19393
dne 19394
mp 18827 19389 19395
intro 19396
mp 18829 3260 15515
intro 19398
dne 19399
mp 948 19397 19400
intro 19401
mp 18830 3260 3260
intro 19403
intro 19404
mp 18832 3260 19405
intro 19406
dne 19407
mp 18830 19402 19408
intro 19409
mp 1641 3260 3260
intro 19411
intro 19412
mp 18832 3260 19413
intro 19414
dne 19415
mp 1641 19410 19416
intro 19417
mp 18833 19418 3260
mp 19135 3260 19419
intro 19420
gen 19421
mp 18835 3260 19422
intro 19423
dne 19424
mp 19132 3260 19425
intro 19426
gen 19427
mp 18838 19129 19428
intro 19429
dne 19430
mp 18970 3260 19431
intro 19432
gen 19433
mp 1100 3260 19434
intro 19435
dne 19436
mp 18760 3260 19437
intro 19438
mp 1102 18948 19439
intro 19440
dne 19441
mp 18760 3260 19442
intro 19443
mp 206 3260 3260
intro 19445
dne 19446
intro 19447
intro 19448
mp 18902 18936 19449
intro 19450
mp 18905 12369 19451
intro 19452
mp 18908 18913 19453
intro 19454
mp 18911 18912 19455
intro 19456
mp 18891 18892 19457
intro 19458
mp 18760 3260 19459
intro 19460
mp 207 19444 19461
intro 19462
dne 19463
mp 18760 3260 19464
intro 19465
imp 722 9614
imp 1009 19467
spec 9619 17 9620
spec 19468 51 19469
mp 1096 19470 3260
mp 1052 19471 3260
mp 9605 9606 19472
intro 19473
dne 19474
intro 19475
intro 19476
mp 18902 18936 19477
intro 19478
mp 18905 12369 19479
intro 19480
mp 18908 18913 19481
intro 19482
mp 18911 18912 19483
intro 19484
mp 18891 18892 19485
intro 19486
mp 18760 3260 19487
intro 19488
mp 18871 19466 19489
intro 19490
dne 19491
intro 19492
imp 1973 18976
spec 19494 1 3260
imp 136 201
imp 827 19496
spec 11166 5 11167
spec 19497 17 19498
mp 466 19499 3260
= 752 6
imp 19501 89
all 19502
imp 19503 89
imp 19504 136
spec 355 5 3260
spec 19505 17 19506
mp 673 19507 3260
mp 462 19500 19508
mp 510 19495 19509
intro 19510
gen 19511
mp 18841 19493 19512
intro 19513
gen 19514
intro 19515
gen 19516
mp 18850 18870 19517
mp 18812 18847 19518
gen 19519
mp 1035 18809 19520
intro 19521
* 648 17
+ 19523 1
= 19524 163
imp 19525 89
all 19526
imp 19527 89
= 929 19523
imp 19529 89
all 19530
imp 19531 89
* 650 127
= 1273 19533
imp 19534 89
all 19535
imp 19536 89
+ 19533 1
= 19538 5
imp 19539 89
all 19540
imp 19541 89
= 1273 5
imp 19543 89
all 19544
imp 19545 89
imp 19542 19546
imp 19537 19547
= 17225 17
imp 19549 89
all 19550
imp 19551 89
= 17225 5
imp 19553 89
all 19554
imp 19555 89
imp 123 19556
imp 19552 19557
all 19558
s 163
spec 140 19560 3260
spec 19559 12116 19561
spec 19548 70 19562
+ 161 51
+ 19564 1
= 19565 19523
imp 19566 89
all 19567
imp 19568 89
= 929 19564
imp 19570 89
all 19571
imp 19572 89
+ 1271 51
= 1273 19574
imp 19575 89
all 19576
imp 19577 89
+ 19574 1
= 19579 5
imp 19580 89
all 19581
imp 19582 89
imp 19583 19546
imp 19578 19584
+ 163 51
spec 19559 19586 19561
spec 19585 12116 19587
= 19560 19586
= 928 1
imp 19590 19546
spec 125 19560 3260
spec 19591 19586 19592
+ 51 9938
= 1 19564
= 19564 1
+ 9938 51
+ 2128 1
+ 1 2128
= 19598 19599
spec 15 9938 3260
spec 19600 51 19601
= 19564 19009
refl 19586
law 19604
subst 19603 163 9938 16551 19605
subst 19596 19597 19594 19602 19606
subst 19595 19586 19594 19607 19605
s 9938
+ 2128 51
= 1 19610
= 19610 1
+ 9938 0
s 19613
+ 2128 0
s 19615
= 19616 208
add0 9938
law 19618
refl 19614
law 19620
subst 19617 19613 9938 19619 19621
addS 9938 0
law 19623
subst 19612 19614 19609 19622 19624
refl 19597
law 19626
subst 19611 19597 19609 19625 19627
= 928 208
refl 19560
law 19630
subst 19629 163 9938 16551 19631
subst 19590 19609 19597 19628 19632
subst 19590 19597 19594 19602 19633
subst 19590 19594 19586 19608 19634
mp 19589 19593 19635
mp 19573 19588 19636
+ 161 17
+ 19638 1
= 19639 19523
imp 19640 89
all 19641
imp 19642 89
= 19565 19638
imp 19644 89
all 19645
imp 19646 89
+ 1271 127
= 19579 19648
imp 19649 89
all 19650
imp 19651 89
+ 19648 1
= 19653 5
imp 19654 89
all 19655
imp 19656 89
imp 19657 19583
imp 19652 19658
+ 6196 51
+ 19660 1
= 19661 17
imp 19662 89
all 19663
imp 19664 89
= 19661 5
imp 19666 89
all 19667
imp 19668 89
imp 123 19669
imp 19665 19670
all 19671
+ 163 5
spec 140 19586 3260
spec 19672 19673 19674
spec 19659 12116 19675
= 162 161
imp 19677 89
all 19678
imp 19679 89
+ 1271 1
= 19681 1271
imp 19682 89
all 19683
imp 19684 89
+ 1271 5
= 19579 19686
imp 19687 89
all 19688
imp 19689 89
imp 332 19690
imp 19685 19691
+ 6196 1
= 19693 6196
imp 19694 89
all 19695
imp 19696 89
+ 6196 17
+ 19698 1
+ 6196 5
= 19699 19700
imp 19701 89
all 19702
imp 19703 89
imp 123 19704
imp 19697 19705
all 19706
+ 6239 1
= 19708 127
imp 19709 89
all 19710
imp 19711 89
+ 6239 17
+ 19713 1
= 19714 150
imp 19715 89
all 19716
imp 19717 89
imp 123 19718
imp 19712 19719
all 19720
all 19721
spec 159 163 3260
spec 19722 163 19723
spec 19707 51 19724
spec 19692 5 19725
spec 107 163 3260
mp 19680 19726 19727
mp 328 19728 3260
mp 19647 19676 19729
= 19673 12116
= 19638 1
imp 19732 19657
spec 125 19673 3260
spec 19733 12116 19734
+ 5 9938
= 1 19523
= 19523 1
* 17360 5
* 17405 17
= 19740 1
+ 248 163
+ 15003 161
= 19743 1
+ 5 163
+ 17 161
= 19746 25
refl 19745
law 19748
subst 19747 163 9938 16551 19749
+ 1 161
= 19743 19751
spec 56 5 3260
refl 19742
law 19754
subst 19752 248 5 19753 19755
subst 19744 19745 19736 19750 19756
* 17405 1
+ 55 1011
= 19758 19759
+ 51 5
* 19761 1
+ 55 59
= 19762 19763
all 19764
spec 80 51 3260
spec 19765 127 19766
spec 19760 5 19767
subst 19741 19742 19736 19757 19768
= 19523 1494
= 648 1
spec 12884 51 12885
= 1 17417
= 17417 1
+ 142 0
s 19775
= 19776 208
refl 17384
law 19778
subst 19777 11554 127 11556 19779
addS 127 0
law 19781
subst 19774 17384 386 19780 19782
refl 17380
law 19784
subst 19773 17380 386 19783 19785
subst 19771 17380 17360 19772 19786
refl 12116
law 19788
subst 19770 386 17360 19787 19789
subst 19738 19739 19736 19769 19790
subst 19737 12116 19736 19791 19789
+ 9938 5
spec 19600 5 19601
= 19638 42
refl 19673
law 19796
subst 19795 163 9938 16551 19797
subst 19732 19793 19736 19794 19798
subst 19732 19736 12116 19792 19799
mp 19731 19735 19800
mp 19643 19730 19801
mp 19569 19637 19802
mp 19532 19563 19803
= 6822 142
imp 19805 89
all 19806
imp 19807 89
= 19538 1911
imp 19809 89
all 19810
imp 19811 89
imp 136 19812
imp 19808 19813
= 2571 282
imp 19815 89
all 19816
imp 19817 89
* 876 17
+ 19819 1
= 19820 1879
imp 19821 89
all 19822
imp 19823 89
imp 123 19824
imp 19818 19825
all 19826
* 1412 17
+ 19828 1
= 19829 163
imp 19830 89
all 19831
imp 19832 89
imp 123 19833
imp 16153 19834
all 19835
all 19836
spec 172 386 3260
spec 19837 17 19838
spec 19827 5 19839
spec 19814 1 19840
mp 927 19841 3260
mp 123 19842 3260
mp 19528 19804 19843
intro 19844
intro 19845
intro 19846
gen 19847
gen 19848
gen 19849
gen 19850
mp 940 19522 19851
intro 19852
imp 1206 89
all 19854
imp 19855 89
imp 921 19856
all 19857
imp 1179 89
all 19859
imp 19860 89
ind 921
spec 19859 51 3260
spec 317 1 3260
mp 317 19863 19864
intro 19865
mp 19861 19862 19866
imp 17707 89
all 19868
imp 19869 89
spec 19868 1494 3260
s 7423
+ 19872 1
= 19873 17155
imp 19874 89
all 19875
imp 19876 89
+ 17160 7423
= 17 19878
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
imp 19877 19883
imp 19884 89
imp 19885 89
imp 17672 19886
imp 19887 89
imp 19888 89
imp 262 19889
imp 19890 89
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
imp 1085 19897
s 12944
+ 19899 1
= 19900 889
imp 19901 89
all 19902
imp 19903 89
+ 894 12944
= 17 19905
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 19904 19910
imp 19911 89
imp 19912 89
imp 16949 19913
imp 19914 89
imp 19915 89
imp 262 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
all 19922
imp 19923 89
imp 1262 19924
all 19925
spec 917 17 3260
spec 19926 5 19927
spec 19898 1 19928
mp 875 19929 3260
mp 914 19871 19930
intro 19931
mp 19870 3260 19932
intro 19933
gen 19934
mp 920 3260 19935
intro 19936
dne 19937
intro 19938
gen 19939
mp 19858 19867 19940
gen 19941
mp 923 19853 19942
intro 19943
s 10675
+ 19945 1
= 19946 17155
imp 19947 89
all 19948
imp 19949 89
+ 17160 10675
= 17 19951
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
imp 19950 19956
imp 19957 89
imp 19958 89
imp 17672 19959
imp 19960 89
imp 19961 89
imp 262 19962
imp 19963 89
imp 19964 89
all 19965
imp 19966 89
imp 19967 89
all 19968
imp 19969 89
s 10773
+ 19971 1
= 19972 16006
imp 19973 89
all 19974
imp 19975 89
+ 16011 10773
= 17 19977
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
imp 19976 19982
imp 19983 89
imp 19984 89
imp 17789 19985
imp 19986 89
imp 19987 89
imp 262 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
= 7 468
imp 19997 89
all 19998
imp 19999 89
* 1 468
+ 20001 5
= 599 20002
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
imp 20000 20007
imp 20008 89
imp 20009 281
imp 15998 20010
all 20011
all 20012
imp 20013 89
imp 19984 20014
imp 20015 89
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
all 20020
imp 615 281
imp 16043 20022
all 20023
all 20024
imp 20025 89
imp 17889 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
= 810 779
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
imp 776 20039
imp 20040 89
imp 20041 281
imp 770 20042
all 20043
all 20044
imp 20045 89
imp 766 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
all 20052
imp 20053 89
all 20054
all 20055
spec 802 5 3260
spec 20056 1 20057
spec 800 386 20058
spec 20034 2128 20059
* 599 777
s 20061
+ 20062 1
= 20063 16051
imp 20064 89
all 20065
imp 20066 89
+ 16056 20061
= 17 20068
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
imp 20067 20073
imp 20074 89
imp 20075 89
imp 17877 20076
imp 20077 89
imp 20078 89
imp 262 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 16101 1597
all 20088
all 20089
* 606 810
s 20091
+ 20092 1
= 20093 16106
imp 20094 89
all 20095
imp 20096 89
+ 16111 20091
= 17 20098
imp 20099 89
all 20100
imp 20101 89
imp 20102 89
imp 20097 20103
imp 20104 89
imp 20105 89
imp 20090 20106
imp 20107 89
imp 20108 89
imp 262 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
all 20115
imp 20116 89
= 127 255
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
imp 253 20122
imp 20123 89
= 282 1374
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
imp 1373 20129
imp 20130 89
imp 18055 20131
imp 16043 20132
all 20133
all 20134
= 127 20068
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 20067 20140
imp 20141 89
imp 20142 89
imp 20135 20143
imp 20144 89
imp 20145 89
imp 20124 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
spec 20115 5 3260
spec 20149 1 3260
= 319 876
imp 20154 89
all 20155
imp 20156 89
= 319 1412
imp 20158 89
all 20159
imp 20160 89
imp 5426 18501
imp 20161 20162
spec 20012 0 3260
spec 20163 51 20164
spec 323 282 3260
mp 20157 20165 20166
mp 2552 20167 3260
mp 262 3260 20168
= 5 606
imp 20170 89
* 286 282
s 20172
= 955 20173
imp 20174 89
all 20175
imp 20176 89
* 1 20173
+ 20178 953
= 599 20179
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
imp 20177 20184
imp 20185 89
+ 286 1
= 20187 5808
imp 20188 89
all 20189
imp 20190 89
+ 5158 1
= 20192 2637
imp 20193 89
all 20194
imp 20195 89
= 7 5160
imp 20197 89
all 20198
imp 20199 89
+ 5165 5
= 606 20201
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
imp 20200 20206
imp 20207 89
imp 20208 5188
imp 20196 20209
imp 786 20009
imp 16101 20211
all 20212
spec 20213 6 3260
spec 20210 13268 20214
= 20192 6
imp 20216 89
all 20217
imp 20218 89
imp 11163 20219
spec 190 6 3260
spec 20220 606 20221
mp 1313 20222 3260
mp 20191 20215 20223
= 1369 5160
imp 20225 89
all 20226
imp 20227 89
+ 5165 1367
= 606 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20228 20234
imp 20235 89
imp 3493 20236
imp 11886 20237
* 286 606
s 20239
= 1584 20240
imp 20241 89
all 20242
imp 20243 89
* 1 20240
+ 20245 1582
= 777 20246
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
imp 20244 20251
imp 20252 89
imp 786 20253
imp 5804 20254
all 20255
spec 20256 5 3260
spec 20238 1 20257
mp 1313 20258 3260
all 20213
imp 16157 820
all 20261
all 20262
= 752 2637
imp 20264 89
all 20265
imp 20266 89
imp 711 3493
imp 20267 20268
imp 20263 20269
= 184 7318
imp 20271 89
all 20272
imp 20273 89
imp 2925 786
imp 20274 20275
all 20276
all 20277
imp 20009 786
imp 16101 20279
imp 20278 20280
all 20281
imp 3603 819
imp 598 20283
all 20284
all 20285
imp 615 819
imp 827 20287
imp 20286 20288
all 20289
all 20290
= 1366 608
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
imp 605 20296
imp 20297 89
imp 3926 20298
imp 598 20299
all 20300
all 20301
= 777 730
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
imp 728 20307
imp 20308 89
imp 20309 2925
imp 827 20310
imp 20302 20311
all 20312
all 20313
all 20314
imp 4177 615
imp 598 20316
all 20317
all 20318
imp 834 3603
imp 827 20320
imp 20319 20321
all 20322
all 20323
all 20324
all 20325
= 2566 812
imp 20327 89
all 20328
imp 20329 89
imp 20330 89
imp 809 20331
imp 20332 89
imp 20333 615
imp 598 20334
all 20335
all 20336
= 2234 608
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
imp 605 20342
imp 20343 89
imp 834 20344
imp 827 20345
imp 20337 20346
all 20347
all 20348
all 20349
all 20350
all 20351
spec 843 282 3260
spec 20352 142 20353
spec 20326 127 20354
spec 20315 17 20355
spec 20291 1412 20356
spec 20282 5 20357
spec 20270 1 20358
mp 20260 20359 3260
mp 15998 20360 3260
mp 281 20361 3260
mp 20009 20259 20362
mp 20186 20224 20363
intro 20364
= 25 777
imp 20366 89
all 20367
imp 20368 89
imp 2021 11163
imp 136 20370
spec 225 5 3260
spec 20371 606 20372
spec 19505 606 19506
mp 15998 20374 3260
mp 20369 20373 20375
mp 20171 20376 3260
mp 1313 20365 20377
mp 967 3260 20378
intro 20379
* 17 1366
s 20381
+ 20382 1
s 6
* 20384 142
s 20385
= 20383 20386
imp 20387 89
all 20388
imp 20389 89
* 1 20386
+ 20391 20381
= 282 20392
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
imp 20390 20397
imp 20398 89
subst 1042 5 606 3260 5372
* 7035 142
s 20401
= 1369 20402
imp 20403 89
all 20404
imp 20405 89
* 1 20402
+ 20407 1367
= 282 20408
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
imp 20406 20413
imp 20414 89
* 5808 127
s 20416
= 7 20417
imp 20418 89
all 20419
imp 20420 89
* 1 20417
+ 20422 5
= 142 20423
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
imp 20421 20428
imp 20429 89
= 2565 20417
imp 20431 89
all 20432
imp 20433 89
+ 20422 606
= 142 20435
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
imp 20434 20440
imp 20441 89
* 2637 142
s 20443
= 6871 20444
imp 20445 89
all 20446
imp 20447 89
* 1 20444
+ 20449 777
= 282 20450
imp 20451 89
all 20452
imp 20453 89
imp 20454 89
imp 20448 20455
imp 20456 89
= 7 20444
imp 20458 89
all 20459
imp 20460 89
+ 20449 5
= 282 20462
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
imp 20461 20467
imp 20468 89
imp 20469 12208
imp 20457 20470
* 3280 282
s 20472
= 184 20473
imp 20474 89
all 20475
imp 20476 89
* 1 20473
+ 20478 17
= 599 20479
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
imp 20477 20484
imp 20485 89
= 7 20473
imp 20487 89
all 20488
imp 20489 89
+ 20478 5
= 599 20491
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
imp 20490 20496
imp 20497 89
imp 20498 119
imp 20486 20499
all 20500
spec 5447 606 5461
spec 20501 599 20502
spec 20471 1 20503
* 5808 282
s 20505
= 2565 20506
imp 20507 89
all 20508
imp 20509 89
* 1 20506
+ 20511 606
= 599 20512
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
imp 20510 20517
imp 20518 89
= 6871 5808
imp 20520 89
all 20521
imp 20522 89
= 6964 2637
imp 20524 89
all 20525
imp 20526 89
* 2637 599
s 20528
= 7 20529
imp 20530 89
all 20531
imp 20532 89
* 1 20529
+ 20534 5
= 606 20535
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
imp 20533 20540
imp 20541 89
imp 20542 20469
imp 20527 20543
spec 20213 606 3260
spec 20544 599 20545
spec 107 1412 3260
mp 20523 20546 20547
mp 20519 20548 3260
mp 20442 20504 20549
= 184 512
imp 20551 89
all 20552
imp 20553 89
* 1 512
+ 20555 17
= 282 20556
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
imp 20554 20561
imp 20562 89
subst 20563 5 606 3260 3260
mp 20430 20550 20564
subst 20415 599 1 20565 3260
subst 20399 606 5 20400 20566
mp 967 3260 20567
intro 20568
mp 20171 20380 20569
intro 20570
dne 20571
intro 20572
intro 20573
gen 20574
gen 20575
mp 17789 3260 20576
mp 19984 20577 3260
intro 20578
mp 19987 20169 20579
intro 20580
mp 19990 20153 20581
intro 20582
mp 20151 20152 20583
intro 20584
intro 20585
mp 20013 3260 3260
intro 20587
intro 20588
mp 20015 3260 20589
intro 20590
dne 20591
mp 20013 20586 20592
intro 20593
mp 19984 3260 3260
intro 20595
intro 20596
mp 20015 3260 20597
intro 20598
dne 20599
mp 19984 20594 20600
intro 20601
mp 20016 20602 3260
mp 20117 3260 20603
intro 20604
gen 20605
mp 20018 3260 20606
intro 20607
dne 20608
mp 20087 3260 20609
intro 20610
gen 20611
mp 20021 20060 20612
intro 20613
dne 20614
intro 20615
mp 766 3260 3260
intro 20617
intro 20618
mp 865 3260 20619
intro 20620
dne 20621
mp 766 20616 20622
intro 20623
mp 863 3260 3260
intro 20625
intro 20626
mp 865 3260 20627
intro 20628
dne 20629
mp 863 20624 20630
intro 20631
mp 866 3260 3260
intro 20633
intro 20634
mp 868 3260 20635
intro 20636
dne 20637
mp 866 20632 20638
intro 20639
mp 868 3260 18451
intro 20641
dne 20642
mp 262 20640 20643
intro 20644
mp 869 20645 3260
mp 19996 3260 20646
intro 20647
gen 20648
mp 871 3260 20649
intro 20650
dne 20651
mp 19970 3260 20652
intro 20653
gen 20654
mp 874 3260 20655
intro 20656
dne 20657
intro 20658
gen 20659
gen 20660
gen 20661
mp 918 19944 20662
intro 20663
* 386 606
s 20665
= 7 20666
imp 20667 89
all 20668
imp 20669 89
* 1 20666
+ 20671 5
= 777 20672
imp 20673 89
all 20674
imp 20675 89
imp 20676 89
imp 20670 20677
imp 20678 89
imp 20679 89
all 20680
spec 5632 5 5645
= 184 20666
imp 20683 89
all 20684
imp 20685 89
+ 20671 17
= 777 20687
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
imp 20686 20692
imp 20693 89
* 648 777
s 20695
= 7 20696
imp 20697 89
all 20698
imp 20699 89
* 1 20696
+ 20701 5
= 810 20702
imp 20703 89
all 20704
imp 20705 89
imp 20706 89
imp 20700 20707
imp 20708 89
* 648 599
s 20710
= 184 20711
imp 20712 89
all 20713
imp 20714 89
* 1 20711
+ 20716 17
= 606 20717
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
imp 20715 20722
imp 20723 89
= 7 20711
imp 20725 89
all 20726
imp 20727 89
+ 20716 5
= 606 20729
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
imp 20728 20734
imp 20735 89
imp 20736 119
imp 20724 20737
* 650 606
s 20739
= 184 20740
imp 20741 89
all 20742
imp 20743 89
* 1 20740
+ 20745 17
= 777 20746
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
imp 20744 20751
imp 20752 89
= 7 20740
imp 20754 89
all 20755
imp 20756 89
+ 20745 5
= 777 20758
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
imp 20757 20763
imp 20764 89
imp 20765 119
imp 20753 20766
all 20767
spec 5344 17 5365
spec 20768 1 20769
spec 20738 5 20770
= 752 142
imp 20772 89
all 20773
imp 20774 89
= 649 282
imp 20776 89
all 20777
imp 20778 89
imp 20709 20736
imp 20779 20780
imp 770 20275
all 20782
spec 20783 17 3260
spec 20781 1 20784
mp 20775 20785 3260
mp 20679 20786 3260
mp 18174 20771 20787
mp 18339 20788 3260
subst 20709 1 5 20789 3260
mp 20694 3260 20790
intro 20791
gen 20792
mp 20681 20682 20793
intro 20794
dne 20795
intro 20796
intro 20797
intro 20798
gen 20799
gen 20800
gen 20801
gen 20802
gen 20803
gen 20804
gen 20805
mp 844 20664 20806
intro 20807
imp 451 371
imp 332 20809
all 20810
+ 282 17
+ 20812 1
= 20813 5
imp 20814 89
all 20815
imp 20816 89
imp 20817 89
imp 20811 20818
imp 20819 89
imp 20820 89
imp 332 20821
imp 20822 89
imp 20823 89
all 20824
+ 599 127
+ 20826 1
= 20827 5
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
imp 374 20832
imp 20833 89
imp 20834 89
imp 332 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
spec 384 128 3260
spec 20840 5 20841
imp 819 281
imp 952 20843
all 20844
all 20845
imp 20846 89
imp 1230 20847
imp 20848 89
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 786 737
imp 770 20856
all 20857
all 20858
imp 20859 89
all 20860
imp 15041 371
imp 332 20862
all 20863
imp 819 737
imp 952 20865
all 20866
all 20867
imp 20868 89
all 20869
imp 20870 89
imp 12076 20871
imp 20864 20872
imp 332 20873
imp 2925 737
imp 598 20875
all 20876
all 20877
imp 20878 89
all 20879
imp 20880 89
imp 15156 20881
imp 374 20882
imp 332 20883
all 20884
= 1581 608
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
imp 605 20890
imp 20891 89
imp 20892 737
imp 598 20893
all 20894
all 20895
imp 20896 89
all 20897
imp 20898 89
imp 7779 20899
imp 374 20900
imp 332 20901
all 20902
all 20903
spec 750 142 3260
spec 20904 127 20905
spec 20885 17 20906
spec 20874 1 20907
mp 332 20908 3260
mp 20811 20909 3260
= 1460 20812
imp 20911 89
all 20912
imp 20913 89
= 1573 20826
imp 20915 89
all 20916
imp 20917 89
imp 20831 12076
imp 20918 20919
imp 123 15156
imp 15120 20921
all 20922
spec 140 142 3260
spec 20923 13640 20924
spec 20920 1 20925
= 13640 13640
spec 20912 5 3260
refl 13640
law 20929
mp 20927 20928 20930
intro 20931
mp 20914 20926 20932
mp 20817 20933 3260
mp 13862 20910 20934
= 6822 1318
imp 20936 89
all 20937
imp 20938 89
+ 1323 282
= 17 20940
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
imp 20939 20945
imp 20946 89
imp 2925 281
imp 1313 20948
all 20949
all 20950
imp 20951 89
imp 20947 20952
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
s 19533
= 649 20961
imp 20962 89
all 20963
imp 20964 89
* 1 20961
+ 20966 142
= 5 20967
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
imp 20965 20972
imp 20973 89
= 142 20002
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
imp 20000 20979
imp 20980 89
= 127 20002
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
imp 20000 20986
imp 20987 89
imp 20981 20988
imp 952 20989
all 20990
all 20991
imp 20992 89
imp 20974 20993
imp 20994 89
imp 20995 89
all 20996
imp 15041 503
imp 332 20998
all 20999
imp 12080 584
imp 332 21001
all 21002
* 876 142
s 21004
= 184 21005
imp 21006 89
all 21007
imp 21008 89
* 1 21005
+ 21010 17
= 5 21011
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
imp 21009 21016
imp 21017 89
= 282 608
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 605 21023
imp 21024 89
imp 21025 622
imp 1313 21026
all 21027
all 21028
imp 21029 89
imp 21018 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
imp 367 21035
imp 21003 21036
imp 580 21037
imp 367 455
imp 332 21039
all 21040
= 5 18332
imp 21042 89
all 21043
imp 21044 89
imp 21045 89
imp 18331 21046
imp 21047 89
= 599 779
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
imp 776 21053
imp 21054 89
= 127 779
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
imp 776 21060
imp 21061 89
imp 21055 21062
imp 598 21063
all 21064
all 21065
imp 21066 89
imp 21048 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 451 21072
imp 21041 21073
imp 447 21074
all 21075
spec 638 1 3260
spec 637 5 21077
spec 21076 127 21078
spec 21038 17 21079
mp 328 21080 3260
mp 21000 21081 3260
= 20827 17
imp 21083 89
all 21084
imp 21085 89
= 128 20826
imp 21087 89
all 21088
imp 21089 89
+ 606 142
= 143 21091
imp 21092 89
all 21093
imp 21094 89
+ 21091 1
= 21096 5
imp 21097 89
all 21098
imp 21099 89
imp 21100 722
imp 21095 21101
spec 14796 20812 14797
spec 21102 5 21103
+ 17 282
= 21105 20812
spec 21088 282 3260
spec 13295 282 13296
mp 21106 21107 21108
intro 21109
mp 21090 21104 21110
mp 21086 21111 3260
mp 132 21082 21112
= 2571 1414
imp 21114 89
all 21115
imp 21116 89
+ 1419 599
= 17 21118
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
imp 21117 21123
imp 21124 89
imp 3603 281
imp 1408 21126
all 21127
all 21128
imp 21129 89
imp 21125 21130
imp 21131 89
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
all 21136
imp 21137 89
spec 21136 1 3260
imp 819 20988
imp 952 21140
all 21141
all 21142
imp 21143 89
imp 20974 21144
imp 21145 89
spec 20955 17 3260
mp 20974 3260 3260
= 282 3486
imp 21149 89
all 21150
imp 21151 89
imp 21152 89
imp 3485 21153
imp 21154 89
= 142 3486
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
imp 3485 21160
imp 21161 89
imp 21155 21162
imp 11861 21163
= 282 779
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
imp 776 21169
imp 21170 89
imp 21055 21171
imp 1408 21172
all 21173
spec 21174 5 3260
spec 21164 1 21175
mp 952 21176 3260
= 7 3795
imp 21178 89
all 21179
imp 21180 89
+ 3800 5
= 1366 21182
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
imp 21181 21187
imp 21188 89
imp 21189 21155
imp 11861 21190
imp 3603 21055
imp 1408 21192
all 21193
spec 21194 5 3260
spec 21191 1 21195
mp 952 21196 3260
mp 819 21197 3260
mp 20981 21177 21198
intro 21199
intro 21200
gen 21201
gen 21202
mp 21143 21148 21203
intro 21204
mp 21146 21147 21205
intro 21206
mp 20957 21139 21207
intro 21208
intro 21209
mp 20992 3260 3260
intro 21211
intro 21212
mp 20994 3260 21213
intro 21214
dne 21215
mp 20992 21210 21216
intro 21217
intro 21148
intro 21219
mp 20994 3260 21220
intro 21221
dne 21222
mp 20974 21218 21223
intro 21224
mp 20995 21225 3260
mp 21138 3260 21226
intro 21227
gen 21228
mp 20997 21113 21229
intro 21230
dne 21231
mp 20960 3260 21232
intro 21233
gen 21234
mp 20861 20935 21235
intro 21236
dne 21237
intro 21238
mp 20817 3260 3260
intro 21240
intro 21241
mp 20819 3260 21242
intro 21243
dne 21244
mp 20817 21239 21245
intro 21246
mp 20811 3260 3260
intro 21248
intro 21249
mp 20819 3260 21250
intro 21251
dne 21252
mp 20811 21247 21253
intro 21254
mp 20820 3260 3260
intro 21256
intro 21257
mp 20822 3260 21258
intro 21259
dne 21260
mp 20820 21255 21261
intro 21262
mp 332 3260 3260
intro 21264
intro 21265
mp 20822 3260 21266
intro 21267
dne 21268
mp 332 21263 21269
intro 21270
mp 20823 21271 3260
mp 20855 3260 21272
intro 21273
gen 21274
mp 20825 20842 21275
intro 21276
dne 21277
gen 21278
gen 21279
gen 21280
gen 21281
mp 803 20808 21282
intro 21283
imp 786 20988
imp 2062 21285
all 21286
all 21287
imp 21288 89
all 21289
imp 21290 89
imp 367 21291
all 21292
spec 21292 5 3260
mp 11028 21294 11054
intro 21295
= 184 648
imp 21297 89
all 21298
imp 21299 89
imp 21300 21285
all 21301
all 21302
imp 21303 89
all 21304
imp 21305 89
imp 510 21306
imp 21292 21307
all 21308
imp 266 738
all 21310
all 21311
imp 21312 89
all 21313
imp 21314 89
imp 5961 21315
ind 21292
= 0 274
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 272 21322
imp 21323 89
imp 20009 21324
imp 266 21325
all 21326
all 21327
spec 21313 0 3260
= 184 17
imp 21330 89
all 21331
imp 21332 89
spec 196 5 3260
= 752 0
imp 21335 89
all 21336
imp 21337 89
imp 112 11163
imp 21338 21339
spec 18220 0 18221
spec 21340 5 21341
mp 266 21342 3260
mp 5961 21343 5963
mp 21333 21334 21344
intro 21345
dne 21346
intro 21347
intro 21348
gen 21349
gen 21350
mp 21328 21329 21351
intro 21352
intro 21353
mp 21316 21317 21354
mp 367 3260 3260
= 184 650
imp 21357 89
all 21358
imp 21359 89
imp 819 622
imp 21360 21361
all 21362
all 21363
imp 21364 89
all 21365
imp 21366 89
imp 3493 89
all 21368
spec 5708 5 5721
imp 2925 21062
imp 880 21371
all 21372
all 21373
imp 21374 89
all 21375
imp 21376 89
* 648 282
s 21378
= 184 21379
imp 21380 89
all 21381
imp 21382 89
* 1 21379
+ 21384 17
= 5 21385
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
imp 21383 21390
imp 21391 89
imp 21171 21062
imp 770 21393
all 21394
all 21395
imp 21396 89
imp 21392 21397
imp 21398 89
imp 21399 89
all 21400
imp 15041 2113
imp 332 21402
all 21403
= 184 5690
imp 21405 89
all 21406
imp 21407 89
+ 5695 17
= 5 21409
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
imp 21408 21414
imp 21415 89
= 599 812
imp 21417 89
all 21418
imp 21419 89
imp 21420 89
imp 809 21421
imp 21422 89
= 127 812
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
imp 809 21428
imp 21429 89
imp 21423 21430
imp 952 21431
all 21432
all 21433
imp 21434 89
imp 21416 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 15041 21440
imp 21404 21441
imp 5928 21442
imp 367 2499
imp 332 21444
all 21445
= 5 20687
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 20686 21451
imp 21452 89
= 606 2918
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
imp 2916 21458
imp 21459 89
= 127 2918
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
imp 2916 21465
imp 21466 89
imp 21460 21467
imp 598 21468
all 21469
all 21470
imp 21471 89
imp 21453 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 12080 21477
imp 21446 21478
imp 11242 21479
all 21480
= 777 608
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 605 21486
imp 21487 89
imp 21488 622
imp 598 21489
all 21490
all 21491
imp 21492 89
imp 594 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 367 21498
imp 587 21499
imp 580 21500
all 21501
all 21502
spec 638 5 3260
spec 21503 127 21504
spec 21481 17 21505
spec 21443 1 21506
mp 447 21507 3260
= 8 606
imp 21509 89
all 21510
imp 21511 89
imp 21512 2113
imp 332 21513
spec 21514 1 3260
mp 332 21515 3260
= 143 599
imp 21517 89
all 21518
imp 21519 89
imp 13862 123
imp 11134 21521
spec 140 1 3260
spec 139 127 21523
spec 21522 282 21524
mp 451 21525 3260
mp 21520 21526 3260
mp 12080 21516 21527
intro 21528
intro 21529
gen 21530
mp 458 21508 21531
= 2227 142
imp 21533 89
all 21534
imp 21535 89
imp 7779 123
imp 20369 21537
spec 139 599 21523
spec 21538 127 21539
= 8 777
imp 21541 89
all 21542
imp 21543 89
imp 5627 21544
= 8 810
imp 21546 89
all 21547
imp 21548 89
imp 819 21549
all 21550
= 8 1366
imp 21552 89
all 21553
imp 21554 89
imp 5639 21555
all 21556
all 21557
spec 643 599 3260
spec 21558 282 21559
spec 21551 17 21560
spec 21545 1 21561
mp 3493 21562 3260
mp 21512 21540 21563
mp 21536 21564 3260
mp 451 21532 21565
imp 3603 21430
imp 17149 21567
all 21568
all 21569
imp 21570 89
all 21571
imp 21572 89
spec 21571 1 3260
= 5 282
imp 21575 89
= 752 606
imp 21577 89
all 21578
imp 21579 89
= 599 5333
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 5332 21585
imp 21586 89
= 142 5333
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
imp 5332 21592
imp 21593 89
imp 21587 21594
imp 21580 21595
= 282 2918
imp 21597 89
all 21598
imp 21599 89
imp 21600 89
imp 2916 21601
imp 21602 89
imp 21460 21603
imp 1313 21604
all 21605
spec 21606 5 3260
spec 21596 1 21607
mp 770 21608 3260
= 7 4092
imp 21610 89
all 21611
imp 21612 89
+ 4097 5
= 1581 21614
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
imp 21613 21619
imp 21620 89
imp 21621 21587
imp 21580 21622
imp 3926 21460
imp 1313 21624
all 21625
spec 21626 5 3260
spec 21623 1 21627
mp 770 21628 3260
mp 2925 21629 3260
mp 21171 21609 21630
intro 21631
spec 20371 282 20372
spec 19505 282 19506
mp 880 21634 3260
mp 11139 21633 21635
mp 21576 21636 3260
mp 770 21632 21637
mp 21062 3260 21638
intro 21639
* 6 777
s 21641
= 184 21642
imp 21643 89
all 21644
imp 21645 89
* 1 21642
+ 21647 17
= 142 21648
imp 21649 89
all 21650
imp 21651 89
imp 21652 89
imp 21646 21653
imp 21654 89
subst 1042 5 282 3260 5372
* 876 810
s 21657
= 7 21658
imp 21659 89
all 21660
imp 21661 89
* 1 21658
+ 21663 5
= 1366 21664
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
imp 21662 21669
imp 21670 89
= 7 2735
imp 21672 89
all 21673
imp 21674 89
+ 2740 5
= 142 21676
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
imp 21675 21681
imp 21682 89
= 649 21658
imp 21684 89
all 21685
imp 21686 89
+ 21663 142
= 1366 21688
imp 21689 89
all 21690
imp 21691 89
imp 21692 89
imp 21687 21693
imp 21694 89
= 6822 2704
imp 21696 89
all 21697
imp 21698 89
+ 2709 282
= 1581 21700
imp 21701 89
all 21702
imp 21703 89
imp 21704 89
imp 21699 21705
imp 21706 89
= 7 2704
imp 21708 89
all 21709
imp 21710 89
+ 2709 5
= 1581 21712
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
imp 21711 21717
imp 21718 89
imp 21719 13883
imp 21707 21720
= 184 6892
imp 21722 89
all 21723
imp 21724 89
+ 6897 17
= 2234 21726
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
imp 21725 21731
imp 21732 89
= 7 6892
imp 21734 89
all 21735
imp 21736 89
+ 6897 5
= 2234 21738
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
imp 21737 21743
imp 21744 89
imp 21745 119
imp 21733 21746
all 21747
* 386 2234
s 21749
= 184 21750
imp 21751 89
all 21752
imp 21753 89
* 1 21750
+ 21755 17
= 2578 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 21754 21761
imp 21762 89
= 7 21750
imp 21764 89
all 21765
imp 21766 89
+ 21755 5
= 2578 21768
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
imp 21767 21773
imp 21774 89
imp 21775 119
imp 21763 21776
all 21777
all 21778
= 2566 549
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
imp 547 21784
imp 21785 89
= 2566 704
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
imp 703 21791
imp 21792 89
imp 21793 119
imp 21786 21794
all 21795
all 21796
all 21797
spec 717 810 3260
spec 21798 777 21799
spec 21779 282 21800
spec 21748 127 21801
spec 21721 1 21802
mp 21695 21803 3260
mp 21671 21804 3260
subst 21683 127 1 21805 3260
intro 21806
* 6 1366
s 21808
= 184 21809
imp 21810 89
all 21811
imp 21812 89
* 1 21809
+ 21814 17
= 1581 21815
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
imp 21813 21820
imp 21821 89
subst 2500 282 5 21656 5917
subst 21822 5 282 21823 3260
mp 21671 21807 21824
subst 21655 282 5 21656 21825
mp 21062 3260 21826
intro 21827
mp 21576 21640 21828
intro 21829
dne 21830
intro 21831
intro 21832
gen 21833
gen 21834
mp 21374 21574 21835
intro 21836
intro 21837
mp 21396 3260 3260
intro 21839
intro 21840
mp 21398 3260 21841
intro 21842
dne 21843
mp 21396 21838 21844
intro 21845
mp 21392 3260 3260
intro 21847
intro 21848
mp 21398 3260 21849
intro 21850
dne 21851
mp 21392 21846 21852
intro 21853
mp 21399 21854 3260
mp 21573 3260 21855
intro 21856
gen 21857
mp 21401 21566 21858
intro 21859
dne 21860
mp 21377 3260 21861
intro 21862
gen 21863
mp 21369 21370 21864
intro 21865
dne 21866
mp 21367 3260 21867
intro 21868
gen 21869
mp 21290 21356 21870
intro 21871
dne 21872
intro 21873
= 25 183
imp 21875 89
all 21876
imp 21877 89
imp 201 123
imp 21878 21879
spec 139 208 21523
spec 21880 17 21881
spec 117 1 3260
mp 117 21882 21883
mp 510 21884 3260
mp 367 21874 21885
intro 21886
intro 21887
gen 21888
mp 21309 21355 21889
mp 21293 21296 21890
intro 21891
intro 21892
intro 21893
gen 21894
gen 21895
gen 21896
gen 21897
mp 751 21284 21898
intro 21899
+ 557 5
= 21901 282
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
imp 703 21906
imp 21907 89
+ 557 17
= 21909 282
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
imp 547 21914
imp 21915 89
= 752 21379
imp 21917 89
all 21918
imp 21919 89
* 21379 1
+ 21921 127
= 21922 599
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
imp 21920 21927
imp 21928 89
= 7 21379
imp 21930 89
all 21931
imp 21932 89
+ 21921 5
= 21934 599
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
imp 21933 21939
imp 21940 89
imp 21941 2020
imp 21929 21942
* 5690 1
+ 21944 17
= 21945 606
imp 21946 89
all 21947
imp 21948 89
imp 21949 89
imp 21408 21950
imp 21951 89
+ 21944 5
= 21953 606
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
imp 5694 21958
imp 21959 89
imp 21960 119
imp 21952 21961
all 21962
= 674 777
imp 21964 89
all 21965
imp 21966 89
imp 21967 89
imp 673 21968
imp 21969 89
= 392 777
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 390 21975
imp 21976 89
imp 21977 119
imp 21970 21978
all 21979
all 21980
spec 693 142 3260
spec 21981 267 21982
spec 21963 5 21983
spec 21943 1 21984
+ 21384 5
= 599 21986
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
imp 21933 21991
imp 21992 89
imp 21993 21941
* 601 1
+ 21995 5
= 21996 606
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
imp 605 22001
imp 22002 89
imp 615 22003
all 22004
= 777 274
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
imp 272 22010
imp 22011 89
= 406 777
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
imp 272 22017
imp 22018 89
imp 22012 22019
all 22020
all 22021
spec 698 142 3260
spec 22022 127 22023
spec 22005 17 22024
spec 21994 5 22025
mp 556 22026 3260
mp 21916 21985 22027
spec 21994 1 22025
mp 711 22029 3260
mp 21908 22028 22030
intro 22031
intro 22032
gen 22033
gen 22034
gen 22035
gen 22036
gen 22037
mp 718 21900 22038
intro 22039
mp 272 3260 3260
intro 22041
intro 22042
mp 280 3260 22043
intro 22044
dne 22045
mp 272 3260 22046
mp 278 3260 3260
intro 22048
intro 22049
mp 280 3260 22050
intro 22051
dne 22052
spec 21911 1 3260
* 515 5
+ 22055 17
= 22056 1
subst 11621 142 274 3260 12211
= 22056 42
= 557 548
spec 66 268 3260
spec 22060 1 22061
refl 406
law 22063
subst 22059 405 273 22062 22064
subst 22057 274 142 22058 22065
mp 407 22054 22066
intro 22067
mp 21913 3260 22068
intro 22069
gen 22070
mp 277 22053 22071
intro 22072
dne 22073
mp 410 22047 22074
intro 22075
intro 22076
gen 22077
gen 22078
gen 22079
gen 22080
mp 699 22040 22081
intro 22082
imp 660 89
all 22084
+ 655 17
= 656 22086
= 12197 13294
= 142 127
imp 22088 22089
spec 12203 17 12204
spec 22090 655 22091
+ 18032 142
= 22093 1
= 599 1
* 650 1
+ 22096 127
+ 18032 127
= 22097 22098
= 752 650
imp 22100 89
all 22101
imp 22102 89
= 649 876
imp 22104 89
all 22105
imp 22106 89
+ 972 127
= 22108 599
+ 22096 142
= 22110 599
imp 22111 219
imp 22109 22112
imp 22107 22113
= 6822 1412
imp 22115 89
all 22116
imp 22117 89
+ 1317 142
= 22119 606
* 876 1
+ 22121 282
= 22122 606
imp 22123 219
imp 22120 22124
imp 22118 22125
all 22126
= 2571 5808
imp 22128 89
all 22129
imp 22130 89
+ 1413 282
= 22132 777
* 1412 1
+ 22134 17
= 22135 777
imp 22136 219
imp 22133 22137
imp 22131 22138
all 22139
all 22140
= 649 2637
imp 22142 89
all 22143
imp 22144 89
+ 5809 127
= 22146 810
* 5808 1
+ 22148 17
= 22149 810
imp 22150 219
imp 22147 22151
imp 22145 22152
all 22153
all 22154
all 22155
all 12132
spec 668 282 3260
spec 22157 142 22158
spec 22156 17 22159
spec 22141 127 22160
spec 22127 1 22161
spec 22114 5 22162
mp 22103 22163 3260
mp 660 22164 3260
mp 657 22165 3260
mp 123 14710 22166
= 6822 876
imp 22168 89
all 22169
imp 22170 89
= 22093 599
= 22097 599
imp 22173 367
imp 22172 22174
imp 22171 22175
= 2571 1412
imp 22177 89
all 22178
imp 22179 89
+ 1317 282
= 22181 606
+ 22121 142
= 22183 606
imp 22184 219
imp 22182 22185
imp 22180 22186
all 22187
= 2565 5808
imp 22189 89
all 22190
imp 22191 89
+ 1413 599
= 22193 777
imp 22194 22137
imp 22192 22195
all 22196
all 22197
spec 22156 127 22159
spec 22198 17 22199
spec 22188 5 22200
spec 22176 1 22201
mp 654 22202 3260
mp 657 22203 3260
mp 660 22204 3260
mp 219 22167 22205
subst 1042 5 1 22206 5372
subst 5399 1 5 22207 5468
refl 22086
law 22209
subst 22099 5 1 22208 22210
= 1 22108
refl 659
law 22213
subst 22212 659 282 3260 22214
subst 22095 659 22086 22211 22215
subst 22094 282 22086 22216 3260
mp 22087 22092 22217
mp 17911 3260 22218
intro 22219
gen 22220
mp 22085 3260 22221
intro 22222
dne 22223
mp 37 3260 22224
intro 22225
gen 22226
mp 677 3260 22227
intro 22228
dne 22229
intro 22230
mp 685 3260 3260
intro 22232
intro 22233
mp 687 3260 22234
intro 22235
dne 22236
mp 685 22231 22237
intro 22238
mp 390 3260 3260
intro 22240
intro 22241
mp 687 3260 22242
intro 22243
dne 22244
mp 390 22239 22245
intro 22246
mp 688 22247 3260
intro 22248
mp 678 3260 3260
intro 22250
intro 22251
mp 680 3260 22252
intro 22253
dne 22254
mp 678 22249 22255
intro 22256
intro 14304
intro 22258
mp 680 3260 22259
intro 22260
dne 22261
mp 673 22257 22262
intro 22263
mp 681 22264 3260
intro 22265
intro 22266
gen 22267
gen 22268
gen 22269
gen 22270
mp 694 22083 22271
intro 22272
s 22093
+ 22274 1
= 22275 22093
imp 22276 89
all 22277
imp 22278 89
spec 196 656 3260
+ 22108 1
= 22281 22093
imp 22282 89
all 22283
imp 22284 89
= 22275 22108
imp 22286 89
all 22287
imp 22288 89
+ 18377 282
s 22290
+ 22291 1
+ 19819 142
= 22292 22293
imp 22294 89
all 22295
imp 22296 89
+ 22293 1
= 22298 5
imp 22299 89
all 22300
imp 22301 89
= 22292 5
imp 22303 89
all 22304
imp 22305 89
imp 22302 22306
imp 22297 22307
* 1412 142
+ 22309 599
s 22310
+ 22311 1
= 22312 17
imp 22313 89
all 22314
imp 22315 89
= 22312 5
imp 22317 89
all 22318
imp 22319 89
imp 123 22320
imp 22316 22321
all 22322
s 656
spec 140 22324 3260
spec 22323 659 22325
spec 22308 656 22326
+ 18032 650
+ 22328 1
= 22329 22108
imp 22330 89
all 22331
imp 22332 89
= 22275 22328
imp 22334 89
all 22335
imp 22336 89
+ 18377 876
= 22292 22338
imp 22339 89
all 22340
imp 22341 89
+ 22338 1
= 22343 5
imp 22344 89
all 22345
imp 22346 89
imp 22347 22306
imp 22342 22348
+ 655 648
spec 22323 22350 22325
spec 22349 659 22351
+ 18032 648
+ 22353 1
= 22354 22328
imp 22355 89
all 22356
imp 22357 89
= 22275 22353
imp 22359 89
all 22360
imp 22361 89
+ 18377 650
= 22292 22363
imp 22364 89
all 22365
imp 22366 89
+ 22363 1
= 22368 5
imp 22369 89
all 22370
imp 22371 89
imp 22372 22306
imp 22367 22373
+ 655 386
spec 22323 22375 22325
spec 22374 22350 22376
= 22324 22375
= 22274 1
imp 22379 22306
spec 125 22324 3260
spec 22380 22375 22381
= 1 22353
addS 655 127
law 22384
refl 22375
law 22386
subst 22383 22375 22324 22385 22387
mp 22378 22382 22388
mp 22362 22377 22389
+ 18032 1
= 22391 18032
imp 22392 89
all 22393
imp 22394 89
+ 18377 1
= 22396 18377
imp 22397 89
all 22398
imp 22399 89
+ 18377 5
= 22368 22401
imp 22402 89
all 22403
imp 22404 89
imp 12267 22405
imp 22400 22406
+ 22309 1
= 22408 22309
imp 22409 89
all 22410
imp 22411 89
+ 22309 17
+ 22413 1
+ 22309 5
= 22414 22415
imp 22416 89
all 22417
imp 22418 89
imp 123 22419
imp 22412 22420
all 22421
+ 20505 1
= 22423 127
imp 22424 89
all 22425
imp 22426 89
+ 20505 17
+ 22428 1
= 22429 150
imp 22430 89
all 22431
imp 22432 89
imp 123 22433
imp 22427 22434
all 22435
all 22436
spec 159 655 3260
spec 22437 655 22438
spec 22422 386 22439
spec 22407 648 22440
spec 107 655 3260
mp 22395 22441 22442
mp 654 22443 3260
mp 22358 22390 22444
mp 22337 22352 22445
+ 972 1
= 22447 22108
imp 22448 89
all 22449
imp 22450 89
= 22329 972
imp 22452 89
all 22453
imp 22454 89
= 22343 19819
imp 22456 89
all 22457
imp 22458 89
= 19820 5
imp 22460 89
all 22461
imp 22462 89
imp 22463 22347
imp 22459 22464
+ 22309 1412
+ 22466 1
= 22467 17
imp 22468 89
all 22469
imp 22470 89
= 22467 5
imp 22472 89
all 22473
imp 22474 89
imp 123 22475
imp 22471 22476
all 22477
spec 140 22350 3260
spec 22478 658 22479
spec 22465 659 22480
* 650 183
+ 22482 1
= 22483 972
imp 22484 89
all 22485
imp 22486 89
= 22329 22482
imp 22488 89
all 22489
imp 22490 89
* 876 386
= 22343 22492
imp 22493 89
all 22494
imp 22495 89
+ 22492 1
= 22497 5
imp 22498 89
all 22499
imp 22500 89
imp 22501 22347
imp 22496 22502
* 648 6
spec 22478 22504 22479
spec 22503 658 22505
= 22350 22504
= 22328 1
imp 22508 22347
spec 125 22350 3260
spec 22509 22504 22510
= 1 22482
mulS 648 5
law 22513
refl 22504
law 22515
subst 22512 22504 22350 22514 22516
mp 22507 22511 22517
mp 22491 22506 22518
= 22497 1317
imp 22520 89
all 22521
imp 22522 89
imp 11163 22523
imp 18376 22524
= 2565 1412
imp 22526 89
all 22527
imp 22528 89
= 19829 1413
imp 22530 89
all 22531
imp 22532 89
imp 123 22533
imp 22529 22534
all 22535
= 6871 127
imp 22537 89
all 22538
imp 22539 89
* 5808 17
+ 22541 1
= 22542 163
imp 22543 89
all 22544
imp 22545 89
imp 123 22546
imp 22540 22547
all 22548
all 22549
spec 172 648 3260
spec 22550 648 22551
spec 22536 6 22552
spec 22525 1 22553
mp 18372 22554 18410
mp 201 22555 3260
mp 22487 22519 22556
mp 22455 22481 22557
= 659 659
spec 22449 17 3260
mp 22559 22560 22214
intro 22561
mp 22451 22558 22562
mp 22333 22446 22563
mp 22289 22327 22564
= 659 656
= 22108 1
imp 22567 22302
spec 125 659 3260
spec 22568 656 22569
= 1 22093
refl 656
law 22572
subst 22571 656 282 3260 22573
subst 22567 282 656 22574 3260
mp 22566 22570 22575
mp 22285 22565 22576
mp 22279 22280 22577
intro 22578
imp 219 89
spec 646 1 3260
spec 645 5 22581
mp 22580 22582 3260
mp 201 22579 22583
intro 22584
dne 22585
intro 22586
intro 22587
intro 22588
gen 22589
gen 22590
gen 22591
gen 22592
gen 22593
gen 22594
mp 669 22273 22595
intro 22596
imp 5399 89
spec 225 1 3260
spec 224 5 22599
mp 219 22600 14013
imp 2020 136
spec 125 5 3260
spec 22602 1 22603
subst 5399 1 5 3260 5468
mp 119 22604 22605
mp 123 3260 22606
intro 22607
mp 22598 22601 22608
intro 22609
gen 22610
gen 22611
mp 647 22597 22612
intro 22613
+ 5 273
= 22615 142
spec 11132 273 3260
* 5 515
+ 17 22618
= 22619 1
spec 11680 273 11681
subst 22620 274 142 22058 22621
mp 22616 22617 22622
intro 22623
mp 11134 3260 22624
intro 22625
gen 22626
mp 277 22053 22627
intro 22628
dne 22629
intro 22630
gen 22631
gen 22632
gen 22633
gen 22634
mp 644 22614 22635
intro 22636
s 12156
* 22638 1
* 21379 17
s 22640
= 22639 22641
imp 22642 89
all 22643
imp 22644 89
imp 1973 22645
all 22646
imp 22647 89
all 22648
imp 219 455
imp 332 22650
all 22651
* 6 599
s 22653
* 22654 1
* 2789 17
s 22656
= 22655 22657
imp 22658 89
all 22659
imp 22660 89
imp 510 22661
all 22662
imp 22663 89
all 22664
imp 22665 89
imp 22652 22666
imp 447 22667
spec 529 17 3260
spec 22668 5 22669
mp 580 22670 3260
mp 587 22671 3260
+ 21384 127
= 5 22673
imp 22674 89
all 22675
imp 22676 89
imp 22677 89
imp 21920 22678
imp 22679 89
imp 786 21062
imp 770 22681
all 22682
all 22683
imp 22684 89
imp 22680 22685
imp 22686 89
imp 22687 89
all 22688
imp 22689 89
s 22055
* 514 282
+ 22692 17
* 22691 22693
+ 282 22694
= 22695 549
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
imp 547 22700
imp 22701 89
* 5690 127
s 22703
* 5689 606
+ 22705 142
* 22704 22706
+ 606 22707
= 22708 608
imp 22709 89
all 22710
imp 22711 89
imp 22712 89
imp 605 22713
imp 22714 89
imp 615 22715
imp 598 22716
all 22717
all 22718
imp 22719 89
imp 22702 22720
imp 22721 89
s 405
* 267 142
+ 22724 5
* 22723 22725
+ 142 22726
spec 22688 22727 3260
= 25 514
imp 22729 89
all 22730
imp 22731 89
imp 136 19504
spec 190 5 3260
spec 22733 267 22734
= 143 514
imp 22736 89
all 22737
imp 22738 89
imp 13862 136
imp 12068 22740
imp 123 722
imp 1445 22742
all 22743
spec 140 5 3260
spec 22744 127 22745
spec 22741 267 22746
mp 11048 22747 3260
+ 5400 1
= 22749 514
imp 22750 89
all 22751
imp 22752 89
= 143 5400
imp 22754 89
all 22755
imp 22756 89
= 1460 2930
imp 22758 89
all 22759
imp 22760 89
+ 2930 1
= 22762 5
imp 22763 89
all 22764
imp 22765 89
imp 22766 13862
imp 22761 22767
imp 123 12076
imp 15088 22769
all 22770
spec 140 127 3260
spec 22771 2538 22772
spec 22768 267 22773
= 127 2538
spec 13884 2538 13885
= 1 5400
spec 56 127 3260
refl 2538
law 22779
subst 22777 2538 127 22778 22780
mp 22775 22776 22781
mp 22757 22774 22782
= 143 142
imp 22784 89
all 22785
imp 22786 89
= 22762 655
imp 22788 89
all 22789
imp 22790 89
imp 13862 22791
imp 12020 22792
= 319 650
imp 22794 89
all 22795
imp 22796 89
+ 15003 1
= 22798 972
imp 22799 89
all 22800
imp 22801 89
imp 123 22802
imp 22797 22803
all 22804
= 22798 163
imp 22806 89
all 22807
imp 22808 89
imp 123 22809
imp 580 22810
all 22811
all 22812
spec 172 51 3260
spec 22813 183 22814
spec 22805 127 22815
spec 22793 127 22816
spec 323 17 3260
mp 12016 22817 22818
spec 107 127 3260
mp 22787 22819 22820
mp 22753 22783 22821
mp 22739 22748 22822
mp 22732 22735 22823
mp 547 3260 22824
* 1 22725
+ 22826 142
* 22827 268
+ 22828 5
= 22727 22829
spec 22697 22827 3260
s 557
* 22832 22693
+ 282 22833
* 1 22693
+ 22835 282
* 22836 515
+ 22837 17
= 22834 22838
s 21921
* 21378 599
+ 22841 5
* 22840 22842
+ 599 22843
* 1 22842
+ 22845 599
* 22846 21379
+ 22847 5
= 22844 22848
all 22849
s 21944
* 5689 17
+ 22852 5
* 22851 22853
+ 17 22854
* 1 22853
+ 22856 17
* 22857 5690
+ 22858 5
= 22855 22859
all 22860
all 22861
spec 542 267 3260
spec 22862 142 22863
spec 22850 5 22864
spec 22839 1 22865
mp 22830 22831 22866
intro 22867
mp 22699 22825 22868
intro 22869
mp 22702 3260 22870
= 21995 22707
imp 22872 89
all 22873
imp 22874 89
* 20666 1
= 22876 5
imp 22877 89
all 22878
imp 22879 89
+ 777 5
= 22881 20687
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
imp 20686 22886
imp 22887 89
imp 22880 22888
imp 20694 22889
+ 22841 127
* 22641 22891
= 184 20696
imp 22893 89
all 22894
imp 22895 89
+ 20701 17
= 810 22897
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
imp 22896 22902
imp 22903 89
* 20696 1
= 22905 5
imp 22906 89
all 22907
imp 22908 89
+ 810 5
= 22910 22897
imp 22911 89
all 22912
imp 22913 89
imp 22914 89
imp 22896 22915
imp 22916 89
imp 22909 22917
imp 22904 22918
all 22919
* 3795 1
= 22921 5
imp 22922 89
all 22923
imp 22924 89
+ 1366 5
= 22926 3801
imp 22927 89
all 22928
imp 22929 89
imp 22930 89
imp 3799 22931
imp 22932 89
imp 22925 22933
imp 3808 22934
all 22935
all 22936
= 1581 549
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
imp 547 22942
imp 22943 89
+ 1581 5
= 22945 549
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
imp 547 22950
imp 22951 89
imp 561 22952
imp 22944 22953
all 22954
all 22955
all 22956
spec 575 599 3260
spec 22957 282 22958
spec 22937 5 22959
spec 22920 1 22960
spec 22890 22892 22961
mp 615 22962 3260
= 21995 22704
imp 22964 89
all 22965
imp 22966 89
* 876 606
s 22968
* 22969 142
s 22970
= 22876 22971
imp 22972 89
all 22973
imp 22974 89
* 22971 5
= 22876 22976
imp 22977 89
all 22978
imp 22979 89
imp 22975 22980
= 22905 17
imp 22982 89
all 22983
imp 22984 89
= 22905 69
imp 22986 89
all 22987
imp 22988 89
imp 22985 22989
all 22990
spec 352 22638 3260
spec 22991 22641 22992
spec 22981 22891 22993
* 6 606
s 22995
* 22996 1
= 22997 22971
imp 22998 89
all 22999
imp 23000 89
imp 11608 23001
spec 23002 5 3260
mp 598 23003 3260
mp 22967 22994 23004
mp 22875 22963 23005
intro 23006
intro 23007
gen 23008
gen 23009
mp 22719 22871 23010
intro 23011
mp 22722 22728 23012
intro 23013
mp 22690 3260 23014
intro 23015
gen 23016
mp 22649 22672 23017
intro 23018
dne 23019
intro 23020
intro 23021
intro 23022
gen 23023
gen 23024
gen 23025
gen 23026
mp 639 22637 23027
intro 23028
mp 547 3260 3260
intro 23030
intro 23031
mp 555 3260 23032
intro 23033
dne 23034
mp 547 3260 23035
mp 553 3260 3260
intro 23037
intro 23038
mp 555 3260 23039
intro 23040
dne 23041
= 9104 22673
imp 23043 89
all 23044
imp 23045 89
= 21921 17
imp 23047 89
all 23048
+ 606 127
+ 5695 142
= 23050 23051
imp 23052 89
all 23053
imp 23054 89
* 8 21379
+ 23056 127
= 9104 23057
spec 23053 8 3260
* 18 5690
+ 23060 142
= 13294 23061
* 5 21379
+ 23063 127
refl 599
law 23065
subst 2218 599 23064 3260 23066
* 17 5690
+ 23068 142
+ 23069 1
= 23070 23061
* 5690 5
= 1 23072
refl 21921
law 23074
subst 23073 21921 17 3260 23075
subst 1794 17 21921 23076 12408
+ 23069 23072
= 23078 1
* 1 10748
* 5 10748
+ 283 127
+ 23081 23082
+ 5 23083
+ 12268 23084
+ 23080 23085
+ 1 23086
= 1 23061
= 23061 1
+ 23081 283
+ 5 23090
+ 12268 23091
+ 23080 23092
+ 1 23093
+ 23094 127
* 5 10810
* 17 10810
+ 23097 12876
+ 17 23098
+ 1137 23099
+ 23096 23100
+ 5 23101
+ 23102 142
= 23103 1
+ 23093 127
+ 1 23105
+ 23101 142
+ 5 23107
= 23108 8
= 23107 1
+ 23092 127
+ 23080 23111
+ 23100 142
+ 23096 23113
+ 23096 1
= 23114 23115
= 23113 1
+ 23091 127
+ 12268 23118
+ 23099 142
+ 1137 23120
+ 1137 1
= 23121 23122
= 23120 1
+ 23090 127
+ 5 23125
+ 23098 142
+ 17 23127
= 23128 25
+ 23098 1
+ 12876 1
+ 23097 23131
= 23130 23132
* 599 606
* 127 23134
+ 23135 5
+ 23136 1
+ 23135 8
= 23137 23138
all 23139
spec 23 23081 3260
spec 23140 283 23141
spec 23133 127 23142
refl 23126
law 23144
subst 23129 23125 23083 23143 23145
+ 23099 1
+ 17 23130
= 23147 23148
+ 127 8
= 174 23150
all 23151
spec 23 5 3260
spec 23152 23090 23153
spec 23149 127 23154
subst 23124 23126 23084 23146 23155
refl 23119
law 23157
subst 23123 23118 23084 23156 23158
+ 23100 1
+ 1137 23147
= 23160 23161
+ 13016 5
+ 23163 1
+ 13016 8
= 23164 23165
all 23166
spec 23 12268 3260
spec 23167 23091 23168
spec 23162 127 23169
subst 23117 23119 23085 23159 23170
refl 23112
law 23172
subst 23116 23111 23085 23171 23173
+ 23101 1
+ 23096 23160
= 23175 23176
* 17 23134
+ 23178 5
+ 23179 1
+ 23178 8
= 23180 23181
all 23182
spec 23 23080 3260
spec 23183 23092 23184
spec 23177 127 23185
subst 23110 23112 23086 23174 23186
refl 23106
law 23188
subst 23109 23105 23086 23187 23189
+ 23102 1
+ 5 23175
= 23191 23192
spec 23 1 3260
spec 22 23093 23194
spec 23193 127 23195
subst 23104 23106 23087 23190 23196
= 23061 12197
= 23060 1
+ 10748 282
+ 51 23200
* 13 23201
+ 10810 599
+ 51 23203
* 7082 23204
= 23205 1
+ 23080 12268
+ 1 23207
+ 23208 23091
+ 23096 1137
+ 5 23210
+ 23211 23099
= 23212 1
+ 23207 23091
+ 1 23214
+ 23210 23099
+ 5 23216
= 23217 8
+ 23210 1
+ 23096 23122
= 23219 23220
spec 23183 12268 23184
spec 23221 23091 23222
refl 23215
law 23224
subst 23218 23214 23093 23223 23225
+ 23211 1
+ 5 23219
= 23227 23228
spec 22 23207 23194
spec 23229 23091 23230
subst 23213 23215 23094 23226 23231
* 1 23201
* 5 23201
+ 23233 23234
* 5 23204
* 17 23204
+ 23236 23237
= 23238 1
+ 23208 23234
+ 23211 23237
= 23241 23227
= 23237 1
* 5 51
* 5 23200
+ 23244 23245
* 17 23203
+ 10514 23247
= 23248 1
+ 5 23245
+ 17 23247
= 23251 25
+ 10810 1
* 17 23253
+ 23097 70
= 23254 23255
* 127 8
+ 163 341
= 23257 23258
all 23259
spec 74 5 3260
spec 23260 10748 23261
spec 23256 282 23262
refl 23250
law 23264
subst 23252 23245 23090 23263 23265
+ 1 23247
= 23248 23267
refl 23246
law 23269
subst 23268 23244 5 17096 23270
subst 23249 23250 23091 23266 23271
* 17 319
+ 10514 70
= 23273 23274
spec 23260 51 23261
spec 23275 23200 23276
subst 23243 23246 23091 23272 23277
refl 23240
law 23279
subst 23242 23234 23091 23278 23280
+ 1 23237
= 23238 23282
= 23236 1
* 1 23200
+ 52 23285
* 5 23203
+ 23244 23287
= 23288 1
+ 1 23285
+ 5 23287
= 23291 8
* 5 23253
+ 23096 59
= 23293 23294
spec 74 1 3260
spec 73 10748 23296
spec 23295 282 23297
refl 23290
law 23299
subst 23292 23285 23207 23298 23300
+ 1 23287
= 23288 23302
spec 53 1 3260
refl 23286
law 23305
subst 23303 52 1 23304 23306
subst 23289 23290 23208 23301 23307
* 5 319
+ 23244 59
= 23309 23310
spec 73 51 23296
spec 23311 23200 23312
subst 23284 23286 23208 23308 23313
refl 23235
law 23315
subst 23283 23233 23208 23314 23316
subst 23239 23240 23209 23281 23317
* 7082 1
+ 59 70
= 23319 23320
spec 80 1 3260
spec 79 5 23322
spec 23321 23201 23323
subst 23206 23235 23209 23318 23324
subst 23206 23209 23094 23232 23325
* 13 21379
* 7082 5690
= 23328 23319
= 5690 1
+ 23200 51
+ 23203 51
= 23332 1
+ 51 282
+ 10748 23334
+ 10810 319
+ 51 23253
= 23336 23337
+ 23134 8
+ 23134 1
+ 5 23340
= 23339 23341
all 23342
spec 34 10748 3260
spec 23343 51 23344
spec 23338 282 23345
+ 10748 17419
+ 599 51
+ 10810 23348
= 23349 23253
spec 13366 51 13367
refl 23347
law 23352
subst 23350 17419 23334 23351 23353
+ 23203 1
+ 10810 1573
= 23355 23356
+ 23134 5
+ 23358 1
= 23359 23339
all 23360
spec 23 10748 3260
spec 23361 282 23362
spec 23357 51 23363
subst 23333 23347 23335 23354 23364
subst 23333 23335 23201 23346 23365
s 23200
= 1 23332
+ 23200 0
s 23369
+ 23203 0
s 23371
= 23372 208
add0 23200
law 23374
refl 23370
law 23376
subst 23373 23369 23200 23375 23377
addS 23200 0
law 23379
subst 23333 23370 23367 23378 23380
refl 23331
law 23382
subst 23368 23331 23367 23381 23383
= 5690 208
= 5689 1
* 17405 282
* 23334 599
= 23388 1
+ 282 10748
spec 13366 10748 13367
+ 2930 10748
+ 3608 10810
+ 1 10810
= 23393 23394
spec 56 282 3260
refl 23392
law 23397
subst 23395 2930 282 23396 23398
* 23334 1
+ 55 1399
= 23400 23401
spec 19765 142 19766
spec 23402 282 23403
subst 23389 23392 23390 23399 23404
subst 23389 23390 23200 23391 23405
= 5689 12902
= 650 1
= 1 17419
= 17419 1
= 17022 208
add0 142
law 23412
refl 19776
law 23414
subst 23411 19775 142 23413 23415
addS 142 0
law 23417
subst 23410 19776 648 23416 23418
refl 17417
law 23420
subst 23409 17417 648 23419 23421
subst 23408 17417 17405 17422 23422
refl 21378
law 23424
subst 23407 648 17405 23423 23425
subst 23386 23387 23200 23406 23426
refl 21379
law 23428
subst 23385 21378 23200 23427 23429
subst 23330 23367 23331 23384 23430
subst 23330 23331 23201 23366 23431
refl 23327
law 23433
subst 23329 21379 23201 23432 23434
= 23060 5695
refl 23056
law 23437
subst 23436 8 13 13735 23438
subst 23199 23327 23202 23435 23439
subst 23199 23202 23094 23326 23440
refl 23057
law 23442
subst 23198 23056 23094 23441 23443
subst 23089 23095 23087 23197 23444
subst 23088 23057 23087 23445 23443
+ 23084 23208
+ 12876 142
+ 23097 23448
+ 17 23449
+ 23450 23211
= 23451 1
+ 12268 23083
+ 23080 23453
+ 1 23454
+ 5 23455
+ 1137 23449
+ 23096 23457
+ 5 23458
+ 17 23459
= 23460 1
+ 5 23454
+ 1 23462
+ 17 23458
+ 5 23464
= 23465 8
= 23464 1
+ 5 23453
+ 23080 23468
+ 17 23457
+ 23096 23470
= 23471 23115
+ 17 23122
+ 1137 25
= 23473 23474
+ 5 128
= 23150 23476
all 23477
spec 34 5 3260
spec 23478 12268 23479
spec 23475 23083 23480
refl 23469
law 23482
subst 23472 23468 23085 23481 23483
+ 17 23115
+ 23096 25
= 23485 23486
spec 23478 23080 23479
spec 23487 23453 23488
subst 23467 23469 23086 23484 23489
refl 23463
law 23491
subst 23466 23462 23086 23490 23492
spec 23478 1 23479
spec 32 23454 23494
subst 23461 23463 23087 23493 23495
+ 23083 23208
+ 5 23497
+ 23449 23211
+ 17 23499
= 23500 25
= 23499 1
+ 12268 23082
+ 23080 23503
+ 1 23504
+ 23081 23505
+ 1137 23448
+ 23096 23507
+ 5 23508
+ 23097 23509
= 23510 1
+ 23081 23504
+ 1 23512
+ 23097 23508
+ 5 23514
= 23515 8
= 23514 1
+ 23081 23503
+ 23080 23518
+ 23097 23507
+ 23096 23520
= 23521 23115
+ 23097 23122
+ 23097 1
+ 1137 23524
= 23523 23525
+ 23135 1
+ 5 23527
= 23138 23528
all 23529
spec 34 23081 3260
spec 23530 12268 23531
spec 23526 23082 23532
refl 23519
law 23534
subst 23522 23518 23453 23533 23535
+ 23097 23115
+ 23096 23524
= 23537 23538
spec 23530 23080 23531
spec 23539 23503 23540
subst 23517 23519 23454 23536 23541
refl 23513
law 23543
subst 23516 23512 23454 23542 23544
+ 23097 8
+ 5 23524
= 23546 23547
spec 23530 1 23531
spec 23548 23504 23549
subst 23511 23513 23455 23545 23550
+ 23082 23208
+ 23081 23552
+ 23448 23211
+ 23097 23554
= 23555 23524
= 23554 1
+ 12268 127
+ 23080 23558
+ 1 23559
+ 283 23560
+ 1137 142
+ 23096 23562
+ 5 23563
+ 12876 23564
= 23565 1
+ 283 23559
+ 1 23567
+ 12876 23563
+ 5 23569
= 23570 8
= 23569 1
+ 283 23558
+ 23080 23573
+ 12876 23562
+ 23096 23575
= 23576 23115
+ 12876 23122
+ 1137 23131
= 23578 23579
+ 12944 8
+ 12944 1
+ 5 23582
= 23581 23583
all 23584
spec 34 283 3260
spec 23585 12268 23586
spec 23580 127 23587
refl 23574
law 23589
subst 23577 23573 23503 23588 23590
+ 12876 23115
+ 23096 23131
= 23592 23593
spec 23585 23080 23586
spec 23594 23558 23595
subst 23572 23574 23504 23591 23596
refl 23568
law 23598
subst 23571 23567 23504 23597 23599
+ 12876 8
+ 5 23131
= 23601 23602
spec 23585 1 23586
spec 23603 23559 23604
subst 23566 23568 23505 23600 23605
+ 127 23208
+ 283 23607
+ 142 23211
+ 12876 23609
= 23610 23131
= 23609 1
+ 127 23207
+ 1 23613
+ 142 23210
+ 5 23615
= 23616 8
= 23615 1
+ 127 12268
+ 23080 23619
+ 142 1137
+ 23096 23621
= 23622 23115
spec 12884 12268 12885
refl 23620
law 23625
subst 23623 23619 23558 23624 23626
+ 142 23115
+ 23096 143
= 23628 23629
+ 282 8
+ 5 1460
= 23631 23632
all 23633
spec 34 127 3260
spec 23634 23080 23635
spec 23630 12268 23636
subst 23618 23620 23559 23627 23637
refl 23614
law 23639
subst 23617 23613 23559 23638 23640
spec 23634 1 23635
spec 17412 23207 23642
subst 23612 23614 23560 23641 23643
refl 23608
law 23645
subst 23611 23607 23560 23644 23646
+ 23448 1
+ 12876 143
= 23648 23649
+ 12944 5
+ 23651 1
= 23652 23581
all 23653
spec 23 283 3260
spec 23654 127 23655
spec 23650 23208 23656
subst 23557 23608 23561 23647 23657
subst 23557 23561 23505 23606 23658
refl 23553
law 23660
subst 23556 23552 23505 23659 23661
+ 23449 1
+ 23097 23648
= 23663 23664
spec 23140 23082 23141
spec 23665 23208 23666
subst 23502 23553 23506 23662 23667
subst 23502 23506 23455 23551 23668
refl 23498
law 23670
subst 23501 23497 23455 23669 23671
+ 23450 1
+ 17 23663
= 23673 23674
spec 23152 23083 23153
spec 23675 23208 23676
subst 23452 23498 23456 23672 23677
subst 23452 23456 23087 23496 23678
+ 23084 21921
+ 23450 23072
= 23681 23673
= 23072 1
* 23201 1
* 23204 5
= 23685 1
* 23200 1
+ 55 23687
* 23203 5
+ 248 23689
= 23690 1
+ 1 23687
+ 5 23689
= 23693 8
= 23689 1
+ 16569 1399
* 10810 5
+ 23697 10824
= 23698 1
+ 23080 1399
+ 23096 10824
= 23701 23115
= 1624 12902
spec 66 282 3260
spec 23703 1 23704
refl 23700
law 23706
subst 23702 1399 12268 23705 23707
= 23698 14033
= 23697 1
* 142 12268
* 282 1137
= 23712 1
* 10000 282
* 283 1
* 5 1399
= 23715 23716
spec 85 142 9968
spec 23717 282 23718
* 1011 282
* 1879 599
= 23721 12902
spec 16539 1 16540
refl 23720
law 23724
subst 23722 1011 10000 23723 23725
= 1 23721
spec 18610 1 18611
spec 10027 282 23728
subst 23727 23720 23711 23729 23725
subst 23713 23720 23714 23726 23730
subst 23713 23714 23080 23719 23731
* 282 10824
= 23733 1399
refl 16570
law 23735
subst 23734 1399 12268 23705 23736
* 10810 1
* 282 1624
= 23738 23739
spec 18610 282 18611
spec 23740 1 23741
subst 23710 16570 23711 23737 23742
subst 23710 23711 23080 23732 23743
refl 23696
law 23745
subst 23709 16569 23080 23744 23746
subst 23699 23700 23207 23708 23747
* 23203 1
+ 23738 1624
= 23749 23750
* 23358 1
* 23134 1
+ 23753 59
= 23752 23754
all 23755
spec 80 10748 3260
spec 23756 282 23757
spec 23751 1 23758
subst 23695 23696 23207 23748 23759
refl 23692
law 23761
subst 23694 23687 23207 23760 23762
+ 1 23689
= 23690 23764
refl 23688
law 23766
subst 23765 55 1 18931 23767
subst 23691 23692 23208 23763 23768
* 23204 1
+ 55 23749
= 23770 23771
spec 19765 23200 19766
spec 23772 1 23773
subst 23686 23688 23208 23769 23774
= 23072 64
subst 23776 21379 23201 23432 23075
subst 23683 23684 23208 23775 23777
refl 23680
law 23779
subst 23682 21921 23208 23778 23780
+ 1 23072
= 23078 23782
= 23069 1
= 23069 12197
= 23068 1
= 23068 70
refl 23063
law 23788
subst 23787 21379 23201 23432 23789
subst 23786 23234 23091 23278 23790
refl 23064
law 23792
subst 23785 23063 23091 23791 23793
subst 23784 23118 23084 23156 23794
+ 23064 21921
refl 23796
law 23797
subst 23783 23064 23084 23795 23798
subst 23079 23680 23447 23781 23799
subst 23079 23447 23087 23679 23800
subst 23079 23087 23057 23446 23801
subst 23071 21921 17 23077 23802
subst 23062 23064 599 23067 23803
mp 23058 23059 23804
intro 23805
mp 23055 3260 23806
intro 23807
gen 23808
mp 23049 3260 23809
intro 23810
dne 23811
mp 23046 3260 23812
intro 23813
gen 23814
mp 552 23042 23815
intro 23816
dne 23817
mp 566 23036 23818
intro 23819
intro 23820
intro 23821
gen 23822
gen 23823
gen 23824
gen 23825
gen 23826
mp 576 23029 23827
intro 23828
* 753 2006
+ 127 23830
= 23831 1
* 127 127
* 17 23833
* 1 23834
+ 17 2133
+ 5 23836
+ 23835 23837
+ 9957 23838
+ 9948 23839
+ 64 23840
* 5 2006
+ 23842 127
* 23843 648
+ 23844 17
= 1 23845
= 23845 1
+ 23835 23836
+ 9957 23848
+ 9948 23849
+ 64 23850
+ 23851 5
* 5 2128
* 142 142
* 127 23854
* 5 23855
+ 127 9959
+ 23856 23857
+ 9960 23858
+ 23853 23859
+ 9964 23860
+ 23861 17
= 23862 1
+ 23850 5
+ 64 23864
+ 23860 17
+ 9964 23866
+ 9964 1
= 23867 23868
= 23866 1
+ 23849 5
+ 9948 23871
+ 23859 17
+ 23853 23873
+ 23853 1
= 23874 23875
= 23873 1
+ 23848 5
+ 9957 23878
+ 23858 17
+ 9960 23880
+ 9960 1
= 23881 23882
= 23880 1
+ 23836 5
+ 23835 23885
+ 23857 17
+ 23856 23887
+ 23856 1
= 23888 23889
= 23887 1
+ 5 2133
+ 17 23892
+ 127 25
+ 17 128
= 23894 23895
spec 17413 5 17414
spec 23896 2133 23897
+ 2133 5
+ 17 23899
+ 9959 17
+ 127 23901
= 23902 128
+ 9959 1
+ 1 9959
= 23904 23905
spec 15 2133 3260
spec 23906 5 23907
refl 23900
law 23909
subst 23903 23899 23892 23908 23910
+ 23857 1
+ 127 23904
= 23912 23913
spec 17430 2133 17431
spec 23914 5 23915
subst 23891 23900 23893 23911 23916
subst 23891 23893 23837 23898 23917
refl 23886
law 23919
subst 23890 23885 23837 23918 23920
+ 23858 1
+ 23856 23912
= 23922 23923
* 282 282
* 142 23925
* 17 23926
+ 23927 5
+ 23928 1
+ 23927 8
= 23929 23930
all 23931
spec 23 23835 3260
spec 23932 23836 23933
spec 23924 5 23934
subst 23884 23886 23838 23921 23935
refl 23879
law 23937
subst 23883 23878 23838 23936 23938
+ 23859 1
+ 9960 23922
= 23940 23941
* 17 10748
+ 23943 5
+ 23944 1
+ 23943 8
= 23945 23946
all 23947
spec 23 9957 3260
spec 23948 23848 23949
spec 23942 5 23950
subst 23877 23879 23839 23939 23951
refl 23872
law 23953
subst 23876 23871 23839 23952 23954
+ 23860 1
+ 23853 23940
= 23956 23957
* 17 884
+ 23959 5
+ 23960 1
+ 23959 8
= 23961 23962
all 23963
spec 23 9948 3260
spec 23964 23849 23965
spec 23958 5 23966
subst 23870 23872 23840 23955 23967
refl 23865
law 23969
subst 23869 23864 23840 23968 23970
+ 23861 1
+ 9964 23956
= 23972 23973
+ 23899 1
+ 2133 8
= 23975 23976
all 23977
spec 23 64 3260
spec 23978 23850 23979
spec 23974 5 23980
subst 23863 23865 23841 23971 23981
= 23845 42
= 23844 1
+ 9957 17
+ 64 23985
* 23986 17360
+ 9960 127
+ 9964 23988
* 23989 17405
= 23990 1
+ 64 9948
+ 23992 23849
+ 9964 23853
+ 23994 1
+ 9964 23875
= 23995 23996
spec 23978 9948 23979
spec 23997 23849 23998
* 64 17360
* 23985 17360
+ 24000 24001
* 9964 17405
* 23988 17405
+ 24003 24004
= 24005 1
+ 23992 24001
+ 23994 24004
= 24008 23995
= 24004 1
+ 9957 23835
+ 24011 23836
+ 9960 23856
+ 24013 1
+ 9960 23889
= 24014 24015
spec 23948 23835 23949
spec 24016 23836 24017
* 9957 17360
* 17 17360
+ 24019 24020
* 9960 17405
* 127 17405
+ 24022 24023
= 24024 1
+ 24011 24020
+ 24013 24023
= 24027 24014
= 24023 1
+ 10514 2133
* 127 51
+ 24031 9959
= 24032 23905
refl 24030
law 24034
subst 24033 10514 17 10515 24035
* 127 319
+ 24031 341
= 24037 24038
* 142 8
+ 1911 1011
= 24040 24041
all 24042
spec 74 17 3260
spec 24043 51 24044
spec 24039 127 24045
subst 24029 24030 23836 24036 24046
refl 24026
law 24048
subst 24028 24020 23836 24047 24049
+ 1 24023
= 24024 24051
= 24022 1
* 9957 51
* 9957 127
+ 24054 24055
* 9960 51
* 9960 142
+ 24057 24058
= 24059 1
+ 9957 24055
+ 9960 24058
= 24062 23882
= 24058 1
* 2133 127
* 1 24065
* 9959 142
* 5 24067
= 24068 59
spec 10999 127 11000
refl 24066
law 24071
subst 24069 24065 23834 24070 24072
* 9960 1
* 5 10997
= 24074 24075
spec 85 2133 9968
spec 24076 127 24077
subst 24064 24066 23835 24073 24078
refl 24061
law 24080
subst 24063 24055 23835 24079 24081
+ 1 24058
= 24059 24083
spec 53 9957 3260
refl 24056
law 24086
subst 24084 24054 9957 24085 24087
subst 24060 24061 24011 24082 24088
* 9960 319
+ 24057 24074
= 24090 24091
* 23943 8
* 23943 5
* 23943 1
+ 24094 24095
= 24093 24096
all 24097
spec 74 9957 3260
spec 24098 51 24099
spec 24092 127 24100
subst 24053 24056 24011 24089 24101
refl 24021
law 24103
subst 24052 24019 24011 24102 24104
subst 24025 24026 24012 24050 24105
* 23988 1
+ 24074 341
= 24107 24108
* 23944 1
+ 24095 59
= 24110 24111
all 24112
spec 80 9957 3260
spec 24113 17 24114
spec 24109 17360 24115
subst 24010 24021 24012 24106 24116
subst 24010 24012 23849 24018 24117
refl 24007
law 24119
subst 24009 24001 23849 24118 24120
+ 1 24004
= 24005 24122
= 24003 1
* 64 51
* 64 127
+ 24125 24126
* 9964 51
* 9964 142
+ 24128 24129
= 24130 1
+ 64 24126
+ 9964 24129
= 24133 23868
spec 9967 127 9969
refl 24132
law 24136
subst 24134 24126 9948 24135 24137
+ 1 24129
= 24130 24139
spec 53 64 3260
refl 24127
law 24142
subst 24140 24125 64 24141 24143
subst 24131 24132 23992 24138 24144
* 9964 319
+ 24128 9965
= 24146 24147
* 2133 8
* 2133 5
+ 24150 10965
= 24149 24151
all 24152
spec 74 64 3260
spec 24153 51 24154
spec 24148 127 24155
subst 24124 24127 23992 24145 24156
refl 24002
law 24158
subst 24123 24000 23992 24157 24159
subst 24006 24007 23993 24121 24160
* 23989 1
+ 9965 24107
= 24162 24163
* 23899 1
+ 10965 59
= 24165 24166
all 24167
spec 80 64 3260
spec 24168 23985 24169
spec 24164 17360 24170
subst 23991 24002 23993 24161 24171
subst 23991 23993 23851 23999 24172
* 23986 386
* 23989 648
= 24175 24162
refl 24174
law 24177
subst 24176 386 17360 19787 24178
* 1 648
= 23844 24180
= 23843 1
+ 64 9957
+ 24183 17
+ 9964 9960
+ 24185 1
+ 9964 23882
= 24186 24187
spec 23978 9957 23979
spec 24188 17 24189
= 23843 13294
= 23842 1
* 1 23892
* 5 25
+ 9964 59
= 24194 24195
spec 73 5 23296
spec 24196 2133 24197
= 23842 59
= 2006 1
= 2006 42
refl 532
law 24202
subst 24201 436 2133 10003 24203
subst 24200 23899 23892 23908 24204
refl 535
law 24206
subst 24199 532 23892 24205 24207
subst 24192 24193 24183 24198 24208
refl 536
law 24210
subst 24191 535 24183 24209 24211
subst 24182 24184 23986 24190 24212
refl 537
law 24214
subst 24181 536 23986 24213 24215
subst 23984 24174 23987 24179 24216
subst 23984 23987 23851 24173 24217
refl 538
law 24219
subst 23983 537 23851 24218 24220
subst 23847 23852 23841 23982 24221
subst 23846 538 23841 24222 24220
+ 23835 23892
+ 9957 24224
+ 9948 24225
+ 64 24226
+ 17 24227
+ 17 9959
+ 23856 24229
+ 9960 24230
+ 23853 24231
+ 9964 24232
+ 127 24233
= 24234 1
+ 17 24226
+ 64 24236
+ 127 24232
+ 9964 24238
= 24239 23868
= 24238 1
+ 17 24225
+ 9948 24242
+ 127 24231
+ 23853 24244
= 24245 23875
= 24244 1
+ 17 24224
+ 9957 24248
+ 127 24230
+ 9960 24250
= 24251 23882
= 24250 1
+ 23835 23893
+ 127 24229
+ 23856 24255
= 24256 23889
refl 24254
law 24258
subst 24257 23893 23837 23898 24259
+ 127 23889
+ 23856 128
= 24261 24262
spec 17413 23835 17414
spec 24263 23892 24264
subst 24253 24254 23838 24260 24265
refl 24249
law 24267
subst 24252 24248 23838 24266 24268
+ 127 23882
+ 9960 128
= 24270 24271
spec 17413 9957 17414
spec 24272 24224 24273
subst 24247 24249 23839 24269 24274
refl 24243
law 24276
subst 24246 24242 23839 24275 24277
+ 127 23875
+ 23853 128
= 24279 24280
spec 17413 9948 17414
spec 24281 24225 24282
subst 24241 24243 23840 24278 24283
refl 24237
law 24285
subst 24240 24236 23840 24284 24286
+ 127 23868
+ 9964 128
= 24288 24289
spec 17413 64 17414
spec 24290 24226 24291
subst 24235 24237 23841 24287 24292
= 23831 128
= 23830 1
+ 1 1207
+ 51 24296
* 24297 23892
+ 5 10008
+ 51 24299
* 24300 24229
= 24301 1
+ 9948 24011
+ 64 24303
+ 23892 24304
+ 23853 24013
+ 9964 24306
+ 24229 24307
= 24308 1
+ 23835 2133
+ 9957 24310
+ 9948 24311
+ 64 24312
+ 5 24313
+ 23856 9959
+ 9960 24315
+ 23853 24316
+ 9964 24317
+ 17 24318
= 24319 1
+ 5 24312
+ 64 24321
+ 17 24317
+ 9964 24323
= 24324 23868
= 24323 1
+ 5 24311
+ 9948 24327
+ 17 24316
+ 23853 24329
= 24330 23875
= 24329 1
+ 5 24310
+ 9957 24333
+ 17 24315
+ 9960 24335
= 24336 23882
+ 17 23889
+ 23856 25
= 24338 24339
spec 23478 23835 23479
spec 24340 2133 24341
refl 24334
law 24343
subst 24337 24333 24224 24342 24344
+ 17 23882
+ 9960 25
= 24346 24347
spec 23478 9957 23479
spec 24348 24310 24349
subst 24332 24334 24225 24345 24350
refl 24328
law 24352
subst 24331 24327 24225 24351 24353
+ 17 23875
+ 23853 25
= 24355 24356
spec 23478 9948 23479
spec 24357 24311 24358
subst 24326 24328 24226 24354 24359
refl 24322
law 24361
subst 24325 24321 24226 24360 24362
+ 17 23868
+ 9964 25
= 24364 24365
spec 23478 64 23479
spec 24366 24312 24367
subst 24320 24322 24227 24363 24368
+ 2133 24304
+ 5 24370
+ 9959 24307
+ 17 24372
= 24373 25
= 24372 1
+ 2133 24303
+ 64 24376
+ 9959 24306
+ 9964 24378
= 24379 23868
= 24378 1
+ 2133 24011
+ 9948 24382
+ 9959 24013
+ 23853 24384
= 24385 23875
= 24384 1
+ 2133 23835
+ 9957 24388
+ 9959 23856
+ 9960 24390
= 24391 23882
spec 23906 23835 23907
refl 24389
law 24394
subst 24392 24388 24310 24393 24395
+ 9959 23882
+ 9960 23904
= 24397 24398
+ 10748 8
+ 10748 1
+ 5 24401
= 24400 24402
all 24403
spec 34 2133 3260
spec 24404 9957 24405
spec 24399 23835 24406
subst 24387 24389 24311 24396 24407
refl 24383
law 24409
subst 24386 24382 24311 24408 24410
+ 9959 23875
+ 23853 23904
= 24412 24413
spec 24404 9948 24405
spec 24414 24011 24415
subst 24381 24383 24312 24411 24416
refl 24377
law 24418
subst 24380 24376 24312 24417 24419
+ 9959 23868
+ 9964 23904
= 24421 24422
spec 24404 64 24405
spec 24423 24303 24424
subst 24375 24377 24313 24420 24425
refl 24371
law 24427
subst 24374 24370 24313 24426 24428
+ 24229 1
+ 17 23904
= 24430 24431
spec 23152 2133 23153
spec 24432 24304 24433
subst 24309 24371 24314 24429 24434
subst 24309 24314 24227 24369 24435
* 51 23892
* 24296 23892
+ 24437 24438
* 51 24229
* 24299 24229
+ 24440 24441
= 24442 1
+ 23892 24438
+ 24229 24441
= 24445 24430
= 24441 1
+ 9948 23835
+ 24183 24448
+ 23853 23856
+ 24185 24450
= 24451 1
+ 9957 24448
+ 64 24453
+ 9960 24450
+ 9964 24455
= 24456 23868
+ 9960 23875
+ 23853 23882
= 24458 24459
+ 23943 1
+ 5 24461
= 23946 24462
all 24463
spec 34 9957 3260
spec 24464 9948 24465
spec 24460 23835 24466
refl 24454
law 24468
subst 24457 24453 24303 24467 24469
spec 24188 24448 24189
subst 24452 24454 24304 24470 24471
* 1207 23892
+ 24193 24473
* 5 24229
* 10008 24229
+ 24475 24476
= 24477 1
+ 24183 24473
+ 24185 24476
= 24480 24186
= 24476 1
* 1207 5
* 1207 2133
+ 24483 24484
* 10008 17
* 10008 9959
+ 24486 24487
= 24488 1
+ 9948 24484
+ 23853 24487
= 24491 23875
= 24487 1
* 127 2133
* 1 24494
* 142 9959
* 5 24496
= 24497 59
= 24496 1
* 436 127
* 2005 142
= 24501 10000
refl 24500
law 24503
subst 24502 436 2133 10003 24504
= 1 24501
* 142 341
= 10946 24507
spec 10028 17 10029
spec 24508 127 24509
subst 24506 24500 24494 24510 24504
subst 24499 24500 24065 24505 24511
subst 24499 24065 23834 24070 24512
refl 24495
law 24514
subst 24498 24494 23834 24513 24515
spec 10011 2133 10012
subst 24493 24495 23835 24516 24517
refl 24490
law 24519
subst 24492 24484 23835 24518 24520
+ 1 24487
= 24488 24522
= 24486 1
* 5 161
= 24525 59
refl 8885
law 24527
subst 24526 163 9938 16551 24528
spec 10011 5 10012
subst 24524 8885 9948 24529 24530
refl 24485
law 24532
subst 24523 24483 9948 24531 24533
subst 24489 24490 24448 24521 24534
* 10008 25
+ 24486 10009
= 24536 24537
* 2123 8
* 2123 5
* 2123 1
+ 24540 24541
= 24539 24542
all 24543
spec 74 1207 3260
spec 24544 5 24545
spec 24538 2133 24546
subst 24482 24485 24448 24535 24547
refl 24479
law 24549
subst 24481 24473 24448 24548 24550
+ 1 24476
= 24477 24552
refl 24474
law 24554
subst 24553 24193 24183 24198 24555
subst 24478 24479 24449 24551 24556
* 24299 1
+ 59 10009
= 24558 24559
spec 79 1207 23322
spec 24560 23892 24561
subst 24447 24474 24449 24557 24562
subst 24447 24449 24304 24472 24563
refl 24444
law 24565
subst 24446 24438 24304 24564 24566
+ 1 24441
= 24442 24568
= 24440 1
* 51 2133
+ 248 24571
* 51 9959
+ 15003 24573
= 24574 1
+ 5 24571
+ 17 24573
= 24577 25
spec 56 2133 3260
refl 24576
law 24580
subst 24578 24571 2133 24579 24581
+ 1 24573
= 24574 24583
refl 24572
law 24585
subst 24584 248 5 19753 24586
subst 24575 24576 23892 24582 24587
* 51 25
+ 15003 55
= 24589 24590
* 51 8
+ 248 55
= 24592 24593
all 24594
spec 74 51 3260
spec 24595 5 24596
spec 24591 2133 24597
subst 24570 24572 23892 24588 24598
refl 24439
law 24600
subst 24569 24437 23892 24599 24601
subst 24443 24444 24305 24567 24602
* 24300 1
+ 55 24558
= 24604 24605
spec 19765 24296 19766
spec 24606 23892 24607
subst 24302 24439 24305 24603 24608
subst 24302 24305 24227 24436 24609
* 24297 532
* 24300 2006
= 24612 24604
refl 24611
law 24614
subst 24613 532 23892 24205 24615
* 1 2006
= 23830 24617
= 753 1
+ 24296 51
+ 24299 51
= 24621 1
+ 51 1207
+ 1 24623
+ 5 319
+ 51 8
= 24625 24626
spec 34 1 3260
spec 33 51 24628
spec 24627 1207 24629
+ 1207 51
+ 1 24631
+ 10008 51
+ 5 24633
= 24634 8
+ 10008 1
+ 1 10008
= 24636 24637
spec 15 1207 3260
spec 24638 51 24639
refl 24632
law 24641
subst 24635 24631 24623 24640 24642
+ 24299 1
+ 5 24636
= 24644 24645
spec 22 1207 23194
spec 24646 51 24647
subst 24622 24632 24624 24643 24648
subst 24622 24624 24297 24630 24649
s 24296
= 1 24621
+ 24296 0
s 24653
+ 24299 0
s 24655
= 24656 208
add0 24296
law 24658
refl 24654
law 24660
subst 24657 24653 24296 24659 24661
addS 24296 0
law 24663
subst 24622 24654 24651 24662 24664
refl 24620
law 24666
subst 24652 24620 24651 24665 24667
= 753 208
= 655 1
* 17360 1
* 17405 5
= 24672 1
+ 55 341
+ 248 1911
= 24675 1
+ 1 341
+ 5 1911
= 24678 8
refl 24677
law 24680
subst 24679 341 1207 10017 24681
+ 1 1911
= 24675 24683
refl 24674
law 24685
subst 24684 55 1 18931 24686
subst 24676 24677 24296 24682 24687
spec 19760 1 19767
subst 24673 24674 24296 24688 24689
= 655 64
refl 391
law 24692
subst 24691 386 17360 19787 24693
subst 24670 24671 24296 24690 24694
refl 531
law 24696
subst 24669 391 24296 24695 24697
subst 24619 24651 24620 24668 24698
subst 24619 24620 24297 24650 24699
refl 533
law 24701
subst 24618 531 24297 24700 24702
subst 24295 24611 24298 24616 24703
subst 24295 24298 24227 24610 24704
refl 534
law 24706
subst 24294 533 24227 24705 24707
subst 23832 24228 23841 24293 24708
subst 23832 23841 538 24223 24709
gen 24710
gen 24711
gen 24712
gen 24713
mp 543 23829 24714
intro 24715
imp 510 22645
all 24717
imp 24718 89
all 24719
imp 24720 89
imp 219 24721
all 24722
spec 24722 1 3260
mp 107 24724 19120
intro 24725
imp 390 22645
all 24727
imp 24728 89
all 24729
imp 24730 89
imp 466 24731
imp 24722 24732
all 24733
imp 18854 521
all 24735
imp 24736 89
all 24737
imp 24738 89
imp 112 24739
ind 24722
s 12090
* 24742 1
* 268 0
s 24744
= 24743 24745
imp 24746 89
all 24747
imp 24748 89
imp 18854 24749
all 24750
spec 24737 0 3260
mp 24751 24752 18869
intro 24753
intro 24754
mp 24740 24741 24755
spec 21880 5 21881
mp 117 24757 21883
mp 466 24758 3260
mp 219 3260 24759
* 5690 17
s 24761
= 22655 24762
imp 24763 89
all 24764
imp 24765 89
imp 11147 24766
all 24767
imp 24768 89
all 24769
imp 24770 89
* 471 5
= 24772 22840
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
all 24777
* 601 5
= 24779 22851
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
imp 1973 24786
imp 22787 24787
imp 21404 24788
imp 5928 24789
imp 12080 2499
imp 332 24791
all 24792
* 772 5
s 22876
= 24794 24795
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
imp 466 24802
imp 11134 24803
imp 24793 24804
imp 11242 24805
all 24806
imp 451 2217
imp 332 24808
all 24809
* 805 5
* 3468 1
s 24812
= 24811 24813
imp 24814 89
all 24815
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
imp 466 24820
imp 462 24821
imp 24810 24822
imp 9645 24823
all 24824
all 24825
spec 487 127 3260
spec 24826 17 24827
spec 24807 17 24828
spec 24790 5 24829
mp 447 24830 3260
mp 458 24831 3260
spec 107 17 3260
mp 11032 24832 24833
mp 827 24834 3260
* 22969 17
s 24836
= 22997 24837
imp 24838 89
all 24839
imp 24840 89
imp 14288 24841
all 24842
imp 24843 89
all 24844
imp 24845 89
= 7 876
imp 24847 89
all 24848
imp 24849 89
* 21642 1
* 2735 17
s 24852
= 24851 24853
imp 24854 89
all 24855
imp 24856 89
imp 24850 24857
all 24858
imp 24859 89
all 24860
imp 24861 89
* 142 24837
+ 24863 17
* 22969 24864
s 24865
= 22997 24866
imp 24867 89
all 24868
imp 24869 89
imp 14288 24870
all 24871
* 17 22840
+ 24873 1
spec 24860 24874 3260
* 805 1
= 24876 5
imp 24877 89
all 24878
imp 24879 89
s 23072
* 22704 24881
* 127 24881
+ 24883 5
* 5690 24884
s 24885
= 1 24866
* 22969 1
s 24888
* 142 24889
+ 24890 1
* 22969 24891
s 24892
* 22971 24889
= 24893 24894
* 2735 1
s 24896
* 5 24897
+ 24898 1
* 2735 24899
s 24900
* 2735 5
s 24902
* 24903 24897
= 24901 24904
all 24905
spec 498 5690 3260
spec 24906 127 24907
spec 24895 5 24908
refl 24886
law 24910
subst 24887 24886 24882 24909 24911
imp 10409 89
* 22971 24837
= 22997 24914
imp 24915 89
all 24916
imp 24917 89
* 2735 282
s 24919
= 24876 24920
imp 24921 89
all 24922
imp 24923 89
* 24920 5
= 24876 24925
imp 24926 89
all 24927
imp 24928 89
imp 24924 24929
= 22921 17
imp 24931 89
all 24932
imp 24933 89
= 22921 69
imp 24935 89
all 24936
imp 24937 89
imp 24934 24938
all 24939
* 208 599
s 24941
spec 352 24942 3260
spec 24940 22704 24943
spec 24930 24881 24944
= 24851 24920
imp 24946 89
all 24947
imp 24948 89
imp 11608 24949
spec 24950 1 3260
spec 224 142 22599
spec 354 142 11148
mp 14288 24953 3260
mp 15041 24952 24954
mp 24913 24955 3260
mp 2014 24951 24956
mp 23001 24945 24957
mp 24918 3260 24958
intro 24959
* 2735 127
s 24961
* 24920 24962
= 24851 24963
imp 24964 89
all 24965
imp 24966 89
subst 5399 1 142 3260 5468
* 876 777
s 24969
* 24970 1
= 24971 5
imp 24972 89
all 24973
imp 24974 89
* 24881 22704
= 1 24914
* 22971 1
* 1 22971
= 24978 24979
spec 66 22704 3260
spec 24980 24881 24981
refl 24882
law 24983
subst 24977 24882 24976 24982 24984
* 20740 1
= 24986 24837
imp 24987 89
all 24988
imp 24989 89
= 24971 24962
imp 24991 89
all 24992
imp 24993 89
* 24962 5
= 24971 24995
imp 24996 89
all 24997
imp 24998 89
imp 24994 24999
* 1412 810
s 25001
* 25002 1
= 25003 17
imp 25004 89
all 25005
imp 25006 89
= 25003 69
imp 25008 89
all 25009
imp 25010 89
imp 25007 25011
all 25012
spec 352 20711 3260
spec 25013 24881 25014
spec 25000 22704 25015
* 20711 17
= 25017 24881
spec 24988 17 3260
mp 25018 25019 3260
intro 25020
mp 24990 25016 25021
subst 24975 24976 24882 24985 25022
subst 24967 142 1 24968 25023
mp 24918 3260 25024
intro 25025
mp 24913 24960 25026
intro 25027
dne 25028
subst 24880 24882 24886 24912 25029
intro 25030
gen 25031
mp 24872 24875 25032
intro 25033
mp 24862 3260 25034
intro 25035
gen 25036
mp 24775 3260 25037
intro 25038
dne 25039
mp 24846 3260 25040
intro 25041
gen 25042
mp 24778 24835 25043
intro 25044
dne 25045
mp 24771 3260 25046
intro 25047
gen 25048
mp 24720 24760 25049
intro 25050
dne 25051
intro 25052
intro 25053
gen 25054
mp 24734 24756 25055
mp 24723 24726 25056
intro 25057
intro 25058
gen 25059
gen 25060
mp 530 24716 25061
intro 25062
* 17 19560
+ 25064 5
* 127 25065
s 25066
= 25067 1
* 17 17
* 5 25069
* 1 25070
+ 1494 9964
+ 25071 25072
+ 51 25073
s 436
* 25075 19560
= 1 25076
= 25076 1
+ 51 9964
+ 51 1494
* 25079 25080
+ 51 2133
* 25082 19594
= 25083 1
+ 25071 9964
+ 25080 25085
* 5 23834
+ 25087 2133
+ 19594 25088
= 25089 1
+ 1494 25085
+ 51 25091
+ 9938 25088
+ 51 25093
= 25094 319
+ 25087 1
+ 9938 25096
+ 9938 1
+ 25087 25098
= 25097 25099
+ 2128 8
+ 5 19598
= 25101 25102
all 25103
spec 34 1494 3260
spec 25104 25071 25105
spec 25100 9964 25106
refl 25092
law 25108
subst 25095 25091 25073 25107 25109
+ 19594 1
+ 51 25098
= 25111 25112
+ 19761 1
= 25114 24626
all 25115
spec 23 51 3260
spec 25116 1494 25117
spec 25113 25085 25118
subst 25090 25092 25074 25110 25119
* 51 25080
* 9964 25080
+ 25121 25122
* 51 19594
* 2133 19594
+ 25124 25125
= 25126 1
+ 25080 25122
+ 19594 25125
= 25129 25111
= 25125 1
+ 9964 25071
+ 2133 1
+ 1 2133
= 25133 25134
spec 15 9964 3260
spec 25135 25071 25136
* 9964 1494
+ 24128 25138
* 2133 51
* 2133 9938
+ 25140 25141
= 25142 1
+ 9964 25138
+ 2133 25141
= 25145 25133
= 25141 1
* 1 25069
* 5 25148
* 5 23833
* 17 25150
= 25151 1
* 64 25069
spec 9967 25069 9969
* 59 25069
* 69 23833
* 1 23833
= 25156 25157
refl 25155
law 25159
subst 25158 59 64 9977 25160
= 1 25156
spec 84 25069 9987
subst 25162 25155 25149 25163 25160
subst 25152 25155 25153 25161 25164
subst 25152 25153 25071 25154 25165
* 17 1494
* 5 25167
* 127 9938
* 17 25169
= 25170 70
= 25169 1
* 1494 17
spec 10974 17 10975
* 70 17
* 163 127
= 25176 1207
refl 25175
law 25178
subst 25177 70 1494 10601 25179
= 1 25176
spec 9984 17 10986
subst 25181 25175 25167 25182 25179
subst 25172 25175 25173 25180 25183
subst 25172 25173 25148 25174 25184
refl 25168
law 25186
subst 25171 25167 25148 25185 25187
spec 13020 1494 13021
subst 25147 25168 25149 25188 25189
subst 25147 25149 25071 25166 25190
refl 25144
law 25192
subst 25146 25138 25071 25191 25193
+ 1 25141
= 25142 25195
spec 53 9964 3260
refl 25139
law 25198
subst 25196 24128 9964 25197 25199
subst 25143 25144 25132 25194 25200
* 2133 319
+ 25140 10965
= 25202 25203
* 9959 8
+ 10966 10997
= 25205 25206
all 25207
spec 74 9964 3260
spec 25208 51 25209
spec 25204 1494 25210
subst 25131 25139 25132 25201 25211
subst 25131 25132 25085 25137 25212
refl 25128
law 25214
subst 25130 25122 25085 25213 25215
+ 1 25125
= 25126 25217
= 25124 1
* 51 51
* 51 1494
+ 25220 25221
* 51 9938
+ 25220 25223
= 25224 1
+ 51 25221
+ 51 25223
= 25227 319
spec 56 1494 3260
refl 25226
law 25230
subst 25228 25221 1494 25229 25231
+ 1 25223
= 25224 25233
spec 56 51 3260
refl 25222
law 25236
subst 25234 25220 51 25235 25237
subst 25225 25226 25080 25232 25238
* 51 319
+ 25220 55
= 25240 25241
spec 24595 51 24596
spec 25242 1494 25243
subst 25219 25222 25080 25239 25244
refl 25123
law 25246
subst 25218 25121 25080 25245 25247
subst 25127 25128 25086 25216 25248
* 25082 1
+ 55 10965
= 25250 25251
spec 19765 9964 19766
spec 25252 25080 25253
subst 25084 25123 25086 25249 25254
subst 25084 25086 25074 25120 25255
* 25079 489
* 25082 19560
= 25258 25250
= 19560 1
+ 1494 51
+ 1 9938
= 25098 25262
spec 15 1494 3260
spec 25263 51 25264
s 1494
= 1 19597
= 19597 1
+ 1494 0
s 25269
= 19614 208
add0 1494
law 25272
refl 25270
law 25274
subst 25271 25269 1494 25273 25275
addS 1494 0
law 25277
subst 25268 25270 25266 25276 25278
refl 25261
law 25280
subst 25267 25261 25266 25279 25281
= 19560 208
refl 489
law 25284
subst 25283 70 1494 10601 25285
subst 25260 25266 25261 25282 25286
subst 25260 25261 25080 25265 25287
refl 25257
law 25289
subst 25259 489 25080 25288 25290
* 1 19560
= 25076 25292
= 25075 1
+ 9964 51
spec 25135 51 25136
s 9964
+ 2133 51
= 1 25298
= 25298 1
+ 9964 0
s 25301
+ 2133 0
s 25303
= 25304 208
add0 9964
law 25306
refl 25302
law 25308
subst 25305 25301 9964 25307 25309
addS 9964 0
law 25311
subst 25300 25302 25297 25310 25312
refl 25295
law 25314
subst 25299 25295 25297 25313 25315
= 25075 208
refl 494
law 25318
subst 25317 69 9964 10482 25319
subst 25294 25297 25295 25316 25320
subst 25294 25295 25079 25296 25321
refl 495
law 25323
subst 25293 494 25079 25322 25324
subst 25078 25257 25081 25291 25325
subst 25078 25081 25074 25256 25326
subst 25077 495 25074 25327 25324
+ 25073 51
+ 9938 2133
+ 25087 25330
+ 25331 51
= 25332 1
+ 51 25072
+ 25071 25334
+ 25087 319
+ 51 25096
= 25336 25337
* 17 23855
+ 25339 8
+ 25339 1
+ 5 25341
= 25340 25342
all 25343
spec 34 25071 3260
spec 25344 51 25345
spec 25338 25072 25346
+ 25072 51
+ 25071 25348
+ 25330 51
+ 25087 25350
= 25351 25096
= 25350 1
+ 1494 25079
+ 9938 319
= 25355 25112
spec 25104 51 25105
spec 25356 9964 25357
+ 1494 25295
+ 9938 25298
= 25360 25098
refl 25359
law 25362
subst 25361 25295 25079 25296 25363
+ 25330 1
+ 9938 25133
= 25365 25366
+ 2128 5
+ 25368 1
= 25369 25101
all 25370
spec 23 1494 3260
spec 25371 9964 25372
spec 25367 51 25373
subst 25353 25359 25354 25364 25374
subst 25353 25354 25334 25358 25375
refl 25349
law 25377
subst 25352 25348 25334 25376 25378
+ 25331 1
+ 25087 25365
= 25380 25381
+ 25339 5
+ 25383 1
= 25384 25340
all 25385
spec 23 25071 3260
spec 25386 25072 25387
spec 25382 51 25388
subst 25333 25349 25335 25379 25389
subst 25333 25335 25074 25347 25390
s 25073
= 1 25332
+ 25073 0
s 25394
+ 25331 0
s 25396
= 25397 208
add0 25073
law 25399
refl 25395
law 25401
subst 25398 25394 25073 25400 25402
addS 25073 0
law 25404
subst 25333 25395 25392 25403 25405
refl 25329
law 25407
subst 25393 25329 25392 25406 25408
= 25067 208
= 25066 1
* 1 9964
+ 25412 5
+ 1 25413
* 17 25414
+ 9954 17
+ 5 25416
* 127 25417
= 25418 1
* 17 25413
+ 70 25420
* 127 25416
+ 163 25422
= 25423 1
+ 1494 25420
+ 9938 25422
= 25426 25098
= 25422 1
* 17 25412
+ 25429 69
* 127 9954
+ 25431 436
= 25432 1
+ 25071 69
+ 25087 436
= 25435 25096
refl 25434
law 25437
subst 25436 69 9964 10482 25438
+ 1 436
= 25432 25440
= 25431 1
* 17 9964
* 1 25443
* 5 24494
= 25445 59
= 24494 1
* 9964 17
spec 13020 17 13021
* 69 17
= 24500 1207
refl 25450
law 25452
subst 25451 69 9964 10482 25453
= 1 24500
spec 13030 17 13031
subst 25455 25450 25443 25456 25453
subst 25447 25450 25448 25454 25457
subst 25447 25448 25070 25449 25458
refl 25444
law 25460
subst 25446 25443 25070 25459 25461
* 1494 9964
spec 10974 9964 10975
* 70 9964
* 163 2133
= 25466 9957
refl 25465
law 25468
subst 25467 70 1494 10601 25469
= 1 25466
spec 9984 9964 10986
subst 25471 25465 25429 25472 25469
subst 25442 25465 25463 25470 25473
subst 25442 25463 25444 25464 25474
subst 25442 25444 25071 25462 25475
refl 25430
law 25477
subst 25441 25429 25071 25476 25478
subst 25433 25434 25085 25439 25479
+ 9954 1
* 127 25481
+ 25431 341
= 25482 25483
spec 24043 25412 24044
spec 25484 5 25485
subst 25428 25430 25085 25480 25486
refl 25425
law 25488
subst 25427 25420 25085 25487 25489
+ 1 25422
= 25423 25491
refl 25421
law 25493
subst 25492 70 1494 10601 25494
subst 25424 25425 25091 25490 25495
spec 24043 1 24044
spec 23259 25413 25497
subst 25419 25421 25091 25496 25498
subst 25419 25091 25073 25107 25499
= 25066 341
= 25065 1
+ 25413 1
+ 25416 5
= 25504 1
+ 25412 13
+ 9954 8
+ 5 25481
= 25507 25508
* 17 9959
+ 25510 8
+ 25510 1
+ 5 25512
= 25511 25513
all 25514
spec 34 25412 3260
spec 25515 1 25516
spec 25509 5 25517
+ 25412 8
+ 9954 18
= 25520 25481
refl 25519
law 25522
subst 25521 8 13 13735 25523
+ 25416 1
+ 9954 25
= 25525 25526
+ 25510 5
+ 25528 1
= 25529 25511
all 25530
spec 23 25412 3260
spec 25531 5 25532
spec 25527 1 25533
subst 25505 25519 25506 25524 25534
subst 25505 25506 25414 25518 25535
= 25065 13
= 25064 1
* 5 25080
* 17 19594
= 25540 1
+ 5 25412
spec 11680 25412 11681
* 5 1494
+ 23244 25544
* 17 9938
+ 10514 25546
= 25547 1
+ 5 25544
+ 17 25546
= 25550 25
= 25546 1
* 64 17
spec 9967 17 9969
* 59 17
* 69 127
= 25556 1207
refl 25555
law 25558
subst 25557 59 64 9977 25559
= 1 25556
spec 84 17 9987
subst 25561 25555 25544 25562 25559
subst 25552 25555 25553 25560 25563
subst 25552 25553 25412 25554 25564
refl 25549
law 25566
subst 25551 25544 25412 25565 25567
+ 1 25546
= 25547 25569
refl 25545
law 25571
subst 25570 23244 5 17096 25572
subst 25548 25549 25542 25568 25573
spec 23275 1494 23276
subst 25541 25545 25542 25574 25575
subst 25541 25542 25413 25543 25576
= 25064 70
refl 490
law 25579
subst 25578 489 25080 25288 25580
subst 25538 25539 25413 25577 25581
refl 491
law 25583
subst 25537 490 25413 25582 25584
subst 25502 25503 25414 25536 25585
refl 492
law 25587
subst 25501 491 25414 25586 25588
subst 25411 25415 25073 25500 25589
refl 493
law 25591
subst 25410 492 25073 25590 25592
subst 25068 25392 25329 25409 25593
subst 25068 25329 25074 25391 25594
subst 25068 25074 495 25328 25595
gen 25596
gen 25597
gen 25598
mp 499 25063 25599
intro 25600
* 2789 5
* 20711 1
s 25603
= 25602 25604
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
all 25609
imp 25610 89
= 58 282
imp 25612 89
all 25613
spec 21403 208 3260
spec 323 1 3260
mp 323 25615 25616
= 128 142
imp 25618 89
all 25619
imp 25620 89
spec 11155 127 11168
+ 208 5
= 25623 17
spec 508 5 3260
+ 6 17
= 25626 1
+ 51 13
+ 183 5
= 1 25629
= 25629 1
+ 17358 5
= 25632 1
+ 51 18
= 25634 319
refl 24626
law 25636
subst 25635 8 13 13735 25637
+ 17358 1
+ 51 25
= 25639 25640
spec 25116 5 25117
spec 25641 1 25642
subst 25633 24626 25628 25638 25643
= 25629 13
= 183 1
spec 11680 51 11681
= 1 17378
= 17378 1
= 17383 208
refl 19017
law 25651
subst 25650 12800 5 12802 25652
addS 5 0
law 25654
subst 25649 19017 6 25653 25655
refl 19012
law 25657
subst 25648 19012 6 25656 25658
subst 25646 19012 19761 25647 25659
refl 7
law 25661
subst 25645 6 19761 25660 25662
subst 25631 25114 25628 25644 25663
subst 25630 7 25628 25664 25662
+ 319 5
spec 25116 1 25117
spec 25115 5 25667
= 25626 42
refl 25623
law 25670
subst 25669 208 319 19037 25671
subst 25627 25666 25628 25668 25672
subst 25627 25628 7 25665 25673
subst 25627 7 17 3260 25674
mp 25624 25625 25675
intro 25676
mp 510 25622 25677
mp 25621 25678 3260
mp 1973 25617 25679
* 5614 5
s 24986
= 25681 25682
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
all 25687
imp 25688 89
* 2789 1
* 2788 2788
* 2788 25691
s 25692
= 25690 25693
imp 25694 89
all 25695
= 319 2788
imp 25697 89
all 25698
imp 25699 89
spec 434 467 3260
= 319 655
imp 25702 89
all 25703
imp 25704 89
imp 332 25705
imp 12020 25706
spec 339 183 3260
spec 25707 282 25708
mp 12016 25709 22818
mp 11242 25710 3260
mp 25700 25701 25711
* 650 777
s 25713
* 25714 5
s 24971
= 25715 25716
imp 25717 89
all 25718
imp 25719 89
imp 25720 89
all 25721
imp 25722 89
* 648 5613
* 19523 25724
+ 25725 5
* 5614 25726
= 25727 25682
imp 25728 89
all 25729
imp 25730 89
* 386 2788
* 12116 25732
+ 25733 1
spec 25721 25734 3260
* 2789 25734
* 20711 25733
s 25737
= 25736 25738
spec 25729 25733 3260
= 25727 1
* 2789 25733
+ 25742 25690
* 5614 25725
+ 25744 25681
= 25745 1
+ 25742 25693
* 5613 5613
* 5613 25748
s 25749
+ 25744 25750
= 25751 1
* 600 25733
s 25753
+ 25742 25754
* 20665 25725
s 25756
+ 25744 25757
= 25758 1
+ 2789 600
* 25760 25733
s 25761
+ 5614 20665
* 25763 25725
s 25764
* 1 25725
s 25766
= 25765 25767
= 1 20740
= 20740 1
+ 386 183
* 25771 599
s 25772
+ 648 386
* 25774 606
s 25775
= 25776 1
+ 2788 600
s 25778
= 1 25763
+ 5614 1
+ 5613 1
s 25782
= 25781 25783
spec 11 2788 3260
spec 25784 600 25785
refl 25760
law 25787
subst 25780 25760 25779 25786 25788
= 25776 208
* 25774 1
+ 658 391
= 25791 25792
+ 650 5
* 25794 1
+ 22096 59
= 25795 25796
all 25797
spec 80 386 3260
spec 25798 183 25799
spec 25793 599 25800
refl 25773
law 25802
subst 25790 25772 25778 25801 25803
subst 25777 25779 25760 25789 25804
s 12895
= 20740 25806
+ 386 17
s 25808
= 1 25774
addS 386 17
law 25811
refl 25771
law 25813
subst 25810 25771 25809 25812 25814
= 650 208
+ 648 127
= 1 25817
refl 25808
law 25819
subst 25818 25808 142 3260 25820
refl 648
law 25822
subst 25816 142 25808 25821 25823
subst 23408 25809 25771 25815 25824
refl 20711
law 25826
subst 25807 648 25771 25825 25827
subst 25770 25773 25760 25805 25828
subst 25769 20711 25760 25829 25827
refl 25762
law 25831
subst 25768 25760 20711 25830 25832
+ 25742 25753
s 25834
+ 25744 25756
s 25836
= 25837 208
= 1 25764
* 25763 1
* 5614 1
* 20665 1
+ 25841 25842
= 25840 25843
+ 25714 5
* 25845 1
* 25714 1
+ 25847 59
= 25846 25848
all 25849
spec 80 2789 3260
spec 25850 600 25851
spec 25844 25733 25852
refl 25761
law 25854
subst 25839 25761 25834 25853 25855
refl 25835
law 25857
subst 25838 25834 25761 25856 25858
addS 25742 25753
law 25860
subst 25759 25835 25762 25859 25861
subst 25759 25762 25738 25833 25862
+ 25744 208
= 25751 25864
= 1 25756
= 25756 1
* 183 12116
* 599 25732
* 25868 25869
* 606 25724
* 1 25871
= 25872 25749
* 386 19523
= 1 25874
= 25874 1
* 386 12102
* 386 17
* 648 25878
= 25879 658
refl 25877
law 25881
subst 25880 12102 599 3260 25882
+ 9954 9938
+ 9964 25884
+ 5 25885
= 1 25879
= 25879 1
+ 5 9964
* 17360 25889
* 17405 23836
= 25891 1
+ 25889 25884
+ 23836 1
+ 17 25133
= 25894 25895
spec 23152 9964 23153
spec 25896 25884 25897
* 51 25889
* 127 25889
+ 25899 25900
* 51 23836
* 142 23836
+ 25902 25903
= 25904 1
+ 25889 25900
+ 23836 25903
= 25907 25894
= 25903 1
+ 9938 9954
spec 19600 9954 19601
* 127 9964
+ 163 25912
* 142 2133
+ 161 25914
= 25915 1
+ 9938 25912
+ 2128 25914
= 25918 19598
= 25914 1
* 5 436
* 17 2005
= 25922 70
refl 25921
law 25924
subst 25923 436 2133 10003 25925
* 9938 17
spec 10041 17 10042
* 163 17
* 161 127
= 25930 1207
refl 25929
law 25932
subst 25931 163 9938 16551 25933
= 1 25930
spec 16557 17 16558
subst 25935 25929 25912 25936 25933
subst 25920 25929 25927 25934 25937
subst 25920 25927 25921 25928 25938
subst 25920 25921 9954 25926 25939
refl 25917
law 25941
subst 25919 25912 9954 25940 25942
+ 1 25914
= 25915 25944
refl 25913
law 25946
subst 25945 163 9938 16551 25947
subst 25916 25917 25910 25943 25948
* 142 25
+ 161 1011
= 25950 25951
* 282 8
+ 1879 1399
= 25953 25954
all 25955
spec 74 127 3260
spec 25956 5 25957
spec 25952 9964 25958
subst 25909 25913 25910 25949 25959
subst 25909 25910 25884 25911 25960
refl 25906
law 25962
subst 25908 25900 25884 25961 25963
+ 1 25903
= 25904 25965
= 25902 1
* 51 9964
+ 248 25968
+ 15003 24571
= 25970 1
+ 5 25968
+ 17 24571
= 25973 25
spec 56 9964 3260
refl 25972
law 25976
subst 25974 25968 9964 25975 25977
+ 1 24571
= 25970 25979
refl 25969
law 25981
subst 25980 248 5 19753 25982
subst 25971 25972 25889 25978 25983
spec 24591 9964 24597
subst 25967 25969 25889 25984 25985
refl 25901
law 25987
subst 25966 25899 25889 25986 25988
subst 25905 25906 25893 25964 25989
spec 19760 25889 19767
subst 25892 25901 25893 25990 25991
subst 25892 25893 25886 25898 25992
* 17360 12102
* 17405 25878
= 25995 19758
= 25878 1
* 17358 5
* 17360 17
= 25999 1
+ 248 69
+ 15003 436
= 26002 1
+ 5 69
+ 17 436
= 26005 25
refl 26004
law 26007
subst 26006 69 9964 10482 26008
= 26002 25440
refl 26001
law 26011
subst 26010 248 5 19753 26012
subst 26003 26004 25889 26009 26013
= 24671 24674
spec 19765 17 19766
spec 26015 5 26016
subst 26000 26001 25889 26014 26017
= 25878 1494
refl 12102
law 26020
subst 26019 183 17358 17395 26021
subst 25997 25998 25889 26018 26022
refl 25994
law 26024
subst 25996 12102 25889 26023 26025
* 1 25878
= 25879 26027
subst 26028 386 17360 19787 25882
subst 25888 25994 25890 26026 26029
subst 25888 25890 25886 25993 26030
subst 25887 25877 25886 26031 25882
* 17358 19736
+ 17 2128
* 17360 26034
= 26035 1
+ 9964 9954
+ 19736 26037
+ 2133 25510
+ 26034 26039
= 26040 1
+ 9938 26037
+ 5 26042
+ 2128 26039
+ 17 26044
= 26045 25
= 26044 1
+ 9964 25910
+ 2128 25510
+ 2133 26049
= 26050 25133
refl 26048
law 26052
subst 26051 25910 25884 25911 26053
+ 2128 25133
+ 2133 19598
= 26055 26056
+ 884 8
+ 884 1
+ 5 26059
= 26058 26060
all 26061
spec 34 9938 3260
spec 26062 9964 26063
spec 26057 9954 26064
subst 26047 26048 25885 26054 26065
refl 26043
law 26067
subst 26046 26042 25885 26066 26068
+ 26034 1
+ 17 19598
= 26070 26071
spec 23152 9938 23153
spec 26072 26037 26073
subst 26041 26043 25886 26069 26074
* 51 19736
* 17 19736
+ 26076 26077
* 51 26034
* 127 26034
+ 26079 26080
= 26081 1
+ 19736 26077
+ 26034 26080
= 26084 26070
= 26080 1
+ 69 25546
* 127 2128
+ 436 26088
= 26089 1
+ 9964 25546
+ 2133 26088
= 26092 25133
= 26088 1
* 9964 127
spec 13020 127 13021
* 436 142
= 26097 10000
refl 25556
law 26099
subst 26098 69 9964 10482 26100
= 1 26097
spec 13030 127 13031
subst 26102 25556 25546 26103 26100
subst 26094 25556 26095 26101 26104
subst 26094 26095 9954 26096 26105
refl 26091
law 26107
subst 26093 25546 9954 26106 26108
+ 1 26088
= 26089 26110
refl 26087
law 26112
subst 26111 69 9964 10482 26113
subst 26090 26091 26037 26109 26114
* 127 25
+ 436 341
= 26116 26117
spec 24043 5 24044
spec 26118 9938 26119
subst 26086 26087 26037 26115 26120
refl 26083
law 26122
subst 26085 26077 26037 26121 26123
+ 1 26080
= 26081 26125
= 26079 1
+ 248 25223
* 51 2128
+ 15003 26129
= 26130 1
+ 5 25223
+ 17 26129
= 26133 25
spec 56 9938 3260
refl 26132
law 26136
subst 26134 25223 9938 26135 26137
+ 1 26129
= 26130 26139
refl 26128
law 26141
subst 26140 248 5 19753 26142
subst 26131 26132 19736 26138 26143
spec 24591 9938 24597
subst 26127 26128 19736 26144 26145
refl 26078
law 26147
subst 26126 26076 19736 26146 26148
subst 26082 26083 26038 26124 26149
spec 26015 19736 26016
subst 26036 26078 26038 26150 26151
subst 26036 26038 25886 26075 26152
* 17358 12116
* 17360 19523
= 26155 24671
refl 26154
law 26157
subst 26156 12116 19736 19791 26158
* 1 19523
= 25874 26160
refl 25868
law 26162
subst 26161 183 17358 17395 26163
subst 25876 26154 26033 26159 26164
subst 25876 26033 25886 26153 26165
subst 25876 25886 25877 26032 26166
subst 25876 25877 2788 25883 26167
subst 25875 25868 2788 26168 26163
* 5613 1
= 26170 25749
= 1 25871
= 25871 1
* 599 386
* 26174 2788
* 606 648
* 26176 5613
* 1 5613
= 26177 26178
spec 12896 386 12897
refl 26175
law 26181
subst 26179 26174 2788 26180 26182
= 1 26177
* 26176 1
* 606 658
= 26185 26186
spec 12923 386 12924
spec 26187 2788 26188
subst 26184 26175 25869 26189 26182
subst 26173 26175 25691 26183 26190
refl 25869
law 26192
subst 26172 25869 25691 26191 26193
refl 25692
law 26195
subst 26171 25691 25869 26194 26196
subst 25873 2788 25868 26169 26197
* 19523 1
* 20665 26199
* 25874 2272
= 26200 26201
* 20695 59
* 655 7938
= 26203 26204
all 26205
* 18032 59
* 972 70
= 26207 26208
all 26209
all 26210
spec 442 183 3260
spec 26211 599 26212
spec 26206 12116 26213
spec 26202 25732 26214
subst 25867 25870 25692 26198 26215
refl 25753
law 26217
subst 25866 25753 25692 26216 26218
refl 25747
law 26220
subst 25865 25692 25753 26219 26221
subst 25752 25755 25738 25863 26222
+ 25744 1
= 25745 26224
refl 25743
law 26226
subst 26225 25690 25693 3260 26227
subst 25746 25747 25738 26223 26228
+ 25725 1
* 5614 26230
+ 25744 25841
= 26231 26232
* 25714 8
+ 25715 25847
= 26234 26235
all 26236
spec 74 2789 3260
spec 26237 25733 26238
spec 26233 1 26239
subst 25741 25743 25738 26229 26240
mp 25739 25740 26241
intro 26242
mp 25731 25735 26243
intro 26244
mp 25723 3260 26245
intro 26246
gen 26247
mp 25696 25712 26248
intro 26249
dne 26250
mp 25689 3260 26251
intro 26252
gen 26253
mp 25614 25680 26254
intro 26255
dne 26256
mp 25611 3260 26257
intro 26258
gen 26259
mp 465 3260 26260
intro 26261
dne 26262
intro 26263
intro 26264
intro 26265
intro 26266
gen 26267
gen 26268
gen 26269
gen 26270
mp 488 25601 26271
intro 26272
* 2005 69
= 26274 1
* 127 83
* 127 69
* 142 26277
= 26278 1
* 127 9966
* 161 163
= 1 26281
spec 16557 70 16558
refl 438
law 26284
subst 26282 438 26280 26283 26285
= 26278 1011
= 26277 1
* 17 163
= 1 26289
= 26289 1
= 26289 70
refl 9966
law 26293
subst 26292 70 1494 10601 26294
subst 26291 25544 25412 25565 26295
subst 26290 9966 25412 26296 26294
* 17 64
= 25912 1
= 25921 59
refl 2369
law 26301
subst 26300 69 9964 10482 26302
* 1494 5
spec 10974 5 10975
* 70 5
= 25929 1494
refl 26306
law 26308
subst 26307 70 1494 10601 26309
= 1 25929
spec 9984 5 10986
subst 26311 26306 26298 26312 26309
subst 26299 26306 26304 26310 26313
subst 26299 26304 2369 26305 26314
subst 26299 2369 25412 26303 26315
= 26277 341
refl 83
law 26318
subst 26317 59 64 9977 26319
subst 26288 26298 25412 26316 26320
subst 26288 25412 9966 26297 26321
refl 26276
law 26323
subst 26287 83 9966 26322 26324
subst 26279 26280 438 26286 26325
spec 24508 59 24509
subst 26275 26276 438 26326 26327
gen 26328
gen 26329
gen 26330
gen 26331
mp 443 26273 26332
intro 26333
* 17 25069
s 26335
= 12105 26336
imp 26337 89
all 26338
imp 26339 89
s 59
* 6 26341
= 26342 429
spec 26338 26341 3260
s 64
* 208 26345
* 1 1
* 1 26347
s 26348
= 26346 26349
* 6 5
s 26351
* 20384 26352
= 26353 1
+ 26347 26348
+ 26347 26355
+ 26347 26356
+ 1 26357
+ 1 26358
+ 1 26359
+ 51 26360
+ 51 26361
* 208 208
* 208 26363
s 26364
* 6 6
* 6 26366
s 26367
= 1 26368
= 26368 1
+ 26361 51
+ 427 428
+ 427 26372
+ 427 26373
+ 5 26374
+ 5 26375
+ 5 26376
+ 51 26377
+ 26378 51
= 26379 1
+ 26360 51
+ 51 26381
+ 26377 51
+ 51 26383
= 26384 319
= 26383 1
+ 51 26359
+ 1 26387
spec 24627 26359 24629
+ 26359 51
+ 1 26390
+ 26376 51
+ 5 26392
= 26393 8
= 26392 1
+ 51 26358
+ 1 26396
spec 24627 26358 24629
+ 26358 51
+ 1 26399
+ 26375 51
+ 5 26401
= 26402 8
= 26401 1
+ 51 26357
+ 1 26405
spec 24627 26357 24629
+ 26357 51
+ 1 26408
+ 26374 51
+ 5 26410
= 26411 8
= 26410 1
+ 51 26356
+ 26347 26414
+ 427 319
+ 427 1
+ 51 26417
= 26416 26418
+ 25069 8
+ 25069 1
+ 5 26421
= 26420 26422
all 26423
spec 34 26347 3260
spec 26424 51 26425
spec 26419 26356 26426
+ 26356 51
+ 26347 26428
+ 26373 51
+ 427 26430
= 26431 26417
= 26430 1
+ 51 26355
+ 26347 26434
spec 26419 26355 26426
+ 26355 51
+ 26347 26437
+ 26372 51
+ 427 26439
= 26440 26417
= 26439 1
+ 51 26348
+ 26347 26443
spec 26419 26348 26426
+ 26348 51
+ 26347 26446
+ 428 51
+ 427 26448
= 26449 26417
+ 428 1
+ 1 428
= 26451 26452
spec 15 26348 3260
spec 26453 51 26454
refl 26447
law 26456
subst 26450 26446 26443 26455 26457
+ 26372 1
+ 427 26451
= 26459 26460
+ 25069 5
+ 26462 1
= 26463 26420
all 26464
spec 23 26347 3260
spec 26465 26348 26466
spec 26461 51 26467
subst 26442 26447 26444 26458 26468
subst 26442 26444 26434 26445 26469
refl 26438
law 26471
subst 26441 26437 26434 26470 26472
+ 26373 1
+ 427 26459
= 26474 26475
spec 26465 26355 26466
spec 26476 51 26477
subst 26433 26438 26435 26473 26478
subst 26433 26435 26414 26436 26479
refl 26429
law 26481
subst 26432 26428 26414 26480 26482
+ 26374 1
+ 427 26474
= 26484 26485
spec 26465 26356 26466
spec 26486 51 26487
subst 26413 26429 26415 26483 26488
subst 26413 26415 26405 26427 26489
refl 26409
law 26491
subst 26412 26408 26405 26490 26492
+ 26375 1
+ 5 26484
= 26494 26495
spec 22 26357 23194
spec 26496 51 26497
subst 26404 26409 26406 26493 26498
subst 26404 26406 26396 26407 26499
refl 26400
law 26501
subst 26403 26399 26396 26500 26502
+ 26376 1
+ 5 26494
= 26504 26505
spec 22 26358 23194
spec 26506 51 26507
subst 26395 26400 26397 26503 26508
subst 26395 26397 26387 26398 26509
refl 26391
law 26511
subst 26394 26390 26387 26510 26512
+ 26377 1
+ 5 26504
= 26514 26515
spec 22 26359 23194
spec 26516 51 26517
subst 26386 26391 26388 26513 26518
subst 26386 26388 26361 26389 26519
refl 26382
law 26521
subst 26385 26381 26361 26520 26522
+ 26378 1
+ 51 26514
= 26524 26525
spec 25116 26360 25117
spec 26526 51 26527
subst 26380 26382 26362 26523 26528
s 26361
= 1 26379
+ 26361 0
s 26532
+ 26378 0
s 26534
= 26535 208
add0 26361
law 26537
refl 26533
law 26539
subst 26536 26532 26361 26538 26540
addS 26361 0
law 26542
subst 26380 26533 26530 26541 26543
refl 26371
law 26545
subst 26531 26371 26530 26544 26546
= 26368 208
= 26367 1
+ 1 26347
+ 1 26550
+ 51 26551
* 319 26552
+ 5 427
+ 5 26554
+ 51 26555
* 19761 26556
= 26557 1
+ 1 26356
+ 26552 26559
+ 5 26373
+ 26556 26561
= 26562 1
+ 26551 26559
+ 51 26564
+ 26555 26561
+ 51 26566
= 26567 319
= 26566 1
+ 26550 26559
+ 1 26570
+ 26554 26561
+ 5 26572
= 26573 8
= 26572 1
+ 26347 26559
+ 1 26576
+ 427 26561
+ 5 26578
= 26579 8
+ 427 8
+ 5 26417
= 26581 26582
spec 26424 1 26425
spec 26583 26356 26584
refl 26577
law 26586
subst 26580 26576 26358 26585 26587
+ 26554 1
= 26589 26582
spec 22 26347 23194
spec 26590 26559 26591
subst 26575 26577 26359 26588 26592
refl 26571
law 26594
subst 26574 26570 26359 26593 26595
+ 26555 1
+ 5 26589
= 26597 26598
spec 22 26550 23194
spec 26599 26559 26600
subst 26569 26571 26360 26596 26601
refl 26565
law 26603
subst 26568 26564 26360 26602 26604
+ 26556 1
+ 51 26597
= 26606 26607
spec 25116 26551 25117
spec 26608 26559 26609
subst 26563 26565 26361 26605 26610
* 51 26552
* 1 26552
+ 26612 26613
* 51 26556
* 5 26556
+ 26615 26616
= 26617 1
+ 26552 26613
+ 26556 26616
= 26620 26606
= 26616 1
* 1 26551
+ 52 26623
* 5 26555
+ 23244 26625
= 26626 1
+ 1 26623
+ 5 26625
= 26629 8
= 26625 1
* 1 26550
+ 26347 26632
* 5 26554
+ 427 26634
= 26635 26417
* 5 8
+ 427 59
= 26637 26638
spec 73 1 23296
spec 26639 26347 26640
refl 26633
law 26642
subst 26636 26632 26355 26641 26643
spec 26639 26550 26640
subst 26631 26633 26356 26644 26645
refl 26628
law 26647
subst 26630 26623 26356 26646 26648
+ 1 26625
= 26626 26650
refl 26624
law 26652
subst 26651 52 1 23304 26653
subst 26627 26628 26559 26649 26654
spec 23311 26551 23312
subst 26622 26624 26559 26655 26656
refl 26619
law 26658
subst 26621 26613 26559 26657 26659
+ 1 26616
= 26617 26661
= 26615 1
* 51 26551
+ 25220 26664
* 51 26555
+ 25220 26666
= 26667 1
+ 51 26664
+ 51 26666
= 26670 319
= 26666 1
* 51 26550
+ 55 26673
* 51 26554
+ 248 26675
= 26676 1
+ 1 26673
+ 5 26675
= 26679 8
= 26675 1
* 51 26347
+ 55 26682
* 51 427
+ 248 26684
= 26685 1
+ 1 26682
+ 5 26684
= 26688 8
spec 56 26347 3260
refl 26687
law 26691
subst 26689 26682 26347 26690 26692
+ 1 26684
= 26685 26694
refl 26683
law 26696
subst 26695 55 1 18931 26697
subst 26686 26687 26550 26693 26698
spec 24595 1 24596
spec 24594 26347 26700
subst 26681 26683 26550 26699 26701
refl 26678
law 26703
subst 26680 26673 26550 26702 26704
+ 1 26675
= 26676 26706
refl 26674
law 26708
subst 26707 55 1 18931 26709
subst 26677 26678 26551 26705 26710
spec 24594 26550 26700
subst 26672 26674 26551 26711 26712
refl 26669
law 26714
subst 26671 26664 26551 26713 26715
+ 1 26666
= 26667 26717
refl 26665
law 26719
subst 26718 25220 51 25235 26720
subst 26668 26669 26552 26716 26721
spec 25242 26551 25243
subst 26663 26665 26552 26722 26723
refl 26614
law 26725
subst 26662 26612 26552 26724 26726
subst 26618 26619 26560 26660 26727
spec 19765 1 19766
spec 19764 26552 26729
subst 26558 26614 26560 26728 26730
subst 26558 26560 26361 26611 26731
* 319 26363
* 19761 26366
= 26734 19762
= 26366 1
* 319 319
* 19761 19761
= 26738 1
+ 319 26550
spec 25115 26550 25667
* 1 319
+ 25240 26742
* 51 19761
* 5 19761
+ 26744 26745
= 26746 1
+ 319 26742
+ 19761 26745
= 26749 25114
= 26745 1
+ 52 26347
+ 23244 427
+ 1 427
= 26753 26754
refl 26752
law 26756
subst 26755 52 1 23304 26757
spec 23311 1 23312
subst 26751 26752 26550 26758 26759
refl 26748
law 26761
subst 26750 26742 26550 26760 26762
+ 1 26745
= 26746 26764
= 26744 1
+ 25220 248
= 26767 1
+ 51 55
+ 51 248
= 26770 319
refl 26769
law 26772
subst 26771 55 1 18931 26773
+ 1 248
= 26767 26775
refl 25241
law 26777
subst 26776 25220 51 25235 26778
subst 26768 26769 319 26774 26779
spec 25242 1 25243
subst 26766 25241 319 26780 26781
refl 26743
law 26783
subst 26765 25240 319 26782 26784
subst 26747 26748 26740 26763 26785
spec 19764 319 26729
subst 26739 26743 26740 26786 26787
subst 26739 26740 26552 26741 26788
* 319 208
* 19761 6
= 26791 19762
refl 26790
law 26793
subst 26792 208 319 19037 26794
* 1 6
= 26366 26796
refl 26363
law 26798
subst 26797 208 319 19037 26799
subst 26736 26790 26737 26795 26800
subst 26736 26737 26552 26789 26801
refl 26733
law 26803
subst 26735 26363 26552 26802 26804
* 1 26366
= 26367 26806
refl 26364
law 26808
subst 26807 208 319 19037 26809
subst 26549 26733 26553 26805 26810
subst 26549 26553 26361 26732 26811
refl 26365
law 26813
subst 26548 26364 26361 26812 26814
subst 26370 26530 26371 26547 26815
subst 26370 26371 26362 26529 26816
subst 26369 26365 26362 26817 26814
+ 51 319
+ 51 26550
* 26819 26820
+ 51 19761
+ 51 26554
* 26822 26823
= 26824 1
+ 1 26559
+ 51 26826
+ 26820 26827
+ 5 26561
+ 51 26829
+ 26823 26830
= 26831 1
+ 26550 26827
+ 51 26833
+ 26554 26830
+ 51 26835
= 26836 319
= 26835 1
+ 26347 26827
+ 1 26839
+ 427 26830
+ 5 26841
= 26842 8
= 26841 1
+ 26347 26826
+ 51 26845
+ 427 26829
+ 51 26847
= 26848 319
= 26847 1
spec 26583 26559 26584
subst 26850 26577 26359 26588 26851
refl 26846
law 26853
subst 26849 26845 26359 26852 26854
spec 26419 26826 26426
subst 26844 26846 26387 26855 26856
refl 26840
law 26858
subst 26843 26839 26387 26857 26859
spec 26590 26827 26591
subst 26838 26840 26388 26860 26861
subst 26838 26388 26361 26389 26862
refl 26834
law 26864
subst 26837 26833 26361 26863 26865
+ 26823 1
+ 51 26589
= 26867 26868
spec 25116 26550 25117
spec 26869 26827 26870
subst 26832 26834 26362 26866 26871
* 51 26820
* 319 26820
+ 26873 26874
* 51 26823
* 19761 26823
+ 26876 26877
= 26878 1
+ 26820 26874
+ 26823 26877
= 26881 26867
= 26877 1
+ 1 26355
+ 26820 26884
+ 5 26372
+ 26823 26886
= 26887 1
+ 26550 26884
+ 51 26889
+ 26554 26886
+ 51 26891
= 26892 319
= 26891 1
+ 26347 26884
+ 1 26895
+ 427 26886
+ 5 26897
= 26898 8
spec 26583 26355 26584
refl 26896
law 26901
subst 26899 26895 26559 26900 26902
spec 26590 26884 26591
subst 26894 26896 26826 26903 26904
refl 26890
law 26906
subst 26893 26889 26826 26905 26907
spec 26869 26884 26870
subst 26888 26890 26827 26908 26909
* 1 26820
+ 26873 26911
* 5 26823
+ 26876 26913
= 26914 1
+ 26820 26911
+ 26823 26913
= 26917 26867
= 26913 1
+ 52 26632
+ 23244 26634
= 26921 1
+ 1 26632
+ 5 26634
= 26924 8
refl 26923
law 26926
subst 26925 26632 26355 26641 26927
+ 1 26634
= 26921 26929
refl 26920
law 26931
subst 26930 52 1 23304 26932
subst 26922 26923 26884 26928 26933
spec 23311 26550 23312
subst 26919 26920 26884 26934 26935
refl 26916
law 26937
subst 26918 26911 26884 26936 26938
+ 1 26913
= 26914 26940
= 26876 1
+ 25220 26673
+ 25220 26675
= 26944 1
+ 51 26673
+ 51 26675
= 26947 319
refl 26946
law 26949
subst 26948 26673 26550 26702 26950
= 26944 26706
refl 26943
law 26953
subst 26952 25220 51 25235 26954
subst 26945 26946 26820 26951 26955
spec 25242 26550 25243
subst 26942 26943 26820 26956 26957
refl 26912
law 26959
subst 26941 26873 26820 26958 26960
subst 26915 26916 26885 26939 26961
spec 19764 26820 26729
subst 26883 26912 26885 26962 26963
subst 26883 26885 26827 26910 26964
refl 26880
law 26966
subst 26882 26874 26827 26965 26967
+ 1 26877
= 26878 26969
refl 26875
law 26971
subst 26970 26873 26820 26958 26972
subst 26879 26880 26828 26968 26973
* 26822 1
+ 55 19762
= 26975 26976
spec 19765 319 19766
spec 26977 26820 26978
subst 26825 26875 26828 26974 26979
subst 26825 26828 26362 26872 26980
* 208 1
s 26982
* 26819 26983
* 26822 26352
= 26985 26975
= 26352 1
+ 26550 51
+ 26554 51
= 26989 1
+ 51 26347
+ 1 26991
spec 24627 26347 24629
+ 26347 51
+ 1 26994
+ 427 51
+ 5 26996
= 26997 8
= 26417 26754
spec 15 26347 3260
spec 26999 51 27000
refl 26995
law 27002
subst 26998 26994 26991 27001 27003
spec 26590 51 26591
subst 26990 26995 26992 27004 27005
subst 26990 26992 26820 26993 27006
s 26550
= 1 26989
+ 26550 0
s 27010
+ 26554 0
s 27012
= 27013 208
add0 26550
law 27015
refl 27011
law 27017
subst 27014 27010 26550 27016 27018
addS 26550 0
law 27020
subst 26990 27011 27008 27019 27021
refl 26988
law 27023
subst 27009 26988 27008 27022 27024
= 26352 208
= 26351 1
* 319 1
* 19761 5
= 27029 1
+ 55 26347
+ 248 427
= 27032 26754
refl 27031
law 27034
subst 27033 55 1 18931 27035
spec 19764 1 26729
subst 27030 27031 26550 27036 27037
= 26351 64
refl 26982
law 27040
subst 27039 208 319 19037 27041
subst 27027 27028 26550 27038 27042
refl 26983
law 27044
subst 27026 26982 26550 27043 27045
subst 26987 27008 26988 27025 27046
subst 26987 26988 26820 27007 27047
refl 26984
law 27049
subst 26986 26983 26820 27048 27050
* 1 26352
= 26353 27052
s 208
= 20384 1
+ 319 51
+ 19761 51
= 27057 1
+ 51 19009
+ 51 19012
= 27060 319
refl 27059
law 27062
subst 27061 19009 319 19011 27063
spec 25115 51 25667
subst 27058 27059 26819 27064 27065
s 319
= 1 27057
+ 319 0
s 27069
+ 19761 0
s 27071
= 27072 208
add0 319
law 27074
refl 27070
law 27076
subst 27073 27069 319 27075 27077
addS 319 0
law 27079
subst 27058 27070 27067 27078 27080
refl 27056
law 27082
subst 27068 27056 27067 27081 27083
= 20384 208
refl 27054
law 27086
subst 27085 208 319 19037 27087
subst 27055 27067 27056 27084 27088
subst 27055 27056 26819 27066 27089
* 27054 26983
refl 27091
law 27092
subst 27053 27054 26819 27090 27093
subst 26354 26984 26821 27051 27094
subst 26354 26821 26362 26981 27095
subst 26354 26362 26365 26818 27096
subst 26350 208 5 14257 27097
mp 26343 26344 27098
intro 27099
mp 26340 3260 27100
intro 27101
gen 27102
mp 211 14250 27103
intro 27104
dne 27105
intro 27106
gen 27107
mp 435 26334 27108
intro 27109
spec 213 1 3260
mp 207 27111 12374
intro 27112
gen 27113
mp 426 27110 27114
intro 27115
imp 413 89
all 27117
= 21901 17
imp 27119 89
all 27120
imp 27121 89
imp 27122 89
imp 703 27123
imp 27124 89
imp 27125 89
all 27126
imp 27127 89
* 208 5
spec 403 27129 3260
spec 27128 17 27130
imp 711 89
all 27132
imp 27133 89
spec 27132 1 3260
imp 21908 711
* 468 1
+ 27137 5
= 27138 599
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
imp 20000 27143
imp 27144 89
imp 27145 20009
all 27146
= 406 606
imp 27148 89
all 27149
imp 27150 89
imp 27151 89
imp 272 27152
imp 27153 89
= 606 274
imp 27155 89
all 27156
imp 27157 89
imp 27158 89
imp 272 27159
imp 27160 89
imp 27154 27161
all 27162
all 27163
spec 417 127 3260
spec 27164 17 27165
spec 27147 5 27166
spec 27136 1 27167
mp 413 27168 3260
mp 281 27135 27169
intro 27170
mp 27134 3260 27171
intro 27172
gen 27173
mp 27118 27131 27174
intro 27175
dne 27176
gen 27177
gen 27178
gen 27179
mp 424 27116 27180
intro 27181
mp 412 3260 22043
intro 27183
dne 27184
mp 272 3260 27185
mp 410 3260 3260
intro 27187
intro 27188
mp 412 3260 27189
intro 27190
dne 27191
spec 551 1 3260
= 1 22056
subst 27194 406 142 3260 22064
subst 12081 406 274 22065 27195
mp 275 27193 27196
intro 27197
mp 553 3260 27198
intro 27199
gen 27200
mp 409 27192 27201
intro 27202
dne 27203
mp 278 27186 27204
intro 27205
intro 27206
gen 27207
gen 27208
gen 27209
gen 27210
mp 418 27182 27211
intro 27212
= 392 183
imp 27214 89
all 27215
imp 27216 89
imp 27217 89
imp 390 27218
imp 27219 89
imp 27220 89
all 27221
imp 27222 89
imp 402 27223
all 27224
= 14262 0
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
imp 14261 27230
imp 27231 89
imp 27232 89
all 27233
imp 27234 89
ind 402
+ 58 0
= 27237 0
imp 27238 89
all 27239
imp 27240 89
imp 27241 89
imp 323 27242
imp 27243 89
spec 27233 0 3260
mp 323 3260 25616
* 208 0
+ 27247 0
= 27248 0
spec 27239 0 3260
* 6 0
+ 27251 0
= 27252 1
mul0 208
law 27254
add0 27247
law 27256
subst 27253 27247 0 27255 27257
mp 27249 27250 27258
intro 27259
mp 27241 27246 27260
intro 27261
mp 27244 27245 27262
intro 27263
mp 27235 27236 27264
+ 658 5
= 27266 386
imp 27267 89
all 27268
imp 27269 89
imp 27270 89
imp 11147 27271
imp 27272 89
imp 27273 89
all 27274
imp 27275 89
mp 396 3260 3260
intro 27277
intro 27278
mp 398 3260 27279
intro 27280
dne 27281
+ 22096 5
= 27283 648
imp 27284 89
all 27285
imp 27286 89
imp 27287 89
imp 14288 27288
imp 27289 89
imp 27290 89
all 27291
imp 27292 89
= 6 386
imp 27294 89
= 20187 648
imp 27296 89
all 27297
imp 27298 89
+ 658 183
= 27300 386
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
imp 27299 27305
imp 27306 89
spec 27291 6 3260
imp 25646 89
= 20192 5
imp 27310 89
all 27311
imp 27312 89
imp 27309 27313
imp 11163 27314
spec 225 6 3260
spec 27315 386 27316
mp 21300 27317 3260
mp 27295 27318 3260
mp 27299 3260 27319
+ 391 6
= 27321 183
spec 27302 1 3260
+ 655 183
= 27324 1
s 392
s 22086
= 27327 208
refl 27326
law 27329
subst 27328 392 17 3260 27330
addS 391 5
law 27332
subst 27325 27326 183 27331 27333
mp 27322 27323 27334
intro 27335
mp 27304 27320 27336
intro 27337
mp 27307 27308 27338
intro 27339
mp 27293 3260 27340
intro 27341
+ 658 0
= 27343 386
imp 27344 89
all 27345
imp 27346 89
imp 27347 89
imp 12020 27348
imp 27349 89
spec 27291 0 3260
spec 323 127 3260
mp 12020 3260 27352
* 386 208
+ 27354 0
= 27355 183
spec 27345 208 3260
+ 22504 0
= 27358 1
+ 391 386
= 22350 1
+ 64 1
+ 64 183
= 27362 27363
= 1 648
= 1 183
refl 6
law 27367
subst 27366 6 386 3260 27368
refl 386
law 27370
subst 27365 386 6 27369 27371
+ 58 6
refl 27373
law 27374
subst 27364 6 386 27372 27375
subst 27361 27321 183 27334 27376
mulS 386 1
law 27378
add0 27354
law 27380
subst 27359 27354 27360 27379 27381
subst 27359 27360 183 27377 27382
mp 27356 27357 27383
intro 27384
mp 27347 27353 27385
intro 27386
mp 27350 27351 27387
intro 27388
mp 27293 3260 27389
intro 27390
mp 27295 27342 27391
intro 27392
dne 27393
mp 27293 3260 27394
intro 27395
gen 27396
mp 395 27282 27397
intro 27398
dne 27399
intro 27400
mp 398 3260 22242
intro 27402
dne 27403
mp 390 27401 27404
mp 27276 3260 27405
intro 27406
gen 27407
mp 401 3260 27408
intro 27409
dne 27410
intro 27411
gen 27412
mp 27225 27265 27413
gen 27414
mp 404 27213 27415
intro 27416
= 8 386
imp 27418 89
all 27419
imp 27420 89
imp 27421 371
imp 332 27422
all 27423
imp 27424 375
imp 27425 89
imp 27426 89
imp 332 27427
imp 27428 89
imp 27429 89
all 27430
imp 27431 89
imp 383 27432
all 27433
imp 1767 371
imp 332 27435
all 27436
imp 27437 215
imp 27438 89
imp 27439 89
imp 332 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
ind 383
= 59 183
imp 27447 89
all 27448
imp 27449 89
imp 1767 27450
imp 332 27451
all 27452
imp 117 89
imp 27453 27454
imp 27455 89
imp 27456 89
imp 323 27457
imp 27458 89
spec 27443 208 3260
= 319 0
imp 27461 89
all 27462
imp 27463 89
spec 196 0 3260
spec 12029 1 12030
spec 12028 0 27466
mp 332 27467 3260
mp 1767 27468 3260
mp 27464 27465 27469
intro 27470
dne 27471
intro 27472
intro 27473
gen 27474
mp 27453 3260 27475
mp 117 27476 21883
intro 27477
mp 27456 27246 27478
intro 27479
mp 27459 27460 27480
intro 27481
mp 27445 27446 27482
= 8 648
imp 27484 89
all 27485
imp 27486 89
imp 27487 371
imp 332 27488
all 27489
imp 722 89
imp 27490 27491
imp 27492 89
imp 27493 89
imp 332 27494
imp 27495 89
imp 27496 89
all 27497
imp 27498 89
* 5 183
= 319 27500
imp 27501 89
all 27502
imp 27503 89
* 17 386
= 59 27505
imp 27506 89
all 27507
imp 27508 89
imp 27421 27509
imp 332 27510
all 27511
= 128 27500
imp 27513 89
all 27514
imp 27515 89
imp 27516 89
imp 27512 27517
imp 27518 89
imp 27519 89
imp 27504 27520
imp 27521 89
spec 27497 26796 3260
spec 339 1 3260
spec 338 6 27524
mp 332 27525 3260
spec 323 5 3260
mp 12394 27526 27527
mp 27504 3260 27528
imp 27366 89
spec 10499 183 10501
imp 451 503
imp 332 27532
spec 27533 1 3260
mp 332 27534 3260
spec 354 17 11148
spec 224 183 22599
mp 27421 27537 3260
mp 27530 27538 3260
mp 390 27536 27539
mp 367 27535 27540
mp 371 27531 27541
mp 27509 3260 27542
intro 27543
= 64 27500
spec 27507 5 3260
= 1494 27505
subst 5399 1 183 3260 5468
* 1 386
= 391 27549
spec 66 183 3260
spec 27550 5 27551
subst 27547 183 1 27548 27552
mp 27545 27546 27553
intro 27554
mp 27509 3260 27555
intro 27556
mp 27530 27544 27557
intro 27558
dne 27559
intro 27560
intro 27561
gen 27562
mp 27512 3260 27563
= 8 27500
imp 27565 89
all 27566
imp 27567 89
spec 14796 1 14797
spec 22743 26796 27569
mp 136 27570 3260
spec 362 1 3260
spec 361 6 27572
mp 12394 27573 27527
mp 27568 27571 27574
mp 27516 27564 27575
intro 27576
mp 27519 27529 27577
intro 27578
mp 27522 27523 27579
intro 27580
intro 27581
mp 136 3260 3260
intro 27583
intro 27584
mp 376 3260 27585
intro 27586
dne 27587
mp 136 27582 27588
intro 27589
mp 374 3260 3260
intro 27591
intro 27592
mp 376 3260 27593
intro 27594
dne 27595
mp 374 27590 27596
intro 27597
mp 377 3260 3260
intro 27599
intro 27600
mp 379 3260 27601
intro 27602
dne 27603
mp 377 27598 27604
intro 27605
mp 379 3260 21266
intro 27607
dne 27608
mp 332 27606 27609
intro 27610
mp 380 27611 3260
mp 27499 3260 27612
intro 27613
gen 27614
mp 382 3260 27615
intro 27616
dne 27617
intro 27618
gen 27619
mp 27434 27483 27620
gen 27621
mp 385 27417 27622
intro 27623
+ 10514 1
= 27625 69
imp 27626 89
all 27627
imp 27628 89
= 25 10514
imp 27630 89
all 27631
imp 27632 89
= 128 24031
imp 27634 89
all 27635
imp 27636 89
+ 24031 1
= 27638 5
imp 27639 89
all 27640
imp 27641 89
imp 27642 136
imp 27637 27643
spec 22744 23244 22745
spec 27644 59 27645
= 5 23244
spec 22602 23244 22603
= 1 10514
refl 23244
law 27650
subst 27649 23244 5 17096 27651
mp 27647 27648 27652
mp 27633 27646 27653
= 27638 163
imp 27655 89
all 27656
imp 27657 89
imp 332 27658
imp 11032 27659
= 162 1911
imp 27661 89
all 27662
imp 27663 89
imp 123 27664
imp 22787 27665
all 27666
= 11609 163
imp 27668 89
all 27669
imp 27670 89
imp 123 27671
imp 12072 27672
all 27673
all 27674
spec 172 5 3260
spec 27675 5 27676
spec 27667 51 27677
spec 27660 1 27678
mp 11028 27679 11054
mp 332 27680 3260
mp 27629 27654 27681
intro 27682
gen 27683
gen 27684
mp 363 27624 27685
intro 27686
+ 17378 1
= 27688 19012
imp 27689 89
all 27690
imp 27691 89
= 13772 18
imp 27693 89
all 27694
imp 27695 89
imp 27696 1445
all 27697
spec 181 5 3260
spec 27698 1 27699
spec 179 51 27700
= 184 19012
imp 27702 89
all 27703
imp 27704 89
= 27688 183
imp 27706 89
all 27707
imp 27708 89
+ 17380 1
= 27710 386
imp 27711 89
all 27712
imp 27713 89
= 27710 5
imp 27715 89
all 27716
imp 27717 89
imp 11163 27718
imp 27714 27719
+ 17417 1
= 27721 17
imp 27722 89
all 27723
imp 27724 89
= 27721 5
imp 27726 89
all 27727
imp 27728 89
imp 123 27729
imp 27725 27730
all 27731
spec 140 19012 3260
spec 27732 6 27733
spec 27720 19009 27734
= 19012 6
imp 25649 27718
spec 125 19012 3260
spec 27737 6 27738
subst 27366 6 19761 25660 27368
subst 25649 19761 6 27740 25647
mp 27736 27739 27741
mp 27709 27735 27742
= 7 19012
imp 27744 89
all 27745
imp 27746 89
imp 201 11163
imp 12089 27748
spec 18220 208 18221
spec 27749 19009 27750
mp 188 27751 3260
= 208 19009
spec 19004 19009 19005
subst 19013 19009 319 19011 19028
subst 19003 319 19009 27755 19037
mp 27753 27754 27756
mp 27747 27752 27757
mp 27705 27743 27758
mp 27692 27701 27759
intro 27760
gen 27761
gen 27762
mp 356 27687 27763
intro 27764
= 1011 436
imp 27766 89
all 27767
imp 27768 89
* 127 64
= 27770 69
spec 27767 64 3260
* 142 9964
= 27773 1
* 341 5
* 1911 17
= 27776 1494
refl 27775
law 27778
subst 27777 341 17 3260 27779
= 1 27776
spec 10024 5 10030
subst 27781 27775 27770 27782 27779
subst 27774 27775 69 27780 27783
mp 27771 27772 27784
intro 27785
mp 27769 3260 27786
intro 27787
gen 27788
mp 344 3260 27789
intro 27790
dne 27791
intro 27792
gen 27793
gen 27794
gen 27795
mp 353 27765 27796
intro 27797
+ 25220 1
= 27799 69
imp 27800 89
all 27801
imp 27802 89
= 319 25220
imp 27804 89
all 27805
imp 27806 89
= 27799 5
imp 27808 89
all 27809
imp 27810 89
imp 27811 332
imp 27807 27812
spec 12029 25220 12030
spec 27813 59 27814
= 51 25220
= 51 1
imp 27817 332
spec 125 51 3260
spec 27818 25220 27819
= 1 25220
refl 25220
law 27822
subst 27821 25220 51 25235 27823
mp 27816 27820 27824
mp 27807 27815 27825
= 27799 163
imp 27827 89
all 27828
imp 27829 89
imp 332 27830
imp 580 27831
= 22798 1911
imp 27833 89
all 27834
imp 27835 89
imp 123 27836
imp 447 27837
all 27838
spec 22813 5 22814
spec 27839 51 27840
spec 27832 1 27841
mp 328 27842 3260
mp 332 27843 3260
mp 27803 27826 27844
intro 27845
intro 27846
gen 27847
gen 27848
mp 340 27798 27849
intro 27850
gen 12400
mp 324 27851 27852
intro 27853
= 51 255
imp 27855 89
all 27856
imp 27857 89
imp 27858 89
imp 253 27859
imp 27860 89
= 51 274
imp 27862 89
all 27863
imp 27864 89
imp 27865 89
imp 272 27866
imp 27867 89
s 10008
+ 27869 1
= 27870 288
imp 27871 89
all 27872
imp 27873 89
+ 293 10008
= 51 27875
imp 27876 89
all 27877
imp 27878 89
imp 27879 89
imp 27874 27880
imp 27881 89
imp 27868 27882
imp 266 27883
all 27884
all 27885
imp 27861 89
imp 27886 27887
imp 27888 89
imp 27889 89
imp 27861 27890
imp 27891 89
imp 27892 89
all 27893
imp 27894 89
spec 315 51 3260
s 25220
= 247 27897
imp 27898 89
all 27899
imp 27900 89
* 1 27897
+ 27902 51
= 51 27903
imp 27904 89
all 27905
imp 27906 89
imp 27907 89
imp 27901 27908
imp 27909 89
* 183 51
s 27911
= 7 27912
imp 27913 89
all 27914
imp 27915 89
* 1 27912
+ 27917 5
= 51 27918
imp 27919 89
all 27920
imp 27921 89
imp 27922 89
imp 27916 27923
imp 27924 89
+ 19609 1
* 286 51
s 27927
= 27926 27928
imp 27929 89
all 27930
imp 27931 89
* 1 27928
+ 27933 9938
= 51 27934
imp 27935 89
all 27936
imp 27937 89
imp 27938 89
imp 27932 27939
imp 27940 89
imp 27925 27941
imp 266 27942
all 27943
all 27944
imp 27910 89
imp 27945 27946
imp 27947 89
imp 27948 89
imp 27910 27949
imp 27950 89
spec 27893 51 3260
+ 246 0
= 27953 27897
spec 27899 0 3260
= 27953 1
+ 51 51
= 1 27897
= 27897 1
= 1 27957
= 27957 1
+ 51 0
s 27962
= 27963 208
add0 51
law 27965
refl 27963
law 27967
subst 27964 27962 51 27966 27968
addS 51 0
law 27970
subst 27961 27963 246 27969 27971
refl 27957
law 27973
subst 27960 27957 246 27972 27974
= 27897 208
refl 27897
law 27977
subst 27976 25220 51 25235 27978
subst 27959 246 27957 27975 27979
subst 27958 27897 27957 27980 27978
+ 27957 0
add0 27957
law 27983
= 27953 19015
refl 27953
law 27986
subst 27985 246 27957 27975 27987
subst 27956 27982 27957 27984 27988
subst 27956 27957 27897 27981 27989
mp 27954 27955 27990
intro 27991
mp 27901 3260 27992
* 0 27897
+ 27994 51
= 51 27995
spec 27905 0 3260
= 1 27995
= 27995 1
+ 0 51
spec 3 51 3260
= 27995 19009
= 27994 1
* 0 27957
spec 49 27957 3260
= 27994 48
refl 27994
law 28007
subst 28006 27897 27957 27980 28008
subst 28003 28004 0 28005 28009
refl 27995
law 28011
subst 28002 27994 0 28010 28012
subst 27999 28000 51 28001 28013
subst 27998 27995 51 28014 28012
mp 27996 27997 28015
intro 28016
mp 27907 27993 28017
intro 28018
mp 27910 3260 28019
mp 27945 3260 21351
mp 27910 28021 28019
intro 28022
mp 27948 28020 28023
intro 28024
mp 27951 27952 28025
intro 28026
mp 27895 27896 28027
intro 28028
gen 28029
mp 318 27854 28030
intro 28031
imp 132 89
= 236 235
= 235 16522
imp 28035 11212
imp 25621 28036
= 16522 236
imp 28038 1680
imp 1445 28039
all 28040
spec 241 5 3260
spec 28041 17 28042
spec 28037 1 28043
imp 27491 451
spec 221 17 3260
spec 28045 5 28046
mp 28033 28047 3260
mp 462 28044 28048
* 127 6
= 1 28050
refl 235
law 28052
subst 28051 235 236 3260 28053
mp 28034 28049 28054
subst 1042 5 17 28055 5372
mp 37 3260 28056
intro 28057
= 16522 235
imp 28059 17911
imp 147 28060
* 142 208
= 28062 236
imp 28063 11828
imp 13791 28064
all 28065
spec 241 17 3260
spec 28066 5 28067
spec 28061 1 28068
mp 132 28069 3260
mp 237 28070 3260
mp 37 3260 28071
intro 28072
mp 28033 28058 28073
intro 28074
dne 28075
intro 28076
gen 28077
gen 28078
gen 28079
mp 245 28032 28080
intro 28081
= 26796 0
= 142 143
= 1 19775
refl 11554
law 28086
subst 28085 11554 127 11556 28087
subst 28084 0 1 12372 28088
subst 13883 128 17 3260 28089
intro 28090
= 27362 0
= 23868 0
imp 28093 206
spec 233 64 3260
spec 28094 1 28095
+ 9964 5
= 28097 1
= 1 27500
mulS 1 5
law 28100
refl 26796
law 28102
subst 28099 26796 27362 28101 28103
subst 28098 26796 0 3260 28104
mp 28092 28096 28105
mp 206 28091 28106
intro 28107
+ 28050 26796
+ 28050 0
= 28109 28110
+ 1 27500
= 28112 19015
= 27500 0
imp 28113 28114
+ 1 27505
= 28116 13
= 27505 5
imp 28117 28118
all 28119
spec 46 26796 3260
spec 28120 0 28121
spec 28115 28050 28122
* 142 183
+ 28124 27500
= 28125 1
* 128 6
* 13640 183
= 28128 1
* 17 6
* 127 183
= 28131 1
+ 28124 0
= 1 28133
add0 28050
law 28135
refl 28110
law 28137
subst 28134 28110 28050 28136 28138
= 1 28124
refl 28050
law 28141
subst 28140 28050 28130 3260 28142
subst 28132 28050 28110 28139 28143
* 1 183
= 28128 28145
refl 28127
law 28147
subst 28146 128 17 3260 28148
subst 28129 28130 28110 28144 28149
+ 9938 127
+ 64 28151
+ 1 28152
= 1 28128
* 13294 19761
* 2765 17358
= 28156 1
+ 1 64
+ 28158 28151
+ 25889 1
+ 5 23868
= 28160 28161
spec 22 64 23194
spec 28162 28151 28163
* 1 19761
* 127 19761
+ 28165 28166
* 5 17358
* 142 17358
+ 28168 28169
= 28170 1
+ 28158 28166
+ 25889 28169
= 28173 28160
= 28169 1
+ 127 9938
spec 12884 9938 12885
+ 24031 163
+ 10546 161
= 28179 1
+ 127 163
+ 142 161
= 28182 143
refl 28181
law 28184
subst 28183 163 9938 16551 28185
= 28179 19751
spec 53 127 3260
refl 28178
law 28189
subst 28187 24031 127 28188 28190
subst 28180 28181 28176 28186 28191
* 142 319
+ 10546 1011
= 28193 28194
spec 25956 51 25957
spec 28195 5 28196
subst 28175 28178 28176 28192 28197
subst 28175 28176 28151 28177 28198
refl 28172
law 28200
subst 28174 28166 28151 28199 28201
+ 1 28169
= 28170 28203
= 28168 1
+ 52 64
+ 23244 9964
+ 1 9964
= 28207 28208
refl 28206
law 28210
subst 28209 52 1 23304 28211
spec 23311 5 23312
subst 28205 28206 28158 28212 28213
refl 28167
law 28215
subst 28204 28165 28158 28214 28216
subst 28171 28172 28159 28202 28217
* 2765 1
+ 59 1011
= 28219 28220
spec 79 127 23322
spec 28221 19761 28222
subst 28157 28167 28159 28218 28223
subst 28157 28159 28153 28164 28224
* 13294 6
* 2765 183
= 28227 28219
refl 28226
law 28229
subst 28228 6 19761 25660 28230
spec 12884 1 12885
subst 28146 128 13294 28232 28148
subst 28129 28226 28155 28231 28233
subst 28129 28155 28153 28225 28234
subst 28154 28127 28153 28235 28148
+ 28151 28158
+ 2128 142
+ 28238 25889
= 28239 1
+ 64 127
+ 1 28241
+ 9938 28242
+ 9964 142
+ 5 28244
+ 2128 28245
= 28246 1
+ 9938 28241
+ 1 28248
+ 2128 28244
+ 5 28250
= 28251 8
+ 2128 23868
+ 9964 19598
= 28253 28254
spec 26062 64 26063
spec 28255 127 28256
refl 28249
law 28258
subst 28252 28248 28152 28257 28259
spec 26062 1 26063
spec 25103 28241 28261
subst 28247 28249 28153 28260 28262
+ 127 28158
+ 9938 28264
+ 142 25889
+ 2128 28266
= 28267 19598
= 28266 1
+ 127 64
+ 1 28270
+ 142 9964
+ 5 28272
= 28273 8
spec 12884 64 12885
refl 28271
law 28276
subst 28274 28270 28241 28275 28277
spec 17412 64 23642
subst 28269 28271 28242 28278 28279
refl 28265
law 28281
subst 28268 28264 28242 28280 28282
+ 28238 1
+ 2128 143
= 28284 28285
+ 884 5
+ 28287 1
= 28288 26058
all 28289
spec 23 9938 3260
spec 28290 127 28291
spec 28286 28158 28292
subst 28240 28265 28243 28283 28293
subst 28240 28243 28153 28263 28294
+ 28151 26796
+ 28238 27500
= 28297 28284
= 27500 1
= 27500 59
subst 28300 6 19761 25660 28103
subst 28299 28165 28158 28214 28301
refl 28296
law 28303
subst 28298 26796 28158 28302 28304
= 28125 28112
= 28124 1
= 28124 1011
subst 28308 6 19761 25660 28142
subst 28307 28166 28151 28199 28309
refl 28109
law 28311
subst 28306 28050 28151 28310 28312
subst 28126 28296 28237 28305 28313
subst 28126 28237 28153 28295 28314
subst 28126 28153 28127 28236 28315
subst 28126 28127 28110 28150 28316
mp 28111 28123 28317
mp 28083 28108 28318
mp 17911 3260 28319
intro 28320
gen 28321
mp 131 3260 28322
intro 28323
dne 28324
intro 28325
intro 28326
gen 28327
gen 28328
gen 28329
mp 242 28082 28330
intro 28331
+ 5 208
= 28333 0
= 208 0
imp 28334 28335
imp 232 28336
all 28337
= 19015 0
imp 28339 1543
ind 232
mp 28340 28341 12368
= 9 0
nz 8
law 28344
s 18
= 28346 1
+ 17 6
= 1 28348
addS 5 1
law 28350
refl 28333
law 28352
subst 28349 28333 9 28351 28353
subst 28347 28333 0 3260 28354
mp 28343 28345 28355
intro 28356
dne 28357
intro 28358
intro 28359
gen 28360
mp 28338 28342 28361
gen 28362
mp 234 28332 28363
intro 28364
spec 18220 1 18221
spec 11165 5 28366
spec 20371 1 20372
mp 123 28368 3260
mp 202 28369 3260
mp 201 28367 28370
mp 219 28371 3260
mp 21333 21334 28372
intro 28373
dne 28374
intro 28375
intro 28376
gen 28377
gen 28378
mp 230 28365 28379
intro 28380
mp 207 27111 3260
spec 925 1 3260
+ 648 5
= 28384 1
= 1 148
refl 150
law 28387
subst 28386 150 17 3260 28388
subst 1794 17 150 28389 12408
= 28384 143
+ 51 13294
+ 127 208
+ 142 6
= 1 28394
= 28394 1
+ 142 19761
= 28397 1
+ 51 13640
= 28399 319
refl 17408
law 28401
subst 28400 128 13294 28232 28402
+ 142 319
+ 51 143
= 28404 28405
spec 23634 51 23635
spec 28406 1 28407
subst 28398 17408 28392 28403 28408
= 28394 143
refl 28393
law 28411
subst 28410 208 319 19037 28412
subst 28396 17407 28392 28409 28413
subst 28395 28393 28392 28414 28412
+ 17360 1
+ 17405 5
= 28417 1
+ 17405 1
= 28419 28405
spec 25116 127 25117
spec 28420 1 28421
subst 28418 17408 28392 28403 28422
= 28384 13
refl 752
law 28425
subst 28424 386 17360 19787 28426
subst 28385 28416 28392 28423 28427
subst 28385 28392 28393 28415 28428
subst 28391 208 5 14257 28429
subst 28385 150 17 28390 28430
mp 11156 28383 28431
intro 28432
mp 927 3260 28433
intro 28434
gen 28435
mp 211 28382 28436
intro 28437
dne 28438
mp 11159 3260 28439
intro 28440
= 127 128
subst 28442 0 1 12372 17134
subst 7851 25 5 3260 28443
mp 37 3260 28444
intro 28445
dne 28446
mp 11159 3260 28447
intro 28448
mp 207 28441 28449
intro 28450
dne 28451
mp 11159 3260 28452
intro 28453
gen 28454
mp 122 3260 28455
intro 28456
dne 28457
intro 28458
intro 28459
gen 28460
gen 28461
mp 226 28381 28462
intro 28463
imp 201 89
= 8 183
imp 28466 89
all 28467
imp 28468 89
imp 28465 28469
all 28470
imp 221 28471
all 28472
imp 112 89
imp 28474 1767
all 28475
ind 221
mp 112 3260 12306
intro 28478
dne 28479
intro 28480
gen 28481
mp 28476 28477 28482
spec 190 1 3260
spec 189 17 28484
spec 28045 1 3260
imp 722 12052
spec 190 17 3260
spec 28487 1 28488
mp 136 28489 3260
subst 12024 208 5 14257 28490
mp 11159 3260 28491
intro 28492
mp 375 28486 28493
mp 367 28485 28494
subst 27487 208 5 14257 28495
mp 11063 3260 28496
intro 28497
gen 28498
mp 211 28382 28499
intro 28500
dne 28501
mp 28469 3260 28502
intro 28503
spec 112 6 3260
subst 27421 0 1 12372 28505
mp 28469 3260 28506
intro 28507
mp 207 28504 28508
intro 28509
dne 28510
intro 28511
gen 28512
intro 28513
gen 28514
mp 28473 28483 28515
mp 222 28464 28516
intro 28517
imp 28335 89
= 6 208
imp 28520 89
all 28521
imp 28522 89
imp 28519 28523
imp 213 28524
all 28525
= 0 208
imp 28527 89
all 28528
imp 28529 89
imp 1552 28530
ind 213
dne 15547
intro 28533
mp 28531 28532 28534
= 208 208
spec 28521 1 3260
refl 208
law 28538
mp 28536 28537 28539
intro 28540
intro 28541
intro 28542
gen 28543
mp 28526 28535 28544
mp 214 28518 28545
intro 28546
mp 201 28367 3260
spec 124 5 14621
subst 1042 5 1 3260 5372
mp 5399 28549 28550
mp 219 28548 28551
mp 21333 21334 28552
intro 28553
intro 28554
gen 28555
gen 28556
mp 205 28547 28557
intro 28558
nz 1
law 28560
= 28333 12800
+ 1 6
= 28563 19015
= 6 0
imp 28564 28565
+ 1 183
= 28567 13
= 183 5
imp 28568 28569
all 28570
spec 46 208 3260
spec 28571 0 28572
spec 28566 5 28573
= 28348 1
= 1 17128
refl 12800
law 28577
subst 28576 12800 5 12802 28578
subst 25631 5 12800 28579 3260
+ 17 19761
= 28581 1
+ 17 319
= 28583 25640
spec 23478 51 23479
spec 28584 1 28585
subst 28582 24626 25628 25638 28586
= 28348 25
subst 28588 208 319 19037 28353
subst 28575 24625 25628 28587 28589
subst 28575 25628 7 25665 28590
subst 28575 7 12800 28580 28591
mp 28562 28574 28592
mp 28335 28561 28593
mp 89 3260 28594
intro 28595
gen 28596
mp 194 3260 28597
intro 28598
dne 28599
intro 28600
gen 28601
mp 197 28559 28602
intro 28603
spec 12087 1 3260
+ 386 5
= 28606 208
refl 25
law 28608
subst 6953 25 5 3260 28609
subst 1042 5 25 28610 5372
= 28606 1
+ 51 42
s 25
s 150
= 1 28615
= 28615 1
+ 42 51
+ 7213 51
= 28619 1
+ 1 17358
spec 24627 17 24629
+ 1 17378
+ 5 17380
= 28624 8
refl 28623
law 28626
subst 28625 17378 17358 17379 28627
+ 7213 1
= 28629 23476
spec 22 17 23194
spec 28630 51 28631
subst 28620 28623 28621 28628 28632
subst 28620 28621 28613 28622 28633
s 42
= 1 28619
+ 42 0
s 28637
+ 7213 0
s 28639
= 28640 208
add0 42
law 28642
refl 28638
law 28644
subst 28641 28637 42 28643 28645
addS 42 0
law 28647
subst 28620 28638 28635 28646 28648
refl 28618
law 28650
subst 28636 28618 28635 28649 28651
= 28615 208
refl 28614
law 28654
subst 28653 25 42 13297 28655
subst 28617 28635 28618 28652 28656
subst 28617 28618 28613 28634 28657
subst 28616 28614 28613 28658 28655
+ 17360 5
= 28660 1
+ 51 150
= 28662 319
refl 25640
law 28664
subst 28663 25 42 13297 28665
= 28416 17408
spec 25116 17 25117
spec 28667 1 28668
subst 28661 25640 28613 28666 28669
= 28606 13
refl 184
law 28672
subst 28671 183 17358 17395 28673
subst 28612 25639 28613 28670 28674
subst 28612 28613 28614 28659 28675
subst 28607 25 5 28611 28676
mp 185 28605 28677
intro 28678
mp 12089 3260 28679
intro 28680
gen 28681
mp 122 3260 28682
intro 28683
dne 28684
intro 28685
gen 28686
gen 28687
mp 191 28604 28688
intro 28689
spec 145 1 3260
+ 128 5
= 28692 18
= 13772 128
= 13640 127
imp 28694 28695
= 20813 8
= 20812 5
imp 28697 28698
all 28699
spec 40 128 3260
spec 28700 17 28701
spec 28696 5 28702
+ 13640 17
= 28704 1
+ 1 7213
+ 148 5
= 1 28707
= 28707 1
+ 13559 5
= 28710 1
+ 5 13294
spec 32 127 23494
+ 17 13640
= 28714 25
refl 23476
law 28716
subst 28715 128 13294 28232 28717
+ 13559 1
+ 17 143
= 28719 28720
spec 23152 127 23153
spec 28721 1 28722
subst 28711 23476 28712 28718 28723
subst 28711 28712 28706 28713 28724
= 28707 13
refl 174
law 28727
subst 28726 150 7213 13584 28728
subst 28709 28629 28706 28725 28729
subst 28708 174 28706 28730 28728
+ 13294 5
+ 2765 17
= 28733 1
+ 1 150
+ 5 148
= 28736 8
refl 28735
law 28738
subst 28737 150 7213 13584 28739
+ 2765 1
= 28741 17411
spec 22 127 23194
spec 28742 5 28743
subst 28734 28735 28706 28740 28744
= 28704 42
refl 28692
law 28747
subst 28746 128 13294 28232 28748
subst 28705 28732 28706 28745 28749
subst 28705 28706 174 28731 28750
subst 28705 174 18 3260 28751
mp 28693 28703 28752
mp 129 28691 28753
intro 28754
mp 147 3260 28755
intro 28756
gen 28757
mp 177 3260 28758
intro 28759
dne 28760
intro 28761
gen 28762
gen 28763
gen 28764
mp 182 28690 28765
intro 28766
= 19681 161
imp 28768 89
all 28769
imp 28770 89
= 19693 1271
imp 28772 89
all 28773
imp 28774 89
+ 9938 1011
+ 1271 28776
= 28777 161
spec 28773 28776 3260
+ 2128 64
+ 6196 28780
= 28781 1207
= 1 9104
refl 562
law 28784
subst 28783 562 142 3260 28785
subst 11621 142 562 28786 12211
* 9104 5
+ 2128 28788
+ 6196 28789
* 9104 1
= 28790 28791
= 1 13640
refl 128
law 28794
subst 28793 128 17 3260 28795
subst 1794 17 128 28796 12408
= 28790 1
+ 9938 884
+ 12268 28799
+ 64 28800
* 562 128
* 9104 13640
= 1 28803
= 28803 1
+ 5 282
* 28806 13294
+ 17 599
* 28808 2765
= 28809 1
+ 64 9938
+ 12268 884
+ 28811 28812
+ 9964 2128
+ 1137 10675
+ 28814 28815
= 28816 1
+ 9938 28812
+ 64 28818
+ 2128 28815
+ 9964 28820
= 28821 23868
+ 2128 23122
+ 1137 19598
= 28823 28824
spec 26062 12268 26063
spec 28825 884 28826
refl 28819
law 28828
subst 28822 28818 28800 28827 28829
+ 28814 1
= 28831 28254
spec 23978 9938 23979
spec 28832 28812 28833
subst 28817 28819 28801 28830 28834
* 5 13294
* 282 13294
+ 28836 28837
* 17 2765
* 599 2765
+ 28839 28840
= 28841 1
+ 28811 28837
+ 28814 28840
= 28844 28831
= 28840 1
+ 1399 1271
+ 10824 6196
= 28848 1
+ 12268 1271
+ 1137 6196
= 28851 23122
spec 23703 127 23704
refl 28850
law 28854
subst 28852 1271 884 28853 28855
+ 1 6196
= 28848 28857
refl 28847
law 28859
subst 28858 1399 12268 23705 28860
subst 28849 28850 28812 28856 28861
* 599 8
+ 10824 1624
= 28863 28864
spec 14064 1 14065
spec 28865 127 28866
subst 28846 28847 28812 28862 28867
refl 28843
law 28869
subst 28845 28837 28812 28868 28870
+ 1 28840
= 28841 28872
= 28839 1
+ 59 9938
+ 69 2128
= 28876 19599
refl 28875
law 28878
subst 28877 59 64 9977 28879
spec 23260 1 23261
spec 72 127 28881
subst 28874 28875 28811 28880 28882
refl 28838
law 28884
subst 28873 28836 28811 28883 28885
subst 28842 28843 28813 28871 28886
* 28808 1
+ 70 1624
= 28888 28889
* 150 1
+ 341 59
= 28891 28892
all 28893
spec 80 5 3260
spec 28894 282 28895
spec 28890 13294 28896
subst 28810 28838 28813 28887 28897
subst 28810 28813 28801 28835 28898
* 28806 128
* 28808 13640
= 28901 28888
refl 28900
law 28903
subst 28902 128 13294 28232 28904
* 1 13640
= 28803 28906
spec 13366 5 13367
refl 28802
law 28909
subst 28907 562 28806 28908 28910
subst 28805 28900 28807 28905 28911
subst 28805 28807 28801 28899 28912
subst 28804 28802 28801 28913 28910
+ 12268 9938
+ 64 28915
+ 884 28916
+ 1137 2128
+ 9964 28918
+ 10675 28919
= 28920 1
+ 884 28915
+ 64 28922
+ 10675 28918
+ 9964 28924
= 28925 23868
= 28924 1
+ 884 9938
+ 12268 28928
+ 10675 2128
+ 1137 28930
= 28931 23122
+ 10675 1
+ 1 10675
= 28933 28934
spec 15 884 3260
spec 28935 9938 28936
refl 28929
law 28938
subst 28932 28928 28799 28937 28939
+ 10675 23122
+ 1137 28933
= 28941 28942
+ 10773 8
+ 10773 1
+ 5 28945
= 28944 28946
all 28947
spec 34 884 3260
spec 28948 12268 28949
spec 28943 9938 28950
subst 28927 28929 28800 28940 28951
refl 28923
law 28953
subst 28926 28922 28800 28952 28954
+ 10675 23868
+ 9964 28933
= 28956 28957
spec 28948 64 28949
spec 28958 28915 28959
subst 28921 28923 28801 28955 28960
* 562 1
+ 9938 28962
+ 884 28963
+ 10675 28789
= 28965 28933
= 28789 1
+ 64 12268
+ 9938 28968
+ 9964 1137
+ 2128 28970
= 28971 1
+ 9938 12268
+ 64 28973
+ 2128 1137
+ 9964 28975
= 28976 23868
spec 19600 12268 19601
refl 28974
law 28979
subst 28977 28973 28915 28978 28980
spec 28255 12268 28256
subst 28972 28974 28916 28981 28982
= 28789 19598
= 28788 1
* 28806 1
* 28808 5
= 28987 1
+ 59 1399
+ 69 10824
= 28990 1
+ 64 1399
+ 9964 10824
= 28993 23868
refl 28992
law 28995
subst 28994 1399 12268 23705 28996
= 28990 14033
refl 28989
law 28999
subst 28998 59 64 9977 29000
subst 28991 28992 28968 28997 29001
spec 28890 1 28896
subst 28988 28989 28968 29002 29003
= 28788 64
refl 28962
law 29006
subst 29005 562 28806 28908 29007
subst 28985 28986 28968 29004 29008
refl 28963
law 29010
subst 28984 28962 28968 29009 29011
subst 28967 28969 28916 28983 29012
refl 28964
law 29014
subst 28966 28963 28916 29013 29015
+ 1 28789
= 28790 29017
+ 1271 28963
refl 29019
law 29020
subst 29018 1271 884 28853 29021
subst 28798 28964 28917 29016 29022
subst 28798 28917 28801 28961 29023
subst 28798 28801 28802 28914 29024
subst 28792 128 17 28797 29025
subst 28782 562 142 28787 29026
mp 28778 28779 29027
intro 29028
mp 28775 3260 29029
intro 29030
gen 29031
mp 131 3260 29032
intro 29033
dne 29034
mp 28771 3260 29035
intro 29036
gen 29037
mp 146 3260 29038
intro 29039
dne 29040
intro 29041
intro 29042
gen 29043
gen 29044
gen 29045
gen 29046
mp 173 28767 29047
intro 29048
+ 17351 1
= 29050 148
imp 29051 89
all 29052
imp 29053 89
+ 1274 1
= 29055 17351
imp 29056 89
all 29057
imp 29058 89
+ 17351 8
= 29060 148
spec 29057 8 3260
+ 1274 18
= 29063 13294
+ 9104 1
= 29063 29065
= 29063 1
+ 5 17402
+ 1 29068
+ 562 128
+ 9104 13640
= 1 29071
= 29071 1
+ 28806 13294
+ 28808 2765
= 29075 1
+ 1 17402
+ 5 29077
spec 32 17402 23494
+ 282 13294
+ 5 29080
+ 599 2765
+ 17 29082
= 29083 25
= 29082 1
+ 1 17351
+ 5 1274
= 29087 8
spec 13366 127 13367
refl 29086
law 29090
subst 29088 17351 17402 29089 29091
+ 606 8
+ 5 2227
= 29093 29094
all 29095
spec 34 282 3260
spec 29096 1 29097
spec 13251 127 29098
subst 29085 29086 29077 29092 29099
refl 29081
law 29101
subst 29084 29080 29077 29100 29102
+ 28808 1
+ 17 1573
= 29104 29105
spec 23152 282 23153
spec 29106 13294 29107
subst 29076 29081 29078 29103 29108
subst 29076 29078 29069 29079 29109
+ 28806 128
+ 28808 13640
= 29112 29104
refl 29111
law 29114
subst 29113 128 13294 28232 29115
+ 1 13640
= 29071 29117
refl 29070
law 29119
subst 29118 562 28806 28908 29120
subst 29073 29111 29074 29116 29121
subst 29073 29074 29069 29110 29122
subst 29072 29070 29069 29123 29120
+ 17402 13
+ 142 599
+ 29126 7082
= 29127 1
+ 1 28806
+ 127 29129
+ 5 28808
+ 142 29131
= 29132 1
+ 127 28806
+ 1 29134
+ 142 28808
+ 5 29136
= 29137 8
+ 142 25
= 29139 28720
spec 23634 5 23635
spec 29140 282 29141
refl 29135
law 29143
subst 29138 29134 29068 29142 29144
spec 17412 28806 23642
subst 29133 29135 29069 29145 29146
+ 282 13
+ 127 29148
+ 599 7082
+ 142 29150
= 29151 143
= 29150 1
+ 1 562
+ 5 9104
= 29155 8
refl 29154
law 29157
subst 29156 562 28806 28908 29158
spec 13251 5 29098
subst 29153 29154 29129 29159 29160
refl 29149
law 29162
subst 29152 29148 29129 29161 29163
+ 29126 1
+ 142 1573
= 29165 29166
= 13783 23631
all 29168
spec 23 127 3260
spec 29169 282 29170
spec 29167 13 29171
subst 29128 29149 29130 29164 29172
subst 29128 29130 29069 29147 29173
+ 17402 8
+ 29126 18
= 29176 29165
refl 29175
law 29178
subst 29177 8 13 13735 29179
+ 1 18
= 29063 29181
refl 29060
law 29183
subst 29182 17351 17402 29089 29184
subst 29067 29175 29125 29180 29185
subst 29067 29125 29069 29174 29186
subst 29067 29069 29070 29124 29187
subst 29066 128 17 28797 29188
subst 29064 562 142 28787 29189
mp 29061 29062 29190
intro 29191
mp 29059 3260 29192
intro 29193
gen 29194
mp 131 3260 29195
intro 29196
dne 29197
mp 29054 3260 29198
intro 29199
gen 29200
mp 146 3260 29201
intro 29202
dne 29203
intro 29204
intro 29205
gen 29206
gen 29207
gen 29208
gen 29209
mp 160 29049 29210
intro 29211
= 17410 17
spec 12070 8 3260
+ 282 18
= 29215 1
= 29215 13
= 1 20812
subst 29218 13640 127 3260 20930
subst 10409 127 13640 29219 19324
+ 1 2765
+ 20812 5
= 1 29222
= 29222 1
+ 21105 5
= 29225 1
+ 5 12197
spec 32 142 23494
+ 17 562
= 29229 25
spec 13007 1 13008
refl 17411
law 29232
subst 29230 143 12197 29231 29233
+ 21105 1
+ 17 1460
= 29235 29236
spec 23152 142 23153
spec 29237 1 29238
subst 29226 17411 29227 29234 29239
subst 29226 29227 29221 29228 29240
= 29222 13
spec 13007 5 13008
refl 13772
law 29244
subst 29242 13640 2765 29243 29245
subst 29224 28741 29221 29241 29246
subst 29223 13772 29221 29247 29245
+ 142 13
+ 282 7082
= 29250 1
+ 5 20812
= 29252 8
refl 29117
law 29254
subst 29253 13640 2765 29243 29255
spec 13252 1 13253
spec 23633 5 29257
subst 29251 29117 29221 29256 29258
= 29215 1460
refl 17410
law 29261
subst 29260 8 13 13735 29262
subst 29216 29249 29221 29259 29263
subst 29216 29221 13772 29248 29264
subst 29217 13640 127 29220 29265
subst 29216 128 17 28797 29266
mp 29213 29214 29267
intro 29268
mp 12072 3260 29269
intro 29270
gen 29271
mp 131 3260 29272
intro 29273
dne 29274
mp 1445 3260 29275
intro 29276
gen 29277
mp 131 3260 29278
intro 29279
dne 29280
intro 29281
intro 29282
gen 29283
gen 29284
gen 29285
mp 141 29212 29286
intro 29287
= 12800 1
spec 121 0 3260
= 17128 1
subst 29291 5 1 3260 12802
mp 29289 29290 29292
intro 29293
intro 29294
gen 29295
gen 29296
mp 126 29288 29297
intro 29298
= 19009 208
spec 115 51 3260
= 1 6
subst 29302 208 319 19037 28539
subst 19014 319 208 29303 19011
mp 29300 29301 29304
intro 29305
gen 29306
mp 118 29299 29307
intro 29308
spec 110 1 3260
mp 3 29310 11756
intro 29311
gen 29312
mp 113 29309 29313
intro 29314
= 19015 1
spec 105 0 3260
mp 29316 29317 19020
intro 29318
gen 29319
mp 108 29315 29320
intro 29321
* 1 0
= 29323 0
spec 100 0 3260
mul0 1
law 29326
mp 29324 29325 29327
intro 29328
gen 29329
mp 103 29322 29330
intro 29331
spec 95 1 3260
mp 56 29333 18931
intro 29334
gen 29335
mp 98 29332 29336
intro 29337
spec 90 51 3260
mp 53 29339 23304
intro 29340
gen 29341
mp 93 29338 29342
intro 29343
* 69 208
* 17 236
= 29345 29346
imp 84 29347
all 29348
* 59 0
* 5 29323
= 29350 29351
ind 84
* 69 0
= 29354 1
= 11543 70
= 1 12354
refl 29323
law 29358
subst 29357 29323 0 29327 29359
refl 12354
law 29361
subst 29356 0 29323 29360 29362
= 1 11543
mul0 5
law 29365
subst 29364 12354 0 29366 29362
subst 5515 12354 29351 29363 29367
mul0 59
law 29369
subst 29355 0 29351 29368 29370
mp 29352 29353 29371
* 436 6
= 29373 1
+ 82 69
* 436 5
+ 29376 436
= 29377 1
+ 83 69
+ 26277 436
= 29380 1
+ 59 5
* 17 29382
+ 69 17
* 127 29384
= 29385 341
= 1 28130
mulS 5 1
law 29388
refl 236
law 29390
subst 29387 236 29382 29389 29391
refl 29383
law 29393
subst 29386 29382 236 29392 29394
= 1 29385
* 127 1780
+ 26277 341
= 29397 29398
spec 24043 59 24044
spec 29399 5 29400
subst 29396 29383 29379 29401 29394
subst 29381 29383 29346 29395 29402
= 29377 25440
refl 29375
law 29405
subst 29404 82 83 3260 29406
subst 29378 29379 29346 29403 29407
mulS 69 1
law 29409
subst 29374 29375 29346 29408 29410
intro 29411
gen 29412
mp 29349 29372 29413
gen 29414
gen 29415
mp 87 29344 29416
intro 29417
* 2326 5
= 29419 1
* 1 18
* 5 2326
= 29422 1
+ 1494 64
+ 9938 9964
= 29425 1
+ 70 64
+ 163 9964
= 29428 11503
spec 66 1 3260
spec 65 5 29430
refl 29427
law 29432
subst 29429 64 59 29431 29433
= 29425 28208
spec 65 17 29430
refl 29424
law 29437
subst 29435 1494 70 29436 29438
subst 29426 29427 77 29434 29439
* 5 128
+ 9938 59
= 29441 29442
spec 73 17 23296
spec 29443 5 29444
subst 29423 29424 77 29440 29445
* 2326 1
* 1 2326
= 29447 29448
spec 66 18 3260
spec 29449 1 29450
subst 29420 29421 77 29446 29451
gen 29452
gen 29453
gen 29454
mp 81 29418 29455
intro 29456
* 17 28333
+ 69 235
= 29458 29459
imp 72 29460
all 29461
* 5 19015
+ 59 12354
= 29463 29464
ind 72
* 17 12800
= 29467 1
= 69 1
+ 59 0
+ 69 0
= 29471 1780
refl 29470
law 29473
subst 29472 0 12354 29367 29474
= 1 29471
add0 59
law 29477
subst 29476 29470 59 29478 29474
subst 29469 29470 29464 29475 29479
= 29467 70
refl 29463
law 29482
subst 29481 19015 1 19020 29483
subst 29468 59 29464 29480 29484
mp 29465 29466 29485
* 127 28348
= 29487 1
* 17 9
* 127 28346
= 29490 1
+ 68 17
* 127 18
+ 29493 127
= 29494 1
+ 71 17
+ 436 163
+ 29497 127
= 29498 1
+ 70 17
+ 69 29500
+ 163 127
+ 436 29502
= 29503 1974
mulS 17 1
law 29505
subst 28051 235 29500 29506 28053
refl 29501
law 29508
subst 29504 29500 235 29507 29509
+ 29497 1
+ 436 11503
= 29511 29512
+ 11809 1
+ 2005 8
= 29514 29515
all 29516
spec 23 69 3260
spec 29517 70 29518
spec 29513 17 29519
subst 29499 29501 29459 29510 29520
= 29494 13294
refl 29492
law 29523
subst 29522 68 71 3260 29524
subst 29495 29496 29459 29521 29525
mulS 17 8
law 29527
subst 29491 29492 29459 29526 29528
= 29487 341
refl 29458
law 29531
subst 29530 28333 9 28351 29532
subst 29488 29489 29459 29529 29533
intro 29534
gen 29535
mp 29462 29486 29536
gen 29537
gen 29538
mp 75 29457 29539
intro 29540
= 236 27129
imp 65 29542
all 29543
= 29323 48
ind 65
= 12354 1
subst 14761 48 0 14760 14763
subst 29547 0 48 29548 29327
mp 29545 29546 29549
= 28130 1
= 29384 1
+ 64 5
* 6 17
= 1 29554
spec 62 1 3260
spec 61 5 29556
refl 27129
law 29558
subst 29555 27129 29553 29557 29559
= 29384 42
refl 29382
law 29562
subst 29561 59 64 3260 29563
subst 29552 29553 27129 29560 29564
subst 29551 29382 27129 29565 29389
intro 29566
gen 29567
mp 29544 29550 29568
gen 29569
mp 67 29541 29570
intro 29571
* 6 208
+ 236 208
= 29573 29574
imp 61 29575
all 29576
+ 29323 0
= 27247 29578
ind 61
= 27251 1
+ 12354 0
= 1 29582
add0 29323
law 29584
refl 29578
law 29586
subst 29583 29578 29323 29585 29587
subst 5515 29323 29578 29588 29360
subst 29581 0 29578 29589 27255
mp 29579 29580 29590
* 183 6
= 29592 1
+ 12102 183
= 29594 1
+ 60 6
+ 69 5
+ 29597 183
= 29598 1
+ 60 5
s 29600
+ 29597 17
s 29602
= 29603 1
+ 29382 1
s 29605
+ 29384 5
s 29607
= 29608 1
+ 29382 208
+ 29384 6
= 29611 28563
refl 29610
law 29613
subst 29612 29382 236 29392 29614
= 1 29611
addS 29382 1
law 29617
subst 29616 29610 29606 29618 29614
subst 29609 29610 29574 29615 29619
= 29603 208
+ 29597 1
+ 1780 5
= 29622 29623
+ 532 1
+ 1974 5
= 29625 29626
all 29627
spec 29 59 3260
spec 29628 1 29629
spec 29624 5 29630
refl 29601
law 29632
subst 29621 29600 29605 29631 29633
subst 29604 29606 29574 29620 29634
addS 60 5
law 29636
subst 29599 29601 29574 29635 29637
= 29594 28567
subst 29639 58 60 3260 27375
subst 29595 29596 29574 29638 29640
mulS 6 1
law 29642
subst 29593 27373 29574 29641 29643
intro 29644
gen 29645
mp 29577 29591 29646
gen 29647
mp 63 29572 29648
intro 29649
* 51 208
= 29651 208
imp 56 29652
all 29653
* 51 0
= 29655 0
ind 56
mul0 51
law 29658
mp 29656 29657 29659
* 51 6
= 29661 1
+ 55 51
+ 248 51
= 29664 1
+ 55 0
s 29666
+ 248 0
s 29668
= 29669 1
subst 19030 55 1 3260 19032
= 29669 208
add0 55
law 29673
refl 29667
law 29675
subst 29672 29666 55 29674 29676
subst 29670 18999 208 29671 29677
addS 55 0
law 29679
subst 29665 29667 208 29678 29680
mulS 51 1
law 29682
subst 29662 29663 208 29681 29683
intro 29684
gen 29685
mp 29654 29660 29686
mp 57 29650 29687
intro 29688
= 23244 1
+ 29323 1
+ 12354 5
= 29692 1
= 29692 13
refl 29691
law 29695
subst 29694 29323 0 29327 29696
subst 29693 2 1 11756 29697
mulS 1 0
law 29699
subst 29690 29691 1 29698 29700
gen 29701
mp 54 29689 29702
intro 29703
* 0 208
= 29705 0
imp 49 29706
all 29707
* 0 0
= 29709 0
ind 49
mul0 0
law 29712
mp 29710 29711 29713
* 0 6
= 29715 1
+ 48 0
+ 11759 0
= 29718 1
add0 48
law 29720
subst 29719 48 0 3260 29721
mulS 0 1
law 29723
subst 29716 29717 0 29722 29724
intro 29725
gen 29726
mp 29708 29714 29727
mp 50 29704 29728
intro 29729
= 128 25
imp 29731 17911
= 143 8
imp 29733 11828
all 29734
spec 40 17 3260
spec 29735 5 29736
spec 29732 1 29737
= 150 1
= 7213 1
spec 14 5 19010
subst 29740 13 8 29741 3260
subst 29739 42 8 29742 13297
mp 36 29738 29743
intro 29744
gen 29745
gen 29746
gen 29747
mp 47 29730 29748
intro 29749
+ 17 208
= 29751 28333
imp 29752 37
imp 38 29753
all 29754
= 12800 19015
imp 29756 119
ind 38
subst 29291 19015 1 19020 3260
subst 2020 12800 1 29759 28579
intro 29760
mp 29757 29758 29761
= 28614 9
inj 25 8
law 29764
+ 127 6
= 29766 1
subst 29767 28333 9 28351 3260
= 1 29766
addS 17 1
law 29770
refl 29751
law 29772
subst 29769 29751 28614 29771 29773
subst 28617 29751 9 29768 29774
mp 29763 29765 29775
mp 36 3260 29776
intro 29777
intro 29778
gen 29779
mp 29755 29762 29780
gen 29781
gen 29782
mp 41 29750 29783
intro 29784
+ 127 18
= 29786 1
+ 2326 5
= 29788 1
+ 7082 1
+ 13836 1
= 29791 23895
spec 23152 17 23153
spec 29792 1 29793
= 29788 13
spec 13295 5 13296
refl 19
law 29797
subst 29795 18 7082 29796 29798
subst 29789 29790 31 29794 29799
= 1 29788
+ 2326 1
= 29802 23894
spec 17430 5 17431
spec 29803 1 29804
subst 29801 19 20 29805 29798
subst 29787 19 31 29800 29806
gen 29807
gen 29808
gen 29809
mp 35 29785 29810
intro 29811
+ 17 13
+ 150 17
= 1 29814
spec 17430 1 17431
spec 23151 5 29816
refl 26
law 29818
subst 29815 26 29813 29817 29819
= 29786 128
refl 20
law 29822
subst 29821 8 13 13735 29823
subst 29787 29813 26 29820 29824
subst 29789 20 26 29825 29805
gen 29826
gen 29827
gen 29828
mp 30 29812 29829
intro 29830
+ 18 208
+ 17 28333
= 29832 29833
imp 21 29834
all 29835
+ 8 0
+ 5 19015
= 29837 29838
ind 21
+ 18 0
= 29841 1
= 18 25
= 1 12800
refl 19015
law 29845
subst 29844 19015 1 19020 29846
subst 29843 1 19015 29847 7876
add0 8
law 29849
subst 29842 8 29838 29848 29850
mp 29839 29840 29851
+ 2326 6
= 29853 1
s 19
s 29788
= 29856 1
s 20
s 29786
= 29859 1
+ 17 9
+ 127 28346
= 29862 128
refl 29861
law 29864
subst 29863 9 28333 28354 29865
= 1 29862
addS 17 8
law 29868
subst 29867 29861 29858 29869 29865
subst 29860 29861 29833 29866 29870
= 29856 208
refl 29855
law 29873
subst 29872 19 20 3260 29874
subst 29857 29858 29833 29871 29875
addS 18 1
law 29877
subst 29854 29855 29833 29876 29878
intro 29879
gen 29880
mp 29836 29852 29881
gen 29882
gen 29883
mp 24 29831 29884
intro 29885
= 28333 25623
imp 14 29887
all 29888
= 19015 2
ind 14
= 1 13773
refl 2
law 29893
subst 29892 2 1 11756 29894
subst 29289 1 2 29895 19020
mp 29890 29891 29896
s 13
= 1 25626
spec 11 1 3260
spec 10 5 29900
subst 29899 25623 29898 29901 25671
= 28346 208
refl 9
law 29904
subst 29903 8 13 3260 29905
subst 28347 29898 25623 29902 29906
subst 28575 9 25623 29907 28351
intro 29908
gen 29909
mp 29889 29897 29910
gen 29911
mp 16 29886 29912
intro 29913
+ 6 208
s 28333
= 29915 29916
imp 10 29917
all 29918
+ 208 0
= 29920 19016
ind 10
+ 6 0
= 29923 1
subst 28520 1 19015 29847 28539
add0 208
law 29926
subst 29924 208 19016 29925 29927
mp 29921 29922 29928
+ 183 6
= 29930 1
s 7
s 25629
= 29933 1
s 9
s 28346
= 29936 208
refl 29935
law 29938
subst 29937 9 28333 28354 29939
= 29933 208
refl 29932
law 29942
subst 29941 7 9 3260 29943
subst 29934 29935 29916 29940 29944
addS 6 1
law 29946
subst 29931 29932 29916 29945 29947
intro 29948
gen 29949
mp 29919 29929 29950
gen 29951
mp 12 29914 29952
intro 29953
+ 0 208
= 29955 208
imp 3 29956
all 29957
+ 0 0
= 29959 0
ind 3
mp 29960 29961 7872
+ 0 6
= 29963 1
s 2
s 13773
= 29966 208
refl 29965
law 29968
subst 29967 2 1 3260 29969
addS 0 1
law 29971
subst 29964 29965 208 29970 29972
intro 29973
gen 29974
mp 29958 29962 29975
mp 4 29954 29976"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → ((n11 = 0) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = n0) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((n17 * n18) = n0) → False)) → False) → (((n17 = (Nat.succ 0)) → False) → (n17 = n0)))) → False)) → False) → ((∀ n17 : Nat, ((((((∀ n18 : Nat, (((n0 + n18) = (Nat.succ 0)) → False)) → False) → (n12 = 0)) → (((((n11 = 0) → (n12 = 0)) → (((((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n12) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n0)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n12) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n12) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n18 * n17) = n11) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n0) → False)) → False) → (((n11 = 0) → False) → (((∀ n18 : Nat, (((n0 * n18) = n17) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = n0) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((n17 * n18) = n0) → False)) → False) → (((n17 = (Nat.succ 0)) → False) → (n17 = n0)))) → False)) → False) → False) → (n12 = 0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n16)) → False)) → False) → False)) → False) → (((n14 = (n13 * n11)) → ((n16 = (n15 + n12)) → False)) → False))))))))))))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n1) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n0)))) → False)) → False) → ((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n0 + n11) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → (((((n8 = 0) → (n9 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n9) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n8) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n8 = 0) → False) → (((∀ n11 : Nat, (((n0 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n0)))) → False)) → False) → False) → (n9 = 0)) → False)) → False))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → ((n11 = 0) → False))))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n10) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (((((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = n0)) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, ((n17 * n18) = n0)) → (((n17 = (Nat.succ 0)) → False) → (n17 = n0))))) → (∃ n17 : Nat, (((∃ n18 : Nat, ((n0 + n18) = (Nat.succ 0))) → (n12 = 0)) ∧ (((n11 = 0) → (n12 = 0)) ∧ ((∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n12)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n0)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n0))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n12) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n12) * n20))) + n18)))))))) ∧ ((n18 * n17) = n11))) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n0)) → (((n11 = 0) → False) → ((∃ n18 : Nat, ((n0 * n18) = n17)) → False)))))))) ∧ ((((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = n0)) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, ((n17 * n18) = n0)) → (((n17 = (Nat.succ 0)) → False) → (n17 = n0))))) → False) → (n12 = 0))) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n16)))) → ((n14 = (n13 * n11)) ∧ (n16 = (n15 + n12))))))))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n1) * n5))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n0))))) → (∃ n10 : Nat, (((∃ n11 : Nat, ((n0 + n11) = (Nat.succ 0))) → (n9 = 0)) ∧ (((n8 = 0) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n9)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)))))))) ∧ ((n11 * n10) = n8))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n8 = 0) → False) → ((∃ n11 : Nat, ((n0 * n11) = n10)) → False)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n0))))) → False) → (n9 = 0))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))))) :=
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
