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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
= 11 4
imp 12 6
all 13
imp 14 6
imp 15 6
s 4
= 17 2
imp 16 18
imp 9 19
all 20
all 21
= 1 4
v n3
s 24
+ 25 2
= 26 4
imp 27 6
all 28
imp 29 6
+ 17 2
= 31 0
imp 32 6
all 33
imp 34 6
imp 35 6
imp 30 36
imp 23 37
all 38
all 39
all 40
z
= 4 42
imp 43 6
s 42
+ 45 2
= 46 0
imp 47 6
all 48
imp 49 6
= 46 4
imp 50 51
+ 0 2
= 53 45
imp 54 6
all 55
imp 56 6
= 2 42
imp 57 58
imp 59 6
imp 52 60
imp 61 6
s 2
= 63 4
imp 62 64
imp 44 65
all 66
all 67
= 63 42
imp 69 6
all 70
imp 71 6
imp 68 72
imp 73 6
imp 74 6
imp 41 75
imp 76 6
imp 77 6
imp 22 78
imp 79 6"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
s 17
+ 72 1
= 73 6
imp 74 44
all 75
imp 76 44
imp 53 77
all 78
all 79
= 7 5
imp 81 44
all 82
imp 83 44
imp 84 44
all 85
= 1 0
imp 87 44
s 1
= 5 89
imp 90 44
all 91
imp 92 44
imp 88 93
all 94
imp 53 44
= 8 17
imp 97 44
all 98
imp 99 44
imp 96 100
all 101
all 102
imp 49 44
= 73 5
imp 105 44
all 106
imp 107 44
imp 104 108
imp 53 109
all 110
all 111
imp 100 49
imp 53 113
all 114
all 115
= 7 17
imp 117 44
all 118
imp 119 44
imp 96 120
all 121
all 122
imp 108 44
imp 124 100
all 125
all 126
s 72
+ 128 1
= 129 5
imp 130 44
all 131
imp 132 44
imp 133 44
= 6 1
imp 134 135
imp 108 136
all 137
all 138
= 72 5
s 57
+ 141 1
= 142 5
imp 143 44
all 144
imp 145 44
imp 120 44
imp 146 147
imp 140 148
all 149
all 150
all 151
= 5 0
imp 153 44
s 0
+ 155 1
= 156 17
imp 157 44
all 158
imp 159 44
= 156 5
imp 160 161
= 25 155
imp 163 44
all 164
imp 165 44
imp 166 87
imp 167 44
imp 162 168
imp 169 44
= 89 5
imp 170 171
imp 154 172
all 173
all 174
= 156 6
imp 176 44
all 177
imp 178 44
all 179
= 89 0
imp 181 44
all 182
imp 183 44
imp 175 184
imp 185 44
imp 186 44
imp 152 187
imp 188 44
hyp
mp 139 190 190
mp 152 190 190
mp 175 190 190
mp 183 193 190
intro 194
mp 186 192 195
intro 196
mp 189 191 197
intro 198
intro 199
= 156 0
imp 201 44
all 202
imp 203 44
spec 85 0 190
= 7 0
imp 206 44
all 207
imp 208 44
= 156 72
imp 210 44
all 211
imp 212 44
imp 161 44
all 214
imp 215 44
imp 108 216
imp 213 217
imp 53 216
imp 160 219
all 220
spec 70 155 190
spec 221 89 222
spec 218 0 223
spec 179 1 190
mp 179 224 225
imp 135 108
spec 55 89 190
spec 227 0 228
mp 181 229 190
mp 209 226 230
mp 204 205 231
intro 232
gen 233
mp 183 200 234
intro 235
imp 47 179
spec 79 0 190
spec 237 1 238
spec 47 1 190
mp 47 239 240
gen 241
mp 180 236 242
intro 243
mp 162 190 190
intro 245
intro 246
mp 169 190 247
intro 248
dne 249
= 0 5
imp 251 44
= 2 17
imp 253 44
all 254
imp 255 44
= 0 1
imp 257 44
imp 258 216
imp 47 259
spec 111 0 190
spec 260 5 261
spec 47 5 190
mp 256 262 263
refl 0
law 265
subst 87 0 5 190 266
mp 153 190 267
intro 268
mp 252 264 269
mp 160 250 270
+ 1 155
spec 15 1 190
spec 14 155 273
+ 5 155
= 1 275
= 275 1
+ 1 0
s 278
+ 5 0
s 280
= 281 89
add0 1
law 283
refl 279
law 285
subst 282 278 1 284 286
addS 1 0
law 288
subst 277 279 89 287 289
refl 272
law 291
subst 276 272 89 290 292
subst 135 272 156 274 293
subst 135 156 5 271 294
intro 295
intro 296
gen 297
gen 298
mp 175 244 299
intro 300
spec 85 1 190
= 73 57
imp 303 44
all 304
imp 305 44
imp 66 108
imp 306 307
= 142 17
imp 309 44
all 310
imp 311 44
imp 53 146
imp 312 313
all 314
spec 70 89 190
spec 315 5 316
spec 308 1 317
mp 120 318 190
= 25 141
imp 320 44
all 321
imp 322 44
v n4
s 324
= 58 325
imp 326 44
all 327
imp 328 44
+ 325 1
= 330 5
imp 331 44
all 332
imp 333 44
imp 334 66
imp 329 335
+ 324 1
= 337 17
imp 338 44
all 339
imp 340 44
= 337 5
imp 342 44
all 343
imp 344 44
imp 53 345
imp 341 346
all 347
spec 70 5 190
spec 348 72 349
spec 336 1 350
= 5 72
= 17 1
imp 353 66
spec 55 5 190
spec 354 72 355
= 1 141
refl 72
law 358
subst 357 72 5 190 359
mp 352 356 360
mp 323 351 361
= 8 5
imp 363 44
all 364
imp 365 44
= 330 17
imp 367 44
all 368
imp 369 44
imp 53 334
imp 370 371
v n5
s 373
+ 374 1
= 375 17
imp 376 44
all 377
imp 378 44
= 375 5
imp 380 44
all 381
imp 382 44
imp 53 383
imp 379 384
all 385
spec 70 72 190
spec 386 1 387
spec 372 1 388
mp 146 389 190
= 1 1
spec 55 1 190
spec 54 1 392
refl 1
law 394
mp 391 393 395
mp 366 390 396
mp 146 362 397
mp 53 319 398
mp 84 302 399
intro 400
intro 401
intro 402
gen 403
gen 404
gen 405
mp 152 301 406
intro 407
= 8 72
imp 409 44
all 410
imp 411 44
= 8 141
imp 413 44
all 414
imp 415 44
= 72 1
imp 416 417
imp 146 418
spec 115 6 190
spec 419 1 420
mp 108 421 190
s 141
+ 423 1
= 424 5
imp 425 44
all 426
imp 427 44
imp 428 44
imp 429 416
spec 126 6 190
spec 430 1 431
mp 134 432 190
mp 412 422 433
intro 434
intro 435
gen 436
gen 437
mp 139 408 438
intro 439
imp 100 44
spec 122 1 190
spec 121 5 442
mp 441 443 190
mp 108 190 444
intro 445
dne 446
intro 447
gen 448
gen 449
mp 127 440 450
intro 451
= 1 5
imp 453 44
spec 111 1 190
spec 110 5 455
imp 66 44
= 8 57
imp 458 44
all 459
imp 460 44
imp 457 461
spec 102 5 190
spec 462 1 463
mp 96 464 190
mp 100 456 465
spec 354 1 355
subst 453 1 5 190 395
mp 49 467 468
mp 53 190 469
intro 470
mp 454 466 471
intro 472
gen 473
gen 474
mp 123 452 475
intro 476
= 73 17
imp 478 44
all 479
imp 480 44
spec 85 5 190
all 372
spec 70 6 190
spec 483 1 484
spec 314 5 485
imp 353 44
imp 487 146
imp 66 488
spec 111 5 190
spec 489 1 490
mp 53 491 190
mp 104 492 190
mp 108 486 493
mp 100 494 190
mp 481 482 495
intro 496
dne 497
intro 498
intro 499
gen 500
gen 501
mp 116 477 502
intro 503
spec 94 1 190
mp 88 505 190
= 330 57
imp 507 44
all 508
imp 509 44
spec 508 1 190
+ 325 5
= 512 1
+ 57 5
= 1 57
+ 324 17
= 1 516
refl 514
law 518
subst 517 514 17 190 519
refl 17
law 521
subst 515 17 514 520 522
= 512 337
= 1 17
refl 5
law 526
subst 525 5 89 190 527
+ 1 57
+ 155 529
+ 57 89
+ 324 6
= 1 532
= 532 1
+ 57 156
+ 155 5
+ 324 536
= 537 1
+ 155 58
+ 324 5
+ 155 540
= 541 156
+ 1 324
= 337 543
spec 15 57 190
spec 544 1 545
refl 539
law 547
subst 542 58 529 546 548
+ 324 156
+ 155 337
= 550 551
+ 373 8
+ 373 1
+ 5 554
= 553 555
all 556
spec 29 57 190
spec 557 155 558
spec 552 1 559
subst 538 539 530 549 560
= 532 337
refl 531
law 563
subst 562 89 156 294 564
subst 534 535 530 561 565
subst 533 531 530 566 564
+ 155 57
+ 568 1
+ 155 324
+ 570 5
= 571 1
+ 570 1
= 573 551
+ 536 1
+ 155 8
= 575 576
all 577
spec 23 155 190
spec 578 57 579
spec 574 1 580
subst 572 539 530 549 581
= 512 13
= 325 1
+ 57 155
spec 544 155 545
+ 324 155
= 1 587
= 587 1
+ 57 0
s 590
+ 324 0
s 592
= 593 89
add0 57
law 595
refl 591
law 597
subst 594 590 57 596 598
addS 57 0
law 600
subst 589 591 141 599 601
refl 585
law 603
subst 588 585 141 602 604
subst 584 585 568 586 605
refl 142
law 607
subst 583 141 568 606 608
subst 513 569 530 582 609
subst 513 530 531 567 610
subst 524 89 5 528 611
subst 513 514 17 523 612
mp 309 511 613
intro 614
mp 510 190 615
intro 616
gen 617
mp 92 506 618
intro 619
dne 620
mp 312 190 621
intro 622
= 57 1
= 57 58
subst 453 1 0 190 395
= 1 590
+ 17 0
add0 17
law 629
refl 628
law 631
subst 627 628 17 630 632
subst 625 0 1 626 633
subst 624 25 5 190 634
mp 32 190 635
intro 636
dne 637
mp 312 190 638
intro 639
mp 88 623 640
intro 641
dne 642
mp 312 190 643
intro 644
gen 645
mp 52 190 646
intro 647
dne 648
intro 649
intro 650
gen 651
gen 652
mp 112 504 653
intro 654
imp 124 412
all 656
imp 102 657
all 658
imp 47 44
= 8 0
imp 661 44
all 662
imp 663 44
imp 660 664
all 665
ind 102
mp 47 190 240
intro 668
dne 669
intro 670
gen 671
mp 666 667 672
= 8 325
imp 674 44
all 675
imp 676 44
spec 79 1 190
spec 78 17 678
imp 345 44
= 8 324
imp 681 44
all 682
imp 683 44
imp 680 684
spec 685 1 190
= 330 6
imp 687 44
all 688
imp 689 44
imp 345 690
spec 79 17 190
spec 691 1 692
mp 66 693 190
subst 334 89 5 528 694
mp 312 190 695
intro 696
mp 457 686 697
mp 461 679 698
subst 677 89 5 528 699
mp 323 190 700
intro 701
gen 702
mp 92 506 703
intro 704
dne 705
mp 412 190 706
intro 707
spec 47 6 190
subst 416 0 1 626 709
mp 412 190 710
intro 711
mp 88 708 712
intro 713
dne 714
intro 715
gen 716
intro 717
gen 718
mp 659 673 719
mp 103 655 720
intro 721
= 6 89
imp 723 44
all 724
imp 725 44
imp 182 726
imp 94 727
all 728
= 0 0
imp 730 44
= 0 89
imp 732 44
all 733
imp 734 44
imp 731 735
ind 94
mp 730 190 266
intro 738
dne 739
intro 740
mp 736 737 741
= 89 89
spec 724 1 190
refl 89
law 745
mp 743 744 746
intro 747
intro 748
intro 749
gen 750
mp 729 742 751
mp 95 722 752
intro 753
nz 1
law 755
+ 5 89
= 757 280
+ 1 6
= 759 278
= 6 0
imp 760 761
+ 1 72
= 763 13
imp 764 140
all 765
spec 41 89 190
spec 766 0 767
spec 762 5 768
+ 17 6
= 770 1
+ 72 5
= 772 1
= 1 628
add0 5
law 775
refl 280
law 777
subst 774 280 5 776 778
subst 773 5 280 779 190
+ 155 13
= 1 772
+ 155 17
+ 783 5
= 784 1
+ 155 18
= 786 156
= 25 37
spec 15 5 190
spec 788 1 789
refl 576
law 791
subst 787 8 13 790 792
+ 783 1
+ 155 25
= 794 795
spec 578 5 579
spec 796 1 797
subst 785 576 781 793 798
= 772 13
spec 788 155 789
+ 17 155
= 1 802
= 802 1
s 628
= 805 89
refl 281
law 807
subst 806 280 5 776 808
addS 5 0
law 810
subst 804 281 6 809 811
refl 275
law 813
subst 803 275 6 812 814
subst 417 275 536 801 815
refl 7
law 817
subst 800 6 536 816 818
subst 773 575 781 799 819
subst 782 7 781 820 818
+ 5 156
+ 17 536
= 823 1
+ 17 156
= 825 795
+ 57 8
+ 5 58
= 827 828
all 829
spec 29 5 190
spec 830 155 831
spec 826 1 832
subst 824 576 781 793 833
= 770 25
refl 757
law 836
subst 835 89 156 294 837
subst 771 822 781 834 838
subst 771 781 7 821 839
subst 771 7 280 780 840
mp 758 769 841
mp 181 756 842
mp 44 190 843
intro 844
gen 845
mp 83 190 846
intro 847
dne 848
intro 849
gen 850
mp 86 754 851
intro 852
= 142 72
imp 854 44
all 855
imp 856 44
spec 855 1 190
+ 141 5
= 859 89
= 1 514
refl 25
law 862
subst 861 25 5 190 863
subst 525 5 25 864 527
= 859 1
+ 155 37
s 25
s 514
= 1 869
= 869 1
+ 37 155
+ 5 57
+ 873 155
= 874 1
+ 1 783
= 822 576
spec 29 1 190
spec 28 155 878
spec 877 17 879
+ 1 802
+ 5 585
= 882 8
= 58 529
spec 15 17 190
spec 884 155 885
refl 881
law 887
subst 883 802 783 886 888
+ 873 1
= 890 828
spec 23 1 190
spec 22 17 892
spec 891 155 893
subst 875 881 876 889 894
subst 875 876 867 880 895
s 37
= 1 874
+ 37 0
s 899
+ 873 0
s 901
= 902 89
add0 37
law 904
refl 900
law 906
subst 903 899 37 905 907
addS 37 0
law 909
subst 875 900 897 908 910
refl 872
law 912
subst 898 872 897 911 913
= 869 89
spec 884 1 885
refl 868
law 917
subst 915 25 37 916 918
subst 871 897 872 914 919
subst 871 872 867 896 920
subst 870 868 867 921 918
+ 568 5
= 923 1
+ 155 514
= 925 156
refl 795
law 927
subst 926 25 37 916 928
= 569 539
spec 578 17 579
spec 930 1 931
subst 924 795 867 929 932
= 859 13
= 141 1
= 1 585
= 585 1
= 591 89
refl 805
law 939
subst 938 628 17 630 940
addS 17 0
law 942
subst 937 805 72 941 943
refl 802
law 945
subst 936 802 72 944 946
subst 935 802 783 886 947
refl 73
law 949
subst 934 72 783 948 950
subst 866 794 867 933 951
subst 866 867 868 922 952
subst 860 25 5 865 953
mp 74 858 954
intro 955
mp 857 190 956
intro 957
gen 958
mp 52 190 959
intro 960
dne 961
intro 962
gen 963
gen 964
mp 80 853 965
intro 966
= 554 57
imp 968 44
all 969
imp 970 44
+ 324 8
= 972 17
spec 969 8 190
+ 373 18
= 975 1
= 1 540
refl 58
law 978
subst 977 58 17 190 979
subst 515 17 58 980 522
= 975 13
= 1 324
+ 373 17
= 1 984
refl 540
law 986
subst 985 540 57 190 987
refl 57
law 989
subst 983 57 540 988 990
+ 5 324
+ 1 992
+ 540 1
+ 984 5
= 1 995
= 995 1
+ 992 1
+ 17 373
+ 999 5
= 1000 1
+ 5 543
spec 830 1 831
spec 27 324 1003
+ 5 337
+ 373 5
+ 17 1006
= 1007 25
+ 1 373
= 554 1009
spec 15 324 190
spec 1010 1 1011
refl 1005
law 1013
subst 1008 337 543 1012 1014
+ 999 1
+ 17 554
= 1016 1017
+ 514 1
= 1019 827
all 1020
spec 23 5 190
spec 1021 324 1022
spec 1018 1 1023
subst 1001 1005 1002 1015 1024
subst 1001 1002 993 1004 1025
= 995 13
spec 1010 5 1011
refl 994
law 1029
subst 1027 540 992 1028 1030
subst 997 998 993 1026 1031
subst 996 994 993 1032 1030
+ 324 13
+ 5 17
+ 373 1035
= 1036 1
+ 1 540
+ 5 984
= 1039 8
refl 1038
law 1041
subst 1040 540 992 1028 1042
v n6
+ 1044 8
+ 1044 1
+ 5 1046
= 1045 1047
all 1048
spec 29 324 190
spec 1049 1 1050
spec 556 5 1051
subst 1037 1038 993 1043 1052
= 975 554
refl 972
law 1055
subst 1054 8 13 790 1056
subst 976 1034 993 1053 1057
subst 976 993 994 1033 1058
subst 982 540 57 991 1059
subst 976 58 17 981 1060
mp 973 974 1061
intro 1062
mp 971 190 1063
intro 1064
gen 1065
mp 61 190 1066
intro 1067
dne 1068
mp 341 190 1069
intro 1070
gen 1071
mp 61 190 1072
intro 1073
dne 1074
intro 1075
intro 1076
gen 1077
gen 1078
gen 1079
mp 71 967 1080
intro 1081
= 280 1
spec 51 0 190
= 628 1
subst 1085 5 1 190 776
mp 1083 1084 1086
intro 1087
intro 1088
gen 1089
gen 1090
mp 56 1082 1091
intro 1092
spec 45 1 190
spec 3 1 190
mp 3 1094 1095
intro 1096
gen 1097
mp 48 1093 1098
intro 1099
= 58 25
= 57 17
imp 1101 1102
= 337 8
= 324 5
imp 1104 1105
all 1106
spec 35 17 190
spec 1107 5 1108
spec 1103 1 1109
= 514 1
= 873 1
spec 14 5 273
subst 1112 13 8 1113 190
subst 1111 37 8 1114 916
mp 31 1110 1115
intro 1116
gen 1117
gen 1118
gen 1119
mp 42 1100 1120
intro 1121
+ 17 89
= 1123 757
imp 1124 32
imp 33 1125
all 1126
= 280 278
imp 1128 49
ind 33
subst 1085 278 1 284 190
subst 353 280 1 1131 779
intro 1132
mp 1129 1130 1133
= 868 9
inj 25 8
law 1136
+ 57 6
= 1138 1
addS 5 1
law 1140
subst 1139 757 9 1141 190
= 1 1138
addS 17 1
law 1144
refl 1123
law 1146
subst 1143 1123 868 1145 1147
subst 871 1123 9 1142 1148
mp 1135 1137 1149
mp 31 190 1150
intro 1151
intro 1152
gen 1153
mp 1127 1134 1154
gen 1155
gen 1156
mp 36 1122 1157
intro 1158
+ 57 18
= 1160 1
+ 57 17
+ 1162 5
= 1163 1
+ 1035 1
+ 17 57
+ 1166 1
+ 17 58
= 1167 1168
spec 1021 17 1022
spec 1169 1 1170
= 1163 13
spec 884 5 885
refl 19
law 1174
subst 1172 18 1035 1173 1175
subst 1164 1165 26 1171 1176
= 1 1163
+ 1162 1
+ 57 25
= 1179 1180
= 994 972
all 1182
spec 23 17 190
spec 1183 5 1184
spec 1181 1 1185
subst 1178 19 20 1186 1175
subst 1161 19 26 1177 1187
gen 1188
gen 1189
gen 1190
mp 30 1159 1191
intro 1192
+ 18 89
+ 17 757
= 1194 1195
imp 21 1196
all 1197
+ 8 0
+ 5 278
= 1199 1200
ind 21
+ 18 0
= 1203 1
= 18 25
= 1 280
refl 278
law 1207
subst 1206 278 1 284 1208
refl 8
law 1210
subst 1205 1 278 1209 1211
add0 8
law 1213
subst 1204 8 1200 1212 1214
mp 1201 1202 1215
+ 1162 6
= 1217 1
s 19
s 1163
= 1220 1
s 20
s 1160
= 1223 1
+ 17 9
s 18
+ 57 1226
= 1227 58
= 1 770
subst 1229 757 9 1141 837
refl 1225
law 1231
subst 1228 9 757 1230 1232
= 1 1227
addS 17 8
law 1235
subst 1234 1225 1222 1236 1232
subst 1224 1225 1195 1233 1237
= 1220 89
refl 1219
law 1240
subst 1239 19 20 190 1241
subst 1221 1222 1195 1238 1242
addS 18 1
law 1244
subst 1218 1219 1195 1243 1245
intro 1246
gen 1247
mp 1198 1216 1248
gen 1249
gen 1250
mp 24 1193 1251
intro 1252
+ 89 5
= 757 1254
imp 14 1255
all 1256
= 278 2
ind 14
+ 0 5
= 1 1260
refl 2
law 1262
subst 1261 2 1 1095 1263
subst 1083 1 2 1264 284
mp 1258 1259 1265
= 1226 1
s 13
+ 6 17
= 1 1269
spec 11 1 190
spec 10 5 1271
refl 1254
law 1273
subst 1270 1254 1268 1272 1274
= 1226 89
refl 9
law 1277
subst 1276 8 13 190 1278
subst 1267 1268 1254 1275 1279
subst 771 9 1254 1280 1141
intro 1281
gen 1282
mp 1257 1266 1283
gen 1284
mp 16 1253 1285
intro 1286
+ 6 89
s 757
= 1288 1289
imp 10 1290
all 1291
+ 89 0
= 1293 279
ind 10
+ 6 0
= 1296 1
subst 723 1 278 1209 746
add0 89
law 1299
subst 1297 89 279 1298 1300
mp 1294 1295 1301
+ 72 6
= 1303 1
s 7
s 772
= 1306 1
s 9
s 1226
= 1309 89
refl 1308
law 1311
subst 1310 9 757 1230 1312
= 1306 89
refl 1305
law 1315
subst 1314 7 9 190 1316
subst 1307 1308 1289 1313 1317
addS 6 1
law 1319
subst 1304 1305 1289 1318 1320
intro 1321
gen 1322
mp 1292 1302 1323
gen 1324
mp 12 1287 1325
intro 1326
+ 0 89
= 1328 89
imp 3 1329
all 1330
+ 0 0
= 1332 0
ind 3
add0 0
law 1335
mp 1333 1334 1336
+ 0 6
= 1338 1
s 2
s 1260
= 1341 89
refl 1340
law 1343
subst 1342 2 1 190 1344
addS 0 1
law 1346
subst 1339 1340 89 1345 1347
intro 1348
gen 1349
mp 1331 1337 1350
mp 4 1327 1351"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + n2) = n1) → False)) → False) → False) → ((Nat.succ n0) = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ n0) = n1) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((Nat.succ n1) = n0))))) → ((∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ n0)) + n2) = n1)) → False) → ((Nat.succ n0) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ n0) = n1) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → False)))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → ((Nat.succ n1) = n0))))) → (∃ n0 : Nat, ((Nat.succ n0) = 0))) → False))) :=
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
