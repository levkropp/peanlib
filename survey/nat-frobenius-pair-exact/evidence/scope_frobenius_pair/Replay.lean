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
v n0
* 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
s 15
+ 20 1
= 21 9
imp 22 5
all 23
imp 24 5
v n3
= 21 26
imp 27 5
all 28
imp 29 5
+ 9 1
* 9 26
= 31 32
imp 33 5
all 34
imp 35 5
+ 26 0
v n2
* 26 38
= 37 39
imp 36 40
+ 32 1
= 42 9
imp 43 5
all 44
imp 45 5
= 0 14
imp 46 47
imp 48 5
imp 41 49
imp 50 5
+ 26 1
= 52 38
imp 53 5
all 54
imp 55 5
+ 38 1
= 57 0
imp 56 58
= 57 26
imp 60 5
all 61
imp 62 5
= 1 14
imp 63 64
imp 65 5
imp 59 66
imp 67 5
* 0 3
* 1 9
+ 69 70
= 71 38
imp 72 5
all 73
imp 74 5
imp 75 5
all 76
imp 77 5
imp 78 5
s 38
+ 80 1
= 81 0
imp 82 5
all 83
imp 84 5
v n6
* 0 86
* 1 3
+ 87 88
= 89 38
imp 90 5
all 91
imp 92 5
imp 93 5
all 94
imp 95 5
imp 85 96
all 97
imp 98 5
imp 79 99
imp 100 5
imp 68 101
imp 51 102
imp 30 103
imp 25 104
imp 19 105
all 106
all 107
all 108
all 109"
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
s 142
+ 246 1
= 247 127
imp 248 89
all 249
imp 250 89
s 148
+ 252 1
= 253 150
imp 254 89
all 255
imp 256 89
imp 123 257
imp 251 258
all 259
all 260
all 261
all 262
+ 51 1
= 264 17
imp 265 89
all 266
imp 267 89
= 264 5
imp 269 89
all 270
imp 271 89
= 264 69
imp 273 89
all 274
imp 275 89
imp 272 276
imp 268 277
all 278
all 279
= 25 69
imp 281 89
all 282
imp 283 89
imp 272 284
all 285
all 286
= 70 5
imp 288 89
all 289
imp 290 89
imp 207 123
imp 291 292
all 293
all 294
imp 231 89
all 296
imp 297 89
imp 298 206
all 299
= 59 17
imp 301 89
all 302
imp 303 89
imp 304 304
imp 102 305
all 306
imp 307 89
imp 92 308
imp 309 89
imp 310 89
imp 102 311
imp 312 89
all 313
imp 272 212
all 315
= 264 6
imp 317 89
all 318
imp 319 89
all 320
s 127
= 7 322
imp 323 89
all 324
imp 325 89
* 322 1
+ 327 5
= 328 17
imp 329 89
all 330
imp 331 89
imp 332 89
imp 326 333
imp 334 89
imp 335 89
all 336
imp 337 89
all 338
all 339
= 7 127
imp 341 89
all 342
imp 343 89
+ 69 1
= 345 127
imp 346 89
imp 344 347
imp 348 89
imp 349 89
all 350
imp 351 89
imp 352 89
all 353
imp 354 89
imp 272 355
all 356
all 357
= 17 0
= 1 127
imp 359 360
= 264 127
imp 362 89
all 363
imp 364 89
* 127 1
+ 366 5
= 367 142
imp 368 89
all 369
imp 370 89
imp 371 89
imp 344 372
imp 373 89
imp 365 374
imp 375 89
imp 361 376
imp 377 89
imp 349 378
all 379
all 380
all 381
all 382
= 5 0
= 1 17
imp 384 385
= 7 17
imp 387 89
all 388
imp 389 89
+ 70 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 268 398
imp 399 89
imp 386 400
imp 401 89
imp 402 89
all 403
imp 404 89
all 405
all 406
imp 188 123
all 408
all 409
= 59 127
imp 411 89
all 412
imp 413 89
= 59 142
imp 415 89
all 416
imp 417 89
imp 414 304
imp 418 419
all 420
imp 421 89
imp 304 422
imp 423 89
imp 424 89
imp 414 425
imp 426 89
imp 418 304
imp 414 428
all 429
imp 430 89
imp 414 431
imp 432 89
imp 433 89
imp 304 434
imp 435 89
imp 427 436
all 437
all 438
all 439
= 366 17
imp 441 89
all 442
imp 443 89
= 366 18
imp 445 89
all 446
imp 447 89
= 366 5
imp 449 89
all 450
imp 451 89
imp 448 452
imp 444 453
all 454
all 455
all 456
imp 448 444
imp 452 458
all 459
all 460
all 461
+ 17 163
+ 0 366
= 463 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 471 291
all 472
all 473
v n5
* 475 5
+ 142 476
* 475 1
+ 127 478
= 477 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
+ 127 476
+ 17 478
= 487 488
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
= 477 488
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 495 502
imp 486 503
all 504
all 505
all 506
all 507
* 142 5
+ 127 509
* 142 1
+ 17 511
= 510 512
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
+ 17 509
+ 127 511
= 520 521
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 519 528
all 529
all 530
all 531
= 511 127
imp 533 89
all 534
imp 535 89
imp 519 495
imp 536 537
all 538
all 539
all 540
all 541
imp 291 471
all 543
all 544
= 59 475
imp 546 89
all 547
imp 548 89
imp 549 304
imp 418 550
all 551
imp 552 89
imp 418 553
imp 554 89
imp 555 89
imp 414 556
imp 557 89
imp 414 550
all 559
imp 560 89
imp 418 561
imp 562 89
imp 563 89
imp 304 564
imp 565 89
imp 558 566
imp 486 567
all 568
all 569
all 570
all 571
imp 359 384
= 7 142
imp 574 89
all 575
imp 576 89
* 127 17
+ 578 1
= 579 142
imp 580 89
imp 577 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 365 586
imp 587 89
imp 573 588
imp 589 89
imp 349 590
all 591
all 592
all 593
all 594
imp 384 206
imp 268 352
imp 597 89
imp 596 598
imp 599 89
imp 600 89
all 601
imp 602 89
all 603
all 604
imp 215 390
all 606
all 607
s 475
= 247 609
imp 610 89
all 611
imp 612 89
* 246 5
+ 614 127
= 615 475
* 246 1
+ 617 17
= 618 475
imp 619 219
imp 616 620
imp 613 621
all 622
all 623
all 624
all 625
all 626
all 627
+ 322 1
= 629 475
imp 630 89
all 631
imp 632 89
* 142 127
+ 634 17
= 635 475
imp 636 89
imp 633 637
imp 638 89
= 7 475
imp 640 89
all 641
imp 642 89
+ 509 1
= 644 475
imp 645 89
imp 643 646
imp 647 89
= 127 5
= 17 1
imp 650 89
imp 649 651
imp 652 89
imp 648 653
imp 639 654
all 655
all 656
all 657
all 658
all 659
all 660
imp 378 349
imp 590 662
imp 365 663
all 664
all 665
all 666
all 667
imp 378 346
imp 590 669
all 670
all 671
all 672
all 673
+ 142 366
= 463 675
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 402 682
all 683
all 684
all 685
= 127 0
= 5 17
imp 687 688
= 264 142
imp 690 89
all 691
imp 692 89
= 184 142
imp 694 89
all 695
imp 696 89
+ 511 17
= 698 127
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 693 705
imp 706 89
imp 689 707
imp 708 89
imp 549 428
all 710
imp 711 89
imp 414 712
imp 713 89
imp 714 89
imp 418 715
imp 716 89
imp 566 717
imp 709 718
all 719
all 720
all 721
all 722
= 25 127
imp 724 89
all 725
imp 726 89
imp 427 89
all 728
imp 729 89
imp 727 730
all 731
all 732
all 733
all 730
all 735
imp 291 452
imp 444 737
all 738
all 739
all 740
* 578 1
= 742 163
imp 743 89
all 744
imp 745 89
imp 291 746
all 747
all 748
all 749
imp 359 89
imp 746 291
imp 751 752
all 753
all 754
all 755
= 366 475
imp 757 89
all 758
imp 759 89
= 366 142
imp 761 89
all 762
imp 763 89
v n6
= 59 765
imp 766 89
all 767
imp 768 89
imp 549 418
imp 769 770
all 771
imp 772 89
imp 764 773
imp 774 89
imp 775 89
imp 760 776
imp 777 89
* 17 475
= 59 779
imp 780 89
all 781
imp 782 89
* 17 142
= 59 784
imp 785 89
all 786
imp 787 89
* 17 127
= 59 789
imp 790 89
all 791
imp 792 89
imp 788 793
imp 783 794
imp 778 795
all 796
all 797
all 798
all 799
all 800
imp 119 291
all 802
all 803
= 1 51
imp 304 805
imp 414 806
all 807
= 55 17
imp 809 89
all 810
imp 811 89
= 59 51
imp 813 89
all 814
imp 815 89
imp 304 816
imp 414 817
all 818
imp 819 89
imp 97 820
imp 821 89
imp 822 89
imp 812 823
imp 824 89
imp 808 825
all 826
all 827
= 366 69
imp 829 89
all 830
imp 831 89
imp 444 832
all 833
all 834
all 835
imp 414 805
imp 304 837
all 838
= 59 578
imp 840 89
all 841
imp 842 89
imp 843 414
imp 414 843
imp 845 89
imp 844 846
imp 847 89
imp 839 848
all 849
all 850
all 851
imp 418 805
imp 549 853
all 854
imp 384 89
* 5 127
* 1 17
+ 857 858
= 859 578
imp 860 89
imp 207 861
imp 856 862
imp 855 863
all 864
all 865
all 866
all 867
imp 418 837
all 869
= 19 69
* 5 142
* 1 127
+ 872 873
= 874 17
imp 875 89
all 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
imp 871 882
imp 870 883
all 884
all 885
all 886
s 51
+ 888 1
= 889 17
imp 890 89
all 891
imp 892 89
= 889 5
imp 894 89
all 895
imp 896 89
+ 5 17
+ 898 1
= 899 69
imp 900 89
all 901
imp 902 89
imp 897 903
imp 893 904
all 905
all 906
= 889 142
imp 908 89
all 909
imp 910 89
= 889 127
imp 912 89
all 913
imp 914 89
= 143 634
imp 916 89
all 917
imp 918 89
= 150 578
imp 919 920
+ 634 1
= 922 142
imp 923 89
all 924
imp 925 89
imp 926 384
imp 927 89
imp 921 928
imp 929 89
imp 132 120
imp 727 206
imp 932 89
imp 931 933
imp 934 89
+ 127 17
+ 936 1
= 937 578
imp 935 938
imp 930 939
imp 915 940
imp 911 941
all 942
all 943
all 944
all 945
= 48 5
imp 947 89
all 948
imp 949 89
imp 950 206
all 951
imp 304 119
imp 291 953
all 954
all 955
= 70 142
imp 957 89
all 958
imp 959 89
= 70 127
imp 961 89
all 962
imp 963 89
imp 418 414
imp 549 965
all 966
imp 967 89
imp 964 968
imp 969 89
imp 970 89
imp 960 971
imp 972 89
imp 717 119
imp 973 974
all 975
all 976
all 977
all 978
v n8
* 980 475
+ 981 142
v n7
= 982 983
* 980 17
+ 634 985
* 980 1
+ 509 987
+ 988 765
= 986 989
+ 17 476
* 980 991
* 983 127
+ 992 993
* 475 127
+ 1 995
* 980 996
* 983 5
+ 997 998
+ 999 765
= 994 1000
imp 990 1001
imp 984 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
= 128 142
imp 1013 89
all 1014
imp 1015 89
* 765 127
* 475 17
+ 1017 1018
* 765 5
+ 1020 478
+ 1021 142
= 1019 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 427 1035
imp 1016 1036
all 1037
all 1038
all 1039
all 1040
all 1036
all 1042
all 1043
+ 1018 509
= 1045 521
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 268 1055
imp 427 1056
all 1057
all 1058
all 1059
+ 784 476
+ 789 478
= 1061 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 486 1069
all 1070
all 1071
all 1072
all 1073
+ 161 476
+ 578 478
= 1075 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 486 1083
all 1084
all 1085
all 1086
all 1087
* 765 17
+ 1089 476
= 1090 479
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 577 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 365 1103
imp 291 1104
imp 973 1105
all 1106
all 1107
all 1108
all 1109
+ 17 142
+ 1111 476
+ 17 127
+ 1113 478
= 1112 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 486
all 1122
all 1123
all 1124
all 1125
imp 486 1121
all 1127
all 1128
all 1129
all 1130
+ 936 511
= 510 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 452
imp 452 1139
imp 1141 89
imp 1140 1142
imp 1143 89
all 1144
all 1145
all 1146
+ 17 366
= 5 1148
imp 1149 89
all 1150
imp 1151 89
imp 519 1152
imp 1152 519
imp 1154 89
imp 1153 1155
imp 1156 89
imp 123 1157
all 1158
all 1159
all 1160
+ 1113 1
= 1162 5
imp 1163 89
all 1164
imp 1165 89
imp 201 1166
imp 519 1167
all 1168
all 1169
all 1170
+ 5 127
= 184 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 123
imp 519 1177
all 1178
all 1179
all 1180
imp 727 216
imp 132 206
imp 1183 89
imp 1182 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
all 1189
all 1190
= 475 0
imp 1192 89
= 142 0
imp 1194 89
= 264 765
imp 1196 89
all 1197
imp 1198 89
+ 51 5
= 1200 475
imp 1199 1201
+ 765 1
= 1203 51
imp 1204 89
all 1205
imp 1206 89
imp 1207 384
imp 1208 89
imp 1202 1209
imp 1210 89
= 264 475
imp 1212 89
all 1213
imp 1214 89
imp 1215 690
+ 475 1
= 1217 51
imp 1218 89
all 1219
imp 1220 89
imp 1221 206
imp 1222 89
imp 1216 1223
imp 1224 89
= 345 142
imp 1226 89
all 1227
imp 1228 89
s 1017
+ 1230 1
+ 142 475
= 1231 1232
imp 1233 89
all 1234
imp 1235 89
imp 633 1236
imp 1229 1237
imp 1225 1238
imp 1211 1239
imp 1195 1240
imp 1193 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
imp 102 304
imp 304 1249
all 1250
imp 1251 89
imp 102 1252
imp 1253 89
imp 1254 89
imp 92 1255
imp 1256 89
all 1257
imp 717 304
all 1259
= 1200 142
imp 1215 1261
imp 1221 384
imp 1263 89
imp 1262 1264
imp 1265 89
imp 693 362
= 143 51
imp 1268 89
all 1269
imp 1270 89
imp 1271 206
imp 1272 89
imp 1267 1273
imp 1274 89
all 347
imp 1276 89
imp 1275 1277
imp 1266 1278
all 1279
all 1280
imp 1281 881
imp 1260 1282
all 1283
all 1284
all 1285
+ 936 5
= 1287 578
* 5 475
* 1 142
+ 1289 1290
= 1291 17
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 201 1298
imp 1288 1299
imp 915 1300
imp 911 1301
imp 855 1302
all 1303
all 1304
all 1305
all 1306
* 5 765
* 1 475
+ 1308 1309
= 1310 17
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 201 1317
all 1318
imp 1298 89
hyp
imp 549 805
imp 769 1322
all 1323
+ 142 127
+ 1325 1
= 1326 634
imp 1317 89
imp 1327 1328
imp 1324 1329
= 59 983
imp 1331 89
all 1332
imp 1333 89
imp 1334 837
all 1335
+ 475 5
+ 1337 1
= 1338 476
* 5 983
+ 1340 873
= 1341 17
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1339 1349
imp 1336 1350
all 1351
spec 886 127 1321
spec 1352 17 1353
spec 1330 1 1354
mp 855 1355 1321
= 889 475
imp 1357 89
all 1358
imp 1359 89
* 475 142
= 1217 1361
imp 1362 89
all 1363
imp 1364 89
= 148 634
imp 1365 1366
+ 1361 1
= 1368 475
imp 1369 89
all 1370
imp 1371 89
imp 1372 359
imp 1373 89
imp 1367 1374
imp 1375 89
imp 147 129
imp 1016 206
imp 1378 89
imp 1377 1379
imp 1380 89
imp 1381 1327
imp 1376 1382
imp 911 1383
imp 1360 1384
= 889 765
imp 1386 89
all 1387
imp 1388 89
* 765 475
= 1203 1390
imp 1391 89
all 1392
imp 1393 89
= 1337 1361
imp 1394 1395
+ 1390 1
= 1397 765
imp 1398 89
all 1399
imp 1400 89
imp 1401 384
imp 1402 89
imp 1396 1403
imp 1404 89
= 1217 17
imp 1406 89
all 1407
imp 1408 89
= 143 5
imp 1409 1410
= 25 475
imp 1412 89
all 1413
imp 1414 89
imp 1415 206
imp 1416 89
imp 1411 1417
imp 1418 89
+ 475 142
+ 1420 1
= 1421 1361
imp 1419 1422
imp 1405 1423
imp 1360 1424
imp 1389 1425
all 1426
= 889 983
imp 1428 89
all 1429
imp 1430 89
+ 983 1
= 1432 993
imp 1433 89
all 1434
imp 1435 89
+ 765 5
= 1437 1089
imp 1436 1438
+ 993 1
= 1440 983
imp 1441 89
all 1442
imp 1443 89
imp 1444 384
imp 1445 89
imp 1439 1446
imp 1447 89
+ 765 17
+ 1449 1
= 1450 1089
imp 935 1451
imp 1448 1452
imp 915 1453
imp 1431 1454
all 1455
all 1456
spec 945 127 1321
spec 1457 17 1458
spec 1427 5 1459
spec 1385 1 1460
mp 911 1461 1321
mp 915 1462 1321
mp 930 1463 1321
mp 935 1464 1321
mp 938 1356 1465
mp 1320 1321 1466
+ 1325 5
= 1468 634
imp 769 805
imp 1334 1470
all 1471
+ 1420 17
= 1473 1361
= 629 5
imp 1475 89
all 1476
imp 1477 89
* 1 765
+ 1340 1479
= 1480 17
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1478 1487
imp 1474 1488
imp 1360 1489
imp 1389 1490
imp 1472 1491
= 59 980
imp 1493 89
all 1494
imp 1495 89
imp 1334 805
imp 1496 1497
all 1498
+ 765 475
+ 1500 5
= 1501 1390
* 5 980
* 1 983
+ 1503 1504
= 1505 17
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 201 1512
imp 1502 1513
imp 1389 1514
imp 1431 1515
imp 1499 1516
all 1517
v n9
= 59 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 853
all 1524
= 889 980
imp 1526 89
all 1527
imp 1528 89
+ 983 17
+ 1530 5
* 983 17
= 1531 1532
* 5 1519
+ 1534 1290
= 1535 17
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 201 1542
imp 1533 1543
imp 915 1544
imp 1529 1545
imp 1525 1546
all 1547
all 1548
spec 1306 142 1321
spec 1549 127 1550
spec 1518 5 1551
spec 1492 1 1552
mp 1324 1553 1321
mp 1360 1554 1321
mp 911 1555 1321
= 150 17
imp 147 1557
imp 1016 384
imp 1559 89
imp 1558 1560
imp 1561 89
+ 475 127
= 1563 1361
imp 1394 1564
imp 1401 687
imp 1566 89
imp 1565 1567
imp 1568 89
= 1217 142
imp 1570 89
all 1571
imp 1572 89
imp 1573 144
= 143 475
imp 1575 89
all 1576
imp 1577 89
imp 1578 206
imp 1579 89
imp 1574 1580
imp 1581 89
imp 1582 1422
imp 1569 1583
imp 1360 1584
imp 1389 1585
* 983 765
= 1432 1587
imp 1588 89
all 1589
imp 1590 89
= 1437 1390
imp 1591 1592
+ 1587 1
= 1594 983
imp 1595 89
all 1596
imp 1597 89
imp 1598 384
imp 1599 89
imp 1593 1600
imp 1601 89
= 1203 17
imp 1603 89
all 1604
imp 1605 89
= 1217 5
imp 1606 1607
= 25 765
imp 1609 89
all 1610
imp 1611 89
imp 1612 206
imp 1613 89
imp 1608 1614
imp 1615 89
+ 1500 1
= 1617 1390
imp 1616 1618
imp 1602 1619
imp 1389 1620
imp 1431 1621
all 1622
+ 980 1
* 980 127
= 1624 1625
imp 1626 89
all 1627
imp 1628 89
+ 983 5
= 1630 1532
imp 1629 1631
+ 1625 1
= 1633 980
imp 1634 89
all 1635
imp 1636 89
imp 1637 384
imp 1638 89
imp 1632 1639
imp 1640 89
+ 1530 1
= 1642 1532
imp 935 1643
imp 1641 1644
imp 915 1645
imp 1529 1646
all 1647
all 1648
spec 945 142 1321
spec 1649 127 1650
spec 1623 17 1651
spec 1586 5 1652
mp 1360 1653 1321
mp 911 1654 1321
mp 1376 1655 1321
mp 1562 1656 1321
mp 1469 1556 1657
mp 201 1658 1321
intro 1659
gen 1660
mp 1319 1467 1661
intro 1662
intro 1663
intro 1664
intro 1665
intro 1666
intro 1667
gen 1668
gen 1669
gen 1670
gen 1671
intro 1672
imp 1225 1277
imp 1211 1674
all 1675
all 1676
imp 769 550
all 1678
imp 1679 89
imp 418 1680
imp 1681 89
imp 1682 89
imp 549 1683
imp 1684 89
imp 1685 304
all 1686
imp 769 304
imp 1334 1688
all 1689
imp 1690 89
imp 549 1691
imp 1692 89
imp 1693 89
imp 769 1694
imp 1695 89
imp 1696 304
all 1697
= 264 983
imp 1699 89
all 1700
imp 1701 89
= 1200 765
imp 1702 1703
= 1432 51
imp 1705 89
all 1706
imp 1707 89
imp 1708 384
imp 1709 89
imp 1704 1710
imp 1711 89
imp 1199 1212
imp 1207 206
imp 1714 89
imp 1713 1715
imp 1716 89
imp 1717 1277
imp 1712 1718
all 1719
all 1720
imp 1721 1317
imp 1698 1722
imp 1496 428
all 1724
imp 1725 89
imp 414 1726
imp 1727 89
imp 1728 89
imp 1334 1729
imp 1730 89
imp 1731 304
all 1732
= 264 980
imp 1734 89
all 1735
imp 1736 89
= 1200 983
imp 1737 1738
= 1624 51
imp 1740 89
all 1741
imp 1742 89
imp 1743 384
imp 1744 89
imp 1739 1745
imp 1746 89
imp 1747 1278
all 1748
all 1749
imp 1750 1348
imp 1733 1751
all 1752
spec 1285 127 1321
spec 1753 17 1754
spec 1723 1 1755
= 1 5
spec 1323 1 1321
mp 549 1321 1321
intro 1759
intro 1760
mp 1684 1321 1761
intro 1762
dne 1763
mp 549 1758 1764
mp 1682 1321 1321
intro 1766
intro 1767
mp 1684 1321 1768
intro 1769
dne 1770
mp 418 1321 1321
intro 1772
intro 1773
mp 1681 1771 1774
intro 1775
dne 1776
mp 418 1765 1777
refl 1
law 1779
subst 1757 1 51 1778 1780
spec 97 5 1321
subst 414 51 1 1781 1782
intro 1783
gen 1784
mp 1687 1756 1785
= 8 142
imp 1787 89
all 1788
imp 1789 89
= 1 69
+ 1420 59
+ 1420 322
= 1792 1793
+ 1 69
+ 1 246
= 1795 1796
= 69 246
imp 1797 1798
+ 1 578
= 1800 13
= 578 5
imp 1801 1802
all 1803
spec 46 59 1321
spec 1804 322 1805
spec 1799 1420 1806
+ 1500 69
= 1808 1
+ 1361 51
+ 1390 51
= 1811 1
+ 1420 127
+ 1813 51
+ 1500 142
+ 1815 51
= 1816 1
+ 127 1232
+ 51 1818
+ 1500 246
= 1 1820
= 1820 1
+ 51 127
+ 1232 1823
+ 475 765
+ 51 142
+ 1825 1826
= 1827 1
+ 127 475
+ 51 1829
+ 142 1830
+ 142 765
+ 51 1832
+ 475 1833
= 1834 1
+ 142 1829
+ 51 1836
+ 475 1832
+ 51 1838
= 1839 264
+ 475 143
+ 142 1217
= 1841 1842
+ 765 8
+ 5 1203
= 1844 1845
all 1846
spec 34 142 1321
spec 1847 127 1848
spec 1843 475 1849
refl 1837
law 1851
subst 1840 1836 1818 1850 1852
+ 475 264
+ 51 1217
= 1854 1855
spec 1847 51 1848
spec 1856 1829 1857
subst 1835 1837 1819 1853 1858
+ 475 1823
+ 142 1860
+ 765 1826
+ 475 1862
= 1863 1217
= 1862 1
+ 51 1563
+ 765 142
+ 51 1867
= 1868 264
+ 1 765
= 1203 1870
spec 15 475 1321
spec 1871 127 1872
refl 1866
law 1874
subst 1869 1563 1829 1873 1875
+ 765 264
+ 51 1203
= 1877 1878
+ 983 8
+ 5 1432
= 1880 1881
all 1882
spec 34 475 1321
spec 1883 51 1884
spec 1879 127 1885
subst 1865 1866 1830 1876 1886
refl 1861
law 1888
subst 1864 1860 1830 1887 1889
+ 1825 1
+ 475 1203
= 1891 1892
+ 1437 1
= 1894 1844
all 1895
spec 23 142 1321
spec 1896 475 1897
spec 1893 1823 1898
subst 1828 1861 1831 1890 1899
subst 1828 1831 1819 1859 1900
+ 1232 322
+ 1825 246
= 1903 1891
= 246 1
+ 127 51
+ 1 142
= 143 1907
spec 15 127 1321
spec 1908 51 1909
+ 142 51
= 1 1911
= 1911 1
+ 127 0
s 1914
+ 142 0
s 1916
= 1917 208
add0 127
law 1919
refl 1915
law 1921
subst 1918 1914 127 1920 1922
addS 127 0
law 1924
subst 1913 1915 322 1923 1925
refl 1906
law 1927
subst 1912 1906 322 1926 1928
subst 1905 1906 1823 1910 1929
refl 1902
law 1931
subst 1904 322 1823 1930 1932
= 1820 1796
spec 1871 142 1872
refl 1793
law 1936
subst 1934 1420 1232 1935 1937
subst 1822 1902 1824 1933 1938
subst 1822 1824 1819 1901 1939
subst 1821 1793 1819 1940 1937
+ 1818 51
+ 142 1825
+ 1943 51
= 1944 1
+ 51 1232
+ 127 1946
+ 142 264
+ 51 143
= 1948 1949
+ 475 8
+ 5 1217
= 1951 1952
all 1953
spec 34 127 1321
spec 1954 51 1955
spec 1950 1232 1956
+ 1232 51
+ 127 1958
+ 1825 51
+ 142 1960
= 1961 143
= 1960 1
+ 51 475
+ 142 1964
spec 1856 475 1857
+ 475 51
+ 142 1967
+ 765 51
+ 475 1969
= 1970 1217
spec 1871 51 1872
refl 1968
law 1973
subst 1971 1967 1964 1972 1974
spec 1893 51 1898
subst 1963 1968 1965 1975 1976
subst 1963 1965 1946 1966 1977
refl 1959
law 1979
subst 1962 1958 1946 1978 1980
+ 1943 1
+ 142 1891
= 1982 1983
= 1338 1951
all 1985
spec 23 127 1321
spec 1986 1232 1987
spec 1984 51 1988
subst 1945 1959 1947 1981 1989
subst 1945 1947 1819 1957 1990
+ 1 51
= 1816 1992
= 1815 1
+ 1232 127
+ 1825 142
= 1996 1
+ 142 1563
+ 475 1867
= 1999 1217
refl 1998
law 2001
subst 2000 1563 1829 1873 2002
spec 1893 127 1898
subst 1997 1998 1836 2003 2004
subst 1997 1836 1818 1850 2005
= 1815 1907
refl 1813
law 2008
subst 2007 1420 1232 1935 2009
subst 1994 1995 1818 2006 2010
refl 1814
law 2012
subst 1993 1813 1818 2011 2013
subst 1817 1942 1819 1991 2014
subst 1817 1819 1793 1941 2015
= 1811 1992
= 1 1815
subst 2018 1813 1361 1321 2009
refl 1810
law 2020
subst 2017 1361 1813 2019 2021
subst 1812 1814 1793 2016 2022
+ 1 475
+ 2024 69
+ 1309 51
= 2025 2026
= 1 765
+ 51 17
= 1 2029
mp 1202 1321 1321
intro 2031
intro 2032
mp 1210 1321 2033
intro 2034
dne 2035
= 264 888
imp 2037 89
all 2038
imp 2039 89
imp 897 272
imp 2040 2041
imp 123 272
imp 268 2043
all 2044
spec 140 51 1321
spec 2045 888 2046
spec 2042 475 2047
spec 117 51 1321
mp 2040 2048 2049
mp 1389 2050 1321
mp 1199 2036 2051
refl 1200
law 2053
subst 2030 1200 475 2052 2054
refl 475
law 2056
subst 2028 475 1200 2055 2057
+ 2029 1
+ 2059 69
* 2029 1
+ 2061 51
= 2060 2062
= 1 475
= 1 1200
mp 1216 1321 1321
intro 2066
intro 2067
mp 1224 1321 2068
intro 2069
dne 2070
spec 2042 142 2047
mp 2040 2072 2049
mp 1360 2073 1321
mp 1215 2071 2074
refl 264
law 2076
subst 2065 264 142 2075 2077
refl 142
law 2079
subst 2064 142 264 2078 2080
+ 2029 1200
+ 2082 69
= 2083 1
+ 64 5
+ 1 2085
+ 51 2086
+ 51 2087
* 1200 264
+ 2089 51
* 2029 1200
+ 2091 51
= 1 2092
= 2092 1
+ 2087 51
* 5 17
+ 2096 17
+ 5 2097
+ 51 2098
+ 2099 51
= 2100 1
+ 2086 51
+ 51 2102
+ 2098 51
+ 51 2104
= 2105 264
= 2104 1
+ 51 2085
+ 1 2108
+ 5 264
+ 51 8
= 2110 2111
spec 34 1 1321
spec 33 51 2113
spec 2112 2085 2114
+ 2085 51
+ 1 2116
+ 2097 51
+ 5 2118
= 2119 8
= 2118 1
+ 64 1200
+ 2096 264
+ 2096 1
+ 51 2124
= 2123 2125
+ 789 8
+ 789 1
+ 5 2128
= 2127 2129
all 2130
spec 34 64 1321
spec 2131 51 2132
spec 2126 5 2133
+ 5 51
+ 64 2135
+ 17 51
+ 2096 2137
= 2138 2124
= 25 42
spec 15 5 1321
spec 2140 51 2141
refl 2136
law 2143
subst 2139 2135 1200 2142 2144
+ 2097 1
+ 2096 25
= 2146 2147
+ 789 5
+ 2149 1
= 2150 2127
all 2151
spec 23 64 1321
spec 2152 5 2153
spec 2148 51 2154
subst 2121 2136 2122 2145 2155
subst 2121 2122 2108 2134 2156
refl 2117
law 2158
subst 2120 2116 2108 2157 2159
+ 2098 1
+ 5 2146
= 2161 2162
spec 23 1 1321
spec 22 2085 2164
spec 2163 51 2165
subst 2107 2117 2109 2160 2166
subst 2107 2109 2087 2115 2167
refl 2103
law 2169
subst 2106 2102 2087 2168 2170
+ 2099 1
+ 51 2161
= 2172 2173
+ 1200 1
= 2175 2111
all 2176
spec 23 51 1321
spec 2177 2086 2178
spec 2174 51 2179
subst 2101 2103 2088 2171 2180
= 2092 1992
= 2091 1
+ 264 2085
spec 2177 1 2178
spec 2176 2085 2185
* 51 264
* 5 264
+ 2187 2188
* 51 1200
* 17 1200
+ 2190 2191
= 2192 1
+ 264 2188
+ 1200 2191
= 2195 2175
= 2191 1
+ 5 64
spec 2140 64 2141
* 5 51
+ 2200 59
* 17 51
+ 2202 69
= 2203 1
+ 5 59
+ 17 69
= 2206 25
= 70 858
spec 66 5 1321
spec 2208 1 2209
refl 2205
law 2211
subst 2207 59 64 2210 2212
= 2203 1795
spec 53 5 1321
refl 2201
law 2216
subst 2214 2200 5 2215 2217
subst 2204 2205 2198 2213 2218
* 17 264
+ 2202 70
= 2220 2221
* 127 8
+ 163 366
= 2223 2224
all 2225
spec 74 5 1321
spec 2226 51 2227
spec 2222 1 2228
subst 2197 2201 2198 2219 2229
subst 2197 2198 2085 2199 2230
refl 2194
law 2232
subst 2196 2188 2085 2231 2233
+ 1 2191
= 2192 2235
= 2190 1
* 51 51
+ 2238 55
* 51 5
+ 2238 2240
= 2241 1
+ 51 55
+ 51 2240
= 2244 264
spec 56 1 1321
refl 2243
law 2247
subst 2245 55 1 2246 2248
+ 1 2240
= 2241 2250
spec 56 51 1321
refl 2239
law 2253
subst 2251 2238 51 2252 2254
subst 2242 2243 264 2249 2255
= 2187 2239
* 51 8
+ 2240 55
= 2258 2259
all 2260
spec 74 51 1321
spec 2261 51 2262
spec 2257 1 2263
subst 2237 2239 264 2256 2264
refl 2189
law 2266
subst 2236 2187 264 2265 2267
subst 2193 2194 2184 2234 2268
+ 55 70
= 2061 2270
* 1200 1
+ 55 59
= 2272 2273
all 2274
spec 80 51 1321
spec 2275 5 2276
spec 2271 264 2277
subst 2183 2189 2184 2269 2278
subst 2183 2184 2087 2186 2279
refl 2090
law 2281
subst 2182 2089 2087 2280 2282
subst 2094 2095 2088 2181 2283
subst 2093 2090 2088 2284 2282
+ 51 13
+ 51 2286
+ 2287 64
+ 51 898
+ 51 2289
+ 2290 2096
= 2291 1
+ 2286 64
+ 51 2293
+ 2289 2096
+ 51 2295
= 2296 264
= 2295 1
+ 13 64
+ 51 2299
+ 898 2096
+ 51 2301
= 2302 264
= 2301 1
+ 1 2198
+ 17 2096
+ 5 2306
= 2307 8
refl 2305
law 2309
subst 2308 2198 2085 2199 2310
= 899 31
spec 22 5 2164
spec 2312 64 2313
subst 2304 2305 2086 2311 2314
refl 2300
law 2316
subst 2303 2299 2086 2315 2317
+ 2289 1
+ 51 899
= 2319 2320
spec 2177 13 2178
spec 2321 64 2322
subst 2298 2300 2087 2318 2323
refl 2294
law 2325
subst 2297 2293 2087 2324 2326
+ 2290 1
+ 51 2319
= 2328 2329
spec 2177 2286 2178
spec 2330 64 2331
subst 2292 2294 2088 2327 2332
+ 2287 59
+ 2290 69
= 2335 2328
refl 2334
law 2337
subst 2336 59 64 2210 2338
= 2083 1795
+ 1200 264
= 2082 1
+ 51 2110
+ 17 1200
+ 51 2344
= 2345 264
= 2344 1
+ 51 18
= 2348 264
spec 2140 1 2141
refl 2111
law 2351
subst 2349 8 13 2350 2352
+ 17 264
+ 51 25
= 2354 2355
+ 127 8
+ 5 128
= 2357 2358
all 2359
spec 34 5 1321
spec 2360 51 2361
spec 2356 1 2362
subst 2347 2111 2286 2353 2363
refl 2343
law 2365
subst 2346 2110 2286 2364 2366
= 2059 2355
spec 2177 5 2178
spec 2368 264 2369
subst 2342 2343 2287 2367 2370
+ 2341 59
refl 2372
law 2373
subst 2340 2341 2287 2371 2374
subst 2084 2334 2288 2339 2375
subst 2084 2288 2088 2333 2376
subst 2084 2088 2090 2285 2377
subst 2063 264 142 2081 2378
subst 2027 1200 475 2058 2379
subst 1809 1810 1793 2023 2380
mp 1794 1807 2381
refl 59
law 2383
subst 1791 59 322 2382 2384
subst 1790 322 59 2385 1321
intro 2386
intro 2387
gen 2388
gen 2389
mp 1677 1786 2390
intro 2391
intro 2392
intro 2393
intro 2394
intro 2395
gen 2396
gen 2397
gen 2398
gen 2399
mp 1307 1673 2400
intro 2401
imp 717 89
all 2403
imp 769 419
all 2405
imp 2406 89
imp 304 2407
imp 2408 89
imp 2409 89
imp 549 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
spec 735 17 1321
spec 2415 5 2416
= 1291 127
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
+ 142 478
= 1090 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 577 2433
imp 2434 89
imp 2435 89
all 2436
= 70 475
imp 2438 89
all 2439
imp 2440 89
imp 549 414
imp 769 2442
all 2443
imp 2444 89
imp 960 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
+ 1532 1020
* 765 1
+ 127 2452
= 2451 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 643 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 693 2466
imp 291 2467
imp 2450 2468
= 70 765
imp 2470 89
all 2471
imp 2472 89
imp 769 414
imp 1334 2474
all 2475
imp 2476 89
imp 2441 2477
imp 2478 89
imp 2479 89
imp 2473 2480
imp 2481 89
= 7 765
imp 2483 89
all 2484
imp 2485 89
+ 985 998
* 983 1
+ 127 2488
= 2487 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2486 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 1215 2502
imp 291 2503
imp 2482 2504
all 2505
= 70 983
imp 2507 89
all 2508
imp 2509 89
imp 1496 965
all 2511
imp 2512 89
imp 964 2513
imp 2514 89
imp 2515 89
imp 2510 2516
imp 2517 89
* 1519 17
+ 2519 476
= 2520 479
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 577 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 365 2533
imp 291 2534
imp 2518 2535
all 2536
all 2537
spec 1109 127 1321
spec 2538 17 2539
spec 2506 1 2540
spec 2469 5 2541
mp 717 2542 1321
imp 1685 414
spec 2544 1 1321
mp 717 2545 1321
mp 304 2543 2546
= 0 17
imp 2548 89
= 2 127
imp 2550 89
all 2551
imp 2552 89
= 0 1
imp 2554 89
imp 2555 272
imp 112 2556
spec 225 0 1321
spec 2557 17 2558
spec 112 17 1321
mp 2553 2559 2560
refl 0
law 2562
subst 206 0 17 1321 2563
mp 359 1321 2564
intro 2565
mp 2549 2561 2566
mp 365 2547 2567
= 1310 142
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
+ 476 511
= 127 2576
imp 2577 89
all 2578
imp 2579 89
imp 2432 2580
imp 2580 2432
imp 2582 89
imp 2581 2583
+ 476 1
= 2585 127
imp 2586 89
all 2587
imp 2588 89
+ 1089 1
= 2590 5
imp 2591 89
all 2592
imp 2593 89
+ 993 1020
+ 17 2452
= 2595 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
+ 1089 478
= 5 2604
imp 2605 89
all 2606
imp 2607 89
imp 2603 2608
imp 2608 2603
imp 2610 89
imp 2609 2611
imp 2612 89
imp 2594 2613
+ 127 998
+ 17 2488
= 2615 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
= 5 2596
imp 2624 89
all 2625
imp 2626 89
imp 2623 2627
imp 2627 2623
imp 2629 89
imp 2628 2630
imp 2631 89
imp 123 2632
all 2633
spec 1160 127 1321
spec 2634 511 2635
spec 2614 17 2636
s 476
+ 2638 1
+ 127 142
= 2639 2640
imp 2641 89
all 2642
imp 2643 89
s 1089
+ 2645 1
+ 5 475
= 2646 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 2594
imp 2603 2652
+ 5 765
= 184 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 123
imp 2623 2659
all 2660
spec 1180 127 1321
spec 2661 511 2662
spec 2653 17 2663
mp 2432 2664 1321
imp 1717 89
all 2666
= 25 983
imp 2668 89
all 2669
imp 2670 89
= 8 765
imp 2671 2672
= 1432 17
imp 2674 89
all 2675
imp 2676 89
imp 2677 206
imp 2678 89
imp 2673 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
spec 1190 142 1321
spec 2684 51 2685
= 2646 1232
imp 2687 89
all 2688
imp 2689 89
s 993
+ 2691 1
= 2692 1825
imp 2693 89
all 2694
imp 2695 89
= 629 765
imp 2697 89
all 2698
imp 2699 89
= 345 475
imp 2701 89
all 2702
imp 2703 89
= 765 0
imp 2705 89
= 983 0
imp 2707 89
= 2029 983
imp 1737 2709
imp 1743 359
imp 2711 89
imp 2710 2712
imp 2713 89
imp 1702 1196
imp 1708 206
imp 2716 89
imp 2715 2717
imp 2718 89
+ 163 1
= 2720 765
imp 2721 89
all 2722
imp 2723 89
= 247 983
imp 2725 89
all 2726
imp 2727 89
* 980 142
s 2729
+ 2730 1
+ 765 983
= 2731 2732
imp 2733 89
all 2734
imp 2735 89
imp 2728 2736
imp 2724 2737
imp 2719 2738
imp 2714 2739
imp 2706 2740
imp 2708 2741
= 980 0
imp 2743 89
= 264 1519
imp 2745 89
all 2746
imp 2747 89
= 1200 980
imp 2748 2749
+ 1519 1
= 2751 51
imp 2752 89
all 2753
imp 2754 89
imp 2755 384
imp 2756 89
imp 2750 2757
imp 2758 89
imp 1737 1699
imp 1743 206
imp 2761 89
imp 2760 2762
imp 2763 89
= 345 983
imp 2765 89
all 2766
imp 2767 89
+ 609 1
= 2769 980
imp 2770 89
all 2771
imp 2772 89
* 1519 475
s 2774
+ 2775 1
+ 983 980
= 2776 2777
imp 2778 89
all 2779
imp 2780 89
imp 2773 2781
imp 2768 2782
imp 2764 2783
imp 2759 2784
imp 2708 2785
imp 2744 2786
all 2787
= 1519 0
imp 2789 89
v n10
= 264 2791
imp 2792 89
all 2793
imp 2794 89
= 1200 1519
imp 2795 2796
+ 2791 1
= 2798 51
imp 2799 89
all 2800
imp 2801 89
imp 2802 384
imp 2803 89
imp 2797 2804
imp 2805 89
imp 2748 1734
imp 2755 206
imp 2808 89
imp 2807 2809
imp 2810 89
= 345 980
imp 2812 89
all 2813
imp 2814 89
= 629 1519
imp 2816 89
all 2817
imp 2818 89
* 2791 127
s 2820
+ 2821 1
+ 980 1519
= 2822 2823
imp 2824 89
all 2825
imp 2826 89
imp 2819 2827
imp 2815 2828
imp 2811 2829
imp 2806 2830
imp 2744 2831
imp 2790 2832
all 2833
all 2834
= 2791 0
imp 2836 89
v n11
= 264 2838
imp 2839 89
all 2840
imp 2841 89
= 1200 2791
imp 2842 2843
+ 2838 1
= 2845 51
imp 2846 89
all 2847
imp 2848 89
imp 2849 384
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2795 2745
imp 2802 206
imp 2855 89
imp 2854 2856
imp 2857 89
= 629 2791
imp 2859 89
all 2860
imp 2861 89
* 2838 127
s 2863
+ 2864 1
+ 142 2791
= 2865 2866
imp 2867 89
all 2868
imp 2869 89
imp 2862 2870
imp 1229 2871
imp 2858 2872
imp 2853 2873
imp 2790 2874
imp 2837 2875
all 2876
all 2877
all 2878
= 2838 0
imp 2880 89
v n12
= 264 2882
imp 2883 89
all 2884
imp 2885 89
= 1200 2838
imp 2886 2887
+ 2882 1
= 2889 51
imp 2890 89
all 2891
imp 2892 89
imp 2893 384
imp 2894 89
imp 2888 2895
imp 2896 89
* 2882 127
s 2898
+ 2899 1
= 2900 1232
imp 2901 89
all 2902
imp 2903 89
imp 633 2904
imp 1229 2905
imp 1225 2906
imp 2897 2907
imp 1195 2908
imp 2881 2909
all 2910
all 2911
all 2912
all 2913
spec 1247 765 1321
spec 2914 475 2915
spec 2879 142 2916
spec 2835 17 2917
spec 2788 5 2918
spec 2742 1 2919
mp 2706 2920 1321
mp 1193 2921 1321
mp 1712 2922 1321
mp 1717 2923 1321
imp 2719 2724
imp 2714 2925
imp 2764 2768
imp 2759 2927
all 2928
spec 2929 5 1321
spec 2926 1 2930
mp 1712 2931 1321
mp 1717 2932 1321
mp 2704 2924 2933
mp 2700 2934 1321
mp 2696 1321 2935
intro 2936
gen 2937
mp 2667 2686 2938
intro 2939
dne 2940
mp 2690 1321 2941
intro 2942
gen 2943
mp 2667 2686 2944
intro 2945
dne 2946
mp 2644 2665 2947
mp 2589 2637 2948
mp 2581 1321 1321
intro 2950
intro 2951
mp 2584 2949 2952
intro 2953
dne 2954
mp 2432 2955 1321
= 1480 475
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
* 17 765
+ 2964 1309
= 2965 142
imp 2966 89
all 2967
imp 2968 89
spec 2961 5 1321
spec 2967 1 1321
+ 2964 1289
= 2972 1
= 1 142
refl 127
law 2975
subst 2974 127 2576 1321 2976
+ 1290 1289
= 1 1090
= 1090 1
+ 2964 1
+ 1 2964
= 2981 2982
spec 15 1289 1321
spec 2983 1290 2984
+ 1289 511
+ 2964 476
= 2987 2981
= 478 1309
spec 66 142 1321
spec 2989 1 2990
refl 2986
law 2992
subst 2988 511 1290 2991 2993
+ 1 476
= 1090 2995
= 2452 1479
spec 66 475 1321
spec 2997 5 2998
refl 2576
law 3000
subst 2996 476 1289 2999 3001
subst 2980 2986 1291 2994 3002
subst 2980 1291 2978 2985 3003
subst 2979 2576 2978 3004 3001
subst 2973 2978 2576 3005 2985
subst 2973 2576 127 2977 3006
mp 2418 2971 3007
intro 3008
mp 2969 2970 3009
intro 3010
mp 2963 1321 3011
intro 3012
gen 3013
mp 2579 2956 3014
intro 3015
dne 3016
intro 3017
mp 2432 1321 1321
intro 3019
intro 3020
mp 2434 1321 3021
intro 3022
dne 3023
mp 2432 3018 3024
intro 3025
mp 577 1321 1321
intro 3027
intro 3028
mp 2434 1321 3029
intro 3030
dne 3031
mp 577 3026 3032
intro 3033
mp 2435 3034 1321
mp 2575 1321 3035
intro 3036
gen 3037
mp 2437 2568 3038
intro 3039
dne 3040
mp 2424 1321 3041
intro 3042
gen 3043
mp 2404 2417 3044
intro 3045
dne 3046
mp 881 1321 3047
intro 3048
= 366 127
imp 3050 89
all 3051
imp 3052 89
imp 414 418
imp 418 3054
all 3055
imp 3056 89
imp 444 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
spec 1259 17 1321
= 511 142
imp 3064 89
all 3065
imp 3066 89
= 511 5
imp 3068 89
all 3069
imp 3070 89
imp 304 549
imp 549 3072
all 3073
imp 3074 89
imp 3071 3075
imp 3076 89
imp 3077 89
imp 3067 3078
imp 3079 89
refl 5
law 3081
subst 385 5 0 1321 3082
spec 1257 17 1321
subst 3080 0 5 3083 3084
mp 3062 3063 3085
spec 2422 1 1321
* 0 17
+ 873 3088
= 3089 5
spec 876 0 1321
* 0 127
+ 872 3092
= 3093 1
= 1 509
= 511 1290
spec 66 127 1321
spec 3096 1 3097
refl 366
law 3099
subst 3095 366 873 3098 3100
+ 873 0
add0 873
law 3103
+ 872 1
= 3093 3105
spec 49 17 1321
refl 3089
law 3108
subst 3106 3088 0 3107 3109
subst 3094 3102 873 3104 3110
subst 3094 873 366 3101 3111
subst 3094 366 5 1321 3112
mp 3090 3091 3113
intro 3114
mp 878 3087 3115
intro 3116
mp 2424 1321 3117
intro 3118
gen 3119
mp 451 3086 3120
intro 3121
dne 3122
mp 881 1321 3123
intro 3124
mp 856 3049 3125
intro 3126
dne 3127
mp 881 1321 3128
intro 3129
= 70 17
imp 3131 89
all 3132
imp 3133 89
imp 414 414
imp 418 3135
all 3136
imp 3137 89
imp 3134 3138
imp 3139 89
imp 3140 89
imp 964 3141
imp 3142 89
spec 1259 5 1321
imp 418 418
imp 304 3145
all 3146
imp 3147 89
imp 3053 3148
imp 3149 89
imp 3150 89
imp 452 3151
imp 3152 89
refl 17
law 3154
subst 360 17 0 1321 3155
spec 313 5 1321
subst 3153 0 17 3156 3157
mp 3143 3144 3158
* 0 142
+ 3160 873
= 3161 17
imp 3162 89
all 3163
imp 3164 89
spec 2422 0 1321
+ 3092 858
= 3167 5
spec 3163 1 1321
+ 3160 857
= 3170 1
= 1 163
= 366 873
spec 66 17 1321
spec 3173 1 3174
refl 70
law 3176
subst 3172 70 858 3175 3177
+ 0 858
spec 3 858 1321
+ 1 857
= 3170 3181
spec 49 127 1321
refl 3167
law 3184
subst 3182 3092 0 3183 3185
subst 3171 3179 858 3180 3186
subst 3171 858 70 3178 3187
subst 3171 70 5 1321 3188
mp 3168 3169 3189
intro 3190
mp 3165 3166 3191
intro 3192
mp 2424 1321 3193
intro 3194
gen 3195
mp 290 3159 3196
intro 3197
dne 3198
mp 881 1321 3199
intro 3200
mp 751 3130 3201
intro 3202
dne 3203
intro 3204
intro 3205
gen 3206
gen 3207
gen 3208
mp 1286 2402 3209
intro 3210
imp 102 419
all 3212
imp 3213 89
imp 304 3214
imp 3215 89
imp 3216 89
imp 102 3217
imp 3218 89
imp 414 1249
all 3220
imp 3221 89
imp 102 3222
imp 3223 89
imp 3224 89
imp 304 3225
imp 3226 89
imp 3219 3227
all 3228
spec 439 0 1321
spec 3229 1 3230
spec 3228 1 3231
spec 313 1 1321
mp 313 3232 3233
gen 3234
mp 1258 3211 3235
intro 3236
s 1020
+ 3238 1
= 3239 1232
imp 3240 89
all 3241
imp 3242 89
= 1231 3238
imp 3244 89
all 3245
imp 3246 89
* 983 142
s 3248
+ 3249 1
s 1532
= 3250 3251
imp 3252 89
all 3253
imp 3254 89
+ 3251 1
= 3256 5
imp 3257 89
all 3258
imp 3259 89
= 3250 5
imp 3261 89
all 3262
imp 3263 89
imp 3260 3264
imp 3255 3265
s 981
+ 3267 1
= 3268 17
imp 3269 89
all 3270
imp 3271 89
= 3268 5
imp 3273 89
all 3274
imp 3275 89
imp 123 3276
imp 3272 3277
all 3278
s 478
s 1018
spec 140 3281 1321
spec 3279 3280 3282
spec 3266 2640 3283
+ 1017 1
= 3285 1020
imp 3286 89
all 3287
imp 3288 89
+ 3248 1
= 3290 5
imp 3291 89
all 3292
imp 3293 89
= 3250 6
imp 3295 89
all 3296
imp 3297 89
imp 3294 3298
spec 190 1018 1321
spec 3299 478 3300
= 1203 765
imp 3302 89
all 3303
imp 3304 89
= 1432 983
imp 3306 89
all 3307
imp 3308 89
imp 1410 89
all 3310
imp 3311 89
= 3290 998
imp 3313 89
all 3314
imp 3315 89
imp 3312 3316
imp 3309 3317
= 1624 980
imp 3319 89
all 3320
imp 3321 89
+ 985 1
* 980 5
= 3323 3324
imp 3325 89
all 3326
imp 3327 89
imp 123 3328
imp 3322 3329
all 3330
= 2751 127
imp 3332 89
all 3333
imp 3334 89
+ 2519 1
= 3336 163
imp 3337 89
all 3338
imp 3339 89
imp 123 3340
imp 3335 3341
all 3342
all 3343
spec 172 475 1321
spec 3344 475 3345
spec 3331 17 3346
spec 3318 1 3347
spec 107 475 1321
mp 3305 3348 3349
= 629 6
imp 3351 89
all 3352
imp 3353 89
= 247 6
imp 3355 89
all 3356
imp 3357 89
imp 3358 3312
spec 409 17 1321
spec 3359 1 3360
= 247 5
imp 3362 89
all 3363
imp 3364 89
= 475 1
= 1 6
= 6 1
spec 15 1 1321
spec 14 51 3369
= 1 2135
= 2135 1
+ 1 0
s 3373
+ 5 0
s 3375
= 3376 208
add0 1
law 3378
refl 3374
law 3380
subst 3377 3373 1 3379 3381
addS 1 0
law 3383
subst 3372 3374 208 3382 3384
refl 1992
law 3386
subst 3371 1992 208 3385 3387
subst 3368 1992 264 3370 3388
refl 208
law 3390
subst 3367 208 264 3389 3391
= 0 142
imp 3393 89
= 2 475
imp 3395 89
all 3396
imp 3397 89
spec 2557 142 2558
spec 112 142 1321
mp 3398 3399 3400
subst 206 0 142 1321 2563
mp 1194 1321 3402
intro 3403
mp 3394 3401 3404
mp 1215 2071 3405
subst 2065 264 142 3406 2077
subst 3366 264 208 3392 3407
subst 3365 142 208 3408 1321
mp 3354 3361 3409
mp 136 3350 3410
mp 3289 3301 3411
mp 3247 3284 3412
+ 69 1200
+ 3414 1
= 3415 1232
imp 3416 89
all 3417
imp 3418 89
= 3239 3414
imp 3420 89
all 3421
imp 3422 89
+ 578 2029
= 3256 3424
imp 3425 89
all 3426
imp 3427 89
+ 3424 1
= 3429 5
imp 3430 89
all 3431
imp 3432 89
imp 3433 3260
imp 3428 3434
s 1625
+ 3436 1
= 3437 17
imp 3438 89
all 3439
imp 3440 89
= 3437 5
imp 3442 89
all 3443
imp 3444 89
imp 123 3445
imp 3441 3446
all 3447
+ 59 264
spec 140 3280 1321
spec 3448 3449 3450
spec 3435 2640 3451
= 3280 3449
= 3238 1
imp 3454 3260
spec 125 3280 1321
spec 3455 3449 3456
s 2272
* 2029 5
s 3459
= 3460 1
+ 1 64
+ 51 3462
= 1 3414
= 3414 1
+ 64 264
+ 2096 1200
= 3467 1
+ 64 1
+ 51 3469
+ 2096 5
+ 51 3471
= 3472 264
+ 1 2096
= 2124 3474
spec 15 64 1321
spec 3475 1 3476
refl 3470
law 3478
subst 3473 3469 3462 3477 3479
spec 2126 1 2133
subst 3468 3470 3463 3480 3481
+ 1 1200
= 3414 3483
refl 3449
law 3485
subst 3484 59 64 2210 3486
subst 3465 3466 3463 3482 3487
subst 3464 3449 3463 3488 3486
+ 3462 51
+ 5 2096
+ 3491 51
= 3492 1
+ 51 64
+ 1 3494
spec 2112 64 2114
+ 64 51
+ 1 3497
+ 2096 51
+ 5 3499
= 3500 8
spec 3475 51 3476
refl 3498
law 3503
subst 3501 3497 3494 3502 3504
+ 3491 1
+ 5 2124
= 3506 3507
spec 22 64 2164
spec 3508 51 3509
subst 3493 3498 3495 3505 3510
subst 3493 3495 3463 3496 3511
s 3462
= 1 3492
+ 3462 0
s 3515
+ 3491 0
s 3517
= 3518 208
add0 3462
law 3520
refl 3516
law 3522
subst 3519 3515 3462 3521 3523
addS 3462 0
law 3525
subst 3493 3516 3513 3524 3526
refl 3490
law 3528
subst 3514 3490 3513 3527 3529
= 3460 208
= 3459 1
+ 2240 69
= 3533 1
+ 1 59
+ 5 69
= 3536 8
refl 3535
law 3538
subst 3537 59 64 2210 3539
= 3533 1795
refl 2273
law 3542
subst 3541 55 1 2246 3543
subst 3534 3535 3462 3540 3544
spec 2271 1 2277
subst 3532 2273 3462 3545 3546
refl 3458
law 3548
subst 3531 2272 3462 3547 3549
subst 3461 3513 3490 3530 3550
subst 3461 3490 3463 3512 3551
subst 3461 3463 3449 3489 3552
= 3238 208
= 1020 64
= 0 475
imp 3556 89
= 2 765
imp 3558 89
all 3559
imp 3560 89
spec 2557 475 2558
spec 112 475 1321
mp 3561 3562 3563
subst 206 0 475 1321 2563
mp 1192 1321 3565
intro 3566
mp 3557 3564 3567
mp 1199 2036 3568
subst 2030 1200 475 3569 2054
refl 478
law 3571
subst 3555 475 1200 3570 3572
refl 3280
law 3574
subst 3554 478 2272 3573 3575
subst 3454 3458 3449 3553 3576
mp 3453 3457 3577
mp 3423 3452 3578
+ 1232 1
= 3580 1232
imp 3581 89
all 3582
imp 3583 89
= 3429 1825
imp 3585 89
all 3586
imp 3587 89
= 1891 5
imp 3589 89
all 3590
imp 3591 89
imp 3592 3433
imp 3588 3593
+ 634 1823
+ 3595 1
= 3596 17
imp 3597 89
all 3598
imp 3599 89
= 3596 5
imp 3601 89
all 3602
imp 3603 89
imp 123 3604
imp 3600 3605
all 3606
spec 140 3449 1321
spec 3607 2640 3608
spec 3594 2640 3609
= 2175 475
imp 3611 89
all 3612
imp 3613 89
= 579 475
imp 3615 89
all 3616
imp 3617 89
= 2059 5
imp 3619 89
all 3620
imp 3621 89
= 3429 1337
imp 3623 89
all 3624
imp 3625 89
imp 3622 3626
imp 3618 3627
= 922 765
imp 3629 89
all 3630
imp 3631 89
+ 635 1
= 3633 1437
imp 3634 89
all 3635
imp 3636 89
imp 123 3637
imp 3632 3638
all 3639
= 1368 127
imp 3641 89
all 3642
imp 3643 89
+ 1361 17
+ 3645 1
= 3646 150
imp 3647 89
all 3648
imp 3649 89
imp 123 3650
imp 3644 3651
all 3652
all 3653
spec 159 59 1321
spec 3654 127 3655
spec 3640 264 3656
spec 3628 142 3657
mp 1229 3658 1321
= 1200 1
imp 3660 3622
spec 125 264 1321
spec 3661 142 3662
mp 690 3663 3406
mp 3614 3659 3664
mp 3419 3610 3665
= 2640 2640
= 1232 1
imp 3668 3592
spec 125 2640 1321
spec 3669 2640 3670
refl 2640
law 3672
mp 3667 3671 3673
mp 3584 3666 3674
mp 3419 3579 3675
mp 3243 3413 3676
intro 3677
intro 3678
intro 3679
intro 3680
intro 3681
intro 3682
gen 3683
gen 3684
gen 3685
gen 3686
gen 3687
gen 3688
mp 1248 3237 3689
intro 3690
imp 136 89
= 8 127
imp 3693 89
all 3694
imp 3695 89
imp 3692 3696
spec 221 5 1321
spec 3697 1 3698
mp 215 3699 1321
imp 1016 724
imp 147 206
imp 3702 89
imp 3701 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
spec 3706 1 1321
intro 1321
mp 1182 1321 3710
mp 132 1321 1321
intro 3712
dne 3713
intro 3714
mp 1183 3711 3715
intro 3716
mp 1186 3709 3717
intro 3718
mp 3708 1321 3719
intro 3720
gen 3721
mp 218 3700 3722
intro 3723
dne 3724
mp 1189 1321 3725
intro 3726
= 3373 5
imp 219 3728
= 0 0
imp 123 3730
imp 3731 89
imp 3729 3732
imp 3733 89
spec 1187 0 1321
= 3375 1
spec 229 1 1321
spec 228 5 3737
mp 219 3738 1321
mp 123 3739 1321
subst 3736 1 5 3740 3379
intro 3741
mp 3729 1321 3742
intro 2563
mp 3731 3743 3744
intro 3745
mp 3734 3735 3746
intro 3747
mp 1189 1321 3748
intro 3749
mp 215 3727 3750
intro 3751
dne 3752
gen 3753
gen 3754
mp 1191 3691 3755
intro 3756
= 184 17
imp 3758 89
all 3759
imp 3760 89
spec 196 5 1321
+ 1172 1
= 3763 17
imp 3764 89
all 3765
imp 3766 89
= 629 1111
imp 3768 89
all 3769
imp 3770 89
+ 1111 1
= 3772 5
imp 3773 89
all 3774
imp 3775 89
imp 3776 1478
imp 3771 3777
= 247 17
imp 3779 89
all 3780
imp 3781 89
imp 123 3365
imp 3782 3783
all 3784
spec 140 6 1321
spec 3785 42 3786
spec 3778 5 3787
mp 1176 3788 1321
imp 201 3776
imp 495 3790
+ 127 1020
= 3792 2596
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
+ 17 475
+ 3800 1
= 3801 5
imp 3802 89
all 3803
imp 3804 89
imp 201 3805
imp 3799 3806
all 3807
spec 1170 17 1321
spec 3808 1 3809
spec 3791 5 3810
= 991 2425
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 502 3818
+ 17 1020
= 3820 2453
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3799 3827
all 3828
spec 531 17 1321
spec 3829 5 3830
spec 3819 1 3831
mp 519 3832 1321
mp 528 3811 3833
imp 3692 344
spec 607 5 1321
spec 3835 1 3836
mp 215 3837 1321
mp 390 3834 3838
mp 3767 3789 3839
mp 3761 3762 3840
intro 3841
dne 3842
intro 3843
intro 3844
gen 3845
gen 3846
gen 3847
mp 1181 3757 3848
intro 3849
= 25 183
imp 3851 89
all 3852
imp 3853 89
= 128 322
imp 3855 89
all 3856
imp 3857 89
imp 1478 136
imp 3858 3859
= 143 17
imp 3861 89
all 3862
imp 3863 89
imp 123 3312
imp 3864 3865
all 3866
spec 140 5 1321
spec 3867 6 3868
spec 3860 1 3869
spec 117 5 1321
mp 3854 3870 3871
mp 201 3872 1321
+ 2640 1
= 3874 17
imp 3875 89
all 3876
imp 3877 89
= 174 17
imp 3879 89
all 3880
imp 3881 89
= 3874 150
imp 3883 89
all 3884
imp 3885 89
= 3580 148
imp 3887 89
all 3888
imp 3889 89
= 149 5
imp 3891 89
all 3892
imp 3893 89
= 3580 5
imp 3895 89
all 3896
imp 3897 89
imp 3894 3898
imp 3890 3899
= 1891 17
imp 3901 89
all 3902
imp 3903 89
imp 123 3592
imp 3904 3905
all 3906
spec 140 1113 1321
spec 3907 25 3908
spec 3900 5 3909
= 128 127
imp 3911 89
all 3912
imp 3913 89
= 143 142
imp 3915 89
all 3916
imp 3917 89
imp 1607 89
all 3919
imp 3920 89
+ 142 5
= 3580 3922
imp 3923 89
all 3924
imp 3925 89
imp 3921 3926
imp 3918 3927
= 1217 475
imp 3929 89
all 3930
imp 3931 89
+ 475 17
+ 3933 1
= 3934 1337
imp 3935 89
all 3936
imp 3937 89
imp 123 3938
imp 3932 3939
all 3940
= 1203 127
imp 3942 89
all 3943
imp 3944 89
= 1450 150
imp 3946 89
all 3947
imp 3948 89
imp 123 3949
imp 3945 3950
all 3951
all 3952
spec 159 17 1321
spec 3953 17 3954
spec 3941 127 3955
spec 3928 1 3956
spec 107 17 1321
mp 3914 3957 3958
= 478 5
imp 3960 89
all 3961
imp 3962 89
imp 207 3921
imp 3963 3964
spec 294 127 1321
spec 3965 1 3966
+ 148 478
= 477 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 3071
imp 3071 3975
imp 3977 89
imp 3976 3978
+ 475 1020
+ 3933 2452
= 3980 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 3963
imp 3963 3988
imp 3990 89
imp 3989 3991
imp 3992 89
+ 936 2488
= 2615 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
= 2452 5
imp 4002 89
all 4003
imp 4004 89
imp 4001 4005
imp 4005 4001
imp 4007 89
imp 4006 4008
imp 4009 89
all 4010
spec 1146 127 1321
spec 4011 17 4012
spec 3993 1 4013
mp 3976 1321 1321
intro 4015
intro 4016
mp 3979 4014 4017
intro 4018
dne 4019
= 3980 2596
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
= 1 150
refl 25
law 4029
subst 4028 25 5 1321 4030
subst 4027 5 25 4031 1321
mp 3975 4020 4032
mp 3071 3967 4033
mp 207 4034 1321
mp 3312 3959 4035
mp 3886 3910 4036
= 150 1
imp 4038 3894
spec 125 25 1321
spec 4039 5 4040
mp 120 4041 1321
mp 3882 4037 4042
intro 4043
= 629 17
imp 4045 89
all 4046
imp 4047 89
= 127 1
imp 4049 89
imp 3365 4050
spec 204 17 1321
spec 4051 5 4052
mp 4048 4053 1321
+ 17 0
= 1914 1
= 1914 128
subst 1757 1 0 1321 1780
refl 4055
law 4059
subst 4057 0 1 4058 4060
subst 4056 25 5 1321 4061
= 1 1914
add0 17
law 4064
subst 4063 4055 17 4065 4060
subst 4049 4055 5 4062 4066
mp 37 4054 4067
intro 4068
mp 207 4044 4069
mp 3878 1321 4070
intro 4071
gen 4072
mp 122 3873 4073
intro 4074
dne 4075
intro 4076
intro 4077
gen 4078
gen 4079
gen 4080
mp 1171 3850 4081
intro 4082
= 17 521
imp 4084 89
all 4085
imp 4086 89
= 127 2425
imp 4088 89
all 4089
imp 4090 89
spec 4089 1 1321
= 148 143
= 1 476
refl 511
law 4095
subst 4094 511 5 1321 4096
refl 150
law 4098
subst 4093 5 511 4097 4099
= 1 148
subst 4101 150 17 1321 4099
subst 4049 150 521 4100 4102
mp 4084 4092 4103
intro 4104
mp 4091 1321 4105
intro 4106
gen 4107
mp 3070 4033 4108
intro 4109
dne 4110
mp 4087 1321 4111
intro 4112
gen 4113
mp 122 1321 4114
intro 4115
dne 4116
intro 4117
mp 1153 1321 4118
subst 385 5 1148 1321 3082
= 511 509
imp 4121 89
all 4122
imp 4123 89
+ 142 1018
+ 4125 478
= 477 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 4124
imp 4124 4133
imp 4135 89
imp 4134 4136
spec 3993 366 4013
mp 4135 1321 1321
intro 4139
intro 4140
mp 4137 4138 4141
intro 4142
dne 4143
= 366 366
spec 4122 1 1321
mp 4145 4146 3100
intro 4147
mp 4124 4144 4148
subst 4027 1148 5 4120 4149
mp 486 1321 4150
intro 4151
gen 4152
mp 1151 1321 4153
intro 4154
dne 4155
intro 4156
mp 1154 4119 4157
intro 4158
intro 4159
gen 4160
gen 4161
gen 4162
mp 1161 4083 4163
intro 4164
+ 0 511
= 520 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
+ 0 478
= 991 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 3071
spec 473 17 1321
spec 4182 1 4183
+ 936 509
+ 1914 511
= 4185 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
+ 1113 476
+ 4055 478
= 4194 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 487 4174
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4202 4209
+ 1111 1020
+ 1113 2452
= 4211 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
+ 142 1020
= 4220 2453
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4219 4227
all 4228
+ 1111 998
+ 1113 2488
= 4230 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
+ 142 998
= 4239 2489
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4238 4246
all 4247
all 4248
spec 1125 17 1321
spec 4249 1 4250
spec 4229 0 4251
spec 4210 5 4252
+ 1325 476
= 4254 488
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
= 1 4055
add0 5
law 4263
refl 3375
law 4265
subst 4262 3375 5 4264 4266
refl 8
law 4268
spec 3819 8 3831
mp 1139 4270 1321
subst 3818 8 8 4269 4271
subst 4261 5 3375 4267 4272
mp 4193 4253 4273
mp 4173 4184 4274
intro 4275
mp 1140 1321 4276
= 4185 521
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
+ 1325 478
= 991 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4261 4292
spec 3829 8 3830
spec 4293 5 4294
+ 1916 478
= 991 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4209 4202
imp 4227 4219
all 4305
imp 4246 4238
all 4307
all 4308
spec 1130 17 1321
spec 4309 1 4310
spec 4306 0 4311
spec 4304 5 4312
imp 3071 4181
spec 544 17 1321
spec 4314 1 4315
mp 452 4316 1321
mp 4173 4313 4317
subst 4303 8 8 4269 4318
subst 4261 3375 5 4264 4319
mp 4284 4295 4320
intro 4321
mp 1141 4277 4322
intro 4323
gen 4324
gen 4325
gen 4326
mp 1147 4165 4327
intro 4328
+ 1829 1020
+ 2640 2452
= 4330 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
+ 1832 998
+ 1232 2488
= 4339 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
+ 1829 1089
= 4348 4331
imp 4349 89
all 4350
imp 4351 89
spec 4345 5 1321
spec 4350 1 1321
= 4348 1
+ 17 477
+ 475 1089
+ 127 4357
= 4358 1
+ 17 479
+ 127 4220
= 4361 1
+ 1309 1113
+ 2640 1020
= 1 4364
= 4364 1
+ 1113 1309
+ 2640 1308
= 4368 1
+ 1309 127
+ 17 4370
+ 1308 1
+ 127 4372
+ 1308 128
= 4373 4374
+ 142 8
+ 5 143
= 4376 4377
all 4378
spec 34 17 1321
spec 4379 1309 4380
spec 4375 127 4381
+ 127 1309
+ 17 4383
+ 142 1308
+ 127 4385
= 4386 128
spec 1908 1309 1909
refl 4384
law 4389
subst 4387 4383 4370 4388 4390
+ 127 143
= 3874 4392
+ 3922 1
= 4394 4376
all 4395
spec 23 17 1321
spec 4396 127 4397
spec 4393 1309 4398
subst 4369 4384 4371 4391 4399
subst 4369 4371 4363 4382 4400
= 4364 3874
spec 2997 1 2998
refl 1114
law 4404
subst 4402 478 1309 4403 4405
subst 4366 4367 4363 4401 4406
subst 4365 1114 4363 4407 4405
= 4361 128
= 4220 1
= 4220 143
refl 479
law 4412
subst 4411 478 1309 4403 4413
subst 4410 4383 4370 4388 4414
refl 4360
law 4416
subst 4409 479 4370 4415 4417
subst 4362 4371 4363 4382 4418
subst 4362 4363 1114 4408 4419
= 4358 128
refl 4356
law 4422
subst 4421 477 479 1321 4423
subst 4359 4360 1114 4420 4424
+ 1289 1111
= 1 4358
+ 1289 142
+ 17 4428
+ 127 2981
+ 2964 128
= 4430 4431
spec 4379 1289 4380
spec 4432 142 4433
= 4357 1
+ 142 1289
= 1217 2024
spec 15 142 1321
spec 4437 1289 4438
= 4357 1217
refl 477
law 4441
subst 4440 476 1289 2999 4442
subst 4435 4436 4428 4439 4443
subst 4421 477 4428 4444 4423
subst 4359 4429 4426 4434 4445
subst 4427 4356 4426 4446 4423
+ 1111 1289
+ 1829 2964
= 4449 1
+ 17 4436
+ 475 2964
+ 127 4452
= 4453 128
refl 4451
law 4455
subst 4454 4436 4428 4439 4456
+ 1829 1
+ 127 1217
= 4458 4459
spec 4396 142 4397
spec 4460 1289 4461
subst 4450 4451 4429 4457 4462
subst 4450 4429 4426 4434 4463
= 4348 4458
refl 1112
law 4466
subst 4465 476 1289 2999 4467
subst 4355 4448 4426 4464 4468
subst 4355 4426 4356 4447 4469
subst 4355 4356 1114 4425 4470
mp 1115 4354 4471
intro 4472
mp 4352 4353 4473
intro 4474
mp 4347 1321 4475
intro 4476
gen 4477
mp 482 1321 4478
intro 4479
dne 4480
mp 4338 1321 4481
intro 4482
gen 4483
mp 485 1321 4484
intro 4485
dne 4486
intro 4487
gen 4488
gen 4489
gen 4490
gen 4491
mp 1131 4329 4492
intro 4493
+ 142 2452
= 3980 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
+ 765 998
+ 475 2488
= 4503 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
= 4357 4495
imp 4512 89
all 4513
imp 4514 89
spec 4509 5 1321
spec 4513 1 1321
= 4356 4360
+ 1 4357
+ 1 4220
= 4519 4520
= 4357 4220
imp 4521 4522
+ 765 993
+ 1 4524
= 4525 13
= 4524 5
imp 4526 4527
all 4528
spec 46 477 1321
spec 4529 479 4530
spec 4523 17 4531
= 1 4361
subst 4533 4360 4363 4419 4417
subst 4366 4363 4360 4534 4407
subst 4355 1114 4360 4535 1321
= 1 4348
subst 4537 1112 4426 4469 4467
subst 4359 4426 1112 4538 4446
subst 4359 1112 4360 4536 4539
mp 4518 4532 4540
mp 480 4517 4541
intro 4542
mp 4515 4516 4543
intro 4544
mp 4511 1321 4545
intro 4546
gen 4547
mp 1117 1321 4548
intro 4549
dne 4550
mp 4502 1321 4551
intro 4552
gen 4553
mp 1120 1321 4554
intro 4555
dne 4556
intro 4557
gen 4558
gen 4559
gen 4560
gen 4561
mp 1126 4494 4562
intro 4563
= 2451 4495
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 643 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
+ 475 2452
= 2451 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
all 2497
imp 4588 89
imp 1215 4589
imp 1696 4590
imp 1496 419
all 4592
imp 4593 89
imp 304 4594
imp 4595 89
imp 4596 89
imp 1334 4597
imp 4598 89
+ 2519 509
= 4600 521
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 268 4610
imp 4599 4611
all 4612
spec 1059 142 1321
spec 4613 127 4614
spec 4591 17 4615
mp 778 4616 1321
mp 693 4617 1321
= 2487 4504
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 2486 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
= 1 2096
imp 1192 4632
+ 2452 5
= 4634 789
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 2486 4639
imp 4640 89
imp 1199 4641
imp 4642 89
imp 4633 4643
imp 4644 89
imp 4645 89
all 4646
= 1 789
imp 384 4648
* 127 142
= 391 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 390 4655
imp 4656 89
imp 268 4657
imp 4658 89
imp 4649 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
spec 406 64 1321
spec 4664 142 4665
= 7 983
imp 4667 89
all 4668
imp 4669 89
+ 2519 3324
+ 765 987
= 4671 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4670 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
spec 4683 1 1321
mp 4642 1321 1321
intro 4687
intro 4688
mp 4644 1321 4689
intro 4690
dne 4691
mp 1199 4692 1321
mp 2486 1321 1321
intro 4694
intro 4695
mp 4640 4693 4696
intro 4697
dne 4698
mp 2486 1321 4699
* 980 4650
+ 4701 998
= 4702 4504
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
+ 4701 2488
= 2487 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
* 1519 127
+ 4718 3324
* 142 475
* 1519 4720
+ 4721 987
= 4719 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
+ 4721 3324
+ 17 987
= 4730 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
= 4719 4731
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4738 4745
imp 4729 4746
* 2791 142
* 1519 5
+ 4748 4749
* 1519 1
+ 127 4751
= 4750 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
+ 127 4749
+ 17 4751
= 4760 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
= 4750 4761
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4768 4775
imp 4759 4776
all 4777
* 765 2096
* 2791 5
+ 142 4780
* 2791 1
+ 127 4782
= 4781 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
+ 127 4780
+ 17 4782
= 4791 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
= 4781 4792
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4799 4806
imp 4790 4807
all 4808
all 4809
spec 507 475 1321
spec 4810 2452 4811
spec 4778 4779 4812
spec 4747 127 4813
+ 17 998
+ 4650 2488
= 4815 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
+ 127 3324
+ 4720 987
= 4824 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
+ 789 3324
* 17 4720
+ 4834 987
= 4833 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4832 4842
+ 142 4749
= 4844 4752
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
+ 784 4749
+ 789 4751
= 4852 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4851 4860
all 4861
+ 784 4780
+ 789 4782
= 4863 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4790 4871
all 4872
all 4873
spec 1073 475 1321
spec 4874 1 4875
spec 4862 2096 4876
spec 4843 765 4877
imp 2705 4648
+ 2488 5
= 4880 4650
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4670 4885
imp 4886 89
imp 1702 4887
imp 4888 89
imp 4879 4889
imp 4890 89
+ 17 3324
= 4892 4825
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4891 4899
= 1 4650
imp 384 4901
= 391 4720
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 390 4907
imp 4908 89
imp 268 4909
imp 4910 89
imp 4902 4911
imp 4912 89
* 475 765
+ 4914 366
= 463 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4913 4922
all 4923
spec 685 2096 1321
spec 4924 475 4925
spec 4900 1 4926
mp 4645 4927 1321
mp 4823 4878 4928
mp 4717 4814 4929
* 983 475
+ 4931 987
= 4892 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
* 1020 17
* 1532 127
= 4941 1
* 5 2964
* 983 789
= 1 4944
= 4944 1
* 5 1089
* 17 993
= 4948 70
= 2488 1504
spec 66 765 1321
spec 4950 17 4951
refl 4947
law 4953
subst 4949 1089 2964 4952 4954
* 1308 17
* 17 983
* 4957 1
* 17 2488
= 4958 4959
* 163 1
* 127 59
= 4961 4962
all 4963
spec 86 5 1321
spec 4964 765 4965
spec 4960 17 4966
= 4941 873
spec 4950 5 4951
refl 4940
law 4970
subst 4968 1020 1308 4969 4971
= 1 4941
* 1532 1
* 983 70
= 4974 4975
* 3324 1
* 980 59
= 4977 4978
all 4979
spec 86 765 1321
spec 4980 5 4981
spec 4976 17 4982
subst 4973 4940 4779 4983 4971
subst 4946 4940 4956 4972 4984
subst 4946 4956 4947 4967 4985
subst 4946 4947 4943 4955 4986
refl 4779
law 4988
subst 4945 4779 4943 4987 4989
* 4957 127
= 4991 1
subst 4992 4947 4943 4955 4967
subst 4942 4956 4943 4993 4972
subst 4942 4943 4779 4990 4994
+ 1625 998
+ 765 2488
= 4996 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
* 1519 142
+ 5005 3324
+ 983 987
= 5006 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
* 5005 17
+ 5015 3324
+ 1532 987
= 5016 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5014 5024
* 2791 475
+ 5026 4749
= 5027 4752
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
* 5026 17
+ 5035 4749
+ 578 4751
= 5036 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5034 5044
all 5045
+ 161 4780
+ 578 4782
= 5047 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 4790 5055
all 5056
all 5057
spec 1087 475 1321
spec 5058 1020 5059
spec 5046 142 5060
spec 5025 17 5061
mp 5004 5062 1321
subst 4939 4940 4779 4995 5063
subst 4738 161 127 1321 5064
mp 4709 4930 5065
mp 4625 4700 5066
intro 5067
mp 4628 4686 5068
intro 5069
mp 4685 1321 5070
intro 5071
gen 5072
mp 4647 4666 5073
intro 5074
dne 5075
mp 4631 1321 5076
intro 5077
gen 5078
mp 4587 4618 5079
intro 5080
dne 5081
mp 4577 1321 5082
intro 5083
gen 5084
mp 290 1321 5085
intro 5086
dne 5087
intro 5088
intro 5089
intro 5090
gen 5091
gen 5092
gen 5093
gen 5094
mp 1110 4564 5095
intro 5096
+ 995 1020
+ 634 2452
= 5098 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
* 765 142
+ 5107 998
+ 1361 2488
= 5108 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
* 765 578
+ 995 5117
= 5118 5099
imp 5119 89
all 5120
imp 5121 89
spec 5114 69 1321
* 475 69
+ 161 5124
* 475 70
+ 578 5126
= 5125 5127
spec 5120 70 1321
= 5118 1
* 477 17
* 4357 127
= 5132 1
* 479 17
* 4220 127
= 5135 1
* 1 779
+ 5137 789
* 765 163
+ 634 5139
= 1 5140
= 5140 1
+ 789 5137
+ 4650 1
+ 1 4650
= 5144 5145
spec 15 789 1321
spec 5146 5137 5147
+ 789 5126
+ 4650 5139
= 5150 5144
= 5139 1
* 475 858
* 765 857
= 5154 1
* 1 1018
* 5 1017
= 5157 59
spec 2997 17 2998
refl 5156
law 5160
subst 5158 1018 779 5159 5161
* 1309 17
* 1308 1
* 5 2452
= 5164 5165
spec 86 1 1321
spec 85 475 5167
spec 5166 17 5168
* 478 17
* 1020 127
= 5171 873
refl 5170
law 5173
subst 5172 478 1309 4403 5174
= 1 5171
* 1020 1
* 765 59
= 5177 5178
* 998 1
* 983 59
= 5180 5181
all 5182
spec 86 475 1321
spec 5183 1 5184
spec 5179 17 5185
subst 5176 5170 5153 5186 5174
subst 5155 5170 5163 5175 5187
subst 5155 5163 5156 5169 5188
subst 5155 5156 5137 5162 5189
= 5139 2452
refl 5126
law 5192
subst 5191 70 858 3175 5193
subst 5152 5153 5137 5190 5194
refl 5149
law 5196
subst 5151 5126 5137 5195 5197
+ 1 5139
= 5140 5199
spec 3096 17 3097
refl 5127
law 5202
subst 5200 578 789 5201 5203
subst 5142 5149 5143 5198 5204
subst 5142 5143 5138 5148 5205
subst 5141 5127 5138 5206 5203
* 4370 17
+ 1308 142
* 5209 127
= 5210 1
+ 5163 578
* 1308 127
+ 5213 634
= 5214 1
+ 5137 578
* 127 765
* 5 5217
+ 5218 634
+ 5218 1
= 5219 5220
refl 5216
law 5222
subst 5221 578 789 5201 5223
+ 1 634
= 5214 5225
= 5213 1
subst 5227 5156 5137 5162 5169
refl 5212
law 5229
subst 5226 5163 5137 5228 5230
subst 5215 5216 5138 5224 5231
* 5209 1
+ 5164 511
= 5233 5234
+ 4957 5
* 5236 1
+ 4958 59
= 5237 5238
all 5239
spec 80 1309 1321
spec 5240 127 5241
spec 5235 17 5242
subst 5211 5212 5138 5232 5243
= 5135 873
refl 5134
law 5246
subst 5245 479 4370 4415 5247
subst 5136 5208 5138 5244 5248
subst 5136 5138 5127 5207 5249
= 5132 873
refl 5131
law 5252
subst 5251 477 479 1321 5253
subst 5133 5134 5127 5250 5254
* 5 779
+ 5256 784
= 1 5132
* 4428 17
+ 2964 475
* 5260 127
= 5261 1
* 1289 17
+ 5263 161
* 2964 127
+ 5265 995
= 5266 1
+ 5256 161
* 17 5217
+ 5269 995
+ 5269 1
= 5270 5271
spec 2989 17 2990
refl 5268
law 5274
subst 5272 161 784 5273 5275
= 5266 996
= 5265 1
* 5 1018
* 17 1017
= 5280 70
refl 5279
law 5282
subst 5281 1018 779 5159 5283
* 2964 1
* 17 2452
= 5285 5286
spec 4964 475 4965
spec 5287 17 5288
subst 5278 5279 5256 5284 5289
refl 5264
law 5291
subst 5277 5263 5256 5290 5292
subst 5267 5268 5257 5276 5293
* 5260 1
+ 5285 478
= 5295 5296
* 127 983
+ 5298 5
* 5299 1
* 5298 1
+ 5301 59
= 5300 5302
all 5303
spec 80 1289 1321
spec 5304 142 5305
spec 5297 17 5306
subst 5262 5264 5257 5294 5307
subst 5251 477 4428 4444 5253
subst 5133 5259 5257 5308 5309
subst 5258 5131 5257 5310 5253
+ 784 5256
* 127 475
+ 5313 1
+ 1 5313
= 5314 5315
spec 15 784 1321
spec 5316 5256 5317
+ 784 5124
+ 5313 5117
= 5320 5314
= 5117 1
* 475 2096
* 765 789
= 5324 1
* 476 17
* 1089 127
= 5327 873
refl 5326
law 5329
subst 5328 476 1289 2999 5330
= 1 5327
* 1089 1
* 765 70
= 5333 5334
spec 5183 5 5184
spec 5335 17 5336
subst 5332 5326 5323 5337 5330
subst 5325 5326 5263 5331 5338
subst 5325 5263 5279 5289 5339
subst 5325 5279 5256 5284 5340
= 5117 2452
spec 3173 5 3174
refl 5124
law 5344
subst 5342 69 2096 5343 5345
subst 5322 5323 5256 5341 5346
refl 5319
law 5348
subst 5321 5124 5256 5347 5349
+ 1 5117
= 5118 5351
refl 5125
law 5353
subst 5352 161 784 5273 5354
subst 5130 5319 5312 5350 5355
subst 5130 5312 5257 5318 5356
subst 5130 5257 5131 5311 5357
subst 5130 5131 5127 5255 5358
mp 5128 5129 5359
intro 5360
mp 5122 5123 5361
intro 5362
mp 5116 1321 5363
intro 5364
gen 5365
mp 482 1321 5366
intro 5367
dne 5368
mp 5106 1321 5369
intro 5370
gen 5371
mp 485 1321 5372
intro 5373
dne 5374
intro 5375
gen 5376
gen 5377
gen 5378
gen 5379
mp 1088 5097 5380
intro 5381
+ 5313 1020
+ 4650 2452
= 5383 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
* 142 765
+ 5392 998
+ 4720 2488
= 5393 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
= 5320 5384
imp 5402 89
all 5403
imp 5404 89
spec 5399 69 1321
= 5319 5149
spec 5403 70 1321
= 5320 1
* 17 477
* 127 4357
= 5411 1
* 17 479
* 127 4220
= 5414 1
= 1 5150
= 5150 1
subst 5417 5143 5138 5148 5198
subst 5416 5149 5138 5418 5197
* 17 4370
* 127 5209
= 5421 1
* 17 1309
+ 5423 789
* 127 1308
+ 5425 4650
= 5426 5145
= 5425 1
* 858 475
* 857 1
* 5 366
= 5430 5431
spec 85 17 5167
spec 5432 475 5433
* 70 475
* 163 765
= 5436 1479
refl 5435
law 5438
subst 5437 70 858 3175 5439
= 1 5436
* 509 1
* 142 59
= 5442 5443
all 5444
spec 86 17 1321
spec 5445 1 5446
spec 4963 475 5447
subst 5441 5435 5423 5448 5439
subst 5428 5435 5429 5440 5449
subst 5428 5429 5137 5434 5450
refl 5424
law 5452
subst 5427 5423 5137 5451 5453
* 127 4372
+ 5425 366
= 5455 5456
* 142 8
+ 509 511
= 5458 5459
all 5460
spec 74 17 1321
spec 5461 1309 5462
spec 5457 127 5463
subst 5422 5424 5138 5454 5464
= 5414 366
refl 5413
law 5467
subst 5466 479 4370 4415 5468
subst 5415 5420 5138 5465 5469
subst 5415 5138 5149 5419 5470
= 5411 366
refl 5410
law 5473
subst 5472 477 479 1321 5474
subst 5412 5413 5149 5471 5475
= 1 5411
* 17 4428
* 127 5260
= 5479 1
* 17 1289
+ 5481 784
* 127 2964
+ 5483 5313
= 5484 5315
= 5483 1
* 2096 475
* 789 1
* 17 366
= 5488 5489
spec 4964 17 4965
spec 5490 475 5491
* 69 475
* 578 765
= 5494 1479
refl 5493
law 5496
subst 5495 69 2096 5343 5497
= 1 5494
* 127 70
= 742 5500
spec 5445 5 5446
spec 5501 475 5502
subst 5499 5493 5481 5503 5497
subst 5486 5493 5487 5498 5504
subst 5486 5487 5256 5492 5505
refl 5482
law 5507
subst 5485 5481 5256 5506 5508
* 127 2981
+ 5483 366
= 5510 5511
spec 5461 1289 5462
spec 5512 142 5513
subst 5480 5482 5257 5509 5514
subst 5472 477 4428 4444 5474
subst 5412 5478 5257 5515 5516
subst 5477 5410 5257 5517 5474
subst 5409 5312 5257 5318 5350
subst 5409 5257 5410 5518 5519
subst 5409 5410 5149 5476 5520
mp 5407 5408 5521
intro 5522
mp 5405 5406 5523
intro 5524
mp 5401 1321 5525
intro 5526
gen 5527
mp 482 1321 5528
intro 5529
dne 5530
mp 5391 1321 5531
intro 5532
gen 5533
mp 485 1321 5534
intro 5535
dne 5536
intro 5537
gen 5538
gen 5539
gen 5540
gen 5541
mp 1074 5382 5542
intro 5543
+ 993 1089
+ 998 2452
+ 5546 142
= 5545 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 717 5560
+ 1625 1018
+ 3324 478
+ 5563 142
= 5562 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 2412 5577
all 5578
spec 1043 17 1321
spec 5579 5 5580
spec 5561 1 5581
mp 427 5582 1321
all 2433
imp 5584 89
imp 4587 89
= 2487 4997
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
= 4671 5007
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
= 765 208
imp 5607 89
all 5608
spec 315 475 1321
mp 1199 5610 1321
* 2791 17
+ 5612 4749
+ 980 4751
= 5613 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
+ 765 784
* 1519 5625
+ 5626 3324
= 5627 5007
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
+ 142 858
spec 5622 5635 1321
+ 475 857
* 980 5637
+ 5638 3248
= 5639 4997
imp 5640 89
all 5641
imp 5642 89
spec 5632 127 1321
* 983 5635
+ 5645 1017
+ 1532 5
* 765 5647
+ 475 5648
= 5646 5649
spec 5641 5647 1321
= 5639 1
+ 3248 1017
* 2488 17
+ 5653 5654
+ 981 3248
* 3324 127
+ 5656 5657
= 5658 1
+ 2451 475
+ 5660 5654
+ 1625 858
+ 5662 765
+ 5663 5657
+ 1625 17
* 1 5665
+ 765 5666
= 5664 5667
= 1 983
refl 765
law 5670
subst 5669 765 208 1321 5671
* 6 17
+ 1625 5673
+ 5674 765
+ 5675 5657
= 5676 1
* 1 4957
+ 4957 475
+ 5 5679
+ 5678 5680
+ 64 5681
* 208 5647
+ 475 5683
* 6 5665
+ 765 5685
= 1 5686
= 5686 1
+ 5 4957
+ 5678 5689
+ 64 5690
+ 475 5691
* 127 980
* 5 5693
+ 17 5693
+ 5694 5695
+ 2096 5696
+ 765 5697
= 5698 1
+ 475 5690
+ 64 5700
+ 765 5696
+ 2096 5702
= 5703 2124
= 5702 1
+ 475 5689
+ 5678 5706
+ 765 5695
+ 5694 5708
+ 5694 1
= 5709 5710
= 5708 1
+ 475 4957
+ 5 5713
+ 765 5693
+ 17 5715
= 5716 25
spec 1871 4957 1872
refl 5714
law 5719
subst 5717 5713 5679 5718 5720
+ 765 25
+ 17 1203
= 5722 5723
spec 1883 5 1884
spec 5724 4957 5725
subst 5712 5714 5680 5721 5726
refl 5707
law 5728
subst 5711 5706 5680 5727 5729
+ 765 5710
+ 5694 1203
= 5731 5732
spec 1883 5678 1884
spec 5733 5689 5734
subst 5705 5707 5681 5730 5735
refl 5701
law 5737
subst 5704 5700 5681 5736 5738
+ 765 2124
+ 2096 1203
= 5740 5741
spec 1883 64 1884
spec 5742 5690 5743
subst 5699 5701 5682 5739 5744
= 5686 1203
= 5685 1
* 264 5689
* 1200 5695
= 5749 1
+ 64 5678
+ 5689 5751
+ 2096 5694
+ 5695 5753
= 5754 1
+ 5678 4957
+ 64 5756
+ 5 5757
+ 5694 5693
+ 2096 5759
+ 17 5760
= 5761 1
+ 5 5756
+ 64 5763
+ 17 5759
+ 2096 5765
= 5766 2124
+ 17 5710
+ 5694 25
= 5768 5769
spec 2360 5678 2361
spec 5770 4957 5771
refl 5764
law 5773
subst 5767 5763 5690 5772 5774
+ 17 2124
= 5776 2147
spec 2360 64 2361
spec 5777 5756 5778
subst 5762 5764 5691 5775 5779
+ 4957 5751
+ 5 5781
+ 5693 5753
+ 17 5783
= 5784 25
= 5783 1
+ 4957 5678
+ 64 5787
+ 5693 5694
+ 2096 5789
= 5790 2124
+ 5693 1
+ 1 5693
= 5792 5793
spec 15 4957 1321
spec 5794 5678 5795
refl 5788
law 5797
subst 5791 5787 5756 5796 5798
+ 5693 2124
+ 2096 5792
= 5800 5801
* 142 1519
+ 5803 8
+ 5803 1
+ 5 5805
= 5804 5806
all 5807
spec 34 4957 1321
spec 5808 64 5809
spec 5802 5678 5810
subst 5786 5788 5757 5799 5811
refl 5782
law 5813
subst 5785 5781 5757 5812 5814
+ 5695 1
+ 17 5792
= 5816 5817
= 174 2357
all 5819
spec 23 5 1321
spec 5820 4957 5821
spec 5818 5751 5822
subst 5755 5782 5758 5815 5823
subst 5755 5758 5691 5780 5824
* 51 5689
* 1 5689
+ 5826 5827
* 51 5695
* 5 5695
+ 5829 5830
= 5831 1
+ 5689 5827
+ 5695 5830
= 5834 5816
* 5 25
+ 2096 59
= 5836 5837
spec 74 1 1321
spec 73 5 5839
spec 5838 4957 5840
refl 5833
law 5842
subst 5835 5827 5751 5841 5843
+ 1 5830
= 5831 5845
= 5829 1
* 51 4957
+ 2240 5848
* 51 17
* 51 5693
+ 5850 5851
= 5852 1
+ 5 5848
+ 17 5851
= 5855 25
spec 56 4957 1321
refl 5854
law 5858
subst 5856 5848 4957 5857 5859
+ 1 5851
= 5852 5861
spec 56 5 1321
refl 5849
law 5864
subst 5862 2240 5 5863 5865
subst 5853 5854 5689 5860 5866
* 51 25
+ 5850 55
= 5868 5869
spec 2261 5 2262
spec 5870 4957 5871
subst 5847 5849 5689 5867 5872
refl 5828
law 5874
subst 5846 5826 5689 5873 5875
subst 5832 5833 5752 5844 5876
spec 2275 1 2276
spec 2274 5689 5878
subst 5750 5828 5752 5877 5879
subst 5750 5752 5691 5825 5880
* 264 5647
* 1200 5665
= 5883 2272
= 5665 1
spec 5794 5 5795
= 5665 42
* 1 980
= 987 5888
spec 66 983 1321
spec 5889 17 5890
refl 5647
law 5892
subst 5887 1532 4957 5891 5893
subst 5885 5236 5689 5886 5894
refl 5882
law 5896
subst 5884 5647 5689 5895 5897
= 5685 5666
refl 5683
law 5900
subst 5899 208 264 3389 5901
subst 5747 5882 5748 5898 5902
subst 5747 5748 5691 5881 5903
refl 5684
law 5905
subst 5746 5683 5691 5904 5906
subst 5688 5692 5682 5745 5907
subst 5687 5684 5682 5908 5906
+ 64 5680
+ 5910 5678
+ 5693 765
+ 17 5912
+ 2096 5913
+ 5914 5694
= 5915 1
+ 5680 5678
+ 64 5917
+ 5913 5694
+ 2096 5919
= 5920 2124
= 5919 1
+ 5678 5679
+ 5 5923
spec 5770 5679 5771
+ 5679 5678
+ 5 5926
+ 5912 5694
+ 17 5928
= 5929 25
= 5928 1
+ 5678 475
+ 4957 5932
+ 5693 5710
+ 5694 5792
= 5934 5935
spec 5808 5678 5809
spec 5936 475 5937
+ 475 5678
+ 4957 5939
+ 765 5694
+ 5693 5941
= 5942 5792
spec 1871 5678 1872
refl 5940
law 5945
subst 5943 5939 5932 5944 5946
+ 5912 1
+ 5693 1203
= 5948 5949
+ 5803 5
+ 5951 1
= 5952 5804
all 5953
spec 23 4957 1321
spec 5954 475 5955
spec 5950 5678 5956
subst 5931 5940 5933 5947 5957
subst 5931 5933 5923 5938 5958
refl 5927
law 5960
subst 5930 5926 5923 5959 5961
+ 5913 1
+ 17 5948
= 5963 5964
spec 5820 5679 5821
spec 5965 5678 5966
subst 5922 5927 5924 5962 5967
subst 5922 5924 5681 5925 5968
refl 5918
law 5970
subst 5921 5917 5681 5969 5971
+ 5914 1
+ 2096 5963
= 5973 5974
spec 2152 5680 2153
spec 5975 5678 5976
subst 5916 5918 5682 5972 5977
+ 5910 5654
+ 5914 5657
= 5980 5973
= 5657 1
* 1504 17
* 1503 127
= 5984 1
* 1 1532
* 5 1625
= 5987 59
refl 5986
law 5989
subst 5988 1532 4957 5891 5990
* 1503 1
* 5 987
= 5992 5993
spec 85 983 5167
spec 5994 17 5995
subst 5985 5986 5678 5991 5996
= 5657 873
spec 5889 1 5890
refl 5654
law 6000
subst 5998 2488 1504 5999 6001
subst 5982 5983 5678 5997 6002
refl 5979
law 6004
subst 5981 5654 5678 6003 6005
+ 1 5657
= 5676 6007
* 208 5
+ 1532 6009
+ 6010 475
= 5675 1
+ 64 5689
+ 6013 475
+ 2096 5695
+ 6015 765
= 6016 1
+ 5689 475
+ 64 6018
+ 5695 765
+ 2096 6020
= 6021 2124
spec 5818 475 5822
refl 6019
law 6024
subst 6022 6018 5680 6023 6025
+ 6015 1
+ 2096 5816
= 6027 6028
spec 2152 5689 2153
spec 6029 475 6030
subst 6017 6019 5910 6026 6031
= 5675 1870
= 5674 1
+ 4957 2085
+ 5693 2097
= 6036 1
+ 64 5236
+ 5693 17
+ 2096 6039
= 6040 2124
refl 6038
law 6042
subst 6041 5236 5689 5886 6043
spec 5802 5 5810
subst 6037 6038 6013 6044 6045
+ 4957 6009
+ 5693 5673
= 6048 5792
= 5673 1
* 264 5
* 1200 17
= 6052 1
+ 2240 64
+ 5850 2096
= 6055 3474
refl 6054
law 6057
subst 6056 2240 5 5863 6058
spec 2274 5 5878
subst 6053 6054 2198 6059 6060
subst 6053 2198 2085 2199 6061
= 5673 858
refl 6009
law 6064
subst 6063 208 264 3389 6065
subst 6050 6051 2085 6062 6066
refl 6047
law 6068
subst 6049 6009 2085 6067 6069
+ 1 5673
= 5674 6071
refl 6010
law 6073
subst 6072 1532 4957 5891 6074
subst 6034 6047 6035 6070 6075
subst 6034 6035 6013 6046 6076
refl 6011
law 6078
subst 6033 6010 6013 6077 6079
subst 6012 6014 5910 6032 6080
+ 6011 5654
refl 6082
law 6083
subst 6008 6011 5910 6081 6084
subst 5677 5979 5911 6006 6085
subst 5677 5911 5682 5978 6086
subst 5677 5682 5684 5909 6087
subst 5668 208 765 5672 6088
= 5658 6007
refl 5655
law 6091
subst 6090 5653 5660 1321 6092
subst 5659 5661 5649 6089 6093
* 142 983
+ 5217 6095
+ 5678 6096
= 1 5658
+ 6096 5678
* 475 980
+ 6095 6100
+ 6101 5694
= 6102 1
+ 5678 6095
+ 5217 6104
+ 6095 5710
+ 6095 1
+ 5694 6107
= 6106 6108
+ 6100 8
+ 6100 1
+ 5 6111
= 6110 6112
all 6113
spec 34 5217 1321
spec 6114 5678 6115
spec 6109 6095 6116
+ 6095 5678
+ 5217 6118
+ 6100 5694
+ 6095 6120
= 6121 6107
+ 1 6100
= 6111 6123
spec 15 6095 1321
spec 6124 5678 6125
refl 6119
law 6127
subst 6122 6118 6104 6126 6128
+ 6101 1
+ 6095 6111
= 6130 6131
+ 6100 5
+ 6133 1
= 6134 6110
all 6135
spec 23 5217 1321
spec 6136 6095 6137
spec 6132 5678 6138
subst 6103 6119 6105 6129 6139
subst 6103 6105 6097 6117 6140
+ 6096 5654
+ 6101 5657
= 6143 6130
refl 6142
law 6145
subst 6144 5654 5678 6003 6146
= 5656 1
+ 6095 5217
spec 6124 5217 6125
+ 6095 1017
+ 6100 3248
= 6152 6111
spec 4950 127 4951
refl 6151
law 6155
subst 6153 1017 5217 6154 6156
+ 1 3248
= 5656 6158
spec 5889 142 5890
refl 5653
law 6161
subst 6159 3248 6095 6160 6162
subst 6148 6151 6149 6157 6163
subst 6148 6149 6096 6150 6164
subst 6090 5653 6096 6165 6092
subst 5659 6142 6099 6147 6166
subst 5659 6099 6097 6141 6167
subst 6098 5655 6097 6168 6092
+ 6104 5217
+ 5694 6100
+ 6171 6095
= 6172 1
+ 5678 6149
+ 6100 6095
+ 5694 6175
= 6176 5710
refl 6174
law 6178
subst 6177 6149 6096 6150 6179
+ 6171 1
+ 5694 6111
= 6181 6182
* 17 5803
+ 6184 5
+ 6185 1
+ 6184 8
= 6186 6187
all 6188
spec 23 5678 1321
spec 6189 6095 6190
spec 6183 5217 6191
subst 6173 6174 6097 6180 6192
+ 6104 1017
+ 6171 3248
= 6195 6181
refl 6194
law 6197
subst 6196 1017 5217 6154 6198
= 5639 6158
= 5638 1
+ 858 142
* 983 6202
+ 857 475
* 980 6204
= 6205 1
* 983 858
+ 6207 3248
* 980 857
+ 6209 981
= 6210 1
+ 5678 3248
+ 5694 981
= 6213 5710
refl 6212
law 6215
subst 6214 3248 6095 6160 6216
+ 1 981
= 6210 6218
= 6209 1
= 1 5657
* 4749 1
* 1519 59
= 6222 6223
all 6224
spec 86 983 1321
spec 6225 1 6226
spec 4979 17 6227
subst 6221 5654 6207 6228 6001
subst 6220 5654 5983 6002 6229
subst 6220 5983 5986 5996 6230
subst 6220 5986 5678 5991 6231
refl 6208
law 6233
subst 6219 6207 5678 6232 6234
subst 6211 6212 6104 6217 6235
+ 857 1
* 980 6237
+ 6209 987
= 6238 6239
* 1519 8
+ 4749 4751
= 6241 6242
all 6243
spec 74 983 1321
spec 6244 858 6245
spec 6240 142 6246
subst 6206 6208 6104 6236 6247
= 5638 987
spec 4437 858 4438
refl 5645
law 6251
subst 6249 5635 6202 6250 6252
subst 6201 6203 6104 6248 6253
refl 5646
law 6255
subst 6200 5645 6104 6254 6256
subst 5652 6194 6170 6199 6257
subst 5652 6170 6097 6193 6258
subst 5652 6097 5655 6169 6259
subst 5652 5655 5649 6094 6260
mp 5650 5651 6261
intro 6262
mp 5643 5644 6263
intro 6264
mp 5634 5636 6265
intro 6266
mp 5624 1321 6267
intro 6268
gen 6269
mp 5609 5611 6270
intro 6271
dne 6272
mp 5606 1321 6273
intro 6274
gen 6275
mp 1025 1321 6276
intro 6277
dne 6278
mp 5596 1321 6279
intro 6280
gen 6281
mp 1028 1321 6282
intro 6283
dne 6284
mp 5586 1321 6285
intro 6286
gen 6287
mp 1031 1321 6288
intro 6289
dne 6290
mp 5585 1321 6291
intro 6292
gen 6293
mp 1034 5583 6294
intro 6295
dne 6296
intro 6297
intro 6298
gen 6299
gen 6300
gen 6301
mp 1060 5544 6302
intro 6303
imp 3918 5561
imp 3932 5578
all 6306
= 128 765
imp 6308 89
all 6309
imp 6310 89
imp 6311 1036
all 6312
all 6313
spec 1040 17 1321
spec 6314 17 6315
spec 6307 5 6316
spec 6305 1 6317
mp 3914 6318 3958
mp 427 6319 1321
intro 6320
gen 6321
gen 6322
gen 6323
mp 1044 6304 6324
intro 6325
= 128 246
imp 6327 89
all 6328
imp 6329 89
imp 6330 1036
all 6331
all 6332
all 6333
imp 1040 6334
all 6335
= 128 0
imp 6337 89
all 6338
imp 6339 89
imp 6340 1036
all 6341
all 6342
all 6343
ind 1040
* 475 0
+ 6346 161
+ 2576 127
= 6347 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
spec 1033 0 1321
* 142 0
* 127 51
+ 6360 6361
+ 509 366
+ 6363 17
= 6362 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
spec 6356 51 1321
* 127 0
+ 6373 2202
+ 6373 70
+ 6375 5
= 6374 6376
imp 6377 89
all 6378
imp 6379 89
spec 6369 0 1321
* 17 0
+ 6382 2200
* 5 0
+ 6382 6384
+ 6385 1
= 6383 6386
spec 6378 0 1321
+ 6373 6382
+ 6389 1
= 6374 6390
imp 1685 119
imp 2450 6392
all 6393
imp 1334 965
all 6395
imp 6396 89
imp 964 6397
imp 6398 89
imp 6399 89
imp 2473 6400
imp 6401 89
imp 1334 428
all 6403
imp 6404 89
imp 414 6405
imp 6406 89
imp 6407 89
imp 769 6408
imp 6409 89
imp 6410 119
imp 6402 6411
all 6412
all 6413
spec 978 17 1321
spec 6414 5 6415
spec 6394 1 6416
spec 975 5 6417
mp 427 6418 1321
spec 299 17 1321
mp 6340 6420 1321
subst 360 17 0 6421 3155
subst 3153 0 17 6422 3157
mp 3143 6419 6423
subst 1757 1 5 6424 1780
= 6374 1
+ 6385 5
+ 6389 17
= 1 6428
= 6428 1
+ 0 5
spec 3 5 1321
= 6428 42
= 6389 1
+ 0 0
add0 0
law 6436
+ 0 6384
+ 0 6382
= 6439 2
mul0 5
law 6441
refl 6438
law 6443
subst 6440 6384 0 6442 6444
+ 1 6382
= 6389 6446
mul0 17
law 6448
refl 6385
law 6450
subst 6447 6382 0 6449 6451
subst 6434 6438 6435 6445 6452
subst 6434 6435 0 6437 6453
refl 6427
law 6455
subst 6433 6385 0 6454 6456
subst 6430 6431 5 6432 6457
subst 6429 6427 5 6458 6456
+ 0 2200
+ 0 2202
= 6461 2
refl 6460
law 6463
subst 6462 2200 5 2215 6464
+ 1 2202
= 6374 6466
refl 6383
law 6468
subst 6467 6382 0 6449 6469
subst 6426 6460 6431 6465 6470
subst 6426 6431 5 6432 6471
subst 6426 5 6427 6459 6472
subst 6391 5 1 6425 6473
mp 6387 6388 6474
intro 6475
mp 6380 6381 6476
intro 6477
mp 6371 6372 6478
intro 6479
mp 6358 6359 6480
intro 6481
intro 6482
intro 6483
gen 6484
gen 6485
gen 6486
mp 6344 6345 6487
imp 687 385
+ 511 5
= 6490 127
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 577 6495
imp 6496 89
imp 693 6497
imp 6498 89
imp 6489 6499
imp 6500 89
imp 6501 89
all 6502
imp 384 360
= 391 142
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 390 6509
imp 6510 89
imp 268 6511
imp 6512 89
imp 6504 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
spec 406 5 1321
spec 6518 17 6519
+ 5546 475
= 5545 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
+ 1625 1532
+ 3324 2488
+ 6536 765
= 6535 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
= 184 475
imp 6551 89
all 6552
imp 6553 89
imp 6554 6492
imp 6555 89
+ 995 985
+ 476 987
+ 6558 765
= 6557 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 769 418
imp 414 6572
all 6573
imp 6574 89
imp 760 6575
imp 6576 89
imp 6577 89
imp 444 6578
imp 6579 89
= 128 983
imp 6581 89
all 6582
imp 6583 89
imp 1334 304
imp 418 6585
all 6586
imp 6587 89
imp 769 6588
imp 6589 89
imp 6590 89
imp 414 6591
imp 6592 89
+ 1017 2519
+ 1020 4751
+ 6595 142
= 6594 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6593 6609
imp 6584 6610
= 143 980
imp 6612 89
all 6613
imp 6614 89
imp 549 419
all 6616
imp 6617 89
imp 304 6618
imp 6619 89
imp 6620 89
imp 418 6621
imp 6622 89
+ 993 1018
+ 998 478
+ 6625 142
= 6624 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6623 6639
imp 6615 6640
all 6641
= 128 1519
imp 6643 89
all 6644
imp 6645 89
imp 6646 1036
all 6647
all 6648
spec 6649 5 1321
spec 6642 142 6650
spec 6611 17 6651
s 765
= 184 6653
imp 6654 89
all 6655
imp 6656 89
imp 3354 136
spec 409 5 1321
spec 6658 475 6659
= 1217 6653
imp 6661 89
all 6662
imp 6663 89
= 1203 5
imp 6665 89
all 6666
imp 6667 89
imp 6668 1478
imp 2700 6669
spec 3785 142 3786
spec 6670 609 6671
mp 6554 6672 1321
mp 6664 6673 1321
mp 6657 6660 6674
mp 1612 6652 6675
imp 549 6572
all 6677
imp 6678 89
imp 760 6679
imp 6680 89
imp 6681 89
imp 764 6682
imp 6683 89
= 3980 2453
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
+ 142 2488
= 4503 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 769 6585
all 6700
imp 6701 89
imp 769 6702
imp 6703 89
imp 6704 89
imp 549 6705
imp 6706 89
imp 6707 6593
imp 6699 6708
+ 983 3324
+ 127 987
= 6710 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 1496 304
imp 1334 6719
all 6720
imp 6721 89
imp 1334 6722
imp 6723 89
imp 6724 89
imp 769 6725
imp 6726 89
imp 414 6719
all 6728
imp 6729 89
imp 1334 6730
imp 6731 89
imp 6732 89
imp 304 6733
imp 6734 89
imp 6727 6735
imp 6718 6736
all 6737
imp 1523 304
imp 418 6739
all 6740
imp 6741 89
imp 1496 6742
imp 6743 89
imp 6744 89
imp 414 6745
imp 6746 89
imp 414 6739
all 6748
imp 6749 89
imp 1496 6750
imp 6751 89
imp 6752 89
imp 304 6753
imp 6754 89
imp 6747 6755
imp 4851 6756
all 6757
all 6758
spec 571 142 1321
spec 6759 127 6760
spec 6738 5 6761
spec 6709 17 6762
= 3792 4578
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
= 4239 2616
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
= 4815 6692
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6777 6784
= 4824 4731
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
= 4892 6711
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6792 6799
all 6800
spec 531 142 1321
spec 6801 5 6802
spec 6785 127 6803
= 5 127
imp 1194 6805
+ 478 17
= 6807 142
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6554 6812
imp 6813 89
imp 1215 6814
imp 6815 89
imp 6806 6816
imp 6817 89
imp 1192 2974
= 4634 475
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 2486 6824
imp 6825 89
imp 1199 6826
imp 6827 89
imp 6819 6828
imp 6829 89
= 4815 4997
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6830 6837
imp 384 2064
= 391 765
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 390 6844
imp 6845 89
imp 268 6846
imp 6847 89
imp 6839 6848
imp 6849 89
+ 983 366
= 463 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6850 6858
all 6859
spec 685 127 1321
spec 6860 142 6861
spec 6838 5 6862
mp 6818 6863 1321
mp 6770 6804 6864
mp 6691 6763 6865
imp 1696 6707
imp 4599 6735
all 6868
spec 439 142 1321
spec 6869 127 6870
spec 6867 17 6871
mp 778 6872 1321
mp 6684 6866 6873
mp 6580 6676 6874
+ 4718 985
+ 4749 987
+ 6877 983
= 6876 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
+ 2820 2519
+ 4780 4751
+ 6893 980
= 6892 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
+ 2863 5612
* 2838 5
+ 6909 4782
+ 6910 1519
= 6908 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
* 2838 17
+ 2898 6925
* 2882 5
* 2838 1
+ 6927 6928
+ 6929 2791
= 6926 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
+ 475 3248
* 2838 6944
+ 6945 5612
= 6946 6911
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
spec 6941 520 1321
+ 142 1017
* 2791 6958
+ 6959 2774
= 6960 6894
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
spec 6954 127 1321
+ 127 1018
* 1519 6969
+ 6970 2729
+ 5 1361
* 1519 6972
+ 6973 987
+ 6974 983
= 6971 6975
imp 6976 89
all 6977
imp 6978 89
spec 6965 5225 1321
* 980 520
+ 6981 993
* 980 5225
+ 6983 998
+ 6984 765
= 6982 6985
spec 6977 5 1321
+ 2729 475
= 6988 983
+ 2774 765
= 6990 980
+ 5107 4718
+ 1089 4751
+ 6993 983
= 6992 6994
+ 1 1361
* 1519 6996
+ 6997 985
+ 6998 983
= 6971 6999
imp 6995 7000
imp 6991 7001
* 2791 765
+ 7003 983
= 7004 1519
+ 4931 4748
+ 998 4782
+ 7007 980
= 7006 7008
* 2791 4220
+ 7010 2774
+ 1 1390
* 2791 7012
+ 7013 4749
+ 7014 980
= 7011 7015
imp 7009 7016
imp 7005 7017
all 7018
* 2838 983
+ 7020 980
= 7021 2791
* 980 765
+ 7023 6925
+ 3324 6928
+ 7025 1519
= 7024 7026
* 2838 4815
+ 7028 7003
+ 1 1587
* 2838 7030
+ 7031 4780
+ 7032 1519
= 7029 7033
imp 7027 7034
imp 7022 7035
all 7036
all 7037
* 2882 980
+ 7039 1519
= 7040 2838
* 2882 17
+ 4718 7042
* 2882 1
+ 4749 7044
+ 7045 2791
= 7043 7046
* 2882 4892
+ 7048 2863
+ 1 1625
* 2882 7050
+ 7051 6909
+ 7052 2791
= 7049 7053
imp 7047 7054
imp 7041 7055
all 7056
all 7057
all 7058
v n13
* 7060 1519
+ 7061 142
= 7062 2882
* 7060 17
+ 634 7064
* 7060 1
+ 509 7066
+ 7067 2838
= 7065 7068
+ 17 4749
* 7060 7070
+ 7071 2898
+ 1 4718
* 7060 7073
+ 7074 6927
+ 7075 2838
= 7072 7076
imp 7069 7077
imp 7063 7078
all 7079
all 7080
all 7081
all 7082
v n14
* 7084 475
+ 7085 142
= 7086 7060
* 7084 17
+ 634 7088
* 7084 1
+ 509 7090
+ 7091 2882
= 7089 7092
* 7084 991
* 7060 127
+ 7094 7095
* 7084 996
* 7060 5
+ 7097 7098
+ 7099 2882
= 7096 7100
imp 7093 7101
imp 7087 7102
all 7103
all 7104
all 7105
all 7106
all 7107
v n15
* 7109 475
+ 7110 142
= 7111 7084
* 7109 17
+ 634 7113
* 7109 1
+ 509 7115
+ 7116 765
= 7114 7117
* 7109 991
* 7084 127
+ 7119 7120
* 7109 996
* 7084 5
+ 7122 7123
+ 7124 765
= 7121 7125
imp 7118 7126
imp 7112 7127
all 7128
all 7129
all 7130
all 7131
all 7132
all 7133
v n16
* 7135 475
+ 7136 142
= 7137 983
* 7135 17
+ 634 7139
* 7135 1
+ 509 7141
+ 7142 765
= 7140 7143
* 7135 991
+ 7145 993
* 7135 996
+ 7147 998
+ 7148 765
= 7146 7149
imp 7144 7150
imp 7138 7151
all 7152
all 7153
all 7154
all 7155
all 7156
all 7157
all 7158
spec 1011 980 1321
spec 7159 983 7160
spec 7134 765 7161
spec 7108 142 7162
spec 7083 475 7163
spec 7059 127 7164
spec 7038 17 7165
spec 7019 5 7166
spec 7002 1 7167
mp 6989 7168 1321
mp 6560 7169 1321
mp 6986 6987 7170
intro 7171
mp 6979 6980 7172
intro 7173
mp 6967 6968 7174
intro 7175
mp 6956 6957 7176
intro 7177
mp 6943 1321 7178
intro 7179
gen 7180
mp 6562 1321 7181
intro 7182
dne 7183
mp 6924 1321 7184
intro 7185
gen 7186
mp 6565 1321 7187
intro 7188
dne 7189
mp 6907 1321 7190
intro 7191
gen 7192
mp 6568 1321 7193
intro 7194
dne 7195
mp 6891 1321 7196
intro 7197
gen 7198
mp 6571 6875 7199
intro 7200
dne 7201
intro 7202
mp 6554 1321 1321
mp 6491 7204 1321
intro 7205
mp 6556 7203 7206
mp 6550 1321 7207
intro 7208
gen 7209
mp 6493 1321 7210
intro 7211
dne 7212
intro 7213
mp 6494 1321 1321
intro 7215
intro 7216
mp 6496 1321 7217
intro 7218
dne 7219
mp 6494 7214 7220
intro 7221
mp 6496 1321 3029
intro 7223
dne 7224
mp 577 7222 7225
intro 7226
mp 6498 1321 1321
intro 7228
intro 7229
mp 6500 1321 7230
intro 7231
dne 7232
= 0 127
imp 7234 89
= 2 142
imp 7236 89
all 7237
imp 7238 89
spec 2557 127 2558
spec 112 127 1321
mp 7239 7240 7241
subst 206 0 127 1321 2563
mp 687 1321 7243
intro 7244
mp 7235 7242 7245
mp 693 7233 7246
mp 6497 7227 7247
mp 6534 1321 7248
intro 7249
gen 7250
mp 6503 6520 7251
intro 7252
dne 7253
mp 1035 1321 7254
intro 7255
mp 3143 6419 3158
subst 1757 1 5 7257 1780
subst 6391 5 1 7258 6473
mp 6387 6388 7259
intro 7260
mp 6380 6381 7261
intro 7262
mp 6371 6372 7263
intro 7264
mp 6358 6359 7265
intro 7266
mp 1035 1321 7267
intro 7268
mp 751 7256 7269
intro 7270
dne 7271
intro 7272
intro 7273
gen 7274
gen 7275
gen 7276
intro 7277
gen 7278
mp 6336 6488 7279
mp 1041 6326 7280
intro 7281
+ 127 1089
* 1519 7283
+ 7284 1290
+ 5 5107
* 1519 7286
+ 7287 858
+ 7288 983
= 7285 7289
= 1 980
* 1519 765
+ 7292 475
= 1 7293
refl 982
law 7295
subst 7294 982 983 1321 7296
refl 983
law 7298
subst 7291 983 982 7297 7299
* 7293 142
+ 7284 7301
= 7302 1
* 981 150
+ 986 7304
* 982 5
+ 997 7306
+ 7307 765
+ 1361 4718
* 7292 148
+ 7309 7310
= 7311 1
+ 989 7304
+ 1018 4749
+ 7314 983
+ 7315 7310
= 7316 1
* 5 6100
* 127 6100
+ 7319 765
+ 7318 7320
+ 872 7321
+ 5888 7322
* 7293 17
+ 7287 7324
+ 7325 983
= 1 7326
= 7326 1
+ 7318 7319
+ 872 7329
+ 5888 7330
+ 7331 765
* 765 1519
* 17 7333
* 142 7333
+ 7334 7335
+ 779 7336
+ 1534 7337
+ 7338 983
= 7339 1
+ 7330 765
+ 5888 7341
+ 7337 983
+ 1534 7343
+ 1534 1
= 7344 7345
= 7343 1
+ 7329 765
+ 872 7348
+ 7336 983
+ 779 7350
+ 779 1
= 7351 7352
+ 7336 1
+ 7335 1
+ 7334 7355
= 7354 7356
* 983 2791
* 127 7358
+ 7359 5
+ 7360 1
+ 7359 8
= 7361 7362
all 7363
spec 23 7318 1321
spec 7364 7319 7365
spec 7357 765 7366
refl 7349
law 7368
subst 7353 7348 7321 7367 7369
+ 7337 1
+ 779 7354
= 7371 7372
+ 5217 5
+ 7374 1
+ 5217 8
= 7375 7376
all 7377
spec 23 872 1321
spec 7378 7329 7379
spec 7373 765 7380
subst 7347 7349 7322 7370 7381
refl 7342
law 7383
subst 7346 7341 7322 7382 7384
+ 7338 1
+ 1534 7371
= 7386 7387
* 17 2791
+ 7389 5
+ 7390 1
+ 7389 8
= 7391 7392
all 7393
spec 23 5888 1321
spec 7394 7330 7395
spec 7388 765 7396
subst 7340 7342 7323 7385 7397
+ 1 983
= 7326 7399
= 7325 1
+ 5888 7319
+ 872 7318
+ 7402 7403
+ 1534 7335
+ 779 7334
+ 7405 7406
= 7407 1
+ 7319 7403
+ 5888 7409
+ 7335 7406
+ 1534 7411
= 7412 7345
= 7411 1
+ 7319 7318
+ 872 7415
+ 7335 7334
+ 779 7417
= 7418 7352
+ 1 7335
= 7355 7420
spec 15 7319 1321
spec 7421 7318 7422
refl 7416
law 7424
subst 7419 7415 7329 7423 7425
+ 7335 7352
+ 779 7355
= 7427 7428
* 475 7358
+ 7430 8
+ 7430 1
+ 5 7432
= 7431 7433
all 7434
spec 34 7319 1321
spec 7435 872 7436
spec 7429 7318 7437
subst 7414 7416 7330 7426 7438
refl 7410
law 7440
subst 7413 7409 7330 7439 7441
+ 7405 1
+ 1534 7355
= 7443 7444
spec 7394 7319 7395
spec 7445 7403 7446
subst 7408 7410 7331 7442 7447
+ 7402 7306
+ 7405 7324
= 7450 7443
= 7324 1
+ 142 6100
* 7453 5
+ 475 7333
* 7455 17
= 7456 1
* 6100 5
+ 509 7458
* 7333 17
+ 1018 7460
= 7461 1
+ 872 7458
+ 779 7460
= 7464 7352
= 7460 1
* 475 1503
* 17 1519
* 765 7468
= 7469 1
* 1289 980
spec 5287 980 5288
* 476 980
* 1089 1519
* 1 1519
= 7474 7475
refl 7473
law 7477
subst 7476 476 1289 2999 7478
= 1 7474
spec 5335 980 5336
subst 7480 7473 7467 7481 7478
subst 7470 7473 7471 7479 7482
subst 7470 7471 7318 7472 7483
* 475 3324
* 765 2519
= 7486 2452
= 4751 7475
spec 66 980 1321
spec 7488 5 7489
refl 7485
law 7491
subst 7487 3324 1503 7490 7492
* 7333 1
* 765 4751
= 7494 7495
spec 5183 980 5184
spec 7496 5 7497
subst 7466 7485 7467 7493 7498
subst 7466 7467 7318 7484 7499
refl 7463
law 7501
subst 7465 7458 7318 7500 7502
+ 1 7460
= 7461 7504
spec 2989 5 2990
refl 7459
law 7507
subst 7505 509 872 7506 7508
subst 7462 7463 7403 7503 7509
* 7455 1
+ 478 7494
= 7511 7512
* 1437 1
+ 2452 59
= 7514 7515
all 7516
spec 80 142 1321
spec 7517 6100 7518
spec 7513 5 7519
subst 7457 7459 7403 7510 7520
= 7324 858
= 7293 1
+ 6100 142
+ 7333 1
+ 1 7333
= 7525 7526
spec 15 6100 1321
spec 7527 142 7528
= 7293 2024
spec 7488 475 7489
subst 7530 981 6100 7531 7296
subst 7523 7524 7453 7529 7532
refl 7306
law 7534
subst 7522 982 7453 7533 7535
subst 7452 7454 7403 7521 7536
refl 7449
law 7538
subst 7451 7306 7403 7537 7539
+ 1 7324
= 7325 7541
= 7287 1
* 980 5315
+ 5 5392
* 1519 7545
= 7546 1
* 980 5313
+ 987 7548
* 1519 5392
+ 4749 7550
= 7551 1
+ 5888 7548
+ 1534 7550
= 7554 7345
= 7550 1
* 127 981
* 142 7292
= 7558 511
refl 7557
law 7560
subst 7559 981 6100 7531 7561
* 5693 475
* 5803 1
* 142 4751
= 7564 7565
* 476 1
* 475 59
= 7567 7568
all 7569
spec 86 127 1321
spec 7570 980 7571
spec 7566 475 7572
* 1625 475
* 5005 765
= 7575 1479
spec 7488 127 7489
refl 7574
law 7578
subst 7576 1625 5693 7577 7579
= 1 7575
* 5005 1
* 1519 511
= 7582 7583
* 4780 1
* 2791 59
= 7585 7586
all 7587
spec 86 980 1321
spec 7588 127 7589
spec 7584 475 7590
subst 7581 7574 7548 7591 7579
subst 7556 7574 7563 7580 7592
subst 7556 7563 7557 7573 7593
subst 7556 7557 7319 7562 7594
refl 7553
law 7596
subst 7555 7548 7319 7595 7597
+ 1 7550
= 7551 7599
spec 7488 1 7489
refl 7549
law 7602
subst 7600 987 5888 7601 7603
subst 7552 7553 7402 7598 7604
* 2791 8
+ 4780 4782
= 7606 7607
all 7608
spec 74 980 1321
spec 7609 1 7610
spec 6243 5313 7611
subst 7547 7549 7402 7605 7612
= 7287 4751
= 7286 8
spec 2997 127 2998
refl 996
law 7617
subst 7615 995 5313 7616 7618
refl 997
law 7620
subst 7614 996 5315 7619 7621
subst 7543 7544 7402 7613 7622
refl 7307
law 7624
subst 7542 997 7402 7623 7625
subst 7401 7449 7404 7540 7626
subst 7401 7404 7331 7448 7627
refl 7308
law 7629
subst 7400 7307 7331 7628 7630
subst 7328 7332 7323 7398 7631
subst 7327 7308 7323 7632 7630
+ 872 765
+ 5888 7634
+ 7635 7329
+ 779 983
+ 1534 7637
+ 7638 7336
= 7639 1
+ 7634 7329
+ 5888 7641
+ 7637 7336
+ 1534 7643
= 7644 7345
= 7643 1
+ 765 7329
+ 872 7647
+ 983 7336
+ 779 7649
= 7650 7352
= 7649 1
+ 765 7319
+ 7318 7653
+ 983 7335
+ 7334 7655
+ 7334 1
= 7656 7657
= 1432 7399
spec 15 765 1321
spec 7659 7319 7660
refl 7654
law 7662
subst 7658 7653 7320 7661 7663
+ 983 7657
+ 7334 1432
= 7665 7666
+ 980 8
+ 5 1624
= 7668 7669
all 7670
spec 34 765 1321
spec 7671 7318 7672
spec 7667 7319 7673
subst 7652 7654 7321 7664 7674
refl 7648
law 7676
subst 7651 7647 7321 7675 7677
+ 7637 1
+ 779 1432
= 7679 7680
spec 7378 765 7379
spec 7681 7329 7682
subst 7646 7648 7322 7678 7683
refl 7642
law 7685
subst 7645 7641 7322 7684 7686
+ 7638 1
+ 1534 7679
= 7688 7689
spec 7394 7634 7395
spec 7690 7329 7691
subst 7640 7642 7323 7687 7692
+ 7635 7304
+ 7638 7310
= 7695 7688
= 7310 1
* 6100 1172
* 7333 1111
= 7699 1
* 6100 127
+ 7458 7701
* 7333 142
+ 7460 7703
= 7704 1
+ 7318 7701
+ 7334 7703
= 7707 7657
= 7703 1
* 475 5693
* 765 5803
= 7711 1
* 5313 980
* 5392 1
* 142 2452
= 7714 7715
spec 7570 475 7571
spec 7716 980 7717
* 995 980
* 5107 1519
= 7720 7475
refl 7719
law 7722
subst 7721 995 5313 7616 7723
= 1 7720
* 5107 1
* 765 511
= 7726 7727
spec 5183 127 5184
spec 7728 980 7729
subst 7725 7719 7710 7730 7723
subst 7712 7719 7713 7724 7731
subst 7712 7713 7319 7718 7732
* 475 1625
* 765 5005
= 7735 2452
refl 7734
law 7737
subst 7736 1625 5693 7577 7738
spec 7496 127 7497
subst 7709 7734 7710 7739 7740
subst 7709 7710 7319 7733 7741
refl 7706
law 7743
subst 7708 7701 7319 7742 7744
+ 1 7703
= 7704 7746
refl 7702
law 7748
subst 7747 7458 7318 7500 7749
subst 7705 7706 7329 7745 7750
* 7333 25
+ 7460 7494
= 7752 7753
* 7358 8
* 7358 5
* 7358 1
+ 7756 7757
= 7755 7758
all 7759
spec 74 6100 1321
spec 7760 5 7761
spec 7754 127 7762
subst 7700 7702 7329 7751 7763
* 6100 150
* 7333 148
= 7766 7494
spec 1908 5 1909
refl 7765
law 7769
subst 7767 150 1172 7768 7770
* 1 148
= 7310 7772
refl 7304
law 7774
subst 7773 981 6100 7531 7775
subst 7697 7765 7698 7771 7776
subst 7697 7698 7329 7764 7777
refl 7694
law 7779
subst 7696 7304 7329 7778 7780
+ 1 7310
= 7316 7782
= 7315 1
+ 5888 872
+ 7785 765
+ 1534 779
+ 7787 1
+ 1534 7352
= 7788 7789
spec 7394 872 7395
spec 7790 765 7791
= 7315 7399
= 7314 1
+ 872 5888
+ 1 779
= 7352 7796
spec 15 872 1321
spec 7797 5888 7798
+ 872 987
+ 779 4749
= 7801 7352
refl 7800
law 7803
subst 7802 987 5888 7601 7804
+ 1 4749
= 7314 7806
refl 988
law 7808
subst 7807 509 872 7506 7809
subst 7794 7800 7795 7805 7810
subst 7794 7795 7785 7799 7811
refl 989
law 7813
subst 7793 988 7785 7812 7814
subst 7784 7786 7635 7792 7815
refl 7313
law 7817
subst 7783 989 7635 7816 7818
subst 7317 7694 7636 7781 7819
subst 7317 7636 7323 7693 7820
subst 7317 7323 7308 7633 7821
= 7311 7782
refl 7305
law 7824
subst 7823 986 989 1321 7825
subst 7312 7313 7308 7822 7826
* 17 980
+ 4650 7319
+ 7828 7829
+ 7318 7830
= 1 7311
+ 7828 4650
+ 7833 7329
* 127 1519
+ 7835 4720
+ 7836 7336
= 7837 1
+ 7318 7829
+ 7828 7839
+ 7835 7657
+ 7835 1
+ 7334 7842
= 7841 7843
* 142 2791
+ 7845 8
+ 7845 1
+ 5 7847
= 7846 7848
all 7849
spec 34 7828 1321
spec 7850 7318 7851
spec 7844 7829 7852
+ 4650 7329
+ 7828 7854
+ 4720 7336
+ 7835 7856
= 7857 7842
+ 4720 7657
+ 4720 1
+ 7334 7860
= 7859 7861
+ 4914 8
+ 4914 1
+ 5 7864
= 7863 7865
all 7866
spec 34 4650 1321
spec 7867 7318 7868
spec 7862 7319 7869
refl 7855
law 7871
subst 7858 7854 7839 7870 7872
+ 7836 1
+ 7835 7860
= 7874 7875
+ 7845 5
+ 7877 1
= 7878 7846
all 7879
spec 23 7828 1321
spec 7880 4650 7881
spec 7876 7329 7882
subst 7838 7855 7840 7873 7883
subst 7838 7840 7831 7853 7884
+ 7833 7304
+ 7836 7310
= 7887 7874
refl 7886
law 7889
subst 7888 7304 7329 7778 7890
= 7309 1
+ 4650 7828
+ 1 4720
= 7860 7894
spec 15 4650 1321
spec 7895 7828 7896
+ 4650 985
+ 4720 4718
= 7899 7860
spec 7488 17 7489
refl 7898
law 7902
subst 7900 985 7828 7901 7903
= 7309 7073
spec 2989 127 2990
refl 986
law 7907
subst 7905 634 4650 7906 7908
subst 7892 7898 7893 7904 7909
subst 7892 7893 7833 7897 7910
subst 7823 986 7833 7911 7825
subst 7312 7886 7834 7891 7912
subst 7312 7834 7831 7885 7913
subst 7832 7305 7831 7914 7825
+ 7318 7828
+ 7916 7829
+ 7334 7835
+ 7918 1
= 7919 7843
spec 7364 7828 7365
spec 7920 7829 7921
* 982 127
+ 7916 7923
+ 7918 7301
= 7925 7919
= 7301 1
* 7453 127
* 7455 142
= 7929 1
+ 634 7701
+ 1361 7703
= 7932 1
+ 4650 7701
+ 4720 7703
= 7935 7860
refl 7934
law 7937
subst 7936 7701 7319 7742 7938
= 7932 7746
refl 7931
law 7941
subst 7940 634 4650 7906 7942
subst 7933 7934 7829 7939 7943
spec 7513 127 7519
subst 7930 7931 7829 7944 7945
= 7301 1290
refl 7923
law 7948
subst 7947 982 7453 7533 7949
subst 7927 7928 7829 7946 7950
refl 7924
law 7952
subst 7926 7923 7829 7951 7953
+ 1 7301
= 7302 7955
= 7284 1
+ 1289 17
* 980 7958
+ 2964 127
* 1519 7960
= 7961 1
* 980 1289
+ 7963 985
* 1519 2964
+ 7965 4718
= 7966 1
+ 7318 985
+ 7334 4718
= 7969 7657
refl 7968
law 7971
subst 7970 985 7828 7901 7972
= 7966 7073
= 7965 1
* 5 981
* 17 7292
= 7977 70
refl 7976
law 7979
subst 7978 981 6100 7531 7980
* 1503 475
* 7468 1
* 17 4751
= 7983 7984
spec 4964 980 4965
spec 7985 475 7986
* 3324 475
* 2519 765
= 7989 1479
refl 7988
law 7991
subst 7990 3324 1503 7490 7992
= 1 7989
* 2519 1
* 1519 70
= 7995 7996
spec 7588 5 7589
spec 7997 475 7998
subst 7994 7988 7963 7999 7992
subst 7975 7988 7982 7993 8000
subst 7975 7982 7976 7987 8001
subst 7975 7976 7318 7981 8002
refl 7964
law 8004
subst 7974 7963 7318 8003 8005
subst 7967 7968 7916 7973 8006
* 1519 2981
+ 7965 4751
= 8008 8009
spec 7609 1289 7610
spec 8010 17 8011
subst 7962 7964 7916 8007 8012
= 7284 4751
= 7283 1
+ 17 1289
+ 1 127
= 128 8017
spec 15 17 1321
spec 8018 1289 8019
= 7283 128
refl 991
law 8022
subst 8021 476 1289 2999 8023
subst 8015 8016 7958 8020 8024
refl 992
law 8026
subst 8014 991 7958 8025 8027
subst 7957 7959 7916 8013 8028
+ 992 7923
refl 8030
law 8031
subst 7956 992 7916 8029 8032
subst 7303 7924 7917 7954 8033
subst 7303 7917 7831 7922 8034
subst 7303 7831 7305 7915 8035
subst 7303 7305 7308 7827 8036
subst 7290 982 983 7300 8037
intro 8038
intro 8039
gen 8040
gen 8041
gen 8042
gen 8043
gen 8044
gen 8045
gen 8046
gen 8047
gen 8048
mp 1012 7282 8049
intro 8050
imp 414 650
imp 452 8052
spec 955 5 1321
spec 8053 1 8054
mp 714 1321 1321
intro 8056
intro 8057
mp 716 1321 8058
intro 8059
dne 8060
mp 711 1321 1321
intro 8062
intro 8063
mp 713 8061 8064
intro 8065
dne 8066
spec 710 5 8067
mp 960 1321 1321
intro 8069
intro 8070
mp 972 1321 8071
intro 8072
dne 8073
mp 960 8068 8074
mp 970 1321 1321
intro 8076
intro 8077
mp 972 1321 8078
intro 8079
dne 8080
mp 964 1321 1321
intro 8082
intro 8083
mp 969 8081 8084
intro 8085
dne 8086
mp 964 8075 8087
mp 291 8055 8088
mp 967 1321 1321
intro 8090
intro 8091
mp 969 8081 8092
intro 8093
dne 8094
spec 966 1 8095
mp 716 1321 1774
intro 8097
dne 8098
mp 418 8096 8099
mp 414 1321 1321
intro 8101
intro 8102
mp 713 8061 8103
intro 8104
dne 8105
mp 414 8100 8106
mp 304 8089 8107
intro 8108
intro 8109
gen 8110
gen 8111
gen 8112
gen 8113
mp 979 8051 8114
intro 8115
imp 3696 650
imp 136 8117
spec 229 5 1321
spec 8118 1 8119
imp 207 136
imp 452 8121
spec 294 5 1321
spec 8122 1 8123
mp 291 8124 1321
mp 207 8125 1321
mp 123 8120 8126
spec 294 1 1321
spec 293 5 8128
mp 304 8129 1321
mp 856 8130 1321
mp 219 8127 8131
mp 119 1321 8132
intro 8133
subst 119 0 5 3083 1321
intro 8135
= 48 17
imp 8137 89
all 8138
imp 8139 89
spec 951 5 1321
subst 414 1 0 1321 1321
mp 8140 8141 8142
mp 384 8136 8143
subst 1757 1 5 8144 1780
mp 119 1321 8145
intro 8146
mp 207 8134 8147
intro 8148
dne 8149
mp 119 1321 8150
intro 8151
subst 650 0 1 4058 1321
intro 8153
spec 951 1 1321
subst 304 5 0 1321 1321
mp 950 8155 8156
mp 206 8154 8157
mp 119 1321 8158
intro 8159
mp 856 8152 8160
intro 8161
dne 8162
intro 8163
intro 8164
gen 8165
gen 8166
mp 956 8116 8167
intro 8168
spec 49 1 1321
* 0 5
= 1 8171
refl 48
law 8173
subst 8172 48 5 1321 8174
subst 650 48 0 8170 8175
mp 384 1321 8176
intro 8177
gen 8178
mp 949 1321 8179
intro 8180
dne 8181
intro 8182
gen 8183
mp 952 8169 8184
intro 8185
= 1468 1
+ 127 25
+ 142 150
= 8189 1
mp 921 1321 1321
intro 8191
intro 8192
mp 929 1321 8193
intro 8194
dne 8195
imp 1327 89
all 8197
imp 8198 89
= 143 1325
imp 8200 89
all 8201
imp 8202 89
= 1217 1420
imp 8204 89
all 8205
imp 8206 89
= 1421 5
imp 8208 89
all 8209
imp 8210 89
imp 8211 3921
imp 8207 8212
imp 123 6668
imp 1606 8214
all 8215
spec 140 127 1321
spec 8216 936 8217
spec 8213 578 8218
= 936 936
spec 8201 17 1321
refl 936
law 8222
mp 8220 8221 8223
intro 8224
mp 8203 8219 8225
= 3874 634
imp 8227 89
all 8228
imp 8229 89
= 1326 2640
imp 8231 89
all 8232
imp 8233 89
= 1421 1232
imp 8235 89
all 8236
imp 8237 89
imp 3898 8211
imp 8238 8239
= 1617 17
imp 8241 89
all 8242
imp 8243 89
= 1617 5
imp 8245 89
all 8246
imp 8247 89
imp 123 8248
imp 8244 8249
all 8250
spec 140 936 1321
spec 8251 1113 8252
spec 8240 578 8253
= 936 1113
= 1325 1
imp 8256 8211
spec 125 936 1321
spec 8257 1113 8258
spec 1908 17 1909
mp 8255 8259 8260
mp 8234 8254 8261
= 922 634
imp 8263 89
all 8264
imp 8265 89
= 3580 1361
imp 8267 89
all 8268
imp 8269 89
= 1368 5
imp 8271 89
all 8272
imp 8273 89
imp 8274 3898
imp 8270 8275
spec 3907 578 3908
spec 8276 578 8277
+ 2647 1
= 8279 476
imp 8280 89
all 8281
imp 8282 89
imp 897 8283
imp 1360 8284
spec 906 127 1321
spec 8285 17 8286
mp 911 8287 1321
mp 915 8288 1321
mp 8230 8278 8289
= 578 578
= 634 1
imp 8292 8274
spec 125 578 1321
spec 8293 578 8294
refl 578
law 8296
mp 8291 8295 8297
mp 8266 8290 8298
mp 8230 8262 8299
mp 8199 8226 8300
mp 919 8196 8301
= 8189 143
mp 931 1321 1321
intro 8304
intro 8305
mp 934 1321 8306
intro 8307
dne 8308
= 3874 1111
imp 8310 89
all 8311
imp 8312 89
= 4394 150
imp 8314 89
all 8315
imp 8316 89
imp 8317 147
= 1338 18
imp 8319 89
all 8320
imp 8321 89
imp 8322 1409
all 8323
spec 181 17 1321
spec 8324 5 8325
spec 8318 127 8326
= 1326 1111
imp 8328 89
all 8329
imp 8330 89
= 3874 1325
imp 8332 89
all 8333
imp 8334 89
= 3580 1420
imp 8336 89
all 8337
imp 8338 89
imp 8211 3898
imp 8339 8340
spec 3907 936 3908
spec 8341 1172 8342
= 1113 936
= 2640 1
imp 8345 3898
spec 125 1113 1321
spec 8346 936 8347
= 1 1325
subst 8349 936 1113 8260 8223
mp 8344 8348 8350
mp 8335 8343 8351
= 922 1111
imp 8353 89
all 8354
imp 8355 89
imp 1422 89
all 8357
imp 8358 89
imp 8274 8211
imp 8359 8360
spec 8251 578 8252
spec 8361 1172 8362
mp 8199 8363 8300
= 578 1172
spec 8293 1172 8294
= 1 1111
= 1111 1
subst 4101 150 1172 7768 4099
subst 8368 150 578 8302 8369
refl 1172
law 8371
subst 8367 1172 578 8370 8372
mp 8365 8366 8373
mp 8356 8364 8374
mp 8331 8352 8375
mp 8313 8327 8376
mp 132 8309 8377
refl 8188
law 8379
subst 8303 25 5 8378 8380
subst 8190 150 578 8302 8381
+ 1 1113
= 1 8189
+ 127 42
+ 142 1172
= 8386 1
+ 1 936
+ 5 1325
= 8389 8
refl 8388
law 8391
subst 8390 936 1113 8260 8392
spec 1954 1 1955
spec 4378 17 8394
subst 8387 8388 8383 8393 8395
spec 8018 1 8019
subst 8303 25 42 8397 8380
subst 8190 8385 8383 8396 8398
subst 8384 8188 8383 8399 8380
+ 2640 5
= 8401 1
+ 17 8017
spec 4379 1 4380
spec 2359 127 8404
+ 17 128
+ 127 3922
= 8407 128
spec 1908 1 1909
refl 8406
law 8410
subst 8408 128 8017 8409 8411
spec 4393 1 4398
subst 8402 8406 8403 8412 8413
subst 8402 8403 8383 8405 8414
= 1468 13
refl 937
law 8417
subst 8416 936 1113 8260 8418
subst 8187 1162 8383 8415 8419
subst 8187 8383 8188 8400 8420
subst 8187 8188 578 8382 8421
intro 8422
intro 8423
intro 8424
intro 8425
gen 8426
gen 8427
gen 8428
gen 8429
mp 946 8186 8430
intro 8431
= 1162 578
imp 8433 89
all 8434
imp 8435 89
+ 8 59
+ 1113 8437
= 8438 578
spec 8228 8437 1321
+ 18 69
+ 128 8441
= 8442 873
+ 888 5
+ 888 17
= 1 8445
refl 8444
law 8447
subst 8446 8444 127 1321 8448
subst 2974 127 8444 8449 2976
+ 1 8445
+ 8451 8441
* 8445 1
= 8452 8453
= 1 8444
refl 889
law 8456
subst 8455 889 17 1321 8457
subst 360 17 889 8458 3155
+ 8444 8445
+ 8460 8441
= 8461 1
+ 5 5
+ 64 8463
+ 1 8464
+ 1 8465
+ 51 8466
+ 51 8467
+ 51 8468
+ 51 8469
* 8444 889
* 8445 8444
= 1 8472
= 8472 1
+ 51 1200
+ 51 264
* 8475 8476
+ 51 2029
* 8478 8475
= 8479 1
+ 51 8465
+ 51 8481
+ 8476 8482
+ 17 17
+ 2096 8484
+ 5 8485
+ 51 8486
+ 51 8487
+ 8475 8488
= 8489 1
+ 264 8482
+ 51 8491
+ 1200 8488
+ 51 8493
= 8494 264
= 8493 1
+ 1 8482
+ 51 8497
+ 5 8488
+ 51 8499
= 8500 264
= 8499 1
+ 1 8481
+ 51 8503
+ 5 8487
+ 51 8505
= 8506 264
spec 2112 8465 2114
refl 8504
law 8509
subst 8507 8503 8467 8508 8510
spec 2112 8481 2114
subst 8502 8504 8468 8511 8512
refl 8498
law 8514
subst 8501 8497 8468 8513 8515
spec 2176 8482 2185
subst 8496 8498 8469 8516 8517
refl 8492
law 8519
subst 8495 8491 8469 8518 8520
+ 8475 1
+ 51 2175
= 8522 8523
spec 2177 264 2178
spec 8524 8482 8525
subst 8490 8492 8470 8521 8526
* 51 8476
* 1200 8476
+ 8528 8529
* 51 8475
* 2029 8475
+ 8531 8532
= 8533 1
+ 8476 8529
+ 8475 8532
= 8536 8522
= 8532 1
+ 8476 8464
+ 8475 8485
= 8540 1
+ 264 8464
+ 51 8542
+ 1200 8485
+ 51 8544
= 8545 264
spec 2176 8464 2185
refl 8543
law 8548
subst 8546 8542 8481 8547 8549
spec 8524 8464 8525
subst 8541 8543 8482 8550 8551
* 5 8476
+ 8528 8553
* 17 8475
+ 8531 8555
= 8556 1
+ 8476 8553
+ 8475 8555
= 8559 8522
= 8555 1
+ 5 2085
spec 5777 5 5778
+ 2200 2188
+ 2202 2191
= 8565 1
+ 5 2188
+ 17 2191
= 8568 25
refl 8567
law 8570
subst 8569 2188 2085 2231 8571
= 8565 2235
refl 8564
law 8574
subst 8573 2200 5 2215 8575
subst 8566 8567 8562 8572 8576
spec 2222 264 2228
subst 8561 8564 8562 8577 8578
subst 8561 8562 8464 8563 8579
refl 8558
law 8581
subst 8560 8553 8464 8580 8582
+ 1 8555
= 8556 8584
= 8531 1
+ 2238 2187
+ 2238 2190
= 8588 1
+ 51 2187
+ 51 2190
= 8591 264
refl 8590
law 8593
subst 8592 2187 264 2265 8594
+ 1 2190
= 8588 8596
refl 8587
law 8598
subst 8597 2238 51 2252 8599
subst 8589 8590 8476 8595 8600
spec 2257 264 2263
subst 8586 8587 8476 8601 8602
refl 8554
law 8604
subst 8585 8528 8476 8603 8605
subst 8557 8558 8539 8583 8606
spec 2271 8476 2277
subst 8538 8554 8539 8607 8608
subst 8538 8539 8482 8552 8609
refl 8535
law 8611
subst 8537 8529 8482 8610 8612
+ 1 8532
= 8533 8614
refl 8530
law 8616
subst 8615 8528 8476 8603 8617
subst 8534 8535 8483 8613 8618
* 8478 1
+ 55 2061
= 8620 8621
spec 2275 1200 2276
spec 8622 8476 8623
subst 8480 8530 8483 8619 8624
subst 8480 8483 8470 8527 8625
* 8475 889
* 8478 8444
= 8628 8620
= 8444 1
+ 51 51
+ 8631 1
= 8632 8476
spec 2177 51 2178
spec 8633 1 8634
= 8444 13
= 1 8631
= 8631 1
+ 51 0
s 8639
= 8640 208
add0 51
law 8642
refl 8640
law 8644
subst 8641 8639 51 8643 8645
addS 51 0
law 8647
subst 8638 8640 888 8646 8648
refl 8631
law 8650
subst 8637 8631 888 8649 8651
subst 8636 888 8631 8652 8457
subst 8630 8632 8476 8635 8653
refl 8627
law 8655
subst 8629 889 8476 8654 8656
* 1 8444
= 8472 8658
= 8445 1
+ 8631 5
spec 8633 5 8634
= 8445 42
subst 8663 888 8631 8652 8448
subst 8660 8661 8475 8662 8664
refl 8471
law 8666
subst 8659 8444 8475 8665 8667
subst 8474 8627 8477 8657 8668
subst 8474 8477 8470 8626 8669
subst 8473 8471 8470 8670 8667
+ 51 2287
+ 51 8672
+ 8673 2086
+ 51 2290
+ 51 8675
+ 8676 2098
= 8677 1
+ 8672 2086
+ 51 8679
+ 8675 2098
+ 51 8681
= 8682 264
= 8681 1
+ 2287 2086
+ 51 8685
+ 2290 2098
+ 51 8687
= 8688 264
= 8687 1
+ 2286 2086
+ 51 8691
+ 2289 2098
+ 51 8693
= 8694 264
= 8693 1
+ 13 2086
+ 51 8697
+ 898 2098
+ 51 8699
= 8700 264
= 8699 1
+ 5 2086
+ 1 8703
+ 17 2098
+ 5 8705
= 8706 8
= 8705 1
+ 1 8562
+ 17 2097
+ 5 8710
= 8711 8
refl 8709
law 8713
subst 8712 8562 8464 8563 8714
spec 2360 1 2361
spec 32 2085 8716
subst 8708 8709 8465 8715 8717
refl 8704
law 8719
subst 8707 8703 8465 8718 8720
spec 2312 2086 2313
subst 8702 8704 8466 8721 8722
refl 8698
law 8724
subst 8701 8697 8466 8723 8725
spec 2321 2086 2322
subst 8696 8698 8467 8726 8727
refl 8692
law 8729
subst 8695 8691 8467 8728 8730
spec 2330 2086 2331
subst 8690 8692 8468 8731 8732
refl 8686
law 8734
subst 8689 8685 8468 8733 8735
+ 8675 1
+ 51 2328
= 8737 8738
spec 2177 2287 2178
spec 8739 2086 8740
subst 8684 8686 8469 8736 8741
refl 8680
law 8743
subst 8683 8679 8469 8742 8744
+ 8676 1
+ 51 8737
= 8746 8747
spec 2177 8672 2178
spec 8748 2086 8749
subst 8678 8680 8470 8745 8750
+ 8673 8437
+ 8676 8441
= 8753 8746
= 8441 1
+ 13 59
+ 898 69
= 8757 899
refl 8756
law 8759
subst 8758 59 64 2210 8760
= 8441 1795
refl 8437
law 8763
subst 8762 8 13 2350 8764
subst 8755 8756 2299 8761 8765
subst 8755 2299 2086 2315 8766
refl 8752
law 8768
subst 8754 8437 2086 8767 8769
+ 1 8441
= 8461 8771
+ 889 8444
= 8460 1
+ 8476 8475
+ 8475 8478
= 8776 1
+ 264 8475
+ 51 8778
+ 1200 8478
+ 51 8780
= 8781 264
= 8780 1
+ 1 8475
+ 51 8784
+ 5 8478
+ 51 8786
= 8787 264
= 8786 1
+ 51 3483
+ 5 2029
+ 51 8791
= 8792 264
spec 2112 5 2114
refl 8790
law 8795
subst 8793 3483 2286 8794 8796
spec 2112 1200 2114
subst 8789 8790 2287 8797 8798
refl 8785
law 8800
subst 8788 8784 2287 8799 8801
spec 2176 8475 2185
subst 8783 8785 8672 8802 8803
refl 8779
law 8805
subst 8782 8778 8672 8804 8806
spec 8524 8475 8525
subst 8777 8779 8673 8807 8808
+ 8476 8444
+ 8475 8445
= 8811 8522
refl 8810
law 8813
subst 8812 8444 8475 8665 8814
= 8460 8451
refl 8773
law 8817
subst 8816 889 8476 8654 8818
subst 8774 8810 8775 8815 8819
subst 8774 8775 8673 8809 8820
+ 8773 8437
refl 8822
law 8823
subst 8772 8773 8673 8821 8824
subst 8462 8752 8674 8770 8825
subst 8462 8674 8470 8751 8826
subst 8462 8470 8471 8671 8827
subst 8454 889 17 8459 8828
subst 8443 8444 127 8450 8829
mp 8439 8440 8830
intro 8831
mp 8230 1321 8832
intro 8833
gen 8834
mp 892 1321 8835
intro 8836
dne 8837
mp 8436 1321 8838
intro 8839
gen 8840
mp 892 1321 8841
intro 8842
dne 8843
intro 8844
intro 8845
gen 8846
gen 8847
mp 907 8432 8848
intro 8849
* 6 142
* 208 127
+ 8851 8852
= 8853 634
= 208 0
imp 8855 89
= 6 0
imp 8857 89
= 183 0
imp 8859 89
* 183 475
+ 8861 1290
= 8862 1361
imp 8863 89
imp 207 8864
imp 8860 8865
imp 1472 8866
= 1310 1390
imp 8868 89
imp 207 8869
imp 856 8870
imp 1499 8871
all 8872
+ 1340 858
= 8874 1532
imp 8875 89
imp 207 8876
imp 856 8877
imp 1525 8878
all 8879
all 8880
spec 867 142 1321
spec 8881 127 8882
spec 8873 6 8883
spec 8867 208 8884
mp 1324 8885 1321
= 0 6
= 264 183
imp 8888 89
all 8889
imp 8890 89
imp 272 2555
spec 204 0 1321
spec 8892 6 8893
spec 320 5 1321
mp 8891 8894 8895
= 1 183
refl 6
law 8898
subst 8897 6 0 1321 8899
mp 8887 8896 8900
intro 8901
mp 8858 8886 8902
= 0 208
spec 8892 208 8893
spec 320 1 1321
mp 320 8905 8906
subst 3367 208 0 1321 3391
mp 8904 8907 8908
intro 8909
mp 8856 8903 8910
+ 8861 8851
= 8912 1
+ 874 1325
+ 779 872
+ 8915 1420
= 8916 1
+ 17 1325
+ 127 1420
= 8919 1
+ 1325 17
+ 17 2640
= 1 1813
= 1813 1
+ 2640 17
= 1995 1
+ 127 1111
+ 142 128
= 8928 4392
spec 1954 17 1955
spec 8929 142 8930
+ 127 148
= 1998 143
spec 4437 17 4438
refl 8932
law 8935
subst 8933 148 1111 8934 8936
= 3580 1842
spec 1986 142 1987
spec 8938 17 8939
subst 8926 8932 8927 8937 8940
subst 8926 8927 8922 8931 8941
= 1813 8017
spec 4437 127 4438
refl 8921
law 8945
subst 8943 1325 2640 8944 8946
subst 8924 8925 8922 8942 8947
subst 8923 8921 8922 8948 8946
= 8919 128
refl 8918
law 8951
subst 8950 1325 2640 8944 8952
subst 8920 8922 8921 8949 8953
subst 8920 8921 634 1321 8954
+ 1 1420
= 8916 8956
refl 8914
law 8958
subst 8957 874 17 1321 8959
subst 8917 8918 634 8955 8960
+ 872 2640
+ 873 8962
= 1 8916
+ 873 872
+ 8965 2640
+ 872 779
+ 8967 1
+ 872 7352
= 8968 8969
+ 779 5
+ 8971 1
+ 779 8
= 8972 8973
all 8974
spec 23 873 1321
spec 8975 872 8976
spec 8970 2640 8977
+ 8965 1325
+ 8967 1420
= 8980 8968
refl 8979
law 8982
subst 8981 1325 2640 8944 8983
spec 7797 873 7798
subst 8957 874 8965 8985 8959
subst 8917 8979 8966 8984 8986
subst 8917 8966 8963 8978 8987
subst 8964 8914 8963 8988 8959
+ 872 142
+ 873 127
+ 8990 8991
+ 779 475
+ 8993 8990
= 8994 1
+ 873 2640
+ 872 8996
+ 779 3105
= 8998 8969
+ 5217 1
+ 5 9000
= 7376 9001
all 9002
spec 34 872 1321
spec 9003 873 9004
spec 8999 2640 9005
+ 142 8991
+ 872 9007
+ 475 8990
+ 779 9009
= 9010 7352
= 9009 1
+ 873 1325
+ 872 1420
= 9014 3105
refl 9013
law 9016
subst 9015 1325 2640 8944 9017
+ 475 3105
+ 872 1217
= 9019 9020
spec 1847 873 1848
spec 9021 127 9022
subst 9012 9013 8996 9018 9023
refl 9008
law 9025
subst 9011 9007 8996 9024 9026
+ 8993 1
+ 779 1217
= 9028 9029
spec 7378 142 7379
spec 9030 8991 9031
subst 8995 9008 8997 9027 9032
subst 8995 8997 8963 9006 9033
+ 8990 8852
+ 8993 8851
= 9036 9028
= 8851 1
* 264 127
* 1200 142
= 9040 1
+ 127 873
spec 1908 873 1909
* 51 127
+ 9044 873
* 51 142
+ 9046 872
+ 1 872
= 9047 9048
spec 56 127 1321
refl 9045
law 9051
subst 9049 9044 127 9050 9052
spec 2274 127 5878
subst 9041 9045 9042 9053 9054
subst 9041 9042 8991 9043 9055
= 8851 1290
refl 8852
law 9058
subst 9057 208 264 3389 9059
subst 9038 9039 8991 9056 9060
refl 9035
law 9062
subst 9037 8852 8991 9061 9063
+ 1 8851
= 8912 9065
= 8861 1
* 2029 475
= 9068 1
+ 142 872
spec 4437 872 4438
* 51 475
+ 9072 779
= 9073 7796
spec 56 142 1321
refl 9047
law 9076
subst 9074 9046 142 9075 9077
spec 2271 142 2277
subst 9069 9047 9070 9078 9079
subst 9069 9070 8990 9071 9080
= 8861 1309
= 183 1
= 1 2137
= 2137 1
s 4055
= 9086 208
refl 3376
law 9088
subst 9087 3375 5 4264 9089
addS 5 0
law 9091
subst 9085 3376 6 9090 9092
refl 2135
law 9094
subst 9084 2135 6 9093 9095
subst 9083 2135 1200 2142 9096
refl 8851
law 9098
subst 9082 6 1200 9097 9099
subst 9067 9040 8990 9081 9100
refl 8853
law 9102
subst 9066 8851 8990 9101 9103
subst 8913 9035 8992 9064 9104
subst 8913 8992 8963 9034 9105
subst 8913 8963 8914 8989 9106
subst 8913 8914 634 8961 9107
mp 8854 8911 9108
mp 89 1321 9109
intro 9110
gen 9111
mp 877 1321 9112
intro 9113
dne 9114
mp 89 1321 9115
intro 9116
gen 9117
mp 880 1321 9118
intro 9119
dne 9120
intro 9121
intro 9122
intro 9123
gen 9124
gen 9125
gen 9126
mp 887 8850 9127
intro 9128
imp 687 89
= 578 859
s 634
+ 9132 1
+ 784 857
= 9133 9134
imp 9135 89
all 9136
imp 9137 89
s 1361
+ 9139 1
= 9140 5
imp 9141 89
all 9142
imp 9143 89
imp 8292 89
imp 9144 9145
spec 204 578 1321
spec 9146 859 9147
+ 5313 784
= 7 9149
imp 9150 89
all 9151
imp 9152 89
+ 0 578
+ 0 634
= 9155 1
= 1 634
subst 9157 578 789 5201 8297
+ 0 789
spec 3 789 1321
= 9155 2
refl 9154
law 9162
subst 9161 578 789 5201 9163
subst 9156 9159 789 9160 9164
subst 9156 789 578 9158 9165
= 922 857
imp 9167 89
all 9168
imp 9169 89
= 264 784
imp 9171 89
all 9172
imp 9173 89
= 264 5313
imp 9175 89
all 9176
imp 9177 89
+ 0 1361
s 9179
+ 9180 1
+ 5313 5
= 9181 9182
imp 9183 89
all 9184
imp 9185 89
imp 8274 9186
imp 9178 9187
= 264 5392
imp 9189 89
all 9190
imp 9191 89
+ 0 17
s 9193
+ 9194 1
+ 5392 5
= 9195 9196
imp 9197 89
all 9198
imp 9199 89
imp 123 9200
imp 9192 9201
all 9202
= 9195 150
imp 9204 89
all 9205
imp 9206 89
imp 123 9207
imp 365 9208
all 9209
all 9210
spec 262 0 1321
spec 9211 857 9212
spec 9203 578 9213
spec 9188 858 9214
= 264 163
imp 9216 89
all 9217
imp 9218 89
imp 272 9219
imp 365 9220
spec 279 5 1321
spec 9221 127 9222
= 0 5
imp 9224 89
= 2 17
imp 9226 89
all 9227
imp 9228 89
spec 2557 5 2558
spec 112 5 1321
mp 9229 9230 9231
subst 206 0 5 1321 2563
mp 384 1321 9233
intro 9234
mp 9225 9232 9235
mp 268 9223 9236
mp 693 9237 7246
mp 9174 9215 9238
= 1368 69
imp 9240 89
all 9241
imp 9242 89
imp 3312 9243
imp 1409 9244
= 2590 163
imp 9246 89
all 9247
imp 9248 89
imp 123 9249
imp 3945 9250
all 9251
= 1432 127
imp 9253 89
all 9254
imp 9255 89
+ 1532 1
= 9257 163
imp 9258 89
all 9259
imp 9260 89
imp 123 9261
imp 9256 9262
all 9263
all 9264
spec 172 127 1321
spec 9265 1 9266
spec 9252 17 9267
spec 9245 17 9268
= 511 857
imp 9270 89
all 9271
imp 9272 89
imp 9273 3071
imp 3071 9273
imp 9275 89
imp 9274 9276
imp 304 1322
all 9278
imp 788 304
imp 304 788
imp 9281 89
imp 9280 9282
imp 9283 89
imp 9279 9284
spec 851 1 1321
spec 850 17 9286
spec 9285 127 9287
mp 855 9288 1321
mp 9274 1321 1321
intro 9290
intro 9291
mp 9277 9289 9292
intro 9293
dne 9294
= 511 9134
imp 9296 89
all 9297
imp 9298 89
= 511 784
imp 9300 89
all 9301
imp 9302 89
= 478 5313
imp 9304 89
all 9305
imp 9306 89
= 478 9182
imp 9308 89
all 9309
imp 9310 89
imp 9311 3963
imp 9307 9312
= 2452 17
imp 9314 89
all 9315
imp 9316 89
= 2452 18
imp 9318 89
all 9319
imp 9320 89
imp 9321 4005
imp 9317 9322
all 9323
spec 456 127 1321
spec 9324 857 9325
spec 9313 858 9326
= 163 857
spec 9301 5 1321
spec 3096 5 3097
mp 9328 9329 9330
intro 9331
mp 9303 9327 9332
= 1 9134
refl 859
law 9335
subst 9334 859 578 1321 9336
= 511 634
imp 9338 89
spec 9339 17 1321
mp 8291 9340 8297
intro 9341
subst 3963 578 859 9337 9342
mp 9299 9333 9343
mp 9273 9295 9344
mp 3071 3967 9345
mp 207 9346 1321
mp 3312 9269 9347
mp 3914 9348 3958
mp 9170 9239 9349
subst 9153 9154 578 9166 9350
mp 9138 9148 9351
mp 9131 9352 9337
mp 89 1321 9353
intro 9354
+ 6384 52
= 6383 1
+ 6384 858
+ 6382 857
= 9359 1
= 9134 1
= 873 0
subst 2974 127 0 1321 2976
subst 9362 0 127 9363 3107
subst 9361 578 0 9364 1321
+ 70 857
= 9359 9366
refl 9358
law 9368
subst 9367 0 127 9363 9369
subst 9360 859 0 9365 9370
+ 6382 59
= 6383 9372
spec 854 17 1321
spec 102 17 1321
subst 3071 0 127 9363 9375
mp 764 9374 9376
spec 92 17 1321
mp 3053 9377 9378
subst 360 17 51 9379 3155
refl 9356
law 9381
subst 9373 51 17 9380 9382
subst 9357 9358 0 9371 9383
= 1 6383
spec 3 1 1321
+ 0 52
= 6460 2
spec 53 1 1321
refl 9387
law 9390
subst 9388 52 1 9389 9391
+ 1 2200
= 6383 9393
subst 9394 6384 0 6442 9382
subst 9357 9387 2 9392 9395
subst 9357 2 1 9386 9396
subst 9385 9356 1 9397 9382
subst 119 9356 0 9384 9398
mp 206 1321 9399
mp 89 1321 9400
intro 9401
mp 9130 9355 9402
intro 9403
dne 9404
intro 9405
intro 9406
intro 9407
intro 9408
gen 9409
gen 9410
gen 9411
gen 9412
mp 868 9129 9413
intro 9414
spec 53 17 1321
= 59 163
imp 9417 89
all 9418
imp 9419 89
imp 414 816
imp 304 9421
all 9422
imp 9423 89
imp 812 9424
imp 9425 89
imp 9426 89
imp 97 9427
imp 9428 89
= 55 127
imp 9430 89
all 9431
imp 9432 89
imp 418 816
imp 414 9434
all 9435
imp 9436 89
imp 9433 9437
imp 9438 89
imp 9439 89
imp 812 9440
imp 9441 89
= 59 161
imp 9443 89
all 9444
imp 9445 89
= 59 634
imp 9447 89
all 9448
imp 9449 89
* 142 51
= 59 9451
imp 9452 89
all 9453
imp 9454 89
imp 9450 9455
imp 9446 9456
imp 9442 9457
= 55 142
imp 9459 89
all 9460
imp 9461 89
imp 549 816
imp 418 9463
all 9464
imp 9465 89
imp 9462 9466
imp 9467 89
imp 9468 89
imp 9433 9469
imp 9470 89
= 59 2202
imp 9472 89
all 9473
imp 9474 89
imp 788 9475
imp 793 9476
imp 9471 9477
all 9478
imp 783 793
imp 788 9480
imp 6684 9481
all 9482
all 9483
spec 800 1 1321
spec 799 5 9485
spec 9484 51 9486
spec 9479 17 9487
spec 9458 1 9488
spec 827 1 1321
spec 826 5 9490
mp 839 9491 1321
mp 9429 9489 9492
= 858 70
spec 9418 17 1321
mp 9494 9495 3178
intro 9496
mp 9420 9493 9497
mp 843 9498 1321
subst 291 2202 17 9416 9499
intro 9500
mp 844 1321 9501
= 70 509
imp 9503 89
all 9504
imp 9505 89
imp 960 9506
spec 835 1 1321
spec 834 17 9508
spec 9507 5 9509
mp 414 9510 1321
intro 9511
mp 845 9502 9512
intro 9513
intro 9514
gen 9515
gen 9516
gen 9517
mp 852 9415 9518
intro 9519
= 511 578
imp 9521 89
all 9522
imp 9523 89
* 127 64
= 9525 69
spec 9522 64 1321
* 142 2096
= 9528 1
* 366 5
* 509 17
= 9531 858
refl 9530
law 9533
subst 9532 366 17 1321 9534
= 1 9531
spec 7570 1 7571
spec 5444 5 9537
subst 9536 9530 9525 9538 9534
subst 9529 9530 69 9535 9539
mp 9526 9527 9540
intro 9541
mp 9524 1321 9542
intro 9543
gen 9544
mp 443 1321 9545
intro 9546
dne 9547
intro 9548
gen 9549
gen 9550
gen 9551
mp 836 9520 9552
intro 9553
mp 812 1321 1782
spec 97 1 1321
mp 97 1321 9556
spec 803 1 1321
spec 802 51 9558
spec 869 1 1321
mp 414 9560 1321
mp 304 9561 1321
mp 805 9559 9562
intro 9563
intro 9564
gen 9565
mp 819 9557 9566
intro 9567
mp 822 9555 9568
intro 9569
intro 9570
gen 9571
gen 9572
mp 828 9554 9573
intro 9574
spec 92 5 1321
subst 452 5 1 1321 9576
intro 9577
gen 9578
gen 9579
mp 804 9575 9580
intro 9581
= 59 5217
imp 9583 89
all 9584
imp 9585 89
= 59 5313
imp 9587 89
all 9588
imp 9589 89
= 59 6095
imp 9591 89
all 9592
imp 9593 89
= 59 5392
imp 9595 89
all 9596
imp 9597 89
imp 9598 304
imp 9594 9599
all 9600
imp 9601 89
imp 9590 9602
imp 9603 89
imp 9604 89
imp 9586 9605
imp 9606 89
imp 9607 89
all 9608
= 59 6100
imp 9610 89
all 9611
imp 9612 89
imp 9613 419
all 9614
imp 9615 89
imp 304 9616
imp 9617 89
imp 9618 89
imp 9594 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
spec 735 872 1321
spec 9624 857 9625
= 70 4650
imp 9627 89
all 9628
imp 9629 89
= 366 5313
imp 9631 89
all 9632
imp 9633 89
= 366 5217
imp 9635 89
all 9636
imp 9637 89
mp 9604 1321 1321
intro 9639
intro 9640
mp 9606 1321 9641
intro 9642
dne 9643
mp 9601 1321 1321
intro 9645
intro 9646
mp 9603 9644 9647
intro 9648
dne 9649
spec 9600 17 9650
= 779 779
spec 9636 475 1321
refl 779
law 9654
mp 9652 9653 9655
intro 9656
mp 9638 9651 9657
= 784 784
spec 9632 142 1321
refl 784
law 9661
mp 9659 9660 9662
intro 9663
mp 9634 9658 9664
= 366 4720
imp 9666 89
all 9667
imp 9668 89
= 70 4720
imp 9670 89
all 9671
imp 9672 89
imp 452 3071
imp 536 9674
= 478 17
imp 9676 89
all 9677
imp 9678 89
imp 291 3963
imp 9679 9680
all 9681
spec 740 17 1321
spec 9682 5 9683
spec 9675 4650 9684
= 366 5392
imp 9686 89
all 9687
imp 9688 89
= 366 6095
imp 9690 89
all 9691
imp 9692 89
* 475 983
= 59 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 414
imp 9613 9699
= 70 5392
imp 9701 89
all 9702
imp 9703 89
all 9700
imp 9705 89
imp 9704 9706
= 70 6095
imp 9708 89
all 9709
imp 9710 89
imp 9707 89
imp 9712 89
imp 9711 9713
mp 9712 1321 1321
intro 9715
intro 9716
mp 9714 1321 9717
intro 9718
dne 9719
mp 9705 1321 1321
intro 9721
intro 9722
mp 9707 9720 9723
intro 9724
dne 9725
spec 9700 17 9726
mp 9693 9727 1321
mp 9689 9728 1321
mp 444 9685 9729
= 59 4914
imp 9731 89
all 9732
imp 9733 89
* 1018 1
= 9735 476
imp 9736 89
all 9737
imp 9738 89
imp 291 9739
= 5333 1020
imp 9741 89
all 9742
imp 9743 89
imp 291 9744
all 9745
spec 749 127 1321
spec 9746 1 9747
spec 9740 142 9748
imp 1334 769
imp 1496 9750
= 478 765
imp 9752 89
all 9753
imp 9754 89
all 9751
imp 9756 89
imp 9755 9757
= 478 983
imp 9759 89
all 9760
imp 9761 89
imp 9758 89
imp 9763 89
imp 9762 9764
mp 9763 1321 1321
intro 9766
intro 9767
mp 9765 1321 9768
intro 9769
dne 9770
mp 9756 1321 1321
intro 9772
intro 9773
mp 9758 9771 9774
intro 9775
dne 9776
spec 9751 1 9777
= 5442 6095
imp 9779 89
all 9780
imp 9781 89
imp 9739 291
imp 1195 9783
imp 9744 291
imp 1193 9785
all 9786
spec 755 127 1321
spec 9787 1 9788
spec 9784 765 9789
mp 9130 9790 1321
subst 3095 366 5 1321 3100
mp 9711 1321 1321
intro 9793
intro 9794
mp 9714 1321 9795
intro 9796
dne 9797
subst 9613 5 366 9792 9798
mp 9782 9791 9799
mp 1334 9778 9800
= 5442 5392
imp 9802 89
all 9803
imp 9804 89
spec 9784 475 9789
mp 9130 9806 1321
mp 9704 1321 1321
intro 9808
intro 9809
mp 9707 9720 9810
intro 9811
dne 9812
subst 9698 5 366 9792 9813
mp 9805 9807 9814
mp 769 9801 9815
mp 549 9749 9816
subst 9734 366 5 1321 9817
mp 9673 9730 9818
mp 9669 1321 9819
intro 9820
gen 9821
mp 451 9665 9822
intro 9823
dne 9824
mp 9630 1321 9825
intro 9826
gen 9827
mp 9609 9626 9828
intro 9829
dne 9830
mp 793 1321 9831
intro 9832
subst 9362 0 5 3083 3107
refl 2096
law 9835
subst 4648 2096 0 9834 9836
spec 102 1 1321
subst 291 0 2096 9837 9838
mp 793 1321 9839
intro 9840
mp 856 9833 9841
intro 9842
dne 9843
intro 9844
intro 9845
intro 9846
gen 9847
gen 9848
gen 9849
gen 9850
gen 9851
mp 801 9582 9852
intro 9853
spec 442 1 1321
= 142 208
imp 9856 89
all 9857
spec 213 127 1321
mp 9130 9859 1321
= 163 17
* 163 208
= 9862 235
* 161 208
* 127 208
= 9864 9865
= 161 127
imp 9866 9867
* 995 208
= 9869 236
= 995 5
imp 9870 9871
all 9872
spec 244 163 1321
spec 9873 17 9874
spec 9868 1 9875
* 161 1
= 9877 366
* 161 475
= 9879 1
* 634 5
* 1361 17
= 9882 1
subst 9883 161 784 5273 1321
* 5 4650
= 1 9882
* 4650 5
* 4720 17
= 9888 1
* 127 872
* 142 779
= 9891 1
* 857 142
* 784 1
* 17 511
= 9894 9895
spec 4964 127 4965
spec 9896 142 9897
* 163 142
= 9879 1309
refl 9899
law 9901
subst 9900 163 857 9330 9902
= 1 9879
* 142 70
= 9877 9905
spec 7570 5 7571
spec 9906 142 9907
subst 9904 9899 9890 9908 9902
subst 9892 9899 9893 9903 9909
subst 9892 9893 9885 9898 9910
* 127 509
* 142 1018
= 9913 511
refl 9912
law 9915
subst 9914 509 872 7506 9916
* 4720 1
* 142 478
= 9918 9919
spec 7570 142 7571
spec 9920 5 9921
subst 9889 9912 9890 9917 9922
subst 9889 9890 9885 9911 9923
= 9882 858
refl 9881
law 9926
subst 9925 634 4650 7906 9927
subst 9883 9887 9885 9924 9928
subst 9886 9881 9885 9929 9927
subst 9880 9893 9885 9898 9903
subst 9880 9885 9881 9930 9931
subst 9880 9881 784 9884 9932
subst 9878 142 208 1321 9933
mp 9863 9876 9934
mp 9861 1321 9935
intro 9936
gen 9937
mp 9858 9860 9938
intro 9939
dne 9940
mp 288 9855 9941
intro 9942
mp 444 1321 9943
intro 9944
gen 9945
mp 745 1321 9946
intro 9947
dne 9948
intro 9949
intro 9950
gen 9951
gen 9952
gen 9953
mp 756 9854 9954
intro 9955
* 634 1
= 9957 161
imp 9958 89
all 9959
imp 9960 89
spec 9959 1 1321
= 9881 1
* 142 163
= 9964 511
refl 5500
law 9966
subst 9965 70 5 1321 9967
* 1 789
= 1 9964
= 9964 1
* 127 858
* 142 857
= 9973 1
* 1 578
* 5 634
= 9976 59
refl 9975
law 9978
subst 9977 578 789 5201 9979
* 873 17
* 872 1
* 5 511
= 9982 9983
spec 85 127 5167
spec 9984 17 9985
* 366 17
* 509 127
= 9988 873
refl 9987
law 9990
subst 9989 366 873 3098 9991
= 1 9988
spec 5444 17 9537
subst 9993 9987 9972 9994 9991
subst 9974 9987 9981 9992 9995
subst 9974 9981 9975 9986 9996
subst 9974 9975 9969 9980 9997
subst 9965 70 858 3175 9967
subst 9971 9972 9969 9998 9999
subst 9970 5500 9969 10000 9967
= 9887 1
* 17 873
= 9890 1
* 858 127
spec 5432 127 5433
* 70 127
= 9899 1290
refl 10007
law 10009
subst 10008 70 858 3175 10010
= 1 9899
spec 4963 127 5447
subst 10012 10007 10003 10013 10010
subst 10004 10007 10005 10011 10014
subst 10004 10005 9969 10006 10015
= 9912 366
refl 5489
law 10018
subst 10017 366 873 3098 10019
* 4650 1
* 127 511
= 10021 10022
spec 5445 127 5446
spec 10023 1 10024
subst 10002 5489 10003 10020 10025
subst 10002 10003 9969 10016 10026
= 9881 64
refl 742
law 10029
subst 10028 578 789 5201 10030
subst 9963 5488 9969 10027 10031
subst 9963 9969 5500 10001 10032
subst 9963 5500 163 9968 10033
mp 743 9962 10034
intro 10035
mp 9961 1321 10036
intro 10037
gen 10038
mp 290 1321 10039
intro 10040
dne 10041
intro 10042
gen 10043
gen 10044
gen 10045
mp 750 9956 10046
intro 10047
= 511 17
imp 10049 89
all 10050
imp 10051 89
= 478 127
imp 10053 89
all 10054
imp 10055 89
= 5443 17
spec 10054 59 1321
= 5124 1
* 1018 5
= 10060 1
= 10060 64
refl 5442
law 10063
subst 10062 509 127 1321 10064
subst 10061 366 17 1321 10065
= 1 10060
= 9735 5126
all 5179
spec 86 142 1321
spec 10069 5 10070
spec 10068 1 10071
subst 10067 5442 5443 10072 10064
subst 10059 5442 17 10066 10073
mp 10057 10058 10074
intro 10075
mp 10056 1321 10076
intro 10077
gen 10078
mp 443 1321 10079
intro 10080
dne 10081
mp 10052 1321 10082
intro 10083
gen 10084
mp 443 1321 10085
intro 10086
dne 10087
intro 10088
intro 10089
gen 10090
gen 10091
gen 10092
mp 741 10048 10093
intro 10094
= 25 17
imp 10096 89
all 10097
imp 10098 89
imp 6623 89
all 10100
imp 10101 89
imp 3914 10102
= 25 142
imp 10104 89
all 10105
imp 10106 89
imp 10107 730
all 10108
spec 733 5 1321
spec 10109 5 10110
spec 10103 1 10111
spec 107 5 1321
mp 10099 10112 10113
gen 10114
gen 10115
mp 736 10095 10116
intro 10117
= 25 322
imp 10119 89
all 10120
imp 10121 89
imp 10122 730
all 10123
all 10124
imp 733 10125
all 10126
= 25 0
imp 10128 89
all 10129
imp 10130 89
imp 10131 730
all 10132
all 10133
ind 733
imp 414 305
all 10136
imp 10137 89
imp 92 10138
imp 10139 89
imp 10140 89
imp 304 10141
imp 10142 89
spec 728 1 1321
imp 304 3135
all 10145
imp 10146 89
imp 3134 10147
imp 10148 89
imp 10149 89
imp 291 10150
imp 10151 89
spec 299 5 1321
mp 10131 10153 1321
subst 385 5 0 10154 3082
subst 10152 0 5 10155 3233
mp 10143 10144 10156
intro 10157
intro 10158
gen 10159
gen 10160
mp 10134 10135 10161
imp 359 1757
= 367 17
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 344 10168
imp 10169 89
imp 365 10170
imp 10171 89
imp 10163 10172
imp 10173 89
imp 10174 89
all 10175
spec 406 1 1321
spec 405 5 10177
imp 2404 89
imp 566 89
all 10180
imp 1415 730
imp 1612 730
all 10183
spec 10184 1 1321
spec 10182 17 10185
= 7 246
imp 10187 89
all 10188
imp 10189 89
spec 409 1 1321
spec 408 127 10191
imp 3312 201
imp 697 10193
imp 123 1478
imp 4048 10195
all 10196
spec 140 208 1321
spec 10197 17 10198
spec 10194 322 10199
mp 10171 1321 1321
intro 10201
intro 10202
mp 10173 1321 10203
intro 10204
dne 10205
mp 365 10206 2567
mp 344 1321 1321
intro 10208
intro 10209
mp 10169 10207 10210
intro 10211
dne 10212
mp 344 10200 10213
mp 6330 10214 1321
mp 10190 10192 10215
mp 1790 10186 10216
imp 1685 89
all 10218
imp 10219 89
spec 10218 1 1321
= 17 127
imp 1194 10222
+ 478 127
= 10224 142
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 633 10229
imp 10230 89
imp 1215 10231
imp 10232 89
imp 10223 10233
imp 10234 89
imp 418 1688
all 10236
imp 10237 89
imp 549 10238
imp 10239 89
imp 10240 89
imp 414 10241
imp 10242 89
imp 10243 1685
imp 10235 10244
= 5 142
imp 1192 10246
= 184 765
imp 10248 89
all 10249
imp 10250 89
+ 2452 17
= 10252 475
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10251 10257
imp 10258 89
imp 1199 10259
imp 10260 89
imp 10247 10261
imp 10262 89
imp 414 6585
all 10264
imp 10265 89
imp 769 10266
imp 10267 89
imp 10268 89
imp 304 10269
imp 10270 89
imp 10271 1696
imp 10263 10272
all 10273
imp 2705 688
= 184 983
imp 10276 89
all 10277
imp 10278 89
+ 2488 17
= 10280 127
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 10279 10285
imp 10286 89
imp 1702 10287
imp 10288 89
imp 10275 10289
imp 10290 89
imp 6735 1731
imp 10291 10292
all 10293
all 10294
spec 722 127 1321
spec 10295 17 10296
spec 10274 5 10297
spec 10245 1 10298
mp 709 10299 1321
mp 566 10300 1321
mp 717 10221 10301
intro 10302
mp 10220 1321 10303
intro 10304
gen 10305
mp 10181 10217 10306
intro 10307
dne 10308
mp 10179 1321 10309
intro 10310
gen 10311
mp 10176 10178 10312
intro 10313
dne 10314
mp 730 1321 10315
intro 10316
subst 10152 0 5 3083 3233
mp 10143 10144 10318
intro 10319
mp 730 1321 10320
intro 10321
mp 856 10317 10322
intro 10323
dne 10324
intro 10325
gen 10326
gen 10327
intro 10328
gen 10329
mp 10127 10162 10330
mp 734 10118 10331
intro 10332
imp 549 1688
all 10334
imp 10335 89
imp 549 10336
imp 10337 89
imp 10338 89
imp 418 10339
imp 10340 89
imp 10341 1685
imp 414 1688
all 10343
imp 10344 89
imp 549 10345
imp 10346 89
imp 10347 89
imp 304 10348
imp 10349 89
imp 2412 10350
all 10351
spec 439 17 1321
spec 10352 127 10353
spec 10342 1 10354
= 487 2425
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
= 4220 4578
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10243 10341
imp 10369 10370
+ 475 998
= 10372 2489
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 549 6585
all 10380
imp 10381 89
imp 769 10382
imp 10383 89
imp 10384 89
imp 418 10385
imp 10386 89
imp 10387 10271
imp 10379 10388
all 10389
+ 142 3324
= 10391 6711
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 418 6719
all 10399
imp 10400 89
imp 1334 10401
imp 10402 89
imp 10403 89
imp 414 10404
imp 10405 89
imp 10406 6735
imp 10398 10407
all 10408
all 10409
spec 571 127 1321
spec 10410 5 10411
spec 10390 17 10412
spec 10371 1 10413
imp 1194 360
+ 478 5
= 10416 142
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 643 10421
imp 10422 89
imp 1215 10423
imp 10424 89
imp 10415 10425
imp 10426 89
= 3820 4578
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10427 10434
imp 384 2974
= 391 475
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 390 10441
imp 10442 89
imp 268 10443
imp 10444 89
imp 10436 10445
imp 10446 89
+ 765 366
= 463 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10447 10455
all 10456
spec 685 17 1321
spec 10457 127 10458
spec 10435 5 10459
mp 709 10460 1321
mp 10362 10414 10461
mp 566 10462 1321
mp 558 10355 10463
intro 10464
intro 10465
gen 10466
gen 10467
gen 10468
gen 10469
mp 723 10333 10470
intro 10471
imp 359 206
= 2720 142
imp 10474 89
imp 577 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 365 10480
imp 10481 89
imp 10473 10482
imp 10483 89
imp 10484 89
all 10485
imp 344 2702
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 268 10491
imp 10492 89
imp 596 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
spec 604 17 1321
spec 10498 5 10499
+ 475 511
= 510 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
spec 10506 1 1321
+ 5 70
+ 127 6382
= 10510 10511
spec 677 0 1321
= 463 1
+ 163 17
= 10515 1
+ 142 6373
= 1 10517
= 10517 1
= 10517 143
refl 10511
law 10521
subst 10520 6382 0 6449 10522
subst 10519 1914 127 1920 10523
subst 10518 10511 127 10524 10522
imp 359 6805
= 184 127
imp 10527 89
all 10528
imp 10529 89
+ 366 17
= 10531 142
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10530 10536
imp 10537 89
imp 365 10538
imp 10539 89
imp 10526 10540
imp 10541 89
imp 687 384
= 162 475
imp 10544 89
imp 643 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 693 10550
imp 10551 89
imp 10543 10552
imp 10553 89
imp 687 2974
= 6490 475
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 577 10560
imp 10561 89
imp 693 10562
imp 10563 89
imp 10555 10564
imp 10565 89
imp 10566 10474
imp 10554 10567
imp 1194 384
+ 1018 1
= 10570 765
imp 10571 89
imp 2486 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 1215 10577
imp 10578 89
imp 10569 10579
imp 10580 89
imp 1194 2064
= 10416 765
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 643 10587
imp 10588 89
imp 1215 10589
imp 10590 89
imp 10582 10591
imp 10592 89
imp 10593 645
imp 10581 10594
all 10595
= 579 983
imp 10597 89
imp 577 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 365 10603
imp 10604 89
imp 573 10605
imp 10606 89
imp 359 2028
= 367 983
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 344 10613
imp 10614 89
imp 365 10615
imp 10616 89
imp 10608 10617
imp 10618 89
= 345 765
imp 10619 10620
imp 10607 10621
all 10622
all 10623
spec 673 127 1321
spec 10624 17 10625
spec 10596 1 10626
spec 10568 5 10627
mp 10484 10628 1321
mp 10542 10629 1321
subst 10516 127 10511 10525 10630
+ 858 5
= 1 10515
= 10515 42
refl 391
law 10635
subst 10634 70 858 3175 10636
subst 10633 391 10632 10637 10636
+ 5 858
spec 2140 858 2141
= 463 25
refl 10510
law 10642
subst 10641 70 858 3175 10643
subst 10514 10639 10632 10640 10644
subst 10514 10632 391 10638 10645
subst 10514 391 10511 10631 10646
mp 10512 10513 10647
intro 10648
mp 679 10509 10649
intro 10650
mp 10508 1321 10651
intro 10652
gen 10653
mp 10486 10500 10654
intro 10655
dne 10656
intro 10657
gen 10658
gen 10659
gen 10660
mp 686 10472 10661
intro 10662
imp 687 359
= 922 475
imp 10665 89
imp 643 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 693 10671
imp 10672 89
imp 10664 10673
imp 10674 89
imp 10566 583
imp 10675 10676
imp 693 10677
imp 10593 648
imp 10581 10679
imp 1215 10680
all 10681
imp 10620 89
imp 344 10683
imp 10684 89
imp 10619 10685
imp 10607 10686
imp 365 10687
all 10688
all 10689
spec 667 127 1321
spec 10690 17 10691
spec 10682 5 10692
spec 10678 1 10693
mp 365 10694 2567
mp 590 10695 1321
mp 378 10696 1321
mp 346 1321 1321
intro 10698
intro 10699
mp 348 10697 10700
intro 10701
dne 10702
mp 346 1321 10703
intro 10704
+ 578 5
= 10706 1
mp 361 1321 1321
intro 10708
intro 10709
mp 377 1321 10710
intro 10711
dne 10712
mp 359 10713 1321
= 10706 13
= 578 1
spec 49 5 1321
= 578 858
refl 69
law 10719
subst 10718 17 0 1321 10720
subst 10716 8171 0 10717 10721
refl 345
law 10723
subst 10715 69 0 10722 10724
subst 10707 2 1 9386 10725
subst 10707 1 127 10714 10726
mp 346 1321 10727
intro 10728
mp 751 10705 10729
intro 10730
dne 10731
intro 10732
intro 10733
gen 10734
gen 10735
gen 10736
gen 10737
mp 674 10663 10738
intro 10739
mp 587 1321 1321
intro 10741
intro 10742
mp 589 1321 10743
intro 10744
dne 10745
mp 365 10746 1321
= 10706 142
imp 10748 89
imp 697 10749
imp 10750 89
= 698 475
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 697 10756
imp 10757 89
imp 633 10753
imp 10759 89
= 1368 765
imp 10761 89
imp 2486 10762
imp 10763 89
imp 688 89
imp 4049 10765
+ 634 5
= 10767 475
imp 10768 89
imp 6554 10769
imp 10770 89
= 3645 765
imp 10772 89
imp 2700 10773
imp 10774 89
= 2585 765
imp 10776 89
imp 2486 10777
imp 10778 89
= 142 5
imp 10780 651
imp 10781 89
imp 10779 10782
imp 10775 10783
+ 1390 127
= 10785 983
imp 10786 89
imp 2728 10787
imp 10788 89
+ 1020 1
= 10790 983
imp 10791 89
imp 4670 10792
imp 10793 89
= 475 5
imp 10795 4050
imp 10796 89
imp 10794 10797
imp 10789 10798
all 10799
= 629 980
imp 10801 89
all 10802
imp 10803 89
+ 1587 17
= 10805 980
imp 10806 89
imp 10804 10807
imp 10808 89
= 7 980
imp 10810 89
all 10811
imp 10812 89
+ 998 1
= 10814 980
imp 10815 89
imp 10813 10816
imp 10817 89
= 765 5
imp 10819 651
imp 10820 89
imp 10818 10821
imp 10809 10822
all 10823
all 10824
= 5665 1519
imp 10826 89
imp 2819 10827
imp 10828 89
= 7 1519
imp 10830 89
all 10831
imp 10832 89
+ 3324 1
= 10834 1519
imp 10835 89
imp 10833 10836
imp 10837 89
imp 10838 653
imp 10829 10839
all 10840
all 10841
all 10842
= 635 2791
imp 10844 89
imp 633 10845
imp 10846 89
= 644 2791
imp 10848 89
imp 643 10849
imp 10850 89
imp 10851 653
imp 10847 10852
all 10853
all 10854
all 10855
all 10856
spec 660 475 1321
spec 10857 142 10858
spec 10843 127 10859
spec 10825 5 10860
spec 10800 1 10861
spec 10784 17 10862
mp 10771 10863 1321
mp 10760 10864 1321
mp 688 1321 1321
intro 10866
intro 10867
mp 10766 10865 10868
intro 10869
dne 10870
subst 10764 5 17 10871 1321
intro 10872
mp 633 1321 1321
mp 10752 10874 1321
intro 10875
mp 10760 10873 10876
mp 639 1321 10877
intro 10878
gen 10879
mp 10754 1321 10880
intro 10881
dne 10882
intro 10883
mp 10755 1321 1321
intro 10885
intro 10886
mp 10757 1321 10887
intro 10888
dne 10889
mp 10755 10884 10890
intro 10891
mp 697 1321 1321
intro 10893
intro 10894
mp 10757 1321 10895
intro 10896
dne 10897
mp 697 10892 10898
intro 10899
imp 687 10246
imp 693 10758
imp 10902 89
imp 10901 10903
mp 10902 1321 1321
intro 10905
intro 10906
mp 10904 1321 10907
intro 10908
dne 10909
mp 693 10910 1321
mp 10758 10900 10911
intro 10912
mp 580 1321 1321
intro 10914
intro 10915
mp 582 1321 10916
intro 10917
dne 10918
mp 580 10913 10919
intro 10920
mp 582 1321 3029
intro 10922
dne 10923
mp 577 10921 10924
intro 10925
mp 583 10926 1321
mp 10751 1321 10927
intro 10928
gen 10929
mp 585 10747 10930
intro 10931
dne 10932
intro 10933
intro 10934
intro 10935
gen 10936
gen 10937
gen 10938
gen 10939
mp 668 10740 10940
intro 10941
= 475 208
imp 10943 89
all 10944
spec 315 142 1321
= 264 322
imp 10947 89
all 10948
imp 10949 89
= 264 246
imp 10951 89
all 10952
imp 10953 89
imp 3365 272
imp 10954 10955
spec 2045 183 2046
spec 10956 142 10957
imp 112 320
spec 190 0 1321
spec 10959 17 10960
mp 2553 10961 2560
mp 10950 10958 10962
intro 10874
intro 10964
mp 638 1321 10965
intro 10966
dne 10967
mp 633 10963 10968
mp 1215 10946 10969
= 142 17
imp 649 89
imp 10971 10972
imp 10973 89
* 208 142
+ 10975 127
= 10976 765
imp 10977 89
imp 3358 10978
imp 10979 89
* 208 17
+ 10981 5
= 10982 765
imp 10983 89
imp 188 10984
imp 10985 89
= 128 475
imp 10987 89
all 10988
imp 10989 89
= 1217 127
imp 10991 89
all 10992
imp 10993 89
imp 2672 89
all 10995
imp 10996 89
imp 10997 3366
imp 6668 10998
spec 229 142 1321
spec 10999 17 11000
= 629 183
imp 11002 89
all 11003
imp 11004 89
* 6 127
+ 11006 17
= 11007 983
+ 58 142
= 11009 983
imp 11010 1790
imp 11008 11011
imp 11005 11012
= 247 322
imp 11014 89
all 11015
imp 11016 89
* 183 5
+ 11018 127
= 11019 980
* 183 1
+ 11021 475
= 11022 980
imp 11023 219
imp 11020 11024
imp 11017 11025
all 11026
= 2769 246
imp 11028 89
all 11029
imp 11030 89
* 322 5
+ 11032 142
= 11033 1519
+ 327 17
= 11035 1519
imp 11036 219
imp 11034 11037
imp 11031 11038
all 11039
all 11040
= 615 2791
= 618 2791
imp 11043 219
imp 11042 11044
imp 613 11045
all 11046
all 11047
all 11048
= 615 2838
= 618 2838
imp 11051 219
imp 11050 11052
imp 613 11053
all 11054
all 11055
all 11056
all 11057
spec 627 765 1321
spec 11058 1 11059
spec 11049 5 11060
spec 11041 127 11061
spec 11027 17 11062
spec 11013 142 11063
mp 188 11064 1321
mp 10983 11065 1321
mp 10977 11066 1321
mp 10994 11001 11067
= 2769 183
imp 11069 89
all 11070
imp 11071 89
* 6 475
+ 11073 142
= 11074 983
+ 58 17
= 11076 983
imp 11077 10997
imp 11075 11078
imp 11072 11079
+ 6653 1
= 11081 322
imp 11082 89
all 11083
imp 11084 89
+ 11018 475
= 11086 980
+ 11021 127
= 11088 980
imp 11089 219
imp 11087 11090
imp 11085 11091
all 11092
s 983
+ 11094 1
= 11095 246
imp 11096 89
all 11097
imp 11098 89
+ 11032 765
= 11100 1519
imp 11101 11037
imp 11099 11102
all 11103
all 11104
spec 11049 127 11060
spec 11105 5 11106
spec 11093 142 11107
spec 11080 17 11108
mp 3358 11109 1321
mp 10977 11110 1321
mp 10983 11111 1321
mp 10990 11068 11112
mp 10971 1321 11113
+ 10975 5
= 10976 11115
= 1907 42
imp 11117 10971
= 2024 13
imp 11119 10795
all 11120
spec 46 127 1321
spec 11121 5 11122
spec 11118 10975 11123
= 11074 1
= 983 1
= 11007 11076
subst 2064 142 17 11113 2080
refl 10982
law 11129
subst 11127 17 142 11128 11130
= 1 11007
subst 11132 10982 765 1321 11130
subst 11126 10982 11115 11131 11133
subst 11125 765 11115 11134 1321
mp 11116 11124 11135
mp 649 11114 11136
intro 11137
intro 11138
mp 10983 1321 1321
intro 11140
intro 11141
mp 10985 1321 11142
intro 11143
dne 11144
mp 10983 11139 11145
intro 11146
mp 188 1321 1321
intro 11148
intro 11149
mp 10985 1321 11150
intro 11151
dne 11152
mp 188 11147 11153
intro 11154
+ 873 17
= 11156 983
imp 11157 89
imp 1478 11158
imp 11159 89
subst 11160 475 208 1321 1321
mp 10986 11155 11161
intro 11162
mp 10977 1321 1321
intro 11164
intro 11165
mp 10979 1321 11166
intro 11167
dne 11168
mp 10977 11163 11169
intro 11170
mp 3358 1321 1321
intro 11172
intro 11173
mp 10979 1321 11174
intro 11175
dne 11176
mp 3358 11171 11177
intro 11178
= 2769 5
imp 11180 89
all 11181
imp 11182 89
+ 1309 142
= 11184 983
imp 11185 89
imp 11183 11186
imp 11187 89
subst 11188 475 208 1321 1321
mp 10980 11179 11189
mp 10974 1321 11190
intro 11191
gen 11192
mp 10945 10970 11193
intro 11194
dne 11195
intro 11196
intro 11197
gen 11198
gen 11199
gen 11200
gen 11201
gen 11202
gen 11203
mp 661 10942 11204
intro 11205
* 609 17
+ 11207 142
s 11208
+ 11209 1
= 11210 11208
imp 11211 89
all 11212
imp 11213 89
spec 196 615 1321
* 609 5
+ 11216 127
+ 11217 1
= 11218 11208
imp 11219 89
all 11220
imp 11221 89
= 11210 11217
imp 11223 89
all 11224
imp 11225 89
* 6653 127
+ 11227 475
s 11228
+ 11229 1
* 6653 17
+ 11231 142
= 11230 11232
imp 11233 89
all 11234
imp 11235 89
+ 11232 1
= 11237 5
imp 11238 89
all 11239
imp 11240 89
= 11230 5
imp 11242 89
all 11243
imp 11244 89
imp 11241 11245
imp 11236 11246
* 11094 142
+ 11248 765
s 11249
+ 11250 1
= 11251 17
imp 11252 89
all 11253
imp 11254 89
= 11251 5
imp 11256 89
all 11257
imp 11258 89
imp 123 11259
imp 11255 11260
all 11261
s 615
spec 140 11263 1321
spec 11262 618 11264
spec 11247 615 11265
+ 11207 609
+ 11267 1
= 11268 11217
imp 11269 89
all 11270
imp 11271 89
= 11210 11267
imp 11273 89
all 11274
imp 11275 89
+ 11227 6653
= 11230 11277
imp 11278 89
all 11279
imp 11280 89
+ 11277 1
= 11282 5
imp 11283 89
all 11284
imp 11285 89
imp 11286 11245
imp 11281 11287
+ 614 246
spec 11262 11289 11264
spec 11288 618 11290
+ 11207 246
+ 11292 1
= 11293 11267
imp 11294 89
all 11295
imp 11296 89
= 11210 11292
imp 11298 89
all 11299
imp 11300 89
+ 11227 609
= 11230 11302
imp 11303 89
all 11304
imp 11305 89
+ 11302 1
= 11307 5
imp 11308 89
all 11309
imp 11310 89
imp 11311 11245
imp 11306 11312
+ 614 322
spec 11262 11314 11264
spec 11313 11289 11315
= 11263 11314
= 11209 1
imp 11318 11245
spec 125 11263 1321
spec 11319 11314 11320
= 1 11292
addS 614 127
law 11323
refl 11314
law 11325
subst 11322 11314 11263 11324 11326
mp 11317 11321 11327
mp 11301 11316 11328
+ 11207 1
= 11330 11207
imp 11331 89
all 11332
imp 11333 89
+ 11227 1
= 11335 11227
imp 11336 89
all 11337
imp 11338 89
+ 11227 5
= 11307 11340
imp 11341 89
all 11342
imp 11343 89
imp 11183 11344
imp 11339 11345
+ 11248 1
= 11347 11248
imp 11348 89
all 11349
imp 11350 89
+ 11248 17
+ 11352 1
+ 11248 5
= 11353 11354
imp 11355 89
all 11356
imp 11357 89
imp 123 11358
imp 11351 11359
all 11360
s 980
* 11362 475
+ 11363 1
= 11364 127
imp 11365 89
all 11366
imp 11367 89
+ 11363 17
+ 11369 1
= 11370 150
imp 11371 89
all 11372
imp 11373 89
imp 123 11374
imp 11368 11375
all 11376
all 11377
spec 159 614 1321
spec 11378 614 11379
spec 11361 322 11380
spec 11346 246 11381
spec 107 614 1321
mp 11334 11382 11383
mp 613 11384 1321
mp 11297 11329 11385
mp 11276 11291 11386
+ 11216 1
= 11388 11217
imp 11389 89
all 11390
imp 11391 89
= 11268 11216
imp 11393 89
all 11394
imp 11395 89
= 11282 11231
imp 11397 89
all 11398
imp 11399 89
+ 11231 1
= 11401 5
imp 11402 89
all 11403
imp 11404 89
imp 11405 11286
imp 11400 11406
+ 11248 11094
+ 11408 1
= 11409 17
imp 11410 89
all 11411
imp 11412 89
= 11409 5
imp 11414 89
all 11415
imp 11416 89
imp 123 11417
imp 11413 11418
all 11419
spec 140 11289 1321
spec 11420 617 11421
spec 11407 618 11422
* 609 183
+ 11424 1
= 11425 11216
imp 11426 89
all 11427
imp 11428 89
= 11268 11424
imp 11430 89
all 11431
imp 11432 89
* 6653 322
= 11282 11434
imp 11435 89
all 11436
imp 11437 89
+ 11434 1
= 11439 5
imp 11440 89
all 11441
imp 11442 89
imp 11443 11286
imp 11438 11444
* 246 6
spec 11420 11446 11421
spec 11445 617 11447
= 11289 11446
= 11267 1
imp 11450 11286
spec 125 11289 1321
spec 11451 11446 11452
= 1 11424
mulS 246 5
law 11455
refl 11446
law 11457
subst 11454 11446 11289 11456 11458
mp 11449 11453 11459
mp 11433 11448 11460
= 2769 609
imp 11462 89
all 11463
imp 11464 89
= 11081 6653
imp 11466 89
all 11467
imp 11468 89
* 6653 5
= 11439 11470
imp 11471 89
all 11472
imp 11473 89
imp 1478 11474
imp 11469 11475
= 11095 11094
imp 11477 89
all 11478
imp 11479 89
* 11094 17
+ 11481 1
* 11094 5
= 11482 11483
imp 11484 89
all 11485
imp 11486 89
imp 123 11487
imp 11480 11488
all 11489
+ 11362 1
= 11491 127
imp 11492 89
all 11493
imp 11494 89
* 11362 17
+ 11496 1
= 11497 163
imp 11498 89
all 11499
imp 11500 89
imp 123 11501
imp 11495 11502
all 11503
all 11504
spec 172 246 1321
spec 11505 246 11506
spec 11490 6 11507
spec 11476 1 11508
spec 107 246 1321
mp 11465 11509 11510
mp 201 11511 1321
mp 11429 11461 11512
mp 11396 11423 11513
= 618 618
spec 11390 17 1321
refl 618
law 11517
mp 11515 11516 11518
intro 11519
mp 11392 11514 11520
mp 11272 11387 11521
mp 11226 11266 11522
= 618 615
= 11217 1
imp 11525 11241
spec 125 618 1321
spec 11526 615 11527
= 1 11208
refl 615
law 11530
subst 11529 615 475 1321 11531
subst 11525 475 615 11532 1321
mp 11524 11528 11533
mp 11222 11523 11534
mp 11214 11215 11535
intro 11536
imp 219 89
spec 607 1 1321
spec 606 5 11539
mp 11538 11540 1321
mp 201 11537 11541
intro 11542
dne 11543
intro 11544
intro 11545
intro 11546
gen 11547
gen 11548
gen 11549
gen 11550
gen 11551
gen 11552
mp 628 11206 11553
intro 11554
imp 1757 89
spec 225 1 1321
spec 224 5 11557
mp 219 11558 3700
imp 650 136
spec 125 5 1321
spec 11560 1 11561
subst 1757 1 5 1321 1780
mp 119 11562 11563
mp 123 1321 11564
intro 11565
mp 11556 11559 11566
intro 11567
gen 11568
gen 11569
mp 608 11555 11570
intro 11571
imp 344 1227
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 272 11580
spec 357 5 1321
spec 11581 1 11582
spec 2557 1 2558
spec 112 1 1321
mp 112 11584 11585
subst 206 0 1 1321 2563
mp 206 1321 11587
intro 11588
mp 2555 11586 11589
mp 272 11583 11590
imp 10486 89
imp 687 206
imp 648 89
all 11594
imp 11595 89
imp 693 11596
imp 11597 89
imp 11593 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
spec 11601 5 1321
imp 583 10675
imp 648 10581
all 11606
imp 10685 10607
all 11608
all 11609
spec 594 127 1321
spec 11610 17 11611
spec 11607 5 11612
spec 11605 1 11613
mp 349 11614 1321
mp 590 11604 11615
intro 11616
mp 11603 1321 11617
intro 11618
gen 11619
mp 351 1321 11620
intro 11621
dne 11622
mp 11592 1321 11623
intro 11624
gen 11625
mp 354 11591 11626
intro 11627
dne 11628
mp 603 1321 11629
intro 11630
imp 206 3730
+ 6384 1
= 11633 17
imp 11634 89
imp 390 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 272 11640
imp 11641 89
imp 11632 11642
imp 11643 89
spec 601 0 1321
mp 11632 1321 3744
spec 8892 1 8893
mp 272 11647 1321
mp 2554 11648 4058
intro 11649
dne 11650
intro 11651
mp 11641 11646 11652
intro 11653
mp 11644 11645 11654
intro 11655
mp 603 1321 11656
intro 11657
mp 207 11631 11658
intro 11659
dne 11660
gen 11661
gen 11662
mp 605 11572 11663
intro 11664
spec 8892 17 8893
imp 201 272
imp 8891 11667
spec 2045 208 2046
spec 11668 17 11669
spec 10959 1 10960
mp 112 11671 11585
mp 320 11670 11672
mp 348 1321 10210
intro 11674
dne 11675
mp 344 11673 11676
mp 365 11666 11677
mp 2548 11678 3156
intro 11679
dne 11680
intro 11681
mp 573 1321 11682
spec 584 1 1321
mp 349 11684 1321
intro 11685
intro 11686
mp 587 11683 11687
intro 11688
intro 11689
gen 11690
gen 11691
gen 11692
gen 11693
mp 595 11665 11694
intro 11695
+ 127 69
+ 0 70
= 11697 11698
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
spec 473 1 1321
spec 472 5 11706
+ 142 69
= 11708 11698
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
+ 142 70
= 11697 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
+ 142 163
+ 475 366
= 11724 11725
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
+ 475 163
= 11733 1148
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
= 11724 1148
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11740 11747
imp 11732 11748
+ 475 509
= 11750 521
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
= 11750 512
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 519 11764
imp 11757 11765
all 11766
spec 507 1 1321
spec 506 5 11768
spec 11767 17 11769
spec 11749 0 11770
+ 127 70
= 11708 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
= 463 11725
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11740 11786
spec 531 1 1321
spec 530 17 11788
spec 11787 5 11789
imp 4027 11740
imp 2441 11791
= 366 765
imp 11793 89
all 11794
imp 11795 89
imp 2623 519
imp 11796 11797
all 11798
spec 541 1 1321
spec 540 127 11800
spec 11799 17 11801
spec 11792 5 11802
mp 555 1321 1321
intro 11804
intro 11805
mp 557 1321 11806
intro 11807
dne 11808
mp 554 11809 1774
intro 11810
dne 11811
mp 418 11803 11812
mp 486 11813 1321
mp 11779 11790 11814
mp 11723 11771 11815
spec 544 1 1321
spec 543 17 11817
mp 557 1321 8103
intro 11819
dne 11820
mp 414 11818 11821
mp 11715 11816 11822
mp 11705 11707 11823
mp 304 1321 11824
mp 418 1321 11812
imp 549 2474
all 11827
imp 11828 89
imp 2441 11829
imp 11830 89
imp 11831 89
imp 960 11832
mp 11831 1321 1321
intro 11834
intro 11835
mp 11833 1321 11836
intro 11837
dne 11838
mp 11828 1321 1321
intro 11840
intro 11841
mp 11830 11839 11842
intro 11843
dne 11844
spec 11827 1 11845
+ 475 69
= 11847 11698
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
spec 472 127 11706
= 11847 11716
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
+ 765 163
= 11863 11725
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
= 11863 1148
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11740 11877
imp 11870 11878
+ 983 509
= 11880 521
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
= 11880 512
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 519 11894
imp 11887 11895
all 11896
spec 506 127 11768
spec 11897 17 11898
spec 11879 0 11899
+ 475 70
= 11708 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
spec 11787 127 11789
= 10372 2616
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 11740
imp 2473 11917
= 366 983
imp 11919 89
all 11920
imp 11921 89
imp 6792 519
imp 11922 11923
all 11924
spec 540 142 11800
spec 11925 17 11926
spec 11918 127 11927
mp 549 11928 1321
= 4503 2616
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 6837
spec 6801 127 6802
spec 11937 17 11938
mp 4502 11939 1321
mp 10369 11929 11940
mp 11908 11909 11941
mp 11862 11900 11942
mp 414 11818 1321
mp 11715 11943 11944
mp 11854 11855 11945
mp 418 11846 11946
mp 549 11947 1321
intro 11948
intro 11949
gen 11950
mp 560 11826 11951
intro 11952
mp 563 11825 11953
intro 11954
intro 11955
intro 11956
gen 11957
gen 11958
gen 11959
gen 11960
mp 572 11696 11961
intro 11962
= 510 4166
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
+ 17 6373
= 11971 464
imp 11972 89
all 11973
imp 11974 89
spec 11968 0 1321
+ 5 6382
= 11977 11698
spec 11973 1 1321
= 11971 1
= 163 1
+ 0 163
= 1 11982
= 11982 1
= 11982 2
refl 11698
law 11986
subst 11985 70 858 3175 11987
subst 11984 3179 858 3180 11988
subst 11983 11698 858 11989 11987
subst 11981 858 11698 11990 3175
subst 3172 70 5 1321 3177
subst 650 70 11698 11991 11992
= 11971 25
refl 11977
law 11995
subst 11994 6382 0 6449 11996
subst 11980 3375 5 4264 11997
subst 11980 5 11698 11993 11998
mp 11978 11979 11999
intro 12000
mp 11975 11976 12001
intro 12002
mp 11970 1321 12003
intro 12004
gen 12005
mp 290 1321 12006
intro 12007
dne 12008
intro 12009
gen 12010
gen 12011
mp 545 11963 12012
intro 12013
= 10372 6692
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
+ 765 3324
+ 475 987
= 12022 12023
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
* 983 578
+ 475 12031
= 12032 6692
imp 12033 89
all 12034
imp 12035 89
spec 12028 69 1321
* 765 69
+ 142 12038
+ 127 5334
= 12039 12040
spec 12034 70 1321
= 12032 1
* 1089 5
+ 142 12044
* 993 17
+ 475 12046
= 12047 1
+ 127 5333
* 993 5
+ 142 12050
= 12051 1
* 1 2964
+ 12053 127
* 983 163
+ 142 12055
= 1 12056
= 12056 1
+ 127 12053
spec 1908 12053 1909
= 12056 143
= 12055 1
* 765 858
* 983 857
= 12064 1
* 1 1089
* 5 993
= 12067 59
refl 12066
law 12069
subst 12068 1089 2964 4952 12070
* 1479 17
* 1340 1
* 5 2488
= 12073 12074
spec 85 765 5167
spec 12075 17 12076
* 2452 17
* 998 127
= 12079 873
spec 4950 1 4951
refl 12078
law 12082
subst 12080 2452 1479 12081 12083
= 1 12079
spec 4980 1 4981
spec 5182 17 12086
subst 12085 12078 12063 12087 12083
subst 12065 12078 12072 12084 12088
subst 12065 12072 12066 12077 12089
subst 12065 12066 12053 12071 12090
= 12055 2488
refl 5334
law 12093
subst 12092 70 858 3175 12094
subst 12062 12063 12053 12091 12095
refl 12040
law 12097
subst 12061 5334 12053 12096 12098
subst 12058 12059 12054 12060 12099
subst 12057 12040 12054 12100 12098
= 12051 143
= 12050 1
* 5298 5
= 12104 1
* 17 1479
* 127 1340
= 12107 1
* 858 765
spec 5432 765 5433
* 70 765
* 163 983
= 12112 1504
refl 12111
law 12114
subst 12113 70 858 3175 12115
= 1 12112
spec 4963 765 5447
subst 12117 12111 12106 12118 12115
subst 12108 12111 12109 12116 12119
subst 12108 12109 12053 12110 12120
* 127 998
= 12122 366
refl 5286
law 12124
subst 12123 2452 1479 12081 12125
* 127 2488
= 5301 12127
spec 5445 765 5446
spec 12128 1 12129
subst 12105 5286 12106 12126 12130
subst 12105 12106 12053 12121 12131
= 12050 64
refl 5333
law 12134
subst 12133 1089 2964 4952 12135
subst 12103 5285 12053 12132 12136
refl 12049
law 12138
subst 12102 5333 12053 12137 12139
subst 12052 12059 12054 12060 12140
subst 12052 12054 12040 12101 12141
+ 142 64
= 4220 12143
= 1 993
refl 1089
law 12146
subst 12145 1089 475 1321 12147
subst 12144 475 1089 12148 4413
subst 4410 12049 12040 12142 12149
subst 4435 479 12040 12150 1321
+ 475 858
= 12047 12152
refl 12045
law 12154
subst 12153 1089 475 1321 12155
subst 12048 477 12040 12151 12156
+ 4943 142
= 1 12047
+ 142 4943
spec 4437 4943 4438
= 12047 1217
= 12046 1
* 2964 5
* 5298 17
= 12165 1
* 17 1308
* 127 4957
= 12168 1
* 2096 765
spec 5490 765 5491
* 69 765
* 578 983
= 12173 1504
refl 12172
law 12175
subst 12174 69 2096 5343 12176
= 1 12173
spec 5501 765 5502
subst 12178 12172 12167 12179 12176
subst 12169 12172 12170 12177 12180
subst 12169 12170 4943 12171 12181
* 17 1020
* 127 1532
= 12184 366
refl 12183
law 12186
subst 12185 1020 1308 4969 12187
spec 12128 5 12129
subst 12166 12183 12167 12188 12189
subst 12166 12167 4943 12182 12190
= 12046 858
refl 12044
law 12193
subst 12192 1089 2964 4952 12194
subst 12163 12164 4943 12191 12195
subst 12162 12044 4943 12196 12155
subst 12048 12160 12158 12161 12197
subst 12159 12045 12158 12198 12155
= 12032 1217
= 12031 1
= 12031 2488
refl 12038
law 12203
subst 12202 69 2096 5343 12204
subst 12201 4779 4943 4987 12205
refl 12039
law 12207
subst 12200 12038 4943 12206 12208
subst 12043 12160 12158 12161 12209
subst 12043 12158 12045 12199 12210
subst 12043 12045 12040 12157 12211
mp 12041 12042 12212
intro 12213
mp 12036 12037 12214
intro 12215
mp 12030 1321 12216
intro 12217
gen 12218
mp 482 1321 12219
intro 12220
dne 12221
mp 12021 1321 12222
intro 12223
gen 12224
mp 485 1321 12225
intro 12226
dne 12227
mp 4227 1321 12228
intro 12229
gen 12230
mp 535 1321 12231
intro 12232
dne 12233
intro 12234
intro 12235
gen 12236
gen 12237
gen 12238
gen 12239
mp 542 12014 12240
intro 12241
spec 10367 1 1321
= 512 510
spec 10357 5 1321
= 1 4125
refl 510
law 12247
subst 12246 510 512 1321 12248
mp 12244 12245 12249
intro 12250
mp 10359 12243 12251
intro 12252
mp 10369 1321 12253
intro 12254
gen 12255
mp 515 1321 12256
intro 12257
dne 12258
mp 10362 1321 12259
intro 12260
gen 12261
mp 518 1321 12262
intro 12263
dne 12264
intro 12265
gen 12266
gen 12267
gen 12268
mp 532 12242 12269
intro 12270
= 6710 12023
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
+ 980 4749
+ 765 4751
= 12279 12280
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
* 980 148
+ 983 12288
= 12289 12023
imp 12290 89
all 12291
imp 12292 89
spec 12285 150 1321
* 983 150
+ 765 12295
* 983 25
+ 142 12297
= 12296 12298
spec 12291 25 1321
= 12289 1
+ 4524 998
+ 983 2729
+ 12303 985
= 12304 1
+ 475 1532
+ 12306 998
+ 765 1625
+ 12308 985
= 12309 1
+ 10372 1532
+ 765 985
+ 12312 1625
= 12313 1
+ 6692 1532
+ 475 3324
+ 12316 1625
= 12317 1
+ 4957 142
+ 1504 12319
* 980 150
+ 475 12321
= 1 12322
= 12322 1
+ 1504 4957
+ 142 12325
+ 1503 5693
+ 475 12327
= 12328 1
+ 142 4957
+ 1504 12330
+ 475 5693
+ 1503 12332
+ 1503 1
= 12333 12334
spec 4437 4957 4438
refl 12331
law 12337
subst 12335 12330 12319 12336 12338
+ 475 12334
+ 1503 1217
= 12340 12341
spec 1847 1504 1848
spec 12342 4957 12343
subst 12329 12331 12320 12339 12344
= 12322 1217
= 12321 1
* 983 42
* 980 1172
= 12349 1
+ 2488 1532
+ 3324 1625
= 12352 1
+ 1504 1532
+ 1503 1625
= 12355 12334
refl 12354
law 12357
subst 12356 1532 4957 5891 12358
= 12352 7050
refl 12351
law 12361
subst 12360 2488 1504 5999 12362
subst 12353 12354 12325 12359 12363
* 980 8
+ 3324 987
= 12365 12366
spec 6244 1 6245
spec 12367 17 12368
subst 12350 12351 12325 12364 12369
= 12321 987
refl 12297
law 12372
subst 12371 25 42 8397 12373
subst 12347 12348 12325 12370 12374
refl 12298
law 12376
subst 12346 12297 12325 12375 12377
subst 12324 12326 12320 12345 12378
subst 12323 12298 12320 12379 12377
+ 1504 142
+ 12381 4957
+ 1503 475
+ 12383 5693
= 12384 1
+ 12383 1
= 12386 12341
+ 7468 5
+ 12388 1
+ 7468 8
= 12389 12390
all 12391
spec 23 1504 1321
spec 12392 142 12393
spec 12387 4957 12394
subst 12385 12331 12320 12339 12395
+ 12381 1532
+ 12383 1625
= 12398 12386
refl 12397
law 12400
subst 12399 1532 4957 5891 12401
= 12317 7050
= 12316 1
+ 142 1504
spec 4437 1504 4438
= 12316 1217
refl 6692
law 12408
subst 12407 2488 1504 5999 12409
subst 12404 12405 12381 12406 12410
refl 12315
law 12412
subst 12403 6692 12381 12411 12413
subst 12318 12397 12382 12402 12414
subst 12318 12382 12320 12396 12415
subst 12318 12320 12298 12380 12416
= 12313 7050
refl 12311
law 12419
subst 12418 10372 6692 1321 12420
subst 12314 12315 12298 12417 12421
+ 1340 5679
= 1 12313
+ 1340 475
+ 12425 4957
+ 7828 765
+ 12427 5693
= 12428 1
+ 1340 5713
+ 7828 5715
+ 7828 1
= 12431 12432
refl 12430
law 12434
subst 12433 5713 5679 5718 12435
+ 12427 1
+ 7828 1203
= 12437 12438
+ 7835 5
+ 12440 1
+ 7835 8
= 12441 12442
all 12443
spec 23 1340 1321
spec 12444 475 12445
spec 12439 4957 12446
subst 12429 12430 12423 12436 12447
+ 12425 1532
+ 12427 1625
= 12450 12437
refl 12449
law 12452
subst 12451 1532 4957 5891 12453
= 12312 1
+ 475 1340
spec 1871 1340 1872
= 12312 1203
spec 5889 5 5890
refl 10372
law 12460
subst 12458 998 1340 12459 12461
subst 12455 12456 12425 12457 12462
subst 12418 10372 12425 12463 12420
subst 12314 12449 12426 12454 12464
subst 12314 12426 12423 12448 12465
subst 12424 12311 12423 12466 12420
+ 5679 1340
+ 5912 7828
= 12469 1
+ 4957 12425
+ 5693 12432
+ 7828 5792
= 12472 12473
spec 5808 1340 5809
spec 12474 475 12475
+ 4957 12456
+ 765 7828
+ 5693 12478
= 12479 5792
refl 12477
law 12481
subst 12480 12456 12425 12457 12482
spec 5950 1340 5956
subst 12470 12477 12471 12483 12484
subst 12470 12471 12423 12476 12485
+ 5679 998
+ 5912 985
= 12488 5948
refl 12487
law 12490
subst 12489 998 1340 12459 12491
+ 1 985
= 12309 12493
= 12308 1
= 12308 1203
refl 12306
law 12497
subst 12496 1532 4957 5891 12498
subst 12495 5713 5679 5718 12499
refl 12307
law 12501
subst 12494 12306 5679 12500 12502
subst 12310 12487 12468 12492 12503
subst 12310 12468 12423 12486 12504
subst 12310 12423 12311 12467 12505
subst 12310 12311 12298 12422 12506
= 12304 12493
refl 12302
law 12509
subst 12508 4524 12306 1321 12510
subst 12305 12307 12298 12507 12511
+ 5298 765
+ 1340 12513
= 1 12304
+ 12513 1340
* 142 980
+ 12517 983
+ 12518 7828
= 12519 1
+ 1340 765
+ 5298 12521
+ 12517 12432
+ 12517 1
+ 7828 12524
= 12523 12525
* 475 1519
+ 12527 8
+ 12527 1
+ 5 12529
= 12528 12530
all 12531
spec 34 5298 1321
spec 12532 1340 12533
spec 12526 765 12534
+ 765 1340
+ 5298 12536
+ 983 7828
+ 12517 12538
= 12539 12524
spec 7659 1340 7660
refl 12537
law 12542
subst 12540 12536 12521 12541 12543
+ 12518 1
+ 12517 1432
= 12545 12546
+ 12527 5
+ 12548 1
= 12549 12528
all 12550
spec 23 5298 1321
spec 12551 765 12552
spec 12547 1340 12553
subst 12520 12537 12522 12544 12554
subst 12520 12522 12514 12535 12555
+ 12513 998
+ 12518 985
= 12558 12545
refl 12557
law 12560
subst 12559 998 1340 12459 12561
= 12303 1
+ 765 5298
spec 7659 5298 7660
= 12303 1432
spec 5889 127 5890
refl 4524
law 12568
subst 12566 993 5298 12567 12569
subst 12563 12564 12513 12565 12570
subst 12508 4524 12513 12571 12510
subst 12305 12557 12516 12562 12572
subst 12305 12516 12514 12556 12573
subst 12515 12302 12514 12574 12510
+ 1340 5298
+ 765 12576
+ 7828 12517
+ 983 12578
= 12579 1
+ 1340 12564
+ 983 12517
+ 7828 12582
= 12583 12432
refl 12581
law 12585
subst 12584 12564 12513 12565 12586
+ 983 12432
+ 7828 1432
= 12588 12589
spec 7671 1340 7672
spec 12590 5298 12591
subst 12580 12581 12514 12587 12592
= 12289 1432
= 12288 1
* 983 1172
* 980 1111
= 12597 1
+ 998 993
+ 985 2729
= 12600 1
+ 1340 993
+ 7828 2729
= 12603 12432
refl 12602
law 12605
subst 12604 993 5298 12567 12606
+ 1 2729
= 12600 12608
refl 12599
law 12610
subst 12609 998 1340 12459 12611
subst 12601 12602 12576 12607 12612
* 980 25
+ 985 987
= 12614 12615
spec 6244 5 6245
spec 12616 127 12617
subst 12598 12599 12576 12613 12618
= 12288 987
refl 12295
law 12621
subst 12620 150 1172 7768 12622
subst 12595 12596 12576 12619 12623
refl 12296
law 12625
subst 12594 12295 12576 12624 12626
subst 12301 12577 12514 12593 12627
subst 12301 12514 12302 12575 12628
subst 12301 12302 12298 12512 12629
mp 12299 12300 12630
intro 12631
mp 12293 12294 12632
intro 12633
mp 12287 1321 12634
intro 12635
gen 12636
mp 12017 1321 12637
intro 12638
dne 12639
mp 12278 1321 12640
intro 12641
gen 12642
mp 12020 1321 12643
intro 12644
dne 12645
mp 6699 1321 12646
intro 12647
gen 12648
mp 482 1321 12649
intro 12650
dne 12651
mp 6691 1321 12652
intro 12653
gen 12654
mp 485 1321 12655
intro 12656
dne 12657
intro 12658
intro 12659
gen 12660
gen 12661
gen 12662
gen 12663
mp 508 12271 12664
intro 12665
+ 127 161
= 511 12667
imp 12668 89
all 12669
imp 12670 89
= 511 161
imp 12672 89
all 12673
imp 12674 89
= 478 3922
imp 12676 89
all 12677
imp 12678 89
= 478 142
imp 12680 89
all 12681
imp 12682 89
imp 12679 12683
imp 3963 12684
imp 9321 9317
imp 4005 12686
all 12687
spec 461 127 1321
spec 12688 17 12689
spec 12685 163 12690
= 163 163
spec 12673 5 1321
refl 163
law 12694
mp 12692 12693 12695
intro 12696
mp 12675 12691 12697
= 366 463
spec 12669 1 1321
= 509 1
= 1 12667
refl 463
law 12703
subst 12702 463 464 1321 12704
+ 0 509
= 1 12706
= 12706 1
+ 0 873
spec 3 873 1321
= 12706 2
refl 464
law 12712
subst 12711 366 873 3098 12713
subst 12708 12709 873 12710 12714
subst 12707 464 873 12715 12713
subst 12701 873 464 12716 3098
subst 12701 464 463 12705 12717
mp 12699 12700 12718
intro 12719
mp 12671 12698 12720
mp 536 1321 12721
intro 12722
gen 12723
mp 467 1321 12724
intro 12725
dne 12726
mp 444 1321 12727
intro 12728
gen 12729
mp 470 1321 12730
intro 12731
dne 12732
intro 12733
gen 12734
gen 12735
mp 474 12666 12736
intro 12737
= 366 898
imp 12739 89
all 12740
imp 12741 89
= 511 18
imp 12743 89
all 12744
imp 12745 89
imp 12746 3071
imp 10052 12747
= 478 18
imp 12749 89
all 12750
imp 12751 89
imp 12752 3963
imp 9679 12753
all 12754
spec 456 17 1321
spec 12755 1 12756
spec 12748 5 12757
mp 452 12758 1321
subst 3071 8 13 2350 1321
mp 12742 12759 12760
intro 12761
intro 12762
gen 12763
gen 12764
gen 12765
mp 462 12738 12766
intro 12767
= 511 936
imp 12769 89
all 12770
= 1326 142
imp 12772 89
all 12773
imp 12774 89
spec 102 142 1321
subst 4005 0 17 3156 12776
intro 12777
+ 0 142
= 3874 12779
imp 12780 89
all 12781
imp 12782 89
= 4394 6431
imp 12784 89
all 12785
imp 12786 89
= 143 0
imp 12788 89
all 12789
imp 12790 89
imp 12787 12791
spec 8324 0 8325
spec 12792 127 12793
= 1326 12779
imp 12795 89
all 12796
imp 12797 89
+ 0 127
spec 8341 12799 8342
mp 8335 12800 8351
= 143 12779
imp 12802 89
all 12803
imp 12804 89
= 1421 475
imp 12806 89
all 12807
imp 12808 89
imp 3921 8211
imp 12809 12810
spec 8251 127 8252
spec 12811 12799 12812
mp 12775 12813 1321
= 127 12799
= 142 1
imp 12816 3921
spec 125 127 1321
spec 12817 12799 12818
= 1 12779
spec 3 127 1321
refl 12799
law 12822
subst 12820 12799 127 12821 12823
mp 12815 12819 12824
mp 12805 12814 12825
mp 12798 12801 12826
mp 12783 12794 12827
mp 6340 6420 12828
mp 359 12778 12829
intro 12830
= 2585 142
imp 12832 89
all 12833
imp 12834 89
= 1326 476
imp 12836 89
all 12837
imp 12838 89
= 1421 1089
imp 12840 89
all 12841
imp 12842 89
imp 2594 8211
imp 12843 12844
spec 8251 511 8252
spec 12845 127 12846
= 936 511
spec 8257 511 8258
subst 4094 511 936 1321 4096
mp 12848 12849 12850
mp 12839 12847 12851
= 10570 142
imp 12853 89
all 12854
imp 12855 89
= 2585 1018
imp 12857 89
all 12858
imp 12859 89
= 2590 1017
imp 12861 89
all 12862
imp 12863 89
= 3285 5
imp 12865 89
all 12866
imp 12867 89
imp 12868 2594
imp 12864 12869
= 1440 17
imp 12871 89
all 12872
imp 12873 89
= 1440 5
imp 12875 89
all 12876
imp 12877 89
imp 123 12878
imp 12874 12879
all 12880
spec 140 511 1321
spec 12881 509 12882
spec 12870 127 12883
= 2590 1020
imp 12885 89
all 12886
imp 12887 89
imp 123 12888
imp 3305 12889
= 9257 998
imp 12891 89
all 12892
imp 12893 89
imp 123 12894
imp 3309 12895
all 12896
= 1624 127
imp 12898 89
all 12899
imp 12900 89
= 3323 163
imp 12902 89
all 12903
imp 12904 89
imp 123 12905
imp 12901 12906
all 12907
all 12908
spec 172 142 1321
spec 12909 142 12910
spec 12897 1 12911
spec 12890 5 12912
spec 107 142 1321
mp 3932 12913 12914
mp 219 12915 3700
mp 12860 12884 12916
= 509 127
= 1018 1
imp 12919 12868
spec 125 509 1321
spec 12920 127 12921
mp 12918 12922 1321
mp 12856 12917 12923
mp 12835 12852 12924
mp 12775 12831 12925
mp 10056 1321 12926
intro 12927
= 2452 142
imp 12929 89
all 12930
imp 12931 89
spec 12930 1 1321
= 2425 1325
+ 1 1020
= 12935 1907
= 1020 142
imp 12936 12937
+ 1 1532
= 12939 13
= 1532 5
imp 12940 12941
all 12942
spec 46 478 1321
spec 12943 127 12944
spec 12938 142 12945
= 3980 1
+ 1018 478
+ 1017 1020
= 12949 1
* 475 25
* 765 150
= 12952 1
= 12952 2452
refl 12951
law 12955
subst 12954 25 5 1321 12956
subst 12953 476 1325 1321 12957
= 1 12952
* 765 128
+ 1017 2452
= 12960 12961
* 983 8
+ 998 2488
= 12963 12964
all 12965
spec 74 475 1321
spec 12966 17 12967
spec 12962 1 12968
subst 12959 12951 12948 12969 12956
subst 12950 12951 1325 12958 12970
= 3980 12935
= 1 1017
refl 1018
law 12974
subst 12973 1018 142 1321 12975
refl 2425
law 12977
subst 12972 142 1018 12976 12978
subst 12947 12948 1325 12971 12979
mp 12934 12946 12980
mp 10053 12933 12981
intro 12982
mp 12932 1321 12983
intro 12984
gen 12985
mp 122 1321 12986
intro 12987
dne 12988
mp 10056 1321 12989
intro 12990
mp 215 12928 12991
intro 12992
dne 12993
mp 10056 1321 12994
intro 12995
gen 12996
mp 12771 1321 12997
intro 12998
dne 12999
mp 10052 1321 13000
intro 13001
gen 13002
mp 443 1321 13003
intro 13004
dne 13005
intro 13006
intro 13007
gen 13008
gen 13009
gen 13010
mp 457 12768 13011
intro 13012
mp 424 1321 1321
intro 13014
intro 13015
mp 426 1321 13016
intro 13017
dne 13018
mp 304 1321 1321
intro 13020
intro 13021
mp 423 13019 13022
intro 13023
dne 13024
mp 304 1321 13025
mp 426 1321 8103
intro 13027
dne 13028
mp 414 1321 13029
mp 418 8096 1321
mp 414 13031 1321
intro 13032
intro 13033
gen 13034
mp 430 13030 13035
intro 13036
mp 433 13026 13037
intro 13038
intro 13039
gen 13040
gen 13041
gen 13042
mp 440 13013 13043
intro 13044
+ 2137 1
= 13046 2135
imp 13047 89
all 13048
imp 13049 89
= 4394 18
imp 13051 89
all 13052
imp 13053 89
imp 13054 3864
all 13055
spec 181 5 1321
spec 13056 1 13057
spec 179 51 13058
= 184 2135
imp 13060 89
all 13061
imp 13062 89
= 13046 183
imp 13064 89
all 13065
imp 13066 89
+ 1906 1
= 13068 322
imp 13069 89
all 13070
imp 13071 89
= 13068 5
imp 13073 89
all 13074
imp 13075 89
imp 1478 13076
imp 13072 13077
+ 1911 1
= 13079 17
imp 13080 89
all 13081
imp 13082 89
= 13079 5
imp 13084 89
all 13085
imp 13086 89
imp 123 13087
imp 13083 13088
all 13089
spec 140 2135 1321
spec 13090 6 13091
spec 13078 1992 13092
= 2135 6
imp 9085 13076
spec 125 2135 1321
spec 13095 6 13096
subst 8897 6 1200 9097 8899
subst 9085 1200 6 13098 2142
mp 13094 13097 13099
mp 13067 13093 13100
= 7 2135
imp 13102 89
all 13103
imp 13104 89
imp 201 1478
imp 11005 13106
spec 3785 208 3786
spec 13107 1992 13108
mp 188 13109 1321
= 208 1992
imp 3368 201
spec 125 208 1321
spec 13112 1992 13113
subst 3371 1992 264 3370 3387
subst 3368 264 1992 13115 3389
mp 13111 13114 13116
mp 13105 13110 13117
mp 13063 13101 13118
mp 13050 13059 13119
intro 13120
gen 13121
gen 13122
mp 410 13045 13123
intro 13124
imp 378 89
all 13126
imp 13127 89
imp 10566 89
all 13129
imp 13130 89
spec 13129 1 1321
imp 583 10566
imp 648 10593
all 13134
imp 10685 10619
all 13136
all 13137
spec 382 127 1321
spec 13138 17 13139
spec 13135 5 13140
spec 13133 1 13141
mp 349 13142 1321
mp 378 13132 13143
intro 13144
mp 13131 1321 13145
intro 13146
gen 13147
mp 351 1321 13148
intro 13149
dne 13150
mp 13128 1321 13151
intro 13152
gen 13153
mp 354 11591 13154
intro 13155
dne 13156
mp 405 1321 13157
intro 13158
= 5 5
imp 206 13160
+ 59 17
= 13162 17
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
imp 201 13167
imp 13168 89
imp 272 13169
imp 13170 89
imp 13161 13171
imp 13172 89
spec 403 5 1321
intro 3082
mp 13161 1321 13175
mp 13170 13176 11652
intro 13177
mp 13173 13174 13178
intro 13179
mp 405 1321 13180
intro 13181
mp 207 13159 13182
intro 13183
dne 13184
gen 13185
gen 13186
mp 407 13125 13187
intro 13188
mp 361 1321 11682
mp 344 1321 11676
spec 369 5 1321
mp 348 1321 10700
intro 13193
dne 13194
mp 346 13192 13195
intro 13196
mp 371 13191 13197
intro 13198
intro 13199
mp 375 13190 13200
intro 13201
intro 13202
gen 13203
gen 13204
gen 13205
gen 13206
mp 383 13189 13207
intro 13208
spec 315 1 1321
mp 272 13210 1321
imp 10480 89
all 13212
imp 13213 89
imp 10491 89
all 13215
imp 13216 89
subst 385 5 208 1321 3082
= 7 183
imp 13219 89
all 13220
imp 13221 89
+ 11021 5
= 13223 142
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 13222 13228
imp 13229 89
imp 13230 89
all 13231
spec 339 1 1321
spec 338 17 13233
+ 11032 1
= 13235 475
imp 13236 89
imp 10190 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
= 7 609
imp 13246 89
all 13247
imp 13248 89
+ 614 1
= 13250 765
imp 13251 89
imp 13249 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
spec 13258 1 1321
= 184 322
imp 13262 89
all 13263
imp 13264 89
imp 13265 13225
imp 13266 89
spec 13240 5 1321
mp 13265 1321 1321
mp 13224 13269 1321
intro 13270
mp 13267 13268 13271
intro 13272
mp 13242 13261 13273
intro 13274
mp 13260 1321 13275
intro 13276
gen 13277
mp 13226 1321 13278
intro 13279
dne 13280
intro 13281
mp 13227 1321 1321
intro 13283
intro 13284
mp 13229 1321 13285
intro 13286
dne 13287
mp 13227 13282 13288
intro 13289
mp 13222 1321 1321
intro 13291
intro 13292
mp 13229 1321 13293
intro 13294
dne 13295
mp 13222 13290 13296
intro 13297
mp 13230 13298 1321
mp 13245 1321 13299
intro 13300
gen 13301
mp 13232 13234 13302
intro 13303
dne 13304
subst 13217 208 5 13218 13305
mp 13214 1321 13306
intro 13307
gen 13308
mp 211 13211 13309
intro 13310
dne 13311
intro 13312
gen 13313
gen 13314
mp 358 13209 13315
intro 13316
= 328 183
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 326 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 338 13327
all 13328
= 13223 0
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 13222 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
ind 338
+ 58 0
= 13341 0
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 320 13346
imp 13347 89
spec 13337 0 1321
mp 320 1321 8906
* 208 0
+ 13351 0
= 13352 0
spec 13343 0 1321
* 6 0
+ 13355 0
= 13356 1
mul0 208
law 13358
add0 13351
law 13360
subst 13357 13351 0 13359 13361
mp 13353 13354 13362
intro 13363
mp 13345 13350 13364
intro 13365
mp 13348 13349 13366
intro 13367
mp 13339 13340 13368
+ 617 5
= 13370 322
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 10190 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
mp 332 1321 1321
intro 13381
intro 13382
mp 334 1321 13383
intro 13384
dne 13385
* 609 1
+ 13387 5
= 13388 246
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13249 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
= 6 322
imp 13399 89
s 183
+ 13401 1
= 13402 246
imp 13403 89
all 13404
imp 13405 89
+ 617 183
= 13407 322
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 13406 13412
imp 13413 89
spec 13396 6 1321
= 184 246
imp 13416 89
all 13417
imp 13418 89
imp 9083 89
s 322
+ 13421 1
= 13422 5
imp 13423 89
all 13424
imp 13425 89
imp 13420 13426
imp 1478 13427
spec 225 6 1321
spec 13428 322 13429
mp 13419 13430 1321
mp 13400 13431 1321
mp 13406 1321 13432
+ 327 6
= 13434 183
spec 13409 1 1321
+ 614 183
= 13437 1
s 328
+ 614 17
s 13440
= 13441 208
refl 13439
law 13443
subst 13442 328 17 1321 13444
addS 327 5
law 13446
subst 13438 13439 183 13445 13447
mp 13435 13436 13448
intro 13449
mp 13411 13433 13450
intro 13451
mp 13414 13415 13452
intro 13453
mp 13398 1321 13454
intro 13455
+ 617 0
= 13457 322
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 10954 13462
imp 13463 89
spec 13396 0 1321
spec 320 127 1321
mp 10954 1321 13466
* 322 208
+ 13468 0
= 13469 183
spec 13459 208 1321
+ 11446 0
= 13472 1
+ 327 322
= 11289 1
+ 64 183
= 3469 13476
= 1 246
subst 8897 6 322 1321 8899
refl 322
law 13480
subst 13478 322 6 13479 13481
+ 58 6
refl 13483
law 13484
subst 13477 6 322 13482 13485
subst 13475 13434 183 13448 13486
mulS 322 1
law 13488
add0 13468
law 13490
subst 13473 13468 13474 13489 13491
subst 13473 13474 183 13487 13492
mp 13470 13471 13493
intro 13494
mp 13461 13467 13495
intro 13496
mp 13464 13465 13497
intro 13498
mp 13398 1321 13499
intro 13500
mp 13400 13456 13501
intro 13502
dne 13503
mp 13398 1321 13504
intro 13505
gen 13506
mp 331 13386 13507
intro 13508
dne 13509
intro 13510
mp 326 1321 1321
intro 13512
intro 13513
mp 334 1321 13514
intro 13515
dne 13516
mp 326 13511 13517
mp 13380 1321 13518
intro 13519
gen 13520
mp 337 1321 13521
intro 13522
dne 13523
intro 13524
gen 13525
mp 13329 13369 13526
gen 13527
mp 340 13317 13528
intro 13529
gen 11672
mp 321 13530 13531
intro 13532
spec 213 1 1321
mp 207 13534 11650
intro 13535
gen 13536
mp 316 13533 13537
intro 13538
mp 102 1321 9838
spec 92 1 1321
mp 92 1321 13541
intro 3710
gen 13543
mp 307 13542 13544
intro 13545
mp 310 13540 13546
intro 13547
gen 13548
mp 314 13539 13549
intro 13550
spec 228 0 3737
mp 298 13552 1321
mp 112 13553 11585
intro 13554
gen 13555
mp 300 13551 13556
intro 13557
= 2720 17
imp 13559 89
all 13560
imp 13561 89
= 128 163
imp 13563 89
all 13564
imp 13565 89
= 143 161
imp 13567 89
all 13568
imp 13569 89
= 162 5
imp 13571 89
all 13572
imp 13573 89
imp 13574 3312
imp 13570 13575
imp 123 3921
imp 1409 13577
all 13578
spec 140 17 1321
spec 13579 70 13580
spec 13576 5 13581
= 143 509
imp 13583 89
all 13584
imp 13585 89
imp 272 13586
spec 286 17 1321
spec 13587 1 13588
mp 272 13589 11590
mp 13566 13582 13590
imp 11981 13574
spec 125 70 1321
spec 13592 5 13593
mp 288 13594 1321
mp 13562 13591 13595
intro 13596
= 163 366
subst 13598 1 0 1321 3177
subst 11981 6382 0 6449 13599
subst 650 70 0 13600 11992
mp 384 1321 13601
intro 13602
mp 207 13597 13603
mp 132 1321 13604
intro 13605
gen 13606
mp 290 1321 13607
intro 13608
dne 13609
intro 13610
intro 13611
gen 13612
gen 13613
mp 295 13558 13614
intro 13615
+ 2202 1
= 13617 69
imp 13618 89
all 13619
imp 13620 89
= 25 2202
imp 13622 89
all 13623
imp 13624 89
= 128 6361
imp 13626 89
all 13627
imp 13628 89
+ 6361 1
= 13630 5
imp 13631 89
all 13632
imp 13633 89
imp 13634 136
imp 13629 13635
spec 3867 2200 3868
spec 13636 59 13637
= 5 2200
spec 11560 2200 11561
= 1 2202
refl 2200
law 13642
subst 13641 2200 5 2215 13643
mp 13639 13640 13644
mp 13625 13638 13645
= 13630 163
imp 13647 89
all 13648
imp 13649 89
imp 272 13650
imp 3914 13651
= 162 509
imp 13653 89
all 13654
imp 13655 89
imp 123 13656
imp 3918 13657
all 13658
= 10570 163
imp 13660 89
all 13661
imp 13662 89
imp 123 13663
imp 10994 13664
all 13665
all 13666
spec 172 5 1321
spec 13667 5 13668
spec 13659 51 13669
spec 13652 1 13670
mp 10099 13671 10113
mp 272 13672 1321
mp 13621 13646 13673
intro 13674
gen 13675
gen 13676
mp 287 13616 13677
intro 13678
+ 2238 1
= 13680 69
imp 13681 89
all 13682
imp 13683 89
= 264 2238
imp 13685 89
all 13686
imp 13687 89
= 13680 5
imp 13689 89
all 13690
imp 13691 89
imp 13692 272
imp 13688 13693
spec 2045 2238 2046
spec 13694 59 13695
= 51 2238
= 51 1
imp 13698 272
spec 125 51 1321
spec 13699 2238 13700
= 1 2238
refl 2238
law 13703
subst 13702 2238 51 2252 13704
mp 13697 13701 13705
mp 13688 13696 13706
= 13680 163
imp 13708 89
all 13709
imp 13710 89
imp 272 13711
imp 365 13712
+ 5850 1
= 13714 509
imp 13715 89
all 13716
imp 13717 89
imp 123 13718
imp 693 13719
all 13720
= 13714 163
imp 13722 89
all 13723
imp 13724 89
imp 123 13725
imp 365 13726
all 13727
all 13728
spec 172 51 1321
spec 13729 5 13730
spec 13721 51 13731
spec 13713 1 13732
mp 268 13733 1321
mp 272 13734 1321
mp 13684 13707 13735
intro 13736
intro 13737
gen 13738
gen 13739
mp 280 13679 13740
intro 13741
+ 246 17
+ 13743 1
= 13744 150
imp 13745 89
all 13746
imp 13747 89
= 253 13743
imp 13749 89
all 13750
imp 13751 89
s 1563
+ 13753 1
+ 609 127
= 13754 13755
imp 13756 89
all 13757
imp 13758 89
+ 13755 1
= 13760 5
imp 13761 89
all 13762
imp 13763 89
= 13754 5
imp 13765 89
all 13766
imp 13767 89
imp 13764 13768
imp 13759 13769
s 1867
+ 13771 1
= 13772 17
imp 13773 89
all 13774
imp 13775 89
= 13772 5
imp 13777 89
all 13778
imp 13779 89
imp 123 13780
imp 13776 13781
all 13782
+ 322 5
s 150
spec 140 13785 1321
spec 13783 13784 13786
spec 13770 25 13787
= 13785 13784
= 252 1
imp 13790 13768
spec 125 13785 1321
spec 13791 13784 13792
= 1 13743
s 143
= 247 13795
spec 11 127 1321
spec 13796 5 13797
refl 13784
law 13799
subst 13794 13784 13785 13798 13800
mp 13789 13793 13801
mp 13752 13788 13802
= 2769 142
imp 13804 89
all 13805
imp 13806 89
= 13760 3922
imp 13808 89
all 13809
imp 13810 89
imp 136 13811
imp 13807 13812
= 11081 475
imp 13814 89
all 13815
imp 13816 89
+ 6653 17
+ 13818 1
= 13819 1337
imp 13820 89
all 13821
imp 13822 89
imp 123 13823
imp 13817 13824
all 13825
= 11095 127
imp 13827 89
all 13828
imp 13829 89
+ 11094 17
+ 13831 1
= 13832 150
imp 13833 89
all 13834
imp 13835 89
imp 123 13836
imp 13830 13837
all 13838
all 13839
spec 159 322 1321
spec 13840 17 13841
spec 13826 5 13842
spec 13813 1 13843
mp 251 13844 1321
mp 123 13845 1321
mp 13748 13803 13846
intro 13847
intro 13848
gen 13849
gen 13850
gen 13851
gen 13852
mp 263 13742 13853
intro 13854
imp 132 89
= 236 235
= 235 9865
imp 13858 10222
imp 1016 13859
= 9865 236
imp 13861 649
imp 3864 13862
all 13863
spec 241 5 1321
spec 13864 17 13865
spec 13860 1 13866
imp 3312 89
imp 13868 1790
spec 221 17 1321
spec 13869 5 13870
mp 13856 13871 1321
mp 727 13867 13872
* 127 6
= 1 13874
refl 235
law 13876
subst 13875 235 236 1321 13877
mp 13857 13873 13878
subst 385 5 17 13879 3082
mp 37 1321 13880
intro 13881
= 9865 235
= 127 17
imp 13883 13884
imp 147 13885
* 142 208
= 13887 236
imp 13888 10780
imp 1409 13889
all 13890
spec 241 17 1321
spec 13891 5 13892
spec 13886 1 13893
mp 132 13894 1321
mp 237 13895 1321
mp 37 1321 13896
intro 13897
mp 13856 13882 13898
intro 13899
dne 13900
intro 13901
gen 13902
gen 13903
gen 13904
mp 245 13855 13905
intro 13906
* 1 6
= 13908 0
= 142 143
= 1 1916
refl 1914
law 13912
subst 13911 1914 127 1920 13913
subst 13910 0 1 4058 13914
subst 12816 128 17 1321 13915
intro 13916
= 3469 0
= 2124 0
imp 13919 206
spec 233 64 1321
spec 13920 1 13921
= 3471 1
* 5 183
= 1 13924
mulS 1 5
law 13926
refl 13908
law 13928
subst 13925 13908 3469 13927 13929
subst 13923 13908 0 1321 13930
mp 13918 13922 13931
mp 206 13917 13932
intro 13933
+ 13874 13908
+ 13874 0
= 13935 13936
+ 1 13924
= 13938 3373
= 13924 0
imp 13939 13940
* 17 322
+ 1 13942
= 13943 13
= 13942 5
imp 13944 13945
all 13946
spec 46 13908 1321
spec 13947 0 13948
spec 13941 13874 13949
* 142 183
+ 13951 13924
= 13952 1
* 128 6
* 3922 183
= 13955 1
* 17 6
* 127 183
= 13958 1
+ 13951 0
= 1 13960
add0 13874
law 13962
refl 13936
law 13964
subst 13961 13936 13874 13963 13965
= 1 13951
refl 13874
law 13968
subst 13967 13874 13957 1321 13969
subst 13959 13874 13936 13966 13970
* 1 183
= 13955 13972
refl 13954
law 13974
subst 13973 128 17 1321 13975
subst 13956 13957 13936 13971 13976
+ 857 127
+ 64 13978
+ 1 13979
= 1 13955
* 8017 1200
+ 5 142
* 13983 2029
= 13984 1
+ 3462 13978
spec 3508 13978 3509
* 1 1200
* 127 1200
+ 13988 13989
* 5 2029
* 142 2029
+ 13991 13992
= 13993 1
+ 3462 13989
+ 3491 13992
= 13996 3506
= 13992 1
+ 127 857
spec 1908 857 1909
+ 6361 163
+ 9451 161
= 14002 1
+ 127 163
+ 142 161
= 14005 143
refl 14004
law 14007
subst 14006 163 857 9330 14008
+ 1 161
= 14002 14010
spec 53 127 1321
refl 14001
law 14013
subst 14011 6361 127 14012 14014
subst 14003 14004 13999 14009 14015
* 142 264
+ 9451 511
= 14017 14018
* 475 8
+ 476 478
= 14020 14021
all 14022
spec 74 127 1321
spec 14023 51 14024
spec 14019 5 14025
subst 13998 14001 13999 14016 14026
subst 13998 13999 13978 14000 14027
refl 13995
law 14029
subst 13997 13989 13978 14028 14030
+ 1 13992
= 13993 14032
= 13991 1
+ 52 64
+ 2200 2096
= 14036 3474
refl 14035
law 14038
subst 14037 52 1 9389 14039
= 2188 2201
spec 73 51 5839
spec 14041 5 14042
subst 14034 14035 3462 14040 14043
refl 13990
law 14045
subst 14033 13988 3462 14044 14046
subst 13994 13995 13986 14031 14047
* 13983 1
+ 59 511
= 14049 14050
spec 80 1 1321
spec 79 127 14052
spec 14051 1200 14053
subst 13985 13990 13986 14048 14054
subst 13985 13986 13980 13987 14055
* 8017 6
* 13983 183
= 14058 14049
refl 14057
law 14060
subst 14059 6 1200 9097 14061
subst 13973 128 8017 8409 13975
subst 13956 14057 13982 14062 14063
subst 13956 13982 13980 14056 14064
subst 13981 13954 13980 14065 13975
+ 13978 3462
+ 784 142
+ 14068 3491
= 14069 1
+ 64 127
+ 1 14071
+ 857 14072
+ 2096 142
+ 5 14074
+ 784 14075
= 14076 1
+ 857 14071
+ 1 14078
+ 784 14074
+ 5 14080
= 14081 8
+ 784 2124
+ 784 1
+ 2096 14084
= 14083 14085
+ 5313 8
+ 5 5314
= 14087 14088
all 14089
spec 34 857 1321
spec 14090 64 14091
spec 14086 127 14092
refl 14079
law 14094
subst 14082 14078 13979 14093 14095
+ 784 8
+ 5 14084
= 14097 14098
spec 14090 1 14091
spec 14099 14071 14100
subst 14077 14079 13980 14096 14101
+ 127 3462
+ 857 14103
+ 142 3491
+ 784 14105
= 14106 14084
= 14105 1
+ 127 64
+ 1 14109
+ 142 2096
+ 5 14111
= 14112 8
spec 1908 64 1909
refl 14110
law 14115
subst 14113 14109 14071 14114 14116
spec 4378 64 8394
subst 14108 14110 14072 14117 14118
refl 14104
law 14120
subst 14107 14103 14072 14119 14121
+ 14068 1
+ 784 143
= 14123 14124
+ 9182 1
= 14126 14087
all 14127
spec 23 857 1321
spec 14128 127 14129
spec 14125 3462 14130
subst 14070 14104 14073 14122 14131
subst 14070 14073 13980 14102 14132
+ 13978 13908
+ 14068 13924
= 14135 14123
= 13924 1
= 13924 59
subst 14138 6 1200 9097 13929
subst 14137 13988 3462 14044 14139
refl 14134
law 14141
subst 14136 13908 3462 14140 14142
= 13952 13938
= 13951 1
= 13951 511
subst 14146 6 1200 9097 13969
subst 14145 13989 13978 14028 14147
refl 13935
law 14149
subst 14144 13874 13978 14148 14150
subst 13953 14134 14067 14143 14151
subst 13953 14067 13980 14133 14152
subst 13953 13980 13954 14066 14153
subst 13953 13954 13936 13977 14154
mp 13937 13950 14155
mp 13909 13934 14156
mp 13884 1321 14157
intro 14158
gen 14159
mp 131 1321 14160
intro 14161
dne 14162
intro 14163
intro 14164
gen 14165
gen 14166
gen 14167
mp 242 13907 14168
intro 14169
+ 5 208
= 14171 0
imp 14172 8855
imp 232 14173
all 14174
= 3373 0
imp 14176 3730
ind 232
mp 14177 14178 3744
= 9 0
nz 8
law 14181
s 18
= 14183 1
+ 17 6
= 1 14185
addS 5 1
law 14187
refl 14171
law 14189
subst 14186 14171 9 14188 14190
subst 14184 14171 0 1321 14191
mp 14180 14182 14192
intro 14193
dne 14194
intro 14195
intro 14196
gen 14197
mp 14175 14179 14198
gen 14199
mp 234 14170 14200
intro 14201
spec 3785 1 3786
spec 10196 5 14203
imp 651 1478
imp 136 14205
spec 225 5 1321
spec 14206 1 14207
mp 123 14208 1321
mp 202 14209 1321
mp 201 14204 14210
mp 219 14211 1321
mp 3761 3762 14212
intro 14213
dne 14214
intro 14215
intro 14216
gen 14217
gen 14218
mp 230 14202 14219
intro 14220
mp 207 13534 1321
spec 249 1 1321
+ 246 5
= 14224 1
subst 360 17 150 4102 3155
= 14224 143
+ 51 8017
+ 127 208
+ 142 6
= 1 14230
= 14230 1
+ 127 264
+ 142 1200
= 14234 1
+ 51 128
+ 51 3922
= 14237 264
refl 14236
law 14239
subst 14238 128 8017 8409 14240
spec 1950 1 1956
subst 14235 14236 14228 14241 14242
= 14230 143
refl 14229
law 14245
subst 14244 208 264 3389 14246
subst 14232 14233 14228 14243 14247
subst 14231 14229 14228 14248 14246
+ 1823 1
+ 1826 5
= 14251 1
+ 1826 1
= 14253 1949
spec 2177 127 2178
spec 14254 1 14255
subst 14252 14236 14228 14241 14256
= 14224 13
refl 629
law 14259
subst 14258 322 1823 1930 14260
subst 14225 14250 14228 14257 14261
subst 14225 14228 14229 14249 14262
subst 14227 208 5 13218 14263
subst 14225 150 17 14226 14264
mp 4045 14223 14265
intro 14266
mp 251 1321 14267
intro 14268
gen 14269
mp 211 14222 14270
intro 14271
dne 14272
mp 4048 1321 14273
intro 14274
= 127 128
subst 14276 0 1 4058 4066
subst 4049 25 5 1321 14277
mp 37 1321 14278
intro 14279
dne 14280
mp 4048 1321 14281
intro 14282
mp 207 14275 14283
intro 14284
dne 14285
mp 4048 1321 14286
intro 14287
gen 14288
mp 122 1321 14289
intro 14290
dne 14291
intro 14292
intro 14293
gen 14294
gen 14295
mp 226 14221 14296
intro 14297
imp 201 89
= 8 183
imp 14300 89
all 14301
imp 14302 89
imp 14299 14303
all 14304
imp 221 14305
all 14306
imp 112 89
imp 14308 298
all 14309
ind 221
mp 112 1321 11585
intro 14312
dne 14313
intro 14314
gen 14315
mp 14310 14311 14316
= 8 246
imp 14318 89
all 14319
imp 14320 89
spec 190 1 1321
spec 189 17 14322
spec 13869 1 1321
imp 3312 3358
spec 190 17 1321
spec 14325 1 14326
mp 136 14327 1321
subst 3365 208 5 13218 14328
mp 4048 1321 14329
intro 14330
mp 3692 14324 14331
mp 3696 14323 14332
subst 14321 208 5 13218 14333
mp 10122 1321 14334
intro 14335
gen 14336
mp 211 14222 14337
intro 14338
dne 14339
mp 14303 1321 14340
intro 14341
= 8 322
imp 14343 89
all 14344
imp 14345 89
spec 112 6 1321
subst 14346 0 1 4058 14347
mp 14303 1321 14348
intro 14349
mp 207 14342 14350
intro 14351
dne 14352
intro 14353
gen 14354
intro 14355
gen 14356
mp 14307 14317 14357
mp 222 14298 14358
intro 14359
= 6 208
imp 14361 89
all 14362
imp 14363 89
imp 8856 14364
imp 213 14365
all 14366
imp 3730 89
imp 8904 89
all 14369
imp 14370 89
imp 14368 14371
ind 213
mp 3730 1321 2563
intro 14374
dne 14375
intro 14376
mp 14372 14373 14377
= 208 208
spec 14362 1 1321
mp 14379 14380 3391
intro 14381
intro 14382
intro 14383
gen 14384
mp 14367 14378 14385
mp 214 14360 14386
intro 14387
mp 201 14204 1321
spec 125 1 1321
spec 124 5 14390
subst 385 5 1 1321 3082
mp 1757 14391 14392
mp 219 14389 14393
mp 3761 3762 14394
intro 14395
intro 14396
gen 14397
gen 14398
mp 205 14388 14399
intro 14400
nz 1
law 14402
= 14171 3375
+ 1 6
= 14405 3373
imp 14406 8857
+ 1 183
= 14408 13
= 183 5
imp 14409 14410
all 14411
spec 46 208 1321
spec 14412 0 14413
spec 14407 5 14414
= 14185 1
+ 183 5
= 14417 1
subst 14418 5 3375 4267 1321
= 1 14417
+ 2029 5
= 14421 1
spec 2368 1 2369
subst 14422 2111 2286 2353 14423
= 14417 13
refl 7
law 14426
subst 14425 6 1200 9097 14427
subst 14418 2175 2286 14424 14428
subst 14420 7 2286 14429 14427
= 14185 25
subst 14431 208 264 3389 14190
subst 14416 2110 2286 2364 14432
subst 14416 2286 7 14430 14433
subst 14416 7 3375 14419 14434
mp 14404 14415 14435
mp 8855 14403 14436
mp 89 1321 14437
intro 14438
gen 14439
mp 194 1321 14440
intro 14441
dne 14442
intro 14443
gen 14444
mp 197 14401 14445
intro 14446
spec 11003 1 1321
= 13784 208
subst 385 5 25 4031 3082
= 13784 1
+ 51 42
s 25
= 1 13785
= 13785 1
+ 42 51
+ 1172 51
= 14457 1
+ 1 2029
spec 2112 17 2114
+ 1 2137
+ 5 1906
= 14462 8
spec 8018 51 8019
refl 14461
law 14465
subst 14463 2137 2029 14464 14466
= 3763 2358
spec 22 17 2164
spec 14468 51 14469
subst 14458 14461 14459 14467 14470
subst 14458 14459 14452 14460 14471
s 42
= 1 14457
+ 42 0
s 14475
+ 1172 0
s 14477
= 14478 208
add0 42
law 14480
refl 14476
law 14482
subst 14479 14475 42 14481 14483
addS 42 0
law 14485
subst 14458 14476 14473 14484 14486
refl 14456
law 14488
subst 14474 14456 14473 14487 14489
= 13785 208
refl 14453
law 14492
subst 14491 25 42 8397 14493
subst 14455 14473 14456 14490 14494
subst 14455 14456 14452 14472 14495
subst 14454 14453 14452 14496 14493
+ 1823 5
= 14498 1
+ 51 150
= 14500 264
refl 2355
law 14502
subst 14501 25 42 8397 14503
= 14250 14236
spec 2177 17 2178
spec 14505 1 14506
subst 14499 2355 14452 14504 14507
= 13784 13
= 322 1
= 1 1906
= 1906 1
= 1915 208
refl 9086
law 14514
subst 14513 4055 17 4065 14515
addS 17 0
law 14517
subst 14512 9086 183 14516 14518
refl 2137
law 14520
subst 14511 2137 183 14519 14521
subst 14510 2137 2029 14464 14522
refl 184
law 14524
subst 14509 183 2029 14523 14525
subst 14451 2059 14452 14508 14526
subst 14451 14452 14453 14497 14527
subst 14449 25 5 14450 14528
mp 185 14448 14529
intro 14530
mp 11005 1321 14531
intro 14532
gen 14533
mp 122 1321 14534
intro 14535
dne 14536
intro 14537
gen 14538
gen 14539
mp 191 14447 14540
intro 14541
spec 145 1 1321
+ 128 5
= 14544 18
= 4394 128
= 3922 127
imp 14546 14547
= 3934 8
= 3933 5
imp 14549 14550
all 14551
spec 40 128 1321
spec 14552 17 14553
spec 14548 5 14554
+ 3922 17
= 14556 1
+ 1 1172
+ 148 5
= 1 14559
= 14559 1
+ 1111 5
= 14562 1
+ 5 8017
spec 32 127 8716
+ 17 3922
= 14566 25
refl 2358
law 14568
subst 14567 128 8017 8409 14569
+ 17 143
= 3772 14571
spec 5820 127 5821
spec 14572 1 14573
subst 14563 2358 14564 14570 14574
subst 14563 14564 14558 14565 14575
= 14559 13
refl 174
law 14578
subst 14577 150 1172 7768 14579
subst 14561 3763 14558 14576 14580
subst 14560 174 14558 14581 14579
+ 8017 5
+ 13983 17
= 14584 1
+ 1 150
+ 5 148
= 14587 8
refl 14586
law 14589
subst 14588 150 1172 7768 14590
+ 13983 1
= 14592 4377
spec 22 127 2164
spec 14593 5 14594
subst 14585 14586 14558 14591 14595
= 14556 42
refl 14544
law 14598
subst 14597 128 8017 8409 14599
subst 14557 14583 14558 14596 14600
subst 14557 14558 174 14582 14601
subst 14557 174 18 1321 14602
mp 14545 14555 14603
mp 129 14543 14604
intro 14605
mp 147 1321 14606
intro 14607
gen 14608
mp 177 1321 14609
intro 14610
dne 14611
intro 14612
gen 14613
gen 14614
gen 14615
mp 182 14542 14616
intro 14617
+ 995 1
= 14619 161
imp 14620 89
all 14621
imp 14622 89
+ 5107 1
= 14624 995
imp 14625 89
all 14626
imp 14627 89
+ 857 511
+ 995 14629
= 14630 161
spec 14626 14629 1321
+ 784 64
+ 5107 14633
= 14634 873
= 1 1449
refl 1337
law 14637
subst 14636 1337 142 1321 14638
subst 2064 142 1337 14639 2080
* 1449 5
+ 784 14641
+ 5107 14642
* 1449 1
= 14643 14644
= 1 3922
refl 128
law 14647
subst 14646 128 17 1321 14648
subst 360 17 128 14649 3155
= 14643 1
+ 857 5313
+ 1309 14652
+ 64 14653
* 1337 128
* 1449 3922
= 1 14656
= 14656 1
* 2647 8017
+ 17 765
* 14660 13983
= 14661 1
+ 64 857
+ 1309 5313
+ 14663 14664
+ 2096 784
+ 1308 5392
+ 14666 14667
= 14668 1
+ 857 14664
+ 64 14670
+ 784 14667
+ 2096 14672
= 14673 2124
+ 784 4372
+ 1308 14084
= 14675 14676
spec 14090 1309 14091
spec 14677 5313 14678
refl 14671
law 14680
subst 14674 14670 14653 14679 14681
+ 14666 1
= 14683 14085
spec 2152 857 2153
spec 14684 14664 14685
subst 14669 14671 14654 14682 14686
* 5 8017
* 475 8017
+ 14688 14689
* 17 13983
* 765 13983
+ 14691 14692
= 14693 1
+ 14663 14689
+ 14666 14692
= 14696 14683
= 14692 1
+ 478 995
+ 1020 5107
= 14700 1
+ 1309 995
+ 1308 5107
= 14703 4372
refl 14702
law 14705
subst 14704 995 5313 7616 14706
+ 1 5107
= 14700 14708
refl 14699
law 14710
subst 14709 478 1309 4403 14711
subst 14701 14702 14664 14707 14712
* 765 8
+ 1020 2452
= 14714 14715
spec 12966 1 12967
spec 14716 127 14717
subst 14698 14699 14664 14713 14718
refl 14695
law 14720
subst 14697 14689 14664 14719 14721
+ 1 14692
= 14693 14723
= 14691 1
+ 59 857
+ 69 784
+ 1 784
= 14727 14728
refl 14726
law 14730
subst 14729 59 64 2210 14731
spec 2226 1 2227
spec 72 127 14733
subst 14725 14726 14663 14732 14734
refl 14690
law 14736
subst 14724 14688 14663 14735 14737
subst 14694 14695 14665 14722 14738
* 14660 1
+ 70 2452
= 14740 14741
* 150 1
+ 366 59
= 14743 14744
all 14745
spec 80 5 1321
spec 14746 475 14747
spec 14742 8017 14748
subst 14662 14690 14665 14739 14749
subst 14662 14665 14654 14687 14750
* 2647 128
* 14660 3922
= 14753 14740
refl 14752
law 14755
subst 14754 128 8017 8409 14756
* 1 3922
= 14656 14758
spec 1871 5 1872
refl 14655
law 14761
subst 14759 1337 2647 14760 14762
subst 14658 14752 14659 14757 14763
subst 14658 14659 14654 14751 14764
subst 14657 14655 14654 14765 14762
+ 1309 857
+ 64 14767
+ 5313 14768
+ 1308 784
+ 2096 14770
+ 5392 14771
= 14772 1
+ 5313 14767
+ 64 14774
+ 5392 14770
+ 2096 14776
= 14777 2124
= 14776 1
+ 5313 857
+ 1309 14780
+ 5392 784
+ 1308 14782
= 14783 4372
+ 5392 1
+ 1 5392
= 14785 14786
spec 15 5313 1321
spec 14787 857 14788
refl 14781
law 14790
subst 14784 14780 14652 14789 14791
+ 5392 4372
+ 1308 14785
= 14793 14794
+ 9694 8
+ 9694 1
+ 5 14797
= 14796 14798
all 14799
spec 34 5313 1321
spec 14800 1309 14801
spec 14795 857 14802
subst 14779 14781 14653 14792 14803
refl 14775
law 14805
subst 14778 14774 14653 14804 14806
+ 5392 2124
+ 2096 14785
= 14808 14809
spec 14800 64 14801
spec 14810 14767 14811
subst 14773 14775 14654 14807 14812
* 1337 1
+ 857 14814
+ 5313 14815
+ 5392 14642
= 14817 14785
= 14642 1
+ 64 1309
+ 857 14820
+ 2096 1308
+ 784 14822
= 14823 1
+ 857 1309
+ 64 14825
+ 784 1308
+ 2096 14827
= 14828 2124
= 14084 14728
spec 15 857 1321
spec 14830 1309 14831
refl 14826
law 14833
subst 14829 14825 14767 14832 14834
spec 14086 1309 14092
subst 14824 14826 14768 14835 14836
= 14642 14084
= 14641 1
* 2647 1
* 14660 5
= 14841 1
+ 59 478
+ 69 1020
= 14844 1
+ 64 478
+ 2096 1020
= 14847 2124
refl 14846
law 14849
subst 14848 478 1309 4403 14850
= 14844 12935
refl 14843
law 14853
subst 14852 59 64 2210 14854
subst 14845 14846 14820 14851 14855
spec 14742 1 14748
subst 14842 14843 14820 14856 14857
= 14641 64
refl 14814
law 14860
subst 14859 1337 2647 14760 14861
subst 14839 14840 14820 14858 14862
refl 14815
law 14864
subst 14838 14814 14820 14863 14865
subst 14819 14821 14768 14837 14866
refl 14816
law 14868
subst 14818 14815 14768 14867 14869
+ 1 14642
= 14643 14871
+ 995 14815
refl 14873
law 14874
subst 14872 995 5313 7616 14875
subst 14651 14816 14769 14870 14876
subst 14651 14769 14654 14813 14877
subst 14651 14654 14655 14766 14878
subst 14645 128 17 14650 14879
subst 14635 1337 142 14640 14880
mp 14631 14632 14881
intro 14882
mp 14628 1321 14883
intro 14884
gen 14885
mp 131 1321 14886
intro 14887
dne 14888
mp 14623 1321 14889
intro 14890
gen 14891
mp 146 1321 14892
intro 14893
dne 14894
intro 14895
intro 14896
gen 14897
gen 14898
gen 14899
gen 14900
mp 173 14618 14901
intro 14902
+ 1563 1
= 14904 148
imp 14905 89
all 14906
imp 14907 89
+ 1867 1
= 14909 1563
imp 14910 89
all 14911
imp 14912 89
+ 1563 8
= 14914 148
spec 14911 8 1321
+ 1867 18
= 14917 8017
= 14917 1450
= 14917 1
+ 5 1829
+ 1 14921
+ 1337 128
+ 1449 3922
= 1 14924
= 14924 1
+ 2647 8017
+ 14660 13983
= 14928 1
+ 1 1829
+ 5 14930
spec 32 1829 8716
+ 475 8017
+ 5 14933
+ 765 13983
+ 17 14935
= 14936 25
= 14935 1
+ 1 1563
+ 5 1867
= 14940 8
refl 14939
law 14942
subst 14941 1563 1829 1873 14943
spec 1883 1 1884
spec 1846 127 14945
subst 14938 14939 14930 14944 14946
refl 14934
law 14948
subst 14937 14933 14930 14947 14949
+ 14660 1
= 14951 5723
spec 5820 475 5821
spec 14952 8017 14953
subst 14929 14934 14931 14950 14954
subst 14929 14931 14922 14932 14955
+ 2647 128
+ 14660 3922
= 14958 14951
refl 14957
law 14960
subst 14959 128 8017 8409 14961
+ 1 3922
= 14924 14963
refl 14923
law 14965
subst 14964 1337 2647 14760 14966
subst 14926 14957 14927 14962 14967
subst 14926 14927 14922 14956 14968
subst 14925 14923 14922 14969 14966
+ 1829 13
+ 1832 898
= 14972 1
+ 1 2647
+ 127 14974
+ 5 14660
+ 142 14976
= 14977 1
+ 127 2647
+ 1 14979
+ 142 14660
+ 5 14981
= 14982 8
+ 142 25
= 14984 14571
spec 1954 5 1955
spec 14985 475 14986
refl 14980
law 14988
subst 14983 14979 14921 14987 14989
spec 4378 2647 8394
subst 14978 14980 14922 14990 14991
+ 475 13
+ 127 14993
+ 765 898
+ 142 14995
= 14996 143
= 14995 1
+ 1 1337
+ 5 1449
= 15000 8
refl 14999
law 15002
subst 15001 1337 2647 14760 15003
spec 1846 5 14945
subst 14998 14999 14974 15004 15005
refl 14994
law 15007
subst 14997 14993 14974 15006 15008
+ 1832 1
+ 142 1203
= 15010 15011
spec 1986 475 1987
spec 15012 13 15013
subst 14973 14994 14975 15009 15014
subst 14973 14975 14922 14992 15015
+ 1829 8
+ 1832 18
= 15018 15010
refl 15017
law 15020
subst 15019 8 13 2350 15021
+ 1 18
= 14917 15023
refl 14914
law 15025
subst 15024 1563 1829 1873 15026
subst 14920 15017 14971 15022 15027
subst 14920 14971 14922 15016 15028
subst 14920 14922 14923 14970 15029
subst 14919 128 17 14650 15030
subst 14918 1337 142 14640 15031
mp 14915 14916 15032
intro 15033
mp 14913 1321 15034
intro 15035
gen 15036
mp 131 1321 15037
intro 15038
dne 15039
mp 14908 1321 15040
intro 15041
gen 15042
mp 146 1321 15043
intro 15044
dne 15045
intro 15046
intro 15047
gen 15048
gen 15049
gen 15050
gen 15051
mp 160 14903 15052
intro 15053
= 4376 17
spec 10992 8 1321
+ 475 18
= 15057 1
= 15057 13
= 1 3933
refl 3922
law 15061
subst 15060 3922 127 1321 15062
subst 2974 127 3922 15063 2976
+ 1 13983
+ 3933 5
= 1 15066
= 15066 1
+ 3800 5
= 15069 1
+ 5 1907
spec 32 142 8716
+ 17 1337
= 15073 25
spec 4437 1 4438
refl 4377
law 15076
subst 15074 143 1907 15075 15077
+ 17 1217
= 3801 15079
spec 5820 142 5821
spec 15080 1 15081
subst 15070 4377 15071 15078 15082
subst 15070 15071 15065 15072 15083
= 15066 13
spec 4437 5 4438
refl 4394
law 15087
subst 15085 3922 13983 15086 15088
subst 15068 14592 15065 15084 15089
subst 15067 4394 15065 15090 15088
+ 142 13
+ 475 898
= 15093 1
+ 5 3933
= 15095 8
refl 14963
law 15097
subst 15096 3922 13983 15086 15098
spec 1847 1 1848
spec 1953 5 15100
subst 15094 14963 15065 15099 15101
= 15057 1217
refl 4376
law 15104
subst 15103 8 13 2350 15105
subst 15058 15092 15065 15102 15106
subst 15058 15065 4394 15091 15107
subst 15059 3922 127 15064 15108
subst 15058 128 17 14650 15109
mp 15055 15056 15110
intro 15111
mp 10994 1321 15112
intro 15113
gen 15114
mp 131 1321 15115
intro 15116
dne 15117
mp 3864 1321 15118
intro 15119
gen 15120
mp 131 1321 15121
intro 15122
dne 15123
intro 15124
intro 15125
gen 15126
gen 15127
gen 15128
mp 141 15054 15129
intro 15130
spec 121 0 1321
= 4055 1
subst 15133 5 1 1321 4264
mp 3736 15132 15134
intro 15135
intro 15136
gen 15137
gen 15138
mp 126 15131 15139
intro 15140
= 1992 208
spec 115 51 1321
subst 3372 264 208 3392 3370
mp 15142 15143 15144
intro 15145
gen 15146
mp 118 15141 15147
intro 15148
spec 110 1 1321
mp 3 15150 9386
intro 15151
gen 15152
mp 113 15149 15153
intro 15154
= 3373 1
spec 105 0 1321
mp 15156 15157 3379
intro 15158
gen 15159
mp 108 15155 15160
intro 15161
* 1 0
= 15163 0
spec 100 0 1321
mul0 1
law 15166
mp 15164 15165 15167
intro 15168
gen 15169
mp 103 15162 15170
intro 15171
spec 95 1 1321
mp 56 15173 2246
intro 15174
gen 15175
mp 98 15172 15176
intro 15177
spec 90 51 1321
mp 53 15179 9389
intro 15180
gen 15181
mp 93 15178 15182
intro 15183
* 69 208
* 17 236
= 15185 15186
imp 84 15187
all 15188
* 59 0
* 5 15163
= 15190 15191
ind 84
* 69 0
= 15194 1
= 6382 70
= 1 6384
refl 15163
law 15198
subst 15197 15163 0 15167 15199
refl 6384
law 15201
subst 15196 0 15163 15200 15202
= 1 6382
subst 15204 6384 0 6442 15202
subst 2554 6384 15191 15203 15205
mul0 59
law 15207
subst 15195 0 15191 15206 15208
mp 15192 15193 15209
* 578 6
= 15211 1
+ 82 69
* 578 5
+ 15214 578
= 15215 1
+ 83 69
* 127 69
+ 15218 578
= 15219 1
+ 59 5
* 17 15221
+ 69 17
* 127 15223
= 15224 366
= 1 13957
mulS 5 1
law 15227
refl 236
law 15229
subst 15226 236 15221 15228 15230
refl 15222
law 15232
subst 15225 15221 236 15231 15233
= 1 15224
* 127 345
+ 15218 366
= 15236 15237
spec 5461 59 5462
spec 15238 5 15239
subst 15235 15222 15217 15240 15233
subst 15220 15222 15186 15234 15241
= 15215 1800
refl 15213
law 15244
subst 15243 82 83 1321 15245
subst 15216 15217 15186 15242 15246
mulS 69 1
law 15248
subst 15212 15213 15186 15247 15249
intro 15250
gen 15251
mp 15189 15210 15252
gen 15253
gen 15254
mp 87 15184 15255
intro 15256
* 936 5
= 15258 1
* 1 18
* 5 936
= 15261 1
+ 858 64
+ 857 2096
= 15264 1
+ 70 64
+ 163 2096
= 15267 2720
spec 66 1 1321
spec 65 5 15269
refl 15266
law 15271
subst 15268 64 59 15270 15272
= 15264 3474
spec 65 17 15269
refl 15263
law 15276
subst 15274 858 70 15275 15277
subst 15265 15266 77 15273 15278
* 5 128
+ 857 59
= 15280 15281
spec 73 17 5839
spec 15282 5 15283
subst 15262 15263 77 15279 15284
* 936 1
* 1 936
= 15286 15287
spec 66 18 1321
spec 15288 1 15289
subst 15259 15260 77 15285 15290
gen 15291
gen 15292
gen 15293
mp 81 15257 15294
intro 15295
* 17 14171
+ 69 235
= 15297 15298
imp 72 15299
all 15300
* 5 3373
+ 59 6384
= 15302 15303
ind 72
* 17 3375
= 15306 1
= 69 1
+ 59 0
+ 69 0
= 15310 345
refl 15309
law 15312
subst 15311 0 6384 15205 15313
= 1 15310
add0 59
law 15316
subst 15315 15309 59 15317 15313
subst 15308 15309 15303 15314 15318
= 15306 70
refl 15302
law 15321
subst 15320 3373 1 3379 15322
subst 15307 59 15303 15319 15323
mp 15304 15305 15324
* 127 14185
= 15326 1
* 17 9
* 127 14183
= 15329 1
+ 68 17
* 127 18
+ 15332 127
= 15333 1
+ 71 17
+ 578 163
+ 15336 127
= 15337 1
+ 70 17
+ 69 15339
+ 163 127
+ 578 15341
= 15342 579
mulS 17 1
law 15344
subst 13875 235 15339 15345 13877
refl 15340
law 15347
subst 15343 15339 235 15346 15348
+ 15336 1
+ 578 2720
= 15350 15351
+ 10767 1
+ 634 8
= 15353 15354
all 15355
spec 23 69 1321
spec 15356 70 15357
spec 15352 17 15358
subst 15338 15340 15298 15349 15359
= 15333 8017
refl 15331
law 15362
subst 15361 68 71 1321 15363
subst 15334 15335 15298 15360 15364
mulS 17 8
law 15366
subst 15330 15331 15298 15365 15367
= 15326 366
refl 15297
law 15370
subst 15369 14171 9 14188 15371
subst 15327 15328 15298 15368 15372
intro 15373
gen 15374
mp 15301 15325 15375
gen 15376
gen 15377
mp 75 15296 15378
intro 15379
= 236 6009
imp 65 15381
all 15382
= 15163 48
ind 65
= 6384 1
subst 8172 48 0 8170 8174
subst 15386 0 48 15387 15167
mp 15384 15385 15388
= 13957 1
= 15223 1
= 1 5673
spec 62 1 1321
spec 61 5 15393
subst 15392 6009 2085 15394 6065
= 15223 42
refl 15221
law 15397
subst 15396 59 64 1321 15398
subst 15391 2085 6009 15395 15399
subst 15390 15221 6009 15400 15228
intro 15401
gen 15402
mp 15383 15389 15403
gen 15404
mp 67 15380 15405
intro 15406
* 6 208
+ 236 208
= 15408 15409
imp 61 15410
all 15411
+ 15163 0
= 13351 15413
ind 61
= 13355 1
+ 6384 0
= 1 15417
add0 15163
law 15419
refl 15413
law 15421
subst 15418 15413 15163 15420 15422
subst 2554 15163 15413 15423 15200
subst 15416 0 15413 15424 13359
mp 15414 15415 15425
* 183 6
= 15427 1
+ 11018 183
= 15429 1
+ 60 6
+ 69 5
+ 15432 183
= 15433 1
+ 60 5
s 15435
+ 15432 17
s 15437
= 15438 1
+ 15221 1
s 15440
+ 15223 5
s 15442
= 15443 1
+ 15221 208
+ 15223 6
= 15446 14405
refl 15445
law 15448
subst 15447 15221 236 15231 15449
= 1 15446
addS 15221 1
law 15452
subst 15451 15445 15441 15453 15449
subst 15444 15445 15409 15450 15454
= 15438 208
+ 15432 1
+ 345 5
= 15457 15458
+ 10706 1
+ 579 5
= 15460 15461
all 15462
spec 29 59 1321
spec 15463 1 15464
spec 15459 5 15465
refl 15436
law 15467
subst 15456 15435 15440 15466 15468
subst 15439 15441 15409 15455 15469
addS 60 5
law 15471
subst 15434 15436 15409 15470 15472
= 15429 14408
subst 15474 58 60 1321 13485
subst 15430 15431 15409 15473 15475
mulS 6 1
law 15477
subst 15428 13483 15409 15476 15478
intro 15479
gen 15480
mp 15412 15426 15481
gen 15482
mp 63 15407 15483
intro 15484
* 51 208
= 15486 208
imp 56 15487
all 15488
* 51 0
= 15490 0
ind 56
mul0 51
law 15493
mp 15491 15492 15494
* 51 6
= 15496 1
+ 55 51
+ 2240 51
= 15499 1
+ 55 0
s 15501
+ 2240 0
s 15503
= 15504 1
s 55
s 2240
= 15507 208
refl 15506
law 15509
subst 15508 55 1 1321 15510
= 15504 208
add0 55
law 15513
refl 15502
law 15515
subst 15512 15501 55 15514 15516
subst 15505 15506 208 15511 15517
addS 55 0
law 15519
subst 15500 15502 208 15518 15520
mulS 51 1
law 15522
subst 15497 15498 208 15521 15523
intro 15524
gen 15525
mp 15489 15495 15526
mp 57 15485 15527
intro 15528
= 2200 1
+ 15163 1
+ 6384 5
= 15532 1
= 15532 13
refl 15531
law 15535
subst 15534 15163 0 15167 15536
subst 15533 2 1 9386 15537
mulS 1 0
law 15539
subst 15530 15531 1 15538 15540
gen 15541
mp 54 15529 15542
intro 15543
* 0 208
= 15545 0
imp 49 15546
all 15547
* 0 0
= 15549 0
ind 49
mul0 0
law 15552
mp 15550 15551 15553
* 0 6
= 15555 1
+ 48 0
+ 8171 0
= 15558 1
add0 48
law 15560
subst 15559 48 0 1321 15561
mulS 0 1
law 15563
subst 15556 15557 0 15562 15564
intro 15565
gen 15566
mp 15548 15554 15567
mp 50 15544 15568
intro 15569
= 128 25
imp 15571 13884
= 143 8
imp 15573 10780
all 15574
spec 40 17 1321
spec 15575 5 15576
spec 15572 1 15577
= 1172 1
spec 14 5 3369
subst 15579 13 8 15580 1321
subst 4038 42 8 15581 8397
mp 36 15578 15582
intro 15583
gen 15584
gen 15585
gen 15586
mp 47 15570 15587
intro 15588
+ 17 208
= 15590 14171
imp 15591 37
imp 38 15592
all 15593
= 3375 3373
imp 15595 119
ind 38
subst 15133 3373 1 3379 1321
subst 650 3375 1 15598 4267
intro 15599
mp 15596 15597 15600
= 14453 9
inj 25 8
law 15603
+ 127 6
= 15605 1
subst 15606 14171 9 14188 1321
= 1 15605
addS 17 1
law 15609
refl 15590
law 15611
subst 15608 15590 14453 15610 15612
subst 14455 15590 9 15607 15613
mp 15602 15604 15614
mp 36 1321 15615
intro 15616
intro 15617
gen 15618
mp 15594 15601 15619
gen 15620
gen 15621
mp 41 15589 15622
intro 15623
+ 127 18
= 15625 1
= 1287 1
= 1162 8406
spec 5820 17 5821
spec 15628 1 15629
= 1287 13
spec 8018 5 8019
refl 19
law 15633
subst 15631 18 898 15632 15634
subst 15627 899 31 15630 15635
= 1 1287
= 937 8188
spec 4396 5 4397
spec 15638 1 15639
subst 15637 19 20 15640 15634
subst 15626 19 31 15636 15641
gen 15642
gen 15643
gen 15644
mp 35 15624 15645
intro 15646
+ 17 13
+ 150 17
= 1 15649
spec 4396 1 4397
spec 5819 5 15651
refl 26
law 15653
subst 15650 26 15648 15652 15654
= 15625 128
refl 20
law 15657
subst 15656 8 13 2350 15658
subst 15626 15648 26 15655 15659
subst 15627 20 26 15660 15640
gen 15661
gen 15662
gen 15663
mp 30 15647 15664
intro 15665
+ 18 208
+ 17 14171
= 15667 15668
imp 21 15669
all 15670
+ 8 0
+ 5 3373
= 15672 15673
ind 21
+ 18 0
= 15676 1
= 18 25
= 1 3375
refl 3373
law 15680
subst 15679 3373 1 3379 15681
subst 15678 1 3373 15682 4269
add0 8
law 15684
subst 15677 8 15673 15683 15685
mp 15674 15675 15686
+ 936 6
= 15688 1
s 19
s 1287
= 15691 1
s 20
s 15625
= 15694 1
+ 17 9
+ 127 14183
= 15697 128
refl 15696
law 15699
subst 15698 9 14171 14191 15700
= 1 15697
addS 17 8
law 15703
subst 15702 15696 15693 15704 15700
subst 15695 15696 15668 15701 15705
= 15691 208
refl 15690
law 15708
subst 15707 19 20 1321 15709
subst 15692 15693 15668 15706 15710
addS 18 1
law 15712
subst 15689 15690 15668 15711 15713
intro 15714
gen 15715
mp 15671 15687 15716
gen 15717
gen 15718
mp 24 15666 15719
intro 15720
+ 208 5
= 14171 15722
imp 14 15723
all 15724
= 3373 2
ind 14
= 1 6431
refl 2
law 15729
subst 15728 2 1 9386 15730
subst 3736 1 2 15731 3379
mp 15726 15727 15732
s 13
+ 6 17
= 1 15735
spec 11 1 1321
spec 10 5 15737
refl 15722
law 15739
subst 15736 15722 15734 15738 15740
= 14183 208
refl 9
law 15743
subst 15742 8 13 1321 15744
subst 14184 15734 15722 15741 15745
subst 14416 9 15722 15746 14188
intro 15747
gen 15748
mp 15725 15733 15749
gen 15750
mp 16 15721 15751
intro 15752
+ 6 208
s 14171
= 15754 15755
imp 10 15756
all 15757
+ 208 0
= 15759 3374
ind 10
+ 6 0
= 15762 1
subst 14361 1 3373 15682 3391
add0 208
law 15765
subst 15763 208 3374 15764 15766
mp 15760 15761 15767
+ 183 6
= 15769 1
s 7
s 14417
= 15772 1
s 9
s 14183
= 15775 208
refl 15774
law 15777
subst 15776 9 14171 14191 15778
= 15772 208
refl 15771
law 15781
subst 15780 7 9 1321 15782
subst 15773 15774 15755 15779 15783
addS 6 1
law 15785
subst 15770 15771 15755 15784 15786
intro 15787
gen 15788
mp 15758 15768 15789
gen 15790
mp 12 15753 15791
intro 15792
+ 0 208
= 15794 208
imp 3 15795
all 15796
= 6435 0
ind 3
mp 15798 15799 6437
+ 0 6
= 15801 1
s 2
s 6431
= 15804 208
refl 15803
law 15806
subst 15805 2 1 1321 15807
addS 0 1
law 15809
subst 15802 15803 208 15808 15810
intro 15811
gen 15812
mp 15797 15800 15813
mp 4 15793 15814"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (n0 * n1)) → False)) → False) → ((n0 + n2) = (n0 * n1))) → ((((∀ n4 : Nat, ((((n0 * n1) + n4) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((n1 + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, ((((n4 * n0) + (n5 * n1)) = n3) → False)) → False) → False)) → False) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n5 * n0) + (n6 * n1)) = n4) → False)) → False) → False)) → False))) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → ((((∃ n4 : Nat, ((n0 + n4) = (n0 * n1))) → ((n0 + n2) = (n0 * n1))) ∧ ((∃ n4 : Nat, (((n0 * n1) + n4) = n0)) → (n2 = 0))) → ((((∃ n4 : Nat, ((n1 + n4) = n2)) → ((n1 + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = n1)) → (n3 = 0))) → (((∃ n4 : Nat, (∃ n5 : Nat, (((n4 * n0) + (n5 * n1)) = n3))) → False) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → (∃ n5 : Nat, (∃ n6 : Nat, (((n5 * n0) + (n6 * n1)) = n4))))))))))))))) :=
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
