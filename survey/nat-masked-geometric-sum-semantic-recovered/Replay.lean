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
+ 83 2
* 83 33
s 91
= 90 92
imp 93 10
all 94
imp 95 10
* 2 92
+ 97 82
= 40 98
imp 99 10
all 100
imp 101 10
imp 102 10
imp 96 103
imp 104 10
v n5
* 83 106
s 107
= 85 108
imp 109 10
all 110
imp 111 10
* 2 108
+ 113 83
= 26 114
imp 115 10
all 116
imp 117 10
imp 118 10
imp 112 119
imp 120 10
* 5 33
s 122
= 25 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 14
= 40 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
* 5 106
s 137
= 32 138
imp 139 10
all 140
imp 141 10
* 2 138
+ 143 6
= 26 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 142 149
imp 150 10
v n11
* 24 152
s 153
= 32 154
imp 155 10
all 156
imp 157 10
v n12
* 2 154
+ 160 6
= 159 161
imp 162 10
all 163
imp 164 10
imp 165 10
imp 158 166
imp 167 10
+ 6 2
= 169 83
imp 170 10
all 171
imp 172 10
imp 168 173
imp 30 174
all 175
all 176
* 106 6
s 178
+ 179 2
s 24
* 181 33
s 182
= 180 183
imp 184 10
all 185
imp 186 10
* 2 183
+ 188 178
= 40 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 187 194
imp 195 10
imp 49 196
imp 30 197
all 198
all 199
+ 5 2
= 201 40
imp 202 10
all 203
imp 204 10
* 5 152
s 206
= 3 207
imp 208 10
all 209
imp 210 10
* 2 207
+ 212 0
= 159 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 211 218
imp 219 10
v n9
* 5 221
s 222
= 25 223
imp 224 10
all 225
imp 226 10
v n10
* 2 223
+ 229 14
= 228 230
imp 231 10
all 232
imp 233 10
imp 234 10
imp 227 235
imp 236 10
v n13
* 5 238
s 239
= 32 240
imp 241 10
all 242
imp 243 10
v n14
* 2 240
+ 246 6
= 245 247
imp 248 10
all 249
imp 250 10
imp 251 10
imp 244 252
imp 253 10
* 6 14
+ 0 255
s 256
+ 257 2
s 5
* 259 152
s 260
= 258 261
imp 262 10
all 263
imp 264 10
* 2 261
+ 266 256
= 159 267
imp 268 10
all 269
imp 270 10
imp 271 10
imp 265 272
imp 273 10
imp 254 274
imp 237 275
imp 220 276
imp 205 277
all 278
all 279
all 280
all 281
= 25 6
imp 283 10
all 284
imp 285 10
imp 282 286
imp 200 287
imp 177 288
imp 151 289
imp 136 290
imp 121 291
imp 105 292
imp 89 293
all 294
all 295
all 296
all 297
all 298
all 299
all 300
all 301
all 302
all 303
imp 304 10
imp 81 305
imp 306 10"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 562 112
imp 717 89
all 718
imp 719 89
s 133
+ 721 1
= 722 135
imp 723 89
all 724
imp 725 89
imp 108 726
imp 720 727
all 728
all 729
all 730
all 731
s 51
+ 733 1
= 734 5
imp 735 89
all 736
imp 737 89
* 51 364
s 739
= 216 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 0
= 512 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
* 51 112
s 754
= 734 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 51
= 127 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
= 169 127
imp 769 89
all 770
imp 771 89
v n9
* 168 773
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n10
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
= 8 51
imp 790 89
all 791
imp 792 89
imp 789 793
imp 772 794
all 795
all 796
= 7 381
imp 798 89
all 799
imp 800 89
* 1 381
+ 802 5
= 512 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 801 808
imp 809 89
s 148
+ 811 1
s 168
* 813 364
s 814
= 812 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 148
= 512 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 810 828
imp 772 829
all 830
all 831
= 562 512
imp 833 89
all 834
imp 835 89
* 561 773
s 837
= 665 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 112
= 780 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
* 561 519
s 852
= 169 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 17
= 690 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
v n11
* 561 867
s 868
= 7 869
imp 870 89
all 871
imp 872 89
v n12
* 1 869
+ 875 5
= 874 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 873 881
imp 882 89
* 5 17
+ 112 884
s 885
+ 886 1
s 561
* 888 773
s 889
= 887 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 885
= 780 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
imp 883 903
imp 866 904
imp 851 905
imp 836 906
all 907
all 908
all 909
all 910
= 113 364
imp 912 89
all 913
imp 914 89
* 283 690
s 916
= 169 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 17
= 773 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
* 283 512
s 931
= 7 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 5
= 519 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
imp 945 186
imp 930 946
imp 915 947
all 948
all 949
all 950
imp 911 951
imp 832 952
imp 797 953
imp 768 954
imp 753 955
imp 738 956
all 957
all 958
all 959
all 960
all 961
all 962
all 963
all 964
= 734 112
imp 966 89
all 967
imp 968 89
* 51 519
s 970
= 216 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 0
= 690 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
= 734 740
imp 985 89
all 986
imp 987 89
+ 745 51
= 512 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 988 994
imp 995 89
* 561 364
s 997
= 7 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 5
= 512 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
* 168 867
s 1012
= 7 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 5
= 874 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
imp 1026 793
imp 683 1027
all 1028
all 1029
* 364 5
s 1031
+ 1032 1
* 813 519
s 1034
= 1033 1035
imp 1036 89
all 1037
imp 1038 89
* 1 1035
+ 1040 1031
= 690 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
imp 699 1048
imp 683 1049
all 1050
all 1051
= 562 690
imp 1053 89
all 1054
imp 1055 89
= 665 869
imp 1057 89
all 1058
imp 1059 89
+ 875 112
= 874 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
= 169 838
imp 1069 89
all 1070
imp 1071 89
+ 843 17
= 780 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
v n13
* 561 1081
s 1082
= 7 1083
imp 1084 89
all 1085
imp 1086 89
v n14
* 1 1083
+ 1089 5
= 1088 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1087 1095
imp 1096 89
* 888 867
s 1098
= 887 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 885
= 874 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1097 1112
imp 1080 1113
imp 1068 1114
imp 1056 1115
all 1116
all 1117
all 1118
all 1119
imp 1120 186
imp 1052 1121
imp 1030 1122
imp 1011 1123
imp 866 1124
imp 996 1125
imp 984 1126
imp 969 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
all 1134
all 1135
all 1136
all 1137
hyp
mp 716 1139 1139
mp 1138 1140 1139
intro 1141
intro 1142
= 128 127
imp 1144 89
all 1145
imp 1146 89
+ 364 1
= 1148 364
imp 1149 89
all 1150
imp 1151 89
* 563 690
s 1153
= 665 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 112
= 773 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
* 563 512
s 1168
= 7 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 5
= 519 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
= 665 5
imp 1183 89
all 1184
imp 1185 89
imp 1182 1186
imp 1167 1187
imp 1152 1188
+ 512 1
= 1190 512
imp 1191 89
all 1192
imp 1193 89
s 512
* 1195 773
s 1196
= 169 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 17
= 780 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
* 1195 519
s 1211
= 7 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 5
= 690 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
imp 1225 186
imp 1210 1226
imp 1194 1227
all 1228
= 113 519
imp 1230 89
all 1231
imp 1232 89
* 283 780
s 1234
= 169 1235
imp 1236 89
all 1237
imp 1238 89
* 1 1235
+ 1240 17
= 867 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1239 1246
imp 1247 89
= 7 917
imp 1249 89
all 1250
imp 1251 89
+ 922 5
= 773 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1252 1258
imp 1259 89
imp 1260 186
imp 1248 1261
imp 1233 1262
all 1263
all 1264
* 51 690
s 1266
= 216 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 0
= 773 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
* 51 512
s 1281
= 734 1282
imp 1283 89
all 1284
imp 1285 89
* 1 1282
+ 1287 51
= 519 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1286 1293
imp 1294 89
= 169 519
imp 1296 89
all 1297
imp 1298 89
* 168 874
s 1300
= 7 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 5
= 1081 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
imp 1314 793
imp 1299 1315
all 1316
all 1317
* 168 690
s 1319
= 7 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 5
= 773 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
* 813 690
s 1334
= 812 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 148
= 773 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 1333 1348
imp 1299 1349
all 1350
all 1351
= 562 773
imp 1353 89
all 1354
imp 1355 89
* 561 874
s 1357
= 665 1358
imp 1359 89
all 1360
imp 1361 89
* 1 1358
+ 1363 112
= 1081 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1362 1369
imp 1370 89
* 561 780
s 1372
= 169 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 17
= 867 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
* 561 1088
s 1387
= 7 1388
imp 1389 89
all 1390
imp 1391 89
v n15
* 1 1388
+ 1394 5
= 1393 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1392 1400
imp 1401 89
* 888 874
s 1403
= 887 1404
imp 1405 89
all 1406
imp 1407 89
* 1 1404
+ 1409 885
= 1081 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1408 1415
imp 1416 89
imp 1402 1417
imp 1386 1418
imp 1371 1419
imp 1356 1420
all 1421
all 1422
all 1423
all 1424
= 113 690
imp 1426 89
all 1427
imp 1428 89
* 283 867
s 1430
= 169 1431
imp 1432 89
all 1433
imp 1434 89
* 1 1431
+ 1436 17
= 874 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1435 1442
imp 1443 89
* 283 773
s 1445
= 7 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 5
= 780 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
imp 1459 186
imp 1444 1460
imp 1429 1461
all 1462
all 1463
all 1464
imp 1425 1465
imp 1352 1466
imp 1318 1467
imp 1295 1468
imp 1280 1469
imp 738 1470
* 51 773
s 1472
= 216 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 0
= 780 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
= 734 971
imp 1487 89
all 1488
imp 1489 89
+ 976 51
= 690 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
* 168 1081
s 1499
= 7 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 5
= 1088 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
imp 1513 793
imp 772 1514
all 1515
all 1516
* 813 773
s 1518
= 812 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 148
= 780 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
imp 789 1532
imp 772 1533
all 1534
all 1535
= 665 1083
imp 1537 89
all 1538
imp 1539 89
+ 1089 112
= 1088 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
= 169 869
imp 1549 89
all 1550
imp 1551 89
+ 875 17
= 874 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
* 561 1393
s 1561
= 7 1562
imp 1563 89
all 1564
imp 1565 89
v n16
* 1 1562
+ 1568 5
= 1567 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1566 1574
imp 1575 89
* 888 1081
s 1577
= 887 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 885
= 1088 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1576 1591
imp 1560 1592
imp 1548 1593
imp 836 1594
all 1595
all 1596
all 1597
all 1598
* 283 874
s 1600
= 169 1601
imp 1602 89
all 1603
imp 1604 89
* 1 1601
+ 1606 17
= 1081 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1605 1612
imp 1613 89
= 7 1235
imp 1615 89
all 1616
imp 1617 89
+ 1240 5
= 867 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1626 186
imp 1614 1627
imp 915 1628
all 1629
all 1630
all 1631
imp 1599 1632
imp 1536 1633
imp 1517 1634
imp 1498 1635
imp 1486 1636
imp 738 1637
all 1638
* 51 780
s 1640
= 216 1641
imp 1642 89
all 1643
imp 1644 89
* 1 1641
+ 1646 0
= 867 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1645 1652
imp 1653 89
= 773 761
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 759 1659
imp 1660 89
* 168 1088
s 1662
= 7 1663
imp 1664 89
all 1665
imp 1666 89
* 1 1663
+ 1668 5
= 1393 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1667 1674
imp 1675 89
imp 1676 793
imp 772 1677
all 1678
all 1679
= 867 803
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 801 1685
imp 1686 89
= 867 821
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 819 1692
imp 1693 89
imp 1687 1694
imp 772 1695
all 1696
all 1697
= 665 1388
imp 1699 89
all 1700
imp 1701 89
+ 1394 112
= 1393 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1702 1708
imp 1709 89
= 1081 859
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 857 1715
imp 1716 89
* 561 1567
s 1718
= 7 1719
imp 1720 89
all 1721
imp 1722 89
v n17
* 1 1719
+ 1725 5
= 1724 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1723 1731
imp 1732 89
* 888 1088
s 1734
= 887 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 885
= 1393 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
imp 1733 1748
imp 1717 1749
imp 1710 1750
imp 836 1751
all 1752
all 1753
all 1754
all 1755
* 283 1081
s 1757
= 169 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 17
= 1088 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
= 874 938
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 936 1776
imp 1777 89
imp 1778 186
imp 1771 1779
imp 915 1780
all 1781
all 1782
all 1783
imp 1756 1784
imp 1698 1785
imp 1680 1786
imp 1661 1787
imp 1654 1788
imp 738 1789
all 1790
all 1791
* 51 867
s 1793
= 216 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 0
= 874 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
* 168 1393
s 1808
= 7 1809
imp 1810 89
all 1811
imp 1812 89
* 1 1809
+ 1814 5
= 1567 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1813 1820
imp 1821 89
imp 1822 793
imp 772 1823
all 1824
all 1825
= 665 1562
imp 1827 89
all 1828
imp 1829 89
+ 1568 112
= 1567 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1837 89
* 561 1724
s 1839
= 7 1840
imp 1841 89
all 1842
imp 1843 89
v n18
* 1 1840
+ 1846 5
= 1845 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1844 1852
imp 1853 89
* 888 1393
s 1855
= 887 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 885
= 1567 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
imp 1854 1869
imp 866 1870
imp 1838 1871
imp 836 1872
all 1873
all 1874
all 1875
all 1876
* 283 1088
s 1878
= 169 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 17
= 1393 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
imp 1892 946
imp 915 1893
all 1894
all 1895
all 1896
imp 1877 1897
imp 832 1898
imp 1826 1899
imp 768 1900
imp 1807 1901
imp 738 1902
all 1903
all 1904
all 1905
= 1081 746
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 744 1911
imp 1912 89
* 168 1567
s 1914
= 7 1915
imp 1916 89
all 1917
imp 1918 89
* 1 1915
+ 1920 5
= 1724 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1919 1926
imp 1927 89
imp 1928 793
imp 772 1929
all 1930
all 1931
= 1724 844
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 842 1937
imp 1938 89
* 561 1845
s 1940
= 7 1941
imp 1942 89
all 1943
imp 1944 89
v n19
* 1 1941
+ 1947 5
= 1946 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1945 1953
imp 1954 89
= 1724 896
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 894 1960
imp 1961 89
imp 1955 1962
imp 866 1963
imp 1939 1964
imp 836 1965
all 1966
all 1967
all 1968
all 1969
= 1567 923
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 921 1975
imp 1976 89
imp 1977 946
imp 915 1978
all 1979
all 1980
all 1981
imp 1970 1982
imp 832 1983
imp 1932 1984
imp 768 1985
imp 1913 1986
imp 738 1987
all 1988
all 1989
all 1990
all 1991
* 168 1724
s 1993
= 7 1994
imp 1995 89
all 1996
imp 1997 89
* 1 1994
+ 1999 5
= 1845 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1998 2005
imp 2006 89
imp 2007 793
imp 772 2008
all 2009
all 2010
* 561 1946
s 2012
= 7 2013
imp 2014 89
all 2015
imp 2016 89
v n20
* 1 2013
+ 2019 5
= 2018 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2017 2025
imp 2026 89
imp 2027 903
imp 866 2028
imp 851 2029
imp 836 2030
all 2031
all 2032
all 2033
all 2034
imp 2035 951
imp 832 2036
imp 2011 2037
imp 768 2038
imp 753 2039
imp 738 2040
all 2041
all 2042
all 2043
all 2044
all 2045
= 1946 782
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 779 2051
imp 2052 89
imp 2053 793
imp 772 2054
all 2055
all 2056
v n21
= 2058 876
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 873 2063
imp 2064 89
imp 2065 903
imp 866 2066
imp 851 2067
imp 836 2068
all 2069
all 2070
all 2071
all 2072
imp 2073 951
imp 832 2074
imp 2057 2075
imp 768 2076
imp 753 2077
imp 738 2078
all 2079
all 2080
all 2081
all 2082
all 2083
all 2084
spec 964 773 1139
spec 2085 690 2086
spec 2046 519 2087
spec 1992 512 2088
spec 1906 364 2089
spec 1792 127 2090
spec 1639 112 2091
spec 1471 17 2092
mp 969 2093 1139
mp 984 2094 1139
mp 996 2095 1139
mp 1030 2096 1139
mp 1052 2097 1139
mp 1120 2098 1139
spec 1265 112 2099
spec 1229 5 2100
spec 1189 1 2101
spec 92 112 1139
mp 1147 2102 2103
mp 866 2104 1139
mp 1011 2105 1139
intro 2106
intro 2107
intro 2108
intro 2109
intro 2110
intro 2111
intro 2112
intro 2113
gen 2114
gen 2115
gen 2116
gen 2117
gen 2118
gen 2119
gen 2120
gen 2121
gen 2122
gen 2123
mp 1138 1143 2124
intro 2125
= 665 364
imp 2127 89
all 2128
imp 2129 89
s 283
* 2131 690
s 2132
= 169 2133
imp 2134 89
all 2135
imp 2136 89
* 1 2133
+ 2138 17
= 773 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2137 2144
imp 2145 89
* 2131 512
s 2147
= 7 2148
imp 2149 89
all 2150
imp 2151 89
* 1 2148
+ 2153 5
= 519 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2152 2159
imp 2160 89
imp 2161 186
imp 2146 2162
imp 2130 2163
all 2164
all 2165
imp 950 2166
all 2167
= 2 127
imp 2169 89
all 2170
imp 2171 89
= 169 971
imp 2173 89
all 2174
imp 2175 89
+ 976 17
= 690 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2176 2182
imp 2183 89
= 7 740
imp 2185 89
all 2186
imp 2187 89
+ 745 5
= 512 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 2196 186
imp 2184 2197
imp 2172 2198
all 2199
all 2200
ind 950
= 1 17
= 665 1267
imp 2204 89
all 2205
imp 2206 89
+ 1272 112
= 773 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2207 2213
imp 2214 89
= 7 1267
imp 2216 89
all 2217
imp 2218 89
+ 1272 5
= 773 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2219 2225
imp 2226 89
= 17 1
imp 2227 2228
imp 2215 2229
= 169 1473
imp 2231 89
all 2232
imp 2233 89
+ 1478 17
= 780 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
= 7 1473
imp 2243 89
all 2244
imp 2245 89
+ 1478 5
= 780 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 2254 104
imp 2242 2255
all 2256
imp 1626 104
imp 1248 2258
all 2259
all 2260
= 874 462
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 460 2266
imp 2267 89
= 874 617
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 616 2273
imp 2274 89
imp 2275 104
imp 2268 2276
all 2277
all 2278
all 2279
spec 630 519 1139
spec 2280 512 2281
spec 2261 0 2282
spec 2257 5 2283
spec 2230 0 2284
mp 2184 2285 1139
mp 984 2286 1139
refl 5
law 2288
subst 2203 5 0 2287 2289
= 1 5
= 169 1282
imp 2292 89
all 2293
imp 2294 89
+ 1287 17
= 519 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
= 7 1282
imp 2304 89
all 2305
imp 2306 89
+ 1287 5
= 519 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2307 2313
imp 2314 89
imp 2315 104
imp 2303 2316
= 7 971
imp 2318 89
all 2319
imp 2320 89
+ 976 5
= 690 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 104
imp 2184 2330
all 2331
imp 1260 104
imp 930 2333
all 2334
all 2335
= 780 462
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 460 2341
imp 2342 89
= 780 617
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 616 2348
imp 2349 89
imp 2350 104
imp 2343 2351
all 2352
all 2353
all 2354
spec 630 364 1139
spec 2355 127 2356
spec 2336 0 2357
spec 2332 1 2358
spec 2317 51 2359
mp 2196 2360 1139
mp 996 2361 1139
refl 1
law 2363
subst 2291 1 51 2362 2364
spec 220 0 1139
subst 229 51 1 2365 2366
subst 379 0 5 2290 2367
intro 2368
intro 2369
intro 2370
gen 2371
gen 2372
mp 2201 2202 2373
= 7 838
imp 2375 89
all 2376
imp 2377 89
+ 843 5
= 780 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 2386 89
all 2387
* 168 780
s 2389
= 7 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 5
= 867 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
= 874 318
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 307 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
all 2416
spec 335 690 1139
spec 2417 519 2418
spec 2406 17 2419
= 665 17
imp 2421 89
all 2422
imp 2423 89
= 7 1154
imp 2425 89
all 2426
imp 2427 89
+ 1159 5
= 773 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2428 2434
imp 2435 89
imp 2436 89
all 2437
imp 789 89
all 2439
imp 2440 89
= 867 318
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 307 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
all 2451
spec 335 519 1139
spec 2452 512 2453
spec 2441 112 2454
* 1195 1081
s 2456
= 7 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 5
= 1088 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
imp 2470 89
all 2471
imp 1676 89
all 2473
imp 2474 89
= 1567 318
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 307 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
all 2485
spec 335 874 1139
spec 2486 867 2487
spec 2475 127 2488
+ 563 1
= 2490 127
imp 2491 89
all 2492
imp 2493 89
= 7 364
imp 2495 89
all 2496
imp 2497 89
+ 17 64
s 1195
* 2500 867
s 2501
= 2490 2502
imp 2503 89
all 2504
imp 2505 89
* 1 2502
+ 2507 364
= 874 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2506 2513
imp 2514 89
= 887 2502
imp 2516 89
all 2517
imp 2518 89
+ 2507 885
= 874 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2519 2525
imp 2526 89
* 17 112
+ 127 2528
s 2529
+ 2530 1
s 519
s 2532
* 2533 874
s 2534
= 2531 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 2529
= 1081 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
= 7 2535
imp 2549 89
all 2550
imp 2551 89
+ 2540 5
= 1081 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2552 2558
imp 2559 89
= 885 1
imp 2560 2561
imp 2548 2562
s 690
s 2564
* 2565 1081
s 2566
= 169 2567
imp 2568 89
all 2569
imp 2570 89
* 1 2567
+ 2572 17
= 1088 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2571 2578
imp 2579 89
= 7 2567
imp 2581 89
all 2582
imp 2583 89
+ 2572 5
= 1088 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2584 2590
imp 2591 89
imp 2592 104
imp 2580 2593
all 2594
= 7 1879
imp 2596 89
all 2597
imp 2598 89
+ 1884 5
= 1393 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 104
imp 1892 2608
all 2609
all 2610
= 1567 462
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 460 2616
imp 2617 89
= 1567 617
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 616 2623
imp 2624 89
imp 2625 104
imp 2618 2626
all 2627
all 2628
all 2629
spec 630 867 1139
spec 2630 780 2631
spec 2611 563 2632
spec 2595 2499 2633
spec 2563 127 2634
* 1195 867
s 2636
= 665 2637
imp 2638 89
all 2639
imp 2640 89
* 1 2637
+ 2642 112
= 874 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
+ 1195 1
= 2651 690
imp 2652 89
all 2653
imp 2654 89
+ 2532 1
= 2656 773
imp 2657 89
all 2658
imp 2659 89
* 2532 874
s 2661
= 562 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 127
= 1081 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
* 2532 780
s 2676
= 665 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 112
= 867 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
* 2532 1088
s 2691
= 7 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 5
= 1393 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
* 5 112
+ 127 2706
s 2707
+ 2708 1
= 2709 2535
imp 2710 89
all 2711
imp 2712 89
+ 2540 2707
= 1081 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2713 2719
imp 2720 89
imp 2705 2721
imp 2690 2722
imp 2675 2723
imp 2660 2724
+ 2564 1
= 2726 780
imp 2727 89
all 2728
imp 2729 89
* 2564 1081
s 2731
= 2490 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 364
= 1088 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
* 2564 867
s 2746
= 169 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 17
= 874 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
* 2564 1393
s 2761
= 7 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 5
= 1567 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
+ 364 884
s 2776
+ 2777 1
= 2778 2567
imp 2779 89
all 2780
imp 2781 89
+ 2572 2776
= 1088 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2775 2790
imp 2760 2791
imp 2745 2792
imp 2730 2793
all 2794
s 773
+ 2796 1
= 2797 867
imp 2798 89
all 2799
imp 2800 89
* 2796 1088
s 2802
= 665 2803
imp 2804 89
all 2805
imp 2806 89
* 1 2803
+ 2808 112
= 1393 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2807 2814
imp 2815 89
* 2796 874
s 2817
= 169 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 17
= 1081 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
* 2796 1567
s 2832
= 7 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 5
= 1724 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
s 2796
* 2847 1088
s 2848
= 887 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 885
= 1393 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
imp 2846 2862
imp 2831 2863
imp 2816 2864
imp 2801 2865
all 2866
all 2867
= 562 874
imp 2869 89
all 2870
imp 2871 89
= 169 1083
imp 2873 89
all 2874
imp 2875 89
+ 1089 17
= 1088 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 1870
imp 1838 2885
imp 2872 2886
all 2887
all 2888
all 2889
spec 2890 364 1139
spec 2868 17 2891
spec 2795 5 2892
spec 2725 1 2893
mp 2655 2894 1139
mp 2650 2895 1139
mp 1210 2896 1139
mp 2470 2897 1139
mp 2527 2635 2898
mp 2515 2899 1139
= 2531 5
imp 2901 89
all 2902
imp 2903 89
* 512 5
* 2500 773
s 2906
= 562 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 127
= 780 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
* 519 17
s 2921
+ 2922 1
= 2923 2907
imp 2924 89
all 2925
imp 2926 89
+ 2912 2921
= 780 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2927 2933
imp 2934 89
* 690 112
s 2936
+ 2937 1
* 2533 780
s 2939
= 2938 2940
imp 2941 89
all 2942
imp 2943 89
* 1 2940
+ 2945 2936
= 867 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2944 2951
imp 2952 89
= 7 2940
imp 2954 89
all 2955
imp 2956 89
+ 2945 5
= 867 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
= 2921 1
imp 2965 2966
imp 2953 2967
* 2565 867
s 2969
= 169 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 17
= 874 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
= 7 2970
imp 2984 89
all 2985
imp 2986 89
+ 2975 5
= 874 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2987 2993
imp 2994 89
imp 2995 104
imp 2983 2996
all 2997
= 7 1601
imp 2999 89
all 3000
imp 3001 89
+ 1606 5
= 1081 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 104
imp 1614 3011
all 3012
all 3013
= 1088 462
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 460 3019
imp 3020 89
= 1088 617
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 616 3026
imp 3027 89
imp 3028 104
imp 3021 3029
all 3030
all 3031
all 3032
spec 630 773 1139
spec 3033 690 3034
spec 3014 563 3035
spec 2998 2905 3036
spec 2968 112 3037
= 7 2677
imp 3039 89
all 3040
imp 3041 89
+ 2682 5
= 867 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
* 690 5
s 3051
+ 3052 1
= 3053 2940
imp 3054 89
all 3055
imp 3056 89
+ 2945 3051
= 867 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3050 3065
imp 2660 3066
= 169 780
imp 3068 89
all 3069
imp 3070 89
* 773 5
s 3072
+ 3073 1
* 813 867
s 3075
= 3074 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 3072
= 874 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
imp 1026 3089
imp 3071 3090
all 3091
spec 3092 364 1139
spec 3067 5 3093
mp 2655 3094 1139
mp 1210 3095 1139
mp 2935 3038 3096
mp 2920 3097 1139
+ 17 17
+ 3099 1
= 3100 2921
imp 3101 89
all 3102
imp 3103 89
= 887 3099
imp 3105 89
all 3106
imp 3107 89
+ 112 112
= 2531 3109
imp 3110 89
all 3111
imp 3112 89
+ 3109 1
= 3114 5
imp 3115 89
all 3116
imp 3117 89
imp 3118 2904
imp 3113 3119
* 112 127
+ 364 3121
s 3122
+ 3123 1
= 3124 17
imp 3125 89
all 3126
imp 3127 89
= 3124 5
imp 3129 89
all 3130
imp 3131 89
imp 108 3132
imp 3128 3133
all 3134
+ 5 5
s 2499
spec 125 3137 1139
spec 3135 3136 3138
spec 3120 2905 3139
+ 884 1
= 3141 17
imp 3142 89
all 3143
imp 3144 89
+ 2528 1
= 3146 5
imp 3147 89
all 3148
imp 3149 89
= 2531 135
imp 3151 89
all 3152
imp 3153 89
imp 3150 3154
imp 720 3155
+ 364 17
s 3157
+ 3158 1
+ 127 5
= 3159 3160
imp 3161 89
all 3162
imp 3163 89
imp 108 3164
imp 2494 3165
all 3166
= 2651 112
imp 3168 89
all 3169
imp 3170 89
+ 512 17
s 3172
+ 3173 1
= 3174 135
imp 3175 89
all 3176
imp 3177 89
imp 108 3178
imp 3171 3179
all 3180
all 3181
spec 731 17 1139
spec 3182 5 3183
spec 3167 64 3184
spec 3156 5 3185
= 1190 690
imp 3187 89
all 3188
imp 3189 89
+ 519 1
= 3191 773
imp 3192 89
all 3193
imp 3194 89
= 562 5
imp 3196 89
all 3197
imp 3198 89
imp 3050 3199
imp 2675 3200
imp 3195 3201
+ 690 1
= 3203 780
imp 3204 89
all 3205
imp 3206 89
= 169 2732
imp 3208 89
all 3209
imp 3210 89
+ 2737 17
= 1088 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
= 7 2747
imp 3220 89
all 3221
imp 3222 89
+ 2752 5
= 874 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
imp 3231 186
imp 3219 3232
imp 3207 3233
all 3234
spec 3235 17 1139
spec 3202 5 3236
= 1190 1195
imp 3238 89
all 3239
imp 3240 89
= 3191 2532
imp 3242 89
all 3243
imp 3244 89
= 2656 5
imp 3246 89
all 3247
imp 3248 89
= 3191 5
imp 3250 89
all 3251
imp 3252 89
imp 3249 3253
imp 3245 3254
= 3203 17
imp 3256 89
all 3257
imp 3258 89
= 3203 5
imp 3260 89
all 3261
imp 3262 89
imp 108 3263
imp 3259 3264
all 3265
spec 125 364 1139
spec 3266 563 3267
spec 3255 519 3268
spec 102 364 1139
mp 3241 3269 3270
mp 2655 3271 1139
mp 3190 3237 3272
mp 2650 3273 1139
mp 1210 3274 1139
mp 2424 3186 3275
= 3141 884
imp 3277 89
all 3278
imp 3279 89
= 3146 2528
imp 3281 89
all 3282
imp 3283 89
imp 3150 3150
imp 3284 3285
+ 3121 1
= 3287 17
imp 3288 89
all 3289
imp 3290 89
= 3287 5
imp 3292 89
all 3293
imp 3294 89
imp 108 3295
imp 3291 3296
all 3297
spec 125 64 1139
spec 3298 64 3299
spec 3286 5 3300
= 64 64
= 884 1
imp 3303 3150
spec 110 64 1139
spec 3304 64 3305
refl 64
law 3307
mp 3302 3306 3308
mp 3280 3301 3309
* 51 17
+ 3311 1
= 3312 17
imp 3313 89
all 3314
imp 3315 89
= 3141 3311
imp 3317 89
all 3318
imp 3319 89
= 3146 754
imp 3321 89
all 3322
imp 3323 89
+ 754 1
= 3325 5
imp 3326 89
all 3327
imp 3328 89
imp 3329 3150
imp 3324 3330
* 51 5
spec 3298 3332 3299
spec 3331 5 3333
= 25 17
imp 3335 89
all 3336
imp 3337 89
= 25 51
imp 3339 89
all 3340
imp 3341 89
= 3146 3332
imp 3343 89
all 3344
imp 3345 89
imp 121 3346
imp 3342 3347
= 113 51
imp 3349 89
all 3350
imp 3351 89
+ 348 1
= 3353 3332
imp 3354 89
all 3355
imp 3356 89
imp 108 3357
imp 3352 3358
all 3359
spec 157 1 1139
spec 156 51 3361
spec 3360 5 3362
spec 3348 5 3363
imp 2705 793
imp 2660 3365
imp 3071 1823
all 3367
spec 3368 364 1139
spec 3366 1 3369
mp 2655 3370 1139
mp 2470 3371 1139
mp 793 3364 3372
spec 92 5 1139
mp 3338 3373 3374
mp 3320 3334 3375
= 3332 5
= 3311 1
imp 3378 3329
spec 110 3332 1139
spec 3379 5 3380
spec 56 5 1139
mp 3377 3381 3382
mp 3316 3376 3383
mp 3145 3310 3384
mp 3145 3276 3385
mp 3108 3140 3386
* 733 17
+ 3388 1
= 3389 2921
imp 3390 89
all 3391
imp 3392 89
= 3100 3388
imp 3394 89
all 3395
imp 3396 89
* 733 112
= 3114 3398
imp 3399 89
all 3400
imp 3401 89
+ 3398 1
= 3403 5
imp 3404 89
all 3405
imp 3406 89
imp 3407 3118
imp 3402 3408
+ 127 127
+ 3410 1
= 3411 17
imp 3412 89
all 3413
imp 3414 89
= 3411 5
imp 3416 89
all 3417
imp 3418 89
imp 108 3419
imp 3415 3420
all 3421
* 733 5
spec 125 3136 1139
spec 3422 3423 3424
spec 3409 2905 3425
= 3136 3423
= 3099 1
imp 3428 3118
spec 110 3136 1139
spec 3429 3423 3430
= 1 3388
= 3388 1
+ 51 51
* 3434 5
* 3434 17
= 3436 1
+ 3332 3332
+ 3311 3311
= 3439 1
+ 5 3332
+ 17 3311
= 3442 25
refl 3441
law 3444
subst 3443 3332 5 3382 3445
+ 1 3311
= 3439 3447
refl 3438
law 3449
subst 3448 3332 5 3382 3450
subst 3440 3441 3136 3446 3451
* 3434 1
+ 55 55
= 3453 3454
+ 51 5
* 3456 1
+ 55 59
= 3457 3458
all 3459
spec 80 51 1139
spec 3460 51 3461
spec 3455 5 3462
subst 3437 3438 3136 3452 3463
* 1 17
= 3388 3465
= 1 3434
= 3434 1
+ 51 0
s 3469
= 3470 193
add0 51
law 3472
refl 3470
law 3474
subst 3471 3469 51 3473 3475
addS 51 0
law 3477
subst 3468 3470 733 3476 3478
refl 3434
law 3480
subst 3467 3434 733 3479 3481
refl 3423
law 3483
subst 3466 733 3434 3482 3484
subst 3433 3435 3136 3464 3485
subst 3432 3423 3136 3486 3484
mp 3427 3431 3487
mp 3397 3426 3488
+ 2921 1
= 3490 2921
imp 3491 89
all 3492
imp 3493 89
= 3403 2936
imp 3495 89
all 3496
imp 3497 89
+ 2936 1
= 3499 5
imp 3500 89
all 3501
imp 3502 89
imp 3503 3407
imp 3498 3504
* 733 127
+ 3506 1
= 3507 17
imp 3508 89
all 3509
imp 3510 89
= 3507 5
imp 3512 89
all 3513
imp 3514 89
imp 108 3515
imp 3511 3516
all 3517
spec 125 3423 1139
spec 3518 2905 3519
spec 3505 2905 3520
= 734 519
imp 3522 89
all 3523
imp 3524 89
= 734 690
imp 3526 89
all 3527
imp 3528 89
= 3403 3051
imp 3530 89
all 3531
imp 3532 89
imp 121 3533
imp 3529 3534
= 734 773
imp 3536 89
all 3537
imp 3538 89
= 3389 3072
imp 3540 89
all 3541
imp 3542 89
imp 108 3543
imp 3539 3544
all 3545
= 3389 148
imp 3547 89
all 3548
imp 3549 89
imp 108 3550
imp 969 3551
all 3552
all 3553
spec 157 733 1139
spec 3554 512 3555
spec 3546 5 3556
spec 3535 5 3557
mp 3525 3558 1139
mp 3338 3559 3374
mp 3393 3521 3560
= 2905 2905
imp 2966 3503
spec 110 2905 1139
spec 3563 2905 3564
refl 2905
law 3566
mp 3562 3565 3567
mp 3494 3561 3568
mp 3393 3489 3569
mp 3104 3387 3570
subst 2904 2905 112 3098 3571
subst 2498 2499 127 2900 3572
mp 2494 1139 3573
intro 3574
gen 3575
mp 2472 2489 3576
intro 3577
dne 3578
mp 720 1139 3579
intro 3580
gen 3581
mp 2438 2455 3582
intro 3583
dne 3584
mp 2424 1139 3585
intro 3586
gen 3587
mp 2388 2420 3588
intro 3589
dne 3590
intro 3591
intro 3592
intro 3593
gen 3594
gen 3595
intro 3596
gen 3597
mp 2168 2374 3598
intro 3599
intro 3600
intro 3601
intro 3602
intro 3603
intro 3604
gen 3605
gen 3606
gen 3607
gen 3608
gen 3609
gen 3610
gen 3611
gen 3612
mp 965 2126 3613
intro 3614
+ 561 17
+ 3616 1
= 3617 135
imp 3618 89
all 3619
imp 3620 89
= 722 3616
imp 3622 89
all 3623
imp 3624 89
+ 364 112
s 3626
+ 3627 1
+ 563 112
= 3628 3629
imp 3630 89
all 3631
imp 3632 89
+ 3629 1
= 3634 5
imp 3635 89
all 3636
imp 3637 89
= 3628 5
imp 3639 89
all 3640
imp 3641 89
imp 3638 3642
imp 3633 3643
+ 512 127
s 3645
+ 3646 1
= 3647 17
imp 3648 89
all 3649
imp 3650 89
= 3647 5
imp 3652 89
all 3653
imp 3654 89
imp 108 3655
imp 3651 3656
all 3657
+ 283 5
s 135
spec 125 3660 1139
spec 3658 3659 3661
spec 3644 25 3662
= 3660 3659
= 721 1
imp 3665 3642
spec 110 3660 1139
spec 3666 3659 3667
= 1 3616
s 128
= 562 3670
spec 11 112 1139
spec 3671 5 3672
refl 3659
law 3674
subst 3669 3659 3660 3673 3675
mp 3664 3668 3676
mp 3625 3663 3677
= 3634 3160
imp 3679 89
all 3680
imp 3681 89
imp 121 3682
imp 2494 3683
= 2651 364
imp 3685 89
all 3686
imp 3687 89
+ 1195 17
+ 3689 1
= 3690 475
imp 3691 89
all 3692
imp 3693 89
imp 108 3694
imp 3688 3695
all 3696
= 2656 112
imp 3698 89
all 3699
imp 3700 89
+ 2532 17
+ 3702 1
= 3703 135
imp 3704 89
all 3705
imp 3706 89
imp 108 3707
imp 3701 3708
all 3709
all 3710
spec 144 283 1139
spec 3711 17 3712
spec 3697 5 3713
spec 3684 1 3714
mp 720 3715 1139
mp 108 3716 1139
mp 3621 3678 3717
intro 3718
intro 3719
gen 3720
gen 3721
gen 3722
gen 3723
mp 732 3615 3724
intro 3725
imp 363 268
imp 229 3727
all 3728
+ 3157 1
= 3730 5
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3729 3735
imp 3736 89
imp 3737 89
imp 229 3738
imp 3739 89
imp 3740 89
all 3741
+ 512 112
+ 3743 1
= 3744 5
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 271 3749
imp 3750 89
imp 3751 89
imp 229 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
spec 281 113 1139
spec 3757 5 3758
* 563 5
s 3760
= 562 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 127
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
imp 1333 325
imp 1299 3775
all 3776
all 3777
imp 3778 89
imp 3774 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 699 650
imp 683 3788
all 3789
all 3790
imp 3791 89
all 3792
= 1148 5
imp 3794 89
all 3795
imp 3796 89
= 8 364
imp 3798 89
all 3799
imp 3800 89
imp 3801 268
imp 229 3802
all 3803
= 1190 5
imp 3805 89
all 3806
imp 3807 89
imp 1333 650
imp 1299 3809
all 3810
all 3811
imp 3812 89
all 3813
imp 3814 89
imp 3808 3815
imp 3804 3816
imp 229 3817
imp 789 650
imp 511 3819
all 3820
all 3821
imp 3822 89
all 3823
imp 3824 89
imp 3253 3825
imp 271 3826
imp 229 3827
all 3828
= 867 521
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 518 3834
imp 3835 89
imp 3836 650
imp 511 3837
all 3838
all 3839
imp 3840 89
all 3841
imp 3842 89
imp 3263 3843
imp 271 3844
imp 229 3845
all 3846
all 3847
spec 663 127 1139
spec 3848 112 3849
spec 3829 17 3850
spec 3818 1 3851
mp 229 3852 1139
mp 3729 3853 1139
= 1148 3157
imp 3855 89
all 3856
imp 3857 89
= 1190 3743
imp 3859 89
all 3860
imp 3861 89
imp 3748 3808
imp 3862 3863
= 3191 17
imp 3865 89
all 3866
imp 3867 89
imp 108 3253
imp 3868 3869
all 3870
spec 125 127 1139
spec 3871 3160 3872
spec 3864 1 3873
= 3160 3160
spec 3856 5 1139
refl 3160
law 3877
mp 3875 3876 3878
intro 3879
mp 3858 3874 3880
mp 3734 3881 1139
mp 3797 3854 3882
* 1195 5
s 3884
= 2490 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 364
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
= 169 690
imp 3899 89
all 3900
imp 3901 89
imp 789 325
imp 3902 3903
all 3904
all 3905
imp 3906 89
imp 3898 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
* 563 112
s 3916
= 562 3917
imp 3918 89
all 3919
imp 3920 89
* 1 3917
+ 3922 127
= 5 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3921 3928
imp 3929 89
= 127 803
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 801 3935
imp 3936 89
= 112 803
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 801 3942
imp 3943 89
imp 3937 3944
imp 1299 3945
all 3946
all 3947
imp 3948 89
imp 3930 3949
imp 3950 89
imp 3951 89
all 3952
imp 3801 416
imp 229 3954
all 3955
= 8 512
imp 3957 89
all 3958
imp 3959 89
imp 3960 497
imp 229 3961
all 3962
* 1195 127
s 3964
= 169 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 17
= 5 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
= 364 521
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 518 3983
imp 3984 89
imp 3985 535
imp 3902 3986
all 3987
all 3988
imp 3989 89
imp 3978 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 264 3995
imp 3963 3996
imp 493 3997
imp 264 368
imp 229 3999
all 4000
= 169 384
imp 4002 89
all 4003
imp 4004 89
* 1 384
+ 4006 17
= 5 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 4005 4012
imp 4013 89
= 512 692
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 689 4019
imp 4020 89
= 112 692
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 689 4026
imp 4027 89
imp 4021 4028
imp 511 4029
all 4030
all 4031
imp 4032 89
imp 4014 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 363 4038
imp 4001 4039
imp 359 4040
all 4041
spec 551 1 1139
spec 550 5 4043
spec 4042 112 4044
spec 3998 17 4045
mp 225 4046 1139
mp 3956 4047 1139
= 3744 17
imp 4049 89
all 4050
imp 4051 89
= 113 3743
imp 4053 89
all 4054
imp 4055 89
+ 519 127
= 128 4057
imp 4058 89
all 4059
imp 4060 89
+ 4057 1
= 4062 5
imp 4063 89
all 4064
imp 4065 89
imp 4066 635
imp 4061 4067
= 1148 17
imp 4069 89
all 4070
imp 4071 89
imp 108 3797
imp 4072 4073
all 4074
spec 125 17 1139
spec 4075 3157 4076
spec 4068 5 4077
+ 17 364
= 4079 3157
spec 4054 364 1139
+ 1 112
= 113 4082
spec 15 17 1139
spec 4083 364 4084
mp 4080 4081 4085
intro 4086
mp 4056 4078 4087
mp 4052 4088 1139
mp 117 4048 4089
* 2532 5
s 4091
= 2651 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 512
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
= 169 773
imp 4106 89
all 4107
imp 4108 89
imp 2403 325
imp 4109 4110
all 4111
all 4112
imp 4113 89
imp 4105 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
spec 4120 1 1139
imp 1333 3944
imp 1299 4124
all 4125
all 4126
imp 4127 89
imp 3930 4128
imp 4129 89
spec 3910 17 1139
mp 3930 1139 1139
= 665 690
imp 4133 89
all 4134
imp 4135 89
= 364 938
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 936 4141
imp 4142 89
= 127 938
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 936 4148
imp 4149 89
imp 4143 4150
imp 4136 4151
= 364 692
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 689 4157
imp 4158 89
imp 4021 4159
imp 4109 4160
all 4161
spec 4162 5 1139
spec 4152 1 4163
mp 1299 4164 1139
imp 1459 4143
imp 4136 4166
imp 2403 4021
imp 4109 4168
all 4169
spec 4170 5 1139
spec 4167 1 4171
mp 1299 4172 1139
mp 1333 4173 1139
mp 3937 4165 4174
intro 4175
intro 4176
gen 4177
gen 4178
mp 4127 4132 4179
intro 4180
mp 4130 4131 4181
intro 4182
mp 3912 4123 4183
intro 4184
intro 4185
mp 3948 1139 1139
intro 4187
intro 4188
mp 3950 1139 4189
intro 4190
dne 4191
mp 3948 4186 4192
intro 4193
intro 4132
intro 4195
mp 3950 1139 4196
intro 4197
dne 4198
mp 3930 4194 4199
intro 4200
mp 3951 4201 1139
mp 4122 1139 4202
intro 4203
gen 4204
mp 3953 4090 4205
intro 4206
dne 4207
mp 3915 1139 4208
intro 4209
gen 4210
mp 3793 3883 4211
intro 4212
dne 4213
intro 4214
mp 3734 1139 1139
intro 4216
intro 4217
mp 3736 1139 4218
intro 4219
dne 4220
mp 3734 4215 4221
intro 4222
mp 3729 1139 1139
intro 4224
intro 4225
mp 3736 1139 4226
intro 4227
dne 4228
mp 3729 4223 4229
intro 4230
mp 3737 1139 1139
intro 4232
intro 4233
mp 3739 1139 4234
intro 4235
dne 4236
mp 3737 4231 4237
intro 4238
mp 229 1139 1139
intro 4240
intro 4241
mp 3739 1139 4242
intro 4243
dne 4244
mp 229 4239 4245
intro 4246
mp 3740 4247 1139
mp 3787 1139 4248
intro 4249
gen 4250
mp 3742 3759 4251
intro 4252
dne 4253
gen 4254
gen 4255
gen 4256
gen 4257
mp 716 3726 4258
intro 4259
imp 699 3944
imp 772 4261
all 4262
all 4263
imp 4264 89
all 4265
imp 4266 89
imp 264 4267
all 4268
spec 4268 5 1139
mp 3338 4270 3374
intro 4271
= 169 561
imp 4273 89
all 4274
imp 4275 89
imp 4276 4261
all 4277
all 4278
imp 4279 89
all 4280
imp 4281 89
imp 423 4282
imp 4268 4283
all 4284
= 2 17
imp 4286 89
all 4287
imp 4288 89
= 169 0
imp 4290 89
all 4291
imp 4292 89
imp 4293 651
all 4294
all 4295
imp 4296 89
all 4297
imp 4298 89
imp 4289 4299
ind 4268
= 0 318
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 307 4306
imp 4307 89
imp 810 4308
imp 4293 4309
all 4310
all 4311
spec 4297 0 1139
= 169 17
imp 4314 89
all 4315
imp 4316 89
spec 181 5 1139
= 665 0
imp 4319 89
all 4320
imp 4321 89
imp 97 1186
imp 4322 4323
= 562 17
imp 4325 89
all 4326
imp 4327 89
imp 108 3199
imp 4328 4329
all 4330
spec 125 6 1139
spec 4331 0 4332
spec 4324 5 4333
mp 4293 4334 1139
spec 97 5 1139
mp 4289 4335 4336
mp 4317 4318 4337
intro 4338
dne 4339
intro 4340
intro 4341
gen 4342
gen 4343
mp 4312 4313 4344
intro 4345
intro 4346
mp 4300 4301 4347
mp 264 1139 1139
= 169 563
imp 4350 89
all 4351
imp 4352 89
imp 1333 535
imp 4353 4354
all 4355
all 4356
imp 4357 89
all 4358
imp 4359 89
imp 945 89
all 4361
imp 699 89
all 4363
imp 4364 89
= 773 318
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 307 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
all 4375
spec 335 364 1139
spec 4376 127 4377
spec 4365 5 4378
= 169 1195
imp 4380 89
all 4381
imp 4382 89
imp 789 4028
imp 4383 4384
all 4385
all 4386
imp 4387 89
all 4388
imp 4389 89
= 169 998
imp 4391 89
all 4392
imp 4393 89
+ 1003 17
= 5 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4159 4028
imp 683 4403
all 4404
all 4405
imp 4406 89
imp 4402 4407
imp 4408 89
imp 4409 89
all 4410
= 216 364
imp 4412 89
all 4413
imp 4414 89
= 59 512
imp 4416 89
all 4417
imp 4418 89
imp 3801 4419
imp 229 4420
all 4421
= 169 1169
imp 4423 89
all 4424
imp 4425 89
+ 1174 17
= 5 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
= 512 1326
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 1324 4439
imp 4440 89
= 112 1326
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 1324 4446
imp 4447 89
imp 4441 4448
imp 1299 4449
all 4450
all 4451
imp 4452 89
imp 4434 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 3801 4458
imp 4422 4459
imp 4415 4460
= 216 512
imp 4462 89
all 4463
imp 4464 89
= 59 519
imp 4466 89
all 4467
imp 4468 89
imp 264 4469
imp 229 4470
all 4471
* 283 519
s 4473
= 169 4474
imp 4475 89
all 4476
imp 4477 89
* 1 4474
+ 4479 17
= 5 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4478 4485
imp 4486 89
= 519 782
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 779 4492
imp 4493 89
= 112 782
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 779 4499
imp 4500 89
imp 4494 4501
imp 511 4502
all 4503
all 4504
imp 4505 89
imp 4487 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 3960 4511
imp 4472 4512
imp 4465 4513
all 4514
= 690 521
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 518 4520
imp 4521 89
imp 4522 535
imp 511 4523
all 4524
all 4525
imp 4526 89
imp 507 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 264 4532
imp 500 4533
imp 493 4534
all 4535
all 4536
spec 551 5 1139
spec 4537 112 4538
spec 4515 17 4539
spec 4461 1 4540
mp 359 4541 1139
= 8 519
imp 4543 89
all 4544
imp 4545 89
imp 4546 4419
imp 229 4547
spec 4548 1 1139
mp 229 4549 1139
= 128 512
imp 4551 89
all 4552
imp 4553 89
= 25 364
imp 4555 89
all 4556
imp 4557 89
imp 3797 108
imp 4558 4559
spec 125 1 1139
spec 124 112 4561
spec 4560 364 4562
mp 363 4563 1139
mp 4554 4564 1139
mp 3960 4550 4565
intro 4566
intro 4567
gen 4568
mp 371 4542 4569
= 3191 127
imp 4571 89
all 4572
imp 4573 89
= 25 690
imp 4575 89
all 4576
imp 4577 89
imp 3263 108
imp 4578 4579
spec 124 512 4561
spec 4580 112 4581
= 7 853
imp 4583 89
all 4584
imp 4585 89
+ 858 5
= 690 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4586 4592
imp 4593 89
= 8 690
imp 4595 89
all 4596
imp 4597 89
imp 4594 4598
= 8 773
imp 4600 89
all 4601
imp 4602 89
imp 1333 4603
all 4604
= 780 318
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 307 4610
imp 4611 89
= 8 780
imp 4613 89
all 4614
imp 4615 89
imp 4612 4616
all 4617
all 4618
spec 556 512 1139
spec 4619 364 4620
spec 4605 17 4621
spec 4599 1 4622
mp 945 4623 1139
mp 4546 4582 4624
mp 4574 4625 1139
mp 363 4570 4626
= 169 2532
imp 4628 89
all 4629
imp 4630 89
imp 2403 4448
imp 4631 4632
all 4633
all 4634
imp 4635 89
all 4636
imp 4637 89
spec 4636 1 1139
= 5 364
imp 4640 89
= 665 519
imp 4642 89
all 4643
imp 4644 89
= 512 1253
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 1252 4650
imp 4651 89
= 127 1253
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 1252 4657
imp 4658 89
imp 4652 4659
imp 4645 4660
= 364 782
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 779 4666
imp 4667 89
imp 4494 4668
imp 3902 4669
all 4670
spec 4671 5 1139
spec 4661 1 4672
mp 683 4673 1139
imp 1626 4652
imp 4645 4675
imp 1026 4494
imp 3902 4677
all 4678
spec 4679 5 1139
spec 4676 1 4680
mp 683 4681 1139
mp 789 4682 1139
mp 4159 4674 4683
intro 4684
= 25 512
imp 4686 89
all 4687
imp 4688 89
imp 2228 89
imp 4690 1186
imp 121 4691
spec 210 5 1139
spec 4692 364 4693
= 665 6
imp 4695 89
all 4696
imp 4697 89
imp 4698 121
spec 252 5 1139
spec 4699 364 4700
mp 4383 4701 1139
mp 4689 4694 4702
mp 4641 4703 1139
mp 683 4685 4704
mp 4028 1139 4705
intro 4706
* 6 690
s 4708
= 169 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 17
= 127 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
subst 2203 5 364 1139 2289
= 7 1197
imp 4724 89
all 4725
imp 4726 89
+ 1202 5
= 780 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4727 4733
imp 4734 89
* 2532 690
s 4736
= 7 4737
imp 4738 89
all 4739
imp 4740 89
* 1 4737
+ 4742 5
= 127 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
= 562 1197
imp 4751 89
all 4752
imp 4753 89
+ 1202 127
= 780 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4754 4760
imp 4761 89
= 2490 2677
imp 4763 89
all 4764
imp 4765 89
+ 2682 364
= 867 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
= 127 1
imp 3050 4775
imp 4774 4776
imp 3231 104
imp 2760 4778
all 4779
spec 3014 364 3035
spec 4780 112 4781
spec 4777 1 4782
mp 4762 4783 1139
mp 4735 4784 1139
subst 4750 112 1 4785 1139
intro 4786
* 6 780
s 4788
= 169 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 17
= 867 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
= 1 512
refl 364
law 4804
subst 4803 364 5 4723 4805
subst 4802 5 364 4806 1139
mp 4735 4787 4807
subst 4722 364 5 4723 4808
mp 4028 1139 4809
intro 4810
mp 4641 4707 4811
intro 4812
dne 4813
intro 4814
intro 4815
gen 4816
gen 4817
mp 4387 4639 4818
intro 4819
intro 4820
mp 4406 1139 1139
intro 4822
intro 4823
mp 4408 1139 4824
intro 4825
dne 4826
mp 4406 4821 4827
intro 4828
mp 4402 1139 1139
intro 4830
intro 4831
mp 4408 1139 4832
intro 4833
dne 4834
mp 4402 4829 4835
intro 4836
mp 4409 4837 1139
mp 4638 1139 4838
intro 4839
gen 4840
mp 4411 4627 4841
intro 4842
dne 4843
mp 4390 1139 4844
intro 4845
gen 4846
mp 4362 4379 4847
intro 4848
dne 4849
mp 4360 1139 4850
intro 4851
gen 4852
mp 4266 4349 4853
intro 4854
dne 4855
intro 4856
= 25 168
imp 4858 89
all 4859
imp 4860 89
imp 186 108
imp 4861 4862
spec 124 193 4561
spec 4863 17 4864
spec 102 1 1139
mp 102 4865 4866
mp 423 4867 1139
mp 264 4857 4868
intro 4869
intro 4870
gen 4871
mp 4285 4348 4872
mp 4269 4272 4873
intro 4874
intro 4875
intro 4876
gen 4877
gen 4878
gen 4879
gen 4880
mp 664 4260 4881
intro 4882
+ 470 5
= 4884 364
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 616 4889
imp 4890 89
+ 470 17
= 4892 364
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 460 4897
imp 4898 89
= 665 998
imp 4900 89
all 4901
imp 4902 89
* 998 1
+ 4904 112
= 4905 512
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4903 4910
imp 4911 89
+ 4904 5
= 4913 512
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 1002 4918
imp 4919 89
imp 4920 2228
imp 4912 4921
* 1169 1
+ 4923 17
= 4924 519
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4426 4929
imp 4930 89
+ 4923 5
= 4932 519
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 1173 4937
imp 4938 89
imp 4939 104
imp 4931 4940
all 4941
= 587 690
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 586 4947
imp 4948 89
= 289 690
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 287 4954
imp 4955 89
imp 4956 104
imp 4949 4957
all 4958
all 4959
spec 606 127 1139
spec 4960 302 4961
spec 4942 5 4962
spec 4922 1 4963
imp 1011 4920
* 514 1
+ 4966 5
= 4967 519
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 518 4972
imp 4973 89
imp 528 4974
all 4975
= 690 318
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 307 4981
imp 4982 89
= 309 690
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 307 4988
imp 4989 89
imp 4983 4990
all 4991
all 4992
spec 611 127 1139
spec 4993 112 4994
spec 4976 17 4995
spec 4965 5 4996
mp 469 4997 1139
mp 4899 4964 4998
spec 4965 1 4996
mp 624 5000 1139
mp 4891 4999 5001
intro 5002
intro 5003
gen 5004
gen 5005
gen 5006
gen 5007
gen 5008
mp 631 4883 5009
intro 5010
mp 307 1139 1139
intro 5012
intro 5013
mp 324 1139 5014
intro 5015
dne 5016
mp 307 1139 5017
mp 322 1139 1139
intro 5019
intro 5020
mp 324 1139 5021
intro 5022
dne 5023
spec 4894 1 1139
* 428 5
+ 5026 17
= 5027 1
= 1 364
refl 127
law 5030
subst 5029 127 318 1139 5031
= 5027 42
= 470 461
spec 66 303 1139
spec 5034 1 5035
refl 309
law 5037
subst 5033 308 317 5036 5038
subst 5028 318 127 5032 5039
mp 310 5025 5040
intro 5041
mp 4896 1139 5042
intro 5043
gen 5044
mp 321 5024 5045
intro 5046
dne 5047
mp 313 5018 5048
intro 5049
intro 5050
gen 5051
gen 5052
gen 5053
gen 5054
mp 612 5011 5055
intro 5056
imp 573 89
all 5058
= 112 17
+ 568 17
= 569 5061
+ 1 127
= 5063 4082
= 127 112
imp 5064 5065
+ 1 364
= 5067 13
= 364 5
imp 5068 5069
all 5070
spec 46 112 1139
spec 5071 17 5072
spec 5066 568 5073
* 563 17
+ 5075 127
= 5076 1
= 512 1
* 563 1
+ 5079 112
+ 5075 112
= 5080 5081
imp 264 2228
imp 121 5083
spec 214 5 1139
spec 5084 1 5085
= 665 563
imp 5087 89
all 5088
imp 5089 89
= 562 1195
imp 5091 89
all 5092
imp 5093 89
+ 3760 112
= 5095 512
+ 5079 127
= 5097 512
imp 5098 204
imp 5096 5099
imp 5094 5100
= 2490 2532
imp 5102 89
all 5103
imp 5104 89
+ 3884 127
= 5106 519
* 1195 1
+ 5108 364
= 5109 519
imp 5110 204
imp 5107 5111
imp 5105 5112
all 5113
= 2651 2564
imp 5115 89
all 5116
imp 5117 89
+ 4091 364
= 5119 690
* 2532 1
+ 5121 17
= 5122 690
imp 5123 204
imp 5120 5124
imp 5118 5125
all 5126
all 5127
= 562 2796
imp 5129 89
all 5130
imp 5131 89
* 2564 5
+ 5133 112
= 5134 773
* 2564 1
+ 5136 17
= 5137 773
imp 5138 204
imp 5135 5139
imp 5132 5140
all 5141
all 5142
all 5143
= 569 780
= 572 780
imp 5146 204
imp 5145 5147
imp 567 5148
all 5149
all 5150
all 5151
all 5152
spec 581 364 1139
spec 5153 127 5154
spec 5144 17 5155
spec 5128 112 5156
spec 5114 1 5157
spec 5101 5 5158
mp 5090 5159 1139
mp 573 5160 1139
mp 570 5161 1139
mp 108 5086 5162
= 2490 1195
imp 5164 89
all 5165
imp 5166 89
= 5076 512
= 5080 512
imp 5169 264
imp 5168 5170
imp 5167 5171
= 2651 2532
imp 5173 89
all 5174
imp 5175 89
+ 3884 364
= 5177 519
+ 5108 127
= 5179 519
imp 5180 204
imp 5178 5181
imp 5176 5182
all 5183
= 2656 2564
imp 5185 89
all 5186
imp 5187 89
+ 4091 512
= 5189 690
imp 5190 5124
imp 5188 5191
all 5192
all 5193
spec 5144 112 5155
spec 5194 17 5195
spec 5184 5 5196
spec 5172 1 5197
mp 567 5198 1139
mp 570 5199 1139
mp 573 5200 1139
mp 204 5163 5201
subst 2203 5 1 5202 2289
subst 2291 1 5 5203 2364
refl 5061
law 5205
subst 5082 5 1 5204 5206
= 1 5095
refl 572
law 5209
subst 5208 572 364 1139 5210
subst 5078 572 5061 5207 5211
subst 5077 364 5061 5212 1139
mp 5062 5074 5213
mp 5060 1139 5214
intro 5215
gen 5216
mp 5059 1139 5217
intro 5218
dne 5219
mp 37 1139 5220
intro 5221
gen 5222
mp 590 1139 5223
intro 5224
dne 5225
intro 5226
mp 598 1139 1139
intro 5228
intro 5229
mp 600 1139 5230
intro 5231
dne 5232
mp 598 5227 5233
intro 5234
mp 287 1139 1139
intro 5236
intro 5237
mp 600 1139 5238
intro 5239
dne 5240
mp 287 5235 5241
intro 5242
mp 601 5243 1139
intro 5244
mp 591 1139 1139
intro 5246
intro 5247
mp 593 1139 5248
intro 5249
dne 5250
mp 591 5245 5251
intro 5252
mp 586 1139 1139
intro 5254
intro 5255
mp 593 1139 5256
intro 5257
dne 5258
mp 586 5253 5259
intro 5260
mp 594 5261 1139
intro 5262
intro 5263
gen 5264
gen 5265
gen 5266
gen 5267
mp 607 5057 5268
intro 5269
s 5076
+ 5271 1
= 5272 5076
imp 5273 89
all 5274
imp 5275 89
spec 181 569 1139
+ 5095 1
= 5278 5076
imp 5279 89
all 5280
imp 5281 89
= 5272 5095
imp 5283 89
all 5284
imp 5285 89
* 1195 112
+ 5287 364
s 5288
+ 5289 1
* 1195 17
+ 5291 127
= 5290 5292
imp 5293 89
all 5294
imp 5295 89
+ 5292 1
= 5297 5
imp 5298 89
all 5299
imp 5300 89
= 5290 5
imp 5302 89
all 5303
imp 5304 89
imp 5301 5305
imp 5296 5306
* 2532 127
+ 5308 512
s 5309
+ 5310 1
= 5311 17
imp 5312 89
all 5313
imp 5314 89
= 5311 5
imp 5316 89
all 5317
imp 5318 89
imp 108 5319
imp 5315 5320
all 5321
s 569
spec 125 5323 1139
spec 5322 572 5324
spec 5307 569 5325
+ 5075 563
+ 5327 1
= 5328 5095
imp 5329 89
all 5330
imp 5331 89
= 5272 5327
imp 5333 89
all 5334
imp 5335 89
+ 5287 1195
= 5290 5337
imp 5338 89
all 5339
imp 5340 89
+ 5337 1
= 5342 5
imp 5343 89
all 5344
imp 5345 89
imp 5346 5305
imp 5341 5347
+ 568 561
spec 5322 5349 5324
spec 5348 572 5350
+ 5075 561
+ 5352 1
= 5353 5327
imp 5354 89
all 5355
imp 5356 89
= 5272 5352
imp 5358 89
all 5359
imp 5360 89
+ 5287 563
= 5290 5362
imp 5363 89
all 5364
imp 5365 89
+ 5362 1
= 5367 5
imp 5368 89
all 5369
imp 5370 89
imp 5371 5305
imp 5366 5372
+ 568 283
spec 5322 5374 5324
spec 5373 5349 5375
= 5323 5374
= 5271 1
imp 5378 5305
spec 110 5323 1139
spec 5379 5374 5380
= 1 5352
addS 568 112
law 5383
refl 5374
law 5385
subst 5382 5374 5323 5384 5386
mp 5377 5381 5387
mp 5361 5376 5388
+ 5075 1
= 5390 5075
imp 5391 89
all 5392
imp 5393 89
+ 5287 1
= 5395 5287
imp 5396 89
all 5397
imp 5398 89
= 2490 5
imp 5400 89
all 5401
imp 5402 89
+ 5287 5
= 5367 5404
imp 5405 89
all 5406
imp 5407 89
imp 5403 5408
imp 5399 5409
+ 5308 1
= 5411 5308
imp 5412 89
all 5413
imp 5414 89
+ 5308 17
+ 5416 1
+ 5308 5
= 5417 5418
imp 5419 89
all 5420
imp 5421 89
imp 108 5422
imp 5415 5423
all 5424
* 2564 364
+ 5426 1
= 5427 112
imp 5428 89
all 5429
imp 5430 89
+ 5426 17
+ 5432 1
= 5433 135
imp 5434 89
all 5435
imp 5436 89
imp 108 5437
imp 5431 5438
all 5439
all 5440
spec 144 568 1139
spec 5441 568 5442
spec 5425 283 5443
spec 5410 561 5444
spec 92 568 1139
mp 5394 5445 5446
mp 567 5447 1139
mp 5357 5389 5448
mp 5336 5351 5449
+ 3760 1
= 5451 5095
imp 5452 89
all 5453
imp 5454 89
= 5328 3760
imp 5456 89
all 5457
imp 5458 89
= 5342 5291
imp 5460 89
all 5461
imp 5462 89
+ 5291 1
= 5464 5
imp 5465 89
all 5466
imp 5467 89
imp 5468 5346
imp 5463 5469
+ 5308 2532
+ 5471 1
= 5472 17
imp 5473 89
all 5474
imp 5475 89
= 5472 5
imp 5477 89
all 5478
imp 5479 89
imp 108 5480
imp 5476 5481
all 5482
spec 125 5349 1139
spec 5483 571 5484
spec 5470 572 5485
* 563 168
+ 5487 1
= 5488 3760
imp 5489 89
all 5490
imp 5491 89
= 5328 5487
imp 5493 89
all 5494
imp 5495 89
* 1195 283
= 5342 5497
imp 5498 89
all 5499
imp 5500 89
+ 5497 1
= 5502 5
imp 5503 89
all 5504
imp 5505 89
imp 5506 5346
imp 5501 5507
* 561 6
spec 5483 5509 5484
spec 5508 571 5510
= 5349 5509
= 5327 1
imp 5513 5346
spec 110 5349 1139
spec 5514 5509 5515
= 1 5487
mulS 561 5
law 5518
refl 5509
law 5520
subst 5517 5509 5349 5519 5521
mp 5512 5516 5522
mp 5496 5511 5523
= 2490 563
imp 5525 89
all 5526
imp 5527 89
= 2651 1195
imp 5529 89
all 5530
imp 5531 89
= 5502 3884
imp 5533 89
all 5534
imp 5535 89
imp 1186 5536
imp 5532 5537
= 2656 2532
imp 5539 89
all 5540
imp 5541 89
* 2532 17
+ 5543 1
= 5544 4091
imp 5545 89
all 5546
imp 5547 89
imp 108 5548
imp 5542 5549
all 5550
= 2726 112
imp 5552 89
all 5553
imp 5554 89
* 2564 17
+ 5556 1
= 5557 148
imp 5558 89
all 5559
imp 5560 89
imp 108 5561
imp 5555 5562
all 5563
all 5564
spec 157 561 1139
spec 5565 561 5566
spec 5551 6 5567
spec 5538 1 5568
spec 92 561 1139
mp 5528 5569 5570
mp 186 5571 1139
mp 5492 5524 5572
mp 5459 5486 5573
= 572 572
spec 5453 17 1139
mp 5575 5576 5210
intro 5577
mp 5455 5574 5578
mp 5332 5450 5579
mp 5286 5326 5580
= 572 569
= 5095 1
imp 5583 5301
spec 110 572 1139
spec 5584 569 5585
= 1 5076
refl 569
law 5588
subst 5587 569 364 1139 5589
subst 5583 364 569 5590 1139
mp 5582 5586 5591
mp 5282 5581 5592
mp 5276 5277 5593
intro 5594
imp 204 89
spec 559 1 1139
spec 558 5 5597
mp 5596 5598 1139
mp 186 5595 5599
intro 5600
dne 5601
intro 5602
intro 5603
intro 5604
gen 5605
gen 5606
gen 5607
gen 5608
gen 5609
gen 5610
mp 582 5270 5611
intro 5612
imp 2291 89
spec 210 1 1139
spec 209 5 5615
imp 272 264
spec 206 5 1139
spec 5617 1 5618
mp 200 5619 1139
mp 204 5616 5620
imp 2228 121
spec 110 5 1139
spec 5622 1 5623
subst 2291 1 5 1139 2364
mp 104 5624 5625
mp 108 1139 5626
intro 5627
mp 5614 5621 5628
intro 5629
gen 5630
gen 5631
mp 560 5613 5632
intro 5633
+ 5 317
= 5635 127
spec 4556 317 1139
* 5 428
+ 17 5638
= 5639 1
= 25 42
spec 15 5 1139
spec 5641 317 5642
subst 5640 318 127 5032 5643
mp 5636 5637 5644
intro 5645
mp 4558 1139 5646
intro 5647
gen 5648
mp 321 5024 5649
intro 5650
dne 5651
intro 5652
gen 5653
gen 5654
gen 5655
gen 5656
mp 557 5634 5657
intro 5658
= 7 127
imp 5660 89
all 5661
imp 5662 89
* 6 364
s 5664
* 5665 1
* 998 17
s 5667
= 5666 5668
imp 5669 89
all 5670
imp 5671 89
imp 5663 5672
all 5673
imp 5674 89
all 5675
imp 204 368
imp 229 5677
all 5678
* 6 512
s 5680
* 5681 1
* 932 17
s 5683
= 5682 5684
imp 5685 89
all 5686
imp 5687 89
imp 423 5688
all 5689
imp 5690 89
all 5691
imp 5692 89
imp 5679 5693
imp 359 5694
spec 442 17 1139
spec 5695 5 5696
mp 493 5697 1139
mp 500 5698 1139
+ 1003 112
= 5 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 4903 5705
imp 5706 89
imp 699 4028
imp 683 5708
all 5709
all 5710
imp 5711 89
imp 5707 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
s 5026
* 427 364
+ 5719 17
* 5718 5720
+ 364 5721
= 5722 462
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 460 5727
imp 5728 89
* 1169 112
s 5730
* 1168 519
+ 5732 127
* 5731 5733
+ 519 5734
= 5735 521
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 518 5740
imp 5741 89
imp 528 5742
imp 511 5743
all 5744
all 5745
imp 5746 89
imp 5729 5747
imp 5748 89
s 308
* 302 127
+ 5751 5
* 5750 5752
+ 127 5753
spec 5715 5754 1139
= 25 427
imp 5756 89
all 5757
imp 5758 89
imp 121 4698
spec 175 5 1139
spec 5760 302 5761
= 128 427
imp 5763 89
all 5764
imp 5765 89
= 25 127
imp 5767 89
all 5768
imp 5769 89
imp 3797 121
imp 915 5771
= 128 17
imp 5773 89
all 5774
imp 5775 89
imp 108 635
imp 5776 5777
all 5778
spec 125 5 1139
spec 5779 112 5780
spec 5772 302 5781
mp 5770 5782 1139
* 51 127
+ 5784 1
= 5785 427
imp 5786 89
all 5787
imp 5788 89
= 128 5784
imp 5790 89
all 5791
imp 5792 89
= 1148 739
imp 5794 89
all 5795
imp 5796 89
+ 739 1
= 5798 5
imp 5799 89
all 5800
imp 5801 89
imp 5802 3797
imp 5797 5803
= 1190 17
imp 5805 89
all 5806
imp 5807 89
imp 108 3808
imp 5808 5809
all 5810
spec 125 112 1139
spec 5811 754 5812
spec 5804 302 5813
= 112 754
imp 4775 3797
spec 110 112 1139
spec 5816 754 5817
= 1 5784
spec 56 112 1139
refl 754
law 5821
subst 5819 754 112 5820 5822
mp 5815 5818 5823
mp 5793 5814 5824
= 216 283
imp 5826 89
all 5827
imp 5828 89
= 216 561
imp 5830 89
all 5831
imp 5832 89
= 5798 568
imp 5834 89
all 5835
imp 5836 89
imp 3797 5837
imp 5833 5838
= 216 563
imp 5840 89
all 5841
imp 5842 89
= 3312 3760
imp 5844 89
all 5845
imp 5846 89
imp 108 5847
imp 5843 5848
all 5849
= 3312 148
imp 5851 89
all 5852
imp 5853 89
imp 108 5854
imp 493 5855
all 5856
all 5857
spec 157 51 1139
spec 5858 168 5859
spec 5850 112 5860
spec 5839 112 5861
spec 220 17 1139
mp 5829 5862 5863
mp 1147 5864 2103
mp 5789 5825 5865
mp 5766 5783 5866
mp 5759 5762 5867
mp 460 1139 5868
* 1 5752
+ 5870 127
* 5871 303
+ 5872 5
= 5754 5873
spec 5724 5871 1139
s 470
* 5876 5720
+ 364 5877
* 1 5720
+ 5879 364
* 5880 428
+ 5881 17
= 5878 5882
s 4904
* 997 512
+ 5885 5
* 5884 5886
+ 512 5887
* 1 5886
+ 5889 512
* 5890 998
+ 5891 5
= 5888 5892
all 5893
s 4923
* 1168 17
+ 5896 5
* 5895 5897
+ 17 5898
* 1 5897
+ 5900 17
* 5901 1169
+ 5902 5
= 5899 5903
all 5904
all 5905
spec 455 302 1139
spec 5906 127 5907
spec 5894 5 5908
spec 5883 1 5909
mp 5874 5875 5910
intro 5911
mp 5726 5869 5912
intro 5913
mp 5729 1139 5914
= 4966 5734
imp 5916 89
all 5917
imp 5918 89
= 690 4480
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 4478 5924
imp 5925 89
* 4474 1
= 5927 5
imp 5928 89
all 5929
imp 5930 89
+ 690 5
= 5932 4480
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 4478 5937
imp 5938 89
imp 5931 5939
imp 5926 5940
+ 5885 112
* 5668 5942
* 561 690
s 5944
= 169 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 17
= 773 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
* 5945 1
= 5959 5
imp 5960 89
all 5961
imp 5962 89
+ 773 5
= 5964 5951
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5949 5969
imp 5970 89
imp 5963 5971
imp 5958 5972
all 5973
= 169 1446
imp 5975 89
all 5976
imp 5977 89
+ 1451 17
= 780 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5978 5984
imp 5985 89
* 1446 1
= 5987 5
imp 5988 89
all 5989
imp 5990 89
+ 780 5
= 5992 5979
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5978 5997
imp 5998 89
imp 5991 5999
imp 5986 6000
all 6001
all 6002
= 867 462
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 460 6008
imp 6009 89
+ 867 5
= 6011 462
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 460 6016
imp 6017 89
imp 474 6018
imp 6010 6019
all 6020
all 6021
all 6022
spec 488 512 1139
spec 6023 364 6024
spec 6003 5 6025
spec 5974 1 6026
spec 5941 5943 6027
mp 528 6028 1139
= 4966 5731
imp 6030 89
all 6031
imp 6032 89
* 1212 127
s 6034
= 5927 6035
imp 6036 89
all 6037
imp 6038 89
* 6035 5
= 5927 6040
imp 6041 89
all 6042
imp 6043 89
imp 6039 6044
= 5959 17
imp 6046 89
all 6047
imp 6048 89
= 5959 69
imp 6050 89
all 6051
imp 6052 89
imp 6049 6053
all 6054
spec 249 5665 1139
spec 6055 5668 6056
spec 6045 5942 6057
= 7 512
imp 6059 89
all 6060
imp 6061 89
* 6 519
s 6063
* 6064 1
= 6065 6035
imp 6066 89
all 6067
imp 6068 89
imp 6062 6069
spec 6070 5 1139
mp 511 6071 1139
mp 6033 6058 6072
mp 5919 6029 6073
intro 6074
intro 6075
gen 6076
gen 6077
mp 5746 5915 6078
intro 6079
mp 5749 5755 6080
intro 6081
mp 5717 1139 6082
intro 6083
gen 6084
mp 5676 5699 6085
intro 6086
dne 6087
intro 6088
intro 6089
intro 6090
gen 6091
gen 6092
gen 6093
gen 6094
mp 552 5659 6095
intro 6096
mp 460 1139 1139
intro 6098
intro 6099
mp 468 1139 6100
intro 6101
dne 6102
mp 460 1139 6103
mp 466 1139 1139
intro 6105
intro 6106
mp 468 1139 6107
intro 6108
dne 6109
= 3172 5700
imp 6111 89
all 6112
imp 6113 89
= 4904 17
imp 6115 89
all 6116
+ 519 112
+ 1174 127
= 6118 6119
imp 6120 89
all 6121
imp 6122 89
* 8 998
+ 6124 112
= 3172 6125
spec 6121 8 1139
* 18 1169
+ 6128 127
= 4082 6129
* 5 998
+ 6131 112
= 1 519
refl 512
law 6134
subst 6133 512 6132 1139 6135
* 17 1169
+ 6137 127
+ 6138 1
= 6139 6129
= 1 112
* 1169 5
= 1 6142
refl 4904
law 6144
subst 6143 4904 17 1139 6145
refl 17
law 6147
subst 6141 17 4904 6146 6148
+ 6138 6142
= 6150 1
* 127 364
* 1 6152
* 1 364
* 5 6152
* 5 364
+ 6156 112
+ 6155 6157
+ 5 6158
+ 6154 6159
+ 6153 6160
+ 1 6161
= 1 6129
= 6129 1
+ 6155 6156
+ 5 6165
+ 6154 6166
+ 6153 6167
+ 1 6168
+ 6169 112
* 364 512
* 5 6171
* 5 512
* 17 6171
* 17 512
+ 6174 6175
+ 17 6176
+ 6173 6177
+ 6172 6178
+ 5 6179
+ 6180 127
= 6181 1
+ 6168 112
+ 1 6183
+ 6179 127
+ 5 6185
= 6186 8
= 6185 1
+ 6167 112
+ 6153 6189
+ 6178 127
+ 6172 6191
+ 6172 1
= 6192 6193
= 6191 1
+ 6166 112
+ 6154 6196
+ 6177 127
+ 6173 6198
+ 6173 1
= 6199 6200
= 6198 1
+ 6165 112
+ 5 6203
+ 6176 127
+ 17 6205
= 6206 25
+ 6176 1
+ 6175 1
+ 6174 6209
= 6208 6210
* 512 519
* 112 6212
+ 6213 5
+ 6214 1
+ 6213 8
= 6215 6216
all 6217
spec 23 6155 1139
spec 6218 6156 6219
spec 6211 112 6220
refl 6204
law 6222
subst 6207 6203 6158 6221 6223
+ 6177 1
+ 17 6208
= 6225 6226
+ 112 8
= 159 6228
all 6229
spec 23 5 1139
spec 6230 6165 6231
spec 6227 112 6232
subst 6202 6204 6159 6224 6233
refl 6197
law 6235
subst 6201 6196 6159 6234 6236
+ 6178 1
+ 6173 6225
= 6238 6239
* 17 519
+ 6241 5
+ 6242 1
+ 6241 8
= 6243 6244
all 6245
spec 23 6154 1139
spec 6246 6166 6247
spec 6240 112 6248
subst 6195 6197 6160 6237 6249
refl 6190
law 6251
subst 6194 6189 6160 6250 6252
+ 6179 1
+ 6172 6238
= 6254 6255
* 17 6212
+ 6257 5
+ 6258 1
+ 6257 8
= 6259 6260
all 6261
spec 23 6153 1139
spec 6262 6167 6263
spec 6256 112 6264
subst 6188 6190 6161 6253 6265
refl 6184
law 6267
subst 6187 6183 6161 6266 6268
+ 6180 1
+ 5 6254
= 6270 6271
spec 23 1 1139
spec 22 6168 6273
spec 6272 112 6274
subst 6182 6184 6162 6269 6275
= 6129 5063
= 6128 1
+ 6152 364
+ 51 6279
* 13 6280
+ 5 17
+ 6171 512
+ 51 6283
* 6282 6284
= 6285 1
+ 6153 6154
+ 1 6287
+ 6288 6166
+ 6172 6173
+ 5 6290
+ 6291 6177
= 6292 1
+ 6287 6166
+ 1 6294
+ 6290 6177
+ 5 6296
= 6297 8
+ 6290 1
+ 6172 6200
= 6299 6300
spec 6262 6154 6263
spec 6301 6166 6302
refl 6295
law 6304
subst 6298 6294 6168 6303 6305
+ 6291 1
+ 5 6299
= 6307 6308
spec 22 6287 6273
spec 6309 6166 6310
subst 6293 6295 6169 6306 6311
* 1 6280
* 5 6280
+ 6313 6314
* 5 6284
* 17 6284
+ 6316 6317
= 6318 1
+ 6288 6314
+ 6291 6317
= 6321 6307
= 6317 1
* 5 51
* 5 6279
+ 6324 6325
* 17 51
* 17 6283
+ 6327 6328
= 6329 1
+ 5 6325
+ 17 6328
= 6332 25
+ 6171 1
* 17 6334
+ 6174 70
= 6335 6336
* 112 8
+ 148 238
= 6338 6339
all 6340
spec 74 5 1139
spec 6341 6152 6342
spec 6337 364 6343
refl 6331
law 6345
subst 6333 6325 6165 6344 6346
+ 1 6328
= 6329 6348
spec 53 5 1139
refl 6326
law 6351
subst 6349 6324 5 6350 6352
subst 6330 6331 6166 6347 6353
* 17 216
+ 6327 70
= 6355 6356
spec 6341 51 6342
spec 6357 6279 6358
subst 6323 6326 6166 6354 6359
refl 6320
law 6361
subst 6322 6314 6166 6360 6362
+ 1 6317
= 6318 6364
= 6316 1
* 1 6279
+ 52 6367
* 5 6283
+ 6324 6369
= 6370 1
+ 1 6367
+ 5 6369
= 6373 8
* 5 6334
+ 6172 59
= 6375 6376
spec 74 1 1139
spec 73 6152 6378
spec 6377 364 6379
refl 6372
law 6381
subst 6374 6367 6287 6380 6382
+ 1 6369
= 6370 6384
spec 53 1 1139
refl 6368
law 6387
subst 6385 52 1 6386 6388
subst 6371 6372 6288 6383 6389
* 5 216
+ 6324 59
= 6391 6392
spec 73 51 6378
spec 6393 6279 6394
subst 6366 6368 6288 6390 6395
refl 6315
law 6397
subst 6365 6313 6288 6396 6398
subst 6319 6320 6289 6363 6399
* 6282 1
+ 59 70
= 6401 6402
spec 80 1 1139
spec 79 5 6404
spec 6403 6280 6405
subst 6286 6315 6289 6400 6406
subst 6286 6289 6169 6312 6407
* 13 998
* 6282 1169
= 6410 6401
= 1169 1
+ 6279 51
+ 6283 51
= 6414 1
+ 51 364
+ 6152 6416
+ 6171 216
+ 51 6334
= 6418 6419
+ 6212 8
+ 6212 1
+ 5 6422
= 6421 6423
all 6424
spec 34 6152 1139
spec 6425 51 6426
spec 6420 364 6427
+ 364 51
+ 6152 6429
+ 512 51
+ 6171 6431
= 6432 6334
+ 1 512
= 1190 6434
spec 15 364 1139
spec 6435 51 6436
refl 6430
law 6438
subst 6433 6429 6416 6437 6439
+ 6283 1
+ 6171 1190
= 6441 6442
+ 6212 5
+ 6444 1
= 6445 6421
all 6446
spec 23 6152 1139
spec 6447 364 6448
spec 6443 51 6449
subst 6415 6430 6417 6440 6450
subst 6415 6417 6280 6428 6451
s 6279
= 1 6414
+ 6279 0
s 6455
+ 6283 0
s 6457
= 6458 193
add0 6279
law 6460
refl 6456
law 6462
subst 6459 6455 6279 6461 6463
addS 6279 0
law 6465
subst 6415 6456 6453 6464 6466
refl 6413
law 6468
subst 6454 6413 6453 6467 6469
= 1169 193
= 1168 1
+ 51 127
* 6473 364
* 6416 512
= 6475 1
+ 364 6152
spec 6435 6152 6436
+ 739 6152
+ 1281 6171
+ 1 6171
= 6480 6481
spec 56 364 1139
refl 6479
law 6484
subst 6482 739 364 6483 6485
* 6416 1
* 364 1
+ 55 6488
= 6487 6489
spec 3460 127 3461
spec 6490 364 6491
subst 6476 6479 6477 6486 6492
subst 6476 6477 6279 6478 6493
* 1 512
= 1168 6495
= 563 1
+ 127 51
= 1148 5067
spec 15 127 1139
spec 6499 51 6500
= 1 6429
= 6429 1
+ 127 0
s 6504
+ 364 0
s 6506
= 6507 193
add0 127
law 6509
refl 6505
law 6511
subst 6508 6504 127 6510 6512
addS 127 0
law 6514
subst 6503 6505 561 6513 6515
refl 6498
law 6517
subst 6502 6498 561 6516 6518
subst 6497 6498 6473 6501 6519
refl 997
law 6521
subst 6496 561 6473 6520 6522
subst 6472 6474 6279 6494 6523
refl 998
law 6525
subst 6471 997 6279 6524 6526
subst 6412 6453 6413 6470 6527
subst 6412 6413 6280 6452 6528
refl 6409
law 6530
subst 6411 998 6280 6529 6531
= 6128 1174
spec 5641 1 5642
refl 6124
law 6535
subst 6533 8 13 6534 6536
subst 6278 6409 6281 6532 6537
subst 6278 6281 6169 6408 6538
refl 6125
law 6540
subst 6277 6124 6169 6539 6541
subst 6164 6170 6162 6276 6542
subst 6163 6125 6162 6543 6541
+ 6159 6288
+ 6175 127
+ 6174 6546
+ 17 6547
+ 6548 6291
= 6549 1
+ 6154 6158
+ 6153 6551
+ 1 6552
+ 5 6553
+ 6173 6547
+ 6172 6555
+ 5 6556
+ 17 6557
= 6558 1
+ 5 6552
+ 1 6560
+ 17 6556
+ 5 6562
= 6563 8
= 6562 1
+ 5 6551
+ 6153 6566
+ 17 6555
+ 6172 6568
= 6569 6193
+ 17 6200
+ 6173 25
= 6571 6572
+ 5 113
= 6228 6574
all 6575
spec 34 5 1139
spec 6576 6154 6577
spec 6573 6158 6578
refl 6567
law 6580
subst 6570 6566 6160 6579 6581
+ 17 6193
+ 6172 25
= 6583 6584
spec 6576 6153 6577
spec 6585 6551 6586
subst 6565 6567 6161 6582 6587
refl 6561
law 6589
subst 6564 6560 6161 6588 6590
spec 6576 1 6577
spec 32 6552 6592
subst 6559 6561 6162 6591 6593
+ 6158 6288
+ 5 6595
+ 6547 6291
+ 17 6597
= 6598 25
= 6597 1
+ 6154 6157
+ 6153 6601
+ 1 6602
+ 6155 6603
+ 6173 6546
+ 6172 6605
+ 5 6606
+ 6174 6607
= 6608 1
+ 6155 6602
+ 1 6610
+ 6174 6606
+ 5 6612
= 6613 8
= 6612 1
+ 6155 6601
+ 6153 6616
+ 6174 6605
+ 6172 6618
= 6619 6193
+ 6174 6200
+ 6174 1
+ 6173 6622
= 6621 6623
+ 6213 1
+ 5 6625
= 6216 6626
all 6627
spec 34 6155 1139
spec 6628 6154 6629
spec 6624 6157 6630
refl 6617
law 6632
subst 6620 6616 6551 6631 6633
+ 6174 6193
+ 6172 6622
= 6635 6636
spec 6628 6153 6629
spec 6637 6601 6638
subst 6615 6617 6552 6634 6639
refl 6611
law 6641
subst 6614 6610 6552 6640 6642
+ 6174 8
+ 5 6622
= 6644 6645
spec 6628 1 6629
spec 6646 6602 6647
subst 6609 6611 6553 6643 6648
+ 6157 6288
+ 6155 6650
+ 6546 6291
+ 6174 6652
= 6653 6622
= 6652 1
+ 6154 112
+ 6153 6656
+ 1 6657
+ 6156 6658
+ 6173 127
+ 6172 6660
+ 5 6661
+ 6175 6662
= 6663 1
+ 6156 6657
+ 1 6665
+ 6175 6661
+ 5 6667
= 6668 8
= 6667 1
+ 6156 6656
+ 6153 6671
+ 6175 6660
+ 6172 6673
= 6674 6193
+ 6175 6200
+ 6173 6209
= 6676 6677
* 112 519
+ 6679 8
+ 6679 1
+ 5 6681
= 6680 6682
all 6683
spec 34 6156 1139
spec 6684 6154 6685
spec 6678 112 6686
refl 6672
law 6688
subst 6675 6671 6601 6687 6689
+ 6175 6193
+ 6172 6209
= 6691 6692
spec 6684 6153 6685
spec 6693 6656 6694
subst 6670 6672 6602 6690 6695
refl 6666
law 6697
subst 6669 6665 6602 6696 6698
+ 6175 8
+ 5 6209
= 6700 6701
spec 6684 1 6685
spec 6702 6657 6703
subst 6664 6666 6603 6699 6704
+ 112 6288
+ 6156 6706
+ 127 6291
+ 6175 6708
= 6709 6209
= 6708 1
+ 112 6287
+ 1 6712
+ 127 6290
+ 5 6714
= 6715 8
= 6714 1
+ 112 6154
+ 6153 6718
+ 127 6173
+ 6172 6720
= 6721 6193
= 128 5063
spec 15 112 1139
spec 6723 6154 6724
refl 6719
law 6726
subst 6722 6718 6656 6725 6727
+ 127 6193
+ 6172 128
= 6729 6730
+ 364 8
+ 5 1148
= 6732 6733
all 6734
spec 34 112 1139
spec 6735 6153 6736
spec 6731 6154 6737
subst 6717 6719 6657 6728 6738
refl 6713
law 6740
subst 6716 6712 6657 6739 6741
+ 127 8
+ 5 128
= 6743 6744
spec 6735 1 6736
spec 6745 6287 6746
subst 6711 6713 6658 6742 6747
refl 6707
law 6749
subst 6710 6706 6658 6748 6750
+ 6546 1
+ 6175 128
= 6752 6753
+ 6679 5
+ 6755 1
= 6756 6680
all 6757
spec 23 6156 1139
spec 6758 112 6759
spec 6754 6288 6760
subst 6655 6707 6659 6751 6761
subst 6655 6659 6603 6705 6762
refl 6651
law 6764
subst 6654 6650 6603 6763 6765
+ 6547 1
+ 6174 6752
= 6767 6768
spec 6218 6157 6219
spec 6769 6288 6770
subst 6600 6651 6604 6766 6771
subst 6600 6604 6553 6649 6772
refl 6596
law 6774
subst 6599 6595 6553 6773 6775
+ 6548 1
+ 17 6767
= 6777 6778
spec 6230 6158 6231
spec 6779 6288 6780
subst 6550 6596 6554 6776 6781
subst 6550 6554 6162 6594 6782
+ 6159 4904
+ 6548 6142
= 6785 6777
= 6142 1
* 6280 1
* 6284 5
= 6789 1
* 6279 1
+ 55 6791
* 6283 5
+ 3332 6793
= 6794 1
+ 1 6791
+ 5 6793
= 6797 8
= 6793 1
* 6152 1
+ 6800 6488
* 6171 5
+ 6802 2905
= 6803 1
+ 6153 6488
+ 6172 2905
= 6806 6193
* 512 1
= 6808 6495
spec 66 364 1139
spec 6809 1 6810
refl 6805
law 6812
subst 6807 6488 6154 6811 6813
+ 1 2905
= 6803 6815
= 6802 1
* 127 6154
* 364 6173
= 6819 1
* 1 127
* 6821 364
* 6156 1
* 5 6488
= 6823 6824
spec 86 1 1139
spec 85 127 6826
spec 6825 364 6827
* 127 1
* 6829 364
* 1031 512
= 6831 6495
= 6488 6154
spec 66 127 1139
spec 6833 1 6834
refl 6830
law 6836
subst 6832 6829 6821 6835 6837
= 1 6831
* 1031 1
* 364 59
= 6840 6841
* 2905 1
* 512 59
= 6843 6844
all 6845
spec 86 127 1139
spec 6846 1 6847
spec 6842 364 6848
subst 6839 6830 6818 6849 6837
subst 6820 6830 6822 6838 6850
subst 6820 6822 6153 6828 6851
* 127 6488
* 364 2905
= 6854 6488
refl 6853
law 6856
subst 6855 6488 6154 6811 6857
* 6171 1
* 364 6808
= 6859 6860
spec 6846 364 6847
spec 6861 1 6862
subst 6817 6853 6818 6858 6863
subst 6817 6818 6153 6852 6864
refl 6801
law 6866
subst 6816 6800 6153 6865 6867
subst 6804 6805 6287 6814 6868
* 6283 1
+ 6859 6808
= 6870 6871
* 6444 1
* 6212 1
+ 6874 59
= 6873 6875
all 6876
spec 80 6152 1139
spec 6877 364 6878
spec 6872 1 6879
subst 6799 6801 6287 6869 6880
refl 6796
law 6882
subst 6798 6791 6287 6881 6883
+ 1 6793
= 6794 6885
spec 56 1 1139
refl 6792
law 6888
subst 6886 55 1 6887 6889
subst 6795 6796 6288 6884 6890
* 6284 1
+ 55 6870
= 6892 6893
spec 3460 6279 3461
spec 6894 1 6895
subst 6790 6792 6288 6891 6896
= 6142 64
subst 6898 998 6280 6529 6145
subst 6787 6788 6288 6897 6899
refl 6784
law 6901
subst 6786 4904 6288 6900 6902
+ 1 6142
= 6150 6904
= 6138 1
= 6138 5063
= 6137 1
= 6137 70
refl 6131
law 6910
subst 6909 998 6280 6529 6911
subst 6908 6314 6166 6360 6912
refl 6132
law 6914
subst 6907 6131 6166 6913 6915
subst 6906 6196 6159 6234 6916
+ 6132 4904
refl 6918
law 6919
subst 6905 6132 6159 6917 6920
subst 6151 6784 6545 6903 6921
subst 6151 6545 6162 6783 6922
subst 6151 6162 6125 6544 6923
subst 6140 4904 17 6149 6924
subst 6130 6132 512 6136 6925
mp 6126 6127 6926
intro 6927
mp 6123 1139 6928
intro 6929
gen 6930
mp 6117 1139 6931
intro 6932
dne 6933
mp 6114 1139 6934
intro 6935
gen 6936
mp 465 6110 6937
intro 6938
dne 6939
mp 479 6104 6940
intro 6941
intro 6942
intro 6943
gen 6944
gen 6945
gen 6946
gen 6947
gen 6948
mp 489 6097 6949
intro 6950
* 127 112
+ 6952 17
* 666 6953
+ 112 6954
= 6955 1
* 1 2706
* 1 2528
* 112 112
* 17 6959
* 1 6960
+ 17 2528
+ 5 6962
+ 6961 6963
+ 6958 6964
+ 6957 6965
+ 64 6966
* 5 6953
+ 6968 112
* 6969 561
+ 6970 17
= 1 6971
= 6971 1
+ 6961 6962
+ 6958 6974
+ 6957 6975
+ 64 6976
+ 6977 5
* 17 127
* 5 6979
* 5 3121
* 127 127
* 112 6982
* 5 6983
+ 112 3121
+ 6984 6985
+ 6981 6986
+ 6980 6987
+ 884 6988
+ 6989 17
= 6990 1
+ 6976 5
+ 64 6992
+ 6988 17
+ 884 6994
= 6995 3141
= 6994 1
+ 6975 5
+ 6957 6998
+ 6987 17
+ 6980 7000
+ 6980 1
= 7001 7002
= 7000 1
+ 6974 5
+ 6958 7005
+ 6986 17
+ 6981 7007
+ 6981 1
= 7008 7009
= 7007 1
+ 6962 5
+ 6961 7012
+ 6985 17
+ 6984 7014
+ 6984 1
= 7015 7016
= 7014 1
+ 5 2528
+ 17 7019
+ 112 25
+ 17 113
= 7021 7022
all 6745
spec 34 17 1139
spec 7024 5 7025
spec 7023 2528 7026
+ 2528 5
+ 17 7028
+ 3121 17
+ 112 7030
= 7031 113
+ 1 3121
= 3287 7033
spec 15 2528 1139
spec 7034 5 7035
refl 7029
law 7037
subst 7032 7028 7019 7036 7038
+ 6985 1
+ 112 3287
= 7040 7041
+ 3160 1
= 7043 6743
all 7044
spec 23 17 1139
spec 7045 2528 7046
spec 7042 5 7047
subst 7018 7029 7020 7039 7048
subst 7018 7020 6963 7027 7049
refl 7013
law 7051
subst 7017 7012 6963 7050 7052
+ 6986 1
+ 6984 7040
= 7054 7055
* 364 364
* 127 7057
* 17 7058
+ 7059 5
+ 7060 1
+ 7059 8
= 7061 7062
all 7063
spec 23 6961 1139
spec 7064 6962 7065
spec 7056 5 7066
subst 7011 7013 6964 7053 7067
refl 7006
law 7069
subst 7010 7005 6964 7068 7070
+ 6987 1
+ 6981 7054
= 7072 7073
* 17 6152
+ 7075 5
+ 7076 1
+ 7075 8
= 7077 7078
all 7079
spec 23 6958 1139
spec 7080 6974 7081
spec 7074 5 7082
subst 7004 7006 6965 7071 7083
refl 6999
law 7085
subst 7003 6998 6965 7084 7086
+ 6988 1
+ 6980 7072
= 7088 7089
* 112 364
* 17 7091
+ 7092 5
+ 7093 1
+ 7092 8
= 7094 7095
all 7096
spec 23 6957 1139
spec 7097 6975 7098
spec 7090 5 7099
subst 6997 6999 6966 7087 7100
refl 6993
law 7102
subst 6996 6992 6966 7101 7103
+ 6989 1
+ 884 7088
= 7105 7106
+ 7028 1
+ 2528 8
= 7108 7109
all 7110
spec 23 64 1139
spec 7111 6976 7112
spec 7107 5 7113
subst 6991 6993 6967 7104 7114
= 6971 42
= 6970 1
+ 6958 17
+ 64 7118
+ 51 112
* 7119 7120
+ 6981 112
+ 884 7122
* 7123 6473
= 7124 1
+ 64 6957
+ 7126 6975
+ 884 6980
+ 7128 1
+ 884 7002
= 7129 7130
spec 7111 6957 7112
spec 7131 6975 7132
* 64 7120
* 7118 7120
+ 7134 7135
* 884 6473
* 7122 6473
+ 7137 7138
= 7139 1
+ 7126 7135
+ 7128 7138
= 7142 7129
= 7138 1
+ 6958 6961
+ 7145 6962
+ 6981 6984
+ 7147 1
+ 6981 7016
= 7148 7149
spec 7080 6961 7081
spec 7150 6962 7151
* 6958 7120
* 17 7120
+ 7153 7154
* 6981 6473
* 112 6473
+ 7156 7157
= 7158 1
+ 7145 7154
+ 7147 7157
= 7161 7148
= 7157 1
+ 6327 2528
* 112 51
+ 7165 3121
= 7166 7033
spec 53 17 1139
refl 7164
law 7169
subst 7167 6327 17 7168 7170
* 112 216
+ 7165 238
= 7172 7173
* 127 8
* 127 5
+ 7176 6829
= 7175 7177
all 7178
spec 74 17 1139
spec 7179 51 7180
spec 7174 112 7181
subst 7163 7164 6962 7171 7182
refl 7160
law 7184
subst 7162 7154 6962 7183 7185
+ 1 7157
= 7158 7187
= 7156 1
* 6958 51
* 6958 112
+ 7190 7191
* 6981 51
* 6981 127
+ 7193 7194
= 7195 1
+ 6958 7191
+ 6981 7194
= 7198 7009
= 7194 1
* 2528 112
* 1 7201
* 3121 127
* 5 7203
= 7204 59
* 3121 1
* 112 6829
= 7206 7207
* 7176 1
* 127 59
= 7209 7210
all 7211
spec 86 17 1139
spec 7212 112 7213
spec 7208 112 7214
refl 7202
law 7216
subst 7205 7201 6960 7215 7217
* 6981 1
* 5 7206
= 7219 7220
spec 85 2528 6826
spec 7221 112 7222
subst 7200 7202 6961 7218 7223
refl 7197
law 7225
subst 7199 7191 6961 7224 7226
+ 1 7194
= 7195 7228
spec 53 6958 1139
refl 7192
law 7231
subst 7229 7190 6958 7230 7232
subst 7196 7197 7145 7227 7233
* 6981 216
+ 7193 7219
= 7235 7236
* 7075 8
* 7075 5
* 7075 1
+ 7239 7240
= 7238 7241
all 7242
spec 74 6958 1139
spec 7243 51 7244
spec 7237 112 7245
subst 7189 7192 7145 7234 7246
refl 7155
law 7248
subst 7188 7153 7145 7247 7249
subst 7159 7160 7146 7186 7250
* 7122 1
+ 7219 238
= 7252 7253
* 7076 1
+ 7240 59
= 7255 7256
all 7257
spec 80 6958 1139
spec 7258 17 7259
spec 7254 7120 7260
subst 7144 7155 7146 7251 7261
subst 7144 7146 6975 7152 7262
refl 7141
law 7264
subst 7143 7135 6975 7263 7265
+ 1 7138
= 7139 7267
= 7137 1
* 64 51
* 64 112
+ 7270 7271
* 884 51
* 884 127
+ 7273 7274
= 7275 1
+ 64 7271
+ 884 7274
= 7278 3141
* 884 1
* 5 70
= 7280 7281
spec 85 5 6826
spec 7282 112 7283
refl 7277
law 7285
subst 7279 7271 6957 7284 7286
+ 1 7274
= 7275 7288
spec 53 64 1139
refl 7272
law 7291
subst 7289 7270 64 7290 7292
subst 7276 7277 7126 7287 7293
* 884 216
+ 7273 7280
= 7295 7296
* 2528 8
* 2528 5
* 2528 1
+ 7299 7300
= 7298 7301
all 7302
spec 74 64 1139
spec 7303 51 7304
spec 7297 112 7305
subst 7269 7272 7126 7294 7306
refl 7136
law 7308
subst 7268 7134 7126 7307 7309
subst 7140 7141 7127 7266 7310
* 7123 1
+ 7280 7252
= 7312 7313
* 7028 1
+ 7300 59
= 7315 7316
all 7317
spec 80 64 1139
spec 7318 7118 7319
spec 7314 7120 7320
subst 7125 7136 7127 7311 7321
subst 7125 7127 6977 7133 7322
* 7119 283
* 7123 561
= 7325 7312
= 561 1
+ 112 51
spec 6723 51 6724
= 1 6498
= 6498 1
+ 112 0
s 7332
= 6505 193
add0 112
law 7335
refl 7333
law 7337
subst 7334 7332 112 7336 7338
addS 112 0
law 7340
subst 7331 7333 283 7339 7341
refl 7328
law 7343
subst 7330 7328 283 7342 7344
subst 7327 7328 7120 7329 7345
refl 7324
law 7347
subst 7326 283 7120 7346 7348
* 1 561
= 6970 7350
= 6969 1
+ 64 6958
+ 7353 17
+ 884 6981
+ 7355 1
+ 884 7009
= 7356 7357
spec 7111 6958 7112
spec 7358 17 7359
= 6969 4082
= 6968 1
* 1 7019
* 5 25
+ 884 59
= 7364 7365
spec 73 5 6378
spec 7366 2528 7367
= 6968 59
= 6953 1
= 6953 42
= 6829 6821
spec 66 112 1139
spec 7372 17 7373
refl 445
law 7375
subst 7371 348 2528 7374 7376
subst 7370 7028 7019 7036 7377
refl 448
law 7379
subst 7369 445 7019 7378 7380
subst 7362 7363 7353 7368 7381
refl 449
law 7383
subst 7361 448 7353 7382 7384
subst 7352 7354 7119 7360 7385
refl 450
law 7387
subst 7351 449 7119 7386 7388
subst 7117 7324 7121 7349 7389
subst 7117 7121 6977 7323 7390
refl 451
law 7392
subst 7116 450 6977 7391 7393
subst 6973 6978 6967 7115 7394
subst 6972 451 6967 7395 7393
+ 6961 7019
+ 6958 7397
+ 6957 7398
+ 64 7399
+ 17 7400
+ 17 3121
+ 6984 7402
+ 6981 7403
+ 6980 7404
+ 884 7405
+ 112 7406
= 7407 1
+ 17 7399
+ 64 7409
+ 112 7405
+ 884 7411
= 7412 3141
= 7411 1
+ 17 7398
+ 6957 7415
+ 112 7404
+ 6980 7417
= 7418 7002
= 7417 1
+ 17 7397
+ 6958 7421
+ 112 7403
+ 6981 7423
= 7424 7009
= 7423 1
+ 6961 7020
+ 112 7402
+ 6984 7428
= 7429 7016
refl 7427
law 7431
subst 7430 7020 6963 7027 7432
+ 112 7016
+ 6984 113
= 7434 7435
spec 7024 6961 7025
spec 7436 7019 7437
subst 7426 7427 6964 7433 7438
refl 7422
law 7440
subst 7425 7421 6964 7439 7441
+ 112 7009
+ 6981 113
= 7443 7444
spec 7024 6958 7025
spec 7445 7397 7446
subst 7420 7422 6965 7442 7447
refl 7416
law 7449
subst 7419 7415 6965 7448 7450
+ 112 7002
+ 6980 113
= 7452 7453
spec 7024 6957 7025
spec 7454 7398 7455
subst 7414 7416 6966 7451 7456
refl 7410
law 7458
subst 7413 7409 6966 7457 7459
+ 112 3141
+ 884 113
= 7461 7462
spec 7024 64 7025
spec 7463 7399 7464
subst 7408 7410 6967 7460 7465
= 6955 113
= 6954 1
* 1 112
+ 1 7469
+ 51 7470
* 7471 7019
* 5 127
+ 5 7473
+ 51 7474
* 7475 7402
= 7476 1
+ 6957 7145
+ 64 7478
+ 7019 7479
+ 6980 7147
+ 884 7481
+ 7402 7482
= 7483 1
+ 6961 2528
+ 6958 7485
+ 6957 7486
+ 64 7487
+ 5 7488
+ 6984 3121
+ 6981 7490
+ 6980 7491
+ 884 7492
+ 17 7493
= 7494 1
+ 5 7487
+ 64 7496
+ 17 7492
+ 884 7498
= 7499 3141
= 7498 1
+ 5 7486
+ 6957 7502
+ 17 7491
+ 6980 7504
= 7505 7002
= 7504 1
+ 5 7485
+ 6958 7508
+ 17 7490
+ 6981 7510
= 7511 7009
+ 17 7016
+ 6984 25
= 7513 7514
spec 6576 6961 6577
spec 7515 2528 7516
refl 7509
law 7518
subst 7512 7508 7397 7517 7519
+ 17 7009
+ 6981 25
= 7521 7522
spec 6576 6958 6577
spec 7523 7485 7524
subst 7507 7509 7398 7520 7525
refl 7503
law 7527
subst 7506 7502 7398 7526 7528
+ 17 7002
+ 6980 25
= 7530 7531
spec 6576 6957 6577
spec 7532 7486 7533
subst 7501 7503 7399 7529 7534
refl 7497
law 7536
subst 7500 7496 7399 7535 7537
+ 17 3141
+ 884 25
= 7539 7540
spec 6576 64 6577
spec 7541 7487 7542
subst 7495 7497 7400 7538 7543
+ 2528 7479
+ 5 7545
+ 3121 7482
+ 17 7547
= 7548 25
= 7547 1
+ 2528 7478
+ 64 7551
+ 3121 7481
+ 884 7553
= 7554 3141
= 7553 1
+ 2528 7145
+ 6957 7557
+ 3121 7147
+ 6980 7559
= 7560 7002
= 7559 1
+ 2528 6961
+ 6958 7563
+ 3121 6984
+ 6981 7565
= 7566 7009
spec 7034 6961 7035
refl 7564
law 7569
subst 7567 7563 7485 7568 7570
+ 3121 7009
+ 6981 3287
= 7572 7573
+ 6152 8
+ 6152 1
+ 5 7576
= 7575 7577
all 7578
spec 34 2528 1139
spec 7579 6958 7580
spec 7574 6961 7581
subst 7562 7564 7486 7571 7582
refl 7558
law 7584
subst 7561 7557 7486 7583 7585
+ 3121 7002
+ 6980 3287
= 7587 7588
spec 7579 6957 7580
spec 7589 7145 7590
subst 7556 7558 7487 7586 7591
refl 7552
law 7593
subst 7555 7551 7487 7592 7594
+ 3121 3141
+ 884 3287
= 7596 7597
spec 7579 64 7580
spec 7598 7478 7599
subst 7550 7552 7488 7595 7600
refl 7546
law 7602
subst 7549 7545 7488 7601 7603
+ 7402 1
+ 17 3287
= 7605 7606
spec 6230 2528 6231
spec 7607 7479 7608
subst 7484 7546 7489 7604 7609
subst 7484 7489 7400 7544 7610
* 51 7019
* 7470 7019
+ 7612 7613
* 51 7402
* 7474 7402
+ 7615 7616
= 7617 1
+ 7019 7613
+ 7402 7616
= 7620 7605
= 7616 1
+ 6957 6961
+ 7353 7623
+ 6980 6984
+ 7355 7625
= 7626 1
+ 6958 7623
+ 64 7628
+ 6981 7625
+ 884 7630
= 7631 3141
+ 6981 7002
+ 6980 7009
= 7633 7634
+ 7075 1
+ 5 7636
= 7078 7637
all 7638
spec 34 6958 1139
spec 7639 6957 7640
spec 7635 6961 7641
refl 7629
law 7643
subst 7632 7628 7478 7642 7644
spec 7358 7623 7359
subst 7627 7629 7479 7645 7646
* 7469 7019
+ 7363 7648
* 5 7402
* 7473 7402
+ 7650 7651
= 7652 1
+ 7353 7648
+ 7355 7651
= 7655 7356
= 7651 1
* 7469 5
* 7469 2528
+ 7658 7659
* 7473 17
* 7473 3121
+ 7661 7662
= 7663 1
+ 6957 7659
+ 6980 7662
= 7666 7002
= 7662 1
* 112 2528
* 1 7669
* 127 3121
* 5 7671
= 7672 59
= 7671 1
* 348 112
* 6952 127
= 7676 6821
refl 7675
law 7678
subst 7677 348 2528 7374 7679
= 1 7676
* 6952 1
* 127 238
= 7682 7683
all 6842
spec 86 112 1139
spec 7685 17 7686
spec 7684 112 7687
subst 7681 7675 7669 7688 7679
subst 7674 7675 7201 7680 7689
subst 7674 7201 6960 7215 7690
refl 7670
law 7692
subst 7673 7669 6960 7691 7693
* 7473 1
* 5 6829
= 7695 7696
spec 85 112 6826
spec 7697 2528 7698
subst 7668 7670 6961 7694 7699
refl 7665
law 7701
subst 7667 7659 6961 7700 7702
+ 1 7662
= 7663 7704
= 7661 1
* 1 148
* 5 146
= 7708 59
spec 7372 5 7373
refl 7707
law 7711
subst 7709 148 2706 7710 7712
spec 7697 5 7698
subst 7706 7707 6957 7713 7714
refl 7660
law 7716
subst 7705 7658 6957 7715 7717
subst 7664 7665 7623 7703 7718
* 7473 25
+ 7661 7695
= 7720 7721
* 17 364
* 7723 8
* 7723 5
* 7723 1
+ 7725 7726
= 7724 7727
all 7728
spec 74 7469 1139
spec 7729 5 7730
spec 7722 2528 7731
subst 7657 7660 7623 7719 7732
refl 7654
law 7734
subst 7656 7648 7623 7733 7735
+ 1 7651
= 7652 7737
refl 7649
law 7739
subst 7738 7363 7353 7368 7740
subst 7653 7654 7624 7736 7741
* 7474 1
+ 59 7695
= 7743 7744
spec 79 7469 6404
spec 7745 7019 7746
subst 7622 7649 7624 7742 7747
subst 7622 7624 7479 7647 7748
refl 7619
law 7750
subst 7621 7613 7479 7749 7751
+ 1 7616
= 7617 7753
= 7615 1
* 51 2528
+ 3332 7756
* 51 3121
+ 3311 7758
= 7759 1
+ 5 7756
+ 17 7758
= 7762 25
spec 56 2528 1139
refl 7761
law 7765
subst 7763 7756 2528 7764 7766
+ 1 7758
= 7759 7768
refl 7757
law 7770
subst 7769 3332 5 3382 7771
subst 7760 7761 7019 7767 7772
* 51 25
+ 3311 55
= 7774 7775
* 51 8
+ 3332 55
= 7777 7778
all 7779
spec 74 51 1139
spec 7780 5 7781
spec 7776 2528 7782
subst 7755 7757 7019 7773 7783
refl 7614
law 7785
subst 7754 7612 7019 7784 7786
subst 7618 7619 7480 7752 7787
* 7475 1
+ 55 7743
= 7789 7790
spec 3460 7470 3461
spec 7791 7019 7792
subst 7477 7614 7480 7788 7793
subst 7477 7480 7400 7611 7794
* 7471 445
* 7475 6953
= 7797 7789
refl 7796
law 7799
subst 7798 445 7019 7378 7800
* 1 6953
= 6954 7802
= 666 1
+ 7470 51
+ 7474 51
= 7806 1
+ 51 7469
+ 1 7808
+ 5 216
+ 51 8
= 7810 7811
spec 34 1 1139
spec 33 51 7813
spec 7812 7469 7814
+ 7469 51
+ 1 7816
+ 7473 51
+ 5 7818
= 7819 8
+ 7473 1
+ 1 7473
= 7821 7822
spec 15 7469 1139
spec 7823 51 7824
refl 7817
law 7826
subst 7820 7816 7808 7825 7827
+ 7474 1
+ 5 7821
= 7829 7830
spec 22 7469 6273
spec 7831 51 7832
subst 7807 7817 7809 7828 7833
subst 7807 7809 7471 7815 7834
s 7470
= 1 7806
+ 7470 0
s 7838
+ 7474 0
s 7840
= 7841 193
add0 7470
law 7843
refl 7839
law 7845
subst 7842 7838 7470 7844 7846
addS 7470 0
law 7848
subst 7807 7839 7836 7847 7849
refl 7805
law 7851
subst 7837 7805 7836 7850 7852
= 666 193
= 568 1
* 7120 1
* 6473 5
= 7857 1
+ 55 238
+ 3332 7176
= 7860 1
+ 1 238
+ 5 7176
= 7863 8
spec 7372 1 7373
refl 7862
law 7866
subst 7864 238 7469 7865 7867
+ 1 7176
= 7860 7869
refl 7859
law 7871
subst 7870 55 1 6887 7872
subst 7861 7862 7470 7868 7873
* 6473 1
+ 55 6829
= 7875 7876
spec 3460 112 3461
spec 7877 1 7878
subst 7858 7859 7470 7874 7879
= 568 64
refl 288
law 7882
subst 7881 283 7120 7346 7883
subst 7855 7856 7470 7880 7884
refl 444
law 7886
subst 7854 288 7470 7885 7887
subst 7804 7836 7805 7853 7888
subst 7804 7805 7471 7835 7889
refl 446
law 7891
subst 7803 444 7471 7890 7892
subst 7468 7796 7472 7801 7893
subst 7468 7472 7400 7795 7894
refl 447
law 7896
subst 7467 446 7400 7895 7897
subst 6956 7401 6967 7466 7898
subst 6956 6967 451 7396 7899
gen 7900
gen 7901
gen 7902
gen 7903
mp 456 6951 7904
intro 7905
imp 423 5672
all 7907
imp 7908 89
all 7909
imp 7910 89
imp 204 7911
all 7912
spec 7912 1 1139
spec 92 1 1139
mp 92 7914 7915
intro 7916
imp 287 5672
all 7918
imp 7919 89
all 7920
imp 7921 89
imp 379 7922
imp 7912 7923
all 7924
= 7 0
imp 7926 89
all 7927
imp 7928 89
imp 7929 434
all 7930
imp 7931 89
all 7932
imp 7933 89
imp 97 7934
ind 7912
* 6 112
s 7937
* 7938 1
* 303 0
s 7940
= 7939 7941
imp 7942 89
all 7943
imp 7944 89
imp 7929 7945
all 7946
spec 7932 0 1139
spec 181 1 1139
imp 97 186
imp 4293 7950
imp 108 1186
imp 2424 7952
all 7953
spec 125 193 1139
spec 7954 0 7955
spec 7951 1 7956
mp 7929 7957 1139
spec 97 1 1139
mp 97 7958 7959
mp 180 7949 7960
intro 7961
dne 7962
intro 7963
gen 7964
mp 7947 7948 7965
intro 7966
intro 7967
mp 7935 7936 7968
spec 4863 5 4864
mp 102 7970 4866
mp 379 7971 1139
mp 204 1139 7972
= 7 561
imp 7974 89
all 7975
imp 7976 89
* 1169 17
s 7978
= 5682 7979
imp 7980 89
all 7981
imp 7982 89
imp 7977 7983
all 7984
imp 7985 89
all 7986
imp 7987 89
* 384 5
= 7989 5884
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
= 169 112
imp 7996 89
all 7997
imp 7998 89
= 113 112
imp 8000 89
all 8001
imp 8002 89
* 514 5
= 8004 5895
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 5663 8011
imp 1147 8012
imp 4422 8013
imp 4415 8014
imp 3960 4469
imp 229 8016
all 8017
* 685 5
s 5927
= 8019 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 379 8027
imp 4558 8028
imp 8018 8029
imp 4465 8030
all 8031
= 216 519
imp 8033 89
all 8034
imp 8035 89
= 59 690
imp 8037 89
all 8038
imp 8039 89
imp 363 8040
imp 229 8041
all 8042
* 1320 5
* 917 1
s 8045
= 8044 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 379 8053
imp 375 8054
imp 8043 8055
imp 8036 8056
all 8057
all 8058
spec 400 112 1139
spec 8059 17 8060
spec 8032 17 8061
spec 8015 5 8062
mp 359 8063 1139
mp 371 8064 1139
spec 92 17 1139
mp 8003 8065 8066
mp 7999 8067 1139
= 7 563
imp 8069 89
all 8070
imp 8071 89
* 1212 17
s 8073
= 6065 8074
imp 8075 89
all 8076
imp 8077 89
imp 8072 8078
all 8079
imp 8080 89
all 8081
imp 8082 89
= 7 1195
imp 8084 89
all 8085
imp 8086 89
* 4709 1
* 4737 17
s 8089
= 8088 8090
imp 8091 89
all 8092
imp 8093 89
imp 8087 8094
all 8095
imp 8096 89
all 8097
imp 8098 89
* 127 8074
+ 8100 17
* 1212 8101
s 8102
= 6065 8103
imp 8104 89
all 8105
imp 8106 89
imp 8072 8107
all 8108
* 17 5884
+ 8110 1
spec 8097 8111 1139
* 1320 1
= 8113 5
imp 8114 89
all 8115
imp 8116 89
s 6142
* 5731 8118
* 112 8118
+ 8120 5
* 1169 8121
s 8122
= 1 8103
* 1212 1
s 8125
* 127 8126
+ 8127 1
* 1212 8128
s 8129
* 6035 8126
= 8130 8131
* 4737 1
s 8133
* 5 8134
+ 8135 1
* 4737 8136
s 8137
* 4737 5
s 8139
* 8140 8134
= 8138 8141
all 8142
spec 411 1169 1139
spec 8143 112 8144
spec 8132 5 8145
refl 8123
law 8147
subst 8124 8123 8119 8146 8148
= 1 127
imp 8150 89
* 6035 8074
= 6065 8152
imp 8153 89
all 8154
imp 8155 89
* 4737 364
s 8157
= 8113 8158
imp 8159 89
all 8160
imp 8161 89
* 8158 5
= 8113 8163
imp 8164 89
all 8165
imp 8166 89
imp 8162 8167
= 5987 17
imp 8169 89
all 8170
imp 8171 89
= 5987 69
imp 8173 89
all 8174
imp 8175 89
imp 8172 8176
all 8177
* 193 512
s 8179
spec 249 8180 1139
spec 8178 5731 8181
spec 8168 8118 8182
= 8088 8158
imp 8184 89
all 8185
imp 8186 89
imp 6062 8187
spec 8188 1 1139
spec 209 127 5615
spec 252 1 1139
spec 251 127 8191
mp 8072 8192 1139
mp 3801 8190 8193
mp 8151 8194 1139
mp 2498 8189 8195
mp 6069 8183 8196
mp 8156 1139 8197
intro 8198
* 4737 112
s 8200
* 8158 8201
= 8088 8202
imp 8203 89
all 8204
imp 8205 89
subst 2291 1 127 1139 2364
* 1195 690
s 8208
* 8209 1
= 8210 5
imp 8211 89
all 8212
imp 8213 89
* 8118 5731
= 1 8152
* 6035 1
* 1 6035
= 8217 8218
spec 66 5731 1139
spec 8219 8118 8220
refl 8119
law 8222
subst 8216 8119 8215 8221 8223
* 563 519
s 8225
* 8226 1
= 8227 8074
imp 8228 89
all 8229
imp 8230 89
= 8210 8201
imp 8232 89
all 8233
imp 8234 89
* 8201 5
= 8210 8236
imp 8237 89
all 8238
imp 8239 89
imp 8235 8240
* 2532 773
s 8242
* 8243 1
= 8244 17
imp 8245 89
all 8246
imp 8247 89
= 8244 69
imp 8249 89
all 8250
imp 8251 89
imp 8248 8252
all 8253
* 561 512
s 8255
spec 249 8256 1139
spec 8254 8118 8257
spec 8241 5731 8258
* 8256 17
= 8260 8118
spec 8229 17 1139
mp 8261 8262 1139
intro 8263
mp 8231 8259 8264
subst 8214 8215 8119 8224 8265
subst 8206 127 1 8207 8266
mp 8156 1139 8267
intro 8268
mp 8151 8199 8269
intro 8270
dne 8271
subst 8117 8119 8123 8149 8272
intro 8273
gen 8274
mp 8109 8112 8275
intro 8276
mp 8099 1139 8277
intro 8278
gen 8279
mp 7992 1139 8280
intro 8281
dne 8282
mp 8083 1139 8283
intro 8284
gen 8285
mp 7995 8068 8286
intro 8287
dne 8288
mp 7988 1139 8289
intro 8290
gen 8291
mp 7910 7973 8292
intro 8293
dne 8294
intro 8295
intro 8296
gen 8297
mp 7925 7969 8298
mp 7913 7917 8299
intro 8300
intro 8301
gen 8302
gen 8303
mp 443 7906 8304
intro 8305
* 17 811
+ 8307 5
* 112 8308
s 8309
= 8310 1
* 17 17
* 5 8312
* 1 8313
+ 3465 884
+ 8314 8315
+ 51 8316
s 348
* 8318 811
= 1 8319
= 8319 1
+ 51 884
+ 51 3465
* 8322 8323
+ 51 2528
+ 51 2706
* 8325 8326
= 8327 1
+ 8314 884
+ 8323 8329
* 5 6960
+ 8331 2528
+ 8326 8332
= 8333 1
+ 3465 8329
+ 51 8335
+ 2706 8332
+ 51 8337
= 8338 216
+ 8331 1
+ 2706 8340
+ 2706 1
+ 8331 8342
= 8341 8343
+ 6979 8
+ 6979 1
+ 5 8346
= 8345 8347
all 8348
spec 34 3465 1139
spec 8349 8314 8350
spec 8344 884 8351
refl 8336
law 8353
subst 8339 8335 8316 8352 8354
+ 8326 1
+ 51 8342
= 8356 8357
+ 3456 1
= 8359 7811
all 8360
spec 23 51 1139
spec 8361 3465 8362
spec 8358 8329 8363
subst 8334 8336 8317 8355 8364
* 51 8323
* 884 8323
+ 8366 8367
* 51 8326
* 2528 8326
+ 8369 8370
= 8371 1
+ 8323 8367
+ 8326 8370
= 8374 8356
= 8370 1
+ 884 8314
+ 1 2528
= 3146 8378
spec 15 884 1139
spec 8379 8314 8380
* 884 3465
+ 7273 8382
* 2528 51
* 2528 2706
+ 8384 8385
= 8386 1
+ 884 8382
+ 2528 8385
= 8389 3146
= 8385 1
* 1 8312
* 5 8392
* 5 6959
* 17 8394
= 8395 1
* 64 8312
spec 7282 8312 7283
* 59 8312
* 69 6959
* 1 6959
= 8400 8401
= 70 3465
spec 66 5 1139
spec 8403 1 8404
refl 8399
law 8406
subst 8402 59 64 8405 8407
= 1 8400
* 148 1
* 112 59
= 8410 8411
all 8412
spec 86 5 1139
spec 8413 1 8414
spec 84 8312 8415
subst 8409 8399 8393 8416 8407
subst 8396 8399 8397 8408 8417
subst 8396 8397 8314 8398 8418
* 17 3465
* 5 8420
* 112 2706
* 17 8422
= 8423 70
= 8422 1
* 3465 17
* 2706 1
* 5 238
= 8427 8428
spec 85 17 6826
spec 8429 17 8430
* 70 17
* 148 112
= 8433 7469
= 238 7469
spec 66 17 1139
spec 8435 1 8436
refl 8432
law 8438
subst 8434 70 3465 8437 8439
= 1 8433
spec 7212 1 7213
spec 8412 17 8442
subst 8441 8432 8420 8443 8439
subst 8425 8432 8426 8440 8444
subst 8425 8426 8392 8431 8445
refl 8421
law 8447
subst 8424 8420 8392 8446 8448
* 17 238
= 7300 8450
spec 8413 17 8414
spec 8451 3465 8452
subst 8391 8421 8393 8449 8453
subst 8391 8393 8314 8419 8454
refl 8388
law 8456
subst 8390 8382 8314 8455 8457
+ 1 8385
= 8386 8459
spec 53 884 1139
refl 8383
law 8462
subst 8460 7273 884 8461 8463
subst 8387 8388 8377 8458 8464
* 2528 216
+ 8384 7300
= 8466 8467
* 3121 8
* 3121 5
+ 8470 7206
= 8469 8471
all 8472
spec 74 884 1139
spec 8473 51 8474
spec 8468 3465 8475
subst 8376 8383 8377 8465 8476
subst 8376 8377 8329 8381 8477
refl 8373
law 8479
subst 8375 8367 8329 8478 8480
+ 1 8370
= 8371 8482
= 8369 1
* 51 51
* 51 3465
+ 8485 8486
* 51 2706
+ 8485 8488
= 8489 1
+ 51 8486
+ 51 8488
= 8492 216
spec 56 3465 1139
refl 8491
law 8495
subst 8493 8486 3465 8494 8496
+ 1 8488
= 8489 8498
spec 56 51 1139
refl 8487
law 8501
subst 8499 8485 51 8500 8502
subst 8490 8491 8323 8497 8503
* 51 216
+ 8485 55
= 8505 8506
spec 7780 51 7781
spec 8507 3465 8508
subst 8484 8487 8323 8504 8509
refl 8368
law 8511
subst 8483 8366 8323 8510 8512
subst 8372 8373 8330 8481 8513
* 8325 1
+ 55 7300
= 8515 8516
spec 3460 884 3461
spec 8517 8323 8518
subst 8328 8368 8330 8514 8519
subst 8328 8330 8317 8365 8520
* 8322 402
* 8325 811
= 8523 8515
= 811 1
+ 3465 51
+ 1 2706
= 8342 8527
spec 15 3465 1139
spec 8528 51 8529
s 3465
+ 2706 51
= 1 8532
= 8532 1
+ 3465 0
s 8535
+ 2706 0
s 8537
= 8538 193
add0 3465
law 8540
refl 8536
law 8542
subst 8539 8535 3465 8541 8543
addS 3465 0
law 8545
subst 8534 8536 8531 8544 8546
refl 8526
law 8548
subst 8533 8526 8531 8547 8549
= 811 193
refl 402
law 8552
subst 8551 70 3465 8437 8553
subst 8525 8531 8526 8550 8554
subst 8525 8526 8323 8530 8555
refl 8522
law 8557
subst 8524 402 8323 8556 8558
* 1 811
= 8319 8560
= 8318 1
+ 884 51
spec 8379 51 8380
s 884
+ 2528 51
= 1 8566
= 8566 1
+ 884 0
s 8569
+ 2528 0
s 8571
= 8572 193
add0 884
law 8574
refl 8570
law 8576
subst 8573 8569 884 8575 8577
addS 884 0
law 8579
subst 8568 8570 8565 8578 8580
refl 8563
law 8582
subst 8567 8563 8565 8581 8583
= 8318 193
spec 8435 5 8436
refl 407
law 8587
subst 8585 69 884 8586 8588
subst 8562 8565 8563 8584 8589
subst 8562 8563 8322 8564 8590
refl 408
law 8592
subst 8561 407 8322 8591 8593
subst 8321 8522 8324 8559 8594
subst 8321 8324 8317 8521 8595
subst 8320 408 8317 8596 8593
+ 8316 51
+ 2706 2528
+ 8331 8599
+ 8600 51
= 8601 1
+ 51 8315
+ 8314 8603
+ 8331 216
+ 51 8340
= 8605 8606
* 17 6983
+ 8608 8
+ 8608 1
+ 5 8610
= 8609 8611
all 8612
spec 34 8314 1139
spec 8613 51 8614
spec 8607 8315 8615
+ 8315 51
+ 8314 8617
+ 8599 51
+ 8331 8619
= 8620 8340
= 8619 1
+ 3465 8322
+ 2706 216
= 8624 8357
spec 8349 51 8350
spec 8625 884 8626
+ 3465 8563
+ 2706 8566
= 8629 8342
refl 8628
law 8631
subst 8630 8563 8322 8564 8632
+ 8599 1
+ 2706 3146
= 8634 8635
+ 6979 5
+ 8637 1
= 8638 8345
all 8639
spec 23 3465 1139
spec 8640 884 8641
spec 8636 51 8642
subst 8622 8628 8623 8633 8643
subst 8622 8623 8603 8627 8644
refl 8618
law 8646
subst 8621 8617 8603 8645 8647
+ 8600 1
+ 8331 8634
= 8649 8650
+ 8608 5
+ 8652 1
= 8653 8609
all 8654
spec 23 8314 1139
spec 8655 8315 8656
spec 8651 51 8657
subst 8602 8618 8604 8648 8658
subst 8602 8604 8317 8616 8659
s 8316
= 1 8601
+ 8316 0
s 8663
+ 8600 0
s 8665
= 8666 193
add0 8316
law 8668
refl 8664
law 8670
subst 8667 8663 8316 8669 8671
addS 8316 0
law 8673
subst 8602 8664 8661 8672 8674
refl 8598
law 8676
subst 8662 8598 8661 8675 8677
= 8310 193
= 8309 1
* 1 884
+ 8681 5
+ 1 8682
* 17 8683
* 5 2528
+ 8685 17
+ 5 8686
* 112 8687
= 8688 1
* 17 8682
+ 70 8690
* 112 8686
+ 148 8692
= 8693 1
+ 3465 8690
+ 2706 8692
= 8696 8342
= 8692 1
* 17 8681
+ 8699 69
* 112 8685
+ 8701 348
= 8702 1
+ 8314 69
+ 8331 348
= 8705 8340
refl 8704
law 8707
subst 8706 69 884 8586 8708
+ 1 348
= 8702 8710
= 8701 1
* 17 884
* 1 8713
* 5 7669
= 8715 59
= 7669 1
* 884 17
spec 8451 17 8452
* 69 17
= 7675 7469
refl 8720
law 8722
subst 8721 69 884 8586 8723
= 1 7675
* 348 1
* 112 70
= 8726 8727
spec 7212 5 7213
spec 8728 17 8729
subst 8725 8720 8713 8730 8723
subst 8717 8720 8718 8724 8731
subst 8717 8718 8313 8719 8732
refl 8714
law 8734
subst 8716 8713 8313 8733 8735
* 3465 884
spec 8429 884 8430
* 70 884
* 148 2528
= 8740 6958
refl 8739
law 8742
subst 8741 70 3465 8437 8743
= 1 8740
spec 8412 884 8442
subst 8745 8739 8699 8746 8743
subst 8712 8739 8737 8744 8747
subst 8712 8737 8714 8738 8748
subst 8712 8714 8314 8736 8749
refl 8700
law 8751
subst 8711 8699 8314 8750 8752
subst 8703 8704 8329 8709 8753
+ 8685 1
* 112 8755
+ 8701 238
= 8756 8757
spec 7179 8681 7180
spec 8758 5 8759
subst 8698 8700 8329 8754 8760
refl 8695
law 8762
subst 8697 8690 8329 8761 8763
+ 1 8692
= 8693 8765
refl 8691
law 8767
subst 8766 70 3465 8437 8768
subst 8694 8695 8335 8764 8769
spec 7179 1 7180
spec 6340 8682 8771
subst 8689 8691 8335 8770 8772
subst 8689 8335 8316 8352 8773
= 8309 238
= 8308 1
+ 8682 1
+ 8686 5
= 8778 1
+ 8681 13
+ 8685 8
+ 5 8755
= 8781 8782
* 17 3121
+ 8784 8
+ 8784 1
+ 5 8786
= 8785 8787
all 8788
spec 34 8681 1139
spec 8789 1 8790
spec 8783 5 8791
+ 8681 8
+ 8685 18
= 8794 8755
refl 8793
law 8796
subst 8795 8 13 6534 8797
+ 8686 1
+ 8685 25
= 8799 8800
+ 8784 5
+ 8802 1
= 8803 8785
all 8804
spec 23 8681 1139
spec 8805 5 8806
spec 8801 1 8807
subst 8779 8793 8780 8798 8808
subst 8779 8780 8683 8792 8809
= 8308 13
= 8307 1
* 5 8323
* 17 8326
= 8814 1
+ 5 8681
spec 5641 8681 5642
* 5 3465
+ 6324 8818
* 17 2706
+ 6327 8820
= 8821 1
+ 5 8818
+ 17 8820
= 8824 25
= 8820 1
* 64 17
spec 7282 17 7283
* 59 17
* 69 112
= 8830 7469
refl 8829
law 8832
subst 8831 59 64 8405 8833
= 1 8830
spec 84 17 8415
subst 8835 8829 8818 8836 8833
subst 8826 8829 8827 8834 8837
subst 8826 8827 8681 8828 8838
refl 8823
law 8840
subst 8825 8818 8681 8839 8841
+ 1 8820
= 8821 8843
refl 8819
law 8845
subst 8844 6324 5 6350 8846
subst 8822 8823 8816 8842 8847
spec 6357 3465 6358
subst 8815 8819 8816 8848 8849
subst 8815 8816 8682 8817 8850
= 8307 70
refl 403
law 8853
subst 8852 402 8323 8556 8854
subst 8812 8813 8682 8851 8855
refl 404
law 8857
subst 8811 403 8682 8856 8858
subst 8776 8777 8683 8810 8859
refl 405
law 8861
subst 8775 404 8683 8860 8862
subst 8680 8684 8316 8774 8863
refl 406
law 8865
subst 8679 405 8316 8864 8866
subst 8311 8661 8598 8678 8867
subst 8311 8598 8317 8660 8868
subst 8311 8317 408 8597 8869
gen 8870
gen 8871
gen 8872
mp 412 8306 8873
intro 8874
* 932 5
* 8256 1
s 8877
= 8876 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
= 58 364
imp 8886 89
all 8887
spec 4421 193 1139
spec 220 1 1139
mp 220 8889 8890
= 113 127
imp 8892 89
all 8893
imp 8894 89
imp 635 186
imp 772 8896
spec 7954 17 7955
spec 8897 112 8898
+ 193 5
= 8900 17
spec 421 5 1139
+ 6 17
= 8903 1
+ 51 13
+ 168 5
= 1 8906
= 8906 1
+ 51 17
+ 8909 5
= 8910 1
+ 51 18
= 8912 216
refl 7811
law 8914
subst 8913 8 13 6534 8915
+ 8909 1
+ 51 25
= 8917 8918
spec 8361 5 8362
spec 8919 1 8920
subst 8911 7811 8905 8916 8921
= 8906 13
= 168 1
+ 5 51
spec 5641 51 5642
+ 17 51
= 1 8927
= 8927 1
+ 5 0
s 8930
+ 17 0
s 8932
= 8933 193
add0 5
law 8935
refl 8931
law 8937
subst 8934 8930 5 8936 8938
addS 5 0
law 8940
subst 8929 8931 6 8939 8941
refl 8925
law 8943
subst 8928 8925 6 8942 8944
subst 8924 8925 3456 8926 8945
refl 7
law 8947
subst 8923 6 3456 8946 8948
subst 8908 8359 8905 8922 8949
subst 8907 7 8905 8950 8948
+ 216 5
spec 8361 1 8362
spec 8360 5 8953
= 8903 42
= 6 1
+ 1 51
spec 15 1 1139
spec 14 51 8958
= 1 8925
= 8925 1
+ 1 0
s 8962
= 8931 193
add0 1
law 8965
refl 8963
law 8967
subst 8964 8962 1 8966 8968
addS 1 0
law 8970
subst 8961 8963 193 8969 8971
refl 8957
law 8973
subst 8960 8957 193 8972 8974
subst 8956 8957 216 8959 8975
refl 8900
law 8977
subst 8955 193 216 8976 8978
subst 8904 8952 8905 8954 8979
subst 8904 8905 7 8951 8980
subst 8904 7 17 1139 8981
mp 8901 8902 8982
intro 8983
mp 423 8899 8984
mp 8895 8985 1139
mp 5663 8891 8986
* 853 5
s 8227
= 8988 8989
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
* 932 1
* 931 931
* 931 8998
s 8999
= 8997 9000
imp 9001 89
all 9002
= 216 931
imp 9004 89
all 9005
imp 9006 89
spec 346 380 1139
= 216 568
imp 9009 89
all 9010
imp 9011 89
imp 229 9012
imp 5833 9013
spec 236 168 1139
spec 9014 364 9015
mp 5829 9016 5863
mp 4465 9017 1139
mp 9007 9008 9018
* 1154 5
s 8210
= 9020 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
* 561 17
* 561 852
* 9029 9030
+ 9031 5
* 853 9032
= 9033 8989
imp 9034 89
all 9035
imp 9036 89
* 283 5
* 283 931
* 9038 9039
+ 9040 1
spec 9026 9041 1139
* 932 9041
* 8256 9040
s 9044
= 9043 9045
spec 9035 9040 1139
= 9033 1
* 932 9040
+ 9049 8997
* 853 9031
+ 9051 8988
= 9052 1
+ 9049 9000
* 852 852
* 852 9055
s 9056
+ 9051 9057
= 9058 1
* 513 9040
s 9060
+ 9049 9061
* 4473 9031
s 9063
+ 9051 9064
= 9065 1
+ 932 513
* 9067 9040
s 9068
+ 853 4473
* 9070 9031
s 9071
* 1 9031
s 9073
= 9072 9074
= 1 8226
= 8226 1
+ 283 168
* 9078 512
s 9079
+ 561 283
* 9081 519
s 9082
= 9083 1
+ 931 513
s 9085
= 1 9070
+ 853 1
+ 852 1
s 9089
= 9088 9090
spec 11 931 1139
spec 9091 513 9092
refl 9067
law 9094
subst 9087 9067 9086 9093 9095
= 9083 193
* 9081 1
+ 571 288
= 9098 9099
+ 563 5
* 9101 1
+ 5079 59
= 9102 9103
all 9104
spec 80 283 1139
spec 9105 168 9106
spec 9100 512 9107
refl 9080
law 9109
subst 9097 9079 9085 9108 9110
subst 9084 9086 9067 9096 9111
* 1 519
s 9113
= 8226 9114
+ 283 17
s 9116
= 1 9081
addS 283 17
law 9119
refl 9078
law 9121
subst 9118 9078 9117 9120 9122
= 563 193
+ 561 112
= 1 9125
refl 9116
law 9127
subst 9126 9116 127 1139 9128
refl 561
law 9130
subst 9124 127 9116 9129 9131
subst 6497 9117 9078 9123 9132
refl 8256
law 9134
subst 9115 561 9078 9133 9135
subst 9077 9080 9067 9112 9136
subst 9076 8256 9067 9137 9135
refl 9069
law 9139
subst 9075 9067 8256 9138 9140
+ 9049 9060
s 9142
+ 9051 9063
s 9144
= 9145 193
= 1 9071
* 9070 1
* 853 1
* 4473 1
+ 9149 9150
= 9148 9151
+ 1154 5
* 9153 1
* 1154 1
+ 9155 59
= 9154 9156
all 9157
spec 80 932 1139
spec 9158 513 9159
spec 9152 9040 9160
refl 9068
law 9162
subst 9147 9068 9142 9161 9163
refl 9143
law 9165
subst 9146 9142 9068 9164 9166
addS 9049 9060
law 9168
subst 9066 9143 9069 9167 9169
subst 9066 9069 9045 9141 9170
+ 9051 193
= 9058 9172
= 1 9063
= 9063 1
* 168 9038
* 512 9039
* 9176 9177
* 519 9030
* 1 9179
= 9180 9056
* 283 9029
= 1 9182
= 9182 1
* 168 5
* 283 9185
* 283 17
* 561 9187
= 9188 571
refl 9186
law 9190
subst 9189 9185 512 1139 9191
+ 8685 2706
+ 884 9193
+ 5 9194
= 1 9188
= 9188 1
+ 5 884
* 7120 9198
* 6473 6962
= 9200 1
+ 9198 9193
+ 6962 1
+ 17 3146
= 9203 9204
spec 6230 884 6231
spec 9205 9193 9206
* 51 9198
* 112 9198
+ 9208 9209
* 51 6962
* 127 6962
+ 9211 9212
= 9213 1
+ 9198 9209
+ 6962 9212
= 9216 9203
= 9212 1
+ 2706 8685
+ 1 6979
= 8346 9220
spec 15 2706 1139
spec 9221 8685 9222
* 112 884
+ 148 9224
* 127 2528
+ 146 9226
= 9227 1
+ 2706 9224
+ 6979 9226
= 9230 8346
= 9226 1
* 5 348
* 17 6952
= 9234 70
refl 9233
law 9236
subst 9235 348 2528 7374 9237
* 2706 17
* 6979 1
* 17 6829
= 9240 9241
spec 8413 112 8414
spec 9242 17 9243
* 148 17
* 146 112
= 9246 7469
refl 9245
law 9248
subst 9247 148 2706 7710 9249
= 1 9246
* 146 1
* 127 70
= 9252 9253
spec 7685 5 7686
spec 9254 17 9255
subst 9251 9245 9224 9256 9249
subst 9232 9245 9239 9250 9257
subst 9232 9239 9233 9244 9258
subst 9232 9233 8685 9238 9259
refl 9229
law 9261
subst 9231 9224 8685 9260 9262
+ 1 9226
= 9227 9264
refl 9225
law 9266
subst 9265 148 2706 7710 9267
subst 9228 9229 9219 9263 9268
* 127 25
+ 146 6829
= 9270 9271
* 364 8
+ 1031 6488
= 9273 9274
all 9275
spec 74 112 1139
spec 9276 5 9277
spec 9272 884 9278
subst 9218 9225 9219 9269 9279
subst 9218 9219 9193 9223 9280
refl 9215
law 9282
subst 9217 9209 9193 9281 9283
+ 1 9212
= 9213 9285
= 9211 1
* 51 884
+ 3332 9288
+ 3311 7756
= 9290 1
+ 5 9288
+ 17 7756
= 9293 25
spec 56 884 1139
refl 9292
law 9296
subst 9294 9288 884 9295 9297
+ 1 7756
= 9290 9299
refl 9289
law 9301
subst 9300 3332 5 3382 9302
subst 9291 9292 9198 9298 9303
spec 7776 884 7782
subst 9287 9289 9198 9304 9305
refl 9210
law 9307
subst 9286 9208 9198 9306 9308
subst 9214 9215 9202 9284 9309
spec 7877 9198 7878
subst 9201 9210 9202 9310 9311
subst 9201 9202 9195 9207 9312
* 7120 9185
* 6473 9187
= 9315 7875
= 9187 1
* 8909 5
* 7120 17
= 9319 1
+ 3332 69
+ 3311 348
= 9322 1
+ 5 69
+ 17 348
= 9325 25
refl 9324
law 9327
subst 9326 69 884 8586 9328
= 9322 8710
refl 9321
law 9331
subst 9330 3332 5 3382 9332
subst 9323 9324 9198 9329 9333
= 7856 7859
spec 3460 17 3461
spec 9335 5 9336
subst 9320 9321 9198 9334 9337
= 9187 3465
= 283 1
spec 4083 51 4084
= 1 7328
= 7328 1
= 7333 193
add0 17
law 9345
refl 8933
law 9347
subst 9344 8932 17 9346 9348
addS 17 0
law 9350
subst 9343 8933 168 9349 9351
refl 8927
law 9353
subst 9342 8927 168 9352 9354
subst 9340 8927 8909 9341 9355
refl 9185
law 9357
subst 9339 168 8909 9356 9358
subst 9317 9318 9198 9338 9359
refl 9314
law 9361
subst 9316 9185 9198 9360 9362
* 1 9187
= 9188 9364
subst 9365 283 7120 7346 9191
subst 9197 9314 9199 9363 9366
subst 9197 9199 9195 9313 9367
subst 9196 9186 9195 9368 9191
+ 5 2706
* 8909 9370
+ 17 6979
* 7120 9372
= 9373 1
+ 884 8685
+ 9370 9375
+ 2528 8784
+ 9372 9377
= 9378 1
+ 2706 9375
+ 5 9380
+ 6979 9377
+ 17 9382
= 9383 25
= 9382 1
+ 884 9219
+ 6979 8784
+ 2528 9387
= 9388 3146
refl 9386
law 9390
subst 9389 9219 9193 9223 9391
+ 6979 3146
+ 2528 8346
= 9393 9394
+ 7091 8
+ 7091 1
+ 5 9397
= 9396 9398
all 9399
spec 34 2706 1139
spec 9400 884 9401
spec 9395 8685 9402
subst 9385 9386 9194 9392 9403
refl 9381
law 9405
subst 9384 9380 9194 9404 9406
+ 9372 1
+ 17 8346
= 9408 9409
spec 6230 2706 6231
spec 9410 9375 9411
subst 9379 9381 9195 9407 9412
* 51 9370
* 17 9370
+ 9414 9415
* 51 9372
* 112 9372
+ 9417 9418
= 9419 1
+ 9370 9415
+ 9372 9418
= 9422 9408
= 9418 1
+ 69 8820
* 112 6979
+ 348 9426
= 9427 1
+ 884 8820
+ 2528 9426
= 9430 3146
= 9426 1
* 884 112
spec 8451 112 8452
* 348 127
= 9435 6821
refl 8830
law 9437
subst 9436 69 884 8586 9438
= 1 9435
spec 8728 112 8729
subst 9440 8830 8820 9441 9438
subst 9432 8830 9433 9439 9442
subst 9432 9433 8685 9434 9443
refl 9429
law 9445
subst 9431 8820 8685 9444 9446
+ 1 9426
= 9427 9448
refl 9425
law 9450
subst 9449 69 884 8586 9451
subst 9428 9429 9375 9447 9452
* 112 25
+ 348 238
= 9454 9455
spec 7179 5 7180
spec 9456 2706 9457
subst 9424 9425 9375 9453 9458
refl 9421
law 9460
subst 9423 9415 9375 9459 9461
+ 1 9418
= 9419 9463
= 9417 1
+ 3332 8488
* 51 6979
+ 3311 9467
= 9468 1
+ 5 8488
+ 17 9467
= 9471 25
spec 56 2706 1139
refl 9470
law 9474
subst 9472 8488 2706 9473 9475
+ 1 9467
= 9468 9477
refl 9466
law 9479
subst 9478 3332 5 3382 9480
subst 9469 9470 9370 9476 9481
spec 7776 2706 7782
subst 9465 9466 9370 9482 9483
refl 9416
law 9485
subst 9464 9414 9370 9484 9486
subst 9420 9421 9376 9462 9487
spec 9335 9370 9336
subst 9374 9416 9376 9488 9489
subst 9374 9376 9195 9413 9490
* 8909 9038
* 7120 9029
= 9493 7856
= 9029 1
* 7120 5
* 6473 17
= 9497 1
+ 3332 148
+ 3311 146
= 9500 1
+ 5 148
+ 17 146
= 9503 25
refl 9502
law 9505
subst 9504 148 2706 7710 9506
+ 1 146
= 9500 9508
refl 9499
law 9510
subst 9509 3332 5 3382 9511
subst 9501 9502 9370 9507 9512
spec 7877 5 7878
subst 9498 9499 9370 9513 9514
= 9029 3465
refl 9038
law 9517
subst 9516 283 7120 7346 9518
subst 9495 9496 9370 9515 9519
refl 9492
law 9521
subst 9494 9038 9370 9520 9522
* 1 9029
= 9182 9524
refl 9176
law 9526
subst 9525 168 8909 9356 9527
subst 9184 9492 9371 9523 9528
subst 9184 9371 9195 9491 9529
subst 9184 9195 9186 9369 9530
subst 9184 9186 931 9192 9531
subst 9183 9176 931 9532 9527
* 852 1
= 9534 9056
= 1 9179
= 9179 1
* 512 283
* 9538 931
* 519 561
* 9540 852
* 1 852
= 9541 9542
* 519 1
= 9544 9113
spec 66 512 1139
spec 9545 283 9546
refl 9539
law 9548
subst 9543 9538 931 9547 9549
= 1 9541
* 9540 1
* 519 571
= 9552 9553
* 3051 1
* 690 59
= 9555 9556
all 9557
spec 86 512 1139
spec 9558 283 9559
spec 9554 931 9560
subst 9551 9539 9177 9561 9549
subst 9537 9539 8998 9550 9562
refl 9177
law 9564
subst 9536 9177 8998 9563 9565
refl 8999
law 9567
subst 9535 8998 9177 9566 9568
subst 9181 931 9176 9533 9569
* 9029 1
* 4473 9571
* 9182 9544
= 9572 9573
* 5944 59
* 690 1
* 568 9576
= 9575 9577
all 9578
* 5075 59
* 3760 70
= 9580 9581
all 9582
all 9583
spec 354 168 1139
spec 9584 512 9585
spec 9579 9038 9586
spec 9574 9039 9587
subst 9175 9178 8999 9570 9588
refl 9060
law 9590
subst 9174 9060 8999 9589 9591
refl 9054
law 9593
subst 9173 8999 9060 9592 9594
subst 9059 9062 9045 9171 9595
+ 9051 1
= 9052 9597
refl 9050
law 9599
subst 9598 8997 9000 1139 9600
subst 9053 9054 9045 9596 9601
+ 9031 1
* 853 9603
+ 9051 9149
= 9604 9605
* 1154 8
+ 9020 9155
= 9607 9608
all 9609
spec 74 932 1139
spec 9610 9040 9611
spec 9606 1 9612
subst 9048 9050 9045 9602 9613
mp 9046 9047 9614
intro 9615
mp 9037 9042 9616
intro 9617
mp 9028 1139 9618
intro 9619
gen 9620
mp 9003 9019 9621
intro 9622
dne 9623
mp 8996 1139 9624
intro 9625
gen 9626
mp 8888 8987 9627
intro 9628
dne 9629
mp 8885 1139 9630
intro 9631
gen 9632
mp 378 1139 9633
intro 9634
dne 9635
intro 9636
intro 9637
intro 9638
intro 9639
gen 9640
gen 9641
gen 9642
gen 9643
mp 401 8875 9644
intro 9645
* 6952 69
= 9647 1
* 112 83
* 112 69
* 127 9650
= 9651 1
* 112 7281
* 146 148
= 1 9654
spec 9254 70 9255
refl 350
law 9657
subst 9655 350 9653 9656 9658
= 9651 6829
= 9650 1
* 17 148
= 1 9662
= 9662 1
= 9662 70
refl 7281
law 9666
subst 9665 70 3465 8437 9667
subst 9664 8818 8681 8839 9668
subst 9663 7281 8681 9669 9667
* 17 64
= 9224 1
* 1 69
= 9233 59
refl 9673
law 9675
subst 9674 69 884 8586 9676
* 3465 5
spec 8429 5 8430
* 70 5
= 9245 3465
refl 9680
law 9682
subst 9681 70 3465 8437 9683
= 1 9245
spec 8412 5 8442
subst 9685 9680 9671 9686 9683
subst 9672 9680 9678 9684 9687
subst 9672 9678 9673 9679 9688
subst 9672 9673 8681 9677 9689
= 9650 238
refl 83
law 9692
subst 9691 59 64 8405 9693
subst 9661 9671 8681 9690 9694
subst 9661 8681 7281 9670 9695
refl 9649
law 9697
subst 9660 83 7281 9696 9698
subst 9652 9653 350 9659 9699
spec 7684 59 7687
subst 9648 9649 350 9700 9701
gen 9702
gen 9703
gen 9704
gen 9705
mp 355 9646 9706
intro 9707
spec 337 1 1139
mp 229 9709 1139
* 168 1
* 17 8312
s 9712
= 9711 9713
imp 9714 89
all 9715
imp 9716 89
s 59
* 6 9718
= 9719 341
spec 9715 9718 1139
s 64
* 193 9722
* 1 1
* 1 9724
s 9725
= 9723 9726
subst 2203 5 193 1139 2289
s 6
* 6 5
s 9730
* 9729 9731
= 9732 1
+ 9724 9725
+ 9724 9734
+ 9724 9735
+ 1 9736
+ 1 9737
+ 1 9738
+ 51 9739
+ 51 9740
* 193 193
* 193 9742
s 9743
* 6 6
* 6 9745
s 9746
= 1 9747
= 9747 1
+ 9740 51
+ 339 340
+ 339 9751
+ 339 9752
+ 5 9753
+ 5 9754
+ 5 9755
+ 51 9756
+ 9757 51
= 9758 1
+ 9739 51
+ 51 9760
+ 9756 51
+ 51 9762
= 9763 216
= 9762 1
+ 51 9738
+ 1 9766
spec 7812 9738 7814
+ 9738 51
+ 1 9769
+ 9755 51
+ 5 9771
= 9772 8
= 9771 1
+ 51 9737
+ 1 9775
spec 7812 9737 7814
+ 9737 51
+ 1 9778
+ 9754 51
+ 5 9780
= 9781 8
= 9780 1
+ 51 9736
+ 1 9784
spec 7812 9736 7814
+ 9736 51
+ 1 9787
+ 9753 51
+ 5 9789
= 9790 8
= 9789 1
+ 51 9735
+ 9724 9793
+ 339 216
+ 339 1
+ 51 9796
= 9795 9797
+ 8312 8
+ 8312 1
+ 5 9800
= 9799 9801
all 9802
spec 34 9724 1139
spec 9803 51 9804
spec 9798 9735 9805
+ 9735 51
+ 9724 9807
+ 9752 51
+ 339 9809
= 9810 9796
= 9809 1
+ 51 9734
+ 9724 9813
spec 9798 9734 9805
+ 9734 51
+ 9724 9816
+ 9751 51
+ 339 9818
= 9819 9796
= 9818 1
+ 51 9725
+ 9724 9822
spec 9798 9725 9805
+ 9725 51
+ 9724 9825
+ 340 51
+ 339 9827
= 9828 9796
+ 340 1
+ 1 340
= 9830 9831
spec 15 9725 1139
spec 9832 51 9833
refl 9826
law 9835
subst 9829 9825 9822 9834 9836
+ 9751 1
+ 339 9830
= 9838 9839
+ 8312 5
+ 9841 1
= 9842 9799
all 9843
spec 23 9724 1139
spec 9844 9725 9845
spec 9840 51 9846
subst 9821 9826 9823 9837 9847
subst 9821 9823 9813 9824 9848
refl 9817
law 9850
subst 9820 9816 9813 9849 9851
+ 9752 1
+ 339 9838
= 9853 9854
spec 9844 9734 9845
spec 9855 51 9856
subst 9812 9817 9814 9852 9857
subst 9812 9814 9793 9815 9858
refl 9808
law 9860
subst 9811 9807 9793 9859 9861
+ 9753 1
+ 339 9853
= 9863 9864
spec 9844 9735 9845
spec 9865 51 9866
subst 9792 9808 9794 9862 9867
subst 9792 9794 9784 9806 9868
refl 9788
law 9870
subst 9791 9787 9784 9869 9871
+ 9754 1
+ 5 9863
= 9873 9874
spec 22 9736 6273
spec 9875 51 9876
subst 9783 9788 9785 9872 9877
subst 9783 9785 9775 9786 9878
refl 9779
law 9880
subst 9782 9778 9775 9879 9881
+ 9755 1
+ 5 9873
= 9883 9884
spec 22 9737 6273
spec 9885 51 9886
subst 9774 9779 9776 9882 9887
subst 9774 9776 9766 9777 9888
refl 9770
law 9890
subst 9773 9769 9766 9889 9891
+ 9756 1
+ 5 9883
= 9893 9894
spec 22 9738 6273
spec 9895 51 9896
subst 9765 9770 9767 9892 9897
subst 9765 9767 9740 9768 9898
refl 9761
law 9900
subst 9764 9760 9740 9899 9901
+ 9757 1
+ 51 9893
= 9903 9904
spec 8361 9739 8362
spec 9905 51 9906
subst 9759 9761 9741 9902 9907
s 9740
= 1 9758
+ 9740 0
s 9911
+ 9757 0
s 9913
= 9914 193
add0 9740
law 9916
refl 9912
law 9918
subst 9915 9911 9740 9917 9919
addS 9740 0
law 9921
subst 9759 9912 9909 9920 9922
refl 9750
law 9924
subst 9910 9750 9909 9923 9925
= 9747 193
= 9746 1
+ 1 9724
+ 1 9929
+ 51 9930
* 216 9931
+ 5 339
+ 5 9933
+ 51 9934
* 3456 9935
= 9936 1
+ 1 9735
+ 9931 9938
+ 5 9752
+ 9935 9940
= 9941 1
+ 9930 9938
+ 51 9943
+ 9934 9940
+ 51 9945
= 9946 216
= 9945 1
+ 9929 9938
+ 1 9949
+ 9933 9940
+ 5 9951
= 9952 8
= 9951 1
+ 9724 9938
+ 1 9955
+ 339 9940
+ 5 9957
= 9958 8
+ 339 8
+ 5 9796
= 9960 9961
spec 9803 1 9804
spec 9962 9735 9963
refl 9956
law 9965
subst 9959 9955 9737 9964 9966
+ 9933 1
= 9968 9961
spec 22 9724 6273
spec 9969 9938 9970
subst 9954 9956 9738 9967 9971
refl 9950
law 9973
subst 9953 9949 9738 9972 9974
+ 9934 1
+ 5 9968
= 9976 9977
spec 22 9929 6273
spec 9978 9938 9979
subst 9948 9950 9739 9975 9980
refl 9944
law 9982
subst 9947 9943 9739 9981 9983
+ 9935 1
+ 51 9976
= 9985 9986
spec 8361 9930 8362
spec 9987 9938 9988
subst 9942 9944 9740 9984 9989
* 51 9931
* 1 9931
+ 9991 9992
* 51 9935
* 5 9935
+ 9994 9995
= 9996 1
+ 9931 9992
+ 9935 9995
= 9999 9985
= 9995 1
* 1 9930
+ 52 10002
* 5 9934
+ 6324 10004
= 10005 1
+ 1 10002
+ 5 10004
= 10008 8
= 10004 1
* 1 9929
+ 9724 10011
* 5 9933
+ 339 10013
= 10014 9796
* 5 8
+ 339 59
= 10016 10017
spec 73 1 6378
spec 10018 9724 10019
refl 10012
law 10021
subst 10015 10011 9734 10020 10022
spec 10018 9929 10019
subst 10010 10012 9735 10023 10024
refl 10007
law 10026
subst 10009 10002 9735 10025 10027
+ 1 10004
= 10005 10029
refl 10003
law 10031
subst 10030 52 1 6386 10032
subst 10006 10007 9938 10028 10033
spec 6393 9930 6394
subst 10001 10003 9938 10034 10035
refl 9998
law 10037
subst 10000 9992 9938 10036 10038
+ 1 9995
= 9996 10040
= 9994 1
* 51 9930
+ 8485 10043
* 51 9934
+ 8485 10045
= 10046 1
+ 51 10043
+ 51 10045
= 10049 216
= 10045 1
* 51 9929
+ 55 10052
* 51 9933
+ 3332 10054
= 10055 1
+ 1 10052
+ 5 10054
= 10058 8
= 10054 1
* 51 9724
+ 55 10061
* 51 339
+ 3332 10063
= 10064 1
+ 1 10061
+ 5 10063
= 10067 8
spec 56 9724 1139
refl 10066
law 10070
subst 10068 10061 9724 10069 10071
+ 1 10063
= 10064 10073
refl 10062
law 10075
subst 10074 55 1 6887 10076
subst 10065 10066 9929 10072 10077
spec 7780 1 7781
spec 7779 9724 10079
subst 10060 10062 9929 10078 10080
refl 10057
law 10082
subst 10059 10052 9929 10081 10083
+ 1 10054
= 10055 10085
refl 10053
law 10087
subst 10086 55 1 6887 10088
subst 10056 10057 9930 10084 10089
spec 7779 9929 10079
subst 10051 10053 9930 10090 10091
refl 10048
law 10093
subst 10050 10043 9930 10092 10094
+ 1 10045
= 10046 10096
refl 10044
law 10098
subst 10097 8485 51 8500 10099
subst 10047 10048 9931 10095 10100
spec 8507 9930 8508
subst 10042 10044 9931 10101 10102
refl 9993
law 10104
subst 10041 9991 9931 10103 10105
subst 9997 9998 9939 10039 10106
spec 3460 1 3461
spec 3459 9931 10108
subst 9937 9993 9939 10107 10109
subst 9937 9939 9740 9990 10110
* 216 9742
* 3456 9745
= 10113 3457
= 9745 1
* 216 216
* 3456 3456
= 10117 1
+ 216 9929
spec 8360 9929 8953
* 1 216
+ 8505 10121
* 51 3456
* 5 3456
+ 10123 10124
= 10125 1
+ 216 10121
+ 3456 10124
= 10128 8359
= 10124 1
+ 52 9724
+ 6324 339
+ 1 339
= 10132 10133
refl 10131
law 10135
subst 10134 52 1 6386 10136
spec 6393 1 6394
subst 10130 10131 9929 10137 10138
refl 10127
law 10140
subst 10129 10121 9929 10139 10141
+ 1 10124
= 10125 10143
= 10123 1
+ 8485 3332
= 10146 1
+ 51 55
+ 51 3332
= 10149 216
refl 10148
law 10151
subst 10150 55 1 6887 10152
+ 1 3332
= 10146 10154
refl 8506
law 10156
subst 10155 8485 51 8500 10157
subst 10147 10148 216 10153 10158
spec 8507 1 8508
subst 10145 8506 216 10159 10160
refl 10122
law 10162
subst 10144 8505 216 10161 10163
subst 10126 10127 10119 10142 10164
spec 3459 216 10108
subst 10118 10122 10119 10165 10166
subst 10118 10119 9931 10120 10167
* 216 193
* 3456 6
= 10170 3457
refl 10169
law 10172
subst 10171 193 216 8976 10173
* 1 6
= 9745 10175
refl 9742
law 10177
subst 10176 193 216 8976 10178
subst 10115 10169 10116 10174 10179
subst 10115 10116 9931 10168 10180
refl 10112
law 10182
subst 10114 9742 9931 10181 10183
* 1 9745
= 9746 10185
refl 9743
law 10187
subst 10186 193 216 8976 10188
subst 9928 10112 9932 10184 10189
subst 9928 9932 9740 10111 10190
refl 9744
law 10192
subst 9927 9743 9740 10191 10193
subst 9749 9909 9750 9926 10194
subst 9749 9750 9741 9908 10195
subst 9748 9744 9741 10196 10193
+ 51 216
+ 51 9929
* 10198 10199
+ 51 3456
+ 51 9933
* 10201 10202
= 10203 1
+ 1 9938
+ 51 10205
+ 10199 10206
+ 5 9940
+ 51 10208
+ 10202 10209
= 10210 1
+ 9929 10206
+ 51 10212
+ 9933 10209
+ 51 10214
= 10215 216
= 10214 1
+ 9724 10206
+ 1 10218
+ 339 10209
+ 5 10220
= 10221 8
= 10220 1
+ 9724 10205
+ 51 10224
+ 339 10208
+ 51 10226
= 10227 216
= 10226 1
spec 9962 9938 9963
subst 10229 9956 9738 9967 10230
refl 10225
law 10232
subst 10228 10224 9738 10231 10233
spec 9798 10205 9805
subst 10223 10225 9766 10234 10235
refl 10219
law 10237
subst 10222 10218 9766 10236 10238
spec 9969 10206 9970
subst 10217 10219 9767 10239 10240
subst 10217 9767 9740 9768 10241
refl 10213
law 10243
subst 10216 10212 9740 10242 10244
+ 10202 1
+ 51 9968
= 10246 10247
spec 8361 9929 8362
spec 10248 10206 10249
subst 10211 10213 9741 10245 10250
* 51 10199
* 216 10199
+ 10252 10253
* 51 10202
* 3456 10202
+ 10255 10256
= 10257 1
+ 10199 10253
+ 10202 10256
= 10260 10246
= 10256 1
+ 1 9734
+ 10199 10263
+ 5 9751
+ 10202 10265
= 10266 1
+ 9929 10263
+ 51 10268
+ 9933 10265
+ 51 10270
= 10271 216
= 10270 1
+ 9724 10263
+ 1 10274
+ 339 10265
+ 5 10276
= 10277 8
spec 9962 9734 9963
refl 10275
law 10280
subst 10278 10274 9938 10279 10281
spec 9969 10263 9970
subst 10273 10275 10205 10282 10283
refl 10269
law 10285
subst 10272 10268 10205 10284 10286
spec 10248 10263 10249
subst 10267 10269 10206 10287 10288
* 1 10199
+ 10252 10290
* 5 10202
+ 10255 10292
= 10293 1
+ 10199 10290
+ 10202 10292
= 10296 10246
= 10292 1
+ 52 10011
+ 6324 10013
= 10300 1
+ 1 10011
+ 5 10013
= 10303 8
refl 10302
law 10305
subst 10304 10011 9734 10020 10306
+ 1 10013
= 10300 10308
refl 10299
law 10310
subst 10309 52 1 6386 10311
subst 10301 10302 10263 10307 10312
spec 6393 9929 6394
subst 10298 10299 10263 10313 10314
refl 10295
law 10316
subst 10297 10290 10263 10315 10317
+ 1 10292
= 10293 10319
= 10255 1
+ 8485 10052
+ 8485 10054
= 10323 1
+ 51 10052
+ 51 10054
= 10326 216
refl 10325
law 10328
subst 10327 10052 9929 10081 10329
= 10323 10085
refl 10322
law 10332
subst 10331 8485 51 8500 10333
subst 10324 10325 10199 10330 10334
spec 8507 9929 8508
subst 10321 10322 10199 10335 10336
refl 10291
law 10338
subst 10320 10252 10199 10337 10339
subst 10294 10295 10264 10318 10340
spec 3459 10199 10108
subst 10262 10291 10264 10341 10342
subst 10262 10264 10206 10289 10343
refl 10259
law 10345
subst 10261 10253 10206 10344 10346
+ 1 10256
= 10257 10348
refl 10254
law 10350
subst 10349 10252 10199 10337 10351
subst 10258 10259 10207 10347 10352
* 10201 1
+ 55 3457
= 10354 10355
spec 3460 216 3461
spec 10356 10199 10357
subst 10204 10254 10207 10353 10358
subst 10204 10207 9741 10251 10359
* 193 1
s 10361
* 10198 10362
* 10201 9731
= 10364 10354
= 9731 1
+ 9929 51
+ 9933 51
= 10368 1
+ 51 9724
+ 1 10370
spec 7812 9724 7814
+ 9724 51
+ 1 10373
+ 339 51
+ 5 10375
= 10376 8
= 9796 10133
spec 15 9724 1139
spec 10378 51 10379
refl 10374
law 10381
subst 10377 10373 10370 10380 10382
spec 9969 51 9970
subst 10369 10374 10371 10383 10384
subst 10369 10371 10199 10372 10385
s 9929
= 1 10368
+ 9929 0
s 10389
+ 9933 0
s 10391
= 10392 193
add0 9929
law 10394
refl 10390
law 10396
subst 10393 10389 9929 10395 10397
addS 9929 0
law 10399
subst 10369 10390 10387 10398 10400
refl 10367
law 10402
subst 10388 10367 10387 10401 10403
= 9731 193
= 9730 1
* 216 1
* 3456 5
= 10408 1
+ 55 9724
+ 3332 339
= 10411 10133
refl 10410
law 10413
subst 10412 55 1 6887 10414
spec 3459 1 10108
subst 10409 10410 9929 10415 10416
= 9730 64
refl 10361
law 10419
subst 10418 193 216 8976 10420
subst 10406 10407 9929 10417 10421
refl 10362
law 10423
subst 10405 10361 9929 10422 10424
subst 10366 10387 10367 10404 10425
subst 10366 10367 10199 10386 10426
refl 10363
law 10428
subst 10365 10362 10199 10427 10429
* 1 9731
= 9732 10431
s 193
= 9729 1
+ 216 51
+ 3456 51
= 10436 1
+ 51 8957
+ 51 8925
= 10439 216
refl 10438
law 10441
subst 10440 8957 216 8959 10442
spec 8360 51 8953
subst 10437 10438 10198 10443 10444
s 216
= 1 10436
+ 216 0
s 10448
+ 3456 0
s 10450
= 10451 193
add0 216
law 10453
refl 10449
law 10455
subst 10452 10448 216 10454 10456
addS 216 0
law 10458
subst 10437 10449 10446 10457 10459
refl 10435
law 10461
subst 10447 10435 10446 10460 10462
= 9729 193
refl 10433
law 10465
subst 10464 193 216 8976 10466
subst 10434 10446 10435 10463 10467
subst 10434 10435 10198 10445 10468
* 10433 10362
refl 10470
law 10471
subst 10432 10433 10198 10469 10472
subst 9733 10363 10200 10430 10473
subst 9733 10200 9741 10360 10474
subst 9733 9741 9744 10197 10475
subst 9727 193 5 9728 10476
mp 9720 9721 10477
intro 10478
mp 9717 1139 10479
intro 10480
gen 10481
mp 196 9710 10482
intro 10483
dne 10484
intro 10485
gen 10486
mp 347 9708 10487
intro 10488
spec 198 1 1139
= 0 1
imp 10491 89
imp 229 10492
spec 189 0 1139
spec 10493 1 10494
mp 229 10495 1139
subst 2291 1 0 1139 2364
mp 10491 10496 10497
intro 10498
mp 192 10490 10499
intro 10500
gen 10501
mp 338 10489 10502
intro 10503
imp 316 89
all 10505
= 4884 17
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 616 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
* 193 5
spec 300 10517 1139
spec 10516 17 10518
imp 624 89
all 10520
imp 10521 89
spec 10520 1 1139
imp 4891 624
* 381 1
+ 10525 5
= 10526 512
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
imp 801 10531
imp 10532 89
imp 10533 810
all 10534
= 309 519
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 307 10540
imp 10541 89
= 519 318
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 307 10547
imp 10548 89
imp 10542 10549
all 10550
all 10551
spec 329 112 1139
spec 10552 17 10553
spec 10535 5 10554
spec 10524 1 10555
mp 316 10556 1139
mp 325 10523 10557
intro 10558
mp 10522 1139 10559
intro 10560
gen 10561
mp 10506 10519 10562
intro 10563
dne 10564
gen 10565
gen 10566
gen 10567
mp 336 10504 10568
intro 10569
mp 315 1139 5014
intro 10571
dne 10572
mp 307 1139 10573
mp 313 1139 1139
intro 10575
intro 10576
mp 315 1139 10577
intro 10578
dne 10579
spec 464 1 1139
= 364 1
= 1 5027
subst 10583 309 127 1139 5038
subst 10582 309 318 5039 10584
mp 319 10581 10585
intro 10586
mp 466 1139 10587
intro 10588
gen 10589
mp 312 10580 10590
intro 10591
dne 10592
mp 322 10574 10593
intro 10594
intro 10595
gen 10596
gen 10597
gen 10598
gen 10599
mp 330 10570 10600
intro 10601
= 289 168
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 287 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 299 10612
all 10613
= 7 168
imp 10615 89
all 10616
imp 10617 89
+ 9711 5
= 10619 0
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10618 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
ind 299
+ 58 0
= 10631 0
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 220 10636
imp 10637 89
spec 10627 0 1139
mp 220 1139 8890
* 193 0
+ 10641 0
= 10642 0
spec 10633 0 1139
* 6 0
+ 10645 0
= 10646 1
mul0 193
law 10648
add0 10641
law 10650
subst 10647 10641 0 10649 10651
mp 10643 10644 10652
intro 10653
mp 10635 10640 10654
intro 10655
mp 10638 10639 10656
intro 10657
mp 10629 10630 10658
+ 571 5
= 10660 283
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 7977 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
mp 293 1139 1139
intro 10671
intro 10672
mp 295 1139 10673
intro 10674
dne 10675
+ 5079 5
= 10677 561
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 8072 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
= 6 283
imp 10688 89
+ 813 1
= 10690 561
imp 10691 89
all 10692
imp 10693 89
+ 571 168
= 10695 283
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10694 10700
imp 10701 89
spec 10685 6 1139
imp 8924 89
+ 2131 1
= 10705 5
imp 10706 89
all 10707
imp 10708 89
imp 10704 10709
imp 1186 10710
spec 210 6 1139
spec 10711 283 10712
mp 4276 10713 1139
mp 10689 10714 1139
mp 10694 1139 10715
+ 288 6
= 10717 168
spec 10697 1 1139
+ 568 168
= 10720 1
s 289
s 5061
= 10723 193
refl 10722
law 10725
subst 10724 289 17 1139 10726
addS 288 5
law 10728
subst 10721 10722 168 10727 10729
mp 10718 10719 10730
intro 10731
mp 10699 10716 10732
intro 10733
mp 10702 10703 10734
intro 10735
mp 10687 1139 10736
intro 10737
+ 571 0
= 10739 283
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 5833 10744
imp 10745 89
spec 10685 0 1139
spec 220 112 1139
mp 5833 1139 10748
* 283 193
+ 10750 0
= 10751 168
spec 10741 193 1139
+ 5509 0
= 10754 1
+ 288 283
= 5349 1
+ 64 1
+ 64 168
= 10758 10759
= 1 561
= 1 168
refl 6
law 10763
subst 10762 6 283 1139 10764
refl 283
law 10766
subst 10761 283 6 10765 10767
+ 58 6
refl 10769
law 10770
subst 10760 6 283 10768 10771
subst 10757 10717 168 10730 10772
mulS 283 1
law 10774
add0 10750
law 10776
subst 10755 10750 10756 10775 10777
subst 10755 10756 168 10773 10778
mp 10752 10753 10779
intro 10780
mp 10743 10749 10781
intro 10782
mp 10746 10747 10783
intro 10784
mp 10687 1139 10785
intro 10786
mp 10689 10738 10787
intro 10788
dne 10789
mp 10687 1139 10790
intro 10791
gen 10792
mp 292 10676 10793
intro 10794
dne 10795
intro 10796
mp 295 1139 5238
intro 10798
dne 10799
mp 287 10797 10800
mp 10670 1139 10801
intro 10802
gen 10803
mp 298 1139 10804
intro 10805
dne 10806
intro 10807
gen 10808
mp 10614 10659 10809
gen 10810
mp 301 10602 10811
intro 10812
= 8 283
imp 10814 89
all 10815
imp 10816 89
imp 10817 268
imp 229 10818
all 10819
imp 10820 272
imp 10821 89
imp 10822 89
imp 229 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 280 10828
all 10829
= 8 0
imp 10831 89
all 10832
imp 10833 89
imp 10834 268
imp 229 10835
all 10836
imp 10837 200
imp 10838 89
imp 10839 89
imp 229 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
ind 280
= 59 168
imp 10847 89
all 10848
imp 10849 89
imp 10834 10850
imp 229 10851
all 10852
imp 102 89
imp 10853 10854
imp 10855 89
imp 10856 89
imp 220 10857
imp 10858 89
spec 10843 193 1139
= 216 0
imp 10861 89
all 10862
imp 10863 89
spec 181 0 1139
imp 108 229
imp 225 10866
all 10867
spec 125 51 1139
spec 10868 1 10869
spec 10867 0 10870
mp 229 10871 1139
mp 10834 10872 1139
mp 10864 10865 10873
intro 10874
dne 10875
intro 10876
intro 10877
gen 10878
mp 10853 1139 10879
mp 102 10880 4866
intro 10881
mp 10856 10640 10882
intro 10883
mp 10859 10860 10884
intro 10885
mp 10845 10846 10886
= 8 561
imp 10888 89
all 10889
imp 10890 89
imp 10891 268
imp 229 10892
all 10893
imp 635 89
imp 10894 10895
imp 10896 89
imp 10897 89
imp 229 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
* 5 168
= 216 10904
imp 10905 89
all 10906
imp 10907 89
* 17 283
= 59 10909
imp 10910 89
all 10911
imp 10912 89
imp 10817 10913
imp 229 10914
all 10915
= 113 10904
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10916 10921
imp 10922 89
imp 10923 89
imp 10908 10924
imp 10925 89
spec 10901 10175 1139
= 216 168
imp 10928 89
all 10929
imp 10930 89
spec 236 1 1139
spec 235 6 10932
mp 229 10933 1139
spec 220 5 1139
mp 10931 10934 10935
mp 10908 1139 10936
imp 10762 89
= 70 112
imp 10939 89
all 10940
imp 10941 89
= 70 148
imp 10943 89
all 10944
imp 10945 89
imp 10942 10946
spec 249 1 1139
spec 248 5 10948
spec 10947 168 10949
imp 363 416
imp 229 10951
spec 10952 1 1139
mp 229 10953 1139
spec 251 17 8191
spec 209 168 5615
mp 10817 10956 1139
mp 10938 10957 1139
mp 287 10955 10958
mp 264 10954 10959
mp 268 10950 10960
mp 10913 1139 10961
intro 10962
= 64 10904
spec 10911 5 1139
= 3465 10909
subst 2291 1 168 1139 2364
* 1 283
= 288 10968
spec 66 168 1139
spec 10969 5 10970
subst 10966 168 1 10967 10971
mp 10964 10965 10972
intro 10973
mp 10913 1139 10974
intro 10975
mp 10938 10963 10976
intro 10977
dne 10978
intro 10979
intro 10980
gen 10981
mp 10916 1139 10982
= 8 10904
imp 10984 89
all 10985
imp 10986 89
spec 4075 1 4076
spec 5778 10175 10988
mp 121 10989 1139
spec 259 1 1139
spec 258 6 10991
mp 10931 10992 10935
mp 10987 10990 10993
mp 10920 10983 10994
intro 10995
mp 10923 10937 10996
intro 10997
mp 10926 10927 10998
intro 10999
intro 11000
mp 121 1139 1139
intro 11002
intro 11003
mp 273 1139 11004
intro 11005
dne 11006
mp 121 11001 11007
intro 11008
mp 271 1139 1139
intro 11010
intro 11011
mp 273 1139 11012
intro 11013
dne 11014
mp 271 11009 11015
intro 11016
mp 274 1139 1139
intro 11018
intro 11019
mp 276 1139 11020
intro 11021
dne 11022
mp 274 11017 11023
intro 11024
mp 276 1139 4242
intro 11026
dne 11027
mp 229 11025 11028
intro 11029
mp 277 11030 1139
mp 10903 1139 11031
intro 11032
gen 11033
mp 279 1139 11034
intro 11035
dne 11036
intro 11037
gen 11038
mp 10830 10887 11039
gen 11040
mp 282 10813 11041
intro 11042
+ 6327 1
= 11044 69
imp 11045 89
all 11046
imp 11047 89
= 25 6327
imp 11049 89
all 11050
imp 11051 89
= 113 7165
imp 11053 89
all 11054
imp 11055 89
+ 7165 1
= 11057 5
imp 11058 89
all 11059
imp 11060 89
imp 11061 121
imp 11056 11062
spec 5779 6324 5780
spec 11063 59 11064
= 5 6324
spec 5622 6324 5623
= 1 6327
refl 6324
law 11069
subst 11068 6324 5 6350 11070
mp 11066 11067 11071
mp 11052 11065 11072
= 11057 148
imp 11074 89
all 11075
imp 11076 89
imp 229 11077
imp 8003 11078
= 147 7176
imp 11080 89
all 11081
imp 11082 89
imp 108 11083
imp 1147 11084
all 11085
= 1148 112
imp 11087 89
all 11088
imp 11089 89
* 364 17
+ 11091 1
= 11092 148
imp 11093 89
all 11094
imp 11095 89
imp 108 11096
imp 11090 11097
all 11098
all 11099
spec 157 5 1139
spec 11100 5 11101
spec 11086 51 11102
spec 11079 1 11103
mp 3338 11104 3374
mp 229 11105 1139
mp 11048 11073 11106
intro 11107
gen 11108
gen 11109
mp 260 11043 11110
intro 11111
+ 8927 1
= 11113 8925
imp 11114 89
all 11115
imp 11116 89
= 7043 18
imp 11118 89
all 11119
imp 11120 89
imp 11121 5776
all 11122
spec 166 5 1139
spec 11123 1 11124
spec 164 51 11125
= 169 8925
imp 11127 89
all 11128
imp 11129 89
= 11113 168
imp 11131 89
all 11132
imp 11133 89
+ 7328 1
= 11135 283
imp 11136 89
all 11137
imp 11138 89
= 11135 5
imp 11140 89
all 11141
imp 11142 89
imp 1186 11143
imp 11139 11144
+ 6498 1
= 11146 17
imp 11147 89
all 11148
imp 11149 89
= 11146 5
imp 11151 89
all 11152
imp 11153 89
imp 108 11154
imp 11150 11155
all 11156
spec 125 8925 1139
spec 11157 6 11158
spec 11145 8957 11159
= 8925 6
imp 8929 11143
spec 110 8925 1139
spec 11162 6 11163
subst 10762 6 3456 8946 10764
subst 8929 3456 6 11165 8926
mp 11161 11164 11166
mp 11134 11160 11167
= 7 8925
imp 11169 89
all 11170
imp 11171 89
= 665 168
imp 11173 89
all 11174
imp 11175 89
imp 186 1186
imp 11176 11177
spec 4331 193 4332
spec 11178 8957 11179
mp 173 11180 1139
= 193 8957
imp 8956 186
spec 110 193 1139
spec 11183 8957 11184
subst 8960 8957 216 8959 8974
subst 8956 216 8957 11186 8976
mp 11182 11185 11187
mp 11172 11181 11188
mp 11130 11168 11189
mp 11117 11126 11190
intro 11191
gen 11192
gen 11193
mp 253 11112 11194
intro 11195
= 6829 348
imp 11197 89
all 11198
imp 11199 89
* 112 64
= 11201 69
spec 11198 64 1139
* 127 884
= 11204 1
* 238 5
* 7176 17
= 11207 3465
refl 11206
law 11209
subst 11208 238 17 1139 11210
= 1 11207
spec 7685 1 7686
spec 7211 5 11213
subst 11212 11206 11201 11214 11210
subst 11205 11206 69 11211 11215
mp 11202 11203 11216
intro 11217
mp 11200 1139 11218
intro 11219
gen 11220
mp 241 1139 11221
intro 11222
dne 11223
intro 11224
gen 11225
gen 11226
gen 11227
mp 250 11196 11228
intro 11229
+ 8485 1
= 11231 69
imp 11232 89
all 11233
imp 11234 89
= 216 8485
imp 11236 89
all 11237
imp 11238 89
= 11231 5
imp 11240 89
all 11241
imp 11242 89
imp 11243 229
imp 11239 11244
spec 10868 8485 10869
spec 11245 59 11246
= 51 8485
= 51 1
imp 11249 229
spec 110 51 1139
spec 11250 8485 11251
= 1 8485
refl 8485
law 11254
subst 11253 8485 51 8500 11255
mp 11248 11252 11256
mp 11239 11247 11257
= 11231 148
imp 11259 89
all 11260
imp 11261 89
imp 229 11262
imp 493 11263
= 3312 7176
imp 11265 89
all 11266
imp 11267 89
imp 108 11268
imp 359 11269
all 11270
spec 5858 5 5859
spec 11271 51 11272
spec 11264 1 11273
mp 225 11274 1139
mp 229 11275 1139
mp 11235 11258 11276
intro 11277
intro 11278
gen 11279
gen 11280
mp 237 11230 11281
intro 11282
imp 97 220
spec 175 0 1139
spec 11284 1 11285
mp 97 11286 7959
gen 11287
mp 221 11283 11288
intro 11289
spec 4331 1 4332
spec 7953 5 11291
spec 4692 1 4693
mp 108 11293 1139
mp 187 11294 1139
mp 186 11292 11295
mp 204 11296 1139
mp 4317 4318 11297
intro 11298
dne 11299
intro 11300
intro 11301
gen 11302
gen 11303
mp 215 11290 11304
intro 11305
mp 192 10490 1139
spec 718 1 1139
+ 561 5
= 11309 1
= 1 133
refl 135
law 11312
subst 11311 135 17 1139 11313
subst 6141 17 135 11314 6148
= 11309 128
+ 51 4082
+ 112 193
+ 127 6
= 1 11319
= 11319 1
+ 112 216
+ 127 3456
= 11323 1
+ 51 113
+ 51 3160
= 11326 216
spec 6723 1 6724
refl 11325
law 11329
subst 11327 113 4082 11328 11330
+ 127 216
+ 51 128
= 11332 11333
spec 6735 51 6736
spec 11334 1 11335
subst 11324 11325 11317 11331 11336
= 11319 128
refl 11318
law 11339
subst 11338 193 216 8976 11340
subst 11321 11322 11317 11337 11341
subst 11320 11318 11317 11342 11340
+ 7120 1
+ 6473 5
= 11345 1
+ 6473 1
= 11347 11333
spec 8361 112 8362
spec 11348 1 11349
subst 11346 11325 11317 11331 11350
= 11309 13
refl 665
law 11353
subst 11352 283 7120 7346 11354
subst 11310 11344 11317 11351 11355
subst 11310 11317 11318 11343 11356
subst 11316 193 5 9728 11357
subst 11310 135 17 11315 11358
mp 2421 11308 11359
intro 11360
mp 720 1139 11361
intro 11362
gen 11363
mp 196 11307 11364
intro 11365
dne 11366
mp 2424 1139 11367
intro 11368
= 112 1
= 112 113
= 1 7332
refl 8932
law 11373
subst 11372 8932 17 9346 11374
subst 11371 0 1 10497 11375
subst 11370 25 5 1139 11376
mp 37 1139 11377
intro 11378
dne 11379
mp 2424 1139 11380
intro 11381
mp 192 11369 11382
intro 11383
dne 11384
mp 2424 1139 11385
intro 11386
gen 11387
mp 107 1139 11388
intro 11389
dne 11390
intro 11391
intro 11392
gen 11393
gen 11394
mp 211 11306 11395
intro 11396
imp 186 89
= 8 168
imp 11399 89
all 11400
imp 11401 89
imp 11398 11402
all 11403
imp 206 11404
all 11405
imp 97 89
imp 11407 10834
all 11408
ind 206
mp 97 1139 7959
intro 11411
dne 11412
intro 11413
gen 11414
mp 11409 11410 11415
= 25 283
imp 11417 89
all 11418
imp 11419 89
spec 175 1 1139
spec 174 17 11421
imp 10895 363
spec 11423 1 1139
= 562 6
imp 11425 89
all 11426
imp 11427 89
imp 635 11428
spec 175 17 1139
spec 11429 1 11430
mp 121 11431 1139
subst 3199 193 5 9728 11432
mp 2424 1139 11433
intro 11434
mp 272 11424 11435
mp 264 11422 11436
subst 10891 193 5 9728 11437
mp 11420 1139 11438
intro 11439
gen 11440
mp 196 11307 11441
intro 11442
dne 11443
mp 11402 1139 11444
intro 11445
spec 97 6 1139
subst 10817 0 1 10497 11447
mp 11402 1139 11448
intro 11449
mp 192 11446 11450
intro 11451
dne 11452
intro 11453
gen 11454
intro 11455
gen 11456
mp 11406 11416 11457
mp 207 11397 11458
intro 11459
= 193 0
imp 11461 89
= 6 193
imp 11463 89
all 11464
imp 11465 89
imp 11462 11466
imp 198 11467
all 11468
= 0 0
imp 11470 89
= 0 193
imp 11472 89
all 11473
imp 11474 89
imp 11471 11475
ind 198
refl 0
law 11478
mp 11470 1139 11479
intro 11480
dne 11481
intro 11482
mp 11476 11477 11483
= 193 193
spec 11464 1 1139
refl 193
law 11487
mp 11485 11486 11488
intro 11489
intro 11490
intro 11491
gen 11492
mp 11469 11484 11493
mp 199 11460 11494
intro 11495
mp 186 11292 1139
spec 110 1 1139
spec 109 5 11498
subst 2203 5 1 1139 2289
mp 2291 11499 11500
mp 204 11497 11501
mp 4317 4318 11502
intro 11503
intro 11504
gen 11505
gen 11506
mp 190 11496 11507
intro 11508
nz 1
law 11510
+ 5 193
= 11512 8930
+ 1 6
= 11514 8962
= 6 0
imp 11515 11516
+ 1 168
= 11518 13
= 168 5
imp 11519 11520
all 11521
spec 46 193 1139
spec 11522 0 11523
spec 11517 5 11524
+ 17 6
= 11526 1
= 1 8932
refl 8930
law 11529
subst 11528 8930 5 8936 11530
subst 8908 5 8930 11531 1139
+ 17 3456
= 11533 1
+ 17 216
= 11535 8918
spec 6576 51 6577
spec 11536 1 11537
subst 11534 7811 8905 8916 11538
= 11526 25
refl 11512
law 11541
subst 11540 193 216 8976 11542
subst 11527 7810 8905 11539 11543
subst 11527 8905 7 8951 11544
subst 11527 7 8930 11532 11545
mp 11513 11525 11546
mp 11461 11511 11547
mp 89 1139 11548
intro 11549
gen 11550
mp 179 1139 11551
intro 11552
dne 11553
intro 11554
gen 11555
mp 182 11509 11556
intro 11557
spec 11174 1 1139
= 3659 193
= 1 135
refl 25
law 11562
subst 11561 25 5 1139 11563
subst 2203 5 25 11564 2289
= 3659 1
+ 51 42
s 25
= 1 3660
= 3660 1
+ 42 51
+ 5 112
+ 11572 51
= 11573 1
+ 1 8909
spec 7812 17 7814
+ 1 8927
+ 5 7328
= 11578 8
refl 11577
law 11580
subst 11579 8927 8909 9341 11581
+ 11572 1
= 11583 6574
spec 22 17 6273
spec 11584 51 11585
subst 11574 11577 11575 11582 11586
subst 11574 11575 11567 11576 11587
s 42
= 1 11573
+ 42 0
s 11591
+ 11572 0
s 11593
= 11594 193
add0 42
law 11596
refl 11592
law 11598
subst 11595 11591 42 11597 11599
addS 42 0
law 11601
subst 11574 11592 11589 11600 11602
refl 11571
law 11604
subst 11590 11571 11589 11603 11605
= 3660 193
spec 4083 1 4084
refl 11568
law 11609
subst 11607 25 42 11608 11610
subst 11570 11589 11571 11606 11611
subst 11570 11571 11567 11588 11612
subst 11569 11568 11567 11613 11610
+ 7120 5
= 11615 1
+ 51 135
= 11617 216
refl 8918
law 11619
subst 11618 25 42 11608 11620
= 11344 11325
spec 8361 17 8362
spec 11622 1 11623
subst 11616 8918 11567 11621 11624
= 3659 13
refl 169
law 11627
subst 11626 168 8909 9356 11628
subst 11566 8917 11567 11625 11629
subst 11566 11567 11568 11614 11630
subst 11560 25 5 11565 11631
mp 170 11559 11632
intro 11633
mp 11176 1139 11634
intro 11635
gen 11636
mp 107 1139 11637
intro 11638
dne 11639
intro 11640
gen 11641
gen 11642
mp 176 11558 11643
intro 11644
spec 130 1 1139
+ 113 5
= 11647 18
= 7043 113
= 3160 112
imp 11649 11650
= 3730 8
= 3157 5
imp 11652 11653
all 11654
spec 40 113 1139
spec 11655 17 11656
spec 11651 5 11657
+ 3160 17
= 11659 1
+ 1 11572
+ 133 5
= 1 11662
= 11662 1
+ 17 127
+ 11665 5
= 11666 1
+ 5 4082
spec 32 112 6592
+ 17 3160
= 11670 25
refl 6574
law 11672
subst 11671 113 4082 11328 11673
+ 11665 1
+ 17 128
= 11675 11676
spec 6230 112 6231
spec 11677 1 11678
subst 11667 6574 11668 11674 11679
subst 11667 11668 11661 11669 11680
= 11662 13
spec 6723 5 6724
refl 159
law 11684
subst 11682 135 11572 11683 11685
subst 11664 11583 11661 11681 11686
subst 11663 159 11661 11687 11685
+ 4082 5
+ 5 127
+ 11690 17
= 11691 1
+ 1 135
+ 5 133
= 11694 8
refl 11693
law 11696
subst 11695 135 11572 11683 11697
+ 11690 1
= 11699 6744
spec 22 112 6273
spec 11700 5 11701
subst 11692 11693 11661 11698 11702
= 11659 42
refl 11647
law 11705
subst 11704 113 4082 11328 11706
subst 11660 11689 11661 11703 11707
subst 11660 11661 159 11688 11708
subst 11660 159 18 1139 11709
mp 11648 11658 11710
mp 114 11646 11711
intro 11712
mp 132 1139 11713
intro 11714
gen 11715
mp 162 1139 11716
intro 11717
dne 11718
intro 11719
gen 11720
gen 11721
gen 11722
mp 167 11645 11723
intro 11724
* 364 112
+ 11726 1
= 11727 146
imp 11728 89
all 11729
imp 11730 89
* 512 127
+ 11732 1
= 11733 11726
imp 11734 89
all 11735
imp 11736 89
+ 2706 6829
+ 11726 11738
= 11739 146
spec 11735 11738 1139
+ 6979 64
+ 11732 11742
= 11743 7469
= 1 3172
refl 475
law 11746
subst 11745 475 127 1139 11747
subst 5029 127 475 11748 5031
* 3172 5
+ 6979 11750
+ 11732 11751
* 3172 1
= 11752 11753
= 1 3160
refl 113
law 11756
subst 11755 113 17 1139 11757
subst 6141 17 113 11758 6148
= 11752 1
+ 2706 7091
+ 6154 11761
+ 64 11762
* 475 113
* 3172 3160
= 1 11765
= 11765 1
+ 5 364
* 11768 4082
+ 17 512
* 11770 11690
= 11771 1
+ 64 2706
+ 6154 7091
+ 11773 11774
+ 884 6979
* 127 512
+ 6173 11777
+ 11776 11778
= 11779 1
+ 2706 11774
+ 64 11781
+ 6979 11778
+ 884 11783
= 11784 3141
+ 6979 6200
+ 6173 8346
= 11786 11787
spec 9400 6154 9401
spec 11788 7091 11789
refl 11782
law 11791
subst 11785 11781 11762 11790 11792
+ 11776 1
+ 884 8346
= 11794 11795
spec 7111 2706 7112
spec 11796 11774 11797
subst 11780 11782 11763 11793 11798
* 5 4082
* 364 4082
+ 11800 11801
* 17 11690
* 512 11690
+ 11803 11804
= 11805 1
+ 11773 11801
+ 11776 11804
= 11808 11794
= 11804 1
+ 6488 11726
+ 2905 11732
= 11812 1
+ 6154 11726
+ 6173 11732
= 11815 6200
spec 6809 112 6810
refl 11814
law 11818
subst 11816 11726 7091 11817 11819
+ 1 11732
= 11812 11821
refl 11811
law 11823
subst 11822 6488 6154 6811 11824
subst 11813 11814 11774 11820 11825
* 512 8
+ 2905 6808
= 11827 11828
* 519 8
* 519 5
+ 11831 9544
= 11830 11832
all 11833
spec 74 364 1139
spec 11834 1 11835
spec 11829 112 11836
subst 11810 11811 11774 11826 11837
refl 11807
law 11839
subst 11809 11801 11774 11838 11840
+ 1 11804
= 11805 11842
= 11803 1
+ 59 2706
+ 69 6979
= 11846 9220
refl 11845
law 11848
subst 11847 59 64 8405 11849
spec 6341 1 6342
spec 72 112 11851
subst 11844 11845 11773 11850 11852
refl 11802
law 11854
subst 11843 11800 11773 11853 11855
subst 11806 11807 11775 11841 11856
* 11770 1
+ 70 6808
= 11858 11859
* 135 1
+ 238 59
= 11861 11862
all 11863
spec 80 5 1139
spec 11864 364 11865
spec 11860 4082 11866
subst 11772 11802 11775 11857 11867
subst 11772 11775 11763 11799 11868
* 11768 113
* 11770 3160
= 11871 11858
refl 11870
law 11873
subst 11872 113 4082 11328 11874
* 1 3160
= 11765 11876
spec 6435 5 6436
refl 11764
law 11879
subst 11877 475 11768 11878 11880
subst 11767 11870 11769 11875 11881
subst 11767 11769 11763 11869 11882
subst 11766 11764 11763 11883 11880
+ 6154 2706
+ 64 11885
+ 7091 11886
+ 6173 6979
+ 884 11888
+ 11777 11889
= 11890 1
+ 7091 11885
+ 64 11892
+ 11777 11888
+ 884 11894
= 11895 3141
= 11894 1
+ 7091 2706
+ 6154 11898
+ 11777 6979
+ 6173 11900
= 11901 6200
+ 11777 1
+ 1 11777
= 11903 11904
spec 15 7091 1139
spec 11905 2706 11906
refl 11899
law 11908
subst 11902 11898 11761 11907 11909
+ 11777 6200
+ 6173 11903
= 11911 11912
* 364 519
+ 11914 8
+ 11914 1
+ 5 11916
= 11915 11917
all 11918
spec 34 7091 1139
spec 11919 6154 11920
spec 11913 2706 11921
subst 11897 11899 11762 11910 11922
refl 11893
law 11924
subst 11896 11892 11762 11923 11925
+ 11777 3141
+ 884 11903
= 11927 11928
spec 11919 64 11920
spec 11929 11885 11930
subst 11891 11893 11763 11926 11931
* 475 1
+ 2706 11933
+ 7091 11934
+ 11777 11751
= 11936 11903
= 11751 1
+ 64 6154
+ 2706 11939
+ 884 6173
+ 6979 11941
= 11942 1
+ 2706 6154
+ 64 11944
+ 6979 6173
+ 884 11946
= 11947 3141
spec 9221 6154 9222
refl 11945
law 11950
subst 11948 11944 11885 11949 11951
+ 6979 3141
= 11953 11795
spec 9400 64 9401
spec 11954 6154 11955
subst 11943 11945 11886 11952 11956
= 11751 8346
= 11750 1
* 11768 1
* 11770 5
= 11961 1
+ 59 6488
+ 69 2905
= 11964 1
+ 64 6488
+ 884 2905
= 11967 3141
refl 11966
law 11969
subst 11968 6488 6154 6811 11970
= 11964 6815
refl 11963
law 11973
subst 11972 59 64 8405 11974
subst 11965 11966 11939 11971 11975
spec 11860 1 11866
subst 11962 11963 11939 11976 11977
= 11750 64
refl 11933
law 11980
subst 11979 475 11768 11878 11981
subst 11959 11960 11939 11978 11982
refl 11934
law 11984
subst 11958 11933 11939 11983 11985
subst 11938 11940 11886 11957 11986
refl 11935
law 11988
subst 11937 11934 11886 11987 11989
+ 1 11751
= 11752 11991
+ 11726 11934
refl 11993
law 11994
subst 11992 11726 7091 11817 11995
subst 11760 11935 11887 11990 11996
subst 11760 11887 11763 11932 11997
subst 11760 11763 11764 11884 11998
subst 11754 113 17 11759 11999
subst 11744 475 127 11749 12000
mp 11740 11741 12001
intro 12002
mp 11737 1139 12003
intro 12004
gen 12005
mp 116 1139 12006
intro 12007
dne 12008
mp 11731 1139 12009
intro 12010
gen 12011
mp 131 1139 12012
intro 12013
dne 12014
intro 12015
intro 12016
gen 12017
gen 12018
gen 12019
gen 12020
mp 158 11725 12021
intro 12022
+ 3626 1
= 12024 133
imp 12025 89
all 12026
imp 12027 89
+ 3645 1
= 12029 3626
imp 12030 89
all 12031
imp 12032 89
+ 3626 8
= 12034 133
spec 12031 8 1139
+ 3645 18
= 12037 4082
+ 3172 1
= 12037 12039
= 12037 1
+ 112 364
+ 5 12042
+ 1 12043
+ 475 113
+ 3172 3160
= 1 12046
= 12046 1
+ 11768 4082
+ 11770 11690
= 12050 1
+ 1 12042
+ 5 12052
spec 32 12042 6592
+ 364 4082
+ 5 12055
+ 512 11690
+ 17 12057
= 12058 25
= 12057 1
+ 1 3626
+ 5 3645
= 12062 8
spec 6435 112 6436
refl 12061
law 12065
subst 12063 3626 12042 12064 12066
+ 512 8
+ 5 1190
= 12068 12069
+ 519 8
+ 5 3191
= 12071 12072
all 12073
spec 34 364 1139
spec 12074 1 12075
spec 12070 112 12076
subst 12060 12061 12052 12067 12077
refl 12056
law 12079
subst 12059 12055 12052 12078 12080
+ 11770 1
+ 17 1190
= 12082 12083
spec 6230 364 6231
spec 12084 4082 12085
subst 12051 12056 12053 12081 12086
subst 12051 12053 12044 12054 12087
+ 11768 113
+ 11770 3160
= 12090 12082
refl 12089
law 12092
subst 12091 113 4082 11328 12093
+ 1 3160
= 12046 12095
refl 12045
law 12097
subst 12096 475 11768 11878 12098
subst 12048 12089 12049 12094 12099
subst 12048 12049 12044 12088 12100
subst 12047 12045 12044 12101 12098
+ 12042 13
+ 127 512
+ 12104 6282
= 12105 1
+ 1 11768
+ 112 12107
+ 5 11770
+ 127 12109
= 12110 1
+ 112 11768
+ 1 12112
+ 127 11770
+ 5 12114
= 12115 8
+ 127 25
= 12117 11676
spec 6735 5 6736
spec 12118 364 12119
refl 12113
law 12121
subst 12116 12112 12043 12120 12122
spec 6745 11768 6746
subst 12111 12113 12044 12123 12124
+ 364 13
+ 112 12126
+ 512 6282
+ 127 12128
= 12129 128
= 12128 1
+ 1 475
+ 5 3172
= 12133 8
refl 12132
law 12135
subst 12134 475 11768 11878 12136
spec 12070 5 12076
subst 12131 12132 12107 12137 12138
refl 12127
law 12140
subst 12130 12126 12107 12139 12141
+ 12104 1
+ 127 1190
= 12143 12144
+ 475 1
= 12146 6732
all 12147
spec 23 112 1139
spec 12148 364 12149
spec 12145 13 12150
subst 12106 12127 12108 12142 12151
subst 12106 12108 12044 12125 12152
+ 12042 8
+ 12104 18
= 12155 12143
refl 12154
law 12157
subst 12156 8 13 6534 12158
+ 1 18
= 12037 12160
refl 12034
law 12162
subst 12161 3626 12042 12064 12163
subst 12041 12154 12103 12159 12164
subst 12041 12103 12044 12153 12165
subst 12041 12044 12045 12102 12166
subst 12040 113 17 11759 12167
subst 12038 475 127 11749 12168
mp 12035 12036 12169
intro 12170
mp 12033 1139 12171
intro 12172
gen 12173
mp 116 1139 12174
intro 12175
dne 12176
mp 12028 1139 12177
intro 12178
gen 12179
mp 131 1139 12180
intro 12181
dne 12182
intro 12183
intro 12184
gen 12185
gen 12186
gen 12187
gen 12188
mp 145 12023 12189
intro 12190
= 6743 17
spec 11088 8 1139
+ 364 18
= 12194 1
= 12194 13
= 1 3157
subst 12197 3160 112 1139 3878
refl 112
law 12199
subst 8150 112 3160 12198 12200
+ 1 11690
+ 3157 5
= 1 12203
= 12203 1
+ 4079 5
= 12206 1
+ 5 5063
spec 32 127 6592
+ 17 475
= 12210 25
spec 6499 1 6500
refl 6744
law 12213
subst 12211 128 5063 12212 12214
+ 4079 1
+ 17 1148
= 12216 12217
spec 6230 127 6231
spec 12218 1 12219
subst 12207 6744 12208 12215 12220
subst 12207 12208 12202 12209 12221
= 12203 13
spec 6499 5 6500
refl 7043
law 12225
subst 12223 3160 11690 12224 12226
subst 12205 11699 12202 12222 12227
subst 12204 7043 12202 12228 12226
+ 127 13
+ 364 6282
= 12231 1
+ 5 3157
= 12233 8
refl 12095
law 12235
subst 12234 3160 11690 12224 12236
all 12070
spec 34 127 1139
spec 12238 1 12239
spec 6734 5 12240
subst 12232 12095 12202 12237 12241
= 12194 1148
refl 6743
law 12244
subst 12243 8 13 6534 12245
subst 12195 12230 12202 12242 12246
subst 12195 12202 7043 12229 12247
subst 12196 3160 112 12201 12248
subst 12195 113 17 11759 12249
mp 12192 12193 12250
intro 12251
mp 11090 1139 12252
intro 12253
gen 12254
mp 116 1139 12255
intro 12256
dne 12257
mp 5776 1139 12258
intro 12259
gen 12260
mp 116 1139 12261
intro 12262
dne 12263
intro 12264
intro 12265
gen 12266
gen 12267
gen 12268
mp 126 12191 12269
intro 12270
= 8930 1
spec 106 0 1139
= 8932 1
subst 12274 5 1 1139 8936
mp 12272 12273 12275
intro 12276
intro 12277
gen 12278
gen 12279
mp 111 12271 12280
intro 12281
= 8957 193
spec 100 51 1139
= 1 6
subst 12285 193 216 8976 11488
subst 8961 216 193 12286 8959
mp 12283 12284 12287
intro 12288
gen 12289
mp 103 12282 12290
intro 12291
spec 95 1 1139
spec 3 1 1139
mp 3 12293 12294
intro 12295
gen 12296
mp 98 12292 12297
intro 12298
= 8962 1
spec 90 0 1139
mp 12300 12301 8966
intro 12302
gen 12303
mp 93 12299 12304
intro 12305
* 69 193
* 5 193
* 17 12308
= 12307 12309
imp 84 12310
all 12311
* 59 0
* 1 0
* 5 12314
= 12313 12315
ind 84
* 69 0
= 12318 1
* 5 0
* 17 0
= 12321 70
= 1 12320
mul0 1
law 12324
refl 12314
law 12326
subst 12323 12314 0 12325 12327
refl 12320
law 12329
subst 12322 0 12314 12328 12330
= 1 12321
mul0 5
law 12333
subst 12332 12320 0 12334 12330
subst 10491 12320 12315 12331 12335
mul0 59
law 12337
subst 12319 0 12315 12336 12338
mp 12316 12317 12339
* 348 6
= 12341 1
+ 82 69
* 348 5
+ 12344 348
= 12345 1
+ 83 69
+ 9650 348
= 12348 1
+ 59 5
* 17 12350
+ 69 17
* 112 12352
= 12353 238
* 17 6
= 1 12355
mulS 5 1
law 12357
refl 12308
law 12359
subst 12356 12308 12350 12358 12360
refl 12351
law 12362
subst 12354 12350 12308 12361 12363
= 1 12353
+ 69 1
* 112 12366
+ 9650 238
= 12367 12368
spec 7179 59 7180
spec 12369 5 12370
subst 12365 12351 12347 12371 12363
subst 12349 12351 12309 12364 12372
= 12345 8710
refl 12343
law 12375
subst 12374 82 83 1139 12376
subst 12346 12347 12309 12373 12377
mulS 69 1
law 12379
subst 12342 12343 12309 12378 12380
intro 12381
gen 12382
mp 12312 12340 12383
gen 12384
gen 12385
mp 87 12306 12386
intro 12387
+ 112 17
* 12389 5
= 12390 1
* 1 18
* 5 12389
= 12393 1
+ 3465 64
+ 2706 884
= 12396 1
+ 70 64
+ 148 884
+ 148 1
= 12399 12400
spec 66 1 1139
spec 65 5 12402
refl 12398
law 12404
subst 12401 64 59 12403 12405
+ 1 884
= 12396 12407
spec 65 17 12402
refl 12395
law 12410
subst 12408 3465 70 12409 12411
subst 12397 12398 77 12406 12412
* 5 113
+ 2706 59
= 12414 12415
spec 73 17 6378
spec 12416 5 12417
subst 12394 12395 77 12413 12418
* 12389 1
* 1 12389
= 12420 12421
spec 66 18 1139
spec 12422 1 12423
subst 12391 12392 77 12419 12424
gen 12425
gen 12426
gen 12427
mp 81 12388 12428
intro 12429
* 17 11512
* 17 193
+ 69 12432
= 12431 12433
imp 72 12434
all 12435
* 5 8962
+ 59 12320
= 12437 12438
ind 72
* 17 8930
= 12441 1
= 69 1
+ 59 0
+ 69 0
= 12445 12366
refl 12444
law 12447
subst 12446 0 12320 12335 12448
= 1 12445
add0 59
law 12451
subst 12450 12444 59 12452 12448
subst 12443 12444 12438 12449 12453
= 12441 70
refl 12437
law 12456
subst 12455 8962 1 8966 12457
subst 12442 59 12438 12454 12458
mp 12439 12440 12459
* 112 11526
= 12461 1
* 17 9
s 18
* 112 12464
= 12465 1
+ 68 17
* 112 18
+ 12468 112
= 12469 1
+ 71 17
+ 348 148
+ 12472 112
= 12473 1
+ 70 17
+ 69 12475
+ 148 112
+ 348 12477
= 12478 3353
* 112 6
= 1 12480
mulS 17 1
law 12482
refl 12432
law 12484
subst 12481 12432 12475 12483 12485
refl 12476
law 12487
subst 12479 12475 12432 12486 12488
+ 12472 1
+ 348 12400
= 12490 12491
+ 6952 5
+ 12493 1
+ 6952 8
= 12494 12495
all 12496
spec 23 69 1139
spec 12497 70 12498
spec 12492 17 12499
subst 12474 12476 12433 12489 12500
= 12469 4082
refl 12467
law 12503
subst 12502 68 71 1139 12504
subst 12470 12471 12433 12501 12505
mulS 17 8
law 12507
subst 12466 12467 12433 12506 12508
= 12461 238
addS 5 1
law 12511
refl 12431
law 12513
subst 12510 11512 9 12512 12514
subst 12462 12463 12433 12509 12515
intro 12516
gen 12517
mp 12436 12460 12518
gen 12519
gen 12520
mp 75 12430 12521
intro 12522
= 12308 10517
imp 65 12524
all 12525
= 12314 48
ind 65
= 12320 1
* 0 5
= 1 12530
spec 49 1 1139
refl 48
law 12533
subst 12531 48 0 12532 12534
subst 12529 0 48 12535 12325
mp 12527 12528 12536
= 12355 1
= 12352 1
+ 64 5
* 6 17
= 1 12541
spec 62 1 1139
spec 61 5 12543
refl 10517
law 12545
subst 12542 10517 12540 12544 12546
= 12352 42
refl 12350
law 12549
subst 12548 59 64 1139 12550
subst 12539 12540 10517 12547 12551
subst 12538 12350 10517 12552 12358
intro 12553
gen 12554
mp 12526 12537 12555
gen 12556
mp 67 12523 12557
intro 12558
* 6 193
+ 12308 193
= 12560 12561
imp 61 12562
all 12563
+ 12314 0
= 10641 12565
ind 61
= 10645 1
+ 12320 0
= 1 12569
add0 12314
law 12571
refl 12565
law 12573
subst 12570 12565 12314 12572 12574
subst 10491 12314 12565 12575 12328
subst 12568 0 12565 12576 10649
mp 12566 12567 12577
* 168 6
= 12579 1
+ 9185 168
= 12581 1
+ 60 6
+ 69 5
+ 12584 168
= 12585 1
+ 60 5
s 12587
+ 12584 17
s 12589
= 12590 1
+ 12350 1
s 12592
+ 12352 5
s 12594
= 12595 1
+ 12350 193
+ 12352 6
= 12598 11514
refl 12597
law 12600
subst 12599 12350 12308 12361 12601
= 1 12598
addS 12350 1
law 12604
subst 12603 12597 12593 12605 12601
subst 12596 12597 12561 12602 12606
= 12590 193
+ 12584 1
+ 12366 5
= 12609 12610
+ 445 1
+ 3353 5
= 12612 12613
all 12614
spec 29 59 1139
spec 12615 1 12616
spec 12611 5 12617
refl 12588
law 12619
subst 12608 12587 12592 12618 12620
subst 12591 12593 12561 12607 12621
addS 60 5
law 12623
subst 12586 12588 12561 12622 12624
= 12581 11518
subst 12626 58 60 1139 10771
subst 12582 12583 12561 12625 12627
mulS 6 1
law 12629
subst 12580 10769 12561 12628 12630
intro 12631
gen 12632
mp 12564 12578 12633
gen 12634
mp 63 12559 12635
intro 12636
* 51 193
= 12638 193
imp 56 12639
all 12640
* 51 0
= 12642 0
ind 56
mul0 51
law 12645
mp 12643 12644 12646
* 51 6
= 12648 1
+ 55 51
+ 3332 51
= 12651 1
+ 55 0
s 12653
+ 3332 0
s 12655
= 12656 1
s 55
s 3332
= 12659 193
refl 12658
law 12661
subst 12660 55 1 1139 12662
= 12656 193
add0 55
law 12665
refl 12654
law 12667
subst 12664 12653 55 12666 12668
subst 12657 12658 193 12663 12669
addS 55 0
law 12671
subst 12652 12654 193 12670 12672
mulS 51 1
law 12674
subst 12649 12650 193 12673 12675
intro 12676
gen 12677
mp 12641 12647 12678
mp 57 12637 12679
intro 12680
= 6324 1
+ 12314 1
+ 12320 5
= 12684 1
= 12684 13
refl 12683
law 12687
subst 12686 12314 0 12325 12688
subst 12685 2 1 12294 12689
mulS 1 0
law 12691
subst 12682 12683 1 12690 12692
gen 12693
mp 54 12681 12694
intro 12695
* 0 193
= 12697 0
imp 49 12698
all 12699
* 0 0
= 12701 0
ind 49
mul0 0
law 12704
mp 12702 12703 12705
* 0 6
= 12707 1
+ 48 0
+ 12530 0
= 12710 1
add0 48
law 12712
subst 12711 48 0 1139 12713
mulS 0 1
law 12715
subst 12708 12709 0 12714 12716
intro 12717
gen 12718
mp 12700 12706 12719
mp 50 12696 12720
intro 12721
= 113 25
imp 12723 5060
= 128 8
= 127 5
imp 12725 12726
all 12727
spec 40 17 1139
spec 12728 5 12729
spec 12724 1 12730
= 135 1
= 11572 1
spec 14 5 8958
subst 12733 13 8 12734 1139
subst 12732 42 8 12735 11608
mp 36 12731 12736
intro 12737
gen 12738
gen 12739
gen 12740
mp 47 12722 12741
intro 12742
+ 17 193
= 12744 11512
imp 12745 37
imp 38 12746
all 12747
= 8930 8962
imp 12749 104
ind 38
subst 12274 8962 1 8966 1139
subst 2228 8930 1 12752 11531
intro 12753
mp 12750 12751 12754
= 11568 9
inj 25 8
law 12757
+ 112 6
= 12759 1
subst 12760 11512 9 12512 1139
= 1 12759
addS 17 1
law 12763
refl 12744
law 12765
subst 12762 12744 11568 12764 12766
subst 11570 12744 9 12761 12767
mp 12756 12758 12768
mp 36 1139 12769
intro 12770
intro 12771
gen 12772
mp 12748 12755 12773
gen 12774
gen 12775
mp 41 12743 12776
intro 12777
+ 112 18
= 12779 1
+ 12389 5
= 12781 1
+ 6282 1
+ 17 112
+ 12784 1
= 12785 7022
spec 6230 17 6231
spec 12786 1 12787
= 12781 13
spec 4083 5 4084
refl 19
law 12791
subst 12789 18 6282 12790 12792
subst 12782 12783 31 12788 12793
= 1 12781
+ 12389 1
= 12796 7021
spec 7045 5 7046
spec 12797 1 12798
subst 12795 19 20 12799 12792
subst 12780 19 31 12794 12800
gen 12801
gen 12802
gen 12803
mp 35 12778 12804
intro 12805
+ 17 13
+ 135 17
= 1 12808
spec 7045 1 7046
spec 6229 5 12810
refl 26
law 12812
subst 12809 26 12807 12811 12813
= 12779 113
refl 20
law 12816
subst 12815 8 13 6534 12817
subst 12780 12807 26 12814 12818
subst 12782 20 26 12819 12799
gen 12820
gen 12821
gen 12822
mp 30 12806 12823
intro 12824
+ 18 193
+ 17 11512
= 12826 12827
imp 21 12828
all 12829
+ 8 0
+ 5 8962
= 12831 12832
ind 21
+ 18 0
= 12835 1
= 18 25
= 1 8930
refl 8962
law 12839
subst 12838 8962 1 8966 12840
refl 8
law 12842
subst 12837 1 8962 12841 12843
add0 8
law 12845
subst 12836 8 12832 12844 12846
mp 12833 12834 12847
+ 12389 6
= 12849 1
s 19
s 12781
= 12852 1
s 20
s 12779
= 12855 1
+ 17 9
+ 112 12464
= 12858 113
= 1 11526
subst 12860 11512 9 12512 11542
refl 12857
law 12862
subst 12859 9 11512 12861 12863
= 1 12858
addS 17 8
law 12866
subst 12865 12857 12854 12867 12863
subst 12856 12857 12827 12864 12868
= 12852 193
refl 12851
law 12871
subst 12870 19 20 1139 12872
subst 12853 12854 12827 12869 12873
addS 18 1
law 12875
subst 12850 12851 12827 12874 12876
intro 12877
gen 12878
mp 12830 12848 12879
gen 12880
gen 12881
mp 24 12825 12882
intro 12883
= 11512 8900
imp 14 12885
all 12886
= 8962 2
ind 14
+ 0 5
= 1 12890
refl 2
law 12892
subst 12891 2 1 12294 12893
subst 12272 1 2 12894 8966
mp 12888 12889 12895
= 12464 1
s 13
= 1 8903
spec 11 1 1139
spec 10 5 12900
subst 12899 8900 12898 12901 8978
= 12464 193
refl 9
law 12904
subst 12903 8 13 1139 12905
subst 12897 12898 8900 12902 12906
subst 11527 9 8900 12907 12512
intro 12908
gen 12909
mp 12887 12896 12910
gen 12911
mp 16 12884 12912
intro 12913
+ 6 193
s 11512
= 12915 12916
imp 10 12917
all 12918
+ 193 0
= 12920 8963
ind 10
+ 6 0
= 12923 1
subst 11463 1 8962 12841 11488
add0 193
law 12926
subst 12924 193 8963 12925 12927
mp 12921 12922 12928
+ 168 6
= 12930 1
s 7
s 8906
= 12933 1
s 9
s 12464
= 12936 193
refl 12935
law 12938
subst 12937 9 11512 12861 12939
= 12933 193
refl 12932
law 12942
subst 12941 7 9 1139 12943
subst 12934 12935 12916 12940 12944
addS 6 1
law 12946
subst 12931 12932 12916 12945 12947
intro 12948
gen 12949
mp 12919 12929 12950
gen 12951
mp 12 12914 12952
intro 12953
+ 0 193
= 12955 193
imp 3 12956
all 12957
+ 0 0
= 12959 0
ind 3
add0 0
law 12962
mp 12960 12961 12963
+ 0 6
= 12965 1
s 2
s 12890
= 12968 193
refl 12967
law 12970
subst 12969 2 1 1139 12971
addS 0 1
law 12973
subst 12966 12967 193 12972 12974
intro 12975
gen 12976
mp 12958 12964 12977
mp 4 12954 12978"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n7) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = (Nat.succ 0)) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n7 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + (n7 * n11))) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n10) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n11 + (n13 * n12))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n11 + (n13 * n12)))) → False)) → False) → False)) → False))))))))) → ((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n9) → False)) → False))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n7)) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n9)))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = (Nat.succ 0))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n7 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + (n7 * n11))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n10) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n11 + (n13 * n12))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n11 + (n13 * n12)))))))))))))) → (∃ n10 : Nat, (((Nat.succ n8) + n10) = n9))))))))))))))))))))) :=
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
