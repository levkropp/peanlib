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
+ 83 2
* 83 4
s 85
= 84 86
imp 87 10
all 88
imp 89 10
v n5
* 2 86
+ 92 82
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
s 83
+ 101 2
* 31 4
s 103
= 102 104
imp 105 10
all 106
imp 107 10
* 2 104
+ 109 83
= 91 110
imp 111 10
all 112
imp 113 10
imp 114 10
imp 108 115
imp 116 10
= 3 4
imp 118 10
all 119
imp 120 10
* 1 33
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
* 1 91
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
+ 14 6
s 152
+ 153 2
s 1
* 155 33
s 156
= 154 157
imp 158 10
all 159
imp 160 10
* 2 157
+ 162 152
= 40 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 161 168
imp 169 10
imp 151 170
imp 136 171
imp 121 172
all 173
all 174
all 175
= 25 0
imp 177 10
all 178
imp 179 10
* 24 4
s 181
= 32 182
imp 183 10
all 184
imp 185 10
* 2 182
+ 187 6
= 91 188
imp 189 10
all 190
imp 191 10
imp 192 10
imp 186 193
imp 194 10
= 84 6
imp 196 10
all 197
imp 198 10
imp 195 199
imp 180 200
all 201
all 202
= 2 83
* 83 14
s 205
= 102 206
imp 207 10
all 208
imp 209 10
* 2 206
+ 211 83
= 0 212
imp 213 10
all 214
imp 215 10
imp 216 10
imp 210 217
imp 218 10
imp 219 10
imp 204 220
imp 221 10
imp 203 222
imp 176 223
imp 117 224
imp 100 225
all 226
all 227
all 228
all 229
all 230
imp 231 10
imp 81 232
imp 233 10"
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
* 51 364
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 512 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
= 7 381
imp 732 89
all 733
imp 734 89
* 1 381
+ 736 5
= 512 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
= 665 364
imp 745 89
all 746
imp 747 89
* 283 690
s 749
= 169 750
imp 751 89
all 752
imp 753 89
v n9
* 1 750
+ 756 17
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
* 283 512
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 519 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
s 18
+ 780 1
s 283
* 782 690
s 783
= 781 784
imp 785 89
all 786
imp 787 89
* 1 784
+ 789 18
= 755 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
imp 779 797
imp 764 798
imp 748 799
all 800
all 801
all 802
= 169 127
imp 804 89
all 805
imp 806 89
imp 744 229
imp 807 808
all 809
all 810
imp 811 108
imp 803 812
imp 744 813
imp 731 814
all 815
all 816
all 817
all 818
all 819
all 820
imp 186 89
imp 822 204
all 823
all 824
* 51 127
s 826
= 216 827
imp 828 89
all 829
imp 830 89
* 1 827
+ 832 0
= 364 833
imp 834 89
all 835
imp 836 89
imp 837 89
imp 831 838
imp 839 89
s 51
+ 841 1
= 842 425
imp 843 89
all 844
imp 845 89
* 1 425
+ 847 51
= 364 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
= 665 127
imp 856 89
all 857
imp 858 89
* 283 519
s 860
= 169 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 17
= 690 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
= 7 384
imp 875 89
all 876
imp 877 89
* 1 384
+ 879 5
= 512 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
* 782 519
s 888
= 781 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 18
= 690 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 887 902
imp 874 903
imp 859 904
all 905
all 906
all 907
= 169 112
imp 909 89
all 910
imp 911 89
= 364 643
imp 913 89
all 914
imp 915 89
imp 916 89
imp 641 917
imp 918 89
imp 919 229
imp 912 920
all 921
all 922
= 1 51
* 51 17
s 925
= 842 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 51
= 112 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
imp 939 89
imp 924 940
imp 941 89
imp 923 942
imp 908 943
imp 855 944
imp 840 945
all 946
all 947
all 948
all 949
all 950
hyp
mp 716 952 952
mp 951 953 952
intro 954
intro 955
= 8 51
imp 957 89
all 958
imp 959 89
spec 214 1 952
spec 213 51 961
* 51 512
s 963
= 216 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 0
= 519 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
* 283 755
s 978
= 169 979
imp 980 89
all 981
imp 982 89
v n10
* 1 979
+ 985 17
= 984 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 983 991
imp 992 89
= 7 861
imp 994 89
all 995
imp 996 89
+ 866 5
= 690 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
* 782 755
s 1006
= 781 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 18
= 984 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
imp 1005 1020
imp 993 1021
imp 748 1022
all 1023
all 1024
all 1025
imp 528 229
imp 807 1027
all 1028
all 1029
imp 1030 108
imp 1026 1031
imp 528 1032
imp 977 1033
all 1034
* 51 519
s 1036
= 216 1037
imp 1038 89
all 1039
imp 1040 89
* 1 1037
+ 1042 0
= 690 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1041 1048
imp 1049 89
* 283 984
s 1051
= 169 1052
imp 1053 89
all 1054
imp 1055 89
v n11
* 1 1052
+ 1058 17
= 1057 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1056 1064
imp 1065 89
= 755 772
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 770 1071
imp 1072 89
* 782 984
s 1074
= 781 1075
imp 1076 89
all 1077
imp 1078 89
* 1 1075
+ 1080 18
= 1057 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1079 1086
imp 1087 89
imp 1073 1088
imp 1066 1089
imp 748 1090
all 1091
all 1092
all 1093
= 690 737
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 735 1099
imp 1100 89
imp 1101 229
imp 807 1102
all 1103
all 1104
imp 1105 108
imp 1094 1106
imp 699 1107
imp 1050 1108
all 1109
all 1110
* 51 690
s 1112
= 216 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 0
= 755 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
* 168 690
s 1127
= 7 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 5
= 755 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
* 283 1057
s 1142
= 169 1143
imp 1144 89
all 1145
imp 1146 89
v n12
* 1 1143
+ 1149 17
= 1148 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1147 1155
imp 1156 89
* 782 1057
s 1158
= 781 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 18
= 1148 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 779 1172
imp 1157 1173
imp 748 1174
all 1175
all 1176
all 1177
imp 1178 812
imp 1141 1179
imp 1126 1180
all 1181
all 1182
all 1183
= 984 724
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 722 1189
imp 1190 89
= 984 737
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 735 1196
imp 1197 89
v n13
= 1199 757
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 754 1204
imp 1205 89
= 1199 790
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 788 1211
imp 1212 89
imp 779 1213
imp 1206 1214
imp 748 1215
all 1216
all 1217
all 1218
imp 1219 812
imp 1198 1220
imp 1191 1221
all 1222
all 1223
all 1224
all 1225
spec 820 127 952
spec 1226 112 1227
spec 1184 17 1228
spec 1111 5 1229
spec 1035 1 1230
spec 815 51 1231
mp 840 1232 952
mp 855 1233 952
mp 908 1234 952
mp 923 1235 952
mp 960 962 1236
= 7 51
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
spec 824 1 952
spec 823 51 1243
= 0 51
= 216 51
imp 1246 89
all 1247
imp 1248 89
= 0 1
imp 1250 89
imp 229 1251
spec 189 0 952
spec 1252 51 1253
spec 220 0 952
mp 1249 1254 1255
= 842 827
imp 1257 89
all 1258
imp 1259 89
+ 832 51
= 364 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
= 842 718
imp 1269 89
all 1270
imp 1271 89
+ 723 51
= 512 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
= 7 718
imp 1281 89
all 1282
imp 1283 89
+ 723 5
= 512 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
= 51 1
imp 1292 1293
imp 1280 1294
= 169 964
imp 1296 89
all 1297
imp 1298 89
+ 969 17
= 519 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
= 7 964
imp 1308 89
all 1309
imp 1310 89
+ 969 5
= 519 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1311 1317
imp 1318 89
imp 1319 104
imp 1307 1320
all 1321
imp 1005 104
imp 874 1323
all 1324
all 1325
= 755 462
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 460 1331
imp 1332 89
= 755 617
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 616 1338
imp 1339 89
imp 1340 104
imp 1333 1341
all 1342
all 1343
all 1344
spec 630 127 952
spec 1345 112 1346
spec 1326 0 1347
spec 1322 51 1348
spec 1295 0 1349
* 6 364
s 1351
= 842 1352
imp 1353 89
all 1354
imp 1355 89
* 1 1352
+ 1357 51
= 512 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1356 1363
imp 1364 89
subst 1365 1 0 952 952
mp 1268 1350 1366
mp 840 1367 952
refl 51
law 1369
subst 924 51 0 1368 1370
mp 1245 1256 1371
intro 1372
= 8 0
imp 1374 89
all 1375
imp 1376 89
spec 213 0 961
spec 252 1 952
spec 251 0 1379
mp 1241 1380 952
mp 1377 1378 1381
spec 97 1 952
mp 97 1382 1383
mp 191 1373 1384
intro 1385
mp 1242 1244 1386
mp 229 1237 1387
mp 924 952 1388
* 51 112
s 1390
= 7 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 5
= 127 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
imp 1404 89
all 1405
imp 919 89
all 1407
imp 1408 89
= 512 318
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 307 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
all 1419
spec 335 17 952
spec 1420 5 1421
spec 1409 0 1422
= 842 1391
imp 1424 89
all 1425
imp 1426 89
+ 1396 51
= 127 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
= 7 827
imp 1436 89
all 1437
imp 1438 89
+ 832 5
= 364 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1439 1445
imp 1446 89
* 841 364
s 1448
= 842 1449
imp 1450 89
all 1451
imp 1452 89
* 1 1449
+ 1454 51
= 512 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1453 1460
imp 1461 89
+ 0 5
s 1463
+ 1464 1
= 1465 1449
imp 1466 89
all 1467
imp 1468 89
+ 1454 1463
= 512 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1469 1475
imp 1476 89
+ 0 17
s 1478
+ 1479 1
* 841 512
s 1481
= 1480 1482
imp 1483 89
all 1484
imp 1485 89
* 1 1482
+ 1487 1478
= 519 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1486 1493
imp 1494 89
= 7 1482
imp 1496 89
all 1497
imp 1498 89
+ 1487 5
= 519 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
= 1463 1
imp 1507 1508
imp 1495 1509
* 841 519
s 1511
= 169 1512
imp 1513 89
all 1514
imp 1515 89
* 1 1512
+ 1517 17
= 690 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
= 7 1512
imp 1526 89
all 1527
imp 1528 89
+ 1517 5
= 690 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 1537 104
imp 1525 1538
all 1539
= 7 750
imp 1541 89
all 1542
imp 1543 89
+ 756 5
= 755 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1544 1550
imp 1551 89
imp 1552 104
imp 764 1553
all 1554
all 1555
= 984 462
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 460 1561
imp 1562 89
= 984 617
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 616 1568
imp 1569 89
imp 1570 104
imp 1563 1571
all 1572
all 1573
all 1574
spec 630 364 952
spec 1575 127 1576
spec 1556 51 1577
spec 1540 2 1578
spec 1510 51 1579
= 1465 1482
imp 1581 89
all 1582
imp 1583 89
+ 1487 1463
= 519 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1584 1590
imp 1591 89
imp 1447 1592
imp 977 1593
imp 493 1594
= 169 1037
imp 1596 89
all 1597
imp 1598 89
+ 1042 17
= 690 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
= 781 1512
imp 1608 89
all 1609
imp 1610 89
+ 1517 18
= 690 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 1292 1619
imp 1607 1620
imp 359 1621
all 1622
spec 802 0 952
spec 1623 0 1624
spec 1595 1 1625
= 169 51
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
= 665 5
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1636 264
spec 824 5 952
spec 1637 51 1638
= 5 0
= 842 964
imp 1641 89
all 1642
imp 1643 89
+ 969 51
= 519 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1319 1293
imp 1652 1653
= 7 1037
imp 1655 89
all 1656
imp 1657 89
+ 1042 5
= 690 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1658 1664
imp 1665 89
imp 1666 104
imp 1607 1667
all 1668
spec 1556 0 1577
spec 1669 51 1670
spec 1654 0 1671
* 6 512
s 1673
= 842 1674
imp 1675 89
all 1676
imp 1677 89
* 1 1674
+ 1679 51
= 519 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1678 1685
imp 1686 89
subst 1687 5 0 952 952
mp 1280 1672 1688
mp 731 1689 952
subst 924 51 0 1690 1370
mp 1245 1256 1691
intro 1692
= 2 17
imp 1694 89
all 1695
imp 1696 89
= 25 0
imp 1698 89
all 1699
imp 1700 89
= 17 1
imp 264 1702
imp 121 1703
spec 214 5 952
spec 1704 0 1705
= 665 6
imp 1707 89
all 1708
imp 1709 89
imp 1710 121
spec 252 5 952
spec 1711 0 1712
mp 1630 1713 952
mp 1701 1706 1714
spec 97 5 952
mp 1697 1715 1716
mp 1640 1693 1717
intro 1718
mp 1631 1639 1719
mp 225 1626 1720
mp 731 1721 952
mp 1404 1722 952
mp 1477 1580 1723
= 25 51
imp 1725 89
all 1726
imp 1727 89
spec 1704 51 1705
= 842 381
imp 1730 89
all 1731
imp 1732 89
+ 736 51
= 512 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1733 1739
imp 1740 89
= 665 512
imp 1742 89
all 1743
imp 1744 89
imp 1745 1022
all 1746
all 1747
all 1748
imp 511 1027
all 1750
all 1751
imp 1752 121
imp 1749 1753
imp 779 1754
imp 977 1755
imp 1552 1088
imp 1066 1757
imp 748 1758
all 1759
all 1760
all 1761
imp 699 229
imp 807 1763
all 1764
all 1765
imp 1766 108
imp 1762 1767
imp 699 1768
imp 1050 1769
all 1770
= 984 772
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 770 1776
imp 1777 89
imp 1778 1172
imp 1157 1779
imp 748 1780
all 1781
all 1782
all 1783
= 755 737
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 735 1789
imp 1790 89
imp 1791 229
imp 807 1792
all 1793
all 1794
imp 1795 108
imp 1784 1796
imp 1141 1797
imp 1126 1798
all 1799
all 1800
* 51 755
s 1802
= 216 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 0
= 984 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
* 168 755
s 1817
= 7 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 5
= 984 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
* 283 1148
s 1832
= 169 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 17
= 1199 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
* 782 1148
s 1847
= 781 1848
imp 1849 89
all 1850
imp 1851 89
* 1 1848
+ 1853 18
= 1199 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1852 1859
imp 1860 89
imp 779 1861
imp 1846 1862
imp 748 1863
all 1864
all 1865
all 1866
imp 1867 812
imp 1831 1868
imp 1816 1869
all 1870
all 1871
all 1872
= 1057 724
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 722 1878
imp 1879 89
= 1057 737
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 735 1885
imp 1886 89
v n14
= 1888 757
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 754 1893
imp 1894 89
= 1888 790
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 788 1900
imp 1901 89
imp 779 1902
imp 1895 1903
imp 748 1904
all 1905
all 1906
all 1907
imp 1908 812
imp 1887 1909
imp 1880 1910
all 1911
all 1912
all 1913
all 1914
spec 820 364 952
spec 1915 127 1916
spec 1873 112 1917
spec 1801 17 1918
spec 1771 5 1919
spec 1756 51 1920
mp 731 1921 952
mp 1741 1922 952
mp 803 1923 952
mp 811 1924 952
mp 1728 1729 1925
mp 225 1926 1720
subst 1687 5 51 1927 952
mp 1462 1724 1928
= 1 1463
spec 3 1 952
refl 2
law 1932
subst 1930 2 1 1931 1933
subst 104 2 51 1929 1934
subst 1447 1 51 1935 952
mp 1435 952 1936
intro 1937
gen 1938
mp 1406 1423 1939
intro 1940
dne 1941
mp 939 1389 1942
intro 1943
intro 1944
intro 1945
intro 1946
intro 1947
gen 1948
gen 1949
gen 1950
gen 1951
gen 1952
mp 951 956 1953
intro 1954
imp 204 89
spec 559 1 952
spec 558 5 1957
mp 1956 1958 952
mp 186 952 1959
intro 1960
dne 1961
intro 1962
gen 1963
gen 1964
mp 825 1955 1965
intro 1966
imp 699 108
all 1968
imp 264 1969
all 1970
imp 779 121
= 25 17
imp 1973 89
all 1974
imp 1975 89
spec 1970 5 952
spec 92 5 952
mp 1976 1977 1978
spec 1972 1 1979
mp 744 1980 952
intro 1981
s 168
* 1983 519
s 1984
= 7 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 5
= 690 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
imp 1998 186
all 1999
imp 423 2000
imp 1970 2001
all 2002
imp 1319 97
all 2004
imp 1697 2005
ind 1970
intro 1383
gen 2008
intro 2009
mp 2006 2007 2010
imp 1552 89
all 2012
imp 1831 89
all 2014
imp 2015 89
= 1057 318
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 307 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
all 2026
spec 335 519 952
spec 2027 512 2028
spec 2016 5 2029
= 665 17
imp 2031 89
all 2032
imp 2033 89
* 561 519
s 2035
= 7 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 5
= 690 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
imp 2049 89
all 2050
imp 1141 89
all 2052
imp 2053 89
= 984 318
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 307 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
all 2064
spec 335 512 952
spec 2065 364 2066
spec 2054 17 2067
= 562 112
imp 2069 89
all 2070
imp 2071 89
+ 563 1
= 2073 5
imp 2074 89
all 2075
imp 2076 89
s 561
* 2078 755
s 2079
= 665 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 112
= 984 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
= 781 2080
imp 2094 89
all 2095
imp 2096 89
+ 2085 18
= 984 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
+ 112 17
s 2106
+ 2107 1
s 563
* 2109 984
s 2110
= 2108 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 2106
= 1057 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
= 7 2111
imp 2125 89
all 2126
imp 2127 89
+ 2116 5
= 1057 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2128 2134
imp 2135 89
= 18 1
imp 2136 2137
imp 2124 2138
s 512
s 2140
* 2141 1057
s 2142
= 169 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 17
= 1148 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
= 7 2143
imp 2157 89
all 2158
imp 2159 89
+ 2148 5
= 1148 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 104
imp 2156 2169
all 2170
= 7 1833
imp 2172 89
all 2173
imp 2174 89
+ 1838 5
= 1199 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 104
imp 1846 2184
all 2185
all 2186
= 1888 462
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 460 2192
imp 2193 89
= 1888 617
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 616 2199
imp 2200 89
imp 2201 104
imp 2194 2202
all 2203
all 2204
all 2205
spec 630 755 952
spec 2206 690 2207
spec 2187 283 2208
spec 2171 8 2209
spec 2139 17 2210
* 561 755
s 2212
= 169 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 17
= 984 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
= 562 512
imp 2227 89
all 2228
imp 2229 89
= 2073 519
imp 2231 89
all 2232
imp 2233 89
* 563 984
s 2235
= 665 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 112
= 1057 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
* 563 690
s 2250
= 7 2251
imp 2252 89
all 2253
imp 2254 89
* 1 2251
+ 2256 5
= 755 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2255 2262
imp 2263 89
s 135
+ 2265 1
= 2266 2111
imp 2267 89
all 2268
imp 2269 89
+ 2116 135
= 1057 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 2264 2278
imp 2249 2279
imp 2234 2280
+ 2140 1
= 2282 690
imp 2283 89
all 2284
imp 2285 89
* 2140 1057
s 2287
= 169 2288
imp 2289 89
all 2290
imp 2291 89
* 1 2288
+ 2293 17
= 1148 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
* 2140 755
s 2302
= 7 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 5
= 984 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
= 781 2143
imp 2317 89
all 2318
imp 2319 89
+ 2148 18
= 1148 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2316 2328
imp 2301 2329
imp 2286 2330
all 2331
= 665 755
imp 2333 89
all 2334
imp 2335 89
= 7 1052
imp 2337 89
all 2338
imp 2339 89
+ 1058 5
= 1057 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 2348 1861
imp 1846 2349
imp 2336 2350
all 2351
all 2352
spec 2353 112 952
spec 2332 5 2354
spec 2281 1 2355
mp 2230 2356 952
mp 2226 2357 952
mp 2049 2358 952
mp 2105 2211 2359
mp 2093 2360 952
+ 127 51
+ 2362 1
= 2363 18
imp 2364 89
all 2365
imp 2366 89
= 562 2362
imp 2368 89
all 2369
imp 2370 89
+ 364 51
= 2073 2372
imp 2373 89
all 2374
imp 2375 89
+ 2372 1
= 2377 5
imp 2378 89
all 2379
imp 2380 89
imp 2381 2077
imp 2376 2382
= 2282 17
imp 2384 89
all 2385
imp 2386 89
= 2282 5
imp 2388 89
all 2389
imp 2390 89
imp 108 2391
imp 2387 2392
all 2393
+ 112 51
spec 125 283 952
spec 2394 2395 2396
spec 2383 8 2397
= 283 2395
= 561 1
imp 2400 2077
spec 110 283 952
spec 2401 2395 2402
+ 51 112
= 1 2362
+ 1 127
= 128 2406
spec 15 112 952
spec 2407 51 2408
refl 2395
law 2410
subst 2405 2395 2404 2409 2411
= 2362 1
+ 112 0
s 2414
+ 127 0
s 2416
= 2417 193
add0 112
law 2419
refl 2415
law 2421
subst 2418 2414 112 2420 2422
addS 112 0
law 2424
subst 2413 2415 283 2423 2425
subst 2405 2395 283 2426 2411
subst 2400 2395 2404 2409 2427
subst 2400 2404 2395 2412 2428
mp 2399 2403 2429
mp 2371 2398 2430
= 19 18
imp 2432 89
all 2433
imp 2434 89
= 2377 2106
imp 2436 89
all 2437
imp 2438 89
+ 2106 1
= 2440 5
imp 2441 89
all 2442
imp 2443 89
imp 2444 2381
imp 2439 2445
+ 512 51
+ 2447 1
= 2448 17
imp 2449 89
all 2450
imp 2451 89
= 2448 5
imp 2453 89
all 2454
imp 2455 89
imp 108 2456
imp 2452 2457
all 2458
spec 125 2395 952
spec 2459 8 2460
spec 2446 8 2461
= 128 17
imp 2463 89
all 2464
imp 2465 89
+ 364 1
= 2467 112
imp 2468 89
all 2469
imp 2470 89
= 2377 135
imp 2472 89
all 2473
imp 2474 89
imp 229 2475
imp 2471 2476
+ 512 1
= 2478 127
imp 2479 89
all 2480
imp 2481 89
+ 512 17
+ 2483 1
+ 127 5
= 2484 2485
imp 2486 89
all 2487
imp 2488 89
imp 108 2489
imp 2482 2490
all 2491
+ 519 1
= 2493 112
imp 2494 89
all 2495
imp 2496 89
+ 519 17
+ 2498 1
= 2499 135
imp 2500 89
all 2501
imp 2502 89
imp 108 2503
imp 2497 2504
all 2505
all 2506
spec 144 112 952
spec 2507 5 2508
spec 2492 51 2509
spec 2477 1 2510
= 7 2236
imp 2512 89
all 2513
imp 2514 89
+ 2241 5
= 1057 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2515 2521
imp 2522 89
= 2467 5
imp 2524 89
all 2525
imp 2526 89
imp 2523 2527
= 128 512
imp 2529 89
all 2530
imp 2531 89
= 128 561
imp 2533 89
all 2534
imp 2535 89
= 2467 563
imp 2537 89
all 2538
imp 2539 89
imp 2077 2527
imp 2540 2541
= 2478 17
imp 2543 89
all 2544
imp 2545 89
= 2478 5
imp 2547 89
all 2548
imp 2549 89
imp 108 2550
imp 2546 2551
all 2552
spec 125 112 952
spec 2553 283 2554
spec 2542 364 2555
spec 102 112 952
mp 2536 2556 2557
mp 2230 2558 952
mp 2532 952 2559
spec 2528 5 2560
mp 2226 2561 952
mp 2466 2511 2562
imp 2264 229
imp 2234 2564
= 169 690
imp 2566 89
all 2567
imp 2568 89
imp 1831 229
imp 2569 2570
all 2571
spec 2572 112 952
spec 2565 1 2573
mp 2230 2574 952
mp 2049 2575 952
mp 229 2563 2576
mp 2367 2462 2577
= 8 8
imp 2137 2444
spec 110 8 952
spec 2580 8 2581
refl 8
law 2583
mp 2579 2582 2584
mp 2435 2578 2585
mp 2367 2431 2586
subst 2077 8 17 2361 2587
mp 2072 952 2588
intro 2589
gen 2590
mp 2051 2068 2591
intro 2592
dne 2593
mp 2034 952 2594
intro 2595
gen 2596
mp 2013 2030 2597
intro 2598
dne 2599
intro 2600
gen 2601
intro 2602
intro 2603
gen 2604
mp 2003 2011 2605
mp 1971 1982 2606
intro 2607
intro 2608
intro 2609
intro 2610
gen 2611
gen 2612
gen 2613
gen 2614
gen 2615
gen 2616
mp 821 1967 2617
intro 2618
imp 363 268
imp 229 2620
all 2621
+ 364 17
+ 2623 1
= 2624 5
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
imp 2631 89
imp 229 2632
imp 2633 89
imp 2634 89
all 2635
+ 512 112
+ 2637 1
= 2638 5
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 271 2643
imp 2644 89
imp 2645 89
imp 229 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
spec 281 113 952
spec 2651 5 2652
* 563 5
s 2654
= 562 2655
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
= 169 519
imp 2669 89
all 2670
imp 2671 89
imp 1141 325
imp 2672 2673
all 2674
all 2675
imp 2676 89
imp 2668 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 699 650
imp 683 2686
all 2687
all 2688
imp 2689 89
all 2690
= 8 364
imp 2692 89
all 2693
imp 2694 89
imp 2695 268
imp 229 2696
all 2697
imp 1141 650
imp 2672 2699
all 2700
all 2701
imp 2702 89
all 2703
imp 2704 89
imp 2550 2705
imp 2698 2706
imp 229 2707
= 2493 5
imp 2709 89
all 2710
imp 2711 89
imp 1831 650
imp 511 2713
all 2714
all 2715
imp 2716 89
all 2717
imp 2718 89
imp 2712 2719
imp 271 2720
imp 229 2721
all 2722
+ 690 1
= 2724 5
imp 2725 89
all 2726
imp 2727 89
= 1057 521
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 518 2733
imp 2734 89
imp 2735 650
imp 511 2736
all 2737
all 2738
imp 2739 89
all 2740
imp 2741 89
imp 2728 2742
imp 271 2743
imp 229 2744
all 2745
all 2746
spec 663 127 952
spec 2747 112 2748
spec 2723 17 2749
spec 2708 1 2750
mp 229 2751 952
mp 2622 2752 952
= 2467 2623
imp 2754 89
all 2755
imp 2756 89
= 2478 2637
imp 2758 89
all 2759
imp 2760 89
imp 2642 2550
imp 2761 2762
= 2493 17
imp 2764 89
all 2765
imp 2766 89
imp 108 2712
imp 2767 2768
all 2769
spec 125 127 952
spec 2770 2485 2771
spec 2763 1 2772
= 2485 2485
spec 2755 5 952
refl 2485
law 2776
mp 2774 2775 2777
intro 2778
mp 2757 2773 2779
mp 2628 2780 952
mp 2527 2753 2781
* 2140 5
s 2783
= 2073 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 364
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 1831 325
imp 2569 2798
all 2799
all 2800
imp 2801 89
imp 2797 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
* 563 112
s 2811
= 562 2812
imp 2813 89
all 2814
imp 2815 89
* 1 2812
+ 2817 127
= 5 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2816 2823
imp 2824 89
= 127 737
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 735 2830
imp 2831 89
= 112 737
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 735 2837
imp 2838 89
imp 2832 2839
imp 2672 2840
all 2841
all 2842
imp 2843 89
imp 2825 2844
imp 2845 89
imp 2846 89
all 2847
imp 2695 416
imp 229 2849
all 2850
= 8 512
imp 2852 89
all 2853
imp 2854 89
imp 2855 497
imp 229 2856
all 2857
* 2140 127
s 2859
= 169 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 17
= 5 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
= 364 521
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 518 2878
imp 2879 89
imp 2880 535
imp 2569 2881
all 2882
all 2883
imp 2884 89
imp 2873 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 264 2890
imp 2858 2891
imp 493 2892
imp 264 368
imp 229 2894
all 2895
= 169 384
imp 2897 89
all 2898
imp 2899 89
+ 879 17
= 5 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2900 2906
imp 2907 89
= 512 692
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 689 2913
imp 2914 89
= 112 692
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 689 2920
imp 2921 89
imp 2915 2922
imp 511 2923
all 2924
all 2925
imp 2926 89
imp 2908 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 363 2932
imp 2896 2933
imp 359 2934
all 2935
spec 551 1 952
spec 550 5 2937
spec 2936 112 2938
spec 2893 17 2939
mp 225 2940 952
mp 2851 2941 952
= 2638 17
imp 2943 89
all 2944
imp 2945 89
= 113 2637
imp 2947 89
all 2948
imp 2949 89
+ 519 127
= 128 2951
imp 2952 89
all 2953
imp 2954 89
+ 2951 1
= 2956 5
imp 2957 89
all 2958
imp 2959 89
imp 2960 635
imp 2955 2961
= 2467 17
imp 2963 89
all 2964
imp 2965 89
imp 108 2527
imp 2966 2967
all 2968
spec 125 17 952
spec 2969 2623 2970
spec 2962 5 2971
+ 17 364
= 2973 2623
spec 2948 364 952
+ 1 112
= 113 2976
spec 15 17 952
spec 2977 364 2978
mp 2974 2975 2979
intro 2980
mp 2950 2972 2981
mp 2946 2982 952
mp 117 2942 2983
s 519
* 2985 5
s 2986
= 2282 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 512
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
= 169 755
imp 3001 89
all 3002
imp 3003 89
* 168 984
s 3005
= 7 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 5
= 1057 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
imp 3019 325
imp 3004 3020
all 3021
all 3022
imp 3023 89
imp 3000 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
spec 3030 1 952
imp 1141 2839
imp 2672 3034
all 3035
all 3036
imp 3037 89
imp 2825 3038
imp 3039 89
spec 2805 17 952
mp 2825 952 952
= 665 690
imp 3043 89
all 3044
imp 3045 89
= 364 772
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 770 3051
imp 3052 89
= 127 772
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 770 3058
imp 3059 89
imp 3053 3060
imp 3046 3061
= 364 692
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 689 3067
imp 3068 89
imp 2915 3069
imp 3004 3070
all 3071
spec 3072 5 952
spec 3062 1 3073
mp 2672 3074 952
= 7 979
imp 3076 89
all 3077
imp 3078 89
+ 985 5
= 984 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3079 3085
imp 3086 89
imp 3087 3053
imp 3046 3088
imp 3019 2915
imp 3004 3090
all 3091
spec 3092 5 952
spec 3089 1 3093
mp 2672 3094 952
mp 1141 3095 952
mp 2832 3075 3096
intro 3097
intro 3098
gen 3099
gen 3100
mp 3037 3042 3101
intro 3102
mp 3040 3041 3103
intro 3104
mp 2807 3033 3105
intro 3106
intro 3107
mp 2843 952 952
intro 3109
intro 3110
mp 2845 952 3111
intro 3112
dne 3113
mp 2843 3108 3114
intro 3115
intro 3042
intro 3117
mp 2845 952 3118
intro 3119
dne 3120
mp 2825 3116 3121
intro 3122
mp 2846 3123 952
mp 3032 952 3124
intro 3125
gen 3126
mp 2848 2984 3127
intro 3128
dne 3129
mp 2810 952 3130
intro 3131
gen 3132
mp 2691 2782 3133
intro 3134
dne 3135
intro 3136
mp 2628 952 952
intro 3138
intro 3139
mp 2630 952 3140
intro 3141
dne 3142
mp 2628 3137 3143
intro 3144
mp 2622 952 952
intro 3146
intro 3147
mp 2630 952 3148
intro 3149
dne 3150
mp 2622 3145 3151
intro 3152
mp 2631 952 952
intro 3154
intro 3155
mp 2633 952 3156
intro 3157
dne 3158
mp 2631 3153 3159
intro 3160
mp 229 952 952
intro 3162
intro 3163
mp 2633 952 3164
intro 3165
dne 3166
mp 229 3161 3167
intro 3168
mp 2634 3169 952
mp 2685 952 3170
intro 3171
gen 3172
mp 2636 2653 3173
intro 3174
dne 3175
gen 3176
gen 3177
gen 3178
gen 3179
mp 716 2619 3180
intro 3181
imp 699 2839
imp 807 3183
all 3184
all 3185
imp 3186 89
all 3187
imp 3188 89
imp 264 3189
all 3190
spec 3190 5 952
mp 1976 3192 1978
intro 3193
= 169 561
imp 3195 89
all 3196
imp 3197 89
imp 3198 3183
all 3199
all 3200
imp 3201 89
all 3202
imp 3203 89
imp 423 3204
imp 3190 3205
all 3206
= 169 0
imp 3208 89
all 3209
imp 3210 89
imp 3211 651
all 3212
all 3213
imp 3214 89
all 3215
imp 3216 89
imp 1697 3217
ind 3190
= 0 318
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 307 3224
imp 3225 89
imp 744 3226
imp 3211 3227
all 3228
all 3229
spec 3215 0 952
= 169 17
imp 3232 89
all 3233
imp 3234 89
spec 181 5 952
= 665 0
imp 3237 89
all 3238
imp 3239 89
imp 97 1635
imp 3240 3241
= 562 17
imp 3243 89
all 3244
imp 3245 89
= 562 5
imp 3247 89
all 3248
imp 3249 89
imp 108 3250
imp 3246 3251
all 3252
spec 125 6 952
spec 3253 0 3254
spec 3242 5 3255
mp 3211 3256 952
mp 1697 3257 1716
mp 3235 3236 3258
intro 3259
dne 3260
intro 3261
intro 3262
gen 3263
gen 3264
mp 3230 3231 3265
intro 3266
intro 3267
mp 3218 3219 3268
mp 264 952 952
= 169 563
imp 3271 89
all 3272
imp 3273 89
imp 1141 535
imp 3274 3275
all 3276
all 3277
imp 3278 89
all 3279
imp 3280 89
imp 779 89
all 3282
imp 699 89
all 3284
imp 3285 89
= 755 318
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 307 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
all 3296
spec 335 364 952
spec 3297 127 3298
spec 3286 5 3299
= 169 2140
imp 3301 89
all 3302
imp 3303 89
imp 1831 2922
imp 3304 3305
all 3306
all 3307
imp 3308 89
all 3309
imp 3310 89
* 561 364
s 3312
= 169 3313
imp 3314 89
all 3315
imp 3316 89
* 1 3313
+ 3318 17
= 5 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3317 3324
imp 3325 89
imp 3069 2922
imp 683 3327
all 3328
all 3329
imp 3330 89
imp 3326 3331
imp 3332 89
imp 3333 89
all 3334
= 216 364
imp 3336 89
all 3337
imp 3338 89
= 59 512
imp 3340 89
all 3341
imp 3342 89
imp 2695 3343
imp 229 3344
all 3345
* 563 512
s 3347
= 169 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 17
= 5 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
= 512 1134
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 1132 3366
imp 3367 89
= 112 1134
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 1132 3373
imp 3374 89
imp 3368 3375
imp 2672 3376
all 3377
all 3378
imp 3379 89
imp 3361 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 2695 3385
imp 3346 3386
imp 3339 3387
= 216 512
imp 3389 89
all 3390
imp 3391 89
= 59 519
imp 3393 89
all 3394
imp 3395 89
imp 264 3396
imp 229 3397
all 3398
= 5 867
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 865 3404
imp 3405 89
= 519 1824
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 1822 3411
imp 3412 89
= 112 1824
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 1822 3418
imp 3419 89
imp 3413 3420
imp 511 3421
all 3422
all 3423
imp 3424 89
imp 3406 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 2855 3430
imp 3399 3431
imp 3392 3432
all 3433
= 690 521
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 518 3439
imp 3440 89
imp 3441 535
imp 511 3442
all 3443
all 3444
imp 3445 89
imp 507 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 264 3451
imp 500 3452
imp 493 3453
all 3454
all 3455
spec 551 5 952
spec 3456 112 3457
spec 3434 17 3458
spec 3388 1 3459
mp 359 3460 952
= 8 519
imp 3462 89
all 3463
imp 3464 89
imp 3465 3343
imp 229 3466
spec 3467 1 952
mp 229 3468 952
= 25 364
imp 3470 89
all 3471
imp 3472 89
imp 2527 108
imp 3473 3474
spec 125 1 952
spec 124 112 3476
spec 3475 364 3477
mp 363 3478 952
mp 2532 3479 952
mp 2855 3469 3480
intro 3481
intro 3482
gen 3483
mp 371 3461 3484
= 2493 127
imp 3486 89
all 3487
imp 3488 89
= 25 690
imp 3490 89
all 3491
imp 3492 89
imp 2728 108
imp 3493 3494
spec 124 512 3476
spec 3495 112 3496
= 8 690
imp 3498 89
all 3499
imp 3500 89
imp 2049 3501
= 8 755
imp 3503 89
all 3504
imp 3505 89
imp 1141 3506
all 3507
= 8 984
imp 3509 89
all 3510
imp 3511 89
imp 2061 3512
all 3513
all 3514
spec 556 512 952
spec 3515 364 3516
spec 3508 17 3517
spec 3502 1 3518
mp 779 3519 952
mp 3465 3497 3520
mp 3489 3521 952
mp 363 3485 3522
= 169 2985
imp 3524 89
all 3525
imp 3526 89
imp 3019 3375
imp 3527 3528
all 3529
all 3530
imp 3531 89
all 3532
imp 3533 89
spec 3532 1 952
= 5 364
imp 3536 89
= 665 519
imp 3538 89
all 3539
imp 3540 89
= 512 1545
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 1544 3546
imp 3547 89
= 127 1545
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 1544 3553
imp 3554 89
imp 3548 3555
imp 3541 3556
= 364 1824
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 1822 3562
imp 3563 89
imp 3413 3564
imp 2569 3565
all 3566
spec 3567 5 952
spec 3557 1 3568
mp 683 3569 952
imp 2348 3548
imp 3541 3571
* 168 1057
s 3573
= 7 3574
imp 3575 89
all 3576
imp 3577 89
* 1 3574
+ 3579 5
= 1148 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
imp 3587 3413
imp 2569 3588
all 3589
spec 3590 5 952
spec 3572 1 3591
mp 683 3592 952
mp 1831 3593 952
mp 3069 3570 3594
intro 3595
= 25 512
imp 3597 89
all 3598
imp 3599 89
imp 1702 89
imp 3601 1635
imp 121 3602
spec 210 5 952
spec 3603 364 3604
spec 1711 364 1712
mp 3304 3606 952
mp 3600 3605 3607
mp 3537 3608 952
mp 683 3596 3609
mp 2922 952 3610
intro 3611
* 6 690
s 3613
= 169 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 17
= 127 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
= 1 17
refl 5
law 3629
subst 3628 5 364 952 3630
* 2985 690
s 3632
= 7 3633
imp 3634 89
all 3635
imp 3636 89
* 1 3633
+ 3638 5
= 127 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3637 3644
imp 3645 89
= 562 2303
imp 3647 89
all 3648
imp 3649 89
+ 2308 127
= 984 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
* 2985 984
s 3659
= 2073 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 364
= 1057 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
= 7 3660
imp 3674 89
all 3675
imp 3676 89
+ 3665 5
= 1057 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
= 127 1
imp 3685 3686
imp 3673 3687
s 690
* 3689 1057
s 3690
= 169 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 17
= 1148 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
= 7 3691
imp 3705 89
all 3706
imp 3707 89
+ 3696 5
= 1148 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
imp 3716 104
imp 3704 3717
all 3718
spec 2187 364 2208
spec 3719 112 3720
spec 3688 1 3721
mp 3658 3722 952
mp 2316 3723 952
subst 3646 112 1 3724 952
intro 3725
* 6 984
s 3727
= 169 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 17
= 1057 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
= 1 512
refl 364
law 3743
subst 3742 364 5 3631 3744
subst 3741 5 364 3745 952
mp 2316 3726 3746
subst 3627 364 5 3631 3747
mp 2922 952 3748
intro 3749
mp 3537 3612 3750
intro 3751
dne 3752
intro 3753
intro 3754
gen 3755
gen 3756
mp 3308 3535 3757
intro 3758
intro 3759
mp 3330 952 952
intro 3761
intro 3762
mp 3332 952 3763
intro 3764
dne 3765
mp 3330 3760 3766
intro 3767
mp 3326 952 952
intro 3769
intro 3770
mp 3332 952 3771
intro 3772
dne 3773
mp 3326 3768 3774
intro 3775
mp 3333 3776 952
mp 3534 952 3777
intro 3778
gen 3779
mp 3335 3523 3780
intro 3781
dne 3782
mp 3311 952 3783
intro 3784
gen 3785
mp 3283 3300 3786
intro 3787
dne 3788
mp 3281 952 3789
intro 3790
gen 3791
mp 3188 3270 3792
intro 3793
dne 3794
intro 3795
= 25 168
imp 3797 89
all 3798
imp 3799 89
imp 186 108
imp 3800 3801
spec 124 193 3476
spec 3802 17 3803
spec 102 1 952
mp 102 3804 3805
mp 423 3806 952
mp 264 3796 3807
intro 3808
intro 3809
gen 3810
mp 3207 3269 3811
mp 3191 3194 3812
intro 3813
intro 3814
intro 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 664 3182 3820
intro 3821
+ 470 5
= 3823 364
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 616 3828
imp 3829 89
+ 470 17
= 3831 364
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 460 3836
imp 3837 89
= 665 3313
imp 3839 89
all 3840
imp 3841 89
* 3313 1
+ 3843 112
= 3844 512
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 3842 3849
imp 3850 89
= 7 3313
imp 3852 89
all 3853
imp 3854 89
+ 3843 5
= 3856 512
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3855 3861
imp 3862 89
imp 3863 1702
imp 3851 3864
* 3348 1
+ 3866 17
= 3867 519
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3352 3872
imp 3873 89
= 7 3348
imp 3875 89
all 3876
imp 3877 89
+ 3866 5
= 3879 519
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 3886 104
imp 3874 3887
all 3888
= 587 690
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 586 3894
imp 3895 89
= 289 690
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 287 3901
imp 3902 89
imp 3903 104
imp 3896 3904
all 3905
all 3906
spec 606 127 952
spec 3907 302 3908
spec 3889 5 3909
spec 3865 1 3910
+ 3318 5
= 512 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3855 3917
imp 3918 89
imp 3919 3863
* 514 1
+ 3921 5
= 3922 519
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 518 3927
imp 3928 89
imp 528 3929
all 3930
= 690 318
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 307 3936
imp 3937 89
= 309 690
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 307 3943
imp 3944 89
imp 3938 3945
all 3946
all 3947
spec 611 127 952
spec 3948 112 3949
spec 3931 17 3950
spec 3920 5 3951
mp 469 3952 952
mp 3838 3911 3953
spec 3920 1 3951
mp 624 3955 952
mp 3830 3954 3956
intro 3957
intro 3958
gen 3959
gen 3960
gen 3961
gen 3962
gen 3963
mp 631 3822 3964
intro 3965
mp 307 952 952
intro 3967
intro 3968
mp 324 952 3969
intro 3970
dne 3971
mp 307 952 3972
mp 322 952 952
intro 3974
intro 3975
mp 324 952 3976
intro 3977
dne 3978
spec 3833 1 952
* 428 5
+ 3981 17
= 3982 1
= 1 364
refl 127
law 3985
subst 3984 127 318 952 3986
= 3982 42
= 470 461
spec 66 303 952
spec 3989 1 3990
refl 309
law 3992
subst 3988 308 317 3991 3993
subst 3983 318 127 3987 3994
mp 310 3980 3995
intro 3996
mp 3835 952 3997
intro 3998
gen 3999
mp 321 3979 4000
intro 4001
dne 4002
mp 313 3973 4003
intro 4004
intro 4005
gen 4006
gen 4007
gen 4008
gen 4009
mp 612 3966 4010
intro 4011
imp 573 89
all 4013
= 112 17
+ 568 17
= 569 4016
= 2406 2976
= 127 112
imp 4018 4019
+ 1 364
= 4021 13
= 364 5
imp 4022 4023
all 4024
spec 46 112 952
spec 4025 17 4026
spec 4020 568 4027
* 563 17
+ 4029 127
= 4030 1
= 512 1
* 563 1
+ 4033 112
+ 4029 112
= 4034 4035
= 1 5
spec 1704 1 1705
= 665 563
imp 4039 89
all 4040
imp 4041 89
= 562 2140
imp 4043 89
all 4044
imp 4045 89
+ 2654 112
= 4047 512
+ 4033 127
= 4049 512
imp 4050 204
imp 4048 4051
imp 4046 4052
= 2073 2985
imp 4054 89
all 4055
imp 4056 89
+ 2783 127
= 4058 519
* 2140 1
+ 4060 364
= 4061 519
imp 4062 204
imp 4059 4063
imp 4057 4064
all 4065
= 2282 3689
imp 4067 89
all 4068
imp 4069 89
+ 2986 364
= 4071 690
* 2985 1
+ 4073 17
= 4074 690
imp 4075 204
imp 4072 4076
imp 4070 4077
all 4078
all 4079
s 755
= 562 4081
imp 4082 89
all 4083
imp 4084 89
* 3689 5
+ 4086 112
= 4087 755
* 3689 1
+ 4089 17
= 4090 755
imp 4091 204
imp 4088 4092
imp 4085 4093
all 4094
all 4095
all 4096
= 569 984
= 572 984
imp 4099 204
imp 4098 4100
imp 567 4101
all 4102
all 4103
all 4104
all 4105
spec 581 364 952
spec 4106 127 4107
spec 4097 17 4108
spec 4080 112 4109
spec 4066 1 4110
spec 4053 5 4111
mp 4042 4112 952
mp 573 4113 952
mp 570 4114 952
mp 108 4038 4115
= 2073 2140
imp 4117 89
all 4118
imp 4119 89
= 4030 512
= 4034 512
imp 4122 264
imp 4121 4123
imp 4120 4124
= 2282 2985
imp 4126 89
all 4127
imp 4128 89
+ 2783 364
= 4130 519
+ 4060 127
= 4132 519
imp 4133 204
imp 4131 4134
imp 4129 4135
all 4136
+ 2985 1
= 4138 3689
imp 4139 89
all 4140
imp 4141 89
+ 2986 512
= 4143 690
imp 4144 4076
imp 4142 4145
all 4146
all 4147
spec 4097 112 4108
spec 4148 17 4149
spec 4137 5 4150
spec 4125 1 4151
mp 567 4152 952
mp 570 4153 952
mp 573 4154 952
mp 204 4116 4155
subst 3628 5 1 4156 3630
refl 1
law 4158
subst 4037 1 5 4157 4159
refl 4016
law 4161
subst 4036 5 1 4160 4162
= 1 4047
refl 572
law 4165
subst 4164 572 364 952 4166
subst 4032 572 4016 4163 4167
subst 4031 364 4016 4168 952
mp 4017 4028 4169
mp 4015 952 4170
intro 4171
gen 4172
mp 4014 952 4173
intro 4174
dne 4175
mp 37 952 4176
intro 4177
gen 4178
mp 590 952 4179
intro 4180
dne 4181
intro 4182
mp 598 952 952
intro 4184
intro 4185
mp 600 952 4186
intro 4187
dne 4188
mp 598 4183 4189
intro 4190
mp 287 952 952
intro 4192
intro 4193
mp 600 952 4194
intro 4195
dne 4196
mp 287 4191 4197
intro 4198
mp 601 4199 952
intro 4200
mp 591 952 952
intro 4202
intro 4203
mp 593 952 4204
intro 4205
dne 4206
mp 591 4201 4207
intro 4208
mp 586 952 952
intro 4210
intro 4211
mp 593 952 4212
intro 4213
dne 4214
mp 586 4209 4215
intro 4216
mp 594 4217 952
intro 4218
intro 4219
gen 4220
gen 4221
gen 4222
gen 4223
mp 607 4012 4224
intro 4225
s 4030
+ 4227 1
= 4228 4030
imp 4229 89
all 4230
imp 4231 89
spec 181 569 952
+ 4047 1
= 4234 4030
imp 4235 89
all 4236
imp 4237 89
= 4228 4047
imp 4239 89
all 4240
imp 4241 89
* 2140 112
+ 4243 364
s 4244
+ 4245 1
* 2140 17
+ 4247 127
= 4246 4248
imp 4249 89
all 4250
imp 4251 89
+ 4248 1
= 4253 5
imp 4254 89
all 4255
imp 4256 89
= 4246 5
imp 4258 89
all 4259
imp 4260 89
imp 4257 4261
imp 4252 4262
* 2985 127
+ 4264 512
s 4265
+ 4266 1
= 4267 17
imp 4268 89
all 4269
imp 4270 89
= 4267 5
imp 4272 89
all 4273
imp 4274 89
imp 108 4275
imp 4271 4276
all 4277
s 569
spec 125 4279 952
spec 4278 572 4280
spec 4263 569 4281
+ 4029 563
+ 4283 1
= 4284 4047
imp 4285 89
all 4286
imp 4287 89
= 4228 4283
imp 4289 89
all 4290
imp 4291 89
+ 4243 2140
= 4246 4293
imp 4294 89
all 4295
imp 4296 89
+ 4293 1
= 4298 5
imp 4299 89
all 4300
imp 4301 89
imp 4302 4261
imp 4297 4303
+ 568 561
spec 4278 4305 4280
spec 4304 572 4306
+ 4029 561
+ 4308 1
= 4309 4283
imp 4310 89
all 4311
imp 4312 89
= 4228 4308
imp 4314 89
all 4315
imp 4316 89
+ 4243 563
= 4246 4318
imp 4319 89
all 4320
imp 4321 89
+ 4318 1
= 4323 5
imp 4324 89
all 4325
imp 4326 89
imp 4327 4261
imp 4322 4328
+ 568 283
spec 4278 4330 4280
spec 4329 4305 4331
= 4279 4330
= 4227 1
imp 4334 4261
spec 110 4279 952
spec 4335 4330 4336
= 1 4308
addS 568 112
law 4339
refl 4330
law 4341
subst 4338 4330 4279 4340 4342
mp 4333 4337 4343
mp 4317 4332 4344
+ 4029 1
= 4346 4029
imp 4347 89
all 4348
imp 4349 89
+ 4243 1
= 4351 4243
imp 4352 89
all 4353
imp 4354 89
+ 4243 5
= 4323 4356
imp 4357 89
all 4358
imp 4359 89
imp 2077 4360
imp 4355 4361
+ 4264 1
= 4363 4264
imp 4364 89
all 4365
imp 4366 89
+ 4264 17
+ 4368 1
+ 4264 5
= 4369 4370
imp 4371 89
all 4372
imp 4373 89
imp 108 4374
imp 4367 4375
all 4376
* 3689 364
+ 4378 1
= 4379 112
imp 4380 89
all 4381
imp 4382 89
+ 4378 17
+ 4384 1
= 4385 135
imp 4386 89
all 4387
imp 4388 89
imp 108 4389
imp 4383 4390
all 4391
all 4392
spec 144 568 952
spec 4393 568 4394
spec 4377 283 4395
spec 4362 561 4396
spec 92 568 952
mp 4350 4397 4398
mp 567 4399 952
mp 4313 4345 4400
mp 4292 4307 4401
+ 2654 1
= 4403 4047
imp 4404 89
all 4405
imp 4406 89
= 4284 2654
imp 4408 89
all 4409
imp 4410 89
= 4298 4247
imp 4412 89
all 4413
imp 4414 89
+ 4247 1
= 4416 5
imp 4417 89
all 4418
imp 4419 89
imp 4420 4302
imp 4415 4421
+ 4264 2985
+ 4423 1
= 4424 17
imp 4425 89
all 4426
imp 4427 89
= 4424 5
imp 4429 89
all 4430
imp 4431 89
imp 108 4432
imp 4428 4433
all 4434
spec 125 4305 952
spec 4435 571 4436
spec 4422 572 4437
* 563 168
+ 4439 1
= 4440 2654
imp 4441 89
all 4442
imp 4443 89
= 4284 4439
imp 4445 89
all 4446
imp 4447 89
* 2140 283
= 4298 4449
imp 4450 89
all 4451
imp 4452 89
+ 4449 1
= 4454 5
imp 4455 89
all 4456
imp 4457 89
imp 4458 4302
imp 4453 4459
* 561 6
spec 4435 4461 4436
spec 4460 571 4462
= 4305 4461
= 4283 1
imp 4465 4302
spec 110 4305 952
spec 4466 4461 4467
= 1 4439
mulS 561 5
law 4470
refl 4461
law 4472
subst 4469 4461 4305 4471 4473
mp 4464 4468 4474
mp 4448 4463 4475
= 2073 563
imp 4477 89
all 4478
imp 4479 89
= 2282 2140
imp 4481 89
all 4482
imp 4483 89
= 4454 2783
imp 4485 89
all 4486
imp 4487 89
imp 1635 4488
imp 4484 4489
= 4138 2985
imp 4491 89
all 4492
imp 4493 89
* 2985 17
+ 4495 1
= 4496 2986
imp 4497 89
all 4498
imp 4499 89
imp 108 4500
imp 4494 4501
all 4502
+ 3689 1
= 4504 112
imp 4505 89
all 4506
imp 4507 89
* 3689 17
+ 4509 1
= 4510 148
imp 4511 89
all 4512
imp 4513 89
imp 108 4514
imp 4508 4515
all 4516
all 4517
spec 157 561 952
spec 4518 561 4519
spec 4503 6 4520
spec 4490 1 4521
spec 92 561 952
mp 4480 4522 4523
mp 186 4524 952
mp 4444 4476 4525
mp 4411 4438 4526
= 572 572
spec 4405 17 952
mp 4528 4529 4166
intro 4530
mp 4407 4527 4531
mp 4288 4402 4532
mp 4242 4282 4533
= 572 569
= 4047 1
imp 4536 4257
spec 110 572 952
spec 4537 569 4538
= 1 4030
refl 569
law 4541
subst 4540 569 364 952 4542
subst 4536 364 569 4543 952
mp 4535 4539 4544
mp 4238 4534 4545
mp 4232 4233 4546
intro 4547
mp 186 4548 1959
intro 4549
dne 4550
intro 4551
intro 4552
intro 4553
gen 4554
gen 4555
gen 4556
gen 4557
gen 4558
gen 4559
mp 582 4226 4560
intro 4561
imp 4037 89
spec 210 1 952
spec 209 5 4564
imp 272 264
spec 206 5 952
spec 4566 1 4567
mp 200 4568 952
mp 204 4565 4569
imp 1702 121
spec 110 5 952
spec 4571 1 4572
subst 4037 1 5 952 4159
mp 104 4573 4574
mp 108 952 4575
intro 4576
mp 4563 4570 4577
intro 4578
gen 4579
gen 4580
mp 560 4562 4581
intro 4582
+ 5 317
= 4584 127
spec 3471 317 952
* 5 428
+ 17 4587
= 4588 1
= 25 42
spec 15 5 952
spec 4590 317 4591
subst 4589 318 127 3987 4592
mp 4585 4586 4593
intro 4594
mp 3473 952 4595
intro 4596
gen 4597
mp 321 3979 4598
intro 4599
dne 4600
intro 4601
gen 4602
gen 4603
gen 4604
gen 4605
mp 557 4583 4606
intro 4607
= 7 127
imp 4609 89
all 4610
imp 4611 89
* 1352 1
* 3313 17
s 4614
= 4613 4615
imp 4616 89
all 4617
imp 4618 89
imp 4612 4619
all 4620
imp 4621 89
all 4622
imp 204 368
imp 229 4624
all 4625
* 1674 1
* 766 17
s 4628
= 4627 4629
imp 4630 89
all 4631
imp 4632 89
imp 423 4633
all 4634
imp 4635 89
all 4636
imp 4637 89
imp 4626 4638
imp 359 4639
spec 442 17 952
spec 4640 5 4641
mp 493 4642 952
mp 500 4643 952
+ 3318 112
= 5 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 3842 4650
imp 4651 89
imp 699 2922
imp 683 4653
all 4654
all 4655
imp 4656 89
imp 4652 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
s 3981
* 427 364
+ 4664 17
* 4663 4665
+ 364 4666
= 4667 462
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 460 4672
imp 4673 89
* 3348 112
s 4675
* 3347 519
+ 4677 127
* 4676 4678
+ 519 4679
= 4680 521
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 518 4685
imp 4686 89
imp 528 4687
imp 511 4688
all 4689
all 4690
imp 4691 89
imp 4674 4692
imp 4693 89
s 308
* 302 127
+ 4696 5
* 4695 4697
+ 127 4698
spec 4660 4699 952
= 25 427
imp 4701 89
all 4702
imp 4703 89
imp 121 1710
spec 175 5 952
spec 4705 302 4706
= 128 427
imp 4708 89
all 4709
imp 4710 89
= 25 127
imp 4712 89
all 4713
imp 4714 89
= 113 364
imp 4716 89
all 4717
imp 4718 89
imp 2527 121
imp 4719 4720
imp 108 635
imp 2466 4722
all 4723
spec 125 5 952
spec 4724 112 4725
spec 4721 302 4726
mp 4715 4727 952
+ 826 1
= 4729 427
imp 4730 89
all 4731
imp 4732 89
= 128 826
imp 4734 89
all 4735
imp 4736 89
= 2467 717
imp 4738 89
all 4739
imp 4740 89
+ 717 1
= 4742 5
imp 4743 89
all 4744
imp 4745 89
imp 4746 2527
imp 4741 4747
spec 2553 1390 2554
spec 4748 302 4749
= 112 1390
imp 3686 2527
spec 110 112 952
spec 4752 1390 4753
= 1 826
spec 56 112 952
refl 1390
law 4757
subst 4755 1390 112 4756 4758
mp 4751 4754 4759
mp 4737 4750 4760
= 128 127
imp 4762 89
all 4763
imp 4764 89
= 216 283
imp 4766 89
all 4767
imp 4768 89
= 216 561
imp 4770 89
all 4771
imp 4772 89
= 4742 568
imp 4774 89
all 4775
imp 4776 89
imp 2527 4777
imp 4773 4778
= 216 563
imp 4780 89
all 4781
imp 4782 89
+ 925 1
= 4784 2654
imp 4785 89
all 4786
imp 4787 89
imp 108 4788
imp 4783 4789
all 4790
= 4784 148
imp 4792 89
all 4793
imp 4794 89
imp 108 4795
imp 493 4796
all 4797
all 4798
spec 157 51 952
spec 4799 168 4800
spec 4791 112 4801
spec 4779 112 4802
spec 220 17 952
mp 4769 4803 4804
spec 92 112 952
mp 4765 4805 4806
mp 4733 4761 4807
mp 4711 4728 4808
mp 4704 4707 4809
mp 460 952 4810
* 1 4697
+ 4812 127
* 4813 303
+ 4814 5
= 4699 4815
spec 4669 4813 952
s 470
* 4818 4665
+ 364 4819
* 1 4665
+ 4821 364
* 4822 428
+ 4823 17
= 4820 4824
s 3843
* 3312 512
+ 4827 5
* 4826 4828
+ 512 4829
* 1 4828
+ 4831 512
* 4832 3313
+ 4833 5
= 4830 4834
all 4835
s 3866
* 3347 17
+ 4838 5
* 4837 4839
+ 17 4840
* 1 4839
+ 4842 17
* 4843 3348
+ 4844 5
= 4841 4845
all 4846
all 4847
spec 455 302 952
spec 4848 127 4849
spec 4836 5 4850
spec 4825 1 4851
mp 4816 4817 4852
intro 4853
mp 4671 4811 4854
intro 4855
mp 4674 952 4856
= 3921 4679
imp 4858 89
all 4859
imp 4860 89
* 861 1
= 4862 5
imp 4863 89
all 4864
imp 4865 89
+ 690 5
= 4867 867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 865 4872
imp 4873 89
imp 4866 4874
imp 874 4875
+ 4827 112
* 4615 4877
* 561 690
s 4879
= 169 4880
imp 4881 89
all 4882
imp 4883 89
* 1 4880
+ 4885 17
= 755 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4884 4891
imp 4892 89
* 4880 1
= 4894 5
imp 4895 89
all 4896
imp 4897 89
+ 755 5
= 4899 4886
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4884 4904
imp 4905 89
imp 4898 4906
imp 4893 4907
all 4908
* 979 1
= 4910 5
imp 4911 89
all 4912
imp 4913 89
+ 984 5
= 4915 986
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 983 4920
imp 4921 89
imp 4914 4922
imp 993 4923
all 4924
all 4925
= 1057 462
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 460 4931
imp 4932 89
+ 1057 5
= 4934 462
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 460 4939
imp 4940 89
imp 474 4941
imp 4933 4942
all 4943
all 4944
all 4945
spec 488 512 952
spec 4946 364 4947
spec 4926 5 4948
spec 4909 1 4949
spec 4876 4878 4950
mp 528 4951 952
= 3921 4676
imp 4953 89
all 4954
imp 4955 89
* 2140 519
s 4957
* 4958 127
s 4959
= 4862 4960
imp 4961 89
all 4962
imp 4963 89
* 4960 5
= 4862 4965
imp 4966 89
all 4967
imp 4968 89
imp 4964 4969
= 4894 17
imp 4971 89
all 4972
imp 4973 89
= 4894 69
imp 4975 89
all 4976
imp 4977 89
imp 4974 4978
all 4979
spec 249 1352 952
spec 4980 4615 4981
spec 4970 4877 4982
= 7 512
imp 4984 89
all 4985
imp 4986 89
* 6 519
s 4988
* 4989 1
= 4990 4960
imp 4991 89
all 4992
imp 4993 89
imp 4987 4994
spec 4995 5 952
mp 511 4996 952
mp 4956 4983 4997
mp 4861 4952 4998
intro 4999
intro 5000
gen 5001
gen 5002
mp 4691 4857 5003
intro 5004
mp 4694 4700 5005
intro 5006
mp 4662 952 5007
intro 5008
gen 5009
mp 4623 4644 5010
intro 5011
dne 5012
intro 5013
intro 5014
intro 5015
gen 5016
gen 5017
gen 5018
gen 5019
mp 552 4608 5020
intro 5021
mp 460 952 952
intro 5023
intro 5024
mp 468 952 5025
intro 5026
dne 5027
mp 460 952 5028
mp 466 952 952
intro 5030
intro 5031
mp 468 952 5032
intro 5033
dne 5034
= 2483 4645
imp 5036 89
all 5037
imp 5038 89
= 3843 17
imp 5040 89
all 5041
+ 519 112
+ 3353 127
= 5043 5044
imp 5045 89
all 5046
imp 5047 89
* 8 3313
+ 5049 112
= 2483 5050
spec 5046 8 952
* 18 3348
+ 5053 127
= 2976 5054
* 5 3313
+ 5056 112
= 1 519
refl 512
law 5059
subst 5058 512 5057 952 5060
* 17 3348
+ 5062 127
+ 5063 1
= 5064 5054
= 1 112
* 3348 5
= 1 5067
refl 3843
law 5069
subst 5068 3843 17 952 5070
refl 17
law 5072
subst 5066 17 3843 5071 5073
+ 5063 5067
= 5075 1
* 127 364
* 1 5077
* 1 364
* 5 5077
* 5 364
+ 5081 112
+ 5080 5082
+ 5 5083
+ 5079 5084
+ 5078 5085
+ 1 5086
= 1 5054
= 5054 1
+ 5080 5081
+ 5 5090
+ 5079 5091
+ 5078 5092
+ 1 5093
+ 5094 112
* 364 512
* 5 5096
* 5 512
* 17 5096
* 17 512
+ 5099 5100
+ 17 5101
+ 5098 5102
+ 5097 5103
+ 5 5104
+ 5105 127
= 5106 1
+ 5093 112
+ 1 5108
+ 5104 127
+ 5 5110
= 5111 8
= 5110 1
+ 5092 112
+ 5078 5114
+ 5103 127
+ 5097 5116
+ 5097 1
= 5117 5118
= 5116 1
+ 5091 112
+ 5079 5121
+ 5102 127
+ 5098 5123
+ 5098 1
= 5124 5125
= 5123 1
+ 5090 112
+ 5 5128
+ 5101 127
+ 17 5130
= 5131 25
+ 5101 1
+ 5100 1
+ 5099 5134
= 5133 5135
* 512 519
* 112 5137
+ 5138 5
+ 5139 1
+ 5138 8
= 5140 5141
all 5142
spec 23 5080 952
spec 5143 5081 5144
spec 5136 112 5145
refl 5129
law 5147
subst 5132 5128 5083 5146 5148
+ 5102 1
+ 17 5133
= 5150 5151
+ 112 8
= 159 5153
all 5154
spec 23 5 952
spec 5155 5090 5156
spec 5152 112 5157
subst 5127 5129 5084 5149 5158
refl 5122
law 5160
subst 5126 5121 5084 5159 5161
+ 5103 1
+ 5098 5150
= 5163 5164
* 17 519
+ 5166 5
+ 5167 1
+ 5166 8
= 5168 5169
all 5170
spec 23 5079 952
spec 5171 5091 5172
spec 5165 112 5173
subst 5120 5122 5085 5162 5174
refl 5115
law 5176
subst 5119 5114 5085 5175 5177
+ 5104 1
+ 5097 5163
= 5179 5180
* 17 5137
+ 5182 5
+ 5183 1
+ 5182 8
= 5184 5185
all 5186
spec 23 5078 952
spec 5187 5092 5188
spec 5181 112 5189
subst 5113 5115 5086 5178 5190
refl 5109
law 5192
subst 5112 5108 5086 5191 5193
+ 5105 1
+ 5 5179
= 5195 5196
spec 23 1 952
spec 22 5093 5198
spec 5197 112 5199
subst 5107 5109 5087 5194 5200
= 5054 2406
= 5053 1
+ 5077 364
+ 51 5204
* 13 5205
+ 5 17
+ 5096 512
+ 51 5208
* 5207 5209
= 5210 1
+ 5078 5079
+ 1 5212
+ 5213 5091
+ 5097 5098
+ 5 5215
+ 5216 5102
= 5217 1
+ 5212 5091
+ 1 5219
+ 5215 5102
+ 5 5221
= 5222 8
+ 5215 1
+ 5097 5125
= 5224 5225
spec 5187 5079 5188
spec 5226 5091 5227
refl 5220
law 5229
subst 5223 5219 5093 5228 5230
+ 5216 1
+ 5 5224
= 5232 5233
spec 22 5212 5198
spec 5234 5091 5235
subst 5218 5220 5094 5231 5236
* 1 5205
* 5 5205
+ 5238 5239
* 5 5209
* 17 5209
+ 5241 5242
= 5243 1
+ 5213 5239
+ 5216 5242
= 5246 5232
= 5242 1
* 5 51
* 5 5204
+ 5249 5250
* 17 51
* 17 5208
+ 5252 5253
= 5254 1
+ 5 5250
+ 17 5253
= 5257 25
+ 5096 1
* 17 5259
+ 5099 70
= 5260 5261
* 112 8
+ 148 238
= 5263 5264
all 5265
spec 74 5 952
spec 5266 5077 5267
spec 5262 364 5268
refl 5256
law 5270
subst 5258 5250 5090 5269 5271
+ 1 5253
= 5254 5273
spec 53 5 952
refl 5251
law 5276
subst 5274 5249 5 5275 5277
subst 5255 5256 5091 5272 5278
* 17 216
+ 5252 70
= 5280 5281
spec 5266 51 5267
spec 5282 5204 5283
subst 5248 5251 5091 5279 5284
refl 5245
law 5286
subst 5247 5239 5091 5285 5287
+ 1 5242
= 5243 5289
= 5241 1
* 1 5204
+ 52 5292
* 5 5208
+ 5249 5294
= 5295 1
+ 1 5292
+ 5 5294
= 5298 8
* 5 5259
+ 5097 59
= 5300 5301
spec 74 1 952
spec 73 5077 5303
spec 5302 364 5304
refl 5297
law 5306
subst 5299 5292 5212 5305 5307
+ 1 5294
= 5295 5309
spec 53 1 952
refl 5293
law 5312
subst 5310 52 1 5311 5313
subst 5296 5297 5213 5308 5314
* 5 216
+ 5249 59
= 5316 5317
spec 73 51 5303
spec 5318 5204 5319
subst 5291 5293 5213 5315 5320
refl 5240
law 5322
subst 5290 5238 5213 5321 5323
subst 5244 5245 5214 5288 5324
* 5207 1
+ 59 70
= 5326 5327
spec 80 1 952
spec 79 5 5329
spec 5328 5205 5330
subst 5211 5240 5214 5325 5331
subst 5211 5214 5094 5237 5332
* 13 3313
* 5207 3348
= 5335 5326
= 3348 1
+ 5204 51
+ 5208 51
= 5339 1
+ 51 364
+ 5077 5341
+ 5096 216
+ 51 5259
= 5343 5344
+ 5137 8
+ 5137 1
+ 5 5347
= 5346 5348
all 5349
spec 34 5077 952
spec 5350 51 5351
spec 5345 364 5352
+ 5077 2372
+ 5096 2447
= 5355 5259
+ 1 512
= 2478 5357
spec 15 364 952
spec 5358 51 5359
refl 5354
law 5361
subst 5356 2372 5341 5360 5362
+ 5208 1
+ 5096 2478
= 5364 5365
+ 5137 5
+ 5367 1
= 5368 5346
all 5369
spec 23 5077 952
spec 5370 364 5371
spec 5366 51 5372
subst 5340 5354 5342 5363 5373
subst 5340 5342 5205 5353 5374
s 5204
= 1 5339
+ 5204 0
s 5378
+ 5208 0
s 5380
= 5381 193
add0 5204
law 5383
refl 5379
law 5385
subst 5382 5378 5204 5384 5386
addS 5204 0
law 5388
subst 5340 5379 5376 5387 5389
refl 5338
law 5391
subst 5377 5338 5376 5390 5392
= 3348 193
= 3347 1
+ 51 127
* 5396 364
* 5341 512
= 5398 1
+ 364 5077
spec 5358 5077 5359
+ 717 5077
+ 963 5096
+ 1 5096
= 5403 5404
spec 56 364 952
refl 5402
law 5407
subst 5405 717 364 5406 5408
* 5341 1
* 364 1
+ 55 5411
= 5410 5412
+ 51 5
* 5414 1
+ 55 59
= 5415 5416
all 5417
spec 80 51 952
spec 5418 127 5419
spec 5413 364 5420
subst 5399 5402 5400 5409 5421
subst 5399 5400 5204 5401 5422
* 1 512
= 3347 5424
= 563 1
= 2467 4021
spec 15 127 952
spec 5427 51 5428
= 1 2372
= 2372 1
+ 364 0
s 5432
= 5433 193
add0 127
law 5435
refl 2417
law 5437
subst 5434 2416 127 5436 5438
addS 127 0
law 5440
subst 5431 2417 561 5439 5441
refl 2362
law 5443
subst 5430 2362 561 5442 5444
subst 5426 2362 5396 5429 5445
refl 3312
law 5447
subst 5425 561 5396 5446 5448
subst 5395 5397 5204 5423 5449
refl 3313
law 5451
subst 5394 3312 5204 5450 5452
subst 5337 5376 5338 5393 5453
subst 5337 5338 5205 5375 5454
refl 5334
law 5456
subst 5336 3313 5205 5455 5457
= 5053 3353
spec 4590 1 4591
refl 5049
law 5461
subst 5459 8 13 5460 5462
subst 5203 5334 5206 5458 5463
subst 5203 5206 5094 5333 5464
refl 5050
law 5466
subst 5202 5049 5094 5465 5467
subst 5089 5095 5087 5201 5468
subst 5088 5050 5087 5469 5467
+ 5084 5213
+ 5100 127
+ 5099 5472
+ 17 5473
+ 5474 5216
= 5475 1
+ 5079 5083
+ 5078 5477
+ 1 5478
+ 5 5479
+ 5098 5473
+ 5097 5481
+ 5 5482
+ 17 5483
= 5484 1
+ 5 5478
+ 1 5486
+ 17 5482
+ 5 5488
= 5489 8
= 5488 1
+ 5 5477
+ 5078 5492
+ 17 5481
+ 5097 5494
= 5495 5118
+ 17 5125
+ 5098 25
= 5497 5498
+ 5 113
= 5153 5500
all 5501
spec 34 5 952
spec 5502 5079 5503
spec 5499 5083 5504
refl 5493
law 5506
subst 5496 5492 5085 5505 5507
+ 17 5118
+ 5097 25
= 5509 5510
spec 5502 5078 5503
spec 5511 5477 5512
subst 5491 5493 5086 5508 5513
refl 5487
law 5515
subst 5490 5486 5086 5514 5516
spec 5502 1 5503
spec 32 5478 5518
subst 5485 5487 5087 5517 5519
+ 5083 5213
+ 5 5521
+ 5473 5216
+ 17 5523
= 5524 25
= 5523 1
+ 5079 5082
+ 5078 5527
+ 1 5528
+ 5080 5529
+ 5098 5472
+ 5097 5531
+ 5 5532
+ 5099 5533
= 5534 1
+ 5080 5528
+ 1 5536
+ 5099 5532
+ 5 5538
= 5539 8
= 5538 1
+ 5080 5527
+ 5078 5542
+ 5099 5531
+ 5097 5544
= 5545 5118
+ 5099 5125
+ 5099 1
+ 5098 5548
= 5547 5549
+ 5138 1
+ 5 5551
= 5141 5552
all 5553
spec 34 5080 952
spec 5554 5079 5555
spec 5550 5082 5556
refl 5543
law 5558
subst 5546 5542 5477 5557 5559
+ 5099 5118
+ 5097 5548
= 5561 5562
spec 5554 5078 5555
spec 5563 5527 5564
subst 5541 5543 5478 5560 5565
refl 5537
law 5567
subst 5540 5536 5478 5566 5568
+ 5099 8
+ 5 5548
= 5570 5571
spec 5554 1 5555
spec 5572 5528 5573
subst 5535 5537 5479 5569 5574
+ 5082 5213
+ 5080 5576
+ 5472 5216
+ 5099 5578
= 5579 5548
= 5578 1
+ 5079 112
+ 5078 5582
+ 1 5583
+ 5081 5584
+ 5098 127
+ 5097 5586
+ 5 5587
+ 5100 5588
= 5589 1
+ 5081 5583
+ 1 5591
+ 5100 5587
+ 5 5593
= 5594 8
= 5593 1
+ 5081 5582
+ 5078 5597
+ 5100 5586
+ 5097 5599
= 5600 5118
+ 5100 5125
+ 5098 5134
= 5602 5603
* 112 519
+ 5605 8
+ 5605 1
+ 5 5607
= 5606 5608
all 5609
spec 34 5081 952
spec 5610 5079 5611
spec 5604 112 5612
refl 5598
law 5614
subst 5601 5597 5527 5613 5615
+ 5100 5118
+ 5097 5134
= 5617 5618
spec 5610 5078 5611
spec 5619 5582 5620
subst 5596 5598 5528 5616 5621
refl 5592
law 5623
subst 5595 5591 5528 5622 5624
+ 5100 8
+ 5 5134
= 5626 5627
spec 5610 1 5611
spec 5628 5583 5629
subst 5590 5592 5529 5625 5630
+ 112 5213
+ 5081 5632
+ 127 5216
+ 5100 5634
= 5635 5134
= 5634 1
+ 112 5212
+ 1 5638
+ 127 5215
+ 5 5640
= 5641 8
= 5640 1
+ 112 5079
+ 5078 5644
+ 127 5098
+ 5097 5646
= 5647 5118
spec 2407 5079 2408
refl 5645
law 5650
subst 5648 5644 5582 5649 5651
+ 127 5118
+ 5097 128
= 5653 5654
+ 364 8
+ 5 2467
= 5656 5657
all 5658
spec 34 112 952
spec 5659 5078 5660
spec 5655 5079 5661
subst 5643 5645 5583 5652 5662
refl 5639
law 5664
subst 5642 5638 5583 5663 5665
+ 127 8
+ 5 128
= 5667 5668
spec 5659 1 5660
spec 5669 5212 5670
subst 5637 5639 5584 5666 5671
refl 5633
law 5673
subst 5636 5632 5584 5672 5674
+ 5472 1
+ 5100 128
= 5676 5677
+ 5605 5
+ 5679 1
= 5680 5606
all 5681
spec 23 5081 952
spec 5682 112 5683
spec 5678 5213 5684
subst 5581 5633 5585 5675 5685
subst 5581 5585 5529 5631 5686
refl 5577
law 5688
subst 5580 5576 5529 5687 5689
+ 5473 1
+ 5099 5676
= 5691 5692
spec 5143 5082 5144
spec 5693 5213 5694
subst 5526 5577 5530 5690 5695
subst 5526 5530 5479 5575 5696
refl 5522
law 5698
subst 5525 5521 5479 5697 5699
+ 5474 1
+ 17 5691
= 5701 5702
spec 5155 5083 5156
spec 5703 5213 5704
subst 5476 5522 5480 5700 5705
subst 5476 5480 5087 5520 5706
+ 5084 3843
+ 5474 5067
= 5709 5701
= 5067 1
* 5205 1
* 5209 5
= 5713 1
* 5204 1
+ 55 5715
* 51 5
* 5208 5
+ 5717 5718
= 5719 1
+ 1 5715
+ 5 5718
= 5722 8
= 5718 1
* 5077 1
+ 5725 5411
* 5096 5
* 512 5
+ 5727 5728
= 5729 1
+ 5078 5411
+ 5097 5728
= 5732 5118
* 512 1
= 5734 5424
spec 66 364 952
spec 5735 1 5736
refl 5731
law 5738
subst 5733 5411 5079 5737 5739
+ 1 5728
= 5729 5741
= 5727 1
* 127 5079
* 364 5098
= 5745 1
* 1 127
* 5747 364
* 5081 1
* 5 5411
= 5749 5750
spec 86 1 952
spec 85 127 5752
spec 5751 364 5753
* 127 1
* 5755 364
* 364 5
* 5757 512
= 5758 5424
= 5411 5079
spec 66 127 952
spec 5760 1 5761
refl 5756
law 5763
subst 5759 5755 5747 5762 5764
= 1 5758
* 5757 1
* 364 59
= 5767 5768
* 5728 1
* 512 59
= 5770 5771
all 5772
spec 86 127 952
spec 5773 1 5774
spec 5769 364 5775
subst 5766 5756 5744 5776 5764
subst 5746 5756 5748 5765 5777
subst 5746 5748 5078 5754 5778
* 127 5411
* 364 5728
= 5781 5411
refl 5780
law 5783
subst 5782 5411 5079 5737 5784
* 5096 1
* 364 5734
= 5786 5787
spec 5773 364 5774
spec 5788 1 5789
subst 5743 5780 5744 5785 5790
subst 5743 5744 5078 5779 5791
refl 5726
law 5793
subst 5742 5725 5078 5792 5794
subst 5730 5731 5212 5740 5795
* 5208 1
+ 5786 5734
= 5797 5798
* 5367 1
* 5137 1
+ 5801 59
= 5800 5802
all 5803
spec 80 5077 952
spec 5804 364 5805
spec 5799 1 5806
subst 5724 5726 5212 5796 5807
refl 5721
law 5809
subst 5723 5715 5212 5808 5810
+ 1 5718
= 5719 5812
spec 56 1 952
refl 5716
law 5815
subst 5813 55 1 5814 5816
subst 5720 5721 5213 5811 5817
* 5209 1
+ 55 5797
= 5819 5820
spec 5418 5204 5419
spec 5821 1 5822
subst 5714 5716 5213 5818 5823
= 5067 64
subst 5825 3313 5205 5455 5070
subst 5711 5712 5213 5824 5826
refl 5708
law 5828
subst 5710 3843 5213 5827 5829
+ 1 5067
= 5075 5831
= 5063 1
= 5063 2406
= 5062 1
= 5062 70
refl 5056
law 5837
subst 5836 3313 5205 5455 5838
subst 5835 5239 5091 5285 5839
refl 5057
law 5841
subst 5834 5056 5091 5840 5842
subst 5833 5121 5084 5159 5843
+ 5057 3843
refl 5845
law 5846
subst 5832 5057 5084 5844 5847
subst 5076 5708 5471 5830 5848
subst 5076 5471 5087 5707 5849
subst 5076 5087 5050 5470 5850
subst 5065 3843 17 5074 5851
subst 5055 5057 512 5061 5852
mp 5051 5052 5853
intro 5854
mp 5048 952 5855
intro 5856
gen 5857
mp 5042 952 5858
intro 5859
dne 5860
mp 5039 952 5861
intro 5862
gen 5863
mp 465 5035 5864
intro 5865
dne 5866
mp 479 5029 5867
intro 5868
intro 5869
intro 5870
gen 5871
gen 5872
gen 5873
gen 5874
gen 5875
mp 489 5022 5876
intro 5877
* 127 112
+ 5879 17
* 666 5880
+ 112 5881
= 5882 1
* 5 112
* 1 5884
* 17 112
* 1 5886
* 112 112
* 17 5888
* 1 5889
+ 17 5886
+ 5 5891
+ 5890 5892
+ 5887 5893
+ 5885 5894
+ 64 5895
* 5 5880
+ 5897 112
* 5898 561
+ 5899 17
= 1 5900
= 5900 1
+ 5890 5891
+ 5887 5903
+ 5885 5904
+ 64 5905
+ 5906 5
* 5 17
* 17 127
* 5 5909
* 112 127
* 5 5911
* 127 127
* 112 5913
* 5 5914
+ 112 5911
+ 5915 5916
+ 5912 5917
+ 5910 5918
+ 5908 5919
+ 5920 17
= 5921 1
+ 5905 5
+ 64 5923
+ 5919 17
+ 5908 5925
+ 5908 1
= 5926 5927
= 5925 1
+ 5904 5
+ 5885 5930
+ 5918 17
+ 5910 5932
+ 5910 1
= 5933 5934
= 5932 1
+ 5903 5
+ 5887 5937
+ 5917 17
+ 5912 5939
+ 5912 1
= 5940 5941
= 5939 1
+ 5891 5
+ 5890 5944
+ 5916 17
+ 5915 5946
+ 5915 1
= 5947 5948
= 5946 1
+ 5 5886
+ 17 5951
+ 112 25
+ 17 113
= 5953 5954
all 5669
spec 34 17 952
spec 5956 5 5957
spec 5955 5886 5958
+ 5886 5
+ 17 5960
+ 5911 17
+ 112 5962
= 5963 113
+ 5911 1
+ 1 5911
= 5965 5966
spec 15 5886 952
spec 5967 5 5968
refl 5961
law 5970
subst 5964 5960 5951 5969 5971
+ 5916 1
+ 112 5965
= 5973 5974
+ 2485 1
= 5976 5667
all 5977
spec 23 17 952
spec 5978 5886 5979
spec 5975 5 5980
subst 5950 5961 5952 5972 5981
subst 5950 5952 5892 5959 5982
refl 5945
law 5984
subst 5949 5944 5892 5983 5985
+ 5917 1
+ 5915 5973
= 5987 5988
* 364 364
* 127 5990
* 17 5991
+ 5992 5
+ 5993 1
+ 5992 8
= 5994 5995
all 5996
spec 23 5890 952
spec 5997 5891 5998
spec 5989 5 5999
subst 5943 5945 5893 5986 6000
refl 5938
law 6002
subst 5942 5937 5893 6001 6003
+ 5918 1
+ 5912 5987
= 6005 6006
* 17 5077
+ 6008 5
+ 6009 1
+ 6008 8
= 6010 6011
all 6012
spec 23 5887 952
spec 6013 5903 6014
spec 6007 5 6015
subst 5936 5938 5894 6004 6016
refl 5931
law 6018
subst 5935 5930 5894 6017 6019
+ 5919 1
+ 5910 6005
= 6021 6022
* 112 364
* 17 6024
+ 6025 5
+ 6026 1
+ 6025 8
= 6027 6028
all 6029
spec 23 5885 952
spec 6030 5904 6031
spec 6023 5 6032
subst 5929 5931 5895 6020 6033
refl 5924
law 6035
subst 5928 5923 5895 6034 6036
+ 5920 1
+ 5908 6021
= 6038 6039
+ 5960 1
+ 5886 8
= 6041 6042
all 6043
spec 23 64 952
spec 6044 5905 6045
spec 6040 5 6046
subst 5922 5924 5896 6037 6047
= 5900 42
= 5899 1
+ 5887 17
+ 64 6051
* 6052 2404
+ 5912 112
+ 5908 6054
* 6055 5396
= 6056 1
+ 64 5885
+ 6058 5904
+ 5908 5910
+ 6060 1
+ 5908 5934
= 6061 6062
spec 6044 5885 6045
spec 6063 5904 6064
* 64 2404
* 6051 2404
+ 6066 6067
* 5908 5396
* 6054 5396
+ 6069 6070
= 6071 1
+ 6058 6067
+ 6060 6070
= 6074 6061
= 6070 1
+ 5887 5890
+ 6077 5891
+ 5912 5915
+ 6079 1
+ 5912 5948
= 6080 6081
spec 6013 5890 6014
spec 6082 5891 6083
* 5887 2404
* 17 2404
+ 6085 6086
* 5912 5396
* 112 5396
+ 6088 6089
= 6090 1
+ 6077 6086
+ 6079 6089
= 6093 6080
= 6089 1
+ 5252 5886
* 112 51
+ 6097 5911
= 6098 5966
spec 53 17 952
refl 6096
law 6101
subst 6099 5252 17 6100 6102
* 112 216
+ 6097 238
= 6104 6105
* 127 8
* 127 5
+ 6108 5755
= 6107 6109
all 6110
spec 74 17 952
spec 6111 51 6112
spec 6106 112 6113
subst 6095 6096 5891 6103 6114
refl 6092
law 6116
subst 6094 6086 5891 6115 6117
+ 1 6089
= 6090 6119
= 6088 1
* 5887 51
* 5887 112
+ 6122 6123
* 5912 51
* 5912 127
+ 6125 6126
= 6127 1
+ 5887 6123
+ 5912 6126
= 6130 5941
= 6126 1
* 5886 112
* 1 6133
* 5911 127
* 5 6135
= 6136 59
* 5911 1
* 112 5755
= 6138 6139
* 6108 1
* 127 59
= 6141 6142
all 6143
spec 86 17 952
spec 6144 112 6145
spec 6140 112 6146
refl 6134
law 6148
subst 6137 6133 5889 6147 6149
* 5912 1
* 5 6138
= 6151 6152
spec 85 5886 5752
spec 6153 112 6154
subst 6132 6134 5890 6150 6155
refl 6129
law 6157
subst 6131 6123 5890 6156 6158
+ 1 6126
= 6127 6160
spec 53 5887 952
refl 6124
law 6163
subst 6161 6122 5887 6162 6164
subst 6128 6129 6077 6159 6165
* 5912 216
+ 6125 6151
= 6167 6168
* 6008 8
* 6008 5
* 6008 1
+ 6171 6172
= 6170 6173
all 6174
spec 74 5887 952
spec 6175 51 6176
spec 6169 112 6177
subst 6121 6124 6077 6166 6178
refl 6087
law 6180
subst 6120 6085 6077 6179 6181
subst 6091 6092 6078 6118 6182
* 6054 1
+ 6151 238
= 6184 6185
* 6009 1
+ 6172 59
= 6187 6188
all 6189
spec 80 5887 952
spec 6190 17 6191
spec 6186 2404 6192
subst 6076 6087 6078 6183 6193
subst 6076 6078 5904 6084 6194
refl 6073
law 6196
subst 6075 6067 5904 6195 6197
+ 1 6070
= 6071 6199
= 6069 1
* 64 51
* 64 112
+ 6202 6203
* 5908 51
* 5908 127
+ 6205 6206
= 6207 1
+ 64 6203
+ 5908 6206
= 6210 5927
* 5908 1
* 5 70
= 6212 6213
spec 85 5 5752
spec 6214 112 6215
refl 6209
law 6217
subst 6211 6203 5885 6216 6218
+ 1 6206
= 6207 6220
spec 53 64 952
refl 6204
law 6223
subst 6221 6202 64 6222 6224
subst 6208 6209 6058 6219 6225
* 5908 216
+ 6205 6212
= 6227 6228
* 5886 8
* 5886 5
* 5886 1
+ 6231 6232
= 6230 6233
all 6234
spec 74 64 952
spec 6235 51 6236
spec 6229 112 6237
subst 6201 6204 6058 6226 6238
refl 6068
law 6240
subst 6200 6066 6058 6239 6241
subst 6072 6073 6059 6198 6242
* 6055 1
+ 6212 6184
= 6244 6245
* 5960 1
+ 6232 59
= 6247 6248
all 6249
spec 80 64 952
spec 6250 6051 6251
spec 6246 2404 6252
subst 6057 6068 6059 6243 6253
subst 6057 6059 5906 6065 6254
* 6052 283
* 6055 561
= 6257 6244
refl 6256
law 6259
subst 6258 283 2404 2428 6260
* 1 561
= 5899 6262
= 5898 1
+ 64 5887
+ 6265 17
+ 5908 5912
+ 6267 1
+ 5908 5941
= 6268 6269
spec 6044 5887 6045
spec 6270 17 6271
= 5898 2976
= 5897 1
* 1 5951
* 5 25
+ 5908 59
= 6276 6277
spec 73 5 5303
spec 6278 5886 6279
= 5897 59
= 5880 1
= 5880 42
= 5755 5747
spec 66 112 952
spec 6284 17 6285
refl 445
law 6287
subst 6283 348 5886 6286 6288
subst 6282 5960 5951 5969 6289
refl 448
law 6291
subst 6281 445 5951 6290 6292
subst 6274 6275 6265 6280 6293
refl 449
law 6295
subst 6273 448 6265 6294 6296
subst 6264 6266 6052 6272 6297
refl 450
law 6299
subst 6263 449 6052 6298 6300
subst 6050 6256 6053 6261 6301
subst 6050 6053 5906 6255 6302
refl 451
law 6304
subst 6049 450 5906 6303 6305
subst 5902 5907 5896 6048 6306
subst 5901 451 5896 6307 6305
+ 5890 5951
+ 5887 6309
+ 5885 6310
+ 64 6311
+ 17 6312
+ 17 5911
+ 5915 6314
+ 5912 6315
+ 5910 6316
+ 5908 6317
+ 112 6318
= 6319 1
+ 17 6311
+ 64 6321
+ 112 6317
+ 5908 6323
= 6324 5927
= 6323 1
+ 17 6310
+ 5885 6327
+ 112 6316
+ 5910 6329
= 6330 5934
= 6329 1
+ 17 6309
+ 5887 6333
+ 112 6315
+ 5912 6335
= 6336 5941
= 6335 1
+ 5890 5952
+ 112 6314
+ 5915 6340
= 6341 5948
refl 6339
law 6343
subst 6342 5952 5892 5959 6344
+ 112 5948
+ 5915 113
= 6346 6347
spec 5956 5890 5957
spec 6348 5951 6349
subst 6338 6339 5893 6345 6350
refl 6334
law 6352
subst 6337 6333 5893 6351 6353
+ 112 5941
+ 5912 113
= 6355 6356
spec 5956 5887 5957
spec 6357 6309 6358
subst 6332 6334 5894 6354 6359
refl 6328
law 6361
subst 6331 6327 5894 6360 6362
+ 112 5934
+ 5910 113
= 6364 6365
spec 5956 5885 5957
spec 6366 6310 6367
subst 6326 6328 5895 6363 6368
refl 6322
law 6370
subst 6325 6321 5895 6369 6371
+ 112 5927
+ 5908 113
= 6373 6374
spec 5956 64 5957
spec 6375 6311 6376
subst 6320 6322 5896 6372 6377
= 5882 113
= 5881 1
* 1 112
+ 1 6381
+ 51 6382
* 6383 5951
* 5 127
+ 5 6385
+ 51 6386
* 6387 6314
= 6388 1
+ 5885 6077
+ 64 6390
+ 5951 6391
+ 5910 6079
+ 5908 6393
+ 6314 6394
= 6395 1
+ 5890 5886
+ 5887 6397
+ 5885 6398
+ 64 6399
+ 5 6400
+ 5915 5911
+ 5912 6402
+ 5910 6403
+ 5908 6404
+ 17 6405
= 6406 1
+ 5 6399
+ 64 6408
+ 17 6404
+ 5908 6410
= 6411 5927
= 6410 1
+ 5 6398
+ 5885 6414
+ 17 6403
+ 5910 6416
= 6417 5934
= 6416 1
+ 5 6397
+ 5887 6420
+ 17 6402
+ 5912 6422
= 6423 5941
+ 17 5948
+ 5915 25
= 6425 6426
spec 5502 5890 5503
spec 6427 5886 6428
refl 6421
law 6430
subst 6424 6420 6309 6429 6431
+ 17 5941
+ 5912 25
= 6433 6434
spec 5502 5887 5503
spec 6435 6397 6436
subst 6419 6421 6310 6432 6437
refl 6415
law 6439
subst 6418 6414 6310 6438 6440
+ 17 5934
+ 5910 25
= 6442 6443
spec 5502 5885 5503
spec 6444 6398 6445
subst 6413 6415 6311 6441 6446
refl 6409
law 6448
subst 6412 6408 6311 6447 6449
+ 17 5927
+ 5908 25
= 6451 6452
spec 5502 64 5503
spec 6453 6399 6454
subst 6407 6409 6312 6450 6455
+ 5886 6391
+ 5 6457
+ 5911 6394
+ 17 6459
= 6460 25
= 6459 1
+ 5886 6390
+ 64 6463
+ 5911 6393
+ 5908 6465
= 6466 5927
= 6465 1
+ 5886 6077
+ 5885 6469
+ 5911 6079
+ 5910 6471
= 6472 5934
= 6471 1
+ 5886 5890
+ 5887 6475
+ 5911 5915
+ 5912 6477
= 6478 5941
spec 5967 5890 5968
refl 6476
law 6481
subst 6479 6475 6397 6480 6482
+ 5911 5941
+ 5912 5965
= 6484 6485
+ 5077 8
+ 5077 1
+ 5 6488
= 6487 6489
all 6490
spec 34 5886 952
spec 6491 5887 6492
spec 6486 5890 6493
subst 6474 6476 6398 6483 6494
refl 6470
law 6496
subst 6473 6469 6398 6495 6497
+ 5911 5934
+ 5910 5965
= 6499 6500
spec 6491 5885 6492
spec 6501 6077 6502
subst 6468 6470 6399 6498 6503
refl 6464
law 6505
subst 6467 6463 6399 6504 6506
+ 5911 5927
+ 5908 5965
= 6508 6509
spec 6491 64 6492
spec 6510 6390 6511
subst 6462 6464 6400 6507 6512
refl 6458
law 6514
subst 6461 6457 6400 6513 6515
+ 6314 1
+ 17 5965
= 6517 6518
spec 5155 5886 5156
spec 6519 6391 6520
subst 6396 6458 6401 6516 6521
subst 6396 6401 6312 6456 6522
* 51 5951
* 6382 5951
+ 6524 6525
* 51 6314
* 6386 6314
+ 6527 6528
= 6529 1
+ 5951 6525
+ 6314 6528
= 6532 6517
= 6528 1
+ 5885 5890
+ 6265 6535
+ 5910 5915
+ 6267 6537
= 6538 1
+ 5887 6535
+ 64 6540
+ 5912 6537
+ 5908 6542
= 6543 5927
+ 5912 5934
+ 5910 5941
= 6545 6546
+ 6008 1
+ 5 6548
= 6011 6549
all 6550
spec 34 5887 952
spec 6551 5885 6552
spec 6547 5890 6553
refl 6541
law 6555
subst 6544 6540 6390 6554 6556
spec 6270 6535 6271
subst 6539 6541 6391 6557 6558
* 6381 5951
+ 6275 6560
* 5 6314
* 6385 6314
+ 6562 6563
= 6564 1
+ 6265 6560
+ 6267 6563
= 6567 6268
= 6563 1
* 6381 5
* 6381 5886
+ 6570 6571
* 6385 17
* 6385 5911
+ 6573 6574
= 6575 1
+ 5885 6571
+ 5910 6574
= 6578 5934
= 6574 1
* 112 5886
* 1 6581
* 127 5911
* 5 6583
= 6584 59
= 6583 1
* 348 112
* 5879 127
= 6588 5747
refl 6587
law 6590
subst 6589 348 5886 6286 6591
= 1 6588
* 5879 1
* 127 238
= 6594 6595
all 5769
spec 86 112 952
spec 6597 17 6598
spec 6596 112 6599
subst 6593 6587 6581 6600 6591
subst 6586 6587 6133 6592 6601
subst 6586 6133 5889 6147 6602
refl 6582
law 6604
subst 6585 6581 5889 6603 6605
* 6385 1
* 5 5755
= 6607 6608
spec 85 112 5752
spec 6609 5886 6610
subst 6580 6582 5890 6606 6611
refl 6577
law 6613
subst 6579 6571 5890 6612 6614
+ 1 6574
= 6575 6616
= 6573 1
* 1 148
* 5 146
= 6620 59
spec 6284 5 6285
refl 6619
law 6623
subst 6621 148 5884 6622 6624
spec 6609 5 6610
subst 6618 6619 5885 6625 6626
refl 6572
law 6628
subst 6617 6570 5885 6627 6629
subst 6576 6577 6535 6615 6630
* 6385 25
+ 6573 6607
= 6632 6633
* 17 364
* 6635 8
* 6635 5
* 6635 1
+ 6637 6638
= 6636 6639
all 6640
spec 74 6381 952
spec 6641 5 6642
spec 6634 5886 6643
subst 6569 6572 6535 6631 6644
refl 6566
law 6646
subst 6568 6560 6535 6645 6647
+ 1 6563
= 6564 6649
refl 6561
law 6651
subst 6650 6275 6265 6280 6652
subst 6565 6566 6536 6648 6653
* 6386 1
+ 59 6607
= 6655 6656
spec 79 6381 5329
spec 6657 5951 6658
subst 6534 6561 6536 6654 6659
subst 6534 6536 6391 6559 6660
refl 6531
law 6662
subst 6533 6525 6391 6661 6663
+ 1 6528
= 6529 6665
= 6527 1
* 51 5886
+ 5717 6668
* 51 5911
+ 925 6670
= 6671 1
+ 5 6668
+ 17 6670
= 6674 25
spec 56 5886 952
refl 6673
law 6677
subst 6675 6668 5886 6676 6678
+ 1 6670
= 6671 6680
spec 56 5 952
refl 6669
law 6683
subst 6681 5717 5 6682 6684
subst 6672 6673 5951 6679 6685
* 51 25
+ 925 55
= 6687 6688
* 51 8
+ 5717 55
= 6690 6691
all 6692
spec 74 51 952
spec 6693 5 6694
spec 6689 5886 6695
subst 6667 6669 5951 6686 6696
refl 6526
law 6698
subst 6666 6524 5951 6697 6699
subst 6530 6531 6392 6664 6700
* 6387 1
+ 55 6655
= 6702 6703
spec 5418 6382 5419
spec 6704 5951 6705
subst 6389 6526 6392 6701 6706
subst 6389 6392 6312 6523 6707
* 6383 445
* 6387 5880
= 6710 6702
refl 6709
law 6712
subst 6711 445 5951 6290 6713
* 1 5880
= 5881 6715
= 666 1
+ 6382 51
+ 6386 51
= 6719 1
+ 51 6381
+ 1 6721
+ 5 216
+ 51 8
= 6723 6724
spec 34 1 952
spec 33 51 6726
spec 6725 6381 6727
+ 6381 51
+ 1 6729
+ 6385 51
+ 5 6731
= 6732 8
+ 6385 1
+ 1 6385
= 6734 6735
spec 15 6381 952
spec 6736 51 6737
refl 6730
law 6739
subst 6733 6729 6721 6738 6740
+ 6386 1
+ 5 6734
= 6742 6743
spec 22 6381 5198
spec 6744 51 6745
subst 6720 6730 6722 6741 6746
subst 6720 6722 6383 6728 6747
s 6382
= 1 6719
+ 6382 0
s 6751
+ 6386 0
s 6753
= 6754 193
add0 6382
law 6756
refl 6752
law 6758
subst 6755 6751 6382 6757 6759
addS 6382 0
law 6761
subst 6720 6752 6749 6760 6762
refl 6718
law 6764
subst 6750 6718 6749 6763 6765
= 666 193
= 568 1
* 2404 1
* 5396 5
= 6770 1
+ 55 238
+ 5717 6108
= 6773 1
+ 1 238
+ 5 6108
= 6776 8
spec 6284 1 6285
refl 6775
law 6779
subst 6777 238 6381 6778 6780
+ 1 6108
= 6773 6782
refl 6772
law 6784
subst 6783 55 1 5814 6785
subst 6774 6775 6382 6781 6786
* 5396 1
+ 55 5755
= 6788 6789
spec 5418 112 5419
spec 6790 1 6791
subst 6771 6772 6382 6787 6792
= 568 64
refl 288
law 6795
subst 6794 283 2404 2428 6796
subst 6768 6769 6382 6793 6797
refl 444
law 6799
subst 6767 288 6382 6798 6800
subst 6717 6749 6718 6766 6801
subst 6717 6718 6383 6748 6802
refl 446
law 6804
subst 6716 444 6383 6803 6805
subst 6380 6709 6384 6714 6806
subst 6380 6384 6312 6708 6807
refl 447
law 6809
subst 6379 446 6312 6808 6810
subst 5883 6313 5896 6378 6811
subst 5883 5896 451 6308 6812
gen 6813
gen 6814
gen 6815
gen 6816
mp 456 5878 6817
intro 6818
imp 423 4619
all 6820
imp 6821 89
all 6822
imp 6823 89
imp 204 6824
all 6825
spec 6825 1 952
spec 92 1 952
mp 92 6827 6828
intro 6829
imp 287 4619
all 6831
imp 6832 89
all 6833
imp 6834 89
imp 379 6835
imp 6825 6836
all 6837
= 7 0
imp 6839 89
all 6840
imp 6841 89
imp 6842 434
all 6843
imp 6844 89
all 6845
imp 6846 89
imp 97 6847
ind 6825
* 6 112
s 6850
* 6851 1
* 303 0
s 6853
= 6852 6854
imp 6855 89
all 6856
imp 6857 89
imp 6842 6858
all 6859
spec 6845 0 952
spec 181 1 952
imp 97 186
imp 3211 6863
imp 108 1635
imp 2034 6865
all 6866
spec 125 193 952
spec 6867 0 6868
spec 6864 1 6869
mp 6842 6870 952
mp 97 6871 1383
mp 180 6862 6872
intro 6873
dne 6874
intro 6875
gen 6876
mp 6860 6861 6877
intro 6878
intro 6879
mp 6848 6849 6880
spec 3802 5 3803
mp 102 6882 3805
mp 379 6883 952
mp 204 952 6884
= 7 561
imp 6886 89
all 6887
imp 6888 89
* 3348 17
s 6890
= 4627 6891
imp 6892 89
all 6893
imp 6894 89
imp 6889 6895
all 6896
imp 6897 89
all 6898
imp 6899 89
* 384 5
= 6901 4826
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
= 113 112
imp 6908 89
all 6909
imp 6910 89
* 514 5
= 6912 4837
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 4612 6919
imp 4765 6920
imp 3346 6921
imp 3339 6922
imp 2855 3396
imp 229 6924
all 6925
* 685 5
s 4862
= 6927 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 379 6935
imp 3473 6936
imp 6926 6937
imp 3392 6938
all 6939
= 216 519
imp 6941 89
all 6942
imp 6943 89
= 59 690
imp 6945 89
all 6946
imp 6947 89
imp 363 6948
imp 229 6949
all 6950
* 1128 5
* 750 1
s 6953
= 6952 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 379 6961
imp 375 6962
imp 6951 6963
imp 6944 6964
all 6965
all 6966
spec 400 112 952
spec 6967 17 6968
spec 6940 17 6969
spec 6923 5 6970
mp 359 6971 952
mp 371 6972 952
spec 92 17 952
mp 6911 6973 6974
mp 912 6975 952
= 7 563
imp 6977 89
all 6978
imp 6979 89
* 4958 17
s 6981
= 4990 6982
imp 6983 89
all 6984
imp 6985 89
imp 6980 6986
all 6987
imp 6988 89
all 6989
imp 6990 89
= 7 2140
imp 6992 89
all 6993
imp 6994 89
* 3614 1
* 3633 17
s 6997
= 6996 6998
imp 6999 89
all 7000
imp 7001 89
imp 6995 7002
all 7003
imp 7004 89
all 7005
imp 7006 89
* 127 6982
+ 7008 17
* 4958 7009
s 7010
= 4990 7011
imp 7012 89
all 7013
imp 7014 89
imp 6980 7015
all 7016
* 17 4826
+ 7018 1
spec 7005 7019 952
* 1128 1
= 7021 5
imp 7022 89
all 7023
imp 7024 89
s 5067
* 4676 7026
* 112 7026
+ 7028 5
* 3348 7029
s 7030
= 1 7011
* 4958 1
s 7033
* 127 7034
+ 7035 1
* 4958 7036
s 7037
* 4960 7034
= 7038 7039
* 3633 1
s 7041
* 5 7042
+ 7043 1
* 3633 7044
s 7045
* 3633 5
s 7047
* 7048 7042
= 7046 7049
all 7050
spec 411 3348 952
spec 7051 112 7052
spec 7040 5 7053
refl 7031
law 7055
subst 7032 7031 7027 7054 7056
= 1 127
imp 7058 89
* 4960 6982
= 4990 7060
imp 7061 89
all 7062
imp 7063 89
* 3633 364
s 7065
= 7021 7066
imp 7067 89
all 7068
imp 7069 89
* 7066 5
= 7021 7071
imp 7072 89
all 7073
imp 7074 89
imp 7070 7075
= 4910 17
imp 7077 89
all 7078
imp 7079 89
= 4910 69
imp 7081 89
all 7082
imp 7083 89
imp 7080 7084
all 7085
* 193 512
s 7087
spec 249 7088 952
spec 7086 4676 7089
spec 7076 7026 7090
= 7 364
imp 7092 89
all 7093
imp 7094 89
= 6996 7066
imp 7096 89
all 7097
imp 7098 89
imp 4987 7099
spec 7100 1 952
spec 209 127 4564
spec 251 127 1379
mp 6980 7103 952
mp 2695 7102 7104
mp 7059 7105 952
mp 7095 7101 7106
mp 4994 7091 7107
mp 7064 952 7108
intro 7109
* 3633 112
s 7111
* 7066 7112
= 6996 7113
imp 7114 89
all 7115
imp 7116 89
subst 4037 1 127 952 4159
* 2140 690
s 7119
* 7120 1
= 7121 5
imp 7122 89
all 7123
imp 7124 89
* 7026 4676
= 1 7060
* 4960 1
* 1 4960
= 7128 7129
spec 66 4676 952
spec 7130 7026 7131
refl 7027
law 7133
subst 7127 7027 7126 7132 7134
* 563 519
s 7136
* 7137 1
= 7138 6982
imp 7139 89
all 7140
imp 7141 89
= 7121 7112
imp 7143 89
all 7144
imp 7145 89
* 7112 5
= 7121 7147
imp 7148 89
all 7149
imp 7150 89
imp 7146 7151
* 2985 755
s 7153
* 7154 1
= 7155 17
imp 7156 89
all 7157
imp 7158 89
= 7155 69
imp 7160 89
all 7161
imp 7162 89
imp 7159 7163
all 7164
* 561 512
s 7166
spec 249 7167 952
spec 7165 7026 7168
spec 7152 4676 7169
* 7167 17
= 7171 7026
spec 7140 17 952
mp 7172 7173 952
intro 7174
mp 7142 7170 7175
subst 7125 7126 7027 7135 7176
subst 7117 127 1 7118 7177
mp 7064 952 7178
intro 7179
mp 7059 7110 7180
intro 7181
dne 7182
subst 7025 7027 7031 7057 7183
intro 7184
gen 7185
mp 7017 7020 7186
intro 7187
mp 7007 952 7188
intro 7189
gen 7190
mp 6904 952 7191
intro 7192
dne 7193
mp 6991 952 7194
intro 7195
gen 7196
mp 6907 6976 7197
intro 7198
dne 7199
mp 6900 952 7200
intro 7201
gen 7202
mp 6823 6885 7203
intro 7204
dne 7205
intro 7206
intro 7207
gen 7208
mp 6838 6881 7209
mp 6826 6830 7210
intro 7211
intro 7212
gen 7213
gen 7214
mp 443 6819 7215
intro 7216
s 148
* 17 7218
+ 7219 5
* 112 7220
s 7221
= 7222 1
* 17 17
* 5 7224
* 1 7225
* 1 17
+ 7227 5908
+ 7226 7228
+ 51 7229
s 348
* 7231 7218
= 1 7232
= 7232 1
+ 51 5908
+ 51 7227
* 7235 7236
+ 51 5886
+ 51 5884
* 7238 7239
= 7240 1
+ 7226 5908
+ 7236 7242
* 5 5889
+ 7244 5886
+ 7239 7245
= 7246 1
+ 7227 7242
+ 51 7248
+ 5884 7245
+ 51 7250
= 7251 216
+ 7244 1
+ 5884 7253
+ 5884 1
+ 7244 7255
= 7254 7256
+ 5909 8
+ 5909 1
+ 5 7259
= 7258 7260
all 7261
spec 34 7227 952
spec 7262 7226 7263
spec 7257 5908 7264
refl 7249
law 7266
subst 7252 7248 7229 7265 7267
+ 7239 1
+ 51 7255
= 7269 7270
+ 5414 1
= 7272 6724
all 7273
spec 23 51 952
spec 7274 7227 7275
spec 7271 7242 7276
subst 7247 7249 7230 7268 7277
* 51 7236
* 5908 7236
+ 7279 7280
* 51 7239
* 5886 7239
+ 7282 7283
= 7284 1
+ 7236 7280
+ 7239 7283
= 7287 7269
= 7283 1
+ 5908 7226
+ 5886 1
+ 1 5886
= 7291 7292
spec 15 5908 952
spec 7293 7226 7294
* 5908 7227
+ 6205 7296
* 5886 51
* 5886 5884
+ 7298 7299
= 7300 1
+ 5908 7296
+ 5886 7299
= 7303 7291
= 7299 1
* 1 7224
* 5 7306
* 5 5888
* 17 7308
= 7309 1
* 64 7224
spec 6214 7224 6215
* 59 7224
* 69 5888
* 1 5888
= 7314 7315
= 70 7227
spec 66 5 952
spec 7317 1 7318
refl 7313
law 7320
subst 7316 59 64 7319 7321
= 1 7314
* 148 1
* 112 59
= 7324 7325
all 7326
spec 86 5 952
spec 7327 1 7328
spec 84 7224 7329
subst 7323 7313 7307 7330 7321
subst 7310 7313 7311 7322 7331
subst 7310 7311 7226 7312 7332
* 17 7227
* 5 7334
* 112 5884
* 17 7336
= 7337 70
= 7336 1
* 7227 17
* 5884 1
* 5 238
= 7341 7342
spec 85 17 5752
spec 7343 17 7344
* 70 17
* 148 112
= 7347 6381
= 238 6381
spec 66 17 952
spec 7349 1 7350
refl 7346
law 7352
subst 7348 70 7227 7351 7353
= 1 7347
spec 6144 1 6145
spec 7326 17 7356
subst 7355 7346 7334 7357 7353
subst 7339 7346 7340 7354 7358
subst 7339 7340 7306 7345 7359
refl 7335
law 7361
subst 7338 7334 7306 7360 7362
* 17 238
= 6232 7364
spec 7327 17 7328
spec 7365 7227 7366
subst 7305 7335 7307 7363 7367
subst 7305 7307 7226 7333 7368
refl 7302
law 7370
subst 7304 7296 7226 7369 7371
+ 1 7299
= 7300 7373
spec 53 5908 952
refl 7297
law 7376
subst 7374 6205 5908 7375 7377
subst 7301 7302 7290 7372 7378
* 5886 216
+ 7298 6232
= 7380 7381
* 5911 8
* 5911 5
+ 7384 6138
= 7383 7385
all 7386
spec 74 5908 952
spec 7387 51 7388
spec 7382 7227 7389
subst 7289 7297 7290 7379 7390
subst 7289 7290 7242 7295 7391
refl 7286
law 7393
subst 7288 7280 7242 7392 7394
+ 1 7283
= 7284 7396
= 7282 1
* 51 51
* 51 7227
+ 7399 7400
* 51 5884
+ 7399 7402
= 7403 1
+ 51 7400
+ 51 7402
= 7406 216
spec 56 7227 952
refl 7405
law 7409
subst 7407 7400 7227 7408 7410
+ 1 7402
= 7403 7412
spec 56 51 952
refl 7401
law 7415
subst 7413 7399 51 7414 7416
subst 7404 7405 7236 7411 7417
* 51 216
+ 7399 55
= 7419 7420
spec 6693 51 6694
spec 7421 7227 7422
subst 7398 7401 7236 7418 7423
refl 7281
law 7425
subst 7397 7279 7236 7424 7426
subst 7285 7286 7243 7395 7427
* 7238 1
+ 55 6232
= 7429 7430
spec 5418 5908 5419
spec 7431 7236 7432
subst 7241 7281 7243 7428 7433
subst 7241 7243 7230 7278 7434
* 7235 402
* 7238 7218
= 7437 7429
= 7218 1
+ 7227 51
+ 1 5884
= 7255 7441
spec 15 7227 952
spec 7442 51 7443
s 7227
+ 5884 51
= 1 7446
= 7446 1
+ 7227 0
s 7449
+ 5884 0
s 7451
= 7452 193
add0 7227
law 7454
refl 7450
law 7456
subst 7453 7449 7227 7455 7457
addS 7227 0
law 7459
subst 7448 7450 7445 7458 7460
refl 7440
law 7462
subst 7447 7440 7445 7461 7463
= 7218 193
refl 402
law 7466
subst 7465 70 7227 7351 7467
subst 7439 7445 7440 7464 7468
subst 7439 7440 7236 7444 7469
refl 7436
law 7471
subst 7438 402 7236 7470 7472
* 1 7218
= 7232 7474
= 7231 1
+ 5908 51
spec 7293 51 7294
s 5908
+ 5886 51
= 1 7480
= 7480 1
+ 5908 0
s 7483
+ 5886 0
s 7485
= 7486 193
add0 5908
law 7488
refl 7484
law 7490
subst 7487 7483 5908 7489 7491
addS 5908 0
law 7493
subst 7482 7484 7479 7492 7494
refl 7477
law 7496
subst 7481 7477 7479 7495 7497
= 7231 193
spec 7349 5 7350
refl 407
law 7501
subst 7499 69 5908 7500 7502
subst 7476 7479 7477 7498 7503
subst 7476 7477 7235 7478 7504
refl 408
law 7506
subst 7475 407 7235 7505 7507
subst 7234 7436 7237 7473 7508
subst 7234 7237 7230 7435 7509
subst 7233 408 7230 7510 7507
+ 7229 51
+ 5884 5886
+ 7244 7513
+ 7514 51
= 7515 1
+ 51 7228
+ 7226 7517
+ 7244 216
+ 51 7253
= 7519 7520
* 17 5914
+ 7522 8
+ 7522 1
+ 5 7524
= 7523 7525
all 7526
spec 34 7226 952
spec 7527 51 7528
spec 7521 7228 7529
+ 7228 51
+ 7226 7531
+ 7513 51
+ 7244 7533
= 7534 7253
= 7533 1
+ 7227 7235
+ 5884 216
= 7538 7270
spec 7262 51 7263
spec 7539 5908 7540
+ 7227 7477
+ 5884 7480
= 7543 7255
refl 7542
law 7545
subst 7544 7477 7235 7478 7546
+ 7513 1
+ 5884 7291
= 7548 7549
+ 5909 5
+ 7551 1
= 7552 7258
all 7553
spec 23 7227 952
spec 7554 5908 7555
spec 7550 51 7556
subst 7536 7542 7537 7547 7557
subst 7536 7537 7517 7541 7558
refl 7532
law 7560
subst 7535 7531 7517 7559 7561
+ 7514 1
+ 7244 7548
= 7563 7564
+ 7522 5
+ 7566 1
= 7567 7523
all 7568
spec 23 7226 952
spec 7569 7228 7570
spec 7565 51 7571
subst 7516 7532 7518 7562 7572
subst 7516 7518 7230 7530 7573
s 7229
= 1 7515
+ 7229 0
s 7577
+ 7514 0
s 7579
= 7580 193
add0 7229
law 7582
refl 7578
law 7584
subst 7581 7577 7229 7583 7585
addS 7229 0
law 7587
subst 7516 7578 7575 7586 7588
refl 7512
law 7590
subst 7576 7512 7575 7589 7591
= 7222 193
= 7221 1
* 1 5908
+ 7595 5
+ 1 7596
* 17 7597
* 5 5886
+ 7599 17
+ 5 7600
* 112 7601
= 7602 1
* 17 7596
+ 70 7604
* 112 7600
+ 148 7606
= 7607 1
+ 7227 7604
+ 5884 7606
= 7610 7255
= 7606 1
* 17 7595
+ 7613 69
* 112 7599
+ 7615 348
= 7616 1
+ 7226 69
+ 7244 348
= 7619 7253
refl 7618
law 7621
subst 7620 69 5908 7500 7622
+ 1 348
= 7616 7624
= 7615 1
* 17 5908
* 1 7627
* 5 6581
= 7629 59
= 6581 1
* 5908 17
spec 7365 17 7366
* 69 17
= 6587 6381
refl 7634
law 7636
subst 7635 69 5908 7500 7637
= 1 6587
* 348 1
* 112 70
= 7640 7641
spec 6144 5 6145
spec 7642 17 7643
subst 7639 7634 7627 7644 7637
subst 7631 7634 7632 7638 7645
subst 7631 7632 7225 7633 7646
refl 7628
law 7648
subst 7630 7627 7225 7647 7649
* 7227 5908
spec 7343 5908 7344
* 70 5908
* 148 5886
= 7654 5887
refl 7653
law 7656
subst 7655 70 7227 7351 7657
= 1 7654
spec 7326 5908 7356
subst 7659 7653 7613 7660 7657
subst 7626 7653 7651 7658 7661
subst 7626 7651 7628 7652 7662
subst 7626 7628 7226 7650 7663
refl 7614
law 7665
subst 7625 7613 7226 7664 7666
subst 7617 7618 7242 7623 7667
+ 7599 1
* 112 7669
+ 7615 238
= 7670 7671
spec 6111 7595 6112
spec 7672 5 7673
subst 7612 7614 7242 7668 7674
refl 7609
law 7676
subst 7611 7604 7242 7675 7677
+ 1 7606
= 7607 7679
refl 7605
law 7681
subst 7680 70 7227 7351 7682
subst 7608 7609 7248 7678 7683
spec 6111 1 6112
spec 5265 7596 7685
subst 7603 7605 7248 7684 7686
subst 7603 7248 7229 7265 7687
= 7221 238
= 7220 1
+ 7596 1
+ 7600 5
= 7692 1
+ 7595 13
+ 7599 8
+ 5 7669
= 7695 7696
* 17 5911
+ 7698 8
+ 7698 1
+ 5 7700
= 7699 7701
all 7702
spec 34 7595 952
spec 7703 1 7704
spec 7697 5 7705
+ 7595 8
+ 7599 18
= 7708 7669
refl 7707
law 7710
subst 7709 8 13 5460 7711
+ 7600 1
+ 7599 25
= 7713 7714
+ 7698 5
+ 7716 1
= 7717 7699
all 7718
spec 23 7595 952
spec 7719 5 7720
spec 7715 1 7721
subst 7693 7707 7694 7712 7722
subst 7693 7694 7597 7706 7723
= 7220 13
= 7219 1
* 5 7236
* 17 7239
= 7728 1
+ 5 7595
spec 4590 7595 4591
* 5 7227
+ 5249 7732
* 17 5884
+ 5252 7734
= 7735 1
+ 5 7732
+ 17 7734
= 7738 25
= 7734 1
* 64 17
spec 6214 17 6215
* 59 17
* 69 112
= 7744 6381
refl 7743
law 7746
subst 7745 59 64 7319 7747
= 1 7744
spec 84 17 7329
subst 7749 7743 7732 7750 7747
subst 7740 7743 7741 7748 7751
subst 7740 7741 7595 7742 7752
refl 7737
law 7754
subst 7739 7732 7595 7753 7755
+ 1 7734
= 7735 7757
refl 7733
law 7759
subst 7758 5249 5 5275 7760
subst 7736 7737 7730 7756 7761
spec 5282 7227 5283
subst 7729 7733 7730 7762 7763
subst 7729 7730 7596 7731 7764
= 7219 70
refl 403
law 7767
subst 7766 402 7236 7470 7768
subst 7726 7727 7596 7765 7769
refl 404
law 7771
subst 7725 403 7596 7770 7772
subst 7690 7691 7597 7724 7773
refl 405
law 7775
subst 7689 404 7597 7774 7776
subst 7594 7598 7229 7688 7777
refl 406
law 7779
subst 7593 405 7229 7778 7780
subst 7223 7575 7512 7592 7781
subst 7223 7512 7230 7574 7782
subst 7223 7230 408 7511 7783
gen 7784
gen 7785
gen 7786
mp 412 7217 7787
intro 7788
* 766 5
* 7167 1
s 7791
= 7790 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
= 58 364
imp 7800 89
all 7801
spec 3345 193 952
spec 220 1 952
mp 220 7803 7804
= 113 127
imp 7806 89
all 7807
imp 7808 89
imp 635 186
imp 807 7810
spec 6867 17 6868
spec 7811 112 7812
+ 193 5
= 7814 17
spec 421 5 952
+ 6 17
= 7817 1
+ 51 13
+ 168 5
= 1 7820
= 7820 1
+ 51 17
+ 7823 5
= 7824 1
+ 51 18
= 7826 216
refl 6724
law 7828
subst 7827 8 13 5460 7829
+ 7823 1
+ 51 25
= 7831 7832
spec 7274 5 7275
spec 7833 1 7834
subst 7825 6724 7819 7830 7835
= 7820 13
= 168 1
+ 5 51
spec 4590 51 4591
+ 17 51
= 1 7841
= 7841 1
+ 5 0
s 7844
+ 17 0
s 7846
= 7847 193
add0 5
law 7849
refl 7845
law 7851
subst 7848 7844 5 7850 7852
addS 5 0
law 7854
subst 7843 7845 6 7853 7855
refl 7839
law 7857
subst 7842 7839 6 7856 7858
subst 7838 7839 5414 7840 7859
refl 7
law 7861
subst 7837 6 5414 7860 7862
subst 7822 7272 7819 7836 7863
subst 7821 7 7819 7864 7862
+ 216 5
spec 7274 1 7275
spec 7273 5 7867
= 7817 42
= 6 1
+ 1 51
spec 15 1 952
spec 14 51 7872
= 1 7839
= 7839 1
+ 1 0
s 7876
= 7845 193
add0 1
law 7879
refl 7877
law 7881
subst 7878 7876 1 7880 7882
addS 1 0
law 7884
subst 7875 7877 193 7883 7885
refl 7871
law 7887
subst 7874 7871 193 7886 7888
subst 7870 7871 216 7873 7889
refl 7814
law 7891
subst 7869 193 216 7890 7892
subst 7818 7866 7819 7868 7893
subst 7818 7819 7 7865 7894
subst 7818 7 17 952 7895
mp 7815 7816 7896
intro 7897
mp 423 7813 7898
mp 7809 7899 952
mp 4612 7805 7900
* 2036 5
s 7138
= 7902 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
* 766 1
* 765 765
* 765 7912
s 7913
= 7911 7914
imp 7915 89
all 7916
= 216 765
imp 7918 89
all 7919
imp 7920 89
spec 346 380 952
= 216 568
imp 7923 89
all 7924
imp 7925 89
imp 229 7926
imp 4773 7927
spec 236 168 952
spec 7928 364 7929
mp 4769 7930 4804
mp 3392 7931 952
mp 7921 7922 7932
* 2251 5
s 7121
= 7934 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
* 561 17
* 561 2035
* 7943 7944
+ 7945 5
* 2036 7946
= 7947 7903
imp 7948 89
all 7949
imp 7950 89
* 283 5
* 283 765
* 7952 7953
+ 7954 1
spec 7940 7955 952
* 766 7955
* 7167 7954
s 7958
= 7957 7959
spec 7949 7954 952
= 7947 1
* 766 7954
+ 7963 7911
* 2036 7945
+ 7965 7902
= 7966 1
+ 7963 7914
* 2035 2035
* 2035 7969
s 7970
+ 7965 7971
= 7972 1
* 513 7954
s 7974
+ 7963 7975
* 860 7945
s 7977
+ 7965 7978
= 7979 1
+ 766 513
* 7981 7954
s 7982
+ 2036 860
* 7984 7945
s 7985
* 1 7945
s 7987
= 7986 7988
= 1 7137
= 7137 1
+ 283 168
* 7992 512
s 7993
+ 561 283
* 7995 519
s 7996
= 7997 1
+ 765 513
s 7999
= 1 7984
+ 2036 1
+ 2035 1
s 8003
= 8002 8004
spec 11 765 952
spec 8005 513 8006
refl 7981
law 8008
subst 8001 7981 8000 8007 8009
= 7997 193
* 7995 1
+ 571 288
= 8012 8013
+ 563 5
* 8015 1
+ 4033 59
= 8016 8017
all 8018
spec 80 283 952
spec 8019 168 8020
spec 8014 512 8021
refl 7994
law 8023
subst 8011 7993 7999 8022 8024
subst 7998 8000 7981 8010 8025
* 1 519
s 8027
= 7137 8028
+ 283 17
s 8030
= 1 7995
addS 283 17
law 8033
refl 7992
law 8035
subst 8032 7992 8031 8034 8036
= 563 193
+ 561 112
= 1 8039
refl 8030
law 8041
subst 8040 8030 127 952 8042
refl 561
law 8044
subst 8038 127 8030 8043 8045
subst 5426 8031 7992 8037 8046
refl 7167
law 8048
subst 8029 561 7992 8047 8049
subst 7991 7994 7981 8026 8050
subst 7990 7167 7981 8051 8049
refl 7983
law 8053
subst 7989 7981 7167 8052 8054
+ 7963 7974
s 8056
+ 7965 7977
s 8058
= 8059 193
= 1 7985
* 7984 1
* 2036 1
* 860 1
+ 8063 8064
= 8062 8065
+ 2251 5
* 8067 1
* 2251 1
+ 8069 59
= 8068 8070
all 8071
spec 80 766 952
spec 8072 513 8073
spec 8066 7954 8074
refl 7982
law 8076
subst 8061 7982 8056 8075 8077
refl 8057
law 8079
subst 8060 8056 7982 8078 8080
addS 7963 7974
law 8082
subst 7980 8057 7983 8081 8083
subst 7980 7983 7959 8055 8084
+ 7965 193
= 7972 8086
= 1 7977
= 7977 1
* 168 7952
* 512 7953
* 8090 8091
* 519 7944
* 1 8093
= 8094 7970
* 283 7943
= 1 8096
= 8096 1
* 168 5
* 283 8099
* 283 17
* 561 8101
= 8102 571
refl 8100
law 8104
subst 8103 8099 512 952 8105
+ 7599 5884
+ 5908 8107
+ 5 8108
= 1 8102
= 8102 1
+ 5 5908
* 2404 8112
* 5396 5891
= 8114 1
+ 8112 8107
+ 5891 1
+ 17 7291
= 8117 8118
spec 5155 5908 5156
spec 8119 8107 8120
* 51 8112
* 112 8112
+ 8122 8123
* 51 5891
* 127 5891
+ 8125 8126
= 8127 1
+ 8112 8123
+ 5891 8126
= 8130 8117
= 8126 1
+ 5884 7599
+ 1 5909
= 7259 8134
spec 15 5884 952
spec 8135 7599 8136
* 112 5908
+ 148 8138
* 127 5886
+ 146 8140
= 8141 1
+ 5884 8138
+ 5909 8140
= 8144 7259
= 8140 1
* 5 348
* 17 5879
= 8148 70
refl 8147
law 8150
subst 8149 348 5886 6286 8151
* 5884 17
* 5909 1
* 17 5755
= 8154 8155
spec 7327 112 7328
spec 8156 17 8157
* 148 17
* 146 112
= 8160 6381
refl 8159
law 8162
subst 8161 148 5884 6622 8163
= 1 8160
* 146 1
* 127 70
= 8166 8167
spec 6597 5 6598
spec 8168 17 8169
subst 8165 8159 8138 8170 8163
subst 8146 8159 8153 8164 8171
subst 8146 8153 8147 8158 8172
subst 8146 8147 7599 8152 8173
refl 8143
law 8175
subst 8145 8138 7599 8174 8176
+ 1 8140
= 8141 8178
refl 8139
law 8180
subst 8179 148 5884 6622 8181
subst 8142 8143 8133 8177 8182
* 127 25
+ 146 5755
= 8184 8185
* 364 8
+ 5757 5411
= 8187 8188
all 8189
spec 74 112 952
spec 8190 5 8191
spec 8186 5908 8192
subst 8132 8139 8133 8183 8193
subst 8132 8133 8107 8137 8194
refl 8129
law 8196
subst 8131 8123 8107 8195 8197
+ 1 8126
= 8127 8199
= 8125 1
* 51 5908
+ 5717 8202
+ 925 6668
= 8204 1
+ 5 8202
+ 17 6668
= 8207 25
spec 56 5908 952
refl 8206
law 8210
subst 8208 8202 5908 8209 8211
+ 1 6668
= 8204 8213
refl 8203
law 8215
subst 8214 5717 5 6682 8216
subst 8205 8206 8112 8212 8217
spec 6689 5908 6695
subst 8201 8203 8112 8218 8219
refl 8124
law 8221
subst 8200 8122 8112 8220 8222
subst 8128 8129 8116 8198 8223
spec 6790 8112 6791
subst 8115 8124 8116 8224 8225
subst 8115 8116 8109 8121 8226
* 2404 8099
* 5396 8101
= 8229 6788
= 8101 1
* 7823 5
* 2404 17
= 8233 1
+ 5717 69
+ 925 348
= 8236 1
+ 5 69
+ 17 348
= 8239 25
refl 8238
law 8241
subst 8240 69 5908 7500 8242
= 8236 7624
refl 8235
law 8245
subst 8244 5717 5 6682 8246
subst 8237 8238 8112 8243 8247
= 6769 6772
spec 5418 17 5419
spec 8249 5 8250
subst 8234 8235 8112 8248 8251
= 8101 7227
= 283 1
spec 2977 51 2978
= 1 2395
= 2395 1
= 2415 193
add0 17
law 8259
refl 7847
law 8261
subst 8258 7846 17 8260 8262
addS 17 0
law 8264
subst 8257 7847 168 8263 8265
refl 7841
law 8267
subst 8256 7841 168 8266 8268
subst 8254 7841 7823 8255 8269
refl 8099
law 8271
subst 8253 168 7823 8270 8272
subst 8231 8232 8112 8252 8273
refl 8228
law 8275
subst 8230 8099 8112 8274 8276
* 1 8101
= 8102 8278
subst 8279 283 2404 2428 8105
subst 8111 8228 8113 8277 8280
subst 8111 8113 8109 8227 8281
subst 8110 8100 8109 8282 8105
+ 5 5884
* 7823 8284
+ 17 5909
* 2404 8286
= 8287 1
+ 5908 7599
+ 8284 8289
+ 5886 7698
+ 8286 8291
= 8292 1
+ 5884 8289
+ 5 8294
+ 5909 8291
+ 17 8296
= 8297 25
= 8296 1
+ 5908 8133
+ 5909 7698
+ 5886 8301
= 8302 7291
refl 8300
law 8304
subst 8303 8133 8107 8137 8305
+ 5909 7291
+ 5886 7259
= 8307 8308
+ 6024 8
+ 6024 1
+ 5 8311
= 8310 8312
all 8313
spec 34 5884 952
spec 8314 5908 8315
spec 8309 7599 8316
subst 8299 8300 8108 8306 8317
refl 8295
law 8319
subst 8298 8294 8108 8318 8320
+ 8286 1
+ 17 7259
= 8322 8323
spec 5155 5884 5156
spec 8324 8289 8325
subst 8293 8295 8109 8321 8326
* 51 8284
* 17 8284
+ 8328 8329
* 51 8286
* 112 8286
+ 8331 8332
= 8333 1
+ 8284 8329
+ 8286 8332
= 8336 8322
= 8332 1
+ 69 7734
* 112 5909
+ 348 8340
= 8341 1
+ 5908 7734
+ 5886 8340
= 8344 7291
= 8340 1
* 5908 112
spec 7365 112 7366
* 348 127
= 8349 5747
refl 7744
law 8351
subst 8350 69 5908 7500 8352
= 1 8349
spec 7642 112 7643
subst 8354 7744 7734 8355 8352
subst 8346 7744 8347 8353 8356
subst 8346 8347 7599 8348 8357
refl 8343
law 8359
subst 8345 7734 7599 8358 8360
+ 1 8340
= 8341 8362
refl 8339
law 8364
subst 8363 69 5908 7500 8365
subst 8342 8343 8289 8361 8366
* 112 25
+ 348 238
= 8368 8369
spec 6111 5 6112
spec 8370 5884 8371
subst 8338 8339 8289 8367 8372
refl 8335
law 8374
subst 8337 8329 8289 8373 8375
+ 1 8332
= 8333 8377
= 8331 1
+ 5717 7402
* 51 5909
+ 925 8381
= 8382 1
+ 5 7402
+ 17 8381
= 8385 25
spec 56 5884 952
refl 8384
law 8388
subst 8386 7402 5884 8387 8389
+ 1 8381
= 8382 8391
refl 8380
law 8393
subst 8392 5717 5 6682 8394
subst 8383 8384 8284 8390 8395
spec 6689 5884 6695
subst 8379 8380 8284 8396 8397
refl 8330
law 8399
subst 8378 8328 8284 8398 8400
subst 8334 8335 8290 8376 8401
spec 8249 8284 8250
subst 8288 8330 8290 8402 8403
subst 8288 8290 8109 8327 8404
* 7823 7952
* 2404 7943
= 8407 6769
= 7943 1
* 2404 5
* 5396 17
= 8411 1
+ 5717 148
+ 925 146
= 8414 1
+ 5 148
+ 17 146
= 8417 25
refl 8416
law 8419
subst 8418 148 5884 6622 8420
+ 1 146
= 8414 8422
refl 8413
law 8424
subst 8423 5717 5 6682 8425
subst 8415 8416 8284 8421 8426
spec 6790 5 6791
subst 8412 8413 8284 8427 8428
= 7943 7227
refl 7952
law 8431
subst 8430 283 2404 2428 8432
subst 8409 8410 8284 8429 8433
refl 8406
law 8435
subst 8408 7952 8284 8434 8436
* 1 7943
= 8096 8438
refl 8090
law 8440
subst 8439 168 7823 8270 8441
subst 8098 8406 8285 8437 8442
subst 8098 8285 8109 8405 8443
subst 8098 8109 8100 8283 8444
subst 8098 8100 765 8106 8445
subst 8097 8090 765 8446 8441
* 2035 1
= 8448 7970
= 1 8093
= 8093 1
* 512 283
* 8452 765
* 519 561
* 8454 2035
* 1 2035
= 8455 8456
* 519 1
= 8458 8027
spec 66 512 952
spec 8459 283 8460
refl 8453
law 8462
subst 8457 8452 765 8461 8463
= 1 8455
* 8454 1
* 519 571
= 8466 8467
* 690 5
* 8469 1
* 690 59
= 8470 8471
all 8472
spec 86 512 952
spec 8473 283 8474
spec 8468 765 8475
subst 8465 8453 8091 8476 8463
subst 8451 8453 7912 8464 8477
refl 8091
law 8479
subst 8450 8091 7912 8478 8480
refl 7913
law 8482
subst 8449 7912 8091 8481 8483
subst 8095 765 8090 8447 8484
* 7943 1
* 860 8486
* 8096 8458
= 8487 8488
* 4879 59
* 690 1
* 568 8491
= 8490 8492
all 8493
* 4029 59
* 2654 70
= 8495 8496
all 8497
all 8498
spec 354 168 952
spec 8499 512 8500
spec 8494 7952 8501
spec 8489 7953 8502
subst 8089 8092 7913 8485 8503
refl 7974
law 8505
subst 8088 7974 7913 8504 8506
refl 7968
law 8508
subst 8087 7913 7974 8507 8509
subst 7973 7976 7959 8085 8510
+ 7965 1
= 7966 8512
refl 7964
law 8514
subst 8513 7911 7914 952 8515
subst 7967 7968 7959 8511 8516
+ 7945 1
* 2036 8518
+ 7965 8063
= 8519 8520
* 2251 8
+ 7934 8069
= 8522 8523
all 8524
spec 74 766 952
spec 8525 7954 8526
spec 8521 1 8527
subst 7962 7964 7959 8517 8528
mp 7960 7961 8529
intro 8530
mp 7951 7956 8531
intro 8532
mp 7942 952 8533
intro 8534
gen 8535
mp 7917 7933 8536
intro 8537
dne 8538
mp 7910 952 8539
intro 8540
gen 8541
mp 7802 7901 8542
intro 8543
dne 8544
mp 7799 952 8545
intro 8546
gen 8547
mp 378 952 8548
intro 8549
dne 8550
intro 8551
intro 8552
intro 8553
intro 8554
gen 8555
gen 8556
gen 8557
gen 8558
mp 401 7789 8559
intro 8560
* 5879 69
= 8562 1
* 112 83
* 112 69
* 127 8565
= 8566 1
* 112 6213
* 146 148
= 1 8569
spec 8168 70 8169
refl 350
law 8572
subst 8570 350 8568 8571 8573
= 8566 5755
= 8565 1
* 17 148
= 1 8577
= 8577 1
= 8577 70
refl 6213
law 8581
subst 8580 70 7227 7351 8582
subst 8579 7732 7595 7753 8583
subst 8578 6213 7595 8584 8582
* 17 64
= 8138 1
* 1 69
= 8147 59
refl 8588
law 8590
subst 8589 69 5908 7500 8591
* 7227 5
spec 7343 5 7344
* 70 5
= 8159 7227
refl 8595
law 8597
subst 8596 70 7227 7351 8598
= 1 8159
spec 7326 5 7356
subst 8600 8595 8586 8601 8598
subst 8587 8595 8593 8599 8602
subst 8587 8593 8588 8594 8603
subst 8587 8588 7595 8592 8604
= 8565 238
refl 83
law 8607
subst 8606 59 64 7319 8608
subst 8576 8586 7595 8605 8609
subst 8576 7595 6213 8585 8610
refl 8564
law 8612
subst 8575 83 6213 8611 8613
subst 8567 8568 350 8574 8614
spec 6596 59 6599
subst 8563 8564 350 8615 8616
gen 8617
gen 8618
gen 8619
gen 8620
mp 355 8561 8621
intro 8622
spec 337 1 952
mp 229 8624 952
* 168 1
* 17 7224
s 8627
= 8626 8628
imp 8629 89
all 8630
imp 8631 89
s 59
* 6 8633
= 8634 341
spec 8630 8633 952
s 64
* 193 8637
* 1 1
* 1 8639
s 8640
= 8638 8641
subst 3628 5 193 952 3630
s 6
* 6 5
s 8645
* 8644 8646
= 8647 1
+ 8639 8640
+ 8639 8649
+ 8639 8650
+ 1 8651
+ 1 8652
+ 1 8653
+ 51 8654
+ 51 8655
* 193 193
* 193 8657
s 8658
* 6 6
* 6 8660
s 8661
= 1 8662
= 8662 1
+ 8655 51
+ 339 340
+ 339 8666
+ 339 8667
+ 5 8668
+ 5 8669
+ 5 8670
+ 51 8671
+ 8672 51
= 8673 1
+ 8654 51
+ 51 8675
+ 8671 51
+ 51 8677
= 8678 216
= 8677 1
+ 51 8653
+ 1 8681
spec 6725 8653 6727
+ 8653 51
+ 1 8684
+ 8670 51
+ 5 8686
= 8687 8
= 8686 1
+ 51 8652
+ 1 8690
spec 6725 8652 6727
+ 8652 51
+ 1 8693
+ 8669 51
+ 5 8695
= 8696 8
= 8695 1
+ 51 8651
+ 1 8699
spec 6725 8651 6727
+ 8651 51
+ 1 8702
+ 8668 51
+ 5 8704
= 8705 8
= 8704 1
+ 51 8650
+ 8639 8708
+ 339 216
+ 339 1
+ 51 8711
= 8710 8712
+ 7224 8
+ 7224 1
+ 5 8715
= 8714 8716
all 8717
spec 34 8639 952
spec 8718 51 8719
spec 8713 8650 8720
+ 8650 51
+ 8639 8722
+ 8667 51
+ 339 8724
= 8725 8711
= 8724 1
+ 51 8649
+ 8639 8728
spec 8713 8649 8720
+ 8649 51
+ 8639 8731
+ 8666 51
+ 339 8733
= 8734 8711
= 8733 1
+ 51 8640
+ 8639 8737
spec 8713 8640 8720
+ 8640 51
+ 8639 8740
+ 340 51
+ 339 8742
= 8743 8711
+ 340 1
+ 1 340
= 8745 8746
spec 15 8640 952
spec 8747 51 8748
refl 8741
law 8750
subst 8744 8740 8737 8749 8751
+ 8666 1
+ 339 8745
= 8753 8754
+ 7224 5
+ 8756 1
= 8757 8714
all 8758
spec 23 8639 952
spec 8759 8640 8760
spec 8755 51 8761
subst 8736 8741 8738 8752 8762
subst 8736 8738 8728 8739 8763
refl 8732
law 8765
subst 8735 8731 8728 8764 8766
+ 8667 1
+ 339 8753
= 8768 8769
spec 8759 8649 8760
spec 8770 51 8771
subst 8727 8732 8729 8767 8772
subst 8727 8729 8708 8730 8773
refl 8723
law 8775
subst 8726 8722 8708 8774 8776
+ 8668 1
+ 339 8768
= 8778 8779
spec 8759 8650 8760
spec 8780 51 8781
subst 8707 8723 8709 8777 8782
subst 8707 8709 8699 8721 8783
refl 8703
law 8785
subst 8706 8702 8699 8784 8786
+ 8669 1
+ 5 8778
= 8788 8789
spec 22 8651 5198
spec 8790 51 8791
subst 8698 8703 8700 8787 8792
subst 8698 8700 8690 8701 8793
refl 8694
law 8795
subst 8697 8693 8690 8794 8796
+ 8670 1
+ 5 8788
= 8798 8799
spec 22 8652 5198
spec 8800 51 8801
subst 8689 8694 8691 8797 8802
subst 8689 8691 8681 8692 8803
refl 8685
law 8805
subst 8688 8684 8681 8804 8806
+ 8671 1
+ 5 8798
= 8808 8809
spec 22 8653 5198
spec 8810 51 8811
subst 8680 8685 8682 8807 8812
subst 8680 8682 8655 8683 8813
refl 8676
law 8815
subst 8679 8675 8655 8814 8816
+ 8672 1
+ 51 8808
= 8818 8819
spec 7274 8654 7275
spec 8820 51 8821
subst 8674 8676 8656 8817 8822
s 8655
= 1 8673
+ 8655 0
s 8826
+ 8672 0
s 8828
= 8829 193
add0 8655
law 8831
refl 8827
law 8833
subst 8830 8826 8655 8832 8834
addS 8655 0
law 8836
subst 8674 8827 8824 8835 8837
refl 8665
law 8839
subst 8825 8665 8824 8838 8840
= 8662 193
= 8661 1
+ 1 8639
+ 1 8844
+ 51 8845
* 216 8846
+ 5 339
+ 5 8848
+ 51 8849
* 5414 8850
= 8851 1
+ 1 8650
+ 8846 8853
+ 5 8667
+ 8850 8855
= 8856 1
+ 8845 8853
+ 51 8858
+ 8849 8855
+ 51 8860
= 8861 216
= 8860 1
+ 8844 8853
+ 1 8864
+ 8848 8855
+ 5 8866
= 8867 8
= 8866 1
+ 8639 8853
+ 1 8870
+ 339 8855
+ 5 8872
= 8873 8
+ 339 8
+ 5 8711
= 8875 8876
spec 8718 1 8719
spec 8877 8650 8878
refl 8871
law 8880
subst 8874 8870 8652 8879 8881
+ 8848 1
= 8883 8876
spec 22 8639 5198
spec 8884 8853 8885
subst 8869 8871 8653 8882 8886
refl 8865
law 8888
subst 8868 8864 8653 8887 8889
+ 8849 1
+ 5 8883
= 8891 8892
spec 22 8844 5198
spec 8893 8853 8894
subst 8863 8865 8654 8890 8895
refl 8859
law 8897
subst 8862 8858 8654 8896 8898
+ 8850 1
+ 51 8891
= 8900 8901
spec 7274 8845 7275
spec 8902 8853 8903
subst 8857 8859 8655 8899 8904
* 51 8846
* 1 8846
+ 8906 8907
* 51 8850
* 5 8850
+ 8909 8910
= 8911 1
+ 8846 8907
+ 8850 8910
= 8914 8900
= 8910 1
* 1 8845
+ 52 8917
* 5 8849
+ 5249 8919
= 8920 1
+ 1 8917
+ 5 8919
= 8923 8
= 8919 1
* 1 8844
+ 8639 8926
* 5 8848
+ 339 8928
= 8929 8711
* 5 8
+ 339 59
= 8931 8932
spec 73 1 5303
spec 8933 8639 8934
refl 8927
law 8936
subst 8930 8926 8649 8935 8937
spec 8933 8844 8934
subst 8925 8927 8650 8938 8939
refl 8922
law 8941
subst 8924 8917 8650 8940 8942
+ 1 8919
= 8920 8944
refl 8918
law 8946
subst 8945 52 1 5311 8947
subst 8921 8922 8853 8943 8948
spec 5318 8845 5319
subst 8916 8918 8853 8949 8950
refl 8913
law 8952
subst 8915 8907 8853 8951 8953
+ 1 8910
= 8911 8955
= 8909 1
* 51 8845
+ 7399 8958
* 51 8849
+ 7399 8960
= 8961 1
+ 51 8958
+ 51 8960
= 8964 216
= 8960 1
* 51 8844
+ 55 8967
* 51 8848
+ 5717 8969
= 8970 1
+ 1 8967
+ 5 8969
= 8973 8
= 8969 1
* 51 8639
+ 55 8976
* 51 339
+ 5717 8978
= 8979 1
+ 1 8976
+ 5 8978
= 8982 8
spec 56 8639 952
refl 8981
law 8985
subst 8983 8976 8639 8984 8986
+ 1 8978
= 8979 8988
refl 8977
law 8990
subst 8989 55 1 5814 8991
subst 8980 8981 8844 8987 8992
spec 6693 1 6694
spec 6692 8639 8994
subst 8975 8977 8844 8993 8995
refl 8972
law 8997
subst 8974 8967 8844 8996 8998
+ 1 8969
= 8970 9000
refl 8968
law 9002
subst 9001 55 1 5814 9003
subst 8971 8972 8845 8999 9004
spec 6692 8844 8994
subst 8966 8968 8845 9005 9006
refl 8963
law 9008
subst 8965 8958 8845 9007 9009
+ 1 8960
= 8961 9011
refl 8959
law 9013
subst 9012 7399 51 7414 9014
subst 8962 8963 8846 9010 9015
spec 7421 8845 7422
subst 8957 8959 8846 9016 9017
refl 8908
law 9019
subst 8956 8906 8846 9018 9020
subst 8912 8913 8854 8954 9021
spec 5418 1 5419
spec 5417 8846 9023
subst 8852 8908 8854 9022 9024
subst 8852 8854 8655 8905 9025
* 216 8657
* 5414 8660
= 9028 5415
= 8660 1
* 216 216
* 5414 5414
= 9032 1
+ 216 8844
spec 7273 8844 7867
* 1 216
+ 7419 9036
* 51 5414
* 5 5414
+ 9038 9039
= 9040 1
+ 216 9036
+ 5414 9039
= 9043 7272
= 9039 1
+ 52 8639
+ 5249 339
+ 1 339
= 9047 9048
refl 9046
law 9050
subst 9049 52 1 5311 9051
spec 5318 1 5319
subst 9045 9046 8844 9052 9053
refl 9042
law 9055
subst 9044 9036 8844 9054 9056
+ 1 9039
= 9040 9058
= 9038 1
+ 7399 5717
= 9061 1
+ 51 55
+ 51 5717
= 9064 216
refl 9063
law 9066
subst 9065 55 1 5814 9067
+ 1 5717
= 9061 9069
refl 7420
law 9071
subst 9070 7399 51 7414 9072
subst 9062 9063 216 9068 9073
spec 7421 1 7422
subst 9060 7420 216 9074 9075
refl 9037
law 9077
subst 9059 7419 216 9076 9078
subst 9041 9042 9034 9057 9079
spec 5417 216 9023
subst 9033 9037 9034 9080 9081
subst 9033 9034 8846 9035 9082
* 216 193
* 5414 6
= 9085 5415
refl 9084
law 9087
subst 9086 193 216 7890 9088
* 1 6
= 8660 9090
refl 8657
law 9092
subst 9091 193 216 7890 9093
subst 9030 9084 9031 9089 9094
subst 9030 9031 8846 9083 9095
refl 9027
law 9097
subst 9029 8657 8846 9096 9098
* 1 8660
= 8661 9100
refl 8658
law 9102
subst 9101 193 216 7890 9103
subst 8843 9027 8847 9099 9104
subst 8843 8847 8655 9026 9105
refl 8659
law 9107
subst 8842 8658 8655 9106 9108
subst 8664 8824 8665 8841 9109
subst 8664 8665 8656 8823 9110
subst 8663 8659 8656 9111 9108
+ 51 216
+ 51 8844
* 9113 9114
+ 51 5414
+ 51 8848
* 9116 9117
= 9118 1
+ 1 8853
+ 51 9120
+ 9114 9121
+ 5 8855
+ 51 9123
+ 9117 9124
= 9125 1
+ 8844 9121
+ 51 9127
+ 8848 9124
+ 51 9129
= 9130 216
= 9129 1
+ 8639 9121
+ 1 9133
+ 339 9124
+ 5 9135
= 9136 8
= 9135 1
+ 8639 9120
+ 51 9139
+ 339 9123
+ 51 9141
= 9142 216
= 9141 1
spec 8877 8853 8878
subst 9144 8871 8653 8882 9145
refl 9140
law 9147
subst 9143 9139 8653 9146 9148
spec 8713 9120 8720
subst 9138 9140 8681 9149 9150
refl 9134
law 9152
subst 9137 9133 8681 9151 9153
spec 8884 9121 8885
subst 9132 9134 8682 9154 9155
subst 9132 8682 8655 8683 9156
refl 9128
law 9158
subst 9131 9127 8655 9157 9159
+ 9117 1
+ 51 8883
= 9161 9162
spec 7274 8844 7275
spec 9163 9121 9164
subst 9126 9128 8656 9160 9165
* 51 9114
* 216 9114
+ 9167 9168
* 51 9117
* 5414 9117
+ 9170 9171
= 9172 1
+ 9114 9168
+ 9117 9171
= 9175 9161
= 9171 1
+ 1 8649
+ 9114 9178
+ 5 8666
+ 9117 9180
= 9181 1
+ 8844 9178
+ 51 9183
+ 8848 9180
+ 51 9185
= 9186 216
= 9185 1
+ 8639 9178
+ 1 9189
+ 339 9180
+ 5 9191
= 9192 8
spec 8877 8649 8878
refl 9190
law 9195
subst 9193 9189 8853 9194 9196
spec 8884 9178 8885
subst 9188 9190 9120 9197 9198
refl 9184
law 9200
subst 9187 9183 9120 9199 9201
spec 9163 9178 9164
subst 9182 9184 9121 9202 9203
* 1 9114
+ 9167 9205
* 5 9117
+ 9170 9207
= 9208 1
+ 9114 9205
+ 9117 9207
= 9211 9161
= 9207 1
+ 52 8926
+ 5249 8928
= 9215 1
+ 1 8926
+ 5 8928
= 9218 8
refl 9217
law 9220
subst 9219 8926 8649 8935 9221
+ 1 8928
= 9215 9223
refl 9214
law 9225
subst 9224 52 1 5311 9226
subst 9216 9217 9178 9222 9227
spec 5318 8844 5319
subst 9213 9214 9178 9228 9229
refl 9210
law 9231
subst 9212 9205 9178 9230 9232
+ 1 9207
= 9208 9234
= 9170 1
+ 7399 8967
+ 7399 8969
= 9238 1
+ 51 8967
+ 51 8969
= 9241 216
refl 9240
law 9243
subst 9242 8967 8844 8996 9244
= 9238 9000
refl 9237
law 9247
subst 9246 7399 51 7414 9248
subst 9239 9240 9114 9245 9249
spec 7421 8844 7422
subst 9236 9237 9114 9250 9251
refl 9206
law 9253
subst 9235 9167 9114 9252 9254
subst 9209 9210 9179 9233 9255
spec 5417 9114 9023
subst 9177 9206 9179 9256 9257
subst 9177 9179 9121 9204 9258
refl 9174
law 9260
subst 9176 9168 9121 9259 9261
+ 1 9171
= 9172 9263
refl 9169
law 9265
subst 9264 9167 9114 9252 9266
subst 9173 9174 9122 9262 9267
* 9116 1
+ 55 5415
= 9269 9270
spec 5418 216 5419
spec 9271 9114 9272
subst 9119 9169 9122 9268 9273
subst 9119 9122 8656 9166 9274
* 193 1
s 9276
* 9113 9277
* 9116 8646
= 9279 9269
= 8646 1
+ 8844 51
+ 8848 51
= 9283 1
+ 51 8639
+ 1 9285
spec 6725 8639 6727
+ 8639 51
+ 1 9288
+ 339 51
+ 5 9290
= 9291 8
= 8711 9048
spec 15 8639 952
spec 9293 51 9294
refl 9289
law 9296
subst 9292 9288 9285 9295 9297
spec 8884 51 8885
subst 9284 9289 9286 9298 9299
subst 9284 9286 9114 9287 9300
s 8844
= 1 9283
+ 8844 0
s 9304
+ 8848 0
s 9306
= 9307 193
add0 8844
law 9309
refl 9305
law 9311
subst 9308 9304 8844 9310 9312
addS 8844 0
law 9314
subst 9284 9305 9302 9313 9315
refl 9282
law 9317
subst 9303 9282 9302 9316 9318
= 8646 193
= 8645 1
* 216 1
* 5414 5
= 9323 1
+ 55 8639
+ 5717 339
= 9326 9048
refl 9325
law 9328
subst 9327 55 1 5814 9329
spec 5417 1 9023
subst 9324 9325 8844 9330 9331
= 8645 64
refl 9276
law 9334
subst 9333 193 216 7890 9335
subst 9321 9322 8844 9332 9336
refl 9277
law 9338
subst 9320 9276 8844 9337 9339
subst 9281 9302 9282 9319 9340
subst 9281 9282 9114 9301 9341
refl 9278
law 9343
subst 9280 9277 9114 9342 9344
* 1 8646
= 8647 9346
s 193
= 8644 1
+ 216 51
+ 5414 51
= 9351 1
+ 51 7871
+ 51 7839
= 9354 216
refl 9353
law 9356
subst 9355 7871 216 7873 9357
spec 7273 51 7867
subst 9352 9353 9113 9358 9359
s 216
= 1 9351
+ 216 0
s 9363
+ 5414 0
s 9365
= 9366 193
add0 216
law 9368
refl 9364
law 9370
subst 9367 9363 216 9369 9371
addS 216 0
law 9373
subst 9352 9364 9361 9372 9374
refl 9350
law 9376
subst 9362 9350 9361 9375 9377
= 8644 193
refl 9348
law 9380
subst 9379 193 216 7890 9381
subst 9349 9361 9350 9378 9382
subst 9349 9350 9113 9360 9383
* 9348 9277
refl 9385
law 9386
subst 9347 9348 9113 9384 9387
subst 8648 9278 9115 9345 9388
subst 8648 9115 8656 9275 9389
subst 8648 8656 8659 9112 9390
subst 8642 193 5 8643 9391
mp 8635 8636 9392
intro 9393
mp 8632 952 9394
intro 9395
gen 9396
mp 196 8625 9397
intro 9398
dne 9399
intro 9400
gen 9401
mp 347 8623 9402
intro 9403
spec 198 1 952
spec 1252 1 1253
mp 229 9406 952
subst 4037 1 0 952 4159
mp 1250 9407 9408
intro 9409
mp 192 9405 9410
intro 9411
gen 9412
mp 338 9404 9413
intro 9414
imp 316 89
all 9416
= 3823 17
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 616 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
* 193 5
spec 300 9428 952
spec 9427 17 9429
imp 624 89
all 9431
imp 9432 89
spec 9431 1 952
imp 3830 624
* 381 1
+ 9436 5
= 9437 512
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 735 9442
imp 9443 89
imp 9444 744
all 9445
= 309 519
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 307 9451
imp 9452 89
= 519 318
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 307 9458
imp 9459 89
imp 9453 9460
all 9461
all 9462
spec 329 112 952
spec 9463 17 9464
spec 9446 5 9465
spec 9435 1 9466
mp 316 9467 952
mp 325 9434 9468
intro 9469
mp 9433 952 9470
intro 9471
gen 9472
mp 9417 9430 9473
intro 9474
dne 9475
gen 9476
gen 9477
gen 9478
mp 336 9415 9479
intro 9480
mp 315 952 3969
intro 9482
dne 9483
mp 307 952 9484
mp 313 952 952
intro 9486
intro 9487
mp 315 952 9488
intro 9489
dne 9490
spec 464 1 952
= 364 1
= 1 3982
subst 9494 309 127 952 3993
subst 9493 309 318 3994 9495
mp 319 9492 9496
intro 9497
mp 466 952 9498
intro 9499
gen 9500
mp 312 9491 9501
intro 9502
dne 9503
mp 322 9485 9504
intro 9505
intro 9506
gen 9507
gen 9508
gen 9509
gen 9510
mp 330 9481 9511
intro 9512
= 289 168
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 287 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 299 9523
all 9524
= 7 168
imp 9526 89
all 9527
imp 9528 89
+ 8626 5
= 9530 0
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 9529 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
ind 299
+ 58 0
= 9542 0
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 220 9547
imp 9548 89
spec 9538 0 952
mp 220 952 7804
* 193 0
+ 9552 0
= 9553 0
spec 9544 0 952
* 6 0
+ 9556 0
= 9557 1
mul0 193
law 9559
add0 9552
law 9561
subst 9558 9552 0 9560 9562
mp 9554 9555 9563
intro 9564
mp 9546 9551 9565
intro 9566
mp 9549 9550 9567
intro 9568
mp 9540 9541 9569
+ 571 5
= 9571 283
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 6889 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
mp 293 952 952
intro 9582
intro 9583
mp 295 952 9584
intro 9585
dne 9586
+ 4033 5
= 9588 561
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 6980 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
= 6 283
imp 9599 89
+ 1983 1
= 9601 561
imp 9602 89
all 9603
imp 9604 89
+ 571 168
= 9606 283
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9605 9611
imp 9612 89
spec 9596 6 952
imp 7838 89
+ 782 1
= 9616 5
imp 9617 89
all 9618
imp 9619 89
imp 9615 9620
imp 1635 9621
spec 210 6 952
spec 9622 283 9623
mp 3198 9624 952
mp 9600 9625 952
mp 9605 952 9626
+ 288 6
= 9628 168
spec 9608 1 952
+ 568 168
= 9631 1
s 289
s 4016
= 9634 193
refl 9633
law 9636
subst 9635 289 17 952 9637
addS 288 5
law 9639
subst 9632 9633 168 9638 9640
mp 9629 9630 9641
intro 9642
mp 9610 9627 9643
intro 9644
mp 9613 9614 9645
intro 9646
mp 9598 952 9647
intro 9648
+ 571 0
= 9650 283
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 4773 9655
imp 9656 89
spec 9596 0 952
spec 220 112 952
mp 4773 952 9659
* 283 193
+ 9661 0
= 9662 168
spec 9652 193 952
+ 4461 0
= 9665 1
+ 288 283
= 4305 1
+ 64 1
+ 64 168
= 9669 9670
= 1 561
= 1 168
refl 6
law 9674
subst 9673 6 283 952 9675
refl 283
law 9677
subst 9672 283 6 9676 9678
+ 58 6
refl 9680
law 9681
subst 9671 6 283 9679 9682
subst 9668 9628 168 9641 9683
mulS 283 1
law 9685
add0 9661
law 9687
subst 9666 9661 9667 9686 9688
subst 9666 9667 168 9684 9689
mp 9663 9664 9690
intro 9691
mp 9654 9660 9692
intro 9693
mp 9657 9658 9694
intro 9695
mp 9598 952 9696
intro 9697
mp 9600 9649 9698
intro 9699
dne 9700
mp 9598 952 9701
intro 9702
gen 9703
mp 292 9587 9704
intro 9705
dne 9706
intro 9707
mp 295 952 4194
intro 9709
dne 9710
mp 287 9708 9711
mp 9581 952 9712
intro 9713
gen 9714
mp 298 952 9715
intro 9716
dne 9717
intro 9718
gen 9719
mp 9525 9570 9720
gen 9721
mp 301 9513 9722
intro 9723
= 8 283
imp 9725 89
all 9726
imp 9727 89
imp 9728 268
imp 229 9729
all 9730
imp 9731 272
imp 9732 89
imp 9733 89
imp 229 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 280 9739
all 9740
imp 1377 268
imp 229 9742
all 9743
imp 9744 200
imp 9745 89
imp 9746 89
imp 229 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
ind 280
= 59 168
imp 9754 89
all 9755
imp 9756 89
imp 1377 9757
imp 229 9758
all 9759
imp 102 89
imp 9760 9761
imp 9762 89
imp 9763 89
imp 220 9764
imp 9765 89
spec 9750 193 952
= 216 0
imp 9768 89
all 9769
imp 9770 89
spec 181 0 952
imp 108 229
imp 225 9773
all 9774
spec 125 51 952
spec 9775 1 9776
spec 9774 0 9777
mp 229 9778 952
mp 1377 9779 952
mp 9771 9772 9780
intro 9781
dne 9782
intro 9783
intro 9784
gen 9785
mp 9760 952 9786
mp 102 9787 3805
intro 9788
mp 9763 9551 9789
intro 9790
mp 9766 9767 9791
intro 9792
mp 9752 9753 9793
= 8 561
imp 9795 89
all 9796
imp 9797 89
imp 9798 268
imp 229 9799
all 9800
imp 635 89
imp 9801 9802
imp 9803 89
imp 9804 89
imp 229 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
* 5 168
= 216 9811
imp 9812 89
all 9813
imp 9814 89
* 17 283
= 59 9816
imp 9817 89
all 9818
imp 9819 89
imp 9728 9820
imp 229 9821
all 9822
= 113 9811
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9823 9828
imp 9829 89
imp 9830 89
imp 9815 9831
imp 9832 89
spec 9808 9090 952
= 216 168
imp 9835 89
all 9836
imp 9837 89
spec 236 1 952
spec 235 6 9839
mp 229 9840 952
spec 220 5 952
mp 9838 9841 9842
mp 9815 952 9843
imp 9673 89
= 70 112
imp 9846 89
all 9847
imp 9848 89
= 70 148
imp 9850 89
all 9851
imp 9852 89
imp 9849 9853
spec 249 1 952
spec 248 5 9855
spec 9854 168 9856
imp 363 416
imp 229 9858
spec 9859 1 952
mp 229 9860 952
spec 251 17 1379
spec 209 168 4564
mp 9728 9863 952
mp 9845 9864 952
mp 287 9862 9865
mp 264 9861 9866
mp 268 9857 9867
mp 9820 952 9868
intro 9869
= 64 9811
spec 9818 5 952
= 7227 9816
subst 4037 1 168 952 4159
* 1 283
= 288 9875
spec 66 168 952
spec 9876 5 9877
subst 9873 168 1 9874 9878
mp 9871 9872 9879
intro 9880
mp 9820 952 9881
intro 9882
mp 9845 9870 9883
intro 9884
dne 9885
intro 9886
intro 9887
gen 9888
mp 9823 952 9889
= 8 9811
imp 9891 89
all 9892
imp 9893 89
spec 2969 1 2970
spec 4723 9090 9895
mp 121 9896 952
spec 259 1 952
spec 258 6 9898
mp 9838 9899 9842
mp 9894 9897 9900
mp 9827 9890 9901
intro 9902
mp 9830 9844 9903
intro 9904
mp 9833 9834 9905
intro 9906
intro 9907
mp 121 952 952
intro 9909
intro 9910
mp 273 952 9911
intro 9912
dne 9913
mp 121 9908 9914
intro 9915
mp 271 952 952
intro 9917
intro 9918
mp 273 952 9919
intro 9920
dne 9921
mp 271 9916 9922
intro 9923
mp 274 952 952
intro 9925
intro 9926
mp 276 952 9927
intro 9928
dne 9929
mp 274 9924 9930
intro 9931
mp 276 952 3164
intro 9933
dne 9934
mp 229 9932 9935
intro 9936
mp 277 9937 952
mp 9810 952 9938
intro 9939
gen 9940
mp 279 952 9941
intro 9942
dne 9943
intro 9944
gen 9945
mp 9741 9794 9946
gen 9947
mp 282 9724 9948
intro 9949
+ 5252 1
= 9951 69
imp 9952 89
all 9953
imp 9954 89
= 25 5252
imp 9956 89
all 9957
imp 9958 89
= 113 6097
imp 9960 89
all 9961
imp 9962 89
+ 6097 1
= 9964 5
imp 9965 89
all 9966
imp 9967 89
imp 9968 121
imp 9963 9969
spec 4724 5249 4725
spec 9970 59 9971
= 5 5249
spec 4571 5249 4572
= 1 5252
refl 5249
law 9976
subst 9975 5249 5 5275 9977
mp 9973 9974 9978
mp 9959 9972 9979
= 9964 148
imp 9981 89
all 9982
imp 9983 89
imp 229 9984
imp 6911 9985
= 147 6108
imp 9987 89
all 9988
imp 9989 89
imp 108 9990
imp 4765 9991
all 9992
* 364 17
+ 9994 1
= 9995 148
imp 9996 89
all 9997
imp 9998 89
imp 108 9999
imp 2471 10000
all 10001
all 10002
spec 157 5 952
spec 10003 5 10004
spec 9993 51 10005
spec 9986 1 10006
mp 1976 10007 1978
mp 229 10008 952
mp 9955 9980 10009
intro 10010
gen 10011
gen 10012
mp 260 9950 10013
intro 10014
+ 7841 1
= 10016 7839
imp 10017 89
all 10018
imp 10019 89
= 5976 18
imp 10021 89
all 10022
imp 10023 89
imp 10024 2466
all 10025
spec 166 5 952
spec 10026 1 10027
spec 164 51 10028
= 169 7839
imp 10030 89
all 10031
imp 10032 89
= 10016 168
imp 10034 89
all 10035
imp 10036 89
+ 2395 1
= 10038 283
imp 10039 89
all 10040
imp 10041 89
= 10038 5
imp 10043 89
all 10044
imp 10045 89
imp 1635 10046
imp 10042 10047
= 2363 17
imp 10049 89
all 10050
imp 10051 89
= 2363 5
imp 10053 89
all 10054
imp 10055 89
imp 108 10056
imp 10052 10057
all 10058
spec 125 7839 952
spec 10059 6 10060
spec 10048 7871 10061
= 7839 6
imp 7843 10046
spec 110 7839 952
spec 10064 6 10065
subst 9673 6 5414 7860 9675
subst 7843 5414 6 10067 7840
mp 10063 10066 10068
mp 10037 10062 10069
= 7 7839
imp 10071 89
all 10072
imp 10073 89
= 665 168
imp 10075 89
all 10076
imp 10077 89
imp 186 1635
imp 10078 10079
spec 3253 193 3254
spec 10080 7871 10081
mp 173 10082 952
= 193 7871
imp 7870 186
spec 110 193 952
spec 10085 7871 10086
subst 7874 7871 216 7873 7888
subst 7870 216 7871 10088 7890
mp 10084 10087 10089
mp 10074 10083 10090
mp 10033 10070 10091
mp 10020 10029 10092
intro 10093
gen 10094
gen 10095
mp 253 10015 10096
intro 10097
= 5755 348
imp 10099 89
all 10100
imp 10101 89
* 112 64
= 10103 69
spec 10100 64 952
* 127 5908
= 10106 1
* 238 5
* 6108 17
= 10109 7227
refl 10108
law 10111
subst 10110 238 17 952 10112
= 1 10109
spec 6597 1 6598
spec 6143 5 10115
subst 10114 10108 10103 10116 10112
subst 10107 10108 69 10113 10117
mp 10104 10105 10118
intro 10119
mp 10102 952 10120
intro 10121
gen 10122
mp 241 952 10123
intro 10124
dne 10125
intro 10126
gen 10127
gen 10128
gen 10129
mp 250 10098 10130
intro 10131
+ 7399 1
= 10133 69
imp 10134 89
all 10135
imp 10136 89
= 216 7399
imp 10138 89
all 10139
imp 10140 89
= 10133 5
imp 10142 89
all 10143
imp 10144 89
imp 10145 229
imp 10141 10146
spec 9775 7399 9776
spec 10147 59 10148
= 51 7399
imp 1293 229
spec 110 51 952
spec 10151 7399 10152
= 1 7399
refl 7399
law 10155
subst 10154 7399 51 7414 10156
mp 10150 10153 10157
mp 10141 10149 10158
= 10133 148
imp 10160 89
all 10161
imp 10162 89
imp 229 10163
imp 493 10164
= 4784 6108
imp 10166 89
all 10167
imp 10168 89
imp 108 10169
imp 359 10170
all 10171
spec 4799 5 4800
spec 10172 51 10173
spec 10165 1 10174
mp 225 10175 952
mp 229 10176 952
mp 10137 10159 10177
intro 10178
intro 10179
gen 10180
gen 10181
mp 237 10132 10182
intro 10183
imp 97 220
spec 175 0 952
spec 10185 1 10186
mp 97 10187 1383
gen 10188
mp 221 10184 10189
intro 10190
spec 3253 1 3254
spec 6866 5 10192
spec 3603 1 3604
mp 108 10194 952
mp 187 10195 952
mp 186 10193 10196
mp 204 10197 952
mp 3235 3236 10198
intro 10199
dne 10200
intro 10201
intro 10202
gen 10203
gen 10204
mp 215 10191 10205
intro 10206
mp 192 9405 952
spec 2070 1 952
+ 561 5
= 10210 1
= 1 133
refl 135
law 10213
subst 10212 135 17 952 10214
subst 5066 17 135 10215 5073
= 10210 128
+ 51 2976
+ 112 193
+ 127 6
= 1 10220
= 10220 1
+ 112 216
+ 127 5414
= 10224 1
+ 51 113
+ 51 2485
= 10227 216
spec 2407 1 2408
refl 10226
law 10230
subst 10228 113 2976 10229 10231
+ 127 216
+ 51 128
= 10233 10234
spec 5659 51 5660
spec 10235 1 10236
subst 10225 10226 10218 10232 10237
= 10220 128
refl 10219
law 10240
subst 10239 193 216 7890 10241
subst 10222 10223 10218 10238 10242
subst 10221 10219 10218 10243 10241
+ 2404 1
+ 5396 5
= 10246 1
+ 5396 1
= 10248 10234
spec 7274 112 7275
spec 10249 1 10250
subst 10247 10226 10218 10232 10251
= 10210 13
refl 665
law 10254
subst 10253 283 2404 2428 10255
subst 10211 10245 10218 10252 10256
subst 10211 10218 10219 10244 10257
subst 10217 193 5 8643 10258
subst 10211 135 17 10216 10259
mp 2031 10209 10260
intro 10261
mp 2072 952 10262
intro 10263
gen 10264
mp 196 10208 10265
intro 10266
dne 10267
mp 2034 952 10268
intro 10269
= 112 1
= 112 113
= 1 2414
refl 7846
law 10274
subst 10273 7846 17 8260 10275
subst 10272 0 1 9408 10276
subst 10271 25 5 952 10277
mp 37 952 10278
intro 10279
dne 10280
mp 2034 952 10281
intro 10282
mp 192 10270 10283
intro 10284
dne 10285
mp 2034 952 10286
intro 10287
gen 10288
mp 107 952 10289
intro 10290
dne 10291
intro 10292
intro 10293
gen 10294
gen 10295
mp 211 10207 10296
intro 10297
= 8 168
imp 10299 89
all 10300
imp 10301 89
imp 822 10302
all 10303
imp 206 10304
all 10305
imp 97 89
imp 10307 1377
all 10308
ind 206
mp 97 952 1383
intro 10311
dne 10312
intro 10313
gen 10314
mp 10309 10310 10315
= 25 283
imp 10317 89
all 10318
imp 10319 89
spec 175 1 952
spec 174 17 10321
imp 9802 363
spec 10323 1 952
= 562 6
imp 10325 89
all 10326
imp 10327 89
imp 635 10328
spec 175 17 952
spec 10329 1 10330
mp 121 10331 952
subst 3250 193 5 8643 10332
mp 2034 952 10333
intro 10334
mp 272 10324 10335
mp 264 10322 10336
subst 9798 193 5 8643 10337
mp 10320 952 10338
intro 10339
gen 10340
mp 196 10208 10341
intro 10342
dne 10343
mp 10302 952 10344
intro 10345
spec 97 6 952
subst 9728 0 1 9408 10347
mp 10302 952 10348
intro 10349
mp 192 10346 10350
intro 10351
dne 10352
intro 10353
gen 10354
intro 10355
gen 10356
mp 10306 10316 10357
mp 207 10298 10358
intro 10359
= 193 0
imp 10361 89
= 6 193
imp 10363 89
all 10364
imp 10365 89
imp 10362 10366
imp 198 10367
all 10368
= 0 0
imp 10370 89
= 0 193
imp 10372 89
all 10373
imp 10374 89
imp 10371 10375
ind 198
refl 0
law 10378
mp 10370 952 10379
intro 10380
dne 10381
intro 10382
mp 10376 10377 10383
= 193 193
spec 10364 1 952
refl 193
law 10387
mp 10385 10386 10388
intro 10389
intro 10390
intro 10391
gen 10392
mp 10369 10384 10393
mp 199 10360 10394
intro 10395
mp 186 10193 952
spec 110 1 952
spec 109 5 10398
subst 3628 5 1 952 3630
mp 4037 10399 10400
mp 204 10397 10401
mp 3235 3236 10402
intro 10403
intro 10404
gen 10405
gen 10406
mp 190 10396 10407
intro 10408
nz 1
law 10410
+ 5 193
= 10412 7844
+ 1 6
= 10414 7876
= 6 0
imp 10415 10416
+ 1 168
= 10418 13
= 168 5
imp 10419 10420
all 10421
spec 46 193 952
spec 10422 0 10423
spec 10417 5 10424
+ 17 6
= 10426 1
= 1 7846
refl 7844
law 10429
subst 10428 7844 5 7850 10430
subst 7822 5 7844 10431 952
+ 17 5414
= 10433 1
+ 17 216
= 10435 7832
spec 5502 51 5503
spec 10436 1 10437
subst 10434 6724 7819 7830 10438
= 10426 25
refl 10412
law 10441
subst 10440 193 216 7890 10442
subst 10427 6723 7819 10439 10443
subst 10427 7819 7 7865 10444
subst 10427 7 7844 10432 10445
mp 10413 10425 10446
mp 10361 10411 10447
mp 89 952 10448
intro 10449
gen 10450
mp 179 952 10451
intro 10452
dne 10453
intro 10454
gen 10455
mp 182 10409 10456
intro 10457
spec 10076 1 952
+ 283 5
= 10460 193
= 1 135
refl 25
law 10463
subst 10462 25 5 952 10464
subst 3628 5 25 10465 3630
= 10460 1
+ 51 42
s 25
= 1 2265
= 2265 1
+ 42 51
+ 5 112
+ 10473 51
= 10474 1
+ 1 7823
spec 6725 17 6727
+ 1 7841
+ 5 2395
= 10479 8
refl 10478
law 10481
subst 10480 7841 7823 8255 10482
+ 10473 1
= 10484 5500
spec 22 17 5198
spec 10485 51 10486
subst 10475 10478 10476 10483 10487
subst 10475 10476 10468 10477 10488
s 42
= 1 10474
+ 42 0
s 10492
+ 10473 0
s 10494
= 10495 193
add0 42
law 10497
refl 10493
law 10499
subst 10496 10492 42 10498 10500
addS 42 0
law 10502
subst 10475 10493 10490 10501 10503
refl 10472
law 10505
subst 10491 10472 10490 10504 10506
= 2265 193
spec 2977 1 2978
refl 10469
law 10510
subst 10508 25 42 10509 10511
subst 10471 10490 10472 10507 10512
subst 10471 10472 10468 10489 10513
subst 10470 10469 10468 10514 10511
+ 2404 5
= 10516 1
+ 51 135
= 10518 216
refl 7832
law 10520
subst 10519 25 42 10509 10521
= 10245 10226
spec 7274 17 7275
spec 10523 1 10524
subst 10517 7832 10468 10522 10525
= 10460 13
refl 169
law 10528
subst 10527 168 7823 8270 10529
subst 10467 7831 10468 10526 10530
subst 10467 10468 10469 10515 10531
subst 10461 25 5 10466 10532
mp 170 10459 10533
intro 10534
mp 10078 952 10535
intro 10536
gen 10537
mp 107 952 10538
intro 10539
dne 10540
intro 10541
gen 10542
gen 10543
mp 176 10458 10544
intro 10545
spec 130 1 952
+ 113 5
= 10548 18
= 5976 113
= 2485 112
imp 10550 10551
= 2624 8
= 2623 5
imp 10553 10554
all 10555
spec 40 113 952
spec 10556 17 10557
spec 10552 5 10558
+ 2485 17
= 10560 1
+ 1 10473
+ 133 5
= 1 10563
= 10563 1
+ 17 127
+ 10566 5
= 10567 1
+ 5 2976
spec 32 112 5518
+ 17 2485
= 10571 25
refl 5500
law 10573
subst 10572 113 2976 10229 10574
+ 10566 1
+ 17 128
= 10576 10577
spec 5155 112 5156
spec 10578 1 10579
subst 10568 5500 10569 10575 10580
subst 10568 10569 10562 10570 10581
= 10563 13
spec 2407 5 2408
refl 159
law 10585
subst 10583 135 10473 10584 10586
subst 10565 10484 10562 10582 10587
subst 10564 159 10562 10588 10586
+ 2976 5
+ 5 127
+ 10591 17
= 10592 1
+ 1 135
+ 5 133
= 10595 8
refl 10594
law 10597
subst 10596 135 10473 10584 10598
+ 10591 1
= 10600 5668
spec 22 112 5198
spec 10601 5 10602
subst 10593 10594 10562 10599 10603
= 10560 42
refl 10548
law 10606
subst 10605 113 2976 10229 10607
subst 10561 10590 10562 10604 10608
subst 10561 10562 159 10589 10609
subst 10561 159 18 952 10610
mp 10549 10559 10611
mp 114 10547 10612
intro 10613
mp 132 952 10614
intro 10615
gen 10616
mp 162 952 10617
intro 10618
dne 10619
intro 10620
gen 10621
gen 10622
gen 10623
mp 167 10546 10624
intro 10625
* 364 112
+ 10627 1
= 10628 146
imp 10629 89
all 10630
imp 10631 89
* 512 127
+ 10633 1
= 10634 10627
imp 10635 89
all 10636
imp 10637 89
+ 5884 5755
+ 10627 10639
= 10640 146
spec 10636 10639 952
+ 5909 64
+ 10633 10643
= 10644 6381
= 1 2483
refl 475
law 10647
subst 10646 475 127 952 10648
subst 3984 127 475 10649 3986
* 2483 5
+ 5909 10651
+ 10633 10652
* 2483 1
= 10653 10654
= 1 2485
refl 113
law 10657
subst 10656 113 17 952 10658
subst 5066 17 113 10659 5073
= 10653 1
+ 5884 6024
+ 5079 10662
+ 64 10663
* 475 113
* 2483 2485
= 1 10666
= 10666 1
+ 5 364
* 10669 2976
+ 17 512
* 10671 10591
= 10672 1
+ 64 5884
+ 5079 6024
+ 10674 10675
+ 5908 5909
* 127 512
+ 5098 10678
+ 10677 10679
= 10680 1
+ 5884 10675
+ 64 10682
+ 5909 10679
+ 5908 10684
= 10685 5927
+ 5909 5125
+ 5098 7259
= 10687 10688
spec 8314 5079 8315
spec 10689 6024 10690
refl 10683
law 10692
subst 10686 10682 10663 10691 10693
+ 10677 1
+ 5908 7259
= 10695 10696
spec 6044 5884 6045
spec 10697 10675 10698
subst 10681 10683 10664 10694 10699
* 5 2976
* 364 2976
+ 10701 10702
* 17 10591
* 512 10591
+ 10704 10705
= 10706 1
+ 10674 10702
+ 10677 10705
= 10709 10695
= 10705 1
+ 5411 10627
+ 5728 10633
= 10713 1
+ 5079 10627
+ 5098 10633
= 10716 5125
spec 5735 112 5736
refl 10715
law 10719
subst 10717 10627 6024 10718 10720
+ 1 10633
= 10713 10722
refl 10712
law 10724
subst 10723 5411 5079 5737 10725
subst 10714 10715 10675 10721 10726
* 512 8
+ 5728 5734
= 10728 10729
* 519 8
* 519 5
+ 10732 8458
= 10731 10733
all 10734
spec 74 364 952
spec 10735 1 10736
spec 10730 112 10737
subst 10711 10712 10675 10727 10738
refl 10708
law 10740
subst 10710 10702 10675 10739 10741
+ 1 10705
= 10706 10743
= 10704 1
+ 59 5884
+ 69 5909
= 10747 8134
refl 10746
law 10749
subst 10748 59 64 7319 10750
spec 5266 1 5267
spec 72 112 10752
subst 10745 10746 10674 10751 10753
refl 10703
law 10755
subst 10744 10701 10674 10754 10756
subst 10707 10708 10676 10742 10757
* 10671 1
+ 70 5734
= 10759 10760
* 135 1
+ 238 59
= 10762 10763
all 10764
spec 80 5 952
spec 10765 364 10766
spec 10761 2976 10767
subst 10673 10703 10676 10758 10768
subst 10673 10676 10664 10700 10769
* 10669 113
* 10671 2485
= 10772 10759
refl 10771
law 10774
subst 10773 113 2976 10229 10775
* 1 2485
= 10666 10777
spec 5358 5 5359
refl 10665
law 10780
subst 10778 475 10669 10779 10781
subst 10668 10771 10670 10776 10782
subst 10668 10670 10664 10770 10783
subst 10667 10665 10664 10784 10781
+ 5079 5884
+ 64 10786
+ 6024 10787
+ 5098 5909
+ 5908 10789
+ 10678 10790
= 10791 1
+ 6024 10786
+ 64 10793
+ 10678 10789
+ 5908 10795
= 10796 5927
= 10795 1
+ 6024 5884
+ 5079 10799
+ 10678 5909
+ 5098 10801
= 10802 5125
+ 10678 1
+ 1 10678
= 10804 10805
spec 15 6024 952
spec 10806 5884 10807
refl 10800
law 10809
subst 10803 10799 10662 10808 10810
+ 10678 5125
+ 5098 10804
= 10812 10813
* 364 519
+ 10815 8
+ 10815 1
+ 5 10817
= 10816 10818
all 10819
spec 34 6024 952
spec 10820 5079 10821
spec 10814 5884 10822
subst 10798 10800 10663 10811 10823
refl 10794
law 10825
subst 10797 10793 10663 10824 10826
+ 10678 5927
+ 5908 10804
= 10828 10829
spec 10820 64 10821
spec 10830 10786 10831
subst 10792 10794 10664 10827 10832
* 475 1
+ 5884 10834
+ 6024 10835
+ 10678 10652
= 10837 10804
= 10652 1
+ 64 5079
+ 5884 10840
+ 5908 5098
+ 5909 10842
= 10843 1
+ 5884 5079
+ 64 10845
+ 5909 5098
+ 5908 10847
= 10848 5927
spec 8135 5079 8136
refl 10846
law 10851
subst 10849 10845 10786 10850 10852
+ 5909 5927
= 10854 10696
spec 8314 64 8315
spec 10855 5079 10856
subst 10844 10846 10787 10853 10857
= 10652 7259
= 10651 1
* 10669 1
* 10671 5
= 10862 1
+ 59 5411
+ 69 5728
= 10865 1
+ 64 5411
+ 5908 5728
= 10868 5927
refl 10867
law 10870
subst 10869 5411 5079 5737 10871
= 10865 5741
refl 10864
law 10874
subst 10873 59 64 7319 10875
subst 10866 10867 10840 10872 10876
spec 10761 1 10767
subst 10863 10864 10840 10877 10878
= 10651 64
refl 10834
law 10881
subst 10880 475 10669 10779 10882
subst 10860 10861 10840 10879 10883
refl 10835
law 10885
subst 10859 10834 10840 10884 10886
subst 10839 10841 10787 10858 10887
refl 10836
law 10889
subst 10838 10835 10787 10888 10890
+ 1 10652
= 10653 10892
+ 10627 10835
refl 10894
law 10895
subst 10893 10627 6024 10718 10896
subst 10661 10836 10788 10891 10897
subst 10661 10788 10664 10833 10898
subst 10661 10664 10665 10785 10899
subst 10655 113 17 10660 10900
subst 10645 475 127 10650 10901
mp 10641 10642 10902
intro 10903
mp 10638 952 10904
intro 10905
gen 10906
mp 116 952 10907
intro 10908
dne 10909
mp 10632 952 10910
intro 10911
gen 10912
mp 131 952 10913
intro 10914
dne 10915
intro 10916
intro 10917
gen 10918
gen 10919
gen 10920
gen 10921
mp 158 10626 10922
intro 10923
+ 364 112
+ 10925 1
= 10926 133
imp 10927 89
all 10928
imp 10929 89
+ 512 127
+ 10931 1
= 10932 10925
imp 10933 89
all 10934
imp 10935 89
+ 10925 8
= 10937 133
spec 10934 8 952
+ 10931 18
= 10940 2976
= 10940 2484
= 10940 1
+ 112 364
+ 5 10944
+ 1 10945
+ 475 113
+ 2483 2485
= 1 10948
= 10948 1
+ 10669 2976
+ 10671 10591
= 10952 1
+ 1 10944
+ 5 10954
spec 32 10944 5518
+ 364 2976
+ 5 10957
+ 512 10591
+ 17 10959
= 10960 25
= 10959 1
+ 1 10925
+ 5 10931
= 10964 8
spec 5358 112 5359
refl 10963
law 10967
subst 10965 10925 10944 10966 10968
+ 512 8
+ 5 2478
= 10970 10971
+ 519 8
+ 5 2493
= 10973 10974
all 10975
spec 34 364 952
spec 10976 1 10977
spec 10972 112 10978
subst 10962 10963 10954 10969 10979
refl 10958
law 10981
subst 10961 10957 10954 10980 10982
+ 10671 1
+ 17 2478
= 10984 10985
spec 5155 364 5156
spec 10986 2976 10987
subst 10953 10958 10955 10983 10988
subst 10953 10955 10946 10956 10989
+ 10669 113
+ 10671 2485
= 10992 10984
refl 10991
law 10994
subst 10993 113 2976 10229 10995
+ 1 2485
= 10948 10997
refl 10947
law 10999
subst 10998 475 10669 10779 11000
subst 10950 10991 10951 10996 11001
subst 10950 10951 10946 10990 11002
subst 10949 10947 10946 11003 11000
+ 10944 13
+ 127 512
+ 11006 5207
= 11007 1
+ 1 10669
+ 112 11009
+ 5 10671
+ 127 11011
= 11012 1
+ 112 10669
+ 1 11014
+ 127 10671
+ 5 11016
= 11017 8
+ 127 25
= 11019 10577
spec 5659 5 5660
spec 11020 364 11021
refl 11015
law 11023
subst 11018 11014 10945 11022 11024
spec 5669 10669 5670
subst 11013 11015 10946 11025 11026
+ 364 13
+ 112 11028
+ 512 5207
+ 127 11030
= 11031 128
= 11030 1
+ 1 475
+ 5 2483
= 11035 8
refl 11034
law 11037
subst 11036 475 10669 10779 11038
spec 10972 5 10978
subst 11033 11034 11009 11039 11040
refl 11029
law 11042
subst 11032 11028 11009 11041 11043
+ 11006 1
+ 127 2478
= 11045 11046
+ 475 1
= 11048 5656
all 11049
spec 23 112 952
spec 11050 364 11051
spec 11047 13 11052
subst 11008 11029 11010 11044 11053
subst 11008 11010 10946 11027 11054
+ 10944 8
+ 11006 18
= 11057 11045
refl 11056
law 11059
subst 11058 8 13 5460 11060
+ 1 18
= 10940 11062
refl 10937
law 11064
subst 11063 10925 10944 10966 11065
subst 10943 11056 11005 11061 11066
subst 10943 11005 10946 11055 11067
subst 10943 10946 10947 11004 11068
subst 10942 113 17 10660 11069
subst 10941 475 127 10650 11070
mp 10938 10939 11071
intro 11072
mp 10936 952 11073
intro 11074
gen 11075
mp 116 952 11076
intro 11077
dne 11078
mp 10930 952 11079
intro 11080
gen 11081
mp 131 952 11082
intro 11083
dne 11084
intro 11085
intro 11086
gen 11087
gen 11088
gen 11089
gen 11090
mp 145 10924 11091
intro 11092
= 5667 17
spec 2469 8 952
+ 364 18
= 11096 1
= 11096 13
= 1 2623
subst 11099 2485 112 952 2777
refl 112
law 11101
subst 7058 112 2485 11100 11102
+ 1 10591
+ 2623 5
= 1 11105
= 11105 1
+ 2973 5
= 11108 1
+ 5 2406
spec 32 127 5518
+ 17 475
= 11112 25
spec 5427 1 5428
refl 5668
law 11115
subst 11113 128 2406 11114 11116
+ 2973 1
+ 17 2467
= 11118 11119
spec 5155 127 5156
spec 11120 1 11121
subst 11109 5668 11110 11117 11122
subst 11109 11110 11104 11111 11123
= 11105 13
spec 5427 5 5428
refl 5976
law 11127
subst 11125 2485 10591 11126 11128
subst 11107 10600 11104 11124 11129
subst 11106 5976 11104 11130 11128
+ 127 13
+ 364 5207
= 11133 1
+ 5 2623
= 11135 8
refl 10997
law 11137
subst 11136 2485 10591 11126 11138
all 10972
spec 34 127 952
spec 11140 1 11141
spec 5658 5 11142
subst 11134 10997 11104 11139 11143
= 11096 2467
refl 5667
law 11146
subst 11145 8 13 5460 11147
subst 11097 11132 11104 11144 11148
subst 11097 11104 5976 11131 11149
subst 11098 2485 112 11103 11150
subst 11097 113 17 10660 11151
mp 11094 11095 11152
intro 11153
mp 2471 952 11154
intro 11155
gen 11156
mp 116 952 11157
intro 11158
dne 11159
mp 2466 952 11160
intro 11161
gen 11162
mp 116 952 11163
intro 11164
dne 11165
intro 11166
intro 11167
gen 11168
gen 11169
gen 11170
mp 126 11093 11171
intro 11172
= 7844 1
spec 106 0 952
= 7846 1
subst 11176 5 1 952 7850
mp 11174 11175 11177
intro 11178
intro 11179
gen 11180
gen 11181
mp 111 11173 11182
intro 11183
= 7871 193
spec 100 51 952
= 1 6
subst 11187 193 216 7890 10388
subst 7875 216 193 11188 7873
mp 11185 11186 11189
intro 11190
gen 11191
mp 103 11184 11192
intro 11193
spec 95 1 952
mp 3 11195 1931
intro 11196
gen 11197
mp 98 11194 11198
intro 11199
= 7876 1
spec 90 0 952
mp 11201 11202 7880
intro 11203
gen 11204
mp 93 11200 11205
intro 11206
* 69 193
* 5 193
* 17 11209
= 11208 11210
imp 84 11211
all 11212
* 59 0
* 1 0
* 5 11215
= 11214 11216
ind 84
* 69 0
= 11219 1
* 5 0
* 17 0
= 11222 70
= 1 11221
mul0 1
law 11225
refl 11215
law 11227
subst 11224 11215 0 11226 11228
refl 11221
law 11230
subst 11223 0 11215 11229 11231
= 1 11222
mul0 5
law 11234
subst 11233 11221 0 11235 11231
subst 1250 11221 11216 11232 11236
mul0 59
law 11238
subst 11220 0 11216 11237 11239
mp 11217 11218 11240
* 348 6
= 11242 1
+ 82 69
* 348 5
+ 11245 348
= 11246 1
+ 83 69
+ 8565 348
= 11249 1
+ 59 5
* 17 11251
+ 69 17
* 112 11253
= 11254 238
* 17 6
= 1 11256
mulS 5 1
law 11258
refl 11209
law 11260
subst 11257 11209 11251 11259 11261
refl 11252
law 11263
subst 11255 11251 11209 11262 11264
= 1 11254
+ 69 1
* 112 11267
+ 8565 238
= 11268 11269
spec 6111 59 6112
spec 11270 5 11271
subst 11266 11252 11248 11272 11264
subst 11250 11252 11210 11265 11273
= 11246 7624
refl 11244
law 11276
subst 11275 82 83 952 11277
subst 11247 11248 11210 11274 11278
mulS 69 1
law 11280
subst 11243 11244 11210 11279 11281
intro 11282
gen 11283
mp 11213 11241 11284
gen 11285
gen 11286
mp 87 11207 11287
intro 11288
* 2106 5
= 11290 1
* 1 18
* 5 2106
= 11293 1
+ 7227 64
+ 5884 5908
= 11296 1
+ 70 64
+ 148 5908
+ 148 1
= 11299 11300
spec 66 1 952
spec 65 5 11302
refl 11298
law 11304
subst 11301 64 59 11303 11305
+ 1 5908
= 11296 11307
spec 65 17 11302
refl 11295
law 11310
subst 11308 7227 70 11309 11311
subst 11297 11298 77 11306 11312
* 5 113
+ 5884 59
= 11314 11315
spec 73 17 5303
spec 11316 5 11317
subst 11294 11295 77 11313 11318
* 2106 1
* 1 2106
= 11320 11321
spec 66 18 952
spec 11322 1 11323
subst 11291 11292 77 11319 11324
gen 11325
gen 11326
gen 11327
mp 81 11289 11328
intro 11329
* 17 10412
* 17 193
+ 69 11332
= 11331 11333
imp 72 11334
all 11335
* 5 7876
+ 59 11221
= 11337 11338
ind 72
* 17 7844
= 11341 1
= 69 1
+ 59 0
+ 69 0
= 11345 11267
refl 11344
law 11347
subst 11346 0 11221 11236 11348
= 1 11345
add0 59
law 11351
subst 11350 11344 59 11352 11348
subst 11343 11344 11338 11349 11353
= 11341 70
refl 11337
law 11356
subst 11355 7876 1 7880 11357
subst 11342 59 11338 11354 11358
mp 11339 11340 11359
* 112 10426
= 11361 1
* 17 9
* 112 780
= 11364 1
+ 68 17
* 112 18
+ 11367 112
= 11368 1
+ 71 17
+ 348 148
+ 11371 112
= 11372 1
+ 70 17
+ 69 11374
+ 148 112
+ 348 11376
+ 348 1
= 11377 11378
* 112 6
= 1 11380
mulS 17 1
law 11382
refl 11332
law 11384
subst 11381 11332 11374 11383 11385
refl 11375
law 11387
subst 11379 11374 11332 11386 11388
+ 11371 1
+ 348 11300
= 11390 11391
+ 5879 5
+ 11393 1
+ 5879 8
= 11394 11395
all 11396
spec 23 69 952
spec 11397 70 11398
spec 11392 17 11399
subst 11373 11375 11333 11389 11400
= 11368 2976
refl 11366
law 11403
subst 11402 68 71 952 11404
subst 11369 11370 11333 11401 11405
mulS 17 8
law 11407
subst 11365 11366 11333 11406 11408
= 11361 238
addS 5 1
law 11411
refl 11331
law 11413
subst 11410 10412 9 11412 11414
subst 11362 11363 11333 11409 11415
intro 11416
gen 11417
mp 11336 11360 11418
gen 11419
gen 11420
mp 75 11330 11421
intro 11422
= 11209 9428
imp 65 11424
all 11425
= 11215 48
ind 65
= 11221 1
* 0 5
= 1 11430
spec 49 1 952
refl 48
law 11433
subst 11431 48 0 11432 11434
subst 11429 0 48 11435 11226
mp 11427 11428 11436
= 11256 1
= 11253 1
+ 64 5
* 6 17
= 1 11441
spec 62 1 952
spec 61 5 11443
refl 9428
law 11445
subst 11442 9428 11440 11444 11446
= 11253 42
refl 11251
law 11449
subst 11448 59 64 952 11450
subst 11439 11440 9428 11447 11451
subst 11438 11251 9428 11452 11259
intro 11453
gen 11454
mp 11426 11437 11455
gen 11456
mp 67 11423 11457
intro 11458
* 6 193
+ 11209 193
= 11460 11461
imp 61 11462
all 11463
+ 11215 0
= 9552 11465
ind 61
= 9556 1
+ 11221 0
= 1 11469
add0 11215
law 11471
refl 11465
law 11473
subst 11470 11465 11215 11472 11474
subst 1250 11215 11465 11475 11229
subst 11468 0 11465 11476 9560
mp 11466 11467 11477
* 168 6
= 11479 1
+ 8099 168
= 11481 1
+ 60 6
+ 69 5
+ 11484 168
= 11485 1
+ 60 5
s 11487
+ 11484 17
s 11489
= 11490 1
+ 11251 1
s 11492
+ 11253 5
s 11494
= 11495 1
+ 11251 193
+ 11253 6
= 11498 10414
refl 11497
law 11500
subst 11499 11251 11209 11262 11501
= 1 11498
addS 11251 1
law 11504
subst 11503 11497 11493 11505 11501
subst 11496 11497 11461 11502 11506
= 11490 193
+ 11484 1
+ 11267 5
= 11509 11510
+ 445 1
+ 11378 5
= 11512 11513
all 11514
spec 29 59 952
spec 11515 1 11516
spec 11511 5 11517
refl 11488
law 11519
subst 11508 11487 11492 11518 11520
subst 11491 11493 11461 11507 11521
addS 60 5
law 11523
subst 11486 11488 11461 11522 11524
= 11481 10418
subst 11526 58 60 952 9682
subst 11482 11483 11461 11525 11527
mulS 6 1
law 11529
subst 11480 9680 11461 11528 11530
intro 11531
gen 11532
mp 11464 11478 11533
gen 11534
mp 63 11459 11535
intro 11536
* 51 193
= 11538 193
imp 56 11539
all 11540
* 51 0
= 11542 0
ind 56
mul0 51
law 11545
mp 11543 11544 11546
* 51 6
= 11548 1
+ 55 51
+ 5717 51
= 11551 1
+ 55 0
s 11553
+ 5717 0
s 11555
= 11556 1
s 55
s 5717
= 11559 193
refl 11558
law 11561
subst 11560 55 1 952 11562
= 11556 193
add0 55
law 11565
refl 11554
law 11567
subst 11564 11553 55 11566 11568
subst 11557 11558 193 11563 11569
addS 55 0
law 11571
subst 11552 11554 193 11570 11572
mulS 51 1
law 11574
subst 11549 11550 193 11573 11575
intro 11576
gen 11577
mp 11541 11547 11578
mp 57 11537 11579
intro 11580
= 5249 1
+ 11215 1
+ 11221 5
= 11584 1
= 11584 13
refl 11583
law 11587
subst 11586 11215 0 11226 11588
subst 11585 2 1 1931 11589
mulS 1 0
law 11591
subst 11582 11583 1 11590 11592
gen 11593
mp 54 11581 11594
intro 11595
* 0 193
= 11597 0
imp 49 11598
all 11599
* 0 0
= 11601 0
ind 49
mul0 0
law 11604
mp 11602 11603 11605
* 0 6
= 11607 1
+ 48 0
+ 11430 0
= 11610 1
add0 48
law 11612
subst 11611 48 0 952 11613
mulS 0 1
law 11615
subst 11608 11609 0 11614 11616
intro 11617
gen 11618
mp 11600 11606 11619
mp 50 11596 11620
intro 11621
= 113 25
imp 11623 4015
= 128 8
= 127 5
imp 11625 11626
all 11627
spec 40 17 952
spec 11628 5 11629
spec 11624 1 11630
= 135 1
= 10473 1
spec 14 5 7872
subst 11633 13 8 11634 952
subst 11632 42 8 11635 10509
mp 36 11631 11636
intro 11637
gen 11638
gen 11639
gen 11640
mp 47 11622 11641
intro 11642
+ 17 193
= 11644 10412
imp 11645 37
imp 38 11646
all 11647
= 7844 7876
imp 11649 104
ind 38
subst 11176 7876 1 7880 952
subst 1702 7844 1 11652 10431
intro 11653
mp 11650 11651 11654
= 10469 9
inj 25 8
law 11657
+ 112 6
= 11659 1
subst 11660 10412 9 11412 952
= 1 11659
addS 17 1
law 11663
refl 11644
law 11665
subst 11662 11644 10469 11664 11666
subst 10471 11644 9 11661 11667
mp 11656 11658 11668
mp 36 952 11669
intro 11670
intro 11671
gen 11672
mp 11648 11655 11673
gen 11674
gen 11675
mp 41 11643 11676
intro 11677
+ 112 18
= 11679 1
+ 2106 5
= 11681 1
+ 5207 1
+ 17 112
+ 11684 1
= 11685 5954
spec 5155 17 5156
spec 11686 1 11687
= 11681 13
spec 2977 5 2978
refl 19
law 11691
subst 11689 18 5207 11690 11692
subst 11682 11683 31 11688 11693
= 1 11681
= 2440 5953
spec 5978 5 5979
spec 11696 1 11697
subst 11695 19 20 11698 11692
subst 11680 19 31 11694 11699
gen 11700
gen 11701
gen 11702
mp 35 11678 11703
intro 11704
+ 17 13
+ 135 17
= 1 11707
spec 5978 1 5979
spec 5154 5 11709
refl 26
law 11711
subst 11708 26 11706 11710 11712
= 11679 113
refl 20
law 11715
subst 11714 8 13 5460 11716
subst 11680 11706 26 11713 11717
subst 11682 20 26 11718 11698
gen 11719
gen 11720
gen 11721
mp 30 11705 11722
intro 11723
+ 18 193
+ 17 10412
= 11725 11726
imp 21 11727
all 11728
+ 8 0
+ 5 7876
= 11730 11731
ind 21
+ 18 0
= 11734 1
= 18 25
= 1 7844
refl 7876
law 11738
subst 11737 7876 1 7880 11739
subst 11736 1 7876 11740 2584
add0 8
law 11742
subst 11735 8 11731 11741 11743
mp 11732 11733 11744
+ 2106 6
= 11746 1
s 19
s 11681
= 11749 1
s 20
s 11679
= 11752 1
+ 17 9
+ 112 780
= 11755 113
= 1 10426
subst 11757 10412 9 11412 10442
refl 11754
law 11759
subst 11756 9 10412 11758 11760
= 1 11755
addS 17 8
law 11763
subst 11762 11754 11751 11764 11760
subst 11753 11754 11726 11761 11765
= 11749 193
refl 11748
law 11768
subst 11767 19 20 952 11769
subst 11750 11751 11726 11766 11770
addS 18 1
law 11772
subst 11747 11748 11726 11771 11773
intro 11774
gen 11775
mp 11729 11745 11776
gen 11777
gen 11778
mp 24 11724 11779
intro 11780
= 10412 7814
imp 14 11782
all 11783
= 7876 2
ind 14
subst 11174 1 2 1934 7880
mp 11785 11786 11787
= 780 1
s 13
= 1 7817
spec 11 1 952
spec 10 5 11792
subst 11791 7814 11790 11793 7892
= 780 193
refl 9
law 11796
subst 11795 8 13 952 11797
subst 11789 11790 7814 11794 11798
subst 10427 9 7814 11799 11412
intro 11800
gen 11801
mp 11784 11788 11802
gen 11803
mp 16 11781 11804
intro 11805
+ 6 193
s 10412
= 11807 11808
imp 10 11809
all 11810
+ 193 0
= 11812 7877
ind 10
+ 6 0
= 11815 1
subst 10363 1 7876 11740 10388
add0 193
law 11818
subst 11816 193 7877 11817 11819
mp 11813 11814 11820
+ 168 6
= 11822 1
s 7
s 7820
= 11825 1
s 9
s 780
= 11828 193
refl 11827
law 11830
subst 11829 9 10412 11758 11831
= 11825 193
refl 11824
law 11834
subst 11833 7 9 952 11835
subst 11826 11827 11808 11832 11836
addS 6 1
law 11838
subst 11823 11824 11808 11837 11839
intro 11840
gen 11841
mp 11811 11821 11842
gen 11843
mp 12 11806 11844
intro 11845
+ 0 193
= 11847 193
imp 3 11848
all 11849
+ 0 0
= 11851 0
ind 3
add0 0
law 11854
mp 11852 11853 11855
+ 0 6
= 11857 1
s 2
= 1464 193
refl 11859
law 11861
subst 11860 2 1 952 11862
addS 0 1
law 11864
subst 11858 11859 193 11863 11865
intro 11866
gen 11867
mp 11850 11856 11868
mp 4 11846 11869"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False))))) → (((n4 = (Nat.succ 0)) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))))))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)))))) → ((n4 = (Nat.succ 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0)))))))))))))))) :=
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
