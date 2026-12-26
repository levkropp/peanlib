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
s 0
v n0
+ 5 6
v n2
= 7 8
imp 9 3
all 10
imp 11 3
s 8
+ 13 6
= 14 0
imp 15 3
all 16
imp 17 3
imp 18 3
= 6 0
s 1
+ 21 6
= 22 8
imp 23 3
all 24
imp 25 3
imp 26 3
imp 20 27
imp 28 3
imp 29 3
imp 30 3
imp 19 31
imp 32 3
imp 12 33
imp 33 12
imp 35 3
imp 34 36
imp 37 3
imp 4 38
all 39
all 40
imp 12 3
imp 42 3
imp 19 43
imp 44 3
imp 29 45
imp 45 29
imp 47 3
imp 46 48
imp 49 3
imp 4 50
all 51
all 52
imp 30 43
imp 54 3
imp 18 55
imp 55 18
imp 57 3
imp 56 58
imp 59 3
imp 4 60
all 61
all 62
imp 19 29
imp 42 64
imp 4 65
all 66
all 67
imp 12 26
all 69
all 70
= 6 1
imp 2 72
imp 73 26
imp 18 74
all 75
all 76
* 0 6
= 78 0
imp 79 3
all 80
imp 81 3
all 82
+ 0 8
= 6 84
v n3
s 86
+ 87 6
= 88 8
imp 89 3
all 90
imp 91 3
s 21
* 93 86
s 94
+ 95 6
= 96 0
imp 97 3
all 98
imp 99 3
imp 92 100
imp 100 92
imp 102 3
imp 101 103
imp 104 3
imp 85 105
all 106
all 107
all 108
= 22 1
imp 110 3
all 111
imp 112 3
imp 113 3
= 22 21
imp 115 3
all 116
imp 117 3
+ 93 6
= 119 93
imp 120 3
all 121
imp 122 3
s 93
= 119 124
imp 125 3
all 126
imp 127 3
s 124
s 129
s 130
s 131
s 132
s 133
s 134
s 135
s 136
s 137
+ 138 6
s 138
s 140
s 141
= 139 142
imp 143 3
all 144
imp 145 3
imp 146 3
imp 128 147
imp 148 3
imp 149 3
imp 123 150
imp 151 3
imp 152 3
imp 118 153
imp 154 3
imp 155 3
imp 114 156
imp 157 3
imp 158 3
imp 109 159
imp 160 3
imp 161 3
imp 83 162
imp 163 3
imp 164 3
imp 77 165
imp 166 3
imp 167 3
imp 71 168
imp 169 3
imp 170 3
imp 68 171
imp 172 3
imp 173 3
imp 63 174
imp 175 3
imp 176 3
imp 53 177
imp 178 3
imp 179 3
imp 41 180
imp 181 3"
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
= 59 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
+ 134 1
= 145 18
imp 146 83
all 147
imp 148 83
imp 149 116
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 83
all 157
imp 158 83
imp 107 159
all 160
all 161
= 7 5
imp 163 83
all 164
imp 165 83
imp 166 83
all 167
= 1 0
imp 169 83
s 1
= 5 171
imp 172 83
all 173
imp 174 83
imp 170 175
all 176
imp 107 83
= 8 17
imp 179 83
all 180
imp 181 83
imp 178 182
all 183
all 184
imp 103 83
= 155 5
imp 187 83
all 188
imp 189 83
imp 186 190
imp 107 191
all 192
all 193
imp 182 103
imp 107 195
all 196
all 197
= 7 17
imp 199 83
all 200
imp 201 83
imp 178 202
all 203
all 204
imp 190 83
imp 206 182
all 207
all 208
= 5 0
imp 210 83
= 1 5
+ 51 1
= 213 17
imp 214 83
all 215
imp 216 83
imp 217 83
imp 212 218
imp 219 83
imp 220 83
imp 221 83
imp 206 222
imp 223 83
imp 202 224
imp 224 202
imp 226 83
imp 225 227
imp 228 83
imp 211 229
all 230
all 231
imp 202 83
imp 233 83
imp 206 234
imp 235 83
imp 220 236
imp 236 220
imp 238 83
imp 237 239
imp 240 83
imp 211 241
all 242
all 243
imp 221 234
imp 245 83
imp 190 246
imp 246 190
imp 248 83
imp 247 249
imp 250 83
imp 211 251
all 252
all 253
imp 206 220
imp 233 255
imp 211 256
all 257
all 258
imp 202 217
all 260
all 261
imp 210 169
imp 263 217
imp 190 264
all 265
all 266
s 126
+ 268 1
= 269 111
imp 270 83
all 271
imp 272 83
s 132
+ 274 1
= 275 134
imp 276 83
all 277
imp 278 83
imp 107 279
imp 273 280
all 281
all 282
all 283
all 284
s 134
+ 286 1
= 287 18
imp 288 83
all 289
imp 290 83
s 111
+ 292 1
= 293 17
imp 294 83
all 295
imp 296 83
imp 291 297
all 298
all 299
all 300
+ 5 17
= 1 302
s 51
* 304 111
s 305
+ 306 1
= 307 5
imp 308 83
all 309
imp 310 83
imp 297 311
imp 311 297
imp 313 83
imp 312 314
imp 315 83
imp 303 316
all 317
all 318
all 319
= 213 0
imp 321 83
all 322
imp 323 83
imp 324 83
= 213 51
imp 326 83
all 327
imp 328 83
+ 304 1
= 330 304
imp 331 83
all 332
imp 333 83
s 304
= 330 335
imp 336 83
all 337
imp 338 83
s 335
s 340
s 341
s 342
s 343
s 344
s 345
s 346
s 347
s 348
+ 349 1
s 349
s 351
s 352
= 350 353
imp 354 83
all 355
imp 356 83
imp 357 83
imp 339 358
imp 359 83
imp 360 83
imp 334 361
imp 362 83
imp 363 83
imp 329 364
imp 365 83
imp 366 83
imp 325 367
imp 368 83
imp 369 83
imp 320 370
imp 371 83
imp 372 83
imp 87 373
imp 374 83
imp 375 83
imp 267 376
imp 377 83
imp 378 83
imp 262 379
imp 380 83
imp 381 83
imp 259 382
imp 383 83
imp 384 83
imp 254 385
imp 386 83
imp 387 83
imp 244 388
imp 389 83
hyp
mp 232 391 391
mp 244 391 391
mp 254 391 391
mp 259 391 391
mp 262 391 391
mp 267 391 391
mp 87 391 391
mp 320 391 391
mp 325 391 391
mp 329 391 391
mp 334 391 391
mp 339 391 391
mp 357 403 391
intro 404
mp 360 402 405
intro 406
mp 363 401 407
intro 408
mp 366 400 409
intro 410
mp 369 399 411
intro 412
mp 372 398 413
intro 414
mp 375 397 415
intro 416
mp 378 396 417
intro 418
mp 381 395 419
intro 420
mp 384 394 421
intro 422
mp 387 393 423
intro 424
mp 390 392 425
intro 426
intro 427
+ 349 335
= 429 353
spec 355 335 391
= 429 1
+ 51 51
+ 51 433
+ 51 434
+ 51 435
+ 51 436
+ 51 437
+ 51 438
+ 51 439
+ 51 440
+ 51 441
+ 51 442
+ 51 443
+ 51 444
+ 51 445
+ 51 446
= 1 353
= 353 1
+ 446 51
= 450 1
+ 445 51
+ 51 452
= 453 213
= 452 1
+ 444 51
+ 51 456
= 457 213
= 456 1
+ 443 51
+ 51 460
= 461 213
= 460 1
+ 442 51
+ 51 464
= 465 213
= 464 1
+ 441 51
+ 51 468
= 469 213
= 468 1
+ 440 51
+ 51 472
= 473 213
= 472 1
+ 439 51
+ 51 476
= 477 213
= 476 1
+ 438 51
+ 51 480
= 481 213
= 480 1
+ 437 51
+ 51 484
= 485 213
= 484 1
+ 436 51
+ 51 488
= 489 213
= 488 1
+ 435 51
+ 51 492
= 493 213
= 492 1
+ 434 51
+ 51 496
= 497 213
= 496 1
+ 433 51
+ 51 500
= 501 213
+ 433 1
+ 51 213
= 503 504
+ 51 5
+ 506 1
+ 51 8
= 507 508
all 509
spec 23 51 391
spec 510 51 511
spec 505 51 512
refl 501
law 514
subst 502 500 434 513 515
+ 434 1
+ 51 503
= 517 518
spec 510 433 511
spec 519 51 520
subst 499 501 435 516 521
refl 497
law 523
subst 498 496 435 522 524
+ 435 1
+ 51 517
= 526 527
spec 510 434 511
spec 528 51 529
subst 495 497 436 525 530
refl 493
law 532
subst 494 492 436 531 533
+ 436 1
+ 51 526
= 535 536
spec 510 435 511
spec 537 51 538
subst 491 493 437 534 539
refl 489
law 541
subst 490 488 437 540 542
+ 437 1
+ 51 535
= 544 545
spec 510 436 511
spec 546 51 547
subst 487 489 438 543 548
refl 485
law 550
subst 486 484 438 549 551
+ 438 1
+ 51 544
= 553 554
spec 510 437 511
spec 555 51 556
subst 483 485 439 552 557
refl 481
law 559
subst 482 480 439 558 560
+ 439 1
+ 51 553
= 562 563
spec 510 438 511
spec 564 51 565
subst 479 481 440 561 566
refl 477
law 568
subst 478 476 440 567 569
+ 440 1
+ 51 562
= 571 572
spec 510 439 511
spec 573 51 574
subst 475 477 441 570 575
refl 473
law 577
subst 474 472 441 576 578
+ 441 1
+ 51 571
= 580 581
spec 510 440 511
spec 582 51 583
subst 471 473 442 579 584
refl 469
law 586
subst 470 468 442 585 587
+ 442 1
+ 51 580
= 589 590
spec 510 441 511
spec 591 51 592
subst 467 469 443 588 593
refl 465
law 595
subst 466 464 443 594 596
+ 443 1
+ 51 589
= 598 599
spec 510 442 511
spec 600 51 601
subst 463 465 444 597 602
refl 461
law 604
subst 462 460 444 603 605
+ 444 1
+ 51 598
= 607 608
spec 510 443 511
spec 609 51 610
subst 459 461 445 606 611
refl 457
law 613
subst 458 456 445 612 614
+ 445 1
+ 51 607
= 616 617
spec 510 444 511
spec 618 51 619
subst 455 457 446 615 620
refl 453
law 622
subst 454 452 446 621 623
+ 446 1
+ 51 616
= 625 626
spec 510 445 511
spec 627 51 628
subst 451 453 447 624 629
s 446
= 1 450
+ 446 0
s 633
= 634 171
add0 446
law 636
refl 634
law 638
subst 635 633 446 637 639
addS 446 0
law 641
subst 451 634 631 640 642
refl 450
law 644
subst 632 450 631 643 645
= 353 171
= 352 1
s 445
= 1 452
+ 445 0
s 651
= 652 171
add0 445
law 654
refl 652
law 656
subst 653 651 445 655 657
addS 445 0
law 659
subst 455 652 649 658 660
refl 452
law 662
subst 650 452 649 661 663
= 352 171
= 351 1
s 444
= 1 456
+ 444 0
s 669
= 670 171
add0 444
law 672
refl 670
law 674
subst 671 669 444 673 675
addS 444 0
law 677
subst 459 670 667 676 678
refl 456
law 680
subst 668 456 667 679 681
= 351 171
= 349 1
s 443
= 1 460
+ 443 0
s 687
= 688 171
add0 443
law 690
refl 688
law 692
subst 689 687 443 691 693
addS 443 0
law 695
subst 463 688 685 694 696
refl 460
law 698
subst 686 460 685 697 699
= 349 171
= 348 1
s 442
= 1 464
+ 442 0
s 705
= 706 171
add0 442
law 708
refl 706
law 710
subst 707 705 442 709 711
addS 442 0
law 713
subst 467 706 703 712 714
refl 464
law 716
subst 704 464 703 715 717
= 348 171
= 347 1
s 441
= 1 468
+ 441 0
s 723
= 724 171
add0 441
law 726
refl 724
law 728
subst 725 723 441 727 729
addS 441 0
law 731
subst 471 724 721 730 732
refl 468
law 734
subst 722 468 721 733 735
= 347 171
= 346 1
s 440
= 1 472
+ 440 0
s 741
= 742 171
add0 440
law 744
refl 742
law 746
subst 743 741 440 745 747
addS 440 0
law 749
subst 475 742 739 748 750
refl 472
law 752
subst 740 472 739 751 753
= 346 171
= 345 1
s 439
= 1 476
+ 439 0
s 759
= 760 171
add0 439
law 762
refl 760
law 764
subst 761 759 439 763 765
addS 439 0
law 767
subst 479 760 757 766 768
refl 476
law 770
subst 758 476 757 769 771
= 345 171
= 344 1
s 438
= 1 480
+ 438 0
s 777
= 778 171
add0 438
law 780
refl 778
law 782
subst 779 777 438 781 783
addS 438 0
law 785
subst 483 778 775 784 786
refl 480
law 788
subst 776 480 775 787 789
= 344 171
= 343 1
s 437
= 1 484
+ 437 0
s 795
= 796 171
add0 437
law 798
refl 796
law 800
subst 797 795 437 799 801
addS 437 0
law 803
subst 487 796 793 802 804
refl 484
law 806
subst 794 484 793 805 807
= 343 171
= 342 1
s 436
= 1 488
+ 436 0
s 813
= 814 171
add0 436
law 816
refl 814
law 818
subst 815 813 436 817 819
addS 436 0
law 821
subst 491 814 811 820 822
refl 488
law 824
subst 812 488 811 823 825
= 342 171
= 341 1
s 435
= 1 492
+ 435 0
s 831
= 832 171
add0 435
law 834
refl 832
law 836
subst 833 831 435 835 837
addS 435 0
law 839
subst 495 832 829 838 840
refl 492
law 842
subst 830 492 829 841 843
= 341 171
= 340 1
s 434
= 1 496
+ 434 0
s 849
= 850 171
add0 434
law 852
refl 850
law 854
subst 851 849 434 853 855
addS 434 0
law 857
subst 499 850 847 856 858
refl 496
law 860
subst 848 496 847 859 861
= 340 171
= 335 1
s 433
= 1 500
= 500 1
+ 433 0
s 868
= 869 171
add0 433
law 871
refl 869
law 873
subst 870 868 433 872 874
addS 433 0
law 876
subst 867 869 865 875 877
refl 500
law 879
subst 866 500 865 878 880
= 335 171
= 1 433
= 433 1
+ 51 0
s 885
= 886 171
add0 51
law 888
refl 886
law 890
subst 887 885 51 889 891
addS 51 0
law 893
subst 884 886 304 892 894
refl 433
law 896
subst 883 433 304 895 897
refl 335
law 899
subst 882 304 433 898 900
subst 864 865 500 881 901
subst 864 500 434 513 902
refl 340
law 904
subst 863 335 434 903 905
subst 846 847 496 862 906
subst 846 496 435 522 907
refl 341
law 909
subst 845 340 435 908 910
subst 828 829 492 844 911
subst 828 492 436 531 912
refl 342
law 914
subst 827 341 436 913 915
subst 810 811 488 826 916
subst 810 488 437 540 917
refl 343
law 919
subst 809 342 437 918 920
subst 792 793 484 808 921
subst 792 484 438 549 922
refl 344
law 924
subst 791 343 438 923 925
subst 774 775 480 790 926
subst 774 480 439 558 927
refl 345
law 929
subst 773 344 439 928 930
subst 756 757 476 772 931
subst 756 476 440 567 932
refl 346
law 934
subst 755 345 440 933 935
subst 738 739 472 754 936
subst 738 472 441 576 937
refl 347
law 939
subst 737 346 441 938 940
subst 720 721 468 736 941
subst 720 468 442 585 942
refl 348
law 944
subst 719 347 442 943 945
subst 702 703 464 718 946
subst 702 464 443 594 947
refl 349
law 949
subst 701 348 443 948 950
subst 684 685 460 700 951
subst 684 460 444 603 952
refl 351
law 954
subst 683 349 444 953 955
subst 666 667 456 682 956
subst 666 456 445 612 957
refl 352
law 959
subst 665 351 445 958 960
subst 648 649 452 664 961
subst 648 452 446 621 962
refl 353
law 964
subst 647 352 446 963 965
subst 449 631 450 646 966
subst 449 450 447 630 967
subst 448 353 447 968 965
+ 444 434
= 970 1
+ 443 434
+ 51 972
= 973 213
= 972 1
+ 442 434
+ 51 976
= 977 213
= 976 1
+ 441 434
+ 51 980
= 981 213
= 980 1
+ 440 434
+ 51 984
= 985 213
= 984 1
+ 439 434
+ 51 988
= 989 213
= 988 1
+ 438 434
+ 51 992
= 993 213
= 992 1
+ 437 434
+ 51 996
= 997 213
= 996 1
+ 436 434
+ 51 1000
= 1001 213
= 1000 1
+ 435 434
+ 51 1004
= 1005 213
= 1004 1
+ 434 434
+ 51 1008
= 1009 213
= 1008 1
+ 433 434
+ 51 1012
= 1013 213
spec 505 434 512
refl 1013
law 1016
subst 1014 1012 436 1015 1017
spec 519 434 520
subst 1011 1013 437 1018 1019
refl 1009
law 1021
subst 1010 1008 437 1020 1022
spec 528 434 529
subst 1007 1009 438 1023 1024
refl 1005
law 1026
subst 1006 1004 438 1025 1027
spec 537 434 538
subst 1003 1005 439 1028 1029
refl 1001
law 1031
subst 1002 1000 439 1030 1032
spec 546 434 547
subst 999 1001 440 1033 1034
refl 997
law 1036
subst 998 996 440 1035 1037
spec 555 434 556
subst 995 997 441 1038 1039
refl 993
law 1041
subst 994 992 441 1040 1042
spec 564 434 565
subst 991 993 442 1043 1044
refl 989
law 1046
subst 990 988 442 1045 1047
spec 573 434 574
subst 987 989 443 1048 1049
refl 985
law 1051
subst 986 984 443 1050 1052
spec 582 434 583
subst 983 985 444 1053 1054
refl 981
law 1056
subst 982 980 444 1055 1057
spec 591 434 592
subst 979 981 445 1058 1059
refl 977
law 1061
subst 978 976 445 1060 1062
spec 600 434 601
subst 975 977 446 1063 1064
refl 973
law 1066
subst 974 972 446 1065 1067
spec 609 434 610
subst 971 973 447 1068 1069
+ 444 335
= 1071 607
refl 1071
law 1073
subst 1072 335 434 903 1074
+ 1 335
= 429 1076
refl 429
law 1078
subst 1077 349 444 953 1079
subst 432 1071 970 1075 1080
subst 432 970 447 1070 1081
subst 432 447 353 969 1082
mp 430 431 1083
intro 1084
mp 357 428 1085
intro 1086
+ 304 51
= 1088 335
spec 337 51 391
= 1088 1
= 1 335
subst 1092 335 434 903 900
+ 1 51
= 1088 1094
refl 1088
law 1096
subst 1095 304 433 898 1097
subst 1091 500 434 513 1098
subst 1091 434 335 1093 1099
mp 1089 1090 1100
intro 1101
mp 339 1087 1102
intro 1103
+ 304 0
= 1105 304
spec 332 0 391
= 1105 1
= 1 304
refl 304
law 1110
subst 1109 304 433 898 1111
+ 1 0
= 1105 1113
refl 1105
law 1115
subst 1114 304 433 898 1116
subst 1108 868 433 872 1117
subst 1108 433 304 1112 1118
mp 1106 1107 1119
intro 1120
mp 334 1104 1121
intro 1122
= 885 51
spec 327 0 391
mp 1124 1125 889
intro 1126
mp 329 1123 1127
intro 1128
spec 167 0 391
mp 325 1129 1130
intro 1131
+ 111 111
s 1133
+ 1134 1
= 1135 5
imp 1136 83
all 1137
imp 1138 83
= 307 1134
imp 1140 83
all 1141
imp 1142 83
* 304 126
s 1144
+ 1145 1
+ 126 126
s 1147
= 1146 1148
imp 1149 83
all 1150
imp 1151 83
+ 1148 1
= 1153 5
imp 1154 83
all 1155
imp 1156 83
= 1146 5
imp 1158 83
all 1159
imp 1160 83
imp 1157 1161
imp 1152 1162
v n5
* 304 1164
s 1165
+ 1166 1
= 1167 17
imp 1168 83
all 1169
imp 1170 83
= 1167 5
imp 1172 83
all 1173
imp 1174 83
imp 107 1175
imp 1171 1176
all 1177
+ 17 17
s 1179
* 304 17
s 1181
spec 124 1182 391
spec 1178 1180 1183
spec 1163 1 1184
= 1182 1180
= 306 1
imp 1187 1161
spec 109 1182 391
spec 1188 1180 1189
+ 51 1179
= 1 1134
= 1134 1
+ 1179 51
+ 1133 51
= 1195 1
+ 51 17
+ 17 1197
+ 111 213
+ 51 112
= 1199 1200
+ 126 8
+ 5 127
= 1202 1203
all 1204
spec 34 17 391
spec 1205 51 1206
spec 1201 17 1207
+ 17 51
+ 17 1209
+ 111 51
+ 111 1211
= 1212 112
+ 1 111
= 112 1214
spec 15 17 391
spec 1215 51 1216
refl 1210
law 1218
subst 1213 1209 1197 1217 1219
+ 1133 1
+ 111 112
= 1221 1222
+ 126 5
+ 1224 1
= 1225 1202
all 1226
spec 23 17 391
spec 1227 17 1228
spec 1223 51 1229
subst 1196 1210 1198 1220 1230
subst 1196 1198 1191 1208 1231
= 1 1195
+ 1179 0
s 1234
+ 1133 0
s 1236
= 1237 171
add0 1179
law 1239
refl 1235
law 1241
subst 1238 1234 1179 1240 1242
addS 1179 0
law 1244
subst 1196 1235 1180 1243 1245
refl 1194
law 1247
subst 1233 1194 1180 1246 1248
subst 1193 1194 1191 1232 1249
refl 1180
law 1251
subst 1192 1180 1191 1250 1252
= 306 171
= 305 1
* 433 17
* 433 111
= 1257 1
* 51 17
+ 1259 1259
* 51 111
+ 1261 1261
= 1262 1
+ 17 1259
+ 111 1261
= 1265 112
spec 56 17 391
refl 1264
law 1268
subst 1266 1259 17 1267 1269
+ 1 1261
= 1262 1271
refl 1260
law 1273
subst 1272 1259 17 1267 1274
subst 1263 1264 1179 1270 1275
* 433 1
+ 55 55
= 1277 1278
* 506 1
+ 55 59
= 1280 1281
all 1282
spec 80 51 391
spec 1283 51 1284
spec 1279 17 1285
subst 1258 1260 1179 1276 1286
* 1 111
= 305 1288
refl 1181
law 1290
subst 1289 304 433 898 1291
subst 1255 1256 1179 1287 1292
refl 1182
law 1294
subst 1254 1181 1179 1293 1295
subst 1187 1180 1194 1249 1296
subst 1187 1194 1191 1232 1297
subst 1187 1191 1180 1253 1298
mp 1186 1190 1299
mp 1143 1185 1300
+ 17 111
+ 1302 1
= 1303 5
imp 1304 83
all 1305
imp 1306 83
= 1135 1302
imp 1308 83
all 1309
imp 1310 83
+ 111 126
= 1153 1312
imp 1313 83
all 1314
imp 1315 83
+ 1312 1
= 1317 5
imp 1318 83
all 1319
imp 1320 83
imp 1321 1157
imp 1316 1322
+ 1164 1164
s 1324
+ 1325 1
= 1326 17
imp 1327 83
all 1328
imp 1329 83
= 1326 5
imp 1331 83
all 1332
imp 1333 83
imp 107 1334
imp 1330 1335
all 1336
spec 124 1180 391
spec 1337 302 1338
spec 1323 1 1339
= 112 111
imp 1341 83
all 1342
imp 1343 83
= 127 5
imp 1345 83
all 1346
imp 1347 83
= 1153 134
imp 1349 83
all 1350
imp 1351 83
imp 1348 1352
imp 273 1353
s 1164
+ 1355 1
= 1356 126
imp 1357 83
all 1358
imp 1359 83
+ 1164 17
s 1361
+ 1362 1
= 1363 1224
imp 1364 83
all 1365
imp 1366 83
imp 107 1367
imp 1360 1368
all 1369
v n6
s 1371
+ 1372 1
= 1373 111
imp 1374 83
all 1375
imp 1376 83
+ 1371 17
s 1378
+ 1379 1
= 1380 134
imp 1381 83
all 1382
imp 1383 83
imp 107 1384
imp 1377 1385
all 1386
all 1387
spec 284 17 391
spec 1388 5 1389
spec 1370 17 1390
spec 1354 17 1391
mp 297 1392 391
spec 91 17 391
mp 1344 1393 1394
mp 1311 1340 1395
= 302 1
= 1302 1
imp 1398 1321
spec 109 302 391
spec 1399 1 1400
refl 1
law 1402
subst 212 1 302 391 1403
mp 1397 1401 1404
mp 1307 1396 1405
mp 1139 1301 1406
intro 1407
mp 312 391 1408
s 1224
+ 1410 1
= 1411 134
imp 1412 83
all 1413
imp 1414 83
imp 1415 273
+ 1164 5
s 1417
+ 1418 1
= 1419 18
imp 1420 83
all 1421
imp 1422 83
= 1356 17
imp 1424 83
all 1425
imp 1426 83
imp 1423 1427
all 1428
spec 300 17 391
spec 1429 5 1430
spec 1416 17 1431
= 307 1302
imp 1433 83
all 1434
imp 1435 83
= 1135 306
imp 1437 83
all 1438
imp 1439 83
= 1153 1145
imp 1441 83
all 1442
imp 1443 83
imp 1161 1157
imp 1444 1445
spec 1337 1182 1338
spec 1446 302 1447
= 1180 1182
imp 1193 1157
spec 109 1180 391
spec 1450 1182 1451
= 1 306
subst 1453 1182 1191 1298 1295
subst 1193 1191 1182 1454 1250
mp 1449 1452 1455
mp 1440 1448 1456
= 8 1302
imp 1458 83
all 1459
imp 1460 83
= 1146 17
imp 1462 83
all 1463
imp 1464 83
imp 107 1161
imp 1465 1466
spec 1178 1 1183
spec 1467 302 1468
mp 311 1469 391
spec 109 1 391
spec 108 302 1471
mp 303 1472 391
mp 1461 1470 1473
mp 1436 1457 1474
mp 1311 1432 1475
intro 1476
mp 313 1409 1477
intro 1478
intro 1479
gen 1480
gen 1481
gen 1482
mp 320 1132 1483
intro 1484
+ 292 5
+ 1486 1
= 1487 18
imp 1488 83
all 1489
imp 1490 83
+ 268 5
+ 1492 1
= 1493 134
imp 1494 83
all 1495
imp 1496 83
imp 1497 273
+ 1355 5
+ 1499 1
= 1500 18
imp 1501 83
all 1502
imp 1503 83
imp 1504 1427
all 1505
spec 152 154 391
spec 1506 5 1507
spec 1498 1 1508
= 1487 286
imp 1510 83
all 1511
imp 1512 83
+ 268 17
+ 1514 1
= 1515 274
imp 1516 83
all 1517
imp 1518 83
= 275 5
imp 1520 83
all 1521
imp 1522 83
= 1515 5
imp 1524 83
all 1525
imp 1526 83
imp 1523 1527
imp 1519 1528
+ 1355 111
+ 1530 1
= 1531 17
imp 1532 83
all 1533
imp 1534 83
= 1531 5
imp 1536 83
all 1537
imp 1538 83
imp 107 1539
imp 1535 1540
all 1541
s 25
spec 124 155 391
spec 1542 1543 1544
spec 1529 8 1545
= 155 1543
= 1486 1
imp 1548 1527
spec 109 155 391
spec 1549 1543 1550
s 112
= 293 1552
spec 11 17 391
spec 1553 1 1554
mp 1547 1551 1555
mp 1513 1546 1556
mp 291 1557 391
mp 1491 1509 1558
intro 1559
gen 1560
gen 1561
gen 1562
mp 301 1485 1563
intro 1564
= 1515 134
imp 1566 83
all 1567
imp 1568 83
= 275 1514
imp 1570 83
all 1571
imp 1572 83
+ 1164 111
s 1574
+ 1575 1
= 1576 1530
imp 1577 83
all 1578
imp 1579 83
= 1576 5
imp 1581 83
all 1582
imp 1583 83
imp 1539 1584
imp 1580 1585
+ 1371 126
s 1587
+ 1588 1
= 1589 17
imp 1590 83
all 1591
imp 1592 83
= 1589 5
imp 1594 83
all 1595
imp 1596 83
imp 107 1597
imp 1593 1598
all 1599
spec 124 286 391
spec 1600 1486 1601
spec 1586 25 1602
= 286 1486
= 274 1
imp 1605 1584
spec 109 286 391
spec 1606 1486 1607
= 1 1514
s 127
= 269 1610
spec 11 111 391
spec 1611 5 1612
refl 1486
law 1614
subst 1609 1486 286 1613 1615
mp 1604 1608 1616
mp 1573 1603 1617
= 1531 1224
imp 1619 83
all 1620
imp 1621 83
imp 120 1622
imp 1360 1623
= 1373 1164
imp 1625 83
all 1626
imp 1627 83
+ 1372 17
+ 1629 1
= 1630 1417
imp 1631 83
all 1632
imp 1633 83
imp 107 1634
imp 1628 1635
all 1636
v n7
s 1638
+ 1639 1
= 1640 111
imp 1641 83
all 1642
imp 1643 83
+ 1639 17
+ 1645 1
= 1646 134
imp 1647 83
all 1648
imp 1649 83
imp 107 1650
imp 1644 1651
all 1652
all 1653
spec 143 292 391
spec 1654 17 1655
spec 1637 5 1656
spec 1624 1 1657
mp 273 1658 391
mp 107 1659 391
mp 1569 1618 1660
intro 1661
intro 1662
gen 1663
gen 1664
gen 1665
gen 1666
mp 285 1565 1667
intro 1668
spec 86 1 391
gen 1670
mp 87 1669 1671
intro 1672
= 0 5
imp 1674 83
= 2 17
imp 1676 83
all 1677
imp 1678 83
= 0 1
imp 1680 83
= 213 5
imp 1682 83
all 1683
imp 1684 83
imp 1681 1685
imp 96 1686
spec 193 0 391
spec 1687 5 1688
spec 96 5 391
mp 1679 1689 1690
refl 0
law 1692
subst 169 0 5 391 1693
mp 210 391 1694
intro 1695
mp 1675 1691 1696
mp 217 391 1697
intro 1698
mp 210 391 391
subst 202 5 0 391 391
subst 1685 1 0 1700 1701
mp 324 1130 1702
intro 1703
dne 1704
mp 217 391 1705
intro 1706
mp 211 1699 1707
intro 1708
dne 1709
intro 1710
intro 1711
gen 1712
gen 1713
mp 267 1673 1714
intro 1715
= 213 6
imp 1717 83
all 1718
imp 1719 83
= 213 154
imp 1721 83
all 1722
imp 1723 83
imp 190 1685
imp 1724 1725
imp 107 1685
imp 217 1727
all 1728
spec 124 51 391
spec 1729 171 1730
spec 1726 5 1731
imp 96 1720
spec 161 0 391
spec 1733 1 1734
spec 96 1 391
mp 96 1735 1736
mp 1720 1732 1737
mp 202 1738 391
intro 1739
gen 1740
gen 1741
mp 262 1716 1742
intro 1743
spec 197 1 391
spec 196 5 1745
= 293 5
imp 1747 83
all 1748
imp 1749 83
imp 1750 83
= 8 111
imp 1752 83
all 1753
imp 1754 83
imp 1751 1755
spec 208 5 391
spec 1756 1 1757
mp 206 1758 391
mp 182 1746 1759
spec 208 1 391
spec 207 5 1761
mp 233 1762 391
mp 107 1760 1763
mp 212 391 1764
mp 217 1765 1697
intro 1766
intro 1767
intro 1768
intro 1769
gen 1770
gen 1771
mp 259 1744 1772
intro 1773
= 155 17
imp 1775 83
all 1776
imp 1777 83
spec 167 5 391
imp 107 1750
imp 297 1780
= 269 17
imp 1782 83
all 1783
imp 1784 83
= 269 5
imp 1786 83
all 1787
imp 1788 83
imp 107 1789
imp 1785 1790
all 1791
spec 124 6 391
spec 1792 1 1793
spec 1781 5 1794
mp 190 1795 391
spec 108 5 1471
mp 212 391 391
intro 1798
intro 1799
mp 219 391 1800
intro 1801
dne 1802
mp 212 1797 1803
mp 182 1796 1804
mp 1778 1779 1805
intro 1806
mp 221 391 1807
= 25 154
imp 1809 83
all 1810
imp 1811 83
imp 190 107
imp 1812 1813
spec 124 1 391
spec 123 171 1815
spec 1814 5 1816
spec 101 1 391
mp 101 1817 1818
mp 202 1819 391
mp 182 1796 1820
mp 1778 1779 1821
intro 1822
mp 233 1808 1823
intro 1824
intro 1825
mp 247 391 1826
= 17 1
imp 1828 83
imp 1829 1750
imp 120 1830
spec 193 5 391
spec 1831 1 1832
mp 233 391 391
intro 1834
intro 1835
mp 245 391 1836
intro 1837
dne 1838
mp 233 1762 1839
mp 107 1833 1840
mp 221 391 391
intro 1842
intro 1843
mp 245 391 1844
intro 1845
dne 1846
= 1 17
refl 5
law 1849
subst 1848 5 1 391 1850
mp 212 391 1851
mp 217 1852 1697
intro 1853
mp 220 1847 1854
intro 1855
mp 186 1841 1856
intro 1857
mp 248 1827 1858
intro 1859
intro 1860
gen 1861
gen 1862
mp 254 1774 1863
intro 1864
mp 206 391 1807
spec 167 1 391
= 155 111
imp 1868 83
all 1869
imp 1870 83
imp 120 190
imp 1871 1872
all 1781
spec 124 171 391
spec 1874 5 1875
spec 1873 1 1876
mp 202 1877 391
imp 1828 120
spec 109 5 391
spec 1879 1 1880
subst 212 1 5 1803 1403
mp 103 1881 1882
mp 107 1878 1883
mp 166 1867 1884
intro 1885
mp 233 1866 1886
intro 1887
intro 1888
mp 237 391 1889
mp 206 391 391
intro 1891
intro 1892
mp 235 391 1893
intro 1894
dne 1895
mp 206 1758 1896
mp 182 1746 1897
mp 235 391 1836
intro 1899
dne 1900
mp 233 1762 1901
mp 107 1898 1902
mp 212 391 1903
mp 217 1904 1697
intro 1905
intro 1906
mp 238 1890 1907
intro 1908
intro 1909
gen 1910
gen 1911
mp 244 1865 1912
intro 1913
= 112 292
imp 1915 83
all 1916
imp 1917 83
imp 1750 120
imp 1918 1919
= 127 17
imp 1921 83
all 1922
imp 1923 83
imp 107 1348
imp 1924 1925
all 1926
spec 124 5 391
spec 1927 6 1928
spec 1920 1 1929
spec 101 5 391
mp 1812 1930 1931
mp 190 1932 391
mp 107 1878 1933
mp 166 1867 1934
intro 1935
mp 206 391 1936
mp 221 1937 1886
intro 1938
intro 1939
mp 225 391 1940
imp 212 83
spec 193 1 391
spec 192 5 1943
mp 223 391 1893
intro 1945
dne 1946
mp 206 1758 1947
mp 182 1944 1948
mp 223 391 1844
intro 1950
dne 1951
mp 217 1798 1697
intro 1953
mp 220 1952 1954
intro 1955
mp 1942 1949 1956
intro 1957
mp 226 1941 1958
intro 1959
intro 1960
gen 1961
gen 1962
mp 232 1914 1963
intro 1964
imp 182 83
spec 204 1 391
spec 203 5 1967
mp 1966 1968 391
mp 190 391 1969
intro 1970
dne 1971
intro 1972
gen 1973
gen 1974
mp 209 1965 1975
intro 1976
imp 120 83
imp 1978 1755
spec 184 5 391
spec 1979 1 1980
mp 178 1981 391
mp 182 1944 1982
subst 212 1 5 391 1403
mp 103 1881 1984
mp 107 391 1985
intro 1986
mp 1942 1983 1987
intro 1988
gen 1989
gen 1990
mp 205 1977 1991
intro 1992
mp 107 1833 391
mp 186 1994 391
mp 190 1795 1995
mp 182 1996 391
mp 1778 1779 1997
intro 1998
dne 1999
intro 2000
intro 2001
gen 2002
gen 2003
mp 198 1993 2004
intro 2005
spec 176 1 391
mp 170 2007 391
spec 271 1 391
= 1492 1
= 1 111
= 1 132
refl 134
law 2013
subst 2012 134 17 391 2014
refl 17
law 2016
subst 2011 17 134 2015 2017
= 1492 127
subst 1848 5 171 391 1850
+ 51 1214
+ 111 171
+ 126 6
= 1 2023
= 2023 1
+ 126 506
= 2026 1
+ 51 1224
= 2028 213
+ 1 126
= 127 2030
spec 15 111 391
spec 2031 1 2032
refl 1200
law 2034
subst 2029 112 1214 2033 2035
+ 126 213
+ 51 127
= 2037 2038
+ 1164 8
+ 1164 1
+ 5 2041
= 2040 2042
all 2043
spec 34 111 391
spec 2044 51 2045
spec 2039 1 2046
subst 2027 1200 2021 2036 2047
= 2023 127
= 6 1
spec 15 1 391
spec 14 51 2051
+ 5 51
= 1 2053
= 2053 1
s 1113
+ 5 0
s 2057
= 2058 171
add0 1
law 2060
refl 2056
law 2062
subst 2059 1113 1 2061 2063
addS 1 0
law 2065
subst 2055 2056 171 2064 2066
refl 1094
law 2068
subst 2054 1094 171 2067 2069
subst 2050 1094 213 2052 2070
refl 2022
law 2072
subst 2049 171 213 2071 2073
subst 2025 1199 2021 2048 2074
subst 2024 2022 2021 2075 2073
+ 51 111
+ 2077 1
+ 51 126
+ 2079 5
= 2080 1
+ 2079 1
= 2082 2038
spec 510 111 511
spec 2083 1 2084
subst 2081 1200 2021 2036 2085
= 1492 13
= 268 1
spec 2031 51 2032
+ 126 51
= 1 2090
= 2090 1
+ 111 0
s 2093
+ 126 0
s 2095
= 2096 171
add0 111
law 2098
refl 2094
law 2100
subst 2097 2093 111 2099 2101
addS 111 0
law 2103
subst 2092 2094 292 2102 2104
refl 1211
law 2106
subst 2091 1211 292 2105 2107
subst 2088 1211 2077 2089 2108
refl 293
law 2110
subst 2087 292 2077 2109 2111
subst 2010 2078 2021 2086 2112
subst 2010 2021 2022 2076 2113
subst 2019 171 5 2020 2114
subst 2010 134 17 2018 2115
mp 294 2009 2116
intro 2117
mp 273 391 2118
intro 2119
gen 2120
mp 174 2008 2121
intro 2122
dne 2123
mp 297 391 2124
intro 2125
= 111 1
= 111 112
subst 212 1 0 391 1403
= 1 2093
+ 17 0
add0 17
law 2132
refl 2131
law 2134
subst 2130 2131 17 2133 2135
subst 2128 0 1 2129 2136
subst 2127 25 5 391 2137
mp 37 391 2138
intro 2139
dne 2140
mp 297 391 2141
intro 2142
mp 170 2126 2143
intro 2144
dne 2145
mp 297 391 2146
intro 2147
gen 2148
mp 106 391 2149
intro 2150
dne 2151
intro 2152
intro 2153
gen 2154
gen 2155
mp 194 2006 2156
intro 2157
= 8 154
imp 2159 83
all 2160
imp 2161 83
imp 206 2162
all 2163
imp 184 2164
all 2165
imp 96 83
= 8 0
imp 2168 83
all 2169
imp 2170 83
imp 2167 2171
all 2172
ind 184
mp 96 391 1736
intro 2175
dne 2176
intro 2177
gen 2178
mp 2173 2174 2179
= 25 292
imp 2181 83
all 2182
imp 2183 83
= 8 268
imp 2185 83
all 2186
imp 2187 83
spec 161 1 391
spec 160 17 2189
imp 1348 83
= 8 126
imp 2192 83
all 2193
imp 2194 83
imp 2191 2195
spec 2196 1 391
= 269 6
imp 2198 83
all 2199
imp 2200 83
imp 1348 2201
spec 161 17 391
spec 2202 1 2203
mp 120 2204 391
subst 1789 171 5 2020 2205
mp 297 391 2206
intro 2207
mp 1978 2197 2208
mp 1755 2190 2209
subst 2188 171 5 2020 2210
mp 2184 391 2211
intro 2212
gen 2213
mp 174 2008 2214
intro 2215
dne 2216
mp 2162 391 2217
intro 2218
= 8 292
imp 2220 83
all 2221
imp 2222 83
spec 96 6 391
subst 2223 0 1 2129 2224
mp 2162 391 2225
intro 2226
mp 170 2219 2227
intro 2228
dne 2229
intro 2230
gen 2231
intro 2232
gen 2233
mp 2166 2180 2234
mp 185 2158 2235
intro 2236
= 171 0
imp 2238 83
= 6 171
imp 2240 83
all 2241
imp 2242 83
imp 2239 2243
imp 176 2244
all 2245
= 0 0
imp 2247 83
= 0 171
imp 2249 83
all 2250
imp 2251 83
imp 2248 2252
ind 176
mp 2247 391 1693
intro 2255
dne 2256
intro 2257
mp 2253 2254 2258
= 171 171
spec 2241 1 391
refl 171
law 2262
mp 2260 2261 2263
intro 2264
intro 2265
intro 2266
gen 2267
mp 2246 2259 2268
mp 177 2237 2269
intro 2270
nz 1
law 2272
+ 5 171
= 2274 2057
+ 1 6
= 2276 1113
= 6 0
imp 2277 2278
+ 1 154
= 2280 13
= 154 5
imp 2281 2282
all 2283
spec 46 171 391
spec 2284 0 2285
spec 2279 5 2286
+ 17 6
= 2288 1
+ 154 5
= 2290 1
= 1 2131
add0 5
law 2293
refl 2057
law 2295
subst 2292 2057 5 2294 2296
subst 2291 5 2057 2297 391
+ 51 13
= 1 2290
+ 1197 5
= 2301 1
+ 51 18
= 2303 213
= 25 42
spec 15 5 391
spec 2305 1 2306
refl 508
law 2308
subst 2304 8 13 2307 2309
+ 1197 1
+ 51 25
= 2311 2312
spec 510 5 511
spec 2313 1 2314
subst 2302 508 2299 2310 2315
= 2290 13
= 154 1
spec 2305 51 2306
= 1 1209
= 1209 1
s 2131
= 2322 171
refl 2058
law 2324
subst 2323 2057 5 2294 2325
addS 5 0
law 2327
subst 2321 2058 6 2326 2328
refl 2053
law 2330
subst 2320 2053 6 2329 2331
subst 2318 2053 506 2319 2332
refl 7
law 2334
subst 2317 6 506 2333 2335
subst 2291 507 2299 2316 2336
subst 2300 7 2299 2337 2335
+ 5 213
+ 17 506
= 2340 1
+ 17 213
= 2342 2312
+ 111 8
+ 5 112
= 2344 2345
all 2346
spec 34 5 391
spec 2347 51 2348
spec 2343 1 2349
subst 2341 508 2299 2310 2350
= 2288 25
refl 2274
law 2353
subst 2352 171 213 2071 2354
subst 2289 2339 2299 2351 2355
subst 2289 2299 7 2338 2356
subst 2289 7 2057 2298 2357
mp 2275 2287 2358
mp 2238 2273 2359
mp 83 391 2360
intro 2361
gen 2362
mp 165 391 2363
intro 2364
dne 2365
intro 2366
gen 2367
mp 168 2271 2368
intro 2369
= 293 154
imp 2371 83
all 2372
imp 2373 83
spec 2372 1 391
= 1486 171
= 1 134
refl 25
law 2378
subst 2377 25 5 391 2379
subst 1848 5 25 2380 1850
+ 51 42
= 1 286
= 286 1
+ 42 51
+ 5 111
+ 2386 51
= 2387 1
+ 1 1197
= 2339 508
spec 34 1 391
spec 33 51 2391
spec 2390 17 2392
+ 1 1209
+ 5 1211
= 2395 8
refl 2394
law 2397
subst 2396 1209 1197 1217 2398
+ 2386 1
= 2400 2345
spec 23 1 391
spec 22 17 2402
spec 2401 51 2403
subst 2388 2394 2389 2399 2404
subst 2388 2389 2382 2393 2405
s 42
= 1 2387
+ 42 0
s 2409
+ 2386 0
s 2411
= 2412 171
add0 42
law 2414
refl 2410
law 2416
subst 2413 2409 42 2415 2417
addS 42 0
law 2419
subst 2388 2410 2407 2418 2420
refl 2385
law 2422
subst 2408 2385 2407 2421 2423
= 286 171
spec 1215 1 1216
refl 1543
law 2427
subst 2425 25 42 2426 2428
subst 2384 2407 2385 2424 2429
subst 2384 2385 2382 2406 2430
subst 2383 1543 2382 2431 2428
+ 2077 5
= 2433 1
+ 51 134
= 2435 213
refl 2312
law 2437
subst 2436 25 42 2426 2438
= 2078 1200
spec 510 17 511
spec 2440 1 2441
subst 2434 2312 2382 2439 2442
= 1486 13
= 292 1
= 1 1211
= 1211 1
= 2094 171
refl 2322
law 2449
subst 2448 2131 17 2133 2450
addS 17 0
law 2452
subst 2447 2322 154 2451 2453
refl 1209
law 2455
subst 2446 1209 154 2454 2456
subst 2445 1209 1197 1217 2457
refl 155
law 2459
subst 2444 154 1197 2458 2460
subst 1548 2311 2382 2443 2461
subst 1548 2382 1543 2432 2462
subst 2376 25 5 2381 2463
mp 156 2375 2464
intro 2465
mp 2374 391 2466
intro 2467
gen 2468
mp 106 391 2469
intro 2470
dne 2471
intro 2472
gen 2473
gen 2474
mp 162 2370 2475
intro 2476
spec 129 1 391
+ 112 5
= 2479 18
= 1225 112
= 1224 111
imp 2481 2482
+ 1361 1
= 2484 8
= 1361 5
imp 2485 2486
all 2487
spec 40 112 391
spec 2488 17 2489
spec 2483 5 2490
+ 1224 17
= 2492 1
+ 1 2386
+ 132 5
= 1 2495
= 2495 1
+ 17 126
+ 2498 5
= 2499 1
+ 5 1214
spec 2347 1 2348
spec 32 111 2502
+ 17 1224
= 2504 25
refl 2345
law 2506
subst 2505 112 1214 2033 2507
+ 2498 1
+ 17 127
= 2509 2510
= 145 2344
all 2512
spec 23 5 391
spec 2513 111 2514
spec 2511 1 2515
subst 2500 2345 2501 2508 2516
subst 2500 2501 2494 2503 2517
= 2495 13
spec 2031 5 2032
refl 145
law 2521
subst 2519 134 2386 2520 2522
subst 2497 2400 2494 2518 2523
subst 2496 145 2494 2524 2522
+ 1214 5
+ 5 126
+ 2527 17
= 2528 1
+ 1 134
+ 5 132
= 2531 8
refl 2530
law 2533
subst 2532 134 2386 2520 2534
+ 2527 1
= 2536 1203
spec 22 111 2402
spec 2537 5 2538
subst 2529 2530 2494 2535 2539
= 2492 42
refl 2479
law 2542
subst 2541 112 1214 2033 2543
subst 2493 2526 2494 2540 2544
subst 2493 2494 145 2525 2545
subst 2493 145 18 391 2546
mp 2480 2491 2547
mp 113 2478 2548
intro 2549
mp 131 391 2550
intro 2551
gen 2552
mp 148 391 2553
intro 2554
dne 2555
intro 2556
gen 2557
gen 2558
gen 2559
mp 153 2477 2560
intro 2561
+ 1574 1
= 2563 132
imp 2564 83
all 2565
imp 2566 83
+ 1587 1
= 2568 1574
imp 2569 83
all 2570
imp 2571 83
+ 1574 8
= 2573 132
spec 2570 8 391
+ 1587 18
= 2576 1214
= 1 1164
= 1 1378
refl 1417
law 2580
subst 2579 1417 126 391 2581
refl 126
law 2583
subst 2578 126 1417 2582 2584
+ 1378 1
= 2576 2586
= 1 1224
refl 112
law 2589
subst 2588 112 17 391 2590
subst 2011 17 112 2591 2017
= 2576 1
+ 111 1164
+ 5 2594
+ 1 2595
+ 1417 112
+ 1378 1224
= 1 2598
= 2598 1
+ 5 1164
+ 2601 1214
+ 17 1371
+ 2603 2527
= 2604 1
+ 1 2594
+ 5 2606
spec 32 2594 2502
+ 1164 1214
+ 5 2609
+ 1371 2527
+ 17 2611
= 2612 25
= 2611 1
+ 1 1574
+ 5 1587
= 2616 8
+ 1371 1
+ 1 1371
= 2618 2619
spec 15 1164 391
spec 2620 111 2621
refl 2615
law 2623
subst 2617 1574 2594 2622 2624
+ 1371 8
+ 5 2618
= 2626 2627
+ 1638 8
+ 1638 1
+ 5 2630
= 2629 2631
all 2632
spec 34 1164 391
spec 2633 1 2634
spec 2628 111 2635
subst 2614 2615 2606 2625 2636
refl 2610
law 2638
subst 2613 2609 2606 2637 2639
+ 2603 1
+ 17 2618
= 2641 2642
spec 2513 1164 2514
spec 2643 1214 2644
subst 2605 2610 2607 2640 2645
subst 2605 2607 2596 2608 2646
+ 2601 112
+ 2603 1224
= 2649 2641
refl 2648
law 2651
subst 2650 112 1214 2033 2652
+ 1 1224
= 2598 2654
spec 2620 5 2621
refl 2597
law 2657
subst 2655 1417 2601 2656 2658
subst 2600 2648 2602 2653 2659
subst 2600 2602 2596 2647 2660
subst 2599 2597 2596 2661 2658
+ 2594 13
+ 126 1371
+ 2664 302
= 2665 1
+ 1 2601
+ 111 2667
+ 5 2603
+ 126 2669
= 2670 1
+ 111 2601
+ 1 2672
+ 126 2603
+ 5 2674
= 2675 8
+ 126 25
= 2677 2510
spec 2044 5 2045
spec 2678 1164 2679
refl 2673
law 2681
subst 2676 2672 2595 2680 2682
spec 2044 1 2045
spec 1204 2601 2684
subst 2671 2673 2596 2683 2685
+ 1164 13
+ 111 2687
+ 1371 302
+ 126 2689
= 2690 127
= 2689 1
+ 1 1417
+ 5 1378
= 2694 8
refl 2693
law 2696
subst 2695 1417 2601 2656 2697
spec 2628 5 2635
subst 2692 2693 2667 2698 2699
refl 2688
law 2701
subst 2691 2687 2667 2700 2702
+ 2664 1
+ 126 2618
= 2704 2705
+ 1417 1
= 2707 2040
all 2708
spec 23 111 391
spec 2709 1164 2710
spec 2706 13 2711
subst 2666 2688 2668 2703 2712
subst 2666 2668 2596 2686 2713
+ 2594 8
+ 2664 18
= 2716 2704
refl 2715
law 2718
subst 2717 8 13 2307 2719
+ 1 18
= 2576 2721
refl 2573
law 2723
subst 2722 1574 2594 2622 2724
subst 2593 2715 2663 2720 2725
subst 2593 2663 2596 2714 2726
subst 2593 2596 2597 2662 2727
subst 2587 112 17 2592 2728
subst 2577 1417 126 2585 2729
mp 2574 2575 2730
intro 2731
mp 2572 391 2732
intro 2733
gen 2734
mp 115 391 2735
intro 2736
dne 2737
mp 2567 391 2738
intro 2739
gen 2740
mp 130 391 2741
intro 2742
dne 2743
intro 2744
intro 2745
gen 2746
gen 2747
gen 2748
gen 2749
mp 144 2562 2750
intro 2751
= 2041 111
imp 2753 83
all 2754
imp 2755 83
= 1202 17
spec 2754 8 391
+ 1164 18
= 2759 1
= 2759 13
= 1 126
= 1 1361
refl 1224
law 2764
subst 2763 1224 111 391 2765
refl 111
law 2767
subst 2762 111 1224 2766 2768
+ 1 2527
+ 1361 5
= 1 2771
= 2771 1
+ 17 1164
+ 2774 5
= 2775 1
+ 5 2030
spec 32 126 2502
+ 17 1417
= 2779 25
+ 1 1164
= 2041 2781
spec 15 126 391
spec 2782 1 2783
refl 1203
law 2785
subst 2780 127 2030 2784 2786
+ 2774 1
+ 17 2041
= 2788 2789
spec 2513 126 2514
spec 2790 1 2791
subst 2776 1203 2777 2787 2792
subst 2776 2777 2770 2778 2793
= 2771 13
spec 2782 5 2783
refl 1225
law 2797
subst 2795 1224 2527 2796 2798
subst 2773 2536 2770 2794 2799
subst 2772 1225 2770 2800 2798
+ 126 13
+ 1164 302
= 2803 1
+ 5 1361
= 2805 8
refl 2654
law 2807
subst 2806 1224 2527 2796 2808
all 2628
spec 34 126 391
spec 2810 1 2811
spec 2043 5 2812
subst 2804 2654 2770 2809 2813
= 2759 2041
refl 1202
law 2816
subst 2815 8 13 2307 2817
subst 2760 2802 2770 2814 2818
subst 2760 2770 1225 2801 2819
subst 2761 1224 111 2769 2820
subst 2760 112 17 2592 2821
mp 2757 2758 2822
intro 2823
mp 2756 391 2824
intro 2825
gen 2826
mp 115 391 2827
intro 2828
dne 2829
mp 1924 391 2830
intro 2831
gen 2832
mp 115 391 2833
intro 2834
dne 2835
intro 2836
intro 2837
gen 2838
gen 2839
gen 2840
mp 125 2752 2841
intro 2842
= 2057 1
spec 105 0 391
= 2131 1
subst 2846 5 1 391 2294
mp 2844 2845 2847
intro 2848
intro 2849
gen 2850
gen 2851
mp 110 2843 2852
intro 2853
= 1094 171
spec 99 51 391
= 1 6
subst 2857 171 213 2071 2263
subst 2055 213 171 2858 2052
mp 2855 2856 2859
intro 2860
gen 2861
mp 102 2854 2862
intro 2863
spec 94 1 391
spec 3 1 391
mp 3 2865 2866
intro 2867
gen 2868
mp 97 2864 2869
intro 2870
= 1113 1
spec 89 0 391
mp 2872 2873 2061
intro 2874
gen 2875
mp 92 2871 2876
intro 2877
spec 84 51 391
spec 53 1 391
mp 53 2879 2880
intro 2881
gen 2882
mp 87 2878 2883
intro 2884
+ 111 17
* 2886 5
= 2887 1
* 1 18
* 5 2886
= 2890 1
* 1 17
+ 2892 64
* 5 111
* 5 17
+ 2894 2895
= 2896 1
+ 70 64
* 111 5
+ 2899 2895
+ 2899 1
= 2900 2901
spec 66 1 391
spec 65 5 2903
refl 2898
law 2905
subst 2902 64 59 2904 2906
+ 1 2895
= 2896 2908
spec 65 17 2903
refl 2893
law 2911
subst 2909 2892 70 2910 2912
subst 2897 2898 77 2907 2913
* 5 112
+ 2894 59
= 2915 2916
spec 74 1 391
spec 73 17 2918
spec 2917 5 2919
subst 2891 2893 77 2914 2920
* 2886 1
* 1 2886
= 2922 2923
spec 66 18 391
spec 2924 1 2925
subst 2888 2889 77 2921 2926
gen 2927
gen 2928
gen 2929
mp 81 2885 2930
intro 2931
* 17 2274
* 17 171
+ 69 2934
= 2933 2935
imp 72 2936
all 2937
* 5 1113
* 5 0
+ 59 2940
= 2939 2941
ind 72
* 17 2057
= 2944 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2948 2949
* 17 0
= 1 2951
mul0 5
law 2953
refl 2940
law 2955
subst 2952 2940 0 2954 2956
refl 2947
law 2958
subst 2950 0 2940 2957 2959
= 1 2948
add0 59
law 2962
subst 2961 2947 59 2963 2959
subst 2946 2947 2941 2960 2964
= 2944 70
refl 2939
law 2967
subst 2966 1113 1 2061 2968
subst 2945 59 2941 2965 2969
mp 2942 2943 2970
* 111 2288
= 2972 1
* 17 9
s 18
* 111 2975
= 2976 1
+ 68 17
* 111 18
+ 2979 111
= 2980 1
+ 71 17
* 111 17
+ 2983 2899
+ 2984 111
= 2985 1
+ 70 17
+ 69 2987
+ 2899 111
+ 2983 2989
+ 2983 1
= 2990 2991
* 111 6
= 1 2993
mulS 17 1
law 2995
refl 2934
law 2997
subst 2994 2934 2987 2996 2998
refl 2988
law 3000
subst 2992 2987 2934 2999 3001
+ 2984 1
+ 2983 2901
= 3003 3004
* 126 111
+ 3006 5
+ 3007 1
+ 3006 8
= 3008 3009
all 3010
spec 23 69 391
spec 3011 70 3012
spec 3005 17 3013
subst 2986 2988 2935 3002 3014
= 2980 1214
refl 2978
law 3017
subst 3016 68 71 391 3018
subst 2981 2982 2935 3015 3019
mulS 17 8
law 3021
subst 2977 2978 2935 3020 3022
* 111 1
= 2972 3024
addS 5 1
law 3026
refl 2933
law 3028
subst 3025 2274 9 3027 3029
subst 2973 2974 2935 3023 3030
intro 3031
gen 3032
mp 2938 2971 3033
gen 3034
gen 3035
mp 75 2932 3036
intro 3037
* 5 171
* 171 5
= 3039 3040
imp 65 3041
all 3042
* 1 0
= 3044 48
ind 65
= 2940 1
* 0 5
= 1 3048
spec 49 1 391
refl 48
law 3051
subst 3049 48 0 3050 3052
mul0 1
law 3054
subst 3047 0 48 3053 3055
mp 3045 3046 3056
* 17 6
= 3058 1
+ 59 5
+ 69 17
= 3061 1
+ 64 5
* 6 17
= 1 3064
spec 62 1 391
spec 61 5 3066
refl 3040
law 3068
subst 3065 3040 3063 3067 3069
= 3061 42
refl 3060
law 3072
subst 3071 59 64 391 3073
subst 3062 3063 3040 3070 3074
mulS 5 1
law 3076
subst 3059 3060 3040 3075 3077
intro 3078
gen 3079
mp 3043 3057 3080
gen 3081
mp 67 3038 3082
intro 3083
* 6 171
+ 3039 171
= 3085 3086
imp 61 3087
all 3088
* 171 0
+ 3044 0
= 3090 3091
ind 61
* 6 0
= 3094 1
+ 2940 0
= 1 3096
add0 3044
law 3098
refl 3091
law 3100
subst 3097 3091 3044 3099 3101
= 1 2940
refl 3044
law 3104
subst 3103 3044 0 3055 3105
subst 1680 3044 3091 3102 3106
mul0 171
law 3108
subst 3095 0 3091 3107 3109
mp 3092 3093 3110
* 154 6
= 3112 1
+ 58 6
* 154 5
+ 3115 154
= 3116 1
+ 60 6
+ 69 5
+ 3119 154
= 3120 1
+ 60 5
s 3122
+ 3119 17
s 3124
= 3125 1
+ 3060 1
s 3127
+ 3061 5
s 3129
= 3130 1
+ 3060 171
+ 3061 6
= 3133 2276
= 1 3058
refl 3039
law 3136
subst 3135 3039 3060 3077 3137
refl 3132
law 3139
subst 3134 3060 3039 3138 3140
= 1 3133
addS 3060 1
law 3143
subst 3142 3132 3128 3144 3140
subst 3131 3132 3086 3141 3145
= 3125 171
+ 3119 1
+ 2949 5
= 3148 3149
+ 2983 5
+ 3151 1
+ 2991 5
= 3152 3153
all 3154
spec 29 59 391
spec 3155 1 3156
spec 3150 5 3157
refl 3123
law 3159
subst 3147 3122 3127 3158 3160
subst 3126 3128 3086 3146 3161
addS 60 5
law 3163
subst 3121 3123 3086 3162 3164
= 3116 2280
refl 3114
law 3167
subst 3166 58 60 391 3168
subst 3117 3118 3086 3165 3169
mulS 6 1
law 3171
subst 3113 3114 3086 3170 3172
intro 3173
gen 3174
mp 3089 3111 3175
gen 3176
mp 63 3084 3177
intro 3178
* 51 171
= 3180 171
imp 56 3181
all 3182
* 51 0
= 3184 0
ind 56
mul0 51
law 3187
mp 3185 3186 3188
* 51 6
= 3190 1
+ 55 51
* 51 5
+ 3193 51
= 3194 1
+ 55 0
s 3196
+ 3193 0
s 3198
= 3199 1
s 55
s 3193
= 3202 171
refl 3201
law 3204
subst 3203 55 1 391 3205
= 3199 171
add0 55
law 3208
refl 3197
law 3210
subst 3207 3196 55 3209 3211
subst 3200 3201 171 3206 3212
addS 55 0
law 3214
subst 3195 3197 171 3213 3215
mulS 51 1
law 3217
subst 3191 3192 171 3216 3218
intro 3219
gen 3220
mp 3183 3189 3221
mp 57 3179 3222
intro 3223
* 5 51
= 3225 1
+ 3044 1
+ 2940 5
= 3228 1
= 3228 13
refl 3227
law 3231
subst 3230 3044 0 3055 3232
subst 3229 2 1 2866 3233
mulS 1 0
law 3235
subst 3226 3227 1 3234 3236
gen 3237
mp 54 3224 3238
intro 3239
* 0 171
= 3241 0
imp 49 3242
all 3243
* 0 0
= 3245 0
ind 49
mul0 0
law 3248
mp 3246 3247 3249
* 0 6
= 3251 1
+ 48 0
+ 3048 0
= 3254 1
add0 48
law 3256
subst 3255 48 0 391 3257
mulS 0 1
law 3259
subst 3252 3253 0 3258 3260
intro 3261
gen 3262
mp 3244 3250 3263
mp 50 3240 3264
intro 3265
= 112 25
= 111 17
imp 3267 3268
= 127 8
= 126 5
imp 3270 3271
all 3272
spec 40 17 391
spec 3273 5 3274
spec 3269 1 3275
= 134 1
= 2386 1
spec 14 5 2051
subst 3278 13 8 3279 391
subst 3277 42 8 3280 2426
mp 36 3276 3281
intro 3282
gen 3283
gen 3284
gen 3285
mp 47 3266 3286
intro 3287
+ 17 171
= 3289 2274
imp 3290 37
imp 38 3291
all 3292
= 2057 1113
imp 3294 103
ind 38
subst 2846 1113 1 2061 391
subst 1828 2057 1 3297 2297
intro 3298
mp 3295 3296 3299
= 1543 9
inj 25 8
law 3302
+ 111 6
= 3304 1
subst 3305 2274 9 3027 391
= 1 3304
addS 17 1
law 3308
refl 3289
law 3310
subst 3307 3289 1543 3309 3311
subst 2384 3289 9 3306 3312
mp 3301 3303 3313
mp 36 391 3314
intro 3315
intro 3316
gen 3317
mp 3293 3300 3318
gen 3319
gen 3320
mp 41 3288 3321
intro 3322
+ 111 18
= 3324 1
+ 2886 5
= 3326 1
+ 302 1
+ 17 112
= 1303 3329
spec 2513 17 2514
spec 3330 1 3331
= 3326 13
spec 1215 5 1216
refl 19
law 3335
subst 3333 18 302 3334 3336
subst 3327 3328 31 3332 3337
= 1 3326
+ 2886 1
+ 111 25
= 3340 3341
spec 1227 5 1228
spec 3342 1 3343
subst 3339 19 20 3344 3336
subst 3325 19 31 3338 3345
gen 3346
gen 3347
gen 3348
mp 35 3323 3349
intro 3350
+ 17 13
+ 134 17
= 1 3353
spec 1227 1 1228
spec 2512 5 3355
refl 26
law 3357
subst 3354 26 3352 3356 3358
= 3324 112
refl 20
law 3361
subst 3360 8 13 2307 3362
subst 3325 3352 26 3359 3363
subst 3327 20 26 3364 3344
gen 3365
gen 3366
gen 3367
mp 30 3351 3368
intro 3369
+ 18 171
+ 17 2274
= 3371 3372
imp 21 3373
all 3374
+ 8 0
+ 5 1113
= 3376 3377
ind 21
+ 18 0
= 3380 1
= 18 25
= 1 2057
refl 1113
law 3384
subst 3383 1113 1 2061 3385
refl 8
law 3387
subst 3382 1 1113 3386 3388
add0 8
law 3390
subst 3381 8 3377 3389 3391
mp 3378 3379 3392
+ 2886 6
= 3394 1
s 19
s 3326
= 3397 1
s 20
s 3324
= 3400 1
+ 17 9
+ 111 2975
= 3403 112
= 1 2288
subst 3405 2274 9 3027 2354
refl 3402
law 3407
subst 3404 9 2274 3406 3408
= 1 3403
addS 17 8
law 3411
subst 3410 3402 3399 3412 3408
subst 3401 3402 3372 3409 3413
= 3397 171
refl 3396
law 3416
subst 3415 19 20 391 3417
subst 3398 3399 3372 3414 3418
addS 18 1
law 3420
subst 3395 3396 3372 3419 3421
intro 3422
gen 3423
mp 3375 3393 3424
gen 3425
gen 3426
mp 24 3370 3427
intro 3428
+ 171 5
= 2274 3430
imp 14 3431
all 3432
= 1113 2
ind 14
+ 0 5
= 1 3436
refl 2
law 3438
subst 3437 2 1 2866 3439
subst 2844 1 2 3440 2061
mp 3434 3435 3441
= 2975 1
s 13
+ 6 17
= 1 3445
spec 11 1 391
spec 10 5 3447
refl 3430
law 3449
subst 3446 3430 3444 3448 3450
= 2975 171
refl 9
law 3453
subst 3452 8 13 391 3454
subst 3443 3444 3430 3451 3455
subst 2289 9 3430 3456 3027
intro 3457
gen 3458
mp 3433 3442 3459
gen 3460
mp 16 3429 3461
intro 3462
+ 6 171
s 2274
= 3464 3465
imp 10 3466
all 3467
+ 171 0
= 3469 2056
ind 10
+ 6 0
= 3472 1
subst 2240 1 1113 3386 2263
add0 171
law 3475
subst 3473 171 2056 3474 3476
mp 3470 3471 3477
+ 154 6
= 3479 1
s 7
s 2290
= 3482 1
s 9
s 2975
= 3485 171
refl 3484
law 3487
subst 3486 9 2274 3406 3488
= 3482 171
refl 3481
law 3491
subst 3490 7 9 391 3492
subst 3483 3484 3465 3489 3493
addS 6 1
law 3495
subst 3480 3481 3465 3494 3496
intro 3497
gen 3498
mp 3468 3478 3499
gen 3500
mp 12 3463 3501
intro 3502
+ 0 171
= 3504 171
imp 3 3505
all 3506
+ 0 0
= 3508 0
ind 3
add0 0
law 3511
mp 3509 3510 3512
+ 0 6
= 3514 1
s 2
s 3436
= 3517 171
refl 3516
law 3519
subst 3518 2 1 391 3520
addS 0 1
law 3522
subst 3515 3516 171 3521 3523
intro 3524
gen 3525
mp 3507 3513 3526
mp 4 3503 3527"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → (((((n1 = n0) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → False)) → False) → False) → False)) → False)) → (((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → (((((n1 = n0) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → False)) → False) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((((((n1 = n0) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → False)) → False)) → (((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → False)) → False) → (((n1 = n0) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((((((n1 = n0) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → False)) → False)) → ((((((((n1 = n0) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → (((n1 = n0) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((n0 = 0) → (n1 = 0)) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = (n1 + n0)) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False)) → False)) → False))))) → ((((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = 0) → False)) → False) → False) → (((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n0 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) ∧ (((n1 = n0) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))) → False))) ∧ ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) ∧ (((n1 = n0) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))) → False)) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((((n1 = n0) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))) → (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False))) ∧ ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)) → ((n1 = n0) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((((n1 = n0) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))) → False) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False))) ∧ (((((n1 = n0) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))) → False) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) → ((n1 = n0) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (((n0 = 0) → (n1 = 0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((n0 * n1) = n0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = (n1 + n0)) → (((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n2))) ∧ ((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)))))))) ∧ (((∃ n0 : Nat, (((Nat.succ 0) + n0) = 0)) → False) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (∃ n0 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))) :=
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
