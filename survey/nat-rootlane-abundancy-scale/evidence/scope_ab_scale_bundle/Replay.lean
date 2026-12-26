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
= 6 82
imp 83 10
* 6 2
= 85 14
imp 86 10
all 87
imp 88 10
s 82
+ 90 2
= 91 6
imp 92 10
all 93
imp 94 10
+ 6 2
= 96 14
imp 97 10
all 98
imp 99 10
imp 100 10
imp 95 101
imp 102 10
imp 89 103
imp 84 104
all 105
all 106
= 25 6
imp 108 10
all 109
imp 110 10
imp 111 111
all 112
all 113
* 90 26
s 115
= 91 116
imp 117 10
all 118
imp 119 10
* 2 116
+ 121 82
= 33 122
imp 123 10
all 124
imp 125 10
imp 126 10
imp 120 127
imp 128 10
* 90 4
s 130
= 91 131
imp 132 10
all 133
imp 134 10
v n5
* 2 131
+ 137 82
= 136 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 135 143
imp 144 10
* 1 26
s 146
= 25 147
imp 148 10
all 149
imp 150 10
* 2 147
+ 152 14
= 33 153
imp 154 10
all 155
imp 156 10
imp 157 10
imp 151 158
imp 159 10
* 1 4
s 161
= 32 162
imp 163 10
all 164
imp 165 10
* 2 162
+ 167 6
= 136 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 166 173
imp 174 10
s 136
+ 176 2
= 177 40
imp 178 10
all 179
imp 180 10
+ 5 2
v n11
* 176 183
s 184
= 182 185
imp 186 10
all 187
imp 188 10
v n12
* 2 185
+ 191 4
= 190 192
imp 193 10
all 194
imp 195 10
imp 196 10
imp 189 197
imp 198 10
v n9
* 176 200
s 201
= 3 202
imp 203 10
all 204
imp 205 10
v n10
* 2 202
+ 208 0
= 207 209
imp 210 10
all 211
imp 212 10
imp 213 10
imp 206 214
imp 215 10
s 176
* 217 183
s 218
= 25 219
imp 220 10
all 221
imp 222 10
* 2 219
+ 224 14
= 190 225
imp 226 10
all 227
imp 228 10
imp 229 10
imp 223 230
imp 231 10
* 217 200
s 233
= 32 234
imp 235 10
all 236
imp 237 10
* 2 234
+ 239 6
= 207 240
imp 241 10
all 242
imp 243 10
imp 244 10
imp 238 245
imp 246 10
+ 4 2
= 248 0
imp 249 10
all 250
imp 251 10
+ 14 2
= 253 6
imp 254 10
all 255
imp 256 10
imp 252 257
imp 247 258
imp 232 259
imp 216 260
imp 199 261
imp 181 262
all 263
all 264
all 265
all 266
all 267
imp 268 257
imp 175 269
imp 160 270
imp 145 271
imp 129 272
all 273
all 274
all 275
all 276
all 277
all 278
all 279
* 4 14
= 6 281
= 177 4
imp 283 10
all 284
imp 285 10
= 91 0
imp 287 10
all 288
imp 289 10
* 4 0
+ 291 2
= 292 6
imp 293 10
all 294
imp 295 10
imp 296 111
imp 290 297
imp 286 298
imp 282 299
all 300
all 301
all 302
all 303
all 304
imp 305 10
imp 280 306
imp 307 10
imp 308 10
imp 114 309
imp 310 10
imp 311 10
imp 107 312
imp 313 10
imp 314 10
imp 81 315
imp 316 10"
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
= 48 5
imp 717 89
all 718
imp 719 89
imp 720 191
all 721
= 70 5
imp 723 89
all 724
imp 725 89
imp 192 108
imp 726 727
all 728
all 729
= 5 0
imp 731 89
imp 204 89
imp 229 733
imp 734 89
imp 268 735
imp 732 736
all 737
all 738
imp 186 186
all 740
all 741
* 51 512
s 743
= 216 744
imp 745 89
all 746
imp 747 89
* 1 744
+ 749 0
= 519 750
imp 751 89
all 752
imp 753 89
imp 754 89
imp 748 755
imp 756 89
* 51 127
s 758
= 216 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 0
= 364 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
* 283 512
s 773
= 169 774
imp 775 89
all 776
imp 777 89
* 1 774
+ 779 17
= 519 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 778 785
imp 786 89
+ 563 1
= 788 690
imp 789 89
all 790
imp 791 89
v n11
* 563 793
s 794
= 562 795
imp 796 89
all 797
imp 798 89
v n12
* 1 795
+ 801 127
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
v n9
* 563 810
s 811
= 665 812
imp 813 89
all 814
imp 815 89
v n10
* 1 812
+ 818 112
= 817 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 816 824
imp 825 89
s 563
* 827 793
s 828
= 169 829
imp 830 89
all 831
imp 832 89
* 1 829
+ 834 17
= 800 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 833 840
imp 841 89
* 827 810
s 843
= 7 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 5
= 817 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
imp 132 108
imp 857 858
imp 842 859
imp 826 860
imp 809 861
imp 792 862
all 863
all 864
all 865
all 866
all 867
imp 868 108
imp 624 869
imp 787 870
imp 772 871
imp 757 872
all 873
all 874
all 875
all 876
all 877
all 878
all 879
= 562 112
imp 881 89
all 882
imp 883 89
s 146
+ 885 1
= 886 148
imp 887 89
all 888
imp 889 89
imp 108 890
imp 225 891
imp 884 892
all 893
all 894
all 895
all 896
= 5 146
= 788 127
imp 899 89
all 900
imp 901 89
* 127 112
+ 903 1
= 904 5
imp 905 89
all 906
imp 907 89
imp 908 186
imp 493 909
imp 902 910
imp 898 911
all 912
all 913
all 914
all 915
all 916
imp 917 89
imp 880 918
imp 919 89
imp 920 89
imp 742 921
imp 922 89
imp 923 89
imp 739 924
imp 925 89
hyp
mp 716 927 927
mp 739 927 927
mp 742 927 927
mp 880 927 927
mp 917 931 927
intro 932
mp 920 930 933
intro 934
mp 923 929 935
intro 936
mp 926 928 937
intro 938
intro 939
= 1 17
refl 5
law 942
subst 941 5 146 927 943
* 364 112
s 945
+ 946 1
= 947 903
imp 948 89
all 949
imp 950 89
* 512 127
s 952
+ 953 1
* 364 127
= 954 955
imp 956 89
all 957
imp 958 89
+ 955 1
= 960 5
imp 961 89
all 962
imp 963 89
= 954 5
imp 965 89
all 966
imp 967 89
imp 964 968
imp 959 969
* 519 364
s 971
+ 972 1
= 973 17
imp 974 89
all 975
imp 976 89
= 973 5
imp 978 89
all 979
imp 980 89
imp 108 981
imp 977 982
all 983
spec 125 885 927
spec 984 348 985
spec 970 1 986
= 113 112
imp 988 89
all 989
imp 990 89
s 512
+ 992 1
= 993 364
imp 994 89
all 995
imp 996 89
* 364 5
= 954 998
imp 999 89
all 1000
imp 1001 89
imp 635 1002
imp 359 1003
imp 997 1004
s 519
+ 1006 1
= 1007 512
imp 1008 89
all 1009
imp 1010 89
* 519 17
s 1012
+ 1013 1
* 512 5
= 1014 1015
imp 1016 89
all 1017
imp 1018 89
imp 108 1019
imp 225 1020
imp 1011 1021
all 1022
s 690
+ 1024 1
= 1025 112
imp 1026 89
all 1027
imp 1028 89
* 690 17
s 1030
+ 1031 1
= 1032 148
imp 1033 89
all 1034
imp 1035 89
imp 108 1036
imp 225 1037
imp 1029 1038
all 1039
all 1040
spec 896 127 927
spec 1041 112 1042
spec 1023 17 1043
spec 1005 17 1044
mp 902 1045 927
mp 493 1046 927
spec 92 17 927
mp 991 1047 1048
mp 951 987 1049
mp 908 1050 927
subst 379 146 5 944 1051
intro 1052
intro 1053
intro 1054
intro 1055
gen 1056
gen 1057
gen 1058
gen 1059
gen 1060
mp 917 940 1061
intro 1062
* 561 17
+ 1064 1
= 1065 148
imp 1066 89
all 1067
imp 1068 89
= 886 1064
imp 1070 89
all 1071
imp 1072 89
* 563 112
= 947 1074
imp 1075 89
all 1076
imp 1077 89
+ 1074 1
= 1079 5
imp 1080 89
all 1081
imp 1082 89
= 947 5
imp 1084 89
all 1085
imp 1086 89
imp 1083 1087
imp 1078 1088
= 954 17
imp 1090 89
all 1091
imp 1092 89
imp 108 968
imp 1093 1094
all 1095
* 283 5
s 148
spec 125 1098 927
spec 1096 1097 1099
spec 1089 70 1100
+ 146 51
+ 1102 1
= 1103 1064
imp 1104 89
all 1105
imp 1106 89
= 886 1102
imp 1108 89
all 1109
imp 1110 89
+ 945 51
= 947 1112
imp 1113 89
all 1114
imp 1115 89
+ 1112 1
= 1117 5
imp 1118 89
all 1119
imp 1120 89
imp 1121 1087
imp 1116 1122
+ 148 51
spec 1096 1124 1099
spec 1123 1097 1125
= 1098 1124
= 885 1
imp 1128 1087
spec 110 1098 927
spec 1129 1124 1130
* 5 112
+ 51 1132
= 1 1102
= 1102 1
+ 1132 51
* 17 127
+ 1137 1
+ 1 1137
= 1138 1139
spec 15 1132 927
spec 1140 51 1141
+ 1 51
= 1102 1143
* 127 1
* 1 127
= 1145 1146
spec 66 112 927
spec 1147 5 1148
refl 1124
law 1150
subst 1144 148 1132 1149 1151
subst 1135 1136 1133 1142 1152
subst 1134 1124 1133 1153 1151
s 1132
+ 1137 51
= 1 1156
= 1156 1
+ 1132 0
s 1159
+ 1137 0
s 1161
= 1162 193
add0 1132
law 1164
refl 1160
law 1166
subst 1163 1159 1132 1165 1167
addS 1132 0
law 1169
subst 1158 1160 1155 1168 1170
refl 1136
law 1172
subst 1157 1136 1155 1171 1173
= 885 193
refl 1098
law 1176
subst 1175 148 1132 1149 1177
subst 1128 1155 1136 1174 1178
subst 1128 1136 1133 1142 1179
subst 1128 1133 1124 1154 1180
mp 1127 1131 1181
mp 1111 1126 1182
+ 146 17
+ 1184 1
= 1185 1064
imp 1186 89
all 1187
imp 1188 89
= 1103 1184
imp 1190 89
all 1191
imp 1192 89
+ 945 112
= 1117 1194
imp 1195 89
all 1196
imp 1197 89
+ 1194 1
= 1199 5
imp 1200 89
all 1201
imp 1202 89
imp 1203 1121
imp 1198 1204
+ 952 51
+ 1206 1
= 1207 17
imp 1208 89
all 1209
imp 1210 89
= 1207 5
imp 1212 89
all 1213
imp 1214 89
imp 108 1215
imp 1211 1216
all 1217
+ 148 5
spec 125 1124 927
spec 1218 1219 1220
spec 1205 1097 1221
= 147 146
imp 1223 89
all 1224
imp 1225 89
+ 945 1
= 1227 945
imp 1228 89
all 1229
imp 1230 89
+ 945 5
= 1117 1232
imp 1233 89
all 1234
imp 1235 89
imp 229 1236
imp 1231 1237
+ 952 1
= 1239 952
imp 1240 89
all 1241
imp 1242 89
+ 952 17
+ 1244 1
+ 952 5
= 1245 1246
imp 1247 89
all 1248
imp 1249 89
imp 108 1250
imp 1243 1251
all 1252
+ 971 1
= 1254 112
imp 1255 89
all 1256
imp 1257 89
+ 971 17
+ 1259 1
= 1260 135
imp 1261 89
all 1262
imp 1263 89
imp 108 1264
imp 1258 1265
all 1266
all 1267
spec 144 148 927
spec 1268 148 1269
spec 1253 51 1270
spec 1238 5 1271
spec 92 148 927
mp 1226 1272 1273
mp 225 1274 927
mp 1193 1222 1275
= 1219 1097
= 1184 1
imp 1278 1203
spec 110 1219 927
spec 1279 1097 1280
+ 5 1132
= 1 1064
= 1064 1
+ 51 112
* 1285 5
+ 51 127
* 1287 17
= 1288 1
* 51 5
+ 1290 148
* 51 17
+ 1292 146
= 1293 1
+ 5 148
+ 17 146
= 1296 25
refl 1295
law 1298
subst 1297 148 1132 1149 1299
+ 1 146
= 1293 1301
spec 56 5 927
refl 1291
law 1304
subst 1302 1290 5 1303 1305
subst 1294 1295 1282 1300 1306
* 1287 1
+ 55 1145
= 1308 1309
+ 51 5
* 1311 1
+ 55 59
= 1312 1313
all 1314
spec 80 51 927
spec 1315 112 1316
spec 1310 5 1317
subst 1289 1291 1282 1307 1318
* 1 17
= 1064 1320
= 561 1
+ 112 51
+ 1 127
= 128 1324
spec 15 112 927
spec 1325 51 1326
+ 127 51
= 1 1328
= 1328 1
+ 112 0
s 1331
+ 127 0
s 1333
= 1334 193
add0 112
law 1336
refl 1332
law 1338
subst 1335 1331 112 1337 1339
addS 112 0
law 1341
subst 1330 1332 283 1340 1342
refl 1323
law 1344
subst 1329 1323 283 1343 1345
subst 1322 1323 1285 1327 1346
refl 1097
law 1348
subst 1321 283 1285 1347 1349
subst 1284 1286 1282 1319 1350
subst 1283 1097 1282 1351 1349
+ 1132 5
spec 1140 5 1141
= 1184 42
refl 1219
law 1356
subst 1355 148 1132 1149 1357
subst 1278 1353 1282 1354 1358
subst 1278 1282 1097 1352 1359
mp 1277 1281 1360
mp 1189 1276 1361
mp 1107 1183 1362
mp 1073 1101 1363
* 127 5
= 1079 1365
imp 1366 89
all 1367
imp 1368 89
imp 121 1369
imp 902 1370
* 992 17
+ 1372 1
= 1373 998
imp 1374 89
all 1375
imp 1376 89
imp 108 1377
imp 997 1378
all 1379
= 1007 112
imp 1381 89
all 1382
imp 1383 89
* 1006 17
+ 1385 1
= 1386 148
imp 1387 89
all 1388
imp 1389 89
imp 108 1390
imp 1384 1391
all 1392
all 1393
spec 157 283 927
spec 1394 17 1395
spec 1380 5 1396
spec 1371 1 1397
mp 884 1398 927
mp 108 1399 927
mp 1069 1364 1400
intro 1401
intro 1402
intro 1403
gen 1404
gen 1405
gen 1406
gen 1407
mp 897 1063 1408
intro 1409
* 283 810
s 1411
= 169 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 17
= 817 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
* 283 519
s 1426
= 7 1427
imp 1428 89
all 1429
imp 1430 89
* 1 1427
+ 1432 5
= 690 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1431 1438
imp 1439 89
imp 1440 108
imp 1425 1441
all 1442
all 1443
imp 363 1444
all 1445
* 561 519
s 1447
= 665 1448
imp 1449 89
all 1450
imp 1451 89
* 1 1448
+ 1453 112
= 690 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1452 1459
imp 1460 89
* 561 364
s 1462
= 7 1463
imp 1464 89
all 1465
imp 1466 89
* 1 1463
+ 1468 5
= 512 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1467 1474
imp 1475 89
imp 1476 121
imp 1461 1477
* 563 690
s 1479
= 169 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 17
= 810 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
* 563 512
s 1494
= 7 1495
imp 1496 89
all 1497
imp 1498 89
* 1 1495
+ 1500 5
= 519 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1499 1506
imp 1507 89
imp 1508 108
imp 1493 1509
all 1510
spec 1445 17 927
mp 991 1512 1048
spec 1511 5 1513
spec 1478 1 1514
mp 787 1515 927
mp 624 1516 927
intro 1517
= 7 127
imp 1519 89
all 1520
imp 1521 89
s 283
* 1523 810
s 1524
= 169 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 17
= 817 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
* 1523 519
s 1539
= 7 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 5
= 690 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1553 108
imp 1538 1554
all 1555
all 1556
imp 1522 1557
imp 1445 1558
all 1559
= 2 112
imp 1561 89
all 1562
imp 1563 89
* 51 690
s 1565
= 169 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 17
= 810 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
= 7 744
imp 1580 89
all 1581
imp 1582 89
+ 749 5
= 519 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
imp 1591 108
imp 1579 1592
all 1593
all 1594
imp 1564 1595
ind 1445
= 25 0
imp 1598 89
all 1599
imp 1600 89
= 113 0
imp 1602 89
all 1603
imp 1604 89
imp 97 121
imp 1605 1606
= 128 17
imp 1608 89
all 1609
imp 1610 89
imp 108 635
imp 1611 1612
all 1613
spec 125 5 927
spec 1614 0 1615
spec 1607 1 1616
= 17 1
imp 1618 121
spec 110 5 927
spec 1619 0 1620
= 216 1566
imp 1622 89
all 1623
imp 1624 89
+ 1571 0
= 810 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
* 51 810
s 1634
= 665 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 112
= 817 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
= 7 1635
imp 1649 89
all 1650
imp 1651 89
+ 1640 5
= 817 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 1618
imp 1648 1661
* 51 817
s 1663
= 169 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 17
= 793 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
= 7 1664
imp 1678 89
all 1679
imp 1680 89
+ 1669 5
= 793 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1681 1687
imp 1688 89
imp 1689 104
imp 1677 1690
all 1691
* 283 793
s 1693
= 169 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 17
= 800 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
= 7 1694
imp 1708 89
all 1709
imp 1710 89
+ 1699 5
= 800 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1719 104
imp 1707 1720
all 1721
all 1722
v n13
= 1724 462
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 460 1729
imp 1730 89
= 1724 617
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 616 1736
imp 1737 89
imp 1738 104
imp 1731 1739
all 1740
all 1741
all 1742
spec 630 690 927
spec 1743 519 1744
spec 1723 0 1745
spec 1692 5 1746
spec 1662 0 1747
mp 1579 1748 927
mp 1633 1749 927
mp 731 1621 1750
mp 1601 1617 1751
= 2 0
imp 1753 89
all 1754
imp 1755 89
imp 97 97
imp 1756 1757
= 2 17
imp 1759 89
all 1760
imp 1761 89
imp 108 97
imp 1762 1763
all 1764
spec 125 0 927
spec 1765 0 1766
spec 1758 1 1767
spec 92 0 927
mp 1756 1768 1769
= 0 1
imp 1771 97
spec 110 0 927
spec 1772 1 1773
= 1 5
* 51 519
s 1776
= 169 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 17
= 690 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
= 7 1777
imp 1791 89
all 1792
imp 1793 89
+ 1782 5
= 690 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 104
imp 1790 1803
= 7 1566
imp 1805 89
all 1806
imp 1807 89
+ 1571 5
= 810 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 104
imp 1579 1817
all 1818
= 7 1412
imp 1820 89
all 1821
imp 1822 89
+ 1417 5
= 817 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
imp 1831 104
imp 1425 1832
all 1833
all 1834
= 793 462
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 460 1840
imp 1841 89
= 793 617
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 616 1847
imp 1848 89
imp 1849 104
imp 1842 1850
all 1851
all 1852
all 1853
spec 630 512 927
spec 1854 364 1855
spec 1835 0 1856
spec 1819 1 1857
spec 1804 0 1858
mp 1591 1859 927
mp 757 1860 927
refl 1
law 1862
subst 1775 1 0 1861 1863
mp 1771 1774 1864
mp 97 1770 1865
mp 97 1752 1866
intro 1867
intro 1868
gen 1869
gen 1870
intro 1871
mp 1596 1597 1872
* 561 817
s 1874
= 7 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 5
= 793 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
imp 1888 89
all 1889
* 168 793
s 1891
= 7 1892
imp 1893 89
all 1894
imp 1895 89
* 1 1892
+ 1897 5
= 800 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1896 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
= 1724 318
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 307 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
all 1918
spec 335 810 927
spec 1919 690 1920
spec 1908 17 1921
= 7 812
imp 1923 89
all 1924
imp 1925 89
+ 818 5
= 817 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1926 1932
imp 1933 89
imp 1934 89
all 1935
* 168 817
s 1937
= 7 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 5
= 793 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
= 800 318
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 307 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
all 1964
spec 335 690 927
spec 1965 519 1966
spec 1954 112 1967
= 665 844
imp 1969 89
all 1970
imp 1971 89
+ 849 112
= 817 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
= 562 829
imp 1981 89
all 1982
imp 1983 89
+ 834 127
= 800 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1984 1990
imp 1991 89
= 169 795
imp 1993 89
all 1994
imp 1995 89
+ 801 17
= 800 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1996 2002
imp 2003 89
= 993 810
imp 2005 89
all 2006
imp 2007 89
* 992 800
s 2009
= 665 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 112
= 1724 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
* 992 817
s 2024
= 169 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 17
= 793 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
s 992
* 2039 800
s 2040
= 788 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 364
= 1724 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
* 2039 817
s 2055
= 7 2056
imp 2057 89
all 2058
imp 2059 89
* 1 2056
+ 2061 5
= 793 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2060 2067
imp 2068 89
+ 364 1
= 2070 5
imp 2071 89
all 2072
imp 2073 89
imp 117 2074
imp 2069 2075
imp 2054 2076
imp 2038 2077
imp 2023 2078
imp 2008 2079
= 1007 817
imp 2081 89
all 2082
imp 2083 89
* 1006 1724
s 2085
= 562 2086
imp 2087 89
all 2088
imp 2089 89
v n14
* 1 2086
+ 2092 127
= 2091 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2090 2098
imp 2099 89
* 1006 793
s 2101
= 665 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 112
= 800 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
s 1006
* 2116 1724
s 2117
= 169 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 17
= 2091 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
* 2116 793
s 2132
= 7 2133
imp 2134 89
all 2135
imp 2136 89
* 1 2133
+ 2138 5
= 800 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2137 2144
imp 2145 89
imp 2146 858
imp 2131 2147
imp 2115 2148
imp 2100 2149
imp 2084 2150
all 2151
= 1025 793
imp 2153 89
all 2154
imp 2155 89
* 1024 2091
s 2157
= 788 2158
imp 2159 89
all 2160
imp 2161 89
v n15
* 1 2158
+ 2164 364
= 2163 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2162 2170
imp 2171 89
* 1024 800
s 2173
= 665 2174
imp 2175 89
all 2176
imp 2177 89
* 1 2174
+ 2179 112
= 1724 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2178 2185
imp 2186 89
s 1024
* 2188 2091
s 2189
= 169 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 17
= 2163 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
* 2188 800
s 2204
= 7 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 5
= 1724 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
= 2070 112
imp 2219 89
all 2220
imp 2221 89
imp 2222 108
imp 2218 2223
imp 2203 2224
imp 2187 2225
imp 2172 2226
imp 2156 2227
all 2228
all 2229
s 810
+ 2231 1
= 2232 800
imp 2233 89
all 2234
imp 2235 89
* 2231 2163
s 2237
= 562 2238
imp 2239 89
all 2240
imp 2241 89
v n16
* 1 2238
+ 2244 127
= 2243 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2242 2250
imp 2251 89
* 2231 1724
s 2253
= 665 2254
imp 2255 89
all 2256
imp 2257 89
* 1 2254
+ 2259 112
= 2091 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
s 2231
* 2268 2163
s 2269
= 169 2270
imp 2271 89
all 2272
imp 2273 89
* 1 2270
+ 2275 17
= 2243 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2274 2281
imp 2282 89
* 2268 1724
s 2284
= 7 2285
imp 2286 89
all 2287
imp 2288 89
* 1 2285
+ 2290 5
= 2091 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2289 2296
imp 2297 89
imp 2298 858
imp 2283 2299
imp 2267 2300
imp 2252 2301
imp 2236 2302
all 2303
all 2304
all 2305
= 788 1724
imp 2307 89
all 2308
imp 2309 89
* 563 2243
s 2311
= 562 2312
imp 2313 89
all 2314
imp 2315 89
v n17
* 1 2312
+ 2318 127
= 2317 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2316 2324
imp 2325 89
* 563 2091
s 2327
= 665 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 112
= 2163 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
* 827 2243
s 2342
= 169 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 17
= 2317 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
* 827 2091
s 2357
= 7 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 5
= 2163 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 858
imp 2356 2372
imp 2341 2373
imp 2326 2374
imp 2310 2375
all 2376
all 2377
all 2378
all 2379
spec 2380 127 927
spec 2306 5 2381
spec 2230 1 2382
spec 2152 112 2383
spec 2080 17 2384
mp 792 2385 927
mp 2004 2386 927
mp 1934 2387 927
mp 1992 2388 927
mp 1980 2389 927
= 7 2025
imp 2391 89
all 2392
imp 2393 89
+ 2030 5
= 793 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 2402 121
imp 2023 2403
= 169 2086
imp 2405 89
all 2406
imp 2407 89
+ 2092 17
= 2091 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2408 2414
imp 2415 89
= 7 2102
imp 2417 89
all 2418
imp 2419 89
+ 2107 5
= 800 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
imp 2428 108
imp 2416 2429
all 2430
= 2070 690
imp 2432 89
all 2433
imp 2434 89
= 2070 563
imp 2436 89
all 2437
imp 2438 89
+ 512 1
= 2440 992
imp 2441 89
all 2442
imp 2443 89
= 993 5
imp 2445 89
all 2446
imp 2447 89
= 2440 5
imp 2449 89
all 2450
imp 2451 89
imp 2448 2452
imp 2444 2453
+ 519 1
= 2455 17
imp 2456 89
all 2457
imp 2458 89
= 2455 5
imp 2460 89
all 2461
imp 2462 89
imp 108 2463
imp 2459 2464
all 2465
spec 125 127 927
spec 2466 561 2467
spec 2454 519 2468
spec 102 127 927
mp 2439 2469 2470
mp 792 2471 927
mp 2435 927 2472
spec 2431 5 2473
spec 2404 1 2474
mp 2004 2475 927
mp 1934 2476 927
mp 108 2390 2477
mp 132 927 2478
intro 2479
gen 2480
mp 1936 1968 2481
intro 2482
dne 2483
mp 117 927 2484
intro 2485
gen 2486
mp 1890 1922 2487
intro 2488
dne 2489
intro 2490
intro 2491
gen 2492
gen 2493
intro 2494
intro 2495
gen 2496
mp 1560 1873 2497
mp 1446 1518 2498
intro 2499
intro 2500
intro 2501
intro 2502
intro 2503
gen 2504
gen 2505
gen 2506
gen 2507
gen 2508
gen 2509
gen 2510
mp 880 1410 2511
intro 2512
intro 927
gen 2514
gen 2515
mp 742 2513 2516
intro 2517
imp 1771 89
imp 2519 229
imp 97 2520
spec 210 0 927
spec 2521 1 2522
spec 97 1 927
mp 97 2523 2524
= 48 17
imp 2526 89
all 2527
imp 2528 89
spec 721 5 927
subst 416 1 0 927 927
mp 2529 2530 2531
mp 731 927 2532
intro 2533
refl 0
law 2535
subst 191 0 1 927 2536
mp 191 2534 2537
intro 2538
mp 2519 2525 2539
mp 229 927 2540
spec 729 1 927
spec 728 5 2542
mp 268 2543 927
mp 732 2544 927
mp 204 2541 2545
intro 2546
intro 2547
intro 2548
gen 2549
gen 2550
mp 739 2518 2551
intro 2552
+ 148 1
= 2554 17
imp 2555 89
all 2556
imp 2557 89
= 113 148
imp 2559 89
all 2560
imp 2561 89
= 128 146
imp 2563 89
all 2564
imp 2565 89
= 147 5
imp 2567 89
all 2568
imp 2569 89
imp 2570 635
imp 2566 2571
= 2070 17
imp 2573 89
all 2574
imp 2575 89
imp 108 2074
imp 2576 2577
all 2578
spec 125 17 927
spec 2579 70 2580
spec 2572 5 2581
= 128 1365
imp 2583 89
all 2584
imp 2585 89
imp 229 2586
spec 259 17 927
spec 2587 1 2588
mp 191 927 2537
intro 2590
mp 2519 2525 2591
mp 229 2589 2592
mp 2562 2582 2593
= 148 1
imp 2595 2570
spec 110 70 927
spec 2596 5 2597
mp 723 2598 927
mp 2558 2594 2599
intro 2600
* 17 0
mul0 17
law 2603
= 148 238
refl 70
law 2606
subst 2605 1 0 927 2607
subst 2595 2602 0 2604 2608
= 1 148
subst 2610 70 5 927 2607
subst 1618 70 0 2609 2611
mp 731 927 2612
intro 2613
mp 192 2601 2614
mp 117 927 2615
intro 2616
gen 2617
mp 725 927 2618
intro 2619
dne 2620
intro 2621
intro 2622
gen 2623
gen 2624
mp 730 2553 2625
intro 2626
spec 49 1 927
* 0 5
= 1 2629
refl 48
law 2631
subst 2630 48 5 927 2632
subst 1618 48 0 2628 2633
mp 731 927 2634
intro 2635
gen 2636
mp 719 927 2637
intro 2638
dne 2639
intro 2640
gen 2641
mp 722 2627 2642
intro 2643
imp 363 268
imp 229 2645
all 2646
+ 364 17
+ 2648 1
= 2649 5
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2647 2654
imp 2655 89
imp 2656 89
imp 229 2657
imp 2658 89
imp 2659 89
all 2660
+ 512 112
+ 2662 1
= 2663 5
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 271 2668
imp 2669 89
imp 2670 89
imp 229 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
spec 281 113 927
spec 2676 5 2677
* 563 5
s 2679
= 562 2680
imp 2681 89
all 2682
imp 2683 89
* 1 2680
+ 2685 127
= 17 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2684 2691
imp 2692 89
= 169 519
imp 2694 89
all 2695
imp 2696 89
* 168 690
s 2698
= 7 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 5
= 810 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
imp 2712 325
imp 2697 2713
all 2714
all 2715
imp 2716 89
imp 2693 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 699 650
imp 683 2726
all 2727
all 2728
imp 2729 89
all 2730
= 8 364
imp 2732 89
all 2733
imp 2734 89
imp 2735 268
imp 229 2736
all 2737
imp 2712 650
imp 2697 2739
all 2740
all 2741
imp 2742 89
all 2743
imp 2744 89
imp 2452 2745
imp 2738 2746
imp 229 2747
* 168 810
s 2749
= 7 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 5
= 817 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
imp 2763 650
imp 511 2764
all 2765
all 2766
imp 2767 89
all 2768
imp 2769 89
imp 2463 2770
imp 271 2771
imp 229 2772
all 2773
+ 690 1
= 2775 5
imp 2776 89
all 2777
imp 2778 89
= 793 521
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 518 2784
imp 2785 89
imp 2786 650
imp 511 2787
all 2788
all 2789
imp 2790 89
all 2791
imp 2792 89
imp 2779 2793
imp 271 2794
imp 229 2795
all 2796
all 2797
spec 663 127 927
spec 2798 112 2799
spec 2774 17 2800
spec 2748 1 2801
mp 229 2802 927
mp 2647 2803 927
= 2070 2648
imp 2805 89
all 2806
imp 2807 89
= 2440 2662
imp 2809 89
all 2810
imp 2811 89
imp 2667 2452
imp 2812 2813
+ 127 5
spec 2466 2815 2467
spec 2814 1 2816
= 2815 2815
spec 2806 5 927
refl 2815
law 2820
mp 2818 2819 2821
intro 2822
mp 2808 2817 2823
mp 2653 2824 927
mp 2074 2804 2825
* 992 5
s 2827
= 788 2828
imp 2829 89
all 2830
imp 2831 89
* 1 2828
+ 2833 364
= 17 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2832 2839
imp 2840 89
= 169 690
imp 2842 89
all 2843
imp 2844 89
imp 2763 325
imp 2845 2846
all 2847
all 2848
imp 2849 89
imp 2841 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
s 1074
= 562 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 127
= 5 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
= 7 381
imp 2873 89
all 2874
imp 2875 89
* 1 381
+ 2877 5
= 127 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
= 112 2878
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2876 2890
imp 2891 89
imp 2885 2892
imp 2697 2893
all 2894
all 2895
imp 2896 89
imp 2872 2897
imp 2898 89
imp 2899 89
all 2900
imp 2735 416
imp 229 2902
all 2903
= 8 512
imp 2905 89
all 2906
imp 2907 89
imp 2908 497
imp 229 2909
all 2910
* 992 127
s 2912
= 169 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 17
= 5 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
= 364 521
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 518 2931
imp 2932 89
imp 2933 535
imp 2845 2934
all 2935
all 2936
imp 2937 89
imp 2926 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 264 2943
imp 2911 2944
imp 493 2945
imp 264 368
imp 229 2947
all 2948
= 169 384
imp 2950 89
all 2951
imp 2952 89
* 1 384
+ 2954 17
= 5 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
= 512 692
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 689 2967
imp 2968 89
= 112 692
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 689 2974
imp 2975 89
imp 2969 2976
imp 511 2977
all 2978
all 2979
imp 2980 89
imp 2962 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 363 2986
imp 2949 2987
imp 359 2988
all 2989
spec 551 1 927
spec 550 5 2991
spec 2990 112 2992
spec 2946 17 2993
mp 225 2994 927
mp 2904 2995 927
= 2663 17
imp 2997 89
all 2998
imp 2999 89
= 113 2662
imp 3001 89
all 3002
imp 3003 89
+ 519 127
= 128 3005
imp 3006 89
all 3007
imp 3008 89
+ 3005 1
= 3010 5
imp 3011 89
all 3012
imp 3013 89
imp 3014 635
imp 3009 3015
spec 2579 2648 2580
spec 3016 5 3017
+ 17 364
= 3019 2648
spec 3002 364 927
+ 1 112
= 113 3022
spec 15 17 927
spec 3023 364 3024
mp 3020 3021 3025
intro 3026
mp 3004 3018 3027
mp 3000 3028 927
mp 117 2996 3029
* 1006 5
s 3031
= 993 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 512
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
= 169 810
imp 3046 89
all 3047
imp 3048 89
imp 1951 325
imp 3049 3050
all 3051
all 3052
imp 3053 89
imp 3045 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
spec 3060 1 927
imp 2712 2892
imp 2697 3064
all 3065
all 3066
imp 3067 89
imp 2872 3068
imp 3069 89
spec 2853 17 927
mp 2872 927 927
= 665 690
imp 3073 89
all 3074
imp 3075 89
= 7 774
imp 3077 89
all 3078
imp 3079 89
+ 779 5
= 364 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
= 127 3081
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3080 3093
imp 3094 89
imp 3088 3095
imp 3076 3096
= 364 692
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 689 3102
imp 3103 89
imp 2969 3104
imp 3049 3105
all 3106
spec 3107 5 927
spec 3097 1 3108
mp 2697 3109 927
imp 1831 3088
imp 3076 3111
imp 1951 2969
imp 3049 3113
all 3114
spec 3115 5 927
spec 3112 1 3116
mp 2697 3117 927
mp 2712 3118 927
mp 2885 3110 3119
intro 3120
intro 3121
gen 3122
gen 3123
mp 3067 3072 3124
intro 3125
mp 3070 3071 3126
intro 3127
mp 2855 3063 3128
intro 3129
intro 3130
mp 2896 927 927
intro 3132
intro 3133
mp 2898 927 3134
intro 3135
dne 3136
mp 2896 3131 3137
intro 3138
intro 3072
intro 3140
mp 2898 927 3141
intro 3142
dne 3143
mp 2872 3139 3144
intro 3145
mp 2899 3146 927
mp 3062 927 3147
intro 3148
gen 3149
mp 2901 3030 3150
intro 3151
dne 3152
mp 2858 927 3153
intro 3154
gen 3155
mp 2731 2826 3156
intro 3157
dne 3158
intro 3159
mp 2653 927 927
intro 3161
intro 3162
mp 2655 927 3163
intro 3164
dne 3165
mp 2653 3160 3166
intro 3167
mp 2647 927 927
intro 3169
intro 3170
mp 2655 927 3171
intro 3172
dne 3173
mp 2647 3168 3174
intro 3175
mp 2656 927 927
intro 3177
intro 3178
mp 2658 927 3179
intro 3180
dne 3181
mp 2656 3176 3182
intro 3183
mp 229 927 927
intro 3185
intro 3186
mp 2658 927 3187
intro 3188
dne 3189
mp 229 3184 3190
intro 3191
mp 2659 3192 927
mp 2725 927 3193
intro 3194
gen 3195
mp 2661 2678 3196
intro 3197
dne 3198
gen 3199
gen 3200
gen 3201
gen 3202
mp 716 2644 3203
intro 3204
= 169 127
imp 3206 89
all 3207
imp 3208 89
imp 699 2892
imp 3209 3210
all 3211
all 3212
imp 3213 89
all 3214
imp 3215 89
imp 264 3216
all 3217
= 25 17
imp 3219 89
all 3220
imp 3221 89
spec 3217 5 927
spec 92 5 927
mp 3222 3223 3224
intro 3225
= 169 561
imp 3227 89
all 3228
imp 3229 89
imp 3230 3210
all 3231
all 3232
imp 3233 89
all 3234
imp 3235 89
imp 423 3236
imp 3217 3237
all 3238
= 169 0
imp 3240 89
all 3241
imp 3242 89
imp 3243 651
all 3244
all 3245
imp 3246 89
all 3247
imp 3248 89
imp 1762 3249
ind 3217
= 512 2878
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 2876 3256
imp 3257 89
= 0 318
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 307 3263
imp 3264 89
imp 3258 3265
imp 3243 3266
all 3267
all 3268
spec 3247 0 927
= 169 17
imp 3271 89
all 3272
imp 3273 89
spec 181 5 927
= 665 0
imp 3276 89
all 3277
imp 3278 89
= 665 5
imp 3280 89
all 3281
imp 3282 89
imp 97 3283
imp 3279 3284
= 562 17
imp 3286 89
all 3287
imp 3288 89
= 562 5
imp 3290 89
all 3291
imp 3292 89
imp 108 3293
imp 3289 3294
all 3295
spec 125 6 927
spec 3296 0 3297
spec 3285 5 3298
mp 3243 3299 927
spec 97 5 927
mp 1762 3300 3301
mp 3274 3275 3302
intro 3303
dne 3304
intro 3305
intro 3306
gen 3307
gen 3308
mp 3269 3270 3309
intro 3310
intro 3311
mp 3250 3251 3312
mp 264 927 927
= 169 563
imp 3315 89
all 3316
imp 3317 89
imp 2712 535
imp 3318 3319
all 3320
all 3321
imp 3322 89
all 3323
imp 3324 89
= 519 3081
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3080 3330
imp 3331 89
imp 3332 89
all 3333
imp 699 89
all 3335
imp 3336 89
= 810 318
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 307 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
all 3347
spec 335 364 927
spec 3348 127 3349
spec 3337 5 3350
= 169 992
imp 3352 89
all 3353
imp 3354 89
imp 2763 2976
imp 3355 3356
all 3357
all 3358
imp 3359 89
all 3360
imp 3361 89
= 169 1463
imp 3363 89
all 3364
imp 3365 89
+ 1468 17
= 5 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3104 2976
imp 683 3375
all 3376
all 3377
imp 3378 89
imp 3374 3379
imp 3380 89
imp 3381 89
all 3382
= 216 364
imp 3384 89
all 3385
imp 3386 89
= 59 512
imp 3388 89
all 3389
imp 3390 89
imp 2735 3391
imp 229 3392
all 3393
= 169 1495
imp 3395 89
all 3396
imp 3397 89
+ 1500 17
= 5 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
= 512 2705
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 2703 3411
imp 3412 89
= 112 2705
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 2703 3418
imp 3419 89
imp 3413 3420
imp 2697 3421
all 3422
all 3423
imp 3424 89
imp 3406 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 2735 3430
imp 3394 3431
imp 3387 3432
= 216 512
imp 3434 89
all 3435
imp 3436 89
= 59 519
imp 3438 89
all 3439
imp 3440 89
imp 264 3441
imp 229 3442
all 3443
= 169 1427
imp 3445 89
all 3446
imp 3447 89
+ 1432 17
= 5 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
= 519 2756
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 2754 3461
imp 3462 89
= 112 2756
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 2754 3468
imp 3469 89
imp 3463 3470
imp 511 3471
all 3472
all 3473
imp 3474 89
imp 3456 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 2908 3480
imp 3444 3481
imp 3437 3482
all 3483
= 690 521
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 518 3489
imp 3490 89
imp 3491 535
imp 511 3492
all 3493
all 3494
imp 3495 89
imp 507 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 264 3501
imp 500 3502
imp 493 3503
all 3504
all 3505
spec 551 5 927
spec 3506 112 3507
spec 3484 17 3508
spec 3433 1 3509
mp 359 3510 927
= 8 519
imp 3512 89
all 3513
imp 3514 89
imp 3515 3391
imp 229 3516
spec 3517 1 927
mp 229 3518 927
= 128 512
imp 3520 89
all 3521
imp 3522 89
= 25 364
imp 3524 89
all 3525
imp 3526 89
imp 2074 108
imp 3527 3528
spec 125 1 927
spec 124 112 3530
spec 3529 364 3531
mp 363 3532 927
mp 3523 3533 927
mp 2908 3519 3534
intro 3535
intro 3536
gen 3537
mp 371 3511 3538
= 2455 127
imp 3540 89
all 3541
imp 3542 89
= 25 690
imp 3544 89
all 3545
imp 3546 89
imp 2779 108
imp 3547 3548
spec 124 512 3530
spec 3549 112 3550
= 7 1448
imp 3552 89
all 3553
imp 3554 89
+ 1453 5
= 690 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3555 3561
imp 3562 89
= 8 690
imp 3564 89
all 3565
imp 3566 89
imp 3563 3567
= 8 810
imp 3569 89
all 3570
imp 3571 89
imp 2712 3572
all 3573
= 817 318
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 307 3579
imp 3580 89
= 8 817
imp 3582 89
all 3583
imp 3584 89
imp 3581 3585
all 3586
all 3587
spec 556 512 927
spec 3588 364 3589
spec 3574 17 3590
spec 3568 1 3591
mp 3332 3592 927
mp 3515 3551 3593
mp 3543 3594 927
mp 363 3539 3595
= 169 1006
imp 3597 89
all 3598
imp 3599 89
imp 1951 3420
imp 3600 3601
all 3602
all 3603
imp 3604 89
all 3605
imp 3606 89
spec 3605 1 927
= 5 364
imp 3609 89
= 665 519
imp 3611 89
all 3612
imp 3613 89
* 283 690
s 3615
= 7 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 5
= 512 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
= 127 3622
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 3620 3634
imp 3635 89
imp 3629 3636
imp 3614 3637
= 364 2756
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 2754 3643
imp 3644 89
imp 3463 3645
imp 2845 3646
all 3647
spec 3648 5 927
spec 3638 1 3649
mp 683 3650 927
* 283 817
s 3652
= 7 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 5
= 793 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 3629
imp 3614 3667
imp 1905 3463
imp 2845 3669
all 3670
spec 3671 5 927
spec 3668 1 3672
mp 683 3673 927
mp 2763 3674 927
mp 3104 3651 3675
intro 3676
= 25 512
imp 3678 89
all 3679
imp 3680 89
imp 1618 89
imp 3682 3283
imp 121 3683
spec 210 5 927
spec 3684 364 3685
= 665 6
imp 3687 89
all 3688
imp 3689 89
imp 3690 121
spec 252 5 927
spec 3691 364 3692
mp 3355 3693 927
mp 3681 3686 3694
mp 3610 3695 927
mp 683 3677 3696
mp 2976 927 3697
intro 3698
* 6 690
s 3700
= 169 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 17
= 127 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
subst 941 5 364 927 943
* 992 810
s 3716
= 7 3717
imp 3718 89
all 3719
imp 3720 89
* 1 3717
+ 3722 5
= 817 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3721 3728
imp 3729 89
* 1006 690
s 3731
= 7 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 5
= 127 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
= 562 3717
imp 3746 89
all 3747
imp 3748 89
+ 3722 127
= 817 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3749 3755
imp 3756 89
* 1006 817
s 3758
= 788 3759
imp 3760 89
all 3761
imp 3762 89
* 1 3759
+ 3764 364
= 793 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3763 3770
imp 3771 89
= 7 3759
imp 3773 89
all 3774
imp 3775 89
+ 3764 5
= 793 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3776 3782
imp 3783 89
= 127 1
imp 3784 3785
imp 3772 3786
* 1024 793
s 3788
= 169 3789
imp 3790 89
all 3791
imp 3792 89
* 1 3789
+ 3794 17
= 800 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3793 3800
imp 3801 89
= 7 3789
imp 3803 89
all 3804
imp 3805 89
+ 3794 5
= 800 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3806 3812
imp 3813 89
imp 3814 104
imp 3802 3815
all 3816
* 283 800
s 3818
= 169 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 17
= 1724 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
= 7 3819
imp 3833 89
all 3834
imp 3835 89
+ 3824 5
= 1724 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 3844 104
imp 3832 3845
all 3846
all 3847
= 2091 462
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 460 3853
imp 3854 89
= 2091 617
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 616 3860
imp 3861 89
imp 3862 104
imp 3855 3863
all 3864
all 3865
all 3866
spec 630 810 927
spec 3867 690 3868
spec 3848 364 3869
spec 3817 112 3870
spec 3787 1 3871
mp 3757 3872 927
mp 3730 3873 927
subst 3745 112 1 3874 927
intro 3875
* 6 817
s 3877
= 169 3878
imp 3879 89
all 3880
imp 3881 89
* 1 3878
+ 3883 17
= 793 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3882 3889
imp 3890 89
= 1 512
refl 364
law 3893
subst 3892 364 5 3715 3894
subst 3891 5 364 3895 927
mp 3730 3876 3896
subst 3714 364 5 3715 3897
mp 2976 927 3898
intro 3899
mp 3610 3699 3900
intro 3901
dne 3902
intro 3903
intro 3904
gen 3905
gen 3906
mp 3359 3608 3907
intro 3908
intro 3909
mp 3378 927 927
intro 3911
intro 3912
mp 3380 927 3913
intro 3914
dne 3915
mp 3378 3910 3916
intro 3917
mp 3374 927 927
intro 3919
intro 3920
mp 3380 927 3921
intro 3922
dne 3923
mp 3374 3918 3924
intro 3925
mp 3381 3926 927
mp 3607 927 3927
intro 3928
gen 3929
mp 3383 3596 3930
intro 3931
dne 3932
mp 3362 927 3933
intro 3934
gen 3935
mp 3334 3351 3936
intro 3937
dne 3938
mp 3325 927 3939
intro 3940
gen 3941
mp 3215 3314 3942
intro 3943
dne 3944
intro 3945
= 25 168
imp 3947 89
all 3948
imp 3949 89
imp 186 108
imp 3950 3951
spec 124 193 3530
spec 3952 17 3953
spec 102 1 927
mp 102 3954 3955
mp 423 3956 927
mp 264 3946 3957
intro 3958
intro 3959
gen 3960
mp 3239 3313 3961
mp 3218 3226 3962
intro 3963
intro 3964
intro 3965
gen 3966
gen 3967
gen 3968
gen 3969
mp 664 3205 3970
intro 3971
+ 470 5
= 3973 364
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 616 3978
imp 3979 89
+ 470 17
= 3981 364
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 460 3986
imp 3987 89
= 665 1463
imp 3989 89
all 3990
imp 3991 89
* 1463 1
+ 3993 112
= 3994 512
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
+ 3993 5
= 4002 512
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 1467 4007
imp 4008 89
imp 4009 1618
imp 4001 4010
* 1495 1
+ 4012 17
= 4013 519
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 3398 4018
imp 4019 89
+ 4012 5
= 4021 519
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 1499 4026
imp 4027 89
imp 4028 104
imp 4020 4029
all 4030
= 587 690
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 586 4036
imp 4037 89
= 289 690
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 287 4043
imp 4044 89
imp 4045 104
imp 4038 4046
all 4047
all 4048
spec 606 127 927
spec 4049 302 4050
spec 4031 5 4051
spec 4011 1 4052
imp 1476 4009
* 514 1
+ 4055 5
= 4056 519
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 518 4061
imp 4062 89
imp 528 4063
all 4064
= 690 318
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 307 4070
imp 4071 89
= 309 690
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 307 4077
imp 4078 89
imp 4072 4079
all 4080
all 4081
spec 611 127 927
spec 4082 112 4083
spec 4065 17 4084
spec 4054 5 4085
mp 469 4086 927
mp 3988 4053 4087
spec 4054 1 4085
mp 624 4089 927
mp 3980 4088 4090
intro 4091
intro 4092
gen 4093
gen 4094
gen 4095
gen 4096
gen 4097
mp 631 3972 4098
intro 4099
mp 307 927 927
intro 4101
intro 4102
mp 324 927 4103
intro 4104
dne 4105
mp 307 927 4106
mp 322 927 927
intro 4108
intro 4109
mp 324 927 4110
intro 4111
dne 4112
spec 3983 1 927
* 428 5
+ 4115 17
= 4116 1
= 1 364
refl 127
law 4119
subst 4118 127 318 927 4120
= 4116 42
= 470 461
spec 66 303 927
spec 4123 1 4124
refl 309
law 4126
subst 4122 308 317 4125 4127
subst 4117 318 127 4121 4128
mp 310 4114 4129
intro 4130
mp 3985 927 4131
intro 4132
gen 4133
mp 321 4113 4134
intro 4135
dne 4136
mp 313 4107 4137
intro 4138
intro 4139
gen 4140
gen 4141
gen 4142
gen 4143
mp 612 4100 4144
intro 4145
imp 573 89
all 4147
= 112 17
+ 568 17
= 569 4150
= 1324 3022
= 127 112
imp 4152 4153
+ 1 364
= 4155 13
= 364 5
imp 4156 4157
all 4158
spec 46 112 927
spec 4159 17 4160
spec 4154 568 4161
* 563 17
+ 4163 127
= 4164 1
= 512 1
* 563 1
+ 4167 112
+ 4163 112
= 4168 4169
imp 264 1618
imp 121 4171
spec 214 5 927
spec 4172 1 4173
= 665 563
imp 4175 89
all 4176
imp 4177 89
= 562 992
imp 4179 89
all 4180
imp 4181 89
+ 2679 112
= 4183 512
+ 4167 127
= 4185 512
imp 4186 204
imp 4184 4187
imp 4182 4188
= 788 1006
imp 4190 89
all 4191
imp 4192 89
+ 2827 127
= 4194 519
* 992 1
+ 4196 364
= 4197 519
imp 4198 204
imp 4195 4199
imp 4193 4200
all 4201
= 993 1024
imp 4203 89
all 4204
imp 4205 89
+ 3031 364
= 4207 690
* 1006 1
+ 4209 17
= 4210 690
imp 4211 204
imp 4208 4212
imp 4206 4213
all 4214
all 4215
= 562 2231
imp 4217 89
all 4218
imp 4219 89
* 1024 5
+ 4221 112
= 4222 810
* 1024 1
+ 4224 17
= 4225 810
imp 4226 204
imp 4223 4227
imp 4220 4228
all 4229
all 4230
all 4231
= 569 817
= 572 817
imp 4234 204
imp 4233 4235
imp 567 4236
all 4237
all 4238
all 4239
all 4240
spec 581 364 927
spec 4241 127 4242
spec 4232 17 4243
spec 4216 112 4244
spec 4202 1 4245
spec 4189 5 4246
mp 4178 4247 927
mp 573 4248 927
mp 570 4249 927
mp 108 4174 4250
= 788 992
imp 4252 89
all 4253
imp 4254 89
= 4164 512
= 4168 512
imp 4257 264
imp 4256 4258
imp 4255 4259
= 993 1006
imp 4261 89
all 4262
imp 4263 89
+ 2827 364
= 4265 519
+ 4196 127
= 4267 519
imp 4268 204
imp 4266 4269
imp 4264 4270
all 4271
= 1007 1024
imp 4273 89
all 4274
imp 4275 89
+ 3031 512
= 4277 690
imp 4278 4212
imp 4276 4279
all 4280
all 4281
spec 4232 112 4243
spec 4282 17 4283
spec 4272 5 4284
spec 4260 1 4285
mp 567 4286 927
mp 570 4287 927
mp 573 4288 927
mp 204 4251 4289
subst 941 5 1 4290 943
subst 1775 1 5 4291 1863
refl 4150
law 4293
subst 4170 5 1 4292 4294
= 1 4183
refl 572
law 4297
subst 4296 572 364 927 4298
subst 4166 572 4150 4295 4299
subst 4165 364 4150 4300 927
mp 4151 4162 4301
mp 4149 927 4302
intro 4303
gen 4304
mp 4148 927 4305
intro 4306
dne 4307
mp 37 927 4308
intro 4309
gen 4310
mp 590 927 4311
intro 4312
dne 4313
intro 4314
mp 598 927 927
intro 4316
intro 4317
mp 600 927 4318
intro 4319
dne 4320
mp 598 4315 4321
intro 4322
mp 287 927 927
intro 4324
intro 4325
mp 600 927 4326
intro 4327
dne 4328
mp 287 4323 4329
intro 4330
mp 601 4331 927
intro 4332
mp 591 927 927
intro 4334
intro 4335
mp 593 927 4336
intro 4337
dne 4338
mp 591 4333 4339
intro 4340
mp 586 927 927
intro 4342
intro 4343
mp 593 927 4344
intro 4345
dne 4346
mp 586 4341 4347
intro 4348
mp 594 4349 927
intro 4350
intro 4351
gen 4352
gen 4353
gen 4354
gen 4355
mp 607 4146 4356
intro 4357
s 4164
+ 4359 1
= 4360 4164
imp 4361 89
all 4362
imp 4363 89
spec 181 569 927
+ 4183 1
= 4366 4164
imp 4367 89
all 4368
imp 4369 89
= 4360 4183
imp 4371 89
all 4372
imp 4373 89
* 992 112
+ 4375 364
s 4376
+ 4377 1
+ 1372 127
= 4378 4379
imp 4380 89
all 4381
imp 4382 89
+ 4379 1
= 4384 5
imp 4385 89
all 4386
imp 4387 89
= 4378 5
imp 4389 89
all 4390
imp 4391 89
imp 4388 4392
imp 4383 4393
* 1006 127
+ 4395 512
s 4396
+ 4397 1
= 4398 17
imp 4399 89
all 4400
imp 4401 89
= 4398 5
imp 4403 89
all 4404
imp 4405 89
imp 108 4406
imp 4402 4407
all 4408
s 569
spec 125 4410 927
spec 4409 572 4411
spec 4394 569 4412
+ 4163 563
+ 4414 1
= 4415 4183
imp 4416 89
all 4417
imp 4418 89
= 4360 4414
imp 4420 89
all 4421
imp 4422 89
+ 4375 992
= 4378 4424
imp 4425 89
all 4426
imp 4427 89
+ 4424 1
= 4429 5
imp 4430 89
all 4431
imp 4432 89
imp 4433 4392
imp 4428 4434
+ 568 561
spec 4409 4436 4411
spec 4435 572 4437
+ 4163 561
+ 4439 1
= 4440 4414
imp 4441 89
all 4442
imp 4443 89
= 4360 4439
imp 4445 89
all 4446
imp 4447 89
+ 4375 563
= 4378 4449
imp 4450 89
all 4451
imp 4452 89
+ 4449 1
= 4454 5
imp 4455 89
all 4456
imp 4457 89
imp 4458 4392
imp 4453 4459
+ 568 283
spec 4409 4461 4411
spec 4460 4436 4462
= 4410 4461
= 4359 1
imp 4465 4392
spec 110 4410 927
spec 4466 4461 4467
= 1 4439
addS 568 112
law 4470
refl 4461
law 4472
subst 4469 4461 4410 4471 4473
mp 4464 4468 4474
mp 4448 4463 4475
+ 4163 1
= 4477 4163
imp 4478 89
all 4479
imp 4480 89
+ 4375 1
= 4482 4375
imp 4483 89
all 4484
imp 4485 89
= 788 5
imp 4487 89
all 4488
imp 4489 89
+ 4375 5
= 4454 4491
imp 4492 89
all 4493
imp 4494 89
imp 4490 4495
imp 4486 4496
+ 4395 1
= 4498 4395
imp 4499 89
all 4500
imp 4501 89
+ 4395 17
+ 4503 1
+ 4395 5
= 4504 4505
imp 4506 89
all 4507
imp 4508 89
imp 108 4509
imp 4502 4510
all 4511
* 1024 364
+ 4513 1
= 4514 112
imp 4515 89
all 4516
imp 4517 89
+ 4513 17
+ 4519 1
= 4520 135
imp 4521 89
all 4522
imp 4523 89
imp 108 4524
imp 4518 4525
all 4526
all 4527
spec 144 568 927
spec 4528 568 4529
spec 4512 283 4530
spec 4497 561 4531
spec 92 568 927
mp 4481 4532 4533
mp 567 4534 927
mp 4444 4476 4535
mp 4423 4438 4536
+ 2679 1
= 4538 4183
imp 4539 89
all 4540
imp 4541 89
= 4415 2679
imp 4543 89
all 4544
imp 4545 89
= 4429 1372
imp 4547 89
all 4548
imp 4549 89
= 1373 5
imp 4551 89
all 4552
imp 4553 89
imp 4554 4433
imp 4550 4555
+ 4395 1006
+ 4557 1
= 4558 17
imp 4559 89
all 4560
imp 4561 89
= 4558 5
imp 4563 89
all 4564
imp 4565 89
imp 108 4566
imp 4562 4567
all 4568
spec 125 4436 927
spec 4569 571 4570
spec 4556 572 4571
* 563 168
+ 4573 1
= 4574 2679
imp 4575 89
all 4576
imp 4577 89
= 4415 4573
imp 4579 89
all 4580
imp 4581 89
* 992 283
= 4429 4583
imp 4584 89
all 4585
imp 4586 89
+ 4583 1
= 4588 5
imp 4589 89
all 4590
imp 4591 89
imp 4592 4433
imp 4587 4593
* 561 6
spec 4569 4595 4570
spec 4594 571 4596
= 4436 4595
= 4414 1
imp 4599 4433
spec 110 4436 927
spec 4600 4595 4601
= 1 4573
mulS 561 5
law 4604
refl 4595
law 4606
subst 4603 4595 4436 4605 4607
mp 4598 4602 4608
mp 4582 4597 4609
= 788 563
imp 4611 89
all 4612
imp 4613 89
= 993 992
imp 4615 89
all 4616
imp 4617 89
= 4588 2827
imp 4619 89
all 4620
imp 4621 89
imp 3283 4622
imp 4618 4623
= 1007 1006
imp 4625 89
all 4626
imp 4627 89
= 1386 3031
imp 4629 89
all 4630
imp 4631 89
imp 108 4632
imp 4628 4633
all 4634
* 1024 17
+ 4636 1
= 4637 148
imp 4638 89
all 4639
imp 4640 89
imp 108 4641
imp 1029 4642
all 4643
all 4644
spec 157 561 927
spec 4645 561 4646
spec 4635 6 4647
spec 4624 1 4648
spec 92 561 927
mp 4614 4649 4650
mp 186 4651 927
mp 4578 4610 4652
mp 4546 4572 4653
= 572 572
spec 4540 17 927
mp 4655 4656 4298
intro 4657
mp 4542 4654 4658
mp 4419 4537 4659
mp 4374 4413 4660
= 572 569
= 4183 1
imp 4663 4388
spec 110 572 927
spec 4664 569 4665
= 1 4164
refl 569
law 4668
subst 4667 569 364 927 4669
subst 4663 364 569 4670 927
mp 4662 4666 4671
mp 4370 4661 4672
mp 4364 4365 4673
intro 4674
spec 559 1 927
spec 558 5 4676
mp 733 4677 927
mp 186 4675 4678
intro 4679
dne 4680
intro 4681
intro 4682
intro 4683
gen 4684
gen 4685
gen 4686
gen 4687
gen 4688
gen 4689
mp 582 4358 4690
intro 4691
imp 1775 89
spec 210 1 927
spec 209 5 4694
imp 272 264
spec 206 5 927
spec 4696 1 4697
mp 200 4698 927
mp 204 4695 4699
spec 1619 1 1620
subst 1775 1 5 927 1863
mp 104 4701 4702
mp 108 927 4703
intro 4704
mp 4693 4700 4705
intro 4706
gen 4707
gen 4708
mp 560 4692 4709
intro 4710
+ 5 317
= 4712 127
spec 3525 317 927
* 5 428
+ 17 4715
= 4716 1
= 25 42
spec 15 5 927
spec 4718 317 4719
subst 4717 318 127 4121 4720
mp 4713 4714 4721
intro 4722
mp 3527 927 4723
intro 4724
gen 4725
mp 321 4113 4726
intro 4727
dne 4728
intro 4729
gen 4730
gen 4731
gen 4732
gen 4733
mp 557 4711 4734
intro 4735
* 6 364
s 4737
* 4738 1
* 1463 17
s 4740
= 4739 4741
imp 4742 89
all 4743
imp 4744 89
imp 1522 4745
all 4746
imp 4747 89
all 4748
imp 204 368
imp 229 4750
all 4751
* 6 512
s 4753
* 4754 1
* 774 17
s 4756
= 4755 4757
imp 4758 89
all 4759
imp 4760 89
imp 423 4761
all 4762
imp 4763 89
all 4764
imp 4765 89
imp 4752 4766
imp 359 4767
spec 442 17 927
spec 4768 5 4769
mp 493 4770 927
mp 500 4771 927
+ 1468 112
= 5 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 3992 4778
imp 4779 89
imp 699 2976
imp 683 4781
all 4782
all 4783
imp 4784 89
imp 4780 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
s 4115
* 427 364
+ 4792 17
* 4791 4793
+ 364 4794
= 4795 462
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 460 4800
imp 4801 89
* 1495 112
s 4803
* 1494 519
+ 4805 127
* 4804 4806
+ 519 4807
= 4808 521
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 518 4813
imp 4814 89
imp 528 4815
imp 511 4816
all 4817
all 4818
imp 4819 89
imp 4802 4820
imp 4821 89
s 308
* 302 127
+ 4824 5
* 4823 4825
+ 127 4826
spec 4788 4827 927
= 25 427
imp 4829 89
all 4830
imp 4831 89
imp 121 3690
spec 175 5 927
spec 4833 302 4834
= 128 427
imp 4836 89
all 4837
imp 4838 89
= 25 127
imp 4840 89
all 4841
imp 4842 89
= 113 364
imp 4844 89
all 4845
imp 4846 89
imp 2074 121
imp 4847 4848
spec 1614 112 1615
spec 4849 302 4850
mp 4843 4851 927
+ 758 1
= 4853 427
imp 4854 89
all 4855
imp 4856 89
= 128 758
imp 4858 89
all 4859
imp 4860 89
* 51 364
= 2070 4862
imp 4863 89
all 4864
imp 4865 89
+ 4862 1
= 4867 5
imp 4868 89
all 4869
imp 4870 89
imp 4871 2074
imp 4866 4872
= 2440 17
imp 4874 89
all 4875
imp 4876 89
imp 108 2452
imp 4877 4878
all 4879
* 51 112
spec 125 112 927
spec 4880 4881 4882
spec 4873 302 4883
= 112 4881
imp 3785 2074
spec 110 112 927
spec 4886 4881 4887
= 1 758
spec 56 112 927
refl 4881
law 4891
subst 4889 4881 112 4890 4892
mp 4885 4888 4893
mp 4861 4884 4894
= 128 127
imp 4896 89
all 4897
imp 4898 89
= 216 283
imp 4900 89
all 4901
imp 4902 89
= 216 561
imp 4904 89
all 4905
imp 4906 89
= 4867 568
imp 4908 89
all 4909
imp 4910 89
imp 2074 4911
imp 4907 4912
= 216 563
imp 4914 89
all 4915
imp 4916 89
+ 1292 1
= 4918 2679
imp 4919 89
all 4920
imp 4921 89
imp 108 4922
imp 4917 4923
all 4924
= 4918 148
imp 4926 89
all 4927
imp 4928 89
imp 108 4929
imp 493 4930
all 4931
all 4932
spec 157 51 927
spec 4933 168 4934
spec 4925 112 4935
spec 4913 112 4936
spec 220 17 927
mp 4903 4937 4938
spec 92 112 927
mp 4899 4939 4940
mp 4857 4895 4941
mp 4839 4852 4942
mp 4832 4835 4943
mp 460 927 4944
* 1 4825
+ 4946 127
* 4947 303
+ 4948 5
= 4827 4949
spec 4797 4947 927
s 470
* 4952 4793
+ 364 4953
* 1 4793
+ 4955 364
* 4956 428
+ 4957 17
= 4954 4958
s 3993
* 1462 512
+ 4961 5
* 4960 4962
+ 512 4963
* 1 4962
+ 4965 512
* 4966 1463
+ 4967 5
= 4964 4968
all 4969
s 4012
* 1494 17
+ 4972 5
* 4971 4973
+ 17 4974
* 1 4973
+ 4976 17
* 4977 1495
+ 4978 5
= 4975 4979
all 4980
all 4981
spec 455 302 927
spec 4982 127 4983
spec 4970 5 4984
spec 4959 1 4985
mp 4950 4951 4986
intro 4987
mp 4799 4945 4988
intro 4989
mp 4802 927 4990
= 4055 4807
imp 4992 89
all 4993
imp 4994 89
= 690 3449
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 3448 5000
imp 5001 89
* 1427 1
= 5003 5
imp 5004 89
all 5005
imp 5006 89
+ 690 5
= 5008 3449
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 3448 5013
imp 5014 89
imp 5007 5015
imp 5002 5016
+ 4961 112
* 4741 5018
* 561 690
s 5020
= 169 5021
imp 5022 89
all 5023
imp 5024 89
* 1 5021
+ 5026 17
= 810 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5025 5032
imp 5033 89
* 5021 1
= 5035 5
imp 5036 89
all 5037
imp 5038 89
+ 810 5
= 5040 5027
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5025 5045
imp 5046 89
imp 5039 5047
imp 5034 5048
all 5049
* 1412 1
= 5051 5
imp 5052 89
all 5053
imp 5054 89
+ 817 5
= 5056 1418
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 1416 5061
imp 5062 89
imp 5055 5063
imp 1425 5064
all 5065
all 5066
+ 793 5
= 5068 462
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 460 5073
imp 5074 89
imp 474 5075
imp 1842 5076
all 5077
all 5078
all 5079
spec 488 512 927
spec 5080 364 5081
spec 5067 5 5082
spec 5050 1 5083
spec 5017 5019 5084
mp 528 5085 927
= 4055 4804
imp 5087 89
all 5088
imp 5089 89
* 992 519
s 5091
* 5092 127
s 5093
= 5003 5094
imp 5095 89
all 5096
imp 5097 89
* 5094 5
= 5003 5099
imp 5100 89
all 5101
imp 5102 89
imp 5098 5103
= 5035 17
imp 5105 89
all 5106
imp 5107 89
= 5035 69
imp 5109 89
all 5110
imp 5111 89
imp 5108 5112
all 5113
spec 249 4738 927
spec 5114 4741 5115
spec 5104 5018 5116
= 7 512
imp 5118 89
all 5119
imp 5120 89
* 6 519
s 5122
* 5123 1
= 5124 5094
imp 5125 89
all 5126
imp 5127 89
imp 5121 5128
spec 5129 5 927
mp 511 5130 927
mp 5090 5117 5131
mp 4995 5086 5132
intro 5133
intro 5134
gen 5135
gen 5136
mp 4819 4991 5137
intro 5138
mp 4822 4828 5139
intro 5140
mp 4790 927 5141
intro 5142
gen 5143
mp 4749 4772 5144
intro 5145
dne 5146
intro 5147
intro 5148
intro 5149
gen 5150
gen 5151
gen 5152
gen 5153
mp 552 4736 5154
intro 5155
mp 460 927 927
intro 5157
intro 5158
mp 468 927 5159
intro 5160
dne 5161
mp 460 927 5162
mp 466 927 927
intro 5164
intro 5165
mp 468 927 5166
intro 5167
dne 5168
+ 512 17
= 5170 4773
imp 5171 89
all 5172
imp 5173 89
= 3993 17
imp 5175 89
all 5176
+ 519 112
+ 1500 127
= 5178 5179
imp 5180 89
all 5181
imp 5182 89
* 8 1463
+ 5184 112
= 5170 5185
spec 5181 8 927
* 18 1495
+ 5188 127
= 3022 5189
* 5 1463
+ 5191 112
= 1 519
refl 512
law 5194
subst 5193 512 5192 927 5195
* 17 1495
+ 5197 127
+ 5198 1
= 5199 5189
= 1 112
* 1495 5
= 1 5202
refl 3993
law 5204
subst 5203 3993 17 927 5205
refl 17
law 5207
subst 5201 17 3993 5206 5208
+ 5198 5202
= 5210 1
* 127 364
* 1 5212
* 1 364
* 5 5212
* 5 364
+ 5216 112
+ 5215 5217
+ 5 5218
+ 5214 5219
+ 5213 5220
+ 1 5221
= 1 5189
= 5189 1
+ 5215 5216
+ 5 5225
+ 5214 5226
+ 5213 5227
+ 1 5228
+ 5229 112
* 364 512
* 5 5231
* 5 512
* 17 5231
* 17 512
+ 5234 5235
+ 17 5236
+ 5233 5237
+ 5232 5238
+ 5 5239
+ 5240 127
= 5241 1
+ 5228 112
+ 1 5243
+ 5239 127
+ 5 5245
= 5246 8
= 5245 1
+ 5227 112
+ 5213 5249
+ 5238 127
+ 5232 5251
+ 5232 1
= 5252 5253
= 5251 1
+ 5226 112
+ 5214 5256
+ 5237 127
+ 5233 5258
+ 5233 1
= 5259 5260
= 5258 1
+ 5225 112
+ 5 5263
+ 5236 127
+ 17 5265
= 5266 25
+ 5236 1
+ 5235 1
+ 5234 5269
= 5268 5270
* 512 519
* 112 5272
+ 5273 5
+ 5274 1
+ 5273 8
= 5275 5276
all 5277
spec 23 5215 927
spec 5278 5216 5279
spec 5271 112 5280
refl 5264
law 5282
subst 5267 5263 5218 5281 5283
+ 5237 1
+ 17 5268
= 5285 5286
+ 112 8
= 159 5288
all 5289
spec 23 5 927
spec 5290 5225 5291
spec 5287 112 5292
subst 5262 5264 5219 5284 5293
refl 5257
law 5295
subst 5261 5256 5219 5294 5296
+ 5238 1
+ 5233 5285
= 5298 5299
* 17 519
+ 5301 5
+ 5302 1
+ 5301 8
= 5303 5304
all 5305
spec 23 5214 927
spec 5306 5226 5307
spec 5300 112 5308
subst 5255 5257 5220 5297 5309
refl 5250
law 5311
subst 5254 5249 5220 5310 5312
+ 5239 1
+ 5232 5298
= 5314 5315
* 17 5272
+ 5317 5
+ 5318 1
+ 5317 8
= 5319 5320
all 5321
spec 23 5213 927
spec 5322 5227 5323
spec 5316 112 5324
subst 5248 5250 5221 5313 5325
refl 5244
law 5327
subst 5247 5243 5221 5326 5328
+ 5240 1
+ 5 5314
= 5330 5331
spec 23 1 927
spec 22 5228 5333
spec 5332 112 5334
subst 5242 5244 5222 5329 5335
= 5189 1324
= 5188 1
+ 5212 364
+ 51 5339
* 13 5340
+ 5 17
+ 5231 512
+ 51 5343
* 5342 5344
= 5345 1
+ 5213 5214
+ 1 5347
+ 5348 5226
+ 5232 5233
+ 5 5350
+ 5351 5237
= 5352 1
+ 5347 5226
+ 1 5354
+ 5350 5237
+ 5 5356
= 5357 8
+ 5350 1
+ 5232 5260
= 5359 5360
spec 5322 5214 5323
spec 5361 5226 5362
refl 5355
law 5364
subst 5358 5354 5228 5363 5365
+ 5351 1
+ 5 5359
= 5367 5368
spec 22 5347 5333
spec 5369 5226 5370
subst 5353 5355 5229 5366 5371
* 1 5340
* 5 5340
+ 5373 5374
* 5 5344
* 17 5344
+ 5376 5377
= 5378 1
+ 5348 5374
+ 5351 5377
= 5381 5367
= 5377 1
* 5 51
* 5 5339
+ 5384 5385
* 17 51
* 17 5343
+ 5387 5388
= 5389 1
+ 5 5385
+ 17 5388
= 5392 25
+ 5231 1
* 17 5394
+ 5234 70
= 5395 5396
* 112 8
+ 148 238
= 5398 5399
all 5400
spec 74 5 927
spec 5401 5212 5402
spec 5397 364 5403
refl 5391
law 5405
subst 5393 5385 5225 5404 5406
+ 1 5388
= 5389 5408
spec 53 5 927
refl 5386
law 5411
subst 5409 5384 5 5410 5412
subst 5390 5391 5226 5407 5413
* 17 216
+ 5387 70
= 5415 5416
spec 5401 51 5402
spec 5417 5339 5418
subst 5383 5386 5226 5414 5419
refl 5380
law 5421
subst 5382 5374 5226 5420 5422
+ 1 5377
= 5378 5424
= 5376 1
* 1 5339
+ 52 5427
* 5 5343
+ 5384 5429
= 5430 1
+ 1 5427
+ 5 5429
= 5433 8
* 5 5394
+ 5232 59
= 5435 5436
spec 74 1 927
spec 73 5212 5438
spec 5437 364 5439
refl 5432
law 5441
subst 5434 5427 5347 5440 5442
+ 1 5429
= 5430 5444
spec 53 1 927
refl 5428
law 5447
subst 5445 52 1 5446 5448
subst 5431 5432 5348 5443 5449
* 5 216
+ 5384 59
= 5451 5452
spec 73 51 5438
spec 5453 5339 5454
subst 5426 5428 5348 5450 5455
refl 5375
law 5457
subst 5425 5373 5348 5456 5458
subst 5379 5380 5349 5423 5459
* 5342 1
+ 59 70
= 5461 5462
spec 80 1 927
spec 79 5 5464
spec 5463 5340 5465
subst 5346 5375 5349 5460 5466
subst 5346 5349 5229 5372 5467
* 13 1463
* 5342 1495
= 5470 5461
= 1495 1
+ 5339 51
+ 5343 51
= 5474 1
+ 51 364
+ 5212 5476
+ 5231 216
+ 51 5394
= 5478 5479
+ 5272 8
+ 5272 1
+ 5 5482
= 5481 5483
all 5484
spec 34 5212 927
spec 5485 51 5486
spec 5480 364 5487
+ 364 51
+ 5212 5489
+ 512 51
+ 5231 5491
= 5492 5394
+ 1 512
= 2440 5494
spec 15 364 927
spec 5495 51 5496
refl 5490
law 5498
subst 5493 5489 5476 5497 5499
+ 5343 1
+ 5231 2440
= 5501 5502
+ 5272 5
+ 5504 1
= 5505 5481
all 5506
spec 23 5212 927
spec 5507 364 5508
spec 5503 51 5509
subst 5475 5490 5477 5500 5510
subst 5475 5477 5340 5488 5511
s 5339
= 1 5474
+ 5339 0
s 5515
+ 5343 0
s 5517
= 5518 193
add0 5339
law 5520
refl 5516
law 5522
subst 5519 5515 5339 5521 5523
addS 5339 0
law 5525
subst 5475 5516 5513 5524 5526
refl 5473
law 5528
subst 5514 5473 5513 5527 5529
= 1495 193
= 1494 1
* 1287 364
* 5476 512
= 5534 1
+ 364 5212
spec 5495 5212 5496
+ 4862 5212
+ 743 5231
+ 1 5231
= 5539 5540
spec 56 364 927
refl 5538
law 5543
subst 5541 4862 364 5542 5544
* 5476 1
* 364 1
+ 55 5547
= 5546 5548
spec 1315 127 1316
spec 5549 364 5550
subst 5535 5538 5536 5545 5551
subst 5535 5536 5339 5537 5552
* 1 512
= 1494 5554
= 563 1
= 2070 4155
spec 15 127 927
spec 5557 51 5558
= 1 5489
= 5489 1
+ 364 0
s 5562
= 5563 193
add0 127
law 5565
refl 1334
law 5567
subst 5564 1333 127 5566 5568
addS 127 0
law 5570
subst 5561 1334 561 5569 5571
refl 1328
law 5573
subst 5560 1328 561 5572 5574
subst 5556 1328 1287 5559 5575
refl 1462
law 5577
subst 5555 561 1287 5576 5578
subst 5532 5533 5339 5553 5579
refl 1463
law 5581
subst 5531 1462 5339 5580 5582
subst 5472 5513 5473 5530 5583
subst 5472 5473 5340 5512 5584
refl 5469
law 5586
subst 5471 1463 5340 5585 5587
= 5188 1500
spec 4718 1 4719
refl 5184
law 5591
subst 5589 8 13 5590 5592
subst 5338 5469 5341 5588 5593
subst 5338 5341 5229 5468 5594
refl 5185
law 5596
subst 5337 5184 5229 5595 5597
subst 5224 5230 5222 5336 5598
subst 5223 5185 5222 5599 5597
+ 5219 5348
+ 5235 127
+ 5234 5602
+ 17 5603
+ 5604 5351
= 5605 1
+ 5214 5218
+ 5213 5607
+ 1 5608
+ 5 5609
+ 5233 5603
+ 5232 5611
+ 5 5612
+ 17 5613
= 5614 1
+ 5 5608
+ 1 5616
+ 17 5612
+ 5 5618
= 5619 8
= 5618 1
+ 5 5607
+ 5213 5622
+ 17 5611
+ 5232 5624
= 5625 5253
+ 17 5260
+ 5233 25
= 5627 5628
+ 5 113
= 5288 5630
all 5631
spec 34 5 927
spec 5632 5214 5633
spec 5629 5218 5634
refl 5623
law 5636
subst 5626 5622 5220 5635 5637
+ 17 5253
+ 5232 25
= 5639 5640
spec 5632 5213 5633
spec 5641 5607 5642
subst 5621 5623 5221 5638 5643
refl 5617
law 5645
subst 5620 5616 5221 5644 5646
spec 5632 1 5633
spec 32 5608 5648
subst 5615 5617 5222 5647 5649
+ 5218 5348
+ 5 5651
+ 5603 5351
+ 17 5653
= 5654 25
= 5653 1
+ 5214 5217
+ 5213 5657
+ 1 5658
+ 5215 5659
+ 5233 5602
+ 5232 5661
+ 5 5662
+ 5234 5663
= 5664 1
+ 5215 5658
+ 1 5666
+ 5234 5662
+ 5 5668
= 5669 8
= 5668 1
+ 5215 5657
+ 5213 5672
+ 5234 5661
+ 5232 5674
= 5675 5253
+ 5234 5260
+ 5234 1
+ 5233 5678
= 5677 5679
+ 5273 1
+ 5 5681
= 5276 5682
all 5683
spec 34 5215 927
spec 5684 5214 5685
spec 5680 5217 5686
refl 5673
law 5688
subst 5676 5672 5607 5687 5689
+ 5234 5253
+ 5232 5678
= 5691 5692
spec 5684 5213 5685
spec 5693 5657 5694
subst 5671 5673 5608 5690 5695
refl 5667
law 5697
subst 5670 5666 5608 5696 5698
+ 5234 8
+ 5 5678
= 5700 5701
spec 5684 1 5685
spec 5702 5658 5703
subst 5665 5667 5609 5699 5704
+ 5217 5348
+ 5215 5706
+ 5602 5351
+ 5234 5708
= 5709 5678
= 5708 1
+ 5214 112
+ 5213 5712
+ 1 5713
+ 5216 5714
+ 5233 127
+ 5232 5716
+ 5 5717
+ 5235 5718
= 5719 1
+ 5216 5713
+ 1 5721
+ 5235 5717
+ 5 5723
= 5724 8
= 5723 1
+ 5216 5712
+ 5213 5727
+ 5235 5716
+ 5232 5729
= 5730 5253
+ 5235 5260
+ 5233 5269
= 5732 5733
* 112 519
+ 5735 8
+ 5735 1
+ 5 5737
= 5736 5738
all 5739
spec 34 5216 927
spec 5740 5214 5741
spec 5734 112 5742
refl 5728
law 5744
subst 5731 5727 5657 5743 5745
+ 5235 5253
+ 5232 5269
= 5747 5748
spec 5740 5213 5741
spec 5749 5712 5750
subst 5726 5728 5658 5746 5751
refl 5722
law 5753
subst 5725 5721 5658 5752 5754
+ 5235 8
+ 5 5269
= 5756 5757
spec 5740 1 5741
spec 5758 5713 5759
subst 5720 5722 5659 5755 5760
+ 112 5348
+ 5216 5762
+ 127 5351
+ 5235 5764
= 5765 5269
= 5764 1
+ 112 5347
+ 1 5768
+ 127 5350
+ 5 5770
= 5771 8
= 5770 1
+ 112 5214
+ 5213 5774
+ 127 5233
+ 5232 5776
= 5777 5253
spec 1325 5214 1326
refl 5775
law 5780
subst 5778 5774 5712 5779 5781
+ 127 5253
+ 5232 128
= 5783 5784
+ 364 8
+ 5 2070
= 5786 5787
all 5788
spec 34 112 927
spec 5789 5213 5790
spec 5785 5214 5791
subst 5773 5775 5713 5782 5792
refl 5769
law 5794
subst 5772 5768 5713 5793 5795
+ 127 8
+ 5 128
= 5797 5798
spec 5789 1 5790
spec 5799 5347 5800
subst 5767 5769 5714 5796 5801
refl 5763
law 5803
subst 5766 5762 5714 5802 5804
+ 5602 1
+ 5235 128
= 5806 5807
+ 5735 5
+ 5809 1
= 5810 5736
all 5811
spec 23 5216 927
spec 5812 112 5813
spec 5808 5348 5814
subst 5711 5763 5715 5805 5815
subst 5711 5715 5659 5761 5816
refl 5707
law 5818
subst 5710 5706 5659 5817 5819
+ 5603 1
+ 5234 5806
= 5821 5822
spec 5278 5217 5279
spec 5823 5348 5824
subst 5656 5707 5660 5820 5825
subst 5656 5660 5609 5705 5826
refl 5652
law 5828
subst 5655 5651 5609 5827 5829
+ 5604 1
+ 17 5821
= 5831 5832
spec 5290 5218 5291
spec 5833 5348 5834
subst 5606 5652 5610 5830 5835
subst 5606 5610 5222 5650 5836
+ 5219 3993
+ 5604 5202
= 5839 5831
= 5202 1
* 5340 1
* 5344 5
= 5843 1
* 5339 1
+ 55 5845
* 5343 5
+ 1290 5847
= 5848 1
+ 1 5845
+ 5 5847
= 5851 8
= 5847 1
* 5212 1
+ 5854 5547
* 5231 5
+ 5856 1015
= 5857 1
+ 5213 5547
+ 5232 1015
= 5860 5253
* 512 1
= 5862 5554
spec 66 364 927
spec 5863 1 5864
refl 5859
law 5866
subst 5861 5547 5214 5865 5867
+ 1 1015
= 5857 5869
= 5856 1
* 127 5214
* 364 5233
= 5873 1
* 1146 364
* 5216 1
* 5 5547
= 5876 5877
spec 86 1 927
spec 85 127 5879
spec 5878 364 5880
* 1145 364
* 998 512
= 5883 5554
= 5547 5214
spec 66 127 927
spec 5885 1 5886
refl 5882
law 5888
subst 5884 1145 1146 5887 5889
= 1 5883
* 998 1
* 364 59
= 5892 5893
* 1015 1
* 512 59
= 5895 5896
all 5897
spec 86 127 927
spec 5898 1 5899
spec 5894 364 5900
subst 5891 5882 5872 5901 5889
subst 5874 5882 5875 5890 5902
subst 5874 5875 5213 5881 5903
* 127 5547
* 364 1015
= 5906 5547
refl 5905
law 5908
subst 5907 5547 5214 5865 5909
* 5231 1
* 364 5862
= 5911 5912
spec 5898 364 5899
spec 5913 1 5914
subst 5871 5905 5872 5910 5915
subst 5871 5872 5213 5904 5916
refl 5855
law 5918
subst 5870 5854 5213 5917 5919
subst 5858 5859 5347 5868 5920
* 5343 1
+ 5911 5862
= 5922 5923
* 5504 1
* 5272 1
+ 5926 59
= 5925 5927
all 5928
spec 80 5212 927
spec 5929 364 5930
spec 5924 1 5931
subst 5853 5855 5347 5921 5932
refl 5850
law 5934
subst 5852 5845 5347 5933 5935
+ 1 5847
= 5848 5937
spec 56 1 927
refl 5846
law 5940
subst 5938 55 1 5939 5941
subst 5849 5850 5348 5936 5942
* 5344 1
+ 55 5922
= 5944 5945
spec 1315 5339 1316
spec 5946 1 5947
subst 5844 5846 5348 5943 5948
= 5202 64
subst 5950 1463 5340 5585 5205
subst 5841 5842 5348 5949 5951
refl 5838
law 5953
subst 5840 3993 5348 5952 5954
+ 1 5202
= 5210 5956
= 5198 1
= 5198 1324
= 5197 1
= 5197 70
refl 5191
law 5962
subst 5961 1463 5340 5585 5963
subst 5960 5374 5226 5420 5964
refl 5192
law 5966
subst 5959 5191 5226 5965 5967
subst 5958 5256 5219 5294 5968
+ 5192 3993
refl 5970
law 5971
subst 5957 5192 5219 5969 5972
subst 5211 5838 5601 5955 5973
subst 5211 5601 5222 5837 5974
subst 5211 5222 5185 5600 5975
subst 5200 3993 17 5209 5976
subst 5190 5192 512 5196 5977
mp 5186 5187 5978
intro 5979
mp 5183 927 5980
intro 5981
gen 5982
mp 5177 927 5983
intro 5984
dne 5985
mp 5174 927 5986
intro 5987
gen 5988
mp 465 5169 5989
intro 5990
dne 5991
mp 479 5163 5992
intro 5993
intro 5994
intro 5995
gen 5996
gen 5997
gen 5998
gen 5999
gen 6000
mp 489 5156 6001
intro 6002
+ 903 17
* 666 6004
+ 112 6005
= 6006 1
* 1 1132
* 17 112
* 1 6009
* 112 112
* 17 6011
* 1 6012
+ 17 6009
+ 5 6014
+ 6013 6015
+ 6010 6016
+ 6008 6017
+ 64 6018
* 5 6004
+ 6020 112
* 6021 561
+ 6022 17
= 1 6023
= 6023 1
+ 6013 6014
+ 6010 6026
+ 6008 6027
+ 64 6028
+ 6029 5
* 5 17
* 5 1137
* 112 127
* 5 6033
* 127 127
* 112 6035
* 5 6036
+ 112 6033
+ 6037 6038
+ 6034 6039
+ 6032 6040
+ 6031 6041
+ 6042 17
= 6043 1
+ 6028 5
+ 64 6045
+ 6041 17
+ 6031 6047
+ 6031 1
= 6048 6049
= 6047 1
+ 6027 5
+ 6008 6052
+ 6040 17
+ 6032 6054
+ 6032 1
= 6055 6056
= 6054 1
+ 6026 5
+ 6010 6059
+ 6039 17
+ 6034 6061
+ 6034 1
= 6062 6063
= 6061 1
+ 6014 5
+ 6013 6066
+ 6038 17
+ 6037 6068
+ 6037 1
= 6069 6070
= 6068 1
+ 5 6009
+ 17 6073
+ 112 25
+ 17 113
= 6075 6076
all 5799
spec 34 17 927
spec 6078 5 6079
spec 6077 6009 6080
+ 6009 5
+ 17 6082
+ 6033 17
+ 112 6084
= 6085 113
+ 6033 1
+ 1 6033
= 6087 6088
spec 15 6009 927
spec 6089 5 6090
refl 6083
law 6092
subst 6086 6082 6073 6091 6093
+ 6038 1
+ 112 6087
= 6095 6096
+ 2815 1
= 6098 5797
all 6099
spec 23 17 927
spec 6100 6009 6101
spec 6097 5 6102
subst 6072 6083 6074 6094 6103
subst 6072 6074 6015 6081 6104
refl 6067
law 6106
subst 6071 6066 6015 6105 6107
+ 6039 1
+ 6037 6095
= 6109 6110
* 364 364
* 127 6112
* 17 6113
+ 6114 5
+ 6115 1
+ 6114 8
= 6116 6117
all 6118
spec 23 6013 927
spec 6119 6014 6120
spec 6111 5 6121
subst 6065 6067 6016 6108 6122
refl 6060
law 6124
subst 6064 6059 6016 6123 6125
+ 6040 1
+ 6034 6109
= 6127 6128
* 17 5212
+ 6130 5
+ 6131 1
+ 6130 8
= 6132 6133
all 6134
spec 23 6010 927
spec 6135 6026 6136
spec 6129 5 6137
subst 6058 6060 6017 6126 6138
refl 6053
law 6140
subst 6057 6052 6017 6139 6141
+ 6041 1
+ 6032 6127
= 6143 6144
* 112 364
* 17 6146
+ 6147 5
+ 6148 1
+ 6147 8
= 6149 6150
all 6151
spec 23 6008 927
spec 6152 6027 6153
spec 6145 5 6154
subst 6051 6053 6018 6142 6155
refl 6046
law 6157
subst 6050 6045 6018 6156 6158
+ 6042 1
+ 6031 6143
= 6160 6161
+ 6082 1
+ 6009 8
= 6163 6164
all 6165
spec 23 64 927
spec 6166 6028 6167
spec 6162 5 6168
subst 6044 6046 6019 6159 6169
= 6023 42
= 6022 1
+ 6010 17
+ 64 6173
* 6174 1285
+ 6034 112
+ 6031 6176
* 6177 1287
= 6178 1
+ 64 6008
+ 6180 6027
+ 6031 6032
+ 6182 1
+ 6031 6056
= 6183 6184
spec 6166 6008 6167
spec 6185 6027 6186
* 64 1285
* 6173 1285
+ 6188 6189
* 6031 1287
* 6176 1287
+ 6191 6192
= 6193 1
+ 6180 6189
+ 6182 6192
= 6196 6183
= 6192 1
+ 6010 6013
+ 6199 6014
+ 6034 6037
+ 6201 1
+ 6034 6070
= 6202 6203
spec 6135 6013 6136
spec 6204 6014 6205
* 6010 1285
* 17 1285
+ 6207 6208
* 6034 1287
* 112 1287
+ 6210 6211
= 6212 1
+ 6199 6208
+ 6201 6211
= 6215 6202
= 6211 1
+ 5387 6009
* 112 51
+ 6219 6033
= 6220 6088
spec 53 17 927
refl 6218
law 6223
subst 6221 5387 17 6222 6224
* 112 216
+ 6219 238
= 6226 6227
* 127 8
+ 1365 1145
= 6229 6230
all 6231
spec 74 17 927
spec 6232 51 6233
spec 6228 112 6234
subst 6217 6218 6014 6225 6235
refl 6214
law 6237
subst 6216 6208 6014 6236 6238
+ 1 6211
= 6212 6240
= 6210 1
* 6010 51
* 6010 112
+ 6243 6244
* 6034 51
* 6034 127
+ 6246 6247
= 6248 1
+ 6010 6244
+ 6034 6247
= 6251 6063
= 6247 1
* 6009 112
* 1 6254
* 6033 127
* 5 6256
= 6257 59
* 6033 1
* 112 1145
= 6259 6260
* 1365 1
* 127 59
= 6262 6263
all 6264
spec 86 17 927
spec 6265 112 6266
spec 6261 112 6267
refl 6255
law 6269
subst 6258 6254 6012 6268 6270
* 6034 1
* 5 6259
= 6272 6273
spec 85 6009 5879
spec 6274 112 6275
subst 6253 6255 6013 6271 6276
refl 6250
law 6278
subst 6252 6244 6013 6277 6279
+ 1 6247
= 6248 6281
spec 53 6010 927
refl 6245
law 6284
subst 6282 6243 6010 6283 6285
subst 6249 6250 6199 6280 6286
* 6034 216
+ 6246 6272
= 6288 6289
* 6130 8
* 6130 5
* 6130 1
+ 6292 6293
= 6291 6294
all 6295
spec 74 6010 927
spec 6296 51 6297
spec 6290 112 6298
subst 6242 6245 6199 6287 6299
refl 6209
law 6301
subst 6241 6207 6199 6300 6302
subst 6213 6214 6200 6239 6303
* 6176 1
+ 6272 238
= 6305 6306
* 6131 1
+ 6293 59
= 6308 6309
all 6310
spec 80 6010 927
spec 6311 17 6312
spec 6307 1285 6313
subst 6198 6209 6200 6304 6314
subst 6198 6200 6027 6206 6315
refl 6195
law 6317
subst 6197 6189 6027 6316 6318
+ 1 6192
= 6193 6320
= 6191 1
* 64 51
* 64 112
+ 6323 6324
* 6031 51
* 6031 127
+ 6326 6327
= 6328 1
+ 64 6324
+ 6031 6327
= 6331 6049
* 6031 1
* 5 70
= 6333 6334
spec 85 5 5879
spec 6335 112 6336
refl 6330
law 6338
subst 6332 6324 6008 6337 6339
+ 1 6327
= 6328 6341
spec 53 64 927
refl 6325
law 6344
subst 6342 6323 64 6343 6345
subst 6329 6330 6180 6340 6346
* 6031 216
+ 6326 6333
= 6348 6349
* 6009 8
* 6009 5
* 6009 1
+ 6352 6353
= 6351 6354
all 6355
spec 74 64 927
spec 6356 51 6357
spec 6350 112 6358
subst 6322 6325 6180 6347 6359
refl 6190
law 6361
subst 6321 6188 6180 6360 6362
subst 6194 6195 6181 6319 6363
* 6177 1
+ 6333 6305
= 6365 6366
* 6082 1
+ 6353 59
= 6368 6369
all 6370
spec 80 64 927
spec 6371 6173 6372
spec 6367 1285 6373
subst 6179 6190 6181 6364 6374
subst 6179 6181 6029 6187 6375
* 6174 283
* 6177 561
= 6378 6365
refl 6377
law 6380
subst 6379 283 1285 1347 6381
* 1 561
= 6022 6383
= 6021 1
+ 64 6010
+ 6386 17
+ 6031 6034
+ 6388 1
+ 6031 6063
= 6389 6390
spec 6166 6010 6167
spec 6391 17 6392
= 6021 3022
= 6020 1
* 1 6073
* 5 25
+ 6031 59
= 6397 6398
spec 73 5 5438
spec 6399 6009 6400
= 6020 59
= 6004 1
= 6004 42
spec 1147 17 1148
refl 445
law 6406
subst 6404 348 6009 6405 6407
subst 6403 6082 6073 6091 6408
refl 448
law 6410
subst 6402 445 6073 6409 6411
subst 6395 6396 6386 6401 6412
refl 449
law 6414
subst 6394 448 6386 6413 6415
subst 6385 6387 6174 6393 6416
refl 450
law 6418
subst 6384 449 6174 6417 6419
subst 6172 6377 6175 6382 6420
subst 6172 6175 6029 6376 6421
refl 451
law 6423
subst 6171 450 6029 6422 6424
subst 6025 6030 6019 6170 6425
subst 6024 451 6019 6426 6424
+ 6013 6073
+ 6010 6428
+ 6008 6429
+ 64 6430
+ 17 6431
+ 17 6033
+ 6037 6433
+ 6034 6434
+ 6032 6435
+ 6031 6436
+ 112 6437
= 6438 1
+ 17 6430
+ 64 6440
+ 112 6436
+ 6031 6442
= 6443 6049
= 6442 1
+ 17 6429
+ 6008 6446
+ 112 6435
+ 6032 6448
= 6449 6056
= 6448 1
+ 17 6428
+ 6010 6452
+ 112 6434
+ 6034 6454
= 6455 6063
= 6454 1
+ 6013 6074
+ 112 6433
+ 6037 6459
= 6460 6070
refl 6458
law 6462
subst 6461 6074 6015 6081 6463
+ 112 6070
+ 6037 113
= 6465 6466
spec 6078 6013 6079
spec 6467 6073 6468
subst 6457 6458 6016 6464 6469
refl 6453
law 6471
subst 6456 6452 6016 6470 6472
+ 112 6063
+ 6034 113
= 6474 6475
spec 6078 6010 6079
spec 6476 6428 6477
subst 6451 6453 6017 6473 6478
refl 6447
law 6480
subst 6450 6446 6017 6479 6481
+ 112 6056
+ 6032 113
= 6483 6484
spec 6078 6008 6079
spec 6485 6429 6486
subst 6445 6447 6018 6482 6487
refl 6441
law 6489
subst 6444 6440 6018 6488 6490
+ 112 6049
+ 6031 113
= 6492 6493
spec 6078 64 6079
spec 6494 6430 6495
subst 6439 6441 6019 6491 6496
= 6006 113
= 6005 1
* 1 112
+ 1 6500
+ 51 6501
* 6502 6073
* 5 127
+ 5 6504
+ 51 6505
* 6506 6433
= 6507 1
+ 6008 6199
+ 64 6509
+ 6073 6510
+ 6032 6201
+ 6031 6512
+ 6433 6513
= 6514 1
+ 6013 6009
+ 6010 6516
+ 6008 6517
+ 64 6518
+ 5 6519
+ 6037 6033
+ 6034 6521
+ 6032 6522
+ 6031 6523
+ 17 6524
= 6525 1
+ 5 6518
+ 64 6527
+ 17 6523
+ 6031 6529
= 6530 6049
= 6529 1
+ 5 6517
+ 6008 6533
+ 17 6522
+ 6032 6535
= 6536 6056
= 6535 1
+ 5 6516
+ 6010 6539
+ 17 6521
+ 6034 6541
= 6542 6063
+ 17 6070
+ 6037 25
= 6544 6545
spec 5632 6013 5633
spec 6546 6009 6547
refl 6540
law 6549
subst 6543 6539 6428 6548 6550
+ 17 6063
+ 6034 25
= 6552 6553
spec 5632 6010 5633
spec 6554 6516 6555
subst 6538 6540 6429 6551 6556
refl 6534
law 6558
subst 6537 6533 6429 6557 6559
+ 17 6056
+ 6032 25
= 6561 6562
spec 5632 6008 5633
spec 6563 6517 6564
subst 6532 6534 6430 6560 6565
refl 6528
law 6567
subst 6531 6527 6430 6566 6568
+ 17 6049
+ 6031 25
= 6570 6571
spec 5632 64 5633
spec 6572 6518 6573
subst 6526 6528 6431 6569 6574
+ 6009 6510
+ 5 6576
+ 6033 6513
+ 17 6578
= 6579 25
= 6578 1
+ 6009 6509
+ 64 6582
+ 6033 6512
+ 6031 6584
= 6585 6049
= 6584 1
+ 6009 6199
+ 6008 6588
+ 6033 6201
+ 6032 6590
= 6591 6056
= 6590 1
+ 6009 6013
+ 6010 6594
+ 6033 6037
+ 6034 6596
= 6597 6063
spec 6089 6013 6090
refl 6595
law 6600
subst 6598 6594 6516 6599 6601
+ 6033 6063
+ 6034 6087
= 6603 6604
+ 5212 8
+ 5212 1
+ 5 6607
= 6606 6608
all 6609
spec 34 6009 927
spec 6610 6010 6611
spec 6605 6013 6612
subst 6593 6595 6517 6602 6613
refl 6589
law 6615
subst 6592 6588 6517 6614 6616
+ 6033 6056
+ 6032 6087
= 6618 6619
spec 6610 6008 6611
spec 6620 6199 6621
subst 6587 6589 6518 6617 6622
refl 6583
law 6624
subst 6586 6582 6518 6623 6625
+ 6033 6049
+ 6031 6087
= 6627 6628
spec 6610 64 6611
spec 6629 6509 6630
subst 6581 6583 6519 6626 6631
refl 6577
law 6633
subst 6580 6576 6519 6632 6634
+ 6433 1
+ 17 6087
= 6636 6637
spec 5290 6009 5291
spec 6638 6510 6639
subst 6515 6577 6520 6635 6640
subst 6515 6520 6431 6575 6641
* 51 6073
* 6501 6073
+ 6643 6644
* 51 6433
* 6505 6433
+ 6646 6647
= 6648 1
+ 6073 6644
+ 6433 6647
= 6651 6636
= 6647 1
+ 6008 6013
+ 6386 6654
+ 6032 6037
+ 6388 6656
= 6657 1
+ 6010 6654
+ 64 6659
+ 6034 6656
+ 6031 6661
= 6662 6049
+ 6034 6056
+ 6032 6063
= 6664 6665
+ 6130 1
+ 5 6667
= 6133 6668
all 6669
spec 34 6010 927
spec 6670 6008 6671
spec 6666 6013 6672
refl 6660
law 6674
subst 6663 6659 6509 6673 6675
spec 6391 6654 6392
subst 6658 6660 6510 6676 6677
* 6500 6073
+ 6396 6679
* 5 6433
* 6504 6433
+ 6681 6682
= 6683 1
+ 6386 6679
+ 6388 6682
= 6686 6389
= 6682 1
* 6500 5
* 6500 6009
+ 6689 6690
* 6504 17
* 6504 6033
+ 6692 6693
= 6694 1
+ 6008 6690
+ 6032 6693
= 6697 6056
= 6693 1
* 112 6009
* 1 6700
* 127 6033
* 5 6702
= 6703 59
= 6702 1
* 348 112
* 903 127
= 6707 1146
refl 6706
law 6709
subst 6708 348 6009 6405 6710
= 1 6707
* 903 1
* 127 238
= 6713 6714
all 5894
spec 86 112 927
spec 6716 17 6717
spec 6715 112 6718
subst 6712 6706 6700 6719 6710
subst 6705 6706 6254 6711 6720
subst 6705 6254 6012 6268 6721
refl 6701
law 6723
subst 6704 6700 6012 6722 6724
* 6504 1
* 5 1145
= 6726 6727
spec 85 112 5879
spec 6728 6009 6729
subst 6699 6701 6013 6725 6730
refl 6696
law 6732
subst 6698 6690 6013 6731 6733
+ 1 6693
= 6694 6735
= 6692 1
* 1 148
* 5 146
= 6739 59
refl 6738
law 6741
subst 6740 148 1132 1149 6742
spec 6728 5 6729
subst 6737 6738 6008 6743 6744
refl 6691
law 6746
subst 6736 6689 6008 6745 6747
subst 6695 6696 6654 6734 6748
* 6504 25
+ 6692 6726
= 6750 6751
* 17 364
* 6753 8
* 6753 5
* 6753 1
+ 6755 6756
= 6754 6757
all 6758
spec 74 6500 927
spec 6759 5 6760
spec 6752 6009 6761
subst 6688 6691 6654 6749 6762
refl 6685
law 6764
subst 6687 6679 6654 6763 6765
+ 1 6682
= 6683 6767
refl 6680
law 6769
subst 6768 6396 6386 6401 6770
subst 6684 6685 6655 6766 6771
* 6505 1
+ 59 6726
= 6773 6774
spec 79 6500 5464
spec 6775 6073 6776
subst 6653 6680 6655 6772 6777
subst 6653 6655 6510 6678 6778
refl 6650
law 6780
subst 6652 6644 6510 6779 6781
+ 1 6647
= 6648 6783
= 6646 1
* 51 6009
+ 1290 6786
* 51 6033
+ 1292 6788
= 6789 1
+ 5 6786
+ 17 6788
= 6792 25
spec 56 6009 927
refl 6791
law 6795
subst 6793 6786 6009 6794 6796
+ 1 6788
= 6789 6798
refl 6787
law 6800
subst 6799 1290 5 1303 6801
subst 6790 6791 6073 6797 6802
* 51 25
+ 1292 55
= 6804 6805
* 51 8
+ 1290 55
= 6807 6808
all 6809
spec 74 51 927
spec 6810 5 6811
spec 6806 6009 6812
subst 6785 6787 6073 6803 6813
refl 6645
law 6815
subst 6784 6643 6073 6814 6816
subst 6649 6650 6511 6782 6817
* 6506 1
+ 55 6773
= 6819 6820
spec 1315 6501 1316
spec 6821 6073 6822
subst 6508 6645 6511 6818 6823
subst 6508 6511 6431 6642 6824
* 6502 445
* 6506 6004
= 6827 6819
refl 6826
law 6829
subst 6828 445 6073 6409 6830
* 1 6004
= 6005 6832
= 666 1
+ 6501 51
+ 6505 51
= 6836 1
+ 51 6500
+ 1 6838
+ 5 216
+ 51 8
= 6840 6841
spec 34 1 927
spec 33 51 6843
spec 6842 6500 6844
+ 6500 51
+ 1 6846
+ 6504 51
+ 5 6848
= 6849 8
+ 6504 1
+ 1 6504
= 6851 6852
spec 15 6500 927
spec 6853 51 6854
refl 6847
law 6856
subst 6850 6846 6838 6855 6857
+ 6505 1
+ 5 6851
= 6859 6860
spec 22 6500 5333
spec 6861 51 6862
subst 6837 6847 6839 6858 6863
subst 6837 6839 6502 6845 6864
s 6501
= 1 6836
+ 6501 0
s 6868
+ 6505 0
s 6870
= 6871 193
add0 6501
law 6873
refl 6869
law 6875
subst 6872 6868 6501 6874 6876
addS 6501 0
law 6878
subst 6837 6869 6866 6877 6879
refl 6835
law 6881
subst 6867 6835 6866 6880 6882
= 666 193
= 568 1
* 1285 1
* 1287 5
= 6887 1
+ 55 238
+ 1290 1365
= 6890 1
+ 1 238
+ 5 1365
= 6893 8
spec 1147 1 1148
refl 6892
law 6896
subst 6894 238 6500 6895 6897
+ 1 1365
= 6890 6899
refl 6889
law 6901
subst 6900 55 1 5939 6902
subst 6891 6892 6501 6898 6903
spec 1310 1 1317
subst 6888 6889 6501 6904 6905
= 568 64
refl 288
law 6908
subst 6907 283 1285 1347 6909
subst 6885 6886 6501 6906 6910
refl 444
law 6912
subst 6884 288 6501 6911 6913
subst 6834 6866 6835 6883 6914
subst 6834 6835 6502 6865 6915
refl 446
law 6917
subst 6833 444 6502 6916 6918
subst 6499 6826 6503 6831 6919
subst 6499 6503 6431 6825 6920
refl 447
law 6922
subst 6498 446 6431 6921 6923
subst 6007 6432 6019 6497 6924
subst 6007 6019 451 6427 6925
gen 6926
gen 6927
gen 6928
gen 6929
mp 456 6003 6930
intro 6931
imp 423 4745
all 6933
imp 6934 89
all 6935
imp 6936 89
imp 204 6937
all 6938
spec 6938 1 927
spec 92 1 927
mp 92 6940 6941
intro 6942
imp 287 4745
all 6944
imp 6945 89
all 6946
imp 6947 89
imp 379 6948
imp 6938 6949
all 6950
= 7 0
imp 6952 89
all 6953
imp 6954 89
imp 6955 434
all 6956
imp 6957 89
all 6958
imp 6959 89
imp 97 6960
ind 6938
* 6 112
s 6963
* 6964 1
* 303 0
s 6966
= 6965 6967
imp 6968 89
all 6969
imp 6970 89
imp 6955 6971
all 6972
spec 6958 0 927
spec 181 1 927
imp 97 186
imp 3243 6976
= 665 17
imp 6978 89
all 6979
imp 6980 89
imp 108 3283
imp 6981 6982
all 6983
spec 125 193 927
spec 6984 0 6985
spec 6977 1 6986
mp 6955 6987 927
mp 97 6988 2524
mp 180 6975 6989
intro 6990
dne 6991
intro 6992
gen 6993
mp 6973 6974 6994
intro 6995
intro 6996
mp 6961 6962 6997
spec 3952 5 3953
mp 102 6999 3955
mp 379 7000 927
mp 204 927 7001
= 7 561
imp 7003 89
all 7004
imp 7005 89
* 1495 17
s 7007
= 4755 7008
imp 7009 89
all 7010
imp 7011 89
imp 7006 7012
all 7013
imp 7014 89
all 7015
imp 7016 89
* 384 5
= 7018 4960
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
= 169 112
imp 7025 89
all 7026
imp 7027 89
* 514 5
= 7029 4971
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 1522 7036
imp 4899 7037
imp 3394 7038
imp 3387 7039
imp 2908 3441
imp 229 7041
all 7042
* 685 5
s 5003
= 7044 7045
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 379 7052
imp 3527 7053
imp 7043 7054
imp 3437 7055
all 7056
= 216 519
imp 7058 89
all 7059
imp 7060 89
= 59 690
imp 7062 89
all 7063
imp 7064 89
imp 363 7065
imp 229 7066
all 7067
* 2699 5
* 3616 1
s 7070
= 7069 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 379 7078
imp 375 7079
imp 7068 7080
imp 7061 7081
all 7082
all 7083
spec 400 112 927
spec 7084 17 7085
spec 7057 17 7086
spec 7040 5 7087
mp 359 7088 927
mp 371 7089 927
mp 991 7090 1048
mp 7028 7091 927
= 7 563
imp 7093 89
all 7094
imp 7095 89
* 5092 17
s 7097
= 5124 7098
imp 7099 89
all 7100
imp 7101 89
imp 7096 7102
all 7103
imp 7104 89
all 7105
imp 7106 89
= 7 992
imp 7108 89
all 7109
imp 7110 89
* 3701 1
* 3732 17
s 7113
= 7112 7114
imp 7115 89
all 7116
imp 7117 89
imp 7111 7118
all 7119
imp 7120 89
all 7121
imp 7122 89
* 127 7098
+ 7124 17
* 5092 7125
s 7126
= 5124 7127
imp 7128 89
all 7129
imp 7130 89
imp 7096 7131
all 7132
* 17 4960
+ 7134 1
spec 7121 7135 927
* 2699 1
= 7137 5
imp 7138 89
all 7139
imp 7140 89
s 5202
* 4804 7142
* 112 7142
+ 7144 5
* 1495 7145
s 7146
= 1 7127
* 5092 1
s 7149
* 127 7150
+ 7151 1
* 5092 7152
s 7153
* 5094 7150
= 7154 7155
* 3732 1
s 7157
* 5 7158
+ 7159 1
* 3732 7160
s 7161
* 3732 5
s 7163
* 7164 7158
= 7162 7165
all 7166
spec 411 1495 927
spec 7167 112 7168
spec 7156 5 7169
refl 7147
law 7171
subst 7148 7147 7143 7170 7172
= 1 127
imp 7174 89
* 5094 7098
= 5124 7176
imp 7177 89
all 7178
imp 7179 89
* 3732 364
s 7181
= 7137 7182
imp 7183 89
all 7184
imp 7185 89
* 7182 5
= 7137 7187
imp 7188 89
all 7189
imp 7190 89
imp 7186 7191
= 5051 17
imp 7193 89
all 7194
imp 7195 89
= 5051 69
imp 7197 89
all 7198
imp 7199 89
imp 7196 7200
all 7201
* 193 512
s 7203
spec 249 7204 927
spec 7202 4804 7205
spec 7192 7142 7206
= 7 364
imp 7208 89
all 7209
imp 7210 89
= 7112 7182
imp 7212 89
all 7213
imp 7214 89
imp 5121 7215
spec 7216 1 927
spec 209 127 4694
spec 252 1 927
spec 251 127 7219
mp 7096 7220 927
mp 2735 7218 7221
mp 7175 7222 927
mp 7211 7217 7223
mp 5128 7207 7224
mp 7180 927 7225
intro 7226
* 3732 112
s 7228
* 7182 7229
= 7112 7230
imp 7231 89
all 7232
imp 7233 89
subst 1775 1 127 927 1863
* 992 690
s 7236
* 7237 1
= 7238 5
imp 7239 89
all 7240
imp 7241 89
* 7142 4804
= 1 7176
* 5094 1
* 1 5094
= 7245 7246
spec 66 4804 927
spec 7247 7142 7248
refl 7143
law 7250
subst 7244 7143 7243 7249 7251
* 563 519
s 7253
* 7254 1
= 7255 7098
imp 7256 89
all 7257
imp 7258 89
= 7238 7229
imp 7260 89
all 7261
imp 7262 89
* 7229 5
= 7238 7264
imp 7265 89
all 7266
imp 7267 89
imp 7263 7268
* 1006 810
s 7270
* 7271 1
= 7272 17
imp 7273 89
all 7274
imp 7275 89
= 7272 69
imp 7277 89
all 7278
imp 7279 89
imp 7276 7280
all 7281
* 561 512
s 7283
spec 249 7284 927
spec 7282 7142 7285
spec 7269 4804 7286
* 7284 17
= 7288 7142
spec 7257 17 927
mp 7289 7290 927
intro 7291
mp 7259 7287 7292
subst 7242 7243 7143 7252 7293
subst 7234 127 1 7235 7294
mp 7180 927 7295
intro 7296
mp 7175 7227 7297
intro 7298
dne 7299
subst 7141 7143 7147 7173 7300
intro 7301
gen 7302
mp 7133 7136 7303
intro 7304
mp 7123 927 7305
intro 7306
gen 7307
mp 7021 927 7308
intro 7309
dne 7310
mp 7107 927 7311
intro 7312
gen 7313
mp 7024 7092 7314
intro 7315
dne 7316
mp 7017 927 7317
intro 7318
gen 7319
mp 6936 7002 7320
intro 7321
dne 7322
intro 7323
intro 7324
gen 7325
mp 6951 6998 7326
mp 6939 6943 7327
intro 7328
intro 7329
gen 7330
gen 7331
mp 443 6932 7332
intro 7333
* 17 1098
+ 7335 5
* 112 7336
s 7337
= 7338 1
* 17 17
* 5 7340
* 1 7341
+ 1320 6031
+ 7342 7343
+ 51 7344
s 348
* 7346 1098
= 1 7347
= 7347 1
+ 51 6031
+ 51 1320
* 7350 7351
+ 51 6009
* 7353 1133
= 7354 1
+ 7342 6031
+ 7351 7356
* 5 6012
+ 7358 6009
+ 1133 7359
= 7360 1
+ 1320 7356
+ 51 7362
+ 1132 7359
+ 51 7364
= 7365 216
+ 7358 1
+ 1132 7367
+ 1132 1
+ 7358 7369
= 7368 7370
+ 1137 8
+ 5 1138
= 7372 7373
all 7374
spec 34 1320 927
spec 7375 7342 7376
spec 7371 6031 7377
refl 7363
law 7379
subst 7366 7362 7344 7378 7380
+ 1133 1
+ 51 7369
= 7382 7383
+ 1311 1
= 7385 6841
all 7386
spec 23 51 927
spec 7387 1320 7388
spec 7384 7356 7389
subst 7361 7363 7345 7381 7390
* 51 7351
* 6031 7351
+ 7392 7393
* 51 1133
* 6009 1133
+ 7395 7396
= 7397 1
+ 7351 7393
+ 1133 7396
= 7400 7382
= 7396 1
+ 6031 7342
+ 6009 1
+ 1 6009
= 7404 7405
spec 15 6031 927
spec 7406 7342 7407
* 6031 1320
+ 6326 7409
* 6009 51
* 6009 1132
+ 7411 7412
= 7413 1
+ 6031 7409
+ 6009 7412
= 7416 7404
= 7412 1
* 1 7340
* 5 7419
* 5 6011
* 17 7421
= 7422 1
* 64 7340
spec 6335 7340 6336
* 59 7340
* 69 6011
* 1 6011
= 7427 7428
= 70 1320
spec 66 5 927
spec 7430 1 7431
refl 7426
law 7433
subst 7429 59 64 7432 7434
= 1 7427
* 148 1
* 112 59
= 7437 7438
all 7439
spec 86 5 927
spec 7440 1 7441
spec 84 7340 7442
subst 7436 7426 7420 7443 7434
subst 7423 7426 7424 7435 7444
subst 7423 7424 7342 7425 7445
* 17 1320
* 5 7447
* 112 1132
* 17 7449
= 7450 70
= 7449 1
* 1320 17
* 1132 1
* 5 238
= 7454 7455
spec 85 17 5879
spec 7456 17 7457
* 70 17
* 148 112
= 7460 6500
= 238 6500
spec 66 17 927
spec 7462 1 7463
refl 7459
law 7465
subst 7461 70 1320 7464 7466
= 1 7460
spec 6265 1 6266
spec 7439 17 7469
subst 7468 7459 7447 7470 7466
subst 7452 7459 7453 7467 7471
subst 7452 7453 7419 7458 7472
refl 7448
law 7474
subst 7451 7447 7419 7473 7475
* 17 238
= 6353 7477
spec 7440 17 7441
spec 7478 1320 7479
subst 7418 7448 7420 7476 7480
subst 7418 7420 7342 7446 7481
refl 7415
law 7483
subst 7417 7409 7342 7482 7484
+ 1 7412
= 7413 7486
spec 53 6031 927
refl 7410
law 7489
subst 7487 6326 6031 7488 7490
subst 7414 7415 7403 7485 7491
* 6009 216
+ 7411 6353
= 7493 7494
* 6033 8
* 6033 5
+ 7497 6259
= 7496 7498
all 7499
spec 74 6031 927
spec 7500 51 7501
spec 7495 1320 7502
subst 7402 7410 7403 7492 7503
subst 7402 7403 7356 7408 7504
refl 7399
law 7506
subst 7401 7393 7356 7505 7507
+ 1 7396
= 7397 7509
= 7395 1
* 51 51
* 51 1320
+ 7512 7513
* 51 1132
+ 7512 7515
= 7516 1
+ 51 7513
+ 51 7515
= 7519 216
spec 56 1320 927
refl 7518
law 7522
subst 7520 7513 1320 7521 7523
+ 1 7515
= 7516 7525
spec 56 51 927
refl 7514
law 7528
subst 7526 7512 51 7527 7529
subst 7517 7518 7351 7524 7530
* 51 216
+ 7512 55
= 7532 7533
spec 6810 51 6811
spec 7534 1320 7535
subst 7511 7514 7351 7531 7536
refl 7394
law 7538
subst 7510 7392 7351 7537 7539
subst 7398 7399 7357 7508 7540
* 7353 1
+ 55 6353
= 7542 7543
spec 1315 6031 1316
spec 7544 7351 7545
subst 7355 7394 7357 7541 7546
subst 7355 7357 7345 7391 7547
* 7350 402
* 7353 1098
= 7550 7542
= 1098 1
+ 1320 51
+ 1 1132
= 7369 7554
spec 15 1320 927
spec 7555 51 7556
s 1320
= 1 1136
= 1136 1
+ 1320 0
s 7561
= 1160 193
add0 1320
law 7564
refl 7562
law 7566
subst 7563 7561 1320 7565 7567
addS 1320 0
law 7569
subst 7560 7562 7558 7568 7570
refl 7553
law 7572
subst 7559 7553 7558 7571 7573
= 1098 193
refl 402
law 7576
subst 7575 70 1320 7464 7577
subst 7552 7558 7553 7574 7578
subst 7552 7553 7351 7557 7579
refl 7549
law 7581
subst 7551 402 7351 7580 7582
* 1 1098
= 7347 7584
= 7346 1
+ 6031 51
spec 7406 51 7407
s 6031
+ 6009 51
= 1 7590
= 7590 1
+ 6031 0
s 7593
+ 6009 0
s 7595
= 7596 193
add0 6031
law 7598
refl 7594
law 7600
subst 7597 7593 6031 7599 7601
addS 6031 0
law 7603
subst 7592 7594 7589 7602 7604
refl 7587
law 7606
subst 7591 7587 7589 7605 7607
= 7346 193
spec 7462 5 7463
refl 407
law 7611
subst 7609 69 6031 7610 7612
subst 7586 7589 7587 7608 7613
subst 7586 7587 7350 7588 7614
refl 408
law 7616
subst 7585 407 7350 7615 7617
subst 7349 7549 7352 7583 7618
subst 7349 7352 7345 7548 7619
subst 7348 408 7345 7620 7617
+ 7344 51
+ 1132 6009
+ 7358 7623
+ 7624 51
= 7625 1
+ 51 7343
+ 7342 7627
+ 7358 216
+ 51 7367
= 7629 7630
* 17 6036
+ 7632 8
+ 7632 1
+ 5 7634
= 7633 7635
all 7636
spec 34 7342 927
spec 7637 51 7638
spec 7631 7343 7639
+ 7343 51
+ 7342 7641
+ 7623 51
+ 7358 7643
= 7644 7367
= 7643 1
+ 1320 7350
+ 1132 216
= 7648 7383
spec 7375 51 7376
spec 7649 6031 7650
+ 1320 7587
+ 1132 7590
= 7653 7369
refl 7652
law 7655
subst 7654 7587 7350 7588 7656
+ 7623 1
+ 1132 7404
= 7658 7659
+ 1137 5
+ 7661 1
= 7662 7372
all 7663
spec 23 1320 927
spec 7664 6031 7665
spec 7660 51 7666
subst 7646 7652 7647 7657 7667
subst 7646 7647 7627 7651 7668
refl 7642
law 7670
subst 7645 7641 7627 7669 7671
+ 7624 1
+ 7358 7658
= 7673 7674
+ 7632 5
+ 7676 1
= 7677 7633
all 7678
spec 23 7342 927
spec 7679 7343 7680
spec 7675 51 7681
subst 7626 7642 7628 7672 7682
subst 7626 7628 7345 7640 7683
s 7344
= 1 7625
+ 7344 0
s 7687
+ 7624 0
s 7689
= 7690 193
add0 7344
law 7692
refl 7688
law 7694
subst 7691 7687 7344 7693 7695
addS 7344 0
law 7697
subst 7626 7688 7685 7696 7698
refl 7622
law 7700
subst 7686 7622 7685 7699 7701
= 7338 193
= 7337 1
* 1 6031
+ 7705 5
+ 1 7706
* 17 7707
* 5 6009
+ 7709 17
+ 5 7710
* 112 7711
= 7712 1
* 17 7706
+ 70 7714
* 112 7710
+ 148 7716
= 7717 1
+ 1320 7714
+ 1132 7716
= 7720 7369
= 7716 1
* 17 7705
+ 7723 69
* 112 7709
+ 7725 348
= 7726 1
+ 7342 69
+ 7358 348
= 7729 7367
refl 7728
law 7731
subst 7730 69 6031 7610 7732
+ 1 348
= 7726 7734
= 7725 1
* 17 6031
* 1 7737
* 5 6700
= 7739 59
= 6700 1
* 6031 17
spec 7478 17 7479
* 69 17
= 6706 6500
refl 7744
law 7746
subst 7745 69 6031 7610 7747
= 1 6706
* 348 1
* 112 70
= 7750 7751
spec 6265 5 6266
spec 7752 17 7753
subst 7749 7744 7737 7754 7747
subst 7741 7744 7742 7748 7755
subst 7741 7742 7341 7743 7756
refl 7738
law 7758
subst 7740 7737 7341 7757 7759
* 1320 6031
spec 7456 6031 7457
* 70 6031
* 148 6009
= 7764 6010
refl 7763
law 7766
subst 7765 70 1320 7464 7767
= 1 7764
spec 7439 6031 7469
subst 7769 7763 7723 7770 7767
subst 7736 7763 7761 7768 7771
subst 7736 7761 7738 7762 7772
subst 7736 7738 7342 7760 7773
refl 7724
law 7775
subst 7735 7723 7342 7774 7776
subst 7727 7728 7356 7733 7777
+ 7709 1
* 112 7779
+ 7725 238
= 7780 7781
spec 6232 7705 6233
spec 7782 5 7783
subst 7722 7724 7356 7778 7784
refl 7719
law 7786
subst 7721 7714 7356 7785 7787
+ 1 7716
= 7717 7789
refl 7715
law 7791
subst 7790 70 1320 7464 7792
subst 7718 7719 7362 7788 7793
spec 6232 1 6233
spec 5400 7706 7795
subst 7713 7715 7362 7794 7796
subst 7713 7362 7344 7378 7797
= 7337 238
= 7336 1
+ 7706 1
+ 7710 5
= 7802 1
+ 7705 13
+ 7709 8
+ 5 7779
= 7805 7806
* 17 6033
+ 7808 8
+ 7808 1
+ 5 7810
= 7809 7811
all 7812
spec 34 7705 927
spec 7813 1 7814
spec 7807 5 7815
+ 7705 8
+ 7709 18
= 7818 7779
refl 7817
law 7820
subst 7819 8 13 5590 7821
+ 7710 1
+ 7709 25
= 7823 7824
+ 7808 5
+ 7826 1
= 7827 7809
all 7828
spec 23 7705 927
spec 7829 5 7830
spec 7825 1 7831
subst 7803 7817 7804 7822 7832
subst 7803 7804 7707 7816 7833
= 7336 13
= 7335 1
* 5 7351
* 17 1133
= 7838 1
+ 5 7705
spec 4718 7705 4719
* 5 1320
+ 5384 7842
* 17 1132
+ 5387 7844
= 7845 1
+ 5 7842
+ 17 7844
= 7848 25
= 7844 1
* 64 17
spec 6335 17 6336
* 59 17
* 69 112
= 7854 6500
refl 7853
law 7856
subst 7855 59 64 7432 7857
= 1 7854
spec 84 17 7442
subst 7859 7853 7842 7860 7857
subst 7850 7853 7851 7858 7861
subst 7850 7851 7705 7852 7862
refl 7847
law 7864
subst 7849 7842 7705 7863 7865
+ 1 7844
= 7845 7867
refl 7843
law 7869
subst 7868 5384 5 5410 7870
subst 7846 7847 7840 7866 7871
spec 5417 1320 5418
subst 7839 7843 7840 7872 7873
subst 7839 7840 7706 7841 7874
= 7335 70
refl 403
law 7877
subst 7876 402 7351 7580 7878
subst 7836 7837 7706 7875 7879
refl 404
law 7881
subst 7835 403 7706 7880 7882
subst 7800 7801 7707 7834 7883
refl 405
law 7885
subst 7799 404 7707 7884 7886
subst 7704 7708 7344 7798 7887
refl 406
law 7889
subst 7703 405 7344 7888 7890
subst 7339 7685 7622 7702 7891
subst 7339 7622 7345 7684 7892
subst 7339 7345 408 7621 7893
gen 7894
gen 7895
gen 7896
mp 412 7334 7897
intro 7898
* 774 5
* 7284 1
s 7901
= 7900 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
= 58 364
imp 7910 89
all 7911
spec 3393 193 927
spec 220 1 927
mp 220 7913 7914
= 113 127
imp 7916 89
all 7917
imp 7918 89
imp 635 186
imp 3209 7920
spec 6984 17 6985
spec 7921 112 7922
+ 193 5
= 7924 17
spec 421 5 927
+ 6 17
= 7927 1
+ 51 13
+ 168 5
= 1 7930
= 7930 1
+ 51 17
+ 7933 5
= 7934 1
+ 51 18
= 7936 216
refl 6841
law 7938
subst 7937 8 13 5590 7939
+ 7933 1
+ 51 25
= 7941 7942
spec 7387 5 7388
spec 7943 1 7944
subst 7935 6841 7929 7940 7945
= 7930 13
= 168 1
+ 5 51
spec 4718 51 4719
+ 17 51
= 1 7951
= 7951 1
+ 5 0
s 7954
+ 17 0
s 7956
= 7957 193
add0 5
law 7959
refl 7955
law 7961
subst 7958 7954 5 7960 7962
addS 5 0
law 7964
subst 7953 7955 6 7963 7965
refl 7949
law 7967
subst 7952 7949 6 7966 7968
subst 7948 7949 1311 7950 7969
refl 7
law 7971
subst 7947 6 1311 7970 7972
subst 7932 7385 7929 7946 7973
subst 7931 7 7929 7974 7972
+ 216 5
spec 7387 1 7388
spec 7386 5 7977
= 7927 42
= 6 1
spec 15 1 927
spec 14 51 7981
= 1 7949
= 7949 1
+ 1 0
s 7985
= 7955 193
add0 1
law 7988
refl 7986
law 7990
subst 7987 7985 1 7989 7991
addS 1 0
law 7993
subst 7984 7986 193 7992 7994
refl 1143
law 7996
subst 7983 1143 193 7995 7997
subst 7980 1143 216 7982 7998
refl 7924
law 8000
subst 7979 193 216 7999 8001
subst 7928 7976 7929 7978 8002
subst 7928 7929 7 7975 8003
subst 7928 7 17 927 8004
mp 7925 7926 8005
intro 8006
mp 423 7923 8007
mp 7919 8008 927
mp 1522 7915 8009
* 1448 5
s 7255
= 8011 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
* 774 1
* 773 773
* 773 8021
s 8022
= 8020 8023
imp 8024 89
all 8025
= 216 773
imp 8027 89
all 8028
imp 8029 89
spec 346 380 927
= 216 568
imp 8032 89
all 8033
imp 8034 89
imp 229 8035
imp 4907 8036
spec 236 168 927
spec 8037 364 8038
mp 4903 8039 4938
mp 3437 8040 927
mp 8030 8031 8041
* 1480 5
s 7238
= 8043 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
* 561 1447
* 1064 8052
+ 8053 5
* 1448 8054
= 8055 8012
imp 8056 89
all 8057
imp 8058 89
* 283 773
* 1097 8060
+ 8061 1
spec 8049 8062 927
* 774 8062
* 7284 8061
s 8065
= 8064 8066
spec 8057 8061 927
= 8055 1
* 774 8061
+ 8070 8020
* 1448 8053
+ 8072 8011
= 8073 1
+ 8070 8023
* 1447 1447
* 1447 8076
s 8077
+ 8072 8078
= 8079 1
* 513 8061
s 8081
+ 8070 8082
* 1426 8053
s 8084
+ 8072 8085
= 8086 1
+ 774 513
* 8088 8061
s 8089
+ 1448 1426
* 8091 8053
s 8092
* 1 8053
s 8094
= 8093 8095
= 1 7254
= 7254 1
+ 283 168
* 8099 512
s 8100
+ 561 283
* 8102 519
s 8103
= 8104 1
+ 773 513
s 8106
= 1 8091
+ 1448 1
+ 1447 1
s 8110
= 8109 8111
spec 11 773 927
spec 8112 513 8113
refl 8088
law 8115
subst 8108 8088 8107 8114 8116
= 8104 193
* 8102 1
+ 571 288
= 8119 8120
+ 563 5
* 8122 1
+ 4167 59
= 8123 8124
all 8125
spec 80 283 927
spec 8126 168 8127
spec 8121 512 8128
refl 8101
law 8130
subst 8118 8100 8106 8129 8131
subst 8105 8107 8088 8117 8132
* 1 519
s 8134
= 7254 8135
+ 283 17
s 8137
= 1 8102
addS 283 17
law 8140
refl 8099
law 8142
subst 8139 8099 8138 8141 8143
= 563 193
+ 561 112
= 1 8146
refl 8137
law 8148
subst 8147 8137 127 927 8149
refl 561
law 8151
subst 8145 127 8137 8150 8152
subst 5556 8138 8099 8144 8153
refl 7284
law 8155
subst 8136 561 8099 8154 8156
subst 8098 8101 8088 8133 8157
subst 8097 7284 8088 8158 8156
refl 8090
law 8160
subst 8096 8088 7284 8159 8161
+ 8070 8081
s 8163
+ 8072 8084
s 8165
= 8166 193
= 1 8092
* 8091 1
* 1448 1
* 1426 1
+ 8170 8171
= 8169 8172
+ 1480 5
* 8174 1
* 1480 1
+ 8176 59
= 8175 8177
all 8178
spec 80 774 927
spec 8179 513 8180
spec 8173 8061 8181
refl 8089
law 8183
subst 8168 8089 8163 8182 8184
refl 8164
law 8186
subst 8167 8163 8089 8185 8187
addS 8070 8081
law 8189
subst 8087 8164 8090 8188 8190
subst 8087 8090 8066 8162 8191
+ 8072 193
= 8079 8193
= 1 8084
= 8084 1
* 168 1097
* 512 8060
* 8197 8198
* 519 8052
* 1 8200
= 8201 8077
* 283 1064
= 1 8203
= 8203 1
* 168 5
* 283 8206
* 283 17
* 561 8208
= 8209 571
refl 8207
law 8211
subst 8210 8206 512 927 8212
+ 7709 1132
+ 6031 8214
+ 5 8215
= 1 8209
= 8209 1
+ 5 6031
* 1285 8219
* 1287 6014
= 8221 1
+ 8219 8214
+ 6014 1
+ 17 7404
= 8224 8225
spec 5290 6031 5291
spec 8226 8214 8227
* 51 8219
* 112 8219
+ 8229 8230
* 51 6014
* 127 6014
+ 8232 8233
= 8234 1
+ 8219 8230
+ 6014 8233
= 8237 8224
= 8233 1
+ 1132 7709
spec 1140 7709 1141
* 112 6031
+ 148 8242
* 127 6009
+ 146 8244
= 8245 1
+ 1132 8242
+ 1137 8244
= 8248 1138
= 8244 1
* 5 348
* 17 903
= 8252 70
refl 8251
law 8254
subst 8253 348 6009 6405 8255
* 1132 17
* 1137 1
* 17 1145
= 8258 8259
spec 7440 112 7441
spec 8260 17 8261
* 148 17
* 146 112
= 8264 6500
refl 8263
law 8266
subst 8265 148 1132 1149 8267
= 1 8264
* 146 1
* 127 70
= 8270 8271
spec 6716 5 6717
spec 8272 17 8273
subst 8269 8263 8242 8274 8267
subst 8250 8263 8257 8268 8275
subst 8250 8257 8251 8262 8276
subst 8250 8251 7709 8256 8277
refl 8247
law 8279
subst 8249 8242 7709 8278 8280
+ 1 8244
= 8245 8282
refl 8243
law 8284
subst 8283 148 1132 1149 8285
subst 8246 8247 8240 8281 8286
* 127 25
+ 146 1145
= 8288 8289
* 364 8
+ 998 5547
= 8291 8292
all 8293
spec 74 112 927
spec 8294 5 8295
spec 8290 6031 8296
subst 8239 8243 8240 8287 8297
subst 8239 8240 8214 8241 8298
refl 8236
law 8300
subst 8238 8230 8214 8299 8301
+ 1 8233
= 8234 8303
= 8232 1
* 51 6031
+ 1290 8306
+ 1292 6786
= 8308 1
+ 5 8306
+ 17 6786
= 8311 25
spec 56 6031 927
refl 8310
law 8314
subst 8312 8306 6031 8313 8315
+ 1 6786
= 8308 8317
refl 8307
law 8319
subst 8318 1290 5 1303 8320
subst 8309 8310 8219 8316 8321
spec 6806 6031 6812
subst 8305 8307 8219 8322 8323
refl 8231
law 8325
subst 8304 8229 8219 8324 8326
subst 8235 8236 8223 8302 8327
spec 1310 8219 1317
subst 8222 8231 8223 8328 8329
subst 8222 8223 8216 8228 8330
* 1285 8206
* 1287 8208
= 8333 1308
= 8208 1
* 7933 5
* 1285 17
= 8337 1
+ 1290 69
+ 1292 348
= 8340 1
+ 5 69
+ 17 348
= 8343 25
refl 8342
law 8345
subst 8344 69 6031 7610 8346
= 8340 7734
refl 8339
law 8349
subst 8348 1290 5 1303 8350
subst 8341 8342 8219 8347 8351
= 6886 6889
spec 1315 17 1316
spec 8353 5 8354
subst 8338 8339 8219 8352 8355
= 8208 1320
= 283 1
spec 3023 51 3024
= 1 1323
= 1323 1
= 1332 193
add0 17
law 8363
refl 7957
law 8365
subst 8362 7956 17 8364 8366
addS 17 0
law 8368
subst 8361 7957 168 8367 8369
refl 7951
law 8371
subst 8360 7951 168 8370 8372
subst 8358 7951 7933 8359 8373
refl 8206
law 8375
subst 8357 168 7933 8374 8376
subst 8335 8336 8219 8356 8377
refl 8332
law 8379
subst 8334 8206 8219 8378 8380
* 1 8208
= 8209 8382
subst 8383 283 1285 1347 8212
subst 8218 8332 8220 8381 8384
subst 8218 8220 8216 8331 8385
subst 8217 8207 8216 8386 8212
* 7933 1282
+ 17 1137
* 1285 8389
= 8390 1
+ 6031 7709
+ 1282 8392
+ 6009 7808
+ 8389 8394
= 8395 1
+ 1132 8392
+ 5 8397
+ 1137 8394
+ 17 8399
= 8400 25
= 8399 1
+ 6031 8240
+ 1137 7808
+ 6009 8404
= 8405 7404
refl 8403
law 8407
subst 8406 8240 8214 8241 8408
+ 1137 7404
+ 6009 1138
= 8410 8411
+ 6146 8
+ 6146 1
+ 5 8414
= 8413 8415
all 8416
spec 34 1132 927
spec 8417 6031 8418
spec 8412 7709 8419
subst 8402 8403 8215 8409 8420
refl 8398
law 8422
subst 8401 8397 8215 8421 8423
+ 8389 1
+ 17 1138
= 8425 8426
spec 5290 1132 5291
spec 8427 8392 8428
subst 8396 8398 8216 8424 8429
* 51 1282
* 17 1282
+ 8431 8432
* 51 8389
* 112 8389
+ 8434 8435
= 8436 1
+ 1282 8432
+ 8389 8435
= 8439 8425
= 8435 1
+ 69 7844
* 112 1137
+ 348 8443
= 8444 1
+ 6031 7844
+ 6009 8443
= 8447 7404
= 8443 1
* 6031 112
spec 7478 112 7479
* 348 127
= 8452 1146
refl 7854
law 8454
subst 8453 69 6031 7610 8455
= 1 8452
spec 7752 112 7753
subst 8457 7854 7844 8458 8455
subst 8449 7854 8450 8456 8459
subst 8449 8450 7709 8451 8460
refl 8446
law 8462
subst 8448 7844 7709 8461 8463
+ 1 8443
= 8444 8465
refl 8442
law 8467
subst 8466 69 6031 7610 8468
subst 8445 8446 8392 8464 8469
* 112 25
+ 348 238
= 8471 8472
spec 6232 5 6233
spec 8473 1132 8474
subst 8441 8442 8392 8470 8475
refl 8438
law 8477
subst 8440 8432 8392 8476 8478
+ 1 8435
= 8436 8480
= 8434 1
+ 1290 7515
* 51 1137
+ 1292 8484
= 8485 1
+ 5 7515
+ 17 8484
= 8488 25
spec 56 1132 927
refl 8487
law 8491
subst 8489 7515 1132 8490 8492
+ 1 8484
= 8485 8494
refl 8483
law 8496
subst 8495 1290 5 1303 8497
subst 8486 8487 1282 8493 8498
spec 6806 1132 6812
subst 8482 8483 1282 8499 8500
refl 8433
law 8502
subst 8481 8431 1282 8501 8503
subst 8437 8438 8393 8479 8504
spec 8353 1282 8354
subst 8391 8433 8393 8505 8506
subst 8391 8393 8216 8430 8507
* 7933 1097
* 1285 1064
= 8510 6886
refl 8509
law 8512
subst 8511 1097 1282 1351 8513
* 1 1064
= 8203 8515
refl 8197
law 8517
subst 8516 168 7933 8374 8518
subst 8205 8509 8388 8514 8519
subst 8205 8388 8216 8508 8520
subst 8205 8216 8207 8387 8521
subst 8205 8207 773 8213 8522
subst 8204 8197 773 8523 8518
* 1447 1
= 8525 8077
= 1 8200
= 8200 1
* 512 283
* 8529 773
* 519 561
* 8531 1447
* 1 1447
= 8532 8533
* 519 1
= 8535 8134
spec 66 512 927
spec 8536 283 8537
refl 8530
law 8539
subst 8534 8529 773 8538 8540
= 1 8532
* 8531 1
* 519 571
= 8543 8544
* 690 5
* 8546 1
* 690 59
= 8547 8548
all 8549
spec 86 512 927
spec 8550 283 8551
spec 8545 773 8552
subst 8542 8530 8198 8553 8540
subst 8528 8530 8021 8541 8554
refl 8198
law 8556
subst 8527 8198 8021 8555 8557
refl 8022
law 8559
subst 8526 8021 8198 8558 8560
subst 8202 773 8197 8524 8561
* 1064 1
* 1426 8563
* 8203 8535
= 8564 8565
* 5020 59
* 690 1
* 568 8568
= 8567 8569
all 8570
* 4163 59
* 2679 70
= 8572 8573
all 8574
all 8575
spec 354 168 927
spec 8576 512 8577
spec 8571 1097 8578
spec 8566 8060 8579
subst 8196 8199 8022 8562 8580
refl 8081
law 8582
subst 8195 8081 8022 8581 8583
refl 8075
law 8585
subst 8194 8022 8081 8584 8586
subst 8080 8083 8066 8192 8587
+ 8072 1
= 8073 8589
refl 8071
law 8591
subst 8590 8020 8023 927 8592
subst 8074 8075 8066 8588 8593
+ 8053 1
* 1448 8595
+ 8072 8170
= 8596 8597
* 1480 8
+ 8043 8176
= 8599 8600
all 8601
spec 74 774 927
spec 8602 8061 8603
spec 8598 1 8604
subst 8069 8071 8066 8594 8605
mp 8067 8068 8606
intro 8607
mp 8059 8063 8608
intro 8609
mp 8051 927 8610
intro 8611
gen 8612
mp 8026 8042 8613
intro 8614
dne 8615
mp 8019 927 8616
intro 8617
gen 8618
mp 7912 8010 8619
intro 8620
dne 8621
mp 7909 927 8622
intro 8623
gen 8624
mp 378 927 8625
intro 8626
dne 8627
intro 8628
intro 8629
intro 8630
intro 8631
gen 8632
gen 8633
gen 8634
gen 8635
mp 401 7899 8636
intro 8637
* 903 69
= 8639 1
* 112 83
* 112 69
* 127 8642
= 8643 1
* 112 6334
* 146 148
= 1 8646
spec 8272 70 8273
refl 350
law 8649
subst 8647 350 8645 8648 8650
= 8643 1145
= 8642 1
* 17 148
= 1 8654
= 8654 1
= 8654 70
refl 6334
law 8658
subst 8657 70 1320 7464 8659
subst 8656 7842 7705 7863 8660
subst 8655 6334 7705 8661 8659
* 17 64
= 8242 1
* 1 69
= 8251 59
refl 8665
law 8667
subst 8666 69 6031 7610 8668
* 1320 5
spec 7456 5 7457
* 70 5
= 8263 1320
refl 8672
law 8674
subst 8673 70 1320 7464 8675
= 1 8263
spec 7439 5 7469
subst 8677 8672 8663 8678 8675
subst 8664 8672 8670 8676 8679
subst 8664 8670 8665 8671 8680
subst 8664 8665 7705 8669 8681
= 8642 238
refl 83
law 8684
subst 8683 59 64 7432 8685
subst 8653 8663 7705 8682 8686
subst 8653 7705 6334 8662 8687
refl 8641
law 8689
subst 8652 83 6334 8688 8690
subst 8644 8645 350 8651 8691
spec 6715 59 6718
subst 8640 8641 350 8692 8693
gen 8694
gen 8695
gen 8696
gen 8697
mp 355 8638 8698
intro 8699
spec 337 1 927
mp 229 8701 927
* 168 1
* 17 7340
s 8704
= 8703 8705
imp 8706 89
all 8707
imp 8708 89
s 59
* 6 8710
= 8711 341
spec 8707 8710 927
s 64
* 193 8714
* 1 1
* 1 8716
s 8717
= 8715 8718
subst 941 5 193 927 943
s 6
* 6 5
s 8722
* 8721 8723
= 8724 1
+ 8716 8717
+ 8716 8726
+ 8716 8727
+ 1 8728
+ 1 8729
+ 1 8730
+ 51 8731
+ 51 8732
* 193 193
* 193 8734
s 8735
* 6 6
* 6 8737
s 8738
= 1 8739
= 8739 1
+ 8732 51
+ 339 340
+ 339 8743
+ 339 8744
+ 5 8745
+ 5 8746
+ 5 8747
+ 51 8748
+ 8749 51
= 8750 1
+ 8731 51
+ 51 8752
+ 8748 51
+ 51 8754
= 8755 216
= 8754 1
+ 51 8730
+ 1 8758
spec 6842 8730 6844
+ 8730 51
+ 1 8761
+ 8747 51
+ 5 8763
= 8764 8
= 8763 1
+ 51 8729
+ 1 8767
spec 6842 8729 6844
+ 8729 51
+ 1 8770
+ 8746 51
+ 5 8772
= 8773 8
= 8772 1
+ 51 8728
+ 1 8776
spec 6842 8728 6844
+ 8728 51
+ 1 8779
+ 8745 51
+ 5 8781
= 8782 8
= 8781 1
+ 51 8727
+ 8716 8785
+ 339 216
+ 339 1
+ 51 8788
= 8787 8789
+ 7340 8
+ 7340 1
+ 5 8792
= 8791 8793
all 8794
spec 34 8716 927
spec 8795 51 8796
spec 8790 8727 8797
+ 8727 51
+ 8716 8799
+ 8744 51
+ 339 8801
= 8802 8788
= 8801 1
+ 51 8726
+ 8716 8805
spec 8790 8726 8797
+ 8726 51
+ 8716 8808
+ 8743 51
+ 339 8810
= 8811 8788
= 8810 1
+ 51 8717
+ 8716 8814
spec 8790 8717 8797
+ 8717 51
+ 8716 8817
+ 340 51
+ 339 8819
= 8820 8788
+ 340 1
+ 1 340
= 8822 8823
spec 15 8717 927
spec 8824 51 8825
refl 8818
law 8827
subst 8821 8817 8814 8826 8828
+ 8743 1
+ 339 8822
= 8830 8831
+ 7340 5
+ 8833 1
= 8834 8791
all 8835
spec 23 8716 927
spec 8836 8717 8837
spec 8832 51 8838
subst 8813 8818 8815 8829 8839
subst 8813 8815 8805 8816 8840
refl 8809
law 8842
subst 8812 8808 8805 8841 8843
+ 8744 1
+ 339 8830
= 8845 8846
spec 8836 8726 8837
spec 8847 51 8848
subst 8804 8809 8806 8844 8849
subst 8804 8806 8785 8807 8850
refl 8800
law 8852
subst 8803 8799 8785 8851 8853
+ 8745 1
+ 339 8845
= 8855 8856
spec 8836 8727 8837
spec 8857 51 8858
subst 8784 8800 8786 8854 8859
subst 8784 8786 8776 8798 8860
refl 8780
law 8862
subst 8783 8779 8776 8861 8863
+ 8746 1
+ 5 8855
= 8865 8866
spec 22 8728 5333
spec 8867 51 8868
subst 8775 8780 8777 8864 8869
subst 8775 8777 8767 8778 8870
refl 8771
law 8872
subst 8774 8770 8767 8871 8873
+ 8747 1
+ 5 8865
= 8875 8876
spec 22 8729 5333
spec 8877 51 8878
subst 8766 8771 8768 8874 8879
subst 8766 8768 8758 8769 8880
refl 8762
law 8882
subst 8765 8761 8758 8881 8883
+ 8748 1
+ 5 8875
= 8885 8886
spec 22 8730 5333
spec 8887 51 8888
subst 8757 8762 8759 8884 8889
subst 8757 8759 8732 8760 8890
refl 8753
law 8892
subst 8756 8752 8732 8891 8893
+ 8749 1
+ 51 8885
= 8895 8896
spec 7387 8731 7388
spec 8897 51 8898
subst 8751 8753 8733 8894 8899
s 8732
= 1 8750
+ 8732 0
s 8903
+ 8749 0
s 8905
= 8906 193
add0 8732
law 8908
refl 8904
law 8910
subst 8907 8903 8732 8909 8911
addS 8732 0
law 8913
subst 8751 8904 8901 8912 8914
refl 8742
law 8916
subst 8902 8742 8901 8915 8917
= 8739 193
= 8738 1
+ 1 8716
+ 1 8921
+ 51 8922
* 216 8923
+ 5 339
+ 5 8925
+ 51 8926
* 1311 8927
= 8928 1
+ 1 8727
+ 8923 8930
+ 5 8744
+ 8927 8932
= 8933 1
+ 8922 8930
+ 51 8935
+ 8926 8932
+ 51 8937
= 8938 216
= 8937 1
+ 8921 8930
+ 1 8941
+ 8925 8932
+ 5 8943
= 8944 8
= 8943 1
+ 8716 8930
+ 1 8947
+ 339 8932
+ 5 8949
= 8950 8
+ 339 8
+ 5 8788
= 8952 8953
spec 8795 1 8796
spec 8954 8727 8955
refl 8948
law 8957
subst 8951 8947 8729 8956 8958
+ 8925 1
= 8960 8953
spec 22 8716 5333
spec 8961 8930 8962
subst 8946 8948 8730 8959 8963
refl 8942
law 8965
subst 8945 8941 8730 8964 8966
+ 8926 1
+ 5 8960
= 8968 8969
spec 22 8921 5333
spec 8970 8930 8971
subst 8940 8942 8731 8967 8972
refl 8936
law 8974
subst 8939 8935 8731 8973 8975
+ 8927 1
+ 51 8968
= 8977 8978
spec 7387 8922 7388
spec 8979 8930 8980
subst 8934 8936 8732 8976 8981
* 51 8923
* 1 8923
+ 8983 8984
* 51 8927
* 5 8927
+ 8986 8987
= 8988 1
+ 8923 8984
+ 8927 8987
= 8991 8977
= 8987 1
* 1 8922
+ 52 8994
* 5 8926
+ 5384 8996
= 8997 1
+ 1 8994
+ 5 8996
= 9000 8
= 8996 1
* 1 8921
+ 8716 9003
* 5 8925
+ 339 9005
= 9006 8788
* 5 8
+ 339 59
= 9008 9009
spec 73 1 5438
spec 9010 8716 9011
refl 9004
law 9013
subst 9007 9003 8726 9012 9014
spec 9010 8921 9011
subst 9002 9004 8727 9015 9016
refl 8999
law 9018
subst 9001 8994 8727 9017 9019
+ 1 8996
= 8997 9021
refl 8995
law 9023
subst 9022 52 1 5446 9024
subst 8998 8999 8930 9020 9025
spec 5453 8922 5454
subst 8993 8995 8930 9026 9027
refl 8990
law 9029
subst 8992 8984 8930 9028 9030
+ 1 8987
= 8988 9032
= 8986 1
* 51 8922
+ 7512 9035
* 51 8926
+ 7512 9037
= 9038 1
+ 51 9035
+ 51 9037
= 9041 216
= 9037 1
* 51 8921
+ 55 9044
* 51 8925
+ 1290 9046
= 9047 1
+ 1 9044
+ 5 9046
= 9050 8
= 9046 1
* 51 8716
+ 55 9053
* 51 339
+ 1290 9055
= 9056 1
+ 1 9053
+ 5 9055
= 9059 8
spec 56 8716 927
refl 9058
law 9062
subst 9060 9053 8716 9061 9063
+ 1 9055
= 9056 9065
refl 9054
law 9067
subst 9066 55 1 5939 9068
subst 9057 9058 8921 9064 9069
spec 6810 1 6811
spec 6809 8716 9071
subst 9052 9054 8921 9070 9072
refl 9049
law 9074
subst 9051 9044 8921 9073 9075
+ 1 9046
= 9047 9077
refl 9045
law 9079
subst 9078 55 1 5939 9080
subst 9048 9049 8922 9076 9081
spec 6809 8921 9071
subst 9043 9045 8922 9082 9083
refl 9040
law 9085
subst 9042 9035 8922 9084 9086
+ 1 9037
= 9038 9088
refl 9036
law 9090
subst 9089 7512 51 7527 9091
subst 9039 9040 8923 9087 9092
spec 7534 8922 7535
subst 9034 9036 8923 9093 9094
refl 8985
law 9096
subst 9033 8983 8923 9095 9097
subst 8989 8990 8931 9031 9098
spec 1315 1 1316
spec 1314 8923 9100
subst 8929 8985 8931 9099 9101
subst 8929 8931 8732 8982 9102
* 216 8734
* 1311 8737
= 9105 1312
= 8737 1
* 216 216
* 1311 1311
= 9109 1
+ 216 8921
spec 7386 8921 7977
* 1 216
+ 7532 9113
* 51 1311
* 5 1311
+ 9115 9116
= 9117 1
+ 216 9113
+ 1311 9116
= 9120 7385
= 9116 1
+ 52 8716
+ 5384 339
+ 1 339
= 9124 9125
refl 9123
law 9127
subst 9126 52 1 5446 9128
spec 5453 1 5454
subst 9122 9123 8921 9129 9130
refl 9119
law 9132
subst 9121 9113 8921 9131 9133
+ 1 9116
= 9117 9135
= 9115 1
+ 7512 1290
= 9138 1
+ 51 55
+ 51 1290
= 9141 216
refl 9140
law 9143
subst 9142 55 1 5939 9144
+ 1 1290
= 9138 9146
refl 7533
law 9148
subst 9147 7512 51 7527 9149
subst 9139 9140 216 9145 9150
spec 7534 1 7535
subst 9137 7533 216 9151 9152
refl 9114
law 9154
subst 9136 7532 216 9153 9155
subst 9118 9119 9111 9134 9156
spec 1314 216 9100
subst 9110 9114 9111 9157 9158
subst 9110 9111 8923 9112 9159
* 216 193
* 1311 6
= 9162 1312
refl 9161
law 9164
subst 9163 193 216 7999 9165
* 1 6
= 8737 9167
refl 8734
law 9169
subst 9168 193 216 7999 9170
subst 9107 9161 9108 9166 9171
subst 9107 9108 8923 9160 9172
refl 9104
law 9174
subst 9106 8734 8923 9173 9175
* 1 8737
= 8738 9177
refl 8735
law 9179
subst 9178 193 216 7999 9180
subst 8920 9104 8924 9176 9181
subst 8920 8924 8732 9103 9182
refl 8736
law 9184
subst 8919 8735 8732 9183 9185
subst 8741 8901 8742 8918 9186
subst 8741 8742 8733 8900 9187
subst 8740 8736 8733 9188 9185
+ 51 216
+ 51 8921
* 9190 9191
+ 51 1311
+ 51 8925
* 9193 9194
= 9195 1
+ 1 8930
+ 51 9197
+ 9191 9198
+ 5 8932
+ 51 9200
+ 9194 9201
= 9202 1
+ 8921 9198
+ 51 9204
+ 8925 9201
+ 51 9206
= 9207 216
= 9206 1
+ 8716 9198
+ 1 9210
+ 339 9201
+ 5 9212
= 9213 8
= 9212 1
+ 8716 9197
+ 51 9216
+ 339 9200
+ 51 9218
= 9219 216
= 9218 1
spec 8954 8930 8955
subst 9221 8948 8730 8959 9222
refl 9217
law 9224
subst 9220 9216 8730 9223 9225
spec 8790 9197 8797
subst 9215 9217 8758 9226 9227
refl 9211
law 9229
subst 9214 9210 8758 9228 9230
spec 8961 9198 8962
subst 9209 9211 8759 9231 9232
subst 9209 8759 8732 8760 9233
refl 9205
law 9235
subst 9208 9204 8732 9234 9236
+ 9194 1
+ 51 8960
= 9238 9239
spec 7387 8921 7388
spec 9240 9198 9241
subst 9203 9205 8733 9237 9242
* 51 9191
* 216 9191
+ 9244 9245
* 51 9194
* 1311 9194
+ 9247 9248
= 9249 1
+ 9191 9245
+ 9194 9248
= 9252 9238
= 9248 1
+ 1 8726
+ 9191 9255
+ 5 8743
+ 9194 9257
= 9258 1
+ 8921 9255
+ 51 9260
+ 8925 9257
+ 51 9262
= 9263 216
= 9262 1
+ 8716 9255
+ 1 9266
+ 339 9257
+ 5 9268
= 9269 8
spec 8954 8726 8955
refl 9267
law 9272
subst 9270 9266 8930 9271 9273
spec 8961 9255 8962
subst 9265 9267 9197 9274 9275
refl 9261
law 9277
subst 9264 9260 9197 9276 9278
spec 9240 9255 9241
subst 9259 9261 9198 9279 9280
* 1 9191
+ 9244 9282
* 5 9194
+ 9247 9284
= 9285 1
+ 9191 9282
+ 9194 9284
= 9288 9238
= 9284 1
+ 52 9003
+ 5384 9005
= 9292 1
+ 1 9003
+ 5 9005
= 9295 8
refl 9294
law 9297
subst 9296 9003 8726 9012 9298
+ 1 9005
= 9292 9300
refl 9291
law 9302
subst 9301 52 1 5446 9303
subst 9293 9294 9255 9299 9304
spec 5453 8921 5454
subst 9290 9291 9255 9305 9306
refl 9287
law 9308
subst 9289 9282 9255 9307 9309
+ 1 9284
= 9285 9311
= 9247 1
+ 7512 9044
+ 7512 9046
= 9315 1
+ 51 9044
+ 51 9046
= 9318 216
refl 9317
law 9320
subst 9319 9044 8921 9073 9321
= 9315 9077
refl 9314
law 9324
subst 9323 7512 51 7527 9325
subst 9316 9317 9191 9322 9326
spec 7534 8921 7535
subst 9313 9314 9191 9327 9328
refl 9283
law 9330
subst 9312 9244 9191 9329 9331
subst 9286 9287 9256 9310 9332
spec 1314 9191 9100
subst 9254 9283 9256 9333 9334
subst 9254 9256 9198 9281 9335
refl 9251
law 9337
subst 9253 9245 9198 9336 9338
+ 1 9248
= 9249 9340
refl 9246
law 9342
subst 9341 9244 9191 9329 9343
subst 9250 9251 9199 9339 9344
* 9193 1
+ 55 1312
= 9346 9347
spec 1315 216 1316
spec 9348 9191 9349
subst 9196 9246 9199 9345 9350
subst 9196 9199 8733 9243 9351
* 193 1
s 9353
* 9190 9354
* 9193 8723
= 9356 9346
= 8723 1
+ 8921 51
+ 8925 51
= 9360 1
+ 51 8716
+ 1 9362
spec 6842 8716 6844
+ 8716 51
+ 1 9365
+ 339 51
+ 5 9367
= 9368 8
= 8788 9125
spec 15 8716 927
spec 9370 51 9371
refl 9366
law 9373
subst 9369 9365 9362 9372 9374
spec 8961 51 8962
subst 9361 9366 9363 9375 9376
subst 9361 9363 9191 9364 9377
s 8921
= 1 9360
+ 8921 0
s 9381
+ 8925 0
s 9383
= 9384 193
add0 8921
law 9386
refl 9382
law 9388
subst 9385 9381 8921 9387 9389
addS 8921 0
law 9391
subst 9361 9382 9379 9390 9392
refl 9359
law 9394
subst 9380 9359 9379 9393 9395
= 8723 193
= 8722 1
* 216 1
* 1311 5
= 9400 1
+ 55 8716
+ 1290 339
= 9403 9125
refl 9402
law 9405
subst 9404 55 1 5939 9406
spec 1314 1 9100
subst 9401 9402 8921 9407 9408
= 8722 64
refl 9353
law 9411
subst 9410 193 216 7999 9412
subst 9398 9399 8921 9409 9413
refl 9354
law 9415
subst 9397 9353 8921 9414 9416
subst 9358 9379 9359 9396 9417
subst 9358 9359 9191 9378 9418
refl 9355
law 9420
subst 9357 9354 9191 9419 9421
* 1 8723
= 8724 9423
s 193
= 8721 1
+ 216 51
+ 1311 51
= 9428 1
+ 51 1143
+ 51 7949
= 9431 216
refl 9430
law 9433
subst 9432 1143 216 7982 9434
spec 7386 51 7977
subst 9429 9430 9190 9435 9436
s 216
= 1 9428
+ 216 0
s 9440
+ 1311 0
s 9442
= 9443 193
add0 216
law 9445
refl 9441
law 9447
subst 9444 9440 216 9446 9448
addS 216 0
law 9450
subst 9429 9441 9438 9449 9451
refl 9427
law 9453
subst 9439 9427 9438 9452 9454
= 8721 193
refl 9425
law 9457
subst 9456 193 216 7999 9458
subst 9426 9438 9427 9455 9459
subst 9426 9427 9190 9437 9460
* 9425 9354
refl 9462
law 9463
subst 9424 9425 9190 9461 9464
subst 8725 9355 9192 9422 9465
subst 8725 9192 8733 9352 9466
subst 8725 8733 8736 9189 9467
subst 8719 193 5 8720 9468
mp 8712 8713 9469
intro 9470
mp 8709 927 9471
intro 9472
gen 9473
mp 196 8702 9474
intro 9475
dne 9476
intro 9477
gen 9478
mp 347 8700 9479
intro 9480
spec 198 1 927
imp 229 2519
spec 189 0 927
spec 9483 1 9484
mp 229 9485 927
subst 1775 1 0 927 1863
mp 1771 9486 9487
intro 9488
mp 192 9482 9489
intro 9490
gen 9491
mp 338 9481 9492
intro 9493
imp 316 89
all 9495
= 3973 17
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 616 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
* 193 5
spec 300 9507 927
spec 9506 17 9508
imp 624 89
all 9510
imp 9511 89
spec 9510 1 927
imp 3980 624
* 381 1
+ 9515 5
= 9516 512
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 2876 9521
imp 9522 89
imp 9523 3258
all 9524
= 309 519
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 307 9530
imp 9531 89
= 519 318
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 307 9537
imp 9538 89
imp 9532 9539
all 9540
all 9541
spec 329 112 927
spec 9542 17 9543
spec 9525 5 9544
spec 9514 1 9545
mp 316 9546 927
mp 325 9513 9547
intro 9548
mp 9512 927 9549
intro 9550
gen 9551
mp 9496 9509 9552
intro 9553
dne 9554
gen 9555
gen 9556
gen 9557
mp 336 9494 9558
intro 9559
mp 315 927 4103
intro 9561
dne 9562
mp 307 927 9563
mp 313 927 927
intro 9565
intro 9566
mp 315 927 9567
intro 9568
dne 9569
spec 464 1 927
= 364 1
= 1 4116
subst 9573 309 127 927 4127
subst 9572 309 318 4128 9574
mp 319 9571 9575
intro 9576
mp 466 927 9577
intro 9578
gen 9579
mp 312 9570 9580
intro 9581
dne 9582
mp 322 9564 9583
intro 9584
intro 9585
gen 9586
gen 9587
gen 9588
gen 9589
mp 330 9560 9590
intro 9591
= 289 168
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 287 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 299 9602
all 9603
= 7 168
imp 9605 89
all 9606
imp 9607 89
+ 8703 5
= 9609 0
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9608 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
ind 299
+ 58 0
= 9621 0
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 220 9626
imp 9627 89
spec 9617 0 927
mp 220 927 7914
* 193 0
+ 9631 0
= 9632 0
spec 9623 0 927
* 6 0
+ 9635 0
= 9636 1
mul0 193
law 9638
add0 9631
law 9640
subst 9637 9631 0 9639 9641
mp 9633 9634 9642
intro 9643
mp 9625 9630 9644
intro 9645
mp 9628 9629 9646
intro 9647
mp 9619 9620 9648
+ 571 5
= 9650 283
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 7006 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
mp 293 927 927
intro 9661
intro 9662
mp 295 927 9663
intro 9664
dne 9665
+ 4167 5
= 9667 561
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
imp 7096 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
= 6 283
imp 9678 89
s 168
+ 9680 1
= 9681 561
imp 9682 89
all 9683
imp 9684 89
+ 571 168
= 9686 283
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
spec 9675 6 927
imp 7948 89
+ 1523 1
= 9696 5
imp 9697 89
all 9698
imp 9699 89
imp 9695 9700
imp 3283 9701
spec 210 6 927
spec 9702 283 9703
mp 3230 9704 927
mp 9679 9705 927
mp 9685 927 9706
+ 288 6
= 9708 168
spec 9688 1 927
+ 568 168
= 9711 1
s 289
s 4150
= 9714 193
refl 9713
law 9716
subst 9715 289 17 927 9717
addS 288 5
law 9719
subst 9712 9713 168 9718 9720
mp 9709 9710 9721
intro 9722
mp 9690 9707 9723
intro 9724
mp 9693 9694 9725
intro 9726
mp 9677 927 9727
intro 9728
+ 571 0
= 9730 283
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 4907 9735
imp 9736 89
spec 9675 0 927
spec 220 112 927
mp 4907 927 9739
* 283 193
+ 9741 0
= 9742 168
spec 9732 193 927
+ 4595 0
= 9745 1
+ 288 283
= 4436 1
+ 64 1
+ 64 168
= 9749 9750
= 1 561
= 1 168
refl 6
law 9754
subst 9753 6 283 927 9755
refl 283
law 9757
subst 9752 283 6 9756 9758
+ 58 6
refl 9760
law 9761
subst 9751 6 283 9759 9762
subst 9748 9708 168 9721 9763
mulS 283 1
law 9765
add0 9741
law 9767
subst 9746 9741 9747 9766 9768
subst 9746 9747 168 9764 9769
mp 9743 9744 9770
intro 9771
mp 9734 9740 9772
intro 9773
mp 9737 9738 9774
intro 9775
mp 9677 927 9776
intro 9777
mp 9679 9729 9778
intro 9779
dne 9780
mp 9677 927 9781
intro 9782
gen 9783
mp 292 9666 9784
intro 9785
dne 9786
intro 9787
mp 295 927 4326
intro 9789
dne 9790
mp 287 9788 9791
mp 9660 927 9792
intro 9793
gen 9794
mp 298 927 9795
intro 9796
dne 9797
intro 9798
gen 9799
mp 9604 9649 9800
gen 9801
mp 301 9592 9802
intro 9803
= 8 283
imp 9805 89
all 9806
imp 9807 89
imp 9808 268
imp 229 9809
all 9810
imp 9811 272
imp 9812 89
imp 9813 89
imp 229 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 280 9819
all 9820
= 8 0
imp 9822 89
all 9823
imp 9824 89
imp 9825 268
imp 229 9826
all 9827
imp 9828 200
imp 9829 89
imp 9830 89
imp 229 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
ind 280
= 59 168
imp 9838 89
all 9839
imp 9840 89
imp 9825 9841
imp 229 9842
all 9843
imp 102 89
imp 9844 9845
imp 9846 89
imp 9847 89
imp 220 9848
imp 9849 89
spec 9834 193 927
= 216 0
imp 9852 89
all 9853
imp 9854 89
spec 181 0 927
imp 108 229
imp 225 9857
all 9858
spec 125 51 927
spec 9859 1 9860
spec 9858 0 9861
mp 229 9862 927
mp 9825 9863 927
mp 9855 9856 9864
intro 9865
dne 9866
intro 9867
intro 9868
gen 9869
mp 9844 927 9870
mp 102 9871 3955
intro 9872
mp 9847 9630 9873
intro 9874
mp 9850 9851 9875
intro 9876
mp 9836 9837 9877
= 8 561
imp 9879 89
all 9880
imp 9881 89
imp 9882 268
imp 229 9883
all 9884
imp 635 89
imp 9885 9886
imp 9887 89
imp 9888 89
imp 229 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
* 5 168
= 216 9895
imp 9896 89
all 9897
imp 9898 89
* 17 283
= 59 9900
imp 9901 89
all 9902
imp 9903 89
imp 9808 9904
imp 229 9905
all 9906
= 113 9895
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9907 9912
imp 9913 89
imp 9914 89
imp 9899 9915
imp 9916 89
spec 9892 9167 927
= 216 168
imp 9919 89
all 9920
imp 9921 89
spec 236 1 927
spec 235 6 9923
mp 229 9924 927
spec 220 5 927
mp 9922 9925 9926
mp 9899 927 9927
imp 9753 89
= 70 112
imp 9930 89
all 9931
imp 9932 89
= 70 148
imp 9934 89
all 9935
imp 9936 89
imp 9933 9937
spec 249 1 927
spec 248 5 9939
spec 9938 168 9940
imp 363 416
imp 229 9942
spec 9943 1 927
mp 229 9944 927
spec 251 17 7219
spec 209 168 4694
mp 9808 9947 927
mp 9929 9948 927
mp 287 9946 9949
mp 264 9945 9950
mp 268 9941 9951
mp 9904 927 9952
intro 9953
= 64 9895
spec 9902 5 927
= 1320 9900
subst 1775 1 168 927 1863
* 1 283
= 288 9959
spec 66 168 927
spec 9960 5 9961
subst 9957 168 1 9958 9962
mp 9955 9956 9963
intro 9964
mp 9904 927 9965
intro 9966
mp 9929 9954 9967
intro 9968
dne 9969
intro 9970
intro 9971
gen 9972
mp 9907 927 9973
= 8 9895
imp 9975 89
all 9976
imp 9977 89
spec 2579 1 2580
spec 1613 9167 9979
mp 121 9980 927
spec 259 1 927
spec 258 6 9982
mp 9922 9983 9926
mp 9978 9981 9984
mp 9911 9974 9985
intro 9986
mp 9914 9928 9987
intro 9988
mp 9917 9918 9989
intro 9990
intro 9991
mp 121 927 927
intro 9993
intro 9994
mp 273 927 9995
intro 9996
dne 9997
mp 121 9992 9998
intro 9999
mp 271 927 927
intro 10001
intro 10002
mp 273 927 10003
intro 10004
dne 10005
mp 271 10000 10006
intro 10007
mp 274 927 927
intro 10009
intro 10010
mp 276 927 10011
intro 10012
dne 10013
mp 274 10008 10014
intro 10015
mp 276 927 3187
intro 10017
dne 10018
mp 229 10016 10019
intro 10020
mp 277 10021 927
mp 9894 927 10022
intro 10023
gen 10024
mp 279 927 10025
intro 10026
dne 10027
intro 10028
gen 10029
mp 9821 9878 10030
gen 10031
mp 282 9804 10032
intro 10033
+ 5387 1
= 10035 69
imp 10036 89
all 10037
imp 10038 89
= 25 5387
imp 10040 89
all 10041
imp 10042 89
= 113 6219
imp 10044 89
all 10045
imp 10046 89
+ 6219 1
= 10048 5
imp 10049 89
all 10050
imp 10051 89
imp 10052 121
imp 10047 10053
spec 1614 5384 1615
spec 10054 59 10055
= 5 5384
spec 1619 5384 1620
= 1 5387
refl 5384
law 10060
subst 10059 5384 5 5410 10061
mp 10057 10058 10062
mp 10043 10056 10063
= 10048 148
imp 10065 89
all 10066
imp 10067 89
imp 229 10068
imp 991 10069
= 147 1365
imp 10071 89
all 10072
imp 10073 89
imp 108 10074
imp 4899 10075
all 10076
* 364 17
+ 10078 1
= 10079 148
imp 10080 89
all 10081
imp 10082 89
imp 108 10083
imp 2222 10084
all 10085
all 10086
spec 157 5 927
spec 10087 5 10088
spec 10077 51 10089
spec 10070 1 10090
mp 3222 10091 3224
mp 229 10092 927
mp 10039 10064 10093
intro 10094
gen 10095
gen 10096
mp 260 10034 10097
intro 10098
+ 7951 1
= 10100 7949
imp 10101 89
all 10102
imp 10103 89
= 6098 18
imp 10105 89
all 10106
imp 10107 89
imp 10108 1611
all 10109
spec 166 5 927
spec 10110 1 10111
spec 164 51 10112
= 169 7949
imp 10114 89
all 10115
imp 10116 89
= 10100 168
imp 10118 89
all 10119
imp 10120 89
+ 1323 1
= 10122 283
imp 10123 89
all 10124
imp 10125 89
= 10122 5
imp 10127 89
all 10128
imp 10129 89
imp 3283 10130
imp 10126 10131
+ 1328 1
= 10133 17
imp 10134 89
all 10135
imp 10136 89
= 10133 5
imp 10138 89
all 10139
imp 10140 89
imp 108 10141
imp 10137 10142
all 10143
spec 125 7949 927
spec 10144 6 10145
spec 10132 1143 10146
= 7949 6
imp 7953 10130
spec 110 7949 927
spec 10149 6 10150
subst 9753 6 1311 7970 9755
subst 7953 1311 6 10152 7950
mp 10148 10151 10153
mp 10121 10147 10154
= 7 7949
imp 10156 89
all 10157
imp 10158 89
= 665 168
imp 10160 89
all 10161
imp 10162 89
imp 186 3283
imp 10163 10164
spec 3296 193 3297
spec 10165 1143 10166
mp 173 10167 927
= 193 1143
imp 7980 186
spec 110 193 927
spec 10170 1143 10171
subst 7983 1143 216 7982 7997
subst 7980 216 1143 10173 7999
mp 10169 10172 10174
mp 10159 10168 10175
mp 10117 10155 10176
mp 10104 10113 10177
intro 10178
gen 10179
gen 10180
mp 253 10099 10181
intro 10182
= 1145 348
imp 10184 89
all 10185
imp 10186 89
* 112 64
= 10188 69
spec 10185 64 927
* 127 6031
= 10191 1
* 238 5
* 1365 17
= 10194 1320
refl 10193
law 10196
subst 10195 238 17 927 10197
= 1 10194
spec 6716 1 6717
spec 6264 5 10200
subst 10199 10193 10188 10201 10197
subst 10192 10193 69 10198 10202
mp 10189 10190 10203
intro 10204
mp 10187 927 10205
intro 10206
gen 10207
mp 241 927 10208
intro 10209
dne 10210
intro 10211
gen 10212
gen 10213
gen 10214
mp 250 10183 10215
intro 10216
+ 7512 1
= 10218 69
imp 10219 89
all 10220
imp 10221 89
= 216 7512
imp 10223 89
all 10224
imp 10225 89
= 10218 5
imp 10227 89
all 10228
imp 10229 89
imp 10230 229
imp 10226 10231
spec 9859 7512 9860
spec 10232 59 10233
= 51 7512
= 51 1
imp 10236 229
spec 110 51 927
spec 10237 7512 10238
= 1 7512
refl 7512
law 10241
subst 10240 7512 51 7527 10242
mp 10235 10239 10243
mp 10226 10234 10244
= 10218 148
imp 10246 89
all 10247
imp 10248 89
imp 229 10249
imp 493 10250
= 4918 1365
imp 10252 89
all 10253
imp 10254 89
imp 108 10255
imp 359 10256
all 10257
spec 4933 5 4934
spec 10258 51 10259
spec 10251 1 10260
mp 225 10261 927
mp 229 10262 927
mp 10222 10245 10263
intro 10264
intro 10265
gen 10266
gen 10267
mp 237 10217 10268
intro 10269
imp 97 220
spec 175 0 927
spec 10271 1 10272
mp 97 10273 2524
gen 10274
mp 221 10270 10275
intro 10276
spec 3296 1 3297
spec 6983 5 10278
spec 3684 1 3685
mp 108 10280 927
mp 187 10281 927
mp 186 10279 10282
mp 204 10283 927
mp 3274 3275 10284
intro 10285
dne 10286
intro 10287
intro 10288
gen 10289
gen 10290
mp 215 10277 10291
intro 10292
mp 192 9482 927
spec 882 1 927
+ 561 5
= 10296 1
= 1 133
refl 135
law 10299
subst 10298 135 17 927 10300
subst 5201 17 135 10301 5208
= 10296 128
+ 51 3022
+ 112 193
+ 127 6
= 1 10306
= 10306 1
+ 112 216
+ 127 1311
= 10310 1
+ 51 113
+ 51 2815
= 10313 216
spec 1325 1 1326
refl 10312
law 10316
subst 10314 113 3022 10315 10317
+ 127 216
+ 51 128
= 10319 10320
spec 5789 51 5790
spec 10321 1 10322
subst 10311 10312 10304 10318 10323
= 10306 128
refl 10305
law 10326
subst 10325 193 216 7999 10327
subst 10308 10309 10304 10324 10328
subst 10307 10305 10304 10329 10327
+ 1285 1
+ 1287 5
= 10332 1
+ 1287 1
= 10334 10320
spec 7387 112 7388
spec 10335 1 10336
subst 10333 10312 10304 10318 10337
= 10296 13
refl 665
law 10340
subst 10339 283 1285 1347 10341
subst 10297 10331 10304 10338 10342
subst 10297 10304 10305 10330 10343
subst 10303 193 5 8720 10344
subst 10297 135 17 10302 10345
mp 6978 10295 10346
intro 10347
mp 884 927 10348
intro 10349
gen 10350
mp 196 10294 10351
intro 10352
dne 10353
mp 6981 927 10354
intro 10355
= 112 1
= 112 113
= 1 1331
refl 7956
law 10360
subst 10359 7956 17 8364 10361
subst 10358 0 1 9487 10362
subst 10357 25 5 927 10363
mp 37 927 10364
intro 10365
dne 10366
mp 6981 927 10367
intro 10368
mp 192 10356 10369
intro 10370
dne 10371
mp 6981 927 10372
intro 10373
gen 10374
mp 107 927 10375
intro 10376
dne 10377
intro 10378
intro 10379
gen 10380
gen 10381
mp 211 10293 10382
intro 10383
imp 186 89
= 8 168
imp 10386 89
all 10387
imp 10388 89
imp 10385 10389
all 10390
imp 206 10391
all 10392
imp 97 89
imp 10394 9825
all 10395
ind 206
mp 97 927 2524
intro 10398
dne 10399
intro 10400
gen 10401
mp 10396 10397 10402
= 25 283
imp 10404 89
all 10405
imp 10406 89
spec 175 1 927
spec 174 17 10408
imp 9886 363
spec 10410 1 927
= 562 6
imp 10412 89
all 10413
imp 10414 89
imp 635 10415
spec 175 17 927
spec 10416 1 10417
mp 121 10418 927
subst 3293 193 5 8720 10419
mp 6981 927 10420
intro 10421
mp 272 10411 10422
mp 264 10409 10423
subst 9882 193 5 8720 10424
mp 10407 927 10425
intro 10426
gen 10427
mp 196 10294 10428
intro 10429
dne 10430
mp 10389 927 10431
intro 10432
spec 97 6 927
subst 9808 0 1 9487 10434
mp 10389 927 10435
intro 10436
mp 192 10433 10437
intro 10438
dne 10439
intro 10440
gen 10441
intro 10442
gen 10443
mp 10393 10403 10444
mp 207 10384 10445
intro 10446
= 193 0
imp 10448 89
= 6 193
imp 10450 89
all 10451
imp 10452 89
imp 10449 10453
imp 198 10454
all 10455
= 0 0
imp 10457 89
= 0 193
imp 10459 89
all 10460
imp 10461 89
imp 10458 10462
ind 198
mp 10457 927 2536
intro 10465
dne 10466
intro 10467
mp 10463 10464 10468
= 193 193
spec 10451 1 927
refl 193
law 10472
mp 10470 10471 10473
intro 10474
intro 10475
intro 10476
gen 10477
mp 10456 10469 10478
mp 199 10447 10479
intro 10480
mp 186 10279 927
spec 110 1 927
spec 109 5 10483
subst 941 5 1 927 943
mp 1775 10484 10485
mp 204 10482 10486
mp 3274 3275 10487
intro 10488
intro 10489
gen 10490
gen 10491
mp 190 10481 10492
intro 10493
nz 1
law 10495
+ 5 193
= 10497 7954
+ 1 6
= 10499 7985
= 6 0
imp 10500 10501
+ 1 168
= 10503 13
= 168 5
imp 10504 10505
all 10506
spec 46 193 927
spec 10507 0 10508
spec 10502 5 10509
+ 17 6
= 10511 1
= 1 7956
refl 7954
law 10514
subst 10513 7954 5 7960 10515
subst 7932 5 7954 10516 927
+ 17 1311
= 10518 1
+ 17 216
= 10520 7942
spec 5632 51 5633
spec 10521 1 10522
subst 10519 6841 7929 7940 10523
= 10511 25
refl 10497
law 10526
subst 10525 193 216 7999 10527
subst 10512 6840 7929 10524 10528
subst 10512 7929 7 7975 10529
subst 10512 7 7954 10517 10530
mp 10498 10510 10531
mp 10448 10496 10532
mp 89 927 10533
intro 10534
gen 10535
mp 179 927 10536
intro 10537
dne 10538
intro 10539
gen 10540
mp 182 10494 10541
intro 10542
spec 10161 1 927
+ 283 5
= 10545 193
= 1 135
refl 25
law 10548
subst 10547 25 5 927 10549
subst 941 5 25 10550 943
= 10545 1
+ 51 42
s 25
s 135
= 1 10555
= 10555 1
+ 42 51
+ 5 112
+ 10559 51
= 10560 1
+ 1 7933
spec 6842 17 6844
+ 1 7951
+ 5 1323
= 10565 8
refl 10564
law 10567
subst 10566 7951 7933 8359 10568
+ 10559 1
= 10570 5630
spec 22 17 5333
spec 10571 51 10572
subst 10561 10564 10562 10569 10573
subst 10561 10562 10553 10563 10574
s 42
= 1 10560
+ 42 0
s 10578
+ 10559 0
s 10580
= 10581 193
add0 42
law 10583
refl 10579
law 10585
subst 10582 10578 42 10584 10586
addS 42 0
law 10588
subst 10561 10579 10576 10587 10589
refl 10558
law 10591
subst 10577 10558 10576 10590 10592
= 10555 193
spec 3023 1 3024
refl 10554
law 10596
subst 10594 25 42 10595 10597
subst 10557 10576 10558 10593 10598
subst 10557 10558 10553 10575 10599
subst 10556 10554 10553 10600 10597
+ 1285 5
= 10602 1
+ 51 135
= 10604 216
refl 7942
law 10606
subst 10605 25 42 10595 10607
= 10331 10312
spec 7387 17 7388
spec 10609 1 10610
subst 10603 7942 10553 10608 10611
= 10545 13
refl 169
law 10614
subst 10613 168 7933 8374 10615
subst 10552 7941 10553 10612 10616
subst 10552 10553 10554 10601 10617
subst 10546 25 5 10551 10618
mp 170 10544 10619
intro 10620
mp 10163 927 10621
intro 10622
gen 10623
mp 107 927 10624
intro 10625
dne 10626
intro 10627
gen 10628
gen 10629
mp 176 10543 10630
intro 10631
spec 130 1 927
+ 113 5
= 10634 18
= 6098 113
= 2815 112
imp 10636 10637
= 2649 8
= 2648 5
imp 10639 10640
all 10641
spec 40 113 927
spec 10642 17 10643
spec 10638 5 10644
+ 2815 17
= 10646 1
+ 1 10559
+ 133 5
= 1 10649
= 10649 1
+ 17 127
+ 10652 5
= 10653 1
+ 5 3022
spec 32 112 5648
+ 17 2815
= 10657 25
refl 5630
law 10659
subst 10658 113 3022 10315 10660
+ 10652 1
+ 17 128
= 10662 10663
spec 5290 112 5291
spec 10664 1 10665
subst 10654 5630 10655 10661 10666
subst 10654 10655 10648 10656 10667
= 10649 13
spec 1325 5 1326
refl 159
law 10671
subst 10669 135 10559 10670 10672
subst 10651 10570 10648 10668 10673
subst 10650 159 10648 10674 10672
+ 3022 5
+ 5 127
+ 10677 17
= 10678 1
+ 1 135
+ 5 133
= 10681 8
refl 10680
law 10683
subst 10682 135 10559 10670 10684
+ 10677 1
= 10686 5798
spec 22 112 5333
spec 10687 5 10688
subst 10679 10680 10648 10685 10689
= 10646 42
refl 10634
law 10692
subst 10691 113 3022 10315 10693
subst 10647 10676 10648 10690 10694
subst 10647 10648 159 10675 10695
subst 10647 159 18 927 10696
mp 10635 10645 10697
mp 114 10633 10698
intro 10699
mp 132 927 10700
intro 10701
gen 10702
mp 162 927 10703
intro 10704
dne 10705
intro 10706
gen 10707
gen 10708
gen 10709
mp 167 10632 10710
intro 10711
= 1227 146
imp 10713 89
all 10714
imp 10715 89
= 1239 945
imp 10717 89
all 10718
imp 10719 89
+ 1132 1145
+ 945 10721
= 10722 146
spec 10718 10721 927
+ 1137 64
+ 952 10725
= 10726 6500
= 1 5170
refl 475
law 10729
subst 10728 475 127 927 10730
subst 4118 127 475 10731 4120
* 5170 5
+ 1137 10733
+ 952 10734
* 5170 1
= 10735 10736
= 1 2815
refl 113
law 10739
subst 10738 113 17 927 10740
subst 5201 17 113 10741 5208
= 10735 1
+ 1132 6146
+ 5214 10744
+ 64 10745
* 475 113
* 5170 2815
= 1 10748
= 10748 1
+ 5 364
* 10751 3022
+ 17 512
* 10753 10677
= 10754 1
+ 64 1132
+ 5214 6146
+ 10756 10757
+ 6031 1137
* 127 512
+ 5233 10760
+ 10759 10761
= 10762 1
+ 1132 10757
+ 64 10764
+ 1137 10761
+ 6031 10766
= 10767 6049
+ 1137 5260
+ 5233 1138
= 10769 10770
spec 8417 5214 8418
spec 10771 6146 10772
refl 10765
law 10774
subst 10768 10764 10745 10773 10775
+ 10759 1
+ 6031 1138
= 10777 10778
spec 6166 1132 6167
spec 10779 10757 10780
subst 10763 10765 10746 10776 10781
* 5 3022
* 364 3022
+ 10783 10784
* 17 10677
* 512 10677
+ 10786 10787
= 10788 1
+ 10756 10784
+ 10759 10787
= 10791 10777
= 10787 1
+ 5547 945
+ 1015 952
= 10795 1
+ 5214 945
+ 5233 952
= 10798 5260
spec 5863 112 5864
refl 10797
law 10801
subst 10799 945 6146 10800 10802
+ 1 952
= 10795 10804
refl 10794
law 10806
subst 10805 5547 5214 5865 10807
subst 10796 10797 10757 10803 10808
* 512 8
+ 1015 5862
= 10810 10811
* 519 8
* 519 5
+ 10814 8535
= 10813 10815
all 10816
spec 74 364 927
spec 10817 1 10818
spec 10812 112 10819
subst 10793 10794 10757 10809 10820
refl 10790
law 10822
subst 10792 10784 10757 10821 10823
+ 1 10787
= 10788 10825
= 10786 1
+ 59 1132
+ 69 1137
= 10829 1139
refl 10828
law 10831
subst 10830 59 64 7432 10832
spec 5401 1 5402
spec 72 112 10834
subst 10827 10828 10756 10833 10835
refl 10785
law 10837
subst 10826 10783 10756 10836 10838
subst 10789 10790 10758 10824 10839
* 10753 1
+ 70 5862
= 10841 10842
* 135 1
+ 238 59
= 10844 10845
all 10846
spec 80 5 927
spec 10847 364 10848
spec 10843 3022 10849
subst 10755 10785 10758 10840 10850
subst 10755 10758 10746 10782 10851
* 10751 113
* 10753 2815
= 10854 10841
refl 10853
law 10856
subst 10855 113 3022 10315 10857
* 1 2815
= 10748 10859
spec 5495 5 5496
refl 10747
law 10862
subst 10860 475 10751 10861 10863
subst 10750 10853 10752 10858 10864
subst 10750 10752 10746 10852 10865
subst 10749 10747 10746 10866 10863
+ 5214 1132
+ 64 10868
+ 6146 10869
+ 5233 1137
+ 6031 10871
+ 10760 10872
= 10873 1
+ 6146 10868
+ 64 10875
+ 10760 10871
+ 6031 10877
= 10878 6049
= 10877 1
+ 6146 1132
+ 5214 10881
+ 10760 1137
+ 5233 10883
= 10884 5260
+ 10760 1
+ 1 10760
= 10886 10887
spec 15 6146 927
spec 10888 1132 10889
refl 10882
law 10891
subst 10885 10881 10744 10890 10892
+ 10760 5260
+ 5233 10886
= 10894 10895
* 364 519
+ 10897 8
+ 10897 1
+ 5 10899
= 10898 10900
all 10901
spec 34 6146 927
spec 10902 5214 10903
spec 10896 1132 10904
subst 10880 10882 10745 10893 10905
refl 10876
law 10907
subst 10879 10875 10745 10906 10908
+ 10760 6049
+ 6031 10886
= 10910 10911
spec 10902 64 10903
spec 10912 10868 10913
subst 10874 10876 10746 10909 10914
* 475 1
+ 1132 10916
+ 6146 10917
+ 10760 10734
= 10919 10886
= 10734 1
+ 64 5214
+ 1132 10922
+ 6031 5233
+ 1137 10924
= 10925 1
+ 1132 5214
+ 64 10927
+ 1137 5233
+ 6031 10929
= 10930 6049
spec 1140 5214 1141
refl 10928
law 10933
subst 10931 10927 10868 10932 10934
+ 1137 6049
= 10936 10778
spec 8417 64 8418
spec 10937 5214 10938
subst 10926 10928 10869 10935 10939
= 10734 1138
= 10733 1
* 10751 1
* 10753 5
= 10944 1
+ 59 5547
+ 69 1015
= 10947 1
+ 64 5547
+ 6031 1015
= 10950 6049
refl 10949
law 10952
subst 10951 5547 5214 5865 10953
= 10947 5869
refl 10946
law 10956
subst 10955 59 64 7432 10957
subst 10948 10949 10922 10954 10958
spec 10843 1 10849
subst 10945 10946 10922 10959 10960
= 10733 64
refl 10916
law 10963
subst 10962 475 10751 10861 10964
subst 10942 10943 10922 10961 10965
refl 10917
law 10967
subst 10941 10916 10922 10966 10968
subst 10921 10923 10869 10940 10969
refl 10918
law 10971
subst 10920 10917 10869 10970 10972
+ 1 10734
= 10735 10974
+ 945 10917
refl 10976
law 10977
subst 10975 945 6146 10800 10978
subst 10743 10918 10870 10973 10979
subst 10743 10870 10746 10915 10980
subst 10743 10746 10747 10867 10981
subst 10737 113 17 10742 10982
subst 10727 475 127 10732 10983
mp 10723 10724 10984
intro 10985
mp 10720 927 10986
intro 10987
gen 10988
mp 116 927 10989
intro 10990
dne 10991
mp 10716 927 10992
intro 10993
gen 10994
mp 131 927 10995
intro 10996
dne 10997
intro 10998
intro 10999
gen 11000
gen 11001
gen 11002
gen 11003
mp 158 10712 11004
intro 11005
+ 364 112
+ 11007 1
= 11008 133
imp 11009 89
all 11010
imp 11011 89
+ 512 127
+ 11013 1
= 11014 11007
imp 11015 89
all 11016
imp 11017 89
+ 11007 8
= 11019 133
spec 11016 8 927
+ 11013 18
= 11022 3022
+ 5170 1
= 11022 11024
= 11022 1
+ 112 364
+ 5 11027
+ 1 11028
+ 475 113
+ 5170 2815
= 1 11031
= 11031 1
+ 10751 3022
+ 10753 10677
= 11035 1
+ 1 11027
+ 5 11037
spec 32 11027 5648
+ 364 3022
+ 5 11040
+ 512 10677
+ 17 11042
= 11043 25
= 11042 1
+ 1 11007
+ 5 11013
= 11047 8
spec 5495 112 5496
refl 11046
law 11050
subst 11048 11007 11027 11049 11051
+ 512 8
+ 5 2440
= 11053 11054
+ 519 8
+ 5 2455
= 11056 11057
all 11058
spec 34 364 927
spec 11059 1 11060
spec 11055 112 11061
subst 11045 11046 11037 11052 11062
refl 11041
law 11064
subst 11044 11040 11037 11063 11065
+ 10753 1
+ 17 2440
= 11067 11068
spec 5290 364 5291
spec 11069 3022 11070
subst 11036 11041 11038 11066 11071
subst 11036 11038 11029 11039 11072
+ 10751 113
+ 10753 2815
= 11075 11067
refl 11074
law 11077
subst 11076 113 3022 10315 11078
+ 1 2815
= 11031 11080
refl 11030
law 11082
subst 11081 475 10751 10861 11083
subst 11033 11074 11034 11079 11084
subst 11033 11034 11029 11073 11085
subst 11032 11030 11029 11086 11083
+ 11027 13
+ 127 512
+ 11089 5342
= 11090 1
+ 1 10751
+ 112 11092
+ 5 10753
+ 127 11094
= 11095 1
+ 112 10751
+ 1 11097
+ 127 10753
+ 5 11099
= 11100 8
+ 127 25
= 11102 10663
spec 5789 5 5790
spec 11103 364 11104
refl 11098
law 11106
subst 11101 11097 11028 11105 11107
spec 5799 10751 5800
subst 11096 11098 11029 11108 11109
+ 364 13
+ 112 11111
+ 512 5342
+ 127 11113
= 11114 128
= 11113 1
+ 1 475
+ 5 5170
= 11118 8
refl 11117
law 11120
subst 11119 475 10751 10861 11121
spec 11055 5 11061
subst 11116 11117 11092 11122 11123
refl 11112
law 11125
subst 11115 11111 11092 11124 11126
+ 11089 1
+ 127 2440
= 11128 11129
+ 475 1
= 11131 5786
all 11132
spec 23 112 927
spec 11133 364 11134
spec 11130 13 11135
subst 11091 11112 11093 11127 11136
subst 11091 11093 11029 11110 11137
+ 11027 8
+ 11089 18
= 11140 11128
refl 11139
law 11142
subst 11141 8 13 5590 11143
+ 1 18
= 11022 11145
refl 11019
law 11147
subst 11146 11007 11027 11049 11148
subst 11026 11139 11088 11144 11149
subst 11026 11088 11029 11138 11150
subst 11026 11029 11030 11087 11151
subst 11025 113 17 10742 11152
subst 11023 475 127 10732 11153
mp 11020 11021 11154
intro 11155
mp 11018 927 11156
intro 11157
gen 11158
mp 116 927 11159
intro 11160
dne 11161
mp 11012 927 11162
intro 11163
gen 11164
mp 131 927 11165
intro 11166
dne 11167
intro 11168
intro 11169
gen 11170
gen 11171
gen 11172
gen 11173
mp 145 11006 11174
intro 11175
= 5797 17
spec 2220 8 927
+ 364 18
= 11179 1
= 11179 13
= 1 2648
subst 11182 2815 112 927 2821
refl 112
law 11184
subst 7174 112 2815 11183 11185
+ 1 10677
+ 2648 5
= 1 11188
= 11188 1
+ 3019 5
= 11191 1
+ 5 1324
spec 32 127 5648
+ 17 475
= 11195 25
spec 5557 1 5558
refl 5798
law 11198
subst 11196 128 1324 11197 11199
+ 3019 1
+ 17 2070
= 11201 11202
spec 5290 127 5291
spec 11203 1 11204
subst 11192 5798 11193 11200 11205
subst 11192 11193 11187 11194 11206
= 11188 13
spec 5557 5 5558
refl 6098
law 11210
subst 11208 2815 10677 11209 11211
subst 11190 10686 11187 11207 11212
subst 11189 6098 11187 11213 11211
+ 127 13
+ 364 5342
= 11216 1
+ 5 2648
= 11218 8
refl 11080
law 11220
subst 11219 2815 10677 11209 11221
all 11055
spec 34 127 927
spec 11223 1 11224
spec 5788 5 11225
subst 11217 11080 11187 11222 11226
= 11179 2070
refl 5797
law 11229
subst 11228 8 13 5590 11230
subst 11180 11215 11187 11227 11231
subst 11180 11187 6098 11214 11232
subst 11181 2815 112 11186 11233
subst 11180 113 17 10742 11234
mp 11177 11178 11235
intro 11236
mp 2222 927 11237
intro 11238
gen 11239
mp 116 927 11240
intro 11241
dne 11242
mp 1611 927 11243
intro 11244
gen 11245
mp 116 927 11246
intro 11247
dne 11248
intro 11249
intro 11250
gen 11251
gen 11252
gen 11253
mp 126 11176 11254
intro 11255
= 7954 1
spec 106 0 927
= 7956 1
subst 11259 5 1 927 7960
mp 11257 11258 11260
intro 11261
intro 11262
gen 11263
gen 11264
mp 111 11256 11265
intro 11266
= 1143 193
spec 100 51 927
= 1 6
subst 11270 193 216 7999 10473
subst 7984 216 193 11271 7982
mp 11268 11269 11272
intro 11273
gen 11274
mp 103 11267 11275
intro 11276
spec 95 1 927
spec 3 1 927
mp 3 11278 11279
intro 11280
gen 11281
mp 98 11277 11282
intro 11283
= 7985 1
spec 90 0 927
mp 11285 11286 7989
intro 11287
gen 11288
mp 93 11284 11289
intro 11290
* 69 193
* 5 193
* 17 11293
= 11292 11294
imp 84 11295
all 11296
* 59 0
* 1 0
* 5 11299
= 11298 11300
ind 84
* 69 0
= 11303 1
* 5 0
= 2602 70
= 1 11305
mul0 1
law 11308
refl 11299
law 11310
subst 11307 11299 0 11309 11311
refl 11305
law 11313
subst 11306 0 11299 11312 11314
= 1 2602
mul0 5
law 11317
subst 11316 11305 0 11318 11314
subst 1771 11305 11300 11315 11319
mul0 59
law 11321
subst 11304 0 11300 11320 11322
mp 11301 11302 11323
* 348 6
= 11325 1
+ 82 69
* 348 5
+ 11328 348
= 11329 1
+ 83 69
+ 8642 348
= 11332 1
+ 59 5
* 17 11334
+ 69 17
* 112 11336
= 11337 238
* 17 6
= 1 11339
mulS 5 1
law 11341
refl 11293
law 11343
subst 11340 11293 11334 11342 11344
refl 11335
law 11346
subst 11338 11334 11293 11345 11347
= 1 11337
+ 69 1
* 112 11350
+ 8642 238
= 11351 11352
spec 6232 59 6233
spec 11353 5 11354
subst 11349 11335 11331 11355 11347
subst 11333 11335 11294 11348 11356
= 11329 7734
refl 11327
law 11359
subst 11358 82 83 927 11360
subst 11330 11331 11294 11357 11361
mulS 69 1
law 11363
subst 11326 11327 11294 11362 11364
intro 11365
gen 11366
mp 11297 11324 11367
gen 11368
gen 11369
mp 87 11291 11370
intro 11371
+ 112 17
* 11373 5
= 11374 1
* 1 18
* 5 11373
= 11377 1
+ 1320 64
+ 1132 6031
= 11380 1
+ 70 64
+ 148 6031
= 11383 2554
spec 66 1 927
spec 65 5 11385
refl 11382
law 11387
subst 11384 64 59 11386 11388
+ 1 6031
= 11380 11390
spec 65 17 11385
refl 11379
law 11393
subst 11391 1320 70 11392 11394
subst 11381 11382 77 11389 11395
* 5 113
+ 1132 59
= 11397 11398
spec 73 17 5438
spec 11399 5 11400
subst 11378 11379 77 11396 11401
* 11373 1
* 1 11373
= 11403 11404
spec 66 18 927
spec 11405 1 11406
subst 11375 11376 77 11402 11407
gen 11408
gen 11409
gen 11410
mp 81 11372 11411
intro 11412
* 17 10497
* 17 193
+ 69 11415
= 11414 11416
imp 72 11417
all 11418
* 5 7985
+ 59 11305
= 11420 11421
ind 72
* 17 7954
= 11424 1
= 69 1
+ 59 0
+ 69 0
= 11428 11350
refl 11427
law 11430
subst 11429 0 11305 11319 11431
= 1 11428
add0 59
law 11434
subst 11433 11427 59 11435 11431
subst 11426 11427 11421 11432 11436
= 11424 70
refl 11420
law 11439
subst 11438 7985 1 7989 11440
subst 11425 59 11421 11437 11441
mp 11422 11423 11442
* 112 10511
= 11444 1
* 17 9
s 18
* 112 11447
= 11448 1
+ 68 17
* 112 18
+ 11451 112
= 11452 1
+ 71 17
+ 348 148
+ 11455 112
= 11456 1
+ 70 17
+ 69 11458
+ 148 112
+ 348 11460
+ 348 1
= 11461 11462
* 112 6
= 1 11464
mulS 17 1
law 11466
refl 11415
law 11468
subst 11465 11415 11458 11467 11469
refl 11459
law 11471
subst 11463 11458 11415 11470 11472
+ 11455 1
+ 348 2554
= 11474 11475
+ 903 5
+ 11477 1
+ 903 8
= 11478 11479
all 11480
spec 23 69 927
spec 11481 70 11482
spec 11476 17 11483
subst 11457 11459 11416 11473 11484
= 11452 3022
refl 11450
law 11487
subst 11486 68 71 927 11488
subst 11453 11454 11416 11485 11489
mulS 17 8
law 11491
subst 11449 11450 11416 11490 11492
= 11444 238
addS 5 1
law 11495
refl 11414
law 11497
subst 11494 10497 9 11496 11498
subst 11445 11446 11416 11493 11499
intro 11500
gen 11501
mp 11419 11443 11502
gen 11503
gen 11504
mp 75 11413 11505
intro 11506
= 11293 9507
imp 65 11508
all 11509
= 11299 48
ind 65
= 11305 1
subst 2630 48 0 2628 2632
subst 11513 0 48 11514 11309
mp 11511 11512 11515
= 11339 1
= 11336 1
+ 64 5
* 6 17
= 1 11520
spec 62 1 927
spec 61 5 11522
refl 9507
law 11524
subst 11521 9507 11519 11523 11525
= 11336 42
refl 11334
law 11528
subst 11527 59 64 927 11529
subst 11518 11519 9507 11526 11530
subst 11517 11334 9507 11531 11342
intro 11532
gen 11533
mp 11510 11516 11534
gen 11535
mp 67 11507 11536
intro 11537
* 6 193
+ 11293 193
= 11539 11540
imp 61 11541
all 11542
+ 11299 0
= 9631 11544
ind 61
= 9635 1
+ 11305 0
= 1 11548
add0 11299
law 11550
refl 11544
law 11552
subst 11549 11544 11299 11551 11553
subst 1771 11299 11544 11554 11312
subst 11547 0 11544 11555 9639
mp 11545 11546 11556
* 168 6
= 11558 1
+ 8206 168
= 11560 1
+ 60 6
+ 69 5
+ 11563 168
= 11564 1
+ 60 5
s 11566
+ 11563 17
s 11568
= 11569 1
+ 11334 1
s 11571
+ 11336 5
s 11573
= 11574 1
+ 11334 193
+ 11336 6
= 11577 10499
refl 11576
law 11579
subst 11578 11334 11293 11345 11580
= 1 11577
addS 11334 1
law 11583
subst 11582 11576 11572 11584 11580
subst 11575 11576 11540 11581 11585
= 11569 193
+ 11563 1
+ 11350 5
= 11588 11589
+ 445 1
+ 11462 5
= 11591 11592
all 11593
spec 29 59 927
spec 11594 1 11595
spec 11590 5 11596
refl 11567
law 11598
subst 11587 11566 11571 11597 11599
subst 11570 11572 11540 11586 11600
addS 60 5
law 11602
subst 11565 11567 11540 11601 11603
= 11560 10503
subst 11605 58 60 927 9762
subst 11561 11562 11540 11604 11606
mulS 6 1
law 11608
subst 11559 9760 11540 11607 11609
intro 11610
gen 11611
mp 11543 11557 11612
gen 11613
mp 63 11538 11614
intro 11615
* 51 193
= 11617 193
imp 56 11618
all 11619
* 51 0
= 11621 0
ind 56
mul0 51
law 11624
mp 11622 11623 11625
* 51 6
= 11627 1
+ 55 51
+ 1290 51
= 11630 1
+ 55 0
s 11632
+ 1290 0
s 11634
= 11635 1
s 55
s 1290
= 11638 193
refl 11637
law 11640
subst 11639 55 1 927 11641
= 11635 193
add0 55
law 11644
refl 11633
law 11646
subst 11643 11632 55 11645 11647
subst 11636 11637 193 11642 11648
addS 55 0
law 11650
subst 11631 11633 193 11649 11651
mulS 51 1
law 11653
subst 11628 11629 193 11652 11654
intro 11655
gen 11656
mp 11620 11626 11657
mp 57 11616 11658
intro 11659
= 5384 1
+ 11299 1
+ 11305 5
= 11663 1
= 11663 13
refl 11662
law 11666
subst 11665 11299 0 11309 11667
subst 11664 2 1 11279 11668
mulS 1 0
law 11670
subst 11661 11662 1 11669 11671
gen 11672
mp 54 11660 11673
intro 11674
* 0 193
= 11676 0
imp 49 11677
all 11678
* 0 0
= 11680 0
ind 49
mul0 0
law 11683
mp 11681 11682 11684
* 0 6
= 11686 1
+ 48 0
+ 2629 0
= 11689 1
add0 48
law 11691
subst 11690 48 0 927 11692
mulS 0 1
law 11694
subst 11687 11688 0 11693 11695
intro 11696
gen 11697
mp 11679 11685 11698
mp 50 11675 11699
intro 11700
= 113 25
imp 11702 4149
= 128 8
= 127 5
imp 11704 11705
all 11706
spec 40 17 927
spec 11707 5 11708
spec 11703 1 11709
= 135 1
= 10559 1
spec 14 5 7981
subst 11712 13 8 11713 927
subst 11711 42 8 11714 10595
mp 36 11710 11715
intro 11716
gen 11717
gen 11718
gen 11719
mp 47 11701 11720
intro 11721
+ 17 193
= 11723 10497
imp 11724 37
imp 38 11725
all 11726
= 7954 7985
imp 11728 104
ind 38
subst 11259 7985 1 7989 927
subst 1618 7954 1 11731 10516
intro 11732
mp 11729 11730 11733
= 10554 9
inj 25 8
law 11736
+ 112 6
= 11738 1
subst 11739 10497 9 11496 927
= 1 11738
addS 17 1
law 11742
refl 11723
law 11744
subst 11741 11723 10554 11743 11745
subst 10557 11723 9 11740 11746
mp 11735 11737 11747
mp 36 927 11748
intro 11749
intro 11750
gen 11751
mp 11727 11734 11752
gen 11753
gen 11754
mp 41 11722 11755
intro 11756
+ 112 18
= 11758 1
+ 11373 5
= 11760 1
+ 5342 1
+ 17 112
+ 11763 1
= 11764 6076
spec 5290 17 5291
spec 11765 1 11766
= 11760 13
spec 3023 5 3024
refl 19
law 11770
subst 11768 18 5342 11769 11771
subst 11761 11762 31 11767 11772
= 1 11760
+ 11373 1
= 11775 6075
spec 6100 5 6101
spec 11776 1 11777
subst 11774 19 20 11778 11771
subst 11759 19 31 11773 11779
gen 11780
gen 11781
gen 11782
mp 35 11757 11783
intro 11784
+ 17 13
+ 135 17
= 1 11787
spec 6100 1 6101
spec 5289 5 11789
refl 26
law 11791
subst 11788 26 11786 11790 11792
= 11758 113
refl 20
law 11795
subst 11794 8 13 5590 11796
subst 11759 11786 26 11793 11797
subst 11761 20 26 11798 11778
gen 11799
gen 11800
gen 11801
mp 30 11785 11802
intro 11803
+ 18 193
+ 17 10497
= 11805 11806
imp 21 11807
all 11808
+ 8 0
+ 5 7985
= 11810 11811
ind 21
+ 18 0
= 11814 1
= 18 25
= 1 7954
refl 7985
law 11818
subst 11817 7985 1 7989 11819
refl 8
law 11821
subst 11816 1 7985 11820 11822
add0 8
law 11824
subst 11815 8 11811 11823 11825
mp 11812 11813 11826
+ 11373 6
= 11828 1
s 19
s 11760
= 11831 1
s 20
s 11758
= 11834 1
+ 17 9
+ 112 11447
= 11837 113
= 1 10511
subst 11839 10497 9 11496 10527
refl 11836
law 11841
subst 11838 9 10497 11840 11842
= 1 11837
addS 17 8
law 11845
subst 11844 11836 11833 11846 11842
subst 11835 11836 11806 11843 11847
= 11831 193
refl 11830
law 11850
subst 11849 19 20 927 11851
subst 11832 11833 11806 11848 11852
addS 18 1
law 11854
subst 11829 11830 11806 11853 11855
intro 11856
gen 11857
mp 11809 11827 11858
gen 11859
gen 11860
mp 24 11804 11861
intro 11862
= 10497 7924
imp 14 11864
all 11865
= 7985 2
ind 14
+ 0 5
= 1 11869
refl 2
law 11871
subst 11870 2 1 11279 11872
subst 11257 1 2 11873 7989
mp 11867 11868 11874
= 11447 1
s 13
= 1 7927
spec 11 1 927
spec 10 5 11879
subst 11878 7924 11877 11880 8001
= 11447 193
refl 9
law 11883
subst 11882 8 13 927 11884
subst 11876 11877 7924 11881 11885
subst 10512 9 7924 11886 11496
intro 11887
gen 11888
mp 11866 11875 11889
gen 11890
mp 16 11863 11891
intro 11892
+ 6 193
s 10497
= 11894 11895
imp 10 11896
all 11897
+ 193 0
= 11899 7986
ind 10
+ 6 0
= 11902 1
subst 10450 1 7985 11820 10473
add0 193
law 11905
subst 11903 193 7986 11904 11906
mp 11900 11901 11907
+ 168 6
= 11909 1
s 7
s 7930
= 11912 1
s 9
s 11447
= 11915 193
refl 11914
law 11917
subst 11916 9 10497 11840 11918
= 11912 193
refl 11911
law 11921
subst 11920 7 9 927 11922
subst 11913 11914 11895 11919 11923
addS 6 1
law 11925
subst 11910 11911 11895 11924 11926
intro 11927
gen 11928
mp 11898 11908 11929
gen 11930
mp 12 11893 11931
intro 11932
+ 0 193
= 11934 193
imp 3 11935
all 11936
+ 0 0
= 11938 0
ind 3
add0 0
law 11941
mp 11939 11940 11942
+ 0 6
= 11944 1
s 2
s 11869
= 11947 193
refl 11946
law 11949
subst 11948 2 1 927 11950
addS 0 1
law 11952
subst 11945 11946 193 11951 11953
intro 11954
gen 11955
mp 11937 11943 11956
mp 4 11933 11957"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((n8 + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((n10 + n12) = n11) → False)) → False)))))))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n3 = (n0 * n2)) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n1 * n2) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)))) → ((∃ n12 : Nat, ((n8 + n12) = n9)) → (∃ n12 : Nat, ((n10 + n12) = n11))))))))))))) → (∃ n7 : Nat, ((n5 + n7) = n6)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n3 = (n0 * n2)) → ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((n1 * n2) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))))))) :=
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
