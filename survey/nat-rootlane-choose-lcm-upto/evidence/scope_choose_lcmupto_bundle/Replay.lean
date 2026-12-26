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
+ 14 2
= 82 4
imp 83 10
all 84
imp 85 10
+ 5 2
= 87 14
imp 88 10
all 89
imp 90 10
z
= 2 92
imp 91 93
v n5
+ 95 0
= 96 33
s 92
s 98
+ 99 2
* 98 6
s 101
= 100 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 98
= 14 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
v n12
= 25 116
imp 117 10
all 118
imp 119 10
* 24 6
s 121
+ 122 2
s 24
* 124 0
s 125
= 123 126
imp 127 10
all 128
imp 129 10
* 2 126
+ 131 121
= 4 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 130 137
imp 138 10
imp 64 139
imp 120 140
all 141
all 142
s 95
+ 144 2
v n10
s 146
* 147 6
s 148
= 145 149
imp 150 10
all 151
imp 152 10
* 2 149
+ 154 95
= 14 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 153 160
imp 161 10
imp 162 10
imp 143 163
imp 164 10
imp 165 10
imp 115 166
imp 167 10
imp 168 10
all 169
imp 170 10
imp 171 10
all 172
imp 173 10
= 25 146
imp 175 10
all 176
imp 177 10
imp 178 140
all 179
all 180
s 40
* 182 6
s 183
= 87 184
imp 185 10
all 186
imp 187 10
* 2 184
+ 189 4
= 14 190
imp 191 10
all 192
imp 193 10
imp 194 10
imp 188 195
imp 196 10
imp 197 10
imp 181 198
imp 199 10
imp 200 10
imp 115 201
imp 202 10
imp 203 10
all 204
imp 205 10
imp 206 10
all 207
imp 208 10
= 25 40
imp 210 10
all 211
imp 212 10
imp 213 140
all 214
all 215
s 26
* 217 6
s 218
= 3 219
imp 220 10
all 221
imp 222 10
* 2 219
+ 224 0
= 14 225
imp 226 10
all 227
imp 228 10
imp 229 10
imp 223 230
imp 231 10
imp 232 10
imp 216 233
imp 234 10
imp 235 10
imp 115 236
imp 237 10
imp 238 10
all 239
imp 240 10
imp 241 10
all 242
imp 243 10
* 6 2
* 245 4
= 246 14
imp 247 10
imp 244 248
imp 249 10
imp 250 10
imp 209 251
imp 252 10
imp 253 10
imp 174 254
imp 255 10
imp 256 10
imp 97 257
imp 258 10
imp 259 10
all 260
imp 261 10
imp 262 10
all 263
imp 264 10
imp 265 10
all 266
imp 267 10
imp 268 10
all 269
imp 270 10
imp 86 271
imp 272 10
imp 94 273
imp 274 10
* 98 95
s 276
= 100 277
imp 278 10
all 279
imp 280 10
* 2 277
+ 282 98
= 26 283
imp 284 10
all 285
imp 286 10
imp 287 10
imp 281 288
imp 289 10
* 5 95
s 291
= 3 292
imp 293 10
all 294
imp 295 10
* 2 292
+ 297 0
= 26 298
imp 299 10
all 300
imp 301 10
imp 302 10
imp 296 303
imp 304 10
= 3 33
imp 306 10
all 307
imp 308 10
* 1 40
s 310
= 25 311
imp 312 10
all 313
imp 314 10
v n9
* 2 311
+ 317 14
= 316 318
imp 319 10
all 320
imp 321 10
imp 322 10
imp 315 323
imp 324 10
s 1
* 326 40
s 327
= 32 328
imp 329 10
all 330
imp 331 10
* 2 328
+ 333 6
= 316 334
imp 335 10
all 336
imp 337 10
imp 338 10
imp 332 339
imp 340 10
* 1 2
= 342 6
imp 343 10
all 344
imp 345 10
* 14 2
= 347 6
imp 348 10
all 349
imp 350 10
* 5 2
= 352 6
imp 353 10
all 354
imp 355 10
* 0 2
= 357 6
imp 358 10
all 359
imp 360 10
imp 361 351
imp 356 362
all 363
imp 364 10
imp 351 365
imp 366 10
imp 367 10
imp 346 368
imp 369 10
imp 341 370
imp 325 371
imp 309 372
all 373
all 374
all 375
= 245 0
imp 377 10
all 378
imp 379 10
imp 376 380
imp 305 381
imp 290 382
imp 275 383
imp 86 384
all 385
all 386
all 387
all 388
all 389
all 390
imp 391 10
imp 81 392
imp 393 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
imp 231 89
all 747
imp 748 89
imp 749 206
all 750
imp 298 298
imp 102 752
all 753
imp 754 89
imp 92 755
imp 756 89
imp 757 89
imp 102 758
imp 759 89
all 760
+ 69 1
= 762 127
imp 763 89
imp 453 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 259 772
all 773
all 774
= 17 0
= 1 127
imp 776 777
+ 268 5
= 779 142
imp 780 89
all 781
imp 782 89
imp 783 89
imp 453 784
imp 785 89
imp 523 786
imp 787 89
imp 778 788
imp 789 89
imp 766 790
all 791
all 792
all 793
all 794
= 5 0
= 1 17
imp 796 797
+ 70 5
= 799 127
imp 800 89
all 801
imp 802 89
imp 803 89
imp 409 804
imp 805 89
imp 255 806
imp 807 89
imp 798 808
imp 809 89
imp 810 89
all 811
imp 812 89
all 813
all 814
imp 446 298
imp 527 816
all 817
imp 818 89
imp 298 819
imp 820 89
imp 821 89
imp 446 822
imp 823 89
imp 527 298
imp 446 825
all 826
imp 827 89
imp 446 828
imp 829 89
imp 830 89
imp 298 831
imp 832 89
imp 824 833
all 834
all 835
all 836
= 268 18
imp 838 89
all 839
imp 840 89
= 268 5
imp 842 89
all 843
imp 844 89
imp 841 845
imp 272 846
all 847
all 848
all 849
imp 841 272
imp 845 851
all 852
all 853
all 854
+ 17 163
+ 0 268
= 856 857
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
= 70 5
imp 865 89
all 866
imp 867 89
imp 864 868
all 869
all 870
* 394 5
+ 142 872
* 394 1
+ 127 874
= 873 875
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
+ 127 872
+ 17 874
= 883 884
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
= 873 884
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 891 898
imp 882 899
all 900
all 901
all 902
all 903
* 142 5
+ 127 905
* 142 1
+ 17 907
= 906 908
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
+ 17 905
+ 127 907
= 916 917
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 915 924
all 925
all 926
all 927
= 907 127
imp 929 89
all 930
imp 931 89
imp 915 891
imp 932 933
all 934
all 935
all 936
all 937
imp 868 864
all 939
all 940
imp 398 298
imp 527 942
all 943
imp 944 89
imp 527 945
imp 946 89
imp 947 89
imp 446 948
imp 949 89
imp 446 942
all 951
imp 952 89
imp 527 953
imp 954 89
imp 955 89
imp 298 956
imp 957 89
imp 950 958
imp 882 959
all 960
all 961
all 962
all 963
imp 776 796
= 7 142
imp 966 89
all 967
imp 968 89
+ 378 1
= 970 142
imp 971 89
imp 969 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 523 977
imp 978 89
imp 965 979
imp 980 89
imp 766 981
all 982
all 983
all 984
all 985
imp 796 206
imp 255 769
imp 988 89
imp 987 989
imp 990 89
imp 991 89
all 992
imp 993 89
all 994
all 995
= 695 394
imp 997 89
all 998
imp 999 89
* 142 127
+ 1001 17
= 1002 394
imp 1003 89
imp 1000 1004
imp 1005 89
= 7 394
imp 1007 89
all 1008
imp 1009 89
+ 905 1
= 1011 394
imp 1012 89
imp 1010 1013
imp 1014 89
= 127 5
= 17 1
imp 1017 89
imp 1016 1018
imp 1019 89
imp 1015 1020
imp 1006 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
imp 790 766
imp 981 1029
imp 523 1030
all 1031
all 1032
all 1033
all 1034
imp 790 763
imp 981 1036
all 1037
all 1038
all 1039
all 1040
+ 142 268
= 856 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 810 1049
all 1050
all 1051
all 1052
= 127 0
= 5 17
imp 1054 1055
= 184 142
imp 1057 89
all 1058
imp 1059 89
+ 907 17
= 1061 127
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 389 1068
imp 1069 89
imp 1056 1070
imp 1071 89
imp 398 825
all 1073
imp 1074 89
imp 446 1075
imp 1076 89
imp 1077 89
imp 527 1078
imp 1079 89
imp 958 1080
imp 1072 1081
all 1082
all 1083
all 1084
all 1085
imp 824 89
all 1087
imp 1088 89
imp 405 1089
all 1090
all 1091
all 1092
all 1089
all 1094
= 48 5
imp 1096 89
all 1097
imp 1098 89
imp 1099 206
all 1100
imp 824 446
all 1102
all 1103
all 1104
s 51
+ 1106 1
= 1107 5
imp 1108 89
all 1109
imp 1110 89
= 1 51
imp 1112 89
= 1 5
imp 1113 1114
imp 298 1115
all 1116
imp 1117 89
imp 1111 1118
imp 1119 89
imp 1120 89
imp 1114 89
imp 1122 89
imp 1113 1123
imp 1124 89
imp 1125 89
imp 298 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1121 1131
imp 1111 1132
all 1133
imp 796 89
imp 207 1135
imp 868 1136
all 1137
all 1138
imp 207 123
imp 868 1140
all 1141
all 1142
imp 409 89
imp 1111 1144
imp 1145 89
imp 1146 89
imp 298 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1121 1152
imp 1111 1153
all 1154
imp 868 845
imp 272 1156
all 1157
all 1158
all 1159
* 0 0
+ 1161 1
= 1162 0
imp 1163 89
all 1164
imp 1165 89
* 51 51
= 246 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
imp 201 89
imp 1175 219
all 1176
all 1177
s 369
+ 1179 1
* 6 6
= 1180 1181
imp 1182 89
all 1183
imp 1184 89
all 1185
+ 369 1
= 1187 369
imp 1188 89
all 1189
imp 1190 89
imp 1185 89
imp 1191 1192
imp 1193 89
all 1194
= 1187 17
imp 1196 89
all 1197
imp 1198 89
= 184 1181
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1199 1204
imp 1205 89
= 1187 313
imp 1207 89
all 1208
imp 1209 89
s 313
+ 1211 1
= 1212 1181
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1206 1222
all 1223
all 1224
imp 1206 89
all 1226
imp 1227 89
all 1228
= 5 51
imp 1230 89
imp 202 1121
imp 1231 1232
imp 868 1233
all 1234
all 1235
= 1107 17
imp 1237 89
all 1238
imp 1239 89
imp 201 1121
imp 1240 1241
imp 868 1242
all 1243
all 1244
= 592 127
imp 1246 89
all 1247
imp 1248 89
s 161
+ 1250 1
= 1251 163
imp 1252 89
all 1253
imp 1254 89
imp 123 1255
imp 255 1256
imp 1249 1257
all 1258
all 1259
all 1260
all 1261
= 7 369
imp 1263 89
all 1264
imp 1265 89
imp 1111 1266
all 1267
imp 1206 409
imp 1240 1269
all 1270
all 1271
all 1269
imp 1111 1273
all 1274
* 17 17
+ 1276 1
= 1277 127
imp 1278 89
all 1279
imp 1280 89
= 1187 127
imp 1282 89
all 1283
imp 1284 89
= 695 1181
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1285 1290
imp 1291 89
imp 1292 123
imp 1281 1293
all 1294
all 1295
all 1296
all 1293
imp 298 89
imp 1298 1299
imp 1111 1300
all 1301
imp 1302 89
imp 1111 1303
imp 1304 89
imp 1120 1305
imp 1305 1120
imp 1307 89
imp 1306 1308
imp 1309 89
all 1310
imp 446 89
imp 219 1312
imp 1111 1313
all 1314
imp 1113 797
imp 446 1316
all 1317
imp 1318 89
imp 1240 1319
imp 1320 89
imp 1315 1321
imp 1203 1322
imp 1240 1323
all 1324
all 1325
= 1107 1106
imp 1327 89
all 1328
imp 1329 89
= 59 1106
imp 1331 89
all 1332
imp 1333 89
= 1 1106
imp 1113 1335
imp 1334 1336
all 1337
imp 1338 89
imp 1330 1339
imp 1340 89
imp 1120 1299
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1113 1346
all 1347
imp 824 298
all 1349
all 1350
all 1351
* 51 5
s 1353
= 1107 1354
imp 1355 89
all 1356
imp 1357 89
* 1 1354
+ 1359 51
= 17 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1358 1365
imp 1366 89
= 184 0
imp 1368 89
all 1369
imp 1370 89
* 5 394
s 1372
+ 1373 1
s 183
* 1375 127
s 1376
= 1374 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 1372
= 142 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 355 1390
imp 1371 1391
all 1392
all 1393
imp 1367 89
imp 1394 1395
imp 1396 89
imp 1397 89
imp 1367 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
all 1406
* 183 720
s 1408
= 7 1409
imp 1410 89
all 1411
imp 1412 89
v n9
* 1 1409
+ 1415 5
= 1414 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1413 1421
imp 1422 89
imp 1423 558
imp 541 1424
all 1425
all 1426
= 184 127
imp 1428 89
all 1429
imp 1430 89
= 394 673
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 671 1436
imp 1437 89
imp 1438 558
imp 1431 1439
imp 1427 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
* 5 549
s 1449
+ 1450 1
= 1451 1377
imp 1452 89
all 1453
imp 1454 89
+ 1382 1449
= 142 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1455 1461
imp 1462 89
imp 355 1463
imp 713 1464
all 1465
all 1466
imp 709 89
imp 1467 1468
imp 1469 89
imp 1470 89
imp 1367 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
s 542
= 184 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 1464
all 1485
all 1486
* 127 394
s 1488
+ 1489 1
s 591
* 1491 5
s 1492
= 1490 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 1488
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1487 1507
imp 1508 89
imp 1509 89
imp 1367 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1479 1518
all 1519
all 1520
all 1521
= 143 51
imp 1523 89
all 1524
imp 1525 89
imp 1526 796
= 184 549
imp 1528 89
all 1529
imp 1530 89
* 5 1414
s 1532
+ 1533 1
= 1534 1377
imp 1535 89
all 1536
imp 1537 89
+ 1382 1532
= 142 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 355 1546
imp 1531 1547
all 1548
all 1549
* 593 5
s 1551
= 695 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 127
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 89
imp 1550 1566
imp 1567 89
imp 1568 89
imp 1367 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 64 127
imp 1578 89
imp 1577 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
= 1107 142
imp 1585 89
all 1586
imp 1587 89
imp 776 89
= 907 5
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1589 1594
imp 1588 1595
imp 1596 89
imp 1584 1597
imp 1598 89
imp 1599 89
imp 965 1600
imp 1601 89
imp 1602 89
imp 1527 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
all 1611
all 1612
imp 1479 89
all 1614
imp 1615 89
all 1616
all 1617
* 5 542
s 1619
+ 1620 1
= 1621 1377
imp 1622 89
all 1623
imp 1624 89
+ 1382 1619
= 142 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 355 1633
imp 1371 1634
all 1635
all 1636
= 695 1354
imp 1638 89
all 1639
imp 1640 89
+ 1359 127
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
imp 1649 89
imp 1637 1650
imp 1651 89
imp 1652 89
imp 1367 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 1112
all 1662
all 1663
= 695 1493
imp 1665 89
all 1666
imp 1667 89
+ 1498 127
= 17 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1668 1674
imp 1675 89
imp 1676 89
imp 1487 1677
imp 1678 89
imp 1679 89
imp 1367 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
* 5 720
s 1689
+ 1690 1
= 1691 1377
imp 1692 89
all 1693
imp 1694 89
+ 1382 1689
= 142 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1695 1701
imp 1702 89
imp 355 1703
imp 1531 1704
all 1705
all 1706
imp 1707 1566
imp 1708 89
imp 1709 89
imp 1367 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
* 1 127
= 5 1719
imp 1720 89
imp 1718 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1688 1726
all 1727
all 1728
all 1729
= 592 1552
imp 1731 89
all 1732
imp 1733 89
+ 1557 142
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
imp 1742 89
imp 1707 1743
imp 1744 89
imp 1745 89
imp 1367 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1718 119
imp 1754 1755
all 1756
all 1757
all 1758
all 1759
imp 713 1547
all 1761
all 1762
imp 1763 1468
imp 1764 89
imp 1765 89
imp 1367 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
+ 720 542
= 184 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 1547
all 1780
all 1781
* 394 127
s 1783
+ 1784 1
+ 542 142
s 1786
* 1787 5
s 1788
= 1785 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 1783
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 89
imp 1782 1803
imp 1804 89
imp 1805 89
imp 1367 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1774 1814
all 1815
all 1816
imp 1479 1817
all 1818
all 1819
all 1820
= 184 720
imp 1822 89
all 1823
imp 1824 89
imp 1825 1547
all 1826
all 1827
* 1480 5
s 1829
= 592 1830
imp 1831 89
all 1832
imp 1833 89
* 1 1830
+ 1835 142
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1834 1841
imp 1842 89
imp 1843 89
imp 1828 1844
imp 1845 89
imp 1846 89
imp 1367 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1577 868
imp 1855 1856
imp 147 1857
all 1858
all 1859
all 1860
all 1861
all 1862
* 378 1
= 1864 163
imp 1865 89
all 1866
imp 1867 89
imp 1868 868
imp 1589 1869
all 1870
all 1871
all 1872
= 1107 394
imp 1874 89
all 1875
imp 1876 89
v n10
* 5 1878
s 1879
+ 1880 1
= 1881 1377
imp 1882 89
all 1883
imp 1884 89
+ 1382 1879
= 142 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
imp 355 1893
imp 1531 1894
all 1895
all 1896
imp 1897 1566
imp 1898 89
imp 1899 89
imp 1367 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 1578
all 1909
= 874 5
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
= 184 1414
imp 1916 89
all 1917
imp 1918 89
imp 1919 1894
all 1920
all 1921
s 549
* 1923 5
s 1924
= 695 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 127
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
imp 1938 89
imp 1922 1939
imp 1940 89
imp 1941 89
imp 1367 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 527
all 1951
= 143 17
imp 1953 89
all 1954
imp 1955 89
imp 1952 1956
imp 1956 1952
imp 1958 89
imp 1957 1959
imp 1960 89
imp 1915 1961
imp 1910 1962
imp 1589 1963
imp 1877 1964
all 1965
all 1966
all 1967
all 1968
all 1969
+ 394 1
= 1971 51
imp 1972 89
all 1973
imp 1974 89
imp 1975 776
imp 1054 776
imp 1825 1894
all 1978
all 1979
= 695 1830
imp 1981 89
all 1982
imp 1983 89
+ 1835 127
= 17 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1984 1990
imp 1991 89
imp 1992 89
imp 1980 1993
imp 1994 89
imp 1995 89
imp 1367 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
* 1 17
= 2005 142
imp 2006 89
imp 2004 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1054 89
= 874 17
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2013 2018
imp 1877 2019
imp 2020 89
imp 2012 2021
imp 2022 89
imp 2023 89
imp 1977 2024
imp 2025 89
imp 2026 89
imp 1976 2027
imp 2028 89
imp 1577 1578
imp 2029 2030
all 2031
all 2032
all 2033
all 2034
all 2035
all 2030
imp 1605 2037
all 2038
all 2039
all 2040
all 2041
imp 1605 1596
all 2043
all 2044
all 2045
all 2046
= 1107 127
imp 2048 89
all 2049
imp 2050 89
imp 1718 298
all 2052
imp 1975 796
imp 1908 1579
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 1589 1915
imp 1877 2060
imp 2061 89
imp 2059 2062
imp 2063 89
imp 2064 89
imp 965 2065
imp 2066 89
imp 2067 89
imp 2054 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 136
all 2074
imp 2053 2075
imp 2075 2053
imp 2077 89
imp 2076 2078
imp 2079 89
imp 207 2080
imp 2051 2081
all 2082
all 2083
all 2084
imp 1113 777
imp 527 2086
all 2087
imp 2088 89
imp 2051 2089
imp 2090 89
imp 713 1704
all 2092
all 2093
imp 2094 1468
imp 2095 89
imp 2096 89
imp 1367 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 446
all 2106
imp 1054 796
= 64 142
imp 2109 89
imp 1908 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2013 1915
imp 1877 2116
imp 2117 89
imp 2115 2118
imp 2119 89
imp 2120 89
imp 2108 2121
imp 2122 89
imp 2123 89
imp 2054 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 123
all 2130
imp 2107 2131
imp 2131 2107
imp 2133 89
imp 2132 2134
imp 2135 89
imp 1135 2136
imp 2091 2137
all 2138
all 2139
all 2140
= 184 51
imp 2142 89
all 2143
imp 2144 89
imp 2145 1391
all 2146
all 2147
* 1106 5
s 2149
= 695 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 127
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
imp 2163 89
imp 2148 2164
imp 2165 89
imp 2166 89
imp 1367 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
all 2175
imp 1577 527
all 2177
imp 1605 2178
all 2179
all 2180
all 2181
all 2182
= 128 51
imp 2184 89
all 2185
imp 2186 89
imp 2187 796
= 0 0
imp 2189 796
= 64 0
imp 2191 89
imp 1718 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2189 89
imp 845 89
imp 2198 2199
imp 2051 2200
imp 2201 89
imp 2197 2202
imp 2203 89
imp 2204 89
imp 2190 2205
imp 2206 89
imp 2207 89
imp 2188 2208
imp 2209 89
imp 2210 796
all 2211
all 2212
all 2213
imp 1605 1527
all 2215
all 2216
all 2217
all 2218
+ 542 1
= 2220 51
imp 2221 89
all 2222
imp 2223 89
imp 2224 1054
= 142 0
imp 2226 1054
v n11
* 5 2228
s 2229
+ 2230 1
= 2231 1377
imp 2232 89
all 2233
imp 2234 89
+ 1382 2229
= 142 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
imp 355 2243
imp 1919 2244
all 2245
all 2246
imp 2247 1939
imp 2248 89
imp 2249 89
imp 1367 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
= 1719 394
imp 2259 89
imp 2258 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
= 1107 542
imp 2266 89
all 2267
imp 2268 89
imp 2226 89
* 542 1
= 2271 127
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2269 2277
imp 2278 89
imp 2265 2279
imp 2280 89
imp 2281 89
imp 2227 2282
imp 2283 89
imp 2284 89
imp 2225 2285
imp 2286 89
imp 2224 796
imp 2226 796
imp 1531 2244
all 2290
all 2291
imp 2292 1566
imp 2293 89
imp 2294 89
imp 1367 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
= 64 394
imp 2304 89
imp 2303 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
= 2271 5
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2270 2315
imp 2269 2316
imp 2317 89
imp 2310 2318
imp 2319 89
imp 2320 89
imp 2289 2321
imp 2322 89
imp 2323 89
imp 2288 2324
imp 2325 89
imp 2326 1016
imp 2287 2327
all 2328
all 2329
all 2330
all 2331
all 2332
all 2333
imp 2326 89
all 2335
imp 2336 89
imp 2337 797
all 2338
imp 1605 2339
all 2340
all 2341
all 2342
all 2343
imp 868 1868
all 2345
all 2346
all 2347
= 268 394
imp 2349 89
all 2350
imp 2351 89
= 268 142
imp 2353 89
all 2354
imp 2355 89
= 59 542
imp 2357 89
all 2358
imp 2359 89
imp 398 527
imp 2360 2361
all 2362
imp 2363 89
imp 2356 2364
imp 2365 89
imp 2366 89
imp 2352 2367
imp 2368 89
* 17 394
= 59 2370
imp 2371 89
all 2372
imp 2373 89
* 17 142
= 59 2375
imp 2376 89
all 2377
imp 2378 89
* 17 127
= 59 2380
imp 2381 89
all 2382
imp 2383 89
imp 2379 2384
imp 2374 2385
imp 2369 2386
all 2387
all 2388
all 2389
all 2390
all 2391
imp 119 868
all 2393
all 2394
imp 298 1112
imp 446 2396
all 2397
= 55 17
imp 2399 89
all 2400
imp 2401 89
= 59 51
imp 2403 89
all 2404
imp 2405 89
imp 298 2406
imp 446 2407
all 2408
imp 2409 89
imp 97 2410
imp 2411 89
imp 2412 89
imp 2402 2413
imp 2414 89
imp 2398 2415
all 2416
all 2417
imp 446 1112
imp 298 2419
all 2420
= 59 378
imp 2422 89
all 2423
imp 2424 89
imp 2425 446
imp 446 2425
imp 2427 89
imp 2426 2428
imp 2429 89
imp 2421 2430
all 2431
all 2432
all 2433
imp 527 1112
imp 298 2435
all 2436
imp 2425 298
imp 298 2425
imp 2439 89
imp 2438 2440
imp 2441 89
imp 2437 2442
all 2443
all 2444
all 2445
imp 272 89
imp 276 89
imp 2199 2448
imp 2447 2449
imp 2091 2450
all 2451
all 2452
all 2453
= 1107 549
imp 2455 89
all 2456
imp 2457 89
= 59 720
imp 2459 89
all 2460
imp 2461 89
= 1 549
imp 1113 2463
imp 2462 2464
all 2465
imp 2466 89
imp 2458 2467
imp 2468 89
= 394 0
imp 2470 89
+ 549 1
= 2472 51
imp 2473 89
all 2474
imp 2475 89
imp 2476 1054
imp 2470 1054
v n12
* 5 2479
s 2480
+ 2481 1
= 2482 1377
imp 2483 89
all 2484
imp 2485 89
+ 1382 2480
= 142 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 355 2494
imp 1919 2495
all 2496
all 2497
imp 2498 1939
imp 2499 89
imp 2500 89
imp 1367 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
= 2005 542
imp 2510 89
imp 2509 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
* 549 1
= 2517 17
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2471 2522
imp 2458 2523
imp 2524 89
imp 2516 2525
imp 2526 89
imp 2527 89
imp 2478 2528
imp 2529 89
imp 2530 89
imp 2477 2531
imp 2532 89
imp 2476 776
imp 2226 776
imp 1825 2495
all 2536
all 2537
imp 2538 1993
imp 2539 89
imp 2540 89
imp 1367 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 2305
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
= 2517 5
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2270 2559
imp 2458 2560
imp 2561 89
imp 2554 2562
imp 2563 89
imp 2564 89
imp 2535 2565
imp 2566 89
imp 2567 89
imp 2534 2568
imp 2569 89
+ 127 17
= 2571 0
imp 2476 2572
* 394 142
= 2574 0
imp 2575 2572
+ 1414 720
= 184 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 2495
all 2582
all 2583
+ 549 542
s 2585
* 2586 5
s 2587
= 695 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 127
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
imp 2584 2602
imp 2603 89
imp 2604 89
imp 1367 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
* 1 69
* 542 394
= 2614 2615
imp 2616 89
imp 2613 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2575 89
= 2517 69
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2623 2628
imp 2458 2629
imp 2630 89
imp 2622 2631
imp 2632 89
imp 2633 89
imp 2576 2634
imp 2635 89
imp 2636 89
imp 2573 2637
imp 2638 89
imp 2570 2639
imp 2533 2640
imp 2270 2641
imp 2471 2642
imp 2469 2643
all 2644
all 2645
all 2646
all 2647
all 2648
all 2649
all 2650
imp 2575 1054
= 64 2615
imp 2653 89
imp 2509 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2623 2559
imp 2458 2660
imp 2661 89
imp 2659 2662
imp 2663 89
imp 2664 89
imp 2652 2665
imp 2666 89
imp 2667 89
imp 2477 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2470 776
= 64 542
imp 2675 89
imp 2549 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2471 2559
imp 2458 2682
imp 2683 89
imp 2681 2684
imp 2685 89
imp 2686 89
imp 2674 2687
imp 2688 89
imp 2689 89
imp 2534 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2476 796
imp 1531 2495
all 2697
all 2698
imp 2699 1566
imp 2700 89
imp 2701 89
imp 1367 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 2305
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 2562
imp 2716 89
imp 2717 89
imp 2289 2718
imp 2719 89
imp 2720 89
imp 2696 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
= 17 8
imp 2726 2727
imp 2695 2728
imp 2673 2729
all 2730
all 2731
all 2732
imp 207 2733
imp 1135 2734
imp 2091 2735
all 2736
all 2737
all 2738
imp 2004 2110
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 2118
imp 2745 89
imp 2746 89
imp 1977 2747
imp 2748 89
imp 2749 89
imp 1976 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2129 119
imp 2755 2756
all 2757
all 2758
all 2759
all 2760
= 1 394
imp 1113 2762
imp 2360 2763
all 2764
imp 2765 89
imp 1877 2766
imp 2767 89
imp 2224 776
imp 1825 2244
all 2770
all 2771
imp 2772 1993
imp 2773 89
imp 2774 89
imp 1367 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 2305
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 2318
imp 2789 89
imp 2790 89
imp 2535 2791
imp 2792 89
imp 2793 89
imp 2769 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2303 2110
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2013 2315
imp 2269 2805
imp 2806 89
imp 2804 2807
imp 2808 89
imp 2809 89
imp 2108 2810
imp 2811 89
imp 2812 89
imp 2288 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 932 123
imp 2818 2819
imp 2799 2820
imp 1589 2821
imp 2013 2822
imp 2768 2823
all 2824
all 2825
all 2826
all 2827
all 2828
= 70 142
imp 2830 89
all 2831
imp 2832 89
= 70 127
imp 2834 89
all 2835
imp 2836 89
imp 527 446
imp 398 2838
all 2839
imp 2840 89
imp 2837 2841
imp 2842 89
imp 2843 89
imp 2833 2844
imp 2845 89
imp 2846 817
all 2847
all 2848
all 2849
all 2850
= 907 542
imp 2852 89
all 2853
imp 2854 89
= 907 394
imp 2856 89
all 2857
imp 2858 89
= 59 549
imp 2860 89
all 2861
imp 2862 89
imp 2360 398
imp 2863 2864
all 2865
imp 2866 89
imp 2859 2867
imp 2868 89
imp 2869 89
imp 2855 2870
imp 2871 89
+ 720 1
= 2873 51
imp 2874 89
all 2875
imp 2876 89
imp 2877 1054
= 542 0
imp 2879 1054
v n13
* 5 2881
s 2882
+ 2883 1
= 2884 1377
imp 2885 89
all 2886
imp 2887 89
+ 1382 2882
= 142 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2888 2894
imp 2895 89
imp 355 2896
imp 1919 2897
all 2898
all 2899
imp 2900 1939
imp 2901 89
imp 2902 89
imp 1367 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
= 64 549
imp 2912 89
imp 2911 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
= 1107 720
imp 2919 89
all 2920
imp 2921 89
imp 2879 89
* 720 1
= 2924 5
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2922 2930
imp 2931 89
imp 2918 2932
imp 2933 89
imp 2934 89
imp 2880 2935
imp 2936 89
imp 2937 89
imp 2878 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2877 776
imp 1825 2897
all 2945
all 2946
imp 2947 1993
imp 2948 89
imp 2949 89
imp 1367 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 2676
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2471 2929
imp 2922 2964
imp 2965 89
imp 2963 2966
imp 2967 89
imp 2968 89
imp 2674 2969
imp 2970 89
imp 2971 89
imp 2944 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2877 796
imp 1531 2897
all 2979
all 2980
imp 2981 1566
imp 2982 89
imp 2983 89
imp 1367 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 2305
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2270 2929
imp 2922 2998
imp 2999 89
imp 2997 3000
imp 3001 89
imp 3002 89
imp 2289 3003
imp 3004 89
imp 3005 89
imp 2978 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 132 797
imp 3011 3012
imp 2977 3013
imp 2943 3014
imp 2872 3015
imp 2013 3016
imp 2270 3017
imp 2471 3018
imp 2469 3019
all 3020
all 3021
all 3022
all 3023
all 3024
all 3025
all 3026
imp 1526 776
imp 1828 1993
imp 3029 89
imp 3030 89
imp 1367 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 2676
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 2471 1594
imp 1588 3045
imp 3046 89
imp 3044 3047
imp 3048 89
imp 3049 89
imp 2674 3050
imp 3051 89
imp 3052 89
imp 3028 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 1577 2305
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 2270 1594
imp 1588 3064
imp 3065 89
imp 3063 3066
imp 3067 89
imp 3068 89
imp 2289 3069
imp 3070 89
imp 3071 89
imp 1527 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 123
imp 3058 3078
imp 2091 3079
all 3080
all 3081
all 3082
imp 3083 868
imp 207 3084
imp 1135 3085
all 3086
all 3087
* 183 5
s 3089
+ 3090 1
= 3091 1377
imp 3092 89
all 3093
imp 3094 89
+ 1382 3089
= 142 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 355 3103
imp 1371 3104
all 3105
all 3106
imp 3107 1395
imp 3108 89
imp 3109 89
imp 1367 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 713 3104
all 3119
all 3120
imp 3121 1468
imp 3122 89
imp 3123 89
imp 1367 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 1484 3104
all 3133
all 3134
* 591 127
s 3136
+ 3137 1
= 3138 1493
imp 3139 89
all 3140
imp 3141 89
+ 1498 3136
= 17 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3142 3148
imp 3149 89
imp 3150 89
imp 3135 3151
imp 3152 89
imp 3153 89
imp 1367 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3132 3162
all 3163
all 3164
imp 3132 89
all 3166
imp 3167 89
all 3168
imp 3107 1650
imp 3170 89
imp 3171 89
imp 1367 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 1112
all 3181
imp 3135 1677
imp 3183 89
imp 3184 89
imp 1367 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 1531 3104
all 3194
all 3195
imp 3196 1566
imp 3197 89
imp 3198 89
imp 1367 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
* 183 1
= 5 3208
imp 3209 89
imp 3207 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3193 3215
all 3216
all 3217
imp 3132 259
all 3219
all 3220
imp 3196 1743
imp 3222 89
imp 3223 89
imp 1367 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3207 119
imp 3232 3233
all 3234
all 3235
all 3236
+ 1923 1
= 3238 542
imp 3239 89
all 3240
imp 3241 89
imp 3242 2226
= 2220 549
imp 3244 89
all 3245
imp 3246 89
+ 1414 127
= 3248 1878
v n15
= 184 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 3104
all 3255
all 3256
+ 593 1
s 2881
* 3259 5
s 3260
= 3258 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 394
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 3257 3275
imp 3276 89
imp 3277 89
imp 1367 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
v n14
= 184 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 3104
all 3292
all 3293
s 2479
* 3295 5
s 3296
= 592 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 142
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3294 3311
imp 3312 89
imp 3313 89
imp 1367 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 1825 3104
all 3323
all 3324
imp 3325 1993
imp 3326 89
imp 3327 89
imp 1367 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
* 59 720
= 3337 17
imp 3338 89
imp 3336 3339
imp 3340 89
imp 3341 89
imp 3322 3342
imp 3343 89
imp 3344 89
imp 3286 3345
imp 3346 89
imp 3347 89
imp 3249 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3247 3362
imp 3363 89
imp 3243 3364
imp 3365 89
+ 394 127
= 3367 542
= 184 2228
imp 3369 89
all 3370
imp 3371 89
imp 3372 3104
all 3373
all 3374
s 1414
* 3376 5
s 3377
= 3258 3378
imp 3379 89
all 3380
imp 3381 89
* 1 3378
+ 3383 394
= 17 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3382 3389
imp 3390 89
imp 3391 89
imp 3375 3392
imp 3393 89
imp 3394 89
imp 1367 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
= 184 1878
imp 3404 89
all 3405
imp 3406 89
imp 3407 3104
all 3408
all 3409
s 720
* 3411 5
s 3412
= 592 3413
imp 3414 89
all 3415
imp 3416 89
* 1 3413
+ 3418 142
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3417 3424
imp 3425 89
imp 3426 89
imp 3410 3427
imp 3428 89
imp 3429 89
imp 1367 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
* 59 142
= 3439 17
imp 3336 3440
imp 3438 3441
imp 3403 3442
imp 3368 3443
imp 3366 3444
all 3445
all 3446
all 3447
all 3448
all 3449
all 3450
all 3451
= 695 17
imp 3453 89
all 3454
imp 3455 89
imp 3456 206
imp 3440 89
imp 3336 3458
imp 3459 89
imp 3460 89
imp 3438 3461
imp 3462 89
imp 3463 89
imp 3403 3464
imp 3465 89
imp 3466 89
imp 3368 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 405 3481
imp 3482 89
imp 3457 3483
imp 3484 89
imp 3485 259
imp 405 3486
all 3487
all 3488
all 3489
= 907 17
imp 3491 89
all 3492
imp 3493 89
imp 1593 845
imp 1914 3495
all 3496
imp 3497 89
imp 272 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
imp 845 868
imp 1593 3504
imp 3503 3505
all 3506
all 3507
all 3508
all 3509
* 51 142
s 3511
= 1107 3512
imp 3513 89
all 3514
imp 3515 89
* 1 3512
+ 3517 51
= 394 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
= 695 542
imp 3526 89
all 3527
imp 3528 89
* 313 549
s 3530
= 184 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 17
= 720 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
* 1211 549
s 3545
= 7 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 5
= 720 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
= 318 5
imp 3560 89
all 3561
imp 3562 89
= 601 5
imp 3564 89
all 3565
imp 3566 89
imp 3567 3504
all 3568
imp 3569 89
imp 868 3570
imp 3571 89
imp 3572 89
imp 3563 3573
imp 3574 89
imp 3559 3575
imp 3544 3576
imp 3529 3577
all 3578
all 3579
all 3580
imp 393 298
imp 259 3582
all 3583
imp 3584 868
imp 3581 3585
imp 499 3586
imp 3525 3587
all 3588
all 3589
all 3590
all 3591
all 3592
imp 3132 868
imp 255 3594
all 3595
all 3596
imp 1779 3104
all 3598
all 3599
= 695 1789
imp 3601 89
all 3602
imp 3603 89
+ 1794 127
= 17 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3612 89
imp 3600 3613
imp 3614 89
imp 3615 89
imp 1367 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 845
all 3625
all 3626
imp 3132 3627
all 3628
all 3629
imp 3325 1844
imp 3631 89
imp 3632 89
imp 1367 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3207 868
imp 3641 3642
all 3643
all 3644
imp 123 3645
all 3646
all 3647
imp 3132 845
all 3649
imp 123 3650
imp 255 3651
all 3652
all 3653
imp 3581 3642
imp 499 3655
imp 3525 3656
all 3657
all 3658
all 3659
all 3660
all 3661
imp 3207 255
imp 3581 3663
imp 499 3664
imp 3525 3665
all 3666
all 3667
all 3668
all 3669
all 3670
= 25 51
imp 3672 89
all 3673
imp 3674 89
imp 3675 2189
imp 206 2189
imp 1371 1464
all 3678
all 3679
imp 3680 1650
imp 3681 89
imp 3682 89
imp 1367 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
* 5 127
= 184 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 219 3697
imp 3698 89
imp 3699 89
imp 3691 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 259 3705
imp 1240 3706
imp 3707 89
imp 3677 3708
imp 3709 89
imp 3710 89
imp 3676 3711
imp 3712 89
imp 409 3713
all 3714
all 3715
imp 2187 206
* 5 142
= 695 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 294 3723
imp 3724 89
imp 3725 89
imp 2105 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 255 3731
imp 2051 3732
imp 3733 89
imp 987 3734
imp 3735 89
imp 3736 89
imp 3717 3737
imp 3738 89
imp 3739 3731
imp 255 3740
imp 2051 3741
all 3742
all 3743
all 3744
= 592 1372
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 393 3750
imp 3751 89
imp 3752 89
imp 1577 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 523 3758
imp 1588 3759
imp 3760 89
imp 965 3761
imp 3762 89
imp 3763 89
imp 1527 3764
imp 3765 89
imp 3722 3766
imp 294 3767
imp 2105 3768
imp 523 3769
imp 1588 3770
all 3771
all 3772
all 3773
all 3774
imp 1479 259
all 3776
all 3777
imp 259 3778
all 3779
imp 206 796
= 184 3718
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 219 3786
imp 3787 89
imp 3788 89
imp 1718 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 259 3794
imp 2051 3795
imp 3796 89
imp 3781 3797
imp 3798 89
imp 3799 89
imp 2188 3800
imp 3801 89
imp 1479 3802
imp 2051 3803
all 3804
all 3805
all 3806
= 6 0
imp 3808 206
= 246 183
imp 3810 89
all 3811
imp 3812 89
= 8 313
imp 3814 89
all 3815
imp 3816 89
= 1212 3718
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3817 3822
imp 3823 89
imp 3824 89
imp 2105 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3813 3830
imp 2051 3831
imp 3832 89
imp 3809 3833
imp 3834 89
imp 3835 89
imp 3717 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
all 3841
imp 1111 3842
all 3843
= 8 51
imp 3845 89
all 3846
imp 3847 89
imp 3848 2189
imp 2189 2189
= 246 0
imp 3851 89
all 3852
imp 3853 89
* 5 17
= 246 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 749 3860
imp 3861 89
imp 3862 89
imp 1661 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3854 3868
imp 1111 3869
imp 3870 89
imp 3850 3871
imp 3872 89
imp 3873 89
imp 3849 3874
imp 3875 89
all 3876
imp 3675 3713
all 3878
all 3879
imp 3739 89
all 3881
imp 3882 89
all 3883
all 3884
imp 868 89
imp 1608 206
all 3887
imp 3886 3888
all 3889
all 3890
imp 298 119
imp 868 3892
all 3893
all 3894
imp 2406 1112
all 3896
imp 3675 3888
all 3898
all 3899
= 51 0
imp 3901 796
= 64 51
imp 3903 89
imp 1718 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3901 89
imp 3910 2199
imp 2051 3911
imp 3912 89
imp 3909 3913
imp 3914 89
imp 3915 89
imp 3902 3916
imp 3917 89
imp 3918 89
imp 2188 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 206
all 3925
all 3926
all 3505
imp 3928 89
imp 868 3929
imp 3930 89
imp 3931 89
imp 845 3932
imp 3933 89
imp 3934 207
imp 1135 3935
imp 1589 3936
all 3937
all 3938
all 3939
imp 1593 868
imp 1914 3941
all 3942
imp 3943 89
imp 845 3944
imp 3945 89
imp 3946 89
imp 1593 3947
imp 3948 89
imp 3949 119
imp 3503 3950
all 3951
all 3952
all 3953
all 3954
imp 776 206
+ 163 1
= 3957 142
imp 3958 89
imp 969 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 523 3964
imp 3965 89
imp 3956 3966
imp 3967 89
imp 3968 119
imp 981 3969
all 3970
all 3971
all 3972
all 3973
= 3957 17
imp 3975 89
imp 969 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 523 3981
imp 3982 89
imp 3956 3983
imp 3984 89
imp 3985 865
imp 272 3986
all 3987
all 3988
all 3989
imp 2189 206
= 7 0
imp 3992 89
all 3993
imp 3994 89
* 0 5
+ 3996 1
= 3997 17
imp 3998 89
imp 3995 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 3854 4004
imp 4005 89
imp 3991 4006
imp 4007 89
imp 4008 206
all 4009
all 4010
= 762 1001
imp 4012 89
imp 453 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 255 4018
imp 4019 89
imp 987 4020
imp 4021 89
imp 4022 3949
imp 2846 4023
all 4024
all 4025
all 4026
all 4027
imp 3949 2422
imp 2846 4029
all 4030
all 4031
all 4032
all 4033
= 59 1414
imp 4035 89
all 4036
imp 4037 89
= 1 720
imp 1113 4039
imp 4038 4040
all 4041
imp 4042 89
imp 2922 4043
imp 4044 89
= 2517 394
imp 4046 89
all 4047
imp 4048 89
= 2271 394
imp 4050 89
all 4051
imp 4052 89
imp 2558 2314
imp 2928 4054
all 4055
imp 4056 89
imp 4053 4057
imp 4058 89
imp 4059 89
imp 4049 4060
imp 4061 89
+ 1414 1
= 4063 51
imp 4064 89
all 4065
imp 4066 89
imp 4067 2226
= 549 0
imp 4069 2226
* 5 3287
s 4071
+ 4072 1
= 4073 1377
imp 4074 89
all 4075
imp 4076 89
+ 1382 4071
= 142 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4077 4083
imp 4084 89
imp 355 4085
imp 3407 4086
all 4087
all 4088
= 695 3413
imp 4090 89
all 4091
imp 4092 89
+ 3418 127
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 4089 4102
imp 4103 89
imp 4104 89
imp 1367 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
= 64 720
imp 4114 89
imp 4113 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
= 1107 1414
imp 4121 89
all 4122
imp 4123 89
imp 4069 89
* 1414 1
= 4126 5
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4125 4131
imp 4124 4132
imp 4133 89
imp 4120 4134
imp 4135 89
imp 4136 89
imp 4070 4137
imp 4138 89
imp 4139 89
imp 4068 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4067 1054
imp 1919 4086
all 4147
all 4148
imp 4149 1939
imp 4150 89
imp 4151 89
imp 1367 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 2913
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 2923 4131
imp 4124 4166
imp 4167 89
imp 4165 4168
imp 4169 89
imp 4170 89
imp 2880 4171
imp 4172 89
imp 4173 89
imp 4146 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4067 776
imp 1825 4086
all 4181
all 4182
imp 4183 1993
imp 4184 89
imp 4185 89
imp 1367 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 2676
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 2471 4131
imp 4124 4200
imp 4201 89
imp 4199 4202
imp 4203 89
imp 4204 89
imp 2674 4205
imp 4206 89
imp 4207 89
imp 4180 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 136 123
imp 665 4214
imp 4213 4215
imp 4179 4216
imp 4145 4217
imp 4062 4218
imp 2471 4219
imp 2923 4220
imp 4045 4221
all 4222
all 4223
all 4224
all 4225
all 4226
all 4227
all 4228
all 4229
= 246 394
imp 4231 89
all 4232
imp 4233 89
imp 1577 123
imp 1855 4235
imp 147 4236
imp 4234 4237
all 4238
all 4239
all 4240
all 4241
all 4242
= 8 394
imp 4244 89
all 4245
imp 4246 89
= 3258 1619
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4247 4252
imp 4253 89
imp 4254 89
imp 2004 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 389 4260
imp 1877 4261
imp 4262 89
imp 1977 4263
imp 4264 89
imp 4265 89
imp 1976 4266
imp 4267 89
= 592 5
imp 4269 89
all 4270
imp 4271 89
imp 1774 4272
imp 3456 4273
imp 4268 4274
imp 389 4275
imp 1877 4276
all 4277
all 4278
all 4279
all 4280
all 4281
imp 393 405
imp 1774 4283
imp 4268 4284
imp 1877 4285
all 4286
all 4287
all 4288
all 4289
all 4290
imp 1526 206
imp 1774 3753
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 523 4297
imp 1588 4298
imp 4299 89
imp 3956 4300
imp 4301 89
imp 4302 89
imp 4292 4303
imp 4304 89
imp 4305 123
imp 2755 4306
all 4307
all 4308
all 4309
all 4310
imp 1774 393
imp 405 4312
imp 4268 4313
imp 389 4314
imp 1877 4315
all 4316
all 4317
all 4318
all 4319
all 4320
imp 3739 206
imp 2187 4322
all 4323
all 4324
all 4325
all 4315
all 4327
all 4328
all 4329
all 4330
imp 3675 206
= 246 3692
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 749 4337
imp 4338 89
imp 4339 89
imp 1479 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 3854 4345
imp 1240 4346
imp 4347 89
imp 3991 4348
imp 4349 89
imp 4350 89
imp 4332 4351
imp 4352 89
imp 4353 206
all 4354
all 4355
imp 1908 4255
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 389 4361
imp 1877 4362
imp 4363 89
imp 2108 4364
imp 4365 89
imp 4366 89
imp 2054 4367
imp 4368 89
imp 1975 206
imp 713 1894
all 4371
all 4372
imp 4373 1468
imp 4374 89
imp 4375 89
imp 1367 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
= 592 1619
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 393 4389
imp 4390 89
imp 4391 89
imp 4384 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 523 4397
imp 1877 4398
imp 4399 89
imp 3956 4400
imp 4401 89
imp 4402 89
imp 4370 4403
imp 4404 89
imp 4405 123
imp 4369 4406
imp 147 4407
all 4408
all 4409
all 4410
all 4411
all 4412
= 1 542
imp 1113 4414
imp 2863 4415
all 4416
imp 4417 89
imp 2269 4418
imp 4419 89
imp 2224 206
imp 713 2244
all 4422
all 4423
imp 4424 1468
imp 4425 89
imp 4426 89
imp 1367 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
= 592 1449
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 393 4440
imp 4441 89
imp 4442 89
imp 4435 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 523 4448
imp 2269 4449
imp 4450 89
imp 3956 4451
imp 4452 89
imp 4453 89
imp 4421 4454
imp 4455 89
imp 2992 2110
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 2013 2929
imp 2922 4462
imp 4463 89
imp 4461 4464
imp 4465 89
imp 4466 89
imp 2108 4467
imp 4468 89
imp 4469 89
imp 2978 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 219
all 4476
imp 4477 89
imp 1135 4478
imp 4479 89
imp 4456 4480
imp 3581 4481
imp 499 4482
imp 3525 4483
imp 4420 4484
all 4485
all 4486
all 4487
all 4488
all 4489
all 4490
imp 3934 868
all 4492
all 4493
all 4494
imp 3934 845
all 4496
all 4497
all 4498
imp 3581 300
imp 499 4500
imp 3525 4501
all 4502
all 4503
all 4504
all 4505
all 4506
* 51 394
s 4508
= 1107 4509
imp 4510 89
all 4511
imp 4512 89
* 1 4509
+ 4514 51
= 542 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
* 591 394
s 4523
= 695 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 127
= 542 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
= 695 549
imp 4538 89
all 4539
imp 4540 89
* 313 720
s 4542
= 184 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 17
= 1414 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
* 1211 720
s 4557
= 7 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 5
= 1414 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
imp 4571 3575
imp 4556 4572
imp 4541 4573
all 4574
all 4575
all 4576
= 3258 1689
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4247 4582
imp 4583 89
imp 4584 89
imp 2710 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 389 4590
imp 2458 4591
imp 4592 89
imp 2108 4593
imp 4594 89
imp 4595 89
imp 2696 4596
imp 4597 89
imp 4475 1114
imp 4598 4599
imp 4577 4600
imp 4537 4601
imp 4522 4602
imp 2469 4603
all 4604
all 4605
all 4606
all 4607
all 4608
all 4609
all 4610
imp 1718 2110
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 2013 2199
imp 2051 4617
imp 4618 89
imp 4616 4619
imp 4620 89
imp 4621 89
imp 2108 4622
imp 4623 89
imp 4624 89
imp 2188 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 1321 4630
imp 1321 89
imp 4632 206
imp 4633 89
imp 4631 4634
imp 4635 89
imp 4636 206
all 4637
imp 1121 4638
all 4639
all 4640
imp 2210 89
all 4642
imp 4643 89
imp 4644 206
all 4645
all 4646
imp 1321 4644
imp 4648 4634
imp 4649 89
imp 4650 206
all 4651
all 4652
imp 3485 206
imp 3456 4654
all 4655
all 4656
all 4657
all 4654
imp 201 4659
all 4660
all 4661
imp 4636 89
all 4663
imp 4664 89
all 4665
all 4666
imp 4420 2673
imp 4420 89
imp 4669 776
imp 4670 89
imp 4668 4671
imp 4672 89
imp 4420 2695
imp 4669 796
imp 4675 89
imp 4674 4676
imp 4677 89
imp 4420 2726
imp 4669 206
imp 4680 89
imp 4679 4681
imp 4682 89
imp 4683 2727
imp 4678 4684
imp 4673 4685
all 4686
all 4687
all 4688
imp 207 4689
imp 1135 4690
all 4691
all 4692
all 4693
+ 542 394
s 4695
+ 4696 1
= 4697 394
imp 4698 89
all 4699
imp 4700 89
imp 4701 1054
= 1971 4695
imp 4703 89
all 4704
imp 4705 89
+ 720 127
= 4707 2577
+ 3287 2881
= 184 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 3104
all 4714
all 4715
+ 2479 2228
s 4717
* 4718 5
s 4719
= 3258 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 394
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
imp 4733 89
imp 4716 4734
imp 4735 89
imp 4736 89
imp 1367 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
= 184 2881
imp 4746 89
all 4747
imp 4748 89
imp 4749 3104
all 4750
all 4751
s 2228
* 4753 5
s 4754
= 592 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 142
= 17 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
imp 4768 89
imp 4752 4769
imp 4770 89
imp 4771 89
imp 1367 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
* 59 549
= 4781 17
imp 4782 89
imp 3336 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 4745 4789
imp 4790 89
imp 4791 89
imp 4708 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4706 4806
imp 4807 89
imp 4702 4808
imp 4809 89
= 3258 3413
imp 4811 89
all 4812
imp 4813 89
+ 3418 394
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 89
imp 3410 4823
imp 4824 89
imp 4825 89
imp 1367 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 1919 3104
all 4835
all 4836
= 592 1925
imp 4838 89
all 4839
imp 4840 89
+ 1930 142
= 17 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4841 4847
imp 4848 89
imp 4849 89
imp 4837 4850
imp 4851 89
imp 4852 89
imp 1367 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
+ 1878 1414
= 184 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 3104
all 4867
all 4868
+ 720 549
s 4870
* 4871 5
s 4872
= 695 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 127
= 17 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
imp 4886 89
imp 4869 4887
imp 4888 89
imp 4889 89
imp 1367 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
* 378 5
= 4899 1
imp 4898 4900
imp 4861 4901
imp 4834 4902
imp 4810 4903
all 4904
all 4905
all 4906
all 4907
all 4908
all 4909
imp 796 776
= 64 17
imp 4912 89
imp 3039 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 1135 1594
imp 1588 4919
imp 4920 89
imp 4918 4921
imp 4922 89
imp 4923 89
imp 4911 4924
imp 4925 89
imp 4926 89
imp 3028 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 2091 4932
imp 2091 89
imp 4934 796
imp 4935 89
imp 4933 4936
imp 4937 89
imp 4938 89
imp 3336 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
all 4947
all 4948
imp 3039 2305
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 3066
imp 4955 89
imp 4956 89
imp 2535 4957
imp 4958 89
imp 4959 89
imp 3028 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 2091 4965
imp 4966 4936
imp 4967 89
imp 2091 3077
imp 4934 206
imp 4970 89
imp 4969 4971
imp 4972 89
imp 4973 119
imp 4968 4974
all 4975
all 4976
all 4977
all 4978
imp 4837 1939
imp 4980 89
imp 4981 89
imp 1367 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
= 1 142
imp 1113 4991
imp 398 4992
all 4993
imp 4994 89
imp 1588 4995
imp 4996 89
imp 1975 1054
imp 796 1054
imp 1950 4913
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 1135 1915
imp 1877 5005
imp 5006 89
imp 5004 5007
imp 5008 89
imp 5009 89
imp 4999 5010
imp 5011 89
imp 5012 89
imp 4998 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 4997 5018
imp 4997 89
imp 5020 776
imp 5021 89
imp 5019 5022
imp 5023 89
imp 5024 89
imp 4990 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 2004 4913
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 5007
imp 5036 89
imp 5037 89
imp 4911 5038
imp 5039 89
imp 5040 89
imp 1976 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 4997 5046
imp 5020 796
imp 5048 89
imp 5047 5049
imp 5050 89
imp 5051 89
imp 4990 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 119
imp 5030 5058
all 5059
all 5060
all 5061
all 5062
imp 3410 4102
imp 5064 89
imp 5065 89
imp 1367 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 2224 2226
imp 796 2226
imp 3407 2244
all 5077
all 5078
imp 5079 4102
imp 5080 89
imp 5081 89
imp 1367 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 4913
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 1135 2315
imp 2269 5096
imp 5097 89
imp 5095 5098
imp 5099 89
imp 5100 89
imp 5076 5101
imp 5102 89
imp 5103 89
imp 5075 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 2768 5109
imp 2768 89
imp 5111 1054
imp 5112 89
imp 5110 5113
imp 5114 89
imp 5115 89
imp 5074 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
s 1878
= 184 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 3104
all 5127
all 5128
s 3411
* 5130 5
s 5131
= 695 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 127
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 89
imp 5129 5146
imp 5147 89
imp 5148 89
imp 1367 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 2258 4913
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 5098
imp 5163 89
imp 5164 89
imp 4999 5165
imp 5166 89
imp 5167 89
imp 2225 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 2768 5173
imp 5111 776
imp 5175 89
imp 5174 5176
imp 5177 89
imp 5178 89
imp 5157 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
= 593 0
imp 5185 796
= 64 1480
imp 5187 89
imp 1908 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5185 89
imp 5194 1915
imp 1877 5195
imp 5196 89
imp 5193 5197
imp 5198 89
imp 5199 89
imp 5186 5200
imp 5201 89
imp 5202 89
imp 2054 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 4997 5208
imp 5020 206
imp 5210 89
imp 5209 5211
imp 5212 89
= 5 25
imp 5213 5214
imp 5184 5215
imp 5121 5216
all 5217
all 5218
all 5219
all 5220
all 5221
imp 1299 4638
all 5223
all 5224
= 1002 0
imp 5226 796
+ 2574 127
= 64 5228
imp 5229 89
imp 1908 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5226 89
imp 5236 1915
imp 1877 5237
imp 5238 89
imp 5235 5239
imp 5240 89
imp 5241 89
imp 5227 5242
imp 5243 89
imp 5244 89
imp 2054 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 4997 5250
imp 5251 5211
imp 5252 89
imp 5253 206
all 5254
imp 453 5255
imp 259 5256
all 5257
all 5258
all 5259
* 1878 1414
+ 5261 720
= 184 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 3104
all 5267
all 5268
* 720 549
+ 5270 542
s 5271
* 5272 5
s 5273
= 695 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 127
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
imp 5287 89
imp 5269 5288
imp 5289 89
imp 5290 89
imp 1367 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 2509 4913
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 1135 2559
imp 2458 5305
imp 5306 89
imp 5304 5307
imp 5308 89
imp 5309 89
imp 4999 5310
imp 5311 89
imp 5312 89
imp 2477 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 4420 5318
imp 5319 4671
imp 5320 89
imp 5321 89
imp 5299 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
= 184 5261
imp 5328 89
all 5329
imp 5330 89
imp 5331 3104
all 5332
all 5333
s 5270
* 5335 5
s 5336
= 695 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 127
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
imp 5350 89
imp 5334 5351
imp 5352 89
imp 5353 89
imp 1367 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 2549 4913
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 5307
imp 5368 89
imp 5369 89
imp 4911 5370
imp 5371 89
imp 5372 89
imp 2534 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 4420 5378
imp 5379 4676
imp 5380 89
imp 5381 89
imp 5362 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 119
imp 5327 5388
all 5389
all 5390
imp 453 5391
all 5392
all 5393
all 5394
= 150 0
imp 2224 5396
* 1 142
= 5398 0
imp 5399 5396
+ 1414 549
= 184 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 2244
all 5406
all 5407
+ 549 394
s 5409
* 5410 5
s 5411
= 695 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 127
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
imp 5425 89
imp 5408 5426
imp 5427 89
imp 5428 89
imp 1367 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
= 1719 1372
imp 5438 89
imp 5437 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5399 89
imp 5445 2276
imp 2269 5446
imp 5447 89
imp 5444 5448
imp 5449 89
imp 5450 89
imp 5400 5451
imp 5452 89
imp 5453 89
imp 5397 5454
imp 5455 89
imp 4384 5456
imp 2287 5457
imp 2270 5458
imp 2269 5459
all 5460
all 5461
all 5462
all 5463
all 5464
all 5465
= 3258 1830
imp 5467 89
all 5468
imp 5469 89
+ 1835 394
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5478 89
imp 1980 5479
imp 5480 89
imp 5481 89
imp 1367 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
= 1488 0
imp 5491 776
* 142 542
= 64 5493
imp 5494 89
imp 2549 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5491 89
imp 5501 2559
imp 2458 5502
imp 5503 89
imp 5500 5504
imp 5505 89
imp 5506 89
imp 5492 5507
imp 5508 89
imp 5509 89
imp 2534 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 2470 796
imp 2710 2676
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 2684
imp 5522 89
imp 5523 89
imp 5516 5524
imp 5525 89
imp 5526 89
imp 2696 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
+ 1 127
= 5 5533
imp 5532 5534
imp 5515 5535
imp 5490 5536
all 5537
all 5538
all 5539
imp 1135 5540
imp 2051 5541
all 5542
all 5543
all 5544
= 1001 0
imp 5546 776
= 64 2574
imp 5548 89
imp 2004 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5546 89
imp 5555 1915
imp 1877 5556
imp 5557 89
imp 5554 5558
imp 5559 89
imp 5560 89
imp 5547 5561
imp 5562 89
imp 5563 89
imp 1976 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
+ 1 51
= 5 5570
imp 2129 5571
imp 5569 5572
all 5573
all 5574
imp 207 5575
imp 1240 5576
all 5577
all 5578
* 1878 3376
= 184 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 3104
all 5585
all 5586
* 720 1923
s 5588
* 5589 5
s 5590
= 695 5591
imp 5592 89
all 5593
imp 5594 89
* 1 5591
+ 5596 127
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5595 5602
imp 5603 89
imp 5604 89
imp 5587 5605
imp 5606 89
imp 5607 89
imp 1367 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 2476 2226
imp 3407 2495
all 5618
all 5619
imp 5620 4102
imp 5621 89
imp 5622 89
imp 1367 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 4913
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 5307
imp 5637 89
imp 5638 89
imp 5076 5639
imp 5640 89
imp 5641 89
imp 5617 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 4420 5647
imp 4669 1054
imp 5649 89
imp 5648 5650
imp 5651 89
imp 5652 89
imp 5616 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5362 5322
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
= 591 0
imp 5664 796
= 64 593
imp 5666 89
imp 2303 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5664 89
imp 5673 2315
imp 2269 5674
imp 5675 89
imp 5672 5676
imp 5677 89
imp 5678 89
imp 5665 5679
imp 5680 89
imp 5681 89
imp 2288 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 2768 5687
imp 5111 206
imp 5689 89
imp 5688 5690
imp 5691 89
+ 8 51
= 17 5693
imp 5692 5694
imp 5663 5695
imp 5658 5696
all 5697
all 5698
all 5699
imp 1321 5700
all 5701
all 5702
* 1414 720
= 184 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 3104
all 5709
all 5710
* 549 542
s 5712
* 5713 5
s 5714
= 695 5715
imp 5716 89
all 5717
imp 5718 89
* 1 5715
+ 5720 127
= 17 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5719 5726
imp 5727 89
imp 5728 89
imp 5711 5729
imp 5730 89
imp 5731 89
imp 1367 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 5179
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 2783 4913
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 5098
imp 5751 89
imp 5752 89
imp 4911 5753
imp 5754 89
imp 5755 89
imp 2769 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 2768 5761
imp 5111 796
imp 5763 89
imp 5762 5764
imp 5765 89
imp 5766 89
imp 3336 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
= 5 42
imp 5772 5773
imp 5745 5774
all 5775
all 5776
all 5777
imp 1120 5778
all 5779
imp 4990 5322
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 3336 5382
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 5773
imp 5785 5791
all 5792
all 5793
imp 3985 5794
imp 2091 5795
all 5796
all 5797
all 5798
all 764
imp 5800 89
imp 991 5801
all 5802
all 5803
all 5804
s 148
+ 5806 1
= 5807 150
imp 5808 89
all 5809
imp 5810 89
imp 123 5811
imp 1249 5812
all 5813
all 5814
all 5815
all 5816
* 17 6
= 695 5818
imp 5819 89
all 5820
imp 5821 89
imp 991 5822
imp 255 5823
all 5824
all 5825
all 5826
all 3959
imp 5828 89
imp 219 5829
imp 5829 219
imp 5831 89
imp 5830 5832
imp 5833 89
imp 981 5834
imp 523 5835
all 5836
all 5837
all 5838
all 5839
= 246 549
imp 5841 89
all 5842
imp 5843 89
+ 394 142
s 5845
= 2220 5846
imp 5847 89
all 5848
imp 5849 89
imp 2879 776
= 7 720
imp 5852 89
all 5853
imp 5854 89
* 549 127
+ 5856 1
= 5857 394
imp 5858 89
imp 5855 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5844 5864
imp 5865 89
imp 5851 5866
imp 5867 89
imp 2879 796
* 549 17
+ 5870 1
= 5871 142
imp 5872 89
imp 5855 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5844 5878
imp 5879 89
imp 5869 5880
imp 5881 89
imp 2879 206
* 549 5
+ 5884 1
= 5885 542
imp 5886 89
imp 5855 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5844 5892
imp 5893 89
imp 5883 5894
imp 5895 89
s 2571
= 8 5897
imp 5898 89
all 5899
imp 5900 89
imp 5896 5901
imp 5882 5902
imp 5868 5903
imp 5850 5904
imp 5844 5905
all 5906
all 5907
all 5908
all 5909
all 5910
all 5911
all 5912
imp 405 216
imp 132 206
imp 5915 89
imp 5914 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
all 5921
all 5922
imp 3739 259
imp 132 5924
imp 2051 5925
all 5926
all 5927
all 5928
= 128 142
imp 5930 89
all 5931
imp 5932 89
= 18 127
imp 5933 5934
imp 147 796
imp 5936 89
imp 5935 5937
imp 5938 89
= 174 142
imp 5940 89
all 5941
imp 5942 89
imp 5943 219
imp 5939 5944
all 5945
all 5946
all 5947
all 5948
= 762 0
imp 5950 89
imp 453 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 255 5956
imp 5957 89
imp 987 5958
imp 5959 89
imp 5960 206
all 5961
all 5962
= 3238 3413
imp 5964 89
all 5965
imp 5966 89
+ 3418 549
= 17 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5967 5973
imp 5974 89
imp 5975 89
imp 5620 5976
imp 5977 89
imp 5978 89
imp 1367 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
= 7 542
imp 5988 89
all 5989
imp 5990 89
+ 2574 1
= 5992 549
imp 5993 89
imp 5991 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 4234 5999
imp 6000 89
imp 2227 6001
imp 6002 89
= 3258 1532
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 4247 6008
imp 6009 89
imp 6010 89
imp 2958 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 389 6016
imp 2922 6017
imp 6018 89
imp 1977 6019
imp 6020 89
imp 6021 89
imp 2944 6022
imp 6023 89
= 8 720
imp 6025 89
all 6026
imp 6027 89
+ 3411 1
= 6029 1532
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 89
imp 2992 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 5844 6042
imp 2922 6043
imp 6044 89
imp 5869 6045
imp 6046 89
imp 6047 89
imp 2978 6048
imp 6049 89
= 2220 17
imp 6051 89
all 6052
imp 6053 89
= 1971 5
imp 6054 6055
= 25 542
imp 6057 89
all 6058
imp 6059 89
imp 6060 206
imp 6061 89
imp 6056 6062
imp 6063 89
imp 6064 1017
imp 6050 6065
imp 6024 6066
imp 6003 6067
imp 5987 6068
all 6069
all 6070
all 6071
all 6072
all 6073
all 6074
all 6075
all 6076
= 246 542
imp 6078 89
all 6079
imp 6080 89
= 7 549
imp 6082 89
all 6083
imp 6084 89
* 542 142
+ 6086 1
= 6087 394
imp 6088 89
imp 6085 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6081 6094
imp 6095 89
imp 2478 6096
imp 6097 89
= 3258 1449
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 4247 6103
imp 6104 89
imp 6105 89
imp 2783 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 389 6111
imp 2269 6112
imp 6113 89
imp 1977 6114
imp 6115 89
imp 6116 89
imp 2769 6117
imp 6118 89
= 8 542
imp 6120 89
all 6121
imp 6122 89
+ 1480 1
= 6124 1449
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
imp 6131 89
imp 2303 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 4234 6137
imp 2269 6138
imp 6139 89
imp 2289 6140
imp 6141 89
imp 6142 89
imp 2288 6143
imp 6144 89
imp 255 256
imp 4332 89
imp 6146 6147
imp 6148 89
imp 6149 1017
imp 6145 6150
imp 6119 6151
imp 6098 6152
all 6153
all 6154
all 6155
all 6156
all 6157
all 6158
= 1971 142
imp 6160 89
all 6161
imp 6162 89
+ 1783 1
= 6164 142
imp 6165 89
imp 5991 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 4234 6171
imp 6172 89
imp 2535 6173
imp 6174 89
imp 4405 5571
imp 4369 6176
imp 6175 6177
imp 6163 6178
imp 1877 6179
all 6180
all 6181
all 6182
all 6183
all 6184
imp 1321 3924
imp 6186 4634
imp 6187 89
imp 6188 206
all 6189
all 6190
imp 3180 4939
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 206
all 6197
all 6198
= 2472 4696
imp 6200 89
all 6201
imp 6202 89
= 184 2479
imp 6204 89
all 6205
imp 6206 89
imp 6207 3104
all 6208
all 6209
* 5122 5
s 6211
= 695 6212
imp 6213 89
all 6214
imp 6215 89
* 1 6212
+ 6217 127
= 17 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6216 6223
imp 6224 89
imp 6225 89
imp 6210 6226
imp 6227 89
imp 6228 89
imp 1367 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
= 59 1878
imp 6238 89
all 6239
imp 6240 89
= 1 1414
imp 1113 6242
imp 6241 6243
all 6244
imp 6245 89
imp 4124 6246
imp 6247 89
+ 1878 1
= 6249 51
imp 6250 89
all 6251
imp 6252 89
imp 6253 2470
imp 796 2470
* 5 3250
s 6256
+ 6257 1
= 6258 1377
imp 6259 89
all 6260
imp 6261 89
+ 1382 6256
= 142 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
imp 355 6270
imp 3372 6271
all 6272
all 6273
= 695 3378
imp 6275 89
all 6276
imp 6277 89
+ 3383 127
= 17 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6278 6284
imp 6285 89
imp 6286 89
imp 6274 6287
imp 6288 89
imp 6289 89
imp 1367 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 4913
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
= 1107 1878
imp 6304 89
all 6305
imp 6306 89
* 1878 1
= 6308 5
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 1135 6313
imp 6307 6314
imp 6315 89
imp 6303 6316
imp 6317 89
imp 6318 89
imp 6255 6319
imp 6320 89
imp 6321 89
imp 6254 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6248 6327
imp 6248 89
imp 6329 2226
imp 6330 89
imp 6328 6331
imp 6332 89
imp 6333 89
imp 6237 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 3375 6287
imp 6340 89
imp 6341 89
imp 1367 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6253 2226
imp 3407 6271
all 6352
all 6353
imp 6354 4102
imp 6355 89
imp 6356 89
imp 1367 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 4913
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 6316
imp 6371 89
imp 6372 89
imp 5076 6373
imp 6374 89
imp 6375 89
imp 6351 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6248 6381
imp 6329 1054
imp 6383 89
imp 6382 6384
imp 6385 89
imp 6386 89
imp 6350 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6253 1054
imp 1919 6271
all 6394
all 6395
imp 6396 1939
imp 6397 89
imp 6398 89
imp 1367 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 4913
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 6316
imp 6413 89
imp 6414 89
imp 4999 6415
imp 6416 89
imp 6417 89
imp 6393 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6248 6423
imp 6329 776
imp 6425 89
imp 6424 6426
imp 6427 89
imp 6428 89
imp 5074 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 2877 206
imp 713 2897
all 6436
all 6437
imp 6438 1468
imp 6439 89
imp 6440 89
imp 1367 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 6037
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 5844 6454
imp 2922 6455
imp 6456 89
imp 5883 6457
imp 6458 89
imp 6459 89
imp 6435 6460
imp 6461 89
+ 2571 5
= 143 6463
imp 6464 89
all 6465
imp 6466 89
imp 6462 6467
imp 6434 6468
imp 6392 6469
imp 6339 6470
imp 6203 6471
all 6472
all 6473
all 6474
all 6475
all 6476
all 6477
all 6478
imp 1120 6479
all 6480
= 3258 142
imp 6482 89
all 6483
imp 6484 89
imp 6485 776
= 143 394
imp 6487 89
all 6488
imp 6489 89
+ 549 127
= 6491 720
= 3258 4755
imp 6493 89
all 6494
imp 6495 89
+ 4760 394
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6496 6502
imp 6503 89
imp 6504 89
imp 4752 6505
imp 6506 89
imp 6507 89
imp 1367 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
= 592 6212
imp 6517 89
all 6518
imp 6519 89
+ 6217 142
= 17 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6520 6526
imp 6527 89
imp 6528 89
imp 6210 6529
imp 6530 89
imp 6531 89
imp 1367 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
* 59 542
= 6541 17
imp 6542 89
imp 3336 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
imp 6548 89
imp 6516 6549
imp 6550 89
imp 6551 89
imp 6492 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6490 6566
imp 6567 89
imp 6486 6568
imp 6569 89
imp 2549 2110
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 2013 2559
imp 2458 6576
imp 6577 89
imp 6575 6578
imp 6579 89
imp 6580 89
imp 1977 6581
imp 6582 89
imp 6583 89
imp 2534 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 4420 6589
imp 6590 4676
imp 6591 89
imp 2226 206
imp 4435 6132
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 4234 6598
imp 2269 6599
imp 6600 89
imp 6593 6601
imp 6602 89
imp 6603 89
imp 4421 6604
imp 6605 89
imp 6606 123
imp 6592 6607
imp 6570 6608
all 6609
all 6610
all 6611
all 6612
all 6613
all 6614
= 25 142
imp 6616 89
all 6617
imp 6618 89
= 592 17
imp 6620 89
all 6621
imp 6622 89
imp 6623 206
= 3367 549
= 3258 6212
imp 6626 89
all 6627
imp 6628 89
+ 6217 394
= 17 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 6637 89
imp 6210 6638
imp 6639 89
imp 6640 89
imp 1367 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 3464
imp 6650 89
imp 6651 89
imp 6625 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6619 6666
imp 6667 89
imp 6624 6668
imp 6669 89
imp 4577 446
imp 4537 6671
imp 4522 6672
imp 6670 6673
imp 6619 6674
all 6675
all 6676
all 6677
all 6678
all 6679
all 6680
hyp
mp 746 6682 6682
mp 6681 6683 6682
intro 6684
intro 6685
imp 1577 2913
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 2923 1594
imp 1588 6692
imp 6693 89
imp 6691 6694
imp 6695 89
imp 6696 89
imp 5869 6697
imp 6698 89
imp 6699 89
imp 1527 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 123
imp 4965 6706
imp 2091 6707
all 6708
all 6709
all 6710
spec 3087 1 6682
spec 3086 17 6712
= 0 1
imp 6714 89
imp 259 6715
spec 204 0 6682
spec 6716 1 6717
= 128 394
imp 6719 89
all 6720
imp 6721 89
= 3258 127
imp 6723 89
all 6724
imp 6725 89
imp 6726 206
+ 542 127
= 6728 720
= 592 3378
imp 6730 89
all 6731
imp 6732 89
+ 3383 142
= 17 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6733 6739
imp 6740 89
imp 6741 89
imp 3375 6742
imp 6743 89
imp 6744 89
imp 1367 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 3461
imp 6754 89
imp 6755 89
imp 6516 6756
imp 6757 89
imp 6758 89
imp 6729 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6722 6773
imp 6774 89
imp 6727 6775
imp 6776 89
imp 6777 259
imp 6722 6778
= 6124 17
imp 6780 89
all 6781
imp 6782 89
imp 6783 206
= 3367 1414
= 3258 3297
imp 6786 89
all 6787
imp 6788 89
+ 3302 394
= 17 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6789 6795
imp 6796 89
imp 6797 89
imp 3294 6798
imp 6799 89
imp 6800 89
imp 1367 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 3464
imp 6810 89
imp 6811 89
imp 6785 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6060 6826
imp 6827 89
imp 6784 6828
imp 6829 89
imp 6830 259
imp 6060 6831
all 6832
spec 3489 127 6682
spec 6833 5 6834
spec 6779 1 6835
mp 6619 6836 6682
mp 6670 6837 6682
mp 259 6718 6838
refl 1
law 6840
subst 1114 1 0 6682 6841
mp 6714 6839 6842
intro 6843
mp 207 6713 6844
imp 4990 89
all 6846
spec 3168 127 6682
= 0 127
spec 6716 127 6717
= 695 720
imp 6851 89
all 6852
imp 6853 89
* 313 1414
s 6855
= 184 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 17
= 1878 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
* 1211 1414
s 6870
= 7 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 5
= 1878 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
imp 6884 3575
imp 6869 6885
imp 6854 6886
all 6887
all 6888
all 6889
* 593 542
s 6891
= 592 6892
imp 6893 89
all 6894
imp 6895 89
* 1 6892
+ 6897 142
= 549 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6896 6903
imp 6904 89
* 51 542
s 6906
= 1107 6907
imp 6908 89
all 6909
imp 6910 89
* 1 6907
+ 6912 51
= 549 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6911 6918
imp 6919 89
* 51 549
s 6921
= 1107 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 51
= 720 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
* 1480 549
s 6936
= 3258 6937
imp 6938 89
all 6939
imp 6940 89
* 1 6937
+ 6942 394
= 720 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6941 6948
imp 6949 89
= 695 1414
imp 6951 89
all 6952
imp 6953 89
* 313 1878
s 6955
= 184 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 17
= 2228 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
* 1211 1878
s 6970
= 7 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 5
= 2228 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
imp 6984 3575
imp 6969 6985
imp 6954 6986
all 6987
all 6988
all 6989
imp 5074 4234
imp 6990 6991
imp 6950 6992
imp 6935 6993
* 51 720
s 6995
= 1107 6996
imp 6997 89
all 6998
imp 6999 89
* 1 6996
+ 7001 51
= 1414 7002
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 7000 7007
imp 7008 89
* 1923 720
s 7010
= 184 7011
imp 7012 89
all 7013
imp 7014 89
* 1 7011
+ 7016 17
= 1414 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7015 7022
imp 7023 89
= 695 1878
imp 7025 89
all 7026
imp 7027 89
* 313 2228
s 7029
= 184 7030
imp 7031 89
all 7032
imp 7033 89
* 1 7030
+ 7035 17
= 2479 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7034 7041
imp 7042 89
* 1211 2228
s 7044
= 7 7045
imp 7046 89
all 7047
imp 7048 89
* 1 7045
+ 7050 5
= 2479 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7049 7056
imp 7057 89
imp 7058 3575
imp 7043 7059
imp 7028 7060
all 7061
all 7062
all 7063
imp 6350 255
imp 7064 7065
imp 7024 7066
imp 7009 7067
all 7068
* 51 1414
s 7070
= 1107 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 51
= 1878 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
* 313 2479
s 7085
= 184 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 17
= 2881 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
* 1211 2479
s 7100
= 7 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 5
= 2881 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
imp 7114 3575
imp 7099 7115
imp 3529 7116
all 7117
all 7118
all 7119
imp 7120 3663
imp 6869 7121
imp 7084 7122
all 7123
all 7124
= 2228 3518
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 3516 7130
imp 7131 89
= 2228 492
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 490 7137
imp 7138 89
= 3287 3537
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 3535 7144
imp 7145 89
= 3287 3552
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 3550 7151
imp 7152 89
imp 7153 3575
imp 7146 7154
imp 3529 7155
all 7156
all 7157
all 7158
imp 7159 3663
imp 7139 7160
imp 7132 7161
all 7162
all 7163
all 7164
spec 3670 542 6682
spec 7165 394 7166
spec 7125 142 7167
spec 7069 127 7168
spec 6994 1 7169
mp 6920 7170 6682
mp 6905 7171 6682
mp 6890 7172 6682
mp 4990 7173 6682
mp 389 6850 7174
refl 127
law 7176
subst 4991 127 0 6682 7177
mp 6849 7175 7178
intro 7179
mp 2013 6682 7180
intro 7181
gen 7182
mp 6847 6848 7183
intro 7184
dne 7185
mp 1589 6845 7186
imp 4069 206
= 246 720
imp 7189 89
all 7190
imp 7191 89
= 8 1414
imp 7193 89
all 7194
imp 7195 89
+ 3376 1
= 7197 1372
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7196 7202
imp 7203 89
imp 7204 89
imp 1774 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7192 7210
imp 1588 7211
imp 7212 89
imp 7188 7213
imp 7214 89
imp 7215 89
imp 4292 7216
imp 7217 89
imp 7218 89
all 7219
= 695 1619
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 294 7225
imp 7226 89
imp 7227 89
imp 4384 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 255 7233
imp 1877 7234
imp 7235 89
imp 987 7236
imp 7237 89
imp 7238 89
imp 4370 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
spec 3884 17 6682
spec 7244 542 7245
imp 4069 776
imp 2004 4115
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 4125 1915
imp 1877 7253
imp 7254 89
imp 7252 7255
imp 7256 89
imp 7257 89
imp 7247 7258
imp 7259 89
imp 7260 89
imp 1976 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
= 695 2228
imp 7267 89
all 7268
imp 7269 89
imp 7270 7116
all 7271
all 7272
all 7273
* 3411 1414
s 7275
= 3238 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 549
= 1878 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
* 51 1878
s 7290
= 1107 7291
imp 7292 89
all 7293
imp 7294 89
* 1 7291
+ 7296 51
= 2228 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
* 3376 1878
s 7305
= 6029 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 720
= 2228 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
= 695 2479
imp 7320 89
all 7321
imp 7322 89
* 313 2881
s 7324
= 184 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 17
= 3287 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
* 1211 2881
s 7339
= 7 7340
imp 7341 89
all 7342
imp 7343 89
* 1 7340
+ 7345 5
= 3287 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 7344 7351
imp 7352 89
imp 7353 3575
imp 7338 7354
imp 7323 7355
all 7356
all 7357
all 7358
= 720 0
imp 7360 796
= 246 1414
imp 7362 89
all 7363
imp 7364 89
= 8 1878
imp 7366 89
all 7367
imp 7368 89
+ 5122 1
= 7370 1619
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7369 7375
imp 7376 89
imp 7377 89
imp 1908 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7365 7383
imp 1877 7384
imp 7385 89
imp 7361 7386
imp 7387 89
imp 7388 89
imp 2054 7389
imp 7390 89
= 64 1414
imp 7392 89
imp 2303 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7360 89
imp 7399 2315
imp 2269 7400
imp 7401 89
imp 7398 7402
imp 7403 89
imp 7404 89
imp 7361 7405
imp 7406 89
imp 7407 89
imp 2288 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 1114
imp 7391 7414
imp 7359 7415
imp 7319 7416
imp 7304 7417
imp 2768 7418
* 51 2228
s 7420
= 1107 7421
imp 7422 89
all 7423
imp 7424 89
* 1 7421
+ 7426 51
= 2479 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7425 7432
imp 7433 89
* 5122 2228
s 7435
= 7197 7436
imp 7437 89
all 7438
imp 7439 89
* 1 7436
+ 7441 1414
= 2479 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7440 7447
imp 7448 89
= 695 2881
imp 7450 89
all 7451
imp 7452 89
* 313 3287
s 7454
= 184 7455
imp 7456 89
all 7457
imp 7458 89
* 1 7455
+ 7460 17
= 3250 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7459 7466
imp 7467 89
* 1211 3287
s 7469
= 7 7470
imp 7471 89
all 7472
imp 7473 89
* 1 7470
+ 7475 5
= 3250 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7474 7481
imp 7482 89
imp 7483 3575
imp 7468 7484
imp 7453 7485
all 7486
all 7487
all 7488
= 1414 0
imp 7490 796
= 246 1878
imp 7492 89
all 7493
imp 7494 89
= 8 2228
imp 7496 89
all 7497
imp 7498 89
+ 4753 1
= 7500 1449
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7499 7505
imp 7506 89
imp 7507 89
imp 2303 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7495 7513
imp 2269 7514
imp 7515 89
imp 7491 7516
imp 7517 89
imp 7518 89
imp 2288 7519
imp 7520 89
= 64 1878
imp 7522 89
imp 2710 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7490 89
imp 7529 2559
imp 2458 7530
imp 7531 89
imp 7528 7532
imp 7533 89
imp 7534 89
imp 7491 7535
imp 7536 89
imp 7537 89
imp 2696 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 1114
imp 7521 7544
imp 7489 7545
imp 7449 7546
imp 7434 7547
imp 4420 7548
all 7549
* 51 2479
s 7551
= 1107 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 51
= 2881 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
* 4753 2479
s 7566
= 695 7567
imp 7568 89
all 7569
imp 7570 89
* 1 7567
+ 7572 127
= 2881 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7571 7578
imp 7579 89
= 695 3287
imp 7581 89
all 7582
imp 7583 89
* 313 3250
s 7585
= 184 7586
imp 7587 89
all 7588
imp 7589 89
v n16
* 1 7586
+ 7592 17
= 7591 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7590 7598
imp 7599 89
* 1211 3250
s 7601
= 7 7602
imp 7603 89
all 7604
imp 7605 89
* 1 7602
+ 7607 5
= 7591 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 7606 7613
imp 7614 89
imp 7615 3575
imp 7600 7616
imp 7584 7617
all 7618
all 7619
all 7620
= 1878 0
imp 7622 796
= 246 2228
imp 7624 89
all 7625
imp 7626 89
= 8 2479
imp 7628 89
all 7629
imp 7630 89
+ 3295 1
= 7632 1689
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
imp 7639 89
imp 2710 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7627 7645
imp 2458 7646
imp 7647 89
imp 7623 7648
imp 7649 89
imp 7650 89
imp 2696 7651
imp 7652 89
imp 7653 4599
imp 7621 7654
imp 7580 7655
imp 7565 7656
imp 2469 7657
all 7658
all 7659
* 51 2881
s 7661
= 1107 7662
imp 7663 89
all 7664
imp 7665 89
* 1 7662
+ 7667 51
= 3287 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7666 7673
imp 7674 89
* 591 2881
s 7676
= 695 7677
imp 7678 89
all 7679
imp 7680 89
* 1 7677
+ 7682 127
= 3287 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7681 7688
imp 7689 89
* 313 7591
s 7691
= 184 7692
imp 7693 89
all 7694
imp 7695 89
v n17
* 1 7692
+ 7698 17
= 7697 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7696 7704
imp 7705 89
* 1211 7591
s 7707
= 7 7708
imp 7709 89
all 7710
imp 7711 89
* 1 7708
+ 7713 5
= 7697 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7712 7719
imp 7720 89
imp 7721 3575
imp 7706 7722
imp 4541 7723
all 7724
all 7725
all 7726
imp 2992 6011
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 389 7732
imp 2922 7733
imp 7734 89
imp 2108 7735
imp 7736 89
imp 7737 89
imp 2978 7738
imp 7739 89
imp 4067 796
imp 1531 4086
all 7742
all 7743
imp 7744 1566
imp 7745 89
imp 7746 89
imp 1367 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 2110
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 2013 4131
imp 4124 7761
imp 7762 89
imp 7760 7763
imp 7764 89
imp 7765 89
imp 2108 7766
imp 7767 89
imp 7768 89
imp 7741 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 1114
imp 7740 7775
imp 7727 7776
imp 7690 7777
imp 7675 7778
imp 4045 7779
all 7780
all 7781
all 7782
= 3250 4515
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 4513 7788
imp 7789 89
= 3250 4530
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 4528 7795
imp 7796 89
v n18
= 7798 4549
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 4547 7803
imp 7804 89
= 7798 4564
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 4562 7810
imp 7811 89
imp 7812 3575
imp 7805 7813
imp 4541 7814
all 7815
all 7816
all 7817
= 3258 1879
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 4247 7823
imp 7824 89
imp 7825 89
imp 7755 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 389 7831
imp 4124 7832
imp 7833 89
imp 2108 7834
imp 7835 89
imp 7836 89
imp 7741 7837
imp 7838 89
imp 6253 796
imp 1531 6271
all 7841
all 7842
imp 7843 1566
imp 7844 89
imp 7845 89
imp 1367 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 2110
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 2013 6313
imp 6307 7860
imp 7861 89
imp 7859 7862
imp 7863 89
imp 7864 89
imp 2108 7865
imp 7866 89
imp 7867 89
imp 7840 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 1114
imp 7839 7874
imp 7818 7875
imp 7797 7876
imp 7790 7877
imp 6248 7878
all 7879
all 7880
all 7881
all 7882
= 59 2228
imp 7884 89
all 7885
imp 7886 89
= 1 1878
imp 1113 7888
imp 7887 7889
all 7890
imp 7891 89
imp 6307 7892
imp 7893 89
= 3258 2229
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 4247 7899
imp 7900 89
imp 7901 89
imp 7854 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 389 7907
imp 6307 7908
imp 7909 89
imp 2108 7910
imp 7911 89
imp 7912 89
imp 7840 7913
imp 7914 89
+ 2228 1
= 7916 51
imp 7917 89
all 7918
imp 7919 89
imp 7920 796
* 5 7591
s 7922
+ 7923 1
= 7924 1377
imp 7925 89
all 7926
imp 7927 89
+ 1382 7922
= 142 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7928 7934
imp 7935 89
imp 355 7936
imp 1531 7937
all 7938
all 7939
imp 7940 1566
imp 7941 89
imp 7942 89
imp 1367 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 2110
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
= 1107 2228
imp 7957 89
all 7958
imp 7959 89
* 2228 1
= 7961 5
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 2013 7966
imp 7960 7967
imp 7968 89
imp 7956 7969
imp 7970 89
imp 7971 89
imp 2108 7972
imp 7973 89
imp 7974 89
imp 7921 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 1114
imp 7915 7981
imp 4577 7982
imp 4537 7983
imp 4522 7984
imp 7894 7985
all 7986
all 7987
all 7988
all 7989
all 7990
spec 4610 127 6682
spec 7991 1414 7992
spec 7883 720 7993
spec 7783 549 7994
spec 7660 542 7995
spec 7550 1 7996
spec 7419 5 7997
mp 4997 7998 6682
mp 7084 7999 6682
mp 7289 8000 6682
mp 7274 8001 6682
mp 7218 8002 6682
mp 7266 8003 6682
refl 5
law 8005
subst 797 5 1 8004 8006
imp 1950 2676
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 2471 1915
imp 1877 8013
imp 8014 89
imp 8012 8015
imp 8016 89
imp 8017 89
imp 2478 8018
imp 8019 89
imp 8020 89
imp 4998 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 4997 8026
imp 8027 5022
imp 8028 89
= 6029 542
imp 8030 89
all 8031
imp 8032 89
imp 8033 2226
= 2220 720
imp 8035 89
all 8036
imp 8037 89
= 3248 2228
= 184 7591
imp 8040 89
all 8041
imp 8042 89
imp 8043 3104
all 8044
all 8045
s 3287
* 8047 5
s 8048
= 3258 8049
imp 8050 89
all 8051
imp 8052 89
* 1 8049
+ 8054 394
= 17 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
imp 8062 89
imp 8046 8063
imp 8064 89
imp 8065 89
imp 1367 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 3345
imp 8075 89
imp 8076 89
imp 8039 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8038 8091
imp 8092 89
imp 8034 8093
imp 8094 89
= 7197 549
imp 8096 89
all 8097
imp 8098 89
imp 8099 2470
= 2472 1414
imp 8101 89
all 8102
imp 8103 89
+ 1878 127
= 8105 2479
= 184 7697
imp 8107 89
all 8108
imp 8109 89
imp 8110 3104
all 8111
all 8112
s 3250
* 8114 5
s 8115
= 3258 8116
imp 8117 89
all 8118
imp 8119 89
* 1 8116
+ 8121 394
= 17 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8120 8127
imp 8128 89
imp 8129 89
imp 8113 8130
imp 8131 89
imp 8132 89
imp 1367 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
= 592 3261
imp 8142 89
all 8143
imp 8144 89
+ 3266 142
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8145 8151
imp 8152 89
imp 8153 89
imp 3257 8154
imp 8155 89
imp 8156 89
imp 1367 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
* 59 1414
= 8166 17
imp 8167 89
imp 3336 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 8173 89
imp 8141 8174
imp 8175 89
imp 8176 89
imp 8106 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8104 8191
imp 8192 89
imp 8100 8193
imp 8194 89
imp 2879 2226
imp 5090 2913
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 2923 2315
imp 2269 8202
imp 8203 89
imp 8201 8204
imp 8205 89
imp 8206 89
imp 8196 8207
imp 8208 89
imp 8209 89
imp 5075 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 2768 8215
imp 8216 5113
imp 8217 89
imp 7360 206
imp 4384 7378
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 7365 8224
imp 1877 8225
imp 8226 89
imp 8219 8227
imp 8228 89
imp 8229 89
imp 4370 8230
imp 8231 89
imp 8232 665
imp 8218 8233
imp 8195 8234
= 7370 720
imp 8236 89
all 8237
imp 8238 89
imp 8239 2879
= 2873 1878
imp 8241 89
all 8242
imp 8243 89
+ 2228 127
= 8245 2881
= 184 7798
imp 8247 89
all 8248
imp 8249 89
imp 8250 3104
all 8251
all 8252
s 7591
* 8254 5
s 8255
= 3258 8256
imp 8257 89
all 8258
imp 8259 89
* 1 8256
+ 8261 394
= 17 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 8260 8267
imp 8268 89
imp 8269 89
imp 8253 8270
imp 8271 89
imp 8272 89
imp 1367 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
= 592 8049
imp 8282 89
all 8283
imp 8284 89
+ 8054 142
= 17 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8285 8291
imp 8292 89
imp 8293 89
imp 8046 8294
imp 8295 89
imp 8296 89
imp 1367 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
* 59 1878
= 8306 17
imp 8307 89
imp 3336 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
imp 8313 89
imp 8281 8314
imp 8315 89
imp 8316 89
imp 8246 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8244 8331
imp 8332 89
imp 8240 8333
imp 8334 89
imp 2549 4115
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 4125 2559
imp 2458 8341
imp 8342 89
imp 8340 8343
imp 8344 89
imp 8345 89
imp 7247 8346
imp 8347 89
imp 8348 89
imp 2534 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 4420 8354
imp 8355 4676
imp 8356 89
imp 7490 206
imp 4435 7508
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 7495 8363
imp 2269 8364
imp 8365 89
imp 8358 8366
imp 8367 89
imp 8368 89
imp 4421 8369
imp 8370 89
imp 8371 123
imp 8357 8372
imp 8335 8373
all 8374
= 7500 1414
imp 8376 89
all 8377
imp 8378 89
imp 8379 776
= 4063 2228
imp 8381 89
all 8382
imp 8383 89
+ 2479 127
= 8385 3287
v n19
= 184 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 3104
all 8392
all 8393
s 7697
* 8395 5
s 8396
= 3258 8397
imp 8398 89
all 8399
imp 8400 89
* 1 8397
+ 8402 394
= 17 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8401 8408
imp 8409 89
imp 8410 89
imp 8394 8411
imp 8412 89
imp 8413 89
imp 1367 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
= 592 8116
imp 8423 89
all 8424
imp 8425 89
+ 8121 142
= 17 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 89
imp 8113 8435
imp 8436 89
imp 8437 89
imp 1367 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 6546
imp 8447 89
imp 8448 89
imp 8422 8449
imp 8450 89
imp 8451 89
imp 8386 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8384 8466
imp 8467 89
imp 8380 8468
imp 8469 89
imp 2958 2110
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 4464
imp 8476 89
imp 8477 89
imp 1977 8478
imp 8479 89
imp 8480 89
imp 2944 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 2469 8486
imp 2469 89
imp 8488 796
imp 8489 89
imp 8487 8490
imp 8491 89
imp 2476 206
imp 7622 206
imp 713 2495
all 8495
all 8496
imp 8497 1468
imp 8498 89
imp 8499 89
imp 1367 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 7640
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 7627 8513
imp 2458 8514
imp 8515 89
imp 8494 8516
imp 8517 89
imp 8518 89
imp 8493 8519
imp 8520 89
imp 8521 123
imp 8492 8522
imp 8470 8523
all 8524
all 8525
= 7632 142
imp 8527 89
all 8528
imp 8529 89
imp 8530 776
= 143 2479
imp 8532 89
all 8533
imp 8534 89
= 6491 3250
v n20
= 184 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 3104
all 8542
all 8543
s 7798
* 8545 5
s 8546
= 3258 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 394
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
imp 8560 89
imp 8544 8561
imp 8562 89
imp 8563 89
imp 1367 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 6549
imp 8573 89
imp 8574 89
imp 8536 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8535 8589
imp 8590 89
imp 8531 8591
imp 8592 89
imp 4194 2110
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 7763
imp 8599 89
imp 8600 89
imp 1977 8601
imp 8602 89
imp 8603 89
imp 4180 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 4045 8609
imp 4045 89
imp 8611 796
imp 8612 89
imp 8610 8613
imp 8614 89
= 2228 0
imp 8616 206
= 246 2479
imp 8618 89
all 8619
imp 8620 89
= 8 2881
imp 8622 89
all 8623
imp 8624 89
+ 3259 1
= 8626 1532
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8625 8631
imp 8632 89
imp 8633 89
imp 6449 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8621 8639
imp 2922 8640
imp 8641 89
imp 8617 8642
imp 8643 89
imp 8644 89
imp 6435 8645
imp 8646 89
imp 8647 123
imp 8615 8648
imp 8593 8649
all 8650
all 8651
all 8652
imp 6253 776
imp 1825 6271
all 8655
all 8656
imp 8657 1993
imp 8658 89
imp 8659 89
imp 1367 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 2110
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 7862
imp 8674 89
imp 8675 89
imp 1977 8676
imp 8677 89
imp 8678 89
imp 8654 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 6248 8684
imp 6329 796
imp 8686 89
imp 8685 8687
imp 8688 89
imp 4067 206
imp 713 4086
all 8691
all 8692
imp 8693 1468
imp 8694 89
imp 8695 89
imp 1367 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
= 6124 1879
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 6123 8709
imp 8710 89
imp 8711 89
imp 8704 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 4234 8717
imp 4124 8718
imp 8719 89
imp 6593 8720
imp 8721 89
imp 8722 89
imp 8690 8723
imp 8724 89
imp 8725 123
imp 8689 8726
imp 6570 8727
all 8728
all 8729
all 8730
all 8731
spec 6614 127 6682
spec 8732 549 8733
spec 8653 394 8734
spec 8526 142 8735
spec 8375 17 8736
spec 8235 1 8737
mp 8095 8738 6682
intro 6682
mp 8027 6682 8740
mp 4997 6682 6682
intro 8742
dne 8743
intro 8744
mp 5021 8741 8745
intro 8746
mp 8029 8739 8747
mp 7218 8748 6682
subst 665 1 5 8007 8749
mp 132 6682 8750
intro 8751
gen 8752
mp 7220 7246 8753
intro 8754
dne 8755
intro 8756
intro 8757
intro 8758
gen 8759
gen 8760
gen 8761
mp 6711 7187 8762
intro 8763
intro 8764
intro 8765
intro 8766
intro 8767
gen 8768
gen 8769
gen 8770
gen 8771
gen 8772
gen 8773
mp 6681 6686 8774
intro 8775
imp 2469 3011
imp 8488 206
imp 8778 89
imp 8777 8779
imp 8780 89
imp 8781 206
imp 1718 2676
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 2471 2199
imp 2051 8788
imp 8789 89
imp 8787 8790
imp 8791 89
imp 8792 89
imp 5516 8793
imp 8794 89
imp 8795 89
imp 2188 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 1321 8801
imp 8802 4634
imp 8803 89
imp 8804 206
all 8805
imp 1121 8806
spec 4640 17 6682
spec 8807 394 8808
mp 4669 8809 6682
spec 8782 5 8810
mp 6592 8811 6682
subst 797 5 0 8812 8006
spec 112 1 6682
subst 219 0 5 8813 8814
mp 123 6682 8815
intro 8816
imp 6490 89
imp 2189 776
imp 2549 2192
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 2198 2559
imp 2458 8825
imp 8826 89
imp 8824 8827
imp 8828 89
imp 8829 89
imp 8819 8830
imp 8831 89
imp 8832 89
imp 2534 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 4420 8838
imp 8839 4676
imp 8840 89
imp 2992 2192
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 2198 2929
imp 2922 8847
imp 8848 89
imp 8846 8849
imp 8850 89
imp 8851 89
imp 2190 8852
imp 8853 89
imp 8854 89
imp 2978 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 2469 8860
imp 8861 8779
imp 8862 89
imp 8863 206
spec 4652 394 6682
spec 8864 5 8865
imp 2911 4913
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 1135 2929
imp 2922 8872
imp 8873 89
imp 8871 8874
imp 8875 89
imp 8876 89
imp 4999 8877
imp 8878 89
imp 8879 89
imp 2878 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 2469 8885
imp 8488 776
imp 8887 89
imp 8886 8888
imp 8889 89
= 6124 394
imp 8891 89
all 8892
imp 8893 89
imp 8894 206
= 1971 542
imp 8896 89
all 8897
imp 8898 89
= 4707 1414
imp 4780 3461
imp 8901 89
imp 8902 89
imp 6809 8903
imp 8904 89
imp 8905 89
imp 8900 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8899 8920
imp 8921 89
imp 8895 8922
imp 8923 89
imp 8924 206
= 6124 5
imp 8926 89
all 8927
imp 8928 89
= 3238 17
imp 8930 89
all 8931
imp 8932 89
imp 8933 206
= 25 549
imp 8935 89
all 8936
imp 8937 89
= 3367 1878
imp 3286 3464
imp 8940 89
imp 8941 89
imp 8939 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8938 8956
imp 8957 89
imp 8934 8958
imp 8959 89
imp 8960 206
all 8961
imp 8929 8962
spec 4661 142 6682
spec 8963 127 8964
mp 6485 8965 6682
spec 8925 17 8966
mp 6570 8967 6682
subst 8890 17 0 8968 6682
mp 8841 8866 8969
subst 797 5 0 8970 8006
subst 219 0 5 8971 8814
intro 8972
imp 6055 89
all 8974
imp 8975 89
imp 8976 89
imp 8977 1010
spec 589 127 6682
spec 8978 142 8979
mp 8818 8980 6682
mp 6485 8973 8981
mp 123 6682 8982
intro 8983
imp 6350 89
all 8985
spec 3168 394 6682
imp 3336 89
all 8988
spec 3168 17 6682
= 2220 394
imp 8991 89
all 8992
imp 8993 89
= 59 2479
imp 8995 89
all 8996
imp 8997 89
= 1 2228
imp 1113 8999
imp 8998 9000
all 9001
imp 9002 89
imp 7960 9003
imp 9004 89
+ 2479 1
= 9006 51
imp 9007 89
all 9008
imp 9009 89
imp 9010 796
* 5 7697
s 9012
+ 9013 1
= 9014 1377
imp 9015 89
all 9016
imp 9017 89
+ 1382 9012
= 142 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9018 9024
imp 9025 89
imp 355 9026
imp 1531 9027
all 9028
all 9029
imp 9030 1566
imp 9031 89
imp 9032 89
imp 1367 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 2305
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
= 1107 2479
imp 9047 89
all 9048
imp 9049 89
* 2479 1
= 9051 5
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 2270 9056
imp 9050 9057
imp 9058 89
imp 9046 9059
imp 9060 89
imp 9061 89
imp 2289 9062
imp 9063 89
imp 9064 89
imp 9011 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9005 9070
imp 9005 89
imp 9072 206
imp 9073 89
imp 9071 9074
imp 9075 89
imp 9076 89
all 9077
imp 8804 89
all 9079
imp 9080 89
spec 4666 17 6682
spec 9081 1414 9082
= 2472 542
imp 9084 89
all 9085
imp 9086 89
= 59 2881
imp 9088 89
all 9089
imp 9090 89
= 1 2479
imp 1113 9092
imp 9091 9093
all 9094
imp 9095 89
imp 9050 9096
imp 9097 89
+ 2881 1
= 9099 51
imp 9100 89
all 9101
imp 9102 89
imp 9103 796
* 5 7798
s 9105
+ 9106 1
= 9107 1377
imp 9108 89
all 9109
imp 9110 89
+ 1382 9105
= 142 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9111 9117
imp 9118 89
imp 355 9119
imp 1531 9120
all 9121
all 9122
imp 9123 1566
imp 9124 89
imp 9125 89
imp 1367 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 2305
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
= 1107 2881
imp 9140 89
all 9141
imp 9142 89
* 2881 1
= 9144 5
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 2270 9149
imp 9143 9150
imp 9151 89
imp 9139 9152
imp 9153 89
imp 9154 89
imp 2289 9155
imp 9156 89
imp 9157 89
imp 9104 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9098 9163
imp 9098 89
imp 9165 206
imp 9166 89
imp 9164 9167
imp 9168 89
imp 9169 89
all 9170
spec 9081 1878 9082
= 2873 549
imp 9173 89
all 9174
imp 9175 89
= 59 3287
imp 9177 89
all 9178
imp 9179 89
= 1 2881
imp 1113 9181
imp 9180 9182
all 9183
imp 9184 89
imp 9143 9185
imp 9186 89
+ 3287 1
= 9188 51
imp 9189 89
all 9190
imp 9191 89
imp 9192 796
* 5 8387
s 9194
+ 9195 1
= 9196 1377
imp 9197 89
all 9198
imp 9199 89
+ 1382 9194
= 142 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9200 9206
imp 9207 89
imp 355 9208
imp 1531 9209
all 9210
all 9211
imp 9212 1566
imp 9213 89
imp 9214 89
imp 1367 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 2305
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
= 1107 3287
imp 9229 89
all 9230
imp 9231 89
* 3287 1
= 9233 5
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 2270 9238
imp 9232 9239
imp 9240 89
imp 9228 9241
imp 9242 89
imp 9243 89
imp 2289 9244
imp 9245 89
imp 9246 89
imp 9193 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9187 9252
imp 9187 89
imp 9254 206
imp 9255 89
imp 9253 9256
imp 9257 89
imp 9258 89
all 9259
spec 9081 2228 9082
= 4063 720
imp 9262 89
all 9263
imp 9264 89
= 59 3250
imp 9266 89
all 9267
imp 9268 89
= 1 3287
imp 1113 9270
imp 9269 9271
all 9272
imp 9273 89
imp 9232 9274
imp 9275 89
+ 3250 1
= 9277 51
imp 9278 89
all 9279
imp 9280 89
imp 9281 796
* 2228 394
= 9283 0
imp 9284 796
* 5 8537
s 9286
+ 9287 1
= 9288 1377
imp 9289 89
all 9290
imp 9291 89
+ 1382 9286
= 142 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9292 9298
imp 9299 89
imp 355 9300
imp 1531 9301
all 9302
all 9303
imp 9304 1566
imp 9305 89
imp 9306 89
imp 1367 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
* 2479 542
= 64 9316
imp 9317 89
imp 9315 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
= 1107 3250
imp 9324 89
all 9325
imp 9326 89
imp 9284 89
* 3250 1
= 9329 5
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9328 9334
imp 9327 9335
imp 9336 89
imp 9323 9337
imp 9338 89
imp 9339 89
imp 9285 9340
imp 9341 89
imp 9342 89
imp 9282 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9276 9348
imp 9276 89
imp 9350 206
imp 9351 89
imp 9349 9352
imp 9353 89
imp 9354 89
all 9355
= 9316 0
imp 9357 796
* 2881 549
= 64 9359
imp 9360 89
imp 1718 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9357 89
imp 9367 2199
imp 2051 9368
imp 9369 89
imp 9366 9370
imp 9371 89
imp 9372 89
imp 9358 9373
imp 9374 89
imp 9375 89
imp 2188 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 1321 9381
imp 9382 4634
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
* 1414 127
spec 4666 9388 6682
spec 9387 2479 9389
= 6249 1414
imp 9391 89
all 9392
imp 9393 89
+ 1878 2571
+ 9395 1
+ 1414 2571
= 9396 9397
imp 9398 89
all 9399
imp 9400 89
+ 2228 5
+ 9402 1
+ 1878 5
= 9403 9404
imp 9405 89
all 9406
imp 9407 89
= 7916 1878
imp 9409 89
all 9410
imp 9411 89
imp 9408 9412
+ 2479 5
+ 9414 1
= 9415 18
imp 9416 89
all 9417
imp 9418 89
= 9006 17
imp 9420 89
all 9421
imp 9422 89
imp 9419 9423
all 9424
spec 181 1414 6682
spec 9425 720 9426
spec 9413 18 9427
= 143 9397
imp 9429 89
all 9430
imp 9431 89
= 9396 142
imp 9433 89
all 9434
imp 9435 89
+ 142 127
+ 2228 9437
+ 9438 1
= 9439 394
imp 9440 89
all 9441
imp 9442 89
= 9439 5
imp 9444 89
all 9445
imp 9446 89
imp 8976 9447
imp 9443 9448
+ 720 18
+ 2479 5845
+ 9451 1
= 9452 17
imp 9453 89
all 9454
imp 9455 89
= 9452 5
imp 9457 89
all 9458
imp 9459 89
imp 123 9460
imp 9456 9461
all 9462
+ 1414 18
spec 140 9464 6682
spec 9463 127 9465
spec 9449 9450 9466
= 9464 127
= 9395 1
imp 9469 9447
spec 125 9464 6682
spec 9470 127 9471
= 142 1
+ 5 127
= 9474 1
+ 1414 5
+ 9476 17
+ 1878 17
+ 9478 127
= 9479 1
+ 17 1414
+ 5 9481
= 1 9395
+ 5 17
+ 1414 9484
+ 17 127
+ 1878 9486
= 9487 1
+ 1414 17
+ 5 9489
+ 17 8105
= 9491 25
+ 1 1878
= 6249 9493
spec 15 1414 6682
spec 9494 17 9495
refl 9490
law 9497
subst 9492 9489 9481 9496 9498
+ 1878 25
+ 17 6249
= 9500 9501
+ 2228 8
+ 5 7916
= 9503 9504
all 9505
spec 34 1414 6682
spec 9506 5 9507
spec 9502 17 9508
subst 9488 9490 9482 9499 9509
= 9395 6249
= 128 5533
spec 15 17 6682
spec 9512 5 9513
refl 9464
law 9515
subst 9511 18 9484 9514 9516
subst 9469 9485 9482 9510 9517
subst 9483 9464 9482 9518 9516
+ 5 1414
+ 9520 17
+ 17 1878
+ 9522 127
= 9523 1
+ 9522 1
= 9525 9501
+ 127 8
= 174 9527
all 9528
spec 23 5 6682
spec 9529 1414 9530
spec 9526 17 9531
subst 9524 9490 9482 9499 9532
= 9479 5533
spec 9494 5 9495
refl 9477
law 9536
subst 9534 9476 9520 9535 9537
subst 9480 9521 9482 9533 9538
subst 9480 9482 9464 9519 9539
= 9474 5533
imp 9281 776
imp 1825 9301
all 9543
all 9544
imp 9545 1993
imp 9546 89
imp 9547 89
imp 1367 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 2676
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 2471 9334
imp 9327 9562
imp 9563 89
imp 9561 9564
imp 9565 89
imp 9566 89
imp 2674 9567
imp 9568 89
imp 9569 89
imp 9542 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9276 9575
imp 9350 796
imp 9577 89
imp 9576 9578
imp 9579 89
imp 9281 7622
imp 8616 7622
imp 8043 9301
all 9583
all 9584
= 695 8049
imp 9586 89
all 9587
imp 9588 89
+ 8054 127
= 17 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
imp 9585 9598
imp 9599 89
imp 9600 89
imp 1367 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
= 64 2479
imp 9610 89
imp 9609 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 8616 89
imp 9617 9334
imp 9327 9618
imp 9619 89
imp 9616 9620
imp 9621 89
imp 9622 89
imp 9582 9623
imp 9624 89
imp 9625 89
imp 9581 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9276 9631
imp 9350 7490
imp 9633 89
imp 9632 9634
imp 9635 89
= 59 7591
imp 9637 89
all 9638
imp 9639 89
= 1 3250
imp 1113 9641
imp 9640 9642
all 9643
imp 9644 89
imp 9327 9645
imp 9646 89
+ 7591 1
= 9648 51
imp 9649 89
all 9650
imp 9651 89
imp 9652 776
imp 9357 776
v n21
* 5 9655
s 9656
+ 9657 1
= 9658 1377
imp 9659 89
all 9660
imp 9661 89
+ 1382 9656
= 142 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9662 9668
imp 9669 89
imp 355 9670
imp 1825 9671
all 9672
all 9673
imp 9674 1993
imp 9675 89
imp 9676 89
imp 1367 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 9361
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
= 1107 7591
imp 9691 89
all 9692
imp 9693 89
* 7591 1
= 9695 5
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
imp 9367 9700
imp 9694 9701
imp 9702 89
imp 9690 9703
imp 9704 89
imp 9705 89
imp 9654 9706
imp 9707 89
imp 9708 89
imp 9653 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9647 9714
imp 9647 89
imp 9716 796
imp 9717 89
imp 9715 9718
imp 9719 89
imp 9652 8616
= 2479 0
imp 9722 8616
imp 8110 9671
all 9724
all 9725
= 695 8116
imp 9727 89
all 9728
imp 9729 89
+ 8121 127
= 17 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 89
imp 9726 9739
imp 9740 89
imp 9741 89
imp 1367 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
= 64 2881
imp 9751 89
imp 9750 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9722 89
imp 9758 9700
imp 9694 9759
imp 9760 89
imp 9757 9761
imp 9762 89
imp 9763 89
imp 9723 9764
imp 9765 89
imp 9766 89
imp 9721 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9647 9772
imp 9716 7622
imp 9774 89
imp 9773 9775
imp 9776 89
imp 9652 796
imp 1531 9671
all 9779
all 9780
imp 9781 1566
imp 9782 89
imp 9783 89
imp 1367 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 2913
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 2923 9700
imp 9694 9798
imp 9799 89
imp 9797 9800
imp 9801 89
imp 9802 89
imp 5869 9803
imp 9804 89
imp 9805 89
imp 9778 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9647 9811
imp 9716 206
imp 9813 89
imp 9812 9814
imp 9815 89
= 5 6249
imp 9816 9817
imp 9777 9818
imp 9720 9819
= 59 7697
imp 9821 89
all 9822
imp 9823 89
= 1 7591
imp 1113 9825
imp 9824 9826
all 9827
imp 9828 89
imp 9694 9829
imp 9830 89
+ 7697 1
= 9832 51
imp 9833 89
all 9834
imp 9835 89
imp 9836 1054
= 9359 0
imp 9838 1054
v n22
* 5 9840
s 9841
+ 9842 1
= 9843 1377
imp 9844 89
all 9845
imp 9846 89
+ 1382 9841
= 142 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9847 9853
imp 9854 89
imp 355 9855
imp 1919 9856
all 9857
all 9858
imp 9859 1939
imp 9860 89
imp 9861 89
imp 1367 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
* 3287 720
= 64 9871
imp 9872 89
imp 9870 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
= 1107 7697
imp 9879 89
all 9880
imp 9881 89
imp 9838 89
* 7697 1
= 9884 5
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 9883 9889
imp 9882 9890
imp 9891 89
imp 9878 9892
imp 9893 89
imp 9894 89
imp 9839 9895
imp 9896 89
imp 9897 89
imp 9837 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9831 9903
imp 9831 89
imp 9905 776
imp 9906 89
imp 9904 9907
imp 9908 89
imp 9836 776
= 2881 0
imp 9911 776
imp 1825 9856
all 9913
all 9914
imp 9915 1993
imp 9916 89
imp 9917 89
imp 1367 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
= 64 3287
imp 9927 89
imp 9926 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9911 89
imp 9934 9889
imp 9882 9935
imp 9936 89
imp 9933 9937
imp 9938 89
imp 9939 89
imp 9912 9940
imp 9941 89
imp 9942 89
imp 9910 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9831 9948
imp 9905 796
imp 9950 89
imp 9949 9951
imp 9952 89
imp 9836 796
imp 4069 796
imp 1531 9856
all 9956
all 9957
imp 9958 1566
imp 9959 89
imp 9960 89
imp 1367 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 4115
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 4125 9889
imp 9882 9975
imp 9976 89
imp 9974 9977
imp 9978 89
imp 9979 89
imp 9955 9980
imp 9981 89
imp 9982 89
imp 9954 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9831 9988
imp 9905 206
imp 9990 89
imp 9989 9991
imp 9992 89
imp 9993 2727
imp 9953 9994
imp 9909 9995
all 9996
= 59 7798
imp 9998 89
all 9999
imp 10000 89
= 1 7697
imp 1113 10002
imp 10001 10003
all 10004
imp 10005 89
imp 9882 10006
imp 10007 89
+ 7798 1
= 10009 51
imp 10010 89
all 10011
imp 10012 89
imp 10013 1054
= 9871 0
imp 10015 1054
v n23
* 5 10017
s 10018
+ 10019 1
= 10020 1377
imp 10021 89
all 10022
imp 10023 89
+ 1382 10018
= 142 10025
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 10024 10030
imp 10031 89
imp 355 10032
imp 1919 10033
all 10034
all 10035
imp 10036 1939
imp 10037 89
imp 10038 89
imp 1367 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
* 3250 1414
= 64 10048
imp 10049 89
imp 10047 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
= 1107 7798
imp 10056 89
all 10057
imp 10058 89
imp 10015 89
* 7798 1
= 10061 5
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10060 10066
imp 10059 10067
imp 10068 89
imp 10055 10069
imp 10070 89
imp 10071 89
imp 10016 10072
imp 10073 89
imp 10074 89
imp 10014 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10008 10080
imp 10008 89
imp 10082 776
imp 10083 89
imp 10081 10084
imp 10085 89
imp 10013 776
= 3287 0
imp 10088 776
imp 1825 10033
all 10090
all 10091
imp 10092 1993
imp 10093 89
imp 10094 89
imp 1367 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
= 64 3250
imp 10104 89
imp 10103 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10088 89
imp 10111 10066
imp 10059 10112
imp 10113 89
imp 10110 10114
imp 10115 89
imp 10116 89
imp 10089 10117
imp 10118 89
imp 10119 89
imp 10087 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10008 10125
imp 10082 796
imp 10127 89
imp 10126 10128
imp 10129 89
imp 10013 796
imp 1531 10033
all 10132
all 10133
imp 10134 1566
imp 10135 89
imp 10136 89
imp 1367 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 7393
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 7399 10066
imp 10059 10151
imp 10152 89
imp 10150 10153
imp 10154 89
imp 10155 89
imp 7361 10156
imp 10157 89
imp 10158 89
imp 10131 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10008 10164
imp 10082 206
imp 10166 89
imp 10165 10167
imp 10168 89
imp 10169 2727
imp 10130 10170
imp 10086 10171
all 10172
all 10173
imp 7622 89
= 59 8387
imp 10176 89
all 10177
imp 10178 89
= 1 7798
imp 1113 10180
imp 10179 10181
all 10182
imp 10183 89
imp 10059 10184
imp 10185 89
+ 8387 1
= 10187 51
imp 10188 89
all 10189
imp 10190 89
imp 10191 1054
* 3250 142
= 10193 0
imp 10194 1054
v n24
* 5 10196
s 10197
+ 10198 1
= 10199 1377
imp 10200 89
all 10201
imp 10202 89
+ 1382 10197
= 142 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10203 10209
imp 10210 89
imp 355 10211
imp 1919 10212
all 10213
all 10214
imp 10215 1939
imp 10216 89
imp 10217 89
imp 1367 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
* 7591 394
= 64 10227
imp 10228 89
imp 10226 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
= 1107 8387
imp 10235 89
all 10236
imp 10237 89
imp 10194 89
* 8387 1
= 10240 5
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10239 10245
imp 10238 10246
imp 10247 89
imp 10234 10248
imp 10249 89
imp 10250 89
imp 10195 10251
imp 10252 89
imp 10253 89
imp 10192 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10186 10259
imp 10186 89
imp 10261 776
imp 10262 89
imp 10260 10263
imp 10264 89
imp 10191 776
= 3250 0
imp 10267 776
imp 1825 10212
all 10269
all 10270
imp 10271 1993
imp 10272 89
imp 10273 89
imp 1367 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
= 64 7591
imp 10283 89
imp 10282 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10267 89
imp 10290 10245
imp 10238 10291
imp 10292 89
imp 10289 10293
imp 10294 89
imp 10295 89
imp 10268 10296
imp 10297 89
imp 10298 89
imp 10266 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10186 10304
imp 10261 796
imp 10306 89
imp 10305 10307
imp 10308 89
imp 10191 796
imp 1531 10212
all 10311
all 10312
imp 10313 1566
imp 10314 89
imp 10315 89
imp 1367 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 2305
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 2270 10245
imp 10238 10330
imp 10331 89
imp 10329 10332
imp 10333 89
imp 10334 89
imp 2289 10335
imp 10336 89
imp 10337 89
imp 10310 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10186 10343
imp 10261 206
imp 10345 89
imp 10344 10346
imp 10347 89
imp 10348 2727
imp 10309 10349
imp 10265 10350
all 10351
all 10352
all 10353
imp 207 10354
imp 9617 10355
= 59 8537
imp 10357 89
all 10358
imp 10359 89
= 1 8387
imp 1113 10361
imp 10360 10362
all 10363
imp 10364 89
imp 10238 10365
imp 10366 89
+ 8537 1
= 10368 51
imp 10369 89
all 10370
imp 10371 89
imp 10372 1054
v n25
* 5 10374
s 10375
+ 10376 1
= 10377 1377
imp 10378 89
all 10379
imp 10380 89
+ 1382 10375
= 142 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10381 10387
imp 10388 89
imp 355 10389
imp 1919 10390
all 10391
all 10392
imp 10393 1939
imp 10394 89
imp 10395 89
imp 1367 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 2654
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
= 1107 8537
imp 10410 89
all 10411
imp 10412 89
* 8537 1
= 10414 5
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 2623 10419
imp 10413 10420
imp 10421 89
imp 10409 10422
imp 10423 89
imp 10424 89
imp 2652 10425
imp 10426 89
imp 10427 89
imp 10373 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10367 10433
imp 10367 89
imp 10435 776
imp 10436 89
imp 10434 10437
imp 10438 89
imp 10372 776
imp 1825 10390
all 10441
all 10442
imp 10443 1993
imp 10444 89
imp 10445 89
imp 1367 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 2676
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 2471 10419
imp 10413 10460
imp 10461 89
imp 10459 10462
imp 10463 89
imp 10464 89
imp 2674 10465
imp 10466 89
imp 10467 89
imp 10440 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10367 10473
imp 10435 796
imp 10475 89
imp 10474 10476
imp 10477 89
imp 10372 796
imp 1531 10390
all 10480
all 10481
imp 10482 1566
imp 10483 89
imp 10484 89
imp 1367 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 2305
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 2270 10419
imp 10413 10499
imp 10500 89
imp 10498 10501
imp 10502 89
imp 10503 89
imp 2289 10504
imp 10505 89
imp 10506 89
imp 10479 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10367 10512
imp 10435 206
imp 10514 89
imp 10513 10515
imp 10516 89
imp 10517 2727
imp 10478 10518
imp 10439 10519
all 10520
all 10521
all 10522
imp 207 10523
imp 1135 10524
all 10525
spec 4693 2881 6682
spec 10526 1878 10527
spec 10356 142 10528
= 0 1878
spec 6716 1878 6717
= 8626 2479
imp 10532 89
all 10533
imp 10534 89
imp 10535 7622
= 9006 2881
imp 10537 89
all 10538
imp 10539 89
+ 3250 127
= 10541 7591
= 184 9655
imp 10543 89
all 10544
imp 10545 89
imp 10546 3104
all 10547
all 10548
s 8387
* 10550 5
s 10551
= 3258 10552
imp 10553 89
all 10554
imp 10555 89
* 1 10552
+ 10557 394
= 17 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10556 10563
imp 10564 89
imp 10565 89
imp 10549 10566
imp 10567 89
imp 10568 89
imp 1367 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
= 592 8547
imp 10578 89
all 10579
imp 10580 89
+ 8552 142
= 17 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10581 10587
imp 10588 89
imp 10589 89
imp 8544 10590
imp 10591 89
imp 10592 89
imp 1367 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
* 59 3287
= 10602 17
imp 10603 89
imp 3336 10604
imp 10605 89
imp 10606 89
imp 10601 10607
imp 10608 89
imp 10609 89
imp 10577 10610
imp 10611 89
imp 10612 89
imp 10542 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10540 10627
imp 10628 89
imp 10536 10629
imp 10630 89
= 9099 3287
imp 10632 89
all 10633
imp 10634 89
+ 8047 1
= 10636 2881
imp 10637 89
all 10638
imp 10639 89
imp 10640 206
+ 7591 127
= 10642 7697
= 184 9840
imp 10644 89
all 10645
imp 10646 89
imp 10647 3104
all 10648
all 10649
s 8537
* 10651 5
s 10652
= 3258 10653
imp 10654 89
all 10655
imp 10656 89
* 1 10653
+ 10658 394
= 17 10659
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 10657 10664
imp 10665 89
imp 10666 89
imp 10650 10667
imp 10668 89
imp 10669 89
imp 1367 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
= 592 10552
imp 10679 89
all 10680
imp 10681 89
+ 10557 142
= 17 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 10682 10688
imp 10689 89
imp 10690 89
imp 10549 10691
imp 10692 89
imp 10693 89
imp 1367 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 3461
imp 10703 89
imp 10704 89
imp 10678 10705
imp 10706 89
imp 10707 89
imp 10643 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10635 10722
imp 10723 89
imp 10641 10724
imp 10725 89
imp 10726 259
imp 10635 10727
= 25 3250
imp 10729 89
all 10730
imp 10731 89
+ 8114 1
= 10733 17
imp 10734 89
all 10735
imp 10736 89
imp 10737 206
= 3367 7798
= 184 10017
imp 10740 89
all 10741
imp 10742 89
imp 10743 3104
all 10744
all 10745
s 9655
* 10747 5
s 10748
= 3258 10749
imp 10750 89
all 10751
imp 10752 89
* 1 10749
+ 10754 394
= 17 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
imp 10762 89
imp 10746 10763
imp 10764 89
imp 10765 89
imp 1367 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 3464
imp 10775 89
imp 10776 89
imp 10739 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10732 10791
imp 10792 89
imp 10738 10793
imp 10794 89
imp 10795 259
imp 10732 10796
all 10797
spec 3489 2479 6682
spec 10798 2228 10799
spec 10728 1878 10800
mp 10540 10801 6682
mp 10631 10802 6682
mp 7627 10531 10803
refl 1878
law 10805
subst 8999 1878 0 6682 10806
mp 10530 10804 10807
intro 10808
mp 10175 10529 10809
= 0 142
spec 6716 142 6717
= 3238 6212
imp 10813 89
all 10814
imp 10815 89
+ 6217 549
= 17 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10816 10822
imp 10823 89
imp 10824 89
imp 6210 10825
imp 10826 89
imp 10827 89
imp 1367 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
= 695 4755
imp 10837 89
all 10838
imp 10839 89
+ 4760 127
= 17 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10840 10846
imp 10847 89
imp 10848 89
imp 4752 10849
imp 10850 89
imp 10851 89
imp 1367 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10860 259
spec 3220 549 6682
spec 10861 142 10862
mp 10836 10863 6682
mp 4234 10812 10864
refl 142
law 10866
subst 2762 142 0 6682 10867
mp 10811 10865 10868
intro 10869
mp 2270 10810 10870
spec 10174 1 10871
spec 9997 1414 10872
spec 9820 5 10873
mp 9354 10874 6682
mp 9636 10875 6682
mp 9580 10876 6682
refl 42
law 10878
subst 9541 1 9476 10877 10879
subst 9475 9477 9464 9540 10880
imp 9281 1054
imp 1919 9301
all 10883
all 10884
imp 10885 1939
imp 10886 89
imp 10887 89
imp 1367 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 2913
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 2923 9334
imp 9327 10902
imp 10903 89
imp 10901 10904
imp 10905 89
imp 10906 89
imp 2880 10907
imp 10908 89
imp 10909 89
imp 10882 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 9276 10915
imp 9350 776
imp 10917 89
imp 10916 10918
imp 10919 89
imp 9281 2226
* 9283 542
= 10922 0
imp 10923 2226
imp 3407 9301
all 10925
all 10926
imp 10927 4102
imp 10928 89
imp 10929 89
imp 1367 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
* 9316 549
= 64 10939
imp 10940 89
imp 10938 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10923 89
imp 10947 9334
imp 9327 10948
imp 10949 89
imp 10946 10950
imp 10951 89
imp 10952 89
imp 10924 10953
imp 10954 89
imp 10955 89
imp 10921 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 9276 10961
imp 9350 1054
imp 10963 89
imp 10962 10964
imp 10965 89
imp 9652 2470
= 10939 0
imp 10968 2470
imp 3372 9671
all 10970
all 10971
imp 10972 6287
imp 10973 89
imp 10974 89
imp 1367 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
* 9359 720
= 64 10984
imp 10985 89
imp 10983 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10968 89
imp 10992 9700
imp 9694 10993
imp 10994 89
imp 10991 10995
imp 10996 89
imp 10997 89
imp 10969 10998
imp 10999 89
imp 11000 89
imp 10967 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 9647 11006
imp 9716 2226
imp 11008 89
imp 11007 11009
imp 11010 89
imp 9792 4115
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 4125 9700
imp 9694 11017
imp 11018 89
imp 11016 11019
imp 11020 89
imp 11021 89
imp 9955 11022
imp 11023 89
imp 11024 89
imp 9778 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 9647 11030
imp 11031 9814
imp 11032 89
= 142 8
imp 11033 11034
imp 9720 11035
imp 11011 11036
imp 9836 2879
= 10984 0
imp 11039 2879
imp 6207 9856
all 11041
all 11042
imp 11043 6226
imp 11044 89
imp 11045 89
imp 1367 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
* 9871 1414
= 64 11055
imp 11056 89
imp 11054 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11039 89
imp 11063 9889
imp 9882 11064
imp 11065 89
imp 11062 11066
imp 11067 89
imp 11068 89
imp 11040 11069
imp 11070 89
imp 11071 89
imp 11038 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 9831 11077
imp 9905 2470
imp 11079 89
imp 11078 11080
imp 11081 89
imp 9838 776
imp 9926 9873
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 9892
imp 11089 89
imp 11090 89
imp 11083 11091
imp 11092 89
imp 11093 89
imp 9910 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 9831 11099
imp 11100 9951
imp 11101 89
imp 9969 7393
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 7399 9889
imp 9882 11108
imp 11109 89
imp 11107 11110
imp 11111 89
imp 11112 89
imp 7361 11113
imp 11114 89
imp 11115 89
imp 9954 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 9831 11121
imp 11122 9991
imp 11123 89
= 394 8
imp 11124 11125
imp 11102 11126
imp 11082 11127
all 11128
= 11055 0
imp 11130 1054
* 10048 1878
= 64 11132
imp 11133 89
imp 10047 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11130 89
imp 11140 10066
imp 10059 11141
imp 11142 89
imp 11139 11143
imp 11144 89
imp 11145 89
imp 11131 11146
imp 11147 89
imp 11148 89
imp 10014 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 10008 11154
imp 11155 10084
imp 11156 89
imp 10015 776
imp 10103 10050
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 10069
imp 11164 89
imp 11165 89
imp 11158 11166
imp 11167 89
imp 11168 89
imp 10087 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 10008 11174
imp 11175 10128
imp 11176 89
imp 10145 7523
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 7529 10066
imp 10059 11183
imp 11184 89
imp 11182 11185
imp 11186 89
imp 11187 89
imp 7491 11188
imp 11189 89
imp 11190 89
imp 10131 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 10008 11196
imp 11197 10167
imp 11198 89
imp 11199 2727
imp 11177 11200
imp 11157 11201
all 11202
all 11203
* 1878 142
= 11205 0
imp 11206 89
* 10048 142
= 11208 0
imp 11209 1054
* 7591 1878
* 11211 394
= 64 11212
imp 11213 89
imp 10226 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11209 89
imp 11220 10245
imp 10238 11221
imp 11222 89
imp 11219 11223
imp 11224 89
imp 11225 89
imp 11210 11226
imp 11227 89
imp 11228 89
imp 10192 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 10186 11234
imp 11235 10263
imp 11236 89
= 10048 0
imp 11238 776
= 64 11211
imp 11240 89
imp 10282 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11238 89
imp 11247 10245
imp 10238 11248
imp 11249 89
imp 11246 11250
imp 11251 89
imp 11252 89
imp 11239 11253
imp 11254 89
imp 11255 89
imp 10266 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 10186 11261
imp 11262 10307
imp 11263 89
imp 11264 10349
imp 11237 11265
all 11266
all 11267
all 11268
imp 207 11269
imp 9328 11270
spec 10526 11205 10527
spec 11271 394 11272
= 0 11205
= 246 9283
imp 11275 89
all 11276
imp 11277 89
spec 6716 11205 6717
* 2479 5
= 246 11280
imp 11281 89
all 11282
imp 11283 89
imp 259 11284
imp 8621 11285
spec 266 1878 6682
spec 11286 142 11287
mp 7627 11288 10803
mp 4234 11289 10864
mp 11278 11279 11290
= 1 9283
refl 11205
law 11293
subst 11292 11205 0 6682 11294
mp 11274 11291 11295
intro 11296
mp 11207 11273 11297
= 0 394
spec 6716 394 6717
= 6029 8049
imp 11301 89
all 11302
imp 11303 89
+ 8054 720
= 17 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
imp 11312 89
imp 8046 11313
imp 11314 89
imp 11315 89
imp 1367 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 8113 9739
imp 11325 89
imp 11326 89
imp 1367 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 259
spec 3220 2228 6682
spec 11336 394 11337
mp 11324 11338 6682
mp 6081 11300 11339
refl 394
law 11341
subst 4414 394 0 6682 11342
mp 11299 11340 11343
intro 11344
mp 2471 11298 11345
spec 11204 127 11346
spec 11129 1 11347
spec 11037 17 11348
imp 10983 4913
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 1135 9700
imp 9694 11355
imp 11356 89
imp 11354 11357
imp 11358 89
imp 11359 89
imp 6255 11360
imp 11361 89
imp 11362 89
imp 10967 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 9647 11368
imp 11369 11009
imp 11370 89
* 11205 394
= 1 10922
+ 2479 7591
= 184 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 3104
all 11379
all 11380
+ 1878 3287
s 11382
* 11383 5
s 11384
= 7197 11385
imp 11386 89
all 11387
imp 11388 89
* 1 11385
+ 11390 1414
= 17 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 11389 11396
imp 11397 89
imp 11398 89
imp 11381 11399
imp 11400 89
imp 11401 89
imp 1367 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
+ 720 2479
s 11411
+ 11412 1
= 11413 2479
imp 11414 89
all 11415
imp 11416 89
imp 11417 7622
= 9006 11411
imp 11419 89
all 11420
imp 11421 89
+ 2228 3250
= 10541 11423
+ 7591 8537
= 184 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 3104
all 11430
all 11431
+ 3287 7798
s 11433
* 11434 5
s 11435
= 3258 11436
imp 11437 89
all 11438
imp 11439 89
* 1 11436
+ 11441 394
= 17 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11440 11447
imp 11448 89
imp 11449 89
imp 11432 11450
imp 11451 89
imp 11452 89
imp 1367 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 10610
imp 11462 89
imp 11463 89
imp 11424 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11422 11478
imp 11479 89
imp 11418 11480
imp 11481 89
+ 1414 2881
s 11483
+ 11484 1
= 11485 2881
imp 11486 89
all 11487
imp 11488 89
imp 11489 8616
= 9099 11483
imp 11491 89
all 11492
imp 11493 89
= 10642 11374
+ 7697 9655
= 184 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 3104
all 11501
all 11502
+ 3250 8387
s 11504
* 11505 5
s 11506
= 3258 11507
imp 11508 89
all 11509
imp 11510 89
* 1 11507
+ 11512 394
= 17 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 11511 11518
imp 11519 89
imp 11520 89
imp 11503 11521
imp 11522 89
imp 11523 89
imp 1367 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
* 59 3250
= 11533 17
imp 11534 89
imp 3336 11535
imp 11536 89
imp 11537 89
imp 10702 11538
imp 11539 89
imp 11540 89
imp 11532 11541
imp 11542 89
imp 11543 89
imp 11495 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11494 11558
imp 11559 89
imp 11490 11560
imp 11561 89
= 6029 4755
imp 11563 89
all 11564
imp 11565 89
+ 4760 720
= 17 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 11574 89
imp 4752 11575
imp 11576 89
imp 11577 89
imp 1367 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
= 7197 8116
imp 11587 89
all 11588
imp 11589 89
+ 8121 1414
= 17 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11590 11596
imp 11597 89
imp 11598 89
imp 8113 11599
imp 11600 89
imp 11601 89
imp 1367 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
+ 2881 7697
= 184 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 3104
all 11616
all 11617
s 11423
* 11619 5
s 11620
= 695 11621
imp 11622 89
all 11623
imp 11624 89
* 1 11621
+ 11626 127
= 17 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11625 11632
imp 11633 89
imp 11634 89
imp 11618 11635
imp 11636 89
imp 11637 89
imp 1367 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
= 10922 1
imp 11646 11647
imp 11610 11648
imp 11586 11649
imp 11562 11650
+ 11383 1
= 11652 3287
imp 11653 89
all 11654
imp 11655 89
imp 11656 9722
= 9188 11382
imp 11658 89
all 11659
imp 11660 89
+ 7697 127
= 11662 11611
+ 7798 9840
= 184 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 3104
all 11669
all 11670
s 11425
* 11672 5
s 11673
= 3258 11674
imp 11675 89
all 11676
imp 11677 89
* 1 11674
+ 11679 394
= 17 11680
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 11678 11685
imp 11686 89
imp 11687 89
imp 11671 11688
imp 11689 89
imp 11690 89
imp 1367 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
= 592 10653
imp 11700 89
all 11701
imp 11702 89
+ 10658 142
= 17 11704
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11703 11709
imp 11710 89
imp 11711 89
imp 10650 11712
imp 11713 89
imp 11714 89
imp 1367 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
* 59 7591
= 11724 17
imp 11725 89
imp 3336 11726
imp 11727 89
imp 11728 89
imp 11723 11729
imp 11730 89
imp 11731 89
imp 11699 11732
imp 11733 89
imp 11734 89
imp 11663 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11661 11749
imp 11750 89
imp 11657 11751
imp 11752 89
= 7197 3297
imp 11754 89
all 11755
imp 11756 89
+ 3302 1414
= 17 11758
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 11757 11763
imp 11764 89
imp 11765 89
imp 3294 11766
imp 11767 89
imp 11768 89
imp 1367 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
= 592 8256
imp 11778 89
all 11779
imp 11780 89
+ 8261 142
= 17 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11781 11787
imp 11788 89
imp 11789 89
imp 8253 11790
imp 11791 89
imp 11792 89
imp 1367 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
= 184 11433
imp 11802 89
all 11803
imp 11804 89
imp 11805 3104
all 11806
all 11807
s 11374
* 11809 5
s 11810
= 695 11811
imp 11812 89
all 11813
imp 11814 89
* 1 11811
+ 11816 127
= 17 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11815 11822
imp 11823 89
imp 11824 89
imp 11808 11825
imp 11826 89
imp 11827 89
imp 1367 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
* 9316 5
= 11837 1
imp 11836 11838
imp 11801 11839
imp 11777 11840
imp 11753 11841
all 11842
+ 11619 1
= 11844 3250
imp 11845 89
all 11846
imp 11847 89
imp 11848 9911
= 9277 11423
imp 11850 89
all 11851
imp 11852 89
+ 7798 127
= 11854 11433
+ 8387 10017
= 184 11856
imp 11857 89
all 11858
imp 11859 89
imp 11860 3104
all 11861
all 11862
s 11496
* 11864 5
s 11865
= 3258 11866
imp 11867 89
all 11868
imp 11869 89
* 1 11866
+ 11871 394
= 17 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11870 11877
imp 11878 89
imp 11879 89
imp 11863 11880
imp 11881 89
imp 11882 89
imp 1367 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
= 592 10749
imp 11892 89
all 11893
imp 11894 89
+ 10754 142
= 17 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
imp 11903 89
imp 10746 11904
imp 11905 89
imp 11906 89
imp 1367 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
* 59 7697
= 11916 17
imp 11917 89
imp 3336 11918
imp 11919 89
imp 11920 89
imp 11915 11921
imp 11922 89
imp 11923 89
imp 11891 11924
imp 11925 89
imp 11926 89
imp 11855 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11853 11941
imp 11942 89
imp 11849 11943
imp 11944 89
= 592 8397
imp 11946 89
all 11947
imp 11948 89
+ 8402 142
= 17 11950
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11949 11955
imp 11956 89
imp 11957 89
imp 8394 11958
imp 11959 89
imp 11960 89
imp 1367 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
= 184 11504
imp 11970 89
all 11971
imp 11972 89
imp 11973 3104
all 11974
all 11975
s 11611
* 11977 5
s 11978
= 695 11979
imp 11980 89
all 11981
imp 11982 89
* 1 11979
+ 11984 127
= 17 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11983 11990
imp 11991 89
imp 11992 89
imp 11976 11993
imp 11994 89
imp 11995 89
imp 1367 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
* 2881 17
* 12005 5
= 12006 1
imp 12004 12007
imp 11969 12008
imp 3286 12009
imp 11945 12010
all 12011
all 12012
+ 11809 1
= 12014 7591
imp 12015 89
all 12016
imp 12017 89
imp 12018 1054
= 9648 11374
imp 12020 89
all 12021
imp 12022 89
+ 8387 127
= 12024 11504
+ 8537 10196
= 184 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 3104
all 12031
all 12032
s 11664
* 12034 5
s 12035
= 3258 12036
imp 12037 89
all 12038
imp 12039 89
* 1 12036
+ 12041 394
= 17 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 12040 12047
imp 12048 89
imp 12049 89
imp 12033 12050
imp 12051 89
imp 12052 89
imp 1367 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
= 184 10196
imp 12062 89
all 12063
imp 12064 89
imp 12065 3104
all 12066
all 12067
s 9840
* 12069 5
s 12070
= 592 12071
imp 12072 89
all 12073
imp 12074 89
* 1 12071
+ 12076 142
= 17 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12075 12082
imp 12083 89
imp 12084 89
imp 12068 12085
imp 12086 89
imp 12087 89
imp 1367 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 4786
imp 12097 89
imp 12098 89
imp 12061 12099
imp 12100 89
imp 12101 89
imp 12025 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12023 12116
imp 12117 89
imp 12019 12118
imp 12119 89
= 695 11436
imp 12121 89
all 12122
imp 12123 89
+ 11441 127
= 17 12125
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 12124 12130
imp 12131 89
imp 12132 89
imp 11432 12133
imp 12134 89
imp 12135 89
imp 1367 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 4900
imp 10601 12145
imp 8074 12146
imp 12120 12147
all 12148
all 12149
all 12150
+ 2881 394
s 12152
+ 12153 1
= 12154 394
imp 12155 89
all 12156
imp 12157 89
imp 12158 1054
= 1971 12152
imp 12160 89
all 12161
imp 12162 89
+ 7591 720
= 4707 12164
+ 9655 2881
= 184 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 3104
all 12171
all 12172
+ 8387 2228
s 12174
* 12175 5
s 12176
= 3258 12177
imp 12178 89
all 12179
imp 12180 89
* 1 12177
+ 12182 394
= 17 12183
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 12181 12188
imp 12189 89
imp 12190 89
imp 12173 12191
imp 12192 89
imp 12193 89
imp 1367 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 4789
imp 12203 89
imp 12204 89
imp 12165 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12163 12219
imp 12220 89
imp 12159 12221
imp 12222 89
+ 7697 1414
= 184 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 3104
all 12229
all 12230
+ 3250 549
s 12232
* 12233 5
s 12234
= 695 12235
imp 12236 89
all 12237
imp 12238 89
* 1 12235
+ 12240 127
= 17 12241
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 12239 12246
imp 12247 89
imp 12248 89
imp 12231 12249
imp 12250 89
imp 12251 89
imp 1367 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 4900
imp 4861 12261
imp 8141 12262
imp 12223 12263
all 12264
all 12265
all 12266
all 12267
spec 4909 549 6682
spec 12268 2228 12269
spec 12151 1878 12270
spec 12013 142 12271
spec 11843 394 12272
spec 11651 542 12273
= 7 2881
imp 12275 89
all 12276
imp 12277 89
imp 12278 8616
= 9099 5
imp 12280 89
all 12281
imp 12282 89
= 10642 142
= 3258 1925
imp 12285 89
all 12286
imp 12287 89
+ 1930 394
= 17 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12288 12294
imp 12295 89
imp 12296 89
imp 4837 12297
imp 12298 89
imp 12299 89
imp 1367 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 11541
imp 12309 89
imp 12310 89
imp 12284 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12283 12325
imp 12326 89
imp 12279 12327
imp 12328 89
+ 549 2228
= 2881 1
+ 2228 549
+ 1 2479
= 9006 12333
spec 15 2228 6682
spec 12334 549 12335
+ 2479 720
= 1 12337
refl 12332
law 12339
subst 12338 12332 2479 6682 12340
subst 12331 12332 12330 12336 12341
subst 12329 2479 12330 12342 6682
mp 11482 12274 12343
mp 10836 12344 6682
mp 11324 12345 6682
imp 541 3104
all 12347
all 12348
* 313 5
s 12350
= 7370 12351
imp 12352 89
all 12353
imp 12354 89
* 1 12351
+ 12356 1878
= 17 12357
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 12355 12362
imp 12363 89
imp 12364 89
imp 12349 12365
imp 12366 89
imp 12367 89
imp 1367 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
subst 12376 2479 12330 12342 6682
mp 11410 12346 12377
refl 11372
law 12379
subst 11373 11372 542 12378 12380
subst 11371 542 11372 12381 6682
mp 10966 11349 12382
mp 9354 12383 6682
mp 10920 12384 6682
subst 9473 42 9464 10881 12385
subst 4991 127 9464 12386 7177
mp 9468 9472 12387
mp 9436 9467 12388
+ 2571 1414
+ 12390 1
= 12391 9397
imp 12392 89
all 12393
imp 12394 89
= 143 12390
imp 12396 89
all 12397
imp 12398 89
+ 9437 1878
= 1971 12400
imp 12401 89
all 12402
imp 12403 89
+ 12400 1
= 12405 5
imp 12406 89
all 12407
imp 12408 89
imp 12409 8976
imp 12404 12410
= 2220 5
imp 12412 89
all 12413
imp 12414 89
imp 123 12415
imp 6054 12416
all 12417
+ 18 720
spec 140 127 6682
spec 12418 12419 12420
spec 12411 9450 12421
imp 9192 7360
imp 9722 7360
= 246 2881
imp 12425 89
all 12426
imp 12427 89
imp 3291 9209
all 12429
all 12430
= 695 3297
imp 12432 89
all 12433
imp 12434 89
+ 3302 127
= 17 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 12435 12441
imp 12442 89
imp 12443 89
imp 12431 12444
imp 12445 89
imp 12446 89
imp 1367 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
= 8 3287
imp 12456 89
all 12457
imp 12458 89
= 10636 6256
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 12459 12464
imp 12465 89
imp 12466 89
imp 12455 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12428 12472
imp 9232 12473
imp 12474 89
imp 12424 12475
imp 12476 89
imp 12477 89
imp 12423 12478
imp 12479 89
imp 9652 1054
imp 1919 9671
all 12482
all 12483
imp 12484 1939
imp 12485 89
imp 12486 89
imp 1367 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 4913
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 11357
imp 12501 89
imp 12502 89
imp 4999 12503
imp 12504 89
imp 12505 89
imp 12481 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 9647 12511
imp 9716 776
imp 12513 89
imp 12512 12514
imp 12515 89
imp 12516 89
imp 10860 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 9652 2226
imp 3407 9671
all 12524
all 12525
imp 12526 4102
imp 12527 89
imp 12528 89
imp 1367 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 4913
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 11357
imp 12543 89
imp 12544 89
imp 5076 12545
imp 12546 89
imp 12547 89
imp 12523 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 9647 12553
imp 9716 1054
imp 12555 89
imp 12554 12556
imp 12557 89
imp 12558 89
imp 11335 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
= 695 8256
imp 12565 89
all 12566
imp 12567 89
+ 8261 127
= 17 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12568 12574
imp 12575 89
imp 12576 89
imp 8253 12577
imp 12578 89
imp 12579 89
imp 1367 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 11371 89
imp 12588 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
s 12337
= 9099 12595
imp 12596 89
all 12597
imp 12598 89
+ 2881 1414
s 12600
= 9188 12601
imp 12602 89
all 12603
imp 12604 89
= 695 8397
imp 12606 89
all 12607
imp 12608 89
+ 8402 127
= 17 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12609 12615
imp 12616 89
imp 12617 89
imp 8394 12618
imp 12619 89
imp 12620 89
imp 1367 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 796 2879
imp 11054 4913
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 1135 9889
imp 9882 12636
imp 12637 89
imp 12635 12638
imp 12639 89
imp 12640 89
imp 12630 12641
imp 12642 89
imp 12643 89
imp 11038 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 9831 12649
imp 12650 11080
imp 12651 89
imp 12652 89
imp 12629 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 9836 2470
imp 3372 9856
all 12660
all 12661
imp 12662 6287
imp 12663 89
imp 12664 89
imp 1367 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 4913
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 12638
imp 12679 89
imp 12680 89
imp 6255 12681
imp 12682 89
imp 12683 89
imp 12659 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 9831 12689
imp 9905 2226
imp 12691 89
imp 12690 12692
imp 12693 89
imp 12694 89
imp 12588 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 3294 12444
imp 12701 89
imp 12702 89
imp 1367 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 9836 2226
imp 3407 9856
all 12713
all 12714
imp 12715 4102
imp 12716 89
imp 12717 89
imp 1367 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12726 4913
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12731 12638
imp 12732 89
imp 12733 89
imp 5076 12734
imp 12735 89
imp 12736 89
imp 12712 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 9831 12742
imp 9905 1054
imp 12744 89
imp 12743 12745
imp 12746 89
imp 12747 89
imp 12711 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 9281 206
imp 9911 206
= 246 3287
imp 12756 89
all 12757
imp 12758 89
imp 713 9301
all 12760
all 12761
imp 12762 1468
imp 12763 89
imp 12764 89
imp 1367 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
= 8 3250
imp 12774 89
all 12775
imp 12776 89
= 10733 7922
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
imp 12777 12782
imp 12783 89
imp 12784 89
imp 12773 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12759 12790
imp 9327 12791
imp 12792 89
imp 12755 12793
imp 12794 89
imp 12795 89
imp 12754 12796
imp 12797 89
+ 9437 5
= 1971 12799
imp 12800 89
all 12801
imp 12802 89
imp 12798 12803
imp 12753 12804
imp 12700 12805
imp 12658 12806
imp 12605 12807
+ 3287 1878
s 12809
= 9277 12810
imp 12811 89
all 12812
imp 12813 89
= 695 8547
imp 12815 89
all 12816
imp 12817 89
+ 8552 127
= 17 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 12818 12824
imp 12825 89
imp 12826 89
imp 8544 12827
imp 12828 89
imp 12829 89
imp 1367 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 10013 4069
imp 796 4069
imp 4749 10033
all 12841
all 12842
imp 12843 10849
imp 12844 89
imp 12845 89
imp 1367 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 4913
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 1135 10066
imp 10059 12860
imp 12861 89
imp 12859 12862
imp 12863 89
imp 12864 89
imp 12840 12865
imp 12866 89
imp 12867 89
imp 12839 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 10008 12873
imp 10082 2879
imp 12875 89
imp 12874 12876
imp 12877 89
imp 12878 89
imp 12838 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 10013 2879
imp 6207 10033
all 12886
all 12887
imp 12888 6226
imp 12889 89
imp 12890 89
imp 1367 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 4913
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 12862
imp 12905 89
imp 12906 89
imp 12630 12907
imp 12908 89
imp 12909 89
imp 12885 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 10008 12915
imp 10082 2470
imp 12917 89
imp 12916 12918
imp 12919 89
imp 12920 89
imp 12629 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
= 695 3261
imp 12927 89
all 12928
imp 12929 89
+ 3266 127
= 17 12931
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 12930 12936
imp 12937 89
imp 12938 89
imp 3257 12939
imp 12940 89
imp 12941 89
imp 1367 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 10047 4913
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 12862
imp 12956 89
imp 12957 89
imp 4999 12958
imp 12959 89
imp 12960 89
imp 10014 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 10008 12966
imp 12967 10084
imp 12968 89
imp 12969 89
imp 12950 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 9652 206
imp 10088 206
= 246 3250
imp 12978 89
all 12979
imp 12980 89
imp 713 9671
all 12982
all 12983
imp 12984 1468
imp 12985 89
imp 12986 89
imp 1367 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
= 8 7591
imp 12996 89
all 12997
imp 12998 89
+ 8254 1
= 13000 9012
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12999 13005
imp 13006 89
imp 13007 89
imp 12995 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 12981 13013
imp 9694 13014
imp 13015 89
imp 12977 13016
imp 13017 89
imp 13018 89
imp 12976 13019
imp 13020 89
+ 394 17
+ 13022 5
= 2220 13023
imp 13024 89
all 13025
imp 13026 89
imp 13021 13027
imp 12975 13028
imp 12926 13029
imp 12884 13030
imp 12814 13031
all 13032
+ 3250 2228
s 13034
= 9648 13035
imp 13036 89
all 13037
imp 13038 89
= 695 10552
imp 13040 89
all 13041
imp 13042 89
+ 10557 127
= 17 13044
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 13043 13049
imp 13050 89
imp 13051 89
imp 10549 13052
imp 13053 89
imp 13054 89
imp 1367 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 10191 7360
imp 796 7360
imp 3291 10212
all 13066
all 13067
imp 13068 12444
imp 13069 89
imp 13070 89
imp 1367 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 4913
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 1135 10245
imp 10238 13085
imp 13086 89
imp 13084 13087
imp 13088 89
imp 13089 89
imp 13065 13090
imp 13091 89
imp 13092 89
imp 13064 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 10186 13098
imp 10261 4069
imp 13100 89
imp 13099 13101
imp 13102 89
imp 13103 89
imp 13063 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 10191 2226
imp 3407 10212
all 13111
all 13112
imp 13113 4102
imp 13114 89
imp 13115 89
imp 1367 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 4913
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 13087
imp 13130 89
imp 13131 89
imp 5076 13132
imp 13133 89
imp 13134 89
imp 13110 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 10186 13140
imp 10261 1054
imp 13142 89
imp 13141 13143
imp 13144 89
imp 13145 89
imp 12838 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 8046 9598
imp 13152 89
imp 13153 89
imp 1367 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 10226 4913
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 13087
imp 13168 89
imp 13169 89
imp 4999 13170
imp 13171 89
imp 13172 89
imp 10192 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 10186 13178
imp 13179 10263
imp 13180 89
imp 13181 89
imp 13162 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 9836 206
imp 10267 206
= 246 7591
imp 13190 89
all 13191
imp 13192 89
imp 713 9856
all 13194
all 13195
imp 13196 1468
imp 13197 89
imp 13198 89
imp 1367 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
= 8 7697
imp 13208 89
all 13209
imp 13210 89
+ 8395 1
= 13212 9105
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 13211 13217
imp 13218 89
imp 13219 89
imp 13207 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13193 13225
imp 9882 13226
imp 13227 89
imp 13189 13228
imp 13229 89
imp 13230 89
imp 13188 13231
imp 13232 89
= 2472 6463
imp 13234 89
all 13235
imp 13236 89
imp 13233 13237
imp 13187 13238
imp 13151 13239
imp 13109 13240
imp 13039 13241
all 13242
all 13243
+ 7591 2479
s 13245
= 9832 13246
imp 13247 89
all 13248
imp 13249 89
= 695 10653
imp 13251 89
all 13252
imp 13253 89
+ 10658 127
= 17 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 13254 13260
imp 13261 89
imp 13262 89
imp 10650 13263
imp 13264 89
imp 13265 89
imp 1367 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 10372 2470
imp 3372 10390
all 13276
all 13277
imp 13278 6287
imp 13279 89
imp 13280 89
imp 1367 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 4913
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 1135 10419
imp 10413 13295
imp 13296 89
imp 13294 13297
imp 13298 89
imp 13299 89
imp 6255 13300
imp 13301 89
imp 13302 89
imp 13275 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 10367 13308
imp 10435 2226
imp 13310 89
imp 13309 13311
imp 13312 89
imp 13313 89
imp 13274 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 10372 2226
imp 3407 10390
all 13321
all 13322
imp 13323 4102
imp 13324 89
imp 13325 89
imp 1367 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 4913
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 13297
imp 13340 89
imp 13341 89
imp 5076 13342
imp 13343 89
imp 13344 89
imp 13320 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 10367 13350
imp 10435 1054
imp 13352 89
imp 13351 13353
imp 13354 89
imp 13355 89
imp 13063 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 10404 4913
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 13297
imp 13367 89
imp 13368 89
imp 4999 13369
imp 13370 89
imp 13371 89
imp 10373 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 10367 13377
imp 13378 10437
imp 13379 89
imp 13380 89
imp 11335 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 10013 206
= 7591 0
imp 13388 206
= 246 7697
imp 13390 89
all 13391
imp 13392 89
imp 713 10033
all 13394
all 13395
imp 13396 1468
imp 13397 89
imp 13398 89
imp 1367 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
= 8 7798
imp 13408 89
all 13409
imp 13410 89
+ 8545 1
= 13412 9194
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 13411 13417
imp 13418 89
imp 13419 89
imp 13407 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13393 13425
imp 10059 13426
imp 13427 89
imp 13389 13428
imp 13429 89
imp 13430 89
imp 13387 13431
imp 13432 89
imp 13433 6467
imp 13386 13434
imp 13361 13435
imp 13319 13436
imp 13250 13437
all 13438
all 13439
all 13440
+ 7697 394
s 13442
= 10009 13443
imp 13444 89
all 13445
imp 13446 89
= 695 10749
imp 13448 89
all 13449
imp 13450 89
+ 10754 127
= 17 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13451 13457
imp 13458 89
imp 13459 89
imp 10746 13460
imp 13461 89
imp 13462 89
imp 1367 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
= 59 9655
imp 13472 89
all 13473
imp 13474 89
= 1 8537
imp 1113 13476
imp 13475 13477
all 13478
imp 13479 89
imp 10413 13480
imp 13481 89
+ 9655 1
= 13483 51
imp 13484 89
all 13485
imp 13486 89
imp 13487 2470
v n26
* 5 13489
s 13490
+ 13491 1
= 13492 1377
imp 13493 89
all 13494
imp 13495 89
+ 1382 13490
= 142 13497
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
imp 13496 13502
imp 13503 89
imp 355 13504
imp 3372 13505
all 13506
all 13507
imp 13508 6287
imp 13509 89
imp 13510 89
imp 1367 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 4913
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
= 1107 9655
imp 13525 89
all 13526
imp 13527 89
* 9655 1
= 13529 5
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 1135 13534
imp 13528 13535
imp 13536 89
imp 13524 13537
imp 13538 89
imp 13539 89
imp 6255 13540
imp 13541 89
imp 13542 89
imp 13488 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13482 13548
imp 13482 89
imp 13550 2226
imp 13551 89
imp 13549 13552
imp 13553 89
imp 13554 89
imp 13471 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13487 2226
imp 3407 13505
all 13562
all 13563
imp 13564 4102
imp 13565 89
imp 13566 89
imp 1367 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 4913
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 13537
imp 13581 89
imp 13582 89
imp 5076 13583
imp 13584 89
imp 13585 89
imp 13561 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13482 13591
imp 13550 1054
imp 13593 89
imp 13592 13594
imp 13595 89
imp 13596 89
imp 13274 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13487 1054
imp 1919 13505
all 13604
all 13605
imp 13606 1939
imp 13607 89
imp 13608 89
imp 1367 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 4913
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 13537
imp 13623 89
imp 13624 89
imp 4999 13625
imp 13626 89
imp 13627 89
imp 13603 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13482 13633
imp 13550 776
imp 13635 89
imp 13634 13636
imp 13637 89
imp 13638 89
imp 5074 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 10191 206
= 7697 0
imp 13646 206
= 246 7798
imp 13648 89
all 13649
imp 13650 89
imp 713 10212
all 13652
all 13653
imp 13654 1468
imp 13655 89
imp 13656 89
imp 1367 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
= 8 8387
imp 13666 89
all 13667
imp 13668 89
+ 10550 1
= 13670 9286
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 13669 13675
imp 13676 89
imp 13677 89
imp 13665 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13651 13683
imp 10238 13684
imp 13685 89
imp 13647 13686
imp 13687 89
imp 13688 89
imp 13645 13689
imp 13690 89
imp 13691 6467
imp 13644 13692
imp 13602 13693
imp 13560 13694
imp 13447 13695
all 13696
all 13697
all 13698
all 13699
= 10187 4696
imp 13701 89
all 13702
imp 13703 89
= 695 12071
imp 13705 89
all 13706
imp 13707 89
+ 12076 127
= 17 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13708 13714
imp 13715 89
imp 13716 89
imp 12068 13717
imp 13718 89
imp 13719 89
imp 1367 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
= 59 9840
imp 13729 89
all 13730
imp 13731 89
= 1 9655
imp 1113 13733
imp 13732 13734
all 13735
imp 13736 89
imp 13528 13737
imp 13738 89
+ 9840 1
= 13740 51
imp 13741 89
all 13742
imp 13743 89
imp 13744 2470
v n27
* 5 13746
s 13747
+ 13748 1
= 13749 1377
imp 13750 89
all 13751
imp 13752 89
+ 1382 13747
= 142 13754
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 13753 13759
imp 13760 89
imp 355 13761
imp 3372 13762
all 13763
all 13764
imp 13765 6287
imp 13766 89
imp 13767 89
imp 1367 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13776 4913
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
= 1107 9840
imp 13782 89
all 13783
imp 13784 89
* 9840 1
= 13786 5
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 1135 13791
imp 13785 13792
imp 13793 89
imp 13781 13794
imp 13795 89
imp 13796 89
imp 6255 13797
imp 13798 89
imp 13799 89
imp 13745 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13739 13805
imp 13739 89
imp 13807 2226
imp 13808 89
imp 13806 13809
imp 13810 89
imp 13811 89
imp 13728 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 13744 2226
imp 3407 13762
all 13819
all 13820
imp 13821 4102
imp 13822 89
imp 13823 89
imp 1367 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 4913
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13837 13794
imp 13838 89
imp 13839 89
imp 5076 13840
imp 13841 89
imp 13842 89
imp 13818 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13739 13848
imp 13807 1054
imp 13850 89
imp 13849 13851
imp 13852 89
imp 13853 89
imp 6350 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13744 1054
imp 1919 13762
all 13861
all 13862
imp 13863 1939
imp 13864 89
imp 13865 89
imp 1367 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13874 4913
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 13794
imp 13880 89
imp 13881 89
imp 4999 13882
imp 13883 89
imp 13884 89
imp 13860 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13739 13890
imp 13807 776
imp 13892 89
imp 13891 13893
imp 13894 89
imp 13895 89
imp 5074 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 10372 206
= 7798 0
imp 13903 206
= 246 8387
imp 13905 89
all 13906
imp 13907 89
imp 713 10390
all 13909
all 13910
imp 13911 1468
imp 13912 89
imp 13913 89
imp 1367 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
= 8 8537
imp 13923 89
all 13924
imp 13925 89
+ 10651 1
= 13927 9656
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
imp 13926 13932
imp 13933 89
imp 13934 89
imp 13922 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13908 13940
imp 10413 13941
imp 13942 89
imp 13904 13943
imp 13944 89
imp 13945 89
imp 13902 13946
imp 13947 89
imp 13948 6467
imp 13901 13949
imp 13859 13950
imp 13817 13951
imp 13704 13952
all 13953
all 13954
all 13955
all 13956
all 13957
= 59 10017
imp 13959 89
all 13960
imp 13961 89
= 1 9840
imp 1113 13963
imp 13962 13964
all 13965
imp 13966 89
imp 13785 13967
imp 13968 89
+ 10017 1
= 13970 51
imp 13971 89
all 13972
imp 13973 89
imp 13974 2470
v n28
* 5 13976
s 13977
+ 13978 1
= 13979 1377
imp 13980 89
all 13981
imp 13982 89
+ 1382 13977
= 142 13984
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 13983 13989
imp 13990 89
imp 355 13991
imp 3372 13992
all 13993
all 13994
imp 13995 6287
imp 13996 89
imp 13997 89
imp 1367 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 14006 4913
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
= 1107 10017
imp 14012 89
all 14013
imp 14014 89
* 10017 1
= 14016 5
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 1135 14021
imp 14015 14022
imp 14023 89
imp 14011 14024
imp 14025 89
imp 14026 89
imp 6255 14027
imp 14028 89
imp 14029 89
imp 13975 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 13969 14035
imp 13969 89
imp 14037 2226
imp 14038 89
imp 14036 14039
imp 14040 89
imp 14041 89
imp 6237 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 13974 2226
imp 3407 13992
all 14049
all 14050
imp 14051 4102
imp 14052 89
imp 14053 89
imp 1367 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 4913
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 14024
imp 14068 89
imp 14069 89
imp 5076 14070
imp 14071 89
imp 14072 89
imp 14048 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 13969 14078
imp 14037 1054
imp 14080 89
imp 14079 14081
imp 14082 89
imp 14083 89
imp 6350 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 13974 1054
imp 1919 13992
all 14091
all 14092
imp 14093 1939
imp 14094 89
imp 14095 89
imp 1367 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 4913
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 14024
imp 14110 89
imp 14111 89
imp 4999 14112
imp 14113 89
imp 14114 89
imp 14090 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 13969 14120
imp 14037 776
imp 14122 89
imp 14121 14123
imp 14124 89
imp 14125 89
imp 5074 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 13487 206
imp 713 13505
all 14133
all 14134
imp 14135 1468
imp 14136 89
imp 14137 89
imp 1367 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
= 6029 9841
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 6028 14151
imp 14152 89
imp 14153 89
imp 14146 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 5844 14159
imp 13528 14160
imp 14161 89
imp 5883 14162
imp 14163 89
imp 14164 89
imp 14132 14165
imp 14166 89
imp 14167 6467
imp 14131 14168
imp 14089 14169
imp 14047 14170
imp 6203 14171
all 14172
all 14173
all 14174
all 14175
all 14176
all 14177
spec 6480 2881 6682
mp 9276 14179 6682
spec 14178 2479 14180
spec 13958 2228 14181
spec 13700 549 14182
spec 13441 127 14183
spec 13244 17 14184
spec 13033 5 14185
spec 12808 720 14186
= 8 12601
imp 14188 89
all 14189
imp 14190 89
spec 117 12332 6682
subst 14191 12332 2479 6682 14192
mp 12599 14187 14193
imp 10938 4115
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 4125 9334
imp 9327 14200
imp 14201 89
imp 14199 14202
imp 14203 89
imp 14204 89
imp 4070 14205
imp 14206 89
imp 14207 89
imp 10921 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 9276 14213
imp 14214 10964
imp 14215 89
imp 14216 89
imp 11610 14217
imp 14218 89
spec 12592 542 6682
mp 11610 6682 6682
mp 14216 14221 6682
intro 14222
mp 14219 14220 14223
intro 14224
mp 12594 14194 14225
imp 10920 89
imp 11324 14227
imp 14228 89
spec 12562 394 6682
mp 11324 6682 6682
mp 10920 14231 6682
intro 14232
mp 14229 14230 14233
intro 14234
mp 12564 14226 14235
imp 9580 89
imp 10836 14237
imp 14238 89
spec 12520 142 6682
mp 10836 6682 6682
mp 9580 14241 6682
intro 14242
mp 14239 14240 14243
intro 14244
mp 12522 14236 14245
mp 12480 14246 6682
mp 12399 12422 14247
= 12419 9450
= 12390 1
imp 14250 12409
spec 125 12419 6682
spec 14251 9450 14252
+ 17 720
+ 5 14254
= 1 9397
= 9397 1
+ 720 9484
+ 1414 9486
= 14259 1
+ 720 17
+ 5 14261
+ 17 3248
= 14263 25
+ 1 1414
= 4063 14265
spec 15 720 6682
spec 14266 17 14267
refl 14262
law 14269
subst 14264 14261 14254 14268 14270
+ 1414 25
+ 17 4063
= 14272 14273
+ 1878 8
+ 5 6249
= 14275 14276
all 14277
spec 34 720 6682
spec 14278 5 14279
spec 14274 17 14280
subst 14260 14262 14255 14271 14281
= 9397 4063
refl 9450
law 14284
subst 14283 18 9484 9514 14285
subst 14257 14258 14255 14282 14286
subst 14256 9450 14255 14287 14285
+ 9484 720
+ 9486 1
+ 17 128
= 14290 14291
spec 9529 17 9530
spec 14292 720 14293
= 12390 14265
refl 12419
law 14296
subst 14295 18 9484 9514 14297
subst 14250 14289 14255 14294 14298
subst 14250 14255 9450 14288 14299
mp 14249 14253 14300
mp 12395 14248 14301
mp 9432 12389 14302
mp 9401 9428 14303
mp 9394 6682 14304
intro 14305
gen 14306
mp 9356 9390 14307
intro 14308
dne 14309
mp 9265 6682 14310
intro 14311
gen 14312
mp 9260 9261 14313
intro 14314
dne 14315
mp 9176 6682 14316
intro 14317
gen 14318
mp 9171 9172 14319
intro 14320
dne 14321
mp 9087 6682 14322
intro 14323
gen 14324
mp 9078 9083 14325
intro 14326
dne 14327
mp 8994 6682 14328
intro 14329
gen 14330
mp 8989 8990 14331
intro 14332
dne 14333
mp 6163 6682 14334
intro 14335
gen 14336
mp 8986 8987 14337
intro 14338
dne 14339
mp 147 6682 14340
intro 14341
gen 14342
mp 8986 8987 14343
intro 14344
dne 14345
mp 132 6682 14346
intro 14347
gen 14348
mp 6489 6682 14349
intro 14350
dne 14351
mp 123 6682 14352
intro 14353
mp 8818 8984 14354
intro 14355
dne 14356
mp 123 6682 14357
intro 14358
mp 4669 8817 14359
intro 14360
dne 14361
intro 14362
intro 14363
intro 14364
gen 14365
gen 14366
gen 14367
gen 14368
gen 14369
gen 14370
mp 6615 8776 14371
intro 14372
imp 7920 2470
imp 3372 7937
all 14375
all 14376
imp 14377 6287
imp 14378 89
imp 14379 89
imp 1367 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 4913
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 1135 7966
imp 7960 14394
imp 14395 89
imp 14393 14396
imp 14397 89
imp 14398 89
imp 6255 14399
imp 14400 89
imp 14401 89
imp 14374 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 7894 14407
imp 7894 89
imp 14409 2226
imp 14410 89
imp 14408 14411
imp 14412 89
imp 14413 89
imp 6237 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 7920 2226
imp 3407 7937
all 14421
all 14422
imp 14423 4102
imp 14424 89
imp 14425 89
imp 1367 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 4913
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 14396
imp 14440 89
imp 14441 89
imp 5076 14442
imp 14443 89
imp 14444 89
imp 14420 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 7894 14450
imp 14409 1054
imp 14452 89
imp 14451 14453
imp 14454 89
imp 14455 89
imp 6350 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 7920 1054
imp 1919 7937
all 14463
all 14464
imp 14465 1939
imp 14466 89
imp 14467 89
imp 1367 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 4913
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14481 14396
imp 14482 89
imp 14483 89
imp 4999 14484
imp 14485 89
imp 14486 89
imp 14462 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 7894 14492
imp 14409 776
imp 14494 89
imp 14493 14495
imp 14496 89
imp 14497 89
imp 5074 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
= 6029 1879
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 6028 14508
imp 14509 89
imp 14510 89
imp 8704 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 5844 14516
imp 4124 14517
imp 14518 89
imp 5883 14519
imp 14520 89
imp 14521 89
imp 8690 14522
imp 14523 89
imp 14524 6467
imp 14503 14525
imp 14461 14526
imp 14419 14527
imp 6203 14528
all 14529
all 14530
all 14531
all 14532
all 14533
all 14534
imp 409 14535
all 14536
all 14537
= 7 6
imp 14539 89
all 14540
imp 14541 89
= 7 183
imp 14543 89
all 14544
imp 14545 89
imp 14546 14535
imp 9010 2470
imp 3372 9027
all 14549
all 14550
imp 14551 6287
imp 14552 89
imp 14553 89
imp 1367 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
imp 14562 4913
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 1135 9056
imp 9050 14568
imp 14569 89
imp 14567 14570
imp 14571 89
imp 14572 89
imp 6255 14573
imp 14574 89
imp 14575 89
imp 14548 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 9005 14581
imp 9072 2226
imp 14583 89
imp 14582 14584
imp 14585 89
imp 14586 89
imp 6237 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 9010 2226
imp 3407 9027
all 14594
all 14595
imp 14596 4102
imp 14597 89
imp 14598 89
imp 1367 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 14607 4913
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14612 14570
imp 14613 89
imp 14614 89
imp 5076 14615
imp 14616 89
imp 14617 89
imp 14593 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 9005 14623
imp 9072 1054
imp 14625 89
imp 14624 14626
imp 14627 89
imp 14628 89
imp 6350 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 9010 1054
imp 1919 9027
all 14636
all 14637
imp 14638 1939
imp 14639 89
imp 14640 89
imp 1367 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 14649 4913
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 14654 14570
imp 14655 89
imp 14656 89
imp 4999 14657
imp 14658 89
imp 14659 89
imp 14635 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 9005 14665
imp 9072 776
imp 14667 89
imp 14666 14668
imp 14669 89
imp 14670 89
imp 5074 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 6253 206
imp 713 6271
all 14678
all 14679
imp 14680 1468
imp 14681 89
imp 14682 89
imp 1367 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
= 6029 2229
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
imp 6028 14696
imp 14697 89
imp 14698 89
imp 14691 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 5844 14704
imp 6307 14705
imp 14706 89
imp 5883 14707
imp 14708 89
imp 14709 89
imp 14677 14710
imp 14711 89
imp 14712 6467
imp 14676 14713
imp 14634 14714
imp 14592 14715
imp 6203 14716
all 14717
all 14718
all 14719
all 14720
all 14721
all 14722
imp 409 14723
all 14724
spec 14725 208 6682
spec 14547 1 14726
spec 107 208 6682
mp 14542 14727 14728
gen 14729
intro 14730
all 14547
imp 14537 14732
all 14733
imp 3995 6478
all 14735
ind 14537
spec 196 1 6682
imp 112 201
imp 1371 14739
= 695 5
imp 14741 89
all 14742
imp 14743 89
imp 123 14744
imp 3456 14745
all 14746
spec 140 208 6682
spec 14747 0 14748
spec 14740 1 14749
mp 3995 14750 6682
mp 112 14751 8814
mp 195 14738 14752
intro 14753
dne 14754
intro 14755
gen 14756
mp 14736 14737 14757
= 7 2228
imp 14759 89
all 14760
imp 14761 89
* 1878 5
+ 14763 1
= 14764 720
imp 14765 89
imp 14762 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 7495 14771
imp 14772 89
imp 8358 14773
imp 14774 89
imp 14775 89
all 14776
= 762 1414
imp 14778 89
imp 453 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 255 14784
imp 14785 89
imp 987 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
spec 995 542 6682
spec 14791 720 14792
+ 9437 17
= 1971 14794
imp 14795 89
all 14796
imp 14797 89
imp 9103 776
imp 1825 9120
all 14800
all 14801
imp 14802 1993
imp 14803 89
imp 14804 89
imp 1367 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 4913
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 1135 9149
imp 9143 14819
imp 14820 89
imp 14818 14821
imp 14822 89
imp 14823 89
imp 4911 14824
imp 14825 89
imp 14826 89
imp 14799 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 9098 14832
imp 9165 796
imp 14834 89
imp 14833 14835
imp 14836 89
imp 14837 89
imp 3207 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
spec 4948 1 6682
spec 4947 1414 14846
+ 5845 127
= 2220 14848
imp 14849 89
all 14850
imp 14851 89
= 7197 2228
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
= 7916 1414
imp 14858 89
all 14859
imp 14860 89
+ 11280 1
= 14862 1414
imp 14863 89
imp 12278 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 8621 14869
imp 14870 89
imp 8617 14871
imp 14872 89
imp 14873 89
all 14874
= 762 1878
imp 14876 89
imp 453 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 255 14882
imp 14883 89
imp 987 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
spec 995 549 6682
spec 14889 1878 14890
+ 4695 142
= 2472 14892
imp 14893 89
all 14894
imp 14895 89
imp 9722 206
= 7 3287
imp 14898 89
all 14899
imp 14900 89
* 2881 5
+ 14902 1
= 14903 1414
imp 14904 89
imp 14901 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 12428 14910
imp 14911 89
imp 14897 14912
imp 14913 89
imp 14914 89
all 14915
spec 14889 2228 14890
+ 2585 394
= 2873 14918
imp 14919 89
all 14920
imp 14921 89
imp 9685 4913
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 14927 11357
imp 14928 89
imp 14929 89
imp 4911 14930
imp 14931 89
imp 14932 89
imp 9653 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 9647 14938
imp 14939 9718
imp 14940 89
imp 14941 89
imp 3336 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 4990 4939
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
spec 4948 5 6682
spec 14957 2479 14958
+ 4870 542
= 4063 14960
imp 14961 89
all 14962
imp 14963 89
imp 9926 4913
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 12638
imp 14970 89
imp 14971 89
imp 4911 14972
imp 14973 89
imp 14974 89
imp 9910 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 9831 14980
imp 14981 9951
imp 14982 89
imp 14983 89
imp 3336 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
spec 14957 2881 14958
+ 2577 549
= 6249 14993
imp 14994 89
all 14995
imp 14996 89
= 6029 9012
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 6028 15002
imp 15003 89
imp 15004 89
imp 12995 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 5844 15010
imp 9694 15011
imp 15012 89
imp 5883 15013
imp 15014 89
imp 15015 89
imp 12976 15016
imp 15017 89
imp 15018 89
all 15019
= 695 9105
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 294 15025
imp 15026 89
imp 15027 89
imp 13207 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 255 15033
imp 9882 15034
imp 15035 89
imp 987 15036
imp 15037 89
imp 15038 89
imp 13188 15039
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
spec 3884 3287 6682
spec 15044 394 15045
+ 4862 720
= 7916 15047
imp 15048 89
all 15049
imp 15050 89
+ 542 549
+ 15052 1
= 15053 15047
imp 15054 89
all 15055
imp 15056 89
= 7916 15052
imp 15058 89
all 15059
imp 15060 89
+ 549 720
= 9006 15062
imp 15063 89
all 15064
imp 15065 89
+ 15062 1
= 15067 5
imp 15068 89
all 15069
imp 15070 89
= 9006 5
imp 15072 89
all 15073
imp 15074 89
imp 15071 15075
imp 15066 15076
= 9099 17
imp 15078 89
all 15079
imp 15080 89
imp 123 12283
imp 15081 15082
all 15083
+ 394 542
spec 140 1878 6682
spec 15084 15085 15086
spec 15077 14993 15087
= 1878 15085
= 2228 1
imp 15090 15075
spec 125 1878 6682
spec 15091 15085 15092
imp 6237 12879
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 10013 9722
imp 796 9722
imp 8250 10033
all 15101
all 15102
imp 15103 12577
imp 15104 89
imp 15105 89
imp 1367 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 4913
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 12862
imp 15120 89
imp 15121 89
imp 15100 15122
imp 15123 89
imp 15124 89
imp 15099 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 10008 15130
imp 10082 8616
imp 15132 89
imp 15131 15133
imp 15134 89
imp 15135 89
imp 12629 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 10191 9911
imp 796 9911
imp 8391 10212
all 15144
all 15145
imp 15146 12618
imp 15147 89
imp 15148 89
imp 1367 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15157 4913
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 13087
imp 15163 89
imp 15164 89
imp 15143 15165
imp 15166 89
imp 15167 89
imp 15142 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 10186 15173
imp 10261 9722
imp 15175 89
imp 15174 15176
imp 15177 89
imp 15178 89
imp 12838 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 10282 4913
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 13087
imp 15190 89
imp 15191 89
imp 4911 15192
imp 15193 89
imp 15194 89
imp 10266 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 10186 15200
imp 15201 10307
imp 15202 89
imp 15203 89
imp 10860 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
+ 1 549
= 2228 15210
imp 15209 15211
imp 15184 15212
imp 13063 13381
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 10454 4913
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15223 13297
imp 15224 89
imp 15225 89
imp 4911 15226
imp 15227 89
imp 15228 89
imp 10440 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
imp 10367 15234
imp 15235 10476
imp 15236 89
imp 15237 89
imp 12711 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
+ 1 720
= 5 15244
imp 15243 15245
imp 15218 15246
all 15247
imp 10267 2879
= 7 7697
imp 15250 89
all 15251
imp 15252 89
* 7591 549
+ 15254 1
= 15255 3287
imp 15256 89
imp 15253 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 13193 15262
imp 15263 89
imp 15249 15264
imp 15265 89
= 7 7798
imp 15267 89
all 15268
imp 15269 89
* 7697 5
+ 15271 1
= 15272 3250
imp 15273 89
imp 15270 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 13393 15279
imp 15280 89
imp 13389 15281
imp 15282 89
imp 13274 13639
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 13487 776
imp 1825 13505
all 15290
all 15291
imp 15292 1993
imp 15293 89
imp 15294 89
imp 1367 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15303 4913
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 13537
imp 15309 89
imp 15310 89
imp 4911 15311
imp 15312 89
imp 15313 89
imp 15289 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 13482 15319
imp 13550 796
imp 15321 89
imp 15320 15322
imp 15323 89
imp 15324 89
imp 3336 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15330 5773
imp 15288 15331
all 15332
all 15333
imp 15283 15334
imp 10008 15335
= 7 8387
imp 15337 89
all 15338
imp 15339 89
* 7798 5
+ 15341 1
= 15342 17
imp 15343 89
imp 15340 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 13651 15349
imp 15350 89
imp 13647 15351
imp 15352 89
imp 4990 13896
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 13744 776
imp 1825 13762
all 15360
all 15361
imp 15362 1993
imp 15363 89
imp 15364 89
imp 1367 15365
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 15373 4913
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 13794
imp 15379 89
imp 15380 89
imp 4911 15381
imp 15382 89
imp 15383 89
imp 15359 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 13739 15389
imp 13807 796
imp 15391 89
imp 15390 15392
imp 15393 89
imp 15394 89
imp 3336 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 5773
imp 15358 15401
all 15402
all 15403
imp 15353 15404
imp 10186 15405
all 15406
spec 5798 3250 6682
spec 15407 2881 15408
spec 15336 542 15409
mp 9831 15410 6682
mp 15266 15411 6682
spec 15248 1878 15412
spec 15213 394 15413
mp 15141 15414 6682
mp 15098 15415 6682
mp 15089 15093 15416
mp 15061 15088 15417
+ 6463 5846
+ 15419 1
= 15420 15047
imp 15421 89
all 15422
imp 15423 89
= 15053 15419
imp 15425 89
all 15426
imp 15427 89
+ 14794 4696
= 15067 15429
imp 15430 89
all 15431
imp 15432 89
+ 15429 1
= 15434 5
imp 15435 89
all 15436
imp 15437 89
imp 15438 15071
imp 15433 15439
+ 720 1414
+ 15441 1
= 15442 17
imp 15443 89
all 15444
imp 15445 89
= 15442 5
imp 15447 89
all 15448
imp 15449 89
imp 123 15450
imp 15446 15451
all 15452
s 9437
+ 19 15454
spec 140 15085 6682
spec 15453 15455 15456
spec 15440 14993 15457
= 2472 5846
imp 15459 89
all 15460
imp 15461 89
= 2220 6463
imp 15463 89
all 15464
imp 15465 89
= 2472 14794
imp 15467 89
all 15468
imp 15469 89
= 2873 5
imp 15471 89
all 15472
imp 15473 89
+ 14794 5
= 15067 15475
imp 15476 89
all 15477
imp 15478 89
imp 15474 15479
imp 15470 15480
= 2873 14848
imp 15482 89
all 15483
imp 15484 89
+ 14261 1
+ 14848 5
= 15486 15487
imp 15488 89
all 15489
imp 15490 89
imp 123 15491
imp 15485 15492
all 15493
= 4063 127
imp 15495 89
all 15496
imp 15497 89
+ 9489 1
= 15499 150
imp 15500 89
all 15501
imp 15502 89
imp 123 15503
imp 15498 15504
all 15505
all 15506
spec 159 394 6682
spec 15507 19 15508
spec 15494 542 15509
spec 15481 15454 15510
imp 4990 12970
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 10013 2226
imp 3407 10033
all 15518
all 15519
imp 15520 4102
imp 15521 89
imp 15522 89
imp 1367 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 4913
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 15536 12862
imp 15537 89
imp 15538 89
imp 5076 15539
imp 15540 89
imp 15541 89
imp 15517 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 10008 15547
imp 10082 1054
imp 15549 89
imp 15548 15550
imp 15551 89
imp 15552 89
imp 5074 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
= 2873 4696
imp 15559 89
all 15560
imp 15561 89
imp 10860 13104
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 10191 2470
imp 3372 10212
all 15569
all 15570
imp 15571 6287
imp 15572 89
imp 15573 89
imp 1367 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 4913
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15587 13087
imp 15588 89
imp 15589 89
imp 6255 15590
imp 15591 89
imp 15592 89
imp 15568 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 10186 15598
imp 10261 2226
imp 15600 89
imp 15599 15601
imp 15602 89
imp 15603 89
imp 6350 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 5074 13146
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
= 7197 9105
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 7196 15619
imp 15620 89
imp 15621 89
imp 13207 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 7192 15627
imp 9882 15628
imp 15629 89
imp 7188 15630
imp 15631 89
imp 15632 89
imp 13188 15633
imp 15634 89
= 2472 12799
imp 15636 89
all 15637
imp 15638 89
imp 15635 15639
imp 15614 15640
imp 15609 15641
imp 15567 15642
imp 15562 15643
= 4063 2586
imp 15645 89
all 15646
imp 15647 89
imp 10372 7490
imp 796 7490
imp 3254 10390
all 15651
all 15652
imp 15653 12939
imp 15654 89
imp 15655 89
imp 1367 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 4913
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 15669 13297
imp 15670 89
imp 15671 89
imp 15650 15672
imp 15673 89
imp 15674 89
imp 15649 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 10367 15680
imp 10435 7360
imp 15682 89
imp 15681 15683
imp 15684 89
imp 15685 89
imp 12711 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 10372 2879
imp 6207 10390
all 15693
all 15694
imp 15695 6226
imp 15696 89
imp 15697 89
imp 1367 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 15706 4913
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 15711 13297
imp 15712 89
imp 15713 89
imp 12630 15714
imp 15715 89
imp 15716 89
imp 15692 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 10367 15722
imp 10435 2470
imp 15724 89
imp 15723 15725
imp 15726 89
imp 15727 89
imp 6237 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 6350 13381
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
= 7370 9194
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 7369 15743
imp 15744 89
imp 15745 89
imp 13407 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 7365 15751
imp 10059 15752
imp 15753 89
imp 8219 15754
imp 15755 89
imp 15756 89
imp 13387 15757
imp 15758 89
= 2873 13023
imp 15760 89
all 15761
imp 15762 89
imp 15759 15763
imp 15738 15764
imp 15733 15765
imp 15691 15766
imp 15648 15767
all 15768
= 6249 4871
imp 15770 89
all 15771
imp 15772 89
imp 13487 7622
imp 796 7622
imp 8043 13505
all 15776
all 15777
imp 15778 9598
imp 15779 89
imp 15780 89
imp 1367 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 15789 4913
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15794 13537
imp 15795 89
imp 15796 89
imp 15775 15797
imp 15798 89
imp 15799 89
imp 15774 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 13482 15805
imp 13550 7490
imp 15807 89
imp 15806 15808
imp 15809 89
imp 15810 89
imp 12950 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 10860 13597
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 6237 13639
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
= 7500 9286
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 7499 15831
imp 15832 89
imp 15833 89
imp 13665 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 7495 15839
imp 10238 15840
imp 15841 89
imp 8358 15842
imp 15843 89
imp 15844 89
imp 13645 15845
imp 15846 89
= 4063 6463
imp 15848 89
all 15849
imp 15850 89
imp 15847 15851
imp 15826 15852
imp 15821 15853
imp 15816 15854
imp 15773 15855
all 15856
all 15857
s 2577
= 7916 15859
imp 15860 89
all 15861
imp 15862 89
imp 13162 13812
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 12711 13854
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 10860 13896
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
= 7632 9656
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 7631 15883
imp 15884 89
imp 15885 89
imp 13922 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 7627 15891
imp 10413 15892
imp 15893 89
imp 8494 15894
imp 15895 89
imp 15896 89
imp 13902 15897
imp 15898 89
imp 15899 6467
imp 15878 15900
imp 15873 15901
imp 15868 15902
imp 15863 15903
all 15904
all 15905
all 15906
+ 1878 394
s 15908
= 9006 15909
imp 15910 89
all 15911
imp 15912 89
imp 11335 14042
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 12950 14084
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
= 8626 9841
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 8625 15928
imp 15929 89
imp 15930 89
imp 14146 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 8621 15936
imp 13528 15937
imp 15938 89
imp 8617 15939
imp 15940 89
imp 15941 89
imp 14132 15942
imp 15943 89
imp 15944 6467
imp 14131 15945
imp 15923 15946
imp 15918 15947
imp 15913 15948
all 15949
all 15950
all 15951
all 15952
= 9099 4696
imp 15954 89
all 15955
imp 15956 89
= 59 10196
imp 15958 89
all 15959
imp 15960 89
= 1 10017
imp 1113 15962
imp 15961 15963
all 15964
imp 15965 89
imp 14015 15966
imp 15967 89
+ 10196 1
= 15969 51
imp 15970 89
all 15971
imp 15972 89
imp 15973 2470
v n29
* 5 15975
s 15976
+ 15977 1
= 15978 1377
imp 15979 89
all 15980
imp 15981 89
+ 1382 15976
= 142 15983
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15982 15988
imp 15989 89
imp 355 15990
imp 3372 15991
all 15992
all 15993
imp 15994 6287
imp 15995 89
imp 15996 89
imp 1367 15997
imp 15998 89
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 16005 4913
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
= 1107 10196
imp 16011 89
all 16012
imp 16013 89
* 10196 1
= 16015 5
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 1135 16020
imp 16014 16021
imp 16022 89
imp 16010 16023
imp 16024 89
imp 16025 89
imp 6255 16026
imp 16027 89
imp 16028 89
imp 15974 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 15968 16034
imp 15968 89
imp 16036 2226
imp 16037 89
imp 16035 16038
imp 16039 89
imp 16040 89
imp 12588 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
imp 15973 2226
imp 3407 15991
all 16048
all 16049
imp 16050 4102
imp 16051 89
imp 16052 89
imp 1367 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 4913
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 16066 16023
imp 16067 89
imp 16068 89
imp 5076 16069
imp 16070 89
imp 16071 89
imp 16047 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 15968 16077
imp 16036 1054
imp 16079 89
imp 16078 16080
imp 16081 89
imp 16082 89
imp 6350 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 15973 1054
imp 1919 15991
all 16090
all 16091
imp 16092 1939
imp 16093 89
imp 16094 89
imp 1367 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
imp 16103 4913
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 16023
imp 16109 89
imp 16110 89
imp 4999 16111
imp 16112 89
imp 16113 89
imp 16089 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 15968 16119
imp 16036 776
imp 16121 89
imp 16120 16122
imp 16123 89
imp 16124 89
imp 5074 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 13744 206
imp 713 13762
all 16132
all 16133
imp 16134 1468
imp 16135 89
imp 16136 89
imp 1367 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
= 10636 10018
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 12459 16150
imp 16151 89
imp 16152 89
imp 16145 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 12428 16158
imp 13785 16159
imp 16160 89
imp 14897 16161
imp 16162 89
imp 16163 89
imp 16131 16164
imp 16165 89
imp 16166 6467
imp 16130 16167
imp 16088 16168
imp 16046 16169
imp 15957 16170
all 16171
all 16172
all 16173
all 16174
all 16175
= 3238 3287
imp 16177 89
all 16178
imp 16179 89
= 7 3250
imp 16181 89
all 16182
imp 16183 89
= 59 10374
imp 16185 89
all 16186
imp 16187 89
= 1 10196
imp 1113 16189
imp 16188 16190
all 16191
imp 16192 89
imp 16014 16193
imp 16194 89
+ 10374 1
= 16196 51
imp 16197 89
all 16198
imp 16199 89
imp 16200 2470
v n30
* 5 16202
s 16203
+ 16204 1
= 16205 1377
imp 16206 89
all 16207
imp 16208 89
+ 1382 16203
= 142 16210
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 16209 16215
imp 16216 89
imp 355 16217
imp 3372 16218
all 16219
all 16220
imp 16221 6287
imp 16222 89
imp 16223 89
imp 1367 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 4913
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
= 1107 10374
imp 16238 89
all 16239
imp 16240 89
* 10374 1
= 16242 5
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 1135 16247
imp 16241 16248
imp 16249 89
imp 16237 16250
imp 16251 89
imp 16252 89
imp 6255 16253
imp 16254 89
imp 16255 89
imp 16201 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 16195 16261
imp 16195 89
imp 16263 2226
imp 16264 89
imp 16262 16265
imp 16266 89
imp 16267 89
imp 6237 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16200 2226
imp 3407 16218
all 16275
all 16276
imp 16277 4102
imp 16278 89
imp 16279 89
imp 1367 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16288 4913
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16293 16250
imp 16294 89
imp 16295 89
imp 5076 16296
imp 16297 89
imp 16298 89
imp 16274 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16195 16304
imp 16263 1054
imp 16306 89
imp 16305 16307
imp 16308 89
imp 16309 89
imp 6350 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16200 1054
imp 1919 16218
all 16317
all 16318
imp 16319 1939
imp 16320 89
imp 16321 89
imp 1367 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 16330 4913
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16335 16250
imp 16336 89
imp 16337 89
imp 4999 16338
imp 16339 89
imp 16340 89
imp 16316 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 16195 16346
imp 16263 776
imp 16348 89
imp 16347 16349
imp 16350 89
imp 16351 89
imp 5074 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 13974 206
imp 713 13992
all 16359
all 16360
imp 16361 1468
imp 16362 89
imp 16363 89
imp 1367 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
= 6029 10197
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 6028 16377
imp 16378 89
imp 16379 89
imp 16372 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
imp 5844 16385
imp 14015 16386
imp 16387 89
imp 5883 16388
imp 16389 89
imp 16390 89
imp 16358 16391
imp 16392 89
imp 16393 6467
imp 16357 16394
imp 16315 16395
imp 16273 16396
imp 6203 16397
all 16398
all 16399
all 16400
all 16401
all 16402
all 16403
imp 16184 16404
spec 16405 542 6682
all 15257
imp 16407 89
= 3238 15254
imp 16409 89
all 16410
imp 16411 89
* 7697 720
= 6029 16413
imp 16414 89
all 16415
imp 16416 89
+ 16413 1
= 16418 5
imp 16419 89
all 16420
imp 16421 89
= 6029 5
imp 16423 89
all 16424
imp 16425 89
imp 16422 16426
imp 16417 16427
= 7197 17
imp 16429 89
all 16430
imp 16431 89
= 7197 5
imp 16433 89
all 16434
imp 16435 89
imp 123 16436
imp 16432 16437
all 16438
* 3250 542
spec 140 1480 6682
spec 16439 16440 16441
spec 16428 2881 16442
+ 6922 1
= 16444 15254
imp 16445 89
all 16446
imp 16447 89
= 3238 6922
imp 16449 89
all 16450
imp 16451 89
= 6029 6996
imp 16453 89
all 16454
imp 16455 89
+ 6996 1
= 16457 5
imp 16458 89
all 16459
imp 16460 89
imp 16461 16426
imp 16456 16462
spec 16439 6907 16441
spec 16463 16440 16464
= 1480 6907
= 1923 1
imp 16467 16426
spec 125 1480 6682
spec 16468 6907 16469
+ 51 542
= 1 6922
= 6922 1
+ 542 51
= 2472 15210
spec 15 542 6682
spec 16475 51 16476
+ 549 51
= 1 16478
= 16478 1
+ 542 0
s 16481
+ 549 0
s 16483
= 16484 208
add0 542
law 16486
refl 16482
law 16488
subst 16485 16481 542 16487 16489
addS 542 0
law 16491
subst 16480 16482 1480 16490 16492
refl 16474
law 16494
subst 16479 16474 1480 16493 16495
= 6922 208
spec 56 542 6682
refl 6907
law 16499
subst 16497 6906 542 16498 16500
subst 16473 1480 16474 16496 16501
subst 16473 16474 16471 16477 16502
subst 16472 6907 16471 16503 16500
subst 16467 16474 16471 16477 16496
subst 16467 16471 6907 16504 16505
mp 16466 16470 16506
mp 16452 16465 16507
= 15255 15254
imp 16509 89
all 16510
imp 16511 89
= 16457 16413
imp 16513 89
all 16514
imp 16515 89
imp 16422 16461
imp 16516 16517
+ 7071 1
= 16519 17
imp 16520 89
all 16521
imp 16522 89
= 16519 5
imp 16524 89
all 16525
imp 16526 89
imp 123 16527
imp 16523 16528
all 16529
spec 140 6907 6682
spec 16530 16440 16531
spec 16518 16440 16532
= 2472 549
imp 16534 89
all 16535
imp 16536 89
= 16457 15271
imp 16538 89
all 16539
imp 16540 89
imp 15474 16541
imp 7192 16542
imp 9882 16543
* 51 17
s 16545
+ 16546 1
= 16547 15341
imp 16548 89
all 16549
imp 16550 89
imp 123 16551
imp 255 16552
imp 10059 16553
all 16554
= 16547 163
imp 16556 89
all 16557
imp 16558 89
imp 123 16559
imp 255 16560
imp 2051 16561
all 16562
all 16563
spec 1261 51 6682
spec 16564 3250 16565
spec 16555 542 16566
spec 16544 542 16567
mp 9694 6682 6682
intro 16569
intro 16570
mp 9830 6682 16571
intro 16572
dne 16573
mp 9694 16568 16574
= 0 542
imp 16576 89
= 2 549
imp 16578 89
all 16579
imp 16580 89
imp 6715 259
imp 112 16582
spec 225 0 6682
spec 16583 542 16584
spec 112 542 6682
mp 16581 16585 16586
refl 0
law 16588
subst 206 0 542 6682 16589
mp 2879 6682 16590
intro 16591
mp 16577 16587 16592
mp 5844 16575 16593
spec 107 542 6682
mp 16537 16594 16595
mp 16448 16533 16596
= 16440 16440
= 15254 1
imp 16599 16422
spec 125 16440 6682
spec 16600 16440 16601
refl 16440
law 16603
mp 16598 16602 16604
mp 16512 16597 16605
mp 16448 16508 16606
mp 16412 16443 16607
all 15274
imp 16609 89
imp 15283 16610
= 762 7591
imp 16612 89
imp 453 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 255 16618
imp 16619 89
imp 987 16620
imp 16621 89
all 16613
imp 16623 89
imp 16622 16624
all 16625
spec 5804 2881 6682
spec 16626 3250 16627
spec 16611 542 16628
mp 15266 16629 6682
mp 16408 16608 16630
mp 16180 6682 16631
intro 16632
refl 542
law 16634
subst 2463 542 0 6682 16635
= 9648 3287
imp 16637 89
all 16638
imp 16639 89
= 9832 5
imp 16641 89
all 16642
imp 16643 89
imp 16644 259
imp 13393 16645
imp 123 259
imp 255 16647
all 16648
spec 140 51 6682
spec 16649 3250 16650
spec 16646 2881 16651
= 246 1106
imp 16653 89
all 16654
imp 16655 89
imp 1111 259
imp 16656 16657
spec 16649 1106 16650
spec 16658 3250 16659
= 2 51
imp 16661 89
all 16662
imp 16663 89
imp 112 250
spec 190 0 6682
spec 16665 51 16666
spec 112 51 6682
mp 16664 16667 16668
mp 16656 16660 16669
mp 9694 16670 16574
mp 13193 16652 16671
mp 16640 16672 6682
subst 16184 0 542 16636 16673
mp 16180 6682 16674
intro 16675
mp 2923 16633 16676
intro 16677
dne 16678
mp 16180 16406 16679
spec 16176 142 16680
spec 15953 127 16681
spec 15907 394 16682
spec 15858 17 16683
spec 15769 5 16684
spec 15644 1 16685
imp 10267 1054
* 7591 142
+ 16688 1
= 16689 2479
imp 16690 89
imp 15253 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 13193 16696
imp 16697 89
imp 16687 16698
imp 16699 89
imp 10267 2226
+ 10227 1
= 16702 2881
imp 16703 89
imp 15253 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 13193 16709
imp 16710 89
imp 16701 16711
imp 16712 89
+ 2881 2479
s 16714
= 9188 16715
imp 16716 89
all 16717
imp 16718 89
s 4709
= 9277 16720
imp 16721 89
all 16722
imp 16723 89
imp 13388 2470
* 7697 542
+ 16726 1
= 16727 3287
imp 16728 89
imp 15270 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 13393 16734
imp 16735 89
imp 16725 16736
imp 16737 89
imp 13388 2226
* 7697 394
+ 16740 1
= 16741 2881
imp 16742 89
imp 15270 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 13393 16748
imp 16749 89
imp 16739 16750
imp 16751 89
= 8 4696
imp 16753 89
all 16754
imp 16755 89
imp 15283 16756
imp 16752 16757
imp 16738 16758
imp 16724 16759
imp 13393 16760
+ 3250 3287
s 16762
= 9648 16763
imp 16764 89
all 16765
imp 16766 89
imp 13646 2879
* 7798 549
+ 16769 1
= 16770 3250
imp 16771 89
imp 15340 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 13651 16777
imp 16778 89
imp 16768 16779
imp 16780 89
imp 13646 796
* 7798 17
+ 16783 1
= 16784 3287
imp 16785 89
imp 15340 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 13651 16791
imp 16792 89
imp 16782 16793
imp 16794 89
= 15342 7591
imp 16796 89
imp 15340 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 13651 16802
imp 16803 89
imp 13647 16804
imp 16805 89
+ 549 17
s 16807
= 8 16808
imp 16809 89
all 16810
imp 16811 89
imp 16806 16812
imp 16795 16813
imp 16781 16814
imp 16767 16815
imp 13651 16816
all 16817
+ 7591 3250
s 16819
= 9832 16820
imp 16821 89
all 16822
imp 16823 89
imp 13903 776
= 7 8537
imp 16826 89
all 16827
imp 16828 89
* 8387 127
+ 16830 1
= 16831 7591
imp 16832 89
imp 16829 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 13908 16838
imp 16839 89
imp 16825 16840
imp 16841 89
imp 13903 796
* 8387 17
+ 16844 1
= 16845 3250
imp 16846 89
imp 16829 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 13908 16852
imp 16853 89
imp 16843 16854
imp 16855 89
* 8387 5
+ 16857 1
= 16858 7697
imp 16859 89
imp 16829 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 13908 16865
imp 16866 89
imp 13904 16867
imp 16868 89
imp 16869 5901
imp 16856 16870
imp 16842 16871
imp 16824 16872
imp 13908 16873
all 16874
all 16875
= 246 8537
imp 16877 89
all 16878
imp 16879 89
+ 7697 142
s 16881
= 10009 16882
imp 16883 89
all 16884
imp 16885 89
= 8387 0
imp 16887 776
= 7 9655
imp 16889 89
all 16890
imp 16891 89
* 8537 127
+ 16893 1
= 16894 7697
imp 16895 89
imp 16892 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16880 16901
imp 16902 89
imp 16888 16903
imp 16904 89
imp 16887 796
* 8537 17
+ 16907 1
= 16908 142
imp 16909 89
imp 16892 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16880 16915
imp 16916 89
imp 16906 16917
imp 16918 89
imp 16887 206
* 8537 5
+ 16921 1
= 16922 7798
imp 16923 89
imp 16892 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 16880 16929
imp 16930 89
imp 16920 16931
imp 16932 89
imp 16933 5901
imp 16919 16934
imp 16905 16935
imp 16886 16936
imp 16880 16937
all 16938
all 16939
all 16940
= 246 9655
imp 16942 89
all 16943
imp 16944 89
= 10187 5846
imp 16946 89
all 16947
imp 16948 89
= 8537 0
imp 16950 776
= 7 9840
imp 16952 89
all 16953
imp 16954 89
* 9655 127
+ 16956 1
= 16957 394
imp 16958 89
imp 16955 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16945 16964
imp 16965 89
imp 16951 16966
imp 16967 89
imp 16950 796
* 9655 17
+ 16970 1
= 16971 142
imp 16972 89
imp 16955 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16945 16978
imp 16979 89
imp 16969 16980
imp 16981 89
imp 16950 206
* 9655 5
+ 16984 1
= 16985 8387
imp 16986 89
imp 16955 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 16945 16992
imp 16993 89
imp 16983 16994
imp 16995 89
imp 16996 5901
imp 16982 16997
imp 16968 16998
imp 16949 16999
imp 16945 17000
all 17001
all 17002
all 17003
all 17004
= 246 9840
imp 17006 89
all 17007
imp 17008 89
= 9655 0
imp 17010 776
= 7 10017
imp 17012 89
all 17013
imp 17014 89
* 9840 127
+ 17016 1
= 17017 394
imp 17018 89
imp 17015 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17009 17024
imp 17025 89
imp 17011 17026
imp 17027 89
imp 17010 796
* 9840 17
+ 17030 1
= 17031 142
imp 17032 89
imp 17015 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17009 17038
imp 17039 89
imp 17029 17040
imp 17041 89
imp 17010 206
* 9840 5
+ 17044 1
= 17045 542
imp 17046 89
imp 17015 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
imp 17009 17052
imp 17053 89
imp 17043 17054
imp 17055 89
imp 17056 5901
imp 17042 17057
imp 17028 17058
imp 5850 17059
imp 17009 17060
all 17061
all 17062
all 17063
all 17064
all 17065
spec 5912 3250 6682
spec 17066 2881 17067
spec 17005 2479 17068
spec 16941 2228 17069
spec 16876 142 17070
spec 16818 127 17071
spec 16761 542 17072
mp 13193 17073 16671
mp 16719 17074 6682
mp 16713 17075 6682
mp 16700 17076 6682
mp 15266 17077 6682
mp 15462 16686 17078
mp 15098 17079 6682
mp 15558 17080 6682
mp 15516 17081 6682
mp 15018 17082 6682
mp 15466 15511 17083
mp 15462 17084 17078
mp 15428 15458 17085
= 15455 14993
= 15419 1
imp 17088 15438
spec 125 15455 6682
spec 17089 14993 17090
+ 14265 720
= 15419 17092
+ 17 142
imp 10013 8616
imp 796 8616
imp 8110 10033
all 17097
all 17098
imp 17099 9739
imp 17100 89
imp 17101 89
imp 1367 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
imp 17110 4913
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 12862
imp 17116 89
imp 17117 89
imp 17096 17118
imp 17119 89
imp 17120 89
imp 17095 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 10008 17126
imp 10082 7622
imp 17128 89
imp 17127 17129
imp 17130 89
imp 17131 89
imp 12588 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 10191 9722
imp 8250 10212
all 17139
all 17140
imp 17141 12577
imp 17142 89
imp 17143 89
imp 1367 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17152 4913
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 17157 13087
imp 17158 89
imp 17159 89
imp 15100 17160
imp 17161 89
imp 17162 89
imp 17138 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 10186 17168
imp 10261 8616
imp 17170 89
imp 17169 17171
imp 17172 89
imp 17173 89
imp 12629 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 6350 15204
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
+ 1 394
= 1878 17185
imp 17184 17186
imp 17179 17187
imp 12838 13381
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 6237 15238
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
+ 1 542
= 5 17199
imp 17198 17200
imp 17193 17201
all 17202
= 15272 3287
imp 17204 89
imp 15270 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 13393 17210
imp 17211 89
imp 13389 17212
imp 17213 89
imp 13063 13639
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 15331
all 17220
all 17221
imp 17214 17222
imp 10008 17223
spec 15407 2479 15408
spec 17224 142 17225
mp 9831 17226 6682
mp 16713 17227 6682
spec 17203 1414 17228
spec 17188 17 17229
mp 17137 17230 6682
mp 15558 17231 6682
refl 1414
law 17233
subst 7888 1414 17094 17232 17234
+ 127 394
+ 17236 1
+ 17237 720
= 15419 17238
imp 10013 7622
imp 8043 10033
all 17241
all 17242
imp 17243 9598
imp 17244 89
imp 17245 89
imp 1367 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 4913
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 17259 12862
imp 17260 89
imp 17261 89
imp 15775 17262
imp 17263 89
imp 17264 89
imp 17240 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 10008 17270
imp 10082 7490
imp 17272 89
imp 17271 17273
imp 17274 89
imp 17275 89
imp 11335 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 10191 8616
imp 8110 10212
all 17283
all 17284
imp 17285 9739
imp 17286 89
imp 17287 89
imp 1367 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 4913
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 17301 13087
imp 17302 89
imp 17303 89
imp 17096 17304
imp 17305 89
imp 17306 89
imp 17282 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 10186 17312
imp 10261 7622
imp 17314 89
imp 17313 17315
imp 17316 89
imp 17317 89
imp 12588 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 5074 15204
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
+ 1 142
= 1414 17329
imp 17328 17330
imp 17323 17331
imp 12629 13381
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 6350 15238
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
= 5 17185
imp 17342 17343
imp 17337 17344
all 17345
= 15272 2881
imp 17347 89
imp 15270 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 13393 17353
imp 17354 89
imp 13389 17355
imp 17356 89
imp 12838 13639
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 17362 15331
all 17363
all 17364
imp 17357 17365
imp 10008 17366
spec 15407 2228 15408
spec 17367 127 17368
mp 9831 17369 6682
mp 16700 17370 6682
spec 17346 720 17371
spec 17332 5 17372
mp 17281 17373 6682
mp 15516 17374 6682
refl 720
law 17376
subst 6242 720 9474 17375 17377
+ 17236 17094
+ 17379 1
= 15419 17380
imp 9652 4069
imp 9911 4069
imp 4749 9671
all 17384
all 17385
imp 17386 10849
imp 17387 89
imp 17388 89
imp 1367 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
= 10733 9012
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
imp 12777 17402
imp 17403 89
imp 17404 89
imp 17397 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 12759 17410
imp 9694 17411
imp 17412 89
imp 17383 17413
imp 17414 89
imp 17415 89
imp 17382 17416
imp 17417 89
= 9832 3250
imp 17419 89
all 17420
imp 17421 89
imp 13388 4069
= 16418 3250
imp 17424 89
imp 15270 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 13393 17430
imp 17431 89
imp 17423 17432
imp 17433 89
imp 9836 7360
imp 10088 7360
imp 3291 9856
all 17437
all 17438
imp 17439 12444
imp 17440 89
imp 17441 89
imp 1367 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
= 13000 9105
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
imp 12999 17455
imp 17456 89
imp 17457 89
imp 17450 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 12981 17463
imp 9882 17464
imp 17465 89
imp 17436 17466
imp 17467 89
imp 17468 89
imp 17435 17469
imp 17470 89
= 720 5570
imp 15635 17472
imp 17471 17473
imp 17434 17474
imp 17422 17475
imp 9882 17476
= 10009 7591
imp 17478 89
all 17479
imp 17480 89
imp 13646 7360
* 7798 1414
+ 17483 1
= 17484 7591
imp 17485 89
imp 15340 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 13651 17491
imp 17492 89
imp 17482 17493
imp 17494 89
imp 10267 796
= 13212 9194
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 13211 17501
imp 17502 89
imp 17503 89
imp 10145 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 13193 17509
imp 10059 17510
imp 17511 89
imp 17496 17512
imp 17513 89
imp 17514 89
imp 10131 17515
imp 17516 89
imp 15759 5571
imp 17517 17518
imp 17495 17519
imp 17481 17520
imp 10059 17521
all 17522
= 10187 7697
imp 17524 89
all 17525
imp 17526 89
= 16831 7697
imp 17528 89
imp 16829 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 13908 17534
imp 17535 89
imp 16825 17536
imp 17537 89
imp 13388 796
= 13412 9286
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 13411 17544
imp 17545 89
imp 17546 89
imp 10324 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 13393 17552
imp 10238 17553
imp 17554 89
imp 17539 17555
imp 17556 89
imp 17557 89
imp 10310 17558
imp 17559 89
= 592 9286
imp 17561 89
all 17562
imp 17563 89
imp 17564 89
imp 393 17565
imp 17566 89
imp 17567 89
imp 13665 17568
imp 17569 89
imp 17570 89
all 17571
imp 17572 89
imp 523 17573
imp 10238 17574
imp 17575 89
imp 3956 17576
imp 17577 89
imp 17578 89
imp 13645 17579
imp 17580 89
imp 17581 5571
imp 17560 17582
imp 17538 17583
imp 17527 17584
imp 10238 17585
all 17586
all 17587
= 10368 142
imp 17589 89
all 17590
imp 17591 89
= 16894 142
imp 17593 89
imp 16892 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 16880 17599
imp 17600 89
imp 16888 17601
imp 17602 89
= 3258 9656
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 4247 17608
imp 17609 89
imp 17610 89
imp 10493 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 389 17616
imp 10413 17617
imp 17618 89
imp 2108 17619
imp 17620 89
imp 17621 89
imp 10479 17622
imp 17623 89
= 592 9656
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 393 17629
imp 17630 89
imp 17631 89
imp 13922 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 523 17637
imp 10413 17638
imp 17639 89
imp 3956 17640
imp 17641 89
imp 17642 89
imp 13902 17643
imp 17644 89
imp 17645 5571
imp 17624 17646
imp 17603 17647
imp 17592 17648
imp 10413 17649
all 17650
all 17651
all 17652
spec 6184 3250 6682
spec 17653 2881 17654
spec 17588 542 17655
spec 17523 549 17656
spec 17477 1 17657
mp 9694 17658 16574
mp 16640 17659 6682
mp 15266 17660 6682
mp 17418 17661 6682
mp 15018 17662 6682
refl 549
law 17664
subst 4039 549 5570 17663 17665
+ 127 142
+ 17 17667
+ 5 17668
+ 1 17669
+ 51 17670
+ 17094 9474
+ 17672 5570
+ 5 51
+ 17379 17674
= 1 17675
= 17675 1
+ 17669 246
+ 142 394
+ 127 17679
+ 17 17680
+ 51 5
+ 17681 17682
= 17683 1
+ 1 17668
+ 51 17685
+ 5 17686
+ 5 17680
+ 51 17688
+ 17 17689
= 17690 1
+ 5 17685
+ 51 17692
+ 17 17688
+ 51 17694
= 17695 246
+ 5 128
= 9527 17697
all 17698
spec 34 5 6682
spec 17699 1 17700
spec 32 17668 17701
refl 17693
law 17703
subst 17696 17692 17670 17702 17704
+ 17 246
+ 51 25
= 17706 17707
spec 17699 51 17700
spec 17708 17685 17709
subst 17691 17693 17671 17705 17710
+ 17668 246
+ 5 17712
+ 17680 17682
+ 17 17714
= 17715 25
= 17714 1
+ 1 17667
+ 51 17718
+ 17 17719
+ 5 17679
+ 51 17721
+ 127 17722
= 17723 1
+ 17 17718
+ 51 17725
+ 127 17721
+ 51 17727
= 17728 246
+ 142 8
+ 5 143
= 17730 17731
all 17732
spec 34 17 6682
spec 17733 1 17734
spec 17698 17667 17735
refl 17726
law 17737
subst 17729 17725 17685 17736 17738
+ 127 246
+ 51 128
= 17740 17741
spec 17733 51 17734
spec 17742 17718 17743
subst 17724 17726 17686 17739 17744
+ 17667 246
+ 17 17746
+ 17679 17682
+ 127 17748
= 17749 128
= 17748 1
+ 51 17329
+ 127 17752
+ 5 394
+ 51 17754
+ 142 17755
= 17756 1
+ 127 17329
+ 51 17758
+ 142 17754
+ 51 17760
= 17761 246
+ 394 8
+ 5 1971
= 17763 17764
all 17765
spec 34 127 6682
spec 17766 1 17767
spec 17732 142 17768
refl 17759
law 17770
subst 17762 17758 17718 17769 17771
+ 142 246
+ 51 143
= 17773 17774
spec 17766 51 17767
spec 17775 17329 17776
subst 17757 17759 17719 17772 17777
+ 127 17773
+ 394 17682
+ 142 17780
= 17781 143
= 17780 1
+ 51 505
= 17784 246
= 1971 17185
spec 15 142 6682
spec 17786 1 17787
refl 17774
law 17789
subst 17785 143 17329 17788 17790
+ 394 246
+ 51 1971
= 17792 17793
+ 542 8
+ 5 2220
= 17795 17796
all 17797
spec 34 142 6682
spec 17798 51 17799
spec 17794 1 17800
subst 17783 17774 17752 17791 17801
refl 17779
law 17803
subst 17782 17773 17752 17802 17804
+ 17679 1
+ 142 1971
= 17806 17807
+ 505 1
= 17809 17763
all 17810
spec 23 127 6682
spec 17811 142 17812
spec 17808 246 17813
subst 17751 17779 17753 17805 17814
subst 17751 17753 17719 17778 17815
refl 17747
law 17817
subst 17750 17746 17719 17816 17818
+ 17680 1
+ 127 17806
= 17820 17821
+ 142 5
+ 17823 1
= 17824 17730
all 17825
spec 23 17 6682
spec 17826 17667 17827
spec 17822 246 17828
subst 17717 17747 17720 17819 17829
subst 17717 17720 17686 17745 17830
refl 17713
law 17832
subst 17716 17712 17686 17831 17833
+ 17681 1
+ 17 17820
= 17835 17836
spec 9529 17668 9530
spec 17837 246 17838
subst 17684 17713 17687 17834 17839
subst 17684 17687 17671 17711 17840
+ 17669 5570
+ 17681 17674
= 17843 17835
spec 15 1 6682
spec 14 51 17845
refl 17842
law 17847
subst 17844 5570 246 17846 17848
+ 1 17674
= 17675 17850
= 17379 1
+ 5 17667
+ 17 17853
+ 127 25
= 17855 14291
spec 17733 5 17734
spec 17856 17667 17857
+ 142 9474
+ 17 17859
+ 394 17094
+ 127 17861
= 17862 128
= 17861 1
+ 5 9437
+ 17 5845
= 17866 25
spec 17786 127 17787
refl 17865
law 17869
subst 17867 9437 17667 17868 17870
+ 394 25
+ 17 1971
= 17872 17873
spec 17798 5 17799
spec 17874 127 17875
subst 17864 17865 17853 17871 17876
refl 17860
law 17878
subst 17863 17859 17853 17877 17879
+ 127 1971
= 17237 17881
spec 17826 142 17827
spec 17882 9474 17883
subst 17852 17860 17854 17880 17884
subst 17852 17854 17669 17858 17885
refl 17673
law 17887
subst 17851 17672 17669 17886 17888
subst 17677 17842 17678 17849 17889
subst 17677 17678 17671 17841 17890
subst 17676 17673 17671 17891 17888
+ 1 9484
+ 51 17667
+ 17893 17894
+ 5 9486
+ 51 17679
+ 17896 17897
= 17898 1
+ 51 17669
+ 1 17900
+ 5 246
+ 51 8
= 17902 17903
spec 34 1 6682
spec 33 51 17905
spec 17904 17669 17906
+ 9484 17894
+ 1 17908
+ 9486 17897
+ 5 17910
= 17911 8
= 17910 1
+ 51 17668
+ 5 17914
spec 17708 17668 17709
+ 17 17894
+ 5 17917
+ 127 17897
+ 17 17919
= 17920 25
spec 17742 17667 17743
refl 17918
law 17923
subst 17921 17917 17914 17922 17924
spec 14292 17894 14293
subst 17913 17918 17915 17925 17926
subst 17913 17915 17900 17916 17927
refl 17909
law 17929
subst 17912 17908 17900 17928 17930
+ 17896 1
+ 5 14290
= 17932 17933
spec 23 1 6682
spec 22 9484 17935
spec 17934 17894 17936
subst 17899 17909 17901 17931 17937
subst 17899 17901 17671 17907 17938
+ 17893 15454
+ 17896 5846
= 17941 17932
= 5846 1
+ 17667 51
+ 17679 51
= 17945 1
+ 51 142
+ 127 17947
spec 17775 142 17776
+ 142 51
+ 127 17950
+ 394 51
+ 142 17952
= 17953 143
spec 17786 51 17787
refl 17951
law 17956
subst 17954 17950 17947 17955 17957
spec 17808 51 17813
subst 17946 17951 17948 17958 17959
subst 17946 17948 17894 17949 17960
s 17667
= 1 17945
+ 17667 0
s 17964
+ 17679 0
s 17966
= 17967 208
add0 17667
law 17969
refl 17965
law 17971
subst 17968 17964 17667 17970 17972
addS 17667 0
law 17974
subst 17946 17965 17962 17973 17975
refl 17944
law 17977
subst 17963 17944 17962 17976 17978
= 5846 208
refl 15454
law 17981
subst 17980 9437 17667 17868 17982
subst 17943 17962 17944 17979 17983
subst 17943 17944 17894 17961 17984
refl 17940
law 17986
subst 17942 15454 17894 17985 17987
+ 1 5846
= 15419 17989
= 6463 1
+ 9484 1
+ 9486 5
= 17993 1
+ 5 42
spec 32 17 17701
+ 17 150
= 17997 25
spec 9512 1 9513
refl 31
law 18000
subst 17998 25 42 17999 18001
spec 14292 1 14293
subst 17994 31 17995 18002 18003
subst 17994 17995 17893 17996 18004
= 6463 13
refl 19
law 18007
subst 18006 18 9484 9514 18008
subst 17991 17992 17893 18005 18009
refl 15455
law 18011
subst 17990 19 17893 18010 18012
subst 17088 17940 17895 17988 18013
subst 17088 17895 17671 17939 18014
subst 17088 17671 17673 17892 18015
subst 17381 5570 549 17666 18016
subst 17239 9474 720 17378 18017
subst 17093 17094 1414 17235 18018
mp 17087 17091 18019
mp 15424 17086 18020
mp 15057 15418 18021
mp 15051 6682 18022
intro 18023
gen 18024
mp 15020 15046 18025
intro 18026
dne 18027
mp 14997 6682 18028
intro 18029
gen 18030
mp 14991 14992 18031
intro 18032
dne 18033
mp 14964 6682 18034
intro 18035
gen 18036
mp 14949 14959 18037
intro 18038
dne 18039
mp 14922 6682 18040
intro 18041
gen 18042
mp 14916 14917 18043
intro 18044
dne 18045
mp 14896 6682 18046
intro 18047
gen 18048
mp 14875 14891 18049
intro 18050
dne 18051
intro 18052
= 7370 5
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
imp 18058 7369
spec 1177 720 6682
spec 18059 1878 18060
mp 14857 18061 6682
mp 14861 18053 18062
mp 14852 6682 18063
intro 18064
= 8 14892
imp 18066 89
all 18067
imp 18068 89
= 542 1
= 42 0
imp 3180 14838
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 9192 776
imp 1825 9209
all 18078
all 18079
imp 18080 1993
imp 18081 89
imp 18082 89
imp 1367 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 18091 4913
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 1135 9238
imp 9232 18097
imp 18098 89
imp 18096 18099
imp 18100 89
imp 18101 89
imp 4911 18102
imp 18103 89
imp 18104 89
imp 18077 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 9187 18110
imp 9254 796
imp 18112 89
imp 18111 18113
imp 18114 89
imp 18115 89
imp 3180 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 18121 206
spec 6198 1878 6682
spec 18122 1 18123
imp 9192 1054
imp 1919 9209
all 18126
all 18127
imp 18128 1939
imp 18129 89
imp 18130 89
imp 1367 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 4913
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
imp 18144 18099
imp 18145 89
imp 18146 89
imp 4999 18147
imp 18148 89
imp 18149 89
imp 18125 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
imp 9187 18155
imp 9254 776
imp 18157 89
imp 18156 18158
imp 18159 89
imp 18160 89
imp 3132 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 7622 2189
= 7 2479
imp 18168 89
all 18169
imp 18170 89
* 2228 0
+ 18172 1
= 18173 1414
imp 18174 89
imp 18171 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 7627 18180
imp 18181 89
imp 18167 18182
imp 18183 89
* 2228 17
+ 18185 1
= 18186 1414
imp 18187 89
imp 18171 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 7627 18193
imp 18194 89
imp 7623 18195
imp 18196 89
imp 8616 776
* 2479 127
+ 18199 1
= 18200 1878
imp 18201 89
imp 12278 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 8621 18207
imp 18208 89
imp 18198 18209
imp 18210 89
= 14862 1878
imp 18212 89
imp 12278 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 8621 18218
imp 18219 89
imp 8617 18220
imp 18221 89
imp 18222 1017
imp 18211 18223
imp 9722 796
+ 12005 1
= 18226 2228
imp 18227 89
imp 14901 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 12428 18233
imp 18234 89
imp 18225 18235
imp 18236 89
= 14903 2228
imp 18238 89
imp 14901 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 12428 18244
imp 18245 89
imp 14897 18246
imp 18247 89
imp 18248 119
imp 18237 18249
all 18250
= 970 2479
imp 18252 89
imp 969 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 523 18258
imp 18259 89
imp 965 18260
imp 18261 89
= 3957 2479
imp 18263 89
imp 969 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 523 18269
imp 18270 89
imp 3956 18271
imp 18272 89
imp 18273 119
imp 18262 18274
all 18275
all 18276
spec 3973 720 6682
spec 18277 1878 18278
spec 18251 5 18279
spec 18224 0 18280
mp 18197 18281 6682
* 1878 0
+ 18283 720
= 18284 720
imp 18285 89
imp 14856 18286
imp 18287 89
imp 8616 2189
* 2479 0
+ 18290 1
= 18291 1878
imp 18292 89
imp 12278 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 8621 18298
imp 18299 89
imp 18289 18300
imp 18301 89
imp 18177 18302
imp 18215 18237
all 18304
= 762 2228
imp 18306 89
imp 453 18307
imp 18308 89
imp 18309 18262
all 18310
all 18311
spec 985 720 6682
spec 18312 1878 18313
spec 18305 0 18314
spec 18303 720 18315
mp 14856 6682 6682
+ 18172 1414
= 18318 1
+ 0 720
spec 3 720 6682
= 18318 14265
mul0 1878
law 18323
refl 18284
law 18325
subst 18322 18283 0 18324 18326
subst 18319 18320 720 18321 18327
mp 18285 18317 18328
intro 18329
mp 18288 18316 18330
mp 18184 18282 18331
subst 18166 5 0 18332 6682
mp 18076 18124 18333
subst 1114 1 0 18334 6841
= 2 0
subst 797 5 0 18332 8006
add0 0
law 18338
subst 18336 0 5 18337 18339
subst 18071 0 1 18335 18340
imp 9103 4069
imp 4749 9120
all 18343
all 18344
imp 18345 10849
imp 18346 89
imp 18347 89
imp 1367 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
imp 18356 4913
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 14821
imp 18362 89
imp 18363 89
imp 12840 18364
imp 18365 89
imp 18366 89
imp 18342 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 9098 18372
imp 9165 2879
imp 18374 89
imp 18373 18375
imp 18376 89
imp 18377 89
imp 12711 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 12455 4913
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 18388 18099
imp 18389 89
imp 18390 89
imp 13065 18391
imp 18392 89
imp 18393 89
imp 12423 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
imp 9187 18399
imp 9254 4069
imp 18401 89
imp 18400 18402
imp 18403 89
imp 18404 89
imp 12950 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 3336 18116
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
= 542 42
imp 18415 18416
imp 18410 18417
imp 10896 4913
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 1135 9334
imp 9327 18424
imp 18425 89
imp 18423 18426
imp 18427 89
imp 18428 89
imp 4999 18429
imp 18430 89
imp 18431 89
imp 10882 18432
imp 18433 89
imp 18434 89
all 18435
imp 18436 89
imp 9276 18437
imp 18438 10918
imp 18439 89
imp 18440 89
imp 13162 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 9556 4913
imp 18447 89
imp 18448 89
all 18449
imp 18450 89
imp 18451 18426
imp 18452 89
imp 18453 89
imp 4911 18454
imp 18455 89
imp 18456 89
imp 9542 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 9276 18462
imp 18463 9578
imp 18464 89
imp 18465 89
imp 4990 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18471 5534
imp 18446 18472
all 18473
imp 11335 12517
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 14947 5773
imp 18479 18480
all 18481
all 18482
imp 18222 18483
imp 9098 18484
= 14903 17
imp 18486 89
imp 14901 18487
imp 18488 89
imp 18489 89
all 18490
imp 18491 89
imp 12428 18492
imp 18493 89
imp 14897 18494
imp 18495 89
imp 9870 4913
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 18501 12638
imp 18502 89
imp 18503 89
imp 4999 18504
imp 18505 89
imp 18506 89
imp 9837 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
imp 9831 18512
imp 18513 9907
imp 18514 89
imp 18515 89
imp 4990 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 14989 5773
imp 18521 18522
all 18523
all 18524
imp 18496 18525
imp 9187 18526
all 18527
spec 5798 1878 6682
spec 18528 720 18529
spec 18485 5 18530
mp 9005 18531 6682
mp 18197 18532 6682
spec 18474 394 18533
spec 18418 1 18534
mp 18383 18535 6682
mp 14843 18536 6682
subst 18070 13 0 18341 18537
subst 4414 394 0 18538 11342
spec 112 14794 6682
subst 18069 0 394 18539 18540
mp 14852 6682 18541
intro 18542
mp 14857 18065 18543
intro 18544
dne 18545
mp 14852 6682 18546
intro 18547
gen 18548
mp 14845 14847 18549
intro 18550
dne 18551
mp 14798 6682 18552
intro 18553
gen 18554
mp 14777 14793 18555
intro 18556
dne 18557
intro 18558
intro 18559
intro 18560
intro 18561
intro 18562
gen 18563
gen 18564
gen 18565
gen 18566
gen 18567
gen 18568
intro 18569
imp 9103 2470
imp 3372 9120
all 18572
all 18573
imp 18574 6287
imp 18575 89
imp 18576 89
imp 1367 18577
imp 18578 89
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
imp 18585 4913
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 18590 14821
imp 18591 89
imp 18592 89
imp 6255 18593
imp 18594 89
imp 18595 89
imp 18571 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 9098 18601
imp 9165 2226
imp 18603 89
imp 18602 18604
imp 18605 89
imp 18606 89
imp 6237 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 9103 2226
imp 3407 9120
all 18614
all 18615
imp 18616 4102
imp 18617 89
imp 18618 89
imp 1367 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 4913
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 18632 14821
imp 18633 89
imp 18634 89
imp 5076 18635
imp 18636 89
imp 18637 89
imp 18613 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 9098 18643
imp 9165 1054
imp 18645 89
imp 18644 18646
imp 18647 89
imp 18648 89
imp 6350 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 9103 1054
imp 1919 9120
all 18656
all 18657
imp 18658 1939
imp 18659 89
imp 18660 89
imp 1367 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18669 4913
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 14821
imp 18675 89
imp 18676 89
imp 4999 18677
imp 18678 89
imp 18679 89
imp 18655 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
imp 9098 18685
imp 9165 776
imp 18687 89
imp 18686 18688
imp 18689 89
imp 18690 89
imp 5074 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 7920 206
imp 713 7937
all 18698
all 18699
imp 18700 1468
imp 18701 89
imp 18702 89
imp 1367 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
= 6029 2480
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
imp 6028 18716
imp 18717 89
imp 18718 89
imp 18711 18719
imp 18720 89
imp 18721 89
all 18722
imp 18723 89
imp 5844 18724
imp 7960 18725
imp 18726 89
imp 5883 18727
imp 18728 89
imp 18729 89
imp 18697 18730
imp 18731 89
imp 18732 6467
imp 18696 18733
imp 18654 18734
imp 18612 18735
imp 6203 18736
all 18737
all 18738
all 18739
all 18740
all 18741
all 18742
imp 969 18743
spec 18744 1 6682
imp 136 201
imp 1431 18746
spec 14747 5 14748
spec 18747 17 18748
mp 409 18749 6682
= 695 6
imp 18751 89
all 18752
imp 18753 89
imp 18754 136
spec 282 5 6682
spec 18755 17 18756
mp 616 18757 6682
mp 405 18750 18758
mp 453 18745 18759
intro 18760
gen 18761
mp 14725 18570 18762
intro 18763
gen 18764
intro 18765
gen 18766
mp 14734 14758 18767
mp 14538 14731 18768
intro 18769
gen 18770
mp 6481 14373 18771
intro 18772
imp 3901 776
imp 3039 3904
imp 18775 89
imp 18776 89
all 18777
imp 18778 89
imp 3910 1594
imp 1588 18780
imp 18781 89
imp 18779 18782
imp 18783 89
imp 18784 89
imp 18774 18785
imp 18786 89
imp 18787 89
imp 3028 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 2091 18793
imp 18794 4936
imp 18795 89
imp 1908 3904
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 3910 1915
imp 1877 18802
imp 18803 89
imp 18801 18804
imp 18805 89
imp 18806 89
imp 3902 18807
imp 18808 89
imp 18809 89
imp 2054 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 4997 18815
imp 18816 5211
imp 18817 89
imp 18818 206
spec 6190 17 6682
spec 18819 5 18820
= 592 1354
imp 18822 89
all 18823
imp 18824 89
+ 1359 142
= 17 18826
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
imp 18825 18831
imp 18832 89
imp 18833 89
imp 3107 18834
imp 18835 89
imp 18836 89
imp 1367 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 3180 119
imp 18845 18846
all 18847
spec 3236 0 6682
spec 18848 1 18849
spec 18847 51 18850
mp 3180 18851 6682
mp 3118 18852 6682
subst 5024 1 51 18853 6682
mp 18796 18821 18854
intro 18855
mp 4938 6682 6682
intro 18857
intro 18858
mp 6192 6682 18859
intro 18860
dne 18861
mp 4938 18856 18862
intro 18863
mp 3180 6682 6682
intro 18865
intro 18866
mp 6192 6682 18867
intro 18868
dne 18869
mp 3180 18864 18870
intro 18871
mp 6193 18872 6682
mp 796 6682 18873
intro 18874
gen 18875
mp 6195 6682 18876
intro 18877
dne 18878
intro 18879
gen 18880
gen 18881
mp 6199 18773 18882
intro 18883
mp 4633 6682 6682
intro 18885
intro 18886
mp 6187 6682 18887
intro 18888
dne 18889
mp 4632 18890 6682
mp 206 6682 18891
intro 18892
imp 1577 3904
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
imp 18898 18782
imp 18899 89
imp 18900 89
imp 3902 18901
imp 18902 89
imp 18903 89
imp 1527 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18909 206
spec 3926 5 6682
spec 18910 1 18911
mp 6186 6682 6682
intro 18913
intro 18914
mp 6187 6682 18915
intro 18916
dne 18917
mp 1321 18918 6682
mp 3924 18912 18919
mp 206 6682 18920
intro 18921
mp 4632 18893 18922
intro 18923
dne 18924
intro 18925
gen 18926
gen 18927
mp 6191 18884 18928
intro 18929
imp 523 252
imp 3717 89
imp 18931 18932
imp 18933 89
imp 18934 89
all 18935
imp 6619 291
imp 1956 206
imp 18938 89
imp 18937 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
spec 5922 5 6682
spec 18944 51 18945
= 17 17674
= 127 1
= 17682 1
+ 17 51
= 1 18950
= 25 42
spec 15 5 6682
spec 18952 51 18953
refl 17674
law 18955
subst 18951 17674 17682 18954 18956
= 17682 246
imp 2783 6132
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 4234 18963
imp 2269 18964
imp 18965 89
imp 2535 18966
imp 18967 89
imp 18968 89
imp 2769 18969
imp 18970 89
imp 2303 6106
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 389 18976
imp 2269 18977
imp 18978 89
imp 2108 18979
imp 18980 89
imp 18981 89
imp 2288 18982
imp 18983 89
* 549 394
+ 18985 1
= 18986 542
imp 18987 89
imp 5855 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 5844 18993
imp 18994 89
imp 8196 18995
imp 18996 89
= 6124 1689
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
imp 6123 19002
imp 19003 89
imp 19004 89
imp 2549 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
imp 4234 19010
imp 2458 19011
imp 19012 89
imp 2535 19013
imp 19014 89
imp 19015 89
imp 2534 19016
imp 19017 89
= 8 549
imp 19019 89
all 19020
imp 19021 89
= 3238 1689
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 19022 19027
imp 19028 89
imp 19029 89
imp 2509 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 6081 19035
imp 2458 19036
imp 19037 89
imp 2478 19038
imp 19039 89
imp 19040 89
imp 2477 19041
imp 19042 89
imp 389 520
imp 4292 89
imp 19044 19045
imp 19046 89
imp 19047 1017
imp 19043 19048
imp 19018 19049
imp 18997 19050
imp 4069 2470
= 7 1414
imp 19053 89
all 19054
imp 19055 89
* 720 542
+ 19057 1
= 19058 549
imp 19059 89
imp 19056 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 7192 19065
imp 19066 89
imp 19052 19067
imp 19068 89
= 3238 1532
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
imp 19022 19074
imp 19075 89
imp 19076 89
imp 2911 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 6081 19082
imp 2922 19083
imp 19084 89
imp 2478 19085
imp 19086 89
imp 19087 89
imp 2878 19088
imp 19089 89
imp 6149 18948
imp 6050 19091
imp 19090 19092
imp 19069 19093
all 19094
imp 7360 2879
= 7 1878
imp 19097 89
all 19098
imp 19099 89
* 1414 549
+ 19101 1
= 19102 720
imp 19103 89
imp 19100 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 7365 19109
imp 19110 89
imp 19096 19111
imp 19112 89
imp 4194 14511
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 5844 19118
imp 4124 19119
imp 19120 89
imp 5851 19121
imp 19122 89
imp 19123 89
imp 4180 19124
imp 19125 89
= 7197 1879
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 7196 19131
imp 19132 89
imp 19133 89
imp 7755 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 7192 19139
imp 4124 19140
imp 19141 89
imp 9955 19142
imp 19143 89
imp 19144 89
imp 7741 19145
imp 19146 89
imp 19147 6150
imp 19126 19148
imp 19113 19149
all 19150
all 19151
imp 7490 1054
+ 11205 1
= 19154 1414
imp 19155 89
imp 14762 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 7495 19161
imp 19162 89
imp 19153 19163
imp 19164 89
imp 8668 7902
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 389 19170
imp 6307 19171
imp 19172 89
imp 1977 19173
imp 19174 89
imp 19175 89
imp 8654 19176
imp 19177 89
= 7370 2229
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 7369 19183
imp 19184 89
imp 19185 89
imp 7854 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 7365 19191
imp 6307 19192
imp 19193 89
imp 7361 19194
imp 19195 89
imp 19196 89
imp 7840 19197
imp 19198 89
imp 19199 6150
imp 19178 19200
imp 19165 19201
all 19202
all 19203
all 19204
imp 7622 1054
* 2228 142
+ 19207 1
= 19208 394
imp 19209 89
imp 18171 19210
imp 19211 89
imp 19212 89
all 19213
imp 19214 89
imp 7627 19215
imp 19216 89
imp 19206 19217
imp 19218 89
imp 7920 776
imp 1825 7937
all 19221
all 19222
imp 19223 1993
imp 19224 89
imp 19225 89
imp 1367 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
all 19232
imp 19233 89
= 3258 2480
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
imp 4247 19239
imp 19240 89
imp 19241 89
imp 19234 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 389 19247
imp 7960 19248
imp 19249 89
imp 1977 19250
imp 19251 89
imp 19252 89
imp 19220 19253
imp 19254 89
= 6124 2480
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
imp 6123 19260
imp 19261 89
imp 19262 89
imp 7951 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 4234 19268
imp 7960 19269
imp 19270 89
imp 2289 19271
imp 19272 89
imp 19273 89
imp 7921 19274
imp 19275 89
imp 19276 6150
imp 19255 19277
imp 19219 19278
all 19279
all 19280
all 19281
all 19282
spec 6158 394 6682
spec 19283 142 19284
spec 19205 127 19285
spec 19152 5 19286
spec 19095 17 19287
spec 19051 1 19288
mp 6098 19289 6682
mp 18984 19290 6682
mp 18971 19291 6682
mp 18934 19292 6682
subst 797 5 1 19293 8006
refl 246
law 19295
subst 18958 1 5 19294 19296
subst 18949 17682 17674 18957 19297
= 1 17682
mp 18931 6682 6682
intro 19300
intro 19301
mp 18933 6682 19302
intro 19303
dne 19304
imp 2470 206
imp 8508 19030
imp 19307 89
imp 19308 89
all 19309
imp 19310 89
imp 6081 19311
imp 2458 19312
imp 19313 89
imp 19306 19314
imp 19315 89
imp 19316 89
imp 8493 19317
imp 19318 89
imp 19319 259
imp 9087 19320
imp 2458 19321
= 2873 17
imp 19323 89
all 19324
imp 19325 89
= 695 1532
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
imp 294 19331
imp 19332 89
imp 19333 89
imp 6449 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 255 19339
imp 2922 19340
imp 19341 89
imp 987 19342
imp 19343 89
imp 19344 89
imp 6435 19345
imp 19346 89
imp 19347 259
imp 19326 19348
imp 2922 19349
all 19350
spec 5928 394 6682
spec 19351 142 19352
spec 19322 17 19353
mp 2269 19354 6682
mp 8994 19355 6682
mp 18971 19356 6682
mp 523 19305 19357
subst 19299 246 17 19358 19296
subst 18948 246 17674 19298 19359
mp 18947 6682 19360
intro 19361
gen 19362
mp 18936 18946 19363
intro 19364
dne 19365
intro 19366
intro 19367
intro 19368
intro 19369
intro 19370
gen 19371
gen 19372
gen 19373
gen 19374
gen 19375
mp 6185 18930 19376
intro 19377
imp 2145 1894
all 19379
all 19380
= 6029 2150
imp 19382 89
all 19383
imp 19384 89
+ 2155 720
= 17 19386
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
imp 19385 19391
imp 19392 89
imp 19393 89
imp 19381 19394
imp 19395 89
imp 19396 89
imp 1367 19397
imp 19398 89
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
all 19403
imp 19404 89
imp 2145 2244
all 19406
all 19407
= 7197 2150
imp 19409 89
all 19410
imp 19411 89
+ 2155 1414
= 17 19413
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
imp 19412 19418
imp 19419 89
imp 19420 89
imp 19408 19421
imp 19422 89
imp 19423 89
imp 1367 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
imp 2509 19005
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
imp 4234 19437
imp 2458 19438
imp 19439 89
imp 2227 19440
imp 19441 89
imp 19442 89
imp 2477 19443
imp 19444 89
imp 2549 19030
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 6081 19450
imp 2458 19451
imp 19452 89
imp 2674 19453
imp 19454 89
imp 19455 89
imp 2534 19456
imp 19457 89
imp 18934 18948
imp 19458 19459
imp 19445 19460
imp 18997 19461
imp 19432 19462
imp 2145 2495
all 19464
all 19465
= 7370 2150
imp 19467 89
all 19468
imp 19469 89
+ 2155 1878
= 17 19471
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 19470 19476
imp 19477 89
imp 19478 89
imp 19466 19479
imp 19480 89
imp 19481 89
imp 1367 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 2877 2226
imp 2470 2226
imp 3407 2897
all 19493
all 19494
imp 19495 4102
imp 19496 89
imp 19497 89
imp 1367 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
imp 19506 19077
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 6081 19511
imp 2922 19512
imp 19513 89
imp 19492 19514
imp 19515 89
imp 19516 89
imp 19491 19517
imp 19518 89
imp 6149 9473
imp 6050 19520
imp 19519 19521
imp 19069 19522
imp 19490 19523
all 19524
imp 2145 2897
all 19526
all 19527
= 7500 2150
imp 19529 89
all 19530
imp 19531 89
+ 2155 2228
= 17 19533
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
imp 19532 19538
imp 19539 89
imp 19540 89
imp 19528 19541
imp 19542 89
imp 19543 89
imp 1367 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 19552 19150
all 19553
all 19554
imp 2145 4086
all 19556
all 19557
= 7632 2150
imp 19559 89
all 19560
imp 19561 89
+ 2155 2479
= 17 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 19562 19568
imp 19569 89
imp 19570 89
imp 19558 19571
imp 19572 89
imp 19573 89
imp 1367 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19582 19202
all 19583
all 19584
all 19585
imp 2145 6271
all 19587
all 19588
= 3238 2150
imp 19590 89
all 19591
imp 19592 89
+ 2155 549
= 17 19594
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
imp 19593 19599
imp 19600 89
imp 19601 89
imp 19589 19602
imp 19603 89
imp 19604 89
imp 1367 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
= 5992 1878
imp 19614 89
imp 5991 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 4234 19620
imp 19621 89
imp 2227 19622
imp 19623 89
= 7500 2480
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
imp 7499 19629
imp 19630 89
imp 19631 89
imp 7951 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
imp 7495 19637
imp 7960 19638
imp 19639 89
imp 7491 19640
imp 19641 89
imp 19642 89
imp 7921 19643
imp 19644 89
imp 19645 6150
imp 19255 19646
imp 19624 19647
imp 19613 19648
all 19649
all 19650
all 19651
all 19652
imp 14423 5976
imp 19654 89
imp 19655 89
imp 1367 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
= 5992 2228
imp 19665 89
imp 5991 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 4234 19671
imp 19672 89
imp 2227 19673
imp 19674 89
imp 9010 776
imp 1825 9027
all 19677
all 19678
imp 19679 1993
imp 19680 89
imp 19681 89
imp 1367 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
= 3258 2882
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 4247 19695
imp 19696 89
imp 19697 89
imp 19690 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 389 19703
imp 9050 19704
imp 19705 89
imp 1977 19706
imp 19707 89
imp 19708 89
imp 19676 19709
imp 19710 89
= 7632 2882
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
imp 7631 19716
imp 19717 89
imp 19718 89
imp 9041 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
imp 7627 19724
imp 9050 19725
imp 19726 89
imp 7623 19727
imp 19728 89
imp 19729 89
imp 9011 19730
imp 19731 89
imp 19732 6065
imp 19711 19733
imp 19675 19734
imp 19664 19735
all 19736
all 19737
all 19738
all 19739
all 19740
imp 14596 5976
imp 19742 89
imp 19743 89
imp 1367 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
= 3258 4071
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
imp 4247 19757
imp 19758 89
imp 19759 89
imp 14813 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 389 19765
imp 9143 19766
imp 19767 89
imp 1977 19768
imp 19769 89
imp 19770 89
imp 14799 19771
imp 19772 89
= 6029 4071
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
imp 6028 19778
imp 19779 89
imp 19780 89
imp 9134 19781
imp 19782 89
imp 19783 89
all 19784
imp 19785 89
imp 5844 19786
imp 9143 19787
imp 19788 89
imp 5869 19789
imp 19790 89
imp 19791 89
imp 9104 19792
imp 19793 89
imp 19794 6065
imp 19773 19795
imp 6003 19796
imp 19752 19797
all 19798
all 19799
all 19800
all 19801
all 19802
all 19803
spec 6076 394 6682
spec 19804 142 19805
spec 19741 51 19806
spec 19653 394 19807
spec 19586 127 19808
spec 19555 17 19809
spec 19525 5 19810
spec 19463 1 19811
spec 2175 394 6682
mp 19405 19812 19813
mp 6098 19814 6682
mp 6119 19815 6682
mp 6145 19816 6682
mp 6149 19817 6682
intro 19818
intro 19819
intro 19820
intro 19821
gen 19822
gen 19823
gen 19824
gen 19825
gen 19826
gen 19827
mp 6159 19378 19828
intro 19829
imp 2877 89
imp 393 18948
imp 665 19832
spec 229 17 6682
spec 19833 1 19834
imp 2958 89
all 19836
imp 8704 89
all 19838
imp 19839 89
spec 1617 549 6682
spec 19840 17 19841
+ 549 142
+ 19843 1
= 19844 127
imp 19845 89
all 19846
imp 19847 89
= 2472 127
imp 19849 89
all 19850
imp 19851 89
+ 542 5
= 19853 17
imp 19852 19854
= 128 549
imp 19856 89
all 19857
imp 19858 89
imp 19859 796
imp 19860 89
imp 19855 19861
imp 19862 89
= 2873 142
imp 19864 89
all 19865
imp 19866 89
= 16807 127
imp 19867 19868
= 143 720
imp 19870 89
all 19871
imp 19872 89
imp 19873 776
imp 19874 89
imp 19869 19875
imp 19876 89
+ 720 5
+ 19878 1
= 19879 142
imp 19880 89
all 19881
imp 19882 89
imp 19883 294
imp 19877 19884
= 4063 394
imp 19886 89
all 19887
imp 19888 89
= 19878 142
imp 19889 19890
= 1971 1414
imp 19892 89
all 19893
imp 19894 89
imp 19895 796
imp 19896 89
imp 19891 19897
imp 19898 89
+ 9476 1
= 19900 394
imp 19901 89
all 19902
imp 19903 89
imp 19904 219
imp 19899 19905
all 19906
= 128 542
imp 19908 89
all 19909
imp 19910 89
= 18 394
imp 19911 19912
= 2220 127
imp 19914 89
all 19915
imp 19916 89
imp 19917 796
imp 19918 89
imp 19913 19919
imp 19920 89
= 174 542
imp 19922 89
all 19923
imp 19924 89
imp 19925 219
imp 19921 19926
all 19927
all 19928
spec 5948 17 6682
spec 19929 542 19930
spec 19907 5 19931
spec 19885 127 19932
mp 19863 19933 6682
* 542 5
+ 19935 1
= 19936 720
imp 19937 89
all 19938
imp 19939 89
+ 2228 720
= 184 19941
imp 19942 89
all 19943
imp 19944 89
imp 19945 2897
all 19946
all 19947
* 720 127
s 19949
+ 19950 1
+ 1414 542
s 19952
* 19953 5
s 19954
= 19951 19955
imp 19956 89
all 19957
imp 19958 89
* 1 19955
+ 19960 19949
= 17 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
imp 19959 19966
imp 19967 89
imp 19968 89
imp 19948 19969
imp 19970 89
imp 19971 89
imp 1367 19972
imp 19973 89
imp 19974 89
all 19975
imp 19976 89
imp 19977 89
all 19978
imp 19979 89
imp 4194 19134
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
imp 7192 19985
imp 4124 19986
imp 19987 89
imp 7247 19988
imp 19989 89
imp 19990 89
imp 4180 19991
imp 19992 89
imp 7360 1054
imp 6407 19186
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 7365 19999
imp 6307 20000
imp 20001 89
imp 19994 20002
imp 20003 89
imp 20004 89
imp 6393 20005
imp 20006 89
+ 2479 1414
= 184 20008
imp 20009 89
all 20010
imp 20011 89
imp 20012 4086
all 20013
all 20014
+ 1878 549
s 20016
* 20017 5
s 20018
= 695 20019
imp 20020 89
all 20021
imp 20022 89
* 1 20019
+ 20024 127
= 17 20025
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
imp 20023 20030
imp 20031 89
imp 20032 89
imp 20015 20033
imp 20034 89
imp 20035 89
imp 1367 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
+ 720 394
+ 20045 1
= 20046 142
imp 20047 89
all 20048
imp 20049 89
imp 7196 20050
imp 20044 20051
imp 20007 20052
imp 6307 20053
imp 7490 2226
imp 14434 19632
imp 20056 89
imp 20057 89
all 20058
imp 20059 89
imp 7495 20060
imp 7960 20061
imp 20062 89
imp 20055 20063
imp 20064 89
imp 20065 89
imp 14420 20066
imp 20067 89
= 25 394
imp 20069 89
all 20070
imp 20071 89
imp 7369 20072
imp 14691 20073
imp 20068 20074
imp 7960 20075
all 20076
imp 7622 776
imp 19690 19719
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 7627 20083
imp 9050 20084
imp 20085 89
imp 20078 20086
imp 20087 89
imp 20088 89
imp 19676 20089
imp 20090 89
imp 7499 405
imp 18711 20092
imp 20091 20093
imp 9050 20094
all 20095
all 20096
imp 713 9027
all 20098
all 20099
imp 20100 1468
imp 20101 89
imp 20102 89
imp 1367 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20111 4283
imp 19773 20112
imp 9143 20113
all 20114
all 20115
all 20116
spec 4290 720 6682
spec 20117 549 20118
spec 20097 17 20119
spec 20077 6728 20120
spec 20054 874 20121
mp 4124 20122 6682
mp 19993 20123 6682
s 9388
+ 20125 1
= 20126 20019
imp 20127 89
all 20128
imp 20129 89
+ 20024 9388
= 17 20131
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
imp 20130 20136
imp 20137 89
imp 20138 89
imp 20015 20139
imp 20140 89
imp 20141 89
imp 1367 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 4160 20150
+ 2881 542
= 184 20152
imp 20153 89
all 20154
imp 20155 89
imp 20156 6271
all 20157
all 20158
* 1878 127
s 20160
+ 20161 1
+ 2228 142
s 20163
* 20164 5
s 20165
= 20162 20166
imp 20167 89
all 20168
imp 20169 89
* 1 20166
+ 20171 20160
= 17 20172
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
imp 20170 20177
imp 20178 89
imp 20179 89
imp 20159 20180
imp 20181 89
imp 20182 89
imp 1367 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
imp 14691 20191
all 20192
imp 3372 2897
all 20194
all 20195
= 6029 3378
imp 20197 89
all 20198
imp 20199 89
+ 3383 720
= 17 20201
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
imp 20200 20206
imp 20207 89
imp 20208 89
imp 20196 20209
imp 20210 89
imp 20211 89
imp 1367 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 6207 4086
all 20221
all 20222
imp 20223 6226
imp 20224 89
imp 20225 89
imp 1367 20226
imp 20227 89
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
all 20232
imp 20233 89
+ 3287 542
= 184 20235
imp 20236 89
all 20237
imp 20238 89
imp 20239 7937
all 20240
all 20241
+ 2479 142
s 20243
* 20244 5
s 20245
= 1785 20246
imp 20247 89
all 20248
imp 20249 89
* 1 20246
+ 20251 1783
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
imp 1367 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 18711 20271
all 20272
all 20273
imp 20234 20274
imp 1779 9027
all 20276
all 20277
imp 20278 1803
imp 20279 89
imp 20280 89
imp 1367 20281
imp 20282 89
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
all 20287
imp 20288 89
imp 20111 20289
all 20290
all 20291
imp 14691 20292
all 20293
spec 1820 720 6682
spec 20294 542 20295
spec 20275 394 20296
mp 20220 20297 6682
spec 20193 127 20298
spec 20151 1 20299
mp 2958 20300 6682
mp 19980 20124 20301
imp 4247 19940
imp 19940 4247
imp 20304 89
imp 20303 20305
+ 2615 1
= 20307 720
imp 20308 89
imp 6085 20309
imp 20310 89
imp 20311 89
all 20312
imp 20313 89
imp 6081 20314
imp 20315 89
imp 19492 20316
imp 20317 89
imp 2879 2470
+ 5712 1
= 20320 1414
imp 20321 89
imp 5855 20322
imp 20323 89
imp 20324 89
all 20325
imp 20326 89
imp 5844 20327
imp 20328 89
imp 20319 20329
imp 20330 89
= 5885 1414
imp 20332 89
all 20333
imp 20334 89
imp 6123 20335
imp 20335 6123
imp 20337 89
imp 20336 20338
imp 20339 89
imp 20331 20340
imp 5844 20341
* 720 17
+ 20343 1
= 20344 1878
imp 20345 89
imp 19056 20346
imp 20347 89
imp 20348 89
all 20349
imp 20350 89
imp 7192 20351
imp 20352 89
imp 9955 20353
imp 20354 89
* 720 5
+ 20356 1
= 20357 1878
imp 20358 89
all 20359
imp 20360 89
imp 219 20361
imp 20361 219
imp 20363 89
imp 20362 20364
imp 20365 89
imp 20355 20366
imp 7192 20367
all 20368
= 970 2228
imp 20370 89
imp 969 20371
imp 20372 89
imp 20373 89
all 20374
imp 20375 89
imp 523 20376
imp 20377 89
imp 965 20378
imp 20379 89
= 3957 2228
imp 20381 89
all 20382
imp 20383 89
imp 219 20384
imp 20384 219
imp 20386 89
imp 20385 20387
imp 20388 89
imp 20380 20389
imp 523 20390
all 20391
all 20392
spec 5839 549 6682
spec 20393 394 20394
spec 20369 142 20395
spec 20342 1 20396
imp 20234 259
imp 14691 259
all 20399
spec 3779 720 6682
spec 16658 720 16659
spec 117 51 6682
mp 16656 20402 20403
mp 4124 20404 6682
mp 7365 20401 20405
spec 20400 542 20406
spec 20398 394 20407
mp 20220 20408 6682
mp 6081 20397 20409
mp 20318 20410 6682
mp 20303 6682 6682
intro 20412
intro 20413
mp 20306 20411 20414
intro 20415
dne 20416
= 143 142
imp 20418 89
all 20419
imp 20420 89
imp 4160 8712
imp 20422 89
imp 20423 89
all 20424
imp 20425 89
imp 4234 20426
imp 4124 20427
imp 20428 89
imp 2227 20429
imp 20430 89
imp 20431 89
imp 4146 20432
imp 20433 89
= 3238 2229
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 19022 20439
imp 20440 89
imp 20441 89
imp 6365 20442
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
imp 6081 20447
imp 6307 20448
imp 20449 89
imp 19492 20450
imp 20451 89
imp 20452 89
imp 6351 20453
imp 20454 89
= 1971 394
imp 20456 89
all 20457
imp 20458 89
imp 4160 6123
imp 20459 20460
imp 20455 20461
imp 6081 20462
imp 14388 18719
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 5844 20468
imp 7960 20469
imp 20470 89
imp 20319 20471
imp 20472 89
imp 20473 89
imp 14374 20474
imp 20475 89
imp 14691 19022
imp 6060 20477
imp 20476 20478
imp 5844 20479
all 20480
= 7197 2882
imp 20482 89
all 20483
imp 20484 89
imp 20485 89
imp 7196 20486
imp 20487 89
imp 20488 89
imp 19690 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 7192 20494
imp 9050 20495
imp 20496 89
imp 7247 20497
imp 20498 89
imp 20499 89
imp 19676 20500
imp 20501 89
imp 18711 6028
imp 405 20503
imp 20502 20504
imp 7192 20505
all 20506
all 20507
imp 20111 393
imp 405 20509
imp 19773 20510
imp 389 20511
all 20512
all 20513
all 20514
spec 4330 720 6682
spec 20515 142 20516
spec 20508 127 20517
spec 20481 127 20518
spec 20463 1 20519
imp 10811 89
= 2 394
imp 20522 89
all 20523
imp 20524 89
spec 16583 142 16584
spec 112 142 6682
mp 20525 20526 20527
imp 2189 1054
= 246 1879
imp 20530 89
all 20531
imp 20532 89
imp 20533 89
imp 749 20534
imp 20535 89
imp 20536 89
imp 4160 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
imp 3854 20542
imp 4124 20543
imp 20544 89
imp 20529 20545
imp 20546 89
imp 20547 89
imp 4146 20548
imp 20549 89
= 246 2229
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
imp 749 20555
imp 20556 89
imp 20557 89
imp 14691 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
imp 3854 20563
imp 6307 20564
imp 20565 89
imp 3991 20566
imp 20567 89
imp 20568 89
imp 14677 20569
imp 20570 89
imp 20571 206
spec 4355 720 6682
spec 20572 127 20573
imp 206 2226
= 184 2229
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
imp 219 20580
imp 20581 89
imp 20582 89
imp 6365 20583
imp 20584 89
imp 20585 89
all 20586
imp 20587 89
imp 259 20588
imp 6307 20589
imp 20590 89
imp 20575 20591
imp 20592 89
imp 20593 89
imp 6351 20594
imp 20595 89
subst 20596 142 0 6682 6682
mp 20550 20574 20597
mp 1054 6682 20598
intro 20599
subst 206 0 142 6682 16589
mp 2226 20600 20601
intro 20602
mp 20521 20528 20603
mp 4234 20520 20604
mp 20434 20605 6682
spec 107 127 6682
mp 20421 20606 20607
mp 2958 20608 6682
mp 4247 20417 20609
mp 19940 20302 20610
mp 19848 19934 20611
mp 1956 6682 20612
intro 20613
gen 20614
mp 19837 19842 20615
intro 20616
dne 20617
mp 136 6682 20618
intro 20619
refl 17
law 20621
subst 777 17 0 6682 20622
subst 219 0 17 20623 8814
mp 136 6682 20624
intro 20625
mp 1589 20620 20626
intro 20627
dne 20628
mp 136 19835 20629
imp 6449 89
all 20631
spec 19840 1 19841
imp 6123 6722
imp 7755 20634
imp 20455 20635
imp 6307 20636
imp 19022 6060
imp 14691 20638
imp 20476 20639
imp 7960 20640
all 20641
imp 6028 405
imp 18711 20643
imp 20502 20644
imp 9050 20645
all 20646
all 20647
spec 20117 142 20118
spec 20648 127 20649
spec 20642 5 20650
spec 20637 1 20651
mp 4124 20652 6682
mp 20434 20653 6682
mp 6449 20654 6682
mp 20304 6682 6682
intro 20656
intro 20657
mp 20306 20411 20658
intro 20659
dne 20660
= 19951 1552
imp 20662 89
all 20663
imp 20664 89
+ 1557 19949
= 17 20666
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 20665 20671
imp 20672 89
imp 20673 89
imp 2981 20674
imp 20675 89
imp 20676 89
imp 1367 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
= 128 127
imp 20686 89
all 20687
imp 20688 89
imp 4194 7196
imp 20421 20690
imp 20007 20691
imp 7365 20692
imp 14691 7369
imp 20072 20694
imp 20068 20695
imp 7495 20696
all 20697
imp 18711 7499
imp 405 20699
imp 20091 20700
imp 7627 20701
all 20702
all 20703
spec 20515 549 20516
spec 20704 17 20705
spec 20698 17 20706
spec 20693 874 20707
= 0 549
imp 20709 89
= 2 720
imp 20711 89
all 20712
imp 20713 89
spec 16583 549 16584
spec 112 549 6682
mp 20714 20715 20716
subst 206 0 549 6682 16589
mp 4069 6682 20718
intro 20719
mp 20710 20717 20720
mp 7192 20708 20721
mp 19993 20722 6682
spec 107 17 6682
mp 20689 20723 20724
imp 541 4086
all 20726
all 20727
* 1414 142
s 20729
+ 20730 1
= 20731 12351
imp 20732 89
all 20733
imp 20734 89
+ 12356 20729
= 17 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20735 20741
imp 20742 89
imp 20743 89
imp 20728 20744
imp 20745 89
imp 20746 89
imp 1367 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
mp 19855 6682 6682
intro 20756
intro 20757
mp 19862 6682 20758
intro 20759
dne 20760
imp 19859 89
imp 665 89
imp 20763 393
spec 221 17 6682
spec 20764 542 20765
mp 19860 6682 6682
intro 20767
intro 20768
mp 19862 6682 20769
intro 20770
dne 20771
mp 19859 20772 6682
mp 796 6682 20773
intro 20774
mp 20762 20766 20775
mp 19852 20761 20776
+ 2479 549
= 184 20778
imp 20779 89
all 20780
imp 20781 89
imp 20782 4086
all 20783
all 20784
* 15909 5
s 20786
= 20126 20787
imp 20788 89
all 20789
imp 20790 89
* 1 20787
+ 20792 9388
= 17 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20791 20798
imp 20799 89
imp 20800 89
imp 20785 20801
imp 20802 89
imp 20803 89
imp 1367 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 7755 20812
spec 20193 5 20298
spec 20813 1 20814
mp 6449 20815 6682
subst 20755 19853 17 20777 20816
mp 20685 20725 20817
mp 19940 20661 20818
mp 4247 20655 20819
mp 6619 6682 20820
intro 20821
gen 20822
mp 20632 20633 20823
intro 20824
dne 20825
mp 294 6682 20826
intro 20827
spec 112 17 6682
subst 393 0 1 6842 20829
mp 294 6682 20830
intro 20831
mp 207 20828 20832
intro 20833
dne 20834
mp 294 20630 20835
intro 20836
= 4063 5
imp 20838 89
all 20839
imp 20840 89
imp 20841 89
imp 20842 19056
spec 589 549 6682
spec 20843 51 20844
mp 19831 20845 6682
mp 2922 20837 20846
mp 1017 6682 20847
intro 20848
mp 6061 6682 6682
intro 20850
intro 20851
mp 6063 6682 20852
intro 20853
dne 20854
= 246 1532
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
imp 749 20860
imp 20861 89
imp 20862 89
imp 2992 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 3854 20868
imp 2922 20869
imp 20870 89
imp 2190 20871
imp 20872 89
imp 20873 89
imp 2978 20874
imp 20875 89
imp 8704 20537
imp 20877 89
imp 20878 89
all 20879
imp 20880 89
imp 3854 20881
imp 4124 20882
imp 20883 89
imp 3991 20884
imp 20885 89
imp 20886 89
imp 8690 20887
imp 20888 89
imp 20889 206
spec 4355 549 6682
spec 20890 5 20891
imp 206 776
= 184 1879
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
imp 219 20898
imp 20899 89
imp 20900 89
imp 4194 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 259 20906
imp 4124 20907
imp 20908 89
imp 20893 20909
imp 20910 89
imp 20911 89
imp 4180 20912
imp 20913 89
subst 20914 542 0 6682 6682
mp 20876 20892 20915
subst 797 5 0 20916 8006
spec 112 394 6682
subst 19022 0 5 20917 20918
mp 6060 20855 20919
subst 1114 1 0 20920 6841
imp 2958 20863
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 3854 20926
imp 2922 20927
imp 20928 89
imp 8819 20929
imp 20930 89
imp 20931 89
imp 2944 20932
imp 20933 89
spec 20890 17 20891
imp 206 1054
imp 4160 20901
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
imp 259 20941
imp 4124 20942
imp 20943 89
imp 20936 20944
imp 20945 89
imp 20946 89
imp 4146 20947
imp 20948 89
= 5992 0
imp 20950 89
imp 5991 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 4234 20956
imp 20957 89
imp 2227 20958
imp 20959 89
= 19936 0
imp 20961 89
imp 6085 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 6081 20967
imp 20968 89
imp 19306 20969
imp 20970 89
imp 20971 206
spec 5962 142 6682
spec 20972 127 20973
= 20307 5
imp 20975 89
imp 6085 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
imp 6081 20981
imp 20982 89
imp 19492 20983
imp 20984 89
subst 20985 542 0 6682 6682
mp 20960 20974 20986
subst 20949 127 0 20987 6682
mp 20934 20935 20988
subst 18948 0 1 20921 20989
mp 1017 6682 20990
intro 20991
mp 2923 20849 20992
intro 20993
dne 20994
mp 1017 6682 20995
intro 20996
imp 8704 19134
imp 20998 89
imp 20999 89
all 21000
imp 21001 89
imp 7192 21002
imp 4124 21003
imp 21004 89
imp 7188 21005
imp 21006 89
imp 21007 89
imp 8690 21008
imp 21009 89
imp 21010 206
imp 4067 21011
= 695 2229
imp 21013 89
all 21014
imp 21015 89
imp 21016 89
imp 294 21017
imp 21018 89
imp 21019 89
imp 14691 21020
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
imp 255 21025
imp 6307 21026
imp 21027 89
imp 987 21028
imp 21029 89
imp 21030 89
imp 14677 21031
imp 21032 89
imp 21033 206
imp 6253 21034
all 21035
spec 4325 549 6682
spec 21036 542 21037
spec 21012 5 21038
mp 2877 21039 6682
mp 6050 21040 6682
subst 797 5 0 21041 8006
subst 19022 0 5 21042 20918
mp 6060 20855 21043
subst 1114 1 0 21044 6841
imp 8725 206
imp 4067 21046
spec 21036 127 21037
spec 21047 17 21048
mp 2877 21049 6682
mp 6024 21050 6682
subst 18948 0 1 21045 21051
mp 1017 6682 21052
intro 21053
mp 19831 20997 21054
intro 21055
dne 21056
intro 21057
intro 21058
intro 21059
intro 21060
intro 21061
gen 21062
gen 21063
gen 21064
gen 21065
gen 21066
gen 21067
gen 21068
gen 21069
mp 6077 19830 21070
intro 21071
imp 796 2189
* 17 0
+ 21074 1
= 21075 0
imp 21076 89
imp 453 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
imp 255 21082
imp 21083 89
imp 21073 21084
imp 21085 89
= 970 0
imp 21087 89
imp 969 21088
imp 21089 89
imp 21090 89
all 21091
imp 21092 89
imp 523 21093
imp 21094 89
imp 965 21095
imp 21096 89
= 3957 0
imp 21098 89
imp 969 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 523 21104
imp 21105 89
imp 3956 21106
imp 21107 89
imp 21108 119
imp 21097 21109
= 162 0
imp 21111 89
imp 1010 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
imp 389 21117
imp 21118 89
imp 2108 21119
imp 21120 89
imp 1054 206
= 1011 0
imp 21123 89
imp 1010 21124
imp 21125 89
imp 21126 89
all 21127
imp 21128 89
imp 389 21129
imp 21130 89
imp 21122 21131
imp 21132 89
imp 21133 119
imp 21121 21134
all 21135
all 21110
all 21137
spec 3973 0 6682
spec 21138 5 21139
spec 21136 1 21140
spec 21110 0 21141
mp 5960 21142 6682
intro 16589
mp 21073 6682 21144
* 5 0
+ 21146 0
= 21147 0
imp 21148 89
imp 255 21149
imp 21150 89
spec 21080 0 6682
mp 255 6682 6682
+ 21074 0
= 21154 1
+ 0 0
+ 1 0
= 21154 21157
mul0 5
law 21159
refl 21147
law 21161
subst 21158 21146 0 21160 21162
subst 21155 21156 0 18339 21163
mp 21148 21153 21164
intro 21165
mp 21151 21152 21166
intro 21167
intro 21168
mp 21083 21145 21169
intro 21170
mp 21086 21143 21171
intro 21172
gen 21173
gen 21174
mp 5963 21072 21175
intro 21176
+ 9474 1
= 21178 9486
imp 21179 89
all 21180
imp 21181 89
= 19 150
imp 21183 89
all 21184
imp 21185 89
imp 21186 405
spec 181 1 6682
spec 180 5 21188
spec 21187 17 21189
= 174 9486
imp 21191 89
all 21192
imp 21193 89
= 21178 150
imp 21195 89
all 21196
imp 21197 89
+ 17094 1
= 21199 148
imp 21200 89
all 21201
imp 21202 89
= 149 5
imp 21204 89
all 21205
imp 21206 89
= 21199 5
imp 21208 89
all 21209
imp 21210 89
imp 21207 21211
imp 21203 21212
= 17237 17
imp 21214 89
all 21215
imp 21216 89
= 17237 5
imp 21218 89
all 21219
imp 21220 89
imp 123 21221
imp 21217 21222
all 21223
spec 140 42 6682
spec 21224 25 21225
spec 21213 9484 21226
= 42 25
imp 9475 21211
spec 125 42 6682
spec 21229 25 21230
= 1 150
refl 25
law 21233
subst 21232 25 42 17999 21234
mp 21228 21231 21235
mp 21198 21227 21236
= 143 9486
imp 21238 89
all 21239
imp 21240 89
= 149 394
imp 21242 89
all 21243
imp 21244 89
imp 8976 21207
imp 21245 21246
+ 3367 1
= 21248 17
imp 21249 89
all 21250
imp 21251 89
= 21248 5
imp 21253 89
all 21254
imp 21255 89
imp 123 21256
imp 21252 21257
all 21258
spec 140 25 6682
spec 21259 127 21260
spec 21247 9484 21261
mp 5943 21262 6682
= 127 9484
imp 9473 8976
spec 125 127 6682
spec 21265 9484 21266
= 1 2571
mp 5935 6682 6682
intro 21269
intro 21270
mp 5938 6682 21271
intro 21272
dne 21273
= 128 150
imp 21275 89
all 21276
imp 21277 89
= 143 148
imp 21279 89
all 21280
imp 21281 89
imp 21207 665
imp 21282 21283
= 1971 17
imp 21285 89
all 21286
imp 21287 89
imp 123 8976
imp 21288 21289
all 21290
spec 140 17 6682
spec 21291 25 21292
spec 21284 127 21293
= 25 25
spec 21276 1 6682
mp 21295 21296 21234
intro 21297
mp 21278 21294 21298
mp 5943 21299 6682
mp 5933 21274 21300
refl 18
law 21302
subst 21268 18 127 21301 21303
subst 9473 18 9484 9514 21304
mp 21264 21267 21305
mp 21241 21263 21306
mp 21194 21237 21307
mp 21182 21190 21308
intro 21309
intro 21310
gen 21311
gen 21312
gen 21313
gen 21314
mp 5949 21177 21315
intro 21316
imp 749 89
spec 589 1 6682
spec 588 0 21319
= 184 17
imp 21321 89
all 21322
imp 21323 89
spec 196 5 6682
= 695 142
imp 21326 89
all 21327
imp 21328 89
imp 665 14744
imp 21329 21330
imp 123 4272
imp 6623 21332
all 21333
spec 140 6 6682
spec 21334 17 21335
spec 21331 5 21336
imp 2145 1464
all 21338
all 21339
= 3258 2150
imp 21341 89
all 21342
imp 21343 89
+ 2155 394
= 17 21345
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
imp 21344 21350
imp 21351 89
imp 21352 89
imp 21340 21353
imp 21354 89
imp 21355 89
imp 1367 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
= 7 51
imp 21365 89
all 21366
imp 21367 89
imp 2145 1704
all 21369
all 21370
imp 21371 2164
imp 21372 89
imp 21373 89
imp 1367 21374
imp 21375 89
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 14744
imp 2145 21383
imp 3766 21384
imp 523 21385
imp 1588 21386
= 3258 5
imp 21388 89
all 21389
imp 21390 89
imp 4384 21391
imp 3456 21392
imp 18971 21393
imp 4234 21394
imp 2269 21395
all 21396
all 21397
imp 2549 4585
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 389 21403
imp 2458 21404
imp 21405 89
imp 1977 21406
imp 21407 89
imp 21408 89
imp 2534 21409
imp 21410 89
imp 4435 4272
imp 3456 21412
imp 21411 21413
imp 389 21414
imp 2458 21415
all 21416
all 21417
all 21418
spec 4281 17 6682
spec 21419 5 21420
spec 21398 1 21421
spec 4278 51 21422
spec 21387 17 21423
mp 2051 21424 6682
imp 665 259
imp 389 21426
spec 16649 17 16650
spec 21427 5 21428
spec 16658 17 16659
mp 16656 21430 20403
mp 2051 21431 6682
mp 523 21429 21432
mp 132 21433 6682
mp 255 21425 21434
mp 3739 21435 6682
spec 190 1 6682
spec 189 0 21437
mp 749 21438 6682
mp 21368 21436 21439
spec 2175 17 6682
mp 21364 21440 21441
mp 1431 21337 21442
mp 132 21443 6682
mp 21324 21325 21444
intro 21445
mp 21318 21320 21446
intro 21447
intro 21448
intro 21449
gen 21450
gen 21451
gen 21452
mp 5929 21317 21453
intro 21454
imp 302 294
spec 221 5 6682
spec 21456 1 21457
mp 215 21458 6682
imp 5933 402
imp 147 206
imp 21461 89
imp 21460 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
spec 21465 1 6682
mp 5914 6682 8740
mp 132 6682 6682
intro 21470
dne 21471
intro 21472
mp 5915 21469 21473
intro 21474
mp 5918 21468 21475
intro 21476
mp 21467 6682 21477
intro 21478
gen 21479
mp 218 21459 21480
intro 21481
dne 21482
mp 5921 6682 21483
intro 21484
= 21157 5
imp 219 21486
imp 123 2189
imp 21488 89
imp 21487 21489
imp 21490 89
spec 5919 0 6682
+ 5 0
= 21493 1
spec 229 1 6682
spec 228 5 21495
mp 219 21496 6682
mp 123 21497 6682
add0 1
law 21499
subst 21494 1 5 21498 21500
intro 21501
mp 21487 6682 21502
mp 21488 21503 21144
intro 21504
mp 21491 21492 21505
intro 21506
mp 5921 6682 21507
intro 21508
mp 215 21485 21509
intro 21510
dne 21511
gen 21512
gen 21513
mp 5923 21455 21514
intro 21515
s 5897
+ 21517 1
= 21518 5
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
s 15454
+ 21524 1
= 21525 5
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
= 8 15454
imp 21531 89
all 21532
imp 21533 89
imp 21530 21534
s 18
spec 1177 21536 6682
spec 21535 1 21537
= 6124 542
imp 21539 89
all 21540
imp 21541 89
spec 196 394 6682
* 549 21517
+ 21544 1
= 21545 542
imp 21546 89
all 21547
imp 21548 89
= 6124 21544
imp 21550 89
all 21551
imp 21552 89
* 720 21524
= 3238 21554
imp 21555 89
all 21556
imp 21557 89
+ 21554 1
= 21559 5
imp 21560 89
all 21561
imp 21562 89
= 3238 5
imp 21564 89
all 21565
imp 21566 89
imp 21563 21567
imp 21558 21568
= 6029 17
imp 21570 89
all 21571
imp 21572 89
imp 123 16426
imp 21573 21574
all 21575
s 21536
* 542 21577
spec 140 593 6682
spec 21576 21578 21579
spec 21569 394 21580
s 5846
+ 21582 1
= 21583 21544
imp 21584 89
all 21585
imp 21586 89
= 6124 21582
imp 21588 89
all 21589
imp 21590 89
s 4696
= 3238 21592
imp 21593 89
all 21594
imp 21595 89
+ 21592 1
= 21597 5
imp 21598 89
all 21599
imp 21600 89
imp 21601 21567
imp 21596 21602
spec 21576 21524 21579
spec 21603 21578 21604
= 2472 5
imp 21606 89
all 21607
imp 21608 89
= 3238 6
imp 21610 89
all 21611
imp 21612 89
imp 21609 21613
spec 190 394 6682
spec 21614 15454 21615
mp 5850 21616 6682
mp 21591 21605 21617
+ 593 591
+ 21619 1
= 21620 21544
imp 21621 89
all 21622
imp 21623 89
= 21583 21619
imp 21625 89
all 21626
imp 21627 89
+ 1480 593
= 21597 21629
imp 21630 89
all 21631
imp 21632 89
+ 21629 1
= 21634 5
imp 21635 89
all 21636
imp 21637 89
imp 21638 21601
imp 21633 21639
s 2586
+ 21641 1
= 21642 17
imp 21643 89
all 21644
imp 21645 89
= 21642 5
imp 21647 89
all 21648
imp 21649 89
imp 123 21650
imp 21646 21651
all 21652
+ 591 313
spec 140 21524 6682
spec 21653 21654 21655
spec 21640 21578 21656
= 21524 21654
= 21582 1
imp 21659 21601
spec 125 21524 6682
spec 21660 21654 21661
+ 51 17894
= 1 21619
= 21619 1
+ 51 127
+ 17947 21666
+ 51 394
+ 21668 17947
= 21669 1
+ 142 21666
+ 51 21671
+ 394 17947
+ 51 21673
= 21674 246
= 21673 1
+ 51 9437
+ 51 5845
= 21678 246
refl 21677
law 21680
subst 21679 9437 17667 17868 21681
spec 17794 127 17800
subst 21676 21677 17894 21682 21683
refl 21672
law 21685
subst 21675 21671 17894 21684 21686
+ 21668 1
= 21688 17793
+ 17682 1
= 21690 17903
all 21691
spec 23 51 6682
spec 21692 142 21693
spec 21689 21666 21694
subst 21670 21672 21663 21687 21695
+ 17947 313
+ 21668 591
= 21698 21688
= 591 1
+ 127 51
= 143 17329
spec 15 127 6682
spec 21702 51 21703
= 1 17950
= 17950 1
+ 127 0
s 21707
+ 142 0
s 21709
= 21710 208
add0 127
law 21712
refl 21708
law 21714
subst 21711 21707 127 21713 21715
addS 127 0
law 21717
subst 21706 21708 313 21716 21718
refl 21701
law 21720
subst 21705 21701 313 21719 21721
subst 21700 21701 21666 21704 21722
refl 21697
law 21724
subst 21699 313 21666 21723 21725
+ 1 591
= 21619 21727
= 593 1
= 1 17952
= 17952 1
+ 394 0
s 21732
= 21733 208
add0 142
law 21735
refl 21710
law 21737
subst 21734 21709 142 21736 21738
addS 142 0
law 21740
subst 21731 21710 591 21739 21741
refl 17950
law 21743
subst 21730 17950 591 21742 21744
subst 21729 17950 17947 17955 21745
refl 21654
law 21747
subst 21728 591 17947 21746 21748
subst 21665 21697 21667 21726 21749
subst 21665 21667 21663 21696 21750
subst 21664 21654 21663 21751 21748
+ 17894 51
+ 17897 51
= 21754 1
+ 51 17944
+ 51 17945
= 21757 246
refl 21756
law 21759
subst 21758 17944 17894 17961 21760
+ 17897 1
+ 51 17806
= 21762 21763
spec 21692 17667 21693
spec 21764 51 21765
subst 21755 21756 21663 21761 21766
s 17894
= 1 21754
+ 17894 0
s 21770
+ 17897 0
s 21772
= 21773 208
add0 17894
law 21775
refl 21771
law 21777
subst 21774 21770 17894 21776 21778
addS 17894 0
law 21780
subst 21755 21771 21768 21779 21781
refl 21753
law 21783
subst 21769 21753 21768 21782 21784
= 21582 208
refl 21524
law 21787
subst 21786 15454 17894 17985 21788
subst 21659 21768 21753 21785 21789
subst 21659 21753 21663 21767 21790
subst 21659 21663 21654 21752 21791
mp 21658 21662 21792
mp 21628 21657 21793
* 549 313
* 549 183
+ 21795 21796
+ 21797 1
= 21798 21544
imp 21799 89
all 21800
imp 21801 89
= 21620 21797
imp 21803 89
all 21804
imp 21805 89
* 720 591
* 720 313
+ 21807 21808
= 21634 21809
imp 21810 89
all 21811
imp 21812 89
+ 21809 1
= 21814 5
imp 21815 89
all 21816
imp 21817 89
imp 21818 21638
imp 21813 21819
+ 1923 1480
+ 21821 1
= 21822 17
imp 21823 89
all 21824
imp 21825 89
= 21822 5
imp 21827 89
all 21828
imp 21829 89
imp 123 21830
imp 21826 21831
all 21832
* 542 183
* 542 6
+ 21834 21835
spec 140 21654 6682
spec 21833 21836 21837
spec 21820 21578 21838
= 592 21796
imp 21840 89
all 21841
imp 21842 89
= 3258 21795
imp 21844 89
all 21845
imp 21846 89
= 6124 21807
imp 21848 89
all 21849
imp 21850 89
+ 21807 5
= 21634 21852
imp 21853 89
all 21854
imp 21855 89
imp 21391 21856
imp 21851 21857
* 1414 593
= 3238 21859
imp 21860 89
all 21861
imp 21862 89
+ 1923 17
+ 21864 1
+ 21859 5
= 21865 21866
imp 21867 89
all 21868
imp 21869 89
imp 123 21870
imp 21863 21871
all 21872
= 6029 127
imp 21874 89
all 21875
imp 21876 89
+ 3411 17
+ 21878 1
= 21879 150
imp 21880 89
all 21881
imp 21882 89
imp 123 21883
imp 21877 21884
all 21885
all 21886
spec 159 591 6682
spec 21887 21834 21888
spec 21873 313 21889
spec 21858 21835 21890
= 20357 542
imp 21892 89
imp 19056 21893
imp 21894 89
imp 21895 89
all 21896
imp 21897 89
imp 7192 21898
imp 21899 89
imp 7188 21900
imp 21901 89
* 720 6
= 6124 21903
imp 21904 89
all 21905
imp 21906 89
imp 21902 21907
imp 7192 21908
= 762 549
imp 21910 89
imp 453 21911
imp 21912 89
imp 21913 89
all 21914
imp 21915 89
imp 255 21916
imp 21917 89
imp 987 21918
imp 21919 89
= 3238 5818
imp 21921 89
all 21922
imp 21923 89
imp 21920 21924
imp 255 21925
all 21926
spec 5826 142 6682
spec 21927 542 21928
spec 21909 17 21929
mp 5844 21930 6682
mp 5868 21931 6682
mp 21847 21891 21932
= 20357 394
imp 21934 89
imp 19056 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
imp 7192 21940
imp 21941 89
imp 7188 21942
imp 21943 89
= 3258 21903
imp 21945 89
all 21946
imp 21947 89
imp 21944 21948
imp 7192 21949
= 762 542
imp 21951 89
imp 453 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
imp 255 21957
imp 21958 89
imp 987 21959
imp 21960 89
= 6124 5818
imp 21962 89
all 21963
imp 21964 89
imp 21961 21965
imp 255 21966
all 21967
spec 5826 127 6682
spec 21968 542 21969
spec 21950 5 21970
mp 5844 21971 6682
mp 5882 21972 6682
mp 21843 21933 21973
mp 21806 21839 21974
= 21836 21578
= 21797 1
imp 21977 21818
spec 125 21836 6682
spec 21978 21578 21979
* 17 542
+ 542 542
+ 21981 21982
+ 1619 21983
= 1 21544
= 21544 1
+ 51 9484
+ 51 21987
* 542 21988
+ 51 9486
+ 51 21990
* 549 21991
= 21992 1
+ 21981 542
+ 1619 21994
+ 542 21995
* 17 549
* 127 549
+ 21998 549
+ 21997 21999
+ 549 22000
= 22001 1
+ 542 21994
+ 1619 22003
+ 549 21999
+ 21997 22005
+ 21997 1
= 22006 22007
+ 21998 1
+ 549 22009
+ 21998 2472
= 22010 22011
+ 720 8
+ 5 2873
= 22013 22014
all 22015
spec 34 542 6682
spec 22016 21981 22017
spec 22012 542 22018
refl 22004
law 22020
subst 22008 22003 21983 22019 22021
+ 549 22007
+ 21997 2472
= 22023 22024
spec 22016 1619 22017
spec 22025 21994 22026
subst 22002 22004 21984 22022 22027
* 542 51
* 542 21987
+ 22029 22030
* 549 51
* 549 21990
+ 22032 22033
= 22034 1
+ 542 22030
+ 549 22033
= 22037 2472
= 22033 1
+ 1619 21981
+ 542 22040
+ 21997 21998
+ 549 22042
= 22043 1
+ 542 21981
+ 1619 22045
+ 549 21998
+ 21997 22047
= 22048 22007
spec 16475 21981 16476
refl 22046
law 22051
subst 22049 22045 21994 22050 22052
spec 22025 21981 22026
subst 22044 22046 21995 22053 22054
* 542 9484
+ 22029 22056
* 549 9486
+ 22032 22058
= 22059 1
+ 542 22056
+ 549 22058
= 22062 2472
= 22058 1
* 542 17
+ 19935 22065
+ 5870 5856
= 22067 1
+ 1619 22065
+ 21997 5856
= 22070 22007
* 1 549
= 2517 22072
spec 66 542 6682
spec 22073 17 22074
refl 22069
law 22076
subst 22071 22065 21981 22075 22077
+ 1 5856
= 22067 22079
spec 22073 5 22074
refl 22066
law 22082
subst 22080 19935 1619 22081 22083
subst 22068 22069 22040 22078 22084
* 549 25
+ 5870 2517
= 22086 22087
* 720 8
+ 20356 2924
= 22089 22090
all 22091
spec 74 542 6682
spec 22092 5 22093
spec 22088 17 22094
subst 22064 22066 22040 22085 22095
refl 22061
law 22097
subst 22063 22056 22040 22096 22098
+ 1 22058
= 22059 22100
spec 53 542 6682
refl 22057
law 22103
subst 22101 22029 542 22102 22104
subst 22060 22061 22041 22099 22105
* 549 246
+ 22032 2517
= 22107 22108
spec 22092 51 22093
spec 22109 9484 22110
subst 22039 22057 22041 22106 22111
subst 22039 22041 21995 22055 22112
refl 22036
law 22114
subst 22038 22030 21995 22113 22115
+ 1 22033
= 22034 22117
refl 22031
law 22119
subst 22118 22029 542 22102 22120
subst 22035 22036 21996 22116 22121
spec 22109 21987 22110
subst 21993 22031 21996 22122 22123
subst 21993 21996 21984 22028 22124
= 21544 2517
= 21517 1
+ 21987 51
+ 21990 51
= 22129 1
+ 9484 51
+ 51 22131
+ 9486 51
+ 51 22133
= 22134 246
= 22133 1
+ 51 17
+ 5 22137
spec 17708 17 17709
+ 5 18950
+ 17 21701
= 22141 25
spec 9512 51 9513
refl 22140
law 22144
subst 22142 18950 22137 22143 22145
spec 14292 51 14293
subst 22136 22140 22138 22146 22147
subst 22136 22138 21987 22139 22148
refl 22132
law 22150
subst 22135 22131 21987 22149 22151
+ 21990 1
+ 51 14290
= 22153 22154
spec 21692 9484 21693
spec 22155 51 22156
subst 22130 22132 21988 22152 22157
s 21987
= 1 22129
+ 21987 0
s 22161
+ 21990 0
s 22163
= 22164 208
add0 21987
law 22166
refl 22162
law 22168
subst 22165 22161 21987 22167 22169
addS 21987 0
law 22171
subst 22130 22162 22159 22170 22172
refl 22128
law 22174
subst 22160 22128 22159 22173 22175
= 21517 208
= 5897 1
s 9484
= 1 22133
+ 9484 0
s 22181
+ 9486 0
s 22183
= 22184 208
add0 9484
law 22186
refl 22182
law 22188
subst 22185 22181 9484 22187 22189
addS 9484 0
law 22191
subst 22136 22182 22179 22190 22192
refl 22131
law 22194
subst 22180 22131 22179 22193 22195
= 5897 208
refl 21536
law 22198
subst 22197 18 9484 9514 22199
subst 22178 22179 22131 22196 22200
subst 22178 22131 21987 22149 22201
refl 21577
law 22203
subst 22177 21536 21987 22202 22204
subst 22127 22159 22128 22176 22205
subst 22127 22128 21988 22158 22206
refl 21578
law 22208
subst 22126 21577 21988 22207 22209
subst 21986 21989 21984 22125 22210
subst 21985 21578 21984 22211 22209
+ 1619 542
+ 21994 22213
+ 21997 549
+ 21999 22215
= 22216 1
+ 1619 21982
+ 21981 22218
+ 21998 22007
+ 21997 22009
= 22220 22221
* 142 720
+ 22223 8
+ 22223 1
+ 5 22225
= 22224 22226
all 22227
spec 34 21981 6682
spec 22228 1619 22229
spec 22222 21982 22230
+ 542 22213
+ 21981 22232
+ 549 22215
+ 21998 22234
= 22235 22009
spec 22025 542 22026
refl 22233
law 22238
subst 22236 22232 22218 22237 22239
+ 21999 1
= 22241 22011
+ 22223 5
+ 22243 1
= 22244 22224
all 22245
spec 23 21981 6682
spec 22246 542 22247
spec 22242 22213 22248
subst 22217 22233 22219 22240 22249
subst 22217 22219 21984 22231 22250
+ 21994 21835
+ 21999 21796
= 22253 22241
= 21796 1
* 542 17682
* 549 22137
= 22257 1
+ 542 1619
spec 16475 1619 16476
+ 22029 19935
+ 22032 5870
= 22262 1
+ 542 19935
+ 549 5870
= 22265 2472
refl 22264
law 22267
subst 22266 19935 1619 22081 22268
+ 1 5870
= 22262 22270
refl 22261
law 22272
subst 22271 22029 542 22102 22273
subst 22263 22264 22259 22269 22274
spec 22109 5 22110
subst 22258 22261 22259 22275 22276
subst 22258 22259 22213 22260 22277
= 21796 2517
= 183 1
= 18950 1
s 21493
+ 17 0
s 22283
= 22284 208
add0 5
law 22286
refl 22282
law 22288
subst 22285 21493 5 22287 22289
addS 5 0
law 22291
subst 22281 22282 6 22290 22292
subst 18951 17674 6 22293 18956
subst 22280 17674 17682 18954 22294
refl 21835
law 22296
subst 22279 6 17682 22295 22297
subst 22255 22256 22213 22278 22298
refl 22252
law 22300
subst 22254 21835 22213 22299 22301
+ 1 21796
= 21797 22303
= 21795 1
* 542 22137
* 549 21666
= 22307 1
+ 22029 22065
+ 22032 5856
= 22310 1
+ 542 22065
+ 549 5856
= 22313 2472
refl 22312
law 22315
subst 22314 22065 21981 22075 22316
= 22310 22079
refl 22309
law 22319
subst 22318 22029 542 22102 22320
subst 22311 22312 22045 22317 22321
spec 22109 17 22110
subst 22308 22309 22045 22322 22323
subst 22308 22045 21994 22050 22324
= 21795 2517
= 313 1
= 1 21701
= 21701 1
= 21708 208
add0 17
law 22331
refl 22284
law 22333
subst 22330 22283 17 22332 22334
addS 17 0
law 22336
subst 22329 22284 183 22335 22337
refl 18950
law 22339
subst 22328 18950 183 22338 22340
subst 22327 18950 22137 22143 22341
refl 21834
law 22343
subst 22326 183 22137 22342 22344
subst 22305 22306 21994 22325 22345
refl 21836
law 22347
subst 22304 21834 21994 22346 22348
subst 21977 22252 22214 22302 22349
subst 21977 22214 21984 22251 22350
subst 21977 21984 21578 22212 22351
mp 21976 21980 22352
mp 21802 21975 22353
mp 21624 21794 22354
mp 21587 21618 22355
mp 21553 21581 22356
imp 21522 21549
imp 21549 21522
imp 22359 89
imp 22358 22360
= 20344 549
imp 22362 89
imp 19056 22363
imp 22364 89
imp 22365 89
all 22366
imp 22367 89
imp 7192 22368
imp 22369 89
imp 9955 22370
imp 22371 89
= 20357 549
imp 22373 89
all 22374
imp 22375 89
imp 219 22376
imp 22376 219
imp 22378 89
imp 22377 22379
imp 22380 89
imp 22372 22381
imp 7192 22382
* 1414 17
+ 22384 1
= 22385 720
imp 22386 89
imp 19100 22387
imp 22388 89
imp 22389 89
all 22390
imp 22391 89
imp 7365 22392
imp 22393 89
imp 7361 22394
imp 22395 89
* 1414 5
+ 22397 1
= 22398 720
imp 22399 89
all 22400
imp 22401 89
imp 219 22402
imp 22402 219
imp 22404 89
imp 22403 22405
imp 22406 89
imp 22396 22407
imp 7365 22408
all 22409
= 970 1414
imp 22411 89
imp 969 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 523 22417
imp 22418 89
imp 965 22419
imp 22420 89
= 3957 1414
imp 22422 89
all 22423
imp 22424 89
imp 219 22425
imp 22425 219
imp 22427 89
imp 22426 22428
imp 22429 89
imp 22421 22430
imp 523 22431
all 22432
all 22433
spec 5839 394 6682
spec 22434 542 22435
spec 22410 1 22436
spec 22383 21577 22437
mp 5844 22438 6682
mp 5896 22439 6682
mp 22358 6682 6682
intro 22441
intro 22442
mp 22361 22440 22443
intro 22444
dne 22445
mp 21522 22446 6682
mp 21549 22357 22447
mp 21542 21543 22448
intro 22449
mp 21523 21538 22450
intro 22451
intro 22452
intro 22453
intro 22454
intro 22455
gen 22456
gen 22457
gen 22458
gen 22459
gen 22460
gen 22461
gen 22462
mp 5913 21516 22463
intro 22464
all 972
imp 22466 89
= 3957 378
imp 22468 89
all 22469
imp 22470 89
= 162 1001
imp 22472 89
all 22473
imp 22474 89
+ 1001 1
= 22476 5
imp 22477 89
all 22478
imp 22479 89
= 162 5
imp 22481 89
all 22482
imp 22483 89
imp 22480 22484
imp 22475 22485
= 6164 17
imp 22487 89
all 22488
imp 22489 89
= 6164 5
imp 22491 89
all 22492
imp 22493 89
imp 123 22494
imp 22490 22495
all 22496
spec 140 70 6682
spec 22497 69 22498
spec 22486 127 22499
= 162 905
imp 22501 89
all 22502
imp 22503 89
imp 123 22504
imp 20421 22505
* 394 17
+ 22507 1
= 22508 872
imp 22509 89
all 22510
imp 22511 89
imp 123 22512
imp 20459 22513
all 22514
+ 22065 1
= 22516 163
imp 22517 89
all 22518
imp 22519 89
imp 123 22520
imp 19917 22521
all 22522
all 22523
spec 172 17 6682
spec 22524 17 22525
spec 22515 1 22526
spec 22506 5 22527
mp 20689 22528 20724
mp 219 22529 6682
mp 22471 22500 22530
imp 1015 89
all 22532
imp 22533 89
imp 389 22534
imp 22535 89
imp 21122 22536
imp 22537 89
all 1013
imp 22539 89
imp 22538 22540
all 21952
imp 22542 89
imp 21961 22543
all 22544
spec 5804 127 6682
spec 22545 17 22546
spec 22541 5 22547
mp 981 22548 6682
mp 22467 22531 22549
intro 22550
mp 5830 6682 22551
= 592 142
imp 22553 89
all 22554
imp 22555 89
spec 196 127 6682
= 592 163
imp 22558 89
all 22559
imp 22560 89
= 3258 161
imp 22562 89
all 22563
imp 22564 89
imp 22484 21391
imp 22565 22566
imp 123 8929
imp 6783 22568
all 22569
spec 140 313 6682
spec 22570 70 22571
spec 22567 127 22572
* 127 183
+ 22574 1
= 22575 163
imp 22576 89
all 22577
imp 22578 89
= 592 22574
imp 22580 89
all 22581
imp 22582 89
* 142 313
= 3258 22584
imp 22585 89
all 22586
imp 22587 89
+ 22584 1
= 22589 5
imp 22590 89
all 22591
imp 22592 89
imp 22593 21391
imp 22588 22594
spec 22570 5818 22571
spec 22595 70 22596
* 142 6
= 3258 22598
imp 22599 89
all 22600
imp 22601 89
imp 22538 22602
imp 389 22603
spec 21968 17 21969
spec 22604 5 22605
mp 523 22606 6682
mp 981 22607 6682
mp 22583 22597 22608
= 22589 905
imp 22610 89
all 22611
imp 22612 89
imp 14744 22613
imp 20421 22614
spec 22515 6 22526
spec 22615 1 22616
mp 20689 22617 20724
imp 219 89
spec 588 5 21319
mp 22619 22620 6682
mp 201 22618 22621
mp 22579 22609 22622
mp 22561 22573 22623
mp 5829 22624 6682
mp 22556 22557 22625
intro 22626
dne 22627
intro 22628
mp 5831 22552 22629
intro 22630
intro 22631
intro 22632
gen 22633
gen 22634
gen 22635
gen 22636
mp 5840 22465 22637
intro 22638
mp 988 6682 6682
intro 22640
intro 22641
mp 990 6682 22642
intro 22643
dne 22644
mp 255 22645 6682
+ 5 378
s 22647
+ 22648 1
= 22649 22574
imp 22650 89
all 22651
imp 22652 89
= 592 22648
imp 22654 89
all 22655
imp 22656 89
+ 17 1001
s 22658
= 3258 22659
imp 22660 89
all 22661
imp 22662 89
+ 22659 1
= 22664 5
imp 22665 89
all 22666
imp 22667 89
imp 22668 21391
imp 22663 22669
+ 1 69
s 22671
spec 22570 22672 22571
spec 22670 5818 22673
= 313 22672
imp 21700 21391
spec 125 313 6682
spec 22676 22672 22677
= 591 208
= 475 1
+ 1 3855
= 1 22647
= 22647 8
= 268 1719
spec 66 17 6682
spec 22684 5 22685
refl 22671
law 22687
subst 22683 69 3855 22686 22688
subst 22682 22671 22681 22689 22688
+ 3855 1
+ 2380 1
+ 1 2380
= 22692 22693
spec 15 3855 6682
spec 22694 1 22695
= 475 13
refl 762
law 22698
subst 22697 69 3855 22686 22699
subst 22680 22691 22681 22696 22700
subst 22680 22681 22671 22690 22701
= 1 475
subst 22703 762 127 6682 22699
subst 9473 762 22671 22702 22704
refl 313
law 22706
subst 22679 127 22671 22705 22707
mp 22675 22678 22708
mp 22657 22674 22709
+ 127 378
+ 22711 1
= 22712 22574
imp 22713 89
all 22714
imp 22715 89
= 22649 22711
imp 22717 89
all 22718
imp 22719 89
+ 142 1001
= 22664 22721
imp 22722 89
all 22723
imp 22724 89
+ 22721 1
= 22726 5
imp 22727 89
all 22728
imp 22729 89
imp 22730 22668
imp 22725 22731
+ 127 2574
s 22733
+ 22734 1
= 22735 17
imp 22736 89
all 22737
imp 22738 89
= 22735 5
imp 22740 89
all 22741
imp 22742 89
imp 123 22743
imp 22739 22744
all 22745
+ 17 69
spec 140 22672 6682
spec 22746 22747 22748
spec 22732 5818 22749
= 970 378
imp 22751 89
all 22752
imp 22753 89
= 22664 17823
imp 22755 89
all 22756
imp 22757 89
imp 22480 22758
imp 1060 22759
+ 5897 1
= 22761 505
imp 22762 89
all 22763
imp 22764 89
imp 123 22765
imp 1000 22766
all 22767
spec 5816 1 6682
spec 5815 17 22769
spec 22768 69 22770
spec 22760 69 22771
mp 453 22772 6682
spec 107 69 6682
mp 22754 22773 22774
mp 22720 22750 22775
= 22747 5818
= 22711 1
imp 22778 22730
spec 125 22747 6682
spec 22779 5818 22780
+ 3855 17
= 1 22574
= 22574 1
* 17 17682
* 127 22137
= 22786 1
+ 17 3855
spec 9512 3855 9513
* 17 51
+ 22790 69
* 127 51
+ 22792 378
= 22793 1
= 22711 128
refl 22747
law 22796
subst 22795 69 3855 22686 22797
+ 1 378
= 22793 22799
spec 53 17 6682
refl 22791
law 22802
subst 22800 22790 17 22801 22803
subst 22794 22747 22788 22798 22804
* 127 246
+ 22792 268
= 22806 22807
* 142 8
+ 905 907
= 22809 22810
all 22811
spec 74 17 6682
spec 22812 51 22813
spec 22808 5 22814
subst 22787 22791 22788 22805 22815
subst 22787 22788 22782 22789 22816
= 22574 268
refl 5818
law 22819
subst 22818 6 17682 22295 22820
subst 22784 22785 22782 22817 22821
subst 22783 5818 22782 22822 22820
subst 22778 22788 22782 22789 22798
subst 22778 22782 5818 22823 22824
mp 22777 22781 22825
mp 22716 22776 22826
mp 22653 22710 22827
intro 22828
mp 763 6682 6682
intro 22830
intro 22831
mp 765 6682 22832
intro 22833
dne 22834
mp 763 22829 22835
intro 22836
mp 453 6682 6682
intro 22838
intro 22839
mp 765 6682 22840
intro 22841
dne 22842
mp 453 22837 22843
intro 22844
mp 766 22845 6682
mp 22583 6682 22846
intro 22847
gen 22848
mp 768 22646 22849
intro 22850
dne 22851
intro 22852
intro 22853
gen 22854
gen 22855
gen 22856
mp 5827 22639 22857
intro 22858
+ 591 17
+ 22860 1
= 22861 150
imp 22862 89
all 22863
imp 22864 89
= 5807 22860
imp 22866 89
all 22867
imp 22868 89
s 3367
+ 22870 1
+ 593 127
= 22871 22872
imp 22873 89
all 22874
imp 22875 89
+ 22872 1
= 22877 5
imp 22878 89
all 22879
imp 22880 89
= 22871 5
imp 22882 89
all 22883
imp 22884 89
imp 22881 22885
imp 22876 22886
+ 1787 1
= 22888 17
imp 22889 89
all 22890
imp 22891 89
= 22888 5
imp 22893 89
all 22894
imp 22895 89
imp 123 22896
imp 22892 22897
all 22898
+ 313 5
s 150
spec 140 22901 6682
spec 22899 22900 22902
spec 22887 25 22903
= 22901 22900
= 5806 1
imp 22906 22885
spec 125 22901 6682
spec 22907 22900 22908
= 1 22860
s 143
= 592 22911
spec 11 127 6682
spec 22912 5 22913
refl 22900
law 22915
subst 22910 22900 22901 22914 22916
mp 22905 22909 22917
mp 22869 22904 22918
= 22877 17823
imp 22920 89
all 22921
imp 22922 89
imp 136 22923
imp 6485 22924
+ 1480 17
+ 22926 1
= 22927 505
imp 22928 89
all 22929
imp 22930 89
imp 123 22931
imp 8894 22932
all 22933
= 3238 127
imp 22935 89
all 22936
imp 22937 89
= 21865 150
imp 22939 89
all 22940
imp 22941 89
imp 123 22942
imp 22938 22943
all 22944
all 22945
spec 159 313 6682
spec 22946 17 22947
spec 22934 5 22948
spec 22925 1 22949
mp 1249 22950 6682
mp 123 22951 6682
mp 22865 22919 22952
intro 22953
intro 22954
gen 22955
gen 22956
gen 22957
gen 22958
mp 5817 22859 22959
intro 22960
imp 790 89
all 22962
imp 796 4991
= 799 394
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
imp 409 22969
imp 22970 89
imp 255 22971
imp 22972 89
imp 22964 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
spec 814 17 6682
spec 22978 5 22979
spec 972 1 6682
= 22476 394
imp 22982 89
imp 1010 22983
imp 22984 89
imp 22985 89
all 22986
imp 22987 89
imp 389 22988
imp 22989 89
imp 1977 22990
imp 22991 89
imp 1054 4991
+ 907 5
= 22994 394
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
imp 969 22999
imp 23000 89
imp 389 23001
imp 23002 89
imp 22993 23003
imp 23004 89
imp 23005 971
imp 22992 23006
= 22508 542
imp 23008 89
imp 5991 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
imp 4234 23014
imp 23015 89
imp 2289 23016
imp 23017 89
imp 2226 2762
+ 874 5
= 23020 542
imp 23021 89
all 23022
imp 23023 89
imp 23024 89
imp 1010 23025
imp 23026 89
imp 4234 23027
imp 23028 89
imp 23019 23029
imp 23030 89
imp 23031 1012
imp 23018 23032
all 23033
= 970 549
imp 23035 89
imp 969 23036
imp 23037 89
imp 23038 89
all 23039
imp 23040 89
imp 523 23041
imp 23042 89
imp 965 23043
imp 23044 89
imp 776 4414
= 779 549
imp 23047 89
all 23048
imp 23049 89
imp 23050 89
imp 453 23051
imp 23052 89
imp 523 23053
imp 23054 89
imp 23046 23055
imp 23056 89
imp 23057 21951
imp 23045 23058
all 23059
all 23060
spec 1040 127 6682
spec 23061 17 23062
spec 23034 5 23063
spec 23007 1 23064
mp 981 23065 6682
mp 790 23066 6682
mp 763 22981 23067
intro 23068
mp 22467 6682 23069
intro 23070
gen 23071
mp 22963 22980 23072
intro 23073
dne 23074
intro 23075
gen 23076
gen 23077
gen 23078
mp 5805 22961 23079
intro 23080
imp 2470 4991
+ 2271 5
= 23083 394
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
imp 5991 23088
imp 23089 89
imp 6081 23090
imp 23091 89
imp 23082 23092
imp 23093 89
imp 23094 89
all 23095
imp 796 2762
= 799 542
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 409 23102
imp 23103 89
imp 255 23104
imp 23105 89
imp 23097 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
spec 814 127 6682
spec 23111 142 23112
= 17 9474
* 2479 1878
= 184 23115
imp 23116 89
all 23117
imp 23118 89
imp 23119 3104
all 23120
all 23121
* 1878 720
s 23123
* 23124 5
s 23125
= 695 23126
imp 23127 89
all 23128
imp 23129 89
* 1 23126
+ 23131 127
= 17 23132
imp 23133 89
all 23134
imp 23135 89
imp 23136 89
imp 23130 23137
imp 23138 89
imp 23139 89
imp 23122 23140
imp 23141 89
imp 23142 89
imp 1367 23143
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
imp 23148 89
all 23149
imp 23150 89
imp 4194 4913
imp 23152 89
imp 23153 89
all 23154
imp 23155 89
imp 1135 4131
imp 4124 23157
imp 23158 89
imp 23156 23159
imp 23160 89
imp 23161 89
imp 4911 23162
imp 23163 89
imp 23164 89
imp 4180 23165
imp 23166 89
imp 23167 89
all 23168
imp 23169 89
imp 4045 23170
imp 23171 8613
imp 23172 89
imp 23173 89
imp 23151 23174
imp 23175 89
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
all 23180
* 2881 2228
= 184 23182
imp 23183 89
all 23184
imp 23185 89
imp 23186 3104
all 23187
all 23188
* 2228 1414
s 23190
* 23191 5
s 23192
= 695 23193
imp 23194 89
all 23195
imp 23196 89
* 1 23193
+ 23198 127
= 17 23199
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
imp 23197 23204
imp 23205 89
imp 23206 89
imp 23189 23207
imp 23208 89
imp 23209 89
imp 1367 23210
imp 23211 89
imp 23212 89
all 23213
imp 23214 89
imp 23215 89
all 23216
imp 23217 89
imp 23218 4939
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
spec 4948 1783 6682
spec 23226 394 23227
= 127 17094
imp 4113 4913
imp 23230 89
imp 23231 89
all 23232
imp 23233 89
imp 23234 23159
imp 23235 89
imp 23236 89
imp 5076 23237
imp 23238 89
imp 23239 89
imp 4068 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 4045 23245
imp 8611 1054
imp 23247 89
imp 23246 23248
imp 23249 89
imp 23250 89
imp 5074 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 23218 6429
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
imp 8668 4913
imp 23262 89
imp 23263 89
all 23264
imp 23265 89
imp 23266 6316
imp 23267 89
imp 23268 89
imp 4911 23269
imp 23270 89
imp 23271 89
imp 8654 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 6248 23277
imp 23278 8687
imp 23279 89
imp 23280 89
imp 6350 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
imp 23286 17343
imp 23261 23287
* 3287 2479
= 184 23289
imp 23290 89
all 23291
imp 23292 89
imp 23293 3104
all 23294
all 23295
s 23115
* 23297 5
s 23298
= 695 23299
imp 23300 89
all 23301
imp 23302 89
* 1 23299
+ 23304 127
= 17 23305
imp 23306 89
all 23307
imp 23308 89
imp 23309 89
imp 23303 23310
imp 23311 89
imp 23312 89
imp 23296 23313
imp 23314 89
imp 23315 89
imp 1367 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
imp 23324 14498
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
imp 19234 4913
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 23334 14396
imp 23335 89
imp 23336 89
imp 4911 23337
imp 23338 89
imp 23339 89
imp 19220 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
imp 7894 23345
imp 14409 796
imp 23347 89
imp 23346 23348
imp 23349 89
imp 23350 89
imp 6237 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 23356 17200
imp 23329 23357
all 23358
* 3250 720
= 184 23360
imp 23361 89
all 23362
imp 23363 89
imp 23364 3104
all 23365
all 23366
* 2881 542
s 23368
* 23369 5
s 23370
= 695 23371
imp 23372 89
all 23373
imp 23374 89
* 1 23371
+ 23376 127
= 17 23377
imp 23378 89
all 23379
imp 23380 89
imp 23381 89
imp 23375 23382
imp 23383 89
imp 23384 89
imp 23367 23385
imp 23386 89
imp 23387 89
imp 1367 23388
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 14671
imp 23397 89
imp 23398 89
all 23399
imp 23400 89
imp 19690 4913
imp 23402 89
imp 23403 89
all 23404
imp 23405 89
imp 23406 14570
imp 23407 89
imp 23408 89
imp 4911 23409
imp 23410 89
imp 23411 89
imp 19676 23412
imp 23413 89
imp 23414 89
all 23415
imp 23416 89
imp 9005 23417
imp 9072 796
imp 23419 89
imp 23418 23420
imp 23421 89
imp 23422 89
imp 3336 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 23428 5773
imp 23401 23429
all 23430
all 23431
spec 5779 542 6682
mp 2469 23433 6682
spec 23432 142 23434
spec 23359 1 23435
spec 23288 17 23436
mp 23179 23437 6682
mp 23256 23438 6682
+ 23115 549
= 184 23440
imp 23441 89
all 23442
imp 23443 89
imp 23444 3104
all 23445
all 23446
+ 23123 394
s 23448
* 23449 5
s 23450
= 695 23451
imp 23452 89
all 23453
imp 23454 89
* 1 23451
+ 23456 127
= 17 23457
imp 23458 89
all 23459
imp 23460 89
imp 23461 89
imp 23455 23462
imp 23463 89
imp 23464 89
imp 23447 23465
imp 23466 89
imp 23467 89
imp 1367 23468
imp 23469 89
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
imp 4067 2470
imp 3372 4086
all 23478
all 23479
imp 23480 6287
imp 23481 89
imp 23482 89
imp 1367 23483
imp 23484 89
imp 23485 89
all 23486
imp 23487 89
imp 23488 89
all 23489
imp 23490 89
imp 23491 4913
imp 23492 89
imp 23493 89
all 23494
imp 23495 89
imp 23496 23159
imp 23497 89
imp 23498 89
imp 6255 23499
imp 23500 89
imp 23501 89
imp 23477 23502
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
imp 4045 23507
imp 8611 2226
imp 23509 89
imp 23508 23510
imp 23511 89
imp 23512 89
imp 23476 23513
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
+ 23182 720
= 184 23519
imp 23520 89
all 23521
imp 23522 89
imp 23523 3104
all 23524
all 23525
+ 23190 542
s 23527
* 23528 5
s 23529
= 695 23530
imp 23531 89
all 23532
imp 23533 89
* 1 23530
+ 23535 127
= 17 23536
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
imp 23534 23541
imp 23542 89
imp 23543 89
imp 23526 23544
imp 23545 89
imp 23546 89
imp 1367 23547
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 6253 2879
imp 6207 6271
all 23557
all 23558
imp 23559 6226
imp 23560 89
imp 23561 89
imp 1367 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23570 4913
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 23575 6316
imp 23576 89
imp 23577 89
imp 12630 23578
imp 23579 89
imp 23580 89
imp 23556 23581
imp 23582 89
imp 23583 89
all 23584
imp 23585 89
imp 6248 23586
imp 6329 2470
imp 23588 89
imp 23587 23589
imp 23590 89
imp 23591 89
imp 23555 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
imp 23218 23281
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
imp 23602 9473
imp 23597 23603
+ 23289 1414
= 184 23605
imp 23606 89
all 23607
imp 23608 89
imp 23609 3104
all 23610
all 23611
s 23440
* 23613 5
s 23614
= 695 23615
imp 23616 89
all 23617
imp 23618 89
* 1 23615
+ 23620 127
= 17 23621
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
imp 23619 23626
imp 23627 89
imp 23628 89
imp 23612 23629
imp 23630 89
imp 23631 89
imp 1367 23632
imp 23633 89
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
imp 23640 14498
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23324 23351
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 23650 119
imp 23645 23651
all 23652
* 3250 2881
+ 23654 720
= 184 23655
imp 23656 89
all 23657
imp 23658 89
imp 23659 3104
all 23660
all 23661
+ 23182 542
s 23663
* 23664 5
s 23665
= 695 23666
imp 23667 89
all 23668
imp 23669 89
* 1 23666
+ 23671 127
= 17 23672
imp 23673 89
all 23674
imp 23675 89
imp 23676 89
imp 23670 23677
imp 23678 89
imp 23679 89
imp 23662 23680
imp 23681 89
imp 23682 89
imp 1367 23683
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 14671
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
= 184 23654
imp 23697 89
all 23698
imp 23699 89
imp 23700 3104
all 23701
all 23702
s 23182
* 23704 5
s 23705
= 695 23706
imp 23707 89
all 23708
imp 23709 89
* 1 23706
+ 23711 127
= 17 23712
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
imp 23710 23717
imp 23718 89
imp 23719 89
imp 23703 23720
imp 23721 89
imp 23722 89
imp 1367 23723
imp 23724 89
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 23731 23423
imp 23732 89
imp 23733 89
all 23734
imp 23735 89
imp 23736 119
imp 23696 23737
all 23738
all 23739
imp 5855 23740
* 7591 1414
+ 23742 720
= 184 23743
imp 23744 89
all 23745
imp 23746 89
imp 23747 3104
all 23748
all 23749
* 3287 549
+ 23751 542
s 23752
* 23753 5
s 23754
= 695 23755
imp 23756 89
all 23757
imp 23758 89
* 1 23755
+ 23760 127
= 17 23761
imp 23762 89
all 23763
imp 23764 89
imp 23765 89
imp 23759 23766
imp 23767 89
imp 23768 89
imp 23750 23769
imp 23770 89
imp 23771 89
imp 1367 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23780 18691
imp 23781 89
imp 23782 89
all 23783
imp 23784 89
= 184 23742
imp 23786 89
all 23787
imp 23788 89
imp 23789 3104
all 23790
all 23791
s 23751
* 23793 5
s 23794
= 695 23795
imp 23796 89
all 23797
imp 23798 89
* 1 23795
+ 23800 127
= 17 23801
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
imp 23799 23806
imp 23807 89
imp 23808 89
imp 23792 23809
imp 23810 89
imp 23811 89
imp 1367 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
imp 23820 14838
imp 23821 89
imp 23822 89
all 23823
imp 23824 89
imp 23825 119
imp 23785 23826
all 23827
all 23828
imp 19056 23829
all 23830
spec 5394 542 6682
spec 23831 142 23832
spec 23741 5 23833
+ 2517 17
= 23835 542
imp 23836 89
all 23837
imp 23838 89
imp 23839 89
imp 1531 23840
= 5 394
imp 2879 23842
imp 23841 89
imp 5844 23844
imp 23845 89
imp 23843 23846
mp 23845 6682 6682
intro 23848
intro 23849
mp 23847 6682 23850
intro 23851
dne 23852
spec 16658 542 16659
mp 16656 23854 20403
mp 2458 6682 6682
intro 23856
intro 23857
mp 2468 6682 23858
intro 23859
dne 23860
mp 2458 23855 23861
mp 5844 23853 23862
mp 1531 6682 6682
intro 23864
intro 23865
mp 23841 23863 23866
intro 23867
dne 23868
mp 1531 23834 23869
spec 23653 127 23870
spec 23604 1 23871
imp 3132 23592
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
+ 6086 5
+ 18985 17
= 1 23879
imp 23847 89
imp 4069 4414
+ 2924 5
= 23883 549
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 5855 23888
imp 23889 89
imp 7192 23890
imp 23891 89
imp 23882 23892
imp 23893 89
imp 23894 18987
imp 19069 23895
imp 7360 2463
+ 4126 5
= 23898 720
imp 23899 89
all 23900
imp 23901 89
imp 23902 89
imp 19056 23903
imp 23904 89
imp 7365 23905
imp 23906 89
imp 23897 23907
imp 23908 89
imp 23909 22373
imp 22396 23910
all 23911
imp 776 4039
= 779 1414
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
imp 453 23918
imp 23919 89
imp 523 23920
imp 23921 89
imp 23913 23922
imp 23923 89
= 762 720
imp 23924 23925
imp 22421 23926
all 23927
all 23928
spec 1040 394 6682
spec 23929 542 23930
spec 23912 142 23931
spec 23896 5 23932
mp 18997 23933 6682
mp 23881 23934 6682
refl 23878
law 23936
subst 23880 23878 394 23935 23937
subst 23877 394 23878 23938 6682
mp 23518 23872 23939
mp 23179 23940 6682
subst 9473 1 17094 23439 23941
mp 23229 6682 23942
intro 23943
gen 23944
mp 23181 23228 23945
intro 23946
dne 23947
mp 23114 6682 23948
intro 23949
gen 23950
mp 23096 23113 23951
intro 23952
dne 23953
intro 23954
intro 23955
gen 23956
gen 23957
intro 23958
intro 23959
gen 23960
gen 23961
gen 23962
mp 5799 23081 23963
intro 23964
* 1414 3411
= 184 23966
imp 23967 89
all 23968
imp 23969 89
imp 23970 3104
all 23971
all 23972
* 549 1480
s 23974
* 23975 5
s 23976
= 695 23977
imp 23978 89
all 23979
imp 23980 89
* 1 23977
+ 23982 127
= 17 23983
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
imp 23981 23988
imp 23989 89
imp 23990 89
imp 23973 23991
imp 23992 89
imp 23993 89
imp 1367 23994
imp 23995 89
imp 23996 89
all 23997
imp 23998 89
imp 23999 89
all 24000
imp 24001 89
imp 24002 5179
imp 24003 89
imp 24004 89
all 24005
imp 24006 89
= 184 3411
imp 24008 89
all 24009
imp 24010 89
imp 24011 3104
all 24012
all 24013
s 1480
* 24015 5
s 24016
= 695 24017
imp 24018 89
all 24019
imp 24020 89
* 1 24017
+ 24022 127
= 17 24023
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
imp 24021 24028
imp 24029 89
imp 24030 89
imp 24014 24031
imp 24032 89
imp 24033 89
imp 1367 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
all 24040
imp 24041 89
imp 24042 5767
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
+ 1 183
= 5 24048
imp 24047 24049
imp 24007 24050
all 24051
all 24052
imp 5777 24053
all 24054
* 720 0
= 184 24056
imp 24057 89
all 24058
imp 24059 89
imp 24060 3104
all 24061
all 24062
* 542 0
s 24064
* 24065 5
s 24066
= 695 24067
imp 24068 89
all 24069
imp 24070 89
* 1 24067
+ 24072 127
= 17 24073
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
imp 24071 24078
imp 24079 89
imp 24080 89
imp 24063 24081
imp 24082 89
imp 24083 89
imp 1367 24084
imp 24085 89
imp 24086 89
all 24087
imp 24088 89
imp 24089 89
all 24090
imp 24091 89
imp 24092 5025
imp 24093 89
imp 24094 89
all 24095
imp 24096 89
imp 3180 5052
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
= 5 21157
imp 24102 24103
imp 24097 24104
all 24105
all 24106
ind 5777
= 1 21493
refl 21157
law 24110
subst 24109 21157 1 21500 24111
imp 3180 5025
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 3180 5116
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
imp 3180 5767
imp 24123 89
imp 24124 89
all 24125
imp 24126 89
imp 24127 1017
imp 24122 24128
imp 3180 5322
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 3180 5382
imp 24135 89
imp 24136 89
all 24137
imp 24138 89
imp 24139 119
imp 24134 24140
all 24141
imp 24102 119
imp 24117 24143
all 24144
all 24145
spec 5062 0 6682
spec 24146 17 24147
spec 24142 5 24148
spec 24129 1 24149
imp 3132 5116
imp 24151 89
imp 24152 89
all 24153
imp 24154 89
mul0 17
law 24156
subst 24155 21074 0 24157 6682
mp 24117 24150 24158
mp 24102 24159 6682
subst 1017 1 21157 24112 24160
intro 24161
intro 24162
gen 24163
gen 24164
mp 24107 24108 24165
imp 5387 89
all 24167
* 2228 1878
= 184 24169
imp 24170 89
all 24171
imp 24172 89
imp 24173 3104
all 24174
all 24175
s 5704
* 24177 5
s 24178
= 695 24179
imp 24180 89
all 24181
imp 24182 89
* 1 24179
+ 24184 127
= 17 24185
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
imp 24183 24190
imp 24191 89
imp 24192 89
imp 24176 24193
imp 24194 89
imp 24195 89
imp 1367 24196
imp 24197 89
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
all 24202
imp 24203 89
imp 24204 4939
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
spec 4948 378 6682
spec 24212 127 24213
+ 5 313
= 17 24215
imp 2958 4913
imp 24217 89
imp 24218 89
all 24219
imp 24220 89
imp 24221 8874
imp 24222 89
imp 24223 89
imp 4911 24224
imp 24225 89
imp 24226 89
imp 2944 24227
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
imp 2469 24232
imp 24233 8490
imp 24234 89
imp 24235 89
imp 5074 24236
imp 24237 89
imp 24238 89
all 24239
imp 24240 89
imp 24241 89
all 24242
imp 6350 4939
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
all 24249
imp 24250 89
spec 4948 127 6682
spec 24251 142 24252
+ 17 591
= 127 24254
= 1480 0
imp 24256 796
= 64 1923
imp 24258 89
imp 2992 24259
imp 24260 89
imp 24261 89
all 24262
imp 24263 89
imp 24256 89
imp 24265 2929
imp 2922 24266
imp 24267 89
imp 24264 24268
imp 24269 89
imp 24270 89
imp 24257 24271
imp 24272 89
imp 24273 89
imp 2978 24274
imp 24275 89
imp 24276 89
all 24277
imp 24278 89
imp 2469 24279
imp 24280 8779
imp 24281 89
imp 24282 89
all 24283
= 1923 0
imp 24285 796
= 64 3411
imp 24287 89
imp 1718 24288
imp 24289 89
imp 24290 89
all 24291
imp 24292 89
imp 24285 89
imp 24294 2199
imp 2051 24295
imp 24296 89
imp 24293 24297
imp 24298 89
imp 24299 89
imp 24286 24300
imp 24301 89
imp 24302 89
imp 2188 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
imp 1321 24308
imp 24309 4634
imp 24310 89
imp 24311 89
all 24312
imp 24313 89
spec 4666 591 6682
spec 24314 394 24315
+ 127 593
= 142 24317
= 394 1
+ 25 51
+ 13 51
+ 142 1480
= 24321 24322
imp 4160 4913
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
imp 24328 23159
imp 24329 89
imp 24330 89
imp 4999 24331
imp 24332 89
imp 24333 89
imp 4146 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
imp 4045 24339
imp 8611 776
imp 24341 89
imp 24340 24342
imp 24343 89
imp 24344 89
imp 6350 24345
imp 24346 89
imp 24347 89
all 24348
imp 24349 89
* 2479 2228
= 184 24351
imp 24352 89
all 24353
imp 24354 89
imp 24355 3104
all 24356
all 24357
s 5261
* 24359 5
s 24360
= 695 24361
imp 24362 89
all 24363
imp 24364 89
* 1 24361
+ 24366 127
= 17 24367
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
imp 24365 24372
imp 24373 89
imp 24374 89
imp 24358 24375
imp 24376 89
imp 24377 89
imp 1367 24378
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
all 24384
imp 24385 89
imp 24386 23251
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
* 2881 2479
= 184 24392
imp 24393 89
all 24394
imp 24395 89
imp 24396 3104
all 24397
all 24398
s 24169
* 24400 5
s 24401
= 695 24402
imp 24403 89
all 24404
imp 24405 89
* 1 24402
+ 24407 127
= 17 24408
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
imp 24406 24413
imp 24414 89
imp 24415 89
imp 24399 24416
imp 24417 89
imp 24418 89
imp 1367 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
all 24425
imp 24426 89
imp 24427 6334
imp 24428 89
imp 24429 89
all 24430
imp 24431 89
imp 6237 23281
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
= 127 17199
imp 24437 24438
imp 24432 24439
* 3287 2881
= 184 24441
imp 24442 89
all 24443
imp 24444 89
imp 24445 3104
all 24446
all 24447
s 24351
* 24449 5
s 24450
= 695 24451
imp 24452 89
all 24453
imp 24454 89
* 1 24451
+ 24456 127
= 17 24457
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
imp 24455 24462
imp 24463 89
imp 24464 89
imp 24448 24465
imp 24466 89
imp 24467 89
imp 1367 24468
imp 24469 89
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
all 24474
imp 24475 89
imp 24476 14498
imp 24477 89
imp 24478 89
all 24479
imp 24480 89
imp 10860 23351
imp 24482 89
imp 24483 89
all 24484
imp 24485 89
= 5 15210
imp 24486 24487
imp 24481 24488
all 24489
spec 24490 17 6682
spec 24440 5 24491
mp 24391 24492 6682
mp 24350 24493 6682
subst 777 17 17754 24494 20622
+ 17 542
+ 24496 5
+ 24497 51
+ 1 1480
= 24498 24499
= 184 4753
imp 24501 89
all 24502
imp 24503 89
imp 24504 3104
all 24505
all 24506
s 3376
* 24508 5
s 24509
= 695 24510
imp 24511 89
all 24512
imp 24513 89
* 1 24510
+ 24515 127
= 17 24516
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
imp 24514 24521
imp 24522 89
imp 24523 89
imp 24507 24524
imp 24525 89
imp 24526 89
imp 1367 24527
imp 24528 89
imp 24529 89
all 24530
imp 24531 89
imp 24532 89
all 24533
imp 24534 89
imp 24535 23513
imp 24536 89
imp 24537 89
all 24538
imp 24539 89
imp 6237 6387
imp 24541 89
imp 24542 89
all 24543
imp 24544 89
= 184 3295
imp 24546 89
all 24547
imp 24548 89
imp 24549 3104
all 24550
all 24551
s 5122
* 24553 5
s 24554
= 695 24555
imp 24556 89
all 24557
imp 24558 89
* 1 24555
+ 24560 127
= 17 24561
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
imp 24559 24566
imp 24567 89
imp 24568 89
imp 24552 24569
imp 24570 89
imp 24571 89
imp 1367 24572
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
all 24578
imp 24579 89
imp 24580 23592
imp 24581 89
imp 24582 89
all 24583
imp 24584 89
imp 7755 24288
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 24294 4131
imp 4124 24591
imp 24592 89
imp 24590 24593
imp 24594 89
imp 24595 89
imp 24286 24596
imp 24597 89
imp 24598 89
imp 7741 24599
imp 24600 89
imp 24601 89
all 24602
imp 24603 89
imp 4045 24604
imp 8611 206
imp 24606 89
imp 24605 24607
imp 24608 89
= 142 25
imp 24609 24610
imp 24585 24611
imp 24545 24612
imp 10860 14414
imp 24614 89
imp 24615 89
all 24616
imp 24617 89
= 184 3259
imp 24619 89
all 24620
imp 24621 89
imp 24622 3104
all 24623
all 24624
s 4753
* 24626 5
s 24627
= 695 24628
imp 24629 89
all 24630
imp 24631 89
* 1 24628
+ 24633 127
= 17 24634
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
imp 24632 24639
imp 24640 89
imp 24641 89
imp 24625 24642
imp 24643 89
imp 24644 89
imp 1367 24645
imp 24646 89
imp 24647 89
all 24648
imp 24649 89
imp 24650 89
all 24651
imp 24652 89
imp 24653 14498
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
= 3411 0
imp 24659 796
= 64 3376
imp 24661 89
imp 7854 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
imp 24659 89
imp 24668 6313
imp 6307 24669
imp 24670 89
imp 24667 24671
imp 24672 89
imp 24673 89
imp 24660 24674
imp 24675 89
imp 24676 89
imp 7840 24677
imp 24678 89
imp 24679 89
all 24680
imp 24681 89
imp 6248 24682
imp 6329 206
imp 24684 89
imp 24683 24685
imp 24686 89
= 5 128
imp 24687 24688
imp 24658 24689
imp 24618 24690
all 24691
imp 12711 14629
imp 24693 89
imp 24694 89
all 24695
imp 24696 89
= 184 8047
imp 24698 89
all 24699
imp 24700 89
imp 24701 3104
all 24702
all 24703
s 3295
* 24705 5
s 24706
= 695 24707
imp 24708 89
all 24709
imp 24710 89
* 1 24707
+ 24712 127
= 17 24713
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
imp 24711 24718
imp 24719 89
imp 24720 89
imp 24704 24721
imp 24722 89
imp 24723 89
imp 1367 24724
imp 24725 89
imp 24726 89
all 24727
imp 24728 89
imp 24729 89
all 24730
imp 24731 89
imp 24732 14671
imp 24733 89
imp 24734 89
all 24735
imp 24736 89
= 3376 0
imp 24738 796
= 64 5122
imp 24740 89
imp 7951 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24738 89
imp 24747 7966
imp 7960 24748
imp 24749 89
imp 24746 24750
imp 24751 89
imp 24752 89
imp 24739 24753
imp 24754 89
imp 24755 89
imp 7921 24756
imp 24757 89
imp 24758 89
all 24759
imp 24760 89
imp 7894 24761
imp 14409 206
imp 24763 89
imp 24762 24764
imp 24765 89
imp 24766 5214
imp 24737 24767
imp 24697 24768
all 24769
all 24770
imp 12950 5116
imp 24772 89
imp 24773 89
all 24774
imp 24775 89
= 184 8114
imp 24777 89
all 24778
imp 24779 89
imp 24780 3104
all 24781
all 24782
s 3259
* 24784 5
s 24785
= 695 24786
imp 24787 89
all 24788
imp 24789 89
* 1 24786
+ 24791 127
= 17 24792
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
imp 24790 24797
imp 24798 89
imp 24799 89
imp 24783 24800
imp 24801 89
imp 24802 89
imp 1367 24803
imp 24804 89
imp 24805 89
all 24806
imp 24807 89
imp 24808 89
all 24809
imp 24810 89
imp 24811 5179
imp 24812 89
imp 24813 89
all 24814
imp 24815 89
= 5122 0
imp 24817 796
= 64 4753
imp 24819 89
imp 1908 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 24817 89
imp 24826 1915
imp 1877 24827
imp 24828 89
imp 24825 24829
imp 24830 89
imp 24831 89
imp 24818 24832
imp 24833 89
imp 24834 89
imp 2054 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 4997 24840
imp 24841 5211
imp 24842 89
imp 24843 5214
imp 24816 24844
imp 24776 24845
all 24846
all 24847
all 24848
spec 5221 394 6682
spec 24849 542 24850
spec 24771 5 24851
spec 24692 127 24852
spec 24613 1 24853
mp 24350 24854 6682
mp 24540 24855 6682
mp 24282 24856 6682
subst 4991 127 8 24857 7177
= 24498 1
+ 1 17754
+ 51 24860
+ 8 593
+ 18 1480
= 1 24863
= 24863 1
+ 13 21668
+ 9484 16471
= 24867 1
+ 1 17755
spec 17904 17754 17906
+ 5 21668
+ 1 24871
+ 17 16471
+ 5 24873
= 24874 8
spec 17708 394 17709
refl 24872
law 24877
subst 24875 24871 17755 24876 24878
= 17992 31
spec 22 5 17935
spec 24880 21668 24881
subst 24868 24872 24869 24879 24882
subst 24868 24869 24861 24870 24883
+ 13 593
+ 9484 1480
= 24886 17992
= 1480 1
= 2220 17199
spec 15 394 6682
spec 24889 51 24890
= 1 16474
= 16474 1
= 16482 208
add0 394
law 24895
refl 21733
law 24897
subst 24894 21732 394 24896 24898
addS 394 0
law 24900
subst 24893 21733 593 24899 24901
refl 17952
law 24903
subst 24892 17952 593 24902 24904
subst 24888 17952 21668 24891 24905
refl 24885
law 24907
subst 24887 593 21668 24906 24908
= 24863 24499
spec 18952 1 18953
refl 24862
law 24912
subst 24910 8 13 24911 24913
subst 24865 24885 24866 24909 24914
subst 24865 24866 24861 24884 24915
subst 24864 24862 24861 24916 24913
+ 24860 51
+ 5 24496
+ 24919 51
= 24920 1
+ 17754 51
+ 1 24922
+ 24496 51
+ 5 24924
= 24925 8
= 24924 1
+ 5 17952
+ 17 16474
= 24929 25
refl 24928
law 24931
subst 24930 17952 21668 24891 24932
+ 24496 1
+ 17 2220
= 24934 24935
spec 9529 394 9530
spec 24936 51 24937
subst 24927 24928 24871 24933 24938
subst 24927 24871 17755 24876 24939
refl 24923
law 24941
subst 24926 24922 17755 24940 24942
+ 24919 1
+ 5 24934
= 24944 24945
spec 22 17754 17935
spec 24946 51 24947
subst 24921 24923 24869 24943 24948
subst 24921 24869 24861 24870 24949
= 24498 5570
+ 17754 1
= 24497 1
+ 5 17185
spec 32 394 17701
+ 17 19853
= 24956 25
spec 24889 1 24890
refl 17764
law 24959
subst 24957 1971 17185 24958 24960
spec 24936 1 24937
subst 24953 17764 24954 24961 24962
subst 24953 24954 24860 24955 24963
+ 24952 51
refl 24965
law 24966
subst 24951 24952 24860 24964 24967
subst 24859 24918 24861 24950 24968
subst 24859 24861 24862 24917 24969
subst 24500 8 127 24858 24970
subst 24323 17754 17 24495 24971
* 2479 4753
= 184 24973
imp 24974 89
all 24975
imp 24976 89
imp 24977 3104
all 24978
all 24979
s 5580
* 24981 5
s 24982
= 695 24983
imp 24984 89
all 24985
imp 24986 89
* 1 24983
+ 24988 127
= 17 24989
imp 24990 89
all 24991
imp 24992 89
imp 24993 89
imp 24987 24994
imp 24995 89
imp 24996 89
imp 24980 24997
imp 24998 89
imp 24999 89
imp 1367 25000
imp 25001 89
imp 25002 89
all 25003
imp 25004 89
imp 25005 89
all 25006
imp 25007 89
imp 4067 2879
imp 20234 4913
imp 25010 89
imp 25011 89
all 25012
imp 25013 89
imp 25014 23159
imp 25015 89
imp 25016 89
imp 12630 25017
imp 25018 89
imp 25019 89
imp 25009 25020
imp 25021 89
imp 25022 89
all 25023
imp 25024 89
imp 4045 25025
imp 8611 2470
imp 25027 89
imp 25026 25028
imp 25029 89
imp 25030 89
imp 25008 25031
imp 25032 89
imp 25033 89
all 25034
imp 25035 89
* 2881 3295
= 184 25037
imp 25038 89
all 25039
imp 25040 89
imp 25041 3104
all 25042
all 25043
* 2228 5122
s 25045
* 25046 5
s 25047
= 695 25048
imp 25049 89
all 25050
imp 25051 89
* 1 25048
+ 25053 127
= 17 25054
imp 25055 89
all 25056
imp 25057 89
imp 25058 89
imp 25052 25059
imp 25060 89
imp 25061 89
imp 25044 25062
imp 25063 89
imp 25064 89
imp 1367 25065
imp 25066 89
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
all 25071
imp 25072 89
imp 6253 4069
imp 4749 6271
all 25075
all 25076
imp 25077 10849
imp 25078 89
imp 25079 89
imp 1367 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
imp 25088 4913
imp 25089 89
imp 25090 89
all 25091
imp 25092 89
imp 25093 6316
imp 25094 89
imp 25095 89
imp 12840 25096
imp 25097 89
imp 25098 89
imp 25074 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
imp 6248 25104
imp 6329 2879
imp 25106 89
imp 25105 25107
imp 25108 89
imp 25109 89
imp 25073 25110
imp 25111 89
imp 25112 89
all 25113
imp 25114 89
+ 128 51
= 394 25116
imp 24609 25117
imp 24432 25118
imp 25115 25119
* 3287 3259
= 184 25121
imp 25122 89
all 25123
imp 25124 89
imp 25125 3104
all 25126
all 25127
s 24973
* 25129 5
s 25130
= 695 25131
imp 25132 89
all 25133
imp 25134 89
* 1 25131
+ 25136 127
= 17 25137
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
imp 25135 25142
imp 25143 89
imp 25144 89
imp 25128 25145
imp 25146 89
imp 25147 89
imp 1367 25148
imp 25149 89
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
all 25154
imp 25155 89
imp 7920 7360
imp 3291 7937
all 25158
all 25159
imp 25160 12444
imp 25161 89
imp 25162 89
imp 1367 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
imp 25171 4913
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
imp 25176 14396
imp 25177 89
imp 25178 89
imp 13065 25179
imp 25180 89
imp 25181 89
imp 25157 25182
imp 25183 89
imp 25184 89
all 25185
imp 25186 89
imp 7894 25187
imp 14409 4069
imp 25189 89
imp 25188 25190
imp 25191 89
imp 25192 89
imp 25156 25193
imp 25194 89
imp 25195 89
all 25196
imp 25197 89
= 542 5693
imp 24687 25199
imp 24481 25200
imp 25198 25201
all 25202
* 3250 8047
= 184 25204
imp 25205 89
all 25206
imp 25207 89
imp 25208 3104
all 25209
all 25210
s 25037
* 25212 5
s 25213
= 695 25214
imp 25215 89
all 25216
imp 25217 89
* 1 25214
+ 25219 127
= 17 25220
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
imp 25218 25225
imp 25226 89
imp 25227 89
imp 25211 25228
imp 25229 89
imp 25230 89
imp 1367 25231
imp 25232 89
imp 25233 89
all 25234
imp 25235 89
imp 25236 89
all 25237
imp 25238 89
imp 25239 14629
imp 25240 89
imp 25241 89
all 25242
imp 25243 89
* 3250 3287
= 184 25245
imp 25246 89
all 25247
imp 25248 89
imp 25249 3104
all 25250
all 25251
s 24392
* 25253 5
s 25254
= 695 25255
imp 25256 89
all 25257
imp 25258 89
* 1 25255
+ 25260 127
= 17 25261
imp 25262 89
all 25263
imp 25264 89
imp 25265 89
imp 25259 25266
imp 25267 89
imp 25268 89
imp 25252 25269
imp 25270 89
imp 25271 89
imp 1367 25272
imp 25273 89
imp 25274 89
all 25275
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
imp 25280 14671
imp 25281 89
imp 25282 89
all 25283
imp 25284 89
imp 24766 5694
imp 25285 25286
imp 25244 25287
all 25288
all 25289
* 7591 3376
= 184 25291
imp 25292 89
all 25293
imp 25294 89
imp 25295 3104
all 25296
all 25297
* 3287 1923
s 25299
* 25300 5
s 25301
= 695 25302
imp 25303 89
all 25304
imp 25305 89
* 1 25302
+ 25307 127
= 17 25308
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
imp 25306 25313
imp 25314 89
imp 25315 89
imp 25298 25316
imp 25317 89
imp 25318 89
imp 1367 25319
imp 25320 89
imp 25321 89
all 25322
imp 25323 89
imp 25324 89
all 25325
imp 25326 89
imp 25327 18649
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
imp 23820 18691
imp 25333 89
imp 25334 89
all 25335
imp 25336 89
imp 9041 5667
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
imp 5673 9056
imp 9050 25343
imp 25344 89
imp 25342 25345
imp 25346 89
imp 25347 89
imp 5665 25348
imp 25349 89
imp 25350 89
imp 9011 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 9005 25356
imp 25357 9074
imp 25358 89
imp 25359 5694
imp 25337 25360
imp 25332 25361
all 25362
all 25363
all 25364
imp 4045 25365
spec 5702 542 6682
spec 25366 394 25367
mp 2469 25368 6682
spec 25290 142 25369
spec 25203 17 25370
spec 25120 1 25371
mp 25036 25372 6682
mp 24391 25373 6682
mp 24282 25374 6682
subst 24319 24320 24317 24972 25375
mp 24318 6682 25376
intro 25377
gen 25378
mp 24284 24316 25379
intro 25380
dne 25381
mp 24255 6682 25382
intro 25383
gen 25384
mp 24243 24253 25385
intro 25386
dne 25387
mp 24216 6682 25388
intro 25389
gen 25390
mp 24168 24214 25391
intro 25392
dne 25393
intro 25394
intro 25395
gen 25396
gen 25397
intro 25398
gen 25399
mp 24055 24166 25400
intro 25401
gen 25402
mp 5780 23965 25403
intro 25404
= 394 208
imp 25406 89
all 25407
spec 367 142 6682
spec 16658 142 16659
mp 16656 25410 20403
mp 1877 6682 6682
intro 25412
intro 25413
mp 2767 6682 25414
intro 25415
dne 25416
mp 1877 25411 25417
mp 4234 25409 25418
+ 18 51
= 127 25420
+ 24351 549
= 184 25422
imp 25423 89
all 25424
imp 25425 89
imp 25426 3104
all 25427
all 25428
+ 5261 394
s 25430
* 25431 5
s 25432
= 695 25433
imp 25434 89
all 25435
imp 25436 89
* 1 25433
+ 25438 127
= 17 25439
imp 25440 89
all 25441
imp 25442 89
imp 25443 89
imp 25437 25444
imp 25445 89
imp 25446 89
imp 25429 25447
imp 25448 89
imp 25449 89
imp 1367 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
imp 25458 23174
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
imp 25463 89
all 25464
+ 24392 720
= 184 25466
imp 25467 89
all 25468
imp 25469 89
imp 25470 3104
all 25471
all 25472
+ 24169 542
s 25474
* 25475 5
s 25476
= 695 25477
imp 25478 89
all 25479
imp 25480 89
* 1 25477
+ 25482 127
= 17 25483
imp 25484 89
all 25485
imp 25486 89
imp 25487 89
imp 25481 25488
imp 25489 89
imp 25490 89
imp 25473 25491
imp 25492 89
imp 25493 89
imp 1367 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
imp 25499 89
all 25500
imp 25501 89
imp 25502 4939
imp 25503 89
imp 25504 89
all 25505
imp 25506 89
imp 25507 89
all 25508
imp 25509 89
spec 4948 5992 6682
spec 25510 394 25511
+ 2571 51
= 142 25513
= 5588 0
imp 25515 796
= 64 23966
imp 25517 89
imp 7755 25518
imp 25519 89
imp 25520 89
all 25521
imp 25522 89
imp 25515 89
imp 25524 4131
imp 4124 25525
imp 25526 89
imp 25523 25527
imp 25528 89
imp 25529 89
imp 25516 25530
imp 25531 89
imp 25532 89
imp 7741 25533
imp 25534 89
imp 25535 89
all 25536
imp 25537 89
imp 4045 25538
imp 25539 24607
imp 25540 89
imp 25541 89
all 25542
= 23966 0
imp 25544 796
= 64 5580
imp 25546 89
imp 1718 25547
imp 25548 89
imp 25549 89
all 25550
imp 25551 89
imp 25544 89
imp 25553 2199
imp 2051 25554
imp 25555 89
imp 25552 25556
imp 25557 89
imp 25558 89
imp 25545 25559
imp 25560 89
imp 25561 89
imp 2188 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
imp 1321 25567
imp 25568 4634
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
* 542 593
spec 4666 25574 6682
spec 25573 542 25575
+ 9437 51
= 394 25577
+ 5845 51
= 13 25579
imp 24427 23592
imp 25581 89
imp 25582 89
all 25583
imp 25584 89
imp 25502 6429
imp 25586 89
imp 25587 89
all 25588
imp 25589 89
+ 24441 1414
= 184 25591
imp 25592 89
all 25593
imp 25594 89
imp 25595 3104
all 25596
all 25597
s 25422
* 25599 5
s 25600
= 695 25601
imp 25602 89
all 25603
imp 25604 89
* 1 25601
+ 25606 127
= 17 25607
imp 25608 89
all 25609
imp 25610 89
imp 25611 89
imp 25605 25612
imp 25613 89
imp 25614 89
imp 25598 25615
imp 25616 89
imp 25617 89
imp 1367 25618
imp 25619 89
imp 25620 89
all 25621
imp 25622 89
imp 25623 89
all 25624
imp 25625 89
imp 25626 14456
imp 25627 89
imp 25628 89
all 25629
imp 25630 89
imp 24476 23351
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
imp 25636 1017
imp 25631 25637
+ 25245 1878
= 184 25639
imp 25640 89
all 25641
imp 25642 89
imp 25643 3104
all 25644
all 25645
s 25466
* 25647 5
s 25648
= 695 25649
imp 25650 89
all 25651
imp 25652 89
* 1 25649
+ 25654 127
= 17 25655
imp 25656 89
all 25657
imp 25658 89
imp 25659 89
imp 25653 25660
imp 25661 89
imp 25662 89
imp 25646 25663
imp 25664 89
imp 25665 89
imp 1367 25666
imp 25667 89
imp 25668 89
all 25669
imp 25670 89
imp 25671 89
all 25672
imp 25673 89
imp 25674 14671
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
imp 25280 23423
imp 25680 89
imp 25681 89
all 25682
imp 25683 89
imp 25684 119
imp 25679 25685
all 25686
* 7591 3250
+ 25688 720
= 184 25689
imp 25690 89
all 25691
imp 25692 89
imp 25693 3104
all 25694
all 25695
+ 24441 542
s 25697
* 25698 5
s 25699
= 695 25700
imp 25701 89
all 25702
imp 25703 89
* 1 25700
+ 25705 127
= 17 25706
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
imp 25704 25711
imp 25712 89
imp 25713 89
imp 25696 25714
imp 25715 89
imp 25716 89
imp 1367 25717
imp 25718 89
imp 25719 89
all 25720
imp 25721 89
imp 25722 89
all 25723
imp 25724 89
imp 25725 18691
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
= 184 25688
imp 25731 89
all 25732
imp 25733 89
imp 25734 3104
all 25735
all 25736
s 24441
* 25738 5
s 25739
= 695 25740
imp 25741 89
all 25742
imp 25743 89
* 1 25740
+ 25745 127
= 17 25746
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
imp 25744 25751
imp 25752 89
imp 25753 89
imp 25737 25754
imp 25755 89
imp 25756 89
imp 1367 25757
imp 25758 89
imp 25759 89
all 25760
imp 25761 89
imp 25762 89
all 25763
imp 25764 89
imp 25765 14838
imp 25766 89
imp 25767 89
all 25768
imp 25769 89
imp 25770 119
imp 25730 25771
all 25772
all 25773
imp 19056 25774
* 7697 1414
+ 25776 720
= 184 25777
imp 25778 89
all 25779
imp 25780 89
imp 25781 3104
all 25782
all 25783
* 3250 549
+ 25785 542
s 25786
* 25787 5
s 25788
= 695 25789
imp 25790 89
all 25791
imp 25792 89
* 1 25789
+ 25794 127
= 17 25795
imp 25796 89
all 25797
imp 25798 89
imp 25799 89
imp 25793 25800
imp 25801 89
imp 25802 89
imp 25784 25803
imp 25804 89
imp 25805 89
imp 1367 25806
imp 25807 89
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
all 25812
imp 25813 89
imp 25814 18161
imp 25815 89
imp 25816 89
all 25817
imp 25818 89
= 184 25776
imp 25820 89
all 25821
imp 25822 89
imp 25823 3104
all 25824
all 25825
s 25785
* 25827 5
s 25828
= 695 25829
imp 25830 89
all 25831
imp 25832 89
* 1 25829
+ 25834 127
= 17 25835
imp 25836 89
all 25837
imp 25838 89
imp 25839 89
imp 25833 25840
imp 25841 89
imp 25842 89
imp 25826 25843
imp 25844 89
imp 25845 89
imp 1367 25846
imp 25847 89
imp 25848 89
all 25849
imp 25850 89
imp 25851 89
all 25852
imp 25853 89
imp 25854 18116
imp 25855 89
imp 25856 89
all 25857
imp 25858 89
imp 25859 119
imp 25819 25860
all 25861
all 25862
imp 19100 25863
all 25864
spec 5394 549 6682
spec 25865 542 25866
spec 25775 17 25867
subst 4039 549 183 6682 17665
spec 107 183 6682
subst 4272 183 549 25869 25870
mp 6854 25868 25871
spec 25687 5 25872
spec 25638 142 25873
mp 25590 25874 6682
mp 25585 25875 6682
subst 797 5 142 25876 8006
= 1971 25579
imp 24285 2226
imp 4113 24288
imp 25880 89
imp 25881 89
all 25882
imp 25883 89
imp 25884 24593
imp 25885 89
imp 25886 89
imp 25879 25887
imp 25888 89
imp 25889 89
imp 4068 25890
imp 25891 89
imp 25892 89
all 25893
imp 25894 89
imp 25544 776
imp 8668 25547
imp 25897 89
imp 25898 89
all 25899
imp 25900 89
imp 25553 6313
imp 6307 25902
imp 25903 89
imp 25901 25904
imp 25905 89
imp 25906 89
imp 25896 25907
imp 25908 89
imp 25909 89
imp 8654 25910
imp 25911 89
imp 25912 89
all 25913
imp 25914 89
imp 24682 5571
imp 25915 25916
= 5580 0
imp 25918 776
= 64 25045
imp 25920 89
imp 19234 25921
imp 25922 89
imp 25923 89
all 25924
imp 25925 89
imp 25918 89
imp 25927 7966
imp 7960 25928
imp 25929 89
imp 25926 25930
imp 25931 89
imp 25932 89
imp 25919 25933
imp 25934 89
imp 25935 89
imp 19220 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 24761 5571
imp 25941 25942
all 25943
* 2228 127
= 25945 0
imp 25946 776
* 2479 142
= 64 25948
imp 25949 89
imp 19690 25950
imp 25951 89
imp 25952 89
all 25953
imp 25954 89
imp 25946 89
imp 25956 9056
imp 9050 25957
imp 25958 89
imp 25955 25959
imp 25960 89
imp 25961 89
imp 25947 25962
imp 25963 89
imp 25964 89
imp 19676 25965
imp 25966 89
imp 25967 89
all 25968
imp 25969 89
imp 9041 2110
imp 25971 89
imp 25972 89
all 25973
imp 25974 89
imp 2013 9056
imp 9050 25976
imp 25977 89
imp 25975 25978
imp 25979 89
imp 25980 89
imp 2108 25981
imp 25982 89
imp 25983 89
imp 9011 25984
imp 25985 89
imp 25986 89
all 25987
imp 25988 89
imp 25989 5571
imp 25970 25990
all 25991
all 25992
imp 207 25993
imp 4124 25994
spec 5578 549 6682
spec 25995 1480 25996
mp 2922 6682 6682
intro 25998
intro 25999
mp 4044 6682 26000
intro 26001
dne 26002
mp 2922 25997 26003
= 0 1480
= 246 1923
imp 26006 89
all 26007
imp 26008 89
spec 6716 1480 6717
spec 250 542 6682
mp 26009 26010 26011
= 1 1923
refl 1480
law 26014
subst 26013 1480 0 6682 26015
mp 26005 26012 26016
intro 26017
mp 24265 26004 26018
spec 25944 1 26019
spec 25917 127 26020
mp 25539 6682 6682
intro 26022
intro 26023
mp 25540 6682 26024
intro 26025
dne 26026
mp 4045 26027 6682
mp 25538 26021 26028
imp 4045 25895
imp 26030 23248
mp 26030 6682 6682
intro 26032
intro 26033
mp 26031 6682 26034
intro 26035
dne 26036
mp 4045 26037 6682
mp 25895 26029 26038
subst 1114 1 21701 26039 6841
+ 394 17950
= 26041 1
= 1 25579
= 25579 1
= 25579 5570
refl 25577
law 26046
subst 26045 9437 17667 17868 26047
subst 26044 17944 17894 17961 26048
subst 26043 25577 17894 26049 26047
= 26041 1971
+ 142 21701
refl 26052
law 26053
subst 26051 21701 21666 21704 26054
subst 26042 21671 17894 21684 26055
subst 26042 17894 25577 26050 26056
subst 25878 21701 1 26040 26057
subst 25580 142 5 25877 26058
+ 5270 127
s 26060
= 26061 0
imp 26062 796
+ 5704 142
s 26064
= 64 26065
imp 26066 89
imp 7755 26067
imp 26068 89
imp 26069 89
all 26070
imp 26071 89
imp 26062 89
imp 26073 4131
imp 4124 26074
imp 26075 89
imp 26072 26076
imp 26077 89
imp 26078 89
imp 26063 26079
imp 26080 89
imp 26081 89
imp 7741 26082
imp 26083 89
imp 26084 89
all 26085
imp 26086 89
imp 4045 26087
imp 26088 24607
imp 26089 89
= 184 25647
imp 26091 89
all 26092
imp 26093 89
imp 26094 3104
all 26095
all 26096
s 25475
* 26098 5
s 26099
= 695 26100
imp 26101 89
all 26102
imp 26103 89
* 1 26100
+ 26105 127
= 17 26106
imp 26107 89
all 26108
imp 26109 89
imp 26110 89
imp 26104 26111
imp 26112 89
imp 26113 89
imp 26097 26114
imp 26115 89
imp 26116 89
imp 1367 26117
imp 26118 89
imp 26119 89
all 26120
imp 26121 89
imp 26122 89
all 26123
imp 26124 89
imp 26125 25110
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
s 25591
= 184 26131
imp 26132 89
all 26133
imp 26134 89
imp 26135 3104
all 26136
all 26137
s 25599
* 26139 5
s 26140
= 695 26141
imp 26142 89
all 26143
imp 26144 89
* 1 26141
+ 26146 127
= 17 26147
imp 26148 89
all 26149
imp 26150 89
imp 26151 89
imp 26145 26152
imp 26153 89
imp 26154 89
imp 26138 26155
imp 26156 89
imp 26157 89
imp 1367 26158
imp 26159 89
imp 26160 89
all 26161
imp 26162 89
imp 26163 89
all 26164
imp 26165 89
imp 26166 25193
imp 26167 89
imp 26168 89
all 26169
imp 26170 89
= 26065 0
imp 26172 796
= 64 25431
imp 26174 89
imp 7854 26175
imp 26176 89
imp 26177 89
all 26178
imp 26179 89
imp 26172 89
imp 26181 6313
imp 6307 26182
imp 26183 89
imp 26180 26184
imp 26185 89
imp 26186 89
imp 26173 26187
imp 26188 89
imp 26189 89
imp 7840 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
imp 6248 26195
imp 26196 24685
imp 26197 89
= 542 25
imp 26198 26199
imp 26171 26200
imp 25631 26201
imp 25674 14587
imp 26203 89
imp 26204 89
all 26205
imp 26206 89
s 25639
= 184 26208
imp 26209 89
all 26210
imp 26211 89
imp 26212 3104
all 26213
all 26214
s 25647
* 26216 5
s 26217
= 695 26218
imp 26219 89
all 26220
imp 26221 89
* 1 26218
+ 26223 127
= 17 26224
imp 26225 89
all 26226
imp 26227 89
imp 26228 89
imp 26222 26229
imp 26230 89
imp 26231 89
imp 26215 26232
imp 26233 89
imp 26234 89
imp 1367 26235
imp 26236 89
imp 26237 89
all 26238
imp 26239 89
imp 26240 89
all 26241
imp 26242 89
imp 26243 14671
imp 26244 89
imp 26245 89
all 26246
imp 26247 89
= 25431 0
imp 26249 796
= 64 25475
imp 26251 89
imp 7951 26252
imp 26253 89
imp 26254 89
all 26255
imp 26256 89
imp 26249 89
imp 26258 7966
imp 7960 26259
imp 26260 89
imp 26257 26261
imp 26262 89
imp 26263 89
imp 26250 26264
imp 26265 89
imp 26266 89
imp 7921 26267
imp 26268 89
imp 26269 89
all 26270
imp 26271 89
imp 7894 26272
imp 26273 24764
imp 26274 89
imp 26275 24688
imp 26248 26276
imp 26207 26277
all 26278
+ 25688 2228
= 184 26280
imp 26281 89
all 26282
imp 26283 89
imp 26284 3104
all 26285
all 26286
* 26131 5
s 26288
= 695 26289
imp 26290 89
all 26291
imp 26292 89
* 1 26289
+ 26294 127
= 17 26295
imp 26296 89
all 26297
imp 26298 89
imp 26299 89
imp 26293 26300
imp 26301 89
imp 26302 89
imp 26287 26303
imp 26304 89
imp 26305 89
imp 1367 26306
imp 26307 89
imp 26308 89
all 26309
imp 26310 89
imp 26311 89
all 26312
imp 26313 89
imp 26314 18649
imp 26315 89
imp 26316 89
all 26317
imp 26318 89
s 26280
= 184 26320
imp 26321 89
all 26322
imp 26323 89
imp 26324 3104
all 26325
all 26326
s 26131
* 26328 5
s 26329
= 695 26330
imp 26331 89
all 26332
imp 26333 89
* 1 26330
+ 26335 127
= 17 26336
imp 26337 89
all 26338
imp 26339 89
imp 26340 89
imp 26334 26341
imp 26342 89
imp 26343 89
imp 26327 26344
imp 26345 89
imp 26346 89
imp 1367 26347
imp 26348 89
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
imp 26355 18691
imp 26356 89
imp 26357 89
all 26358
imp 26359 89
= 25475 0
imp 26361 796
= 64 25599
imp 26363 89
imp 9041 26364
imp 26365 89
imp 26366 89
all 26367
imp 26368 89
imp 26361 89
imp 26370 9056
imp 9050 26371
imp 26372 89
imp 26369 26373
imp 26374 89
imp 26375 89
imp 26362 26376
imp 26377 89
imp 26378 89
imp 9011 26379
imp 26380 89
imp 26381 89
all 26382
imp 26383 89
imp 9005 26384
imp 26385 9074
imp 26386 89
imp 26387 5214
imp 26360 26388
imp 26319 26389
all 26390
all 26391
* 7697 7591
+ 26393 2479
= 184 26394
imp 26395 89
all 26396
imp 26397 89
imp 26398 3104
all 26399
all 26400
* 26208 5
s 26402
= 695 26403
imp 26404 89
all 26405
imp 26406 89
* 1 26403
+ 26408 127
= 17 26409
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
imp 26407 26414
imp 26415 89
imp 26416 89
imp 26401 26417
imp 26418 89
imp 26419 89
imp 1367 26420
imp 26421 89
imp 26422 89
all 26423
imp 26424 89
imp 26425 89
all 26426
imp 26427 89
imp 26428 5116
imp 26429 89
imp 26430 89
all 26431
imp 26432 89
s 26394
= 184 26434
imp 26435 89
all 26436
imp 26437 89
imp 26438 3104
all 26439
all 26440
s 26208
* 26442 5
s 26443
= 695 26444
imp 26445 89
all 26446
imp 26447 89
* 1 26444
+ 26449 127
= 17 26450
imp 26451 89
all 26452
imp 26453 89
imp 26454 89
imp 26448 26455
imp 26456 89
imp 26457 89
imp 26441 26458
imp 26459 89
imp 26460 89
imp 1367 26461
imp 26462 89
imp 26463 89
all 26464
imp 26465 89
imp 26466 89
all 26467
imp 26468 89
imp 26469 5179
imp 26470 89
imp 26471 89
all 26472
imp 26473 89
= 25599 0
imp 26475 796
= 64 25647
imp 26477 89
imp 1908 26478
imp 26479 89
imp 26480 89
all 26481
imp 26482 89
imp 26475 89
imp 26484 1915
imp 1877 26485
imp 26486 89
imp 26483 26487
imp 26488 89
imp 26489 89
imp 26476 26490
imp 26491 89
imp 26492 89
imp 2054 26493
imp 26494 89
imp 26495 89
all 26496
imp 26497 89
imp 4997 26498
imp 26499 5211
imp 26500 89
imp 26501 5214
imp 26474 26502
imp 26433 26503
all 26504
all 26505
all 26506
+ 5712 17
spec 5221 26508 6682
spec 26507 549 26509
spec 26392 5 26510
spec 26279 394 26511
spec 26202 1 26512
mp 25590 26513 6682
imp 3132 25193
imp 26515 89
imp 26516 89
all 26517
imp 26518 89
s 26508
= 1 26061
+ 22072 127
s 26522
* 1 1923
= 26523 26524
+ 3530 127
s 26526
= 26527 1
+ 17 21994
+ 51 26529
* 183 1480
* 313 1923
= 1 26532
= 26532 1
* 22137 16471
+ 51 549
* 21666 26536
= 26537 1
+ 17 21981
+ 16471 26539
+ 127 21998
+ 26536 26541
= 26542 1
+ 542 26539
+ 51 26544
+ 549 26541
+ 51 26546
= 26547 246
= 26546 1
+ 17 22045
+ 127 22047
= 26551 128
refl 26550
law 26553
subst 26552 22045 21994 22050 26554
+ 549 128
+ 127 2472
= 26556 26557
spec 22016 17 22017
spec 26558 21981 26559
subst 26549 26550 26529 26555 26560
refl 26545
law 26562
subst 26548 26544 26529 26561 26563
+ 26536 1
+ 51 2472
= 26565 26566
spec 21692 542 21693
spec 26567 26539 26568
subst 26543 26545 26530 26564 26569
* 51 16471
* 17 16471
+ 26571 26572
* 51 26536
* 127 26536
+ 26574 26575
= 26576 1
+ 16471 26572
+ 26536 26575
= 26579 26565
= 26575 1
+ 22790 21981
+ 22792 21998
+ 1 21998
= 26583 26584
refl 26582
law 26586
subst 26585 22790 17 22801 26587
spec 22808 542 22814
subst 26581 26582 26539 26588 26589
refl 26578
law 26591
subst 26580 26572 26539 26590 26592
+ 1 26575
= 26576 26594
= 26574 1
+ 1167 6906
+ 1167 6921
= 26598 1
+ 51 6906
+ 51 6921
= 26601 246
refl 26600
law 26603
subst 26602 6906 542 16498 26604
+ 1 6921
= 26598 26606
spec 56 51 6682
refl 26597
law 26609
subst 26607 1167 51 26608 26610
subst 26599 26600 16471 26605 26611
* 51 246
+ 1167 55
= 26613 26614
* 51 8
+ 1353 55
= 26616 26617
all 26618
spec 74 51 6682
spec 26619 51 26620
spec 26615 542 26621
subst 26596 26597 16471 26612 26622
refl 26573
law 26624
subst 26595 26571 16471 26623 26625
subst 26577 26578 26540 26593 26626
* 21666 1
+ 55 268
= 26628 26629
* 17682 1
+ 55 59
= 26631 26632
all 26633
spec 80 51 6682
spec 26634 17 26635
spec 26630 16471 26636
subst 26538 26573 26540 26627 26637
subst 26538 26540 26530 26570 26638
* 22137 1480
* 21666 1923
= 26641 26628
refl 26640
law 26643
subst 26642 1480 16471 16505 26644
= 26532 26524
refl 26531
law 26647
subst 26646 183 22137 22342 26648
subst 26534 26640 26535 26645 26649
subst 26534 26535 26530 26639 26650
subst 26533 26531 26530 26651 26648
+ 26529 51
+ 127 21999
+ 26654 51
= 26655 1
+ 51 21994
+ 17 26657
spec 17742 21994 17743
+ 21994 51
+ 17 26660
+ 21999 51
+ 127 26662
= 26663 128
= 26662 1
+ 21981 16471
+ 21998 246
+ 51 22009
= 26667 26668
spec 22228 51 22229
spec 26669 542 26670
+ 21981 16474
+ 21998 16478
= 26673 22009
refl 26672
law 26675
subst 26674 16474 16471 16477 26676
spec 22242 51 22248
subst 26665 26672 26666 26677 26678
subst 26665 26666 26657 26671 26679
refl 26661
law 26681
subst 26664 26660 26657 26680 26682
+ 26654 1
+ 127 22241
= 26684 26685
spec 17826 21994 17827
spec 26686 51 26687
subst 26656 26661 26658 26683 26688
subst 26656 26658 26530 26659 26689
s 26529
= 1 26655
+ 26529 0
s 26693
+ 26654 0
s 26695
= 26696 208
add0 26529
law 26698
refl 26694
law 26700
subst 26697 26693 26529 26699 26701
addS 26529 0
law 26703
subst 26656 26694 26691 26702 26704
refl 26653
law 26706
subst 26692 26653 26691 26705 26707
= 26527 208
+ 543 17
= 26526 1
+ 21994 17
+ 21999 127
= 26713 1
+ 21981 24496
+ 21998 128
+ 127 22009
= 26716 26717
spec 22228 17 22229
spec 26718 542 26719
+ 542 17
+ 21981 26721
+ 21998 6491
= 26723 22009
spec 16475 17 16476
refl 26722
law 26726
subst 26724 26721 24496 26725 26727
spec 22242 17 22248
subst 26714 26722 26715 26728 26729
subst 26714 26715 26529 26720 26730
= 26526 5533
= 3530 1
* 22137 542
* 21666 549
= 26735 1
+ 6906 21981
+ 6921 21998
= 26738 26584
refl 26737
law 26740
subst 26739 6906 542 16498 26741
spec 26630 542 26636
subst 26736 26737 22045 26742 26743
subst 26736 22045 21994 22050 26744
= 3530 22072
refl 543
law 26747
subst 26746 183 22137 22342 26748
subst 26733 26734 21994 26745 26749
refl 26710
law 26751
subst 26732 543 21994 26750 26752
subst 26711 26712 26529 26731 26753
s 26710
refl 26755
law 26756
subst 26709 26710 26529 26754 26757
subst 26528 26691 26653 26708 26758
subst 26528 26653 26530 26690 26759
subst 26528 26530 26531 26652 26760
subst 26525 183 549 25869 26761
refl 26520
law 26763
subst 26521 26520 23974 26762 26764
subst 26519 23974 26520 26765 6682
mp 26130 26514 26766
subst 23280 23974 26520 26765 6682
mp 26090 26767 26768
subst 18070 8 25577 26059 26769
mp 25578 6682 26770
intro 26771
gen 26772
mp 25543 25576 26773
intro 26774
dne 26775
mp 25514 6682 26776
intro 26777
gen 26778
mp 25465 25512 26779
intro 26780
dne 26781
mp 25421 6682 26782
intro 26783
gen 26784
mp 25408 25419 26785
intro 26786
dne 26787
intro 26788
intro 26789
intro 26790
gen 26791
gen 26792
gen 26793
intro 26794
gen 26795
gen 26796
mp 5703 25405 26797
intro 26798
= 6124 2150
imp 26800 89
all 26801
imp 26802 89
+ 2155 542
= 17 26804
imp 26805 89
all 26806
imp 26807 89
imp 26808 89
imp 26803 26809
imp 26810 89
imp 26811 89
imp 21371 26812
imp 26813 89
imp 26814 89
imp 1367 26815
imp 26816 89
imp 26817 89
all 26818
imp 26819 89
imp 26820 89
all 26821
imp 26822 89
imp 2145 1547
all 26824
all 26825
imp 26826 19602
imp 26827 89
imp 26828 89
imp 1367 26829
imp 26830 89
imp 26831 89
all 26832
imp 26833 89
imp 26834 89
all 26835
imp 26836 89
imp 2258 2654
imp 26838 89
imp 26839 89
all 26840
imp 26841 89
imp 2623 2315
imp 2269 26843
imp 26844 89
imp 26842 26845
imp 26846 89
imp 26847 89
imp 2652 26848
imp 26849 89
imp 26850 89
imp 2225 26851
imp 26852 89
imp 26853 89
all 26854
imp 26855 89
= 17 5570
imp 2337 26857
imp 26856 26858
imp 26837 26859
= 2615 0
imp 26861 776
= 64 5712
imp 26863 89
imp 2549 26864
imp 26865 89
imp 26866 89
all 26867
imp 26868 89
imp 26861 89
imp 26870 2559
imp 2458 26871
imp 26872 89
imp 26869 26873
imp 26874 89
imp 26875 89
imp 26862 26876
imp 26877 89
imp 26878 89
imp 2534 26879
imp 26880 89
imp 26881 89
all 26882
imp 26883 89
imp 5532 5571
imp 26884 26885
imp 19405 26886
all 26887
imp 19408 21353
imp 26889 89
imp 26890 89
imp 1367 26891
imp 26892 89
imp 26893 89
all 26894
imp 26895 89
imp 26896 89
all 26897
imp 26898 89
* 127 542
= 26900 0
imp 26901 776
* 142 549
= 64 26903
imp 26904 89
imp 2958 26905
imp 26906 89
imp 26907 89
all 26908
imp 26909 89
imp 26901 89
imp 26911 2929
imp 2922 26912
imp 26913 89
imp 26910 26914
imp 26915 89
imp 26916 89
imp 26902 26917
imp 26918 89
imp 26919 89
imp 2944 26920
imp 26921 89
imp 26922 89
all 26923
imp 26924 89
imp 2992 2913
imp 26926 89
imp 26927 89
all 26928
imp 26929 89
imp 26930 2932
imp 26931 89
imp 26932 89
imp 5869 26933
imp 26934 89
imp 26935 89
imp 2978 26936
imp 26937 89
imp 26938 89
all 26939
imp 26940 89
imp 26941 5571
imp 26925 26942
imp 26899 26943
all 26944
all 26945
imp 2538 5479
imp 26947 89
imp 26948 89
imp 1367 26949
imp 26950 89
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
all 26955
imp 26956 89
= 21998 0
imp 26958 776
= 64 22223
imp 26960 89
imp 4194 26961
imp 26962 89
imp 26963 89
all 26964
imp 26965 89
imp 26958 89
imp 26967 4131
imp 4124 26968
imp 26969 89
imp 26966 26970
imp 26971 89
imp 26972 89
imp 26959 26973
imp 26974 89
imp 26975 89
imp 4180 26976
imp 26977 89
imp 26978 89
all 26979
imp 26980 89
imp 7755 4115
imp 26982 89
imp 26983 89
all 26984
imp 26985 89
imp 26986 4134
imp 26987 89
imp 26988 89
imp 9955 26989
imp 26990 89
imp 26991 89
imp 7741 26992
imp 26993 89
imp 26994 89
all 26995
imp 26996 89
imp 26997 5534
imp 26981 26998
imp 26957 26999
all 27000
all 27001
all 27002
imp 2013 27003
imp 1877 27004
imp 2947 5479
imp 27006 89
imp 27007 89
imp 1367 27008
imp 27009 89
imp 27010 89
all 27011
imp 27012 89
imp 27013 89
all 27014
imp 27015 89
imp 8668 5495
imp 27017 89
imp 27018 89
all 27019
imp 27020 89
imp 5501 6313
imp 6307 27022
imp 27023 89
imp 27021 27024
imp 27025 89
imp 27026 89
imp 5492 27027
imp 27028 89
imp 27029 89
imp 8654 27030
imp 27031 89
imp 27032 89
all 27033
imp 27034 89
imp 7854 2676
imp 27036 89
imp 27037 89
all 27038
imp 27039 89
imp 2471 6313
imp 6307 27041
imp 27042 89
imp 27040 27043
imp 27044 89
imp 27045 89
imp 5516 27046
imp 27047 89
imp 27048 89
imp 7840 27049
imp 27050 89
imp 27051 89
all 27052
imp 27053 89
imp 27054 5534
imp 27035 27055
imp 27016 27056
all 27057
all 27058
all 27059
imp 1135 27060
imp 2269 27061
all 27062
spec 5544 127 6682
spec 27063 17 27064
spec 27005 51 27065
mp 1588 27066 6682
mp 1589 27067 6682
spec 26946 127 27068
spec 26888 5 27069
spec 26860 1 27070
spec 2175 127 6682
mp 26823 27071 27072
mp 5569 27073 6682
mp 2129 27074 6682
intro 27075
intro 27076
gen 27077
gen 27078
intro 27079
intro 27080
gen 27081
gen 27082
mp 5579 26799 27083
intro 27084
+ 5 142
= 17 27086
= 5493 0
imp 27088 1054
* 394 549
= 64 27090
imp 27091 89
imp 2911 27092
imp 27093 89
imp 27094 89
all 27095
imp 27096 89
imp 27088 89
imp 27098 2929
imp 2922 27099
imp 27100 89
imp 27097 27101
imp 27102 89
imp 27103 89
imp 27089 27104
imp 27105 89
imp 27106 89
imp 2878 27107
imp 27108 89
imp 27109 89
all 27110
imp 27111 89
= 27090 0
imp 27113 796
* 542 720
= 64 27115
imp 27116 89
imp 7755 27117
imp 27118 89
imp 27119 89
all 27120
imp 27121 89
imp 27113 89
imp 27123 4131
imp 4124 27124
imp 27125 89
imp 27122 27126
imp 27127 89
imp 27128 89
imp 27114 27129
imp 27130 89
imp 27131 89
imp 7741 27132
imp 27133 89
imp 27134 89
all 27135
imp 27136 89
+ 17 394
= 1 27138
imp 27137 27139
= 27086 0
imp 2476 27141
imp 5491 27141
+ 549 1878
= 184 27144
imp 27145 89
all 27146
imp 27147 89
imp 27148 2495
all 27149
all 27150
+ 394 720
s 27152
* 27153 5
s 27154
= 695 27155
imp 27156 89
all 27157
imp 27158 89
* 1 27155
+ 27160 127
= 17 27161
imp 27162 89
all 27163
imp 27164 89
imp 27165 89
imp 27159 27166
imp 27167 89
imp 27168 89
imp 27151 27169
imp 27170 89
imp 27171 89
imp 1367 27172
imp 27173 89
imp 27174 89
all 27175
imp 27176 89
imp 27177 89
all 27178
imp 27179 89
imp 27180 5495
imp 27181 89
imp 27182 89
all 27183
imp 27184 89
imp 27185 5504
imp 27186 89
imp 27187 89
imp 27143 27188
imp 27189 89
imp 27190 89
imp 27142 27191
imp 27192 89
= 27138 0
imp 2877 27194
imp 27088 27194
+ 720 2228
= 184 27197
imp 27198 89
all 27199
imp 27200 89
imp 27201 2897
all 27202
all 27203
+ 542 1414
s 27205
* 27206 5
s 27207
= 695 27208
imp 27209 89
all 27210
imp 27211 89
* 1 27208
+ 27213 127
= 17 27214
imp 27215 89
all 27216
imp 27217 89
imp 27218 89
imp 27212 27219
imp 27220 89
imp 27221 89
imp 27204 27222
imp 27223 89
imp 27224 89
imp 1367 27225
imp 27226 89
imp 27227 89
all 27228
imp 27229 89
imp 27230 89
all 27231
imp 27232 89
imp 27233 27092
imp 27234 89
imp 27235 89
all 27236
imp 27237 89
imp 27238 27101
imp 27239 89
imp 27240 89
imp 27196 27241
imp 27242 89
imp 27243 89
imp 27195 27244
imp 27245 89
= 27115 0
imp 27247 796
* 549 1414
= 64 27249
imp 27250 89
imp 7854 27251
imp 27252 89
imp 27253 89
all 27254
imp 27255 89
imp 27247 89
imp 27257 6313
imp 6307 27258
imp 27259 89
imp 27256 27260
imp 27261 89
imp 27262 89
imp 27248 27263
imp 27264 89
imp 27265 89
imp 7840 27266
imp 27267 89
imp 27268 89
all 27269
imp 27270 89
+ 127 542
= 1 27272
imp 27271 27273
all 27274
imp 27246 27275
= 27249 0
imp 27277 796
* 720 1878
= 64 27279
imp 27280 89
imp 7951 27281
imp 27282 89
imp 27283 89
all 27284
imp 27285 89
imp 27277 89
imp 27287 7966
imp 7960 27288
imp 27289 89
imp 27286 27290
imp 27291 89
imp 27292 89
imp 27278 27293
imp 27294 89
imp 27295 89
imp 7921 27296
imp 27297 89
imp 27298 89
all 27299
imp 27300 89
imp 27301 797
all 27302
imp 27134 27303
all 27304
imp 7854 1579
imp 27306 89
imp 27307 89
all 27308
imp 27309 89
imp 1589 6313
imp 6307 27311
imp 27312 89
imp 27310 27313
imp 27314 89
imp 27315 89
imp 965 27316
imp 27317 89
imp 27318 89
imp 7840 27319
imp 27320 89
imp 9070 797
all 27322
imp 27321 27323
all 27324
all 27325
spec 2343 542 6682
spec 27326 1488 27327
spec 27305 27086 27328
spec 27276 1 27329
= 6124 1925
imp 27331 89
all 27332
imp 27333 89
+ 1930 542
= 17 27335
imp 27336 89
all 27337
imp 27338 89
imp 27339 89
imp 27334 27340
imp 27341 89
imp 27342 89
imp 2247 27343
imp 27344 89
imp 27345 89
imp 1367 27346
imp 27347 89
imp 27348 89
all 27349
imp 27350 89
imp 27351 89
all 27352
imp 27353 89
= 2005 549
imp 27355 89
imp 2958 27356
imp 27357 89
imp 27358 89
all 27359
imp 27360 89
= 2924 17
imp 27362 89
all 27363
imp 27364 89
imp 27365 89
imp 2923 27366
imp 2922 27367
imp 27368 89
imp 27361 27369
imp 27370 89
imp 27371 89
imp 5851 27372
imp 27373 89
imp 27374 89
imp 2944 27375
imp 27376 89
* 1 542
= 27378 0
imp 27379 27194
= 2005 1449
imp 27381 89
imp 27233 27382
imp 27383 89
imp 27384 89
all 27385
imp 27386 89
imp 27379 89
imp 27388 27366
imp 2922 27389
imp 27390 89
imp 27387 27391
imp 27392 89
imp 27393 89
imp 27380 27394
imp 27395 89
imp 27396 89
imp 27195 27397
imp 27398 89
imp 5631 27399
imp 27377 27400
imp 2923 27401
imp 2922 27402
imp 4069 1054
= 1719 720
imp 27405 89
imp 4160 27406
imp 27407 89
imp 27408 89
all 27409
imp 27410 89
= 4126 127
imp 27412 89
all 27413
imp 27414 89
imp 27415 89
imp 4125 27416
imp 4124 27417
imp 27418 89
imp 27411 27419
imp 27420 89
imp 27421 89
imp 27404 27422
imp 27423 89
imp 27424 89
imp 4146 27425
imp 27426 89
imp 4067 5396
= 22072 0
imp 27429 5396
imp 5405 4086
all 27431
all 27432
imp 27433 5426
imp 27434 89
imp 27435 89
imp 1367 27436
imp 27437 89
imp 27438 89
all 27439
imp 27440 89
imp 27441 89
all 27442
imp 27443 89
= 1719 1689
imp 27445 89
imp 27444 27446
imp 27447 89
imp 27448 89
all 27449
imp 27450 89
imp 27429 89
imp 27452 27416
imp 4124 27453
imp 27454 89
imp 27451 27455
imp 27456 89
imp 27457 89
imp 27430 27458
imp 27459 89
imp 27460 89
imp 27428 27461
imp 27462 89
imp 6449 27463
imp 27427 27464
imp 4125 27465
imp 4124 27466
all 27467
imp 7360 2226
= 1719 1414
imp 27470 89
imp 6365 27471
imp 27472 89
imp 27473 89
all 27474
imp 27475 89
= 6308 127
imp 27477 89
all 27478
imp 27479 89
imp 27480 89
imp 7399 27481
imp 6307 27482
imp 27483 89
imp 27476 27484
imp 27485 89
imp 27486 89
imp 27469 27487
imp 27488 89
imp 27489 89
imp 6351 27490
imp 27491 89
= 17823 0
imp 6253 27493
* 1 720
= 27495 0
imp 27496 27493
= 184 20016
imp 27498 89
all 27499
imp 27500 89
imp 27501 6271
all 27502
all 27503
s 20045
* 27505 5
s 27506
= 695 27507
imp 27508 89
all 27509
imp 27510 89
* 1 27507
+ 27512 127
= 17 27513
imp 27514 89
all 27515
imp 27516 89
imp 27517 89
imp 27511 27518
imp 27519 89
imp 27520 89
imp 27504 27521
imp 27522 89
imp 27523 89
imp 1367 27524
imp 27525 89
imp 27526 89
all 27527
imp 27528 89
imp 27529 89
all 27530
imp 27531 89
= 1719 1532
imp 27533 89
imp 27532 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 27496 89
imp 27540 27481
imp 6307 27541
imp 27542 89
imp 27539 27543
imp 27544 89
imp 27545 89
imp 27497 27546
imp 27547 89
imp 27548 89
imp 27494 27549
imp 27550 89
imp 8704 27551
imp 27492 27552
imp 7399 27553
imp 6307 27554
all 27555
all 27556
= 1719 1878
imp 27558 89
imp 14476 27559
imp 27560 89
imp 27561 89
all 27562
imp 27563 89
= 7961 127
imp 27565 89
all 27566
imp 27567 89
imp 27568 89
imp 7529 27569
imp 7960 27570
imp 27571 89
imp 27564 27572
imp 27573 89
imp 27574 89
imp 19153 27575
imp 27576 89
imp 27577 89
imp 14462 27578
imp 27579 89
imp 7920 5396
* 1 1414
= 27582 0
imp 27583 5396
imp 5405 7937
all 27585
all 27586
imp 27587 5426
imp 27588 89
imp 27589 89
imp 1367 27590
imp 27591 89
imp 27592 89
all 27593
imp 27594 89
imp 27595 89
all 27596
imp 27597 89
= 1719 1879
imp 27599 89
imp 27598 27600
imp 27601 89
imp 27602 89
all 27603
imp 27604 89
imp 27583 89
imp 27606 27569
imp 7960 27607
imp 27608 89
imp 27605 27609
imp 27610 89
imp 27611 89
imp 27584 27612
imp 27613 89
imp 27614 89
imp 27581 27615
imp 27616 89
imp 14691 27617
imp 27580 27618
imp 7529 27619
imp 7960 27620
all 27621
all 27622
all 27623
imp 14649 2260
imp 27625 89
imp 27626 89
all 27627
imp 27628 89
= 9051 127
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
imp 2270 27634
imp 9050 27635
imp 27636 89
imp 27629 27637
imp 27638 89
imp 27639 89
imp 2227 27640
imp 27641 89
imp 27642 89
imp 14635 27643
imp 27644 89
imp 9010 5396
imp 5405 9027
all 27647
all 27648
imp 27649 5426
imp 27650 89
imp 27651 89
imp 1367 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
imp 27657 89
all 27658
imp 27659 89
imp 27660 5439
imp 27661 89
imp 27662 89
all 27663
imp 27664 89
imp 5445 27634
imp 9050 27666
imp 27667 89
imp 27665 27668
imp 27669 89
imp 27670 89
imp 5400 27671
imp 27672 89
imp 27673 89
imp 27646 27674
imp 27675 89
imp 18711 27676
imp 27645 27677
imp 2270 27678
imp 9050 27679
all 27680
all 27681
all 27682
all 27683
spec 5465 542 6682
spec 27684 394 27685
spec 27624 5 27686
spec 27557 1 27687
spec 27468 142 27688
spec 27403 127 27689
mp 2458 27690 6682
mp 2471 27691 6682
mp 5529 27692 6682
mp 27354 27693 6682
mp 27193 27330 27694
spec 27140 17 27695
mp 27112 27696 6682
mp 27087 6682 27697
intro 27698
gen 27699
mp 5531 6682 27700
intro 27701
dne 27702
intro 27703
intro 27704
intro 27705
gen 27706
gen 27707
gen 27708
intro 27709
intro 27710
gen 27711
gen 27712
gen 27713
mp 5545 27085 27714
intro 27715
= 148 0
imp 2476 27717
= 1372 0
imp 27719 27717
+ 1878 720
= 184 27721
imp 27722 89
all 27723
imp 27724 89
imp 27725 2495
all 27726
all 27727
s 1775
* 27729 5
s 27730
= 695 27731
imp 27732 89
all 27733
imp 27734 89
* 1 27731
+ 27736 127
= 17 27737
imp 27738 89
all 27739
imp 27740 89
imp 27741 89
imp 27735 27742
imp 27743 89
imp 27744 89
imp 27728 27745
imp 27746 89
imp 27747 89
imp 1367 27748
imp 27749 89
imp 27750 89
all 27751
imp 27752 89
imp 27753 89
all 27754
imp 27755 89
= 5398 21981
imp 27757 89
imp 27756 27758
imp 27759 89
imp 27760 89
all 27761
imp 27762 89
imp 27719 89
= 2517 142
imp 27765 89
all 27766
imp 27767 89
imp 27768 89
imp 27764 27769
imp 2458 27770
imp 27771 89
imp 27763 27772
imp 27773 89
imp 27774 89
imp 27720 27775
imp 27776 89
imp 27777 89
imp 27718 27778
imp 27779 89
= 1107 51
imp 27781 89
all 27782
imp 27783 89
spec 196 51 6682
imp 15474 1111
imp 2922 27786
imp 123 1111
imp 1240 27788
all 27789
spec 140 1106 6682
spec 27790 542 27791
spec 27787 51 27792
mp 2458 27793 6682
mp 2476 27794 6682
mp 27784 27785 27795
intro 27796
dne 27797
intro 27798
mp 27718 6682 27799
= 0 1372
= 246 21981
imp 27802 89
all 27803
imp 27804 89
spec 6716 1372 6717
= 246 163
imp 27807 89
all 27808
imp 27809 89
imp 259 27810
imp 523 27811
spec 266 5 6682
spec 27812 394 27813
imp 2292 1743
imp 27815 89
imp 27816 89
imp 1367 27817
imp 27818 89
imp 27819 89
all 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
imp 2549 259
imp 6449 259
all 27827
spec 3779 542 6682
mp 2458 23855 6682
mp 5844 27829 27830
spec 27828 17 27831
spec 27826 5 27832
mp 27825 27833 6682
mp 255 27814 27834
imp 11299 89
= 2 542
imp 27837 89
all 27838
imp 27839 89
spec 16583 394 16584
mp 27840 27841 20918
subst 206 0 394 6682 16589
mp 2470 6682 27843
intro 27844
mp 27836 27842 27845
mp 6081 27835 27846
mp 27805 27806 27847
= 1 21981
refl 1372
law 27850
subst 27849 1372 0 6682 27851
mp 27801 27848 27852
intro 27853
mp 27719 27854 6682
intro 27855
dne 27856
intro 27857
mp 27720 6682 27858
* 127 142
s 27860
+ 27861 1
= 27862 5412
imp 27863 89
all 27864
imp 27865 89
+ 5417 27860
= 17 27867
imp 27868 89
all 27869
imp 27870 89
imp 27871 89
imp 27866 27872
imp 27873 89
imp 27874 89
imp 5408 27875
imp 27876 89
imp 27877 89
imp 1367 27878
imp 27879 89
imp 27880 89
all 27881
imp 27882 89
imp 27883 89
all 27884
imp 27885 89
* 64 127
= 27887 1372
imp 27888 89
imp 27886 27889
imp 27890 89
spec 27761 64 6682
s 1001
+ 27893 1
= 27894 27731
imp 27895 89
all 27896
imp 27897 89
+ 27736 1001
= 17 27899
imp 27900 89
all 27901
imp 27902 89
imp 27903 89
imp 27898 27904
imp 27905 89
imp 27906 89
imp 27728 27907
imp 27908 89
imp 27909 89
imp 1367 27910
imp 27911 89
imp 27912 89
all 27913
imp 27914 89
imp 27915 89
all 27916
imp 27917 89
imp 2549 27918
+ 2228 542
= 184 27920
imp 27921 89
all 27922
imp 27923 89
imp 27924 2897
all 27925
all 27926
+ 1414 142
s 27928
* 27929 5
s 27930
= 1785 27931
imp 27932 89
all 27933
imp 27934 89
* 1 27931
+ 27936 1783
= 17 27937
imp 27938 89
all 27939
imp 27940 89
imp 27941 89
imp 27935 27942
imp 27943 89
imp 27944 89
imp 27927 27945
imp 27946 89
imp 27947 89
imp 1367 27948
imp 27949 89
imp 27950 89
all 27951
imp 27952 89
imp 27953 89
all 27954
imp 27955 89
imp 6449 27956
all 27957
+ 2479 542
= 184 27959
imp 27960 89
all 27961
imp 27962 89
imp 27963 4086
all 27964
all 27965
+ 1878 142
s 27967
* 27968 5
s 27969
= 1785 27970
imp 27971 89
all 27972
imp 27973 89
* 1 27970
+ 27975 1783
= 17 27976
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
imp 27974 27981
imp 27982 89
imp 27983 89
imp 27966 27984
imp 27985 89
imp 27986 89
imp 1367 27987
imp 27988 89
imp 27989 89
all 27990
imp 27991 89
imp 27992 89
all 27993
imp 27994 89
imp 8704 27995
all 27996
all 27997
imp 5631 27998
imp 1779 6271
all 28000
all 28001
imp 28002 1803
imp 28003 89
imp 28004 89
imp 1367 28005
imp 28006 89
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
all 28011
imp 28012 89
imp 14691 28013
all 28014
all 28015
imp 6449 28016
all 28017
spec 1820 542 6682
spec 28018 142 28019
spec 27999 1 28020
mp 2258 28021 6682
spec 27958 17 28022
spec 27919 5 28023
mp 27825 28024 6682
mp 27886 6682 28025
* 3855 142
= 28027 1
* 5 1719
* 17 3718
= 28030 70
refl 28029
law 28032
subst 28031 1719 394 6682 28033
* 1 3692
= 1 28030
= 28030 1
* 3855 1
* 5 70
= 28038 28039
spec 86 1 6682
spec 85 5 28041
spec 28040 127 28042
* 59 127
* 69 142
= 28045 5398
= 70 2005
spec 66 5 6682
spec 28047 1 28048
refl 28044
law 28050
subst 28046 59 64 28049 28051
= 1 28045
* 163 1
* 127 59
= 28054 28055
all 28056
spec 86 5 6682
spec 28057 1 28058
spec 84 127 28059
subst 28053 28044 28029 28060 28051
subst 28037 28044 27887 28052 28061
subst 28037 27887 28035 28043 28062
subst 28036 28029 28035 28063 28033
subst 28028 28035 28029 28064 28043
subst 28028 28029 1372 28034 28065
mp 27888 28026 28066
intro 28067
mp 27891 27892 28068
intro 28069
mp 27763 6682 28070
= 5398 542
imp 28072 89
imp 5631 28073
imp 28074 89
imp 28075 89
all 28076
imp 28077 89
imp 2471 27769
imp 2458 28079
imp 28080 89
imp 28078 28081
imp 28082 89
imp 28083 89
imp 19492 28084
imp 28085 89
imp 28086 89
imp 5617 28087
imp 28088 89
imp 2877 2470
imp 20196 6287
imp 28091 89
imp 28092 89
imp 1367 28093
imp 28094 89
imp 28095 89
all 28096
imp 28097 89
imp 28098 89
all 28099
imp 28100 89
imp 28101 2913
imp 28102 89
imp 28103 89
all 28104
imp 28105 89
imp 28106 2932
imp 28107 89
imp 28108 89
imp 20319 28109
imp 28110 89
imp 28111 89
imp 28090 28112
imp 28113 89
imp 28114 2931
imp 26994 4133
all 28116
imp 27321 27312
all 28118
all 28119
spec 2046 542 6682
spec 28120 394 28121
spec 28117 142 28122
spec 28115 127 28123
mp 28089 28124 6682
mp 2458 28125 6682
mp 2471 28126 6682
intro 28127
intro 28128
mp 27771 28071 28129
intro 28130
mp 27774 27859 28131
intro 28132
mp 27777 27800 28133
intro 28134
intro 28135
mp 2259 6682 6682
intro 28137
intro 28138
mp 2261 6682 28139
intro 28140
dne 28141
mp 2259 28136 28142
intro 28143
mp 2258 6682 6682
intro 28145
intro 28146
mp 2261 6682 28147
intro 28148
dne 28149
mp 2258 28144 28150
intro 28151
mp 2262 28152 6682
mp 27780 6682 28153
intro 28154
gen 28155
mp 2264 6682 28156
intro 28157
dne 28158
intro 28159
mp 2278 6682 6682
intro 28161
intro 28162
mp 2280 6682 28163
intro 28164
dne 28165
mp 2278 28160 28166
intro 28167
mp 2265 6682 6682
intro 28169
intro 28170
mp 2280 6682 28171
intro 28172
dne 28173
mp 2265 28168 28174
intro 28175
mp 2281 6682 6682
intro 28177
intro 28178
mp 2283 6682 28179
intro 28180
dne 28181
mp 2281 28176 28182
intro 28183
mp 2227 6682 6682
intro 28185
intro 28186
mp 2283 6682 28187
intro 28188
dne 28189
mp 2227 28184 28190
intro 28191
mp 2284 6682 6682
intro 28193
intro 28194
mp 2286 6682 28195
intro 28196
dne 28197
mp 2284 28192 28198
intro 28199
mp 2225 6682 6682
intro 28201
intro 28202
mp 2286 6682 28203
intro 28204
dne 28205
mp 2225 28200 28206
intro 28207
mp 2287 28208 6682
intro 28209
intro 28210
intro 28211
intro 28212
gen 28213
gen 28214
gen 28215
gen 28216
gen 28217
gen 28218
mp 5466 27716 28219
intro 28220
s 6
+ 28222 1
= 28223 127
imp 28224 89
all 28225
imp 28226 89
+ 5261 3411
= 184 28228
imp 28229 89
all 28230
imp 28231 89
imp 28232 3104
all 28233
all 28234
+ 5270 1480
s 28236
* 28237 5
s 28238
= 695 28239
imp 28240 89
all 28241
imp 28242 89
* 1 28239
+ 28244 127
= 17 28245
imp 28246 89
all 28247
imp 28248 89
imp 28249 89
imp 28243 28250
imp 28251 89
imp 28252 89
imp 28235 28253
imp 28254 89
imp 28255 89
imp 1367 28256
imp 28257 89
imp 28258 89
all 28259
imp 28260 89
imp 28261 89
all 28262
imp 28263 89
imp 28264 5322
imp 28265 89
imp 28266 89
all 28267
imp 28268 89
imp 28269 5388
all 28270
all 28271
imp 28227 28272
imp 5392 28273
all 28274
+ 5704 0
= 184 28276
imp 28277 89
all 28278
imp 28279 89
imp 28280 3104
all 28281
all 28282
+ 5712 0
s 28284
* 28285 5
s 28286
= 695 28287
imp 28288 89
all 28289
imp 28290 89
* 1 28287
+ 28292 127
= 17 28293
imp 28294 89
all 28295
imp 28296 89
imp 28297 89
imp 28291 28298
imp 28299 89
imp 28300 89
imp 28283 28301
imp 28302 89
imp 28303 89
imp 1367 28304
imp 28305 89
imp 28306 89
all 28307
imp 28308 89
imp 28309 89
all 28310
imp 28311 89
imp 28312 5179
imp 28313 89
imp 28314 89
all 28315
imp 28316 89
imp 5740 5767
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
imp 28322 119
imp 28317 28323
all 28324
all 28325
imp 255 28326
ind 5392
imp 5362 5653
imp 28329 89
imp 28330 89
all 28331
imp 28332 89
imp 5387 1017
imp 28333 28334
imp 8890 89
imp 24204 28336
imp 28337 89
imp 28338 89
all 28339
imp 28340 89
imp 24204 24236
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
imp 28346 119
imp 28341 28347
all 28348
imp 24386 5025
imp 28350 89
imp 28351 89
all 28352
imp 28353 89
imp 24386 5052
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
imp 28359 119
imp 28354 28360
all 28361
all 28362
spec 5062 378 6682
spec 28363 127 28364
spec 28349 5 28365
spec 28335 1 28366
imp 3132 5653
imp 28368 89
imp 28369 89
all 28370
imp 28371 89
+ 378 0
+ 1001 0
= 28374 1
= 1 1001
= 907 5398
spec 66 127 6682
spec 28377 17 28378
refl 378
law 28380
subst 28376 378 2380 28379 28381
+ 2380 0
add0 2380
law 28384
= 28374 21157
refl 28373
law 28387
subst 28386 378 2380 28379 28388
subst 28375 28383 2380 28385 28389
subst 28375 2380 378 28382 28390
subst 28372 28373 378 28391 6682
mp 5745 28367 28392
mp 28322 28393 6682
intro 28394
intro 28395
gen 28396
gen 28397
intro 28398
mp 28327 28328 28399
+ 24169 1414
= 184 28401
imp 28402 89
all 28403
imp 28404 89
imp 28405 3104
all 28406
all 28407
+ 5704 549
s 28409
* 28410 5
s 28411
= 695 28412
imp 28413 89
all 28414
imp 28415 89
* 1 28412
+ 28417 127
= 17 28418
imp 28419 89
all 28420
imp 28421 89
imp 28422 89
imp 28416 28423
imp 28424 89
imp 28425 89
imp 28408 28426
imp 28427 89
imp 28428 89
imp 1367 28429
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
imp 28434 89
all 28435
imp 28436 89
imp 28437 24236
imp 28438 89
imp 28439 89
all 28440
imp 28441 89
imp 28442 89
all 28443
+ 24351 1878
= 184 28445
imp 28446 89
all 28447
imp 28448 89
imp 28449 3104
all 28450
all 28451
s 5262
* 28453 5
s 28454
= 695 28455
imp 28456 89
all 28457
imp 28458 89
* 1 28455
+ 28460 127
= 17 28461
imp 28462 89
all 28463
imp 28464 89
imp 28465 89
imp 28459 28466
imp 28467 89
imp 28468 89
imp 28452 28469
imp 28470 89
imp 28471 89
imp 1367 28472
imp 28473 89
imp 28474 89
all 28475
imp 28476 89
imp 28477 89
all 28478
imp 28479 89
imp 28480 4939
imp 28481 89
imp 28482 89
all 28483
imp 28484 89
imp 28485 89
all 28486
imp 28487 89
spec 4948 1002 6682
spec 28488 142 28489
+ 5712 593
= 28491 0
imp 28492 796
= 64 28236
imp 28494 89
imp 2992 28495
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
imp 28492 89
imp 28501 2929
imp 2922 28502
imp 28503 89
imp 28500 28504
imp 28505 89
imp 28506 89
imp 28493 28507
imp 28508 89
imp 28509 89
imp 2978 28510
imp 28511 89
imp 28512 89
all 28513
imp 28514 89
imp 2469 28515
imp 28516 8779
imp 28517 89
imp 28518 89
all 28519
= 28236 0
imp 28521 796
+ 5704 1923
= 64 28523
imp 28524 89
imp 1718 28525
imp 28526 89
imp 28527 89
all 28528
imp 28529 89
imp 28521 89
imp 28531 2199
imp 2051 28532
imp 28533 89
imp 28530 28534
imp 28535 89
imp 28536 89
imp 28522 28537
imp 28538 89
imp 28539 89
imp 2188 28540
imp 28541 89
imp 28542 89
all 28543
imp 28544 89
imp 1321 28545
imp 28546 4634
imp 28547 89
imp 28548 89
all 28549
imp 28550 89
+ 2574 313
spec 4666 28552 6682
spec 28551 394 28553
= 127 17
= 13 127
imp 28480 24345
imp 28557 89
imp 28558 89
all 28559
imp 28560 89
+ 24392 2228
= 184 28562
imp 28563 89
all 28564
imp 28565 89
imp 28566 3104
all 28567
all 28568
s 28401
* 28570 5
s 28571
= 695 28572
imp 28573 89
all 28574
imp 28575 89
* 1 28572
+ 28577 127
= 17 28578
imp 28579 89
all 28580
imp 28581 89
imp 28582 89
imp 28576 28583
imp 28584 89
imp 28585 89
imp 28569 28586
imp 28587 89
imp 28588 89
imp 1367 28589
imp 28590 89
imp 28591 89
all 28592
imp 28593 89
imp 28594 89
all 28595
imp 28596 89
imp 28597 6387
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
imp 24427 23281
imp 28603 89
imp 28604 89
all 28605
imp 28606 89
imp 28607 1017
imp 28602 28608
+ 24441 2479
= 184 28610
imp 28611 89
all 28612
imp 28613 89
imp 28614 3104
all 28615
all 28616
s 28445
* 28618 5
s 28619
= 695 28620
imp 28621 89
all 28622
imp 28623 89
* 1 28620
+ 28625 127
= 17 28626
imp 28627 89
all 28628
imp 28629 89
imp 28630 89
imp 28624 28631
imp 28632 89
imp 28633 89
imp 28617 28634
imp 28635 89
imp 28636 89
imp 1367 28637
imp 28638 89
imp 28639 89
all 28640
imp 28641 89
imp 28642 89
all 28643
imp 28644 89
imp 28645 14498
imp 28646 89
imp 28647 89
all 28648
imp 28649 89
imp 25636 119
imp 28650 28651
all 28652
= 3258 549
imp 28654 89
all 28655
imp 28656 89
= 3258 593
imp 28658 89
all 28659
imp 28660 89
= 6124 1480
imp 28662 89
all 28663
imp 28664 89
imp 8929 8929
imp 28665 28666
imp 123 21567
imp 8933 28668
all 28669
spec 140 591 6682
spec 28670 591 28671
spec 28667 542 28672
spec 107 591 6682
mp 28661 28673 28674
s 593
+ 28676 1
= 28677 549
imp 28678 89
all 28679
imp 28680 89
= 3258 28676
imp 28682 89
all 28683
imp 28684 89
= 6124 24015
imp 28686 89
all 28687
imp 28688 89
+ 24015 1
= 28690 5
imp 28691 89
all 28692
imp 28693 89
imp 28694 8929
imp 28689 28695
spec 28670 1491 28671
spec 28696 542 28697
spec 117 591 6682
mp 28685 28698 28699
mp 28681 28700 6682
mp 28657 28675 28701
mp 28657 6682 28702
spec 28653 5 28703
spec 28609 17 28704
mp 28561 28705 6682
mp 24391 28706 6682
subst 797 5 17 28707 8006
imp 7755 28525
imp 28709 89
imp 28710 89
all 28711
imp 28712 89
imp 28531 4131
imp 4124 28714
imp 28715 89
imp 28713 28716
imp 28717 89
imp 28718 89
imp 28522 28719
imp 28720 89
imp 28721 89
imp 7741 28722
imp 28723 89
imp 28724 89
all 28725
imp 28726 89
imp 4045 28727
imp 28728 24607
imp 28729 89
imp 28730 206
= 246 593
imp 28732 89
all 28733
imp 28734 89
+ 5704 17
= 28736 0
imp 28737 796
+ 5261 127
= 64 28739
imp 28740 89
imp 7854 28741
imp 28742 89
imp 28743 89
all 28744
imp 28745 89
imp 28737 89
imp 28747 6313
imp 6307 28748
imp 28749 89
imp 28746 28750
imp 28751 89
imp 28752 89
imp 28738 28753
imp 28754 89
imp 28755 89
imp 7840 28756
imp 28757 89
imp 28758 89
all 28759
imp 28760 89
imp 6248 28761
imp 28762 24685
imp 28763 89
imp 28764 206
all 28765
imp 5855 28766
imp 259 28767
+ 20160 17
= 28769 0
imp 28770 796
+ 19207 127
= 64 28772
imp 28773 89
imp 7951 28774
imp 28775 89
imp 28776 89
all 28777
imp 28778 89
imp 28770 89
imp 28780 7966
imp 7960 28781
imp 28782 89
imp 28779 28783
imp 28784 89
imp 28785 89
imp 28771 28786
imp 28787 89
imp 28788 89
imp 7921 28789
imp 28790 89
imp 28791 89
all 28792
imp 28793 89
imp 7894 28794
imp 28795 24764
imp 28796 89
imp 28797 206
all 28798
imp 19056 28799
imp 259 28800
all 28801
spec 5259 542 6682
spec 28802 394 28803
spec 28768 591 28804
spec 250 142 6682
mp 28735 28805 28806
mp 28681 28807 6682
spec 28731 1 28808
mp 28518 28809 6682
subst 1114 1 0 28810 6841
subst 20686 0 1 28811 22332
subst 28556 17 5 28708 28812
+ 5712 394
s 28814
= 28815 0
imp 28816 796
= 64 5272
imp 28818 89
imp 2992 28819
imp 28820 89
imp 28821 89
all 28822
imp 28823 89
imp 28816 89
imp 28825 2929
imp 2922 28826
imp 28827 89
imp 28824 28828
imp 28829 89
imp 28830 89
imp 28817 28831
imp 28832 89
imp 28833 89
imp 2978 28834
imp 28835 89
imp 28836 89
all 28837
imp 28838 89
imp 2469 28839
imp 28840 8779
imp 28841 89
= 184 28618
imp 28843 89
all 28844
imp 28845 89
imp 28846 3104
all 28847
all 28848
s 28453
* 28850 5
s 28851
= 695 28852
imp 28853 89
all 28854
imp 28855 89
* 1 28852
+ 28857 127
= 17 28858
imp 28859 89
all 28860
imp 28861 89
imp 28862 89
imp 28856 28863
imp 28864 89
imp 28865 89
imp 28849 28866
imp 28867 89
imp 28868 89
imp 1367 28869
imp 28870 89
imp 28871 89
all 28872
imp 28873 89
imp 28874 89
all 28875
imp 28876 89
imp 28877 23513
imp 28878 89
imp 28879 89
all 28880
imp 28881 89
s 28562
= 184 28883
imp 28884 89
all 28885
imp 28886 89
imp 28887 3104
all 28888
all 28889
s 28570
* 28891 5
s 28892
= 695 28893
imp 28894 89
all 28895
imp 28896 89
* 1 28893
+ 28898 127
= 17 28899
imp 28900 89
all 28901
imp 28902 89
imp 28903 89
imp 28897 28904
imp 28905 89
imp 28906 89
imp 28890 28907
imp 28908 89
imp 28909 89
imp 1367 28910
imp 28911 89
imp 28912 89
all 28913
imp 28914 89
imp 28915 89
all 28916
imp 28917 89
imp 28918 23592
imp 28919 89
imp 28920 89
all 28921
imp 28922 89
= 5272 0
imp 28924 796
= 64 28410
imp 28926 89
imp 7755 28927
imp 28928 89
imp 28929 89
all 28930
imp 28931 89
imp 28924 89
imp 28933 4131
imp 4124 28934
imp 28935 89
imp 28932 28936
imp 28937 89
imp 28938 89
imp 28925 28939
imp 28940 89
imp 28941 89
imp 7741 28942
imp 28943 89
imp 28944 89
all 28945
imp 28946 89
imp 4045 28947
imp 28948 24607
imp 28949 89
imp 28950 24610
imp 28923 28951
imp 28602 28952
imp 28645 14414
imp 28954 89
imp 28955 89
all 28956
imp 28957 89
s 28610
= 184 28959
imp 28960 89
all 28961
imp 28962 89
imp 28963 3104
all 28964
all 28965
s 28618
* 28967 5
s 28968
= 695 28969
imp 28970 89
all 28971
imp 28972 89
* 1 28969
+ 28974 127
= 17 28975
imp 28976 89
all 28977
imp 28978 89
imp 28979 89
imp 28973 28980
imp 28981 89
imp 28982 89
imp 28966 28983
imp 28984 89
imp 28985 89
imp 1367 28986
imp 28987 89
imp 28988 89
all 28989
imp 28990 89
imp 28991 89
all 28992
imp 28993 89
imp 28994 14498
imp 28995 89
imp 28996 89
all 28997
imp 28998 89
= 28410 0
imp 29000 796
= 64 28453
imp 29002 89
imp 7854 29003
imp 29004 89
imp 29005 89
all 29006
imp 29007 89
imp 29000 89
imp 29009 6313
imp 6307 29010
imp 29011 89
imp 29008 29012
imp 29013 89
imp 29014 89
imp 29001 29015
imp 29016 89
imp 29017 89
imp 7840 29018
imp 29019 89
imp 29020 89
all 29021
imp 29022 89
imp 6248 29023
imp 29024 24685
imp 29025 89
imp 29026 24688
imp 28999 29027
imp 28958 29028
all 29029
+ 25245 2881
= 184 29031
imp 29032 89
all 29033
imp 29034 89
imp 29035 3104
all 29036
all 29037
* 28883 5
s 29039
= 695 29040
imp 29041 89
all 29042
imp 29043 89
* 1 29040
+ 29045 127
= 17 29046
imp 29047 89
all 29048
imp 29049 89
imp 29050 89
imp 29044 29051
imp 29052 89
imp 29053 89
imp 29038 29054
imp 29055 89
imp 29056 89
imp 1367 29057
imp 29058 89
imp 29059 89
all 29060
imp 29061 89
imp 29062 89
all 29063
imp 29064 89
imp 29065 14629
imp 29066 89
imp 29067 89
all 29068
imp 29069 89
s 29031
= 184 29071
imp 29072 89
all 29073
imp 29074 89
imp 29075 3104
all 29076
all 29077
s 28883
* 29079 5
s 29080
= 695 29081
imp 29082 89
all 29083
imp 29084 89
* 1 29081
+ 29086 127
= 17 29087
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
imp 29085 29092
imp 29093 89
imp 29094 89
imp 29078 29095
imp 29096 89
imp 29097 89
imp 1367 29098
imp 29099 89
imp 29100 89
all 29101
imp 29102 89
imp 29103 89
all 29104
imp 29105 89
imp 29106 14671
imp 29107 89
imp 29108 89
all 29109
imp 29110 89
= 28453 0
imp 29112 796
= 64 28570
imp 29114 89
imp 7951 29115
imp 29116 89
imp 29117 89
all 29118
imp 29119 89
imp 29112 89
imp 29121 7966
imp 7960 29122
imp 29123 89
imp 29120 29124
imp 29125 89
imp 29126 89
imp 29113 29127
imp 29128 89
imp 29129 89
imp 7921 29130
imp 29131 89
imp 29132 89
all 29133
imp 29134 89
imp 7894 29135
imp 29136 24764
imp 29137 89
imp 29138 5214
imp 29111 29139
imp 29070 29140
all 29141
all 29142
+ 25688 3287
= 184 29144
imp 29145 89
all 29146
imp 29147 89
imp 29148 3104
all 29149
all 29150
* 28959 5
s 29152
= 695 29153
imp 29154 89
all 29155
imp 29156 89
* 1 29153
+ 29158 127
= 17 29159
imp 29160 89
all 29161
imp 29162 89
imp 29163 89
imp 29157 29164
imp 29165 89
imp 29166 89
imp 29151 29167
imp 29168 89
imp 29169 89
imp 1367 29170
imp 29171 89
imp 29172 89
all 29173
imp 29174 89
imp 29175 89
all 29176
imp 29177 89
imp 29178 5116
imp 29179 89
imp 29180 89
all 29181
imp 29182 89
s 29144
= 184 29184
imp 29185 89
all 29186
imp 29187 89
imp 29188 3104
all 29189
all 29190
s 28959
* 29192 5
s 29193
= 695 29194
imp 29195 89
all 29196
imp 29197 89
* 1 29194
+ 29199 127
= 17 29200
imp 29201 89
all 29202
imp 29203 89
imp 29204 89
imp 29198 29205
imp 29206 89
imp 29207 89
imp 29191 29208
imp 29209 89
imp 29210 89
imp 1367 29211
imp 29212 89
imp 29213 89
all 29214
imp 29215 89
imp 29216 89
all 29217
imp 29218 89
imp 29219 5179
imp 29220 89
imp 29221 89
all 29222
imp 29223 89
= 28570 0
imp 29225 796
= 64 28618
imp 29227 89
imp 1908 29228
imp 29229 89
imp 29230 89
all 29231
imp 29232 89
imp 29225 89
imp 29234 1915
imp 1877 29235
imp 29236 89
imp 29233 29237
imp 29238 89
imp 29239 89
imp 29226 29240
imp 29241 89
imp 29242 89
imp 2054 29243
imp 29244 89
imp 29245 89
all 29246
imp 29247 89
imp 4997 29248
imp 29249 5211
imp 29250 89
imp 29251 5214
imp 29224 29252
imp 29183 29253
all 29254
all 29255
all 29256
+ 2615 142
spec 5221 29258 6682
spec 29257 542 29259
spec 29143 5 29260
spec 29030 127 29261
spec 28953 1 29262
mp 28561 29263 6682
+ 2615 591
s 29258
= 28491 1
* 394 542
+ 142 29268
+ 51 29269
= 1 28815
= 28815 1
+ 29269 51
* 542 549
+ 394 29274
+ 29275 51
= 29276 1
+ 51 29268
+ 142 29278
spec 17794 29268 17800
+ 29268 51
+ 142 29281
+ 29274 51
+ 394 29283
= 29284 1971
+ 29274 1
+ 1 29274
= 29286 29287
spec 15 29268 6682
spec 29288 51 29289
refl 29282
law 29291
subst 29285 29281 29278 29290 29292
+ 29275 1
+ 394 29286
= 29294 29295
+ 19853 1
= 29297 17795
all 29298
spec 23 142 6682
spec 29299 29268 29300
spec 29296 51 29301
subst 29277 29282 29279 29293 29302
subst 29277 29279 29270 29280 29303
s 29269
= 1 29276
+ 29269 0
s 29307
+ 29275 0
s 29309
= 29310 208
add0 29269
law 29312
refl 29308
law 29314
subst 29311 29307 29269 29313 29315
addS 29269 0
law 29317
subst 29277 29308 29305 29316 29318
refl 29273
law 29320
subst 29306 29273 29305 29319 29321
= 28815 208
= 28814 1
+ 29268 142
spec 29288 142 29289
= 28814 17185
spec 22073 394 22074
refl 29258
law 29329
subst 29327 2615 29268 29328 29330
subst 29324 29325 29269 29326 29331
refl 29266
law 29333
subst 29323 29258 29269 29332 29334
subst 29272 29305 29273 29322 29335
subst 29272 29273 29270 29304 29336
subst 29271 29266 29270 29337 29334
+ 29268 17947
+ 29274 21668
= 29340 1
+ 51 29325
+ 29274 394
+ 51 29343
= 29344 246
refl 29342
law 29346
subst 29345 29325 29269 29326 29347
+ 29274 246
+ 51 29286
= 29349 29350
* 549 720
+ 29352 8
+ 29352 1
+ 5 29354
= 29353 29355
all 29356
spec 34 29268 6682
spec 29357 51 29358
spec 29351 142 29359
subst 29341 29342 29270 29348 29360
+ 29268 591
+ 29274 593
= 29363 29286
refl 29362
law 29365
subst 29364 591 17947 21746 29366
+ 1 593
= 28491 29368
refl 29265
law 29370
subst 29369 2615 29268 29328 29371
subst 29267 29362 29339 29367 29372
subst 29267 29339 29270 29361 29373
subst 29267 29270 29266 29338 29374
subst 23877 29265 29266 29375 6682
mp 28882 29264 29376
subst 23173 29265 29266 29375 6682
mp 28842 29377 29378
subst 9473 8 17 28813 29379
mp 28555 6682 29380
intro 29381
gen 29382
mp 28520 28554 29383
intro 29384
dne 29385
mp 37 6682 29386
intro 29387
gen 29388
mp 28444 28490 29389
intro 29390
dne 29391
intro 29392
intro 29393
gen 29394
gen 29395
intro 29396
intro 29397
gen 29398
mp 28275 28400 29399
gen 29400
gen 29401
mp 5395 28221 29402
intro 29403
= 268 475
imp 29405 89
all 29406
imp 29407 89
imp 29408 89
= 59 1002
imp 29410 89
all 29411
imp 29412 89
imp 29413 89
= 5228 0
imp 29415 796
= 64 29258
imp 29417 89
imp 1718 29418
imp 29419 89
imp 29420 89
all 29421
imp 29422 89
imp 29415 89
imp 29424 2199
imp 2051 29425
imp 29426 89
imp 29423 29427
imp 29428 89
imp 29429 89
imp 29416 29430
imp 29431 89
imp 29432 89
imp 2188 29433
imp 29434 89
imp 29435 89
all 29436
imp 29437 89
imp 1321 29438
imp 29439 4634
imp 29440 89
imp 29441 206
all 29442
imp 29414 29443
spec 5224 762 6682
spec 29444 17 29445
imp 665 201
imp 1060 29447
spec 14747 17 14748
spec 29448 1 29449
mp 453 29450 6682
imp 207 665
imp 1593 29452
spec 1142 17 6682
spec 29453 1 29454
= 268 378
imp 29456 89
all 29457
imp 29458 89
= 907 1001
imp 29460 89
all 29461
imp 29462 89
+ 1001 5
= 907 29464
imp 29465 89
all 29466
imp 29467 89
imp 29468 1593
imp 29463 29469
= 874 18
imp 29471 89
all 29472
imp 29473 89
imp 29474 1914
imp 2017 29475
all 29476
spec 849 17 6682
spec 29477 69 29478
spec 29470 1 29479
= 69 69
spec 29457 5 6682
refl 69
law 29483
mp 29481 29482 29484
intro 29485
mp 29459 29480 29486
mp 29408 29487 6682
mp 845 29455 29488
mp 259 6718 6682
mp 6714 29490 6842
intro 29491
mp 207 29489 29492
mp 136 29451 29493
mp 195 14738 29494
intro 29495
mp 29409 29446 29496
intro 29497
intro 29498
gen 29499
gen 29500
gen 29501
mp 5260 29404 29502
intro 29503
mp 4635 6682 18887
intro 29505
dne 29506
mp 4632 29507 6682
mp 206 6682 29508
intro 29509
imp 3077 206
imp 2837 89
imp 2073 206
all 29513
imp 2199 29514
spec 3890 5 6682
spec 29515 17 29516
mp 29512 29517 6682
spec 29511 1 29518
mp 4631 6682 6682
intro 29520
intro 29521
mp 4635 6682 29522
intro 29523
dne 29524
mp 1321 29525 6682
mp 4630 29519 29526
mp 206 6682 29527
intro 29528
mp 4632 29510 29529
intro 29530
dne 29531
intro 29532
gen 29533
intro 29534
gen 29535
gen 29536
mp 5225 29504 29537
intro 29538
= 17 150
imp 24535 5653
imp 29541 89
imp 29542 89
all 29543
= 127 148
= 1 3367
spec 17786 17 17787
refl 148
law 29548
subst 29546 148 17094 29547 29549
imp 2476 2470
imp 776 2470
imp 3372 2495
all 29553
all 29554
imp 29555 6287
imp 29556 89
imp 29557 89
imp 1367 29558
imp 29559 89
imp 29560 89
all 29561
imp 29562 89
imp 29563 89
all 29564
imp 29565 89
imp 29566 1579
imp 29567 89
imp 29568 89
all 29569
imp 29570 89
imp 1589 2559
imp 2458 29572
imp 29573 89
imp 29571 29574
imp 29575 89
imp 29576 89
imp 29552 29577
imp 29578 89
imp 29579 89
imp 29551 29580
imp 29581 89
imp 29582 89
all 29583
imp 29584 89
imp 4420 29585
imp 4669 2226
imp 29587 89
imp 29586 29588
imp 29589 89
imp 24285 1054
imp 2509 24288
imp 29592 89
imp 29593 89
all 29594
imp 29595 89
imp 24294 2559
imp 2458 29597
imp 29598 89
imp 29596 29599
imp 29600 89
imp 29601 89
imp 29591 29602
imp 29603 89
imp 29604 89
imp 2477 29605
imp 29606 89
imp 29607 89
all 29608
imp 29609 89
imp 4420 29610
imp 29611 4671
imp 29612 89
* 1923 17
= 29614 0
imp 29615 2226
* 3411 127
= 64 29617
imp 29618 89
imp 5631 29619
imp 29620 89
imp 29621 89
all 29622
imp 29623 89
imp 29615 89
imp 29625 2559
imp 2458 29626
imp 29627 89
imp 29624 29628
imp 29629 89
imp 29630 89
imp 29616 29631
imp 29632 89
imp 29633 89
imp 5617 29634
imp 29635 89
imp 29636 89
all 29637
imp 29638 89
imp 4420 29639
imp 29640 5650
imp 29641 89
= 29617 0
imp 29643 2470
* 3376 142
= 64 29645
imp 29646 89
imp 28101 29647
imp 29648 89
imp 29649 89
all 29650
imp 29651 89
imp 29643 89
imp 29653 2929
imp 2922 29654
imp 29655 89
imp 29652 29656
imp 29657 89
imp 29658 89
imp 29644 29659
imp 29660 89
imp 29661 89
imp 28090 29662
imp 29663 89
imp 29664 89
all 29665
imp 29666 89
imp 2469 29667
imp 8488 2226
imp 29669 89
imp 29668 29670
imp 29671 89
imp 24659 2226
imp 19506 24662
imp 29674 89
imp 29675 89
all 29676
imp 29677 89
imp 24668 2929
imp 2922 29679
imp 29680 89
imp 29678 29681
imp 29682 89
imp 29683 89
imp 29673 29684
imp 29685 89
imp 29686 89
imp 19491 29687
imp 29688 89
imp 29689 89
all 29690
imp 29691 89
imp 2469 29692
imp 8488 1054
imp 29694 89
imp 29693 29695
imp 29696 89
imp 2469 4475
imp 29698 8779
imp 29699 89
= 142 128
imp 29700 29701
imp 29697 29702
imp 29672 29703
= 29645 0
imp 29705 2879
* 5122 394
= 64 29707
imp 29708 89
imp 20234 29709
imp 29710 89
imp 29711 89
all 29712
imp 29713 89
imp 29705 89
imp 29715 4131
imp 4124 29716
imp 29717 89
imp 29714 29718
imp 29719 89
imp 29720 89
imp 29706 29721
imp 29722 89
imp 29723 89
imp 25009 29724
imp 29725 89
imp 29726 89
all 29727
imp 29728 89
imp 4045 29729
imp 29730 25028
imp 29731 89
imp 24738 776
imp 4194 24741
imp 29734 89
imp 29735 89
all 29736
imp 29737 89
imp 24747 4131
imp 4124 29739
imp 29740 89
imp 29738 29741
imp 29742 89
imp 29743 89
imp 29733 29744
imp 29745 89
imp 29746 89
imp 4180 29747
imp 29748 89
imp 29749 89
all 29750
imp 29751 89
imp 4045 29752
imp 29753 8613
imp 29754 89
imp 7755 2305
imp 29756 89
imp 29757 89
all 29758
imp 29759 89
imp 2270 4131
imp 4124 29761
imp 29762 89
imp 29760 29763
imp 29764 89
imp 29765 89
imp 2289 29766
imp 29767 89
imp 29768 89
imp 7741 29769
imp 29770 89
imp 29771 89
all 29772
imp 29773 89
imp 4045 29774
imp 29775 24607
imp 29776 89
imp 29777 11125
imp 29755 29778
imp 29732 29779
all 29780
= 29707 0
imp 29782 1054
* 4753 542
= 64 29784
imp 29785 89
imp 6407 29786
imp 29787 89
imp 29788 89
all 29789
imp 29790 89
imp 29782 89
imp 29792 6313
imp 6307 29793
imp 29794 89
imp 29791 29795
imp 29796 89
imp 29797 89
imp 29783 29798
imp 29799 89
imp 29800 89
imp 6393 29801
imp 29802 89
imp 29803 89
all 29804
imp 29805 89
imp 6248 29806
imp 29807 6426
imp 29808 89
imp 24817 776
imp 8668 24820
imp 29811 89
imp 29812 89
all 29813
imp 29814 89
imp 24826 6313
imp 6307 29816
imp 29817 89
imp 29815 29818
imp 29819 89
imp 29820 89
imp 29810 29821
imp 29822 89
imp 29823 89
imp 8654 29824
imp 29825 89
imp 29826 89
all 29827
imp 29828 89
imp 6248 29829
imp 29830 8687
imp 29831 89
imp 6248 27054
imp 29833 24685
imp 29834 89
imp 29835 2727
imp 29832 29836
imp 29809 29837
all 29838
all 29839
* 4753 142
= 29841 0
imp 29842 1054
* 3295 394
= 64 29844
imp 29845 89
imp 14476 29846
imp 29847 89
imp 29848 89
all 29849
imp 29850 89
imp 29842 89
imp 29852 7966
imp 7960 29853
imp 29854 89
imp 29851 29855
imp 29856 89
imp 29857 89
imp 29843 29858
imp 29859 89
imp 29860 89
imp 14462 29861
imp 29862 89
imp 29863 89
all 29864
imp 29865 89
imp 7894 29866
imp 29867 14495
imp 29868 89
= 4753 0
imp 29870 776
= 64 3295
imp 29872 89
imp 19234 29873
imp 29874 89
imp 29875 89
all 29876
imp 29877 89
imp 29870 89
imp 29879 7966
imp 7960 29880
imp 29881 89
imp 29878 29882
imp 29883 89
imp 29884 89
imp 29871 29885
imp 29886 89
imp 29887 89
imp 19220 29888
imp 29889 89
imp 29890 89
all 29891
imp 29892 89
imp 7894 29893
imp 29894 23348
imp 29895 89
imp 7951 2305
imp 29897 89
imp 29898 89
all 29899
imp 29900 89
imp 2270 7966
imp 7960 29902
imp 29903 89
imp 29901 29904
imp 29905 89
imp 29906 89
imp 2289 29907
imp 29908 89
imp 29909 89
imp 7921 29910
imp 29911 89
imp 29912 89
all 29913
imp 29914 89
imp 7894 29915
imp 29916 24764
imp 29917 89
imp 29918 2727
imp 29896 29919
imp 29869 29920
all 29921
all 29922
all 29923
imp 207 29924
imp 24294 29925
imp 14649 2654
imp 29927 89
imp 29928 89
all 29929
imp 29930 89
imp 2623 9056
imp 9050 29932
imp 29933 89
imp 29931 29934
imp 29935 89
imp 29936 89
imp 2652 29937
imp 29938 89
imp 29939 89
imp 14635 29940
imp 29941 89
imp 29942 89
all 29943
imp 29944 89
imp 9005 29945
imp 29946 14668
imp 29947 89
imp 19690 2676
imp 29949 89
imp 29950 89
all 29951
imp 29952 89
imp 2471 9056
imp 9050 29954
imp 29955 89
imp 29953 29956
imp 29957 89
imp 29958 89
imp 2674 29959
imp 29960 89
imp 29961 89
imp 19676 29962
imp 29963 89
imp 29964 89
all 29965
imp 29966 89
imp 9005 29967
imp 29968 23420
imp 29969 89
imp 9076 2727
imp 29970 29971
imp 29948 29972
all 29973
all 29974
all 29975
imp 207 29976
imp 1135 29977
all 29978
spec 4693 394 6682
spec 29979 1480 29980
spec 29926 5 29981
mp 24265 29982 26018
= 0 5
spec 6716 5 6717
imp 6237 259
spec 3220 542 6682
spec 29986 5 29987
mp 6753 29988 6682
mp 255 29985 29989
subst 797 5 0 6682 8006
mp 29984 29990 29991
intro 29992
mp 1135 29983 29993
spec 29840 127 29994
spec 29781 17 29995
spec 29704 142 29996
imp 28101 4913
imp 29998 89
imp 29999 89
all 30000
imp 30001 89
imp 30002 8874
imp 30003 89
imp 30004 89
imp 6255 30005
imp 30006 89
imp 30007 89
imp 28090 30008
imp 30009 89
imp 30010 89
all 30011
imp 30012 89
imp 2469 30013
imp 30014 29670
imp 30015 89
s 29645
+ 30017 1
= 30018 24510
imp 30019 89
all 30020
imp 30021 89
+ 24515 29645
= 17 30023
imp 30024 89
all 30025
imp 30026 89
imp 30027 89
imp 30022 30028
imp 30029 89
imp 30030 89
imp 24507 30031
imp 30032 89
imp 30033 89
imp 1367 30034
imp 30035 89
imp 30036 89
all 30037
imp 30038 89
imp 30039 89
all 30040
imp 30041 89
= 592 24555
imp 30043 89
all 30044
imp 30045 89
+ 24560 142
= 17 30047
imp 30048 89
all 30049
imp 30050 89
imp 30051 89
imp 30046 30052
imp 30053 89
imp 30054 89
imp 24552 30055
imp 30056 89
imp 30057 89
imp 1367 30058
imp 30059 89
imp 30060 89
all 30061
imp 30062 89
imp 30063 89
all 30064
imp 30065 89
imp 24580 119
imp 30066 30067
= 592 24628
imp 30069 89
all 30070
imp 30071 89
+ 24633 142
= 17 30073
imp 30074 89
all 30075
imp 30076 89
imp 30077 89
imp 30072 30078
imp 30079 89
imp 30080 89
imp 24625 30081
imp 30082 89
imp 30083 89
imp 1367 30084
imp 30085 89
imp 30086 89
all 30087
imp 30088 89
imp 30089 89
all 30090
imp 30091 89
imp 24653 119
imp 30092 30093
all 30094
spec 3236 1480 6682
spec 30095 1 30096
spec 30068 1829 30097
mp 24535 30098 6682
* 5122 127
s 30100
+ 30101 1
= 30102 24555
imp 30103 89
all 30104
imp 30105 89
+ 24560 30100
= 17 30107
imp 30108 89
all 30109
imp 30110 89
imp 30111 89
imp 30106 30112
imp 30113 89
imp 30114 89
imp 24552 30115
imp 30116 89
imp 30117 89
imp 1367 30118
imp 30119 89
imp 30120 89
all 30121
imp 30122 89
imp 30123 89
all 30124
imp 30125 89
imp 6237 30126
spec 3164 542 6682
spec 30127 5 30128
mp 6753 30129 6682
mp 30042 30099 30130
subst 30016 1 1829 30131 6682
mp 29642 29997 30132
mp 29613 30133 6682
mp 29590 30134 6682
subst 9473 17094 148 29550 30135
intro 30136
mp 5652 6682 6682
intro 30138
intro 30139
mp 29541 6682 30140
intro 30141
dne 30142
mp 5652 30137 30143
intro 30144
mp 24535 6682 6682
intro 30146
intro 30147
mp 29541 6682 30148
intro 30149
dne 30150
mp 24535 30145 30151
intro 30152
mp 29542 30153 6682
mp 29545 6682 30154
intro 30155
gen 30156
mp 29544 6682 30157
intro 30158
dne 30159
intro 30160
mp 5115 6682 6682
intro 30162
intro 30163
mp 5117 6682 30164
intro 30165
dne 30166
mp 5115 30161 30167
intro 30168
mp 5074 6682 6682
intro 30170
intro 30171
mp 5117 6682 30172
intro 30173
dne 30174
mp 5074 30169 30175
intro 30176
mp 5118 30177 6682
mp 29540 6682 30178
intro 30179
gen 30180
mp 5120 6682 30181
intro 30182
dne 30183
intro 30184
intro 30185
intro 30186
gen 30187
gen 30188
gen 30189
gen 30190
gen 30191
mp 5222 29539 30192
intro 30193
imp 5074 5179
imp 30195 89
imp 30196 89
all 30197
imp 2710 1579
imp 30199 89
imp 30200 89
all 30201
imp 30202 89
imp 30203 29574
imp 30204 89
imp 30205 89
imp 965 30206
imp 30207 89
imp 30208 89
imp 2696 30209
imp 30210 89
imp 30211 89
all 30212
imp 30213 89
imp 4420 30214
imp 30215 4681
imp 30216 89
imp 30217 9473
imp 29590 30218
imp 29700 119
imp 8492 30220
all 30221
spec 4978 1 6682
spec 4977 142 30223
spec 30222 127 30224
spec 30219 17 30225
imp 29566 4913
imp 30227 89
imp 30228 89
all 30229
imp 30230 89
imp 30231 5307
imp 30232 89
imp 30233 89
imp 6255 30234
imp 30235 89
imp 30236 89
imp 29551 30237
imp 30238 89
imp 30239 89
all 30240
imp 30241 89
imp 4420 30242
imp 30243 29588
imp 30244 89
imp 6350 1017
imp 3403 30246
imp 6237 119
imp 6540 30248
all 30249
spec 3236 394 6682
spec 30250 5 30251
spec 30247 1 30252
mp 3438 30253 6682
mp 5074 30254 6682
subst 30245 5 1 30255 6682
mp 5115 30226 30256
mp 5178 30257 6682
intro 30258
mp 5178 6682 6682
intro 30260
intro 30261
mp 30195 6682 30262
intro 30263
dne 30264
mp 5178 30259 30265
intro 30266
mp 30195 6682 30172
intro 30268
dne 30269
mp 5074 30267 30270
intro 30271
mp 30196 30272 6682
mp 28555 6682 30273
intro 30274
gen 30275
mp 30198 6682 30276
intro 30277
dne 30278
intro 30279
mp 5024 6682 6682
intro 30281
intro 30282
mp 5026 6682 30283
intro 30284
dne 30285
mp 5024 30280 30286
intro 30287
mp 4990 6682 6682
intro 30289
intro 30290
mp 5026 6682 30291
intro 30292
dne 30293
mp 4990 30288 30294
intro 30295
mp 5027 30296 6682
mp 37 6682 30297
intro 30298
gen 30299
mp 5029 6682 30300
intro 30301
dne 30302
intro 30303
intro 30304
gen 30305
gen 30306
gen 30307
gen 30308
mp 5063 30194 30309
intro 30310
mp 4970 6682 6682
intro 30312
intro 30313
mp 4972 6682 30314
intro 30315
dne 30316
mp 4934 30317 6682
subst 1114 1 0 30318 6841
mp 4935 6682 6682
intro 30320
intro 30321
mp 4967 6682 30322
intro 30323
dne 30324
mp 4934 30325 6682
subst 1017 0 1 30319 30326
mp 119 6682 30327
intro 30328
imp 1908 2676
imp 30330 89
imp 30331 89
all 30332
imp 30333 89
imp 30334 8015
imp 30335 89
imp 30336 89
imp 5516 30337
imp 30338 89
imp 30339 89
imp 2054 30340
imp 30341 89
imp 30342 89
all 30343
imp 30344 89
imp 30345 1017
imp 8026 30346
imp 2783 2913
imp 30348 89
imp 30349 89
all 30350
imp 30351 89
imp 30352 8204
imp 30353 89
imp 30354 89
imp 5851 30355
imp 30356 89
imp 30357 89
imp 2769 30358
imp 30359 89
imp 30360 89
all 30361
imp 30362 89
imp 2303 2913
imp 30364 89
imp 30365 89
all 30366
imp 30367 89
imp 30368 8204
imp 30369 89
imp 30370 89
imp 5869 30371
imp 30372 89
imp 30373 89
imp 2288 30374
imp 30375 89
imp 30376 89
all 30377
imp 30378 89
imp 30379 119
imp 30363 30380
all 30381
imp 2710 2110
imp 30383 89
imp 30384 89
all 30385
imp 30386 89
imp 30387 6578
imp 30388 89
imp 30389 89
imp 2108 30390
imp 30391 89
imp 30392 89
imp 2696 30393
imp 30394 89
imp 30395 89
all 30396
imp 30397 89
imp 30398 119
imp 6589 30399
all 30400
all 30401
spec 2760 17 6682
spec 30402 127 30403
spec 30382 5 30404
spec 30347 1 30405
mp 4966 6682 6682
intro 30407
intro 30408
mp 4967 6682 30409
intro 30410
dne 30411
mp 2091 30412 6682
mp 4965 30406 30413
mp 4969 6682 6682
intro 30415
intro 30416
mp 4972 6682 30417
intro 30418
dne 30419
mp 2091 30420 6682
mp 3077 30414 30421
mp 119 6682 30422
intro 30423
mp 4934 30329 30424
intro 30425
dne 30426
intro 30427
intro 30428
gen 30429
gen 30430
gen 30431
gen 30432
mp 4979 30311 30433
intro 30434
imp 3207 89
all 30436
spec 3168 5 6682
imp 5057 89
all 30439
imp 30440 89
imp 2091 1608
imp 30442 4971
imp 30443 89
imp 30444 89
all 30445
spec 4666 1 6682
spec 4665 5 30447
imp 5074 5767
imp 30449 89
imp 30450 89
all 30451
imp 30452 89
imp 30453 89
all 30454
imp 30455 89
spec 30454 1 6682
imp 3641 30445
imp 30458 89
spec 5055 5 6682
mp 3641 6682 6682
mp 30444 30461 6682
intro 30462
mp 30459 30460 30463
intro 30464
mp 5057 30457 30465
intro 30466
mp 30456 6682 30467
intro 30468
gen 30469
mp 30446 30448 30470
intro 30471
dne 30472
mp 30441 6682 30473
intro 30474
gen 30475
mp 30437 30438 30476
intro 30477
dne 30478
gen 30479
gen 30480
mp 4949 30435 30481
intro 30482
* 1001 17
= 30484 1
* 69 127
* 378 142
= 30487 1
* 3855 127
= 17679 5845
+ 2586 1
= 30491 542
imp 30492 89
all 30493
imp 30494 89
imp 30495 2226
= 2220 2585
imp 30497 89
all 30498
imp 30499 89
= 3248 4862
= 184 16762
imp 30502 89
all 30503
imp 30504 89
imp 30505 3104
all 30506
all 30507
* 16715 5
s 30509
= 3258 30510
imp 30511 89
all 30512
imp 30513 89
* 1 30510
+ 30515 394
= 17 30516
imp 30517 89
all 30518
imp 30519 89
imp 30520 89
imp 30514 30521
imp 30522 89
imp 30523 89
imp 30508 30524
imp 30525 89
imp 30526 89
imp 1367 30527
imp 30528 89
imp 30529 89
all 30530
imp 30531 89
imp 30532 89
all 30533
imp 30534 89
imp 30535 3345
imp 30536 89
imp 30537 89
imp 30501 30538
imp 30539 89
imp 30540 89
all 30541
imp 30542 89
imp 30543 89
all 30544
imp 30545 89
imp 30546 89
all 30547
imp 30548 89
imp 30549 89
all 30550
imp 30551 89
imp 30500 30552
imp 30553 89
imp 30496 30554
imp 30555 89
= 15085 4695
+ 2228 1878
= 184 30558
imp 30559 89
all 30560
imp 30561 89
imp 30562 3104
all 30563
all 30564
* 15859 5
s 30566
= 592 30567
imp 30568 89
all 30569
imp 30570 89
* 1 30567
+ 30572 142
= 17 30573
imp 30574 89
all 30575
imp 30576 89
imp 30577 89
imp 30571 30578
imp 30579 89
imp 30580 89
imp 30565 30581
imp 30582 89
imp 30583 89
imp 1367 30584
imp 30585 89
imp 30586 89
all 30587
imp 30588 89
imp 30589 89
all 30590
imp 30591 89
* 70 142
= 30593 5
imp 6350 30594
imp 4834 30595
imp 30592 30596
imp 30557 30597
imp 30556 30598
+ 4871 1
= 30600 549
imp 30601 89
all 30602
imp 30603 89
imp 30604 2470
= 2472 4870
imp 30606 89
all 30607
imp 30608 89
= 8105 30558
= 184 16819
imp 30611 89
all 30612
imp 30613 89
imp 30614 3104
all 30615
all 30616
* 16720 5
s 30618
= 3258 30619
imp 30620 89
all 30621
imp 30622 89
* 1 30619
+ 30624 394
= 17 30625
imp 30626 89
all 30627
imp 30628 89
imp 30629 89
imp 30623 30630
imp 30631 89
imp 30632 89
imp 30617 30633
imp 30634 89
imp 30635 89
imp 1367 30636
imp 30637 89
imp 30638 89
all 30639
imp 30640 89
imp 30641 89
all 30642
imp 30643 89
imp 30644 8174
imp 30645 89
imp 30646 89
imp 30610 30647
imp 30648 89
imp 30649 89
all 30650
imp 30651 89
imp 30652 89
all 30653
imp 30654 89
imp 30655 89
all 30656
imp 30657 89
imp 30658 89
all 30659
imp 30660 89
imp 30609 30661
imp 30662 89
imp 30605 30663
imp 30664 89
= 15052 2585
= 184 4717
imp 30667 89
all 30668
imp 30669 89
imp 30670 3104
all 30671
all 30672
s 4862
* 30674 5
s 30675
= 3258 30676
imp 30677 89
all 30678
imp 30679 89
* 1 30676
+ 30681 394
= 17 30682
imp 30683 89
all 30684
imp 30685 89
imp 30686 89
imp 30680 30687
imp 30688 89
imp 30689 89
imp 30673 30690
imp 30691 89
imp 30692 89
imp 1367 30693
imp 30694 89
imp 30695 89
all 30696
imp 30697 89
imp 30698 89
all 30699
imp 30700 89
* 59 394
= 30702 17
imp 6237 30703
imp 6753 30704
imp 30701 30705
imp 30666 30706
imp 30665 30707
all 30708
+ 15859 1
= 30710 720
imp 30711 89
all 30712
imp 30713 89
imp 30714 2879
= 2873 2577
imp 30716 89
all 30717
imp 30718 89
= 8245 4717
+ 7697 7591
= 184 30721
imp 30722 89
all 30723
imp 30724 89
imp 30725 3104
all 30726
all 30727
* 16763 5
s 30729
= 3258 30730
imp 30731 89
all 30732
imp 30733 89
* 1 30730
+ 30735 394
= 17 30736
imp 30737 89
all 30738
imp 30739 89
imp 30740 89
imp 30734 30741
imp 30742 89
imp 30743 89
imp 30728 30744
imp 30745 89
imp 30746 89
imp 1367 30747
imp 30748 89
imp 30749 89
all 30750
imp 30751 89
imp 30752 89
all 30753
imp 30754 89
imp 30755 8314
imp 30756 89
imp 30757 89
imp 30720 30758
imp 30759 89
imp 30760 89
all 30761
imp 30762 89
imp 30763 89
all 30764
imp 30765 89
imp 30766 89
all 30767
imp 30768 89
imp 30769 89
all 30770
imp 30771 89
imp 30719 30772
imp 30773 89
imp 30715 30774
imp 30775 89
= 15062 4870
= 184 16714
imp 30778 89
all 30779
imp 30780 89
imp 30781 3104
all 30782
all 30783
s 30558
* 30785 5
s 30786
= 3258 30787
imp 30788 89
all 30789
imp 30790 89
* 1 30787
+ 30792 394
= 17 30793
imp 30794 89
all 30795
imp 30796 89
imp 30797 89
imp 30791 30798
imp 30799 89
imp 30800 89
imp 30784 30801
imp 30802 89
imp 30803 89
imp 1367 30804
imp 30805 89
imp 30806 89
all 30807
imp 30808 89
imp 30809 89
all 30810
imp 30811 89
imp 10860 6542
imp 6540 30813
imp 30812 30814
imp 30777 30815
imp 30776 30816
all 30817
all 30818
+ 30674 1
= 30820 1414
imp 30821 89
all 30822
imp 30823 89
imp 30824 4069
= 4063 4862
imp 30826 89
all 30827
imp 30828 89
= 8385 16714
+ 7798 7697
= 184 30831
imp 30832 89
all 30833
imp 30834 89
imp 30835 3104
all 30836
all 30837
* 16820 5
s 30839
= 3258 30840
imp 30841 89
all 30842
imp 30843 89
* 1 30840
+ 30845 394
= 17 30846
imp 30847 89
all 30848
imp 30849 89
imp 30850 89
imp 30844 30851
imp 30852 89
imp 30853 89
imp 30838 30854
imp 30855 89
imp 30856 89
imp 1367 30857
imp 30858 89
imp 30859 89
all 30860
imp 30861 89
imp 30862 89
all 30863
imp 30864 89
* 59 2228
= 30866 17
imp 30867 89
imp 3336 30868
imp 30869 89
imp 30870 89
imp 8446 30871
imp 30872 89
imp 30873 89
imp 30865 30874
imp 30875 89
imp 30876 89
imp 30830 30877
imp 30878 89
imp 30879 89
all 30880
imp 30881 89
imp 30882 89
all 30883
imp 30884 89
imp 30885 89
all 30886
imp 30887 89
imp 30888 89
all 30889
imp 30890 89
imp 30829 30891
imp 30892 89
imp 30825 30893
imp 30894 89
imp 3336 4782
imp 4780 30896
imp 4745 30897
imp 4708 30898
imp 30895 30899
all 30900
all 30901
all 30902
+ 30785 1
= 30904 1878
imp 30905 89
all 30906
imp 30907 89
imp 30908 2226
= 6249 30558
imp 30910 89
all 30911
imp 30912 89
+ 2881 127
= 30914 4709
+ 8387 7798
= 184 30916
imp 30917 89
all 30918
imp 30919 89
imp 30920 3104
all 30921
all 30922
s 30721
* 30924 5
s 30925
= 3258 30926
imp 30927 89
all 30928
imp 30929 89
* 1 30926
+ 30931 394
= 17 30932
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
imp 30930 30937
imp 30938 89
imp 30939 89
imp 30923 30940
imp 30941 89
imp 30942 89
imp 1367 30943
imp 30944 89
imp 30945 89
all 30946
imp 30947 89
imp 30948 89
all 30949
imp 30950 89
imp 11801 3342
imp 30952 89
imp 30953 89
imp 30951 30954
imp 30955 89
imp 30956 89
imp 30915 30957
imp 30958 89
imp 30959 89
all 30960
imp 30961 89
imp 30962 89
all 30963
imp 30964 89
imp 30965 89
all 30966
imp 30967 89
imp 30968 89
all 30969
imp 30970 89
imp 30913 30971
imp 30972 89
imp 30909 30973
imp 30974 89
imp 3322 3441
imp 30535 30976
imp 30501 30977
imp 30975 30978
all 30979
all 30980
all 30981
all 30982
+ 4718 1
= 30984 542
imp 30985 89
all 30986
imp 30987 89
imp 30988 2226
= 2220 4717
imp 30990 89
all 30991
imp 30992 89
= 3248 16762
+ 8537 8387
= 184 30995
imp 30996 89
all 30997
imp 30998 89
imp 30999 3104
all 31000
all 31001
s 30831
* 31003 5
s 31004
= 3258 31005
imp 31006 89
all 31007
imp 31008 89
* 1 31005
+ 31010 394
= 17 31011
imp 31012 89
all 31013
imp 31014 89
imp 31015 89
imp 31009 31016
imp 31017 89
imp 31018 89
imp 31002 31019
imp 31020 89
imp 31021 89
imp 1367 31022
imp 31023 89
imp 31024 89
all 31025
imp 31026 89
imp 31027 89
all 31028
imp 31029 89
imp 31030 3345
imp 31031 89
imp 31032 89
imp 30994 31033
imp 31034 89
imp 31035 89
all 31036
imp 31037 89
imp 31038 89
all 31039
imp 31040 89
imp 31041 89
all 31042
imp 31043 89
imp 31044 89
all 31045
imp 31046 89
imp 30993 31047
imp 31048 89
imp 30989 31049
imp 31050 89
= 3367 30558
imp 30644 3442
imp 31052 31053
imp 31051 31054
all 31055
all 31056
all 31057
all 31058
all 31059
spec 3451 5845 6682
spec 31060 142 31061
spec 30983 127 31062
spec 30903 394 31063
spec 30819 1 31064
spec 30709 5 31065
spec 30599 17 31066
mp 4810 31067 6682
= 1 4695
spec 24889 142 24890
refl 5845
law 31071
subst 31069 5845 17679 31070 31072
mp 30490 31068 31073
mp 4898 31074 6682
mp 4861 31075 6682
mp 4834 31076 6682
* 5 2380
* 2380 142
= 1 31079
* 2380 1
* 17 268
= 31081 31082
spec 28057 17 28058
spec 31083 127 31084
refl 30489
law 31086
subst 31080 30489 31078 31085 31087
= 30487 5398
refl 30486
law 31090
subst 31089 69 3855 22686 31091
subst 30488 30489 31078 31085 31092
subst 30488 31078 30489 31088 31093
subst 30488 30489 1 31077 31094
= 1 30487
subst 31096 30486 31078 31093 31091
* 2380 5
* 27860 17
= 31099 1
* 17 3692
* 127 2375
= 31102 1
* 127 70
= 1864 31104
* 905 1
* 142 59
= 31106 31107
all 31108
spec 86 17 6682
spec 31109 5 31110
spec 31105 127 31111
subst 31096 30486 31101 31112 31091
subst 31103 30486 30489 31092 31113
subst 31103 30489 31078 31085 31114
* 17 163
* 127 161
= 31117 268
spec 28377 5 28378
refl 31116
law 31120
subst 31118 163 3692 31119 31121
* 27860 1
* 127 907
= 31123 31124
spec 31109 127 31110
spec 31125 5 31126
subst 31100 31116 31101 31122 31127
subst 31100 31101 31078 31115 31128
= 30484 2005
refl 4899
law 31131
subst 31130 378 2380 28379 31132
subst 30485 31098 31078 31129 31133
subst 30485 31078 30486 31097 31134
subst 30485 30486 1 31095 31135
intro 31136
intro 31137
intro 31138
intro 31139
gen 31140
gen 31141
gen 31142
gen 31143
gen 31144
gen 31145
mp 4910 30483 31146
intro 31147
= 1 18
= 13 0
mp 4675 6682 6682
intro 31151
intro 31152
mp 4677 6682 31153
intro 31154
dne 31155
mp 4669 31156 6682
subst 797 5 0 31157 8006
mp 4680 6682 6682
intro 31159
intro 31160
mp 4682 6682 31161
intro 31162
dne 31163
mp 4669 31164 6682
subst 1114 1 0 31165 6841
subst 18336 0 1 31166 18339
subst 31150 0 5 31158 31167
refl 8
law 31169
subst 31149 8 0 31168 31170
mp 4670 6682 6682
intro 31172
intro 31173
mp 4672 6682 31174
intro 31175
dne 31176
mp 4669 31177 6682
subst 18948 0 8 31171 31178
mp 2727 6682 31179
intro 31180
imp 26861 2226
imp 19506 26864
imp 31183 89
imp 31184 89
all 31185
imp 31186 89
imp 26870 2929
imp 2922 31188
imp 31189 89
imp 31187 31190
imp 31191 89
imp 31192 89
imp 31182 31193
imp 31194 89
imp 31195 89
imp 19491 31196
imp 31197 89
imp 31198 89
all 31199
imp 31200 89
imp 2992 2676
imp 31202 89
imp 31203 89
all 31204
imp 31205 89
imp 31206 2966
imp 31207 89
imp 31208 89
imp 5516 31209
imp 31210 89
imp 31211 89
imp 2978 31212
imp 31213 89
imp 31214 89
all 31215
imp 31216 89
= 127 25
imp 31217 31218
imp 2943 31219
imp 31201 31220
= 5712 0
imp 31222 2470
= 64 5270
imp 31224 89
imp 23491 31225
imp 31226 89
imp 31227 89
all 31228
imp 31229 89
imp 31222 89
imp 31231 4131
imp 4124 31232
imp 31233 89
imp 31230 31234
imp 31235 89
imp 31236 89
imp 31223 31237
imp 31238 89
imp 31239 89
imp 23477 31240
imp 31241 89
imp 31242 89
all 31243
imp 31244 89
imp 4194 4115
imp 31246 89
imp 31247 89
all 31248
imp 31249 89
imp 31250 4134
imp 31251 89
imp 31252 89
imp 7247 31253
imp 31254 89
imp 31255 89
imp 4180 31256
imp 31257 89
imp 31258 89
all 31259
imp 31260 89
imp 7755 2913
imp 31262 89
imp 31263 89
all 31264
imp 31265 89
imp 31266 4168
imp 31267 89
imp 31268 89
imp 5869 31269
imp 31270 89
imp 31271 89
imp 7741 31272
imp 31273 89
imp 31274 89
all 31275
imp 31276 89
imp 31277 11034
imp 31261 31278
imp 31245 31279
all 31280
= 5270 0
imp 31282 1054
= 64 5704
imp 31284 89
imp 6407 31285
imp 31286 89
imp 31287 89
all 31288
imp 31289 89
imp 31282 89
imp 31291 6313
imp 6307 31292
imp 31293 89
imp 31290 31294
imp 31295 89
imp 31296 89
imp 31283 31297
imp 31298 89
imp 31299 89
imp 6393 31300
imp 31301 89
imp 31302 89
all 31303
imp 31304 89
imp 7360 776
imp 8668 7393
imp 31307 89
imp 31308 89
all 31309
imp 31310 89
imp 7399 6313
imp 6307 31312
imp 31313 89
imp 31311 31314
imp 31315 89
imp 31316 89
imp 31306 31317
imp 31318 89
imp 31319 89
imp 8654 31320
imp 31321 89
imp 31322 89
all 31323
imp 31324 89
imp 7854 4115
imp 31326 89
imp 31327 89
all 31328
imp 31329 89
imp 4125 6313
imp 6307 31331
imp 31332 89
imp 31330 31333
imp 31334 89
imp 31335 89
imp 9955 31336
imp 31337 89
imp 31338 89
imp 7840 31339
imp 31340 89
imp 31341 89
all 31342
imp 31343 89
imp 31344 2727
imp 31325 31345
imp 31305 31346
all 31347
all 31348
= 20729 0
imp 31350 1054
* 1878 394
= 64 31352
imp 31353 89
imp 14476 31354
imp 31355 89
imp 31356 89
all 31357
imp 31358 89
imp 31350 89
imp 31360 7966
imp 7960 31361
imp 31362 89
imp 31359 31363
imp 31364 89
imp 31365 89
imp 31351 31366
imp 31367 89
imp 31368 89
imp 14462 31369
imp 31370 89
imp 31371 89
all 31372
imp 31373 89
imp 7490 776
imp 19234 7523
imp 31376 89
imp 31377 89
all 31378
imp 31379 89
imp 7529 7966
imp 7960 31381
imp 31382 89
imp 31380 31383
imp 31384 89
imp 31385 89
imp 31375 31386
imp 31387 89
imp 31388 89
imp 19220 31389
imp 31390 89
imp 31391 89
all 31392
imp 31393 89
imp 29915 2727
imp 31394 31395
imp 31374 31396
all 31397
all 31398
all 31399
imp 207 31400
imp 2471 31401
imp 2469 31402
imp 9070 2727
imp 29967 31404
imp 29945 31405
all 31406
all 31407
all 31408
imp 207 31409
imp 1135 31410
imp 4045 31411
all 31412
spec 2738 394 6682
spec 31413 142 31414
spec 31403 127 31415
mp 4420 31416 6682
mp 2270 31417 6682
mp 2013 31418 6682
spec 31349 17 31419
spec 31281 5 31420
spec 31221 1 31421
mp 4668 6682 6682
intro 31423
intro 31424
mp 4672 6682 31425
intro 31426
dne 31427
mp 4420 31428 6682
mp 2673 31422 31429
mp 4674 6682 6682
intro 31431
intro 31432
mp 4677 6682 31433
intro 31434
dne 31435
mp 4420 31436 6682
mp 2695 31430 31437
mp 4679 6682 6682
intro 31439
intro 31440
mp 4682 6682 31441
intro 31442
dne 31443
mp 4420 31444 6682
mp 2726 31438 31445
mp 2727 6682 31446
intro 31447
mp 4669 31181 31448
intro 31449
dne 31450
intro 31451
intro 31452
intro 31453
gen 31454
gen 31455
gen 31456
intro 31457
intro 31458
gen 31459
gen 31460
gen 31461
mp 4694 31148 31462
intro 31463
imp 776 2189
imp 3691 1579
imp 31466 89
imp 31467 89
all 31468
imp 31469 89
imp 1589 3886
imp 1240 31471
imp 31472 89
imp 31470 31473
imp 31474 89
imp 31475 89
imp 31465 31476
imp 31477 89
imp 31478 89
imp 3676 31479
imp 31480 89
imp 31481 89
all 31482
imp 31483 89
imp 1120 31484
imp 1121 2189
imp 31486 89
imp 31485 31487
imp 31488 89
spec 4663 0 6682
mp 1120 6682 6682
intro 31491
dne 31492
intro 31493
mp 31485 6682 31494
mp 31486 31495 21144
intro 31496
mp 31489 31490 31497
intro 31498
mp 4665 6682 31499
intro 31500
imp 4630 89
all 31502
spec 1612 1 6682
spec 1611 5 31504
imp 4973 89
all 31506
imp 31507 89
spec 31506 1 6682
mp 4631 6682 8740
mp 1321 6682 6682
intro 31511
dne 31512
intro 31513
mp 4633 31510 31514
intro 31515
mp 4636 31509 31516
intro 31517
mp 31508 6682 31518
intro 31519
gen 31520
mp 31503 31505 31521
intro 31522
dne 31523
mp 4665 6682 31524
intro 31525
mp 1121 31501 31526
intro 31527
dne 31528
gen 31529
gen 31530
mp 4667 31464 31531
intro 31532
imp 1249 206
= 6728 549
imp 6649 6756
imp 31536 89
imp 31537 89
imp 31535 31538
imp 31539 89
imp 31540 89
all 31541
imp 31542 89
imp 31543 89
all 31544
imp 31545 89
imp 31546 89
all 31547
imp 31548 89
imp 31549 89
all 31550
imp 31551 89
imp 5933 31552
imp 31553 89
imp 31534 31554
imp 31555 89
imp 31556 206
imp 1249 31557
= 3258 17
imp 31559 89
all 31560
imp 31561 89
imp 31562 206
= 3367 720
imp 6516 3464
imp 31565 89
imp 31566 89
imp 31564 31567
imp 31568 89
imp 31569 89
all 31570
imp 31571 89
imp 31572 89
all 31573
imp 31574 89
imp 31575 89
all 31576
imp 31577 89
imp 31578 89
all 31579
imp 31580 89
imp 20072 31581
imp 31582 89
imp 31563 31583
imp 31584 89
imp 31585 206
imp 31562 31586
all 31587
spec 4657 17 6682
spec 31588 5 31589
spec 31558 1 31590
mp 3456 31591 6682
mp 3485 31592 6682
intro 31593
gen 31594
intro 31595
gen 31596
gen 31597
mp 4662 31533 31598
intro 31599
mp 3457 6682 6682
intro 31601
intro 31602
mp 3484 6682 31603
intro 31604
dne 31605
mp 3456 31606 6682
intro 31607
intro 31608
gen 31609
gen 31610
gen 31611
mp 4658 31600 31612
intro 31613
mp 4649 6682 18887
intro 31615
dne 31616
mp 4632 31617 6682
mp 206 6682 31618
intro 31619
imp 1577 2192
imp 31621 89
imp 31622 89
all 31623
imp 31624 89
imp 2198 1594
imp 1588 31626
imp 31627 89
imp 31625 31628
imp 31629 89
imp 31630 89
imp 2190 31631
imp 31632 89
imp 31633 89
imp 1527 31634
imp 31635 89
imp 31636 89
all 31637
imp 31638 89
imp 31639 206
spec 4646 5 6682
spec 31640 1 31641
mp 4648 6682 6682
intro 31643
intro 31644
mp 4649 6682 31645
intro 31646
dne 31647
mp 1321 31648 6682
mp 4644 31642 31649
mp 206 6682 31650
intro 31651
mp 4632 31620 31652
intro 31653
dne 31654
intro 31655
gen 31656
gen 31657
mp 4653 31614 31658
intro 31659
imp 3039 2192
imp 31661 89
imp 31662 89
all 31663
imp 31664 89
imp 31665 31628
imp 31666 89
imp 31667 89
imp 8819 31668
imp 31669 89
imp 31670 89
imp 3028 31671
imp 31672 89
imp 31673 776
imp 1908 2192
imp 31675 89
imp 31676 89
all 31677
imp 31678 89
imp 2198 1915
imp 1877 31680
imp 31681 89
imp 31679 31682
imp 31683 89
imp 31684 89
imp 2190 31685
imp 31686 89
imp 31687 89
imp 2054 31688
imp 31689 89
imp 31690 796
all 31691
spec 2213 17 6682
spec 31692 5 31693
spec 31674 1 31694
mp 2210 31695 6682
mp 796 6682 31696
intro 31697
gen 31698
mp 4643 6682 31699
intro 31700
dne 31701
intro 31702
gen 31703
gen 31704
mp 4647 31660 31705
intro 31706
intro 29508
gen 31708
intro 31709
gen 31710
gen 31711
mp 4641 31707 31712
intro 31713
imp 29774 294
all 31715
imp 31716 89
imp 1589 31717
imp 31718 89
mp 31716 6682 6682
intro 31720
intro 31721
mp 31718 6682 31722
intro 31723
dne 31724
spec 31715 1 31725
mp 4475 31726 6682
mp 219 21496 31727
imp 29774 136
imp 2710 527
all 31730
all 31729
imp 31731 31732
imp 31732 31731
imp 31734 89
imp 31733 31735
imp 6449 398
all 31737
imp 27054 123
all 31739
imp 31738 31740
imp 31740 31738
imp 31742 89
imp 31741 31743
imp 31744 89
imp 2013 31745
imp 4045 31746
imp 8704 446
all 31748
imp 7980 123
all 31750
imp 31749 31751
imp 31751 31749
imp 31753 89
imp 31752 31754
imp 31755 89
imp 1135 31756
imp 6248 31757
all 31758
spec 2140 542 6682
spec 31759 17 31760
spec 31747 5 31761
mp 2469 31762 6682
mp 1589 31763 6682
mp 31733 6682 6682
intro 31765
intro 31766
mp 31736 31764 31767
intro 31768
dne 31769
imp 6123 398
imp 259 31771
imp 6990 31772
imp 6950 31773
imp 6935 31774
imp 19022 298
imp 259 31776
imp 7064 31777
imp 7024 31778
imp 7009 31779
all 31780
imp 7120 300
imp 6869 31782
imp 7084 31783
all 31784
all 31785
imp 7159 300
imp 7139 31787
imp 7132 31788
all 31789
all 31790
all 31791
spec 4506 542 6682
spec 31792 394 31793
spec 31786 142 31794
spec 31781 127 31795
spec 31775 1 31796
mp 6920 31797 6682
mp 6905 31798 6682
mp 6890 31799 6682
imp 2958 259
imp 8704 259
all 31802
spec 3779 549 6682
spec 16658 549 16659
mp 16656 31805 20403
mp 2922 31806 26003
mp 7192 31804 31807
spec 31803 17 31808
spec 31801 1 31809
mp 2710 31810 6682
mp 259 31800 31811
= 6124 1532
imp 31813 89
all 31814
imp 31815 89
imp 31816 89
imp 6123 31817
imp 31818 89
imp 31819 89
imp 2958 31820
imp 31821 89
imp 31822 89
all 31823
imp 31824 89
imp 4234 31825
imp 2922 31826
imp 31827 89
imp 2535 31828
imp 31829 89
imp 31830 89
imp 2944 31831
imp 31832 89
= 3238 1879
imp 31834 89
all 31835
imp 31836 89
imp 31837 89
imp 19022 31838
imp 31839 89
imp 31840 89
imp 4160 31841
imp 31842 89
imp 31843 89
all 31844
imp 31845 89
imp 6081 31846
imp 4124 31847
imp 31848 89
imp 2478 31849
imp 31850 89
imp 31851 89
imp 4146 31852
imp 31853 89
imp 2958 6123
imp 20421 31855
imp 31854 31856
imp 6081 31857
imp 6365 14699
imp 31859 89
imp 31860 89
all 31861
imp 31862 89
imp 5844 31863
imp 6307 31864
imp 31865 89
imp 8196 31866
imp 31867 89
imp 31868 89
imp 6351 31869
imp 31870 89
imp 8704 19022
imp 20072 31872
imp 31871 31873
imp 5844 31874
all 31875
= 7197 2480
imp 31877 89
all 31878
imp 31879 89
imp 31880 89
imp 7196 31881
imp 31882 89
imp 31883 89
imp 19234 31884
imp 31885 89
imp 31886 89
all 31887
imp 31888 89
imp 7192 31889
imp 7960 31890
imp 31891 89
imp 7247 31892
imp 31893 89
imp 31894 89
imp 19220 31895
imp 31896 89
imp 14691 6028
imp 405 31898
imp 31897 31899
imp 7192 31900
all 31901
all 31902
imp 18711 393
imp 405 31904
imp 19711 31905
imp 389 31906
all 31907
all 31908
all 31909
spec 4330 549 6682
spec 31910 142 31911
spec 31903 17 31912
spec 31876 17 31913
spec 31858 1 31914
mp 2226 6682 20601
intro 31916
mp 20521 20528 31917
mp 4234 31915 31918
mp 31833 31919 6682
mp 20689 31920 20724
mp 2710 31921 6682
mp 4247 31812 31922
intro 31923
gen 31924
mp 31731 31770 31925
spec 31729 1 31926
mp 4475 31927 6682
intro 31928
mp 1589 6682 6682
intro 31930
intro 31931
mp 31718 6682 31932
intro 31933
dne 31934
mp 1589 31929 31935
mp 123 6682 31936
intro 31937
= 246 1689
imp 31939 89
all 31940
imp 31941 89
imp 31942 89
imp 749 31943
imp 31944 89
imp 31945 89
imp 2710 31946
imp 31947 89
imp 31948 89
all 31949
imp 31950 89
imp 3854 31951
imp 2458 31952
imp 31953 89
imp 2190 31954
imp 31955 89
imp 31956 89
imp 2696 31957
imp 31958 89
imp 6449 20863
imp 31960 89
imp 31961 89
all 31962
imp 31963 89
imp 3854 31964
imp 2922 31965
imp 31966 89
imp 3991 31967
imp 31968 89
imp 31969 89
imp 6435 31970
imp 31971 89
imp 31972 206
spec 4355 542 6682
spec 31973 5 31974
= 184 1532
imp 31976 89
all 31977
imp 31978 89
imp 31979 89
imp 219 31980
imp 31981 89
imp 31982 89
imp 2958 31983
imp 31984 89
imp 31985 89
all 31986
imp 31987 89
imp 259 31988
imp 2922 31989
imp 31990 89
imp 20893 31991
imp 31992 89
imp 31993 89
imp 2944 31994
imp 31995 89
subst 31996 127 0 6682 6682
mp 31959 31975 31997
subst 797 5 0 31998 8006
subst 219 0 5 31999 8814
mp 123 6682 32000
intro 32001
mp 2013 31938 32002
intro 32003
dne 32004
mp 123 31728 32005
intro 32006
imp 6449 31820
imp 32008 89
imp 32009 89
all 32010
imp 32011 89
imp 4234 32012
imp 2922 32013
imp 32014 89
imp 6593 32015
imp 32016 89
imp 32017 89
imp 6435 32018
imp 32019 89
imp 27054 219
all 32021
imp 32022 89
imp 2013 32023
imp 32024 89
imp 32020 32025
imp 6890 32026
imp 6905 32027
imp 6920 32028
imp 4045 32029
= 184 6937
imp 32031 89
all 32032
imp 32033 89
+ 6942 17
= 720 32035
imp 32036 89
all 32037
imp 32038 89
imp 32039 89
imp 32034 32040
imp 32041 89
imp 8704 31841
imp 32043 89
imp 32044 89
all 32045
imp 32046 89
imp 6081 32047
imp 4124 32048
imp 32049 89
imp 19306 32050
imp 32051 89
imp 32052 89
imp 8690 32053
imp 32054 89
imp 7980 219
all 32056
imp 32057 89
imp 1135 32058
imp 32059 89
imp 32055 32060
imp 6990 32061
imp 32042 32062
imp 6935 32063
imp 6248 32064
all 32065
imp 3529 7060
all 32067
all 32068
all 32069
= 592 2229
imp 32071 89
all 32072
imp 32073 89
imp 32074 89
imp 393 32075
imp 32076 89
imp 32077 89
imp 14691 32078
imp 32079 89
imp 32080 89
all 32081
imp 32082 89
imp 523 32083
imp 6307 32084
imp 32085 89
imp 3956 32086
imp 32087 89
imp 32088 89
imp 14677 32089
imp 32090 89
imp 25989 219
all 32092
imp 32093 89
imp 1135 32094
imp 32095 89
imp 32091 32096
imp 32070 32097
imp 4556 32098
imp 7009 32099
imp 7894 32100
all 32101
all 32102
= 1878 3518
imp 32104 89
all 32105
imp 32106 89
imp 32107 89
imp 3516 32108
imp 32109 89
= 1878 492
imp 32111 89
all 32112
imp 32113 89
imp 32114 89
imp 490 32115
imp 32116 89
= 2881 3537
imp 32118 89
all 32119
imp 32120 89
imp 32121 89
imp 3535 32122
imp 32123 89
= 2881 3552
imp 32125 89
all 32126
imp 32127 89
imp 32128 89
imp 3550 32129
imp 32130 89
imp 32131 3575
imp 32124 32132
imp 3529 32133
all 32134
all 32135
all 32136
= 592 2480
imp 32138 89
all 32139
imp 32140 89
imp 32141 89
imp 393 32142
imp 32143 89
imp 32144 89
imp 18711 32145
imp 32146 89
imp 32147 89
all 32148
imp 32149 89
imp 523 32150
imp 7960 32151
imp 32152 89
imp 3956 32153
imp 32154 89
imp 32155 89
imp 18697 32156
imp 32157 89
imp 9134 2110
imp 32159 89
imp 32160 89
all 32161
imp 32162 89
imp 2013 9149
imp 9143 32164
imp 32165 89
imp 32163 32166
imp 32167 89
imp 32168 89
imp 2108 32169
imp 32170 89
imp 32171 89
imp 9104 32172
imp 32173 89
imp 32174 89
all 32175
imp 32176 89
imp 32177 219
all 32178
imp 32179 89
imp 1135 32180
imp 32181 89
imp 32158 32182
imp 32137 32183
imp 32117 32184
imp 32110 32185
imp 9005 32186
all 32187
all 32188
all 32189
imp 9010 206
= 592 2882
imp 32192 89
all 32193
imp 32194 89
imp 32195 89
imp 393 32196
imp 32197 89
imp 32198 89
imp 20111 32199
imp 32200 89
imp 32201 89
all 32202
imp 32203 89
imp 523 32204
imp 9050 32205
imp 32206 89
imp 3956 32207
imp 32208 89
imp 32209 89
imp 32191 32210
imp 32211 89
imp 9223 2110
imp 32213 89
imp 32214 89
all 32215
imp 32216 89
imp 2013 9238
imp 9232 32218
imp 32219 89
imp 32217 32220
imp 32221 89
imp 32222 89
imp 2108 32223
imp 32224 89
imp 32225 89
imp 9193 32226
imp 32227 89
imp 32228 89
all 32229
imp 32230 89
imp 32231 219
all 32232
imp 32233 89
imp 1135 32234
imp 32235 89
imp 32212 32236
imp 3581 32237
imp 499 32238
imp 3525 32239
imp 9098 32240
all 32241
all 32242
all 32243
all 32244
spec 4490 542 6682
spec 32245 394 32246
spec 32190 142 32247
spec 32103 127 32248
spec 32066 17 32249
spec 32030 5 32250
mp 2469 32251 6682
mp 4522 32252 6682
mp 4537 32253 6682
mp 4577 32254 6682
mp 4598 32255 6682
mp 31719 32007 32256
intro 32257
intro 32258
intro 32259
intro 32260
intro 32261
intro 32262
gen 32263
gen 32264
gen 32265
gen 32266
gen 32267
gen 32268
gen 32269
mp 4611 31714 32270
intro 32271
= 7 4524
imp 32273 89
all 32274
imp 32275 89
+ 4529 5
= 542 32277
imp 32278 89
all 32279
imp 32280 89
imp 32281 89
imp 32276 32282
imp 32283 89
imp 6619 868
imp 32284 32285
imp 20421 32286
imp 132 845
imp 558 32288
imp 20072 32289
all 32290
* 1375 542
s 32292
= 7 32293
imp 32294 89
all 32295
imp 32296 89
* 1 32293
+ 32298 5
= 549 32299
imp 32300 89
all 32301
imp 32302 89
imp 32303 89
imp 32297 32304
imp 32305 89
= 128 183
imp 32307 89
all 32308
imp 32309 89
imp 32310 845
imp 32306 32311
imp 541 32312
all 32313
imp 32291 32314
all 32315
= 2 142
imp 32317 89
all 32318
imp 32319 89
= 7 4509
imp 32321 89
all 32322
imp 32323 89
+ 4514 5
= 542 32325
imp 32326 89
all 32327
imp 32328 89
imp 32329 89
imp 32324 32330
imp 32331 89
= 25 0
imp 32333 89
all 32334
imp 32335 89
imp 32336 868
imp 32332 32337
imp 32320 32338
all 32339
ind 32291
spec 196 0 6682
imp 136 259
imp 523 32343
spec 16649 5 16650
spec 32344 0 32345
mp 255 32346 6682
mp 32336 32347 6682
mp 3854 32342 32348
intro 32349
dne 32350
intro 32351
intro 32352
intro 32353
gen 32354
mp 32340 32341 32355
= 7 3531
imp 32357 89
all 32358
imp 32359 89
+ 3536 5
= 720 32361
imp 32362 89
all 32363
imp 32364 89
imp 32365 89
imp 32360 32366
imp 32367 89
imp 32368 89
all 32369
imp 1423 89
all 32371
imp 32372 89
= 1878 348
imp 32374 89
all 32375
imp 32376 89
imp 32377 89
imp 337 32378
imp 32379 89
imp 32380 89
all 32381
imp 32382 89
all 32383
spec 365 542 6682
spec 32384 394 32385
spec 32373 5 32386
= 127 183
imp 32388 89
imp 868 1914
imp 2017 32390
= 2271 17
imp 32392 89
all 32393
imp 32394 89
imp 868 2314
imp 32395 32396
all 32397
spec 1159 127 6682
spec 32398 1 32399
spec 32391 5 32400
= 143 549
imp 32402 89
all 32403
imp 32404 89
* 591 720
s 32406
= 7 32407
imp 32408 89
all 32409
imp 32410 89
* 1 32407
+ 32412 5
= 1414 32413
imp 32414 89
all 32415
imp 32416 89
imp 32417 89
imp 32411 32418
imp 32419 89
imp 6163 1914
imp 32420 32421
imp 32405 32422
spec 32423 1 6682
= 128 313
imp 32425 89
all 32426
imp 32427 89
= 143 591
imp 32429 89
all 32430
imp 32431 89
imp 4272 665
imp 32432 32433
spec 21291 183 21292
spec 32434 394 32435
spec 117 17 6682
mp 32428 32436 32437
mp 3529 32438 6682
mp 19911 32424 32439
mp 32368 32440 6682
= 592 313
imp 32442 89
all 32443
imp 32444 89
= 3258 6
imp 32446 89
all 32447
imp 32448 89
imp 32449 8976
spec 282 127 6682
spec 32450 17 32451
= 143 313
imp 32453 89
all 32454
imp 32455 89
imp 9473 89
imp 32457 21391
imp 8976 32458
spec 225 127 6682
spec 32459 183 32460
mp 32456 32461 6682
mp 32389 32462 6682
mp 32445 32452 32463
mp 147 32441 32464
mp 1593 32401 32465
= 318 17
imp 32467 89
all 32468
imp 32469 89
imp 3567 1156
all 32471
imp 32472 89
imp 298 32473
imp 32474 89
imp 32475 89
imp 32470 32476
imp 32477 89
* 593 1
= 32479 5
imp 32480 89
all 32481
imp 32482 89
imp 32483 3504
all 32484
imp 32485 89
imp 868 32486
imp 32487 89
imp 32488 89
imp 3567 32489
imp 32490 89
imp 32491 868
* 1480 1
= 32493 5
imp 32494 89
all 32495
imp 32496 89
imp 32497 3504
all 32498
imp 32499 89
imp 868 32500
imp 32501 89
imp 32502 89
imp 32483 32503
imp 32504 89
imp 32505 868
all 32506
spec 4494 183 6682
spec 32507 1 32508
spec 32492 5 32509
= 184 3546
imp 32511 89
all 32512
imp 32513 89
+ 3551 17
= 720 32515
imp 32516 89
all 32517
imp 32518 89
imp 32519 89
imp 32514 32520
imp 32521 89
= 592 549
imp 32523 89
all 32524
imp 32525 89
= 184 32407
imp 32527 89
all 32528
imp 32529 89
+ 32412 17
= 1414 32531
imp 32532 89
all 32533
imp 32534 89
imp 32535 89
imp 32530 32536
imp 32537 89
* 1491 720
s 32539
= 7 32540
imp 32541 89
all 32542
imp 32543 89
* 1 32540
+ 32545 5
= 1414 32546
imp 32547 89
all 32548
imp 32549 89
imp 32550 89
imp 32544 32551
imp 32552 89
imp 32553 32491
imp 32538 32554
imp 32526 32555
= 3258 720
imp 32557 89
all 32558
imp 32559 89
* 593 1414
s 32561
= 184 32562
imp 32563 89
all 32564
imp 32565 89
* 1 32562
+ 32567 17
= 1878 32568
imp 32569 89
all 32570
imp 32571 89
imp 32572 89
imp 32566 32573
imp 32574 89
* 28676 1414
s 32576
= 7 32577
imp 32578 89
all 32579
imp 32580 89
* 1 32577
+ 32582 5
= 1878 32583
imp 32584 89
all 32585
imp 32586 89
imp 32587 89
imp 32581 32588
imp 32589 89
imp 32590 32505
imp 32575 32591
imp 32560 32592
all 32593
spec 6989 17 6682
spec 32594 1 32595
spec 32556 5 32596
mp 3529 32597 6682
mp 32368 32598 6682
mp 32522 32599 6682
mp 32478 32510 32600
mp 298 32466 32601
mp 3494 6682 32602
intro 32603
subst 4991 127 183 6682 7177
imp 32491 3567
imp 32505 32483
all 32607
spec 4498 183 6682
spec 32608 1 32609
spec 32606 5 32610
mp 32478 32611 32600
subst 446 183 127 32605 32612
mp 3494 6682 32613
intro 32614
mp 32389 32604 32615
intro 32616
dne 32617
mp 3494 6682 32618
intro 32619
gen 32620
mp 32370 32387 32621
intro 32622
dne 32623
intro 32624
intro 32625
intro 32626
gen 32627
intro 32628
gen 32629
mp 32316 32356 32630
spec 32291 17 32631
spec 32287 5 32632
mp 20689 32633 20724
mp 499 32634 6682
mp 294 32635 6682
intro 32636
intro 32637
intro 32638
intro 32639
intro 32640
gen 32641
gen 32642
gen 32643
gen 32644
gen 32645
mp 4507 32272 32646
intro 32647
mp 845 6682 6682
intro 32649
intro 32650
mp 3933 6682 32651
intro 32652
dne 32653
intro 32654
gen 32655
gen 32656
gen 32657
mp 4499 32648 32658
intro 32659
mp 3931 6682 6682
intro 32661
intro 32662
mp 3933 6682 32663
intro 32664
dne 32665
mp 868 6682 6682
intro 32667
intro 32668
mp 3930 32666 32669
intro 32670
dne 32671
intro 32672
gen 32673
gen 32674
gen 32675
mp 4495 32660 32676
intro 32677
imp 7755 1579
imp 32679 89
imp 32680 89
all 32681
imp 32682 89
imp 1589 4131
imp 4124 32684
imp 32685 89
imp 32683 32686
imp 32687 89
imp 32688 89
imp 965 32689
imp 32690 89
imp 32691 89
imp 7741 32692
imp 32693 89
imp 32694 89
all 32695
imp 32696 89
imp 32697 294
all 32698
imp 32699 89
imp 207 32700
imp 32701 89
imp 32284 32702
imp 20421 32703
imp 27321 89
all 32705
imp 32706 89
imp 32707 393
all 32708
imp 32709 89
imp 207 32710
imp 32711 89
imp 558 32712
imp 20072 32713
all 32714
imp 32306 32712
imp 541 32716
all 32717
imp 32715 32718
all 32719
imp 32332 32702
imp 32320 32721
all 32722
ind 32715
= 184 6907
imp 32725 89
all 32726
imp 32727 89
+ 6912 17
= 549 32729
imp 32730 89
all 32731
imp 32732 89
imp 32733 89
imp 32728 32734
imp 32735 89
= 7 6907
imp 32737 89
all 32738
imp 32739 89
+ 6912 5
= 549 32741
imp 32742 89
all 32743
imp 32744 89
imp 32745 89
imp 32740 32746
imp 32747 89
imp 32748 119
imp 32736 32749
= 184 6922
imp 32751 89
all 32752
imp 32753 89
+ 6927 17
= 720 32755
imp 32756 89
all 32757
imp 32758 89
imp 32759 89
imp 32754 32760
imp 32761 89
= 7 6922
imp 32763 89
all 32764
imp 32765 89
+ 6927 5
= 720 32767
imp 32768 89
all 32769
imp 32770 89
imp 32771 89
imp 32766 32772
imp 32773 89
imp 32774 119
imp 32762 32775
all 32776
= 7 4543
imp 32778 89
all 32779
imp 32780 89
+ 4548 5
= 1414 32782
imp 32783 89
all 32784
imp 32785 89
imp 32786 89
imp 32781 32787
imp 32788 89
imp 32789 119
imp 4556 32790
all 32791
all 32792
= 1878 647
imp 32794 89
all 32795
imp 32796 89
imp 32797 89
imp 646 32798
imp 32799 89
imp 32800 119
imp 32117 32801
all 32802
all 32803
all 32804
spec 660 394 6682
spec 32805 142 32806
spec 32793 0 32807
spec 32777 1 32808
spec 32750 51 32809
mp 32332 32810 6682
mp 4522 32811 6682
subst 1114 1 51 32812 6841
= 0 51
= 246 51
imp 32815 89
all 32816
imp 32817 89
spec 6716 51 6717
spec 250 0 6682
mp 32818 32819 32820
refl 51
law 32822
subst 1112 51 0 6682 32823
mp 32814 32821 32824
intro 32825
dne 32826
intro 32827
subst 207 51 1 32813 32828
mp 207 6682 32829
imp 7755 3904
imp 32831 89
imp 32832 89
all 32833
imp 32834 89
imp 3910 4131
imp 4124 32836
imp 32837 89
imp 32835 32838
imp 32839 89
imp 32840 89
imp 3902 32841
imp 32842 89
imp 32843 89
imp 7741 32844
imp 32845 89
imp 32846 89
all 32847
imp 32848 89
imp 7854 3904
imp 32850 89
imp 32851 89
all 32852
imp 32853 89
imp 3910 6313
imp 6307 32855
imp 32856 89
imp 32854 32857
imp 32858 89
imp 32859 89
imp 3902 32860
imp 32861 89
imp 32862 89
imp 7840 32863
imp 32864 89
imp 32865 89
all 32866
imp 32867 89
imp 32868 206
spec 3926 549 6682
spec 32869 1 32870
= 695 6922
imp 32872 89
all 32873
imp 32874 89
+ 6927 127
= 720 32876
imp 32877 89
all 32878
imp 32879 89
imp 32880 89
imp 32875 32881
imp 32882 89
imp 32774 1017
imp 32883 32884
= 184 6996
imp 32886 89
all 32887
imp 32888 89
+ 7001 17
= 1414 32890
imp 32891 89
all 32892
imp 32893 89
imp 32894 89
imp 32889 32895
imp 32896 89
= 7 6996
imp 32898 89
all 32899
imp 32900 89
+ 7001 5
= 1414 32902
imp 32903 89
all 32904
imp 32905 89
imp 32906 89
imp 32901 32907
imp 32908 89
imp 32909 119
imp 32897 32910
all 32911
= 7 6856
imp 32913 89
all 32914
imp 32915 89
+ 6861 5
= 1878 32917
imp 32918 89
all 32919
imp 32920 89
imp 32921 89
imp 32916 32922
imp 32923 89
imp 32924 119
imp 6869 32925
all 32926
all 32927
= 2228 647
imp 32929 89
all 32930
imp 32931 89
imp 32932 89
imp 646 32933
imp 32934 89
imp 32935 119
imp 7139 32936
all 32937
all 32938
all 32939
spec 660 542 6682
spec 32940 394 32941
spec 32928 0 32942
spec 32912 5 32943
spec 32885 51 32944
mp 32736 32945 6682
mp 6920 32946 6682
subst 23277 5 51 32947 6682
mp 32849 32871 32948
subst 1114 1 0 32949 6841
subst 393 0 1 32950 20829
intro 32951
gen 32952
mp 32699 32830 32953
intro 32954
intro 32955
intro 32956
gen 32957
mp 32723 32724 32958
imp 7980 4247
all 32960
imp 32961 89
imp 1135 32962
imp 32963 89
= 183 0
imp 32965 89
= 313 0
imp 32967 89
imp 32491 207
imp 1135 32969
imp 32968 32970
imp 32505 207
imp 1135 32972
imp 5673 32973
all 32974
spec 3939 183 6682
spec 32975 1 32976
spec 32971 5 32977
= 0 183
= 246 313
imp 32980 89
all 32981
imp 32982 89
spec 6716 183 6717
spec 250 17 6682
mp 32983 32984 32985
= 1 313
refl 183
law 32988
subst 32987 183 0 6682 32989
mp 32979 32986 32990
intro 32991
mp 32966 32978 32992
imp 7951 1579
imp 32994 89
imp 32995 89
all 32996
imp 32997 89
imp 1589 7966
imp 7960 32999
imp 33000 89
imp 32998 33001
imp 33002 89
imp 33003 89
imp 965 33004
imp 33005 89
imp 33006 89
imp 7921 33007
imp 33008 89
imp 33009 89
all 33010
imp 33011 89
imp 33012 4247
all 33013
imp 33014 89
imp 207 33015
imp 9041 1579
imp 33017 89
imp 33018 89
all 33019
imp 33020 89
imp 1589 9056
imp 9050 33022
imp 33023 89
imp 33021 33024
imp 33025 89
imp 33026 89
imp 965 33027
imp 33028 89
imp 33029 89
imp 9011 33030
imp 33031 89
imp 33032 89
all 33033
imp 33034 89
imp 33035 6123
all 33036
imp 33037 89
imp 207 33038
imp 33039 89
imp 32420 33040
imp 32405 33041
spec 33042 1 6682
mp 19911 33043 32439
mp 32368 33044 6682
mp 207 6682 6682
intro 33046
intro 33047
mp 33016 33045 33048
intro 33049
dne 33050
mp 207 32993 33051
mp 32478 33052 32600
mp 1135 6682 33053
imp 25989 89
all 33055
imp 9134 1579
imp 33057 89
imp 33058 89
all 33059
imp 33060 89
imp 1589 9149
imp 9143 33062
imp 33063 89
imp 33061 33064
imp 33065 89
imp 33066 89
imp 965 33067
imp 33068 89
imp 33069 89
imp 9104 33070
imp 33071 89
imp 33072 89
all 33073
imp 33074 89
imp 33075 89
all 33076
imp 33077 89
spec 1612 1414 6682
spec 33078 5 33079
imp 9134 24259
imp 33081 89
imp 33082 89
all 33083
imp 33084 89
imp 24265 9149
imp 9143 33086
imp 33087 89
imp 33085 33088
imp 33089 89
imp 33090 89
imp 24257 33091
imp 33092 89
imp 33093 89
imp 9104 33094
imp 33095 89
imp 33096 89
all 33097
imp 33098 89
imp 33099 89
all 33100
imp 9223 1579
imp 33102 89
imp 33103 89
all 33104
imp 33105 89
imp 1589 9238
imp 9232 33107
imp 33108 89
imp 33106 33109
imp 33110 89
imp 33111 89
imp 965 33112
imp 33113 89
imp 33114 89
imp 9193 33115
imp 33116 89
imp 33117 89
all 33118
imp 33119 89
imp 33120 89
all 33121
imp 33122 89
spec 1612 1878 6682
spec 33123 591 33124
imp 9103 206
imp 24256 206
imp 713 9120
all 33128
all 33129
imp 33130 1468
imp 33131 89
imp 33132 89
imp 1367 33133
imp 33134 89
imp 33135 89
all 33136
imp 33137 89
imp 33138 89
all 33139
imp 33140 89
= 8 3411
imp 33142 89
all 33143
imp 33144 89
+ 5130 1
= 33146 4071
imp 33147 89
all 33148
imp 33149 89
imp 33150 89
imp 33145 33151
imp 33152 89
imp 33153 89
imp 33141 33154
imp 33155 89
imp 33156 89
all 33157
imp 33158 89
imp 26009 33159
imp 9143 33160
imp 33161 89
imp 33127 33162
imp 33163 89
imp 33164 89
imp 33126 33165
imp 33166 89
imp 33167 89
all 33168
imp 9192 206
imp 713 9209
all 33171
all 33172
imp 33173 1468
imp 33174 89
imp 33175 89
imp 1367 33176
imp 33177 89
imp 33178 89
all 33179
imp 33180 89
imp 33181 89
all 33182
imp 33183 89
= 695 6256
imp 33185 89
all 33186
imp 33187 89
imp 33188 89
imp 294 33189
imp 33190 89
imp 33191 89
imp 33184 33192
imp 33193 89
imp 33194 89
all 33195
imp 33196 89
imp 255 33197
imp 9232 33198
imp 33199 89
imp 987 33200
imp 33201 89
imp 33202 89
imp 33170 33203
imp 33204 89
imp 33205 89
all 33206
imp 33207 89
spec 3884 2228 6682
spec 33208 593 33209
= 128 720
imp 33211 89
all 33212
imp 33213 89
= 25 720
imp 33215 89
all 33216
imp 33217 89
imp 9192 2226
imp 3407 9209
all 33220
all 33221
imp 33222 4102
imp 33223 89
imp 33224 89
imp 1367 33225
imp 33226 89
imp 33227 89
all 33228
imp 33229 89
imp 33230 89
all 33231
imp 33232 89
imp 33233 2913
imp 33234 89
imp 33235 89
all 33236
imp 33237 89
imp 2923 9238
imp 9232 33239
imp 33240 89
imp 33238 33241
imp 33242 89
imp 33243 89
imp 8196 33244
imp 33245 89
imp 33246 89
imp 33219 33247
imp 33248 89
imp 33249 89
all 33250
imp 33251 89
imp 18139 2676
imp 33253 89
imp 33254 89
all 33255
imp 33256 89
imp 2471 9238
imp 9232 33258
imp 33259 89
imp 33257 33260
imp 33261 89
imp 33262 89
imp 2478 33263
imp 33264 89
imp 33265 89
imp 18125 33266
imp 33267 89
imp 33268 89
all 33269
imp 33270 89
imp 24285 776
imp 18091 24288
imp 33273 89
imp 33274 89
all 33275
imp 33276 89
imp 24294 9238
imp 9232 33278
imp 33279 89
imp 33277 33280
imp 33281 89
imp 33282 89
imp 33272 33283
imp 33284 89
imp 33285 89
imp 18077 33286
imp 33287 89
imp 33288 89
all 33289
imp 33290 89
* 1923 1
= 33292 542
imp 33293 89
all 33294
imp 33295 89
= 874 542
imp 33297 89
all 33298
imp 33299 89
* 3411 1
= 33301 5
imp 33302 89
all 33303
imp 33304 89
imp 2314 2558
imp 33305 33306
all 33307
imp 33308 89
imp 33300 33309
imp 33310 89
imp 33311 89
imp 33296 33312
imp 33313 89
= 33301 549
imp 33315 89
all 33316
imp 33317 89
= 2271 549
imp 33319 89
all 33320
imp 33321 89
* 3376 1
= 33323 5
imp 33324 89
all 33325
imp 33326 89
imp 2558 2928
imp 33327 33328
all 33329
imp 33330 89
imp 33322 33331
imp 33332 89
imp 33333 89
imp 33318 33334
imp 33335 89
imp 24659 1054
imp 10896 24662
imp 33338 89
imp 33339 89
all 33340
imp 33341 89
imp 24668 9334
imp 9327 33343
imp 33344 89
imp 33342 33345
imp 33346 89
imp 33347 89
imp 33337 33348
imp 33349 89
imp 33350 89
imp 10882 33351
imp 33352 89
imp 33353 89
all 33354
imp 33355 89
imp 10938 2913
imp 33357 89
imp 33358 89
all 33359
imp 33360 89
imp 33361 10904
imp 33362 89
imp 33363 89
imp 8196 33364
imp 33365 89
imp 33366 89
imp 10921 33367
imp 33368 89
imp 33369 89
all 33370
imp 33371 89
imp 9281 2470
imp 3372 9301
all 33374
all 33375
imp 33376 6287
imp 33377 89
imp 33378 89
imp 1367 33379
imp 33380 89
imp 33381 89
all 33382
imp 33383 89
imp 33384 89
all 33385
imp 33386 89
imp 33387 4115
imp 33388 89
imp 33389 89
all 33390
imp 33391 89
imp 33392 14202
imp 33393 89
imp 33394 89
imp 19052 33395
imp 33396 89
imp 33397 89
imp 33373 33398
imp 33399 89
imp 33400 89
all 33401
imp 33402 89
imp 665 8976
imp 136 33404
imp 33403 33405
imp 33372 33406
imp 33356 33407
imp 33336 33408
imp 2471 33409
imp 24294 33410
imp 9276 33411
= 33323 720
imp 33413 89
all 33414
imp 33415 89
= 2517 720
imp 33417 89
all 33418
imp 33419 89
* 5122 1
= 33421 5
imp 33422 89
all 33423
imp 33424 89
imp 2928 4130
imp 33425 33426
all 33427
imp 33428 89
imp 33420 33429
imp 33430 89
imp 33431 89
imp 33416 33432
imp 33433 89
imp 24738 2226
imp 12537 24741
imp 33436 89
imp 33437 89
all 33438
imp 33439 89
imp 24747 9700
imp 9694 33441
imp 33442 89
imp 33440 33443
imp 33444 89
imp 33445 89
imp 33435 33446
imp 33447 89
imp 33448 89
imp 12523 33449
imp 33450 89
imp 33451 89
all 33452
imp 33453 89
imp 10983 4115
imp 33455 89
imp 33456 89
all 33457
imp 33458 89
imp 33459 11019
imp 33460 89
imp 33461 89
imp 19052 33462
imp 33463 89
imp 33464 89
imp 10967 33465
imp 33466 89
imp 33467 89
all 33468
imp 33469 89
imp 9685 7393
imp 33471 89
imp 33472 89
all 33473
imp 33474 89
imp 7399 9700
imp 9694 33476
imp 33477 89
imp 33475 33478
imp 33479 89
imp 33480 89
imp 31306 33481
imp 33482 89
imp 33483 89
imp 9653 33484
imp 33485 89
imp 33486 89
all 33487
imp 33488 89
imp 8976 123
imp 665 33490
imp 33489 33491
imp 33470 33492
imp 33454 33493
imp 33434 33494
imp 2923 33495
imp 24668 33496
imp 9647 33497
all 33498
= 33421 1414
imp 33500 89
all 33501
imp 33502 89
= 2924 1414
imp 33504 89
all 33505
imp 33506 89
* 4753 1
= 33508 5
imp 33509 89
all 33510
imp 33511 89
imp 4130 6312
imp 33512 33513
all 33514
imp 33515 89
imp 33507 33516
imp 33517 89
imp 33518 89
imp 33503 33519
imp 33520 89
imp 24817 2470
imp 12673 24820
imp 33523 89
imp 33524 89
all 33525
imp 33526 89
imp 24826 9889
imp 9882 33528
imp 33529 89
imp 33527 33530
imp 33531 89
imp 33532 89
imp 33522 33533
imp 33534 89
imp 33535 89
imp 12659 33536
imp 33537 89
imp 33538 89
all 33539
imp 33540 89
imp 9870 7393
imp 33542 89
imp 33543 89
all 33544
imp 33545 89
imp 33546 11110
imp 33547 89
imp 33548 89
imp 19994 33549
imp 33550 89
imp 33551 89
imp 9837 33552
imp 33553 89
imp 33554 89
all 33555
imp 33556 89
imp 9926 7523
imp 33558 89
imp 33559 89
all 33560
imp 33561 89
imp 7529 9889
imp 9882 33563
imp 33564 89
imp 33562 33565
imp 33566 89
imp 33567 89
imp 31375 33568
imp 33569 89
imp 33570 89
imp 9910 33571
imp 33572 89
imp 33573 89
all 33574
imp 33575 89
imp 8976 4214
imp 33576 33577
imp 33557 33578
imp 33541 33579
imp 33521 33580
imp 4125 33581
imp 24747 33582
imp 9831 33583
all 33584
all 33585
= 33508 1878
imp 33587 89
all 33588
imp 33589 89
= 4126 1878
imp 33591 89
all 33592
imp 33593 89
* 3295 1
= 33595 5
imp 33596 89
all 33597
imp 33598 89
imp 6312 7965
imp 33599 33600
all 33601
imp 33602 89
imp 33594 33603
imp 33604 89
imp 33605 89
imp 33590 33606
imp 33607 89
imp 29870 2226
imp 15531 29873
imp 33610 89
imp 33611 89
all 33612
imp 33613 89
imp 29879 10066
imp 10059 33615
imp 33616 89
imp 33614 33617
imp 33618 89
imp 33619 89
imp 33609 33620
imp 33621 89
imp 33622 89
imp 15517 33623
imp 33624 89
imp 33625 89
all 33626
imp 33627 89
imp 10047 7523
imp 33629 89
imp 33630 89
all 33631
imp 33632 89
imp 33633 11185
imp 33634 89
imp 33635 89
imp 19153 33636
imp 33637 89
imp 33638 89
imp 10014 33639
imp 33640 89
imp 33641 89
all 33642
imp 33643 89
= 64 2228
imp 33645 89
imp 10103 33646
imp 33647 89
imp 33648 89
all 33649
imp 33650 89
imp 10175 10066
imp 10059 33652
imp 33653 89
imp 33651 33654
imp 33655 89
imp 33656 89
imp 20078 33657
imp 33658 89
imp 33659 89
imp 10087 33660
imp 33661 89
imp 33662 89
all 33663
imp 33664 89
imp 33665 4215
imp 33644 33666
imp 33628 33667
imp 33608 33668
imp 7399 33669
imp 24826 33670
imp 10008 33671
all 33672
all 33673
all 33674
= 33595 394
imp 33676 89
all 33677
imp 33678 89
= 6308 394
imp 33680 89
all 33681
imp 33682 89
* 3259 1
= 33684 5
imp 33685 89
all 33686
imp 33687 89
imp 7965 2314
imp 33688 33689
all 33690
imp 33691 89
imp 33683 33692
imp 33693 89
imp 33694 89
imp 33679 33695
imp 33696 89
= 3295 0
imp 33698 2226
= 64 3259
imp 33700 89
imp 13124 33701
imp 33702 89
imp 33703 89
all 33704
imp 33705 89
imp 33698 89
imp 33707 10245
imp 10238 33708
imp 33709 89
imp 33706 33710
imp 33711 89
imp 33712 89
imp 33699 33713
imp 33714 89
imp 33715 89
imp 13110 33716
imp 33717 89
imp 33718 89
all 33719
imp 33720 89
imp 10226 33646
imp 33722 89
imp 33723 89
all 33724
imp 33725 89
imp 10175 10245
imp 10238 33727
imp 33728 89
imp 33726 33729
imp 33730 89
imp 33731 89
imp 19206 33732
imp 33733 89
imp 33734 89
imp 10192 33735
imp 33736 89
imp 33737 89
all 33738
imp 33739 89
imp 10282 2676
imp 33741 89
imp 33742 89
all 33743
imp 33744 89
imp 2471 10245
imp 10238 33746
imp 33747 89
imp 33745 33748
imp 33749 89
imp 33750 89
imp 2674 33751
imp 33752 89
imp 33753 89
imp 10266 33754
imp 33755 89
imp 33756 89
all 33757
imp 33758 89
imp 33759 4215
imp 33740 33760
imp 33721 33761
imp 33697 33762
imp 7529 33763
imp 29879 33764
imp 10186 33765
all 33766
all 33767
all 33768
all 33769
= 33684 394
imp 33771 89
all 33772
imp 33773 89
* 8047 1
= 33775 5
imp 33776 89
all 33777
imp 33778 89
imp 33779 4054
all 33780
imp 33781 89
imp 4053 33782
imp 33783 89
imp 33784 89
imp 33774 33785
imp 33786 89
= 3259 0
imp 33788 2226
= 64 8047
imp 33790 89
imp 13334 33791
imp 33792 89
imp 33793 89
all 33794
imp 33795 89
imp 33788 89
imp 33797 10419
imp 10413 33798
imp 33799 89
imp 33796 33800
imp 33801 89
imp 33802 89
imp 33789 33803
imp 33804 89
imp 33805 89
imp 13320 33806
imp 33807 89
imp 33808 89
all 33809
imp 33810 89
imp 10404 2913
imp 33812 89
imp 33813 89
all 33814
imp 33815 89
imp 2923 10419
imp 10413 33817
imp 33818 89
imp 33816 33819
imp 33820 89
imp 33821 89
imp 2880 33822
imp 33823 89
imp 33824 89
imp 10373 33825
imp 33826 89
imp 33827 89
all 33828
imp 33829 89
imp 10473 4215
imp 33830 33831
imp 33811 33832
imp 33787 33833
imp 2471 33834
imp 33707 33835
imp 10367 33836
all 33837
all 33838
all 33839
all 33840
all 33841
imp 13575 4115
imp 33843 89
imp 33844 89
all 33845
imp 33846 89
imp 4125 13534
imp 13528 33848
imp 33849 89
imp 33847 33850
imp 33851 89
imp 33852 89
imp 4070 33853
imp 33854 89
imp 33855 89
imp 13561 33856
imp 33857 89
imp 33858 89
all 33859
imp 33860 89
imp 13617 2913
imp 33862 89
imp 33863 89
all 33864
imp 33865 89
imp 2923 13534
imp 13528 33867
imp 33868 89
imp 33866 33869
imp 33870 89
imp 33871 89
imp 2880 33872
imp 33873 89
imp 33874 89
imp 13603 33875
imp 33876 89
imp 33877 89
all 33878
imp 33879 89
imp 15303 2676
imp 33881 89
imp 33882 89
all 33883
imp 33884 89
imp 2471 13534
imp 13528 33886
imp 33887 89
imp 33885 33888
imp 33889 89
imp 33890 89
imp 2674 33891
imp 33892 89
imp 33893 89
imp 15289 33894
imp 33895 89
imp 33896 89
all 33897
imp 33898 89
imp 33899 4215
imp 33880 33900
imp 33861 33901
imp 4062 33902
imp 2471 33903
imp 2923 33904
imp 13482 33905
all 33906
all 33907
all 33908
all 33909
all 33910
all 33911
spec 4229 2479 6682
spec 33912 1480 33913
spec 33842 142 33914
spec 33770 394 33915
spec 33675 5 33916
spec 33586 17 33917
spec 33499 127 33918
spec 33412 549 33919
mp 9187 33920 6682
mp 24265 33921 26018
imp 9315 2913
imp 33923 89
imp 33924 89
all 33925
imp 33926 89
imp 33927 10904
imp 33928 89
imp 33929 89
imp 5869 33930
imp 33931 89
imp 33932 89
imp 9282 33933
imp 33934 89
imp 33935 89
all 33936
imp 33937 89
imp 33938 7196
all 33939
imp 33940 89
imp 2270 33941
* 1923 2228
s 33943
= 3258 33944
imp 33945 89
all 33946
imp 33947 89
* 1 33944
+ 33949 394
= 2479 33950
imp 33951 89
all 33952
imp 33953 89
imp 33954 89
imp 33948 33955
imp 33956 89
= 2472 1878
imp 33958 89
all 33959
imp 33960 89
= 2873 2228
imp 33962 89
all 33963
imp 33964 89
* 3411 2479
s 33966
= 7 33967
imp 33968 89
all 33969
imp 33970 89
* 1 33967
+ 33972 5
= 2881 33973
imp 33974 89
all 33975
imp 33976 89
imp 33977 89
imp 33971 33978
imp 33979 89
imp 9792 1579
imp 33981 89
imp 33982 89
all 33983
imp 33984 89
imp 1589 9700
imp 9694 33986
imp 33987 89
imp 33985 33988
imp 33989 89
imp 33990 89
imp 965 33991
imp 33992 89
imp 33993 89
imp 9778 33994
imp 33995 89
imp 33996 89
all 33997
imp 33998 89
imp 33999 7369
all 34000
imp 34001 89
imp 207 34002
imp 34003 89
imp 33980 34004
imp 33965 34005
spec 34006 142 6682
= 3238 1878
imp 34008 89
all 34009
imp 34010 89
= 2472 1923
imp 34012 89
all 34013
imp 34014 89
= 2873 3411
imp 34016 89
all 34017
imp 34018 89
imp 16426 15474
imp 34019 34020
= 4063 17
imp 34022 89
all 34023
imp 34024 89
imp 123 20841
imp 34025 34026
all 34027
spec 140 542 6682
spec 34028 1480 34029
spec 34021 1414 34030
spec 117 542 6682
mp 34015 34031 34032
mp 34011 34033 6682
mp 33961 34007 34034
mp 33957 34035 6682
mp 2270 6682 6682
intro 34037
intro 34038
mp 33942 34036 34039
intro 34040
dne 34041
mp 2270 33922 34042
s 1923
* 34044 2228
s 34045
= 6124 34046
imp 34047 89
all 34048
imp 34049 89
* 1 34046
+ 34051 542
= 2479 34052
imp 34053 89
all 34054
imp 34055 89
imp 34056 89
imp 34050 34057
imp 34058 89
= 6029 2228
imp 34060 89
all 34061
imp 34062 89
= 6124 33967
imp 34064 89
all 34065
imp 34066 89
+ 33972 542
= 2881 34068
imp 34069 89
all 34070
imp 34071 89
imp 34072 89
imp 34067 34073
imp 34074 89
* 5130 2479
s 34076
= 7 34077
imp 34078 89
all 34079
imp 34080 89
* 1 34077
+ 34082 5
= 2881 34083
imp 34084 89
all 34085
imp 34086 89
imp 34087 89
imp 34081 34088
imp 34089 89
imp 2558 868
imp 33327 34091
all 34092
imp 34093 89
imp 2314 34094
imp 34095 89
imp 34096 89
imp 33305 34097
imp 34098 89
imp 34090 34099
imp 34075 34100
imp 34063 34101
= 7197 2479
imp 34103 89
all 34104
imp 34105 89
* 3376 2881
s 34107
= 184 34108
imp 34109 89
all 34110
imp 34111 89
* 1 34108
+ 34113 17
= 3287 34114
imp 34115 89
all 34116
imp 34117 89
imp 34118 89
imp 34112 34119
imp 34120 89
* 24508 2881
s 34122
= 7 34123
imp 34124 89
all 34125
imp 34126 89
* 1 34123
+ 34128 5
= 3287 34129
imp 34130 89
all 34131
imp 34132 89
imp 34133 89
imp 34127 34134
imp 34135 89
imp 33425 3504
all 34137
imp 34138 89
imp 868 34139
imp 34140 89
imp 34141 89
imp 33327 34142
imp 34143 89
imp 34136 34144
imp 34121 34145
imp 34106 34146
all 34147
spec 7488 542 6682
spec 34148 142 34149
spec 34102 394 34150
mp 34011 34151 6682
mp 33957 34152 6682
mp 34059 34153 6682
mp 33314 34043 34154
mp 33291 34155 6682
mp 33271 34156 6682
mp 33252 34157 6682
imp 123 665
imp 1956 34159
all 34160
spec 140 5 6682
spec 34161 1 34162
spec 138 549 34163
imp 24285 206
= 246 3411
imp 34166 89
all 34167
imp 34168 89
= 8 3376
imp 34170 89
all 34171
imp 34172 89
+ 24508 1
= 34174 6256
imp 34175 89
all 34176
imp 34177 89
imp 34178 89
imp 34173 34179
imp 34180 89
imp 34181 89
imp 33184 34182
imp 34183 89
imp 34184 89
all 34185
imp 34186 89
imp 34169 34187
imp 9232 34188
imp 34189 89
imp 34165 34190
imp 34191 89
imp 34192 89
imp 33170 34193
imp 34194 89
imp 34195 136
imp 33356 34196
imp 9685 24741
imp 34198 89
imp 34199 89
all 34200
imp 34201 89
imp 34202 33443
imp 34203 89
imp 34204 89
imp 29733 34205
imp 34206 89
imp 34207 89
imp 9653 34208
imp 34209 89
imp 34210 89
all 34211
imp 34212 89
imp 24659 206
= 246 3376
imp 34215 89
all 34216
imp 34217 89
= 8 5122
imp 34219 89
all 34220
imp 34221 89
+ 24553 1
= 34223 7922
imp 34224 89
all 34225
imp 34226 89
imp 34227 89
imp 34222 34228
imp 34229 89
imp 34230 89
imp 12773 34231
imp 34232 89
imp 34233 89
all 34234
imp 34235 89
imp 34218 34236
imp 9327 34237
imp 34238 89
imp 34214 34239
imp 34240 89
imp 34241 89
imp 12754 34242
imp 34243 89
imp 34244 123
imp 34213 34245
all 34246
imp 9926 2110
imp 34248 89
imp 34249 89
all 34250
imp 34251 89
imp 2013 9889
imp 9882 34253
imp 34254 89
imp 34252 34255
imp 34256 89
imp 34257 89
imp 1977 34258
imp 34259 89
imp 34260 89
imp 9910 34261
imp 34262 89
imp 34263 89
all 34264
imp 34265 89
= 592 9012
imp 34267 89
all 34268
imp 34269 89
imp 34270 89
imp 393 34271
imp 34272 89
imp 34273 89
imp 12995 34274
imp 34275 89
imp 34276 89
all 34277
imp 34278 89
imp 523 34279
imp 9694 34280
imp 34281 89
imp 3956 34282
imp 34283 89
imp 34284 89
imp 12976 34285
imp 34286 89
imp 34287 123
imp 34266 34288
all 34289
all 34290
spec 4310 2479 6682
spec 34291 1480 34292
spec 34247 5 34293
spec 34197 1 34294
mp 33291 34295 6682
mp 33167 34296 6682
mp 123 34164 34297
imp 7490 4069
= 7500 4071
imp 34300 89
all 34301
imp 34302 89
imp 34303 89
imp 7499 34304
imp 34305 89
imp 34306 89
imp 18356 34307
imp 34308 89
imp 34309 89
all 34310
imp 34311 89
imp 7495 34312
imp 9143 34313
imp 34314 89
imp 34299 34315
imp 34316 89
imp 34317 89
imp 18342 34318
imp 34319 89
imp 9223 34182
imp 34321 89
imp 34322 89
all 34323
imp 34324 89
imp 34169 34325
imp 9232 34326
imp 34327 89
imp 24286 34328
imp 34329 89
imp 34330 89
imp 9193 34331
imp 34332 89
= 7632 6256
imp 34334 89
all 34335
imp 34336 89
imp 34337 89
imp 7631 34338
imp 34339 89
imp 34340 89
imp 33184 34341
imp 34342 89
imp 34343 89
all 34344
imp 34345 89
imp 7627 34346
imp 9232 34347
imp 34348 89
imp 8494 34349
imp 34350 89
imp 34351 89
imp 33170 34352
imp 34353 89
imp 34354 123
imp 34333 34355
imp 34063 34356
imp 9315 34231
imp 34358 89
imp 34359 89
all 34360
imp 34361 89
imp 34218 34362
imp 9327 34363
imp 34364 89
imp 24660 34365
imp 34366 89
imp 34367 89
imp 9282 34368
imp 34369 89
= 8626 7922
imp 34371 89
all 34372
imp 34373 89
imp 34374 89
imp 8625 34375
imp 34376 89
imp 34377 89
imp 12773 34378
imp 34379 89
imp 34380 89
all 34381
imp 34382 89
imp 8621 34383
imp 9327 34384
imp 34385 89
imp 8617 34386
imp 34387 89
imp 34388 89
imp 12754 34389
imp 34390 89
imp 34391 123
imp 34370 34392
imp 34106 34393
all 34394
= 7370 127
imp 34396 89
all 34397
imp 34398 89
= 246 5122
imp 34400 89
all 34401
imp 34402 89
= 8 4753
imp 34404 89
all 34405
imp 34406 89
+ 24626 1
= 34408 9012
imp 34409 89
all 34410
imp 34411 89
imp 34412 89
imp 34407 34413
imp 34414 89
imp 34415 89
imp 9792 34416
imp 34417 89
imp 34418 89
all 34419
imp 34420 89
imp 34403 34421
imp 9694 34422
imp 34423 89
imp 24739 34424
imp 34425 89
imp 34426 89
imp 9778 34427
imp 34428 89
imp 34429 34288
imp 34399 34430
all 34431
all 34432
= 3258 9105
imp 34434 89
all 34435
imp 34436 89
imp 34437 89
imp 4247 34438
imp 34439 89
imp 34440 89
imp 9969 34441
imp 34442 89
imp 34443 89
all 34444
imp 34445 89
imp 389 34446
imp 9882 34447
imp 34448 89
imp 2108 34449
imp 34450 89
imp 34451 89
imp 9954 34452
imp 34453 89
= 592 9105
imp 34455 89
all 34456
imp 34457 89
imp 34458 89
imp 393 34459
imp 34460 89
imp 34461 89
imp 13207 34462
imp 34463 89
imp 34464 89
all 34465
imp 34466 89
imp 523 34467
imp 9882 34468
imp 34469 89
imp 3956 34470
imp 34471 89
imp 34472 89
imp 13188 34473
imp 34474 89
imp 34475 123
imp 34454 34476
imp 147 34477
all 34478
all 34479
all 34480
spec 4412 2479 6682
spec 34481 1480 34482
spec 34433 1414 34483
spec 34395 1 34484
spec 34357 549 34485
mp 34011 34486 6682
mp 33167 34487 6682
mp 34320 34488 6682
mp 6028 34298 34489
mp 33218 34158 34490
mp 33940 6682 6682
intro 34492
intro 34493
mp 33942 34036 34494
intro 34495
dne 34496
spec 33939 17 34497
mp 33271 34498 6682
mp 33214 34491 34499
mp 19873 6682 34500
intro 34501
gen 34502
mp 33169 33210 34503
intro 34504
dne 34505
mp 19859 6682 34506
intro 34507
gen 34508
mp 33101 33125 34509
intro 34510
dne 34511
mp 6060 6682 34512
intro 34513
gen 34514
mp 33056 33080 34515
intro 34516
dne 34517
intro 34518
gen 34519
mp 32961 33054 34520
intro 34521
mp 32964 6682 34522
intro 34523
gen 34524
mp 32370 32387 34525
intro 34526
dne 34527
intro 34528
intro 34529
gen 34530
intro 34531
gen 34532
mp 32720 32959 34533
spec 32715 17 34534
spec 32704 5 34535
mp 20689 34536 20724
mp 499 34537 6682
intro 34538
intro 34539
intro 34540
intro 34541
intro 34542
gen 34543
gen 34544
gen 34545
gen 34546
gen 34547
gen 34548
mp 4491 32678 34549
intro 34550
imp 1975 89
imp 1908 89
all 34553
imp 4435 89
all 34555
imp 34556 89
spec 1617 142 6682
spec 34557 5 34558
imp 4247 147
imp 2783 34560
imp 19018 34561
imp 2458 34562
imp 6123 6619
imp 8508 34564
imp 19090 34565
imp 2922 34566
all 34567
imp 19022 405
imp 6449 34569
imp 19126 34570
imp 4124 34571
all 34572
all 34573
imp 8704 4283
imp 19178 34575
imp 6307 34576
all 34577
all 34578
all 34579
spec 4290 394 6682
spec 34580 127 34581
spec 34574 5 34582
spec 34568 17 34583
spec 34563 1 34584
imp 2224 89
imp 21609 89
imp 34587 6085
spec 589 394 6682
spec 34588 51 34589
mp 34586 34590 6682
mp 2269 34585 34591
mp 18984 34592 6682
mp 1908 34593 6682
imp 12415 123
imp 6060 34595
spec 140 1 6682
spec 139 142 34597
spec 34596 127 34598
imp 2783 6123
imp 20421 34600
imp 19043 34601
imp 6081 34602
imp 19506 6037
imp 34604 89
imp 34605 89
all 34606
imp 34607 89
imp 5844 34608
imp 2922 34609
imp 34610 89
imp 8196 34611
imp 34612 89
imp 34613 89
imp 19491 34614
imp 34615 89
imp 8508 19022
imp 20072 34617
imp 34616 34618
imp 5844 34619
all 34620
imp 6449 6028
imp 405 34622
imp 19993 34623
imp 7192 34624
all 34625
all 34626
imp 8704 393
imp 405 34628
imp 19178 34629
imp 389 34630
all 34631
all 34632
all 34633
spec 4330 394 6682
spec 34634 142 34635
spec 34627 17 34636
spec 34621 17 34637
spec 34603 1 34638
mp 4234 34639 31918
mp 18971 34640 6682
mp 20689 34641 20724
mp 1908 34642 6682
mp 4247 34599 34643
mp 6163 34644 6682
mp 393 34594 34645
mp 132 6682 34646
intro 34647
gen 34648
mp 34554 34559 34649
intro 34650
dne 34651
mp 123 6682 34652
intro 34653
imp 6606 206
imp 2224 34655
= 695 1689
imp 34657 89
all 34658
imp 34659 89
imp 34660 89
imp 294 34661
imp 34662 89
imp 34663 89
imp 8508 34664
imp 34665 89
imp 34666 89
all 34667
imp 34668 89
imp 255 34669
imp 2458 34670
imp 34671 89
imp 987 34672
imp 34673 89
imp 34674 89
imp 8493 34675
imp 34676 89
imp 34677 206
imp 2476 34678
all 34679
spec 4325 142 6682
spec 34680 127 34681
spec 34656 5 34682
mp 1975 34683 6682
mp 4369 34684 6682
subst 797 5 0 34685 8006
subst 219 0 5 34686 8814
mp 123 6682 34687
intro 34688
mp 34552 34654 34689
intro 34690
dne 34691
mp 123 6682 34692
intro 34693
= 246 1619
imp 34695 89
all 34696
imp 34697 89
imp 34698 89
imp 749 34699
imp 34700 89
imp 34701 89
imp 1908 34702
imp 34703 89
imp 34704 89
all 34705
imp 34706 89
imp 3854 34707
imp 1877 34708
imp 34709 89
imp 2190 34710
imp 34711 89
imp 34712 89
imp 2054 34713
imp 34714 89
= 246 1449
imp 34716 89
all 34717
imp 34718 89
imp 34719 89
imp 749 34720
imp 34721 89
imp 34722 89
imp 4435 34723
imp 34724 89
imp 34725 89
all 34726
imp 34727 89
imp 3854 34728
imp 2269 34729
imp 34730 89
imp 3991 34731
imp 34732 89
imp 34733 89
imp 4421 34734
imp 34735 89
imp 34736 206
spec 4355 142 6682
spec 34737 5 34738
= 184 1449
imp 34740 89
all 34741
imp 34742 89
imp 34743 89
imp 219 34744
imp 34745 89
imp 34746 89
imp 2783 34747
imp 34748 89
imp 34749 89
all 34750
imp 34751 89
imp 259 34752
imp 2269 34753
imp 34754 89
imp 20893 34755
imp 34756 89
imp 34757 89
imp 2769 34758
imp 34759 89
subst 34760 127 0 6682 6682
mp 34715 34739 34761
subst 797 5 0 34762 8006
subst 219 0 5 34763 8814
mp 123 6682 34764
intro 34765
mp 2013 34694 34766
intro 34767
dne 34768
intro 34769
intro 34770
intro 34771
gen 34772
gen 34773
gen 34774
gen 34775
gen 34776
mp 4413 34551 34777
intro 34778
mp 4350 6682 6682
intro 34780
intro 34781
mp 4352 6682 34782
intro 34783
dne 34784
mp 3991 6682 6682
intro 34786
intro 34787
mp 4349 34785 34788
intro 34789
dne 34790
mp 2189 34791 16589
intro 34792
gen 34793
gen 34794
mp 4356 34779 34795
intro 34796
imp 2258 6132
imp 34798 89
imp 34799 89
all 34800
imp 34801 89
imp 4234 34802
imp 2269 34803
imp 34804 89
imp 2227 34805
imp 34806 89
imp 34807 89
imp 2225 34808
imp 34809 89
imp 1908 4247
imp 5933 34811
imp 34810 34812
imp 4234 34813
imp 2269 34814
imp 5631 19030
imp 34816 89
imp 34817 89
all 34818
imp 34819 89
imp 6081 34820
imp 2458 34821
imp 34822 89
imp 19492 34823
imp 34824 89
imp 34825 89
imp 5617 34826
imp 34827 89
imp 4435 6123
imp 20072 34829
imp 34828 34830
imp 6081 34831
imp 2458 34832
all 34833
imp 2958 6037
imp 34835 89
imp 34836 89
all 34837
imp 34838 89
imp 5844 34839
imp 2922 34840
imp 34841 89
imp 5851 34842
imp 34843 89
imp 34844 89
imp 2944 34845
imp 34846 89
imp 405 34617
imp 34847 34848
imp 5844 34849
imp 2922 34850
all 34851
all 34852
imp 4194 7826
imp 34854 89
imp 34855 89
all 34856
imp 34857 89
imp 389 34858
imp 4124 34859
imp 34860 89
imp 1977 34861
imp 34862 89
imp 34863 89
imp 4180 34864
imp 34865 89
imp 6449 393
imp 405 34867
imp 34866 34868
imp 389 34869
imp 4124 34870
all 34871
all 34872
all 34873
spec 4320 142 6682
spec 34874 127 34875
spec 34853 17 34876
spec 34834 5 34877
spec 34815 1 34878
imp 12415 89
imp 34880 5991
spec 589 142 6682
spec 34881 51 34882
mp 34552 34883 6682
mp 1877 34879 34884
mp 389 34885 6682
mp 4268 34886 6682
mp 405 34887 6682
mp 1774 34888 6682
mp 393 6682 34889
intro 34890
imp 1371 1547
all 34892
all 34893
imp 34894 1650
imp 34895 89
imp 34896 89
imp 1367 34897
imp 34898 89
imp 34899 89
all 34900
imp 34901 89
imp 34902 89
all 34903
imp 34904 89
imp 1371 1894
all 34906
all 34907
imp 34908 1650
imp 34909 89
imp 34910 89
imp 1367 34911
imp 34912 89
imp 34913 89
all 34914
imp 34915 89
imp 34916 89
all 34917
imp 34918 89
imp 34919 1112
spec 1663 142 6682
spec 34920 1 34921
imp 541 1894
all 34923
all 34924
= 592 12351
imp 34926 89
all 34927
imp 34928 89
+ 12356 142
= 17 34930
imp 34931 89
all 34932
imp 34933 89
imp 34934 89
imp 34929 34935
imp 34936 89
imp 34937 89
imp 34925 34938
imp 34939 89
imp 34940 89
imp 1367 34941
imp 34942 89
imp 34943 89
all 34944
imp 34945 89
imp 34946 89
all 34947
imp 34948 89
spec 750 5 6682
spec 34656 17 34682
mp 1975 34951 6682
mp 4268 34952 6682
subst 136 17 0 34953 6682
mp 32336 34950 34954
subst 34949 5 0 34955 6682
mp 34905 34922 34956
subst 1114 1 51 34957 6841
subst 4247 51 1 34958 6682
mp 393 6682 34959
intro 34960
mp 34552 34891 34961
intro 34962
dne 34963
intro 34964
intro 34965
intro 34966
intro 34967
gen 34968
gen 34969
gen 34970
gen 34971
gen 34972
mp 4331 34797 34973
intro 34974
mp 3717 6682 6682
intro 34976
intro 34977
mp 3738 6682 34978
intro 34979
dne 34980
mp 2187 34981 6682
intro 34982
intro 34983
gen 34984
gen 34985
gen 34986
mp 4326 34975 34987
intro 34988
imp 6606 6598
imp 4234 34990
imp 2269 34991
imp 34677 34669
imp 255 34993
imp 2458 34994
all 34995
spec 3744 142 6682
spec 34996 127 34997
spec 34992 17 34998
mp 1877 34999 6682
mp 389 35000 6682
mp 4268 35001 6682
spec 138 142 34163
imp 1897 1743
imp 35004 89
imp 35005 89
imp 1367 35006
imp 35007 89
imp 35008 89
all 35009
imp 35010 89
imp 35011 89
all 35012
imp 35013 89
imp 2772 5479
imp 35015 89
imp 35016 89
imp 1367 35017
imp 35018 89
imp 35019 89
all 35020
imp 35021 89
imp 35022 89
all 35023
imp 35024 89
imp 2258 136
imp 35025 35026
imp 6490 35027
imp 5844 35028
imp 2498 4850
imp 35030 89
imp 35031 89
imp 1367 35032
imp 35033 89
imp 35034 89
all 35035
imp 35036 89
imp 35037 89
all 35038
imp 35039 89
imp 5631 123
imp 35040 35041
imp 8899 35042
imp 7192 35043
all 35044
imp 19495 3427
imp 35046 89
imp 35047 89
imp 1367 35048
imp 35049 89
imp 35050 89
all 35051
imp 35052 89
imp 35053 89
all 35054
imp 35055 89
imp 2992 123
imp 35056 35057
imp 19917 35058
imp 7365 35059
all 35060
all 35061
imp 4183 1844
imp 35063 89
imp 35064 89
imp 1367 35065
imp 35066 89
imp 35067 89
all 35068
imp 35069 89
imp 35070 89
all 35071
imp 35072 89
imp 7755 123
imp 35073 35074
imp 147 35075
imp 7495 35076
all 35077
all 35078
all 35079
spec 4242 394 6682
spec 35080 17 35081
spec 35062 127 35082
spec 35045 5 35083
spec 35029 1 35084
spec 16658 394 16659
mp 16656 35086 20403
mp 2269 35087 6682
mp 6081 35085 35088
mp 5933 35089 6682
mp 35014 35090 6682
mp 2004 35091 6682
mp 123 35003 35092
mp 4247 35093 6682
intro 35094
mp 4251 6682 6682
intro 35096
intro 35097
mp 4253 6682 35098
intro 35099
dne 35100
mp 4251 35095 35101
intro 35102
mp 4247 6682 6682
intro 35104
intro 35105
mp 4253 6682 35106
intro 35107
dne 35108
mp 4247 35103 35109
intro 35110
mp 4254 6682 6682
intro 35112
intro 35113
mp 4256 6682 35114
intro 35115
dne 35116
mp 4254 35111 35117
intro 35118
mp 2004 6682 6682
intro 35120
intro 35121
mp 4256 6682 35122
intro 35123
dne 35124
mp 2004 35119 35125
intro 35126
mp 4257 35127 6682
mp 20072 6682 35128
intro 35129
gen 35130
mp 4259 35002 35131
intro 35132
dne 35133
intro 35134
intro 35135
intro 35136
intro 35137
intro 35138
gen 35139
gen 35140
gen 35141
gen 35142
gen 35143
mp 4321 34989 35144
intro 35145
imp 2004 89
all 35147
spec 34557 17 34558
imp 6123 6163
imp 2258 35150
imp 19043 35151
imp 2458 35152
imp 19022 20072
imp 8508 35154
imp 34616 35155
imp 2922 35156
all 35157
imp 6449 20643
imp 19993 35159
imp 4124 35160
all 35161
all 35162
spec 34580 142 34581
spec 35163 17 35164
spec 35158 127 35165
spec 35153 1 35166
mp 2269 35167 34591
mp 18971 35168 6682
mp 2004 35169 6682
spec 1142 1 6682
spec 1141 142 35171
spec 396 5 6682
= 2005 394
imp 35174 89
imp 2258 35175
imp 35176 89
imp 35177 89
all 35178
imp 35179 89
imp 32395 89
imp 2270 35181
imp 2269 35182
imp 35183 89
imp 35180 35184
imp 35185 89
imp 35186 89
imp 2227 35187
imp 35188 89
imp 35189 89
imp 2225 35190
imp 35191 89
= 1719 542
imp 35193 89
imp 5631 35194
imp 35195 89
imp 35196 89
all 35197
imp 35198 89
= 2517 127
imp 35200 89
all 35201
imp 35202 89
imp 35203 89
imp 2471 35204
imp 2458 35205
imp 35206 89
imp 35199 35207
imp 35208 89
imp 35209 89
imp 19492 35210
imp 35211 89
imp 35212 89
imp 5617 35213
imp 35214 89
imp 2258 35174
imp 35215 35216
imp 28101 27356
imp 35218 89
imp 35219 89
all 35220
imp 35221 89
imp 35222 27369
imp 35223 89
imp 35224 89
imp 20319 35225
imp 35226 89
imp 35227 89
imp 28090 35228
imp 35229 89
imp 5631 2675
imp 35230 35231
all 35232
= 2005 720
imp 35234 89
imp 4194 35235
imp 35236 89
imp 35237 89
all 35238
imp 35239 89
= 4126 17
imp 35241 89
all 35242
imp 35243 89
imp 35244 89
imp 4125 35245
imp 4124 35246
imp 35247 89
imp 35240 35248
imp 35249 89
imp 35250 89
imp 7247 35251
imp 35252 89
imp 35253 89
imp 4180 35254
imp 35255 89
imp 2992 2912
imp 35256 35257
all 35258
all 35259
imp 8668 2007
imp 35261 89
imp 35262 89
all 35263
imp 35264 89
= 6308 17
imp 35266 89
all 35267
imp 35268 89
imp 35269 89
imp 2013 35270
imp 6307 35271
imp 35272 89
imp 35265 35273
imp 35274 89
imp 35275 89
imp 1977 35276
imp 35277 89
imp 35278 89
imp 8654 35279
imp 35280 89
imp 7755 1578
imp 35281 35282
all 35283
all 35284
all 35285
spec 2035 394 6682
spec 35286 142 35287
spec 35260 127 35288
spec 35233 5 35289
spec 35217 1 35290
mp 35192 35291 6682
mp 2004 35292 6682
mp 2109 35173 35293
intro 35294
mp 398 35172 35295
mp 2270 35296 6682
mp 4247 35170 35297
mp 147 6682 35298
intro 35299
gen 35300
mp 35148 35149 35301
intro 35302
dne 35303
mp 132 6682 35304
intro 35305
imp 2004 2192
imp 35307 89
imp 35308 89
all 35309
imp 35310 89
imp 35311 31682
imp 35312 89
imp 35313 89
imp 8819 35314
imp 35315 89
imp 35316 89
imp 1976 35317
imp 35318 89
imp 2258 2192
imp 35320 89
imp 35321 89
all 35322
imp 35323 89
imp 2198 2315
imp 2269 35325
imp 35326 89
imp 35324 35327
imp 35328 89
imp 35329 89
imp 20529 35330
imp 35331 89
imp 35332 89
imp 2225 35333
imp 35334 89
imp 35335 1054
imp 2710 2192
imp 35337 89
imp 35338 89
all 35339
imp 35340 89
imp 35341 8827
imp 35342 89
imp 35343 89
imp 2190 35344
imp 35345 89
imp 35346 89
imp 2696 35347
imp 35348 89
imp 35349 796
all 35350
spec 2213 142 6682
spec 35351 17 35352
spec 35336 1 35353
= 2005 5
imp 35355 89
imp 2258 35356
imp 35357 89
imp 35358 89
all 35359
imp 35360 89
imp 207 35181
imp 2269 35362
imp 35363 89
imp 35361 35364
imp 35365 89
imp 35366 89
imp 20936 35367
imp 35368 89
imp 35369 89
imp 2225 35370
imp 35371 89
subst 35372 127 0 6682 6682
mp 35319 35354 35373
subst 777 17 0 35374 20622
spec 112 5 6682
subst 294 0 17 35375 35376
mp 132 6682 35377
intro 35378
mp 2013 35306 35379
intro 35380
dne 35381
mp 132 6682 35382
intro 35383
imp 2258 2305
imp 35385 89
imp 35386 89
all 35387
imp 35388 89
imp 35389 2318
imp 35390 89
imp 35391 89
imp 2227 35392
imp 35393 89
imp 35394 89
imp 2225 35395
imp 35396 89
imp 35397 2225
imp 5529 2696
all 35399
imp 2992 1579
imp 35401 89
imp 35402 89
all 35403
imp 35404 89
imp 1589 2929
imp 2922 35406
imp 35407 89
imp 35405 35408
imp 35409 89
imp 35410 89
imp 965 35411
imp 35412 89
imp 35413 89
imp 2978 35414
imp 35415 89
imp 35416 2978
all 35417
all 35418
spec 2218 142 6682
spec 35419 127 35420
spec 35400 17 35421
spec 35398 1 35422
mp 2752 35423 6682
mp 1975 35424 6682
subst 777 17 0 35425 20622
subst 294 0 17 35426 35376
mp 132 6682 35427
intro 35428
mp 34552 35384 35429
intro 35430
dne 35431
mp 132 6682 35432
intro 35433
gen 35434
mp 2754 6682 35435
intro 35436
dne 35437
intro 35438
intro 35439
gen 35440
gen 35441
gen 35442
gen 35443
mp 4311 35146 35444
intro 35445
imp 3456 89
imp 4272 89
imp 35448 393
spec 1177 17 6682
spec 35449 5 35450
imp 123 21391
imp 31562 35452
spec 22570 1 22571
spec 35453 127 35454
imp 1908 21391
imp 1249 35456
imp 34810 35457
imp 4234 35458
imp 2269 35459
imp 4435 8929
imp 31562 35461
imp 34828 35462
imp 6081 35463
imp 2458 35464
all 35465
imp 8508 21567
imp 3456 35467
imp 34847 35468
imp 5844 35469
imp 2922 35470
all 35471
all 35472
imp 6449 4272
imp 3456 35474
imp 34866 35475
imp 389 35476
imp 4124 35477
all 35478
all 35479
all 35480
spec 4281 142 6682
spec 35481 127 35482
spec 35473 17 35483
spec 35466 5 35484
spec 35460 1 35485
mp 1877 35486 6682
spec 16649 1 16650
spec 16648 127 35488
imp 1908 259
imp 4435 259
all 35491
spec 3779 142 6682
mp 1877 25411 6682
mp 4234 35493 35494
spec 35492 5 35495
spec 35490 1 35496
mp 1774 35497 6682
mp 259 35489 35498
mp 393 35499 6682
mp 389 35487 35500
mp 4268 35501 6682
mp 3456 35502 6682
mp 1774 35503 6682
mp 4272 35455 35504
mp 393 35505 6682
mp 22556 22557 35506
intro 35507
mp 35447 35451 35508
intro 35509
intro 35510
intro 35511
intro 35512
gen 35513
gen 35514
gen 35515
gen 35516
gen 35517
mp 4291 35446 35518
intro 35519
+ 1619 1
= 35521 17
imp 35522 89
all 35523
imp 35524 89
= 6124 21997
imp 35526 89
all 35527
imp 35528 89
= 22007 5
imp 35530 89
all 35531
imp 35532 89
imp 35533 8929
imp 35529 35534
* 1 394
spec 28670 35536 28671
spec 35535 5 35537
mp 4251 35538 6682
imp 24011 1894
all 35540
all 35541
* 127 720
s 35543
+ 35544 1
= 35545 24017
imp 35546 89
all 35547
imp 35548 89
+ 24022 35543
= 17 35550
imp 35551 89
all 35552
imp 35553 89
imp 35554 89
imp 35549 35555
imp 35556 89
imp 35557 89
imp 35542 35558
imp 35559 89
imp 35560 89
imp 1367 35561
imp 35562 89
imp 35563 89
all 35564
imp 35565 89
imp 35566 89
all 35567
imp 35568 89
= 184 3376
imp 35570 89
all 35571
imp 35572 89
imp 35573 2244
all 35574
all 35575
* 142 1414
s 35577
+ 35578 1
* 34044 5
s 35580
= 35579 35581
imp 35582 89
all 35583
imp 35584 89
* 1 35581
+ 35586 35577
= 17 35587
imp 35588 89
all 35589
imp 35590 89
imp 35591 89
imp 35585 35592
imp 35593 89
imp 35594 89
imp 35576 35595
imp 35596 89
imp 35597 89
imp 1367 35598
imp 35599 89
imp 35600 89
all 35601
imp 35602 89
imp 35603 89
all 35604
imp 35605 89
imp 2783 35533
imp 35606 35607
imp 6485 35608
imp 5844 35609
imp 5126 2495
all 35611
all 35612
= 592 5132
imp 35614 89
all 35615
imp 35616 89
+ 5137 142
= 17 35618
imp 35619 89
all 35620
imp 35621 89
imp 35622 89
imp 35617 35623
imp 35624 89
imp 35625 89
imp 35613 35626
imp 35627 89
imp 35628 89
imp 1367 35629
imp 35630 89
imp 35631 89
all 35632
imp 35633 89
imp 35634 89
all 35635
imp 35636 89
imp 2509 123
imp 35637 35638
imp 8894 35639
imp 7192 35640
all 35641
imp 24504 2897
all 35643
all 35644
= 592 24510
imp 35646 89
all 35647
imp 35648 89
+ 24515 142
= 17 35650
imp 35651 89
all 35652
imp 35653 89
imp 35654 89
imp 35649 35655
imp 35656 89
imp 35657 89
imp 35645 35658
imp 35659 89
imp 35660 89
imp 1367 35661
imp 35662 89
imp 35663 89
all 35664
imp 35665 89
imp 35666 89
all 35667
imp 35668 89
imp 35669 35057
imp 22938 35670
imp 7365 35671
all 35672
all 35673
spec 35080 313 35081
spec 35674 17 35675
spec 35642 35536 35676
spec 35610 5 35677
mp 6081 35678 35088
mp 1249 35679 6682
* 127 1414
s 35681
+ 35682 1
= 35683 35581
imp 35684 89
all 35685
imp 35686 89
+ 35586 35681
= 17 35688
imp 35689 89
all 35690
imp 35691 89
imp 35692 89
imp 35687 35693
imp 35694 89
imp 35695 89
imp 35576 35696
imp 35697 89
imp 35698 89
imp 1367 35699
imp 35700 89
imp 35701 89
all 35702
imp 35703 89
imp 35704 89
all 35705
imp 35706 89
imp 2258 35707
imp 1484 2495
all 35709
all 35710
* 127 1878
s 35712
+ 35713 1
= 35714 1493
imp 35715 89
all 35716
imp 35717 89
+ 1498 35712
= 17 35719
imp 35720 89
all 35721
imp 35722 89
imp 35723 89
imp 35718 35724
imp 35725 89
imp 35726 89
imp 35711 35727
imp 35728 89
imp 35729 89
imp 1367 35730
imp 35731 89
imp 35732 89
all 35733
imp 35734 89
imp 35735 89
all 35736
imp 35737 89
imp 8508 35738
all 35739
spec 1521 394 6682
spec 35740 127 35741
spec 35708 1 35742
mp 2004 35743 6682
mp 35569 35680 35744
mp 35014 35745 6682
mp 35525 35539 35746
intro 35747
mp 4251 35748 35101
intro 35749
mp 4247 35750 35109
intro 35751
mp 4254 35752 35117
intro 35753
mp 2004 35754 35125
intro 35755
mp 4257 35756 6682
mp 31562 6682 35757
intro 35758
gen 35759
mp 4259 35002 35760
intro 35761
dne 35762
intro 35763
intro 35764
intro 35765
intro 35766
intro 35767
gen 35768
gen 35769
gen 35770
gen 35771
gen 35772
mp 4282 35520 35773
intro 35774
imp 207 136
imp 845 35776
spec 1142 5 6682
spec 35777 1 35778
imp 1922 12297
imp 35780 89
imp 35781 89
imp 1367 35782
imp 35783 89
imp 35784 89
all 35785
imp 35786 89
imp 35787 89
all 35788
imp 35789 89
imp 2004 845
imp 35790 35791
imp 6163 35792
imp 5079 3427
imp 35794 89
imp 35795 89
imp 1367 35796
imp 35797 89
imp 35798 89
all 35799
imp 35800 89
imp 35801 89
all 35802
imp 35803 89
imp 2258 868
imp 35804 35805
imp 8994 35806
all 35807
imp 29555 6742
imp 35809 89
imp 35810 89
imp 1367 35811
imp 35812 89
imp 35813 89
all 35814
imp 35815 89
imp 35816 89
all 35817
imp 35818 89
imp 2710 868
imp 35819 35820
imp 19852 35821
all 35822
all 35823
imp 2947 1844
imp 35825 89
imp 35826 89
imp 1367 35827
imp 35828 89
imp 35829 89
all 35830
imp 35831 89
imp 35832 89
all 35833
imp 35834 89
imp 2992 868
imp 35835 35836
imp 147 35837
all 35838
all 35839
all 35840
spec 1862 142 6682
spec 35841 127 35842
spec 35824 17 35843
spec 35808 5 35844
spec 35793 1 35845
mp 147 35846 6682
mp 1855 35847 6682
mp 1577 35848 6682
mp 868 35779 35849
imp 2004 259
mp 4234 35493 6682
spec 35492 17 35852
spec 35851 1 35853
mp 1577 35854 6682
mp 259 6718 35855
mp 6714 35856 6842
intro 35857
mp 207 35850 35858
intro 35859
intro 35860
intro 35861
intro 35862
gen 35863
gen 35864
gen 35865
gen 35866
gen 35867
mp 4243 35775 35868
intro 35869
imp 2462 298
imp 4038 35871
all 35872
imp 35873 89
imp 2863 35874
imp 35875 89
imp 35876 89
imp 2462 35877
imp 35878 89
imp 35879 89
all 35880
imp 6241 816
all 35882
imp 35883 89
imp 298 35884
imp 35885 89
imp 35886 89
imp 4038 35887
imp 35888 89
imp 35889 89
all 35890
imp 35891 89
spec 1094 542 6682
spec 35892 394 35893
imp 33012 89
all 35895
imp 33035 89
all 35897
imp 35898 89
spec 1612 720 6682
spec 35899 1 35900
= 5261 0
imp 35902 796
= 64 24169
imp 35904 89
imp 9041 35905
imp 35906 89
imp 35907 89
all 35908
imp 35909 89
imp 35902 89
imp 35911 9056
imp 9050 35912
imp 35913 89
imp 35910 35914
imp 35915 89
imp 35916 89
imp 35903 35917
imp 35918 89
imp 35919 89
imp 9011 35920
imp 35921 89
imp 35922 89
all 35923
imp 35924 89
imp 35925 89
all 35926
spec 33078 5270 33079
imp 9087 89
= 5845 15085
= 17185 15210
= 394 549
imp 35931 35932
= 17199 13
= 542 5
imp 35934 35935
all 35936
spec 46 142 6682
spec 35937 542 35938
spec 35933 394 35939
= 4695 1
= 27138 1
spec 16475 394 16476
imp 9010 2879
imp 7490 2879
imp 6207 9027
all 35946
all 35947
imp 35948 6226
imp 35949 89
imp 35950 89
imp 1367 35951
imp 35952 89
imp 35953 89
all 35954
imp 35955 89
imp 35956 89
all 35957
imp 35958 89
imp 35959 7523
imp 35960 89
imp 35961 89
all 35962
imp 35963 89
imp 7529 9056
imp 9050 35965
imp 35966 89
imp 35964 35967
imp 35968 89
imp 35969 89
imp 35945 35970
imp 35971 89
imp 35972 89
imp 35944 35973
imp 35974 89
imp 35975 89
all 35976
imp 35977 89
imp 9010 4069
imp 7622 4069
imp 4749 9027
all 35981
all 35982
imp 35983 10849
imp 35984 89
imp 35985 89
imp 1367 35986
imp 35987 89
imp 35988 89
all 35989
imp 35990 89
imp 35991 89
all 35992
imp 35993 89
imp 35994 33646
imp 35995 89
imp 35996 89
all 35997
imp 35998 89
imp 10175 9056
imp 9050 36000
imp 36001 89
imp 35999 36002
imp 36003 89
imp 36004 89
imp 35980 36005
imp 36006 89
imp 36007 89
imp 35979 36008
imp 36009 89
imp 36010 89
all 36011
imp 36012 89
= 24169 0
imp 36014 776
= 64 24351
imp 36016 89
imp 14813 36017
imp 36018 89
imp 36019 89
all 36020
imp 36021 89
imp 36014 89
imp 36023 9149
imp 9143 36024
imp 36025 89
imp 36022 36026
imp 36027 89
imp 36028 89
imp 36015 36029
imp 36030 89
imp 36031 89
imp 14799 36032
imp 36033 89
imp 36034 89
all 36035
imp 36036 89
imp 9103 7360
imp 8616 7360
imp 3291 9120
all 36040
all 36041
imp 36042 12444
imp 36043 89
imp 36044 89
imp 1367 36045
imp 36046 89
imp 36047 89
all 36048
imp 36049 89
imp 36050 89
all 36051
imp 36052 89
imp 36053 9611
imp 36054 89
imp 36055 89
all 36056
imp 36057 89
imp 9617 9149
imp 9143 36059
imp 36060 89
imp 36058 36061
imp 36062 89
imp 36063 89
imp 36039 36064
imp 36065 89
imp 36066 89
imp 36038 36067
imp 36068 89
imp 36069 89
all 36070
imp 36071 89
imp 9134 33646
imp 36073 89
imp 36074 89
all 36075
imp 36076 89
imp 10175 9149
imp 9143 36078
imp 36079 89
imp 36077 36080
imp 36081 89
imp 36082 89
imp 7623 36083
imp 36084 89
imp 36085 89
imp 9104 36086
imp 36087 89
imp 36088 89
all 36089
imp 36090 89
= 5 2472
imp 36091 36092
imp 36072 36093
imp 36037 36094
= 24351 0
imp 36096 1054
= 64 24392
imp 36098 89
imp 18139 36099
imp 36100 89
imp 36101 89
all 36102
imp 36103 89
imp 36096 89
imp 36105 9238
imp 9232 36106
imp 36107 89
imp 36104 36108
imp 36109 89
imp 36110 89
imp 36097 36111
imp 36112 89
imp 36113 89
imp 18125 36114
imp 36115 89
imp 36116 89
all 36117
imp 36118 89
imp 9722 776
imp 18091 9752
imp 36121 89
imp 36122 89
all 36123
imp 36124 89
imp 9758 9238
imp 9232 36126
imp 36127 89
imp 36125 36128
imp 36129 89
imp 36130 89
imp 36120 36131
imp 36132 89
imp 36133 89
imp 18077 36134
imp 36135 89
imp 36136 89
all 36137
imp 36138 89
imp 8616 796
imp 9223 9611
imp 36141 89
imp 36142 89
all 36143
imp 36144 89
imp 9617 9238
imp 9232 36146
imp 36147 89
imp 36145 36148
imp 36149 89
imp 36150 89
imp 36140 36151
imp 36152 89
imp 36153 89
imp 9193 36154
imp 36155 89
imp 36156 89
all 36157
imp 36158 89
imp 36159 2727
imp 36139 36160
imp 36119 36161
all 36162
= 24392 0
imp 36164 1054
= 64 24441
imp 36166 89
imp 10896 36167
imp 36168 89
imp 36169 89
all 36170
imp 36171 89
imp 36164 89
imp 36173 9334
imp 9327 36174
imp 36175 89
imp 36172 36176
imp 36177 89
imp 36178 89
imp 36165 36179
imp 36180 89
imp 36181 89
imp 10882 36182
imp 36183 89
imp 36184 89
all 36185
imp 36186 89
imp 9556 9928
imp 36188 89
imp 36189 89
all 36190
imp 36191 89
imp 9934 9334
imp 9327 36193
imp 36194 89
imp 36192 36195
imp 36196 89
imp 36197 89
imp 9912 36198
imp 36199 89
imp 36200 89
imp 9542 36201
imp 36202 89
imp 36203 89
all 36204
imp 36205 89
imp 9315 9752
imp 36207 89
imp 36208 89
all 36209
imp 36210 89
imp 9758 9334
imp 9327 36212
imp 36213 89
imp 36211 36214
imp 36215 89
imp 36216 89
imp 18225 36217
imp 36218 89
imp 36219 89
imp 9282 36220
imp 36221 89
imp 36222 89
all 36223
imp 36224 89
imp 36225 2727
imp 36206 36226
imp 36187 36227
all 36228
all 36229
* 3287 142
= 36231 0
imp 36232 1054
* 3250 394
= 64 36234
imp 36235 89
imp 12495 36236
imp 36237 89
imp 36238 89
all 36239
imp 36240 89
imp 36232 89
imp 36242 9700
imp 9694 36243
imp 36244 89
imp 36241 36245
imp 36246 89
imp 36247 89
imp 36233 36248
imp 36249 89
imp 36250 89
imp 12481 36251
imp 36252 89
imp 36253 89
all 36254
imp 36255 89
imp 9685 10105
imp 36257 89
imp 36258 89
all 36259
imp 36260 89
imp 10111 9700
imp 9694 36262
imp 36263 89
imp 36261 36264
imp 36265 89
imp 36266 89
imp 10089 36267
imp 36268 89
imp 36269 89
imp 9653 36270
imp 36271 89
imp 36272 89
all 36273
imp 36274 89
imp 9792 2305
imp 36276 89
imp 36277 89
all 36278
imp 36279 89
imp 2270 9700
imp 9694 36281
imp 36282 89
imp 36280 36283
imp 36284 89
imp 36285 89
imp 2289 36286
imp 36287 89
imp 36288 89
imp 9778 36289
imp 36290 89
imp 36291 89
all 36292
imp 36293 89
imp 36294 2727
imp 36275 36295
imp 36256 36296
all 36297
all 36298
all 36299
imp 207 36300
imp 10175 36301
imp 9098 36302
imp 9870 2654
imp 36304 89
imp 36305 89
all 36306
imp 36307 89
imp 2623 9889
imp 9882 36309
imp 36310 89
imp 36308 36311
imp 36312 89
imp 36313 89
imp 2652 36314
imp 36315 89
imp 36316 89
imp 9837 36317
imp 36318 89
imp 36319 89
all 36320
imp 36321 89
imp 9926 2676
imp 36323 89
imp 36324 89
all 36325
imp 36326 89
imp 2471 9889
imp 9882 36328
imp 36329 89
imp 36327 36330
imp 36331 89
imp 36332 89
imp 2674 36333
imp 36334 89
imp 36335 89
imp 9910 36336
imp 36337 89
imp 36338 89
all 36339
imp 36340 89
imp 9969 2305
imp 36342 89
imp 36343 89
all 36344
imp 36345 89
imp 2270 9889
imp 9882 36347
imp 36348 89
imp 36346 36349
imp 36350 89
imp 36351 89
imp 2289 36352
imp 36353 89
imp 36354 89
imp 9954 36355
imp 36356 89
imp 36357 89
all 36358
imp 36359 89
imp 36360 2727
imp 36341 36361
imp 36322 36362
all 36363
all 36364
all 36365
imp 207 36366
imp 1135 36367
imp 9187 36368
all 36369
spec 2738 1878 6682
spec 36370 1414 36371
spec 36303 720 36372
mp 9005 36373 6682
mp 7529 36374 6682
mp 7399 36375 6682
spec 36230 1 36376
spec 36163 542 36377
spec 36095 394 36378
mp 35925 36379 6682
mp 36013 36380 6682
mp 35978 36381 6682
imp 7360 2470
imp 14562 7393
imp 36384 89
imp 36385 89
all 36386
imp 36387 89
imp 7399 9056
imp 9050 36389
imp 36390 89
imp 36388 36391
imp 36392 89
imp 36393 89
imp 36383 36394
imp 36395 89
imp 36396 89
imp 14548 36397
imp 36398 89
imp 36399 89
all 36400
imp 36401 89
imp 19690 2110
imp 36403 89
imp 36404 89
all 36405
imp 36406 89
imp 36407 25978
imp 36408 89
imp 36409 89
imp 1977 36410
imp 36411 89
imp 36412 89
imp 19676 36413
imp 36414 89
imp 36415 89
all 36416
imp 36417 89
= 35543 0
imp 36419 796
= 64 35577
imp 36421 89
imp 9041 36422
imp 36423 89
imp 36424 89
all 36425
imp 36426 89
imp 36419 89
imp 36428 9056
imp 9050 36429
imp 36430 89
imp 36427 36431
imp 36432 89
imp 36433 89
imp 36420 36434
imp 36435 89
imp 36436 89
imp 9011 36437
imp 36438 89
imp 36439 89
all 36440
imp 36441 89
= 35577 0
imp 36443 776
* 394 1878
= 64 36445
imp 36446 89
imp 14813 36447
imp 36448 89
imp 36449 89
all 36450
imp 36451 89
imp 36443 89
imp 36453 9149
imp 9143 36454
imp 36455 89
imp 36452 36456
imp 36457 89
imp 36458 89
imp 36444 36459
imp 36460 89
imp 36461 89
imp 14799 36462
imp 36463 89
imp 36464 89
all 36465
imp 36466 89
imp 18669 2305
imp 36468 89
imp 36469 89
all 36470
imp 36471 89
imp 36472 9152
imp 36473 89
imp 36474 89
imp 2227 36475
imp 36476 89
imp 36477 89
imp 18655 36478
imp 36479 89
imp 36480 89
all 36481
imp 36482 89
imp 9134 7523
imp 36484 89
imp 36485 89
all 36486
imp 36487 89
imp 7529 9149
imp 9143 36489
imp 36490 89
imp 36488 36491
imp 36492 89
imp 36493 89
imp 7491 36494
imp 36495 89
imp 36496 89
imp 9104 36497
imp 36498 89
imp 36499 89
all 36500
imp 36501 89
imp 36502 5214
imp 36483 36503
imp 36467 36504
= 36445 0
imp 36506 1054
* 542 2228
= 64 36508
imp 36509 89
imp 18139 36510
imp 36511 89
imp 36512 89
all 36513
imp 36514 89
imp 36506 89
imp 36516 9238
imp 9232 36517
imp 36518 89
imp 36515 36519
imp 36520 89
imp 36521 89
imp 36507 36522
imp 36523 89
imp 36524 89
imp 18125 36525
imp 36526 89
imp 36527 89
all 36528
imp 36529 89
imp 18091 2676
imp 36531 89
imp 36532 89
all 36533
imp 36534 89
imp 36535 33260
imp 36536 89
imp 36537 89
imp 2674 36538
imp 36539 89
imp 36540 89
imp 18077 36541
imp 36542 89
imp 36543 89
all 36544
imp 36545 89
imp 9223 33646
imp 36547 89
imp 36548 89
all 36549
imp 36550 89
imp 10175 9238
imp 9232 36552
imp 36553 89
imp 36551 36554
imp 36555 89
imp 36556 89
imp 7623 36557
imp 36558 89
imp 36559 89
imp 9193 36560
imp 36561 89
imp 36562 89
all 36563
imp 36564 89
imp 36565 2727
imp 36546 36566
imp 36530 36567
all 36568
= 36508 0
imp 36570 1054
* 549 2479
= 64 36572
imp 36573 89
imp 10896 36574
imp 36575 89
imp 36576 89
all 36577
imp 36578 89
imp 36570 89
imp 36580 9334
imp 9327 36581
imp 36582 89
imp 36579 36583
imp 36584 89
imp 36585 89
imp 36571 36586
imp 36587 89
imp 36588 89
imp 10882 36589
imp 36590 89
imp 36591 89
all 36592
imp 36593 89
imp 9556 2913
imp 36595 89
imp 36596 89
all 36597
imp 36598 89
imp 36599 10904
imp 36600 89
imp 36601 89
imp 5851 36602
imp 36603 89
imp 36604 89
imp 9542 36605
imp 36606 89
imp 36607 89
all 36608
imp 36609 89
imp 9315 9611
imp 36611 89
imp 36612 89
all 36613
imp 36614 89
imp 36615 9620
imp 36616 89
imp 36617 89
imp 36140 36618
imp 36619 89
imp 36620 89
imp 9282 36621
imp 36622 89
imp 36623 89
all 36624
imp 36625 89
imp 36626 2727
imp 36610 36627
imp 36594 36628
all 36629
all 36630
* 549 142
= 36632 0
imp 36633 1054
* 720 394
= 64 36635
imp 36636 89
imp 12495 36637
imp 36638 89
imp 36639 89
all 36640
imp 36641 89
imp 36633 89
imp 36643 9700
imp 9694 36644
imp 36645 89
imp 36642 36646
imp 36647 89
imp 36648 89
imp 36634 36649
imp 36650 89
imp 36651 89
imp 12481 36652
imp 36653 89
imp 36654 89
all 36655
imp 36656 89
imp 9685 4115
imp 36658 89
imp 36659 89
all 36660
imp 36661 89
imp 36662 11019
imp 36663 89
imp 36664 89
imp 7247 36665
imp 36666 89
imp 36667 89
imp 9653 36668
imp 36669 89
imp 36670 89
all 36671
imp 36672 89
imp 36673 36295
imp 36657 36674
all 36675
all 36676
all 36677
imp 207 36678
imp 2013 36679
imp 9098 36680
spec 36370 17 36371
spec 36681 549 36682
mp 9005 36683 6682
mp 1589 36684 6682
mp 4125 36685 6682
spec 36631 1 36686
spec 36569 5 36687
spec 36505 142 36688
= 1 35543
= 6308 720
imp 36691 89
all 36692
imp 36693 89
= 4126 720
imp 36695 89
all 36696
imp 36697 89
imp 6312 4130
imp 7965 36699
all 36700
imp 36701 89
imp 36698 36702
imp 36703 89
imp 36704 89
imp 36694 36705
imp 36706 89
= 268 1878
imp 36708 89
all 36709
imp 36710 89
= 268 1414
imp 36712 89
all 36713
imp 36714 89
imp 6241 527
imp 7887 36716
all 36717
imp 36718 89
imp 36715 36719
imp 36720 89
imp 36721 89
imp 36711 36722
imp 36723 89
= 907 2228
imp 36725 89
all 36726
imp 36727 89
= 907 1878
imp 36729 89
all 36730
imp 36731 89
imp 7887 398
imp 8998 36733
all 36734
imp 36735 89
imp 36732 36736
imp 36737 89
imp 36738 89
imp 36728 36739
imp 36740 89
imp 7965 868
imp 9055 36742
all 36743
imp 36744 89
imp 6312 36745
imp 36746 89
imp 36747 89
imp 7965 36748
imp 36749 89
= 268 5261
imp 36750 36751
imp 36741 36752
= 70 2479
imp 36754 89
all 36755
imp 36756 89
= 70 2228
imp 36758 89
all 36759
imp 36760 89
imp 8998 446
imp 9091 36762
all 36763
imp 36764 89
imp 36761 36765
imp 36766 89
imp 36767 89
imp 36757 36768
imp 36769 89
imp 9055 868
imp 9148 36771
all 36772
imp 36773 89
imp 7965 36774
imp 36775 89
imp 36776 89
imp 9055 36777
imp 36778 89
= 59 24169
imp 36779 36780
imp 36770 36781
all 36782
= 70 2881
imp 36784 89
all 36785
imp 36786 89
imp 9180 2838
all 36788
imp 36789 89
imp 2837 36790
imp 36791 89
imp 36792 89
imp 36787 36793
imp 36794 89
imp 9237 3941
all 36796
imp 36797 89
imp 845 36798
imp 36799 89
imp 36800 89
imp 9148 36801
imp 36802 89
* 2479 17
= 59 36804
imp 36803 36805
imp 36795 36806
all 36807
all 36808
spec 4033 1414 6682
spec 36809 720 36810
spec 36783 17 36811
spec 36753 549 36812
mp 36724 36813 6682
mp 36707 36814 6682
refl 21997
law 36816
subst 36690 21997 5704 36815 36817
subst 14832 5704 21997 36818 6682
mp 36442 36689 36819
mp 36418 36820 6682
mp 36402 36821 6682
subst 1114 1 27086 36822 6841
subst 35942 1 4695 36382 36823
subst 35942 4695 15085 35943 36824
= 4695 17185
imp 7887 527
imp 6241 36827
all 36828
imp 36829 89
imp 36711 36830
imp 36831 89
imp 36832 89
imp 36715 36833
imp 36834 89
imp 8998 398
imp 7887 36836
all 36837
imp 36838 89
imp 36728 36839
imp 36840 89
imp 36841 89
imp 36732 36842
imp 36843 89
imp 18356 33646
imp 36845 89
imp 36846 89
all 36847
imp 36848 89
imp 36849 36080
imp 36850 89
imp 36851 89
imp 35980 36852
imp 36853 89
imp 36854 89
imp 18342 36855
imp 36856 89
imp 36857 89
all 36858
imp 36859 89
= 2472 720
imp 36861 89
all 36862
imp 36863 89
imp 36864 4414
imp 9163 36865
imp 36072 36866
imp 36860 36867
imp 36844 36868
imp 2013 36869
imp 10175 36870
imp 7529 36871
imp 9098 36872
= 874 2228
imp 36874 89
all 36875
imp 36876 89
= 874 2479
imp 36878 89
all 36879
imp 36880 89
imp 9091 2360
imp 8998 36882
all 36883
imp 36884 89
imp 36881 36885
imp 36886 89
imp 36887 89
imp 36877 36888
imp 36889 89
imp 12455 9611
imp 36891 89
imp 36892 89
all 36893
imp 36894 89
imp 36895 36148
imp 36896 89
imp 36897 89
imp 36039 36898
imp 36899 89
imp 36900 89
imp 12423 36901
imp 36902 89
imp 36903 89
all 36904
imp 36905 89
imp 9223 2676
imp 36907 89
imp 36908 89
all 36909
imp 36910 89
imp 36911 33260
imp 36912 89
imp 36913 89
imp 5516 36914
imp 36915 89
imp 36916 89
imp 9193 36917
imp 36918 89
imp 36919 89
all 36920
imp 36921 89
imp 19326 2463
imp 36922 36923
imp 36139 36924
imp 36906 36925
imp 36890 36926
imp 2270 36927
imp 9617 36928
imp 10175 36929
imp 9187 36930
all 36931
= 2271 2479
imp 36933 89
all 36934
imp 36935 89
= 2271 2881
imp 36937 89
all 36938
imp 36939 89
imp 9180 2863
imp 9091 36941
all 36942
imp 36943 89
imp 36940 36944
imp 36945 89
imp 36946 89
imp 36936 36947
imp 36948 89
imp 9722 1054
imp 10896 9752
imp 36951 89
imp 36952 89
all 36953
imp 36954 89
imp 36955 36214
imp 36956 89
imp 36957 89
imp 36950 36958
imp 36959 89
imp 36960 89
imp 10882 36961
imp 36962 89
imp 36963 89
all 36964
imp 36965 89
imp 33938 3012
imp 36206 36967
imp 36966 36968
imp 36949 36969
imp 2471 36970
imp 9758 36971
imp 9617 36972
imp 9276 36973
all 36974
all 36975
= 907 2881
imp 36977 89
all 36978
imp 36979 89
= 907 3287
imp 36981 89
all 36982
imp 36983 89
imp 9269 398
imp 9180 36985
all 36986
imp 36987 89
imp 36984 36988
imp 36989 89
imp 36990 89
imp 36980 36991
imp 36992 89
imp 9911 1054
imp 12495 9928
imp 36995 89
imp 36996 89
all 36997
imp 36998 89
imp 9934 9700
imp 9694 37000
imp 37001 89
imp 36999 37002
imp 37003 89
imp 37004 89
imp 36994 37005
imp 37006 89
imp 37007 89
imp 12481 37008
imp 37009 89
imp 37010 89
all 37011
imp 37012 89
imp 36294 3012
imp 36275 37014
imp 37013 37015
imp 36993 37016
imp 2013 37017
imp 9934 37018
imp 9758 37019
imp 9647 37020
all 37021
all 37022
all 37023
imp 9269 2864
all 37025
imp 37026 89
imp 2859 37027
imp 37028 89
imp 37029 89
imp 36984 37030
imp 37031 89
imp 10088 1054
imp 9870 10105
imp 37034 89
imp 37035 89
all 37036
imp 37037 89
imp 10111 9889
imp 9882 37039
imp 37040 89
imp 37038 37041
imp 37042 89
imp 37043 89
imp 37033 37044
imp 37045 89
imp 37046 89
imp 9837 37047
imp 37048 89
imp 37049 89
all 37050
imp 37051 89
imp 36360 3012
imp 36341 37053
imp 37052 37054
imp 37032 37055
imp 2013 37056
imp 2270 37057
imp 9934 37058
imp 9831 37059
all 37060
all 37061
all 37062
all 37063
imp 10047 2913
imp 37065 89
imp 37066 89
all 37067
imp 37068 89
imp 2923 10066
imp 10059 37070
imp 37071 89
imp 37069 37072
imp 37073 89
imp 37074 89
imp 2880 37075
imp 37076 89
imp 37077 89
imp 10014 37078
imp 37079 89
imp 37080 89
all 37081
imp 37082 89
imp 10103 2676
imp 37084 89
imp 37085 89
all 37086
imp 37087 89
imp 2471 10066
imp 10059 37089
imp 37090 89
imp 37088 37091
imp 37092 89
imp 37093 89
imp 2674 37094
imp 37095 89
imp 37096 89
imp 10087 37097
imp 37098 89
imp 37099 89
all 37100
imp 37101 89
imp 10145 2305
imp 37103 89
imp 37104 89
all 37105
imp 37106 89
imp 2270 10066
imp 10059 37108
imp 37109 89
imp 37107 37110
imp 37111 89
imp 37112 89
imp 2289 37113
imp 37114 89
imp 37115 89
imp 10131 37116
imp 37117 89
imp 37118 89
all 37119
imp 37120 89
imp 37121 3012
imp 37102 37122
imp 37083 37123
imp 2872 37124
imp 2013 37125
imp 2270 37126
imp 2471 37127
imp 10008 37128
all 37129
all 37130
all 37131
all 37132
all 37133
spec 3026 1878 6682
spec 37134 720 37135
spec 37064 1414 37136
spec 37024 17 37137
spec 36976 394 37138
spec 36932 542 37139
spec 36873 5 37140
mp 9005 37141 6682
mp 7399 37142 6682
mp 7529 37143 6682
mp 1589 37144 6682
imp 7887 298
imp 8998 37146
all 37147
imp 37148 89
imp 6241 37149
imp 37150 89
imp 37151 89
imp 7887 37152
imp 37153 89
imp 8998 298
imp 7887 37155
all 37156
imp 37157 89
imp 7887 37158
imp 37159 89
imp 37160 89
imp 6241 37161
imp 37162 89
imp 37154 37163
imp 9091 816
all 37165
imp 37166 89
imp 298 37167
imp 37168 89
imp 37169 89
imp 8998 37170
imp 37171 89
imp 9091 298
imp 446 37173
all 37174
imp 37175 89
imp 8998 37176
imp 37177 89
imp 37178 89
imp 298 37179
imp 37180 89
imp 37172 37181
all 37182
spec 836 1414 6682
spec 37183 720 37184
spec 37164 17 37185
mp 36724 37186 6682
mp 36835 37145 37187
mp 35978 37188 6682
mp 36013 37189 6682
mp 36418 37190 6682
= 6124 549
imp 37192 89
all 37193
imp 37194 89
= 2220 1480
imp 37196 89
all 37197
imp 37198 89
imp 21567 21609
imp 34015 37200
imp 123 15474
imp 19326 37202
all 37203
spec 140 394 6682
spec 37204 593 37205
spec 37201 542 37206
spec 117 394 6682
mp 37199 37207 37208
imp 15474 89
imp 37210 5855
spec 589 542 6682
spec 37211 394 37212
mp 35929 37213 6682
mp 37195 37209 37214
mp 3247 37191 37215
subst 797 5 394 37216 8006
subst 36826 394 5 37217 31072
subst 35941 27086 15085 36825 37218
mp 35930 35940 37219
subst 2762 142 542 37220 10867
subst 4247 542 142 37221 6682
mp 6163 6682 37222
intro 37223
= 1786 4695
= 17185 17199
= 394 542
imp 37226 37227
spec 35937 394 35938
spec 37228 542 37229
= 5409 1
= 5409 17185
imp 9176 2463
imp 9163 37233
imp 36860 37234
imp 36072 37235
imp 36741 37236
imp 2013 37237
imp 7529 37238
imp 10175 37239
imp 9098 37240
imp 8998 2360
imp 9091 37242
all 37243
imp 37244 89
imp 36877 37245
imp 37246 89
imp 37247 89
imp 36881 37248
imp 37249 89
imp 9192 7490
imp 9722 7490
imp 3254 9209
all 37253
all 37254
imp 37255 12939
imp 37256 89
imp 37257 89
imp 1367 37258
imp 37259 89
imp 37260 89
all 37261
imp 37262 89
imp 37263 89
all 37264
imp 37265 89
imp 37266 9752
imp 37267 89
imp 37268 89
all 37269
imp 37270 89
imp 37271 36128
imp 37272 89
imp 37273 89
imp 37252 37274
imp 37275 89
imp 37276 89
imp 37251 37277
imp 37278 89
imp 37279 89
all 37280
imp 37281 89
imp 18091 9611
imp 37283 89
imp 37284 89
all 37285
imp 37286 89
imp 37287 36148
imp 37288 89
imp 37289 89
imp 18198 37290
imp 37291 89
imp 37292 89
imp 18077 37293
imp 37294 89
imp 37295 89
all 37296
imp 37297 89
imp 34025 4039
imp 36922 37299
imp 37298 37300
imp 37282 37301
imp 37250 37302
imp 2270 37303
imp 10175 37304
imp 9617 37305
imp 9187 37306
all 37307
imp 9091 2863
imp 9180 37309
all 37310
imp 37311 89
imp 36936 37312
imp 37313 89
imp 37314 89
imp 36940 37315
imp 37316 89
imp 10896 9928
imp 37318 89
imp 37319 89
all 37320
imp 37321 89
imp 37322 36195
imp 37323 89
imp 37324 89
imp 36994 37325
imp 37326 89
imp 37327 89
imp 10882 37328
imp 37329 89
imp 37330 89
all 37331
imp 37332 89
imp 9556 9752
imp 37334 89
imp 37335 89
all 37336
imp 37337 89
imp 37338 36214
imp 37339 89
imp 37340 89
imp 36120 37341
imp 37342 89
imp 37343 89
imp 9542 37344
imp 37345 89
imp 37346 89
all 37347
imp 37348 89
imp 37349 36967
imp 37333 37350
imp 37317 37351
imp 2471 37352
imp 9617 37353
imp 9758 37354
imp 9276 37355
all 37356
all 37357
imp 9180 398
imp 9269 37359
all 37360
imp 37361 89
imp 36980 37362
imp 37363 89
imp 37364 89
imp 36984 37365
imp 37366 89
imp 12495 10105
imp 37368 89
imp 37369 89
all 37370
imp 37371 89
imp 37372 36264
imp 37373 89
imp 37374 89
imp 37033 37375
imp 37376 89
imp 37377 89
imp 12481 37378
imp 37379 89
imp 37380 89
all 37381
imp 37382 89
imp 9685 9928
imp 37384 89
imp 37385 89
all 37386
imp 37387 89
imp 37388 37002
imp 37389 89
imp 37390 89
imp 9912 37391
imp 37392 89
imp 37393 89
imp 9653 37394
imp 37395 89
imp 37396 89
all 37397
imp 37398 89
imp 37399 37014
imp 37383 37400
imp 37367 37401
imp 2013 37402
imp 9758 37403
imp 9934 37404
imp 9647 37405
all 37406
all 37407
all 37408
= 907 3250
imp 37410 89
all 37411
imp 37412 89
imp 9640 2864
all 37414
imp 37415 89
imp 2859 37416
imp 37417 89
imp 37418 89
imp 37413 37419
imp 37420 89
imp 9870 10284
imp 37422 89
imp 37423 89
all 37424
imp 37425 89
imp 10290 9889
imp 9882 37427
imp 37428 89
imp 37426 37429
imp 37430 89
imp 37431 89
imp 16687 37432
imp 37433 89
imp 37434 89
imp 9837 37435
imp 37436 89
imp 37437 89
all 37438
imp 37439 89
imp 37440 37054
imp 37421 37441
imp 2013 37442
imp 2270 37443
imp 10111 37444
imp 9831 37445
all 37446
all 37447
all 37448
all 37449
spec 37134 1414 37135
spec 37450 720 37451
spec 37409 17 37452
spec 37358 542 37453
spec 37308 394 37454
spec 37241 5 37455
mp 9005 37456 6682
mp 7529 37457 6682
mp 7399 37458 6682
mp 1589 37459 6682
mp 36724 37460 6682
mp 36013 37461 6682
mp 35978 37462 6682
mp 36418 37463 6682
mp 9087 37464 6682
subst 797 5 542 37465 8006
refl 1786
law 37467
subst 37232 542 5 37466 37468
subst 37231 27086 4695 36824 37469
mp 37225 37230 37470
subst 2762 142 394 37471 10867
subst 4247 394 142 37472 6682
mp 6163 6682 37473
intro 37474
mp 35929 37224 37475
intro 37476
dne 37477
mp 6163 6682 37478
intro 37479
gen 37480
mp 35927 35928 37481
intro 37482
dne 37483
mp 147 6682 37484
intro 37485
gen 37486
mp 35896 35901 37487
intro 37488
dne 37489
intro 37490
= 48 720
imp 37492 89
all 37493
imp 37494 89
spec 1100 549 6682
imp 4038 298
imp 6241 37497
all 37498
imp 37499 89
imp 2462 37500
imp 37501 89
imp 37502 89
imp 4038 37503
imp 37504 89
imp 37505 4038
imp 7887 816
all 37507
imp 37508 89
imp 298 37509
imp 37510 89
imp 37511 89
imp 6241 37512
imp 37513 89
imp 37514 6241
all 37515
spec 1104 549 6682
spec 37516 542 37517
spec 37506 1 37518
mp 35879 37519 6682
subst 4038 1 0 6682 37520
mp 37495 37496 37521
mp 4069 6682 37522
intro 37523
mp 207 37491 37524
mp 132 6682 37525
intro 37526
gen 37527
mp 35881 35894 37528
intro 37529
dne 37530
intro 37531
= 0 2615
= 246 5712
imp 37534 89
all 37535
imp 37536 89
spec 6716 2615 6717
= 246 20356
imp 37539 89
all 37540
imp 37541 89
imp 259 37542
imp 7192 37543
spec 266 542 6682
spec 37544 394 37545
mp 5844 37546 16593
mp 6081 37547 27846
mp 37537 37538 37548
= 1 5712
refl 2615
law 37551
subst 37550 2615 0 6682 37552
mp 37533 37549 37553
intro 37554
= 48 5712
imp 37556 89
all 37557
imp 37558 89
spec 1100 2615 6682
= 59 5270
imp 37561 89
all 37562
imp 37563 89
= 2271 5712
imp 37565 89
all 37566
imp 37567 89
= 2517 5712
imp 37569 89
all 37570
imp 37571 89
= 2924 542
imp 37573 89
all 37574
imp 37575 89
= 2517 542
imp 37577 89
all 37578
imp 37579 89
imp 2928 2558
imp 4130 37581
all 37582
imp 37583 89
imp 37580 37584
imp 37585 89
imp 37586 89
imp 37576 37587
imp 37588 89
imp 37589 4055
imp 4130 845
imp 6312 37591
all 37592
imp 37593 89
imp 27365 37594
imp 37595 89
imp 37596 89
imp 35244 37597
imp 37598 89
imp 2928 868
imp 4130 37600
imp 37599 37601
all 37602
imp 7965 3495
all 37604
imp 37605 89
imp 272 37606
imp 37607 89
imp 37608 89
imp 35269 37609
imp 37610 89
imp 6312 3504
imp 37611 37612
all 37613
all 37614
spec 3509 542 6682
spec 37615 394 37616
spec 37603 142 37617
spec 37590 2615 37618
mp 4062 37619 6682
= 2615 2615
spec 37570 394 6682
mp 37621 37622 37552
intro 37623
mp 37572 37620 37624
= 29268 2615
spec 37566 542 6682
subst 37550 2615 29268 29328 37552
mp 37626 37627 37628
intro 37629
mp 37568 37625 37630
subst 37564 142 0 6682 37631
mp 37559 37560 37632
mp 26861 37555 37633
intro 37634
mp 2270 37532 37635
intro 37636
intro 37637
intro 37638
intro 37639
intro 37640
intro 37641
intro 37642
intro 37643
intro 37644
gen 37645
gen 37646
gen 37647
gen 37648
gen 37649
gen 37650
gen 37651
gen 37652
mp 4230 35870 37653
intro 37654
= 3957 2574
imp 37656 89
imp 969 37657
imp 37658 89
imp 37659 89
all 37660
imp 37661 89
imp 523 37662
imp 37663 89
imp 3956 37664
imp 37665 89
imp 37666 89
all 37667
= 762 2615
imp 37669 89
imp 453 37670
imp 37671 89
imp 37672 89
all 37673
imp 37674 89
imp 255 37675
imp 37676 89
imp 987 37677
imp 37678 89
imp 37679 89
all 37680
imp 37681 89
spec 995 378 6682
spec 37682 5 37683
= 69 1001
= 378 1
= 268 2574
imp 37687 89
all 37688
imp 37689 89
= 907 2615
imp 37691 89
all 37692
imp 37693 89
= 1011 2615
imp 37695 89
imp 1010 37696
imp 37697 89
imp 37698 89
all 37699
imp 37700 89
imp 389 37701
imp 37702 89
imp 21122 37703
imp 37704 89
imp 37705 37687
imp 37694 37706
+ 872 1
= 37708 17
imp 37709 89
imp 5991 37710
imp 37711 89
imp 37712 89
all 37713
imp 37714 89
imp 4234 37715
imp 37716 89
imp 6593 37717
imp 37718 89
imp 37719 1590
imp 2017 37720
all 37721
spec 3989 17 6682
spec 37722 1001 37723
spec 37707 1 37724
= 907 19935
imp 37726 89
all 37727
imp 37728 89
imp 2855 37729
= 874 69
imp 37731 89
all 37732
imp 37733 89
imp 2017 37734
all 37735
spec 279 17 6682
spec 37736 142 37737
spec 37730 127 37738
mp 2352 6682 6682
intro 37740
intro 37741
mp 2368 6682 37742
intro 37743
dne 37744
mp 2352 37739 37745
mp 37690 37725 37746
mp 37666 37747 6682
= 378 268
imp 1914 868
imp 2314 37750
all 37751
imp 37752 89
imp 1593 37753
imp 37754 89
imp 37755 89
imp 1914 37756
imp 37757 89
imp 1914 845
imp 2314 37759
all 37760
imp 37761 89
imp 3494 37762
imp 37763 89
imp 37764 89
imp 2017 37765
imp 37766 89
= 874 127
imp 37768 89
all 37769
imp 37770 89
imp 2314 1593
imp 2558 37772
all 37773
imp 37774 89
imp 37771 37775
imp 37776 89
imp 37777 89
imp 2275 37778
imp 37779 89
imp 2314 868
imp 2558 37781
all 37782
imp 37783 89
imp 1914 37784
imp 37785 89
imp 37786 89
imp 2314 37787
imp 37788 89
imp 37789 1017
imp 37780 37790
imp 2558 845
imp 2928 37792
all 37793
imp 37794 89
imp 32395 37795
imp 37796 89
imp 37797 89
imp 2521 37798
imp 37799 89
imp 2928 34091
all 37801
imp 37802 89
imp 2314 37803
imp 37804 89
imp 37805 89
imp 2558 37806
imp 37807 89
imp 37808 119
imp 37800 37809
all 37810
imp 4130 3495
all 37812
imp 37813 89
imp 272 37814
imp 37815 89
imp 37816 89
imp 27365 37817
imp 37818 89
imp 4130 3941
all 37820
imp 37821 89
imp 845 37822
imp 37823 89
imp 37824 89
imp 2928 37825
imp 37826 89
imp 37827 119
imp 37819 37828
all 37829
all 37830
spec 3954 142 6682
spec 37831 127 37832
spec 37811 5 37833
spec 37791 1 37834
mp 37767 37835 6682
imp 37705 37789
imp 2872 37837
= 70 549
imp 37839 89
all 37840
imp 37841 89
= 70 542
imp 37843 89
all 37844
imp 37845 89
imp 2863 446
imp 2462 37847
all 37848
imp 37849 89
imp 37846 37850
imp 37851 89
imp 37852 89
imp 37842 37853
imp 37854 89
= 762 5712
imp 37856 89
imp 453 37857
imp 37858 89
imp 37859 89
all 37860
imp 37861 89
imp 255 37862
imp 37863 89
imp 987 37864
imp 37865 89
imp 37866 37808
imp 37855 37867
all 37868
= 70 720
imp 37870 89
all 37871
imp 37872 89
imp 4038 2838
all 37874
imp 37875 89
imp 2837 37876
imp 37877 89
imp 37878 89
imp 37873 37879
imp 37880 89
= 762 19949
imp 37882 89
imp 453 37883
imp 37884 89
imp 37885 89
all 37886
imp 37887 89
imp 255 37888
imp 37889 89
imp 987 37890
imp 37891 89
imp 37892 37827
imp 37881 37893
all 37894
all 37895
spec 4027 142 6682
spec 37896 127 37897
spec 37869 17 37898
spec 37838 1 37899
mp 2369 37900 6682
mp 37666 37901 6682
mp 37758 37836 37902
subst 37749 5 1 37903 29484
subst 37686 70 1001 37748 37904
mp 37685 6682 37905
intro 37906
gen 37907
mp 37668 37684 37908
intro 37909
dne 37910
intro 37911
intro 37912
gen 37913
gen 37914
gen 37915
gen 37916
mp 4034 37655 37917
intro 37918
mp 2843 6682 6682
intro 37920
intro 37921
mp 2845 6682 37922
intro 37923
dne 37924
mp 2837 6682 6682
intro 37926
intro 37927
mp 2842 37925 37928
intro 37929
dne 37930
spec 2015 1 6682
= 127 208
imp 37933 89
all 37934
spec 213 17 6682
mp 1589 37936 6682
= 872 17
* 872 208
= 37939 235
* 22065 208
* 127 208
= 37941 37942
= 22065 127
imp 37943 37944
* 5856 208
= 37946 236
= 5856 5
imp 37947 37948
all 37949
spec 244 872 6682
spec 37950 17 37951
spec 37945 1 37952
* 22065 1
= 37954 268
* 22065 142
= 37956 1
* 394 163
* 542 161
= 37959 1
= 2615 1
= 22476 2615
imp 37962 89
imp 1010 37963
imp 37964 89
imp 37965 89
all 37966
imp 37967 89
imp 389 37968
imp 37969 89
imp 1977 37970
imp 37971 89
= 874 5712
imp 37973 89
all 37974
imp 37975 89
= 37708 5712
imp 37977 89
imp 5991 37978
imp 37979 89
imp 37980 89
all 37981
imp 37982 89
imp 4234 37983
imp 37984 89
imp 6593 37985
imp 37986 89
imp 37987 37691
imp 37976 37988
= 19936 17
imp 37990 89
imp 6085 37991
imp 37992 89
imp 37993 89
all 37994
imp 37995 89
imp 6081 37996
imp 37997 89
imp 19306 37998
imp 37999 89
imp 38000 1911
imp 32395 38001
all 38002
spec 3989 127 6682
spec 38003 2574 38004
spec 37989 17 38005
= 874 549
imp 38007 89
all 38008
imp 38009 89
= 874 5884
imp 38011 89
all 38012
imp 38013 89
imp 38010 38014
= 2271 69
imp 38016 89
all 38017
imp 38018 89
imp 32395 38019
all 38020
spec 279 127 6682
spec 38021 394 38022
spec 38015 142 38023
mp 2855 6682 6682
intro 38025
intro 38026
mp 2871 6682 38027
intro 38028
dne 38029
mp 2855 38024 38030
mp 37694 38006 38031
mp 37972 38032 6682
subst 28376 378 2574 38033 28381
subst 37961 378 2380 28379 38034
= 37959 2271
refl 37958
law 38037
subst 38036 163 142 6682 38038
subst 37960 2574 2380 38035 38039
* 5 1488
= 1 37959
* 394 3692
* 542 2375
= 38044 1
* 5 1783
* 17 6086
= 38047 70
= 2271 27378
spec 66 394 6682
spec 38049 127 38050
refl 38046
law 38052
subst 38048 1783 1488 38051 38053
* 1372 127
* 21981 1
* 17 2271
= 38056 38057
spec 28057 394 28058
spec 38058 127 38059
* 872 127
= 37956 5398
spec 38049 5 38050
refl 38061
law 38064
subst 38062 872 1372 38063 38065
= 1 37956
* 542 70
= 37954 38068
* 5884 1
* 549 59
= 38070 38071
all 38072
spec 86 394 6682
spec 38073 5 38074
spec 38069 127 38075
subst 38067 38061 38043 38076 38065
subst 38045 38061 38055 38066 38077
subst 38045 38055 38046 38060 38078
subst 38045 38046 38041 38054 38079
subst 38036 163 3692 31119 38038
subst 37960 38043 38041 38080 38081
subst 38042 37958 38041 38082 38038
* 21981 142
= 38084 1
subst 38085 38046 38041 38054 38060
subst 37957 38055 38041 38086 38066
subst 37957 38041 37958 38083 38087
subst 37957 37958 2380 38040 38088
subst 37955 127 208 6682 38089
mp 37940 37953 38090
mp 37938 6682 38091
intro 38092
gen 38093
mp 37935 37937 38094
intro 38095
dne 38096
mp 1590 37932 38097
intro 38098
mp 2017 6682 38099
intro 38100
gen 38101
mp 2836 37931 38102
intro 38103
dne 38104
mp 1593 6682 38105
mp 2833 6682 6682
intro 38107
intro 38108
mp 2845 6682 38109
intro 38110
dne 38111
spec 3492 1 6682
= 905 17
* 905 208
= 38115 235
* 22507 208
= 38117 37942
= 22507 127
imp 38118 38119
* 542 127
* 38121 208
= 38122 236
= 38121 5
imp 38123 38124
all 38125
spec 244 905 6682
spec 38126 17 38127
spec 38120 1 38128
* 22507 1
= 38130 268
* 22507 142
= 38132 1
* 163 142
* 161 394
= 38135 1
= 38135 35536
refl 38134
law 38138
subst 38137 163 394 6682 38139
subst 38136 2574 2380 38035 38140
* 5 27860
= 1 38135
* 3692 142
* 2375 1
* 17 907
= 38145 38146
spec 28057 127 28058
spec 38147 142 38148
subst 38137 163 3692 31119 38139
subst 38136 38144 38142 38149 38150
subst 38143 38134 38142 38151 38139
* 3718 127
* 2370 142
= 38154 1
* 5 1001
* 17 2574
= 38157 70
= 874 35536
spec 66 142 6682
spec 38159 127 38160
refl 38156
law 38162
subst 38158 1001 27860 38161 38163
* 2370 1
* 17 874
= 38165 38166
spec 28057 142 28058
spec 38167 127 38168
subst 38155 38156 38142 38164 38169
= 38132 5398
spec 38159 5 38160
* 905 127
refl 38173
law 38174
subst 38171 905 3718 38172 38175
subst 38133 38153 38142 38170 38176
subst 38133 38142 38134 38152 38177
subst 38133 38134 2380 38141 38178
subst 38131 127 208 6682 38179
mp 38116 38129 38180
mp 38114 6682 38181
intro 38182
gen 38183
mp 37935 37937 38184
intro 38185
dne 38186
mp 842 38113 38187
intro 38188
mp 3494 6682 38189
intro 38190
gen 38191
mp 2832 38112 38192
intro 38193
dne 38194
mp 845 6682 38195
= 874 3718
imp 38197 89
all 38198
= 874 1372
imp 38200 89
all 38201
imp 38202 89
= 874 1619
imp 38204 89
all 38205
imp 38206 89
imp 2863 2360
imp 2462 38208
all 38209
imp 38210 89
imp 33300 38211
imp 38212 89
imp 38213 89
imp 38010 38214
imp 38215 89
= 59 21997
imp 38217 89
all 38218
imp 38219 89
= 59 21981
imp 38221 89
all 38222
imp 38223 89
imp 38224 2374
imp 38220 38225
imp 38216 38226
= 2271 720
imp 38228 89
all 38229
imp 38230 89
imp 2462 2863
imp 4038 38232
all 38233
imp 38234 89
imp 33322 38235
imp 38236 89
imp 38237 89
imp 38231 38238
imp 38239 89
* 17 720
= 59 38241
imp 38242 89
all 38243
imp 38244 89
imp 38220 38224
imp 38245 38246
imp 38240 38247
all 38248
= 268 720
imp 38250 89
all 38251
imp 38252 89
imp 4038 527
imp 6241 38254
all 38255
imp 38256 89
imp 38253 38257
imp 38258 89
imp 38259 89
imp 36715 38260
imp 38261 89
* 17 1414
= 59 38263
imp 38264 89
all 38265
imp 38266 89
imp 38245 2384
imp 38267 38268
imp 38262 38269
all 38270
all 38271
imp 7887 2361
all 38273
imp 38274 89
imp 2356 38275
imp 38276 89
imp 38277 89
imp 36711 38278
imp 38279 89
* 17 1878
= 59 38281
imp 38282 89
all 38283
imp 38284 89
imp 38285 2385
imp 38280 38286
all 38287
all 38288
all 38289
spec 2391 394 6682
spec 38290 142 38291
spec 38272 127 38292
spec 38249 1 38293
spec 38227 142 38294
mp 2872 38295 6682
spec 38049 1 38050
= 1 19935
refl 874
law 38299
subst 38298 874 5 6682 38300
subst 1017 874 35536 38297 38301
subst 2314 5 35536 38302 6682
mp 38207 38296 38303
spec 38201 1 6682
spec 38159 1 38160
mp 28377 38305 38306
intro 38307
mp 38203 38304 38308
spec 930 1 6682
spec 213 142 6682
mp 2270 38311 6682
= 905 127
= 38115 37942
* 142 208
= 38117 38315
= 22507 142
imp 38316 38317
spec 38126 127 38127
spec 38318 1 38319
= 38130 907
* 22507 542
= 38322 1
* 2574 5
* 2615 17
= 38325 1
* 5712 5
* 5270 17
= 38328 1
* 549 19935
* 720 5870
= 38331 1
* 549 2370
* 720 26900
= 38334 1
* 5870 394
* 19949 542
= 38337 27378
refl 38336
law 38339
subst 38338 5870 127 6682 38340
* 17 27090
= 1 38337
= 38337 1
* 21997 394
* 35543 542
= 38346 1
* 17 18985
* 127 19057
= 38349 268
= 2924 27495
spec 66 549 6682
spec 38351 394 38352
refl 38348
law 38354
subst 38350 18985 27090 38353 38355
* 35543 1
* 127 2924
= 38357 38358
spec 31109 549 31110
spec 38359 394 38360
subst 38347 38348 38342 38356 38361
spec 38351 17 38352
subst 38338 5870 21997 38363 38340
subst 38344 38345 38342 38362 38364
subst 38343 38336 38342 38365 38340
* 19949 1
* 720 268
= 38367 38368
* 22397 1
* 1414 59
= 38370 38371
all 38372
spec 86 549 6682
spec 38373 17 38374
spec 38369 394 38375
subst 38343 38336 38333 38376 38340
subst 38335 38336 38345 38364 38377
subst 38335 38345 38348 38361 38378
subst 38335 38348 38342 38356 38379
subst 38335 38342 38336 38366 38380
subst 38335 38336 1488 38341 38381
= 38331 2924
refl 38330
law 38384
subst 38383 19935 2370 6682 38385
subst 38332 38333 1488 38382 38386
* 5 29274
= 1 38331
* 549 1619
* 720 21997
= 38391 1
* 5 5712
* 17 5270
= 38394 70
spec 38351 542 38352
refl 38393
law 38397
subst 38395 5712 29274 38396 38398
* 1449 542
* 38241 1
* 17 2924
= 38401 38402
spec 28057 549 28058
spec 38403 542 38404
* 5884 542
* 20343 549
= 38407 22072
spec 38351 5 38352
refl 38406
law 38410
subst 38408 5884 1449 38409 38411
= 1 38407
* 20343 1
* 720 70
= 38414 38415
spec 38373 5 38374
spec 38416 542 38417
subst 38413 38406 38390 38418 38411
subst 38392 38406 38400 38412 38419
subst 38392 38400 38393 38405 38420
subst 38392 38393 38388 38399 38421
subst 38383 19935 1619 22081 38385
subst 38332 38390 38388 38422 38423
subst 38389 38330 38388 38424 38385
* 29274 5
* 29352 17
= 38427 1
* 542 1449
* 549 38241
= 38430 1
* 1619 549
* 21997 1
* 17 2517
= 38433 38434
spec 28057 542 28058
spec 38435 549 38436
* 19935 549
* 5870 720
= 38439 27495
refl 38438
law 38441
subst 38440 19935 1619 22081 38442
= 1 38439
* 5870 1
* 549 70
= 38445 38446
* 20356 1
* 720 59
= 38448 38449
all 38450
spec 86 542 6682
spec 38451 5 38452
spec 38447 549 38453
subst 38444 38438 38429 38454 38442
subst 38431 38438 38432 38443 38455
subst 38431 38432 38388 38437 38456
* 542 5884
* 549 20343
= 38459 2517
refl 38458
law 38461
subst 38460 5884 1449 38409 38462
* 29352 1
* 549 2924
= 38464 38465
spec 38451 549 38452
spec 38466 5 38467
subst 38428 38458 38429 38463 38468
subst 38428 38429 38388 38457 38469
= 38328 2005
refl 38327
law 38472
subst 38471 5712 29274 38396 38473
subst 38329 38426 38388 38470 38474
subst 38329 38388 38330 38425 38475
subst 38329 38330 1488 38387 38476
= 38325 2005
= 20307 5270
imp 38479 89
imp 6085 38480
imp 38481 89
imp 38482 89
all 38483
imp 38484 89
imp 6081 38485
imp 38486 89
imp 19492 38487
imp 38488 89
= 2271 5270
imp 38490 89
all 38491
imp 38492 89
= 2517 5704
imp 38494 89
all 38495
imp 38496 89
= 5885 5704
imp 38498 89
imp 5855 38499
imp 38500 89
imp 38501 89
all 38502
imp 38503 89
imp 5844 38504
imp 38505 89
imp 5883 38506
imp 38507 89
imp 38508 38490
imp 38497 38509
= 20357 17
imp 38511 89
imp 19056 38512
imp 38513 89
imp 38514 89
all 38515
imp 38516 89
imp 7192 38517
imp 38518 89
imp 7188 38519
imp 38520 89
imp 38521 2555
imp 27365 38522
all 38523
spec 3989 394 6682
spec 38524 5712 38525
spec 38510 142 38526
= 2517 1414
imp 38528 89
all 38529
imp 38530 89
= 2517 22397
imp 38532 89
all 38533
imp 38534 89
imp 38531 38535
= 2924 69
imp 38537 89
all 38538
imp 38539 89
imp 27365 38540
all 38541
spec 279 394 6682
spec 38542 549 38543
spec 38536 542 38544
mp 38231 6682 6682
intro 38546
intro 38547
mp 38239 6682 38548
intro 38549
dne 38550
mp 38231 38545 38551
mp 38493 38527 38552
mp 38489 38553 6682
refl 38324
law 38555
subst 38478 2574 5712 38554 38556
subst 38326 38327 1488 38477 38557
* 142 394
* 5 38559
= 1 38325
* 38559 5
* 29268 17
= 38563 1
* 142 1372
* 394 21981
= 38566 1
* 3718 394
spec 38167 394 38168
* 905 394
= 38322 27378
refl 38570
law 38572
subst 38571 905 3718 38172 38573
= 1 38322
* 394 70
= 38130 38576
* 19935 1
* 542 59
= 38578 38579
all 38580
spec 86 142 6682
spec 38581 5 38582
spec 38577 394 38583
subst 38575 38570 38565 38584 38573
subst 38567 38570 38568 38574 38585
subst 38567 38568 38560 38569 38586
* 142 872
* 394 22065
= 38589 874
refl 38588
law 38591
subst 38590 872 1372 38063 38592
* 29268 1
* 394 2271
= 38594 38595
spec 38581 394 38582
spec 38596 5 38597
subst 38564 38588 38565 38593 38598
subst 38564 38565 38560 38587 38599
spec 38049 142 38050
subst 38478 2574 38559 38601 38556
subst 38326 38562 38560 38600 38602
subst 38561 38324 38560 38603 38556
subst 38323 38568 38560 38569 38574
subst 38323 38560 38324 38604 38605
subst 38323 38324 1488 38558 38606
subst 38321 394 208 6682 38607
mp 38314 38320 38608
mp 38313 6682 38609
intro 38610
gen 38611
mp 25408 38312 38612
intro 38613
dne 38614
mp 269 38310 38615
intro 38616
mp 932 6682 38617
intro 38618
gen 38619
mp 38199 38309 38620
intro 38621
dne 38622
mp 272 6682 38623
intro 38624
gen 38625
mp 1913 6682 38626
intro 38627
dne 38628
intro 38629
intro 38630
gen 38631
mp 3943 38196 38632
intro 38633
mp 3946 38106 38634
intro 38635
mp 3949 6682 38636
intro 38637
= 3997 1001
imp 38639 89
imp 3995 38640
imp 38641 89
imp 38642 89
all 38643
imp 38644 89
imp 3854 38645
imp 38646 89
imp 3991 38647
imp 38648 89
= 3997 2574
imp 38650 89
imp 3995 38651
imp 38652 89
imp 38653 89
all 38654
imp 38655 89
imp 3854 38656
imp 38657 89
imp 3991 38658
imp 38659 89
imp 38660 206
spec 4010 378 6682
spec 38661 1 38662
= 22691 2574
imp 38664 89
imp 409 38665
imp 38666 89
imp 38667 89
all 38668
imp 38669 89
imp 259 38670
imp 38671 89
imp 3781 38672
imp 38673 89
subst 38674 5 0 6682 6682
mp 38649 38663 38675
subst 1114 1 0 38676 6841
= 268 0
imp 38678 89
all 38679
imp 38680 89
imp 1593 1099
imp 1914 38682
all 38683
imp 38684 89
imp 38681 38685
imp 38686 89
= 907 0
imp 38688 89
all 38689
imp 38690 89
spec 102 127 6682
mp 38691 6682 38692
spec 102 17 6682
mp 38681 6682 38694
imp 2855 37772
all 32391
spec 1159 17 6682
spec 38697 142 38698
spec 38696 1 38699
mp 2352 38700 37745
mp 1914 38701 6682
subst 298 17 0 6682 38702
intro 38703
intro 38704
gen 38705
mp 38684 38695 38706
intro 38707
mp 38687 38693 38708
intro 38709
subst 37758 0 1 38677 38710
mp 3949 6682 38711
intro 38712
mp 1135 38638 38713
intro 38714
dne 38715
intro 38716
intro 38717
gen 38718
gen 38719
gen 38720
gen 38721
mp 4028 37919 38722
intro 38723
mp 4007 6682 34788
intro 38725
dne 38726
mp 2189 38727 16589
intro 38728
gen 38729
gen 38730
mp 4011 38724 38731
intro 38732
= 163 17
= 161 1
= 161 907
= 1011 127
imp 38737 89
imp 1010 38738
imp 38739 89
imp 38740 89
all 38741
imp 38742 89
imp 389 38743
imp 38744 89
imp 21122 38745
imp 38746 89
= 162 127
imp 38748 89
imp 1010 38749
imp 38750 89
imp 38751 89
all 38752
imp 38753 89
imp 389 38754
imp 38755 89
imp 2108 38756
imp 38757 89
= 37708 142
imp 38759 89
imp 5991 38760
imp 38761 89
imp 38762 89
all 38763
imp 38764 89
imp 4234 38765
imp 38766 89
imp 6593 38767
imp 38768 89
imp 38769 1017
imp 6175 38770
= 22516 394
imp 38772 89
imp 6085 38773
imp 38774 89
imp 38775 89
all 38776
imp 38777 89
imp 6081 38778
imp 38779 89
imp 5516 38780
imp 38781 89
= 19936 394
imp 38783 89
imp 6085 38784
imp 38785 89
imp 38786 89
all 38787
imp 38788 89
imp 6081 38789
imp 38790 89
imp 19306 38791
imp 38792 89
imp 38793 119
imp 38782 38794
all 38795
= 970 542
imp 38797 89
imp 969 38798
imp 38799 89
imp 38800 89
all 38801
imp 38802 89
imp 523 38803
imp 38804 89
imp 965 38805
imp 38806 89
= 3957 542
imp 38808 89
imp 969 38809
imp 38810 89
imp 38811 89
all 38812
imp 38813 89
imp 523 38814
imp 38815 89
imp 3956 38816
imp 38817 89
imp 38818 119
imp 38807 38819
all 38820
all 38821
spec 3973 17 6682
spec 38822 127 38823
spec 38796 5 38824
spec 38771 1 38825
mp 38758 38826 6682
+ 268 0
= 38828 17
imp 38829 89
imp 389 38830
imp 38831 89
= 22508 142
imp 38833 89
imp 5991 38834
imp 38835 89
imp 38836 89
all 38837
imp 38838 89
imp 4234 38839
imp 38840 89
imp 2289 38841
imp 38842 89
imp 38740 38843
imp 38762 38782
all 38845
= 762 394
imp 38847 89
imp 453 38848
imp 38849 89
imp 38850 38807
all 38851
all 38852
spec 985 17 6682
spec 38853 127 38854
spec 38846 1 38855
spec 38844 0 38856
imp 6849 89
spec 16583 127 16584
spec 112 127 6682
mp 32320 38859 38860
subst 206 0 127 6682 16589
mp 1054 6682 38862
intro 38863
mp 38858 38861 38864
mp 389 6682 38865
+ 905 0
= 38867 1
= 1 905
spec 28377 1 28378
refl 268
law 38871
subst 38869 268 1719 38870 38872
+ 1719 0
add0 1719
law 38875
= 38867 21157
refl 38828
law 38878
subst 38877 268 1719 38870 38879
subst 38868 38874 1719 38876 38880
subst 38868 1719 268 38873 38881
subst 38868 268 17 6682 38882
mp 38829 38866 38883
intro 38884
mp 38832 38857 38885
mp 38747 38827 38886
refl 163
law 38888
subst 38736 5 1 38887 38889
subst 38735 268 17 6682 38890
mp 38734 6682 38891
intro 38892
* 0 17
= 38894 1
= 3996 1
= 3996 64
refl 48
law 38898
subst 38897 0 127 7178 38899
subst 38896 268 17 6682 38900
= 1 3996
spec 49 1 6682
subst 38902 48 0 38903 38899
spec 49 5 6682
subst 38895 0 48 38904 38905
subst 38895 48 17 38901 38906
= 161 2005
subst 38908 127 0 6682 38889
subst 38735 3996 17 38907 38909
mp 38734 6682 38910
intro 38911
mp 2013 38893 38912
intro 38913
dne 38914
mp 38734 6682 38915
intro 38916
gen 38917
mp 271 6682 38918
intro 38919
dne 38920
intro 38921
intro 38922
gen 38923
gen 38924
gen 38925
mp 3990 38733 38926
intro 38927
mp 978 6682 6682
intro 38929
intro 38930
mp 980 6682 38931
intro 38932
dne 38933
= 0 17
imp 38935 89
= 2 127
imp 38937 89
all 38938
imp 38939 89
spec 16583 17 16584
mp 38940 38941 20829
subst 206 0 17 6682 16589
mp 776 6682 38943
intro 38944
mp 38936 38942 38945
mp 523 38934 38946
= 162 394
imp 38948 89
imp 1010 38949
imp 38950 89
imp 38951 89
all 38952
imp 38953 89
imp 389 38954
imp 38955 89
imp 2108 38956
mp 38955 6682 6682
intro 38958
intro 38959
mp 38957 6682 38960
intro 38961
dne 38962
mp 389 38963 38865
imp 28555 202
= 29464 394
imp 38966 89
imp 541 38967
imp 38968 89
+ 2574 17
= 38970 542
imp 38971 89
imp 3529 38972
imp 38973 89
= 6164 542
imp 38975 89
imp 5991 38976
imp 38977 89
= 142 127
imp 38979 1018
imp 38980 89
imp 38978 38981
imp 38974 38982
+ 2615 127
= 38984 549
imp 38985 89
imp 32526 38986
imp 38987 89
= 19936 549
imp 38989 89
imp 6085 38990
imp 38991 89
= 394 5
imp 18948 89
imp 38993 38994
imp 38995 89
imp 38992 38996
imp 38988 38997
all 38998
= 26508 720
imp 39000 89
imp 6854 39001
imp 39002 89
= 5885 720
imp 39004 89
imp 5855 39005
imp 39006 89
imp 35935 1018
imp 39008 89
imp 39007 39009
imp 39003 39010
all 39011
all 39012
+ 19949 17
= 39014 1414
imp 39015 89
imp 6954 39016
imp 39017 89
= 20357 1414
imp 39019 89
imp 19056 39020
imp 39021 89
imp 39022 1020
imp 39018 39023
all 39024
all 39025
all 39026
= 1002 1878
imp 39028 89
imp 1000 39029
imp 39030 89
= 1011 1878
imp 39032 89
imp 1010 39033
imp 39034 89
imp 39035 1020
imp 39031 39036
all 39037
all 39038
all 39039
all 39040
spec 1027 394 6682
spec 39041 142 39042
spec 39027 127 39043
spec 39013 5 39044
spec 38999 17 39045
spec 38983 1 39046
mp 38969 39047 6682
mp 38951 39048 6682
mp 28555 6682 6682
intro 39050
intro 39051
mp 38965 39049 39052
intro 39053
dne 39054
intro 39055
mp 38948 6682 6682
intro 39057
intro 39058
mp 38950 6682 39059
intro 39060
dne 39061
mp 38948 39056 39062
intro 39063
mp 1010 6682 6682
intro 39065
intro 39066
mp 38950 6682 39067
intro 39068
dne 39069
mp 1010 39064 39070
intro 39071
mp 38951 39072 6682
mp 28555 6682 39073
intro 39074
gen 39075
mp 38953 38964 39076
intro 39077
dne 39078
intro 39079
mp 971 6682 6682
intro 39081
intro 39082
mp 973 6682 39083
intro 39084
dne 39085
mp 971 39080 39086
intro 39087
mp 969 6682 6682
intro 39089
intro 39090
mp 973 6682 39091
intro 39092
dne 39093
mp 969 39088 39094
intro 39095
mp 974 39096 6682
mp 37 6682 39097
intro 39098
gen 39099
mp 976 38947 39100
intro 39101
dne 39102
mp 119 6682 39103
intro 39104
mp 3956 6682 6682
intro 39106
intro 39107
mp 3967 6682 39108
intro 39109
dne 39110
mp 776 39111 6682
subst 1114 1 0 39112 6841
mp 965 6682 6682
intro 39114
intro 39115
mp 980 6682 39116
intro 39117
dne 39118
mp 776 39119 6682
subst 1017 0 1 39113 39120
mp 119 6682 39121
intro 39122
mp 1589 39105 39123
intro 39124
dne 39125
intro 39126
intro 39127
gen 39128
gen 39129
gen 39130
gen 39131
mp 3974 38928 39132
intro 39133
imp 446 1017
imp 845 39135
spec 3894 5 6682
spec 39136 1 39137
mp 3500 6682 6682
intro 39139
intro 39140
mp 3502 6682 39141
intro 39142
dne 39143
mp 3497 6682 6682
intro 39145
intro 39146
mp 3499 39144 39147
intro 39148
dne 39149
spec 3496 1 39150
mp 1593 6682 6682
intro 39152
intro 39153
mp 3948 6682 39154
intro 39155
dne 39156
mp 1593 39151 39157
mp 3946 6682 6682
intro 39159
intro 39160
mp 3948 6682 39161
intro 39162
dne 39163
mp 3945 39164 32651
intro 39165
dne 39166
mp 845 39158 39167
mp 868 39138 39168
mp 3943 6682 6682
intro 39170
intro 39171
mp 3945 39164 39172
intro 39173
dne 39174
spec 3942 5 39175
mp 3494 6682 6682
intro 39177
intro 39178
mp 3502 6682 39179
intro 39180
dne 39181
mp 3494 39176 39182
mp 272 6682 6682
intro 39184
intro 39185
mp 3499 39144 39186
intro 39187
dne 39188
mp 272 39183 39189
mp 298 39169 39190
intro 39191
intro 39192
gen 39193
gen 39194
gen 39195
gen 39196
mp 3955 39134 39197
intro 39198
= 69 0
= 0 69
= 246 378
imp 39202 89
all 39203
imp 39204 89
spec 6716 69 6717
= 246 905
imp 39207 89
all 39208
imp 39209 89
imp 259 39210
imp 389 39211
spec 266 17 6682
spec 39212 5 39213
mp 523 39214 38946
imp 29984 89
= 2 17
imp 39217 89
all 39218
imp 39219 89
spec 16583 5 16584
mp 39220 39221 35376
subst 206 0 5 6682 16589
mp 796 6682 39223
intro 39224
mp 39216 39222 39225
mp 255 39215 39226
mp 39205 39206 39227
= 1 378
subst 39229 69 0 6682 29484
mp 39201 39228 39230
intro 39231
= 48 378
imp 39233 89
all 39234
imp 39235 89
spec 1100 69 6682
= 59 1001
imp 39238 89
all 39239
imp 39240 89
= 70 378
imp 39242 89
all 39243
imp 39244 89
imp 37767 3942
all 39246
imp 2558 3495
all 39248
imp 39249 89
imp 272 39250
imp 39251 89
imp 39252 89
imp 32395 39253
imp 39254 89
imp 2314 3504
imp 39255 39256
all 39257
all 39258
spec 3509 17 6682
spec 39259 5 39260
spec 39247 1 39261
spec 3506 69 39262
mp 3934 39263 6682
mp 29459 39264 29486
= 3855 69
spec 39243 17 6682
subst 39229 69 3855 22686 29484
mp 39266 39267 39268
intro 39269
mp 39245 39265 39270
subst 39241 1 0 6682 39271
mp 39236 39237 39272
mp 39200 39232 39273
intro 39274
intro 39275
intro 39276
intro 39277
gen 39278
gen 39279
gen 39280
mp 3940 39199 39281
intro 39282
imp 3848 89
imp 2406 89
spec 3890 1 6682
spec 3889 51 39286
spec 125 1 6682
spec 124 51 39288
spec 3896 1 6682
mp 2406 39290 6682
mp 1112 39289 39291
mp 3848 6682 39292
intro 39293
mp 39285 39287 39294
mp 3926 6682 39295
intro 39296
spec 3899 1 6682
spec 3898 51 39298
mp 3848 39299 6682
mp 3926 6682 39300
intro 39301
mp 39284 39297 39302
intro 39303
dne 39304
gen 39305
mp 3927 39283 39306
intro 39307
imp 2752 1976
imp 2326 2288
all 39310
imp 30211 2696
all 39312
all 39313
spec 2218 127 6682
spec 39314 17 39315
spec 39311 5 39316
spec 39309 1 39317
mp 1605 39318 6682
mp 1526 39319 6682
mp 796 6682 39320
intro 39321
gen 39322
mp 1607 6682 39323
intro 39324
dne 39325
intro 39326
gen 39327
intro 39328
gen 39329
gen 39330
mp 3900 39308 39331
intro 39332
spec 3894 1 6682
spec 3893 51 39334
mp 2406 39335 6682
spec 97 1 6682
mp 97 39336 39337
intro 39338
gen 39339
mp 3897 39333 39340
intro 39341
imp 294 1017
imp 136 39343
spec 229 5 6682
spec 39344 1 39345
mp 868 35779 6682
mp 207 39347 6682
mp 123 39346 39348
spec 1141 5 35171
mp 298 39350 6682
mp 1135 39351 6682
mp 219 39349 39352
mp 119 6682 39353
intro 39354
subst 119 0 5 29991 6682
intro 39356
= 48 17
imp 39358 89
all 39359
imp 39360 89
spec 1100 5 6682
subst 446 1 0 6682 6682
mp 39361 39362 39363
mp 796 39357 39364
subst 1114 1 5 39365 6841
mp 119 6682 39366
intro 39367
mp 207 39355 39368
intro 39369
dne 39370
mp 119 6682 39371
intro 39372
subst 1017 0 1 6842 6682
intro 39374
spec 1100 1 6682
subst 298 5 0 6682 6682
mp 1099 39376 39377
mp 206 39375 39378
mp 119 6682 39379
intro 39380
mp 1135 39373 39381
intro 39382
dne 39383
intro 39384
intro 39385
gen 39386
gen 39387
mp 3895 39342 39388
intro 39389
imp 1526 2189
= 1719 127
imp 39392 89
imp 34905 39393
imp 39394 89
imp 39395 89
all 39396
imp 39397 89
imp 932 89
imp 1589 39399
imp 1588 39400
imp 39401 89
imp 39398 39402
imp 39403 89
imp 39404 89
imp 31465 39405
imp 39406 89
imp 39407 89
imp 39391 39408
imp 39409 89
imp 1975 2189
imp 1054 2189
imp 34919 2110
imp 39413 89
imp 39414 89
all 39415
imp 39416 89
imp 39417 2118
imp 39418 89
imp 39419 89
imp 39412 39420
imp 39421 89
imp 39422 89
imp 39411 39423
imp 39424 89
imp 39425 776
imp 2029 39426
= 142 5
imp 5529 39428
imp 35215 39429
all 39430
all 39431
= 1719 549
imp 39433 89
imp 2911 39434
imp 39435 89
imp 39436 89
all 39437
imp 39438 89
= 2924 127
imp 39440 89
all 39441
imp 39442 89
imp 39443 89
imp 2923 39444
imp 2922 39445
imp 39446 89
imp 39439 39447
imp 39448 89
imp 39449 89
imp 2880 39450
imp 39451 89
imp 39452 89
imp 2878 39453
imp 39454 89
imp 26938 1016
imp 39455 39456
all 39457
all 39458
all 39459
imp 4160 2260
imp 39461 89
imp 39462 89
all 39463
imp 39464 89
imp 2270 27416
imp 4124 39466
imp 39467 89
imp 39465 39468
imp 39469 89
imp 39470 89
imp 2227 39471
imp 39472 89
imp 39473 89
imp 4146 39474
imp 39475 89
imp 29771 1016
imp 39476 39477
all 39478
all 39479
all 39480
all 39481
spec 2333 127 6682
spec 39482 17 39483
spec 39460 5 39484
spec 39432 1 39485
spec 2329 0 39486
spec 39427 17 39487
mp 1605 39488 6682
mp 39391 6682 21144
mp 31465 6682 21144
imp 1371 1704
all 39492
all 39493
imp 39494 1395
imp 39495 89
imp 39496 89
imp 1367 39497
imp 39498 89
imp 39499 89
all 39500
imp 39501 89
imp 39502 89
all 39503
imp 39504 89
= 16545 17
imp 39506 89
imp 39505 39507
imp 39508 89
spec 39396 51 6682
spec 1406 127 6682
mp 39505 6682 39511
spec 56 17 6682
mp 39506 39512 39513
intro 39514
mp 39509 39510 39515
intro 39516
mp 39398 6682 39517
intro 8740
mp 39401 39518 39519
intro 39520
mp 39404 39491 39521
intro 39522
mp 39407 39490 39523
intro 39524
mp 39410 39489 39525
mp 796 6682 39526
intro 39527
gen 39528
mp 1607 6682 39529
intro 39530
dne 39531
intro 39532
gen 39533
intro 39534
gen 39535
gen 39536
mp 3891 39390 39537
intro 39538
imp 3675 89
spec 213 1 6682
mp 207 39541 6682
imp 4305 89
all 39543
imp 39544 89
subst 797 5 208 6682 8006
= 1212 1619
imp 39547 89
all 39548
imp 39549 89
imp 39550 89
imp 3817 39551
imp 39552 89
imp 39553 89
imp 4384 39554
imp 39555 89
imp 39556 89
all 39557
imp 39558 89
imp 3813 39559
imp 1877 39560
imp 39561 89
imp 3809 39562
imp 39563 89
imp 39564 89
imp 4370 39565
imp 39566 89
imp 39567 89
all 39568
imp 39569 89
spec 3843 17 6682
imp 2187 89
imp 20763 969
spec 589 17 6682
spec 39573 51 39574
mp 39572 39575 6682
mp 2051 39571 39576
spec 39570 1 39577
subst 7244 208 5 39546 39578
mp 39545 6682 39579
intro 39580
gen 39581
mp 211 39542 39582
intro 39583
dne 39584
mp 3883 6682 39585
intro 39586
spec 3881 0 6682
imp 2187 2189
imp 39494 1650
imp 39590 89
imp 39591 89
imp 1367 39592
imp 39593 89
imp 39594 89
all 39595
imp 39596 89
imp 39597 89
all 39598
imp 39599 89
imp 39600 3789
imp 39601 89
imp 39602 89
all 39603
imp 39604 89
imp 259 39605
imp 2051 39606
imp 39607 89
imp 3677 39608
imp 39609 89
imp 39610 89
imp 39589 39611
imp 39612 89
spec 3876 5 6682
subst 39613 0 1 6842 39614
mp 3713 39588 39615
intro 39616
mp 3883 6682 39617
intro 39618
mp 207 39587 39619
intro 39620
dne 39621
mp 3883 6682 39622
intro 39623
imp 2187 39613
spec 3879 5 6682
spec 39625 1 39626
mp 3675 39627 6682
mp 3713 39588 39628
intro 39629
mp 3883 6682 39630
intro 39631
mp 39540 39624 39632
intro 39633
dne 39634
gen 39635
gen 39636
mp 3885 39539 39637
intro 39638
mp 3676 6682 21144
mp 3677 6682 21144
imp 136 1111
imp 2051 39642
spec 27790 5 27791
spec 39643 51 39644
mp 1240 39645 6682
mp 3675 39646 6682
mp 27784 27785 39647
intro 39648
dne 39649
intro 39650
intro 39651
mp 3707 39641 39652
intro 39653
mp 3710 39640 39654
intro 39655
intro 39656
gen 39657
gen 39658
mp 3880 39639 39659
intro 39660
mp 3849 6682 21144
mp 3850 6682 21144
imp 18336 89
all 39664
imp 39665 89
imp 112 259
imp 3854 39667
spec 16649 0 16650
spec 39668 0 39669
mp 3854 39670 6682
spec 107 0 6682
mp 39666 39671 39672
mp 3854 32342 39673
intro 39674
dne 39675
intro 39676
intro 39677
mp 3870 39663 39678
intro 39679
mp 3873 39662 39680
intro 39681
gen 39682
mp 3877 39661 39683
intro 39684
= 28222 0
imp 39686 206
= 246 1375
imp 39688 89
all 39689
imp 39690 89
= 8 1211
imp 39692 89
all 39693
imp 39694 89
s 1211
+ 39696 1
= 39697 3718
imp 39698 89
all 39699
imp 39700 89
imp 39701 89
imp 39695 39702
imp 39703 89
imp 39704 89
imp 2105 39705
imp 39706 89
imp 39707 89
all 39708
imp 39709 89
imp 39691 39710
imp 2051 39711
imp 39712 89
imp 39687 39713
imp 39714 89
imp 39715 89
imp 3717 39716
imp 39717 89
imp 39718 89
all 39719
imp 39720 89
imp 3841 39721
all 39722
imp 3901 206
= 1107 3692
imp 39725 89
all 39726
imp 39727 89
imp 39728 89
imp 3848 39729
imp 39730 89
imp 39731 89
imp 1479 39732
imp 39733 89
imp 39734 89
all 39735
imp 39736 89
imp 32818 39737
imp 1240 39738
imp 39739 89
imp 39724 39740
imp 39741 89
imp 39742 89
imp 4332 39743
imp 39744 89
imp 39745 89
all 39746
imp 39747 89
ind 3841
imp 3901 2189
= 1107 3855
imp 39751 89
all 39752
imp 39753 89
imp 39754 89
imp 3848 39755
imp 39756 89
imp 39757 89
imp 1661 39758
imp 39759 89
imp 39760 89
all 39761
imp 39762 89
imp 32818 39763
imp 1111 39764
imp 39765 89
imp 39750 39766
imp 39767 89
imp 39768 89
imp 3849 39769
imp 39770 89
spec 39746 0 6682
spec 3715 1 6682
spec 3714 51 39773
mp 1111 39774 6682
mp 39771 39772 39775
intro 39776
mp 39748 39749 39777
= 1375 0
imp 39779 206
= 246 1211
imp 39781 89
all 39782
imp 39783 89
= 8 1491
imp 39785 89
all 39786
imp 39787 89
s 1491
+ 39789 1
= 39790 1372
imp 39791 89
all 39792
imp 39793 89
imp 39794 89
imp 39788 39795
imp 39796 89
imp 39797 89
imp 1774 39798
imp 39799 89
imp 39800 89
all 39801
imp 39802 89
imp 39784 39803
imp 1588 39804
imp 39805 89
imp 39780 39806
imp 39807 89
imp 39808 89
imp 4292 39809
imp 39810 89
imp 39811 89
all 39812
imp 39813 89
imp 32965 206
= 8 591
imp 39816 89
all 39817
imp 39818 89
+ 1491 1
= 39820 1372
imp 39821 89
all 39822
imp 39823 89
imp 39824 89
imp 39819 39825
imp 39826 89
imp 39827 89
imp 1774 39828
imp 39829 89
imp 39830 89
all 39831
imp 39832 89
imp 32983 39833
imp 1588 39834
imp 39835 89
imp 39815 39836
imp 39837 89
imp 39838 89
imp 4292 39839
imp 39840 89
imp 39841 39833
imp 32983 39842
imp 1588 39843
imp 7241 7233
imp 255 39845
imp 1877 39846
all 39847
spec 3744 17 6682
spec 39848 6 39849
spec 39844 1 39850
mp 2051 39851 6682
spec 250 5 6682
mp 3813 39852 39853
mp 3838 39854 6682
= 1211 0
imp 39856 206
= 246 1491
imp 39858 89
all 39859
imp 39860 89
= 8 28676
imp 39862 89
all 39863
imp 39864 89
s 28676
+ 39866 1
= 39867 1619
imp 39868 89
all 39869
imp 39870 89
imp 39871 89
imp 39865 39872
imp 39873 89
imp 39874 89
imp 4384 39875
imp 39876 89
imp 39877 89
all 39878
imp 39879 89
imp 39861 39880
imp 1877 39881
imp 39882 89
imp 39857 39883
imp 39884 89
imp 39885 89
imp 4370 39886
imp 39887 89
imp 39888 89
all 39889
imp 39890 89
imp 1526 3808
imp 39779 3808
= 184 1923
imp 39894 89
all 39895
imp 39896 89
imp 39897 1547
all 39898
all 39899
* 28676 5
s 39901
= 695 39902
imp 39903 89
all 39904
imp 39905 89
* 1 39902
+ 39907 127
= 17 39908
imp 39909 89
all 39910
imp 39911 89
imp 39912 89
imp 39906 39913
imp 39914 89
imp 39915 89
imp 39900 39916
imp 39917 89
imp 39918 89
imp 1367 39919
imp 39920 89
imp 39921 89
all 39922
imp 39923 89
imp 39924 89
all 39925
imp 39926 89
imp 39927 39798
imp 39928 89
imp 39929 89
all 39930
imp 39931 89
imp 39784 39932
imp 1588 39933
imp 39934 89
imp 39893 39935
imp 39936 89
imp 39937 89
imp 39892 39938
imp 39939 89
spec 39889 6 6682
imp 1975 32965
imp 206 32965
imp 35542 24031
imp 39944 89
imp 39945 89
imp 1367 39946
imp 39947 89
imp 39948 89
all 39949
imp 39950 89
imp 39951 89
all 39952
imp 39953 89
= 184 1619
imp 39955 89
all 39956
imp 39957 89
imp 39958 89
imp 219 39959
imp 39960 89
imp 39961 89
imp 39954 39962
imp 39963 89
imp 39964 89
all 39965
imp 39966 89
imp 259 39967
imp 1877 39968
imp 39969 89
imp 39943 39970
imp 39971 89
imp 39972 89
imp 39942 39973
imp 39974 89
+ 3718 1
= 39976 1211
imp 39977 89
all 39978
imp 39979 89
+ 2370 1
= 39981 5
imp 39982 89
all 39983
imp 39984 89
= 8 2370
imp 39986 89
all 39987
imp 39988 89
= 3718 1
imp 39989 39990
imp 39985 39991
spec 229 1719 6682
spec 39992 1375 39993
= 39790 5
imp 39995 89
all 39996
imp 39997 89
imp 39998 89
imp 39999 39788
spec 1177 1375 6682
spec 40000 1719 40001
mp 39702 40002 6682
mp 39980 39994 40003
mp 3821 40004 6682
imp 1484 1704
all 40006
all 40007
s 26900
+ 40009 1
= 40010 1493
imp 40011 89
all 40012
imp 40013 89
+ 1498 26900
= 17 40015
imp 40016 89
all 40017
imp 40018 89
imp 40019 89
imp 40014 40020
imp 40021 89
imp 40022 89
imp 40008 40023
imp 40024 89
imp 40025 89
imp 1367 40026
imp 40027 89
imp 40028 89
all 40029
imp 40030 89
imp 40031 89
all 40032
imp 40033 89
imp 39927 39975
imp 1877 40035
imp 2303 34747
imp 40037 89
imp 40038 89
all 40039
imp 40040 89
imp 259 40041
imp 2269 40042
imp 40043 89
imp 3781 40044
imp 40045 89
imp 40046 89
imp 2288 40047
imp 40048 89
imp 4384 40049
imp 2269 40050
all 40051
spec 3806 127 6682
spec 40052 6 40053
spec 40036 1719 40054
mp 1588 40055 6682
s 21998
+ 40057 1
= 40058 39902
imp 40059 89
all 40060
imp 40061 89
+ 39907 21998
= 17 40063
imp 40064 89
all 40065
imp 40066 89
imp 40067 89
imp 40062 40068
imp 40069 89
imp 40070 89
imp 39900 40071
imp 40072 89
imp 40073 89
imp 1367 40074
imp 40075 89
imp 40076 89
all 40077
imp 40078 89
imp 40079 89
all 40080
imp 40081 89
imp 1577 40082
imp 1484 1894
all 40084
all 40085
= 35545 1493
imp 40087 89
all 40088
imp 40089 89
+ 1498 35543
= 17 40091
imp 40092 89
all 40093
imp 40094 89
imp 40095 89
imp 40090 40096
imp 40097 89
imp 40098 89
imp 40086 40099
imp 40100 89
imp 40101 89
imp 1367 40102
imp 40103 89
imp 40104 89
all 40105
imp 40106 89
imp 40107 89
all 40108
imp 40109 89
imp 4384 40110
all 40111
spec 1521 127 6682
spec 40112 5 40113
spec 40083 1 40114
mp 2105 40115 6682
mp 40034 40056 40116
subst 39975 1719 1375 40005 40117
mp 39940 39941 40118
intro 40119
mp 39891 6682 40120
intro 40121
imp 39779 796
imp 1577 39798
imp 40124 89
imp 40125 89
all 40126
imp 40127 89
imp 39784 40128
imp 1588 40129
imp 40130 89
imp 40123 40131
imp 40132 89
imp 40133 89
imp 1527 40134
imp 40135 89
spec 39889 5 6682
imp 39856 776
imp 2004 39875
imp 40139 89
imp 40140 89
all 40141
imp 40142 89
imp 39861 40143
imp 1877 40144
imp 40145 89
imp 40138 40146
imp 40147 89
imp 40148 89
imp 1976 40149
imp 40150 89
imp 39794 40151
imp 39788 40152
imp 1577 40153
imp 39861 40154
imp 1877 40155
= 246 28676
imp 40157 89
all 40158
imp 40159 89
= 1491 0
imp 40161 796
= 8 24015
imp 40163 89
all 40164
imp 40165 89
s 24015
+ 40167 1
= 40168 1449
imp 40169 89
all 40170
imp 40171 89
imp 40172 89
imp 40166 40173
imp 40174 89
imp 40175 89
imp 2303 40176
imp 40177 89
imp 40178 89
all 40179
imp 40180 89
imp 40160 40181
imp 2269 40182
imp 40183 89
imp 40162 40184
imp 40185 89
imp 40186 89
imp 2288 40187
imp 40188 89
imp 39871 40189
imp 39865 40190
imp 4384 40191
imp 40160 40192
imp 2269 40193
all 40194
= 695 1449
imp 40196 89
all 40197
imp 40198 89
= 592 1689
imp 40200 89
all 40201
imp 40202 89
imp 40203 89
imp 393 40204
imp 40205 89
imp 40206 89
imp 2710 40207
imp 40208 89
imp 40209 89
all 40210
imp 40211 89
imp 523 40212
imp 2458 40213
imp 40214 89
imp 965 40215
imp 40216 89
imp 40217 89
imp 2696 40218
imp 40219 89
imp 40199 40220
imp 294 40221
imp 4435 40222
imp 523 40223
imp 2458 40224
all 40225
all 40226
spec 3774 127 6682
spec 40227 1375 40228
spec 40195 5 40229
spec 40156 1 40230
mp 1588 40231 6682
spec 250 183 6682
mp 39784 40232 40233
mp 2105 40234 6682
= 695 1211
imp 40236 89
all 40237
imp 40238 89
= 25 591
imp 40240 89
all 40241
imp 40242 89
imp 4272 123
imp 40243 40244
spec 139 183 34597
spec 40245 1375 40246
mp 3817 40247 6682
spec 117 183 6682
mp 40239 40248 40249
mp 39695 40235 40250
mp 39701 40251 6682
mp 40136 40137 40252
intro 40253
mp 39891 6682 40254
intro 40255
mp 39702 40122 40256
intro 40257
dne 40258
intro 40259
mp 3821 6682 6682
intro 40261
intro 40262
mp 3823 6682 40263
intro 40264
dne 40265
mp 3821 40260 40266
intro 40267
mp 3817 6682 6682
intro 40269
intro 40270
mp 3823 6682 40271
intro 40272
dne 40273
mp 3817 40268 40274
intro 40275
mp 3824 6682 6682
intro 40277
intro 40278
mp 3826 6682 40279
intro 40280
dne 40281
mp 3824 40276 40282
intro 40283
mp 2105 6682 6682
intro 40285
intro 40286
mp 3826 6682 40287
intro 40288
dne 40289
mp 2105 40284 40290
intro 40291
mp 3827 40292 6682
mp 39891 6682 40293
intro 40294
gen 40295
mp 3829 39855 40296
intro 40297
dne 40298
mp 39814 6682 40299
intro 40300
gen 40301
mp 3840 6682 40302
intro 40303
dne 40304
intro 40305
gen 40306
mp 39723 39778 40307
intro 40308
gen 40309
mp 3844 39685 40310
intro 40311
= 7 3692
imp 40313 89
all 40314
imp 40315 89
= 695 1372
imp 40317 89
all 40318
imp 40319 89
imp 40320 89
imp 294 40321
imp 40322 89
imp 40323 89
imp 3039 40324
imp 40325 89
imp 40326 89
all 40327
imp 40328 89
imp 255 40329
imp 1588 40330
imp 40331 89
imp 4911 40332
imp 40333 89
imp 40334 89
imp 3028 40335
imp 40336 89
imp 3785 40337
imp 219 40338
imp 1718 40339
imp 255 40340
imp 1588 40341
imp 1908 4392
imp 40343 89
imp 40344 89
all 40345
imp 40346 89
imp 523 40347
imp 1877 40348
imp 40349 89
imp 965 40350
imp 40351 89
imp 40352 89
imp 2054 40353
imp 40354 89
imp 40320 40355
imp 294 40356
imp 1774 40357
imp 523 40358
imp 1877 40359
all 40360
imp 2303 4443
imp 40362 89
imp 40363 89
all 40364
imp 40365 89
imp 523 40366
imp 2269 40367
imp 40368 89
imp 965 40369
imp 40370 89
imp 40371 89
imp 2288 40372
imp 40373 89
imp 7224 40374
imp 294 40375
imp 4384 40376
imp 523 40377
imp 2269 40378
all 40379
all 40380
spec 3774 17 6682
spec 40381 1 40382
spec 40361 5 40383
spec 40342 1 40384
mp 2051 40385 6682
imp 1718 259
imp 1774 259
all 40388
spec 3779 17 6682
mp 523 40390 21432
spec 40389 5 40391
spec 40387 1 40392
mp 1479 40393 6682
mp 259 40386 40394
mp 1479 40395 6682
spec 107 1 6682
mp 107 40396 40397
+ 1354 1
= 40399 3692
imp 40400 89
all 40401
imp 40402 89
= 7 1354
imp 40404 89
all 40405
imp 40406 89
= 184 16546
imp 40408 89
all 40409
imp 40410 89
= 16547 5
imp 40412 89
all 40413
imp 40414 89
imp 40415 201
imp 40411 40416
s 55
spec 14747 40418 14748
spec 40417 2005 40419
= 208 40418
= 6 1
imp 40422 201
spec 125 208 6682
spec 40423 40418 40424
= 1 1354
= 1354 1
= 1 17674
= 17674 1
s 21157
= 22282 208
refl 40430
law 40432
subst 40431 21157 1 21500 40433
addS 1 0
law 40435
subst 40429 40430 208 40434 40436
refl 5570
law 40438
subst 40428 5570 208 40437 40439
= 1354 208
spec 56 1 6682
refl 40418
law 40443
subst 40441 55 1 40442 40444
subst 40427 208 5570 40440 40445
subst 40427 5570 246 17846 40446
subst 40426 40418 246 40447 40444
subst 40422 5570 246 17846 40440
subst 40422 246 40418 40448 40449
mp 40421 40425 40450
mp 40407 40420 40451
= 3957 3692
imp 40453 89
all 40454
imp 40455 89
= 40399 163
imp 40457 89
all 40458
imp 40459 89
= 16547 161
imp 40461 89
all 40462
imp 40463 89
imp 22484 40415
imp 40464 40465
* 51 127
s 40467
+ 40468 1
= 40469 17
imp 40470 89
all 40471
imp 40472 89
= 40469 5
imp 40474 89
all 40475
imp 40476 89
imp 123 40477
imp 40473 40478
all 40479
spec 140 40418 6682
spec 40480 70 40481
spec 40466 2005 40482
= 16547 905
imp 40484 89
all 40485
imp 40486 89
imp 123 40487
imp 255 40488
imp 1588 40489
= 16547 872
imp 40491 89
all 40492
imp 40493 89
imp 123 40494
imp 255 40495
imp 1877 40496
all 40497
spec 16564 17 16565
spec 40498 1 40499
spec 40490 1 40500
mp 2051 40501 6682
mp 259 40502 40394
mp 107 40503 40397
mp 40460 40483 40504
= 163 1
imp 40506 22484
spec 125 70 6682
spec 40507 2005 40508
spec 22684 1 22685
mp 28047 40509 40510
mp 40456 40505 40511
mp 40403 40452 40512
mp 40316 40398 40513
intro 40514
intro 40515
gen 40516
gen 40517
gen 40518
mp 3807 40312 40519
intro 40520
imp 1688 259
all 40522
imp 3777 40523
all 40524
imp 1661 259
all 40526
ind 3777
imp 3691 1112
spec 1663 5 6682
spec 40529 1 40530
mp 1661 40531 6682
subst 1114 1 51 40532 6841
spec 107 51 6682
subst 259 51 1 40533 40534
intro 40535
gen 40536
mp 40527 40528 40537
imp 39897 1704
all 40539
all 40540
imp 40541 39916
imp 40542 89
imp 40543 89
imp 1367 40544
imp 40545 89
imp 40546 89
all 40547
imp 40548 89
imp 40549 89
all 40550
imp 40551 89
= 5 5398
imp 40553 89
imp 3039 40554
imp 40555 89
imp 40556 89
all 40557
imp 40558 89
imp 40552 40559
imp 1484 1547
all 40561
all 40562
imp 40563 1677
imp 40564 89
imp 40565 89
imp 1367 40566
imp 40567 89
imp 40568 89
all 40569
imp 40570 89
imp 40571 89
all 40572
imp 40573 89
= 5 35536
imp 40575 89
imp 1908 40576
imp 40577 89
imp 40578 89
all 40579
imp 40580 89
imp 40574 40581
all 40582
spec 1729 17 6682
spec 40583 5 40584
spec 40560 1 40585
mp 1688 40586 6682
mp 1720 6682 6682
intro 40588
intro 40589
mp 1722 6682 40590
intro 40591
dne 40592
subst 797 5 1719 40593 8006
spec 266 1 6682
spec 265 127 40595
imp 3039 259
spec 40597 1 6682
mp 1718 6682 6682
intro 40599
intro 40600
mp 1722 6682 40601
intro 40602
dne 40603
mp 1718 40598 40604
mp 259 40596 40605
mp 389 40606 6682
subst 259 1719 5 40594 40607
mp 255 6682 40608
intro 40609
gen 40610
mp 1725 40587 40611
intro 40612
dne 40613
intro 40614
gen 40615
intro 40616
gen 40617
mp 40525 40538 40618
intro 40619
gen 40620
mp 3780 40521 40621
intro 40622
imp 8976 1111
imp 1877 40624
spec 27790 127 27791
spec 40625 51 40626
mp 1588 40627 6682
mp 1526 40628 6682
mp 27784 27785 40629
intro 40630
dne 40631
intro 40632
mp 1527 6682 40633
= 128 0
imp 40635 89
all 40636
imp 40637 89
spec 21427 0 21428
mp 523 40639 6682
imp 18948 665
spec 125 17 6682
spec 40641 0 40642
mp 776 40643 6682
mp 40638 40640 40644
mp 3854 32342 40645
intro 40646
dne 40647
intro 40648
mp 965 6682 40649
spec 3756 1 6682
mp 294 6682 6682
mp 3722 40652 6682
intro 40653
mp 3725 40285 40654
intro 40655
mp 3728 40651 40656
intro 40657
intro 40658
intro 40659
mp 3760 40650 40660
intro 40661
mp 3763 40634 40662
intro 40663
intro 40664
intro 40665
intro 40666
intro 40667
intro 40668
gen 40669
gen 40670
gen 40671
gen 40672
mp 3775 40623 40673
intro 40674
mp 3736 6682 6682
intro 40676
intro 40677
mp 3738 6682 40678
intro 40679
dne 40680
mp 3733 6682 6682
intro 40682
intro 40683
mp 3735 40681 40684
intro 40685
dne 40686
mp 2051 40687 6682
mp 255 40688 6682
intro 40689
intro 40690
intro 40691
gen 40692
gen 40693
gen 40694
mp 3745 40675 40695
intro 40696
imp 1637 1395
imp 40698 89
imp 40699 89
imp 1367 40700
imp 40701 89
imp 40702 89
all 40703
imp 40704 89
imp 40705 89
all 40706
imp 40707 89
= 7 16545
imp 40709 89
all 40710
imp 40711 89
imp 40712 89
imp 259 40713
imp 40714 89
imp 40715 89
imp 40708 40716
imp 40717 89
spec 3703 51 6682
spec 1406 5 6682
mp 40708 6682 40720
mp 259 6682 6682
= 1 16545
spec 56 5 6682
refl 1353
law 40725
subst 40723 1353 5 40724 40726
subst 201 5 1353 40727 6682
mp 40712 40722 40728
intro 40729
mp 40715 40721 40730
intro 40731
mp 40718 40719 40732
intro 40733
intro 40734
intro 40735
mp 3707 39641 40736
intro 40737
mp 3710 39640 40738
intro 40739
intro 40740
gen 40741
gen 40742
mp 3716 40697 40743
intro 40744
imp 3336 259
spec 3220 17 6682
spec 40746 1 40747
mp 3207 40748 6682
mp 259 6718 40749
mp 6714 40750 6842
intro 40751
imp 3336 845
imp 4577 40753
imp 4537 40754
imp 4522 40755
= 184 6892
imp 40757 89
all 40758
imp 40759 89
+ 6897 17
= 549 40761
imp 40762 89
all 40763
imp 40764 89
imp 40765 89
imp 40760 40766
imp 40767 89
imp 4990 868
imp 6890 40769
imp 40768 40770
imp 6920 40771
all 40772
imp 3529 6986
all 40774
all 40775
all 40776
imp 40777 3642
imp 3544 40778
imp 6935 40779
all 40780
all 40781
= 1414 3518
imp 40783 89
all 40784
imp 40785 89
imp 40786 89
imp 3516 40787
imp 40788 89
= 1414 492
imp 40790 89
all 40791
imp 40792 89
imp 40793 89
imp 490 40794
imp 40795 89
= 2479 3537
imp 40797 89
all 40798
imp 40799 89
imp 40800 89
imp 3535 40801
imp 40802 89
= 2479 3552
imp 40804 89
all 40805
imp 40806 89
imp 40807 89
imp 3550 40808
imp 40809 89
imp 40810 3575
imp 40803 40811
imp 3529 40812
all 40813
all 40814
all 40815
imp 40816 3642
imp 40796 40817
imp 40789 40818
all 40819
all 40820
all 40821
spec 3661 142 6682
spec 40822 127 40823
spec 40782 17 40824
spec 40773 5 40825
spec 40756 1 40826
mp 3525 40827 6682
mp 499 40828 6682
mp 3581 40829 6682
mp 3207 40830 6682
subst 298 5 0 6682 40831
mp 1099 39376 40832
mp 206 40752 40833
intro 40834
mp 796 40835 39223
intro 40836
mp 39216 39222 40837
intro 40838
intro 40839
intro 40840
intro 40841
gen 40842
gen 40843
gen 40844
gen 40845
gen 40846
mp 3671 40745 40847
intro 40848
imp 4247 298
imp 259 40850
all 40851
imp 40852 845
imp 4577 40853
imp 4537 40854
imp 4522 40855
imp 6123 298
imp 259 40857
all 40858
imp 40859 868
imp 6890 40860
imp 40768 40861
imp 6920 40862
all 40863
imp 40777 3585
imp 3544 40865
imp 6935 40866
all 40867
all 40868
imp 40816 3585
imp 40796 40870
imp 40789 40871
all 40872
all 40873
all 40874
spec 3592 142 6682
spec 40875 127 40876
spec 40869 17 40877
spec 40864 5 40878
spec 40856 1 40879
mp 3525 40880 6682
mp 499 40881 6682
mp 3581 40882 6682
spec 3653 1 6682
spec 3652 127 40884
mp 259 40885 6682
mp 393 40886 6682
spec 40769 5 40887
mp 3641 40888 6682
intro 40889
intro 40890
gen 40891
mp 3584 40883 40892
intro 40893
intro 40894
intro 40895
intro 40896
gen 40897
gen 40898
gen 40899
gen 40900
gen 40901
mp 3662 40849 40902
intro 40903
imp 4990 1914
imp 4234 40905
spec 3596 127 6682
spec 40906 1 40907
mp 389 40908 6682
mp 3336 40909 6682
mp 1593 32401 40910
imp 3336 868
imp 4861 40912
imp 3438 40769
all 40914
imp 6753 3642
all 40916
all 40917
imp 8976 40918
spec 3647 127 6682
spec 40919 17 40920
mp 147 40921 6682
spec 40915 1 40922
spec 40913 5 40923
mp 3336 40924 6682
mp 3232 40925 6682
mp 298 40911 40926
mp 3494 6682 40927
intro 40928
gen 40929
mp 8989 8990 40930
intro 40931
dne 40932
intro 40933
gen 40934
intro 40935
intro 40936
gen 40937
gen 40938
mp 3654 40904 40939
intro 40940
+ 1414 394
= 184 40942
imp 40943 89
all 40944
imp 40945 89
imp 40946 3104
all 40947
all 40948
s 6491
* 40950 5
s 40951
= 592 40952
imp 40953 89
all 40954
imp 40955 89
* 1 40952
+ 40957 142
= 17 40958
imp 40959 89
all 40960
imp 40961 89
imp 40962 89
imp 40956 40963
imp 40964 89
imp 40965 89
imp 40949 40966
imp 40967 89
imp 40968 89
imp 1367 40969
imp 40970 89
imp 40971 89
all 40972
imp 40973 89
imp 40974 89
all 40975
imp 40976 89
+ 1878 542
= 184 40978
imp 40979 89
all 40980
imp 40981 89
imp 40982 3104
all 40983
all 40984
+ 720 142
s 40986
* 40987 5
s 40988
= 695 40989
imp 40990 89
all 40991
imp 40992 89
* 1 40989
+ 40994 127
= 17 40995
imp 40996 89
all 40997
imp 40998 89
imp 40999 89
imp 40993 41000
imp 41001 89
imp 41002 89
imp 40985 41003
imp 41004 89
imp 41005 89
imp 1367 41006
imp 41007 89
imp 41008 89
all 41009
imp 41010 89
imp 41011 89
all 41012
imp 41013 89
imp 41014 1593
imp 27924 3104
all 41016
all 41017
= 695 27931
imp 41019 89
all 41020
imp 41021 89
+ 27936 127
= 17 41023
imp 41024 89
all 41025
imp 41026 89
imp 41027 89
imp 41022 41028
imp 41029 89
imp 41030 89
imp 41018 41031
imp 41032 89
imp 41033 89
imp 1367 41034
imp 41035 89
imp 41036 89
all 41037
imp 41038 89
imp 41039 89
all 41040
imp 41041 89
imp 41042 1914
all 41043
imp 27963 3104
all 41045
all 41046
= 695 27970
imp 41048 89
all 41049
imp 41050 89
+ 27975 127
= 17 41052
imp 41053 89
all 41054
imp 41055 89
imp 41056 89
imp 41051 41057
imp 41058 89
imp 41059 89
imp 41047 41060
imp 41061 89
imp 41062 89
imp 1367 41063
imp 41064 89
imp 41065 89
all 41066
imp 41067 89
imp 41068 89
all 41069
imp 41070 89
imp 41071 845
all 41072
all 41073
imp 5074 41074
spec 3629 142 6682
spec 41075 17 41076
mp 12308 41077 6682
spec 41044 1 41078
spec 41015 5 41079
= 3258 12351
imp 41081 89
all 41082
imp 41083 89
+ 12356 394
= 17 41085
imp 41086 89
all 41087
imp 41088 89
imp 41089 89
imp 41084 41090
imp 41091 89
imp 41092 89
imp 12349 41093
imp 41094 89
imp 41095 89
imp 1367 41096
imp 41097 89
imp 41098 89
all 41099
imp 41100 89
imp 41101 89
all 41102
imp 41103 89
= 1 505
refl 143
law 41106
subst 41105 143 127 6682 41107
subst 41104 127 143 41108 6682
mp 40977 41080 41109
mp 272 6682 41110
intro 41111
gen 41112
mp 146 6682 41113
intro 41114
dne 41115
intro 41116
intro 41117
gen 41118
gen 41119
intro 41120
gen 41121
gen 41122
mp 3648 40941 41123
intro 41124
+ 720 1480
= 184 41126
imp 41127 89
all 41128
imp 41129 89
imp 41130 3104
all 41131
all 41132
+ 542 591
s 41134
* 41135 5
s 41136
= 695 41137
imp 41138 89
all 41139
imp 41140 89
* 1 41137
+ 41142 127
= 17 41143
imp 41144 89
all 41145
imp 41146 89
imp 41147 89
imp 41141 41148
imp 41149 89
imp 41150 89
imp 41133 41151
imp 41152 89
imp 41153 89
imp 1367 41154
imp 41155 89
imp 41156 89
all 41157
imp 41158 89
imp 41159 89
all 41160
imp 41161 89
imp 41162 845
all 41163
imp 3626 41164
all 41165
= 184 16483
imp 41167 89
all 41168
imp 41169 89
imp 41170 3104
all 41171
all 41172
* 21733 5
s 41174
= 695 41175
imp 41176 89
all 41177
imp 41178 89
* 1 41175
+ 41180 127
= 17 41181
imp 41182 89
all 41183
imp 41184 89
imp 41185 89
imp 41179 41186
imp 41187 89
imp 41188 89
imp 41173 41189
imp 41190 89
imp 41191 89
imp 1367 41192
imp 41193 89
imp 41194 89
all 41195
imp 41196 89
imp 41197 89
all 41198
imp 41199 89
imp 41200 868
all 41201
ind 3626
imp 1017 845
spec 2394 5 6682
spec 41204 1 41205
imp 3325 5479
imp 41207 89
imp 41208 89
imp 1367 41209
imp 41210 89
imp 41211 89
all 41212
imp 41213 89
imp 41214 89
all 41215
imp 41216 89
imp 3336 1017
imp 41217 41218
imp 4990 119
imp 4861 41220
all 41221
spec 3236 17 6682
spec 41222 5 41223
spec 41219 1 41224
mp 3232 41225 6682
imp 12349 34938
imp 41227 89
imp 41228 89
imp 1367 41229
imp 41230 89
imp 41231 89
all 41232
imp 41233 89
imp 41234 89
all 41235
imp 41236 89
subst 41237 22283 17 22332 6682
mp 3207 41226 41238
mp 119 41206 41239
intro 41240
gen 41241
mp 41202 41203 41242
imp 5405 3104
all 41244
all 41245
imp 41246 5426
imp 41247 89
imp 41248 89
imp 1367 41249
imp 41250 89
imp 41251 89
all 41252
imp 41253 89
imp 41254 89
all 41255
imp 41256 89
* 5806 1
= 5 41258
imp 41259 89
imp 41257 41260
imp 41261 89
imp 41262 89
all 41263
= 184 27729
imp 41265 89
all 41266
imp 41267 89
imp 41268 3104
all 41269
all 41270
s 1787
* 41272 5
s 41273
= 695 41274
imp 41275 89
all 41276
imp 41277 89
* 1 41274
+ 41279 127
= 17 41280
imp 41281 89
all 41282
imp 41283 89
imp 41284 89
imp 41278 41285
imp 41286 89
imp 41287 89
imp 41271 41288
imp 41289 89
imp 41290 89
imp 1367 41291
imp 41292 89
imp 41293 89
all 41294
imp 41295 89
imp 41296 89
all 41297
imp 41298 89
s 5401
= 184 41300
imp 41301 89
all 41302
imp 41303 89
imp 41304 3104
all 41305
all 41306
s 5410
* 41308 5
s 41309
= 695 41310
imp 41311 89
all 41312
imp 41313 89
* 1 41310
+ 41315 127
= 17 41316
imp 41317 89
all 41318
imp 41319 89
imp 41320 89
imp 41314 41321
imp 41322 89
imp 41323 89
imp 41307 41324
imp 41325 89
imp 41326 89
imp 1367 41327
imp 41328 89
imp 41329 89
all 41330
imp 41331 89
imp 41332 89
all 41333
imp 41334 89
imp 27725 3104
all 41336
all 41337
imp 41338 27745
imp 41339 89
imp 41340 89
imp 1367 41341
imp 41342 89
imp 41343 89
all 41344
imp 41345 89
imp 41346 89
all 41347
imp 41348 89
* 22870 1
= 5 41350
imp 41351 89
imp 41349 41352
imp 41353 89
imp 41354 89
all 41355
imp 41356 89
imp 41335 41357
spec 3217 150 6682
spec 41358 1 41359
+ 127 6
+ 142 183
= 41362 1
+ 51 9474
= 1 5806
+ 9474 51
+ 17094 51
= 41367 1
+ 5 21666
spec 17708 127 17709
+ 5 21701
+ 17 17950
= 41372 25
refl 41371
law 41374
subst 41373 21701 21666 21704 41375
+ 17 143
= 21199 41377
spec 9529 127 9530
spec 41378 51 41379
subst 41368 41371 41369 41376 41380
subst 41368 41369 41364 41370 41381
s 9474
= 1 41367
+ 9474 0
s 41385
+ 17094 0
s 41387
= 41388 208
add0 9474
law 41390
refl 41386
law 41392
subst 41389 41385 9474 41391 41393
addS 9474 0
law 41395
subst 41368 41386 41383 41394 41396
refl 41366
law 41398
subst 41384 41366 41383 41397 41399
= 5806 208
spec 21702 5 21703
refl 22901
law 41403
subst 41401 150 9474 41402 41404
subst 22906 41383 41366 41400 41405
subst 22906 41366 41364 41382 41406
subst 41365 22901 41364 41407 41404
+ 127 17682
+ 142 22137
= 41410 1
+ 51 150
+ 51 148
= 41413 246
refl 41412
law 41415
subst 41414 150 9474 41402 41416
spec 17775 5 17776
subst 41411 41412 41364 41417 41418
= 41362 143
refl 41361
law 41421
subst 41420 6 17682 22295 41422
subst 41363 41409 41364 41419 41423
subst 41363 41364 22901 41408 41424
subst 41237 41361 22901 41425 6682
mp 41299 41360 41426
subst 797 5 41258 6682 8006
* 1 5806
* 5 22870
= 41430 1
+ 2005 5398
+ 1 41432
* 22870 5
= 1 41434
= 41434 1
+ 51 17094
* 41437 1
+ 51 17236
* 41439 5
= 41440 1
* 17094 1
+ 55 41442
* 17236 5
+ 1353 41444
= 41445 1
+ 1 41442
+ 5 41444
= 41448 8
= 41444 1
+ 70 907
+ 163 872
= 41452 1
+ 2005 907
+ 3692 872
+ 3692 1
= 41455 41456
refl 41454
law 41458
subst 41457 907 5398 38306 41459
+ 1 872
= 41452 41461
refl 41451
law 41463
subst 41462 70 2005 40510 41464
subst 41453 41454 41432 41460 41465
* 17236 1
+ 268 874
= 41467 41468
* 17823 1
+ 907 59
= 41470 41471
all 41472
spec 80 17 6682
spec 41473 142 41474
spec 41469 1 41475
subst 41450 41451 41432 41466 41476
refl 41447
law 41478
subst 41449 41442 41432 41477 41479
+ 1 41444
= 41445 41481
refl 41443
law 41483
subst 41482 55 1 40442 41484
subst 41446 41447 41433 41480 41485
* 41439 1
+ 55 41467
= 41487 41488
spec 26634 17094 26635
spec 41489 1 41490
subst 41441 41443 41433 41486 41491
= 41434 64
= 22870 1
+ 17236 51
= 41495 1
+ 17 17947
spec 17742 142 17743
+ 127 17952
= 41499 128
refl 41372
law 41501
subst 41500 17950 17947 17955 41502
spec 17882 51 17883
subst 41496 41372 41497 41503 41504
subst 41496 41497 41437 41498 41505
s 17094
= 1 41495
+ 17236 0
s 41509
= 41510 208
add0 17094
law 41512
refl 41388
law 41514
subst 41511 41387 17094 41513 41515
addS 17094 0
law 41517
subst 41496 41388 41507 41516 41518
refl 41367
law 41520
subst 41508 41367 41507 41519 41521
= 22870 208
refl 5806
law 41524
subst 41523 148 17094 29547 41525
subst 41494 41507 41367 41522 41526
subst 41494 41367 41437 41506 41527
refl 41258
law 41529
subst 41493 5806 41437 41528 41530
subst 41436 41438 41433 41492 41531
subst 41435 41258 41433 41532 41530
* 1 41437
* 5 41439
= 41535 1
* 1 17094
+ 52 41537
* 5 51
* 5 17236
+ 41539 41540
= 41541 1
+ 1 41537
+ 5 41540
= 41544 8
* 5 128
+ 3692 59
= 41546 41547
spec 74 1 6682
spec 73 17 41549
spec 41548 142 41550
refl 41543
law 41552
subst 41545 41537 41432 41551 41553
+ 1 41540
= 41541 41555
spec 53 1 6682
refl 41538
law 41558
subst 41556 52 1 41557 41559
subst 41542 41543 41433 41554 41560
* 5 246
+ 41539 59
= 41562 41563
spec 73 51 41549
spec 41564 17094 41565
subst 41536 41538 41433 41561 41566
= 41430 59
refl 41429
law 41569
subst 41568 5806 41437 41528 41570
subst 41431 41534 41433 41567 41571
subst 41431 41433 41258 41533 41572
spec 38021 1 38022
spec 37735 5806 41574
imp 41349 1914
spec 41576 1 6682
mp 41257 41577 6682
mp 1593 41575 41578
subst 1914 41429 41258 41573 41579
subst 1914 41258 5 41428 41580
intro 41581
mp 41259 6682 6682
intro 41583
intro 41584
mp 41261 6682 41585
intro 41586
dne 41587
mp 41259 41582 41588
intro 41589
mp 41257 6682 6682
intro 41591
intro 41592
mp 41261 6682 41593
intro 41594
dne 41595
mp 41257 41590 41596
intro 41597
mp 41262 41598 6682
mp 3494 6682 41599
intro 41600
gen 41601
mp 41264 41427 41602
intro 41603
dne 41604
intro 41605
gen 41606
intro 41607
gen 41608
mp 41166 41243 41609
intro 41610
gen 41611
gen 41612
mp 3630 41125 41613
intro 41614
= 17 208
imp 41616 89
all 41617
spec 367 5 6682
mp 255 41619 6682
= 17 58
imp 41621 89
imp 3132 41622
imp 41623 89
imp 41624 89
all 41625
= 184 593
imp 41627 89
all 41628
imp 41629 89
imp 41630 3104
all 41631
all 41632
* 1211 5
s 41634
= 592 41635
imp 41636 89
all 41637
imp 41638 89
* 1 41635
+ 41640 142
= 17 41641
imp 41642 89
all 41643
imp 41644 89
imp 41645 89
imp 41639 41646
imp 41647 89
imp 41648 89
imp 41633 41649
imp 41650 89
imp 41651 89
imp 1367 41652
imp 41653 89
imp 41654 89
all 41655
imp 41656 89
imp 41657 89
all 41658
imp 41659 89
spec 3217 1 6682
spec 3216 5 41661
subst 41104 17 208 6682 6682
mp 41660 41662 41663
= 905 1
subst 777 17 58 6682 20622
= 905 64
subst 41667 127 6 6682 38872
subst 41665 58 17 41666 41668
mp 269 38310 41669
intro 41670
intro 41671
mp 41621 6682 6682
intro 41673
intro 41674
mp 41623 6682 41675
intro 41676
dne 41677
mp 41621 41672 41678
intro 41679
mp 3132 6682 6682
intro 41681
intro 41682
mp 41623 6682 41683
intro 41684
dne 41685
mp 3132 41680 41686
intro 41687
mp 41624 41688 6682
mp 932 6682 41689
intro 41690
gen 41691
mp 41626 41664 41692
intro 41693
dne 41694
mp 272 6682 41695
intro 41696
gen 41697
mp 41618 41620 41698
intro 41699
dne 41700
intro 41701
intro 41702
gen 41703
gen 41704
mp 3597 41615 41705
intro 41706
imp 32284 298
imp 20421 41708
imp 558 446
imp 20072 41710
all 41711
imp 32306 446
imp 541 41713
all 41714
imp 41712 41715
all 41716
imp 32332 298
imp 32320 41718
all 41719
ind 41712
spec 97 5 6682
subst 446 51 1 32813 41722
intro 41723
intro 41724
gen 41725
mp 41720 41721 41726
= 318 142
imp 41728 89
all 41729
imp 41730 89
= 601 127
imp 41732 89
all 41733
imp 41734 89
imp 845 1593
imp 32483 41736
all 41737
imp 41738 89
imp 2837 41739
imp 41740 89
imp 41741 89
imp 41735 41742
imp 41743 89
imp 41744 32471
= 32479 17
imp 41746 89
all 41747
imp 41748 89
imp 32497 3495
all 41750
imp 41751 89
imp 272 41752
imp 41753 89
imp 41754 89
imp 41749 41755
imp 41756 89
imp 41757 32484
all 41758
= 32493 17
imp 41760 89
all 41761
imp 41762 89
= 33292 5
imp 41764 89
all 41765
imp 41766 89
imp 41767 3495
all 41768
imp 41769 89
imp 272 41770
imp 41771 89
imp 41772 89
imp 41763 41773
imp 41774 89
imp 41775 32498
all 41776
all 41777
spec 3509 183 6682
spec 41778 1 41779
spec 41759 5 41780
spec 41745 127 41781
mp 32478 41782 32600
imp 19022 398
imp 259 41784
spec 41785 183 6682
mp 32983 41786 32985
mp 3529 41787 6682
mp 41731 41783 41788
imp 32420 398
imp 32405 41790
spec 41791 1 6682
mp 19911 41792 32439
mp 32368 41793 6682
mp 527 41789 41794
mp 2833 6682 41795
intro 41796
gen 41797
mp 32370 32387 41798
intro 41799
dne 41800
intro 41801
intro 41802
gen 41803
intro 41804
gen 41805
mp 41717 41727 41806
spec 41712 17 41807
spec 41709 5 41808
mp 20689 41809 20724
mp 499 41810 6682
intro 41811
intro 41812
intro 41813
intro 41814
gen 41815
gen 41816
gen 41817
gen 41818
gen 41819
mp 3593 41707 41820
intro 41821
mp 1593 39151 6682
mp 845 41823 6682
intro 41824
intro 41825
intro 41826
gen 41827
gen 41828
gen 41829
gen 41830
mp 3510 41822 41831
intro 41832
spec 6716 17 6717
spec 29986 17 29987
mp 3403 41835 6682
mp 523 41834 41836
mp 38935 41837 20623
intro 41838
= 82 0
* 69 0
= 41841 1
* 64 0
mul0 64
law 41844
* 1 0
= 41841 41846
* 59 0
refl 41848
law 41849
subst 41847 59 64 28049 41850
subst 41842 41843 0 41845 41851
subst 41840 0 142 10868 41852
* 69 394
= 1 41854
= 6029 549
imp 41856 89
all 41857
imp 41858 89
imp 41859 2470
= 8105 2228
imp 8074 8174
imp 41862 89
imp 41863 89
imp 41861 41864
imp 41865 89
imp 41866 89
all 41867
imp 41868 89
imp 41869 89
all 41870
imp 41871 89
imp 41872 89
all 41873
imp 41874 89
imp 41875 89
all 41876
imp 41877 89
imp 36864 41878
imp 41879 89
imp 41860 41880
imp 41881 89
= 1786 549
= 6124 6212
imp 41884 89
all 41885
imp 41886 89
+ 6217 542
= 17 41888
imp 41889 89
all 41890
imp 41891 89
imp 41892 89
imp 41887 41893
imp 41894 89
imp 41895 89
imp 6210 41896
imp 41897 89
imp 41898 89
imp 1367 41899
imp 41900 89
imp 41901 89
all 41902
imp 41903 89
imp 41904 89
all 41905
imp 41906 89
* 70 394
= 41908 127
imp 4990 41909
imp 3403 41910
imp 41907 41911
imp 41883 41912
imp 41882 41913
= 7197 720
imp 41915 89
all 41916
imp 41917 89
imp 41918 2879
= 2873 1414
imp 41920 89
all 41921
imp 41922 89
= 8245 2479
imp 8141 8314
imp 41925 89
imp 41926 89
imp 41924 41927
imp 41928 89
imp 41929 89
all 41930
imp 41931 89
imp 41932 89
all 41933
imp 41934 89
imp 41935 89
all 41936
imp 41937 89
imp 41938 89
all 41939
imp 41940 89
imp 41923 41941
imp 41942 89
imp 41919 41943
imp 41944 89
= 5409 720
= 3238 4755
imp 41947 89
all 41948
imp 41949 89
+ 4760 549
= 17 41951
imp 41952 89
all 41953
imp 41954 89
imp 41955 89
imp 41950 41956
imp 41957 89
imp 41958 89
imp 4752 41959
imp 41960 89
imp 41961 89
imp 1367 41962
imp 41963 89
imp 41964 89
all 41965
imp 41966 89
imp 41967 89
all 41968
imp 41969 89
= 6541 142
imp 5074 41971
imp 6540 41972
imp 41970 41973
imp 41946 41974
imp 41945 41975
all 41976
= 7370 1414
imp 41978 89
all 41979
imp 41980 89
imp 41981 4069
= 4063 1878
imp 41983 89
all 41984
imp 41985 89
= 8385 2881
imp 8281 30874
imp 41988 89
imp 41989 89
imp 41987 41990
imp 41991 89
imp 41992 89
all 41993
imp 41994 89
imp 41995 89
all 41996
imp 41997 89
imp 41998 89
all 41999
imp 42000 89
imp 42001 89
all 42002
imp 42003 89
imp 41986 42004
imp 42005 89
imp 41982 42006
imp 42007 89
= 1775 1414
imp 6350 4782
imp 4780 42010
imp 6809 42011
imp 42009 42012
imp 42008 42013
all 42014
all 42015
= 7500 1878
imp 42017 89
all 42018
imp 42019 89
imp 42020 7360
= 6249 2228
imp 42022 89
all 42023
imp 42024 89
= 30914 3287
* 59 2479
= 42027 17
imp 42028 89
imp 3336 42029
imp 42030 89
imp 42031 89
imp 11801 42032
imp 42033 89
imp 42034 89
imp 8422 42035
imp 42036 89
imp 42037 89
imp 42026 42038
imp 42039 89
imp 42040 89
all 42041
imp 42042 89
imp 42043 89
all 42044
imp 42045 89
imp 42046 89
all 42047
imp 42048 89
imp 42049 89
all 42050
imp 42051 89
imp 42025 42052
imp 42053 89
imp 42021 42054
imp 42055 89
imp 3336 3338
imp 3322 42057
imp 3286 42058
imp 3249 42059
imp 42056 42060
all 42061
all 42062
all 42063
= 7632 2228
imp 42065 89
all 42066
imp 42067 89
imp 42068 2226
= 7916 2479
imp 42070 89
all 42071
imp 42072 89
+ 3287 127
= 42074 3250
imp 11969 3342
imp 42076 89
imp 42077 89
imp 8572 42078
imp 42079 89
imp 42080 89
imp 42075 42081
imp 42082 89
imp 42083 89
all 42084
imp 42085 89
imp 42086 89
all 42087
imp 42088 89
imp 42089 89
all 42090
imp 42091 89
imp 42092 89
all 42093
imp 42094 89
imp 42073 42095
imp 42096 89
imp 42069 42097
imp 42098 89
imp 8165 3441
imp 8074 42100
imp 41861 42101
imp 42099 42102
all 42103
all 42104
all 42105
all 42106
= 8626 542
imp 42108 89
all 42109
imp 42110 89
imp 42111 2226
= 2220 2881
imp 42113 89
all 42114
imp 42115 89
= 3248 7591
imp 10577 3345
imp 42118 89
imp 42119 89
imp 42117 42120
imp 42121 89
imp 42122 89
all 42123
imp 42124 89
imp 42125 89
all 42126
imp 42127 89
imp 42128 89
all 42129
imp 42130 89
imp 42131 89
all 42132
imp 42133 89
imp 42116 42134
imp 42135 89
imp 42112 42136
imp 42137 89
= 3367 2479
imp 8141 3442
imp 42139 42140
imp 42138 42141
all 42142
all 42143
all 42144
all 42145
all 42146
spec 3451 542 6682
spec 42147 394 42148
spec 42107 142 42149
spec 42064 127 42150
spec 42016 17 42151
spec 41977 5 42152
spec 41914 1 42153
mp 3366 42154 6682
mp 3368 42155 6682
mp 3403 42156 6682
mp 3438 42157 6682
mp 3336 42158 6682
refl 3439
law 42160
subst 41855 3439 17 42159 42161
subst 18948 3439 0 41853 42162
mp 776 41839 42163
intro 42164
mp 2226 42165 20601
intro 42166
mp 20521 20528 42167
mp 4234 6682 42168
intro 42169
gen 42170
mp 8989 8990 42171
intro 42172
dne 42173
mp 389 6682 42174
intro 42175
gen 42176
mp 6847 6848 42177
intro 42178
dne 42179
mp 523 6682 42180
intro 42181
gen 42182
mp 6847 6848 42183
intro 42184
dne 42185
mp 255 6682 42186
intro 42187
gen 42188
mp 404 6682 42189
intro 42190
dne 42191
intro 42192
intro 42193
gen 42194
gen 42195
gen 42196
mp 3490 41833 42197
intro 42198
mp 3363 6682 6682
intro 42200
intro 42201
mp 3365 6682 42202
intro 42203
dne 42204
spec 3245 127 6682
mp 3368 42206 6682
intro 42207
mp 3247 42205 42208
= 41854 127
* 378 542
= 42211 142
* 1001 549
= 42213 394
* 2574 720
= 42215 542
* 2615 1414
= 42217 1
= 7197 3261
imp 42219 89
all 42220
imp 42221 89
+ 3266 1414
= 17 42223
imp 42224 89
all 42225
imp 42226 89
imp 42227 89
imp 42222 42228
imp 42229 89
imp 42230 89
imp 3257 42231
imp 42232 89
imp 42233 89
imp 1367 42234
imp 42235 89
imp 42236 89
all 42237
imp 42238 89
imp 42239 89
all 42240
imp 42241 89
= 7370 8049
imp 42243 89
all 42244
imp 42245 89
+ 8054 1878
= 17 42247
imp 42248 89
all 42249
imp 42250 89
imp 42251 89
imp 42246 42252
imp 42253 89
imp 42254 89
imp 8046 42255
imp 42256 89
imp 42257 89
imp 1367 42258
imp 42259 89
imp 42260 89
all 42261
imp 42262 89
imp 42263 89
all 42264
imp 42265 89
= 549 1
imp 13162 42267
imp 42266 42268
imp 11335 119
imp 8446 42270
all 42271
spec 3236 1878 6682
spec 42272 542 42273
spec 42269 17 42274
mp 42242 42275 6682
mp 3286 42276 6682
subst 2463 542 17 42277 16635
* 35536 1414
= 42279 127
= 6029 3297
imp 42281 89
all 42282
imp 42283 89
+ 3302 720
= 17 42285
imp 42286 89
all 42287
imp 42288 89
imp 42289 89
imp 42284 42290
imp 42291 89
imp 42292 89
imp 3294 42293
imp 42294 89
imp 42295 89
imp 1367 42296
imp 42297 89
imp 42298 89
all 42299
imp 42300 89
imp 42301 89
all 42302
imp 42303 89
imp 12950 18070
imp 42242 42305
imp 13162 119
imp 8305 42307
all 42308
spec 3236 1414 6682
spec 42309 394 42310
spec 42306 5 42311
mp 42304 42312 6682
mp 3322 42313 6682
subst 4414 394 5 42314 11342
* 70 1414
= 42316 127
imp 10860 24319
imp 11586 42318
imp 12711 119
imp 3322 42320
all 42321
spec 3236 549 6682
spec 42322 142 42323
spec 42319 1 42324
mp 10836 42325 6682
= 3248 5401
= 17329 15244
= 142 720
imp 42328 42329
= 17185 13
imp 42331 38993
all 42332
spec 46 127 6682
spec 42333 549 42334
spec 42330 1414 42335
= 27967 1
= 1 27721
refl 5401
law 42339
subst 42338 5401 1878 6682 42340
subst 42337 1878 5401 42341 6682
mp 42327 42336 42342
subst 41237 127 549 42343 6682
mp 6237 42326 42344
subst 2762 142 1 42345 10867
subst 42317 1 142 42346 6682
subst 42280 5 394 42315 42347
subst 42218 17 542 42278 42348
intro 42349
mp 3338 6682 6682
intro 42351
intro 42352
mp 3340 6682 42353
intro 42354
dne 42355
mp 3338 42350 42356
intro 42357
mp 3336 6682 6682
intro 42359
intro 42360
mp 3340 6682 42361
intro 42362
dne 42363
mp 3336 42358 42364
intro 42365
mp 3341 6682 6682
intro 42367
intro 42368
mp 3343 6682 42369
intro 42370
dne 42371
mp 3341 42366 42372
intro 42373
mp 3322 6682 6682
intro 42375
intro 42376
mp 3343 6682 42377
intro 42378
dne 42379
mp 3322 42374 42380
intro 42381
mp 3344 6682 6682
intro 42383
intro 42384
mp 3346 6682 42385
intro 42386
dne 42387
mp 3344 42382 42388
intro 42389
mp 3286 6682 6682
intro 42391
intro 42392
mp 3346 6682 42393
intro 42394
dne 42395
mp 3286 42390 42396
intro 42397
mp 3347 6682 6682
intro 42399
intro 42400
mp 3349 6682 42401
intro 42402
dne 42403
mp 3347 42398 42404
intro 42405
mp 3249 6682 6682
intro 42407
intro 42408
mp 3349 6682 42409
intro 42410
dne 42411
mp 3249 42406 42412
intro 42413
mp 3350 42414 6682
mp 42216 6682 42415
intro 42416
gen 42417
mp 3352 6682 42418
intro 42419
dne 42420
mp 42214 6682 42421
intro 42422
gen 42423
mp 3355 6682 42424
intro 42425
dne 42426
mp 42212 6682 42427
intro 42428
gen 42429
mp 3358 6682 42430
intro 42431
dne 42432
mp 42210 6682 42433
intro 42434
gen 42435
mp 3361 42209 42436
intro 42437
dne 42438
intro 42439
intro 42440
intro 42441
intro 42442
intro 42443
gen 42444
gen 42445
gen 42446
gen 42447
gen 42448
gen 42449
gen 42450
mp 3452 42199 42451
intro 42452
imp 39897 3104
all 42454
all 42455
= 592 39902
imp 42457 89
all 42458
imp 42459 89
+ 39907 142
= 17 42461
imp 42462 89
all 42463
imp 42464 89
imp 42465 89
imp 42460 42466
imp 42467 89
imp 42468 89
imp 42456 42469
imp 42470 89
imp 42471 89
imp 1367 42472
imp 42473 89
imp 42474 89
all 42475
imp 42476 89
imp 42477 89
all 42478
imp 42479 89
imp 42456 39916
imp 42481 89
imp 42482 89
imp 1367 42483
imp 42484 89
imp 42485 89
all 42486
imp 42487 89
imp 42488 89
all 42489
imp 42490 89
imp 42491 119
imp 42480 42492
all 42493
all 42494
imp 3236 42495
all 42496
all 18848
ind 3236
spec 3181 1 6682
mp 3180 42500 6682
subst 1114 1 51 42501 6841
spec 3181 5 6682
mp 18845 42503 6682
subst 1017 51 1 42502 42504
intro 42505
intro 42506
gen 42507
gen 42508
mp 42498 42499 42509
= 17 318
imp 42511 89
imp 3336 42512
imp 42513 89
imp 42514 89
all 42515
= 5 601
imp 42517 89
imp 4990 42518
imp 42519 89
imp 42520 89
all 42521
imp 42522 89
imp 24042 42523
spec 3217 17 6682
spec 42524 5 42525
mp 42480 42526 6682
= 17 601
imp 42528 89
imp 4990 42529
imp 42530 89
imp 42531 89
all 42532
= 592 24017
imp 42534 89
all 42535
imp 42536 89
+ 24022 142
= 17 42538
imp 42539 89
all 42540
imp 42541 89
imp 42542 89
imp 42537 42543
imp 42544 89
imp 42545 89
imp 24014 42546
imp 42547 89
imp 42548 89
imp 1367 42549
imp 42550 89
imp 42551 89
all 42552
imp 42553 89
imp 42554 89
all 42555
imp 42556 89
imp 35573 3104
all 42558
all 42559
= 695 35581
imp 42561 89
all 42562
imp 42563 89
+ 35586 127
= 17 42565
imp 42566 89
all 42567
imp 42568 89
imp 42569 89
imp 42564 42570
imp 42571 89
imp 42572 89
imp 42560 42573
imp 42574 89
imp 42575 89
imp 1367 42576
imp 42577 89
imp 42578 89
all 42579
imp 42580 89
imp 42581 89
all 42582
imp 42583 89
= 5 32479
imp 42585 89
imp 5074 42586
imp 42587 89
imp 42588 89
all 42589
imp 42590 89
imp 42584 42591
spec 3217 127 6682
spec 42592 5 42593
mp 42557 42594 6682
* 593 17
= 42596 1
mp 42528 6682 6682
intro 42598
intro 42599
mp 42530 6682 42600
intro 42601
dne 42602
subst 777 17 601 42603 20622
= 42596 32479
imp 5074 1017
imp 4834 42606
imp 6350 119
imp 6753 42608
all 42609
spec 42610 5 6682
spec 42607 1 42611
= 127 598
imp 42613 89
imp 4861 42614
mp 4861 6682 6682
intro 42616
intro 42617
mp 42615 6682 42618
intro 42619
dne 42620
mp 4861 42612 42621
mp 42530 6682 30291
intro 42623
dne 42624
mp 4990 42622 42625
refl 598
law 42627
subst 42605 5 1 42626 42628
subst 42597 601 17 42604 42629
mp 42613 6682 6682
intro 42631
intro 42632
mp 42615 6682 42633
intro 42634
dne 42635
subst 9473 598 17 42630 42636
mp 28555 6682 42637
intro 42638
gen 42639
mp 42533 42595 42640
intro 42641
dne 42642
mp 37 6682 42643
intro 42644
gen 42645
mp 42516 42527 42646
intro 42647
dne 42648
intro 42649
intro 42650
gen 42651
gen 42652
intro 42653
gen 42654
mp 42497 42510 42655
mp 3237 42453 42656
intro 42657
imp 3193 259
all 42659
imp 3220 42660
all 42661
imp 3180 259
all 42663
ind 3220
subst 259 51 1 42502 32820
intro 42666
gen 42667
mp 42664 42665 42668
= 5 318
imp 42670 89
imp 3336 42671
imp 42672 89
imp 42673 89
all 42674
imp 42675 89
imp 42491 42676
spec 3217 5 6682
spec 42677 1 42678
mp 3193 42679 6682
subst 797 5 3208 6682 8006
= 246 591
imp 42682 89
all 42683
imp 42684 89
= 246 598
imp 42686 89
all 42687
imp 42688 89
imp 259 42689
imp 42685 42690
spec 266 183 6682
spec 42691 1 42692
mp 32983 42693 32985
spec 40746 1 6682
mp 3207 42695 6682
mp 259 42694 42696
subst 259 3208 5 42681 42697
intro 42698
mp 3209 6682 6682
intro 42700
intro 42701
mp 3211 6682 42702
intro 42703
dne 42704
mp 3209 42699 42705
intro 42706
mp 3207 6682 6682
intro 42708
intro 42709
mp 3211 6682 42710
intro 42711
dne 42712
mp 3207 42707 42713
intro 42714
mp 3212 42715 6682
mp 255 6682 42716
intro 42717
gen 42718
mp 3214 42680 42719
intro 42720
dne 42721
intro 42722
gen 42723
intro 42724
gen 42725
mp 42662 42669 42726
mp 3221 42658 42727
intro 42728
imp 42516 89
= 127 601
imp 42731 89
imp 4990 42732
imp 42733 89
imp 42734 89
all 42735
imp 42736 89
s 42596
= 7 42738
imp 42739 89
all 42740
imp 42741 89
* 1 42738
+ 42743 5
= 127 42744
imp 42745 89
all 42746
imp 42747 89
imp 42748 89
imp 42742 42749
imp 42750 89
imp 42751 89
all 42752
= 394 348
imp 42754 89
all 42755
imp 42756 89
imp 42757 89
imp 337 42758
imp 42759 89
imp 42760 89
all 42761
imp 42762 89
all 42763
spec 365 5 6682
spec 42764 1 42765
spec 363 127 42766
= 142 32479
imp 42768 89
imp 5074 42769
imp 42770 89
imp 42771 89
all 42772
imp 42773 89
spec 42772 1 6682
= 142 1360
imp 42776 89
all 42777
imp 42778 89
imp 42779 89
imp 1358 42780
imp 42781 89
= 542 348
imp 42783 89
all 42784
imp 42785 89
imp 42786 89
imp 337 42787
imp 42788 89
= 542 3096
imp 42790 89
all 42791
imp 42792 89
imp 42793 89
imp 3095 42794
imp 42795 89
imp 42789 42796
imp 1825 42797
all 42798
all 42799
= 184 1830
imp 42801 89
all 42802
imp 42803 89
+ 1835 17
= 142 42805
imp 42806 89
all 42807
imp 42808 89
imp 42809 89
imp 42804 42810
imp 42811 89
imp 42812 89
imp 42800 42813
imp 42814 89
imp 42815 89
imp 42782 42816
imp 42817 89
imp 42818 89
all 42819
imp 42820 89
spec 4988 17 6682
= 1107 16546
imp 42823 89
all 42824
imp 42825 89
* 1 16546
+ 42827 51
= 127 42828
imp 42829 89
all 42830
imp 42831 89
imp 42832 89
imp 42826 42833
imp 42834 89
* 1375 142
s 42836
= 3091 42837
imp 42838 89
all 42839
imp 42840 89
* 1 42837
+ 42842 3089
= 394 42843
imp 42844 89
all 42845
imp 42846 89
imp 42847 89
imp 42841 42848
imp 42849 89
imp 1438 42850
imp 1531 42851
all 42852
all 42853
imp 42854 42752
imp 42855 89
imp 42856 89
imp 42835 42857
imp 42858 89
spec 42819 5 6682
mp 42835 6682 6682
= 695 3411
imp 42862 89
all 42863
imp 42864 89
= 7 414
imp 42866 89
all 42867
imp 42868 89
* 1 414
+ 42870 5
= 542 42871
imp 42872 89
all 42873
imp 42874 89
imp 42875 89
imp 42869 42876
imp 42877 89
+ 12351 1
* 1211 394
s 42880
= 42879 42881
imp 42882 89
all 42883
imp 42884 89
* 1 42881
+ 42886 12350
= 542 42887
imp 42888 89
all 42889
imp 42890 89
imp 42891 89
imp 42885 42892
imp 42893 89
imp 42878 42894
imp 42865 42895
= 3091 32293
imp 42897 89
all 42898
imp 42899 89
+ 32298 3089
= 549 42901
imp 42902 89
all 42903
imp 42904 89
imp 42905 89
imp 42900 42906
imp 42907 89
imp 558 42908
imp 35573 42909
all 42910
spec 42911 5 6682
spec 42896 1 42912
imp 15474 14744
imp 6854 42914
spec 21334 542 21335
spec 42915 1480 42916
mp 1531 42917 6682
mp 34015 42918 34032
mp 39897 42913 42919
mp 1438 42920 6682
intro 42921
intro 42922
gen 42923
gen 42924
mp 42854 6682 42925
mp 42751 42926 6682
intro 42927
mp 42856 42861 42928
intro 42929
mp 42859 42860 42930
intro 42931
mp 42821 42822 42932
intro 42933
mp 4990 6682 42934
+ 1552 1
* 28676 17
s 42937
= 42936 42938
imp 42939 89
all 42940
imp 42941 89
* 1 42938
+ 42943 1551
= 127 42944
imp 42945 89
all 42946
imp 42947 89
imp 42948 89
imp 42942 42949
imp 42950 89
= 592 42938
imp 42952 89
all 42953
imp 42954 89
+ 42943 142
= 127 42956
imp 42957 89
all 42958
imp 42959 89
imp 42960 89
imp 42955 42961
imp 42962 89
* 24015 127
s 42964
= 3258 42965
imp 42966 89
all 42967
imp 42968 89
* 1 42965
+ 42970 394
= 142 42971
imp 42972 89
all 42973
imp 42974 89
imp 42975 89
imp 42969 42976
imp 42977 89
= 7 42965
imp 42979 89
all 42980
imp 42981 89
+ 42970 5
= 142 42983
imp 42984 89
all 42985
imp 42986 89
imp 42987 89
imp 42982 42988
imp 42989 89
imp 42990 9473
imp 42978 42991
* 34044 142
s 42993
= 184 42994
imp 42995 89
all 42996
imp 42997 89
* 1 42994
+ 42999 17
= 394 43000
imp 43001 89
all 43002
imp 43003 89
imp 43004 89
imp 42998 43005
imp 43006 89
= 7 42994
imp 43008 89
all 43009
imp 43010 89
+ 42999 5
= 394 43012
imp 43013 89
all 43014
imp 43015 89
imp 43016 89
imp 43011 43017
imp 43018 89
imp 43019 119
imp 43007 43020
all 43021
= 184 414
imp 43023 89
all 43024
imp 43025 89
+ 42870 17
= 542 43027
imp 43028 89
all 43029
imp 43030 89
imp 43031 89
imp 43026 43032
imp 43033 89
imp 42878 119
imp 43034 43035
all 43036
all 43037
= 549 492
imp 43039 89
all 43040
imp 43041 89
imp 43042 89
imp 490 43043
imp 43044 89
= 549 647
imp 43046 89
all 43047
imp 43048 89
imp 43049 89
imp 646 43050
imp 43051 89
imp 43052 119
imp 43045 43053
all 43054
all 43055
all 43056
spec 660 17 6682
spec 43057 5 43058
spec 43038 591 43059
spec 43022 127 43060
spec 42992 601 43061
mp 42963 43062 6682
* 1480 127
s 43064
= 7 43065
imp 43066 89
all 43067
imp 43068 89
* 1 43065
+ 43070 5
= 142 43071
imp 43072 89
all 43073
imp 43074 89
imp 43075 89
imp 43069 43076
imp 43077 89
+ 1830 1
= 43079 42965
imp 43080 89
all 43081
imp 43082 89
+ 42970 1829
= 142 43084
imp 43085 89
all 43086
imp 43087 89
imp 43088 89
imp 43083 43089
imp 43090 89
imp 43078 43091
imp 28665 43092
imp 39897 42851
all 43094
spec 43095 142 6682
spec 43093 1 43096
mp 28661 43097 28674
mp 42751 43098 6682
mp 42951 43063 43099
mp 42731 42935 43100
intro 43101
mp 42734 42775 43102
intro 43103
mp 42774 6682 43104
intro 43105
gen 43106
mp 42753 42767 43107
intro 43108
dne 43109
intro 43110
mp 1676 6682 6682
intro 43112
intro 43113
mp 3183 6682 43114
intro 43115
dne 43116
mp 1676 43111 43117
intro 43118
mp 3135 6682 6682
intro 43120
intro 43121
mp 3183 6682 43122
intro 43123
dne 43124
mp 3135 43119 43125
intro 43126
mp 3184 6682 6682
intro 43128
intro 43129
mp 3186 6682 43130
intro 43131
dne 43132
mp 3184 43127 43133
intro 43134
mp 1367 6682 6682
intro 43136
intro 43137
mp 3186 6682 43138
intro 43139
dne 43140
mp 1367 43135 43141
intro 43142
mp 3187 43143 6682
mp 42737 6682 43144
intro 43145
gen 43146
mp 3189 6682 43147
intro 43148
dne 43149
mp 42730 6682 43150
intro 43151
gen 43152
mp 3192 6682 43153
intro 43154
dne 43155
intro 43156
gen 43157
gen 43158
mp 3218 42729 43159
intro 43160
= 17 51
= 592 16546
imp 43163 89
all 43164
imp 43165 89
+ 42827 142
= 127 43167
imp 43168 89
all 43169
imp 43170 89
imp 43171 89
imp 43166 43172
imp 43173 89
= 7 16546
imp 43175 89
all 43176
imp 43177 89
+ 42827 5
= 127 43179
imp 43180 89
all 43181
imp 43182 89
imp 43183 89
imp 43178 43184
imp 43185 89
imp 43186 18948
imp 43174 43187
= 184 40468
imp 43189 89
all 43190
imp 43191 89
* 1 40468
+ 43193 17
= 142 43194
imp 43195 89
all 43196
imp 43197 89
imp 43198 89
imp 43192 43199
imp 43200 89
= 7 40468
imp 43202 89
all 43203
imp 43204 89
+ 43193 5
= 142 43206
imp 43207 89
all 43208
imp 43209 89
imp 43210 89
imp 43205 43211
imp 43212 89
imp 43213 119
imp 43201 43214
all 43215
= 542 492
imp 43217 89
all 43218
imp 43219 89
imp 43220 89
imp 490 43221
imp 43222 89
= 542 647
imp 43224 89
all 43225
imp 43226 89
imp 43227 89
imp 646 43228
imp 43229 89
imp 43230 119
imp 43223 43231
all 43232
all 43233
all 43234
spec 660 5 6682
spec 43235 1 43236
spec 658 0 43237
spec 43216 17 43238
spec 43188 51 43239
mp 1649 43240 6682
mp 1367 43241 6682
intro 43242
mp 1649 6682 6682
intro 43244
intro 43245
mp 3170 6682 43246
intro 43247
dne 43248
mp 1649 43243 43249
intro 43250
mp 3107 6682 6682
intro 43252
intro 43253
mp 3170 6682 43254
intro 43255
dne 43256
mp 3107 43251 43257
intro 43258
mp 3171 6682 6682
intro 43260
intro 43261
mp 3173 6682 43262
intro 43263
dne 43264
mp 3171 43259 43265
intro 43266
mp 3173 6682 43138
intro 43268
dne 43269
mp 1367 43267 43270
intro 43271
mp 3174 43272 6682
mp 43162 6682 43273
intro 43274
gen 43275
mp 3176 6682 43276
intro 43277
dne 43278
mp 1230 6682 43279
intro 43280
gen 43281
mp 3179 6682 43282
intro 43283
dne 43284
intro 43285
gen 43286
mp 3182 43161 43287
intro 43288
imp 3193 89
all 43290
imp 43291 89
imp 3168 43292
all 43293
imp 3180 89
all 43295
imp 43296 89
ind 3168
spec 43295 51 6682
mp 3118 43299 6682
intro 43300
mp 43297 43298 43301
imp 42491 89
all 43303
imp 43304 89
spec 43303 58 6682
* 593 127
s 43307
+ 43308 1
= 43309 39902
imp 43310 89
all 43311
imp 43312 89
+ 39907 43307
= 17 43314
imp 43315 89
all 43316
imp 43317 89
imp 43318 89
imp 43313 43319
imp 43320 89
imp 43321 89
imp 42456 43322
imp 43323 89
imp 43324 89
imp 1367 43325
imp 43326 89
imp 43327 89
all 43328
imp 43329 89
imp 43330 89
all 43331
imp 43332 89
imp 3207 43333
spec 3164 5 6682
spec 43334 1 43335
mp 3132 43336 6682
mp 3162 43306 43337
intro 43338
mp 43305 6682 43339
intro 43340
gen 43341
mp 3167 6682 43342
intro 43343
dne 43344
intro 43345
gen 43346
mp 43294 43302 43347
mp 3169 43289 43348
intro 43349
* 593 142
s 43351
+ 43352 1
= 43353 39902
imp 43354 89
all 43355
imp 43356 89
+ 39907 43351
= 17 43358
imp 43359 89
all 43360
imp 43361 89
imp 43362 89
imp 43357 43363
imp 43364 89
imp 43365 89
imp 42456 43366
imp 43367 89
imp 43368 89
imp 1367 43369
imp 43370 89
imp 43371 89
all 43372
imp 43373 89
imp 43374 89
all 43375
imp 43376 89
* 1480 394
s 43378
+ 43379 1
= 43380 24017
imp 43381 89
all 43382
imp 43383 89
+ 24022 43378
= 17 43385
imp 43386 89
all 43387
imp 43388 89
imp 43389 89
imp 43384 43390
imp 43391 89
imp 43392 89
imp 24014 43393
imp 43394 89
imp 43395 89
imp 1367 43396
imp 43397 89
imp 43398 89
all 43399
imp 43400 89
imp 43401 89
all 43402
imp 43403 89
= 7 411
imp 43405 89
all 43406
imp 43407 89
* 1 411
+ 43409 5
= 542 43410
imp 43411 89
all 43412
imp 43413 89
imp 43414 89
imp 43408 43415
imp 43416 89
imp 43417 355
imp 24011 43418
all 43419
all 43420
imp 43421 89
imp 43392 43422
imp 43423 89
imp 43424 89
all 43425
imp 43426 89
imp 43427 89
all 43428
imp 558 355
imp 35573 43430
all 43431
all 43432
imp 43433 89
imp 42572 43434
imp 43435 89
imp 43436 89
all 43437
imp 43438 89
imp 43439 89
all 43440
imp 43441 89
* 313 17
= 1414 722
imp 43444 89
all 43445
imp 43446 89
imp 43447 89
imp 719 43448
imp 43449 89
imp 43450 355
imp 713 43451
all 43452
all 43453
imp 43454 89
imp 709 43455
imp 43456 89
imp 43457 89
all 43458
imp 43459 89
imp 43460 89
all 43461
imp 43462 89
all 43463
all 43464
spec 745 5 6682
spec 43465 1 43466
spec 743 313 43467
spec 43442 43443 43468
* 1923 542
s 43470
+ 43471 1
= 43472 35581
imp 43473 89
all 43474
imp 43475 89
+ 35586 43470
= 17 43477
imp 43478 89
all 43479
imp 43480 89
imp 43481 89
imp 43476 43482
imp 43483 89
imp 43484 89
imp 42560 43485
imp 43486 89
imp 43487 89
imp 1367 43488
imp 43489 89
imp 43490 89
all 43491
imp 43492 89
imp 43493 89
all 43494
imp 43495 89
* 3411 549
s 43497
+ 43498 1
= 43499 5132
imp 43500 89
all 43501
imp 43502 89
+ 5137 43497
= 17 43504
imp 43505 89
all 43506
imp 43507 89
imp 43508 89
imp 43503 43509
imp 43510 89
imp 43511 89
imp 5129 43512
imp 43513 89
imp 43514 89
imp 1367 43515
imp 43516 89
imp 43517 89
all 43518
imp 43519 89
imp 43520 89
all 43521
imp 43522 89
= 127 1360
imp 43524 89
all 43525
imp 43526 89
imp 43527 89
imp 1358 43528
imp 43529 89
= 394 3096
imp 43531 89
all 43532
imp 43533 89
imp 43534 89
imp 3095 43535
imp 43536 89
imp 42760 43537
imp 35573 43538
all 43539
all 43540
= 127 43477
imp 43542 89
all 43543
imp 43544 89
imp 43545 89
imp 43476 43546
imp 43547 89
imp 43548 89
imp 43541 43549
imp 43550 89
imp 43551 89
imp 43530 43552
imp 43553 89
imp 43554 89
all 43555
imp 43556 89
spec 43521 5 6682
spec 43555 1 6682
= 1107 40468
imp 43560 89
all 43561
imp 43562 89
+ 43193 51
= 142 43564
imp 43565 89
all 43566
imp 43567 89
imp 43568 89
imp 43563 43569
imp 43570 89
= 246 1480
imp 43572 89
all 43573
imp 43574 89
= 7 3512
imp 43576 89
all 43577
imp 43578 89
+ 3517 5
= 394 43580
imp 43581 89
all 43582
imp 43583 89
imp 43584 89
imp 43579 43585
imp 43586 89
imp 43587 43186
imp 26009 43588
spec 43420 0 6682
spec 43589 51 43590
spec 250 394 6682
mp 43575 43591 43592
mp 43571 43593 6682
mp 1367 6682 43594
= 5 549
imp 43596 89
* 1375 394
s 43598
= 3091 43599
imp 43600 89
all 43601
imp 43602 89
* 1 43599
+ 43604 3089
= 542 43605
imp 43606 89
all 43607
imp 43608 89
imp 43609 89
imp 43603 43610
imp 43611 89
+ 1375 1
= 43613 3411
imp 43614 89
all 43615
imp 43616 89
= 1212 3376
imp 43618 89
all 43619
imp 43620 89
* 1211 542
s 43622
= 7 43623
imp 43624 89
all 43625
imp 43626 89
* 1 43623
+ 43628 5
= 549 43629
imp 43630 89
all 43631
imp 43632 89
imp 43633 89
imp 43627 43634
imp 43635 89
* 1211 142
s 43637
= 7 43638
imp 43639 89
all 43640
imp 43641 89
* 1 43638
+ 43643 5
= 394 43644
imp 43645 89
all 43646
imp 43647 89
imp 43648 89
imp 43642 43649
imp 43650 89
imp 43636 43651
imp 43621 43652
imp 729 43417
imp 5126 43654
all 43655
spec 43656 6 6682
spec 43653 58 43657
= 1212 6
imp 43659 89
all 43660
imp 43661 89
imp 14744 43662
spec 190 6 6682
spec 43663 549 43664
mp 1825 43665 6682
mp 43617 43658 43666
* 313 542
s 43668
= 7 43669
imp 43670 89
all 43671
imp 43672 89
* 1 43669
+ 43674 5
= 549 43675
imp 43676 89
all 43677
imp 43678 89
imp 43679 89
imp 43673 43680
imp 43681 89
= 42879 43623
imp 43683 89
all 43684
imp 43685 89
+ 43628 12350
= 549 43687
imp 43688 89
all 43689
imp 43690 89
imp 43691 89
imp 43686 43692
imp 43693 89
imp 43682 43694
imp 6954 43695
* 1375 549
s 43697
= 3091 43698
imp 43699 89
all 43700
imp 43701 89
* 1 43698
+ 43703 3089
= 720 43704
imp 43705 89
all 43706
imp 43707 89
imp 43708 89
imp 43702 43709
imp 43710 89
imp 729 43711
imp 3407 43712
all 43713
spec 43714 5 6682
spec 43696 1 43715
mp 1825 43716 6682
all 43656
imp 24504 1424
all 43719
all 43720
= 695 3376
imp 43722 89
all 43723
imp 43724 89
imp 654 43682
imp 43725 43726
imp 43721 43727
* 183 1414
s 43729
= 7 43730
imp 43731 89
all 43732
imp 43733 89
* 1 43730
+ 43735 5
= 1878 43736
imp 43737 89
all 43738
imp 43739 89
imp 43740 89
imp 43734 43741
imp 43742 89
imp 43743 729
imp 24549 43744
all 43745
all 43746
imp 43417 729
imp 5126 43748
imp 43747 43749
all 43750
* 183 1878
s 43752
= 7 43753
imp 43754 89
all 43755
imp 43756 89
* 1 43753
+ 43758 5
= 2228 43759
imp 43760 89
all 43761
imp 43762 89
imp 43763 89
imp 43757 43764
imp 43765 89
imp 43766 1423
imp 541 43767
all 43768
all 43769
imp 558 1423
imp 1431 43771
imp 43770 43772
all 43773
all 43774
* 183 2228
s 43776
= 7 43777
imp 43778 89
all 43779
imp 43780 89
* 1 43777
+ 43782 5
= 2479 43783
imp 43784 89
all 43785
imp 43786 89
imp 43787 89
imp 43781 43788
imp 43789 89
= 1878 551
imp 43791 89
all 43792
imp 43793 89
imp 43794 89
imp 548 43795
imp 43796 89
imp 43790 43797
imp 541 43798
all 43799
all 43800
= 720 673
imp 43802 89
all 43803
imp 43804 89
imp 43805 89
imp 671 43806
imp 43807 89
imp 43808 43743
imp 1431 43809
imp 43801 43810
all 43811
all 43812
all 43813
* 183 2479
s 43815
= 7 43816
imp 43817 89
all 43818
imp 43819 89
* 1 43816
+ 43821 5
= 2881 43822
imp 43823 89
all 43824
imp 43825 89
imp 43826 89
imp 43820 43827
imp 43828 89
imp 43829 558
imp 541 43830
all 43831
all 43832
imp 1438 43766
imp 1431 43834
imp 43833 43835
all 43836
all 43837
all 43838
all 43839
= 3287 1416
imp 43841 89
all 43842
imp 43843 89
imp 43844 89
imp 1413 43845
imp 43846 89
imp 43847 558
imp 541 43848
all 43849
all 43850
= 2479 551
imp 43852 89
all 43853
imp 43854 89
imp 43855 89
imp 548 43856
imp 43857 89
imp 1438 43858
imp 1431 43859
imp 43851 43860
all 43861
all 43862
all 43863
all 43864
all 43865
spec 1447 394 6682
spec 43866 142 43867
spec 43840 127 43868
spec 43814 17 43869
spec 43775 1923 43870
spec 43751 5 43871
spec 43728 1 43872
mp 43718 43873 6682
mp 24011 43874 6682
mp 355 43875 6682
mp 43417 43717 43876
mp 43612 43667 43877
intro 43878
imp 1018 14744
imp 136 43880
spec 225 5 6682
spec 43881 549 43882
spec 18755 549 18756
mp 24011 43884 6682
mp 33218 43883 43885
mp 43597 43886 6682
mp 1825 43879 43887
mp 3103 6682 43888
intro 43889
* 6 17
s 43891
+ 43892 1
* 28222 142
s 43894
= 43893 43895
imp 43896 89
all 43897
imp 43898 89
* 1 43895
+ 43900 43891
= 394 43901
imp 43902 89
all 43903
imp 43904 89
imp 43905 89
imp 43899 43906
imp 43907 89
subst 797 5 549 6682 8006
+ 3378 1
* 24508 142
s 43911
= 43910 43912
imp 43913 89
all 43914
imp 43915 89
* 1 43912
+ 43917 3377
= 394 43918
imp 43919 89
all 43920
imp 43921 89
imp 43922 89
imp 43916 43923
imp 43924 89
s 29617
= 7 43926
imp 43927 89
all 43928
imp 43929 89
* 1 43926
+ 43931 5
= 142 43932
imp 43933 89
all 43934
imp 43935 89
imp 43936 89
imp 43930 43937
imp 43938 89
= 3238 43926
imp 43940 89
all 43941
imp 43942 89
+ 43931 549
= 142 43944
imp 43945 89
all 43946
imp 43947 89
imp 43948 89
imp 43943 43949
imp 43950 89
= 6029 30017
imp 43952 89
all 43953
imp 43954 89
* 1 30017
+ 43956 720
= 394 43957
imp 43958 89
all 43959
imp 43960 89
imp 43961 89
imp 43955 43962
imp 43963 89
= 7 30017
imp 43965 89
all 43966
imp 43967 89
+ 43956 5
= 394 43969
imp 43970 89
all 43971
imp 43972 89
imp 43973 89
imp 43968 43974
imp 43975 89
imp 43976 42267
imp 43964 43977
s 29707
= 184 43979
imp 43980 89
all 43981
imp 43982 89
* 1 43979
+ 43984 17
= 542 43985
imp 43986 89
all 43987
imp 43988 89
imp 43989 89
imp 43983 43990
imp 43991 89
= 7 43979
imp 43993 89
all 43994
imp 43995 89
+ 43984 5
= 542 43997
imp 43998 89
all 43999
imp 44000 89
imp 44001 89
imp 43996 44002
imp 44003 89
imp 44004 119
imp 43992 44005
all 44006
= 184 43669
imp 44008 89
all 44009
imp 44010 89
+ 43674 17
= 549 44012
imp 44013 89
all 44014
imp 44015 89
imp 44016 89
imp 44011 44017
imp 44018 89
imp 43682 119
imp 44019 44020
all 44021
all 44022
= 720 492
imp 44024 89
all 44025
imp 44026 89
imp 44027 89
imp 490 44028
imp 44029 89
= 720 647
imp 44031 89
all 44032
imp 44033 89
imp 44034 89
imp 646 44035
imp 44036 89
imp 44037 119
imp 44030 44038
all 44039
all 44040
all 44041
spec 660 127 6682
spec 44042 17 44043
spec 44023 549 44044
spec 44007 542 44045
spec 43978 1 44046
* 3411 394
s 44048
= 3238 44049
imp 44050 89
all 44051
imp 44052 89
* 1 44049
+ 44054 549
= 542 44055
imp 44056 89
all 44057
imp 44058 89
imp 44059 89
imp 44053 44060
imp 44061 89
= 6029 3411
imp 44063 89
all 44064
imp 44065 89
= 7197 3376
imp 44067 89
all 44068
imp 44069 89
* 3376 542
s 44071
= 7 44072
imp 44073 89
all 44074
imp 44075 89
* 1 44072
+ 44077 5
= 549 44078
imp 44079 89
all 44080
imp 44081 89
imp 44082 89
imp 44076 44083
imp 44084 89
imp 44085 43976
imp 44070 44086
spec 43656 549 6682
spec 44087 542 44088
spec 107 1923 6682
mp 44066 44089 44090
mp 44062 44091 6682
mp 43951 44047 44092
= 184 455
imp 44094 89
all 44095
imp 44096 89
* 1 455
+ 44098 17
= 394 44099
imp 44100 89
all 44101
imp 44102 89
imp 44103 89
imp 44097 44104
imp 44105 89
subst 44106 5 549 6682 6682
mp 43939 44093 44107
subst 43925 542 1 44108 6682
subst 43908 549 5 43909 44109
mp 3103 6682 44110
intro 44111
mp 43597 43890 44112
intro 44113
dne 44114
intro 44115
intro 44116
gen 44117
gen 44118
mp 24014 6682 44119
mp 43392 44120 6682
intro 44121
mp 43395 43595 44122
intro 44123
mp 43398 43559 44124
intro 44125
mp 43557 43558 44126
intro 44127
intro 44128
mp 43421 6682 6682
intro 44130
intro 44131
mp 43423 6682 44132
intro 44133
dne 44134
mp 43421 44129 44135
intro 44136
mp 43392 6682 6682
intro 44138
intro 44139
mp 43423 6682 44140
intro 44141
dne 44142
mp 43392 44137 44143
intro 44144
mp 43424 44145 6682
mp 43523 6682 44146
intro 44147
gen 44148
mp 43426 6682 44149
intro 44150
dne 44151
mp 43496 6682 44152
intro 44153
gen 44154
mp 43429 43469 44155
intro 44156
dne 44157
intro 44158
mp 709 6682 6682
intro 44160
intro 44161
mp 3122 6682 44162
intro 44163
dne 44164
mp 709 44159 44165
intro 44166
mp 3121 6682 6682
intro 44168
intro 44169
mp 3122 6682 44170
intro 44171
dne 44172
mp 3121 44167 44173
intro 44174
mp 3123 6682 6682
intro 44176
intro 44177
mp 3125 6682 44178
intro 44179
dne 44180
mp 3123 44175 44181
intro 44182
mp 3125 6682 43138
intro 44184
dne 44185
mp 1367 44183 44186
intro 44187
mp 3126 44188 6682
mp 43404 6682 44189
intro 44190
gen 44191
mp 3128 6682 44192
intro 44193
dne 44194
mp 43377 6682 44195
intro 44196
gen 44197
mp 3131 6682 44198
intro 44199
dne 44200
intro 44201
gen 44202
gen 44203
mp 3165 43350 44204
intro 44205
= 51 1360
imp 44207 89
all 44208
imp 44209 89
imp 44210 89
imp 1358 44211
imp 44212 89
= 51 348
imp 44214 89
all 44215
imp 44216 89
imp 44217 89
imp 337 44218
imp 44219 89
= 51 3096
imp 44221 89
all 44222
imp 44223 89
imp 44224 89
imp 3095 44225
imp 44226 89
imp 44220 44227
imp 1371 44228
all 44229
all 44230
imp 44213 89
imp 44231 44232
imp 44233 89
imp 44234 89
imp 44213 44235
imp 44236 89
imp 44237 89
all 44238
imp 44239 89
spec 3116 51 6682
s 1167
= 1107 44242
imp 44243 89
all 44244
imp 44245 89
* 1 44242
+ 44247 51
= 51 44248
imp 44249 89
all 44250
imp 44251 89
imp 44252 89
imp 44246 44253
imp 44254 89
* 183 51
s 44256
= 7 44257
imp 44258 89
all 44259
imp 44260 89
* 1 44257
+ 44262 5
= 51 44263
imp 44264 89
all 44265
imp 44266 89
imp 44267 89
imp 44261 44268
imp 44269 89
* 1375 51
s 44271
= 3091 44272
imp 44273 89
all 44274
imp 44275 89
* 1 44272
+ 44277 3089
= 51 44278
imp 44279 89
all 44280
imp 44281 89
imp 44282 89
imp 44276 44283
imp 44284 89
imp 44270 44285
imp 1371 44286
all 44287
all 44288
imp 44255 89
imp 44289 44290
imp 44291 89
imp 44292 89
imp 44255 44293
imp 44294 89
spec 44238 51 6682
+ 1106 0
= 44297 44242
spec 44244 0 6682
= 44297 1
+ 51 51
= 1 44242
= 44242 1
= 1 44301
= 44301 1
+ 51 0
s 44306
= 44307 208
add0 51
law 44309
refl 44307
law 44311
subst 44308 44306 51 44310 44312
addS 51 0
law 44314
subst 44305 44307 1106 44313 44315
refl 44301
law 44317
subst 44304 44301 1106 44316 44318
= 44242 208
refl 44242
law 44321
subst 44320 1167 51 26608 44322
subst 44303 1106 44301 44319 44323
subst 44302 44242 44301 44324 44322
+ 44301 0
add0 44301
law 44327
= 44297 21157
refl 44297
law 44330
subst 44329 1106 44301 44319 44331
subst 44300 44326 44301 44328 44332
subst 44300 44301 44242 44325 44333
mp 44298 44299 44334
intro 44335
mp 44246 6682 44336
* 0 44242
+ 44338 51
= 51 44339
spec 44250 0 6682
= 1 44339
= 44339 1
+ 0 51
spec 3 51 6682
= 44339 5570
= 44338 1
* 0 44301
spec 49 44301 6682
= 44338 48
refl 44338
law 44351
subst 44350 44242 44301 44324 44352
subst 44347 44348 0 44349 44353
refl 44339
law 44355
subst 44346 44338 0 44354 44356
subst 44343 44344 51 44345 44357
subst 44342 44339 51 44358 44356
mp 44340 44341 44359
intro 44360
mp 44252 44337 44361
intro 44362
mp 44255 6682 44363
= 695 0
imp 44365 89
all 44366
imp 44367 89
imp 112 14744
imp 44368 44369
spec 21334 0 21335
spec 44370 5 44371
mp 1371 44372 6682
mp 39220 44373 35376
mp 21324 21325 44374
intro 44375
dne 44376
intro 44377
intro 44378
gen 44379
gen 44380
mp 44289 6682 44381
mp 44255 44382 44363
intro 44383
mp 44292 44364 44384
intro 44385
mp 44295 44296 44386
intro 44387
mp 44240 44241 44388
intro 44389
mp 3118 44206 44390
intro 44391
imp 398 816
all 44393
imp 44394 89
imp 298 44395
imp 44396 89
imp 44397 89
imp 527 44398
imp 44399 89
imp 44400 89
all 44401
imp 44402 89
spec 1094 5 6682
spec 44403 1 44404
imp 1080 527
imp 2360 816
all 44407
imp 44408 89
imp 298 44409
imp 44410 89
imp 44411 89
imp 398 44412
imp 44413 89
imp 44414 398
all 44415
spec 1104 17 6682
spec 44416 5 44417
spec 44406 1 44418
mp 824 44419 6682
spec 1347 1 6682
= 5 127
imp 2360 942
all 44423
imp 44424 89
imp 527 44425
imp 44426 89
imp 44427 89
imp 398 44428
imp 44429 89
imp 44430 527
imp 2863 816
all 44432
imp 44433 89
imp 298 44434
imp 44435 89
imp 44436 89
imp 2360 44437
imp 44438 89
imp 44439 298
all 44440
spec 1351 127 6682
spec 44441 17 44442
spec 44431 5 44443
mp 2846 44444 6682
subst 527 5 127 6682 44445
mp 932 6682 44446
intro 44447
= 22790 1
= 22790 70
subst 1114 1 51 6682 6841
refl 41539
law 44452
subst 44450 51 1 44451 44453
subst 44449 59 127 6682 44454
= 1 22790
spec 53 5 6682
subst 44456 41539 5 44457 44453
subst 1017 41539 127 44455 44458
mp 44422 44448 44459
intro 44460
mp 1113 44421 44461
= 874 142
imp 44463 89
all 44464
imp 44465 89
imp 1718 2913
imp 44467 89
imp 44468 89
all 44469
imp 44470 89
imp 2923 2199
imp 2051 44472
imp 44473 89
imp 44471 44474
imp 44475 89
imp 44476 89
imp 5869 44477
imp 44478 89
imp 44479 89
imp 2188 44480
imp 44481 89
imp 44482 89
all 44483
imp 44484 89
imp 44485 89
all 44486
spec 1611 142 31504
imp 6705 89
all 44489
imp 2073 89
all 44491
imp 44492 89
spec 1612 5 6682
spec 44493 142 44494
imp 1908 2913
imp 44496 89
imp 44497 89
all 44498
imp 44499 89
imp 2923 1915
imp 1877 44501
imp 44502 89
imp 44500 44503
imp 44504 89
imp 44505 89
imp 5869 44506
imp 44507 89
imp 44508 89
imp 2054 44509
imp 44510 89
imp 44511 89
all 44512
imp 44513 89
imp 44514 89
all 44515
imp 2303 1579
imp 44517 89
imp 44518 89
all 44519
imp 44520 89
imp 1589 2315
imp 2269 44522
imp 44523 89
imp 44521 44524
imp 44525 89
imp 44526 89
imp 965 44527
imp 44528 89
imp 44529 89
imp 2288 44530
imp 44531 89
imp 44532 89
all 44533
imp 44534 89
imp 44535 89
all 44536
imp 44537 89
spec 1612 17 6682
spec 44538 142 44539
= 2924 549
imp 44541 89
all 44542
imp 44543 89
imp 30379 89
all 44545
imp 30214 89
all 44547
imp 44548 89
spec 1612 127 6682
spec 44549 142 44550
spec 16648 0 35488
imp 2710 4115
imp 44553 89
imp 44554 89
all 44555
imp 44556 89
imp 44557 8343
imp 44558 89
imp 44559 89
imp 9955 44560
imp 44561 89
imp 44562 89
imp 2696 44563
imp 44564 89
imp 44565 89
all 44566
imp 44567 89
imp 44568 259
imp 19381 2164
imp 44570 89
imp 44571 89
imp 1367 44572
imp 44573 89
imp 44574 89
all 44575
imp 44576 89
imp 44577 89
all 44578
imp 44579 89
imp 44580 2863
all 44581
all 44569
imp 44582 44583
imp 44583 44582
imp 44585 89
imp 44584 44586
imp 4435 2462
all 44588
imp 2992 7393
imp 44590 89
imp 44591 89
all 44592
imp 44593 89
imp 7399 2929
imp 2922 44595
imp 44596 89
imp 44594 44597
imp 44598 89
imp 44599 89
imp 7361 44600
imp 44601 89
imp 44602 89
imp 2978 44603
imp 44604 89
imp 44605 89
all 44606
imp 44607 89
imp 44608 123
all 44609
imp 44589 44610
imp 44610 44589
imp 44612 89
imp 44611 44613
imp 44614 89
imp 2923 44615
imp 4420 44616
imp 8508 446
all 44618
imp 7774 123
all 44620
imp 44619 44621
imp 44621 44619
imp 44623 89
imp 44622 44624
imp 44625 89
imp 1135 44626
imp 2469 44627
all 44628
spec 2140 142 6682
spec 44629 394 44630
spec 44617 51 44631
mp 2768 44632 6682
mp 2471 44633 6682
mp 44584 6682 6682
intro 44635
intro 44636
mp 44587 44634 44637
intro 44638
dne 44639
= 592 2150
imp 44641 89
all 44642
imp 44643 89
+ 2155 142
= 17 44645
imp 44646 89
all 44647
imp 44648 89
imp 44649 89
imp 44644 44650
imp 44651 89
imp 44652 89
imp 19408 44653
imp 44654 89
imp 44655 89
imp 1367 44656
imp 44657 89
imp 44658 89
all 44659
imp 44660 89
imp 44661 89
all 44662
imp 44663 89
imp 19408 2164
imp 44665 89
imp 44666 89
imp 1367 44667
imp 44668 89
imp 44669 89
all 44670
imp 44671 89
imp 44672 89
all 44673
imp 44674 89
imp 44675 119
imp 44664 44676
imp 19466 44653
imp 44678 89
imp 44679 89
imp 1367 44680
imp 44681 89
imp 44682 89
all 44683
imp 44684 89
imp 44685 89
all 44686
imp 44687 89
imp 19466 2164
imp 44689 89
imp 44690 89
imp 1367 44691
imp 44692 89
imp 44693 89
all 44694
imp 44695 89
imp 44696 89
all 44697
imp 44698 89
imp 44699 119
imp 44688 44700
all 44701
imp 2981 1743
imp 44703 89
imp 44704 89
imp 1367 44705
imp 44706 89
imp 44707 89
all 44708
imp 44709 89
imp 44710 89
all 44711
imp 44712 89
imp 2992 119
imp 44713 44714
all 44715
all 44716
spec 1759 394 6682
spec 44717 51 44718
spec 44702 1 44719
spec 44677 394 44720
mp 44580 44721 6682
mp 19405 44722 19813
subst 1114 1 394 44723 6841
subst 2462 394 1 44724 6682
intro 44725
gen 44726
mp 44582 44640 44727
spec 44569 1 44728
mp 30379 44729 6682
mp 259 44552 44730
spec 124 0 39288
= 8 21493
= 13 21157
imp 44734 796
spec 46 1 6682
spec 45 0 44736
spec 44735 5 44737
= 18 1
= 1 22283
refl 21493
law 44741
subst 44740 21493 5 22287 44742
imp 2783 4115
imp 44744 89
imp 44745 89
all 44746
imp 44747 89
imp 4125 2315
imp 2269 44749
imp 44750 89
imp 44748 44751
imp 44752 89
imp 44753 89
imp 7247 44754
imp 44755 89
imp 44756 89
imp 2769 44757
imp 44758 89
imp 44759 89
all 44760
imp 44761 89
imp 2258 7393
imp 44763 89
imp 44764 89
all 44765
imp 44766 89
imp 44767 7402
imp 44768 89
imp 44769 89
imp 19994 44770
imp 44771 89
imp 44772 89
imp 2225 44773
imp 44774 89
imp 44775 89
all 44776
imp 44777 89
imp 5090 7523
imp 44779 89
imp 44780 89
all 44781
imp 44782 89
imp 7529 2315
imp 2269 44784
imp 44785 89
imp 44783 44786
imp 44787 89
imp 44788 89
imp 20055 44789
imp 44790 89
imp 44791 89
imp 5075 44792
imp 44793 89
imp 44794 89
all 44795
imp 44796 89
imp 4038 2462
imp 6241 44798
all 44799
imp 44800 89
imp 33420 44801
imp 44802 89
imp 44803 89
imp 38531 44804
imp 44805 89
= 2924 1878
imp 44807 89
all 44808
imp 44809 89
imp 6241 4038
imp 7887 44811
all 44812
imp 44813 89
imp 33507 44814
imp 44815 89
imp 44816 89
imp 44810 44817
imp 44818 89
imp 7622 2470
imp 29566 33646
imp 44821 89
imp 44822 89
all 44823
imp 44824 89
imp 10175 2559
imp 2458 44826
imp 44827 89
imp 44825 44828
imp 44829 89
imp 44830 89
imp 44820 44831
imp 44832 89
imp 44833 89
imp 29551 44834
imp 44835 89
imp 44836 89
all 44837
imp 44838 89
imp 5631 7523
imp 44840 89
imp 44841 89
all 44842
imp 44843 89
imp 44844 7532
imp 44845 89
imp 44846 89
imp 20055 44847
imp 44848 89
imp 44849 89
imp 5617 44850
imp 44851 89
imp 44852 89
all 44853
imp 44854 89
imp 2710 7393
imp 44856 89
imp 44857 89
all 44858
imp 44859 89
imp 7399 2559
imp 2458 44861
imp 44862 89
imp 44860 44863
imp 44864 89
imp 44865 89
imp 7361 44866
imp 44867 89
imp 44868 89
imp 2696 44869
imp 44870 89
imp 44871 89
all 44872
imp 44873 89
imp 6163 4991
imp 44874 44875
imp 44855 44876
imp 44839 44877
imp 44819 44878
imp 4125 44879
imp 7399 44880
imp 7529 44881
imp 4420 44882
= 4126 2228
imp 44884 89
all 44885
imp 44886 89
imp 7887 6241
imp 8998 44888
all 44889
imp 44890 89
imp 33594 44891
imp 44892 89
imp 44893 89
imp 44887 44894
imp 44895 89
imp 2877 2879
imp 8616 2879
imp 6207 2897
all 44899
all 44900
imp 44901 6226
imp 44902 89
imp 44903 89
imp 1367 44904
imp 44905 89
imp 44906 89
all 44907
imp 44908 89
imp 44909 89
all 44910
imp 44911 89
imp 44912 9611
imp 44913 89
imp 44914 89
all 44915
imp 44916 89
imp 9617 2929
imp 2922 44918
imp 44919 89
imp 44917 44920
imp 44921 89
imp 44922 89
imp 44898 44923
imp 44924 89
imp 44925 89
imp 44897 44926
imp 44927 89
imp 44928 89
all 44929
imp 44930 89
imp 2958 33646
imp 44932 89
imp 44933 89
all 44934
imp 44935 89
imp 10175 2929
imp 2922 44937
imp 44938 89
imp 44936 44939
imp 44940 89
imp 44941 89
imp 20078 44942
imp 44943 89
imp 44944 89
imp 2944 44945
imp 44946 89
imp 44947 89
all 44948
imp 44949 89
imp 2992 7523
imp 44951 89
imp 44952 89
all 44953
imp 44954 89
imp 7529 2929
imp 2922 44956
imp 44957 89
imp 44955 44958
imp 44959 89
imp 44960 89
imp 7491 44961
imp 44962 89
imp 44963 89
imp 2978 44964
imp 44965 89
imp 44966 89
all 44967
imp 44968 89
imp 6054 2762
imp 44969 44970
imp 44950 44971
imp 44931 44972
imp 44896 44973
imp 7399 44974
imp 7529 44975
imp 10175 44976
imp 2469 44977
all 44978
= 6308 2479
imp 44980 89
all 44981
imp 44982 89
= 6308 2228
imp 44984 89
all 44985
imp 44986 89
imp 8998 7887
imp 9091 44988
all 44989
imp 44990 89
imp 44987 44991
imp 44992 89
imp 44993 89
imp 44983 44994
imp 44995 89
imp 4160 9752
imp 44997 89
imp 44998 89
all 44999
imp 45000 89
imp 9758 4131
imp 4124 45002
imp 45003 89
imp 45001 45004
imp 45005 89
imp 45006 89
imp 36950 45007
imp 45008 89
imp 45009 89
imp 4146 45010
imp 45011 89
imp 45012 89
all 45013
imp 45014 89
imp 4194 9611
imp 45016 89
imp 45017 89
all 45018
imp 45019 89
imp 9617 4131
imp 4124 45021
imp 45022 89
imp 45020 45023
imp 45024 89
imp 45025 89
imp 18198 45026
imp 45027 89
imp 45028 89
imp 4180 45029
imp 45030 89
imp 45031 89
all 45032
imp 45033 89
imp 7755 33646
imp 45035 89
imp 45036 89
all 45037
imp 45038 89
imp 10175 4131
imp 4124 45040
imp 45041 89
imp 45039 45042
imp 45043 89
imp 45044 89
imp 7623 45045
imp 45046 89
imp 45047 89
imp 7741 45048
imp 45049 89
imp 45050 89
all 45051
imp 45052 89
imp 45053 3012
imp 45034 45054
imp 45015 45055
imp 44996 45056
imp 7529 45057
imp 10175 45058
imp 9617 45059
imp 4045 45060
all 45061
all 45062
= 907 2479
imp 45064 89
all 45065
imp 45066 89
imp 9091 398
imp 9180 45068
all 45069
imp 45070 89
imp 45067 45071
imp 45072 89
imp 45073 89
imp 36980 45074
imp 45075 89
imp 6407 9928
imp 45077 89
imp 45078 89
all 45079
imp 45080 89
imp 9934 6313
imp 6307 45082
imp 45083 89
imp 45081 45084
imp 45085 89
imp 45086 89
imp 36994 45087
imp 45088 89
imp 45089 89
imp 6393 45090
imp 45091 89
imp 45092 89
all 45093
imp 45094 89
imp 8668 9752
imp 45096 89
imp 45097 89
all 45098
imp 45099 89
imp 9758 6313
imp 6307 45101
imp 45102 89
imp 45100 45103
imp 45104 89
imp 45105 89
imp 36120 45106
imp 45107 89
imp 45108 89
imp 8654 45109
imp 45110 89
imp 45111 89
all 45112
imp 45113 89
imp 7854 2305
imp 45115 89
imp 45116 89
all 45117
imp 45118 89
imp 2270 6313
imp 6307 45120
imp 45121 89
imp 45119 45122
imp 45123 89
imp 45124 89
imp 2289 45125
imp 45126 89
imp 45127 89
imp 7840 45128
imp 45129 89
imp 45130 89
all 45131
imp 45132 89
imp 45133 3012
imp 45114 45134
imp 45095 45135
imp 45076 45136
imp 2013 45137
imp 9617 45138
imp 9758 45139
imp 6248 45140
all 45141
all 45142
all 45143
imp 14476 10105
imp 45145 89
imp 45146 89
all 45147
imp 45148 89
imp 10111 7966
imp 7960 45150
imp 45151 89
imp 45149 45152
imp 45153 89
imp 45154 89
imp 37033 45155
imp 45156 89
imp 45157 89
imp 14462 45158
imp 45159 89
imp 45160 89
all 45161
imp 45162 89
imp 19234 2676
imp 45164 89
imp 45165 89
all 45166
imp 45167 89
imp 2471 7966
imp 7960 45169
imp 45170 89
imp 45168 45171
imp 45172 89
imp 45173 89
imp 2674 45174
imp 45175 89
imp 45176 89
imp 19220 45177
imp 45178 89
imp 45179 89
all 45180
imp 45181 89
imp 29915 3012
imp 45182 45183
imp 45163 45184
imp 37032 45185
imp 2013 45186
imp 2270 45187
imp 9934 45188
imp 7894 45189
all 45190
all 45191
all 45192
all 45193
imp 14649 2913
imp 45195 89
imp 45196 89
all 45197
imp 45198 89
imp 2923 9056
imp 9050 45200
imp 45201 89
imp 45199 45202
imp 45203 89
imp 45204 89
imp 2880 45205
imp 45206 89
imp 45207 89
imp 14635 45208
imp 45209 89
imp 45210 89
all 45211
imp 45212 89
imp 9070 3012
imp 29967 45214
imp 45213 45215
imp 2872 45216
imp 2013 45217
imp 2270 45218
imp 2471 45219
imp 9005 45220
all 45221
all 45222
all 45223
all 45224
all 45225
spec 3026 142 6682
spec 45226 720 45227
spec 45194 549 45228
spec 45144 542 45229
spec 45063 127 45230
spec 44979 17 45231
spec 44883 5 45232
mp 2768 45233 6682
mp 7399 45234 6682
mp 4125 45235 6682
mp 2923 45236 6682
mp 44806 45237 6682
mp 44797 45238 6682
mp 44778 45239 6682
mp 44762 45240 6682
imp 7543 8976
imp 44839 45242
imp 4420 45243
imp 2958 9611
imp 45245 89
imp 45246 89
all 45247
imp 45248 89
imp 45249 44920
imp 45250 89
imp 45251 89
imp 18198 45252
imp 45253 89
imp 45254 89
imp 2944 45255
imp 45256 89
imp 45257 89
all 45258
imp 45259 89
imp 2992 33646
imp 45261 89
imp 45262 89
all 45263
imp 45264 89
imp 45265 44939
imp 45266 89
imp 45267 89
imp 7623 45268
imp 45269 89
imp 45270 89
imp 2978 45271
imp 45272 89
imp 45273 89
all 45274
imp 45275 89
imp 45276 123
imp 45260 45277
imp 2469 45278
all 45279
imp 3039 9752
imp 45281 89
imp 45282 89
all 45283
imp 45284 89
imp 9758 1594
imp 1588 45286
imp 45287 89
imp 45285 45288
imp 45289 89
imp 45290 89
imp 36120 45291
imp 45292 89
imp 45293 89
imp 3028 45294
imp 45295 89
imp 45296 89
all 45297
imp 45298 89
imp 1577 9611
imp 45300 89
imp 45301 89
all 45302
imp 45303 89
imp 9617 1594
imp 1588 45305
imp 45306 89
imp 45304 45307
imp 45308 89
imp 45309 89
imp 36140 45310
imp 45311 89
imp 45312 89
imp 1527 45313
imp 45314 89
imp 45315 89
all 45316
imp 45317 89
imp 45318 123
imp 45299 45319
imp 2091 45320
all 45321
all 45322
spec 45323 142 6682
spec 45280 127 45324
spec 45244 17 45325
mp 2768 45326 6682
mp 44797 45327 6682
mp 44778 45328 6682
mp 147 45241 45329
subst 797 5 127 45330 8006
subst 9473 5 21493 44743 45331
imp 31222 2226
imp 5090 31225
imp 45334 89
imp 45335 89
all 45336
imp 45337 89
imp 31231 2315
imp 2269 45339
imp 45340 89
imp 45338 45341
imp 45342 89
imp 45343 89
imp 45333 45344
imp 45345 89
imp 45346 89
imp 5075 45347
imp 45348 89
imp 45349 89
all 45350
imp 45351 89
imp 31282 2470
imp 29566 31285
imp 45354 89
imp 45355 89
all 45356
imp 45357 89
imp 31291 2559
imp 2458 45359
imp 45360 89
imp 45358 45361
imp 45362 89
imp 45363 89
imp 45353 45364
imp 45365 89
imp 45366 89
imp 29551 45367
imp 45368 89
imp 45369 89
all 45370
imp 45371 89
imp 2509 7393
imp 45373 89
imp 45374 89
all 45375
imp 45376 89
imp 45377 44863
imp 45378 89
imp 45379 89
imp 19994 45380
imp 45381 89
imp 45382 89
imp 2477 45383
imp 45384 89
imp 45385 89
all 45386
imp 45387 89
imp 44568 24610
imp 45388 45389
imp 45372 45390
= 5704 0
imp 45392 2879
= 64 5261
imp 45394 89
imp 44912 45395
imp 45396 89
imp 45397 89
all 45398
imp 45399 89
imp 45392 89
imp 45401 2929
imp 2922 45402
imp 45403 89
imp 45400 45404
imp 45405 89
imp 45406 89
imp 45393 45407
imp 45408 89
imp 45409 89
imp 44897 45410
imp 45411 89
imp 45412 89
all 45413
imp 45414 89
imp 2958 7523
imp 45416 89
imp 45417 89
all 45418
imp 45419 89
imp 45420 44958
imp 45421 89
imp 45422 89
imp 31375 45423
imp 45424 89
imp 45425 89
imp 2944 45426
imp 45427 89
imp 45428 89
all 45429
imp 45430 89
imp 44608 11125
imp 45431 45432
imp 45415 45433
all 45434
imp 35902 1054
imp 4160 35905
imp 45437 89
imp 45438 89
all 45439
imp 45440 89
imp 35911 4131
imp 4124 45442
imp 45443 89
imp 45441 45444
imp 45445 89
imp 45446 89
imp 45436 45447
imp 45448 89
imp 45449 89
imp 4146 45450
imp 45451 89
imp 45452 89
all 45453
imp 45454 89
imp 4194 33646
imp 45456 89
imp 45457 89
all 45458
imp 45459 89
imp 45460 45042
imp 45461 89
imp 45462 89
imp 20078 45463
imp 45464 89
imp 45465 89
imp 4180 45466
imp 45467 89
imp 45468 89
all 45469
imp 45470 89
imp 7755 7523
imp 45472 89
imp 45473 89
all 45474
imp 45475 89
imp 7529 4131
imp 4124 45477
imp 45478 89
imp 45476 45479
imp 45480 89
imp 45481 89
imp 7491 45482
imp 45483 89
imp 45484 89
imp 7741 45485
imp 45486 89
imp 45487 89
all 45488
imp 45489 89
imp 45490 2727
imp 45471 45491
imp 45455 45492
all 45493
all 45494
= 19207 0
imp 45496 1054
* 2479 394
= 64 45498
imp 45499 89
imp 6407 45500
imp 45501 89
imp 45502 89
all 45503
imp 45504 89
imp 45496 89
imp 45506 6313
imp 6307 45507
imp 45508 89
imp 45505 45509
imp 45510 89
imp 45511 89
imp 45497 45512
imp 45513 89
imp 45514 89
imp 6393 45515
imp 45516 89
imp 45517 89
all 45518
imp 45519 89
imp 8668 9611
imp 45521 89
imp 45522 89
all 45523
imp 45524 89
imp 9617 6313
imp 6307 45526
imp 45527 89
imp 45525 45528
imp 45529 89
imp 45530 89
imp 18198 45531
imp 45532 89
imp 45533 89
imp 8654 45534
imp 45535 89
imp 45536 89
all 45537
imp 45538 89
imp 45133 2727
imp 45539 45540
imp 45520 45541
all 45542
all 45543
all 45544
imp 207 45545
imp 4125 45546
imp 4420 45547
imp 14476 2654
imp 45549 89
imp 45550 89
all 45551
imp 45552 89
imp 2623 7966
imp 7960 45554
imp 45555 89
imp 45553 45556
imp 45557 89
imp 45558 89
imp 2652 45559
imp 45560 89
imp 45561 89
imp 14462 45562
imp 45563 89
imp 45564 89
all 45565
imp 45566 89
imp 45182 31395
imp 45567 45568
all 45569
all 45570
all 45571
imp 207 45572
imp 1135 45573
imp 2469 45574
all 45575
spec 2738 142 6682
spec 45576 542 45577
spec 45548 394 45578
mp 2768 45579 6682
mp 2923 45580 6682
mp 2471 45581 6682
spec 45495 127 45582
spec 45435 5 45583
spec 45391 1 45584
subst 37550 2615 720 6682 37552
subst 30242 720 2615 45586 6682
mp 45352 45585 45587
mp 44762 45588 6682
mp 30379 45589 6682
subst 4991 127 8 45590 7177
subst 44739 127 21493 45332 45591
mp 44733 44738 45592
mp 206 44732 45593
mp 749 44731 45594
mp 3854 32342 45595
intro 45596
dne 45597
mp 36698 6682 45598
intro 45599
gen 45600
mp 44546 44551 45601
intro 45602
dne 45603
mp 44544 6682 45604
intro 45605
gen 45606
mp 44516 44540 45607
intro 45608
dne 45609
mp 37580 6682 45610
intro 45611
gen 45612
mp 44490 44495 45613
intro 45614
dne 45615
mp 4053 6682 45616
intro 45617
gen 45618
mp 44487 44488 45619
intro 45620
dne 45621
intro 45622
mp 298 6682 6682
intro 45624
intro 45625
mp 1342 6682 45626
intro 45627
dne 45628
mp 298 45623 45629
intro 45630
intro 31492
mp 1342 6682 45632
intro 45633
dne 45634
mp 1120 45631 45635
intro 45636
mp 1343 45637 6682
mp 44466 6682 45638
intro 45639
gen 45640
mp 1345 44462 45641
intro 45642
dne 45643
intro 45644
= 69 1
= 69 70
refl 59
law 45648
subst 45647 1 0 6682 45649
subst 45646 21146 0 21160 45650
= 1 69
subst 45652 59 127 6682 45649
subst 9473 59 0 45651 45653
mp 1054 6682 45654
intro 45655
mp 207 45645 45656
mp 932 6682 45657
intro 45658
gen 45659
mp 445 44420 45660
intro 45661
dne 45662
intro 45663
= 48 127
imp 45665 89
all 45666
imp 45667 89
spec 1100 17 6682
subst 527 1 0 6682 44420
mp 45668 45669 45670
mp 776 6682 45671
intro 45672
mp 207 45664 45673
mp 272 6682 45674
intro 45675
gen 45676
mp 1088 44405 45677
intro 45678
dne 45679
mp 868 6682 45680
intro 45681
mp 3886 45682 32668
intro 45683
dne 45684
intro 45685
intro 45686
intro 45687
gen 45688
gen 45689
mp 3088 44392 45690
intro 45691
spec 228 17 21495
imp 38010 123
imp 26997 45694
imp 4213 45695
imp 2923 45696
imp 2270 45697
imp 4045 45698
imp 8668 2913
imp 45700 89
imp 45701 89
all 45702
imp 45703 89
imp 2923 6313
imp 6307 45705
imp 45706 89
imp 45704 45707
imp 45708 89
imp 45709 89
imp 5851 45710
imp 45711 89
imp 45712 89
imp 8654 45713
imp 45714 89
imp 45715 89
all 45716
imp 45717 89
imp 7854 7393
imp 45719 89
imp 45720 89
all 45721
imp 45722 89
imp 45723 31314
imp 45724 89
imp 45725 89
imp 7361 45726
imp 45727 89
imp 45728 89
imp 7840 45729
imp 45730 89
imp 45731 89
all 45732
imp 45733 89
imp 38231 123
imp 45734 45735
imp 45718 45736
imp 4125 45737
imp 2471 45738
imp 6248 45739
all 45740
imp 19234 4115
imp 45742 89
imp 45743 89
all 45744
imp 45745 89
imp 4125 7966
imp 7960 45747
imp 45748 89
imp 45746 45749
imp 45750 89
imp 45751 89
imp 7247 45752
imp 45753 89
imp 45754 89
imp 19220 45755
imp 45756 89
imp 45757 89
all 45758
imp 45759 89
imp 35203 123
imp 7980 45761
imp 45760 45762
imp 1589 45763
imp 2923 45764
imp 7894 45765
all 45766
all 45767
imp 19690 2305
imp 45769 89
imp 45770 89
all 45771
imp 45772 89
imp 45773 9059
imp 45774 89
imp 45775 89
imp 2535 45776
imp 45777 89
imp 45778 89
imp 19676 45779
imp 45780 89
imp 45781 89
all 45782
imp 45783 89
imp 25989 2819
imp 45784 45785
imp 1589 45786
imp 2013 45787
imp 9005 45788
all 45789
all 45790
all 45791
spec 2828 542 6682
spec 45792 127 45793
spec 45768 394 45794
spec 45741 1 45795
spec 45699 17 45796
mp 2469 45797 6682
mp 2013 45798 6682
mp 2471 45799 6682
mp 3011 45800 6682
mp 2943 45801 6682
imp 2863 298
imp 2462 45803
all 45804
imp 45805 89
imp 2360 45806
imp 45807 89
imp 45808 89
imp 2863 45809
imp 45810 89
imp 45811 2863
imp 4038 816
all 45813
imp 45814 89
imp 298 45815
imp 45816 89
imp 45817 89
imp 2462 45818
imp 45819 89
imp 45820 2462
all 45821
spec 1104 394 6682
spec 45822 142 45823
spec 45812 127 45824
mp 2872 45825 6682
mp 2855 45802 45826
mp 294 45693 45827
imp 7755 2676
imp 45829 89
imp 45830 89
all 45831
imp 45832 89
imp 45833 4202
imp 45834 89
imp 45835 89
imp 5516 45836
imp 45837 89
imp 45838 89
imp 7741 45839
imp 45840 89
imp 45841 89
all 45842
imp 45843 89
imp 45844 665
imp 2549 398
all 45846
all 45845
imp 45847 45848
imp 45848 45847
imp 45850 89
imp 45849 45851
imp 6449 2360
all 45853
imp 7854 2913
imp 45855 89
imp 45856 89
all 45857
imp 45858 89
imp 45859 45707
imp 45860 89
imp 45861 89
imp 5869 45862
imp 45863 89
imp 45864 89
imp 7840 45865
imp 45866 89
imp 45867 89
all 45868
imp 45869 89
imp 45870 123
all 45871
imp 45854 45872
imp 45872 45854
imp 45874 89
imp 45873 45875
imp 45876 89
imp 2270 45877
imp 4045 45878
spec 31759 127 31760
spec 45879 17 45880
mp 2469 45881 6682
mp 2013 45882 6682
mp 45849 6682 6682
intro 45884
intro 45885
mp 45852 45883 45886
intro 45887
dne 45888
imp 38240 38209
= 70 1414
imp 45891 89
all 45892
imp 45893 89
imp 4038 446
imp 6241 45895
all 45896
imp 45897 89
imp 37873 45898
imp 45899 89
imp 45900 89
imp 45894 45901
imp 45902 89
imp 45903 35872
all 45904
= 70 1878
imp 45906 89
all 45907
imp 45908 89
imp 7887 2838
all 45910
imp 45911 89
imp 2837 45912
imp 45913 89
imp 45914 89
imp 45909 45915
imp 45916 89
imp 45917 35882
all 45918
all 45919
spec 2850 542 6682
spec 45920 394 45921
spec 45905 142 45922
spec 45890 1 45923
mp 38216 45924 6682
imp 2911 2462
imp 45734 8976
all 45927
all 45926
imp 45929 45928
imp 45928 45929
imp 45931 89
imp 45930 45932
imp 8704 4038
all 45934
imp 7951 7523
imp 45936 89
imp 45937 89
all 45938
imp 45939 89
imp 45940 31383
imp 45941 89
imp 45942 89
imp 7491 45943
imp 45944 89
imp 45945 89
imp 7921 45946
imp 45947 89
imp 45948 89
all 45949
imp 45950 89
imp 45951 123
all 45952
imp 45935 45953
imp 45953 45935
imp 45955 89
imp 45954 45956
imp 45957 89
imp 4125 45958
imp 6248 45959
imp 14691 446
all 45961
imp 25989 123
all 45963
imp 45962 45964
imp 45964 45962
imp 45966 89
imp 45965 45967
imp 45968 89
imp 1135 45969
imp 7894 45970
all 45971
spec 2140 549 6682
spec 45972 542 45973
spec 45960 127 45974
mp 4045 45975 6682
mp 2923 45976 6682
mp 45931 6682 6682
intro 45978
intro 45979
mp 45933 45977 45980
intro 45981
dne 45982
imp 6298 7393
imp 45984 89
imp 45985 89
all 45986
imp 45987 89
imp 45988 31314
imp 45989 89
imp 45990 89
imp 36383 45991
imp 45992 89
imp 45993 89
imp 6254 45994
imp 45995 89
imp 45996 89
all 45997
imp 45998 89
imp 7920 2879
imp 6207 7937
all 46001
all 46002
imp 46003 6226
imp 46004 89
imp 46005 89
imp 1367 46006
imp 46007 89
imp 46008 89
all 46009
imp 46010 89
imp 46011 89
all 46012
imp 46013 89
imp 46014 7523
imp 46015 89
imp 46016 89
all 46017
imp 46018 89
imp 46019 31383
imp 46020 89
imp 46021 89
imp 35945 46022
imp 46023 89
imp 46024 89
imp 46000 46025
imp 46026 89
imp 46027 89
all 46028
imp 46029 89
imp 45951 24319
imp 46030 46031
imp 19690 33646
imp 46033 89
imp 46034 89
all 46035
imp 46036 89
imp 46037 36002
imp 46038 89
imp 46039 89
imp 20078 46040
imp 46041 89
imp 46042 89
imp 19676 46043
imp 46044 89
imp 46045 89
all 46046
imp 46047 89
imp 9041 33646
imp 46049 89
imp 46050 89
all 46051
imp 46052 89
imp 46053 36002
imp 46054 89
imp 46055 89
imp 7623 46056
imp 46057 89
imp 46058 89
imp 9011 46059
imp 46060 89
imp 46061 89
all 46062
imp 46063 89
imp 46064 119
imp 46048 46065
all 46066
imp 14813 2110
imp 46068 89
imp 46069 89
all 46070
imp 46071 89
imp 46072 32166
imp 46073 89
imp 46074 89
imp 1977 46075
imp 46076 89
imp 46077 89
imp 14799 46078
imp 46079 89
imp 46080 89
all 46081
imp 46082 89
imp 32177 119
imp 46083 46084
all 46085
all 46086
spec 2760 720 6682
spec 46087 549 46088
spec 46067 142 46089
spec 46032 1 46090
mp 45999 46091 6682
mp 45734 46092 6682
spec 107 142 6682
subst 12415 142 1 46093 46094
intro 46095
gen 46096
mp 45928 45983 46097
spec 45926 1 46098
mp 2549 46099 6682
mp 2863 45925 46100
imp 2911 2863
imp 31344 8976
all 46103
all 46102
imp 46105 46104
imp 46104 46105
imp 46107 89
imp 46106 46108
imp 8704 2462
all 46110
imp 7951 7393
imp 46112 89
imp 46113 89
all 46114
imp 46115 89
imp 7399 7966
imp 7960 46117
imp 46118 89
imp 46116 46119
imp 46120 89
imp 46121 89
imp 7361 46122
imp 46123 89
imp 46124 89
imp 7921 46125
imp 46126 89
imp 46127 89
all 46128
imp 46129 89
imp 46130 123
all 46131
imp 46111 46132
imp 46132 46111
imp 46134 89
imp 46133 46135
imp 46136 89
imp 2923 46137
imp 6248 46138
spec 45972 394 45973
spec 46139 127 46140
mp 4045 46141 6682
mp 2471 46142 6682
mp 46107 6682 6682
intro 46144
intro 46145
mp 46109 46143 46146
intro 46147
dne 46148
imp 6365 4115
imp 46150 89
imp 46151 89
all 46152
imp 46153 89
imp 46154 31333
imp 46155 89
imp 46156 89
imp 4070 46157
imp 46158 89
imp 46159 89
imp 6351 46160
imp 46161 89
imp 46162 89
all 46163
imp 46164 89
imp 14388 7393
imp 46166 89
imp 46167 89
all 46168
imp 46169 89
imp 46170 46119
imp 46171 89
imp 46172 89
imp 36383 46173
imp 46174 89
imp 46175 89
imp 14374 46176
imp 46177 89
imp 46178 89
all 46179
imp 46180 89
imp 46130 9473
imp 46181 46182
imp 19690 7523
imp 46184 89
imp 46185 89
all 46186
imp 46187 89
imp 46188 35967
imp 46189 89
imp 46190 89
imp 31375 46191
imp 46192 89
imp 46193 89
imp 19676 46194
imp 46195 89
imp 46196 89
all 46197
imp 46198 89
imp 9041 7523
imp 46200 89
imp 46201 89
all 46202
imp 46203 89
imp 46204 35967
imp 46205 89
imp 46206 89
imp 7491 46207
imp 46208 89
imp 46209 89
imp 9011 46210
imp 46211 89
imp 46212 89
all 46213
imp 46214 89
imp 46215 119
imp 46199 46216
all 46217
spec 46087 542 46088
spec 46218 127 46219
spec 46183 1 46220
mp 46165 46221 6682
mp 31344 46222 6682
subst 12415 127 1 46223 6682
intro 46224
gen 46225
mp 46104 46149 46226
spec 46102 1 46227
mp 2549 46228 6682
mp 2360 46101 46229
intro 46230
gen 46231
mp 45847 45889 46232
spec 45845 1 46233
mp 3011 46234 6682
mp 136 45828 46235
intro 46236
intro 46237
intro 46238
intro 46239
intro 46240
intro 46241
intro 46242
intro 46243
intro 46244
gen 46245
gen 46246
gen 46247
gen 46248
gen 46249
gen 46250
gen 46251
mp 3027 45692 46252
intro 46253
mp 2840 6682 6682
intro 46255
intro 46256
mp 2842 37925 46257
intro 46258
dne 46259
spec 2839 1 46260
mp 527 46261 6682
mp 446 46262 6682
intro 46263
intro 46264
intro 46265
gen 46266
gen 46267
gen 46268
gen 46269
mp 2851 46254 46270
intro 46271
imp 2726 136
imp 1908 527
all 46274
all 46273
imp 46275 46276
imp 46276 46275
imp 46278 89
imp 46277 46279
imp 4435 398
all 46281
imp 31217 123
all 46283
imp 46282 46284
imp 46284 46282
imp 46286 89
imp 46285 46287
imp 46288 89
imp 2013 46289
imp 4420 46290
spec 44629 17 44630
spec 46291 5 46292
mp 2768 46293 6682
mp 1589 46294 6682
mp 46277 6682 6682
intro 46296
intro 46297
mp 46280 46295 46298
intro 46299
dne 46300
imp 37846 37781
spec 1159 1 6682
spec 1158 142 46303
spec 46302 127 46304
imp 2783 2360
imp 26941 665
all 46307
all 46306
imp 46309 46308
imp 46308 46309
imp 46311 89
imp 46310 46312
imp 8508 2863
all 46314
imp 26997 123
all 46316
imp 46315 46317
imp 46317 46315
imp 46319 89
imp 46318 46320
imp 46321 89
imp 2471 46322
imp 2469 46323
imp 6449 446
all 46325
imp 7873 123
all 46327
imp 46326 46328
imp 46328 46326
imp 46330 89
imp 46329 46331
imp 46332 89
imp 1135 46333
imp 4045 46334
all 46335
spec 2140 394 6682
spec 46336 142 46337
spec 46324 17 46338
mp 4420 46339 6682
mp 2270 46340 6682
mp 46311 6682 6682
intro 46342
intro 46343
mp 46313 46341 46344
intro 46345
dne 46346
imp 19506 2913
imp 46348 89
imp 46349 89
all 46350
imp 46351 89
imp 46352 2932
imp 46353 89
imp 46354 89
imp 8196 46355
imp 46356 89
imp 46357 89
imp 19491 46358
imp 46359 89
imp 46360 89
all 46361
imp 46362 89
imp 23491 4115
imp 46364 89
imp 46365 89
all 46366
imp 46367 89
imp 46368 4134
imp 46369 89
imp 46370 89
imp 19052 46371
imp 46372 89
imp 46373 89
imp 23477 46374
imp 46375 89
imp 46376 89
all 46377
imp 46378 89
imp 26997 9473
imp 46379 46380
imp 45734 119
imp 31325 46382
all 46383
imp 19234 2110
imp 46385 89
imp 46386 89
all 46387
imp 46388 89
imp 46389 7969
imp 46390 89
imp 46391 89
imp 1977 46392
imp 46393 89
imp 46394 89
imp 19220 46395
imp 46396 89
imp 46397 89
all 46398
imp 46399 89
imp 7980 119
imp 46400 46401
all 46402
all 46403
spec 2760 542 6682
spec 46404 394 46405
spec 46384 127 46406
spec 46381 1 46407
mp 46363 46408 6682
mp 26941 46409 6682
subst 8976 127 1 46410 20607
intro 46411
gen 46412
mp 46308 46347 46413
spec 46306 1 46414
mp 1908 46415 6682
mp 398 46305 46416
mp 44466 46417 6682
intro 46418
gen 46419
mp 46275 46301 46420
spec 46273 1 46421
mp 2818 46422 6682
intro 46423
intro 46424
intro 46425
intro 46426
intro 46427
intro 46428
gen 46429
gen 46430
gen 46431
gen 46432
gen 46433
mp 2829 46272 46434
intro 46435
imp 2509 2676
imp 46437 89
imp 46438 89
all 46439
imp 46440 89
imp 46441 2684
imp 46442 89
imp 46443 89
imp 2478 46444
imp 46445 89
imp 46446 89
imp 2477 46447
imp 46448 89
imp 46449 38979
imp 35215 46450
= 5398 549
imp 46452 89
imp 28101 46453
imp 46454 89
imp 46455 89
all 46456
imp 46457 89
= 2924 142
imp 46459 89
all 46460
imp 46461 89
imp 46462 89
imp 2923 46463
imp 2922 46464
imp 46465 89
imp 46458 46466
imp 46467 89
imp 46468 89
imp 20319 46469
imp 46470 89
imp 46471 89
imp 28090 46472
imp 46473 89
imp 26938 38993
imp 46474 46475
all 46476
imp 4069 2879
imp 20234 27406
imp 46479 89
imp 46480 89
all 46481
imp 46482 89
imp 46483 27419
imp 46484 89
imp 46485 89
imp 46478 46486
imp 46487 89
imp 46488 89
imp 25009 46489
imp 46490 89
imp 26994 35935
imp 46491 46492
all 46493
all 46494
imp 6407 27471
imp 46496 89
imp 46497 89
all 46498
imp 46499 89
imp 46500 27484
imp 46501 89
imp 46502 89
imp 19994 46503
imp 46504 89
imp 46505 89
imp 6393 46506
imp 46507 89
imp 45731 1016
imp 46508 46509
all 46510
all 46511
all 46512
imp 14476 2260
imp 46514 89
imp 46515 89
all 46516
imp 46517 89
imp 2270 27569
imp 7960 46519
imp 46520 89
imp 46518 46521
imp 46522 89
imp 46523 89
imp 2227 46524
imp 46525 89
imp 46526 89
imp 14462 46527
imp 46528 89
imp 29912 1016
imp 46529 46530
all 46531
all 46532
all 46533
all 46534
spec 2333 394 6682
spec 46535 142 46536
spec 46513 127 46537
spec 46495 5 46538
spec 46477 17 46539
spec 46451 1 46540
mp 35192 46541 6682
mp 2796 46542 6682
mp 28555 6682 46543
intro 46544
gen 46545
mp 2798 6682 46546
intro 46547
dne 46548
mp 37 6682 46549
intro 46550
gen 46551
mp 2754 6682 46552
intro 46553
dne 46554
intro 46555
intro 46556
gen 46557
gen 46558
gen 46559
gen 46560
mp 2761 46436 46561
intro 46562
= 127 18
= 142 2571
imp 31282 796
imp 7854 31285
imp 46567 89
imp 46568 89
all 46569
imp 46570 89
imp 46571 31294
imp 46572 89
imp 46573 89
imp 46566 46574
imp 46575 89
imp 46576 89
imp 7840 46577
imp 46578 89
imp 46579 89
all 46580
imp 46581 89
= 1 9437
imp 46582 46583
imp 2877 2572
imp 26861 2572
imp 2581 2897
all 46587
all 46588
imp 46589 2602
imp 46590 89
imp 46591 89
imp 1367 46592
imp 46593 89
imp 46594 89
all 46595
imp 46596 89
imp 46597 89
all 46598
imp 46599 89
= 2614 5712
imp 46601 89
imp 46600 46602
imp 46603 89
imp 46604 89
all 46605
imp 46606 89
imp 38540 89
imp 26870 46608
imp 2922 46609
imp 46610 89
imp 46607 46611
imp 46612 89
imp 46613 89
imp 46586 46614
imp 46615 89
imp 46616 89
imp 46585 46617
imp 46618 89
= 9437 0
imp 4067 46620
imp 31222 46620
imp 4866 4086
all 46623
all 46624
imp 46625 4887
imp 46626 89
imp 46627 89
imp 1367 46628
imp 46629 89
imp 46630 89
all 46631
imp 46632 89
imp 46633 89
all 46634
imp 46635 89
imp 46636 31225
imp 46637 89
imp 46638 89
all 46639
imp 46640 89
imp 46641 31234
imp 46642 89
imp 46643 89
imp 46622 46644
imp 46645 89
imp 46646 89
imp 46621 46647
imp 46648 89
imp 45392 796
imp 7951 45395
imp 46651 89
imp 46652 89
all 46653
imp 46654 89
imp 45401 7966
imp 7960 46656
imp 46657 89
imp 46655 46658
imp 46659 89
imp 46660 89
imp 46650 46661
imp 46662 89
imp 46663 89
imp 7921 46664
imp 46665 89
imp 46666 89
all 46667
imp 46668 89
= 1 5845
imp 46669 46670
all 46671
imp 46649 46672
imp 35925 797
all 46674
imp 46579 46675
all 46676
imp 9163 797
all 46678
imp 33009 46679
all 46680
all 46681
spec 2343 549 6682
spec 46682 2615 46683
spec 46677 2571 46684
spec 46673 59 46685
imp 2911 27356
imp 46687 89
imp 46688 89
all 46689
imp 46690 89
imp 46691 27369
imp 46692 89
imp 46693 89
imp 2880 46694
imp 46695 89
imp 46696 89
imp 2878 46697
imp 46698 89
imp 4113 27406
imp 46700 89
imp 46701 89
all 46702
imp 46703 89
imp 46704 27419
imp 46705 89
imp 46706 89
imp 4070 46707
imp 46708 89
imp 46709 89
imp 4068 46710
imp 46711 89
* 1 163
= 46713 5270
imp 46714 89
imp 46636 46715
imp 46716 89
imp 46717 89
all 46718
imp 46719 89
= 4126 163
imp 46721 89
all 46722
imp 46723 89
imp 46724 89
imp 31231 46725
imp 4124 46726
imp 46727 89
imp 46720 46728
imp 46729 89
imp 46730 89
imp 46622 46731
imp 46732 89
imp 46733 89
imp 46621 46734
imp 46735 89
imp 4176 46736
imp 46712 46737
imp 2923 46738
imp 4125 46739
imp 6248 46740
= 2005 1414
imp 46742 89
imp 6298 46743
imp 46744 89
imp 46745 89
all 46746
imp 46747 89
imp 7399 35270
imp 6307 46749
imp 46750 89
imp 46748 46751
imp 46752 89
imp 46753 89
imp 36383 46754
imp 46755 89
imp 46756 89
imp 6254 46757
imp 46758 89
= 5845 0
imp 6253 46760
imp 31282 46760
imp 30562 6271
all 46763
all 46764
= 695 30567
imp 46766 89
all 46767
imp 46768 89
+ 30572 127
= 17 46770
imp 46771 89
all 46772
imp 46773 89
imp 46774 89
imp 46769 46775
imp 46776 89
imp 46777 89
imp 46765 46778
imp 46779 89
imp 46780 89
imp 1367 46781
imp 46782 89
imp 46783 89
all 46784
imp 46785 89
imp 46786 89
all 46787
imp 46788 89
= 2614 5704
imp 46790 89
imp 46789 46791
imp 46792 89
imp 46793 89
all 46794
imp 46795 89
= 6308 69
imp 46797 89
all 46798
imp 46799 89
imp 46800 89
imp 31291 46801
imp 6307 46802
imp 46803 89
imp 46796 46804
imp 46805 89
imp 46806 89
imp 46762 46807
imp 46808 89
imp 46809 89
imp 46761 46810
imp 46811 89
imp 46162 46812
imp 46759 46813
imp 4125 46814
imp 7399 46815
imp 7894 46816
all 46817
= 2005 1878
imp 46819 89
imp 46014 46820
imp 46821 89
imp 46822 89
all 46823
imp 46824 89
= 7961 17
imp 46826 89
all 46827
imp 46828 89
imp 46829 89
imp 7529 46830
imp 7960 46831
imp 46832 89
imp 46825 46833
imp 46834 89
imp 46835 89
imp 35945 46836
imp 46837 89
imp 46838 89
imp 46000 46839
imp 46840 89
imp 19234 7393
imp 46842 89
imp 46843 89
all 46844
imp 46845 89
imp 46846 46119
imp 46847 89
imp 46848 89
imp 31306 46849
imp 46850 89
imp 46851 89
imp 19220 46852
imp 46853 89
= 26721 0
imp 7920 46855
imp 45392 46855
= 184 12337
imp 46858 89
all 46859
imp 46860 89
imp 46861 7937
all 46862
all 46863
s 40978
* 46865 5
s 46866
= 695 46867
imp 46868 89
all 46869
imp 46870 89
* 1 46867
+ 46872 127
= 17 46873
imp 46874 89
all 46875
imp 46876 89
imp 46877 89
imp 46871 46878
imp 46879 89
imp 46880 89
imp 46864 46881
imp 46882 89
imp 46883 89
imp 1367 46884
imp 46885 89
imp 46886 89
all 46887
imp 46888 89
imp 46889 89
all 46890
imp 46891 89
= 2614 5261
imp 46893 89
imp 46892 46894
imp 46895 89
imp 46896 89
all 46897
imp 46898 89
= 7961 69
imp 46900 89
all 46901
imp 46902 89
imp 46903 89
imp 45401 46904
imp 7960 46905
imp 46906 89
imp 46899 46907
imp 46908 89
imp 46909 89
imp 46857 46910
imp 46911 89
imp 46912 89
imp 46856 46913
imp 46914 89
imp 46854 46915
imp 46841 46916
imp 7399 46917
imp 7529 46918
imp 9005 46919
all 46920
all 46921
= 2005 2228
imp 46923 89
imp 14649 46924
imp 46925 89
imp 46926 89
all 46927
imp 46928 89
= 9051 17
imp 46930 89
all 46931
imp 46932 89
imp 46933 89
imp 10175 46934
imp 9050 46935
imp 46936 89
imp 46929 46937
imp 46938 89
imp 46939 89
imp 19206 46940
imp 46941 89
imp 46942 89
imp 14635 46943
imp 46944 89
imp 9010 2572
imp 35902 2572
imp 2581 9027
all 46948
all 46949
imp 46950 2602
imp 46951 89
imp 46952 89
imp 1367 46953
imp 46954 89
imp 46955 89
all 46956
imp 46957 89
imp 46958 89
all 46959
imp 46960 89
= 2614 24169
imp 46962 89
imp 46961 46963
imp 46964 89
imp 46965 89
all 46966
imp 46967 89
= 9051 69
imp 46969 89
all 46970
imp 46971 89
imp 46972 89
imp 35911 46973
imp 9050 46974
imp 46975 89
imp 46968 46976
imp 46977 89
imp 46978 89
imp 46947 46979
imp 46980 89
imp 46981 89
imp 46946 46982
imp 46983 89
imp 46196 46984
imp 46945 46985
imp 7529 46986
imp 10175 46987
imp 9098 46988
all 46989
all 46990
all 46991
imp 8616 1054
= 2005 2479
imp 46994 89
imp 18669 46995
imp 46996 89
imp 46997 89
all 46998
imp 46999 89
= 9144 17
imp 47001 89
all 47002
imp 47003 89
imp 47004 89
imp 9617 47005
imp 9143 47006
imp 47007 89
imp 47000 47008
imp 47009 89
imp 47010 89
imp 46993 47011
imp 47012 89
imp 47013 89
imp 18655 47014
imp 47015 89
imp 14813 2305
imp 47017 89
imp 47018 89
all 47019
imp 47020 89
imp 47021 9152
imp 47022 89
imp 47023 89
imp 2535 47024
imp 47025 89
imp 47026 89
imp 14799 47027
imp 47028 89
imp 9103 2572
imp 45496 2572
imp 2581 9120
all 47032
all 47033
imp 47034 2602
imp 47035 89
imp 47036 89
imp 1367 47037
imp 47038 89
imp 47039 89
all 47040
imp 47041 89
imp 47042 89
all 47043
imp 47044 89
= 2614 45498
imp 47046 89
imp 47045 47047
imp 47048 89
imp 47049 89
all 47050
imp 47051 89
= 9144 69
imp 47053 89
all 47054
imp 47055 89
imp 47056 89
imp 45506 47057
imp 9143 47058
imp 47059 89
imp 47052 47060
imp 47061 89
imp 47062 89
imp 47031 47063
imp 47064 89
imp 47065 89
imp 47030 47066
imp 47067 89
imp 47029 47068
imp 47016 47069
imp 2270 47070
imp 9617 47071
imp 9187 47072
all 47073
all 47074
all 47075
all 47076
imp 18139 2511
imp 47078 89
imp 47079 89
all 47080
imp 47081 89
= 9233 17
imp 47083 89
all 47084
imp 47085 89
imp 47086 89
imp 2471 47087
imp 9232 47088
imp 47089 89
imp 47082 47090
imp 47091 89
imp 47092 89
imp 2478 47093
imp 47094 89
imp 47095 89
imp 18125 47096
imp 47097 89
imp 18091 2305
imp 47099 89
imp 47100 89
all 47101
imp 47102 89
imp 47103 9241
imp 47104 89
imp 47105 89
imp 2535 47106
imp 47107 89
imp 47108 89
imp 18077 47109
imp 47110 89
imp 9192 2572
imp 2581 9209
all 47113
all 47114
imp 47115 2602
imp 47116 89
imp 47117 89
imp 1367 47118
imp 47119 89
imp 47120 89
all 47121
imp 47122 89
imp 47123 89
all 47124
imp 47125 89
imp 47126 2617
imp 47127 89
imp 47128 89
all 47129
imp 47130 89
= 9233 69
imp 47132 89
all 47133
imp 47134 89
imp 47135 89
imp 2623 47136
imp 9232 47137
imp 47138 89
imp 47131 47139
imp 47140 89
imp 47141 89
imp 2576 47142
imp 47143 89
imp 47144 89
imp 47112 47145
imp 47146 89
imp 47111 47147
imp 47098 47148
imp 2270 47149
imp 2471 47150
imp 9276 47151
all 47152
all 47153
all 47154
all 47155
all 47156
spec 2650 549 6682
spec 47157 542 47158
spec 47077 394 47159
spec 46992 127 47160
spec 46922 17 47161
spec 46818 5 47162
spec 46741 1 47163
mp 4045 47164 6682
mp 2923 47165 6682
mp 2471 47166 6682
mp 46699 47167 6682
mp 2974 47168 6682
mp 46619 46686 47169
spec 46584 142 47170
mp 31245 47171 6682
mp 46565 6682 47172
intro 47173
gen 47174
mp 2976 6682 47175
intro 47176
dne 47177
mp 46564 6682 47178
intro 47179
gen 47180
mp 2694 6682 47181
intro 47182
dne 47183
intro 47184
intro 47185
intro 47186
gen 47187
gen 47188
gen 47189
intro 47190
intro 47191
intro 47192
gen 47193
gen 47194
gen 47195
mp 2739 46563 47196
intro 47197
imp 2877 46620
imp 26861 46620
imp 4866 2897
all 47201
all 47202
imp 47203 4887
imp 47204 89
imp 47205 89
imp 1367 47206
imp 47207 89
imp 47208 89
all 47209
imp 47210 89
imp 47211 89
all 47212
imp 47213 89
* 1 378
= 47215 5712
imp 47216 89
imp 47214 47217
imp 47218 89
imp 47219 89
all 47220
imp 47221 89
= 2924 378
imp 47223 89
all 47224
imp 47225 89
imp 47226 89
imp 26870 47227
imp 2922 47228
imp 47229 89
imp 47222 47230
imp 47231 89
imp 47232 89
imp 47200 47233
imp 47234 89
imp 47235 89
imp 47199 47236
imp 47237 89
imp 2911 2511
imp 47239 89
imp 47240 89
all 47241
imp 47242 89
imp 2471 27366
imp 2922 47244
imp 47245 89
imp 47243 47246
imp 47247 89
imp 47248 89
imp 2478 47249
imp 47250 89
imp 47251 89
imp 2878 47252
imp 47253 89
imp 4067 46760
imp 31222 46760
imp 30562 4086
all 47257
all 47258
imp 47259 46778
imp 47260 89
imp 47261 89
imp 1367 47262
imp 47263 89
imp 47264 89
all 47265
imp 47266 89
imp 47267 89
all 47268
imp 47269 89
* 1 1001
= 47271 5270
imp 47272 89
imp 47270 47273
imp 47274 89
imp 47275 89
all 47276
imp 47277 89
= 4126 1001
imp 47279 89
all 47280
imp 47281 89
imp 47282 89
imp 31231 47283
imp 4124 47284
imp 47285 89
imp 47278 47286
imp 47287 89
imp 47288 89
imp 47256 47289
imp 47290 89
imp 47291 89
imp 47255 47292
imp 47293 89
= 6249 5
imp 47295 89
all 47296
imp 47297 89
imp 47298 1111
imp 6307 47299
spec 27790 720 27791
spec 47300 51 47301
mp 4124 6682 6682
intro 47303
intro 47304
mp 6247 6682 47305
intro 47306
dne 47307
mp 4124 47302 47308
mp 4067 47309 6682
mp 27784 27785 47310
intro 47311
dne 47312
intro 47313
mp 47255 6682 47314
= 0 5712
= 246 5270
imp 47317 89
all 47318
imp 47319 89
spec 6716 5712 6717
= 246 22397
imp 47322 89
all 47323
imp 47324 89
imp 259 47325
imp 7365 47326
spec 266 549 6682
spec 47327 542 47328
mp 7192 47329 20721
mp 5844 47330 16593
mp 47320 47321 47331
= 1 5270
refl 5712
law 47334
subst 47333 5712 0 6682 47335
mp 47316 47332 47336
intro 47337
mp 31222 47338 6682
intro 47339
dne 47340
intro 47341
mp 47256 6682 47342
= 27894 4873
imp 47344 89
all 47345
imp 47346 89
+ 4878 1001
= 17 47348
imp 47349 89
all 47350
imp 47351 89
imp 47352 89
imp 47347 47353
imp 47354 89
imp 47355 89
imp 47203 47356
imp 47357 89
imp 47358 89
imp 1367 47359
imp 47360 89
imp 47361 89
all 47362
imp 47363 89
imp 47364 89
all 47365
imp 47366 89
* 59 378
= 47368 5712
imp 47369 89
imp 47367 47370
imp 47371 89
spec 47276 59 6682
= 1785 30567
imp 47374 89
all 47375
imp 47376 89
+ 30572 1783
= 17 47378
imp 47379 89
all 47380
imp 47381 89
imp 47382 89
imp 47377 47383
imp 47384 89
imp 47385 89
imp 47259 47386
imp 47387 89
imp 47388 89
imp 1367 47389
imp 47390 89
imp 47391 89
all 47392
imp 47393 89
imp 47394 89
all 47395
imp 47396 89
imp 4113 47397
imp 27963 6271
all 47399
all 47400
s 38121
+ 47402 1
= 47403 27970
imp 47404 89
all 47405
imp 47406 89
+ 27975 38121
= 17 47408
imp 47409 89
all 47410
imp 47411 89
imp 47412 89
imp 47407 47413
imp 47414 89
imp 47415 89
imp 47401 47416
imp 47417 89
imp 47418 89
imp 1367 47419
imp 47420 89
imp 47421 89
all 47422
imp 47423 89
imp 47424 89
all 47425
imp 47426 89
imp 14691 47427
all 47428
imp 20156 7937
all 47430
all 47431
= 1785 20166
imp 47433 89
all 47434
imp 47435 89
+ 20171 1783
= 17 47437
imp 47438 89
all 47439
imp 47440 89
imp 47441 89
imp 47436 47442
imp 47443 89
imp 47444 89
imp 47432 47445
imp 47446 89
imp 47447 89
imp 1367 47448
imp 47449 89
imp 47450 89
all 47451
imp 47452 89
imp 47453 89
all 47454
imp 47455 89
imp 18711 47456
all 47457
all 47458
imp 23491 47459
spec 20294 394 20295
spec 47460 5 47461
mp 35056 47462 6682
spec 47429 142 47463
spec 47398 1 47464
mp 2911 47465 6682
mp 47367 6682 47466
* 69 1001
= 47468 1
* 3692 2005
* 2375 3692
= 47471 1
* 549 2005
* 720 3692
= 47474 2924
refl 47473
law 47476
subst 47475 2005 542 6682 47477
= 47471 28035
refl 47470
law 47480
subst 47479 3692 549 6682 47481
subst 47472 47473 5712 47478 47482
* 1 31078
= 1 47471
* 1 2380
* 5 47486
* 17 38142
= 47488 1
* 64 2380
spec 28040 2380 28042
* 59 2380
* 69 27860
* 1 27860
= 47493 47494
refl 47492
law 47496
subst 47495 59 64 28049 47497
= 1 47493
spec 84 2380 28059
subst 47499 47492 47487 47500 47497
subst 47489 47492 47490 47498 47501
subst 47489 47490 47484 47491 47502
* 127 2005
* 5 47504
* 142 3692
* 17 47506
= 47507 70
= 47506 1
= 38156 59
refl 47215
law 47511
subst 47510 378 2380 28379 47512
* 1719 17
* 3718 1
* 5 907
= 47515 47516
spec 85 127 28041
spec 47517 17 47518
* 268 17
= 38173 1719
refl 47520
law 47522
subst 47521 268 1719 38870 47523
= 1 38173
* 872 1
* 394 59
= 47526 47527
all 47528
spec 86 127 6682
spec 47529 1 47530
spec 31108 17 47531
subst 47525 47520 47504 47532 47523
subst 47509 47520 47514 47524 47533
subst 47509 47514 47215 47519 47534
subst 47509 47215 47486 47513 47535
refl 47505
law 47537
subst 47508 47504 47486 47536 47538
spec 38147 2005 38148
subst 47472 47505 47487 47539 47540
subst 47472 47487 47484 47503 47541
subst 47485 47470 47484 47542 47481
* 64 378
* 3855 1001
= 47545 28038
refl 47544
law 47547
subst 47546 378 2380 28379 47548
= 47468 47271
refl 47368
law 47551
subst 47550 59 64 28049 47552
subst 47469 47544 47490 47549 47553
subst 47469 47490 47484 47491 47554
subst 47469 47484 47470 47543 47555
subst 47469 47470 5712 47483 47556
mp 47369 47467 47557
intro 47558
mp 47372 47373 47559
intro 47560
mp 47278 6682 47561
= 4126 142
imp 47563 89
all 47564
imp 47565 89
imp 47566 89
imp 33683 89
= 6308 872
imp 47569 89
all 47570
imp 47571 89
imp 47572 89
imp 6313 47573
imp 47568 47574
imp 7894 47575
imp 7966 46904
imp 46830 47577
imp 9005 47578
all 47579
spec 2453 720 6682
spec 47580 127 47581
spec 47576 17 47582
mp 6248 47583 6682
= 5398 720
imp 47585 89
imp 23491 47586
imp 47587 89
imp 47588 89
all 47589
imp 47590 89
imp 4125 47567
imp 4124 47592
imp 47593 89
imp 47591 47594
imp 47595 89
imp 47596 89
imp 19052 47597
imp 47598 89
imp 47599 89
imp 23477 47600
imp 47601 89
imp 23570 7393
imp 47603 89
imp 47604 89
all 47605
imp 47606 89
imp 47607 31314
imp 47608 89
imp 47609 89
imp 19096 47610
imp 47611 89
imp 47612 89
imp 23556 47613
imp 47614 89
imp 47615 31313
imp 45948 31382
all 47617
imp 33032 33023
all 47619
all 47620
spec 2046 720 6682
spec 47621 549 47622
spec 47618 394 47623
spec 47616 127 47624
mp 47602 47625 6682
mp 4124 47626 47308
mp 4125 47627 6682
mp 47567 47584 47628
imp 4113 39434
imp 47630 89
imp 47631 89
all 47632
imp 47633 89
imp 2923 27416
imp 4124 47635
imp 47636 89
imp 47634 47637
imp 47638 89
imp 47639 89
imp 8196 47640
imp 47641 89
imp 47642 89
imp 4068 47643
imp 47644 89
imp 6298 4115
imp 47646 89
imp 47647 89
all 47648
imp 47649 89
imp 47650 31333
imp 47651 89
imp 47652 89
imp 19052 47653
imp 47654 89
imp 47655 89
imp 6254 47656
imp 47657 89
imp 47658 31332
imp 46127 46118
all 47660
spec 47621 542 47622
spec 47661 142 47662
spec 47659 17 47663
mp 47645 47664 6682
mp 4124 47665 47308
mp 2923 47666 6682
mp 27416 47629 47667
intro 47668
intro 47669
mp 47285 47562 47670
intro 47671
mp 47288 47343 47672
intro 47673
mp 47291 47315 47674
intro 47675
intro 47676
mp 2510 6682 6682
intro 47678
intro 47679
mp 47239 6682 47680
intro 47681
dne 47682
mp 2510 47677 47683
intro 47684
mp 2911 6682 6682
intro 47686
intro 47687
mp 47239 6682 47688
intro 47689
dne 47690
mp 2911 47685 47691
intro 47692
mp 47240 47693 6682
mp 47294 6682 47694
intro 47695
gen 47696
mp 47242 6682 47697
intro 47698
dne 47699
intro 47700
mp 47245 6682 6682
intro 47702
intro 47703
mp 47247 6682 47704
intro 47705
dne 47706
mp 47245 47701 47707
intro 47708
mp 47243 6682 6682
intro 47710
intro 47711
mp 47247 6682 47712
intro 47713
dne 47714
mp 47243 47709 47715
intro 47716
mp 47248 6682 6682
intro 47718
intro 47719
mp 47250 6682 47720
intro 47721
dne 47722
mp 47248 47717 47723
intro 47724
mp 2478 6682 6682
intro 47726
intro 47727
mp 47250 6682 47728
intro 47729
dne 47730
mp 2478 47725 47731
intro 47732
mp 47251 6682 6682
intro 47734
intro 47735
mp 47253 6682 47736
intro 47737
dne 47738
mp 47251 47733 47739
intro 47740
mp 2878 6682 6682
intro 47742
intro 47743
mp 47253 6682 47744
intro 47745
dne 47746
mp 2878 47741 47747
intro 47748
mp 47254 47749 6682
intro 47750
mp 2512 6682 47680
intro 47752
dne 47753
mp 2510 47751 47754
intro 47755
mp 2509 6682 6682
intro 47757
intro 47758
mp 2512 6682 47759
intro 47760
dne 47761
mp 2509 47756 47762
intro 47763
mp 2513 47764 6682
mp 47238 6682 47765
intro 47766
gen 47767
mp 2515 6682 47768
intro 47769
dne 47770
intro 47771
mp 2524 6682 6682
intro 47773
intro 47774
mp 2526 6682 47775
intro 47776
dne 47777
mp 2524 47772 47778
intro 47779
mp 2516 6682 6682
intro 47781
intro 47782
mp 2526 6682 47783
intro 47784
dne 47785
mp 2516 47780 47786
intro 47787
mp 2527 6682 6682
intro 47789
intro 47790
mp 2529 6682 47791
intro 47792
dne 47793
mp 2527 47788 47794
intro 47795
mp 2529 6682 47728
intro 47797
dne 47798
mp 2478 47796 47799
intro 47800
mp 2530 6682 6682
intro 47802
intro 47803
mp 2532 6682 47804
intro 47805
dne 47806
mp 2530 47801 47807
intro 47808
mp 2477 6682 6682
intro 47810
intro 47811
mp 2532 6682 47812
intro 47813
dne 47814
mp 2477 47809 47815
intro 47816
mp 2533 47817 6682
intro 47818
intro 47819
intro 47820
intro 47821
intro 47822
gen 47823
gen 47824
gen 47825
gen 47826
gen 47827
gen 47828
gen 47829
mp 2651 47198 47830
intro 47831
imp 276 845
imp 845 276
imp 47834 89
imp 47833 47835
imp 527 2419
all 47837
imp 398 1112
imp 298 47839
all 47840
= 59 161
imp 47842 89
all 47843
imp 47844 89
imp 47845 298
imp 298 47845
imp 47847 89
imp 47846 47848
imp 47849 89
imp 47841 47850
all 47851
spec 2445 5 6682
spec 47852 1 47853
spec 2443 17 47854
mp 4994 6682 6682
intro 47856
intro 47857
mp 4996 6682 47858
intro 47859
dne 47860
spec 4993 1 47861
mp 527 47862 6682
mp 1113 47863 6682
subst 527 1 127 47864 6682
mp 932 6682 47865
intro 47866
dne 47867
intro 47868
intro 47869
gen 47870
mp 47838 47855 47871
mp 47833 6682 6682
intro 47873
intro 47874
mp 47836 47872 47875
intro 47876
dne 47877
mp 276 47878 6682
mp 845 6682 47879
intro 47880
intro 47881
intro 47882
intro 47883
gen 47884
gen 47885
gen 47886
mp 2454 47832 47887
intro 47888
imp 2384 298
imp 298 2384
imp 47891 89
imp 47890 47892
= 59 27860
imp 47894 89
all 47895
imp 47896 89
imp 47897 446
imp 446 47897
imp 47899 89
imp 47898 47900
imp 47901 89
imp 47841 47902
imp 47845 527
imp 527 47845
imp 47905 89
imp 47904 47906
imp 47907 89
imp 2421 47908
all 47909
spec 2433 5 6682
spec 47910 17 47911
spec 47903 1 47912
mp 2437 47913 6682
mp 47890 6682 6682
intro 47915
intro 47916
mp 47893 47914 47917
intro 47918
dne 47919
subst 868 69 3855 22686 6682
mp 2384 47920 47921
intro 47922
mp 2438 6682 47923
= 70 163
imp 47925 89
all 47926
imp 47927 89
imp 2837 47928
spec 279 1 6682
spec 278 5 47930
spec 47929 17 47931
mp 298 47932 6682
subst 868 3855 69 39268 47933
intro 47934
mp 2439 47924 47935
intro 47936
intro 47937
gen 47938
gen 47939
gen 47940
mp 2446 47889 47941
intro 47942
= 59 163
imp 47944 89
all 47945
imp 47946 89
imp 446 2406
imp 298 47948
all 47949
imp 47950 89
imp 2402 47951
imp 47952 89
imp 47953 89
imp 97 47954
imp 47955 89
= 55 127
imp 47957 89
all 47958
imp 47959 89
imp 527 2406
imp 446 47961
all 47962
imp 47963 89
imp 47960 47964
imp 47965 89
imp 47966 89
imp 2402 47967
imp 47968 89
* 142 51
= 59 47970
imp 47971 89
all 47972
imp 47973 89
imp 39241 47974
imp 47845 47975
imp 47969 47976
= 55 142
imp 47978 89
all 47979
imp 47980 89
imp 398 2406
imp 527 47982
all 47983
imp 47984 89
imp 47981 47985
imp 47986 89
imp 47987 89
imp 47960 47988
imp 47989 89
= 59 22790
imp 47991 89
all 47992
imp 47993 89
imp 2379 47994
imp 2384 47995
imp 47990 47996
all 47997
imp 2360 527
imp 398 47999
all 48000
imp 48001 89
imp 2352 48002
imp 48003 89
imp 48004 89
imp 2356 48005
imp 48006 89
imp 2374 2384
imp 2379 48008
imp 48007 48009
all 48010
all 48011
spec 2391 1 6682
spec 2390 5 48013
spec 48012 51 48014
spec 47998 17 48015
spec 47977 1 48016
spec 2417 1 6682
spec 2416 5 48018
mp 2421 48019 6682
mp 47956 48017 48020
= 2005 70
spec 47945 17 6682
= 1 163
refl 70
law 48025
subst 48024 70 2005 40510 48026
mp 48022 48023 48027
intro 48028
mp 47947 48021 48029
mp 2425 48030 6682
subst 868 22790 17 22801 48031
intro 48032
mp 2426 6682 48033
= 70 905
imp 48035 89
all 48036
imp 48037 89
imp 2833 48038
spec 278 17 47930
spec 48039 5 48040
mp 446 48041 6682
intro 48042
mp 2427 48034 48043
intro 48044
intro 48045
gen 48046
gen 48047
gen 48048
mp 2434 47943 48049
intro 48050
mp 2402 6682 41722
mp 97 6682 39337
spec 2394 1 6682
spec 2393 51 48054
spec 47837 1 6682
mp 446 48056 6682
mp 298 48057 6682
mp 1112 48055 48058
intro 48059
intro 48060
gen 48061
mp 2409 48053 48062
intro 48063
mp 2412 48052 48064
intro 48065
intro 48066
gen 48067
gen 48068
mp 2418 48051 48069
intro 48070
spec 92 5 6682
subst 845 5 1 6682 48072
intro 48073
gen 48074
gen 48075
mp 2395 48071 48076
intro 48077
= 59 26900
imp 48079 89
all 48080
imp 48081 89
= 59 1488
imp 48083 89
all 48084
imp 48085 89
= 59 26903
imp 48087 89
all 48088
imp 48089 89
= 59 5493
imp 48091 89
all 48092
imp 48093 89
imp 48094 298
imp 48090 48095
all 48096
imp 48097 89
imp 48086 48098
imp 48099 89
imp 48100 89
imp 48082 48101
imp 48102 89
imp 48103 89
all 48104
* 394 720
= 59 48106
imp 48107 89
all 48108
imp 48109 89
imp 48110 816
all 48111
imp 48112 89
imp 298 48113
imp 48114 89
imp 48115 89
imp 48090 48116
imp 48117 89
imp 48118 89
all 48119
imp 48120 89
spec 1094 3718 6682
spec 48121 3692 48122
= 70 27860
imp 48124 89
all 48125
imp 48126 89
= 268 1488
imp 48128 89
all 48129
imp 48130 89
= 268 26900
imp 48132 89
all 48133
imp 48134 89
mp 48100 6682 6682
intro 48136
intro 48137
mp 48102 6682 48138
intro 48139
dne 48140
mp 48097 6682 6682
intro 48142
intro 48143
mp 48099 48141 48144
intro 48145
dne 48146
spec 48096 17 48147
= 2370 2370
spec 48133 394 6682
refl 2370
law 48151
mp 48149 48150 48152
intro 48153
mp 48135 48148 48154
= 2375 2375
spec 48129 142 6682
refl 2375
law 48158
mp 48156 48157 48159
intro 48160
mp 48131 48155 48161
= 268 38559
imp 48163 89
all 48164
imp 48165 89
= 70 38559
imp 48167 89
all 48168
imp 48169 89
imp 932 41736
spec 38697 5 38698
spec 48171 27860 48172
= 268 5493
imp 48174 89
all 48175
imp 48176 89
= 268 26903
imp 48178 89
all 48179
imp 48180 89
= 59 27090
imp 48182 89
all 48183
imp 48184 89
imp 48185 446
imp 48110 48186
= 70 5493
imp 48188 89
all 48189
imp 48190 89
all 48187
imp 48192 89
imp 48191 48193
= 70 26903
imp 48195 89
all 48196
imp 48197 89
imp 48194 89
imp 48199 89
imp 48198 48200
mp 48199 6682 6682
intro 48202
intro 48203
mp 48201 6682 48204
intro 48205
dne 48206
mp 48192 6682 6682
intro 48208
intro 48209
mp 48194 48207 48210
intro 48211
dne 48212
spec 48187 17 48213
mp 48181 48214 6682
mp 48177 48215 6682
mp 272 48173 48216
= 59 29268
imp 48218 89
all 48219
imp 48220 89
= 38130 872
imp 48222 89
all 48223
imp 48224 89
imp 868 48225
= 37954 19935
imp 48227 89
all 48228
imp 48229 89
imp 868 48230
all 48231
spec 2347 127 6682
spec 48232 1 48233
spec 48226 142 48234
mp 38213 6682 6682
intro 48236
intro 48237
mp 38215 6682 48238
intro 48239
dne 48240
mp 38210 6682 6682
intro 48242
intro 48243
mp 38212 48241 48244
intro 48245
dne 48246
spec 38209 1 48247
= 31106 26903
imp 48249 89
all 48250
imp 48251 89
imp 48225 868
imp 2270 48253
imp 48230 868
imp 2471 48255
all 48256
spec 1872 127 6682
spec 48257 1 48258
spec 48254 542 48259
mp 2013 48260 6682
subst 38869 268 5 6682 38872
mp 48198 6682 6682
intro 48263
intro 48264
mp 48201 6682 48265
intro 48266
dne 48267
subst 48110 5 268 48262 48268
mp 48252 48261 48269
mp 2863 48248 48270
= 31106 5493
imp 48272 89
all 48273
imp 48274 89
spec 48254 394 48259
mp 2013 48276 6682
mp 48191 6682 6682
intro 48278
intro 48279
mp 48194 48207 48280
intro 48281
dne 48282
subst 48185 5 268 48262 48283
mp 48275 48277 48284
mp 2360 48271 48285
mp 398 48235 48286
subst 48221 268 5 6682 48287
mp 48170 48217 48288
mp 48166 6682 48289
intro 48290
gen 48291
mp 844 48162 48292
intro 48293
dne 48294
mp 48127 6682 48295
intro 48296
gen 48297
mp 48105 48123 48298
intro 48299
dne 48300
mp 2384 6682 48301
intro 48302
= 1 2380
= 1719 0
spec 49 17 6682
subst 48305 0 5 29991 48306
refl 3855
law 48308
subst 48304 3855 0 48307 48309
spec 102 1 6682
subst 868 0 3855 48310 48311
mp 2384 6682 48312
intro 48313
mp 1135 48303 48314
intro 48315
dne 48316
intro 48317
intro 48318
intro 48319
gen 48320
gen 48321
gen 48322
gen 48323
gen 48324
mp 2392 48078 48325
intro 48326
* 1001 1
= 48328 161
imp 48329 89
all 48330
imp 48331 89
spec 48330 1 6682
* 1001 5
= 48334 1
* 142 163
= 48336 907
refl 31104
law 48338
subst 48337 70 5 6682 48339
= 1 48336
= 48336 1
subst 48337 70 2005 40510 48339
subst 48342 47504 47486 47536 48343
subst 48341 31104 47486 48344 48339
* 27860 5
= 48346 1
* 17 1719
* 127 3718
= 48349 1
* 2005 127
* 3692 1
* 5 268
= 48352 48353
spec 85 17 28041
spec 48354 127 48355
* 70 127
= 38134 5398
refl 48357
law 48359
subst 48358 70 2005 40510 48360
= 1 38134
spec 31109 1 31110
spec 28056 127 48363
subst 48362 48357 48348 48364 48360
subst 48350 48357 48351 48361 48365
subst 48350 48351 47486 48356 48366
* 127 905
= 48368 268
refl 31082
law 48370
subst 48369 268 1719 38870 48371
spec 31125 1 31126
subst 48347 31082 48348 48372 48373
subst 48347 48348 47486 48367 48374
= 48334 64
refl 1864
law 48377
subst 48376 378 2380 28379 48378
subst 48335 31081 47486 48375 48379
subst 48335 47486 31104 48345 48380
subst 48335 31104 163 48340 48381
mp 1865 48333 48382
intro 48383
mp 48332 6682 48384
intro 48385
gen 48386
mp 867 6682 48387
intro 48388
dne 48389
intro 48390
gen 48391
gen 48392
gen 48393
mp 2348 48327 48394
intro 48395
imp 2549 2511
imp 48397 89
imp 48398 89
all 48399
imp 48400 89
imp 48401 2525
imp 48402 89
imp 48403 89
imp 2674 48404
imp 48405 89
imp 48406 89
imp 2534 48407
imp 48408 89
imp 5631 2676
imp 48410 89
imp 48411 89
all 48412
imp 48413 89
imp 48414 2684
imp 48415 89
imp 48416 89
imp 19492 48417
imp 48418 89
imp 48419 89
imp 5617 48420
imp 48421 89
= 17 142
imp 48422 48423
imp 48409 48424
imp 26994 39428
imp 46712 48426
all 48427
all 48428
spec 46513 5 46537
spec 48429 1 48430
spec 39458 127 48431
spec 48425 17 48432
mp 2326 48433 6682
mp 2287 48434 6682
mp 44422 6682 48435
intro 48436
gen 48437
mp 2336 6682 48438
intro 48439
dne 48440
intro 48441
gen 48442
intro 48443
gen 48444
gen 48445
gen 48446
gen 48447
mp 2344 48396 48448
intro 48449
imp 4247 9473
imp 8976 48451
spec 229 127 6682
spec 48452 5 48453
imp 2258 2360
all 48455
imp 48456 1956
imp 1956 48456
imp 48458 89
imp 48457 48459
imp 2303 2304
all 48461
imp 2549 2675
all 48463
imp 5631 2863
all 48465
= 1971 127
imp 48467 89
all 48468
imp 48469 89
imp 48466 48470
imp 48470 48466
imp 48472 89
imp 48471 48473
imp 48474 89
imp 2559 48475
imp 48464 48476
imp 2471 48477
imp 2458 48478
all 35257
imp 28101 2462
all 48481
imp 48482 6054
imp 6054 48482
imp 48484 89
imp 48483 48485
imp 48486 89
imp 2929 48487
imp 48480 48488
imp 2923 48489
imp 2922 48490
all 48491
all 35282
imp 20234 527
all 48494
= 2472 17
imp 48496 89
all 48497
imp 48498 89
imp 48495 48499
imp 48499 48495
imp 48501 89
imp 48500 48502
imp 48503 89
imp 4131 48504
imp 48493 48505
imp 1589 48506
imp 4124 48507
all 48508
all 48509
imp 7854 1578
all 48511
imp 6407 527
all 48513
imp 48514 1956
imp 1956 48514
imp 48516 89
imp 48515 48517
imp 48518 89
imp 6313 48519
imp 48512 48520
imp 1589 48521
imp 6307 48522
all 48523
all 48524
all 48525
spec 1969 394 6682
spec 48526 127 48527
spec 48510 142 48528
spec 48492 5 48529
spec 48479 1 48530
mp 2269 48531 34591
mp 2270 48532 6682
imp 2692 48464
imp 26938 48480
all 48535
imp 32694 48493
all 48537
all 48538
spec 2041 394 6682
spec 48539 142 48540
spec 48536 5 48541
spec 48534 1 48542
mp 2326 48543 6682
mp 48462 48533 48544
imp 2692 2683
imp 26938 2931
all 48547
imp 32694 32685
all 48549
all 48550
spec 2046 394 6682
spec 48551 142 48552
spec 48548 5 48553
spec 48546 1 48554
mp 2326 48555 6682
mp 2269 48556 34591
mp 2270 48557 6682
mp 2315 48545 48558
mp 48457 6682 6682
intro 48560
intro 48561
mp 48460 48559 48562
intro 48563
dne 48564
imp 48422 48466
imp 2992 2462
all 48567
imp 26938 48568
all 48569
imp 7755 527
all 48571
imp 32694 48572
all 48573
all 48574
spec 2182 394 6682
spec 48575 142 48576
spec 48570 127 48577
spec 48566 17 48578
mp 2287 48579 6682
mp 48456 48565 48580
mp 1956 48454 48581
imp 2303 2360
all 48583
imp 48584 6619
imp 6619 48584
imp 48586 89
imp 48585 48587
imp 2258 2259
all 48589
all 35231
imp 2549 2863
all 48592
imp 48593 6722
imp 6722 48593
imp 48595 89
imp 48594 48596
imp 48597 89
imp 2559 48598
imp 48591 48599
imp 2471 48600
imp 2458 48601
imp 45929 1956
imp 1956 45929
imp 48604 89
imp 48603 48605
imp 48606 89
imp 2929 48607
imp 48480 48608
imp 2923 48609
imp 2922 48610
all 48611
imp 4113 527
all 48613
imp 48614 21288
imp 21288 48614
imp 48616 89
imp 48615 48617
imp 48618 89
imp 4131 48619
imp 48493 48620
imp 1589 48621
imp 4124 48622
all 48623
all 48624
spec 48526 5 48527
spec 48625 142 48626
spec 48612 127 48627
spec 48602 17 48628
mp 2269 48629 34591
mp 2270 48630 6682
imp 48422 48591
spec 48536 127 48541
spec 48632 17 48633
mp 2287 48634 6682
mp 48590 48631 48635
imp 48422 2683
spec 48548 127 48553
spec 48637 17 48638
mp 2287 48639 6682
mp 2269 48640 34591
mp 2270 48641 6682
mp 2276 48636 48642
mp 48585 6682 6682
intro 48644
intro 48645
mp 48588 48643 48646
intro 48647
dne 48648
imp 2692 48593
spec 48570 5 48577
spec 48650 1 48651
mp 2326 48652 6682
mp 48584 48649 48653
mp 6619 48582 48654
mp 1016 6682 48655
intro 48656
imp 2303 2192
imp 48658 89
imp 48659 89
all 48660
imp 48661 89
imp 48662 35327
imp 48663 89
imp 48664 89
imp 2190 48665
imp 48666 89
imp 48667 89
imp 2288 48668
imp 48669 89
imp 8835 776
imp 8857 796
all 48672
spec 2213 394 6682
spec 48673 5 48674
spec 48671 1 48675
imp 2549 35356
imp 48677 89
imp 48678 89
all 48679
imp 48680 89
imp 207 2522
imp 2458 48682
imp 48683 89
imp 48681 48684
imp 48685 89
imp 48686 89
imp 20893 48687
imp 48688 89
imp 48689 89
imp 2534 48690
imp 48691 89
subst 48692 142 0 6682 6682
mp 48670 48676 48693
subst 797 5 0 48694 8006
imp 48305 89
imp 2258 48696
imp 48697 89
imp 48698 89
all 48699
imp 48700 89
imp 2198 2276
imp 2269 48702
imp 48703 89
imp 48701 48704
imp 48705 89
imp 48706 89
imp 20529 48707
imp 48708 89
imp 48709 89
imp 2225 48710
imp 48711 89
imp 2189 2226
imp 5631 2192
imp 48714 89
imp 48715 89
all 48716
imp 48717 89
imp 48718 8827
imp 48719 89
imp 48720 89
imp 48713 48721
imp 48722 89
imp 48723 89
imp 5617 48724
imp 48725 89
imp 48726 2226
spec 48673 127 48674
spec 48727 17 48728
= 5398 5
imp 48730 89
imp 5631 48731
imp 48732 89
imp 48733 89
all 48734
imp 48735 89
imp 207 27769
imp 2458 48737
imp 48738 89
imp 48736 48739
imp 48740 89
imp 48741 89
imp 20575 48742
imp 48743 89
imp 48744 89
imp 5617 48745
imp 48746 89
subst 48747 142 0 6682 6682
mp 48712 48729 48748
subst 9473 0 5 48695 48749
mp 1016 6682 48750
intro 48751
mp 2270 48657 48752
intro 48753
dne 48754
mp 1016 6682 48755
intro 48756
imp 2692 2534
imp 26938 2978
all 48759
imp 32694 7741
all 48761
all 48762
spec 2218 394 6682
spec 48763 142 48764
spec 48760 5 48765
spec 48758 1 48766
mp 2326 48767 6682
mp 2224 48768 6682
subst 797 5 0 48769 8006
imp 48422 5617
spec 48760 127 48765
spec 48771 17 48772
mp 2287 48773 6682
mp 2224 48774 6682
subst 9473 0 5 48770 48775
mp 1016 6682 48776
intro 48777
mp 34586 48757 48778
intro 48779
dne 48780
intro 48781
intro 48782
gen 48783
gen 48784
gen 48785
gen 48786
gen 48787
gen 48788
mp 2334 48450 48789
intro 48790
mp 1526 6682 6682
intro 48792
mp 1596 6682 6682
intro 48794
intro 48795
mp 1598 6682 48796
intro 48797
dne 48798
mp 1596 48793 48799
intro 48800
mp 1584 6682 6682
intro 48802
intro 48803
mp 1598 6682 48804
intro 48805
dne 48806
mp 1584 48801 48807
intro 48808
mp 1599 6682 6682
intro 48810
intro 48811
mp 1601 6682 48812
intro 48813
dne 48814
mp 1599 48809 48815
intro 48816
mp 1601 6682 39116
intro 48818
dne 48819
mp 965 48817 48820
intro 48821
mp 1602 6682 6682
intro 48823
intro 48824
mp 1604 6682 48825
intro 48826
dne 48827
mp 1602 48822 48828
intro 48829
mp 1527 6682 6682
intro 48831
intro 48832
mp 1604 6682 48833
intro 48834
dne 48835
mp 1527 48830 48836
intro 48837
mp 1605 48838 6682
intro 48839
intro 48840
gen 48841
gen 48842
gen 48843
gen 48844
mp 2219 48791 48845
intro 48846
mp 2189 6682 16589
intro 48848
mp 2201 6682 6682
intro 48850
intro 48851
mp 2203 6682 48852
intro 48853
dne 48854
mp 2201 48849 48855
intro 48856
mp 2197 6682 6682
intro 48858
intro 48859
mp 2203 6682 48860
intro 48861
dne 48862
mp 2197 48857 48863
intro 48864
mp 2204 6682 6682
intro 48866
intro 48867
mp 2206 6682 48868
intro 48869
dne 48870
mp 2204 48865 48871
intro 48872
mp 2190 6682 6682
intro 48874
intro 48875
mp 2206 6682 48876
intro 48877
dne 48878
mp 2190 48873 48879
intro 48880
mp 2207 6682 6682
intro 48882
intro 48883
mp 2209 6682 48884
intro 48885
dne 48886
mp 2207 48881 48887
intro 48888
mp 2188 6682 6682
intro 48890
intro 48891
mp 2209 6682 48892
intro 48893
dne 48894
mp 2188 48889 48895
intro 48896
mp 2210 48897 6682
intro 48898
gen 48899
gen 48900
gen 48901
mp 2214 48847 48902
intro 48903
spec 525 5 6682
imp 2004 2006
imp 2287 48906
imp 5631 2511
imp 48908 89
imp 48909 89
all 48910
imp 48911 89
imp 48912 2525
imp 48913 89
imp 48914 89
imp 19492 48915
imp 48916 89
imp 48917 89
imp 5617 48918
imp 48919 89
imp 2258 2304
imp 48920 48921
all 48922
imp 2710 2675
imp 27377 48924
all 48925
all 48926
imp 4194 2007
imp 48928 89
imp 48929 89
all 48930
imp 48931 89
imp 2013 35245
imp 4124 48933
imp 48934 89
imp 48932 48935
imp 48936 89
imp 48937 89
imp 1977 48938
imp 48939 89
imp 48940 89
imp 4180 48941
imp 48942 89
imp 2992 1578
imp 48943 48944
all 48945
all 48946
all 48947
spec 2035 142 6682
spec 48948 127 48949
spec 48927 17 48950
spec 48923 5 48951
spec 48907 1 48952
mp 2029 48953 6682
mp 1577 48954 6682
mp 1578 48905 48955
intro 48956
intro 48957
gen 48958
intro 48959
gen 48960
gen 48961
gen 48962
gen 48963
mp 2183 48904 48964
intro 48965
imp 2145 1634
all 48967
all 48968
imp 48969 2164
imp 48970 89
imp 48971 89
imp 1367 48972
imp 48973 89
imp 48974 89
all 48975
imp 48976 89
imp 48977 89
all 48978
imp 48979 89
= 27862 2150
imp 48981 89
all 48982
imp 48983 89
+ 2155 27860
= 17 48985
imp 48986 89
all 48987
imp 48988 89
imp 48989 89
imp 48984 48990
imp 48991 89
imp 48992 89
imp 48969 48993
imp 48994 89
imp 48995 89
imp 1367 48996
imp 48997 89
imp 48998 89
all 48999
imp 49000 89
imp 49001 89
all 49002
imp 49003 89
imp 1661 49004
spec 1521 1 6682
spec 1520 0 49006
spec 49005 51 49007
spec 1406 1 6682
mp 1406 49008 49009
subst 48980 55 1 40442 49010
gen 49011
mp 2176 48966 49012
intro 49013
imp 1577 298
all 49015
imp 44535 136
all 49017
imp 49016 49018
imp 49018 49016
imp 49020 89
imp 49019 49021
imp 49022 89
imp 207 49023
imp 1588 49024
imp 1908 298
all 49026
imp 30214 136
all 49028
imp 49027 49029
imp 49029 49027
imp 49031 89
imp 49030 49032
imp 49033 89
imp 207 49034
imp 1877 49035
all 49036
spec 2084 17 6682
spec 49037 1 49038
spec 49025 5 49039
mp 2051 6682 6682
intro 49041
intro 49042
mp 2090 6682 49043
intro 49044
dne 49045
mp 2051 49040 49046
mp 1135 49047 6682
intro 49048
intro 49049
gen 49050
gen 49051
gen 49052
mp 2141 49014 49053
intro 49054
imp 2783 2109
all 49056
imp 5090 398
all 49058
imp 49059 48470
imp 48470 49059
imp 49061 89
imp 49060 49062
imp 49063 89
imp 2315 49064
imp 49057 49065
imp 2013 49066
imp 2269 49067
imp 2710 2304
all 49069
imp 29566 2360
all 49071
imp 49072 6054
imp 6054 49072
imp 49074 89
imp 49073 49075
imp 49076 89
imp 2559 49077
imp 49070 49078
imp 2270 49079
imp 2458 49080
all 49081
all 48944
imp 44912 527
all 49084
imp 49085 48499
imp 48499 49085
imp 49087 89
imp 49086 49088
imp 49089 89
imp 2929 49090
imp 49083 49091
imp 1589 49092
imp 2922 49093
all 49094
all 49095
imp 4160 527
all 49097
imp 49098 1956
imp 1956 49098
imp 49100 89
imp 49099 49101
imp 49102 89
imp 4131 49103
imp 48493 49104
imp 1589 49105
imp 4124 49106
all 49107
all 49108
all 49109
spec 1969 142 6682
spec 49110 127 49111
spec 49096 17 49112
spec 49082 5 49113
spec 49068 1 49114
mp 1877 49115 6682
mp 1589 49116 6682
imp 2783 2110
imp 49118 89
imp 49119 89
all 49120
imp 49121 89
imp 49122 2807
imp 49123 89
imp 49124 89
imp 1977 49125
imp 49126 89
imp 49127 89
imp 2769 49128
imp 49129 89
imp 49130 49057
imp 2723 49070
all 49132
imp 35416 49083
all 49134
all 49135
spec 2041 142 6682
spec 49136 17 49137
spec 49133 5 49138
spec 49131 1 49139
mp 2070 49140 6682
mp 1910 49117 49141
imp 49130 2806
imp 2723 2561
all 49144
imp 35416 35407
all 49146
all 49147
spec 2046 142 6682
spec 49148 17 49149
spec 49145 5 49150
spec 49143 1 49151
mp 2070 49152 6682
mp 1877 49153 6682
mp 1589 49154 6682
mp 1915 49142 49155
mp 1957 6682 6682
intro 49157
intro 49158
mp 1960 49156 49159
intro 49160
dne 49161
mp 1952 49162 6682
mp 1956 6682 49163
intro 49164
gen 49165
mp 2072 6682 49166
intro 49167
dne 49168
intro 49169
gen 49170
intro 49171
mp 2076 6682 49172
spec 44538 1 44539
imp 3039 446
all 49175
mp 1958 6682 6682
intro 49177
intro 49178
mp 1960 49156 49179
intro 49180
dne 49181
imp 49130 89
all 49183
imp 49184 89
imp 2726 8976
spec 49186 5 6682
spec 49183 1 6682
mp 2070 49188 6682
intro 49189
mp 49185 49187 49190
mp 1956 49182 49191
mp 1952 6682 49192
intro 49193
gen 49194
mp 2072 6682 49195
intro 49196
dne 49197
mp 49176 6682 49198
intro 49199
gen 49200
mp 44492 49174 49201
intro 49202
dne 49203
intro 49204
mp 2077 49173 49205
intro 49206
intro 49207
intro 49208
gen 49209
gen 49210
gen 49211
mp 2085 49055 49212
intro 49213
mp 1588 6682 6682
mp 1589 49215 6682
intro 49216
mp 1596 49217 48799
intro 49218
mp 1584 49219 48807
intro 49220
mp 1599 49221 48815
intro 49222
mp 965 49223 48820
intro 49224
mp 1602 49225 48828
intro 49226
mp 1527 49227 48836
intro 49228
mp 1605 49229 6682
intro 49230
intro 49231
intro 49232
gen 49233
gen 49234
gen 49235
gen 49236
mp 2047 49214 49237
intro 49238
intro 48955
gen 49240
intro 49241
gen 49242
gen 49243
gen 49244
gen 49245
mp 2042 49239 49246
intro 49247
= 3855 142
imp 1980 1844
imp 49250 89
imp 49251 89
imp 1367 49252
imp 49253 89
imp 49254 89
all 49255
imp 49256 89
imp 49257 89
all 49258
imp 49259 89
imp 2247 4850
imp 49261 89
imp 49262 89
imp 1367 49263
imp 49264 89
imp 49265 89
all 49266
imp 49267 89
imp 49268 89
all 49269
imp 49270 89
imp 2258 119
imp 49271 49272
imp 5620 3427
imp 49274 89
imp 49275 89
imp 1367 49276
imp 49277 89
imp 49278 89
all 49279
imp 49280 89
imp 49281 89
all 49282
imp 49283 89
imp 5631 119
imp 49284 49285
all 49286
spec 44717 127 44718
spec 49287 1 49288
spec 49273 5 49289
mp 2004 49290 6682
mp 49260 49291 6682
subst 2259 1 5 49292 6682
intro 49293
mp 2006 6682 6682
intro 49295
intro 49296
mp 2008 6682 49297
intro 49298
dne 49299
mp 2006 49294 49300
intro 49301
mp 2008 6682 35122
intro 49303
dne 49304
mp 2004 49302 49305
intro 49306
mp 2009 49307 6682
mp 49249 6682 49308
intro 49309
gen 49310
mp 2011 6682 49311
intro 49312
dne 49313
intro 49314
mp 2020 6682 6682
intro 49316
intro 49317
mp 2022 6682 49318
intro 49319
dne 49320
mp 2020 49315 49321
intro 49322
mp 2012 6682 6682
intro 49324
intro 49325
mp 2022 6682 49326
intro 49327
dne 49328
mp 2012 49323 49329
intro 49330
mp 2023 6682 6682
intro 49332
intro 49333
mp 2025 6682 49334
intro 49335
dne 49336
mp 2023 49331 49337
intro 49338
mp 1977 6682 6682
intro 49340
intro 49341
mp 2025 6682 49342
intro 49343
dne 49344
mp 1977 49339 49345
intro 49346
mp 2026 6682 6682
intro 49348
intro 49349
mp 2028 6682 49350
intro 49351
dne 49352
mp 2026 49347 49353
intro 49354
mp 1976 6682 6682
intro 49356
intro 49357
mp 2028 6682 49358
intro 49359
dne 49360
mp 1976 49355 49361
intro 49362
mp 2029 49363 6682
intro 49364
intro 49365
gen 49366
gen 49367
gen 49368
gen 49369
gen 49370
mp 2036 49248 49371
intro 49372
imp 5090 89
all 49374
imp 8508 89
all 49376
imp 49377 89
spec 1617 394 6682
spec 49378 142 49379
= 38433 394
imp 49381 89
all 49382
imp 49383 89
= 38433 2380
imp 49385 89
all 49386
imp 49387 89
= 38357 163
imp 49389 89
all 49390
imp 49391 89
imp 49392 2928
imp 1589 49393
* 161 1
= 49395 905
imp 49396 89
all 49397
imp 49398 89
imp 49399 868
imp 2013 49400
all 49401
spec 1872 5 6682
spec 49402 542 49403
spec 49394 17 49404
subst 48304 3855 142 6682 48309
subst 24319 3855 0 48307 49406
mp 2226 6682 49407
intro 49408
mp 1135 49405 49409
= 38357 5
imp 49411 89
all 49412
imp 49413 89
subst 49414 142 3855 49406 6682
mp 49388 49410 49415
mp 35203 6682 49416
intro 49417
= 38433 5
imp 49419 89
all 49420
imp 49421 89
= 38357 17
imp 49423 89
all 49424
imp 49425 89
imp 868 49414
imp 49426 49427
* 35577 1
= 49429 17
imp 49430 89
all 49431
imp 49432 89
= 49429 5
imp 49434 89
all 49435
imp 49436 89
imp 868 49437
imp 49433 49438
all 49439
spec 1159 1619 6682
spec 49440 1 49441
spec 49428 142 49442
imp 24011 2244
all 49444
all 49445
= 35579 24017
imp 49447 89
all 49448
imp 49449 89
+ 24022 35577
= 17 49451
imp 49452 89
all 49453
imp 49454 89
imp 49455 89
imp 49450 49456
imp 49457 89
imp 49458 89
imp 49446 49459
imp 49460 89
imp 49461 89
imp 1367 49462
imp 49463 89
imp 49464 89
all 49465
imp 49466 89
imp 49467 89
all 49468
imp 49469 89
= 592 542
imp 49471 89
all 49472
imp 49473 89
imp 35573 2495
all 49475
all 49476
s 36445
+ 49478 1
= 49479 35581
imp 49480 89
all 49481
imp 49482 89
+ 35586 36445
= 17 49484
imp 49485 89
all 49486
imp 49487 89
imp 49488 89
imp 49483 49489
imp 49490 89
imp 49491 89
imp 49477 49492
imp 49493 89
imp 49494 89
imp 1367 49495
imp 49496 89
imp 49497 89
all 49498
imp 49499 89
imp 49500 89
all 49501
imp 49502 89
imp 29566 49414
imp 49503 49504
imp 28657 49505
= 6124 720
imp 49507 89
all 49508
imp 49509 89
imp 5126 2897
all 49511
all 49512
imp 49513 35626
imp 49514 89
imp 49515 89
imp 1367 49516
imp 49517 89
imp 49518 89
all 49519
imp 49520 89
imp 49521 89
all 49522
imp 49523 89
imp 44912 868
imp 49524 49525
imp 49510 49526
all 49527
imp 24504 4086
all 49529
all 49530
imp 49531 35658
imp 49532 89
imp 49533 89
imp 1367 49534
imp 49535 89
imp 49536 89
all 49537
imp 49538 89
imp 49539 89
all 49540
imp 49541 89
imp 7755 868
imp 49542 49543
imp 22938 49544
all 49545
all 49546
imp 8657 1844
imp 49548 89
imp 49549 89
imp 1367 49550
imp 49551 89
imp 49552 89
all 49553
imp 49554 89
imp 49555 89
all 49556
imp 49557 89
imp 7854 868
imp 49558 49559
imp 147 49560
all 49561
all 49562
all 49563
spec 1862 542 6682
spec 49564 313 49565
spec 49547 394 49566
spec 49528 1619 49567
spec 49506 1 49568
= 2220 142
imp 49570 89
all 49571
imp 49572 89
imp 49573 89
spec 34588 127 34589
mp 49574 49575 6682
mp 49474 49569 49576
imp 2772 1844
imp 49578 89
imp 49579 89
imp 1367 49580
imp 49581 89
imp 49582 89
all 49583
imp 49584 89
imp 49585 89
all 49586
imp 49587 89
= 35714 35581
imp 49589 89
all 49590
imp 49591 89
+ 35586 35712
= 17 49593
imp 49594 89
all 49595
imp 49596 89
imp 49597 89
imp 49592 49598
imp 49599 89
imp 49600 89
imp 49477 49601
imp 49602 89
imp 49603 89
imp 1367 49604
imp 49605 89
imp 49606 89
all 49607
imp 49608 89
imp 49609 89
all 49610
imp 49611 89
imp 2509 49612
imp 1484 2897
all 49614
all 49615
* 127 2228
s 49617
+ 49618 1
= 49619 1493
imp 49620 89
all 49621
imp 49622 89
+ 1498 49617
= 17 49624
imp 49625 89
all 49626
imp 49627 89
imp 49628 89
imp 49623 49629
imp 49630 89
imp 49631 89
imp 49616 49632
imp 49633 89
imp 49634 89
imp 1367 49635
imp 49636 89
imp 49637 89
all 49638
imp 49639 89
imp 49640 89
all 49641
imp 49642 89
imp 6449 49643
all 49644
spec 1521 542 6682
spec 49645 127 49646
spec 49613 5 49647
mp 49588 49648 6682
mp 49470 49577 49649
mp 5090 49650 6682
mp 49422 49443 49651
spec 49071 1 6682
mp 5090 49653 6682
mp 398 49652 49654
mp 49384 49418 49655
intro 49656
imp 2509 2259
spec 49658 5 6682
mp 49588 49659 6682
mp 49249 49657 49660
mp 89 6682 49661
intro 49662
gen 49663
mp 49375 49380 49664
intro 49665
dne 49666
mp 89 6682 49667
intro 49668
gen 49669
mp 34554 34559 49670
intro 49671
dne 49672
intro 49673
dne 49674
intro 49675
mp 1957 6682 49676
imp 2783 89
all 49678
spec 49378 17 49379
= 70 394
imp 49681 89
all 49682
imp 49683 89
imp 868 1593
imp 3494 49685
all 49686
spec 1159 5 6682
spec 49687 1 49688
spec 1157 142 49689
= 2472 394
imp 49691 89
all 49692
imp 49693 89
imp 29555 3392
imp 49695 89
imp 49696 89
imp 1367 49697
imp 49698 89
imp 49699 89
all 49700
imp 49701 89
imp 49702 89
all 49703
imp 49704 89
imp 2509 845
imp 49705 49706
imp 49694 49707
= 2873 542
imp 49709 89
all 49710
imp 49711 89
imp 44901 6529
imp 49713 89
imp 49714 89
imp 1367 49715
imp 49716 89
imp 49717 89
all 49718
imp 49719 89
imp 49720 89
all 49721
imp 49722 89
imp 19506 868
imp 49723 49724
imp 49712 49725
all 49726
imp 4749 4086
all 49728
all 49729
imp 49730 4769
imp 49731 89
imp 49732 89
imp 1367 49733
imp 49734 89
imp 49735 89
all 49736
imp 49737 89
imp 49738 89
all 49739
imp 49740 89
imp 49741 49543
imp 15498 49742
all 49743
all 49744
spec 49564 394 49565
spec 49745 127 49746
spec 49727 5 49747
spec 49708 1 49748
mp 49573 49749 6682
mp 35804 49750 6682
mp 2783 49751 6682
mp 868 49690 49752
spec 396 17 6682
spec 49658 1 6682
mp 2783 49755 6682
mp 2006 49754 49756
intro 49757
mp 398 49753 49758
mp 49684 6682 49759
intro 49760
gen 49761
mp 49679 49680 49762
intro 49763
dne 49764
intro 49765
gen 49766
intro 49767
mp 1958 49677 49768
intro 49769
intro 49770
intro 49771
intro 49772
intro 49773
gen 49774
gen 49775
gen 49776
gen 49777
gen 49778
mp 1970 49373 49779
intro 49780
spec 270 1 6682
= 142 208
imp 49783 89
all 49784
spec 213 127 6682
mp 2013 49786 6682
* 163 208
= 49788 235
* 161 208
= 49790 37942
= 161 127
imp 49791 49792
* 1783 208
= 49794 236
= 1783 5
imp 49795 49796
all 49797
spec 244 163 6682
spec 49798 17 49799
spec 49793 1 49800
= 49395 268
* 2574 17
= 49803 1
spec 38159 17 38160
subst 49804 161 2375 49805 6682
= 1 49803
* 38559 17
= 49808 1
* 142 2370
= 49810 1
* 142 70
= 49395 49812
spec 47529 5 47530
spec 49813 142 49814
subst 38143 38134 48349 49815 38139
subst 49811 38134 38144 38150 49816
subst 49811 38144 38142 38149 49817
* 142 22507
= 49819 907
refl 48368
law 49821
subst 49820 905 3718 38172 49822
* 38559 1
* 142 874
= 49824 49825
spec 47529 142 47530
spec 49826 5 49827
subst 49809 48368 48349 49823 49828
subst 49809 48349 38142 49818 49829
= 49803 2005
refl 48334
law 49832
subst 49831 1001 27860 38161 49833
subst 49804 48346 38142 49830 49834
subst 49807 48334 38142 49835 49833
subst 38136 38142 48334 49836 38151
subst 38136 48334 2375 49806 49837
subst 49802 142 208 6682 49838
mp 49789 49801 49839
mp 38734 6682 49840
intro 49841
gen 49842
mp 49785 49787 49843
intro 49844
dne 49845
mp 865 49782 49846
intro 49847
mp 272 6682 49848
intro 49849
gen 49850
mp 1867 6682 49851
intro 49852
dne 49853
intro 49854
intro 49855
gen 49856
gen 49857
gen 49858
mp 1873 49781 49859
intro 49860
spec 49378 1 49379
imp 2247 12297
imp 49863 89
imp 49864 89
imp 1367 49865
imp 49866 89
imp 49867 89
all 49868
imp 49869 89
imp 49870 89
all 49871
imp 49872 89
= 47403 1925
imp 49874 89
all 49875
imp 49876 89
+ 1930 38121
= 17 49878
imp 49879 89
all 49880
imp 49881 89
imp 49882 89
imp 49877 49883
imp 49884 89
imp 49885 89
imp 2247 49886
imp 49887 89
imp 49888 89
imp 1367 49889
imp 49890 89
imp 49891 89
all 49892
imp 49893 89
imp 49894 89
all 49895
imp 49896 89
s 36632
+ 49898 1
= 49899 3413
imp 49900 89
all 49901
imp 49902 89
+ 3418 36632
= 17 49904
imp 49905 89
all 49906
imp 49907 89
imp 49908 89
imp 49903 49909
imp 49910 89
imp 49911 89
imp 5620 49912
imp 49913 89
imp 49914 89
imp 1367 49915
imp 49916 89
imp 49917 89
all 49918
imp 49919 89
imp 49920 89
all 49921
imp 49922 89
imp 5631 41665
imp 49923 49924
imp 20196 6742
imp 49926 89
imp 49927 89
imp 1367 49928
imp 49929 89
imp 49930 89
all 49931
imp 49932 89
imp 49933 89
all 49934
imp 49935 89
imp 28101 119
imp 49936 49937
all 49938
imp 7744 1743
imp 49940 89
imp 49941 89
imp 1367 49942
imp 49943 89
imp 49944 89
all 49945
imp 49946 89
imp 49947 89
all 49948
imp 49949 89
imp 7755 119
imp 49950 49951
all 49952
all 49953
spec 1759 542 6682
spec 49954 142 49955
spec 49939 268 49956
spec 49925 17 49957
imp 541 2495
all 49959
all 49960
= 49899 12351
imp 49962 89
all 49963
imp 49964 89
+ 12356 36632
= 17 49966
imp 49967 89
all 49968
imp 49969 89
imp 49970 89
imp 49965 49971
imp 49972 89
imp 49973 89
imp 49961 49974
imp 49975 89
imp 49976 89
imp 1367 49977
imp 49978 89
imp 49979 89
all 49980
imp 49981 89
imp 49982 89
all 49983
imp 49984 89
= 184 12332
imp 49986 89
all 49987
imp 49988 89
imp 49989 2495
all 49990
all 49991
s 5856
+ 49993 1
s 40942
* 49995 5
s 49996
= 49994 49997
imp 49998 89
all 49999
imp 50000 89
* 1 49997
+ 50002 5856
= 17 50003
imp 50004 89
all 50005
imp 50006 89
imp 50007 89
imp 50001 50008
imp 50009 89
imp 50010 89
imp 49992 50011
imp 50012 89
imp 50013 89
imp 1367 50014
imp 50015 89
imp 50016 89
all 50017
imp 50018 89
imp 50019 89
all 50020
imp 50021 89
imp 2710 50022
imp 27963 2897
all 50024
all 50025
= 19951 27970
imp 50027 89
all 50028
imp 50029 89
+ 27975 19949
= 17 50031
imp 50032 89
all 50033
imp 50034 89
imp 50035 89
imp 50030 50036
imp 50037 89
imp 50038 89
imp 50026 50039
imp 50040 89
imp 50041 89
imp 1367 50042
imp 50043 89
imp 50044 89
all 50045
imp 50046 89
imp 50047 89
all 50048
imp 50049 89
imp 6449 50050
all 50051
= 6124 3413
imp 50053 89
all 50054
imp 50055 89
+ 3418 542
= 17 50057
imp 50058 89
all 50059
imp 50060 89
imp 50061 89
imp 50056 50062
imp 50063 89
imp 50064 89
imp 5079 50065
imp 50066 89
imp 50067 89
imp 1367 50068
imp 50069 89
imp 50070 89
all 50071
imp 50072 89
imp 50073 89
all 50074
imp 50075 89
imp 20156 4086
all 50077
all 50078
imp 50079 47445
imp 50080 89
imp 50081 89
imp 1367 50082
imp 50083 89
imp 50084 89
all 50085
imp 50086 89
imp 50087 89
all 50088
imp 50089 89
imp 8704 50090
all 50091
all 50092
imp 29566 50093
spec 28018 394 28019
spec 50094 127 50095
mp 50076 50096 6682
spec 50052 5 50097
spec 50023 1 50098
mp 4435 50099 6682
subst 49985 505 142 6682 50100
mp 49897 49958 50101
mp 49873 50102 6682
= 268 268
= 907 905
imp 50105 89
spec 50106 1 6682
mp 50104 50107 38872
intro 50108
subst 1914 268 17 50103 50109
mp 932 6682 50110
intro 50111
gen 50112
mp 34556 49862 50113
intro 50114
dne 50115
mp 272 6682 50116
intro 50117
gen 50118
mp 146 6682 50119
intro 50120
dne 50121
intro 50122
intro 50123
intro 50124
gen 50125
gen 50126
gen 50127
gen 50128
gen 50129
mp 1863 49861 50130
intro 50131
imp 41130 1547
all 50133
all 50134
= 1785 41137
imp 50136 89
all 50137
imp 50138 89
+ 41142 1783
= 17 50140
imp 50141 89
all 50142
imp 50143 89
imp 50144 89
imp 50139 50145
imp 50146 89
imp 50147 89
imp 50135 50148
imp 50149 89
imp 50150 89
imp 1367 50151
imp 50152 89
imp 50153 89
all 50154
imp 50155 89
imp 50156 89
all 50157
imp 50158 89
imp 40574 50159
all 50160
imp 1816 50161
all 50162
imp 41170 1704
all 50164
all 50165
= 27894 41175
imp 50167 89
all 50168
imp 50169 89
+ 41180 1001
= 17 50171
imp 50172 89
all 50173
imp 50174 89
imp 50175 89
imp 50170 50176
imp 50177 89
imp 50178 89
imp 50166 50179
imp 50180 89
imp 50181 89
imp 1367 50182
imp 50183 89
imp 50184 89
all 50185
imp 50186 89
imp 50187 89
all 50188
imp 50189 89
imp 39600 50190
all 50191
ind 1816
+ 720 0
= 184 50194
imp 50195 89
all 50196
imp 50197 89
imp 50198 1547
all 50199
all 50200
* 16482 5
s 50202
= 695 50203
imp 50204 89
all 50205
imp 50206 89
* 1 50203
+ 50208 127
= 17 50209
imp 50210 89
all 50211
imp 50212 89
imp 50213 89
imp 50207 50214
imp 50215 89
imp 50216 89
imp 50201 50217
imp 50218 89
imp 50219 89
imp 1367 50220
imp 50221 89
imp 50222 89
all 50223
imp 50224 89
imp 50225 89
all 50226
imp 50227 89
= 70 17
imp 34905 1112
spec 1663 127 6682
spec 50230 1 50231
mp 39600 50232 6682
subst 1114 1 51 50233 6841
subst 50229 51 1 50234 44457
subst 45652 59 5 50235 45649
imp 541 1547
all 50237
all 50238
imp 50239 41093
imp 50240 89
imp 50241 89
imp 1367 50242
imp 50243 89
imp 50244 89
all 50245
imp 50246 89
imp 50247 89
all 50248
imp 50249 89
= 1 21707
refl 22283
law 50252
subst 50251 22283 17 22332 50253
subst 50250 17 22283 50254 6682
subst 50228 5 59 50236 50255
intro 50256
gen 50257
mp 50192 50193 50258
imp 39897 1894
all 50260
all 50261
imp 50262 39916
imp 50263 89
imp 50264 89
imp 1367 50265
imp 50266 89
imp 50267 89
all 50268
imp 50269 89
imp 50270 89
all 50271
imp 50272 89
= 5 27378
imp 50274 89
imp 2783 50275
imp 50276 89
imp 50277 89
all 50278
imp 50279 89
imp 50273 50280
imp 1484 2244
all 50282
all 50283
imp 50284 1677
imp 50285 89
imp 50286 89
imp 1367 50287
imp 50288 89
imp 50289 89
all 50290
imp 50291 89
imp 50292 89
all 50293
imp 50294 89
= 5 22072
imp 50296 89
imp 2710 50297
imp 50298 89
imp 50299 89
all 50300
imp 50301 89
imp 50295 50302
all 50303
spec 1729 142 6682
spec 50304 5 50305
spec 50281 1 50306
mp 40574 50307 6682
+ 1414 1923
= 184 50309
imp 50310 89
all 50311
imp 50312 89
imp 50313 1894
all 50314
all 50315
s 6086
+ 50317 1
+ 549 593
s 50319
* 50320 5
s 50321
= 50318 50322
imp 50323 89
all 50324
imp 50325 89
* 1 50322
+ 50327 6086
= 17 50328
imp 50329 89
all 50330
imp 50331 89
imp 50332 89
imp 50326 50333
imp 50334 89
imp 50335 89
imp 50316 50336
imp 50337 89
imp 50338 89
imp 1367 50339
imp 50340 89
imp 50341 89
all 50342
imp 50343 89
imp 50344 89
all 50345
imp 50346 89
+ 1878 3411
= 184 50348
imp 50349 89
all 50350
imp 50351 89
imp 50352 2244
all 50353
all 50354
s 41126
* 50356 5
s 50357
= 695 50358
imp 50359 89
all 50360
imp 50361 89
* 1 50358
+ 50363 127
= 17 50364
imp 50365 89
all 50366
imp 50367 89
imp 50368 89
imp 50362 50369
imp 50370 89
imp 50371 89
imp 50355 50372
imp 50373 89
imp 50374 89
imp 1367 50375
imp 50376 89
imp 50377 89
all 50378
imp 50379 89
imp 50380 89
all 50381
imp 50382 89
* 268 394
* 905 542
= 50385 1
* 127 35536
* 142 1619
= 50388 907
subst 797 5 35536 6682 8006
refl 50387
law 50391
subst 50389 35536 5 50390 50392
* 1 1488
= 1 50388
= 50388 1
* 1719 394
spec 47517 394 47518
= 50385 27378
refl 50384
law 50400
subst 50399 268 1719 38870 50401
= 1 50385
spec 31108 394 47531
subst 50403 50384 50387 50404 50401
subst 50396 50384 50397 50402 50405
subst 50396 50397 50394 50398 50406
subst 50395 50387 50394 50407 50392
subst 50386 50397 50394 50398 50402
subst 50386 50394 50387 50408 50409
subst 50386 50387 163 50393 50410
imp 541 2244
all 50412
all 50413
* 36632 1414
s 50415
+ 50416 1
= 50417 12351
imp 50418 89
all 50419
imp 50420 89
+ 12356 50415
= 17 50422
imp 50423 89
all 50424
imp 50425 89
imp 50426 89
imp 50421 50427
imp 50428 89
imp 50429 89
imp 50414 50430
imp 50431 89
imp 50432 89
imp 1367 50433
imp 50434 89
imp 50435 89
all 50436
imp 50437 89
imp 50438 89
all 50439
imp 50440 89
+ 394 313
= 1 50442
= 50442 1
+ 394 21666
= 50445 1
+ 51 3367
= 50447 246
refl 41413
law 50449
subst 50448 148 17094 29547 50450
spec 17794 17 17800
subst 50446 41413 41437 50451 50452
= 50442 1971
refl 41362
law 50455
subst 50454 183 22137 22342 50456
subst 50444 41410 41437 50453 50457
subst 50443 41362 41437 50458 50456
subst 41494 41437 41362 50459 41528
imp 5405 1894
all 50461
all 50462
= 47403 5412
imp 50464 89
all 50465
imp 50466 89
+ 5417 38121
= 17 50468
imp 50469 89
all 50470
imp 50471 89
imp 50472 89
imp 50467 50473
imp 50474 89
imp 50475 89
imp 50463 50476
imp 50477 89
imp 50478 89
imp 1367 50479
imp 50480 89
imp 50481 89
all 50482
imp 50483 89
imp 50484 89
all 50485
imp 50486 89
imp 27725 2244
all 50488
all 50489
imp 50490 27745
imp 50491 89
imp 50492 89
imp 1367 50493
imp 50494 89
imp 50495 89
all 50496
imp 50497 89
imp 50498 89
all 50499
imp 50500 89
s 27721
= 184 50502
imp 50503 89
all 50504
imp 50505 89
imp 50506 2244
all 50507
all 50508
s 27729
* 50510 5
s 50511
= 35683 50512
imp 50513 89
all 50514
imp 50515 89
* 1 50512
+ 50517 35681
= 17 50518
imp 50519 89
all 50520
imp 50521 89
imp 50522 89
imp 50516 50523
imp 50524 89
imp 50525 89
imp 50509 50526
imp 50527 89
imp 50528 89
imp 1367 50529
imp 50530 89
imp 50531 89
all 50532
imp 50533 89
imp 50534 89
all 50535
imp 50536 89
imp 50501 50537
spec 35740 148 35741
spec 50538 268 50539
= 49994 27731
imp 50541 89
all 50542
imp 50543 89
+ 27736 5856
= 17 50545
imp 50546 89
all 50547
imp 50548 89
imp 50549 89
imp 50544 50550
imp 50551 89
imp 50552 89
imp 50490 50553
imp 50554 89
imp 50555 89
imp 1367 50556
imp 50557 89
imp 50558 89
all 50559
imp 50560 89
imp 50561 89
all 50562
imp 50563 89
imp 2783 50564
spec 50565 1 6682
mp 1908 50566 6682
mp 50487 50540 50567
subst 50441 5806 41362 50460 50568
subst 50383 50384 163 50411 50569
intro 50570
mp 40575 6682 6682
intro 50572
intro 50573
mp 40577 6682 50574
intro 50575
dne 50576
mp 40575 50571 50577
intro 50578
mp 1908 6682 6682
intro 50580
intro 50581
mp 40577 6682 50582
intro 50583
dne 50584
mp 1908 50579 50585
intro 50586
mp 40578 50587 6682
mp 50347 6682 50588
intro 50589
gen 50590
mp 40580 50308 50591
intro 50592
dne 50593
intro 50594
gen 50595
intro 50596
gen 50597
mp 50163 50259 50598
intro 50599
gen 50600
gen 50601
gen 50602
mp 1821 50132 50603
intro 50604
imp 40541 42469
imp 50606 89
imp 50607 89
imp 1367 50608
imp 50609 89
imp 50610 89
all 50611
imp 50612 89
imp 50613 89
all 50614
imp 50615 89
imp 40552 119
imp 50616 50617
all 50618
all 50619
imp 1758 50620
all 50621
imp 3680 18834
imp 50623 89
imp 50624 89
imp 1367 50625
imp 50626 89
imp 50627 89
all 50628
imp 50629 89
imp 50630 89
all 50631
imp 50632 89
imp 3691 119
imp 50633 50634
all 50635
all 50636
ind 1758
imp 39600 1112
spec 1663 17 6682
spec 50639 1 50640
mp 3691 50641 6682
subst 1114 1 51 50642 6841
spec 50639 5 50640
mp 50633 50644 6682
subst 1017 51 1 50643 50645
intro 50646
intro 50647
gen 50648
gen 50649
mp 50637 50638 50650
= 17 5398
imp 50652 89
imp 3039 50653
imp 50654 89
imp 50655 89
all 50656
imp 24011 1547
all 50658
all 50659
imp 50660 24031
imp 50661 89
imp 50662 89
imp 1367 50663
imp 50664 89
imp 50665 89
all 50666
imp 50667 89
imp 50668 89
all 50669
imp 50670 89
imp 1950 40576
imp 50672 89
imp 50673 89
all 50674
imp 50675 89
imp 50671 50676
imp 40086 1677
imp 50678 89
imp 50679 89
imp 1367 50680
imp 50681 89
imp 50682 89
all 50683
imp 50684 89
imp 50685 89
all 50686
imp 50687 89
imp 2303 50275
imp 50689 89
imp 50690 89
all 50691
imp 50692 89
imp 50688 50693
all 50694
spec 1729 127 6682
spec 50695 17 50696
spec 50677 5 50697
mp 50616 50698 6682
= 17 35536
imp 50700 89
imp 1950 50701
imp 50702 89
imp 50703 89
all 50704
imp 50660 42546
imp 50706 89
imp 50707 89
imp 1367 50708
imp 50709 89
imp 50710 89
all 50711
imp 50712 89
imp 50713 89
all 50714
imp 50715 89
imp 35573 1894
all 50717
all 50718
imp 50719 42573
imp 50720 89
imp 50721 89
imp 1367 50722
imp 50723 89
imp 50724 89
all 50725
imp 50726 89
imp 50727 89
all 50728
imp 50729 89
imp 5090 50275
imp 50731 89
imp 50732 89
all 50733
imp 50734 89
imp 50730 50735
spec 50304 127 50305
spec 50736 5 50737
mp 50716 50738 6682
= 21981 1
mp 50700 6682 6682
intro 50741
intro 50742
mp 50702 6682 50743
intro 50744
dne 50745
subst 777 17 35536 50746 20622
= 21981 27378
imp 1922 4850
imp 50749 89
imp 50750 89
imp 1367 50751
imp 50752 89
imp 50753 89
all 50754
imp 50755 89
imp 50756 89
all 50757
imp 50758 89
imp 5079 4823
imp 50760 89
imp 50761 89
imp 1367 50762
imp 50763 89
imp 50764 89
all 50765
imp 50766 89
imp 50767 89
all 50768
imp 50769 89
imp 5090 1017
imp 50770 50771
imp 29566 119
imp 35819 50773
all 50774
spec 50775 5 6682
spec 50772 1 50776
= 127 1372
imp 50778 89
imp 50759 50779
mp 50759 6682 6682
intro 50781
intro 50782
mp 50780 6682 50783
intro 50784
dne 50785
mp 50759 50777 50786
mp 1950 6682 6682
intro 50788
intro 50789
mp 50702 6682 50790
intro 50791
dne 50792
mp 1950 50787 50793
subst 50748 5 1 50794 27851
subst 50740 35536 17 50747 50795
mp 50778 6682 6682
intro 50797
intro 50798
mp 50780 6682 50799
intro 50800
dne 50801
subst 9473 1372 17 50796 50802
mp 28555 6682 50803
intro 50804
gen 50805
mp 50705 50739 50806
intro 50807
dne 50808
mp 37 6682 50809
intro 50810
gen 50811
mp 50657 50699 50812
intro 50813
dne 50814
intro 50815
intro 50816
gen 50817
gen 50818
intro 50819
gen 50820
mp 50622 50651 50821
gen 50822
mp 1760 50605 50823
intro 50824
imp 50657 89
= 127 35536
imp 50827 89
imp 1950 50828
imp 50829 89
imp 50830 89
all 50831
imp 50832 89
= 142 27378
imp 50834 89
imp 5090 50835
imp 50836 89
imp 50837 89
all 50838
imp 50839 89
spec 50838 1 6682
= 542 1539
imp 50842 89
all 50843
imp 50844 89
imp 50845 89
imp 1538 50846
imp 50847 89
imp 42789 50848
imp 1825 50849
all 50850
all 50851
imp 50852 42813
imp 50853 89
imp 50854 89
imp 42782 50855
imp 50856 89
imp 50857 89
all 50858
imp 50859 89
spec 1948 17 6682
= 1691 42837
imp 50862 89
all 50863
imp 50864 89
+ 42842 1689
= 394 50866
imp 50867 89
all 50868
imp 50869 89
imp 50870 89
imp 50865 50871
imp 50872 89
imp 1438 50873
imp 1531 50874
all 50875
all 50876
imp 50877 42752
imp 50878 89
imp 50879 89
imp 42835 50880
imp 50881 89
spec 50858 5 6682
= 1534 42881
imp 50884 89
all 50885
imp 50886 89
+ 42886 1532
= 542 50888
imp 50889 89
all 50890
imp 50891 89
imp 50892 89
imp 50887 50893
imp 50894 89
imp 42878 50895
imp 42865 50896
= 1881 32293
imp 50898 89
all 50899
imp 50900 89
+ 32298 1879
= 549 50902
imp 50903 89
all 50904
imp 50905 89
imp 50906 89
imp 50901 50907
imp 50908 89
imp 558 50909
imp 35573 50910
all 50911
spec 50912 5 6682
spec 50897 1 50913
mp 39897 50914 42919
mp 1438 50915 6682
intro 50916
intro 50917
gen 50918
gen 50919
mp 50877 6682 50920
mp 42751 50921 6682
intro 50922
mp 50879 42861 50923
intro 50924
mp 50882 50883 50925
intro 50926
mp 50860 50861 50927
intro 50928
mp 1950 6682 50929
= 1621 42938
imp 50931 89
all 50932
imp 50933 89
+ 42943 1619
= 127 50935
imp 50936 89
all 50937
imp 50938 89
imp 50939 89
imp 50934 50940
imp 50941 89
spec 42992 35536 43061
mp 42963 50943 6682
= 1451 42965
imp 50945 89
all 50946
imp 50947 89
+ 42970 1449
= 142 50949
imp 50950 89
all 50951
imp 50952 89
imp 50953 89
imp 50948 50954
imp 50955 89
imp 43078 50956
imp 28665 50957
imp 39897 50874
all 50959
spec 50960 142 6682
spec 50958 1 50961
mp 28661 50962 28674
mp 42751 50963 6682
mp 50942 50944 50964
mp 50827 50930 50965
intro 50966
mp 50830 50841 50967
intro 50968
mp 50840 6682 50969
intro 50970
gen 50971
mp 42753 42767 50972
intro 50973
dne 50974
intro 50975
mp 1678 6682 43114
intro 50977
dne 50978
mp 1676 50976 50979
intro 50980
mp 1487 6682 6682
intro 50982
intro 50983
mp 1678 6682 50984
intro 50985
dne 50986
mp 1487 50981 50987
intro 50988
mp 1679 6682 6682
intro 50990
intro 50991
mp 1681 6682 50992
intro 50993
dne 50994
mp 1679 50989 50995
intro 50996
mp 1681 6682 43138
intro 50998
dne 50999
mp 1367 50997 51000
intro 51001
mp 1682 51002 6682
mp 50833 6682 51003
intro 51004
gen 51005
mp 1684 6682 51006
intro 51007
dne 51008
mp 50826 6682 51009
intro 51010
gen 51011
mp 1687 6682 51012
intro 51013
dne 51014
intro 51015
gen 51016
gen 51017
gen 51018
mp 1730 50825 51019
intro 51020
mp 1651 6682 43246
intro 51022
dne 51023
mp 1649 43243 51024
intro 51025
mp 1637 6682 6682
intro 51027
intro 51028
mp 1651 6682 51029
intro 51030
dne 51031
mp 1637 51026 51032
intro 51033
mp 1652 6682 6682
intro 51035
intro 51036
mp 1654 6682 51037
intro 51038
dne 51039
mp 1652 51034 51040
intro 51041
mp 1654 6682 43138
intro 51043
dne 51044
mp 1367 51042 51045
intro 51046
mp 1655 51047 6682
mp 43162 6682 51048
intro 51049
gen 51050
mp 1657 6682 51051
intro 51052
dne 51053
mp 1230 6682 51054
intro 51055
gen 51056
mp 1660 6682 51057
intro 51058
dne 51059
intro 51060
gen 51061
gen 51062
mp 1664 51021 51063
intro 51064
imp 1688 89
all 51066
imp 51067 89
imp 1616 51068
all 51069
imp 1661 89
all 51071
imp 51072 89
ind 1616
spec 51071 51 6682
mp 1406 51075 49009
intro 51076
mp 51073 51074 51077
imp 40552 89
all 51079
imp 51080 89
spec 51079 2005 6682
= 40010 39902
imp 51083 89
all 51084
imp 51085 89
+ 39907 26900
= 17 51087
imp 51088 89
all 51089
imp 51090 89
imp 51091 89
imp 51086 51092
imp 51093 89
imp 51094 89
imp 40541 51095
imp 51096 89
imp 51097 89
imp 1367 51098
imp 51099 89
imp 51100 89
all 51101
imp 51102 89
imp 51103 89
all 51104
imp 51105 89
imp 1718 51106
= 40058 1493
imp 51108 89
all 51109
imp 51110 89
+ 1498 21998
= 17 51112
imp 51113 89
all 51114
imp 51115 89
imp 51116 89
imp 51111 51117
imp 51118 89
imp 51119 89
imp 40563 51120
imp 51121 89
imp 51122 89
imp 1367 51123
imp 51124 89
imp 51125 89
all 51126
imp 51127 89
imp 51128 89
all 51129
imp 51130 89
imp 1774 51131
all 51132
spec 1521 17 6682
spec 51133 5 51134
spec 51107 1 51135
mp 1479 51136 6682
mp 1518 51082 51137
intro 51138
mp 51081 6682 51139
intro 51140
gen 51141
mp 1615 6682 51142
intro 51143
dne 51144
intro 51145
gen 51146
mp 51070 51078 51147
gen 51148
mp 1618 51065 51149
intro 51150
spec 44493 1 44494
imp 2129 89
all 51153
imp 51154 89
imp 2337 89
all 51156
imp 51157 89
spec 51156 5 6682
spec 2753 1 6682
mp 1605 51160 6682
intro 51161
mp 2755 51159 51162
intro 51163
mp 51158 6682 51164
intro 51165
gen 51166
mp 1607 6682 51167
intro 51168
dne 51169
mp 51155 6682 51170
intro 51171
gen 51172
mp 1610 51152 51173
intro 51174
dne 51175
gen 51176
gen 51177
mp 1613 51151 51178
intro 51179
imp 409 44493
all 51181
all 51182
imp 14546 44493
imp 409 44538
all 51185
spec 51186 208 6682
spec 51184 1 51187
mp 14542 51188 14728
gen 51189
intro 51190
all 51184
imp 51182 51192
all 51193
imp 3995 1611
all 51195
ind 51182
mp 51196 51197 14757
imp 34905 4913
imp 51199 89
imp 51200 89
all 51201
imp 51202 89
imp 51203 4921
imp 51204 89
imp 51205 89
imp 21073 51206
imp 51207 89
imp 51208 89
imp 39391 51209
imp 51210 89
imp 51211 89
all 51212
imp 51213 89
spec 44491 0 6682
= 64 5
imp 51216 89
imp 39600 51217
imp 51218 89
imp 51219 89
all 51220
imp 51221 89
imp 207 2199
imp 2051 51223
imp 51224 89
imp 51222 51225
imp 51226 89
imp 51227 89
imp 3677 51228
imp 51229 89
imp 51230 89
imp 39589 51231
imp 51232 89
spec 51212 1 6682
mp 39589 6682 21144
imp 3680 1395
imp 51236 89
imp 51237 89
imp 1367 51238
imp 51239 89
imp 51240 89
all 51241
imp 51242 89
imp 51243 89
all 51244
imp 51245 89
imp 56 89
imp 51246 51247
imp 51248 89
spec 51220 51 6682
spec 1406 17 6682
mp 51246 6682 51251
mp 56 51252 40442
intro 51253
mp 51249 51250 51254
intro 51255
mp 51222 6682 51256
mp 51224 51257 39519
intro 51258
mp 51227 39641 51259
intro 51260
mp 51230 51235 51261
intro 51262
mp 51233 51234 51263
intro 51264
mp 51214 51215 51265
intro 51266
mp 44493 6682 51267
intro 51268
imp 2818 89
all 51270
imp 51271 89
imp 453 44549
spec 51273 1 6682
= 40399 17
imp 51275 89
all 51276
imp 51277 89
spec 40417 5 40419
mp 40407 51279 40451
= 1011 17
imp 51281 89
all 51282
imp 51283 89
= 40399 905
imp 51285 89
all 51286
imp 51287 89
= 16547 22507
imp 51289 89
all 51290
imp 51291 89
= 22508 5
imp 51293 89
all 51294
imp 51295 89
imp 51296 40415
imp 51292 51297
spec 40480 268 40481
spec 51298 5 51299
= 16547 19935
imp 51301 89
all 51302
imp 51303 89
imp 123 51304
imp 255 51305
imp 2269 51306
all 51307
spec 16564 127 16565
spec 51308 1 51309
spec 40497 1 51310
imp 1526 89
spec 8978 51 8979
mp 51312 51313 6682
mp 1588 51311 51314
spec 16583 1 16584
mp 112 51316 8814
mul0 127
law 51318
subst 38688 0 1 6842 51319
subst 1017 268 0 51320 48262
mp 796 6682 51321
intro 51322
subst 206 0 1 6682 16589
mp 206 51323 51324
intro 51325
mp 6715 51317 51326
mp 259 51315 51327
mp 107 51328 40397
mp 51288 51300 51329
imp 41665 51296
spec 125 268 6682
spec 51331 5 51332
mp 842 51333 6682
mp 51284 51330 51334
mp 51278 51280 51335
mp 409 51274 51336
imp 2726 89
all 51338
imp 51339 89
imp 31217 89
all 51341
imp 51342 89
imp 31277 89
all 51344
imp 51345 89
imp 2877 32967
imp 2470 32967
imp 35573 2897
all 51349
all 51350
imp 51351 42573
imp 51352 89
imp 51353 89
imp 1367 51354
imp 51355 89
imp 51356 89
all 51357
imp 51358 89
imp 51359 89
all 51360
imp 51361 89
imp 51362 2676
imp 51363 89
imp 51364 89
all 51365
imp 51366 89
imp 51367 2966
imp 51368 89
imp 51369 89
imp 51348 51370
imp 51371 89
imp 51372 89
imp 51347 51373
imp 51374 89
imp 51375 89
all 51376
imp 51377 89
spec 51344 183 6682
imp 2476 32965
imp 2226 32965
imp 24011 2495
all 51382
all 51383
imp 51384 24031
imp 51385 89
imp 51386 89
imp 1367 51387
imp 51388 89
imp 51389 89
all 51390
imp 51391 89
imp 51392 89
all 51393
imp 51394 89
imp 51395 35175
imp 51396 89
imp 51397 89
all 51398
imp 51399 89
imp 2270 2522
imp 2458 51401
imp 51402 89
imp 51400 51403
imp 51404 89
imp 51405 89
imp 51381 51406
imp 51407 89
imp 51408 89
imp 51380 51409
imp 51410 89
spec 51376 5 6682
mp 2476 6682 6682
intro 51413
dne 51414
intro 51415
mp 51380 6682 51416
mp 2226 6682 6682
intro 51418
dne 51419
intro 51420
mp 51381 6682 51421
imp 39897 2244
all 51423
all 51424
= 35683 39902
imp 51426 89
all 51427
imp 51428 89
+ 39907 35681
= 17 51430
imp 51431 89
all 51432
imp 51433 89
imp 51434 89
imp 51429 51435
imp 51436 89
imp 51437 89
imp 51425 51438
imp 51439 89
imp 51440 89
imp 1367 51441
imp 51442 89
imp 51443 89
all 51444
imp 51445 89
imp 51446 89
all 51447
imp 51448 89
* 27378 5
= 51450 142
imp 51451 89
imp 51449 51452
imp 51453 89
spec 51398 27378 6682
= 35714 24017
imp 51456 89
all 51457
imp 51458 89
+ 24022 35712
= 17 51460
imp 51461 89
all 51462
imp 51463 89
imp 51464 89
imp 51459 51465
imp 51466 89
imp 51467 89
imp 51384 51468
imp 51469 89
imp 51470 89
imp 1367 51471
imp 51472 89
imp 51473 89
all 51474
imp 51475 89
imp 51476 89
all 51477
imp 51478 89
imp 2549 51479
spec 49645 17 49646
spec 51480 1 51481
mp 2303 51482 6682
mp 51449 6682 51483
* 1449 17
= 51485 1
* 542 64
* 549 3855
= 51488 1
= 51488 2517
refl 51487
law 51491
subst 51490 64 127 6682 51492
subst 51489 38121 142 6682 51493
* 1 1619
= 1 51488
* 1 19935
* 5 5870
= 51498 59
refl 51497
law 51500
subst 51499 19935 1619 22081 51501
* 1449 1
* 5 2517
= 51503 51504
spec 85 542 28041
spec 51505 5 51506
* 2271 5
* 5884 17
= 51509 2005
spec 22073 1 22074
refl 51508
law 51512
subst 51510 2271 27378 51511 51513
= 1 51509
spec 38451 1 38452
spec 38072 5 51516
subst 51515 51508 51487 51517 51513
subst 51489 51508 51450 51514 51518
subst 51489 51450 51497 51507 51519
subst 51489 51497 51495 51502 51520
subst 51496 51487 51495 51521 51492
subst 51486 51497 51495 51502 51507
subst 51486 51495 51487 51522 51523
subst 51486 51487 142 51494 51524
mp 51451 51484 51525
intro 51526
mp 51454 51455 51527
intro 51528
mp 51400 6682 51529
= 2517 0
mul0 542
law 51532
subst 51531 0 127 7178 51533
= 1 36632
refl 38121
law 51536
subst 51535 38121 142 6682 51537
subst 24319 38121 0 51534 51538
mp 2226 6682 51539
intro 51540
mp 2013 23856 51541
intro 51542
intro 51543
mp 51402 51530 51544
intro 51545
mp 51405 51422 51546
intro 51547
mp 51408 51417 51548
intro 51549
mp 51411 51412 51550
intro 51551
mp 51378 51379 51552
intro 51553
intro 51554
mp 1578 6682 6682
intro 51556
intro 51557
mp 44517 6682 51558
intro 51559
dne 51560
mp 1578 51555 51561
intro 51562
mp 2303 6682 6682
intro 51564
intro 51565
mp 44517 6682 51566
intro 51567
dne 51568
mp 2303 51563 51569
intro 51570
mp 44518 51571 6682
mp 51346 6682 51572
intro 51573
gen 51574
mp 44520 6682 51575
intro 51576
dne 51577
intro 51578
mp 44523 6682 6682
intro 51580
intro 51581
mp 44525 6682 51582
intro 51583
dne 51584
mp 44523 51579 51585
intro 51586
mp 44521 6682 6682
intro 51588
intro 51589
mp 44525 6682 51590
intro 51591
dne 51592
mp 44521 51587 51593
intro 51594
mp 44526 6682 6682
intro 51596
intro 51597
mp 44528 6682 51598
intro 51599
dne 51600
mp 44526 51595 51601
intro 51602
mp 44528 6682 39116
intro 51604
dne 51605
mp 965 51603 51606
intro 51607
mp 44529 6682 6682
intro 51609
intro 51610
mp 44531 6682 51611
intro 51612
dne 51613
mp 44529 51608 51614
intro 51615
mp 2288 6682 6682
intro 51617
intro 51618
mp 44531 6682 51619
intro 51620
dne 51621
mp 2288 51616 51622
intro 51623
mp 44532 51624 6682
mp 51343 6682 51625
intro 51626
gen 51627
mp 44534 6682 51628
intro 51629
dne 51630
mp 51340 6682 51631
intro 51632
gen 51633
mp 44537 51337 51634
intro 51635
dne 51636
mp 51272 6682 51637
intro 51638
gen 51639
mp 844 6682 51640
intro 51641
dne 51642
mp 44493 6682 51643
intro 51644
mp 2199 51269 51645
intro 51646
dne 51647
mp 44493 6682 51648
intro 51649
mp 206 6682 6682
intro 51651
dne 51652
intro 51653
intro 51654
mp 51224 51257 51655
intro 51656
mp 51227 39641 51657
intro 51658
mp 51230 51235 51659
intro 51660
mp 51233 51234 51661
intro 51662
mp 51214 51215 51663
intro 51664
mp 44493 6682 51665
intro 51666
mp 207 51650 51667
intro 51668
dne 51669
mp 44493 6682 51670
intro 51671
imp 665 1111
imp 1588 51673
spec 27790 17 27791
spec 51674 51 51675
mp 2051 51676 6682
mp 2187 51677 6682
mp 27784 27785 51678
intro 51679
dne 51680
intro 51681
intro 51682
mp 51224 51257 51683
intro 51684
mp 51227 39641 51685
intro 51686
mp 51230 51235 51687
intro 51688
mp 51233 51234 51689
intro 51690
mp 51214 51215 51691
intro 51692
mp 44493 6682 51693
intro 51694
mp 39572 51672 51695
intro 51696
dne 51697
intro 51698
imp 969 44549
spec 51700 1 6682
mp 453 51701 18759
intro 51702
gen 51703
mp 51186 51699 51704
intro 51705
gen 51706
intro 51707
gen 51708
mp 51194 51198 51709
mp 51183 51191 51710
gen 51711
mp 1613 51180 51712
intro 51713
s 5493
+ 51715 1
= 51716 39902
imp 51717 89
all 51718
imp 51719 89
+ 39907 5493
= 17 51721
imp 51722 89
all 51723
imp 51724 89
imp 51725 89
imp 51720 51726
imp 51727 89
imp 51728 89
imp 40541 51729
imp 51730 89
imp 51731 89
imp 1367 51732
imp 51733 89
imp 51734 89
all 51735
imp 51736 89
imp 51737 89
all 51738
imp 51739 89
s 27090
+ 51741 1
= 51742 24017
imp 51743 89
all 51744
imp 51745 89
+ 24022 27090
= 17 51747
imp 51748 89
all 51749
imp 51750 89
imp 51751 89
imp 51746 51752
imp 51753 89
imp 51754 89
imp 50660 51755
imp 51756 89
imp 51757 89
imp 1367 51758
imp 51759 89
imp 51760 89
all 51761
imp 51762 89
imp 51763 89
all 51764
imp 51765 89
imp 51754 43422
imp 51767 89
imp 51768 89
all 51769
imp 51770 89
imp 51771 89
all 51772
spec 43442 2375 43468
s 27115
+ 51775 1
= 51776 35581
imp 51777 89
all 51778
imp 51779 89
+ 35586 27115
= 17 51781
imp 51782 89
all 51783
imp 51784 89
imp 51785 89
imp 51780 51786
imp 51787 89
imp 51788 89
imp 50719 51789
imp 51790 89
imp 51791 89
imp 1367 51792
imp 51793 89
imp 51794 89
all 51795
imp 51796 89
imp 51797 89
all 51798
imp 51799 89
imp 5126 2244
all 51801
all 51802
s 27249
+ 51804 1
= 51805 5132
imp 51806 89
all 51807
imp 51808 89
+ 5137 27249
= 17 51810
imp 51811 89
all 51812
imp 51813 89
imp 51814 89
imp 51809 51815
imp 51816 89
imp 51817 89
imp 51803 51818
imp 51819 89
imp 51820 89
imp 1367 51821
imp 51822 89
imp 51823 89
all 51824
imp 51825 89
imp 51826 89
all 51827
imp 51828 89
= 394 1886
imp 51830 89
all 51831
imp 51832 89
imp 51833 89
imp 1885 51834
imp 51835 89
imp 42760 51836
imp 35573 51837
all 51838
all 51839
= 127 51781
imp 51841 89
all 51842
imp 51843 89
imp 51844 89
imp 51780 51845
imp 51846 89
imp 51847 89
imp 51840 51848
imp 51849 89
imp 51850 89
imp 43530 51851
imp 51852 89
imp 51853 89
all 51854
imp 51855 89
spec 51827 5 6682
spec 51854 1 6682
= 1534 43599
imp 51859 89
all 51860
imp 51861 89
+ 43604 1532
= 542 51863
imp 51864 89
all 51865
imp 51866 89
imp 51867 89
imp 51862 51868
imp 51869 89
spec 43653 27495 43657
mp 43617 51871 43666
= 1881 43623
imp 51873 89
all 51874
imp 51875 89
+ 43628 1879
= 549 51877
imp 51878 89
all 51879
imp 51880 89
imp 51881 89
imp 51876 51882
imp 51883 89
imp 43682 51884
imp 6954 51885
= 2231 43698
imp 51887 89
all 51888
imp 51889 89
+ 43703 2229
= 720 51891
imp 51892 89
all 51893
imp 51894 89
imp 51895 89
imp 51890 51896
imp 51897 89
imp 729 51898
imp 3407 51899
all 51900
spec 51901 5 6682
spec 51886 1 51902
mp 1825 51903 6682
mp 43417 51904 43876
mp 51870 51872 51905
intro 51906
mp 1825 51907 43887
mp 1546 6682 51908
intro 51909
s 38281
+ 51911 1
= 51912 43895
imp 51913 89
all 51914
imp 51915 89
+ 43900 38281
= 394 51917
imp 51918 89
all 51919
imp 51920 89
imp 51921 89
imp 51916 51922
imp 51923 89
= 1881 43912
imp 51925 89
all 51926
imp 51927 89
+ 43917 1879
= 394 51929
imp 51930 89
all 51931
imp 51932 89
imp 51933 89
imp 51928 51934
imp 51935 89
subst 51936 542 1 44108 6682
subst 51924 549 5 43909 51937
mp 1546 6682 51938
intro 51939
mp 43597 51910 51940
intro 51941
dne 51942
intro 51943
intro 51944
gen 51945
gen 51946
mp 50660 6682 51947
mp 51754 51948 6682
intro 51949
mp 51757 43595 51950
intro 51951
mp 51760 51858 51952
intro 51953
mp 51856 51857 51954
intro 51955
intro 51956
mp 51767 6682 44132
intro 51958
dne 51959
mp 43421 51957 51960
intro 51961
mp 51754 6682 6682
intro 51963
intro 51964
mp 51767 6682 51965
intro 51966
dne 51967
mp 51754 51962 51968
intro 51969
mp 51768 51970 6682
mp 51829 6682 51971
intro 51972
gen 51973
mp 51770 6682 51974
intro 51975
dne 51976
mp 51800 6682 51977
intro 51978
gen 51979
mp 51773 51774 51980
intro 51981
dne 51982
intro 51983
mp 1469 6682 44162
intro 51985
dne 51986
mp 709 51984 51987
intro 51988
mp 1467 6682 6682
intro 51990
intro 51991
mp 1469 6682 51992
intro 51993
dne 51994
mp 1467 51989 51995
intro 51996
mp 1470 6682 6682
intro 51998
intro 51999
mp 1472 6682 52000
intro 52001
dne 52002
mp 1470 51997 52003
intro 52004
mp 1472 6682 43138
intro 52006
dne 52007
mp 1367 52005 52008
intro 52009
mp 1473 52010 6682
mp 51766 6682 52011
intro 52012
gen 52013
mp 1475 6682 52014
intro 52015
dne 52016
mp 51740 6682 52017
intro 52018
gen 52019
mp 1478 6682 52020
intro 52021
dne 52022
intro 52023
gen 52024
gen 52025
gen 52026
mp 1522 51714 52027
intro 52028
* 591 542
s 52030
= 184 52031
imp 52032 89
all 52033
imp 52034 89
* 1 52031
+ 52036 17
= 549 52037
imp 52038 89
all 52039
imp 52040 89
imp 52041 89
imp 52035 52042
imp 52043 89
= 7 52031
imp 52045 89
all 52046
imp 52047 89
+ 52036 5
= 549 52049
imp 52050 89
all 52051
imp 52052 89
imp 52053 89
imp 52048 52054
imp 52055 89
imp 52056 119
imp 52044 52057
* 593 549
s 52059
= 184 52060
imp 52061 89
all 52062
imp 52063 89
* 1 52060
+ 52065 17
= 720 52066
imp 52067 89
all 52068
imp 52069 89
imp 52070 89
imp 52064 52071
imp 52072 89
= 7 52060
imp 52074 89
all 52075
imp 52076 89
+ 52065 5
= 720 52078
imp 52079 89
all 52080
imp 52081 89
imp 52082 89
imp 52077 52083
imp 52084 89
imp 52085 119
imp 52073 52086
all 52087
spec 32793 17 32807
spec 52088 1 52089
spec 52058 5 52090
= 592 394
imp 52092 89
all 52093
imp 52094 89
imp 32420 52056
imp 52095 52096
imp 713 43744
all 52098
spec 52099 17 6682
spec 52097 1 52100
mp 21329 52101 6682
mp 32368 52102 6682
mp 42878 52091 52103
mp 43034 52104 6682
subst 32420 1 5 52105 6682
mp 3544 6682 52106
intro 52107
gen 52108
mp 32370 32387 52109
intro 52110
dne 52111
intro 52112
intro 52113
intro 52114
gen 52115
gen 52116
gen 52117
gen 52118
gen 52119
gen 52120
gen 52121
mp 1448 52029 52122
intro 52123
s 3718
+ 52125 1
= 52126 1377
imp 52127 89
all 52128
imp 52129 89
+ 1382 3718
= 51 52131
imp 52132 89
all 52133
imp 52134 89
imp 52135 89
imp 52130 52136
imp 52137 89
imp 44220 52138
imp 1371 52139
all 52140
all 52141
imp 52142 44232
imp 52143 89
imp 52144 89
imp 44213 52145
imp 52146 89
imp 52147 89
all 52148
imp 52149 89
spec 1404 51 6682
s 3692
+ 52152 1
= 52153 44272
imp 52154 89
all 52155
imp 52156 89
+ 44277 3692
= 51 52158
imp 52159 89
all 52160
imp 52161 89
imp 52162 89
imp 52157 52163
imp 52164 89
imp 44270 52165
imp 1371 52166
all 52167
all 52168
imp 52169 44290
imp 52170 89
imp 52171 89
imp 44255 52172
imp 52173 89
spec 52148 51 6682
mp 52169 6682 44381
mp 44255 52176 44363
intro 52177
mp 52171 44364 52178
intro 52179
mp 52174 52175 52180
intro 52181
mp 52150 52151 52182
intro 52183
gen 52184
mp 1407 52124 52185
intro 52186
mp 821 6682 6682
intro 52188
intro 52189
mp 823 6682 52190
intro 52191
dne 52192
mp 820 52193 45626
intro 52194
dne 52195
intro 52196
gen 52197
gen 52198
gen 52199
mp 1352 52187 52200
intro 52201
imp 409 1347
all 52203
all 52204
imp 14546 1347
spec 52204 208 6682
spec 52206 1 52207
mp 14542 52208 14728
gen 52209
intro 52210
all 52206
imp 52204 52212
all 52213
imp 3995 1347
all 52215
ind 52204
mp 52216 52217 14757
spec 1154 1 6682
= 51 1
imp 52220 89
imp 52221 1111
imp 259 52222
spec 225 51 6682
spec 52223 1 52224
mp 206 6682 51324
intro 52226
mp 6715 51317 52227
mp 259 52225 52228
subst 1112 51 1 6682 32823
mp 1112 6682 52230
intro 52231
mp 52221 52229 52232
mp 1111 52219 52233
mp 1121 52234 6682
imp 1120 1312
imp 52236 89
imp 52237 89
all 52238
imp 52239 89
imp 453 1347
spec 52241 1 6682
mp 409 52242 6682
imp 1111 52221
spec 204 51 6682
spec 52244 1 52245
mp 1111 52246 6682
mp 52220 52247 44451
intro 52248
mp 1113 52243 52249
imp 527 89
imp 1120 52251
imp 52252 89
imp 52253 89
all 52254
imp 52255 89
spec 52254 1 6682
imp 2837 3504
spec 1158 5 46303
spec 52258 17 52259
mp 298 52260 6682
mp 2837 52261 6682
mp 446 31491 52262
intro 52263
mp 52237 52257 52264
intro 52265
intro 52266
mp 298 52267 45629
intro 52268
mp 1120 52269 45635
intro 52270
mp 1343 52271 6682
mp 52256 6682 52272
intro 52273
gen 52274
mp 1345 52250 52275
intro 52276
dne 52277
intro 52278
mp 409 6682 6682
intro 52280
intro 52281
mp 1145 6682 52282
intro 52283
dne 52284
mp 409 52279 52285
intro 52286
mp 1111 6682 6682
intro 52288
intro 52289
mp 1145 6682 52290
intro 52291
dne 52292
mp 1111 52287 52293
intro 52294
mp 1146 6682 6682
intro 52296
intro 52297
mp 1148 6682 52298
intro 52299
dne 52300
mp 1146 52295 52301
intro 52302
mp 1148 6682 45626
intro 52304
dne 52305
mp 298 52303 52306
intro 52307
mp 1149 52308 6682
mp 52240 6682 52309
intro 52310
gen 52311
mp 1151 52235 52312
intro 52313
dne 52314
mp 1346 6682 52315
intro 52316
imp 92 89
imp 1120 52318
imp 52319 89
spec 1344 1 6682
spec 92 1 6682
mp 92 31491 52322
intro 52323
mp 52320 52321 52324
intro 52325
mp 1346 6682 52326
intro 52327
mp 1121 52317 52328
intro 52329
dne 52330
mp 1346 6682 52331
intro 52332
* 1106 1
= 52334 5
imp 52335 89
all 52336
imp 52337 89
imp 52338 89
imp 1341 52339
imp 52340 89
spec 1344 1106 6682
mp 1341 6682 6682
spec 102 1106 6682
subst 52338 0 1 6842 52344
mp 52338 52343 52345
intro 52346
mp 52341 52342 52347
intro 52348
mp 1346 6682 52349
intro 52350
mp 207 52333 52351
intro 52352
dne 52353
intro 52354
intro 52355
imp 969 1347
spec 52357 1 6682
mp 453 52358 18759
intro 52359
gen 52360
mp 52204 52356 52361
intro 52362
gen 52363
intro 52364
gen 52365
mp 52214 52218 52366
mp 52205 52211 52367
mp 1348 52202 52368
intro 52369
imp 1334 89
imp 3848 52371
imp 1111 52372
all 52373
s 1106
+ 52375 1
* 1106 1106
= 52376 52377
imp 52378 89
all 52379
imp 52380 89
= 52376 1181
imp 52382 89
all 52383
imp 52384 89
imp 219 52371
imp 1111 52386
all 52387
imp 52388 1341
imp 52385 52389
imp 1330 52390
spec 1325 1106 6682
spec 52391 51 52392
= 44297 1106
spec 1328 0 6682
refl 1106
law 52396
subst 1335 1106 44301 44319 52397
subst 44300 44301 1106 52398 44333
mp 52394 52395 52399
intro 52400
mp 1330 52393 52401
+ 52375 51
= 52403 52377
spec 52379 51 6682
= 52403 1
+ 51 44301
+ 51 52407
= 1 52377
= 52377 1
* 44301 44301
= 52411 1
+ 44301 44301
+ 44301 1
+ 51 246
= 52414 52415
spec 21692 51 21693
spec 52416 44301 52417
* 51 44301
+ 52419 52419
= 52420 1
+ 44301 52419
= 52422 52414
= 52419 1
+ 1167 1167
= 52425 1
+ 51 1167
= 52427 246
refl 52427
law 52429
subst 52428 1167 51 26608 52430
+ 1 1167
= 52425 52432
refl 52425
law 52434
subst 52433 1167 51 26608 52435
subst 52426 52427 44301 52431 52436
spec 26615 51 26621
subst 52424 52425 44301 52437 52438
refl 52422
law 52440
subst 52423 52419 44301 52439 52441
+ 1 52419
= 52420 52443
refl 52420
law 52445
subst 52444 52419 44301 52439 52446
subst 52421 52422 52413 52442 52447
* 44301 1
+ 55 55
= 52449 52450
spec 26634 51 26635
spec 52451 44301 52452
subst 52412 52420 52413 52448 52453
subst 52412 52413 52408 52418 52454
* 44301 1106
= 52456 52449
refl 52456
law 52458
subst 52457 1106 44301 44319 52459
* 1 1106
= 52377 52461
refl 52377
law 52463
subst 52462 1106 44301 44319 52464
subst 52410 52456 52411 52460 52465
subst 52410 52411 52408 52455 52466
subst 52409 52377 52408 52467 52464
+ 52407 51
= 52469 1
+ 44301 51
+ 51 52471
= 52472 246
spec 52416 51 52417
refl 52472
law 52475
subst 52473 52471 52407 52474 52476
+ 52407 1
+ 51 52414
= 52478 52479
spec 21692 44301 21693
spec 52480 51 52481
subst 52470 52472 52408 52477 52482
= 52403 5570
= 52375 1
s 44301
= 1 52471
= 52471 1
s 44326
= 52489 208
refl 52489
law 52491
subst 52490 44326 44301 44328 52492
addS 44301 0
law 52494
subst 52488 52489 52486 52493 52495
refl 52471
law 52497
subst 52487 52471 52486 52496 52498
= 52375 208
refl 52375
law 52501
subst 52500 1106 44301 44319 52502
subst 52485 52486 52471 52499 52503
subst 52485 52471 52407 52474 52504
refl 52403
law 52506
subst 52484 52375 52407 52505 52507
subst 52406 52469 52408 52483 52508
subst 52406 52408 52377 52468 52509
mp 52404 52405 52510
intro 52511
mp 52381 52402 52512
spec 27790 1 27791
spec 27789 51 52514
mp 1111 52515 6682
mp 3848 52516 6682
mp 27784 27785 52517
intro 52518
intro 52519
intro 52520
gen 52521
mp 52374 52513 52522
mp 1341 52370 52523
intro 52524
= 1187 142
imp 52526 89
all 52527
imp 52528 89
= 592 1181
imp 52530 89
all 52531
imp 52532 89
imp 52533 89
imp 52529 52534
imp 52535 89
imp 52536 123
all 52537
imp 52538 1312
imp 1111 52539
all 52540
imp 52541 89
imp 1240 52542
imp 52543 89
imp 1321 52544
imp 52544 1321
imp 52546 89
imp 52545 52547
spec 1310 5 6682
mp 52546 6682 6682
intro 52550
intro 52551
mp 52548 52549 52552
intro 52553
dne 52554
mp 1240 6682 6682
imp 294 52251
imp 1111 52557
spec 52558 1 6682
mp 1111 52559 6682
imp 14744 89
imp 52561 294
spec 1177 5 6682
spec 52562 1 52563
imp 52536 89
all 52565
spec 1228 17 6682
* 313 313
+ 52568 1
= 52569 142
imp 52570 89
all 52571
imp 52572 89
= 592 52568
imp 52574 89
all 52575
imp 52576 89
* 591 591
= 3258 52578
imp 52579 89
all 52580
imp 52581 89
+ 52578 1
= 52583 5
imp 52584 89
all 52585
imp 52586 89
imp 52587 21391
imp 52582 52588
* 183 183
spec 22570 52590 22571
spec 52589 127 52591
mp 52577 52592 6682
= 52569 369
imp 52594 89
all 52595
imp 52596 89
= 52583 1276
imp 52598 89
all 52599
imp 52600 89
= 1277 5
imp 52602 89
all 52603
imp 52604 89
imp 52605 52587
imp 52601 52606
* 593 593
+ 52608 1
= 52609 17
imp 52610 89
all 52611
imp 52612 89
= 52609 5
imp 52614 89
all 52615
imp 52616 89
imp 123 52617
imp 52613 52618
all 52619
* 1 1
spec 140 52590 6682
spec 52620 52621 52622
spec 52607 127 52623
= 52583 69
imp 52625 89
all 52626
imp 52627 89
imp 4272 52628
imp 6623 52629
+ 42596 1
= 52631 163
imp 52632 89
all 52633
imp 52634 89
imp 123 52635
imp 6726 52636
all 52637
= 6124 127
imp 52639 89
all 52640
imp 52641 89
* 1480 17
+ 52643 1
= 52644 163
imp 52645 89
all 52646
imp 52647 89
imp 123 52648
imp 52642 52649
all 52650
all 52651
spec 172 183 6682
spec 52652 1 52653
spec 52638 183 52654
spec 52630 1 52655
imp 136 4272
imp 1249 52657
all 35453
spec 140 183 6682
spec 52659 5 52660
spec 52658 1 52661
mp 3456 52662 6682
= 1187 394
imp 52664 89
all 52665
imp 52666 89
= 3258 1181
imp 52668 89
all 52669
imp 52670 89
imp 52671 89
imp 52667 52672
imp 52673 89
imp 52674 136
spec 52675 1 6682
mp 52536 52676 6682
mp 123 52663 52677
mp 14744 52656 52678
mp 14744 52679 52678
mp 52597 52624 52680
mp 52529 6682 6682
intro 52682
intro 52683
mp 52535 6682 52684
intro 52685
dne 52686
mp 52529 52681 52687
mp 52573 52593 52688
mp 22556 22557 52689
mp 89 6682 52690
intro 52691
gen 52692
mp 52566 52567 52693
intro 52694
dne 52695
intro 52696
mp 1175 52564 52697
mp 219 52560 52698
mp 446 52699 6682
intro 52700
intro 52701
intro 52702
gen 52703
mp 52541 52556 52704
intro 52705
mp 52544 52555 52706
intro 52707
intro 52708
intro 52709
gen 52710
gen 52711
mp 1326 52525 52712
intro 52713
mp 1119 6682 52290
intro 52715
dne 52716
mp 1111 6682 52717
imp 1292 89
all 52719
spec 1228 5 6682
imp 14744 1121
imp 2051 52722
imp 845 52723
spec 1244 5 6682
spec 52724 17 52725
mp 2837 52726 6682
mp 1240 52727 6682
= 695 183
imp 52729 89
all 52730
imp 52731 89
imp 201 14744
imp 52732 52733
spec 21334 208 21335
spec 52734 17 52735
imp 136 18754
spec 190 5 6682
spec 52737 1 52738
imp 52536 136
spec 52740 1 6682
mp 1292 52741 6682
mp 123 52739 52742
mp 188 52736 52743
imp 52536 969
spec 1274 17 6682
mp 2051 52746 49046
spec 52745 1 52747
mp 1292 52748 6682
mp 453 52744 52749
mp 1431 52728 52750
mp 2091 52751 6682
mp 89 6682 52752
intro 52753
gen 52754
mp 52720 52721 52755
intro 52756
dne 52757
intro 52758
intro 52759
intro 52760
gen 52761
mp 1302 52718 52762
intro 52763
intro 52764
mp 1306 6682 52765
mp 1111 52219 6682
mp 1121 52767 6682
imp 52674 123
all 52769
imp 52770 52251
imp 1111 52771
spec 52772 1 6682
spec 1138 1 6682
spec 1137 17 52774
spec 444 5 6682
= 3855 1
subst 45652 59 64 28049 45649
subst 52777 59 17 6682 52778
mp 4912 52776 52779
intro 52780
mp 446 52775 52781
mp 523 41834 21432
mp 38935 52783 20623
intro 52784
mp 1589 52782 52785
mp 206 52786 51324
intro 52787
mp 6715 51317 52788
mp 259 52225 52789
imp 14744 1018
spec 204 5 6682
spec 52791 17 52792
mp 1431 52793 6682
subst 50229 51 1 44451 44457
subst 45652 59 5 52795 45649
subst 1017 59 17 6682 52796
mp 1055 52794 52797
intro 52798
mp 1112 52799 52230
intro 52800
mp 52221 52790 52801
mp 1111 52773 52802
= 1277 142
imp 52804 89
all 52805
imp 52806 89
* 127 127
+ 52808 1
= 52809 394
imp 52810 89
all 52811
imp 52812 89
imp 52813 52675
= 1277 542
imp 52815 89
all 52816
imp 52817 89
= 1187 542
imp 52819 89
all 52820
imp 52821 89
= 6124 1181
imp 52823 89
all 52824
imp 52825 89
imp 52826 89
imp 52822 52827
imp 52828 89
imp 52829 123
imp 52818 52830
all 52831
spec 1296 127 6682
spec 52832 5 52833
spec 52814 1 52834
= 1277 378
imp 52836 89
all 52837
imp 52838 89
= 52809 1001
imp 52840 89
all 52841
imp 52842 89
= 52809 5
imp 52844 89
all 52845
imp 52846 89
imp 22480 52847
imp 52843 52848
* 142 142
+ 52850 1
= 52851 17
imp 52852 89
all 52853
imp 52854 89
= 52851 5
imp 52856 89
all 52857
imp 52858 89
imp 123 52859
imp 52855 52860
all 52861
spec 140 369 6682
spec 52862 69 52863
spec 52849 127 52864
= 25 17
imp 52866 89
all 52867
imp 52868 89
= 52809 905
imp 52870 89
all 52871
imp 52872 89
imp 136 52873
imp 5933 52874
= 162 872
imp 52876 89
all 52877
imp 52878 89
imp 123 52879
imp 6490 52880
all 52881
= 22508 163
imp 52883 89
all 52884
imp 52885 89
imp 123 52886
imp 48470 52887
all 52888
all 52889
spec 172 5 6682
spec 52890 17 52891
spec 52882 5 52892
spec 52875 5 52893
imp 132 89
spec 20764 5 20765
mp 52895 52896 6682
mp 405 52894 52897
spec 107 5 6682
mp 52869 52898 52899
mp 52839 52865 52900
= 69 127
imp 37686 22480
spec 125 69 6682
spec 52903 127 52904
mp 52902 52905 6682
mp 22467 52901 52906
mp 52807 52835 52907
mp 52536 52908 6682
intro 52909
gen 52910
mp 52538 52803 52911
mp 446 52912 52781
mp 89 6682 52913
intro 52914
all 52740
spec 52772 5 6682
mp 1240 52917 6682
= 52809 142
imp 52919 89
all 52920
imp 52921 89
= 52851 394
imp 52923 89
all 52924
imp 52925 89
imp 52674 665
imp 52926 52927
spec 52832 17 52833
spec 52928 1 52929
= 52809 378
imp 52931 89
all 52932
imp 52933 89
= 52851 1001
imp 52935 89
all 52936
imp 52937 89
imp 22480 52859
imp 52938 52939
* 394 394
+ 52941 1
= 52942 17
imp 52943 89
all 52944
imp 52945 89
= 52942 5
imp 52947 89
all 52948
imp 52949 89
imp 123 52950
imp 52946 52951
all 52952
spec 140 1276 6682
spec 52953 69 52954
spec 52940 127 52955
= 52851 905
imp 52957 89
all 52958
imp 52959 89
imp 665 52960
imp 20421 52961
spec 22515 17 22526
spec 52962 5 52963
mp 20689 52964 20724
mp 132 52965 6682
mp 52934 52956 52966
mp 22467 52967 52906
mp 52922 52930 52968
mp 52536 52969 6682
intro 52970
gen 52971
mp 52916 52918 52972
mp 2837 52973 6682
mp 89 6682 52974
intro 52975
mp 215 52915 52976
intro 52977
dne 52978
mp 89 6682 52979
intro 52980
gen 52981
mp 297 6682 52982
intro 52983
dne 52984
intro 52985
mp 409 52986 52285
intro 52987
mp 1111 52988 52293
intro 52989
mp 1146 52990 52301
intro 52991
mp 298 52992 52306
intro 52993
mp 1149 52994 6682
mp 89 6682 52995
intro 52996
gen 52997
mp 1151 52768 52998
intro 52999
dne 53000
intro 53001
dne 53002
intro 53003
mp 1302 6682 6682
intro 53005
intro 53006
mp 1304 6682 53007
intro 53008
dne 53009
mp 1302 53004 53010
intro 53011
mp 1304 6682 52290
intro 53013
dne 53014
mp 1111 53012 53015
intro 53016
mp 1305 53017 6682
intro 53018
mp 1307 52766 53019
intro 53020
gen 53021
mp 1311 52714 53022
intro 53023
spec 1177 1 6682
spec 1176 5 53025
= 695 127
imp 53027 89
all 53028
imp 53029 89
spec 196 17 6682
+ 1181 1
= 53032 127
imp 53033 89
all 53034
imp 53035 89
= 592 52590
imp 53037 89
all 53038
imp 53039 89
+ 52590 1
= 53041 5
imp 53042 89
all 53043
imp 53044 89
imp 53045 4272
imp 53040 53046
* 208 208
spec 52659 53048 52660
spec 53047 17 53049
mp 1289 6682 6682
intro 53051
intro 53052
mp 1291 6682 53053
intro 53054
dne 53055
mp 1289 53050 53056
= 53032 1276
imp 53058 89
all 53059
imp 53060 89
= 53041 52808
imp 53062 89
all 53063
imp 53064 89
imp 52847 53045
imp 53065 53066
= 52569 17
imp 53068 89
all 53069
imp 53070 89
= 52569 5
imp 53072 89
all 53073
imp 53074 89
imp 123 53075
imp 53071 53076
all 53077
spec 140 53048 6682
spec 53078 369 53079
spec 53067 17 53080
= 53041 163
imp 53082 89
all 53083
imp 53084 89
imp 201 53085
imp 1431 53086
+ 43443 1
= 53088 905
imp 53089 89
all 53090
imp 53091 89
imp 123 53092
imp 21329 53093
all 53094
* 591 17
+ 53096 1
= 53097 163
imp 53098 89
all 53099
imp 53100 89
imp 123 53101
imp 1249 53102
all 53103
all 53104
spec 172 208 6682
spec 53105 5 53106
spec 53095 208 53107
spec 53087 5 53108
mp 409 53109 6682
mp 409 53110 6682
mp 53061 53081 53111
mp 1281 53112 6682
mp 53036 53057 53113
mp 53030 53031 53114
intro 53115
mp 1144 53026 53116
intro 53117
intro 53118
gen 53119
gen 53120
gen 53121
mp 1297 53024 53122
intro 53123
imp 1292 453
imp 2051 53125
spec 1271 5 6682
spec 53126 1 53127
mp 1240 53128 6682
mp 1206 53129 6682
intro 53130
gen 53131
intro 53132
gen 53133
mp 1275 53124 53134
intro 53135
imp 302 453
spec 589 5 6682
spec 53137 1 53138
= 1277 17
imp 53140 89
all 53141
imp 53142 89
= 184 1276
imp 53144 89
all 53145
imp 53146 89
= 695 52808
imp 53148 89
all 53149
imp 53150 89
imp 52847 14744
imp 53151 53152
spec 21334 369 21335
spec 53153 5 53154
spec 1267 5 6682
mp 1240 53156 6682
mp 53147 53155 53157
= 1277 369
imp 53159 89
all 53160
imp 53161 89
= 52809 1276
imp 53163 89
all 53164
imp 53165 89
imp 52605 52847
imp 53166 53167
spec 52862 52621 52863
spec 53168 5 53169
= 52809 69
imp 53171 89
all 53172
imp 53173 89
imp 136 53174
imp 132 53175
spec 52890 1 52891
spec 170 5 53177
spec 53176 1 53178
mp 123 53179 6682
mp 123 53180 6682
mp 53162 53170 53181
mp 1199 6682 6682
intro 53183
intro 53184
mp 1205 6682 53185
intro 53186
dne 53187
mp 1199 53182 53188
mp 53143 53158 53189
mp 21324 21325 53190
intro 53191
mp 215 53139 53192
intro 53193
intro 53194
gen 53195
gen 53196
mp 1272 53136 53197
intro 53198
= 40399 369
imp 53200 89
all 53201
imp 53202 89
spec 40417 52621 40419
mp 40407 53204 40451
= 16547 1276
imp 53206 89
all 53207
imp 53208 89
imp 52605 40415
imp 53209 53210
spec 40480 52621 40481
spec 53211 52621 53212
= 16547 69
imp 53214 89
all 53215
imp 53216 89
imp 123 53217
imp 255 53218
imp 1240 53219
spec 16564 1 16565
spec 16563 1 53221
spec 53220 1 53222
mp 1111 53223 6682
spec 16658 1 16659
mp 16656 53225 20403
mp 1111 53226 6682
mp 259 53224 53227
mp 107 53228 40397
mp 53203 53213 53229
= 52621 52621
= 369 1
imp 53232 52605
spec 125 52621 6682
spec 53233 52621 53234
refl 52621
law 53236
mp 53231 53235 53237
mp 1191 53230 53238
mp 53203 53205 53239
intro 53240
gen 53241
mp 1268 53199 53242
intro 53243
= 1251 53096
imp 53245 89
all 53246
imp 53247 89
= 1785 43307
imp 53249 89
all 53250
imp 53251 89
+ 43307 1
= 53253 5
imp 53254 89
all 53255
imp 53256 89
= 1785 5
imp 53258 89
all 53259
imp 53260 89
imp 53257 53261
imp 53252 53262
= 50318 17
imp 53264 89
all 53265
imp 53266 89
= 50318 5
imp 53268 89
all 53269
imp 53270 89
imp 123 53271
imp 53267 53272
all 53273
s 163
spec 140 53275 6682
spec 53274 12350 53276
spec 53263 70 53277
+ 161 51
+ 53279 1
= 53280 53096
imp 53281 89
all 53282
imp 53283 89
= 1251 53279
imp 53285 89
all 53286
imp 53287 89
+ 1783 51
= 1785 53289
imp 53290 89
all 53291
imp 53292 89
+ 53289 1
= 53294 5
imp 53295 89
all 53296
imp 53297 89
imp 53298 53261
imp 53293 53299
+ 163 51
spec 53274 53301 53276
spec 53300 12350 53302
= 53275 53301
= 1250 1
imp 53305 53261
spec 125 53275 6682
spec 53306 53301 53307
+ 51 3692
= 1 53279
= 53279 1
+ 3692 51
+ 2375 1
+ 1 2375
= 53313 53314
spec 15 3692 6682
spec 53315 51 53316
= 53279 5570
refl 53301
law 53319
subst 53318 163 3692 31119 53320
subst 53311 53312 53309 53317 53321
subst 53310 53301 53309 53322 53320
+ 2375 51
= 1 53324
= 53324 1
+ 3692 0
s 53327
+ 2375 0
s 53329
= 53330 208
add0 3692
law 53332
refl 53328
law 53334
subst 53331 53327 3692 53333 53335
addS 3692 0
law 53337
subst 53326 53328 52152 53336 53338
refl 53312
law 53340
subst 53325 53312 52152 53339 53341
= 1250 208
refl 53275
law 53344
subst 53343 163 3692 31119 53345
subst 53305 52152 53312 53342 53346
subst 53305 53312 53309 53317 53347
subst 53305 53309 53301 53323 53348
mp 53304 53308 53349
mp 53288 53303 53350
+ 161 17
+ 53352 1
= 53353 53096
imp 53354 89
all 53355
imp 53356 89
= 53280 53352
imp 53358 89
all 53359
imp 53360 89
+ 1783 127
= 53294 53362
imp 53363 89
all 53364
imp 53365 89
+ 53362 1
= 53367 5
imp 53368 89
all 53369
imp 53370 89
imp 53371 53298
imp 53366 53372
+ 6086 51
+ 53374 1
= 53375 17
imp 53376 89
all 53377
imp 53378 89
= 53375 5
imp 53380 89
all 53381
imp 53382 89
imp 123 53383
imp 53379 53384
all 53385
+ 163 5
spec 140 53301 6682
spec 53386 53387 53388
spec 53373 12350 53389
= 162 161
imp 53391 89
all 53392
imp 53393 89
= 6164 1783
imp 53395 89
all 53396
imp 53397 89
+ 1783 5
= 53294 53399
imp 53400 89
all 53401
imp 53402 89
imp 259 53403
imp 53398 53404
= 6087 6086
imp 53406 89
all 53407
imp 53408 89
+ 6086 17
+ 53410 1
= 53411 23878
imp 53412 89
all 53413
imp 53414 89
imp 123 53415
imp 53409 53416
all 53417
= 18986 127
imp 53419 89
all 53420
imp 53421 89
+ 23879 1
= 53423 150
imp 53424 89
all 53425
imp 53426 89
imp 123 53427
imp 53422 53428
all 53429
all 53430
spec 159 163 6682
spec 53431 163 53432
spec 53418 51 53433
spec 53405 5 53434
spec 107 163 6682
mp 53394 53435 53436
mp 255 53437 6682
mp 53361 53390 53438
= 53387 12350
= 53352 1
imp 53441 53371
spec 125 53387 6682
spec 53442 12350 53443
+ 5 3692
= 1 53096
= 53096 1
* 21666 5
* 17947 17
= 53449 1
+ 1353 163
+ 16545 161
= 53452 1
+ 5 163
+ 17 161
= 53455 25
refl 53454
law 53457
subst 53456 163 3692 31119 53458
+ 1 161
= 53452 53460
refl 53451
law 53462
subst 53461 1353 5 40724 53463
subst 53453 53454 53445 53459 53464
* 17947 1
+ 55 907
= 53466 53467
spec 26634 127 26635
spec 53468 5 53469
subst 53450 53451 53445 53465 53470
= 53096 2005
refl 12350
law 53473
subst 53472 313 21666 21723 53474
subst 53447 53448 53445 53471 53475
subst 53446 12350 53445 53476 53474
+ 3692 5
spec 53315 5 53316
= 53352 42
refl 53387
law 53481
subst 53480 163 3692 31119 53482
subst 53441 53478 53445 53479 53483
subst 53441 53445 12350 53477 53484
mp 53440 53444 53485
mp 53357 53439 53486
mp 53284 53351 53487
mp 53248 53278 53488
= 53253 905
imp 53490 89
all 53491
imp 53492 89
imp 136 53493
imp 6485 53494
= 52644 872
imp 53496 89
all 53497
imp 53498 89
imp 123 53499
imp 8894 53500
all 53501
+ 29614 1
= 53503 163
imp 53504 89
all 53505
imp 53506 89
imp 123 53507
imp 22938 53508
all 53509
all 53510
spec 172 313 6682
spec 53511 17 53512
spec 53502 5 53513
spec 53495 1 53514
mp 1249 53515 6682
mp 123 53516 6682
mp 53101 53489 53517
intro 53518
intro 53519
intro 53520
gen 53521
gen 53522
gen 53523
gen 53524
mp 1262 53244 53525
intro 53526
imp 43162 89
imp 1018 1121
imp 53528 53529
imp 845 53530
spec 1235 5 6682
spec 53531 1 53532
mp 868 53533 6682
= 51 5
spec 52244 5 52245
mp 1240 53536 6682
subst 797 5 51 6682 8006
mp 53535 53537 53538
intro 53539
mp 1231 53534 53540
spec 52791 1 52792
mp 201 53542 6682
mp 202 53541 53543
intro 53544
intro 53545
intro 53546
gen 53547
gen 53548
mp 1245 53527 53549
intro 53550
mp 1117 6682 6682
intro 53552
intro 53553
mp 1119 6682 53554
intro 53555
dne 53556
spec 1116 5 53557
mp 868 53558 6682
mp 1231 53559 6682
mp 119 6682 53560
intro 53561
intro 53562
intro 53563
intro 53564
gen 53565
gen 53566
mp 1236 53551 53567
intro 53568
= 1187 183
imp 53570 89
all 53571
imp 53572 89
= 43613 1181
imp 53574 89
all 53575
imp 53576 89
imp 53577 89
imp 53573 53578
imp 53579 89
imp 53580 89
all 53581
imp 53582 89
imp 1228 53583
all 53584
= 1187 0
imp 53586 89
all 53587
imp 53588 89
= 246 1181
imp 53590 89
all 53591
imp 53592 89
imp 53593 89
imp 53589 53594
imp 53595 89
imp 53596 89
all 53597
imp 53598 89
ind 1228
spec 53597 0 6682
mp 1174 53601 6682
intro 53602
mp 53599 53600 53603
= 1187 591
imp 53605 89
all 53606
imp 53607 89
= 39820 1181
imp 53609 89
all 53610
imp 53611 89
imp 53612 89
imp 53608 53613
imp 53614 89
imp 53615 89
all 53616
imp 53617 89
imp 1292 53618
spec 1224 5 6682
spec 53619 1 53620
mp 1206 53621 6682
mp 1222 6682 53622
intro 53623
gen 53624
mp 1227 6682 53625
intro 53626
dne 53627
intro 53628
gen 53629
mp 53585 53604 53630
mp 1229 53569 53631
intro 53632
= 53032 183
imp 53634 89
all 53635
imp 53636 89
* 28222 28222
= 43613 53638
imp 53639 89
all 53640
imp 53641 89
imp 53642 89
imp 53637 53643
imp 53644 89
spec 1220 208 6682
* 1375 1375
= 7 53647
imp 53648 89
all 53649
imp 53650 89
imp 53651 89
imp 53045 53652
imp 53653 89
= 8 52590
imp 53655 89
all 53656
imp 53657 89
= 1181 1
imp 53658 53659
imp 53045 53660
spec 229 53048 6682
spec 53661 6 53662
= 1212 5
imp 53664 89
all 53665
imp 53666 89
imp 53667 89
imp 53668 3817
spec 1177 6 6682
spec 53669 53048 53670
mp 53578 53671 6682
mp 53637 53663 53672
mp 1203 6682 6682
intro 53674
intro 53675
mp 1205 6682 53676
intro 53677
dne 53678
mp 1203 53673 53679
spec 1194 208 6682
subst 53654 53048 6 53680 53681
mp 53645 53646 53682
intro 53683
mp 1222 6682 53684
intro 53685
spec 1220 1 6682
= 25 183
imp 53688 89
all 53689
imp 53690 89
imp 136 52605
imp 1281 53692
= 52809 17
imp 53694 89
all 53695
imp 53696 89
imp 123 52847
imp 53697 53698
all 53699
spec 140 52621 6682
spec 53700 5 53701
spec 53693 6 53702
mp 1199 53703 53188
spec 117 5 6682
mp 53691 53704 53705
mp 53573 6682 53706
mp 53577 53707 6682
intro 53708
mp 53580 53687 53709
intro 53710
mp 1222 6682 53711
intro 53712
mp 53578 53686 53713
intro 53714
dne 53715
intro 53716
gen 53717
gen 53718
mp 1225 53633 53719
intro 53720
spec 107 52621 6682
mp 1191 6682 53722
spec 1185 1 6682
mp 1185 53723 53724
intro 53725
gen 53726
mp 1195 53721 53727
intro 53728
s 52621
+ 1 1
+ 53730 53731
= 53732 53048
spec 1183 53731 6682
+ 5 5
+ 1179 53735
= 53736 1
+ 1 52621
+ 1 53738
+ 51 53739
= 1 1181
* 246 246
* 17682 17682
= 53743 1
+ 246 53738
spec 21692 1 21693
spec 21691 53738 53746
* 1 246
+ 26613 53748
* 51 17682
* 5 17682
+ 53750 53751
= 53752 1
+ 246 53748
+ 17682 53751
= 53755 21690
= 53751 1
+ 52 52621
+ 41539 369
+ 1 369
= 53759 53760
refl 53758
law 53762
subst 53761 52 1 41557 53763
spec 41564 1 41565
subst 53757 53758 53738 53764 53765
refl 53754
law 53767
subst 53756 53748 53738 53766 53768
+ 1 53751
= 53752 53770
= 53750 1
+ 1167 1353
= 53773 1
+ 51 55
+ 51 1353
= 53776 246
refl 53775
law 53778
subst 53777 55 1 40442 53779
+ 1 1353
= 53773 53781
refl 26614
law 53783
subst 53782 1167 51 26608 53784
subst 53774 53775 246 53780 53785
spec 26615 1 26621
subst 53772 26614 246 53786 53787
refl 53749
law 53789
subst 53771 26613 246 53788 53790
subst 53753 53754 53745 53769 53791
spec 26634 1 26635
spec 26633 246 53793
subst 53744 53749 53745 53792 53794
subst 53744 53745 53740 53747 53795
* 246 208
* 17682 6
= 53798 26631
refl 53797
law 53800
subst 53799 208 246 40449 53801
* 1 6
= 1181 53803
refl 53048
law 53805
subst 53804 208 246 40449 53806
subst 53659 53797 53742 53802 53807
subst 53659 53742 53740 53796 53808
subst 53741 53048 53740 53809 53806
+ 51 52621
+ 53811 53731
+ 51 369
+ 53813 53735
= 53814 1
+ 52621 53731
+ 51 53816
+ 369 53735
+ 51 53818
= 53819 246
= 53818 1
+ 52621 1
+ 1 53822
+ 369 5
+ 5 53824
= 53825 8
= 1187 53760
spec 15 52621 6682
spec 53827 1 53828
refl 53823
law 53830
subst 53826 53822 53738 53829 53831
+ 369 8
+ 5 1187
= 53833 53834
+ 1276 8
+ 5 1277
= 53836 53837
all 53838
spec 34 52621 6682
spec 53839 1 53840
spec 53835 1 53841
subst 53821 53823 53739 53832 53842
refl 53817
law 53844
subst 53820 53816 53739 53843 53845
+ 53813 1
+ 51 1187
= 53847 53848
spec 21692 52621 21693
spec 53849 53731 53850
subst 53815 53817 53740 53846 53851
+ 1 53735
= 53736 53853
= 1179 1
+ 52621 51
spec 53827 51 53828
+ 369 51
= 1 53858
= 53858 1
+ 52621 0
s 53861
+ 369 0
s 53863
= 53864 208
add0 52621
law 53866
refl 53862
law 53868
subst 53865 53861 52621 53867 53869
addS 52621 0
law 53871
subst 53860 53862 53730 53870 53872
refl 53856
law 53874
subst 53859 53856 53730 53873 53875
subst 53855 53856 53811 53857 53876
refl 53732
law 53878
subst 53854 53730 53811 53877 53879
subst 53737 53812 53740 53852 53880
subst 53737 53740 53048 53810 53881
mp 53733 53734 53882
intro 53883
gen 53884
mp 1186 53729 53885
intro 53886
mp 201 6682 22621
intro 53888
dne 53889
intro 53890
gen 53891
gen 53892
mp 1178 53887 53893
intro 53894
+ 1161 0
= 53896 0
spec 1164 0 6682
= 53896 1
= 53896 21157
mul0 0
law 53901
refl 53896
law 53903
subst 53900 1161 0 53902 53904
subst 53899 21156 0 18339 53905
mp 53897 53898 53906
intro 53907
mp 1166 6682 53908
= 44306 1167
spec 1169 0 6682
= 44306 1
= 1 1167
refl 1167
law 53914
subst 53913 1167 51 26608 53915
subst 53912 51 1167 53916 44310
mp 53910 53911 53917
intro 53918
mp 1171 53909 53919
intro 53920
mp 1174 53895 53921
intro 53922
= 31107 17
spec 37769 59 6682
* 394 69
= 53926 1
* 22507 5
= 53928 1
= 53928 64
refl 31106
law 53931
subst 53930 905 127 6682 53932
subst 53929 268 17 6682 53933
= 1 53928
spec 38577 1 38583
subst 53935 31106 31107 53936 53932
subst 53927 31106 17 53934 53937
mp 53924 53925 53938
intro 53939
mp 37771 6682 53940
intro 53941
gen 53942
mp 271 6682 53943
intro 53944
dne 53945
mp 3494 6682 53946
intro 53947
gen 53948
mp 271 6682 53949
intro 53950
dne 53951
intro 53952
intro 53953
gen 53954
gen 53955
gen 53956
mp 1160 53923 53957
intro 53958
spec 1133 1 6682
mp 1111 53960 6682
mp 1121 53961 6682
imp 453 89
imp 1111 53963
imp 53964 89
imp 53965 89
imp 446 53966
imp 53967 89
imp 53968 89
all 53969
imp 53970 89
spec 53969 1 6682
spec 1137 5 52774
mp 298 53973 6682
spec 16658 5 16659
mp 16656 53975 20403
mp 1240 53976 6682
mp 255 29985 53977
mp 29984 53978 29991
intro 53979
mp 1135 53974 53980
mp 206 53981 51324
intro 53982
mp 6715 51317 53983
mp 259 52225 53984
mp 52221 53985 52232
mp 1111 6682 53986
spec 225 1 6682
spec 224 5 53988
mp 1135 39351 53980
mp 219 53989 53990
mp 1122 53991 6682
mp 409 53987 53992
intro 53993
mp 1146 45624 53994
intro 53995
mp 1149 53972 53996
intro 53997
intro 53998
mp 1122 6682 6682
intro 54000
intro 54001
mp 1124 6682 54002
intro 54003
dne 54004
mp 1122 53999 54005
intro 54006
mp 1113 6682 6682
intro 54008
intro 54009
mp 1124 6682 54010
intro 54011
dne 54012
mp 1113 54007 54013
intro 54014
mp 1125 6682 6682
intro 54016
intro 54017
mp 1127 6682 54018
intro 54019
dne 54020
mp 1125 54015 54021
intro 54022
mp 1127 6682 45626
intro 54024
dne 54025
mp 298 54023 54026
intro 54027
mp 1128 54028 6682
mp 53971 6682 54029
intro 54030
gen 54031
mp 1130 53962 54032
intro 54033
dne 54034
intro 54035
intro 54036
gen 54037
mp 1155 53959 54038
intro 54039
all 3976
imp 54041 89
= 128 163
imp 54043 89
all 54044
imp 54045 89
= 143 161
imp 54047 89
all 54048
imp 54049 89
imp 22484 665
imp 54050 54051
spec 21291 70 21292
spec 54052 5 54053
= 143 905
imp 54055 89
all 54056
imp 54057 89
imp 259 54058
spec 289 17 6682
spec 54059 1 54060
mp 259 54061 52228
mp 54046 54054 54062
spec 40507 5 40508
mp 865 54064 6682
mp 54042 54063 54065
intro 54066
= 163 268
subst 54068 1 0 6682 48026
subst 40506 21074 0 24157 54069
subst 48024 70 5 6682 48026
subst 1017 70 0 54070 54071
mp 796 6682 54072
intro 54073
mp 207 54067 54074
mp 132 6682 54075
intro 54076
gen 54077
mp 867 6682 54078
intro 54079
dne 54080
intro 54081
intro 54082
gen 54083
gen 54084
mp 1143 54040 54085
intro 54086
mp 206 6682 39378
intro 54088
intro 54089
intro 54090
gen 54091
gen 54092
mp 1139 54087 54093
intro 54094
imp 797 89
imp 54096 89
imp 1113 54097
imp 54098 89
imp 54099 89
imp 446 54100
imp 54101 89
imp 54102 89
all 54103
imp 54104 89
spec 54103 1 6682
mp 1122 54008 6682
intro 54107
mp 1125 45624 54108
intro 54109
mp 1128 54106 54110
intro 54111
mp 54105 6682 54112
intro 54113
dne 54114
intro 54115
intro 54116
gen 54117
mp 1117 52288 54118
intro 54119
mp 1120 6682 54120
intro 54121
dne 54122
intro 54123
intro 54124
gen 54125
mp 1134 54095 54126
intro 54127
mp 446 6682 6682
intro 54129
intro 54130
mp 823 6682 54131
intro 54132
dne 54133
intro 54134
gen 54135
gen 54136
gen 54137
mp 1105 54128 54138
intro 54139
subst 38902 48 5 6682 38899
subst 1017 48 0 38903 54141
mp 796 6682 54142
intro 54143
gen 54144
mp 1098 6682 54145
intro 54146
dne 54147
intro 54148
gen 54149
mp 1101 54140 54150
intro 54151
imp 20689 44403
imp 6619 1089
all 54154
spec 1092 5 6682
spec 54155 5 54156
spec 54153 1 54157
mp 52869 54158 52899
gen 54159
gen 54160
mp 1095 54152 54161
intro 54162
= 25 313
imp 54164 89
all 54165
imp 54166 89
imp 54167 1089
all 54168
all 54169
imp 1092 54170
all 54171
imp 32336 1089
all 54173
all 54174
ind 1092
imp 446 752
all 54177
imp 54178 89
imp 92 54179
imp 54180 89
imp 54181 89
imp 298 54182
imp 54183 89
spec 1087 1 6682
imp 50229 89
all 54186
imp 54187 89
imp 446 446
imp 298 54189
all 54190
imp 54191 89
imp 54188 54192
imp 54193 89
imp 54194 89
imp 868 54195
imp 54196 89
mp 32336 34950 6682
subst 797 5 0 54198 8006
spec 760 1 6682
subst 54197 0 5 54199 54200
mp 54184 54185 54201
intro 54202
intro 54203
gen 54204
gen 54205
mp 54175 54176 54206
imp 776 1114
= 779 17
imp 54209 89
all 54210
imp 54211 89
imp 54212 89
imp 453 54213
imp 54214 89
imp 523 54215
imp 54216 89
imp 54208 54217
imp 54218 89
imp 54219 89
all 54220
spec 814 1 6682
spec 813 5 54222
imp 1080 89
all 54224
imp 54225 89
imp 958 89
all 54227
imp 20072 1089
imp 6060 1089
all 54230
spec 54231 1 6682
spec 54229 17 54232
= 7 591
imp 54234 89
all 54235
imp 54236 89
spec 282 1 6682
spec 281 127 54238
= 128 591
imp 54240 89
all 54241
imp 54242 89
spec 29448 313 29449
mp 54216 6682 6682
intro 54245
intro 54246
mp 54218 6682 54247
intro 54248
dne 54249
mp 523 54250 38946
mp 54214 54251 22840
intro 54252
dne 54253
mp 453 54244 54254
mp 54243 54255 6682
mp 54237 54239 54256
mp 393 54233 54257
imp 44430 89
all 54259
imp 54260 89
spec 54259 1 6682
= 17 127
imp 2226 54263
+ 874 127
= 54265 142
imp 54266 89
all 54267
imp 54268 89
imp 54269 89
imp 1000 54270
imp 54271 89
imp 4234 54272
imp 54273 89
imp 54264 54274
imp 54275 89
imp 2360 298
imp 527 54277
all 54278
imp 54279 89
imp 398 54280
imp 54281 89
imp 54282 89
imp 446 54283
imp 54284 89
imp 54285 44430
imp 54276 54286
= 5 142
imp 2470 54288
+ 2271 17
= 54290 394
imp 54291 89
all 54292
imp 54293 89
imp 54294 89
imp 713 54295
imp 54296 89
imp 6081 54297
imp 54298 89
imp 54289 54299
imp 54300 89
imp 446 45803
all 54302
imp 54303 89
imp 2360 54304
imp 54305 89
imp 54306 89
imp 298 54307
imp 54308 89
imp 2863 54277
all 54310
imp 54311 89
imp 398 54312
imp 54313 89
imp 54314 89
imp 2360 54315
imp 54316 89
imp 54309 54317
imp 54301 54318
all 54319
imp 2879 1055
= 23835 127
imp 54322 89
all 54323
imp 54324 89
imp 54325 89
imp 1531 54326
imp 54327 89
imp 5844 54328
imp 54329 89
imp 54321 54330
imp 54331 89
imp 446 35871
all 54333
imp 54334 89
imp 2863 54335
imp 54336 89
imp 54337 89
imp 298 54338
imp 54339 89
imp 2462 825
all 54341
imp 54342 89
imp 446 54343
imp 54344 89
imp 54345 89
imp 2863 54346
imp 54347 89
imp 54340 54348
imp 54332 54349
all 54350
all 54351
spec 1085 127 6682
spec 54352 17 54353
spec 54320 5 54354
spec 54287 1 54355
mp 1072 54356 6682
mp 958 54357 6682
mp 1080 54262 54358
intro 54359
mp 54261 6682 54360
intro 54361
gen 54362
mp 54228 54258 54363
intro 54364
dne 54365
mp 54226 6682 54366
intro 54367
gen 54368
mp 54221 54223 54369
intro 54370
dne 54371
mp 1089 6682 54372
intro 54373
subst 54197 0 5 29991 54200
mp 54184 54185 54375
intro 54376
mp 1089 6682 54377
intro 54378
mp 1135 54374 54379
intro 54380
dne 54381
intro 54382
gen 54383
gen 54384
intro 54385
gen 54386
mp 54172 54207 54387
mp 1093 54163 54388
intro 54389
imp 398 54277
all 54391
imp 54392 89
imp 398 54393
imp 54394 89
imp 54395 89
imp 527 54396
imp 54397 89
imp 54398 44430
imp 446 54277
all 54400
imp 54401 89
imp 398 54402
imp 54403 89
imp 54404 89
imp 298 54405
imp 54406 89
imp 44414 54407
all 54408
spec 836 17 6682
spec 54409 127 54410
spec 54399 1 54411
+ 142 874
= 883 54413
imp 54414 89
all 54415
imp 54416 89
imp 54417 89
all 54418
imp 54419 89
+ 142 19935
+ 394 2271
= 54421 54422
imp 54423 89
all 54424
imp 54425 89
imp 54426 89
all 54427
imp 54428 89
imp 54285 54398
imp 54429 54430
+ 394 5884
+ 127 2517
= 54432 54433
imp 54434 89
all 54435
imp 54436 89
imp 54437 89
all 54438
imp 54439 89
imp 398 45803
all 54441
imp 54442 89
imp 2360 54443
imp 54444 89
imp 54445 89
imp 527 54446
imp 54447 89
imp 54448 54309
imp 54440 54449
all 54450
+ 142 20356
+ 127 2924
= 54452 54453
imp 54454 89
all 54455
imp 54456 89
imp 54457 89
all 54458
imp 54459 89
imp 527 35871
all 54461
imp 54462 89
imp 2863 54463
imp 54464 89
imp 54465 89
imp 446 54466
imp 54467 89
imp 54468 54340
imp 54460 54469
all 54470
all 54471
spec 963 127 6682
spec 54472 5 54473
spec 54451 17 54474
spec 54431 1 54475
imp 2226 777
= 23020 142
imp 54478 89
all 54479
imp 54480 89
imp 54481 89
imp 1010 54482
imp 54483 89
imp 4234 54484
imp 54485 89
imp 54477 54486
imp 54487 89
+ 17 19935
= 54489 54422
imp 54490 89
all 54491
imp 54492 89
imp 54493 89
all 54494
imp 54495 89
imp 54488 54496
+ 542 268
= 856 54498
imp 54499 89
all 54500
imp 54501 89
imp 54502 89
all 54503
imp 54504 89
imp 22975 54505
all 54506
spec 1052 17 6682
spec 54507 127 54508
spec 54497 5 54509
mp 1072 54510 6682
mp 54420 54476 54511
mp 958 54512 6682
mp 950 54412 54513
intro 54514
intro 54515
gen 54516
gen 54517
gen 54518
gen 54519
mp 1086 54390 54520
intro 54521
imp 3968 89
all 54523
imp 38850 89
all 54525
imp 54526 89
imp 255 54527
imp 54528 89
imp 987 54529
imp 54530 89
imp 54531 89
all 54532
imp 54533 89
spec 995 17 6682
spec 54534 5 54535
+ 394 907
= 906 54537
imp 54538 89
all 54539
imp 54540 89
imp 54541 89
all 54542
imp 54543 89
spec 54542 1 6682
+ 5 70
+ 127 21074
= 54546 54547
spec 1044 0 6682
= 856 1
+ 163 17
= 54551 1
* 127 0
+ 142 54553
= 1 54554
= 54554 1
= 54554 143
refl 54547
law 54558
subst 54557 21074 0 24157 54559
subst 54556 21707 127 21713 54560
subst 54555 54547 127 54561 54559
imp 776 44422
+ 268 17
= 54564 142
imp 54565 89
all 54566
imp 54567 89
imp 54568 89
imp 1431 54569
imp 54570 89
imp 523 54571
imp 54572 89
imp 54563 54573
imp 54574 89
imp 38957 89
imp 23005 3958
imp 54576 54577
spec 23034 1 23063
spec 54578 5 54579
mp 3968 54580 6682
mp 54575 54581 6682
subst 54552 127 54547 54562 54582
+ 2005 5
= 1 54551
= 54551 42
refl 799
law 54587
subst 54586 70 2005 40510 54588
subst 54585 799 54584 54589 54588
+ 5 2005
spec 18952 2005 18953
= 856 25
refl 54546
law 54594
subst 54593 70 2005 40510 54595
subst 54550 54591 54584 54592 54596
subst 54550 54584 799 54590 54597
subst 54550 799 54547 54583 54598
mp 54548 54549 54599
intro 54600
mp 1046 54545 54601
intro 54602
mp 54544 6682 54603
intro 54604
gen 54605
mp 54524 54536 54606
intro 54607
dne 54608
intro 54609
gen 54610
gen 54611
gen 54612
mp 1053 54522 54613
intro 54614
imp 23005 974
imp 22992 54616
imp 389 54617
imp 23031 1015
imp 23018 54619
imp 4234 54620
all 54621
imp 23057 21954
imp 23045 54623
imp 523 54624
all 54625
all 54626
spec 1034 127 6682
spec 54627 17 54628
spec 54622 5 54629
spec 54618 1 54630
mp 523 54631 38946
mp 981 54632 6682
mp 790 54633 6682
mp 765 54634 22832
intro 54635
dne 54636
mp 763 6682 54637
intro 54638
mp 778 6682 6682
intro 54640
intro 54641
mp 789 6682 54642
intro 54643
dne 54644
mp 776 54645 6682
spec 3 1 6682
= 378 2005
subst 54648 17 0 6682 29484
subst 37686 3996 0 38905 54649
subst 22697 69 0 54650 22699
subst 22680 2 1 54647 54651
subst 22680 1 127 54646 54652
mp 763 6682 54653
intro 54654
mp 1589 54639 54655
intro 54656
dne 54657
intro 54658
intro 54659
gen 54660
gen 54661
gen 54662
gen 54663
mp 1041 54615 54664
intro 54665
mp 523 38934 6682
= 475 142
imp 54668 89
imp 1060 54669
imp 54670 89
= 1061 394
imp 54672 89
all 54673
imp 54674 89
imp 54675 89
imp 1060 54676
imp 54677 89
imp 1000 54673
imp 54679 89
= 5992 542
imp 54681 89
imp 5991 54682
imp 54683 89
imp 1055 89
imp 18948 54685
= 37708 542
imp 54687 89
imp 5991 54688
imp 54689 89
imp 39428 1018
imp 54691 89
imp 54690 54692
imp 38974 54693
spec 38999 1 39045
spec 54694 17 54695
mp 38969 54696 6682
mp 54680 54697 6682
mp 1055 6682 6682
intro 54699
intro 54700
mp 54686 54698 54701
intro 54702
dne 54703
subst 54684 5 17 54704 6682
intro 54705
mp 1000 6682 6682
mp 54672 54707 6682
intro 54708
mp 54680 54706 54709
mp 1006 6682 54710
intro 54711
gen 54712
mp 54674 6682 54713
intro 54714
dne 54715
intro 54716
mp 54675 6682 6682
intro 54718
intro 54719
mp 54677 6682 54720
intro 54721
dne 54722
mp 54675 54717 54723
intro 54724
mp 1060 6682 6682
intro 54726
intro 54727
mp 54677 6682 54728
intro 54729
dne 54730
mp 1060 54725 54731
intro 54732
imp 1054 54288
imp 389 54678
imp 54735 89
imp 54734 54736
mp 54735 6682 6682
intro 54738
intro 54739
mp 54737 6682 54740
intro 54741
dne 54742
mp 389 54743 6682
mp 54678 54733 54744
intro 54745
mp 971 54746 39086
intro 54747
mp 969 54748 39094
intro 54749
mp 974 54750 6682
mp 54671 6682 54751
intro 54752
gen 54753
mp 976 54667 54754
intro 54755
dne 54756
intro 54757
intro 54758
intro 54759
gen 54760
gen 54761
gen 54762
gen 54763
mp 1035 54666 54764
intro 54765
imp 4272 259
imp 42685 54767
spec 16649 183 16650
spec 54768 142 54769
spec 16665 17 16666
mp 38940 54771 20829
mp 32983 54770 54772
intro 54707
intro 54774
mp 1005 6682 54775
intro 54776
dne 54777
mp 1000 54773 54778
mp 4234 25409 54779
= 142 17
imp 1016 89
imp 54781 54782
imp 54783 89
= 592 6
imp 54785 89
all 54786
imp 54787 89
* 208 142
+ 54789 127
= 54790 542
imp 54791 89
imp 54788 54792
imp 54793 89
* 208 17
+ 54795 5
= 54796 542
imp 54797 89
imp 188 54798
imp 54799 89
imp 6123 24319
imp 12415 54801
spec 229 142 6682
spec 54802 17 54803
* 6 127
+ 54805 17
= 54806 549
+ 58 142
= 54808 549
imp 54809 393
imp 54807 54810
imp 52732 54811
+ 3089 127
= 54813 720
+ 3208 394
= 54815 720
imp 54816 219
imp 54814 54817
imp 32445 54818
all 54819
= 3258 591
imp 54821 89
all 54822
imp 54823 89
+ 12350 142
= 54825 1414
= 617 1414
imp 54827 219
imp 54826 54828
imp 54824 54829
all 54830
all 54831
= 599 1878
= 602 1878
imp 54834 219
imp 54833 54835
imp 597 54836
all 54837
all 54838
all 54839
= 599 2228
= 602 2228
imp 54842 219
imp 54841 54843
imp 597 54844
all 54845
all 54846
all 54847
all 54848
spec 611 542 6682
spec 54849 1 54850
spec 54840 5 54851
spec 54832 127 54852
spec 54820 17 54853
spec 54812 142 54854
mp 188 54855 6682
mp 54797 54856 6682
mp 54791 54857 6682
mp 48470 54804 54858
= 3258 183
imp 54860 89
all 54861
imp 54862 89
* 6 394
+ 54864 142
= 54865 549
+ 58 17
= 54867 549
imp 54868 6123
imp 54866 54869
imp 54863 54870
= 6124 313
imp 54872 89
all 54873
imp 54874 89
+ 3089 394
= 54876 720
+ 3208 127
= 54878 720
imp 54879 219
imp 54877 54880
imp 54875 54881
all 54882
= 3238 591
imp 54884 89
all 54885
imp 54886 89
+ 12350 542
= 54888 1414
imp 54889 54828
imp 54887 54890
all 54891
all 54892
spec 54840 127 54851
spec 54893 5 54894
spec 54883 142 54895
spec 54871 17 54896
mp 54788 54897 6682
mp 54791 54898 6682
mp 54797 54899 6682
mp 6722 54859 54900
mp 54781 6682 54901
+ 54789 5
= 54790 54903
= 17329 42
imp 54905 54781
spec 42333 5 42334
spec 54906 54789 54907
= 54865 1
= 54806 54867
subst 2762 142 17 54901 10867
refl 54796
law 54912
subst 54910 17 142 54911 54913
= 1 54806
subst 54915 54796 542 6682 54913
subst 42267 54796 54903 54914 54916
subst 54909 542 54903 54917 6682
mp 54904 54908 54918
mp 1016 54902 54919
intro 54920
intro 54921
mp 54797 6682 6682
intro 54923
intro 54924
mp 54799 6682 54925
intro 54926
dne 54927
mp 54797 54922 54928
intro 54929
mp 188 6682 6682
intro 54931
intro 54932
mp 54799 6682 54933
intro 54934
dne 54935
mp 188 54930 54936
intro 54937
+ 1719 17
= 54939 549
imp 54940 89
imp 14744 54941
imp 54942 89
subst 54943 394 208 6682 6682
mp 54800 54938 54944
intro 54945
mp 54791 6682 6682
intro 54947
intro 54948
mp 54793 6682 54949
intro 54950
dne 54951
mp 54791 54946 54952
intro 54953
mp 54788 6682 6682
intro 54955
intro 54956
mp 54793 6682 54957
intro 54958
dne 54959
mp 54788 54954 54960
intro 54961
+ 35536 142
= 54963 549
imp 54964 89
imp 21391 54965
imp 54966 89
subst 54967 394 208 6682 6682
mp 54794 54962 54968
mp 54784 6682 54969
intro 54970
gen 54971
mp 25408 54780 54972
intro 54973
dne 54974
intro 54975
intro 54976
gen 54977
gen 54978
gen 54979
gen 54980
gen 54981
gen 54982
mp 1028 54766 54983
intro 54984
= 762 142
imp 54986 89
imp 453 54987
imp 54988 89
imp 54989 89
all 54990
imp 54991 89
imp 54992 89
all 54993
imp 54994 89
imp 259 54995
spec 774 5 6682
spec 54996 1 54997
mp 259 54998 52228
imp 54524 89
imp 22538 89
all 55001
imp 55002 89
spec 55001 5 6682
imp 974 22992
imp 1015 23018
all 55006
imp 21954 23045
all 55008
all 55009
spec 985 127 6682
spec 55010 17 55011
spec 55007 5 55012
spec 55005 1 55013
mp 766 55014 6682
mp 981 55004 55015
intro 55016
mp 55003 6682 55017
intro 55018
gen 55019
mp 768 6682 55020
intro 55021
dne 55022
mp 55000 6682 55023
intro 55024
gen 55025
mp 771 54999 55026
intro 55027
dne 55028
mp 994 6682 55029
intro 55030
+ 21146 1
= 55032 17
imp 55033 89
imp 409 55034
imp 55035 89
imp 55036 89
all 55037
imp 55038 89
imp 259 55039
imp 55040 89
imp 3677 55041
imp 55042 89
spec 992 0 6682
dne 29492
intro 55045
mp 55040 39641 55046
intro 55047
mp 55043 55044 55048
intro 55049
mp 994 6682 55050
intro 55051
mp 207 55031 55052
intro 55053
dne 55054
gen 55055
gen 55056
mp 996 54985 55057
intro 55058
imp 201 259
imp 3813 55060
spec 16649 208 16650
spec 55061 17 55062
spec 16665 1 16666
mp 112 55064 8814
mp 250 55063 55065
mp 453 55066 22843
mp 523 41834 55067
mp 38935 55068 20623
intro 55069
dne 55070
intro 55071
mp 965 6682 55072
spec 975 1 6682
mp 766 55074 6682
intro 55075
intro 55076
mp 978 55073 55077
intro 55078
intro 55079
gen 55080
gen 55081
gen 55082
gen 55083
mp 986 55059 55084
intro 55085
+ 127 69
+ 0 70
= 55087 55088
imp 55089 89
all 55090
imp 55091 89
imp 55092 89
all 55093
imp 55094 89
spec 870 1 6682
spec 869 5 55096
+ 142 69
= 55098 55088
imp 55099 89
all 55100
imp 55101 89
imp 55102 89
all 55103
imp 55104 89
+ 142 70
= 55087 55106
imp 55107 89
all 55108
imp 55109 89
imp 55110 89
all 55111
imp 55112 89
+ 142 163
+ 394 268
= 55114 55115
imp 55116 89
all 55117
imp 55118 89
imp 55119 89
all 55120
imp 55121 89
+ 394 163
+ 17 268
= 55123 55124
imp 55125 89
all 55126
imp 55127 89
imp 55128 89
all 55129
imp 55130 89
= 55114 55124
imp 55132 89
all 55133
imp 55134 89
imp 55135 89
all 55136
imp 55137 89
imp 55131 55138
imp 55122 55139
+ 394 905
= 55141 917
imp 55142 89
all 55143
imp 55144 89
imp 55145 89
all 55146
imp 55147 89
= 55141 908
imp 55149 89
all 55150
imp 55151 89
imp 55152 89
all 55153
imp 55154 89
imp 915 55155
imp 55148 55156
all 55157
spec 903 1 6682
spec 902 5 55159
spec 55158 17 55160
spec 55140 0 55161
+ 127 70
= 55098 55163
imp 55164 89
all 55165
imp 55166 89
imp 55167 89
all 55168
imp 55169 89
= 856 55115
imp 55171 89
all 55172
imp 55173 89
imp 55174 89
all 55175
imp 55176 89
imp 55131 55177
spec 927 1 6682
spec 926 17 55179
spec 55178 5 55180
+ 394 19935
+ 17 2271
= 55182 55183
imp 55184 89
all 55185
imp 55186 89
imp 55187 89
all 55188
imp 55189 89
imp 55190 55131
imp 49684 55191
= 268 542
imp 55193 89
all 55194
imp 55195 89
+ 127 5884
+ 17 2517
= 55197 55198
imp 55199 89
all 55200
imp 55201 89
imp 55202 89
all 55203
imp 55204 89
imp 55205 915
imp 55196 55206
all 55207
spec 937 1 6682
spec 936 127 55209
spec 55208 17 55210
spec 55192 5 55211
mp 947 6682 6682
intro 55213
intro 55214
mp 949 6682 55215
intro 55216
dne 55217
mp 527 6682 6682
intro 55219
intro 55220
mp 946 55218 55221
intro 55222
dne 55223
mp 527 55212 55224
mp 882 55225 6682
mp 55170 55181 55226
mp 55113 55162 55227
spec 940 1 6682
spec 939 17 55229
mp 949 6682 54131
intro 55231
dne 55232
mp 446 55230 55233
mp 55105 55228 55234
mp 55095 55097 55235
mp 298 6682 55236
mp 527 6682 55224
imp 2360 446
imp 398 55239
all 55240
imp 55241 89
imp 49684 55242
imp 55243 89
imp 55244 89
imp 2833 55245
mp 55244 6682 6682
intro 55247
intro 55248
mp 55246 6682 55249
intro 55250
dne 55251
mp 55241 6682 6682
intro 55253
intro 55254
mp 55243 55252 55255
intro 55256
dne 55257
spec 55240 1 55258
+ 394 69
= 55260 55088
imp 55261 89
all 55262
imp 55263 89
imp 55264 89
all 55265
imp 55266 89
spec 869 127 55096
= 55260 55106
imp 55269 89
all 55270
imp 55271 89
imp 55272 89
all 55273
imp 55274 89
+ 542 163
= 55276 55115
imp 55277 89
all 55278
imp 55279 89
imp 55280 89
all 55281
imp 55282 89
= 55276 55124
imp 55284 89
all 55285
imp 55286 89
imp 55287 89
all 55288
imp 55289 89
imp 55131 55290
imp 55283 55291
+ 549 905
= 55293 917
imp 55294 89
all 55295
imp 55296 89
imp 55297 89
all 55298
imp 55299 89
= 55293 908
imp 55301 89
all 55302
imp 55303 89
imp 55304 89
all 55305
imp 55306 89
imp 915 55307
imp 55300 55308
all 55309
spec 902 127 55159
spec 55310 17 55311
spec 55292 0 55312
+ 394 70
= 55098 55314
imp 55315 89
all 55316
imp 55317 89
imp 55318 89
all 55319
imp 55320 89
spec 55178 127 55180
= 54432 55198
imp 55323 89
all 55324
imp 55325 89
imp 55326 89
all 55327
imp 55328 89
imp 55329 55131
imp 37846 55330
= 268 549
imp 55332 89
all 55333
imp 55334 89
+ 127 20356
+ 17 2924
= 55336 55337
imp 55338 89
all 55339
imp 55340 89
imp 55341 89
all 55342
imp 55343 89
imp 55344 915
imp 55335 55345
all 55346
spec 936 142 55209
spec 55347 17 55348
spec 55331 127 55349
mp 398 55350 6682
+ 142 2271
= 55182 55352
imp 55353 89
all 55354
imp 55355 89
imp 55356 89
all 55357
imp 55358 89
+ 542 5884
= 55360 55198
imp 55361 89
all 55362
imp 55363 89
imp 55364 89
all 55365
imp 55366 89
+ 17 5884
+ 542 2517
= 55368 55369
imp 55370 89
all 55371
imp 55372 89
imp 55373 89
all 55374
imp 55375 89
imp 55367 55376
+ 17 20356
= 55378 54453
imp 55379 89
all 55380
imp 55381 89
imp 55382 89
all 55383
imp 55384 89
imp 55344 55385
all 55386
spec 927 142 6682
spec 55387 127 55388
spec 55377 17 55389
mp 55359 55390 6682
mp 54429 55351 55391
mp 55321 55322 55392
mp 55275 55313 55393
mp 446 55230 6682
mp 55105 55394 55395
mp 55267 55268 55396
mp 527 55259 55397
mp 398 55398 6682
intro 55399
intro 55400
gen 55401
mp 952 55238 55402
intro 55403
mp 955 55237 55404
intro 55405
intro 55406
intro 55407
gen 55408
gen 55409
gen 55410
gen 55411
mp 964 55086 55412
intro 55413
+ 0 907
= 906 55415
imp 55416 89
all 55417
imp 55418 89
imp 55419 89
all 55420
imp 55421 89
+ 17 54553
= 55423 857
imp 55424 89
all 55425
imp 55426 89
spec 55420 0 6682
+ 5 21074
= 55429 55088
spec 55425 1 6682
= 55423 1
+ 0 163
= 1 55433
= 55433 1
+ 0 2005
spec 3 2005 6682
= 55433 2
refl 55088
law 55439
subst 55438 70 2005 40510 55440
subst 55435 55436 2005 55437 55441
subst 55434 55088 2005 55442 55440
subst 40506 2005 55088 55443 40510
subst 1017 70 55088 55444 54071
= 55423 25
refl 55429
law 55447
subst 55446 21074 0 24157 55448
subst 55432 21493 5 22287 55449
subst 55432 5 55088 55445 55450
mp 55430 55431 55451
intro 55452
mp 55427 55428 55453
intro 55454
mp 55422 6682 55455
intro 55456
gen 55457
mp 867 6682 55458
intro 55459
dne 55460
intro 55461
gen 55462
gen 55463
mp 941 55414 55464
intro 55465
+ 127 2271
= 54421 55467
imp 55468 89
all 55469
imp 55470 89
imp 55471 89
all 55472
imp 55473 89
+ 142 2517
= 54432 55475
imp 55476 89
all 55477
imp 55478 89
imp 55479 89
all 55480
imp 55481 89
+ 542 20356
+ 394 2924
= 55483 55484
imp 55485 89
all 55486
imp 55487 89
imp 55488 89
all 55489
imp 55490 89
* 549 378
+ 394 55492
= 55493 55475
imp 55494 89
all 55495
imp 55496 89
spec 55489 69 6682
* 542 69
+ 142 55499
+ 127 38068
= 55500 55501
spec 55495 70 6682
= 55493 1
* 22065 5
+ 142 55505
* 5856 17
+ 394 55507
= 55508 1
+ 394 22065
= 55510 1
= 54421 1
+ 127 37954
* 5856 5
+ 142 55514
= 55515 1
* 1 21981
+ 55517 127
* 549 163
+ 142 55519
= 1 55520
= 55520 1
+ 127 55517
spec 21702 55517 21703
= 55520 143
= 55519 1
* 542 2005
* 549 3692
= 55528 1
* 1 22065
* 5 5856
= 55531 59
refl 55530
law 55533
subst 55532 22065 21981 22075 55534
* 27378 17
spec 51505 17 51506
* 2271 17
* 5884 127
= 55539 1719
refl 55538
law 55541
subst 55540 2271 27378 51511 55542
= 1 55539
spec 38072 17 51516
subst 55544 55538 55527 55545 55542
subst 55529 55538 55536 55543 55546
subst 55529 55536 55530 55537 55547
subst 55529 55530 55517 55535 55548
= 55519 2517
refl 38068
law 55551
subst 55550 70 2005 40510 55552
subst 55526 55527 55517 55549 55553
refl 55501
law 55555
subst 55525 38068 55517 55554 55556
subst 55522 55523 55518 55524 55557
subst 55521 55501 55518 55558 55556
= 55515 143
= 55514 1
* 21998 5
= 55562 1
* 17 27378
* 127 1449
= 55565 1
* 2005 542
spec 48354 542 48355
* 70 542
* 163 549
= 55570 22072
refl 55569
law 55572
subst 55571 70 2005 40510 55573
= 1 55570
spec 28056 542 48363
subst 55575 55569 55564 55576 55573
subst 55566 55569 55567 55574 55577
subst 55566 55567 55517 55568 55578
* 127 5884
= 55580 268
refl 38057
law 55582
subst 55581 2271 27378 51511 55583
* 21998 1
* 127 2517
= 55585 55586
spec 31109 542 31110
spec 55587 1 55588
subst 55563 38057 55564 55584 55589
subst 55563 55564 55517 55579 55590
= 55514 64
refl 37954
law 55593
subst 55592 22065 21981 22075 55594
subst 55561 38056 55517 55591 55595
refl 55513
law 55597
subst 55560 37954 55517 55596 55598
subst 55516 55523 55518 55524 55599
subst 55516 55518 55501 55559 55600
+ 142 64
= 54421 55602
= 1 5856
refl 22065
law 55605
subst 55604 22065 394 6682 55606
refl 875
law 55608
subst 55603 394 22065 55607 55609
subst 55512 55513 55501 55601 55610
subst 55511 875 55501 55611 6682
+ 394 2005
= 55508 55613
refl 55506
law 55615
subst 55614 22065 394 6682 55616
subst 55509 873 55501 55612 55617
* 5 21981
+ 55619 142
= 1 55508
+ 142 55619
spec 17786 55619 17787
= 55508 1971
= 55507 1
* 21981 5
* 21998 17
= 55627 1
* 17 1619
* 127 21997
= 55630 1
* 3855 542
spec 31083 542 31084
* 69 542
* 378 549
= 55635 22072
refl 55634
law 55637
subst 55636 69 3855 22686 55638
= 1 55635
spec 31105 542 31111
subst 55640 55634 55629 55641 55638
subst 55631 55634 55632 55639 55642
subst 55631 55632 55619 55633 55643
* 17 19935
* 127 5870
= 55646 268
refl 55645
law 55648
subst 55647 19935 1619 22081 55649
spec 55587 5 55588
subst 55628 55645 55629 55650 55651
subst 55628 55629 55619 55644 55652
= 55507 2005
refl 55505
law 55655
subst 55654 22065 21981 22075 55656
subst 55625 55626 55619 55653 55657
subst 55624 55505 55619 55658 55616
subst 55509 55622 55620 55623 55659
subst 55621 55506 55620 55660 55616
= 55493 1971
= 55492 1
* 542 3855
* 549 2380
= 55665 1
* 5 22065
* 17 5856
= 55668 70
refl 55667
law 55670
subst 55669 22065 21981 22075 55671
* 1619 17
spec 38435 17 38436
* 19935 17
* 5870 127
= 55676 1719
refl 55675
law 55678
subst 55677 19935 1619 22081 55679
= 1 55676
spec 38447 17 38453
subst 55681 55675 55664 55682 55679
subst 55666 55675 55673 55680 55683
subst 55666 55673 55667 55674 55684
subst 55666 55667 55619 55672 55685
= 55492 2517
refl 55499
law 55688
subst 55687 69 3855 22686 55689
subst 55663 55664 55619 55686 55690
refl 55500
law 55692
subst 55662 55499 55619 55691 55693
subst 55504 55622 55620 55623 55694
subst 55504 55620 55506 55661 55695
subst 55504 55506 55501 55618 55696
mp 55502 55503 55697
intro 55698
mp 55497 55498 55699
intro 55700
mp 55491 6682 55701
intro 55702
gen 55703
mp 878 6682 55704
intro 55705
dne 55706
mp 55482 6682 55707
intro 55708
gen 55709
mp 881 6682 55710
intro 55711
dne 55712
mp 55474 6682 55713
intro 55714
gen 55715
mp 931 6682 55716
intro 55717
dne 55718
intro 55719
intro 55720
gen 55721
gen 55722
gen 55723
gen 55724
mp 938 55466 55725
intro 55726
spec 54427 1 6682
= 908 906
spec 54415 5 6682
+ 142 22507
= 1 55731
refl 906
law 55733
subst 55732 906 908 6682 55734
mp 55729 55730 55735
intro 55736
mp 54417 55728 55737
intro 55738
mp 54429 6682 55739
intro 55740
gen 55741
mp 911 6682 55742
intro 55743
dne 55744
mp 54420 6682 55745
intro 55746
gen 55747
mp 914 6682 55748
intro 55749
dne 55750
intro 55751
gen 55752
gen 55753
gen 55754
mp 928 55727 55755
intro 55756
= 55182 55467
imp 55758 89
all 55759
imp 55760 89
imp 55761 89
all 55762
imp 55763 89
= 55360 55475
imp 55765 89
all 55766
imp 55767 89
imp 55768 89
all 55769
imp 55770 89
+ 549 20356
= 55772 55484
imp 55773 89
all 55774
imp 55775 89
imp 55776 89
all 55777
imp 55778 89
+ 720 22397
+ 542 4126
= 55780 55781
imp 55782 89
all 55783
imp 55784 89
imp 55785 89
all 55786
imp 55787 89
* 720 148
+ 549 55789
= 55790 55484
imp 55791 89
all 55792
imp 55793 89
spec 55786 150 6682
* 549 150
+ 542 55796
+ 142 22086
= 55797 55798
spec 55792 25 6682
= 55790 1
+ 542 5856
+ 55802 5884
* 720 142
+ 549 55804
+ 55805 20343
= 55806 1
+ 394 5870
+ 55808 5884
+ 542 19949
+ 55810 20343
= 55811 1
+ 54432 5870
+ 542 20343
+ 55814 19949
= 55815 1
+ 55475 5870
+ 394 20356
+ 55818 19949
= 55819 1
+ 21997 142
+ 22072 55821
* 720 150
+ 394 55823
= 1 55824
= 55824 1
+ 22072 21997
+ 142 55827
+ 1689 35543
+ 394 55829
= 55830 1
+ 142 21997
+ 22072 55832
+ 394 35543
+ 1689 55834
+ 1689 1
= 55835 55836
spec 17786 21997 17787
refl 55833
law 55839
subst 55837 55832 55821 55838 55840
+ 394 55836
+ 1689 1971
= 55842 55843
spec 17798 22072 17799
spec 55844 21997 55845
subst 55831 55833 55822 55841 55846
= 55824 1971
= 55823 1
* 549 42
* 720 9474
= 55851 1
+ 2517 5870
+ 20356 19949
= 55854 1
+ 22072 5870
+ 1689 19949
= 55857 55836
refl 55856
law 55859
subst 55858 5870 21997 38363 55860
+ 1 19949
= 55854 55862
spec 38351 1 38352
refl 55853
law 55865
subst 55863 2517 22072 55864 55866
subst 55855 55856 55827 55861 55867
* 1414 8
+ 22397 4126
= 55869 55870
all 55871
spec 74 549 6682
spec 55872 1 55873
spec 22091 17 55874
subst 55852 55853 55827 55868 55875
= 55823 2924
refl 22086
law 55878
subst 55877 25 42 17999 55879
subst 55849 55850 55827 55876 55880
refl 55798
law 55882
subst 55848 22086 55827 55881 55883
subst 55826 55828 55822 55847 55884
subst 55825 55798 55822 55885 55883
+ 22072 142
+ 55887 21997
+ 1689 394
+ 55889 35543
= 55890 1
+ 55889 1
= 55892 55843
+ 38263 5
+ 55894 1
+ 38263 8
= 55895 55896
all 55897
spec 23 22072 6682
spec 55898 142 55899
spec 55893 21997 55900
subst 55891 55833 55822 55841 55901
+ 55887 5870
+ 55889 19949
= 55904 55892
refl 55903
law 55906
subst 55905 5870 21997 38363 55907
= 55819 55862
= 55818 1
+ 142 22072
spec 17786 22072 17787
= 55818 1971
refl 55475
law 55914
subst 55913 2517 22072 55864 55915
subst 55910 55911 55887 55912 55916
refl 55817
law 55918
subst 55909 55475 55887 55917 55919
subst 55820 55903 55888 55908 55920
subst 55820 55888 55822 55902 55921
subst 55820 55822 55798 55886 55922
= 55815 55862
refl 55813
law 55925
subst 55924 54432 55475 6682 55926
subst 55816 55817 55798 55923 55927
+ 21997 394
+ 1449 55929
= 1 55815
+ 1449 394
+ 55932 21997
+ 38241 542
+ 55934 35543
= 55935 1
+ 394 21997
+ 1449 55937
+ 542 35543
+ 38241 55939
+ 38241 1
= 55940 55941
spec 24889 21997 24890
refl 55938
law 55944
subst 55942 55937 55929 55943 55945
+ 55934 1
+ 38241 2220
= 55947 55948
+ 35681 5
+ 55950 1
+ 35681 8
= 55951 55952
all 55953
spec 23 1449 6682
spec 55954 394 55955
spec 55949 21997 55956
subst 55936 55938 55930 55946 55957
+ 55932 5870
+ 55934 19949
= 55960 55947
refl 55959
law 55962
subst 55961 5870 21997 38363 55963
= 55814 1
+ 394 1449
spec 24889 1449 24890
= 55814 2220
refl 54432
law 55969
subst 55968 5884 1449 38409 55970
subst 55965 55966 55932 55967 55971
subst 55924 54432 55932 55972 55926
subst 55816 55959 55933 55964 55973
subst 55816 55933 55930 55958 55974
subst 55931 55813 55930 55975 55926
+ 55929 1449
+ 35543 542
+ 55978 38241
= 55979 1
+ 21997 55932
+ 35543 55941
+ 35543 1
+ 38241 55983
= 55982 55984
+ 35577 8
+ 35577 1
+ 5 55987
= 55986 55988
all 55989
spec 34 21997 6682
spec 55990 1449 55991
spec 55985 394 55992
+ 21997 55966
+ 542 38241
+ 35543 55995
= 55996 55983
refl 55994
law 55998
subst 55997 55966 55932 55967 55999
+ 55978 1
+ 35543 2220
= 56001 56002
+ 35577 5
+ 56004 1
= 56005 55986
all 56006
spec 23 21997 6682
spec 56007 394 56008
spec 56003 1449 56009
subst 55980 55994 55981 56000 56010
subst 55980 55981 55930 55993 56011
+ 55929 5884
+ 55978 20343
= 56014 56001
refl 56013
law 56016
subst 56015 5884 1449 38409 56017
+ 1 20343
= 55811 56019
= 55810 1
= 55810 2220
refl 55808
law 56023
subst 56022 5870 21997 38363 56024
subst 56021 55937 55929 55943 56025
refl 55809
law 56027
subst 56020 55808 55929 56026 56028
subst 55812 56013 55977 56018 56029
subst 55812 55977 55930 56012 56030
subst 55812 55930 55813 55976 56031
subst 55812 55813 55798 55928 56032
= 55806 56019
refl 55803
law 56035
subst 56034 55802 55808 6682 56036
subst 55807 55809 55798 56033 56037
+ 21998 542
+ 1449 56039
= 1 55806
+ 56039 1449
+ 22223 549
+ 56043 38241
= 56044 1
+ 1449 542
+ 21998 56046
+ 22223 55941
+ 38241 22225
= 56048 56049
* 394 1414
+ 56051 8
+ 56051 1
+ 5 56053
= 56052 56054
all 56055
spec 34 21998 6682
spec 56056 1449 56057
spec 56050 542 56058
+ 542 1449
+ 21998 56060
+ 549 38241
+ 22223 56062
= 56063 22225
spec 16475 1449 16476
refl 56061
law 56066
subst 56064 56060 56046 56065 56067
+ 56043 1
+ 22223 2472
= 56069 56070
+ 56051 5
+ 56072 1
= 56073 56052
all 56074
spec 23 21998 6682
spec 56075 542 56076
spec 56071 1449 56077
subst 56045 56061 56047 56068 56078
subst 56045 56047 56040 56059 56079
+ 56039 5884
+ 56043 20343
= 56082 56069
refl 56081
law 56084
subst 56083 5884 1449 38409 56085
= 55805 1
+ 542 21998
spec 16475 21998 16476
= 55805 2472
spec 38351 127 38352
refl 55802
law 56092
subst 56090 5856 21998 56091 56093
subst 56087 56088 56039 56089 56094
subst 56034 55802 56039 56095 56036
subst 55807 56081 56042 56086 56096
subst 55807 56042 56040 56080 56097
subst 56041 55803 56040 56098 56036
+ 1449 21998
+ 542 56100
+ 38241 22223
+ 549 56102
= 56103 1
+ 1449 56088
+ 549 22223
+ 38241 56106
= 56107 55941
refl 56105
law 56109
subst 56108 56088 56039 56089 56110
+ 549 55941
+ 38241 2472
= 56112 56113
spec 22016 1449 22017
spec 56114 21998 56115
subst 56104 56105 56040 56111 56116
= 55790 2472
= 55789 1
* 549 9474
* 720 17094
= 56121 1
+ 5884 5856
+ 20343 55804
= 56124 1
+ 1449 5856
+ 38241 55804
= 56127 55941
refl 56126
law 56129
subst 56128 5856 21998 56091 56130
+ 1 55804
= 56124 56132
refl 56123
law 56134
subst 56133 5884 1449 38409 56135
subst 56125 56126 56100 56131 56136
* 720 25
+ 20343 2924
= 56138 56139
spec 55872 5 55873
spec 56140 127 56141
subst 56122 56123 56100 56137 56142
= 55789 2924
refl 55796
law 56145
subst 56144 150 9474 41402 56146
subst 56119 56120 56100 56143 56147
refl 55797
law 56149
subst 56118 55796 56100 56148 56150
subst 55801 56101 56040 56117 56151
subst 55801 56040 55803 56099 56152
subst 55801 55803 55798 56038 56153
mp 55799 55800 56154
intro 56155
mp 55794 55795 56156
intro 56157
mp 55788 6682 56158
intro 56159
gen 56160
mp 55478 6682 56161
intro 56162
dne 56163
mp 55779 6682 56164
intro 56165
gen 56166
mp 55481 6682 56167
intro 56168
dne 56169
mp 55771 6682 56170
intro 56171
gen 56172
mp 878 6682 56173
intro 56174
dne 56175
mp 55764 6682 56176
intro 56177
gen 56178
mp 881 6682 56179
intro 56180
dne 56181
intro 56182
intro 56183
gen 56184
gen 56185
gen 56186
gen 56187
mp 904 55757 56188
intro 56189
+ 127 161
= 907 56191
imp 56192 89
all 56193
imp 56194 89
= 907 161
imp 56196 89
all 56197
imp 56198 89
= 874 17823
imp 56200 89
all 56201
imp 56202 89
imp 56203 44466
imp 1914 56204
= 2271 18
imp 56206 89
all 56207
imp 56208 89
imp 56209 32395
imp 2314 56210
all 56211
spec 854 127 6682
spec 56212 17 56213
spec 56205 163 56214
= 163 163
spec 56197 5 6682
mp 56216 56217 38889
intro 56218
mp 56199 56215 56219
= 268 856
spec 56193 1 6682
= 1 56191
refl 856
law 56224
subst 56223 856 857 6682 56225
+ 0 905
= 1 56227
= 56227 1
+ 0 1719
spec 3 1719 6682
= 56227 2
refl 857
law 56233
subst 56232 268 1719 38870 56234
subst 56229 56230 1719 56231 56235
subst 56228 857 1719 56236 56234
subst 41665 1719 857 56237 38870
subst 41665 857 856 56226 56238
mp 56221 56222 56239
intro 56240
mp 56195 56220 56241
mp 932 6682 56242
intro 56243
gen 56244
mp 860 6682 56245
intro 56246
dne 56247
mp 272 6682 56248
intro 56249
gen 56250
mp 863 6682 56251
intro 56252
dne 56253
intro 56254
gen 56255
gen 56256
mp 871 56190 56257
intro 56258
= 268 9484
imp 56260 89
all 56261
imp 56262 89
= 907 18
imp 56264 89
all 56265
imp 56266 89
imp 56267 1593
imp 3494 56268
spec 29477 1 29478
spec 56269 5 56270
mp 845 56271 6682
subst 1593 8 13 24911 6682
mp 56263 56272 56273
intro 56274
intro 56275
gen 56276
gen 56277
gen 56278
mp 855 56259 56279
intro 56280
= 907 2571
imp 56282 89
all 56283
+ 9437 1
= 56285 142
imp 56286 89
all 56287
imp 56288 89
spec 102 142 6682
subst 2314 0 17 20623 56290
intro 56291
spec 750 17 6682
+ 17667 1
+ 0 142
= 56294 56295
imp 56296 89
all 56297
imp 56298 89
+ 0 5
= 17824 56300
imp 56301 89
all 56302
imp 56303 89
= 143 0
imp 56305 89
all 56306
imp 56307 89
imp 56304 56308
= 17809 18
imp 56310 89
all 56311
imp 56312 89
imp 56313 21288
all 56314
spec 181 17 6682
spec 56315 0 56316
spec 56309 127 56317
= 56285 56295
imp 56319 89
all 56320
imp 56321 89
= 56294 9437
imp 56323 89
all 56324
imp 56325 89
= 17806 5845
imp 56327 89
all 56328
imp 56329 89
+ 5845 1
= 56331 5
imp 56332 89
all 56333
imp 56334 89
= 17806 5
imp 56336 89
all 56337
imp 56338 89
imp 56335 56339
imp 56330 56340
+ 0 127
+ 15085 1
= 56343 17
imp 56344 89
all 56345
imp 56346 89
= 56343 5
imp 56348 89
all 56349
imp 56350 89
imp 123 56351
imp 56347 56352
all 56353
spec 140 9486 6682
spec 56354 2571 56355
spec 56341 56342 56356
= 9486 2571
= 17667 1
imp 56359 56339
spec 125 9486 6682
spec 56360 2571 56361
spec 21702 17 21703
refl 2571
law 56364
subst 46583 2571 9486 56363 56365
mp 56358 56362 56366
mp 56326 56357 56367
= 143 56295
imp 56369 89
all 56370
imp 56371 89
= 56331 394
imp 56373 89
all 56374
imp 56375 89
imp 8976 56335
imp 56376 56377
+ 4695 1
= 56379 17
imp 56380 89
all 56381
imp 56382 89
= 56379 5
imp 56384 89
all 56385
imp 56386 89
imp 123 56387
imp 56383 56388
all 56389
spec 140 2571 6682
spec 56390 127 56391
spec 56378 56342 56392
mp 56289 56393 6682
= 127 56342
spec 21265 56342 21266
= 1 56295
spec 3 127 6682
refl 56342
law 56399
subst 56397 56342 127 56398 56400
mp 56395 56396 56401
mp 56372 56394 56402
mp 56322 56368 56403
mp 56299 56318 56404
mp 40638 56293 56405
mp 776 56292 56406
intro 56407
all 38760
imp 56409 89
= 56285 872
imp 56411 89
all 56412
imp 56413 89
= 56331 22065
imp 56415 89
all 56416
imp 56417 89
= 22516 5
imp 56419 89
all 56420
imp 56421 89
imp 56422 56335
imp 56418 56423
spec 56390 907 56391
spec 56424 127 56425
= 2571 907
= 9437 1
imp 56428 56335
spec 125 2571 6682
spec 56429 907 56430
= 1 872
refl 907
law 56433
subst 56432 907 2571 6682 56434
mp 56427 56431 56435
mp 56414 56426 56436
all 38834
imp 56438 89
= 37708 22507
imp 56440 89
all 56441
imp 56442 89
= 22516 38121
imp 56444 89
all 56445
imp 56446 89
+ 38121 1
= 56448 5
imp 56449 89
all 56450
imp 56451 89
imp 56452 56422
imp 56447 56453
= 5857 17
imp 56455 89
all 56456
imp 56457 89
= 5857 5
imp 56459 89
all 56460
imp 56461 89
imp 123 56462
imp 56458 56463
all 56464
spec 140 907 6682
spec 56465 905 56466
spec 56454 127 56467
= 2220 542
imp 56469 89
all 56470
imp 56471 89
= 22516 19935
imp 56473 89
all 56474
imp 56475 89
imp 123 56476
imp 56472 56477
= 5871 5884
imp 56479 89
all 56480
imp 56481 89
imp 123 56482
imp 16537 56483
all 56484
= 2873 127
imp 56486 89
all 56487
imp 56488 89
= 20344 163
imp 56490 89
all 56491
imp 56492 89
imp 123 56493
imp 56489 56494
all 56495
all 56496
spec 172 142 6682
spec 56497 142 56498
spec 56485 1 56499
spec 56478 5 56500
mp 20459 56501 46094
mp 219 56502 21459
mp 56443 56468 56503
= 22507 1
imp 56505 56452
spec 125 905 6682
spec 56506 127 56507
mp 38313 56508 6682
mp 56439 56504 56509
mp 56410 56437 56510
mp 56289 56408 56511
mp 37771 6682 56512
intro 56513
= 2271 142
imp 56515 89
all 56516
imp 56517 89
spec 56516 1 6682
= 54413 9437
+ 1 19935
= 56521 17329
= 19935 142
imp 56522 56523
= 22270 13
= 5870 5
imp 56525 56526
all 56527
spec 46 874 6682
spec 56528 127 56529
spec 56524 142 56530
= 55182 1
+ 22507 874
+ 38121 19935
= 56534 1
* 394 25
* 542 150
= 56537 1
= 56537 2271
refl 56536
law 56540
subst 56539 25 5 6682 56541
subst 56538 872 9437 6682 56542
= 1 56537
* 542 128
+ 38121 2271
= 56545 56546
* 549 8
+ 5884 2517
= 56548 56549
all 56550
spec 74 394 6682
spec 56551 17 56552
spec 56547 1 56553
subst 56544 56536 56533 56554 56541
subst 56535 56536 9437 56543 56555
= 55182 56521
= 1 38121
refl 22507
law 56559
subst 56558 22507 142 6682 56560
refl 54413
law 56562
subst 56557 142 22507 56561 56563
subst 56532 56533 9437 56556 56564
mp 56520 56531 56565
mp 37768 56519 56566
intro 56567
mp 56518 6682 56568
intro 56569
gen 56570
mp 122 6682 56571
intro 56572
dne 56573
mp 37771 6682 56574
intro 56575
mp 215 56514 56576
intro 56577
dne 56578
mp 37771 6682 56579
intro 56580
gen 56581
mp 56284 6682 56582
intro 56583
dne 56584
mp 3494 6682 56585
intro 56586
gen 56587
mp 271 6682 56588
intro 56589
dne 56590
intro 56591
intro 56592
gen 56593
gen 56594
gen 56595
mp 850 56281 56596
intro 56597
mp 298 6682 52196
mp 446 6682 54134
gen 46265
mp 827 56600 56601
intro 56602
mp 830 56599 56603
intro 56604
intro 56605
gen 56606
gen 56607
gen 56608
mp 837 56598 56609
intro 56610
imp 22963 89
imp 23005 89
all 56613
imp 56614 89
spec 56613 1 6682
imp 974 23005
imp 1015 23031
all 56618
imp 21954 23057
all 56620
all 56621
spec 794 127 6682
spec 56622 17 56623
spec 56619 5 56624
spec 56617 1 56625
mp 766 56626 6682
mp 790 56616 56627
intro 56628
mp 56615 6682 56629
intro 56630
gen 56631
mp 768 6682 56632
intro 56633
dne 56634
mp 56612 6682 56635
intro 56636
gen 56637
mp 771 54999 56638
intro 56639
dne 56640
mp 813 6682 56641
intro 56642
= 5 5
imp 206 56644
+ 59 17
= 56646 17
imp 56647 89
all 56648
imp 56649 89
imp 56650 89
imp 201 56651
imp 56652 89
imp 259 56653
imp 56654 89
imp 56645 56655
imp 56656 89
spec 811 5 6682
intro 8006
mp 56645 6682 56659
mp 56654 56660 55046
intro 56661
mp 56657 56658 56662
intro 56663
mp 813 6682 56664
intro 56665
mp 207 56643 56666
intro 56667
dne 56668
gen 56669
gen 56670
mp 815 56611 56671
intro 56672
mp 778 6682 55072
mp 453 6682 22843
spec 781 5 6682
mp 763 56676 22835
intro 56677
mp 783 56675 56678
intro 56679
intro 56680
mp 787 56674 56681
intro 56682
intro 56683
gen 56684
gen 56685
gen 56686
gen 56687
mp 795 56673 56688
intro 56689
spec 367 1 6682
mp 259 56691 6682
imp 3964 89
all 56693
imp 56694 89
imp 54527 89
all 56696
imp 56697 89
+ 3208 5
= 56699 142
imp 56700 89
all 56701
imp 56702 89
imp 56703 89
imp 14546 56704
imp 56705 89
imp 56706 89
all 56707
spec 330 1 6682
spec 329 17 56709
+ 12350 1
= 56711 394
imp 56712 89
imp 54237 56713
imp 56714 89
imp 56715 89
all 56716
imp 56717 89
imp 56718 89
all 56719
imp 56720 89
= 7 593
imp 56722 89
all 56723
imp 56724 89
+ 598 1
= 56726 542
imp 56727 89
imp 56725 56728
imp 56729 89
imp 56730 89
all 56731
imp 56732 89
imp 56733 89
all 56734
imp 56735 89
spec 56734 1 6682
imp 616 56701
imp 56738 89
spec 56716 5 6682
mp 616 6682 6682
mp 56700 56741 6682
intro 56742
mp 56739 56740 56743
intro 56744
mp 56718 56737 56745
intro 56746
mp 56736 6682 56747
intro 56748
gen 56749
mp 56702 6682 56750
intro 56751
dne 56752
intro 56753
mp 56703 6682 6682
intro 56755
intro 56756
mp 56705 6682 56757
intro 56758
dne 56759
mp 56703 56754 56760
intro 56761
mp 14546 6682 6682
intro 56763
intro 56764
mp 56705 6682 56765
intro 56766
dne 56767
mp 14546 56762 56768
intro 56769
mp 56706 56770 6682
mp 56721 6682 56771
intro 56772
gen 56773
mp 56708 56710 56774
intro 56775
dne 56776
subst 56698 208 5 39546 56777
mp 56695 6682 56778
intro 56779
gen 56780
mp 211 56692 56781
intro 56782
dne 56783
intro 56784
gen 56785
gen 56786
mp 775 56690 56787
intro 56788
mp 102 6682 48311
mp 92 6682 52322
gen 39519
mp 754 56791 56792
intro 56793
mp 757 56790 56794
intro 56795
gen 56796
mp 761 56789 56797
intro 56798
spec 228 0 21495
mp 749 56800 6682
mp 112 56801 8814
intro 56802
gen 56803
mp 751 56799 56804
intro 56805
+ 13022 1
= 56807 5
imp 56808 89
all 56809
imp 56810 89
imp 56811 89
imp 3584 56812
imp 56813 89
imp 56814 89
imp 259 56815
imp 56816 89
imp 56817 89
all 56818
+ 6728 1
= 56820 5
imp 56821 89
all 56822
imp 56823 89
imp 56824 89
imp 301 56825
imp 56826 89
imp 56827 89
imp 259 56828
imp 56829 89
imp 56830 89
all 56831
imp 56832 89
spec 311 128 6682
spec 56833 5 56834
imp 1423 355
imp 1531 56836
all 56837
all 56838
imp 56839 89
imp 1742 56840
imp 56841 89
imp 56842 89
all 56843
imp 56844 89
imp 56845 89
all 56846
imp 56847 89
imp 729 680
imp 713 56849
all 56850
all 56851
imp 56852 89
all 56853
imp 1423 680
imp 1531 56855
all 56856
all 56857
imp 56858 89
all 56859
imp 56860 89
imp 12415 56861
imp 40852 56862
imp 259 56863
imp 43743 680
imp 541 56865
all 56866
all 56867
imp 56868 89
all 56869
imp 56870 89
imp 21609 56871
imp 301 56872
imp 259 56873
all 56874
= 2228 551
imp 56876 89
all 56877
imp 56878 89
imp 56879 89
imp 548 56880
imp 56881 89
imp 56882 680
imp 541 56883
all 56884
all 56885
imp 56886 89
all 56887
imp 56888 89
imp 15474 56889
imp 301 56890
imp 259 56891
all 56892
all 56893
spec 693 142 6682
spec 56894 127 56895
spec 56875 17 56896
spec 56864 1 56897
mp 259 56898 6682
mp 3584 56899 6682
= 1971 13022
imp 56901 89
all 56902
imp 56903 89
= 2220 6728
imp 56905 89
all 56906
imp 56907 89
imp 56824 12415
imp 56908 56909
imp 123 21609
imp 48499 56911
all 56912
spec 140 142 6682
spec 56913 17823 56914
spec 56910 1 56915
= 17823 17823
spec 56902 5 6682
refl 17823
law 56919
mp 56917 56918 56920
intro 56921
mp 56904 56916 56922
mp 56811 56923 6682
mp 8976 56900 56924
imp 43743 355
imp 1825 56926
all 56927
all 56928
imp 56929 89
imp 5478 56930
imp 56931 89
imp 56932 89
all 56933
imp 56934 89
imp 56935 89
all 56936
imp 56937 89
= 592 43308
imp 56939 89
all 56940
imp 56941 89
* 1 43308
+ 56943 142
= 5 56944
imp 56945 89
all 56946
imp 56947 89
imp 56948 89
imp 56942 56949
imp 56950 89
= 142 43410
imp 56952 89
all 56953
imp 56954 89
imp 56955 89
imp 43408 56956
imp 56957 89
= 127 43410
imp 56959 89
all 56960
imp 56961 89
imp 56962 89
imp 43408 56963
imp 56964 89
imp 56958 56965
imp 1531 56966
all 56967
all 56968
imp 56969 89
imp 56951 56970
imp 56971 89
imp 56972 89
all 56973
imp 4247 446
imp 259 56975
all 56976
imp 6123 527
imp 259 56978
all 56979
* 1480 142
s 56981
= 184 56982
imp 56983 89
all 56984
imp 56985 89
* 1 56982
+ 56987 17
= 5 56988
imp 56989 89
all 56990
imp 56991 89
imp 56992 89
imp 56986 56993
imp 56994 89
= 394 551
imp 56996 89
all 56997
imp 56998 89
imp 56999 89
imp 548 57000
imp 57001 89
imp 57002 565
imp 1825 57003
all 57004
all 57005
imp 57006 89
imp 56995 57007
imp 57008 89
imp 57009 89
all 57010
imp 57011 89
imp 294 57012
imp 56980 57013
imp 523 57014
imp 294 398
imp 259 57016
all 57017
= 5 43027
imp 57019 89
all 57020
imp 57021 89
imp 57022 89
imp 43026 57023
imp 57024 89
= 542 722
imp 57026 89
all 57027
imp 57028 89
imp 57029 89
imp 719 57030
imp 57031 89
= 127 722
imp 57033 89
all 57034
imp 57035 89
imp 57036 89
imp 719 57037
imp 57038 89
imp 57032 57039
imp 541 57040
all 57041
all 57042
imp 57043 89
imp 57025 57044
imp 57045 89
imp 57046 89
all 57047
imp 57048 89
imp 393 57049
imp 57018 57050
imp 389 57051
all 57052
spec 581 1 6682
spec 580 5 57054
spec 57053 127 57055
spec 57015 17 57056
mp 255 57057 6682
mp 56977 57058 6682
= 56820 17
imp 57060 89
all 57061
imp 57062 89
= 128 6728
imp 57064 89
all 57065
imp 57066 89
= 143 19843
imp 57068 89
all 57069
imp 57070 89
= 19844 5
imp 57072 89
all 57073
imp 57074 89
imp 57075 665
imp 57071 57076
spec 21291 13022 21292
spec 57077 5 57078
= 27138 13022
spec 57065 394 6682
spec 9512 394 9513
mp 57080 57081 57082
intro 57083
mp 57067 57079 57084
mp 57063 57085 6682
mp 132 57059 57086
imp 43766 355
imp 1919 57088
all 57089
all 57090
imp 57091 89
imp 27342 57092
imp 57093 89
imp 57094 89
all 57095
imp 57096 89
imp 57097 89
all 57098
imp 57099 89
spec 57098 1 6682
imp 1423 56965
imp 1531 57102
all 57103
all 57104
imp 57105 89
imp 56951 57106
imp 57107 89
spec 56933 17 6682
mp 56951 6682 6682
= 394 43675
imp 57111 89
all 57112
imp 57113 89
imp 57114 89
imp 43673 57115
imp 57116 89
= 142 43675
imp 57118 89
all 57119
imp 57120 89
imp 57121 89
imp 43673 57122
imp 57123 89
imp 57117 57124
imp 6854 57125
= 394 722
imp 57127 89
all 57128
imp 57129 89
imp 57130 89
imp 719 57131
imp 57132 89
imp 57032 57133
imp 1919 57134
all 57135
spec 57136 5 6682
spec 57126 1 57137
mp 1531 57138 6682
imp 32924 57117
imp 6854 57140
imp 43766 57032
imp 1919 57142
all 57143
spec 57144 5 6682
spec 57141 1 57145
mp 1531 57146 6682
mp 1423 57147 6682
mp 56958 57139 57148
intro 57149
intro 57150
gen 57151
gen 57152
mp 57105 57110 57153
intro 57154
mp 57108 57109 57155
intro 57156
mp 56935 57101 57157
intro 57158
intro 57159
mp 56969 6682 6682
intro 57161
intro 57162
mp 56971 6682 57163
intro 57164
dne 57165
mp 56969 57160 57166
intro 57167
intro 57110
intro 57169
mp 56971 6682 57170
intro 57171
dne 57172
mp 56951 57168 57173
intro 57174
mp 56972 57175 6682
mp 57100 6682 57176
intro 57177
gen 57178
mp 56974 57087 57179
intro 57180
dne 57181
mp 56938 6682 57182
intro 57183
gen 57184
mp 56854 56925 57185
intro 57186
dne 57187
intro 57188
mp 56811 6682 6682
intro 57190
intro 57191
mp 56813 6682 57192
intro 57193
dne 57194
mp 56811 57189 57195
intro 57196
mp 3584 6682 6682
intro 57198
intro 57199
mp 56813 6682 57200
intro 57201
dne 57202
mp 3584 57197 57203
intro 57204
mp 56814 6682 6682
intro 57206
intro 57207
mp 56816 6682 57208
intro 57209
dne 57210
mp 56814 57205 57211
intro 57212
intro 40722
intro 57214
mp 56816 6682 57215
intro 57216
dne 57217
mp 259 57213 57218
intro 57219
mp 56817 57220 6682
mp 56848 6682 57221
intro 57222
gen 57223
mp 56819 56835 57224
intro 57225
dne 57226
gen 57227
gen 57228
gen 57229
gen 57230
mp 746 56806 57231
intro 57232
imp 729 56965
imp 1060 57234
all 57235
all 57236
imp 57237 89
all 57238
imp 57239 89
imp 294 57240
all 57241
spec 57241 5 6682
mp 52869 57243 52899
intro 57244
= 184 591
imp 57246 89
all 57247
imp 57248 89
imp 57249 57234
all 57250
all 57251
imp 57252 89
all 57253
imp 57254 89
imp 453 57255
imp 57241 57256
all 57257
imp 1371 681
all 57259
all 57260
imp 57261 89
all 57262
imp 57263 89
imp 39220 57264
ind 57241
= 0 348
imp 57267 89
all 57268
imp 57269 89
imp 57270 89
imp 337 57271
imp 57272 89
imp 43417 57273
imp 1371 57274
all 57275
all 57276
spec 57262 0 6682
mp 57277 57278 44381
intro 57279
intro 57280
mp 57265 57266 57281
imp 1423 565
imp 41630 57283
all 57284
all 57285
imp 57286 89
all 57287
imp 57288 89
imp 43682 89
all 57290
imp 729 89
all 57292
imp 57293 89
= 1414 348
imp 57295 89
all 57296
imp 57297 89
imp 57298 89
imp 337 57299
imp 57300 89
imp 57301 89
all 57302
imp 57303 89
all 57304
spec 365 394 6682
spec 57305 142 57306
spec 57294 5 57307
imp 43743 57039
imp 1484 57309
all 57310
all 57311
imp 57312 89
all 57313
imp 57314 89
= 184 4524
imp 57316 89
all 57317
imp 57318 89
+ 4529 17
= 5 57320
imp 57321 89
all 57322
imp 57323 89
imp 57324 89
imp 57319 57325
imp 57326 89
imp 57133 57039
imp 713 57328
all 57329
all 57330
imp 57331 89
imp 57327 57332
imp 57333 89
imp 57334 89
all 57335
imp 4247 2360
imp 259 57337
all 57338
= 5 40761
imp 57340 89
all 57341
imp 57342 89
imp 57343 89
imp 40760 57344
imp 57345 89
= 542 1416
imp 57347 89
all 57348
imp 57349 89
imp 57350 89
imp 1413 57351
imp 57352 89
= 127 1416
imp 57354 89
all 57355
imp 57356 89
imp 57357 89
imp 1413 57358
imp 57359 89
imp 57353 57360
imp 1531 57361
all 57362
all 57363
imp 57364 89
imp 57346 57365
imp 57366 89
imp 57367 89
all 57368
imp 57369 89
imp 4247 57370
imp 57339 57371
imp 4234 57372
imp 294 2863
imp 259 57374
all 57375
= 5 3537
imp 57377 89
all 57378
imp 57379 89
imp 57380 89
imp 3535 57381
imp 57382 89
= 549 43736
imp 57384 89
all 57385
imp 57386 89
imp 57387 89
imp 43734 57388
imp 57389 89
= 127 43736
imp 57391 89
all 57392
imp 57393 89
imp 57394 89
imp 43734 57395
imp 57396 89
imp 57390 57397
imp 541 57398
all 57399
all 57400
imp 57401 89
imp 57383 57402
imp 57403 89
imp 57404 89
all 57405
imp 57406 89
imp 6123 57407
imp 57376 57408
imp 6081 57409
all 57410
= 720 551
imp 57412 89
all 57413
imp 57414 89
imp 57415 89
imp 548 57416
imp 57417 89
imp 57418 565
imp 541 57419
all 57420
all 57421
imp 57422 89
imp 537 57423
imp 57424 89
imp 57425 89
all 57426
imp 57427 89
imp 294 57428
imp 530 57429
imp 523 57430
all 57431
all 57432
spec 581 5 6682
spec 57433 127 57434
spec 57411 17 57435
spec 57373 1 57436
mp 389 57437 6682
imp 19022 2360
imp 259 57439
spec 57440 1 6682
mp 259 57441 6682
= 143 542
imp 57443 89
all 57444
imp 57445 89
imp 20072 33490
spec 139 127 34597
spec 57447 394 57448
mp 393 57449 6682
mp 57446 57450 6682
mp 6123 57442 57451
intro 57452
intro 57453
gen 57454
mp 401 57438 57455
= 2472 142
imp 57457 89
all 57458
imp 57459 89
imp 15474 123
imp 33218 57461
spec 139 542 34597
spec 57462 127 57463
* 591 549
s 57465
= 7 57466
imp 57467 89
all 57468
imp 57469 89
* 1 57466
+ 57471 5
= 720 57472
imp 57473 89
all 57474
imp 57475 89
imp 57476 89
imp 57470 57477
imp 57478 89
imp 57479 6028
imp 1423 7196
all 57481
imp 32380 7369
all 57483
all 57484
spec 586 542 6682
spec 57485 394 57486
spec 57482 17 57487
spec 57480 1 57488
mp 43682 57489 6682
mp 19022 57464 57490
mp 57460 57491 6682
mp 393 57456 57492
imp 43766 57360
imp 39897 57494
all 57495
all 57496
imp 57497 89
all 57498
imp 57499 89
spec 57498 1 6682
imp 23842 89
= 542 32782
imp 57503 89
all 57504
imp 57505 89
imp 57506 89
imp 32781 57507
imp 57508 89
= 142 32782
imp 57510 89
all 57511
imp 57512 89
imp 57513 89
imp 32781 57514
imp 57515 89
imp 57509 57516
imp 4541 57517
= 394 43736
imp 57519 89
all 57520
imp 57521 89
imp 57522 89
imp 43734 57523
imp 57524 89
imp 57390 57525
imp 1825 57526
all 57527
spec 57528 5 6682
spec 57518 1 57529
mp 713 57530 6682
= 7 6956
imp 57532 89
all 57533
imp 57534 89
+ 6961 5
= 2228 57536
imp 57537 89
all 57538
imp 57539 89
imp 57540 89
imp 57535 57541
imp 57542 89
imp 57543 57509
imp 4541 57544
imp 43790 57390
imp 1825 57546
all 57547
spec 57548 5 6682
spec 57545 1 57549
mp 713 57550 6682
mp 43743 57551 6682
mp 57133 57531 57552
intro 57553
spec 43881 394 43882
spec 18755 394 18756
mp 1484 57556 6682
mp 6060 57555 57557
mp 57502 57558 6682
mp 713 57554 57559
mp 57039 6682 57560
intro 57561
* 6 720
s 57563
= 184 57564
imp 57565 89
all 57566
imp 57567 89
* 1 57564
+ 57569 17
= 142 57570
imp 57571 89
all 57572
imp 57573 89
imp 57574 89
imp 57568 57575
imp 57576 89
subst 797 5 394 6682 8006
* 1480 1414
s 57579
= 7 57580
imp 57581 89
all 57582
imp 57583 89
* 1 57580
+ 57585 5
= 1878 57586
imp 57587 89
all 57588
imp 57589 89
imp 57590 89
imp 57584 57591
imp 57592 89
= 7 7011
imp 57594 89
all 57595
imp 57596 89
+ 7016 5
= 142 57598
imp 57599 89
all 57600
imp 57601 89
imp 57602 89
imp 57597 57603
imp 57604 89
= 592 57580
imp 57606 89
all 57607
imp 57608 89
+ 57585 142
= 1878 57610
imp 57611 89
all 57612
imp 57613 89
imp 57614 89
imp 57609 57615
imp 57616 89
* 1923 1878
s 57618
= 3258 57619
imp 57620 89
all 57621
imp 57622 89
* 1 57619
+ 57624 394
= 2228 57625
imp 57626 89
all 57627
imp 57628 89
imp 57629 89
imp 57623 57630
imp 57631 89
= 7 57619
imp 57633 89
all 57634
imp 57635 89
+ 57624 5
= 2228 57637
imp 57638 89
all 57639
imp 57640 89
imp 57641 89
imp 57636 57642
imp 57643 89
imp 57644 9473
imp 57632 57645
* 3411 2228
s 57647
= 184 57648
imp 57649 89
all 57650
imp 57651 89
* 1 57648
+ 57653 17
= 2479 57654
imp 57655 89
all 57656
imp 57657 89
imp 57658 89
imp 57652 57659
imp 57660 89
= 7 57648
imp 57662 89
all 57663
imp 57664 89
+ 57653 5
= 2479 57666
imp 57667 89
all 57668
imp 57669 89
imp 57670 89
imp 57665 57671
imp 57672 89
imp 57673 119
imp 57661 57674
all 57675
= 7 7086
imp 57677 89
all 57678
imp 57679 89
+ 7091 5
= 2881 57681
imp 57682 89
all 57683
imp 57684 89
imp 57685 89
imp 57680 57686
imp 57687 89
imp 57688 119
imp 7099 57689
all 57690
all 57691
= 3287 492
imp 57693 89
all 57694
imp 57695 89
imp 57696 89
imp 490 57697
imp 57698 89
= 3287 647
imp 57700 89
all 57701
imp 57702 89
imp 57703 89
imp 646 57704
imp 57705 89
imp 57706 119
imp 57699 57707
all 57708
all 57709
all 57710
spec 660 1414 6682
spec 57711 720 57712
spec 57692 394 57713
spec 57676 127 57714
spec 57646 1 57715
mp 57617 57716 6682
mp 57593 57717 6682
subst 57605 127 1 57718 6682
intro 57719
* 6 1878
s 57721
= 184 57722
imp 57723 89
all 57724
imp 57725 89
* 1 57722
+ 57727 17
= 2228 57728
imp 57729 89
all 57730
imp 57731 89
imp 57732 89
imp 57726 57733
imp 57734 89
subst 4414 394 5 57578 11342
subst 57735 5 394 57736 6682
mp 57593 57720 57737
subst 57577 394 5 57578 57738
mp 57039 6682 57739
intro 57740
mp 57502 57562 57741
intro 57742
dne 57743
intro 57744
intro 57745
gen 57746
gen 57747
mp 57312 57501 57748
intro 57749
intro 57750
mp 57331 6682 6682
intro 57752
intro 57753
mp 57333 6682 57754
intro 57755
dne 57756
mp 57331 57751 57757
intro 57758
mp 57327 6682 6682
intro 57760
intro 57761
mp 57333 6682 57762
intro 57763
dne 57764
mp 57327 57759 57765
intro 57766
mp 57334 57767 6682
mp 57500 6682 57768
intro 57769
gen 57770
mp 57336 57493 57771
intro 57772
dne 57773
mp 57315 6682 57774
intro 57775
gen 57776
mp 57291 57308 57777
intro 57778
dne 57779
mp 57289 6682 57780
intro 57781
gen 57782
mp 57239 40652 57783
intro 57784
dne 57785
intro 57786
imp 201 123
imp 53691 57788
spec 139 208 34597
spec 57789 17 57790
spec 117 1 6682
mp 117 57791 57792
mp 453 57793 6682
mp 294 57787 57794
intro 57795
intro 57796
gen 57797
mp 57258 57282 57798
mp 57242 57245 57799
intro 57800
intro 57801
intro 57802
gen 57803
gen 57804
gen 57805
gen 57806
mp 694 57233 57807
intro 57808
+ 500 5
= 57810 394
imp 57811 89
all 57812
imp 57813 89
imp 57814 89
imp 646 57815
imp 57816 89
+ 500 17
= 57818 394
imp 57819 89
all 57820
imp 57821 89
imp 57822 89
imp 490 57823
imp 57824 89
* 4524 1
+ 57826 127
= 57827 542
imp 57828 89
all 57829
imp 57830 89
imp 57831 89
imp 4528 57832
imp 57833 89
+ 57826 5
= 57835 542
imp 57836 89
all 57837
imp 57838 89
imp 57839 89
imp 32276 57840
imp 57841 89
imp 57842 1017
imp 57834 57843
* 6892 1
+ 57845 17
= 57846 549
imp 57847 89
all 57848
imp 57849 89
imp 57850 89
imp 40760 57851
imp 57852 89
= 7 6892
imp 57854 89
all 57855
imp 57856 89
+ 57845 5
= 57858 549
imp 57859 89
all 57860
imp 57861 89
imp 57862 89
imp 57857 57863
imp 57864 89
imp 57865 119
imp 57853 57866
all 57867
= 617 720
imp 57869 89
all 57870
imp 57871 89
imp 57872 89
imp 616 57873
imp 57874 89
= 319 720
imp 57876 89
all 57877
imp 57878 89
imp 57879 89
imp 317 57880
imp 57881 89
imp 57882 119
imp 57875 57883
all 57884
all 57885
spec 636 142 6682
spec 57886 332 57887
spec 57868 5 57888
spec 57844 1 57889
imp 32284 57842
* 544 1
+ 57892 5
= 57893 549
imp 57894 89
all 57895
imp 57896 89
imp 57897 89
imp 548 57898
imp 57899 89
imp 558 57900
all 57901
= 720 348
imp 57903 89
all 57904
imp 57905 89
imp 57906 89
imp 337 57907
imp 57908 89
= 339 720
imp 57910 89
all 57911
imp 57912 89
imp 57913 89
imp 337 57914
imp 57915 89
imp 57909 57916
all 57917
all 57918
spec 641 142 6682
spec 57919 127 57920
spec 57902 17 57921
spec 57891 5 57922
mp 499 57923 6682
mp 57825 57890 57924
spec 57891 1 57922
mp 654 57926 6682
mp 57817 57925 57927
intro 57928
intro 57929
gen 57930
gen 57931
gen 57932
gen 57933
gen 57934
mp 661 57809 57935
intro 57936
mp 337 6682 6682
intro 57938
intro 57939
mp 354 6682 57940
intro 57941
dne 57942
mp 337 6682 57943
mp 352 6682 6682
intro 57945
intro 57946
mp 354 6682 57947
intro 57948
dne 57949
spec 57820 1 6682
* 458 5
+ 57952 17
= 57953 1
subst 2762 142 348 6682 10867
= 57953 42
= 500 491
spec 66 333 6682
spec 57957 1 57958
refl 339
law 57960
subst 57956 338 347 57959 57961
subst 57954 348 142 57955 57962
mp 340 57951 57963
intro 57964
mp 57822 6682 57965
intro 57966
gen 57967
mp 351 57950 57968
intro 57969
dne 57970
mp 343 57944 57971
intro 57972
intro 57973
gen 57974
gen 57975
gen 57976
gen 57977
mp 642 57937 57978
intro 57979
imp 603 89
all 57981
+ 598 17
= 599 57983
= 17329 5533
imp 57985 38979
spec 42333 17 42334
spec 57986 598 57987
+ 42596 142
= 57989 1
+ 32479 127
+ 42596 127
= 57991 57992
= 695 593
imp 57994 89
all 57995
imp 57996 89
= 592 1480
imp 57998 89
all 57999
imp 58000 89
+ 1551 127
= 58002 542
+ 32479 142
= 58004 542
imp 58005 219
imp 58003 58006
imp 58001 58007
= 3258 1923
imp 58009 89
all 58010
imp 58011 89
+ 1829 142
= 58013 549
+ 32493 394
= 58015 549
imp 58016 219
imp 58014 58017
imp 58012 58018
all 58019
= 6124 3411
imp 58021 89
all 58022
imp 58023 89
+ 1924 394
= 58025 720
+ 33292 17
= 58027 720
imp 58028 219
imp 58026 58029
imp 58024 58030
all 58031
all 58032
= 592 3376
imp 58034 89
all 58035
imp 58036 89
+ 3412 127
= 58038 1414
+ 33301 17
= 58040 1414
imp 58041 219
imp 58039 58042
imp 58037 58043
all 58044
all 58045
all 58046
all 54840
spec 611 394 6682
spec 58048 142 58049
spec 58047 17 58050
spec 58033 127 58051
spec 58020 1 58052
spec 58008 5 58053
mp 57997 58054 6682
mp 603 58055 6682
mp 600 58056 6682
mp 123 39346 58057
= 3258 1480
imp 58059 89
all 58060
imp 58061 89
= 57989 542
= 57991 542
imp 58064 294
imp 58063 58065
imp 58062 58066
= 6124 1923
imp 58068 89
all 58069
imp 58070 89
+ 1829 394
= 58072 549
+ 32493 142
= 58074 549
imp 58075 219
imp 58073 58076
imp 58071 58077
all 58078
= 3238 3411
imp 58080 89
all 58081
imp 58082 89
+ 1924 542
= 58084 720
imp 58085 58029
imp 58083 58086
all 58087
all 58088
spec 58047 127 58050
spec 58089 17 58090
spec 58079 5 58091
spec 58067 1 58092
mp 597 58093 6682
mp 600 58094 6682
mp 603 58095 6682
mp 219 58058 58096
subst 797 5 1 58097 8006
subst 1114 1 5 58098 6841
refl 57983
law 58100
subst 57993 5 1 58099 58101
= 1 58002
refl 602
law 58104
subst 58103 602 394 6682 58105
subst 18070 602 57983 58102 58106
subst 57990 394 57983 58107 6682
mp 57984 57988 58108
mp 28555 6682 58109
intro 58110
gen 58111
mp 57982 6682 58112
intro 58113
dne 58114
mp 37 6682 58115
intro 58116
gen 58117
mp 620 6682 58118
intro 58119
dne 58120
intro 58121
mp 628 6682 6682
intro 58123
intro 58124
mp 630 6682 58125
intro 58126
dne 58127
mp 628 58122 58128
intro 58129
mp 317 6682 6682
intro 58131
intro 58132
mp 630 6682 58133
intro 58134
dne 58135
mp 317 58130 58136
intro 58137
mp 631 58138 6682
intro 58139
mp 621 6682 6682
intro 58141
intro 58142
mp 623 6682 58143
intro 58144
dne 58145
mp 621 58140 58146
intro 58147
intro 56741
intro 58149
mp 623 6682 58150
intro 58151
dne 58152
mp 616 58148 58153
intro 58154
mp 624 58155 6682
intro 58156
intro 58157
gen 58158
gen 58159
gen 58160
gen 58161
mp 637 57980 58162
intro 58163
s 57989
+ 58165 1
= 58166 57989
imp 58167 89
all 58168
imp 58169 89
spec 196 599 6682
+ 58002 1
= 58172 57989
imp 58173 89
all 58174
imp 58175 89
= 58166 58002
imp 58177 89
all 58178
imp 58179 89
+ 43064 394
s 58181
+ 58182 1
+ 52643 142
= 58183 58184
imp 58185 89
all 58186
imp 58187 89
+ 58184 1
= 58189 5
imp 58190 89
all 58191
imp 58192 89
= 58183 5
imp 58194 89
all 58195
imp 58196 89
imp 58193 58197
imp 58188 58198
* 1923 142
+ 58200 542
s 58201
+ 58202 1
= 58203 17
imp 58204 89
all 58205
imp 58206 89
= 58203 5
imp 58208 89
all 58209
imp 58210 89
imp 123 58211
imp 58207 58212
all 58213
s 599
spec 140 58215 6682
spec 58214 602 58216
spec 58199 599 58217
+ 42596 593
+ 58219 1
= 58220 58002
imp 58221 89
all 58222
imp 58223 89
= 58166 58219
imp 58225 89
all 58226
imp 58227 89
+ 43064 1480
= 58183 58229
imp 58230 89
all 58231
imp 58232 89
+ 58229 1
= 58234 5
imp 58235 89
all 58236
imp 58237 89
imp 58238 58197
imp 58233 58239
+ 598 591
spec 58214 58241 58216
spec 58240 602 58242
+ 42596 591
+ 58244 1
= 58245 58219
imp 58246 89
all 58247
imp 58248 89
= 58166 58244
imp 58250 89
all 58251
imp 58252 89
+ 43064 593
= 58183 58254
imp 58255 89
all 58256
imp 58257 89
+ 58254 1
= 58259 5
imp 58260 89
all 58261
imp 58262 89
imp 58263 58197
imp 58258 58264
+ 598 313
spec 58214 58266 58216
spec 58265 58241 58267
= 58215 58266
= 58165 1
imp 58270 58197
spec 125 58215 6682
spec 58271 58266 58272
= 1 58244
addS 598 127
law 58275
refl 58266
law 58277
subst 58274 58266 58215 58276 58278
mp 58269 58273 58279
mp 58253 58268 58280
= 52631 42596
imp 58282 89
all 58283
imp 58284 89
+ 43064 1
= 58286 43064
imp 58287 89
all 58288
imp 58289 89
+ 43064 5
= 58259 58291
imp 58292 89
all 58293
imp 58294 89
imp 21391 58295
imp 58290 58296
+ 58200 1
= 58298 58200
imp 58299 89
all 58300
imp 58301 89
+ 58200 17
+ 58303 1
+ 58200 5
= 58304 58305
imp 58306 89
all 58307
imp 58308 89
imp 123 58309
imp 58302 58310
all 58311
+ 44048 1
= 58313 127
imp 58314 89
all 58315
imp 58316 89
+ 44048 17
+ 58318 1
= 58319 150
imp 58320 89
all 58321
imp 58322 89
imp 123 58323
imp 58317 58324
all 58325
all 58326
spec 159 598 6682
spec 58327 598 58328
spec 58312 313 58329
spec 58297 591 58330
spec 107 598 6682
mp 58285 58331 58332
mp 597 58333 6682
mp 58249 58281 58334
mp 58228 58243 58335
+ 1551 1
= 58337 58002
imp 58338 89
all 58339
imp 58340 89
= 58220 1551
imp 58342 89
all 58343
imp 58344 89
= 58234 52643
imp 58346 89
all 58347
imp 58348 89
= 52644 5
imp 58350 89
all 58351
imp 58352 89
imp 58353 58238
imp 58349 58354
+ 58200 1923
+ 58356 1
= 58357 17
imp 58358 89
all 58359
imp 58360 89
= 58357 5
imp 58362 89
all 58363
imp 58364 89
imp 123 58365
imp 58361 58366
all 58367
spec 140 58241 6682
spec 58368 601 58369
spec 58355 602 58370
* 593 183
+ 58372 1
= 58373 1551
imp 58374 89
all 58375
imp 58376 89
= 58220 58372
imp 58378 89
all 58379
imp 58380 89
* 1480 313
= 58234 58382
imp 58383 89
all 58384
imp 58385 89
+ 58382 1
= 58387 5
imp 58388 89
all 58389
imp 58390 89
imp 58391 58238
imp 58386 58392
* 591 6
spec 58368 58394 58369
spec 58393 601 58395
= 58241 58394
= 58219 1
imp 58398 58238
spec 125 58241 6682
spec 58399 58394 58400
= 1 58372
mulS 591 5
law 58403
refl 58394
law 58405
subst 58402 58394 58241 58404 58406
mp 58397 58401 58407
mp 58381 58396 58408
= 58387 1829
imp 58410 89
all 58411
imp 58412 89
imp 14744 58413
imp 28665 58414
= 3238 1923
imp 58416 89
all 58417
imp 58418 89
= 53503 1924
imp 58420 89
all 58421
imp 58422 89
imp 123 58423
imp 58419 58424
all 58425
* 3411 17
+ 58427 1
= 58428 163
imp 58429 89
all 58430
imp 58431 89
imp 123 58432
imp 21877 58433
all 58434
all 58435
spec 172 591 6682
spec 58436 591 58437
spec 58426 6 58438
spec 58415 1 58439
mp 28661 58440 28674
mp 201 58441 6682
mp 58377 58409 58442
mp 58345 58371 58443
= 602 602
spec 58339 17 6682
mp 58445 58446 58105
intro 58447
mp 58341 58444 58448
mp 58224 58336 58449
mp 58180 58218 58450
= 602 599
= 58002 1
imp 58453 58193
spec 125 602 6682
spec 58454 599 58455
= 1 57989
refl 599
law 58458
subst 58457 599 394 6682 58459
subst 58453 394 599 58460 6682
mp 58452 58456 58461
mp 58176 58451 58462
mp 58170 58171 58463
intro 58464
mp 201 58465 22621
intro 58466
dne 58467
intro 58468
intro 58469
intro 58470
gen 58471
gen 58472
gen 58473
gen 58474
gen 58475
gen 58476
mp 612 58164 58477
intro 58478
mp 219 53989 21459
imp 1017 136
spec 125 5 6682
spec 58481 1 58482
subst 1114 1 5 6682 6841
mp 119 58483 58484
mp 123 6682 58485
intro 58486
mp 1122 58480 58487
intro 58488
gen 58489
gen 58490
mp 590 58479 58491
intro 58492
+ 5 347
= 58494 142
spec 20070 347 6682
* 5 458
+ 17 58497
= 58498 1
spec 18952 347 18953
subst 58499 348 142 57955 58500
mp 58495 58496 58501
intro 58502
mp 20072 6682 58503
intro 58504
gen 58505
mp 351 57950 58506
intro 58507
dne 58508
intro 58509
gen 58510
gen 58511
gen 58512
gen 58513
mp 587 58493 58514
intro 58515
s 54864
* 58517 1
* 4524 17
s 58519
= 58518 58520
imp 58521 89
all 58522
imp 58523 89
imp 969 58524
all 58525
imp 58526 89
all 58527
imp 219 398
imp 259 58529
all 58530
* 6 542
s 58532
* 58533 1
* 43669 17
s 58535
= 58534 58536
imp 58537 89
all 58538
imp 58539 89
imp 453 58540
all 58541
imp 58542 89
all 58543
imp 58544 89
imp 58531 58545
imp 389 58546
spec 472 17 6682
spec 58547 5 58548
mp 523 58549 6682
mp 530 58550 6682
= 5 4530
imp 58552 89
all 58553
imp 58554 89
imp 58555 89
imp 4528 58556
imp 58557 89
imp 729 57039
imp 713 58559
all 58560
all 58561
imp 58562 89
imp 58558 58563
imp 58564 89
imp 58565 89
all 58566
imp 58567 89
s 57952
* 457 394
+ 58570 17
* 58569 58571
+ 394 58572
= 58573 492
imp 58574 89
all 58575
imp 58576 89
imp 58577 89
imp 490 58578
imp 58579 89
* 6892 127
s 58581
* 6891 549
+ 58583 142
* 58582 58584
+ 549 58585
= 58586 551
imp 58587 89
all 58588
imp 58589 89
imp 58590 89
imp 548 58591
imp 58592 89
imp 558 58593
imp 541 58594
all 58595
all 58596
imp 58597 89
imp 58580 58598
imp 58599 89
s 338
* 332 142
+ 58602 5
* 58601 58603
+ 142 58604
spec 58566 58605 6682
= 25 457
imp 58607 89
all 58608
imp 58609 89
spec 52737 332 52738
= 143 457
imp 58612 89
all 58613
imp 58614 89
imp 8976 136
imp 6722 58616
spec 34161 127 34162
spec 58617 332 58618
mp 6619 58619 6682
+ 3511 1
= 58621 457
imp 58622 89
all 58623
imp 58624 89
= 143 3511
imp 58626 89
all 58627
imp 58628 89
= 1971 4508
imp 58630 89
all 58631
imp 58632 89
+ 4508 1
= 58634 5
imp 58635 89
all 58636
imp 58637 89
imp 58638 8976
imp 58633 58639
spec 12418 40467 12420
spec 58640 332 58641
= 127 40467
spec 21265 40467 21266
= 1 3511
spec 56 127 6682
refl 40467
law 58647
subst 58645 40467 127 58646 58648
mp 58643 58644 58649
mp 58629 58642 58650
= 58634 598
imp 58652 89
all 58653
imp 58654 89
imp 8976 58655
imp 42685 58656
+ 16545 1
= 58658 1551
imp 58659 89
all 58660
imp 58661 89
imp 123 58662
imp 28735 58663
all 58664
= 58658 163
imp 58666 89
all 58667
imp 58668 89
imp 123 58669
imp 523 58670
all 58671
all 58672
spec 172 51 6682
spec 58673 183 58674
spec 58665 127 58675
spec 58657 127 58676
mp 32983 58677 32985
mp 20421 58678 20607
mp 58625 58651 58679
mp 58615 58620 58680
mp 58610 58611 58681
mp 490 6682 58682
* 1 58603
+ 58684 142
* 58685 333
+ 58686 5
= 58605 58687
spec 58575 58685 6682
s 500
* 58690 58571
+ 394 58691
* 1 58571
+ 58693 394
* 58694 458
+ 58695 17
= 58692 58696
s 57826
* 4523 542
+ 58699 5
* 58698 58700
+ 542 58701
* 1 58700
+ 58703 542
* 58704 4524
+ 58705 5
= 58702 58706
all 58707
s 57845
* 6891 17
+ 58710 5
* 58709 58711
+ 17 58712
* 1 58711
+ 58714 17
* 58715 6892
+ 58716 5
= 58713 58717
all 58718
all 58719
spec 485 332 6682
spec 58720 142 58721
spec 58708 5 58722
spec 58697 1 58723
mp 58688 58689 58724
intro 58725
mp 58577 58683 58726
intro 58727
mp 58580 6682 58728
= 57892 58585
imp 58730 89
all 58731
imp 58732 89
* 3531 1
= 58734 5
imp 58735 89
all 58736
imp 58737 89
= 19878 3537
imp 58739 89
all 58740
imp 58741 89
imp 58742 89
imp 3535 58743
imp 58744 89
imp 58738 58745
imp 3544 58746
+ 58699 127
* 58520 58748
* 32407 1
= 58750 5
imp 58751 89
all 58752
imp 58753 89
= 9476 32531
imp 58755 89
all 58756
imp 58757 89
imp 58758 89
imp 32530 58759
imp 58760 89
imp 58754 58761
imp 32538 58762
all 58763
* 6856 1
= 58765 5
imp 58766 89
all 58767
imp 58768 89
= 9404 6862
imp 58770 89
all 58771
imp 58772 89
imp 58773 89
imp 6860 58774
imp 58775 89
imp 58769 58776
imp 6869 58777
all 58778
all 58779
= 9402 492
imp 58781 89
all 58782
imp 58783 89
imp 58784 89
imp 490 58785
imp 58786 89
imp 504 58787
imp 7139 58788
all 58789
all 58790
all 58791
spec 518 542 6682
spec 58792 394 58793
spec 58780 5 58794
spec 58764 1 58795
spec 58747 58749 58796
mp 558 58797 6682
= 57892 58582
imp 58799 89
all 58800
imp 58801 89
* 6937 142
s 58803
= 58734 58804
imp 58805 89
all 58806
imp 58807 89
* 58804 5
= 58734 58809
imp 58810 89
all 58811
imp 58812 89
imp 58808 58813
= 58750 17
imp 58815 89
all 58816
imp 58817 89
= 58750 69
imp 58819 89
all 58820
imp 58821 89
imp 58818 58822
all 58823
spec 279 58517 6682
spec 58824 58520 58825
spec 58814 58748 58826
* 6 549
s 58828
* 58829 1
= 58830 58804
imp 58831 89
all 58832
imp 58833 89
imp 5991 58834
spec 58835 5 6682
mp 541 58836 6682
mp 58802 58827 58837
mp 58733 58798 58838
intro 58839
intro 58840
gen 58841
gen 58842
mp 58597 58729 58843
intro 58844
mp 58600 58606 58845
intro 58846
mp 58568 6682 58847
intro 58848
gen 58849
mp 58528 58551 58850
intro 58851
dne 58852
intro 58853
intro 58854
intro 58855
gen 58856
gen 58857
gen 58858
gen 58859
mp 582 58516 58860
intro 58861
mp 490 6682 6682
intro 58863
intro 58864
mp 498 6682 58865
intro 58866
dne 58867
mp 490 6682 58868
mp 496 6682 6682
intro 58870
intro 58871
mp 498 6682 58872
intro 58873
dne 58874
= 26721 4530
imp 58876 89
all 58877
imp 58878 89
= 57826 17
imp 58880 89
all 58881
= 6491 6898
imp 58883 89
all 58884
imp 58885 89
* 8 4524
+ 58887 127
= 26721 58888
spec 58884 8 6682
* 18 6892
+ 58891 142
= 5533 58892
* 5 4524
+ 58894 127
subst 2463 542 58895 6682 16635
* 17 6892
+ 58897 142
+ 58898 1
= 58899 58892
* 6892 5
= 1 58901
refl 57826
law 58903
subst 58902 57826 17 6682 58904
subst 777 17 57826 58905 20622
+ 58898 58901
= 58907 1
* 1 38559
+ 1372 127
+ 38560 58910
+ 5 58911
+ 35536 58912
+ 58909 58913
+ 1 58914
= 1 58892
= 58892 1
+ 38560 1372
+ 5 58918
+ 35536 58919
+ 58909 58920
+ 1 58921
+ 58922 127
* 5 29268
* 17 29268
+ 58925 21981
+ 17 58926
+ 1619 58927
+ 58924 58928
+ 5 58929
+ 58930 142
= 58931 1
+ 58921 127
+ 1 58933
+ 58929 142
+ 5 58935
= 58936 8
= 58935 1
+ 58920 127
+ 58909 58939
+ 58928 142
+ 58924 58941
+ 58924 1
= 58942 58943
= 58941 1
+ 58919 127
+ 35536 58946
+ 58927 142
+ 1619 58948
= 58949 35521
= 58948 1
+ 58918 127
+ 5 58952
+ 58926 142
+ 17 58954
= 58955 25
+ 58926 1
+ 21981 1
+ 58925 58958
= 58957 58959
* 127 29274
+ 58961 5
+ 58962 1
+ 58961 8
= 58963 58964
all 58965
spec 23 38560 6682
spec 58966 1372 58967
spec 58960 127 58968
refl 58953
law 58970
subst 58956 58952 58911 58969 58971
+ 58927 1
+ 17 58957
= 58973 58974
spec 9529 58918 9530
spec 58975 127 58976
subst 58951 58953 58912 58972 58977
refl 58947
law 58979
subst 58950 58946 58912 58978 58980
+ 58928 1
+ 1619 58973
= 58982 58983
+ 21997 5
+ 58985 1
+ 21997 8
= 58986 58987
all 58988
spec 23 35536 6682
spec 58989 58919 58990
spec 58984 127 58991
subst 58945 58947 58913 58981 58992
refl 58940
law 58994
subst 58944 58939 58913 58993 58995
+ 58929 1
+ 58924 58982
= 58997 58998
* 17 29274
+ 59000 5
+ 59001 1
+ 59000 8
= 59002 59003
all 59004
spec 23 58909 6682
spec 59005 58920 59006
spec 58999 127 59007
subst 58938 58940 58914 58996 59008
refl 58934
law 59010
subst 58937 58933 58914 59009 59011
+ 58930 1
+ 5 58997
= 59013 59014
spec 22 58921 17935
spec 59015 127 59016
subst 58932 58934 58915 59012 59017
= 58892 17329
= 58891 1
+ 38559 394
+ 51 59021
* 13 59022
+ 29268 542
+ 51 59024
* 9484 59025
= 59026 1
+ 58909 35536
+ 1 59028
+ 59029 58919
+ 58924 1619
+ 5 59031
+ 59032 58927
= 59033 1
+ 59028 58919
+ 1 59035
+ 59031 58927
+ 5 59037
= 59038 8
+ 59031 1
+ 58924 35521
= 59040 59041
spec 59005 35536 59006
spec 59042 58919 59043
refl 59036
law 59045
subst 59039 59035 58921 59044 59046
+ 59032 1
+ 5 59040
= 59048 59049
spec 22 59028 17935
spec 59050 58919 59051
subst 59034 59036 58922 59047 59052
* 1 59022
* 5 59022
+ 59054 59055
* 5 59025
* 17 59025
+ 59057 59058
= 59059 1
+ 59029 59055
+ 59032 59058
= 59062 59048
= 59058 1
* 5 59021
+ 41539 59065
* 17 59024
+ 22790 59067
= 59068 1
+ 5 59065
+ 17 59067
= 59071 25
+ 29268 1
* 17 59073
+ 58925 70
= 59074 59075
* 127 8
+ 163 268
= 59077 59078
all 59079
spec 74 5 6682
spec 59080 38559 59081
spec 59076 394 59082
refl 59070
law 59084
subst 59072 59065 58918 59083 59085
+ 1 59067
= 59068 59087
refl 59066
law 59089
subst 59088 41539 5 44457 59090
subst 59069 59070 58919 59086 59091
* 17 246
+ 22790 70
= 59093 59094
spec 59080 51 59081
spec 59095 59021 59096
subst 59064 59066 58919 59092 59097
refl 59061
law 59099
subst 59063 59055 58919 59098 59100
+ 1 59058
= 59059 59102
= 59057 1
* 1 59021
+ 52 59105
* 5 59024
+ 41539 59107
= 59108 1
+ 1 59105
+ 5 59107
= 59111 8
* 5 59073
+ 58924 59
= 59113 59114
spec 73 38559 41549
spec 59115 394 59116
refl 59110
law 59118
subst 59112 59105 59028 59117 59119
+ 1 59107
= 59108 59121
refl 59106
law 59123
subst 59122 52 1 41557 59124
subst 59109 59110 59029 59120 59125
spec 41564 59021 41565
subst 59104 59106 59029 59126 59127
refl 59056
law 59129
subst 59103 59054 59029 59128 59130
subst 59060 59061 59030 59101 59131
* 9484 1
+ 59 70
= 59133 59134
spec 80 1 6682
spec 79 5 59136
spec 59135 59022 59137
subst 59027 59056 59030 59132 59138
subst 59027 59030 58922 59053 59139
* 13 4524
* 9484 6892
= 59142 59133
= 6892 1
+ 59021 51
+ 59024 51
= 59146 1
+ 38559 21668
+ 29268 246
+ 51 59073
= 59149 59150
+ 29274 8
+ 5 29286
= 59152 59153
all 59154
spec 34 38559 6682
spec 59155 51 59156
spec 59151 394 59157
+ 38559 17952
+ 29268 16474
= 59160 59073
refl 59159
law 59162
subst 59161 17952 21668 24891 59163
+ 59024 1
+ 29268 2220
= 59165 59166
+ 29274 5
+ 59168 1
= 59169 59152
all 59170
spec 23 38559 6682
spec 59171 394 59172
spec 59167 51 59173
subst 59147 59159 59148 59164 59174
subst 59147 59148 59022 59158 59175
s 59021
= 1 59146
+ 59021 0
s 59179
+ 59024 0
s 59181
= 59182 208
add0 59021
law 59184
refl 59180
law 59186
subst 59183 59179 59021 59185 59187
addS 59021 0
law 59189
subst 59147 59180 59177 59188 59190
refl 59145
law 59192
subst 59178 59145 59177 59191 59193
= 6892 208
= 6891 1
* 17947 394
* 21668 542
= 59198 1
+ 394 38559
spec 24889 38559 24890
+ 4508 38559
+ 6906 29268
+ 1 29268
= 59203 59204
spec 56 394 6682
refl 59202
law 59207
subst 59205 4508 394 59206 59208
* 21668 1
+ 55 874
= 59210 59211
spec 26634 142 26635
spec 59212 394 59213
subst 59199 59202 59200 59209 59214
subst 59199 59200 59021 59201 59215
= 6891 27378
refl 4523
law 59218
subst 59217 591 17947 21746 59219
subst 59196 59197 59021 59216 59220
refl 4524
law 59222
subst 59195 4523 59021 59221 59223
subst 59144 59177 59145 59194 59224
subst 59144 59145 59022 59176 59225
refl 59141
law 59227
subst 59143 4524 59022 59226 59228
= 58891 6897
refl 58887
law 59231
subst 59230 8 13 24911 59232
subst 59020 59141 59023 59229 59233
subst 59020 59023 58922 59140 59234
refl 58888
law 59236
subst 59019 58887 58922 59235 59237
subst 58917 58923 58915 59018 59238
subst 58916 58888 58915 59239 59237
+ 58912 59029
+ 21981 142
+ 58925 59242
+ 17 59243
+ 59244 59032
= 59245 1
+ 35536 58911
+ 58909 59247
+ 1 59248
+ 5 59249
+ 1619 59243
+ 58924 59251
+ 5 59252
+ 17 59253
= 59254 1
+ 5 59248
+ 1 59256
+ 17 59252
+ 5 59258
= 59259 8
= 59258 1
+ 5 59247
+ 58909 59262
+ 17 59251
+ 58924 59264
= 59265 58943
+ 17 35521
+ 1619 25
= 59267 59268
spec 17699 35536 17700
spec 59269 58911 59270
refl 59263
law 59272
subst 59266 59262 58913 59271 59273
+ 17 58943
+ 58924 25
= 59275 59276
spec 17699 58909 17700
spec 59277 59247 59278
subst 59261 59263 58914 59274 59279
refl 59257
law 59281
subst 59260 59256 58914 59280 59282
spec 32 59248 17701
subst 59255 59257 58915 59283 59284
+ 58911 59029
+ 5 59286
+ 59243 59032
+ 17 59288
= 59289 25
= 59288 1
+ 35536 58910
+ 58909 59292
+ 1 59293
+ 38560 59294
+ 1619 59242
+ 58924 59296
+ 5 59297
+ 58925 59298
= 59299 1
+ 38560 59293
+ 1 59301
+ 58925 59297
+ 5 59303
= 59304 8
= 59303 1
+ 38560 59292
+ 58909 59307
+ 58925 59296
+ 58924 59309
= 59310 58943
+ 58925 35521
+ 58925 1
+ 1619 59313
= 59312 59314
+ 58961 1
+ 5 59316
= 58964 59317
all 59318
spec 34 38560 6682
spec 59319 35536 59320
spec 59315 58910 59321
refl 59308
law 59323
subst 59311 59307 59247 59322 59324
+ 58925 58943
+ 58924 59313
= 59326 59327
spec 59319 58909 59320
spec 59328 59292 59329
subst 59306 59308 59248 59325 59330
refl 59302
law 59332
subst 59305 59301 59248 59331 59333
+ 58925 8
+ 5 59313
= 59335 59336
spec 59319 1 59320
spec 59337 59293 59338
subst 59300 59302 59249 59334 59339
+ 58910 59029
+ 38560 59341
+ 59242 59032
+ 58925 59343
= 59344 59313
= 59343 1
+ 35536 127
+ 58909 59347
+ 1 59348
+ 1372 59349
+ 1619 142
+ 58924 59351
+ 5 59352
+ 21981 59353
= 59354 1
+ 1372 59348
+ 1 59356
+ 21981 59352
+ 5 59358
= 59359 8
= 59358 1
+ 1372 59347
+ 58909 59362
+ 21981 59351
+ 58924 59364
= 59365 58943
+ 21981 35521
+ 1619 58958
= 59367 59368
+ 21998 8
+ 5 22009
= 59370 59371
all 59372
spec 34 1372 6682
spec 59373 35536 59374
spec 59369 127 59375
refl 59363
law 59377
subst 59366 59362 59292 59376 59378
+ 21981 58943
+ 58924 58958
= 59380 59381
spec 59373 58909 59374
spec 59382 59347 59383
subst 59361 59363 59293 59379 59384
refl 59357
law 59386
subst 59360 59356 59293 59385 59387
+ 21981 8
+ 5 58958
= 59389 59390
spec 59373 1 59374
spec 59391 59348 59392
subst 59355 59357 59294 59388 59393
+ 127 59029
+ 1372 59395
+ 142 59032
+ 21981 59397
= 59398 58958
= 59397 1
+ 127 59028
+ 1 59401
+ 142 59031
+ 5 59403
= 59404 8
= 59403 1
+ 127 35536
+ 58909 59407
+ 142 1619
+ 58924 59409
= 59410 58943
spec 21702 35536 21703
refl 59408
law 59413
subst 59411 59407 59347 59412 59414
+ 142 58943
+ 58924 143
= 59416 59417
spec 17766 58909 17767
spec 59418 35536 59419
subst 59406 59408 59348 59415 59420
refl 59402
law 59422
subst 59405 59401 59348 59421 59423
spec 17732 59028 17768
subst 59400 59402 59349 59424 59425
refl 59396
law 59427
subst 59399 59395 59349 59426 59428
+ 59242 1
+ 21981 143
= 59430 59431
+ 21998 5
+ 59433 1
= 59434 59370
all 59435
spec 23 1372 6682
spec 59436 127 59437
spec 59432 59029 59438
subst 59346 59396 59350 59429 59439
subst 59346 59350 59294 59394 59440
refl 59342
law 59442
subst 59345 59341 59294 59441 59443
+ 59243 1
+ 58925 59430
= 59445 59446
spec 58966 58910 58967
spec 59447 59029 59448
subst 59291 59342 59295 59444 59449
subst 59291 59295 59249 59340 59450
refl 59287
law 59452
subst 59290 59286 59249 59451 59453
+ 59244 1
+ 17 59445
= 59455 59456
spec 9529 58911 9530
spec 59457 59029 59458
subst 59246 59287 59250 59454 59459
subst 59246 59250 58915 59285 59460
+ 58912 57826
+ 59244 58901
= 59463 59455
= 58901 1
* 59022 1
* 59025 5
= 59467 1
* 59021 1
+ 55 59469
* 59024 5
+ 1353 59471
= 59472 1
+ 1 59469
+ 5 59471
= 59475 8
= 59471 1
+ 49824 874
* 29268 5
+ 59479 19935
= 59480 1
+ 58909 874
+ 58924 19935
= 59483 58943
refl 59482
law 59485
subst 59484 874 35536 38297 59486
= 59480 56521
= 59479 1
* 142 35536
* 394 1619
= 59491 1
* 5398 394
* 1372 1
* 5 874
= 59494 59495
spec 85 142 28041
spec 59496 394 59497
* 907 394
* 872 542
= 59500 27378
refl 59499
law 59502
subst 59501 907 5398 38306 59503
= 1 59500
spec 38581 1 38582
spec 47528 394 59506
subst 59505 59499 59490 59507 59503
subst 59492 59499 59493 59504 59508
subst 59492 59493 58909 59498 59509
* 394 19935
= 59511 874
refl 49825
law 59513
subst 59512 874 35536 38297 59514
spec 38596 1 38597
subst 59489 49825 59490 59515 59516
subst 59489 59490 58909 59510 59517
refl 59478
law 59519
subst 59488 49824 58909 59518 59520
subst 59481 59482 59028 59487 59521
* 59024 1
+ 38594 2271
= 59523 59524
* 59168 1
* 29274 1
+ 59527 59
= 59526 59528
all 59529
spec 80 38559 6682
spec 59530 394 59531
spec 59525 1 59532
subst 59477 59478 59028 59522 59533
refl 59474
law 59535
subst 59476 59469 59028 59534 59536
+ 1 59471
= 59472 59538
refl 59470
law 59540
subst 59539 55 1 40442 59541
subst 59473 59474 59029 59537 59542
* 59025 1
+ 55 59523
= 59544 59545
spec 26634 59021 26635
spec 59546 1 59547
subst 59468 59470 59029 59543 59548
= 58901 64
subst 59550 4524 59022 59226 58904
subst 59465 59466 59029 59549 59551
refl 59462
law 59553
subst 59464 57826 59029 59552 59554
+ 1 58901
= 58907 59556
= 58898 1
= 58898 17329
= 58897 1
= 58897 70
refl 58894
law 59562
subst 59561 4524 59022 59226 59563
subst 59560 59055 58919 59098 59564
refl 58895
law 59566
subst 59559 58894 58919 59565 59567
subst 59558 58946 58912 58978 59568
+ 58895 57826
refl 59570
law 59571
subst 59557 58895 58912 59569 59572
subst 58908 59462 59241 59555 59573
subst 58908 59241 58915 59461 59574
subst 58908 58915 58888 59240 59575
subst 58900 57826 17 58906 59576
subst 58893 58895 542 58896 59577
mp 58889 58890 59578
intro 59579
mp 58886 6682 59580
intro 59581
gen 59582
mp 58882 6682 59583
intro 59584
dne 59585
mp 58879 6682 59586
intro 59587
gen 59588
mp 495 58875 59589
intro 59590
dne 59591
mp 509 58869 59592
intro 59593
intro 59594
intro 59595
gen 59596
gen 59597
gen 59598
gen 59599
gen 59600
mp 519 58862 59601
intro 59602
* 696 1002
+ 127 59604
= 59605 1
* 17 52808
* 1 59607
+ 17 2380
+ 5 59609
+ 59608 59610
+ 47486 59611
+ 28035 59612
+ 64 59613
* 5 1002
+ 59615 127
* 59616 591
+ 59617 17
= 1 59618
= 59618 1
+ 59608 59609
+ 47486 59621
+ 28035 59622
+ 64 59623
+ 59624 5
* 5 2375
* 127 52850
* 5 59627
+ 127 27860
+ 59628 59629
+ 38142 59630
+ 59626 59631
+ 3855 59632
+ 59633 17
= 59634 1
+ 59623 5
+ 64 59636
+ 59632 17
+ 3855 59638
= 59639 22691
= 59638 1
+ 59622 5
+ 28035 59642
+ 59631 17
+ 59626 59644
+ 59626 1
= 59645 59646
= 59644 1
+ 59621 5
+ 47486 59649
+ 59630 17
+ 38142 59651
+ 38142 1
= 59652 59653
= 59651 1
+ 59609 5
+ 59608 59656
+ 59629 17
+ 59628 59658
+ 59628 1
= 59659 59660
= 59658 1
+ 5 2380
+ 17 59663
spec 17856 2380 17857
+ 2380 5
+ 17 59666
+ 27860 17
+ 127 59668
= 59669 128
+ 27860 1
+ 1 27860
= 59671 59672
spec 15 2380 6682
spec 59673 5 59674
refl 59667
law 59676
subst 59670 59666 59663 59675 59677
+ 59629 1
+ 127 59671
= 59679 59680
spec 17826 2380 17827
spec 59681 5 59682
subst 59662 59667 59664 59678 59683
subst 59662 59664 59610 59665 59684
refl 59657
law 59686
subst 59661 59656 59610 59685 59687
+ 59630 1
+ 59628 59679
= 59689 59690
* 142 52941
* 17 59692
+ 59693 5
+ 59694 1
+ 59693 8
= 59695 59696
all 59697
spec 23 59608 6682
spec 59698 59609 59699
spec 59691 5 59700
subst 59655 59657 59611 59688 59701
refl 59650
law 59703
subst 59654 59649 59611 59702 59704
+ 59631 1
+ 38142 59689
= 59706 59707
* 17 38559
+ 59709 5
+ 59710 1
+ 59709 8
= 59711 59712
all 59713
spec 23 47486 6682
spec 59714 59621 59715
spec 59708 5 59716
subst 59648 59650 59612 59705 59717
refl 59643
law 59719
subst 59647 59642 59612 59718 59720
+ 59632 1
+ 59626 59706
= 59722 59723
* 17 1488
+ 59725 5
+ 59726 1
+ 59725 8
= 59727 59728
all 59729
spec 23 28035 6682
spec 59730 59622 59731
spec 59724 5 59732
subst 59641 59643 59613 59721 59733
refl 59637
law 59735
subst 59640 59636 59613 59734 59736
+ 59633 1
+ 3855 59722
= 59738 59739
+ 59666 1
+ 2380 8
= 59741 59742
all 59743
spec 23 64 6682
spec 59744 59623 59745
spec 59740 5 59746
subst 59635 59637 59614 59737 59747
= 59618 42
= 59617 1
+ 47486 17
+ 64 59751
* 59752 21666
+ 38142 127
+ 3855 59754
* 59755 17947
= 59756 1
+ 64 28035
+ 59758 59622
+ 3855 59626
+ 59760 1
+ 3855 59646
= 59761 59762
spec 59744 28035 59745
spec 59763 59622 59764
* 64 21666
* 59751 21666
+ 59766 59767
* 3855 17947
* 59754 17947
+ 59769 59770
= 59771 1
+ 59758 59767
+ 59760 59770
= 59774 59761
= 59770 1
+ 47486 59608
+ 59777 59609
+ 38142 59628
+ 59779 1
+ 38142 59660
= 59780 59781
spec 59714 59608 59715
spec 59782 59609 59783
* 47486 21666
* 17 21666
+ 59785 59786
* 38142 17947
* 127 17947
+ 59788 59789
= 59790 1
+ 59777 59786
+ 59779 59789
= 59793 59780
= 59789 1
+ 22790 2380
+ 22792 27860
= 59797 59672
refl 59796
law 59799
subst 59798 22790 17 22801 59800
spec 22808 127 22814
subst 59795 59796 59609 59801 59802
refl 59792
law 59804
subst 59794 59786 59609 59803 59805
+ 1 59789
= 59790 59807
= 59788 1
* 47486 51
* 47486 127
+ 59810 59811
* 38142 51
* 38142 142
+ 59813 59814
= 59815 1
+ 47486 59811
+ 38142 59814
= 59818 59653
= 59814 1
* 2380 127
* 1 59821
* 27860 142
* 5 59823
= 59824 59
spec 31125 127 31126
refl 59822
law 59827
subst 59825 59821 59607 59826 59828
* 38142 1
* 5 31123
= 59830 59831
spec 85 2380 28041
spec 59832 127 59833
subst 59820 59822 59608 59829 59834
refl 59817
law 59836
subst 59819 59811 59608 59835 59837
+ 1 59814
= 59815 59839
spec 53 47486 6682
refl 59812
law 59842
subst 59840 59810 47486 59841 59843
subst 59816 59817 59777 59838 59844
* 38142 246
+ 59813 59830
= 59846 59847
* 59709 8
* 59709 5
* 59709 1
+ 59850 59851
= 59849 59852
all 59853
spec 74 47486 6682
spec 59854 51 59855
spec 59848 127 59856
subst 59809 59812 59777 59845 59857
refl 59787
law 59859
subst 59808 59785 59777 59858 59860
subst 59791 59792 59778 59806 59861
* 59754 1
+ 59830 268
= 59863 59864
* 59710 1
+ 59851 59
= 59866 59867
all 59868
spec 80 47486 6682
spec 59869 17 59870
spec 59865 21666 59871
subst 59776 59787 59778 59862 59872
subst 59776 59778 59622 59784 59873
refl 59773
law 59875
subst 59775 59767 59622 59874 59876
+ 1 59770
= 59771 59878
= 59769 1
* 64 51
+ 59881 27887
* 3855 51
+ 59883 28027
= 59884 1
+ 64 27887
+ 3855 28027
= 59887 22691
refl 59886
law 59889
subst 59888 27887 28035 28043 59890
+ 1 28027
= 59884 59892
spec 53 64 6682
refl 59882
law 59895
subst 59893 59881 64 59894 59896
subst 59885 59886 59758 59891 59897
* 3855 246
+ 59883 28038
= 59899 59900
* 2380 8
+ 31098 31081
= 59902 59903
all 59904
spec 74 64 6682
spec 59905 51 59906
spec 59901 127 59907
subst 59880 59882 59758 59898 59908
refl 59768
law 59910
subst 59879 59766 59758 59909 59911
subst 59772 59773 59759 59877 59912
* 59755 1
+ 28038 59863
= 59914 59915
* 59666 1
+ 31081 59
= 59917 59918
all 59919
spec 80 64 6682
spec 59920 59751 59921
spec 59916 21666 59922
subst 59757 59768 59759 59913 59923
subst 59757 59759 59624 59765 59924
* 59752 313
* 59755 591
= 59927 59914
refl 59926
law 59929
subst 59928 313 21666 21723 59930
* 1 591
= 59617 59932
= 59616 1
+ 64 47486
+ 59935 17
+ 3855 38142
+ 59937 1
+ 3855 59653
= 59938 59939
spec 59744 47486 59745
spec 59940 17 59941
= 59616 5533
= 59615 1
* 1 59663
* 5 25
+ 3855 59
= 59946 59947
spec 73 5 41549
spec 59948 2380 59949
= 59615 59
= 1002 1
= 1002 42
refl 475
law 59954
subst 59953 378 2380 28379 59955
subst 59952 59666 59663 59675 59956
refl 478
law 59958
subst 59951 475 59663 59957 59959
subst 59944 59945 59935 59950 59960
refl 479
law 59962
subst 59943 478 59935 59961 59963
subst 59934 59936 59752 59942 59964
refl 480
law 59966
subst 59933 479 59752 59965 59967
subst 59750 59926 59753 59931 59968
subst 59750 59753 59624 59925 59969
refl 481
law 59971
subst 59749 480 59624 59970 59972
subst 59620 59625 59614 59748 59973
subst 59619 481 59614 59974 59972
+ 59608 59663
+ 47486 59976
+ 28035 59977
+ 64 59978
+ 17 59979
+ 17 27860
+ 59628 59981
+ 38142 59982
+ 59626 59983
+ 3855 59984
+ 127 59985
= 59986 1
+ 17 59978
+ 64 59988
+ 127 59984
+ 3855 59990
= 59991 22691
= 59990 1
+ 17 59977
+ 28035 59994
+ 127 59983
+ 59626 59996
= 59997 59646
= 59996 1
+ 17 59976
+ 47486 60000
+ 127 59982
+ 38142 60002
= 60003 59653
= 60002 1
+ 59608 59664
+ 127 59981
+ 59628 60007
= 60008 59660
refl 60006
law 60010
subst 60009 59664 59610 59665 60011
+ 127 59660
+ 59628 128
= 60013 60014
spec 17733 59608 17734
spec 60015 59663 60016
subst 60005 60006 59611 60012 60017
refl 60001
law 60019
subst 60004 60000 59611 60018 60020
+ 127 59653
+ 38142 128
= 60022 60023
spec 17733 47486 17734
spec 60024 59976 60025
subst 59999 60001 59612 60021 60026
refl 59995
law 60028
subst 59998 59994 59612 60027 60029
+ 127 59646
+ 59626 128
= 60031 60032
spec 17733 28035 17734
spec 60033 59977 60034
subst 59993 59995 59613 60030 60035
refl 59989
law 60037
subst 59992 59988 59613 60036 60038
+ 127 22691
+ 3855 128
= 60040 60041
spec 17733 64 17734
spec 60042 59978 60043
subst 59987 59989 59614 60039 60044
= 59605 128
= 59604 1
+ 1 1719
+ 51 60048
* 60049 59663
+ 5 3718
+ 51 60051
* 60052 59981
= 60053 1
+ 28035 59777
+ 64 60055
+ 59663 60056
+ 59626 59779
+ 3855 60058
+ 59981 60059
= 60060 1
+ 59608 2380
+ 47486 60062
+ 28035 60063
+ 64 60064
+ 5 60065
+ 59628 27860
+ 38142 60067
+ 59626 60068
+ 3855 60069
+ 17 60070
= 60071 1
+ 5 60064
+ 64 60073
+ 17 60069
+ 3855 60075
= 60076 22691
= 60075 1
+ 5 60063
+ 28035 60079
+ 17 60068
+ 59626 60081
= 60082 59646
= 60081 1
+ 5 60062
+ 47486 60085
+ 17 60067
+ 38142 60087
= 60088 59653
+ 17 59660
+ 59628 25
= 60090 60091
spec 17699 59608 17700
spec 60092 2380 60093
refl 60086
law 60095
subst 60089 60085 59976 60094 60096
+ 17 59653
+ 38142 25
= 60098 60099
spec 17699 47486 17700
spec 60100 60062 60101
subst 60084 60086 59977 60097 60102
refl 60080
law 60104
subst 60083 60079 59977 60103 60105
+ 17 59646
+ 59626 25
= 60107 60108
spec 17699 28035 17700
spec 60109 60063 60110
subst 60078 60080 59978 60106 60111
refl 60074
law 60113
subst 60077 60073 59978 60112 60114
+ 17 22691
+ 3855 25
= 60116 60117
spec 17699 64 17700
spec 60118 60064 60119
subst 60072 60074 59979 60115 60120
+ 2380 60056
+ 5 60122
+ 27860 60059
+ 17 60124
= 60125 25
= 60124 1
+ 2380 60055
+ 64 60128
+ 27860 60058
+ 3855 60130
= 60131 22691
= 60130 1
+ 2380 59777
+ 28035 60134
+ 27860 59779
+ 59626 60136
= 60137 59646
= 60136 1
+ 2380 59608
+ 47486 60140
+ 27860 59628
+ 38142 60142
= 60143 59653
spec 59673 59608 59674
refl 60141
law 60146
subst 60144 60140 60062 60145 60147
+ 27860 59653
+ 38142 59671
= 60149 60150
+ 38559 8
+ 38559 1
+ 5 60153
= 60152 60154
all 60155
spec 34 2380 6682
spec 60156 47486 60157
spec 60151 59608 60158
subst 60139 60141 60063 60148 60159
refl 60135
law 60161
subst 60138 60134 60063 60160 60162
+ 27860 59646
+ 59626 59671
= 60164 60165
spec 60156 28035 60157
spec 60166 59777 60167
subst 60133 60135 60064 60163 60168
refl 60129
law 60170
subst 60132 60128 60064 60169 60171
+ 27860 22691
+ 3855 59671
= 60173 60174
spec 60156 64 60157
spec 60175 60055 60176
subst 60127 60129 60065 60172 60177
refl 60123
law 60179
subst 60126 60122 60065 60178 60180
+ 59981 1
+ 17 59671
= 60182 60183
spec 9529 2380 9530
spec 60184 60056 60185
subst 60061 60123 60066 60181 60186
subst 60061 60066 59979 60121 60187
* 51 59663
* 60048 59663
+ 60189 60190
* 51 59981
* 60051 59981
+ 60192 60193
= 60194 1
+ 59663 60190
+ 59981 60193
= 60197 60182
= 60193 1
+ 28035 59608
+ 59935 60200
+ 59626 59628
+ 59937 60202
= 60203 1
+ 47486 60200
+ 64 60205
+ 38142 60202
+ 3855 60207
= 60208 22691
+ 38142 59646
+ 59626 59653
= 60210 60211
+ 59709 1
+ 5 60213
= 59712 60214
all 60215
spec 34 47486 6682
spec 60216 28035 60217
spec 60212 59608 60218
refl 60206
law 60220
subst 60209 60205 60055 60219 60221
spec 59940 60200 59941
subst 60204 60206 60056 60222 60223
* 1719 59663
+ 59945 60225
* 5 59981
* 3718 59981
+ 60227 60228
= 60229 1
+ 59935 60225
+ 59937 60228
= 60232 59938
= 60228 1
* 1719 5
* 1719 2380
+ 60235 60236
* 3718 17
* 3718 27860
+ 60238 60239
= 60240 1
+ 28035 60236
+ 59626 60239
= 60243 59646
= 60239 1
* 127 2380
* 1 60246
* 142 27860
* 5 60248
= 60249 59
= 60248 1
* 378 127
* 1001 142
= 60253 5398
refl 60252
law 60255
subst 60254 378 2380 28379 60256
= 1 60253
* 142 268
= 48328 60259
spec 47529 17 47530
spec 60260 127 60261
subst 60258 60252 60246 60262 60256
subst 60251 60252 59821 60257 60263
subst 60251 59821 59607 59826 60264
refl 60247
law 60266
subst 60250 60246 59607 60265 60267
spec 47517 2380 47518
subst 60245 60247 59608 60268 60269
refl 60242
law 60271
subst 60244 60236 59608 60270 60272
+ 1 60239
= 60240 60274
= 60238 1
* 5 161
= 60277 59
refl 46713
law 60279
subst 60278 163 3692 31119 60280
spec 47517 5 47518
subst 60276 46713 28035 60281 60282
refl 60237
law 60284
subst 60275 60235 28035 60283 60285
subst 60241 60242 60200 60273 60286
* 3718 25
+ 60238 47515
= 60288 60289
* 2370 8
* 2370 5
+ 60292 38165
= 60291 60293
all 60294
spec 74 1719 6682
spec 60295 5 60296
spec 60290 2380 60297
subst 60234 60237 60200 60287 60298
refl 60231
law 60300
subst 60233 60225 60200 60299 60301
+ 1 60228
= 60229 60303
refl 60226
law 60305
subst 60304 59945 59935 59950 60306
subst 60230 60231 60201 60302 60307
* 60051 1
+ 59 47515
= 60309 60310
spec 79 1719 59136
spec 60311 59663 60312
subst 60199 60226 60201 60308 60313
subst 60199 60201 60056 60224 60314
refl 60196
law 60316
subst 60198 60190 60056 60315 60317
+ 1 60193
= 60194 60319
= 60192 1
* 51 2380
+ 1353 60322
* 51 27860
+ 16545 60324
= 60325 1
+ 5 60322
+ 17 60324
= 60328 25
spec 56 2380 6682
refl 60327
law 60331
subst 60329 60322 2380 60330 60332
+ 1 60324
= 60325 60334
refl 60323
law 60336
subst 60335 1353 5 40724 60337
subst 60326 60327 59663 60333 60338
* 51 25
+ 16545 55
= 60340 60341
spec 26619 5 26620
spec 60342 2380 60343
subst 60321 60323 59663 60339 60344
refl 60191
law 60346
subst 60320 60189 59663 60345 60347
subst 60195 60196 60057 60318 60348
* 60052 1
+ 55 60309
= 60350 60351
spec 26634 60048 26635
spec 60352 59663 60353
subst 60054 60191 60057 60349 60354
subst 60054 60057 59979 60188 60355
* 60049 475
* 60052 1002
= 60358 60350
refl 60357
law 60360
subst 60359 475 59663 59957 60361
* 1 1002
= 59604 60363
= 696 1
+ 60048 51
+ 60051 51
= 60367 1
+ 51 1719
+ 1 60369
spec 17904 1719 17906
+ 1719 51
+ 1 60372
+ 3718 51
+ 5 60374
= 60375 8
+ 1 3718
= 39976 60377
spec 15 1719 6682
spec 60378 51 60379
refl 60373
law 60381
subst 60376 60372 60369 60380 60382
+ 60051 1
+ 5 39976
= 60384 60385
spec 22 1719 17935
spec 60386 51 60387
subst 60368 60373 60370 60383 60388
subst 60368 60370 60049 60371 60389
s 60048
= 1 60367
+ 60048 0
s 60393
+ 60051 0
s 60395
= 60396 208
add0 60048
law 60398
refl 60394
law 60400
subst 60397 60393 60048 60399 60401
addS 60048 0
law 60403
subst 60368 60394 60391 60402 60404
refl 60366
law 60406
subst 60392 60366 60391 60405 60407
= 696 208
= 598 1
* 17947 5
= 60411 1
+ 1353 905
= 60413 1
+ 1 268
+ 5 905
= 60416 8
refl 60415
law 60418
subst 60417 268 1719 38870 60419
+ 1 905
= 60413 60421
refl 26629
law 60423
subst 60422 55 1 40442 60424
subst 60414 60415 60048 60420 60425
spec 53468 1 53469
subst 60412 26629 60048 60426 60427
= 598 64
refl 318
law 60430
subst 60429 313 21666 21723 60431
subst 60410 26628 60048 60428 60432
refl 474
law 60434
subst 60409 318 60048 60433 60435
subst 60365 60391 60366 60408 60436
subst 60365 60366 60049 60390 60437
refl 476
law 60439
subst 60364 474 60049 60438 60440
subst 60047 60357 60050 60362 60441
subst 60047 60050 59979 60356 60442
refl 477
law 60444
subst 60046 476 59979 60443 60445
subst 59606 59980 59614 60045 60446
subst 59606 59614 481 59975 60447
gen 60448
gen 60449
gen 60450
gen 60451
mp 486 59603 60452
intro 60453
imp 453 58524
all 60455
imp 60456 89
all 60457
imp 60458 89
imp 219 60459
all 60460
spec 60460 1 6682
mp 107 60462 40397
intro 60463
imp 317 58524
all 60465
imp 60466 89
all 60467
imp 60468 89
imp 409 60469
imp 60460 60470
all 60471
imp 3995 464
all 60473
imp 60474 89
all 60475
imp 60476 89
imp 112 60477
ind 60460
s 54805
* 60480 1
* 333 0
s 60482
= 60481 60483
imp 60484 89
all 60485
imp 60486 89
imp 3995 60487
all 60488
spec 60475 0 6682
mp 60489 60490 14757
intro 60491
intro 60492
mp 60478 60479 60493
spec 57789 5 57790
mp 117 60495 57792
mp 409 60496 6682
mp 219 6682 60497
* 6892 17
s 60499
= 58534 60500
imp 60501 89
all 60502
imp 60503 89
imp 54237 60504
all 60505
imp 60506 89
all 60507
imp 60508 89
* 414 5
= 60510 58698
imp 60511 89
all 60512
imp 60513 89
imp 60514 89
all 60515
* 544 5
= 60517 58709
imp 60518 89
all 60519
imp 60520 89
imp 60521 89
all 60522
imp 60523 89
imp 969 60524
imp 20421 60525
imp 57339 60526
imp 4234 60527
imp 6123 2863
imp 259 60529
all 60530
* 715 5
s 58734
= 60532 60533
imp 60534 89
all 60535
imp 60536 89
imp 60537 89
all 60538
imp 60539 89
imp 409 60540
imp 20072 60541
imp 60531 60542
imp 6081 60543
all 60544
imp 393 2462
imp 259 60546
all 60547
* 1409 5
* 4543 1
s 60550
= 60549 60551
imp 60552 89
all 60553
imp 60554 89
imp 60555 89
all 60556
imp 60557 89
imp 409 60558
imp 405 60559
imp 60548 60560
imp 5844 60561
all 60562
all 60563
spec 430 127 6682
spec 60564 17 60565
spec 60545 17 60566
spec 60528 5 60567
mp 389 60568 6682
mp 401 60569 6682
mp 20689 60570 20724
mp 1431 60571 6682
* 6937 17
s 60573
= 58830 60574
imp 60575 89
all 60576
imp 60577 89
imp 56725 60578
all 60579
imp 60580 89
all 60581
imp 60582 89
= 7 1480
imp 60584 89
all 60585
imp 60586 89
* 57564 1
* 7011 17
s 60589
= 60588 60590
imp 60591 89
all 60592
imp 60593 89
imp 60587 60594
all 60595
imp 60596 89
all 60597
imp 60598 89
* 142 60574
+ 60600 17
* 6937 60601
s 60602
= 58830 60603
imp 60604 89
all 60605
imp 60606 89
imp 56725 60607
all 60608
* 17 58698
+ 60610 1
spec 60597 60611 6682
* 1409 1
= 60613 5
imp 60614 89
all 60615
imp 60616 89
s 58901
* 58582 60618
* 127 60618
+ 60620 5
* 6892 60621
s 60622
= 1 60603
* 6937 1
s 60625
* 142 60626
+ 60627 1
* 6937 60628
s 60629
* 58804 60626
= 60630 60631
* 7011 1
s 60633
* 5 60634
+ 60635 1
* 7011 60636
s 60637
* 7011 5
s 60639
* 60640 60634
= 60638 60641
all 60642
spec 441 6892 6682
spec 60643 127 60644
spec 60632 5 60645
refl 60623
law 60647
subst 60624 60623 60619 60646 60648
imp 4991 89
* 58804 60574
= 58830 60651
imp 60652 89
all 60653
imp 60654 89
* 7011 394
s 60656
= 60613 60657
imp 60658 89
all 60659
imp 60660 89
* 60657 5
= 60613 60662
imp 60663 89
all 60664
imp 60665 89
imp 60661 60666
= 58765 17
imp 60668 89
all 60669
imp 60670 89
= 58765 69
imp 60672 89
all 60673
imp 60674 89
imp 60671 60675
all 60676
* 208 542
s 60678
spec 279 60679 6682
spec 60677 58582 60680
spec 60667 60618 60681
= 60588 60657
imp 60683 89
all 60684
imp 60685 89
imp 5991 60686
spec 60687 1 6682
spec 224 142 53988
spec 281 142 54238
mp 56725 60690 6682
mp 4247 60689 60691
mp 60650 60692 6682
mp 1010 60688 60693
mp 58834 60682 60694
mp 60655 6682 60695
intro 60696
* 7011 127
s 60698
* 60657 60699
= 60588 60700
imp 60701 89
all 60702
imp 60703 89
subst 1114 1 142 6682 6841
* 1480 720
s 60706
* 60707 1
= 60708 5
imp 60709 89
all 60710
imp 60711 89
* 60618 58582
= 1 60651
* 58804 1
* 1 58804
= 60715 60716
spec 66 58582 6682
spec 60717 60618 60718
refl 60619
law 60720
subst 60714 60619 60713 60719 60721
* 52060 1
= 60723 60574
imp 60724 89
all 60725
imp 60726 89
= 60708 60699
imp 60728 89
all 60729
imp 60730 89
* 60699 5
= 60708 60732
imp 60733 89
all 60734
imp 60735 89
imp 60731 60736
* 1923 1414
s 60738
* 60739 1
= 60740 17
imp 60741 89
all 60742
imp 60743 89
= 60740 69
imp 60745 89
all 60746
imp 60747 89
imp 60744 60748
all 60749
spec 279 52031 6682
spec 60750 60618 60751
spec 60737 58582 60752
* 52031 17
= 60754 60618
spec 60725 17 6682
mp 60755 60756 6682
intro 60757
mp 60727 60753 60758
subst 60712 60713 60619 60722 60759
subst 60704 142 1 60705 60760
mp 60655 6682 60761
intro 60762
mp 60650 60697 60763
intro 60764
dne 60765
subst 60617 60619 60623 60649 60766
intro 60767
gen 60768
mp 60609 60612 60769
intro 60770
mp 60599 6682 60771
intro 60772
gen 60773
mp 60513 6682 60774
intro 60775
dne 60776
mp 60583 6682 60777
intro 60778
gen 60779
mp 60516 60572 60780
intro 60781
dne 60782
mp 60509 6682 60783
intro 60784
gen 60785
mp 60458 60498 60786
intro 60787
dne 60788
intro 60789
intro 60790
gen 60791
mp 60472 60494 60792
mp 60461 60464 60793
intro 60794
intro 60795
gen 60796
gen 60797
mp 473 60454 60798
intro 60799
* 17 53275
+ 60801 5
* 127 60802
s 60803
= 60804 1
* 5 1276
* 1 60806
+ 2005 3855
+ 60807 60808
+ 51 60809
s 378
* 60811 53275
= 1 60812
= 60812 1
+ 51 3855
+ 51 2005
* 60815 60816
+ 51 2380
* 60818 53309
= 60819 1
+ 60807 3855
+ 60816 60821
* 5 59607
+ 60823 2380
+ 53309 60824
= 60825 1
+ 2005 60821
+ 51 60827
+ 3692 60824
+ 51 60829
= 60830 246
+ 60823 1
+ 3692 60832
+ 60823 41456
= 60833 60834
+ 2375 8
+ 5 53313
= 60836 60837
all 60838
spec 34 2005 6682
spec 60839 60807 60840
spec 60835 3855 60841
refl 60828
law 60843
subst 60831 60827 60809 60842 60844
+ 53309 1
+ 51 41456
= 60846 60847
spec 21692 2005 21693
spec 60848 60821 60849
subst 60826 60828 60810 60845 60850
* 51 60816
* 3855 60816
+ 60852 60853
* 51 53309
* 2380 53309
+ 60855 60856
= 60857 1
+ 60816 60853
+ 53309 60856
= 60860 60846
= 60856 1
+ 3855 60807
spec 22694 60807 22695
* 3855 2005
+ 59883 60865
* 2380 51
* 2380 3692
+ 60867 60868
= 60869 1
+ 3855 60865
+ 2380 60868
= 60872 22692
= 60868 1
* 1 1276
* 5 60875
* 5 52808
* 17 60877
= 60878 1
* 64 1276
spec 28040 1276 28042
* 59 1276
* 69 52808
* 1 52808
= 60883 60884
refl 60882
law 60886
subst 60885 59 64 28049 60887
= 1 60883
spec 84 1276 28059
subst 60889 60882 60876 60890 60887
subst 60879 60882 60880 60888 60891
subst 60879 60880 60807 60881 60892
* 17 2005
* 5 60894
* 127 3692
* 17 60896
= 60897 70
= 60896 1
* 2005 17
spec 48354 17 48355
* 70 17
* 163 127
= 60903 1719
refl 60902
law 60905
subst 60904 70 2005 40510 60906
= 1 60903
spec 28056 17 48363
subst 60908 60902 60894 60909 60906
subst 60899 60902 60900 60907 60910
subst 60899 60900 60875 60901 60911
refl 60895
law 60913
subst 60898 60894 60875 60912 60914
spec 31083 2005 31084
subst 60874 60895 60876 60915 60916
subst 60874 60876 60807 60893 60917
refl 60871
law 60919
subst 60873 60865 60807 60918 60920
+ 1 60868
= 60869 60922
spec 53 3855 6682
refl 60866
law 60925
subst 60923 59883 3855 60924 60926
subst 60870 60871 60863 60921 60927
* 2380 246
+ 60867 31081
= 60929 60930
* 27860 8
+ 48346 31123
= 60932 60933
all 60934
spec 74 3855 6682
spec 60935 51 60936
spec 60931 2005 60937
subst 60862 60866 60863 60928 60938
subst 60862 60863 60821 60864 60939
refl 60859
law 60941
subst 60861 60853 60821 60940 60942
+ 1 60856
= 60857 60944
= 60855 1
* 51 2005
+ 1167 60947
* 51 3692
+ 1167 60949
= 60950 1
+ 51 60947
+ 51 60949
= 60953 246
spec 56 2005 6682
refl 60952
law 60956
subst 60954 60947 2005 60955 60957
+ 1 60949
= 60950 60959
refl 60948
law 60961
subst 60960 1167 51 26608 60962
subst 60951 60952 60816 60958 60963
spec 26615 2005 26621
subst 60946 60948 60816 60964 60965
refl 60854
law 60967
subst 60945 60852 60816 60966 60968
subst 60858 60859 60822 60943 60969
* 60818 1
+ 55 31081
= 60971 60972
spec 26634 3855 26635
spec 60973 60816 60974
subst 60820 60854 60822 60970 60975
subst 60820 60822 60810 60851 60976
* 60815 432
* 60818 53275
= 60979 60971
= 53275 1
+ 2005 51
+ 1 3692
= 41456 60983
spec 15 2005 6682
spec 60984 51 60985
s 2005
= 1 53312
= 53312 1
+ 2005 0
s 60990
= 53328 208
add0 2005
law 60993
refl 60991
law 60995
subst 60992 60990 2005 60994 60996
addS 2005 0
law 60998
subst 60989 60991 60987 60997 60999
refl 60982
law 61001
subst 60988 60982 60987 61000 61002
= 53275 208
refl 432
law 61005
subst 61004 70 2005 40510 61006
subst 60981 60987 60982 61003 61007
subst 60981 60982 60816 60986 61008
refl 60978
law 61010
subst 60980 432 60816 61009 61011
* 1 53275
= 60812 61013
= 60811 1
+ 3855 51
spec 22694 51 22695
s 3855
+ 2380 51
= 1 61019
= 61019 1
+ 3855 0
s 61022
s 28383
= 61024 208
add0 3855
law 61026
refl 61023
law 61028
subst 61025 61022 3855 61027 61029
addS 3855 0
law 61031
subst 61021 61023 61018 61030 61032
refl 61016
law 61034
subst 61020 61016 61018 61033 61035
= 60811 208
refl 437
law 61038
subst 61037 69 3855 22686 61039
subst 61015 61018 61016 61036 61040
subst 61015 61016 60815 61017 61041
refl 438
law 61043
subst 61014 437 60815 61042 61044
subst 60814 60978 60817 61012 61045
subst 60814 60817 60810 60977 61046
subst 60813 438 60810 61047 61044
+ 60809 51
+ 3692 2380
+ 60823 61050
+ 61051 51
= 61052 1
+ 51 60808
+ 60807 61054
+ 60823 246
+ 51 60832
= 61056 61057
* 17 59627
+ 61059 8
+ 61059 1
+ 5 61061
= 61060 61062
all 61063
spec 34 60807 6682
spec 61064 51 61065
spec 61058 60808 61066
+ 60808 51
+ 60807 61068
+ 61050 51
+ 60823 61070
= 61071 60832
= 61070 1
+ 2005 60815
+ 3692 246
= 61075 60847
spec 60839 51 60840
spec 61076 3855 61077
+ 2005 61016
+ 3692 61019
= 61080 41456
refl 61079
law 61082
subst 61081 61016 60815 61017 61083
+ 61050 1
+ 3692 22692
= 61085 61086
+ 2375 5
+ 61088 1
= 61089 60836
all 61090
spec 23 2005 6682
spec 61091 3855 61092
spec 61087 51 61093
subst 61073 61079 61074 61084 61094
subst 61073 61074 61054 61078 61095
refl 61069
law 61097
subst 61072 61068 61054 61096 61098
+ 61051 1
+ 60823 61085
= 61100 61101
+ 61059 5
+ 61103 1
= 61104 61060
all 61105
spec 23 60807 6682
spec 61106 60808 61107
spec 61102 51 61108
subst 61053 61069 61055 61099 61109
subst 61053 61055 60810 61067 61110
s 60809
= 1 61052
+ 60809 0
s 61114
+ 61051 0
s 61116
= 61117 208
add0 60809
law 61119
refl 61115
law 61121
subst 61118 61114 60809 61120 61122
addS 60809 0
law 61124
subst 61053 61115 61112 61123 61125
refl 61049
law 61127
subst 61113 61049 61112 61126 61128
= 60804 208
= 60803 1
* 1 3855
+ 61132 5
+ 1 61133
* 17 61134
+ 31078 17
+ 5 61136
* 127 61137
= 61138 1
* 17 61133
+ 70 61140
* 127 61136
+ 163 61142
= 61143 1
+ 2005 61140
+ 3692 61142
= 61146 41456
= 61142 1
* 17 61132
+ 61149 69
* 127 31078
+ 61151 378
= 61152 1
+ 60807 69
+ 60823 378
= 61155 60832
refl 61154
law 61157
subst 61156 69 3855 22686 61158
= 61152 22799
= 61151 1
* 17 3855
* 1 61162
* 5 60246
= 61164 59
= 60246 1
* 3855 17
spec 31083 17 31084
* 69 17
= 60252 1719
refl 61169
law 61171
subst 61170 69 3855 22686 61172
= 1 60252
spec 31105 17 31111
subst 61174 61169 61162 61175 61172
subst 61166 61169 61167 61173 61176
subst 61166 61167 60806 61168 61177
refl 61163
law 61179
subst 61165 61162 60806 61178 61180
* 2005 3855
spec 48354 3855 48355
* 70 3855
* 163 2380
= 61185 47486
refl 61184
law 61187
subst 61186 70 2005 40510 61188
= 1 61185
spec 28056 3855 48363
subst 61190 61184 61149 61191 61188
subst 61161 61184 61182 61189 61192
subst 61161 61182 61163 61183 61193
subst 61161 61163 60807 61181 61194
refl 61150
law 61196
subst 61160 61149 60807 61195 61197
subst 61153 61154 60821 61159 61198
+ 31078 1
* 127 61200
+ 61151 268
= 61201 61202
spec 22812 61132 22813
spec 61203 5 61204
subst 61148 61150 60821 61199 61205
refl 61145
law 61207
subst 61147 61140 60821 61206 61208
+ 1 61142
= 61143 61210
refl 61141
law 61212
subst 61211 70 2005 40510 61213
subst 61144 61145 60827 61209 61214
spec 22812 1 22813
spec 59079 61133 61216
subst 61139 61141 60827 61215 61217
subst 61139 60827 60809 60842 61218
= 60803 268
= 60802 1
+ 61133 1
+ 61136 5
= 61223 1
+ 61132 13
+ 31078 8
+ 5 61200
= 61226 61227
* 17 27860
+ 61229 8
+ 61229 1
+ 5 61231
= 61230 61232
all 61233
spec 34 61132 6682
spec 61234 1 61235
spec 61228 5 61236
+ 61132 8
+ 31078 18
= 61239 61200
refl 61238
law 61241
subst 61240 8 13 24911 61242
+ 61136 1
+ 31078 25
= 61244 61245
+ 61229 5
+ 61247 1
= 61248 61230
all 61249
spec 23 61132 6682
spec 61250 5 61251
spec 61246 1 61252
subst 61224 61238 61225 61243 61253
subst 61224 61225 61134 61237 61254
= 60802 13
= 60801 1
* 5 60816
* 17 53309
= 61259 1
+ 5 61132
spec 18952 61132 18953
* 5 2005
+ 41539 61263
+ 22790 31101
= 61265 1
+ 5 61263
+ 17 31101
= 61268 25
= 31101 1
* 64 17
spec 28040 17 28042
* 59 17
= 30486 1719
refl 61273
law 61275
subst 61274 59 64 28049 61276
= 1 30486
spec 84 17 28059
subst 61278 61273 61263 61279 61276
subst 61270 61273 61271 61277 61280
subst 61270 61271 61132 61272 61281
refl 61267
law 61283
subst 61269 61263 61132 61282 61284
+ 1 31101
= 61265 61286
refl 61264
law 61288
subst 61287 41539 5 44457 61289
subst 61266 61267 61261 61285 61290
spec 59095 2005 59096
subst 61260 61264 61261 61291 61292
subst 61260 61261 61133 61262 61293
= 60801 70
refl 433
law 61296
subst 61295 432 60816 61009 61297
subst 61257 61258 61133 61294 61298
refl 434
law 61300
subst 61256 433 61133 61299 61301
subst 61221 61222 61134 61255 61302
refl 435
law 61304
subst 61220 434 61134 61303 61305
subst 61131 61135 60809 61219 61306
refl 436
law 61308
subst 61130 435 60809 61307 61309
subst 60805 61112 61049 61129 61310
subst 60805 61049 60810 61111 61311
subst 60805 60810 438 61048 61312
gen 61313
gen 61314
gen 61315
mp 442 60800 61316
intro 61317
* 43669 5
* 52031 1
s 61320
= 61319 61321
imp 61322 89
all 61323
imp 61324 89
imp 61325 89
all 61326
imp 61327 89
= 58 394
imp 61329 89
all 61330
spec 57338 208 6682
spec 250 1 6682
mp 250 61332 61333
spec 29448 127 29449
+ 208 5
= 61336 17
spec 451 5 6682
+ 6 17
= 61339 1
+ 51 13
+ 183 5
= 1 61342
= 61342 1
+ 22137 5
= 61345 1
+ 51 18
= 61347 246
refl 17903
law 61349
subst 61348 8 13 24911 61350
+ 22137 1
= 61352 17707
spec 21692 5 21693
spec 61353 1 61354
subst 61346 17903 61341 61351 61355
= 61342 13
refl 7
law 61358
subst 61357 6 17682 22295 61359
subst 61344 21690 61341 61356 61360
subst 61343 7 61341 61361 61359
+ 246 5
spec 21691 5 53746
= 61339 42
refl 61336
law 61366
subst 61365 208 246 40449 61367
subst 61340 61363 61341 61364 61368
subst 61340 61341 7 61362 61369
subst 61340 7 17 6682 61370
mp 61337 61338 61371
intro 61372
mp 453 61335 61373
mp 5933 61374 6682
mp 969 61334 61375
* 57466 5
s 60723
= 61377 61378
imp 61379 89
all 61380
imp 61381 89
imp 61382 89
all 61383
imp 61384 89
* 43669 1
* 43668 43668
* 43668 61387
s 61388
= 61386 61389
imp 61390 89
all 61391
= 246 43668
imp 61393 89
all 61394
imp 61395 89
spec 376 410 6682
spec 42691 394 42692
mp 32983 61398 32985
mp 6081 61399 6682
mp 61396 61397 61400
* 593 720
s 61402
* 61403 5
s 60708
= 61404 61405
imp 61406 89
all 61407
imp 61408 89
imp 61409 89
all 61410
imp 61411 89
* 591 57465
* 53096 61413
+ 61414 5
* 57466 61415
= 61416 61378
imp 61417 89
all 61418
imp 61419 89
* 313 43668
* 12350 61421
+ 61422 1
spec 61410 61423 6682
* 43669 61423
* 52031 61422
s 61426
= 61425 61427
spec 61418 61422 6682
= 61416 1
* 43669 61422
+ 61431 61386
* 57466 61414
+ 61433 61377
= 61434 1
+ 61431 61389
* 57465 57465
* 57465 61437
s 61438
+ 61433 61439
= 61440 1
* 543 61422
s 61442
+ 61431 61443
* 3530 61414
s 61445
+ 61433 61446
= 61447 1
+ 43669 543
* 61449 61422
s 61450
+ 57466 3530
* 61452 61414
s 61453
* 1 61414
s 61455
= 61454 61456
= 1 52060
= 52060 1
+ 313 183
* 61460 542
s 61461
* 21654 549
s 61463
= 61464 1
+ 43668 543
s 61466
= 1 61452
+ 57466 1
+ 57465 1
s 61470
= 61469 61471
spec 11 43668 6682
spec 61472 543 61473
refl 61449
law 61475
subst 61468 61449 61467 61474 61476
= 61464 208
* 21654 1
+ 601 318
= 61479 61480
+ 593 5
* 61482 1
+ 32479 59
= 61483 61484
all 61485
spec 80 313 6682
spec 61486 183 61487
spec 61481 542 61488
refl 61462
law 61490
subst 61478 61461 61466 61489 61491
subst 61465 61467 61449 61477 61492
s 22072
= 52060 61494
+ 313 17
s 61496
= 1 21654
addS 313 17
law 61499
refl 61460
law 61501
subst 61498 61460 61497 61500 61502
= 593 208
+ 591 127
= 1 61505
refl 61496
law 61507
subst 61506 61496 142 6682 61508
refl 591
law 61510
subst 61504 142 61496 61509 61511
subst 21729 61497 61460 61503 61512
refl 52031
law 61514
subst 61495 591 61460 61513 61515
subst 61459 61462 61449 61493 61516
subst 61458 52031 61449 61517 61515
refl 61451
law 61519
subst 61457 61449 52031 61518 61520
+ 61431 61442
s 61522
+ 61433 61445
s 61524
= 61525 208
= 1 61453
* 61452 1
* 57466 1
* 3530 1
+ 61529 61530
= 61528 61531
+ 61403 5
* 61533 1
* 61403 1
+ 61535 59
= 61534 61536
all 61537
spec 80 43669 6682
spec 61538 543 61539
spec 61532 61422 61540
refl 61450
law 61542
subst 61527 61450 61522 61541 61543
refl 61523
law 61545
subst 61526 61522 61450 61544 61546
addS 61431 61442
law 61548
subst 61448 61523 61451 61547 61549
subst 61448 61451 61427 61521 61550
+ 61433 208
= 61440 61552
= 1 61445
= 61445 1
* 183 12350
* 542 61421
* 61556 61557
* 549 61413
* 1 61559
= 61560 61438
* 313 53096
= 1 61562
= 61562 1
* 313 3089
* 591 43443
= 61566 601
refl 61565
law 61568
subst 61567 3089 542 6682 61569
+ 31078 3692
+ 3855 61571
+ 5 61572
= 1 61566
= 61566 1
+ 5 3855
* 21666 61576
* 17947 59609
= 61578 1
+ 61576 61571
+ 59609 1
+ 17 22692
= 61581 61582
spec 9529 3855 9530
spec 61583 61571 61584
* 51 61576
* 127 61576
+ 61586 61587
* 51 59609
* 142 59609
+ 61589 61590
= 61591 1
+ 61576 61587
+ 59609 61590
= 61594 61581
= 61590 1
+ 3692 31078
spec 53315 31078 53316
* 127 3855
+ 163 61599
* 142 2380
+ 161 61601
= 61602 1
+ 3692 61599
+ 2375 61601
= 61605 53313
= 61601 1
* 5 378
* 17 1001
= 61609 70
refl 61608
law 61611
subst 61610 378 2380 28379 61612
* 3692 17
spec 38147 17 38148
* 163 17
* 161 127
= 61617 1719
refl 61616
law 61619
subst 61618 163 3692 31119 61620
= 1 61617
spec 49813 17 49814
subst 61622 61616 61599 61623 61620
subst 61607 61616 61614 61621 61624
subst 61607 61614 61608 61615 61625
subst 61607 61608 31078 61613 61626
refl 61604
law 61628
subst 61606 61599 31078 61627 61629
+ 1 61601
= 61602 61631
refl 61600
law 61633
subst 61632 163 3692 31119 61634
subst 61603 61604 61597 61630 61635
* 142 25
+ 161 907
= 61637 61638
* 394 8
+ 872 874
= 61640 61641
all 61642
spec 74 127 6682
spec 61643 5 61644
spec 61639 3855 61645
subst 61596 61600 61597 61636 61646
subst 61596 61597 61571 61598 61647
refl 61593
law 61649
subst 61595 61587 61571 61648 61650
+ 1 61590
= 61591 61652
= 61589 1
* 51 3855
+ 1353 61655
+ 16545 60322
= 61657 1
+ 5 61655
+ 17 60322
= 61660 25
spec 56 3855 6682
refl 61659
law 61663
subst 61661 61655 3855 61662 61664
+ 1 60322
= 61657 61666
refl 61656
law 61668
subst 61667 1353 5 40724 61669
subst 61658 61659 61576 61665 61670
spec 60342 3855 60343
subst 61654 61656 61576 61671 61672
refl 61588
law 61674
subst 61653 61586 61576 61673 61675
subst 61592 61593 61580 61651 61676
spec 53468 61576 53469
subst 61579 61588 61580 61677 61678
subst 61579 61580 61573 61585 61679
* 21666 3089
* 17947 43443
= 61682 53466
= 43443 1
* 22137 5
* 21666 17
= 61686 1
+ 1353 69
+ 16545 378
= 61689 1
+ 5 69
+ 17 378
= 61692 25
refl 61691
law 61694
subst 61693 69 3855 22686 61695
= 61689 22799
refl 61688
law 61698
subst 61697 1353 5 40724 61699
subst 61690 61691 61576 61696 61700
spec 26630 5 26636
subst 61687 61688 61576 61701 61702
= 43443 2005
refl 3089
law 61705
subst 61704 183 22137 22342 61706
subst 61684 61685 61576 61703 61707
refl 61681
law 61709
subst 61683 3089 61576 61708 61710
* 1 43443
= 61566 61712
subst 61713 313 21666 21723 61569
subst 61575 61681 61577 61711 61714
subst 61575 61577 61573 61680 61715
subst 61574 61565 61573 61716 61569
* 22137 53445
+ 17 2375
* 21666 61719
= 61720 1
+ 3855 31078
+ 53445 61722
+ 2380 61229
+ 61719 61724
= 61725 1
+ 3692 61722
+ 5 61727
+ 2375 61724
+ 17 61729
= 61730 25
= 61729 1
+ 3855 61597
+ 2375 61229
+ 2380 61734
= 61735 22692
refl 61733
law 61737
subst 61736 61597 61571 61598 61738
+ 2375 22692
+ 2380 53313
= 61740 61741
+ 1488 8
+ 1488 1
+ 5 61744
= 61743 61745
all 61746
spec 34 3692 6682
spec 61747 3855 61748
spec 61742 31078 61749
subst 61732 61733 61572 61739 61750
refl 61728
law 61752
subst 61731 61727 61572 61751 61753
+ 61719 1
+ 17 53313
= 61755 61756
spec 9529 3692 9530
spec 61757 61722 61758
subst 61726 61728 61573 61754 61759
* 51 53445
* 17 53445
+ 61761 61762
* 51 61719
* 127 61719
+ 61764 61765
= 61766 1
+ 53445 61762
+ 61719 61765
= 61769 61755
= 61765 1
+ 69 31101
+ 378 31102
= 61773 1
+ 3855 31101
+ 2380 31102
= 61776 22692
refl 61775
law 61778
subst 61777 31101 31078 31115 61779
+ 1 31102
= 61773 61781
refl 61772
law 61783
subst 61782 69 3855 22686 61784
subst 61774 61775 61722 61780 61785
* 127 25
+ 378 268
= 61787 61788
spec 22812 5 22813
spec 61789 3692 61790
subst 61771 61772 61722 61786 61791
refl 61768
law 61793
subst 61770 61762 61722 61792 61794
+ 1 61765
= 61766 61796
= 61764 1
+ 1353 60949
* 51 2375
+ 16545 61800
= 61801 1
+ 5 60949
+ 17 61800
= 61804 25
spec 56 3692 6682
refl 61803
law 61807
subst 61805 60949 3692 61806 61808
+ 1 61800
= 61801 61810
refl 61799
law 61812
subst 61811 1353 5 40724 61813
subst 61802 61803 53445 61809 61814
spec 60342 3692 60343
subst 61798 61799 53445 61815 61816
refl 61763
law 61818
subst 61797 61761 53445 61817 61819
subst 61767 61768 61723 61795 61820
spec 26630 53445 26636
subst 61721 61763 61723 61821 61822
subst 61721 61723 61573 61760 61823
* 22137 12350
* 21666 53096
= 61826 26628
refl 61825
law 61828
subst 61827 12350 53445 53476 61829
* 1 53096
= 61562 61831
refl 61556
law 61833
subst 61832 183 22137 22342 61834
subst 61564 61825 61718 61830 61835
subst 61564 61718 61573 61824 61836
subst 61564 61573 61565 61717 61837
subst 61564 61565 43668 61570 61838
subst 61563 61556 43668 61839 61834
* 57465 1
= 61841 61438
= 1 61559
= 61559 1
* 542 313
* 61845 43668
* 549 591
* 61847 57465
* 1 57465
= 61848 61849
spec 22073 313 22074
refl 61846
law 61852
subst 61850 61845 43668 61851 61853
= 1 61848
* 61847 1
* 549 601
= 61856 61857
spec 38451 313 38452
spec 61858 43668 61859
subst 61855 61846 61557 61860 61853
subst 61844 61846 61387 61854 61861
refl 61557
law 61863
subst 61843 61557 61387 61862 61864
refl 61388
law 61866
subst 61842 61387 61557 61865 61867
subst 61561 43668 61556 61840 61868
* 53096 1
* 3530 61870
* 61562 2517
= 61871 61872
* 32406 59
* 598 2924
= 61874 61875
all 61876
* 42596 59
* 1551 70
= 61878 61879
all 61880
all 61881
spec 384 183 6682
spec 61882 542 61883
spec 61877 12350 61884
spec 61873 61421 61885
subst 61555 61558 61388 61869 61886
refl 61442
law 61888
subst 61554 61442 61388 61887 61889
refl 61436
law 61891
subst 61553 61388 61442 61890 61892
subst 61441 61444 61427 61551 61893
+ 61433 1
= 61434 61895
refl 61432
law 61897
subst 61896 61386 61389 6682 61898
subst 61435 61436 61427 61894 61899
+ 61414 1
* 57466 61901
+ 61433 61529
= 61902 61903
* 61403 8
+ 61404 61535
= 61905 61906
all 61907
spec 74 43669 6682
spec 61908 61422 61909
spec 61904 1 61910
subst 61430 61432 61427 61900 61911
mp 61428 61429 61912
intro 61913
mp 61420 61424 61914
intro 61915
mp 61412 6682 61916
intro 61917
gen 61918
mp 61392 61401 61919
intro 61920
dne 61921
mp 61385 6682 61922
intro 61923
gen 61924
mp 61331 61376 61925
intro 61926
dne 61927
mp 61328 6682 61928
intro 61929
gen 61930
mp 408 6682 61931
intro 61932
dne 61933
intro 61934
intro 61935
intro 61936
intro 61937
gen 61938
gen 61939
gen 61940
gen 61941
mp 431 61318 61942
intro 61943
* 1001 69
= 61945 1
* 127 83
* 127 69
* 142 61948
= 61949 1
* 127 28039
* 161 163
= 1 61952
spec 49813 70 49814
refl 380
law 61955
subst 61953 380 61951 61954 61956
= 61949 907
= 61948 1
= 1 31116
= 31116 1
= 31116 70
refl 28039
law 61963
subst 61962 70 2005 40510 61964
subst 61961 61263 61132 61282 61965
subst 61960 28039 61132 61966 61964
* 17 64
= 61599 1
= 61608 59
refl 2614
law 61971
subst 61970 69 3855 22686 61972
* 2005 5
spec 48354 5 48355
* 70 5
= 61616 2005
refl 61976
law 61978
subst 61977 70 2005 40510 61979
= 1 61616
spec 28056 5 48363
subst 61981 61976 61968 61982 61979
subst 61969 61976 61974 61980 61983
subst 61969 61974 2614 61975 61984
subst 61969 2614 61132 61973 61985
= 61948 268
refl 83
law 61988
subst 61987 59 64 28049 61989
subst 61959 61968 61132 61986 61990
subst 61959 61132 28039 61967 61991
refl 61947
law 61993
subst 61958 83 28039 61992 61994
subst 61950 61951 380 61957 61995
spec 60260 59 60261
subst 61946 61947 380 61996 61997
gen 61998
gen 61999
gen 62000
gen 62001
mp 385 61944 62002
intro 62003
* 17 1276
s 62005
= 3208 62006
imp 62007 89
all 62008
imp 62009 89
s 59
* 6 62011
= 62012 371
spec 62008 62011 6682
s 64
* 208 62015
* 1 52621
s 62017
= 62016 62018
* 6 5
s 62020
* 28222 62021
= 62022 1
+ 52621 62017
+ 52621 62024
+ 52621 62025
+ 1 62026
+ 1 62027
+ 1 62028
+ 51 62029
+ 51 62030
* 208 53048
s 62032
* 6 1181
s 62034
= 1 62035
= 62035 1
+ 62030 51
+ 369 370
+ 369 62039
+ 369 62040
+ 5 62041
+ 5 62042
+ 5 62043
+ 51 62044
+ 62045 51
= 62046 1
+ 62029 51
+ 51 62048
+ 62044 51
+ 51 62050
= 62051 246
= 62050 1
+ 51 62028
+ 1 62054
spec 17904 62028 17906
+ 62028 51
+ 1 62057
+ 62043 51
+ 5 62059
= 62060 8
= 62059 1
+ 51 62027
+ 1 62063
spec 17904 62027 17906
+ 62027 51
+ 1 62066
+ 62042 51
+ 5 62068
= 62069 8
= 62068 1
+ 51 62026
+ 1 62072
spec 17904 62026 17906
+ 62026 51
+ 1 62075
+ 62041 51
+ 5 62077
= 62078 8
= 62077 1
+ 51 62025
+ 52621 62081
+ 369 246
= 62083 53848
spec 53839 51 53840
spec 62084 62025 62085
+ 62025 51
+ 52621 62087
+ 62040 51
+ 369 62089
= 62090 1187
= 62089 1
+ 51 62024
+ 52621 62093
spec 62084 62024 62085
+ 62024 51
+ 52621 62096
+ 62039 51
+ 369 62098
= 62099 1187
= 62098 1
+ 51 62017
+ 52621 62102
spec 62084 62017 62085
+ 62017 51
+ 52621 62105
+ 370 51
+ 369 62107
= 62108 1187
+ 370 1
+ 1 370
= 62110 62111
spec 15 62017 6682
spec 62112 51 62113
refl 62106
law 62115
subst 62109 62105 62102 62114 62116
+ 62039 1
+ 369 62110
= 62118 62119
+ 1276 5
+ 62121 1
= 62122 53836
all 62123
spec 23 52621 6682
spec 62124 62017 62125
spec 62120 51 62126
subst 62101 62106 62103 62117 62127
subst 62101 62103 62093 62104 62128
refl 62097
law 62130
subst 62100 62096 62093 62129 62131
+ 62040 1
+ 369 62118
= 62133 62134
spec 62124 62024 62125
spec 62135 51 62136
subst 62092 62097 62094 62132 62137
subst 62092 62094 62081 62095 62138
refl 62088
law 62140
subst 62091 62087 62081 62139 62141
+ 62041 1
+ 369 62133
= 62143 62144
spec 62124 62025 62125
spec 62145 51 62146
subst 62080 62088 62082 62142 62147
subst 62080 62082 62072 62086 62148
refl 62076
law 62150
subst 62079 62075 62072 62149 62151
+ 62042 1
+ 5 62143
= 62153 62154
spec 22 62026 17935
spec 62155 51 62156
subst 62071 62076 62073 62152 62157
subst 62071 62073 62063 62074 62158
refl 62067
law 62160
subst 62070 62066 62063 62159 62161
+ 62043 1
+ 5 62153
= 62163 62164
spec 22 62027 17935
spec 62165 51 62166
subst 62062 62067 62064 62162 62167
subst 62062 62064 62054 62065 62168
refl 62058
law 62170
subst 62061 62057 62054 62169 62171
+ 62044 1
+ 5 62163
= 62173 62174
spec 22 62028 17935
spec 62175 51 62176
subst 62053 62058 62055 62172 62177
subst 62053 62055 62030 62056 62178
refl 62049
law 62180
subst 62052 62048 62030 62179 62181
+ 62045 1
+ 51 62173
= 62183 62184
spec 21692 62029 21693
spec 62185 51 62186
subst 62047 62049 62031 62182 62187
s 62030
= 1 62046
+ 62030 0
s 62191
+ 62045 0
s 62193
= 62194 208
add0 62030
law 62196
refl 62192
law 62198
subst 62195 62191 62030 62197 62199
addS 62030 0
law 62201
subst 62047 62192 62189 62200 62202
refl 62038
law 62204
subst 62190 62038 62189 62203 62205
= 62035 208
= 62034 1
* 246 53740
+ 5 369
+ 5 62210
+ 51 62211
* 17682 62212
= 62213 1
+ 1 62025
+ 53740 62215
+ 5 62040
+ 62212 62217
= 62218 1
+ 53739 62215
+ 51 62220
+ 62211 62217
+ 51 62222
= 62223 246
= 62222 1
+ 53738 62215
+ 1 62226
+ 62210 62217
+ 5 62228
= 62229 8
= 62228 1
+ 52621 62215
+ 1 62232
+ 369 62217
+ 5 62234
= 62235 8
spec 53835 62025 53841
refl 62233
law 62238
subst 62236 62232 62027 62237 62239
+ 62210 1
= 62241 53834
spec 22 52621 17935
spec 62242 62215 62243
subst 62231 62233 62028 62240 62244
refl 62227
law 62246
subst 62230 62226 62028 62245 62247
+ 62211 1
+ 5 62241
= 62249 62250
spec 22 53738 17935
spec 62251 62215 62252
subst 62225 62227 62029 62248 62253
refl 62221
law 62255
subst 62224 62220 62029 62254 62256
+ 62212 1
+ 51 62249
= 62258 62259
spec 21692 53739 21693
spec 62260 62215 62261
subst 62219 62221 62030 62257 62262
* 51 53740
* 1 53740
+ 62264 62265
* 51 62212
* 5 62212
+ 62267 62268
= 62269 1
+ 53740 62265
+ 62212 62268
= 62272 62258
= 62268 1
* 1 53739
+ 52 62275
* 5 62211
+ 41539 62277
= 62278 1
+ 1 62275
+ 5 62277
= 62281 8
= 62277 1
* 1 53738
+ 52621 62284
* 5 62210
+ 369 62286
= 62287 1187
* 5 8
+ 369 59
= 62289 62290
spec 73 1 41549
spec 62291 52621 62292
refl 62285
law 62294
subst 62288 62284 62024 62293 62295
spec 62291 53738 62292
subst 62283 62285 62025 62296 62297
refl 62280
law 62299
subst 62282 62275 62025 62298 62300
+ 1 62277
= 62278 62302
refl 62276
law 62304
subst 62303 52 1 41557 62305
subst 62279 62280 62215 62301 62306
spec 41564 53739 41565
subst 62274 62276 62215 62307 62308
refl 62271
law 62310
subst 62273 62265 62215 62309 62311
+ 1 62268
= 62269 62313
= 62267 1
* 51 53739
+ 1167 62316
* 51 62211
+ 1167 62318
= 62319 1
+ 51 62316
+ 51 62318
= 62322 246
= 62318 1
* 51 53738
+ 55 62325
* 51 62210
+ 1353 62327
= 62328 1
+ 1 62325
+ 5 62327
= 62331 8
= 62327 1
* 51 52621
+ 55 62334
* 51 369
+ 1353 62336
= 62337 1
+ 1 62334
+ 5 62336
= 62340 8
spec 56 52621 6682
refl 62339
law 62343
subst 62341 62334 52621 62342 62344
+ 1 62336
= 62337 62346
refl 62335
law 62348
subst 62347 55 1 40442 62349
subst 62338 62339 53738 62345 62350
spec 26619 1 26620
spec 26618 52621 62352
subst 62333 62335 53738 62351 62353
refl 62330
law 62355
subst 62332 62325 53738 62354 62356
+ 1 62327
= 62328 62358
refl 62326
law 62360
subst 62359 55 1 40442 62361
subst 62329 62330 53739 62357 62362
spec 26618 53738 62352
subst 62324 62326 53739 62363 62364
refl 62321
law 62366
subst 62323 62316 53739 62365 62367
+ 1 62318
= 62319 62369
refl 62317
law 62371
subst 62370 1167 51 26608 62372
subst 62320 62321 53740 62368 62373
spec 26615 53739 26621
subst 62315 62317 53740 62374 62375
refl 62266
law 62377
subst 62314 62264 53740 62376 62378
subst 62270 62271 62216 62312 62379
spec 26633 53740 53793
subst 62214 62266 62216 62380 62381
subst 62214 62216 62030 62263 62382
* 246 53048
* 17682 1181
= 62385 26631
refl 62384
law 62387
subst 62386 53048 53740 53809 62388
* 1 1181
= 62034 62390
refl 62032
law 62392
subst 62391 208 246 40449 62393
subst 62208 62384 62209 62389 62394
subst 62208 62209 62030 62383 62395
refl 62033
law 62397
subst 62207 62032 62030 62396 62398
subst 62037 62189 62038 62206 62399
subst 62037 62038 62031 62188 62400
subst 62036 62033 62031 62401 62398
+ 51 53738
* 52415 62403
+ 51 17682
+ 51 62210
* 62405 62406
= 62407 1
+ 1 62215
+ 51 62409
+ 62403 62410
+ 5 62217
+ 51 62412
+ 62406 62413
= 62414 1
+ 53738 62410
+ 51 62416
+ 62210 62413
+ 51 62418
= 62419 246
= 62418 1
+ 52621 62410
+ 1 62422
+ 369 62413
+ 5 62424
= 62425 8
= 62424 1
+ 52621 62409
+ 51 62428
+ 369 62412
+ 51 62430
= 62431 246
= 62430 1
spec 53835 62215 53841
subst 62433 62233 62028 62240 62434
refl 62429
law 62436
subst 62432 62428 62028 62435 62437
spec 62084 62409 62085
subst 62427 62429 62054 62438 62439
refl 62423
law 62441
subst 62426 62422 62054 62440 62442
spec 62242 62410 62243
subst 62421 62423 62055 62443 62444
subst 62421 62055 62030 62056 62445
refl 62417
law 62447
subst 62420 62416 62030 62446 62448
+ 62406 1
+ 51 62241
= 62450 62451
spec 21692 53738 21693
spec 62452 62410 62453
subst 62415 62417 62031 62449 62454
* 51 62403
* 246 62403
+ 62456 62457
* 51 62406
* 17682 62406
+ 62459 62460
= 62461 1
+ 62403 62457
+ 62406 62460
= 62464 62450
= 62460 1
+ 1 62024
+ 62403 62467
+ 5 62039
+ 62406 62469
= 62470 1
+ 53738 62467
+ 51 62472
+ 62210 62469
+ 51 62474
= 62475 246
= 62474 1
+ 52621 62467
+ 1 62478
+ 369 62469
+ 5 62480
= 62481 8
spec 53835 62024 53841
refl 62479
law 62484
subst 62482 62478 62215 62483 62485
spec 62242 62467 62243
subst 62477 62479 62409 62486 62487
refl 62473
law 62489
subst 62476 62472 62409 62488 62490
spec 62452 62467 62453
subst 62471 62473 62410 62491 62492
* 1 62403
+ 62456 62494
* 5 62406
+ 62459 62496
= 62497 1
+ 62403 62494
+ 62406 62496
= 62500 62450
= 62496 1
+ 52 62284
+ 41539 62286
= 62504 1
+ 1 62284
+ 5 62286
= 62507 8
refl 62506
law 62509
subst 62508 62284 62024 62293 62510
+ 1 62286
= 62504 62512
refl 62503
law 62514
subst 62513 52 1 41557 62515
subst 62505 62506 62467 62511 62516
spec 41564 53738 41565
subst 62502 62503 62467 62517 62518
refl 62499
law 62520
subst 62501 62494 62467 62519 62521
+ 1 62496
= 62497 62523
= 62459 1
+ 1167 62325
+ 1167 62327
= 62527 1
+ 51 62325
+ 51 62327
= 62530 246
refl 62529
law 62532
subst 62531 62325 53738 62354 62533
= 62527 62358
refl 62526
law 62536
subst 62535 1167 51 26608 62537
subst 62528 62529 62403 62534 62538
spec 26615 53738 26621
subst 62525 62526 62403 62539 62540
refl 62495
law 62542
subst 62524 62456 62403 62541 62543
subst 62498 62499 62468 62522 62544
spec 26633 62403 53793
subst 62466 62495 62468 62545 62546
subst 62466 62468 62410 62493 62547
refl 62463
law 62549
subst 62465 62457 62410 62548 62550
+ 1 62460
= 62461 62552
refl 62458
law 62554
subst 62553 62456 62403 62541 62555
subst 62462 62463 62411 62551 62556
* 62405 1
+ 55 26631
= 62558 62559
spec 26634 246 26635
spec 62560 62403 62561
subst 62408 62458 62411 62557 62562
subst 62408 62411 62031 62455 62563
* 208 1
s 62565
* 52415 62566
* 62405 62021
= 62568 62558
= 62021 1
+ 53738 51
+ 62210 51
= 62572 1
+ 1 53811
spec 17904 52621 17906
+ 1 53856
+ 5 53858
= 62577 8
refl 62576
law 62579
subst 62578 53856 53811 53857 62580
spec 62242 51 62243
subst 62573 62576 62574 62581 62582
subst 62573 62574 62403 62575 62583
s 53738
= 1 62572
+ 53738 0
s 62587
+ 62210 0
s 62589
= 62590 208
add0 53738
law 62592
refl 62588
law 62594
subst 62591 62587 53738 62593 62595
addS 53738 0
law 62597
subst 62573 62588 62585 62596 62598
refl 62571
law 62600
subst 62586 62571 62585 62599 62601
= 62021 208
= 62020 1
* 246 1
* 17682 5
= 62606 1
+ 55 52621
+ 1353 369
= 62609 53760
refl 62608
law 62611
subst 62610 55 1 40442 62612
spec 26633 1 53793
subst 62607 62608 53738 62613 62614
= 62020 64
refl 62565
law 62617
subst 62616 208 246 40449 62618
subst 62604 62605 53738 62615 62619
refl 62566
law 62621
subst 62603 62565 53738 62620 62622
subst 62570 62585 62571 62602 62623
subst 62570 62571 62403 62584 62624
refl 62567
law 62626
subst 62569 62566 62403 62625 62627
* 1 62021
= 62022 62629
s 208
= 28222 1
+ 246 51
+ 17682 51
= 62634 1
+ 51 5570
+ 51 17674
= 62637 246
refl 62636
law 62639
subst 62638 5570 246 17846 62640
spec 21691 51 53746
subst 62635 62636 52415 62641 62642
s 246
= 1 62634
+ 246 0
s 62646
+ 17682 0
s 62648
= 62649 208
add0 246
law 62651
refl 62647
law 62653
subst 62650 62646 246 62652 62654
addS 246 0
law 62656
subst 62635 62647 62644 62655 62657
refl 62633
law 62659
subst 62645 62633 62644 62658 62660
= 28222 208
refl 62631
law 62663
subst 62662 208 246 40449 62664
subst 62632 62644 62633 62661 62665
subst 62632 62633 52415 62643 62666
* 62631 62566
refl 62668
law 62669
subst 62630 62631 52415 62667 62670
subst 62023 62567 62404 62628 62671
subst 62023 62404 62031 62564 62672
subst 62023 62031 62033 62402 62673
subst 62019 208 5 39546 62674
mp 62013 62014 62675
intro 62676
mp 62010 6682 62677
intro 62678
gen 62679
mp 211 56692 62680
intro 62681
dne 62682
intro 62683
gen 62684
mp 377 62004 62685
intro 62686
mp 207 39541 29492
intro 62688
gen 62689
mp 368 62687 62690
intro 62691
imp 346 89
all 62693
= 57810 17
imp 62695 89
all 62696
imp 62697 89
imp 62698 89
imp 646 62699
imp 62700 89
imp 62701 89
all 62702
imp 62703 89
* 208 5
spec 330 62705 6682
spec 62704 17 62706
imp 654 89
all 62708
imp 62709 89
spec 62708 1 6682
imp 57817 654
* 411 1
+ 62713 5
= 62714 542
imp 62715 89
all 62716
imp 62717 89
imp 62718 89
imp 43408 62719
imp 62720 89
imp 62721 43417
all 62722
= 339 549
imp 62724 89
all 62725
imp 62726 89
imp 62727 89
imp 337 62728
imp 62729 89
= 549 348
imp 62731 89
all 62732
imp 62733 89
imp 62734 89
imp 337 62735
imp 62736 89
imp 62730 62737
all 62738
all 62739
spec 359 127 6682
spec 62740 17 62741
spec 62723 5 62742
spec 62712 1 62743
mp 346 62744 6682
mp 355 62711 62745
intro 62746
mp 62710 6682 62747
intro 62748
gen 62749
mp 62694 62707 62750
intro 62751
dne 62752
gen 62753
gen 62754
gen 62755
mp 366 62692 62756
intro 62757
mp 345 6682 57940
intro 62759
dne 62760
mp 337 6682 62761
mp 343 6682 6682
intro 62763
intro 62764
mp 345 6682 62765
intro 62766
dne 62767
spec 494 1 6682
= 1 57953
subst 62770 339 142 6682 57961
subst 24319 339 348 57962 62771
mp 349 62769 62772
intro 62773
mp 496 6682 62774
intro 62775
gen 62776
mp 342 62768 62777
intro 62778
dne 62779
mp 352 62762 62780
intro 62781
intro 62782
gen 62783
gen 62784
gen 62785
gen 62786
mp 360 62758 62787
intro 62788
= 319 183
imp 62790 89
all 62791
imp 62792 89
imp 62793 89
imp 317 62794
imp 62795 89
imp 62796 89
all 62797
imp 62798 89
imp 329 62799
all 62800
= 56699 0
imp 62802 89
all 62803
imp 62804 89
imp 62805 89
imp 14546 62806
imp 62807 89
imp 62808 89
all 62809
imp 62810 89
ind 329
+ 58 0
= 62813 0
imp 62814 89
all 62815
imp 62816 89
imp 62817 89
imp 250 62818
imp 62819 89
spec 62809 0 6682
mp 250 6682 61333
* 208 0
+ 62823 0
= 62824 0
spec 62815 0 6682
* 6 0
+ 62827 0
= 62828 1
mul0 208
law 62830
add0 62823
law 62832
subst 62829 62823 0 62831 62833
mp 62825 62826 62834
intro 62835
mp 62817 62822 62836
intro 62837
mp 62820 62821 62838
intro 62839
mp 62811 62812 62840
+ 601 5
= 62842 313
imp 62843 89
all 62844
imp 62845 89
imp 62846 89
imp 54237 62847
imp 62848 89
imp 62849 89
all 62850
imp 62851 89
mp 323 6682 6682
intro 62853
intro 62854
mp 325 6682 62855
intro 62856
dne 62857
+ 32479 5
= 62859 591
imp 62860 89
all 62861
imp 62862 89
imp 62863 89
imp 56725 62864
imp 62865 89
imp 62866 89
all 62867
imp 62868 89
= 6 313
imp 62870 89
= 43613 591
imp 62872 89
all 62873
imp 62874 89
+ 601 183
= 62876 313
imp 62877 89
all 62878
imp 62879 89
imp 62880 89
imp 62875 62881
imp 62882 89
spec 62867 6 6682
imp 22280 89
imp 62885 53667
imp 14744 62886
spec 225 6 6682
spec 62887 313 62888
mp 57249 62889 6682
mp 62871 62890 6682
mp 62875 6682 62891
+ 318 6
= 62893 183
spec 62878 1 6682
+ 598 183
= 62896 1
s 319
s 57983
= 62899 208
refl 62898
law 62901
subst 62900 319 17 6682 62902
addS 318 5
law 62904
subst 62897 62898 183 62903 62905
mp 62894 62895 62906
intro 62907
mp 62880 62892 62908
intro 62909
mp 62883 62884 62910
intro 62911
mp 62869 6682 62912
intro 62913
+ 601 0
= 62915 313
imp 62916 89
all 62917
imp 62918 89
imp 62919 89
imp 42685 62920
imp 62921 89
spec 62867 0 6682
spec 250 127 6682
mp 42685 6682 62924
* 313 208
+ 62926 0
= 62927 183
spec 62917 208 6682
+ 58394 0
= 62930 1
+ 318 313
= 58241 1
+ 64 1
+ 64 183
= 62934 62935
= 1 591
= 1 183
refl 6
law 62939
subst 62938 6 313 6682 62940
subst 62937 313 6 62941 22707
+ 58 6
refl 62943
law 62944
subst 62936 6 313 62942 62945
subst 62933 62893 183 62906 62946
mulS 313 1
law 62948
add0 62926
law 62950
subst 62931 62926 62932 62949 62951
subst 62931 62932 183 62947 62952
mp 62928 62929 62953
intro 62954
mp 62919 62925 62955
intro 62956
mp 62922 62923 62957
intro 62958
mp 62869 6682 62959
intro 62960
mp 62871 62914 62961
intro 62962
dne 62963
mp 62869 6682 62964
intro 62965
gen 62966
mp 322 62858 62967
intro 62968
dne 62969
intro 62970
mp 325 6682 58133
intro 62972
dne 62973
mp 317 62971 62974
mp 62852 6682 62975
intro 62976
gen 62977
mp 328 6682 62978
intro 62979
dne 62980
intro 62981
gen 62982
mp 62801 62841 62983
gen 62984
mp 331 62789 62985
intro 62986
imp 3817 298
imp 259 62988
all 62989
imp 62990 302
imp 62991 89
imp 62992 89
imp 259 62993
imp 62994 89
imp 62995 89
all 62996
imp 62997 89
imp 310 62998
all 62999
imp 749 298
imp 259 63001
all 63002
imp 63003 215
imp 63004 89
imp 63005 89
imp 259 63006
imp 63007 89
imp 63008 89
all 63009
imp 63010 89
ind 310
= 59 183
imp 63013 89
all 63014
imp 63015 89
imp 749 63016
imp 259 63017
all 63018
imp 117 89
imp 63019 63020
imp 63021 89
imp 63022 89
imp 250 63023
imp 63024 89
spec 63009 208 6682
mp 259 44552 6682
mp 749 63027 6682
mp 3854 32342 63028
intro 63029
dne 63030
intro 63031
intro 63032
gen 63033
mp 63019 6682 63034
mp 117 63035 57792
intro 63036
mp 63022 62822 63037
intro 63038
mp 63025 63026 63039
intro 63040
mp 63011 63012 63041
imp 39819 298
imp 259 63043
all 63044
imp 63045 20763
imp 63046 89
imp 63047 89
imp 259 63048
imp 63049 89
imp 63050 89
all 63051
imp 63052 89
* 5 183
= 246 63054
imp 63055 89
all 63056
imp 63057 89
* 17 313
= 59 63059
imp 63060 89
all 63061
imp 63062 89
imp 3817 63063
imp 259 63064
all 63065
= 128 63054
imp 63067 89
all 63068
imp 63069 89
imp 63070 89
imp 63066 63071
imp 63072 89
imp 63073 89
imp 63058 63074
imp 63075 89
spec 63051 53803 6682
spec 265 6 40595
mp 259 63078 6682
mp 3813 63079 39853
mp 63058 6682 63080
imp 62938 89
spec 47929 183 47931
imp 393 446
imp 259 63084
spec 63085 1 6682
mp 259 63086 6682
spec 281 17 54238
spec 224 183 53988
mp 3817 63089 6682
mp 63082 63090 6682
mp 317 63088 63091
mp 294 63087 63092
mp 298 63083 63093
mp 63063 6682 63094
intro 63095
= 64 63054
spec 63061 5 6682
= 2005 63059
subst 1114 1 183 6682 6841
* 1 313
= 318 63101
spec 66 183 6682
spec 63102 5 63103
subst 63099 183 1 63100 63104
mp 63097 63098 63105
intro 63106
mp 63063 6682 63107
intro 63108
mp 63082 63096 63109
intro 63110
dne 63111
intro 63112
intro 63113
gen 63114
mp 63066 6682 63115
= 8 63054
imp 63117 89
all 63118
imp 63119 89
spec 21291 1 21292
spec 34160 53803 63121
mp 136 63122 6682
spec 289 1 6682
spec 288 6 63124
mp 3813 63125 39853
mp 63120 63123 63126
mp 63070 63116 63127
intro 63128
mp 63073 63081 63129
intro 63130
mp 63076 63077 63131
intro 63132
intro 63133
mp 136 6682 6682
intro 63135
intro 63136
mp 303 6682 63137
intro 63138
dne 63139
mp 136 63134 63140
intro 63141
mp 301 6682 6682
intro 63143
intro 63144
mp 303 6682 63145
intro 63146
dne 63147
mp 301 63142 63148
intro 63149
mp 304 6682 6682
intro 63151
intro 63152
mp 306 6682 63153
intro 63154
dne 63155
mp 304 63150 63156
intro 63157
mp 306 6682 57215
intro 63159
dne 63160
mp 259 63158 63161
intro 63162
mp 307 63163 6682
mp 63053 6682 63164
intro 63165
gen 63166
mp 309 6682 63167
intro 63168
dne 63169
intro 63170
gen 63171
mp 63000 63042 63172
gen 63173
mp 312 62987 63174
intro 63175
+ 22790 1
= 63177 69
imp 63178 89
all 63179
imp 63180 89
= 25 22790
imp 63182 89
all 63183
imp 63184 89
= 128 22792
imp 63186 89
all 63187
imp 63188 89
+ 22792 1
= 63190 5
imp 63191 89
all 63192
imp 63193 89
imp 63194 136
imp 63189 63195
spec 34161 41539 34162
spec 63196 59 63197
= 5 41539
spec 58481 41539 58482
mp 63199 63200 44458
mp 63185 63198 63201
= 63190 163
imp 63203 89
all 63204
imp 63205 89
imp 259 63206
imp 20689 63207
all 22506
spec 52890 5 52891
spec 63209 51 63210
spec 63208 1 63211
mp 52869 63212 52899
mp 259 63213 6682
mp 63181 63202 63214
intro 63215
gen 63216
gen 63217
mp 290 63176 63218
intro 63219
+ 18950 1
= 63221 17674
imp 63222 89
all 63223
imp 63224 89
= 17824 18
imp 63226 89
all 63227
imp 63228 89
imp 63229 1956
all 63230
spec 181 5 6682
spec 63231 1 63232
spec 179 51 63233
= 184 17674
imp 63235 89
all 63236
imp 63237 89
= 63221 183
imp 63239 89
all 63240
imp 63241 89
+ 21701 1
= 63243 313
imp 63244 89
all 63245
imp 63246 89
= 63243 5
imp 63248 89
all 63249
imp 63250 89
imp 14744 63251
imp 63247 63252
+ 17950 1
= 63254 17
imp 63255 89
all 63256
imp 63257 89
= 63254 5
imp 63259 89
all 63260
imp 63261 89
imp 123 63262
imp 63258 63263
all 63264
spec 140 17674 6682
spec 63265 6 63266
spec 63253 5570 63267
= 17674 6
imp 22281 63251
spec 125 17674 6682
spec 63270 6 63271
subst 62938 6 17682 22295 62940
subst 22281 17682 6 63273 18954
mp 63269 63272 63274
mp 63242 63268 63275
= 7 17674
imp 63277 89
all 63278
imp 63279 89
spec 52734 5570 52735
mp 188 63281 6682
= 208 5570
spec 40423 5570 40424
subst 40428 5570 246 17846 40439
subst 40422 246 5570 63285 40449
mp 63283 63284 63286
mp 63280 63282 63287
mp 63238 63276 63288
mp 63225 63234 63289
intro 63290
gen 63291
gen 63292
mp 283 63220 63293
intro 63294
= 907 378
imp 63296 89
all 63297
imp 63298 89
* 127 64
= 63300 69
spec 63297 64 6682
* 142 3855
= 63303 1
* 268 5
* 905 17
= 63306 2005
refl 63305
law 63308
subst 63307 268 17 6682 63309
= 1 63306
spec 31108 5 47531
subst 63311 63305 63300 63312 63309
subst 63304 63305 69 63310 63313
mp 63301 63302 63314
intro 63315
mp 63299 6682 63316
intro 63317
gen 63318
mp 271 6682 63319
intro 63320
dne 63321
intro 63322
gen 63323
gen 63324
gen 63325
mp 280 63295 63326
intro 63327
+ 1167 1
= 63329 69
imp 63330 89
all 63331
imp 63332 89
= 63329 5
imp 63334 89
all 63335
imp 63336 89
imp 63337 259
imp 1171 63338
spec 16649 1167 16650
spec 63339 59 63340
= 51 1167
imp 52220 259
spec 125 51 6682
spec 63343 1167 63344
mp 63342 63345 53916
mp 1171 63341 63346
= 63329 163
imp 63348 89
all 63349
imp 63350 89
imp 259 63351
imp 523 63352
= 58658 905
imp 63354 89
all 63355
imp 63356 89
imp 123 63357
imp 389 63358
all 63359
spec 58673 5 58674
spec 63360 51 63361
spec 63353 1 63362
mp 255 63363 6682
mp 259 63364 6682
mp 63333 63347 63365
intro 63366
intro 63367
gen 63368
gen 63369
mp 267 63328 63370
intro 63371
gen 55065
mp 251 63372 63373
intro 63374
= 236 235
= 235 37942
imp 63377 54263
imp 5933 63378
= 37942 236
imp 63380 1016
imp 1956 63381
all 63382
spec 241 5 6682
spec 63383 17 63384
spec 63379 1 63385
mp 405 63386 52897
* 127 6
= 1 63388
refl 235
law 63390
subst 63389 235 236 6682 63391
mp 63376 63387 63392
subst 797 5 17 63393 8006
mp 37 6682 63394
intro 63395
= 37942 235
imp 63397 28555
imp 147 63398
= 38315 236
imp 63400 39428
imp 21288 63401
all 63402
spec 241 17 6682
spec 63403 5 63404
spec 63399 1 63405
mp 132 63406 6682
mp 237 63407 6682
mp 37 6682 63408
intro 63409
mp 52895 63396 63410
intro 63411
dne 63412
intro 63413
gen 63414
gen 63415
gen 63416
mp 245 63375 63417
intro 63418
= 53803 0
= 142 143
= 1 21709
refl 21707
law 63423
subst 63422 21707 127 21713 63424
subst 63421 0 1 6842 63425
subst 9473 128 17 6682 63426
intro 63427
= 62934 0
= 22691 0
imp 63430 206
spec 233 64 6682
spec 63431 1 63432
+ 3855 5
= 63434 1
= 1 63054
mulS 1 5
law 63437
refl 53803
law 63439
subst 63436 53803 62934 63438 63440
subst 63435 53803 0 6682 63441
mp 63429 63433 63442
mp 206 63428 63443
intro 63444
+ 63388 53803
+ 63388 0
= 63446 63447
+ 1 63054
= 63449 21157
= 63054 0
imp 63450 63451
+ 1 63059
= 63453 13
= 63059 5
imp 63454 63455
all 63456
spec 46 53803 6682
spec 63457 0 63458
spec 63452 63388 63459
* 142 183
+ 63461 63054
= 63462 1
* 128 6
* 17823 183
= 63465 1
+ 63461 0
= 1 63467
add0 63388
law 63469
refl 63447
law 63471
subst 63468 63447 63388 63470 63472
= 1 63461
refl 63388
law 63475
subst 63474 63388 5818 6682 63476
subst 22784 63388 63447 63473 63477
* 1 183
= 63465 63479
refl 63464
law 63481
subst 63480 128 17 6682 63482
subst 63466 5818 63447 63478 63483
+ 3692 127
+ 64 63485
+ 1 63486
= 1 63465
* 5533 17682
* 27086 22137
= 63490 1
+ 1 64
+ 63492 63485
+ 61576 1
+ 5 22691
= 63494 63495
spec 22 64 17935
spec 63496 63485 63497
* 1 17682
* 127 17682
+ 63499 63500
* 5 22137
* 142 22137
+ 63502 63503
= 63504 1
+ 63492 63500
+ 61576 63503
= 63507 63494
= 63503 1
+ 127 3692
spec 21702 3692 21703
+ 22792 163
+ 47970 161
= 63513 1
+ 127 163
+ 142 161
= 63516 143
refl 63515
law 63518
subst 63517 163 3692 31119 63519
= 63513 53460
spec 53 127 6682
refl 63512
law 63523
subst 63521 22792 127 63522 63524
subst 63514 63515 63510 63520 63525
* 142 246
+ 47970 907
= 63527 63528
spec 61643 51 61644
spec 63529 5 63530
subst 63509 63512 63510 63526 63531
subst 63509 63510 63485 63511 63532
refl 63506
law 63534
subst 63508 63500 63485 63533 63535
+ 1 63503
= 63504 63537
= 63502 1
+ 52 64
+ 41539 3855
= 63541 22681
refl 63540
law 63543
subst 63542 52 1 41557 63544
spec 41564 5 41565
subst 63539 63540 63492 63545 63546
refl 63501
law 63548
subst 63538 63499 63492 63547 63549
subst 63505 63506 63493 63536 63550
* 27086 1
+ 59 907
= 63552 63553
spec 79 127 59136
spec 63554 17682 63555
subst 63491 63501 63493 63551 63556
subst 63491 63493 63487 63498 63557
* 5533 6
* 27086 183
= 63560 63552
refl 63559
law 63562
subst 63561 6 17682 22295 63563
spec 21702 1 21703
subst 63480 128 5533 63565 63482
subst 63466 63559 63489 63564 63566
subst 63466 63489 63487 63558 63567
subst 63488 63464 63487 63568 63482
+ 63485 63492
+ 2375 142
+ 63571 61576
= 63572 1
+ 64 127
+ 1 63574
+ 3692 63575
+ 3855 142
+ 5 63577
+ 2375 63578
= 63579 1
+ 3692 63574
+ 1 63581
+ 2375 63577
+ 5 63583
= 63584 8
+ 2375 22691
+ 3855 53313
= 63586 63587
spec 61747 64 61748
spec 63588 127 63589
refl 63582
law 63591
subst 63585 63581 63486 63590 63592
spec 61747 1 61748
spec 60838 63574 63594
subst 63580 63582 63487 63593 63595
+ 127 63492
+ 3692 63597
+ 142 61576
+ 2375 63599
= 63600 53313
= 63599 1
+ 127 64
+ 1 63603
+ 142 3855
+ 5 63605
= 63606 8
spec 21702 64 21703
refl 63604
law 63609
subst 63607 63603 63574 63608 63610
spec 17732 64 17768
subst 63602 63604 63575 63611 63612
refl 63598
law 63614
subst 63601 63597 63575 63613 63615
+ 63571 1
+ 2375 143
= 63617 63618
+ 1488 5
+ 63620 1
= 63621 61743
all 63622
spec 23 3692 6682
spec 63623 127 63624
spec 63619 63492 63625
subst 63573 63598 63576 63616 63626
subst 63573 63576 63487 63596 63627
+ 63485 53803
+ 63571 63054
= 63630 63617
= 63054 1
= 63054 59
subst 63633 6 17682 22295 63440
subst 63632 63499 63492 63547 63634
refl 63629
law 63636
subst 63631 53803 63492 63635 63637
= 63462 63449
= 63461 1
= 63461 907
subst 63641 6 17682 22295 63476
subst 63640 63500 63485 63533 63642
refl 63446
law 63644
subst 63639 63388 63485 63643 63645
subst 63463 63629 63570 63638 63646
subst 63463 63570 63487 63628 63647
subst 63463 63487 63464 63569 63648
subst 63463 63464 63447 63484 63649
mp 63448 63460 63650
mp 63420 63445 63651
mp 28555 6682 63652
intro 63653
gen 63654
mp 131 6682 63655
intro 63656
dne 63657
intro 63658
intro 63659
gen 63660
gen 63661
gen 63662
mp 242 63419 63663
intro 63664
+ 5 208
= 63666 0
= 208 0
imp 63667 63668
imp 232 63669
all 63670
= 21157 0
imp 63672 2189
ind 232
mp 63673 63674 21144
= 9 0
nz 8
law 63677
= 21536 1
+ 17 6
= 1 63680
addS 5 1
law 63682
refl 63666
law 63684
subst 63681 63666 9 63683 63685
subst 63679 63666 0 6682 63686
mp 63676 63678 63687
intro 63688
dne 63689
intro 63690
intro 63691
gen 63692
mp 63671 63675 63693
gen 63694
mp 234 63665 63695
intro 63696
spec 21334 1 21335
spec 14746 5 63698
spec 43881 1 43882
mp 123 63700 6682
mp 202 63701 6682
mp 201 63699 63702
mp 219 63703 6682
mp 21324 21325 63704
intro 63705
dne 63706
intro 63707
intro 63708
gen 63709
gen 63710
mp 230 63697 63711
intro 63712
spec 1247 1 6682
+ 591 5
= 63715 1
= 1 148
refl 150
law 63718
subst 63717 150 17 6682 63719
subst 777 17 150 63720 20622
= 63715 143
+ 51 5533
+ 127 208
+ 142 6
= 1 63725
= 63725 1
+ 142 17682
= 63728 1
+ 51 17823
= 63730 246
refl 17741
law 63732
subst 63731 128 5533 63565 63733
spec 17775 1 17776
subst 63729 17741 63723 63734 63735
= 63725 143
refl 63724
law 63738
subst 63737 208 246 40449 63739
subst 63727 17740 63723 63736 63740
subst 63726 63724 63723 63741 63739
+ 21666 1
+ 17947 5
= 63744 1
+ 17947 1
= 63746 17774
spec 21692 127 21693
spec 63747 1 63748
subst 63745 17741 63723 63734 63749
= 63715 13
refl 695
law 63752
subst 63751 313 21666 21723 63753
subst 63716 63743 63723 63750 63754
subst 63716 63723 63724 63742 63755
subst 63722 208 5 39546 63756
subst 63716 150 17 63721 63757
mp 3453 63714 63758
intro 63759
mp 1249 6682 63760
intro 63761
gen 63762
mp 211 39542 63763
intro 63764
dne 63765
mp 3456 6682 63766
intro 63767
= 127 128
subst 63769 0 1 6842 50254
subst 18948 25 5 6682 63770
mp 37 6682 63771
intro 63772
dne 63773
mp 3456 6682 63774
intro 63775
mp 207 63768 63776
intro 63777
dne 63778
mp 3456 6682 63779
intro 63780
gen 63781
mp 122 6682 63782
intro 63783
dne 63784
intro 63785
intro 63786
gen 63787
gen 63788
mp 226 63713 63789
intro 63790
= 8 183
imp 63792 89
all 63793
imp 63794 89
imp 1175 63795
all 63796
imp 221 63797
all 63798
imp 112 89
imp 63800 749
all 63801
ind 221
mp 112 6682 8814
intro 63804
dne 63805
intro 63806
gen 63807
mp 63802 63803 63808
spec 189 17 21437
spec 20764 1 6682
imp 665 54788
spec 190 17 6682
spec 63812 1 63813
mp 136 63814 6682
subst 4272 208 5 39546 63815
mp 3456 6682 63816
intro 63817
mp 302 63811 63818
mp 294 63810 63819
subst 39819 208 5 39546 63820
mp 54167 6682 63821
intro 63822
gen 63823
mp 211 39542 63824
intro 63825
dne 63826
mp 63795 6682 63827
intro 63828
spec 112 6 6682
subst 3817 0 1 6842 63830
mp 63795 6682 63831
intro 63832
mp 207 63829 63833
intro 63834
dne 63835
intro 63836
gen 63837
intro 63838
gen 63839
mp 63799 63809 63840
mp 222 63791 63841
intro 63842
imp 63668 89
= 6 208
imp 63845 89
all 63846
imp 63847 89
imp 63844 63848
imp 213 63849
all 63850
= 0 208
imp 63852 89
all 63853
imp 63854 89
imp 2198 63855
ind 213
dne 48849
intro 63858
mp 63856 63857 63859
= 208 208
spec 63846 1 6682
refl 208
law 63863
mp 63861 63862 63864
intro 63865
intro 63866
intro 63867
gen 63868
mp 63851 63860 63869
mp 214 63843 63870
intro 63871
mp 201 63699 6682
spec 124 5 39288
subst 797 5 1 6682 8006
mp 1114 63874 63875
mp 219 63873 63876
mp 21324 21325 63877
intro 63878
intro 63879
gen 63880
gen 63881
mp 205 63872 63882
intro 63883
nz 1
law 63885
= 63666 21493
+ 1 6
= 63888 21157
imp 63889 3808
= 24048 13
= 183 5
imp 63891 63892
all 63893
spec 46 208 6682
spec 63894 0 63895
spec 63890 5 63896
= 63680 1
subst 61344 5 21493 44743 6682
+ 17 17682
= 63900 1
spec 17708 1 17709
subst 63901 17903 61341 61351 63902
= 63680 25
subst 63904 208 246 40449 63685
subst 63898 17902 61341 63903 63905
subst 63898 61341 7 61362 63906
subst 63898 7 21493 63899 63907
mp 63887 63897 63908
mp 63668 63886 63909
mp 89 6682 63910
intro 63911
gen 63912
mp 194 6682 63913
intro 63914
dne 63915
intro 63916
gen 63917
mp 197 63884 63918
intro 63919
spec 52730 1 6682
= 22900 208
subst 21232 25 5 6682 21234
subst 797 5 25 63923 8006
= 22900 1
+ 51 42
s 25
= 1 22901
= 22901 1
+ 42 51
= 41366 1
+ 1 22137
spec 17904 17 17906
+ 1 18950
= 41371 8
refl 63934
law 63936
subst 63935 18950 22137 22143 63937
= 21178 17697
spec 22 17 17935
spec 63939 51 63940
subst 63931 63934 63932 63938 63941
subst 63931 63932 63926 63933 63942
s 42
= 1 41366
+ 42 0
s 63946
= 41386 208
add0 42
law 63949
refl 63947
law 63951
subst 63948 63946 42 63950 63952
addS 42 0
law 63954
subst 63931 63947 63944 63953 63955
refl 63930
law 63957
subst 63945 63930 63944 63956 63958
= 22901 208
refl 63927
law 63961
subst 63960 25 42 17999 63962
subst 63929 63944 63930 63959 63963
subst 63929 63930 63926 63943 63964
subst 63928 63927 63926 63965 63962
+ 21666 5
= 63967 1
= 41412 246
refl 17707
law 63970
subst 63969 25 42 17999 63971
= 63743 17741
spec 21692 17 21693
spec 63973 1 63974
subst 63968 17707 63926 63972 63975
= 22900 13
refl 184
law 63978
subst 63977 183 22137 22342 63979
subst 63925 61352 63926 63976 63980
subst 63925 63926 63927 63966 63981
subst 63922 25 5 63924 63982
mp 185 63921 63983
intro 63984
mp 52732 6682 63985
intro 63986
gen 63987
mp 122 6682 63988
intro 63989
dne 63990
intro 63991
gen 63992
gen 63993
mp 191 63920 63994
intro 63995
spec 145 1 6682
+ 128 5
= 63998 18
= 17824 128
= 17823 127
imp 64000 64001
= 56807 8
= 13022 5
imp 64003 64004
all 64005
spec 40 128 6682
spec 64006 17 64007
spec 64002 5 64008
+ 17823 17
= 64010 1
+ 1 9474
+ 148 5
= 1 64013
= 64013 1
+ 17094 5
= 64016 1
+ 5 5533
spec 32 127 17701
+ 17 17823
= 64020 25
refl 17697
law 64022
subst 64021 128 5533 63565 64023
spec 41378 1 41379
subst 64017 17697 64018 64024 64025
subst 64017 64018 64012 64019 64026
= 64013 13
refl 174
law 64029
subst 64028 150 9474 41402 64030
subst 64015 21178 64012 64027 64031
subst 64014 174 64012 64032 64030
+ 5533 5
+ 27086 17
= 64035 1
+ 1 150
+ 5 148
= 64038 8
refl 64037
law 64040
subst 64039 150 9474 41402 64041
+ 27086 1
= 64043 17731
spec 22 127 17935
spec 64044 5 64045
subst 64036 64037 64012 64042 64046
= 64010 42
refl 63998
law 64049
subst 64048 128 5533 63565 64050
subst 64011 64034 64012 64047 64051
subst 64011 64012 174 64033 64052
subst 64011 174 18 6682 64053
mp 63999 64009 64054
mp 129 63997 64055
intro 64056
mp 147 6682 64057
intro 64058
gen 64059
mp 177 6682 64060
intro 64061
dne 64062
intro 64063
gen 64064
gen 64065
gen 64066
mp 182 63996 64067
intro 64068
= 6164 161
imp 64070 89
all 64071
imp 64072 89
= 6087 1783
imp 64074 89
all 64075
imp 64076 89
+ 3692 907
+ 1783 64078
= 64079 161
spec 64075 64078 6682
+ 2375 64
+ 6086 64082
= 64083 1719
= 1 26721
refl 505
law 64086
subst 64085 505 142 6682 64087
subst 2762 142 505 64088 10867
* 26721 5
+ 2375 64090
+ 6086 64091
* 26721 1
= 64092 64093
= 1 17823
refl 128
law 64096
subst 64095 128 17 6682 64097
subst 777 17 128 64098 20622
= 64092 1
+ 3692 1488
+ 35536 64101
+ 64 64102
* 505 128
* 26721 17823
= 1 64105
= 64105 1
* 17754 5533
* 24496 27086
= 64109 1
+ 64 3692
+ 35536 1488
+ 64111 64112
+ 3855 2375
+ 1619 5493
+ 64114 64115
= 64116 1
+ 3692 64112
+ 64 64118
+ 2375 64115
+ 3855 64120
= 64121 22691
+ 2375 35521
+ 1619 53313
= 64123 64124
spec 61747 35536 61748
spec 64125 1488 64126
refl 64119
law 64128
subst 64122 64118 64102 64127 64129
+ 64114 1
= 64131 63587
spec 59744 3692 59745
spec 64132 64112 64133
subst 64117 64119 64103 64130 64134
* 5 5533
* 394 5533
+ 64136 64137
* 17 27086
* 542 27086
+ 64139 64140
= 64141 1
+ 64111 64137
+ 64114 64140
= 64144 64131
= 64140 1
+ 874 1783
+ 19935 6086
= 64148 1
+ 35536 1783
+ 1619 6086
= 64151 35521
refl 64150
law 64153
subst 64152 1783 1488 38051 64154
+ 1 6086
= 64148 64156
refl 64147
law 64158
subst 64157 874 35536 38297 64159
subst 64149 64150 64112 64155 64160
* 542 8
+ 19935 2271
= 64162 64163
spec 56551 1 56552
spec 64164 127 64165
subst 64146 64147 64112 64161 64166
refl 64143
law 64168
subst 64145 64137 64112 64167 64169
+ 1 64140
= 64141 64171
= 64139 1
+ 59 3692
+ 69 2375
= 64175 53314
refl 64174
law 64177
subst 64176 59 64 28049 64178
spec 59080 1 59081
spec 72 127 64180
subst 64173 64174 64111 64179 64181
refl 64138
law 64183
subst 64172 64136 64111 64182 64184
subst 64142 64143 64113 64170 64185
* 24496 1
+ 70 2271
= 64187 64188
* 150 1
+ 268 59
= 64190 64191
all 64192
spec 80 5 6682
spec 64193 394 64194
spec 64189 5533 64195
subst 64110 64138 64113 64186 64196
subst 64110 64113 64103 64135 64197
* 17754 128
* 24496 17823
= 64200 64187
refl 64199
law 64202
subst 64201 128 5533 63565 64203
* 1 17823
= 64105 64205
spec 24889 5 24890
refl 64104
law 64208
subst 64206 505 17754 64207 64209
subst 64107 64199 64108 64204 64210
subst 64107 64108 64103 64198 64211
subst 64106 64104 64103 64212 64209
+ 35536 3692
+ 64 64214
+ 1488 64215
+ 1619 2375
+ 3855 64217
+ 5493 64218
= 64219 1
+ 1488 64214
+ 64 64221
+ 5493 64217
+ 3855 64223
= 64224 22691
= 64223 1
+ 1488 3692
+ 35536 64227
+ 5493 2375
+ 1619 64229
= 64230 35521
+ 5493 1
+ 1 5493
= 64232 64233
spec 15 1488 6682
spec 64234 3692 64235
refl 64228
law 64237
subst 64231 64227 64101 64236 64238
+ 5493 35521
+ 1619 64232
= 64240 64241
+ 27090 8
+ 27090 1
+ 5 64244
= 64243 64245
all 64246
spec 34 1488 6682
spec 64247 35536 64248
spec 64242 3692 64249
subst 64226 64228 64102 64239 64250
refl 64222
law 64252
subst 64225 64221 64102 64251 64253
+ 5493 22691
+ 3855 64232
= 64255 64256
spec 64247 64 64248
spec 64257 64214 64258
subst 64220 64222 64103 64254 64259
* 505 1
+ 3692 64261
+ 1488 64262
+ 5493 64091
= 64264 64232
= 64091 1
+ 64 35536
+ 3692 64267
+ 3855 1619
+ 2375 64269
= 64270 1
+ 3692 35536
+ 64 64272
+ 2375 1619
+ 3855 64274
= 64275 22691
spec 53315 35536 53316
refl 64273
law 64278
subst 64276 64272 64214 64277 64279
spec 63588 35536 63589
subst 64271 64273 64215 64280 64281
= 64091 53313
= 64090 1
* 17754 1
* 24496 5
= 64286 1
+ 59 874
+ 69 19935
= 64289 1
+ 64 874
+ 3855 19935
= 64292 22691
refl 64291
law 64294
subst 64293 874 35536 38297 64295
= 64289 56521
refl 64288
law 64298
subst 64297 59 64 28049 64299
subst 64290 64291 64267 64296 64300
spec 64189 1 64195
subst 64287 64288 64267 64301 64302
= 64090 64
refl 64261
law 64305
subst 64304 505 17754 64207 64306
subst 64284 64285 64267 64303 64307
refl 64262
law 64309
subst 64283 64261 64267 64308 64310
subst 64266 64268 64215 64282 64311
refl 64263
law 64313
subst 64265 64262 64215 64312 64314
+ 1 64091
= 64092 64316
+ 1783 64262
refl 64318
law 64319
subst 64317 1783 1488 38051 64320
subst 64100 64263 64216 64315 64321
subst 64100 64216 64103 64260 64322
subst 64100 64103 64104 64213 64323
subst 64094 128 17 64099 64324
subst 64084 505 142 64089 64325
mp 64080 64081 64326
intro 64327
mp 64077 6682 64328
intro 64329
gen 64330
mp 131 6682 64331
intro 64332
dne 64333
mp 64073 6682 64334
intro 64335
gen 64336
mp 146 6682 64337
intro 64338
dne 64339
intro 64340
intro 64341
gen 64342
gen 64343
gen 64344
gen 64345
mp 173 64069 64346
intro 64347
= 21248 148
imp 64349 89
all 64350
imp 64351 89
+ 1786 1
= 64353 3367
imp 64354 89
all 64355
imp 64356 89
+ 3367 8
= 64358 148
spec 64355 8 6682
+ 1786 18
= 64361 5533
+ 26721 1
= 64361 64363
= 64361 1
+ 5 17236
+ 1 64366
+ 505 128
+ 26721 17823
= 1 64369
= 64369 1
+ 17754 5533
+ 24496 27086
= 64373 1
+ 1 17236
+ 5 64375
spec 32 17236 17701
+ 394 5533
+ 5 64378
+ 542 27086
+ 17 64380
= 64381 25
= 64380 1
+ 1 3367
+ 5 1786
= 64385 8
spec 24889 127 24890
refl 64384
law 64388
subst 64386 3367 17236 64387 64389
+ 549 8
+ 5 2472
= 64391 64392
all 64393
spec 34 394 6682
spec 64394 1 64395
spec 17797 127 64396
subst 64383 64384 64375 64390 64397
refl 64379
law 64399
subst 64382 64378 64375 64398 64400
spec 24936 5533 24937
subst 64374 64379 64376 64401 64402
subst 64374 64376 64367 64377 64403
+ 17754 128
+ 24496 17823
= 64406 24934
refl 64405
law 64408
subst 64407 128 5533 63565 64409
+ 1 17823
= 64369 64411
refl 64368
law 64413
subst 64412 505 17754 64207 64414
subst 64371 64405 64372 64410 64415
subst 64371 64372 64367 64404 64416
subst 64370 64368 64367 64417 64414
+ 17236 13
+ 142 542
+ 64420 9484
= 64421 1
+ 127 24860
+ 142 24919
= 64424 1
+ 127 17754
+ 1 64426
+ 142 24496
+ 5 64428
= 64429 8
+ 142 25
= 64431 41377
spec 17766 5 17767
spec 64432 394 64433
refl 64427
law 64435
subst 64430 64426 64366 64434 64436
spec 17732 17754 17768
subst 64425 64427 64367 64437 64438
+ 394 13
+ 127 64440
+ 542 9484
+ 142 64442
= 64443 143
= 64442 1
+ 1 505
+ 5 26721
= 64447 8
refl 64446
law 64449
subst 64448 505 17754 64207 64450
spec 17797 5 64396
subst 64445 64446 24860 64451 64452
refl 64441
law 64454
subst 64444 64440 24860 64453 64455
+ 64420 1
+ 142 2220
= 64457 64458
spec 17811 394 17812
spec 64459 13 64460
subst 64422 64441 64423 64456 64461
subst 64422 64423 64367 64439 64462
+ 17236 8
+ 64420 18
= 64465 64457
refl 64464
law 64467
subst 64466 8 13 24911 64468
+ 1 18
= 64361 64470
refl 64358
law 64472
subst 64471 3367 17236 64387 64473
subst 64365 64464 64419 64469 64474
subst 64365 64419 64367 64463 64475
subst 64365 64367 64368 64418 64476
subst 64364 128 17 64099 64477
subst 64362 505 142 64089 64478
mp 64359 64360 64479
intro 64480
mp 64357 6682 64481
intro 64482
gen 64483
mp 131 6682 64484
intro 64485
dne 64486
mp 64352 6682 64487
intro 64488
gen 64489
mp 146 6682 64490
intro 64491
dne 64492
intro 64493
intro 64494
gen 64495
gen 64496
gen 64497
gen 64498
mp 160 64348 64499
intro 64500
= 17730 17
spec 48468 8 6682
+ 394 18
= 64504 1
= 64504 13
= 1 13022
subst 64507 17823 127 6682 56920
subst 4991 127 17823 64508 7177
+ 1 27086
= 1 13023
= 13023 1
+ 27138 5
= 64513 1
+ 5 17329
spec 32 142 17701
+ 17 505
= 64517 25
refl 17731
law 64519
subst 64518 143 17329 17788 64520
+ 27138 1
= 64522 17873
spec 9529 142 9530
spec 64523 1 64524
subst 64514 17731 64515 64521 64525
subst 64514 64515 64510 64516 64526
= 13023 13
spec 17786 5 17787
refl 17824
law 64530
subst 64528 17823 27086 64529 64531
subst 64512 64043 64510 64527 64532
subst 64511 17824 64510 64533 64531
+ 142 13
+ 394 9484
= 64536 1
+ 5 13022
= 64538 8
refl 64411
law 64540
subst 64539 17823 27086 64529 64541
spec 17798 1 17799
spec 17765 5 64543
subst 64537 64411 64510 64542 64544
= 64504 1971
refl 17730
law 64547
subst 64546 8 13 24911 64548
subst 64505 64535 64510 64545 64549
subst 64505 64510 17824 64534 64550
subst 64506 17823 127 64509 64551
subst 64505 128 17 64099 64552
mp 64502 64503 64553
intro 64554
mp 48470 6682 64555
intro 64556
gen 64557
mp 131 6682 64558
intro 64559
dne 64560
mp 1956 6682 64561
intro 64562
gen 64563
mp 131 6682 64564
intro 64565
dne 64566
intro 64567
intro 64568
gen 64569
gen 64570
gen 64571
mp 141 64501 64572
intro 64573
spec 121 0 6682
= 22283 1
subst 64576 5 1 6682 22287
mp 21494 64575 64577
intro 64578
intro 64579
gen 64580
gen 64581
mp 126 64574 64582
intro 64583
= 5570 208
spec 115 51 6682
= 1 6
subst 64587 208 246 40449 63864
subst 40429 246 208 64588 17846
mp 64585 64586 64589
intro 64590
gen 64591
mp 118 64584 64592
intro 64593
spec 110 1 6682
mp 3 64595 54647
intro 64596
gen 64597
mp 113 64594 64598
intro 64599
= 21157 1
spec 105 0 6682
mp 64601 64602 21500
intro 64603
gen 64604
mp 108 64600 64605
intro 64606
= 41846 0
spec 100 0 6682
mul0 1
law 64610
mp 64608 64609 64611
intro 64612
gen 64613
mp 103 64607 64614
intro 64615
spec 95 1 6682
mp 56 64617 40442
intro 64618
gen 64619
mp 98 64616 64620
intro 64621
spec 90 51 6682
mp 53 64623 41557
intro 64624
gen 64625
mp 93 64622 64626
intro 64627
* 69 208
* 17 236
= 64629 64630
imp 84 64631
all 64632
* 5 41846
= 41848 64634
ind 84
= 21074 70
= 1 21146
refl 41846
law 64639
subst 64638 41846 0 64611 64640
refl 21146
law 64642
subst 64637 0 41846 64641 64643
= 1 21074
subst 64645 21146 0 21160 64643
subst 6714 21146 64634 64644 64646
mul0 59
law 64648
subst 41842 0 64634 64647 64649
mp 64635 64636 64650
* 378 6
= 64652 1
+ 82 69
+ 4899 378
= 64655 1
+ 83 69
+ 61948 378
= 64658 1
+ 59 5
* 17 64660
+ 69 17
* 127 64662
= 64663 268
= 1 5818
mulS 5 1
law 64666
refl 236
law 64668
subst 64665 236 64660 64667 64669
refl 64661
law 64671
subst 64664 64660 236 64670 64672
= 1 64663
* 127 762
+ 61948 268
= 64675 64676
spec 22812 59 22813
spec 64677 5 64678
subst 64674 64661 64657 64679 64672
subst 64659 64661 64630 64673 64680
= 64655 22799
refl 64654
law 64683
subst 64682 82 83 6682 64684
subst 64656 64657 64630 64681 64685
mulS 69 1
law 64687
subst 64653 64654 64630 64686 64688
intro 64689
gen 64690
mp 64633 64651 64691
gen 64692
gen 64693
mp 87 64628 64694
intro 64695
* 2571 5
= 64697 1
* 1 18
* 5 2571
= 64700 1
+ 2005 64
+ 3692 3855
= 64703 1
+ 70 64
+ 163 3855
= 64706 3957
spec 66 1 6682
spec 65 5 64708
refl 64705
law 64710
subst 64707 64 59 64709 64711
= 64703 22681
spec 65 17 64708
refl 64702
law 64715
subst 64713 2005 70 64714 64716
subst 64704 64705 77 64712 64717
spec 41548 5 41550
subst 64701 64702 77 64718 64719
* 2571 1
* 1 2571
= 64721 64722
spec 66 18 6682
spec 64723 1 64724
subst 64698 64699 77 64720 64725
gen 64726
gen 64727
gen 64728
mp 81 64696 64729
intro 64730
* 17 63666
+ 69 235
= 64732 64733
imp 72 64734
all 64735
* 5 21157
+ 59 21146
= 64737 64738
ind 72
* 17 21493
= 64741 1
+ 59 0
+ 69 0
= 64744 762
refl 64743
law 64746
subst 64745 0 21146 64646 64747
= 1 64744
add0 59
law 64750
subst 64749 64743 59 64751 64747
subst 45646 64743 64738 64748 64752
= 64741 70
refl 64737
law 64755
subst 64754 21157 1 21500 64756
subst 64742 59 64738 64753 64757
mp 64739 64740 64758
* 127 63680
= 64760 1
* 17 9
* 127 21536
= 64763 1
+ 68 17
* 127 18
+ 64766 127
= 64767 1
+ 71 17
+ 378 163
+ 64770 127
= 64771 1
+ 70 17
+ 69 64773
+ 163 127
+ 378 64775
= 64776 970
mulS 17 1
law 64778
subst 63389 235 64773 64779 63391
refl 64774
law 64781
subst 64777 64773 235 64780 64782
+ 64770 1
+ 378 3957
= 64784 64785
+ 29464 1
+ 1001 8
= 64787 64788
all 64789
spec 23 69 6682
spec 64790 70 64791
spec 64786 17 64792
subst 64772 64774 64733 64783 64793
= 64767 5533
refl 64765
law 64796
subst 64795 68 71 6682 64797
subst 64768 64769 64733 64794 64798
mulS 17 8
law 64800
subst 64764 64765 64733 64799 64801
= 64760 268
refl 64732
law 64804
subst 64803 63666 9 63683 64805
subst 64761 64762 64733 64802 64806
intro 64807
gen 64808
mp 64736 64759 64809
gen 64810
gen 64811
mp 75 64731 64812
intro 64813
= 236 62705
imp 65 64815
all 64816
= 41846 48
ind 65
= 21146 1
subst 64820 0 48 38904 64611
mp 64818 64819 64821
= 5818 1
= 64662 1
+ 64 5
= 1 43891
spec 62 1 6682
spec 61 5 64827
refl 62705
law 64829
subst 64826 62705 64825 64828 64830
= 64662 42
refl 64660
law 64833
subst 64832 59 64 6682 64834
subst 64824 64825 62705 64831 64835
subst 64823 64660 62705 64836 64667
intro 64837
gen 64838
mp 64817 64822 64839
gen 64840
mp 67 64814 64841
intro 64842
* 6 208
+ 236 208
= 64844 64845
imp 61 64846
all 64847
+ 41846 0
= 62823 64849
ind 61
= 62827 1
= 1 21147
add0 41846
law 64854
refl 64849
law 64856
subst 64853 64849 41846 64855 64857
subst 6714 41846 64849 64858 64641
subst 64852 0 64849 64859 62831
mp 64850 64851 64860
* 183 6
= 64862 1
+ 3089 183
= 64864 1
+ 60 6
+ 69 5
+ 64867 183
= 64868 1
+ 60 5
s 64870
+ 64867 17
s 64872
= 64873 1
+ 64660 1
s 64875
+ 64662 5
s 64877
= 64878 1
+ 64660 208
+ 64662 6
= 64881 63888
refl 64880
law 64883
subst 64882 64660 236 64670 64884
= 1 64881
addS 64660 1
law 64887
subst 64886 64880 64876 64888 64884
subst 64879 64880 64845 64885 64889
= 64873 208
+ 64867 1
+ 762 5
= 64892 64893
+ 475 1
+ 970 5
= 64895 64896
all 64897
spec 29 59 6682
spec 64898 1 64899
spec 64894 5 64900
refl 64871
law 64902
subst 64891 64870 64875 64901 64903
subst 64874 64876 64845 64890 64904
addS 60 5
law 64906
subst 64869 64871 64845 64905 64907
= 64864 24048
subst 64909 58 60 6682 62945
subst 64865 64866 64845 64908 64910
mulS 6 1
law 64912
subst 64863 62943 64845 64911 64913
intro 64914
gen 64915
mp 64848 64861 64916
gen 64917
mp 63 64843 64918
intro 64919
* 51 208
= 64921 208
imp 56 64922
all 64923
* 51 0
= 64925 0
ind 56
mul0 51
law 64928
mp 64926 64927 64929
* 51 6
= 64931 1
+ 55 51
+ 1353 51
= 64934 1
+ 55 0
s 64936
+ 1353 0
s 64938
= 64939 1
subst 40441 55 1 6682 40444
= 64939 208
add0 55
law 64943
refl 64937
law 64945
subst 64942 64936 55 64944 64946
subst 64940 40418 208 64941 64947
addS 55 0
law 64949
subst 64935 64937 208 64948 64950
mulS 51 1
law 64952
subst 64932 64933 208 64951 64953
intro 64954
gen 64955
mp 64924 64930 64956
mp 57 64920 64957
intro 64958
= 41539 1
+ 41846 1
+ 21146 5
= 64962 1
= 64962 13
refl 64961
law 64965
subst 64964 41846 0 64611 64966
subst 64963 2 1 54647 64967
mulS 1 0
law 64969
subst 64960 64961 1 64968 64970
gen 64971
mp 54 64959 64972
intro 64973
* 0 208
= 64975 0
imp 49 64976
all 64977
= 1161 0
ind 49
mp 64979 64980 53902
* 0 6
= 64982 1
+ 48 0
+ 3996 0
= 64985 1
add0 48
law 64987
subst 64986 48 0 6682 64988
mulS 0 1
law 64990
subst 64983 64984 0 64989 64991
intro 64992
gen 64993
mp 64978 64981 64994
mp 50 64974 64995
intro 64996
= 128 25
imp 64998 28555
= 143 8
imp 65000 39428
all 65001
spec 40 17 6682
spec 65002 5 65003
spec 64999 1 65004
= 150 1
spec 14 5 17845
subst 9475 13 8 65007 6682
subst 65006 42 8 65008 17999
mp 36 65005 65009
intro 65010
gen 65011
gen 65012
gen 65013
mp 47 64997 65014
intro 65015
+ 17 208
= 65017 63666
imp 65018 37
imp 38 65019
all 65020
= 21493 21157
imp 65022 119
ind 38
subst 64576 21157 1 21500 6682
subst 1017 21493 1 65025 44743
intro 65026
mp 65023 65024 65027
= 63927 9
inj 25 8
law 65030
= 41361 1
subst 65032 63666 9 63683 6682
= 1 41361
addS 17 1
law 65035
refl 65017
law 65037
subst 65034 65017 63927 65036 65038
subst 63929 65017 9 65033 65039
mp 65029 65031 65040
mp 36 6682 65041
intro 65042
intro 65043
gen 65044
mp 65021 65028 65045
gen 65046
gen 65047
mp 41 65016 65048
intro 65049
+ 127 18
= 65051 1
subst 17991 17992 31 18003 18009
= 1 6463
+ 2571 1
= 65055 17855
spec 17826 5 17827
spec 65056 1 65057
subst 65054 19 20 65058 18008
subst 65052 19 31 65053 65059
gen 65060
gen 65061
gen 65062
mp 35 65050 65063
intro 65064
+ 17 13
+ 150 17
= 1 65067
spec 17826 1 17827
spec 9528 5 65069
refl 26
law 65071
subst 65068 26 65066 65070 65072
= 65051 128
refl 20
law 65075
subst 65074 8 13 24911 65076
subst 65052 65066 26 65073 65077
subst 17991 20 26 65078 65058
gen 65079
gen 65080
gen 65081
mp 30 65065 65082
intro 65083
+ 18 208
+ 17 63666
= 65085 65086
imp 21 65087
all 65088
+ 8 0
+ 5 21157
= 65090 65091
ind 21
+ 18 0
= 65094 1
= 18 25
subst 65096 1 21157 24112 31170
add0 8
law 65098
subst 65095 8 65091 65097 65099
mp 65092 65093 65100
+ 2571 6
= 65102 1
s 19
s 6463
= 65105 1
s 20
s 65051
= 65108 1
+ 17 9
+ 127 21536
= 65111 128
refl 65110
law 65113
subst 65112 9 63666 63686 65114
= 1 65111
addS 17 8
law 65117
subst 65116 65110 65107 65118 65114
subst 65109 65110 65086 65115 65119
= 65105 208
refl 65104
law 65122
subst 65121 19 20 6682 65123
subst 65106 65107 65086 65120 65124
addS 18 1
law 65126
subst 65103 65104 65086 65125 65127
intro 65128
gen 65129
mp 65089 65101 65130
gen 65131
gen 65132
mp 24 65084 65133
intro 65134
= 63666 61336
imp 14 65136
all 65137
= 21157 2
ind 14
= 1 56300
refl 2
law 65142
subst 65141 2 1 54647 65143
subst 21494 1 2 65144 21500
mp 65139 65140 65145
s 13
= 1 61339
spec 11 1 6682
spec 10 5 65149
subst 65148 61336 65147 65150 61367
= 21536 208
refl 9
law 65153
subst 65152 8 13 6682 65154
subst 63679 65147 61336 65151 65155
subst 63898 9 61336 65156 63683
intro 65157
gen 65158
mp 65138 65146 65159
gen 65160
mp 16 65135 65161
intro 65162
+ 6 208
s 63666
= 65164 65165
imp 10 65166
all 65167
+ 208 0
= 65169 40430
ind 10
+ 6 0
= 65172 1
subst 63845 1 21157 24112 63864
add0 208
law 65175
subst 65173 208 40430 65174 65176
mp 65170 65171 65177
+ 183 6
= 65179 1
s 7
s 61342
= 65182 1
s 9
= 21577 208
refl 65184
law 65186
subst 65185 9 63666 63686 65187
= 65182 208
refl 65181
law 65190
subst 65189 7 9 6682 65191
subst 65183 65184 65165 65188 65192
addS 6 1
law 65194
subst 65180 65181 65165 65193 65195
intro 65196
gen 65197
mp 65168 65178 65198
gen 65199
mp 12 65163 65200
intro 65201
+ 0 208
= 65203 208
imp 3 65204
all 65205
= 21156 0
ind 3
mp 65207 65208 18339
+ 0 6
= 65210 1
s 2
s 56300
= 65213 208
refl 65212
law 65215
subst 65214 2 1 6682 65216
addS 0 1
law 65218
subst 65211 65212 208 65217 65219
intro 65220
gen 65221
mp 65206 65209 65222
mp 4 65202 65223"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n4) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n4 + n6) = n2) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n8) → False)) → False) → (((((∀ n9 : Nat, (((n7 * n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n6) * n10) = n9) → False)) → False) → (((∀ n10 : Nat, (((n7 * n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((n8 * n10) = n9) → False)) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n4 + n6) = n2)) → ((((∃ n6 : Nat, (((Nat.succ n2) + n6) = n4)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n4 + n6) = n2)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n4 + n6) = n2) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n6) * n9) = n8)) ∧ ((∃ n9 : Nat, ((n7 * n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n6) * n10) = n9)) → ((∃ n10 : Nat, ((n7 * n10) = n9)) → (∃ n10 : Nat, ((n8 * n10) = n9))))))))))))) → (∃ n6 : Nat, ((n5 * n6) = n3)))))))))))))) :=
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
