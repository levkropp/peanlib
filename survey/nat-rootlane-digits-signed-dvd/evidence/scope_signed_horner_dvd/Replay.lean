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
v n18
v n15
+ 82 83
v n19
* 85 6
+ 84 86
v n17
v n16
+ 88 89
* 85 2
+ 90 91
= 87 92
imp 93 10
all 94
imp 95 10
imp 96 10
all 97
imp 98 10
z
s 100
+ 101 2
v n12
* 101 103
s 104
= 102 105
imp 106 10
all 107
imp 108 10
v n13
* 2 105
+ 111 100
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
v n10
* 101 120
s 121
= 102 122
imp 123 10
all 124
imp 125 10
v n11
* 2 122
+ 128 100
= 127 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 126 134
imp 135 10
* 101 40
s 137
= 102 138
imp 139 10
all 140
imp 141 10
v n9
* 2 138
+ 144 100
= 143 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 142 150
imp 151 10
* 101 26
s 153
= 102 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 100
= 33 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
+ 5 2
v n5
s 169
* 170 103
s 171
= 168 172
imp 173 10
all 174
imp 175 10
* 2 172
+ 177 4
= 110 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
* 170 120
s 186
= 3 187
imp 188 10
all 189
imp 190 10
* 2 187
+ 192 0
= 127 193
imp 194 10
all 195
imp 196 10
imp 197 10
imp 191 198
imp 199 10
* 170 40
s 201
= 25 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 14
= 143 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 170 26
s 216
= 32 217
imp 218 10
all 219
imp 220 10
* 2 217
+ 222 6
= 33 223
imp 224 10
all 225
imp 226 10
imp 227 10
imp 221 228
imp 229 10
+ 170 2
= 231 120
imp 232 10
all 233
imp 234 10
* 170 88
s 236
= 168 237
imp 238 10
all 239
imp 240 10
* 2 237
+ 242 4
= 82 243
imp 244 10
all 245
imp 246 10
imp 247 10
imp 241 248
imp 249 10
* 170 83
s 251
= 3 252
imp 253 10
all 254
imp 255 10
* 2 252
+ 257 0
= 89 258
imp 259 10
all 260
imp 261 10
imp 262 10
imp 256 263
imp 264 10
* 170 110
s 266
= 25 267
imp 268 10
all 269
imp 270 10
v n14
* 2 267
+ 273 14
= 272 274
imp 275 10
all 276
imp 277 10
imp 278 10
imp 271 279
imp 280 10
* 170 127
s 282
= 32 283
imp 284 10
all 285
imp 286 10
* 2 283
+ 288 6
= 103 289
imp 290 10
all 291
imp 292 10
imp 293 10
imp 287 294
imp 295 10
v n23
* 297 169
v n22
* 299 4
+ 298 300
+ 6 301
s 302
+ 303 2
s 26
s 305
* 306 82
s 307
= 304 308
imp 309 10
all 310
imp 311 10
* 2 308
+ 313 302
= 85 314
imp 315 10
all 316
imp 317 10
imp 318 10
imp 312 319
imp 320 10
* 299 169
* 297 4
+ 322 323
s 324
+ 325 2
* 306 89
s 327
= 326 328
imp 329 10
all 330
imp 331 10
* 2 328
+ 333 324
= 88 334
imp 335 10
all 336
imp 337 10
imp 338 10
imp 332 339
imp 340 10
v n21
* 342 0
v n20
* 344 14
+ 343 345
+ 6 346
s 347
+ 348 2
* 306 272
s 350
= 349 351
imp 352 10
all 353
imp 354 10
* 2 351
+ 356 347
= 83 357
imp 358 10
all 359
imp 360 10
imp 361 10
imp 355 362
imp 363 10
* 344 0
* 342 14
+ 365 366
s 367
+ 368 2
* 306 103
s 370
= 369 371
imp 372 10
all 373
imp 374 10
* 2 371
+ 376 367
= 110 377
imp 378 10
all 379
imp 380 10
imp 381 10
imp 375 382
imp 383 10
imp 384 10
imp 364 385
imp 386 10
imp 387 10
imp 341 388
imp 389 10
imp 390 10
imp 321 391
imp 392 10
imp 393 10
all 394
imp 395 10
imp 296 396
imp 281 397
imp 265 398
imp 250 399
imp 235 400
all 401
all 402
all 403
all 404
all 405
+ 169 14
+ 407 86
+ 4 0
+ 409 91
= 408 410
imp 411 10
all 412
imp 413 10
imp 414 10
all 415
imp 416 10
imp 406 417
imp 230 418
imp 215 419
imp 200 420
imp 185 421
imp 167 422
imp 152 423
imp 136 424
imp 119 425
imp 99 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
* 26 6
+ 407 446
* 26 2
+ 409 448
= 447 449
imp 450 10
all 451
imp 452 10
imp 453 10
all 454
imp 455 10
+ 169 100
+ 457 446
+ 4 100
+ 459 448
= 458 460
imp 461 10
all 462
imp 463 10
imp 464 10
all 465
imp 466 10
+ 0 100
+ 468 446
+ 14 100
+ 470 448
= 469 471
imp 472 10
all 473
imp 474 10
imp 475 10
all 476
imp 477 10
imp 467 478
imp 478 467
imp 480 10
imp 479 481
imp 482 10
imp 456 483
all 484
all 485
all 486
all 487
all 488
imp 489 10
imp 445 490
imp 491 10
imp 492 10
imp 81 493
imp 494 10"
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
+ 17 148
+ 17 238
= 717 718
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
all 725
all 726
* 364 5
+ 127 728
* 364 1
+ 112 730
= 729 731
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
+ 17 127
+ 739 728
+ 17 112
+ 741 730
= 740 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 738 749
all 750
all 751
all 752
all 753
+ 133 728
+ 112 17
+ 756 730
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 738
all 765
all 766
all 767
all 768
+ 112 728
+ 17 730
= 770 771
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
= 729 771
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 778 785
imp 738 786
all 787
all 788
all 789
all 790
imp 738 764
all 792
all 793
all 794
all 795
* 512 5
+ 364 797
* 512 1
+ 127 799
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
+ 112 797
+ 17 799
= 808 809
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
+ 364 112
+ 817 797
+ 133 799
= 818 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 816 826
imp 807 827
all 828
all 829
all 830
all 831
all 832
+ 519 127
* 690 5
+ 834 835
+ 512 364
* 690 1
+ 837 838
= 836 839
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
+ 364 17
+ 847 835
+ 127 112
+ 849 838
= 848 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
+ 519 17
+ 858 835
+ 512 112
+ 860 838
= 859 861
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 857 868
imp 846 869
all 870
all 871
all 872
all 873
all 874
all 875
all 876
* 17 127
+ 878 728
* 17 112
+ 880 730
= 879 881
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 738 888
all 889
all 890
all 891
all 892
* 127 5
+ 112 894
* 127 1
+ 17 896
= 895 897
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
+ 17 894
+ 112 896
= 905 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 904 913
all 914
all 915
all 916
* 519 364
* 512 127
+ 918 919
* 512 112
* 519 17
+ 921 922
+ 920 923
+ 924 835
* 512 364
* 519 127
+ 926 927
* 519 112
* 512 17
+ 929 930
+ 928 931
+ 932 838
= 925 933
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 857 940
all 941
all 942
all 943
all 944
all 945
all 946
all 947
v n9
+ 949 512
v n10
* 951 5
+ 950 952
+ 690 519
* 951 1
+ 954 955
= 953 956
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
+ 847 952
+ 849 955
= 964 965
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
* 949 364
* 690 127
+ 973 974
+ 975 923
+ 976 952
* 690 364
* 949 127
+ 978 979
+ 980 931
+ 981 955
= 977 982
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 972 989
imp 963 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
all 998
all 999
+ 951 519
v n11
* 1002 5
+ 1001 1003
+ 949 690
* 1002 1
+ 1005 1006
= 1004 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
+ 860 1003
+ 364 127
+ 1016 1006
= 1015 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
* 951 512
+ 1025 973
+ 17 1026
* 690 112
+ 927 1028
+ 1027 1029
+ 1030 1003
* 949 512
* 951 364
+ 1032 1033
+ 974 929
+ 17 1035
+ 1034 1036
+ 1037 1006
= 1031 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1024 1045
imp 1014 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
v n18
v n15
+ 1058 1059
v n19
* 1061 5
+ 1060 1062
v n17
v n16
+ 1064 1065
* 1061 1
+ 1066 1067
= 1063 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n12
* 51 1076
s 1077
= 216 1078
imp 1079 89
all 1080
imp 1081 89
v n13
* 1 1078
+ 1084 0
= 1083 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1082 1090
imp 1091 89
* 51 951
s 1093
= 216 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 0
= 1002 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
* 51 690
s 1108
= 216 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 0
= 949 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
* 51 512
s 1123
= 216 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 0
= 519 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
* 563 1076
s 1138
= 562 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 127
= 1083 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
* 563 951
s 1153
= 665 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 112
= 1002 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
* 563 690
s 1168
= 169 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 17
= 949 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
* 563 512
s 1183
= 7 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 5
= 519 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
+ 563 1
= 1198 951
imp 1199 89
all 1200
imp 1201 89
* 563 1064
s 1203
= 562 1204
imp 1205 89
all 1206
imp 1207 89
* 1 1204
+ 1209 127
= 1058 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1208 1215
imp 1216 89
* 563 1059
s 1218
= 665 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 112
= 1065 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
* 563 1083
s 1233
= 169 1234
imp 1235 89
all 1236
imp 1237 89
v n14
* 1 1234
+ 1240 17
= 1239 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1238 1246
imp 1247 89
* 563 1002
s 1249
= 7 1250
imp 1251 89
all 1252
imp 1253 89
* 1 1250
+ 1255 5
= 1076 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1254 1261
imp 1262 89
v n23
* 1264 364
v n22
* 1266 127
+ 1265 1267
+ 5 1268
s 1269
+ 1270 1
s 512
s 1272
* 1273 1058
s 1274
= 1271 1275
imp 1276 89
all 1277
imp 1278 89
* 1 1275
+ 1280 1269
= 1061 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
* 1266 364
* 1264 127
+ 1289 1290
s 1291
+ 1292 1
* 1273 1065
s 1294
= 1293 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 1291
= 1064 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
v n21
* 1309 112
v n20
* 1311 17
+ 1310 1312
+ 5 1313
s 1314
+ 1315 1
* 1273 1239
s 1317
= 1316 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 1314
= 1059 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
* 1311 112
* 1309 17
+ 1332 1333
s 1334
+ 1335 1
* 1273 1076
s 1337
= 1336 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 1334
= 1083 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
imp 1331 1352
imp 1353 89
imp 1354 89
imp 1308 1355
imp 1356 89
imp 1357 89
imp 1288 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1263 1363
imp 1248 1364
imp 1232 1365
imp 1217 1366
imp 1202 1367
all 1368
all 1369
all 1370
all 1371
all 1372
+ 847 1062
+ 849 1067
= 1374 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1373 1382
imp 1197 1383
imp 1182 1384
imp 1167 1385
imp 1152 1386
imp 1137 1387
imp 1122 1388
imp 1107 1389
imp 1092 1390
imp 1075 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
all 1406
all 1407
all 1408
all 1409
+ 847 797
+ 849 799
= 1411 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
+ 364 0
+ 1420 797
+ 127 0
+ 1422 799
= 1421 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
+ 112 0
+ 1431 797
+ 17 0
+ 1433 799
= 1432 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1430 1441
imp 1441 1430
imp 1443 89
imp 1442 1444
imp 1445 89
imp 1419 1446
all 1447
all 1448
all 1449
all 1450
all 1451
imp 1452 89
imp 1410 1453
imp 1454 89
hyp
mp 716 1456 1456
mp 1410 1456 1456
mp 1452 1458 1456
intro 1459
mp 1455 1457 1460
intro 1461
intro 1462
+ 112 127
+ 1464 797
+ 17 364
+ 1466 799
= 1465 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
+ 127 364
* 519 5
+ 1475 1476
+ 112 512
* 519 1
+ 1478 1479
= 1477 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
+ 512 17
+ 1488 1476
+ 1420 1479
= 1489 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
+ 133 1476
+ 1431 1479
= 1498 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1497 1506
imp 1487 1507
+ 364 512
+ 1509 835
+ 127 519
+ 1511 838
= 1510 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 868 857
imp 1519 1520
all 1521
+ 512 127
* 949 5
+ 1523 1524
+ 364 690
* 949 1
+ 1526 1527
= 1525 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
+ 690 17
+ 1536 1524
+ 849 1527
= 1537 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
+ 1488 1524
+ 817 1527
= 1546 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1545 1554
imp 1535 1555
all 1556
all 1557
+ 834 952
+ 837 955
= 1559 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
+ 858 952
+ 860 955
= 1568 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 972 1576
imp 1567 1577
all 1578
all 1579
all 1580
+ 690 127
+ 1582 1003
+ 837 1006
= 1583 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
+ 847 1003
+ 849 1006
= 1592 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
+ 1536 1003
+ 860 1006
= 1601 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1600 1609
imp 1591 1610
all 1611
all 1612
all 1613
all 1614
* 1076 5
+ 834 1616
* 1076 1
+ 837 1618
= 1617 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
+ 847 1616
+ 849 1618
= 1627 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
+ 858 1616
+ 860 1618
= 1636 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1635 1644
imp 1626 1645
all 1646
all 1647
all 1648
all 1649
all 1650
spec 876 127 1456
spec 1651 5 1652
spec 1615 1 1653
spec 1581 112 1654
spec 1558 17 1655
spec 1522 0 1656
spec 1508 0 1657
+ 17 1479
= 1477 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
+ 1 112
+ 1 127
= 128 1668
spec 15 112 1456
spec 1669 1 1670
+ 17 1476
+ 860 1479
= 1672 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
+ 5 17
= 113 1667
spec 15 17 1456
spec 1682 5 1683
+ 860 1476
= 1685 1659
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 1680
+ 112 835
+ 17 838
= 1694 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
+ 17 835
+ 112 838
= 1703 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1702 1711
all 1712
spec 916 127 1456
spec 1713 113 1714
spec 1693 18 1715
mp 1419 1716 1456
subst 1680 18 1681 1684 1717
subst 1666 113 1667 1671 1718
mp 1474 1658 1719
mp 1430 1720 1456
intro 1721
mp 1442 1456 1722
+ 1016 1479
= 1685 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1506 1497
imp 1731 1732
+ 1582 1524
+ 519 512
+ 1735 1527
= 1734 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
= 1546 1538
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
+ 519 112
+ 1751 1527
= 1537 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1750 1759
imp 1743 1760
all 1761
all 1762
+ 949 127
+ 1764 952
+ 690 364
+ 1766 955
= 1765 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
+ 949 17
+ 1775 952
+ 690 112
+ 1777 955
= 1776 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 972 1785
imp 1774 1786
all 1787
all 1788
all 1789
+ 951 127
+ 1791 1003
= 1792 1584
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
+ 951 17
+ 1800 1003
= 1801 1602
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1600 1808
imp 1799 1809
all 1810
all 1811
all 1812
all 1813
spec 1651 112 1652
spec 1814 17 1815
spec 1790 5 1816
spec 1763 1 1817
spec 871 0 1818
spec 1733 0 1819
mp 1419 1820 1456
mp 1441 1821 1456
intro 1822
mp 1443 1723 1823
intro 1824
intro 1825
gen 1826
gen 1827
gen 1828
gen 1829
gen 1830
mp 1452 1463 1831
intro 1832
= 8 512
imp 1834 89
all 1835
imp 1836 89
v n24
* 1838 5
+ 847 1839
* 1838 1
+ 849 1841
= 1840 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1263 1849
imp 1248 1850
imp 1232 1851
imp 1217 1852
all 1853
all 1854
all 1855
all 1856
imp 1837 1857
all 1858
* 1272 1083
s 1860
= 1198 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 364
= 1239 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
* 1272 1002
s 1875
= 562 1876
imp 1877 89
all 1878
imp 1879 89
* 1 1876
+ 1881 127
= 1076 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1880 1887
imp 1888 89
* 1272 949
s 1890
= 665 1891
imp 1892 89
all 1893
imp 1894 89
* 1 1891
+ 1896 112
= 951 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
* 1272 519
s 1905
= 7 1906
imp 1907 89
all 1908
imp 1909 89
* 1 1906
+ 1911 5
= 690 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1910 1917
imp 1918 89
* 1311 5
+ 1488 1920
* 1311 1
+ 1016 1922
= 1921 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1919 1930
imp 1904 1931
imp 1889 1932
imp 1874 1933
+ 1272 1
s 519
* 1936 1239
s 1937
= 1935 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 512
= 1059 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
* 1936 1076
s 1952
= 1198 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 364
= 1083 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
* 1936 951
s 1967
= 169 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 17
= 1002 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
* 1936 690
s 1982
= 7 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 5
= 949 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
* 1309 5
+ 858 1997
* 1309 1
+ 860 1999
= 1998 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1996 2007
imp 1981 2008
imp 1966 2009
imp 1951 2010
all 2011
+ 1936 1
s 690
* 2014 1059
s 2015
= 2013 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 519
= 1065 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
* 2014 1083
s 2030
= 665 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 112
= 1239 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
* 2014 1002
s 2045
= 169 2046
imp 2047 89
all 2048
imp 2049 89
* 1 2046
+ 2051 17
= 1076 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2050 2057
imp 2058 89
* 2014 949
s 2060
= 7 2061
imp 2062 89
all 2063
imp 2064 89
* 1 2061
+ 2066 5
= 951 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
* 1266 5
+ 1536 2075
* 1266 1
+ 849 2077
= 2076 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2074 2085
imp 2059 2086
imp 2044 2087
imp 2029 2088
all 2089
all 2090
s 949
* 2092 1065
s 2093
= 562 2094
imp 2095 89
all 2096
imp 2097 89
* 1 2094
+ 2099 127
= 1064 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
* 2092 1239
s 2108
= 665 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 112
= 1059 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
* 2092 1076
s 2123
= 169 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 17
= 1083 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
* 2092 951
s 2138
= 7 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 5
= 1002 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
* 1264 5
+ 847 2153
* 1264 1
+ 849 2155
= 2154 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2152 2163
imp 2137 2164
imp 2122 2165
imp 2107 2166
all 2167
all 2168
all 2169
+ 364 1
= 2171 364
imp 2172 89
all 2173
imp 2174 89
spec 1858 127 1456
spec 92 127 1456
mp 2175 2176 2177
spec 2170 112 2178
spec 2091 17 2179
spec 2012 5 2180
spec 1934 1 2181
mp 1152 2182 1456
mp 1167 2183 1456
mp 1182 2184 1456
mp 1197 2185 1456
intro 2186
= 7 512
imp 2188 89
all 2189
imp 2190 89
s 563
* 2192 1064
s 2193
= 562 2194
imp 2195 89
all 2196
imp 2197 89
* 1 2194
+ 2199 127
= 1058 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2198 2205
imp 2206 89
* 2192 1059
s 2208
= 665 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 112
= 1065 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
* 2192 1083
s 2223
= 169 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 17
= 1239 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
* 2192 1002
s 2238
= 7 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 5
= 1076 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
imp 2252 1849
imp 2237 2253
imp 2222 2254
imp 2207 2255
all 2256
all 2257
all 2258
all 2259
imp 2191 2260
imp 1858 2261
all 2262
= 2 364
imp 2264 89
all 2265
imp 2266 89
* 51 1065
s 2268
= 562 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 127
= 1064 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
* 51 1239
s 2283
= 665 2284
imp 2285 89
all 2286
imp 2287 89
* 1 2284
+ 2289 112
= 1059 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2288 2295
imp 2296 89
= 169 1078
imp 2298 89
all 2299
imp 2300 89
+ 1084 17
= 1083 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2301 2307
imp 2308 89
= 7 1094
imp 2310 89
all 2311
imp 2312 89
+ 1099 5
= 1002 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 2321 2163
imp 2309 2322
imp 2297 2323
imp 2282 2324
all 2325
all 2326
all 2327
all 2328
imp 2267 2329
ind 1858
+ 741 1839
+ 1016 1841
= 2332 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
= 1 127
= 216 2269
imp 2342 89
all 2343
imp 2344 89
+ 2274 0
= 1064 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
* 51 1064
s 2354
= 1198 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 364
= 1058 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
= 7 2355
imp 2369 89
all 2370
imp 2371 89
+ 2360 5
= 1058 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2372 2378
imp 2379 89
= 127 1
imp 2380 2381
imp 2368 2382
* 51 1058
s 2384
= 169 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 17
= 1061 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
= 7 2385
imp 2399 89
all 2400
imp 2401 89
+ 2390 5
= 1061 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2402 2408
imp 2409 89
imp 2410 104
imp 2398 2411
all 2412
* 283 1061
s 2414
= 169 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 17
= 1311 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
= 7 2415
imp 2429 89
all 2430
imp 2431 89
+ 2420 5
= 1311 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
imp 2440 104
imp 2428 2441
all 2442
all 2443
= 1309 462
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 460 2449
imp 2450 89
= 1309 617
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 616 2456
imp 2457 89
imp 2458 104
imp 2451 2459
all 2460
all 2461
all 2462
spec 630 1065 1456
spec 2463 1059 2464
spec 2444 0 2465
spec 2413 112 2466
spec 2383 0 2467
mp 2282 2468 1456
mp 2353 2469 1456
refl 112
law 2471
subst 2341 112 0 2470 2472
+ 0 112
+ 2474 1839
+ 739 1841
= 2475 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 1 112
= 216 2284
imp 2485 89
all 2486
imp 2487 89
+ 2289 0
= 1059 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2488 2494
imp 2495 89
* 51 1059
s 2497
= 562 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 127
= 1065 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
= 7 2498
imp 2512 89
all 2513
imp 2514 89
+ 2503 5
= 1065 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2515 2521
imp 2522 89
= 112 1
imp 2523 2524
imp 2511 2525
= 169 2269
imp 2527 89
all 2528
imp 2529 89
+ 2274 17
= 1064 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
= 7 2269
imp 2539 89
all 2540
imp 2541 89
+ 2274 5
= 1064 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2542 2548
imp 2549 89
imp 2550 104
imp 2538 2551
all 2552
* 283 1064
s 2554
= 169 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 17
= 1058 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
= 7 2555
imp 2569 89
all 2570
imp 2571 89
+ 2560 5
= 1058 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 104
imp 2568 2581
all 2582
all 2583
= 1061 462
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 460 2589
imp 2590 89
= 1061 617
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 616 2596
imp 2597 89
imp 2598 104
imp 2591 2599
all 2600
all 2601
all 2602
spec 630 1239 1456
spec 2603 1083 2604
spec 2584 0 2605
spec 2553 17 2606
spec 2526 0 2607
mp 2297 2608 1456
mp 2496 2609 1456
refl 17
law 2611
subst 2484 17 0 2610 2612
+ 0 17
+ 2614 1841
= 2475 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
= 1 17
* 51 1083
s 2624
= 665 2625
imp 2626 89
all 2627
imp 2628 89
* 1 2625
+ 2630 112
= 1239 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2629 2636
imp 2637 89
= 7 2625
imp 2639 89
all 2640
imp 2641 89
+ 2630 5
= 1239 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
= 17 1
imp 2650 2651
imp 2638 2652
= 169 2284
imp 2654 89
all 2655
imp 2656 89
+ 2289 17
= 1059 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2657 2663
imp 2664 89
= 7 2284
imp 2666 89
all 2667
imp 2668 89
+ 2289 5
= 1059 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 2677 104
imp 2665 2678
all 2679
* 283 1059
s 2681
= 169 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 17
= 1065 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
= 7 2682
imp 2696 89
all 2697
imp 2698 89
+ 2687 5
= 1065 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2699 2705
imp 2706 89
imp 2707 104
imp 2695 2708
all 2709
all 2710
= 1064 462
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 460 2716
imp 2717 89
= 1064 617
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 616 2723
imp 2724 89
imp 2725 104
imp 2718 2726
all 2727
all 2728
all 2729
spec 630 1076 1456
spec 2730 1002 2731
spec 2711 0 2732
spec 2680 5 2733
spec 2653 0 2734
mp 2309 2735 1456
mp 1092 2736 1456
refl 5
law 2738
subst 2623 5 0 2737 2739
+ 2614 1839
+ 0 0
+ 2742 1841
= 2741 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
= 1 5
* 51 1002
s 2752
= 169 2753
imp 2754 89
all 2755
imp 2756 89
* 1 2753
+ 2758 17
= 1076 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2757 2764
imp 2765 89
= 7 2753
imp 2767 89
all 2768
imp 2769 89
+ 2758 5
= 1076 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
imp 2778 104
imp 2766 2779
= 7 1078
imp 2781 89
all 2782
imp 2783 89
+ 1084 5
= 1083 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2784 2790
imp 2791 89
imp 2792 104
imp 2309 2793
all 2794
* 283 1083
s 2796
= 169 2797
imp 2798 89
all 2799
imp 2800 89
* 1 2797
+ 2802 17
= 1239 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2801 2808
imp 2809 89
= 7 2797
imp 2811 89
all 2812
imp 2813 89
+ 2802 5
= 1239 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2814 2820
imp 2821 89
imp 2822 104
imp 2810 2823
all 2824
all 2825
= 1059 462
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 460 2831
imp 2832 89
= 1059 617
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 616 2838
imp 2839 89
imp 2840 104
imp 2833 2841
all 2842
all 2843
all 2844
spec 630 951 1456
spec 2845 949 2846
spec 2826 0 2847
spec 2795 1 2848
spec 2780 0 2849
mp 2321 2850 1456
mp 1107 2851 1456
refl 1
law 2853
subst 2751 1 0 2852 2854
+ 17 1839
+ 17 1841
= 2856 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
spec 726 1309 1456
spec 2864 2742 2865
subst 2750 0 1 2855 2866
subst 2622 0 5 2740 2867
subst 2483 0 17 2613 2868
subst 2340 0 112 2473 2869
intro 2870
intro 2871
intro 2872
intro 2873
gen 2874
gen 2875
gen 2876
gen 2877
intro 2878
mp 2330 2331 2879
* 1272 1058
s 2881
= 7 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 5
= 1061 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
all 2896
* 168 1061
s 2898
= 7 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 5
= 1311 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
= 1309 318
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 307 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
all 2925
spec 335 1064 1456
spec 2926 1065 2927
spec 2915 127 2928
v n25
* 2930 5
+ 860 2931
* 2930 1
+ 1016 2933
= 2932 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
* 1936 1064
s 2942
= 7 2943
imp 2944 89
all 2945
imp 2946 89
* 1 2943
+ 2948 5
= 1058 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2947 2954
imp 2955 89
imp 2956 89
all 2957
* 168 1058
s 2959
= 7 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 5
= 1061 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
= 1311 318
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 307 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
all 2986
spec 335 1065 1456
spec 2987 1059 2988
spec 2976 364 2989
v n26
* 2991 5
+ 834 2992
* 2991 1
+ 837 2994
= 2993 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
* 2014 1065
s 3003
= 7 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 5
= 1064 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
imp 3017 89
all 3018
* 168 1064
s 3020
= 7 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 5
= 1058 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
= 1061 318
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 307 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
all 3047
spec 335 1059 1456
spec 3048 1239 3049
spec 3037 512 3050
v n27
* 3052 5
+ 1766 3053
* 3052 1
+ 1735 3055
= 3054 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
* 2092 1059
s 3064
= 7 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 5
= 1065 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
all 3079
* 168 1065
s 3081
= 7 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 5
= 1064 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
= 1058 318
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 307 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
all 3108
spec 335 1239 1456
spec 3109 1083 3110
spec 3098 519 3111
v n28
* 3113 5
+ 950 3114
* 3113 1
+ 954 3116
= 3115 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
* 3052 364
* 2991 127
+ 3125 3126
+ 5 3127
s 3128
+ 3129 1
s 951
s 3131
* 3132 1266
s 3133
= 3130 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 3128
= 1264 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
* 2991 364
* 3052 127
+ 3148 3149
s 3150
+ 3151 1
* 3132 1311
s 3153
= 3152 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 3150
= 1309 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
* 2930 112
* 1838 17
+ 3168 3169
+ 5 3170
s 3171
+ 3172 1
* 3132 1058
s 3174
= 3173 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 3171
= 1061 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
* 1838 112
* 2930 17
+ 3189 3190
s 3191
+ 3192 1
* 3132 1065
s 3194
= 3193 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 3191
= 1064 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
imp 3208 89
imp 3188 3209
imp 3210 89
imp 3211 89
imp 3167 3212
imp 3213 89
imp 3214 89
imp 3147 3215
imp 3216 89
imp 3217 89
all 3218
* 2092 1064
s 3220
= 169 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 17
= 1058 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
* 2092 1061
s 3235
= 665 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 112
= 1311 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
* 2092 1309
s 3250
= 562 3251
imp 3252 89
all 3253
imp 3254 89
* 1 3251
+ 3256 127
= 1266 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3255 3262
imp 3263 89
+ 2092 1
= 3265 1239
imp 3266 89
all 3267
imp 3268 89
+ 3131 1
= 3270 1059
imp 3271 89
all 3272
imp 3273 89
* 3131 1266
s 3275
= 1198 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 364
= 1264 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
* 3131 1311
s 3290
= 562 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 127
= 1309 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
* 3131 1058
s 3305
= 665 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 112
= 1061 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
* 3131 1065
s 3320
= 7 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 5
= 1064 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
* 3113 512
+ 3335 3125
+ 5 3336
s 3337
+ 3338 1
s 1002
s 3340
* 3341 1264
s 3342
= 3339 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 3337
= 1838 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
* 3052 512
* 3113 364
+ 3357 3358
s 3359
+ 3360 1
* 3341 1309
s 3362
= 3361 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 3359
= 1266 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
+ 3126 3190
+ 5 3377
s 3378
+ 3379 1
* 3341 1061
s 3381
= 3380 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 3378
= 1311 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
* 2930 127
* 2991 17
+ 3396 3397
s 3398
+ 3399 1
* 3341 1064
s 3401
= 3400 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 3398
= 1058 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3395 3416
imp 3417 89
imp 3418 89
imp 3376 3419
imp 3420 89
imp 3421 89
imp 3356 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3334 3427
imp 3319 3428
imp 3304 3429
imp 3289 3430
imp 3274 3431
+ 3340 1
= 3433 1065
imp 3434 89
all 3435
imp 3436 89
* 3340 1264
s 3438
= 1935 3439
imp 3440 89
all 3441
imp 3442 89
* 1 3439
+ 3444 512
= 1838 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3443 3450
imp 3451 89
* 3340 1309
s 3453
= 1198 3454
imp 3455 89
all 3456
imp 3457 89
* 1 3454
+ 3459 364
= 1266 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3458 3465
imp 3466 89
* 3340 1061
s 3468
= 169 3469
imp 3470 89
all 3471
imp 3472 89
* 1 3469
+ 3474 17
= 1311 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3473 3480
imp 3481 89
* 3340 1064
s 3483
= 7 3484
imp 3485 89
all 3486
imp 3487 89
* 1 3484
+ 3489 5
= 1058 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3488 3495
imp 3496 89
v n29
* 3498 519
+ 3499 3335
+ 5 3500
s 3501
+ 3502 1
s 1076
s 3504
* 3505 1838
s 3506
= 3503 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 3501
= 2930 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
* 3113 519
* 3498 512
+ 3521 3522
s 3523
+ 3524 1
* 3505 1266
s 3526
= 3525 3527
imp 3528 89
all 3529
imp 3530 89
* 1 3527
+ 3532 3523
= 1264 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
* 3052 112
+ 3541 3397
+ 5 3542
s 3543
+ 3544 1
* 3505 1311
s 3546
= 3545 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 3543
= 1309 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
* 2991 112
* 3052 17
+ 3561 3562
s 3563
+ 3564 1
* 3505 1058
s 3566
= 3565 3567
imp 3568 89
all 3569
imp 3570 89
* 1 3567
+ 3572 3563
= 1061 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3571 3578
imp 3579 89
imp 3580 89
imp 3560 3581
imp 3582 89
imp 3583 89
imp 3540 3584
imp 3585 89
imp 3586 89
imp 3520 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3497 3592
imp 3482 3593
imp 3467 3594
imp 3452 3595
imp 3437 3596
all 3597
+ 3504 1
= 3599 1064
imp 3600 89
all 3601
imp 3602 89
* 3504 1838
s 3604
= 2013 3605
imp 3606 89
all 3607
imp 3608 89
* 1 3605
+ 3610 519
= 2930 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3609 3616
imp 3617 89
* 3504 1266
s 3619
= 665 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 112
= 1264 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
* 3504 1311
s 3634
= 169 3635
imp 3636 89
all 3637
imp 3638 89
* 1 3635
+ 3640 17
= 1309 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3639 3646
imp 3647 89
* 3504 1058
s 3649
= 7 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 5
= 1061 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
v n30
* 3664 690
* 3498 127
+ 3665 3666
+ 5 3667
s 3668
+ 3669 1
s 1083
s 3671
* 3672 2930
s 3673
= 3670 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 3668
= 2991 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
* 3498 690
* 3664 127
+ 3688 3689
s 3690
+ 3691 1
* 3672 1264
s 3693
= 3692 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 3690
= 1838 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
* 3113 112
+ 3708 3562
+ 5 3709
s 3710
+ 3711 1
* 3672 1309
s 3713
= 3712 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 3710
= 1266 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
* 3113 17
+ 3541 3728
s 3729
+ 3730 1
* 3672 1061
s 3732
= 3731 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 3729
= 1311 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
imp 3746 89
imp 3727 3747
imp 3748 89
imp 3749 89
imp 3707 3750
imp 3751 89
imp 3752 89
imp 3687 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3663 3758
imp 3648 3759
imp 3633 3760
imp 3618 3761
imp 3603 3762
all 3763
all 3764
+ 3671 1
= 3766 1058
imp 3767 89
all 3768
imp 3769 89
* 3671 2930
s 3771
= 562 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 127
= 2991 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
* 3671 1264
s 3786
= 665 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 112
= 1838 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
* 3671 1309
s 3801
= 169 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 17
= 1266 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
* 3671 1061
s 3816
= 7 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 5
= 1311 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
v n31
* 3831 364
+ 3832 3689
+ 5 3833
s 3834
+ 3835 1
s 1239
s 3837
* 3838 2991
s 3839
= 3836 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 3834
= 3052 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
* 3664 364
* 3831 127
+ 3854 3855
s 3856
+ 3857 1
* 3838 1838
s 3859
= 3858 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 3856
= 2930 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
* 3498 112
+ 3874 3728
+ 5 3875
s 3876
+ 3877 1
* 3838 1266
s 3879
= 3878 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 3876
= 1264 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
* 3498 17
+ 3708 3894
s 3895
+ 3896 1
* 3838 1311
s 3898
= 3897 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 3895
= 1309 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
imp 3912 89
imp 3893 3913
imp 3914 89
imp 3915 89
imp 3873 3916
imp 3917 89
imp 3918 89
imp 3853 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3830 3924
imp 3815 3925
imp 3800 3926
imp 3785 3927
imp 3770 3928
all 3929
all 3930
all 3931
= 1198 1061
imp 3933 89
all 3934
imp 3935 89
* 563 2991
s 3937
= 562 3938
imp 3939 89
all 3940
imp 3941 89
* 1 3938
+ 3943 127
= 3052 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3942 3949
imp 3950 89
* 563 1838
s 3952
= 665 3953
imp 3954 89
all 3955
imp 3956 89
* 1 3953
+ 3958 112
= 2930 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3957 3964
imp 3965 89
* 563 1266
s 3967
= 169 3968
imp 3969 89
all 3970
imp 3971 89
* 1 3968
+ 3973 17
= 1264 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3972 3979
imp 3980 89
* 563 1311
s 3982
= 7 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 5
= 1309 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
v n32
* 3997 364
+ 3998 3855
+ 5 3999
s 4000
+ 4001 1
* 1273 3052
s 4003
= 4002 4004
imp 4005 89
all 4006
imp 4007 89
* 1 4004
+ 4009 4000
= 3113 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4008 4015
imp 4016 89
* 3997 127
+ 3832 4018
s 4019
+ 4020 1
* 1273 2930
s 4022
= 4021 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 4019
= 2991 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
* 3664 112
+ 4037 3894
+ 5 4038
s 4039
+ 4040 1
* 1273 1264
s 4042
= 4041 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 4039
= 1838 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
* 3664 17
+ 3874 4057
s 4058
+ 4059 1
* 1273 1309
s 4061
= 4060 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 4058
= 1266 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
imp 4075 89
imp 4056 4076
imp 4077 89
imp 4078 89
imp 4036 4079
imp 4080 89
imp 4081 89
imp 4017 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 3996 4087
imp 3981 4088
imp 3966 4089
imp 3951 4090
imp 3936 4091
all 4092
all 4093
all 4094
all 4095
spec 4096 690 1456
spec 3932 112 4097
spec 3765 17 4098
spec 3598 5 4099
spec 3432 1 4100
mp 3269 4101 1456
mp 3264 4102 1456
mp 3249 4103 1456
mp 3234 4104 1456
mp 3078 4105 1456
* 3498 5
+ 1001 4107
* 3498 1
+ 1005 4109
= 4108 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
+ 17 690
* 3664 5
+ 4118 4119
+ 951 949
* 3664 1
+ 4121 4122
= 4120 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
+ 3126 3168
+ 1 4131
= 1 949
= 3265 3134
imp 4134 89
all 4135
imp 4136 89
+ 3139 949
= 1264 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4137 4143
imp 4144 89
= 3270 3343
imp 4146 89
all 4147
imp 4148 89
+ 3348 951
= 1838 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
= 7 3343
imp 4158 89
all 4159
imp 4160 89
+ 3348 5
= 1838 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
= 949 1
imp 4169 4170
imp 4157 4171
= 169 3507
imp 4173 89
all 4174
imp 4175 89
+ 3512 17
= 2930 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
= 7 3507
imp 4185 89
all 4186
imp 4187 89
+ 3512 5
= 2930 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4188 4194
imp 4195 89
imp 4196 104
imp 4184 4197
all 4198
* 283 2930
s 4200
= 169 4201
imp 4202 89
all 4203
imp 4204 89
* 1 4201
+ 4206 17
= 2991 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4205 4212
imp 4213 89
= 7 4201
imp 4215 89
all 4216
imp 4217 89
+ 4206 5
= 2991 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 104
imp 4214 4227
all 4228
all 4229
= 3052 462
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 460 4235
imp 4236 89
= 3052 617
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 616 4242
imp 4243 89
imp 4244 104
imp 4237 4245
all 4246
all 4247
all 4248
spec 630 1266 1456
spec 4249 1309 4250
spec 4230 2092 4251
spec 4199 690 4252
spec 4172 4132 4253
mp 4145 4254 1456
mp 3147 4255 1456
refl 690
law 4257
subst 4133 690 4132 4256 4258
+ 112 3500
+ 4260 690
+ 4261 4119
+ 17 949
+ 4263 4122
= 4262 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
+ 3396 3561
= 1 690
+ 2014 1
= 4274 3154
imp 4275 89
all 4276
imp 4277 89
+ 3159 690
= 1309 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4278 4284
imp 4285 89
= 3265 3363
imp 4287 89
all 4288
imp 4289 89
+ 3368 949
= 1266 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4290 4296
imp 4297 89
= 7 3363
imp 4299 89
all 4300
imp 4301 89
+ 3368 5
= 1266 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
= 690 1
imp 4310 4311
imp 4298 4312
= 169 3527
imp 4314 89
all 4315
imp 4316 89
+ 3532 17
= 1264 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
= 7 3527
imp 4326 89
all 4327
imp 4328 89
+ 3532 5
= 1264 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 104
imp 4325 4338
all 4339
* 283 1264
s 4341
= 169 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 17
= 1838 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
= 7 4342
imp 4356 89
all 4357
imp 4358 89
+ 4347 5
= 1838 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
imp 4367 104
imp 4355 4368
all 4369
all 4370
= 2930 462
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 460 4376
imp 4377 89
= 2930 617
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 616 4383
imp 4384 89
imp 4385 104
imp 4378 4386
all 4387
all 4388
all 4389
spec 630 1311 1456
spec 4390 1061 4391
spec 4371 2092 4392
spec 4340 519 4393
spec 4313 4272 4394
mp 4286 4395 1456
mp 3167 4396 1456
refl 519
law 4398
subst 4273 519 4272 4397 4399
+ 3523 17
+ 4401 4122
= 4262 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
+ 3169 2153
+ 1 4410
= 1 519
= 2013 3175
imp 4413 89
all 4414
imp 4415 89
+ 3180 519
= 1061 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
= 4274 3382
imp 4425 89
all 4426
imp 4427 89
+ 3387 690
= 1311 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
= 7 3382
imp 4437 89
all 4438
imp 4439 89
+ 3387 5
= 1311 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4440 4446
imp 4447 89
= 519 1
imp 4448 4449
imp 4436 4450
= 169 3547
imp 4452 89
all 4453
imp 4454 89
+ 3552 17
= 1309 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4455 4461
imp 4462 89
= 7 3547
imp 4464 89
all 4465
imp 4466 89
+ 3552 5
= 1309 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4474 89
imp 4475 104
imp 4463 4476
all 4477
* 283 1309
s 4479
= 169 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 17
= 1266 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
= 7 4480
imp 4494 89
all 4495
imp 4496 89
+ 4485 5
= 1266 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4497 4503
imp 4504 89
imp 4505 104
imp 4493 4506
all 4507
all 4508
= 1264 462
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 460 4514
imp 4515 89
= 1264 617
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 616 4521
imp 4522 89
imp 4523 104
imp 4516 4524
all 4525
all 4526
all 4527
spec 630 1058 1456
spec 4528 1064 4529
spec 4509 2092 4530
spec 4478 512 4531
spec 4451 4411 4532
mp 4424 4533 1456
mp 3188 4534 1456
refl 512
law 4536
subst 4412 512 4411 4535 4537
+ 4260 17
+ 4539 4119
+ 112 3127
+ 3523 4541
+ 4542 4122
= 4540 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
* 1264 17
+ 4551 1839
= 1 512
= 1935 3195
imp 4554 89
all 4555
imp 4556 89
+ 3200 512
= 1064 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
= 2013 3402
imp 4566 89
all 4567
imp 4568 89
+ 3407 519
= 1058 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
= 7 3402
imp 4578 89
all 4579
imp 4580 89
+ 3407 5
= 1058 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4581 4587
imp 4588 89
= 512 1
imp 4589 4590
imp 4577 4591
= 169 3567
imp 4593 89
all 4594
imp 4595 89
+ 3572 17
= 1061 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4596 4602
imp 4603 89
= 7 3567
imp 4605 89
all 4606
imp 4607 89
+ 3572 5
= 1061 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4608 4614
imp 4615 89
imp 4616 104
imp 4604 4617
all 4618
spec 2444 2092 2465
spec 4619 364 4620
spec 4592 4552 4621
mp 4565 4622 1456
mp 3208 4623 1456
refl 364
law 4625
subst 4553 364 4552 4624 4626
+ 860 4107
+ 1016 4109
= 4628 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
+ 3113 2930
+ 4637 4107
+ 3052 2991
+ 4639 4109
= 4638 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
+ 3498 2991
+ 4648 4119
+ 3113 3052
+ 4650 4122
= 4649 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
+ 834 4119
+ 837 4122
= 4659 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
+ 17 3500
+ 4668 3150
+ 4669 4119
+ 17 3127
+ 3523 4671
+ 4672 4122
= 4670 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4667 4680
imp 4658 4681
+ 3664 3052
* 3831 5
+ 4683 4684
+ 3498 3113
* 3831 1
+ 4686 4687
= 4685 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
+ 1777 4684
+ 1735 4687
= 4696 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
+ 3665 3499
+ 17 4705
+ 3357 3708
+ 4706 4707
+ 4708 4684
* 3664 519
+ 3688 4710
+ 3335 3541
+ 17 4712
+ 4711 4713
+ 4714 4687
= 4709 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4704 4722
imp 4695 4723
all 4724
+ 3831 3113
* 3997 5
+ 4726 4727
+ 3664 3498
* 3997 1
+ 4729 4730
= 4728 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
+ 949 112
+ 4739 4727
+ 1582 4730
= 4740 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
* 3831 949
+ 4749 3665
+ 17 4750
* 3113 127
+ 4752 3874
+ 4751 4753
+ 4754 4727
* 3664 949
* 3831 690
+ 4756 4757
+ 3666 3708
+ 17 4759
+ 4758 4760
+ 4761 4730
= 4755 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4748 4769
imp 4738 4770
all 4771
all 4772
+ 3997 3498
v n33
* 4775 5
+ 4774 4776
+ 3831 3664
* 4775 1
+ 4778 4779
= 4777 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
+ 951 112
+ 4788 4776
+ 1016 4779
= 4789 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
* 3997 951
+ 4798 3832
+ 17 4799
+ 3666 4037
+ 4800 4801
+ 4802 4776
* 3831 951
+ 4804 3998
+ 3689 3874
+ 17 4806
+ 4805 4807
+ 4808 4779
= 4803 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4797 4816
imp 4787 4817
all 4818
all 4819
all 4820
+ 4775 3664
v n34
* 4823 5
+ 4822 4824
+ 3997 3831
* 4823 1
+ 4826 4827
= 4825 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
+ 860 4824
+ 1016 4827
= 4836 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
* 4775 512
+ 4845 3998
+ 17 4846
* 3831 112
+ 3689 4848
+ 4847 4849
+ 4850 4824
* 3997 512
* 4775 364
+ 4852 4853
+ 3855 4037
+ 17 4855
+ 4854 4856
+ 4857 4827
= 4851 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4844 4865
imp 4835 4866
all 4867
all 4868
all 4869
all 4870
+ 4823 519
v n35
* 4873 5
+ 4872 4874
+ 4775 3997
* 4873 1
+ 4876 4877
= 4875 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
+ 860 4874
+ 1016 4877
= 4886 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
* 4823 512
+ 4895 4853
+ 17 4896
* 3997 112
+ 927 4898
+ 4897 4899
+ 4900 4874
* 4823 364
+ 4845 4902
+ 4018 929
+ 17 4904
+ 4903 4905
+ 4906 4877
= 4901 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4894 4914
imp 4885 4915
all 4916
all 4917
all 4918
all 4919
all 4920
+ 4873 519
v n36
* 4923 5
+ 4922 4924
+ 4823 690
* 4923 1
+ 4926 4927
= 4925 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
+ 860 4924
+ 1016 4927
= 4936 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
* 4873 512
+ 4945 4902
+ 17 4946
+ 4947 1029
+ 4948 4924
* 4873 364
+ 4895 4950
+ 4951 1036
+ 4952 4927
= 4949 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4944 4960
imp 4935 4961
all 4962
all 4963
all 4964
all 4965
all 4966
all 4967
+ 4923 519
v n37
* 4970 5
+ 4969 4971
* 4970 1
+ 1005 4973
= 4972 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
+ 860 4971
+ 1016 4973
= 4982 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
* 4923 512
+ 4991 973
+ 17 4992
+ 4993 1029
+ 4994 4971
* 4923 364
+ 1032 4996
+ 4997 1036
+ 4998 4973
= 4995 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 4990 5006
imp 4981 5007
all 5008
all 5009
all 5010
all 5011
all 5012
all 5013
all 5014
v n38
* 5016 5
+ 1001 5017
* 5016 1
+ 1005 5019
= 5018 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
+ 860 5017
+ 1016 5019
= 5028 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
+ 1030 5017
+ 1037 5019
= 5037 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5036 5045
imp 5027 5046
all 5047
all 5048
all 5049
all 5050
all 5051
all 5052
all 5053
all 5054
spec 1056 3052 1456
spec 5055 2991 5056
spec 5015 2930 5057
spec 4968 1838 5058
spec 4921 1264 5059
spec 4871 127 5060
spec 4821 112 5061
spec 4773 17 5062
spec 4725 5 5063
spec 4682 1 5064
mp 4647 5065 1456
= 169 3321
imp 5067 89
all 5068
imp 5069 89
+ 3326 17
= 1064 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5070 5076
imp 5077 89
= 562 3469
imp 5079 89
all 5080
imp 5081 89
+ 3474 127
= 1311 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
+ 858 4119
= 5091 4660
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 3497 5098
imp 5090 5099
imp 3467 5100
imp 3452 5101
= 1935 3620
imp 5103 89
all 5104
imp 5105 89
+ 3625 512
= 1264 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5106 5112
imp 5113 89
+ 1536 4684
+ 1751 4687
= 5115 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 3663 5123
imp 3648 5124
imp 5114 5125
imp 3618 5126
all 5127
= 4274 3772
imp 5129 89
all 5130
imp 5131 89
+ 3777 690
= 2991 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
+ 1775 4727
+ 849 4730
= 5141 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 3830 5149
imp 3815 5150
imp 3800 5151
imp 5140 5152
all 5153
all 5154
* 3837 2991
s 5156
= 562 5157
imp 5158 89
all 5159
imp 5160 89
* 1 5157
+ 5162 127
= 3052 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5161 5168
imp 5169 89
* 3837 1838
s 5171
= 665 5172
imp 5173 89
all 5174
imp 5175 89
* 1 5172
+ 5177 112
= 2930 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5176 5183
imp 5184 89
* 3837 1266
s 5186
= 169 5187
imp 5188 89
all 5189
imp 5190 89
* 1 5187
+ 5192 17
= 1264 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5191 5198
imp 5199 89
* 3837 1311
s 5201
= 7 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 5
= 1309 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
+ 847 4776
+ 849 4779
= 5216 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5215 5224
imp 5200 5225
imp 5185 5226
imp 5170 5227
all 5228
all 5229
all 5230
+ 951 1
= 5232 1059
imp 5233 89
all 5234
imp 5235 89
= 5232 3131
imp 5237 89
all 5238
imp 5239 89
+ 1002 1
= 5241 3340
imp 5242 89
all 5243
imp 5244 89
= 3433 5
imp 5246 89
all 5247
imp 5248 89
= 5241 5
imp 5250 89
all 5251
imp 5252 89
imp 5249 5253
imp 5245 5254
+ 1076 1
= 5256 17
imp 5257 89
all 5258
imp 5259 89
= 5256 5
imp 5261 89
all 5262
imp 5263 89
imp 108 5264
imp 5260 5265
all 5266
spec 125 949 1456
spec 5267 2092 5268
spec 5255 1239 5269
spec 102 949 1456
mp 5240 5270 5271
mp 3274 5272 1456
mp 5236 1456 5273
spec 5231 127 5274
spec 5155 112 5275
spec 5128 17 5276
spec 5102 5 5277
mp 3289 5278 1456
mp 3304 5279 1456
mp 3319 5280 1456
mp 5078 5281 1456
mp 4636 5066 5282
subst 4550 4552 364 4627 5283
subst 4409 4411 512 4538 5284
subst 4271 4272 519 4400 5285
subst 4130 4132 690 4259 5286
intro 5287
mp 3208 1456 1456
intro 5289
intro 5290
mp 3210 1456 5291
intro 5292
dne 5293
mp 3208 5288 5294
intro 5295
mp 3188 1456 1456
intro 5297
intro 5298
mp 3210 1456 5299
intro 5300
dne 5301
mp 3188 5296 5302
intro 5303
mp 3211 1456 1456
intro 5305
intro 5306
mp 3213 1456 5307
intro 5308
dne 5309
mp 3211 5304 5310
intro 5311
mp 3167 1456 1456
intro 5313
intro 5314
mp 3213 1456 5315
intro 5316
dne 5317
mp 3167 5312 5318
intro 5319
mp 3214 1456 1456
intro 5321
intro 5322
mp 3216 1456 5323
intro 5324
dne 5325
mp 3214 5320 5326
intro 5327
mp 3147 1456 1456
intro 5329
intro 5330
mp 3216 1456 5331
intro 5332
dne 5333
mp 3147 5328 5334
intro 5335
mp 3217 5336 1456
mp 4117 1456 5337
intro 5338
gen 5339
mp 3219 4106 5340
intro 5341
dne 5342
mp 3124 1456 5343
intro 5344
gen 5345
mp 3080 3112 5346
intro 5347
dne 5348
mp 3063 1456 5349
intro 5350
gen 5351
mp 3019 3051 5352
intro 5353
dne 5354
mp 3002 1456 5355
intro 5356
gen 5357
mp 2958 2990 5358
intro 5359
dne 5360
mp 2941 1456 5361
intro 5362
gen 5363
mp 2897 2929 5364
intro 5365
dne 5366
intro 5367
intro 5368
intro 5369
intro 5370
gen 5371
gen 5372
gen 5373
gen 5374
intro 5375
intro 5376
gen 5377
mp 2263 2880 5378
mp 1859 2187 5379
intro 5380
intro 5381
intro 5382
intro 5383
intro 5384
intro 5385
intro 5386
intro 5387
intro 5388
intro 5389
gen 5390
gen 5391
gen 5392
gen 5393
gen 5394
gen 5395
gen 5396
gen 5397
gen 5398
gen 5399
gen 5400
gen 5401
gen 5402
gen 5403
gen 5404
gen 5405
gen 5406
gen 5407
mp 1410 1833 5408
intro 5409
* 1002 519
+ 5411 1025
+ 112 5412
+ 5413 980
+ 5414 1616
+ 17 1618
= 5415 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
+ 930 728
+ 1029 5424
+ 1 5425
+ 1 5424
+ 1029 5427
+ 5 981
= 5429 1
* 5 364
* 17 512
* 112 690
* 127 519
+ 5433 5434
+ 5432 5435
+ 5431 5436
+ 1 5437
+ 5 931
+ 980 5439
= 1 5440
= 5440 1
+ 5431 5432
+ 1 5443
+ 5435 5444
* 127 949
* 364 690
+ 5446 5447
* 112 519
+ 5432 5449
+ 5 5450
+ 5448 5451
= 5452 1
+ 5432 5434
+ 5431 5454
+ 1 5455
+ 5433 5456
+ 5449 5447
+ 5432 5458
+ 5 5459
+ 5446 5460
= 5461 1
+ 5433 5455
+ 1 5463
+ 5446 5459
+ 5 5465
= 5466 8
= 5465 1
+ 5433 5454
+ 5431 5469
+ 5446 5458
+ 5432 5471
+ 5432 1
= 5472 5473
+ 5449 1
+ 5446 5475
+ 5446 1
+ 5449 5477
= 5476 5478
* 364 951
+ 5480 8
+ 5480 1
+ 5 5482
= 5481 5483
all 5484
spec 34 5433 1456
spec 5485 5432 5486
spec 5479 5434 5487
refl 5470
law 5489
subst 5474 5469 5436 5488 5490
+ 5446 5473
+ 5432 5477
= 5492 5493
spec 5485 5431 5486
spec 5494 5454 5495
subst 5468 5470 5437 5491 5496
refl 5464
law 5498
subst 5467 5463 5437 5497 5499
+ 5446 8
+ 5 5477
= 5501 5502
spec 5485 1 5486
spec 5503 5455 5504
subst 5462 5464 5438 5500 5505
+ 5434 5444
+ 5433 5507
+ 5447 5451
+ 5446 5509
= 5510 5477
= 5509 1
+ 5434 5443
+ 1 5513
+ 5447 5450
+ 5 5515
= 5516 8
= 5515 1
+ 5434 5432
+ 5431 5519
+ 5447 5449
+ 5432 5521
= 5522 5473
+ 5447 1
+ 1 5447
= 5524 5525
spec 15 5434 1456
spec 5526 5432 5527
refl 5520
law 5529
subst 5523 5519 5454 5528 5530
+ 5447 5473
+ 5432 5524
= 5532 5533
* 512 949
+ 5535 8
+ 5535 1
+ 5 5537
= 5536 5538
all 5539
spec 34 5434 1456
spec 5540 5431 5541
spec 5534 5432 5542
subst 5518 5520 5455 5531 5543
refl 5514
law 5545
subst 5517 5513 5455 5544 5546
+ 5447 8
+ 5 5524
= 5548 5549
spec 5540 1 5541
spec 5550 5443 5551
subst 5512 5514 5456 5547 5552
refl 5508
law 5554
subst 5511 5507 5456 5553 5555
+ 5448 1
+ 5446 5524
= 5557 5558
+ 5480 5
+ 5560 1
= 5561 5481
all 5562
spec 23 5433 1456
spec 5563 5434 5564
spec 5559 5444 5565
subst 5453 5508 5457 5556 5566
subst 5453 5457 5438 5506 5567
+ 5435 5427
+ 5448 5439
= 5570 5557
= 5439 8
= 931 1
+ 5432 5431
+ 1 5449
= 5475 5575
spec 15 5432 1456
spec 5576 5431 5577
+ 5432 728
+ 5449 930
= 5580 5475
* 1 512
= 799 5582
spec 66 364 1456
spec 5583 5 5584
refl 5579
law 5586
subst 5581 728 5431 5585 5587
+ 1 930
= 931 5589
* 1 519
= 1479 5591
spec 66 512 1456
spec 5592 17 5593
refl 5424
law 5595
subst 5590 930 5432 5594 5596
subst 5573 5579 5574 5588 5597
subst 5573 5574 5443 5578 5598
refl 5427
law 5600
subst 5572 5424 5443 5599 5601
refl 5569
law 5603
subst 5571 5427 5444 5602 5604
+ 1 5439
= 5440 5606
= 980 1
+ 5434 5433
spec 5526 5433 5527
+ 5434 1028
+ 5447 979
= 5612 5524
* 1 949
= 1527 5614
spec 66 690 1456
spec 5615 112 5616
refl 5611
law 5618
subst 5613 1028 5433 5617 5619
+ 1 979
= 980 5621
* 1 690
= 838 5623
spec 66 519 1456
spec 5624 127 5625
refl 1029
law 5627
subst 5622 927 5434 5626 5628
subst 5608 5611 5609 5620 5629
subst 5608 5609 5435 5610 5630
refl 5428
law 5632
subst 5607 1029 5435 5631 5633
subst 5442 5569 5445 5605 5634
subst 5442 5445 5438 5568 5635
subst 5441 5428 5438 5636 5633
= 5429 8
= 981 1
+ 5435 5443
+ 5448 5450
= 5641 1
+ 5433 5513
+ 5446 5515
= 5644 5477
refl 5643
law 5646
subst 5645 5513 5455 5544 5647
spec 5559 5443 5565
subst 5642 5643 5463 5648 5649
subst 5642 5463 5437 5497 5650
+ 5435 5424
+ 5448 931
= 5653 5557
refl 5652
law 5655
subst 5654 5424 5443 5599 5656
+ 1 931
= 981 5658
refl 5425
law 5660
subst 5659 1029 5435 5631 5661
subst 5639 5652 5640 5657 5662
subst 5639 5640 5437 5651 5663
refl 5426
law 5665
subst 5638 5425 5437 5664 5666
subst 5430 5438 5428 5637 5667
+ 17 1616
* 951 519
* 1002 512
+ 5670 5671
+ 5672 975
+ 112 5673
+ 5674 1618
= 5669 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
* 364 17
+ 5683 797
+ 1035 5684
+ 1 5685
+ 1 1035
+ 5687 5684
+ 5 976
= 5689 1
* 5 512
* 17 364
* 127 690
+ 5449 5693
+ 5692 5694
+ 5691 5695
+ 1 5696
+ 5 975
+ 5698 923
= 1 5699
= 5699 1
+ 1 5694
+ 5691 5692
+ 5702 5703
* 364 949
+ 5693 5705
+ 5 5706
* 17 519
* 112 512
+ 5708 5709
+ 5707 5710
= 5711 1
+ 5694 5703
+ 1 5713
+ 5706 5710
+ 5 5715
= 5716 8
= 5715 1
+ 5692 5693
+ 5691 5719
+ 5449 5720
+ 5709 5705
+ 5708 5722
+ 5693 5723
= 5724 1
+ 5449 5719
+ 5691 5726
+ 5693 5722
+ 5708 5728
+ 5708 1
= 5729 5730
+ 5709 1
+ 5693 5732
+ 5693 1
+ 5709 5734
= 5733 5735
+ 5705 8
+ 5705 1
+ 5 5738
= 5737 5739
all 5740
spec 34 5449 1456
spec 5741 5692 5742
spec 5736 5693 5743
refl 5727
law 5745
subst 5731 5726 5695 5744 5746
+ 5693 5730
+ 5708 5734
= 5748 5749
spec 5741 5691 5742
spec 5750 5719 5751
subst 5725 5727 5696 5747 5752
+ 5693 5703
+ 5449 5754
+ 5705 5710
+ 5693 5756
= 5757 5734
= 5756 1
+ 5693 5692
+ 5691 5760
+ 5705 5709
+ 5708 5762
= 5763 5730
+ 1 5705
= 5738 5765
spec 15 5693 1456
spec 5766 5692 5767
refl 5761
law 5769
subst 5764 5760 5719 5768 5770
+ 5705 5730
+ 5708 5738
= 5772 5773
* 512 951
+ 5775 8
+ 5775 1
+ 5 5777
= 5776 5778
all 5779
spec 34 5693 1456
spec 5780 5691 5781
spec 5774 5692 5782
subst 5759 5761 5720 5771 5783
refl 5755
law 5785
subst 5758 5754 5720 5784 5786
+ 5706 1
+ 5693 5738
= 5788 5789
+ 5705 5
+ 5791 1
= 5792 5737
all 5793
spec 23 5449 1456
spec 5794 5693 5795
spec 5790 5703 5796
subst 5718 5755 5721 5787 5797
subst 5718 5721 5696 5753 5798
refl 5714
law 5800
subst 5717 5713 5696 5799 5801
+ 5707 1
+ 5 5788
= 5803 5804
spec 23 1 1456
spec 22 5694 5806
spec 5805 5703 5807
subst 5712 5714 5697 5802 5808
+ 5702 5684
+ 5707 923
= 5811 5803
= 923 1
+ 5692 5691
+ 1 5709
= 5732 5815
spec 15 5692 1456
spec 5816 5691 5817
+ 5692 797
+ 5709 922
= 5820 5732
spec 5592 5 5593
refl 5819
law 5823
subst 5821 797 5691 5822 5824
+ 1 922
= 923 5826
spec 5583 17 5584
refl 5684
law 5829
subst 5827 5683 5692 5828 5830
subst 5813 5819 5814 5825 5831
subst 5813 5814 5703 5818 5832
refl 5810
law 5834
subst 5812 5684 5703 5833 5835
+ 1 923
= 5699 5837
= 5698 8
= 975 1
+ 5693 5449
spec 5766 5449 5767
+ 5693 929
+ 5705 974
= 5844 5738
spec 5624 112 5625
refl 5843
law 5847
subst 5845 929 5449 5846 5848
+ 1 974
= 975 5850
spec 5615 127 5616
refl 1035
law 5853
subst 5851 974 5693 5852 5854
subst 5840 5843 5841 5849 5855
subst 5840 5841 5694 5842 5856
refl 5687
law 5858
subst 5839 1035 5694 5857 5859
refl 5688
law 5861
subst 5838 5687 5702 5860 5862
subst 5701 5810 5704 5836 5863
subst 5701 5704 5697 5809 5864
subst 5700 5688 5697 5865 5862
= 5689 8
= 976 1
+ 5694 5684
+ 5706 923
= 5870 5788
refl 5869
law 5872
subst 5871 5684 5703 5833 5873
= 976 5837
refl 5685
law 5876
subst 5875 1035 5694 5857 5877
subst 5868 5869 5713 5874 5878
subst 5868 5713 5696 5799 5879
refl 5686
law 5881
subst 5867 5685 5696 5880 5882
subst 5690 5697 5688 5866 5883
+ 1026 1029
+ 5885 1003
+ 1034 1035
+ 5887 1006
= 5886 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
+ 5412 980
+ 5896 1616
+ 5673 1618
= 5897 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
+ 17 5896
+ 5906 1616
+ 17 5673
+ 5908 1618
= 5907 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5905 5916
* 1076 690
+ 5918 5411
+ 5919 1034
* 1083 5
+ 5920 5921
* 1083 1
+ 112 5923
= 5922 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
+ 17 5920
+ 5932 5921
+ 741 5923
= 5933 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5931 5941
all 5942
* 1239 5
+ 127 5944
* 1239 1
+ 112 5946
= 5945 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
+ 739 5944
+ 741 5946
= 5955 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5954 5963
all 5964
all 5965
spec 753 949 1456
spec 5966 5685 5967
spec 5943 5425 5968
spec 5917 1 5969
+ 1002 690
+ 5971 1616
+ 4121 1618
= 5972 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
= 1636 1619
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
* 949 17
+ 978 5988
+ 5412 5989
+ 5990 1616
* 690 17
+ 973 5992
+ 5672 5993
+ 5994 1618
= 5991 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5987 6002
imp 5980 6003
+ 1076 949
+ 6005 5921
+ 1002 951
+ 6007 5923
= 6006 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
+ 1536 5921
+ 1751 5923
= 6016 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
* 949 112
* 951 17
+ 6025 6026
+ 5919 6027
+ 6028 5921
* 1002 690
* 1076 519
+ 6030 6031
* 951 112
+ 6033 5988
+ 6032 6034
+ 6035 5923
= 6029 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6024 6043
imp 6015 6044
all 6045
+ 1083 951
+ 6047 5944
+ 1076 1002
+ 6049 5946
= 6048 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
+ 1775 5944
+ 849 5946
= 6058 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
* 1083 949
* 1076 127
+ 6067 6068
* 1002 17
+ 6033 6070
+ 6069 6071
+ 6072 5944
* 1076 949
* 1083 127
+ 6074 6075
* 1002 112
+ 6077 6026
+ 6076 6078
+ 6079 5946
= 6073 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6066 6087
imp 6057 6088
all 6089
all 6090
+ 1239 1002
* 1059 5
+ 6092 6093
+ 1083 1076
* 1059 1
+ 6095 6096
= 6094 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
+ 847 6093
+ 849 6096
= 6105 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
* 1239 364
+ 6114 6075
* 1076 17
+ 6077 6116
+ 6115 6117
+ 6118 6093
* 1083 364
* 1239 127
+ 6120 6121
* 1076 112
+ 6123 6070
+ 6122 6124
+ 6125 6096
= 6119 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6113 6133
imp 6104 6134
all 6135
all 6136
all 6137
+ 1059 512
* 1065 5
+ 6139 6140
+ 1239 1083
* 1065 1
+ 6142 6143
= 6141 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
+ 847 6140
+ 849 6143
= 6152 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
* 1059 364
+ 6161 6121
* 1083 17
+ 921 6163
+ 6162 6164
+ 6165 6140
* 1059 127
+ 6114 6167
* 1083 112
+ 6169 930
+ 6168 6170
+ 6171 6143
= 6166 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6160 6179
imp 6151 6180
all 6181
all 6182
all 6183
all 6184
+ 1065 512
* 1064 5
+ 6186 6187
+ 1059 519
* 1064 1
+ 6189 6190
= 6188 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
+ 847 6187
+ 849 6190
= 6199 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
* 1065 364
+ 6208 6167
+ 6209 923
+ 6210 6187
* 1065 127
+ 6161 6212
+ 6213 931
+ 6214 6190
= 6211 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6207 6222
imp 6198 6223
all 6224
all 6225
all 6226
all 6227
all 6228
+ 1064 512
* 1058 5
+ 6230 6231
* 1058 1
+ 954 6233
= 6232 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
+ 847 6231
+ 849 6233
= 6242 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
* 1064 364
+ 6251 974
+ 6252 923
+ 6253 6231
* 1064 127
+ 978 6255
+ 6256 931
+ 6257 6233
= 6254 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6250 6265
imp 6241 6266
all 6267
all 6268
all 6269
all 6270
all 6271
all 6272
+ 950 1062
+ 954 1067
= 6274 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
+ 976 1062
+ 981 1067
= 6283 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 1382 6291
imp 6282 6292
all 6293
all 6294
all 6295
all 6296
all 6297
all 6298
all 6299
spec 999 949 1456
spec 6300 690 6301
spec 6273 519 6302
spec 6229 512 6303
spec 6185 364 6304
spec 6138 127 6305
spec 6091 112 6306
spec 6046 17 6307
spec 6004 5 6308
mp 1014 6309 1456
mp 1024 6310 1456
mp 5895 5970 6311
subst 5682 5686 5688 5884 6312
subst 5423 5426 5428 5668 6313
intro 6314
intro 6315
gen 6316
gen 6317
gen 6318
gen 6319
gen 6320
gen 6321
gen 6322
gen 6323
gen 6324
gen 6325
mp 1057 5410 6326
intro 6327
+ 924 952
+ 932 955
= 6329 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
+ 975 928
+ 6338 952
+ 980 920
+ 6340 955
= 6339 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
* 519 512
+ 6349 978
+ 1026 6350
+ 6351 1003
* 690 512
+ 6353 918
+ 1034 6354
+ 6355 1006
= 6352 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
+ 6354 17
+ 6364 1003
+ 6350 1035
+ 6366 1006
= 6365 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
+ 1026 17
+ 6375 1003
= 6376 5888
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6374 6383
imp 6363 6384
+ 894 730
* 690 519
+ 6387 1032
+ 5412 6388
+ 6389 1616
* 949 519
+ 6391 6353
+ 5672 6392
+ 6393 1618
= 6390 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
+ 6392 17
+ 6402 1616
+ 6388 112
+ 6404 1618
= 6403 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
+ 5412 17
+ 6413 1616
+ 5672 112
+ 6415 1618
= 6414 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6412 6423
imp 6401 6424
all 6425
+ 728 896
+ 5919 127
+ 6428 5921
* 951 690
+ 6430 6391
+ 6032 6431
+ 6432 5923
= 6429 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
+ 6431 17
+ 6441 5921
+ 849 5923
= 6442 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
+ 5919 17
+ 6451 5921
+ 6032 112
+ 6453 5923
= 6452 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6450 6461
imp 6440 6462
all 6463
all 6464
* 127 112
+ 6466 5683
+ 6067 5918
+ 6468 127
+ 6469 5944
* 1083 690
+ 6074 6471
+ 6472 364
+ 6473 5946
= 6470 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
+ 847 5944
= 6482 6059
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
+ 6468 17
+ 6490 5944
+ 6472 112
+ 6492 5946
= 6491 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6489 6500
imp 6481 6501
all 6502
all 6503
all 6504
* 364 112
+ 6506 146
* 1239 951
+ 6508 6067
+ 6509 127
+ 6510 6093
+ 837 6096
= 6511 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
+ 6509 17
+ 6520 6093
+ 860 6096
= 6521 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6113 6529
imp 6519 6530
all 6531
all 6532
all 6533
all 6534
+ 834 6140
+ 837 6143
= 6536 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
+ 858 6140
+ 860 6143
= 6545 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6160 6553
imp 6544 6554
all 6555
all 6556
all 6557
all 6558
all 6559
spec 876 690 1456
spec 6560 931 6561
spec 6535 923 6562
spec 6505 6507 6563
spec 6465 6467 6564
spec 6426 6427 6565
spec 6385 6386 6566
+ 17 1006
= 6352 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
* 112 364
+ 6576 878
+ 5710 6577
+ 923 6507
* 127 512
+ 6580 6576
+ 5435 6581
= 6582 1
+ 6576 5709
+ 5708 6584
+ 878 6585
+ 919 6506
+ 1029 6587
= 1 6588
= 6588 1
+ 878 6576
+ 5710 6591
+ 6576 6580
+ 5435 6593
= 6594 1
+ 878 6584
+ 5708 6596
+ 6576 1
+ 5433 6598
+ 5433 1
+ 6576 6600
= 6599 6601
all 5503
spec 34 5708 1456
spec 6603 878 6604
spec 6602 6584 6605
+ 5709 6591
+ 5708 6607
+ 5434 6593
+ 5433 6609
= 6610 6600
= 6609 1
+ 5709 6576
+ 878 6613
+ 5434 6580
+ 6576 6615
= 6616 6598
+ 5434 1
+ 1 5434
= 6618 6619
spec 15 5709 1456
spec 6620 6576 6621
refl 6614
law 6623
subst 6617 6613 6584 6622 6624
+ 5434 6598
+ 6576 6618
= 6626 6627
all 5550
spec 34 5709 1456
spec 6629 878 6630
spec 6628 6576 6631
subst 6612 6614 6596 6625 6632
refl 6608
law 6634
subst 6611 6607 6596 6633 6635
+ 5435 1
+ 5433 6618
= 6637 6638
+ 5446 5
+ 6640 1
= 6641 5501
all 6642
spec 23 5708 1456
spec 6643 5709 6644
spec 6639 6591 6645
subst 6595 6608 6597 6636 6646
subst 6595 6597 6586 6606 6647
+ 5710 6507
+ 5435 6587
= 6650 6637
= 6587 1
+ 6580 1
+ 1 6580
= 6653 6654
spec 15 6576 1456
spec 6655 878 6656
+ 6576 146
+ 6580 6506
= 6659 6653
* 1 364
= 730 6661
spec 66 127 1456
spec 6662 17 6663
refl 6658
law 6665
subst 6660 146 878 6664 6666
+ 1 6506
= 6587 6668
spec 5583 112 5584
refl 6507
law 6671
subst 6669 6506 6576 6670 6672
subst 6652 6658 6577 6667 6673
subst 6652 6577 6591 6657 6674
refl 6649
law 6676
subst 6651 6507 6591 6675 6677
+ 1 6587
= 6588 6679
= 1029 1
+ 5709 5708
spec 6620 5708 6621
= 5611 6618
spec 5624 17 5625
refl 5820
law 6686
subst 6684 922 5708 6685 6687
+ 1 1028
= 1029 6689
spec 5592 112 5593
refl 923
law 6692
subst 6690 921 5709 6691 6693
subst 6681 5820 6682 6688 6694
subst 6681 6682 5710 6683 6695
refl 6579
law 6697
subst 6680 923 5710 6696 6698
subst 6590 6649 6592 6678 6699
subst 6590 6592 6586 6648 6700
subst 6589 6579 6586 6701 6698
= 6582 6637
refl 6578
law 6704
subst 6703 6577 6591 6657 6705
subst 6583 6592 6586 6648 6706
subst 6583 6586 6579 6702 6707
+ 17 1003
+ 5480 5535
* 512 690
* 364 519
+ 6711 6712
+ 6710 6713
+ 6714 1006
= 6709 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
+ 5449 5432
* 112 127
+ 5692 6724
+ 6723 6725
+ 931 6467
* 127 364
+ 5709 6728
+ 5841 6729
= 6730 1
+ 6724 5449
+ 5432 6732
+ 5692 6733
* 364 127
+ 6735 921
+ 1035 6736
= 1 6737
= 6737 1
+ 5450 6725
+ 5694 6729
= 6741 1
+ 5692 6732
+ 5432 6743
+ 5449 5732
+ 5709 5475
= 6745 6746
+ 5693 8
+ 5 5734
= 6748 6749
all 6750
spec 34 5432 1456
spec 6751 5692 6752
spec 6747 6732 6753
+ 5449 6725
+ 5432 6755
+ 5693 6729
+ 5449 6757
= 6758 5475
= 6757 1
+ 5449 6724
+ 5692 6761
+ 5693 6728
+ 5709 6763
= 6764 5732
+ 1 5693
= 5734 6766
spec 15 5449 1456
spec 6767 6724 6768
refl 6762
law 6770
subst 6765 6761 6732 6769 6771
spec 5736 6724 5743
subst 6760 6762 6743 6772 6773
refl 6756
law 6775
subst 6759 6755 6743 6774 6776
+ 5694 1
+ 5449 5734
= 6778 6779
+ 5693 5
+ 6781 1
= 6782 6748
all 6783
spec 23 5432 1456
spec 6784 5449 6785
spec 6780 6725 6786
subst 6742 6756 6744 6777 6787
subst 6742 6744 6734 6754 6788
+ 5450 6467
+ 5694 6736
= 6791 6778
= 6736 1
+ 6724 5692
+ 6728 1
+ 1 6728
= 6795 6796
spec 15 6724 1456
spec 6797 5692 6798
+ 6724 5683
+ 6728 921
= 6801 6795
refl 6800
law 6803
subst 6802 5683 5692 5828 6804
+ 1 921
= 6736 6806
spec 6662 112 6663
refl 6467
law 6809
subst 6807 6466 6724 6808 6810
subst 6793 6800 6794 6805 6811
subst 6793 6794 6725 6799 6812
refl 6790
law 6814
subst 6792 6467 6725 6813 6815
+ 1 6736
= 6737 6817
= 1035 1
spec 6767 5432 6768
= 5843 5734
refl 5580
law 6822
subst 6821 930 5432 5594 6823
+ 1 929
= 1035 6825
refl 931
law 6827
subst 6826 929 5449 5846 6828
subst 6819 5580 6723 6824 6829
subst 6819 6723 5450 6820 6830
refl 6727
law 6832
subst 6818 931 5450 6831 6833
subst 6739 6790 6740 6816 6834
subst 6739 6740 6734 6789 6835
subst 6738 6727 6734 6836 6833
+ 1 6729
= 6730 6838
refl 6726
law 6840
subst 6839 6723 5450 6820 6841
subst 6731 6740 6734 6789 6842
subst 6731 6734 6727 6837 6843
= 1801 1007
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
+ 5775 5705
+ 5447 930
+ 6852 6853
+ 6854 1003
+ 6711 5683
+ 6710 6856
+ 6857 1006
= 6855 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6851 6865
+ 1002 17
+ 6867 1616
+ 4788 1618
= 6868 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
* 519 1002
+ 6877 5775
+ 6878 923
+ 6879 1616
* 512 1002
* 519 951
+ 6881 6882
+ 6883 931
+ 6884 1618
= 6880 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6876 6892
all 6893
+ 1076 17
+ 6895 5921
= 6896 6443
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
* 690 1076
+ 6904 927
+ 929 5992
+ 6905 6906
+ 6907 5921
* 519 1076
+ 6909 974
+ 1028 922
+ 6910 6911
+ 6912 5923
= 6908 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6903 6920
all 6921
all 6922
+ 1028 5988
+ 975 6924
+ 6925 5944
+ 6025 5992
+ 980 6927
+ 6928 5946
= 6926 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6489 6936
all 6937
all 6938
all 6939
+ 1033 919
+ 921 6026
+ 6941 6942
+ 6943 6093
* 951 127
+ 926 6945
+ 6033 930
+ 6946 6947
+ 6948 6096
= 6944 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6113 6956
all 6957
all 6958
all 6959
all 6960
+ 924 6140
+ 932 6143
= 6962 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6160 6970
all 6971
all 6972
all 6973
all 6974
all 6975
spec 947 690 1456
spec 6976 112 6977
spec 6961 17 6978
spec 6940 519 6979
spec 6923 512 6980
spec 6894 364 6981
spec 6866 127 6982
mp 963 6983 1456
subst 6722 6726 6727 6844 6984
subst 6575 6578 6579 6708 6985
mp 6348 6567 6986
+ 1488 1003
= 6988 1017
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
+ 927 5992
+ 6354 6996
+ 6997 1003
+ 974 922
+ 6350 6999
+ 7000 1006
= 6998 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 6995 7008
+ 6392 6924
+ 7010 1616
+ 6388 6927
+ 7012 1618
= 7011 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 1644 7020
all 7021
= 6016 6443
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
+ 6430 979
+ 7030 6027
+ 7031 5921
* 949 690
+ 7033 6945
+ 7034 6034
+ 7035 5923
= 7032 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7029 7043
all 7044
all 7045
* 1002 364
+ 7047 6945
+ 7048 6071
+ 7049 5944
* 1002 127
+ 1033 7051
+ 7052 6078
+ 7053 5946
= 7050 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 6489 7061
all 7062
all 7063
all 7064
* 1076 364
+ 7066 919
+ 921 6116
+ 7067 7068
+ 7069 6093
+ 926 6068
+ 6123 930
+ 7071 7072
+ 7073 6096
= 7070 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 6113 7081
all 7082
all 7083
all 7084
all 7085
spec 6976 364 6977
spec 7086 127 7087
spec 7065 112 7088
spec 7046 17 7089
spec 7022 5 7090
spec 7009 1 7091
mp 972 7092 1456
mp 6337 6987 7093
intro 7094
intro 7095
gen 7096
gen 7097
gen 7098
gen 7099
gen 7100
gen 7101
gen 7102
gen 7103
gen 7104
mp 1000 6328 7105
intro 7106
+ 6354 1029
+ 7108 1524
+ 17 1527
= 7109 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
* 364 18
* 127 113
+ 7118 7119
+ 6467 6427
* 512 756
+ 127 5
* 364 7123
+ 7122 7124
= 7125 1
* 1 127
+ 5431 6725
+ 7127 7128
+ 6736 5424
= 1 7130
= 7130 1
+ 7127 5431
+ 6725 7133
+ 6729 5443
= 7135 1
+ 5431 6724
+ 7127 7137
+ 5692 7138
+ 5432 6728
+ 5431 7140
+ 5709 7141
= 7142 1
+ 5692 7137
+ 7127 7144
+ 5709 7140
+ 5431 7146
+ 5431 1
= 7147 7148
+ 5709 5473
+ 5432 5732
= 7150 7151
+ 5434 8
+ 5 6618
= 7153 7154
all 7155
spec 34 5692 1456
spec 7156 5431 7157
spec 7152 6724 7158
refl 7145
law 7160
subst 7149 7144 7128 7159 7161
+ 5709 7148
+ 5431 5732
= 7163 7164
spec 7156 7127 7157
spec 7165 7137 7166
subst 7143 7145 7129 7162 7167
+ 6724 7133
+ 5692 7169
+ 6728 5443
+ 5709 7171
= 7172 5732
= 7171 1
+ 6724 5431
+ 7127 7175
+ 6728 5432
+ 5431 7177
= 7178 7148
spec 6797 5431 6798
refl 7176
law 7181
subst 7179 7175 7137 7180 7182
+ 6728 7148
+ 5431 6795
= 7184 7185
* 364 512
+ 7187 8
+ 7187 1
+ 5 7189
= 7188 7190
all 7191
spec 34 6724 1456
spec 7192 7127 7193
spec 7186 5431 7194
subst 7174 7176 7138 7183 7195
refl 7170
law 7197
subst 7173 7169 7138 7196 7198
+ 6729 1
+ 5709 6795
= 7200 7201
+ 5434 5
+ 7203 1
= 7204 7153
all 7205
spec 23 5692 1456
spec 7206 6724 7207
spec 7202 7133 7208
subst 7136 7170 7139 7199 7209
subst 7136 7139 7129 7168 7210
+ 6725 6427
+ 6729 5424
= 7213 7200
= 5424 1
+ 5431 7127
+ 1 5432
= 5473 7217
spec 15 5431 1456
spec 7218 7127 7219
+ 5431 896
= 5579 5473
spec 6662 1 6663
refl 7221
law 7224
subst 7222 896 7127 7223 7225
+ 1 728
= 5424 7227
refl 6427
law 7229
subst 7228 728 5431 5585 7230
subst 7215 7221 7216 7226 7231
subst 7215 7216 7133 7220 7232
refl 7212
law 7234
subst 7214 6427 7133 7233 7235
= 7130 5427
refl 7121
law 7238
subst 7237 6467 6725 6813 7239
subst 7132 7212 7134 7236 7240
subst 7132 7134 7129 7211 7241
subst 7131 7121 7129 7242 7239
+ 5431 5692
+ 7127 6724
+ 7244 7245
+ 5432 5709
+ 5431 6728
+ 7247 7248
= 7249 1
+ 7127 6725
+ 5431 7251
+ 5432 7148
+ 5431 5473
= 7253 7254
+ 5449 8
+ 5 5475
= 7256 7257
all 7258
spec 34 5431 1456
spec 7259 7127 7260
spec 7255 6725 7261
+ 5692 7245
+ 5431 7263
+ 5709 7248
+ 5432 7265
= 7266 5473
spec 7165 6724 7166
refl 7264
law 7269
subst 7267 7263 7251 7268 7270
+ 7247 1
= 7272 7151
+ 5449 5
+ 7274 1
= 7275 7256
all 7276
spec 23 5431 1456
spec 7277 5692 7278
spec 7273 7245 7279
subst 7250 7264 7252 7271 7280
subst 7250 7252 7129 7262 7281
+ 7244 7119
+ 7247 7124
= 7284 7272
= 7124 1
* 127 1667
+ 5 127
* 364 7288
= 7289 1
+ 896 6466
+ 728 6735
= 7292 1
+ 7127 6466
+ 5431 6735
= 7295 7148
refl 7294
law 7297
subst 7296 6466 6724 6808 7298
+ 1 6735
= 7292 7300
refl 7291
law 7302
subst 7301 896 7127 7223 7303
subst 7293 7294 7245 7299 7304
* 364 8
+ 728 730
= 7306 7307
* 512 8
+ 797 799
= 7309 7310
all 7311
spec 74 127 1456
spec 7312 1 7313
spec 7308 112 7314
subst 7290 7291 7245 7305 7315
= 7124 730
refl 7119
law 7318
subst 7317 113 1667 1671 7319
subst 7286 7287 7245 7316 7320
refl 7283
law 7322
subst 7285 7119 7245 7321 7323
+ 1 7124
= 7125 7325
= 7122 1
* 364 1681
* 512 741
= 7329 1
+ 728 5683
+ 930 921
= 7332 1
+ 5431 5683
+ 5432 921
= 7335 5473
refl 7334
law 7337
subst 7336 5683 5692 5828 7338
= 7332 6806
refl 7331
law 7341
subst 7340 728 5431 5585 7342
subst 7333 7334 7244 7339 7343
* 512 25
+ 930 799
= 7345 7346
* 519 8
+ 1476 1479
= 7348 7349
all 7350
spec 74 364 1456
spec 7351 5 7352
spec 7347 17 7353
subst 7330 7331 7244 7344 7354
= 7122 799
refl 7118
law 7357
subst 7356 18 1681 1684 7358
subst 7327 7328 7244 7355 7359
refl 7120
law 7361
subst 7326 7118 7244 7360 7362
subst 7126 7283 7246 7324 7363
subst 7126 7246 7129 7282 7364
subst 7126 7129 7121 7243 7365
+ 17 1524
* 690 1016
* 519 860
+ 7368 7369
+ 7370 1527
= 7367 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
* 364 113
* 127 18
+ 7379 7380
+ 6507 6386
* 512 7123
* 364 756
+ 7383 7384
= 7385 1
* 5 127
+ 7387 6591
+ 6661 7388
+ 6587 5684
= 1 7390
= 7390 1
+ 6661 7387
+ 6591 7393
+ 6593 5703
= 7395 1
+ 7387 6576
+ 6661 7397
+ 878 7398
+ 5692 6580
+ 5691 7400
+ 6576 7401
= 7402 1
+ 878 7397
+ 6661 7404
+ 6576 7400
+ 5691 7406
+ 5691 1
= 7407 7408
+ 5692 1
+ 6576 7410
+ 5692 6598
= 7411 7412
+ 6580 8
+ 5 6653
= 7414 7415
all 7416
spec 34 878 1456
spec 7417 7387 7418
spec 7413 6576 7419
refl 7405
law 7421
subst 7409 7404 7388 7420 7422
+ 6576 7408
+ 5691 6598
= 7424 7425
spec 7417 6661 7418
spec 7426 7397 7427
subst 7403 7405 7389 7423 7428
+ 6576 7393
+ 878 7430
+ 6580 5703
+ 6576 7432
= 7433 6598
= 7432 1
+ 6576 7387
+ 6661 7436
+ 6580 5692
+ 5691 7438
= 7439 7408
spec 6655 7387 6656
refl 7437
law 7442
subst 7440 7436 7397 7441 7443
+ 6580 7408
+ 5691 6653
= 7445 7446
+ 6712 8
+ 6712 1
+ 5 7449
= 7448 7450
all 7451
spec 34 6576 1456
spec 7452 6661 7453
spec 7447 7387 7454
subst 7435 7437 7398 7444 7455
refl 7431
law 7457
subst 7434 7430 7398 7456 7458
+ 6593 1
+ 6576 6653
= 7460 7461
+ 6580 5
+ 7463 1
= 7464 7414
all 7465
spec 23 878 1456
spec 7466 6576 7467
spec 7462 7393 7468
subst 7396 7431 7399 7459 7469
subst 7396 7399 7389 7429 7470
+ 6591 6386
+ 6593 5684
= 7473 7460
= 5684 1
+ 7387 6661
+ 1 5692
= 7410 7477
spec 15 7387 1456
spec 7478 6661 7479
+ 7387 730
= 5819 7410
spec 5583 1 5584
refl 7481
law 7484
subst 7482 730 6661 7483 7485
+ 1 797
= 5684 7487
spec 6662 5 6663
refl 6386
law 7490
subst 7488 894 7387 7489 7491
subst 7475 7481 7476 7486 7492
subst 7475 7476 7393 7480 7493
refl 7472
law 7495
subst 7474 6386 7393 7494 7496
+ 1 5684
= 7390 7498
refl 7382
law 7500
subst 7499 6507 6591 6675 7501
subst 7392 7472 7394 7497 7502
subst 7392 7394 7389 7471 7503
subst 7391 7382 7389 7504 7501
+ 6661 6576
+ 7387 878
+ 7506 7507
+ 5691 6580
+ 5692 6576
+ 7509 7510
= 7511 1
+ 6576 7507
+ 6661 7513
+ 6580 7510
+ 5691 7515
= 7516 7408
= 7515 1
+ 7387 6577
+ 5692 6581
= 7520 7410
refl 7519
law 7522
subst 7521 6577 6591 6657 7523
+ 6580 7410
+ 5692 6653
= 7525 7526
spec 7452 7387 7453
spec 7527 878 7528
subst 7518 7519 7388 7524 7529
refl 7514
law 7531
subst 7517 7513 7388 7530 7532
+ 7509 1
= 7534 7446
+ 5708 5
+ 7536 1
+ 5708 8
= 7537 7538
all 7539
spec 23 6661 1456
spec 7540 6576 7541
spec 7535 7507 7542
subst 7512 7514 7389 7533 7543
+ 7506 7380
+ 7509 7384
= 7546 7534
= 7384 1
* 127 1681
* 364 741
= 7550 1
+ 894 146
+ 5683 6506
= 7553 1
+ 7387 146
+ 5692 6506
= 7556 7410
refl 7555
law 7558
subst 7557 146 878 6664 7559
= 7553 6668
refl 7552
law 7562
subst 7561 894 7387 7489 7563
subst 7554 7555 7507 7560 7564
* 364 25
+ 5683 730
= 7566 7567
spec 7312 5 7313
spec 7568 17 7569
subst 7551 7552 7507 7565 7570
= 7384 730
refl 7380
law 7573
subst 7572 18 1681 1684 7574
subst 7548 7549 7507 7571 7575
refl 7545
law 7577
subst 7547 7380 7507 7576 7578
+ 1 7384
= 7385 7580
= 7383 1
* 364 1667
* 512 7288
= 7584 1
+ 730 6506
+ 797 919
= 7587 1
+ 6661 6506
+ 5691 919
= 7590 7408
refl 7589
law 7592
subst 7591 6506 6576 6670 7593
+ 1 919
= 7587 7595
refl 7586
law 7597
subst 7596 730 6661 7483 7598
subst 7588 7589 7506 7594 7599
spec 7351 1 7352
spec 7311 112 7601
subst 7585 7586 7506 7600 7602
= 7383 799
refl 7379
law 7605
subst 7604 113 1667 1671 7606
subst 7582 7583 7506 7603 7607
refl 7381
law 7609
subst 7581 7379 7506 7608 7610
subst 7386 7545 7508 7579 7611
subst 7386 7508 7389 7544 7612
subst 7386 7389 7382 7505 7613
* 512 849
+ 7615 835
* 512 847
+ 7617 838
= 7616 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
* 519 847
+ 7626 835
* 519 849
+ 7628 838
= 7627 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
* 690 860
+ 7637 1524
+ 7368 1527
= 7638 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
* 519 1016
+ 7647 1524
= 7648 7110
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
+ 7637 7647
+ 7656 1524
+ 7368 17
+ 7658 1527
= 7657 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7655 7666
imp 7646 7667
* 949 834
+ 7669 952
* 949 837
+ 7671 955
= 7670 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
+ 112 952
+ 17 955
= 7680 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
+ 7669 112
+ 7689 952
+ 7671 17
+ 7691 955
= 7690 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7688 7699
imp 7679 7700
all 7701
* 951 1766
+ 7703 1003
+ 127 1006
= 7704 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
+ 112 1003
= 7713 6568
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
+ 7703 112
+ 7721 1003
+ 133 1006
= 7722 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7720 7730
imp 7712 7731
all 7732
all 7733
+ 364 1616
+ 127 1618
= 7735 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
+ 112 1616
= 7744 5416
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
+ 817 1616
+ 133 1618
= 7752 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7751 7760
imp 7743 7761
all 7762
all 7763
all 7764
spec 832 512 1456
spec 7765 7379 7766
spec 7734 7118 7767
spec 7702 7380 7768
spec 7668 7119 7769
+ 860 1524
+ 1016 1527
= 7771 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
* 17 860
+ 7780 1524
* 17 1016
+ 7782 1527
= 7781 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7779 7790
+ 112 955
= 1559 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
* 17 834
+ 7800 952
+ 880 955
= 7801 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7799 7809
all 7810
+ 127 1003
+ 112 1006
= 7812 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
+ 878 1003
+ 880 1006
= 7821 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7820 7829
all 7830
all 7831
spec 892 512 1456
spec 7832 113 7833
spec 7811 18 7834
spec 7791 364 7835
mp 857 7836 1456
mp 7636 7770 7837
+ 849 835
+ 847 838
= 7839 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
+ 1016 1524
+ 860 1527
= 7848 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
+ 7782 1524
+ 7780 1527
= 7857 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7856 7865
+ 837 952
= 7867 7792
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
* 17 837
+ 7875 952
= 7876 7802
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7874 7883
all 7884
spec 7832 18 7833
spec 7885 113 7886
spec 7866 127 7887
= 7771 7110
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
= 7367 7849
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7895 7902
+ 17 952
= 7904 7792
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7688 7911
all 7912
spec 916 512 1456
spec 7913 113 7914
spec 7903 18 7915
mp 857 7916 1456
mp 7847 7888 7917
mp 7625 7838 7918
subst 7378 7381 7382 7614 7919
subst 7117 7120 7121 7366 7920
intro 7921
gen 7922
gen 7923
gen 7924
gen 7925
gen 7926
gen 7927
gen 7928
mp 948 7107 7929
intro 7930
+ 127 730
= 770 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
+ 127 797
+ 364 799
= 7940 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
spec 7946 1 1456
= 897 895
spec 7934 5 1456
+ 127 5683
= 1 7952
refl 895
law 7954
subst 7953 895 897 1456 7955
mp 7950 7951 7956
intro 7957
mp 7936 7949 7958
intro 7959
mp 7948 1456 7960
intro 7961
gen 7962
mp 900 1456 7963
intro 7964
dne 7965
mp 7939 1456 7966
intro 7967
gen 7968
mp 903 1456 7969
intro 7970
dne 7971
intro 7972
gen 7973
gen 7974
gen 7975
mp 917 7931 7976
intro 7977
+ 6576 797
+ 6724 799
= 7979 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
+ 6580 1476
+ 6728 1479
= 7988 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
* 512 348
+ 6576 7997
= 7998 7980
imp 7999 89
all 8000
imp 8001 89
spec 7994 69 1456
* 364 69
+ 878 8004
* 364 70
+ 880 8006
= 8005 8007
spec 8000 70 1456
= 7998 1
* 17 729
+ 364 930
* 112 8012
= 8013 1
* 17 731
* 112 7940
= 8016 1
* 1 5692
+ 8018 880
* 512 148
+ 6724 8020
= 1 8021
= 8021 1
+ 880 8018
+ 6724 1
+ 1 6724
= 8025 8026
spec 15 880 1456
spec 8027 8018 8028
= 8021 8025
= 8020 1
* 1 17
* 364 8032
* 5 112
* 512 8034
= 8035 1
* 1 5683
* 5 921
= 8038 59
refl 8037
law 8040
subst 8039 5683 5692 5828 8041
* 6661 17
* 5691 1
* 5 799
= 8044 8045
spec 86 1 1456
spec 85 364 8047
spec 8046 17 8048
* 730 17
* 797 112
* 1 112
= 8051 8052
refl 8050
law 8054
subst 8053 730 6661 7483 8055
= 1 8051
* 797 1
* 512 59
= 8058 8059
* 1476 1
* 519 59
= 8061 8062
all 8063
spec 86 364 1456
spec 8064 1 8065
spec 8060 17 8066
subst 8057 8050 8033 8067 8055
subst 8036 8050 8043 8056 8068
subst 8036 8043 8037 8049 8069
subst 8036 8037 8018 8042 8070
= 8020 799
= 238 8052
spec 66 17 1456
spec 8073 1 8074
refl 8006
law 8076
subst 8072 70 8032 8075 8077
subst 8031 8033 8018 8071 8078
refl 8007
law 8080
subst 8030 8006 8018 8079 8081
subst 8023 8024 8019 8029 8082
subst 8022 8007 8019 8083 8081
+ 6661 112
* 17 8085
+ 5691 127
* 112 8087
= 8088 1
* 17 6661
+ 8090 880
* 112 5691
+ 8092 6724
= 8093 8026
= 8092 1
* 8032 364
* 8034 1
* 5 238
= 8097 8098
spec 85 17 8047
spec 8099 364 8100
* 70 364
* 148 512
= 8103 5582
refl 8102
law 8105
subst 8104 70 8032 8075 8106
= 1 8103
* 148 1
* 112 59
= 8109 8110
* 894 1
* 127 59
= 8112 8113
all 8114
spec 86 17 1456
spec 8115 1 8116
spec 8111 364 8117
subst 8108 8102 8090 8118 8106
subst 8095 8102 8096 8107 8119
subst 8095 8096 8018 8101 8120
refl 8091
law 8122
subst 8094 8090 8018 8121 8123
* 112 7408
+ 8092 238
= 8125 8126
* 127 8
+ 894 896
= 8128 8129
all 8130
spec 74 17 1456
spec 8131 6661 8132
spec 8127 112 8133
subst 8089 8091 8019 8124 8134
= 8016 238
= 7940 1
+ 112 6661
spec 1669 6661 1670
= 7940 128
refl 731
law 8141
subst 8140 730 6661 7483 8142
subst 8137 8138 8085 8139 8143
refl 8015
law 8145
subst 8136 731 8085 8144 8146
subst 8017 8086 8019 8135 8147
subst 8017 8019 8007 8084 8148
= 8013 238
refl 8011
law 8151
subst 8150 729 731 1456 8152
subst 8014 8015 8007 8149 8153
* 5 5692
+ 8155 878
= 1 8013
+ 5431 127
* 17 8158
+ 5432 364
* 112 8160
= 8161 1
* 17 5431
+ 8163 878
* 112 5432
+ 8165 6576
+ 1 6576
= 8166 8167
= 8165 1
* 5 17
* 8170 364
* 880 1
* 17 238
= 8172 8173
all 8111
spec 86 5 1456
spec 8175 17 8176
spec 8174 364 8177
* 69 364
* 348 512
= 8180 5582
spec 8073 5 8074
refl 8179
law 8183
subst 8181 69 8170 8182 8184
= 1 8180
* 348 1
* 112 70
= 8187 8188
spec 8115 5 8116
spec 8189 364 8190
subst 8186 8179 8163 8191 8184
subst 8169 8179 8171 8185 8192
subst 8169 8171 8155 8178 8193
refl 8164
law 8195
subst 8168 8163 8155 8194 8196
* 112 5473
+ 8165 238
= 8198 8199
spec 8131 5431 8132
spec 8200 127 8201
subst 8162 8164 8156 8197 8202
= 8012 1
+ 127 5431
+ 1 364
= 2171 8206
spec 15 127 1456
spec 8207 5431 8208
= 8012 2171
refl 729
law 8211
subst 8210 728 5431 5585 8212
subst 8204 8205 8158 8209 8213
subst 8150 729 8158 8214 8152
subst 8014 8159 8156 8203 8215
subst 8157 8011 8156 8216 8152
+ 878 8155
= 6598 8167
spec 15 878 1456
spec 8219 8155 8220
= 7998 6598
= 7997 1
* 364 8170
* 512 880
= 8225 1
* 5 5683
* 17 921
= 8228 70
refl 8227
law 8230
subst 8229 5683 5692 5828 8231
* 5431 17
* 5432 1
* 17 799
= 8234 8235
spec 8175 364 8176
spec 8236 17 8237
* 728 17
* 930 112
= 8240 8052
refl 8239
law 8242
subst 8241 728 5431 5585 8243
= 1 8240
* 930 1
* 512 70
= 8246 8247
spec 8064 5 8065
spec 8248 17 8249
subst 8245 8239 8224 8250 8243
subst 8226 8239 8233 8244 8251
subst 8226 8233 8227 8238 8252
subst 8226 8227 8155 8232 8253
= 7997 799
refl 8004
law 8256
subst 8255 69 8170 8182 8257
subst 8223 8224 8155 8254 8258
refl 8005
law 8260
subst 8222 8004 8155 8259 8261
subst 8010 8218 8156 8221 8262
subst 8010 8156 8011 8217 8263
subst 8010 8011 8007 8154 8264
mp 8008 8009 8265
intro 8266
mp 8002 8003 8267
intro 8268
mp 7996 1456 8269
intro 8270
gen 8271
mp 734 1456 8272
intro 8273
dne 8274
mp 7987 1456 8275
intro 8276
gen 8277
mp 737 1456 8278
intro 8279
dne 8280
intro 8281
gen 8282
gen 8283
gen 8284
gen 8285
mp 893 7978 8286
intro 8287
+ 858 1016
+ 8289 835
+ 860 1016
+ 8291 838
= 8290 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
+ 1777 17
+ 8300 1524
+ 834 17
+ 8302 1527
= 8301 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
+ 1777 1524
+ 834 1527
= 8311 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8310 8319
+ 1764 17
+ 8321 952
+ 756 955
= 8322 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
= 1765 7792
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8330 8337
all 8338
+ 133 1003
+ 756 1006
= 8340 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 7820
all 8349
all 8350
spec 768 512 1456
spec 8351 2171 8352
spec 8339 7123 8353
spec 8320 756 8354
+ 1777 837
+ 8356 1524
= 8357 7110
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
+ 849 18
+ 7123 756
+ 1016 756
= 8367 1
+ 17 1464
+ 5 8369
+ 847 849
= 1 8371
= 8371 1
+ 7288 741
+ 1466 1464
= 8375 1
+ 127 741
+ 5 8377
+ 364 1464
+ 17 8379
= 8380 25
= 8379 1
+ 17 849
+ 112 1016
= 8384 113
spec 8207 112 8208
refl 8383
law 8387
subst 8385 849 1464 8386 8388
+ 364 113
+ 112 2171
= 8390 8391
+ 512 8
+ 512 1
+ 5 8394
= 8393 8395
all 8396
spec 34 127 1456
spec 8397 17 8398
spec 8392 112 8399
subst 8382 8383 8369 8389 8400
refl 8378
law 8402
subst 8381 8377 8369 8401 8403
+ 1466 1
+ 17 2171
= 8405 8406
+ 112 8
= 159 8408
all 8409
spec 23 5 1456
spec 8410 127 8411
spec 8407 741 8412
subst 8376 8378 8370 8404 8413
+ 7288 756
+ 1466 849
= 8416 8405
spec 1669 17 1670
refl 8415
law 8419
subst 8417 756 741 8418 8420
+ 1 849
= 8371 8422
spec 8207 5 8208
refl 8366
law 8425
subst 8423 7123 7288 8424 8426
subst 8373 8415 8374 8421 8427
subst 8373 8374 8370 8414 8428
subst 8372 8366 8370 8429 8426
+ 1464 1681
+ 1475 741
= 8432 1
+ 5 739
+ 112 8434
+ 112 364
+ 17 8436
+ 127 8437
= 8438 1
+ 112 739
+ 5 8440
+ 127 8436
+ 17 8442
= 8443 25
+ 127 113
+ 112 128
= 8445 8446
+ 364 8
+ 5 2171
= 8448 8449
all 8450
spec 34 112 1456
spec 8451 17 8452
spec 8447 127 8453
refl 8441
law 8455
subst 8444 8440 8369 8454 8456
+ 127 25
+ 17 128
= 8458 8459
spec 8451 5 8452
spec 8460 739 8461
subst 8439 8441 8370 8457 8462
+ 127 1681
+ 112 8464
+ 364 741
+ 127 8466
= 8467 128
= 8466 1
+ 5 133
+ 17 817
= 8471 25
spec 8207 17 8208
refl 8470
law 8474
subst 8472 133 739 8473 8475
+ 364 25
= 8477 8406
spec 8397 5 8398
spec 8478 17 8479
subst 8469 8470 8434 8476 8480
refl 8465
law 8482
subst 8468 8464 8434 8481 8483
+ 1475 1
+ 127 2171
= 8485 8486
+ 475 1
= 8488 8448
all 8489
spec 23 112 1456
spec 8490 127 8491
spec 8487 1681 8492
subst 8433 8465 8435 8484 8493
subst 8433 8435 8370 8463 8494
+ 1464 18
+ 1475 756
= 8497 8485
refl 8496
law 8499
subst 8498 18 1681 1684 8500
+ 1 756
= 8367 8502
refl 8365
law 8504
subst 8503 849 1464 8386 8505
subst 8368 8496 8431 8501 8506
subst 8368 8431 8370 8495 8507
subst 8368 8370 8366 8430 8508
+ 1735 1016
+ 8510 1527
= 7367 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
+ 847 113
+ 2171 756
+ 860 7123
= 8521 1
+ 1 8437
+ 512 5
+ 8524 849
= 1 8525
= 8525 1
+ 8206 741
+ 5 512
+ 8529 1464
= 8530 1
+ 1 8466
+ 512 1464
+ 5 8533
= 8534 8
= 8533 1
+ 112 1523
= 8537 113
+ 1 512
= 8394 8539
spec 15 364 1456
spec 8540 112 8541
refl 8471
law 8543
subst 8538 817 8436 8542 8544
+ 512 113
+ 112 8394
= 8546 8547
+ 519 8
+ 519 1
+ 5 8550
= 8549 8551
all 8552
spec 34 364 1456
spec 8553 17 8554
spec 8548 112 8555
subst 8536 8471 8437 8545 8556
refl 8532
law 8558
subst 8535 8466 8437 8557 8559
+ 8529 1
= 8561 8395
spec 22 364 5806
spec 8562 741 8563
subst 8531 8532 8523 8560 8564
+ 8206 756
+ 8529 849
= 8567 8561
refl 8566
law 8569
subst 8568 756 741 8418 8570
= 8525 8422
spec 8540 1 8541
refl 8520
law 8574
subst 8572 2171 8206 8573 8575
subst 8527 8566 8528 8571 8576
subst 8527 8528 8523 8565 8577
subst 8526 8520 8523 8578 8575
+ 1466 1667
+ 1478 7288
= 8581 1
+ 1 8436
+ 17 8583
+ 5 113
= 8408 8585
+ 127 8
+ 5 128
= 8587 8588
all 8589
spec 34 17 1456
spec 8590 1 8591
spec 8586 8436 8592
+ 364 1667
+ 17 8594
+ 512 7288
+ 112 8596
= 8597 113
= 8596 1
+ 1 817
+ 5 1523
= 8601 8
refl 8600
law 8603
subst 8602 817 8436 8542 8604
spec 8553 1 8554
spec 8396 112 8606
subst 8599 8600 8583 8605 8607
refl 8595
law 8609
subst 8598 8594 8583 8608 8610
+ 1478 1
= 8612 8547
+ 7123 1
= 8614 8587
all 8615
spec 23 17 1456
spec 8616 364 8617
spec 8613 1667 8618
subst 8582 8595 8584 8611 8619
subst 8582 8584 8523 8593 8620
+ 1466 113
+ 1478 7123
= 8623 8612
refl 8622
law 8625
subst 8624 113 1667 1671 8626
+ 1 7123
= 8521 8628
spec 8540 17 8541
refl 8519
law 8631
subst 8629 847 1466 8630 8632
subst 8522 8622 8580 8627 8633
subst 8522 8580 8523 8621 8634
subst 8522 8523 8520 8579 8635
+ 1766 1524
= 8637 1736
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
+ 1766 860
+ 8645 1524
+ 1735 17
+ 8647 1527
= 8646 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 7895 8655
imp 8644 8656
+ 950 112
+ 8658 952
+ 954 17
+ 8660 955
= 8659 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 7688 8668
imp 963 8669
all 8670
= 1004 7705
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
+ 1001 112
+ 8679 1003
= 8680 7723
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 7720 8687
imp 8678 8688
all 8689
all 8690
spec 7765 847 7766
spec 8691 849 8692
spec 8671 113 8693
spec 8657 18 8694
mp 846 8695 1456
mp 857 8696 1456
subst 8518 8519 8520 8636 8697
subst 8364 8365 8366 8509 8698
mp 8299 8355 8699
intro 8700
intro 8701
gen 8702
gen 8703
gen 8704
gen 8705
gen 8706
gen 8707
gen 8708
mp 877 8288 8709
intro 8710
+ 849 797
= 8712 819
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
= 818 1412
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
+ 1523 1476
= 8727 1724
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
+ 1016 1476
= 8735 1659
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
= 8727 1659
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8742 8749
imp 8734 8750
+ 519 364
+ 8752 835
= 8753 1704
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
= 8753 1695
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 1702 8767
imp 8760 8768
all 8769
+ 127 1524
+ 112 1527
= 8771 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
+ 112 1524
= 8780 7110
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
= 8771 7110
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8787 8794
imp 8779 8795
all 8796
all 8797
spec 790 127 1456
spec 8798 135 8799
spec 8770 18 8800
spec 8751 25 8801
+ 512 1476
+ 364 1479
= 8803 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
+ 847 1479
= 1489 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8811 8819
+ 519 835
= 8821 1704
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
+ 756 838
= 859 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8828 8836
all 8837
+ 133 1524
+ 756 1527
= 8839 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8779 8847
all 8848
all 8849
spec 795 127 1456
spec 8850 112 8851
spec 8838 17 8852
spec 8820 5 8853
mp 807 8854 1456
mp 8726 8802 8855
+ 127 1476
+ 112 1479
= 8857 8858
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
+ 739 1476
+ 741 1479
= 8866 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8865 8874
+ 364 835
= 8876 1704
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
+ 1466 835
+ 741 838
= 8884 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8883 8892
all 8893
+ 739 1524
+ 741 1527
= 8895 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8779 8903
all 8904
all 8905
spec 753 127 1456
spec 8906 5 8907
spec 8894 1 8908
spec 8875 17 8909
mp 816 8910 1456
mp 8719 8856 8911
intro 8912
intro 8913
gen 8914
gen 8915
gen 8916
gen 8917
gen 8918
mp 833 8711 8919
intro 8920
+ 817 930
= 8922 1412
imp 8923 89
all 8924
imp 8925 89
spec 8732 5 1456
spec 8924 1 1456
= 8922 1
+ 729 17
+ 8012 112
= 8931 1
+ 731 17
+ 7940 112
= 8934 1
+ 6661 741
= 1 8712
= 8712 1
+ 741 6661
+ 1464 5691
= 8940 1
+ 17 8085
+ 112 7408
+ 5691 113
= 8943 8944
spec 8590 6661 8591
spec 8945 112 8946
+ 17 8138
+ 127 5691
+ 112 8949
= 8950 113
refl 8948
law 8952
subst 8951 8138 8085 8139 8953
+ 1464 1
= 8955 8446
spec 8616 112 8617
spec 8956 6661 8957
subst 8941 8948 8942 8954 8958
subst 8941 8942 8936 8947 8959
= 1465 8955
refl 742
law 8962
subst 8961 730 6661 7483 8963
= 8712 7487
refl 757
law 8966
subst 8965 756 741 8418 8967
subst 8938 742 8939 8964 8968
subst 8938 8939 8936 8960 8969
subst 8937 757 8936 8970 8967
+ 8085 17
+ 8087 112
= 8973 1
+ 6661 756
+ 5691 849
= 8976 7408
refl 8975
law 8978
subst 8977 756 741 8418 8979
+ 8087 1
+ 5691 128
= 8981 8982
spec 7540 112 7541
spec 8983 17 8984
subst 8974 8975 8936 8980 8985
= 8934 1667
refl 8933
law 8988
subst 8987 731 8085 8144 8989
subst 8935 8972 8936 8986 8990
subst 8935 8936 757 8971 8991
= 8931 1667
refl 8930
law 8994
subst 8993 729 731 1456 8995
subst 8932 8933 757 8992 8996
+ 5431 739
= 1 8931
+ 8158 17
+ 8160 112
= 9001 1
+ 5431 133
+ 5432 817
= 9004 5473
refl 9003
law 9006
subst 9005 133 739 8473 9007
+ 8160 1
+ 5432 2171
= 9009 9010
spec 7277 127 7278
spec 9011 17 9012
subst 9002 9003 8998 9008 9013
subst 8993 729 8158 8214 8995
subst 8932 9000 8998 9014 9015
subst 8999 8930 8998 9016 8995
+ 739 5431
+ 8436 5432
= 9019 1
+ 17 8158
+ 112 5473
+ 5432 113
= 9022 9023
spec 8590 5431 8591
spec 9024 127 9025
+ 17 8205
+ 364 5432
+ 112 9028
= 9029 113
refl 9027
law 9031
subst 9030 8205 8158 8209 9032
+ 8436 1
= 9034 8391
spec 8616 127 8617
spec 9035 5431 9036
subst 9020 9027 9021 9033 9037
subst 9020 9021 8998 9026 9038
+ 8436 930
= 9040 9034
refl 740
law 9042
subst 9041 728 5431 5585 9043
= 8922 5589
refl 755
law 9046
subst 9045 133 739 8473 9047
subst 8929 740 9018 9044 9048
subst 8929 9018 8998 9039 9049
subst 8929 8998 8930 9017 9050
subst 8929 8930 757 8997 9051
mp 758 8928 9052
intro 9053
mp 8926 8927 9054
intro 9055
mp 8734 1456 9056
intro 9057
gen 9058
mp 734 1456 9059
intro 9060
dne 9061
mp 8726 1456 9062
intro 9063
gen 9064
mp 737 1456 9065
intro 9066
dne 9067
intro 9068
gen 9069
gen 9070
gen 9071
gen 9072
mp 796 8921 9073
intro 9074
+ 112 799
= 798 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
+ 127 1479
= 8803 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
+ 364 1476
= 9092 9084
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
+ 364 838
= 8821 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
+ 690 1524
+ 512 1527
= 9107 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
* 690 133
+ 519 9116
= 9117 9099
imp 9118 89
all 9119
imp 9120 89
spec 9113 135 1456
* 519 135
+ 512 9123
* 519 25
+ 127 9125
= 9124 9126
spec 9119 25 1456
= 9117 1
+ 512 929
+ 9130 1476
+ 519 974
+ 9132 5992
= 9133 1
+ 364 922
+ 9135 1476
+ 512 1028
+ 9137 5992
= 9138 1
+ 9092 922
+ 512 5992
+ 9141 1028
= 9142 1
+ 9084 922
+ 8876 1028
= 9145 1
+ 5708 127
+ 5591 9147
* 690 135
+ 364 9149
= 1 9150
= 9150 1
+ 5591 5708
+ 127 9153
* 5 690
+ 9155 5433
+ 364 9156
= 9157 1
+ 127 5708
+ 5591 9159
+ 364 5433
+ 9155 9161
+ 9155 1
= 9162 9163
spec 8207 5708 8208
refl 9160
law 9166
subst 9164 9159 9147 9165 9167
+ 364 9163
+ 9155 2171
= 9169 9170
spec 8397 5591 8398
spec 9171 5708 9172
subst 9158 9160 9148 9168 9173
= 9150 2171
= 9149 1
* 519 42
+ 5 112
* 690 9178
= 9179 1
+ 1479 922
+ 835 1028
= 9182 1
+ 5591 922
+ 9155 1028
= 9185 9163
refl 9184
law 9187
subst 9186 922 5708 6685 9188
= 9182 6689
spec 5624 1 5625
refl 9181
law 9192
subst 9190 1479 5591 9191 9193
subst 9183 9184 9153 9189 9194
* 690 8
+ 835 838
= 9196 9197
* 949 8
+ 1524 1527
= 9199 9200
all 9201
spec 74 519 1456
spec 9202 1 9203
spec 9198 17 9204
subst 9180 9181 9153 9195 9205
= 9149 838
spec 1682 1 1683
refl 9125
law 9209
subst 9207 25 42 9208 9210
subst 9176 9177 9153 9206 9211
refl 9126
law 9213
subst 9175 9125 9153 9212 9214
subst 9152 9154 9148 9174 9215
subst 9151 9126 9148 9216 9214
+ 5591 127
+ 9218 5708
+ 9155 364
+ 9220 5433
= 9221 1
+ 9220 1
= 9223 9170
* 17 949
+ 9225 5
+ 9226 1
+ 9225 8
= 9227 9228
all 9229
spec 23 5591 1456
spec 9230 127 9231
spec 9224 5708 9232
subst 9222 9160 9148 9168 9233
+ 9218 922
+ 9220 1028
= 9236 9223
refl 9235
law 9238
subst 9237 922 5708 6685 9239
= 9145 6689
= 8876 1
+ 127 5591
spec 8207 5591 8208
= 8876 2171
refl 9084
law 9246
subst 9245 1479 5591 9191 9247
subst 9242 9243 9218 9244 9248
refl 9144
law 9250
subst 9241 9084 9218 9249 9251
subst 9146 9235 9219 9240 9252
subst 9146 9219 9148 9234 9253
subst 9146 9148 9126 9217 9254
= 9142 6689
refl 9140
law 9257
subst 9256 9092 9084 1456 9258
subst 9143 9144 9126 9255 9259
* 5 519
+ 5708 364
+ 9261 9262
= 1 9142
+ 9261 364
+ 9265 5708
* 17 690
+ 9267 512
+ 9268 5433
= 9269 1
+ 364 5708
+ 9261 9271
+ 512 5433
+ 9267 9273
+ 9267 1
= 9274 9275
spec 8540 5708 8541
refl 9272
law 9278
subst 9276 9271 9262 9277 9279
+ 9268 1
+ 9267 8394
= 9281 9282
* 112 949
+ 9284 5
+ 9285 1
+ 9284 8
= 9286 9287
all 9288
spec 23 9261 1456
spec 9289 364 9290
spec 9283 5708 9291
subst 9270 9272 9263 9280 9292
+ 9265 922
+ 9268 1028
= 9295 9281
refl 9294
law 9297
subst 9296 922 5708 6685 9298
= 9141 1
+ 364 9261
spec 8540 9261 8541
= 9141 8394
spec 5624 5 5625
refl 9092
law 9305
subst 9303 1476 9261 9304 9306
subst 9300 9301 9265 9302 9307
subst 9256 9092 9265 9308 9258
subst 9143 9294 9266 9299 9309
subst 9143 9266 9263 9293 9310
subst 9264 9140 9263 9311 9258
+ 9262 9261
+ 5433 512
+ 9314 9267
= 9315 1
+ 5708 9265
+ 5433 9275
+ 9267 6600
= 9318 9319
spec 6603 9261 6604
spec 9320 364 9321
+ 5708 9301
+ 512 9267
+ 5433 9324
= 9325 6600
refl 9323
law 9327
subst 9326 9301 9265 9302 9328
+ 9314 1
+ 5433 8394
= 9330 9331
spec 6643 364 6644
spec 9332 9261 9333
subst 9316 9323 9317 9329 9334
subst 9316 9317 9263 9322 9335
+ 9262 1476
+ 9314 5992
= 9338 9330
refl 9337
law 9340
subst 9339 1476 9261 9304 9341
+ 1 5992
= 9138 9343
= 9137 1
= 9137 8394
refl 9135
law 9347
subst 9346 922 5708 6685 9348
subst 9345 9271 9262 9277 9349
refl 9136
law 9351
subst 9344 9135 9262 9350 9352
subst 9139 9337 9313 9342 9353
subst 9139 9313 9263 9336 9354
subst 9139 9263 9140 9312 9355
subst 9139 9140 9126 9260 9356
= 9133 9343
refl 9131
law 9359
subst 9358 9130 9135 1456 9360
subst 9134 9136 9126 9357 9361
+ 5449 512
+ 9261 9363
= 1 9133
+ 9363 9261
+ 5693 519
+ 9367 9267
= 9368 1
+ 9261 512
+ 5449 9370
+ 5693 9275
+ 9267 5734
= 9372 9373
spec 5741 9261 5742
spec 9374 512 9375
+ 512 9261
+ 5449 9377
+ 519 9267
+ 5693 9379
= 9380 5734
+ 1 519
= 8550 9382
spec 15 512 1456
spec 9383 9261 9384
refl 9378
law 9386
subst 9381 9377 9370 9385 9387
+ 9367 1
+ 5693 8550
= 9389 9390
spec 5794 512 5795
spec 9391 9261 9392
subst 9369 9378 9371 9388 9393
subst 9369 9371 9364 9376 9394
+ 9363 1476
+ 9367 5992
= 9397 9389
refl 9396
law 9399
subst 9398 1476 9261 9304 9400
= 9132 1
+ 512 5449
spec 9383 5449 9384
= 9132 8550
refl 9130
law 9406
subst 9405 929 5449 5846 9407
subst 9402 9403 9363 9404 9408
subst 9358 9130 9363 9409 9360
subst 9134 9396 9366 9401 9410
subst 9134 9366 9364 9395 9411
subst 9365 9131 9364 9412 9360
+ 9261 5449
+ 512 9414
+ 9267 5693
+ 519 9416
= 9417 1
+ 9261 9403
+ 519 5693
+ 9267 9420
= 9421 9275
refl 9419
law 9423
subst 9422 9403 9363 9404 9424
+ 519 9275
+ 9267 8550
= 9426 9427
+ 690 8
+ 690 1
+ 5 9430
= 9429 9431
all 9432
spec 34 512 1456
spec 9433 9261 9434
spec 9428 5449 9435
subst 9418 9419 9364 9425 9436
= 9117 8550
= 9116 1
* 519 9178
* 690 739
= 9441 1
+ 1476 929
+ 5992 974
= 9444 1
+ 9261 929
+ 9267 974
= 9447 9275
refl 9446
law 9449
subst 9448 929 5449 5846 9450
= 9444 5850
refl 9443
law 9453
subst 9452 1476 9261 9304 9454
subst 9445 9446 9414 9451 9455
* 690 25
+ 5992 838
= 9457 9458
spec 9202 5 9203
spec 9459 112 9460
subst 9442 9443 9414 9456 9461
= 9116 838
spec 1669 5 1670
refl 9123
law 9465
subst 9463 135 9178 9464 9466
subst 9439 9440 9414 9462 9467
refl 9124
law 9469
subst 9438 9123 9414 9468 9470
subst 9129 9415 9364 9437 9471
subst 9129 9364 9131 9413 9472
subst 9129 9131 9126 9362 9473
mp 9127 9128 9474
intro 9475
mp 9121 9122 9476
intro 9477
mp 9115 1456 9478
intro 9479
gen 9480
mp 9095 1456 9481
intro 9482
dne 9483
mp 9106 1456 9484
intro 9485
gen 9486
mp 9098 1456 9487
intro 9488
dne 9489
mp 9091 1456 9490
intro 9491
gen 9492
mp 734 1456 9493
intro 9494
dne 9495
mp 9083 1456 9496
intro 9497
gen 9498
mp 737 1456 9499
intro 9500
dne 9501
intro 9502
intro 9503
gen 9504
gen 9505
gen 9506
gen 9507
mp 791 9075 9508
intro 9509
= 8012 800
imp 9511 89
all 9512
imp 9513 89
spec 8809 5 1456
spec 9512 1 1456
+ 17 729
+ 17 731
= 9517 9518
+ 1 8012
+ 1 7940
= 9520 9521
= 8012 7940
imp 9522 9523
+ 1 9130
= 9525 13
= 9130 5
imp 9526 9527
all 9528
spec 46 729 1456
spec 9529 731 9530
spec 9524 17 9531
+ 112 8012
= 9533 1
+ 112 7940
= 1 9535
= 9535 1
= 9535 113
refl 9518
law 9539
subst 9538 731 8085 8144 9540
subst 9537 8942 8936 8947 9541
subst 9536 9518 8936 9542 9540
subst 8938 8936 9518 9543 8970
subst 8929 757 9518 9544 1456
= 1 8922
subst 9546 755 8998 9050 9047
= 9533 113
refl 9517
law 9549
subst 9548 729 8158 8214 9550
subst 9534 9021 8998 9026 9551
subst 9534 8998 755 9547 9552
subst 9534 755 9518 9545 9553
mp 9519 9532 9554
mp 732 9516 9555
intro 9556
mp 9514 9515 9557
intro 9558
mp 8811 1456 9559
intro 9560
gen 9561
mp 760 1456 9562
intro 9563
dne 9564
mp 807 1456 9565
intro 9566
gen 9567
mp 763 1456 9568
intro 9569
dne 9570
intro 9571
gen 9572
gen 9573
gen 9574
gen 9575
mp 769 9510 9576
intro 9577
+ 8436 797
+ 1464 799
= 9579 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
+ 127 512
+ 9588 1476
+ 1475 1479
= 9589 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
= 9040 9580
imp 9598 89
all 9599
imp 9600 89
spec 9595 5 1456
spec 9599 1 1456
= 9040 1
= 1 1465
= 1465 1
subst 9606 8939 8936 8960 8964
subst 9605 742 8936 9607 8963
subst 9537 8936 742 9608 9542
subst 9548 729 731 1456 9550
subst 9534 9518 742 9609 9610
= 1 9533
subst 9612 9517 8998 9552 9550
subst 9604 9018 8998 9039 9044
subst 9604 8998 9517 9613 9614
subst 9604 9517 742 9611 9615
mp 743 9603 9616
intro 9617
mp 9601 9602 9618
intro 9619
mp 9597 1456 9620
intro 9621
gen 9622
mp 734 1456 9623
intro 9624
dne 9625
mp 9587 1456 9626
intro 9627
gen 9628
mp 737 1456 9629
intro 9630
dne 9631
intro 9632
gen 9633
gen 9634
gen 9635
gen 9636
mp 754 9578 9637
intro 9638
* 17 0
+ 5 9640
+ 5 70
= 9641 9642
imp 9643 89
all 9644
imp 9645 89
spec 723 0 1456
* 5 0
+ 1 9648
= 9649 9649
spec 9644 0 1456
refl 9649
law 9652
mp 9650 9651 9653
intro 9654
mp 9646 9647 9655
intro 9656
gen 9657
gen 9658
mp 727 9639 9659
intro 9660
imp 363 268
imp 229 9662
all 9663
+ 847 1
= 9665 5
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9664 9670
imp 9671 89
imp 9672 89
imp 229 9673
imp 9674 89
imp 9675 89
all 9676
+ 860 1
= 9678 5
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 271 9683
imp 9684 89
imp 9685 89
imp 229 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
spec 281 113 1456
spec 9691 5 9692
* 563 5
s 9694
= 562 9695
imp 9696 89
all 9697
imp 9698 89
* 1 9695
+ 9700 127
= 17 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 9699 9706
imp 9707 89
= 169 519
imp 9709 89
all 9710
imp 9711 89
* 168 690
s 9713
= 7 9714
imp 9715 89
all 9716
imp 9717 89
* 1 9714
+ 9719 5
= 949 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9718 9725
imp 9726 89
imp 9727 325
imp 9712 9728
all 9729
all 9730
imp 9731 89
imp 9708 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 699 650
imp 683 9741
all 9742
all 9743
imp 9744 89
all 9745
= 2171 5
imp 9747 89
all 9748
imp 9749 89
= 8 364
imp 9751 89
all 9752
imp 9753 89
imp 9754 268
imp 229 9755
all 9756
= 8394 5
imp 9758 89
all 9759
imp 9760 89
imp 9727 650
imp 9712 9762
all 9763
all 9764
imp 9765 89
all 9766
imp 9767 89
imp 9761 9768
imp 9757 9769
imp 229 9770
= 8550 5
imp 9772 89
all 9773
imp 9774 89
* 168 949
s 9776
= 7 9777
imp 9778 89
all 9779
imp 9780 89
* 1 9777
+ 9782 5
= 951 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9781 9788
imp 9789 89
imp 9790 650
imp 511 9791
all 9792
all 9793
imp 9794 89
all 9795
imp 9796 89
imp 9775 9797
imp 271 9798
imp 229 9799
all 9800
= 9430 5
imp 9802 89
all 9803
imp 9804 89
= 1002 521
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 518 9810
imp 9811 89
imp 9812 650
imp 511 9813
all 9814
all 9815
imp 9816 89
all 9817
imp 9818 89
imp 9805 9819
imp 271 9820
imp 229 9821
all 9822
all 9823
spec 663 127 1456
spec 9824 112 9825
spec 9801 17 9826
spec 9771 1 9827
mp 229 9828 1456
mp 9664 9829 1456
= 2171 847
imp 9831 89
all 9832
imp 9833 89
= 8394 860
imp 9835 89
all 9836
imp 9837 89
imp 9682 9761
imp 9838 9839
= 8550 17
imp 9841 89
all 9842
imp 9843 89
imp 108 9775
imp 9844 9845
all 9846
spec 125 127 1456
spec 9847 7123 9848
spec 9840 1 9849
= 7123 7123
spec 9832 5 1456
refl 7123
law 9853
mp 9851 9852 9854
intro 9855
mp 9834 9850 9856
mp 9669 9857 1456
mp 9750 9830 9858
* 1272 5
s 9860
= 1198 9861
imp 9862 89
all 9863
imp 9864 89
* 1 9861
+ 9866 364
= 17 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9865 9872
imp 9873 89
= 169 690
imp 9875 89
all 9876
imp 9877 89
imp 9790 325
imp 9878 9879
all 9880
all 9881
imp 9882 89
imp 9874 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
* 563 112
s 9892
= 562 9893
imp 9894 89
all 9895
imp 9896 89
* 1 9893
+ 9898 127
= 5 9899
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9897 9904
imp 9905 89
= 7 381
imp 9907 89
all 9908
imp 9909 89
* 1 381
+ 9911 5
= 127 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9910 9917
imp 9918 89
= 112 9912
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9910 9924
imp 9925 89
imp 9919 9926
imp 9712 9927
all 9928
all 9929
imp 9930 89
imp 9906 9931
imp 9932 89
imp 9933 89
all 9934
imp 9754 416
imp 229 9936
all 9937
imp 1837 497
imp 229 9939
all 9940
* 1272 127
s 9942
= 169 9943
imp 9944 89
all 9945
imp 9946 89
* 1 9943
+ 9948 17
= 5 9949
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 9947 9954
imp 9955 89
= 364 521
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 518 9961
imp 9962 89
imp 9963 535
imp 9878 9964
all 9965
all 9966
imp 9967 89
imp 9956 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 264 9973
imp 9941 9974
imp 493 9975
imp 264 368
imp 229 9977
all 9978
= 169 384
imp 9980 89
all 9981
imp 9982 89
* 1 384
+ 9984 17
= 5 9985
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 9983 9990
imp 9991 89
= 512 692
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
imp 689 9997
imp 9998 89
= 112 692
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 689 10004
imp 10005 89
imp 9999 10006
imp 511 10007
all 10008
all 10009
imp 10010 89
imp 9992 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 363 10016
imp 9979 10017
imp 359 10018
all 10019
spec 551 1 1456
spec 550 5 10021
spec 10020 112 10022
spec 9976 17 10023
mp 225 10024 1456
mp 9938 10025 1456
= 9678 17
imp 10027 89
all 10028
imp 10029 89
= 113 860
imp 10031 89
all 10032
imp 10033 89
= 128 834
imp 10035 89
all 10036
imp 10037 89
+ 834 1
= 10039 5
imp 10040 89
all 10041
imp 10042 89
imp 10043 635
imp 10038 10044
= 2171 17
imp 10046 89
all 10047
imp 10048 89
imp 108 9750
imp 10049 10050
all 10051
spec 125 17 1456
spec 10052 847 10053
spec 10045 5 10054
= 1466 847
spec 10032 364 1456
spec 1682 364 1683
mp 10056 10057 10058
intro 10059
mp 10034 10055 10060
mp 10030 10061 1456
mp 117 10026 10062
* 1936 5
s 10064
= 1935 10065
imp 10066 89
all 10067
imp 10068 89
* 1 10065
+ 10070 512
= 17 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10069 10076
imp 10077 89
= 169 949
imp 10079 89
all 10080
imp 10081 89
* 168 951
s 10083
= 7 10084
imp 10085 89
all 10086
imp 10087 89
* 1 10084
+ 10089 5
= 1002 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10088 10095
imp 10096 89
imp 10097 325
imp 10082 10098
all 10099
all 10100
imp 10101 89
imp 10078 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
spec 10108 1 1456
imp 9727 9926
imp 9712 10112
all 10113
all 10114
imp 10115 89
imp 9906 10116
imp 10117 89
spec 9886 17 1456
mp 9906 1456 1456
= 665 690
imp 10121 89
all 10122
imp 10123 89
* 283 512
s 10125
= 7 10126
imp 10127 89
all 10128
imp 10129 89
* 1 10126
+ 10131 5
= 364 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 10130 10137
imp 10138 89
= 127 10132
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10130 10144
imp 10145 89
imp 10139 10146
imp 10124 10147
= 364 692
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 689 10153
imp 10154 89
imp 9999 10155
imp 10082 10156
all 10157
spec 10158 5 1456
spec 10148 1 10159
mp 9712 10160 1456
* 283 949
s 10162
= 7 10163
imp 10164 89
all 10165
imp 10166 89
* 1 10163
+ 10168 5
= 951 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
imp 10167 10174
imp 10175 89
imp 10176 10139
imp 10124 10177
imp 10097 9999
imp 10082 10179
all 10180
spec 10181 5 1456
spec 10178 1 10182
mp 9712 10183 1456
mp 9727 10184 1456
mp 9919 10161 10185
intro 10186
intro 10187
gen 10188
gen 10189
mp 10115 10120 10190
intro 10191
mp 10118 10119 10192
intro 10193
mp 9888 10111 10194
intro 10195
intro 10196
mp 9930 1456 1456
intro 10198
intro 10199
mp 9932 1456 10200
intro 10201
dne 10202
mp 9930 10197 10203
intro 10204
intro 10120
intro 10206
mp 9932 1456 10207
intro 10208
dne 10209
mp 9906 10205 10210
intro 10211
mp 9933 10212 1456
mp 10110 1456 10213
intro 10214
gen 10215
mp 9935 10063 10216
intro 10217
dne 10218
mp 9891 1456 10219
intro 10220
gen 10221
mp 9746 9859 10222
intro 10223
dne 10224
intro 10225
mp 9669 1456 1456
intro 10227
intro 10228
mp 9671 1456 10229
intro 10230
dne 10231
mp 9669 10226 10232
intro 10233
mp 9664 1456 1456
intro 10235
intro 10236
mp 9671 1456 10237
intro 10238
dne 10239
mp 9664 10234 10240
intro 10241
mp 9672 1456 1456
intro 10243
intro 10244
mp 9674 1456 10245
intro 10246
dne 10247
mp 9672 10242 10248
intro 10249
mp 229 1456 1456
intro 10251
intro 10252
mp 9674 1456 10253
intro 10254
dne 10255
mp 229 10250 10256
intro 10257
mp 9675 10258 1456
mp 9740 1456 10259
intro 10260
gen 10261
mp 9677 9693 10262
intro 10263
dne 10264
gen 10265
gen 10266
gen 10267
gen 10268
mp 716 9661 10269
intro 10270
= 169 127
imp 10272 89
all 10273
imp 10274 89
imp 699 9926
imp 10275 10276
all 10277
all 10278
imp 10279 89
all 10280
imp 10281 89
imp 264 10282
all 10283
= 25 17
imp 10285 89
all 10286
imp 10287 89
spec 10283 5 1456
spec 92 5 1456
mp 10288 10289 10290
intro 10291
= 169 561
imp 10293 89
all 10294
imp 10295 89
imp 10296 10276
all 10297
all 10298
imp 10299 89
all 10300
imp 10301 89
imp 423 10302
imp 10283 10303
all 10304
= 2 17
imp 10306 89
all 10307
imp 10308 89
= 169 0
imp 10310 89
all 10311
imp 10312 89
imp 10313 651
all 10314
all 10315
imp 10316 89
all 10317
imp 10318 89
imp 10309 10319
ind 10283
= 512 9912
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
imp 9910 10326
imp 10327 89
= 0 318
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 307 10333
imp 10334 89
imp 10328 10335
imp 10313 10336
all 10337
all 10338
spec 10317 0 1456
= 169 17
imp 10341 89
all 10342
imp 10343 89
spec 181 5 1456
= 665 0
imp 10346 89
all 10347
imp 10348 89
= 665 5
imp 10350 89
all 10351
imp 10352 89
imp 97 10353
imp 10349 10354
= 562 17
imp 10356 89
all 10357
imp 10358 89
= 562 5
imp 10360 89
all 10361
imp 10362 89
imp 108 10363
imp 10359 10364
all 10365
spec 125 6 1456
spec 10366 0 10367
spec 10355 5 10368
mp 10313 10369 1456
spec 97 5 1456
mp 10309 10370 10371
mp 10344 10345 10372
intro 10373
dne 10374
intro 10375
intro 10376
gen 10377
gen 10378
mp 10339 10340 10379
intro 10380
intro 10381
mp 10320 10321 10382
mp 264 1456 1456
= 169 563
imp 10385 89
all 10386
imp 10387 89
imp 9727 535
imp 10388 10389
all 10390
all 10391
imp 10392 89
all 10393
imp 10394 89
= 519 10132
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10130 10400
imp 10401 89
imp 10402 89
all 10403
imp 699 89
all 10405
imp 10406 89
= 949 318
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 307 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
all 10417
spec 335 364 1456
spec 10418 127 10419
spec 10407 5 10420
= 169 1272
imp 10422 89
all 10423
imp 10424 89
imp 9790 10006
imp 10425 10426
all 10427
all 10428
imp 10429 89
all 10430
imp 10431 89
* 561 364
s 10433
= 169 10434
imp 10435 89
all 10436
imp 10437 89
* 1 10434
+ 10439 17
= 5 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
imp 10155 10006
imp 683 10448
all 10449
all 10450
imp 10451 89
imp 10447 10452
imp 10453 89
imp 10454 89
all 10455
= 216 364
imp 10457 89
all 10458
imp 10459 89
= 59 512
imp 10461 89
all 10462
imp 10463 89
imp 9754 10464
imp 229 10465
all 10466
= 169 1184
imp 10468 89
all 10469
imp 10470 89
+ 1189 17
= 5 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10471 10477
imp 10478 89
= 512 9720
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
imp 9718 10484
imp 10485 89
= 112 9720
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 9718 10491
imp 10492 89
imp 10486 10493
imp 9712 10494
all 10495
all 10496
imp 10497 89
imp 10479 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 9754 10503
imp 10467 10504
imp 10460 10505
= 216 512
imp 10507 89
all 10508
imp 10509 89
= 59 519
imp 10511 89
all 10512
imp 10513 89
imp 264 10514
imp 229 10515
all 10516
* 283 519
s 10518
= 169 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 17
= 5 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
= 519 9783
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 9781 10537
imp 10538 89
= 112 9783
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 9781 10544
imp 10545 89
imp 10539 10546
imp 511 10547
all 10548
all 10549
imp 10550 89
imp 10532 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 1837 10556
imp 10517 10557
imp 10510 10558
all 10559
= 690 521
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 518 10565
imp 10566 89
imp 10567 535
imp 511 10568
all 10569
all 10570
imp 10571 89
imp 507 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 264 10577
imp 500 10578
imp 493 10579
all 10580
all 10581
spec 551 5 1456
spec 10582 112 10583
spec 10560 17 10584
spec 10506 1 10585
mp 359 10586 1456
= 8 519
imp 10588 89
all 10589
imp 10590 89
imp 10591 10464
imp 229 10592
spec 10593 1 1456
mp 229 10594 1456
= 128 512
imp 10596 89
all 10597
imp 10598 89
= 25 364
imp 10600 89
all 10601
imp 10602 89
imp 9750 108
imp 10603 10604
spec 125 1 1456
spec 124 112 10606
spec 10605 364 10607
mp 363 10608 1456
mp 10599 10609 1456
mp 1837 10595 10610
intro 10611
intro 10612
gen 10613
mp 371 10587 10614
= 8550 127
imp 10616 89
all 10617
imp 10618 89
= 25 690
imp 10620 89
all 10621
imp 10622 89
imp 9805 108
imp 10623 10624
spec 124 512 10606
spec 10625 112 10626
* 561 519
s 10628
= 7 10629
imp 10630 89
all 10631
imp 10632 89
* 1 10629
+ 10634 5
= 690 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10633 10640
imp 10641 89
= 8 690
imp 10643 89
all 10644
imp 10645 89
imp 10642 10646
= 8 949
imp 10648 89
all 10649
imp 10650 89
imp 9727 10651
all 10652
= 951 318
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 307 10658
imp 10659 89
= 8 951
imp 10661 89
all 10662
imp 10663 89
imp 10660 10664
all 10665
all 10666
spec 556 512 1456
spec 10667 364 10668
spec 10653 17 10669
spec 10647 1 10670
mp 10402 10671 1456
mp 10591 10627 10672
mp 10619 10673 1456
mp 363 10615 10674
= 169 1936
imp 10676 89
all 10677
imp 10678 89
imp 10097 10493
imp 10679 10680
all 10681
all 10682
imp 10683 89
all 10684
imp 10685 89
spec 10684 1 1456
= 5 364
imp 10688 89
= 665 519
imp 10690 89
all 10691
imp 10692 89
* 283 690
s 10694
= 7 10695
imp 10696 89
all 10697
imp 10698 89
* 1 10695
+ 10700 5
= 512 10701
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 10699 10706
imp 10707 89
= 127 10701
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10699 10713
imp 10714 89
imp 10708 10715
imp 10693 10716
= 364 9783
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 9781 10722
imp 10723 89
imp 10539 10724
imp 9878 10725
all 10726
spec 10727 5 1456
spec 10717 1 10728
mp 683 10729 1456
* 283 951
s 10731
= 7 10732
imp 10733 89
all 10734
imp 10735 89
* 1 10732
+ 10737 5
= 1002 10738
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
imp 10736 10743
imp 10744 89
imp 10745 10708
imp 10693 10746
* 168 1002
s 10748
= 7 10749
imp 10750 89
all 10751
imp 10752 89
* 1 10749
+ 10754 5
= 1076 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
imp 10762 10539
imp 9878 10763
all 10764
spec 10765 5 1456
spec 10747 1 10766
mp 683 10767 1456
mp 9790 10768 1456
mp 10155 10730 10769
intro 10770
= 25 512
imp 10772 89
all 10773
imp 10774 89
imp 2651 89
imp 10776 10353
imp 121 10777
spec 210 5 1456
spec 10778 364 10779
= 665 6
imp 10781 89
all 10782
imp 10783 89
imp 10784 121
spec 252 5 1456
spec 10785 364 10786
mp 10425 10787 1456
mp 10775 10780 10788
mp 10689 10789 1456
mp 683 10771 10790
mp 10006 1456 10791
intro 10792
* 6 690
s 10794
= 169 10795
imp 10796 89
all 10797
imp 10798 89
* 1 10795
+ 10800 17
= 127 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10799 10806
imp 10807 89
subst 2623 5 364 1456 2739
= 7 1891
imp 10810 89
all 10811
imp 10812 89
+ 1896 5
= 951 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10813 10819
imp 10820 89
= 127 1989
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 1987 10826
imp 10827 89
= 562 1891
imp 10829 89
all 10830
imp 10831 89
+ 1896 127
= 951 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10832 10838
imp 10839 89
= 1198 1968
imp 10841 89
all 10842
imp 10843 89
+ 1973 364
= 1002 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 10844 10850
imp 10851 89
= 7 1968
imp 10853 89
all 10854
imp 10855 89
+ 1973 5
= 1002 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10856 10862
imp 10863 89
imp 10864 2381
imp 10852 10865
= 7 2046
imp 10867 89
all 10868
imp 10869 89
+ 2051 5
= 1076 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 10870 10876
imp 10877 89
imp 10878 104
imp 2059 10879
all 10880
* 283 1076
s 10882
= 169 10883
imp 10884 89
all 10885
imp 10886 89
* 1 10883
+ 10888 17
= 1083 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10887 10894
imp 10895 89
= 7 10883
imp 10897 89
all 10898
imp 10899 89
+ 10888 5
= 1083 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10900 10906
imp 10907 89
imp 10908 104
imp 10896 10909
all 10910
all 10911
= 1239 462
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 460 10917
imp 10918 89
= 1239 617
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 616 10924
imp 10925 89
imp 10926 104
imp 10919 10927
all 10928
all 10929
all 10930
spec 630 949 1456
spec 10931 690 10932
spec 10912 364 10933
spec 10881 112 10934
spec 10866 1 10935
mp 10840 10936 1456
mp 10821 10937 1456
subst 10828 112 1 10938 1456
intro 10939
* 6 951
s 10941
= 169 10942
imp 10943 89
all 10944
imp 10945 89
* 1 10942
+ 10947 17
= 1002 10948
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 10946 10953
imp 10954 89
subst 4553 364 5 10809 4626
subst 10955 5 364 10956 1456
mp 10821 10940 10957
subst 10808 364 5 10809 10958
mp 10006 1456 10959
intro 10960
mp 10689 10793 10961
intro 10962
dne 10963
intro 10964
intro 10965
gen 10966
gen 10967
mp 10429 10687 10968
intro 10969
intro 10970
mp 10451 1456 1456
intro 10972
intro 10973
mp 10453 1456 10974
intro 10975
dne 10976
mp 10451 10971 10977
intro 10978
mp 10447 1456 1456
intro 10980
intro 10981
mp 10453 1456 10982
intro 10983
dne 10984
mp 10447 10979 10985
intro 10986
mp 10454 10987 1456
mp 10686 1456 10988
intro 10989
gen 10990
mp 10456 10675 10991
intro 10992
dne 10993
mp 10432 1456 10994
intro 10995
gen 10996
mp 10404 10421 10997
intro 10998
dne 10999
mp 10395 1456 11000
intro 11001
gen 11002
mp 10281 10384 11003
intro 11004
dne 11005
intro 11006
= 25 168
imp 11008 89
all 11009
imp 11010 89
imp 186 108
imp 11011 11012
spec 124 193 10606
spec 11013 17 11014
spec 102 1 1456
mp 102 11015 11016
mp 423 11017 1456
mp 264 11007 11018
intro 11019
intro 11020
gen 11021
mp 10305 10383 11022
mp 10284 10292 11023
intro 11024
intro 11025
intro 11026
gen 11027
gen 11028
gen 11029
gen 11030
mp 664 10271 11031
intro 11032
+ 470 5
= 11034 364
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 616 11039
imp 11040 89
+ 470 17
= 11042 364
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 460 11047
imp 11048 89
= 665 10434
imp 11050 89
all 11051
imp 11052 89
* 10434 1
+ 11054 112
= 11055 512
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 11053 11060
imp 11061 89
= 7 10434
imp 11063 89
all 11064
imp 11065 89
+ 11054 5
= 11067 512
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 11066 11072
imp 11073 89
imp 11074 2651
imp 11062 11075
* 1184 1
+ 11077 17
= 11078 519
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 10471 11083
imp 11084 89
+ 11077 5
= 11086 519
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 1188 11091
imp 11092 89
imp 11093 104
imp 11085 11094
all 11095
= 587 690
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 586 11101
imp 11102 89
= 289 690
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 287 11108
imp 11109 89
imp 11110 104
imp 11103 11111
all 11112
all 11113
spec 606 127 1456
spec 11114 302 11115
spec 11096 5 11116
spec 11076 1 11117
+ 10439 5
= 512 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11066 11124
imp 11125 89
imp 11126 11074
* 514 1
+ 11128 5
= 11129 519
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 518 11134
imp 11135 89
imp 528 11136
all 11137
= 690 318
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 307 11143
imp 11144 89
= 309 690
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 307 11150
imp 11151 89
imp 11145 11152
all 11153
all 11154
spec 611 127 1456
spec 11155 112 11156
spec 11138 17 11157
spec 11127 5 11158
mp 469 11159 1456
mp 11049 11118 11160
spec 11127 1 11158
mp 624 11162 1456
mp 11041 11161 11163
intro 11164
intro 11165
gen 11166
gen 11167
gen 11168
gen 11169
gen 11170
mp 631 11033 11171
intro 11172
mp 307 1456 1456
intro 11174
intro 11175
mp 324 1456 11176
intro 11177
dne 11178
mp 307 1456 11179
mp 322 1456 1456
intro 11181
intro 11182
mp 324 1456 11183
intro 11184
dne 11185
spec 11044 1 1456
* 428 5
+ 11188 17
= 11189 1
= 1 364
refl 127
law 11192
subst 11191 127 318 1456 11193
= 11189 42
= 470 461
spec 66 303 1456
spec 11196 1 11197
refl 309
law 11199
subst 11195 308 317 11198 11200
subst 11190 318 127 11194 11201
mp 310 11187 11202
intro 11203
mp 11046 1456 11204
intro 11205
gen 11206
mp 321 11186 11207
intro 11208
dne 11209
mp 313 11180 11210
intro 11211
intro 11212
gen 11213
gen 11214
gen 11215
gen 11216
mp 612 11173 11217
intro 11218
imp 573 89
all 11220
= 112 17
+ 568 17
= 569 11223
= 1668 1667
= 127 112
imp 11225 11226
= 8206 13
= 364 5
imp 11228 11229
all 11230
spec 46 112 1456
spec 11231 17 11232
spec 11227 568 11233
* 563 17
+ 11235 127
= 11236 1
* 563 1
+ 11238 112
+ 11235 112
= 11239 11240
imp 264 2651
imp 121 11242
spec 214 5 1456
spec 11243 1 11244
= 665 563
imp 11246 89
all 11247
imp 11248 89
= 562 1272
imp 11250 89
all 11251
imp 11252 89
+ 9694 112
= 11254 512
+ 11238 127
= 11256 512
imp 11257 204
imp 11255 11258
imp 11253 11259
= 1198 1936
imp 11261 89
all 11262
imp 11263 89
+ 9860 127
= 11265 519
* 1272 1
+ 11267 364
= 11268 519
imp 11269 204
imp 11266 11270
imp 11264 11271
all 11272
= 1935 2014
imp 11274 89
all 11275
imp 11276 89
+ 10064 364
= 11278 690
* 1936 1
+ 11280 17
= 11281 690
imp 11282 204
imp 11279 11283
imp 11277 11284
all 11285
all 11286
= 562 2092
imp 11288 89
all 11289
imp 11290 89
* 2014 5
+ 11292 112
= 11293 949
* 2014 1
+ 11295 17
= 11296 949
imp 11297 204
imp 11294 11298
imp 11291 11299
all 11300
all 11301
all 11302
= 569 951
= 572 951
imp 11305 204
imp 11304 11306
imp 567 11307
all 11308
all 11309
all 11310
all 11311
spec 581 364 1456
spec 11312 127 11313
spec 11303 17 11314
spec 11287 112 11315
spec 11273 1 11316
spec 11260 5 11317
mp 11249 11318 1456
mp 573 11319 1456
mp 570 11320 1456
mp 108 11245 11321
= 1198 1272
imp 11323 89
all 11324
imp 11325 89
= 11236 512
= 11239 512
imp 11328 264
imp 11327 11329
imp 11326 11330
= 1935 1936
imp 11332 89
all 11333
imp 11334 89
+ 9860 364
= 11336 519
+ 11267 127
= 11338 519
imp 11339 204
imp 11337 11340
imp 11335 11341
all 11342
= 2013 2014
imp 11344 89
all 11345
imp 11346 89
+ 10064 512
= 11348 690
imp 11349 11283
imp 11347 11350
all 11351
all 11352
spec 11303 112 11314
spec 11353 17 11354
spec 11343 5 11355
spec 11331 1 11356
mp 567 11357 1456
mp 570 11358 1456
mp 573 11359 1456
mp 204 11322 11360
subst 2623 5 1 11361 2739
subst 2751 1 5 11362 2854
refl 11223
law 11364
subst 11241 5 1 11363 11365
= 1 11254
refl 572
law 11368
subst 11367 572 364 1456 11369
subst 4590 572 11223 11366 11370
subst 11237 364 11223 11371 1456
mp 11224 11234 11372
mp 11222 1456 11373
intro 11374
gen 11375
mp 11221 1456 11376
intro 11377
dne 11378
mp 37 1456 11379
intro 11380
gen 11381
mp 590 1456 11382
intro 11383
dne 11384
intro 11385
mp 598 1456 1456
intro 11387
intro 11388
mp 600 1456 11389
intro 11390
dne 11391
mp 598 11386 11392
intro 11393
mp 287 1456 1456
intro 11395
intro 11396
mp 600 1456 11397
intro 11398
dne 11399
mp 287 11394 11400
intro 11401
mp 601 11402 1456
intro 11403
mp 591 1456 1456
intro 11405
intro 11406
mp 593 1456 11407
intro 11408
dne 11409
mp 591 11404 11410
intro 11411
mp 586 1456 1456
intro 11413
intro 11414
mp 593 1456 11415
intro 11416
dne 11417
mp 586 11412 11418
intro 11419
mp 594 11420 1456
intro 11421
intro 11422
gen 11423
gen 11424
gen 11425
gen 11426
mp 607 11219 11427
intro 11428
s 11236
+ 11430 1
= 11431 11236
imp 11432 89
all 11433
imp 11434 89
spec 181 569 1456
+ 11254 1
= 11437 11236
imp 11438 89
all 11439
imp 11440 89
= 11431 11254
imp 11442 89
all 11443
imp 11444 89
* 1272 112
+ 11446 364
s 11447
+ 11448 1
* 1272 17
+ 11450 127
= 11449 11451
imp 11452 89
all 11453
imp 11454 89
+ 11451 1
= 11456 5
imp 11457 89
all 11458
imp 11459 89
= 11449 5
imp 11461 89
all 11462
imp 11463 89
imp 11460 11464
imp 11455 11465
* 1936 127
+ 11467 512
s 11468
+ 11469 1
= 11470 17
imp 11471 89
all 11472
imp 11473 89
= 11470 5
imp 11475 89
all 11476
imp 11477 89
imp 108 11478
imp 11474 11479
all 11480
s 569
spec 125 11482 1456
spec 11481 572 11483
spec 11466 569 11484
+ 11235 563
+ 11486 1
= 11487 11254
imp 11488 89
all 11489
imp 11490 89
= 11431 11486
imp 11492 89
all 11493
imp 11494 89
+ 11446 1272
= 11449 11496
imp 11497 89
all 11498
imp 11499 89
+ 11496 1
= 11501 5
imp 11502 89
all 11503
imp 11504 89
imp 11505 11464
imp 11500 11506
+ 568 561
spec 11481 11508 11483
spec 11507 572 11509
+ 11235 561
+ 11511 1
= 11512 11486
imp 11513 89
all 11514
imp 11515 89
= 11431 11511
imp 11517 89
all 11518
imp 11519 89
+ 11446 563
= 11449 11521
imp 11522 89
all 11523
imp 11524 89
+ 11521 1
= 11526 5
imp 11527 89
all 11528
imp 11529 89
imp 11530 11464
imp 11525 11531
+ 568 283
spec 11481 11533 11483
spec 11532 11508 11534
= 11482 11533
= 11430 1
imp 11537 11464
spec 110 11482 1456
spec 11538 11533 11539
= 1 11511
addS 568 112
law 11542
refl 11533
law 11544
subst 11541 11533 11482 11543 11545
mp 11536 11540 11546
mp 11520 11535 11547
+ 11235 1
= 11549 11235
imp 11550 89
all 11551
imp 11552 89
+ 11446 1
= 11554 11446
imp 11555 89
all 11556
imp 11557 89
= 1198 5
imp 11559 89
all 11560
imp 11561 89
+ 11446 5
= 11526 11563
imp 11564 89
all 11565
imp 11566 89
imp 11562 11567
imp 11558 11568
+ 11467 1
= 11570 11467
imp 11571 89
all 11572
imp 11573 89
+ 11467 17
+ 11575 1
+ 11467 5
= 11576 11577
imp 11578 89
all 11579
imp 11580 89
imp 108 11581
imp 11574 11582
all 11583
* 2014 364
+ 11585 1
= 11586 112
imp 11587 89
all 11588
imp 11589 89
+ 11585 17
+ 11591 1
= 11592 135
imp 11593 89
all 11594
imp 11595 89
imp 108 11596
imp 11590 11597
all 11598
all 11599
spec 144 568 1456
spec 11600 568 11601
spec 11584 283 11602
spec 11569 561 11603
spec 92 568 1456
mp 11553 11604 11605
mp 567 11606 1456
mp 11516 11548 11607
mp 11495 11510 11608
+ 9694 1
= 11610 11254
imp 11611 89
all 11612
imp 11613 89
= 11487 9694
imp 11615 89
all 11616
imp 11617 89
= 11501 11450
imp 11619 89
all 11620
imp 11621 89
+ 11450 1
= 11623 5
imp 11624 89
all 11625
imp 11626 89
imp 11627 11505
imp 11622 11628
+ 11467 1936
+ 11630 1
= 11631 17
imp 11632 89
all 11633
imp 11634 89
= 11631 5
imp 11636 89
all 11637
imp 11638 89
imp 108 11639
imp 11635 11640
all 11641
spec 125 11508 1456
spec 11642 571 11643
spec 11629 572 11644
* 563 168
+ 11646 1
= 11647 9694
imp 11648 89
all 11649
imp 11650 89
= 11487 11646
imp 11652 89
all 11653
imp 11654 89
* 1272 283
= 11501 11656
imp 11657 89
all 11658
imp 11659 89
+ 11656 1
= 11661 5
imp 11662 89
all 11663
imp 11664 89
imp 11665 11505
imp 11660 11666
* 561 6
spec 11642 11668 11643
spec 11667 571 11669
= 11508 11668
= 11486 1
imp 11672 11505
spec 110 11508 1456
spec 11673 11668 11674
= 1 11646
mulS 561 5
law 11677
refl 11668
law 11679
subst 11676 11668 11508 11678 11680
mp 11671 11675 11681
mp 11655 11670 11682
= 1198 563
imp 11684 89
all 11685
imp 11686 89
= 1935 1272
imp 11688 89
all 11689
imp 11690 89
= 11661 9860
imp 11692 89
all 11693
imp 11694 89
imp 10353 11695
imp 11691 11696
= 2013 1936
imp 11698 89
all 11699
imp 11700 89
* 1936 17
+ 11702 1
= 11703 10064
imp 11704 89
all 11705
imp 11706 89
imp 108 11707
imp 11701 11708
all 11709
= 4274 112
imp 11711 89
all 11712
imp 11713 89
* 2014 17
+ 11715 1
= 11716 148
imp 11717 89
all 11718
imp 11719 89
imp 108 11720
imp 11714 11721
all 11722
all 11723
spec 157 561 1456
spec 11724 561 11725
spec 11710 6 11726
spec 11697 1 11727
spec 92 561 1456
mp 11687 11728 11729
mp 186 11730 1456
mp 11651 11683 11731
mp 11618 11645 11732
= 572 572
spec 11612 17 1456
mp 11734 11735 11369
intro 11736
mp 11614 11733 11737
mp 11491 11609 11738
mp 11445 11485 11739
= 572 569
= 11254 1
imp 11742 11460
spec 110 572 1456
spec 11743 569 11744
= 1 11236
refl 569
law 11747
subst 11746 569 364 1456 11748
subst 11742 364 569 11749 1456
mp 11741 11745 11750
mp 11441 11740 11751
mp 11435 11436 11752
intro 11753
imp 204 89
spec 559 1 1456
spec 558 5 11756
mp 11755 11757 1456
mp 186 11754 11758
intro 11759
dne 11760
intro 11761
intro 11762
intro 11763
gen 11764
gen 11765
gen 11766
gen 11767
gen 11768
gen 11769
mp 582 11429 11770
intro 11771
imp 2751 89
spec 210 1 1456
spec 209 5 11774
imp 272 264
spec 206 5 1456
spec 11776 1 11777
mp 200 11778 1456
mp 204 11775 11779
imp 2651 121
spec 110 5 1456
spec 11781 1 11782
subst 2751 1 5 1456 2854
mp 104 11783 11784
mp 108 1456 11785
intro 11786
mp 11773 11780 11787
intro 11788
gen 11789
gen 11790
mp 560 11772 11791
intro 11792
+ 5 317
= 11794 127
spec 10601 317 1456
* 5 428
+ 17 11797
= 11798 1
= 25 42
spec 15 5 1456
spec 11800 317 11801
subst 11799 318 127 11194 11802
mp 11795 11796 11803
intro 11804
mp 10603 1456 11805
intro 11806
gen 11807
mp 321 11186 11808
intro 11809
dne 11810
intro 11811
gen 11812
gen 11813
gen 11814
gen 11815
mp 557 11793 11816
intro 11817
= 7 127
imp 11819 89
all 11820
imp 11821 89
* 6 364
s 11823
* 11824 1
* 10434 17
s 11826
= 11825 11827
imp 11828 89
all 11829
imp 11830 89
imp 11822 11831
all 11832
imp 11833 89
all 11834
imp 204 368
imp 229 11836
all 11837
* 6 512
s 11839
* 11840 1
* 10126 17
s 11842
= 11841 11843
imp 11844 89
all 11845
imp 11846 89
imp 423 11847
all 11848
imp 11849 89
all 11850
imp 11851 89
imp 11838 11852
imp 359 11853
spec 442 17 1456
spec 11854 5 11855
mp 493 11856 1456
mp 500 11857 1456
+ 10439 112
= 5 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 11053 11864
imp 11865 89
imp 699 10006
imp 683 11867
all 11868
all 11869
imp 11870 89
imp 11866 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
s 11188
* 427 364
+ 11878 17
* 11877 11879
+ 364 11880
= 11881 462
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 460 11886
imp 11887 89
* 1184 112
s 11889
* 1183 519
+ 11891 127
* 11890 11892
+ 519 11893
= 11894 521
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 518 11899
imp 11900 89
imp 528 11901
imp 511 11902
all 11903
all 11904
imp 11905 89
imp 11888 11906
imp 11907 89
s 308
* 302 127
+ 11910 5
* 11909 11911
+ 127 11912
spec 11874 11913 1456
= 25 427
imp 11915 89
all 11916
imp 11917 89
imp 121 10784
spec 175 5 1456
spec 11919 302 11920
= 128 427
imp 11922 89
all 11923
imp 11924 89
= 25 127
imp 11926 89
all 11927
imp 11928 89
= 113 364
imp 11930 89
all 11931
imp 11932 89
imp 9750 121
imp 11933 11934
= 128 17
imp 11936 89
all 11937
imp 11938 89
imp 108 635
imp 11939 11940
all 11941
spec 125 5 1456
spec 11942 112 11943
spec 11935 302 11944
mp 11929 11945 1456
* 51 127
+ 11947 1
= 11948 427
imp 11949 89
all 11950
imp 11951 89
= 128 11947
imp 11953 89
all 11954
imp 11955 89
* 51 364
= 2171 11957
imp 11958 89
all 11959
imp 11960 89
+ 11957 1
= 11962 5
imp 11963 89
all 11964
imp 11965 89
imp 11966 9750
imp 11961 11967
= 8394 17
imp 11969 89
all 11970
imp 11971 89
imp 108 9761
imp 11972 11973
all 11974
* 51 112
spec 125 112 1456
spec 11975 11976 11977
spec 11968 302 11978
= 112 11976
imp 2381 9750
spec 110 112 1456
spec 11981 11976 11982
= 1 11947
spec 56 112 1456
refl 11976
law 11986
subst 11984 11976 112 11985 11987
mp 11980 11983 11988
mp 11956 11979 11989
= 128 127
imp 11991 89
all 11992
imp 11993 89
= 216 283
imp 11995 89
all 11996
imp 11997 89
= 216 561
imp 11999 89
all 12000
imp 12001 89
= 11962 568
imp 12003 89
all 12004
imp 12005 89
imp 9750 12006
imp 12002 12007
= 216 563
imp 12009 89
all 12010
imp 12011 89
* 51 17
+ 12013 1
= 12014 9694
imp 12015 89
all 12016
imp 12017 89
imp 108 12018
imp 12012 12019
all 12020
= 12014 148
imp 12022 89
all 12023
imp 12024 89
imp 108 12025
imp 493 12026
all 12027
all 12028
spec 157 51 1456
spec 12029 168 12030
spec 12021 112 12031
spec 12008 112 12032
spec 220 17 1456
mp 11998 12033 12034
spec 92 112 1456
mp 11994 12035 12036
mp 11952 11990 12037
mp 11925 11946 12038
mp 11918 11921 12039
mp 460 1456 12040
* 1 11911
+ 12042 127
* 12043 303
+ 12044 5
= 11913 12045
spec 11883 12043 1456
s 470
* 12048 11879
+ 364 12049
* 1 11879
+ 12051 364
* 12052 428
+ 12053 17
= 12050 12054
s 11054
* 10433 512
+ 12057 5
* 12056 12058
+ 512 12059
* 1 12058
+ 12061 512
* 12062 10434
+ 12063 5
= 12060 12064
all 12065
s 11077
* 1183 17
+ 12068 5
* 12067 12069
+ 17 12070
* 1 12069
+ 12072 17
* 12073 1184
+ 12074 5
= 12071 12075
all 12076
all 12077
spec 455 302 1456
spec 12078 127 12079
spec 12066 5 12080
spec 12055 1 12081
mp 12046 12047 12082
intro 12083
mp 11885 12041 12084
intro 12085
mp 11888 1456 12086
= 11128 11893
imp 12088 89
all 12089
imp 12090 89
= 690 10525
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 10523 12096
imp 12097 89
* 10519 1
= 12099 5
imp 12100 89
all 12101
imp 12102 89
+ 690 5
= 12104 10525
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 10523 12109
imp 12110 89
imp 12103 12111
imp 12098 12112
+ 12057 112
* 11827 12114
* 561 690
s 12116
= 169 12117
imp 12118 89
all 12119
imp 12120 89
* 1 12117
+ 12122 17
= 949 12123
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 12121 12128
imp 12129 89
* 12117 1
= 12131 5
imp 12132 89
all 12133
imp 12134 89
+ 949 5
= 12136 12123
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12121 12141
imp 12142 89
imp 12135 12143
imp 12130 12144
all 12145
= 169 10163
imp 12147 89
all 12148
imp 12149 89
+ 10168 17
= 951 12151
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 12150 12156
imp 12157 89
* 10163 1
= 12159 5
imp 12160 89
all 12161
imp 12162 89
+ 951 5
= 12164 12151
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 12150 12169
imp 12170 89
imp 12163 12171
imp 12158 12172
all 12173
all 12174
= 1002 462
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 460 12180
imp 12181 89
+ 1002 5
= 12183 462
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 460 12188
imp 12189 89
imp 474 12190
imp 12182 12191
all 12192
all 12193
all 12194
spec 488 512 1456
spec 12195 364 12196
spec 12175 5 12197
spec 12146 1 12198
spec 12113 12115 12199
mp 528 12200 1456
= 11128 11890
imp 12202 89
all 12203
imp 12204 89
* 1906 127
s 12206
= 12099 12207
imp 12208 89
all 12209
imp 12210 89
* 12207 5
= 12099 12212
imp 12213 89
all 12214
imp 12215 89
imp 12211 12216
= 12131 17
imp 12218 89
all 12219
imp 12220 89
= 12131 69
imp 12222 89
all 12223
imp 12224 89
imp 12221 12225
all 12226
spec 249 11824 1456
spec 12227 11827 12228
spec 12217 12114 12229
* 6 519
s 12231
* 12232 1
= 12233 12207
imp 12234 89
all 12235
imp 12236 89
imp 2191 12237
spec 12238 5 1456
mp 511 12239 1456
mp 12205 12230 12240
mp 12091 12201 12241
intro 12242
intro 12243
gen 12244
gen 12245
mp 11905 12087 12246
intro 12247
mp 11908 11914 12248
intro 12249
mp 11876 1456 12250
intro 12251
gen 12252
mp 11835 11858 12253
intro 12254
dne 12255
intro 12256
intro 12257
intro 12258
gen 12259
gen 12260
gen 12261
gen 12262
mp 552 11818 12263
intro 12264
mp 460 1456 1456
intro 12266
intro 12267
mp 468 1456 12268
intro 12269
dne 12270
mp 460 1456 12271
mp 466 1456 1456
intro 12273
intro 12274
mp 468 1456 12275
intro 12276
dne 12277
= 1488 11859
imp 12279 89
all 12280
imp 12281 89
= 11054 17
imp 12283 89
all 12284
+ 1189 127
= 1751 12286
imp 12287 89
all 12288
imp 12289 89
* 8 10434
+ 12291 112
= 1488 12292
spec 12288 8 1456
* 18 1184
+ 12295 127
= 1667 12296
* 5 10434
+ 12298 112
subst 4412 512 12299 1456 4537
* 17 1184
+ 12301 127
+ 12302 1
= 12303 12296
* 1184 5
= 1 12305
refl 11054
law 12307
subst 12306 11054 17 1456 12308
subst 2484 17 11054 12309 2612
+ 12302 12305
= 12311 1
* 1 6728
* 5 6728
+ 5431 112
+ 12314 12315
+ 5 12316
+ 6661 12317
+ 12313 12318
+ 1 12319
= 1 12296
= 12296 1
+ 12314 5431
+ 5 12323
+ 6661 12324
+ 12313 12325
+ 1 12326
+ 12327 112
* 5 7187
* 17 7187
+ 12330 5432
+ 17 12331
+ 5691 12332
+ 12329 12333
+ 5 12334
+ 12335 127
= 12336 1
+ 12326 112
+ 1 12338
+ 12334 127
+ 5 12340
= 12341 8
= 12340 1
+ 12325 112
+ 12313 12344
+ 12333 127
+ 12329 12346
+ 12329 1
= 12347 12348
= 12346 1
+ 12324 112
+ 6661 12351
+ 12332 127
+ 5691 12353
= 12354 7408
= 12353 1
+ 12323 112
+ 5 12357
+ 12331 127
+ 17 12359
= 12360 25
+ 12331 1
+ 12330 5473
= 12362 12363
* 512 519
* 112 12365
+ 12366 5
+ 12367 1
+ 12366 8
= 12368 12369
all 12370
spec 23 12314 1456
spec 12371 5431 12372
spec 12364 112 12373
refl 12358
law 12375
subst 12361 12357 12316 12374 12376
+ 12332 1
+ 17 12362
= 12378 12379
spec 8410 12323 8411
spec 12380 112 12381
subst 12356 12358 12317 12377 12382
refl 12352
law 12384
subst 12355 12351 12317 12383 12385
+ 12333 1
+ 5691 12378
= 12387 12388
spec 7540 12324 7541
spec 12389 112 12390
subst 12350 12352 12318 12386 12391
refl 12345
law 12393
subst 12349 12344 12318 12392 12394
+ 12334 1
+ 12329 12387
= 12396 12397
* 17 12365
+ 12399 5
+ 12400 1
+ 12399 8
= 12401 12402
all 12403
spec 23 12313 1456
spec 12404 12325 12405
spec 12398 112 12406
subst 12343 12345 12319 12395 12407
refl 12339
law 12409
subst 12342 12338 12319 12408 12410
+ 12335 1
+ 5 12396
= 12412 12413
spec 22 12326 5806
spec 12414 112 12415
subst 12337 12339 12320 12411 12416
= 12296 1668
= 12295 1
+ 6728 364
+ 51 12420
* 13 12421
+ 7187 512
+ 51 12423
* 1681 12424
= 12425 1
+ 12313 6661
+ 1 12427
+ 12428 12324
+ 12329 5691
+ 5 12430
+ 12431 12332
= 12432 1
+ 12427 12324
+ 1 12434
+ 12430 12332
+ 5 12436
= 12437 8
+ 12430 1
+ 12329 7408
= 12439 12440
spec 12404 6661 12405
spec 12441 12324 12442
refl 12435
law 12444
subst 12438 12434 12326 12443 12445
+ 12431 1
+ 5 12439
= 12447 12448
spec 22 12427 5806
spec 12449 12324 12450
subst 12433 12435 12327 12446 12451
* 1 12421
* 5 12421
+ 12453 12454
* 5 12424
* 17 12424
+ 12456 12457
= 12458 1
+ 12428 12454
+ 12431 12457
= 12461 12447
= 12457 1
* 5 51
* 5 12420
+ 12464 12465
* 17 51
* 17 12423
+ 12467 12468
= 12469 1
+ 5 12465
+ 17 12468
= 12472 25
* 17 7189
+ 12330 70
= 12474 12475
* 112 8
+ 148 238
= 12477 12478
all 12479
spec 74 5 1456
spec 12480 6728 12481
spec 12476 364 12482
refl 12471
law 12484
subst 12473 12465 12323 12483 12485
+ 1 12468
= 12469 12487
spec 53 5 1456
refl 12466
law 12490
subst 12488 12464 5 12489 12491
subst 12470 12471 12324 12486 12492
* 17 216
+ 12467 70
= 12494 12495
spec 12480 51 12481
spec 12496 12420 12497
subst 12463 12466 12324 12493 12498
refl 12460
law 12500
subst 12462 12454 12324 12499 12501
+ 1 12457
= 12458 12503
= 12456 1
* 1 12420
+ 52 12506
* 5 12423
+ 12464 12508
= 12509 1
+ 1 12506
+ 5 12508
= 12512 8
* 5 7189
+ 12329 59
= 12514 12515
spec 74 1 1456
spec 73 6728 12517
spec 12516 364 12518
refl 12511
law 12520
subst 12513 12506 12427 12519 12521
+ 1 12508
= 12509 12523
spec 53 1 1456
refl 12507
law 12526
subst 12524 52 1 12525 12527
subst 12510 12511 12428 12522 12528
* 5 216
+ 12464 59
= 12530 12531
spec 73 51 12517
spec 12532 12420 12533
subst 12505 12507 12428 12529 12534
refl 12455
law 12536
subst 12504 12453 12428 12535 12537
subst 12459 12460 12429 12502 12538
* 1681 1
+ 59 70
= 12540 12541
spec 80 1 1456
spec 79 5 12543
spec 12542 12421 12544
subst 12426 12455 12429 12539 12545
subst 12426 12429 12327 12452 12546
* 13 10434
* 1681 1184
= 12549 12540
= 1184 1
+ 12420 51
+ 12423 51
= 12553 1
+ 51 364
+ 6728 12555
+ 7187 216
+ 51 7189
= 12557 12558
+ 12365 8
+ 12365 1
+ 5 12561
= 12560 12562
all 12563
spec 34 6728 1456
spec 12564 51 12565
spec 12559 364 12566
+ 364 51
+ 6728 12568
+ 512 51
+ 7187 12570
= 12571 7189
spec 8540 51 8541
refl 12569
law 12574
subst 12572 12568 12555 12573 12575
+ 12423 1
+ 7187 8394
= 12577 12578
+ 12365 5
+ 12580 1
= 12581 12560
all 12582
spec 23 6728 1456
spec 12583 364 12584
spec 12579 51 12585
subst 12554 12569 12556 12576 12586
subst 12554 12556 12421 12567 12587
s 12420
= 1 12553
+ 12420 0
s 12591
+ 12423 0
s 12593
= 12594 193
add0 12420
law 12596
refl 12592
law 12598
subst 12595 12591 12420 12597 12599
addS 12420 0
law 12601
subst 12554 12592 12589 12600 12602
refl 12552
law 12604
subst 12590 12552 12589 12603 12605
= 1184 193
= 1183 1
+ 51 127
* 12609 364
* 12555 512
= 12611 1
+ 364 6728
spec 8540 6728 8541
+ 11957 6728
+ 1123 7187
+ 1 7187
= 12616 12617
spec 56 364 1456
refl 12615
law 12620
subst 12618 11957 364 12619 12621
* 12555 1
+ 55 730
= 12623 12624
+ 51 5
* 12626 1
+ 55 59
= 12627 12628
all 12629
spec 80 51 1456
spec 12630 127 12631
spec 12625 364 12632
subst 12612 12615 12613 12622 12633
subst 12612 12613 12420 12614 12634
= 1183 5582
= 563 1
+ 127 51
spec 8207 51 8208
= 1 12568
= 12568 1
s 1422
s 1420
= 12643 193
add0 127
law 12645
refl 12642
law 12647
subst 12644 1422 127 12646 12648
addS 127 0
law 12650
subst 12641 12642 561 12649 12651
refl 12638
law 12653
subst 12640 12638 561 12652 12654
subst 12637 12638 12609 12639 12655
refl 10433
law 12657
subst 12636 561 12609 12656 12658
subst 12608 12610 12420 12635 12659
refl 10434
law 12661
subst 12607 10433 12420 12660 12662
subst 12551 12589 12552 12606 12663
subst 12551 12552 12421 12588 12664
refl 12548
law 12666
subst 12550 10434 12421 12665 12667
= 12295 1189
spec 11800 1 11801
refl 12291
law 12671
subst 12669 8 13 12670 12672
subst 12419 12548 12422 12668 12673
subst 12419 12422 12327 12547 12674
refl 12292
law 12676
subst 12418 12291 12327 12675 12677
subst 12322 12328 12320 12417 12678
subst 12321 12292 12320 12679 12677
+ 12317 12428
+ 5432 127
+ 12330 12682
+ 17 12683
+ 12684 12431
= 12685 1
+ 6661 12316
+ 12313 12687
+ 1 12688
+ 5 12689
+ 5691 12683
+ 12329 12691
+ 5 12692
+ 17 12693
= 12694 1
+ 5 12688
+ 1 12696
+ 17 12692
+ 5 12698
= 12699 8
= 12698 1
+ 5 12687
+ 12313 12702
+ 17 12691
+ 12329 12704
= 12705 12348
+ 17 7408
+ 5691 25
= 12707 12708
all 8586
spec 34 5 1456
spec 12710 6661 12711
spec 12709 12316 12712
refl 12703
law 12714
subst 12706 12702 12318 12713 12715
+ 17 12348
+ 12329 25
= 12717 12718
spec 12710 12313 12711
spec 12719 12687 12720
subst 12701 12703 12319 12716 12721
refl 12697
law 12723
subst 12700 12696 12319 12722 12724
spec 12710 1 12711
spec 32 12688 12726
subst 12695 12697 12320 12725 12727
+ 12316 12428
+ 5 12729
+ 12683 12431
+ 17 12731
= 12732 25
= 12731 1
+ 6661 12315
+ 12313 12735
+ 1 12736
+ 12314 12737
+ 5691 12682
+ 12329 12739
+ 5 12740
+ 12330 12741
= 12742 1
+ 12314 12736
+ 1 12744
+ 12330 12740
+ 5 12746
= 12747 8
= 12746 1
+ 12314 12735
+ 12313 12750
+ 12330 12739
+ 12329 12752
= 12753 12348
+ 12330 7408
+ 12330 1
+ 5691 12756
= 12755 12757
+ 12366 1
+ 5 12759
= 12369 12760
all 12761
spec 34 12314 1456
spec 12762 6661 12763
spec 12758 12315 12764
refl 12751
law 12766
subst 12754 12750 12687 12765 12767
+ 12330 12348
+ 12329 12756
= 12769 12770
spec 12762 12313 12763
spec 12771 12735 12772
subst 12749 12751 12688 12768 12773
refl 12745
law 12775
subst 12748 12744 12688 12774 12776
+ 12330 8
+ 5 12756
= 12778 12779
spec 12762 1 12763
spec 12780 12736 12781
subst 12743 12745 12689 12777 12782
+ 12315 12428
+ 12314 12784
+ 12682 12431
+ 12330 12786
= 12787 12756
= 12786 1
+ 12313 8085
+ 1 12790
+ 5431 12791
+ 12329 8087
+ 5 12793
+ 5432 12794
= 12795 1
+ 5431 12790
+ 1 12797
+ 5432 12793
+ 5 12799
= 12800 8
= 12799 1
+ 5431 8085
+ 12313 12803
+ 5432 8087
+ 12329 12805
= 12806 12348
+ 5432 7408
+ 5691 5473
= 12808 12809
spec 7259 6661 7260
spec 12810 112 12811
refl 12804
law 12813
subst 12807 12803 12735 12812 12814
+ 5432 12348
+ 12329 5473
= 12816 12817
spec 7259 12313 7260
spec 12818 8085 12819
subst 12802 12804 12736 12815 12820
refl 12798
law 12822
subst 12801 12797 12736 12821 12823
+ 5432 8
+ 5 5473
= 12825 12826
spec 7259 1 7260
spec 12827 12790 12828
subst 12796 12798 12737 12824 12829
+ 112 12428
+ 5431 12831
+ 127 12431
+ 5432 12833
= 12834 5473
= 12833 1
+ 112 12427
+ 1 12837
+ 127 12430
+ 5 12839
= 12840 8
= 12839 1
+ 12313 8138
+ 12329 8949
= 12844 12348
refl 12843
law 12846
subst 12845 8138 8085 8139 12847
+ 127 12348
+ 12329 128
= 12849 12850
spec 8451 12313 8452
spec 12851 6661 12852
subst 12842 12843 12790 12848 12853
refl 12838
law 12855
subst 12841 12837 12790 12854 12856
spec 8451 1 8452
spec 8589 12427 12858
subst 12836 12838 12791 12857 12859
refl 12832
law 12861
subst 12835 12831 12791 12860 12862
+ 12682 1
+ 5432 128
= 12864 12865
spec 7277 112 7278
spec 12866 12428 12867
subst 12789 12832 12792 12863 12868
subst 12789 12792 12737 12830 12869
refl 12785
law 12871
subst 12788 12784 12737 12870 12872
+ 12683 1
+ 12330 12864
= 12874 12875
spec 12371 12315 12372
spec 12876 12428 12877
subst 12734 12785 12738 12873 12878
subst 12734 12738 12689 12783 12879
refl 12730
law 12881
subst 12733 12729 12689 12880 12882
+ 12684 1
+ 17 12874
= 12884 12885
spec 8410 12316 8411
spec 12886 12428 12887
subst 12686 12730 12690 12883 12888
subst 12686 12690 12320 12728 12889
+ 12317 11054
+ 12684 12305
= 12892 12884
= 12305 1
* 12421 1
* 12424 5
= 12896 1
* 12420 1
+ 55 12898
* 51 5
* 12423 5
+ 12900 12901
= 12902 1
+ 1 12898
+ 5 12901
= 12905 8
= 12901 1
* 6728 1
+ 12908 730
* 7187 5
+ 12910 797
= 12911 1
+ 12313 730
+ 12329 797
= 12914 12348
refl 12913
law 12916
subst 12915 730 6661 7483 12917
= 12911 7487
= 12910 1
* 127 6661
* 364 5691
= 12922 1
* 7127 364
* 5431 1
* 5 730
= 12925 12926
spec 85 127 8047
spec 12927 364 12928
* 896 364
* 728 512
= 12931 5582
refl 12930
law 12933
subst 12932 896 7127 7223 12934
= 1 12931
* 728 1
* 364 59
= 12937 12938
all 8060
spec 86 127 1456
spec 12940 1 12941
spec 12939 364 12942
subst 12936 12930 12921 12943 12934
subst 12923 12930 12924 12935 12944
subst 12923 12924 12313 12929 12945
* 127 730
* 364 797
= 12948 730
refl 12947
law 12950
subst 12949 730 6661 7483 12951
* 7187 1
* 364 799
= 12953 12954
spec 12940 364 12941
spec 12955 1 12956
subst 12920 12947 12921 12952 12957
subst 12920 12921 12313 12946 12958
refl 12909
law 12960
subst 12919 12908 12313 12959 12961
subst 12912 12913 12427 12918 12962
* 12423 1
+ 12953 799
= 12964 12965
* 12580 1
* 12365 1
+ 12968 59
= 12967 12969
all 12970
spec 80 6728 1456
spec 12971 364 12972
spec 12966 1 12973
subst 12907 12909 12427 12963 12974
refl 12904
law 12976
subst 12906 12898 12427 12975 12977
+ 1 12901
= 12902 12979
spec 56 1 1456
refl 12899
law 12982
subst 12980 55 1 12981 12983
subst 12903 12904 12428 12978 12984
* 12424 1
+ 55 12964
= 12986 12987
spec 12630 12420 12631
spec 12988 1 12989
subst 12897 12899 12428 12985 12990
= 12305 64
subst 12992 10434 12421 12665 12308
subst 12894 12895 12428 12991 12993
refl 12891
law 12995
subst 12893 11054 12428 12994 12996
+ 1 12305
= 12311 12998
= 12302 1
= 12302 1668
= 12301 1
= 12301 70
refl 12298
law 13004
subst 13003 10434 12421 12665 13005
subst 13002 12454 12324 12499 13006
refl 12299
law 13008
subst 13001 12298 12324 13007 13009
subst 13000 12351 12317 12383 13010
+ 12299 11054
refl 13012
law 13013
subst 12999 12299 12317 13011 13014
subst 12312 12891 12681 12997 13015
subst 12312 12681 12320 12890 13016
subst 12312 12320 12292 12680 13017
subst 12304 11054 17 12310 13018
subst 12297 12299 512 12300 13019
mp 12293 12294 13020
intro 13021
mp 12290 1456 13022
intro 13023
gen 13024
mp 12285 1456 13025
intro 13026
dne 13027
mp 12282 1456 13028
intro 13029
gen 13030
mp 465 12278 13031
intro 13032
dne 13033
mp 479 12272 13034
intro 13035
intro 13036
intro 13037
gen 13038
gen 13039
gen 13040
gen 13041
gen 13042
mp 489 12265 13043
intro 13044
+ 6466 17
* 666 13046
+ 112 13047
= 13048 1
* 1 8034
* 1 880
* 112 112
* 17 13052
* 1 13053
+ 17 880
+ 5 13055
+ 13054 13056
+ 13051 13057
+ 13050 13058
+ 64 13059
* 5 13046
+ 13061 112
* 13062 561
+ 13063 17
= 1 13064
= 13064 1
+ 13054 13055
+ 13051 13067
+ 13050 13068
+ 64 13069
+ 13070 5
* 5 878
* 5 6724
* 127 127
* 112 13074
* 5 13075
+ 112 6724
+ 13076 13077
+ 13073 13078
+ 13072 13079
+ 8170 13080
+ 13081 17
= 13082 1
+ 13069 5
+ 64 13084
+ 13080 17
+ 8170 13086
+ 8170 1
= 13087 13088
= 13086 1
+ 13068 5
+ 13050 13091
+ 13079 17
+ 13072 13093
+ 13072 1
= 13094 13095
= 13093 1
+ 13067 5
+ 13051 13098
+ 13078 17
+ 13073 13100
+ 13073 1
= 13101 13102
= 13100 1
+ 13055 5
+ 13054 13105
+ 13077 17
+ 13076 13107
+ 13076 1
= 13108 13109
= 13107 1
+ 5 880
+ 17 13112
+ 112 25
+ 17 113
= 13114 13115
spec 8590 5 8591
spec 13116 880 13117
+ 880 5
+ 17 13119
+ 6724 17
+ 112 13121
= 13122 113
spec 8027 5 8028
refl 13120
law 13125
subst 13123 13119 13112 13124 13126
+ 13077 1
+ 112 8025
= 13128 13129
spec 8616 880 8617
spec 13130 5 13131
subst 13111 13120 13113 13127 13132
subst 13111 13113 13056 13118 13133
refl 13106
law 13135
subst 13110 13105 13056 13134 13136
+ 13078 1
+ 13076 13128
= 13138 13139
* 364 364
* 127 13141
* 17 13142
+ 13143 5
+ 13144 1
+ 13143 8
= 13145 13146
all 13147
spec 23 13054 1456
spec 13148 13055 13149
spec 13140 5 13150
subst 13104 13106 13057 13137 13151
refl 13099
law 13153
subst 13103 13098 13057 13152 13154
+ 13079 1
+ 13073 13138
= 13156 13157
* 17 6728
+ 13159 5
+ 13160 1
+ 13159 8
= 13161 13162
all 13163
spec 23 13051 1456
spec 13164 13067 13165
spec 13158 5 13166
subst 13097 13099 13058 13155 13167
refl 13092
law 13169
subst 13096 13091 13058 13168 13170
+ 13080 1
+ 13072 13156
= 13172 13173
* 17 6576
+ 13175 5
+ 13176 1
+ 13175 8
= 13177 13178
all 13179
spec 23 13050 1456
spec 13180 13068 13181
spec 13174 5 13182
subst 13090 13092 13059 13171 13183
refl 13085
law 13185
subst 13089 13084 13059 13184 13186
+ 13081 1
+ 8170 13172
= 13188 13189
+ 13119 1
+ 880 8
= 13191 13192
all 13193
spec 23 64 1456
spec 13194 13069 13195
spec 13190 5 13196
subst 13083 13085 13060 13187 13197
= 13064 42
= 13063 1
+ 13051 17
+ 64 13201
+ 51 112
* 13202 13203
+ 13073 112
+ 8170 13205
* 13206 12609
= 13207 1
+ 64 13050
+ 13209 13068
+ 8170 13072
+ 13211 1
+ 8170 13095
= 13212 13213
spec 13194 13050 13195
spec 13214 13068 13215
* 64 13203
* 13201 13203
+ 13217 13218
* 8170 12609
* 13205 12609
+ 13220 13221
= 13222 1
+ 13209 13218
+ 13211 13221
= 13225 13212
= 13221 1
+ 13051 13054
+ 13228 13055
+ 13073 13076
+ 13230 1
+ 13073 13109
= 13231 13232
spec 13164 13054 13165
spec 13233 13055 13234
* 13051 13203
* 17 13203
+ 13236 13237
* 13073 12609
* 112 12609
+ 13239 13240
= 13241 1
+ 13228 13237
+ 13230 13240
= 13244 13231
= 13240 1
+ 12467 880
* 112 51
+ 13248 6724
= 13249 8026
spec 53 17 1456
refl 13247
law 13252
subst 13250 12467 17 13251 13253
* 112 216
+ 13248 238
= 13255 13256
spec 8131 51 8132
spec 13257 112 13258
subst 13246 13247 13055 13254 13259
refl 13243
law 13261
subst 13245 13237 13055 13260 13262
+ 1 13240
= 13241 13264
= 13239 1
* 13051 51
* 13051 112
+ 13267 13268
* 13073 51
* 13073 127
+ 13270 13271
= 13272 1
+ 13051 13268
+ 13073 13271
= 13275 13102
= 13271 1
* 880 112
* 1 13278
* 6724 127
* 5 13280
= 13281 59
* 6724 1
* 112 896
= 13283 13284
spec 8115 112 8116
spec 13285 112 13286
refl 13279
law 13288
subst 13282 13278 13053 13287 13289
* 13073 1
* 5 13283
= 13291 13292
spec 85 880 8047
spec 13293 112 13294
subst 13277 13279 13054 13290 13295
refl 13274
law 13297
subst 13276 13268 13054 13296 13298
+ 1 13271
= 13272 13300
spec 53 13051 1456
refl 13269
law 13303
subst 13301 13267 13051 13302 13304
subst 13273 13274 13228 13299 13305
* 13073 216
+ 13270 13291
= 13307 13308
* 13159 8
* 13159 5
* 13159 1
+ 13311 13312
= 13310 13313
all 13314
spec 74 13051 1456
spec 13315 51 13316
spec 13309 112 13317
subst 13266 13269 13228 13306 13318
refl 13238
law 13320
subst 13265 13236 13228 13319 13321
subst 13242 13243 13229 13263 13322
* 13205 1
+ 13291 238
= 13324 13325
* 13160 1
+ 13312 59
= 13327 13328
all 13329
spec 80 13051 1456
spec 13330 17 13331
spec 13326 13203 13332
subst 13227 13238 13229 13323 13333
subst 13227 13229 13068 13235 13334
refl 13224
law 13336
subst 13226 13218 13068 13335 13337
+ 1 13221
= 13222 13339
= 13220 1
* 64 51
* 64 112
+ 13342 13343
* 8170 51
* 8170 127
+ 13345 13346
= 13347 1
+ 64 13343
+ 8170 13346
= 13350 13088
* 8170 1
* 5 70
= 13352 13353
spec 85 5 8047
spec 13354 112 13355
refl 13349
law 13357
subst 13351 13343 13050 13356 13358
+ 1 13346
= 13347 13360
spec 53 64 1456
refl 13344
law 13363
subst 13361 13342 64 13362 13364
subst 13348 13349 13209 13359 13365
* 8170 216
+ 13345 13352
= 13367 13368
* 880 8
* 880 5
+ 13371 8172
= 13370 13372
all 13373
spec 74 64 1456
spec 13374 51 13375
spec 13369 112 13376
subst 13341 13344 13209 13366 13377
refl 13219
law 13379
subst 13340 13217 13209 13378 13380
subst 13223 13224 13210 13338 13381
* 13206 1
+ 13352 13324
= 13383 13384
* 13119 1
+ 8172 59
= 13386 13387
all 13388
spec 80 64 1456
spec 13389 13201 13390
spec 13385 13203 13391
subst 13208 13219 13210 13382 13392
subst 13208 13210 13070 13216 13393
* 13202 283
* 13206 561
= 13396 13383
= 561 1
+ 112 51
spec 1669 51 1670
= 1 12638
= 12638 1
s 1431
= 12642 193
add0 112
law 13405
refl 13403
law 13407
subst 13404 1431 112 13406 13408
addS 112 0
law 13410
subst 13402 13403 283 13409 13411
refl 13399
law 13413
subst 13401 13399 283 13412 13414
subst 13398 13399 13203 13400 13415
refl 13395
law 13417
subst 13397 283 13203 13416 13418
* 1 561
= 13063 13420
= 13062 1
+ 64 13051
+ 13423 17
+ 8170 13073
+ 13425 1
+ 8170 13102
= 13426 13427
spec 13194 13051 13195
spec 13428 17 13429
= 13062 1667
= 13061 1
* 1 13112
* 5 25
+ 8170 59
= 13434 13435
spec 73 5 12517
spec 13436 880 13437
= 13061 59
= 13046 1
= 13046 42
= 896 7127
spec 66 112 1456
spec 13442 17 13443
refl 445
law 13445
subst 13441 348 880 13444 13446
subst 13440 13119 13112 13124 13447
refl 448
law 13449
subst 13439 445 13112 13448 13450
subst 13432 13433 13423 13438 13451
refl 449
law 13453
subst 13431 448 13423 13452 13454
subst 13422 13424 13202 13430 13455
refl 450
law 13457
subst 13421 449 13202 13456 13458
subst 13200 13395 13204 13419 13459
subst 13200 13204 13070 13394 13460
refl 451
law 13462
subst 13199 450 13070 13461 13463
subst 13066 13071 13060 13198 13464
subst 13065 451 13060 13465 13463
+ 13054 13112
+ 13051 13467
+ 13050 13468
+ 64 13469
+ 17 13470
+ 17 6724
+ 13076 13472
+ 13073 13473
+ 13072 13474
+ 8170 13475
+ 112 13476
= 13477 1
+ 17 13469
+ 64 13479
+ 112 13475
+ 8170 13481
= 13482 13088
= 13481 1
+ 17 13468
+ 13050 13485
+ 112 13474
+ 13072 13487
= 13488 13095
= 13487 1
+ 17 13467
+ 13051 13491
+ 112 13473
+ 13073 13493
= 13494 13102
= 13493 1
+ 13054 13113
+ 112 13472
+ 13076 13498
= 13499 13109
refl 13497
law 13501
subst 13500 13113 13056 13118 13502
+ 112 13109
+ 13076 113
= 13504 13505
spec 8590 13054 8591
spec 13506 13112 13507
subst 13496 13497 13057 13503 13508
refl 13492
law 13510
subst 13495 13491 13057 13509 13511
+ 112 13102
+ 13073 113
= 13513 13514
spec 8590 13051 8591
spec 13515 13467 13516
subst 13490 13492 13058 13512 13517
refl 13486
law 13519
subst 13489 13485 13058 13518 13520
+ 112 13095
+ 13072 113
= 13522 13523
spec 8590 13050 8591
spec 13524 13468 13525
subst 13484 13486 13059 13521 13526
refl 13480
law 13528
subst 13483 13479 13059 13527 13529
+ 112 13088
+ 8170 113
= 13531 13532
spec 8590 64 8591
spec 13533 13469 13534
subst 13478 13480 13060 13530 13535
= 13048 113
= 13047 1
+ 1 8052
+ 51 13539
* 13540 13112
+ 5 7387
+ 51 13542
* 13543 13472
= 13544 1
+ 13050 13228
+ 64 13546
+ 13112 13547
+ 13072 13230
+ 8170 13549
+ 13472 13550
= 13551 1
+ 13054 880
+ 13051 13553
+ 13050 13554
+ 64 13555
+ 5 13556
+ 13076 6724
+ 13073 13558
+ 13072 13559
+ 8170 13560
+ 17 13561
= 13562 1
+ 5 13555
+ 64 13564
+ 17 13560
+ 8170 13566
= 13567 13088
= 13566 1
+ 5 13554
+ 13050 13570
+ 17 13559
+ 13072 13572
= 13573 13095
= 13572 1
+ 5 13553
+ 13051 13576
+ 17 13558
+ 13073 13578
= 13579 13102
+ 17 13109
+ 13076 25
= 13581 13582
spec 12710 13054 12711
spec 13583 880 13584
refl 13577
law 13586
subst 13580 13576 13467 13585 13587
+ 17 13102
+ 13073 25
= 13589 13590
spec 12710 13051 12711
spec 13591 13553 13592
subst 13575 13577 13468 13588 13593
refl 13571
law 13595
subst 13574 13570 13468 13594 13596
+ 17 13095
+ 13072 25
= 13598 13599
spec 12710 13050 12711
spec 13600 13554 13601
subst 13569 13571 13469 13597 13602
refl 13565
law 13604
subst 13568 13564 13469 13603 13605
+ 17 13088
+ 8170 25
= 13607 13608
spec 12710 64 12711
spec 13609 13555 13610
subst 13563 13565 13470 13606 13611
+ 880 13547
+ 5 13613
+ 6724 13550
+ 17 13615
= 13616 25
= 13615 1
+ 880 13546
+ 64 13619
+ 6724 13549
+ 8170 13621
= 13622 13088
= 13621 1
+ 880 13228
+ 13050 13625
+ 6724 13230
+ 13072 13627
= 13628 13095
= 13627 1
+ 880 13054
+ 13051 13631
+ 6724 13076
+ 13073 13633
= 13634 13102
spec 8027 13054 8028
refl 13632
law 13637
subst 13635 13631 13553 13636 13638
+ 6724 13102
+ 13073 8025
= 13640 13641
+ 6728 8
+ 5 6795
= 13643 13644
all 13645
spec 34 880 1456
spec 13646 13051 13647
spec 13642 13054 13648
subst 13630 13632 13554 13639 13649
refl 13626
law 13651
subst 13629 13625 13554 13650 13652
+ 6724 13095
+ 13072 8025
= 13654 13655
spec 13646 13050 13647
spec 13656 13228 13657
subst 13624 13626 13555 13653 13658
refl 13620
law 13660
subst 13623 13619 13555 13659 13661
+ 6724 13088
+ 8170 8025
= 13663 13664
spec 13646 64 13647
spec 13665 13546 13666
subst 13618 13620 13556 13662 13667
refl 13614
law 13669
subst 13617 13613 13556 13668 13670
+ 13472 1
+ 17 8025
= 13672 13673
spec 8410 880 8411
spec 13674 13547 13675
subst 13552 13614 13557 13671 13676
subst 13552 13557 13470 13612 13677
* 51 13112
* 13539 13112
+ 13679 13680
* 51 13472
* 13542 13472
+ 13682 13683
= 13684 1
+ 13112 13680
+ 13472 13683
= 13687 13672
= 13683 1
+ 13050 13054
+ 13423 13690
+ 13072 13076
+ 13425 13692
= 13693 1
+ 13051 13690
+ 64 13695
+ 13073 13692
+ 8170 13697
= 13698 13088
+ 13073 13095
+ 13072 13102
= 13700 13701
+ 13159 1
+ 5 13703
= 13162 13704
all 13705
spec 34 13051 1456
spec 13706 13050 13707
spec 13702 13054 13708
refl 13696
law 13710
subst 13699 13695 13546 13709 13711
spec 13428 13690 13429
subst 13694 13696 13547 13712 13713
* 8052 13112
+ 13433 13715
* 5 13472
* 7387 13472
+ 13717 13718
= 13719 1
+ 13423 13715
+ 13425 13718
= 13722 13426
= 13718 1
* 8052 5
* 8052 880
+ 13725 13726
* 7387 17
* 7387 6724
+ 13728 13729
= 13730 1
+ 13050 13726
+ 13072 13729
= 13733 13095
= 13729 1
* 112 880
* 1 13736
* 127 6724
* 5 13738
= 13739 59
= 13738 1
* 348 112
* 6466 127
= 13743 7127
refl 13742
law 13745
subst 13744 348 880 13444 13746
= 1 13743
* 6466 1
* 127 238
= 13749 13750
all 12939
spec 86 112 1456
spec 13752 17 13753
spec 13751 112 13754
subst 13748 13742 13736 13755 13746
subst 13741 13742 13278 13747 13756
subst 13741 13278 13053 13287 13757
refl 13737
law 13759
subst 13740 13736 13053 13758 13760
* 7387 1
* 5 896
= 13762 13763
spec 85 112 8047
spec 13764 880 13765
subst 13735 13737 13054 13761 13766
refl 13732
law 13768
subst 13734 13726 13054 13767 13769
+ 1 13729
= 13730 13771
= 13728 1
* 1 148
* 5 146
= 13775 59
spec 13442 5 13443
refl 13774
law 13778
subst 13776 148 8034 13777 13779
spec 13764 5 13765
subst 13773 13774 13050 13780 13781
refl 13727
law 13783
subst 13772 13725 13050 13782 13784
subst 13731 13732 13690 13770 13785
* 7387 25
+ 13728 13762
= 13787 13788
* 5692 8
* 5692 5
* 5692 1
+ 13791 13792
= 13790 13793
all 13794
spec 74 8052 1456
spec 13795 5 13796
spec 13789 880 13797
subst 13724 13727 13690 13786 13798
refl 13721
law 13800
subst 13723 13715 13690 13799 13801
+ 1 13718
= 13719 13803
refl 13716
law 13805
subst 13804 13433 13423 13438 13806
subst 13720 13721 13691 13802 13807
* 13542 1
+ 59 13762
= 13809 13810
spec 79 8052 12543
spec 13811 13112 13812
subst 13689 13716 13691 13808 13813
subst 13689 13691 13547 13714 13814
refl 13686
law 13816
subst 13688 13680 13547 13815 13817
+ 1 13683
= 13684 13819
= 13682 1
* 51 880
+ 12900 13822
* 51 6724
+ 12013 13824
= 13825 1
+ 5 13822
+ 17 13824
= 13828 25
spec 56 880 1456
refl 13827
law 13831
subst 13829 13822 880 13830 13832
+ 1 13824
= 13825 13834
spec 56 5 1456
refl 13823
law 13837
subst 13835 12900 5 13836 13838
subst 13826 13827 13112 13833 13839
* 51 25
+ 12013 55
= 13841 13842
* 51 8
+ 12900 55
= 13844 13845
all 13846
spec 74 51 1456
spec 13847 5 13848
spec 13843 880 13849
subst 13821 13823 13112 13840 13850
refl 13681
law 13852
subst 13820 13679 13112 13851 13853
subst 13685 13686 13548 13818 13854
* 13543 1
+ 55 13809
= 13856 13857
spec 12630 13539 12631
spec 13858 13112 13859
subst 13545 13681 13548 13855 13860
subst 13545 13548 13470 13678 13861
* 13540 445
* 13543 13046
= 13864 13856
refl 13863
law 13866
subst 13865 445 13112 13448 13867
* 1 13046
= 13047 13869
= 666 1
+ 13539 51
+ 13542 51
= 13873 1
+ 51 8052
+ 1 13875
+ 5 216
+ 51 8
= 13877 13878
spec 34 1 1456
spec 33 51 13880
spec 13879 8052 13881
+ 8052 51
+ 1 13883
+ 7387 51
+ 5 13885
= 13886 8
+ 7387 1
+ 1 7387
= 13888 13889
spec 15 8052 1456
spec 13890 51 13891
refl 13884
law 13893
subst 13887 13883 13875 13892 13894
+ 13542 1
+ 5 13888
= 13896 13897
spec 22 8052 5806
spec 13898 51 13899
subst 13874 13884 13876 13895 13900
subst 13874 13876 13540 13882 13901
s 13539
= 1 13873
+ 13539 0
s 13905
+ 13542 0
s 13907
= 13908 193
add0 13539
law 13910
refl 13906
law 13912
subst 13909 13905 13539 13911 13913
addS 13539 0
law 13915
subst 13874 13906 13903 13914 13916
refl 13872
law 13918
subst 13904 13872 13903 13917 13919
= 666 193
= 568 1
* 13203 1
* 12609 5
= 13924 1
+ 55 238
+ 12900 894
= 13927 1
+ 1 238
+ 5 894
= 13930 8
spec 13442 1 13443
refl 13929
law 13933
subst 13931 238 8052 13932 13934
+ 1 894
= 13927 13936
refl 13926
law 13938
subst 13937 55 1 12981 13939
subst 13928 13929 13539 13935 13940
* 12609 1
+ 55 896
= 13942 13943
spec 12630 112 12631
spec 13944 1 13945
subst 13925 13926 13539 13941 13946
= 568 64
refl 288
law 13949
subst 13948 283 13203 13416 13950
subst 13922 13923 13539 13947 13951
refl 444
law 13953
subst 13921 288 13539 13952 13954
subst 13871 13903 13872 13920 13955
subst 13871 13872 13540 13902 13956
refl 446
law 13958
subst 13870 444 13540 13957 13959
subst 13538 13863 13541 13868 13960
subst 13538 13541 13470 13862 13961
refl 447
law 13963
subst 13537 446 13470 13962 13964
subst 13049 13471 13060 13536 13965
subst 13049 13060 451 13466 13966
gen 13967
gen 13968
gen 13969
gen 13970
mp 456 13045 13971
intro 13972
imp 423 11831
all 13974
imp 13975 89
all 13976
imp 13977 89
imp 204 13978
all 13979
spec 13979 1 1456
spec 92 1 1456
mp 92 13981 13982
intro 13983
imp 287 11831
all 13985
imp 13986 89
all 13987
imp 13988 89
imp 379 13989
imp 13979 13990
all 13991
= 7 0
imp 13993 89
all 13994
imp 13995 89
imp 13996 434
all 13997
imp 13998 89
all 13999
imp 14000 89
imp 97 14001
ind 13979
* 6 112
s 14004
* 14005 1
* 303 0
s 14007
= 14006 14008
imp 14009 89
all 14010
imp 14011 89
imp 13996 14012
all 14013
spec 13999 0 1456
spec 181 1 1456
imp 97 186
imp 10313 14017
= 665 17
imp 14019 89
all 14020
imp 14021 89
imp 108 10353
imp 14022 14023
all 14024
spec 125 193 1456
spec 14025 0 14026
spec 14018 1 14027
mp 13996 14028 1456
spec 97 1 1456
mp 97 14029 14030
mp 180 14016 14031
intro 14032
dne 14033
intro 14034
gen 14035
mp 14014 14015 14036
intro 14037
intro 14038
mp 14002 14003 14039
spec 11013 5 11014
mp 102 14041 11016
mp 379 14042 1456
mp 204 1456 14043
= 7 561
imp 14045 89
all 14046
imp 14047 89
* 1184 17
s 14049
= 11841 14050
imp 14051 89
all 14052
imp 14053 89
imp 14048 14054
all 14055
imp 14056 89
all 14057
imp 14058 89
* 384 5
= 14060 12056
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
all 14065
= 169 112
imp 14067 89
all 14068
imp 14069 89
= 113 112
imp 14071 89
all 14072
imp 14073 89
* 514 5
= 14075 12067
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 11822 14082
imp 11994 14083
imp 10467 14084
imp 10460 14085
imp 1837 10514
imp 229 14087
all 14088
* 685 5
s 12099
= 14090 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 379 14098
imp 10603 14099
imp 14089 14100
imp 10510 14101
all 14102
= 216 519
imp 14104 89
all 14105
imp 14106 89
= 59 690
imp 14108 89
all 14109
imp 14110 89
imp 363 14111
imp 229 14112
all 14113
* 9714 5
* 10695 1
s 14116
= 14115 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 379 14124
imp 375 14125
imp 14114 14126
imp 14107 14127
all 14128
all 14129
spec 400 112 1456
spec 14130 17 14131
spec 14103 17 14132
spec 14086 5 14133
mp 359 14134 1456
mp 371 14135 1456
spec 92 17 1456
mp 14074 14136 14137
mp 14070 14138 1456
= 7 563
imp 14140 89
all 14141
imp 14142 89
* 1906 17
s 14144
= 12233 14145
imp 14146 89
all 14147
imp 14148 89
imp 14143 14149
all 14150
imp 14151 89
all 14152
imp 14153 89
= 7 1272
imp 14155 89
all 14156
imp 14157 89
* 10795 1
* 1983 17
s 14160
= 14159 14161
imp 14162 89
all 14163
imp 14164 89
imp 14158 14165
all 14166
imp 14167 89
all 14168
imp 14169 89
* 127 14145
+ 14171 17
* 1906 14172
s 14173
= 12233 14174
imp 14175 89
all 14176
imp 14177 89
imp 14143 14178
all 14179
* 17 12056
+ 14181 1
spec 14168 14182 1456
* 9714 1
= 14184 5
imp 14185 89
all 14186
imp 14187 89
s 12305
* 11890 14189
* 112 14189
+ 14191 5
* 1184 14192
s 14193
= 1 14174
* 1906 1
s 14196
* 127 14197
+ 14198 1
* 1906 14199
s 14200
* 12207 14197
= 14201 14202
* 1983 1
s 14204
* 5 14205
+ 14206 1
* 1983 14207
s 14208
* 1983 5
s 14210
* 14211 14205
= 14209 14212
all 14213
spec 411 1184 1456
spec 14214 112 14215
spec 14203 5 14216
refl 14194
law 14218
subst 14195 14194 14190 14217 14219
imp 2341 89
* 12207 14145
= 12233 14222
imp 14223 89
all 14224
imp 14225 89
* 1983 364
s 14227
= 14184 14228
imp 14229 89
all 14230
imp 14231 89
* 14228 5
= 14184 14233
imp 14234 89
all 14235
imp 14236 89
imp 14232 14237
= 12159 17
imp 14239 89
all 14240
imp 14241 89
= 12159 69
imp 14243 89
all 14244
imp 14245 89
imp 14242 14246
all 14247
* 193 512
s 14249
spec 249 14250 1456
spec 14248 11890 14251
spec 14238 14189 14252
= 7 364
imp 14254 89
all 14255
imp 14256 89
= 14159 14228
imp 14258 89
all 14259
imp 14260 89
imp 2191 14261
spec 14262 1 1456
spec 209 127 11774
spec 252 1 1456
spec 251 127 14265
mp 14143 14266 1456
mp 9754 14264 14267
mp 14221 14268 1456
mp 14257 14263 14269
mp 12237 14253 14270
mp 14226 1456 14271
intro 14272
* 1983 112
s 14274
* 14228 14275
= 14159 14276
imp 14277 89
all 14278
imp 14279 89
subst 2751 1 127 1456 2854
* 1272 690
s 14282
* 14283 1
= 14284 5
imp 14285 89
all 14286
imp 14287 89
* 14189 11890
= 1 14222
* 12207 1
* 1 12207
= 14291 14292
spec 66 11890 1456
spec 14293 14189 14294
refl 14190
law 14296
subst 14290 14190 14289 14295 14297
* 563 519
s 14299
* 14300 1
= 14301 14145
imp 14302 89
all 14303
imp 14304 89
= 14284 14275
imp 14306 89
all 14307
imp 14308 89
* 14275 5
= 14284 14310
imp 14311 89
all 14312
imp 14313 89
imp 14309 14314
* 1936 949
s 14316
* 14317 1
= 14318 17
imp 14319 89
all 14320
imp 14321 89
= 14318 69
imp 14323 89
all 14324
imp 14325 89
imp 14322 14326
all 14327
* 561 512
s 14329
spec 249 14330 1456
spec 14328 14189 14331
spec 14315 11890 14332
* 14330 17
= 14334 14189
spec 14303 17 1456
mp 14335 14336 1456
intro 14337
mp 14305 14333 14338
subst 14288 14289 14190 14298 14339
subst 14280 127 1 14281 14340
mp 14226 1456 14341
intro 14342
mp 14221 14273 14343
intro 14344
dne 14345
subst 14188 14190 14194 14220 14346
intro 14347
gen 14348
mp 14180 14183 14349
intro 14350
mp 14170 1456 14351
intro 14352
gen 14353
mp 14063 1456 14354
intro 14355
dne 14356
mp 14154 1456 14357
intro 14358
gen 14359
mp 14066 14139 14360
intro 14361
dne 14362
mp 14059 1456 14363
intro 14364
gen 14365
mp 13977 14044 14366
intro 14367
dne 14368
intro 14369
intro 14370
gen 14371
mp 13992 14040 14372
mp 13980 13984 14373
intro 14374
intro 14375
gen 14376
gen 14377
mp 443 13973 14378
intro 14379
s 148
* 17 14381
+ 14382 5
* 112 14383
s 14384
= 14385 1
* 17 17
* 5 14387
* 1 14388
+ 8032 8170
+ 14389 14390
+ 51 14391
s 348
* 14393 14381
= 1 14394
= 14394 1
+ 51 8170
+ 51 8032
* 14397 14398
+ 51 880
+ 51 8034
* 14400 14401
= 14402 1
+ 14389 8170
+ 14398 14404
* 5 13053
+ 14406 880
+ 14401 14407
= 14408 1
+ 8032 14404
+ 51 14410
+ 8034 14407
+ 51 14412
= 14413 216
+ 14406 1
+ 8034 14415
+ 8034 1
+ 14406 14417
= 14416 14418
+ 878 8
+ 878 1
+ 5 14421
= 14420 14422
all 14423
spec 34 8032 1456
spec 14424 14389 14425
spec 14419 8170 14426
refl 14411
law 14428
subst 14414 14410 14391 14427 14429
+ 14401 1
+ 51 14417
= 14431 14432
+ 12626 1
= 14434 13878
all 14435
spec 23 51 1456
spec 14436 8032 14437
spec 14433 14404 14438
subst 14409 14411 14392 14430 14439
* 51 14398
* 8170 14398
+ 14441 14442
* 51 14401
* 880 14401
+ 14444 14445
= 14446 1
+ 14398 14442
+ 14401 14445
= 14449 14431
= 14445 1
+ 8170 14389
+ 880 1
+ 1 880
= 14453 14454
spec 15 8170 1456
spec 14455 14389 14456
* 8170 8032
+ 13345 14458
* 880 51
* 880 8034
+ 14460 14461
= 14462 1
+ 8170 14458
+ 880 14461
= 14465 14453
= 14461 1
* 1 14387
* 5 14468
* 5 13052
* 17 14470
= 14471 1
* 64 14387
spec 13354 14387 13355
* 59 14387
* 69 13052
* 1 13052
= 14476 14477
= 70 8032
spec 66 5 1456
spec 14479 1 14480
refl 14475
law 14482
subst 14478 59 64 14481 14483
= 1 14476
spec 8175 1 8176
spec 84 14387 14486
subst 14485 14475 14469 14487 14483
subst 14472 14475 14473 14484 14488
subst 14472 14473 14389 14474 14489
* 17 8032
* 5 14491
* 112 8034
* 17 14493
= 14494 70
= 14493 1
* 8032 17
spec 8099 17 8100
* 70 17
* 148 112
= 14500 8052
refl 14499
law 14502
subst 14501 70 8032 8075 14503
= 1 14500
spec 8111 17 8117
subst 14505 14499 14491 14506 14503
subst 14496 14499 14497 14504 14507
subst 14496 14497 14468 14498 14508
refl 14492
law 14510
subst 14495 14491 14468 14509 14511
spec 8174 8032 8177
subst 14467 14492 14469 14512 14513
subst 14467 14469 14389 14490 14514
refl 14464
law 14516
subst 14466 14458 14389 14515 14517
+ 1 14461
= 14462 14519
spec 53 8170 1456
refl 14459
law 14522
subst 14520 13345 8170 14521 14523
subst 14463 14464 14452 14518 14524
* 880 216
+ 14460 8172
= 14526 14527
* 6724 8
* 6724 5
+ 14530 13283
= 14529 14531
all 14532
spec 74 8170 1456
spec 14533 51 14534
spec 14528 8032 14535
subst 14451 14459 14452 14525 14536
subst 14451 14452 14404 14457 14537
refl 14448
law 14539
subst 14450 14442 14404 14538 14540
+ 1 14445
= 14446 14542
= 14444 1
* 51 51
* 51 8032
+ 14545 14546
* 51 8034
+ 14545 14548
= 14549 1
+ 51 14546
+ 51 14548
= 14552 216
spec 56 8032 1456
refl 14551
law 14555
subst 14553 14546 8032 14554 14556
+ 1 14548
= 14549 14558
spec 56 51 1456
refl 14547
law 14561
subst 14559 14545 51 14560 14562
subst 14550 14551 14398 14557 14563
* 51 216
+ 14545 55
= 14565 14566
spec 13847 51 13848
spec 14567 8032 14568
subst 14544 14547 14398 14564 14569
refl 14443
law 14571
subst 14543 14441 14398 14570 14572
subst 14447 14448 14405 14541 14573
* 14400 1
+ 55 8172
= 14575 14576
spec 12630 8170 12631
spec 14577 14398 14578
subst 14403 14443 14405 14574 14579
subst 14403 14405 14392 14440 14580
* 14397 402
* 14400 14381
= 14583 14575
= 14381 1
+ 8032 51
+ 1 8034
= 14417 14587
spec 15 8032 1456
spec 14588 51 14589
s 8032
+ 8034 51
= 1 14592
= 14592 1
+ 8032 0
s 14595
+ 8034 0
s 14597
= 14598 193
add0 8032
law 14600
refl 14596
law 14602
subst 14599 14595 8032 14601 14603
addS 8032 0
law 14605
subst 14594 14596 14591 14604 14606
refl 14586
law 14608
subst 14593 14586 14591 14607 14609
= 14381 193
refl 402
law 14612
subst 14611 70 8032 8075 14613
subst 14585 14591 14586 14610 14614
subst 14585 14586 14398 14590 14615
refl 14582
law 14617
subst 14584 402 14398 14616 14618
* 1 14381
= 14394 14620
= 14393 1
+ 8170 51
spec 14455 51 14456
s 8170
+ 880 51
= 1 14626
= 14626 1
+ 8170 0
s 14629
+ 880 0
s 14631
= 14632 193
add0 8170
law 14634
refl 14630
law 14636
subst 14633 14629 8170 14635 14637
addS 8170 0
law 14639
subst 14628 14630 14625 14638 14640
refl 14623
law 14642
subst 14627 14623 14625 14641 14643
= 14393 193
refl 407
law 14646
subst 14645 69 8170 8182 14647
subst 14622 14625 14623 14644 14648
subst 14622 14623 14397 14624 14649
refl 408
law 14651
subst 14621 407 14397 14650 14652
subst 14396 14582 14399 14619 14653
subst 14396 14399 14392 14581 14654
subst 14395 408 14392 14655 14652
+ 14391 51
+ 8034 880
+ 14406 14658
+ 14659 51
= 14660 1
+ 51 14390
+ 14389 14662
+ 14406 216
+ 51 14415
= 14664 14665
* 17 13075
+ 14667 8
+ 14667 1
+ 5 14669
= 14668 14670
all 14671
spec 34 14389 1456
spec 14672 51 14673
spec 14666 14390 14674
+ 14390 51
+ 14389 14676
+ 14658 51
+ 14406 14678
= 14679 14415
= 14678 1
+ 8032 14397
+ 8034 216
= 14683 14432
spec 14424 51 14425
spec 14684 8170 14685
+ 8032 14623
+ 8034 14626
= 14688 14417
refl 14687
law 14690
subst 14689 14623 14397 14624 14691
+ 14658 1
+ 8034 14453
= 14693 14694
+ 878 5
+ 14696 1
= 14697 14420
all 14698
spec 23 8032 1456
spec 14699 8170 14700
spec 14695 51 14701
subst 14681 14687 14682 14692 14702
subst 14681 14682 14662 14686 14703
refl 14677
law 14705
subst 14680 14676 14662 14704 14706
+ 14659 1
+ 14406 14693
= 14708 14709
+ 14667 5
+ 14711 1
= 14712 14668
all 14713
spec 23 14389 1456
spec 14714 14390 14715
spec 14710 51 14716
subst 14661 14677 14663 14707 14717
subst 14661 14663 14392 14675 14718
s 14391
= 1 14660
+ 14391 0
s 14722
+ 14659 0
s 14724
= 14725 193
add0 14391
law 14727
refl 14723
law 14729
subst 14726 14722 14391 14728 14730
addS 14391 0
law 14732
subst 14661 14723 14720 14731 14733
refl 14657
law 14735
subst 14721 14657 14720 14734 14736
= 14385 193
= 14384 1
* 1 8170
+ 14740 5
+ 1 14741
* 17 14742
* 5 880
+ 14744 17
+ 5 14745
* 112 14746
= 14747 1
* 17 14741
+ 70 14749
* 112 14745
+ 148 14751
= 14752 1
+ 8032 14749
+ 8034 14751
= 14755 14417
= 14751 1
* 17 14740
+ 14758 69
* 112 14744
+ 14760 348
= 14761 1
+ 14389 69
+ 14406 348
= 14764 14415
refl 14763
law 14766
subst 14765 69 8170 8182 14767
+ 1 348
= 14761 14769
= 14760 1
* 17 8170
* 1 14772
* 5 13736
= 14774 59
= 13736 1
* 8170 17
spec 8174 17 8177
* 69 17
= 13742 8052
refl 14779
law 14781
subst 14780 69 8170 8182 14782
= 1 13742
spec 8189 17 8190
subst 14784 14779 14772 14785 14782
subst 14776 14779 14777 14783 14786
subst 14776 14777 14388 14778 14787
refl 14773
law 14789
subst 14775 14772 14388 14788 14790
* 8032 8170
spec 8099 8170 8100
* 70 8170
* 148 880
= 14795 13051
refl 14794
law 14797
subst 14796 70 8032 8075 14798
= 1 14795
spec 8111 8170 8117
subst 14800 14794 14758 14801 14798
subst 14771 14794 14792 14799 14802
subst 14771 14792 14773 14793 14803
subst 14771 14773 14389 14791 14804
refl 14759
law 14806
subst 14770 14758 14389 14805 14807
subst 14762 14763 14404 14768 14808
+ 14744 1
* 112 14810
+ 14760 238
= 14811 14812
spec 8131 14740 8132
spec 14813 5 14814
subst 14757 14759 14404 14809 14815
refl 14754
law 14817
subst 14756 14749 14404 14816 14818
+ 1 14751
= 14752 14820
refl 14750
law 14822
subst 14821 70 8032 8075 14823
subst 14753 14754 14410 14819 14824
spec 8131 1 8132
spec 12479 14741 14826
subst 14748 14750 14410 14825 14827
subst 14748 14410 14391 14427 14828
= 14384 238
= 14383 1
+ 14741 1
+ 14745 5
= 14833 1
+ 14740 13
+ 14744 8
+ 5 14810
= 14836 14837
* 17 6724
+ 14839 8
+ 14839 1
+ 5 14841
= 14840 14842
all 14843
spec 34 14740 1456
spec 14844 1 14845
spec 14838 5 14846
+ 14740 8
+ 14744 18
= 14849 14810
refl 14848
law 14851
subst 14850 8 13 12670 14852
+ 14745 1
+ 14744 25
= 14854 14855
+ 14839 5
+ 14857 1
= 14858 14840
all 14859
spec 23 14740 1456
spec 14860 5 14861
spec 14856 1 14862
subst 14834 14848 14835 14853 14863
subst 14834 14835 14742 14847 14864
= 14383 13
= 14382 1
* 5 14398
* 17 14401
= 14869 1
+ 5 14740
spec 11800 14740 11801
* 5 8032
+ 12464 14873
* 17 8034
+ 12467 14875
= 14876 1
+ 5 14873
+ 17 14875
= 14879 25
= 14875 1
* 64 17
spec 13354 17 13355
* 59 17
* 69 112
= 14885 8052
refl 14884
law 14887
subst 14886 59 64 14481 14888
= 1 14885
spec 84 17 14486
subst 14890 14884 14873 14891 14888
subst 14881 14884 14882 14889 14892
subst 14881 14882 14740 14883 14893
refl 14878
law 14895
subst 14880 14873 14740 14894 14896
+ 1 14875
= 14876 14898
refl 14874
law 14900
subst 14899 12464 5 12489 14901
subst 14877 14878 14871 14897 14902
spec 12496 8032 12497
subst 14870 14874 14871 14903 14904
subst 14870 14871 14741 14872 14905
= 14382 70
refl 403
law 14908
subst 14907 402 14398 14616 14909
subst 14867 14868 14741 14906 14910
refl 404
law 14912
subst 14866 403 14741 14911 14913
subst 14831 14832 14742 14865 14914
refl 405
law 14916
subst 14830 404 14742 14915 14917
subst 14739 14743 14391 14829 14918
refl 406
law 14920
subst 14738 405 14391 14919 14921
subst 14386 14720 14657 14737 14922
subst 14386 14657 14392 14719 14923
subst 14386 14392 408 14656 14924
gen 14925
gen 14926
gen 14927
mp 412 14380 14928
intro 14929
* 10126 5
* 14330 1
s 14932
= 14931 14933
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
= 58 364
imp 14941 89
all 14942
spec 10466 193 1456
spec 220 1 1456
mp 220 14944 14945
= 113 127
imp 14947 89
all 14948
imp 14949 89
imp 635 186
imp 10275 14951
spec 14025 17 14026
spec 14952 112 14953
+ 193 5
= 14955 17
spec 421 5 1456
+ 6 17
= 14958 1
+ 51 13
+ 168 5
= 1 14961
= 14961 1
+ 51 17
+ 14964 5
= 14965 1
+ 51 18
= 14967 216
refl 13878
law 14969
subst 14968 8 13 12670 14970
+ 14964 1
+ 51 25
= 14972 14973
spec 14436 5 14437
spec 14974 1 14975
subst 14966 13878 14960 14971 14976
= 14961 13
= 168 1
+ 5 51
spec 11800 51 11801
+ 17 51
= 1 14982
= 14982 1
+ 5 0
s 14985
s 1433
= 14987 193
add0 5
law 14989
refl 14986
law 14991
subst 14988 14985 5 14990 14992
addS 5 0
law 14994
subst 14984 14986 6 14993 14995
refl 14980
law 14997
subst 14983 14980 6 14996 14998
subst 14979 14980 12626 14981 14999
refl 7
law 15001
subst 14978 6 12626 15000 15002
subst 14963 14434 14960 14977 15003
subst 14962 7 14960 15004 15002
+ 216 5
spec 14436 1 14437
spec 14435 5 15007
= 14958 42
= 6 1
+ 1 51
spec 15 1 1456
spec 14 51 15012
= 1 14980
= 14980 1
+ 1 0
s 15016
= 14986 193
add0 1
law 15019
refl 15017
law 15021
subst 15018 15016 1 15020 15022
addS 1 0
law 15024
subst 15015 15017 193 15023 15025
refl 15011
law 15027
subst 15014 15011 193 15026 15028
subst 15010 15011 216 15013 15029
refl 14955
law 15031
subst 15009 193 216 15030 15032
subst 14959 15006 14960 15008 15033
subst 14959 14960 7 15005 15034
subst 14959 7 17 1456 15035
mp 14956 14957 15036
intro 15037
mp 423 14954 15038
mp 14950 15039 1456
mp 11822 14946 15040
* 10629 5
s 14301
= 15042 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
* 10126 1
* 10125 10125
* 10125 15052
s 15053
= 15051 15054
imp 15055 89
all 15056
= 216 10125
imp 15058 89
all 15059
imp 15060 89
spec 346 380 1456
= 216 568
imp 15063 89
all 15064
imp 15065 89
imp 229 15066
imp 12002 15067
spec 236 168 1456
spec 15068 364 15069
mp 11998 15070 12034
mp 10510 15071 1456
mp 15061 15062 15072
* 1169 5
s 14284
= 15074 15075
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
* 561 17
* 561 10628
* 15083 15084
+ 15085 5
* 10629 15086
= 15087 15043
imp 15088 89
all 15089
imp 15090 89
* 283 5
* 283 10125
* 15092 15093
+ 15094 1
spec 15080 15095 1456
* 10126 15095
* 14330 15094
s 15098
= 15097 15099
spec 15089 15094 1456
= 15087 1
* 10126 15094
+ 15103 15051
* 10629 15085
+ 15105 15042
= 15106 1
+ 15103 15054
* 10628 10628
* 10628 15109
s 15110
+ 15105 15111
= 15112 1
* 513 15094
s 15114
+ 15103 15115
* 10518 15085
s 15117
+ 15105 15118
= 15119 1
+ 10126 513
* 15121 15094
s 15122
+ 10629 10518
* 15124 15085
s 15125
* 1 15085
s 15127
= 15126 15128
= 1 14300
= 14300 1
+ 283 168
* 15132 512
s 15133
+ 561 283
* 15135 519
s 15136
= 15137 1
+ 10125 513
s 15139
= 1 15124
+ 10629 1
+ 10628 1
s 15143
= 15142 15144
spec 11 10125 1456
spec 15145 513 15146
refl 15121
law 15148
subst 15141 15121 15140 15147 15149
= 15137 193
* 15135 1
+ 571 288
= 15152 15153
+ 563 5
* 15155 1
+ 11238 59
= 15156 15157
all 15158
spec 80 283 1456
spec 15159 168 15160
spec 15154 512 15161
refl 15134
law 15163
subst 15151 15133 15139 15162 15164
subst 15138 15140 15121 15150 15165
s 5591
= 14300 15167
+ 283 17
s 15169
= 1 15135
addS 283 17
law 15172
refl 15132
law 15174
subst 15171 15132 15170 15173 15175
= 563 193
+ 561 112
= 1 15178
refl 15169
law 15180
subst 15179 15169 127 1456 15181
refl 561
law 15183
subst 15177 127 15169 15182 15184
subst 12637 15170 15132 15176 15185
refl 14330
law 15187
subst 15168 561 15132 15186 15188
subst 15131 15134 15121 15166 15189
subst 15130 14330 15121 15190 15188
refl 15123
law 15192
subst 15129 15121 14330 15191 15193
+ 15103 15114
s 15195
+ 15105 15117
s 15197
= 15198 193
= 1 15125
* 15124 1
* 10629 1
* 10518 1
+ 15202 15203
= 15201 15204
+ 1169 5
* 15206 1
* 1169 1
+ 15208 59
= 15207 15209
all 15210
spec 80 10126 1456
spec 15211 513 15212
spec 15205 15094 15213
refl 15122
law 15215
subst 15200 15122 15195 15214 15216
refl 15196
law 15218
subst 15199 15195 15122 15217 15219
addS 15103 15114
law 15221
subst 15120 15196 15123 15220 15222
subst 15120 15123 15099 15194 15223
+ 15105 193
= 15112 15225
= 1 15117
= 15117 1
* 168 15092
* 512 15093
* 15229 15230
* 519 15084
* 1 15232
= 15233 15110
* 283 15083
= 1 15235
= 15235 1
* 168 5
* 283 15238
* 283 17
* 561 15240
= 15241 571
refl 15239
law 15243
subst 15242 15238 512 1456 15244
+ 14744 8034
+ 8170 15246
+ 5 15247
= 1 15241
= 15241 1
+ 5 8170
* 13203 15251
* 12609 13055
= 15253 1
+ 15251 15246
+ 13055 1
+ 17 14453
= 15256 15257
spec 8410 8170 8411
spec 15258 15246 15259
* 51 15251
* 112 15251
+ 15261 15262
* 51 13055
* 127 13055
+ 15264 15265
= 15266 1
+ 15251 15262
+ 13055 15265
= 15269 15256
= 15265 1
+ 8034 14744
+ 1 878
= 14421 15273
spec 15 8034 1456
spec 15274 14744 15275
* 112 8170
+ 148 15277
* 127 880
+ 146 15279
= 15280 1
+ 8034 15277
+ 878 15279
= 15283 14421
= 15279 1
* 5 348
* 17 6466
= 15287 70
refl 15286
law 15289
subst 15288 348 880 13444 15290
* 8034 17
* 878 1
* 17 896
= 15293 15294
spec 8175 112 8176
spec 15295 17 15296
* 148 17
* 146 112
= 15299 8052
refl 15298
law 15301
subst 15300 148 8034 13777 15302
= 1 15299
* 146 1
* 127 70
= 15305 15306
spec 13752 5 13753
spec 15307 17 15308
subst 15304 15298 15277 15309 15302
subst 15285 15298 15292 15303 15310
subst 15285 15292 15286 15297 15311
subst 15285 15286 14744 15291 15312
refl 15282
law 15314
subst 15284 15277 14744 15313 15315
+ 1 15279
= 15280 15317
refl 15278
law 15319
subst 15318 148 8034 13777 15320
subst 15281 15282 15272 15316 15321
* 127 25
+ 146 896
= 15323 15324
all 7308
spec 74 112 1456
spec 15326 5 15327
spec 15325 8170 15328
subst 15271 15278 15272 15322 15329
subst 15271 15272 15246 15276 15330
refl 15268
law 15332
subst 15270 15262 15246 15331 15333
+ 1 15265
= 15266 15335
= 15264 1
* 51 8170
+ 12900 15338
+ 12013 13822
= 15340 1
+ 5 15338
+ 17 13822
= 15343 25
spec 56 8170 1456
refl 15342
law 15346
subst 15344 15338 8170 15345 15347
+ 1 13822
= 15340 15349
refl 15339
law 15351
subst 15350 12900 5 13836 15352
subst 15341 15342 15251 15348 15353
spec 13843 8170 13849
subst 15337 15339 15251 15354 15355
refl 15263
law 15357
subst 15336 15261 15251 15356 15358
subst 15267 15268 15255 15334 15359
spec 13944 15251 13945
subst 15254 15263 15255 15360 15361
subst 15254 15255 15248 15260 15362
* 13203 15238
* 12609 15240
= 15365 13942
= 15240 1
* 14964 5
* 13203 17
= 15369 1
+ 12900 69
+ 12013 348
= 15372 1
+ 5 69
+ 17 348
= 15375 25
refl 15374
law 15377
subst 15376 69 8170 8182 15378
= 15372 14769
refl 15371
law 15381
subst 15380 12900 5 13836 15382
subst 15373 15374 15251 15379 15383
= 13923 13926
spec 12630 17 12631
spec 15385 5 15386
subst 15370 15371 15251 15384 15387
= 15240 8032
= 283 1
spec 1682 51 1683
= 1 13399
= 13399 1
= 13403 193
add0 17
law 15395
refl 14987
law 15397
subst 15394 1433 17 15396 15398
addS 17 0
law 15400
subst 15393 14987 168 15399 15401
refl 14982
law 15403
subst 15392 14982 168 15402 15404
subst 15390 14982 14964 15391 15405
refl 15238
law 15407
subst 15389 168 14964 15406 15408
subst 15367 15368 15251 15388 15409
refl 15364
law 15411
subst 15366 15238 15251 15410 15412
* 1 15240
= 15241 15414
subst 15415 283 13203 13416 15244
subst 15250 15364 15252 15413 15416
subst 15250 15252 15248 15363 15417
subst 15249 15239 15248 15418 15244
+ 5 8034
* 14964 15420
+ 17 878
* 13203 15422
= 15423 1
+ 8170 14744
+ 15420 15425
+ 880 14839
+ 15422 15427
= 15428 1
+ 8034 15425
+ 5 15430
+ 878 15427
+ 17 15432
= 15433 25
= 15432 1
+ 8170 15272
+ 878 14839
+ 880 15437
= 15438 14453
refl 15436
law 15440
subst 15439 15272 15246 15276 15441
+ 878 14453
+ 880 14421
= 15443 15444
+ 6576 8
+ 5 6598
= 15446 15447
all 15448
spec 34 8034 1456
spec 15449 8170 15450
spec 15445 14744 15451
subst 15435 15436 15247 15442 15452
refl 15431
law 15454
subst 15434 15430 15247 15453 15455
+ 15422 1
+ 17 14421
= 15457 15458
spec 8410 8034 8411
spec 15459 15425 15460
subst 15429 15431 15248 15456 15461
* 51 15420
* 17 15420
+ 15463 15464
* 51 15422
* 112 15422
+ 15466 15467
= 15468 1
+ 15420 15464
+ 15422 15467
= 15471 15457
= 15467 1
+ 69 14875
* 112 878
+ 348 15475
= 15476 1
+ 8170 14875
+ 880 15475
= 15479 14453
= 15475 1
* 8170 112
spec 8174 112 8177
* 348 127
= 15484 7127
refl 14885
law 15486
subst 15485 69 8170 8182 15487
= 1 15484
spec 8189 112 8190
subst 15489 14885 14875 15490 15487
subst 15481 14885 15482 15488 15491
subst 15481 15482 14744 15483 15492
refl 15478
law 15494
subst 15480 14875 14744 15493 15495
+ 1 15475
= 15476 15497
refl 15474
law 15499
subst 15498 69 8170 8182 15500
subst 15477 15478 15425 15496 15501
* 112 25
+ 348 238
= 15503 15504
spec 8131 5 8132
spec 15505 8034 15506
subst 15473 15474 15425 15502 15507
refl 15470
law 15509
subst 15472 15464 15425 15508 15510
+ 1 15467
= 15468 15512
= 15466 1
+ 12900 14548
* 51 878
+ 12013 15516
= 15517 1
+ 5 14548
+ 17 15516
= 15520 25
spec 56 8034 1456
refl 15519
law 15523
subst 15521 14548 8034 15522 15524
+ 1 15516
= 15517 15526
refl 15515
law 15528
subst 15527 12900 5 13836 15529
subst 15518 15519 15420 15525 15530
spec 13843 8034 13849
subst 15514 15515 15420 15531 15532
refl 15465
law 15534
subst 15513 15463 15420 15533 15535
subst 15469 15470 15426 15511 15536
spec 15385 15420 15386
subst 15424 15465 15426 15537 15538
subst 15424 15426 15248 15462 15539
* 14964 15092
* 13203 15083
= 15542 13923
= 15083 1
* 13203 5
* 12609 17
= 15546 1
+ 12900 148
+ 12013 146
= 15549 1
+ 5 148
+ 17 146
= 15552 25
refl 15551
law 15554
subst 15553 148 8034 13777 15555
+ 1 146
= 15549 15557
refl 15548
law 15559
subst 15558 12900 5 13836 15560
subst 15550 15551 15420 15556 15561
spec 13944 5 13945
subst 15547 15548 15420 15562 15563
= 15083 8032
refl 15092
law 15566
subst 15565 283 13203 13416 15567
subst 15544 15545 15420 15564 15568
refl 15541
law 15570
subst 15543 15092 15420 15569 15571
* 1 15083
= 15235 15573
refl 15229
law 15575
subst 15574 168 14964 15406 15576
subst 15237 15541 15421 15572 15577
subst 15237 15421 15248 15540 15578
subst 15237 15248 15239 15419 15579
subst 15237 15239 10125 15245 15580
subst 15236 15229 10125 15581 15576
* 10628 1
= 15583 15110
= 1 15232
= 15232 1
* 512 283
* 15587 10125
* 519 561
* 15589 10628
* 1 10628
= 15590 15591
spec 5592 283 5593
refl 15588
law 15594
subst 15592 15587 10125 15593 15595
= 1 15590
* 15589 1
* 519 571
= 15598 15599
* 835 1
* 690 59
= 15601 15602
all 15603
spec 86 512 1456
spec 15604 283 15605
spec 15600 10125 15606
subst 15597 15588 15230 15607 15595
subst 15586 15588 15052 15596 15608
refl 15230
law 15610
subst 15585 15230 15052 15609 15611
refl 15053
law 15613
subst 15584 15052 15230 15612 15614
subst 15234 10125 15229 15582 15615
* 15083 1
* 10518 15617
* 15235 1479
= 15618 15619
* 12116 59
* 568 838
= 15621 15622
all 15623
* 11235 59
* 9694 70
= 15625 15626
all 15627
all 15628
spec 354 168 1456
spec 15629 512 15630
spec 15624 15092 15631
spec 15620 15093 15632
subst 15228 15231 15053 15616 15633
refl 15114
law 15635
subst 15227 15114 15053 15634 15636
refl 15108
law 15638
subst 15226 15053 15114 15637 15639
subst 15113 15116 15099 15224 15640
+ 15105 1
= 15106 15642
refl 15104
law 15644
subst 15643 15051 15054 1456 15645
subst 15107 15108 15099 15641 15646
+ 15085 1
* 10629 15648
+ 15105 15202
= 15649 15650
* 1169 8
+ 15074 15208
= 15652 15653
all 15654
spec 74 10126 1456
spec 15655 15094 15656
spec 15651 1 15657
subst 15102 15104 15099 15647 15658
mp 15100 15101 15659
intro 15660
mp 15091 15096 15661
intro 15662
mp 15082 1456 15663
intro 15664
gen 15665
mp 15057 15073 15666
intro 15667
dne 15668
mp 15050 1456 15669
intro 15670
gen 15671
mp 14943 15041 15672
intro 15673
dne 15674
mp 14940 1456 15675
intro 15676
gen 15677
mp 378 1456 15678
intro 15679
dne 15680
intro 15681
intro 15682
intro 15683
intro 15684
gen 15685
gen 15686
gen 15687
gen 15688
mp 401 14930 15689
intro 15690
* 6466 69
= 15692 1
* 112 83
* 112 69
* 127 15695
= 15696 1
* 112 13353
* 146 148
= 1 15699
spec 15307 70 15308
refl 350
law 15702
subst 15700 350 15698 15701 15703
= 15696 896
= 15695 1
* 17 148
= 1 15707
= 15707 1
= 15707 70
refl 13353
law 15711
subst 15710 70 8032 8075 15712
subst 15709 14873 14740 14894 15713
subst 15708 13353 14740 15714 15712
* 17 64
= 15277 1
* 1 69
= 15286 59
refl 15718
law 15720
subst 15719 69 8170 8182 15721
* 8032 5
spec 8099 5 8100
* 70 5
= 15298 8032
refl 15725
law 15727
subst 15726 70 8032 8075 15728
= 1 15298
spec 8111 5 8117
subst 15730 15725 15716 15731 15728
subst 15717 15725 15723 15729 15732
subst 15717 15723 15718 15724 15733
subst 15717 15718 14740 15722 15734
= 15695 238
refl 83
law 15737
subst 15736 59 64 14481 15738
subst 15706 15716 14740 15735 15739
subst 15706 14740 13353 15715 15740
refl 15694
law 15742
subst 15705 83 13353 15741 15743
subst 15697 15698 350 15704 15744
spec 13751 59 13754
subst 15693 15694 350 15745 15746
gen 15747
gen 15748
gen 15749
gen 15750
mp 355 15691 15751
intro 15752
spec 337 1 1456
mp 229 15754 1456
* 168 1
* 17 14387
s 15757
= 15756 15758
imp 15759 89
all 15760
imp 15761 89
s 59
* 6 15763
= 15764 341
spec 15760 15763 1456
s 64
* 193 15767
* 1 1
* 1 15769
s 15770
= 15768 15771
subst 2623 5 193 1456 2739
s 6
* 6 5
s 15775
* 15774 15776
= 15777 1
+ 15769 15770
+ 15769 15779
+ 15769 15780
+ 1 15781
+ 1 15782
+ 1 15783
+ 51 15784
+ 51 15785
* 193 193
* 193 15787
s 15788
* 6 6
* 6 15790
s 15791
= 1 15792
= 15792 1
+ 15785 51
+ 339 340
+ 339 15796
+ 339 15797
+ 5 15798
+ 5 15799
+ 5 15800
+ 51 15801
+ 15802 51
= 15803 1
+ 15784 51
+ 51 15805
+ 15801 51
+ 51 15807
= 15808 216
= 15807 1
+ 51 15783
+ 1 15811
spec 13879 15783 13881
+ 15783 51
+ 1 15814
+ 15800 51
+ 5 15816
= 15817 8
= 15816 1
+ 51 15782
+ 1 15820
spec 13879 15782 13881
+ 15782 51
+ 1 15823
+ 15799 51
+ 5 15825
= 15826 8
= 15825 1
+ 51 15781
+ 1 15829
spec 13879 15781 13881
+ 15781 51
+ 1 15832
+ 15798 51
+ 5 15834
= 15835 8
= 15834 1
+ 51 15780
+ 15769 15838
+ 339 216
+ 339 1
+ 51 15841
= 15840 15842
+ 14387 8
+ 14387 1
+ 5 15845
= 15844 15846
all 15847
spec 34 15769 1456
spec 15848 51 15849
spec 15843 15780 15850
+ 15780 51
+ 15769 15852
+ 15797 51
+ 339 15854
= 15855 15841
= 15854 1
+ 51 15779
+ 15769 15858
spec 15843 15779 15850
+ 15779 51
+ 15769 15861
+ 15796 51
+ 339 15863
= 15864 15841
= 15863 1
+ 51 15770
+ 15769 15867
spec 15843 15770 15850
+ 15770 51
+ 15769 15870
+ 340 51
+ 339 15872
= 15873 15841
+ 340 1
+ 1 340
= 15875 15876
spec 15 15770 1456
spec 15877 51 15878
refl 15871
law 15880
subst 15874 15870 15867 15879 15881
+ 15796 1
+ 339 15875
= 15883 15884
+ 14387 5
+ 15886 1
= 15887 15844
all 15888
spec 23 15769 1456
spec 15889 15770 15890
spec 15885 51 15891
subst 15866 15871 15868 15882 15892
subst 15866 15868 15858 15869 15893
refl 15862
law 15895
subst 15865 15861 15858 15894 15896
+ 15797 1
+ 339 15883
= 15898 15899
spec 15889 15779 15890
spec 15900 51 15901
subst 15857 15862 15859 15897 15902
subst 15857 15859 15838 15860 15903
refl 15853
law 15905
subst 15856 15852 15838 15904 15906
+ 15798 1
+ 339 15898
= 15908 15909
spec 15889 15780 15890
spec 15910 51 15911
subst 15837 15853 15839 15907 15912
subst 15837 15839 15829 15851 15913
refl 15833
law 15915
subst 15836 15832 15829 15914 15916
+ 15799 1
+ 5 15908
= 15918 15919
spec 22 15781 5806
spec 15920 51 15921
subst 15828 15833 15830 15917 15922
subst 15828 15830 15820 15831 15923
refl 15824
law 15925
subst 15827 15823 15820 15924 15926
+ 15800 1
+ 5 15918
= 15928 15929
spec 22 15782 5806
spec 15930 51 15931
subst 15819 15824 15821 15927 15932
subst 15819 15821 15811 15822 15933
refl 15815
law 15935
subst 15818 15814 15811 15934 15936
+ 15801 1
+ 5 15928
= 15938 15939
spec 22 15783 5806
spec 15940 51 15941
subst 15810 15815 15812 15937 15942
subst 15810 15812 15785 15813 15943
refl 15806
law 15945
subst 15809 15805 15785 15944 15946
+ 15802 1
+ 51 15938
= 15948 15949
spec 14436 15784 14437
spec 15950 51 15951
subst 15804 15806 15786 15947 15952
s 15785
= 1 15803
+ 15785 0
s 15956
+ 15802 0
s 15958
= 15959 193
add0 15785
law 15961
refl 15957
law 15963
subst 15960 15956 15785 15962 15964
addS 15785 0
law 15966
subst 15804 15957 15954 15965 15967
refl 15795
law 15969
subst 15955 15795 15954 15968 15970
= 15792 193
= 15791 1
+ 1 15769
+ 1 15974
+ 51 15975
* 216 15976
+ 5 339
+ 5 15978
+ 51 15979
* 12626 15980
= 15981 1
+ 1 15780
+ 15976 15983
+ 5 15797
+ 15980 15985
= 15986 1
+ 15975 15983
+ 51 15988
+ 15979 15985
+ 51 15990
= 15991 216
= 15990 1
+ 15974 15983
+ 1 15994
+ 15978 15985
+ 5 15996
= 15997 8
= 15996 1
+ 15769 15983
+ 1 16000
+ 339 15985
+ 5 16002
= 16003 8
+ 339 8
+ 5 15841
= 16005 16006
spec 15848 1 15849
spec 16007 15780 16008
refl 16001
law 16010
subst 16004 16000 15782 16009 16011
+ 15978 1
= 16013 16006
spec 22 15769 5806
spec 16014 15983 16015
subst 15999 16001 15783 16012 16016
refl 15995
law 16018
subst 15998 15994 15783 16017 16019
+ 15979 1
+ 5 16013
= 16021 16022
spec 22 15974 5806
spec 16023 15983 16024
subst 15993 15995 15784 16020 16025
refl 15989
law 16027
subst 15992 15988 15784 16026 16028
+ 15980 1
+ 51 16021
= 16030 16031
spec 14436 15975 14437
spec 16032 15983 16033
subst 15987 15989 15785 16029 16034
* 51 15976
* 1 15976
+ 16036 16037
* 51 15980
* 5 15980
+ 16039 16040
= 16041 1
+ 15976 16037
+ 15980 16040
= 16044 16030
= 16040 1
* 1 15975
+ 52 16047
* 5 15979
+ 12464 16049
= 16050 1
+ 1 16047
+ 5 16049
= 16053 8
= 16049 1
* 1 15974
+ 15769 16056
* 5 15978
+ 339 16058
= 16059 15841
* 5 8
+ 339 59
= 16061 16062
spec 73 1 12517
spec 16063 15769 16064
refl 16057
law 16066
subst 16060 16056 15779 16065 16067
spec 16063 15974 16064
subst 16055 16057 15780 16068 16069
refl 16052
law 16071
subst 16054 16047 15780 16070 16072
+ 1 16049
= 16050 16074
refl 16048
law 16076
subst 16075 52 1 12525 16077
subst 16051 16052 15983 16073 16078
spec 12532 15975 12533
subst 16046 16048 15983 16079 16080
refl 16043
law 16082
subst 16045 16037 15983 16081 16083
+ 1 16040
= 16041 16085
= 16039 1
* 51 15975
+ 14545 16088
* 51 15979
+ 14545 16090
= 16091 1
+ 51 16088
+ 51 16090
= 16094 216
= 16090 1
* 51 15974
+ 55 16097
* 51 15978
+ 12900 16099
= 16100 1
+ 1 16097
+ 5 16099
= 16103 8
= 16099 1
* 51 15769
+ 55 16106
* 51 339
+ 12900 16108
= 16109 1
+ 1 16106
+ 5 16108
= 16112 8
spec 56 15769 1456
refl 16111
law 16115
subst 16113 16106 15769 16114 16116
+ 1 16108
= 16109 16118
refl 16107
law 16120
subst 16119 55 1 12981 16121
subst 16110 16111 15974 16117 16122
spec 13847 1 13848
spec 13846 15769 16124
subst 16105 16107 15974 16123 16125
refl 16102
law 16127
subst 16104 16097 15974 16126 16128
+ 1 16099
= 16100 16130
refl 16098
law 16132
subst 16131 55 1 12981 16133
subst 16101 16102 15975 16129 16134
spec 13846 15974 16124
subst 16096 16098 15975 16135 16136
refl 16093
law 16138
subst 16095 16088 15975 16137 16139
+ 1 16090
= 16091 16141
refl 16089
law 16143
subst 16142 14545 51 14560 16144
subst 16092 16093 15976 16140 16145
spec 14567 15975 14568
subst 16087 16089 15976 16146 16147
refl 16038
law 16149
subst 16086 16036 15976 16148 16150
subst 16042 16043 15984 16084 16151
spec 12630 1 12631
spec 12629 15976 16153
subst 15982 16038 15984 16152 16154
subst 15982 15984 15785 16035 16155
* 216 15787
* 12626 15790
= 16158 12627
= 15790 1
* 216 216
* 12626 12626
= 16162 1
+ 216 15974
spec 14435 15974 15007
* 1 216
+ 14565 16166
* 51 12626
* 5 12626
+ 16168 16169
= 16170 1
+ 216 16166
+ 12626 16169
= 16173 14434
= 16169 1
+ 52 15769
+ 12464 339
+ 1 339
= 16177 16178
refl 16176
law 16180
subst 16179 52 1 12525 16181
spec 12532 1 12533
subst 16175 16176 15974 16182 16183
refl 16172
law 16185
subst 16174 16166 15974 16184 16186
+ 1 16169
= 16170 16188
= 16168 1
+ 14545 12900
= 16191 1
+ 51 55
+ 51 12900
= 16194 216
refl 16193
law 16196
subst 16195 55 1 12981 16197
+ 1 12900
= 16191 16199
refl 14566
law 16201
subst 16200 14545 51 14560 16202
subst 16192 16193 216 16198 16203
spec 14567 1 14568
subst 16190 14566 216 16204 16205
refl 16167
law 16207
subst 16189 14565 216 16206 16208
subst 16171 16172 16164 16187 16209
spec 12629 216 16153
subst 16163 16167 16164 16210 16211
subst 16163 16164 15976 16165 16212
* 216 193
* 12626 6
= 16215 12627
refl 16214
law 16217
subst 16216 193 216 15030 16218
* 1 6
= 15790 16220
refl 15787
law 16222
subst 16221 193 216 15030 16223
subst 16160 16214 16161 16219 16224
subst 16160 16161 15976 16213 16225
refl 16157
law 16227
subst 16159 15787 15976 16226 16228
* 1 15790
= 15791 16230
refl 15788
law 16232
subst 16231 193 216 15030 16233
subst 15973 16157 15977 16229 16234
subst 15973 15977 15785 16156 16235
refl 15789
law 16237
subst 15972 15788 15785 16236 16238
subst 15794 15954 15795 15971 16239
subst 15794 15795 15786 15953 16240
subst 15793 15789 15786 16241 16238
+ 51 216
+ 51 15974
* 16243 16244
+ 51 12626
+ 51 15978
* 16246 16247
= 16248 1
+ 1 15983
+ 51 16250
+ 16244 16251
+ 5 15985
+ 51 16253
+ 16247 16254
= 16255 1
+ 15974 16251
+ 51 16257
+ 15978 16254
+ 51 16259
= 16260 216
= 16259 1
+ 15769 16251
+ 1 16263
+ 339 16254
+ 5 16265
= 16266 8
= 16265 1
+ 15769 16250
+ 51 16269
+ 339 16253
+ 51 16271
= 16272 216
= 16271 1
spec 16007 15983 16008
subst 16274 16001 15783 16012 16275
refl 16270
law 16277
subst 16273 16269 15783 16276 16278
spec 15843 16250 15850
subst 16268 16270 15811 16279 16280
refl 16264
law 16282
subst 16267 16263 15811 16281 16283
spec 16014 16251 16015
subst 16262 16264 15812 16284 16285
subst 16262 15812 15785 15813 16286
refl 16258
law 16288
subst 16261 16257 15785 16287 16289
+ 16247 1
+ 51 16013
= 16291 16292
spec 14436 15974 14437
spec 16293 16251 16294
subst 16256 16258 15786 16290 16295
* 51 16244
* 216 16244
+ 16297 16298
* 51 16247
* 12626 16247
+ 16300 16301
= 16302 1
+ 16244 16298
+ 16247 16301
= 16305 16291
= 16301 1
+ 1 15779
+ 16244 16308
+ 5 15796
+ 16247 16310
= 16311 1
+ 15974 16308
+ 51 16313
+ 15978 16310
+ 51 16315
= 16316 216
= 16315 1
+ 15769 16308
+ 1 16319
+ 339 16310
+ 5 16321
= 16322 8
spec 16007 15779 16008
refl 16320
law 16325
subst 16323 16319 15983 16324 16326
spec 16014 16308 16015
subst 16318 16320 16250 16327 16328
refl 16314
law 16330
subst 16317 16313 16250 16329 16331
spec 16293 16308 16294
subst 16312 16314 16251 16332 16333
* 1 16244
+ 16297 16335
* 5 16247
+ 16300 16337
= 16338 1
+ 16244 16335
+ 16247 16337
= 16341 16291
= 16337 1
+ 52 16056
+ 12464 16058
= 16345 1
+ 1 16056
+ 5 16058
= 16348 8
refl 16347
law 16350
subst 16349 16056 15779 16065 16351
+ 1 16058
= 16345 16353
refl 16344
law 16355
subst 16354 52 1 12525 16356
subst 16346 16347 16308 16352 16357
spec 12532 15974 12533
subst 16343 16344 16308 16358 16359
refl 16340
law 16361
subst 16342 16335 16308 16360 16362
+ 1 16337
= 16338 16364
= 16300 1
+ 14545 16097
+ 14545 16099
= 16368 1
+ 51 16097
+ 51 16099
= 16371 216
refl 16370
law 16373
subst 16372 16097 15974 16126 16374
= 16368 16130
refl 16367
law 16377
subst 16376 14545 51 14560 16378
subst 16369 16370 16244 16375 16379
spec 14567 15974 14568
subst 16366 16367 16244 16380 16381
refl 16336
law 16383
subst 16365 16297 16244 16382 16384
subst 16339 16340 16309 16363 16385
spec 12629 16244 16153
subst 16307 16336 16309 16386 16387
subst 16307 16309 16251 16334 16388
refl 16304
law 16390
subst 16306 16298 16251 16389 16391
+ 1 16301
= 16302 16393
refl 16299
law 16395
subst 16394 16297 16244 16382 16396
subst 16303 16304 16252 16392 16397
* 16246 1
+ 55 12627
= 16399 16400
spec 12630 216 12631
spec 16401 16244 16402
subst 16249 16299 16252 16398 16403
subst 16249 16252 15786 16296 16404
* 193 1
s 16406
* 16243 16407
* 16246 15776
= 16409 16399
= 15776 1
+ 15974 51
+ 15978 51
= 16413 1
+ 51 15769
+ 1 16415
spec 13879 15769 13881
+ 15769 51
+ 1 16418
+ 339 51
+ 5 16420
= 16421 8
= 15841 16178
spec 15 15769 1456
spec 16423 51 16424
refl 16419
law 16426
subst 16422 16418 16415 16425 16427
spec 16014 51 16015
subst 16414 16419 16416 16428 16429
subst 16414 16416 16244 16417 16430
s 15974
= 1 16413
+ 15974 0
s 16434
+ 15978 0
s 16436
= 16437 193
add0 15974
law 16439
refl 16435
law 16441
subst 16438 16434 15974 16440 16442
addS 15974 0
law 16444
subst 16414 16435 16432 16443 16445
refl 16412
law 16447
subst 16433 16412 16432 16446 16448
= 15776 193
= 15775 1
* 216 1
* 12626 5
= 16453 1
+ 55 15769
+ 12900 339
= 16456 16178
refl 16455
law 16458
subst 16457 55 1 12981 16459
spec 12629 1 16153
subst 16454 16455 15974 16460 16461
= 15775 64
refl 16406
law 16464
subst 16463 193 216 15030 16465
subst 16451 16452 15974 16462 16466
refl 16407
law 16468
subst 16450 16406 15974 16467 16469
subst 16411 16432 16412 16449 16470
subst 16411 16412 16244 16431 16471
refl 16408
law 16473
subst 16410 16407 16244 16472 16474
* 1 15776
= 15777 16476
s 193
= 15774 1
+ 216 51
+ 12626 51
= 16481 1
+ 51 15011
+ 51 14980
= 16484 216
refl 16483
law 16486
subst 16485 15011 216 15013 16487
spec 14435 51 15007
subst 16482 16483 16243 16488 16489
s 216
= 1 16481
+ 216 0
s 16493
+ 12626 0
s 16495
= 16496 193
add0 216
law 16498
refl 16494
law 16500
subst 16497 16493 216 16499 16501
addS 216 0
law 16503
subst 16482 16494 16491 16502 16504
refl 16480
law 16506
subst 16492 16480 16491 16505 16507
= 15774 193
refl 16478
law 16510
subst 16509 193 216 15030 16511
subst 16479 16491 16480 16508 16512
subst 16479 16480 16243 16490 16513
* 16478 16407
refl 16515
law 16516
subst 16477 16478 16243 16514 16517
subst 15778 16408 16245 16475 16518
subst 15778 16245 15786 16405 16519
subst 15778 15786 15789 16242 16520
subst 15772 193 5 15773 16521
mp 15765 15766 16522
intro 16523
mp 15762 1456 16524
intro 16525
gen 16526
mp 196 15755 16527
intro 16528
dne 16529
intro 16530
gen 16531
mp 347 15753 16532
intro 16533
spec 198 1 1456
= 0 1
imp 16536 89
imp 229 16537
spec 189 0 1456
spec 16538 1 16539
mp 229 16540 1456
subst 2751 1 0 1456 2854
mp 16536 16541 16542
intro 16543
mp 192 16535 16544
intro 16545
gen 16546
mp 338 16534 16547
intro 16548
imp 316 89
all 16550
= 11034 17
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
imp 616 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
* 193 5
spec 300 16562 1456
spec 16561 17 16563
imp 624 89
all 16565
imp 16566 89
spec 16565 1 1456
imp 11041 624
* 381 1
+ 16570 5
= 16571 512
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 9910 16576
imp 16577 89
imp 16578 10328
all 16579
= 309 519
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 307 16585
imp 16586 89
= 519 318
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 307 16592
imp 16593 89
imp 16587 16594
all 16595
all 16596
spec 329 112 1456
spec 16597 17 16598
spec 16580 5 16599
spec 16569 1 16600
mp 316 16601 1456
mp 325 16568 16602
intro 16603
mp 16567 1456 16604
intro 16605
gen 16606
mp 16551 16564 16607
intro 16608
dne 16609
gen 16610
gen 16611
gen 16612
mp 336 16549 16613
intro 16614
mp 315 1456 11176
intro 16616
dne 16617
mp 307 1456 16618
mp 313 1456 1456
intro 16620
intro 16621
mp 315 1456 16622
intro 16623
dne 16624
spec 464 1 1456
= 364 1
= 1 11189
subst 16628 309 127 1456 11200
subst 16627 309 318 11201 16629
mp 319 16626 16630
intro 16631
mp 466 1456 16632
intro 16633
gen 16634
mp 312 16625 16635
intro 16636
dne 16637
mp 322 16619 16638
intro 16639
intro 16640
gen 16641
gen 16642
gen 16643
gen 16644
mp 330 16615 16645
intro 16646
= 289 168
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 287 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 299 16657
all 16658
= 7 168
imp 16660 89
all 16661
imp 16662 89
+ 15756 5
= 16664 0
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 16663 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
ind 299
+ 58 0
= 16676 0
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 220 16681
imp 16682 89
spec 16672 0 1456
mp 220 1456 14945
* 193 0
+ 16686 0
= 16687 0
spec 16678 0 1456
* 6 0
+ 16690 0
= 16691 1
mul0 193
law 16693
add0 16686
law 16695
subst 16692 16686 0 16694 16696
mp 16688 16689 16697
intro 16698
mp 16680 16685 16699
intro 16700
mp 16683 16684 16701
intro 16702
mp 16674 16675 16703
+ 571 5
= 16705 283
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 14048 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
mp 293 1456 1456
intro 16716
intro 16717
mp 295 1456 16718
intro 16719
dne 16720
+ 11238 5
= 16722 561
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
imp 14143 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
= 6 283
imp 16733 89
s 168
+ 16735 1
= 16736 561
imp 16737 89
all 16738
imp 16739 89
+ 571 168
= 16741 283
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 16740 16746
imp 16747 89
spec 16730 6 1456
imp 14979 89
s 283
+ 16751 1
= 16752 5
imp 16753 89
all 16754
imp 16755 89
imp 16750 16756
imp 10353 16757
spec 210 6 1456
spec 16758 283 16759
mp 10296 16760 1456
mp 16734 16761 1456
mp 16740 1456 16762
+ 288 6
= 16764 168
spec 16743 1 1456
+ 568 168
= 16767 1
s 289
s 11223
= 16770 193
refl 16769
law 16772
subst 16771 289 17 1456 16773
addS 288 5
law 16775
subst 16768 16769 168 16774 16776
mp 16765 16766 16777
intro 16778
mp 16745 16763 16779
intro 16780
mp 16748 16749 16781
intro 16782
mp 16732 1456 16783
intro 16784
+ 571 0
= 16786 283
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 12002 16791
imp 16792 89
spec 16730 0 1456
spec 220 112 1456
mp 12002 1456 16795
* 283 193
+ 16797 0
= 16798 168
spec 16788 193 1456
+ 11668 0
= 16801 1
+ 288 283
= 11508 1
+ 64 1
+ 64 168
= 16805 16806
= 1 561
= 1 168
refl 6
law 16810
subst 16809 6 283 1456 16811
refl 283
law 16813
subst 16808 283 6 16812 16814
+ 58 6
refl 16816
law 16817
subst 16807 6 283 16815 16818
subst 16804 16764 168 16777 16819
mulS 283 1
law 16821
add0 16797
law 16823
subst 16802 16797 16803 16822 16824
subst 16802 16803 168 16820 16825
mp 16799 16800 16826
intro 16827
mp 16790 16796 16828
intro 16829
mp 16793 16794 16830
intro 16831
mp 16732 1456 16832
intro 16833
mp 16734 16785 16834
intro 16835
dne 16836
mp 16732 1456 16837
intro 16838
gen 16839
mp 292 16721 16840
intro 16841
dne 16842
intro 16843
mp 295 1456 11397
intro 16845
dne 16846
mp 287 16844 16847
mp 16715 1456 16848
intro 16849
gen 16850
mp 298 1456 16851
intro 16852
dne 16853
intro 16854
gen 16855
mp 16659 16704 16856
gen 16857
mp 301 16647 16858
intro 16859
= 8 283
imp 16861 89
all 16862
imp 16863 89
imp 16864 268
imp 229 16865
all 16866
imp 16867 272
imp 16868 89
imp 16869 89
imp 229 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 280 16875
all 16876
= 8 0
imp 16878 89
all 16879
imp 16880 89
imp 16881 268
imp 229 16882
all 16883
imp 16884 200
imp 16885 89
imp 16886 89
imp 229 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
ind 280
= 59 168
imp 16894 89
all 16895
imp 16896 89
imp 16881 16897
imp 229 16898
all 16899
imp 102 89
imp 16900 16901
imp 16902 89
imp 16903 89
imp 220 16904
imp 16905 89
spec 16890 193 1456
= 216 0
imp 16908 89
all 16909
imp 16910 89
spec 181 0 1456
imp 108 229
imp 225 16913
all 16914
spec 125 51 1456
spec 16915 1 16916
spec 16914 0 16917
mp 229 16918 1456
mp 16881 16919 1456
mp 16911 16912 16920
intro 16921
dne 16922
intro 16923
intro 16924
gen 16925
mp 16900 1456 16926
mp 102 16927 11016
intro 16928
mp 16903 16685 16929
intro 16930
mp 16906 16907 16931
intro 16932
mp 16892 16893 16933
= 8 561
imp 16935 89
all 16936
imp 16937 89
imp 16938 268
imp 229 16939
all 16940
imp 635 89
imp 16941 16942
imp 16943 89
imp 16944 89
imp 229 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
* 5 168
= 216 16951
imp 16952 89
all 16953
imp 16954 89
* 17 283
= 59 16956
imp 16957 89
all 16958
imp 16959 89
imp 16864 16960
imp 229 16961
all 16962
= 113 16951
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
imp 16963 16968
imp 16969 89
imp 16970 89
imp 16955 16971
imp 16972 89
spec 16948 16220 1456
= 216 168
imp 16975 89
all 16976
imp 16977 89
spec 236 1 1456
spec 235 6 16979
mp 229 16980 1456
spec 220 5 1456
mp 16978 16981 16982
mp 16955 1456 16983
imp 16809 89
= 70 112
imp 16986 89
all 16987
imp 16988 89
= 70 148
imp 16990 89
all 16991
imp 16992 89
imp 16989 16993
spec 249 1 1456
spec 248 5 16995
spec 16994 168 16996
imp 363 416
imp 229 16998
spec 16999 1 1456
mp 229 17000 1456
spec 251 17 14265
spec 209 168 11774
mp 16864 17003 1456
mp 16985 17004 1456
mp 287 17002 17005
mp 264 17001 17006
mp 268 16997 17007
mp 16960 1456 17008
intro 17009
= 64 16951
spec 16958 5 1456
= 8032 16956
subst 2751 1 168 1456 2854
* 1 283
= 288 17015
spec 66 168 1456
spec 17016 5 17017
subst 17013 168 1 17014 17018
mp 17011 17012 17019
intro 17020
mp 16960 1456 17021
intro 17022
mp 16985 17010 17023
intro 17024
dne 17025
intro 17026
intro 17027
gen 17028
mp 16963 1456 17029
= 8 16951
imp 17031 89
all 17032
imp 17033 89
spec 10052 1 10053
spec 11941 16220 17035
mp 121 17036 1456
spec 259 1 1456
spec 258 6 17038
mp 16978 17039 16982
mp 17034 17037 17040
mp 16967 17030 17041
intro 17042
mp 16970 16984 17043
intro 17044
mp 16973 16974 17045
intro 17046
intro 17047
mp 121 1456 1456
intro 17049
intro 17050
mp 273 1456 17051
intro 17052
dne 17053
mp 121 17048 17054
intro 17055
mp 271 1456 1456
intro 17057
intro 17058
mp 273 1456 17059
intro 17060
dne 17061
mp 271 17056 17062
intro 17063
mp 274 1456 1456
intro 17065
intro 17066
mp 276 1456 17067
intro 17068
dne 17069
mp 274 17064 17070
intro 17071
mp 276 1456 10253
intro 17073
dne 17074
mp 229 17072 17075
intro 17076
mp 277 17077 1456
mp 16950 1456 17078
intro 17079
gen 17080
mp 279 1456 17081
intro 17082
dne 17083
intro 17084
gen 17085
mp 16877 16934 17086
gen 17087
mp 282 16860 17088
intro 17089
+ 12467 1
= 17091 69
imp 17092 89
all 17093
imp 17094 89
= 25 12467
imp 17096 89
all 17097
imp 17098 89
= 113 13248
imp 17100 89
all 17101
imp 17102 89
+ 13248 1
= 17104 5
imp 17105 89
all 17106
imp 17107 89
imp 17108 121
imp 17103 17109
spec 11942 12464 11943
spec 17110 59 17111
= 5 12464
spec 11781 12464 11782
= 1 12467
refl 12464
law 17116
subst 17115 12464 5 12489 17117
mp 17113 17114 17118
mp 17099 17112 17119
= 17104 148
imp 17121 89
all 17122
imp 17123 89
imp 229 17124
imp 14074 17125
= 147 894
imp 17127 89
all 17128
imp 17129 89
imp 108 17130
imp 11994 17131
all 17132
= 2171 112
imp 17134 89
all 17135
imp 17136 89
+ 5683 1
= 17138 148
imp 17139 89
all 17140
imp 17141 89
imp 108 17142
imp 17137 17143
all 17144
all 17145
spec 157 5 1456
spec 17146 5 17147
spec 17133 51 17148
spec 17126 1 17149
mp 10288 17150 10290
mp 229 17151 1456
mp 17095 17120 17152
intro 17153
gen 17154
gen 17155
mp 260 17090 17156
intro 17157
+ 14982 1
= 17159 14980
imp 17160 89
all 17161
imp 17162 89
= 8614 18
imp 17164 89
all 17165
imp 17166 89
imp 17167 11939
all 17168
spec 166 5 1456
spec 17169 1 17170
spec 164 51 17171
= 169 14980
imp 17173 89
all 17174
imp 17175 89
= 17159 168
imp 17177 89
all 17178
imp 17179 89
+ 13399 1
= 17181 283
imp 17182 89
all 17183
imp 17184 89
= 17181 5
imp 17186 89
all 17187
imp 17188 89
imp 10353 17189
imp 17185 17190
+ 12638 1
= 17192 17
imp 17193 89
all 17194
imp 17195 89
= 17192 5
imp 17197 89
all 17198
imp 17199 89
imp 108 17200
imp 17196 17201
all 17202
spec 125 14980 1456
spec 17203 6 17204
spec 17191 15011 17205
= 14980 6
imp 14984 17189
spec 110 14980 1456
spec 17208 6 17209
subst 16809 6 12626 15000 16811
subst 14984 12626 6 17211 14981
mp 17207 17210 17212
mp 17180 17206 17213
= 7 14980
imp 17215 89
all 17216
imp 17217 89
= 665 168
imp 17219 89
all 17220
imp 17221 89
imp 186 10353
imp 17222 17223
spec 10366 193 10367
spec 17224 15011 17225
mp 173 17226 1456
= 193 15011
imp 15010 186
spec 110 193 1456
spec 17229 15011 17230
subst 15014 15011 216 15013 15028
subst 15010 216 15011 17232 15030
mp 17228 17231 17233
mp 17218 17227 17234
mp 17176 17214 17235
mp 17163 17172 17236
intro 17237
gen 17238
gen 17239
mp 253 17158 17240
intro 17241
= 896 348
imp 17243 89
all 17244
imp 17245 89
* 112 64
= 17247 69
spec 17244 64 1456
* 127 8170
= 17250 1
* 238 5
* 894 17
= 17253 8032
refl 17252
law 17255
subst 17254 238 17 1456 17256
= 1 17253
spec 13752 1 13753
spec 8114 5 17259
subst 17258 17252 17247 17260 17256
subst 17251 17252 69 17257 17261
mp 17248 17249 17262
intro 17263
mp 17246 1456 17264
intro 17265
gen 17266
mp 241 1456 17267
intro 17268
dne 17269
intro 17270
gen 17271
gen 17272
gen 17273
mp 250 17242 17274
intro 17275
+ 14545 1
= 17277 69
imp 17278 89
all 17279
imp 17280 89
= 216 14545
imp 17282 89
all 17283
imp 17284 89
= 17277 5
imp 17286 89
all 17287
imp 17288 89
imp 17289 229
imp 17285 17290
spec 16915 14545 16916
spec 17291 59 17292
= 51 14545
= 51 1
imp 17295 229
spec 110 51 1456
spec 17296 14545 17297
= 1 14545
refl 14545
law 17300
subst 17299 14545 51 14560 17301
mp 17294 17298 17302
mp 17285 17293 17303
= 17277 148
imp 17305 89
all 17306
imp 17307 89
imp 229 17308
imp 493 17309
= 12014 894
imp 17311 89
all 17312
imp 17313 89
imp 108 17314
imp 359 17315
all 17316
spec 12029 5 12030
spec 17317 51 17318
spec 17310 1 17319
mp 225 17320 1456
mp 229 17321 1456
mp 17281 17304 17322
intro 17323
intro 17324
gen 17325
gen 17326
mp 237 17276 17327
intro 17328
imp 97 220
spec 175 0 1456
spec 17330 1 17331
mp 97 17332 14030
gen 17333
mp 221 17329 17334
intro 17335
spec 10366 1 10367
spec 14024 5 17337
spec 10778 1 10779
mp 108 17339 1456
mp 187 17340 1456
mp 186 17338 17341
mp 204 17342 1456
mp 10344 10345 17343
intro 17344
dne 17345
intro 17346
intro 17347
gen 17348
gen 17349
mp 215 17336 17350
intro 17351
mp 192 16535 1456
= 562 112
imp 17354 89
all 17355
imp 17356 89
spec 17355 1 1456
+ 561 5
= 17359 1
= 1 133
refl 135
law 17362
subst 17361 135 17 1456 17363
subst 2484 17 135 17364 2612
= 17359 128
+ 51 1667
+ 112 193
+ 127 6
= 1 17369
= 17369 1
+ 112 216
+ 127 12626
= 17373 1
+ 51 113
+ 51 7123
= 17376 216
refl 17375
law 17378
subst 17377 113 1667 1671 17379
+ 127 216
+ 51 128
= 17381 17382
spec 8451 51 8452
spec 17383 1 17384
subst 17374 17375 17367 17380 17385
= 17369 128
refl 17368
law 17388
subst 17387 193 216 15030 17389
subst 17371 17372 17367 17386 17390
subst 17370 17368 17367 17391 17389
+ 13203 1
+ 12609 5
= 17394 1
+ 12609 1
= 17396 17382
spec 14436 112 14437
spec 17397 1 17398
subst 17395 17375 17367 17380 17399
= 17359 13
refl 665
law 17402
subst 17401 283 13203 13416 17403
subst 17360 17393 17367 17400 17404
subst 17360 17367 17368 17392 17405
subst 17366 193 5 15773 17406
subst 17360 135 17 17365 17407
mp 14019 17358 17408
intro 17409
mp 17357 1456 17410
intro 17411
gen 17412
mp 196 17353 17413
intro 17414
dne 17415
mp 14022 1456 17416
intro 17417
= 112 113
= 1 1431
refl 1433
law 17421
subst 17420 1433 17 15396 17422
subst 17419 0 1 16542 17423
subst 2524 25 5 1456 17424
mp 37 1456 17425
intro 17426
dne 17427
mp 14022 1456 17428
intro 17429
mp 192 17418 17430
intro 17431
dne 17432
mp 14022 1456 17433
intro 17434
gen 17435
mp 107 1456 17436
intro 17437
dne 17438
intro 17439
intro 17440
gen 17441
gen 17442
mp 211 17352 17443
intro 17444
imp 186 89
= 8 168
imp 17447 89
all 17448
imp 17449 89
imp 17446 17450
all 17451
imp 206 17452
all 17453
imp 97 89
imp 17455 16881
all 17456
ind 206
mp 97 1456 14030
intro 17459
dne 17460
intro 17461
gen 17462
mp 17457 17458 17463
= 25 283
imp 17465 89
all 17466
imp 17467 89
spec 175 1 1456
spec 174 17 17469
imp 16942 363
spec 17471 1 1456
= 562 6
imp 17473 89
all 17474
imp 17475 89
imp 635 17476
spec 175 17 1456
spec 17477 1 17478
mp 121 17479 1456
subst 10363 193 5 15773 17480
mp 14022 1456 17481
intro 17482
mp 272 17472 17483
mp 264 17470 17484
subst 16938 193 5 15773 17485
mp 17468 1456 17486
intro 17487
gen 17488
mp 196 17353 17489
intro 17490
dne 17491
mp 17450 1456 17492
intro 17493
spec 97 6 1456
subst 16864 0 1 16542 17495
mp 17450 1456 17496
intro 17497
mp 192 17494 17498
intro 17499
dne 17500
intro 17501
gen 17502
intro 17503
gen 17504
mp 17454 17464 17505
mp 207 17445 17506
intro 17507
= 193 0
imp 17509 89
= 6 193
imp 17511 89
all 17512
imp 17513 89
imp 17510 17514
imp 198 17515
all 17516
= 0 0
imp 17518 89
= 0 193
imp 17520 89
all 17521
imp 17522 89
imp 17519 17523
ind 198
refl 0
law 17526
mp 17518 1456 17527
intro 17528
dne 17529
intro 17530
mp 17524 17525 17531
= 193 193
spec 17512 1 1456
refl 193
law 17535
mp 17533 17534 17536
intro 17537
intro 17538
intro 17539
gen 17540
mp 17517 17532 17541
mp 199 17508 17542
intro 17543
mp 186 17338 1456
spec 110 1 1456
spec 109 5 17546
subst 2623 5 1 1456 2739
mp 2751 17547 17548
mp 204 17545 17549
mp 10344 10345 17550
intro 17551
intro 17552
gen 17553
gen 17554
mp 190 17544 17555
intro 17556
nz 1
law 17558
+ 5 193
= 17560 14985
+ 1 6
= 17562 15016
= 6 0
imp 17563 17564
+ 1 168
= 17566 13
= 168 5
imp 17567 17568
all 17569
spec 46 193 1456
spec 17570 0 17571
spec 17565 5 17572
+ 17 6
= 17574 1
= 1 1433
refl 14985
law 17577
subst 17576 14985 5 14990 17578
subst 14963 5 14985 17579 1456
+ 17 12626
= 17581 1
+ 17 216
= 17583 14973
spec 12710 51 12711
spec 17584 1 17585
subst 17582 13878 14960 14971 17586
= 17574 25
refl 17560
law 17589
subst 17588 193 216 15030 17590
subst 17575 13877 14960 17587 17591
subst 17575 14960 7 15005 17592
subst 17575 7 14985 17580 17593
mp 17561 17573 17594
mp 17509 17559 17595
mp 89 1456 17596
intro 17597
gen 17598
mp 179 1456 17599
intro 17600
dne 17601
intro 17602
gen 17603
mp 182 17557 17604
intro 17605
spec 17220 1 1456
+ 283 5
= 17608 193
= 1 135
refl 25
law 17611
subst 17610 25 5 1456 17612
subst 2623 5 25 17613 2739
= 17608 1
+ 51 42
s 25
s 135
= 1 17618
= 17618 1
+ 42 51
+ 9178 51
= 17622 1
+ 1 14964
spec 13879 17 13881
+ 1 14982
+ 5 13399
= 17627 8
refl 17626
law 17629
subst 17628 14982 14964 15391 17630
+ 9178 1
= 17632 8585
spec 22 17 5806
spec 17633 51 17634
subst 17623 17626 17624 17631 17635
subst 17623 17624 17616 17625 17636
s 42
= 1 17622
+ 42 0
s 17640
+ 9178 0
s 17642
= 17643 193
add0 42
law 17645
refl 17641
law 17647
subst 17644 17640 42 17646 17648
addS 42 0
law 17650
subst 17623 17641 17638 17649 17651
refl 17621
law 17653
subst 17639 17621 17638 17652 17654
= 17618 193
refl 17617
law 17657
subst 17656 25 42 9208 17658
subst 17620 17638 17621 17655 17659
subst 17620 17621 17616 17637 17660
subst 17619 17617 17616 17661 17658
+ 13203 5
= 17663 1
+ 51 135
= 17665 216
refl 14973
law 17667
subst 17666 25 42 9208 17668
= 17393 17375
spec 14436 17 14437
spec 17670 1 17671
subst 17664 14973 17616 17669 17672
= 17608 13
refl 169
law 17675
subst 17674 168 14964 15406 17676
subst 17615 14972 17616 17673 17677
subst 17615 17616 17617 17662 17678
subst 17609 25 5 17614 17679
mp 170 17607 17680
intro 17681
mp 17222 1456 17682
intro 17683
gen 17684
mp 107 1456 17685
intro 17686
dne 17687
intro 17688
gen 17689
gen 17690
mp 176 17606 17691
intro 17692
spec 130 1 1456
+ 113 5
= 17695 18
= 8614 113
= 7123 112
imp 17697 17698
= 9665 8
= 847 5
imp 17700 17701
all 17702
spec 40 113 1456
spec 17703 17 17704
spec 17699 5 17705
+ 7123 17
= 17707 1
+ 1 9178
+ 133 5
= 1 17710
= 17710 1
+ 739 5
= 17713 1
+ 5 1667
spec 32 112 12726
+ 17 7123
= 17717 25
refl 8585
law 17719
subst 17718 113 1667 1671 17720
+ 739 1
= 17722 8459
spec 8410 112 8411
spec 17723 1 17724
subst 17714 8585 17715 17721 17725
subst 17714 17715 17709 17716 17726
= 17710 13
refl 159
law 17729
subst 17728 135 9178 9464 17730
subst 17712 17632 17709 17727 17731
subst 17711 159 17709 17732 17730
+ 1667 5
+ 7288 17
= 17735 1
+ 1 135
= 8470 8
refl 17737
law 17739
subst 17738 135 9178 9464 17740
+ 7288 1
= 17742 8588
spec 22 112 5806
spec 17743 5 17744
subst 17736 17737 17709 17741 17745
= 17707 42
refl 17695
law 17748
subst 17747 113 1667 1671 17749
subst 17708 17734 17709 17746 17750
subst 17708 17709 159 17733 17751
subst 17708 159 18 1456 17752
mp 17696 17706 17753
mp 114 17694 17754
intro 17755
mp 132 1456 17756
intro 17757
gen 17758
mp 162 1456 17759
intro 17760
dne 17761
intro 17762
gen 17763
gen 17764
gen 17765
mp 167 17693 17766
intro 17767
+ 6506 1
= 17769 146
imp 17770 89
all 17771
imp 17772 89
+ 919 1
= 17774 6506
imp 17775 89
all 17776
imp 17777 89
+ 8034 896
+ 6506 17779
= 17780 146
spec 17776 17779 1456
+ 878 64
+ 919 17783
= 17784 8052
= 1 1488
refl 475
law 17787
subst 17786 475 127 1456 17788
subst 11191 127 475 17789 11193
* 1488 5
+ 878 17791
+ 919 17792
* 1488 1
= 17793 17794
= 1 7123
refl 113
law 17797
subst 17796 113 17 1456 17798
subst 2484 17 113 17799 2612
= 17793 1
+ 8034 6576
+ 6661 17802
+ 64 17803
* 475 113
* 1488 7123
= 1 17806
= 17806 1
+ 5 364
* 17809 1667
+ 17 512
* 17811 7288
= 17812 1
+ 64 8034
+ 17814 7506
+ 8170 878
+ 17816 7509
= 17817 1
+ 8034 7506
+ 64 17819
+ 878 7509
+ 8170 17821
= 17822 13088
+ 878 7408
+ 5691 14421
= 17824 17825
spec 15449 6661 15450
spec 17826 6576 17827
refl 17820
law 17829
subst 17823 17819 17803 17828 17830
+ 17816 1
+ 8170 14421
= 17832 17833
spec 13194 8034 13195
spec 17834 7506 17835
subst 17818 17820 17804 17831 17836
* 5 1667
+ 17838 7583
* 17 7288
+ 17840 7584
= 17841 1
+ 17814 7583
+ 17816 7584
= 17844 17832
refl 17843
law 17846
subst 17845 7583 7506 7603 17847
+ 1 7584
= 17841 17849
= 17840 1
+ 59 8034
+ 69 878
= 17853 15273
refl 17852
law 17855
subst 17854 59 64 14481 17856
spec 12480 1 12481
spec 72 112 17858
subst 17851 17852 17814 17857 17859
refl 17839
law 17861
subst 17850 17838 17814 17860 17862
subst 17842 17843 17815 17848 17863
* 17811 1
+ 70 799
= 17865 17866
* 135 1
+ 238 59
= 17868 17869
all 17870
spec 80 5 1456
spec 17871 364 17872
spec 17867 1667 17873
subst 17813 17839 17815 17864 17874
subst 17813 17815 17804 17837 17875
* 17809 113
* 17811 7123
= 17878 17865
refl 17877
law 17880
subst 17879 113 1667 1671 17881
* 1 7123
= 17806 17883
spec 8540 5 8541
refl 17805
law 17886
subst 17884 475 17809 17885 17887
subst 17808 17877 17810 17882 17888
subst 17808 17810 17804 17876 17889
subst 17807 17805 17804 17890 17887
+ 6661 8034
+ 64 17892
+ 6576 17893
+ 5691 878
+ 8170 17895
+ 6580 17896
= 17897 1
+ 6576 17892
+ 64 17899
+ 6580 17895
+ 8170 17901
= 17902 13088
= 17901 1
+ 6576 8034
+ 6661 17905
+ 6580 878
+ 5691 17907
= 17908 7408
spec 6655 8034 6656
refl 17906
law 17911
subst 17909 17905 17802 17910 17912
spec 7447 8034 7454
subst 17904 17906 17803 17913 17914
refl 17900
law 17916
subst 17903 17899 17803 17915 17917
+ 6580 13088
+ 8170 6653
= 17919 17920
spec 7452 64 7453
spec 17921 17892 17922
subst 17898 17900 17804 17918 17923
* 475 1
+ 8034 17925
+ 6576 17926
+ 6580 17792
= 17928 6653
= 17792 1
+ 64 6661
+ 8034 17931
+ 8170 5691
+ 878 17933
= 17934 1
+ 8034 6661
+ 64 17936
+ 878 5691
+ 8170 17938
= 17939 13088
spec 15274 6661 15275
refl 17937
law 17942
subst 17940 17936 17892 17941 17943
+ 878 13088
= 17945 17833
spec 15449 64 15450
spec 17946 6661 17947
subst 17935 17937 17893 17944 17948
= 17792 14421
= 17791 1
* 17809 1
* 17811 5
= 17953 1
+ 59 730
+ 69 797
= 17956 1
+ 64 730
+ 8170 797
= 17959 13088
refl 17958
law 17961
subst 17960 730 6661 7483 17962
= 17956 7487
refl 17955
law 17965
subst 17964 59 64 14481 17966
subst 17957 17958 17931 17963 17967
spec 17867 1 17873
subst 17954 17955 17931 17968 17969
= 17791 64
refl 17925
law 17972
subst 17971 475 17809 17885 17973
subst 17951 17952 17931 17970 17974
refl 17926
law 17976
subst 17950 17925 17931 17975 17977
subst 17930 17932 17893 17949 17978
refl 17927
law 17980
subst 17929 17926 17893 17979 17981
+ 1 17792
= 17793 17983
+ 6506 17926
refl 17985
law 17986
subst 17984 6506 6576 6670 17987
subst 17801 17927 17894 17982 17988
subst 17801 17894 17804 17924 17989
subst 17801 17804 17805 17891 17990
subst 17795 113 17 17800 17991
subst 17785 475 127 17790 17992
mp 17781 17782 17993
intro 17994
mp 17778 1456 17995
intro 17996
gen 17997
mp 116 1456 17998
intro 17999
dne 18000
mp 17773 1456 18001
intro 18002
gen 18003
mp 131 1456 18004
intro 18005
dne 18006
intro 18007
intro 18008
gen 18009
gen 18010
gen 18011
gen 18012
mp 158 17768 18013
intro 18014
+ 817 1
= 18016 133
imp 18017 89
all 18018
imp 18019 89
+ 1523 1
= 18021 817
imp 18022 89
all 18023
imp 18024 89
+ 817 8
= 18026 133
spec 18023 8 1456
+ 1523 18
= 18029 1667
+ 1488 1
= 18029 18031
= 18029 1
+ 5 8436
+ 1 18034
+ 475 113
+ 1488 7123
= 1 18037
= 18037 1
+ 17809 1667
+ 17811 7288
= 18041 1
+ 5 8583
spec 32 8436 12726
+ 5 8594
+ 17 8596
= 18046 25
refl 18045
law 18048
subst 18047 8594 8583 8608 18049
+ 17811 1
+ 17 8394
= 18051 18052
spec 8410 364 8411
spec 18053 1667 18054
subst 18042 18045 18043 18050 18055
subst 18042 18043 18035 18044 18056
+ 17809 113
+ 17811 7123
= 18059 18051
refl 18058
law 18061
subst 18060 113 1667 1671 18062
= 18037 8628
refl 18036
law 18065
subst 18064 475 17809 17885 18066
subst 18039 18058 18040 18063 18067
subst 18039 18040 18035 18057 18068
subst 18038 18036 18035 18069 18066
+ 8436 13
+ 9588 1681
= 18072 1
+ 1 17809
+ 112 18074
+ 5 17811
+ 127 18076
= 18077 1
+ 112 17809
+ 1 18079
+ 127 17811
+ 5 18081
= 18082 8
spec 8460 364 8461
refl 18080
law 18085
subst 18083 18079 18034 18084 18086
spec 8589 17809 12858
subst 18078 18080 18035 18087 18088
+ 364 13
+ 112 18090
+ 512 1681
+ 127 18092
= 18093 128
= 18092 1
+ 1 475
+ 5 1488
= 18097 8
refl 18096
law 18099
subst 18098 475 17809 17885 18100
spec 8396 5 8606
subst 18095 18096 18074 18101 18102
refl 18091
law 18104
subst 18094 18090 18074 18103 18105
+ 9588 1
+ 127 8394
= 18107 18108
spec 8490 364 8491
spec 18109 13 18110
subst 18073 18091 18075 18106 18111
subst 18073 18075 18035 18089 18112
+ 8436 8
+ 9588 18
= 18115 18107
refl 18114
law 18117
subst 18116 8 13 12670 18118
+ 1 18
= 18029 18120
refl 18026
law 18122
subst 18121 817 8436 8542 18123
subst 18033 18114 18071 18119 18124
subst 18033 18071 18035 18113 18125
subst 18033 18035 18036 18070 18126
subst 18032 113 17 17800 18127
subst 18030 475 127 17790 18128
mp 18027 18028 18129
intro 18130
mp 18025 1456 18131
intro 18132
gen 18133
mp 116 1456 18134
intro 18135
dne 18136
mp 18020 1456 18137
intro 18138
gen 18139
mp 131 1456 18140
intro 18141
dne 18142
intro 18143
intro 18144
gen 18145
gen 18146
gen 18147
gen 18148
mp 145 18015 18149
intro 18150
= 8587 17
spec 17135 8 1456
+ 364 18
= 18154 1
= 18154 13
= 1 847
subst 18157 7123 112 1456 9854
subst 2341 112 7123 18158 2472
+ 1 7288
+ 847 5
= 1 18161
= 18161 1
+ 1466 5
= 18164 1
+ 5 1668
spec 32 127 12726
+ 17 475
= 18168 25
spec 8207 1 8208
refl 8588
law 18171
subst 18169 128 1668 18170 18172
spec 8407 1 8412
subst 18165 8588 18166 18173 18174
subst 18165 18166 18160 18167 18175
= 18161 13
refl 8614
law 18178
subst 18177 7123 7288 8424 18179
subst 18163 17742 18160 18176 18180
subst 18162 8614 18160 18181 18179
+ 127 13
+ 364 1681
= 18184 1
+ 5 847
= 18186 8
refl 8628
law 18188
subst 18187 7123 7288 8424 18189
spec 8397 1 8398
spec 8450 5 18191
subst 18185 8628 18160 18190 18192
= 18154 2171
refl 8587
law 18195
subst 18194 8 13 12670 18196
subst 18155 18183 18160 18193 18197
subst 18155 18160 8614 18182 18198
subst 18156 7123 112 18159 18199
subst 18155 113 17 17800 18200
mp 18152 18153 18201
intro 18202
mp 17137 1456 18203
intro 18204
gen 18205
mp 116 1456 18206
intro 18207
dne 18208
mp 11939 1456 18209
intro 18210
gen 18211
mp 116 1456 18212
intro 18213
dne 18214
intro 18215
intro 18216
gen 18217
gen 18218
gen 18219
mp 126 18151 18220
intro 18221
= 14985 1
spec 106 0 1456
= 1433 1
subst 18225 5 1 1456 14990
mp 18223 18224 18226
intro 18227
intro 18228
gen 18229
gen 18230
mp 111 18222 18231
intro 18232
= 15011 193
spec 100 51 1456
= 1 6
subst 18236 193 216 15030 17536
subst 15015 216 193 18237 15013
mp 18234 18235 18238
intro 18239
gen 18240
mp 103 18233 18241
intro 18242
spec 95 1 1456
spec 3 1 1456
mp 3 18244 18245
intro 18246
gen 18247
mp 98 18243 18248
intro 18249
= 15016 1
spec 90 0 1456
mp 18251 18252 15020
intro 18253
gen 18254
mp 93 18250 18255
intro 18256
* 69 193
* 5 193
* 17 18259
= 18258 18260
imp 84 18261
all 18262
* 59 0
* 1 0
* 5 18265
= 18264 18266
ind 84
* 69 0
= 18269 1
= 9640 70
= 1 9648
mul0 1
law 18273
refl 18265
law 18275
subst 18272 18265 0 18274 18276
refl 9648
law 18278
subst 18271 0 18265 18277 18279
= 1 9640
mul0 5
law 18282
subst 18281 9648 0 18283 18279
subst 16536 9648 18266 18280 18284
mul0 59
law 18286
subst 18270 0 18266 18285 18287
mp 18267 18268 18288
* 348 6
= 18290 1
+ 82 69
* 348 5
+ 18293 348
= 18294 1
+ 83 69
+ 15695 348
= 18297 1
+ 59 5
* 17 18299
+ 69 17
* 112 18301
= 18302 238
* 17 6
= 1 18304
mulS 5 1
law 18306
refl 18259
law 18308
subst 18305 18259 18299 18307 18309
refl 18300
law 18311
subst 18303 18299 18259 18310 18312
= 1 18302
+ 69 1
* 112 18315
+ 15695 238
= 18316 18317
spec 8131 59 8132
spec 18318 5 18319
subst 18314 18300 18296 18320 18312
subst 18298 18300 18260 18313 18321
= 18294 14769
refl 18292
law 18324
subst 18323 82 83 1456 18325
subst 18295 18296 18260 18322 18326
mulS 69 1
law 18328
subst 18291 18292 18260 18327 18329
intro 18330
gen 18331
mp 18263 18289 18332
gen 18333
gen 18334
mp 87 18257 18335
intro 18336
* 756 5
= 18338 1
* 1 18
* 5 756
= 18341 1
+ 8032 64
+ 8034 8170
= 18344 1
+ 70 64
+ 148 8170
+ 148 1
= 18347 18348
spec 66 1 1456
spec 65 5 18350
refl 18346
law 18352
subst 18349 64 59 18351 18353
+ 1 8170
= 18344 18355
spec 65 17 18350
refl 18343
law 18358
subst 18356 8032 70 18357 18359
subst 18345 18346 77 18354 18360
* 5 113
+ 8034 59
= 18362 18363
spec 73 17 12517
spec 18364 5 18365
subst 18342 18343 77 18361 18366
* 756 1
* 1 756
= 18368 18369
spec 66 18 1456
spec 18370 1 18371
subst 18339 18340 77 18367 18372
gen 18373
gen 18374
gen 18375
mp 81 18337 18376
intro 18377
* 17 17560
* 17 193
+ 69 18380
= 18379 18381
imp 72 18382
all 18383
* 5 15016
+ 59 9648
= 18385 18386
ind 72
* 17 14985
= 18389 1
= 69 1
+ 59 0
+ 69 0
= 18393 18315
refl 18392
law 18395
subst 18394 0 9648 18284 18396
= 1 18393
add0 59
law 18399
subst 18398 18392 59 18400 18396
subst 18391 18392 18386 18397 18401
= 18389 70
refl 18385
law 18404
subst 18403 15016 1 15020 18405
subst 18390 59 18386 18402 18406
mp 18387 18388 18407
* 112 17574
= 18409 1
* 17 9
s 18
* 112 18412
= 18413 1
+ 68 17
* 112 18
+ 18416 112
= 18417 1
+ 71 17
+ 348 148
+ 18420 112
= 18421 1
+ 70 17
+ 69 18423
+ 148 112
+ 348 18425
+ 348 1
= 18426 18427
* 112 6
= 1 18429
mulS 17 1
law 18431
refl 18380
law 18433
subst 18430 18380 18423 18432 18434
refl 18424
law 18436
subst 18428 18423 18380 18435 18437
+ 18420 1
+ 348 18348
= 18439 18440
+ 6466 5
+ 18442 1
+ 6466 8
= 18443 18444
all 18445
spec 23 69 1456
spec 18446 70 18447
spec 18441 17 18448
subst 18422 18424 18381 18438 18449
= 18417 1667
refl 18415
law 18452
subst 18451 68 71 1456 18453
subst 18418 18419 18381 18450 18454
mulS 17 8
law 18456
subst 18414 18415 18381 18455 18457
= 18409 238
addS 5 1
law 18460
refl 18379
law 18462
subst 18459 17560 9 18461 18463
subst 18410 18411 18381 18458 18464
intro 18465
gen 18466
mp 18384 18408 18467
gen 18468
gen 18469
mp 75 18378 18470
intro 18471
= 18259 16562
imp 65 18473
all 18474
= 18265 48
ind 65
= 9648 1
* 0 5
= 1 18479
spec 49 1 1456
refl 48
law 18482
subst 18480 48 0 18481 18483
subst 18478 0 48 18484 18274
mp 18476 18477 18485
= 18304 1
= 18301 1
+ 64 5
* 6 17
= 1 18490
spec 62 1 1456
spec 61 5 18492
refl 16562
law 18494
subst 18491 16562 18489 18493 18495
= 18301 42
refl 18299
law 18498
subst 18497 59 64 1456 18499
subst 18488 18489 16562 18496 18500
subst 18487 18299 16562 18501 18307
intro 18502
gen 18503
mp 18475 18486 18504
gen 18505
mp 67 18472 18506
intro 18507
* 6 193
+ 18259 193
= 18509 18510
imp 61 18511
all 18512
+ 18265 0
= 16686 18514
ind 61
= 16690 1
+ 9648 0
= 1 18518
add0 18265
law 18520
refl 18514
law 18522
subst 18519 18514 18265 18521 18523
subst 16536 18265 18514 18524 18277
subst 18517 0 18514 18525 16694
mp 18515 18516 18526
* 168 6
= 18528 1
+ 15238 168
= 18530 1
+ 60 6
+ 69 5
+ 18533 168
= 18534 1
+ 60 5
s 18536
+ 18533 17
s 18538
= 18539 1
+ 18299 1
s 18541
+ 18301 5
s 18543
= 18544 1
+ 18299 193
+ 18301 6
= 18547 17562
refl 18546
law 18549
subst 18548 18299 18259 18310 18550
= 1 18547
addS 18299 1
law 18553
subst 18552 18546 18542 18554 18550
subst 18545 18546 18510 18551 18555
= 18539 193
+ 18533 1
+ 18315 5
= 18558 18559
+ 445 1
+ 18427 5
= 18561 18562
all 18563
spec 29 59 1456
spec 18564 1 18565
spec 18560 5 18566
refl 18537
law 18568
subst 18557 18536 18541 18567 18569
subst 18540 18542 18510 18556 18570
addS 60 5
law 18572
subst 18535 18537 18510 18571 18573
= 18530 17566
subst 18575 58 60 1456 16818
subst 18531 18532 18510 18574 18576
mulS 6 1
law 18578
subst 18529 16816 18510 18577 18579
intro 18580
gen 18581
mp 18513 18527 18582
gen 18583
mp 63 18508 18584
intro 18585
* 51 193
= 18587 193
imp 56 18588
all 18589
* 51 0
= 18591 0
ind 56
mul0 51
law 18594
mp 18592 18593 18595
* 51 6
= 18597 1
+ 55 51
+ 12900 51
= 18600 1
+ 55 0
s 18602
+ 12900 0
s 18604
= 18605 1
s 55
s 12900
= 18608 193
refl 18607
law 18610
subst 18609 55 1 1456 18611
= 18605 193
add0 55
law 18614
refl 18603
law 18616
subst 18613 18602 55 18615 18617
subst 18606 18607 193 18612 18618
addS 55 0
law 18620
subst 18601 18603 193 18619 18621
mulS 51 1
law 18623
subst 18598 18599 193 18622 18624
intro 18625
gen 18626
mp 18590 18596 18627
mp 57 18586 18628
intro 18629
= 12464 1
+ 18265 1
+ 9648 5
= 18633 1
= 18633 13
refl 18632
law 18636
subst 18635 18265 0 18274 18637
subst 18634 2 1 18245 18638
mulS 1 0
law 18640
subst 18631 18632 1 18639 18641
gen 18642
mp 54 18630 18643
intro 18644
* 0 193
= 18646 0
imp 49 18647
all 18648
* 0 0
= 18650 0
ind 49
mul0 0
law 18653
mp 18651 18652 18654
* 0 6
= 18656 1
+ 48 0
+ 18479 0
= 18659 1
add0 48
law 18661
subst 18660 48 0 1456 18662
mulS 0 1
law 18664
subst 18657 18658 0 18663 18665
intro 18666
gen 18667
mp 18649 18655 18668
mp 50 18645 18669
intro 18670
= 113 25
imp 18672 11222
= 128 8
= 127 5
imp 18674 18675
all 18676
spec 40 17 1456
spec 18677 5 18678
spec 18673 1 18679
= 135 1
= 9178 1
spec 14 5 15012
subst 18682 13 8 18683 1456
subst 18681 42 8 18684 9208
mp 36 18680 18685
intro 18686
gen 18687
gen 18688
gen 18689
mp 47 18671 18690
intro 18691
+ 17 193
= 18693 17560
imp 18694 37
imp 38 18695
all 18696
= 14985 15016
imp 18698 104
ind 38
subst 18225 15016 1 15020 1456
subst 2651 14985 1 18701 17579
intro 18702
mp 18699 18700 18703
= 17617 9
inj 25 8
law 18706
+ 112 6
= 18708 1
subst 18709 17560 9 18461 1456
= 1 18708
addS 17 1
law 18712
refl 18693
law 18714
subst 18711 18693 17617 18713 18715
subst 17620 18693 9 18710 18716
mp 18705 18707 18717
mp 36 1456 18718
intro 18719
intro 18720
gen 18721
mp 18697 18704 18722
gen 18723
gen 18724
mp 41 18692 18725
intro 18726
+ 112 18
= 18728 1
+ 756 5
= 18730 1
+ 1681 1
+ 741 1
= 18733 13115
spec 8410 17 8411
spec 18734 1 18735
= 18730 13
refl 19
law 18738
subst 18737 18 1681 1684 18739
subst 18731 18732 31 18736 18740
= 1 18730
+ 756 1
= 18743 13114
spec 8616 5 8617
spec 18744 1 18745
subst 18742 19 20 18746 18739
subst 18729 19 31 18741 18747
gen 18748
gen 18749
gen 18750
mp 35 18727 18751
intro 18752
+ 17 13
+ 135 17
= 1 18755
spec 8616 1 8617
spec 8409 5 18757
refl 26
law 18759
subst 18756 26 18754 18758 18760
= 18728 113
refl 20
law 18763
subst 18762 8 13 12670 18764
subst 18729 18754 26 18761 18765
subst 18731 20 26 18766 18746
gen 18767
gen 18768
gen 18769
mp 30 18753 18770
intro 18771
+ 18 193
+ 17 17560
= 18773 18774
imp 21 18775
all 18776
+ 8 0
+ 5 15016
= 18778 18779
ind 21
+ 18 0
= 18782 1
= 18 25
= 1 14985
refl 15016
law 18786
subst 18785 15016 1 15020 18787
refl 8
law 18789
subst 18784 1 15016 18788 18790
add0 8
law 18792
subst 18783 8 18779 18791 18793
mp 18780 18781 18794
+ 756 6
= 18796 1
s 19
s 18730
= 18799 1
s 20
s 18728
= 18802 1
+ 17 9
+ 112 18412
= 18805 113
= 1 17574
subst 18807 17560 9 18461 17590
refl 18804
law 18809
subst 18806 9 17560 18808 18810
= 1 18805
addS 17 8
law 18813
subst 18812 18804 18801 18814 18810
subst 18803 18804 18774 18811 18815
= 18799 193
refl 18798
law 18818
subst 18817 19 20 1456 18819
subst 18800 18801 18774 18816 18820
addS 18 1
law 18822
subst 18797 18798 18774 18821 18823
intro 18824
gen 18825
mp 18777 18795 18826
gen 18827
gen 18828
mp 24 18772 18829
intro 18830
= 17560 14955
imp 14 18832
all 18833
= 15016 2
ind 14
+ 0 5
= 1 18837
refl 2
law 18839
subst 18838 2 1 18245 18840
subst 18223 1 2 18841 15020
mp 18835 18836 18842
= 18412 1
s 13
= 1 14958
spec 11 1 1456
spec 10 5 18847
subst 18846 14955 18845 18848 15032
= 18412 193
refl 9
law 18851
subst 18850 8 13 1456 18852
subst 18844 18845 14955 18849 18853
subst 17575 9 14955 18854 18461
intro 18855
gen 18856
mp 18834 18843 18857
gen 18858
mp 16 18831 18859
intro 18860
+ 6 193
s 17560
= 18862 18863
imp 10 18864
all 18865
+ 193 0
= 18867 15017
ind 10
+ 6 0
= 18870 1
subst 17511 1 15016 18788 17536
add0 193
law 18873
subst 18871 193 15017 18872 18874
mp 18868 18869 18875
+ 168 6
= 18877 1
s 7
s 14961
= 18880 1
s 9
s 18412
= 18883 193
refl 18882
law 18885
subst 18884 9 17560 18808 18886
= 18880 193
refl 18879
law 18889
subst 18888 7 9 1456 18890
subst 18881 18882 18863 18887 18891
addS 6 1
law 18893
subst 18878 18879 18863 18892 18894
intro 18895
gen 18896
mp 18866 18876 18897
gen 18898
mp 12 18861 18899
intro 18900
+ 0 193
= 18902 193
imp 3 18903
all 18904
= 2742 0
ind 3
add0 0
law 18908
mp 18906 18907 18909
+ 0 6
= 18911 1
s 2
s 18837
= 18914 193
refl 18913
law 18916
subst 18915 2 1 1456 18917
addS 0 1
law 18919
subst 18912 18913 193 18918 18920
intro 18921
gen 18922
mp 18905 18910 18923
mp 4 18901 18924"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n1 + n4) + (n0 * n18)) = ((n2 + n3) + (n0 * n19))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n18 : Nat, ((n5 = ((n18 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n18 : Nat, ((n7 = ((n18 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n18 : Nat, ((n9 = ((n18 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n6))) → False)) → False) → (((∀ n18 : Nat, ((n5 = ((n18 * (Nat.succ ((Nat.succ n13) * n6))) + n14)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n18 : Nat, ((n7 = ((n18 * (Nat.succ ((Nat.succ n13) * n8))) + n15)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n18 : Nat, ((n9 = ((n18 * (Nat.succ ((Nat.succ n13) * n10))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n13) * n12))) + n17)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n13) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n6))) → False)) → False) → (((∀ n23 : Nat, ((n5 = ((n23 * (Nat.succ ((Nat.succ n18) * n6))) + n19)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n8))) → False)) → False) → (((∀ n23 : Nat, ((n7 = ((n23 * (Nat.succ ((Nat.succ n18) * n8))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n10))) → False)) → False) → (((∀ n23 : Nat, ((n9 = ((n23 * (Nat.succ ((Nat.succ n18) * n10))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n18) * n12))) → False)) → False) → (((∀ n23 : Nat, ((n11 = ((n23 * (Nat.succ ((Nat.succ n18) * n12))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (n23 + ((n1 * n19) + (n2 * n20)))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n6))) → False)) → False) → (((∀ n24 : Nat, ((n5 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n6))) + (n23 + ((n1 * n19) + (n2 * n20))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((n2 * n19) + (n1 * n20))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n8))) → False)) → False) → (((∀ n24 : Nat, ((n7 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n8))) + ((n2 * n19) + (n1 * n20)))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ (n23 + ((n3 * n21) + (n4 * n22)))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n10))) → False)) → False) → (((∀ n24 : Nat, ((n9 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n10))) + (n23 + ((n3 * n21) + (n4 * n22))))) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ ((n4 * n21) + (n3 * n22))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n12))) → False)) → False) → (((∀ n24 : Nat, ((n11 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n12))) + ((n4 * n21) + (n3 * n22)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((n14 + n17) + (n0 * n18)) = ((n15 + n16) + (n0 * n19))) → False)) → False) → False)) → False))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + n4) + (n0 * n5)) = ((n2 + n3) + (n0 * n6))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + 0) + (n0 * n5)) = ((n2 + 0) + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 + 0) + (n0 * n5)) = ((n4 + 0) + (n0 * n6))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 + 0) + (n0 * n5)) = ((n4 + 0) + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 + 0) + (n0 * n5)) = ((n2 + 0) + (n0 * n6))) → False)) → False) → False)) → False)) → False)) → False))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (∃ n19 : Nat, (((n1 + n4) + (n0 * n18)) = ((n2 + n3) + (n0 * n19))))) → (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n18 : Nat, (n5 = ((n18 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) → (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n18 : Nat, (n7 = ((n18 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) → (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n18 : Nat, (n9 = ((n18 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) → (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) → (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n6)))) ∧ (∃ n18 : Nat, (n5 = ((n18 * (Nat.succ ((Nat.succ n13) * n6))) + n14)))) → (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n18 : Nat, (n7 = ((n18 * (Nat.succ ((Nat.succ n13) * n8))) + n15)))) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n18 : Nat, (n9 = ((n18 * (Nat.succ ((Nat.succ n13) * n10))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n13) * n12))) + n17)))) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n18) + n23) = n13)) → (((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n6)))) ∧ (∃ n23 : Nat, (n5 = ((n23 * (Nat.succ ((Nat.succ n18) * n6))) + n19)))) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n8)))) ∧ (∃ n23 : Nat, (n7 = ((n23 * (Nat.succ ((Nat.succ n18) * n8))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n10)))) ∧ (∃ n23 : Nat, (n9 = ((n23 * (Nat.succ ((Nat.succ n18) * n10))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n18) * n12)))) ∧ (∃ n23 : Nat, (n11 = ((n23 * (Nat.succ ((Nat.succ n18) * n12))) + n22)))) → (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (n23 + ((n1 * n19) + (n2 * n20)))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n6)))) ∧ (∃ n24 : Nat, (n5 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n6))) + (n23 + ((n1 * n19) + (n2 * n20))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((n2 * n19) + (n1 * n20))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n8)))) ∧ (∃ n24 : Nat, (n7 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n8))) + ((n2 * n19) + (n1 * n20)))))) ∧ (((∃ n24 : Nat, (((Nat.succ (n23 + ((n3 * n21) + (n4 * n22)))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n10)))) ∧ (∃ n24 : Nat, (n9 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n10))) + (n23 + ((n3 * n21) + (n4 * n22))))))) ∧ ((∃ n24 : Nat, (((Nat.succ ((n4 * n21) + (n3 * n22))) + n24) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n12)))) ∧ (∃ n24 : Nat, (n11 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n12))) + ((n4 * n21) + (n3 * n22)))))))))))))))))))) → (∃ n18 : Nat, (∃ n19 : Nat, (((n14 + n17) + (n0 * n18)) = ((n15 + n16) + (n0 * n19))))))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n4) + (n0 * n5)) = ((n2 + n3) + (n0 * n6))))) → (((∃ n5 : Nat, (∃ n6 : Nat, (((n1 + 0) + (n0 * n5)) = ((n2 + 0) + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((n3 + 0) + (n0 * n5)) = ((n4 + 0) + (n0 * n6)))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((n3 + 0) + (n0 * n5)) = ((n4 + 0) + (n0 * n6))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + 0) + (n0 * n5)) = ((n2 + 0) + (n0 * n6))))))))))))))) :=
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
