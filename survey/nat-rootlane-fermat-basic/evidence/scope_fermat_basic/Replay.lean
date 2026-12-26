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
= 24 0
imp 108 9
all 109
imp 110 9
* 5 2
s 112
+ 113 3
= 114 55
imp 115 9
all 116
imp 117 9
+ 60 112
= 39 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 118 124
imp 125 9
imp 48 126
imp 111 127
all 128
all 129
+ 75 3
= 131 7
imp 132 9
all 133
imp 134 9
+ 14 39
= 13 136
imp 137 9
all 138
imp 139 9
imp 140 9
imp 135 141
imp 142 9
imp 143 9
imp 130 144
imp 145 9
imp 146 9
imp 22 147
imp 148 9
imp 149 9
all 150
imp 151 9
imp 152 9
all 153
imp 154 9
imp 29 127
all 156
all 157
imp 158 91
imp 159 9
imp 160 9
imp 22 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 166 9
all 167
imp 168 9
s 3
= 13 170
imp 171 9
imp 169 172
imp 173 9
imp 174 9
imp 155 175
imp 176 9
imp 177 9
all 178
imp 179 9
imp 180 9
all 181
imp 182 9
s 2
= 3 184
imp 183 185
all 186
= 24 1
imp 188 9
all 189
imp 190 9
imp 191 127
all 192
all 193
* 2 5
s 195
= 131 196
imp 197 9
all 198
imp 199 9
* 3 196
+ 201 39
= 13 202
imp 203 9
all 204
imp 205 9
imp 206 9
imp 200 207
imp 208 9
imp 209 9
imp 194 210
imp 211 9
imp 212 9
imp 22 213
imp 214 9
imp 215 9
all 216
imp 217 9
imp 218 9
all 219
imp 220 9
imp 221 175
imp 222 9
imp 223 9
all 224
imp 225 9
imp 226 9
all 227
imp 228 9
s 184
s 230
= 3 231
imp 229 232
all 233
= 24 2
imp 235 9
all 236
imp 237 9
imp 238 127
all 239
all 240
* 184 5
s 242
= 131 243
imp 244 9
all 245
imp 246 9
* 3 243
+ 248 39
= 13 249
imp 250 9
all 251
imp 252 9
imp 253 9
imp 247 254
imp 255 9
imp 256 9
imp 241 257
imp 258 9
imp 259 9
imp 22 260
imp 261 9
imp 262 9
all 263
imp 264 9
imp 265 9
all 266
imp 267 9
imp 268 175
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
s 231
s 277
s 278
s 279
s 280
s 281
s 282
s 283
s 284
s 285
s 286
s 287
= 3 288
imp 276 289
all 290
= 131 32
imp 292 9
all 293
imp 294 9
v n10
= 24 296
imp 297 9
all 298
imp 299 9
imp 300 127
all 301
all 302
v n8
s 304
* 305 5
s 306
= 131 307
imp 308 9
all 309
imp 310 9
* 3 307
+ 312 39
= 13 313
imp 314 9
all 315
imp 316 9
imp 317 9
imp 311 318
imp 319 9
imp 320 9
imp 303 321
imp 322 9
imp 323 9
imp 22 324
imp 325 9
imp 326 9
all 327
imp 328 9
imp 329 9
all 330
imp 331 9
= 32 170
imp 333 9
imp 169 334
imp 335 9
imp 336 9
imp 332 337
imp 338 9
imp 339 9
all 340
imp 341 9
imp 342 9
all 343
imp 344 9
v n9
= 24 346
imp 347 9
all 348
imp 349 9
imp 350 127
all 351
all 352
s 49
* 354 5
s 355
= 131 356
imp 357 9
all 358
imp 359 9
* 3 356
+ 361 39
= 13 362
imp 363 9
all 364
imp 365 9
imp 366 9
imp 360 367
imp 368 9
imp 369 9
imp 353 370
imp 371 9
imp 372 9
imp 22 373
imp 374 9
imp 375 9
all 376
imp 377 9
imp 378 9
all 379
imp 380 9
imp 381 175
imp 382 9
imp 383 9
all 384
imp 385 9
imp 386 9
all 387
imp 388 9
= 24 5
imp 390 9
all 391
imp 392 9
imp 389 393
imp 345 394
imp 295 395
all 396
all 397
all 398
all 399
+ 39 3
= 401 32
imp 402 9
all 403
imp 404 9
+ 13 3
= 406 5
imp 407 9
all 408
imp 409 9
imp 389 410
imp 345 411
imp 405 412
all 413
all 414
all 415
all 416
= 5 3
= 32 13
imp 418 419
imp 389 420
imp 345 421
all 422
all 423
all 424
all 425
= 24 304
imp 427 9
all 428
imp 429 9
imp 430 127
all 431
all 432
s 25
* 434 5
s 435
= 131 436
imp 437 9
all 438
imp 439 9
* 3 436
+ 441 39
= 13 442
imp 443 9
all 444
imp 445 9
imp 446 9
imp 440 447
imp 448 9
imp 449 9
imp 433 450
imp 451 9
imp 452 9
imp 22 453
imp 454 9
imp 455 9
all 456
imp 457 9
imp 458 9
all 459
imp 460 9
imp 461 175
imp 462 9
imp 463 9
all 464
imp 465 9
imp 466 9
all 467
imp 468 9
+ 184 3
= 470 5
imp 471 9
all 472
imp 473 9
imp 469 474
all 475
all 476
* 2 3
+ 478 1
= 5 479
imp 480 9
all 481
imp 482 9
imp 469 483
all 484
all 485
= 39 170
imp 487 9
imp 169 488
imp 489 9
imp 490 9
imp 332 491
imp 492 9
imp 493 9
all 494
imp 495 9
imp 496 9
all 497
imp 498 9
s 296
= 24 500
imp 501 9
all 502
imp 503 9
imp 504 127
all 505
all 506
s 305
* 508 5
s 509
= 131 510
imp 511 9
all 512
imp 513 9
* 3 510
+ 515 39
= 13 516
imp 517 9
all 518
imp 519 9
imp 520 9
imp 514 521
imp 522 9
imp 523 9
imp 507 524
imp 525 9
imp 526 9
imp 22 527
imp 528 9
imp 529 9
all 530
imp 531 9
imp 532 9
all 533
imp 534 9
imp 535 337
imp 536 9
imp 537 9
all 538
imp 539 9
imp 540 9
all 541
imp 542 9
+ 1 3
= 544 32
imp 545 9
all 546
imp 547 9
= 544 13
imp 548 549
+ 32 3
= 551 1
imp 552 9
all 553
imp 554 9
= 3 0
imp 555 556
imp 557 9
imp 550 558
imp 559 9
* 3 3
s 561
= 5 562
imp 560 563
imp 543 564
imp 499 565
all 566
all 567
all 568
all 569
* 5 5
* 2 571
+ 572 3
* 13 13
= 573 574
imp 575 9
all 576
imp 577 9
imp 560 578
imp 543 579
imp 499 580
all 581
all 582
all 583
all 584
v n12
= 24 586
imp 587 9
all 588
imp 589 9
imp 590 127
all 591
all 592
* 500 5
s 594
= 131 595
imp 596 9
all 597
imp 598 9
* 3 595
+ 600 39
= 13 601
imp 602 9
all 603
imp 604 9
imp 605 9
imp 599 606
imp 607 9
imp 608 9
imp 593 609
imp 610 9
imp 611 9
imp 22 612
imp 613 9
imp 614 9
all 615
imp 616 9
imp 617 9
all 618
imp 619 9
= 25 170
imp 621 9
imp 169 622
imp 623 9
imp 624 9
imp 620 625
imp 626 9
imp 627 9
all 628
imp 629 9
imp 630 9
all 631
imp 632 9
s 586
= 24 634
imp 635 9
all 636
imp 637 9
imp 638 127
all 639
all 640
s 500
* 642 5
s 643
= 131 644
imp 645 9
all 646
imp 647 9
* 3 644
+ 649 39
= 13 650
imp 651 9
all 652
imp 653 9
imp 654 9
imp 648 655
imp 656 9
imp 657 9
imp 641 658
imp 659 9
imp 660 9
imp 22 661
imp 662 9
imp 663 9
all 664
imp 665 9
imp 666 9
all 667
imp 668 9
v n5
= 670 170
imp 671 9
imp 169 672
imp 673 9
imp 674 9
imp 669 675
imp 676 9
imp 677 9
all 678
imp 679 9
imp 680 9
all 681
imp 682 9
s 634
= 24 684
imp 685 9
all 686
imp 687 9
imp 688 127
all 689
all 690
s 642
* 692 5
s 693
= 131 694
imp 695 9
all 696
imp 697 9
* 3 694
+ 699 39
= 13 700
imp 701 9
all 702
imp 703 9
imp 704 9
imp 698 705
imp 706 9
imp 707 9
imp 691 708
imp 709 9
imp 710 9
imp 22 711
imp 712 9
imp 713 9
all 714
imp 715 9
imp 716 9
all 717
imp 718 9
imp 719 491
imp 720 9
imp 721 9
all 722
imp 723 9
imp 724 9
all 725
imp 726 9
= 544 670
imp 728 9
all 729
imp 730 9
+ 1 5
= 732 39
imp 731 733
+ 670 3
= 735 1
imp 736 9
all 737
imp 738 9
= 5 0
imp 739 740
imp 741 9
imp 734 742
imp 743 9
* 2 574
+ 745 3
* 39 39
= 746 747
imp 748 9
all 749
imp 750 9
* 32 32
= 573 752
imp 751 753
+ 747 3
= 755 745
imp 756 9
all 757
imp 758 9
imp 759 556
imp 760 9
imp 754 761
imp 762 9
= 13 3
imp 763 764
imp 744 765
imp 727 766
imp 683 767
imp 633 768
all 769
all 770
all 771
all 772
all 773
all 774
= 3 1
imp 776 9
imp 469 777
all 778
all 779
imp 780 9
imp 775 781
imp 782 9
imp 783 9
imp 585 784
imp 785 9
imp 786 9
imp 570 787
imp 788 9
imp 789 9
imp 486 790
imp 791 9
imp 792 9
imp 477 793
imp 794 9
imp 795 9
imp 426 796
imp 797 9
imp 798 9
imp 417 799
imp 800 9
imp 801 9
imp 400 802
imp 803 9
imp 804 9
imp 291 805
imp 806 9
imp 807 9
imp 234 808
imp 809 9
imp 810 9
imp 187 811
imp 812 9
imp 813 9
imp 107 814
imp 815 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
= 619 989
imp 1027 89
all 1028
imp 1029 89
+ 994 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 232 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1014 104
imp 1050 1051
all 1052
all 1053
all 1054
all 1055
* 5 216
s 1057
+ 1058 1
= 1059 258
imp 1060 89
all 1061
imp 1062 89
+ 263 1057
= 127 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 251 1071
imp 236 1072
all 1073
all 1074
= 619 219
imp 1076 89
all 1077
imp 1078 89
+ 224 127
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 1087 89
imp 1075 1088
imp 1089 89
imp 1090 89
imp 232 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 740 1072
all 1100
all 1101
imp 1102 834
imp 1103 89
imp 1104 89
imp 232 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
= 17 193
imp 1114 89
imp 1113 1115
imp 1116 89
imp 1117 89
imp 1099 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
s 216
= 1 1127
imp 1126 1128
all 1129
= 169 51
imp 1131 89
all 1132
imp 1133 89
imp 1134 1072
all 1135
all 1136
* 216 5
s 1138
= 619 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 127
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
imp 1152 89
imp 1137 1153
imp 1154 89
imp 1155 89
imp 232 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 1118
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
s 1127
s 1173
= 1 1174
imp 1172 1175
all 1176
= 169 216
imp 1178 89
all 1179
imp 1180 89
imp 1181 1072
all 1182
all 1183
* 1127 5
s 1185
= 619 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 127
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1184 1200
imp 1201 89
imp 1202 89
imp 232 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 1118
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
s 1174
s 1220
s 1221
s 1222
s 1223
s 1224
s 1225
s 1226
s 1227
s 1228
s 1229
s 1230
= 1 1231
imp 1219 1232
all 1233
= 619 112
imp 1235 89
all 1236
imp 1237 89
s 146
+ 1239 1
= 1240 148
imp 1241 89
all 1242
imp 1243 89
imp 108 1244
imp 298 1245
imp 1238 1246
all 1247
all 1248
all 1249
all 1250
imp 845 302
all 1252
all 1253
imp 302 1254
all 1255
= 70 5
imp 1257 89
all 1258
imp 1259 89
imp 192 108
imp 1260 1261
all 1262
all 1263
* 5 780
s 1265
+ 1266 1
= 1267 258
imp 1268 89
all 1269
imp 1270 89
+ 263 1265
= 127 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 251 1279
imp 740 1280
all 1281
all 1282
imp 1283 834
imp 1284 89
imp 1285 89
imp 232 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
+ 747 569
= 169 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 1280
all 1300
all 1301
* 252 112
s 1303
+ 1304 1
+ 569 127
s 1306
* 1307 5
s 1308
= 1305 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 1303
= 17 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 89
imp 1302 1323
imp 1324 89
imp 1325 89
imp 232 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1294 1334
all 1335
all 1336
imp 845 1337
all 1338
all 1339
all 1340
= 169 747
imp 1342 89
all 1343
imp 1344 89
imp 1345 1280
all 1346
all 1347
* 846 5
s 1349
= 619 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 127
= 17 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
imp 1363 89
imp 1348 1364
imp 1365 89
imp 1366 89
imp 232 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 968 1280
all 1376
all 1377
imp 1378 1003
imp 1379 89
imp 1380 89
imp 232 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 1260
imp 1375 1390
imp 132 1391
all 1392
all 1393
all 1394
all 1395
all 1396
= 289 252
imp 1398 89
all 1399
imp 1400 89
imp 1389 108
imp 1375 1402
imp 132 1403
imp 1401 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 217 252
imp 1411 89
all 1412
imp 1413 89
imp 1389 186
imp 1375 1415
imp 1238 1416
imp 1414 1417
all 1418
all 1419
all 1420
all 1421
all 1422
v n10
= 169 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 1072
all 1429
all 1430
s 747
* 1432 5
s 1433
= 619 1434
imp 1435 89
all 1436
imp 1437 89
* 1 1434
+ 1439 127
= 17 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1438 1445
imp 1446 89
imp 1447 89
imp 1431 1448
imp 1449 89
imp 1450 89
imp 232 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
= 112 193
imp 1460 89
imp 1113 1461
imp 1462 89
imp 1463 89
imp 1459 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
= 169 780
imp 1473 89
all 1474
imp 1475 89
imp 1476 1072
all 1477
all 1478
s 576
* 1480 5
s 1481
= 619 1482
imp 1483 89
all 1484
imp 1485 89
* 1 1482
+ 1487 127
= 17 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1486 1493
imp 1494 89
imp 1495 89
imp 1479 1496
imp 1497 89
imp 1498 89
imp 232 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 1118
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 186
imp 1472 1516
imp 1238 1517
all 1518
all 1519
all 1520
all 1521
imp 1515 108
imp 1472 1523
imp 132 1524
all 1525
all 1526
all 1527
all 1528
imp 186 89
imp 1530 204
all 1531
all 1532
= 112 17
imp 104 1534
imp 1515 1535
imp 1472 1536
all 1537
all 1538
all 1539
all 1540
imp 1134 272
all 1542
all 1543
= 722 1139
imp 1545 89
all 1546
imp 1547 89
+ 1144 112
= 17 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1544 1557
imp 1558 89
imp 1559 89
imp 232 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
all 1568
imp 1345 1072
all 1570
all 1571
imp 1572 1364
imp 1573 89
imp 1574 89
imp 232 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 1118
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
+ 1127 1
= 1592 5
imp 1593 89
all 1594
imp 1595 89
imp 1591 1596
all 1597
all 1598
* 216 1
+ 1600 51
= 5 1601
imp 1602 89
all 1603
imp 1604 89
imp 1591 1605
all 1606
all 1607
= 169 1480
imp 1609 89
all 1610
imp 1611 89
imp 1612 984
all 1613
all 1614
s 620
* 1616 5
s 1617
= 722 1618
imp 1619 89
all 1620
imp 1621 89
* 1 1618
+ 1623 112
= 17 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1622 1629
imp 1630 89
imp 1631 89
imp 1615 1632
imp 1633 89
imp 1634 89
imp 232 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
* 5 112
= 1 1644
imp 1643 1645
imp 1050 1646
all 1647
all 1648
all 1649
all 1650
= 127 193
imp 1652 89
imp 1113 1653
imp 1654 89
imp 1655 89
imp 1459 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
s 1424
= 169 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 1072
all 1670
all 1671
s 1432
* 1673 5
s 1674
= 619 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 127
= 17 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
imp 1688 89
imp 1672 1689
imp 1690 89
imp 1691 89
imp 232 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 1464
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 550 295
= 113 51
imp 1710 89
all 1711
imp 1712 89
imp 1713 191
imp 1714 89
imp 1709 1715
imp 1716 89
* 1 1
s 1718
= 5 1719
imp 1717 1720
imp 1708 1721
imp 1664 1722
all 1723
all 1724
all 1725
all 1726
* 216 397
+ 1728 1
* 17 17
= 1729 1730
imp 1731 89
all 1732
imp 1733 89
imp 1717 1734
imp 1708 1735
imp 1664 1736
all 1737
all 1738
all 1739
all 1740
= 8 0
imp 1742 89
all 1743
imp 1744 89
imp 1745 191
all 1746
v n12
= 169 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 1072
all 1753
all 1754
* 1665 5
s 1756
= 619 1757
imp 1758 89
all 1759
imp 1760 89
* 1 1757
+ 1762 127
= 17 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1761 1768
imp 1769 89
imp 1770 89
imp 1755 1771
imp 1772 89
imp 1773 89
imp 232 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
= 569 193
imp 1783 89
imp 1113 1784
imp 1785 89
imp 1786 89
imp 1782 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
s 1748
= 169 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 1072
all 1801
all 1802
s 1665
* 1804 5
s 1805
= 619 1806
imp 1807 89
all 1808
imp 1809 89
* 1 1806
+ 1811 127
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1810 1817
imp 1818 89
imp 1819 89
imp 1803 1820
imp 1821 89
imp 1822 89
imp 232 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 252 193
imp 1832 89
imp 1113 1833
imp 1834 89
imp 1835 89
imp 1831 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
s 1796
= 169 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 1072
all 1850
all 1851
s 1804
* 1853 5
s 1854
= 619 1855
imp 1856 89
all 1857
imp 1858 89
* 1 1855
+ 1860 127
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1859 1866
imp 1867 89
imp 1868 89
imp 1852 1869
imp 1870 89
imp 1871 89
imp 232 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 1656
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
+ 51 5
= 1889 127
imp 1401 1890
+ 252 1
= 1892 51
imp 1893 89
all 1894
imp 1895 89
= 5 0
imp 1896 1897
imp 1898 89
imp 1891 1899
imp 1900 89
* 216 1730
+ 1902 1
* 127 127
= 1903 1904
imp 1905 89
all 1906
imp 1907 89
* 112 112
= 1729 1909
imp 1908 1910
+ 1904 1
= 1912 1902
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
imp 1917 89
imp 1911 1918
imp 1919 89
= 17 1
imp 1920 1921
imp 1901 1922
imp 1888 1923
imp 1844 1924
imp 1795 1925
all 1926
all 1927
all 1928
all 1929
all 1930
all 1931
imp 937 89
imp 1591 1933
all 1934
all 1935
imp 1936 89
imp 1932 1937
imp 1938 89
imp 1939 89
imp 1741 1940
imp 1941 89
imp 1942 89
imp 1727 1943
imp 1944 89
imp 1945 89
imp 1608 1946
imp 1947 89
imp 1948 89
imp 1599 1949
imp 1950 89
imp 1951 89
imp 1541 1952
imp 1953 89
imp 1954 89
imp 1529 1955
imp 1956 89
imp 1957 89
imp 1522 1958
imp 1959 89
imp 1960 89
imp 1234 1961
imp 1962 89
imp 1963 89
imp 1177 1964
imp 1965 89
imp 1966 89
imp 1130 1967
imp 1968 89
hyp
mp 893 1970 1970
mp 1130 1970 1970
mp 1177 1970 1970
mp 1234 1970 1970
mp 1522 1970 1970
mp 1529 1970 1970
mp 1541 1970 1970
mp 1599 1970 1970
mp 1608 1970 1970
mp 1727 1970 1970
mp 1741 1970 1970
mp 1932 1970 1970
mp 1936 1982 1970
intro 1983
mp 1939 1981 1984
intro 1985
mp 1942 1980 1986
intro 1987
mp 1945 1979 1988
intro 1989
mp 1948 1978 1990
intro 1991
mp 1951 1977 1992
intro 1993
mp 1954 1976 1994
intro 1995
mp 1957 1975 1996
intro 1997
mp 1960 1974 1998
intro 1999
mp 1963 1973 2000
intro 2001
mp 1966 1972 2002
intro 2003
mp 1969 1971 2004
intro 2005
intro 2006
= 1592 216
imp 2008 89
all 2009
imp 2010 89
spec 181 216 1970
= 8 216
imp 2013 89
all 2014
imp 2015 89
= 1592 17
imp 2017 89
all 2018
imp 2019 89
imp 108 1596
imp 2020 2021
all 2022
spec 125 1127 1970
spec 2023 1 2024
spec 2022 216 2025
imp 1515 1596
spec 1598 5 1970
spec 2027 1 2028
mp 1591 2029 1970
mp 1596 2026 2030
= 289 216
imp 2032 89
all 2033
imp 2034 89
= 8 51
imp 2036 89
all 2037
imp 2038 89
= 25 51
imp 2040 89
all 2041
imp 2042 89
imp 302 108
imp 2043 2044
spec 125 1 1970
spec 124 51 2046
spec 2045 216 2047
spec 110 1 1970
spec 109 51 2049
mp 937 2050 1970
mp 2039 2048 2051
spec 102 51 1970
mp 2035 2052 2053
mp 2016 2031 2054
mp 2011 2012 2055
intro 2056
intro 2057
gen 2058
gen 2059
mp 1936 2007 2060
intro 2061
+ 1728 17
= 2063 1729
+ 1 112
= 2065 13
= 112 5
imp 2066 2067
+ 1 127
= 2069 13
= 127 5
imp 2070 2071
all 2072
spec 46 17 1970
spec 2073 1 2074
spec 2068 1728 2075
+ 1902 112
= 2077 1
+ 1902 5
= 1 2079
mp 1911 1970 1970
intro 2081
intro 2082
mp 1919 1970 2083
intro 2084
dne 2085
v n13
= 169 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 1072
all 2092
all 2093
v n11
s 2095
* 2096 5
s 2097
= 619 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 127
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
imp 2111 89
imp 2094 2112
imp 2113 89
imp 2114 89
imp 232 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
= 576 193
imp 2124 89
imp 1113 2125
imp 2126 89
imp 2127 89
imp 2123 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
s 2087
= 169 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 1072
all 2142
all 2143
s 2096
* 2145 5
s 2146
= 619 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 127
= 17 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
imp 2160 89
imp 2144 2161
imp 2162 89
imp 2163 89
imp 232 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1787
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
= 289 569
imp 2181 89
all 2182
imp 2183 89
imp 2184 1398
+ 569 1
= 2186 51
imp 2187 89
all 2188
imp 2189 89
imp 2190 191
imp 2191 89
imp 2185 2192
imp 2193 89
* 252 252
= 1729 2195
imp 2196 89
all 2197
imp 2198 89
imp 2194 2199
imp 2180 2200
imp 2136 2201
v n14
= 169 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 1072
all 2208
all 2209
* 1796 5
s 2211
= 619 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 127
= 17 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
imp 2225 89
imp 2210 2226
imp 2227 89
imp 2228 89
imp 232 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
= 747 193
imp 2238 89
imp 1113 2239
imp 2240 89
imp 2241 89
imp 2237 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
s 2203
= 169 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 1072
all 2256
all 2257
* 1845 5
s 2259
= 619 2260
imp 2261 89
all 2262
imp 2263 89
* 1 2260
+ 2265 127
= 17 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2264 2271
imp 2272 89
imp 2273 89
imp 2258 2274
imp 2275 89
imp 2276 89
imp 232 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 1464
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
= 289 576
imp 2294 89
all 2295
imp 2296 89
imp 2297 2181
+ 576 1
= 2299 51
imp 2300 89
all 2301
imp 2302 89
imp 2303 191
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 1734
imp 2293 2308
imp 2250 2309
all 2310
v n15
= 169 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 1072
all 2317
all 2318
* 2137 5
s 2320
= 619 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 127
= 17 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
imp 2334 89
imp 2319 2335
imp 2336 89
imp 2337 89
imp 232 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 1656
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
s 2312
= 169 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 1072
all 2360
all 2361
s 2137
* 2363 5
s 2364
= 619 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 127
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2378 89
imp 2362 2379
imp 2380 89
imp 2381 89
imp 232 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 1464
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 1735
imp 2354 2399
all 2400
all 2401
spec 1740 252 1970
spec 2402 127 2403
spec 2311 112 2404
spec 2202 5 2405
mp 1795 2406 1970
mp 1844 2407 1970
mp 1901 2408 1970
mp 1908 2086 2409
refl 1729
law 2411
subst 2080 1729 1909 2410 2412
* 397 397
s 2414
+ 1728 2415
* 1730 1730
s 2417
+ 1902 2418
= 2419 1
s 397
* 2421 2421
s 1730
* 2423 2423
= 2424 1718
= 1 127
= 127 1719
imp 2194 2427
imp 2180 2428
imp 2136 2429
imp 2307 1720
imp 2293 2431
imp 2250 2432
all 2433
imp 2398 1721
imp 2354 2435
all 2436
all 2437
spec 1726 252 1970
spec 2438 127 2439
spec 2434 112 2440
spec 2430 5 2441
mp 1795 2442 1970
mp 1844 2443 1970
mp 1901 2444 1970
refl 112
law 2446
subst 2426 112 2421 2445 2447
refl 2422
law 2449
subst 2425 2421 112 2448 2450
* 5 398
+ 397 2452
+ 397 2453
+ 51 2454
= 1 2424
= 2424 1
+ 51 397
* 2458 2458
+ 51 1730
* 2460 2460
= 2461 1
+ 2458 2453
+ 2460 1
+ 1730 1
+ 51 2465
= 2464 2466
+ 1889 1
+ 51 8
= 2468 2469
all 2470
spec 23 51 1970
spec 2471 397 2472
spec 2467 2453 2473
* 51 2458
* 397 2458
+ 2475 2476
* 51 2460
* 1730 2460
+ 2478 2479
= 2480 1
+ 2458 2476
+ 2460 2479
= 2483 2464
= 2479 1
* 397 51
+ 2486 2414
* 1730 51
+ 2488 2417
= 2489 1
+ 397 2414
+ 1730 2417
= 2492 2465
* 1730 1
* 17 70
= 2494 2495
* 148 1
* 112 59
= 2497 2498
all 2499
spec 86 5 1970
spec 2500 5 2501
spec 2496 397 2502
refl 2491
law 2504
subst 2493 2414 2452 2503 2505
+ 1 2417
= 2489 2507
spec 53 397 1970
refl 2487
law 2510
subst 2508 2486 397 2509 2511
subst 2490 2491 2453 2506 2512
* 1730 289
+ 2488 2494
= 2514 2515
* 1909 8
* 1909 5
* 1909 1
+ 2518 2519
= 2517 2520
all 2521
spec 74 397 1970
spec 2522 51 2523
spec 2516 397 2524
subst 2485 2487 2453 2513 2525
refl 2482
law 2527
subst 2484 2476 2453 2526 2528
+ 1 2479
= 2480 2530
= 2478 1
* 51 51
* 51 397
+ 2533 2534
* 51 1730
+ 2533 2536
= 2537 1
+ 51 2534
+ 51 2536
= 2540 289
spec 56 397 1970
refl 2539
law 2543
subst 2541 2534 397 2542 2544
+ 1 2536
= 2537 2546
spec 56 51 1970
refl 2535
law 2549
subst 2547 2533 51 2548 2550
subst 2538 2539 2458 2545 2551
* 51 289
+ 2533 55
= 2553 2554
* 51 8
+ 218 55
= 2556 2557
all 2558
spec 74 51 1970
spec 2559 51 2560
spec 2555 397 2561
subst 2532 2535 2458 2552 2562
refl 2477
law 2564
subst 2531 2475 2458 2563 2565
subst 2481 2482 2463 2529 2566
* 2460 1
+ 55 2494
= 2568 2569
* 1889 1
+ 55 59
= 2571 2572
all 2573
spec 80 51 1970
spec 2574 397 2575
spec 2570 2458 2576
subst 2462 2477 2463 2567 2577
subst 2462 2463 2455 2474 2578
* 2458 2421
* 2460 2423
= 2581 2568
= 2423 1
+ 397 51
+ 1 1730
= 2465 2585
spec 15 397 1970
spec 2586 51 2587
+ 1730 51
= 1 2589
= 2589 1
+ 397 0
s 2592
+ 1730 0
s 2594
= 2595 193
add0 397
law 2597
refl 2593
law 2599
subst 2596 2592 397 2598 2600
addS 397 0
law 2602
subst 2591 2593 2421 2601 2603
refl 2584
law 2605
subst 2590 2584 2421 2604 2606
subst 2583 2584 2458 2588 2607
refl 2580
law 2609
subst 2582 2421 2458 2608 2610
* 1 2423
= 2424 2612
subst 2613 2421 2458 2608 2450
subst 2457 2580 2459 2611 2614
subst 2457 2459 2455 2579 2615
subst 2456 2422 2455 2616 2450
+ 397 397
+ 51 2452
+ 2618 2619
+ 1730 1730
* 17 1730
* 17 2622
+ 51 2623
+ 2621 2624
= 2625 1
+ 51 2453
+ 397 2627
+ 1730 289
= 2629 2466
+ 1909 8
+ 1909 1
+ 5 2632
= 2631 2633
all 2634
spec 34 397 1970
spec 2635 51 2636
spec 2630 2453 2637
+ 397 2619
+ 397 2639
+ 1730 2624
+ 1730 2641
= 2642 2465
spec 2630 2452 2637
refl 2640
law 2645
subst 2643 2639 2627 2644 2646
+ 2621 1
+ 1730 2465
= 2648 2649
+ 1909 5
+ 2651 1
= 2652 2631
all 2653
spec 23 397 1970
spec 2654 397 2655
spec 2650 2619 2656
subst 2626 2640 2628 2647 2657
subst 2626 2628 2455 2638 2658
+ 2618 2415
+ 2621 2418
= 2661 2648
= 2418 1
+ 2452 51
+ 2623 1
+ 1 2623
= 2665 2666
spec 15 2452 1970
spec 2667 51 2668
s 2452
+ 2623 51
= 1 2671
= 2671 1
+ 2452 0
s 2674
+ 2623 0
s 2676
= 2677 193
add0 2452
law 2679
refl 2675
law 2681
subst 2678 2674 2452 2680 2682
addS 2452 0
law 2684
subst 2673 2675 2670 2683 2685
refl 2664
law 2687
subst 2672 2664 2670 2686 2688
= 2418 193
refl 2415
law 2691
subst 2690 2414 2452 2503 2692
subst 2663 2670 2664 2689 2693
subst 2663 2664 2619 2669 2694
refl 2660
law 2696
subst 2662 2415 2619 2695 2697
+ 1 2418
= 2419 2699
= 1902 1
+ 51 51
* 2702 397
* 2702 1730
= 2704 1
+ 2534 2534
+ 2536 2536
= 2707 1
+ 397 2534
+ 1730 2536
= 2710 2465
refl 2709
law 2712
subst 2711 2534 397 2542 2713
= 2707 2546
refl 2706
law 2716
subst 2715 2534 397 2542 2717
subst 2708 2709 2618 2714 2718
* 2702 1
+ 55 55
= 2720 2721
spec 2574 51 2575
spec 2722 397 2723
subst 2705 2706 2618 2719 2724
* 1 1730
= 1902 2726
= 1 2702
= 2702 1
+ 51 0
s 2730
= 2731 193
add0 51
law 2733
refl 2731
law 2735
subst 2732 2730 51 2734 2736
addS 51 0
law 2738
subst 2729 2731 216 2737 2739
refl 2702
law 2741
subst 2728 2702 216 2740 2742
refl 1728
law 2744
subst 2727 216 2702 2743 2745
subst 2701 2703 2618 2725 2746
refl 2416
law 2748
subst 2700 1728 2618 2747 2749
subst 2420 2660 2620 2698 2750
subst 2420 2620 2455 2659 2751
subst 2420 2455 2422 2617 2752
subst 2420 2422 1909 2451 2753
= 2077 1903
= 2458 112
imp 417 2756
= 128 51
imp 2758 89
all 2759
imp 2760 89
= 397 0
imp 2761 2762
imp 2763 89
imp 2757 2764
imp 2765 89
= 169 2363
imp 2767 89
all 2768
imp 2769 89
imp 2770 1072
all 2771
all 2772
s 2145
* 2774 5
s 2775
= 619 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 127
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
imp 2789 89
imp 2773 2790
imp 2791 89
imp 2792 89
imp 232 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 1836
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 1401 414
imp 1896 191
imp 2811 89
imp 2810 2812
imp 2813 89
= 112 1719
imp 2814 2815
imp 2809 2816
imp 2180 2817
imp 2285 2128
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
s 2251
= 169 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 1072
all 2832
all 2833
s 1845
* 2835 5
s 2836
= 619 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 127
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 89
imp 2834 2851
imp 2852 89
imp 2853 89
imp 232 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 1464
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2194 1720
imp 2870 2871
imp 2826 2872
all 2873
imp 2390 1656
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
s 2355
= 169 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 1072
all 2888
all 2889
s 2363
* 2891 5
s 2892
= 619 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 127
= 17 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
imp 2906 89
imp 2890 2907
imp 2908 89
imp 2909 89
imp 232 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 1464
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 1721
imp 2882 2927
all 2928
all 2929
spec 1726 620 1970
spec 2930 112 2931
spec 2874 17 2932
spec 2818 397 2933
mp 1844 2934 1970
mp 1888 2935 1970
= 2460 1
= 1 2423
refl 2421
law 2939
subst 2938 2421 2458 2608 2940
subst 2937 2421 112 2448 2941
intro 2942
mp 2757 1970 2943
= 2465 0
imp 2945 89
all 2946
imp 2947 89
spec 1746 397 1970
+ 2589 1
+ 0 51
= 2950 2951
imp 2952 89
all 2953
imp 2954 89
+ 0 5
= 2652 2956
imp 2957 89
all 2958
imp 2959 89
= 2632 0
imp 2961 89
all 2962
imp 2963 89
imp 2960 2964
+ 1904 5
+ 2966 1
= 2967 18
imp 2968 89
all 2969
imp 2970 89
= 1912 17
imp 2972 89
all 2973
imp 2974 89
imp 2971 2975
all 2976
spec 166 397 1970
spec 2977 0 2978
spec 2965 51 2979
= 128 2951
imp 2981 89
all 2982
imp 2983 89
= 2950 127
imp 2985 89
all 2986
imp 2987 89
+ 1909 51
+ 2989 1
= 2990 252
imp 2991 89
all 2992
imp 2993 89
= 1892 5
imp 2995 89
all 2996
imp 2997 89
= 2990 5
imp 2999 89
all 3000
imp 3001 89
imp 2998 3002
imp 2994 3003
+ 1904 51
+ 3005 1
= 3006 17
imp 3007 89
all 3008
imp 3009 89
= 3006 5
imp 3011 89
all 3012
imp 3013 89
imp 108 3014
imp 3010 3015
all 3016
spec 125 2584 1970
spec 3017 112 3018
spec 3004 2951 3019
= 2584 112
imp 2591 3002
spec 110 2584 1970
spec 3022 112 3023
subst 2591 2458 2421 2941 2588
subst 2591 2421 112 2448 3025
mp 3021 3024 3026
mp 2988 3020 3027
= 289 2951
imp 3029 89
all 3030
imp 3031 89
imp 302 2998
imp 1896 3033
= 2186 17
imp 3035 89
all 3036
imp 3037 89
= 2186 5
imp 3039 89
all 3040
imp 3041 89
imp 108 3042
imp 3038 3043
all 3044
spec 125 112 1970
spec 3045 51 3046
spec 3034 2951 3047
mp 2761 3048 1970
= 51 2951
= 51 1
imp 3051 302
spec 110 51 1970
spec 3052 2951 3053
= 1 2951
spec 3 51 1970
refl 2951
law 3057
subst 3055 2951 51 3056 3058
mp 3050 3054 3059
mp 3032 3049 3060
mp 2984 3028 3061
mp 2955 2980 3062
mp 2948 2949 3063
intro 3064
mp 2763 2944 3065
intro 3066
mp 2766 2936 3067
refl 2063
law 3069
subst 2755 17 2415 3068 3070
subst 2078 2416 1909 2754 3071
subst 2078 1909 1729 2413 3072
mp 2064 2076 3073
intro 3074
intro 3075
intro 3076
intro 3077
intro 3078
gen 3079
gen 3080
gen 3081
gen 3082
gen 3083
gen 3084
mp 1932 2062 3085
intro 3086
spec 214 1 1970
spec 213 0 3088
mp 1745 3089 1970
spec 97 1 1970
mp 97 3090 3091
intro 3092
gen 3093
mp 1747 3087 3094
intro 3095
* 216 1718
* 1718 1718
s 3098
+ 3097 3099
= 3100 397
spec 1732 3099 1970
= 2416 1
* 1719 1719
= 2422 1718
= 1 17
= 169 2095
imp 3107 89
all 3108
imp 3109 89
imp 3110 1072
all 3111
all 3112
s 780
* 3114 5
s 3115
= 619 3116
imp 3117 89
all 3118
imp 3119 89
* 1 3116
+ 3121 127
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3120 3127
imp 3128 89
imp 3129 89
imp 3113 3130
imp 3131 89
imp 3132 89
imp 232 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 1836
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
= 169 2096
imp 3150 89
all 3151
imp 3152 89
imp 3153 1072
all 3154
all 3155
s 3114
* 3157 5
s 3158
= 619 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 127
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
imp 3172 89
imp 3156 3173
imp 3174 89
imp 3175 89
imp 232 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 1656
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 417 547
imp 2761 191
imp 3194 89
imp 3193 3195
imp 3196 89
= 17 1719
imp 3197 3198
imp 3192 3199
imp 3149 3200
imp 1831 1464
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 2814 1720
imp 3209 3210
imp 1795 3211
all 3212
imp 2123 1656
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 2172 1464
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 1721
imp 3221 3230
all 3231
all 3232
spec 1726 112 1970
spec 3233 17 3234
spec 3213 5 3235
spec 3201 1 3236
mp 1664 3237 1970
mp 1708 3238 1970
mp 1717 3239 1970
refl 5
law 3241
subst 3106 5 1719 3240 3242
refl 3104
law 3244
subst 3105 1719 5 3243 3245
* 1 1718
* 1 3247
+ 1718 3248
+ 1718 3249
+ 51 3250
= 1 2422
= 2422 1
+ 51 1718
* 3254 3254
= 2459 1
+ 3254 3249
+ 2458 1
+ 397 1
+ 51 3259
= 3258 3260
spec 2471 1718 2472
spec 3261 3249 3262
* 51 3254
* 1718 3254
+ 3264 3265
= 2477 1
+ 3254 3265
= 2482 3258
= 2476 1
* 1718 51
+ 3271 3098
= 2487 1
+ 1718 3098
= 2491 3259
* 397 1
* 5 59
= 3276 3277
spec 86 1 1970
spec 85 1 3279
spec 3278 1718 3280
refl 3274
law 3282
subst 3275 3098 3248 3281 3283
+ 1 2414
= 2487 3285
spec 53 1718 1970
refl 3272
law 3288
subst 3286 3271 1718 3287 3289
subst 3273 3274 3249 3284 3290
* 397 289
+ 2486 3276
= 3292 3293
* 1730 8
* 1730 5
+ 3296 2494
= 3295 3297
all 3298
spec 74 1718 1970
spec 3299 51 3300
spec 3294 1718 3301
subst 3270 3272 3249 3291 3302
refl 3268
law 3304
subst 3269 3265 3249 3303 3305
+ 1 2476
= 2477 3307
= 2475 1
* 51 1718
+ 2533 3310
= 2535 1
+ 51 3310
= 2539 289
spec 56 1718 1970
refl 3313
law 3316
subst 3314 3310 1718 3315 3317
+ 1 2534
= 2535 3319
refl 3311
law 3321
subst 3320 2533 51 2548 3322
subst 3312 3313 3254 3318 3323
spec 2555 1718 2561
subst 3309 3311 3254 3324 3325
refl 3266
law 3327
subst 3308 3264 3254 3326 3328
subst 3267 3268 3257 3306 3329
* 2458 1
+ 55 3276
= 3331 3332
spec 2574 1718 2575
spec 3333 3254 3334
subst 3256 3266 3257 3330 3335
subst 3256 3257 3251 3263 3336
* 3254 1719
= 2580 3331
= 2421 1
+ 1718 51
+ 1 397
= 3259 3342
spec 15 1718 1970
spec 3343 51 3344
= 1 2584
= 2584 1
+ 1718 0
s 3348
= 2593 193
add0 1718
law 3351
refl 3349
law 3353
subst 3350 3348 1718 3352 3354
addS 1718 0
law 3356
subst 3347 3349 1719 3355 3357
refl 3341
law 3359
subst 3346 3341 1719 3358 3360
subst 3340 3341 3254 3345 3361
refl 3338
law 3363
subst 3339 1719 3254 3362 3364
* 1 2421
= 2422 3366
subst 3367 1719 3254 3362 3245
subst 3253 3338 3255 3365 3368
subst 3253 3255 3251 3337 3369
subst 3252 3104 3251 3370 3245
+ 1718 1718
+ 51 3248
+ 3372 3373
= 2620 1
+ 51 3249
+ 1718 3376
+ 397 289
= 3378 3260
+ 1730 8
+ 5 2465
= 3380 3381
all 3382
spec 34 1718 1970
spec 3383 51 3384
spec 3379 3249 3385
+ 1718 3373
+ 1718 3387
= 2640 3259
spec 3379 3248 3385
refl 3388
law 3391
subst 3389 3387 3376 3390 3392
+ 2618 1
+ 397 3259
= 3394 3395
+ 1730 5
+ 3397 1
= 3398 3380
all 3399
spec 23 1718 1970
spec 3400 1718 3401
spec 3396 3373 3402
subst 3375 3388 3377 3393 3403
subst 3375 3377 3251 3386 3404
+ 3372 3099
= 2660 3394
= 2415 1
+ 3248 51
+ 2452 1
+ 1 2452
= 3410 3411
spec 15 3248 1970
spec 3412 51 3413
s 3248
= 1 2664
= 2664 1
+ 3248 0
s 3418
= 2675 193
add0 3248
law 3421
refl 3419
law 3423
subst 3420 3418 3248 3422 3424
addS 3248 0
law 3426
subst 3417 3419 3415 3425 3427
refl 3409
law 3429
subst 3416 3409 3415 3428 3430
= 2415 193
refl 3099
law 3433
subst 3432 3098 3248 3281 3434
subst 3408 3415 3409 3431 3435
subst 3408 3409 3373 3414 3436
refl 3406
law 3438
subst 3407 3099 3373 3437 3439
+ 1 2415
= 2416 3441
= 1728 1
* 2702 1718
= 2703 1
+ 3310 3310
= 2706 1
+ 1718 3310
= 2709 3259
refl 3448
law 3450
subst 3449 3310 1718 3315 3451
= 2706 3319
refl 3446
law 3454
subst 3453 3310 1718 3315 3455
subst 3447 3448 3372 3452 3456
spec 2722 1718 2723
subst 3445 3446 3372 3457 3458
* 1 397
= 1728 3460
refl 3097
law 3462
subst 3461 216 2702 2743 3463
subst 3443 3444 3372 3459 3464
refl 3100
law 3466
subst 3442 3097 3372 3465 3467
subst 3103 3406 3374 3440 3468
subst 3103 3374 3251 3405 3469
subst 3103 3251 3104 3371 3470
subst 3103 3104 397 3246 3471
mp 3101 3102 3472
intro 3473
intro 3474
intro 3475
intro 3476
gen 3477
gen 3478
gen 3479
gen 3480
mp 1741 3096 3481
intro 3482
= 17 2421
= 112 2423
s 1909
= 127 3486
s 1904
= 252 3488
= 569 1
= 6 1
= 3486 1719
= 1 252
+ 51 127
+ 51 17
= 3494 3495
+ 1 252
= 3497 2065
= 252 112
imp 3498 3499
+ 1 569
= 3501 13
= 569 5
imp 3502 3503
all 3504
spec 46 127 1970
spec 3505 17 3506
spec 3500 51 3507
+ 51 252
= 3509 1
= 576 1
= 356 1
+ 17 51
= 113 2065
spec 15 17 1970
spec 3514 51 3515
+ 112 51
= 1 3517
= 3517 1
+ 17 0
s 3520
+ 112 0
s 3522
= 3523 193
add0 17
law 3525
refl 3521
law 3527
subst 3524 3520 17 3526 3528
addS 17 0
law 3530
subst 3519 3521 168 3529 3531
refl 3513
law 3533
subst 3518 3513 168 3532 3534
subst 3512 3513 3495 3516 3535
subst 3511 168 3495 3536 1970
= 3494 569
imp 2297 3538
= 127 0
imp 2303 3540
imp 3541 89
imp 3539 3542
mp 3539 1970 1970
intro 3544
intro 3545
mp 3543 1970 3546
intro 3547
dne 3548
= 1 576
refl 569
law 3551
subst 3550 569 168 1970 3552
= 2 112
imp 3554 89
all 3555
imp 3556 89
imp 97 293
spec 175 0 1970
spec 3558 17 3559
spec 97 17 1970
mp 3557 3560 3561
subst 302 168 569 3553 3562
mp 2297 3549 3563
subst 3510 569 3495 3537 3564
mp 3496 3508 3565
refl 127
law 3567
subst 3493 127 17 3566 3568
refl 2423
law 3570
subst 3492 17 127 3569 3571
= 6 193
s 2195
+ 3574 1
= 3575 723
imp 3576 89
all 3577
imp 3578 89
+ 728 2195
= 17 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 3587 89
imp 1102 3588
imp 3589 89
imp 3590 89
imp 232 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 968 1072
all 3600
all 3601
imp 3602 1039
imp 3603 89
imp 3604 89
imp 232 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3602 1003
imp 3614 89
imp 3615 89
imp 232 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 104
imp 3613 3625
= 722 1350
imp 3627 89
all 3628
imp 3629 89
+ 1355 112
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
imp 3638 89
imp 1572 3639
imp 3640 89
imp 3641 89
imp 232 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 104
imp 1583 3651
all 3652
all 3626
all 3654
spec 1055 216 1970
spec 3655 5 3656
spec 3653 1 3657
spec 3626 1730 3658
mp 1113 3659 1970
imp 568 1072
all 3661
all 3662
* 569 569
s 3664
+ 3665 1
* 356 5
s 3667
= 3666 3668
imp 3669 89
all 3670
imp 3671 89
* 1 3668
+ 3673 3664
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3672 3679
imp 3680 89
imp 3681 89
imp 3663 3682
imp 3683 89
imp 3684 89
imp 232 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
+ 112 112
+ 127 127
= 3695 1
* 112 216
+ 846 1
= 3698 1757
imp 3699 89
all 3700
imp 3701 89
+ 1762 569
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3702 3708
imp 3709 89
imp 3710 89
imp 1755 3711
imp 3712 89
imp 3713 89
imp 232 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
+ 1480 1
= 3723 2098
imp 3724 89
all 3725
imp 3726 89
+ 2103 576
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 3735 89
imp 2094 3736
imp 3737 89
imp 3738 89
imp 232 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
= 722 2147
imp 3748 89
all 3749
imp 3750 89
+ 2152 112
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 2144 3760
imp 3761 89
imp 3762 89
imp 232 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
* 127 216
= 1 3772
imp 3771 3773
imp 3747 3774
= 722 2260
imp 3776 89
all 3777
imp 3778 89
+ 2265 112
= 17 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 89
imp 2258 3788
imp 3789 89
imp 3790 89
imp 232 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
= 1 1057
imp 3799 3800
imp 2237 3801
all 3802
imp 1612 1072
all 3804
all 3805
imp 3806 1632
imp 3807 89
imp 3808 89
imp 232 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 3800
imp 3613 3818
all 3819
all 3820
spec 1650 216 1970
spec 3821 576 3822
spec 3803 112 3823
spec 3775 5 3824
mp 3722 3825 1970
mp 1831 3826 1970
subst 3106 5 3697 3827 3242
= 3772 1
* 112 2702
* 127 2702
= 3831 1
* 112 51
+ 3833 3833
* 127 51
+ 3835 3835
= 3836 1
+ 112 3833
+ 127 3835
= 3839 128
spec 53 112 1970
refl 3838
law 3842
subst 3840 3833 112 3841 3843
+ 1 3835
= 3836 3845
refl 3834
law 3847
subst 3846 3833 112 3841 3848
subst 3837 3838 3694 3844 3849
* 127 289
* 127 1
+ 3835 3852
= 3851 3853
* 252 8
* 252 5
* 252 1
+ 3856 3857
= 3855 3858
all 3859
spec 74 112 1970
spec 3860 51 3861
spec 3854 51 3862
subst 3832 3834 3694 3850 3863
= 3772 3852
refl 3697
law 3866
subst 3865 216 2702 2743 3867
subst 3829 3830 3694 3864 3868
subst 3773 3697 3694 3869 3867
subst 3696 3697 5 3828 3870
+ 620 1
= 3872 1350
imp 3873 89
all 3874
imp 3875 89
+ 1355 252
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 89
imp 1572 3885
imp 3886 89
imp 3887 89
imp 232 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
= 722 1482
imp 3897 89
all 3898
imp 3899 89
+ 1487 112
= 17 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 3908 89
imp 1479 3909
imp 3910 89
imp 3911 89
imp 232 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
+ 780 780
= 169 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 1072
all 3926
all 3927
* 569 112
s 3929
+ 3930 1
+ 576 576
s 3932
* 3933 5
s 3934
= 3931 3935
imp 3936 89
all 3937
imp 3938 89
* 1 3935
+ 3940 3929
= 17 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3939 3946
imp 3947 89
imp 3948 89
imp 3928 3949
imp 3950 89
imp 3951 89
imp 232 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3920 3960
+ 1424 569
= 169 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 1072
all 3967
all 3968
* 576 112
s 3970
+ 3971 1
+ 747 127
s 3973
* 3974 5
s 3975
= 3972 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 3970
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
imp 3989 89
imp 3969 3990
imp 3991 89
imp 3992 89
imp 232 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 1113 4001
all 4002
+ 2095 569
= 169 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 1072
all 4009
all 4010
+ 780 127
s 4012
* 4013 5
s 4014
= 1305 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 1303
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
imp 4028 89
imp 4011 4029
imp 4030 89
imp 4031 89
imp 232 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 1113 4040
all 4041
all 4042
imp 3920 4043
imp 1299 1072
all 4045
all 4046
imp 4047 1323
imp 4048 89
imp 4049 89
imp 232 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 1113 4058
all 4059
all 4060
imp 1113 4061
all 4062
spec 1340 216 1970
spec 4063 112 4064
spec 4044 17 4065
mp 3896 4066 1970
spec 4003 112 4067
spec 3961 17 4068
mp 3896 4069 1970
subst 3693 3694 5 3871 4070
mp 3599 3660 4071
refl 193
law 4073
subst 3573 1 1730 4072 4074
subst 3491 2423 3488 3572 4075
subst 3490 193 3488 4076 1970
intro 4077
mp 1832 1970 1970
intro 4079
intro 4080
mp 1834 1970 4081
intro 4082
dne 4083
mp 1832 4078 4084
intro 4085
mp 1113 1970 1970
intro 4087
intro 4088
mp 1834 1970 4089
intro 4090
dne 4091
mp 1113 4086 4092
intro 4093
mp 1835 1970 1970
intro 4095
intro 4096
mp 1837 1970 4097
intro 4098
dne 4099
mp 1835 4094 4100
intro 4101
mp 1831 1970 1970
intro 4103
intro 4104
mp 1837 1970 4105
intro 4106
dne 4107
mp 1831 4102 4108
intro 4109
mp 1838 4110 1970
mp 3489 1970 4111
intro 4112
gen 4113
mp 1840 1970 4114
intro 4115
dne 4116
mp 3487 1970 4117
intro 4118
gen 4119
mp 1843 1970 4120
intro 4121
dne 4122
intro 4123
mp 1652 1970 1970
intro 4125
intro 4126
mp 1654 1970 4127
intro 4128
dne 4129
mp 1652 4124 4130
intro 4131
mp 1654 1970 4089
intro 4133
dne 4134
mp 1113 4132 4135
intro 4136
mp 1655 1970 1970
intro 4138
intro 4139
mp 1657 1970 4140
intro 4141
dne 4142
mp 1655 4137 4143
intro 4144
mp 1459 1970 1970
intro 4146
intro 4147
mp 1657 1970 4148
intro 4149
dne 4150
mp 1459 4145 4151
intro 4152
mp 1658 4153 1970
mp 3485 1970 4154
intro 4155
gen 4156
mp 1660 1970 4157
intro 4158
dne 4159
mp 3484 1970 4160
intro 4161
gen 4162
mp 1663 1970 4163
intro 4164
dne 4165
intro 4166
intro 4167
intro 4168
gen 4169
gen 4170
gen 4171
gen 4172
mp 1727 3483 4173
intro 4174
* 127 569
s 4176
+ 4177 1
= 4178 1618
imp 4179 89
all 4180
imp 4181 89
+ 1623 4176
= 17 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4182 4188
imp 4189 89
imp 4190 89
imp 1615 4191
imp 4192 89
imp 4193 89
imp 232 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 169 1432
imp 4203 89
all 4204
imp 4205 89
imp 4206 1280
all 4207
all 4208
s 846
* 4210 5
s 4211
= 619 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 127
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
imp 4225 89
imp 4209 4226
imp 4227 89
imp 4228 89
imp 232 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
= 722 4212
imp 4238 89
all 4239
imp 4240 89
+ 4217 112
= 17 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4241 4247
imp 4248 89
imp 4249 89
imp 4209 4250
imp 4251 89
imp 4252 89
imp 232 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 104
imp 4237 4262
= 169 3114
imp 4264 89
all 4265
imp 4266 89
* 5 1424
s 4268
+ 4269 1
= 4270 258
imp 4271 89
all 4272
imp 4273 89
+ 263 4268
= 127 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4274 4280
imp 4281 89
imp 251 4282
imp 4267 4283
all 4284
all 4285
s 1480
* 4287 5
s 4288
= 619 4289
imp 4290 89
all 4291
imp 4292 89
* 1 4289
+ 4294 127
= 17 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4293 4300
imp 4301 89
imp 4302 89
imp 4286 4303
imp 4304 89
imp 4305 89
imp 232 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
= 722 4289
imp 4315 89
all 4316
imp 4317 89
+ 4294 112
= 17 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 4318 4324
imp 4325 89
imp 4326 89
imp 4286 4327
imp 4328 89
imp 4329 89
imp 232 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 104
imp 4314 4339
all 4340
* 5 2095
s 4342
+ 4343 1
= 4344 258
imp 4345 89
all 4346
imp 4347 89
+ 263 4342
= 127 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
imp 251 4356
imp 968 4357
all 4358
all 4359
imp 4360 1039
imp 4361 89
imp 4362 89
imp 232 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4360 1003
imp 4372 89
imp 4373 89
imp 232 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 104
imp 4371 4383
all 4384
all 4385
spec 1055 112 1970
spec 4386 168 4387
spec 4341 1 4388
spec 4263 1644 4389
mp 1643 4390 1970
imp 1348 3639
imp 4392 89
imp 4393 89
imp 232 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
* 112 576
s 4403
+ 4404 1
= 4405 4212
imp 4406 89
all 4407
imp 4408 89
+ 4217 4403
= 17 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
imp 4417 89
imp 4209 4418
imp 4419 89
imp 4420 89
imp 232 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4402 4429
imp 740 4283
all 4431
all 4432
imp 4433 834
imp 4434 89
imp 4435 89
imp 232 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 850 4283
all 4445
all 4446
* 112 747
s 4448
+ 4449 1
= 4450 859
imp 4451 89
all 4452
imp 4453 89
+ 864 4448
= 17 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4462 89
imp 4447 4463
imp 4464 89
imp 4465 89
imp 232 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4444 4474
all 4475
spec 887 112 1970
spec 4476 17 4477
spec 4430 5 4478
mp 1050 4479 1970
mp 4202 4391 4480
intro 4481
intro 4482
gen 4483
gen 4484
gen 4485
gen 4486
mp 1651 4175 4487
intro 4488
= 17 1601
imp 4490 89
all 4491
imp 4492 89
= 112 1601
imp 4494 89
all 4495
imp 4496 89
all 1115
spec 395 5 1970
imp 3920 302
imp 1113 302
all 4501
spec 1255 216 1970
spec 293 51 1970
mp 2035 4503 4504
spec 4502 112 4505
spec 4500 5 4506
mp 1583 4507 1970
mp 298 4499 4508
= 127 1601
imp 4510 89
all 4511
imp 4512 89
* 1 216
= 17 4514
imp 4515 89
imp 1113 4516
imp 4517 89
imp 4518 89
all 4519
= 169 620
imp 4521 89
all 4522
imp 4523 89
imp 4524 1072
all 4525
all 4526
s 356
* 4528 5
s 4529
= 619 4530
imp 4531 89
all 4532
imp 4533 89
* 1 4530
+ 4535 127
= 17 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4534 4541
imp 4542 89
imp 4543 89
imp 4527 4544
imp 4545 89
imp 4546 89
imp 232 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 850 1072
all 4556
all 4557
imp 4558 953
imp 4559 89
imp 4560 89
imp 232 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
= 5 4514
imp 4570 89
imp 3624 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4569 4576
all 4577
spec 1025 216 1970
spec 4578 1 4579
spec 4577 5 4580
= 3872 3668
imp 4582 89
all 4583
imp 4584 89
+ 3673 252
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4585 4591
imp 4592 89
imp 4593 89
imp 3663 4594
imp 4595 89
imp 4596 89
imp 232 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
subst 4605 17 193 1970 1970
mp 4555 4581 4606
= 252 1601
imp 4608 89
all 4609
imp 4610 89
spec 4609 1 1970
= 252 1
s 4514
= 1058 1
+ 1 1
+ 51 4616
+ 1138 51
= 1 4618
= 4618 1
+ 4616 51
+ 5 5
+ 4622 51
= 4623 1
+ 1 289
+ 5 289
= 4626 2469
spec 34 1 1970
spec 33 51 4628
spec 4627 1 4629
+ 1 51
+ 1 4631
+ 5 51
+ 5 4633
= 4634 8
spec 15 1 1970
spec 14 51 4636
refl 4632
law 4638
subst 4635 4631 289 4637 4639
+ 4622 1
+ 5 8
= 4641 4642
spec 23 1 1970
spec 22 1 4644
spec 4643 51 4645
subst 4624 4632 4625 4640 4646
subst 4624 4625 4617 4630 4647
= 4618 4631
= 1138 1
* 2702 5
= 4651 1
+ 218 218
= 4653 1
+ 1 55
+ 5 218
= 4656 8
spec 56 1 1970
refl 4655
law 4659
subst 4657 55 1 4658 4660
+ 1 218
= 4653 4662
refl 2721
law 4664
subst 4663 55 1 4658 4665
subst 4654 4655 4616 4661 4666
spec 2722 1 2723
subst 4652 2721 4616 4667 4668
= 1138 64
refl 1600
law 4671
subst 4670 216 2702 2743 4672
subst 4650 2720 4616 4669 4673
refl 1601
law 4675
subst 4649 1600 4616 4674 4676
subst 4620 4621 4617 4648 4677
subst 4619 1601 4617 4678 4676
s 4616
= 1 4623
+ 4616 0
s 4682
+ 4622 0
s 4684
= 4685 193
add0 4616
law 4687
refl 4683
law 4689
subst 4686 4682 4616 4688 4690
addS 4616 0
law 4692
subst 4624 4683 4680 4691 4693
refl 4621
law 4695
subst 4681 4621 4680 4694 4696
= 1058 193
= 1057 1
* 1 2702
* 5 2702
= 4701 1
+ 52 52
* 5 51
+ 4704 4704
= 4705 1
+ 1 52
+ 5 4704
= 4708 8
spec 53 1 1970
refl 4707
law 4711
subst 4709 52 1 4710 4712
+ 1 4704
= 4705 4714
refl 4703
law 4716
subst 4715 52 1 4710 4717
subst 4706 4707 4616 4713 4718
* 5 289
+ 4704 59
= 4720 4721
spec 74 1 1970
spec 73 51 4723
spec 4722 51 4724
subst 4702 4703 4616 4719 4725
= 1057 59
refl 4514
law 4728
subst 4727 216 2702 2743 4729
subst 4699 4700 4616 4726 4730
refl 4614
law 4732
subst 4698 4514 4616 4731 4733
subst 4615 4680 4621 4697 4734
subst 4615 4621 4617 4648 4735
subst 4615 4617 1601 4679 4736
= 356 193
refl 168
law 4739
subst 4738 17 4514 1970 4740
subst 3512 4614 1601 4737 4741
subst 4613 168 1601 4742 1970
mp 4510 4612 4743
intro 4744
intro 4745
mp 4515 1970 1970
intro 4747
intro 4748
mp 4517 1970 4749
intro 4750
dne 4751
mp 4515 4746 4752
intro 4753
mp 4517 1970 4089
intro 4755
dne 4756
mp 1113 4754 4757
intro 4758
mp 4518 4759 1970
mp 4611 1970 4760
intro 4761
gen 4762
mp 4520 4607 4763
intro 4764
dne 4765
mp 4513 1970 4766
intro 4767
gen 4768
mp 4498 4509 4769
intro 4770
dne 4771
intro 4772
mp 1114 1970 1970
intro 4774
intro 4775
mp 1116 1970 4776
intro 4777
dne 4778
mp 1114 4773 4779
intro 4780
mp 1116 1970 4089
intro 4782
dne 4783
mp 1113 4781 4784
intro 4785
mp 1117 1970 1970
intro 4787
intro 4788
mp 1584 1970 4789
intro 4790
dne 4791
mp 1117 4786 4792
intro 4793
mp 1583 1970 1970
intro 4795
intro 4796
mp 1584 1970 4797
intro 4798
dne 4799
mp 1583 4794 4800
intro 4801
mp 1585 4802 1970
mp 4497 1970 4803
intro 4804
gen 4805
mp 1587 1970 4806
intro 4807
dne 4808
mp 4493 1970 4809
intro 4810
gen 4811
mp 1590 1970 4812
intro 4813
dne 4814
intro 4815
gen 4816
gen 4817
mp 1608 4489 4818
intro 4819
= 1592 112
imp 4821 89
all 4822
imp 4823 89
= 1 112
refl 17
law 4826
subst 4825 17 193 1970 4827
= 217 5
imp 4829 89
all 4830
imp 4831 89
= 1592 6
imp 4833 89
all 4834
imp 4835 89
imp 4832 4836
spec 175 216 1970
spec 4837 1 4838
= 1592 1139
imp 4840 89
all 4841
imp 4842 89
+ 1144 216
= 17 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
imp 4851 89
imp 1137 4852
imp 4853 89
imp 4854 89
imp 232 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 3624 4832
imp 4863 4864
imp 550 4865
imp 2035 4866
imp 3650 108
imp 1164 4868
imp 417 4869
imp 2035 4870
all 4871
imp 3624 108
imp 1164 4873
imp 550 4874
imp 2035 4875
all 4876
all 4877
imp 1583 4873
imp 132 4879
imp 2035 4880
all 4881
all 4882
all 4883
spec 1409 216 1970
spec 4884 51 4885
spec 4878 5 4886
spec 4872 216 4887
spec 4867 1 4888
mp 2035 4889 4504
mp 298 4890 4508
spec 1568 216 1970
mp 4863 4891 4892
mp 1113 4893 1970
mp 4832 4839 4894
subst 1596 193 17 4828 4895
intro 4896
mp 1114 4897 4779
intro 4898
mp 1113 4899 4784
intro 4900
mp 1117 4901 4792
intro 4902
mp 1583 4903 4800
intro 4904
mp 1585 4905 1970
mp 4824 1970 4906
intro 4907
gen 4908
mp 1587 1970 4909
intro 4910
dne 4911
mp 2020 1970 4912
intro 4913
gen 4914
mp 1590 1970 4915
intro 4916
dne 4917
intro 4918
gen 4919
gen 4920
mp 1599 4820 4921
intro 4922
imp 1134 909
all 4924
all 4925
imp 4926 1557
imp 4927 89
imp 4928 89
imp 232 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
* 112 127
s 4938
+ 4939 1
= 4940 1139
imp 4941 89
all 4942
imp 4943 89
+ 1144 4938
= 17 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 4952 89
imp 4926 4953
imp 4954 89
imp 4955 89
imp 232 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 936 4964
spec 887 1 1970
spec 886 0 4966
spec 4965 51 4967
spec 287 1 1970
mp 287 4968 4969
subst 4937 55 1 4658 4970
gen 4971
mp 1569 4923 4972
intro 4973
= 113 127
imp 4975 89
all 4976
imp 4977 89
= 8 252
imp 4979 89
all 4980
imp 4981 89
= 127 1
imp 4982 4983
imp 2998 4984
spec 214 112 1970
spec 4985 17 4986
= 722 127
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
= 619 5
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4997 421
spec 1532 17 1970
spec 4998 112 4999
= 1 5
spec 189 1 1970
spec 188 5 5002
= 619 252
imp 5004 89
all 5005
imp 5006 89
imp 3141 1118
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 186
imp 1472 5016
imp 5007 5017
= 3872 569
imp 5019 89
all 5020
imp 5021 89
imp 3141 1464
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 1782 1118
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 186
imp 5030 5039
imp 5022 5040
all 5041
= 3698 112
imp 5043 89
all 5044
imp 5045 89
imp 1782 1464
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 1516
imp 5046 5055
all 5056
all 5057
spec 1521 17 1970
spec 5058 112 5059
spec 5042 1 5060
spec 5018 5 5061
mp 4991 5062 1970
mp 1515 5063 1970
mp 1472 5064 1970
mp 436 5003 5065
subst 3106 5 1 1970 3242
mp 5001 5066 5067
intro 5068
mp 4992 5000 5069
mp 132 4987 5070
imp 1238 89
= 3872 5
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5077 4982
spec 1532 112 1970
spec 5078 17 5079
= 722 5
imp 5081 89
all 5082
imp 5083 89
imp 1921 89
imp 5084 5085
spec 189 5 1970
spec 5086 1 5087
= 3872 127
imp 5089 89
all 5090
imp 5091 89
imp 3141 1656
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 1459 1118
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 5084
imp 5100 5109
imp 5092 5110
= 3698 252
imp 5112 89
all 5113
imp 5114 89
imp 5054 5016
imp 5115 5116
all 5117
= 3723 112
imp 5119 89
all 5120
imp 5121 89
imp 2123 1464
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 1516
imp 5122 5131
all 5132
all 5133
spec 1521 112 1970
spec 5134 17 5135
spec 5118 5 5136
spec 5111 1 5137
mp 1238 5138 1970
mp 1472 5139 1970
mp 1515 5140 1970
mp 186 5088 5141
mp 104 5142 1970
intro 5143
mp 5072 5080 5144
mp 4978 5071 5145
intro 5146
intro 5147
intro 5148
gen 5149
gen 5150
gen 5151
gen 5152
mp 1541 4974 5153
intro 5154
imp 204 89
spec 616 1 1970
spec 615 5 5157
mp 5156 5158 1970
mp 186 1970 5159
intro 5160
dne 5161
intro 5162
gen 5163
gen 5164
mp 1533 5155 5165
intro 5166
= 1892 127
imp 5168 89
all 5169
imp 5170 89
= 2186 252
imp 5172 89
all 5173
imp 5174 89
= 8 569
imp 5176 89
all 5177
imp 5178 89
= 1 569
refl 252
law 5181
subst 5180 252 168 1970 5182
subst 3493 127 193 1970 3568
= 619 6
imp 5185 89
all 5186
imp 5187 89
imp 692 5188
spec 175 17 1970
spec 5189 1 5190
= 128 17
imp 5192 89
all 5193
imp 5194 89
= 1892 112
imp 5196 89
all 5197
imp 5198 89
= 3698 1482
imp 5200 89
all 5201
imp 5202 89
+ 1487 569
= 17 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5211 89
imp 1479 5212
imp 5213 89
imp 5214 89
imp 232 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 3624 692
imp 5223 5224
imp 5199 5225
imp 2035 5226
= 2186 127
imp 5228 89
all 5229
imp 5230 89
imp 1459 4868
imp 5231 5232
imp 2035 5233
all 5234
= 2299 112
imp 5236 89
all 5237
imp 5238 89
imp 3141 4873
imp 5239 5240
imp 2035 5241
all 5242
all 5243
spec 4884 112 4885
spec 5244 5 5245
spec 5235 17 5246
spec 5227 1 5247
mp 2035 5248 4504
+ 747 1
= 5250 576
imp 5251 89
all 5252
imp 5253 89
+ 780 1
= 5255 747
imp 5256 89
all 5257
imp 5258 89
= 722 1757
imp 5260 89
all 5261
imp 5262 89
+ 1762 112
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
imp 5271 89
imp 1755 5272
imp 5273 89
imp 5274 89
imp 232 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 2998
imp 3747 5284
imp 5259 5285
imp 2035 5286
+ 1424 1
= 5288 780
imp 5289 89
all 5290
imp 5291 89
= 722 2098
imp 5293 89
all 5294
imp 5295 89
+ 2103 112
= 17 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5296 5302
imp 5303 89
imp 5304 89
imp 2094 5305
imp 5306 89
imp 5307 89
imp 232 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 108
imp 2237 5317
imp 5292 5318
imp 2035 5319
all 5320
+ 2095 1
= 5322 112
imp 5323 89
all 5324
imp 5325 89
imp 2346 4873
imp 5326 5327
imp 2035 5328
all 5329
all 5330
spec 4884 576 4885
spec 5331 569 5332
spec 5321 112 5333
spec 5287 5 5334
mp 2035 5335 4504
mp 5254 5336 1970
mp 3722 5337 1970
mp 3141 5338 1970
mp 5195 5249 5339
mp 3896 5340 1970
mp 1113 5341 1970
mp 121 5191 5342
subst 4996 193 127 5184 5343
subst 5179 168 252 5183 5344
intro 5345
mp 1652 5346 4130
intro 5347
mp 1113 5348 4135
intro 5349
mp 5093 1970 4140
intro 5351
dne 5352
mp 1655 5350 5353
intro 5354
mp 3141 1970 1970
intro 5356
intro 5357
mp 5093 1970 5358
intro 5359
dne 5360
mp 3141 5355 5361
intro 5362
mp 5094 5363 1970
mp 5175 1970 5364
intro 5365
gen 5366
mp 5096 1970 5367
intro 5368
dne 5369
mp 5171 1970 5370
intro 5371
gen 5372
mp 5099 1970 5373
intro 5374
dne 5375
intro 5376
mp 1460 1970 1970
intro 5378
intro 5379
mp 1462 1970 5380
intro 5381
dne 5382
mp 1460 5377 5383
intro 5384
mp 1462 1970 4089
intro 5386
dne 5387
mp 1113 5385 5388
intro 5389
mp 1463 1970 1970
intro 5391
intro 5392
mp 1465 1970 5393
intro 5394
dne 5395
mp 1463 5390 5396
intro 5397
mp 1465 1970 4148
intro 5399
dne 5400
mp 1459 5398 5401
intro 5402
mp 1466 5403 1970
mp 132 1970 5404
intro 5405
gen 5406
mp 1468 1970 5407
intro 5408
dne 5409
mp 117 1970 5410
intro 5411
gen 5412
mp 1471 1970 5413
intro 5414
dne 5415
intro 5416
intro 5417
intro 5418
gen 5419
gen 5420
gen 5421
gen 5422
mp 1529 5167 5423
intro 5424
= 722 17
imp 5426 89
all 5427
imp 5428 89
= 7 569
imp 5430 89
all 5431
imp 5432 89
+ 857 1
= 5434 5
imp 5435 89
all 5436
imp 5437 89
= 5434 6
imp 5439 89
all 5440
imp 5441 89
imp 4996 5442
spec 175 168 1970
spec 5443 1 5444
= 619 17
imp 5446 89
all 5447
imp 5448 89
= 217 216
imp 5450 89
all 5451
imp 5452 89
= 3872 112
imp 5454 89
all 5455
imp 5456 89
imp 3624 4996
imp 5223 5458
imp 5457 5459
imp 5453 5460
= 3698 127
imp 5462 89
all 5463
imp 5464 89
imp 3650 186
imp 1459 5466
imp 5465 5467
imp 5453 5468
all 5469
imp 3624 186
imp 3141 5471
imp 5122 5472
imp 5453 5473
all 5474
all 5475
imp 1583 5471
imp 1238 5477
imp 5453 5478
all 5479
all 5480
all 5481
spec 1422 216 1970
spec 5482 112 5483
spec 5476 5 5484
spec 5470 17 5485
spec 5461 1 5486
spec 92 216 1970
mp 5453 5487 5488
+ 1432 1
= 5490 576
imp 5491 89
all 5492
imp 5493 89
+ 3114 1
= 5495 747
imp 5496 89
all 5497
imp 5498 89
imp 5283 5076
imp 3747 5500
imp 5499 5501
imp 5453 5502
+ 1665 1
= 5504 780
imp 5505 89
all 5506
imp 5507 89
imp 5316 186
imp 2237 5509
imp 5508 5510
imp 5453 5511
all 5512
+ 2096 1
= 5514 112
imp 5515 89
all 5516
imp 5517 89
imp 2346 5471
imp 5518 5519
imp 5453 5520
all 5521
all 5522
spec 5482 576 5483
spec 5523 569 5524
spec 5513 112 5525
spec 5503 5 5526
mp 5453 5527 5488
mp 5494 5528 1970
mp 3722 5529 1970
mp 3141 5530 1970
mp 5449 5489 5531
mp 3896 5532 1970
mp 1113 5533 1970
mp 5084 5445 5534
subst 5438 193 127 5184 5535
subst 5433 168 252 5183 5536
intro 5537
mp 1652 5538 4130
intro 5539
mp 1113 5540 4135
intro 5541
mp 1655 5542 5353
intro 5543
mp 3141 5544 5361
intro 5545
mp 5094 5546 1970
mp 5115 1970 5547
intro 5548
gen 5549
mp 5096 1970 5550
intro 5551
dne 5552
mp 5092 1970 5553
intro 5554
gen 5555
mp 5099 1970 5556
intro 5557
dne 5558
intro 5559
mp 1460 5560 5383
intro 5561
mp 1113 5562 5388
intro 5563
mp 1463 5564 5396
intro 5565
mp 1459 5566 5401
intro 5567
mp 1466 5568 1970
mp 1238 1970 5569
intro 5570
gen 5571
mp 1468 1970 5572
intro 5573
dne 5574
mp 5429 1970 5575
intro 5576
gen 5577
mp 1471 1970 5578
intro 5579
dne 5580
intro 5581
intro 5582
intro 5583
gen 5584
gen 5585
gen 5586
gen 5587
mp 1522 5425 5588
intro 5589
* 17 252
+ 5591 1
= 5592 5
imp 5593 89
all 5594
imp 5595 89
= 169 5591
imp 5597 89
all 5598
imp 5599 89
* 112 569
= 722 5601
imp 5602 89
all 5603
imp 5604 89
+ 5601 1
= 5606 5
imp 5607 89
all 5608
imp 5609 89
imp 5610 5084
imp 5605 5611
imp 108 4996
imp 5449 5613
all 5614
* 5 127
spec 125 6 1970
spec 5615 5616 5617
spec 5612 1 5618
* 51 17
s 5620
+ 5621 1
= 5622 5591
imp 5623 89
all 5624
imp 5625 89
= 169 5621
imp 5627 89
all 5628
imp 5629 89
* 51 112
s 5631
= 722 5632
imp 5633 89
all 5634
imp 5635 89
+ 5632 1
= 5637 5
imp 5638 89
all 5639
imp 5640 89
imp 5641 5084
imp 5636 5642
spec 5615 219 5617
spec 5643 5616 5644
= 6 219
= 168 1
imp 5647 5084
spec 110 6 1970
spec 5648 219 5649
= 1 5621
= 5621 1
= 25 42
spec 15 5 1970
spec 5653 51 5654
= 1 3513
= 3513 1
+ 5 0
s 5658
= 3521 193
add0 5
law 5661
refl 5659
law 5663
subst 5660 5658 5 5662 5664
addS 5 0
law 5666
subst 5657 5659 6 5665 5667
refl 4633
law 5669
subst 5656 4633 6 5668 5670
= 5621 193
spec 56 5 1970
refl 219
law 5674
subst 5672 218 5 5673 5675
subst 5652 6 4633 5671 5676
subst 5652 4633 1889 5655 5677
subst 5651 219 1889 5678 5675
subst 5647 4633 1889 5655 5671
subst 5647 1889 219 5679 5680
mp 5646 5650 5681
mp 5630 5645 5682
* 252 17
+ 5684 1
= 5685 5591
imp 5686 89
all 5687
imp 5688 89
= 5622 5684
imp 5690 89
all 5691
imp 5692 89
= 5637 3929
imp 5694 89
all 5695
imp 5696 89
+ 3929 1
= 5698 5
imp 5699 89
all 5700
imp 5701 89
imp 5702 5641
imp 5697 5703
* 51 127
s 5705
+ 5706 1
= 5707 17
imp 5708 89
all 5709
imp 5710 89
= 5707 5
imp 5712 89
all 5713
imp 5714 89
imp 108 5715
imp 5711 5716
all 5717
* 127 5
spec 125 219 1970
spec 5718 5719 5720
spec 5704 5616 5721
= 25 17
imp 5723 89
all 5724
imp 5725 89
= 217 569
imp 5727 89
all 5728
imp 5729 89
* 569 5
= 5637 5731
imp 5732 89
all 5733
imp 5734 89
imp 121 5735
imp 550 5736
imp 5730 5737
= 217 576
imp 5739 89
all 5740
imp 5741 89
* 576 5
= 5622 5743
imp 5744 89
all 5745
imp 5746 89
imp 108 5747
imp 298 5748
imp 5742 5749
all 5750
= 217 112
imp 5752 89
all 5753
imp 5754 89
= 5622 148
imp 5756 89
all 5757
imp 5758 89
imp 108 5759
imp 298 5760
imp 5755 5761
all 5762
all 5763
spec 1250 51 1970
spec 5764 127 5765
spec 5751 5 5766
spec 5738 5 5767
mp 1414 5768 1970
imp 1476 4283
all 5770
all 5771
imp 5772 3909
imp 5773 89
imp 5774 89
imp 232 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 302
imp 740 4357
all 5785
all 5786
imp 5787 834
imp 5788 89
imp 5789 89
imp 232 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 302
all 5799
spec 1255 127 1970
imp 4832 302
imp 2035 5802
imp 108 302
imp 298 5804
all 5805
spec 125 51 1970
spec 5806 216 5807
spec 5803 127 5808
mp 2035 5809 2053
mp 1414 5810 1970
mp 1401 5801 5811
spec 5800 112 5812
spec 5784 5 5813
mp 1375 5814 1970
mp 298 5769 5815
spec 92 5 1970
mp 5726 5816 5817
mp 5693 5722 5818
= 5719 5616
= 5684 1
imp 5821 5702
spec 110 5719 1970
spec 5822 5616 5823
* 1 252
= 3857 5825
spec 66 127 1970
spec 5826 5 5827
mp 5820 5824 5828
mp 5689 5819 5829
mp 5626 5683 5830
mp 5600 5619 5831
* 127 576
s 5833
+ 5834 1
= 5835 4212
imp 5836 89
all 5837
imp 5838 89
+ 4217 5833
= 17 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5839 5845
imp 5846 89
imp 5847 89
imp 4209 5848
imp 5849 89
imp 5850 89
imp 232 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
* 252 747
s 5860
+ 5861 1
= 5862 4289
imp 5863 89
all 5864
imp 5865 89
+ 4294 5860
= 17 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5866 5872
imp 5873 89
imp 5874 89
imp 4286 5875
imp 5876 89
imp 5877 89
imp 232 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 1345 4283
all 5887
all 5888
imp 5889 3639
imp 5890 89
imp 5891 89
imp 232 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 5610
imp 5886 5901
imp 5092 5902
imp 2184 5903
imp 1669 4357
all 5905
all 5906
imp 5907 1689
imp 5908 89
imp 5909 89
imp 232 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 1476 4357
all 5919
all 5920
imp 5921 3909
imp 5922 89
imp 5923 89
imp 232 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 108
imp 5918 5933
imp 5115 5934
imp 2297 5935
all 5936
= 289 747
imp 5938 89
all 5939
imp 5940 89
* 5 1748
s 5942
+ 5943 1
= 5944 258
imp 5945 89
all 5946
imp 5947 89
+ 263 5942
= 127 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5948 5954
imp 5955 89
imp 251 5956
imp 3153 5957
all 5958
all 5959
imp 5960 3173
imp 5961 89
imp 5962 89
imp 232 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 968 5957
all 5972
all 5973
imp 5974 1003
imp 5975 89
imp 5976 89
imp 232 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 108
imp 5971 5986
imp 5122 5987
imp 5941 5988
all 5989
all 5990
= 289 780
imp 5992 89
all 5993
imp 5994 89
* 5 2087
s 5996
+ 5997 1
= 5998 258
imp 5999 89
all 6000
imp 6001 89
+ 263 5996
= 127 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 251 6010
imp 1345 6011
all 6012
all 6013
imp 6014 1364
imp 6015 89
imp 6016 89
imp 232 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 968 6011
all 6026
all 6027
imp 6028 1003
imp 6029 89
imp 6030 89
imp 232 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 108
imp 6025 6040
imp 132 6041
imp 5995 6042
all 6043
all 6044
all 6045
spec 1409 127 1970
spec 6046 356 6047
spec 5991 17 6048
spec 5937 5616 6049
spec 5904 1 6050
mp 1401 6051 5811
mp 1238 6052 1970
= 4450 4289
imp 6054 89
all 6055
imp 6056 89
+ 4294 4448
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6057 6063
imp 6064 89
imp 6065 89
imp 4286 6066
imp 6067 89
imp 6068 89
imp 232 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 5783 6077
imp 850 4357
all 6079
all 6080
* 112 780
s 6082
+ 6083 1
= 6084 859
imp 6085 89
all 6086
imp 6087 89
+ 864 6082
= 17 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 89
imp 6081 6097
imp 6098 89
imp 6099 89
imp 232 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 5798 6108
all 6109
spec 887 127 1970
spec 6110 112 6111
spec 6078 5 6112
mp 1375 6113 1970
mp 5859 6053 6114
mp 1389 6115 1970
mp 5596 5832 6116
intro 6117
intro 6118
intro 6119
intro 6120
gen 6121
gen 6122
gen 6123
gen 6124
gen 6125
mp 1423 5590 6126
intro 6127
= 311 5
imp 6129 89
all 6130
imp 6131 89
imp 192 121
imp 6132 6133
spec 1263 5 1970
spec 6134 1 6135
= 3872 1482
imp 6137 89
all 6138
imp 6139 89
+ 1487 252
= 17 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6140 6146
imp 6147 89
imp 6148 89
imp 5772 6149
imp 6150 89
imp 6151 89
imp 232 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 5900 6132
imp 6160 6161
imp 5171 6162
imp 1428 4357
all 6164
all 6165
imp 6166 1448
imp 6167 89
imp 6168 89
imp 232 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 5932 1260
imp 6177 6178
imp 5175 6179
all 6180
imp 3110 5957
all 6182
all 6183
imp 6184 3130
imp 6185 89
imp 6186 89
imp 232 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 5985 1260
imp 6195 6196
imp 5239 6197
all 6198
all 6199
imp 6039 1260
imp 6025 6201
imp 132 6202
all 6203
all 6204
all 6205
spec 1396 127 1970
spec 6206 112 6207
spec 6200 17 6208
spec 6181 5 6209
spec 6163 1 6210
mp 132 6211 1970
mp 1375 6212 1970
mp 1389 6213 1970
mp 1260 6136 6214
= 0 1
imp 6216 89
imp 302 6217
spec 189 0 1970
spec 6218 1 6219
imp 5900 302
mp 1401 5801 1970
spec 5800 17 6222
spec 6221 1 6223
mp 1389 6224 1970
mp 302 6220 6225
refl 1
law 6227
subst 5001 1 0 1970 6228
mp 6216 6226 6229
intro 6230
mp 192 6215 6231
intro 6232
intro 6233
intro 6234
intro 6235
gen 6236
gen 6237
gen 6238
gen 6239
gen 6240
mp 1410 6128 6241
intro 6242
imp 5798 89
all 6244
imp 740 5957
all 6246
all 6247
imp 6248 834
imp 6249 89
imp 6250 89
imp 232 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
spec 892 252 1970
spec 6262 1 6263
= 3852 112
imp 6265 89
all 6266
imp 6267 89
= 3857 5
imp 6269 89
all 6270
imp 6271 89
imp 5921 6149
imp 6273 89
imp 6274 89
imp 232 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
= 3931 1482
imp 6284 89
all 6285
imp 6286 89
+ 1487 3929
= 17 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 6295 89
imp 5921 6296
imp 6297 89
imp 6298 89
imp 232 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 1428 5957
all 6308
all 6309
* 576 127
s 6311
+ 6312 1
= 6313 1434
imp 6314 89
all 6315
imp 6316 89
+ 1439 6311
= 17 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6317 6323
imp 6324 89
imp 6325 89
imp 6310 6326
imp 6327 89
imp 6328 89
imp 232 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
= 722 1434
imp 6338 89
all 6339
imp 6340 89
+ 1439 112
= 17 6342
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 6341 6347
imp 6348 89
imp 6349 89
imp 6310 6350
imp 6351 89
imp 6352 89
imp 232 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
= 5719 1
imp 6361 6362
imp 6337 6363
imp 3110 6011
all 6365
all 6366
imp 6367 3130
imp 6368 89
imp 6369 89
imp 232 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
= 722 3116
imp 6379 89
all 6380
imp 6381 89
+ 3121 112
= 17 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 6390 89
imp 6367 6391
imp 6392 89
imp 6393 89
imp 232 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 104
imp 6378 6403
all 6404
* 5 2203
s 6406
+ 6407 1
= 6408 258
imp 6409 89
all 6410
imp 6411 89
+ 263 6406
= 127 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
imp 251 6420
imp 968 6421
all 6422
all 6423
imp 6424 1039
imp 6425 89
imp 6426 89
imp 232 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6424 1003
imp 6436 89
imp 6437 89
imp 232 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 104
imp 6435 6447
all 6448
all 6449
spec 1055 569 1970
spec 6450 127 6451
spec 6405 311 6452
spec 6364 17 6453
imp 568 5957
all 6455
all 6456
= 6313 3668
imp 6458 89
all 6459
imp 6460 89
+ 3673 6311
= 17 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6461 6467
imp 6468 89
imp 6469 89
imp 6457 6470
imp 6471 89
imp 6472 89
imp 232 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
+ 2095 576
= 169 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 5957
all 6487
all 6488
+ 780 252
s 6490
* 6491 5
s 6492
= 3972 6493
imp 6494 89
all 6495
imp 6496 89
* 1 6493
+ 6498 3970
= 17 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
imp 6506 89
imp 6489 6507
imp 6508 89
imp 6509 89
imp 232 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 5985 6518
imp 740 6011
all 6520
all 6521
imp 6522 834
imp 6523 89
imp 6524 89
imp 232 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
+ 1748 569
= 169 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 6011
all 6539
all 6540
* 747 112
s 6542
+ 6543 1
+ 1424 127
s 6545
* 6546 5
s 6547
= 6544 6548
imp 6549 89
all 6550
imp 6551 89
* 1 6548
+ 6553 6542
= 17 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6552 6559
imp 6560 89
imp 6561 89
imp 6541 6562
imp 6563 89
imp 6564 89
imp 232 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6533 6573
all 6574
= 3698 1434
imp 6576 89
all 6577
imp 6578 89
+ 1439 569
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
imp 6587 89
imp 6166 6588
imp 6589 89
imp 6590 89
imp 232 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6184 6391
imp 6600 89
imp 6601 89
imp 232 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 740 6421
all 6611
all 6612
imp 6613 834
imp 6614 89
imp 6615 89
imp 232 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
+ 2087 569
= 169 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 6421
all 6630
all 6631
+ 2095 127
s 6633
* 6634 5
s 6635
= 1305 6636
imp 6637 89
all 6638
imp 6639 89
* 1 6636
+ 6641 1303
= 17 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6640 6647
imp 6648 89
imp 6649 89
imp 6632 6650
imp 6651 89
imp 6652 89
imp 232 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6624 6661
all 6662
all 6663
imp 6610 6664
* 5 2312
s 6666
+ 6667 1
= 6668 258
imp 6669 89
all 6670
imp 6671 89
+ 263 6666
= 127 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6672 6678
imp 6679 89
imp 251 6680
imp 740 6681
all 6682
all 6683
imp 6684 834
imp 6685 89
imp 6686 89
imp 232 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 1299 6681
all 6696
all 6697
imp 6698 1323
imp 6699 89
imp 6700 89
imp 232 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6695 6709
all 6710
all 6711
imp 6533 6712
all 6713
spec 1340 569 1970
spec 6714 252 6715
spec 6665 112 6716
mp 6599 6717 1970
spec 6575 5 6718
spec 6519 1 6719
mp 5798 6720 1970
subst 6481 532 127 1970 6721
mp 6307 6454 6722
mp 6283 6723 1970
= 311 311
= 3852 5719
imp 6726 89
spec 6727 1 1970
refl 311
law 6729
mp 6725 6728 6730
intro 6731
subst 6272 311 17 6724 6732
mp 6268 1970 6733
intro 6734
gen 6735
mp 6245 6264 6736
intro 6737
dne 6738
mp 315 1970 6739
intro 6740
gen 6741
mp 131 1970 6742
intro 6743
dne 6744
intro 6745
intro 6746
intro 6747
gen 6748
gen 6749
gen 6750
gen 6751
gen 6752
mp 1397 6243 6753
intro 6754
imp 850 1280
all 6756
all 6757
imp 6758 953
imp 6759 89
imp 6760 89
imp 232 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
+ 747 846
= 169 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 1280
all 6775
all 6776
+ 569 618
s 6778
* 6779 5
s 6780
= 1305 6781
imp 6782 89
all 6783
imp 6784 89
* 1 6781
+ 6786 1303
= 17 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6785 6792
imp 6793 89
imp 6794 89
imp 6777 6795
imp 6796 89
imp 6797 89
imp 232 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6769 6806
all 6807
imp 1336 6808
all 6809
imp 236 984
all 6811
all 6812
imp 6813 925
imp 6814 89
imp 6815 89
imp 232 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
+ 576 0
= 169 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 984
all 6830
all 6831
* 127 112
s 6833
+ 6834 1
+ 252 0
s 6836
* 6837 5
s 6838
= 6835 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 6833
= 17 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
imp 6852 89
imp 6832 6853
imp 6854 89
imp 6855 89
imp 232 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6824 6864
all 6865
ind 1336
+ 747 0
= 169 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 1280
all 6873
all 6874
+ 569 0
s 6876
* 6877 5
s 6878
= 722 6879
imp 6880 89
all 6881
imp 6882 89
* 1 6879
+ 6884 112
= 17 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6883 6890
imp 6891 89
imp 6892 89
imp 6875 6893
imp 6894 89
imp 6895 89
imp 232 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
= 1 69
= 70 17
imp 236 1280
all 6907
all 6908
imp 6909 925
imp 6910 89
imp 6911 89
imp 232 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 937
spec 939 112 1970
spec 6921 1 6922
mp 6824 6923 1970
subst 5001 1 51 6924 6228
spec 53 5 1970
subst 6906 51 1 6925 6926
refl 59
law 6928
subst 6905 59 5 6927 6929
imp 568 1280
all 6931
all 6932
imp 6933 4594
imp 6934 89
imp 6935 89
imp 232 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
= 1 3522
refl 3520
law 6946
subst 6945 3520 17 3526 6947
subst 6944 17 3520 6948 1970
subst 6904 5 59 6930 6949
intro 6950
gen 6951
mp 6866 6867 6952
imp 968 4283
all 6954
all 6955
imp 6956 1003
imp 6957 89
imp 6958 89
imp 232 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
= 5 5825
imp 6968 89
imp 6967 6969
imp 6970 89
imp 6971 89
all 6972
imp 1612 4283
all 6974
all 6975
imp 6976 1632
imp 6977 89
imp 6978 89
imp 232 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 1345 4357
all 6988
all 6989
imp 6990 3639
imp 6991 89
imp 6992 89
imp 232 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
* 1 569
= 5 7002
imp 7003 89
imp 7001 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 6987 7009
imp 6081 953
imp 7011 89
imp 7012 89
imp 232 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
* 1 576
= 5 7022
imp 7023 89
imp 5985 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7021 7029
all 7030
spec 1025 127 1970
spec 7031 5 7032
spec 7010 1 7033
mp 6769 7034 1970
+ 780 1480
= 169 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 4283
all 7041
all 7042
* 569 127
s 7044
+ 7045 1
+ 576 620
s 7047
* 7048 5
s 7049
= 7046 7050
imp 7051 89
all 7052
imp 7053 89
* 1 7050
+ 7055 7044
= 17 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7054 7061
imp 7062 89
imp 7063 89
imp 7043 7064
imp 7065 89
imp 7066 89
imp 232 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
+ 1424 1432
= 169 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 4357
all 7081
all 7082
s 6770
* 7084 5
s 7085
= 722 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 112
= 17 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
imp 7099 89
imp 7083 7100
imp 7101 89
imp 7102 89
imp 232 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
* 311 252
* 5719 569
= 7113 1
* 112 5825
* 127 894
= 7116 3852
subst 3106 5 5825 1970 3242
refl 7115
law 7119
subst 7117 5825 5 7118 7120
* 1 854
= 1 7116
= 7116 1
* 1015 252
* 5616 1
* 5 3852
= 7126 7127
spec 85 112 3279
spec 7128 252 7129
= 7113 7002
* 1 127
= 3852 7132
spec 66 112 1970
spec 7133 1 7134
refl 7112
law 7136
subst 7131 311 1015 7135 7137
= 1 7113
* 5719 1
* 127 59
= 7140 7141
* 3856 1
* 252 59
= 7143 7144
all 7145
spec 86 112 1970
spec 7146 1 7147
spec 7142 252 7148
subst 7139 7112 7115 7149 7137
subst 7124 7112 7125 7138 7150
subst 7124 7125 7122 7130 7151
subst 7123 7115 7122 7152 7120
subst 7114 7125 7122 7130 7138
subst 7114 7122 7115 7153 7154
subst 7114 7115 148 7121 7155
imp 568 4357
all 7157
all 7158
* 6311 780
s 7160
+ 7161 1
= 7162 3668
imp 7163 89
all 7164
imp 7165 89
+ 3673 7160
= 17 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7166 7172
imp 7173 89
imp 7174 89
imp 7159 7175
imp 7176 89
imp 7177 89
imp 232 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
s 133
+ 127 168
+ 252 112
s 7189
= 7190 1
+ 17 127
+ 51 7192
+ 252 356
= 1 7194
= 7194 1
+ 127 3495
+ 51 112
+ 252 7198
= 7199 1
+ 51 133
+ 51 7189
= 7202 289
= 1892 3497
spec 15 127 1970
spec 7204 17 7205
refl 7201
law 7207
subst 7203 133 7192 7206 7208
+ 252 289
+ 51 1892
= 7210 7211
+ 569 8
+ 5 2186
= 7213 7214
all 7215
spec 34 127 1970
spec 7216 51 7217
spec 7212 17 7218
subst 7200 7201 7193 7209 7219
= 7194 1892
refl 7188
law 7222
subst 7221 168 3495 3536 7223
subst 7196 7197 7193 7220 7224
subst 7195 7188 7193 7225 7223
+ 7192 51
+ 112 252
+ 7228 51
= 7229 1
+ 17 3494
+ 112 289
+ 51 113
= 7232 7233
+ 127 8
+ 5 128
= 7235 7236
all 7237
spec 34 17 1970
spec 7238 51 7239
spec 7234 127 7240
+ 127 51
+ 17 7242
+ 252 51
+ 112 7244
= 7245 113
spec 7204 51 7205
refl 7243
law 7248
subst 7246 7242 3494 7247 7249
+ 7228 1
+ 112 1892
= 7251 7252
+ 127 5
+ 7254 1
= 7255 7235
all 7256
spec 23 17 1970
spec 7257 127 7258
spec 7253 51 7259
subst 7230 7243 7231 7250 7260
subst 7230 7231 7193 7241 7261
s 7192
= 1 7229
+ 7192 0
s 7265
+ 7228 0
s 7267
= 7268 193
add0 7192
law 7270
refl 7266
law 7272
subst 7269 7265 7192 7271 7273
addS 7192 0
law 7275
subst 7230 7266 7263 7274 7276
refl 7227
law 7278
subst 7264 7227 7263 7277 7279
= 7190 193
refl 7187
law 7282
subst 7281 133 7192 7206 7283
subst 7191 7263 7227 7280 7284
subst 7191 7227 7193 7262 7285
subst 7191 7193 7188 7226 7286
+ 780 576
= 169 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 4283
all 7293
all 7294
+ 576 252
s 7296
* 7297 5
s 7298
= 3931 7299
imp 7300 89
all 7301
imp 7302 89
* 1 7299
+ 7304 3929
= 17 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7303 7310
imp 7311 89
imp 7312 89
imp 7295 7313
imp 7314 89
imp 7315 89
imp 232 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
+ 1424 747
= 169 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 4357
all 7330
all 7331
s 1295
* 7333 5
s 7334
= 722 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 112
= 17 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
imp 7348 89
imp 7332 7349
imp 7350 89
imp 7351 89
imp 232 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
s 7325
= 169 7361
imp 7362 89
all 7363
imp 7364 89
imp 7365 4357
all 7366
all 7367
s 7333
* 7369 5
s 7370
= 6084 7371
imp 7372 89
all 7373
imp 7374 89
* 1 7371
+ 7376 6082
= 17 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7375 7382
imp 7383 89
imp 7384 89
imp 7368 7385
imp 7386 89
imp 7387 89
imp 232 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7360 7396
imp 850 5957
all 7398
all 7399
* 112 1424
s 7401
+ 7402 1
= 7403 859
imp 7404 89
all 7405
imp 7406 89
+ 864 7401
= 17 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7407 7413
imp 7414 89
imp 7415 89
imp 7400 7416
imp 7417 89
imp 7418 89
imp 232 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 6259 7427
all 7428
spec 887 252 1970
spec 7429 133 7430
spec 7397 311 7431
= 3972 7335
imp 7433 89
all 7434
imp 7435 89
+ 7340 3970
= 17 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7436 7442
imp 7443 89
imp 7444 89
imp 7332 7445
imp 7446 89
imp 7447 89
imp 232 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7001 7456
spec 7457 1 1970
mp 6967 7458 1970
mp 7324 7432 7459
subst 7186 7187 7188 7287 7460
subst 7111 7112 148 7156 7461
intro 7462
mp 6968 1970 1970
intro 7464
intro 7465
mp 6970 1970 7466
intro 7467
dne 7468
mp 6968 7463 7469
intro 7470
mp 6967 1970 1970
intro 7472
intro 7473
mp 6970 1970 7474
intro 7475
dne 7476
mp 6967 7471 7477
intro 7478
mp 6971 7479 1970
mp 7075 1970 7480
intro 7481
gen 7482
mp 6973 7035 7483
intro 7484
dne 7485
intro 7486
gen 7487
intro 7488
gen 7489
mp 6810 6953 7490
intro 7491
gen 7492
gen 7493
gen 7494
mp 1341 6755 7495
intro 7496
+ 148 1
= 7498 17
imp 7499 89
all 7500
imp 7501 89
= 113 148
imp 7503 89
all 7504
imp 7505 89
= 128 146
imp 7507 89
all 7508
imp 7509 89
= 147 5
imp 7511 89
all 7512
imp 7513 89
imp 7514 692
imp 7510 7515
= 1892 17
imp 7517 89
all 7518
imp 7519 89
imp 108 2998
imp 7520 7521
all 7522
spec 125 17 1970
spec 7523 70 7524
spec 7516 5 7525
= 128 5719
imp 7527 89
all 7528
imp 7529 89
imp 302 7530
spec 332 17 1970
spec 7531 1 7532
imp 6217 302
imp 97 7534
spec 210 0 1970
spec 7535 1 7536
mp 97 7537 3091
refl 0
law 7539
subst 191 0 1 1970 7540
mp 191 1970 7541
intro 7542
mp 6217 7538 7543
mp 302 7533 7544
mp 7506 7526 7545
= 148 1
imp 7547 7514
spec 110 70 1970
spec 7548 5 7549
mp 1257 7550 1970
mp 7502 7546 7551
intro 7552
* 17 0
mul0 17
law 7555
= 148 311
refl 70
law 7558
subst 7557 1 0 1970 7559
subst 7547 7554 0 7556 7560
= 1 148
subst 7562 70 5 1970 7559
subst 1921 70 0 7561 7563
mp 1897 1970 7564
intro 7565
mp 192 7553 7566
mp 117 1970 7567
intro 7568
gen 7569
mp 1259 1970 7570
intro 7571
dne 7572
intro 7573
intro 7574
gen 7575
gen 7576
mp 1264 7497 7577
intro 7578
imp 964 302
all 7580
imp 1253 7581
all 7582
imp 936 302
all 7584
ind 1253
imp 236 830
all 7587
all 7588
imp 7589 925
imp 7590 89
imp 7591 89
imp 232 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 937
spec 939 5 1970
spec 7601 1 7602
mp 936 7603 1970
subst 5001 1 51 7604 6228
spec 92 51 1970
subst 302 51 1 7605 7606
intro 7607
gen 7608
mp 7585 7586 7609
= 5 7132
imp 7611 89
imp 4402 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 1643 7617
imp 6973 89
imp 6769 7619
all 7620
spec 1025 17 1970
spec 7621 5 7622
spec 7618 1 7623
mp 964 7624 1970
mp 1016 1970 1970
intro 7626
intro 7627
mp 1018 1970 7628
intro 7629
dne 7630
subst 3106 5 1015 7631 3242
spec 309 1 1970
spec 308 112 7633
imp 4402 302
spec 7635 1 1970
mp 1014 1970 1970
intro 7637
intro 7638
mp 1018 1970 7639
intro 7640
dne 7641
mp 1014 7636 7642
mp 302 7634 7643
mp 417 7644 1970
subst 302 1015 5 7632 7645
mp 298 1970 7646
intro 7647
gen 7648
mp 1021 7625 7649
intro 7650
dne 7651
intro 7652
gen 7653
intro 7654
gen 7655
mp 7583 7610 7656
intro 7657
gen 7658
mp 1256 7579 7659
intro 7660
* 618 17
+ 7662 1
= 7663 148
imp 7664 89
all 7665
imp 7666 89
= 1240 7662
imp 7668 89
all 7669
imp 7670 89
* 620 112
= 1305 7672
imp 7673 89
all 7674
imp 7675 89
+ 7672 1
= 7677 5
imp 7678 89
all 7679
imp 7680 89
= 1305 5
imp 7682 89
all 7683
imp 7684 89
imp 7681 7685
imp 7676 7686
= 7046 17
imp 7688 89
all 7689
imp 7690 89
= 7046 5
imp 7692 89
all 7693
imp 7694 89
imp 108 7695
imp 7691 7696
all 7697
s 148
spec 125 7699 1970
spec 7698 3667 7700
spec 7687 70 7701
+ 146 51
+ 7703 1
= 7704 7662
imp 7705 89
all 7706
imp 7707 89
= 1240 7703
imp 7709 89
all 7710
imp 7711 89
+ 1303 51
= 1305 7713
imp 7714 89
all 7715
imp 7716 89
+ 7713 1
= 7718 5
imp 7719 89
all 7720
imp 7721 89
imp 7722 7685
imp 7717 7723
+ 148 51
spec 7698 7725 7700
spec 7724 3667 7726
= 7699 7725
= 1239 1
imp 7729 7685
spec 110 7699 1970
spec 7730 7725 7731
+ 51 1644
= 1 7703
= 7703 1
+ 1644 51
* 17 127
+ 7737 1
+ 1 7737
= 7738 7739
spec 15 1644 1970
spec 7740 51 7741
= 7703 4631
spec 7133 5 7134
refl 7725
law 7745
subst 7743 148 1644 7744 7746
subst 7735 7736 7733 7742 7747
subst 7734 7725 7733 7748 7746
s 1644
+ 7737 51
= 1 7751
= 7751 1
+ 1644 0
s 7754
+ 7737 0
s 7756
= 7757 193
add0 1644
law 7759
refl 7755
law 7761
subst 7758 7754 1644 7760 7762
addS 1644 0
law 7764
subst 7753 7755 7750 7763 7765
refl 7736
law 7767
subst 7752 7736 7750 7766 7768
= 1239 193
refl 7699
law 7771
subst 7770 148 1644 7744 7772
subst 7729 7750 7736 7769 7773
subst 7729 7736 7733 7742 7774
subst 7729 7733 7725 7749 7775
mp 7728 7732 7776
mp 7712 7727 7777
+ 146 17
+ 7779 1
= 7780 7662
imp 7781 89
all 7782
imp 7783 89
= 7704 7779
imp 7785 89
all 7786
imp 7787 89
+ 1303 112
= 7718 7789
imp 7790 89
all 7791
imp 7792 89
+ 7789 1
= 7794 5
imp 7795 89
all 7796
imp 7797 89
imp 7798 7722
imp 7793 7799
+ 7044 51
+ 7801 1
= 7802 17
imp 7803 89
all 7804
imp 7805 89
= 7802 5
imp 7807 89
all 7808
imp 7809 89
imp 108 7810
imp 7806 7811
all 7812
+ 148 5
spec 125 7725 1970
spec 7813 7814 7815
spec 7800 3667 7816
= 147 146
imp 7818 89
all 7819
imp 7820 89
+ 1303 1
= 7822 1303
imp 7823 89
all 7824
imp 7825 89
+ 1303 5
= 7718 7827
imp 7828 89
all 7829
imp 7830 89
imp 302 7831
imp 7826 7832
+ 7044 1
= 7834 7044
imp 7835 89
all 7836
imp 7837 89
+ 7044 17
+ 7839 1
+ 7044 5
= 7840 7841
imp 7842 89
all 7843
imp 7844 89
imp 108 7845
imp 7838 7846
all 7847
* 576 252
+ 7849 1
= 7850 112
imp 7851 89
all 7852
imp 7853 89
+ 7849 17
+ 7855 1
= 7856 135
imp 7857 89
all 7858
imp 7859 89
imp 108 7860
imp 7854 7861
all 7862
all 7863
spec 144 148 1970
spec 7864 148 7865
spec 7848 51 7866
spec 7833 5 7867
spec 92 148 1970
mp 7821 7868 7869
mp 298 7870 1970
mp 7788 7817 7871
= 7814 3667
= 7779 1
imp 7874 7798
spec 110 7814 1970
spec 7875 3667 7876
+ 5 1644
= 1 7662
= 7662 1
* 7198 5
* 3494 17
= 7882 1
+ 218 148
+ 5620 146
= 7885 1
+ 5 148
+ 17 146
= 7888 25
refl 7887
law 7890
subst 7889 148 1644 7744 7891
+ 1 146
= 7885 7893
refl 7884
law 7895
subst 7894 218 5 5673 7896
subst 7886 7887 7878 7892 7897
* 3494 1
+ 55 3852
= 7899 7900
spec 2574 112 2575
spec 7901 5 7902
subst 7883 7884 7878 7898 7903
* 1 17
= 7662 7905
= 618 1
= 128 2069
spec 15 112 1970
spec 7908 51 7909
= 1 7242
= 7242 1
+ 127 0
s 7913
= 7914 193
add0 112
law 7916
refl 3523
law 7918
subst 7915 3522 112 7917 7919
addS 112 0
law 7921
subst 7912 3523 356 7920 7922
refl 3517
law 7924
subst 7911 3517 356 7923 7925
subst 7907 3517 7198 7910 7926
refl 3667
law 7928
subst 7906 356 7198 7927 7929
subst 7880 7881 7878 7904 7930
subst 7879 3667 7878 7931 7929
+ 1644 5
spec 7740 5 7741
= 7779 42
refl 7814
law 7936
subst 7935 148 1644 7744 7937
subst 7874 7933 7878 7934 7938
subst 7874 7878 3667 7932 7939
mp 7873 7877 7940
mp 7784 7872 7941
mp 7708 7778 7942
mp 7671 7702 7943
= 7677 5719
imp 7945 89
all 7946
imp 7947 89
imp 121 7948
imp 5092 7949
* 846 17
+ 7951 1
= 7952 3856
imp 7953 89
all 7954
imp 7955 89
imp 108 7956
imp 5115 7957
all 7958
* 1480 17
+ 7960 1
= 7961 148
imp 7962 89
all 7963
imp 7964 89
imp 108 7965
imp 5122 7966
all 7967
all 7968
spec 157 356 1970
spec 7969 17 7970
spec 7959 5 7971
spec 7950 1 7972
mp 1238 7973 1970
mp 108 7974 1970
mp 7667 7944 7975
intro 7976
intro 7977
intro 7978
gen 7979
gen 7980
gen 7981
gen 7982
mp 1251 7661 7983
intro 7984
= 5 1231
= 17 1231
= 112 1
refl 1231
law 7989
= 169 1173
imp 7991 89
all 7992
imp 7993 89
imp 7994 1072
all 7995
all 7996
+ 1231 1
* 1174 5
s 7999
= 7998 8000
imp 8001 89
all 8002
imp 8003 89
* 1 8000
+ 8005 1230
= 17 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8004 8011
imp 8012 89
imp 8013 89
imp 7997 8014
imp 8015 89
imp 8016 89
imp 232 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
= 722 8000
imp 8026 89
all 8027
imp 8028 89
+ 8005 112
= 17 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8029 8035
imp 8036 89
imp 8037 89
imp 7997 8038
imp 8039 89
imp 8040 89
imp 232 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
= 619 8000
imp 8050 89
all 8051
imp 8052 89
+ 8005 127
= 17 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8053 8059
imp 8060 89
imp 8061 89
imp 7997 8062
imp 8063 89
imp 8064 89
imp 232 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8049 104
imp 8073 8074
all 8075
spec 3655 1173 3656
spec 8076 1 8077
spec 8075 1230 8078
= 619 3668
imp 8080 89
all 8081
imp 8082 89
+ 3673 127
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 89
imp 3663 8092
imp 8093 89
imp 8094 89
imp 232 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
+ 1174 1
= 8104 1186
imp 8105 89
all 8106
imp 8107 89
+ 1191 1173
= 17 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8108 8114
imp 8115 89
imp 8116 89
imp 1184 8117
imp 8118 89
imp 8119 89
imp 232 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
= 3872 1186
imp 8129 89
all 8130
imp 8131 89
+ 1191 252
= 17 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 8132 8138
imp 8139 89
imp 8140 89
imp 1184 8141
imp 8142 89
imp 8143 89
imp 232 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
= 722 1186
imp 8153 89
all 8154
imp 8155 89
+ 1191 112
= 17 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8156 8162
imp 8163 89
imp 8164 89
imp 1184 8165
imp 8166 89
imp 8167 89
imp 232 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 1921
imp 8152 8177
imp 8176 104
imp 1211 8179
all 8180
spec 3655 216 3656
spec 8181 5 8182
spec 8178 1173 8183
mp 1211 8184 1970
* 216 216
= 8186 1
+ 51 2702
+ 51 8188
= 1 1173
= 1173 1
+ 8188 51
= 8192 1
+ 2702 51
+ 51 8194
= 8195 289
+ 2702 1
+ 51 289
= 8197 8198
spec 2471 51 2472
spec 8199 51 8200
refl 8195
law 8202
subst 8196 8194 8188 8201 8203
+ 8188 1
+ 51 8197
= 8205 8206
spec 2471 2702 2472
spec 8207 51 8208
subst 8193 8195 8189 8204 8209
s 8188
= 1 8192
+ 8188 0
s 8213
= 8214 193
add0 8188
law 8216
refl 8214
law 8218
subst 8215 8213 8188 8217 8219
addS 8188 0
law 8221
subst 8193 8214 8211 8220 8222
refl 8192
law 8224
subst 8212 8192 8211 8223 8225
= 1173 193
= 1127 1
s 2702
= 1 8194
= 8194 1
+ 2702 0
s 8232
= 8233 193
add0 2702
law 8235
refl 8233
law 8237
subst 8234 8232 2702 8236 8238
addS 2702 0
law 8240
subst 8231 8233 8229 8239 8241
refl 8194
law 8243
subst 8230 8194 8229 8242 8244
= 1127 193
refl 1127
law 8247
subst 8246 216 2702 2743 8248
subst 8228 8229 8194 8245 8249
subst 8228 8194 8188 8201 8250
refl 1173
law 8252
subst 8227 1127 8188 8251 8253
subst 8191 8211 8192 8226 8254
subst 8191 8192 8189 8210 8255
subst 8190 1173 8189 8256 8253
* 2702 2702
= 8258 1
+ 2702 2702
spec 8199 2702 8200
* 51 2702
+ 8262 8262
= 8263 1
+ 2702 8262
= 8265 8197
= 8262 1
+ 2533 2533
= 8268 1
+ 51 2533
= 8270 289
refl 8270
law 8272
subst 8271 2533 51 2548 8273
+ 1 2533
= 8268 8275
refl 8268
law 8277
subst 8276 2533 51 2548 8278
subst 8269 8270 2702 8274 8279
spec 2555 51 2561
subst 8267 8268 2702 8280 8281
refl 8265
law 8283
subst 8266 8262 2702 8282 8284
+ 1 8262
= 8263 8286
refl 8263
law 8288
subst 8287 8262 2702 8282 8289
subst 8264 8265 8260 8285 8290
spec 2722 2702 2723
subst 8259 8263 8260 8291 8292
subst 8259 8260 8189 8261 8293
* 2702 216
= 8295 2720
refl 8295
law 8297
subst 8296 216 2702 2743 8298
= 8186 4514
refl 8186
law 8301
subst 8300 216 2702 2743 8302
subst 8187 8295 8258 8299 8303
subst 8187 8258 8189 8294 8304
subst 8187 8189 1173 8257 8305
imp 1137 1557
imp 8307 89
imp 8308 89
imp 232 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
s 3697
+ 8318 1
= 8319 1186
imp 8320 89
all 8321
imp 8322 89
+ 1191 3697
= 17 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8323 8329
imp 8330 89
imp 8331 89
imp 1184 8332
imp 8333 89
imp 8334 89
imp 232 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8317 8343
= 8319 859
imp 8345 89
all 8346
imp 8347 89
+ 864 3697
= 17 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8348 8354
imp 8355 89
imp 8356 89
imp 4558 8357
imp 8358 89
imp 8359 89
imp 232 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 1113 8368
all 8369
spec 887 216 1970
spec 8370 51 8371
spec 8344 216 8372
* 51 216
= 8374 1
= 1 216
refl 216
law 8377
subst 8376 216 2702 2743 8378
= 8374 55
refl 8374
law 8381
subst 8380 216 2702 2743 8382
subst 8375 8262 2702 8282 8383
subst 8375 2702 216 8379 8384
imp 1075 276
imp 8386 89
imp 8387 89
imp 232 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 1075 925
imp 8397 89
imp 8398 89
imp 232 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
= 8319 1139
imp 8408 89
all 8409
imp 8410 89
+ 1144 3697
= 17 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8411 8417
imp 8418 89
imp 8419 89
imp 1137 8420
imp 8421 89
imp 8422 89
imp 232 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8407 8431
spec 8370 0 8371
spec 8432 51 8433
spec 287 216 1970
mp 8396 8434 8435
subst 8317 8374 216 8385 8436
mp 4863 8373 8437
subst 8176 8186 1173 8306 8438
mp 8128 8185 8439
subst 8103 5 1173 8440 1970
mp 8049 8079 8441
* 1222 216
= 8443 1
+ 51 8189
+ 51 8445
+ 51 8446
+ 51 8447
+ 51 8448
+ 51 8449
+ 51 8450
+ 51 8451
+ 51 8452
+ 51 8453
+ 51 8454
+ 51 8455
= 1 1230
= 1230 1
+ 8455 51
= 8459 1
+ 8454 51
+ 51 8461
= 8462 289
= 8461 1
+ 8453 51
+ 51 8465
= 8466 289
= 8465 1
+ 8452 51
+ 51 8469
= 8470 289
= 8469 1
+ 8451 51
+ 51 8473
= 8474 289
= 8473 1
+ 8450 51
+ 51 8477
= 8478 289
= 8477 1
+ 8449 51
+ 51 8481
= 8482 289
= 8481 1
+ 8448 51
+ 51 8485
= 8486 289
= 8485 1
+ 8447 51
+ 51 8489
= 8490 289
= 8489 1
+ 8446 51
+ 51 8493
= 8494 289
= 8493 1
+ 8445 51
+ 51 8497
= 8498 289
= 8497 1
+ 8189 51
+ 51 8501
= 8502 289
= 8501 1
+ 51 8192
= 8505 289
refl 8505
law 8507
subst 8506 8192 8189 8210 8508
+ 8189 1
+ 51 8205
= 8510 8511
spec 2471 8188 2472
spec 8512 51 8513
subst 8504 8505 8445 8509 8514
refl 8502
law 8516
subst 8503 8501 8445 8515 8517
+ 8445 1
+ 51 8510
= 8519 8520
spec 2471 8189 2472
spec 8521 51 8522
subst 8500 8502 8446 8518 8523
refl 8498
law 8525
subst 8499 8497 8446 8524 8526
+ 8446 1
+ 51 8519
= 8528 8529
spec 2471 8445 2472
spec 8530 51 8531
subst 8496 8498 8447 8527 8532
refl 8494
law 8534
subst 8495 8493 8447 8533 8535
+ 8447 1
+ 51 8528
= 8537 8538
spec 2471 8446 2472
spec 8539 51 8540
subst 8492 8494 8448 8536 8541
refl 8490
law 8543
subst 8491 8489 8448 8542 8544
+ 8448 1
+ 51 8537
= 8546 8547
spec 2471 8447 2472
spec 8548 51 8549
subst 8488 8490 8449 8545 8550
refl 8486
law 8552
subst 8487 8485 8449 8551 8553
+ 8449 1
+ 51 8546
= 8555 8556
spec 2471 8448 2472
spec 8557 51 8558
subst 8484 8486 8450 8554 8559
refl 8482
law 8561
subst 8483 8481 8450 8560 8562
+ 8450 1
+ 51 8555
= 8564 8565
spec 2471 8449 2472
spec 8566 51 8567
subst 8480 8482 8451 8563 8568
refl 8478
law 8570
subst 8479 8477 8451 8569 8571
+ 8451 1
+ 51 8564
= 8573 8574
spec 2471 8450 2472
spec 8575 51 8576
subst 8476 8478 8452 8572 8577
refl 8474
law 8579
subst 8475 8473 8452 8578 8580
+ 8452 1
+ 51 8573
= 8582 8583
spec 2471 8451 2472
spec 8584 51 8585
subst 8472 8474 8453 8581 8586
refl 8470
law 8588
subst 8471 8469 8453 8587 8589
+ 8453 1
+ 51 8582
= 8591 8592
spec 2471 8452 2472
spec 8593 51 8594
subst 8468 8470 8454 8590 8595
refl 8466
law 8597
subst 8467 8465 8454 8596 8598
+ 8454 1
+ 51 8591
= 8600 8601
spec 2471 8453 2472
spec 8602 51 8603
subst 8464 8466 8455 8599 8604
refl 8462
law 8606
subst 8463 8461 8455 8605 8607
+ 8455 1
+ 51 8600
= 8609 8610
spec 2471 8454 2472
spec 8611 51 8612
subst 8460 8462 8456 8608 8613
s 8455
= 1 8459
+ 8455 0
s 8617
= 8618 193
add0 8455
law 8620
refl 8618
law 8622
subst 8619 8617 8455 8621 8623
addS 8455 0
law 8625
subst 8460 8618 8615 8624 8626
refl 8459
law 8628
subst 8616 8459 8615 8627 8629
= 1230 193
= 1229 1
s 8454
= 1 8461
+ 8454 0
s 8635
= 8636 193
add0 8454
law 8638
refl 8636
law 8640
subst 8637 8635 8454 8639 8641
addS 8454 0
law 8643
subst 8464 8636 8633 8642 8644
refl 8461
law 8646
subst 8634 8461 8633 8645 8647
= 1229 193
= 1228 1
s 8453
= 1 8465
+ 8453 0
s 8653
= 8654 193
add0 8453
law 8656
refl 8654
law 8658
subst 8655 8653 8453 8657 8659
addS 8453 0
law 8661
subst 8468 8654 8651 8660 8662
refl 8465
law 8664
subst 8652 8465 8651 8663 8665
= 1228 193
= 1227 1
s 8452
= 1 8469
+ 8452 0
s 8671
= 8672 193
add0 8452
law 8674
refl 8672
law 8676
subst 8673 8671 8452 8675 8677
addS 8452 0
law 8679
subst 8472 8672 8669 8678 8680
refl 8469
law 8682
subst 8670 8469 8669 8681 8683
= 1227 193
= 1226 1
s 8451
= 1 8473
+ 8451 0
s 8689
= 8690 193
add0 8451
law 8692
refl 8690
law 8694
subst 8691 8689 8451 8693 8695
addS 8451 0
law 8697
subst 8476 8690 8687 8696 8698
refl 8473
law 8700
subst 8688 8473 8687 8699 8701
= 1226 193
= 1225 1
s 8450
= 1 8477
+ 8450 0
s 8707
= 8708 193
add0 8450
law 8710
refl 8708
law 8712
subst 8709 8707 8450 8711 8713
addS 8450 0
law 8715
subst 8480 8708 8705 8714 8716
refl 8477
law 8718
subst 8706 8477 8705 8717 8719
= 1225 193
= 1224 1
s 8449
= 1 8481
+ 8449 0
s 8725
= 8726 193
add0 8449
law 8728
refl 8726
law 8730
subst 8727 8725 8449 8729 8731
addS 8449 0
law 8733
subst 8484 8726 8723 8732 8734
refl 8481
law 8736
subst 8724 8481 8723 8735 8737
= 1224 193
= 1223 1
s 8448
= 1 8485
+ 8448 0
s 8743
= 8744 193
add0 8448
law 8746
refl 8744
law 8748
subst 8745 8743 8448 8747 8749
addS 8448 0
law 8751
subst 8488 8744 8741 8750 8752
refl 8485
law 8754
subst 8742 8485 8741 8753 8755
= 1223 193
= 1222 1
s 8447
= 1 8489
+ 8447 0
s 8761
= 8762 193
add0 8447
law 8764
refl 8762
law 8766
subst 8763 8761 8447 8765 8767
addS 8447 0
law 8769
subst 8492 8762 8759 8768 8770
refl 8489
law 8772
subst 8760 8489 8759 8771 8773
= 1222 193
= 1221 1
s 8446
= 1 8493
+ 8446 0
s 8779
= 8780 193
add0 8446
law 8782
refl 8780
law 8784
subst 8781 8779 8446 8783 8785
addS 8446 0
law 8787
subst 8496 8780 8777 8786 8788
refl 8493
law 8790
subst 8778 8493 8777 8789 8791
= 1221 193
= 1220 1
s 8445
= 1 8497
+ 8445 0
s 8797
= 8798 193
add0 8445
law 8800
refl 8798
law 8802
subst 8799 8797 8445 8801 8803
addS 8445 0
law 8805
subst 8500 8798 8795 8804 8806
refl 8497
law 8808
subst 8796 8497 8795 8807 8809
= 1220 193
= 1174 1
s 8189
= 1 8501
+ 8189 0
s 8815
= 8816 193
add0 8189
law 8818
refl 8816
law 8820
subst 8817 8815 8189 8819 8821
addS 8189 0
law 8823
subst 8504 8816 8813 8822 8824
refl 8501
law 8826
subst 8814 8501 8813 8825 8827
= 1174 193
refl 1174
law 8830
subst 8829 1173 8189 8256 8831
subst 8812 8813 8501 8828 8832
subst 8812 8501 8445 8515 8833
refl 1220
law 8835
subst 8811 1174 8445 8834 8836
subst 8794 8795 8497 8810 8837
subst 8794 8497 8446 8524 8838
refl 1221
law 8840
subst 8793 1220 8446 8839 8841
subst 8776 8777 8493 8792 8842
subst 8776 8493 8447 8533 8843
refl 1222
law 8845
subst 8775 1221 8447 8844 8846
subst 8758 8759 8489 8774 8847
subst 8758 8489 8448 8542 8848
refl 1223
law 8850
subst 8757 1222 8448 8849 8851
subst 8740 8741 8485 8756 8852
subst 8740 8485 8449 8551 8853
refl 1224
law 8855
subst 8739 1223 8449 8854 8856
subst 8722 8723 8481 8738 8857
subst 8722 8481 8450 8560 8858
refl 1225
law 8860
subst 8721 1224 8450 8859 8861
subst 8704 8705 8477 8720 8862
subst 8704 8477 8451 8569 8863
refl 1226
law 8865
subst 8703 1225 8451 8864 8866
subst 8686 8687 8473 8702 8867
subst 8686 8473 8452 8578 8868
refl 1227
law 8870
subst 8685 1226 8452 8869 8871
subst 8668 8669 8469 8684 8872
subst 8668 8469 8453 8587 8873
refl 1228
law 8875
subst 8667 1227 8453 8874 8876
subst 8650 8651 8465 8666 8877
subst 8650 8465 8454 8596 8878
refl 1229
law 8880
subst 8649 1228 8454 8879 8881
subst 8632 8633 8461 8648 8882
subst 8632 8461 8455 8605 8883
refl 1230
law 8885
subst 8631 1229 8455 8884 8886
subst 8458 8615 8459 8630 8887
subst 8458 8459 8456 8614 8888
subst 8457 1230 8456 8889 8886
* 8448 2702
= 8891 1
+ 2702 8454
spec 8199 8454 8200
* 8447 2702
+ 8262 8895
= 8896 1
+ 2702 8895
= 8898 8197
= 8895 1
+ 2702 8452
spec 8199 8452 8200
* 8446 2702
+ 8262 8903
= 8904 1
+ 2702 8903
= 8906 8197
= 8903 1
+ 2702 8450
spec 8199 8450 8200
* 8445 2702
+ 8262 8911
= 8912 1
+ 2702 8911
= 8914 8197
= 8911 1
+ 2702 8448
spec 8199 8448 8200
* 8189 2702
+ 8262 8919
= 8920 1
+ 2702 8919
= 8922 8197
= 8919 1
+ 2702 8446
spec 8199 8446 8200
* 8188 2702
+ 8262 8927
= 8928 1
+ 2702 8927
= 8930 8197
= 8927 1
+ 2702 8189
spec 8199 8189 8200
+ 8262 8258
= 8935 1
+ 2702 8258
= 8937 8197
refl 8937
law 8939
subst 8938 8258 8189 8294 8940
+ 1 8258
= 8935 8942
refl 8935
law 8944
subst 8943 8262 2702 8282 8945
subst 8936 8937 8933 8941 8946
* 8188 1
+ 55 2720
= 8948 8949
spec 2574 2702 2575
spec 8950 2702 8951
subst 8932 8935 8933 8947 8952
subst 8932 8933 8446 8934 8953
refl 8930
law 8955
subst 8931 8927 8446 8954 8956
+ 1 8927
= 8928 8958
refl 8928
law 8960
subst 8959 8262 2702 8282 8961
subst 8929 8930 8925 8957 8962
* 8189 1
+ 55 8948
= 8964 8965
spec 2574 8188 2575
spec 8966 2702 8967
subst 8924 8928 8925 8963 8968
subst 8924 8925 8448 8926 8969
refl 8922
law 8971
subst 8923 8919 8448 8970 8972
+ 1 8919
= 8920 8974
refl 8920
law 8976
subst 8975 8262 2702 8282 8977
subst 8921 8922 8917 8973 8978
* 8445 1
+ 55 8964
= 8980 8981
spec 2574 8189 2575
spec 8982 2702 8983
subst 8916 8920 8917 8979 8984
subst 8916 8917 8450 8918 8985
refl 8914
law 8987
subst 8915 8911 8450 8986 8988
+ 1 8911
= 8912 8990
refl 8912
law 8992
subst 8991 8262 2702 8282 8993
subst 8913 8914 8909 8989 8994
* 8446 1
+ 55 8980
= 8996 8997
spec 2574 8445 2575
spec 8998 2702 8999
subst 8908 8912 8909 8995 9000
subst 8908 8909 8452 8910 9001
refl 8906
law 9003
subst 8907 8903 8452 9002 9004
+ 1 8903
= 8904 9006
refl 8904
law 9008
subst 9007 8262 2702 8282 9009
subst 8905 8906 8901 9005 9010
* 8447 1
+ 55 8996
= 9012 9013
spec 2574 8446 2575
spec 9014 2702 9015
subst 8900 8904 8901 9011 9016
subst 8900 8901 8454 8902 9017
refl 8898
law 9019
subst 8899 8895 8454 9018 9020
+ 1 8895
= 8896 9022
refl 8896
law 9024
subst 9023 8262 2702 8282 9025
subst 8897 8898 8893 9021 9026
* 8448 1
+ 55 9012
= 9028 9029
spec 2574 8447 2575
spec 9030 2702 9031
subst 8892 8896 8893 9027 9032
subst 8892 8893 8456 8894 9033
* 8448 216
= 9035 9028
refl 9035
law 9037
subst 9036 216 2702 2743 9038
= 8443 4514
refl 8443
law 9041
subst 9040 1222 8448 8849 9042
subst 8444 9035 8891 9039 9043
subst 8444 8891 8456 9034 9044
subst 8444 8456 1230 8890 9045
= 169 1127
imp 9047 89
all 9048
imp 9049 89
imp 9050 1072
all 9051
all 9052
+ 1223 1
* 1173 5
s 9055
= 9054 9056
imp 9057 89
all 9058
imp 9059 89
* 1 9056
+ 9061 1222
= 17 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 9060 9067
imp 9068 89
imp 9069 89
imp 9053 9070
imp 9071 89
imp 9072 89
imp 232 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
= 722 9056
imp 9082 89
all 9083
imp 9084 89
+ 9061 112
= 17 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9085 9091
imp 9092 89
imp 9093 89
imp 9053 9094
imp 9095 89
imp 9096 89
imp 232 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
= 8319 8000
imp 9106 89
all 9107
imp 9108 89
+ 8005 3697
= 17 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9109 9115
imp 9116 89
imp 9117 89
imp 7997 9118
imp 9119 89
imp 9120 89
imp 232 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9105 9129
spec 8370 1127 8371
spec 9130 1222 9131
* 1173 216
= 9133 1
= 1 1222
subst 9135 1222 8448 8849 8846
* 8189 216
= 9137 8964
refl 9137
law 9139
subst 9138 216 2702 2743 9140
= 9133 4514
refl 9133
law 9143
subst 9142 1173 8189 8256 9144
subst 9134 9137 8919 9141 9145
subst 9134 8919 8448 8970 9146
subst 9134 8448 1222 9136 9147
= 8319 9056
imp 9149 89
all 9150
imp 9151 89
+ 9061 3697
= 17 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9152 9158
imp 9159 89
imp 9160 89
imp 9053 9161
imp 9162 89
imp 9163 89
imp 232 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 8176 9172
spec 8370 216 8371
spec 9173 1173 9174
mp 8128 9175 8439
subst 9105 9133 1222 9148 9176
mp 9081 9132 9177
subst 8049 8443 1230 9046 9178
mp 8025 8442 9179
subst 3573 1 1230 9180 4074
subst 3491 1231 1231 7990 9181
subst 7988 193 1231 9182 1970
intro 9183
mp 1114 9184 4779
intro 9185
mp 1113 9186 4784
intro 9187
mp 1212 1970 4789
intro 9189
dne 9190
mp 1117 9188 9191
intro 9192
mp 1211 1970 1970
intro 9194
intro 9195
mp 1212 1970 9196
intro 9197
dne 9198
mp 1211 9193 9199
intro 9200
mp 1213 9201 1970
mp 7987 1970 9202
intro 9203
gen 9204
mp 1215 1970 9205
intro 9206
dne 9207
mp 7986 1970 9208
intro 9209
gen 9210
mp 1218 1970 9211
intro 9212
dne 9213
intro 9214
gen 9215
mp 1234 7985 9216
intro 9217
= 5 1174
= 17 1174
spec 8181 1 8182
spec 8180 1173 9221
= 3872 1139
imp 9223 89
all 9224
imp 9225 89
+ 1144 252
= 17 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9226 9232
imp 9233 89
imp 9234 89
imp 1137 9235
imp 9236 89
imp 9237 89
imp 232 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 8317 1921
imp 9246 9247
imp 8317 104
imp 1164 9249
all 9250
spec 3655 51 3656
spec 9251 5 9252
spec 9248 216 9253
mp 1164 9254 1970
mp 4863 9255 8437
subst 8103 5 216 9256 1970
mp 8176 9222 9257
mp 8128 9258 8439
subst 3573 1 1173 9259 4074
subst 3491 1174 1174 8831 9260
subst 7988 193 1174 9261 1970
intro 9262
mp 1114 9263 4779
intro 9264
mp 1113 9265 4784
intro 9266
mp 1165 1970 4789
intro 9268
dne 9269
mp 1117 9267 9270
intro 9271
mp 1164 1970 1970
intro 9273
intro 9274
mp 1165 1970 9275
intro 9276
dne 9277
mp 1164 9272 9278
intro 9279
mp 1166 9280 1970
mp 9220 1970 9281
intro 9282
gen 9283
mp 1168 1970 9284
intro 9285
dne 9286
mp 9219 1970 9287
intro 9288
gen 9289
mp 1171 1970 9290
intro 9291
dne 9292
intro 9293
gen 9294
mp 1177 9218 9295
intro 9296
= 5 1127
= 17 1127
spec 9251 1 9252
spec 9250 216 9300
= 3872 219
imp 9302 89
all 9303
imp 9304 89
+ 224 252
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
imp 1075 9314
imp 9315 89
imp 9316 89
imp 232 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 8407 1921
imp 9325 9326
imp 8407 104
imp 1099 9328
all 9329
spec 3655 0 3656
spec 9330 5 9331
spec 9327 51 9332
mp 1099 9333 1970
mp 8396 9334 8435
subst 8103 5 51 9335 1970
mp 8317 9301 9336
mp 4863 9337 8437
subst 3573 1 216 9338 4074
subst 3491 1127 1127 8248 9339
subst 7988 193 1127 9340 1970
intro 9341
mp 1114 9342 4779
intro 9343
mp 1113 9344 4784
intro 9345
mp 1119 1970 4789
intro 9347
dne 9348
mp 1117 9346 9349
intro 9350
mp 1099 1970 1970
intro 9352
intro 9353
mp 1119 1970 9354
intro 9355
dne 9356
mp 1099 9351 9357
intro 9358
mp 1120 9359 1970
mp 9299 1970 9360
intro 9361
gen 9362
mp 1122 1970 9363
intro 9364
dne 9365
mp 9298 1970 9366
intro 9367
gen 9368
mp 1125 1970 9369
intro 9370
dne 9371
intro 9372
gen 9373
mp 1130 9297 9374
intro 9375
= 619 1618
imp 9377 89
all 9378
imp 9379 89
+ 1623 127
= 17 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9380 9386
imp 9387 89
imp 9388 89
imp 1615 9389
imp 9390 89
imp 9391 89
imp 232 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 1643 104
imp 9400 9401
all 9402
all 9403
imp 1054 9404
all 9405
imp 7589 1088
imp 9407 89
imp 9408 89
imp 232 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 7600 104
imp 9417 9418
all 9419
all 9420
ind 1054
imp 6824 937
spec 939 17 1970
spec 9423 1 9424
mp 7600 9425 1970
subst 5001 1 51 9426 6228
spec 9423 5 9424
mp 9417 9428 1970
subst 1921 51 1 9427 9429
intro 9430
intro 9431
gen 9432
gen 9433
mp 9421 9422 9434
= 17 7132
imp 9436 89
imp 4402 9437
imp 9438 89
imp 9439 89
all 9440
imp 5783 6969
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 4261 9446
imp 4447 953
imp 9448 89
imp 9449 89
imp 232 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 4382 7004
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9458 9463
all 9464
spec 1025 112 1970
spec 9465 17 9466
spec 9447 5 9467
mp 9400 9468 1970
= 17 5825
imp 9470 89
imp 5783 9471
imp 9472 89
imp 9473 89
all 9474
imp 6166 6350
imp 9476 89
imp 9477 89
imp 232 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 7004
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 4338 9491
spec 7031 112 7032
spec 9492 5 9493
mp 4237 9494 1970
* 17 569
= 9496 1
mp 9470 1970 1970
intro 9498
intro 9499
mp 9472 1970 9500
intro 9501
dne 9502
subst 4825 17 5825 9503 4827
= 9496 7002
imp 5772 1496
imp 9506 89
imp 9507 89
imp 232 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
= 3872 1434
imp 9517 89
all 9518
imp 9519 89
+ 1439 252
= 17 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 9520 9526
imp 9527 89
imp 9528 89
imp 6166 9529
imp 9530 89
imp 9531 89
imp 232 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9486 1921
imp 9540 9541
imp 6610 104
imp 6195 9543
all 9544
spec 9545 5 1970
spec 9542 1 9546
= 112 253
imp 9548 89
imp 9516 9549
mp 9516 1970 1970
intro 9551
intro 9552
mp 9550 1970 9553
intro 9554
dne 9555
mp 9516 9547 9556
mp 5783 1970 1970
intro 9558
intro 9559
mp 9472 1970 9560
intro 9561
dne 9562
mp 5783 9557 9563
refl 253
law 9565
subst 9505 5 1 9564 9566
subst 9497 5825 17 9504 9567
mp 9548 1970 1970
intro 9569
intro 9570
mp 9550 1970 9571
intro 9572
dne 9573
subst 4983 253 17 9568 9574
mp 1534 1970 9575
intro 9576
gen 9577
mp 9475 9495 9578
intro 9579
dne 9580
mp 37 1970 9581
intro 9582
gen 9583
mp 9441 9469 9584
intro 9585
dne 9586
intro 9587
intro 9588
gen 9589
gen 9590
intro 9591
gen 9592
mp 9406 9435 9593
gen 9594
mp 1056 9376 9595
intro 9596
imp 9441 89
= 112 5825
imp 9599 89
imp 5783 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
* 620 17
s 9606
= 7 9607
imp 9608 89
all 9609
imp 9610 89
* 1 9607
+ 9612 5
= 112 9613
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9611 9618
imp 9619 89
imp 9620 89
all 9621
= 252 244
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 242 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
all 9632
spec 393 5 1970
spec 9633 1 9634
spec 391 112 9635
= 127 7002
imp 9637 89
imp 9486 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
spec 9641 1 1970
= 127 225
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 223 9649
imp 9650 89
= 569 244
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 242 9656
imp 9657 89
= 569 1272
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 1271 9663
imp 9664 89
imp 9658 9665
imp 1345 9666
all 9667
all 9668
= 169 1350
imp 9670 89
all 9671
imp 9672 89
+ 1355 17
= 127 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9673 9679
imp 9680 89
imp 9681 89
imp 9669 9682
imp 9683 89
imp 9684 89
imp 9651 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
spec 5781 17 1970
= 217 5621
imp 9692 89
all 9693
imp 9694 89
* 1 5621
+ 9696 51
= 112 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9695 9702
imp 9703 89
* 256 127
s 9705
= 971 9706
imp 9707 89
all 9708
imp 9709 89
* 1 9706
+ 9711 969
= 252 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9710 9717
imp 9718 89
imp 804 9719
imp 968 9720
all 9721
all 9722
imp 9723 9621
imp 9724 89
imp 9725 89
imp 9704 9726
imp 9727 89
spec 9688 5 1970
mp 9704 1970 1970
= 722 1432
imp 9731 89
all 9732
imp 9733 89
= 7 441
imp 9735 89
all 9736
imp 9737 89
* 1 441
+ 9739 5
= 569 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9738 9745
imp 9746 89
* 4528 252
s 9748
= 1267 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 1265
= 569 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
imp 9747 9762
imp 9734 9763
* 256 569
s 9765
= 4270 9766
imp 9767 89
all 9768
imp 9769 89
* 1 9766
+ 9771 4268
= 576 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9770 9777
imp 9778 89
imp 585 9779
imp 4267 9780
all 9781
spec 9782 5 1970
spec 9764 1 9783
= 2299 1480
imp 9785 89
all 9786
imp 9787 89
= 722 747
imp 9789 89
all 9790
imp 9791 89
= 5250 5
imp 9793 89
all 9794
imp 9795 89
imp 9796 5084
imp 9792 9797
spec 5615 569 5617
spec 9798 846 9799
mp 968 9800 1970
spec 102 569 1970
mp 9788 9801 9802
mp 1612 9784 9803
mp 804 9804 1970
intro 9805
intro 9806
gen 9807
gen 9808
mp 9723 1970 9809
mp 9620 9810 1970
intro 9811
mp 9725 9730 9812
intro 9813
mp 9728 9729 9814
intro 9815
mp 9690 9691 9816
intro 9817
mp 5783 1970 9818
* 1616 17
s 9820
= 896 9821
imp 9822 89
all 9823
imp 9824 89
* 1 9821
+ 9826 894
= 112 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 9825 9832
imp 9833 89
= 619 9821
imp 9835 89
all 9836
imp 9837 89
+ 9826 127
= 112 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
* 4210 112
s 9847
= 3872 9848
imp 9849 89
all 9850
imp 9851 89
* 1 9848
+ 9853 252
= 127 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 9852 9859
imp 9860 89
= 7 9848
imp 9862 89
all 9863
imp 9864 89
+ 9853 5
= 127 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9865 9871
imp 9872 89
imp 9873 4983
imp 9861 9874
* 4287 127
s 9876
= 169 9877
imp 9878 89
all 9879
imp 9880 89
* 1 9877
+ 9882 17
= 252 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9881 9888
imp 9889 89
= 7 9877
imp 9891 89
all 9892
imp 9893 89
+ 9882 5
= 252 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 9902 104
imp 9890 9903
all 9904
= 169 441
imp 9906 89
all 9907
imp 9908 89
+ 9739 17
= 569 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9909 9915
imp 9916 89
imp 9747 104
imp 9917 9918
all 9919
all 9920
= 576 519
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 517 9926
imp 9927 89
= 576 674
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 673 9933
imp 9934 89
imp 9935 104
imp 9928 9936
all 9937
all 9938
all 9939
spec 687 17 1970
spec 9940 5 9941
spec 9921 618 9942
spec 9905 112 9943
spec 9875 5825 9944
mp 9846 9945 1970
= 3872 620
imp 9947 89
all 9948
imp 9949 89
= 3698 846
imp 9951 89
all 9952
imp 9953 89
* 846 112
s 9955
= 7 9956
imp 9957 89
all 9958
imp 9959 89
* 1 9956
+ 9961 5
= 127 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9960 9967
imp 9968 89
= 817 9848
imp 9970 89
all 9971
imp 9972 89
+ 9853 815
= 127 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9973 9979
imp 9980 89
imp 9969 9981
imp 9954 9982
imp 1612 9720
all 9984
spec 9985 127 1970
spec 9983 1 9986
spec 92 618 1970
mp 9950 9987 9988
mp 9620 9989 1970
mp 9834 9946 9990
mp 9599 9819 9991
intro 9992
mp 9602 9644 9993
intro 9994
mp 9643 1970 9995
intro 9996
gen 9997
mp 9622 9636 9998
intro 9999
dne 10000
intro 10001
mp 952 1970 1970
intro 10003
intro 10004
mp 954 1970 10005
intro 10006
dne 10007
mp 952 10002 10008
intro 10009
mp 853 1970 1970
intro 10011
intro 10012
mp 954 1970 10013
intro 10014
dne 10015
mp 853 10010 10016
intro 10017
mp 955 1970 1970
intro 10019
intro 10020
mp 957 1970 10021
intro 10022
dne 10023
mp 955 10018 10024
intro 10025
mp 232 1970 1970
intro 10027
intro 10028
mp 957 1970 10029
intro 10030
dne 10031
mp 232 10026 10032
intro 10033
mp 958 10034 1970
mp 9605 1970 10035
intro 10036
gen 10037
mp 960 1970 10038
intro 10039
dne 10040
mp 9598 1970 10041
intro 10042
gen 10043
mp 963 1970 10044
intro 10045
dne 10046
intro 10047
gen 10048
gen 10049
gen 10050
mp 1026 9597 10051
intro 10052
= 5 51
= 17 51
= 619 5621
imp 10056 89
all 10057
imp 10058 89
+ 9696 127
= 112 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10059 10065
imp 10066 89
= 7 5621
imp 10068 89
all 10069
imp 10070 89
+ 9696 5
= 112 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
imp 10079 7988
imp 10067 10080
= 169 5632
imp 10082 89
all 10083
imp 10084 89
* 1 5632
+ 10086 17
= 127 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10085 10092
imp 10093 89
= 7 5632
imp 10095 89
all 10096
imp 10097 89
+ 10086 5
= 127 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10098 10104
imp 10105 89
imp 10106 104
imp 10094 10107
all 10108
= 569 519
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 517 10114
imp 10115 89
= 569 674
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 673 10121
imp 10122 89
imp 10123 104
imp 10116 10124
all 10125
all 10126
all 10127
spec 687 5 1970
spec 10128 1 10129
spec 685 0 10130
spec 10109 17 10131
spec 10081 51 10132
mp 924 10133 1970
mp 232 10134 1970
intro 10135
mp 924 1970 1970
intro 10137
intro 10138
mp 926 1970 10139
intro 10140
dne 10141
mp 924 10136 10142
intro 10143
mp 912 1970 1970
intro 10145
intro 10146
mp 926 1970 10147
intro 10148
dne 10149
mp 912 10144 10150
intro 10151
mp 927 1970 1970
intro 10153
intro 10154
mp 929 1970 10155
intro 10156
dne 10157
mp 927 10152 10158
intro 10159
mp 929 1970 10029
intro 10161
dne 10162
mp 232 10160 10163
intro 10164
mp 930 10165 1970
mp 10055 1970 10166
intro 10167
gen 10168
mp 932 1970 10169
intro 10170
dne 10171
mp 10054 1970 10172
intro 10173
gen 10174
mp 935 1970 10175
intro 10176
dne 10177
intro 10178
gen 10179
gen 10180
mp 940 10053 10181
intro 10182
imp 964 89
all 10184
imp 10185 89
imp 891 10186
all 10187
imp 936 89
all 10189
imp 10190 89
ind 891
spec 10189 51 1970
mp 287 10193 4969
intro 10194
mp 10191 10192 10195
imp 1643 89
all 10197
imp 10198 89
spec 10197 7905 1970
s 5601
+ 10201 1
= 10202 1618
imp 10203 89
all 10204
imp 10205 89
+ 1623 5601
= 17 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10206 10212
imp 10213 89
imp 10214 89
imp 1615 10215
imp 10216 89
imp 10217 89
imp 232 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 1014 10226
= 4405 859
imp 10228 89
all 10229
imp 10230 89
+ 864 4403
= 17 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10231 10237
imp 10238 89
imp 10239 89
imp 6758 10240
imp 10241 89
imp 10242 89
imp 232 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 1294 10251
all 10252
spec 887 17 1970
spec 10253 5 10254
spec 10227 1 10255
mp 845 10256 1970
mp 884 10200 10257
intro 10258
mp 10199 1970 10259
intro 10260
gen 10261
mp 890 1970 10262
intro 10263
dne 10264
intro 10265
gen 10266
mp 10188 10196 10267
gen 10268
mp 893 10183 10269
intro 10270
* 252 576
s 10272
+ 10273 1
= 10274 4212
imp 10275 89
all 10276
imp 10277 89
+ 4217 10272
= 17 10279
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 10278 10284
imp 10285 89
imp 10286 89
imp 4209 10287
imp 10288 89
imp 10289 89
imp 232 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
= 7 438
imp 10299 89
all 10300
imp 10301 89
* 1 438
+ 10303 5
= 569 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10302 10309
imp 10310 89
imp 10311 251
imp 4206 10312
all 10313
all 10314
imp 10315 89
imp 10286 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 585 251
imp 4267 10324
all 10325
all 10326
imp 10327 89
imp 4326 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
= 780 749
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 746 10341
imp 10342 89
imp 10343 251
imp 740 10344
all 10345
all 10346
imp 10347 89
imp 736 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
all 10356
all 10357
spec 772 5 1970
spec 10358 1 10359
spec 770 356 10360
spec 10336 7737 10361
* 569 747
s 10363
+ 10364 1
= 10365 4289
imp 10366 89
all 10367
imp 10368 89
+ 4294 10363
= 17 10370
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 10369 10375
imp 10376 89
imp 10377 89
imp 4286 10378
imp 10379 89
imp 10380 89
imp 232 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
* 576 780
s 10390
+ 10391 1
= 10392 1675
imp 10393 89
all 10394
imp 10395 89
+ 1680 10390
= 17 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10396 10402
imp 10403 89
imp 10404 89
imp 5907 10405
imp 10406 89
imp 10407 89
imp 232 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
= 112 225
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 223 10421
imp 10422 89
= 252 4275
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 4274 10428
imp 10429 89
imp 9629 10430
imp 4267 10431
all 10432
all 10433
= 112 10370
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10369 10439
imp 10440 89
imp 10441 89
imp 10434 10442
imp 10443 89
imp 10444 89
imp 10423 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
spec 10414 5 1970
spec 10448 1 1970
= 217 5632
imp 10453 89
all 10454
imp 10455 89
+ 10086 51
= 127 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10456 10462
imp 10463 89
= 289 846
imp 10465 89
all 10466
imp 10467 89
= 289 1480
imp 10469 89
all 10470
imp 10471 89
= 7 5706
imp 10473 89
all 10474
imp 10475 89
* 1 5706
+ 10477 5
= 252 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10476 10483
imp 10484 89
imp 10485 10079
imp 10472 10486
spec 10314 0 1970
spec 10487 51 10488
spec 293 252 1970
mp 10468 10489 10490
mp 10464 10491 1970
mp 232 1970 10492
= 5 576
imp 10494 89
* 256 252
s 10496
= 1267 10497
imp 10498 89
all 10499
imp 10500 89
* 1 10497
+ 10502 1265
= 569 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10501 10508
imp 10509 89
+ 256 1
= 10511 1432
imp 10512 89
all 10513
imp 10514 89
+ 4528 1
= 10516 3114
imp 10517 89
all 10518
imp 10519 89
* 4528 569
s 10521
= 7 10522
imp 10523 89
all 10524
imp 10525 89
* 1 10522
+ 10527 5
= 576 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10526 10533
imp 10534 89
* 4528 127
s 10536
= 7 10537
imp 10538 89
all 10539
imp 10540 89
* 1 10537
+ 10542 5
= 252 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10541 10548
imp 10549 89
imp 10535 10550
imp 10520 10551
* 1 747
imp 756 10311
imp 1669 10554
all 10555
spec 10556 6 1970
spec 10552 10553 10557
= 10516 6
imp 10559 89
all 10560
imp 10561 89
imp 5084 10562
spec 175 6 1970
spec 10563 576 10564
mp 1345 10565 1970
mp 10515 10558 10566
= 722 780
imp 10568 89
all 10569
imp 10570 89
* 356 569
s 10572
= 7 10573
imp 10574 89
all 10575
imp 10576 89
* 1 10573
+ 10578 5
= 576 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10577 10584
imp 10585 89
= 4270 10522
imp 10587 89
all 10588
imp 10589 89
+ 10527 4268
= 576 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10590 10596
imp 10597 89
imp 10586 10598
imp 10571 10599
* 256 576
s 10601
= 4344 10602
imp 10603 89
all 10604
imp 10605 89
* 1 10602
+ 10607 4342
= 747 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10606 10613
imp 10614 89
imp 756 10615
imp 1428 10616
all 10617
spec 10618 5 1970
spec 10600 1 10619
mp 1345 10620 1970
all 10556
imp 3153 790
all 10623
all 10624
= 722 3114
imp 10626 89
all 10627
imp 10628 89
imp 681 10586
imp 10629 10630
imp 10625 10631
* 168 780
s 10633
= 7 10634
imp 10635 89
all 10636
imp 10637 89
* 1 10634
+ 10639 5
= 1424 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10638 10645
imp 10646 89
imp 10647 756
imp 1800 10648
all 10649
all 10650
imp 10311 756
imp 1669 10652
imp 10651 10653
all 10654
* 168 1424
s 10656
= 7 10657
imp 10658 89
all 10659
imp 10660 89
* 1 10657
+ 10662 5
= 2095 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10661 10668
imp 10669 89
imp 10670 789
imp 568 10671
all 10672
all 10673
imp 585 789
imp 797 10675
imp 10674 10676
all 10677
all 10678
* 168 2095
s 10680
= 7 10681
imp 10682 89
all 10683
imp 10684 89
* 1 10681
+ 10686 5
= 1748 10687
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 10685 10692
imp 10693 89
= 1424 578
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 575 10699
imp 10700 89
imp 10694 10701
imp 568 10702
all 10703
all 10704
= 747 700
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 698 10710
imp 10711 89
imp 10712 10647
imp 797 10713
imp 10705 10714
all 10715
all 10716
all 10717
* 168 1748
s 10719
= 7 10720
imp 10721 89
all 10722
imp 10723 89
* 1 10720
+ 10725 5
= 2087 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10724 10731
imp 10732 89
imp 10733 585
imp 568 10734
all 10735
all 10736
imp 804 10670
imp 797 10738
imp 10737 10739
all 10740
all 10741
all 10742
all 10743
= 2203 782
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 779 10749
imp 10750 89
imp 10751 585
imp 568 10752
all 10753
all 10754
= 1748 578
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 575 10760
imp 10761 89
imp 804 10762
imp 797 10763
imp 10755 10764
all 10765
all 10766
all 10767
all 10768
all 10769
spec 813 252 1970
spec 10770 127 10771
spec 10744 112 10772
spec 10718 17 10773
spec 10679 1480 10774
spec 10655 5 10775
spec 10632 1 10776
mp 10622 10777 1970
mp 4206 10778 1970
mp 251 10779 1970
mp 10311 10621 10780
mp 10510 10567 10781
intro 10782
= 25 747
imp 10784 89
all 10785
imp 10786 89
imp 5085 5084
imp 121 10788
spec 210 5 1970
spec 10789 576 10790
= 722 6
imp 10792 89
all 10793
imp 10794 89
imp 10795 121
spec 325 5 1970
spec 10796 576 10797
mp 4206 10798 1970
mp 10787 10791 10799
mp 10495 10800 1970
mp 1345 10783 10801
mp 1279 1970 10802
intro 10803
* 17 1424
s 10805
+ 10806 1
s 6
* 10808 127
s 10809
= 10807 10810
imp 10811 89
all 10812
imp 10813 89
* 1 10810
+ 10815 10805
= 252 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10814 10821
imp 10822 89
subst 3106 5 576 1970 3242
* 3157 127
s 10825
= 4270 10826
imp 10827 89
all 10828
imp 10829 89
* 1 10826
+ 10831 4268
= 252 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10830 10837
imp 10838 89
* 1432 112
s 10840
= 7 10841
imp 10842 89
all 10843
imp 10844 89
* 1 10841
+ 10846 5
= 127 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10845 10852
imp 10853 89
= 3723 10841
imp 10855 89
all 10856
imp 10857 89
+ 10846 576
= 127 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10858 10864
imp 10865 89
* 3114 127
s 10867
= 5490 10868
imp 10869 89
all 10870
imp 10871 89
* 1 10868
+ 10873 747
= 252 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10872 10879
imp 10880 89
= 7 10868
imp 10882 89
all 10883
imp 10884 89
+ 10873 5
= 252 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
imp 10885 10891
imp 10892 89
imp 10893 3511
imp 10881 10894
* 1665 252
s 10896
= 169 10897
imp 10898 89
all 10899
imp 10900 89
* 1 10897
+ 10902 17
= 569 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10901 10908
imp 10909 89
= 7 10897
imp 10911 89
all 10912
imp 10913 89
+ 10902 5
= 569 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10914 10920
imp 10921 89
imp 10922 104
imp 10910 10923
all 10924
= 169 10573
imp 10926 89
all 10927
imp 10928 89
+ 10578 17
= 576 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
imp 10586 104
imp 10937 10938
all 10939
all 10940
= 747 519
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 517 10946
imp 10947 89
= 747 674
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 673 10953
imp 10954 89
imp 10955 104
imp 10948 10956
all 10957
all 10958
all 10959
spec 687 112 1970
spec 10960 17 10961
spec 10941 576 10962
spec 10925 569 10963
spec 10895 1 10964
* 1432 252
s 10966
= 3723 10967
imp 10968 89
all 10969
imp 10970 89
* 1 10967
+ 10972 576
= 569 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10971 10978
imp 10979 89
= 5490 1432
imp 10981 89
all 10982
imp 10983 89
= 5495 3114
imp 10985 89
all 10986
imp 10987 89
* 3114 569
s 10989
= 7 10990
imp 10991 89
all 10992
imp 10993 89
* 1 10990
+ 10995 5
= 576 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10994 11001
imp 11002 89
imp 11003 10893
imp 10988 11004
spec 10556 576 1970
spec 11005 569 11006
spec 92 1480 1970
mp 10984 11007 11008
mp 10980 11009 1970
mp 10866 10965 11010
= 169 482
imp 11012 89
all 11013
imp 11014 89
* 1 482
+ 11016 17
= 252 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11015 11022
imp 11023 89
subst 11024 5 576 1970 1970
mp 10854 11011 11025
subst 10839 569 1 11026 1970
subst 10823 576 5 10824 11027
mp 1279 1970 11028
intro 11029
mp 10495 10804 11030
intro 11031
dne 11032
intro 11033
intro 11034
gen 11035
gen 11036
mp 4209 1970 11037
mp 10286 11038 1970
intro 11039
mp 10289 10493 11040
intro 11041
mp 10292 10452 11042
intro 11043
mp 10450 10451 11044
intro 11045
intro 11046
mp 10315 1970 1970
intro 11048
intro 11049
mp 10317 1970 11050
intro 11051
dne 11052
mp 10315 11047 11053
intro 11054
mp 10286 1970 1970
intro 11056
intro 11057
mp 10317 1970 11058
intro 11059
dne 11060
mp 10286 11055 11061
intro 11062
mp 10318 11063 1970
mp 10416 1970 11064
intro 11065
gen 11066
mp 10320 1970 11067
intro 11068
dne 11069
mp 10389 1970 11070
intro 11071
gen 11072
mp 10323 10362 11073
intro 11074
dne 11075
intro 11076
mp 736 1970 1970
intro 11078
intro 11079
mp 835 1970 11080
intro 11081
dne 11082
mp 736 11077 11083
intro 11084
mp 833 1970 1970
intro 11086
intro 11087
mp 835 1970 11088
intro 11089
dne 11090
mp 833 11085 11091
intro 11092
mp 836 1970 1970
intro 11094
intro 11095
mp 838 1970 11096
intro 11097
dne 11098
mp 836 11093 11099
intro 11100
mp 838 1970 10029
intro 11102
dne 11103
mp 232 11101 11104
intro 11105
mp 839 11106 1970
mp 10298 1970 11107
intro 11108
gen 11109
mp 841 1970 11110
intro 11111
dne 11112
mp 4202 1970 11113
intro 11114
gen 11115
mp 844 1970 11116
intro 11117
dne 11118
intro 11119
gen 11120
gen 11121
gen 11122
mp 888 10271 11123
intro 11124
* 356 576
s 11126
= 7 11127
imp 11128 89
all 11129
imp 11130 89
* 1 11127
+ 11132 5
= 747 11133
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 11131 11138
imp 11139 89
imp 11140 89
all 11141
imp 789 89
all 11143
imp 11144 89
= 1424 244
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 242 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
all 11155
spec 393 569 1970
spec 11156 252 11157
spec 11145 5 11158
= 169 11127
imp 11160 89
all 11161
imp 11162 89
+ 11132 17
= 747 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
* 618 747
s 11172
= 7 11173
imp 11174 89
all 11175
imp 11176 89
* 1 11173
+ 11178 5
= 780 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11177 11184
imp 11185 89
* 618 569
s 11187
= 169 11188
imp 11189 89
all 11190
imp 11191 89
* 1 11188
+ 11193 17
= 576 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11192 11199
imp 11200 89
= 7 11188
imp 11202 89
all 11203
imp 11204 89
+ 11193 5
= 576 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11205 11211
imp 11212 89
imp 11213 104
imp 11201 11214
* 620 576
s 11216
= 169 11217
imp 11218 89
all 11219
imp 11220 89
* 1 11217
+ 11222 17
= 747 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 11221 11228
imp 11229 89
= 7 11217
imp 11231 89
all 11232
imp 11233 89
+ 11222 5
= 747 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11234 11240
imp 11241 89
imp 11242 104
imp 11230 11243
all 11244
* 356 747
s 11246
= 169 11247
imp 11248 89
all 11249
imp 11250 89
* 1 11247
+ 11252 17
= 780 11253
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 11251 11258
imp 11259 89
= 7 11247
imp 11261 89
all 11262
imp 11263 89
+ 11252 5
= 780 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11264 11270
imp 11271 89
imp 11272 104
imp 11260 11273
all 11274
all 11275
= 1424 519
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 517 11281
imp 11282 89
= 1424 674
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 673 11288
imp 11289 89
imp 11290 104
imp 11283 11291
all 11292
all 11293
all 11294
spec 687 252 1970
spec 11295 127 11296
spec 11276 17 11297
spec 11245 1 11298
spec 11215 5 11299
imp 11186 11213
imp 5007 11301
imp 740 10648
all 11303
spec 11304 17 1970
spec 11302 1 11305
mp 4991 11306 1970
mp 11140 11307 1970
mp 9747 11300 11308
mp 9917 11309 1970
subst 11186 1 5 11310 1970
mp 11171 1970 11311
intro 11312
gen 11313
mp 11142 11159 11314
intro 11315
dne 11316
intro 11317
intro 11318
intro 11319
gen 11320
gen 11321
gen 11322
gen 11323
gen 11324
gen 11325
gen 11326
mp 814 11125 11327
intro 11328
imp 421 341
imp 302 11330
all 11331
+ 252 17
+ 11333 1
= 11334 5
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11332 11339
imp 11340 89
imp 11341 89
imp 302 11342
imp 11343 89
imp 11344 89
all 11345
+ 569 112
+ 11347 1
= 11348 5
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 344 11353
imp 11354 89
imp 11355 89
imp 302 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
spec 354 113 1970
spec 11361 5 11362
imp 789 251
imp 968 11364
all 11365
all 11366
imp 11367 89
imp 1038 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 756 707
imp 740 11377
all 11378
all 11379
imp 11380 89
all 11381
imp 4982 341
imp 302 11383
all 11384
imp 789 707
imp 968 11386
all 11387
all 11388
imp 11389 89
all 11390
imp 11391 89
imp 3042 11392
imp 11385 11393
imp 302 11394
= 2299 5
imp 11396 89
all 11397
imp 11398 89
imp 10647 707
imp 568 11400
all 11401
all 11402
imp 11403 89
all 11404
imp 11405 89
imp 11399 11406
imp 344 11407
imp 302 11408
all 11409
= 2095 578
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 575 11415
imp 11416 89
imp 11417 707
imp 568 11418
all 11419
all 11420
imp 11421 89
all 11422
imp 11423 89
imp 9796 11424
imp 344 11425
imp 302 11426
all 11427
all 11428
spec 720 127 1970
spec 11429 112 11430
spec 11410 17 11431
spec 11395 1 11432
mp 302 11433 1970
mp 11332 11434 1970
= 1892 11333
imp 11436 89
all 11437
imp 11438 89
= 2186 11347
imp 11440 89
all 11441
imp 11442 89
imp 11352 3042
imp 11443 11444
= 2299 17
imp 11446 89
all 11447
imp 11448 89
imp 108 11399
imp 11449 11450
all 11451
spec 125 127 1970
spec 11452 7254 11453
spec 11445 1 11454
= 7254 7254
spec 11437 5 1970
refl 7254
law 11458
mp 11456 11457 11459
intro 11460
mp 11439 11455 11461
mp 11338 11462 1970
mp 2998 11435 11463
imp 10647 251
imp 1345 11465
all 11466
all 11467
imp 11468 89
imp 3884 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
s 7672
= 619 11478
imp 11479 89
all 11480
imp 11481 89
* 1 11478
+ 11483 127
= 5 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11482 11489
imp 11490 89
= 127 10304
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 10302 11496
imp 11497 89
= 112 10304
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 10302 11503
imp 11504 89
imp 11498 11505
imp 968 11506
all 11507
all 11508
imp 11509 89
imp 11491 11510
imp 11511 89
imp 11512 89
all 11513
imp 4982 473
imp 302 11515
all 11516
imp 5179 554
imp 302 11518
all 11519
* 846 127
s 11521
= 169 11522
imp 11523 89
all 11524
imp 11525 89
* 1 11522
+ 11527 17
= 5 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11526 11533
imp 11534 89
= 252 578
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 575 11540
imp 11541 89
imp 11542 592
imp 1345 11543
all 11544
all 11545
imp 11546 89
imp 11535 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 337 11552
imp 11520 11553
imp 550 11554
imp 337 425
imp 302 11556
all 11557
= 5 9910
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 9909 11563
imp 11564 89
= 569 749
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 746 11570
imp 11571 89
= 112 749
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 746 11577
imp 11578 89
imp 11572 11579
imp 568 11580
all 11581
all 11582
imp 11583 89
imp 11565 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 421 11589
imp 11558 11590
imp 417 11591
all 11592
spec 608 1 1970
spec 607 5 11594
spec 11593 112 11595
spec 11555 17 11596
mp 298 11597 1970
mp 11517 11598 1970
= 11348 17
imp 11600 89
all 11601
imp 11602 89
= 113 11347
imp 11604 89
all 11605
imp 11606 89
+ 576 127
= 128 11608
imp 11609 89
all 11610
imp 11611 89
+ 11608 1
= 11613 5
imp 11614 89
all 11615
imp 11616 89
imp 11617 692
imp 11612 11618
spec 7523 11333 7524
spec 11619 5 11620
+ 17 252
= 11622 11333
spec 11605 252 1970
spec 3514 252 3515
mp 11623 11624 11625
intro 11626
mp 11607 11621 11627
mp 11603 11628 1970
mp 117 11599 11629
imp 10670 251
imp 1476 11631
all 11632
all 11633
imp 11634 89
imp 5211 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
spec 11641 1 1970
imp 789 11505
imp 968 11645
all 11646
all 11647
imp 11648 89
imp 11491 11649
imp 11650 89
spec 11472 17 1970
mp 11491 1970 1970
= 252 10579
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 10577 11658
imp 11659 89
= 127 10579
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 10577 11665
imp 11666 89
imp 11660 11667
imp 9792 11668
= 252 749
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 746 11674
imp 11675 89
imp 11572 11676
imp 1476 11677
all 11678
spec 11679 5 1970
spec 11669 1 11680
mp 968 11681 1970
* 356 780
s 11683
= 7 11684
imp 11685 89
all 11686
imp 11687 89
* 1 11684
+ 11689 5
= 1424 11690
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11688 11695
imp 11696 89
imp 11697 11660
imp 9792 11698
imp 10670 11572
imp 1476 11700
all 11701
spec 11702 5 1970
spec 11699 1 11703
mp 968 11704 1970
mp 789 11705 1970
mp 11498 11682 11706
intro 11707
intro 11708
gen 11709
gen 11710
mp 11648 11653 11711
intro 11712
mp 11651 11652 11713
intro 11714
mp 11474 11644 11715
intro 11716
intro 11717
mp 11509 1970 1970
intro 11719
intro 11720
mp 11511 1970 11721
intro 11722
dne 11723
mp 11509 11718 11724
intro 11725
intro 11653
intro 11727
mp 11511 1970 11728
intro 11729
dne 11730
mp 11491 11726 11731
intro 11732
mp 11512 11733 1970
mp 11643 1970 11734
intro 11735
gen 11736
mp 11514 11630 11737
intro 11738
dne 11739
mp 11477 1970 11740
intro 11741
gen 11742
mp 11382 11464 11743
intro 11744
dne 11745
intro 11746
mp 11338 1970 1970
intro 11748
intro 11749
mp 11340 1970 11750
intro 11751
dne 11752
mp 11338 11747 11753
intro 11754
mp 11332 1970 1970
intro 11756
intro 11757
mp 11340 1970 11758
intro 11759
dne 11760
mp 11332 11755 11761
intro 11762
mp 11341 1970 1970
intro 11764
intro 11765
mp 11343 1970 11766
intro 11767
dne 11768
mp 11341 11763 11769
intro 11770
mp 302 1970 1970
intro 11772
intro 11773
mp 11343 1970 11774
intro 11775
dne 11776
mp 302 11771 11777
intro 11778
mp 11344 11779 1970
mp 11376 1970 11780
intro 11781
gen 11782
mp 11346 11363 11783
intro 11784
dne 11785
gen 11786
gen 11787
gen 11788
gen 11789
mp 773 11329 11790
intro 11791
= 169 127
imp 11793 89
all 11794
imp 11795 89
imp 756 11505
imp 11796 11797
all 11798
all 11799
imp 11800 89
all 11801
imp 11802 89
imp 337 11803
all 11804
spec 11804 5 1970
mp 5726 11806 5817
intro 11807
= 169 618
imp 11809 89
all 11810
imp 11811 89
imp 11812 11797
all 11813
all 11814
imp 11815 89
all 11816
imp 11817 89
imp 480 11818
imp 11804 11819
all 11820
= 2 17
imp 11822 89
all 11823
imp 11824 89
imp 236 708
all 11826
all 11827
imp 11828 89
all 11829
imp 11830 89
imp 11825 11831
ind 11804
= 0 244
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 242 11838
imp 11839 89
imp 10311 11840
imp 236 11841
all 11842
all 11843
spec 11829 0 1970
= 169 17
imp 11846 89
all 11847
imp 11848 89
spec 181 5 1970
= 722 0
imp 11851 89
all 11852
imp 11853 89
imp 97 5084
imp 11854 11855
spec 5615 0 5617
spec 11856 5 11857
mp 236 11858 1970
spec 97 5 1970
mp 11825 11859 11860
mp 11849 11850 11861
intro 11862
dne 11863
intro 11864
intro 11865
gen 11866
gen 11867
mp 11844 11845 11868
intro 11869
intro 11870
mp 11832 11833 11871
mp 337 1970 1970
imp 789 592
imp 4524 11874
all 11875
all 11876
imp 11877 89
all 11878
imp 11879 89
imp 10586 89
all 11881
imp 756 89
all 11883
imp 11884 89
= 780 244
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 242 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
all 11895
spec 393 252 1970
spec 11896 127 11897
spec 11885 5 11898
imp 10647 11579
imp 850 11900
all 11901
all 11902
imp 11903 89
all 11904
imp 11905 89
* 618 252
s 11907
= 169 11908
imp 11909 89
all 11910
imp 11911 89
* 1 11908
+ 11913 17
= 5 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11912 11919
imp 11920 89
imp 11676 11579
imp 740 11922
all 11923
all 11924
imp 11925 89
imp 11921 11926
imp 11927 89
imp 11928 89
all 11929
= 59 569
imp 11931 89
all 11932
imp 11933 89
imp 4982 11934
imp 302 11935
all 11936
* 620 569
s 11938
= 169 11939
imp 11940 89
all 11941
imp 11942 89
* 1 11939
+ 11944 17
= 5 11945
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11943 11950
imp 11951 89
= 569 782
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 779 11957
imp 11958 89
= 112 782
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 779 11964
imp 11965 89
imp 11959 11966
imp 968 11967
all 11968
all 11969
imp 11970 89
imp 11952 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 4982 11976
imp 11937 11977
imp 1401 11978
= 59 576
imp 11980 89
all 11981
imp 11982 89
imp 337 11983
imp 302 11984
all 11985
= 5 11164
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11163 11991
imp 11992 89
= 576 10640
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 10638 11998
imp 11999 89
= 112 10640
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 10638 12005
imp 12006 89
imp 12000 12007
imp 568 12008
all 12009
all 12010
imp 12011 89
imp 11993 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 5179 12017
imp 11986 12018
imp 2184 12019
all 12020
= 747 578
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
imp 575 12026
imp 12027 89
imp 12028 592
imp 568 12029
all 12030
all 12031
imp 12032 89
imp 564 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 337 12038
imp 557 12039
imp 550 12040
all 12041
all 12042
spec 608 5 1970
spec 12043 112 12044
spec 12021 17 12045
spec 11979 1 12046
mp 417 12047 1970
= 8 576
imp 12049 89
all 12050
imp 12051 89
imp 12052 11934
imp 302 12053
spec 12054 1 1970
mp 302 12055 1970
= 128 569
imp 12057 89
all 12058
imp 12059 89
= 25 252
imp 12061 89
all 12062
imp 12063 89
imp 2998 108
imp 12064 12065
spec 124 112 2046
spec 12066 252 12067
mp 421 12068 1970
mp 12060 12069 1970
mp 5179 12056 12070
intro 12071
intro 12072
gen 12073
mp 428 12048 12074
= 2299 127
imp 12076 89
all 12077
imp 12078 89
imp 9796 108
imp 10787 12080
spec 124 569 2046
spec 12081 112 12082
* 618 576
s 12084
= 7 12085
imp 12086 89
all 12087
imp 12088 89
* 1 12085
+ 12090 5
= 747 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 12089 12096
imp 12097 89
= 8 747
imp 12099 89
all 12100
imp 12101 89
imp 12098 12102
= 8 780
imp 12104 89
all 12105
imp 12106 89
imp 789 12107
all 12108
= 8 1424
imp 12110 89
all 12111
imp 12112 89
imp 11152 12113
all 12114
all 12115
spec 613 569 1970
spec 12116 252 12117
spec 12109 17 12118
spec 12103 1 12119
mp 10586 12120 1970
mp 12052 12083 12121
mp 12079 12122 1970
mp 421 12075 12123
imp 10670 11966
imp 1612 12125
all 12126
all 12127
imp 12128 89
all 12129
imp 12130 89
spec 12129 1 1970
= 5 252
imp 12133 89
= 722 576
imp 12135 89
all 12136
imp 12137 89
= 569 11265
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 11264 12143
imp 12144 89
= 127 11265
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 11264 12150
imp 12151 89
imp 12145 12152
imp 12138 12153
= 252 10640
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 10638 12159
imp 12160 89
imp 12000 12161
imp 1345 12162
all 12163
spec 12164 5 1970
spec 12154 1 12165
mp 740 12166 1970
* 356 1424
s 12168
= 7 12169
imp 12170 89
all 12171
imp 12172 89
* 1 12169
+ 12174 5
= 2095 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 12173 12180
imp 12181 89
imp 12182 12145
imp 12138 12183
imp 10694 12000
imp 1345 12185
all 12186
spec 12187 5 1970
spec 12184 1 12188
mp 740 12189 1970
mp 10647 12190 1970
mp 11676 12167 12191
intro 12192
= 25 569
imp 12194 89
all 12195
imp 12196 89
spec 10789 252 10790
spec 10796 252 10797
mp 850 12199 1970
mp 12197 12198 12200
mp 12134 12201 1970
mp 740 12193 12202
mp 11579 1970 12203
intro 12204
* 6 747
s 12206
= 169 12207
imp 12208 89
all 12209
imp 12210 89
* 1 12207
+ 12212 17
= 127 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 12211 12218
imp 12219 89
subst 3106 5 252 1970 3242
* 846 780
s 12222
= 7 12223
imp 12224 89
all 12225
imp 12226 89
* 1 12223
+ 12228 5
= 1424 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12227 12234
imp 12235 89
* 1480 747
s 12237
= 7 12238
imp 12239 89
all 12240
imp 12241 89
* 1 12238
+ 12243 5
= 127 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12242 12249
imp 12250 89
= 619 12223
imp 12252 89
all 12253
imp 12254 89
+ 12228 127
= 1424 12256
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
imp 12255 12261
imp 12262 89
* 1480 1424
s 12264
= 3872 12265
imp 12266 89
all 12267
imp 12268 89
* 1 12265
+ 12270 252
= 2095 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12269 12276
imp 12277 89
= 7 12265
imp 12279 89
all 12280
imp 12281 89
+ 12270 5
= 2095 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 12282 12288
imp 12289 89
imp 12290 4983
imp 12278 12291
* 1432 2095
s 12293
= 169 12294
imp 12295 89
all 12296
imp 12297 89
* 1 12294
+ 12299 17
= 1748 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12298 12305
imp 12306 89
= 7 12294
imp 12308 89
all 12309
imp 12310 89
+ 12299 5
= 1748 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 12311 12317
imp 12318 89
imp 12319 104
imp 12307 12320
all 12321
* 356 1748
s 12323
= 169 12324
imp 12325 89
all 12326
imp 12327 89
* 1 12324
+ 12329 17
= 2087 12330
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 12328 12335
imp 12336 89
= 7 12324
imp 12338 89
all 12339
imp 12340 89
+ 12329 5
= 2087 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 12341 12347
imp 12348 89
imp 12349 104
imp 12337 12350
all 12351
all 12352
= 2203 519
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 517 12358
imp 12359 89
= 2203 674
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 673 12365
imp 12366 89
imp 12367 104
imp 12360 12368
all 12369
all 12370
all 12371
spec 687 780 1970
spec 12372 747 12373
spec 12353 252 12374
spec 12322 112 12375
spec 12292 1 12376
mp 12263 12377 1970
mp 12236 12378 1970
subst 12251 112 1 12379 1970
intro 12380
* 6 1424
s 12382
= 169 12383
imp 12384 89
all 12385
imp 12386 89
* 1 12383
+ 12388 17
= 2095 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12387 12394
imp 12395 89
subst 5180 252 5 12221 5182
subst 12396 5 252 12397 1970
mp 12236 12381 12398
subst 12220 252 5 12221 12399
mp 11579 1970 12400
intro 12401
mp 12134 12205 12402
intro 12403
dne 12404
intro 12405
intro 12406
gen 12407
gen 12408
mp 11903 12132 12409
intro 12410
intro 12411
mp 11925 1970 1970
intro 12413
intro 12414
mp 11927 1970 12415
intro 12416
dne 12417
mp 11925 12412 12418
intro 12419
mp 11921 1970 1970
intro 12421
intro 12422
mp 11927 1970 12423
intro 12424
dne 12425
mp 11921 12420 12426
intro 12427
mp 11928 12428 1970
mp 12131 1970 12429
intro 12430
gen 12431
mp 11930 12124 12432
intro 12433
dne 12434
mp 11906 1970 12435
intro 12436
gen 12437
mp 11882 11899 12438
intro 12439
dne 12440
mp 11880 1970 12441
intro 12442
gen 12443
mp 11802 11873 12444
intro 12445
dne 12446
intro 12447
= 25 168
imp 12449 89
all 12450
imp 12451 89
imp 186 108
imp 12452 12453
spec 124 193 2046
spec 12454 17 12455
spec 102 1 1970
mp 102 12456 12457
mp 480 12458 1970
mp 337 12448 12459
intro 12460
intro 12461
gen 12462
mp 11821 11872 12463
mp 11805 11808 12464
intro 12465
intro 12466
intro 12467
gen 12468
gen 12469
gen 12470
gen 12471
mp 721 11792 12472
intro 12473
+ 527 5
= 12475 252
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 673 12480
imp 12481 89
+ 527 17
= 12483 252
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
imp 517 12488
imp 12489 89
= 722 11908
imp 12491 89
all 12492
imp 12493 89
* 11908 1
+ 12495 112
= 12496 569
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
imp 12494 12501
imp 12502 89
= 7 11908
imp 12504 89
all 12505
imp 12506 89
+ 12495 5
= 12508 569
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
imp 12507 12513
imp 12514 89
imp 12515 1921
imp 12503 12516
* 11939 1
+ 12518 17
= 12519 576
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 11943 12524
imp 12525 89
= 7 11939
imp 12527 89
all 12528
imp 12529 89
+ 12518 5
= 12531 576
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 12530 12536
imp 12537 89
imp 12538 104
imp 12526 12539
all 12540
= 644 747
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 643 12546
imp 12547 89
= 362 747
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 360 12553
imp 12554 89
imp 12555 104
imp 12548 12556
all 12557
all 12558
spec 663 127 1970
spec 12559 237 12560
spec 12541 5 12561
spec 12517 1 12562
+ 11913 5
= 569 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12507 12569
imp 12570 89
imp 12571 12515
* 571 1
+ 12573 5
= 12574 576
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 575 12579
imp 12580 89
imp 585 12581
all 12582
= 747 244
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 242 12588
imp 12589 89
= 376 747
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 242 12595
imp 12596 89
imp 12590 12597
all 12598
all 12599
spec 668 127 1970
spec 12600 112 12601
spec 12583 17 12602
spec 12572 5 12603
mp 526 12604 1970
mp 12490 12563 12605
spec 12572 1 12603
mp 681 12607 1970
mp 12482 12606 12608
intro 12609
intro 12610
gen 12611
gen 12612
gen 12613
gen 12614
gen 12615
mp 688 12474 12616
intro 12617
mp 242 1970 1970
intro 12619
intro 12620
mp 250 1970 12621
intro 12622
dne 12623
mp 242 1970 12624
mp 248 1970 1970
intro 12626
intro 12627
mp 250 1970 12628
intro 12629
dne 12630
spec 12485 1 1970
* 485 5
+ 12633 17
= 12634 1
subst 3493 127 244 1970 3568
= 12634 42
= 527 518
spec 66 238 1970
spec 12638 1 12639
refl 376
law 12641
subst 12637 375 243 12640 12642
subst 12635 244 127 12636 12643
mp 377 12632 12644
intro 12645
mp 12487 1970 12646
intro 12647
gen 12648
mp 247 12631 12649
intro 12650
dne 12651
mp 380 12625 12652
intro 12653
intro 12654
gen 12655
gen 12656
gen 12657
gen 12658
mp 669 12618 12659
intro 12660
imp 630 89
all 12662
+ 625 17
= 626 12664
= 2069 2065
= 127 112
imp 12666 12667
= 3497 13
= 252 5
imp 12669 12670
all 12671
spec 46 112 1970
spec 12672 17 12673
spec 12668 625 12674
+ 9606 127
= 12676 1
* 620 1
+ 12678 112
+ 9606 112
= 12679 12680
imp 337 1921
imp 121 12682
spec 214 5 1970
spec 12683 1 12684
= 722 620
imp 12686 89
all 12687
imp 12688 89
= 619 846
imp 12690 89
all 12691
imp 12692 89
+ 988 112
= 12694 569
+ 12678 127
= 12696 569
imp 12697 204
imp 12695 12698
imp 12693 12699
= 3872 1480
imp 12701 89
all 12702
imp 12703 89
+ 1349 127
= 12705 576
* 846 1
+ 12707 252
= 12708 576
imp 12709 204
imp 12706 12710
imp 12704 12711
all 12712
= 3698 1432
imp 12714 89
all 12715
imp 12716 89
+ 1481 252
= 12718 747
* 1480 1
+ 12720 17
= 12721 747
imp 12722 204
imp 12719 12723
imp 12717 12724
all 12725
all 12726
= 619 3114
imp 12728 89
all 12729
imp 12730 89
+ 1433 112
= 12732 780
* 1432 1
+ 12734 17
= 12735 780
imp 12736 204
imp 12733 12737
imp 12731 12738
all 12739
all 12740
all 12741
= 626 1424
= 629 1424
imp 12744 204
imp 12743 12745
imp 624 12746
all 12747
all 12748
all 12749
all 12750
spec 638 252 1970
spec 12751 127 12752
spec 12742 17 12753
spec 12727 112 12754
spec 12713 1 12755
spec 12700 5 12756
mp 12689 12757 1970
mp 630 12758 1970
mp 627 12759 1970
mp 108 12685 12760
= 3872 846
imp 12762 89
all 12763
imp 12764 89
= 12676 569
= 12679 569
imp 12767 337
imp 12766 12768
imp 12765 12769
= 3698 1480
imp 12771 89
all 12772
imp 12773 89
+ 1349 252
= 12775 576
+ 12707 127
= 12777 576
imp 12778 204
imp 12776 12779
imp 12774 12780
all 12781
= 3723 1432
imp 12783 89
all 12784
imp 12785 89
+ 1481 569
= 12787 747
imp 12788 12723
imp 12786 12789
all 12790
all 12791
spec 12742 112 12753
spec 12792 17 12793
spec 12782 5 12794
spec 12770 1 12795
mp 624 12796 1970
mp 627 12797 1970
mp 630 12798 1970
mp 204 12761 12799
subst 3106 5 1 12800 3242
subst 5001 1 5 12801 6228
refl 12664
law 12803
subst 12681 5 1 12802 12804
= 1 12694
refl 629
law 12807
subst 12806 629 252 1970 12808
subst 3490 629 12664 12805 12809
subst 12677 252 12664 12810 1970
mp 12665 12675 12811
mp 1534 1970 12812
intro 12813
gen 12814
mp 12663 1970 12815
intro 12816
dne 12817
mp 37 1970 12818
intro 12819
gen 12820
mp 647 1970 12821
intro 12822
dne 12823
intro 12824
mp 655 1970 1970
intro 12826
intro 12827
mp 657 1970 12828
intro 12829
dne 12830
mp 655 12825 12831
intro 12832
mp 360 1970 1970
intro 12834
intro 12835
mp 657 1970 12836
intro 12837
dne 12838
mp 360 12833 12839
intro 12840
mp 658 12841 1970
intro 12842
mp 648 1970 1970
intro 12844
intro 12845
mp 650 1970 12846
intro 12847
dne 12848
mp 648 12843 12849
intro 12850
mp 643 1970 1970
intro 12852
intro 12853
mp 650 1970 12854
intro 12855
dne 12856
mp 643 12851 12857
intro 12858
mp 651 12859 1970
intro 12860
intro 12861
gen 12862
gen 12863
gen 12864
gen 12865
mp 664 12661 12866
intro 12867
s 12676
+ 12869 1
= 12870 12676
imp 12871 89
all 12872
imp 12873 89
spec 181 626 1970
+ 12694 1
= 12876 12676
imp 12877 89
all 12878
imp 12879 89
= 12870 12694
imp 12881 89
all 12882
imp 12883 89
+ 9955 252
s 12885
+ 12886 1
+ 7951 127
= 12887 12888
imp 12889 89
all 12890
imp 12891 89
+ 12888 1
= 12893 5
imp 12894 89
all 12895
imp 12896 89
= 12887 5
imp 12898 89
all 12899
imp 12900 89
imp 12897 12901
imp 12892 12902
* 1480 127
+ 12904 569
s 12905
+ 12906 1
= 12907 17
imp 12908 89
all 12909
imp 12910 89
= 12907 5
imp 12912 89
all 12913
imp 12914 89
imp 108 12915
imp 12911 12916
all 12917
s 626
spec 125 12919 1970
spec 12918 629 12920
spec 12903 626 12921
+ 9606 620
+ 12923 1
= 12924 12694
imp 12925 89
all 12926
imp 12927 89
= 12870 12923
imp 12929 89
all 12930
imp 12931 89
+ 9955 846
= 12887 12933
imp 12934 89
all 12935
imp 12936 89
+ 12933 1
= 12938 5
imp 12939 89
all 12940
imp 12941 89
imp 12942 12901
imp 12937 12943
+ 625 618
spec 12918 12945 12920
spec 12944 629 12946
+ 9606 618
+ 12948 1
= 12949 12923
imp 12950 89
all 12951
imp 12952 89
= 12870 12948
imp 12954 89
all 12955
imp 12956 89
+ 9955 620
= 12887 12958
imp 12959 89
all 12960
imp 12961 89
+ 12958 1
= 12963 5
imp 12964 89
all 12965
imp 12966 89
imp 12967 12901
imp 12962 12968
+ 625 356
spec 12918 12970 12920
spec 12969 12945 12971
= 12919 12970
= 12869 1
imp 12974 12901
spec 110 12919 1970
spec 12975 12970 12976
= 1 12948
addS 625 112
law 12979
refl 12970
law 12981
subst 12978 12970 12919 12980 12982
mp 12973 12977 12983
mp 12957 12972 12984
+ 9606 1
= 12986 9606
imp 12987 89
all 12988
imp 12989 89
+ 9955 1
= 12991 9955
imp 12992 89
all 12993
imp 12994 89
+ 9955 5
= 12963 12996
imp 12997 89
all 12998
imp 12999 89
imp 5076 13000
imp 12995 13001
+ 12904 1
= 13003 12904
imp 13004 89
all 13005
imp 13006 89
+ 12904 17
+ 13008 1
+ 12904 5
= 13009 13010
imp 13011 89
all 13012
imp 13013 89
imp 108 13014
imp 13007 13015
all 13016
+ 10966 1
= 13018 112
imp 13019 89
all 13020
imp 13021 89
+ 10966 17
+ 13023 1
= 13024 135
imp 13025 89
all 13026
imp 13027 89
imp 108 13028
imp 13022 13029
all 13030
all 13031
spec 144 625 1970
spec 13032 625 13033
spec 13017 356 13034
spec 13002 618 13035
spec 92 625 1970
mp 12990 13036 13037
mp 624 13038 1970
mp 12953 12985 13039
mp 12932 12947 13040
+ 988 1
= 13042 12694
imp 13043 89
all 13044
imp 13045 89
= 12924 988
imp 13047 89
all 13048
imp 13049 89
= 12938 7951
imp 13051 89
all 13052
imp 13053 89
= 7952 5
imp 13055 89
all 13056
imp 13057 89
imp 13058 12942
imp 13054 13059
+ 12904 1480
+ 13061 1
= 13062 17
imp 13063 89
all 13064
imp 13065 89
= 13062 5
imp 13067 89
all 13068
imp 13069 89
imp 108 13070
imp 13066 13071
all 13072
spec 125 12945 1970
spec 13073 628 13074
spec 13060 629 13075
* 620 168
+ 13077 1
= 13078 988
imp 13079 89
all 13080
imp 13081 89
= 12924 13077
imp 13083 89
all 13084
imp 13085 89
* 846 356
= 12938 13087
imp 13088 89
all 13089
imp 13090 89
+ 13087 1
= 13092 5
imp 13093 89
all 13094
imp 13095 89
imp 13096 12942
imp 13091 13097
* 618 6
spec 13073 13099 13074
spec 13098 628 13100
= 12945 13099
= 12923 1
imp 13103 12942
spec 110 12945 1970
spec 13104 13099 13105
= 1 13077
mulS 618 5
law 13108
refl 13099
law 13110
subst 13107 13099 12945 13109 13111
mp 13102 13106 13112
mp 13086 13101 13113
= 13092 1349
imp 13115 89
all 13116
imp 13117 89
imp 5084 13118
imp 9954 13119
= 3723 1480
imp 13121 89
all 13122
imp 13123 89
= 7961 1481
imp 13125 89
all 13126
imp 13127 89
imp 108 13128
imp 13124 13129
all 13130
= 5490 112
imp 13132 89
all 13133
imp 13134 89
* 1432 17
+ 13136 1
= 13137 148
imp 13138 89
all 13139
imp 13140 89
imp 108 13141
imp 13135 13142
all 13143
all 13144
spec 157 618 1970
spec 13145 618 13146
spec 13131 6 13147
spec 13120 1 13148
mp 9950 13149 9988
mp 186 13150 1970
mp 13082 13114 13151
mp 13050 13076 13152
= 629 629
spec 13044 17 1970
mp 13154 13155 12808
intro 13156
mp 13046 13153 13157
mp 12928 13041 13158
mp 12884 12922 13159
= 629 626
= 12694 1
imp 13162 12897
spec 110 629 1970
spec 13163 626 13164
= 1 12676
refl 626
law 13167
subst 13166 626 252 1970 13168
subst 13162 252 626 13169 1970
mp 13161 13165 13170
mp 12880 13160 13171
mp 12874 12875 13172
intro 13173
mp 186 13174 5159
intro 13175
dne 13176
intro 13177
intro 13178
intro 13179
gen 13180
gen 13181
gen 13182
gen 13183
gen 13184
gen 13185
mp 639 12868 13186
intro 13187
imp 5001 89
spec 210 1 1970
spec 209 5 13190
imp 345 337
spec 206 5 1970
spec 13192 1 13193
mp 200 13194 1970
mp 204 13191 13195
imp 1921 121
spec 110 5 1970
spec 13197 1 13198
subst 5001 1 5 1970 6228
mp 104 13199 13200
mp 108 1970 13201
intro 13202
mp 13189 13196 13203
intro 13204
gen 13205
gen 13206
mp 617 13188 13207
intro 13208
+ 5 243
= 13210 127
spec 12062 243 1970
* 5 485
+ 17 13213
= 13214 1
spec 5653 243 5654
subst 13215 244 127 12636 13216
mp 13211 13212 13217
intro 13218
mp 12064 1970 13219
intro 13220
gen 13221
mp 247 12631 13222
intro 13223
dne 13224
intro 13225
gen 13226
gen 13227
gen 13228
gen 13229
mp 614 13209 13230
intro 13231
= 7 127
imp 13233 89
all 13234
imp 13235 89
* 6 252
s 13237
* 13238 1
* 11908 17
s 13240
= 13239 13241
imp 13242 89
all 13243
imp 13244 89
imp 13236 13245
all 13246
imp 13247 89
all 13248
imp 204 425
imp 302 13250
all 13251
* 6 569
s 13253
* 13254 1
* 10573 17
s 13256
= 13255 13257
imp 13258 89
all 13259
imp 13260 89
imp 480 13261
all 13262
imp 13263 89
all 13264
imp 13265 89
imp 13252 13266
imp 417 13267
spec 499 17 1970
spec 13268 5 13269
mp 550 13270 1970
mp 557 13271 1970
+ 11913 112
= 5 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 12494 13278
imp 13279 89
imp 756 11579
imp 740 13281
all 13282
all 13283
imp 13284 89
imp 13280 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
s 12633
* 484 252
+ 13292 17
* 13291 13293
+ 252 13294
= 13295 519
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 517 13300
imp 13301 89
* 11939 112
s 13303
* 11938 576
+ 13305 127
* 13304 13306
+ 576 13307
= 13308 578
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 575 13313
imp 13314 89
imp 585 13315
imp 568 13316
all 13317
all 13318
imp 13319 89
imp 13302 13320
imp 13321 89
s 375
* 237 127
+ 13324 5
* 13323 13325
+ 127 13326
spec 13288 13327 1970
= 25 484
imp 13329 89
all 13330
imp 13331 89
imp 121 10795
spec 175 5 1970
spec 13333 237 13334
= 128 484
imp 13336 89
all 13337
imp 13338 89
= 25 127
imp 13340 89
all 13341
imp 13342 89
= 113 252
imp 13344 89
all 13345
imp 13346 89
imp 2998 121
imp 13347 13348
imp 108 692
imp 5195 13350
all 13351
spec 125 5 1970
spec 13352 112 13353
spec 13349 237 13354
mp 13343 13355 1970
+ 5705 1
= 13357 484
imp 13358 89
all 13359
imp 13360 89
= 128 5705
imp 13362 89
all 13363
imp 13364 89
* 51 252
= 1892 13366
imp 13367 89
all 13368
imp 13369 89
+ 13366 1
= 13371 5
imp 13372 89
all 13373
imp 13374 89
imp 13375 2998
imp 13370 13376
spec 3045 5631 3046
spec 13377 237 13378
= 112 5631
imp 4983 2998
spec 110 112 1970
spec 13381 5631 13382
= 1 5705
spec 56 112 1970
refl 5631
law 13386
subst 13384 5631 112 13385 13387
mp 13380 13383 13388
mp 13365 13379 13389
= 128 127
imp 13391 89
all 13392
imp 13393 89
= 289 356
imp 13395 89
all 13396
imp 13397 89
= 289 618
imp 13399 89
all 13400
imp 13401 89
= 13371 625
imp 13403 89
all 13404
imp 13405 89
imp 2998 13406
imp 13402 13407
= 289 620
imp 13409 89
all 13410
imp 13411 89
+ 5620 1
= 13413 988
imp 13414 89
all 13415
imp 13416 89
imp 108 13417
imp 13412 13418
all 13419
= 13413 148
imp 13421 89
all 13422
imp 13423 89
imp 108 13424
imp 550 13425
all 13426
all 13427
spec 157 51 1970
spec 13428 168 13429
spec 13420 112 13430
spec 13408 112 13431
spec 293 17 1970
mp 13398 13432 13433
spec 92 112 1970
mp 13394 13434 13435
mp 13361 13390 13436
mp 13339 13356 13437
mp 13332 13335 13438
mp 517 1970 13439
* 1 13325
+ 13441 127
* 13442 238
+ 13443 5
= 13327 13444
spec 13297 13442 1970
s 527
* 13447 13293
+ 252 13448
* 1 13293
+ 13450 252
* 13451 485
+ 13452 17
= 13449 13453
s 12495
* 11907 569
+ 13456 5
* 13455 13457
+ 569 13458
* 1 13457
+ 13460 569
* 13461 11908
+ 13462 5
= 13459 13463
all 13464
s 12518
* 11938 17
+ 13467 5
* 13466 13468
+ 17 13469
* 1 13468
+ 13471 17
* 13472 11939
+ 13473 5
= 13470 13474
all 13475
all 13476
spec 512 237 1970
spec 13477 127 13478
spec 13465 5 13479
spec 13454 1 13480
mp 13445 13446 13481
intro 13482
mp 13299 13440 13483
intro 13484
mp 13302 1970 13485
= 12573 13307
imp 13487 89
all 13488
imp 13489 89
* 11127 1
= 13491 5
imp 13492 89
all 13493
imp 13494 89
+ 747 5
= 13496 11164
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 11163 13501
imp 13502 89
imp 13495 13503
imp 11171 13504
+ 13456 112
* 13241 13506
= 169 11173
imp 13508 89
all 13509
imp 13510 89
+ 11178 17
= 780 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13511 13517
imp 13518 89
* 11173 1
= 13520 5
imp 13521 89
all 13522
imp 13523 89
+ 780 5
= 13525 13512
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13511 13530
imp 13531 89
imp 13524 13532
imp 13519 13533
all 13534
= 169 11684
imp 13536 89
all 13537
imp 13538 89
+ 11689 17
= 1424 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13539 13545
imp 13546 89
* 11684 1
= 13548 5
imp 13549 89
all 13550
imp 13551 89
+ 1424 5
= 13553 13540
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13539 13558
imp 13559 89
imp 13552 13560
imp 13547 13561
all 13562
all 13563
= 2095 519
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 517 13569
imp 13570 89
+ 2095 5
= 13572 519
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 517 13577
imp 13578 89
imp 531 13579
imp 13571 13580
all 13581
all 13582
all 13583
spec 545 569 1970
spec 13584 252 13585
spec 13564 5 13586
spec 13535 1 13587
spec 13505 13507 13588
mp 585 13589 1970
= 12573 13304
imp 13591 89
all 13592
imp 13593 89
* 846 576
s 13595
* 13596 127
s 13597
= 13491 13598
imp 13599 89
all 13600
imp 13601 89
* 13598 5
= 13491 13603
imp 13604 89
all 13605
imp 13606 89
imp 13602 13607
= 13520 17
imp 13609 89
all 13610
imp 13611 89
= 13520 69
imp 13613 89
all 13614
imp 13615 89
imp 13612 13616
all 13617
spec 322 13238 1970
spec 13618 13241 13619
spec 13608 13506 13620
* 6 576
s 13622
* 13623 1
= 13624 13598
imp 13625 89
all 13626
imp 13627 89
imp 5433 13628
spec 13629 5 1970
mp 568 13630 1970
mp 13594 13621 13631
mp 13490 13590 13632
intro 13633
intro 13634
gen 13635
gen 13636
mp 13319 13486 13637
intro 13638
mp 13322 13328 13639
intro 13640
mp 13290 1970 13641
intro 13642
gen 13643
mp 13249 13272 13644
intro 13645
dne 13646
intro 13647
intro 13648
intro 13649
gen 13650
gen 13651
gen 13652
gen 13653
mp 609 13232 13654
intro 13655
mp 517 1970 1970
intro 13657
intro 13658
mp 525 1970 13659
intro 13660
dne 13661
mp 517 1970 13662
mp 523 1970 1970
intro 13664
intro 13665
mp 525 1970 13666
intro 13667
dne 13668
+ 569 17
= 13670 13273
imp 13671 89
all 13672
imp 13673 89
= 12495 17
imp 13675 89
all 13676
+ 576 112
+ 11944 127
= 13678 13679
imp 13680 89
all 13681
imp 13682 89
* 8 11908
+ 13684 112
= 13670 13685
spec 13681 8 1970
* 18 11939
+ 13688 127
= 2065 13689
* 5 11908
+ 13691 112
subst 3550 569 13692 1970 3552
* 17 11939
+ 13694 127
+ 13695 1
= 13696 13689
* 11939 5
= 1 13698
refl 12495
law 13700
subst 13699 12495 17 1970 13701
subst 4825 17 12495 13702 4827
+ 13695 13698
= 13704 1
* 127 252
* 1 13706
* 5 13706
+ 253 112
+ 13708 13709
+ 5 13710
+ 5825 13711
+ 13707 13712
+ 1 13713
= 1 13689
= 13689 1
+ 13708 253
+ 5 13717
+ 5825 13718
+ 13707 13719
+ 1 13720
+ 13721 112
* 252 569
* 5 13723
* 17 13723
+ 13725 9496
+ 17 13726
+ 894 13727
+ 13724 13728
+ 5 13729
+ 13730 127
= 13731 1
+ 13720 112
+ 1 13733
+ 13729 127
+ 5 13735
= 13736 8
= 13735 1
+ 13719 112
+ 13707 13739
+ 13728 127
+ 13724 13741
+ 13724 1
= 13742 13743
= 13741 1
+ 13718 112
+ 5825 13746
+ 13727 127
+ 894 13748
+ 894 1
= 13749 13750
= 13748 1
+ 13717 112
+ 5 13753
+ 13726 127
+ 17 13755
= 13756 25
+ 13726 1
+ 9496 1
+ 13725 13759
= 13758 13760
* 569 576
* 112 13762
+ 13763 5
+ 13764 1
+ 13763 8
= 13765 13766
all 13767
spec 23 13708 1970
spec 13768 253 13769
spec 13761 112 13770
refl 13754
law 13772
subst 13757 13753 13710 13771 13773
+ 13727 1
+ 17 13758
= 13775 13776
+ 112 8
= 159 13778
all 13779
spec 23 5 1970
spec 13780 13717 13781
spec 13777 112 13782
subst 13752 13754 13711 13774 13783
refl 13747
law 13785
subst 13751 13746 13711 13784 13786
+ 13728 1
+ 894 13775
= 13788 13789
* 17 576
+ 13791 5
+ 13792 1
+ 13791 8
= 13793 13794
all 13795
spec 23 5825 1970
spec 13796 13718 13797
spec 13790 112 13798
subst 13745 13747 13712 13787 13799
refl 13740
law 13801
subst 13744 13739 13712 13800 13802
+ 13729 1
+ 13724 13788
= 13804 13805
* 17 13762
+ 13807 5
+ 13808 1
+ 13807 8
= 13809 13810
all 13811
spec 23 13707 1970
spec 13812 13719 13813
spec 13806 112 13814
subst 13738 13740 13713 13803 13815
refl 13734
law 13817
subst 13737 13733 13713 13816 13818
+ 13730 1
+ 5 13804
= 13820 13821
spec 22 13720 4644
spec 13822 112 13823
subst 13732 13734 13714 13819 13824
= 13689 2069
= 13688 1
+ 13706 252
+ 51 13828
* 13 13829
+ 5 17
+ 13723 569
+ 51 13832
* 13831 13833
= 13834 1
+ 13707 5825
+ 1 13836
+ 13837 13718
+ 13724 894
+ 5 13839
+ 13840 13727
= 13841 1
+ 13836 13718
+ 1 13843
+ 13839 13727
+ 5 13845
= 13846 8
+ 13839 1
+ 13724 13750
= 13848 13849
spec 13812 5825 13813
spec 13850 13718 13851
refl 13844
law 13853
subst 13847 13843 13720 13852 13854
+ 13840 1
+ 5 13848
= 13856 13857
spec 22 13836 4644
spec 13858 13718 13859
subst 13842 13844 13721 13855 13860
* 1 13829
* 5 13829
+ 13862 13863
* 5 13833
* 17 13833
+ 13865 13866
= 13867 1
+ 13837 13863
+ 13840 13866
= 13870 13856
= 13866 1
* 5 13828
+ 4704 13873
* 17 51
* 17 13832
+ 13875 13876
= 13877 1
+ 5 13873
+ 17 13876
= 13880 25
+ 13723 1
* 17 13882
+ 13725 70
= 13883 13884
* 112 8
+ 148 311
= 13886 13887
all 13888
spec 74 5 1970
spec 13889 13706 13890
spec 13885 252 13891
refl 13879
law 13893
subst 13881 13873 13717 13892 13894
+ 1 13876
= 13877 13896
refl 13874
law 13898
subst 13897 4704 5 6926 13899
subst 13878 13879 13718 13895 13900
* 17 289
+ 13875 70
= 13902 13903
spec 13889 51 13890
spec 13904 13828 13905
subst 13872 13874 13718 13901 13906
refl 13869
law 13908
subst 13871 13863 13718 13907 13909
+ 1 13866
= 13867 13911
= 13865 1
* 1 13828
+ 52 13914
* 5 13832
+ 4704 13916
= 13917 1
+ 1 13914
+ 5 13916
= 13920 8
* 5 13882
+ 13724 59
= 13922 13923
spec 73 13706 4723
spec 13924 252 13925
refl 13919
law 13927
subst 13921 13914 13836 13926 13928
+ 1 13916
= 13917 13930
refl 13915
law 13932
subst 13931 52 1 4710 13933
subst 13918 13919 13837 13929 13934
spec 4722 13828 4724
subst 13913 13915 13837 13935 13936
refl 13864
law 13938
subst 13912 13862 13837 13937 13939
subst 13868 13869 13838 13910 13940
* 13831 1
+ 59 70
= 13942 13943
spec 80 1 1970
spec 79 5 13945
spec 13944 13829 13946
subst 13835 13864 13838 13941 13947
subst 13835 13838 13721 13861 13948
* 13 11908
* 13831 11939
= 13951 13942
= 11939 1
+ 13828 51
+ 13832 51
= 13955 1
+ 13706 3509
+ 13723 289
+ 51 13882
= 13958 13959
+ 13762 8
+ 13762 1
+ 5 13962
= 13961 13963
all 13964
spec 34 13706 1970
spec 13965 51 13966
spec 13960 252 13967
+ 13706 7244
+ 569 51
+ 13723 13970
= 13971 13882
= 2186 3501
spec 15 252 1970
spec 13973 51 13974
refl 13969
law 13976
subst 13972 7244 3509 13975 13977
+ 13832 1
+ 13723 2186
= 13979 13980
+ 13762 5
+ 13982 1
= 13983 13961
all 13984
spec 23 13706 1970
spec 13985 252 13986
spec 13981 51 13987
subst 13956 13969 13957 13978 13988
subst 13956 13957 13829 13968 13989
s 13828
= 1 13955
+ 13828 0
s 13993
+ 13832 0
s 13995
= 13996 193
add0 13828
law 13998
refl 13994
law 14000
subst 13997 13993 13828 13999 14001
addS 13828 0
law 14003
subst 13956 13994 13991 14002 14004
refl 13954
law 14006
subst 13992 13954 13991 14005 14007
= 11939 193
= 11938 1
* 3494 252
* 3509 569
= 14012 1
+ 252 13706
spec 13973 13706 13974
+ 13366 13706
* 51 569
+ 14017 13723
+ 1 13723
= 14018 14019
spec 56 252 1970
refl 14016
law 14022
subst 14020 13366 252 14021 14023
* 3509 1
+ 55 3857
= 14025 14026
spec 2574 127 2575
spec 14027 252 14028
subst 14013 14016 14014 14024 14029
subst 14013 14014 13828 14015 14030
= 11938 7002
= 620 1
= 1 7244
= 7244 1
= 6837 193
add0 127
law 14037
refl 7914
law 14039
subst 14036 7913 127 14038 14040
addS 127 0
law 14042
subst 14035 7914 618 14041 14043
refl 7242
law 14045
subst 14034 7242 618 14044 14046
subst 14033 7242 3494 7247 14047
refl 11907
law 14049
subst 14032 618 3494 14048 14050
subst 14010 14011 13828 14031 14051
refl 11908
law 14053
subst 14009 11907 13828 14052 14054
subst 13953 13991 13954 14008 14055
subst 13953 13954 13829 13990 14056
refl 13950
law 14058
subst 13952 11908 13829 14057 14059
= 13688 11944
spec 5653 1 5654
refl 13684
law 14063
subst 14061 8 13 14062 14064
subst 13827 13950 13830 14060 14065
subst 13827 13830 13721 13949 14066
refl 13685
law 14068
subst 13826 13684 13721 14067 14069
subst 13716 13722 13714 13825 14070
subst 13715 13685 13714 14071 14069
+ 13711 13837
+ 9496 127
+ 13725 14074
+ 17 14075
+ 14076 13840
= 14077 1
+ 5825 13710
+ 13707 14079
+ 1 14080
+ 5 14081
+ 894 14075
+ 13724 14083
+ 5 14084
+ 17 14085
= 14086 1
+ 5 14080
+ 1 14088
+ 17 14084
+ 5 14090
= 14091 8
= 14090 1
+ 5 14079
+ 13707 14094
+ 17 14083
+ 13724 14096
= 14097 13743
+ 17 13750
+ 894 25
= 14099 14100
+ 5 113
= 13778 14102
all 14103
spec 34 5 1970
spec 14104 5825 14105
spec 14101 13710 14106
refl 14095
law 14108
subst 14098 14094 13712 14107 14109
+ 17 13743
+ 13724 25
= 14111 14112
spec 14104 13707 14105
spec 14113 14079 14114
subst 14093 14095 13713 14110 14115
refl 14089
law 14117
subst 14092 14088 13713 14116 14118
spec 14104 1 14105
spec 32 14080 14120
subst 14087 14089 13714 14119 14121
+ 13710 13837
+ 5 14123
+ 14075 13840
+ 17 14125
= 14126 25
= 14125 1
+ 5825 13709
+ 13707 14129
+ 1 14130
+ 13708 14131
+ 894 14074
+ 13724 14133
+ 5 14134
+ 13725 14135
= 14136 1
+ 13708 14130
+ 1 14138
+ 13725 14134
+ 5 14140
= 14141 8
= 14140 1
+ 13708 14129
+ 13707 14144
+ 13725 14133
+ 13724 14146
= 14147 13743
+ 13725 13750
+ 13725 1
+ 894 14150
= 14149 14151
+ 13763 1
+ 5 14153
= 13766 14154
all 14155
spec 34 13708 1970
spec 14156 5825 14157
spec 14152 13709 14158
refl 14145
law 14160
subst 14148 14144 14079 14159 14161
+ 13725 13743
+ 13724 14150
= 14163 14164
spec 14156 13707 14157
spec 14165 14129 14166
subst 14143 14145 14080 14162 14167
refl 14139
law 14169
subst 14142 14138 14080 14168 14170
+ 13725 8
+ 5 14150
= 14172 14173
spec 14156 1 14157
spec 14174 14130 14175
subst 14137 14139 14081 14171 14176
+ 13709 13837
+ 13708 14178
+ 14074 13840
+ 13725 14180
= 14181 14150
= 14180 1
+ 5825 112
+ 13707 14184
+ 1 14185
+ 253 14186
+ 894 127
+ 13724 14188
+ 5 14189
+ 9496 14190
= 14191 1
+ 253 14185
+ 1 14193
+ 9496 14189
+ 5 14195
= 14196 8
= 14195 1
+ 253 14184
+ 13707 14199
+ 9496 14188
+ 13724 14201
= 14202 13743
+ 9496 13750
+ 894 13759
= 14204 14205
+ 4403 8
+ 4403 1
+ 5 14208
= 14207 14209
all 14210
spec 34 253 1970
spec 14211 5825 14212
spec 14206 112 14213
refl 14200
law 14215
subst 14203 14199 14129 14214 14216
+ 9496 13743
+ 13724 13759
= 14218 14219
spec 14211 13707 14212
spec 14220 14184 14221
subst 14198 14200 14130 14217 14222
refl 14194
law 14224
subst 14197 14193 14130 14223 14225
+ 9496 8
+ 5 13759
= 14227 14228
spec 14211 1 14212
spec 14229 14185 14230
subst 14192 14194 14131 14226 14231
+ 112 13837
+ 253 14233
+ 127 13840
+ 9496 14235
= 14236 13759
= 14235 1
+ 112 13836
+ 1 14239
+ 127 13839
+ 5 14241
= 14242 8
= 14241 1
+ 112 5825
+ 13707 14245
+ 127 894
+ 13724 14247
= 14248 13743
spec 7908 5825 7909
refl 14246
law 14251
subst 14249 14245 14184 14250 14252
+ 127 13743
+ 13724 128
= 14254 14255
+ 252 8
+ 5 1892
= 14257 14258
all 14259
spec 34 112 1970
spec 14260 13707 14261
spec 14256 5825 14262
subst 14244 14246 14185 14253 14263
refl 14240
law 14265
subst 14243 14239 14185 14264 14266
spec 14260 1 14261
spec 7237 13836 14268
subst 14238 14240 14186 14267 14269
refl 14234
law 14271
subst 14237 14233 14186 14270 14272
+ 14074 1
+ 9496 128
= 14274 14275
+ 4403 5
+ 14277 1
= 14278 14207
all 14279
spec 23 253 1970
spec 14280 112 14281
spec 14276 13837 14282
subst 14183 14234 14187 14273 14283
subst 14183 14187 14131 14232 14284
refl 14179
law 14286
subst 14182 14178 14131 14285 14287
+ 14075 1
+ 13725 14274
= 14289 14290
spec 13768 13709 13769
spec 14291 13837 14292
subst 14128 14179 14132 14288 14293
subst 14128 14132 14081 14177 14294
refl 14124
law 14296
subst 14127 14123 14081 14295 14297
+ 14076 1
+ 17 14289
= 14299 14300
spec 13780 13710 13781
spec 14301 13837 14302
subst 14078 14124 14082 14298 14303
subst 14078 14082 13714 14122 14304
+ 13711 12495
+ 14076 13698
= 14307 14299
= 13698 1
* 13829 1
* 13833 5
= 14311 1
* 13828 1
+ 55 14313
* 13832 5
+ 218 14315
= 14316 1
+ 1 14313
+ 5 14315
= 14319 8
= 14315 1
* 13706 1
+ 14322 3857
* 13723 5
+ 14324 5731
= 14325 1
+ 13707 3857
+ 13724 5731
= 14328 13743
* 569 1
= 14330 7002
spec 66 252 1970
spec 14331 1 14332
refl 14327
law 14334
subst 14329 3857 5825 14333 14335
+ 1 5731
= 14325 14337
= 14324 1
* 127 5825
* 252 894
= 14341 1
* 7132 252
* 253 1
* 5 3857
= 14344 14345
spec 85 127 3279
spec 14346 252 14347
* 3852 252
* 3856 569
= 14350 7002
spec 5826 1 5827
refl 14349
law 14353
subst 14351 3852 7132 14352 14354
= 1 14350
* 5731 1
* 569 59
= 14357 14358
all 14359
spec 86 127 1970
spec 14360 1 14361
spec 7145 252 14362
subst 14356 14349 14340 14363 14354
subst 14342 14349 14343 14355 14364
subst 14342 14343 13707 14348 14365
* 127 3857
* 252 5731
= 14368 3857
refl 14367
law 14370
subst 14369 3857 5825 14333 14371
* 13723 1
* 252 14330
= 14373 14374
spec 14360 252 14361
spec 14375 1 14376
subst 14339 14367 14340 14372 14377
subst 14339 14340 13707 14366 14378
refl 14323
law 14380
subst 14338 14322 13707 14379 14381
subst 14326 14327 13836 14336 14382
* 13832 1
+ 14373 14330
= 14384 14385
* 13982 1
* 13762 1
+ 14388 59
= 14387 14389
all 14390
spec 80 13706 1970
spec 14391 252 14392
spec 14386 1 14393
subst 14321 14323 13836 14383 14394
refl 14318
law 14396
subst 14320 14313 13836 14395 14397
+ 1 14315
= 14316 14399
refl 14314
law 14401
subst 14400 55 1 4658 14402
subst 14317 14318 13837 14398 14403
* 13833 1
+ 55 14384
= 14405 14406
spec 2574 13828 2575
spec 14407 1 14408
subst 14312 14314 13837 14404 14409
= 13698 64
subst 14411 11908 13829 14057 13701
subst 14309 14310 13837 14410 14412
refl 14306
law 14414
subst 14308 12495 13837 14413 14415
+ 1 13698
= 13704 14417
= 13695 1
= 13695 2069
= 13694 1
= 13694 70
refl 13691
law 14423
subst 14422 11908 13829 14057 14424
subst 14421 13863 13718 13907 14425
refl 13692
law 14427
subst 14420 13691 13718 14426 14428
subst 14419 13746 13711 13784 14429
+ 13692 12495
refl 14431
law 14432
subst 14418 13692 13711 14430 14433
subst 13705 14306 14073 14416 14434
subst 13705 14073 13714 14305 14435
subst 13705 13714 13685 14072 14436
subst 13697 12495 17 13703 14437
subst 13690 13692 569 13693 14438
mp 13686 13687 14439
intro 14440
mp 13683 1970 14441
intro 14442
gen 14443
mp 13677 1970 14444
intro 14445
dne 14446
mp 13674 1970 14447
intro 14448
gen 14449
mp 522 13669 14450
intro 14451
dne 14452
mp 536 13663 14453
intro 14454
intro 14455
intro 14456
gen 14457
gen 14458
gen 14459
gen 14460
gen 14461
mp 546 13656 14462
intro 14463
+ 6833 17
* 723 14465
+ 112 14466
= 14467 1
* 1 1644
* 17 112
* 1 14470
* 17 1909
* 1 14472
+ 17 14470
+ 5 14474
+ 14473 14475
+ 14471 14476
+ 14469 14477
+ 64 14478
* 5 14465
+ 14480 112
* 14481 618
+ 14482 17
= 1 14483
= 14483 1
+ 14473 14474
+ 14471 14486
+ 14469 14487
+ 64 14488
+ 14489 5
* 5 17
* 5 7737
* 5 4938
* 112 1904
* 5 14494
+ 112 4938
+ 14495 14496
+ 14493 14497
+ 14492 14498
+ 14491 14499
+ 14500 17
= 14501 1
+ 14488 5
+ 64 14503
+ 14499 17
+ 14491 14505
+ 14491 1
= 14506 14507
= 14505 1
+ 14487 5
+ 14469 14510
+ 14498 17
+ 14492 14512
+ 14492 1
= 14513 14514
= 14512 1
+ 14486 5
+ 14471 14517
+ 14497 17
+ 14493 14519
+ 14493 1
= 14520 14521
= 14519 1
+ 14474 5
+ 14473 14524
+ 14496 17
+ 14495 14526
+ 14495 1
= 14527 14528
= 14526 1
+ 5 14470
+ 17 14531
+ 112 25
+ 17 113
= 14533 14534
spec 7238 5 7239
spec 14535 14470 14536
+ 14470 5
+ 17 14538
+ 4938 17
+ 112 14540
= 14541 113
+ 4938 1
+ 1 4938
= 14543 14544
spec 15 14470 1970
spec 14545 5 14546
refl 14539
law 14548
subst 14542 14538 14531 14547 14549
+ 14496 1
+ 112 14543
= 14551 14552
spec 7257 14470 7258
spec 14553 5 14554
subst 14530 14539 14532 14550 14555
subst 14530 14532 14475 14537 14556
refl 14525
law 14558
subst 14529 14524 14475 14557 14559
+ 14497 1
+ 14495 14551
= 14561 14562
* 127 2195
* 17 14564
+ 14565 5
+ 14566 1
+ 14565 8
= 14567 14568
all 14569
spec 23 14473 1970
spec 14570 14474 14571
spec 14563 5 14572
subst 14523 14525 14476 14560 14573
refl 14518
law 14575
subst 14522 14517 14476 14574 14576
+ 14498 1
+ 14493 14561
= 14578 14579
* 17 13706
+ 14581 5
+ 14582 1
+ 14581 8
= 14583 14584
all 14585
spec 23 14471 1970
spec 14586 14486 14587
spec 14580 5 14588
subst 14516 14518 14477 14577 14589
refl 14511
law 14591
subst 14515 14510 14477 14590 14592
+ 14499 1
+ 14492 14578
= 14594 14595
* 17 854
+ 14597 5
+ 14598 1
+ 14597 8
= 14599 14600
all 14601
spec 23 14469 1970
spec 14602 14487 14603
spec 14596 5 14604
subst 14509 14511 14478 14593 14605
refl 14504
law 14607
subst 14508 14503 14478 14606 14608
+ 14500 1
+ 14491 14594
= 14610 14611
+ 14538 1
+ 14470 8
= 14613 14614
all 14615
spec 23 64 1970
spec 14616 14488 14617
spec 14612 5 14618
subst 14502 14504 14479 14609 14619
= 14483 42
= 14482 1
+ 14471 17
+ 64 14623
* 14624 7198
+ 14493 112
+ 14491 14626
* 14627 3494
= 14628 1
+ 64 14469
+ 14630 14487
+ 14491 14492
+ 14632 1
+ 14491 14514
= 14633 14634
spec 14616 14469 14617
spec 14635 14487 14636
* 64 7198
* 14623 7198
+ 14638 14639
* 14491 3494
* 14626 3494
+ 14641 14642
= 14643 1
+ 14630 14639
+ 14632 14642
= 14646 14633
= 14642 1
+ 14471 14473
+ 14649 14474
+ 14493 14495
+ 14651 1
+ 14493 14528
= 14652 14653
spec 14586 14473 14587
spec 14654 14474 14655
* 14471 7198
* 17 7198
+ 14657 14658
* 14493 3494
* 112 3494
+ 14660 14661
= 14662 1
+ 14649 14658
+ 14651 14661
= 14665 14652
= 14661 1
+ 13875 14470
+ 3833 4938
= 14669 14544
spec 53 17 1970
refl 14668
law 14672
subst 14670 13875 17 14671 14673
* 112 289
+ 3833 311
= 14675 14676
* 127 8
+ 5719 3852
= 14678 14679
all 14680
spec 74 17 1970
spec 14681 51 14682
spec 14677 112 14683
subst 14667 14668 14474 14674 14684
refl 14664
law 14686
subst 14666 14658 14474 14685 14687
+ 1 14661
= 14662 14689
= 14660 1
* 14471 51
* 14471 112
+ 14692 14693
* 14493 51
* 14493 127
+ 14695 14696
= 14697 1
+ 14471 14693
+ 14493 14696
= 14700 14521
= 14696 1
* 14470 112
* 1 14703
* 4938 127
* 5 14705
= 14706 59
* 4938 1
* 112 3852
= 14708 14709
all 7142
spec 86 17 1970
spec 14711 112 14712
spec 14710 112 14713
refl 14704
law 14715
subst 14707 14703 14472 14714 14716
* 14493 1
* 5 14708
= 14718 14719
spec 85 14470 3279
spec 14720 112 14721
subst 14702 14704 14473 14717 14722
refl 14699
law 14724
subst 14701 14693 14473 14723 14725
+ 1 14696
= 14697 14727
spec 53 14471 1970
refl 14694
law 14730
subst 14728 14692 14471 14729 14731
subst 14698 14699 14649 14726 14732
* 14493 289
+ 14695 14718
= 14734 14735
* 14581 8
* 14581 5
* 14581 1
+ 14738 14739
= 14737 14740
all 14741
spec 74 14471 1970
spec 14742 51 14743
spec 14736 112 14744
subst 14691 14694 14649 14733 14745
refl 14659
law 14747
subst 14690 14657 14649 14746 14748
subst 14663 14664 14650 14688 14749
* 14626 1
+ 14718 311
= 14751 14752
* 14582 1
+ 14739 59
= 14754 14755
all 14756
spec 80 14471 1970
spec 14757 17 14758
spec 14753 7198 14759
subst 14648 14659 14650 14750 14760
subst 14648 14650 14487 14656 14761
refl 14645
law 14763
subst 14647 14639 14487 14762 14764
+ 1 14642
= 14643 14766
= 14641 1
* 64 51
* 64 112
+ 14769 14770
* 14491 51
* 14491 127
+ 14772 14773
= 14774 1
+ 64 14770
+ 14491 14773
= 14777 14507
* 14491 1
* 5 70
= 14779 14780
spec 85 5 3279
spec 14781 112 14782
refl 14776
law 14784
subst 14778 14770 14469 14783 14785
+ 1 14773
= 14774 14787
spec 53 64 1970
refl 14771
law 14790
subst 14788 14769 64 14789 14791
subst 14775 14776 14630 14786 14792
* 14491 289
+ 14772 14779
= 14794 14795
* 14470 8
* 14470 5
* 14470 1
+ 14798 14799
= 14797 14800
all 14801
spec 74 64 1970
spec 14802 51 14803
spec 14796 112 14804
subst 14768 14771 14630 14793 14805
refl 14640
law 14807
subst 14767 14638 14630 14806 14808
subst 14644 14645 14631 14765 14809
* 14627 1
+ 14779 14751
= 14811 14812
* 14538 1
+ 14799 59
= 14814 14815
all 14816
spec 80 64 1970
spec 14817 14623 14818
spec 14813 7198 14819
subst 14629 14640 14631 14810 14820
subst 14629 14631 14489 14637 14821
* 14624 356
* 14627 618
= 14824 14811
refl 14823
law 14826
subst 14825 356 7198 7927 14827
* 1 618
= 14482 14829
= 14481 1
+ 64 14471
+ 14832 17
+ 14491 14493
+ 14834 1
+ 14491 14521
= 14835 14836
spec 14616 14471 14617
spec 14837 17 14838
= 14481 2065
= 14480 1
* 1 14531
* 5 25
+ 14491 59
= 14843 14844
spec 73 5 4723
spec 14845 14470 14846
= 14480 59
= 14465 1
= 14465 42
spec 7133 17 7134
refl 502
law 14852
subst 14850 406 14470 14851 14853
subst 14849 14538 14531 14547 14854
refl 505
law 14856
subst 14848 502 14531 14855 14857
subst 14841 14842 14832 14847 14858
refl 506
law 14860
subst 14840 505 14832 14859 14861
subst 14831 14833 14624 14839 14862
refl 507
law 14864
subst 14830 506 14624 14863 14865
subst 14622 14823 14625 14828 14866
subst 14622 14625 14489 14822 14867
refl 508
law 14869
subst 14621 507 14489 14868 14870
subst 14485 14490 14479 14620 14871
subst 14484 508 14479 14872 14870
+ 14473 14531
+ 14471 14874
+ 14469 14875
+ 64 14876
+ 17 14877
+ 17 4938
+ 14495 14879
+ 14493 14880
+ 14492 14881
+ 14491 14882
+ 112 14883
= 14884 1
+ 17 14876
+ 64 14886
+ 112 14882
+ 14491 14888
= 14889 14507
= 14888 1
+ 17 14875
+ 14469 14892
+ 112 14881
+ 14492 14894
= 14895 14514
= 14894 1
+ 17 14874
+ 14471 14898
+ 112 14880
+ 14493 14900
= 14901 14521
= 14900 1
+ 14473 14532
+ 112 14879
+ 14495 14905
= 14906 14528
refl 14904
law 14908
subst 14907 14532 14475 14537 14909
+ 112 14528
+ 14495 113
= 14911 14912
spec 7238 14473 7239
spec 14913 14531 14914
subst 14903 14904 14476 14910 14915
refl 14899
law 14917
subst 14902 14898 14476 14916 14918
+ 112 14521
+ 14493 113
= 14920 14921
spec 7238 14471 7239
spec 14922 14874 14923
subst 14897 14899 14477 14919 14924
refl 14893
law 14926
subst 14896 14892 14477 14925 14927
+ 112 14514
+ 14492 113
= 14929 14930
spec 7238 14469 7239
spec 14931 14875 14932
subst 14891 14893 14478 14928 14933
refl 14887
law 14935
subst 14890 14886 14478 14934 14936
+ 112 14507
+ 14491 113
= 14938 14939
spec 7238 64 7239
spec 14940 14876 14941
subst 14885 14887 14479 14937 14942
= 14467 113
= 14466 1
+ 1 1015
+ 51 14946
* 14947 14531
+ 5 5616
+ 51 14949
* 14950 14879
= 14951 1
+ 14469 14649
+ 64 14953
+ 14531 14954
+ 14492 14651
+ 14491 14956
+ 14879 14957
= 14958 1
+ 14473 14470
+ 14471 14960
+ 14469 14961
+ 64 14962
+ 5 14963
+ 14495 4938
+ 14493 14965
+ 14492 14966
+ 14491 14967
+ 17 14968
= 14969 1
+ 5 14962
+ 64 14971
+ 17 14967
+ 14491 14973
= 14974 14507
= 14973 1
+ 5 14961
+ 14469 14977
+ 17 14966
+ 14492 14979
= 14980 14514
= 14979 1
+ 5 14960
+ 14471 14983
+ 17 14965
+ 14493 14985
= 14986 14521
+ 17 14528
+ 14495 25
= 14988 14989
spec 14104 14473 14105
spec 14990 14470 14991
refl 14984
law 14993
subst 14987 14983 14874 14992 14994
+ 17 14521
+ 14493 25
= 14996 14997
spec 14104 14471 14105
spec 14998 14960 14999
subst 14982 14984 14875 14995 15000
refl 14978
law 15002
subst 14981 14977 14875 15001 15003
+ 17 14514
+ 14492 25
= 15005 15006
spec 14104 14469 14105
spec 15007 14961 15008
subst 14976 14978 14876 15004 15009
refl 14972
law 15011
subst 14975 14971 14876 15010 15012
+ 17 14507
+ 14491 25
= 15014 15015
spec 14104 64 14105
spec 15016 14962 15017
subst 14970 14972 14877 15013 15018
+ 14470 14954
+ 5 15020
+ 4938 14957
+ 17 15022
= 15023 25
= 15022 1
+ 14470 14953
+ 64 15026
+ 4938 14956
+ 14491 15028
= 15029 14507
= 15028 1
+ 14470 14649
+ 14469 15032
+ 4938 14651
+ 14492 15034
= 15035 14514
= 15034 1
+ 14470 14473
+ 14471 15038
+ 4938 14495
+ 14493 15040
= 15041 14521
spec 14545 14473 14546
refl 15039
law 15044
subst 15042 15038 14960 15043 15045
+ 4938 14521
+ 14493 14543
= 15047 15048
+ 13706 8
+ 13706 1
+ 5 15051
= 15050 15052
all 15053
spec 34 14470 1970
spec 15054 14471 15055
spec 15049 14473 15056
subst 15037 15039 14961 15046 15057
refl 15033
law 15059
subst 15036 15032 14961 15058 15060
+ 4938 14514
+ 14492 14543
= 15062 15063
spec 15054 14469 15055
spec 15064 14649 15065
subst 15031 15033 14962 15061 15066
refl 15027
law 15068
subst 15030 15026 14962 15067 15069
+ 4938 14507
+ 14491 14543
= 15071 15072
spec 15054 64 15055
spec 15073 14953 15074
subst 15025 15027 14963 15070 15075
refl 15021
law 15077
subst 15024 15020 14963 15076 15078
+ 14879 1
+ 17 14543
= 15080 15081
spec 13780 14470 13781
spec 15082 14954 15083
subst 14959 15021 14964 15079 15084
subst 14959 14964 14877 15019 15085
* 51 14531
* 14946 14531
+ 15087 15088
* 51 14879
* 14949 14879
+ 15090 15091
= 15092 1
+ 14531 15088
+ 14879 15091
= 15095 15080
= 15091 1
+ 14469 14473
+ 14832 15098
+ 14492 14495
+ 14834 15100
= 15101 1
+ 14471 15098
+ 64 15103
+ 14493 15100
+ 14491 15105
= 15106 14507
+ 14493 14514
+ 14492 14521
= 15108 15109
+ 14581 1
+ 5 15111
= 14584 15112
all 15113
spec 34 14471 1970
spec 15114 14469 15115
spec 15110 14473 15116
refl 15104
law 15118
subst 15107 15103 14953 15117 15119
spec 14837 15098 14838
subst 15102 15104 14954 15120 15121
* 1015 14531
+ 14842 15123
* 5 14879
* 5616 14879
+ 15125 15126
= 15127 1
+ 14832 15123
+ 14834 15126
= 15130 14835
= 15126 1
* 1015 5
* 1015 14470
+ 15133 15134
* 5616 17
* 5616 4938
+ 15136 15137
= 15138 1
+ 14469 15134
+ 14492 15137
= 15141 14514
= 15137 1
* 112 14470
* 1 15144
* 127 4938
* 5 15146
= 15147 59
= 15146 1
* 406 112
* 6833 127
= 15151 7132
refl 15150
law 15153
subst 15152 406 14470 14851 15154
= 1 15151
* 6833 1
* 127 311
= 15157 15158
spec 7146 17 7147
spec 15159 112 15160
subst 15156 15150 15144 15161 15154
subst 15149 15150 14703 15155 15162
subst 15149 14703 14472 14714 15163
refl 15145
law 15165
subst 15148 15144 14472 15164 15166
spec 7128 14470 7129
subst 15143 15145 14473 15167 15168
refl 15140
law 15170
subst 15142 15134 14473 15169 15171
+ 1 15137
= 15138 15173
= 15136 1
* 1 148
* 5 146
= 15177 59
refl 15176
law 15179
subst 15178 148 1644 7744 15180
spec 7128 5 7129
subst 15175 15176 14469 15181 15182
refl 15135
law 15184
subst 15174 15133 14469 15183 15185
subst 15139 15140 15098 15172 15186
* 5616 25
+ 15136 7126
= 15188 15189
* 5591 8
* 5591 5
* 5591 1
+ 15192 15193
= 15191 15194
all 15195
spec 74 1015 1970
spec 15196 5 15197
spec 15190 14470 15198
subst 15132 15135 15098 15187 15199
refl 15129
law 15201
subst 15131 15123 15098 15200 15202
+ 1 15126
= 15127 15204
refl 15124
law 15206
subst 15205 14842 14832 14847 15207
subst 15128 15129 15099 15203 15208
* 14949 1
+ 59 7126
= 15210 15211
spec 79 1015 13945
spec 15212 14531 15213
subst 15097 15124 15099 15209 15214
subst 15097 15099 14954 15122 15215
refl 15094
law 15217
subst 15096 15088 14954 15216 15218
+ 1 15091
= 15092 15220
= 15090 1
* 51 14470
+ 218 15223
* 51 4938
+ 5620 15225
= 15226 1
+ 5 15223
+ 17 15225
= 15229 25
spec 56 14470 1970
refl 15228
law 15232
subst 15230 15223 14470 15231 15233
+ 1 15225
= 15226 15235
refl 15224
law 15237
subst 15236 218 5 5673 15238
subst 15227 15228 14531 15234 15239
* 51 25
+ 5620 55
= 15241 15242
spec 2559 5 2560
spec 15243 14470 15244
subst 15222 15224 14531 15240 15245
refl 15089
law 15247
subst 15221 15087 14531 15246 15248
subst 15093 15094 14955 15219 15249
* 14950 1
+ 55 15210
= 15251 15252
spec 2574 14946 2575
spec 15253 14531 15254
subst 14952 15089 14955 15250 15255
subst 14952 14955 14877 15086 15256
* 14947 502
* 14950 14465
= 15259 15251
refl 15258
law 15261
subst 15260 502 14531 14855 15262
* 1 14465
= 14466 15264
= 723 1
+ 14946 51
+ 14949 51
= 15268 1
+ 51 1015
+ 1 15270
spec 4627 1015 4629
+ 1015 51
+ 1 15273
+ 5616 51
+ 5 15275
= 15276 8
+ 5616 1
+ 1 5616
= 15278 15279
spec 15 1015 1970
spec 15280 51 15281
refl 15274
law 15283
subst 15277 15273 15270 15282 15284
+ 14949 1
+ 5 15278
= 15286 15287
spec 22 1015 4644
spec 15288 51 15289
subst 15269 15274 15271 15285 15290
subst 15269 15271 14947 15272 15291
s 14946
= 1 15268
+ 14946 0
s 15295
+ 14949 0
s 15297
= 15298 193
add0 14946
law 15300
refl 15296
law 15302
subst 15299 15295 14946 15301 15303
addS 14946 0
law 15305
subst 15269 15296 15293 15304 15306
refl 15267
law 15308
subst 15294 15267 15293 15307 15309
= 723 193
= 625 1
* 7198 1
* 3494 5
= 15314 1
+ 55 311
+ 218 5719
= 15317 1
+ 1 311
+ 5 5719
= 15320 8
refl 15319
law 15322
subst 15321 311 1015 7135 15323
+ 1 5719
= 15317 15325
refl 15316
law 15327
subst 15326 55 1 4658 15328
subst 15318 15319 14946 15324 15329
spec 7901 1 7902
subst 15315 15316 14946 15330 15331
= 625 64
refl 361
law 15334
subst 15333 356 7198 7927 15335
subst 15312 15313 14946 15332 15336
refl 501
law 15338
subst 15311 361 14946 15337 15339
subst 15266 15293 15267 15310 15340
subst 15266 15267 14947 15292 15341
refl 503
law 15343
subst 15265 501 14947 15342 15344
subst 14945 15258 14948 15263 15345
subst 14945 14948 14877 15257 15346
refl 504
law 15348
subst 14944 503 14877 15347 15349
subst 14468 14878 14479 14943 15350
subst 14468 14479 508 14873 15351
gen 15352
gen 15353
gen 15354
gen 15355
mp 513 14464 15356
intro 15357
imp 480 13245
all 15359
imp 15360 89
all 15361
imp 15362 89
imp 204 15363
all 15364
spec 15364 1 1970
spec 92 1 1970
mp 92 15366 15367
intro 15368
imp 360 13245
all 15370
imp 15371 89
all 15372
imp 15373 89
imp 436 15374
imp 15364 15375
all 15376
= 7 0
imp 15378 89
all 15379
imp 15380 89
imp 15381 491
all 15382
imp 15383 89
all 15384
imp 15385 89
imp 97 15386
ind 15364
* 6 112
s 15389
* 15390 1
* 238 0
s 15392
= 15391 15393
imp 15394 89
all 15395
imp 15396 89
imp 15381 15397
all 15398
spec 15384 0 1970
spec 181 1 1970
imp 97 186
imp 236 15402
imp 108 5084
imp 5429 15404
all 15405
spec 125 193 1970
spec 15406 0 15407
spec 15403 1 15408
mp 15381 15409 1970
mp 97 15410 3091
mp 180 15401 15411
intro 15412
dne 15413
intro 15414
gen 15415
mp 15399 15400 15416
intro 15417
intro 15418
mp 15387 15388 15419
spec 12454 5 12455
mp 102 15421 12457
mp 436 15422 1970
mp 204 1970 15423
= 7 618
imp 15425 89
all 15426
imp 15427 89
* 11939 17
s 15429
= 13255 15430
imp 15431 89
all 15432
imp 15433 89
imp 15428 15434
all 15435
imp 15436 89
all 15437
imp 15438 89
* 441 5
= 15440 13455
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
= 113 112
imp 15447 89
all 15448
imp 15449 89
* 571 5
= 15451 13466
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 13236 15458
imp 13394 15459
imp 11937 15460
imp 1401 15461
imp 5179 11983
imp 302 15463
all 15464
* 742 5
s 13491
= 15466 15467
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 436 15474
imp 12064 15475
imp 15465 15476
imp 2184 15477
all 15478
= 59 747
imp 15480 89
all 15481
imp 15482 89
imp 421 15483
imp 302 15484
all 15485
* 775 5
* 11247 1
s 15488
= 15487 15489
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 436 15496
imp 432 15497
imp 15486 15498
imp 2297 15499
all 15500
all 15501
spec 457 112 1970
spec 15502 17 15503
spec 15479 17 15504
spec 15462 5 15505
mp 417 15506 1970
mp 428 15507 1970
spec 92 17 1970
mp 15450 15508 15509
mp 797 15510 1970
= 7 620
imp 15512 89
all 15513
imp 15514 89
* 13596 17
s 15516
= 13624 15517
imp 15518 89
all 15519
imp 15520 89
imp 15515 15521
all 15522
imp 15523 89
all 15524
imp 15525 89
= 7 846
imp 15527 89
all 15528
imp 15529 89
* 12207 1
* 12238 17
s 15532
= 15531 15533
imp 15534 89
all 15535
imp 15536 89
imp 15530 15537
all 15538
imp 15539 89
all 15540
imp 15541 89
* 127 15517
+ 15543 17
* 13596 15544
s 15545
= 13624 15546
imp 15547 89
all 15548
imp 15549 89
imp 15515 15550
all 15551
* 17 13455
+ 15553 1
spec 15540 15554 1970
* 775 1
= 15556 5
imp 15557 89
all 15558
imp 15559 89
s 13698
* 13304 15561
* 112 15561
+ 15563 5
* 11939 15564
s 15565
= 1 15546
* 13596 1
s 15568
* 127 15569
+ 15570 1
* 13596 15571
s 15572
* 13598 15569
= 15573 15574
* 12238 1
s 15576
* 5 15577
+ 15578 1
* 12238 15579
s 15580
* 12238 5
s 15582
* 15583 15577
= 15581 15584
all 15585
spec 468 11939 1970
spec 15586 112 15587
spec 15575 5 15588
refl 15566
law 15590
subst 15567 15566 15562 15589 15591
imp 2426 89
* 13598 15517
= 13624 15594
imp 15595 89
all 15596
imp 15597 89
* 12238 252
s 15599
= 15556 15600
imp 15601 89
all 15602
imp 15603 89
* 15600 5
= 15556 15605
imp 15606 89
all 15607
imp 15608 89
imp 15604 15609
= 13548 17
imp 15611 89
all 15612
imp 15613 89
= 13548 69
imp 15615 89
all 15616
imp 15617 89
imp 15614 15618
all 15619
* 193 569
s 15621
spec 322 15622 1970
spec 15620 13304 15623
spec 15610 15561 15624
= 7 252
imp 15626 89
all 15627
imp 15628 89
= 15531 15600
imp 15630 89
all 15631
imp 15632 89
imp 5433 15633
spec 15634 1 1970
spec 209 127 13190
spec 325 1 1970
spec 324 127 15637
mp 15515 15638 1970
mp 4982 15636 15639
mp 15593 15640 1970
mp 15629 15635 15641
mp 13628 15625 15642
mp 15598 1970 15643
intro 15644
* 12238 112
s 15646
* 15600 15647
= 15531 15648
imp 15649 89
all 15650
imp 15651 89
subst 5001 1 127 1970 6228
* 846 747
s 15654
* 15655 1
= 15656 5
imp 15657 89
all 15658
imp 15659 89
* 15561 13304
= 1 15594
* 13598 1
* 1 13598
= 15663 15664
spec 66 13304 1970
spec 15665 15561 15666
refl 15562
law 15668
subst 15662 15562 15661 15667 15669
* 11217 1
= 15671 15517
imp 15672 89
all 15673
imp 15674 89
= 15656 15647
imp 15676 89
all 15677
imp 15678 89
* 15647 5
= 15656 15680
imp 15681 89
all 15682
imp 15683 89
imp 15679 15684
* 1480 780
s 15686
* 15687 1
= 15688 17
imp 15689 89
all 15690
imp 15691 89
= 15688 69
imp 15693 89
all 15694
imp 15695 89
imp 15692 15696
all 15697
spec 322 11188 1970
spec 15698 15561 15699
spec 15685 13304 15700
* 11188 17
= 15702 15561
spec 15673 17 1970
mp 15703 15704 1970
intro 15705
mp 15675 15701 15706
subst 15660 15661 15562 15670 15707
subst 15652 127 1 15653 15708
mp 15598 1970 15709
intro 15710
mp 15593 15645 15711
intro 15712
dne 15713
subst 15560 15562 15566 15592 15714
intro 15715
gen 15716
mp 15552 15555 15717
intro 15718
mp 15542 1970 15719
intro 15720
gen 15721
mp 15443 1970 15722
intro 15723
dne 15724
mp 15526 1970 15725
intro 15726
gen 15727
mp 15446 15511 15728
intro 15729
dne 15730
mp 15439 1970 15731
intro 15732
gen 15733
mp 15362 15424 15734
intro 15735
dne 15736
intro 15737
intro 15738
gen 15739
mp 15377 15420 15740
mp 15365 15369 15741
intro 15742
intro 15743
gen 15744
gen 15745
mp 500 15358 15746
intro 15747
* 17 7699
+ 15749 5
* 112 15750
s 15751
= 15752 1
* 5 1730
* 1 15754
+ 7905 14491
+ 15755 15756
+ 51 15757
s 406
* 15759 7699
= 1 15760
= 15760 1
+ 51 14491
+ 51 7905
* 15763 15764
+ 51 14470
* 15766 7733
= 15767 1
+ 15755 14491
+ 15764 15769
* 5 14472
+ 15771 14470
+ 7733 15772
= 15773 1
+ 7905 15769
+ 51 15775
+ 1644 15772
+ 51 15777
= 15778 289
+ 15771 1
+ 1644 15780
+ 1644 1
+ 15771 15782
= 15781 15783
+ 7737 8
+ 5 7738
= 15785 15786
all 15787
spec 34 7905 1970
spec 15788 15755 15789
spec 15784 14491 15790
refl 15776
law 15792
subst 15779 15775 15757 15791 15793
+ 7733 1
+ 51 15782
= 15795 15796
spec 2471 7905 2472
spec 15797 15769 15798
subst 15774 15776 15758 15794 15799
* 51 15764
* 14491 15764
+ 15801 15802
* 51 7733
* 14470 7733
+ 15804 15805
= 15806 1
+ 15764 15802
+ 7733 15805
= 15809 15795
= 15805 1
+ 14491 15755
+ 14470 1
+ 1 14470
= 15813 15814
spec 15 14491 1970
spec 15815 15755 15816
* 14491 7905
+ 14772 15818
* 14470 51
* 14470 1644
+ 15820 15821
= 15822 1
+ 14491 15818
+ 14470 15821
= 15825 15813
= 15821 1
* 5 2726
* 5 1909
* 17 15829
= 15830 1
* 64 1730
spec 14781 1730 14782
* 59 1730
* 69 1909
* 1 1909
= 15835 15836
= 70 7905
spec 66 5 1970
spec 15838 1 15839
refl 15834
law 15841
subst 15837 59 64 15840 15842
= 1 15835
spec 2500 1 2501
spec 84 1730 15845
subst 15844 15834 15828 15846 15842
subst 15831 15834 15832 15843 15847
subst 15831 15832 15755 15833 15848
* 17 7905
* 5 15850
* 112 1644
* 17 15852
= 15853 70
= 15852 1
* 7905 17
* 1644 1
* 5 311
= 15857 15858
spec 85 17 3279
spec 15859 17 15860
* 70 17
* 148 112
= 15863 1015
= 311 1015
spec 66 17 1970
spec 15865 1 15866
refl 15862
law 15868
subst 15864 70 7905 15867 15869
= 1 15863
spec 14711 1 14712
spec 2499 17 15872
subst 15871 15862 15850 15873 15869
subst 15855 15862 15856 15870 15874
subst 15855 15856 2726 15861 15875
refl 15851
law 15877
subst 15854 15850 2726 15876 15878
* 17 311
= 14799 15880
spec 2500 17 2501
spec 15881 7905 15882
subst 15827 15851 15828 15879 15883
subst 15827 15828 15755 15849 15884
refl 15824
law 15886
subst 15826 15818 15755 15885 15887
+ 1 15821
= 15822 15889
spec 53 14491 1970
refl 15819
law 15892
subst 15890 14772 14491 15891 15893
subst 15823 15824 15812 15888 15894
* 14470 289
+ 15820 14799
= 15896 15897
* 4938 8
* 4938 5
+ 15900 14708
= 15899 15901
all 15902
spec 74 14491 1970
spec 15903 51 15904
spec 15898 7905 15905
subst 15811 15819 15812 15895 15906
subst 15811 15812 15769 15817 15907
refl 15808
law 15909
subst 15810 15802 15769 15908 15910
+ 1 15805
= 15806 15912
= 15804 1
* 51 7905
+ 2533 15915
* 51 1644
+ 2533 15917
= 15918 1
+ 51 15915
+ 51 15917
= 15921 289
spec 56 7905 1970
refl 15920
law 15924
subst 15922 15915 7905 15923 15925
+ 1 15917
= 15918 15927
refl 15916
law 15929
subst 15928 2533 51 2548 15930
subst 15919 15920 15764 15926 15931
spec 2555 7905 2561
subst 15914 15916 15764 15932 15933
refl 15803
law 15935
subst 15913 15801 15764 15934 15936
subst 15807 15808 15770 15911 15937
* 15766 1
+ 55 14799
= 15939 15940
spec 2574 14491 2575
spec 15941 15764 15942
subst 15768 15803 15770 15938 15943
subst 15768 15770 15758 15800 15944
* 15763 459
* 15766 7699
= 15947 15939
= 7699 1
+ 7905 51
+ 1 1644
= 15782 15951
spec 15 7905 1970
spec 15952 51 15953
s 7905
= 1 7736
= 7736 1
+ 7905 0
s 15958
= 7755 193
add0 7905
law 15961
refl 15959
law 15963
subst 15960 15958 7905 15962 15964
addS 7905 0
law 15966
subst 15957 15959 15955 15965 15967
refl 15950
law 15969
subst 15956 15950 15955 15968 15970
= 7699 193
refl 459
law 15973
subst 15972 70 7905 15867 15974
subst 15949 15955 15950 15971 15975
subst 15949 15950 15764 15954 15976
refl 15946
law 15978
subst 15948 459 15764 15977 15979
* 1 7699
= 15760 15981
= 15759 1
+ 14491 51
spec 15815 51 15816
s 14491
+ 14470 51
= 1 15987
= 15987 1
+ 14491 0
s 15990
+ 14470 0
s 15992
= 15993 193
add0 14491
law 15995
refl 15991
law 15997
subst 15994 15990 14491 15996 15998
addS 14491 0
law 16000
subst 15989 15991 15986 15999 16001
refl 15984
law 16003
subst 15988 15984 15986 16002 16004
= 15759 193
spec 15865 5 15866
refl 464
law 16008
subst 16006 69 14491 16007 16009
subst 15983 15986 15984 16005 16010
subst 15983 15984 15763 15985 16011
refl 465
law 16013
subst 15982 464 15763 16012 16014
subst 15762 15946 15765 15980 16015
subst 15762 15765 15758 15945 16016
subst 15761 465 15758 16017 16014
+ 15757 51
+ 1644 14470
+ 15771 16020
+ 16021 51
= 16022 1
+ 51 15756
+ 15755 16024
+ 15771 289
+ 51 15780
= 16026 16027
* 17 14494
+ 16029 8
+ 16029 1
+ 5 16031
= 16030 16032
all 16033
spec 34 15755 1970
spec 16034 51 16035
spec 16028 15756 16036
+ 15756 51
+ 15755 16038
+ 16020 51
+ 15771 16040
= 16041 15780
= 16040 1
+ 7905 15763
+ 1644 289
= 16045 15796
spec 15788 51 15789
spec 16046 14491 16047
+ 7905 15984
+ 1644 15987
= 16050 15782
refl 16049
law 16052
subst 16051 15984 15763 15985 16053
+ 16020 1
+ 1644 15813
= 16055 16056
+ 7737 5
+ 16058 1
= 16059 15785
all 16060
spec 23 7905 1970
spec 16061 14491 16062
spec 16057 51 16063
subst 16043 16049 16044 16054 16064
subst 16043 16044 16024 16048 16065
refl 16039
law 16067
subst 16042 16038 16024 16066 16068
+ 16021 1
+ 15771 16055
= 16070 16071
+ 16029 5
+ 16073 1
= 16074 16030
all 16075
spec 23 15755 1970
spec 16076 15756 16077
spec 16072 51 16078
subst 16023 16039 16025 16069 16079
subst 16023 16025 15758 16037 16080
s 15757
= 1 16022
+ 15757 0
s 16084
+ 16021 0
s 16086
= 16087 193
add0 15757
law 16089
refl 16085
law 16091
subst 16088 16084 15757 16090 16092
addS 15757 0
law 16094
subst 16023 16085 16082 16093 16095
refl 16019
law 16097
subst 16083 16019 16082 16096 16098
= 15752 193
= 15751 1
* 1 14491
+ 16102 5
+ 1 16103
* 17 16104
* 5 14470
+ 16106 17
+ 5 16107
* 112 16108
= 16109 1
* 17 16103
+ 70 16111
* 112 16107
+ 148 16113
= 16114 1
+ 7905 16111
+ 1644 16113
= 16117 15782
= 16113 1
* 17 16102
+ 16120 69
* 112 16106
+ 16122 406
= 16123 1
+ 15755 69
+ 15771 406
= 16126 15780
refl 16125
law 16128
subst 16127 69 14491 16007 16129
+ 1 406
= 16123 16131
= 16122 1
* 17 14491
* 1 16134
* 5 15144
= 16136 59
= 15144 1
* 14491 17
spec 15881 17 15882
* 69 17
= 15150 1015
refl 16141
law 16143
subst 16142 69 14491 16007 16144
= 1 15150
* 406 1
* 112 70
= 16147 16148
spec 14711 5 14712
spec 16149 17 16150
subst 16146 16141 16134 16151 16144
subst 16138 16141 16139 16145 16152
subst 16138 16139 15754 16140 16153
refl 16135
law 16155
subst 16137 16134 15754 16154 16156
* 7905 14491
spec 15859 14491 15860
* 70 14491
* 148 14470
= 16161 14471
refl 16160
law 16163
subst 16162 70 7905 15867 16164
= 1 16161
spec 2499 14491 15872
subst 16166 16160 16120 16167 16164
subst 16133 16160 16158 16165 16168
subst 16133 16158 16135 16159 16169
subst 16133 16135 15755 16157 16170
refl 16121
law 16172
subst 16132 16120 15755 16171 16173
subst 16124 16125 15769 16130 16174
+ 16106 1
* 112 16176
+ 16122 311
= 16177 16178
spec 14681 16102 14682
spec 16179 5 16180
subst 16119 16121 15769 16175 16181
refl 16116
law 16183
subst 16118 16111 15769 16182 16184
+ 1 16113
= 16114 16186
refl 16112
law 16188
subst 16187 70 7905 15867 16189
subst 16115 16116 15775 16185 16190
spec 14681 1 14682
spec 13888 16103 16192
subst 16110 16112 15775 16191 16193
subst 16110 15775 15757 15791 16194
= 15751 311
= 15750 1
+ 16103 1
+ 16107 5
= 16199 1
+ 16102 13
+ 16106 8
+ 5 16176
= 16202 16203
* 17 4938
+ 16205 8
+ 16205 1
+ 5 16207
= 16206 16208
all 16209
spec 34 16102 1970
spec 16210 1 16211
spec 16204 5 16212
+ 16102 8
+ 16106 18
= 16215 16176
refl 16214
law 16217
subst 16216 8 13 14062 16218
+ 16107 1
+ 16106 25
= 16220 16221
+ 16205 5
+ 16223 1
= 16224 16206
all 16225
spec 23 16102 1970
spec 16226 5 16227
spec 16222 1 16228
subst 16200 16214 16201 16219 16229
subst 16200 16201 16104 16213 16230
= 15750 13
= 15749 1
* 5 15764
* 17 7733
= 16235 1
+ 5 16102
spec 5653 16102 5654
* 5 7905
+ 4704 16239
* 17 1644
+ 13875 16241
= 16242 1
+ 5 16239
+ 17 16241
= 16245 25
= 16241 1
* 64 17
spec 14781 17 14782
* 59 17
* 69 112
= 16251 1015
refl 16250
law 16253
subst 16252 59 64 15840 16254
= 1 16251
spec 84 17 15845
subst 16256 16250 16239 16257 16254
subst 16247 16250 16248 16255 16258
subst 16247 16248 16102 16249 16259
refl 16244
law 16261
subst 16246 16239 16102 16260 16262
+ 1 16241
= 16242 16264
refl 16240
law 16266
subst 16265 4704 5 6926 16267
subst 16243 16244 16237 16263 16268
spec 13904 7905 13905
subst 16236 16240 16237 16269 16270
subst 16236 16237 16103 16238 16271
= 15749 70
refl 460
law 16274
subst 16273 459 15764 15977 16275
subst 16233 16234 16103 16272 16276
refl 461
law 16278
subst 16232 460 16103 16277 16279
subst 16197 16198 16104 16231 16280
refl 462
law 16282
subst 16196 461 16104 16281 16283
subst 16101 16105 15757 16195 16284
refl 463
law 16286
subst 16100 462 15757 16285 16287
subst 15753 16082 16019 16099 16288
subst 15753 16019 15758 16081 16289
subst 15753 15758 465 16018 16290
gen 16291
gen 16292
gen 16293
mp 469 15748 16294
intro 16295
* 10573 5
* 11188 1
s 16298
= 16297 16299
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
= 58 252
imp 16307 89
all 16308
spec 11936 193 1970
spec 293 1 1970
mp 293 16310 16311
imp 692 186
imp 11796 16313
spec 15406 17 15407
spec 16314 112 16315
+ 193 5
= 16317 17
spec 478 5 1970
+ 6 17
= 16320 1
+ 51 13
+ 168 5
= 1 16323
= 16323 1
+ 3495 5
= 16326 1
+ 51 18
= 16328 289
refl 2469
law 16330
subst 16329 8 13 14062 16331
+ 3495 1
+ 51 25
= 16333 16334
spec 2471 5 2472
spec 16335 1 16336
subst 16327 2469 16322 16332 16337
= 16323 13
refl 7
law 16340
subst 16339 6 1889 5680 16341
subst 16325 2468 16322 16338 16342
subst 16324 7 16322 16343 16341
+ 289 5
spec 2471 1 2472
spec 2470 5 16346
= 16320 42
= 1 4633
= 4633 1
+ 1 0
s 16351
= 5659 193
add0 1
law 16354
refl 16352
law 16356
subst 16353 16351 1 16355 16357
addS 1 0
law 16359
subst 16350 16352 193 16358 16360
refl 4631
law 16362
subst 16349 4631 193 16361 16363
subst 3491 4631 289 4637 16364
refl 16317
law 16366
subst 16348 193 289 16365 16367
subst 16321 16345 16322 16347 16368
subst 16321 16322 7 16344 16369
subst 16321 7 17 1970 16370
mp 16318 16319 16371
intro 16372
mp 480 16316 16373
mp 4978 16374 1970
mp 13236 16312 16375
* 12085 5
s 15671
= 16377 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
* 10573 1
* 10572 10572
* 10572 16387
s 16388
= 16386 16389
imp 16390 89
all 16391
= 289 10572
imp 16393 89
all 16394
imp 16395 89
spec 404 437 1970
= 289 625
imp 16398 89
all 16399
imp 16400 89
imp 302 16401
imp 13402 16402
spec 309 168 1970
spec 16403 252 16404
mp 13398 16405 13433
mp 2184 16406 1970
mp 16396 16397 16407
* 620 747
s 16409
* 16410 5
s 15656
= 16411 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
* 618 12084
* 7662 16420
+ 16421 5
* 12085 16422
= 16423 16378
imp 16424 89
all 16425
imp 16426 89
* 356 10572
* 3667 16428
+ 16429 1
spec 16417 16430 1970
* 10573 16430
* 11188 16429
s 16433
= 16432 16434
spec 16425 16429 1970
= 16423 1
* 10573 16429
+ 16438 16386
* 12085 16421
+ 16440 16377
= 16441 1
+ 16438 16389
* 12084 12084
* 12084 16444
s 16445
+ 16440 16446
= 16447 1
* 570 16429
s 16449
+ 16438 16450
* 11126 16421
s 16452
+ 16440 16453
= 16454 1
+ 10573 570
* 16456 16429
s 16457
+ 12085 11126
* 16459 16421
s 16460
* 1 16421
s 16462
= 16461 16463
= 1 11217
= 11217 1
+ 356 168
* 16467 569
s 16468
+ 618 356
* 16470 576
s 16471
= 16472 1
+ 10572 570
s 16474
= 1 16459
+ 12085 1
+ 12084 1
s 16478
= 16477 16479
spec 11 10572 1970
spec 16480 570 16481
refl 16456
law 16483
subst 16476 16456 16475 16482 16484
= 16472 193
* 16470 1
+ 628 361
= 16487 16488
+ 620 5
* 16490 1
+ 12678 59
= 16491 16492
all 16493
spec 80 356 1970
spec 16494 168 16495
spec 16489 569 16496
refl 16469
law 16498
subst 16486 16468 16474 16497 16499
subst 16473 16475 16456 16485 16500
s 7022
= 11217 16502
+ 356 17
s 16504
= 1 16470
addS 356 17
law 16507
refl 16467
law 16509
subst 16506 16467 16505 16508 16510
= 620 193
+ 618 112
= 1 16513
refl 16504
law 16515
subst 16514 16504 127 1970 16516
refl 618
law 16518
subst 16512 127 16504 16517 16519
subst 14033 16505 16467 16511 16520
refl 11188
law 16522
subst 16503 618 16467 16521 16523
subst 16466 16469 16456 16501 16524
subst 16465 11188 16456 16525 16523
refl 16458
law 16527
subst 16464 16456 11188 16526 16528
+ 16438 16449
s 16530
+ 16440 16452
s 16532
= 16533 193
= 1 16460
* 16459 1
* 12085 1
* 11126 1
+ 16537 16538
= 16536 16539
+ 16410 5
* 16541 1
* 16410 1
+ 16543 59
= 16542 16544
all 16545
spec 80 10573 1970
spec 16546 570 16547
spec 16540 16429 16548
refl 16457
law 16550
subst 16535 16457 16530 16549 16551
refl 16531
law 16553
subst 16534 16530 16457 16552 16554
addS 16438 16449
law 16556
subst 16455 16531 16458 16555 16557
subst 16455 16458 16434 16529 16558
+ 16440 193
= 16447 16560
= 1 16452
= 16452 1
* 168 3667
* 569 16428
* 16564 16565
* 576 16420
* 1 16567
= 16568 16445
* 356 7662
= 1 16570
= 16570 1
* 168 5
* 356 16573
* 356 17
* 618 16575
= 16576 628
refl 16574
law 16578
subst 16577 16573 569 1970 16579
+ 16106 1644
+ 14491 16581
+ 5 16582
= 1 16576
= 16576 1
+ 5 14491
* 7198 16586
* 3494 14474
= 16588 1
+ 16586 16581
+ 14474 1
+ 17 15813
= 16591 16592
spec 13780 14491 13781
spec 16593 16581 16594
* 51 16586
* 112 16586
+ 16596 16597
* 51 14474
* 127 14474
+ 16599 16600
= 16601 1
+ 16586 16597
+ 14474 16600
= 16604 16591
= 16600 1
+ 1644 16106
spec 7740 16106 7741
* 112 14491
+ 148 16609
* 127 14470
+ 146 16611
= 16612 1
+ 1644 16609
+ 7737 16611
= 16615 7738
= 16611 1
* 5 406
* 17 6833
= 16619 70
refl 16618
law 16621
subst 16620 406 14470 14851 16622
* 1644 17
* 7737 1
* 17 3852
= 16625 16626
spec 2500 112 2501
spec 16627 17 16628
* 148 17
* 146 112
= 16631 1015
refl 16630
law 16633
subst 16632 148 1644 7744 16634
= 1 16631
* 146 1
* 127 70
= 16637 16638
spec 7146 5 7147
spec 16639 17 16640
subst 16636 16630 16609 16641 16634
subst 16617 16630 16624 16635 16642
subst 16617 16624 16618 16629 16643
subst 16617 16618 16106 16623 16644
refl 16614
law 16646
subst 16616 16609 16106 16645 16647
+ 1 16611
= 16612 16649
refl 16610
law 16651
subst 16650 148 1644 7744 16652
subst 16613 16614 16607 16648 16653
* 127 25
+ 146 3852
= 16655 16656
spec 3860 5 3861
spec 16657 14491 16658
subst 16606 16610 16607 16654 16659
subst 16606 16607 16581 16608 16660
refl 16603
law 16662
subst 16605 16597 16581 16661 16663
+ 1 16600
= 16601 16665
= 16599 1
* 51 14491
+ 218 16668
+ 5620 15223
= 16670 1
+ 5 16668
+ 17 15223
= 16673 25
spec 56 14491 1970
refl 16672
law 16676
subst 16674 16668 14491 16675 16677
+ 1 15223
= 16670 16679
refl 16669
law 16681
subst 16680 218 5 5673 16682
subst 16671 16672 16586 16678 16683
spec 15243 14491 15244
subst 16667 16669 16586 16684 16685
refl 16598
law 16687
subst 16666 16596 16586 16686 16688
subst 16602 16603 16590 16664 16689
spec 7901 16586 7902
subst 16589 16598 16590 16690 16691
subst 16589 16590 16583 16595 16692
* 7198 16573
* 3494 16575
= 16695 7899
= 16575 1
* 3495 5
* 7198 17
= 16699 1
+ 218 69
+ 5620 406
= 16702 1
+ 5 69
+ 17 406
= 16705 25
refl 16704
law 16707
subst 16706 69 14491 16007 16708
= 16702 16131
refl 16701
law 16711
subst 16710 218 5 5673 16712
subst 16703 16704 16586 16709 16713
= 15313 15316
spec 2574 17 2575
spec 16715 5 16716
subst 16700 16701 16586 16714 16717
= 16575 7905
refl 16573
law 16720
subst 16719 168 3495 3536 16721
subst 16697 16698 16586 16718 16722
refl 16694
law 16724
subst 16696 16573 16586 16723 16725
* 1 16575
= 16576 16727
subst 16728 356 7198 7927 16579
subst 16585 16694 16587 16726 16729
subst 16585 16587 16583 16693 16730
subst 16584 16574 16583 16731 16579
* 3495 7878
+ 17 7737
* 7198 16734
= 16735 1
+ 14491 16106
+ 7878 16737
+ 14470 16205
+ 16734 16739
= 16740 1
+ 1644 16737
+ 5 16742
+ 7737 16739
+ 17 16744
= 16745 25
= 16744 1
+ 14491 16607
+ 7737 16205
+ 14470 16749
= 16750 15813
refl 16748
law 16752
subst 16751 16607 16581 16608 16753
+ 7737 15813
+ 14470 7738
= 16755 16756
+ 854 8
+ 854 1
+ 5 16759
= 16758 16760
all 16761
spec 34 1644 1970
spec 16762 14491 16763
spec 16757 16106 16764
subst 16747 16748 16582 16754 16765
refl 16743
law 16767
subst 16746 16742 16582 16766 16768
+ 16734 1
+ 17 7738
= 16770 16771
spec 13780 1644 13781
spec 16772 16737 16773
subst 16741 16743 16583 16769 16774
* 51 7878
* 17 7878
+ 16776 16777
* 51 16734
* 112 16734
+ 16779 16780
= 16781 1
+ 7878 16777
+ 16734 16780
= 16784 16770
= 16780 1
+ 69 16241
* 112 7737
+ 406 16788
= 16789 1
+ 14491 16241
+ 14470 16788
= 16792 15813
= 16788 1
* 14491 112
spec 15881 112 15882
* 406 127
= 16797 7132
refl 16251
law 16799
subst 16798 69 14491 16007 16800
= 1 16797
spec 16149 112 16150
subst 16802 16251 16241 16803 16800
subst 16794 16251 16795 16801 16804
subst 16794 16795 16106 16796 16805
refl 16791
law 16807
subst 16793 16241 16106 16806 16808
+ 1 16788
= 16789 16810
refl 16787
law 16812
subst 16811 69 14491 16007 16813
subst 16790 16791 16737 16809 16814
* 112 25
+ 406 311
= 16816 16817
spec 14681 5 14682
spec 16818 1644 16819
subst 16786 16787 16737 16815 16820
refl 16783
law 16822
subst 16785 16777 16737 16821 16823
+ 1 16780
= 16781 16825
= 16779 1
+ 218 15917
* 51 7737
+ 5620 16829
= 16830 1
+ 5 15917
+ 17 16829
= 16833 25
spec 56 1644 1970
refl 16832
law 16836
subst 16834 15917 1644 16835 16837
+ 1 16829
= 16830 16839
refl 16828
law 16841
subst 16840 218 5 5673 16842
subst 16831 16832 7878 16838 16843
spec 15243 1644 15244
subst 16827 16828 7878 16844 16845
refl 16778
law 16847
subst 16826 16776 7878 16846 16848
subst 16782 16783 16738 16824 16849
spec 16715 7878 16716
subst 16736 16778 16738 16850 16851
subst 16736 16738 16583 16775 16852
* 3495 3667
* 7198 7662
= 16855 15313
refl 16854
law 16857
subst 16856 3667 7878 7931 16858
* 1 7662
= 16570 16860
refl 16564
law 16862
subst 16861 168 3495 3536 16863
subst 16572 16854 16733 16859 16864
subst 16572 16733 16583 16853 16865
subst 16572 16583 16574 16732 16866
subst 16572 16574 10572 16580 16867
subst 16571 16564 10572 16868 16863
* 12084 1
= 16870 16445
= 1 16567
= 16567 1
* 569 356
* 16874 10572
* 576 618
* 16876 12084
* 1 12084
= 16877 16878
* 576 1
= 16880 7022
spec 66 569 1970
spec 16881 356 16882
refl 16875
law 16884
subst 16879 16874 10572 16883 16885
= 1 16877
* 16876 1
* 576 628
= 16888 16889
* 747 5
* 16891 1
* 747 59
= 16892 16893
all 16894
spec 86 569 1970
spec 16895 356 16896
spec 16890 10572 16897
subst 16887 16875 16565 16898 16885
subst 16873 16875 16387 16886 16899
refl 16565
law 16901
subst 16872 16565 16387 16900 16902
refl 16388
law 16904
subst 16871 16387 16565 16903 16905
subst 16569 10572 16564 16869 16906
* 7662 1
* 11126 16908
* 16570 16880
= 16909 16910
* 11172 59
* 747 1
* 625 16913
= 16912 16914
all 16915
* 9606 59
* 988 70
= 16917 16918
all 16919
all 16920
spec 412 168 1970
spec 16921 569 16922
spec 16916 3667 16923
spec 16911 16428 16924
subst 16563 16566 16388 16907 16925
refl 16449
law 16927
subst 16562 16449 16388 16926 16928
refl 16443
law 16930
subst 16561 16388 16449 16929 16931
subst 16448 16451 16434 16559 16932
+ 16440 1
= 16441 16934
refl 16439
law 16936
subst 16935 16386 16389 1970 16937
subst 16442 16443 16434 16933 16938
+ 16421 1
* 12085 16940
+ 16440 16537
= 16941 16942
* 16410 8
+ 16411 16543
= 16944 16945
all 16946
spec 74 10573 1970
spec 16947 16429 16948
spec 16943 1 16949
subst 16437 16439 16434 16939 16950
mp 16435 16436 16951
intro 16952
mp 16427 16431 16953
intro 16954
mp 16419 1970 16955
intro 16956
gen 16957
mp 16392 16408 16958
intro 16959
dne 16960
mp 16385 1970 16961
intro 16962
gen 16963
mp 16309 16376 16964
intro 16965
dne 16966
mp 16306 1970 16967
intro 16968
gen 16969
mp 435 1970 16970
intro 16971
dne 16972
intro 16973
intro 16974
intro 16975
intro 16976
gen 16977
gen 16978
gen 16979
gen 16980
mp 458 16296 16981
intro 16982
* 6833 69
= 16984 1
* 112 83
* 112 69
* 127 16987
= 16988 1
* 112 14780
* 146 148
= 1 16991
spec 16639 70 16640
refl 408
law 16994
subst 16992 408 16990 16993 16995
= 16988 3852
= 16987 1
* 17 148
= 1 16999
= 16999 1
= 16999 70
refl 14780
law 17003
subst 17002 70 7905 15867 17004
subst 17001 16239 16102 16260 17005
subst 17000 14780 16102 17006 17004
* 17 64
= 16609 1
* 1 69
= 16618 59
refl 17010
law 17012
subst 17011 69 14491 16007 17013
* 7905 5
spec 15859 5 15860
* 70 5
= 16630 7905
refl 17017
law 17019
subst 17018 70 7905 15867 17020
= 1 16630
spec 2499 5 15872
subst 17022 17017 17008 17023 17020
subst 17009 17017 17015 17021 17024
subst 17009 17015 17010 17016 17025
subst 17009 17010 16102 17014 17026
= 16987 311
refl 83
law 17029
subst 17028 59 64 15840 17030
subst 16998 17008 16102 17027 17031
subst 16998 16102 14780 17007 17032
refl 16986
law 17034
subst 16997 83 14780 17033 17035
subst 16989 16990 408 16996 17036
spec 15159 59 15160
subst 16985 16986 408 17037 17038
gen 17039
gen 17040
gen 17041
gen 17042
mp 413 16983 17043
intro 17044
spec 395 1 1970
mp 302 17046 1970
* 168 1
s 2622
= 17048 17049
imp 17050 89
all 17051
imp 17052 89
s 59
* 6 17054
= 17055 399
spec 17051 17054 1970
s 64
* 193 17058
s 3247
= 17059 17060
subst 3106 5 193 1970 3242
* 6 5
s 17063
* 10808 17064
= 17065 1
+ 1718 3247
+ 1718 17067
+ 1718 17068
+ 1 17069
+ 1 17070
+ 1 17071
+ 51 17072
+ 51 17073
* 193 193
* 193 17075
s 17076
* 6 6
* 6 17078
s 17079
= 1 17080
= 17080 1
+ 17073 51
+ 397 398
+ 397 17084
+ 397 17085
+ 5 17086
+ 5 17087
+ 5 17088
+ 51 17089
+ 17090 51
= 17091 1
+ 17072 51
+ 51 17093
+ 17089 51
+ 51 17095
= 17096 289
= 17095 1
+ 51 17071
+ 1 17099
spec 4627 17071 4629
+ 17071 51
+ 1 17102
+ 17088 51
+ 5 17104
= 17105 8
= 17104 1
+ 51 17070
+ 1 17108
spec 4627 17070 4629
+ 17070 51
+ 1 17111
+ 17087 51
+ 5 17113
= 17114 8
= 17113 1
+ 51 17069
+ 1 17117
spec 4627 17069 4629
+ 17069 51
+ 1 17120
+ 17086 51
+ 5 17122
= 17123 8
= 17122 1
+ 51 17068
+ 1718 17126
spec 3379 17068 3385
+ 17068 51
+ 1718 17129
+ 17085 51
+ 397 17131
= 17132 3259
= 17131 1
+ 51 17067
+ 1718 17135
spec 3379 17067 3385
+ 17067 51
+ 1718 17138
+ 17084 51
+ 397 17140
= 17141 3259
= 17140 1
+ 51 3247
+ 1718 17144
spec 3379 3247 3385
+ 3247 51
+ 1718 17147
+ 398 51
+ 397 17149
= 17150 3259
+ 398 1
+ 1 398
= 17152 17153
spec 15 3247 1970
spec 17154 51 17155
refl 17148
law 17157
subst 17151 17147 17144 17156 17158
+ 17084 1
+ 397 17152
= 17160 17161
spec 3400 3247 3401
spec 17162 51 17163
subst 17143 17148 17145 17159 17164
subst 17143 17145 17135 17146 17165
refl 17139
law 17167
subst 17142 17138 17135 17166 17168
+ 17085 1
+ 397 17160
= 17170 17171
spec 3400 17067 3401
spec 17172 51 17173
subst 17134 17139 17136 17169 17174
subst 17134 17136 17126 17137 17175
refl 17130
law 17177
subst 17133 17129 17126 17176 17178
+ 17086 1
+ 397 17170
= 17180 17181
spec 3400 17068 3401
spec 17182 51 17183
subst 17125 17130 17127 17179 17184
subst 17125 17127 17117 17128 17185
refl 17121
law 17187
subst 17124 17120 17117 17186 17188
+ 17087 1
+ 5 17180
= 17190 17191
spec 22 17069 4644
spec 17192 51 17193
subst 17116 17121 17118 17189 17194
subst 17116 17118 17108 17119 17195
refl 17112
law 17197
subst 17115 17111 17108 17196 17198
+ 17088 1
+ 5 17190
= 17200 17201
spec 22 17070 4644
spec 17202 51 17203
subst 17107 17112 17109 17199 17204
subst 17107 17109 17099 17110 17205
refl 17103
law 17207
subst 17106 17102 17099 17206 17208
+ 17089 1
+ 5 17200
= 17210 17211
spec 22 17071 4644
spec 17212 51 17213
subst 17098 17103 17100 17209 17214
subst 17098 17100 17073 17101 17215
refl 17094
law 17217
subst 17097 17093 17073 17216 17218
+ 17090 1
+ 51 17210
= 17220 17221
spec 2471 17072 2472
spec 17222 51 17223
subst 17092 17094 17074 17219 17224
s 17073
= 1 17091
+ 17073 0
s 17228
+ 17090 0
s 17230
= 17231 193
add0 17073
law 17233
refl 17229
law 17235
subst 17232 17228 17073 17234 17236
addS 17073 0
law 17238
subst 17092 17229 17226 17237 17239
refl 17083
law 17241
subst 17227 17083 17226 17240 17242
= 17080 193
= 17079 1
+ 1 1718
+ 1 17246
+ 51 17247
* 289 17248
+ 5 397
+ 5 17250
+ 51 17251
* 1889 17252
= 17253 1
+ 1 17068
+ 17248 17255
+ 5 17085
+ 17252 17257
= 17258 1
+ 17247 17255
+ 51 17260
+ 17251 17257
+ 51 17262
= 17263 289
= 17262 1
+ 17246 17255
+ 1 17266
+ 17250 17257
+ 5 17268
= 17269 8
= 17268 1
+ 1718 17255
+ 1 17272
+ 397 17257
+ 5 17274
= 17275 8
+ 397 8
+ 5 3259
= 17277 17278
spec 3383 1 3384
spec 17279 17068 17280
refl 17273
law 17282
subst 17276 17272 17070 17281 17283
+ 17250 1
= 17285 17278
spec 22 1718 4644
spec 17286 17255 17287
subst 17271 17273 17071 17284 17288
refl 17267
law 17290
subst 17270 17266 17071 17289 17291
+ 17251 1
+ 5 17285
= 17293 17294
spec 22 17246 4644
spec 17295 17255 17296
subst 17265 17267 17072 17292 17297
refl 17261
law 17299
subst 17264 17260 17072 17298 17300
+ 17252 1
+ 51 17293
= 17302 17303
spec 2471 17247 2472
spec 17304 17255 17305
subst 17259 17261 17073 17301 17306
* 51 17248
* 1 17248
+ 17308 17309
* 51 17252
* 5 17252
+ 17311 17312
= 17313 1
+ 17248 17309
+ 17252 17312
= 17316 17302
= 17312 1
* 1 17247
+ 52 17319
* 5 17251
+ 4704 17321
= 17322 1
+ 1 17319
+ 5 17321
= 17325 8
= 17321 1
* 1 17246
+ 1718 17328
* 5 17250
+ 397 17330
= 17331 3259
* 5 8
+ 397 59
= 17333 17334
spec 73 1 4723
spec 17335 1718 17336
refl 17329
law 17338
subst 17332 17328 17067 17337 17339
spec 17335 17246 17336
subst 17327 17329 17068 17340 17341
refl 17324
law 17343
subst 17326 17319 17068 17342 17344
+ 1 17321
= 17322 17346
refl 17320
law 17348
subst 17347 52 1 4710 17349
subst 17323 17324 17255 17345 17350
spec 4722 17247 4724
subst 17318 17320 17255 17351 17352
refl 17315
law 17354
subst 17317 17309 17255 17353 17355
+ 1 17312
= 17313 17357
= 17311 1
* 51 17247
+ 2533 17360
* 51 17251
+ 2533 17362
= 17363 1
+ 51 17360
+ 51 17362
= 17366 289
= 17362 1
* 51 17246
+ 55 17369
* 51 17250
+ 218 17371
= 17372 1
+ 1 17369
+ 5 17371
= 17375 8
= 17371 1
+ 55 3310
+ 218 2534
= 17379 1
+ 1 3310
+ 5 2534
= 17382 8
refl 17381
law 17384
subst 17383 3310 1718 3315 17385
= 17379 3319
refl 17378
law 17388
subst 17387 55 1 4658 17389
subst 17380 17381 17246 17386 17390
spec 2559 1 2560
spec 2558 1718 17392
subst 17377 17378 17246 17391 17393
refl 17374
law 17395
subst 17376 17369 17246 17394 17396
+ 1 17371
= 17372 17398
refl 17370
law 17400
subst 17399 55 1 4658 17401
subst 17373 17374 17247 17397 17402
spec 2558 17246 17392
subst 17368 17370 17247 17403 17404
refl 17365
law 17406
subst 17367 17360 17247 17405 17407
+ 1 17362
= 17363 17409
refl 17361
law 17411
subst 17410 2533 51 2548 17412
subst 17364 17365 17248 17408 17413
spec 2555 17247 2561
subst 17359 17361 17248 17414 17415
refl 17310
law 17417
subst 17358 17308 17248 17416 17418
subst 17314 17315 17256 17356 17419
spec 2574 1 2575
spec 2573 17248 17421
subst 17254 17310 17256 17420 17422
subst 17254 17256 17073 17307 17423
* 289 17075
* 1889 17078
= 17426 2571
= 17078 1
* 289 289
* 1889 1889
= 17430 1
+ 289 17246
spec 2470 17246 16346
* 1 289
+ 2553 17434
* 51 1889
* 5 1889
+ 17436 17437
= 17438 1
+ 289 17434
+ 1889 17437
= 17441 2468
= 17437 1
+ 52 1718
+ 4704 397
= 17445 3342
refl 17444
law 17447
subst 17446 52 1 4710 17448
spec 4722 1 4724
subst 17443 17444 17246 17449 17450
refl 17440
law 17452
subst 17442 17434 17246 17451 17453
+ 1 17437
= 17438 17455
= 17436 1
+ 2533 218
= 17458 1
+ 51 55
+ 51 218
= 17461 289
refl 17460
law 17463
subst 17462 55 1 4658 17464
= 17458 4662
refl 2554
law 17467
subst 17466 2533 51 2548 17468
subst 17459 17460 289 17465 17469
spec 2555 1 2561
subst 17457 2554 289 17470 17471
refl 17435
law 17473
subst 17456 2553 289 17472 17474
subst 17439 17440 17432 17454 17475
spec 2573 289 17421
subst 17431 17435 17432 17476 17477
subst 17431 17432 17248 17433 17478
* 289 193
* 1889 6
= 17481 2571
refl 17480
law 17483
subst 17482 193 289 16365 17484
* 1 6
= 17078 17486
refl 17075
law 17488
subst 17487 193 289 16365 17489
subst 17428 17480 17429 17485 17490
subst 17428 17429 17248 17479 17491
refl 17425
law 17493
subst 17427 17075 17248 17492 17494
* 1 17078
= 17079 17496
refl 17076
law 17498
subst 17497 193 289 16365 17499
subst 17245 17425 17249 17495 17500
subst 17245 17249 17073 17424 17501
refl 17077
law 17503
subst 17244 17076 17073 17502 17504
subst 17082 17226 17083 17243 17505
subst 17082 17083 17074 17225 17506
subst 17081 17077 17074 17507 17504
+ 51 17246
* 8198 17509
+ 51 1889
+ 51 17250
* 17511 17512
= 17513 1
+ 1 17255
+ 51 17515
+ 17509 17516
+ 5 17257
+ 51 17518
+ 17512 17519
= 17520 1
+ 17246 17516
+ 51 17522
+ 17250 17519
+ 51 17524
= 17525 289
= 17524 1
+ 1718 17516
+ 1 17528
+ 397 17519
+ 5 17530
= 17531 8
= 17530 1
+ 1718 17515
+ 51 17534
+ 397 17518
+ 51 17536
= 17537 289
= 17536 1
spec 17279 17255 17280
subst 17539 17273 17071 17284 17540
refl 17535
law 17542
subst 17538 17534 17071 17541 17543
spec 3379 17515 3385
subst 17533 17535 17099 17544 17545
refl 17529
law 17547
subst 17532 17528 17099 17546 17548
spec 17286 17516 17287
subst 17527 17529 17100 17549 17550
subst 17527 17100 17073 17101 17551
refl 17523
law 17553
subst 17526 17522 17073 17552 17554
+ 17512 1
+ 51 17285
= 17556 17557
spec 2471 17246 2472
spec 17558 17516 17559
subst 17521 17523 17074 17555 17560
* 51 17509
* 289 17509
+ 17562 17563
* 51 17512
* 1889 17512
+ 17565 17566
= 17567 1
+ 17509 17563
+ 17512 17566
= 17570 17556
= 17566 1
+ 1 17067
+ 17509 17573
+ 5 17084
+ 17512 17575
= 17576 1
+ 17246 17573
+ 51 17578
+ 17250 17575
+ 51 17580
= 17581 289
= 17580 1
+ 1718 17573
+ 1 17584
+ 397 17575
+ 5 17586
= 17587 8
spec 17279 17067 17280
refl 17585
law 17590
subst 17588 17584 17255 17589 17591
spec 17286 17573 17287
subst 17583 17585 17515 17592 17593
refl 17579
law 17595
subst 17582 17578 17515 17594 17596
spec 17558 17573 17559
subst 17577 17579 17516 17597 17598
* 1 17509
+ 17562 17600
* 5 17512
+ 17565 17602
= 17603 1
+ 17509 17600
+ 17512 17602
= 17606 17556
= 17602 1
+ 52 17328
+ 4704 17330
= 17610 1
+ 1 17328
+ 5 17330
= 17613 8
refl 17612
law 17615
subst 17614 17328 17067 17337 17616
+ 1 17330
= 17610 17618
refl 17609
law 17620
subst 17619 52 1 4710 17621
subst 17611 17612 17573 17617 17622
spec 4722 17246 4724
subst 17608 17609 17573 17623 17624
refl 17605
law 17626
subst 17607 17600 17573 17625 17627
+ 1 17602
= 17603 17629
= 17565 1
+ 2533 17369
+ 2533 17371
= 17633 1
+ 51 17369
+ 51 17371
= 17636 289
refl 17635
law 17638
subst 17637 17369 17246 17394 17639
= 17633 17398
refl 17632
law 17642
subst 17641 2533 51 2548 17643
subst 17634 17635 17509 17640 17644
spec 2555 17246 2561
subst 17631 17632 17509 17645 17646
refl 17601
law 17648
subst 17630 17562 17509 17647 17649
subst 17604 17605 17574 17628 17650
spec 2573 17509 17421
subst 17572 17601 17574 17651 17652
subst 17572 17574 17516 17599 17653
refl 17569
law 17655
subst 17571 17563 17516 17654 17656
+ 1 17566
= 17567 17658
refl 17564
law 17660
subst 17659 17562 17509 17647 17661
subst 17568 17569 17517 17657 17662
* 17511 1
+ 55 2571
= 17664 17665
spec 2574 289 2575
spec 17666 17509 17667
subst 17514 17564 17517 17663 17668
subst 17514 17517 17074 17561 17669
* 193 1
s 17671
* 8198 17672
* 17511 17064
= 17674 17664
= 17064 1
+ 17246 51
+ 17250 51
= 17678 1
+ 1 3254
spec 4627 1718 4629
+ 1 3341
+ 5 2584
= 17683 8
refl 17682
law 17685
subst 17684 3341 3254 3345 17686
spec 17286 51 17287
subst 17679 17682 17680 17687 17688
subst 17679 17680 17509 17681 17689
s 17246
= 1 17678
+ 17246 0
s 17693
+ 17250 0
s 17695
= 17696 193
add0 17246
law 17698
refl 17694
law 17700
subst 17697 17693 17246 17699 17701
addS 17246 0
law 17703
subst 17679 17694 17691 17702 17704
refl 17677
law 17706
subst 17692 17677 17691 17705 17707
= 17064 193
= 17063 1
* 289 1
* 1889 5
= 17712 1
+ 55 1718
+ 218 397
= 17715 3342
refl 17714
law 17717
subst 17716 55 1 4658 17718
spec 2573 1 17421
subst 17713 17714 17246 17719 17720
= 17063 64
refl 17671
law 17723
subst 17722 193 289 16365 17724
subst 17710 17711 17246 17721 17725
refl 17672
law 17727
subst 17709 17671 17246 17726 17728
subst 17676 17691 17677 17708 17729
subst 17676 17677 17509 17690 17730
refl 17673
law 17732
subst 17675 17672 17509 17731 17733
* 1 17064
= 17065 17735
s 193
= 10808 1
+ 289 51
+ 1889 51
= 17740 1
+ 51 4631
+ 51 4633
= 17743 289
refl 17742
law 17745
subst 17744 4631 289 4637 17746
spec 2470 51 16346
subst 17741 17742 8198 17747 17748
s 289
= 1 17740
+ 289 0
s 17752
+ 1889 0
s 17754
= 17755 193
add0 289
law 17757
refl 17753
law 17759
subst 17756 17752 289 17758 17760
addS 289 0
law 17762
subst 17741 17753 17750 17761 17763
refl 17739
law 17765
subst 17751 17739 17750 17764 17766
= 10808 193
refl 17737
law 17769
subst 17768 193 289 16365 17770
subst 17738 17750 17739 17767 17771
subst 17738 17739 8198 17749 17772
* 17737 17672
refl 17774
law 17775
subst 17736 17737 8198 17773 17776
subst 17066 17673 17510 17734 17777
subst 17066 17510 17074 17670 17778
subst 17066 17074 17077 17508 17779
subst 17061 193 5 17062 17780
mp 17056 17057 17781
intro 17782
mp 17053 1970 17783
intro 17784
gen 17785
mp 196 17047 17786
intro 17787
dne 17788
intro 17789
gen 17790
mp 405 17045 17791
intro 17792
spec 198 1 1970
mp 302 6220 1970
mp 6216 17795 6229
intro 17796
mp 192 17794 17797
intro 17798
gen 17799
mp 396 17793 17800
intro 17801
imp 383 89
all 17803
= 12475 17
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 673 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
* 193 5
spec 373 17815 1970
spec 17814 17 17816
imp 681 89
all 17818
imp 17819 89
spec 17818 1 1970
imp 12482 681
* 438 1
+ 17823 5
= 17824 569
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
imp 10302 17829
imp 17830 89
imp 17831 10311
all 17832
= 376 576
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
imp 242 17838
imp 17839 89
= 576 244
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 242 17845
imp 17846 89
imp 17840 17847
all 17848
all 17849
spec 387 112 1970
spec 17850 17 17851
spec 17833 5 17852
spec 17822 1 17853
mp 383 17854 1970
mp 251 17821 17855
intro 17856
mp 17820 1970 17857
intro 17858
gen 17859
mp 17804 17817 17860
intro 17861
dne 17862
gen 17863
gen 17864
gen 17865
mp 394 17802 17866
intro 17867
mp 382 1970 12621
intro 17869
dne 17870
mp 242 1970 17871
mp 380 1970 1970
intro 17873
intro 17874
mp 382 1970 17875
intro 17876
dne 17877
spec 521 1 1970
= 1 12634
subst 17880 376 127 1970 12642
subst 4613 376 244 12643 17881
mp 245 17879 17882
intro 17883
mp 523 1970 17884
intro 17885
gen 17886
mp 379 17878 17887
intro 17888
dne 17889
mp 248 17872 17890
intro 17891
intro 17892
gen 17893
gen 17894
gen 17895
gen 17896
mp 388 17868 17897
intro 17898
= 362 168
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
imp 360 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
imp 372 17909
all 17910
= 7 168
imp 17912 89
all 17913
imp 17914 89
+ 17048 5
= 17916 0
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 17915 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
ind 372
+ 58 0
= 17928 0
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
imp 293 17933
imp 17934 89
spec 17924 0 1970
mp 293 1970 16311
* 193 0
+ 17938 0
= 17939 0
spec 17930 0 1970
* 6 0
+ 17942 0
= 17943 1
mul0 193
law 17945
add0 17938
law 17947
subst 17944 17938 0 17946 17948
mp 17940 17941 17949
intro 17950
mp 17932 17937 17951
intro 17952
mp 17935 17936 17953
intro 17954
mp 17926 17927 17955
+ 628 5
= 17957 356
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 15428 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
mp 366 1970 1970
intro 17968
intro 17969
mp 368 1970 17970
intro 17971
dne 17972
+ 12678 5
= 17974 618
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 15515 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
= 6 356
imp 17985 89
= 10511 618
imp 17987 89
all 17988
imp 17989 89
+ 628 168
= 17991 356
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 17990 17996
imp 17997 89
spec 17982 6 1970
imp 5647 89
= 10516 5
imp 18001 89
all 18002
imp 18003 89
imp 18000 18004
imp 5084 18005
spec 210 6 1970
spec 18006 356 18007
mp 11812 18008 1970
mp 17986 18009 1970
mp 17990 1970 18010
+ 361 6
= 18012 168
spec 17993 1 1970
+ 625 168
= 18015 1
s 362
s 12664
= 18018 193
refl 18017
law 18020
subst 18019 362 17 1970 18021
addS 361 5
law 18023
subst 18016 18017 168 18022 18024
mp 18013 18014 18025
intro 18026
mp 17995 18011 18027
intro 18028
mp 17998 17999 18029
intro 18030
mp 17984 1970 18031
intro 18032
+ 628 0
= 18034 356
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 13402 18039
imp 18040 89
spec 17982 0 1970
spec 293 112 1970
mp 13402 1970 18043
* 356 193
+ 18045 0
= 18046 168
spec 18036 193 1970
+ 13099 0
= 18049 1
+ 361 356
= 12945 1
+ 64 1
+ 64 168
= 18053 18054
= 1 618
= 1 168
refl 6
law 18058
subst 18057 6 356 1970 18059
refl 356
law 18061
subst 18056 356 6 18060 18062
+ 58 6
refl 18064
law 18065
subst 18055 6 356 18063 18066
subst 18052 18012 168 18025 18067
mulS 356 1
law 18069
add0 18045
law 18071
subst 18050 18045 18051 18070 18072
subst 18050 18051 168 18068 18073
mp 18047 18048 18074
intro 18075
mp 18038 18044 18076
intro 18077
mp 18041 18042 18078
intro 18079
mp 17984 1970 18080
intro 18081
mp 17986 18033 18082
intro 18083
dne 18084
mp 17984 1970 18085
intro 18086
gen 18087
mp 365 17973 18088
intro 18089
dne 18090
intro 18091
mp 368 1970 12836
intro 18093
dne 18094
mp 360 18092 18095
mp 17967 1970 18096
intro 18097
gen 18098
mp 371 1970 18099
intro 18100
dne 18101
intro 18102
gen 18103
mp 17911 17956 18104
gen 18105
mp 374 17899 18106
intro 18107
= 8 356
imp 18109 89
all 18110
imp 18111 89
imp 18112 341
imp 302 18113
all 18114
imp 18115 345
imp 18116 89
imp 18117 89
imp 302 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 353 18123
all 18124
imp 1745 341
imp 302 18126
all 18127
imp 18128 200
imp 18129 89
imp 18130 89
imp 302 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
ind 353
= 59 168
imp 18138 89
all 18139
imp 18140 89
imp 1745 18141
imp 302 18142
all 18143
imp 102 89
imp 18144 18145
imp 18146 89
imp 18147 89
imp 293 18148
imp 18149 89
spec 18134 193 1970
= 289 0
imp 18152 89
all 18153
imp 18154 89
spec 181 0 1970
spec 5806 1 5807
spec 5805 0 18157
mp 302 18158 1970
mp 1745 18159 1970
mp 18155 18156 18160
intro 18161
dne 18162
intro 18163
intro 18164
gen 18165
mp 18144 1970 18166
mp 102 18167 12457
intro 18168
mp 18147 17937 18169
intro 18170
mp 18150 18151 18171
intro 18172
mp 18136 18137 18173
= 8 618
imp 18175 89
all 18176
imp 18177 89
imp 18178 341
imp 302 18179
all 18180
imp 692 89
imp 18181 18182
imp 18183 89
imp 18184 89
imp 302 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
* 5 168
= 289 18191
imp 18192 89
all 18193
imp 18194 89
* 17 356
= 59 18196
imp 18197 89
all 18198
imp 18199 89
imp 18112 18200
imp 302 18201
all 18202
= 113 18191
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
imp 18203 18208
imp 18209 89
imp 18210 89
imp 18195 18211
imp 18212 89
spec 18188 17486 1970
= 289 168
imp 18215 89
all 18216
imp 18217 89
spec 308 6 7633
mp 302 18219 1970
spec 293 5 1970
mp 18218 18220 18221
mp 18195 1970 18222
imp 18057 89
= 70 112
imp 18225 89
all 18226
imp 18227 89
= 70 148
imp 18229 89
all 18230
imp 18231 89
imp 18228 18232
spec 322 1 1970
spec 321 5 18234
spec 18233 168 18235
imp 421 473
imp 302 18237
spec 18238 1 1970
mp 302 18239 1970
spec 324 17 15637
spec 209 168 13190
mp 18112 18242 1970
mp 18224 18243 1970
mp 360 18241 18244
mp 337 18240 18245
mp 341 18236 18246
mp 18200 1970 18247
intro 18248
= 64 18191
spec 18198 5 1970
= 7905 18196
subst 5001 1 168 1970 6228
* 1 356
= 361 18254
spec 66 168 1970
spec 18255 5 18256
subst 18252 168 1 18253 18257
mp 18250 18251 18258
intro 18259
mp 18200 1970 18260
intro 18261
mp 18224 18249 18262
intro 18263
dne 18264
intro 18265
intro 18266
gen 18267
mp 18203 1970 18268
= 8 18191
imp 18270 89
all 18271
imp 18272 89
spec 7523 1 7524
spec 13351 17486 18274
mp 121 18275 1970
spec 332 1 1970
spec 331 6 18277
mp 18218 18278 18221
mp 18273 18276 18279
mp 18207 18269 18280
intro 18281
mp 18210 18223 18282
intro 18283
mp 18213 18214 18284
intro 18285
intro 18286
mp 121 1970 1970
intro 18288
intro 18289
mp 346 1970 18290
intro 18291
dne 18292
mp 121 18287 18293
intro 18294
mp 344 1970 1970
intro 18296
intro 18297
mp 346 1970 18298
intro 18299
dne 18300
mp 344 18295 18301
intro 18302
mp 347 1970 1970
intro 18304
intro 18305
mp 349 1970 18306
intro 18307
dne 18308
mp 347 18303 18309
intro 18310
mp 349 1970 11774
intro 18312
dne 18313
mp 302 18311 18314
intro 18315
mp 350 18316 1970
mp 18190 1970 18317
intro 18318
gen 18319
mp 352 1970 18320
intro 18321
dne 18322
intro 18323
gen 18324
mp 18125 18174 18325
gen 18326
mp 355 18108 18327
intro 18328
+ 13875 1
= 18330 69
imp 18331 89
all 18332
imp 18333 89
= 25 13875
imp 18335 89
all 18336
imp 18337 89
= 113 3833
imp 18339 89
all 18340
imp 18341 89
+ 3833 1
= 18343 5
imp 18344 89
all 18345
imp 18346 89
imp 18347 121
imp 18342 18348
spec 13352 4704 13353
spec 18349 59 18350
= 5 4704
spec 13197 4704 13198
= 1 13875
refl 4704
law 18355
subst 18354 4704 5 6926 18356
mp 18352 18353 18357
mp 18338 18351 18358
= 18343 148
imp 18360 89
all 18361
imp 18362 89
imp 302 18363
imp 15450 18364
= 147 5719
imp 18366 89
all 18367
imp 18368 89
imp 108 18369
imp 13394 18370
all 18371
= 5685 148
imp 18373 89
all 18374
imp 18375 89
imp 108 18376
imp 5199 18377
all 18378
all 18379
spec 157 5 1970
spec 18380 5 18381
spec 18372 51 18382
spec 18365 1 18383
mp 5726 18384 5817
mp 302 18385 1970
mp 18334 18359 18386
intro 18387
gen 18388
gen 18389
mp 333 18329 18390
intro 18391
+ 3513 1
= 18393 4633
imp 18394 89
all 18395
imp 18396 89
= 7255 18
imp 18398 89
all 18399
imp 18400 89
imp 18401 5195
all 18402
spec 166 5 1970
spec 18403 1 18404
spec 164 51 18405
= 169 4633
imp 18407 89
all 18408
imp 18409 89
= 18393 168
imp 18411 89
all 18412
imp 18413 89
+ 3517 1
= 18415 356
imp 18416 89
all 18417
imp 18418 89
= 18415 5
imp 18420 89
all 18421
imp 18422 89
imp 5084 18423
imp 18419 18424
+ 7242 1
= 18426 17
imp 18427 89
all 18428
imp 18429 89
= 18426 5
imp 18431 89
all 18432
imp 18433 89
imp 108 18434
imp 18430 18435
all 18436
spec 125 4633 1970
spec 18437 6 18438
spec 18425 4631 18439
= 4633 6
imp 5657 18423
spec 110 4633 1970
spec 18442 6 18443
subst 18057 6 1889 5680 18059
subst 5657 1889 6 18445 5655
mp 18441 18444 18446
mp 18414 18440 18447
= 7 4633
imp 18449 89
all 18450
imp 18451 89
= 722 168
imp 18453 89
all 18454
imp 18455 89
imp 186 5084
imp 18456 18457
spec 5615 193 5617
spec 18458 4631 18459
mp 173 18460 1970
= 193 4631
imp 3491 186
spec 110 193 1970
spec 18463 4631 18464
subst 16349 4631 289 4637 16363
subst 3491 289 4631 18466 16365
mp 18462 18465 18467
mp 18452 18461 18468
mp 18410 18448 18469
mp 18397 18406 18470
intro 18471
gen 18472
gen 18473
mp 326 18392 18474
intro 18475
= 3852 406
imp 18477 89
all 18478
imp 18479 89
* 112 64
= 18481 69
spec 18478 64 1970
* 127 14491
= 18484 1
* 311 5
* 5719 17
= 18487 7905
refl 18486
law 18489
subst 18488 311 17 1970 18490
= 1 18487
spec 7142 5 7148
subst 18492 18486 18481 18493 18490
subst 18485 18486 69 18491 18494
mp 18482 18483 18495
intro 18496
mp 18480 1970 18497
intro 18498
gen 18499
mp 314 1970 18500
intro 18501
dne 18502
intro 18503
gen 18504
gen 18505
gen 18506
mp 323 18476 18507
intro 18508
+ 2533 1
= 18510 69
imp 18511 89
all 18512
imp 18513 89
= 289 2533
imp 18515 89
all 18516
imp 18517 89
= 18510 5
imp 18519 89
all 18520
imp 18521 89
imp 18522 302
imp 18518 18523
spec 5806 2533 5807
spec 18524 59 18525
= 51 2533
spec 3052 2533 3053
= 1 2533
refl 2533
law 18530
subst 18529 2533 51 2548 18531
mp 18527 18528 18532
mp 18518 18526 18533
= 18510 148
imp 18535 89
all 18536
imp 18537 89
imp 302 18538
imp 550 18539
= 13413 5719
imp 18541 89
all 18542
imp 18543 89
imp 108 18544
imp 417 18545
all 18546
spec 13428 5 13429
spec 18547 51 18548
spec 18540 1 18549
mp 298 18550 1970
mp 302 18551 1970
mp 18514 18534 18552
intro 18553
intro 18554
gen 18555
gen 18556
mp 310 18509 18557
intro 18558
spec 3558 1 3559
mp 97 18560 3091
gen 18561
mp 294 18559 18562
intro 18563
= 51 225
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
imp 223 18569
imp 18570 89
= 51 244
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 242 18576
imp 18577 89
s 5616
+ 18579 1
= 18580 258
imp 18581 89
all 18582
imp 18583 89
+ 263 5616
= 51 18585
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
imp 18584 18590
imp 18591 89
imp 18578 18592
imp 236 18593
all 18594
all 18595
imp 18571 89
imp 18596 18597
imp 18598 89
imp 18599 89
imp 18571 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
spec 285 51 1970
s 2533
= 217 18607
imp 18608 89
all 18609
imp 18610 89
* 1 18607
+ 18612 51
= 51 18613
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 18611 18618
imp 18619 89
* 168 51
s 18621
= 7 18622
imp 18623 89
all 18624
imp 18625 89
* 1 18622
+ 18627 5
= 51 18628
imp 18629 89
all 18630
imp 18631 89
imp 18632 89
imp 18626 18633
imp 18634 89
+ 7750 1
* 256 51
s 18637
= 18636 18638
imp 18639 89
all 18640
imp 18641 89
* 1 18638
+ 18643 1644
= 51 18644
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
imp 18642 18649
imp 18650 89
imp 18635 18651
imp 236 18652
all 18653
all 18654
imp 18620 89
imp 18655 18656
imp 18657 89
imp 18658 89
imp 18620 18659
imp 18660 89
spec 18603 51 1970
+ 216 0
= 18663 18607
spec 18609 0 1970
= 18663 1
= 1 18607
= 18607 1
= 18607 193
refl 18607
law 18670
subst 18669 2533 51 2548 18671
subst 18668 216 2702 2743 18672
subst 18667 18607 2702 18673 18671
= 18663 16351
refl 18663
law 18676
subst 18675 216 2702 2743 18677
subst 18666 8232 2702 8236 18678
subst 18666 2702 18607 18674 18679
mp 18664 18665 18680
intro 18681
mp 18611 1970 18682
* 0 18607
+ 18684 51
= 51 18685
spec 18615 0 1970
= 1 18685
= 18685 1
= 18685 4631
= 18684 1
* 0 2702
spec 49 2702 1970
= 18684 48
refl 18684
law 18695
subst 18694 18607 2702 18673 18696
subst 18691 18692 0 18693 18697
refl 18685
law 18699
subst 18690 18684 0 18698 18700
subst 18689 2951 51 3056 18701
subst 18688 18685 51 18702 18700
mp 18686 18687 18703
intro 18704
mp 18617 18683 18705
intro 18706
mp 18620 1970 18707
mp 18655 1970 11868
mp 18620 18709 18707
intro 18710
mp 18658 18708 18711
intro 18712
mp 18661 18662 18713
intro 18714
mp 18605 18606 18715
intro 18716
gen 18717
mp 288 18564 18718
intro 18719
spec 5615 1 5617
spec 15405 5 18721
spec 10789 1 10790
mp 108 18723 1970
mp 187 18724 1970
mp 186 18722 18725
mp 204 18726 1970
mp 11849 11850 18727
intro 18728
dne 18729
intro 18730
intro 18731
gen 18732
gen 18733
mp 215 18720 18734
intro 18735
mp 192 17794 1970
spec 1236 1 1970
+ 618 5
= 18739 1
= 1 133
refl 135
law 18742
subst 18741 135 17 1970 18743
subst 4825 17 135 18744 4827
= 18739 128
+ 51 2065
+ 112 193
+ 127 6
= 1 18749
= 18749 1
+ 127 1889
= 18752 1
+ 51 7254
= 18754 289
spec 7908 1 7909
refl 7233
law 18757
subst 18755 113 2065 18756 18758
+ 127 289
+ 51 128
= 18760 18761
spec 14260 51 14261
spec 18762 1 18763
subst 18753 7233 18747 18759 18764
= 18749 128
refl 18748
law 18767
subst 18766 193 289 16365 18768
subst 18751 7232 18747 18765 18769
subst 18750 18748 18747 18770 18768
+ 7198 1
+ 3494 5
= 18773 1
+ 3494 1
= 18775 18761
spec 2471 112 2472
spec 18776 1 18777
subst 18774 7233 18747 18759 18778
= 18739 13
refl 722
law 18781
subst 18780 356 7198 7927 18782
subst 18740 18772 18747 18779 18783
subst 18740 18747 18748 18771 18784
subst 18746 193 5 17062 18785
subst 18740 135 17 18745 18786
mp 5426 18738 18787
intro 18788
mp 1238 1970 18789
intro 18790
gen 18791
mp 196 18737 18792
intro 18793
dne 18794
mp 5429 1970 18795
intro 18796
= 112 113
subst 18798 0 1 6229 6948
subst 7988 25 5 1970 18799
mp 37 1970 18800
intro 18801
dne 18802
mp 5429 1970 18803
intro 18804
mp 192 18797 18805
intro 18806
dne 18807
mp 5429 1970 18808
intro 18809
gen 18810
mp 107 1970 18811
intro 18812
dne 18813
intro 18814
intro 18815
gen 18816
gen 18817
mp 211 18736 18818
intro 18819
= 8 168
imp 18821 89
all 18822
imp 18823 89
imp 1530 18824
all 18825
imp 206 18826
all 18827
imp 97 89
imp 18829 1745
all 18830
ind 206
mp 97 1970 3091
intro 18833
dne 18834
intro 18835
gen 18836
mp 18831 18832 18837
= 25 356
imp 18839 89
all 18840
imp 18841 89
spec 175 1 1970
spec 174 17 18843
imp 18182 421
spec 18845 1 1970
mp 121 5191 1970
subst 4996 193 5 17062 18847
mp 5429 1970 18848
intro 18849
mp 345 18846 18850
mp 337 18844 18851
subst 18178 193 5 17062 18852
mp 18842 1970 18853
intro 18854
gen 18855
mp 196 18737 18856
intro 18857
dne 18858
mp 18824 1970 18859
intro 18860
spec 97 6 1970
subst 18112 0 1 6229 18862
mp 18824 1970 18863
intro 18864
mp 192 18861 18865
intro 18866
dne 18867
intro 18868
gen 18869
intro 18870
gen 18871
mp 18828 18838 18872
mp 207 18820 18873
intro 18874
= 193 0
imp 18876 89
imp 3573 89
all 18878
imp 18879 89
imp 18877 18880
imp 198 18881
all 18882
= 0 0
imp 18884 89
= 0 193
imp 18886 89
all 18887
imp 18888 89
imp 18885 18889
ind 198
mp 18884 1970 7540
intro 18892
dne 18893
intro 18894
mp 18890 18891 18895
= 193 193
spec 18878 1 1970
mp 18897 18898 4074
intro 18899
intro 18900
intro 18901
gen 18902
mp 18883 18896 18903
mp 199 18875 18904
intro 18905
mp 186 18722 1970
spec 109 5 2049
mp 5001 18908 5067
mp 204 18907 18909
mp 11849 11850 18910
intro 18911
intro 18912
gen 18913
gen 18914
mp 190 18906 18915
intro 18916
nz 1
law 18918
+ 5 193
= 18920 5658
+ 1 6
= 18922 16351
= 6 0
imp 18923 18924
+ 1 168
= 18926 13
= 168 5
imp 18927 18928
all 18929
spec 46 193 1970
spec 18930 0 18931
spec 18925 5 18932
+ 17 6
= 18934 1
= 1 3520
refl 5658
law 18937
subst 18936 5658 5 5662 18938
subst 16325 5 5658 18939 1970
+ 17 1889
= 18941 1
+ 17 289
= 18943 16334
spec 14104 51 14105
spec 18944 1 18945
subst 18942 2469 16322 16332 18946
= 18934 25
refl 18920
law 18949
subst 18948 193 289 16365 18950
subst 18935 4626 16322 18947 18951
subst 18935 16322 7 16344 18952
subst 18935 7 5658 18940 18953
mp 18921 18933 18954
mp 18876 18919 18955
mp 89 1970 18956
intro 18957
gen 18958
mp 179 1970 18959
intro 18960
dne 18961
intro 18962
gen 18963
mp 182 18917 18964
intro 18965
spec 18454 1 1970
+ 356 5
= 18968 193
= 1 135
refl 25
law 18971
subst 18970 25 5 1970 18972
subst 3106 5 25 18973 3242
= 18968 1
+ 51 42
s 25
s 135
= 1 18978
= 18978 1
+ 42 51
+ 5 112
+ 18982 51
= 18983 1
+ 1 3495
spec 4627 17 4629
+ 1 3513
+ 5 3517
= 18988 8
refl 18987
law 18990
subst 18989 3513 3495 3516 18991
+ 18982 1
= 18993 14102
spec 22 17 4644
spec 18994 51 18995
subst 18984 18987 18985 18992 18996
subst 18984 18985 18976 18986 18997
s 42
= 1 18983
+ 42 0
s 19001
+ 18982 0
s 19003
= 19004 193
add0 42
law 19006
refl 19002
law 19008
subst 19005 19001 42 19007 19009
addS 42 0
law 19011
subst 18984 19002 18999 19010 19012
refl 18981
law 19014
subst 19000 18981 18999 19013 19015
= 18978 193
spec 3514 1 3515
refl 18977
law 19019
subst 19017 25 42 19018 19020
subst 18980 18999 18981 19016 19021
subst 18980 18981 18976 18998 19022
subst 18979 18977 18976 19023 19020
+ 7198 5
= 19025 1
+ 51 135
= 19027 289
refl 16334
law 19029
subst 19028 25 42 19018 19030
= 18772 7233
spec 2471 17 2472
spec 19032 1 19033
subst 19026 16334 18976 19031 19034
= 18968 13
refl 169
law 19037
subst 19036 168 3495 3536 19038
subst 18975 16333 18976 19035 19039
subst 18975 18976 18977 19024 19040
subst 18969 25 5 18974 19041
mp 170 18967 19042
intro 19043
mp 18456 1970 19044
intro 19045
gen 19046
mp 107 1970 19047
intro 19048
dne 19049
intro 19050
gen 19051
gen 19052
mp 176 18966 19053
intro 19054
spec 130 1 1970
+ 113 5
= 19057 18
= 7255 113
= 7254 112
imp 19059 19060
= 11334 8
= 11333 5
imp 19062 19063
all 19064
spec 40 113 1970
spec 19065 17 19066
spec 19061 5 19067
+ 7254 17
= 19069 1
+ 1 18982
+ 133 5
= 1 19072
= 19072 1
+ 7192 5
= 19075 1
+ 5 2065
spec 32 112 14120
+ 17 7254
= 19079 25
refl 14102
law 19081
subst 19080 113 2065 18756 19082
+ 7192 1
+ 17 128
= 19084 19085
spec 13780 112 13781
spec 19086 1 19087
subst 19076 14102 19077 19083 19088
subst 19076 19077 19071 19078 19089
= 19072 13
spec 7908 5 7909
refl 159
law 19093
subst 19091 135 18982 19092 19094
subst 19074 18993 19071 19090 19095
subst 19073 159 19071 19096 19094
+ 2065 5
+ 5 127
+ 19099 17
= 19100 1
+ 1 135
+ 5 133
= 19103 8
refl 19102
law 19105
subst 19104 135 18982 19092 19106
+ 19099 1
= 19108 7236
spec 22 112 4644
spec 19109 5 19110
subst 19101 19102 19071 19107 19111
= 19069 42
refl 19057
law 19114
subst 19113 113 2065 18756 19115
subst 19070 19098 19071 19112 19116
subst 19070 19071 159 19097 19117
subst 19070 159 18 1970 19118
mp 19058 19068 19119
mp 114 19056 19120
intro 19121
mp 132 1970 19122
intro 19123
gen 19124
mp 162 1970 19125
intro 19126
dne 19127
intro 19128
gen 19129
gen 19130
gen 19131
mp 167 19055 19132
intro 19133
= 7822 146
imp 19135 89
all 19136
imp 19137 89
= 7834 1303
imp 19139 89
all 19140
imp 19141 89
+ 1644 3852
+ 1303 19143
= 19144 146
spec 19140 19143 1970
+ 7737 64
+ 7044 19147
= 19148 1015
= 1 13670
refl 532
law 19151
subst 19150 532 127 1970 19152
subst 3493 127 532 19153 3568
* 13670 5
+ 7737 19155
+ 7044 19156
* 13670 1
= 19157 19158
= 1 7254
refl 113
law 19161
subst 19160 113 17 1970 19162
subst 4825 17 113 19163 4827
= 19157 1
+ 1644 854
+ 5825 19166
+ 64 19167
* 532 113
* 13670 7254
= 1 19170
= 19170 1
+ 5 252
* 19173 2065
+ 17 569
* 19175 19099
= 19176 1
+ 64 1644
+ 5825 854
+ 19178 19179
+ 14491 7737
+ 894 4176
+ 19181 19182
= 19183 1
+ 1644 19179
+ 64 19185
+ 7737 19182
+ 14491 19187
= 19188 14507
+ 7737 13750
+ 894 7738
= 19190 19191
spec 16762 5825 16763
spec 19192 854 19193
refl 19186
law 19195
subst 19189 19185 19167 19194 19196
+ 19181 1
+ 14491 7738
= 19198 19199
spec 14616 1644 14617
spec 19200 19179 19201
subst 19184 19186 19168 19197 19202
* 5 2065
* 252 2065
+ 19204 19205
* 17 19099
* 569 19099
+ 19207 19208
= 19209 1
+ 19178 19205
+ 19181 19208
= 19212 19198
= 19208 1
+ 3857 1303
+ 5731 7044
= 19216 1
+ 5825 1303
+ 894 7044
= 19219 13750
spec 14331 112 14332
refl 19218
law 19222
subst 19220 1303 854 19221 19223
+ 1 7044
= 19216 19225
refl 19215
law 19227
subst 19226 3857 5825 14333 19228
subst 19217 19218 19179 19224 19229
* 569 8
+ 5731 14330
= 19231 19232
* 576 8
+ 5743 16880
= 19234 19235
all 19236
spec 74 252 1970
spec 19237 1 19238
spec 19233 112 19239
subst 19214 19215 19179 19230 19240
refl 19211
law 19242
subst 19213 19205 19179 19241 19243
+ 1 19208
= 19209 19245
= 19207 1
+ 59 1644
+ 69 7737
= 19249 7739
refl 19248
law 19251
subst 19250 59 64 15840 19252
spec 13889 1 13890
spec 72 112 19254
subst 19247 19248 19178 19253 19255
refl 19206
law 19257
subst 19246 19204 19178 19256 19258
subst 19210 19211 19180 19244 19259
* 19175 1
+ 70 14330
= 19261 19262
* 135 1
+ 311 59
= 19264 19265
all 19266
spec 80 5 1970
spec 19267 252 19268
spec 19263 2065 19269
subst 19177 19206 19180 19260 19270
subst 19177 19180 19168 19203 19271
* 19173 113
* 19175 7254
= 19274 19261
refl 19273
law 19276
subst 19275 113 2065 18756 19277
* 1 7254
= 19170 19279
spec 13973 5 13974
refl 19169
law 19282
subst 19280 532 19173 19281 19283
subst 19172 19273 19174 19278 19284
subst 19172 19174 19168 19272 19285
subst 19171 19169 19168 19286 19283
+ 5825 1644
+ 64 19288
+ 854 19289
+ 894 7737
+ 14491 19291
+ 4176 19292
= 19293 1
+ 854 19288
+ 64 19295
+ 4176 19291
+ 14491 19297
= 19298 14507
= 19297 1
+ 854 1644
+ 5825 19301
+ 4176 7737
+ 894 19303
= 19304 13750
+ 4176 1
+ 1 4176
= 19306 19307
spec 15 854 1970
spec 19308 1644 19309
refl 19302
law 19311
subst 19305 19301 19166 19310 19312
+ 4176 13750
+ 894 19306
= 19314 19315
+ 10272 8
+ 10272 1
+ 5 19318
= 19317 19319
all 19320
spec 34 854 1970
spec 19321 5825 19322
spec 19316 1644 19323
subst 19300 19302 19167 19313 19324
refl 19296
law 19326
subst 19299 19295 19167 19325 19327
+ 4176 14507
+ 14491 19306
= 19329 19330
spec 19321 64 19322
spec 19331 19288 19332
subst 19294 19296 19168 19328 19333
* 532 1
+ 1644 19335
+ 854 19336
+ 4176 19156
= 19338 19306
= 19156 1
+ 64 5825
+ 1644 19341
+ 14491 894
+ 7737 19343
= 19344 1
+ 1644 5825
+ 64 19346
+ 7737 894
+ 14491 19348
= 19349 14507
spec 7740 5825 7741
refl 19347
law 19352
subst 19350 19346 19288 19351 19353
+ 7737 14507
= 19355 19199
spec 16762 64 16763
spec 19356 5825 19357
subst 19345 19347 19289 19354 19358
= 19156 7738
= 19155 1
* 19173 1
* 19175 5
= 19363 1
+ 59 3857
+ 69 5731
= 19366 1
+ 64 3857
+ 14491 5731
= 19369 14507
refl 19368
law 19371
subst 19370 3857 5825 14333 19372
= 19366 14337
refl 19365
law 19375
subst 19374 59 64 15840 19376
subst 19367 19368 19341 19373 19377
spec 19263 1 19269
subst 19364 19365 19341 19378 19379
= 19155 64
refl 19335
law 19382
subst 19381 532 19173 19281 19383
subst 19361 19362 19341 19380 19384
refl 19336
law 19386
subst 19360 19335 19341 19385 19387
subst 19340 19342 19289 19359 19388
refl 19337
law 19390
subst 19339 19336 19289 19389 19391
+ 1 19156
= 19157 19393
+ 1303 19336
refl 19395
law 19396
subst 19394 1303 854 19221 19397
subst 19165 19337 19290 19392 19398
subst 19165 19290 19168 19334 19399
subst 19165 19168 19169 19287 19400
subst 19159 113 17 19164 19401
subst 19149 532 127 19154 19402
mp 19145 19146 19403
intro 19404
mp 19142 1970 19405
intro 19406
gen 19407
mp 116 1970 19408
intro 19409
dne 19410
mp 19138 1970 19411
intro 19412
gen 19413
mp 131 1970 19414
intro 19415
dne 19416
intro 19417
intro 19418
gen 19419
gen 19420
gen 19421
gen 19422
mp 158 19134 19423
intro 19424
+ 7189 1
= 19426 133
imp 19427 89
all 19428
imp 19429 89
+ 1306 1
= 19431 7189
imp 19432 89
all 19433
imp 19434 89
+ 7189 8
= 19436 133
spec 19433 8 1970
+ 1306 18
= 19439 2065
+ 13670 1
= 19439 19441
= 19439 1
+ 5 7228
+ 1 19444
+ 532 113
+ 13670 7254
= 1 19447
= 19447 1
+ 19173 2065
+ 19175 19099
= 19451 1
+ 1 7228
+ 5 19453
spec 32 7228 14120
+ 252 2065
+ 5 19456
+ 569 19099
+ 17 19458
= 19459 25
= 19458 1
+ 1 7189
+ 5 1306
= 19463 8
spec 13973 112 13974
refl 19462
law 19466
subst 19464 7189 7228 19465 19467
+ 576 8
+ 5 2299
= 19469 19470
all 19471
spec 34 252 1970
spec 19472 1 19473
spec 7215 112 19474
subst 19461 19462 19453 19468 19475
refl 19457
law 19477
subst 19460 19456 19453 19476 19478
+ 19175 1
+ 17 2186
= 19480 19481
spec 13780 252 13781
spec 19482 2065 19483
subst 19452 19457 19454 19479 19484
subst 19452 19454 19445 19455 19485
+ 19173 113
+ 19175 7254
= 19488 19480
refl 19487
law 19490
subst 19489 113 2065 18756 19491
+ 1 7254
= 19447 19493
refl 19446
law 19495
subst 19494 532 19173 19281 19496
subst 19449 19487 19450 19492 19497
subst 19449 19450 19445 19486 19498
subst 19448 19446 19445 19499 19496
+ 7228 13
+ 127 569
+ 19502 13831
= 19503 1
+ 1 19173
+ 112 19505
+ 5 19175
+ 127 19507
= 19508 1
+ 112 19173
+ 1 19510
+ 127 19175
+ 5 19512
= 19513 8
+ 127 25
= 19515 19085
spec 14260 5 14261
spec 19516 252 19517
refl 19511
law 19519
subst 19514 19510 19444 19518 19520
spec 7237 19173 14268
subst 19509 19511 19445 19521 19522
+ 252 13
+ 112 19524
+ 569 13831
+ 127 19526
= 19527 128
= 19526 1
+ 1 532
+ 5 13670
= 19531 8
refl 19530
law 19533
subst 19532 532 19173 19281 19534
spec 7215 5 19474
subst 19529 19530 19505 19535 19536
refl 19525
law 19538
subst 19528 19524 19505 19537 19539
+ 19502 1
+ 127 2186
= 19541 19542
+ 532 1
= 19544 14257
all 19545
spec 23 112 1970
spec 19546 252 19547
spec 19543 13 19548
subst 19504 19525 19506 19540 19549
subst 19504 19506 19445 19523 19550
+ 7228 8
+ 19502 18
= 19553 19541
refl 19552
law 19555
subst 19554 8 13 14062 19556
+ 1 18
= 19439 19558
refl 19436
law 19560
subst 19559 7189 7228 19465 19561
subst 19443 19552 19501 19557 19562
subst 19443 19501 19445 19551 19563
subst 19443 19445 19446 19500 19564
subst 19442 113 17 19164 19565
subst 19440 532 127 19154 19566
mp 19437 19438 19567
intro 19568
mp 19435 1970 19569
intro 19570
gen 19571
mp 116 1970 19572
intro 19573
dne 19574
mp 19430 1970 19575
intro 19576
gen 19577
mp 131 1970 19578
intro 19579
dne 19580
intro 19581
intro 19582
gen 19583
gen 19584
gen 19585
gen 19586
mp 145 19425 19587
intro 19588
= 7235 17
spec 5197 8 1970
+ 252 18
= 19592 1
= 19592 13
= 1 11333
subst 19595 7254 112 1970 11459
subst 2426 112 7254 19596 2447
+ 1 19099
+ 11333 5
= 1 19599
= 19599 1
+ 11622 5
= 19602 1
+ 5 2069
spec 32 127 14120
+ 17 532
= 19606 25
spec 7204 1 7205
refl 7236
law 19609
subst 19607 128 2069 19608 19610
+ 11622 1
+ 17 1892
= 19612 19613
spec 13780 127 13781
spec 19614 1 19615
subst 19603 7236 19604 19611 19616
subst 19603 19604 19598 19605 19617
= 19599 13
spec 7204 5 7205
refl 7255
law 19621
subst 19619 7254 19099 19620 19622
subst 19601 19108 19598 19618 19623
subst 19600 7255 19598 19624 19622
+ 127 13
+ 252 13831
= 19627 1
+ 5 11333
= 19629 8
refl 19493
law 19631
subst 19630 7254 19099 19620 19632
spec 7216 1 7217
spec 14259 5 19634
subst 19628 19493 19598 19633 19635
= 19592 1892
refl 7235
law 19638
subst 19637 8 13 14062 19639
subst 19593 19626 19598 19636 19640
subst 19593 19598 7255 19625 19641
subst 19594 7254 112 19597 19642
subst 19593 113 17 19164 19643
mp 19590 19591 19644
intro 19645
mp 5199 1970 19646
intro 19647
gen 19648
mp 116 1970 19649
intro 19650
dne 19651
mp 5195 1970 19652
intro 19653
gen 19654
mp 116 1970 19655
intro 19656
dne 19657
intro 19658
intro 19659
gen 19660
gen 19661
gen 19662
mp 126 19589 19663
intro 19664
= 5658 1
spec 106 0 1970
= 3520 1
subst 19668 5 1 1970 5662
mp 19666 19667 19669
intro 19670
intro 19671
gen 19672
gen 19673
mp 111 19665 19674
intro 19675
= 4631 193
spec 100 51 1970
= 1 6
subst 19679 193 289 16365 4074
subst 16350 289 193 19680 4637
mp 19677 19678 19681
intro 19682
gen 19683
mp 103 19676 19684
intro 19685
spec 95 1 1970
spec 3 1 1970
mp 3 19687 19688
intro 19689
gen 19690
mp 98 19686 19691
intro 19692
= 16351 1
spec 90 0 1970
mp 19694 19695 16355
intro 19696
gen 19697
mp 93 19693 19698
intro 19699
* 69 193
* 5 193
* 17 19702
= 19701 19703
imp 84 19704
all 19705
* 59 0
* 1 0
* 5 19708
= 19707 19709
ind 84
* 69 0
= 19712 1
* 5 0
= 7554 70
= 1 19714
mul0 1
law 19717
refl 19708
law 19719
subst 19716 19708 0 19718 19720
refl 19714
law 19722
subst 19715 0 19708 19721 19723
= 1 7554
mul0 5
law 19726
subst 19725 19714 0 19727 19723
subst 6216 19714 19709 19724 19728
mul0 59
law 19730
subst 19713 0 19709 19729 19731
mp 19710 19711 19732
* 406 6
= 19734 1
+ 82 69
* 406 5
+ 19737 406
= 19738 1
+ 83 69
+ 16987 406
= 19741 1
+ 59 5
* 17 19743
+ 69 17
* 112 19745
= 19746 311
* 17 6
= 1 19748
mulS 5 1
law 19750
refl 19702
law 19752
subst 19749 19702 19743 19751 19753
refl 19744
law 19755
subst 19747 19743 19702 19754 19756
= 1 19746
+ 69 1
* 112 19759
+ 16987 311
= 19760 19761
spec 14681 59 14682
spec 19762 5 19763
subst 19758 19744 19740 19764 19756
subst 19742 19744 19703 19757 19765
= 19738 16131
refl 19736
law 19768
subst 19767 82 83 1970 19769
subst 19739 19740 19703 19766 19770
mulS 69 1
law 19772
subst 19735 19736 19703 19771 19773
intro 19774
gen 19775
mp 19706 19733 19776
gen 19777
gen 19778
mp 87 19700 19779
intro 19780
+ 112 17
* 19782 5
= 19783 1
* 1 18
* 5 19782
= 19786 1
+ 7905 64
+ 1644 14491
= 19789 1
+ 70 64
+ 148 14491
= 19792 7498
spec 66 1 1970
spec 65 5 19794
refl 19791
law 19796
subst 19793 64 59 19795 19797
+ 1 14491
= 19789 19799
spec 65 17 19794
refl 19788
law 19802
subst 19800 7905 70 19801 19803
subst 19790 19791 77 19798 19804
* 5 113
+ 1644 59
= 19806 19807
spec 73 17 4723
spec 19808 5 19809
subst 19787 19788 77 19805 19810
* 19782 1
* 1 19782
= 19812 19813
spec 66 18 1970
spec 19814 1 19815
subst 19784 19785 77 19811 19816
gen 19817
gen 19818
gen 19819
mp 81 19781 19820
intro 19821
* 17 18920
* 17 193
+ 69 19824
= 19823 19825
imp 72 19826
all 19827
* 5 16351
+ 59 19714
= 19829 19830
ind 72
* 17 5658
= 19833 1
= 69 1
+ 59 0
+ 69 0
= 19837 19759
refl 19836
law 19839
subst 19838 0 19714 19728 19840
= 1 19837
add0 59
law 19843
subst 19842 19836 59 19844 19840
subst 19835 19836 19830 19841 19845
= 19833 70
refl 19829
law 19848
subst 19847 16351 1 16355 19849
subst 19834 59 19830 19846 19850
mp 19831 19832 19851
* 112 18934
= 19853 1
* 17 9
s 18
* 112 19856
= 19857 1
+ 68 17
* 112 18
+ 19860 112
= 19861 1
+ 71 17
+ 406 148
+ 19864 112
= 19865 1
+ 70 17
+ 69 19867
+ 148 112
+ 406 19869
+ 406 1
= 19870 19871
* 112 6
= 1 19873
mulS 17 1
law 19875
refl 19824
law 19877
subst 19874 19824 19867 19876 19878
refl 19868
law 19880
subst 19872 19867 19824 19879 19881
+ 19864 1
+ 406 7498
= 19883 19884
+ 6833 5
+ 19886 1
+ 6833 8
= 19887 19888
all 19889
spec 23 69 1970
spec 19890 70 19891
spec 19885 17 19892
subst 19866 19868 19825 19882 19893
= 19861 2065
refl 19859
law 19896
subst 19895 68 71 1970 19897
subst 19862 19863 19825 19894 19898
mulS 17 8
law 19900
subst 19858 19859 19825 19899 19901
= 19853 311
addS 5 1
law 19904
refl 19823
law 19906
subst 19903 18920 9 19905 19907
subst 19854 19855 19825 19902 19908
intro 19909
gen 19910
mp 19828 19852 19911
gen 19912
gen 19913
mp 75 19822 19914
intro 19915
= 19702 17815
imp 65 19917
all 19918
= 19708 48
ind 65
= 19714 1
* 0 5
= 1 19923
spec 49 1 1970
refl 48
law 19926
subst 19924 48 0 19925 19927
subst 19922 0 48 19928 19718
mp 19920 19921 19929
= 19748 1
= 19745 1
+ 64 5
* 6 17
= 1 19934
spec 62 1 1970
spec 61 5 19936
refl 17815
law 19938
subst 19935 17815 19933 19937 19939
= 19745 42
refl 19743
law 19942
subst 19941 59 64 1970 19943
subst 19932 19933 17815 19940 19944
subst 19931 19743 17815 19945 19751
intro 19946
gen 19947
mp 19919 19930 19948
gen 19949
mp 67 19916 19950
intro 19951
* 6 193
+ 19702 193
= 19953 19954
imp 61 19955
all 19956
+ 19708 0
= 17938 19958
ind 61
= 17942 1
+ 19714 0
= 1 19962
add0 19708
law 19964
refl 19958
law 19966
subst 19963 19958 19708 19965 19967
subst 6216 19708 19958 19968 19721
subst 19961 0 19958 19969 17946
mp 19959 19960 19970
* 168 6
= 19972 1
+ 16573 168
= 19974 1
+ 60 6
+ 69 5
+ 19977 168
= 19978 1
+ 60 5
s 19980
+ 19977 17
s 19982
= 19983 1
+ 19743 1
s 19985
+ 19745 5
s 19987
= 19988 1
+ 19743 193
+ 19745 6
= 19991 18922
refl 19990
law 19993
subst 19992 19743 19702 19754 19994
= 1 19991
addS 19743 1
law 19997
subst 19996 19990 19986 19998 19994
subst 19989 19990 19954 19995 19999
= 19983 193
+ 19977 1
+ 19759 5
= 20002 20003
+ 502 1
+ 19871 5
= 20005 20006
all 20007
spec 29 59 1970
spec 20008 1 20009
spec 20004 5 20010
refl 19981
law 20012
subst 20001 19980 19985 20011 20013
subst 19984 19986 19954 20000 20014
addS 60 5
law 20016
subst 19979 19981 19954 20015 20017
= 19974 18926
subst 20019 58 60 1970 18066
subst 19975 19976 19954 20018 20020
mulS 6 1
law 20022
subst 19973 18064 19954 20021 20023
intro 20024
gen 20025
mp 19957 19971 20026
gen 20027
mp 63 19952 20028
intro 20029
* 51 193
= 20031 193
imp 56 20032
all 20033
* 51 0
= 20035 0
ind 56
mul0 51
law 20038
mp 20036 20037 20039
* 51 6
= 20041 1
+ 55 51
+ 218 51
= 20044 1
+ 55 0
s 20046
+ 218 0
s 20048
= 20049 1
s 55
= 219 193
refl 20051
law 20053
subst 20052 55 1 1970 20054
= 20049 193
add0 55
law 20057
refl 20047
law 20059
subst 20056 20046 55 20058 20060
subst 20050 20051 193 20055 20061
addS 55 0
law 20063
subst 20045 20047 193 20062 20064
mulS 51 1
law 20066
subst 20042 20043 193 20065 20067
intro 20068
gen 20069
mp 20034 20040 20070
mp 57 20030 20071
intro 20072
= 4704 1
+ 19708 1
+ 19714 5
= 20076 1
= 20076 13
refl 20075
law 20079
subst 20078 19708 0 19718 20080
subst 20077 2 1 19688 20081
mulS 1 0
law 20083
subst 20074 20075 1 20082 20084
gen 20085
mp 54 20073 20086
intro 20087
* 0 193
= 20089 0
imp 49 20090
all 20091
* 0 0
= 20093 0
ind 49
mul0 0
law 20096
mp 20094 20095 20097
* 0 6
= 20099 1
+ 48 0
+ 19923 0
= 20102 1
add0 48
law 20104
subst 20103 48 0 1970 20105
mulS 0 1
law 20107
subst 20100 20101 0 20106 20108
intro 20109
gen 20110
mp 20092 20098 20111
mp 50 20088 20112
intro 20113
= 113 25
imp 20115 1534
= 128 8
imp 20117 2071
all 20118
spec 40 17 1970
spec 20119 5 20120
spec 20116 1 20121
= 135 1
= 18982 1
spec 14 5 4636
subst 20124 13 8 20125 1970
subst 20123 42 8 20126 19018
mp 36 20122 20127
intro 20128
gen 20129
gen 20130
gen 20131
mp 47 20114 20132
intro 20133
+ 17 193
= 20135 18920
imp 20136 37
imp 38 20137
all 20138
= 5658 16351
imp 20140 104
ind 38
subst 19668 16351 1 16355 1970
subst 1921 5658 1 20143 18939
intro 20144
mp 20141 20142 20145
= 18977 9
inj 25 8
law 20148
+ 112 6
= 20150 1
subst 20151 18920 9 19905 1970
= 1 20150
addS 17 1
law 20154
refl 20135
law 20156
subst 20153 20135 18977 20155 20157
subst 18980 20135 9 20152 20158
mp 20147 20149 20159
mp 36 1970 20160
intro 20161
intro 20162
gen 20163
mp 20139 20146 20164
gen 20165
gen 20166
mp 41 20134 20167
intro 20168
+ 112 18
= 20170 1
+ 19782 5
= 20172 1
+ 13831 1
+ 17 112
+ 20175 1
= 20176 14534
spec 13780 17 13781
spec 20177 1 20178
= 20172 13
spec 3514 5 3515
refl 19
law 20182
subst 20180 18 13831 20181 20183
subst 20173 20174 31 20179 20184
= 1 20172
+ 19782 1
= 20187 14533
spec 7257 5 7258
spec 20188 1 20189
subst 20186 19 20 20190 20183
subst 20171 19 31 20185 20191
gen 20192
gen 20193
gen 20194
mp 35 20169 20195
intro 20196
+ 17 13
+ 135 17
= 1 20199
spec 7257 1 7258
spec 13779 5 20201
refl 26
law 20203
subst 20200 26 20198 20202 20204
= 20170 113
refl 20
law 20207
subst 20206 8 13 14062 20208
subst 20171 20198 26 20205 20209
subst 20173 20 26 20210 20190
gen 20211
gen 20212
gen 20213
mp 30 20197 20214
intro 20215
+ 18 193
+ 17 18920
= 20217 20218
imp 21 20219
all 20220
+ 8 0
+ 5 16351
= 20222 20223
ind 21
+ 18 0
= 20226 1
= 18 25
= 1 5658
refl 16351
law 20230
subst 20229 16351 1 16355 20231
refl 8
law 20233
subst 20228 1 16351 20232 20234
add0 8
law 20236
subst 20227 8 20223 20235 20237
mp 20224 20225 20238
+ 19782 6
= 20240 1
s 19
s 20172
= 20243 1
s 20
s 20170
= 20246 1
+ 17 9
+ 112 19856
= 20249 113
= 1 18934
subst 20251 18920 9 19905 18950
refl 20248
law 20253
subst 20250 9 18920 20252 20254
= 1 20249
addS 17 8
law 20257
subst 20256 20248 20245 20258 20254
subst 20247 20248 20218 20255 20259
= 20243 193
refl 20242
law 20262
subst 20261 19 20 1970 20263
subst 20244 20245 20218 20260 20264
addS 18 1
law 20266
subst 20241 20242 20218 20265 20267
intro 20268
gen 20269
mp 20221 20239 20270
gen 20271
gen 20272
mp 24 20216 20273
intro 20274
= 18920 16317
imp 14 20276
all 20277
= 16351 2
ind 14
= 1 2956
refl 2
law 20282
subst 20281 2 1 19688 20283
subst 19666 1 2 20284 16355
mp 20279 20280 20285
= 19856 1
s 13
= 1 16320
spec 11 1 1970
spec 10 5 20290
subst 20289 16317 20288 20291 16367
= 19856 193
refl 9
law 20294
subst 20293 8 13 1970 20295
subst 20287 20288 16317 20292 20296
subst 18935 9 16317 20297 19905
intro 20298
gen 20299
mp 20278 20286 20300
gen 20301
mp 16 20275 20302
intro 20303
+ 6 193
s 18920
= 20305 20306
imp 10 20307
all 20308
+ 193 0
= 20310 16352
ind 10
+ 6 0
= 20313 1
subst 3573 1 16351 20232 4074
add0 193
law 20316
subst 20314 193 16352 20315 20317
mp 20311 20312 20318
+ 168 6
= 20320 1
s 7
s 16323
= 20323 1
s 9
s 19856
= 20326 193
refl 20325
law 20328
subst 20327 9 18920 20252 20329
= 20323 193
refl 20322
law 20332
subst 20331 7 9 1970 20333
subst 20324 20325 20306 20330 20334
addS 6 1
law 20336
subst 20321 20322 20306 20335 20337
intro 20338
gen 20339
mp 20309 20319 20340
gen 20341
mp 12 20304 20342
intro 20343
+ 0 193
= 20345 193
imp 3 20346
all 20347
+ 0 0
= 20349 0
ind 3
add0 0
law 20352
mp 20350 20351 20353
+ 0 6
= 20355 1
s 2
s 2956
= 20358 193
refl 20357
law 20360
subst 20359 2 1 1970 20361
addS 0 1
law 20363
subst 20356 20357 193 20362 20364
intro 20365
gen 20366
mp 20348 20354 20367
mp 4 20344 20368"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = 0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 = (Nat.succ n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ 0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 = (Nat.succ n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 = (Nat.succ n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = n3) → (n0 = n1)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((Nat.succ 0) + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (n2 = (Nat.succ (n3 * n3)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((Nat.succ 0) + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * (n3 * n3)) + n4) = (n2 * n2)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (Nat.succ n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (n4 * n4)) + n6) = (n2 * n2)) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * (n4 * n4)) + n5) = (n2 * n2))) → ((((∀ n6 : Nat, ((((n2 * n2) + n6) = ((Nat.succ (Nat.succ 0)) * (n4 * n4))) → False)) → False) → (n5 = 0)) → False)) → False) → (n3 = n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ 0)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = 0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n1)))))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ (n0 = (Nat.succ n2)))))) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ 0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + n1)))))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ (n0 = (Nat.succ n2)))))) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n1)))))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ (n0 = (Nat.succ n2)))))) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n2 = (Nat.succ n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n3 = (Nat.succ n5)))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n2 = (Nat.succ n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n3 = (Nat.succ n5)))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n2 = (Nat.succ n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n3 = (Nat.succ n5)))))) → ((n2 = n3) → (n0 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (n1 = (Nat.succ n3)))))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (n1 = (Nat.succ n3)))))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n1 = (Nat.succ n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n2 = (Nat.succ n5)))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0))) → (n2 = (Nat.succ (n3 * n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n1 = (Nat.succ n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (n2 = (Nat.succ n5)))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0))) → (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * (n3 * n3)) + n4) = (n2 * n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (n1 = (Nat.succ n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (n2 = (Nat.succ n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ n0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (n3 = (Nat.succ n7)))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * (n4 * n4)) + n6) = (n2 * n2))) → ((((Nat.succ (Nat.succ 0)) * (n4 * n4)) + n5) = (n2 * n2))) ∧ ((∃ n6 : Nat, (((n2 * n2) + n6) = ((Nat.succ (Nat.succ 0)) * (n4 * n4)))) → (n5 = 0))) → (n3 = n5)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (n1 = (Nat.succ n3)))))) → ((n1 = (Nat.succ 0)) → False)))))))))))))))) :=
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
