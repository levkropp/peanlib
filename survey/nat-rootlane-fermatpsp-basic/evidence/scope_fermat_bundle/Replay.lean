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
v n5
= 84 85
imp 86 10
all 87
imp 88 10
= 84 4
imp 90 10
all 91
imp 92 10
+ 83 14
= 94 4
imp 89 95
+ 85 2
= 97 83
imp 98 10
all 99
imp 100 10
= 14 82
imp 101 102
imp 103 10
imp 96 104
imp 105 10
s 83
+ 107 2
* 83 6
s 109
= 108 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 83
= 14 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
= 25 33
imp 124 10
all 125
imp 126 10
* 6 40
s 128
+ 129 2
s 24
* 131 0
s 132
= 130 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 128
= 4 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
imp 64 146
imp 127 147
all 148
all 149
+ 5 2
s 85
* 152 6
s 153
= 151 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 4
= 14 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
imp 167 10
imp 150 168
imp 169 10
imp 170 10
imp 123 171
imp 172 10
imp 173 10
all 174
imp 175 10
imp 176 10
all 177
imp 178 10
= 84 14
imp 180 10
all 181
imp 182 10
= 84 6
imp 183 184
+ 14 2
= 186 83
imp 187 10
all 188
imp 189 10
= 2 82
imp 190 191
imp 192 10
imp 185 193
imp 194 10
* 85 2
= 196 6
imp 197 10
all 198
imp 199 10
* 6 2
= 201 26
imp 202 10
all 203
imp 204 10
= 201 85
imp 206 10
all 207
imp 208 10
= 2 83
imp 209 210
imp 205 211
all 212
imp 200 213
imp 195 214
imp 179 215
imp 106 216
imp 93 217
imp 89 218
all 219
all 220
all 221
all 222
all 223
* 26 6
+ 0 225
* 26 2
+ 83 227
= 226 228
imp 229 10
all 230
imp 231 10
imp 232 10
all 233
imp 234 10
imp 200 235
imp 235 200
imp 237 10
imp 236 238
imp 239 10
imp 195 240
imp 179 241
imp 106 242
imp 93 243
all 244
all 245
all 246
all 247
all 248
= 94 0
imp 93 250
+ 4 2
= 252 83
imp 253 10
all 254
imp 255 10
imp 256 102
imp 257 10
imp 251 258
imp 259 10
* 6 83
s 261
+ 262 2
= 263 133
imp 264 10
all 265
imp 266 10
+ 138 261
= 4 268
imp 269 10
all 270
imp 271 10
imp 272 10
imp 267 273
imp 274 10
imp 64 275
imp 127 276
all 277
all 278
imp 279 168
imp 280 10
imp 281 10
imp 123 282
imp 283 10
imp 284 10
all 285
imp 286 10
imp 287 10
all 288
imp 289 10
* 4 2
= 291 6
imp 292 10
all 293
imp 294 10
imp 195 295
imp 290 296
imp 260 297
all 298
all 299
all 300
all 301
imp 302 10
imp 249 303
imp 304 10
imp 305 10
imp 224 306
imp 307 10
imp 308 10
imp 81 309
imp 310 10"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
+ 51 1
= 226 6
imp 227 89
all 228
imp 229 89
all 230
= 226 17
imp 232 89
all 233
imp 234 89
= 226 5
imp 236 89
all 237
imp 238 89
= 226 69
imp 240 89
all 241
imp 242 89
imp 239 243
imp 235 244
all 245
all 246
* 122 1
= 248 17
imp 249 89
all 250
imp 251 89
= 248 69
imp 253 89
all 254
imp 255 89
imp 252 256
all 257
all 258
all 259
imp 183 118
all 261
all 262
= 25 69
imp 264 89
all 265
imp 266 89
imp 239 267
all 268
all 269
= 8 122
imp 271 89
all 272
imp 273 89
= 59 17
imp 275 89
all 276
imp 277 89
imp 274 278
imp 239 279
all 280
imp 131 89
imp 281 282
imp 283 89
imp 284 89
imp 239 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
all 291
s 122
= 7 293
imp 294 89
all 295
imp 296 89
* 293 1
+ 298 5
= 299 17
imp 300 89
all 301
imp 302 89
imp 303 89
imp 297 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
all 310
* 178 122
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 137
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
* 1 313
+ 327 5
= 137 328
imp 329 89
all 330
imp 331 89
imp 332 89
imp 317 333
imp 334 89
imp 326 335
all 336
all 337
all 338
all 339
imp 335 89
all 341
imp 342 89
all 343
all 344
all 345
imp 239 207
all 347
* 5 5
* 5 349
s 350
= 58 351
imp 352 89
all 353
imp 354 89
imp 239 355
all 356
* 122 17
* 358 59
* 158 70
= 359 360
all 361
all 362
all 363
all 364
= 226 137
imp 366 89
all 367
imp 368 89
= 8 137
imp 370 89
all 371
imp 372 89
v n5
= 59 374
imp 375 89
all 376
imp 377 89
imp 373 378
imp 239 379
all 380
= 25 122
imp 382 89
all 383
imp 384 89
= 7 17
imp 386 89
all 387
imp 388 89
* 178 374
s 390
* 391 5
* 293 374
s 393
* 394 1
s 395
= 392 396
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 389 403
imp 385 404
imp 381 405
imp 369 406
all 407
all 408
all 409
all 410
s 70
* 5 412
+ 413 1
* 17 414
s 415
s 69
* 417 412
= 416 418
all 419
all 420
all 421
= 59 122
imp 423 89
all 424
imp 425 89
imp 214 426
imp 239 427
all 428
= 7 122
imp 430 89
all 431
imp 432 89
* 6 137
s 434
* 435 1
* 293 137
s 437
* 438 17
s 439
= 436 440
imp 441 89
all 442
imp 443 89
imp 433 444
all 445
imp 446 89
all 447
imp 448 89
imp 429 449
imp 235 450
all 451
all 452
s 298
+ 358 5
* 454 455
+ 17 456
* 1 455
+ 458 17
* 459 293
+ 460 5
= 457 461
all 462
all 463
all 464
all 465
= 179 438
imp 467 89
all 468
imp 469 89
* 1 438
+ 471 17
= 374 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
* 438 1
= 480 5
imp 481 89
all 482
imp 483 89
+ 374 5
= 485 472
imp 486 89
all 487
imp 488 89
imp 489 89
imp 470 490
imp 491 89
imp 484 492
imp 479 493
all 494
all 495
all 496
all 497
all 498
= 226 122
imp 500 89
all 501
imp 502 89
= 59 137
imp 504 89
all 505
imp 506 89
imp 274 507
imp 239 508
all 509
= 5 472
imp 511 89
all 512
imp 513 89
imp 514 89
imp 470 515
imp 516 89
= 179 374
imp 518 89
all 519
imp 520 89
v n6
* 178 522
s 523
= 7 524
imp 525 89
all 526
imp 527 89
v n7
* 1 524
+ 530 5
= 529 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 528 536
imp 537 89
= 122 531
imp 539 89
all 540
imp 541 89
imp 542 89
imp 528 543
imp 544 89
imp 538 545
imp 521 546
all 547
all 548
imp 549 89
imp 517 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 274 555
imp 510 556
imp 503 557
all 558
all 559
all 560
all 561
imp 335 373
all 563
all 564
all 565
all 566
imp 210 389
all 568
all 569
s 137
+ 571 1
s 374
= 572 573
imp 574 89
all 575
imp 576 89
* 571 5
+ 578 122
= 579 374
* 571 1
+ 581 17
= 582 374
imp 583 214
imp 580 584
imp 577 585
all 586
all 587
all 588
all 589
all 590
all 591
= 179 293
imp 593 89
all 594
imp 595 89
+ 298 17
= 597 137
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
= 299 137
imp 605 89
all 606
imp 607 89
imp 608 89
imp 297 609
imp 610 89
imp 611 114
imp 604 612
all 613
all 614
all 615
all 616
imp 335 326
all 618
all 619
all 620
all 621
= 7 438
imp 623 89
all 624
imp 625 89
+ 471 5
= 374 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 626 632
imp 633 89
imp 634 114
imp 479 635
all 636
all 637
all 638
all 639
all 640
= 138 5
imp 642 89
all 643
imp 644 89
* 178 137
s 646
= 7 647
imp 648 89
all 649
imp 650 89
* 1 647
+ 652 5
= 122 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 651 658
imp 659 89
imp 538 660
imp 521 661
all 662
all 663
imp 664 89
all 665
imp 666 89
imp 645 667
imp 281 668
imp 239 669
all 670
all 671
all 672
all 673
+ 293 1
s 578
= 675 676
imp 677 89
all 678
imp 679 89
* 1 676
+ 681 122
= 17 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 680 687
imp 688 89
= 179 522
imp 690 89
all 691
imp 692 89
* 178 529
s 694
= 7 695
imp 696 89
all 697
imp 698 89
v n8
* 1 695
+ 701 5
= 700 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 699 707
imp 708 89
imp 709 335
imp 693 710
all 711
all 712
imp 713 89
imp 689 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
all 722
all 723
all 724
all 725
= 70 5
imp 727 89
all 728
imp 729 89
imp 202 118
imp 730 731
all 732
all 733
= 48 5
imp 735 89
all 736
imp 737 89
imp 738 201
all 739
imp 278 114
imp 730 741
all 742
all 743
= 59 51
imp 745 89
all 746
imp 747 89
= 1 51
imp 748 749
all 750
= 8 0
imp 752 89
all 753
imp 754 89
imp 755 201
all 756
= 248 18
imp 758 89
all 759
imp 760 89
= 248 5
imp 762 89
all 763
imp 764 89
imp 761 765
imp 252 766
all 767
all 768
all 769
imp 730 765
imp 252 771
all 772
all 773
all 774
s 51
+ 776 1
* 51 5
s 778
= 777 779
imp 780 89
all 781
imp 782 89
* 1 779
+ 784 51
= 17 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 783 790
imp 791 89
= 179 0
imp 793 89
all 794
imp 795 89
* 5 522
s 797
+ 798 1
s 178
* 800 122
s 801
= 799 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 797
= 137 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
imp 335 815
imp 796 816
all 817
all 818
= 675 779
imp 820 89
all 821
imp 822 89
+ 784 122
= 17 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 823 829
imp 830 89
imp 831 89
imp 819 832
imp 833 89
imp 834 89
imp 792 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 749
all 844
all 845
s 522
= 179 847
imp 848 89
all 849
imp 850 89
* 5 529
s 852
+ 853 1
= 854 802
imp 855 89
all 856
imp 857 89
+ 807 852
= 137 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 858 864
imp 865 89
imp 335 866
imp 851 867
all 868
all 869
s 571
* 871 5
s 872
= 675 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 122
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
imp 886 89
imp 870 887
imp 888 89
imp 889 89
imp 792 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
= 179 529
imp 899 89
all 900
imp 901 89
* 5 700
s 903
+ 904 1
= 905 802
imp 906 89
all 907
imp 908 89
+ 807 903
= 137 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 335 917
imp 902 918
all 919
all 920
* 573 5
s 922
= 675 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 122
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 936 89
imp 921 937
imp 938 89
imp 939 89
imp 792 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
* 1 122
= 5 949
imp 950 89
imp 948 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 898 956
all 957
all 958
all 959
imp 693 867
all 961
all 962
imp 689 89
imp 963 964
imp 965 89
imp 966 89
imp 792 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 239
all 976
all 977
imp 239 978
all 979
* 5 374
s 981
+ 982 1
= 983 802
imp 984 89
all 985
imp 986 89
+ 807 981
= 137 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 335 995
imp 796 996
all 997
all 998
imp 792 89
imp 999 1000
imp 1001 89
imp 1002 89
imp 792 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
all 1011
* 178 700
s 1013
= 7 1014
imp 1015 89
all 1016
imp 1017 89
v n9
* 1 1014
+ 1020 5
= 1019 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1018 1026
imp 1027 89
imp 1028 538
imp 521 1029
all 1030
all 1031
= 179 122
imp 1033 89
all 1034
imp 1035 89
= 374 653
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 651 1041
imp 1042 89
imp 1043 538
imp 1036 1044
imp 1032 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
* 122 374
s 1054
+ 1055 1
= 1056 873
imp 1057 89
all 1058
imp 1059 89
+ 878 1054
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 870 1069
imp 1070 89
imp 1071 89
imp 792 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 975 1080
all 1081
all 1082
all 1083
imp 975 89
all 1085
imp 1086 89
all 1087
all 1088
= 572 923
imp 1090 89
all 1091
imp 1092 89
+ 928 137
= 17 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 1101 89
imp 921 1102
imp 1103 89
imp 1104 89
imp 792 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 948 114
imp 1113 1114
all 1115
all 1116
all 1117
all 1118
* 5 1019
s 1120
+ 1121 1
= 1122 802
imp 1123 89
all 1124
imp 1125 89
+ 807 1120
= 137 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 335 1134
imp 693 1135
all 1136
all 1137
imp 1138 964
imp 1139 89
imp 1140 89
imp 792 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
+ 700 522
= 179 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 1135
all 1155
all 1156
* 374 122
s 1158
+ 1159 1
+ 522 137
s 1161
* 1162 5
s 1163
= 1160 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 1158
= 17 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
imp 1177 89
imp 1157 1178
imp 1179 89
imp 1180 89
imp 792 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1149 1189
all 1190
all 1191
imp 975 1192
all 1193
all 1194
all 1195
= 179 700
imp 1197 89
all 1198
imp 1199 89
imp 1200 1135
all 1201
all 1202
* 847 5
s 1204
= 572 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 137
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 89
imp 1203 1219
imp 1220 89
imp 1221 89
imp 792 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 902 1135
all 1231
all 1232
imp 1233 937
imp 1234 89
imp 1235 89
imp 792 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 730
imp 1230 1245
imp 142 1246
all 1247
all 1248
all 1249
all 1250
all 1251
= 179 51
imp 1253 89
all 1254
imp 1255 89
imp 1256 996
all 1257
all 1258
* 776 5
s 1260
= 675 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 122
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1259 1275
imp 1276 89
imp 1277 89
imp 792 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
all 1286
= 226 374
imp 1288 89
all 1289
imp 1290 89
+ 51 17
= 1292 137
imp 1291 1293
+ 374 1
= 1295 51
imp 1296 89
all 1297
imp 1298 89
= 17 0
imp 1299 1300
imp 1301 89
imp 1294 1302
imp 1303 89
imp 235 236
= 25 51
imp 1306 89
all 1307
imp 1308 89
imp 1309 201
imp 1310 89
imp 1305 1311
imp 1312 89
* 374 1
= 1314 5
imp 1315 89
all 1316
imp 1317 89
= 59 522
imp 1319 89
all 1320
imp 1321 89
imp 378 749
imp 1322 1323
all 1324
imp 1318 1325
imp 1313 1326
imp 1113 1327
imp 1304 1328
imp 369 1329
imp 1291 1330
all 1331
all 1332
all 1333
all 1334
all 1335
* 137 5
+ 122 1337
* 137 1
+ 17 1339
= 1338 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
+ 17 1337
+ 122 1339
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1347 1356
all 1357
all 1358
all 1359
imp 761 252
imp 765 1361
all 1362
all 1363
all 1364
+ 17 158
+ 0 248
= 1366 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 730
all 1375
all 1376
+ 17 137
* 374 5
+ 1378 1379
+ 17 122
+ 1381 1314
= 1380 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
+ 137 1379
+ 122 1314
= 1390 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1389 1398
all 1399
all 1400
all 1401
all 1402
imp 1398 1389
all 1404
all 1405
all 1406
all 1407
imp 730 1374
all 1409
all 1410
+ 122 17
+ 1412 1339
= 1338 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 765
imp 765 1420
imp 1422 89
imp 1421 1423
imp 1424 89
all 1425
all 1426
all 1427
= 1339 5
imp 1429 89
all 1430
imp 1431 89
imp 1398 1432
imp 1432 1398
imp 1434 89
imp 1433 1435
imp 1436 89
imp 115 1437
all 1438
all 1439
all 1440
all 1441
* 522 5
+ 122 1443
* 522 1
+ 51 1445
= 1444 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1318 1453
imp 1453 1318
imp 1455 89
imp 1454 1456
imp 1457 89
imp 1313 1458
imp 1113 1459
imp 1304 1460
imp 369 1461
all 1462
all 1463
all 1464
all 1465
all 1466
* 5 51
s 1468
+ 1469 1
= 1470 802
imp 1471 89
all 1472
imp 1473 89
+ 807 1468
= 137 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 335 1482
imp 521 1483
all 1484
all 1485
* 293 5
s 1487
= 777 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 51
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1486 1502
imp 1503 89
imp 1504 89
imp 792 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
all 1513
= 1292 122
imp 369 1515
= 138 51
imp 1517 89
all 1518
imp 1519 89
imp 1520 1300
imp 1521 89
imp 1516 1522
imp 1523 89
imp 902 1483
all 1525
all 1526
imp 1527 1102
imp 1528 89
imp 1529 89
imp 792 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1313 1432
imp 1538 1539
imp 1524 1540
all 1541
all 1542
all 1543
all 1544
imp 1545 89
imp 1467 1546
imp 1547 89
imp 1548 89
imp 1336 1549
imp 1550 89
hyp
mp 726 1552 1552
mp 1336 1552 1552
mp 1467 1552 1552
mp 1545 1555 1552
intro 1556
mp 1548 1554 1557
intro 1558
mp 1551 1553 1559
intro 1560
intro 1561
= 1 5
mp 1310 1552 1552
intro 1564
intro 1565
mp 1312 1552 1566
intro 1567
dne 1568
= 5 51
= 17 1
imp 1571 131
spec 120 5 1552
spec 1572 51 1573
= 777 923
imp 1575 89
all 1576
imp 1577 89
+ 928 51
= 17 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
imp 1586 89
imp 1527 1587
imp 1588 89
imp 1589 89
imp 792 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1200 1483
all 1599
all 1600
+ 573 1
= 1602 1205
imp 1603 89
all 1604
imp 1605 89
+ 1210 374
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1601 1615
imp 1616 89
imp 1617 89
imp 792 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 675 1205
imp 1627 89
all 1628
imp 1629 89
+ 1210 122
= 17 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
imp 1638 89
imp 1601 1639
imp 1640 89
imp 1641 89
imp 792 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 1571
imp 1626 1651
= 179 1019
imp 1653 89
all 1654
imp 1655 89
imp 1656 1483
all 1657
all 1658
s 529
* 1660 5
s 1661
= 572 1662
imp 1663 89
all 1664
imp 1665 89
* 1 1662
+ 1667 137
= 17 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1666 1673
imp 1674 89
imp 1675 89
imp 1659 1676
imp 1677 89
imp 1678 89
imp 792 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
= 675 1662
imp 1688 89
all 1689
imp 1690 89
+ 1667 122
= 17 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1691 1697
imp 1698 89
imp 1699 89
imp 1659 1700
imp 1701 89
imp 1702 89
imp 792 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 114
imp 1687 1712
all 1713
imp 1527 937
imp 1715 89
imp 1716 89
imp 792 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 114
imp 1538 1726
all 1727
all 1728
spec 1118 51 1552
spec 1729 17 1730
spec 1714 5 1731
spec 1652 51 1732
mp 1538 1733 1552
spec 1513 17 1552
mp 1598 1734 1735
mp 1570 1574 1736
mp 1309 1569 1737
refl 1
law 1739
subst 1563 1 0 1738 1740
spec 97 122 1552
subst 1318 0 1 1741 1742
intro 1743
intro 1744
intro 1745
gen 1746
gen 1747
gen 1748
gen 1749
mp 1545 1562 1750
intro 1751
= 179 573
imp 1753 89
all 1754
imp 1755 89
imp 1756 1483
all 1757
all 1758
s 293
* 1760 5
s 1761
= 777 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 51
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 792 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1513 1787
all 1788
imp 796 1483
all 1790
all 1791
imp 1792 1000
imp 1793 89
imp 1794 89
imp 792 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
ind 1513
spec 1011 51 1552
mp 1803 1804 1805
imp 851 1483
all 1807
all 1808
imp 1809 887
imp 1810 89
imp 1811 89
imp 792 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
* 51 51
spec 56 51 1552
imp 693 1483
all 1823
all 1824
imp 1825 964
imp 1826 89
imp 1827 89
imp 792 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
* 122 51
s 1837
+ 1838 1
= 1839 873
imp 1840 89
all 1841
imp 1842 89
+ 878 1837
= 17 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 1851 89
imp 1809 1852
imp 1853 89
imp 1854 89
imp 792 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1836 1863
all 1864
spec 1083 51 1552
spec 1865 1 1866
spec 1864 51 1867
mp 1513 1868 1552
subst 1820 1821 51 1822 1869
intro 1870
gen 1871
mp 1789 1806 1872
mp 1514 1752 1873
intro 1874
+ 51 1443
+ 122 1445
= 1876 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
* 529 5
+ 51 1885
* 529 1
+ 17 1887
= 1886 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
+ 17 1885
+ 51 1887
= 1896 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1895 1904
* 700 5
+ 122 1906
* 700 1
+ 17 1908
= 1907 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
+ 17 1906
+ 122 1908
= 1917 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1916 1925
all 1926
spec 1359 137 1552
spec 1927 51 1928
spec 1905 5 1929
imp 1884 1318
imp 1318 1884
imp 1932 89
imp 1931 1933
+ 137 1887
= 1886 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
= 1445 5
imp 1943 89
all 1944
imp 1945 89
imp 1942 1946
imp 1946 1942
imp 1948 89
imp 1947 1949
imp 1950 89
imp 232 1951
+ 51 1906
= 1953 1918
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
= 1887 5
imp 1961 89
all 1962
imp 1963 89
imp 1960 1964
imp 1964 1960
imp 1966 89
imp 1965 1967
imp 1968 89
imp 236 1969
all 1970
* 1019 5
+ 137 1972
* 1019 1
+ 122 1974
= 1973 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
= 1908 5
imp 1983 89
all 1984
imp 1985 89
imp 1982 1986
imp 1986 1982
imp 1988 89
imp 1987 1989
imp 1990 89
imp 115 1991
all 1992
all 1993
spec 1441 137 1552
spec 1994 51 1995
spec 1971 5 1996
spec 1952 1 1997
mp 1305 1552 1552
intro 1999
intro 2000
mp 1312 1552 2001
intro 2002
dne 2003
imp 1203 1639
imp 2005 89
imp 2006 89
imp 792 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 239
v n10
* 5 2017
s 2018
+ 2019 1
= 2020 802
imp 2021 89
all 2022
imp 2023 89
+ 807 2018
= 137 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 335 2032
imp 693 2033
all 2034
all 2035
imp 2036 964
imp 2037 89
imp 2038 89
imp 792 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 239
all 2048
spec 979 122 1552
mp 369 2050 1552
spec 2049 17 2051
spec 2016 5 2052
mp 1113 2053 1552
mp 235 2004 2054
mp 236 1998 2055
mp 1932 1552 1552
intro 2057
intro 2058
mp 1934 2056 2059
intro 2060
dne 2061
mp 1318 2062 1552
mp 1884 1930 2063
intro 2064
mp 1454 1552 2065
mp 1931 1552 1552
intro 2067
intro 2068
mp 1934 2056 2069
intro 2070
dne 2071
+ 137 1885
= 2073 1888
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 1896 1935
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2080 2087
spec 1927 5 1928
spec 2088 51 2089
mp 1453 2090 1552
mp 1884 2072 2091
intro 2092
mp 1455 2066 2093
intro 2094
intro 2095
intro 2096
intro 2097
intro 2098
gen 2099
gen 2100
gen 2101
gen 2102
gen 2103
mp 1467 1875 2104
intro 2105
+ 143 1314
= 1390 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 1432
imp 1432 2114
imp 2116 89
imp 2115 2117
+ 374 1443
+ 374 17
+ 2120 1445
= 2119 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 1318
imp 1318 2128
imp 2130 89
imp 2129 2131
imp 2132 89
+ 122 1885
+ 1412 1887
= 2134 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 1946
imp 1946 2142
imp 2144 89
imp 2143 2145
imp 2146 89
all 2147
spec 1427 122 1552
spec 2148 17 2149
spec 2133 1 2150
mp 2115 1552 1552
intro 2152
intro 2153
mp 2118 2151 2154
intro 2155
dne 2156
+ 17 1445
= 2119 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
= 1 145
refl 25
law 2167
subst 2166 25 5 1552 2168
subst 2165 5 25 2169 1552
mp 2114 2157 2170
intro 2171
mp 1433 1552 2172
mp 2116 1552 1552
intro 2174
intro 2175
mp 2118 2151 2176
intro 2177
dne 2178
mp 1432 2179 1552
subst 2165 25 5 1552 2180
intro 2181
mp 1434 2173 2182
intro 2183
intro 2184
gen 2185
gen 2186
gen 2187
gen 2188
mp 1442 2106 2189
intro 2190
+ 0 1339
= 1348 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
+ 17 1379
+ 0 1314
= 2200 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 1432
spec 1376 17 1552
spec 2209 1 2210
+ 1412 1337
+ 122 0
+ 2213 1339
= 2212 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
+ 1381 1379
+ 17 0
+ 2223 1314
= 2222 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
+ 122 1379
= 2232 2201
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2231 2239
+ 1378 1443
+ 1381 1445
= 2241 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
+ 137 1443
= 2250 1877
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2249 2257
all 2258
+ 1378 1885
+ 1381 1887
= 2260 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
+ 122 1887
= 2073 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2268 2276
all 2277
all 2278
spec 1402 17 1552
spec 2279 1 2280
spec 2259 0 2281
spec 2240 5 2282
+ 137 122
+ 2284 1379
+ 17 1314
= 2285 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
+ 5 0
= 1 2223
add0 5
law 2296
refl 2294
law 2298
subst 2295 2294 5 2297 2299
+ 137 1314
= 2200 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
refl 8
law 2309
= 1390 2286
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 2308
= 1444 2158
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
+ 17 1443
= 2326 1877
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2325 2333
all 2334
spec 1359 17 1552
spec 2335 5 2336
spec 2318 8 2337
mp 1420 2338 1552
subst 2308 8 8 2310 2339
subst 2293 5 2294 2300 2340
mp 2221 2283 2341
mp 2199 2211 2342
intro 2343
mp 1421 1552 2344
= 2212 1349
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
+ 2284 1314
= 2200 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2293 2360
spec 2335 8 2336
spec 2361 5 2362
+ 137 0
+ 2364 1314
= 2200 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2239 2231
imp 2257 2249
all 2374
imp 2276 2268
all 2376
all 2377
spec 1407 17 1552
spec 2378 1 2379
spec 2375 0 2380
spec 2373 5 2381
imp 1432 2208
spec 1410 17 1552
spec 2383 1 2384
mp 765 2385 1552
mp 2199 2382 2386
subst 2372 8 8 2310 2387
subst 2293 2294 5 2297 2388
mp 2352 2363 2389
intro 2390
mp 1422 2345 2391
intro 2392
gen 2393
gen 2394
gen 2395
mp 1428 2191 2396
intro 2397
= 1338 2192
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
* 122 0
+ 17 2406
= 2407 1367
imp 2408 89
all 2409
imp 2410 89
spec 2403 0 1552
* 17 0
+ 5 2413
+ 0 70
= 2414 2415
spec 2409 1 1552
= 2407 1
= 158 1
* 1 17
+ 0 158
= 1 2421
= 2421 1
+ 0 2420
spec 3 2420 1552
= 2421 2
= 248 949
spec 66 17 1552
spec 2427 1 2428
refl 2415
law 2430
subst 2426 70 2420 2429 2431
subst 2423 2424 2420 2425 2432
subst 2422 2415 2420 2433 2431
subst 2419 2420 2415 2434 2429
= 1 158
refl 70
law 2437
subst 2436 70 5 1552 2438
subst 1571 70 2415 2435 2439
= 2407 25
mul0 17
law 2442
refl 2414
law 2444
subst 2441 2413 0 2443 2445
subst 2418 2294 5 2297 2446
subst 2418 5 2415 2440 2447
mp 2416 2417 2448
intro 2449
mp 2411 2412 2450
intro 2451
mp 2405 1552 2452
intro 2453
gen 2454
mp 729 1552 2455
intro 2456
dne 2457
intro 2458
gen 2459
gen 2460
mp 1411 2398 2461
intro 2462
+ 122 374
+ 2464 1443
+ 122 137
+ 2466 1445
= 2465 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
+ 137 522
+ 2475 1885
+ 137 374
+ 2477 1887
= 2476 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
* 522 17
+ 2464 2486
= 2487 2467
imp 2488 89
all 2489
imp 2490 89
spec 2483 5 1552
spec 2489 1 1552
= 2487 1
+ 17 1390
+ 374 2486
+ 122 2496
= 2497 1
+ 17 1391
+ 122 2250
= 2500 1
* 1 374
+ 2502 1381
+ 2466 1443
= 1 2504
= 2504 1
+ 1381 2502
+ 2466 797
= 2508 1
+ 2502 122
+ 17 2510
+ 797 1
+ 122 2512
+ 797 123
= 2513 2514
+ 137 8
+ 5 138
= 2516 2517
all 2518
spec 34 17 1552
spec 2519 2502 2520
spec 2515 122 2521
+ 122 2502
+ 17 2523
+ 137 797
+ 122 2525
= 2526 123
+ 1 137
= 138 2528
spec 15 122 1552
spec 2529 2502 2530
refl 2524
law 2532
subst 2527 2523 2510 2531 2533
+ 2466 1
+ 122 138
= 2535 2536
+ 137 5
+ 2538 1
= 2539 2516
all 2540
spec 23 17 1552
spec 2541 122 2542
spec 2537 2502 2543
subst 2509 2524 2511 2534 2544
subst 2509 2511 2503 2522 2545
= 2504 2535
* 1 522
= 1445 2548
spec 66 374 1552
spec 2549 1 2550
refl 1382
law 2552
subst 2547 1314 2502 2551 2553
subst 2506 2507 2503 2546 2554
subst 2505 1382 2503 2555 2553
= 2500 123
= 2250 1
= 2250 138
refl 1391
law 2560
subst 2559 1314 2502 2551 2561
subst 2558 2523 2510 2531 2562
refl 2499
law 2564
subst 2557 1391 2510 2563 2565
subst 2501 2511 2503 2522 2566
subst 2501 2503 1382 2556 2567
= 2497 123
refl 2495
law 2570
subst 2569 1390 1391 1552 2571
subst 2498 2499 1382 2568 2572
+ 981 1378
= 1 2497
+ 981 137
+ 17 2576
* 17 522
+ 2578 1
+ 122 2579
+ 2578 123
= 2580 2581
spec 2519 981 2520
spec 2582 137 2583
= 2496 1
+ 137 981
+ 1 374
= 1295 2587
spec 15 137 1552
spec 2588 981 2589
= 2496 1295
spec 2549 5 2550
refl 1390
law 2593
subst 2591 1379 981 2592 2594
subst 2585 2586 2576 2590 2595
subst 2569 1390 2576 2596 2571
subst 2498 2577 2574 2584 2597
subst 2575 2495 2574 2598 2571
+ 1378 981
+ 2464 2578
= 2601 1
+ 17 2586
+ 374 2578
+ 122 2604
= 2605 123
refl 2603
law 2607
subst 2606 2586 2576 2590 2608
+ 2464 1
+ 122 1295
= 2610 2611
spec 2541 137 2542
spec 2612 981 2613
subst 2602 2603 2577 2609 2614
subst 2602 2577 2574 2584 2615
= 2487 2610
refl 1380
law 2618
subst 2617 1379 981 2592 2619
subst 2494 2600 2574 2616 2620
subst 2494 2574 2495 2599 2621
subst 2494 2495 1382 2573 2622
mp 1383 2493 2623
intro 2624
mp 2491 2492 2625
intro 2626
mp 2485 1552 2627
intro 2628
gen 2629
mp 1394 1552 2630
intro 2631
dne 2632
mp 2474 1552 2633
intro 2634
gen 2635
mp 1397 1552 2636
intro 2637
dne 2638
intro 2639
gen 2640
gen 2641
gen 2642
gen 2643
mp 1408 2463 2644
intro 2645
+ 137 1445
= 2119 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
+ 522 1885
+ 374 1887
= 2655 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
= 2496 2647
imp 2664 89
all 2665
imp 2666 89
spec 2661 5 1552
spec 2665 1 1552
= 2495 2499
+ 1 2496
+ 1 2250
= 2671 2672
= 2496 2250
imp 2673 2674
* 529 122
+ 522 2676
+ 1 2677
= 2678 13
= 2677 5
imp 2679 2680
all 2681
spec 46 1390 1552
spec 2682 1391 2683
spec 2675 17 2684
= 1 2500
subst 2686 2499 2503 2567 2565
subst 2506 2503 2499 2687 2555
subst 2494 1382 2499 2688 1552
= 1 2487
subst 2690 1380 2574 2621 2619
subst 2498 2574 1380 2691 2598
subst 2498 1380 2499 2689 2692
mp 2670 2685 2693
mp 1392 2669 2694
intro 2695
mp 2667 2668 2696
intro 2697
mp 2663 1552 2698
intro 2699
gen 2700
mp 1385 1552 2701
intro 2702
dne 2703
mp 2654 1552 2704
intro 2705
gen 2706
mp 1388 1552 2707
intro 2708
dne 2709
intro 2710
gen 2711
gen 2712
gen 2713
gen 2714
mp 1403 2646 2715
intro 2716
= 1339 122
imp 2718 89
all 2719
imp 2720 89
+ 122 156
= 1339 2722
imp 2723 89
all 2724
imp 2725 89
= 1339 156
imp 2727 89
all 2728
imp 2729 89
= 1314 2538
imp 2731 89
all 2732
imp 2733 89
= 1314 137
imp 2735 89
all 2736
imp 2737 89
imp 2734 2738
imp 1318 2739
= 1445 18
imp 2741 89
all 2742
imp 2743 89
= 1445 17
imp 2745 89
all 2746
imp 2747 89
imp 2744 2748
imp 1946 2749
all 2750
spec 1364 122 1552
spec 2751 17 2752
spec 2740 158 2753
= 158 158
spec 2728 5 1552
refl 158
law 2757
mp 2755 2756 2758
intro 2759
mp 2730 2754 2760
= 248 1366
spec 2724 1 1552
= 1337 1
= 1 2722
refl 1366
law 2766
subst 2765 1366 1367 1552 2767
+ 0 1337
= 1 2769
= 2769 1
+ 0 949
spec 3 949 1552
= 2769 2
* 1 137
= 1339 2775
spec 66 122 1552
spec 2776 1 2777
refl 1367
law 2779
subst 2774 248 949 2778 2780
subst 2771 2772 949 2773 2781
subst 2770 1367 949 2782 2780
subst 2764 949 1367 2783 2778
subst 2764 1367 1366 2768 2784
mp 2762 2763 2785
intro 2786
mp 2726 2761 2787
mp 2721 1552 2788
intro 2789
gen 2790
mp 1370 1552 2791
intro 2792
dne 2793
mp 252 1552 2794
intro 2795
gen 2796
mp 1373 1552 2797
intro 2798
dne 2799
intro 2800
gen 2801
gen 2802
mp 1377 2717 2803
intro 2804
+ 5 17
= 248 2806
imp 2807 89
all 2808
imp 2809 89
= 1339 17
imp 2811 89
all 2812
imp 2813 89
= 1339 18
imp 2815 89
all 2816
imp 2817 89
imp 2818 1432
imp 2814 2819
= 1314 17
imp 2821 89
all 2822
imp 2823 89
= 1314 18
imp 2825 89
all 2826
imp 2827 89
imp 2828 1318
imp 2824 2829
all 2830
spec 769 17 1552
spec 2831 1 2832
spec 2820 5 2833
mp 765 2834 1552
= 25 42
spec 15 5 1552
spec 2836 1 2837
subst 1432 8 13 2838 1552
mp 2810 2835 2839
intro 2840
intro 2841
gen 2842
gen 2843
gen 2844
mp 1365 2805 2845
intro 2846
= 2232 2301
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
+ 374 1445
= 2250 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
spec 2860 1 1552
= 1340 1338
spec 2849 5 1552
* 374 17
+ 137 2866
= 1 2867
refl 1338
law 2869
subst 2868 1338 1340 1552 2870
mp 2864 2865 2871
intro 2872
mp 2851 2863 2873
intro 2874
mp 2862 1552 2875
intro 2876
gen 2877
mp 1343 1552 2878
intro 2879
dne 2880
mp 2854 1552 2881
intro 2882
gen 2883
mp 1346 1552 2884
intro 2885
dne 2886
intro 2887
gen 2888
gen 2889
gen 2890
mp 1360 2847 2891
intro 2892
= 374 51
imp 2894 89
spec 750 1 1552
+ 17 51
= 59 2897
imp 2898 89
all 2899
imp 2900 89
= 70 122
imp 2902 89
all 2903
imp 2904 89
= 70 145
imp 2906 89
all 2907
imp 2908 89
imp 2909 730
imp 2905 2910
spec 769 1 1552
spec 768 5 2912
spec 2911 51 2913
= 70 529
imp 2915 89
all 2916
imp 2917 89
imp 1964 730
imp 2918 2919
spec 774 1 1552
spec 773 374 2921
spec 2920 5 2922
mp 1322 2923 1552
mp 2748 2924 1552
mp 278 2914 2925
+ 5 51
= 122 1
+ 51 5
= 1 2897
spec 2836 51 2837
refl 2927
law 2932
subst 2930 2927 2929 2931 2933
= 1 1292
= 2929 17
imp 503 2936
= 123 51
imp 2938 89
all 2939
imp 2940 89
= 5 0
imp 2941 2942
imp 2943 89
imp 2937 2944
mp 2937 1552 1552
intro 2946
intro 2947
mp 2945 1552 2948
intro 2949
dne 2950
imp 1203 1615
imp 2952 89
imp 2953 89
imp 792 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 1656 2033
all 2963
all 2964
imp 2965 1700
imp 2966 89
imp 2967 89
imp 792 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 239
v n11
* 5 2978
s 2979
+ 2980 1
= 2981 802
imp 2982 89
all 2983
imp 2984 89
+ 807 2979
= 137 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 335 2993
imp 693 2994
all 2995
all 2996
imp 2997 964
imp 2998 89
imp 2999 89
imp 792 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 239
all 3009
spec 979 137 1552
mp 1291 3011 1552
spec 3010 122 3012
spec 2977 17 3013
mp 2962 3014 1552
mp 503 2951 3015
refl 2929
law 3017
subst 2935 2929 17 3016 3018
subst 2928 2929 2927 2934 3019
= 1314 122
imp 3021 89
all 3022
imp 3023 89
= 70 522
imp 3025 89
all 3026
imp 3027 89
imp 1946 730
imp 3028 3029
spec 773 137 2921
spec 3030 17 3031
mp 378 3032 1552
imp 1256 1135
all 3034
all 3035
+ 1660 1
= 3037 1261
imp 3038 89
all 3039
imp 3040 89
+ 1266 529
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3041 3047
imp 3048 89
imp 3049 89
imp 3036 3050
imp 3051 89
imp 3052 89
imp 792 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 1256 2033
all 3062
all 3063
s 700
+ 3065 1
= 3066 1261
imp 3067 89
all 3068
imp 3069 89
+ 1266 700
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 3078 89
imp 3064 3079
imp 3080 89
imp 3081 89
imp 792 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 2976 1946
imp 3090 3091
imp 1291 3092
= 226 522
imp 3094 89
all 3095
imp 3096 89
imp 1256 2994
all 3098
all 3099
= 572 1261
imp 3101 89
all 3102
imp 3103 89
+ 1266 137
= 17 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3104 3110
imp 3111 89
imp 3112 89
imp 3100 3113
imp 3114 89
imp 3115 89
imp 792 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
= 179 2017
imp 3125 89
all 3126
imp 3127 89
imp 3128 2994
all 3129
all 3130
* 3065 5
s 3132
= 675 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 122
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 89
imp 3131 3147
imp 3148 89
imp 3149 89
imp 792 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 730
imp 3124 3159
imp 3097 3160
all 3161
v n12
* 5 3163
s 3164
+ 3165 1
= 3166 802
imp 3167 89
all 3168
imp 3169 89
+ 807 3164
= 137 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
imp 335 3178
imp 1256 3179
all 3180
all 3181
imp 3182 3113
imp 3183 89
imp 3184 89
imp 792 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 902 3179
all 3194
all 3195
imp 3196 937
imp 3197 89
imp 3198 89
imp 792 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 730
imp 3193 3208
imp 503 3209
all 3210
all 3211
v n13
* 5 3213
s 3214
+ 3215 1
= 3216 802
imp 3217 89
all 3218
imp 3219 89
+ 807 3214
= 137 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3220 3226
imp 3227 89
imp 335 3228
imp 1200 3229
all 3230
all 3231
imp 3232 1219
imp 3233 89
imp 3234 89
imp 792 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 902 3229
all 3244
all 3245
imp 3246 937
imp 3247 89
imp 3248 89
imp 792 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 730
imp 3243 3258
imp 142 3259
all 3260
all 3261
all 3262
spec 1251 137 1552
spec 3263 51 3264
spec 3212 122 3265
spec 3162 137 3266
spec 3093 17 3267
= 0 122
imp 3269 89
= 2 137
imp 3271 89
all 3272
imp 3273 89
= 0 1
imp 3275 89
imp 3276 239
imp 107 3277
spec 220 0 1552
spec 3278 122 3279
spec 107 122 1552
mp 3274 3280 3281
= 122 0
= 522 1
+ 51 122
+ 51 137
= 3286 1
+ 51 0
add0 51
law 3289
= 3286 226
refl 3285
law 3292
subst 3291 122 0 1552 3293
subst 3287 3288 51 3290 3294
= 1 3286
= 3285 374
imp 3097 3297
+ 522 1
= 3299 51
imp 3300 89
all 3301
imp 3302 89
imp 3303 3283
imp 3304 89
imp 3298 3305
mp 3298 1552 1552
intro 3307
intro 3308
mp 3306 1552 3309
intro 3310
dne 3311
mp 3097 3312 1552
subst 3296 3285 374 3313 3293
subst 3284 3285 51 3295 3314
mp 2894 1552 3315
intro 3316
refl 0
law 3318
subst 201 0 122 1552 3319
mp 3283 3317 3320
intro 3321
mp 3270 3282 3322
mp 369 3268 3323
spec 1286 137 1552
mp 3061 3324 3325
mp 2962 3326 1552
mp 3024 3033 3327
subst 730 17 2927 3020 3328
mp 2901 2926 3329
mp 748 2896 3330
mp 749 1552 3331
intro 3332
subst 730 374 51 1552 1552
mp 748 2896 3334
mp 749 1552 3335
intro 3336
mp 2895 3333 3337
intro 3338
dne 3339
intro 3340
intro 3341
gen 3342
intro 3343
intro 3344
intro 3345
intro 3346
intro 3347
intro 3348
gen 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 1336 2893 3354
intro 3355
imp 1256 816
all 3357
all 3358
imp 3359 1275
imp 3360 89
imp 3361 89
imp 792 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
spec 56 1 1552
* 122 137
s 3372
+ 3373 1
= 3374 1261
imp 3375 89
all 3376
imp 3377 89
+ 1266 3372
= 17 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 3386 89
imp 3359 3387
imp 3388 89
imp 3389 89
imp 792 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 843 3398
spec 1083 1 1552
spec 1082 0 3400
spec 3399 51 3401
spec 1011 1 1552
mp 1011 3402 3403
subst 3370 55 1 3371 3404
gen 3405
mp 1287 3356 3406
intro 3407
imp 3008 89
all 3409
imp 693 3179
all 3411
all 3412
imp 3413 964
imp 3414 89
imp 3415 89
imp 792 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
spec 1088 374 1552
spec 3427 1 3428
imp 1656 2994
all 3430
all 3431
= 1602 1662
imp 3433 89
all 3434
imp 3435 89
+ 1667 374
= 17 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
imp 3444 89
imp 3432 3445
imp 3446 89
imp 3447 89
imp 792 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
* 522 122
s 3457
+ 3458 1
= 3459 1662
imp 3460 89
all 3461
imp 3462 89
+ 1667 3457
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3463 3469
imp 3470 89
imp 3471 89
imp 3432 3472
imp 3473 89
imp 3474 89
imp 792 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3128 3179
all 3484
all 3485
* 529 137
s 3487
+ 3488 1
= 3489 3133
imp 3490 89
all 3491
imp 3492 89
+ 3138 3487
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 89
imp 3486 3502
imp 3503 89
imp 3504 89
imp 792 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3486 3147
imp 3514 89
imp 3515 89
imp 792 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 2764
imp 3513 3525
= 179 2978
imp 3527 89
all 3528
imp 3529 89
imp 3530 3229
all 3531
all 3532
s 1019
* 3534 5
s 3535
= 572 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 137
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
imp 3549 89
imp 3533 3550
imp 3551 89
imp 3552 89
imp 792 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
= 675 3536
imp 3562 89
all 3563
imp 3564 89
+ 3541 122
= 17 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3565 3571
imp 3572 89
imp 3573 89
imp 3533 3574
imp 3575 89
imp 3576 89
imp 792 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 114
imp 3561 3586
all 3587
v n14
* 5 3589
s 3590
+ 3591 1
= 3592 802
imp 3593 89
all 3594
imp 3595 89
+ 807 3590
= 137 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 335 3604
imp 902 3605
all 3606
all 3607
imp 3608 1102
imp 3609 89
imp 3610 89
imp 792 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3608 937
imp 3620 89
imp 3621 89
imp 792 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 114
imp 3619 3631
all 3632
all 3633
spec 1118 522 1552
spec 3634 137 3635
spec 3588 248 3636
spec 3526 17 3637
imp 521 3179
all 3639
all 3640
= 3489 1488
imp 3642 89
all 3643
imp 3644 89
+ 1493 3487
= 17 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 3653 89
imp 3641 3654
imp 3655 89
imp 3656 89
imp 792 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
+ 2978 529
= 179 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 3179
all 3671
all 3672
s 2676
+ 3674 1
+ 1019 374
s 3676
* 3677 5
s 3678
= 3675 3679
imp 3680 89
all 3681
imp 3682 89
* 1 3679
+ 3684 2676
= 17 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3683 3690
imp 3691 89
imp 3692 89
imp 3673 3693
imp 3694 89
imp 3695 89
imp 792 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3207 3704
imp 693 3229
all 3706
all 3707
imp 3708 964
imp 3709 89
imp 3710 89
imp 792 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
+ 3163 522
= 179 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 3229
all 3725
all 3726
* 700 122
s 3728
+ 3729 1
+ 2017 137
s 3731
* 3732 5
s 3733
= 3730 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 3728
= 17 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
imp 3747 89
imp 3727 3748
imp 3749 89
imp 3750 89
imp 792 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3719 3759
all 3760
+ 847 1
= 3762 3133
imp 3763 89
all 3764
imp 3765 89
+ 3138 522
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3766 3772
imp 3773 89
imp 3774 89
imp 3131 3775
imp 3776 89
imp 3777 89
imp 792 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3530 3179
all 3787
all 3788
imp 3789 3574
imp 3790 89
imp 3791 89
imp 792 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 693 3605
all 3801
all 3802
imp 3803 964
imp 3804 89
imp 3805 89
imp 792 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
+ 3213 522
= 179 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 3605
all 3820
all 3821
+ 2978 137
s 3823
* 3824 5
s 3825
= 1160 3826
imp 3827 89
all 3828
imp 3829 89
* 1 3826
+ 3831 1158
= 17 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3830 3837
imp 3838 89
imp 3839 89
imp 3822 3840
imp 3841 89
imp 3842 89
imp 792 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3814 3851
all 3852
all 3853
imp 3800 3854
v n15
* 5 3856
s 3857
+ 3858 1
= 3859 802
imp 3860 89
all 3861
imp 3862 89
+ 807 3857
= 137 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
imp 335 3871
imp 693 3872
all 3873
all 3874
imp 3875 964
imp 3876 89
imp 3877 89
imp 792 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 1154 3872
all 3887
all 3888
imp 3889 1178
imp 3890 89
imp 3891 89
imp 792 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3886 3900
all 3901
all 3902
imp 3719 3903
all 3904
spec 1195 522 1552
spec 3905 374 3906
spec 3855 122 3907
mp 3786 3908 1552
spec 3761 5 3909
spec 3705 1 3910
mp 3008 3911 1552
subst 3665 485 137 1552 3912
mp 3483 3638 3913
mp 3456 3914 1552
= 248 248
= 1339 1337
imp 3917 89
spec 3918 1 1552
refl 248
law 3920
mp 3916 3919 3921
intro 3922
subst 1318 248 17 3915 3923
mp 2721 1552 3924
intro 3925
gen 3926
mp 3410 3429 3927
intro 3928
dne 3929
mp 252 1552 3930
intro 3931
gen 3932
mp 141 1552 3933
intro 3934
dne 3935
intro 3936
intro 3937
intro 3938
gen 3939
gen 3940
gen 3941
gen 3942
gen 3943
mp 1252 3408 3944
intro 3945
imp 851 1135
all 3947
all 3948
imp 3949 887
imp 3950 89
imp 3951 89
imp 792 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
+ 700 847
= 179 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 1135
all 3966
all 3967
+ 522 571
s 3969
* 3970 5
s 3971
= 1160 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 1158
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
imp 3985 89
imp 3968 3986
imp 3987 89
imp 3988 89
imp 792 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3960 3997
all 3998
imp 1191 3999
all 4000
imp 796 918
all 4002
all 4003
imp 4004 832
imp 4005 89
imp 4006 89
imp 792 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
+ 529 0
= 179 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 918
all 4021
all 4022
* 137 122
s 4024
+ 4025 1
+ 374 0
s 4027
* 4028 5
s 4029
= 4026 4030
imp 4031 89
all 4032
imp 4033 89
* 1 4030
+ 4035 4024
= 17 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4034 4041
imp 4042 89
imp 4043 89
imp 4023 4044
imp 4045 89
imp 4046 89
imp 792 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4015 4055
all 4056
ind 1191
+ 700 0
= 179 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 1135
all 4064
all 4065
+ 522 0
s 4067
* 4068 5
s 4069
= 675 4070
imp 4071 89
all 4072
imp 4073 89
* 1 4070
+ 4075 122
= 17 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4074 4081
imp 4082 89
imp 4083 89
imp 4066 4084
imp 4085 89
imp 4086 89
imp 792 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
= 1 69
= 70 17
imp 796 1135
all 4098
all 4099
imp 4100 832
imp 4101 89
imp 4102 89
imp 792 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 749
spec 845 122 1552
spec 4112 1 4113
mp 4015 4114 1552
subst 1563 1 51 4115 1740
spec 53 5 1552
subst 4097 51 1 4116 4117
refl 59
law 4119
subst 4096 59 5 4118 4120
imp 521 1135
all 4122
all 4123
= 1602 1488
imp 4125 89
all 4126
imp 4127 89
+ 1493 374
= 17 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4128 4134
imp 4135 89
imp 4136 89
imp 4124 4137
imp 4138 89
imp 4139 89
imp 792 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
= 1 2213
add0 17
law 4150
refl 2223
law 4152
subst 4149 2223 17 4151 4153
subst 4148 17 2223 4154 1552
subst 4095 5 59 4121 4155
intro 4156
gen 4157
mp 4057 4058 4158
imp 902 2033
all 4160
all 4161
imp 4162 937
imp 4163 89
imp 4164 89
imp 792 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
= 5 2502
imp 4174 89
imp 4173 4175
imp 4176 89
imp 4177 89
all 4178
= 179 1660
imp 4180 89
all 4181
imp 4182 89
imp 4183 2033
all 4184
all 4185
s 573
* 4187 5
s 4188
= 675 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 122
= 17 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
imp 4202 89
imp 4186 4203
imp 4204 89
imp 4205 89
imp 792 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 1200 2994
all 4215
all 4216
imp 4217 1639
imp 4218 89
imp 4219 89
imp 792 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
= 5 2548
imp 4229 89
imp 4228 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4214 4235
imp 851 2994
all 4237
all 4238
imp 4239 887
imp 4240 89
imp 4241 89
imp 792 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
* 1 529
= 5 4251
imp 4252 89
imp 3207 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4250 4258
all 4259
spec 959 137 1552
spec 4260 5 4261
spec 4236 1 4262
mp 3960 4263 1552
+ 1019 1660
= 179 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 2033
all 4270
all 4271
* 522 137
s 4273
+ 4274 1
+ 529 573
s 4276
* 4277 5
s 4278
= 4275 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 4273
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
imp 4292 89
imp 4272 4293
imp 4294 89
imp 4295 89
imp 792 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
+ 2017 3065
= 179 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 2994
all 4310
all 4311
s 3961
* 4313 5
s 4314
= 675 4315
imp 4316 89
all 4317
imp 4318 89
* 1 4315
+ 4320 122
= 17 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4319 4326
imp 4327 89
imp 4328 89
imp 4312 4329
imp 4330 89
imp 4331 89
imp 792 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
* 248 374
* 1337 522
= 4342 1
* 122 2502
* 137 797
= 4345 1339
= 1 17
refl 5
law 4348
subst 4347 5 2502 1552 4349
refl 4344
law 4351
subst 4346 2502 5 4350 4352
* 1 1054
= 1 4345
= 4345 1
* 949 374
* 5 137
* 4358 1
* 5 1339
= 4359 4360
spec 86 1 1552
spec 85 122 4362
spec 4361 374 4363
= 4342 2548
refl 4341
law 4366
subst 4365 248 949 2778 4367
= 1 4342
* 1337 1
* 137 59
= 4370 4371
* 1379 1
* 374 59
= 4373 4374
all 4375
spec 86 122 1552
spec 4376 1 4377
spec 4372 374 4378
subst 4369 4341 4344 4379 4367
subst 4356 4341 4357 4368 4380
subst 4356 4357 4354 4364 4381
subst 4355 4344 4354 4382 4352
subst 4343 4357 4354 4364 4368
subst 4343 4354 4344 4383 4384
subst 4343 4344 158 4353 4385
imp 521 2994
all 4387
all 4388
* 3487 1019
s 4390
+ 4391 1
= 4392 1488
imp 4393 89
all 4394
imp 4395 89
+ 1493 4390
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 4404 89
imp 4389 4405
imp 4406 89
imp 4407 89
imp 792 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
s 143
+ 137 178
+ 374 122
s 4419
= 4420 1
+ 51 1378
+ 374 293
= 1 4423
= 4423 1
+ 137 1292
+ 374 3285
= 4427 1
+ 51 143
+ 51 4419
= 4430 226
spec 2588 17 2589
refl 4429
law 4433
subst 4431 143 1378 4432 4434
+ 374 226
+ 51 1295
= 4436 4437
+ 522 8
+ 5 3299
= 4439 4440
all 4441
spec 34 137 1552
spec 4442 51 4443
spec 4438 17 4444
subst 4428 4429 4422 4435 4445
= 4423 1295
= 293 1
+ 1 122
= 123 4449
spec 15 17 1552
spec 4450 51 4451
+ 122 51
= 1 4453
= 4453 1
s 2223
s 2213
= 4457 203
refl 4456
law 4459
subst 4458 2223 17 4151 4460
addS 17 0
law 4462
subst 4455 4456 178 4461 4463
refl 2897
law 4465
subst 4454 2897 178 4464 4466
subst 4448 2897 1292 4452 4467
refl 4418
law 4469
subst 4447 178 1292 4468 4470
subst 4425 4426 4422 4446 4471
subst 4424 4418 4422 4472 4470
+ 1378 51
+ 2464 51
= 4475 1
+ 17 3286
+ 122 226
+ 51 123
= 4478 4479
spec 2519 51 2520
spec 4480 137 4481
+ 137 51
+ 17 4483
+ 374 51
+ 122 4485
= 4486 123
spec 2588 51 2589
refl 4484
law 4489
subst 4487 4483 3286 4488 4490
spec 2612 51 2613
subst 4476 4484 4477 4491 4492
subst 4476 4477 4422 4482 4493
s 1378
= 1 4475
+ 1378 0
s 4497
+ 2464 0
s 4499
= 4500 203
add0 1378
law 4502
refl 4498
law 4504
subst 4501 4497 1378 4503 4505
addS 1378 0
law 4507
subst 4476 4498 4495 4506 4508
refl 4474
law 4510
subst 4496 4474 4495 4509 4511
= 4420 203
refl 4417
law 4514
subst 4513 143 1378 4432 4515
subst 4421 4495 4474 4512 4516
subst 4421 4474 4422 4494 4517
subst 4421 4422 4418 4473 4518
+ 1019 529
= 179 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 2033
all 4525
all 4526
+ 529 374
s 4528
* 4529 5
s 4530
= 3459 4531
imp 4532 89
all 4533
imp 4534 89
* 1 4531
+ 4536 3457
= 17 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4535 4542
imp 4543 89
imp 4544 89
imp 4527 4545
imp 4546 89
imp 4547 89
imp 792 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
+ 2017 700
= 179 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 2994
all 4562
all 4563
s 1150
* 4565 5
s 4566
= 675 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 122
= 17 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
imp 4580 89
imp 4564 4581
imp 4582 89
imp 4583 89
imp 792 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
s 4557
= 179 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 2994
all 4598
all 4599
* 122 1019
s 4601
+ 4602 1
s 4565
* 4604 5
s 4605
= 4603 4606
imp 4607 89
all 4608
imp 4609 89
* 1 4606
+ 4611 4601
= 17 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4610 4617
imp 4618 89
imp 4619 89
imp 4600 4620
imp 4621 89
imp 4622 89
imp 792 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4592 4631
imp 851 3179
all 4633
all 4634
* 122 2017
s 4636
+ 4637 1
= 4638 873
imp 4639 89
all 4640
imp 4641 89
+ 878 4636
= 17 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 89
imp 4635 4651
imp 4652 89
imp 4653 89
imp 792 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 3424 4662
all 4663
spec 1083 374 1552
spec 4664 143 4665
spec 4632 248 4666
= 3675 4567
imp 4668 89
all 4669
imp 4670 89
+ 4572 2676
= 17 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4671 4677
imp 4678 89
imp 4679 89
imp 4564 4680
imp 4681 89
imp 4682 89
imp 792 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4228 4691
spec 4692 1 1552
mp 4173 4693 1552
mp 4556 4667 4694
subst 4416 4417 4418 4519 4695
subst 4340 4341 158 4386 4696
intro 4697
mp 4174 1552 1552
intro 4699
intro 4700
mp 4176 1552 4701
intro 4702
dne 4703
mp 4174 4698 4704
intro 4705
mp 4173 1552 1552
intro 4707
intro 4708
mp 4176 1552 4709
intro 4710
dne 4711
mp 4173 4706 4712
intro 4713
mp 4177 4714 1552
mp 4304 1552 4715
intro 4716
gen 4717
mp 4179 4264 4718
intro 4719
dne 4720
intro 4721
gen 4722
intro 4723
gen 4724
mp 4001 4159 4725
intro 4726
gen 4727
gen 4728
gen 4729
mp 1196 3946 4730
intro 4731
imp 4183 918
all 4733
all 4734
= 572 4189
imp 4736 89
all 4737
imp 4738 89
+ 4194 137
= 17 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4739 4745
imp 4746 89
imp 4747 89
imp 4735 4748
imp 4749 89
imp 4750 89
imp 792 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4735 4203
imp 4760 89
imp 4761 89
imp 792 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 114
imp 4759 4771
all 4772
all 4773
imp 1117 4774
all 4775
imp 796 867
all 4777
all 4778
= 572 779
imp 4780 89
all 4781
imp 4782 89
+ 784 137
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4783 4789
imp 4790 89
imp 4791 89
imp 4779 4792
imp 4793 89
imp 4794 89
imp 792 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4779 832
imp 4804 89
imp 4805 89
imp 792 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 114
imp 4803 4815
all 4816
all 4817
ind 1117
imp 4015 749
spec 845 17 1552
spec 4820 1 4821
mp 4814 4822 1552
subst 1563 1 51 4823 1740
spec 4820 5 4821
mp 4803 4825 1552
subst 1571 51 1 4824 4826
intro 4827
intro 4828
gen 4829
gen 4830
mp 4818 4819 4831
= 17 2775
imp 4833 89
imp 2015 4834
imp 4835 89
imp 4836 89
all 4837
= 179 3065
imp 4839 89
all 4840
imp 4841 89
imp 4842 1135
all 4843
all 4844
s 847
* 4846 5
s 4847
= 675 4848
imp 4849 89
all 4850
imp 4851 89
* 1 4848
+ 4853 122
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4852 4859
imp 4860 89
imp 4861 89
imp 4845 4862
imp 4863 89
imp 4864 89
imp 792 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 2976 4175
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4873 4878
imp 851 2033
all 4880
all 4881
imp 4882 887
imp 4883 89
imp 4884 89
imp 792 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 902 2994
all 4894
all 4895
imp 4896 937
imp 4897 89
imp 4898 89
imp 792 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 4230
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4893 4912
all 4913
spec 959 122 1552
spec 4914 17 4915
spec 4879 5 4916
mp 4759 4917 1552
= 17 2502
imp 4919 89
imp 2976 4920
imp 4921 89
imp 4922 89
all 4923
= 572 4848
imp 4925 89
all 4926
imp 4927 89
+ 4853 137
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4928 4934
imp 4935 89
imp 4936 89
imp 4845 4937
imp 4938 89
imp 4939 89
imp 792 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
= 179 3534
imp 4949 89
all 4950
imp 4951 89
imp 4952 2033
all 4953
all 4954
s 1660
* 4956 5
s 4957
= 675 4958
imp 4959 89
all 4960
imp 4961 89
* 1 4958
+ 4963 122
= 17 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
imp 4971 89
imp 4955 4972
imp 4973 89
imp 4974 89
imp 792 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 3158 4230
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4983 4988
spec 4260 122 4261
spec 4989 5 4990
mp 4948 4991 1552
= 122 17
= 137 1
= 2578 1
= 1 122
mp 4919 1552 1552
intro 4997
intro 4998
mp 4921 1552 4999
intro 5000
dne 5001
refl 17
law 5003
subst 4996 17 2502 5002 5004
= 2578 2548
imp 2965 1676
imp 5007 89
imp 5008 89
imp 792 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
= 1602 3133
imp 5018 89
all 5019
imp 5020 89
+ 3138 374
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 89
imp 3131 5030
imp 5031 89
imp 5032 89
imp 792 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 3158 1571
imp 5041 5042
imp 3789 3550
imp 5044 89
imp 5045 89
imp 792 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 3800 114
imp 5054 5055
all 5056
spec 5057 5 1552
spec 5043 1 5058
= 122 981
imp 5060 89
imp 5017 5061
mp 5017 1552 1552
intro 5063
intro 5064
mp 5062 1552 5065
intro 5066
dne 5067
mp 5017 5059 5068
mp 2976 1552 1552
intro 5070
intro 5071
mp 4921 1552 5072
intro 5073
dne 5074
mp 2976 5069 5075
refl 981
law 5077
subst 5006 5 1 5076 5078
subst 4995 2502 17 5005 5079
mp 5060 1552 1552
intro 5081
intro 5082
mp 5062 1552 5083
intro 5084
dne 5085
subst 4994 981 17 5080 5086
mp 4993 1552 5087
intro 5088
gen 5089
mp 4924 4992 5090
intro 5091
dne 5092
mp 37 1552 5093
intro 5094
gen 5095
mp 4838 4918 5096
intro 5097
dne 5098
intro 5099
intro 5100
gen 5101
gen 5102
intro 5103
gen 5104
mp 4776 4832 5105
gen 5106
mp 1119 4732 5107
intro 5108
imp 898 89
all 5110
imp 5111 89
imp 1087 5112
all 5113
imp 843 89
all 5115
imp 5116 89
ind 1087
spec 5115 51 1552
mp 1011 5119 3403
intro 5120
mp 5117 5118 5121
imp 4770 89
all 5123
imp 5124 89
spec 5123 2420 1552
* 122 522
s 5127
+ 5128 1
= 5129 4189
imp 5130 89
all 5131
imp 5132 89
+ 4194 5127
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 89
imp 4735 5142
imp 5143 89
imp 5144 89
imp 792 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 948 5153
* 122 529
s 5155
+ 5156 1
= 5157 873
imp 5158 89
all 5159
imp 5160 89
+ 878 5155
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 89
imp 3949 5170
imp 5171 89
imp 5172 89
imp 792 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 1149 5181
all 5182
spec 1083 17 1552
spec 5183 5 5184
spec 5154 1 5185
mp 975 5186 1552
mp 1080 5126 5187
intro 5188
mp 5125 1552 5189
intro 5190
gen 5191
mp 1086 1552 5192
intro 5193
dne 5194
intro 5195
gen 5196
mp 5114 5122 5197
gen 5198
mp 1089 5109 5199
intro 5200
* 137 522
s 5202
+ 5203 1
= 5204 4189
imp 5205 89
all 5206
imp 5207 89
+ 4194 5202
= 17 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5208 5214
imp 5215 89
imp 5216 89
imp 4735 5217
imp 5218 89
imp 5219 89
imp 792 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
* 374 529
s 5229
+ 5230 1
= 5231 4848
imp 5232 89
all 5233
imp 5234 89
+ 4853 5229
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
imp 4845 5244
imp 5245 89
imp 5246 89
imp 792 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
= 7 391
imp 5256 89
all 5257
imp 5258 89
* 1 391
+ 5260 5
= 522 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
imp 5268 335
imp 4842 5269
all 5270
all 5271
imp 5272 89
imp 5243 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 538 335
imp 4952 5281
all 5282
all 5283
imp 5284 89
imp 4971 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
* 17 137
= 1019 702
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 699 5299
imp 5300 89
imp 5301 335
imp 693 5302
all 5303
all 5304
imp 5305 89
imp 689 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
all 5314
all 5315
spec 725 5 1552
spec 5316 1 5317
spec 723 293 5318
spec 5293 5294 5319
* 522 700
s 5321
+ 5322 1
= 5323 4958
imp 5324 89
all 5325
imp 5326 89
+ 4963 5321
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 4955 5336
imp 5337 89
imp 5338 89
imp 792 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
s 2017
= 179 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 2994
all 5353
all 5354
* 529 1019
s 5356
+ 5357 1
s 3065
* 5359 5
s 5360
= 5358 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 5356
= 17 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
imp 5374 89
imp 5355 5375
imp 5376 89
imp 5377 89
imp 792 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
= 122 785
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 783 5391
imp 5392 89
= 374 328
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 317 5398
imp 5399 89
= 374 2025
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 2024 5405
imp 5406 89
imp 5400 5407
imp 4952 5408
all 5409
all 5410
= 122 5328
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5327 5416
imp 5417 89
imp 5418 89
imp 5411 5419
imp 5420 89
imp 5421 89
imp 5393 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
spec 5384 5 1552
spec 5425 1 1552
* 51 122
s 5430
= 777 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 51
= 137 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
= 226 847
imp 5445 89
all 5446
imp 5447 89
= 226 1660
imp 5449 89
all 5450
imp 5451 89
* 51 137
s 5453
= 7 5454
imp 5455 89
all 5456
imp 5457 89
* 1 5454
+ 5459 5
= 374 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5458 5465
imp 5466 89
* 51 17
s 5468
= 7 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 5
= 122 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 5467 5482
imp 5452 5483
spec 5271 0 1552
spec 5484 51 5485
spec 230 374 1552
mp 5448 5486 5487
mp 5444 5488 1552
mp 792 1552 5489
= 5 529
imp 5491 89
* 800 374
s 5493
= 1122 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 1120
= 522 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
+ 800 1
= 5508 3065
imp 5509 89
all 5510
imp 5511 89
+ 1760 1
= 5513 3534
imp 5514 89
all 5515
imp 5516 89
* 1760 522
s 5518
= 7 5519
imp 5520 89
all 5521
imp 5522 89
* 1 5519
+ 5524 5
= 529 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5523 5530
imp 5531 89
* 1760 137
s 5533
= 7 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 5
= 374 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
imp 5532 5547
imp 5517 5548
* 1 700
imp 709 5268
imp 5352 5551
all 5552
spec 5553 6 1552
spec 5549 5550 5554
= 675 5
imp 5556 89
all 5557
imp 5558 89
= 5513 6
imp 5560 89
all 5561
imp 5562 89
imp 5559 5563
spec 185 6 1552
spec 5564 529 5565
mp 1200 5566 1552
mp 5512 5555 5567
= 675 1019
imp 5569 89
all 5570
imp 5571 89
* 293 522
s 5573
= 7 5574
imp 5575 89
all 5576
imp 5577 89
* 1 5574
+ 5579 5
= 529 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5578 5585
imp 5586 89
= 2020 5519
imp 5588 89
all 5589
imp 5590 89
+ 5524 2018
= 529 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5591 5597
imp 5598 89
imp 5587 5599
imp 5572 5600
* 800 529
s 5602
= 2981 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 2979
= 700 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 709 5616
imp 3128 5617
all 5618
spec 5619 5 1552
spec 5601 1 5620
mp 1200 5621 1552
all 5553
s 2978
= 179 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 1029
all 5629
all 5630
= 675 3534
imp 5632 89
all 5633
imp 5634 89
imp 634 5587
imp 5635 5636
imp 5631 5637
s 3163
= 179 5639
imp 5640 89
all 5641
imp 5642 89
* 178 1019
s 5644
= 7 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 5
= 2017 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
imp 5658 709
imp 5643 5659
all 5660
all 5661
imp 5268 709
imp 5352 5663
imp 5662 5664
all 5665
* 178 2017
s 5667
= 7 5668
imp 5669 89
all 5670
imp 5671 89
* 1 5668
+ 5673 5
= 2978 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5672 5679
imp 5680 89
imp 5681 1028
imp 521 5682
all 5683
all 5684
imp 538 1028
imp 1036 5686
imp 5685 5687
all 5688
all 5689
* 178 2978
s 5691
= 7 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 5
= 3163 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
= 2017 531
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 528 5710
imp 5711 89
imp 5705 5712
imp 521 5713
all 5714
all 5715
= 700 653
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 651 5721
imp 5722 89
imp 5723 5658
imp 1036 5724
imp 5716 5725
all 5726
all 5727
all 5728
* 178 3163
s 5730
= 7 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 5
= 3213 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
imp 5744 538
imp 521 5745
all 5746
all 5747
imp 1043 5681
imp 1036 5749
imp 5748 5750
all 5751
all 5752
all 5753
all 5754
= 3589 1021
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 1018 5760
imp 5761 89
imp 5762 538
imp 521 5763
all 5764
all 5765
= 3163 531
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 528 5771
imp 5772 89
imp 1043 5773
imp 1036 5774
imp 5766 5775
all 5776
all 5777
all 5778
all 5779
all 5780
spec 1052 374 1552
spec 5781 137 5782
spec 5755 122 5783
spec 5729 17 5784
spec 5690 1660 5785
spec 5666 5 5786
spec 5638 1 5787
mp 5623 5788 1552
mp 4842 5789 1552
mp 335 5790 1552
mp 5268 5622 5791
mp 5507 5568 5792
intro 5793
= 25 700
imp 5795 89
all 5796
imp 5797 89
imp 1571 89
imp 5799 5559
imp 131 5800
spec 220 5 1552
spec 5801 529 5802
= 675 6
imp 5804 89
all 5805
imp 5806 89
imp 5807 131
spec 262 5 1552
spec 5808 529 5809
mp 4842 5810 1552
mp 5798 5803 5811
mp 5492 5812 1552
mp 1200 5794 5813
mp 1134 1552 5814
intro 5815
* 17 2017
s 5817
+ 5818 1
s 6
* 5820 137
s 5821
= 5819 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 5817
= 374 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
subst 4347 5 529 1552 4349
s 3534
* 5837 137
s 5838
= 2020 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 2018
= 374 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
* 3065 122
s 5853
= 7 5854
imp 5855 89
all 5856
imp 5857 89
* 1 5854
+ 5859 5
= 137 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5858 5865
imp 5866 89
= 3037 5854
imp 5868 89
all 5869
imp 5870 89
+ 5859 529
= 137 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5871 5877
imp 5878 89
* 3534 137
s 5880
= 3066 5881
imp 5882 89
all 5883
imp 5884 89
* 1 5881
+ 5886 700
= 374 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
= 7 5881
imp 5895 89
all 5896
imp 5897 89
+ 5886 5
= 374 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5898 5904
imp 5905 89
= 529 1
imp 5906 5907
imp 5894 5908
* 5348 374
s 5910
= 179 5911
imp 5912 89
all 5913
imp 5914 89
* 1 5911
+ 5916 17
= 522 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5915 5922
imp 5923 89
= 7 5911
imp 5925 89
all 5926
imp 5927 89
+ 5916 5
= 522 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5928 5934
imp 5935 89
imp 5936 114
imp 5924 5937
all 5938
= 179 5574
imp 5940 89
all 5941
imp 5942 89
+ 5579 17
= 529 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 5587 114
imp 5951 5952
all 5953
all 5954
= 700 472
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 470 5960
imp 5961 89
= 700 627
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 626 5967
imp 5968 89
imp 5969 114
imp 5962 5970
all 5971
all 5972
all 5973
spec 640 122 1552
spec 5974 17 5975
spec 5955 529 5976
spec 5939 522 5977
spec 5909 1 5978
* 3065 374
s 5980
= 3037 5981
imp 5982 89
all 5983
imp 5984 89
* 1 5981
+ 5986 529
= 522 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
= 3066 3065
imp 5995 89
all 5996
imp 5997 89
+ 3534 1
= 5999 3534
imp 6000 89
all 6001
imp 6002 89
* 3534 522
s 6004
= 7 6005
imp 6006 89
all 6007
imp 6008 89
* 1 6005
+ 6010 5
= 529 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6009 6016
imp 6017 89
imp 6018 5906
imp 6003 6019
spec 5553 529 1552
spec 6020 522 6021
spec 102 1660 1552
mp 5998 6022 6023
mp 5994 6024 1552
mp 5879 5979 6025
= 179 435
imp 6027 89
all 6028
imp 6029 89
* 1 435
+ 6031 17
= 374 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
subst 6039 5 529 1552 1552
mp 5867 6026 6040
subst 5852 522 1 6041 1552
subst 5835 529 5 5836 6042
mp 1134 1552 6043
intro 6044
mp 5492 5816 6045
intro 6046
dne 6047
intro 6048
intro 6049
gen 6050
gen 6051
mp 4845 1552 6052
mp 5243 6053 1552
intro 6054
mp 5246 5490 6055
intro 6056
mp 5249 5429 6057
intro 6058
mp 5427 5428 6059
intro 6060
intro 6061
mp 5272 1552 1552
intro 6063
intro 6064
mp 5274 1552 6065
intro 6066
dne 6067
mp 5272 6062 6068
intro 6069
mp 5243 1552 1552
intro 6071
intro 6072
mp 5274 1552 6073
intro 6074
dne 6075
mp 5243 6070 6076
intro 6077
mp 5275 6078 1552
mp 5386 1552 6079
intro 6080
gen 6081
mp 5277 1552 6082
intro 6083
dne 6084
mp 5347 1552 6085
intro 6086
gen 6087
mp 5280 5320 6088
intro 6089
dne 6090
intro 6091
mp 689 1552 1552
intro 6093
intro 6094
mp 965 1552 6095
intro 6096
dne 6097
mp 689 6092 6098
intro 6099
mp 963 1552 1552
intro 6101
intro 6102
mp 965 1552 6103
intro 6104
dne 6105
mp 963 6100 6106
intro 6107
mp 966 1552 1552
intro 6109
intro 6110
mp 968 1552 6111
intro 6112
dne 6113
mp 966 6108 6114
intro 6115
mp 792 1552 1552
intro 6117
intro 6118
mp 968 1552 6119
intro 6120
dne 6121
mp 792 6116 6122
intro 6123
mp 969 6124 1552
mp 5255 1552 6125
intro 6126
gen 6127
mp 971 1552 6128
intro 6129
dne 6130
mp 5228 1552 6131
intro 6132
gen 6133
mp 974 1552 6134
intro 6135
dne 6136
intro 6137
gen 6138
gen 6139
gen 6140
mp 1084 5201 6141
intro 6142
* 293 529
s 6144
= 7 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 5
= 700 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
imp 6158 89
all 6159
imp 1028 89
all 6161
imp 6162 89
= 2017 328
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 317 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
all 6173
spec 345 522 1552
spec 6174 374 6175
spec 6163 5 6176
= 179 6145
imp 6178 89
all 6179
imp 6180 89
+ 6150 17
= 700 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6181 6187
imp 6188 89
* 571 700
s 6190
= 7 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 5
= 1019 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
= 179 394
imp 6205 89
all 6206
imp 6207 89
* 1 394
+ 6209 17
= 522 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
= 7 394
imp 6218 89
all 6219
imp 6220 89
+ 6209 5
= 522 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
* 571 522
s 6230
= 179 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 17
= 529 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
= 7 6231
imp 6245 89
all 6246
imp 6247 89
+ 6236 5
= 529 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6248 6254
imp 6255 89
imp 6256 114
imp 6244 6257
* 573 529
s 6259
= 179 6260
imp 6261 89
all 6262
imp 6263 89
* 1 6260
+ 6265 17
= 700 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6264 6271
imp 6272 89
= 7 6260
imp 6274 89
all 6275
imp 6276 89
+ 6265 5
= 700 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6277 6283
imp 6284 89
imp 6285 114
imp 6273 6286
all 6287
* 293 700
s 6289
= 179 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 17
= 1019 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
= 7 6290
imp 6304 89
all 6305
imp 6306 89
+ 6295 5
= 1019 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6307 6313
imp 6314 89
imp 6315 114
imp 6303 6316
all 6317
all 6318
= 2017 472
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 470 6324
imp 6325 89
= 2017 627
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 626 6331
imp 6332 89
imp 6333 114
imp 6326 6334
all 6335
all 6336
all 6337
spec 640 374 1552
spec 6338 137 6339
spec 6319 17 6340
spec 6288 1 6341
spec 6258 5 6342
= 675 137
imp 6344 89
all 6345
imp 6346 89
= 572 374
imp 6348 89
all 6349
imp 6350 89
imp 6204 6256
imp 6351 6352
imp 693 5659
all 6354
spec 6355 17 1552
spec 6353 1 6356
mp 6347 6357 1552
mp 6158 6358 1552
mp 6229 6343 6359
mp 6217 6360 1552
subst 6204 1 5 6361 1552
mp 6189 1552 6362
intro 6363
gen 6364
mp 6160 6177 6365
intro 6366
dne 6367
intro 6368
intro 6369
intro 6370
gen 6371
gen 6372
gen 6373
gen 6374
gen 6375
gen 6376
gen 6377
mp 1053 6143 6378
intro 6379
= 51 785
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 783 6385
imp 6386 89
= 51 328
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 317 6392
imp 6393 89
s 4358
+ 6395 1
= 6396 802
imp 6397 89
all 6398
imp 6399 89
+ 807 4358
= 51 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 6400 6406
imp 6407 89
imp 6394 6408
imp 796 6409
all 6410
all 6411
imp 6387 89
imp 6412 6413
imp 6414 89
imp 6415 89
imp 6387 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
spec 1009 51 1552
s 1821
= 777 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 51
= 51 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
* 178 51
s 6437
= 7 6438
imp 6439 89
all 6440
imp 6441 89
* 1 6438
+ 6443 5
= 51 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6442 6449
imp 6450 89
* 5 122
s 6452
+ 6453 1
* 800 51
s 6455
= 6454 6456
imp 6457 89
all 6458
imp 6459 89
* 1 6456
+ 6461 6452
= 51 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6460 6467
imp 6468 89
imp 6451 6469
imp 796 6470
all 6471
all 6472
imp 6436 89
imp 6473 6474
imp 6475 89
imp 6476 89
imp 6436 6477
imp 6478 89
spec 6419 51 1552
+ 776 0
= 6481 6423
spec 6425 0 1552
= 6481 1
+ 51 51
= 1 6423
= 6423 1
= 1 6485
= 6485 1
s 3288
= 6490 203
refl 6490
law 6492
subst 6491 3288 51 3290 6493
addS 51 0
law 6495
subst 6489 6490 776 6494 6496
refl 6485
law 6498
subst 6488 6485 776 6497 6499
= 6423 203
refl 6423
law 6502
subst 6501 1821 51 1822 6503
subst 6487 776 6485 6500 6504
subst 6486 6423 6485 6505 6503
+ 6485 0
add0 6485
law 6508
+ 1 0
= 6481 6510
refl 6481
law 6512
subst 6511 776 6485 6500 6513
subst 6484 6507 6485 6509 6514
subst 6484 6485 6423 6506 6515
mp 6482 6483 6516
intro 6517
mp 6427 1552 6518
* 0 6423
+ 6520 51
= 51 6521
spec 6431 0 1552
= 1 6521
= 6521 1
+ 0 51
spec 3 51 1552
+ 1 51
= 6521 6528
= 6520 1
* 0 6485
spec 49 6485 1552
= 6520 48
refl 6520
law 6534
subst 6533 6423 6485 6505 6535
subst 6530 6531 0 6532 6536
refl 6521
law 6538
subst 6529 6520 0 6537 6539
subst 6525 6526 51 6527 6540
subst 6524 6521 51 6541 6539
mp 6522 6523 6542
intro 6543
mp 6433 6519 6544
intro 6545
mp 6436 1552 6546
= 179 17
imp 6548 89
all 6549
imp 6550 89
spec 191 5 1552
= 2 17
imp 6553 89
all 6554
imp 6555 89
= 675 0
imp 6557 89
all 6558
imp 6559 89
imp 107 5559
imp 6560 6561
= 572 17
imp 6563 89
all 6564
imp 6565 89
= 572 5
imp 6567 89
all 6568
imp 6569 89
imp 118 6570
imp 6566 6571
all 6572
spec 135 6 1552
spec 6573 0 6574
spec 6562 5 6575
mp 796 6576 1552
spec 107 5 1552
mp 6556 6577 6578
mp 6551 6552 6579
intro 6580
dne 6581
intro 6582
intro 6583
gen 6584
gen 6585
mp 6473 1552 6586
mp 6436 6587 6546
intro 6588
mp 6476 6547 6589
intro 6590
mp 6479 6480 6591
intro 6592
mp 6421 6422 6593
intro 6594
gen 6595
mp 1012 6380 6596
intro 6597
imp 898 239
all 6599
imp 977 6600
all 6601
imp 843 239
all 6603
ind 977
imp 4814 749
spec 845 5 1552
spec 6606 1 6607
mp 843 6608 1552
subst 1563 1 51 6609 1740
spec 102 51 1552
subst 239 51 1 6610 6611
intro 6612
gen 6613
mp 6604 6605 6614
= 5 2775
imp 6616 89
imp 2015 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 4770 6622
imp 4179 89
imp 3960 6624
all 6625
spec 959 17 1552
spec 6626 5 6627
spec 6623 1 6628
mp 898 6629 1552
mp 950 1552 1552
intro 6631
intro 6632
mp 952 1552 6633
intro 6634
dne 6635
subst 4347 5 949 6636 4349
spec 246 1 1552
spec 245 122 6638
spec 2016 1 1552
mp 948 1552 1552
intro 6641
intro 6642
mp 952 1552 6643
intro 6644
dne 6645
mp 948 6640 6646
mp 239 6639 6647
mp 369 6648 1552
subst 239 949 5 6637 6649
mp 235 1552 6650
intro 6651
gen 6652
mp 955 6630 6653
intro 6654
dne 6655
intro 6656
gen 6657
intro 6658
gen 6659
mp 6602 6615 6660
intro 6661
gen 6662
mp 980 6598 6663
intro 6664
imp 4838 89
= 122 2502
imp 6667 89
imp 2976 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
* 573 17
s 6674
= 7 6675
imp 6676 89
all 6677
imp 6678 89
* 1 6675
+ 6680 5
= 122 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6679 6686
imp 6687 89
imp 6688 89
all 6689
imp 5400 89
all 6691
imp 6692 89
all 6693
spec 345 5 1552
spec 6694 1 6695
spec 343 122 6696
= 137 2548
imp 6698 89
imp 3158 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
spec 6702 1 1552
= 137 785
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 783 6710
imp 6711 89
= 522 328
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 317 6717
imp 6718 89
= 522 1127
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 1126 6724
imp 6725 89
imp 6719 6726
imp 1200 6727
all 6728
all 6729
= 179 1205
imp 6731 89
all 6732
imp 6733 89
+ 1210 17
= 137 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6734 6740
imp 6741 89
imp 6742 89
imp 6730 6743
imp 6744 89
imp 6745 89
imp 6712 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
spec 2974 17 1552
= 777 5469
imp 6753 89
all 6754
imp 6755 89
+ 5474 51
= 122 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6756 6762
imp 6763 89
* 800 137
s 6765
= 905 6766
imp 6767 89
all 6768
imp 6769 89
* 1 6766
+ 6771 903
= 374 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6770 6777
imp 6778 89
imp 1043 6779
imp 902 6780
all 6781
all 6782
imp 6783 6689
imp 6784 89
imp 6785 89
imp 6764 6786
imp 6787 89
spec 6749 5 1552
mp 6764 1552 1552
= 675 3065
imp 6791 89
all 6792
imp 6793 89
* 1760 374
s 6795
= 1122 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 1120
= 522 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 6229 6809
imp 6794 6810
* 800 522
s 6812
= 2020 6813
imp 6814 89
all 6815
imp 6816 89
* 1 6813
+ 6818 2018
= 529 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6817 6824
imp 6825 89
imp 538 6826
imp 4952 6827
all 6828
spec 6829 5 1552
spec 6811 1 6830
+ 529 1
= 6832 1660
imp 6833 89
all 6834
imp 6835 89
= 675 700
imp 6837 89
all 6838
imp 6839 89
+ 700 1
= 6841 5
imp 6842 89
all 6843
imp 6844 89
imp 6845 5559
imp 6840 6846
spec 6573 522 6574
spec 6847 847 6848
mp 902 6849 1552
spec 112 522 1552
mp 6836 6850 6851
mp 4183 6831 6852
mp 1043 6853 1552
intro 6854
intro 6855
gen 6856
gen 6857
mp 6783 1552 6858
mp 6688 6859 1552
intro 6860
mp 6785 6790 6861
intro 6862
mp 6788 6789 6863
intro 6864
mp 6751 6752 6865
intro 6866
mp 2976 1552 6867
* 4187 17
s 6869
= 799 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 797
= 122 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
= 572 6870
imp 6884 89
all 6885
imp 6886 89
+ 6875 137
= 122 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
* 4846 122
s 6896
= 1602 6897
imp 6898 89
all 6899
imp 6900 89
* 1 6897
+ 6902 374
= 137 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6901 6908
imp 6909 89
= 7 6897
imp 6911 89
all 6912
imp 6913 89
+ 6902 5
= 137 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6914 6920
imp 6921 89
imp 6922 4994
imp 6910 6923
* 4956 137
s 6925
= 179 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 17
= 374 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6930 6937
imp 6938 89
= 7 6926
imp 6940 89
all 6941
imp 6942 89
+ 6931 5
= 374 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 114
imp 6939 6952
all 6953
imp 6229 114
imp 6217 6955
all 6956
all 6957
= 529 472
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 470 6963
imp 6964 89
= 529 627
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 626 6970
imp 6971 89
imp 6972 114
imp 6965 6973
all 6974
all 6975
all 6976
spec 640 17 1552
spec 6977 5 6978
spec 6958 571 6979
spec 6954 122 6980
spec 6924 2502 6981
mp 6895 6982 1552
= 1602 573
imp 6984 89
all 6985
imp 6986 89
= 3762 847
imp 6988 89
all 6989
imp 6990 89
* 847 122
s 6992
= 7 6993
imp 6994 89
all 6995
imp 6996 89
* 1 6993
+ 6998 5
= 137 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6997 7004
imp 7005 89
= 854 6897
imp 7007 89
all 7008
imp 7009 89
+ 6902 852
= 137 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
imp 7006 7018
imp 6991 7019
imp 4183 6780
all 7021
spec 7022 137 1552
spec 7020 1 7023
spec 102 571 1552
mp 6987 7024 7025
mp 6688 7026 1552
mp 6883 6983 7027
mp 6667 6868 7028
intro 7029
mp 6670 6705 7030
intro 7031
mp 6704 1552 7032
intro 7033
gen 7034
mp 6690 6697 7035
intro 7036
dne 7037
intro 7038
mp 886 1552 1552
intro 7040
intro 7041
mp 888 1552 7042
intro 7043
dne 7044
mp 886 7039 7045
intro 7046
mp 870 1552 1552
intro 7048
intro 7049
mp 888 1552 7050
intro 7051
dne 7052
mp 870 7047 7053
intro 7054
mp 889 1552 1552
intro 7056
intro 7057
mp 891 1552 7058
intro 7059
dne 7060
mp 889 7055 7061
intro 7062
mp 891 1552 6119
intro 7064
dne 7065
mp 792 7063 7066
intro 7067
mp 892 7068 1552
mp 6673 1552 7069
intro 7070
gen 7071
mp 894 1552 7072
intro 7073
dne 7074
mp 6666 1552 7075
intro 7076
gen 7077
mp 897 1552 7078
intro 7079
dne 7080
intro 7081
gen 7082
gen 7083
gen 7084
mp 960 6665 7085
intro 7086
= 17 51
= 572 5469
imp 7089 89
all 7090
imp 7091 89
+ 5474 137
= 122 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7092 7098
imp 7099 89
imp 5482 2928
imp 7100 7101
= 179 5431
imp 7103 89
all 7104
imp 7105 89
+ 5436 17
= 137 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7106 7112
imp 7113 89
= 7 5431
imp 7115 89
all 7116
imp 7117 89
+ 5436 5
= 137 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 114
imp 7114 7127
all 7128
= 522 472
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 470 7134
imp 7135 89
= 522 627
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 626 7141
imp 7142 89
imp 7143 114
imp 7136 7144
all 7145
all 7146
all 7147
spec 640 5 1552
spec 7148 1 7149
spec 638 0 7150
spec 7129 17 7151
spec 7102 51 7152
mp 831 7153 1552
mp 792 7154 1552
intro 7155
mp 831 1552 1552
intro 7157
intro 7158
mp 833 1552 7159
intro 7160
dne 7161
mp 831 7156 7162
intro 7163
mp 819 1552 1552
intro 7165
intro 7166
mp 833 1552 7167
intro 7168
dne 7169
mp 819 7164 7170
intro 7171
mp 834 1552 1552
intro 7173
intro 7174
mp 836 1552 7175
intro 7176
dne 7177
mp 834 7172 7178
intro 7179
mp 836 1552 6119
intro 7181
dne 7182
mp 792 7180 7183
intro 7184
mp 837 7185 1552
mp 7088 1552 7186
intro 7187
gen 7188
mp 839 1552 7189
intro 7190
dne 7191
mp 1570 1552 7192
intro 7193
gen 7194
mp 842 1552 7195
intro 7196
dne 7197
intro 7198
gen 7199
gen 7200
mp 846 7087 7201
intro 7202
= 4371 17
spec 3022 59 1552
* 374 69
= 7206 1
* 2866 5
= 7208 1
= 7208 64
refl 4370
law 7211
subst 7210 1337 122 1552 7212
subst 7209 248 17 1552 7213
= 1 7208
* 2866 1
* 374 70
= 7216 7217
* 1443 1
* 522 59
= 7219 7220
all 7221
spec 86 137 1552
spec 7222 5 7223
spec 7218 1 7224
subst 7215 4370 4371 7225 7212
subst 7207 4370 17 7214 7226
mp 7204 7205 7227
intro 7228
mp 3024 1552 7229
intro 7230
gen 7231
mp 251 1552 7232
intro 7233
dne 7234
mp 2814 1552 7235
intro 7236
gen 7237
mp 251 1552 7238
intro 7239
dne 7240
intro 7241
intro 7242
gen 7243
gen 7244
gen 7245
mp 775 7203 7246
intro 7247
= 1339 1412
imp 7249 89
all 7250
+ 2284 1
= 7252 137
imp 7253 89
all 7254
imp 7255 89
subst 4996 17 0 1552 5004
spec 97 137 1552
subst 1946 0 17 7257 7258
intro 7259
= 123 0
imp 7261 89
all 7262
imp 7263 89
spec 756 17 1552
+ 0 137
= 2535 7266
imp 7267 89
all 7268
imp 7269 89
+ 0 5
= 2539 7271
imp 7272 89
all 7273
imp 7274 89
= 138 0
imp 7276 89
all 7277
imp 7278 89
imp 7275 7279
+ 485 1
= 7281 18
imp 7282 89
all 7283
imp 7284 89
= 1295 17
imp 7286 89
all 7287
imp 7288 89
imp 7285 7289
all 7290
spec 176 17 1552
spec 7291 0 7292
spec 7280 122 7293
= 7252 7266
imp 7295 89
all 7296
imp 7297 89
= 2535 2284
imp 7299 89
all 7300
imp 7301 89
+ 2477 1
+ 374 137
= 7303 7304
imp 7305 89
all 7306
imp 7307 89
+ 7304 1
= 7309 5
imp 7310 89
all 7311
imp 7312 89
= 7303 5
imp 7314 89
all 7315
imp 7316 89
imp 7313 7317
imp 7308 7318
+ 0 122
+ 374 522
+ 7321 1
= 7322 17
imp 7323 89
all 7324
imp 7325 89
= 7322 5
imp 7327 89
all 7328
imp 7329 89
imp 118 7330
imp 7326 7331
all 7332
spec 135 1381 1552
spec 7333 1412 7334
spec 7319 7320 7335
= 1381 1412
= 2466 1
imp 7338 7317
spec 120 1381 1552
spec 7339 1412 7340
= 1 2284
spec 2529 17 2530
refl 1412
law 7344
subst 7342 1412 1381 7343 7345
mp 7337 7341 7346
mp 7302 7336 7347
= 138 7266
imp 7349 89
all 7350
imp 7351 89
= 7309 374
imp 7353 89
all 7354
imp 7355 89
= 1295 5
imp 7357 89
all 7358
imp 7359 89
imp 7360 7313
imp 7356 7361
+ 522 374
+ 7363 1
= 7364 17
imp 7365 89
all 7366
imp 7367 89
= 7364 5
imp 7369 89
all 7370
imp 7371 89
imp 118 7372
imp 7368 7373
all 7374
spec 135 1412 1552
spec 7375 122 7376
spec 7362 7320 7377
mp 7256 7378 1552
= 122 7320
imp 4994 7360
spec 120 122 1552
spec 7381 7320 7382
= 1 7266
spec 3 122 1552
refl 7320
law 7386
subst 7384 7320 122 7385 7387
mp 7380 7383 7388
mp 7352 7379 7389
mp 7298 7348 7390
mp 7270 7294 7391
mp 7264 7265 7392
mp 1300 7260 7393
intro 7394
+ 1379 1
= 7396 137
imp 7397 89
all 7398
imp 7399 89
= 7252 1379
imp 7401 89
all 7402
imp 7403 89
= 7309 2486
imp 7405 89
all 7406
imp 7407 89
+ 2486 1
= 7409 5
imp 7410 89
all 7411
imp 7412 89
imp 7413 7313
imp 7408 7414
spec 7375 1339 7376
spec 7415 122 7416
= 1412 1339
= 2284 1
imp 7419 7313
spec 120 1412 1552
spec 7420 1339 7421
= 1 1379
refl 1339
law 7424
subst 7423 1339 1412 1552 7425
mp 7418 7422 7426
mp 7404 7417 7427
+ 2866 1
= 7429 137
imp 7430 89
all 7431
imp 7432 89
= 7396 2866
imp 7434 89
all 7435
imp 7436 89
= 7409 3457
imp 7438 89
all 7439
imp 7440 89
+ 3457 1
= 7442 5
imp 7443 89
all 7444
imp 7445 89
imp 7446 7413
imp 7441 7447
+ 2676 1
= 7449 17
imp 7450 89
all 7451
imp 7452 89
= 7449 5
imp 7454 89
all 7455
imp 7456 89
imp 118 7457
imp 7453 7458
all 7459
spec 135 1339 1552
spec 7460 1337 7461
spec 7448 122 7462
= 1295 374
imp 7464 89
all 7465
imp 7466 89
= 3299 522
imp 7468 89
all 7469
imp 7470 89
= 7409 1443
imp 7472 89
all 7473
imp 7474 89
imp 118 7475
imp 7471 7476
= 6832 529
imp 7478 89
all 7479
imp 7480 89
* 529 17
+ 7482 1
= 7483 1885
imp 7484 89
all 7485
imp 7486 89
imp 118 7487
imp 7481 7488
all 7489
= 6841 122
imp 7491 89
all 7492
imp 7493 89
* 700 17
+ 7495 1
= 7496 158
imp 7497 89
all 7498
imp 7499 89
imp 118 7500
imp 7494 7501
all 7502
all 7503
spec 167 137 1552
spec 7504 137 7505
spec 7490 1 7506
spec 7477 5 7507
spec 102 137 1552
mp 7467 7508 7509
imp 282 274
spec 216 5 1552
spec 7511 1 7512
mp 210 7513 1552
mp 214 7510 7514
mp 7437 7463 7515
= 1337 122
= 2866 1
imp 7518 7446
spec 120 1337 1552
spec 7519 122 7520
mp 7517 7521 1552
mp 7433 7516 7522
mp 7400 7428 7523
mp 7256 7395 7524
mp 3024 1552 7525
intro 7526
= 1445 137
imp 7528 89
all 7529
imp 7530 89
spec 7529 1 1552
= 2301 2284
+ 1 1443
= 7534 2528
= 1443 137
imp 7535 7536
+ 1 7482
= 7538 13
= 7482 5
imp 7539 7540
all 7541
spec 46 1314 1552
spec 7542 122 7543
spec 7537 137 7544
= 2119 1
+ 2866 1314
+ 3457 1443
= 7548 1
* 374 25
* 522 145
= 7551 1
= 7551 1445
refl 7550
law 7554
subst 7553 25 5 1552 7555
subst 7552 1379 2284 1552 7556
= 1 7551
* 522 123
+ 3457 1445
= 7559 7560
* 529 8
+ 1885 1887
= 7562 7563
all 7564
spec 74 374 1552
spec 7565 17 7566
spec 7561 1 7567
subst 7558 7550 7547 7568 7555
subst 7549 7550 2284 7557 7569
= 2119 7534
= 1 3457
refl 2866
law 7573
subst 7572 2866 137 1552 7574
refl 2301
law 7576
subst 7571 137 2866 7575 7577
subst 7546 7547 2284 7570 7578
mp 7533 7545 7579
mp 3021 7532 7580
intro 7581
mp 7531 1552 7582
intro 7583
gen 7584
mp 117 1552 7585
intro 7586
dne 7587
mp 3024 1552 7588
intro 7589
mp 210 7527 7590
intro 7591
dne 7592
mp 3024 1552 7593
intro 7594
gen 7595
mp 7251 1552 7596
intro 7597
dne 7598
mp 2814 1552 7599
intro 7600
gen 7601
mp 251 1552 7602
intro 7603
dne 7604
intro 7605
intro 7606
gen 7607
gen 7608
gen 7609
mp 770 7248 7610
intro 7611
spec 224 1 1552
spec 223 0 7613
mp 755 7614 1552
spec 107 1 1552
mp 107 7615 7616
intro 7617
gen 7618
mp 757 7612 7619
intro 7620
spec 743 1 1552
spec 742 51 7622
mp 748 7623 1552
spec 92 1 1552
mp 92 7624 7625
intro 7626
gen 7627
mp 751 7621 7628
intro 7629
imp 2942 89
imp 274 1571
imp 131 7632
spec 224 5 1552
spec 7633 1 7634
imp 202 131
imp 765 7636
spec 733 5 1552
spec 7637 1 7638
mp 730 7639 1552
mp 202 7640 1552
mp 118 7635 7641
spec 733 1 1552
spec 732 5 7643
mp 278 7644 1552
mp 7631 7645 1552
mp 214 7642 7646
mp 114 1552 7647
intro 7648
subst 4347 5 0 1552 4349
subst 114 0 5 7650 1552
intro 7651
= 48 17
imp 7653 89
all 7654
imp 7655 89
spec 739 5 1552
subst 426 1 0 1552 1552
mp 7656 7657 7658
mp 2942 7652 7659
subst 1563 1 5 7660 1740
mp 114 1552 7661
intro 7662
mp 202 7649 7663
intro 7664
dne 7665
mp 114 1552 7666
intro 7667
subst 1563 1 0 1552 1740
subst 1571 0 1 7669 1552
intro 7670
spec 739 1 1552
subst 278 5 0 1552 1552
mp 738 7672 7673
mp 201 7671 7674
mp 114 1552 7675
intro 7676
mp 7631 7668 7677
intro 7678
dne 7679
intro 7680
intro 7681
gen 7682
gen 7683
mp 744 7630 7684
intro 7685
spec 49 1 1552
* 0 5
= 1 7688
refl 48
law 7690
subst 7689 48 5 1552 7691
subst 1571 48 0 7687 7692
mp 2942 1552 7693
intro 7694
gen 7695
mp 737 1552 7696
intro 7697
dne 7698
intro 7699
gen 7700
mp 740 7686 7701
intro 7702
+ 158 1
= 7704 17
imp 7705 89
all 7706
imp 7707 89
= 123 158
imp 7709 89
all 7710
imp 7711 89
= 138 156
imp 7713 89
all 7714
imp 7715 89
= 157 5
imp 7717 89
all 7718
imp 7719 89
imp 7720 645
imp 7716 7721
imp 118 7360
imp 7289 7723
all 7724
spec 135 17 1552
spec 7725 70 7726
spec 7722 5 7727
= 138 1337
imp 7729 89
all 7730
imp 7731 89
imp 239 7732
spec 269 17 1552
spec 7733 1 7734
spec 3278 1 3279
mp 107 7736 7616
subst 201 0 1 1552 3319
mp 201 1552 7738
intro 7739
mp 3276 7737 7740
mp 239 7735 7741
mp 7712 7728 7742
imp 2419 7720
spec 120 70 1552
spec 7744 5 7745
mp 727 7746 1552
mp 7708 7743 7747
intro 7748
= 158 248
subst 7750 1 0 1552 2438
subst 2419 2413 0 2443 7751
subst 1571 70 0 7752 2439
mp 2942 1552 7753
intro 7754
mp 202 7749 7755
mp 127 1552 7756
intro 7757
gen 7758
mp 729 1552 7759
intro 7760
dne 7761
intro 7762
intro 7763
gen 7764
gen 7765
mp 734 7703 7766
intro 7767
imp 373 278
imp 239 7769
all 7770
+ 2120 1
= 7772 5
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7771 7777
imp 7778 89
imp 7779 89
imp 239 7780
imp 7781 89
imp 7782 89
all 7783
+ 522 122
+ 7785 1
= 7786 5
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 281 7791
imp 7792 89
imp 7793 89
imp 239 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
spec 291 123 1552
spec 7799 5 7800
imp 1028 335
imp 902 7802
all 7803
all 7804
imp 7805 89
imp 1101 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 709 660
imp 693 7815
all 7816
all 7817
imp 7818 89
all 7819
= 8 374
imp 7821 89
all 7822
imp 7823 89
imp 7824 278
imp 239 7825
all 7826
= 3299 5
imp 7828 89
all 7829
imp 7830 89
imp 1028 660
imp 902 7832
all 7833
all 7834
imp 7835 89
all 7836
imp 7837 89
imp 7831 7838
imp 7827 7839
imp 239 7840
= 6832 5
imp 7842 89
all 7843
imp 7844 89
imp 5658 660
imp 521 7846
all 7847
all 7848
imp 7849 89
all 7850
imp 7851 89
imp 7845 7852
imp 281 7853
imp 239 7854
all 7855
= 2978 531
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 528 7861
imp 7862 89
imp 7863 660
imp 521 7864
all 7865
all 7866
imp 7867 89
all 7868
imp 7869 89
imp 6845 7870
imp 281 7871
imp 239 7872
all 7873
all 7874
spec 673 137 1552
spec 7875 122 7876
spec 7856 17 7877
spec 7841 1 7878
mp 239 7879 1552
mp 7771 7880 1552
= 1295 2120
imp 7882 89
all 7883
imp 7884 89
= 3299 7785
imp 7886 89
all 7887
imp 7888 89
imp 7790 7831
imp 7889 7890
= 6832 17
imp 7892 89
all 7893
imp 7894 89
imp 118 7845
imp 7895 7896
all 7897
spec 135 137 1552
spec 7898 2538 7899
spec 7891 1 7900
= 2538 2538
spec 7883 5 1552
refl 2538
law 7904
mp 7902 7903 7905
intro 7906
mp 7885 7901 7907
mp 7776 7908 1552
mp 7360 7881 7909
imp 5658 335
imp 1200 7911
all 7912
all 7913
imp 7914 89
imp 1614 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
* 573 122
s 7924
= 572 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 137
= 5 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
= 137 5261
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 5259 7943
imp 7944 89
= 122 5261
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 5259 7950
imp 7951 89
imp 7945 7952
imp 902 7953
all 7954
all 7955
imp 7956 89
imp 7938 7957
imp 7958 89
imp 7959 89
all 7960
imp 7824 426
imp 239 7962
all 7963
= 8 522
imp 7965 89
all 7966
imp 7967 89
imp 7968 507
imp 239 7969
all 7970
* 847 137
s 7972
= 179 7973
imp 7974 89
all 7975
imp 7976 89
* 1 7973
+ 7978 17
= 5 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7977 7984
imp 7985 89
= 374 531
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 528 7991
imp 7992 89
imp 7993 545
imp 1200 7994
all 7995
all 7996
imp 7997 89
imp 7986 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 274 8003
imp 7971 8004
imp 503 8005
imp 274 378
imp 239 8007
all 8008
= 5 6210
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 6208 8014
imp 8015 89
= 522 702
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 699 8021
imp 8022 89
= 122 702
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 699 8028
imp 8029 89
imp 8023 8030
imp 521 8031
all 8032
all 8033
imp 8034 89
imp 8016 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 373 8040
imp 8009 8041
imp 369 8042
all 8043
spec 561 1 1552
spec 560 5 8045
spec 8044 122 8046
spec 8006 17 8047
mp 235 8048 1552
mp 7964 8049 1552
= 7786 17
imp 8051 89
all 8052
imp 8053 89
= 123 7785
imp 8055 89
all 8056
imp 8057 89
+ 529 137
= 138 8059
imp 8060 89
all 8061
imp 8062 89
+ 8059 1
= 8064 5
imp 8065 89
all 8066
imp 8067 89
imp 8068 645
imp 8063 8069
spec 7725 2120 7726
spec 8070 5 8071
+ 17 374
= 8073 2120
spec 8056 374 1552
spec 4450 374 4451
mp 8074 8075 8076
intro 8077
mp 8058 8072 8078
mp 8054 8079 1552
mp 127 8050 8080
= 3762 1662
imp 8082 89
all 8083
imp 8084 89
+ 1667 522
= 17 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
imp 5681 335
imp 1656 8094
all 8095
all 8096
imp 8097 89
imp 8093 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
spec 8104 1 1552
imp 1028 7952
imp 902 8108
all 8109
all 8110
imp 8111 89
imp 7938 8112
imp 8113 89
spec 7918 17 1552
mp 7938 1552 1552
= 374 5580
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 5578 8121
imp 8122 89
= 137 5580
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 5578 8128
imp 8129 89
imp 8123 8130
imp 6840 8131
= 374 702
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 699 8137
imp 8138 89
imp 8023 8139
imp 1656 8140
all 8141
spec 8142 5 1552
spec 8132 1 8143
mp 902 8144 1552
* 293 1019
s 8146
= 7 8147
imp 8148 89
all 8149
imp 8150 89
* 1 8147
+ 8152 5
= 2017 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8151 8158
imp 8159 89
imp 8160 8123
imp 6840 8161
imp 5681 8023
imp 1656 8163
all 8164
spec 8165 5 1552
spec 8162 1 8166
mp 902 8167 1552
mp 1028 8168 1552
mp 7945 8145 8169
intro 8170
intro 8171
gen 8172
gen 8173
mp 8111 8116 8174
intro 8175
mp 8114 8115 8176
intro 8177
mp 7920 8107 8178
intro 8179
intro 8180
mp 7956 1552 1552
intro 8182
intro 8183
mp 7958 1552 8184
intro 8185
dne 8186
mp 7956 8181 8187
intro 8188
intro 8116
intro 8190
mp 7958 1552 8191
intro 8192
dne 8193
mp 7938 8189 8194
intro 8195
mp 7959 8196 1552
mp 8106 1552 8197
intro 8198
gen 8199
mp 7961 8081 8200
intro 8201
dne 8202
mp 7923 1552 8203
intro 8204
gen 8205
mp 7820 7910 8206
intro 8207
dne 8208
intro 8209
mp 7776 1552 1552
intro 8211
intro 8212
mp 7778 1552 8213
intro 8214
dne 8215
mp 7776 8210 8216
intro 8217
mp 7771 1552 1552
intro 8219
intro 8220
mp 7778 1552 8221
intro 8222
dne 8223
mp 7771 8218 8224
intro 8225
mp 7779 1552 1552
intro 8227
intro 8228
mp 7781 1552 8229
intro 8230
dne 8231
mp 7779 8226 8232
intro 8233
mp 239 1552 1552
intro 8235
intro 8236
mp 7781 1552 8237
intro 8238
dne 8239
mp 239 8234 8240
intro 8241
mp 7782 8242 1552
mp 7814 1552 8243
intro 8244
gen 8245
mp 7784 7801 8246
intro 8247
dne 8248
gen 8249
gen 8250
gen 8251
gen 8252
mp 726 7768 8253
intro 8254
= 179 137
imp 8256 89
all 8257
imp 8258 89
imp 709 7952
imp 8259 8260
all 8261
all 8262
imp 8263 89
all 8264
imp 8265 89
imp 274 8266
all 8267
= 25 17
imp 8269 89
all 8270
imp 8271 89
spec 8267 5 1552
spec 102 5 1552
mp 8272 8273 8274
intro 8275
= 179 571
imp 8277 89
all 8278
imp 8279 89
imp 8280 8260
all 8281
all 8282
imp 8283 89
all 8284
imp 8285 89
imp 433 8286
imp 8267 8287
all 8288
imp 796 661
all 8290
all 8291
imp 8292 89
all 8293
imp 8294 89
imp 6556 8295
ind 8267
= 0 328
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 317 8302
imp 8303 89
imp 5268 8304
imp 796 8305
all 8306
all 8307
spec 8293 0 1552
mp 8308 8309 6586
intro 8310
intro 8311
mp 8296 8297 8312
mp 274 1552 1552
imp 1028 545
imp 1756 8315
all 8316
all 8317
imp 8318 89
all 8319
imp 8320 89
imp 5587 89
all 8322
imp 709 89
all 8324
imp 8325 89
= 1019 328
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 317 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
all 8336
spec 345 374 1552
spec 8337 137 8338
spec 8326 5 8339
imp 5658 8030
imp 851 8341
all 8342
all 8343
imp 8344 89
all 8345
imp 8346 89
* 571 374
s 8348
= 179 8349
imp 8350 89
all 8351
imp 8352 89
* 1 8349
+ 8354 17
= 5 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8353 8360
imp 8361 89
imp 8139 8030
imp 693 8363
all 8364
all 8365
imp 8366 89
imp 8362 8367
imp 8368 89
imp 8369 89
all 8370
imp 7824 1322
imp 239 8372
all 8373
* 573 522
s 8375
= 179 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 17
= 5 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
= 522 1021
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 1018 8394
imp 8395 89
= 122 1021
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 1018 8401
imp 8402 89
imp 8396 8403
imp 902 8404
all 8405
all 8406
imp 8407 89
imp 8389 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 7824 8413
imp 8374 8414
imp 1291 8415
= 59 529
imp 8417 89
all 8418
imp 8419 89
imp 274 8420
imp 239 8421
all 8422
= 5 6182
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 6181 8428
imp 8429 89
= 529 5651
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 5649 8435
imp 8436 89
= 122 5651
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 5649 8442
imp 8443 89
imp 8437 8444
imp 521 8445
all 8446
all 8447
imp 8448 89
imp 8430 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 7968 8454
imp 8423 8455
imp 3097 8456
all 8457
= 700 531
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 528 8463
imp 8464 89
imp 8465 545
imp 521 8466
all 8467
all 8468
imp 8469 89
imp 517 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 274 8475
imp 510 8476
imp 503 8477
all 8478
all 8479
spec 561 5 1552
spec 8480 122 8481
spec 8458 17 8482
spec 8416 1 8483
mp 369 8484 1552
= 8 529
imp 8486 89
all 8487
imp 8488 89
imp 8489 1322
imp 239 8490
spec 8491 1 1552
mp 239 8492 1552
= 138 522
imp 8494 89
all 8495
imp 8496 89
= 25 374
imp 8498 89
all 8499
imp 8500 89
imp 7360 118
imp 8501 8502
spec 135 1 1552
spec 134 122 8504
spec 8503 374 8505
mp 373 8506 1552
mp 8497 8507 1552
mp 7968 8493 8508
intro 8509
intro 8510
gen 8511
mp 381 8485 8512
= 6832 137
imp 8514 89
all 8515
imp 8516 89
imp 6845 118
imp 5798 8518
spec 134 522 8504
spec 8519 122 8520
* 571 529
s 8522
= 7 8523
imp 8524 89
all 8525
imp 8526 89
* 1 8523
+ 8528 5
= 700 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8527 8534
imp 8535 89
= 8 700
imp 8537 89
all 8538
imp 8539 89
imp 8536 8540
= 8 1019
imp 8542 89
all 8543
imp 8544 89
imp 1028 8545
all 8546
= 8 2017
imp 8548 89
all 8549
imp 8550 89
imp 6170 8551
all 8552
all 8553
spec 566 522 1552
spec 8554 374 8555
spec 8547 17 8556
spec 8541 1 8557
mp 5587 8558 1552
mp 8489 8521 8559
mp 8517 8560 1552
mp 373 8513 8561
imp 5681 8403
imp 4183 8563
all 8564
all 8565
imp 8566 89
all 8567
imp 8568 89
spec 8567 1 1552
= 5 374
imp 8571 89
= 675 529
imp 8573 89
all 8574
imp 8575 89
= 522 6308
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 6307 8581
imp 8582 89
= 137 6308
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 6307 8588
imp 8589 89
imp 8583 8590
imp 8576 8591
= 374 5651
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 5649 8597
imp 8598 89
imp 8437 8599
imp 1200 8600
all 8601
spec 8602 5 1552
spec 8592 1 8603
mp 693 8604 1552
* 293 2017
s 8606
= 7 8607
imp 8608 89
all 8609
imp 8610 89
* 1 8607
+ 8612 5
= 2978 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8611 8618
imp 8619 89
imp 8620 8583
imp 8576 8621
imp 5705 8437
imp 1200 8623
all 8624
spec 8625 5 1552
spec 8622 1 8626
mp 693 8627 1552
mp 5658 8628 1552
mp 8139 8605 8629
intro 8630
= 25 522
imp 8632 89
all 8633
imp 8634 89
spec 5801 374 5802
spec 5808 374 5809
mp 851 8637 1552
mp 8635 8636 8638
mp 8572 8639 1552
mp 693 8631 8640
mp 8030 1552 8641
intro 8642
* 6 700
s 8644
= 179 8645
imp 8646 89
all 8647
imp 8648 89
* 1 8645
+ 8650 17
= 137 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8649 8656
imp 8657 89
subst 4347 5 374 1552 4349
* 847 1019
s 8660
= 7 8661
imp 8662 89
all 8663
imp 8664 89
* 1 8661
+ 8666 5
= 2017 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8665 8672
imp 8673 89
* 1660 700
s 8675
= 7 8676
imp 8677 89
all 8678
imp 8679 89
* 1 8676
+ 8681 5
= 137 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8680 8687
imp 8688 89
= 572 8661
imp 8690 89
all 8691
imp 8692 89
+ 8666 137
= 2017 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 8693 8699
imp 8700 89
* 1660 2017
s 8702
= 1602 8703
imp 8704 89
all 8705
imp 8706 89
* 1 8703
+ 8708 374
= 2978 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8707 8714
imp 8715 89
= 7 8703
imp 8717 89
all 8718
imp 8719 89
+ 8708 5
= 2978 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8720 8726
imp 8727 89
imp 8728 4994
imp 8716 8729
* 3065 2978
s 8731
= 179 8732
imp 8733 89
all 8734
imp 8735 89
* 1 8732
+ 8737 17
= 3163 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 8736 8743
imp 8744 89
= 7 8732
imp 8746 89
all 8747
imp 8748 89
+ 8737 5
= 3163 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8749 8755
imp 8756 89
imp 8757 114
imp 8745 8758
all 8759
* 293 3163
s 8761
= 179 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 17
= 3213 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
= 7 8762
imp 8776 89
all 8777
imp 8778 89
+ 8767 5
= 3213 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8779 8785
imp 8786 89
imp 8787 114
imp 8775 8788
all 8789
all 8790
= 3589 472
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 470 8796
imp 8797 89
= 3589 627
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 626 8803
imp 8804 89
imp 8805 114
imp 8798 8806
all 8807
all 8808
all 8809
spec 640 1019 1552
spec 8810 700 8811
spec 8791 374 8812
spec 8760 122 8813
spec 8730 1 8814
mp 8701 8815 1552
mp 8674 8816 1552
subst 8689 122 1 8817 1552
intro 8818
* 6 2017
s 8820
= 179 8821
imp 8822 89
all 8823
imp 8824 89
* 1 8821
+ 8826 17
= 2978 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8825 8832
imp 8833 89
= 1 522
refl 374
law 8836
subst 8835 374 5 8659 8837
subst 8834 5 374 8838 1552
mp 8674 8819 8839
subst 8658 374 5 8659 8840
mp 8030 1552 8841
intro 8842
mp 8572 8643 8843
intro 8844
dne 8845
intro 8846
intro 8847
gen 8848
gen 8849
mp 8344 8570 8850
intro 8851
intro 8852
mp 8366 1552 1552
intro 8854
intro 8855
mp 8368 1552 8856
intro 8857
dne 8858
mp 8366 8853 8859
intro 8860
mp 8362 1552 1552
intro 8862
intro 8863
mp 8368 1552 8864
intro 8865
dne 8866
mp 8362 8861 8867
intro 8868
mp 8369 8869 1552
mp 8569 1552 8870
intro 8871
gen 8872
mp 8371 8562 8873
intro 8874
dne 8875
mp 8347 1552 8876
intro 8877
gen 8878
mp 8323 8340 8879
intro 8880
dne 8881
mp 8321 1552 8882
intro 8883
gen 8884
mp 8265 8314 8885
intro 8886
dne 8887
intro 8888
= 25 178
imp 8890 89
all 8891
imp 8892 89
imp 196 118
imp 8893 8894
spec 134 203 8504
spec 8895 17 8896
spec 112 1 1552
mp 112 8897 8898
mp 433 8899 1552
mp 274 8889 8900
intro 8901
intro 8902
gen 8903
mp 8289 8313 8904
mp 8268 8276 8905
intro 8906
intro 8907
intro 8908
gen 8909
gen 8910
gen 8911
gen 8912
mp 674 8255 8913
intro 8914
+ 480 5
= 8916 374
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 626 8921
imp 8922 89
+ 480 17
= 8924 374
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 470 8929
imp 8930 89
= 675 8349
imp 8932 89
all 8933
imp 8934 89
* 8349 1
+ 8936 122
= 8937 522
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8935 8942
imp 8943 89
= 7 8349
imp 8945 89
all 8946
imp 8947 89
+ 8936 5
= 8949 522
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8948 8954
imp 8955 89
imp 8956 1571
imp 8944 8957
* 8376 1
+ 8959 17
= 8960 529
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8380 8965
imp 8966 89
= 7 8376
imp 8968 89
all 8969
imp 8970 89
+ 8959 5
= 8972 529
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8971 8977
imp 8978 89
imp 8979 114
imp 8967 8980
all 8981
= 597 700
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 596 8987
imp 8988 89
= 299 700
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 297 8994
imp 8995 89
imp 8996 114
imp 8989 8997
all 8998
all 8999
spec 616 137 1552
spec 9000 312 9001
spec 8982 5 9002
spec 8958 1 9003
+ 8354 5
= 522 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 8948 9010
imp 9011 89
imp 9012 8956
* 524 1
+ 9014 5
= 9015 529
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 528 9020
imp 9021 89
imp 538 9022
all 9023
= 700 328
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 317 9029
imp 9030 89
= 319 700
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 317 9036
imp 9037 89
imp 9031 9038
all 9039
all 9040
spec 621 137 1552
spec 9041 122 9042
spec 9024 17 9043
spec 9013 5 9044
mp 479 9045 1552
mp 8931 9004 9046
spec 9013 1 9044
mp 634 9048 1552
mp 8923 9047 9049
intro 9050
intro 9051
gen 9052
gen 9053
gen 9054
gen 9055
gen 9056
mp 641 8915 9057
intro 9058
mp 317 1552 1552
intro 9060
intro 9061
mp 334 1552 9062
intro 9063
dne 9064
mp 317 1552 9065
mp 332 1552 1552
intro 9067
intro 9068
mp 334 1552 9069
intro 9070
dne 9071
spec 8926 1 1552
* 438 5
+ 9074 17
= 9075 1
= 1 374
refl 137
law 9078
subst 9077 137 328 1552 9079
= 9075 42
= 480 471
spec 66 313 1552
spec 9082 1 9083
refl 319
law 9085
subst 9081 318 327 9084 9086
subst 9076 328 137 9080 9087
mp 320 9073 9088
intro 9089
mp 8928 1552 9090
intro 9091
gen 9092
mp 331 9072 9093
intro 9094
dne 9095
mp 323 9066 9096
intro 9097
intro 9098
gen 9099
gen 9100
gen 9101
gen 9102
mp 622 9059 9103
intro 9104
imp 583 89
all 9106
+ 578 17
= 579 9108
= 2528 4449
= 137 122
imp 9110 9111
= 2587 13
= 374 5
imp 9113 9114
all 9115
spec 46 122 1552
spec 9116 17 9117
spec 9112 578 9118
+ 6674 137
= 9120 1
* 573 1
+ 9122 122
+ 6674 122
= 9123 9124
= 675 573
imp 9126 89
all 9127
imp 9128 89
= 572 847
imp 9130 89
all 9131
imp 9132 89
+ 922 122
= 9134 522
+ 9122 137
= 9136 522
imp 9137 214
imp 9135 9138
imp 9133 9139
= 1602 1660
imp 9141 89
all 9142
imp 9143 89
+ 1204 137
= 9145 529
* 847 1
+ 9147 374
= 9148 529
imp 9149 214
imp 9146 9150
imp 9144 9151
all 9152
= 3762 3065
imp 9154 89
all 9155
imp 9156 89
+ 1661 374
= 9158 700
* 1660 1
+ 9160 17
= 9161 700
imp 9162 214
imp 9159 9163
imp 9157 9164
all 9165
all 9166
= 572 3534
imp 9168 89
all 9169
imp 9170 89
+ 3132 122
= 9172 1019
* 3065 1
+ 9174 17
= 9175 1019
imp 9176 214
imp 9173 9177
imp 9171 9178
all 9179
all 9180
all 9181
= 579 2017
= 582 2017
imp 9184 214
imp 9183 9185
imp 577 9186
all 9187
all 9188
all 9189
all 9190
spec 591 374 1552
spec 9191 137 9192
spec 9182 17 9193
spec 9167 122 9194
spec 9153 1 9195
spec 9140 5 9196
mp 9129 9197 1552
mp 583 9198 1552
mp 580 9199 1552
mp 118 7635 9200
= 1602 847
imp 9202 89
all 9203
imp 9204 89
= 9120 522
= 9123 522
imp 9207 274
imp 9206 9208
imp 9205 9209
= 3762 1660
imp 9211 89
all 9212
imp 9213 89
+ 1204 374
= 9215 529
+ 9147 137
= 9217 529
imp 9218 214
imp 9216 9219
imp 9214 9220
all 9221
= 3037 3065
imp 9223 89
all 9224
imp 9225 89
+ 1661 522
= 9227 700
imp 9228 9163
imp 9226 9229
all 9230
all 9231
spec 9182 122 9193
spec 9232 17 9233
spec 9222 5 9234
spec 9210 1 9235
mp 577 9236 1552
mp 580 9237 1552
mp 583 9238 1552
mp 214 9201 9239
subst 4347 5 1 9240 4349
subst 1563 1 5 9241 1740
refl 9108
law 9243
subst 9125 5 1 9242 9244
= 1 9134
refl 582
law 9247
subst 9246 582 374 1552 9248
subst 3284 582 9108 9245 9249
subst 9121 374 9108 9250 1552
mp 9109 9119 9251
mp 4993 1552 9252
intro 9253
gen 9254
mp 9107 1552 9255
intro 9256
dne 9257
mp 37 1552 9258
intro 9259
gen 9260
mp 600 1552 9261
intro 9262
dne 9263
intro 9264
mp 608 1552 1552
intro 9266
intro 9267
mp 610 1552 9268
intro 9269
dne 9270
mp 608 9265 9271
intro 9272
mp 297 1552 1552
intro 9274
intro 9275
mp 610 1552 9276
intro 9277
dne 9278
mp 297 9273 9279
intro 9280
mp 611 9281 1552
intro 9282
mp 601 1552 1552
intro 9284
intro 9285
mp 603 1552 9286
intro 9287
dne 9288
mp 601 9283 9289
intro 9290
mp 596 1552 1552
intro 9292
intro 9293
mp 603 1552 9294
intro 9295
dne 9296
mp 596 9291 9297
intro 9298
mp 604 9299 1552
intro 9300
intro 9301
gen 9302
gen 9303
gen 9304
gen 9305
mp 617 9105 9306
intro 9307
s 9120
+ 9309 1
= 9310 9120
imp 9311 89
all 9312
imp 9313 89
spec 191 579 1552
+ 9134 1
= 9316 9120
imp 9317 89
all 9318
imp 9319 89
= 9310 9134
imp 9321 89
all 9322
imp 9323 89
+ 6992 374
s 9325
+ 9326 1
* 847 17
+ 9328 137
= 9327 9329
imp 9330 89
all 9331
imp 9332 89
+ 9329 1
= 9334 5
imp 9335 89
all 9336
imp 9337 89
= 9327 5
imp 9339 89
all 9340
imp 9341 89
imp 9338 9342
imp 9333 9343
* 1660 137
+ 9345 522
s 9346
+ 9347 1
= 9348 17
imp 9349 89
all 9350
imp 9351 89
= 9348 5
imp 9353 89
all 9354
imp 9355 89
imp 118 9356
imp 9352 9357
all 9358
s 579
spec 135 9360 1552
spec 9359 582 9361
spec 9344 579 9362
+ 6674 573
+ 9364 1
= 9365 9134
imp 9366 89
all 9367
imp 9368 89
= 9310 9364
imp 9370 89
all 9371
imp 9372 89
+ 6992 847
= 9327 9374
imp 9375 89
all 9376
imp 9377 89
+ 9374 1
= 9379 5
imp 9380 89
all 9381
imp 9382 89
imp 9383 9342
imp 9378 9384
+ 578 571
spec 9359 9386 9361
spec 9385 582 9387
+ 6674 571
+ 9389 1
= 9390 9364
imp 9391 89
all 9392
imp 9393 89
= 9310 9389
imp 9395 89
all 9396
imp 9397 89
+ 6992 573
= 9327 9399
imp 9400 89
all 9401
imp 9402 89
+ 9399 1
= 9404 5
imp 9405 89
all 9406
imp 9407 89
imp 9408 9342
imp 9403 9409
+ 578 293
spec 9359 9411 9361
spec 9410 9386 9412
= 9360 9411
= 9309 1
imp 9415 9342
spec 120 9360 1552
spec 9416 9411 9417
= 1 9389
addS 578 122
law 9420
refl 9411
law 9422
subst 9419 9411 9360 9421 9423
mp 9414 9418 9424
mp 9398 9413 9425
+ 6674 1
= 9427 6674
imp 9428 89
all 9429
imp 9430 89
+ 6992 1
= 9432 6992
imp 9433 89
all 9434
imp 9435 89
= 1602 5
imp 9437 89
all 9438
imp 9439 89
+ 6992 5
= 9404 9441
imp 9442 89
all 9443
imp 9444 89
imp 9440 9445
imp 9436 9446
+ 9345 1
= 9448 9345
imp 9449 89
all 9450
imp 9451 89
+ 9345 17
+ 9453 1
+ 9345 5
= 9454 9455
imp 9456 89
all 9457
imp 9458 89
imp 118 9459
imp 9452 9460
all 9461
+ 5980 1
= 9463 122
imp 9464 89
all 9465
imp 9466 89
+ 5980 17
+ 9468 1
= 9469 145
imp 9470 89
all 9471
imp 9472 89
imp 118 9473
imp 9467 9474
all 9475
all 9476
spec 154 578 1552
spec 9477 578 9478
spec 9462 293 9479
spec 9447 571 9480
spec 102 578 1552
mp 9431 9481 9482
mp 577 9483 1552
mp 9394 9426 9484
mp 9373 9388 9485
+ 922 1
= 9487 9134
imp 9488 89
all 9489
imp 9490 89
= 9365 922
imp 9492 89
all 9493
imp 9494 89
= 9379 9328
imp 9496 89
all 9497
imp 9498 89
+ 9328 1
= 9500 5
imp 9501 89
all 9502
imp 9503 89
imp 9504 9383
imp 9499 9505
+ 9345 1660
+ 9507 1
= 9508 17
imp 9509 89
all 9510
imp 9511 89
= 9508 5
imp 9513 89
all 9514
imp 9515 89
imp 118 9516
imp 9512 9517
all 9518
spec 135 9386 1552
spec 9519 581 9520
spec 9506 582 9521
* 573 178
+ 9523 1
= 9524 922
imp 9525 89
all 9526
imp 9527 89
= 9365 9523
imp 9529 89
all 9530
imp 9531 89
* 847 293
= 9379 9533
imp 9534 89
all 9535
imp 9536 89
+ 9533 1
= 9538 5
imp 9539 89
all 9540
imp 9541 89
imp 9542 9383
imp 9537 9543
* 571 6
spec 9519 9545 9520
spec 9544 581 9546
= 9386 9545
= 9364 1
imp 9549 9383
spec 120 9386 1552
spec 9550 9545 9551
= 1 9523
mulS 571 5
law 9554
refl 9545
law 9556
subst 9553 9545 9386 9555 9557
mp 9548 9552 9558
mp 9532 9547 9559
= 9538 1204
imp 9561 89
all 9562
imp 9563 89
imp 5559 9564
imp 6991 9565
= 3037 1660
imp 9567 89
all 9568
imp 9569 89
* 1660 17
+ 9571 1
= 9572 1661
imp 9573 89
all 9574
imp 9575 89
imp 118 9576
imp 9570 9577
all 9578
= 3066 122
imp 9580 89
all 9581
imp 9582 89
* 3065 17
+ 9584 1
= 9585 158
imp 9586 89
all 9587
imp 9588 89
imp 118 9589
imp 9583 9590
all 9591
all 9592
spec 167 571 1552
spec 9593 571 9594
spec 9579 6 9595
spec 9566 1 9596
mp 6987 9597 7025
mp 196 9598 1552
mp 9528 9560 9599
mp 9495 9522 9600
= 582 582
spec 9489 17 1552
mp 9602 9603 9248
intro 9604
mp 9491 9601 9605
mp 9369 9486 9606
mp 9324 9363 9607
= 582 579
= 9134 1
imp 9610 9338
spec 120 582 1552
spec 9611 579 9612
= 1 9120
refl 579
law 9615
subst 9614 579 374 1552 9616
subst 9610 374 579 9617 1552
mp 9609 9613 9618
mp 9320 9608 9619
mp 9314 9315 9620
intro 9621
imp 214 89
spec 569 1 1552
spec 568 5 9624
mp 9623 9625 1552
mp 196 9622 9626
intro 9627
dne 9628
intro 9629
intro 9630
intro 9631
gen 9632
gen 9633
gen 9634
gen 9635
gen 9636
gen 9637
mp 592 9308 9638
intro 9639
imp 1563 89
spec 220 1 1552
spec 219 5 9642
mp 214 9643 7514
spec 1572 1 1573
subst 1563 1 5 1552 1740
mp 114 9645 9646
mp 118 1552 9647
intro 9648
mp 9641 9644 9649
intro 9650
gen 9651
gen 9652
mp 570 9640 9653
intro 9654
+ 5 327
= 9656 137
spec 8499 327 1552
* 5 438
+ 17 9659
= 9660 1
spec 2836 327 2837
subst 9661 328 137 9080 9662
mp 9657 9658 9663
intro 9664
mp 8501 1552 9665
intro 9666
gen 9667
mp 331 9072 9668
intro 9669
dne 9670
intro 9671
gen 9672
gen 9673
gen 9674
gen 9675
mp 567 9655 9676
intro 9677
= 7 137
imp 9679 89
all 9680
imp 9681 89
* 6 374
s 9683
* 9684 1
* 8349 17
s 9686
= 9685 9687
imp 9688 89
all 9689
imp 9690 89
imp 9682 9691
all 9692
imp 9693 89
all 9694
imp 214 378
imp 239 9696
all 9697
* 6 522
s 9699
* 9700 1
* 5574 17
s 9702
= 9701 9703
imp 9704 89
all 9705
imp 9706 89
imp 433 9707
all 9708
imp 9709 89
all 9710
imp 9711 89
imp 9698 9712
imp 369 9713
spec 452 17 1552
spec 9714 5 9715
mp 503 9716 1552
mp 510 9717 1552
+ 8354 122
= 5 9719
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 8935 9724
imp 9725 89
imp 709 8030
imp 693 9727
all 9728
all 9729
imp 9730 89
imp 9726 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
s 9074
* 437 374
+ 9738 17
* 9737 9739
+ 374 9740
= 9741 472
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 470 9746
imp 9747 89
* 8376 122
s 9749
* 8375 529
+ 9751 137
* 9750 9752
+ 529 9753
= 9754 531
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 528 9759
imp 9760 89
imp 538 9761
imp 521 9762
all 9763
all 9764
imp 9765 89
imp 9748 9766
imp 9767 89
s 318
* 312 137
+ 9770 5
* 9769 9771
+ 137 9772
spec 9734 9773 1552
= 25 437
imp 9775 89
all 9776
imp 9777 89
imp 131 5807
spec 185 5 1552
spec 9779 312 9780
= 138 437
imp 9782 89
all 9783
imp 9784 89
= 25 137
imp 9786 89
all 9787
imp 9788 89
= 123 374
imp 9790 89
all 9791
imp 9792 89
imp 7360 131
imp 9793 9794
= 138 17
imp 9796 89
all 9797
imp 9798 89
imp 118 645
imp 9799 9800
all 9801
spec 135 5 1552
spec 9802 122 9803
spec 9795 312 9804
mp 9789 9805 1552
+ 5453 1
= 9807 437
imp 9808 89
all 9809
imp 9810 89
= 138 5453
imp 9812 89
all 9813
imp 9814 89
* 51 374
= 1295 9816
imp 9817 89
all 9818
imp 9819 89
+ 9816 1
= 9821 5
imp 9822 89
all 9823
imp 9824 89
imp 9825 7360
imp 9820 9826
= 3299 17
imp 9828 89
all 9829
imp 9830 89
imp 118 7831
imp 9831 9832
all 9833
spec 135 122 1552
spec 9834 5430 9835
spec 9827 312 9836
= 122 5430
spec 7381 5430 7382
= 1 5453
spec 56 122 1552
refl 5430
law 9842
subst 9840 5430 122 9841 9843
mp 9838 9839 9844
mp 9815 9837 9845
= 138 137
imp 9847 89
all 9848
imp 9849 89
= 226 293
imp 9851 89
all 9852
imp 9853 89
= 226 571
imp 9855 89
all 9856
imp 9857 89
= 9821 578
imp 9859 89
all 9860
imp 9861 89
imp 7360 9862
imp 9858 9863
= 226 573
imp 9865 89
all 9866
imp 9867 89
+ 5468 1
= 9869 922
imp 9870 89
all 9871
imp 9872 89
imp 118 9873
imp 9868 9874
all 9875
= 9869 158
imp 9877 89
all 9878
imp 9879 89
imp 118 9880
imp 503 9881
all 9882
all 9883
spec 167 51 1552
spec 9884 178 9885
spec 9876 122 9886
spec 9864 122 9887
spec 230 17 1552
mp 9854 9888 9889
spec 102 122 1552
mp 9850 9890 9891
mp 9811 9846 9892
mp 9785 9806 9893
mp 9778 9781 9894
mp 470 1552 9895
* 1 9771
+ 9897 137
* 9898 313
+ 9899 5
= 9773 9900
spec 9743 9898 1552
s 480
* 9903 9739
+ 374 9904
* 1 9739
+ 9906 374
* 9907 438
+ 9908 17
= 9905 9909
s 8936
* 8348 522
+ 9912 5
* 9911 9913
+ 522 9914
* 1 9913
+ 9916 522
* 9917 8349
+ 9918 5
= 9915 9919
all 9920
s 8959
* 8375 17
+ 9923 5
* 9922 9924
+ 17 9925
* 1 9924
+ 9927 17
* 9928 8376
+ 9929 5
= 9926 9930
all 9931
all 9932
spec 465 312 1552
spec 9933 137 9934
spec 9921 5 9935
spec 9910 1 9936
mp 9901 9902 9937
intro 9938
mp 9745 9896 9939
intro 9940
mp 9748 1552 9941
= 9014 9753
imp 9943 89
all 9944
imp 9945 89
* 6145 1
= 9947 5
imp 9948 89
all 9949
imp 9950 89
+ 700 5
= 9952 6182
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 6181 9957
imp 9958 89
imp 9951 9959
imp 6189 9960
+ 9912 122
* 9687 9962
= 179 6191
imp 9964 89
all 9965
imp 9966 89
+ 6196 17
= 1019 9968
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9967 9973
imp 9974 89
* 6191 1
= 9976 5
imp 9977 89
all 9978
imp 9979 89
+ 1019 5
= 9981 9968
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 9967 9986
imp 9987 89
imp 9980 9988
imp 9975 9989
all 9990
= 179 8147
imp 9992 89
all 9993
imp 9994 89
+ 8152 17
= 2017 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9995 10001
imp 10002 89
* 8147 1
= 10004 5
imp 10005 89
all 10006
imp 10007 89
+ 2017 5
= 10009 9996
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 9995 10014
imp 10015 89
imp 10008 10016
imp 10003 10017
all 10018
all 10019
= 2978 472
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 470 10025
imp 10026 89
+ 2978 5
= 10028 472
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 470 10033
imp 10034 89
imp 484 10035
imp 10027 10036
all 10037
all 10038
all 10039
spec 498 522 1552
spec 10040 374 10041
spec 10020 5 10042
spec 9991 1 10043
spec 9961 9963 10044
mp 538 10045 1552
= 9014 9750
imp 10047 89
all 10048
imp 10049 89
* 847 529
s 10051
* 10052 137
s 10053
= 9947 10054
imp 10055 89
all 10056
imp 10057 89
* 10054 5
= 9947 10059
imp 10060 89
all 10061
imp 10062 89
imp 10058 10063
= 9976 17
imp 10065 89
all 10066
imp 10067 89
= 9976 69
imp 10069 89
all 10070
imp 10071 89
imp 10068 10072
all 10073
spec 259 9684 1552
spec 10074 9687 10075
spec 10064 9962 10076
= 7 522
imp 10078 89
all 10079
imp 10080 89
* 6 529
s 10082
* 10083 1
= 10084 10054
imp 10085 89
all 10086
imp 10087 89
imp 10081 10088
spec 10089 5 1552
mp 521 10090 1552
mp 10050 10077 10091
mp 9946 10046 10092
intro 10093
intro 10094
gen 10095
gen 10096
mp 9765 9942 10097
intro 10098
mp 9768 9774 10099
intro 10100
mp 9736 1552 10101
intro 10102
gen 10103
mp 9695 9718 10104
intro 10105
dne 10106
intro 10107
intro 10108
intro 10109
gen 10110
gen 10111
gen 10112
gen 10113
mp 562 9678 10114
intro 10115
mp 470 1552 1552
intro 10117
intro 10118
mp 478 1552 10119
intro 10120
dne 10121
mp 470 1552 10122
mp 476 1552 1552
intro 10124
intro 10125
mp 478 1552 10126
intro 10127
dne 10128
+ 522 17
= 10130 9719
imp 10131 89
all 10132
imp 10133 89
= 8936 17
imp 10135 89
all 10136
+ 529 122
+ 8381 137
= 10138 10139
imp 10140 89
all 10141
imp 10142 89
* 8 8349
+ 10144 122
= 10130 10145
spec 10141 8 1552
* 18 8376
+ 10148 137
= 4449 10149
* 5 8349
+ 10151 122
= 1 529
refl 522
law 10154
subst 10153 522 10152 1552 10155
* 17 8376
+ 10157 137
+ 10158 1
= 10159 10149
* 8376 5
= 1 10161
refl 8936
law 10163
subst 10162 8936 17 1552 10164
subst 4996 17 8936 10165 5004
+ 10158 10161
= 10167 1
* 137 374
* 1 10169
* 5 10169
+ 981 122
+ 10171 10172
+ 5 10173
+ 2502 10174
+ 10170 10175
+ 1 10176
= 1 10149
= 10149 1
+ 10171 981
+ 5 10180
+ 2502 10181
+ 10170 10182
+ 1 10183
+ 10184 122
* 374 522
* 5 10186
* 17 10186
+ 10188 2578
+ 17 10189
+ 797 10190
+ 10187 10191
+ 5 10192
+ 10193 137
= 10194 1
+ 10183 122
+ 1 10196
+ 10192 137
+ 5 10198
= 10199 8
= 10198 1
+ 10182 122
+ 10170 10202
+ 10191 137
+ 10187 10204
+ 10187 1
= 10205 10206
= 10204 1
+ 10181 122
+ 2502 10209
+ 10190 137
+ 797 10211
= 10212 2512
= 10211 1
+ 10180 122
+ 5 10215
+ 10189 137
+ 17 10217
= 10218 25
+ 10189 1
+ 10188 2579
= 10220 10221
* 522 529
* 122 10223
+ 10224 5
+ 10225 1
+ 10224 8
= 10226 10227
all 10228
spec 23 10171 1552
spec 10229 981 10230
spec 10222 122 10231
refl 10216
law 10233
subst 10219 10215 10173 10232 10234
+ 10190 1
+ 17 10220
= 10236 10237
+ 122 8
= 169 10239
all 10240
spec 23 5 1552
spec 10241 10180 10242
spec 10238 122 10243
subst 10214 10216 10174 10235 10244
refl 10210
law 10246
subst 10213 10209 10174 10245 10247
+ 10191 1
+ 797 10236
= 10249 10250
* 17 529
+ 10252 5
+ 10253 1
+ 10252 8
= 10254 10255
all 10256
spec 23 2502 1552
spec 10257 10181 10258
spec 10251 122 10259
subst 10208 10210 10175 10248 10260
refl 10203
law 10262
subst 10207 10202 10175 10261 10263
+ 10192 1
+ 10187 10249
= 10265 10266
* 17 10223
+ 10268 5
+ 10269 1
+ 10268 8
= 10270 10271
all 10272
spec 23 10170 1552
spec 10273 10182 10274
spec 10267 122 10275
subst 10201 10203 10176 10264 10276
refl 10197
law 10278
subst 10200 10196 10176 10277 10279
+ 10193 1
+ 5 10265
= 10281 10282
spec 23 1 1552
spec 22 10183 10284
spec 10283 122 10285
subst 10195 10197 10177 10280 10286
= 10149 2528
= 10148 1
+ 10169 374
+ 51 10290
* 13 10291
+ 10186 522
+ 51 10293
* 2806 10294
= 10295 1
+ 10170 2502
+ 1 10297
+ 10298 10181
+ 10187 797
+ 5 10300
+ 10301 10190
= 10302 1
+ 10297 10181
+ 1 10304
+ 10300 10190
+ 5 10306
= 10307 8
+ 10300 1
+ 10187 2512
= 10309 10310
spec 10273 2502 10274
spec 10311 10181 10312
refl 10305
law 10314
subst 10308 10304 10183 10313 10315
+ 10301 1
+ 5 10309
= 10317 10318
spec 22 10297 10284
spec 10319 10181 10320
subst 10303 10305 10184 10316 10321
* 1 10291
* 5 10291
+ 10323 10324
* 5 10294
* 17 10294
+ 10326 10327
= 10328 1
+ 10298 10324
+ 10301 10327
= 10331 10317
= 10327 1
* 5 10290
+ 1468 10334
* 17 51
* 17 10293
+ 10336 10337
= 10338 1
+ 5 10334
+ 17 10337
= 10341 25
+ 10186 1
* 17 10343
+ 10188 70
= 10344 10345
* 122 8
+ 158 248
= 10347 10348
all 10349
spec 74 5 1552
spec 10350 10169 10351
spec 10346 374 10352
refl 10340
law 10354
subst 10342 10334 10180 10353 10355
+ 1 10337
= 10338 10357
refl 10335
law 10359
subst 10358 1468 5 4117 10360
subst 10339 10340 10181 10356 10361
* 17 226
+ 10336 70
= 10363 10364
spec 10350 51 10351
spec 10365 10290 10366
subst 10333 10335 10181 10362 10367
refl 10330
law 10369
subst 10332 10324 10181 10368 10370
+ 1 10327
= 10328 10372
= 10326 1
* 1 10290
+ 52 10375
* 5 10293
+ 1468 10377
= 10378 1
+ 1 10375
+ 5 10377
= 10381 8
* 5 10343
+ 10187 59
= 10383 10384
spec 74 1 1552
spec 73 10169 10386
spec 10385 374 10387
refl 10380
law 10389
subst 10382 10375 10297 10388 10390
+ 1 10377
= 10378 10392
spec 53 1 1552
refl 10376
law 10395
subst 10393 52 1 10394 10396
subst 10379 10380 10298 10391 10397
* 5 226
+ 1468 59
= 10399 10400
spec 73 51 10386
spec 10401 10290 10402
subst 10374 10376 10298 10398 10403
refl 10325
law 10405
subst 10373 10323 10298 10404 10406
subst 10329 10330 10299 10371 10407
* 2806 1
+ 59 70
= 10409 10410
spec 80 1 1552
spec 79 5 10412
spec 10411 10291 10413
subst 10296 10325 10299 10408 10414
subst 10296 10299 10184 10322 10415
* 13 8349
* 2806 8376
= 10418 10409
= 8376 1
+ 10290 51
+ 10293 51
= 10422 1
+ 51 374
+ 10169 10424
+ 10186 226
+ 51 10343
= 10426 10427
+ 10223 8
+ 10223 1
+ 5 10430
= 10429 10431
all 10432
spec 34 10169 1552
spec 10433 51 10434
spec 10428 374 10435
+ 10169 4485
+ 522 51
+ 10186 10438
= 10439 10343
+ 1 522
= 3299 10441
spec 15 374 1552
spec 10442 51 10443
refl 10437
law 10445
subst 10440 4485 10424 10444 10446
+ 10293 1
+ 10186 3299
= 10448 10449
+ 10223 5
+ 10451 1
= 10452 10429
all 10453
spec 23 10169 1552
spec 10454 374 10455
spec 10450 51 10456
subst 10423 10437 10425 10447 10457
subst 10423 10425 10291 10436 10458
s 10290
= 1 10422
+ 10290 0
s 10462
+ 10293 0
s 10464
= 10465 203
add0 10290
law 10467
refl 10463
law 10469
subst 10466 10462 10290 10468 10470
addS 10290 0
law 10472
subst 10423 10463 10460 10471 10473
refl 10421
law 10475
subst 10461 10421 10460 10474 10476
= 8376 203
= 8375 1
* 3286 374
* 10424 522
= 10481 1
+ 374 10169
spec 10442 10169 10443
+ 9816 10169
* 51 522
+ 10486 10186
+ 1 10186
= 10487 10488
spec 56 374 1552
refl 10485
law 10491
subst 10489 9816 374 10490 10492
* 10424 1
+ 55 1314
= 10494 10495
* 2929 1
+ 55 59
= 10497 10498
all 10499
spec 80 51 1552
spec 10500 137 10501
spec 10496 374 10502
subst 10482 10485 10483 10493 10503
subst 10482 10483 10290 10484 10504
= 8375 2548
= 573 1
= 1 4485
= 4485 1
s 2364
= 4028 203
add0 137
law 10512
refl 10510
law 10514
subst 10511 2364 137 10513 10515
addS 137 0
law 10517
subst 10509 10510 571 10516 10518
refl 4483
law 10520
subst 10508 4483 571 10519 10521
subst 10507 4483 3286 4488 10522
refl 8348
law 10524
subst 10506 571 3286 10523 10525
subst 10479 10480 10290 10505 10526
refl 8349
law 10528
subst 10478 8348 10290 10527 10529
subst 10420 10460 10421 10477 10530
subst 10420 10421 10291 10459 10531
refl 10417
law 10533
subst 10419 8349 10291 10532 10534
= 10148 8381
refl 10144
law 10537
subst 10536 8 13 2838 10538
subst 10289 10417 10292 10535 10539
subst 10289 10292 10184 10416 10540
refl 10145
law 10542
subst 10288 10144 10184 10541 10543
subst 10179 10185 10177 10287 10544
subst 10178 10145 10177 10545 10543
+ 10174 10298
+ 2578 137
+ 10188 10548
+ 17 10549
+ 10550 10301
= 10551 1
+ 2502 10173
+ 10170 10553
+ 1 10554
+ 5 10555
+ 797 10549
+ 10187 10557
+ 5 10558
+ 17 10559
= 10560 1
+ 5 10554
+ 1 10562
+ 17 10558
+ 5 10564
= 10565 8
= 10564 1
+ 5 10553
+ 10170 10568
+ 17 10557
+ 10187 10570
= 10571 10206
+ 17 2512
+ 797 25
= 10573 10574
+ 5 123
= 10239 10576
all 10577
spec 34 5 1552
spec 10578 2502 10579
spec 10575 10173 10580
refl 10569
law 10582
subst 10572 10568 10175 10581 10583
+ 17 10206
+ 10187 25
= 10585 10586
spec 10578 10170 10579
spec 10587 10553 10588
subst 10567 10569 10176 10584 10589
refl 10563
law 10591
subst 10566 10562 10176 10590 10592
spec 10578 1 10579
spec 32 10554 10594
subst 10561 10563 10177 10593 10595
+ 10173 10298
+ 5 10597
+ 10549 10301
+ 17 10599
= 10600 25
= 10599 1
+ 2502 10172
+ 10170 10603
+ 1 10604
+ 10171 10605
+ 797 10548
+ 10187 10607
+ 5 10608
+ 10188 10609
= 10610 1
+ 10171 10604
+ 1 10612
+ 10188 10608
+ 5 10614
= 10615 8
= 10614 1
+ 10171 10603
+ 10170 10618
+ 10188 10607
+ 10187 10620
= 10621 10206
+ 10188 2512
+ 10188 1
+ 797 10624
= 10623 10625
+ 10224 1
+ 5 10627
= 10227 10628
all 10629
spec 34 10171 1552
spec 10630 2502 10631
spec 10626 10172 10632
refl 10619
law 10634
subst 10622 10618 10553 10633 10635
+ 10188 10206
+ 10187 10624
= 10637 10638
spec 10630 10170 10631
spec 10639 10603 10640
subst 10617 10619 10554 10636 10641
refl 10613
law 10643
subst 10616 10612 10554 10642 10644
+ 10188 8
+ 5 10624
= 10646 10647
spec 10630 1 10631
spec 10648 10604 10649
subst 10611 10613 10555 10645 10650
+ 10172 10298
+ 10171 10652
+ 10548 10301
+ 10188 10654
= 10655 10624
= 10654 1
+ 10170 2510
+ 1 10658
+ 981 10659
+ 797 137
+ 10187 10661
+ 5 10662
+ 2578 10663
= 10664 1
+ 981 10658
+ 1 10666
+ 2578 10662
+ 5 10668
= 10669 8
= 10668 1
+ 981 2510
+ 10170 10672
+ 2578 10661
+ 10187 10674
= 10675 10206
+ 2578 2512
+ 797 2579
= 10677 10678
+ 5155 8
+ 5155 1
+ 5 10681
= 10680 10682
all 10683
spec 34 981 1552
spec 10684 2502 10685
spec 10679 122 10686
refl 10673
law 10688
subst 10676 10672 10603 10687 10689
+ 2578 10206
+ 10187 2579
= 10691 10692
spec 10684 10170 10685
spec 10693 2510 10694
subst 10671 10673 10604 10690 10695
refl 10667
law 10697
subst 10670 10666 10604 10696 10698
+ 2578 8
+ 5 2579
= 10700 10701
spec 10684 1 10685
spec 10702 10658 10703
subst 10665 10667 10605 10699 10704
+ 122 10298
+ 981 10706
+ 137 10301
+ 2578 10708
= 10709 2579
= 10708 1
+ 122 10297
+ 1 10712
+ 137 10300
+ 5 10714
= 10715 8
= 10714 1
+ 10170 2523
+ 10187 2525
= 10719 10206
refl 10718
law 10721
subst 10720 2523 2510 2531 10722
+ 137 10206
+ 10187 138
= 10724 10725
+ 374 8
+ 5 1295
= 10727 10728
all 10729
spec 34 122 1552
spec 10730 10170 10731
spec 10726 2502 10732
subst 10717 10718 10658 10723 10733
refl 10713
law 10735
subst 10716 10712 10658 10734 10736
spec 10730 1 10731
spec 2518 10297 10738
subst 10711 10713 10659 10737 10739
refl 10707
law 10741
subst 10710 10706 10659 10740 10742
+ 10548 1
+ 2578 138
= 10744 10745
+ 5155 5
+ 10747 1
= 10748 10680
all 10749
spec 23 981 1552
spec 10750 122 10751
spec 10746 10298 10752
subst 10657 10707 10660 10743 10753
subst 10657 10660 10605 10705 10754
refl 10653
law 10756
subst 10656 10652 10605 10755 10757
+ 10549 1
+ 10188 10744
= 10759 10760
spec 10229 10172 10230
spec 10761 10298 10762
subst 10602 10653 10606 10758 10763
subst 10602 10606 10555 10651 10764
refl 10598
law 10766
subst 10601 10597 10555 10765 10767
+ 10550 1
+ 17 10759
= 10769 10770
spec 10241 10173 10242
spec 10771 10298 10772
subst 10552 10598 10556 10768 10773
subst 10552 10556 10177 10596 10774
+ 10174 8936
+ 10550 10161
= 10777 10769
= 10161 1
* 10291 1
* 10294 5
= 10781 1
* 10290 1
+ 55 10783
* 10293 5
+ 778 10785
= 10786 1
+ 1 10783
+ 5 10785
= 10789 8
= 10785 1
* 10169 1
+ 10792 1314
* 10186 5
+ 10794 1443
= 10795 1
+ 10170 1314
+ 10187 1443
= 10798 10206
refl 10797
law 10800
subst 10799 1314 2502 2551 10801
= 10795 7534
= 10794 1
* 137 2502
* 374 797
= 10806 1
* 2775 374
* 981 1
* 5 1314
= 10809 10810
spec 85 137 4362
spec 10811 374 10812
* 1339 374
* 1379 522
= 10815 2548
= 1314 2502
spec 66 137 1552
spec 10817 1 10818
refl 10814
law 10820
subst 10816 1339 2775 10819 10821
= 1 10815
spec 7222 1 7223
spec 4375 374 10824
subst 10823 10814 10805 10825 10821
subst 10807 10814 10808 10822 10826
subst 10807 10808 10170 10813 10827
* 137 1314
* 374 1443
= 10830 1314
refl 10829
law 10832
subst 10831 1314 2502 2551 10833
* 10186 1
* 374 1445
= 10835 10836
spec 7222 374 7223
spec 10837 1 10838
subst 10804 10829 10805 10834 10839
subst 10804 10805 10170 10828 10840
refl 10793
law 10842
subst 10803 10792 10170 10841 10843
subst 10796 10797 10297 10802 10844
* 10293 1
+ 10835 1445
= 10846 10847
* 10451 1
* 10223 1
+ 10850 59
= 10849 10851
all 10852
spec 80 10169 1552
spec 10853 374 10854
spec 10848 1 10855
subst 10791 10793 10297 10845 10856
refl 10788
law 10858
subst 10790 10783 10297 10857 10859
+ 1 10785
= 10786 10861
refl 10784
law 10863
subst 10862 55 1 3371 10864
subst 10787 10788 10298 10860 10865
* 10294 1
+ 55 10846
= 10867 10868
spec 10500 10290 10501
spec 10869 1 10870
subst 10782 10784 10298 10866 10871
= 10161 64
subst 10873 8349 10291 10532 10164
subst 10779 10780 10298 10872 10874
refl 10776
law 10876
subst 10778 8936 10298 10875 10877
+ 1 10161
= 10167 10879
= 10158 1
= 10158 2528
= 10157 1
= 10157 70
refl 10151
law 10885
subst 10884 8349 10291 10532 10886
subst 10883 10324 10181 10368 10887
refl 10152
law 10889
subst 10882 10151 10181 10888 10890
subst 10881 10209 10174 10245 10891
+ 10152 8936
refl 10893
law 10894
subst 10880 10152 10174 10892 10895
subst 10168 10776 10547 10878 10896
subst 10168 10547 10177 10775 10897
subst 10168 10177 10145 10546 10898
subst 10160 8936 17 10166 10899
subst 10150 10152 522 10156 10900
mp 10146 10147 10901
intro 10902
mp 10143 1552 10903
intro 10904
gen 10905
mp 10137 1552 10906
intro 10907
dne 10908
mp 10134 1552 10909
intro 10910
gen 10911
mp 475 10129 10912
intro 10913
dne 10914
mp 489 10123 10915
intro 10916
intro 10917
intro 10918
gen 10919
gen 10920
gen 10921
gen 10922
gen 10923
mp 499 10116 10924
intro 10925
+ 4024 17
* 676 10927
+ 122 10928
= 10929 1
* 1 6452
* 17 122
* 1 10932
* 122 122
* 17 10934
* 1 10935
+ 17 10932
+ 5 10937
+ 10936 10938
+ 10933 10939
+ 10931 10940
+ 64 10941
* 5 10927
+ 10943 122
* 10944 571
+ 10945 17
= 1 10946
= 10946 1
+ 10936 10937
+ 10933 10949
+ 10931 10950
+ 64 10951
+ 10952 5
* 5 17
* 5 5294
* 5 3372
* 137 137
* 122 10957
* 5 10958
+ 122 3372
+ 10959 10960
+ 10956 10961
+ 10955 10962
+ 10954 10963
+ 10964 17
= 10965 1
+ 10951 5
+ 64 10967
+ 10963 17
+ 10954 10969
+ 10954 1
= 10970 10971
= 10969 1
+ 10950 5
+ 10931 10974
+ 10962 17
+ 10955 10976
+ 10955 1
= 10977 10978
= 10976 1
+ 10949 5
+ 10933 10981
+ 10961 17
+ 10956 10983
+ 10956 1
= 10984 10985
= 10983 1
+ 10937 5
+ 10936 10988
+ 10960 17
+ 10959 10990
+ 10959 1
= 10991 10992
= 10990 1
+ 5 10932
+ 17 10995
+ 122 25
+ 17 123
= 10997 10998
spec 2519 5 2520
spec 10999 10932 11000
+ 10932 5
+ 17 11002
+ 3372 17
+ 122 11004
= 11005 123
+ 3372 1
+ 1 3372
= 11007 11008
spec 15 10932 1552
spec 11009 5 11010
refl 11003
law 11012
subst 11006 11002 10995 11011 11013
+ 10960 1
+ 122 11007
= 11015 11016
spec 2541 10932 2542
spec 11017 5 11018
subst 10994 11003 10996 11014 11019
subst 10994 10996 10938 11001 11020
refl 10989
law 11022
subst 10993 10988 10938 11021 11023
+ 10961 1
+ 10959 11015
= 11025 11026
* 374 374
* 137 11028
* 17 11029
+ 11030 5
+ 11031 1
+ 11030 8
= 11032 11033
all 11034
spec 23 10936 1552
spec 11035 10937 11036
spec 11027 5 11037
subst 10987 10989 10939 11024 11038
refl 10982
law 11040
subst 10986 10981 10939 11039 11041
+ 10962 1
+ 10956 11025
= 11043 11044
* 17 10169
+ 11046 5
+ 11047 1
+ 11046 8
= 11048 11049
all 11050
spec 23 10933 1552
spec 11051 10949 11052
spec 11045 5 11053
subst 10980 10982 10940 11042 11054
refl 10975
law 11056
subst 10979 10974 10940 11055 11057
+ 10963 1
+ 10955 11043
= 11059 11060
* 17 1054
+ 11062 5
+ 11063 1
+ 11062 8
= 11064 11065
all 11066
spec 23 10931 1552
spec 11067 10950 11068
spec 11061 5 11069
subst 10973 10975 10941 11058 11070
refl 10968
law 11072
subst 10972 10967 10941 11071 11073
+ 10964 1
+ 10954 11059
= 11075 11076
+ 11002 1
+ 10932 8
= 11078 11079
all 11080
spec 23 64 1552
spec 11081 10951 11082
spec 11077 5 11083
subst 10966 10968 10942 11074 11084
= 10946 42
= 10945 1
+ 10933 17
+ 64 11088
* 11089 3285
+ 10956 122
+ 10954 11091
* 11092 3286
= 11093 1
+ 64 10931
+ 11095 10950
+ 10954 10955
+ 11097 1
+ 10954 10978
= 11098 11099
spec 11081 10931 11082
spec 11100 10950 11101
* 64 3285
* 11088 3285
+ 11103 11104
* 10954 3286
* 11091 3286
+ 11106 11107
= 11108 1
+ 11095 11104
+ 11097 11107
= 11111 11098
= 11107 1
+ 10933 10936
+ 11114 10937
+ 10956 10959
+ 11116 1
+ 10956 10992
= 11117 11118
spec 11051 10936 11052
spec 11119 10937 11120
* 10933 3285
* 17 3285
+ 11122 11123
* 10956 3286
* 122 3286
+ 11125 11126
= 11127 1
+ 11114 11123
+ 11116 11126
= 11130 11117
= 11126 1
+ 10336 10932
+ 1837 3372
= 11134 11008
spec 53 17 1552
refl 11133
law 11137
subst 11135 10336 17 11136 11138
* 122 226
+ 1837 248
= 11140 11141
* 137 8
+ 1337 1339
= 11143 11144
all 11145
spec 74 17 1552
spec 11146 51 11147
spec 11142 122 11148
subst 11132 11133 10937 11139 11149
refl 11129
law 11151
subst 11131 11123 10937 11150 11152
+ 1 11126
= 11127 11154
= 11125 1
* 10933 51
* 10933 122
+ 11157 11158
* 10956 51
* 10956 137
+ 11160 11161
= 11162 1
+ 10933 11158
+ 10956 11161
= 11165 10985
= 11161 1
* 10932 122
* 1 11168
* 3372 137
* 5 11170
= 11171 59
* 3372 1
* 122 1339
= 11173 11174
all 4372
spec 86 17 1552
spec 11176 122 11177
spec 11175 122 11178
refl 11169
law 11180
subst 11172 11168 10935 11179 11181
* 10956 1
* 5 11173
= 11183 11184
spec 85 10932 4362
spec 11185 122 11186
subst 11167 11169 10936 11182 11187
refl 11164
law 11189
subst 11166 11158 10936 11188 11190
+ 1 11161
= 11162 11192
spec 53 10933 1552
refl 11159
law 11195
subst 11193 11157 10933 11194 11196
subst 11163 11164 11114 11191 11197
* 10956 226
+ 11160 11183
= 11199 11200
* 11046 8
* 11046 5
* 11046 1
+ 11203 11204
= 11202 11205
all 11206
spec 74 10933 1552
spec 11207 51 11208
spec 11201 122 11209
subst 11156 11159 11114 11198 11210
refl 11124
law 11212
subst 11155 11122 11114 11211 11213
subst 11128 11129 11115 11153 11214
* 11091 1
+ 11183 248
= 11216 11217
* 11047 1
+ 11204 59
= 11219 11220
all 11221
spec 80 10933 1552
spec 11222 17 11223
spec 11218 3285 11224
subst 11113 11124 11115 11215 11225
subst 11113 11115 10950 11121 11226
refl 11110
law 11228
subst 11112 11104 10950 11227 11229
+ 1 11107
= 11108 11231
= 11106 1
* 64 51
* 64 122
+ 11234 11235
* 10954 51
* 10954 137
+ 11237 11238
= 11239 1
+ 64 11235
+ 10954 11238
= 11242 10971
* 10954 1
* 5 70
= 11244 11245
spec 85 5 4362
spec 11246 122 11247
refl 11241
law 11249
subst 11243 11235 10931 11248 11250
+ 1 11238
= 11239 11252
spec 53 64 1552
refl 11236
law 11255
subst 11253 11234 64 11254 11256
subst 11240 11241 11095 11251 11257
* 10954 226
+ 11237 11244
= 11259 11260
* 10932 8
* 10932 5
* 10932 1
+ 11263 11264
= 11262 11265
all 11266
spec 74 64 1552
spec 11267 51 11268
spec 11261 122 11269
subst 11233 11236 11095 11258 11270
refl 11105
law 11272
subst 11232 11103 11095 11271 11273
subst 11109 11110 11096 11230 11274
* 11092 1
+ 11244 11216
= 11276 11277
* 11002 1
+ 11264 59
= 11279 11280
all 11281
spec 80 64 1552
spec 11282 11088 11283
spec 11278 3285 11284
subst 11094 11105 11096 11275 11285
subst 11094 11096 10952 11102 11286
* 11089 293
* 11092 571
= 11289 11276
= 571 1
spec 2529 51 2530
= 1 4483
= 4483 1
= 10510 203
add0 122
law 11296
refl 4457
law 11298
subst 11295 2213 122 11297 11299
addS 122 0
law 11301
subst 11294 4457 293 11300 11302
refl 4453
law 11304
subst 11293 4453 293 11303 11305
subst 11291 4453 3285 11292 11306
refl 11288
law 11308
subst 11290 293 3285 11307 11309
* 1 571
= 10945 11311
= 10944 1
+ 64 10933
+ 11314 17
+ 10954 10956
+ 11316 1
+ 10954 10985
= 11317 11318
spec 11081 10933 11082
spec 11319 17 11320
= 10944 4449
= 10943 1
* 1 10995
* 5 25
+ 10954 59
= 11325 11326
spec 73 5 10386
spec 11327 10932 11328
= 10943 59
= 10927 1
= 10927 42
spec 2776 17 2777
refl 455
law 11334
subst 11332 358 10932 11333 11335
subst 11331 11002 10995 11011 11336
refl 458
law 11338
subst 11330 455 10995 11337 11339
subst 11323 11324 11314 11329 11340
refl 459
law 11342
subst 11322 458 11314 11341 11343
subst 11313 11315 11089 11321 11344
refl 460
law 11346
subst 11312 459 11089 11345 11347
subst 11087 11288 11090 11310 11348
subst 11087 11090 10952 11287 11349
refl 461
law 11351
subst 11086 460 10952 11350 11352
subst 10948 10953 10942 11085 11353
subst 10947 461 10942 11354 11352
+ 10936 10995
+ 10933 11356
+ 10931 11357
+ 64 11358
+ 17 11359
+ 17 3372
+ 10959 11361
+ 10956 11362
+ 10955 11363
+ 10954 11364
+ 122 11365
= 11366 1
+ 17 11358
+ 64 11368
+ 122 11364
+ 10954 11370
= 11371 10971
= 11370 1
+ 17 11357
+ 10931 11374
+ 122 11363
+ 10955 11376
= 11377 10978
= 11376 1
+ 17 11356
+ 10933 11380
+ 122 11362
+ 10956 11382
= 11383 10985
= 11382 1
+ 10936 10996
+ 122 11361
+ 10959 11387
= 11388 10992
refl 11386
law 11390
subst 11389 10996 10938 11001 11391
+ 122 10992
+ 10959 123
= 11393 11394
spec 2519 10936 2520
spec 11395 10995 11396
subst 11385 11386 10939 11392 11397
refl 11381
law 11399
subst 11384 11380 10939 11398 11400
+ 122 10985
+ 10956 123
= 11402 11403
spec 2519 10933 2520
spec 11404 11356 11405
subst 11379 11381 10940 11401 11406
refl 11375
law 11408
subst 11378 11374 10940 11407 11409
+ 122 10978
+ 10955 123
= 11411 11412
spec 2519 10931 2520
spec 11413 11357 11414
subst 11373 11375 10941 11410 11415
refl 11369
law 11417
subst 11372 11368 10941 11416 11418
+ 122 10971
+ 10954 123
= 11420 11421
spec 2519 64 2520
spec 11422 11358 11423
subst 11367 11369 10942 11419 11424
= 10929 123
= 10928 1
+ 1 949
+ 51 11428
* 11429 10995
+ 5 4358
+ 51 11431
* 11432 11361
= 11433 1
+ 10931 11114
+ 64 11435
+ 10995 11436
+ 10955 11116
+ 10954 11438
+ 11361 11439
= 11440 1
+ 10936 10932
+ 10933 11442
+ 10931 11443
+ 64 11444
+ 5 11445
+ 10959 3372
+ 10956 11447
+ 10955 11448
+ 10954 11449
+ 17 11450
= 11451 1
+ 5 11444
+ 64 11453
+ 17 11449
+ 10954 11455
= 11456 10971
= 11455 1
+ 5 11443
+ 10931 11459
+ 17 11448
+ 10955 11461
= 11462 10978
= 11461 1
+ 5 11442
+ 10933 11465
+ 17 11447
+ 10956 11467
= 11468 10985
+ 17 10992
+ 10959 25
= 11470 11471
spec 10578 10936 10579
spec 11472 10932 11473
refl 11466
law 11475
subst 11469 11465 11356 11474 11476
+ 17 10985
+ 10956 25
= 11478 11479
spec 10578 10933 10579
spec 11480 11442 11481
subst 11464 11466 11357 11477 11482
refl 11460
law 11484
subst 11463 11459 11357 11483 11485
+ 17 10978
+ 10955 25
= 11487 11488
spec 10578 10931 10579
spec 11489 11443 11490
subst 11458 11460 11358 11486 11491
refl 11454
law 11493
subst 11457 11453 11358 11492 11494
+ 17 10971
+ 10954 25
= 11496 11497
spec 10578 64 10579
spec 11498 11444 11499
subst 11452 11454 11359 11495 11500
+ 10932 11436
+ 5 11502
+ 3372 11439
+ 17 11504
= 11505 25
= 11504 1
+ 10932 11435
+ 64 11508
+ 3372 11438
+ 10954 11510
= 11511 10971
= 11510 1
+ 10932 11114
+ 10931 11514
+ 3372 11116
+ 10955 11516
= 11517 10978
= 11516 1
+ 10932 10936
+ 10933 11520
+ 3372 10959
+ 10956 11522
= 11523 10985
spec 11009 10936 11010
refl 11521
law 11526
subst 11524 11520 11442 11525 11527
+ 3372 10985
+ 10956 11007
= 11529 11530
+ 10169 8
+ 10169 1
+ 5 11533
= 11532 11534
all 11535
spec 34 10932 1552
spec 11536 10933 11537
spec 11531 10936 11538
subst 11519 11521 11443 11528 11539
refl 11515
law 11541
subst 11518 11514 11443 11540 11542
+ 3372 10978
+ 10955 11007
= 11544 11545
spec 11536 10931 11537
spec 11546 11114 11547
subst 11513 11515 11444 11543 11548
refl 11509
law 11550
subst 11512 11508 11444 11549 11551
+ 3372 10971
+ 10954 11007
= 11553 11554
spec 11536 64 11537
spec 11555 11435 11556
subst 11507 11509 11445 11552 11557
refl 11503
law 11559
subst 11506 11502 11445 11558 11560
+ 11361 1
+ 17 11007
= 11562 11563
spec 10241 10932 10242
spec 11564 11436 11565
subst 11441 11503 11446 11561 11566
subst 11441 11446 11359 11501 11567
* 51 10995
* 11428 10995
+ 11569 11570
* 51 11361
* 11431 11361
+ 11572 11573
= 11574 1
+ 10995 11570
+ 11361 11573
= 11577 11562
= 11573 1
+ 10931 10936
+ 11314 11580
+ 10955 10959
+ 11316 11582
= 11583 1
+ 10933 11580
+ 64 11585
+ 10956 11582
+ 10954 11587
= 11588 10971
+ 10956 10978
+ 10955 10985
= 11590 11591
+ 11046 1
+ 5 11593
= 11049 11594
all 11595
spec 34 10933 1552
spec 11596 10931 11597
spec 11592 10936 11598
refl 11586
law 11600
subst 11589 11585 11435 11599 11601
spec 11319 11580 11320
subst 11584 11586 11436 11602 11603
* 949 10995
+ 11324 11605
* 5 11361
* 4358 11361
+ 11607 11608
= 11609 1
+ 11314 11605
+ 11316 11608
= 11612 11317
= 11608 1
* 949 5
* 949 10932
+ 11615 11616
* 4358 17
* 4358 3372
+ 11618 11619
= 11620 1
+ 10931 11616
+ 10955 11619
= 11623 10978
= 11619 1
* 122 10932
* 1 11626
* 137 3372
* 5 11628
= 11629 59
= 11628 1
* 358 122
* 4024 137
= 11633 2775
refl 11632
law 11635
subst 11634 358 10932 11333 11636
= 1 11633
* 4024 1
* 137 248
= 11639 11640
spec 4376 17 4377
spec 11641 122 11642
subst 11638 11632 11626 11643 11636
subst 11631 11632 11168 11637 11644
subst 11631 11168 10935 11179 11645
refl 11627
law 11647
subst 11630 11626 10935 11646 11648
spec 4361 10932 4363
subst 11625 11627 10936 11649 11650
refl 11622
law 11652
subst 11624 11616 10936 11651 11653
+ 1 11619
= 11620 11655
= 11618 1
* 1 158
* 5 156
= 11659 59
spec 2776 5 2777
refl 11658
law 11662
subst 11660 158 6452 11661 11663
spec 4361 5 4363
subst 11657 11658 10931 11664 11665
refl 11617
law 11667
subst 11656 11615 10931 11666 11668
subst 11621 11622 11580 11654 11669
* 4358 25
+ 11618 4359
= 11671 11672
* 17 374
* 11674 8
* 11674 5
* 11674 1
+ 11676 11677
= 11675 11678
all 11679
spec 74 949 1552
spec 11680 5 11681
spec 11673 10932 11682
subst 11614 11617 11580 11670 11683
refl 11611
law 11685
subst 11613 11605 11580 11684 11686
+ 1 11608
= 11609 11688
refl 11606
law 11690
subst 11689 11324 11314 11329 11691
subst 11610 11611 11581 11687 11692
* 11431 1
+ 59 4359
= 11694 11695
spec 79 949 10412
spec 11696 10995 11697
subst 11579 11606 11581 11693 11698
subst 11579 11581 11436 11604 11699
refl 11576
law 11701
subst 11578 11570 11436 11700 11702
+ 1 11573
= 11574 11704
= 11572 1
* 51 10932
+ 778 11707
* 51 3372
+ 5468 11709
= 11710 1
+ 5 11707
+ 17 11709
= 11713 25
spec 56 10932 1552
refl 11712
law 11716
subst 11714 11707 10932 11715 11717
+ 1 11709
= 11710 11719
spec 56 5 1552
refl 11708
law 11722
subst 11720 778 5 11721 11723
subst 11711 11712 10995 11718 11724
* 51 25
+ 5468 55
= 11726 11727
* 51 8
+ 778 55
= 11729 11730
all 11731
spec 74 51 1552
spec 11732 5 11733
spec 11728 10932 11734
subst 11706 11708 10995 11725 11735
refl 11571
law 11737
subst 11705 11569 10995 11736 11738
subst 11575 11576 11437 11703 11739
* 11432 1
+ 55 11694
= 11741 11742
spec 10500 11428 10501
spec 11743 10995 11744
subst 11434 11571 11437 11740 11745
subst 11434 11437 11359 11568 11746
* 11429 455
* 11432 10927
= 11749 11741
refl 11748
law 11751
subst 11750 455 10995 11337 11752
* 1 10927
= 10928 11754
= 676 1
+ 11428 51
+ 11431 51
= 11758 1
+ 51 949
+ 1 11760
+ 5 226
+ 51 8
= 11762 11763
spec 34 1 1552
spec 33 51 11765
spec 11764 949 11766
+ 949 51
+ 1 11768
+ 4358 51
+ 5 11770
= 11771 8
+ 4358 1
+ 1 4358
= 11773 11774
spec 15 949 1552
spec 11775 51 11776
refl 11769
law 11778
subst 11772 11768 11760 11777 11779
+ 11431 1
+ 5 11773
= 11781 11782
spec 22 949 10284
spec 11783 51 11784
subst 11759 11769 11761 11780 11785
subst 11759 11761 11429 11767 11786
s 11428
= 1 11758
+ 11428 0
s 11790
+ 11431 0
s 11792
= 11793 203
add0 11428
law 11795
refl 11791
law 11797
subst 11794 11790 11428 11796 11798
addS 11428 0
law 11800
subst 11759 11791 11788 11799 11801
refl 11757
law 11803
subst 11789 11757 11788 11802 11804
= 676 203
= 578 1
* 3285 1
* 3286 5
= 11809 1
+ 55 248
+ 778 1337
= 11812 1
+ 1 248
+ 5 1337
= 11815 8
refl 11814
law 11817
subst 11816 248 949 2778 11818
+ 1 1337
= 11812 11820
refl 11811
law 11822
subst 11821 55 1 3371 11823
subst 11813 11814 11428 11819 11824
* 3286 1
+ 55 1339
= 11826 11827
spec 10500 122 10501
spec 11828 1 11829
subst 11810 11811 11428 11825 11830
= 578 64
refl 298
law 11833
subst 11832 293 3285 11307 11834
subst 11807 11808 11428 11831 11835
refl 454
law 11837
subst 11806 298 11428 11836 11838
subst 11756 11788 11757 11805 11839
subst 11756 11757 11429 11787 11840
refl 456
law 11842
subst 11755 454 11429 11841 11843
subst 11427 11748 11430 11753 11844
subst 11427 11430 11359 11747 11845
refl 457
law 11847
subst 11426 456 11359 11846 11848
subst 10930 11360 10942 11425 11849
subst 10930 10942 461 11355 11850
gen 11851
gen 11852
gen 11853
gen 11854
mp 466 10926 11855
intro 11856
imp 433 9691
all 11858
imp 11859 89
all 11860
imp 11861 89
imp 214 11862
all 11863
spec 11863 1 1552
spec 102 1 1552
mp 102 11865 11866
intro 11867
imp 297 9691
all 11869
imp 11870 89
all 11871
imp 11872 89
imp 389 11873
imp 11863 11874
all 11875
= 7 0
imp 11877 89
all 11878
imp 11879 89
imp 11880 444
all 11881
imp 11882 89
all 11883
imp 11884 89
imp 107 11885
ind 11863
* 6 122
s 11888
* 11889 1
* 313 0
s 11891
= 11890 11892
imp 11893 89
all 11894
imp 11895 89
imp 11880 11896
all 11897
spec 11883 0 1552
spec 191 1 1552
imp 107 196
imp 796 11901
= 675 17
imp 11903 89
all 11904
imp 11905 89
imp 118 5559
imp 11906 11907
all 11908
spec 135 203 1552
spec 11909 0 11910
spec 11902 1 11911
mp 11880 11912 1552
mp 107 11913 7616
mp 190 11900 11914
intro 11915
dne 11916
intro 11917
gen 11918
mp 11898 11899 11919
intro 11920
intro 11921
mp 11886 11887 11922
spec 8895 5 8896
mp 112 11924 8898
mp 389 11925 1552
mp 214 1552 11926
= 7 571
imp 11928 89
all 11929
imp 11930 89
* 8376 17
s 11932
= 9701 11933
imp 11934 89
all 11935
imp 11936 89
imp 11931 11937
all 11938
imp 11939 89
all 11940
imp 11941 89
* 394 5
= 11943 9911
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
= 123 122
imp 11950 89
all 11951
imp 11952 89
* 524 5
= 11954 9922
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 9682 11961
imp 9850 11962
imp 8374 11963
imp 1291 11964
imp 7968 8420
imp 239 11966
all 11967
* 695 5
s 9947
= 11969 11970
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 389 11977
imp 8501 11978
imp 11968 11979
imp 3097 11980
all 11981
= 226 529
imp 11983 89
all 11984
imp 11985 89
= 59 700
imp 11987 89
all 11988
imp 11989 89
imp 373 11990
imp 239 11991
all 11992
* 1014 5
* 6290 1
s 11995
= 11994 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 389 12003
imp 385 12004
imp 11993 12005
imp 11986 12006
all 12007
all 12008
spec 410 122 1552
spec 12009 17 12010
spec 11982 17 12011
spec 11965 5 12012
mp 369 12013 1552
mp 381 12014 1552
spec 102 17 1552
mp 11953 12015 12016
mp 1036 12017 1552
= 7 573
imp 12019 89
all 12020
imp 12021 89
* 10052 17
s 12023
= 10084 12024
imp 12025 89
all 12026
imp 12027 89
imp 12022 12028
all 12029
imp 12030 89
all 12031
imp 12032 89
= 7 847
imp 12034 89
all 12035
imp 12036 89
* 8645 1
* 8676 17
s 12039
= 12038 12040
imp 12041 89
all 12042
imp 12043 89
imp 12037 12044
all 12045
imp 12046 89
all 12047
imp 12048 89
* 137 12024
+ 12050 17
* 10052 12051
s 12052
= 10084 12053
imp 12054 89
all 12055
imp 12056 89
imp 12022 12057
all 12058
* 17 9911
+ 12060 1
spec 12047 12061 1552
* 1014 1
= 12063 5
imp 12064 89
all 12065
imp 12066 89
s 10161
* 9750 12068
* 122 12068
+ 12070 5
* 8376 12071
s 12072
= 1 12053
* 10052 1
s 12075
* 137 12076
+ 12077 1
* 10052 12078
s 12079
* 10054 12076
= 12080 12081
* 8676 1
s 12083
* 5 12084
+ 12085 1
* 8676 12086
s 12087
* 8676 5
s 12089
* 12090 12084
= 12088 12091
all 12092
spec 421 8376 1552
spec 12093 122 12094
spec 12082 5 12095
refl 12073
law 12097
subst 12074 12073 12069 12096 12098
= 1 137
imp 12100 89
* 10054 12024
= 10084 12102
imp 12103 89
all 12104
imp 12105 89
* 8676 374
s 12107
= 12063 12108
imp 12109 89
all 12110
imp 12111 89
* 12108 5
= 12063 12113
imp 12114 89
all 12115
imp 12116 89
imp 12112 12117
= 10004 17
imp 12119 89
all 12120
imp 12121 89
= 10004 69
imp 12123 89
all 12124
imp 12125 89
imp 12122 12126
all 12127
* 203 522
s 12129
spec 259 12130 1552
spec 12128 9750 12131
spec 12118 12068 12132
= 7 374
imp 12134 89
all 12135
imp 12136 89
= 12038 12108
imp 12138 89
all 12139
imp 12140 89
imp 10081 12141
spec 12142 1 1552
spec 219 137 9642
spec 262 1 1552
spec 261 137 12145
mp 12022 12146 1552
mp 7824 12144 12147
mp 12101 12148 1552
mp 12137 12143 12149
mp 10088 12133 12150
mp 12106 1552 12151
intro 12152
* 8676 122
s 12154
* 12108 12155
= 12038 12156
imp 12157 89
all 12158
imp 12159 89
subst 1563 1 137 1552 1740
* 847 700
s 12162
* 12163 1
= 12164 5
imp 12165 89
all 12166
imp 12167 89
* 12068 9750
= 1 12102
* 10054 1
* 1 10054
= 12171 12172
spec 66 9750 1552
spec 12173 12068 12174
refl 12069
law 12176
subst 12170 12069 12169 12175 12177
* 6260 1
= 12179 12024
imp 12180 89
all 12181
imp 12182 89
= 12164 12155
imp 12184 89
all 12185
imp 12186 89
* 12155 5
= 12164 12188
imp 12189 89
all 12190
imp 12191 89
imp 12187 12192
* 1660 1019
s 12194
* 12195 1
= 12196 17
imp 12197 89
all 12198
imp 12199 89
= 12196 69
imp 12201 89
all 12202
imp 12203 89
imp 12200 12204
all 12205
spec 259 6231 1552
spec 12206 12068 12207
spec 12193 9750 12208
* 6231 17
= 12210 12068
spec 12181 17 1552
mp 12211 12212 1552
intro 12213
mp 12183 12209 12214
subst 12168 12169 12069 12178 12215
subst 12160 137 1 12161 12216
mp 12106 1552 12217
intro 12218
mp 12101 12153 12219
intro 12220
dne 12221
subst 12067 12069 12073 12099 12222
intro 12223
gen 12224
mp 12059 12062 12225
intro 12226
mp 12049 1552 12227
intro 12228
gen 12229
mp 11946 1552 12230
intro 12231
dne 12232
mp 12033 1552 12233
intro 12234
gen 12235
mp 11949 12018 12236
intro 12237
dne 12238
mp 11942 1552 12239
intro 12240
gen 12241
mp 11861 11927 12242
intro 12243
dne 12244
intro 12245
intro 12246
gen 12247
mp 11876 11923 12248
mp 11864 11868 12249
intro 12250
intro 12251
gen 12252
gen 12253
mp 453 11857 12254
intro 12255
s 158
* 17 12257
+ 12258 5
* 122 12259
s 12260
= 12261 1
* 17 17
* 5 12263
* 1 12264
+ 2420 10954
+ 12265 12266
+ 51 12267
s 358
* 12269 12257
= 1 12270
= 12270 1
+ 51 10954
+ 51 2420
* 12273 12274
+ 51 10932
+ 51 6452
* 12276 12277
= 12278 1
+ 12265 10954
+ 12274 12280
* 5 10935
+ 12282 10932
+ 12277 12283
= 12284 1
+ 2420 12280
+ 51 12286
+ 6452 12283
+ 51 12288
= 12289 226
+ 12282 1
+ 6452 12291
+ 6452 1
+ 12282 12293
= 12292 12294
+ 5294 8
+ 5294 1
+ 5 12297
= 12296 12298
all 12299
spec 34 2420 1552
spec 12300 12265 12301
spec 12295 10954 12302
refl 12287
law 12304
subst 12290 12286 12267 12303 12305
+ 12277 1
+ 51 12293
= 12307 12308
+ 2929 1
= 12310 11763
all 12311
spec 23 51 1552
spec 12312 2420 12313
spec 12309 12280 12314
subst 12285 12287 12268 12306 12315
* 51 12274
* 10954 12274
+ 12317 12318
* 51 12277
* 10932 12277
+ 12320 12321
= 12322 1
+ 12274 12318
+ 12277 12321
= 12325 12307
= 12321 1
+ 10954 12265
+ 10932 1
+ 1 10932
= 12329 12330
spec 15 10954 1552
spec 12331 12265 12332
* 10954 2420
+ 11237 12334
* 10932 51
* 10932 6452
+ 12336 12337
= 12338 1
+ 10954 12334
+ 10932 12337
= 12341 12329
= 12337 1
* 1 12263
* 5 12344
* 5 10934
* 17 12346
= 12347 1
* 64 12263
spec 11246 12263 11247
* 59 12263
* 69 10934
* 1 10934
= 12352 12353
= 70 2420
spec 66 5 1552
spec 12355 1 12356
refl 12351
law 12358
subst 12354 59 64 12357 12359
= 1 12352
* 158 1
* 122 59
= 12362 12363
all 12364
spec 86 5 1552
spec 12365 1 12366
spec 84 12263 12367
subst 12361 12351 12345 12368 12359
subst 12348 12351 12349 12360 12369
subst 12348 12349 12265 12350 12370
* 17 2420
* 5 12372
* 122 6452
* 17 12374
= 12375 70
= 12374 1
* 2420 17
* 6452 1
* 5 248
= 12379 12380
spec 85 17 4362
spec 12381 17 12382
* 70 17
* 158 122
= 12385 949
refl 12384
law 12387
subst 12386 70 2420 2429 12388
= 1 12385
spec 11176 1 11177
spec 12364 17 12391
subst 12390 12384 12372 12392 12388
subst 12377 12384 12378 12389 12393
subst 12377 12378 12344 12383 12394
refl 12373
law 12396
subst 12376 12372 12344 12395 12397
* 17 248
= 11264 12399
spec 12365 17 12366
spec 12400 2420 12401
subst 12343 12373 12345 12398 12402
subst 12343 12345 12265 12371 12403
refl 12340
law 12405
subst 12342 12334 12265 12404 12406
+ 1 12337
= 12338 12408
spec 53 10954 1552
refl 12335
law 12411
subst 12409 11237 10954 12410 12412
subst 12339 12340 12328 12407 12413
* 10932 226
+ 12336 11264
= 12415 12416
* 3372 8
* 3372 5
+ 12419 11173
= 12418 12420
all 12421
spec 74 10954 1552
spec 12422 51 12423
spec 12417 2420 12424
subst 12327 12335 12328 12414 12425
subst 12327 12328 12280 12333 12426
refl 12324
law 12428
subst 12326 12318 12280 12427 12429
+ 1 12321
= 12322 12431
= 12320 1
* 51 2420
+ 1821 12434
* 51 6452
+ 1821 12436
= 12437 1
+ 51 12434
+ 51 12436
= 12440 226
spec 56 2420 1552
refl 12439
law 12443
subst 12441 12434 2420 12442 12444
+ 1 12436
= 12437 12446
refl 12435
law 12448
subst 12447 1821 51 1822 12449
subst 12438 12439 12274 12445 12450
* 51 226
+ 1821 55
= 12452 12453
spec 11732 51 11733
spec 12454 2420 12455
subst 12433 12435 12274 12451 12456
refl 12319
law 12458
subst 12432 12317 12274 12457 12459
subst 12323 12324 12281 12430 12460
* 12276 1
+ 55 11264
= 12462 12463
spec 10500 10954 10501
spec 12464 12274 12465
subst 12279 12319 12281 12461 12466
subst 12279 12281 12268 12316 12467
* 12273 412
* 12276 12257
= 12470 12462
= 12257 1
+ 2420 51
+ 1 6452
= 12293 12474
spec 15 2420 1552
spec 12475 51 12476
s 2420
+ 6452 51
= 1 12479
= 12479 1
+ 2420 0
s 12482
+ 6452 0
s 12484
= 12485 203
add0 2420
law 12487
refl 12483
law 12489
subst 12486 12482 2420 12488 12490
addS 2420 0
law 12492
subst 12481 12483 12478 12491 12493
refl 12473
law 12495
subst 12480 12473 12478 12494 12496
= 12257 203
refl 412
law 12499
subst 12498 70 2420 2429 12500
subst 12472 12478 12473 12497 12501
subst 12472 12473 12274 12477 12502
refl 12469
law 12504
subst 12471 412 12274 12503 12505
* 1 12257
= 12270 12507
= 12269 1
+ 10954 51
spec 12331 51 12332
s 10954
+ 10932 51
= 1 12513
= 12513 1
+ 10954 0
s 12516
+ 10932 0
s 12518
= 12519 203
add0 10954
law 12521
refl 12517
law 12523
subst 12520 12516 10954 12522 12524
addS 10954 0
law 12526
subst 12515 12517 12512 12525 12527
refl 12510
law 12529
subst 12514 12510 12512 12528 12530
= 12269 203
spec 2427 5 2428
refl 417
law 12534
subst 12532 69 10954 12533 12535
subst 12509 12512 12510 12531 12536
subst 12509 12510 12273 12511 12537
refl 418
law 12539
subst 12508 417 12273 12538 12540
subst 12272 12469 12275 12506 12541
subst 12272 12275 12268 12468 12542
subst 12271 418 12268 12543 12540
+ 12267 51
+ 6452 10932
+ 12282 12546
+ 12547 51
= 12548 1
+ 51 12266
+ 12265 12550
+ 12282 226
+ 51 12291
= 12552 12553
* 17 10958
+ 12555 8
+ 12555 1
+ 5 12557
= 12556 12558
all 12559
spec 34 12265 1552
spec 12560 51 12561
spec 12554 12266 12562
+ 12266 51
+ 12265 12564
+ 12546 51
+ 12282 12566
= 12567 12291
= 12566 1
+ 2420 12273
+ 6452 226
= 12571 12308
spec 12300 51 12301
spec 12572 10954 12573
+ 2420 12510
+ 6452 12513
= 12576 12293
refl 12575
law 12578
subst 12577 12510 12273 12511 12579
+ 12546 1
+ 6452 12329
= 12581 12582
+ 5294 5
+ 12584 1
= 12585 12296
all 12586
spec 23 2420 1552
spec 12587 10954 12588
spec 12583 51 12589
subst 12569 12575 12570 12580 12590
subst 12569 12570 12550 12574 12591
refl 12565
law 12593
subst 12568 12564 12550 12592 12594
+ 12547 1
+ 12282 12581
= 12596 12597
+ 12555 5
+ 12599 1
= 12600 12556
all 12601
spec 23 12265 1552
spec 12602 12266 12603
spec 12598 51 12604
subst 12549 12565 12551 12595 12605
subst 12549 12551 12268 12563 12606
s 12267
= 1 12548
+ 12267 0
s 12610
+ 12547 0
s 12612
= 12613 203
add0 12267
law 12615
refl 12611
law 12617
subst 12614 12610 12267 12616 12618
addS 12267 0
law 12620
subst 12549 12611 12608 12619 12621
refl 12545
law 12623
subst 12609 12545 12608 12622 12624
= 12261 203
= 12260 1
* 1 10954
+ 12628 5
+ 1 12629
* 17 12630
* 5 10932
+ 12632 17
+ 5 12633
* 122 12634
= 12635 1
* 17 12629
+ 70 12637
* 122 12633
+ 158 12639
= 12640 1
+ 2420 12637
+ 6452 12639
= 12643 12293
= 12639 1
* 17 12628
+ 12646 69
* 122 12632
+ 12648 358
= 12649 1
+ 12265 69
+ 12282 358
= 12652 12291
refl 12651
law 12654
subst 12653 69 10954 12533 12655
+ 1 358
= 12649 12657
= 12648 1
* 17 10954
* 1 12660
* 5 11626
= 12662 59
= 11626 1
* 10954 17
spec 12400 17 12401
* 69 17
= 11632 949
refl 12667
law 12669
subst 12668 69 10954 12533 12670
= 1 11632
* 358 1
* 122 70
= 12673 12674
spec 11176 5 11177
spec 12675 17 12676
subst 12672 12667 12660 12677 12670
subst 12664 12667 12665 12671 12678
subst 12664 12665 12264 12666 12679
refl 12661
law 12681
subst 12663 12660 12264 12680 12682
* 2420 10954
spec 12381 10954 12382
* 70 10954
* 158 10932
= 12687 10933
refl 12686
law 12689
subst 12688 70 2420 2429 12690
= 1 12687
spec 12364 10954 12391
subst 12692 12686 12646 12693 12690
subst 12659 12686 12684 12691 12694
subst 12659 12684 12661 12685 12695
subst 12659 12661 12265 12683 12696
refl 12647
law 12698
subst 12658 12646 12265 12697 12699
subst 12650 12651 12280 12656 12700
+ 12632 1
* 122 12702
+ 12648 248
= 12703 12704
spec 11146 12628 11147
spec 12705 5 12706
subst 12645 12647 12280 12701 12707
refl 12642
law 12709
subst 12644 12637 12280 12708 12710
+ 1 12639
= 12640 12712
refl 12638
law 12714
subst 12713 70 2420 2429 12715
subst 12641 12642 12286 12711 12716
spec 11146 1 11147
spec 10349 12629 12718
subst 12636 12638 12286 12717 12719
subst 12636 12286 12267 12303 12720
= 12260 248
= 12259 1
+ 12629 1
+ 12633 5
= 12725 1
+ 12628 13
+ 12632 8
+ 5 12702
= 12728 12729
* 17 3372
+ 12731 8
+ 12731 1
+ 5 12733
= 12732 12734
all 12735
spec 34 12628 1552
spec 12736 1 12737
spec 12730 5 12738
+ 12628 8
+ 12632 18
= 12741 12702
refl 12740
law 12743
subst 12742 8 13 2838 12744
+ 12633 1
+ 12632 25
= 12746 12747
+ 12731 5
+ 12749 1
= 12750 12732
all 12751
spec 23 12628 1552
spec 12752 5 12753
spec 12748 1 12754
subst 12726 12740 12727 12745 12755
subst 12726 12727 12630 12739 12756
= 12259 13
= 12258 1
* 5 12274
* 17 12277
= 12761 1
+ 5 12628
spec 2836 12628 2837
* 5 2420
+ 1468 12765
* 17 6452
+ 10336 12767
= 12768 1
+ 5 12765
+ 17 12767
= 12771 25
= 12767 1
* 64 17
spec 11246 17 11247
* 59 17
* 69 122
= 12777 949
refl 12776
law 12779
subst 12778 59 64 12357 12780
= 1 12777
spec 84 17 12367
subst 12782 12776 12765 12783 12780
subst 12773 12776 12774 12781 12784
subst 12773 12774 12628 12775 12785
refl 12770
law 12787
subst 12772 12765 12628 12786 12788
+ 1 12767
= 12768 12790
refl 12766
law 12792
subst 12791 1468 5 4117 12793
subst 12769 12770 12763 12789 12794
spec 10365 2420 10366
subst 12762 12766 12763 12795 12796
subst 12762 12763 12629 12764 12797
= 12258 70
refl 413
law 12800
subst 12799 412 12274 12503 12801
subst 12759 12760 12629 12798 12802
refl 414
law 12804
subst 12758 413 12629 12803 12805
subst 12723 12724 12630 12757 12806
refl 415
law 12808
subst 12722 414 12630 12807 12809
subst 12627 12631 12267 12721 12810
refl 416
law 12812
subst 12626 415 12267 12811 12813
subst 12262 12608 12545 12625 12814
subst 12262 12545 12268 12607 12815
subst 12262 12268 418 12544 12816
gen 12817
gen 12818
gen 12819
mp 422 12256 12820
intro 12821
* 5574 5
* 6231 1
s 12824
= 12823 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
= 58 374
imp 12833 89
all 12834
spec 8373 203 1552
spec 230 1 1552
mp 230 12836 12837
= 123 137
imp 12839 89
all 12840
imp 12841 89
imp 645 196
imp 8259 12843
spec 11909 17 11910
spec 12844 122 12845
+ 203 5
= 12847 17
spec 431 5 1552
+ 6 17
= 12850 1
+ 51 13
+ 178 5
= 1 12853
= 12853 1
+ 1292 5
= 12856 1
+ 51 18
= 12858 226
refl 11763
law 12860
subst 12859 8 13 2838 12861
+ 1292 1
+ 51 25
= 12863 12864
spec 12312 5 12313
spec 12865 1 12866
subst 12857 11763 12852 12862 12867
= 12853 13
= 178 1
= 2897 1
s 2294
= 4456 203
refl 12872
law 12874
subst 12873 2294 5 2297 12875
addS 5 0
law 12877
subst 12871 12872 6 12876 12878
subst 2930 2927 6 12879 2933
subst 12870 2927 2929 2931 12880
refl 7
law 12882
subst 12869 6 2929 12881 12883
subst 12855 12310 12852 12868 12884
subst 12854 7 12852 12885 12883
+ 226 5
spec 12312 1 12313
spec 12311 5 12888
= 12850 42
= 6 1
spec 15 1 1552
spec 14 51 12892
= 1 2927
= 2927 1
s 6510
= 12872 203
add0 1
law 12898
refl 12896
law 12900
subst 12897 6510 1 12899 12901
addS 1 0
law 12903
subst 12895 12896 203 12902 12904
refl 6528
law 12906
subst 12894 6528 203 12905 12907
subst 12891 6528 226 12893 12908
refl 12847
law 12910
subst 12890 203 226 12909 12911
subst 12851 12887 12852 12889 12912
subst 12851 12852 7 12886 12913
subst 12851 7 17 1552 12914
mp 12848 12849 12915
intro 12916
mp 433 12846 12917
mp 12842 12918 1552
mp 9682 12838 12919
* 8523 5
s 12179
= 12921 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
* 5574 1
* 5573 5573
* 5573 12931
s 12932
= 12930 12933
imp 12934 89
all 12935
= 226 5573
imp 12937 89
all 12938
imp 12939 89
spec 356 390 1552
= 226 578
imp 12942 89
all 12943
imp 12944 89
imp 239 12945
imp 9858 12946
spec 246 178 1552
spec 12947 374 12948
mp 9854 12949 9889
mp 3097 12950 1552
mp 12940 12941 12951
* 573 700
s 12953
* 12954 5
s 12164
= 12955 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
* 571 17
* 571 8522
* 12964 12965
+ 12966 5
* 8523 12967
= 12968 12922
imp 12969 89
all 12970
imp 12971 89
* 293 5573
* 1487 12973
+ 12974 1
spec 12961 12975 1552
* 5574 12975
* 6231 12974
s 12978
= 12977 12979
spec 12970 12974 1552
= 12968 1
* 5574 12974
+ 12983 12930
* 8523 12966
+ 12985 12921
= 12986 1
+ 12983 12933
* 8522 8522
* 8522 12989
s 12990
+ 12985 12991
= 12992 1
* 523 12974
s 12994
+ 12983 12995
* 6144 12966
s 12997
+ 12985 12998
= 12999 1
+ 5574 523
* 13001 12974
s 13002
+ 8523 6144
* 13004 12966
s 13005
* 1 12966
s 13007
= 13006 13008
= 1 6260
= 6260 1
+ 293 178
* 13012 522
s 13013
+ 571 293
* 13015 529
s 13016
= 13017 1
+ 5573 523
s 13019
= 1 13004
+ 8523 1
+ 8522 1
s 13023
= 13022 13024
spec 11 5573 1552
spec 13025 523 13026
refl 13001
law 13028
subst 13021 13001 13020 13027 13029
= 13017 203
* 13015 1
+ 581 298
= 13032 13033
+ 573 5
* 13035 1
+ 9122 59
= 13036 13037
all 13038
spec 80 293 1552
spec 13039 178 13040
spec 13034 522 13041
refl 13014
law 13043
subst 13031 13013 13019 13042 13044
subst 13018 13020 13001 13030 13045
s 4251
= 6260 13047
+ 293 17
s 13049
= 1 13015
addS 293 17
law 13052
refl 13012
law 13054
subst 13051 13012 13050 13053 13055
= 573 203
+ 571 122
= 1 13058
refl 13049
law 13060
subst 13059 13049 137 1552 13061
refl 571
law 13063
subst 13057 137 13049 13062 13064
subst 10507 13050 13012 13056 13065
refl 6231
law 13067
subst 13048 571 13012 13066 13068
subst 13011 13014 13001 13046 13069
subst 13010 6231 13001 13070 13068
refl 13003
law 13072
subst 13009 13001 6231 13071 13073
+ 12983 12994
s 13075
+ 12985 12997
s 13077
= 13078 203
= 1 13005
* 13004 1
* 8523 1
* 6144 1
+ 13082 13083
= 13081 13084
+ 12954 5
* 13086 1
* 12954 1
+ 13088 59
= 13087 13089
all 13090
spec 80 5574 1552
spec 13091 523 13092
spec 13085 12974 13093
refl 13002
law 13095
subst 13080 13002 13075 13094 13096
refl 13076
law 13098
subst 13079 13075 13002 13097 13099
addS 12983 12994
law 13101
subst 13000 13076 13003 13100 13102
subst 13000 13003 12979 13074 13103
+ 12985 203
= 12992 13105
= 1 12997
= 12997 1
* 178 1487
* 522 12973
* 13109 13110
* 529 12965
* 1 13112
= 13113 12990
* 293 12964
= 1 13115
= 13115 1
* 178 5
* 293 13118
* 293 17
* 571 13120
= 13121 581
refl 13119
law 13123
subst 13122 13118 522 1552 13124
+ 12632 6452
+ 10954 13126
+ 5 13127
= 1 13121
= 13121 1
+ 5 10954
* 3285 13131
* 3286 10937
= 13133 1
+ 13131 13126
+ 10937 1
+ 17 12329
= 13136 13137
spec 10241 10954 10242
spec 13138 13126 13139
* 51 13131
* 122 13131
+ 13141 13142
* 51 10937
* 137 10937
+ 13144 13145
= 13146 1
+ 13131 13142
+ 10937 13145
= 13149 13136
= 13145 1
+ 6452 12632
+ 1 5294
= 12297 13153
spec 15 6452 1552
spec 13154 12632 13155
* 122 10954
+ 158 13157
* 137 10932
+ 156 13159
= 13160 1
+ 6452 13157
+ 5294 13159
= 13163 12297
= 13159 1
* 5 358
* 17 4024
= 13167 70
refl 13166
law 13169
subst 13168 358 10932 11333 13170
* 6452 17
* 5294 1
* 17 1339
= 13173 13174
spec 12365 122 12366
spec 13175 17 13176
* 158 17
* 156 122
= 13179 949
refl 13178
law 13181
subst 13180 158 6452 11661 13182
= 1 13179
* 156 1
* 137 70
= 13185 13186
spec 4376 5 4377
spec 13187 17 13188
subst 13184 13178 13157 13189 13182
subst 13165 13178 13172 13183 13190
subst 13165 13172 13166 13177 13191
subst 13165 13166 12632 13171 13192
refl 13162
law 13194
subst 13164 13157 12632 13193 13195
+ 1 13159
= 13160 13197
refl 13158
law 13199
subst 13198 158 6452 11661 13200
subst 13161 13162 13152 13196 13201
* 137 25
+ 156 1339
= 13203 13204
* 374 8
+ 1379 1314
= 13206 13207
all 13208
spec 74 122 1552
spec 13209 5 13210
spec 13205 10954 13211
subst 13151 13158 13152 13202 13212
subst 13151 13152 13126 13156 13213
refl 13148
law 13215
subst 13150 13142 13126 13214 13216
+ 1 13145
= 13146 13218
= 13144 1
* 51 10954
+ 778 13221
+ 5468 11707
= 13223 1
+ 5 13221
+ 17 11707
= 13226 25
spec 56 10954 1552
refl 13225
law 13229
subst 13227 13221 10954 13228 13230
+ 1 11707
= 13223 13232
refl 13222
law 13234
subst 13233 778 5 11721 13235
subst 13224 13225 13131 13231 13236
spec 11728 10954 11734
subst 13220 13222 13131 13237 13238
refl 13143
law 13240
subst 13219 13141 13131 13239 13241
subst 13147 13148 13135 13217 13242
spec 11828 13131 11829
subst 13134 13143 13135 13243 13244
subst 13134 13135 13128 13140 13245
* 3285 13118
* 3286 13120
= 13248 11826
= 13120 1
* 1292 5
* 3285 17
= 13252 1
+ 778 69
+ 5468 358
= 13255 1
+ 5 69
+ 17 358
= 13258 25
refl 13257
law 13260
subst 13259 69 10954 12533 13261
= 13255 12657
refl 13254
law 13264
subst 13263 778 5 11721 13265
subst 13256 13257 13131 13262 13266
= 11808 11811
spec 10500 17 10501
spec 13268 5 13269
subst 13253 13254 13131 13267 13270
= 13120 2420
refl 13118
law 13273
subst 13272 178 1292 4468 13274
subst 13250 13251 13131 13271 13275
refl 13247
law 13277
subst 13249 13118 13131 13276 13278
* 1 13120
= 13121 13280
subst 13281 293 3285 11307 13124
subst 13130 13247 13132 13279 13282
subst 13130 13132 13128 13246 13283
subst 13129 13119 13128 13284 13124
+ 5 6452
* 1292 13286
+ 17 5294
* 3285 13288
= 13289 1
+ 10954 12632
+ 13286 13291
+ 10932 12731
+ 13288 13293
= 13294 1
+ 6452 13291
+ 5 13296
+ 5294 13293
+ 17 13298
= 13299 25
= 13298 1
+ 10954 13152
+ 5294 12731
+ 10932 13303
= 13304 12329
refl 13302
law 13306
subst 13305 13152 13126 13156 13307
+ 5294 12329
+ 10932 12297
= 13309 13310
+ 1054 8
+ 1054 1
+ 5 13313
= 13312 13314
all 13315
spec 34 6452 1552
spec 13316 10954 13317
spec 13311 12632 13318
subst 13301 13302 13127 13308 13319
refl 13297
law 13321
subst 13300 13296 13127 13320 13322
+ 13288 1
+ 17 12297
= 13324 13325
spec 10241 6452 10242
spec 13326 13291 13327
subst 13295 13297 13128 13323 13328
* 51 13286
* 17 13286
+ 13330 13331
* 51 13288
* 122 13288
+ 13333 13334
= 13335 1
+ 13286 13331
+ 13288 13334
= 13338 13324
= 13334 1
+ 69 12767
* 122 5294
+ 358 13342
= 13343 1
+ 10954 12767
+ 10932 13342
= 13346 12329
= 13342 1
* 10954 122
spec 12400 122 12401
* 358 137
= 13351 2775
refl 12777
law 13353
subst 13352 69 10954 12533 13354
= 1 13351
spec 12675 122 12676
subst 13356 12777 12767 13357 13354
subst 13348 12777 13349 13355 13358
subst 13348 13349 12632 13350 13359
refl 13345
law 13361
subst 13347 12767 12632 13360 13362
+ 1 13342
= 13343 13364
refl 13341
law 13366
subst 13365 69 10954 12533 13367
subst 13344 13345 13291 13363 13368
* 122 25
+ 358 248
= 13370 13371
spec 11146 5 11147
spec 13372 6452 13373
subst 13340 13341 13291 13369 13374
refl 13337
law 13376
subst 13339 13331 13291 13375 13377
+ 1 13334
= 13335 13379
= 13333 1
+ 778 12436
* 51 5294
+ 5468 13383
= 13384 1
+ 5 12436
+ 17 13383
= 13387 25
spec 56 6452 1552
refl 13386
law 13390
subst 13388 12436 6452 13389 13391
+ 1 13383
= 13384 13393
refl 13382
law 13395
subst 13394 778 5 11721 13396
subst 13385 13386 13286 13392 13397
spec 11728 6452 11734
subst 13381 13382 13286 13398 13399
refl 13332
law 13401
subst 13380 13330 13286 13400 13402
subst 13336 13337 13292 13378 13403
spec 13268 13286 13269
subst 13290 13332 13292 13404 13405
subst 13290 13292 13128 13329 13406
* 1292 1487
* 3285 12964
= 13409 11808
= 12964 1
* 3285 5
* 3286 17
= 13413 1
+ 778 158
+ 5468 156
= 13416 1
+ 5 158
+ 17 156
= 13419 25
refl 13418
law 13421
subst 13420 158 6452 11661 13422
+ 1 156
= 13416 13424
refl 13415
law 13426
subst 13425 778 5 11721 13427
subst 13417 13418 13286 13423 13428
spec 11828 5 11829
subst 13414 13415 13286 13429 13430
= 12964 2420
refl 1487
law 13433
subst 13432 293 3285 11307 13434
subst 13411 13412 13286 13431 13435
refl 13408
law 13437
subst 13410 1487 13286 13436 13438
* 1 12964
= 13115 13440
refl 13109
law 13442
subst 13441 178 1292 4468 13443
subst 13117 13408 13287 13439 13444
subst 13117 13287 13128 13407 13445
subst 13117 13128 13119 13285 13446
subst 13117 13119 5573 13125 13447
subst 13116 13109 5573 13448 13443
* 8522 1
= 13450 12990
= 1 13112
= 13112 1
* 522 293
* 13454 5573
* 529 571
* 13456 8522
* 1 8522
= 13457 13458
= 1887 4251
spec 66 522 1552
spec 13460 293 13461
refl 13455
law 13463
subst 13459 13454 5573 13462 13464
= 1 13457
* 13456 1
* 529 581
= 13467 13468
* 1906 1
* 700 59
= 13470 13471
all 13472
spec 86 522 1552
spec 13473 293 13474
spec 13469 5573 13475
subst 13466 13455 13110 13476 13464
subst 13453 13455 12931 13465 13477
refl 13110
law 13479
subst 13452 13110 12931 13478 13480
refl 12932
law 13482
subst 13451 12931 13110 13481 13483
subst 13114 5573 13109 13449 13484
* 12964 1
* 6144 13486
* 13115 1887
= 13487 13488
* 6190 59
* 578 1908
= 13490 13491
all 13492
* 6674 59
* 922 70
= 13494 13495
all 13496
all 13497
spec 364 178 1552
spec 13498 522 13499
spec 13493 1487 13500
spec 13489 12973 13501
subst 13108 13111 12932 13485 13502
refl 12994
law 13504
subst 13107 12994 12932 13503 13505
refl 12988
law 13507
subst 13106 12932 12994 13506 13508
subst 12993 12996 12979 13104 13509
+ 12985 1
= 12986 13511
refl 12984
law 13513
subst 13512 12930 12933 1552 13514
subst 12987 12988 12979 13510 13515
+ 12966 1
* 8523 13517
+ 12985 13082
= 13518 13519
* 12954 8
+ 12955 13088
= 13521 13522
all 13523
spec 74 5574 1552
spec 13524 12974 13525
spec 13520 1 13526
subst 12982 12984 12979 13516 13527
mp 12980 12981 13528
intro 13529
mp 12972 12976 13530
intro 13531
mp 12963 1552 13532
intro 13533
gen 13534
mp 12936 12952 13535
intro 13536
dne 13537
mp 12929 1552 13538
intro 13539
gen 13540
mp 12835 12920 13541
intro 13542
dne 13543
mp 12832 1552 13544
intro 13545
gen 13546
mp 388 1552 13547
intro 13548
dne 13549
intro 13550
intro 13551
intro 13552
intro 13553
gen 13554
gen 13555
gen 13556
gen 13557
mp 411 12822 13558
intro 13559
* 4024 69
= 13561 1
* 122 83
* 122 69
* 137 13564
= 13565 1
* 122 11245
* 156 158
= 1 13568
spec 13187 70 13188
refl 360
law 13571
subst 13569 360 13567 13570 13572
= 13565 1339
= 13564 1
* 17 158
= 1 13576
= 13576 1
= 13576 70
refl 11245
law 13580
subst 13579 70 2420 2429 13581
subst 13578 12765 12628 12786 13582
subst 13577 11245 12628 13583 13581
* 17 64
= 13157 1
* 1 69
= 13166 59
refl 13587
law 13589
subst 13588 69 10954 12533 13590
* 2420 5
spec 12381 5 12382
* 70 5
= 13178 2420
refl 13594
law 13596
subst 13595 70 2420 2429 13597
= 1 13178
spec 12364 5 12391
subst 13599 13594 13585 13600 13597
subst 13586 13594 13592 13598 13601
subst 13586 13592 13587 13593 13602
subst 13586 13587 12628 13591 13603
= 13564 248
refl 83
law 13606
subst 13605 59 64 12357 13607
subst 13575 13585 12628 13604 13608
subst 13575 12628 11245 13584 13609
refl 13563
law 13611
subst 13574 83 11245 13610 13612
subst 13566 13567 360 13573 13613
spec 11641 59 11642
subst 13562 13563 360 13614 13615
gen 13616
gen 13617
gen 13618
gen 13619
mp 365 13560 13620
intro 13621
spec 347 1 1552
mp 239 13623 1552
* 178 1
* 17 12263
s 13626
= 13625 13627
imp 13628 89
all 13629
imp 13630 89
s 59
* 6 13632
= 13633 351
spec 13629 13632 1552
s 64
* 203 13636
* 1 1
* 1 13638
s 13639
= 13637 13640
subst 4347 5 203 1552 4349
* 6 5
s 13643
* 5820 13644
= 13645 1
+ 13638 13639
+ 13638 13647
+ 13638 13648
+ 1 13649
+ 1 13650
+ 1 13651
+ 51 13652
+ 51 13653
* 203 203
* 203 13655
s 13656
* 6 6
* 6 13658
s 13659
= 1 13660
= 13660 1
+ 13653 51
+ 349 350
+ 349 13664
+ 349 13665
+ 5 13666
+ 5 13667
+ 5 13668
+ 51 13669
+ 13670 51
= 13671 1
+ 13652 51
+ 51 13673
+ 13669 51
+ 51 13675
= 13676 226
= 13675 1
+ 51 13651
+ 1 13679
spec 11764 13651 11766
+ 13651 51
+ 1 13682
+ 13668 51
+ 5 13684
= 13685 8
= 13684 1
+ 51 13650
+ 1 13688
spec 11764 13650 11766
+ 13650 51
+ 1 13691
+ 13667 51
+ 5 13693
= 13694 8
= 13693 1
+ 51 13649
+ 1 13697
spec 11764 13649 11766
+ 13649 51
+ 1 13700
+ 13666 51
+ 5 13702
= 13703 8
= 13702 1
+ 51 13648
+ 13638 13706
+ 349 226
+ 349 1
+ 51 13709
= 13708 13710
+ 12263 8
+ 12263 1
+ 5 13713
= 13712 13714
all 13715
spec 34 13638 1552
spec 13716 51 13717
spec 13711 13648 13718
+ 13648 51
+ 13638 13720
+ 13665 51
+ 349 13722
= 13723 13709
= 13722 1
+ 51 13647
+ 13638 13726
spec 13711 13647 13718
+ 13647 51
+ 13638 13729
+ 13664 51
+ 349 13731
= 13732 13709
= 13731 1
+ 51 13639
+ 13638 13735
spec 13711 13639 13718
+ 13639 51
+ 13638 13738
+ 350 51
+ 349 13740
= 13741 13709
+ 350 1
+ 1 350
= 13743 13744
spec 15 13639 1552
spec 13745 51 13746
refl 13739
law 13748
subst 13742 13738 13735 13747 13749
+ 13664 1
+ 349 13743
= 13751 13752
+ 12263 5
+ 13754 1
= 13755 13712
all 13756
spec 23 13638 1552
spec 13757 13639 13758
spec 13753 51 13759
subst 13734 13739 13736 13750 13760
subst 13734 13736 13726 13737 13761
refl 13730
law 13763
subst 13733 13729 13726 13762 13764
+ 13665 1
+ 349 13751
= 13766 13767
spec 13757 13647 13758
spec 13768 51 13769
subst 13725 13730 13727 13765 13770
subst 13725 13727 13706 13728 13771
refl 13721
law 13773
subst 13724 13720 13706 13772 13774
+ 13666 1
+ 349 13766
= 13776 13777
spec 13757 13648 13758
spec 13778 51 13779
subst 13705 13721 13707 13775 13780
subst 13705 13707 13697 13719 13781
refl 13701
law 13783
subst 13704 13700 13697 13782 13784
+ 13667 1
+ 5 13776
= 13786 13787
spec 22 13649 10284
spec 13788 51 13789
subst 13696 13701 13698 13785 13790
subst 13696 13698 13688 13699 13791
refl 13692
law 13793
subst 13695 13691 13688 13792 13794
+ 13668 1
+ 5 13786
= 13796 13797
spec 22 13650 10284
spec 13798 51 13799
subst 13687 13692 13689 13795 13800
subst 13687 13689 13679 13690 13801
refl 13683
law 13803
subst 13686 13682 13679 13802 13804
+ 13669 1
+ 5 13796
= 13806 13807
spec 22 13651 10284
spec 13808 51 13809
subst 13678 13683 13680 13805 13810
subst 13678 13680 13653 13681 13811
refl 13674
law 13813
subst 13677 13673 13653 13812 13814
+ 13670 1
+ 51 13806
= 13816 13817
spec 12312 13652 12313
spec 13818 51 13819
subst 13672 13674 13654 13815 13820
s 13653
= 1 13671
+ 13653 0
s 13824
+ 13670 0
s 13826
= 13827 203
add0 13653
law 13829
refl 13825
law 13831
subst 13828 13824 13653 13830 13832
addS 13653 0
law 13834
subst 13672 13825 13822 13833 13835
refl 13663
law 13837
subst 13823 13663 13822 13836 13838
= 13660 203
= 13659 1
+ 1 13638
+ 1 13842
+ 51 13843
* 226 13844
+ 5 349
+ 5 13846
+ 51 13847
* 2929 13848
= 13849 1
+ 1 13648
+ 13844 13851
+ 5 13665
+ 13848 13853
= 13854 1
+ 13843 13851
+ 51 13856
+ 13847 13853
+ 51 13858
= 13859 226
= 13858 1
+ 13842 13851
+ 1 13862
+ 13846 13853
+ 5 13864
= 13865 8
= 13864 1
+ 13638 13851
+ 1 13868
+ 349 13853
+ 5 13870
= 13871 8
+ 349 8
+ 5 13709
= 13873 13874
spec 13716 1 13717
spec 13875 13648 13876
refl 13869
law 13878
subst 13872 13868 13650 13877 13879
+ 13846 1
= 13881 13874
spec 22 13638 10284
spec 13882 13851 13883
subst 13867 13869 13651 13880 13884
refl 13863
law 13886
subst 13866 13862 13651 13885 13887
+ 13847 1
+ 5 13881
= 13889 13890
spec 22 13842 10284
spec 13891 13851 13892
subst 13861 13863 13652 13888 13893
refl 13857
law 13895
subst 13860 13856 13652 13894 13896
+ 13848 1
+ 51 13889
= 13898 13899
spec 12312 13843 12313
spec 13900 13851 13901
subst 13855 13857 13653 13897 13902
* 51 13844
* 1 13844
+ 13904 13905
* 51 13848
* 5 13848
+ 13907 13908
= 13909 1
+ 13844 13905
+ 13848 13908
= 13912 13898
= 13908 1
* 1 13843
+ 52 13915
* 5 13847
+ 1468 13917
= 13918 1
+ 1 13915
+ 5 13917
= 13921 8
= 13917 1
* 1 13842
+ 13638 13924
* 5 13846
+ 349 13926
= 13927 13709
* 5 8
+ 349 59
= 13929 13930
spec 73 1 10386
spec 13931 13638 13932
refl 13925
law 13934
subst 13928 13924 13647 13933 13935
spec 13931 13842 13932
subst 13923 13925 13648 13936 13937
refl 13920
law 13939
subst 13922 13915 13648 13938 13940
+ 1 13917
= 13918 13942
refl 13916
law 13944
subst 13943 52 1 10394 13945
subst 13919 13920 13851 13941 13946
spec 10401 13843 10402
subst 13914 13916 13851 13947 13948
refl 13911
law 13950
subst 13913 13905 13851 13949 13951
+ 1 13908
= 13909 13953
= 13907 1
* 51 13843
+ 1821 13956
* 51 13847
+ 1821 13958
= 13959 1
+ 51 13956
+ 51 13958
= 13962 226
= 13958 1
* 51 13842
+ 55 13965
* 51 13846
+ 778 13967
= 13968 1
+ 1 13965
+ 5 13967
= 13971 8
= 13967 1
* 51 13638
+ 55 13974
* 51 349
+ 778 13976
= 13977 1
+ 1 13974
+ 5 13976
= 13980 8
spec 56 13638 1552
refl 13979
law 13983
subst 13981 13974 13638 13982 13984
+ 1 13976
= 13977 13986
refl 13975
law 13988
subst 13987 55 1 3371 13989
subst 13978 13979 13842 13985 13990
spec 11732 1 11733
spec 11731 13638 13992
subst 13973 13975 13842 13991 13993
refl 13970
law 13995
subst 13972 13965 13842 13994 13996
+ 1 13967
= 13968 13998
refl 13966
law 14000
subst 13999 55 1 3371 14001
subst 13969 13970 13843 13997 14002
spec 11731 13842 13992
subst 13964 13966 13843 14003 14004
refl 13961
law 14006
subst 13963 13956 13843 14005 14007
+ 1 13958
= 13959 14009
refl 13957
law 14011
subst 14010 1821 51 1822 14012
subst 13960 13961 13844 14008 14013
spec 12454 13843 12455
subst 13955 13957 13844 14014 14015
refl 13906
law 14017
subst 13954 13904 13844 14016 14018
subst 13910 13911 13852 13952 14019
spec 10500 1 10501
spec 10499 13844 14021
subst 13850 13906 13852 14020 14022
subst 13850 13852 13653 13903 14023
* 226 13655
* 2929 13658
= 14026 10497
= 13658 1
* 226 226
* 2929 2929
= 14030 1
+ 226 13842
spec 12311 13842 12888
* 1 226
+ 12452 14034
* 51 2929
* 5 2929
+ 14036 14037
= 14038 1
+ 226 14034
+ 2929 14037
= 14041 12310
= 14037 1
+ 52 13638
+ 1468 349
+ 1 349
= 14045 14046
refl 14044
law 14048
subst 14047 52 1 10394 14049
spec 10401 1 10402
subst 14043 14044 13842 14050 14051
refl 14040
law 14053
subst 14042 14034 13842 14052 14054
+ 1 14037
= 14038 14056
= 14036 1
+ 1821 778
= 14059 1
+ 51 55
+ 51 778
= 14062 226
refl 14061
law 14064
subst 14063 55 1 3371 14065
+ 1 778
= 14059 14067
refl 12453
law 14069
subst 14068 1821 51 1822 14070
subst 14060 14061 226 14066 14071
spec 12454 1 12455
subst 14058 12453 226 14072 14073
refl 14035
law 14075
subst 14057 12452 226 14074 14076
subst 14039 14040 14032 14055 14077
spec 10499 226 14021
subst 14031 14035 14032 14078 14079
subst 14031 14032 13844 14033 14080
* 226 203
* 2929 6
= 14083 10497
refl 14082
law 14085
subst 14084 203 226 12909 14086
* 1 6
= 13658 14088
refl 13655
law 14090
subst 14089 203 226 12909 14091
subst 14028 14082 14029 14087 14092
subst 14028 14029 13844 14081 14093
refl 14025
law 14095
subst 14027 13655 13844 14094 14096
* 1 13658
= 13659 14098
refl 13656
law 14100
subst 14099 203 226 12909 14101
subst 13841 14025 13845 14097 14102
subst 13841 13845 13653 14024 14103
refl 13657
law 14105
subst 13840 13656 13653 14104 14106
subst 13662 13822 13663 13839 14107
subst 13662 13663 13654 13821 14108
subst 13661 13657 13654 14109 14106
+ 51 226
+ 51 13842
* 14111 14112
+ 51 2929
+ 51 13846
* 14114 14115
= 14116 1
+ 1 13851
+ 51 14118
+ 14112 14119
+ 5 13853
+ 51 14121
+ 14115 14122
= 14123 1
+ 13842 14119
+ 51 14125
+ 13846 14122
+ 51 14127
= 14128 226
= 14127 1
+ 13638 14119
+ 1 14131
+ 349 14122
+ 5 14133
= 14134 8
= 14133 1
+ 13638 14118
+ 51 14137
+ 349 14121
+ 51 14139
= 14140 226
= 14139 1
spec 13875 13851 13876
subst 14142 13869 13651 13880 14143
refl 14138
law 14145
subst 14141 14137 13651 14144 14146
spec 13711 14118 13718
subst 14136 14138 13679 14147 14148
refl 14132
law 14150
subst 14135 14131 13679 14149 14151
spec 13882 14119 13883
subst 14130 14132 13680 14152 14153
subst 14130 13680 13653 13681 14154
refl 14126
law 14156
subst 14129 14125 13653 14155 14157
+ 14115 1
+ 51 13881
= 14159 14160
spec 12312 13842 12313
spec 14161 14119 14162
subst 14124 14126 13654 14158 14163
* 51 14112
* 226 14112
+ 14165 14166
* 51 14115
* 2929 14115
+ 14168 14169
= 14170 1
+ 14112 14166
+ 14115 14169
= 14173 14159
= 14169 1
+ 1 13647
+ 14112 14176
+ 5 13664
+ 14115 14178
= 14179 1
+ 13842 14176
+ 51 14181
+ 13846 14178
+ 51 14183
= 14184 226
= 14183 1
+ 13638 14176
+ 1 14187
+ 349 14178
+ 5 14189
= 14190 8
spec 13875 13647 13876
refl 14188
law 14193
subst 14191 14187 13851 14192 14194
spec 13882 14176 13883
subst 14186 14188 14118 14195 14196
refl 14182
law 14198
subst 14185 14181 14118 14197 14199
spec 14161 14176 14162
subst 14180 14182 14119 14200 14201
* 1 14112
+ 14165 14203
* 5 14115
+ 14168 14205
= 14206 1
+ 14112 14203
+ 14115 14205
= 14209 14159
= 14205 1
+ 52 13924
+ 1468 13926
= 14213 1
+ 1 13924
+ 5 13926
= 14216 8
refl 14215
law 14218
subst 14217 13924 13647 13933 14219
+ 1 13926
= 14213 14221
refl 14212
law 14223
subst 14222 52 1 10394 14224
subst 14214 14215 14176 14220 14225
spec 10401 13842 10402
subst 14211 14212 14176 14226 14227
refl 14208
law 14229
subst 14210 14203 14176 14228 14230
+ 1 14205
= 14206 14232
= 14168 1
+ 1821 13965
+ 1821 13967
= 14236 1
+ 51 13965
+ 51 13967
= 14239 226
refl 14238
law 14241
subst 14240 13965 13842 13994 14242
= 14236 13998
refl 14235
law 14245
subst 14244 1821 51 1822 14246
subst 14237 14238 14112 14243 14247
spec 12454 13842 12455
subst 14234 14235 14112 14248 14249
refl 14204
law 14251
subst 14233 14165 14112 14250 14252
subst 14207 14208 14177 14231 14253
spec 10499 14112 14021
subst 14175 14204 14177 14254 14255
subst 14175 14177 14119 14202 14256
refl 14172
law 14258
subst 14174 14166 14119 14257 14259
+ 1 14169
= 14170 14261
refl 14167
law 14263
subst 14262 14165 14112 14250 14264
subst 14171 14172 14120 14260 14265
* 14114 1
+ 55 10497
= 14267 14268
spec 10500 226 10501
spec 14269 14112 14270
subst 14117 14167 14120 14266 14271
subst 14117 14120 13654 14164 14272
* 203 1
s 14274
* 14111 14275
* 14114 13644
= 14277 14267
= 13644 1
+ 13842 51
+ 13846 51
= 14281 1
+ 51 13638
+ 1 14283
spec 11764 13638 11766
+ 13638 51
+ 1 14286
+ 349 51
+ 5 14288
= 14289 8
= 13709 14046
spec 15 13638 1552
spec 14291 51 14292
refl 14287
law 14294
subst 14290 14286 14283 14293 14295
spec 13882 51 13883
subst 14282 14287 14284 14296 14297
subst 14282 14284 14112 14285 14298
s 13842
= 1 14281
+ 13842 0
s 14302
+ 13846 0
s 14304
= 14305 203
add0 13842
law 14307
refl 14303
law 14309
subst 14306 14302 13842 14308 14310
addS 13842 0
law 14312
subst 14282 14303 14300 14311 14313
refl 14280
law 14315
subst 14301 14280 14300 14314 14316
= 13644 203
= 13643 1
* 226 1
* 2929 5
= 14321 1
+ 55 13638
+ 778 349
= 14324 14046
refl 14323
law 14326
subst 14325 55 1 3371 14327
spec 10499 1 14021
subst 14322 14323 13842 14328 14329
= 13643 64
refl 14274
law 14332
subst 14331 203 226 12909 14333
subst 14319 14320 13842 14330 14334
refl 14275
law 14336
subst 14318 14274 13842 14335 14337
subst 14279 14300 14280 14317 14338
subst 14279 14280 14112 14299 14339
refl 14276
law 14341
subst 14278 14275 14112 14340 14342
* 1 13644
= 13645 14344
s 203
= 5820 1
+ 226 51
+ 2929 51
= 14349 1
+ 51 6528
+ 51 2927
= 14352 226
refl 14351
law 14354
subst 14353 6528 226 12893 14355
spec 12311 51 12888
subst 14350 14351 14111 14356 14357
s 226
= 1 14349
+ 226 0
s 14361
+ 2929 0
s 14363
= 14364 203
add0 226
law 14366
refl 14362
law 14368
subst 14365 14361 226 14367 14369
addS 226 0
law 14371
subst 14350 14362 14359 14370 14372
refl 14348
law 14374
subst 14360 14348 14359 14373 14375
= 5820 203
refl 14346
law 14378
subst 14377 203 226 12909 14379
subst 14347 14359 14348 14376 14380
subst 14347 14348 14111 14358 14381
* 14346 14275
refl 14383
law 14384
subst 14345 14346 14111 14382 14385
subst 13646 14276 14113 14343 14386
subst 13646 14113 13654 14273 14387
subst 13646 13654 13657 14110 14388
subst 13641 203 5 13642 14389
mp 13634 13635 14390
intro 14391
mp 13631 1552 14392
intro 14393
gen 14394
mp 206 13624 14395
intro 14396
dne 14397
intro 14398
gen 14399
mp 357 13622 14400
intro 14401
spec 208 1 1552
imp 239 3276
spec 199 0 1552
spec 14404 1 14405
mp 239 14406 1552
mp 3275 14407 7669
intro 14408
mp 202 14403 14409
intro 14410
gen 14411
mp 348 14402 14412
intro 14413
imp 326 89
all 14415
= 8916 17
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 626 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
* 203 5
spec 310 14427 1552
spec 14426 17 14428
imp 634 89
all 14430
imp 14431 89
spec 14430 1 1552
imp 8923 634
* 391 1
+ 14435 5
= 14436 522
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 5259 14441
imp 14442 89
imp 14443 5268
all 14444
= 319 529
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 317 14450
imp 14451 89
= 529 328
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 317 14457
imp 14458 89
imp 14452 14459
all 14460
all 14461
spec 339 122 1552
spec 14462 17 14463
spec 14445 5 14464
spec 14434 1 14465
mp 326 14466 1552
mp 335 14433 14467
intro 14468
mp 14432 1552 14469
intro 14470
gen 14471
mp 14416 14429 14472
intro 14473
dne 14474
gen 14475
gen 14476
gen 14477
mp 346 14414 14478
intro 14479
mp 325 1552 9062
intro 14481
dne 14482
mp 317 1552 14483
mp 323 1552 1552
intro 14485
intro 14486
mp 325 1552 14487
intro 14488
dne 14489
spec 474 1 1552
= 374 1
= 1 9075
subst 14493 319 137 1552 9086
subst 14492 319 328 9087 14494
mp 329 14491 14495
intro 14496
mp 476 1552 14497
intro 14498
gen 14499
mp 322 14490 14500
intro 14501
dne 14502
mp 332 14484 14503
intro 14504
intro 14505
gen 14506
gen 14507
gen 14508
gen 14509
mp 340 14480 14510
intro 14511
= 299 178
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 297 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 309 14522
all 14523
= 7 178
imp 14525 89
all 14526
imp 14527 89
+ 13625 5
= 14529 0
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 14528 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
ind 309
+ 58 0
= 14541 0
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 230 14546
imp 14547 89
spec 14537 0 1552
mp 230 1552 12837
* 203 0
+ 14551 0
= 14552 0
spec 14543 0 1552
* 6 0
+ 14555 0
= 14556 1
mul0 203
law 14558
add0 14551
law 14560
subst 14557 14551 0 14559 14561
mp 14553 14554 14562
intro 14563
mp 14545 14550 14564
intro 14565
mp 14548 14549 14566
intro 14567
mp 14539 14540 14568
+ 581 5
= 14570 293
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 11931 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
mp 303 1552 1552
intro 14581
intro 14582
mp 305 1552 14583
intro 14584
dne 14585
+ 9122 5
= 14587 571
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 12022 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
= 6 293
imp 14598 89
= 5508 571
imp 14600 89
all 14601
imp 14602 89
+ 581 178
= 14604 293
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14603 14609
imp 14610 89
spec 14595 6 1552
imp 12870 89
= 5513 5
imp 14614 89
all 14615
imp 14616 89
imp 14613 14617
imp 5559 14618
spec 220 6 1552
spec 14619 293 14620
mp 8280 14621 1552
mp 14599 14622 1552
mp 14603 1552 14623
+ 298 6
= 14625 178
spec 14606 1 1552
+ 578 178
= 14628 1
s 299
s 9108
= 14631 203
refl 14630
law 14633
subst 14632 299 17 1552 14634
addS 298 5
law 14636
subst 14629 14630 178 14635 14637
mp 14626 14627 14638
intro 14639
mp 14608 14624 14640
intro 14641
mp 14611 14612 14642
intro 14643
mp 14597 1552 14644
intro 14645
+ 581 0
= 14647 293
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 9858 14652
imp 14653 89
spec 14595 0 1552
spec 230 122 1552
mp 9858 1552 14656
* 293 203
+ 14658 0
= 14659 178
spec 14649 203 1552
+ 9545 0
= 14662 1
+ 298 293
= 9386 1
+ 64 1
+ 64 178
= 14666 14667
= 1 571
= 1 178
refl 6
law 14671
subst 14670 6 293 1552 14672
refl 293
law 14674
subst 14669 293 6 14673 14675
+ 58 6
refl 14677
law 14678
subst 14668 6 293 14676 14679
subst 14665 14625 178 14638 14680
mulS 293 1
law 14682
add0 14658
law 14684
subst 14663 14658 14664 14683 14685
subst 14663 14664 178 14681 14686
mp 14660 14661 14687
intro 14688
mp 14651 14657 14689
intro 14690
mp 14654 14655 14691
intro 14692
mp 14597 1552 14693
intro 14694
mp 14599 14646 14695
intro 14696
dne 14697
mp 14597 1552 14698
intro 14699
gen 14700
mp 302 14586 14701
intro 14702
dne 14703
intro 14704
mp 305 1552 9276
intro 14706
dne 14707
mp 297 14705 14708
mp 14580 1552 14709
intro 14710
gen 14711
mp 308 1552 14712
intro 14713
dne 14714
intro 14715
gen 14716
mp 14524 14569 14717
gen 14718
mp 311 14512 14719
intro 14720
= 8 293
imp 14722 89
all 14723
imp 14724 89
imp 14725 278
imp 239 14726
all 14727
imp 14728 282
imp 14729 89
imp 14730 89
imp 239 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 290 14736
all 14737
imp 755 278
imp 239 14739
all 14740
imp 14741 210
imp 14742 89
imp 14743 89
imp 239 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
ind 290
= 59 178
imp 14751 89
all 14752
imp 14753 89
imp 755 14754
imp 239 14755
all 14756
imp 112 89
imp 14757 14758
imp 14759 89
imp 14760 89
imp 230 14761
imp 14762 89
spec 14747 203 1552
= 226 0
imp 14765 89
all 14766
imp 14767 89
spec 191 0 1552
imp 118 239
imp 235 14770
all 14771
spec 135 51 1552
spec 14772 1 14773
spec 14771 0 14774
mp 239 14775 1552
mp 755 14776 1552
mp 14768 14769 14777
intro 14778
dne 14779
intro 14780
intro 14781
gen 14782
mp 14757 1552 14783
mp 112 14784 8898
intro 14785
mp 14760 14550 14786
intro 14787
mp 14763 14764 14788
intro 14789
mp 14749 14750 14790
= 8 571
imp 14792 89
all 14793
imp 14794 89
imp 14795 278
imp 239 14796
all 14797
imp 645 89
imp 14798 14799
imp 14800 89
imp 14801 89
imp 239 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
* 5 178
= 226 14808
imp 14809 89
all 14810
imp 14811 89
* 17 293
= 59 14813
imp 14814 89
all 14815
imp 14816 89
imp 14725 14817
imp 239 14818
all 14819
= 123 14808
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 14820 14825
imp 14826 89
imp 14827 89
imp 14812 14828
imp 14829 89
spec 14805 14088 1552
= 226 178
imp 14832 89
all 14833
imp 14834 89
spec 245 6 6638
mp 239 14836 1552
spec 230 5 1552
mp 14835 14837 14838
mp 14812 1552 14839
imp 14670 89
= 70 158
imp 14842 89
all 14843
imp 14844 89
imp 2905 14845
spec 259 1 1552
spec 258 5 14847
spec 14846 178 14848
imp 373 426
imp 239 14850
spec 14851 1 1552
mp 239 14852 1552
spec 261 17 12145
spec 219 178 9642
mp 14725 14855 1552
mp 14841 14856 1552
mp 297 14854 14857
mp 274 14853 14858
mp 278 14849 14859
mp 14817 1552 14860
intro 14861
= 64 14808
spec 14815 5 1552
= 2420 14813
subst 1563 1 178 1552 1740
* 1 293
= 298 14867
spec 66 178 1552
spec 14868 5 14869
subst 14865 178 1 14866 14870
mp 14863 14864 14871
intro 14872
mp 14817 1552 14873
intro 14874
mp 14841 14862 14875
intro 14876
dne 14877
intro 14878
intro 14879
gen 14880
mp 14820 1552 14881
= 8 14808
imp 14883 89
all 14884
imp 14885 89
spec 7725 1 7726
spec 9801 14088 14887
mp 131 14888 1552
spec 269 1 1552
spec 268 6 14890
mp 14835 14891 14838
mp 14886 14889 14892
mp 14824 14882 14893
intro 14894
mp 14827 14840 14895
intro 14896
mp 14830 14831 14897
intro 14898
intro 14899
mp 131 1552 1552
intro 14901
intro 14902
mp 283 1552 14903
intro 14904
dne 14905
mp 131 14900 14906
intro 14907
mp 281 1552 1552
intro 14909
intro 14910
mp 283 1552 14911
intro 14912
dne 14913
mp 281 14908 14914
intro 14915
mp 284 1552 1552
intro 14917
intro 14918
mp 286 1552 14919
intro 14920
dne 14921
mp 284 14916 14922
intro 14923
mp 286 1552 8237
intro 14925
dne 14926
mp 239 14924 14927
intro 14928
mp 287 14929 1552
mp 14807 1552 14930
intro 14931
gen 14932
mp 289 1552 14933
intro 14934
dne 14935
intro 14936
gen 14937
mp 14738 14791 14938
gen 14939
mp 292 14721 14940
intro 14941
+ 10336 1
= 14943 69
imp 14944 89
all 14945
imp 14946 89
= 25 10336
imp 14948 89
all 14949
imp 14950 89
= 123 1837
imp 14952 89
all 14953
imp 14954 89
+ 1837 1
= 14956 5
imp 14957 89
all 14958
imp 14959 89
imp 14960 131
imp 14955 14961
spec 9802 1468 9803
spec 14962 59 14963
= 5 1468
spec 1572 1468 1573
= 1 10336
refl 1468
law 14968
subst 14967 1468 5 4117 14969
mp 14965 14966 14970
mp 14951 14964 14971
= 14956 158
imp 14973 89
all 14974
imp 14975 89
imp 239 14976
imp 11953 14977
= 157 1337
imp 14979 89
all 14980
imp 14981 89
imp 118 14982
imp 9850 14983
all 14984
= 1295 122
imp 14986 89
all 14987
imp 14988 89
= 7429 158
imp 14990 89
all 14991
imp 14992 89
imp 118 14993
imp 14989 14994
all 14995
all 14996
spec 167 5 1552
spec 14997 5 14998
spec 14985 51 14999
spec 14978 1 15000
mp 8272 15001 8274
mp 239 15002 1552
mp 14947 14972 15003
intro 15004
gen 15005
gen 15006
mp 270 14942 15007
intro 15008
+ 2897 1
= 15010 2927
imp 15011 89
all 15012
imp 15013 89
= 2539 18
imp 15015 89
all 15016
imp 15017 89
imp 15018 9799
all 15019
spec 176 5 1552
spec 15020 1 15021
spec 174 51 15022
= 179 2927
imp 15024 89
all 15025
imp 15026 89
= 15010 178
imp 15028 89
all 15029
imp 15030 89
+ 4453 1
= 15032 293
imp 15033 89
all 15034
imp 15035 89
= 15032 5
imp 15037 89
all 15038
imp 15039 89
imp 5559 15040
imp 15036 15041
+ 4483 1
= 15043 17
imp 15044 89
all 15045
imp 15046 89
= 15043 5
imp 15048 89
all 15049
imp 15050 89
imp 118 15051
imp 15047 15052
all 15053
spec 135 2927 1552
spec 15054 6 15055
spec 15042 6528 15056
= 2927 6
imp 12871 15040
spec 120 2927 1552
spec 15059 6 15060
subst 14670 6 2929 12881 14672
subst 12871 2929 6 15062 2931
mp 15058 15061 15063
mp 15031 15057 15064
= 7 2927
imp 15066 89
all 15067
imp 15068 89
= 675 178
imp 15070 89
all 15071
imp 15072 89
imp 196 5559
imp 15073 15074
spec 6573 203 6574
spec 15075 6528 15076
mp 183 15077 1552
= 203 6528
imp 12891 196
spec 120 203 1552
spec 15080 6528 15081
subst 12894 6528 226 12893 12907
subst 12891 226 6528 15083 12909
mp 15079 15082 15084
mp 15069 15078 15085
mp 15027 15065 15086
mp 15014 15023 15087
intro 15088
gen 15089
gen 15090
mp 263 15009 15091
intro 15092
= 1339 358
imp 15094 89
all 15095
imp 15096 89
* 122 64
= 15098 69
spec 15095 64 1552
* 137 10954
= 15101 1
* 248 5
* 1337 17
= 15104 2420
refl 15103
law 15106
subst 15105 248 17 1552 15107
= 1 15104
spec 4372 5 4378
subst 15109 15103 15098 15110 15107
subst 15102 15103 69 15108 15111
mp 15099 15100 15112
intro 15113
mp 15097 1552 15114
intro 15115
gen 15116
mp 251 1552 15117
intro 15118
dne 15119
intro 15120
gen 15121
gen 15122
gen 15123
mp 260 15093 15124
intro 15125
+ 1821 1
= 15127 69
imp 15128 89
all 15129
imp 15130 89
= 226 1821
imp 15132 89
all 15133
imp 15134 89
= 15127 5
imp 15136 89
all 15137
imp 15138 89
imp 15139 239
imp 15135 15140
spec 14772 1821 14773
spec 15141 59 15142
= 51 1821
= 51 1
imp 15145 239
spec 120 51 1552
spec 15146 1821 15147
= 1 1821
refl 1821
law 15150
subst 15149 1821 51 1822 15151
mp 15144 15148 15152
mp 15135 15143 15153
= 15127 158
imp 15155 89
all 15156
imp 15157 89
imp 239 15158
imp 503 15159
= 9869 1337
imp 15161 89
all 15162
imp 15163 89
imp 118 15164
imp 369 15165
all 15166
spec 9884 5 9885
spec 15167 51 15168
spec 15160 1 15169
mp 235 15170 1552
mp 239 15171 1552
mp 15131 15154 15172
intro 15173
intro 15174
gen 15175
gen 15176
mp 247 15126 15177
intro 15178
imp 107 230
spec 185 0 1552
spec 15180 1 15181
mp 107 15182 7616
gen 15183
mp 231 15179 15184
intro 15185
spec 6573 1 6574
spec 11908 5 15187
spec 5801 1 5802
mp 118 15189 1552
mp 197 15190 1552
mp 196 15188 15191
mp 214 15192 1552
mp 6551 6552 15193
intro 15194
dne 15195
intro 15196
intro 15197
gen 15198
gen 15199
mp 225 15186 15200
intro 15201
mp 202 14403 1552
= 572 122
imp 15204 89
all 15205
imp 15206 89
spec 15205 1 1552
+ 571 5
= 15209 1
= 1 143
refl 145
law 15212
subst 15211 145 17 1552 15213
subst 4996 17 145 15214 5004
= 15209 138
+ 51 4449
+ 122 203
+ 137 6
= 1 15219
= 15219 1
+ 137 2929
= 15222 1
+ 51 2538
= 15224 226
spec 2529 1 2530
refl 4479
law 15227
subst 15225 123 4449 15226 15228
+ 137 226
+ 51 138
= 15230 15231
spec 10730 51 10731
spec 15232 1 15233
subst 15223 4479 15217 15229 15234
= 15219 138
refl 15218
law 15237
subst 15236 203 226 12909 15238
subst 15221 4478 15217 15235 15239
subst 15220 15218 15217 15240 15238
+ 3285 1
+ 3286 5
= 15243 1
+ 3286 1
= 15245 15231
spec 12312 122 12313
spec 15246 1 15247
subst 15244 4479 15217 15229 15248
= 15209 13
refl 675
law 15251
subst 15250 293 3285 11307 15252
subst 15210 15242 15217 15249 15253
subst 15210 15217 15218 15241 15254
subst 15216 203 5 13642 15255
subst 15210 145 17 15215 15256
mp 11903 15208 15257
intro 15258
mp 15207 1552 15259
intro 15260
gen 15261
mp 206 15203 15262
intro 15263
dne 15264
mp 11906 1552 15265
intro 15266
= 122 123
subst 15268 0 1 7669 4154
subst 2928 25 5 1552 15269
mp 37 1552 15270
intro 15271
dne 15272
mp 11906 1552 15273
intro 15274
mp 202 15267 15275
intro 15276
dne 15277
mp 11906 1552 15278
intro 15279
gen 15280
mp 117 1552 15281
intro 15282
dne 15283
intro 15284
intro 15285
gen 15286
gen 15287
mp 221 15202 15288
intro 15289
imp 196 89
= 8 178
imp 15292 89
all 15293
imp 15294 89
imp 15291 15295
all 15296
imp 216 15297
all 15298
imp 107 89
imp 15300 755
all 15301
ind 216
mp 107 1552 7616
intro 15304
dne 15305
intro 15306
gen 15307
mp 15302 15303 15308
= 25 293
imp 15310 89
all 15311
imp 15312 89
spec 185 1 1552
spec 184 17 15314
imp 14799 373
spec 15316 1 1552
= 572 6
imp 15318 89
all 15319
imp 15320 89
imp 645 15321
spec 185 17 1552
spec 15322 1 15323
mp 131 15324 1552
subst 6570 203 5 13642 15325
mp 11906 1552 15326
intro 15327
mp 282 15317 15328
mp 274 15315 15329
subst 14795 203 5 13642 15330
mp 15313 1552 15331
intro 15332
gen 15333
mp 206 15203 15334
intro 15335
dne 15336
mp 15295 1552 15337
intro 15338
spec 107 6 1552
subst 14725 0 1 7669 15340
mp 15295 1552 15341
intro 15342
mp 202 15339 15343
intro 15344
dne 15345
intro 15346
gen 15347
intro 15348
gen 15349
mp 15299 15309 15350
mp 217 15290 15351
intro 15352
= 203 0
imp 15354 89
= 6 203
imp 15356 89
all 15357
imp 15358 89
imp 15355 15359
imp 208 15360
all 15361
= 0 0
imp 15363 89
= 0 203
imp 15365 89
all 15366
imp 15367 89
imp 15364 15368
ind 208
mp 15363 1552 3319
intro 15371
dne 15372
intro 15373
mp 15369 15370 15374
= 203 203
spec 15357 1 1552
refl 203
law 15378
mp 15376 15377 15379
intro 15380
intro 15381
intro 15382
gen 15383
mp 15362 15375 15384
mp 209 15353 15385
intro 15386
mp 196 15188 1552
spec 120 1 1552
spec 119 5 15389
subst 4347 5 1 1552 4349
mp 1563 15390 15391
mp 214 15388 15392
mp 6551 6552 15393
intro 15394
intro 15395
gen 15396
gen 15397
mp 200 15387 15398
intro 15399
nz 1
law 15401
+ 5 203
= 15403 2294
+ 1 6
= 15405 6510
= 6 0
imp 15406 15407
+ 1 178
= 15409 13
= 178 5
imp 15410 15411
all 15412
spec 46 203 1552
spec 15413 0 15414
spec 15408 5 15415
+ 17 6
= 15417 1
subst 12855 5 2294 2300 1552
+ 17 2929
= 15420 1
+ 17 226
= 15422 12864
spec 10578 51 10579
spec 15423 1 15424
subst 15421 11763 12852 12862 15425
= 15417 25
refl 15403
law 15428
subst 15427 203 226 12909 15429
subst 15418 11762 12852 15426 15430
subst 15418 12852 7 12886 15431
subst 15418 7 2294 15419 15432
mp 15404 15416 15433
mp 15354 15402 15434
mp 89 1552 15435
intro 15436
gen 15437
mp 189 1552 15438
intro 15439
dne 15440
intro 15441
gen 15442
mp 192 15400 15443
intro 15444
spec 15071 1 1552
+ 293 5
= 15447 203
subst 4347 5 25 2169 4349
= 15447 1
+ 51 42
s 25
s 145
= 1 15453
= 15453 1
+ 42 51
+ 5 122
+ 15457 51
= 15458 1
+ 1 1292
spec 11764 17 11766
+ 1 2897
+ 5 4453
= 15463 8
refl 15462
law 15465
subst 15464 2897 1292 4452 15466
+ 15457 1
= 15468 10576
spec 22 17 10284
spec 15469 51 15470
subst 15459 15462 15460 15467 15471
subst 15459 15460 15451 15461 15472
s 42
= 1 15458
+ 42 0
s 15476
+ 15457 0
s 15478
= 15479 203
add0 42
law 15481
refl 15477
law 15483
subst 15480 15476 42 15482 15484
addS 42 0
law 15486
subst 15459 15477 15474 15485 15487
refl 15456
law 15489
subst 15475 15456 15474 15488 15490
= 15453 203
spec 4450 1 4451
refl 15452
law 15494
subst 15492 25 42 15493 15495
subst 15455 15474 15456 15491 15496
subst 15455 15456 15451 15473 15497
subst 15454 15452 15451 15498 15495
+ 3285 5
= 15500 1
+ 51 145
= 15502 226
refl 12864
law 15504
subst 15503 25 42 15493 15505
= 15242 4479
spec 12312 17 12313
spec 15507 1 15508
subst 15501 12864 15451 15506 15509
= 15447 13
refl 179
law 15512
subst 15511 178 1292 4468 15513
subst 15450 12863 15451 15510 15514
subst 15450 15451 15452 15499 15515
subst 15448 25 5 15449 15516
mp 180 15446 15517
intro 15518
mp 15073 1552 15519
intro 15520
gen 15521
mp 117 1552 15522
intro 15523
dne 15524
intro 15525
gen 15526
gen 15527
mp 186 15445 15528
intro 15529
spec 140 1 1552
+ 123 5
= 15532 18
= 2539 123
= 2538 122
imp 15534 15535
= 7772 8
= 2120 5
imp 15537 15538
all 15539
spec 40 123 1552
spec 15540 17 15541
spec 15536 5 15542
+ 2538 17
= 15544 1
+ 1 15457
+ 143 5
= 1 15547
= 15547 1
+ 1378 5
= 15550 1
+ 5 4449
spec 32 122 10594
+ 17 2538
= 15554 25
refl 10576
law 15556
subst 15555 123 4449 15226 15557
+ 1378 1
+ 17 138
= 15559 15560
spec 10241 122 10242
spec 15561 1 15562
subst 15551 10576 15552 15558 15563
subst 15551 15552 15546 15553 15564
= 15547 13
spec 2529 5 2530
refl 169
law 15568
subst 15566 145 15457 15567 15569
subst 15549 15468 15546 15565 15570
subst 15548 169 15546 15571 15569
+ 4449 5
+ 5 137
+ 15574 17
= 15575 1
+ 1 145
+ 5 143
= 15578 8
refl 15577
law 15580
subst 15579 145 15457 15567 15581
+ 15574 1
= 15583 2517
spec 22 122 10284
spec 15584 5 15585
subst 15576 15577 15546 15582 15586
= 15544 42
refl 15532
law 15589
subst 15588 123 4449 15226 15590
subst 15545 15573 15546 15587 15591
subst 15545 15546 169 15572 15592
subst 15545 169 18 1552 15593
mp 15533 15543 15594
mp 124 15531 15595
intro 15596
mp 142 1552 15597
intro 15598
gen 15599
mp 172 1552 15600
intro 15601
dne 15602
intro 15603
gen 15604
gen 15605
gen 15606
mp 177 15530 15607
intro 15608
+ 1158 1
= 15610 156
imp 15611 89
all 15612
imp 15613 89
+ 4273 1
= 15615 1158
imp 15616 89
all 15617
imp 15618 89
+ 6452 1339
+ 1158 15620
= 15621 156
spec 15617 15620 1552
+ 5294 64
+ 4273 15624
= 15625 949
= 1 10130
refl 485
law 15628
subst 15627 485 137 1552 15629
subst 9077 137 485 15630 9079
* 10130 5
+ 5294 15632
+ 4273 15633
* 10130 1
= 15634 15635
= 1 2538
refl 123
law 15638
subst 15637 123 17 1552 15639
subst 4996 17 123 15640 5004
= 15634 1
+ 6452 1054
+ 2502 15643
+ 64 15644
* 485 123
* 10130 2538
= 1 15647
= 15647 1
+ 5 374
* 15650 4449
+ 17 522
* 15652 15574
= 15653 1
+ 64 6452
+ 2502 1054
+ 15655 15656
+ 10954 5294
+ 797 5202
+ 15658 15659
= 15660 1
+ 6452 15656
+ 64 15662
+ 5294 15659
+ 10954 15664
= 15665 10971
+ 5294 2512
+ 797 12297
= 15667 15668
spec 13316 2502 13317
spec 15669 1054 15670
refl 15663
law 15672
subst 15666 15662 15644 15671 15673
+ 15658 1
+ 10954 12297
= 15675 15676
spec 11081 6452 11082
spec 15677 15656 15678
subst 15661 15663 15645 15674 15679
* 5 4449
* 374 4449
+ 15681 15682
* 17 15574
* 522 15574
+ 15684 15685
= 15686 1
+ 15655 15682
+ 15658 15685
= 15689 15675
= 15685 1
+ 1314 1158
+ 1443 4273
= 15693 1
+ 2502 1158
+ 797 4273
= 15696 2512
spec 2549 122 2550
refl 15695
law 15699
subst 15697 1158 1054 15698 15700
+ 1 4273
= 15693 15702
refl 15692
law 15704
subst 15703 1314 2502 2551 15705
subst 15694 15695 15656 15701 15706
* 522 8
+ 1443 1445
= 15708 15709
spec 7565 1 7566
spec 15710 122 15711
subst 15691 15692 15656 15707 15712
refl 15688
law 15714
subst 15690 15682 15656 15713 15715
+ 1 15685
= 15686 15717
= 15684 1
+ 59 6452
+ 69 5294
= 15721 13153
refl 15720
law 15723
subst 15722 59 64 12357 15724
spec 10350 1 10351
spec 72 122 15726
subst 15719 15720 15655 15725 15727
refl 15683
law 15729
subst 15718 15681 15655 15728 15730
subst 15687 15688 15657 15716 15731
* 15652 1
+ 70 1445
= 15733 15734
* 145 1
+ 248 59
= 15736 15737
all 15738
spec 80 5 1552
spec 15739 374 15740
spec 15735 4449 15741
subst 15654 15683 15657 15732 15742
subst 15654 15657 15645 15680 15743
* 15650 123
* 15652 2538
= 15746 15733
refl 15745
law 15748
subst 15747 123 4449 15226 15749
* 1 2538
= 15647 15751
spec 10442 5 10443
refl 15646
law 15754
subst 15752 485 15650 15753 15755
subst 15649 15745 15651 15750 15756
subst 15649 15651 15645 15744 15757
subst 15648 15646 15645 15758 15755
+ 2502 6452
+ 64 15760
+ 1054 15761
+ 797 5294
+ 10954 15763
+ 5202 15764
= 15765 1
+ 1054 15760
+ 64 15767
+ 5202 15763
+ 10954 15769
= 15770 10971
= 15769 1
+ 1054 6452
+ 2502 15773
+ 5202 5294
+ 797 15775
= 15776 2512
+ 5202 1
+ 1 5202
= 15778 15779
spec 15 1054 1552
spec 15780 6452 15781
refl 15774
law 15783
subst 15777 15773 15643 15782 15784
+ 5202 2512
+ 797 15778
= 15786 15787
+ 5229 8
+ 5229 1
+ 5 15790
= 15789 15791
all 15792
spec 34 1054 1552
spec 15793 2502 15794
spec 15788 6452 15795
subst 15772 15774 15644 15785 15796
refl 15768
law 15798
subst 15771 15767 15644 15797 15799
+ 5202 10971
+ 10954 15778
= 15801 15802
spec 15793 64 15794
spec 15803 15760 15804
subst 15766 15768 15645 15800 15805
* 485 1
+ 6452 15807
+ 1054 15808
+ 5202 15633
= 15810 15778
= 15633 1
+ 64 2502
+ 6452 15813
+ 10954 797
+ 5294 15815
= 15816 1
+ 6452 2502
+ 64 15818
+ 5294 797
+ 10954 15820
= 15821 10971
spec 13154 2502 13155
refl 15819
law 15824
subst 15822 15818 15760 15823 15825
+ 5294 10971
= 15827 15676
spec 13316 64 13317
spec 15828 2502 15829
subst 15817 15819 15761 15826 15830
= 15633 12297
= 15632 1
* 15650 1
* 15652 5
= 15835 1
+ 59 1314
+ 69 1443
= 15838 1
+ 64 1314
+ 10954 1443
= 15841 10971
refl 15840
law 15843
subst 15842 1314 2502 2551 15844
= 15838 7534
refl 15837
law 15847
subst 15846 59 64 12357 15848
subst 15839 15840 15813 15845 15849
spec 15735 1 15741
subst 15836 15837 15813 15850 15851
= 15632 64
refl 15807
law 15854
subst 15853 485 15650 15753 15855
subst 15833 15834 15813 15852 15856
refl 15808
law 15858
subst 15832 15807 15813 15857 15859
subst 15812 15814 15761 15831 15860
refl 15809
law 15862
subst 15811 15808 15761 15861 15863
+ 1 15633
= 15634 15865
+ 1158 15808
refl 15867
law 15868
subst 15866 1158 1054 15698 15869
subst 15642 15809 15762 15864 15870
subst 15642 15762 15645 15806 15871
subst 15642 15645 15646 15759 15872
subst 15636 123 17 15641 15873
subst 15626 485 137 15631 15874
mp 15622 15623 15875
intro 15876
mp 15619 1552 15877
intro 15878
gen 15879
mp 126 1552 15880
intro 15881
dne 15882
mp 15614 1552 15883
intro 15884
gen 15885
mp 141 1552 15886
intro 15887
dne 15888
intro 15889
intro 15890
gen 15891
gen 15892
gen 15893
gen 15894
mp 168 15609 15895
intro 15896
+ 4419 1
= 15898 143
imp 15899 89
all 15900
imp 15901 89
+ 1161 1
= 15903 4419
imp 15904 89
all 15905
imp 15906 89
+ 4419 8
= 15908 143
spec 15905 8 1552
+ 1161 18
= 15911 4449
+ 10130 1
= 15911 15913
= 15911 1
+ 5 2464
+ 1 15916
+ 485 123
+ 10130 2538
= 1 15919
= 15919 1
+ 15650 4449
+ 15652 15574
= 15923 1
+ 1 2464
+ 5 15925
spec 32 2464 10594
+ 374 4449
+ 5 15928
+ 522 15574
+ 17 15930
= 15931 25
= 15930 1
+ 1 4419
+ 5 1161
= 15935 8
spec 10442 122 10443
refl 15934
law 15938
subst 15936 4419 2464 15937 15939
+ 529 8
+ 5 6832
= 15941 15942
all 15943
spec 34 374 1552
spec 15944 1 15945
spec 4441 122 15946
subst 15933 15934 15925 15940 15947
refl 15929
law 15949
subst 15932 15928 15925 15948 15950
+ 15652 1
+ 17 3299
= 15952 15953
spec 10241 374 10242
spec 15954 4449 15955
subst 15924 15929 15926 15951 15956
subst 15924 15926 15917 15927 15957
+ 15650 123
+ 15652 2538
= 15960 15952
refl 15959
law 15962
subst 15961 123 4449 15226 15963
+ 1 2538
= 15919 15965
refl 15918
law 15967
subst 15966 485 15650 15753 15968
subst 15921 15959 15922 15964 15969
subst 15921 15922 15917 15958 15970
subst 15920 15918 15917 15971 15968
+ 2464 13
+ 2475 2806
= 15974 1
+ 1 15650
+ 122 15976
+ 5 15652
+ 137 15978
= 15979 1
+ 122 15650
+ 1 15981
+ 137 15652
+ 5 15983
= 15984 8
+ 137 25
= 15986 15560
spec 10730 5 10731
spec 15987 374 15988
refl 15982
law 15990
subst 15985 15981 15916 15989 15991
spec 2518 15650 10738
subst 15980 15982 15917 15992 15993
+ 374 13
+ 122 15995
+ 522 2806
+ 137 15997
= 15998 138
= 15997 1
+ 1 485
+ 5 10130
= 16002 8
refl 16001
law 16004
subst 16003 485 15650 15753 16005
spec 4441 5 15946
subst 16000 16001 15976 16006 16007
refl 15996
law 16009
subst 15999 15995 15976 16008 16010
+ 2475 1
+ 137 3299
= 16012 16013
= 7281 10727
all 16015
spec 23 122 1552
spec 16016 374 16017
spec 16014 13 16018
subst 15975 15996 15977 16011 16019
subst 15975 15977 15917 15994 16020
+ 2464 8
+ 2475 18
= 16023 16012
refl 16022
law 16025
subst 16024 8 13 2838 16026
+ 1 18
= 15911 16028
refl 15908
law 16030
subst 16029 4419 2464 15937 16031
subst 15915 16022 15973 16027 16032
subst 15915 15973 15917 16021 16033
subst 15915 15917 15918 15972 16034
subst 15914 123 17 15641 16035
subst 15912 485 137 15631 16036
mp 15909 15910 16037
intro 16038
mp 15907 1552 16039
intro 16040
gen 16041
mp 126 1552 16042
intro 16043
dne 16044
mp 15902 1552 16045
intro 16046
gen 16047
mp 141 1552 16048
intro 16049
dne 16050
intro 16051
intro 16052
gen 16053
gen 16054
gen 16055
gen 16056
mp 155 15897 16057
intro 16058
= 2516 17
spec 14987 8 1552
+ 374 18
= 16062 1
= 16062 13
= 1 2120
subst 16065 2538 122 1552 7905
refl 122
law 16067
subst 12100 122 2538 16066 16068
+ 1 15574
+ 2120 5
= 1 16071
= 16071 1
+ 8073 5
= 16074 1
+ 5 2528
spec 32 137 10594
+ 17 485
= 16078 25
spec 2588 1 2589
refl 2517
law 16081
subst 16079 138 2528 16080 16082
+ 8073 1
+ 17 1295
= 16084 16085
spec 10241 137 10242
spec 16086 1 16087
subst 16075 2517 16076 16083 16088
subst 16075 16076 16070 16077 16089
= 16071 13
spec 2588 5 2589
refl 2539
law 16093
subst 16091 2538 15574 16092 16094
subst 16073 15583 16070 16090 16095
subst 16072 2539 16070 16096 16094
+ 137 13
+ 374 2806
= 16099 1
+ 5 2120
= 16101 8
refl 15965
law 16103
subst 16102 2538 15574 16092 16104
spec 4442 1 4443
spec 10729 5 16106
subst 16100 15965 16070 16105 16107
= 16062 1295
refl 2516
law 16110
subst 16109 8 13 2838 16111
subst 16063 16098 16070 16108 16112
subst 16063 16070 2539 16097 16113
subst 16064 2538 122 16069 16114
subst 16063 123 17 15641 16115
mp 16060 16061 16116
intro 16117
mp 14989 1552 16118
intro 16119
gen 16120
mp 126 1552 16121
intro 16122
dne 16123
mp 9799 1552 16124
intro 16125
gen 16126
mp 126 1552 16127
intro 16128
dne 16129
intro 16130
intro 16131
gen 16132
gen 16133
gen 16134
mp 136 16059 16135
intro 16136
= 2294 1
spec 116 0 1552
= 2223 1
subst 16140 5 1 1552 2297
mp 16138 16139 16141
intro 16142
intro 16143
gen 16144
gen 16145
mp 121 16137 16146
intro 16147
= 6528 203
spec 110 51 1552
= 1 6
subst 16151 203 226 12909 15379
subst 12895 226 203 16152 12893
mp 16149 16150 16153
intro 16154
gen 16155
mp 113 16148 16156
intro 16157
spec 105 1 1552
spec 3 1 1552
mp 3 16159 16160
intro 16161
gen 16162
mp 108 16158 16163
intro 16164
= 6510 1
spec 100 0 1552
mp 16166 16167 12899
intro 16168
gen 16169
mp 103 16165 16170
intro 16171
* 1 0
= 16173 0
spec 95 0 1552
mul0 1
law 16176
mp 16174 16175 16177
intro 16178
gen 16179
mp 98 16172 16180
intro 16181
spec 90 1 1552
mp 56 16183 3371
intro 16184
gen 16185
mp 93 16182 16186
intro 16187
* 69 203
* 5 203
* 17 16190
= 16189 16191
imp 84 16192
all 16193
* 59 0
* 5 16173
= 16195 16196
ind 84
* 69 0
= 16199 1
* 5 0
= 2413 70
= 1 16201
refl 16173
law 16204
subst 16203 16173 0 16177 16205
refl 16201
law 16207
subst 16202 0 16173 16206 16208
= 1 2413
mul0 5
law 16211
subst 16210 16201 0 16212 16208
subst 3275 16201 16196 16209 16213
mul0 59
law 16215
subst 16200 0 16196 16214 16216
mp 16197 16198 16217
* 358 6
= 16219 1
+ 82 69
* 358 5
+ 16222 358
= 16223 1
+ 83 69
+ 13564 358
= 16226 1
+ 59 5
* 17 16228
+ 69 17
* 122 16230
= 16231 248
* 17 6
= 1 16233
mulS 5 1
law 16235
refl 16190
law 16237
subst 16234 16190 16228 16236 16238
refl 16229
law 16240
subst 16232 16228 16190 16239 16241
= 1 16231
+ 69 1
* 122 16244
+ 13564 248
= 16245 16246
spec 11146 59 11147
spec 16247 5 16248
subst 16243 16229 16225 16249 16241
subst 16227 16229 16191 16242 16250
= 16223 12657
refl 16221
law 16253
subst 16252 82 83 1552 16254
subst 16224 16225 16191 16251 16255
mulS 69 1
law 16257
subst 16220 16221 16191 16256 16258
intro 16259
gen 16260
mp 16194 16218 16261
gen 16262
gen 16263
mp 87 16188 16264
intro 16265
* 1412 5
= 16267 1
* 1 18
* 5 1412
= 16270 1
+ 2420 64
+ 6452 10954
= 16273 1
+ 70 64
+ 158 10954
= 16276 7704
spec 66 1 1552
spec 65 5 16278
refl 16275
law 16280
subst 16277 64 59 16279 16281
+ 1 10954
= 16273 16283
spec 65 17 16278
refl 16272
law 16286
subst 16284 2420 70 16285 16287
subst 16274 16275 77 16282 16288
* 5 123
+ 6452 59
= 16290 16291
spec 73 17 10386
spec 16292 5 16293
subst 16271 16272 77 16289 16294
* 1412 1
* 1 1412
= 16296 16297
spec 66 18 1552
spec 16298 1 16299
subst 16268 16269 77 16295 16300
gen 16301
gen 16302
gen 16303
mp 81 16266 16304
intro 16305
* 17 15403
* 17 203
+ 69 16308
= 16307 16309
imp 72 16310
all 16311
* 5 6510
+ 59 16201
= 16313 16314
ind 72
* 17 2294
= 16317 1
= 69 1
+ 59 0
+ 69 0
= 16321 16244
refl 16320
law 16323
subst 16322 0 16201 16213 16324
= 1 16321
add0 59
law 16327
subst 16326 16320 59 16328 16324
subst 16319 16320 16314 16325 16329
= 16317 70
refl 16313
law 16332
subst 16331 6510 1 12899 16333
subst 16318 59 16314 16330 16334
mp 16315 16316 16335
* 122 15417
= 16337 1
* 17 9
s 18
* 122 16340
= 16341 1
+ 68 17
* 122 18
+ 16344 122
= 16345 1
+ 71 17
+ 358 158
+ 16348 122
= 16349 1
+ 70 17
+ 69 16351
+ 158 122
+ 358 16353
+ 358 1
= 16354 16355
* 122 6
= 1 16357
mulS 17 1
law 16359
refl 16308
law 16361
subst 16358 16308 16351 16360 16362
refl 16352
law 16364
subst 16356 16351 16308 16363 16365
+ 16348 1
+ 358 7704
= 16367 16368
+ 4024 5
+ 16370 1
+ 4024 8
= 16371 16372
all 16373
spec 23 69 1552
spec 16374 70 16375
spec 16369 17 16376
subst 16350 16352 16309 16366 16377
= 16345 4449
refl 16343
law 16380
subst 16379 68 71 1552 16381
subst 16346 16347 16309 16378 16382
mulS 17 8
law 16384
subst 16342 16343 16309 16383 16385
= 16337 248
addS 5 1
law 16388
refl 16307
law 16390
subst 16387 15403 9 16389 16391
subst 16338 16339 16309 16386 16392
intro 16393
gen 16394
mp 16312 16336 16395
gen 16396
gen 16397
mp 75 16306 16398
intro 16399
= 16190 14427
imp 65 16401
all 16402
= 16173 48
ind 65
= 16201 1
subst 7689 48 0 7687 7691
subst 16406 0 48 16407 16177
mp 16404 16405 16408
= 16233 1
= 16230 1
+ 64 5
* 6 17
= 1 16413
spec 62 1 1552
spec 61 5 16415
refl 14427
law 16417
subst 16414 14427 16412 16416 16418
= 16230 42
refl 16228
law 16421
subst 16420 59 64 1552 16422
subst 16411 16412 14427 16419 16423
subst 16410 16228 14427 16424 16236
intro 16425
gen 16426
mp 16403 16409 16427
gen 16428
mp 67 16400 16429
intro 16430
* 6 203
+ 16190 203
= 16432 16433
imp 61 16434
all 16435
+ 16173 0
= 14551 16437
ind 61
= 14555 1
+ 16201 0
= 1 16441
add0 16173
law 16443
refl 16437
law 16445
subst 16442 16437 16173 16444 16446
subst 3275 16173 16437 16447 16206
subst 16440 0 16437 16448 14559
mp 16438 16439 16449
* 178 6
= 16451 1
+ 13118 178
= 16453 1
+ 60 6
+ 69 5
+ 16456 178
= 16457 1
+ 60 5
s 16459
+ 16456 17
s 16461
= 16462 1
+ 16228 1
s 16464
+ 16230 5
s 16466
= 16467 1
+ 16228 203
+ 16230 6
= 16470 15405
refl 16469
law 16472
subst 16471 16228 16190 16239 16473
= 1 16470
addS 16228 1
law 16476
subst 16475 16469 16465 16477 16473
subst 16468 16469 16433 16474 16478
= 16462 203
+ 16456 1
+ 16244 5
= 16481 16482
+ 455 1
+ 16355 5
= 16484 16485
all 16486
spec 29 59 1552
spec 16487 1 16488
spec 16483 5 16489
refl 16460
law 16491
subst 16480 16459 16464 16490 16492
subst 16463 16465 16433 16479 16493
addS 60 5
law 16495
subst 16458 16460 16433 16494 16496
= 16453 15409
subst 16498 58 60 1552 14679
subst 16454 16455 16433 16497 16499
mulS 6 1
law 16501
subst 16452 14677 16433 16500 16502
intro 16503
gen 16504
mp 16436 16450 16505
gen 16506
mp 63 16431 16507
intro 16508
* 51 203
= 16510 203
imp 56 16511
all 16512
* 51 0
= 16514 0
ind 56
mul0 51
law 16517
mp 16515 16516 16518
* 51 6
= 16520 1
+ 55 51
+ 778 51
= 16523 1
+ 55 0
s 16525
+ 778 0
s 16527
= 16528 1
s 55
= 779 203
refl 16530
law 16532
subst 16531 55 1 1552 16533
= 16528 203
add0 55
law 16536
refl 16526
law 16538
subst 16535 16525 55 16537 16539
subst 16529 16530 203 16534 16540
addS 55 0
law 16542
subst 16524 16526 203 16541 16543
mulS 51 1
law 16545
subst 16521 16522 203 16544 16546
intro 16547
gen 16548
mp 16513 16519 16549
mp 57 16509 16550
intro 16551
= 1468 1
+ 16173 1
+ 16201 5
= 16555 1
= 16555 13
refl 16554
law 16558
subst 16557 16173 0 16177 16559
subst 16556 2 1 16160 16560
mulS 1 0
law 16562
subst 16553 16554 1 16561 16563
gen 16564
mp 54 16552 16565
intro 16566
* 0 203
= 16568 0
imp 49 16569
all 16570
* 0 0
= 16572 0
ind 49
mul0 0
law 16575
mp 16573 16574 16576
* 0 6
= 16578 1
+ 48 0
+ 7688 0
= 16581 1
add0 48
law 16583
subst 16582 48 0 1552 16584
mulS 0 1
law 16586
subst 16579 16580 0 16585 16587
intro 16588
gen 16589
mp 16571 16577 16590
mp 50 16567 16591
intro 16592
= 123 25
imp 16594 4993
= 138 8
= 137 5
imp 16596 16597
all 16598
spec 40 17 1552
spec 16599 5 16600
spec 16595 1 16601
= 145 1
= 15457 1
spec 14 5 12892
subst 16604 13 8 16605 1552
subst 16603 42 8 16606 15493
mp 36 16602 16607
intro 16608
gen 16609
gen 16610
gen 16611
mp 47 16593 16612
intro 16613
+ 17 203
= 16615 15403
imp 16616 37
imp 38 16617
all 16618
= 2294 6510
imp 16620 114
ind 38
subst 16140 6510 1 12899 1552
subst 1571 2294 1 16623 2300
intro 16624
mp 16621 16622 16625
= 15452 9
inj 25 8
law 16628
+ 122 6
= 16630 1
subst 16631 15403 9 16389 1552
= 1 16630
addS 17 1
law 16634
refl 16615
law 16636
subst 16633 16615 15452 16635 16637
subst 15455 16615 9 16632 16638
mp 16627 16629 16639
mp 36 1552 16640
intro 16641
intro 16642
gen 16643
mp 16619 16626 16644
gen 16645
gen 16646
mp 41 16614 16647
intro 16648
+ 122 18
= 16650 1
+ 1412 5
= 16652 1
+ 2806 1
+ 1381 1
= 16655 10998
spec 10241 17 10242
spec 16656 1 16657
= 16652 13
spec 4450 5 4451
refl 19
law 16661
subst 16659 18 2806 16660 16662
subst 16653 16654 31 16658 16663
= 1 16652
+ 1412 1
= 16666 10997
spec 2541 5 2542
spec 16667 1 16668
subst 16665 19 20 16669 16662
subst 16651 19 31 16664 16670
gen 16671
gen 16672
gen 16673
mp 35 16649 16674
intro 16675
+ 17 13
+ 145 17
= 1 16678
spec 2541 1 2542
spec 10240 5 16680
refl 26
law 16682
subst 16679 26 16677 16681 16683
= 16650 123
refl 20
law 16686
subst 16685 8 13 2838 16687
subst 16651 16677 26 16684 16688
subst 16653 20 26 16689 16669
gen 16690
gen 16691
gen 16692
mp 30 16676 16693
intro 16694
+ 18 203
+ 17 15403
= 16696 16697
imp 21 16698
all 16699
+ 8 0
+ 5 6510
= 16701 16702
ind 21
+ 18 0
= 16705 1
= 18 25
= 1 2294
refl 6510
law 16709
subst 16708 6510 1 12899 16710
subst 16707 1 6510 16711 2310
add0 8
law 16713
subst 16706 8 16702 16712 16714
mp 16703 16704 16715
+ 1412 6
= 16717 1
s 19
s 16652
= 16720 1
s 20
s 16650
= 16723 1
+ 17 9
+ 122 16340
= 16726 123
= 1 15417
subst 16728 15403 9 16389 15429
refl 16725
law 16730
subst 16727 9 15403 16729 16731
= 1 16726
addS 17 8
law 16734
subst 16733 16725 16722 16735 16731
subst 16724 16725 16697 16732 16736
= 16720 203
refl 16719
law 16739
subst 16738 19 20 1552 16740
subst 16721 16722 16697 16737 16741
addS 18 1
law 16743
subst 16718 16719 16697 16742 16744
intro 16745
gen 16746
mp 16700 16716 16747
gen 16748
gen 16749
mp 24 16695 16750
intro 16751
= 15403 12847
imp 14 16753
all 16754
= 6510 2
ind 14
= 1 7271
refl 2
law 16759
subst 16758 2 1 16160 16760
subst 16138 1 2 16761 12899
mp 16756 16757 16762
= 16340 1
s 13
= 1 12850
spec 11 1 1552
spec 10 5 16767
subst 16766 12847 16765 16768 12911
= 16340 203
refl 9
law 16771
subst 16770 8 13 1552 16772
subst 16764 16765 12847 16769 16773
subst 15418 9 12847 16774 16389
intro 16775
gen 16776
mp 16755 16763 16777
gen 16778
mp 16 16752 16779
intro 16780
+ 6 203
s 15403
= 16782 16783
imp 10 16784
all 16785
+ 203 0
= 16787 12896
ind 10
+ 6 0
= 16790 1
subst 15356 1 6510 16711 15379
add0 203
law 16793
subst 16791 203 12896 16792 16794
mp 16788 16789 16795
+ 178 6
= 16797 1
s 7
s 12853
= 16800 1
s 9
s 16340
= 16803 203
refl 16802
law 16805
subst 16804 9 15403 16729 16806
= 16800 203
refl 16799
law 16809
subst 16808 7 9 1552 16810
subst 16801 16802 16783 16807 16811
addS 6 1
law 16813
subst 16798 16799 16783 16812 16814
intro 16815
gen 16816
mp 16786 16796 16817
gen 16818
mp 12 16781 16819
intro 16820
+ 0 203
= 16822 203
imp 3 16823
all 16824
+ 0 0
= 16826 0
ind 3
add0 0
law 16829
mp 16827 16828 16830
+ 0 6
= 16832 1
s 2
s 7271
= 16835 203
refl 16834
law 16837
subst 16836 2 1 1552 16838
addS 0 1
law 16840
subst 16833 16834 203 16839 16841
intro 16842
gen 16843
mp 16825 16831 16844
mp 4 16821 16845"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → (((Nat.succ 0) + n4) = n3)) → ((((∀ n5 : Nat, (((n3 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → (((Nat.succ 0) + n4) = n3)) → ((((∀ n5 : Nat, (((n3 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → (((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False)) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((Nat.succ 0) + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ 0))) → (n4 = 0))) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (((Nat.succ 0) + n4) = n3)) ∧ ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ 0))) → (n4 = 0))) → (((∃ n5 : Nat, ((n0 * n5) = n4)) → (∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))) → (∃ n5 : Nat, ((n0 * n5) = n4))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → (n3 = 0))) → (∃ n4 : Nat, ((n0 * n4) = n3)))))))))))) :=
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
