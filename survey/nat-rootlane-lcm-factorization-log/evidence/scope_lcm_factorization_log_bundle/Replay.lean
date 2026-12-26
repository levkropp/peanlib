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
= 85 33
imp 86 10
all 87
imp 88 10
* 6 2
= 90 40
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 33
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
v n5
* 83 104
s 105
= 85 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 83
= 26 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
* 5 104
s 120
= 3 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 0
= 26 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
= 3 33
imp 135 10
all 136
imp 137 10
* 1 40
s 139
= 25 140
imp 141 10
all 142
imp 143 10
v n9
* 2 140
+ 146 14
= 145 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 144 152
imp 153 10
s 1
* 155 40
s 156
= 32 157
imp 158 10
all 159
imp 160 10
* 2 157
+ 162 6
= 145 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 161 168
imp 169 10
* 1 2
= 171 6
imp 172 10
all 173
imp 174 10
* 14 2
= 176 6
imp 177 10
all 178
imp 179 10
* 5 2
= 181 6
imp 182 10
all 183
imp 184 10
* 0 2
= 186 6
imp 187 10
all 188
imp 189 10
imp 190 180
imp 185 191
all 192
imp 193 10
imp 180 194
imp 195 10
imp 196 10
imp 175 197
imp 198 10
imp 170 199
imp 154 200
imp 138 201
all 202
all 203
all 204
+ 33 2
= 206 83
imp 207 10
all 208
imp 209 10
= 6 82
imp 210 211
= 0 82
imp 213 211
+ 83 2
= 215 4
imp 216 10
all 217
imp 218 10
* 83 6
s 220
= 85 221
imp 222 10
all 223
imp 224 10
* 2 221
+ 226 83
= 14 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 225 232
imp 233 10
= 25 33
imp 235 10
all 236
imp 237 10
v n12
* 6 239
s 240
+ 241 2
s 24
* 243 0
s 244
= 242 245
imp 246 10
all 247
imp 248 10
* 2 245
+ 250 240
= 4 251
imp 252 10
all 253
imp 254 10
imp 255 10
imp 249 256
imp 257 10
imp 64 258
imp 238 259
all 260
all 261
s 104
* 263 6
s 264
= 3 265
imp 266 10
all 267
imp 268 10
* 2 265
+ 270 0
= 14 271
imp 272 10
all 273
imp 274 10
imp 275 10
imp 269 276
imp 277 10
imp 278 10
imp 262 279
imp 280 10
imp 281 10
imp 234 282
imp 283 10
imp 284 10
all 285
imp 286 10
imp 287 10
all 288
imp 289 10
+ 6 2
= 291 104
imp 292 10
all 293
imp 294 10
+ 263 2
* 6 40
= 296 297
imp 298 10
all 299
imp 300 10
imp 301 10
imp 295 302
imp 303 10
imp 304 10
imp 290 305
imp 306 10
imp 307 10
all 308
imp 309 10
imp 219 310
imp 89 311
imp 312 10
imp 214 313
imp 314 10
imp 315 10
imp 212 316
imp 317 10
+ 40 2
= 319 83
imp 320 10
all 321
imp 322 10
imp 323 211
v n13
* 6 325
s 326
+ 327 2
= 328 245
imp 329 10
all 330
imp 331 10
+ 250 326
= 4 333
imp 334 10
all 335
imp 336 10
imp 337 10
imp 332 338
imp 339 10
imp 64 340
imp 238 341
all 342
all 343
imp 344 279
imp 345 10
imp 346 10
imp 234 347
imp 348 10
imp 349 10
all 350
imp 351 10
imp 352 10
all 353
imp 354 10
* 2 6
= 356 4
imp 357 10
imp 355 358
imp 359 10
imp 360 10
all 361
imp 362 10
= 85 40
imp 364 10
all 365
imp 366 10
imp 213 10
* 40 2
= 369 6
imp 370 10
all 371
imp 372 10
imp 373 10
imp 368 374
imp 367 375
imp 376 10
imp 363 377
imp 378 10
imp 379 10
imp 214 380
imp 381 10
imp 382 10
imp 324 383
imp 384 10
imp 385 10
all 386
imp 387 10
= 2 6
imp 388 389
imp 318 390
imp 205 391
imp 134 392
imp 119 393
imp 103 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
imp 402 10
imp 81 403
imp 404 10"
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
s 51
+ 747 1
* 51 5
s 749
= 748 750
imp 751 89
all 752
imp 753 89
* 1 750
+ 755 51
= 17 756
imp 757 89
all 758
imp 759 89
imp 760 89
imp 754 761
imp 762 89
= 184 0
imp 764 89
all 765
imp 766 89
* 5 394
s 768
+ 769 1
s 183
* 771 127
s 772
= 770 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 768
= 142 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
imp 355 786
imp 767 787
all 788
all 789
imp 763 89
imp 790 791
imp 792 89
imp 793 89
imp 763 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
all 802
* 183 720
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 558
imp 541 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 394 673
imp 828 89
all 829
imp 830 89
imp 831 89
imp 671 832
imp 833 89
imp 834 558
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 549
s 845
+ 846 1
= 847 773
imp 848 89
all 849
imp 850 89
+ 778 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 355 859
imp 713 860
all 861
all 862
imp 709 89
imp 863 864
imp 865 89
imp 866 89
imp 763 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 542
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 394
s 884
+ 885 1
s 591
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 763 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
= 268 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 272 932
all 933
all 934
all 935
* 5 542
s 937
+ 938 1
= 939 773
imp 940 89
all 941
imp 942 89
+ 778 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 355 951
imp 767 952
all 953
all 954
= 695 750
imp 956 89
all 957
imp 958 89
+ 755 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 763 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 695 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 763 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 549
imp 1008 89
all 1009
imp 1010 89
* 5 720
s 1012
+ 1013 1
= 1014 773
imp 1015 89
all 1016
imp 1017 89
+ 778 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 355 1026
imp 1011 1027
all 1028
all 1029
* 593 5
s 1031
= 695 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 763 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 592 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 763 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 773
imp 1103 89
all 1104
imp 1105 89
+ 778 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 355 1114
imp 713 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 763 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 720 542
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 394 127
s 1138
+ 1139 1
+ 542 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 763 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 720
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 592 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 763 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 763 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 378 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 748 394
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 773
imp 1253 89
all 1254
imp 1255 89
+ 778 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 355 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 763 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 394 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 549
* 1296 5
s 1297
= 695 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 763 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 527
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 394 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 695 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 763 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 748 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 527
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 748 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 542 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 773
imp 1515 89
all 1516
imp 1517 89
+ 778 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 355 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 763 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 394
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 748 542
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 542 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 763 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 394
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 207 123
imp 927 1628
all 1629
all 1630
= 48 5
imp 1632 89
all 1633
imp 1634 89
imp 1635 206
all 1636
imp 298 119
imp 927 1638
all 1639
all 1640
= 59 51
imp 1642 89
all 1643
imp 1644 89
imp 1645 980
all 1646
= 25 51
imp 1648 89
all 1649
imp 1650 89
imp 1651 1624
all 1652
all 1653
= 51 0
imp 1655 1415
= 64 51
imp 1657 89
imp 1057 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1655 89
imp 1664 1482
imp 1480 1665
imp 1666 89
imp 1663 1667
imp 1668 89
imp 1669 89
imp 1656 1670
imp 1671 89
imp 1672 89
imp 1467 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 206
all 1679
all 1680
= 1428 17
imp 1682 89
all 1683
imp 1684 89
imp 1432 931
imp 1287 1686
all 1687
imp 1688 89
imp 272 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 931 927
imp 1432 1695
imp 1694 1696
all 1697
all 1698
all 1699
all 1700
imp 1415 89
all 1696
imp 1703 89
imp 927 1704
imp 1705 89
imp 1706 89
imp 931 1707
imp 1708 89
imp 1709 207
imp 1702 1710
imp 1234 1711
all 1712
all 1713
all 1714
= 592 127
imp 1716 89
all 1717
imp 1718 89
s 161
+ 1720 1
= 1721 163
imp 1722 89
all 1723
imp 1724 89
imp 123 1725
imp 255 1726
imp 1719 1727
all 1728
all 1729
all 1730
all 1731
imp 1622 89
all 1733
imp 1734 89
all 1735
all 1736
imp 1651 1468
imp 206 1468
= 748 17
imp 1740 89
all 1741
imp 1742 89
imp 767 860
all 1744
all 1745
imp 1746 968
imp 1747 89
imp 1748 89
imp 763 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
* 5 127
= 184 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 219 1763
imp 1764 89
imp 1765 89
imp 1757 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 259 1771
imp 1743 1772
imp 1773 89
imp 1739 1774
imp 1775 89
imp 1776 89
imp 1738 1777
imp 1778 89
imp 409 1779
all 1780
all 1781
imp 1466 206
imp 1415 206
imp 713 1027
all 1785
all 1786
imp 1787 864
imp 1788 89
imp 1789 89
imp 763 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
* 5 142
= 695 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 294 1804
imp 1805 89
imp 1806 89
imp 1798 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 255 1812
imp 1480 1813
imp 1814 89
imp 1784 1815
imp 1816 89
imp 1817 89
imp 1783 1818
imp 1819 89
imp 1820 1812
imp 255 1821
imp 1480 1822
all 1823
all 1824
all 1825
imp 201 89
imp 1827 219
all 1828
all 1829
= 592 768
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 393 1835
imp 1836 89
imp 1837 89
imp 1224 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 523 1843
imp 1427 1844
imp 1845 89
imp 1417 1846
imp 1847 89
imp 1848 89
imp 1416 1849
imp 1850 89
imp 1803 1851
imp 294 1852
imp 1798 1853
imp 523 1854
imp 1427 1855
all 1856
all 1857
all 1858
all 1859
imp 875 259
all 1861
all 1862
imp 259 1863
all 1864
imp 206 1415
= 184 1799
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 219 1871
imp 1872 89
imp 1873 89
imp 1057 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 259 1879
imp 1480 1880
imp 1881 89
imp 1866 1882
imp 1883 89
imp 1884 89
imp 1467 1885
imp 1886 89
imp 875 1887
imp 1480 1888
all 1889
all 1890
all 1891
= 748 5
imp 1893 89
all 1894
imp 1895 89
= 6 0
imp 1897 206
= 246 183
imp 1899 89
all 1900
imp 1901 89
= 8 313
imp 1903 89
all 1904
imp 1905 89
s 313
+ 1907 1
= 1908 1799
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
imp 1915 89
imp 1798 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1902 1921
imp 1480 1922
imp 1923 89
imp 1898 1924
imp 1925 89
imp 1926 89
imp 1783 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
all 1932
imp 1896 1933
all 1934
= 8 51
imp 1936 89
all 1937
imp 1938 89
imp 1939 1468
imp 1468 1468
= 246 0
imp 1942 89
all 1943
imp 1944 89
imp 231 89
all 1946
imp 1947 89
* 5 17
= 246 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 1956 89
imp 979 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1945 1962
imp 1896 1963
imp 1964 89
imp 1941 1965
imp 1966 89
imp 1967 89
imp 1940 1968
imp 1969 89
all 1970
imp 1651 1779
all 1972
all 1973
imp 1820 89
all 1975
imp 1976 89
all 1977
all 1978
imp 1948 206
all 1980
imp 298 298
imp 102 1982
all 1983
imp 1984 89
imp 92 1985
imp 1986 89
imp 1987 89
imp 102 1988
imp 1989 89
all 1990
+ 69 1
= 1992 127
imp 1993 89
imp 453 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 259 2002
all 2003
all 2004
= 1 127
imp 1233 2006
+ 268 5
= 2008 142
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 453 2013
imp 2014 89
imp 523 2015
imp 2016 89
imp 2007 2017
imp 2018 89
imp 1996 2019
all 2020
all 2021
all 2022
all 2023
= 1 17
imp 1415 2025
+ 70 5
= 2027 127
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 409 2032
imp 2033 89
imp 255 2034
imp 2035 89
imp 2026 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
all 2041
all 2042
imp 446 298
imp 527 2044
all 2045
imp 2046 89
imp 298 2047
imp 2048 89
imp 2049 89
imp 446 2050
imp 2051 89
imp 527 298
imp 446 2053
all 2054
imp 2055 89
imp 446 2056
imp 2057 89
imp 2058 89
imp 298 2059
imp 2060 89
imp 2052 2061
all 2062
all 2063
all 2064
= 268 18
imp 2066 89
all 2067
imp 2068 89
imp 2069 931
imp 272 2070
all 2071
all 2072
all 2073
imp 2069 272
imp 931 2075
all 2076
all 2077
all 2078
+ 17 163
+ 0 268
= 2080 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 927
all 2089
all 2090
* 394 5
+ 142 2092
+ 127 1283
= 2093 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
+ 127 2092
+ 17 1283
= 2102 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
= 2093 2103
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2110 2117
imp 2101 2118
all 2119
all 2120
all 2121
all 2122
* 142 5
+ 127 2124
+ 17 1428
= 2125 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
+ 17 2124
+ 127 1428
= 2134 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2133 2142
all 2143
all 2144
all 2145
= 1428 127
imp 2147 89
all 2148
imp 2149 89
imp 2133 2110
imp 2150 2151
all 2152
all 2153
all 2154
all 2155
imp 927 2088
all 2157
all 2158
imp 398 298
imp 527 2160
all 2161
imp 2162 89
imp 527 2163
imp 2164 89
imp 2165 89
imp 446 2166
imp 2167 89
imp 446 2160
all 2169
imp 2170 89
imp 527 2171
imp 2172 89
imp 2173 89
imp 298 2174
imp 2175 89
imp 2168 2176
imp 2101 2177
all 2178
all 2179
all 2180
all 2181
= 7 142
imp 2183 89
all 2184
imp 2185 89
+ 378 1
= 2187 142
imp 2188 89
imp 2186 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 523 2194
imp 2195 89
imp 1417 2196
imp 2197 89
imp 1996 2198
all 2199
all 2200
all 2201
all 2202
imp 255 1999
imp 2204 89
imp 1784 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
all 2210
all 2211
= 695 394
imp 2213 89
all 2214
imp 2215 89
* 142 127
+ 2217 17
= 2218 394
imp 2219 89
imp 2216 2220
imp 2221 89
= 7 394
imp 2223 89
all 2224
imp 2225 89
+ 2124 1
= 2227 394
imp 2228 89
imp 2226 2229
imp 2230 89
= 17 1
imp 2232 89
imp 1610 2233
imp 2234 89
imp 2231 2235
imp 2222 2236
all 2237
all 2238
all 2239
all 2240
all 2241
all 2242
imp 2019 1996
imp 2198 2244
imp 523 2245
all 2246
all 2247
all 2248
all 2249
imp 2019 1993
imp 2198 2251
all 2252
all 2253
all 2254
all 2255
+ 142 268
= 2080 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2038 2264
all 2265
all 2266
all 2267
= 5 17
imp 1350 2269
= 184 142
imp 2271 89
all 2272
imp 2273 89
+ 1428 17
= 2275 127
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
imp 389 2282
imp 2283 89
imp 2270 2284
imp 2285 89
imp 398 2053
all 2287
imp 2288 89
imp 446 2289
imp 2290 89
imp 2291 89
imp 527 2292
imp 2293 89
imp 2176 2294
imp 2286 2295
all 2296
all 2297
all 2298
all 2299
imp 2052 89
all 2301
imp 2302 89
imp 405 2303
all 2304
all 2305
all 2306
all 2303
all 2308
imp 2052 446
all 2310
all 2311
all 2312
imp 1057 298
all 2314
imp 1348 1415
imp 1279 1418
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 1234 1288
imp 1248 2322
imp 2323 89
imp 2321 2324
imp 2325 89
imp 2326 89
imp 1417 2327
imp 2328 89
imp 2329 89
imp 2316 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 136
all 2336
imp 2315 2337
imp 2337 2315
imp 2339 89
imp 2338 2340
imp 2341 89
imp 207 2342
imp 1480 2343
all 2344
all 2345
all 2346
imp 980 89
imp 2348 2006
imp 527 2349
all 2350
imp 2351 89
imp 1480 2352
imp 2353 89
imp 1798 446
all 2355
imp 1350 1415
= 64 142
imp 2358 89
imp 1279 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 1387 1288
imp 1248 2365
imp 2366 89
imp 2364 2367
imp 2368 89
imp 2369 89
imp 2357 2370
imp 2371 89
imp 2372 89
imp 2316 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 123
all 2379
imp 2356 2380
imp 2380 2356
imp 2382 89
imp 2381 2383
imp 2384 89
imp 1702 2385
imp 2354 2386
all 2387
all 2388
all 2389
imp 1378 2359
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 2367
imp 2396 89
imp 2397 89
imp 1351 2398
imp 2399 89
imp 2400 89
imp 1349 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2378 119
imp 2406 2407
all 2408
all 2409
all 2410
all 2411
= 59 542
imp 2413 89
all 2414
imp 2415 89
= 1 394
imp 2348 2417
imp 2416 2418
all 2419
imp 2420 89
imp 1248 2421
imp 2422 89
imp 1507 1233
imp 1509 1233
imp 1180 1527
all 2426
all 2427
imp 2428 1367
imp 2429 89
imp 2430 89
imp 763 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 1588
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 1601
imp 2445 89
imp 2446 89
imp 2425 2447
imp 2448 89
imp 2449 89
imp 2424 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 1586 2359
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 1387 1598
imp 1552 2461
imp 2462 89
imp 2460 2463
imp 2464 89
imp 2465 89
imp 2357 2466
imp 2467 89
imp 2468 89
imp 1571 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2150 123
imp 2474 2475
imp 2455 2476
imp 1234 2477
imp 1387 2478
imp 2423 2479
all 2480
all 2481
all 2482
all 2483
all 2484
= 70 142
imp 2486 89
all 2487
imp 2488 89
= 70 127
imp 2490 89
all 2491
imp 2492 89
imp 527 446
imp 398 2494
all 2495
imp 2496 89
imp 2493 2497
imp 2498 89
imp 2499 89
imp 2489 2500
imp 2501 89
imp 2502 2045
all 2503
all 2504
all 2505
all 2506
= 748 549
imp 2508 89
all 2509
imp 2510 89
= 59 720
imp 2512 89
all 2513
imp 2514 89
= 1 549
imp 2348 2516
imp 2515 2517
all 2518
imp 2519 89
imp 2511 2520
imp 2521 89
= 394 0
imp 2523 89
= 1428 542
imp 2525 89
all 2526
imp 2527 89
= 1428 394
imp 2529 89
all 2530
imp 2531 89
= 59 549
imp 2533 89
all 2534
imp 2535 89
imp 2416 398
imp 2536 2537
all 2538
imp 2539 89
imp 2532 2540
imp 2541 89
imp 2542 89
imp 2528 2543
imp 2544 89
+ 720 1
= 2546 51
imp 2547 89
all 2548
imp 2549 89
imp 2550 1350
= 542 0
imp 2552 1350
v n13
* 5 2554
s 2555
+ 2556 1
= 2557 773
imp 2558 89
all 2559
imp 2560 89
+ 778 2555
= 142 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 355 2569
imp 1292 2570
all 2571
all 2572
imp 2573 1312
imp 2574 89
imp 2575 89
imp 763 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
= 64 549
imp 2585 89
imp 2584 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 748 720
imp 2592 89
all 2593
imp 2594 89
imp 2552 89
* 720 1
= 2597 5
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2595 2603
imp 2604 89
imp 2591 2605
imp 2606 89
imp 2607 89
imp 2553 2608
imp 2609 89
imp 2610 89
imp 2551 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2550 1233
imp 2523 1233
imp 1180 2570
all 2619
all 2620
imp 2621 1367
imp 2622 89
imp 2623 89
imp 763 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
= 64 542
imp 2633 89
imp 2632 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2524 2602
imp 2595 2640
imp 2641 89
imp 2639 2642
imp 2643 89
imp 2644 89
imp 2618 2645
imp 2646 89
imp 2647 89
imp 2617 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2550 1415
imp 1011 2570
all 2655
all 2656
imp 2657 1046
imp 2658 89
imp 2659 89
imp 763 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 1588
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 1553 2602
imp 2595 2674
imp 2675 89
imp 2673 2676
imp 2677 89
imp 2678 89
imp 1572 2679
imp 2680 89
imp 2681 89
imp 2654 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 132 2025
imp 2687 2688
imp 2653 2689
imp 2616 2690
imp 2545 2691
imp 1387 2692
imp 1553 2693
imp 2524 2694
imp 2522 2695
all 2696
all 2697
all 2698
all 2699
all 2700
all 2701
all 2702
imp 1609 89
all 2704
imp 2705 89
imp 2706 2025
all 2707
imp 1444 2708
all 2709
all 2710
all 2711
all 2712
imp 927 1239
all 2714
all 2715
all 2716
= 268 394
imp 2718 89
all 2719
imp 2720 89
= 268 142
imp 2722 89
all 2723
imp 2724 89
imp 398 527
imp 2416 2726
all 2727
imp 2728 89
imp 2725 2729
imp 2730 89
imp 2731 89
imp 2721 2732
imp 2733 89
* 17 394
= 59 2735
imp 2736 89
all 2737
imp 2738 89
* 17 142
= 59 2740
imp 2741 89
all 2742
imp 2743 89
* 17 127
= 59 2745
imp 2746 89
all 2747
imp 2748 89
imp 2744 2749
imp 2739 2750
imp 2734 2751
all 2752
all 2753
all 2754
all 2755
all 2756
imp 119 927
all 2758
all 2759
imp 298 980
imp 446 2761
all 2762
= 55 17
imp 2764 89
all 2765
imp 2766 89
imp 298 1645
imp 446 2768
all 2769
imp 2770 89
imp 97 2771
imp 2772 89
imp 2773 89
imp 2767 2774
imp 2775 89
imp 2763 2776
all 2777
all 2778
imp 446 980
imp 298 2780
all 2781
= 59 378
imp 2783 89
all 2784
imp 2785 89
imp 2786 446
imp 446 2786
imp 2788 89
imp 2787 2789
imp 2790 89
imp 2782 2791
all 2792
all 2793
all 2794
imp 527 980
imp 298 2796
all 2797
imp 2786 298
imp 298 2786
imp 2800 89
imp 2799 2801
imp 2802 89
imp 2798 2803
all 2804
all 2805
all 2806
imp 272 89
imp 276 89
imp 1482 2809
imp 2808 2810
imp 2354 2811
all 2812
all 2813
all 2814
+ 549 1
= 2816 51
imp 2817 89
all 2818
imp 2819 89
imp 2820 1350
imp 2523 1350
v n12
* 5 2823
s 2824
+ 2825 1
= 2826 773
imp 2827 89
all 2828
imp 2829 89
+ 778 2824
= 142 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 355 2838
imp 1292 2839
all 2840
all 2841
imp 2842 1312
imp 2843 89
imp 2844 89
imp 763 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
= 1379 542
imp 2854 89
imp 2853 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
* 549 1
= 2861 17
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2524 2866
imp 2511 2867
imp 2868 89
imp 2860 2869
imp 2870 89
imp 2871 89
imp 2822 2872
imp 2873 89
imp 2874 89
imp 2821 2875
imp 2876 89
imp 2820 1233
imp 1180 2839
all 2879
all 2880
imp 2881 1367
imp 2882 89
imp 2883 89
imp 763 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 1588
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
= 2861 5
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 1553 2902
imp 2511 2903
imp 2904 89
imp 2897 2905
imp 2906 89
imp 2907 89
imp 2425 2908
imp 2909 89
imp 2910 89
imp 2878 2911
imp 2912 89
+ 127 17
= 2914 0
imp 2820 2915
* 394 142
= 2917 0
imp 2918 2915
+ 810 720
= 184 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 2839
all 2925
all 2926
+ 549 542
s 2928
* 2929 5
s 2930
= 695 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 127
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2927 2945
imp 2946 89
imp 2947 89
imp 763 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
* 1 69
* 542 394
= 2957 2958
imp 2959 89
imp 2956 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2918 89
= 2861 69
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2966 2971
imp 2511 2972
imp 2973 89
imp 2965 2974
imp 2975 89
imp 2976 89
imp 2919 2977
imp 2978 89
imp 2979 89
imp 2916 2980
imp 2981 89
imp 2913 2982
imp 2877 2983
imp 1553 2984
imp 2524 2985
imp 2522 2986
all 2987
all 2988
all 2989
all 2990
all 2991
all 2992
all 2993
imp 2918 1350
= 64 2958
imp 2996 89
imp 2853 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2966 2902
imp 2511 3003
imp 3004 89
imp 3002 3005
imp 3006 89
imp 3007 89
imp 2995 3008
imp 3009 89
imp 3010 89
imp 2821 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 2892 2634
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 2524 2902
imp 2511 3022
imp 3023 89
imp 3021 3024
imp 3025 89
imp 3026 89
imp 2618 3027
imp 3028 89
imp 3029 89
imp 2878 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2820 1415
imp 1011 2839
all 3037
all 3038
imp 3039 1046
imp 3040 89
imp 3041 89
imp 763 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 1588
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 2905
imp 3056 89
imp 3057 89
imp 1572 3058
imp 3059 89
imp 3060 89
imp 3036 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 17 8
imp 3066 3067
imp 3035 3068
imp 3016 3069
all 3070
all 3071
all 3072
imp 207 3073
imp 1702 3074
imp 2354 3075
all 3076
all 3077
all 3078
imp 1432 927
imp 1287 3080
all 3081
imp 3082 89
imp 931 3083
imp 3084 89
imp 3085 89
imp 1432 3086
imp 3087 89
imp 3088 119
imp 1694 3089
all 3090
all 3091
all 3092
all 3093
imp 1233 206
+ 163 1
= 3096 142
imp 3097 89
imp 2186 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 523 3103
imp 3104 89
imp 3095 3105
imp 3106 89
imp 3107 119
imp 2198 3108
all 3109
all 3110
all 3111
all 3112
= 3096 17
imp 3114 89
imp 2186 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 523 3120
imp 3121 89
imp 3095 3122
imp 3123 89
imp 3124 924
imp 272 3125
all 3126
all 3127
all 3128
imp 1468 206
= 7 0
imp 3131 89
all 3132
imp 3133 89
* 0 5
+ 3135 1
= 3136 17
imp 3137 89
imp 3134 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 1945 3143
imp 3144 89
imp 3130 3145
imp 3146 89
imp 3147 206
all 3148
all 3149
= 1992 2217
imp 3151 89
imp 453 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 255 3157
imp 3158 89
imp 1784 3159
imp 3160 89
imp 3161 3088
imp 2502 3162
all 3163
all 3164
all 3165
all 3166
imp 3088 2783
imp 2502 3168
all 3169
all 3170
all 3171
all 3172
= 59 810
imp 3174 89
all 3175
imp 3176 89
= 1 720
imp 2348 3178
imp 3177 3179
all 3180
imp 3181 89
imp 2595 3182
imp 3183 89
= 2861 394
imp 3185 89
all 3186
imp 3187 89
= 1554 394
imp 3189 89
all 3190
imp 3191 89
imp 2901 1597
imp 2601 3193
all 3194
imp 3195 89
imp 3192 3196
imp 3197 89
imp 3198 89
imp 3188 3199
imp 3200 89
+ 810 1
= 3202 51
imp 3203 89
all 3204
imp 3205 89
imp 3206 1509
= 549 0
imp 3208 1509
= 184 1249
imp 3210 89
all 3211
imp 3212 89
v n14
* 5 3214
s 3215
+ 3216 1
= 3217 773
imp 3218 89
all 3219
imp 3220 89
+ 778 3215
= 142 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 355 3229
imp 3213 3230
all 3231
all 3232
s 720
* 3234 5
s 3235
= 695 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 127
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3249 89
imp 3233 3250
imp 3251 89
imp 3252 89
imp 763 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
= 64 720
imp 3262 89
imp 3261 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
= 748 810
imp 3269 89
all 3270
imp 3271 89
imp 3208 89
* 810 1
= 3274 5
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3272 3280
imp 3281 89
imp 3268 3282
imp 3283 89
imp 3284 89
imp 3209 3285
imp 3286 89
imp 3287 89
imp 3207 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3206 1350
imp 1292 3230
all 3295
all 3296
imp 3297 1312
imp 3298 89
imp 3299 89
imp 763 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 2586
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 2596 3279
imp 3272 3314
imp 3315 89
imp 3313 3316
imp 3317 89
imp 3318 89
imp 2553 3319
imp 3320 89
imp 3321 89
imp 3294 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3206 1233
imp 1180 3230
all 3329
all 3330
imp 3331 1367
imp 3332 89
imp 3333 89
imp 763 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 2634
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 2524 3279
imp 3272 3348
imp 3349 89
imp 3347 3350
imp 3351 89
imp 3352 89
imp 2618 3353
imp 3354 89
imp 3355 89
imp 3328 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 136 123
imp 665 3362
imp 3361 3363
imp 3327 3364
imp 3293 3365
imp 3201 3366
imp 2524 3367
imp 2596 3368
imp 3184 3369
all 3370
all 3371
all 3372
all 3373
all 3374
all 3375
all 3376
all 3377
= 246 394
imp 3379 89
all 3380
imp 3381 89
imp 1224 123
imp 1210 3383
imp 147 3384
imp 3382 3385
all 3386
all 3387
all 3388
all 3389
all 3390
= 8 394
imp 3392 89
all 3393
imp 3394 89
+ 593 1
= 3396 937
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 89
imp 1378 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 389 3409
imp 1248 3410
imp 3411 89
imp 1351 3412
imp 3413 89
imp 3414 89
imp 1349 3415
imp 3416 89
= 695 17
imp 3418 89
all 3419
imp 3420 89
= 592 5
imp 3422 89
all 3423
imp 3424 89
imp 1129 3425
imp 3421 3426
imp 3417 3427
imp 389 3428
imp 1248 3429
all 3430
all 3431
all 3432
all 3433
all 3434
imp 393 405
imp 1129 3436
imp 3417 3437
imp 1248 3438
all 3439
all 3440
all 3441
all 3442
all 3443
imp 1414 206
imp 1129 1838
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 523 3450
imp 1427 3451
imp 3452 89
imp 3095 3453
imp 3454 89
imp 3455 89
imp 3445 3456
imp 3457 89
imp 3458 123
imp 2406 3459
all 3460
all 3461
all 3462
all 3463
imp 1129 393
imp 405 3465
imp 3417 3466
imp 389 3467
imp 1248 3468
all 3469
all 3470
all 3471
all 3472
all 3473
imp 1820 206
imp 1466 3475
all 3476
all 3477
all 3478
all 3468
all 3480
all 3481
all 3482
all 3483
imp 1651 206
= 246 1758
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 1948 3490
imp 3491 89
imp 3492 89
imp 875 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 1945 3498
imp 1743 3499
imp 3500 89
imp 3130 3501
imp 3502 89
imp 3503 89
imp 3485 3504
imp 3505 89
imp 3506 206
all 3507
all 3508
imp 1279 3404
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 389 3514
imp 1248 3515
imp 3516 89
imp 2357 3517
imp 3518 89
imp 3519 89
imp 2316 3520
imp 3521 89
imp 1348 206
imp 713 1265
all 3524
all 3525
imp 3526 864
imp 3527 89
imp 3528 89
imp 763 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
= 592 937
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 393 3542
imp 3543 89
imp 3544 89
imp 3537 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 523 3550
imp 1248 3551
imp 3552 89
imp 3095 3553
imp 3554 89
imp 3555 89
imp 3523 3556
imp 3557 89
imp 3558 123
imp 3522 3559
imp 147 3560
all 3561
all 3562
all 3563
all 3564
all 3565
= 1 542
imp 2348 3567
imp 2536 3568
all 3569
imp 3570 89
imp 1552 3571
imp 3572 89
* 51 142
s 3574
= 748 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 51
= 394 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
= 695 542
imp 3589 89
all 3590
imp 3591 89
* 313 549
s 3593
= 184 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 17
= 720 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
* 1907 549
s 3608
= 7 3609
imp 3610 89
all 3611
imp 3612 89
* 1 3609
+ 3614 5
= 720 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3613 3620
imp 3621 89
= 318 5
imp 3623 89
all 3624
imp 3625 89
= 601 5
imp 3627 89
all 3628
imp 3629 89
imp 3630 1695
all 3631
imp 3632 89
imp 927 3633
imp 3634 89
imp 3635 89
imp 3626 3636
imp 3637 89
imp 3622 3638
imp 3607 3639
imp 3592 3640
all 3641
all 3642
all 3643
imp 1507 206
imp 713 1527
all 3646
all 3647
imp 3648 864
imp 3649 89
imp 3650 89
imp 763 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 592 845
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 393 3664
imp 3665 89
imp 3666 89
imp 3659 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 523 3672
imp 1552 3673
imp 3674 89
imp 3095 3675
imp 3676 89
imp 3677 89
imp 3645 3678
imp 3679 89
imp 2668 2359
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 1387 2602
imp 2595 3686
imp 3687 89
imp 3685 3688
imp 3689 89
imp 3690 89
imp 2357 3691
imp 3692 89
imp 3693 89
imp 2654 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 219
all 3700
imp 3701 89
imp 1702 3702
imp 3703 89
imp 3680 3704
imp 3644 3705
imp 499 3706
imp 3588 3707
imp 3573 3708
all 3709
all 3710
all 3711
all 3712
all 3713
all 3714
imp 1709 927
all 3716
all 3717
all 3718
imp 1709 931
all 3720
all 3721
all 3722
imp 3644 300
imp 499 3724
imp 3588 3725
all 3726
all 3727
all 3728
all 3729
all 3730
* 51 394
s 3732
= 748 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 51
= 542 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
* 591 394
s 3747
= 695 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 127
= 542 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
= 695 549
imp 3762 89
all 3763
imp 3764 89
* 313 720
s 3766
= 184 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 17
= 810 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
* 1907 720
s 3781
= 7 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 5
= 810 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3795 3638
imp 3780 3796
imp 3765 3797
all 3798
all 3799
all 3800
= 3396 1012
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3395 3806
imp 3807 89
imp 3808 89
imp 3050 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 389 3814
imp 2511 3815
imp 3816 89
imp 2357 3817
imp 3818 89
imp 3819 89
imp 3036 3820
imp 3821 89
= 1 5
imp 3699 3823
imp 3822 3824
imp 3801 3825
imp 3761 3826
imp 3746 3827
imp 2522 3828
all 3829
all 3830
all 3831
all 3832
all 3833
all 3834
all 3835
hyp
mp 746 3837 3837
mp 3836 3838 3837
intro 3839
intro 3840
imp 3206 1415
imp 1011 3230
all 3843
all 3844
imp 3845 1046
imp 3846 89
imp 3847 89
imp 763 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 1588
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 1553 3279
imp 3272 3862
imp 3863 89
imp 3861 3864
imp 3865 89
imp 3866 89
imp 1572 3867
imp 3868 89
imp 3869 89
imp 3842 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 294
all 3876
imp 3877 89
imp 1234 3878
imp 3879 89
spec 229 1 3837
spec 228 5 3881
mp 3877 3837 3837
intro 3883
intro 3884
mp 3879 3837 3885
intro 3886
dne 3887
spec 3876 1 3888
mp 3699 3889 3837
mp 219 3882 3890
imp 3875 136
imp 3050 527
all 3893
all 3892
imp 3894 3895
imp 3895 3894
imp 3897 89
imp 3896 3898
imp 713 2570
all 3900
all 3901
imp 3902 864
imp 3903 89
imp 3904 89
imp 763 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 398
all 3914
+ 1249 1
= 3916 51
imp 3917 89
all 3918
imp 3919 89
imp 3920 1415
imp 2523 1415
v n15
* 5 3923
s 3924
+ 3925 1
= 3926 773
imp 3927 89
all 3928
imp 3929 89
+ 778 3924
= 142 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 355 3938
imp 1011 3939
all 3940
all 3941
imp 3942 1046
imp 3943 89
imp 3944 89
imp 763 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 2634
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
= 748 1249
imp 3959 89
all 3960
imp 3961 89
* 1249 1
= 3963 5
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 2524 3968
imp 3962 3969
imp 3970 89
imp 3958 3971
imp 3972 89
imp 3973 89
imp 3922 3974
imp 3975 89
imp 3976 89
imp 3921 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 123
all 3983
imp 3915 3984
imp 3984 3915
imp 3986 89
imp 3985 3987
imp 3988 89
imp 1387 3989
imp 3184 3990
= 59 1249
imp 3992 89
all 3993
imp 3994 89
= 1 810
imp 2348 3996
imp 3995 3997
all 3998
imp 3999 89
imp 3272 4000
imp 4001 89
imp 713 3230
all 4003
all 4004
imp 4005 864
imp 4006 89
imp 4007 89
imp 763 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 446
all 4017
+ 1511 1
= 4019 51
imp 4020 89
all 4021
imp 4022 89
imp 4023 1415
v n16
* 5 4025
s 4026
+ 4027 1
= 4028 773
imp 4029 89
all 4030
imp 4031 89
+ 778 4026
= 142 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
imp 355 4040
imp 1011 4041
all 4042
all 4043
imp 4044 1046
imp 4045 89
imp 4046 89
imp 763 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 2359
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
= 748 1511
imp 4061 89
all 4062
imp 4063 89
* 1511 1
= 4065 5
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 1387 4070
imp 4064 4071
imp 4072 89
imp 4060 4073
imp 4074 89
imp 4075 89
imp 2357 4076
imp 4077 89
imp 4078 89
imp 4024 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 123
all 4085
imp 4018 4086
imp 4086 4018
imp 4088 89
imp 4087 4089
imp 4090 89
imp 1702 4091
imp 4002 4092
all 4093
spec 2389 542 3837
spec 4094 17 4095
spec 3991 5 4096
mp 2522 4097 3837
mp 1234 4098 3837
mp 3896 3837 3837
intro 4100
intro 4101
mp 3899 4099 4102
intro 4103
dne 4104
= 695 720
imp 4106 89
all 4107
imp 4108 89
* 313 810
s 4110
= 184 4111
imp 4112 89
all 4113
imp 4114 89
* 1 4111
+ 4116 17
= 1249 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
* 1907 810
s 4125
= 7 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 5
= 1249 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 4139 3638
imp 4124 4140
imp 4109 4141
all 4142
all 4143
all 4144
* 593 542
s 4146
= 592 4147
imp 4148 89
all 4149
imp 4150 89
* 1 4147
+ 4152 142
= 549 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4151 4158
imp 4159 89
* 51 542
s 4161
= 748 4162
imp 4163 89
all 4164
imp 4165 89
* 1 4162
+ 4167 51
= 549 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4166 4173
imp 4174 89
* 51 549
s 4176
= 748 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 51
= 720 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
* 876 549
s 4191
= 3396 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 394
= 720 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
= 695 810
imp 4206 89
all 4207
imp 4208 89
* 313 1249
s 4210
= 184 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 17
= 1511 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
* 1907 1249
s 4225
= 7 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 5
= 1511 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 3638
imp 4224 4240
imp 4209 4241
all 4242
all 4243
all 4244
= 8 542
imp 4246 89
all 4247
imp 4248 89
imp 4249 398
imp 259 4250
imp 4245 4251
imp 4205 4252
imp 4190 4253
* 51 720
s 4255
= 748 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 51
= 810 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
* 1296 720
s 4270
= 184 4271
imp 4272 89
all 4273
imp 4274 89
* 1 4271
+ 4276 17
= 810 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4275 4282
imp 4283 89
= 695 1249
imp 4285 89
all 4286
imp 4287 89
* 313 1511
s 4289
= 184 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 17
= 2823 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
* 1907 1511
s 4304
= 7 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 5
= 2823 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
imp 4318 3638
imp 4303 4319
imp 4288 4320
all 4321
all 4322
all 4323
= 8 549
imp 4325 89
all 4326
imp 4327 89
imp 4328 298
imp 259 4329
imp 4324 4330
imp 4284 4331
imp 4269 4332
all 4333
* 51 810
s 4335
= 748 4336
imp 4337 89
all 4338
imp 4339 89
* 1 4336
+ 4341 51
= 1249 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4340 4347
imp 4348 89
* 313 2823
s 4350
= 184 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 17
= 2554 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
* 1907 2823
s 4365
= 7 4366
imp 4367 89
all 4368
imp 4369 89
* 1 4366
+ 4371 5
= 2554 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
imp 4379 3638
imp 4364 4380
imp 3592 4381
all 4382
all 4383
all 4384
imp 4385 300
imp 4124 4386
imp 4349 4387
all 4388
all 4389
= 1511 3581
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 3579 4395
imp 4396 89
= 1511 492
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 490 4402
imp 4403 89
= 3214 3600
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 3598 4409
imp 4410 89
= 3214 3615
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 3613 4416
imp 4417 89
imp 4418 3638
imp 4411 4419
imp 3592 4420
all 4421
all 4422
all 4423
imp 4424 300
imp 4404 4425
imp 4397 4426
all 4427
all 4428
all 4429
spec 3730 542 3837
spec 4430 394 4431
spec 4390 142 4432
spec 4334 127 4433
spec 4254 1 4434
mp 4175 4435 3837
mp 4160 4436 3837
mp 4145 4437 3837
imp 2632 259
imp 4016 259
all 4440
= 246 720
imp 4442 89
all 4443
imp 4444 89
spec 1864 549 3837
= 246 747
imp 4447 89
all 4448
imp 4449 89
imp 1896 259
imp 4450 4451
imp 123 259
imp 255 4453
all 4454
spec 140 51 3837
spec 4455 747 4456
spec 4452 549 4457
spec 117 51 3837
mp 4450 4458 4459
mp 2595 3837 3837
intro 4461
intro 4462
mp 3183 3837 4463
intro 4464
dne 4465
mp 2595 4460 4466
mp 4445 4446 4467
spec 4441 17 4468
spec 4439 1 4469
mp 3050 4470 3837
mp 259 4438 4471
= 128 127
imp 4473 89
all 4474
imp 4475 89
+ 876 1
= 4477 1100
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4249 4482
imp 4483 89
imp 4484 89
imp 2632 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 3382 4490
imp 2595 4491
imp 4492 89
imp 2425 4493
imp 4494 89
imp 4495 89
imp 2617 4496
imp 4497 89
= 246 542
imp 4499 89
all 4500
imp 4501 89
+ 1296 1
= 4503 1250
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4328 4508
imp 4509 89
imp 4510 89
imp 3308 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4502 4516
imp 3272 4517
imp 4518 89
imp 2822 4519
imp 4520 89
imp 4521 89
imp 3294 4522
imp 4523 89
= 143 142
imp 4525 89
all 4526
imp 4527 89
imp 2632 4249
imp 4528 4529
imp 4524 4530
imp 4502 4531
= 246 549
imp 4533 89
all 4534
imp 4535 89
imp 3920 1509
imp 2552 1509
imp 3213 3939
all 4539
all 4540
imp 4541 3250
imp 4542 89
imp 4543 89
imp 763 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
= 8 720
imp 4553 89
all 4554
imp 4555 89
+ 3234 1
= 4557 1512
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 4552 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4536 4570
imp 3962 4571
imp 4572 89
imp 4538 4573
imp 4574 89
imp 4575 89
imp 4537 4576
imp 4577 89
= 25 394
imp 4579 89
all 4580
imp 4581 89
imp 4016 4328
imp 4582 4583
imp 4578 4584
imp 4536 4585
all 4586
imp 4023 1233
imp 3208 1233
imp 1180 4041
all 4590
all 4591
imp 4592 1367
imp 4593 89
imp 4594 89
imp 763 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
= 8 810
imp 4604 89
all 4605
imp 4606 89
s 810
+ 4608 1
= 4609 2824
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4616 89
imp 4603 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4445 4622
imp 4064 4623
imp 4624 89
imp 4589 4625
imp 4626 89
imp 4627 89
imp 4588 4628
imp 4629 89
imp 713 3939
all 4631
all 4632
imp 4633 864
imp 4634 89
imp 4635 89
imp 763 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 4556
imp 405 4645
imp 4630 4646
imp 4445 4647
all 4648
all 4649
+ 2823 1
= 4651 51
imp 4652 89
all 4653
imp 4654 89
imp 4655 1233
= 748 2823
imp 4657 89
all 4658
imp 4659 89
v n17
* 5 4661
s 4662
+ 4663 1
= 4664 773
imp 4665 89
all 4666
imp 4667 89
+ 778 4662
= 142 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
imp 355 4676
imp 1180 4677
all 4678
all 4679
imp 4680 1367
imp 4681 89
imp 4682 89
imp 763 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
= 3396 2555
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 3395 4696
imp 4697 89
imp 4698 89
imp 4691 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 389 4704
imp 4660 4705
imp 4706 89
imp 1351 4707
imp 4708 89
imp 4709 89
imp 4656 4710
imp 4711 89
imp 713 4041
all 4713
all 4714
imp 4715 864
imp 4716 89
imp 4717 89
imp 763 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 393
imp 405 4727
imp 4712 4728
imp 389 4729
all 4730
all 4731
all 4732
spec 3483 549 3837
spec 4733 142 4734
spec 4650 17 4735
spec 4587 17 4736
spec 4532 1 4737
= 0 142
imp 4739 89
= 2 394
imp 4741 89
all 4742
imp 4743 89
= 0 1
imp 4745 89
imp 4746 259
imp 112 4747
spec 225 0 3837
spec 4748 142 4749
spec 112 142 3837
mp 4744 4750 4751
refl 0
law 4753
subst 206 0 142 3837 4754
mp 1509 3837 4755
intro 4756
mp 4740 4752 4757
mp 3382 4738 4758
mp 4498 4759 3837
spec 107 17 3837
mp 4476 4760 4761
mp 3050 4762 3837
mp 3395 4472 4763
intro 4764
gen 4765
mp 3894 4105 4766
spec 3892 1 4767
mp 3699 4768 3837
intro 4769
mp 1234 3837 3837
intro 4771
intro 4772
mp 3879 3837 4773
intro 4774
dne 4775
mp 1234 4770 4776
mp 123 3837 4777
intro 4778
= 246 1012
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 1948 4784
imp 4785 89
imp 4786 89
imp 3050 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 1945 4792
imp 2511 4793
imp 4794 89
imp 1469 4795
imp 4796 89
imp 4797 89
imp 3036 4798
imp 4799 89
imp 2550 206
= 246 1100
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 1948 4806
imp 4807 89
imp 4808 89
imp 3913 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 1945 4814
imp 2595 4815
imp 4816 89
imp 3130 4817
imp 4818 89
imp 4819 89
imp 4801 4820
imp 4821 89
imp 4822 206
spec 3508 542 3837
spec 4823 5 4824
imp 206 1233
= 184 1100
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 219 4831
imp 4832 89
imp 4833 89
imp 2632 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 259 4839
imp 2595 4840
imp 4841 89
imp 4826 4842
imp 4843 89
imp 4844 89
imp 2617 4845
imp 4846 89
subst 4847 127 0 3837 3837
mp 4800 4825 4848
refl 5
law 4850
subst 2025 5 0 4849 4851
spec 112 1 3837
subst 219 0 5 4852 4853
mp 123 3837 4854
intro 4855
mp 1387 4779 4856
intro 4857
dne 4858
mp 123 3891 4859
intro 4860
imp 1509 206
imp 3913 4485
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 3382 4867
imp 2595 4868
imp 4869 89
imp 4862 4870
imp 4871 89
imp 4872 89
imp 4801 4873
imp 4874 89
imp 3982 219
all 4876
imp 4877 89
imp 1387 4878
imp 4879 89
imp 4875 4880
imp 4145 4881
imp 4160 4882
imp 4175 4883
imp 3184 4884
= 184 4192
imp 4886 89
all 4887
imp 4888 89
+ 4197 17
= 720 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 3206 206
imp 2523 206
imp 4016 4511
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4502 4904
imp 3272 4905
imp 4906 89
imp 4899 4907
imp 4908 89
imp 4909 89
imp 4898 4910
imp 4911 89
imp 4084 219
all 4913
imp 4914 89
imp 1702 4915
imp 4916 89
imp 4912 4917
imp 4245 4918
imp 4897 4919
imp 4190 4920
imp 4002 4921
all 4922
= 59 1511
imp 4924 89
all 4925
imp 4926 89
= 1 1249
imp 2348 4928
imp 4927 4929
all 4930
imp 4931 89
imp 3962 4932
imp 4933 89
imp 3592 4320
all 4935
all 4936
all 4937
imp 3920 206
= 592 1512
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 393 4944
imp 4945 89
imp 4946 89
imp 4644 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 523 4952
imp 3962 4953
imp 4954 89
imp 3095 4955
imp 4956 89
imp 4957 89
imp 4939 4958
imp 4959 89
imp 4655 1415
imp 1011 4677
all 4962
all 4963
imp 4964 1046
imp 4965 89
imp 4966 89
imp 763 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 2359
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
* 2823 1
= 4981 5
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 1387 4986
imp 4660 4987
imp 4988 89
imp 4980 4989
imp 4990 89
imp 4991 89
imp 2357 4992
imp 4993 89
imp 4994 89
imp 4961 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 219
all 5001
imp 5002 89
imp 1702 5003
imp 5004 89
imp 4960 5005
imp 4938 5006
imp 3780 5007
imp 4269 5008
imp 4934 5009
all 5010
all 5011
= 59 2823
imp 5013 89
all 5014
imp 5015 89
= 1 1511
imp 2348 5017
imp 5016 5018
all 5019
imp 5020 89
imp 4064 5021
imp 5022 89
= 1249 3581
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 3579 5028
imp 5029 89
= 1249 492
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 490 5035
imp 5036 89
= 2554 3600
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 3598 5042
imp 5043 89
= 2554 3615
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 3613 5049
imp 5050 89
imp 5051 3638
imp 5044 5052
imp 3592 5053
all 5054
all 5055
all 5056
imp 4023 206
= 592 2824
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 393 5063
imp 5064 89
imp 5065 89
imp 4726 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 523 5071
imp 4064 5072
imp 5073 89
imp 3095 5074
imp 5075 89
imp 5076 89
imp 5058 5077
imp 5078 89
+ 2554 1
= 5080 51
imp 5081 89
all 5082
imp 5083 89
imp 5084 1415
v n18
* 5 5086
s 5087
+ 5088 1
= 5089 773
imp 5090 89
all 5091
imp 5092 89
+ 778 5087
= 142 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5093 5099
imp 5100 89
imp 355 5101
imp 1011 5102
all 5103
all 5104
imp 5105 1046
imp 5106 89
imp 5107 89
imp 763 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 2359
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
= 748 2554
imp 5122 89
all 5123
imp 5124 89
* 2554 1
= 5126 5
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 1387 5131
imp 5125 5132
imp 5133 89
imp 5121 5134
imp 5135 89
imp 5136 89
imp 2357 5137
imp 5138 89
imp 5139 89
imp 5085 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 219
all 5146
imp 5147 89
imp 1702 5148
imp 5149 89
imp 5079 5150
imp 5057 5151
imp 5037 5152
imp 5030 5153
imp 5023 5154
all 5155
all 5156
all 5157
= 59 2554
imp 5159 89
all 5160
imp 5161 89
= 1 2823
imp 2348 5163
imp 5162 5164
all 5165
imp 5166 89
imp 4660 5167
imp 5168 89
imp 4655 206
imp 713 4677
all 5171
all 5172
imp 5173 864
imp 5174 89
imp 5175 89
imp 763 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
= 592 2555
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 393 5189
imp 5190 89
imp 5191 89
imp 5184 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 523 5197
imp 4660 5198
imp 5199 89
imp 3095 5200
imp 5201 89
imp 5202 89
imp 5170 5203
imp 5204 89
+ 3214 1
= 5206 51
imp 5207 89
all 5208
imp 5209 89
imp 5210 1415
v n19
* 5 5212
s 5213
+ 5214 1
= 5215 773
imp 5216 89
all 5217
imp 5218 89
+ 778 5213
= 142 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 355 5227
imp 1011 5228
all 5229
all 5230
imp 5231 1046
imp 5232 89
imp 5233 89
imp 763 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 2359
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
= 748 3214
imp 5248 89
all 5249
imp 5250 89
* 3214 1
= 5252 5
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 1387 5257
imp 5251 5258
imp 5259 89
imp 5247 5260
imp 5261 89
imp 5262 89
imp 2357 5263
imp 5264 89
imp 5265 89
imp 5211 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 219
all 5272
imp 5273 89
imp 1702 5274
imp 5275 89
imp 5205 5276
imp 3644 5277
imp 499 5278
imp 3588 5279
imp 5169 5280
all 5281
all 5282
all 5283
all 5284
spec 3714 542 3837
spec 5285 394 5286
spec 5158 142 5287
spec 5012 127 5288
spec 4923 17 5289
spec 4885 5 5290
mp 2522 5291 3837
mp 3746 5292 3837
mp 3761 5293 3837
mp 3801 5294 3837
mp 3822 5295 3837
mp 3880 4861 5296
intro 5297
intro 5298
intro 5299
intro 5300
intro 5301
intro 5302
gen 5303
gen 5304
gen 5305
gen 5306
gen 5307
gen 5308
gen 5309
mp 3836 3841 5310
intro 5311
= 7 3748
imp 5313 89
all 5314
imp 5315 89
+ 3753 5
= 542 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5316 5322
imp 5323 89
= 25 142
imp 5325 89
all 5326
imp 5327 89
imp 5328 927
imp 5324 5329
imp 4528 5330
imp 132 931
imp 558 5332
imp 4582 5333
all 5334
* 771 542
s 5336
= 7 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 5
= 549 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
= 128 183
imp 5351 89
all 5352
imp 5353 89
imp 5354 931
imp 5350 5355
imp 541 5356
all 5357
imp 5335 5358
all 5359
= 2 142
imp 5361 89
all 5362
imp 5363 89
= 7 3733
imp 5365 89
all 5366
imp 5367 89
+ 3738 5
= 542 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
= 25 0
imp 5377 89
all 5378
imp 5379 89
imp 5380 927
imp 5376 5381
imp 5364 5382
all 5383
ind 5335
spec 196 0 3837
imp 136 259
imp 523 5387
spec 4455 5 4456
spec 5388 0 5389
mp 255 5390 3837
mp 5380 5391 3837
mp 1945 5386 5392
intro 5393
dne 5394
intro 5395
intro 5396
intro 5397
gen 5398
mp 5384 5385 5399
= 7 3594
imp 5401 89
all 5402
imp 5403 89
+ 3599 5
= 720 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5404 5410
imp 5411 89
imp 5412 89
all 5413
imp 819 89
all 5415
imp 5416 89
= 1249 348
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 337 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
all 5427
spec 365 542 3837
spec 5428 394 5429
spec 5417 5 5430
= 127 183
imp 5432 89
imp 927 1287
imp 1391 5434
= 1554 17
imp 5436 89
all 5437
imp 5438 89
imp 927 1597
imp 5439 5440
all 5441
spec 935 127 3837
spec 5442 1 5443
spec 5435 5 5444
= 128 542
imp 5446 89
all 5447
imp 5448 89
= 143 549
imp 5450 89
all 5451
imp 5452 89
* 591 720
s 5454
= 7 5455
imp 5456 89
all 5457
imp 5458 89
* 1 5455
+ 5460 5
= 810 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5459 5466
imp 5467 89
= 1344 142
imp 5469 89
all 5470
imp 5471 89
imp 5472 1287
imp 5468 5473
imp 5453 5474
spec 5475 1 3837
= 128 313
imp 5477 89
all 5478
imp 5479 89
= 143 591
imp 5481 89
all 5482
imp 5483 89
imp 3425 665
imp 5484 5485
= 1344 17
imp 5487 89
all 5488
imp 5489 89
= 1344 5
imp 5491 89
all 5492
imp 5493 89
imp 123 5494
imp 5490 5495
all 5496
spec 140 17 3837
spec 5497 183 5498
spec 5486 394 5499
spec 117 17 3837
mp 5480 5500 5501
mp 3592 5502 3837
mp 5449 5476 5503
mp 5412 5504 3837
= 592 313
imp 5506 89
all 5507
imp 5508 89
= 3396 6
imp 5510 89
all 5511
imp 5512 89
imp 5513 5494
spec 282 127 3837
spec 5514 17 5515
= 143 313
imp 5517 89
all 5518
imp 5519 89
= 142 1
imp 5521 89
= 3396 5
imp 5523 89
all 5524
imp 5525 89
imp 5522 5526
imp 5494 5527
spec 225 127 3837
spec 5528 183 5529
mp 5520 5530 3837
mp 5433 5531 3837
mp 5509 5516 5532
mp 147 5505 5533
mp 1432 5445 5534
= 318 17
imp 5536 89
all 5537
imp 5538 89
imp 3630 932
all 5540
imp 5541 89
imp 298 5542
imp 5543 89
imp 5544 89
imp 5539 5545
imp 5546 89
* 593 1
= 5548 5
imp 5549 89
all 5550
imp 5551 89
imp 5552 1695
all 5553
imp 5554 89
imp 927 5555
imp 5556 89
imp 5557 89
imp 3630 5558
imp 5559 89
imp 5560 927
* 876 1
= 5562 5
imp 5563 89
all 5564
imp 5565 89
imp 5566 1695
all 5567
imp 5568 89
imp 927 5569
imp 5570 89
imp 5571 89
imp 5552 5572
imp 5573 89
imp 5574 927
all 5575
spec 3718 183 3837
spec 5576 1 5577
spec 5561 5 5578
= 184 3609
imp 5580 89
all 5581
imp 5582 89
+ 3614 17
= 720 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
= 592 549
imp 5592 89
all 5593
imp 5594 89
= 184 5455
imp 5596 89
all 5597
imp 5598 89
+ 5460 17
= 810 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
* 887 720
s 5608
= 7 5609
imp 5610 89
all 5611
imp 5612 89
* 1 5609
+ 5614 5
= 810 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
imp 5622 5560
imp 5607 5623
imp 5595 5624
= 3396 720
imp 5626 89
all 5627
imp 5628 89
* 593 810
s 5630
= 184 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 17
= 1249 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
s 593
* 5645 810
s 5646
= 7 5647
imp 5648 89
all 5649
imp 5650 89
* 1 5647
+ 5652 5
= 1249 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5651 5658
imp 5659 89
imp 5660 5574
imp 5644 5661
imp 5629 5662
all 5663
spec 4244 17 3837
spec 5664 1 5665
spec 5625 5 5666
mp 3592 5667 3837
mp 5412 5668 3837
mp 5591 5669 3837
mp 5547 5579 5670
mp 298 5535 5671
mp 1685 3837 5672
intro 5673
= 1 142
refl 127
law 5676
subst 5675 127 183 3837 5677
imp 5560 3630
imp 5574 5552
all 5680
spec 3722 183 3837
spec 5681 1 5682
spec 5679 5 5683
mp 5547 5684 5670
subst 446 183 127 5678 5685
mp 1685 3837 5686
intro 5687
mp 5433 5674 5688
intro 5689
dne 5690
mp 1685 3837 5691
intro 5692
gen 5693
mp 5414 5431 5694
intro 5695
dne 5696
intro 5697
intro 5698
intro 5699
gen 5700
intro 5701
gen 5702
mp 5360 5400 5703
spec 5335 17 5704
spec 5331 5 5705
mp 4476 5706 4761
mp 499 5707 3837
mp 294 5708 3837
intro 5709
intro 5710
intro 5711
intro 5712
intro 5713
gen 5714
gen 5715
gen 5716
gen 5717
gen 5718
mp 3731 5312 5719
intro 5720
mp 931 3837 3837
intro 5722
intro 5723
mp 1708 3837 5724
intro 5725
dne 5726
intro 5727
gen 5728
gen 5729
gen 5730
mp 3723 5721 5731
intro 5732
mp 1706 3837 3837
intro 5734
intro 5735
mp 1708 3837 5736
intro 5737
dne 5738
mp 927 3837 3837
intro 5740
intro 5741
mp 1705 5739 5742
intro 5743
dne 5744
intro 5745
gen 5746
gen 5747
gen 5748
mp 3719 5733 5749
intro 5750
imp 3856 1418
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 1234 3279
imp 3272 5757
imp 5758 89
imp 5756 5759
imp 5760 89
imp 5761 89
imp 1417 5762
imp 5763 89
imp 5764 89
imp 3842 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 294
all 5771
imp 5772 89
imp 207 5773
imp 5774 89
imp 5324 5775
imp 4528 5776
imp 3953 1418
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 1234 3968
imp 3962 5783
imp 5784 89
imp 5782 5785
imp 5786 89
imp 5787 89
imp 1417 5788
imp 5789 89
imp 5790 89
imp 3921 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 393
all 5797
imp 5798 89
imp 207 5799
imp 5800 89
imp 558 5801
imp 4582 5802
all 5803
imp 5350 5801
imp 541 5805
all 5806
imp 5804 5807
all 5808
imp 5376 5775
imp 5364 5810
all 5811
ind 5804
= 184 4162
imp 5814 89
all 5815
imp 5816 89
+ 4167 17
= 549 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5817 5823
imp 5824 89
= 7 4162
imp 5826 89
all 5827
imp 5828 89
+ 4167 5
= 549 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5829 5835
imp 5836 89
imp 5837 119
imp 5825 5838
= 184 4177
imp 5840 89
all 5841
imp 5842 89
+ 4182 17
= 720 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5843 5849
imp 5850 89
= 7 4177
imp 5852 89
all 5853
imp 5854 89
+ 4182 5
= 720 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5855 5861
imp 5862 89
imp 5863 119
imp 5851 5864
all 5865
= 7 3767
imp 5867 89
all 5868
imp 5869 89
+ 3772 5
= 810 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5870 5876
imp 5877 89
imp 5878 119
imp 3780 5879
all 5880
all 5881
= 1249 647
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 646 5887
imp 5888 89
imp 5889 119
imp 5037 5890
all 5891
all 5892
all 5893
spec 660 394 3837
spec 5894 142 5895
spec 5882 0 5896
spec 5866 1 5897
spec 5839 51 5898
mp 5376 5899 3837
mp 3746 5900 3837
refl 1
law 5902
subst 3823 1 51 5901 5903
= 0 51
= 246 51
imp 5906 89
all 5907
imp 5908 89
imp 259 4746
spec 204 0 3837
spec 5910 51 5911
spec 250 0 3837
mp 5909 5912 5913
refl 51
law 5915
subst 980 51 0 3837 5916
mp 5905 5914 5917
intro 5918
dne 5919
intro 5920
subst 207 51 1 5904 5921
mp 207 3837 5922
imp 3856 1658
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 1664 3279
imp 3272 5929
imp 5930 89
imp 5928 5931
imp 5932 89
imp 5933 89
imp 1656 5934
imp 5935 89
imp 5936 89
imp 3842 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 3953 1658
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 1664 3968
imp 3962 5948
imp 5949 89
imp 5947 5950
imp 5951 89
imp 5952 89
imp 1656 5953
imp 5954 89
imp 5955 89
imp 3921 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 206
spec 1680 549 3837
spec 5962 1 5963
imp 3920 1233
imp 1415 1233
imp 1180 3939
all 5967
all 5968
imp 5969 1367
imp 5970 89
imp 5971 89
imp 763 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
= 64 17
imp 5981 89
imp 5980 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 1702 3968
imp 3962 5988
imp 5989 89
imp 5987 5990
imp 5991 89
imp 5992 89
imp 5966 5993
imp 5994 89
imp 5995 89
imp 5965 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
= 695 4177
imp 6002 89
all 6003
imp 6004 89
+ 4182 127
= 720 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6005 6011
imp 6012 89
imp 5863 2232
imp 6013 6014
= 184 4256
imp 6016 89
all 6017
imp 6018 89
+ 4261 17
= 810 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6019 6025
imp 6026 89
= 7 4256
imp 6028 89
all 6029
imp 6030 89
+ 4261 5
= 810 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6031 6037
imp 6038 89
imp 6039 119
imp 6027 6040
all 6041
= 7 4111
imp 6043 89
all 6044
imp 6045 89
+ 4116 5
= 1249 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
imp 6054 119
imp 4124 6055
all 6056
all 6057
= 1511 647
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 646 6063
imp 6064 89
imp 6065 119
imp 4404 6066
all 6067
all 6068
all 6069
spec 660 542 3837
spec 6070 394 6071
spec 6058 0 6072
spec 6042 5 6073
spec 6015 51 6074
mp 5825 6075 3837
mp 4175 6076 3837
subst 6001 5 51 6077 3837
mp 5942 5964 6078
subst 3823 1 0 6079 5903
spec 112 17 3837
subst 393 0 1 6080 6081
intro 6082
gen 6083
mp 5772 5923 6084
intro 6085
intro 6086
intro 6087
gen 6088
mp 5812 5813 6089
imp 4084 3395
all 6091
imp 6092 89
imp 1702 6093
imp 6094 89
= 183 0
imp 6096 89
= 313 0
imp 6098 89
imp 5560 207
imp 1702 6100
imp 6099 6101
= 591 0
imp 6103 89
imp 5574 207
imp 1702 6105
imp 6104 6106
all 6107
spec 1714 183 3837
spec 6108 1 6109
spec 6102 5 6110
= 0 183
= 246 313
imp 6113 89
all 6114
imp 6115 89
spec 5910 183 5911
spec 250 17 3837
mp 6116 6117 6118
= 1 313
refl 183
law 6121
subst 6120 183 0 3837 6122
mp 6112 6119 6123
intro 6124
mp 6097 6111 6125
imp 4055 1418
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 1234 4070
imp 4064 6132
imp 6133 89
imp 6131 6134
imp 6135 89
imp 6136 89
imp 1417 6137
imp 6138 89
imp 6139 89
imp 4024 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 3395
all 6146
imp 6147 89
imp 207 6148
imp 4975 1418
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 1234 4986
imp 4660 6155
imp 6156 89
imp 6154 6157
imp 6158 89
imp 6159 89
imp 1417 6160
imp 6161 89
imp 6162 89
imp 4961 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 4249
all 6169
imp 6170 89
imp 207 6171
imp 6172 89
imp 5468 6173
imp 5453 6174
spec 6175 1 3837
mp 5449 6176 5503
mp 5412 6177 3837
mp 207 3837 3837
intro 6179
intro 6180
mp 6149 6178 6181
intro 6182
dne 6183
mp 207 6126 6184
mp 5547 6185 5670
mp 1702 3837 6186
imp 5000 89
all 6188
imp 5116 1418
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 1234 5131
imp 5125 6195
imp 6196 89
imp 6194 6197
imp 6198 89
imp 6199 89
imp 1417 6200
imp 6201 89
imp 6202 89
imp 5085 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
spec 1736 810 3837
spec 6211 5 6212
= 25 542
imp 6214 89
all 6215
imp 6216 89
= 876 0
imp 6218 1415
= 64 1296
imp 6220 89
imp 5116 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6218 89
imp 6227 5131
imp 5125 6228
imp 6229 89
imp 6226 6230
imp 6231 89
imp 6232 89
imp 6219 6233
imp 6234 89
imp 6235 89
imp 5085 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 5242 1418
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 1234 5257
imp 5251 6249
imp 6250 89
imp 6248 6251
imp 6252 89
imp 6253 89
imp 1417 6254
imp 6255 89
imp 6256 89
imp 5211 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
spec 1736 1249 3837
spec 6265 591 6266
= 128 549
imp 6268 89
all 6269
imp 6270 89
imp 5084 206
imp 6218 206
= 246 1296
imp 6274 89
all 6275
imp 6276 89
imp 713 5102
all 6278
all 6279
imp 6280 864
imp 6281 89
imp 6282 89
imp 763 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
= 8 3234
imp 6292 89
all 6293
imp 6294 89
s 3234
+ 6296 1
= 6297 3215
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6295 6302
imp 6303 89
imp 6304 89
imp 6291 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6277 6310
imp 5125 6311
imp 6312 89
imp 6273 6313
imp 6314 89
imp 6315 89
imp 6272 6316
imp 6317 89
imp 6318 89
all 6319
imp 5210 206
imp 713 5228
all 6322
all 6323
imp 6324 864
imp 6325 89
imp 6326 89
imp 763 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
= 695 3924
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 294 6340
imp 6341 89
imp 6342 89
imp 6335 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 255 6348
imp 5251 6349
imp 6350 89
imp 1784 6351
imp 6352 89
imp 6353 89
imp 6321 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
spec 1978 1511 3837
spec 6359 593 6360
= 143 720
imp 6362 89
all 6363
imp 6364 89
= 128 720
imp 6366 89
all 6367
imp 6368 89
= 25 720
imp 6370 89
all 6371
imp 6372 89
imp 5210 1509
imp 3213 5228
all 6375
all 6376
imp 6377 3250
imp 6378 89
imp 6379 89
imp 763 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 2586
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 2596 5257
imp 5251 6394
imp 6395 89
imp 6393 6396
imp 6397 89
imp 6398 89
imp 4538 6399
imp 6400 89
imp 6401 89
imp 6374 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 5210 1350
imp 1292 5228
all 6409
all 6410
imp 6411 1312
imp 6412 89
imp 6413 89
imp 763 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 2634
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 2524 5257
imp 5251 6428
imp 6429 89
imp 6427 6430
imp 6431 89
imp 6432 89
imp 2822 6433
imp 6434 89
imp 6435 89
imp 6408 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 5210 1233
= 1296 0
imp 6443 1233
imp 1180 5228
all 6445
all 6446
imp 6447 1367
imp 6448 89
imp 6449 89
imp 763 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
= 64 3234
imp 6459 89
imp 6458 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6443 89
imp 6466 5257
imp 5251 6467
imp 6468 89
imp 6465 6469
imp 6470 89
imp 6471 89
imp 6444 6472
imp 6473 89
imp 6474 89
imp 6442 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
* 1296 1
= 6481 542
imp 6482 89
all 6483
imp 6484 89
= 1283 542
imp 6486 89
all 6487
imp 6488 89
* 3234 1
= 6490 5
imp 6491 89
all 6492
imp 6493 89
imp 1597 2901
imp 6494 6495
all 6496
imp 6497 89
imp 6489 6498
imp 6499 89
imp 6500 89
imp 6485 6501
imp 6502 89
= 59 3214
imp 6504 89
all 6505
imp 6506 89
= 1 2554
imp 2348 6508
imp 6507 6509
all 6510
imp 6511 89
imp 5125 6512
imp 6513 89
= 59 3923
imp 6515 89
all 6516
imp 6517 89
= 1 3214
imp 2348 6519
imp 6518 6520
all 6521
imp 6522 89
imp 5251 6523
imp 6524 89
= 6490 549
imp 6526 89
all 6527
imp 6528 89
= 1554 549
imp 6530 89
all 6531
imp 6532 89
* 4608 1
= 6534 5
imp 6535 89
all 6536
imp 6537 89
imp 2901 2601
imp 6538 6539
all 6540
imp 6541 89
imp 6533 6542
imp 6543 89
imp 6544 89
imp 6529 6545
imp 6546 89
+ 3923 1
= 6548 51
imp 6549 89
all 6550
imp 6551 89
imp 6552 1350
= 3234 0
imp 6554 1350
v n20
* 5 6556
s 6557
+ 6558 1
= 6559 773
imp 6560 89
all 6561
imp 6562 89
+ 778 6557
= 142 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 355 6571
imp 1292 6572
all 6573
all 6574
imp 6575 1312
imp 6576 89
imp 6577 89
imp 763 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
= 64 4608
imp 6587 89
imp 6586 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
= 748 3923
imp 6594 89
all 6595
imp 6596 89
imp 6554 89
* 3923 1
= 6599 5
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6597 6605
imp 6606 89
imp 6593 6607
imp 6608 89
imp 6609 89
imp 6555 6610
imp 6611 89
imp 6612 89
imp 6553 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6552 1509
imp 3213 6572
all 6620
all 6621
imp 6622 3250
imp 6623 89
imp 6624 89
imp 763 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 2586
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 2596 6604
imp 6597 6639
imp 6640 89
imp 6638 6641
imp 6642 89
imp 6643 89
imp 4538 6644
imp 6645 89
imp 6646 89
imp 6619 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6552 2523
imp 3208 2523
= 184 1511
imp 6655 89
all 6656
imp 6657 89
imp 6658 6572
all 6659
all 6660
* 4608 5
s 6662
= 695 6663
imp 6664 89
all 6665
imp 6666 89
* 1 6663
+ 6668 127
= 17 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6667 6674
imp 6675 89
imp 6676 89
imp 6661 6677
imp 6678 89
imp 6679 89
imp 763 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 3263
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 3273 6604
imp 6597 6694
imp 6695 89
imp 6693 6696
imp 6697 89
imp 6698 89
imp 6654 6699
imp 6700 89
imp 6701 89
imp 6653 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 665 5494
imp 136 6708
imp 6707 6709
imp 6652 6710
imp 6618 6711
imp 6547 6712
imp 2524 6713
imp 6466 6714
imp 6525 6715
= 59 4025
imp 6717 89
all 6718
imp 6719 89
= 1 3923
imp 2348 6721
imp 6720 6722
all 6723
imp 6724 89
imp 6597 6725
imp 6726 89
= 6534 720
imp 6728 89
all 6729
imp 6730 89
= 2861 720
imp 6732 89
all 6733
imp 6734 89
s 1249
* 6736 1
= 6737 5
imp 6738 89
all 6739
imp 6740 89
imp 2601 3278
imp 6741 6742
all 6743
imp 6744 89
imp 6735 6745
imp 6746 89
imp 6747 89
imp 6731 6748
imp 6749 89
+ 4025 1
= 6751 51
imp 6752 89
all 6753
imp 6754 89
imp 6755 1509
= 4608 0
imp 6757 1509
v n21
* 5 6759
s 6760
+ 6761 1
= 6762 773
imp 6763 89
all 6764
imp 6765 89
+ 778 6760
= 142 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6766 6772
imp 6773 89
imp 355 6774
imp 3213 6775
all 6776
all 6777
imp 6778 3250
imp 6779 89
imp 6780 89
imp 763 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
= 64 6736
imp 6790 89
imp 6789 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
= 748 4025
imp 6797 89
all 6798
imp 6799 89
imp 6757 89
* 4025 1
= 6802 5
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6800 6808
imp 6809 89
imp 6796 6810
imp 6811 89
imp 6812 89
imp 6758 6813
imp 6814 89
imp 6815 89
imp 6756 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6755 2523
imp 6658 6775
all 6823
all 6824
imp 6825 6677
imp 6826 89
imp 6827 89
imp 763 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 3263
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 3273 6807
imp 6800 6842
imp 6843 89
imp 6841 6844
imp 6845 89
imp 6846 89
imp 6654 6847
imp 6848 89
imp 6849 89
imp 6822 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6755 1233
= 720 0
imp 6857 1233
imp 1180 6775
all 6859
all 6860
imp 6861 1367
imp 6862 89
imp 6863 89
imp 763 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
= 64 810
imp 6873 89
imp 6872 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6857 89
imp 6880 6807
imp 6800 6881
imp 6882 89
imp 6879 6883
imp 6884 89
imp 6885 89
imp 6858 6886
imp 6887 89
imp 6888 89
imp 6856 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 5494 123
imp 665 6895
imp 6894 6896
imp 6855 6897
imp 6821 6898
imp 6750 6899
imp 2596 6900
imp 6598 6901
imp 6727 6902
all 6903
= 59 4661
imp 6905 89
all 6906
imp 6907 89
= 1 4025
imp 2348 6909
imp 6908 6910
all 6911
imp 6912 89
imp 6800 6913
imp 6914 89
= 6737 810
imp 6916 89
all 6917
imp 6918 89
= 2597 810
imp 6920 89
all 6921
imp 6922 89
s 1511
* 6924 1
= 6925 5
imp 6926 89
all 6927
imp 6928 89
imp 3278 3967
imp 6929 6930
all 6931
imp 6932 89
imp 6923 6933
imp 6934 89
imp 6935 89
imp 6919 6936
imp 6937 89
+ 4661 1
= 6939 51
imp 6940 89
all 6941
imp 6942 89
imp 6943 2523
= 6736 0
imp 6945 2523
v n22
* 5 6947
s 6948
+ 6949 1
= 6950 773
imp 6951 89
all 6952
imp 6953 89
+ 778 6948
= 142 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6954 6960
imp 6961 89
imp 355 6962
imp 6658 6963
all 6964
all 6965
imp 6966 6677
imp 6967 89
imp 6968 89
imp 763 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
= 64 6924
imp 6978 89
imp 6977 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
= 748 4661
imp 6985 89
all 6986
imp 6987 89
imp 6945 89
* 4661 1
= 6990 5
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6989 6995
imp 6988 6996
imp 6997 89
imp 6984 6998
imp 6999 89
imp 7000 89
imp 6946 7001
imp 7002 89
imp 7003 89
imp 6944 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 6943 1350
imp 6857 1350
imp 1292 6963
all 7012
all 7013
imp 7014 1312
imp 7015 89
imp 7016 89
imp 763 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 6874
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 6880 6995
imp 6988 7031
imp 7032 89
imp 7030 7033
imp 7034 89
imp 7035 89
imp 7011 7036
imp 7037 89
imp 7038 89
imp 7010 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 6943 1233
= 810 0
imp 7046 1233
imp 1180 6963
all 7048
all 7049
imp 7050 1367
imp 7051 89
imp 7052 89
imp 763 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
= 64 1249
imp 7062 89
imp 7061 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7046 89
imp 7069 6995
imp 6988 7070
imp 7071 89
imp 7068 7072
imp 7073 89
imp 7074 89
imp 7047 7075
imp 7076 89
imp 7077 89
imp 7045 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 5494 3362
imp 7083 7084
imp 7044 7085
imp 7009 7086
imp 6938 7087
imp 3273 7088
imp 6801 7089
imp 6915 7090
all 7091
all 7092
= 59 5086
imp 7094 89
all 7095
imp 7096 89
= 1 4661
imp 2348 7098
imp 7097 7099
all 7100
imp 7101 89
imp 6988 7102
imp 7103 89
= 6925 1249
imp 7105 89
all 7106
imp 7107 89
= 3274 1249
imp 7109 89
all 7110
imp 7111 89
s 2823
* 7113 1
= 7114 5
imp 7115 89
all 7116
imp 7117 89
imp 3967 4069
imp 7118 7119
all 7120
imp 7121 89
imp 7112 7122
imp 7123 89
imp 7124 89
imp 7108 7125
imp 7126 89
+ 5086 1
= 7128 51
imp 7129 89
all 7130
imp 7131 89
imp 7132 1509
= 6924 0
imp 7134 1509
v n23
* 5 7136
s 7137
+ 7138 1
= 7139 773
imp 7140 89
all 7141
imp 7142 89
+ 778 7137
= 142 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7143 7149
imp 7150 89
imp 355 7151
imp 3213 7152
all 7153
all 7154
imp 7155 3250
imp 7156 89
imp 7157 89
imp 763 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
= 64 7113
imp 7167 89
imp 7166 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
= 748 5086
imp 7174 89
all 7175
imp 7176 89
imp 7134 89
* 5086 1
= 7179 5
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7177 7185
imp 7186 89
imp 7173 7187
imp 7188 89
imp 7189 89
imp 7135 7190
imp 7191 89
imp 7192 89
imp 7133 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7132 1350
imp 7046 1350
imp 1292 7152
all 7201
all 7202
imp 7203 1312
imp 7204 89
imp 7205 89
imp 763 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 7063
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7069 7184
imp 7177 7220
imp 7221 89
imp 7219 7222
imp 7223 89
imp 7224 89
imp 7200 7225
imp 7226 89
imp 7227 89
imp 7199 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7132 1233
= 1249 0
imp 7235 1233
imp 1180 7152
all 7237
all 7238
imp 7239 1367
imp 7240 89
imp 7241 89
imp 763 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
= 64 1511
imp 7251 89
imp 7250 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7235 89
imp 7258 7184
imp 7177 7259
imp 7260 89
imp 7257 7261
imp 7262 89
imp 7263 89
imp 7236 7264
imp 7265 89
imp 7266 89
imp 7234 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 3363
imp 7233 7273
imp 7198 7274
imp 7127 7275
imp 6880 7276
imp 6989 7277
imp 7104 7278
all 7279
all 7280
all 7281
= 59 5212
imp 7283 89
all 7284
imp 7285 89
= 1 5086
imp 2348 7287
imp 7286 7288
all 7289
imp 7290 89
imp 7177 7291
imp 7292 89
= 7114 394
imp 7294 89
all 7295
imp 7296 89
= 3963 394
imp 7298 89
all 7299
imp 7300 89
s 2554
* 7302 1
= 7303 5
imp 7304 89
all 7305
imp 7306 89
imp 4069 1597
imp 7307 7308
all 7309
imp 7310 89
imp 7301 7311
imp 7312 89
imp 7313 89
imp 7297 7314
imp 7315 89
+ 5212 1
= 7317 51
imp 7318 89
all 7319
imp 7320 89
imp 7321 1509
= 7113 0
imp 7323 1509
v n24
* 5 7325
s 7326
+ 7327 1
= 7328 773
imp 7329 89
all 7330
imp 7331 89
+ 778 7326
= 142 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 355 7340
imp 3213 7341
all 7342
all 7343
imp 7344 3250
imp 7345 89
imp 7346 89
imp 763 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
= 64 7302
imp 7356 89
imp 7355 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
= 748 5212
imp 7363 89
all 7364
imp 7365 89
imp 7323 89
* 5212 1
= 7368 5
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7367 7373
imp 7366 7374
imp 7375 89
imp 7362 7376
imp 7377 89
imp 7378 89
imp 7324 7379
imp 7380 89
imp 7381 89
imp 7322 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7321 1350
imp 7235 1350
imp 1292 7341
all 7390
all 7391
imp 7392 1312
imp 7393 89
imp 7394 89
imp 763 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 7252
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7258 7373
imp 7366 7409
imp 7410 89
imp 7408 7411
imp 7412 89
imp 7413 89
imp 7389 7414
imp 7415 89
imp 7416 89
imp 7388 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7321 1233
imp 1180 7341
all 7424
all 7425
imp 7426 1367
imp 7427 89
imp 7428 89
imp 763 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 2634
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 2524 7373
imp 7366 7443
imp 7444 89
imp 7442 7445
imp 7446 89
imp 7447 89
imp 2618 7448
imp 7449 89
imp 7450 89
imp 7423 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 3363
imp 7422 7457
imp 7387 7458
imp 7316 7459
imp 7069 7460
imp 7178 7461
imp 7293 7462
all 7463
all 7464
all 7465
all 7466
= 59 6556
imp 7468 89
all 7469
imp 7470 89
= 1 5212
imp 2348 7472
imp 7471 7473
all 7474
imp 7475 89
imp 7366 7476
imp 7477 89
= 7303 394
imp 7479 89
all 7480
imp 7481 89
s 3214
* 7483 1
= 7484 5
imp 7485 89
all 7486
imp 7487 89
imp 7488 3193
all 7489
imp 7490 89
imp 3192 7491
imp 7492 89
imp 7493 89
imp 7482 7494
imp 7495 89
+ 6556 1
= 7497 51
imp 7498 89
all 7499
imp 7500 89
imp 7501 1509
= 7302 0
imp 7503 1509
v n25
* 5 7505
s 7506
+ 7507 1
= 7508 773
imp 7509 89
all 7510
imp 7511 89
+ 778 7506
= 142 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
imp 355 7520
imp 3213 7521
all 7522
all 7523
imp 7524 3250
imp 7525 89
imp 7526 89
imp 763 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
= 64 7483
imp 7536 89
imp 7535 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
= 748 6556
imp 7543 89
all 7544
imp 7545 89
imp 7503 89
* 6556 1
= 7548 5
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7547 7553
imp 7546 7554
imp 7555 89
imp 7542 7556
imp 7557 89
imp 7558 89
imp 7504 7559
imp 7560 89
imp 7561 89
imp 7502 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7501 1350
imp 1292 7521
all 7569
all 7570
imp 7571 1312
imp 7572 89
imp 7573 89
imp 763 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 2586
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 2596 7553
imp 7546 7588
imp 7589 89
imp 7587 7590
imp 7591 89
imp 7592 89
imp 2553 7593
imp 7594 89
imp 7595 89
imp 7568 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7501 1233
imp 1180 7521
all 7603
all 7604
imp 7605 1367
imp 7606 89
imp 7607 89
imp 763 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 2634
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 2524 7553
imp 7546 7622
imp 7623 89
imp 7621 7624
imp 7625 89
imp 7626 89
imp 2618 7627
imp 7628 89
imp 7629 89
imp 7602 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 3363
imp 7601 7636
imp 7567 7637
imp 7496 7638
imp 2524 7639
imp 7367 7640
imp 7478 7641
all 7642
all 7643
all 7644
all 7645
all 7646
= 59 6759
imp 7648 89
all 7649
imp 7650 89
= 1 6556
imp 2348 7652
imp 7651 7653
all 7654
imp 7655 89
imp 7546 7656
imp 7657 89
+ 6759 1
= 7659 51
imp 7660 89
all 7661
imp 7662 89
imp 7663 1509
v n26
* 5 7665
s 7666
+ 7667 1
= 7668 773
imp 7669 89
all 7670
imp 7671 89
+ 778 7666
= 142 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 7672 7678
imp 7679 89
imp 355 7680
imp 3213 7681
all 7682
all 7683
imp 7684 3250
imp 7685 89
imp 7686 89
imp 763 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 3263
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
= 748 6759
imp 7701 89
all 7702
imp 7703 89
* 6759 1
= 7705 5
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 3273 7710
imp 7704 7711
imp 7712 89
imp 7700 7713
imp 7714 89
imp 7715 89
imp 3209 7716
imp 7717 89
imp 7718 89
imp 7664 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7663 1350
imp 1292 7681
all 7726
all 7727
imp 7728 1312
imp 7729 89
imp 7730 89
imp 763 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 2586
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 2596 7710
imp 7704 7745
imp 7746 89
imp 7744 7747
imp 7748 89
imp 7749 89
imp 2553 7750
imp 7751 89
imp 7752 89
imp 7725 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7663 1233
imp 1180 7681
all 7760
all 7761
imp 7762 1367
imp 7763 89
imp 7764 89
imp 763 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 2634
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 2524 7710
imp 7704 7779
imp 7780 89
imp 7778 7781
imp 7782 89
imp 7783 89
imp 2618 7784
imp 7785 89
imp 7786 89
imp 7759 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 3363
imp 7758 7793
imp 7724 7794
imp 3201 7795
imp 2524 7796
imp 2596 7797
imp 7658 7798
all 7799
all 7800
all 7801
all 7802
all 7803
all 7804
spec 3377 2823 3837
spec 7805 876 7806
spec 7647 142 7807
spec 7467 394 7808
spec 7282 5 7809
spec 7093 17 7810
spec 6904 127 7811
spec 6716 549 7812
mp 6514 7813 3837
= 0 876
spec 5910 876 5911
spec 250 542 3837
mp 6277 7816 7817
= 1 1296
refl 876
law 7820
subst 7819 876 0 3837 7821
mp 7815 7818 7822
intro 7823
mp 6227 7814 7824
imp 6552 1415
imp 2552 1415
imp 1011 6572
all 7828
all 7829
imp 7830 1046
imp 7831 89
imp 7832 89
imp 763 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 2586
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 6641
imp 7847 89
imp 7848 89
imp 7827 7849
imp 7850 89
imp 7851 89
imp 7826 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 4607
all 7858
imp 7859 89
imp 1553 7860
* 1296 1511
s 7862
= 3396 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 394
= 2823 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
= 2816 1249
imp 7877 89
all 7878
imp 7879 89
= 2546 1511
imp 7881 89
all 7882
imp 7883 89
* 3234 2823
s 7885
= 7 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 5
= 2554 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
imp 6755 1415
imp 1011 6775
all 7901
all 7902
imp 7903 1046
imp 7904 89
imp 7905 89
imp 763 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 1418
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 1234 6807
imp 6800 7920
imp 7921 89
imp 7919 7922
imp 7923 89
imp 7924 89
imp 1417 7925
imp 7926 89
imp 7927 89
imp 7900 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
= 8 1249
imp 7934 89
all 7935
imp 7936 89
imp 7933 7937
all 7938
imp 7939 89
imp 207 7940
imp 7941 89
imp 7899 7942
imp 7884 7943
spec 7944 142 3837
= 4503 1249
imp 7946 89
all 7947
imp 7948 89
= 2816 1296
imp 7950 89
all 7951
imp 7952 89
= 2546 3234
imp 7954 89
all 7955
imp 7956 89
= 4557 5
imp 7958 89
all 7959
imp 7960 89
= 2546 5
imp 7962 89
all 7963
imp 7964 89
imp 7961 7965
imp 7957 7966
= 3202 17
imp 7968 89
all 7969
imp 7970 89
= 3202 5
imp 7972 89
all 7973
imp 7974 89
imp 123 7975
imp 7971 7976
all 7977
spec 140 542 3837
spec 7978 876 7979
spec 7967 810 7980
spec 117 542 3837
mp 7953 7981 7982
mp 7949 7983 3837
mp 7880 7945 7984
mp 7876 7985 3837
mp 1553 3837 3837
intro 7987
intro 7988
mp 7861 7986 7989
intro 7990
dne 7991
mp 1553 7825 7992
s 1296
* 7994 1511
s 7995
= 4477 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 542
= 2823 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
= 4557 1511
imp 8010 89
all 8011
imp 8012 89
= 4477 7886
imp 8014 89
all 8015
imp 8016 89
+ 7891 542
= 2554 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
* 6296 2823
s 8026
= 7 8027
imp 8028 89
all 8029
imp 8030 89
* 1 8027
+ 8032 5
= 2554 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8031 8038
imp 8039 89
imp 2901 927
imp 6538 8041
all 8042
imp 8043 89
imp 1597 8044
imp 8045 89
imp 8046 89
imp 6494 8047
imp 8048 89
imp 8040 8049
imp 8025 8050
imp 8013 8051
= 4609 2823
imp 8053 89
all 8054
imp 8055 89
* 4608 2554
s 8057
= 184 8058
imp 8059 89
all 8060
imp 8061 89
* 1 8058
+ 8063 17
= 3214 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8062 8069
imp 8070 89
s 4608
* 8072 2554
s 8073
= 7 8074
imp 8075 89
all 8076
imp 8077 89
* 1 8074
+ 8079 5
= 3214 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 8078 8085
imp 8086 89
imp 6741 1695
all 8088
imp 8089 89
imp 927 8090
imp 8091 89
imp 8092 89
imp 6538 8093
imp 8094 89
imp 8087 8095
imp 8071 8096
imp 8056 8097
all 8098
= 695 2554
imp 8100 89
all 8101
imp 8102 89
* 313 3214
s 8104
= 184 8105
imp 8106 89
all 8107
imp 8108 89
* 1 8105
+ 8110 17
= 3923 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8109 8116
imp 8117 89
* 1907 3214
s 8119
= 7 8120
imp 8121 89
all 8122
imp 8123 89
* 1 8120
+ 8125 5
= 3923 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8124 8131
imp 8132 89
imp 8133 3638
imp 8118 8134
imp 8103 8135
all 8136
all 8137
spec 8138 542 3837
spec 8099 142 8139
spec 8052 394 8140
mp 7949 8141 3837
mp 7876 8142 3837
mp 8009 8143 3837
mp 6503 7993 8144
mp 6480 8145 3837
mp 6441 8146 3837
mp 6407 8147 3837
imp 123 665
imp 1329 8149
all 8150
spec 140 5 3837
spec 8151 1 8152
spec 138 549 8153
imp 6443 206
= 246 3234
imp 8156 89
all 8157
imp 8158 89
= 8 4608
imp 8160 89
all 8161
imp 8162 89
+ 8072 1
= 8164 3924
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8163 8169
imp 8170 89
imp 8171 89
imp 6335 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8159 8177
imp 5251 8178
imp 8179 89
imp 8155 8180
imp 8181 89
imp 8182 89
imp 6321 8183
imp 8184 89
imp 8185 136
imp 6618 8186
imp 6757 1233
imp 6872 6791
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 6810
imp 8194 89
imp 8195 89
imp 8188 8196
imp 8197 89
imp 8198 89
imp 6856 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 6552 206
imp 6554 206
= 246 4608
imp 8207 89
all 8208
imp 8209 89
imp 713 6572
all 8211
all 8212
imp 8213 864
imp 8214 89
imp 8215 89
imp 763 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
= 8 6736
imp 8225 89
all 8226
imp 8227 89
s 6736
+ 8229 1
= 8230 4026
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8228 8235
imp 8236 89
imp 8237 89
imp 8224 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8210 8243
imp 6597 8244
imp 8245 89
imp 8206 8246
imp 8247 89
imp 8248 89
imp 8205 8249
imp 8250 89
imp 8251 123
imp 8204 8252
all 8253
imp 7061 2359
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 1387 6995
imp 6988 8260
imp 8261 89
imp 8259 8262
imp 8263 89
imp 8264 89
imp 1351 8265
imp 8266 89
imp 8267 89
imp 7045 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 6755 206
imp 713 6775
all 8275
all 8276
imp 8277 864
imp 8278 89
imp 8279 89
imp 763 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
= 592 4662
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 393 8293
imp 8294 89
imp 8295 89
imp 8288 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 523 8301
imp 6800 8302
imp 8303 89
imp 3095 8304
imp 8305 89
imp 8306 89
imp 8274 8307
imp 8308 89
imp 8309 123
imp 8273 8310
all 8311
all 8312
spec 3463 2823 3837
spec 8313 876 8314
spec 8254 5 8315
spec 8187 1 8316
mp 6480 8317 3837
mp 6318 8318 3837
mp 123 8154 8319
imp 5084 3208
imp 7046 3208
= 246 1249
imp 8323 89
all 8324
imp 8325 89
= 184 2554
imp 8327 89
all 8328
imp 8329 89
imp 8330 5102
all 8331
all 8332
* 6924 5
s 8334
= 695 8335
imp 8336 89
all 8337
imp 8338 89
* 1 8335
+ 8340 127
= 17 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8339 8346
imp 8347 89
imp 8348 89
imp 8333 8349
imp 8350 89
imp 8351 89
imp 763 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
= 8 1511
imp 8361 89
all 8362
imp 8363 89
+ 6924 1
= 8365 3215
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 8364 8370
imp 8371 89
imp 8372 89
imp 8360 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8326 8378
imp 5125 8379
imp 8380 89
imp 8322 8381
imp 8382 89
imp 8383 89
imp 8321 8384
imp 8385 89
imp 6443 1415
imp 5242 8172
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8159 8392
imp 5251 8393
imp 8394 89
imp 8387 8395
imp 8396 89
imp 8397 89
imp 5211 8398
imp 8399 89
imp 7235 206
= 246 1511
imp 8402 89
all 8403
imp 8404 89
= 8 2823
imp 8406 89
all 8407
imp 8408 89
+ 7113 1
= 8410 3924
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 8409 8415
imp 8416 89
imp 8417 89
imp 6335 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8405 8423
imp 5251 8424
imp 8425 89
imp 8401 8426
imp 8427 89
imp 8428 89
imp 6321 8429
imp 8430 89
imp 8431 123
imp 8400 8432
imp 8013 8433
imp 6554 1415
imp 7841 8238
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8210 8440
imp 6597 8441
imp 8442 89
imp 8435 8443
imp 8444 89
imp 8445 89
imp 7826 8446
imp 8447 89
= 1511 0
imp 8449 206
= 246 2823
imp 8451 89
all 8452
imp 8453 89
= 8 2554
imp 8455 89
all 8456
imp 8457 89
+ 7302 1
= 8459 4026
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8458 8464
imp 8465 89
imp 8466 89
imp 8224 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8454 8472
imp 6597 8473
imp 8474 89
imp 8450 8475
imp 8476 89
imp 8477 89
imp 8205 8478
imp 8479 89
imp 8480 123
imp 8448 8481
imp 8056 8482
all 8483
+ 6736 1
= 8485 127
imp 8486 89
all 8487
imp 8488 89
imp 6757 1415
= 246 6736
imp 8491 89
all 8492
imp 8493 89
= 8 6924
imp 8495 89
all 8496
imp 8497 89
s 6924
+ 8499 1
= 8500 4662
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8498 8505
imp 8506 89
imp 8507 89
imp 7914 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8494 8513
imp 6800 8514
imp 8515 89
imp 8490 8516
imp 8517 89
imp 8518 89
imp 7900 8519
imp 8520 89
imp 8521 8310
imp 8489 8522
all 8523
all 8524
imp 6943 1415
imp 1011 6963
all 8527
all 8528
imp 8529 1046
imp 8530 89
imp 8531 89
imp 763 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
= 3396 5087
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 3395 8545
imp 8546 89
imp 8547 89
imp 8540 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 389 8553
imp 6988 8554
imp 8555 89
imp 2357 8556
imp 8557 89
imp 8558 89
imp 8526 8559
imp 8560 89
imp 6943 206
imp 713 6963
all 8563
all 8564
imp 8565 864
imp 8566 89
imp 8567 89
imp 763 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
= 592 5087
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 393 8581
imp 8582 89
imp 8583 89
imp 8576 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 523 8589
imp 6988 8590
imp 8591 89
imp 3095 8592
imp 8593 89
imp 8594 89
imp 8562 8595
imp 8596 89
imp 8597 123
imp 8561 8598
imp 147 8599
all 8600
all 8601
all 8602
spec 3565 2823 3837
spec 8603 876 8604
spec 8525 810 8605
spec 8484 1 8606
spec 8434 549 8607
mp 7949 8608 3837
mp 6318 8609 3837
mp 8386 8610 3837
mp 4556 8320 8611
mp 6373 8148 8612
mp 7859 3837 3837
intro 8614
intro 8615
mp 7861 7986 8616
intro 8617
dne 8618
spec 7858 17 8619
mp 6441 8620 3837
mp 6369 8613 8621
mp 6365 3837 8622
intro 8623
gen 8624
mp 6320 6361 8625
intro 8626
dne 8627
mp 6271 3837 8628
intro 8629
gen 8630
mp 6243 6267 8631
intro 8632
dne 8633
mp 6217 3837 8634
intro 8635
gen 8636
mp 6189 6213 8637
intro 8638
dne 8639
intro 8640
gen 8641
mp 6092 6187 8642
intro 8643
mp 6095 3837 8644
intro 8645
gen 8646
mp 5414 5431 8647
intro 8648
dne 8649
intro 8650
intro 8651
gen 8652
intro 8653
gen 8654
mp 5809 6090 8655
spec 5804 17 8656
spec 5777 5 8657
mp 4476 8658 4761
mp 499 8659 3837
intro 8660
intro 8661
intro 8662
intro 8663
intro 8664
gen 8665
gen 8666
gen 8667
gen 8668
gen 8669
gen 8670
mp 3715 5751 8671
intro 8672
imp 1348 89
imp 1279 89
all 8675
imp 3659 89
all 8677
imp 8678 89
spec 922 142 3837
spec 8679 5 8680
= 3396 845
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 3395 8686
imp 8687 89
imp 8688 89
imp 1586 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 389 8694
imp 1552 8695
imp 8696 89
imp 2357 8697
imp 8698 89
imp 8699 89
imp 1571 8700
imp 8701 89
= 4477 1012
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
imp 4249 8707
imp 8708 89
imp 8709 89
imp 2892 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 3382 8715
imp 2511 8716
imp 8717 89
imp 2425 8718
imp 8719 89
imp 8720 89
imp 2878 8721
imp 8722 89
imp 3395 147
imp 2439 8724
imp 8723 8725
imp 2511 8726
= 4503 1100
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 4328 8732
imp 8733 89
imp 8734 89
imp 2584 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 4502 8740
imp 2595 8741
imp 8742 89
imp 2822 8743
imp 8744 89
imp 8745 89
imp 2551 8746
imp 8747 89
imp 713 2839
all 8749
all 8750
imp 8751 864
imp 8752 89
imp 8753 89
imp 763 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 4249 5328
imp 8762 8763
imp 8748 8764
imp 2595 8765
all 8766
imp 2552 1233
= 4557 1250
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 4556 8773
imp 8774 89
imp 8775 89
imp 3342 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 4536 8781
imp 3272 8782
imp 8783 89
imp 8768 8784
imp 8785 89
imp 8786 89
imp 3328 8787
imp 8788 89
imp 4328 405
imp 3913 8790
imp 8789 8791
imp 3272 8792
all 8793
all 8794
= 3396 1512
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 3395 8800
imp 8801 89
imp 8802 89
imp 5980 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 389 8808
imp 3962 8809
imp 8810 89
imp 1351 8811
imp 8812 89
imp 8813 89
imp 5965 8814
imp 8815 89
imp 4016 3436
imp 8816 8817
imp 3962 8818
all 8819
all 8820
all 8821
spec 3443 394 3837
spec 8822 127 8823
spec 8795 5 8824
spec 8767 17 8825
spec 8727 1 8826
imp 1507 89
= 2816 5
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
= 7 549
imp 8834 89
all 8835
imp 8836 89
imp 8833 8837
spec 589 394 3837
spec 8838 51 8839
mp 8828 8840 3837
mp 1552 8827 8841
mp 8702 8842 3837
mp 1279 8843 3837
= 1503 5
imp 8845 89
all 8846
imp 8847 89
imp 8848 123
imp 6217 8849
spec 140 1 3837
spec 139 142 8851
spec 8850 127 8852
= 4477 845
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 4249 8858
imp 8859 89
imp 8860 89
imp 2439 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 3382 8866
imp 1552 8867
imp 8868 89
imp 2425 8869
imp 8870 89
imp 8871 89
imp 2424 8872
imp 8873 89
= 4503 1012
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 4328 8879
imp 8880 89
imp 8881 89
imp 2853 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 4502 8887
imp 2511 8888
imp 8889 89
imp 2822 8890
imp 8891 89
imp 8892 89
imp 2821 8893
imp 8894 89
imp 2439 4249
imp 4528 8896
imp 8895 8897
imp 4502 8898
imp 2550 1509
imp 3213 2570
all 8901
all 8902
imp 8903 3250
imp 8904 89
imp 8905 89
imp 763 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
= 4557 1100
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 4556 8919
imp 8920 89
imp 8921 89
imp 8914 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 4536 8927
imp 2595 8928
imp 8929 89
imp 4538 8930
imp 8931 89
imp 8932 89
imp 8900 8933
imp 8934 89
imp 8762 4328
imp 4582 8936
imp 8935 8937
imp 4536 8938
all 8939
= 4609 1250
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 4607 8945
imp 8946 89
imp 8947 89
imp 3342 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 4445 8953
imp 3272 8954
imp 8955 89
imp 4589 8956
imp 8957 89
imp 8958 89
imp 3328 8959
imp 8960 89
imp 3913 4556
imp 405 8962
imp 8961 8963
imp 4445 8964
all 8965
all 8966
imp 4016 393
imp 405 8968
imp 8816 8969
imp 389 8970
all 8971
all 8972
all 8973
spec 3483 394 3837
spec 8974 142 8975
spec 8967 17 8976
spec 8940 17 8977
spec 8899 1 8978
mp 3382 8979 4758
mp 8874 8980 3837
mp 4476 8981 4761
mp 1279 8982 3837
mp 3395 8853 8983
mp 5472 8984 3837
mp 393 8844 8985
mp 132 3837 8986
intro 8987
gen 8988
mp 8676 8681 8989
intro 8990
dne 8991
mp 123 3837 8992
intro 8993
imp 3659 8861
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 3382 8999
imp 1552 9000
imp 9001 89
imp 4862 9002
imp 9003 89
imp 9004 89
imp 3645 9005
imp 9006 89
imp 9007 206
imp 1507 9008
imp 2820 206
= 695 1012
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 294 9015
imp 9016 89
imp 9017 89
imp 8762 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 255 9023
imp 2511 9024
imp 9025 89
imp 1784 9026
imp 9027 89
imp 9028 89
imp 9010 9029
imp 9030 89
imp 9031 206
imp 2820 9032
all 9033
spec 3478 142 3837
spec 9034 127 9035
spec 9009 5 9036
mp 1348 9037 3837
mp 3522 9038 3837
subst 2025 5 0 9039 4851
subst 219 0 5 9040 4853
mp 123 3837 9041
intro 9042
mp 8674 8994 9043
intro 9044
dne 9045
mp 123 3837 9046
intro 9047
= 246 937
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 1948 9053
imp 9054 89
imp 9055 89
imp 1279 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 1945 9061
imp 1248 9062
imp 9063 89
imp 1469 9064
imp 9065 89
imp 9066 89
imp 2316 9067
imp 9068 89
= 246 845
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 1948 9074
imp 9075 89
imp 9076 89
imp 3659 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 1945 9082
imp 1552 9083
imp 9084 89
imp 3130 9085
imp 9086 89
imp 9087 89
imp 3645 9088
imp 9089 89
imp 9090 206
spec 3508 142 3837
spec 9091 5 9092
= 184 845
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 219 9098
imp 9099 89
imp 9100 89
imp 2439 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 259 9106
imp 1552 9107
imp 9108 89
imp 4826 9109
imp 9110 89
imp 9111 89
imp 2424 9112
imp 9113 89
subst 9114 127 0 3837 3837
mp 9069 9093 9115
subst 2025 5 0 9116 4851
subst 219 0 5 9117 4853
mp 123 3837 9118
intro 9119
mp 1387 9048 9120
intro 9121
dne 9122
intro 9123
intro 9124
intro 9125
gen 9126
gen 9127
gen 9128
gen 9129
gen 9130
mp 3566 8673 9131
intro 9132
mp 3503 3837 3837
intro 9134
intro 9135
mp 3505 3837 9136
intro 9137
dne 9138
mp 3130 3837 3837
intro 9140
intro 9141
mp 3502 9139 9142
intro 9143
dne 9144
mp 1468 9145 4754
intro 9146
gen 9147
gen 9148
mp 3509 9133 9149
intro 9150
imp 1541 8861
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 3382 9156
imp 1552 9157
imp 9158 89
imp 1510 9159
imp 9160 89
imp 9161 89
imp 1508 9162
imp 9163 89
= 128 142
imp 9165 89
all 9166
imp 9167 89
imp 1279 3395
imp 9168 9169
imp 9164 9170
imp 3382 9171
imp 1552 9172
imp 2820 1509
imp 2523 1509
imp 3213 2839
all 9176
all 9177
imp 9178 3250
imp 9179 89
imp 9180 89
imp 763 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 8882
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 4502 9194
imp 2511 9195
imp 9196 89
imp 9175 9197
imp 9198 89
imp 9199 89
imp 9174 9200
imp 9201 89
imp 3659 4249
imp 4582 9203
imp 9202 9204
imp 4502 9205
imp 2511 9206
all 9207
imp 2632 8922
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 4536 9213
imp 2595 9214
imp 9215 89
imp 8768 9216
imp 9217 89
imp 9218 89
imp 2617 9219
imp 9220 89
imp 405 8936
imp 9221 9222
imp 4536 9223
imp 2595 9224
all 9225
all 9226
= 3396 1250
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 3395 9232
imp 9233 89
imp 9234 89
imp 3342 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 389 9240
imp 3272 9241
imp 9242 89
imp 1351 9243
imp 9244 89
imp 9245 89
imp 3328 9246
imp 9247 89
imp 3913 393
imp 405 9249
imp 9248 9250
imp 389 9251
imp 3272 9252
all 9253
all 9254
all 9255
spec 3473 142 3837
spec 9256 127 9257
spec 9227 17 9258
spec 9208 5 9259
spec 9173 1 9260
imp 8848 89
= 7 542
imp 9263 89
all 9264
imp 9265 89
imp 9262 9266
spec 589 142 3837
spec 9267 51 9268
mp 8674 9269 3837
mp 1248 9261 9270
mp 389 9271 3837
mp 3417 9272 3837
mp 405 9273 3837
mp 1129 9274 3837
mp 393 3837 9275
intro 9276
imp 767 1115
all 9278
all 9279
imp 9280 968
imp 9281 89
imp 9282 89
imp 763 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 767 1265
all 9292
all 9293
imp 9294 968
imp 9295 89
imp 9296 89
imp 763 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 980
spec 982 142 3837
spec 9306 1 9307
imp 541 1265
all 9309
all 9310
* 313 5
s 9312
= 592 9313
imp 9314 89
all 9315
imp 9316 89
* 1 9313
+ 9318 142
= 17 9319
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9317 9324
imp 9325 89
imp 9326 89
imp 9311 9327
imp 9328 89
imp 9329 89
imp 763 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
spec 1980 5 3837
spec 9009 17 9036
mp 1348 9340 3837
mp 3417 9341 3837
subst 136 17 0 9342 3837
mp 5380 9339 9343
subst 9338 5 0 9344 3837
mp 9291 9308 9345
subst 3823 1 51 9346 5903
subst 3395 51 1 9347 3837
mp 393 3837 9348
intro 9349
mp 8674 9277 9350
intro 9351
dne 9352
intro 9353
intro 9354
intro 9355
intro 9356
gen 9357
gen 9358
gen 9359
gen 9360
gen 9361
mp 3484 9151 9362
intro 9363
mp 1783 3837 3837
intro 9365
intro 9366
mp 1819 3837 9367
intro 9368
dne 9369
mp 1466 9370 3837
intro 9371
intro 9372
gen 9373
gen 9374
gen 9375
mp 3479 9364 9376
intro 9377
imp 9007 8999
imp 3382 9379
imp 1552 9380
imp 9031 9023
imp 255 9382
imp 2511 9383
all 9384
spec 1825 142 3837
spec 9385 127 9386
spec 9381 17 9387
mp 1248 9388 3837
mp 389 9389 3837
mp 3417 9390 3837
spec 138 142 8153
imp 1268 1082
imp 9393 89
imp 9394 89
imp 763 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
= 143 394
imp 9404 89
all 9405
imp 9406 89
= 3396 1185
imp 9408 89
all 9409
imp 9410 89
+ 1190 394
= 17 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9411 9417
imp 9418 89
imp 9419 89
imp 2428 9420
imp 9421 89
imp 9422 89
imp 763 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 1541 136
imp 9431 9432
imp 9407 9433
imp 4536 9434
= 1344 542
imp 9436 89
all 9437
imp 9438 89
= 592 1298
imp 9440 89
all 9441
imp 9442 89
+ 1303 142
= 17 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 89
imp 2842 9452
imp 9453 89
imp 9454 89
imp 763 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9189 123
imp 9463 9464
imp 9439 9465
imp 4445 9466
all 9467
= 246 810
imp 9469 89
all 9470
imp 9471 89
= 1503 127
imp 9473 89
all 9474
imp 9475 89
= 592 3236
imp 9477 89
all 9478
imp 9479 89
+ 3241 142
= 17 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9480 9486
imp 9487 89
imp 9488 89
imp 8903 9489
imp 9490 89
imp 9491 89
imp 763 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 2668 123
imp 9500 9501
imp 9476 9502
imp 9472 9503
all 9504
all 9505
imp 3331 1199
imp 9507 89
imp 9508 89
imp 763 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 3856 123
imp 9517 9518
imp 147 9519
imp 8326 9520
all 9521
all 9522
all 9523
spec 3390 394 3837
spec 9524 17 9525
spec 9506 127 9526
spec 9468 5 9527
spec 9435 1 9528
spec 4452 394 4457
mp 4450 9530 4459
mp 1552 9531 3837
mp 4502 9529 9532
mp 9168 9533 3837
mp 9403 9534 3837
mp 1378 9535 3837
mp 123 9392 9536
mp 3395 9537 3837
intro 9538
mp 3400 3837 3837
intro 9540
intro 9541
mp 3402 3837 9542
intro 9543
dne 9544
mp 3400 9539 9545
intro 9546
mp 3395 3837 3837
intro 9548
intro 9549
mp 3402 3837 9550
intro 9551
dne 9552
mp 3395 9547 9553
intro 9554
mp 3403 3837 3837
intro 9556
intro 9557
mp 3405 3837 9558
intro 9559
dne 9560
mp 3403 9555 9561
intro 9562
mp 1378 3837 3837
intro 9564
intro 9565
mp 3405 3837 9566
intro 9567
dne 9568
mp 1378 9563 9569
intro 9570
mp 3406 9571 3837
mp 4582 3837 9572
intro 9573
gen 9574
mp 3408 9391 9575
intro 9576
dne 9577
intro 9578
intro 9579
intro 9580
intro 9581
intro 9582
gen 9583
gen 9584
gen 9585
gen 9586
gen 9587
mp 3474 9378 9588
intro 9589
imp 1378 89
all 9591
spec 8679 17 8680
imp 4249 5472
imp 1541 9594
imp 8895 9595
imp 2511 9596
imp 4328 4582
imp 8762 9598
imp 8935 9599
imp 2595 9600
all 9601
imp 4556 405
imp 3913 9603
imp 8961 9604
imp 3272 9605
all 9606
all 9607
spec 8822 142 8823
spec 9608 17 9609
spec 9602 127 9610
spec 9597 1 9611
mp 1552 9612 8841
mp 8874 9613 3837
mp 1378 9614 3837
spec 1630 1 3837
spec 1629 142 9616
spec 396 5 3837
= 1379 394
imp 9619 89
imp 1541 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 5439 89
imp 1553 9626
imp 1552 9627
imp 9628 89
imp 9625 9629
imp 9630 89
imp 9631 89
imp 1510 9632
imp 9633 89
imp 9634 89
imp 1508 9635
imp 9636 89
= 1058 542
imp 9638 89
imp 9189 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
= 2861 127
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 2524 9649
imp 2511 9650
imp 9651 89
imp 9644 9652
imp 9653 89
imp 9654 89
imp 9175 9655
imp 9656 89
imp 9657 89
imp 9174 9658
imp 9659 89
imp 1541 9619
imp 9660 9661
imp 2550 2523
imp 2552 2523
imp 6658 2570
all 9665
all 9666
imp 9667 6677
imp 9668 89
imp 9669 89
imp 763 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
= 1379 549
imp 9679 89
imp 9678 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
= 2597 17
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 2596 9690
imp 2595 9691
imp 9692 89
imp 9685 9693
imp 9694 89
imp 9695 89
imp 9664 9696
imp 9697 89
imp 9698 89
imp 9663 9699
imp 9700 89
imp 9189 2633
imp 9701 9702
all 9703
= 1379 720
imp 9705 89
imp 3342 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
= 3274 17
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 3273 9716
imp 3272 9717
imp 9718 89
imp 9711 9719
imp 9720 89
imp 9721 89
imp 4589 9722
imp 9723 89
imp 9724 89
imp 3328 9725
imp 9726 89
imp 2668 2585
imp 9727 9728
all 9729
all 9730
imp 5980 1381
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
= 3963 17
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 1387 9741
imp 3962 9742
imp 9743 89
imp 9736 9744
imp 9745 89
imp 9746 89
imp 1351 9747
imp 9748 89
imp 9749 89
imp 5965 9750
imp 9751 89
imp 3856 1280
imp 9752 9753
all 9754
all 9755
all 9756
spec 1409 394 3837
spec 9757 142 9758
spec 9731 127 9759
spec 9704 5 9760
spec 9662 1 9761
mp 9637 9762 3837
mp 1378 9763 3837
mp 2358 9618 9764
intro 9765
mp 398 9617 9766
mp 1553 9767 3837
mp 3395 9615 9768
mp 147 3837 9769
intro 9770
gen 9771
mp 9592 9593 9772
intro 9773
dne 9774
mp 132 3837 9775
intro 9776
imp 1468 1233
imp 1378 1471
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 1481 1288
imp 1248 9784
imp 9785 89
imp 9783 9786
imp 9787 89
imp 9788 89
imp 9778 9789
imp 9790 89
imp 9791 89
imp 1349 9792
imp 9793 89
imp 1468 1350
imp 1541 1471
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 1481 1598
imp 1552 9801
imp 9802 89
imp 9800 9803
imp 9804 89
imp 9805 89
imp 9795 9806
imp 9807 89
imp 9808 89
imp 1508 9809
imp 9810 89
imp 9811 1350
imp 3050 1471
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 1481 2902
imp 2511 9818
imp 9819 89
imp 9817 9820
imp 9821 89
imp 9822 89
imp 1469 9823
imp 9824 89
imp 9825 89
imp 3036 9826
imp 9827 89
imp 9828 1415
all 9829
spec 1496 142 3837
spec 9830 17 9831
spec 9812 1 9832
imp 206 1350
= 1379 5
imp 9835 89
imp 1541 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 207 9626
imp 1552 9842
imp 9843 89
imp 9841 9844
imp 9845 89
imp 9846 89
imp 9834 9847
imp 9848 89
imp 9849 89
imp 1508 9850
imp 9851 89
subst 9852 127 0 3837 3837
mp 9794 9833 9853
refl 17
law 9855
subst 2006 17 0 9854 9856
spec 112 5 3837
subst 294 0 17 9857 9858
mp 132 3837 9859
intro 9860
mp 1387 9777 9861
intro 9862
dne 9863
mp 132 3837 9864
intro 9865
imp 1541 1588
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 1601
imp 9872 89
imp 9873 89
imp 1510 9874
imp 9875 89
imp 9876 89
imp 1508 9877
imp 9878 89
imp 9879 1508
imp 3050 2634
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 3024
imp 9886 89
imp 9887 89
imp 3922 9888
imp 9889 89
imp 9890 89
imp 3036 9891
imp 9892 89
imp 9893 3036
all 9894
imp 2668 1418
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 1234 2602
imp 2595 9901
imp 9902 89
imp 9900 9903
imp 9904 89
imp 9905 89
imp 1417 9906
imp 9907 89
imp 9908 89
imp 2654 9909
imp 9910 89
imp 9911 2654
all 9912
all 9913
spec 1501 142 3837
spec 9914 127 9915
spec 9895 17 9916
spec 9880 1 9917
mp 2403 9918 3837
mp 1348 9919 3837
subst 2006 17 0 9920 9856
subst 294 0 17 9921 9858
mp 132 3837 9922
intro 9923
mp 8674 9866 9924
intro 9925
dne 9926
mp 132 3837 9927
intro 9928
gen 9929
mp 2405 3837 9930
intro 9931
dne 9932
intro 9933
intro 9934
gen 9935
gen 9936
gen 9937
gen 9938
mp 3464 9590 9939
intro 9940
imp 3421 89
imp 3425 89
imp 9943 393
spec 1829 17 3837
spec 9944 5 9945
= 592 142
imp 9947 89
all 9948
imp 9949 89
spec 196 127 3837
= 3396 17
imp 9952 89
all 9953
imp 9954 89
imp 123 5526
imp 9955 9956
= 4477 17
imp 9958 89
all 9959
imp 9960 89
= 4477 5
imp 9962 89
all 9963
imp 9964 89
imp 123 9965
imp 9961 9966
all 9967
spec 140 313 3837
spec 9968 1 9969
spec 9957 127 9970
imp 1279 5526
imp 1719 9972
imp 9164 9973
imp 3382 9974
imp 1552 9975
imp 3659 9965
imp 9955 9977
imp 9202 9978
imp 4502 9979
imp 2511 9980
all 9981
= 4503 5
imp 9983 89
all 9984
imp 9985 89
imp 8762 9986
imp 3421 9987
imp 9221 9988
imp 4536 9989
imp 2595 9990
all 9991
all 9992
imp 3913 3425
imp 3421 9994
imp 9248 9995
imp 389 9996
imp 3272 9997
all 9998
all 9999
all 10000
spec 3434 142 3837
spec 10001 127 10002
spec 9993 17 10003
spec 9982 5 10004
spec 9976 1 10005
mp 1248 10006 3837
spec 4455 1 4456
spec 4454 127 10008
imp 1279 259
imp 3659 259
all 10011
spec 1864 142 3837
spec 4452 142 4457
mp 4450 10014 4459
mp 1248 10015 3837
mp 3382 10013 10016
spec 10012 5 10017
spec 10010 1 10018
mp 1129 10019 3837
mp 259 10009 10020
mp 393 10021 3837
mp 389 10007 10022
mp 3417 10023 3837
mp 3421 10024 3837
mp 1129 10025 3837
mp 3425 9971 10026
mp 393 10027 3837
mp 9950 9951 10028
intro 10029
mp 9942 9946 10030
intro 10031
intro 10032
intro 10033
intro 10034
gen 10035
gen 10036
gen 10037
gen 10038
gen 10039
mp 3444 9941 10040
intro 10041
+ 937 1
= 10043 17
imp 10044 89
all 10045
imp 10046 89
* 17 549
= 4477 10048
imp 10049 89
all 10050
imp 10051 89
+ 10048 1
= 10053 5
imp 10054 89
all 10055
imp 10056 89
imp 10057 9965
imp 10052 10058
= 4503 17
imp 10060 89
all 10061
imp 10062 89
imp 123 9986
imp 10063 10064
all 10065
* 1 394
spec 140 591 3837
spec 10066 10067 10068
spec 10059 5 10069
mp 3400 10070 3837
= 184 3234
imp 10072 89
all 10073
imp 10074 89
imp 10075 1265
all 10076
all 10077
* 127 720
s 10079
+ 10080 1
s 876
* 10082 5
s 10083
= 10081 10084
imp 10085 89
all 10086
imp 10087 89
* 1 10084
+ 10089 10079
= 17 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10088 10095
imp 10096 89
imp 10097 89
imp 10078 10098
imp 10099 89
imp 10100 89
imp 763 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
= 3396 142
imp 10110 89
all 10111
imp 10112 89
= 184 4608
imp 10114 89
all 10115
imp 10116 89
imp 10117 1527
all 10118
all 10119
* 142 810
s 10121
+ 10122 1
* 7994 5
s 10124
= 10123 10125
imp 10126 89
all 10127
imp 10128 89
* 1 10125
+ 10130 10121
= 17 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10129 10136
imp 10137 89
imp 10138 89
imp 10120 10139
imp 10140 89
imp 10141 89
imp 763 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 2439 10057
imp 10150 10151
imp 10113 10152
imp 4536 10153
= 4477 394
imp 10155 89
all 10156
imp 10157 89
= 184 6736
imp 10159 89
all 10160
imp 10161 89
imp 10162 2839
all 10163
all 10164
* 6296 5
s 10166
= 592 10167
imp 10168 89
all 10169
imp 10170 89
* 1 10167
+ 10172 142
= 17 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10171 10178
imp 10179 89
imp 10180 89
imp 10165 10181
imp 10182 89
imp 10183 89
imp 763 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 2853 123
imp 10192 10193
imp 10158 10194
imp 4445 10195
all 10196
= 4503 127
imp 10198 89
all 10199
imp 10200 89
= 184 6924
imp 10202 89
all 10203
imp 10204 89
imp 10205 2570
all 10206
all 10207
* 8072 5
s 10209
= 592 10210
imp 10211 89
all 10212
imp 10213 89
* 1 10210
+ 10215 142
= 17 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10214 10221
imp 10222 89
imp 10223 89
imp 10208 10224
imp 10225 89
imp 10226 89
imp 763 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 9501
imp 10201 10236
imp 9472 10237
all 10238
all 10239
spec 9524 313 9525
spec 10240 17 10241
spec 10197 10067 10242
spec 10154 5 10243
mp 4502 10244 9532
mp 1719 10245 3837
* 127 810
s 10247
+ 10248 1
= 10249 10125
imp 10250 89
all 10251
imp 10252 89
+ 10130 10247
= 17 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10253 10259
imp 10260 89
imp 10261 89
imp 10120 10262
imp 10263 89
imp 10264 89
imp 763 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 1541 10273
imp 880 2839
all 10275
all 10276
* 127 1249
s 10278
+ 10279 1
= 10280 889
imp 10281 89
all 10282
imp 10283 89
+ 894 10278
= 17 10285
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 10284 10290
imp 10291 89
imp 10292 89
imp 10277 10293
imp 10294 89
imp 10295 89
imp 763 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 8762 10304
all 10305
spec 917 394 3837
spec 10306 127 10307
spec 10274 1 10308
mp 1378 10309 3837
mp 10109 10246 10310
mp 9403 10311 3837
mp 10047 10071 10312
intro 10313
mp 3400 10314 9545
intro 10315
mp 3395 10316 9553
intro 10317
mp 3403 10318 9561
intro 10319
mp 1378 10320 9569
intro 10321
mp 3406 10322 3837
mp 9955 3837 10323
intro 10324
gen 10325
mp 3408 9391 10326
intro 10327
dne 10328
intro 10329
intro 10330
intro 10331
intro 10332
intro 10333
gen 10334
gen 10335
gen 10336
gen 10337
gen 10338
mp 3435 10042 10339
intro 10340
imp 207 136
imp 931 10342
spec 1630 5 3837
spec 10343 1 10344
= 3396 1298
imp 10346 89
all 10347
imp 10348 89
+ 1303 394
= 17 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 10349 10355
imp 10356 89
imp 10357 89
imp 1295 10358
imp 10359 89
imp 10360 89
imp 763 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 1378 931
imp 10369 10370
imp 5472 10371
= 1503 394
imp 10373 89
all 10374
imp 10375 89
imp 3213 1527
all 10377
all 10378
imp 10379 9489
imp 10380 89
imp 10381 89
imp 763 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 1541 927
imp 10390 10391
imp 10376 10392
all 10393
= 2816 127
imp 10395 89
all 10396
imp 10397 89
imp 6658 2839
all 10399
all 10400
= 592 6663
imp 10402 89
all 10403
imp 10404 89
+ 6668 142
= 17 10406
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 10405 10411
imp 10412 89
imp 10413 89
imp 10401 10414
imp 10415 89
imp 10416 89
imp 763 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 3050 927
imp 10425 10426
imp 10398 10427
all 10428
all 10429
imp 2621 1199
imp 10431 89
imp 10432 89
imp 763 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 2668 927
imp 10441 10442
imp 147 10443
all 10444
all 10445
all 10446
spec 1231 142 3837
spec 10447 127 10448
spec 10430 17 10449
spec 10394 5 10450
spec 10372 1 10451
mp 147 10452 3837
mp 1210 10453 3837
mp 1224 10454 3837
mp 927 10345 10455
spec 5910 1 5911
imp 1378 259
mp 3382 10013 3837
spec 10012 17 10459
spec 10458 1 10460
mp 1224 10461 3837
mp 259 10457 10462
subst 3823 1 0 3837 5903
mp 4745 10463 10464
intro 10465
mp 207 10456 10466
intro 10467
intro 10468
intro 10469
intro 10470
gen 10471
gen 10472
gen 10473
gen 10474
gen 10475
mp 3391 10341 10476
intro 10477
imp 2515 298
imp 3177 10479
all 10480
imp 10481 89
imp 2536 10482
imp 10483 89
imp 10484 89
imp 2515 10485
imp 10486 89
imp 10487 89
all 10488
imp 3995 2044
all 10490
imp 10491 89
imp 298 10492
imp 10493 89
imp 10494 89
imp 3177 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
spec 2308 542 3837
spec 10500 394 10501
imp 6145 89
all 10503
imp 6168 89
all 10505
imp 10506 89
spec 1736 720 3837
spec 10507 1 10508
* 1249 810
= 10510 0
imp 10511 1415
* 1511 1249
= 64 10513
imp 10514 89
imp 4975 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10511 89
imp 10521 4986
imp 4660 10522
imp 10523 89
imp 10520 10524
imp 10525 89
imp 10526 89
imp 10512 10527
imp 10528 89
imp 10529 89
imp 4961 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
* 720 549
spec 6211 10538 6212
= 2816 542
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
+ 394 142
+ 394 542
= 10545 10546
+ 1 394
+ 1 549
= 10548 10549
= 394 549
imp 10550 10551
+ 1 542
= 10553 13
= 542 5
imp 10554 10555
all 10556
spec 46 142 3837
spec 10557 542 10558
spec 10552 394 10559
+ 542 394
= 10561 1
+ 5 142
+ 17 394
= 10564 1
= 2816 10549
spec 15 542 3837
spec 10566 394 10567
imp 4655 2552
imp 7046 2552
= 184 2823
imp 10571 89
all 10572
imp 10573 89
imp 10574 4677
all 10575
all 10576
* 6736 5
s 10578
= 695 10579
imp 10580 89
all 10581
imp 10582 89
* 1 10579
+ 10584 127
= 17 10585
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 10583 10590
imp 10591 89
imp 10592 89
imp 10577 10593
imp 10594 89
imp 10595 89
imp 763 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 7063
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 7069 4986
imp 4660 10610
imp 10611 89
imp 10609 10612
imp 10613 89
imp 10614 89
imp 10570 10615
imp 10616 89
imp 10617 89
imp 10569 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 4655 3208
imp 7235 3208
imp 8330 4677
all 10626
all 10627
imp 10628 8349
imp 10629 89
imp 10630 89
imp 763 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 7252
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 7258 4986
imp 4660 10645
imp 10646 89
imp 10644 10647
imp 10648 89
imp 10649 89
imp 10625 10650
imp 10651 89
imp 10652 89
imp 10624 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 5084 1233
= 10513 0
imp 10660 1233
imp 1180 5102
all 10662
all 10663
imp 10664 1367
imp 10665 89
imp 10666 89
imp 763 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
* 2823 1511
= 64 10676
imp 10677 89
imp 10675 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10660 89
imp 10684 5131
imp 5125 10685
imp 10686 89
imp 10683 10687
imp 10688 89
imp 10689 89
imp 10661 10690
imp 10691 89
imp 10692 89
imp 10659 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 5084 6857
imp 8449 6857
= 184 3214
imp 10701 89
all 10702
imp 10703 89
imp 10704 5102
all 10705
all 10706
* 7113 5
s 10708
= 695 10709
imp 10710 89
all 10711
imp 10712 89
* 1 10709
+ 10714 127
= 17 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10713 10720
imp 10721 89
imp 10722 89
imp 10707 10723
imp 10724 89
imp 10725 89
imp 763 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
= 64 2823
imp 10735 89
imp 10734 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 8449 89
imp 10742 5131
imp 5125 10743
imp 10744 89
imp 10741 10745
imp 10746 89
imp 10747 89
imp 10700 10748
imp 10749 89
imp 10750 89
imp 10699 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 7235 1415
imp 5116 7252
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 7258 5131
imp 5125 10763
imp 10764 89
imp 10762 10765
imp 10766 89
imp 10767 89
imp 10757 10768
imp 10769 89
imp 10770 89
imp 5085 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
= 5 2816
imp 10776 10777
imp 10756 10778
imp 10698 10779
= 10676 0
imp 10781 1350
* 2554 2823
= 64 10783
imp 10784 89
imp 6422 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10781 89
imp 10791 5257
imp 5251 10792
imp 10793 89
imp 10790 10794
imp 10795 89
imp 10796 89
imp 10782 10797
imp 10798 89
imp 10799 89
imp 6408 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
= 2823 0
imp 10806 1233
= 64 2554
imp 10808 89
imp 6458 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10806 89
imp 10815 5257
imp 5251 10816
imp 10817 89
imp 10814 10818
imp 10819 89
imp 10820 89
imp 10807 10821
imp 10822 89
imp 10823 89
imp 6442 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 8449 1415
imp 5242 10736
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10742 5257
imp 5251 10836
imp 10837 89
imp 10835 10838
imp 10839 89
imp 10840 89
imp 10830 10841
imp 10842 89
imp 10843 89
imp 5211 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 3067
imp 10829 10850
imp 10805 10851
all 10852
= 10783 0
imp 10854 1350
* 3214 2554
= 64 10856
imp 10857 89
imp 6586 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 10854 89
imp 10864 6604
imp 6597 10865
imp 10866 89
imp 10863 10867
imp 10868 89
imp 10869 89
imp 10855 10870
imp 10871 89
imp 10872 89
imp 6553 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 6552 1233
= 2554 0
imp 10880 1233
imp 1180 6572
all 10882
all 10883
imp 10884 1367
imp 10885 89
imp 10886 89
imp 763 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
= 64 3214
imp 10896 89
imp 10895 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10880 89
imp 10903 6604
imp 6597 10904
imp 10905 89
imp 10902 10906
imp 10907 89
imp 10908 89
imp 10881 10909
imp 10910 89
imp 10911 89
imp 10879 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10806 1415
imp 7841 10809
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10815 6604
imp 6597 10924
imp 10925 89
imp 10923 10926
imp 10927 89
imp 10928 89
imp 10918 10929
imp 10930 89
imp 10931 89
imp 7826 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 3067
imp 10917 10938
imp 10878 10939
all 10940
all 10941
imp 6755 1350
* 3214 142
= 10944 0
imp 10945 1350
imp 1292 6775
all 10947
all 10948
imp 10949 1312
imp 10950 89
imp 10951 89
imp 763 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
* 3923 394
= 64 10961
imp 10962 89
imp 10960 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10945 89
imp 10969 6807
imp 6800 10970
imp 10971 89
imp 10968 10972
imp 10973 89
imp 10974 89
imp 10946 10975
imp 10976 89
imp 10977 89
imp 10943 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
= 3214 0
imp 10984 1233
= 64 3923
imp 10986 89
imp 6872 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10984 89
imp 10993 6807
imp 6800 10994
imp 10995 89
imp 10992 10996
imp 10997 89
imp 10998 89
imp 10985 10999
imp 11000 89
imp 11001 89
imp 6856 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 7914 1588
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 1553 6807
imp 6800 11013
imp 11014 89
imp 11012 11015
imp 11016 89
imp 11017 89
imp 1572 11018
imp 11019 89
imp 11020 89
imp 7900 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 3067
imp 11007 11027
imp 10983 11028
all 11029
all 11030
all 11031
imp 207 11032
imp 7258 11033
imp 5169 11034
imp 7025 2997
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 2966 6995
imp 6988 11041
imp 11042 89
imp 11040 11043
imp 11044 89
imp 11045 89
imp 2995 11046
imp 11047 89
imp 11048 89
imp 7010 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 7061 2634
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 2524 6995
imp 6988 11060
imp 11061 89
imp 11059 11062
imp 11063 89
imp 11064 89
imp 2618 11065
imp 11066 89
imp 11067 89
imp 7045 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 8540 1588
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 1553 6995
imp 6988 11079
imp 11080 89
imp 11078 11081
imp 11082 89
imp 11083 89
imp 1572 11084
imp 11085 89
imp 11086 89
imp 8526 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 3067
imp 11073 11093
imp 11054 11094
all 11095
all 11096
all 11097
imp 207 11098
imp 1702 11099
imp 6514 11100
all 11101
spec 3078 1249 3837
spec 11102 810 11103
spec 11035 720 11104
mp 5023 11105 3837
mp 7069 11106 3837
mp 6880 11107 3837
spec 10942 1 11108
spec 10853 542 11109
spec 10780 394 11110
mp 10535 11111 3837
mp 10658 11112 3837
mp 10623 11113 3837
imp 4655 2523
imp 6857 2523
imp 6658 4677
all 11117
all 11118
imp 11119 6677
imp 11120 89
imp 11121 89
imp 763 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 6874
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 6880 4986
imp 4660 11136
imp 11137 89
imp 11135 11138
imp 11139 89
imp 11140 89
imp 11116 11141
imp 11142 89
imp 11143 89
imp 11115 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 4691 2359
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 4989
imp 11155 89
imp 11156 89
imp 1351 11157
imp 11158 89
imp 11159 89
imp 4656 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
= 10079 0
imp 11166 1415
= 64 10121
imp 11168 89
imp 4975 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11166 89
imp 11175 4986
imp 4660 11176
imp 11177 89
imp 11174 11178
imp 11179 89
imp 11180 89
imp 11167 11181
imp 11182 89
imp 11183 89
imp 4961 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
= 10121 0
imp 11190 1233
* 394 1249
= 64 11192
imp 11193 89
imp 10675 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11190 89
imp 11200 5131
imp 5125 11201
imp 11202 89
imp 11199 11203
imp 11204 89
imp 11205 89
imp 11191 11206
imp 11207 89
imp 11208 89
imp 10659 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 5084 1350
imp 1292 5102
all 11216
all 11217
imp 11218 1312
imp 11219 89
imp 11220 89
imp 763 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 1588
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 1553 5131
imp 5125 11235
imp 11236 89
imp 11234 11237
imp 11238 89
imp 11239 89
imp 1510 11240
imp 11241 89
imp 11242 89
imp 11215 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 7046 1415
imp 5116 7063
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 7069 5131
imp 5125 11255
imp 11256 89
imp 11254 11257
imp 11258 89
imp 11259 89
imp 11249 11260
imp 11261 89
imp 11262 89
imp 5085 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
= 5 25
imp 11268 11269
imp 11248 11270
imp 11214 11271
= 11192 0
imp 11273 1350
* 542 1511
= 64 11275
imp 11276 89
imp 6422 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11273 89
imp 11283 5257
imp 5251 11284
imp 11285 89
imp 11282 11286
imp 11287 89
imp 11288 89
imp 11274 11289
imp 11290 89
imp 11291 89
imp 6408 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 6458 2634
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11302 6430
imp 11303 89
imp 11304 89
imp 2618 11305
imp 11306 89
imp 11307 89
imp 6442 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 5242 7252
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 7258 5257
imp 5251 11319
imp 11320 89
imp 11318 11321
imp 11322 89
imp 11323 89
imp 10757 11324
imp 11325 89
imp 11326 89
imp 5211 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 3067
imp 11313 11333
imp 11297 11334
all 11335
= 11275 0
imp 11337 1350
* 549 2823
= 64 11339
imp 11340 89
imp 6586 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11337 89
imp 11347 6604
imp 6597 11348
imp 11349 89
imp 11346 11350
imp 11351 89
imp 11352 89
imp 11338 11353
imp 11354 89
imp 11355 89
imp 6553 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 10895 2586
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 6641
imp 11367 89
imp 11368 89
imp 8768 11369
imp 11370 89
imp 11371 89
imp 10879 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 7841 10736
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 10742 6604
imp 6597 11383
imp 11384 89
imp 11382 11385
imp 11386 89
imp 11387 89
imp 10830 11388
imp 11389 89
imp 11390 89
imp 7826 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 3067
imp 11377 11397
imp 11361 11398
all 11399
all 11400
* 549 142
= 11402 0
imp 11403 1350
* 720 394
= 64 11405
imp 11406 89
imp 10960 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11403 89
imp 11413 6807
imp 6800 11414
imp 11415 89
imp 11412 11416
imp 11417 89
imp 11418 89
imp 11404 11419
imp 11420 89
imp 11421 89
imp 10943 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 6872 3263
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 6844
imp 11433 89
imp 11434 89
imp 4589 11435
imp 11436 89
imp 11437 89
imp 6856 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 11027
imp 11427 11444
all 11445
all 11446
all 11447
imp 207 11448
imp 1387 11449
imp 5169 11450
spec 11102 17 11103
spec 11451 549 11452
mp 5023 11453 3837
mp 1234 11454 3837
mp 3273 11455 3837
spec 11401 1 11456
spec 11336 5 11457
spec 11272 142 11458
imp 10675 5982
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 1702 5131
imp 5125 11465
imp 11466 89
imp 11464 11467
imp 11468 89
imp 11469 89
imp 5966 11470
imp 11471 89
imp 11472 89
imp 10659 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
* 810 720
= 1 10079
= 3963 720
imp 11481 89
all 11482
imp 11483 89
= 3274 720
imp 11485 89
all 11486
imp 11487 89
imp 3967 3278
imp 4069 11489
all 11490
imp 11491 89
imp 11488 11492
imp 11493 89
imp 11494 89
imp 11484 11495
imp 11496 89
= 268 1249
imp 11498 89
all 11499
imp 11500 89
= 268 810
imp 11502 89
all 11503
imp 11504 89
imp 3995 527
imp 4927 11506
all 11507
imp 11508 89
imp 11505 11509
imp 11510 89
imp 11511 89
imp 11501 11512
imp 11513 89
= 1428 1511
imp 11515 89
all 11516
imp 11517 89
= 1428 1249
imp 11519 89
all 11520
imp 11521 89
imp 4927 398
imp 5016 11523
all 11524
imp 11525 89
imp 11522 11526
imp 11527 89
imp 11528 89
imp 11518 11529
imp 11530 89
imp 4069 927
imp 4985 11532
all 11533
imp 11534 89
imp 3967 11535
imp 11536 89
imp 11537 89
imp 4069 11538
imp 11539 89
= 268 10510
imp 11540 11541
imp 11531 11542
= 70 2823
imp 11544 89
all 11545
imp 11546 89
= 70 1511
imp 11548 89
all 11549
imp 11550 89
imp 5016 446
imp 5162 11552
all 11553
imp 11554 89
imp 11551 11555
imp 11556 89
imp 11557 89
imp 11547 11558
imp 11559 89
imp 4985 927
imp 5130 11561
all 11562
imp 11563 89
imp 4069 11564
imp 11565 89
imp 11566 89
imp 4985 11567
imp 11568 89
= 59 10513
imp 11569 11570
imp 11560 11571
all 11572
= 70 2554
imp 11574 89
all 11575
imp 11576 89
imp 6507 2494
all 11578
imp 11579 89
imp 2493 11580
imp 11581 89
imp 11582 89
imp 11577 11583
imp 11584 89
imp 5256 3080
all 11586
imp 11587 89
imp 931 11588
imp 11589 89
imp 11590 89
imp 5130 11591
imp 11592 89
* 2823 17
= 59 11594
imp 11593 11595
imp 11585 11596
all 11597
all 11598
spec 3172 810 3837
spec 11599 720 11600
spec 11573 17 11601
spec 11543 549 11602
mp 11514 11603 3837
mp 11497 11604 3837
refl 10048
law 11606
subst 11480 10048 11479 11605 11607
subst 11478 11479 10048 11608 3837
mp 11189 11459 11609
mp 11165 11610 3837
mp 11149 11611 3837
subst 3823 1 10563 11612 5903
subst 10565 1 10561 11114 11613
subst 10565 10561 10546 10568 11614
= 10561 10548
= 1503 549
imp 11617 89
all 11618
imp 11619 89
imp 4927 527
imp 3995 11621
all 11622
imp 11623 89
imp 11501 11624
imp 11625 89
imp 11626 89
imp 11505 11627
imp 11628 89
imp 5016 398
imp 4927 11630
all 11631
imp 11632 89
imp 11518 11633
imp 11634 89
imp 11635 89
imp 11522 11636
imp 11637 89
imp 8360 7252
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 10765
imp 11644 89
imp 11645 89
imp 10625 11646
imp 11647 89
imp 11648 89
imp 8321 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 5116 1588
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 11237
imp 11660 89
imp 11661 89
imp 1572 11662
imp 11663 89
imp 11664 89
imp 5085 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
= 2816 720
imp 11671 89
all 11672
imp 11673 89
imp 11674 3567
imp 11670 11675
imp 10756 11676
imp 11654 11677
imp 11638 11678
imp 1387 11679
imp 7258 11680
imp 7069 11681
imp 5169 11682
= 1283 1511
imp 11684 89
all 11685
imp 11686 89
= 1283 2823
imp 11688 89
all 11689
imp 11690 89
imp 5162 2416
imp 5016 11692
all 11693
imp 11694 89
imp 11691 11695
imp 11696 89
imp 11697 89
imp 11687 11698
imp 11699 89
imp 5210 6857
imp 10704 5228
all 11702
all 11703
imp 11704 10723
imp 11705 89
imp 11706 89
imp 763 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 11715 10736
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 10838
imp 11721 89
imp 11722 89
imp 10700 11723
imp 11724 89
imp 11725 89
imp 11701 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 5242 2634
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 6430
imp 11737 89
imp 11738 89
imp 3922 11739
imp 11740 89
imp 11741 89
imp 5211 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
= 2546 17
imp 11748 89
all 11749
imp 11750 89
imp 11751 2516
imp 11747 11752
imp 10829 11753
imp 11731 11754
imp 11700 11755
imp 1553 11756
imp 10742 11757
imp 7258 11758
imp 6514 11759
all 11760
= 1554 2823
imp 11762 89
all 11763
imp 11764 89
= 1554 2554
imp 11766 89
all 11767
imp 11768 89
imp 6507 2536
imp 5162 11770
all 11771
imp 11772 89
imp 11769 11773
imp 11774 89
imp 11775 89
imp 11765 11776
imp 11777 89
imp 10806 1350
imp 6586 10809
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 10926
imp 11785 89
imp 11786 89
imp 11779 11787
imp 11788 89
imp 11789 89
imp 6553 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 7857 2688
imp 10917 11796
imp 11795 11797
imp 11778 11798
imp 2524 11799
imp 10815 11800
imp 10742 11801
imp 6525 11802
all 11803
all 11804
= 1428 2554
imp 11806 89
all 11807
imp 11808 89
= 1428 3214
imp 11810 89
all 11811
imp 11812 89
imp 6518 398
imp 6507 11814
all 11815
imp 11816 89
imp 11813 11817
imp 11818 89
imp 11819 89
imp 11809 11820
imp 11821 89
imp 10880 1350
imp 10960 10897
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 10903 6807
imp 6800 11829
imp 11830 89
imp 11828 11831
imp 11832 89
imp 11833 89
imp 11823 11834
imp 11835 89
imp 11836 89
imp 10943 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11026 2688
imp 11007 11843
imp 11842 11844
imp 11822 11845
imp 1387 11846
imp 10903 11847
imp 10815 11848
imp 6727 11849
all 11850
all 11851
all 11852
imp 6518 2537
all 11854
imp 11855 89
imp 2532 11856
imp 11857 89
imp 11858 89
imp 11813 11859
imp 11860 89
imp 10984 1350
imp 7025 10987
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 10993 6995
imp 6988 11868
imp 11869 89
imp 11867 11870
imp 11871 89
imp 11872 89
imp 11862 11873
imp 11874 89
imp 11875 89
imp 7010 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11092 2688
imp 11073 11882
imp 11881 11883
imp 11861 11884
imp 1387 11885
imp 1553 11886
imp 10903 11887
imp 6915 11888
all 11889
all 11890
all 11891
all 11892
imp 7214 2586
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 2596 7184
imp 7177 11899
imp 11900 89
imp 11898 11901
imp 11902 89
imp 11903 89
imp 2553 11904
imp 11905 89
imp 11906 89
imp 7199 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 7250 2634
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 2524 7184
imp 7177 11918
imp 11919 89
imp 11917 11920
imp 11921 89
imp 11922 89
imp 2618 11923
imp 11924 89
imp 11925 89
imp 7234 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 7132 1415
imp 1011 7152
all 11933
all 11934
imp 11935 1046
imp 11936 89
imp 11937 89
imp 763 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 1588
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 1553 7184
imp 7177 11952
imp 11953 89
imp 11951 11954
imp 11955 89
imp 11956 89
imp 1572 11957
imp 11958 89
imp 11959 89
imp 11932 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 2688
imp 11931 11966
imp 11912 11967
imp 2545 11968
imp 1387 11969
imp 1553 11970
imp 2524 11971
imp 7104 11972
all 11973
all 11974
all 11975
all 11976
all 11977
spec 2702 1249 3837
spec 11978 720 11979
spec 11893 810 11980
spec 11853 17 11981
spec 11805 394 11982
spec 11761 542 11983
spec 11683 5 11984
mp 5023 11985 3837
mp 6880 11986 3837
mp 7069 11987 3837
mp 1234 11988 3837
imp 4927 298
imp 5016 11990
all 11991
imp 11992 89
imp 3995 11993
imp 11994 89
imp 11995 89
imp 4927 11996
imp 11997 89
imp 5016 298
imp 4927 11999
all 12000
imp 12001 89
imp 4927 12002
imp 12003 89
imp 12004 89
imp 3995 12005
imp 12006 89
imp 11998 12007
imp 5162 2044
all 12009
imp 12010 89
imp 298 12011
imp 12012 89
imp 12013 89
imp 5016 12014
imp 12015 89
imp 5162 298
imp 446 12017
all 12018
imp 12019 89
imp 5016 12020
imp 12021 89
imp 12022 89
imp 298 12023
imp 12024 89
imp 12016 12025
all 12026
spec 2064 810 3837
spec 12027 720 12028
spec 12008 17 12029
mp 11514 12030 3837
mp 11629 11989 12031
mp 10623 12032 3837
mp 10658 12033 3837
mp 11165 12034 3837
= 4477 549
imp 12036 89
all 12037
imp 12038 89
= 1503 876
imp 12040 89
all 12041
imp 12042 89
imp 9986 8832
imp 7953 12044
imp 123 7965
imp 11751 12046
all 12047
spec 140 394 3837
spec 12048 593 12049
spec 12045 542 12050
spec 117 394 3837
mp 12043 12051 12052
imp 7965 89
= 7 720
imp 12055 89
all 12056
imp 12057 89
imp 12054 12058
spec 589 542 3837
spec 12059 394 12060
mp 10544 12061 3837
mp 12039 12053 12062
mp 11620 12035 12063
subst 2025 5 394 12064 4851
refl 10545
law 12066
subst 11616 394 5 12065 12067
subst 10562 10563 10546 11615 12068
mp 10547 10560 12069
refl 142
law 12071
subst 2417 142 542 12070 12072
subst 3395 542 142 12073 3837
mp 5472 3837 12074
intro 12075
= 1141 10561
= 10548 10553
= 394 542
imp 12078 12079
spec 10557 394 10558
spec 12080 542 12081
+ 549 394
= 12083 1
= 12083 10548
= 2546 549
imp 12086 89
all 12087
imp 12088 89
imp 12089 2516
imp 11670 12090
imp 11654 12091
imp 10756 12092
imp 11531 12093
imp 1387 12094
imp 7069 12095
imp 7258 12096
imp 5169 12097
imp 5016 2416
imp 5162 12099
all 12100
imp 12101 89
imp 11687 12102
imp 12103 89
imp 12104 89
imp 11691 12105
imp 12106 89
imp 5210 7046
imp 10806 7046
= 184 3923
imp 12110 89
all 12111
imp 12112 89
imp 12113 5228
all 12114
all 12115
* 7302 5
s 12117
= 695 12118
imp 12119 89
all 12120
imp 12121 89
* 1 12118
+ 12123 127
= 17 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12122 12129
imp 12130 89
imp 12131 89
imp 12116 12132
imp 12133 89
imp 12134 89
imp 763 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 10809
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 12148 10818
imp 12149 89
imp 12150 89
imp 12109 12151
imp 12152 89
imp 12153 89
imp 12108 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 8449 1233
imp 6458 10736
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 10838
imp 12166 89
imp 12167 89
imp 12160 12168
imp 12169 89
imp 12170 89
imp 6442 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 7971 3178
imp 11747 12177
imp 12176 12178
imp 12159 12179
imp 12107 12180
imp 1553 12181
imp 7258 12182
imp 10742 12183
imp 6514 12184
all 12185
imp 5162 2536
imp 6507 12187
all 12188
imp 12189 89
imp 11765 12190
imp 12191 89
imp 12192 89
imp 11769 12193
imp 12194 89
imp 6586 10897
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 10906
imp 12201 89
imp 12202 89
imp 11823 12203
imp 12204 89
imp 12205 89
imp 6553 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 10895 10809
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 10926
imp 12217 89
imp 12218 89
imp 10807 12219
imp 12220 89
imp 12221 89
imp 10879 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 11796
imp 12211 12228
imp 12195 12229
imp 2524 12230
imp 10742 12231
imp 10815 12232
imp 6525 12233
all 12234
all 12235
imp 6507 398
imp 6518 12237
all 12238
imp 12239 89
imp 11809 12240
imp 12241 89
imp 12242 89
imp 11813 12243
imp 12244 89
imp 10960 10987
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 10996
imp 12251 89
imp 12252 89
imp 11862 12253
imp 12254 89
imp 12255 89
imp 10943 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 6872 10897
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12266 11831
imp 12267 89
imp 12268 89
imp 10881 12269
imp 12270 89
imp 12271 89
imp 6856 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 11843
imp 12261 12278
imp 12245 12279
imp 1387 12280
imp 10815 12281
imp 10903 12282
imp 6727 12283
all 12284
all 12285
all 12286
= 1428 3923
imp 12288 89
all 12289
imp 12290 89
imp 6720 2537
all 12292
imp 12293 89
imp 2532 12294
imp 12295 89
imp 12296 89
imp 12291 12297
imp 12298 89
= 3923 0
imp 12300 1350
= 64 4025
imp 12302 89
imp 7025 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12300 89
imp 12309 6995
imp 6988 12310
imp 12311 89
imp 12308 12312
imp 12313 89
imp 12314 89
imp 12301 12315
imp 12316 89
imp 12317 89
imp 7010 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12323 11883
imp 12299 12324
imp 1387 12325
imp 1553 12326
imp 10993 12327
imp 6915 12328
all 12329
all 12330
all 12331
all 12332
spec 11978 810 11979
spec 12333 720 12334
spec 12287 17 12335
spec 12236 542 12336
spec 12186 394 12337
spec 12098 5 12338
mp 5023 12339 3837
mp 7069 12340 3837
mp 6880 12341 3837
mp 1234 12342 3837
mp 11514 12343 3837
mp 10658 12344 3837
mp 10623 12345 3837
mp 11165 12346 3837
mp 10543 12347 3837
subst 2025 5 542 12348 4851
refl 1141
law 12350
subst 12085 542 5 12349 12351
subst 12084 10563 10561 11614 12352
mp 12077 12082 12353
subst 2417 142 394 12354 12072
subst 3395 394 142 12355 3837
mp 5472 3837 12356
intro 12357
mp 10544 12076 12358
intro 12359
dne 12360
mp 5472 3837 12361
intro 12362
gen 12363
mp 10537 10539 12364
intro 12365
dne 12366
mp 147 3837 12367
intro 12368
gen 12369
mp 10504 10509 12370
intro 12371
dne 12372
intro 12373
= 48 720
imp 12375 89
all 12376
imp 12377 89
spec 1636 549 3837
imp 3177 298
imp 3995 12380
all 12381
imp 12382 89
imp 2515 12383
imp 12384 89
imp 12385 89
imp 3177 12386
imp 12387 89
imp 12388 3177
imp 4927 2044
all 12390
imp 12391 89
imp 298 12392
imp 12393 89
imp 12394 89
imp 3995 12395
imp 12396 89
imp 12397 3995
all 12398
spec 2312 549 3837
spec 12399 542 12400
spec 12389 1 12401
mp 10487 12402 3837
subst 3177 1 0 3837 12403
mp 12378 12379 12404
mp 3208 3837 12405
intro 12406
mp 207 12374 12407
mp 132 3837 12408
intro 12409
gen 12410
mp 10489 10502 12411
intro 12412
dne 12413
intro 12414
= 2958 0
= 0 2958
* 549 542
= 246 12418
imp 12419 89
all 12420
imp 12421 89
spec 5910 2958 5911
* 720 5
= 246 12424
imp 12425 89
all 12426
imp 12427 89
imp 259 12428
imp 4445 12429
spec 266 542 3837
spec 12430 394 12431
= 0 542
imp 12433 89
= 2 549
imp 12435 89
all 12436
imp 12437 89
spec 4748 542 4749
spec 112 542 3837
mp 12438 12439 12440
subst 206 0 542 3837 4754
mp 2552 3837 12442
intro 12443
mp 12434 12441 12444
mp 4536 12432 12445
= 0 394
imp 12447 89
= 2 542
imp 12449 89
all 12450
imp 12451 89
spec 4748 394 4749
spec 112 394 3837
mp 12452 12453 12454
subst 206 0 394 3837 4754
mp 2523 3837 12456
intro 12457
mp 12448 12455 12458
mp 4502 12446 12459
mp 12422 12423 12460
= 1 12418
refl 2958
law 12463
subst 12462 2958 0 3837 12464
mp 12417 12461 12465
intro 12466
= 48 12418
imp 12468 89
all 12469
imp 12470 89
spec 1636 2958 3837
= 59 10538
imp 12473 89
all 12474
imp 12475 89
= 1554 12418
imp 12477 89
all 12478
imp 12479 89
= 2861 12418
imp 12481 89
all 12482
imp 12483 89
= 2597 542
imp 12485 89
all 12486
imp 12487 89
= 2861 542
imp 12489 89
all 12490
imp 12491 89
imp 2601 2901
imp 3278 12493
all 12494
imp 12495 89
imp 12492 12496
imp 12497 89
imp 12498 89
imp 12488 12499
imp 12500 89
imp 12501 3194
imp 3278 931
imp 3967 12503
all 12504
imp 12505 89
imp 9689 12506
imp 12507 89
imp 12508 89
imp 9715 12509
imp 12510 89
imp 2601 927
imp 3278 12512
imp 12511 12513
all 12514
imp 4069 1686
all 12516
imp 12517 89
imp 272 12518
imp 12519 89
imp 12520 89
imp 9740 12521
imp 12522 89
imp 3967 1695
imp 12523 12524
all 12525
all 12526
spec 1700 542 3837
spec 12527 394 12528
spec 12515 142 12529
spec 12502 2958 12530
mp 3201 12531 3837
= 2958 2958
spec 12482 394 3837
mp 12533 12534 12464
intro 12535
mp 12484 12532 12536
* 394 542
= 12538 2958
spec 12478 542 3837
* 1 549
= 2861 12541
spec 66 542 3837
spec 12542 394 12543
subst 12462 2958 12538 12544 12464
mp 12539 12540 12545
intro 12546
mp 12480 12537 12547
subst 12476 142 0 3837 12548
mp 12471 12472 12549
mp 12416 12467 12550
intro 12551
mp 1553 12415 12552
intro 12553
intro 12554
intro 12555
intro 12556
intro 12557
intro 12558
intro 12559
intro 12560
intro 12561
gen 12562
gen 12563
gen 12564
gen 12565
gen 12566
gen 12567
gen 12568
gen 12569
mp 3378 10478 12570
intro 12571
= 3096 2917
imp 12573 89
imp 2186 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 523 12579
imp 12580 89
imp 3095 12581
imp 12582 89
imp 12583 89
all 12584
= 1992 2958
imp 12586 89
imp 453 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 255 12592
imp 12593 89
imp 1784 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
spec 2211 378 3837
spec 12599 5 12600
= 69 2217
= 378 1
= 268 2917
imp 12604 89
all 12605
imp 12606 89
= 1428 2958
imp 12608 89
all 12609
imp 12610 89
imp 1350 206
= 2227 2958
imp 12613 89
imp 2226 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 389 12619
imp 12620 89
imp 12612 12621
imp 12622 89
imp 12623 12604
imp 12611 12624
+ 2092 1
= 12626 17
imp 12627 89
imp 9266 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 3382 12633
imp 12634 89
imp 4862 12635
imp 12636 89
imp 12637 1429
imp 1391 12638
all 12639
spec 3128 17 3837
spec 12640 2217 12641
spec 12625 1 12642
* 542 5
= 1428 12644
imp 12645 89
all 12646
imp 12647 89
imp 2528 12648
= 1283 69
imp 12650 89
all 12651
imp 12652 89
imp 1391 12653
all 12654
spec 279 17 3837
spec 12655 142 12656
spec 12649 127 12657
mp 2721 3837 3837
intro 12659
intro 12660
mp 2733 3837 12661
intro 12662
dne 12663
mp 2721 12658 12664
mp 12607 12643 12665
mp 12583 12666 3837
= 378 268
imp 1287 927
imp 1597 12669
all 12670
imp 12671 89
imp 1432 12672
imp 12673 89
imp 12674 89
imp 1287 12675
imp 12676 89
imp 1287 931
imp 1597 12678
all 12679
imp 12680 89
imp 1685 12681
imp 12682 89
imp 12683 89
imp 1391 12684
imp 12685 89
= 1283 127
imp 12687 89
all 12688
imp 12689 89
imp 1597 1432
imp 2901 12691
all 12692
imp 12693 89
imp 12690 12694
imp 12695 89
imp 12696 89
imp 1558 12697
imp 12698 89
imp 1597 927
imp 2901 12700
all 12701
imp 12702 89
imp 1287 12703
imp 12704 89
imp 12705 89
imp 1597 12706
imp 12707 89
imp 12708 2232
imp 12699 12709
imp 2901 931
imp 2601 12711
all 12712
imp 12713 89
imp 5439 12714
imp 12715 89
imp 12716 89
imp 2865 12717
imp 12718 89
imp 2601 8041
all 12720
imp 12721 89
imp 1597 12722
imp 12723 89
imp 12724 89
imp 2901 12725
imp 12726 89
imp 12727 119
imp 12719 12728
all 12729
imp 3278 1686
all 12731
imp 12732 89
imp 272 12733
imp 12734 89
imp 12735 89
imp 9689 12736
imp 12737 89
imp 3278 3080
all 12739
imp 12740 89
imp 931 12741
imp 12742 89
imp 12743 89
imp 2601 12744
imp 12745 89
imp 12746 119
imp 12738 12747
all 12748
all 12749
spec 3093 142 3837
spec 12750 127 12751
spec 12730 5 12752
spec 12710 1 12753
mp 12686 12754 3837
imp 12623 12708
imp 2545 12756
= 70 549
imp 12758 89
all 12759
imp 12760 89
= 70 542
imp 12762 89
all 12763
imp 12764 89
imp 2536 446
imp 2515 12766
all 12767
imp 12768 89
imp 12765 12769
imp 12770 89
imp 12771 89
imp 12761 12772
imp 12773 89
= 1992 12418
imp 12775 89
imp 453 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 255 12781
imp 12782 89
imp 1784 12783
imp 12784 89
imp 12785 12727
imp 12774 12786
all 12787
= 70 720
imp 12789 89
all 12790
imp 12791 89
imp 3177 2494
all 12793
imp 12794 89
imp 2493 12795
imp 12796 89
imp 12797 89
imp 12792 12798
imp 12799 89
* 720 127
= 1992 12801
imp 12802 89
imp 453 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 255 12808
imp 12809 89
imp 1784 12810
imp 12811 89
imp 12812 12746
imp 12800 12813
all 12814
all 12815
spec 3166 142 3837
spec 12816 127 12817
spec 12788 17 12818
spec 12757 1 12819
mp 2734 12820 3837
mp 12583 12821 3837
mp 12677 12755 12822
refl 69
law 12824
subst 12668 5 1 12823 12825
subst 12603 70 2217 12667 12826
mp 12602 3837 12827
intro 12828
gen 12829
mp 12585 12601 12830
intro 12831
dne 12832
intro 12833
intro 12834
gen 12835
gen 12836
gen 12837
gen 12838
mp 3173 12572 12839
intro 12840
mp 2499 3837 3837
intro 12842
intro 12843
mp 2501 3837 12844
intro 12845
dne 12846
mp 2493 3837 3837
intro 12848
intro 12849
mp 2498 12847 12850
intro 12851
dne 12852
spec 1389 1 3837
= 127 208
imp 12855 89
all 12856
spec 213 17 3837
mp 1234 12858 3837
= 2092 17
* 2092 208
= 12861 235
* 542 17
* 12863 208
* 127 208
= 12864 12865
= 12863 127
imp 12866 12867
* 549 127
* 12869 208
= 12870 236
= 12869 5
imp 12871 12872
all 12873
spec 244 2092 3837
spec 12874 17 12875
spec 12868 1 12876
* 12863 1
= 12878 268
* 12863 142
= 12880 1
* 394 163
* 542 161
= 12883 1
= 2958 1
* 1 142
= 1428 12886
spec 66 127 3837
spec 12887 17 12888
= 1 2217
+ 2217 1
= 12891 2958
imp 12892 89
imp 2226 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 389 12898
imp 12899 89
imp 1351 12900
imp 12901 89
= 1283 12418
imp 12903 89
all 12904
imp 12905 89
= 12626 12418
imp 12907 89
imp 9266 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 3382 12913
imp 12914 89
imp 4862 12915
imp 12916 89
imp 12917 12608
imp 12906 12918
+ 12644 1
= 12920 17
imp 12921 89
imp 8837 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 4502 12927
imp 12928 89
imp 4899 12929
imp 12930 89
imp 12931 1284
imp 5439 12932
all 12933
spec 3128 127 3837
spec 12934 2917 12935
spec 12919 17 12936
= 1283 549
imp 12938 89
all 12939
imp 12940 89
* 549 5
= 1283 12942
imp 12943 89
all 12944
imp 12945 89
imp 12941 12946
= 1554 69
imp 12948 89
all 12949
imp 12950 89
imp 5439 12951
all 12952
spec 279 127 3837
spec 12953 394 12954
spec 12947 142 12955
mp 2528 3837 3837
intro 12957
intro 12958
mp 2544 3837 12959
intro 12960
dne 12961
mp 2528 12956 12962
mp 12611 12937 12963
mp 12902 12964 3837
refl 378
law 12966
subst 12890 378 2917 12965 12967
subst 12885 378 2745 12889 12968
= 12883 1554
refl 12882
law 12971
subst 12970 163 142 3837 12972
subst 12884 2917 2745 12969 12973
* 5 884
= 1 12883
* 394 1758
* 542 2740
= 12978 1
* 5 1138
* 542 142
* 17 12981
= 12982 70
* 1 542
= 1554 12984
spec 66 394 3837
spec 12985 127 12986
refl 12980
law 12988
subst 12983 1138 884 12987 12989
* 768 127
* 17 542
* 12992 1
* 17 1554
= 12993 12994
* 163 1
* 127 59
= 12996 12997
all 12998
spec 86 5 3837
spec 12999 394 13000
spec 12995 127 13001
* 2092 127
= 12880 12886
spec 12985 5 12986
refl 13003
law 13006
subst 13004 2092 768 13005 13007
= 1 12880
* 542 70
= 12878 13010
* 12942 1
* 549 59
= 13012 13013
all 13014
spec 86 394 3837
spec 13015 5 13016
spec 13011 127 13017
subst 13009 13003 12977 13018 13007
subst 12979 13003 12991 13008 13019
subst 12979 12991 12980 13002 13020
subst 12979 12980 12975 12990 13021
spec 12887 5 12888
subst 12970 163 1758 13023 12972
subst 12884 12977 12975 13022 13024
subst 12976 12882 12975 13025 12972
* 12992 142
= 13027 1
subst 13028 12980 12975 12990 13002
subst 12881 12991 12975 13029 13008
subst 12881 12975 12882 13026 13030
subst 12881 12882 2745 12974 13031
subst 12879 127 208 3837 13032
mp 12862 12877 13033
mp 12860 3837 13034
intro 13035
gen 13036
mp 12857 12859 13037
intro 13038
dne 13039
mp 1429 12854 13040
intro 13041
mp 1391 3837 13042
intro 13043
gen 13044
mp 2492 12853 13045
intro 13046
dne 13047
mp 1432 3837 13048
mp 2489 3837 3837
intro 13050
intro 13051
mp 2501 3837 13052
intro 13053
dne 13054
spec 1683 1 3837
= 2124 17
* 2124 208
= 13058 235
* 394 17
* 13060 208
= 13061 12865
= 13060 127
imp 13062 13063
* 542 127
* 13065 208
= 13066 236
= 13065 5
imp 13067 13068
all 13069
spec 244 2124 3837
spec 13070 17 13071
spec 13064 1 13072
* 13060 1
= 13074 268
* 13060 142
= 13076 1
* 163 142
* 161 394
= 13079 1
= 13079 10067
refl 13078
law 13082
subst 13081 163 394 3837 13083
subst 13080 2917 2745 12969 13084
* 127 142
* 5 13086
= 1 13079
* 1758 142
* 2740 1
* 17 1428
= 13090 13091
spec 12999 127 13000
spec 13092 142 13093
subst 13081 163 1758 13023 13083
subst 13080 13089 13087 13094 13095
subst 13088 13078 13087 13096 13083
* 1799 127
* 2735 142
= 13099 1
* 5 2217
* 17 2917
= 13102 70
= 1283 10067
spec 66 142 3837
spec 13104 127 13105
refl 13101
law 13107
subst 13103 2217 13086 13106 13108
* 2735 1
* 17 1283
= 13110 13111
spec 12999 142 13000
spec 13112 127 13113
subst 13100 13101 13087 13109 13114
= 13076 12886
spec 13104 5 13105
* 2124 127
refl 13118
law 13119
subst 13116 2124 1799 13117 13120
subst 13077 13098 13087 13115 13121
subst 13077 13087 13078 13097 13122
subst 13077 13078 2745 13085 13123
subst 13075 127 208 3837 13124
mp 13059 13073 13125
mp 13057 3837 13126
intro 13127
gen 13128
mp 12857 12859 13129
intro 13130
dne 13131
mp 928 13056 13132
intro 13133
mp 1685 3837 13134
intro 13135
gen 13136
mp 2488 13055 13137
intro 13138
dne 13139
mp 931 3837 13140
= 1283 1799
imp 13142 89
all 13143
= 1283 768
imp 13145 89
all 13146
imp 13147 89
= 1283 937
imp 13149 89
all 13150
imp 13151 89
imp 2536 2416
imp 2515 13153
all 13154
imp 13155 89
imp 6489 13156
imp 13157 89
imp 13158 89
imp 12941 13159
imp 13160 89
= 59 10048
imp 13162 89
all 13163
imp 13164 89
= 59 12992
imp 13166 89
all 13167
imp 13168 89
imp 13169 2739
imp 13165 13170
imp 13161 13171
= 1554 720
imp 13173 89
all 13174
imp 13175 89
imp 2515 2536
imp 3177 13177
all 13178
imp 13179 89
imp 6533 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
* 17 720
= 59 13186
imp 13187 89
all 13188
imp 13189 89
imp 13165 13169
imp 13190 13191
imp 13185 13192
all 13193
= 268 720
imp 13195 89
all 13196
imp 13197 89
imp 3177 527
imp 3995 13199
all 13200
imp 13201 89
imp 13198 13202
imp 13203 89
imp 13204 89
imp 11505 13205
imp 13206 89
* 17 810
= 59 13208
imp 13209 89
all 13210
imp 13211 89
imp 13190 2749
imp 13212 13213
imp 13207 13214
all 13215
all 13216
imp 4927 2726
all 13218
imp 13219 89
imp 2725 13220
imp 13221 89
imp 13222 89
imp 11501 13223
imp 13224 89
* 17 1249
= 59 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 2750
imp 13225 13231
all 13232
all 13233
all 13234
spec 2756 394 3837
spec 13235 142 13236
spec 13217 127 13237
spec 13194 1 13238
spec 13172 142 13239
mp 2545 13240 3837
spec 12985 1 12986
= 1 12644
refl 1283
law 13244
subst 13243 1283 5 3837 13245
subst 2232 1283 10067 13242 13246
subst 1597 5 10067 13247 3837
mp 13152 13241 13248
spec 13146 1 3837
spec 13104 1 13105
mp 12887 13250 13251
intro 13252
mp 13148 13249 13253
spec 2148 1 3837
= 394 208
imp 13256 89
all 13257
spec 213 142 3837
mp 1553 13259 3837
= 2124 127
= 13058 12865
* 142 208
= 13061 13263
= 13060 142
imp 13264 13265
spec 13070 127 13071
spec 13266 1 13267
= 13074 1428
* 13060 542
= 13270 1
* 2917 5
* 2958 17
= 13273 1
* 12418 5
* 10538 17
= 13276 1
* 549 12644
* 549 17
* 720 13279
= 13280 1
* 549 2735
* 127 542
* 720 13283
= 13284 1
* 13279 394
* 12801 542
= 13287 12984
refl 13286
law 13289
subst 13288 13279 127 3837 13290
* 394 549
* 17 13292
= 1 13287
= 13287 1
* 10048 394
* 10079 542
= 13297 1
* 549 394
* 17 13299
* 720 542
* 127 13301
= 13302 268
* 1 720
= 2597 13304
spec 66 549 3837
spec 13305 394 13306
refl 13300
law 13308
subst 13303 13299 13292 13307 13309
* 10079 1
* 127 2597
= 13311 13312
* 2124 1
* 142 59
= 13314 13315
all 13316
spec 86 17 3837
spec 13317 549 13318
spec 13313 394 13319
subst 13298 13300 13293 13310 13320
spec 13305 17 13306
subst 13288 13279 10048 13322 13290
subst 13295 13296 13293 13321 13323
subst 13294 13286 13293 13324 13290
* 12801 1
* 720 268
= 13326 13327
* 810 5
* 13329 1
* 810 59
= 13330 13331
all 13332
spec 86 549 3837
spec 13333 17 13334
spec 13328 394 13335
subst 13294 13286 13282 13336 13290
subst 13285 13286 13296 13323 13337
subst 13285 13296 13300 13320 13338
subst 13285 13300 13293 13310 13339
subst 13285 13293 13286 13325 13340
subst 13285 13286 884 13291 13341
= 13280 2597
refl 13278
law 13344
subst 13343 12644 2735 3837 13345
subst 13281 13282 884 13342 13346
* 542 549
* 5 13348
= 1 13280
* 549 937
* 720 10048
= 13352 1
* 5 12418
* 17 10538
= 13355 70
spec 13305 542 13306
refl 13354
law 13358
subst 13356 12418 13348 13357 13359
* 845 542
* 13186 1
* 17 2597
= 13362 13363
spec 12999 549 13000
spec 13364 542 13365
* 12942 542
* 720 17
* 13368 549
= 13369 12541
spec 13305 5 13306
refl 13367
law 13372
subst 13370 12942 845 13371 13373
= 1 13369
* 13368 1
* 720 70
= 13376 13377
spec 13333 5 13334
spec 13378 542 13379
subst 13375 13367 13351 13380 13373
subst 13353 13367 13361 13374 13381
subst 13353 13361 13354 13366 13382
subst 13353 13354 13349 13360 13383
spec 12542 5 12543
subst 13343 12644 937 13385 13345
subst 13281 13351 13349 13384 13386
subst 13350 13278 13349 13387 13345
* 13348 5
* 549 720
* 13390 17
= 13391 1
* 542 845
* 549 13186
= 13394 1
* 937 549
* 10048 1
* 17 2861
= 13397 13398
spec 12999 542 13000
spec 13399 549 13400
* 12644 549
* 13279 720
= 13403 13304
refl 13402
law 13405
subst 13404 12644 937 13385 13406
= 1 13403
* 13279 1
* 549 70
= 13409 13410
* 12424 1
* 720 59
= 13412 13413
all 13414
spec 86 542 3837
spec 13415 5 13416
spec 13411 549 13417
subst 13408 13402 13393 13418 13406
subst 13395 13402 13396 13407 13419
subst 13395 13396 13349 13401 13420
* 542 12942
* 549 13368
= 13423 2861
refl 13422
law 13425
subst 13424 12942 845 13371 13426
* 13390 1
* 549 2597
= 13428 13429
spec 13415 549 13416
spec 13430 5 13431
subst 13392 13422 13393 13427 13432
subst 13392 13393 13349 13421 13433
= 13276 1379
refl 13275
law 13436
subst 13435 12418 13348 13357 13437
subst 13277 13389 13349 13434 13438
subst 13277 13349 13278 13388 13439
subst 13277 13278 884 13347 13440
= 13273 1379
+ 2958 1
= 13443 10538
imp 13444 89
imp 8837 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 4502 13450
imp 13451 89
imp 9175 13452
imp 13453 89
= 1554 10538
imp 13455 89
all 13456
imp 13457 89
= 2861 11479
imp 13459 89
all 13460
imp 13461 89
imp 2552 206
+ 12942 1
= 13464 11479
imp 13465 89
imp 12058 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 4536 13471
imp 13472 89
imp 13463 13473
imp 13474 89
imp 13475 13455
imp 13462 13476
imp 3208 206
= 7 810
imp 13479 89
all 13480
imp 13481 89
+ 12424 1
= 13483 17
imp 13484 89
imp 13482 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 4445 13490
imp 13491 89
imp 13478 13492
imp 13493 89
imp 13494 2898
imp 9689 13495
all 13496
spec 3128 394 3837
spec 13497 12418 13498
spec 13477 142 13499
= 2861 810
imp 13501 89
all 13502
imp 13503 89
= 2861 13329
imp 13505 89
all 13506
imp 13507 89
imp 13504 13508
= 2597 69
imp 13510 89
all 13511
imp 13512 89
imp 9689 13513
all 13514
spec 279 394 3837
spec 13515 549 13516
spec 13509 542 13517
mp 13176 3837 3837
intro 13519
intro 13520
mp 13184 3837 13521
intro 13522
dne 13523
mp 13176 13518 13524
mp 13458 13500 13525
mp 13454 13526 3837
refl 13272
law 13528
subst 13442 2917 12418 13527 13529
subst 13274 13275 884 13441 13530
* 142 394
* 5 13532
= 1 13273
* 13532 5
* 12538 17
= 13536 1
* 142 768
* 394 12992
= 13539 1
* 1799 394
spec 13112 394 13113
* 2124 394
= 13270 12984
refl 13543
law 13545
subst 13544 2124 1799 13117 13546
= 1 13270
* 394 70
= 13074 13549
* 12644 1
* 542 59
= 13551 13552
all 13553
spec 86 142 3837
spec 13554 5 13555
spec 13550 394 13556
subst 13548 13543 13538 13557 13546
subst 13540 13543 13541 13547 13558
subst 13540 13541 13533 13542 13559
* 142 2092
* 394 12863
= 13562 1283
refl 13561
law 13564
subst 13563 2092 768 13005 13565
* 12538 1
* 394 1554
= 13567 13568
spec 13554 394 13555
spec 13569 5 13570
subst 13537 13561 13538 13566 13571
subst 13537 13538 13533 13560 13572
spec 12985 142 12986
subst 13442 2917 13532 13574 13529
subst 13274 13535 13533 13573 13575
subst 13534 13272 13533 13576 13529
subst 13271 13541 13533 13542 13547
subst 13271 13533 13272 13577 13578
subst 13271 13272 884 13531 13579
subst 13269 394 208 3837 13580
mp 13262 13268 13581
mp 13261 3837 13582
intro 13583
gen 13584
mp 13258 13260 13585
intro 13586
dne 13587
mp 269 13255 13588
intro 13589
mp 2150 3837 13590
intro 13591
gen 13592
mp 13144 13254 13593
intro 13594
dne 13595
mp 272 3837 13596
intro 13597
gen 13598
mp 1286 3837 13599
intro 13600
dne 13601
intro 13602
intro 13603
gen 13604
mp 3082 13141 13605
intro 13606
mp 3085 13049 13607
intro 13608
mp 3088 3837 13609
intro 13610
= 3136 2217
imp 13612 89
imp 3134 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 1945 13618
imp 13619 89
imp 3130 13620
imp 13621 89
= 3136 2917
imp 13623 89
imp 3134 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 1945 13629
imp 13630 89
imp 3130 13631
imp 13632 89
imp 13633 206
spec 3149 378 3837
spec 13634 1 13635
+ 1949 1
= 13637 2917
imp 13638 89
imp 409 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 259 13644
imp 13645 89
imp 1866 13646
imp 13647 89
subst 13648 5 0 3837 3837
mp 13622 13636 13649
subst 3823 1 0 13650 5903
= 268 0
imp 13652 89
all 13653
imp 13654 89
imp 1432 1635
imp 1287 13656
all 13657
imp 13658 89
imp 13655 13659
imp 13660 89
= 1428 0
imp 13662 89
all 13663
imp 13664 89
spec 102 127 3837
mp 13665 3837 13666
spec 102 17 3837
mp 13655 3837 13668
imp 2528 12691
all 5435
spec 935 17 3837
spec 13671 142 13672
spec 13670 1 13673
mp 2721 13674 12664
mp 1287 13675 3837
subst 298 17 0 3837 13676
intro 13677
intro 13678
gen 13679
mp 13658 13669 13680
intro 13681
mp 13661 13667 13682
intro 13683
subst 12677 0 1 13651 13684
mp 3088 3837 13685
intro 13686
mp 1702 13611 13687
intro 13688
dne 13689
intro 13690
intro 13691
gen 13692
gen 13693
gen 13694
gen 13695
mp 3167 12841 13696
intro 13697
mp 3146 3837 9142
intro 13699
dne 13700
mp 1468 13701 4754
intro 13702
gen 13703
gen 13704
mp 3150 13698 13705
intro 13706
= 163 17
= 161 1
= 161 1428
= 2227 127
imp 13711 89
imp 2226 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 389 13717
imp 13718 89
imp 12612 13719
imp 13720 89
= 162 127
imp 13722 89
imp 2226 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 389 13728
imp 13729 89
imp 2357 13730
imp 13731 89
+ 1138 1
= 13733 142
imp 13734 89
imp 9266 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 3382 13740
imp 13741 89
imp 2425 13742
imp 13743 89
= 12626 142
imp 13745 89
imp 9266 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 3382 13751
imp 13752 89
imp 4862 13753
imp 13754 89
imp 13755 2232
imp 13744 13756
+ 12863 1
= 13758 394
imp 13759 89
imp 8837 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 4502 13765
imp 13766 89
imp 3922 13767
imp 13768 89
= 12920 394
imp 13770 89
imp 8837 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 4502 13776
imp 13777 89
imp 4899 13778
imp 13779 89
imp 13780 119
imp 13769 13781
all 13782
= 2187 542
imp 13784 89
imp 2186 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 523 13790
imp 13791 89
imp 1417 13792
imp 13793 89
= 3096 542
imp 13795 89
imp 2186 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 523 13801
imp 13802 89
imp 3095 13803
imp 13804 89
imp 13805 119
imp 13794 13806
all 13807
all 13808
spec 3112 17 3837
spec 13809 127 13810
spec 13783 5 13811
spec 13757 1 13812
mp 13732 13813 3837
+ 268 0
= 13815 17
imp 13816 89
imp 389 13817
imp 13818 89
+ 13060 1
= 13820 142
imp 13821 89
imp 9266 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 3382 13827
imp 13828 89
imp 1572 13829
imp 13830 89
imp 13714 13831
imp 13748 13769
all 13833
= 1992 394
imp 13835 89
imp 453 13836
imp 13837 89
imp 13838 13794
all 13839
all 13840
spec 2202 17 3837
spec 13841 127 13842
spec 13834 1 13843
spec 13832 0 13844
= 0 127
imp 13846 89
spec 4748 127 4749
spec 112 127 3837
mp 5364 13848 13849
subst 206 0 127 3837 4754
mp 1350 3837 13851
intro 13852
mp 13847 13850 13853
mp 389 3837 13854
+ 2124 0
= 13856 1
= 1 2124
spec 12887 1 12888
refl 268
law 13860
subst 13858 268 1058 13859 13861
+ 1058 0
add0 1058
law 13864
+ 1 0
= 13856 13866
refl 13815
law 13868
subst 13867 268 1058 13859 13869
subst 13857 13863 1058 13865 13870
subst 13857 1058 268 13862 13871
subst 13857 268 17 3837 13872
mp 13816 13855 13873
intro 13874
mp 13819 13845 13875
mp 13721 13814 13876
refl 163
law 13878
subst 13710 5 1 13877 13879
subst 13709 268 17 3837 13880
mp 13708 3837 13881
intro 13882
* 0 17
= 13884 1
= 3135 1
= 3135 64
subst 5675 127 0 3837 5677
refl 48
law 13889
subst 13887 0 127 13888 13890
subst 13886 268 17 3837 13891
= 1 3135
spec 49 1 3837
subst 13893 48 0 13894 13890
spec 49 5 3837
subst 13885 0 48 13895 13896
subst 13885 48 17 13892 13897
= 161 1379
subst 13899 127 0 3837 13879
subst 13709 3135 17 13898 13900
mp 13708 3837 13901
intro 13902
mp 1387 13883 13903
intro 13904
dne 13905
mp 13708 3837 13906
intro 13907
gen 13908
mp 271 3837 13909
intro 13910
dne 13911
intro 13912
intro 13913
gen 13914
gen 13915
gen 13916
mp 3129 13707 13917
intro 13918
mp 2195 3837 3837
intro 13920
intro 13921
mp 2197 3837 13922
intro 13923
dne 13924
= 0 17
imp 13926 89
= 2 127
imp 13928 89
all 13929
imp 13930 89
spec 4748 17 4749
mp 13931 13932 6081
subst 206 0 17 3837 4754
mp 1233 3837 13934
intro 13935
mp 13927 13933 13936
mp 523 13925 13937
= 162 394
imp 13939 89
imp 2226 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 389 13945
imp 13946 89
imp 2357 13947
mp 13946 3837 3837
intro 13949
intro 13950
mp 13948 3837 13951
intro 13952
dne 13953
mp 389 13954 13854
= 127 17
imp 13956 202
+ 2217 5
= 13958 394
imp 13959 89
imp 541 13960
imp 13961 89
+ 2917 17
= 13963 542
imp 13964 89
imp 3592 13965
imp 13966 89
= 13733 542
imp 13968 89
imp 9266 13969
imp 13970 89
= 142 127
imp 13972 2233
imp 13973 89
imp 13971 13974
imp 13967 13975
+ 2958 127
= 13977 549
imp 13978 89
imp 5595 13979
imp 13980 89
= 12920 549
imp 13982 89
imp 8837 13983
imp 13984 89
= 394 5
= 127 1
imp 13987 89
imp 13986 13988
imp 13989 89
imp 13985 13990
imp 13981 13991
all 13992
+ 12418 17
= 13994 720
imp 13995 89
imp 4109 13996
imp 13997 89
= 13464 720
imp 13999 89
imp 12058 14000
imp 14001 89
imp 10555 2233
imp 14003 89
imp 14002 14004
imp 13998 14005
all 14006
all 14007
+ 12801 17
= 14009 810
imp 14010 89
imp 4209 14011
imp 14012 89
= 13483 810
imp 14014 89
imp 13482 14015
imp 14016 89
imp 14017 2235
imp 14013 14018
all 14019
all 14020
all 14021
= 2218 1249
imp 14023 89
imp 2216 14024
imp 14025 89
= 2227 1249
imp 14027 89
imp 2226 14028
imp 14029 89
imp 14030 2235
imp 14026 14031
all 14032
all 14033
all 14034
all 14035
spec 2242 394 3837
spec 14036 142 14037
spec 14022 127 14038
spec 14008 5 14039
spec 13993 17 14040
spec 13976 1 14041
mp 13962 14042 3837
mp 13942 14043 3837
mp 13956 3837 3837
intro 14045
intro 14046
mp 13957 14044 14047
intro 14048
dne 14049
intro 14050
mp 13939 3837 3837
intro 14052
intro 14053
mp 13941 3837 14054
intro 14055
dne 14056
mp 13939 14051 14057
intro 14058
mp 2226 3837 3837
intro 14060
intro 14061
mp 13941 3837 14062
intro 14063
dne 14064
mp 2226 14059 14065
intro 14066
mp 13942 14067 3837
mp 13956 3837 14068
intro 14069
gen 14070
mp 13944 13955 14071
intro 14072
dne 14073
intro 14074
mp 2188 3837 3837
intro 14076
intro 14077
mp 2190 3837 14078
intro 14079
dne 14080
mp 2188 14075 14081
intro 14082
mp 2186 3837 3837
intro 14084
intro 14085
mp 2190 3837 14086
intro 14087
dne 14088
mp 2186 14083 14089
intro 14090
mp 2191 14091 3837
mp 37 3837 14092
intro 14093
gen 14094
mp 2193 13938 14095
intro 14096
dne 14097
mp 119 3837 14098
intro 14099
mp 3095 3837 3837
intro 14101
intro 14102
mp 3106 3837 14103
intro 14104
dne 14105
mp 1233 14106 3837
subst 3823 1 0 14107 5903
mp 1417 3837 3837
intro 14109
intro 14110
mp 2197 3837 14111
intro 14112
dne 14113
mp 1233 14114 3837
subst 2232 0 1 14108 14115
mp 119 3837 14116
intro 14117
mp 1234 14100 14118
intro 14119
dne 14120
intro 14121
intro 14122
gen 14123
gen 14124
gen 14125
gen 14126
mp 3113 13919 14127
intro 14128
imp 446 2232
imp 931 14130
spec 1640 5 3837
spec 14131 1 14132
mp 1691 3837 3837
intro 14134
intro 14135
mp 1693 3837 14136
intro 14137
dne 14138
mp 1688 3837 3837
intro 14140
intro 14141
mp 1690 14139 14142
intro 14143
dne 14144
spec 1687 1 14145
mp 1432 3837 3837
intro 14147
intro 14148
mp 3087 3837 14149
intro 14150
dne 14151
mp 1432 14146 14152
mp 3085 3837 3837
intro 14154
intro 14155
mp 3087 3837 14156
intro 14157
dne 14158
mp 3084 14159 5724
intro 14160
dne 14161
mp 931 14153 14162
mp 927 14133 14163
mp 3082 3837 3837
intro 14165
intro 14166
mp 3084 14159 14167
intro 14168
dne 14169
spec 3081 5 14170
mp 1685 3837 3837
intro 14172
intro 14173
mp 1693 3837 14174
intro 14175
dne 14176
mp 1685 14171 14177
mp 272 3837 3837
intro 14179
intro 14180
mp 1690 14139 14181
intro 14182
dne 14183
mp 272 14178 14184
mp 298 14164 14185
intro 14186
intro 14187
gen 14188
gen 14189
gen 14190
gen 14191
mp 3094 14129 14192
intro 14193
= 127 18
= 142 2914
imp 3206 2523
= 12418 0
imp 14198 2523
imp 6658 3230
all 14200
all 14201
imp 14202 6677
imp 14203 89
imp 14204 89
imp 763 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
= 64 10538
imp 14214 89
imp 14213 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 14198 89
imp 14221 3279
imp 3272 14222
imp 14223 89
imp 14220 14224
imp 14225 89
imp 14226 89
imp 14199 14227
imp 14228 89
imp 14229 89
imp 14197 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
= 10538 0
imp 14236 1415
= 64 11479
imp 14238 89
imp 3953 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14236 89
imp 14245 3968
imp 3962 14246
imp 14247 89
imp 14244 14248
imp 14249 89
imp 14250 89
imp 14237 14251
imp 14252 89
imp 14253 89
imp 3921 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
+ 142 127
= 1 14260
imp 14259 14261
imp 2550 2915
imp 12416 2915
imp 2924 2570
all 14265
all 14266
imp 14267 2945
imp 14268 89
imp 14269 89
imp 763 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
= 2957 12418
imp 14279 89
imp 14278 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 12416 89
imp 13513 89
imp 14286 14287
imp 2595 14288
imp 14289 89
imp 14285 14290
imp 14291 89
imp 14292 89
imp 14264 14293
imp 14294 89
imp 14295 89
imp 14263 14296
imp 14297 89
= 14260 0
imp 3206 14299
imp 14198 14299
+ 1249 810
= 184 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 3230
all 14307
all 14308
+ 720 549
s 14310
* 14311 5
s 14312
= 695 14313
imp 14314 89
all 14315
imp 14316 89
* 1 14313
+ 14318 127
= 17 14319
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 14317 14324
imp 14325 89
imp 14326 89
imp 14309 14327
imp 14328 89
imp 14329 89
imp 763 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14338 14215
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 14224
imp 14344 89
imp 14345 89
imp 14301 14346
imp 14347 89
imp 14348 89
imp 14300 14349
imp 14350 89
= 11479 0
imp 14352 1415
= 64 10510
imp 14354 89
imp 4055 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 14352 89
imp 14361 4070
imp 4064 14362
imp 14363 89
imp 14360 14364
imp 14365 89
imp 14366 89
imp 14353 14367
imp 14368 89
imp 14369 89
imp 4024 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
= 1 10545
imp 14375 14376
all 14377
imp 14351 14378
imp 10535 2025
all 14380
imp 14256 14381
all 14382
imp 11670 2025
all 14384
imp 6142 14385
all 14386
all 14387
spec 2712 549 3837
spec 14388 2958 14389
spec 14383 2914 14390
spec 14379 59 14391
imp 2584 9680
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 9693
imp 14398 89
imp 14399 89
imp 2553 14400
imp 14401 89
imp 14402 89
imp 2551 14403
imp 14404 89
= 1058 720
imp 14406 89
imp 3261 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
= 3274 127
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 3273 14417
imp 3272 14418
imp 14419 89
imp 14412 14420
imp 14421 89
imp 14422 89
imp 3209 14423
imp 14424 89
imp 14425 89
imp 3207 14426
imp 14427 89
* 1 163
= 14429 10538
imp 14430 89
imp 14338 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
= 3274 163
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 14221 14441
imp 3272 14442
imp 14443 89
imp 14436 14444
imp 14445 89
imp 14446 89
imp 14301 14447
imp 14448 89
imp 14449 89
imp 14300 14450
imp 14451 89
imp 3324 14452
imp 14428 14453
imp 2596 14454
imp 3273 14455
imp 4002 14456
imp 3920 2523
imp 6658 3939
all 14459
all 14460
imp 14461 6677
imp 14462 89
imp 14463 89
imp 763 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
= 1379 810
imp 14473 89
imp 14472 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 6880 9741
imp 3962 14480
imp 14481 89
imp 14479 14482
imp 14483 89
imp 14484 89
imp 11116 14485
imp 14486 89
imp 14487 89
imp 14458 14488
imp 14489 89
imp 4552 3263
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 3273 3968
imp 3962 14496
imp 14497 89
imp 14495 14498
imp 14499 89
imp 14500 89
imp 3209 14501
imp 14502 89
imp 14503 89
imp 4537 14504
imp 14505 89
= 10545 0
imp 3920 14507
imp 14236 14507
+ 1511 1249
= 184 14510
imp 14511 89
all 14512
imp 14513 89
imp 14514 3939
all 14515
all 14516
s 2920
* 14518 5
s 14519
= 695 14520
imp 14521 89
all 14522
imp 14523 89
* 1 14520
+ 14525 127
= 17 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14524 14531
imp 14532 89
imp 14533 89
imp 14517 14534
imp 14535 89
imp 14536 89
imp 763 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
= 2957 11479
imp 14546 89
imp 14545 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
= 3963 69
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14245 14557
imp 3962 14558
imp 14559 89
imp 14552 14560
imp 14561 89
imp 14562 89
imp 14509 14563
imp 14564 89
imp 14565 89
imp 14508 14566
imp 14567 89
imp 14506 14568
imp 14490 14569
imp 3273 14570
imp 6880 14571
imp 4934 14572
all 14573
imp 4023 2552
imp 10574 4041
all 14576
all 14577
imp 14578 10593
imp 14579 89
imp 14580 89
imp 763 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
= 1379 1249
imp 14590 89
imp 14589 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
= 4065 17
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 7069 14601
imp 4064 14602
imp 14603 89
imp 14596 14604
imp 14605 89
imp 14606 89
imp 10570 14607
imp 14608 89
imp 14609 89
imp 14575 14610
imp 14611 89
imp 4603 6874
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 6880 4070
imp 4064 14618
imp 14619 89
imp 14617 14620
imp 14621 89
imp 14622 89
imp 6858 14623
imp 14624 89
imp 14625 89
imp 4588 14626
imp 14627 89
+ 542 17
= 14629 0
imp 4023 14630
imp 14352 14630
+ 2823 720
= 184 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 4041
all 14638
all 14639
+ 1249 542
s 14641
* 14642 5
s 14643
= 695 14644
imp 14645 89
all 14646
imp 14647 89
* 1 14644
+ 14649 127
= 17 14650
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 14648 14655
imp 14656 89
imp 14657 89
imp 14640 14658
imp 14659 89
imp 14660 89
imp 763 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
= 2957 10510
imp 14670 89
imp 14669 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
= 4065 69
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
imp 14361 14681
imp 4064 14682
imp 14683 89
imp 14676 14684
imp 14685 89
imp 14686 89
imp 14632 14687
imp 14688 89
imp 14689 89
imp 14631 14690
imp 14691 89
imp 14628 14692
imp 14612 14693
imp 6880 14694
imp 7069 14695
imp 5023 14696
all 14697
all 14698
imp 4655 1350
imp 1292 4677
all 14701
all 14702
imp 14703 1312
imp 14704 89
imp 14705 89
imp 763 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
= 1379 1511
imp 14715 89
imp 14714 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
= 4981 17
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 7258 14726
imp 4660 14727
imp 14728 89
imp 14721 14729
imp 14730 89
imp 14731 89
imp 7389 14732
imp 14733 89
imp 14734 89
imp 14700 14735
imp 14736 89
imp 4691 7063
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14742 10612
imp 14743 89
imp 14744 89
imp 7047 14745
imp 14746 89
imp 14747 89
imp 4656 14748
imp 14749 89
imp 4655 2915
imp 10511 2915
imp 2924 4677
all 14753
all 14754
imp 14755 2945
imp 14756 89
imp 14757 89
imp 763 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
= 2957 10513
imp 14767 89
imp 14766 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
= 4981 69
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 10521 14778
imp 4660 14779
imp 14780 89
imp 14773 14781
imp 14782 89
imp 14783 89
imp 14752 14784
imp 14785 89
imp 14786 89
imp 14751 14787
imp 14788 89
imp 14750 14789
imp 14737 14790
imp 7069 14791
imp 7258 14792
imp 5169 14793
all 14794
all 14795
all 14796
imp 8449 1350
= 1379 2823
imp 14799 89
imp 11229 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
= 5126 17
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
imp 10742 14810
imp 5125 14811
imp 14812 89
imp 14805 14813
imp 14814 89
imp 14815 89
imp 14798 14816
imp 14817 89
imp 14818 89
imp 11215 14819
imp 14820 89
imp 10675 1588
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 11237
imp 14827 89
imp 14828 89
imp 2425 14829
imp 14830 89
imp 14831 89
imp 10659 14832
imp 14833 89
imp 5084 2915
* 1511 142
= 14836 0
imp 14837 2915
imp 2924 5102
all 14839
all 14840
imp 14841 2945
imp 14842 89
imp 14843 89
imp 763 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
* 2823 394
= 2957 14853
imp 14854 89
imp 14852 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14837 89
= 5126 69
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 14861 14866
imp 5125 14867
imp 14868 89
imp 14860 14869
imp 14870 89
imp 14871 89
imp 14838 14872
imp 14873 89
imp 14874 89
imp 14835 14875
imp 14876 89
imp 14834 14877
imp 14821 14878
imp 1553 14879
imp 10742 14880
imp 6514 14881
all 14882
all 14883
all 14884
all 14885
imp 6422 2855
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
= 5252 17
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
imp 2524 14896
imp 5251 14897
imp 14898 89
imp 14891 14899
imp 14900 89
imp 14901 89
imp 2822 14902
imp 14903 89
imp 14904 89
imp 6408 14905
imp 14906 89
imp 6458 1588
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
imp 1553 5257
imp 5251 14913
imp 14914 89
imp 14912 14915
imp 14916 89
imp 14917 89
imp 2425 14918
imp 14919 89
imp 14920 89
imp 6442 14921
imp 14922 89
imp 5210 2915
imp 2924 5228
all 14925
all 14926
imp 14927 2945
imp 14928 89
imp 14929 89
imp 763 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14938 2960
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
= 5252 69
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 2966 14948
imp 5251 14949
imp 14950 89
imp 14943 14951
imp 14952 89
imp 14953 89
imp 2919 14954
imp 14955 89
imp 14956 89
imp 14924 14957
imp 14958 89
imp 14923 14959
imp 14907 14960
imp 1553 14961
imp 2524 14962
imp 6525 14963
all 14964
all 14965
all 14966
all 14967
all 14968
spec 2993 549 3837
spec 14969 542 14970
spec 14886 394 14971
spec 14797 127 14972
spec 14699 17 14973
spec 14574 5 14974
spec 14457 1 14975
mp 3184 14976 3837
mp 2596 14977 3837
mp 2524 14978 3837
mp 14405 14979 3837
mp 2650 14980 3837
mp 14298 14392 14981
spec 14262 142 14982
mp 14235 14983 3837
mp 14196 3837 14984
intro 14985
gen 14986
mp 2652 3837 14987
intro 14988
dne 14989
mp 14195 3837 14990
intro 14991
gen 14992
mp 3034 3837 14993
intro 14994
dne 14995
intro 14996
intro 14997
intro 14998
gen 14999
gen 15000
gen 15001
intro 15002
intro 15003
intro 15004
gen 15005
gen 15006
gen 15007
mp 3079 14194 15008
intro 15009
imp 2550 14299
imp 12416 14299
imp 14306 2570
all 15013
all 15014
imp 15015 14327
imp 15016 89
imp 15017 89
imp 763 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
* 1 378
= 15027 12418
imp 15028 89
imp 15026 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
= 2597 378
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 14286 15039
imp 2595 15040
imp 15041 89
imp 15034 15042
imp 15043 89
imp 15044 89
imp 15012 15045
imp 15046 89
imp 15047 89
imp 15011 15048
imp 15049 89
imp 2584 2855
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 2524 9690
imp 2595 15056
imp 15057 89
imp 15055 15058
imp 15059 89
imp 15060 89
imp 2822 15061
imp 15062 89
imp 15063 89
imp 2551 15064
imp 15065 89
imp 3206 14507
imp 14198 14507
imp 14514 3230
all 15069
all 15070
imp 15071 14534
imp 15072 89
imp 15073 89
imp 763 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
* 1 2217
= 15083 10538
imp 15084 89
imp 15082 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
= 3274 2217
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 14221 15095
imp 3272 15096
imp 15097 89
imp 15090 15098
imp 15099 89
imp 15100 89
imp 15068 15101
imp 15102 89
imp 15103 89
imp 15067 15104
imp 15105 89
= 748 51
imp 15107 89
all 15108
imp 15109 89
spec 196 51 3837
= 3916 5
imp 15112 89
all 15113
imp 15114 89
imp 15115 1896
imp 3962 15116
imp 123 1896
imp 1743 15118
all 15119
spec 140 747 3837
spec 15120 720 15121
spec 15117 51 15122
mp 3272 3837 3837
intro 15124
intro 15125
mp 4001 3837 15126
intro 15127
dne 15128
mp 3272 15123 15129
mp 3206 15130 3837
mp 15110 15111 15131
intro 15132
dne 15133
intro 15134
mp 15067 3837 15135
= 0 12418
= 246 10538
imp 15138 89
all 15139
imp 15140 89
spec 5910 12418 5911
= 246 13329
imp 15143 89
all 15144
imp 15145 89
imp 259 15146
imp 9472 15147
spec 266 549 3837
spec 15148 542 15149
= 0 549
imp 15151 89
= 2 720
imp 15153 89
all 15154
imp 15155 89
spec 4748 549 4749
spec 112 549 3837
mp 15156 15157 15158
subst 206 0 549 3837 4754
mp 3208 3837 15160
intro 15161
mp 15152 15159 15162
mp 4445 15150 15163
mp 4536 15164 12445
mp 15141 15142 15165
= 1 10538
refl 12418
law 15168
subst 15167 12418 0 3837 15169
mp 15137 15166 15170
intro 15171
mp 14198 15172 3837
intro 15173
dne 15174
intro 15175
mp 15068 3837 15176
s 2217
+ 15178 1
= 15179 14313
imp 15180 89
all 15181
imp 15182 89
+ 14318 2217
= 17 15184
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
imp 15183 15189
imp 15190 89
imp 15191 89
imp 15015 15192
imp 15193 89
imp 15194 89
imp 763 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
* 59 378
= 15204 12418
imp 15205 89
imp 15203 15206
imp 15207 89
spec 15088 59 3837
= 1140 14520
imp 15210 89
all 15211
imp 15212 89
+ 14525 1138
= 17 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 15213 15219
imp 15220 89
imp 15221 89
imp 15071 15222
imp 15223 89
imp 15224 89
imp 763 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
imp 3261 15233
+ 2823 542
= 184 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 3939
all 15240
all 15241
s 13065
+ 15243 1
+ 1249 142
s 15245
* 15246 5
s 15247
= 15244 15248
imp 15249 89
all 15250
imp 15251 89
* 1 15248
+ 15253 13065
= 17 15254
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
imp 15252 15259
imp 15260 89
imp 15261 89
imp 15242 15262
imp 15263 89
imp 15264 89
imp 763 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 4644 15273
all 15274
+ 2554 542
= 184 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 4041
all 15281
all 15282
+ 1511 142
s 15284
* 15285 5
s 15286
= 1140 15287
imp 15288 89
all 15289
imp 15290 89
* 1 15287
+ 15292 1138
= 17 15293
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 15291 15298
imp 15299 89
imp 15300 89
imp 15283 15301
imp 15302 89
imp 15303 89
imp 763 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 4726 15312
all 15313
all 15314
imp 14213 15315
imp 1134 4677
all 15317
all 15318
imp 15319 1158
imp 15320 89
imp 15321 89
imp 763 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 5184 15330
all 15331
all 15332
imp 4644 15333
all 15334
spec 1175 720 3837
spec 15335 394 15336
spec 15316 5 15337
mp 9500 15338 3837
spec 15275 142 15339
spec 15234 1 15340
mp 2584 15341 3837
mp 15203 3837 15342
* 69 2217
= 15344 1
* 1758 1379
* 2740 1758
= 15347 1
* 549 1379
* 720 1758
= 15350 2597
refl 15349
law 15352
subst 15351 1379 542 3837 15353
* 1 1758
= 15347 15355
refl 15346
law 15357
subst 15356 1758 549 3837 15358
subst 15348 15349 12418 15354 15359
* 5 2745
* 1 15361
= 1 15347
* 1 2745
* 5 15364
* 17 13087
= 15366 1
* 64 2745
* 1949 1
* 5 70
= 15369 15370
spec 86 1 3837
spec 85 5 15372
spec 15371 2745 15373
* 59 2745
* 69 13086
* 1 13086
= 15376 15377
= 70 1379
spec 66 5 3837
spec 15379 1 15380
refl 15375
law 15382
subst 15378 59 64 15381 15383
= 1 15376
spec 12999 1 13000
spec 84 2745 15386
subst 15385 15375 15365 15387 15383
subst 15367 15375 15368 15384 15388
subst 15367 15368 15362 15374 15389
* 127 1379
* 5 15391
* 142 1758
* 17 15393
= 15394 70
= 15393 1
= 13101 59
refl 15027
law 15398
subst 15397 378 2745 12889 15399
* 1058 17
* 1799 1
* 5 1428
= 15402 15403
spec 85 127 15372
spec 15404 17 15405
* 268 17
= 13118 1058
refl 15407
law 15409
subst 15408 268 1058 13859 15410
= 1 13118
* 2092 1
* 394 59
= 15413 15414
all 15415
spec 86 127 3837
spec 15416 1 15417
spec 13316 17 15418
subst 15412 15407 15391 15419 15410
subst 15396 15407 15401 15411 15420
subst 15396 15401 15027 15406 15421
subst 15396 15027 15364 15400 15422
refl 15392
law 15424
subst 15395 15391 15364 15423 15425
spec 13092 1379 13093
subst 15348 15392 15365 15426 15427
subst 15348 15365 15362 15390 15428
subst 15363 15346 15362 15429 15358
* 64 378
* 1949 2217
= 15432 15369
refl 15431
law 15434
subst 15433 378 2745 12889 15435
= 15344 15083
refl 15204
law 15438
subst 15437 59 64 15381 15439
subst 15345 15431 15368 15436 15440
subst 15345 15368 15362 15374 15441
subst 15345 15362 15346 15430 15442
subst 15345 15346 12418 15360 15443
mp 15205 15343 15444
intro 15445
mp 15208 15209 15446
intro 15447
mp 15090 3837 15448
= 3274 142
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 7301 89
= 3963 2092
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 3968 15460
imp 15455 15461
imp 4934 15462
imp 4070 14681
imp 14601 15464
imp 5023 15465
all 15466
spec 2814 720 3837
spec 15467 127 15468
spec 15463 17 15469
mp 4002 15470 3837
= 12886 720
imp 15472 89
imp 14213 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 3273 15454
imp 3272 15479
imp 15480 89
imp 15478 15481
imp 15482 89
imp 15483 89
imp 6654 15484
imp 15485 89
imp 15486 89
imp 14197 15487
imp 15488 89
imp 3920 2552
imp 6857 2552
imp 10574 3939
all 15492
all 15493
imp 15494 10593
imp 15495 89
imp 15496 89
imp 763 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 15505 6874
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 6880 3968
imp 3962 15511
imp 15512 89
imp 15510 15513
imp 15514 89
imp 15515 89
imp 15491 15516
imp 15517 89
imp 15518 89
imp 15490 15519
imp 15520 89
imp 15521 15512
imp 4055 7063
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 7069 4070
imp 4064 15528
imp 15529 89
imp 15527 15530
imp 15531 89
imp 15532 89
imp 11249 15533
imp 15534 89
imp 15535 89
imp 4024 15536
imp 15537 89
imp 15538 15529
all 15539
imp 6165 6156
all 15541
all 15542
spec 1454 720 3837
spec 15543 549 15544
spec 15540 394 15545
spec 15522 127 15546
mp 15489 15547 3837
mp 3272 15548 15129
mp 3273 15549 3837
mp 15454 15471 15550
= 1058 549
imp 15552 89
imp 3261 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 2596 14417
imp 3272 15559
imp 15560 89
imp 15558 15561
imp 15562 89
imp 15563 89
imp 4538 15564
imp 15565 89
imp 15566 89
imp 3207 15567
imp 15568 89
imp 14472 3263
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15574 14498
imp 15575 89
imp 15576 89
imp 6654 15577
imp 15578 89
imp 15579 89
imp 14458 15580
imp 15581 89
imp 15582 14497
imp 6857 1415
imp 4055 6874
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 14620
imp 15590 89
imp 15591 89
imp 15584 15592
imp 15593 89
imp 15594 89
imp 4024 15595
imp 15596 89
imp 15597 14619
all 15598
spec 15543 542 15544
spec 15599 142 15600
spec 15583 17 15601
mp 15569 15602 3837
mp 3272 15603 15129
mp 2596 15604 3837
mp 14417 15551 15605
intro 15606
intro 15607
mp 15097 15449 15608
intro 15609
mp 15100 15177 15610
intro 15611
mp 15103 15136 15612
intro 15613
intro 15614
mp 2854 3837 3837
intro 15616
intro 15617
mp 15051 3837 15618
intro 15619
dne 15620
mp 2854 15615 15621
intro 15622
mp 2584 3837 3837
intro 15624
intro 15625
mp 15051 3837 15626
intro 15627
dne 15628
mp 2584 15623 15629
intro 15630
mp 15052 15631 3837
mp 15106 3837 15632
intro 15633
gen 15634
mp 15054 3837 15635
intro 15636
dne 15637
intro 15638
mp 15057 3837 3837
intro 15640
intro 15641
mp 15059 3837 15642
intro 15643
dne 15644
mp 15057 15639 15645
intro 15646
mp 15055 3837 3837
intro 15648
intro 15649
mp 15059 3837 15650
intro 15651
dne 15652
mp 15055 15647 15653
intro 15654
mp 15060 3837 3837
intro 15656
intro 15657
mp 15062 3837 15658
intro 15659
dne 15660
mp 15060 15655 15661
intro 15662
mp 2822 3837 3837
intro 15664
intro 15665
mp 15062 3837 15666
intro 15667
dne 15668
mp 2822 15663 15669
intro 15670
mp 15063 3837 3837
intro 15672
intro 15673
mp 15065 3837 15674
intro 15675
dne 15676
mp 15063 15671 15677
intro 15678
mp 2551 3837 3837
intro 15680
intro 15681
mp 15065 3837 15682
intro 15683
dne 15684
mp 2551 15679 15685
intro 15686
mp 15066 15687 3837
intro 15688
mp 2856 3837 15618
intro 15690
dne 15691
mp 2854 15689 15692
intro 15693
mp 2853 3837 3837
intro 15695
intro 15696
mp 2856 3837 15697
intro 15698
dne 15699
mp 2853 15694 15700
intro 15701
mp 2857 15702 3837
mp 15050 3837 15703
intro 15704
gen 15705
mp 2859 3837 15706
intro 15707
dne 15708
intro 15709
mp 2868 3837 3837
intro 15711
intro 15712
mp 2870 3837 15713
intro 15714
dne 15715
mp 2868 15710 15716
intro 15717
mp 2860 3837 3837
intro 15719
intro 15720
mp 2870 3837 15721
intro 15722
dne 15723
mp 2860 15718 15724
intro 15725
mp 2871 3837 3837
intro 15727
intro 15728
mp 2873 3837 15729
intro 15730
dne 15731
mp 2871 15726 15732
intro 15733
mp 2873 3837 15666
intro 15735
dne 15736
mp 2822 15734 15737
intro 15738
mp 2874 3837 3837
intro 15740
intro 15741
mp 2876 3837 15742
intro 15743
dne 15744
mp 2874 15739 15745
intro 15746
mp 2821 3837 3837
intro 15748
intro 15749
mp 2876 3837 15750
intro 15751
dne 15752
mp 2821 15747 15753
intro 15754
mp 2877 15755 3837
intro 15756
intro 15757
intro 15758
intro 15759
intro 15760
gen 15761
gen 15762
gen 15763
gen 15764
gen 15765
gen 15766
gen 15767
mp 2994 15010 15768
intro 15769
imp 276 931
imp 931 276
imp 15772 89
imp 15771 15773
imp 527 2780
all 15775
imp 398 980
imp 298 15777
all 15778
= 59 161
imp 15780 89
all 15781
imp 15782 89
imp 15783 298
imp 298 15783
imp 15785 89
imp 15784 15786
imp 15787 89
imp 15779 15788
all 15789
spec 2806 5 3837
spec 15790 1 15791
spec 2804 17 15792
imp 2348 5675
imp 398 15794
all 15795
imp 15796 89
imp 1427 15797
mp 15796 3837 3837
intro 15799
intro 15800
mp 15798 3837 15801
intro 15802
dne 15803
spec 15795 1 15804
mp 527 15805 3837
mp 2348 15806 3837
subst 527 1 127 15807 3837
mp 2150 3837 15808
intro 15809
dne 15810
intro 15811
intro 15812
gen 15813
mp 15776 15793 15814
mp 15771 3837 3837
intro 15816
intro 15817
mp 15774 15815 15818
intro 15819
dne 15820
mp 276 15821 3837
mp 931 3837 15822
intro 15823
intro 15824
intro 15825
intro 15826
gen 15827
gen 15828
gen 15829
mp 2815 15770 15830
intro 15831
imp 2749 298
imp 298 2749
imp 15834 89
imp 15833 15835
= 59 13086
imp 15837 89
all 15838
imp 15839 89
imp 15840 446
imp 446 15840
imp 15842 89
imp 15841 15843
imp 15844 89
imp 15779 15845
imp 15783 527
imp 527 15783
imp 15848 89
imp 15847 15849
imp 15850 89
imp 2782 15851
all 15852
spec 2794 5 3837
spec 15853 17 15854
spec 15846 1 15855
mp 2798 15856 3837
mp 15833 3837 3837
intro 15858
intro 15859
mp 15836 15857 15860
intro 15861
dne 15862
= 268 1058
spec 66 17 3837
spec 15864 5 15865
subst 927 69 1949 15866 3837
mp 2749 15863 15867
intro 15868
mp 2799 3837 15869
= 1 378
subst 15871 69 1949 15866 12825
= 70 163
imp 15873 89
all 15874
imp 15875 89
imp 2493 15876
spec 279 1 3837
spec 278 5 15878
spec 15877 17 15879
mp 298 15880 3837
subst 927 1949 69 15872 15881
intro 15882
mp 2800 15870 15883
intro 15884
intro 15885
gen 15886
gen 15887
gen 15888
mp 2807 15832 15889
intro 15890
* 17 51
spec 53 17 3837
= 59 163
imp 15894 89
all 15895
imp 15896 89
imp 446 1645
imp 298 15898
all 15899
imp 15900 89
imp 2767 15901
imp 15902 89
imp 15903 89
imp 97 15904
imp 15905 89
= 55 127
imp 15907 89
all 15908
imp 15909 89
imp 527 1645
imp 446 15911
all 15912
imp 15913 89
imp 15910 15914
imp 15915 89
imp 15916 89
imp 2767 15917
imp 15918 89
= 59 2217
imp 15920 89
all 15921
imp 15922 89
* 142 51
= 59 15924
imp 15925 89
all 15926
imp 15927 89
imp 15923 15928
imp 15783 15929
imp 15919 15930
= 55 142
imp 15932 89
all 15933
imp 15934 89
imp 398 1645
imp 527 15936
all 15937
imp 15938 89
imp 15935 15939
imp 15940 89
imp 15941 89
imp 15910 15942
imp 15943 89
= 59 15892
imp 15945 89
all 15946
imp 15947 89
imp 2744 15948
imp 2749 15949
imp 15944 15950
all 15951
imp 2416 527
imp 398 15953
all 15954
imp 15955 89
imp 2721 15956
imp 15957 89
imp 15958 89
imp 2725 15959
imp 15960 89
imp 2739 2749
imp 2744 15962
imp 15961 15963
all 15964
all 15965
spec 2756 1 3837
spec 2755 5 15967
spec 15966 51 15968
spec 15952 17 15969
spec 15931 1 15970
spec 2778 1 3837
spec 2777 5 15972
mp 2782 15973 3837
mp 15906 15971 15974
= 1379 70
spec 15895 17 3837
= 1 163
spec 15864 1 15865
refl 70
law 15980
subst 15978 70 1379 15979 15981
mp 15976 15977 15982
intro 15983
mp 15897 15975 15984
mp 2786 15985 3837
subst 927 15892 17 15893 15986
intro 15987
mp 2787 3837 15988
= 70 2124
imp 15990 89
all 15991
imp 15992 89
imp 2489 15993
spec 278 17 15878
spec 15994 5 15995
mp 446 15996 3837
intro 15997
mp 2788 15989 15998
intro 15999
intro 16000
gen 16001
gen 16002
gen 16003
mp 2795 15891 16004
intro 16005
spec 97 5 3837
mp 2767 3837 16007
spec 97 1 3837
mp 97 3837 16009
spec 2759 1 3837
spec 2758 51 16011
spec 15775 1 3837
mp 446 16013 3837
mp 298 16014 3837
mp 980 16012 16015
intro 16016
intro 16017
gen 16018
mp 2770 16010 16019
intro 16020
mp 2773 16008 16021
intro 16022
intro 16023
gen 16024
gen 16025
mp 2779 16006 16026
intro 16027
spec 92 5 3837
subst 931 5 1 3837 16029
intro 16030
gen 16031
gen 16032
mp 2760 16028 16033
intro 16034
= 59 13283
imp 16036 89
all 16037
imp 16038 89
= 59 884
imp 16040 89
all 16041
imp 16042 89
* 142 549
= 59 16044
imp 16045 89
all 16046
imp 16047 89
* 142 542
= 59 16049
imp 16050 89
all 16051
imp 16052 89
imp 16053 298
imp 16048 16054
all 16055
imp 16056 89
imp 16043 16057
imp 16058 89
imp 16059 89
imp 16039 16060
imp 16061 89
imp 16062 89
all 16063
* 394 720
= 59 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 2044
all 16070
imp 16071 89
imp 298 16072
imp 16073 89
imp 16074 89
imp 16048 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
spec 2308 1799 3837
spec 16080 1758 16081
= 70 13086
imp 16083 89
all 16084
imp 16085 89
= 268 884
imp 16087 89
all 16088
imp 16089 89
= 268 13283
imp 16091 89
all 16092
imp 16093 89
mp 16059 3837 3837
intro 16095
intro 16096
mp 16061 3837 16097
intro 16098
dne 16099
mp 16056 3837 3837
intro 16101
intro 16102
mp 16058 16100 16103
intro 16104
dne 16105
spec 16055 17 16106
= 2735 2735
spec 16092 394 3837
refl 2735
law 16110
mp 16108 16109 16111
intro 16112
mp 16094 16107 16113
= 2740 2740
spec 16088 142 3837
refl 2740
law 16117
mp 16115 16116 16118
intro 16119
mp 16090 16114 16120
= 268 13532
imp 16122 89
all 16123
imp 16124 89
= 70 13532
imp 16126 89
all 16127
imp 16128 89
imp 931 1432
imp 2150 16130
spec 13671 5 13672
spec 16131 13086 16132
= 268 16049
imp 16134 89
all 16135
imp 16136 89
= 268 16044
imp 16138 89
all 16139
imp 16140 89
= 59 13292
imp 16142 89
all 16143
imp 16144 89
imp 16145 446
imp 16069 16146
= 70 16049
imp 16148 89
all 16149
imp 16150 89
all 16147
imp 16152 89
imp 16151 16153
= 70 16044
imp 16155 89
all 16156
imp 16157 89
imp 16154 89
imp 16159 89
imp 16158 16160
mp 16159 3837 3837
intro 16162
intro 16163
mp 16161 3837 16164
intro 16165
dne 16166
mp 16152 3837 3837
intro 16168
intro 16169
mp 16154 16167 16170
intro 16171
dne 16172
spec 16147 17 16173
mp 16141 16174 3837
mp 16137 16175 3837
mp 272 16133 16176
= 59 12538
imp 16178 89
all 16179
imp 16180 89
= 13074 2092
imp 16182 89
all 16183
imp 16184 89
imp 927 16185
= 12878 12644
imp 16187 89
all 16188
imp 16189 89
imp 927 16190
all 16191
spec 2716 127 3837
spec 16192 1 16193
spec 16186 142 16194
mp 13158 3837 3837
intro 16196
intro 16197
mp 13160 3837 16198
intro 16199
dne 16200
mp 13155 3837 3837
intro 16202
intro 16203
mp 13157 16201 16204
intro 16205
dne 16206
spec 13154 1 16207
= 13314 16044
imp 16209 89
all 16210
imp 16211 89
imp 16185 927
imp 1553 16213
imp 16190 927
imp 2524 16215
all 16216
spec 1243 127 3837
spec 16217 1 16218
spec 16214 542 16219
mp 1387 16220 3837
subst 13858 268 5 3837 13861
mp 16158 3837 3837
intro 16223
intro 16224
mp 16161 3837 16225
intro 16226
dne 16227
subst 16069 5 268 16222 16228
mp 16212 16221 16229
mp 2536 16208 16230
= 13314 16049
imp 16232 89
all 16233
imp 16234 89
spec 16214 394 16219
mp 1387 16236 3837
mp 16151 3837 3837
intro 16238
intro 16239
mp 16154 16167 16240
intro 16241
dne 16242
subst 16145 5 268 16222 16243
mp 16235 16237 16244
mp 2416 16231 16245
mp 398 16195 16246
subst 16181 268 5 3837 16247
mp 16129 16177 16248
mp 16125 3837 16249
intro 16250
gen 16251
mp 930 16121 16252
intro 16253
dne 16254
mp 16086 3837 16255
intro 16256
gen 16257
mp 16064 16082 16258
intro 16259
dne 16260
mp 2749 3837 16261
intro 16262
= 1 2745
= 1058 0
subst 2025 5 0 3837 4851
spec 49 17 3837
subst 16265 0 5 16266 16267
refl 1949
law 16269
subst 16264 1949 0 16268 16270
spec 102 1 3837
subst 927 0 1949 16271 16272
mp 2749 3837 16273
intro 16274
mp 1702 16263 16275
intro 16276
dne 16277
intro 16278
intro 16279
intro 16280
gen 16281
gen 16282
gen 16283
gen 16284
gen 16285
mp 2757 16035 16286
intro 16287
* 2217 1
= 16289 161
imp 16290 89
all 16291
imp 16292 89
spec 16291 1 3837
* 2217 5
= 16295 1
* 127 70
* 142 163
= 16298 1428
refl 16297
law 16300
subst 16299 70 5 3837 16301
= 1 16298
= 16298 1
subst 16299 70 1379 15979 16301
subst 16304 15391 15364 15423 16305
subst 16303 16297 15364 16306 16301
* 2745 1
* 13086 5
= 16309 1
* 17 1058
* 127 1799
= 16312 1
* 1379 127
* 1758 1
* 5 268
= 16315 16316
spec 85 17 15372
spec 16317 127 16318
* 70 127
= 13078 12886
refl 16320
law 16322
subst 16321 70 1379 15979 16323
= 1 13078
spec 13317 1 13318
spec 12998 127 16326
subst 16325 16320 16311 16327 16323
subst 16313 16320 16314 16324 16328
subst 16313 16314 15364 16319 16329
* 17 268
* 127 2124
= 16332 268
refl 16331
law 16334
subst 16333 268 1058 13859 16335
* 13086 1
* 127 1428
= 16337 16338
spec 13317 127 13318
spec 16339 1 16340
subst 16310 16331 16311 16336 16341
subst 16310 16311 15364 16330 16342
= 16295 64
refl 1235
law 16345
subst 16344 378 2745 12889 16346
subst 16296 16308 15364 16343 16347
subst 16296 15364 16297 16307 16348
subst 16296 16297 163 16302 16349
mp 1236 16294 16350
intro 16351
mp 16293 3837 16352
intro 16353
gen 16354
mp 926 3837 16355
intro 16356
dne 16357
intro 16358
gen 16359
gen 16360
gen 16361
mp 2717 16288 16362
intro 16363
= 5 127
imp 2892 2855
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
imp 16370 2869
imp 16371 89
imp 16372 89
imp 2618 16373
imp 16374 89
imp 16375 89
imp 2878 16376
imp 16377 89
imp 9189 2634
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 3024
imp 16384 89
imp 16385 89
imp 9175 16386
imp 16387 89
imp 16388 89
imp 9174 16389
imp 16390 89
= 17 142
imp 16391 16392
imp 16378 16393
imp 2584 15553
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
= 2597 127
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 2596 16404
imp 2595 16405
imp 16406 89
imp 16399 16407
imp 16408 89
imp 16409 89
imp 2553 16410
imp 16411 89
imp 16412 89
imp 2551 16413
imp 16414 89
imp 2668 2586
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 2605
imp 16421 89
imp 16422 89
imp 7827 16423
imp 16424 89
imp 16425 89
imp 2654 16426
imp 16427 89
imp 16428 1610
imp 16415 16429
all 16430
imp 3208 1415
imp 3856 3263
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 16437 3282
imp 16438 89
imp 16439 89
imp 16432 16440
imp 16441 89
imp 16442 89
imp 3842 16443
imp 16444 89
= 142 5
imp 16445 16446
imp 14428 16447
all 16448
all 16449
imp 3920 1350
imp 1292 3939
all 16452
all 16453
imp 16454 1312
imp 16455 89
imp 16456 89
imp 763 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
= 1058 810
imp 16466 89
imp 16465 16467
imp 16468 89
imp 16469 89
all 16470
imp 16471 89
= 3963 127
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 6880 16477
imp 3962 16478
imp 16479 89
imp 16472 16480
imp 16481 89
imp 16482 89
imp 7011 16483
imp 16484 89
imp 16485 89
imp 16451 16486
imp 16487 89
imp 3953 6874
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 16493 15513
imp 16494 89
imp 16495 89
imp 15584 16496
imp 16497 89
imp 16498 89
imp 3921 16499
imp 16500 89
imp 16501 1610
imp 16488 16502
all 16503
all 16504
all 16505
imp 4023 1350
imp 1292 4041
all 16508
all 16509
imp 16510 1312
imp 16511 89
imp 16512 89
imp 763 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16521 1543
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
= 4065 127
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
imp 1553 16531
imp 4064 16532
imp 16533 89
imp 16526 16534
imp 16535 89
imp 16536 89
imp 1510 16537
imp 16538 89
imp 16539 89
imp 16507 16540
imp 16541 89
imp 4055 1588
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 1553 4070
imp 4064 16548
imp 16549 89
imp 16547 16550
imp 16551 89
imp 16552 89
imp 1572 16553
imp 16554 89
imp 16555 89
imp 4024 16556
imp 16557 89
imp 16558 1610
imp 16542 16559
all 16560
all 16561
all 16562
all 16563
spec 1617 394 3837
spec 16564 142 16565
spec 16506 5 16566
spec 16450 1 16567
spec 16431 127 16568
spec 16394 17 16569
mp 1609 16570 3837
mp 1570 16571 3837
mp 16365 3837 16572
intro 16573
gen 16574
mp 2705 3837 16575
intro 16576
dne 16577
intro 16578
gen 16579
intro 16580
gen 16581
gen 16582
gen 16583
gen 16584
mp 2713 16364 16585
intro 16586
spec 228 17 3881
imp 16445 89
all 16589
imp 16590 89
imp 12941 123
imp 16591 16592
imp 3361 16593
imp 2596 16594
imp 1553 16595
imp 3184 16596
imp 5980 2586
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 2596 3968
imp 3962 16603
imp 16604 89
imp 16602 16605
imp 16606 89
imp 16607 89
imp 8768 16608
imp 16609 89
imp 16610 89
imp 5965 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16501 89
all 16617
imp 16618 89
imp 13176 123
imp 16619 16620
imp 16616 16621
imp 3273 16622
imp 2524 16623
imp 4002 16624
all 16625
imp 4603 3263
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
imp 3273 4070
imp 4064 16632
imp 16633 89
imp 16631 16634
imp 16635 89
imp 16636 89
imp 4589 16637
imp 16638 89
imp 16639 89
imp 4588 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 9648 123
imp 4084 16646
imp 16645 16647
imp 1234 16648
imp 2596 16649
imp 4934 16650
all 16651
all 16652
imp 4691 1588
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 1553 4986
imp 4660 16659
imp 16660 89
imp 16658 16661
imp 16662 89
imp 16663 89
imp 2425 16664
imp 16665 89
imp 16666 89
imp 4656 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 5000 2475
imp 16672 16673
imp 1234 16674
imp 1387 16675
imp 5023 16676
all 16677
all 16678
all 16679
spec 2484 542 3837
spec 16680 127 16681
spec 16653 394 16682
spec 16626 1 16683
spec 16597 17 16684
mp 2522 16685 3837
mp 1387 16686 3837
mp 2524 16687 3837
mp 2687 16688 3837
mp 2616 16689 3837
imp 2536 298
imp 2515 16691
all 16692
imp 16693 89
imp 2416 16694
imp 16695 89
imp 16696 89
imp 2536 16697
imp 16698 89
imp 16699 2536
imp 3177 2044
all 16701
imp 16702 89
imp 298 16703
imp 16704 89
imp 16705 89
imp 2515 16706
imp 16707 89
imp 16708 2515
all 16709
spec 2312 394 3837
spec 16710 142 16711
spec 16700 127 16712
mp 2545 16713 3837
mp 2528 16690 16714
mp 294 16588 16715
imp 3856 2634
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16721 3350
imp 16722 89
imp 16723 89
imp 3922 16724
imp 16725 89
imp 16726 89
imp 3842 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16732 665
imp 2892 398
all 16734
all 16733
imp 16735 16736
imp 16736 16735
imp 16738 89
imp 16737 16739
imp 3913 2416
all 16741
imp 3953 2586
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 16605
imp 16748 89
imp 16749 89
imp 7827 16750
imp 16751 89
imp 16752 89
imp 3921 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 123
all 16759
imp 16742 16760
imp 16760 16742
imp 16762 89
imp 16761 16763
imp 16764 89
imp 1553 16765
imp 3184 16766
spec 4094 127 4095
spec 16767 17 16768
mp 2522 16769 3837
mp 1387 16770 3837
mp 16737 3837 3837
intro 16772
intro 16773
mp 16740 16771 16774
intro 16775
dne 16776
imp 13185 13154
= 70 810
imp 16779 89
all 16780
imp 16781 89
imp 3177 446
imp 3995 16783
all 16784
imp 16785 89
imp 12792 16786
imp 16787 89
imp 16788 89
imp 16782 16789
imp 16790 89
imp 16791 10480
all 16792
= 70 1249
imp 16794 89
all 16795
imp 16796 89
imp 4927 2494
all 16798
imp 16799 89
imp 2493 16800
imp 16801 89
imp 16802 89
imp 16797 16803
imp 16804 89
imp 16805 10490
all 16806
all 16807
spec 2506 542 3837
spec 16808 394 16809
spec 16793 142 16810
spec 16778 1 16811
mp 13161 16812 3837
imp 2584 2515
imp 16619 5494
all 16815
all 16814
imp 16817 16816
imp 16816 16817
imp 16819 89
imp 16818 16820
imp 4016 3177
all 16822
imp 15538 89
all 16824
imp 16825 89
imp 16826 123
all 16827
imp 16823 16828
imp 16828 16823
imp 16830 89
imp 16829 16831
imp 16832 89
imp 3273 16833
imp 4002 16834
imp 4644 446
all 16836
imp 5000 123
all 16838
imp 16837 16839
imp 16839 16837
imp 16841 89
imp 16840 16842
imp 16843 89
imp 1702 16844
imp 4934 16845
all 16846
spec 2389 549 3837
spec 16847 542 16848
spec 16835 127 16849
mp 3184 16850 3837
mp 2596 16851 3837
mp 16819 3837 3837
intro 16853
intro 16854
mp 16821 16852 16855
intro 16856
dne 16857
imp 14472 6874
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 16863 15513
imp 16864 89
imp 16865 89
imp 11116 16866
imp 16867 89
imp 16868 89
imp 14458 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 14589 7063
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 16879 15530
imp 16880 89
imp 16881 89
imp 10570 16882
imp 16883 89
imp 16884 89
imp 14575 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
= 394 1
imp 16826 16891
imp 16890 16892
imp 4691 7252
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 10647
imp 16899 89
imp 16900 89
imp 7236 16901
imp 16902 89
imp 16903 89
imp 4656 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
imp 4975 7252
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 16914 10647
imp 16915 89
imp 16916 89
imp 10757 16917
imp 16918 89
imp 16919 89
imp 4961 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 119
imp 16909 16926
all 16927
imp 10675 2359
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 16933 5134
imp 16934 89
imp 16935 89
imp 1351 16936
imp 16937 89
imp 16938 89
imp 10659 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 5145 119
imp 16944 16945
all 16946
all 16947
spec 2411 720 3837
spec 16948 549 16949
spec 16928 142 16950
spec 16893 1 16951
mp 16874 16952 3837
mp 16619 16953 3837
spec 107 142 3837
subst 8848 142 1 16954 16955
intro 16956
gen 16957
mp 16816 16858 16958
spec 16814 1 16959
mp 2892 16960 3837
mp 2536 16813 16961
imp 2584 2536
imp 3953 3263
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16968 14498
imp 16969 89
imp 16970 89
imp 16432 16971
imp 16972 89
imp 16973 89
imp 3921 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 5494
all 16980
all 16963
imp 16982 16981
imp 16981 16982
imp 16984 89
imp 16983 16985
imp 4016 2515
all 16987
imp 15597 89
all 16989
imp 16990 89
imp 16991 123
all 16992
imp 16988 16993
imp 16993 16988
imp 16995 89
imp 16994 16996
imp 16997 89
imp 2596 16998
imp 4002 16999
spec 16847 394 16848
spec 17000 127 17001
mp 3184 17002 3837
mp 2524 17003 3837
mp 16984 3837 3837
intro 17005
intro 17006
mp 16986 17004 17007
intro 17008
dne 17009
imp 14506 89
all 17011
imp 17012 89
imp 4023 2523
imp 6658 4041
all 17015
all 17016
imp 17017 6677
imp 17018 89
imp 17019 89
imp 763 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 17028 6874
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 14620
imp 17034 89
imp 17035 89
imp 11116 17036
imp 17037 89
imp 17038 89
imp 17014 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 16991 5521
imp 17044 17045
imp 14750 89
all 17047
imp 17048 89
imp 4975 7063
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17054 10612
imp 17055 89
imp 17056 89
imp 11249 17057
imp 17058 89
imp 17059 89
imp 4961 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17065 119
imp 17049 17066
all 17067
spec 16948 542 16949
spec 17068 127 17069
spec 17046 1 17070
mp 17013 17071 3837
mp 16979 17072 3837
subst 8848 127 1 17073 3837
intro 17074
gen 17075
mp 16981 17010 17076
spec 16963 1 17077
mp 2892 17078 3837
mp 2416 16962 17079
intro 17080
gen 17081
mp 16735 16777 17082
spec 16733 1 17083
mp 2687 17084 3837
mp 136 16716 17085
intro 17086
intro 17087
intro 17088
intro 17089
intro 17090
intro 17091
intro 17092
intro 17093
intro 17094
gen 17095
gen 17096
gen 17097
gen 17098
gen 17099
gen 17100
gen 17101
mp 2703 16587 17102
intro 17103
mp 2496 3837 3837
intro 17105
intro 17106
mp 2498 12847 17107
intro 17108
dne 17109
spec 2495 1 17110
mp 527 17111 3837
mp 446 17112 3837
intro 17113
intro 17114
intro 17115
gen 17116
gen 17117
gen 17118
gen 17119
mp 2507 17104 17120
intro 17121
imp 3066 136
imp 1279 527
all 17124
all 17123
imp 17125 17126
imp 17126 17125
imp 17128 89
imp 17127 17129
imp 3659 398
all 17131
imp 2668 2634
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17137 2642
imp 17138 89
imp 17139 89
imp 3922 17140
imp 17141 89
imp 17142 89
imp 2654 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 123
all 17149
imp 17132 17150
imp 17150 17132
imp 17152 89
imp 17151 17153
imp 17154 89
imp 1387 17155
imp 3573 17156
imp 8762 446
all 17158
imp 3856 2359
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 1387 3279
imp 3272 17165
imp 17166 89
imp 17164 17167
imp 17168 89
imp 17169 89
imp 2357 17170
imp 17171 89
imp 17172 89
imp 3842 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 123
all 17179
imp 17159 17180
imp 17180 17159
imp 17182 89
imp 17181 17183
imp 17184 89
imp 1702 17185
imp 2522 17186
all 17187
spec 2389 142 3837
spec 17188 17 17189
spec 17157 5 17190
mp 2423 17191 3837
mp 1234 17192 3837
mp 17127 3837 3837
intro 17194
intro 17195
mp 17130 17193 17196
intro 17197
dne 17198
= 1283 142
imp 17200 89
all 17201
imp 17202 89
imp 12765 12700
spec 935 1 3837
spec 934 142 17205
spec 17204 127 17206
imp 2439 2416
imp 16428 89
all 17209
imp 17210 89
imp 17211 665
all 17212
all 17208
imp 17214 17213
imp 17213 17214
imp 17216 89
imp 17215 17217
imp 8762 2536
all 17219
imp 16591 123
all 17221
imp 17220 17222
imp 17222 17220
imp 17224 89
imp 17223 17225
imp 17226 89
imp 2524 17227
imp 2522 17228
imp 3913 446
all 17230
imp 3953 2359
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
imp 1387 3968
imp 3962 17237
imp 17238 89
imp 17236 17239
imp 17240 89
imp 17241 89
imp 2357 17242
imp 17243 89
imp 17244 89
imp 3921 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17250 123
all 17251
imp 17231 17252
imp 17252 17231
imp 17254 89
imp 17253 17255
imp 17256 89
imp 1702 17257
imp 3184 17258
all 17259
spec 2389 394 3837
spec 17260 142 17261
spec 17229 17 17262
mp 3573 17263 3837
mp 1553 17264 3837
mp 17216 3837 3837
intro 17266
intro 17267
mp 17218 17265 17268
intro 17269
dne 17270
imp 8914 2586
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 2605
imp 17277 89
imp 17278 89
imp 4538 17279
imp 17280 89
imp 17281 89
imp 8900 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
imp 14213 3263
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 3282
imp 17293 89
imp 17294 89
imp 6654 17295
imp 17296 89
imp 17297 89
imp 14197 17298
imp 17299 89
imp 17300 89
all 17301
imp 17302 89
imp 16591 5521
imp 17303 17304
imp 5980 6874
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 17310 15513
imp 17311 89
imp 17312 89
imp 6858 17313
imp 17314 89
imp 17315 89
imp 5965 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 16619 119
imp 17321 17322
all 17323
imp 4603 2359
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17329 4073
imp 17330 89
imp 17331 89
imp 1351 17332
imp 17333 89
imp 17334 89
imp 4588 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 4084 119
imp 17340 17341
all 17342
all 17343
spec 2411 542 3837
spec 17344 394 17345
spec 17324 127 17346
spec 17305 1 17347
mp 17287 17348 3837
mp 17211 17349 3837
spec 107 127 3837
subst 5494 127 1 17350 17351
intro 17352
gen 17353
mp 17213 17271 17354
spec 17208 1 17355
mp 1279 17356 3837
mp 398 17207 17357
mp 17203 17358 3837
intro 17359
gen 17360
mp 17125 17199 17361
spec 17123 1 17362
mp 2474 17363 3837
intro 17364
intro 17365
intro 17366
intro 17367
intro 17368
intro 17369
gen 17370
gen 17371
gen 17372
gen 17373
gen 17374
mp 2485 17122 17375
intro 17376
imp 2853 2634
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 3024
imp 17383 89
imp 17384 89
imp 2822 17385
imp 17386 89
imp 17387 89
imp 2821 17388
imp 17389 89
imp 17390 13972
imp 9660 17391
= 12886 549
imp 17393 89
imp 9678 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
= 2597 142
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
imp 2596 17404
imp 2595 17405
imp 17406 89
imp 17399 17407
imp 17408 89
imp 17409 89
imp 9664 17410
imp 17411 89
imp 17412 89
imp 9663 17413
imp 17414 89
imp 16428 13986
imp 17415 17416
all 17417
imp 3206 2552
imp 3208 2552
imp 10574 3230
all 17421
all 17422
imp 17423 10593
imp 17424 89
imp 17425 89
imp 763 17426
imp 17427 89
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
imp 17434 14407
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17439 14420
imp 17440 89
imp 17441 89
imp 17420 17442
imp 17443 89
imp 17444 89
imp 17419 17445
imp 17446 89
imp 16445 10555
imp 17447 17448
all 17449
all 17450
spec 16506 127 16566
spec 17451 5 17452
spec 17418 17 17453
spec 17392 1 17454
mp 9637 17455 3837
mp 2452 17456 3837
mp 13956 3837 17457
intro 17458
gen 17459
mp 2454 3837 17460
intro 17461
dne 17462
mp 37 3837 17463
intro 17464
gen 17465
mp 2405 3837 17466
intro 17467
dne 17468
intro 17469
intro 17470
gen 17471
gen 17472
gen 17473
gen 17474
mp 2412 17377 17475
intro 17476
imp 1224 298
all 17478
imp 1586 1418
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
imp 1234 1598
imp 1552 17485
imp 17486 89
imp 17484 17487
imp 17488 89
imp 17489 89
imp 1417 17490
imp 17491 89
imp 17492 89
imp 1571 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17498 136
all 17499
imp 17479 17500
imp 17500 17479
imp 17502 89
imp 17501 17503
imp 17504 89
imp 207 17505
imp 1427 17506
imp 1279 298
all 17508
imp 3050 1418
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 1234 2902
imp 2511 17515
imp 17516 89
imp 17514 17517
imp 17518 89
imp 17519 89
imp 1417 17520
imp 17521 89
imp 17522 89
imp 3036 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 17528 136
all 17529
imp 17509 17530
imp 17530 17509
imp 17532 89
imp 17531 17533
imp 17534 89
imp 207 17535
imp 1248 17536
all 17537
spec 2346 17 3837
spec 17538 1 17539
spec 17507 5 17540
mp 1480 3837 3837
intro 17542
intro 17543
mp 2353 3837 17544
intro 17545
dne 17546
mp 1480 17541 17547
mp 1702 17548 3837
intro 17549
intro 17550
gen 17551
gen 17552
gen 17553
mp 2390 17477 17554
intro 17555
imp 2439 2358
all 17557
imp 10379 3250
imp 17559 89
imp 17560 89
imp 763 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 398
all 17570
= 1344 127
imp 17572 89
all 17573
imp 17574 89
imp 17571 17575
imp 17575 17571
imp 17577 89
imp 17576 17578
imp 17579 89
imp 1598 17580
imp 17558 17581
imp 1387 17582
imp 1552 17583
imp 3050 1587
all 17585
imp 10401 6677
imp 17587 89
imp 17588 89
imp 763 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 2416
all 17598
= 1503 17
imp 17600 89
all 17601
imp 17602 89
imp 17599 17603
imp 17603 17599
imp 17605 89
imp 17604 17606
imp 17607 89
imp 2902 17608
imp 17586 17609
imp 1553 17610
imp 2511 17611
all 17612
imp 2668 1280
all 17614
imp 10574 2570
all 17616
all 17617
imp 17618 10593
imp 17619 89
imp 17620 89
imp 763 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 17629 527
all 17630
= 2816 17
imp 17632 89
all 17633
imp 17634 89
imp 17631 17635
imp 17635 17631
imp 17637 89
imp 17636 17638
imp 17639 89
imp 2602 17640
imp 17615 17641
imp 1234 17642
imp 2595 17643
all 17644
all 17645
all 9753
imp 3308 527
all 17648
imp 17649 1329
imp 1329 17649
imp 17651 89
imp 17650 17652
imp 17653 89
imp 3279 17654
imp 17647 17655
imp 1234 17656
imp 3272 17657
all 17658
all 17659
all 17660
spec 1342 142 3837
spec 17661 127 17662
spec 17646 17 17663
spec 17613 5 17664
spec 17584 1 17665
mp 1248 17666 3837
mp 1234 17667 3837
imp 2439 2359
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 17673 2463
imp 17674 89
imp 17675 89
imp 1351 17676
imp 17677 89
imp 17678 89
imp 2424 17679
imp 17680 89
imp 17681 17558
imp 3063 17586
all 17683
imp 9911 17615
all 17685
all 17686
spec 1449 142 3837
spec 17687 17 17688
spec 17684 5 17689
spec 17682 1 17690
mp 2332 17691 3837
mp 1282 17668 17692
imp 17681 2462
imp 3063 2904
all 17695
imp 9911 9902
all 17697
all 17698
spec 1454 142 3837
spec 17699 17 17700
spec 17696 5 17701
spec 17694 1 17702
mp 2332 17703 3837
mp 1248 17704 3837
mp 1234 17705 3837
mp 1288 17693 17706
mp 1330 3837 3837
intro 17708
intro 17709
mp 1333 17707 17710
intro 17711
dne 17712
mp 1325 17713 3837
mp 1329 3837 17714
intro 17715
gen 17716
mp 2334 3837 17717
intro 17718
dne 17719
intro 17720
gen 17721
intro 17722
mp 2338 3837 17723
imp 2335 89
all 17725
imp 17498 89
all 17727
imp 17728 89
spec 1736 17 3837
spec 17729 1 17730
imp 1183 1367
imp 17732 89
imp 17733 89
imp 763 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 17742 446
all 17743
mp 1331 3837 3837
intro 17745
intro 17746
mp 1333 17707 17747
intro 17748
dne 17749
imp 17681 89
all 17751
imp 17752 89
imp 3066 5494
spec 17754 5 3837
spec 17751 1 3837
mp 2332 17756 3837
intro 17757
mp 17753 17755 17758
mp 1329 17750 17759
mp 1325 3837 17760
intro 17761
gen 17762
mp 2334 3837 17763
intro 17764
dne 17765
mp 17744 3837 17766
intro 17767
gen 17768
mp 17726 17731 17769
intro 17770
dne 17771
intro 17772
mp 2339 17724 17773
intro 17774
intro 17775
intro 17776
gen 17777
gen 17778
gen 17779
mp 2347 17556 17780
intro 17781
mp 446 3837 3837
intro 17783
intro 17784
mp 2051 3837 17785
intro 17786
dne 17787
intro 17788
gen 17789
gen 17790
gen 17791
mp 2313 17782 17792
intro 17793
= 25 17
imp 17795 89
all 17796
imp 17797 89
imp 398 2044
all 17799
imp 17800 89
imp 298 17801
imp 17802 89
imp 17803 89
imp 527 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 4476 17809
imp 5328 2303
all 17811
spec 2306 5 3837
spec 17812 5 17813
spec 17810 1 17814
spec 107 5 3837
mp 17798 17815 17816
gen 17817
gen 17818
mp 2309 17794 17819
intro 17820
= 25 313
imp 17822 89
all 17823
imp 17824 89
imp 17825 2303
all 17826
all 17827
imp 2306 17828
all 17829
imp 5380 2303
all 17831
all 17832
ind 2306
imp 446 1982
all 17835
imp 17836 89
imp 92 17837
imp 17838 89
imp 17839 89
imp 298 17840
imp 17841 89
spec 2301 1 3837
= 70 17
imp 17844 89
all 17845
imp 17846 89
imp 446 446
imp 298 17848
all 17849
imp 17850 89
imp 17847 17851
imp 17852 89
imp 17853 89
imp 927 17854
imp 17855 89
mp 5380 9339 3837
subst 2025 5 0 17857 4851
spec 1990 1 3837
subst 17856 0 5 17858 17859
mp 17842 17843 17860
intro 17861
intro 17862
gen 17863
gen 17864
mp 17833 17834 17865
imp 1233 3823
= 2008 17
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
imp 453 17872
imp 17873 89
imp 523 17874
imp 17875 89
imp 17867 17876
imp 17877 89
imp 17878 89
all 17879
spec 2042 1 3837
spec 2041 5 17881
imp 2294 89
all 17883
imp 17884 89
imp 2176 89
all 17886
imp 4582 2303
imp 6217 2303
all 17889
spec 17890 1 3837
spec 17888 17 17891
= 7 591
imp 17893 89
all 17894
imp 17895 89
spec 282 1 3837
spec 281 127 17897
= 128 591
imp 17899 89
all 17900
imp 17901 89
imp 665 201
imp 2274 17903
= 695 5
imp 17905 89
all 17906
imp 17907 89
imp 123 17908
imp 3421 17909
all 17910
spec 140 208 3837
spec 17911 17 17912
spec 17904 313 17913
mp 17875 3837 3837
intro 17915
intro 17916
mp 17877 3837 17917
intro 17918
dne 17919
mp 523 17920 13937
mp 453 3837 3837
intro 17922
intro 17923
mp 17873 17921 17924
intro 17925
dne 17926
mp 453 17914 17927
mp 17902 17928 3837
mp 17896 17898 17929
mp 393 17892 17930
imp 2416 2160
all 17932
imp 17933 89
imp 527 17934
imp 17935 89
imp 17936 89
imp 398 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
spec 17940 1 3837
= 17 127
imp 1509 17944
+ 1283 127
= 17946 142
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 2216 17951
imp 17952 89
imp 3382 17953
imp 17954 89
imp 17945 17955
imp 17956 89
imp 2416 298
imp 527 17958
all 17959
imp 17960 89
imp 398 17961
imp 17962 89
imp 17963 89
imp 446 17964
imp 17965 89
imp 17966 17939
imp 17957 17967
= 5 142
imp 2523 17969
+ 1554 17
= 17971 394
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 713 17976
imp 17977 89
imp 4502 17978
imp 17979 89
imp 17970 17980
imp 17981 89
imp 446 16691
all 17983
imp 17984 89
imp 2416 17985
imp 17986 89
imp 17987 89
imp 298 17988
imp 17989 89
imp 2536 17958
all 17991
imp 17992 89
imp 398 17993
imp 17994 89
imp 17995 89
imp 2416 17996
imp 17997 89
imp 17990 17998
imp 17982 17999
all 18000
imp 2552 2269
+ 2861 17
= 18003 127
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
imp 1011 18008
imp 18009 89
imp 4536 18010
imp 18011 89
imp 18002 18012
imp 18013 89
imp 446 10479
all 18015
imp 18016 89
imp 2536 18017
imp 18018 89
imp 18019 89
imp 298 18020
imp 18021 89
imp 2515 2053
all 18023
imp 18024 89
imp 446 18025
imp 18026 89
imp 18027 89
imp 2536 18028
imp 18029 89
imp 18022 18030
imp 18014 18031
all 18032
all 18033
spec 2299 127 3837
spec 18034 17 18035
spec 18001 5 18036
spec 17968 1 18037
mp 2286 18038 3837
mp 2176 18039 3837
mp 2294 17943 18040
intro 18041
mp 17942 3837 18042
intro 18043
gen 18044
mp 17887 17931 18045
intro 18046
dne 18047
mp 17885 3837 18048
intro 18049
gen 18050
mp 17880 17882 18051
intro 18052
dne 18053
mp 2303 3837 18054
intro 18055
subst 17856 0 5 16266 17859
mp 17842 17843 18057
intro 18058
mp 2303 3837 18059
intro 18060
mp 1702 18056 18061
intro 18062
dne 18063
intro 18064
gen 18065
gen 18066
intro 18067
gen 18068
mp 17830 17866 18069
mp 2307 17821 18070
intro 18071
imp 398 17958
all 18073
imp 18074 89
imp 398 18075
imp 18076 89
imp 18077 89
imp 527 18078
imp 18079 89
imp 18080 17939
imp 2416 2044
all 18082
imp 18083 89
imp 298 18084
imp 18085 89
imp 18086 89
imp 398 18087
imp 18088 89
imp 446 17958
all 18090
imp 18091 89
imp 398 18092
imp 18093 89
imp 18094 89
imp 298 18095
imp 18096 89
imp 18089 18097
all 18098
spec 2064 17 3837
spec 18099 127 18100
spec 18081 1 18101
+ 142 1283
= 2102 18103
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
+ 142 12644
+ 394 1554
= 18111 18112
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
imp 17966 18080
imp 18119 18120
+ 394 12942
+ 127 2861
= 18122 18123
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 398 16691
all 18131
imp 18132 89
imp 2416 18133
imp 18134 89
imp 18135 89
imp 527 18136
imp 18137 89
imp 18138 17990
imp 18130 18139
all 18140
+ 142 12424
+ 127 2597
= 18142 18143
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 527 10479
all 18151
imp 18152 89
imp 2536 18153
imp 18154 89
imp 18155 89
imp 446 18156
imp 18157 89
imp 18158 18022
imp 18150 18159
all 18160
all 18161
spec 2181 127 3837
spec 18162 5 18163
spec 18141 17 18164
spec 18121 1 18165
imp 1509 2006
+ 1283 5
= 18168 142
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
imp 2226 18173
imp 18174 89
imp 3382 18175
imp 18176 89
imp 18167 18177
imp 18178 89
+ 17 12644
= 18180 18112
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
all 18185
imp 18186 89
imp 18179 18187
imp 1415 5675
= 2027 394
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
imp 409 18194
imp 18195 89
imp 255 18196
imp 18197 89
imp 18189 18198
imp 18199 89
+ 542 268
= 2080 18201
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 18200 18208
all 18209
spec 2267 17 3837
spec 18210 127 18211
spec 18188 5 18212
mp 2286 18213 3837
mp 18110 18166 18214
mp 2176 18215 3837
mp 2168 18102 18216
intro 18217
intro 18218
gen 18219
gen 18220
gen 18221
gen 18222
mp 2300 18072 18223
intro 18224
imp 3107 89
all 18226
imp 13838 89
all 18228
imp 18229 89
imp 255 18230
imp 18231 89
imp 1784 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
spec 2211 17 3837
spec 18237 5 18238
+ 394 1428
= 2125 18240
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
spec 18245 1 3837
+ 5 70
* 17 0
+ 127 18250
= 18249 18251
spec 2259 0 3837
= 2080 1
+ 163 17
= 18255 1
* 127 0
+ 142 18257
= 1 18258
= 18258 1
+ 127 0
add0 127
law 18262
= 18258 143
mul0 17
law 18265
refl 18251
law 18267
subst 18264 18250 0 18266 18268
subst 18260 18261 127 18263 18269
subst 18259 18251 127 18270 18268
imp 1233 16365
+ 268 17
= 18273 142
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
imp 827 18278
imp 18279 89
imp 523 18280
imp 18281 89
imp 18272 18282
imp 18283 89
imp 13948 89
imp 1350 5675
+ 1428 5
= 18287 394
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 2186 18292
imp 18293 89
imp 389 18294
imp 18295 89
imp 18286 18296
imp 18297 89
imp 18298 3097
imp 18285 18299
= 13820 542
imp 18301 89
imp 9266 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 3382 18307
imp 18308 89
imp 1572 18309
imp 18310 89
imp 1509 2417
= 18168 542
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
imp 2226 18317
imp 18318 89
imp 3382 18319
imp 18320 89
imp 18312 18321
imp 18322 89
imp 18323 2228
imp 18311 18324
all 18325
= 2187 549
imp 18327 89
imp 2186 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 523 18333
imp 18334 89
imp 1417 18335
imp 18336 89
imp 1233 3567
= 2008 549
imp 18339 89
all 18340
imp 18341 89
imp 18342 89
imp 453 18343
imp 18344 89
imp 523 18345
imp 18346 89
imp 18338 18347
imp 18348 89
= 1992 542
imp 18349 18350
imp 18337 18351
all 18352
all 18353
spec 2255 127 3837
spec 18354 17 18355
spec 18326 1 18356
spec 18300 5 18357
mp 3107 18358 3837
mp 18284 18359 3837
subst 18256 127 18251 18271 18360
+ 1379 5
= 1 18255
= 18255 42
refl 2027
law 18365
subst 18364 70 1379 15979 18366
subst 18363 2027 18362 18367 18366
+ 5 1379
= 25 42
spec 15 5 3837
spec 18370 1379 18371
= 2080 25
refl 18249
law 18374
subst 18373 70 1379 15979 18375
subst 18254 18369 18362 18372 18376
subst 18254 18362 2027 18368 18377
subst 18254 2027 18251 18361 18378
mp 18252 18253 18379
intro 18380
mp 2261 18248 18381
intro 18382
mp 18247 3837 18383
intro 18384
gen 18385
mp 18227 18239 18386
intro 18387
dne 18388
intro 18389
gen 18390
gen 18391
gen 18392
mp 2268 18225 18393
intro 18394
= 12891 394
imp 18396 89
imp 2226 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
imp 389 18402
imp 18403 89
imp 1351 18404
imp 18405 89
imp 18298 2191
imp 18406 18407
imp 389 18408
imp 18323 2231
imp 18311 18410
imp 3382 18411
all 18412
imp 18350 89
imp 453 18414
imp 18415 89
imp 18349 18416
imp 18337 18417
imp 523 18418
all 18419
all 18420
spec 2249 127 3837
spec 18421 17 18422
spec 18413 5 18423
spec 18409 1 18424
mp 523 18425 13937
mp 2198 18426 3837
mp 2019 18427 3837
mp 1993 3837 3837
intro 18429
intro 18430
mp 1995 18428 18431
intro 18432
dne 18433
mp 1993 3837 18434
intro 18435
= 475 1
mp 2007 3837 3837
intro 18438
intro 18439
mp 2018 3837 18440
intro 18441
dne 18442
mp 1233 18443 3837
spec 3 1 3837
= 475 13
= 378 1379
subst 18447 17 0 3837 12825
subst 12603 3135 0 13896 18448
refl 1992
law 18450
subst 18446 69 0 18449 18451
subst 18437 2 1 18445 18452
subst 18437 1 127 18444 18453
mp 1993 3837 18454
intro 18455
mp 1234 18436 18456
intro 18457
dne 18458
intro 18459
intro 18460
gen 18461
gen 18462
gen 18463
gen 18464
mp 2256 18395 18465
intro 18466
mp 523 13925 3837
= 475 142
imp 18469 89
imp 2274 18470
imp 18471 89
= 2275 394
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
imp 2274 18477
imp 18478 89
imp 2216 18474
imp 18480 89
+ 2917 1
= 18482 542
imp 18483 89
imp 9266 18484
imp 18485 89
imp 2269 89
imp 13987 18487
= 12626 542
imp 18489 89
imp 9266 18490
imp 18491 89
imp 16446 2233
imp 18493 89
imp 18492 18494
imp 13967 18495
spec 13993 1 14040
spec 18496 17 18497
mp 13962 18498 3837
mp 18481 18499 3837
mp 2269 3837 3837
intro 18501
intro 18502
mp 18488 18500 18503
intro 18504
dne 18505
subst 18486 5 17 18506 3837
intro 18507
mp 2216 3837 3837
mp 18473 18509 3837
intro 18510
mp 18481 18508 18511
mp 2222 3837 18512
intro 18513
gen 18514
mp 18475 3837 18515
intro 18516
dne 18517
intro 18518
mp 18476 3837 3837
intro 18520
intro 18521
mp 18478 3837 18522
intro 18523
dne 18524
mp 18476 18519 18525
intro 18526
mp 2274 3837 3837
intro 18528
intro 18529
mp 18478 3837 18530
intro 18531
dne 18532
mp 2274 18527 18533
intro 18534
imp 1350 17969
imp 389 18479
imp 18537 89
imp 18536 18538
mp 18537 3837 3837
intro 18540
intro 18541
mp 18539 3837 18542
intro 18543
dne 18544
mp 389 18545 3837
mp 18479 18535 18546
intro 18547
mp 2188 18548 14081
intro 18549
mp 2186 18550 14089
intro 18551
mp 2191 18552 3837
mp 18472 3837 18553
intro 18554
gen 18555
mp 2193 18468 18556
intro 18557
dne 18558
intro 18559
intro 18560
intro 18561
gen 18562
gen 18563
gen 18564
gen 18565
mp 2250 18467 18566
intro 18567
spec 367 142 3837
= 246 591
imp 18570 89
all 18571
imp 18572 89
imp 3425 259
imp 18573 18574
spec 4455 183 4456
spec 18575 142 18576
imp 112 250
spec 190 0 3837
spec 18578 17 18579
mp 13931 18580 6081
mp 6116 18577 18581
intro 18509
intro 18583
mp 2221 3837 18584
intro 18585
dne 18586
mp 2216 18582 18587
mp 3382 18569 18588
= 142 17
imp 1610 89
imp 18590 18591
imp 18592 89
= 592 6
imp 18594 89
all 18595
imp 18596 89
* 208 142
+ 18598 127
= 18599 542
imp 18600 89
imp 18597 18601
imp 18602 89
* 208 17
+ 18604 5
= 18605 542
imp 18606 89
imp 188 18607
imp 18608 89
= 128 394
imp 18610 89
all 18611
imp 18612 89
imp 4249 16891
imp 8848 18614
spec 229 142 3837
spec 18615 17 18616
= 695 183
imp 18618 89
all 18619
imp 18620 89
* 6 127
+ 18622 17
= 18623 549
+ 58 142
= 18625 549
imp 18626 393
imp 18624 18627
imp 18621 18628
* 183 5
+ 18630 127
= 18631 720
* 183 1
+ 18633 394
= 18634 720
imp 18635 219
imp 18632 18636
imp 5509 18637
all 18638
= 3396 591
imp 18640 89
all 18641
imp 18642 89
+ 9312 142
= 18644 810
= 617 810
imp 18646 219
imp 18645 18647
imp 18643 18648
all 18649
all 18650
= 599 1249
= 602 1249
imp 18653 219
imp 18652 18654
imp 597 18655
all 18656
all 18657
all 18658
= 599 1511
= 602 1511
imp 18661 219
imp 18660 18662
imp 597 18663
all 18664
all 18665
all 18666
all 18667
spec 611 542 3837
spec 18668 1 18669
spec 18659 5 18670
spec 18651 127 18671
spec 18639 17 18672
spec 18629 142 18673
mp 188 18674 3837
mp 18606 18675 3837
mp 18600 18676 3837
mp 17575 18617 18677
= 3396 183
imp 18679 89
all 18680
imp 18681 89
* 6 394
+ 18683 142
= 18684 549
+ 58 17
= 18686 549
imp 18687 4249
imp 18685 18688
imp 18682 18689
= 4477 313
imp 18691 89
all 18692
imp 18693 89
+ 18630 394
= 18695 720
+ 18633 127
= 18697 720
imp 18698 219
imp 18696 18699
imp 18694 18700
all 18701
= 4503 591
imp 18703 89
all 18704
imp 18705 89
+ 9312 542
= 18707 810
imp 18708 18647
imp 18706 18709
all 18710
all 18711
spec 18659 127 18670
spec 18712 5 18713
spec 18702 142 18714
spec 18690 17 18715
mp 18597 18716 3837
mp 18600 18717 3837
mp 18606 18718 3837
mp 18613 18678 18719
mp 18590 3837 18720
+ 18598 5
= 18599 18722
+ 1 142
= 18724 42
imp 18725 18590
= 10548 13
imp 18727 13986
all 18728
spec 46 127 3837
spec 18729 5 18730
spec 18726 18598 18731
= 18684 1
= 549 1
= 18623 18686
subst 2417 142 17 18720 12072
refl 18605
law 18737
subst 18735 17 142 18736 18738
= 1 18623
subst 18740 18605 542 3837 18738
subst 18734 18605 18722 18739 18741
subst 18733 542 18722 18742 3837
mp 18723 18732 18743
mp 1610 18721 18744
intro 18745
intro 18746
mp 18606 3837 3837
intro 18748
intro 18749
mp 18608 3837 18750
intro 18751
dne 18752
mp 18606 18747 18753
intro 18754
mp 188 3837 3837
intro 18756
intro 18757
mp 18608 3837 18758
intro 18759
dne 18760
mp 188 18755 18761
intro 18762
+ 1058 17
= 18764 549
imp 18765 89
imp 17908 18766
imp 18767 89
subst 18768 394 208 3837 3837
mp 18609 18763 18769
intro 18770
mp 18600 3837 3837
intro 18772
intro 18773
mp 18602 3837 18774
intro 18775
dne 18776
mp 18600 18771 18777
intro 18778
mp 18597 3837 3837
intro 18780
intro 18781
mp 18602 3837 18782
intro 18783
dne 18784
mp 18597 18779 18785
intro 18786
+ 10067 142
= 18788 549
imp 18789 89
imp 5526 18790
imp 18791 89
subst 18792 394 208 3837 3837
mp 18603 18787 18793
mp 18593 3837 18794
intro 18795
gen 18796
mp 13258 18589 18797
intro 18798
dne 18799
intro 18800
intro 18801
gen 18802
gen 18803
gen 18804
gen 18805
gen 18806
gen 18807
mp 2243 18568 18808
intro 18809
= 1992 142
imp 18811 89
imp 453 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
imp 259 18820
spec 2004 5 3837
spec 18821 1 18822
spec 4748 1 4749
mp 112 18824 4853
subst 206 0 1 3837 4754
mp 206 3837 18826
intro 18827
mp 4746 18825 18828
mp 259 18823 18829
imp 18227 89
imp 2231 89
all 18832
imp 18833 89
imp 389 18834
imp 18835 89
imp 12612 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
spec 18839 5 3837
imp 2191 18406
imp 2231 18311
all 18844
imp 18416 18337
all 18846
all 18847
spec 2202 127 3837
spec 18848 17 18849
spec 18845 5 18850
spec 18843 1 18851
mp 1996 18852 3837
mp 2198 18842 18853
intro 18854
mp 18841 3837 18855
intro 18856
gen 18857
mp 1998 3837 18858
intro 18859
dne 18860
mp 18831 3837 18861
intro 18862
gen 18863
mp 2001 18830 18864
intro 18865
dne 18866
mp 2210 3837 18867
intro 18868
* 5 0
+ 18870 1
= 18871 17
imp 18872 89
imp 409 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 259 18878
imp 18879 89
imp 1739 18880
imp 18881 89
spec 2208 0 3837
intro 4754
mp 1739 3837 18884
mp 259 10457 3837
mp 4745 18886 10464
intro 18887
dne 18888
intro 18889
mp 18879 18885 18890
intro 18891
mp 18882 18883 18892
intro 18893
mp 2210 3837 18894
intro 18895
mp 207 18869 18896
intro 18897
dne 18898
gen 18899
gen 18900
mp 2212 18810 18901
intro 18902
spec 5910 17 5911
imp 201 259
imp 1902 18905
spec 4455 208 4456
spec 18906 17 18907
spec 18578 1 18579
mp 112 18909 4853
mp 250 18908 18910
mp 1995 3837 17924
intro 18912
dne 18913
mp 453 18911 18914
mp 523 18904 18915
subst 2006 17 0 3837 9856
mp 13926 18916 18917
intro 18918
dne 18919
intro 18920
mp 1417 3837 18921
spec 2192 1 3837
mp 1996 18923 3837
intro 18924
intro 18925
mp 2195 18922 18926
intro 18927
intro 18928
gen 18929
gen 18930
gen 18931
gen 18932
mp 2203 18903 18933
intro 18934
+ 127 69
+ 0 70
= 18936 18937
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
spec 2090 1 3837
spec 2089 5 18945
+ 142 69
= 18947 18937
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
+ 142 70
= 18936 18955
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
+ 142 163
+ 394 268
= 18963 18964
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
+ 394 163
+ 17 268
= 18972 18973
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
= 18963 18973
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18980 18987
imp 18971 18988
+ 394 2124
= 18990 2135
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
= 18990 2126
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 2133 19004
imp 18997 19005
all 19006
spec 2122 1 3837
spec 2121 5 19008
spec 19007 17 19009
spec 18989 0 19010
+ 127 70
= 18947 19012
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
= 2080 18964
imp 19020 89
all 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 18980 19026
spec 2145 1 3837
spec 2144 17 19028
spec 19027 5 19029
= 70 394
imp 19031 89
all 19032
imp 19033 89
+ 394 12644
+ 17 1554
= 19035 19036
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 18980
imp 19034 19044
= 268 542
imp 19046 89
all 19047
imp 19048 89
+ 127 12942
+ 17 2861
= 19050 19051
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
imp 19058 2133
imp 19049 19059
all 19060
spec 2155 1 3837
spec 2154 127 19062
spec 19061 17 19063
spec 19045 5 19064
mp 2165 3837 3837
intro 19066
intro 19067
mp 2167 3837 19068
intro 19069
dne 19070
mp 527 3837 3837
intro 19072
intro 19073
mp 2164 19071 19074
intro 19075
dne 19076
mp 527 19065 19077
mp 2101 19078 3837
mp 19019 19030 19079
mp 18962 19011 19080
spec 2158 1 3837
spec 2157 17 19082
mp 2167 3837 17785
intro 19084
dne 19085
mp 446 19083 19086
mp 18954 19081 19087
mp 18944 18946 19088
mp 298 3837 19089
mp 527 3837 19077
imp 2416 446
imp 398 19092
all 19093
imp 19094 89
imp 19034 19095
imp 19096 89
imp 19097 89
imp 2489 19098
mp 19097 3837 3837
intro 19100
intro 19101
mp 19099 3837 19102
intro 19103
dne 19104
mp 19094 3837 3837
intro 19106
intro 19107
mp 19096 19105 19108
intro 19109
dne 19110
spec 19093 1 19111
+ 394 69
= 19113 18937
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
spec 2089 127 18945
= 19113 18955
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
+ 542 163
= 19129 18964
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
= 19129 18973
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
imp 18980 19143
imp 19136 19144
+ 549 2124
= 19146 2135
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
= 19146 2126
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
imp 2133 19160
imp 19153 19161
all 19162
spec 2121 127 19008
spec 19163 17 19164
spec 19145 0 19165
+ 394 70
= 18947 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
spec 19027 127 19029
= 18122 19051
imp 19176 89
all 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
imp 19182 18980
imp 12765 19183
= 268 549
imp 19185 89
all 19186
imp 19187 89
+ 127 12424
+ 17 2597
= 19189 19190
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
imp 19197 2133
imp 19188 19198
all 19199
spec 2154 142 19062
spec 19200 17 19201
spec 19184 127 19202
mp 398 19203 3837
+ 142 1554
= 19035 19205
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
+ 542 12942
= 19213 19051
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
+ 17 12942
+ 542 2861
= 19221 19222
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19220 19229
+ 17 12424
= 19231 18143
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
imp 19197 19238
all 19239
spec 2145 142 3837
spec 19240 127 19241
spec 19230 17 19242
mp 19212 19243 3837
mp 18119 19204 19244
mp 19174 19175 19245
mp 19128 19166 19246
mp 446 19083 3837
mp 18954 19247 19248
mp 19120 19121 19249
mp 527 19112 19250
mp 398 19251 3837
intro 19252
intro 19253
gen 19254
mp 2170 19091 19255
intro 19256
mp 2173 19090 19257
intro 19258
intro 19259
intro 19260
gen 19261
gen 19262
gen 19263
gen 19264
mp 2182 18935 19265
intro 19266
+ 0 1428
= 2125 19268
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
+ 17 18257
= 19276 2081
imp 19277 89
all 19278
imp 19279 89
spec 19273 0 3837
+ 5 18250
= 19282 18937
spec 19278 1 3837
= 19276 1
= 163 1
+ 0 163
= 1 19287
= 19287 1
+ 0 1379
spec 3 1379 3837
= 19287 2
refl 18937
law 19293
subst 19292 70 1379 15979 19294
subst 19289 19290 1379 19291 19295
subst 19288 18937 1379 19296 19294
subst 19286 1379 18937 19297 15979
subst 15978 70 5 3837 15981
subst 2232 70 18937 19298 19299
+ 5 0
add0 5
law 19302
= 19276 25
refl 19282
law 19305
subst 19304 18250 0 18266 19306
subst 19285 19301 5 19303 19307
subst 19285 5 18937 19300 19308
mp 19283 19284 19309
intro 19310
mp 19280 19281 19311
intro 19312
mp 19275 3837 19313
intro 19314
gen 19315
mp 926 3837 19316
intro 19317
dne 19318
intro 19319
gen 19320
gen 19321
mp 2159 19267 19322
intro 19323
+ 127 1554
= 18111 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
+ 142 2861
= 18122 19333
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
+ 542 12424
+ 394 2597
= 19341 19342
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
* 549 378
+ 394 19350
= 19351 19333
imp 19352 89
all 19353
imp 19354 89
spec 19347 69 3837
* 542 69
+ 142 19357
+ 127 13010
= 19358 19359
spec 19353 70 3837
= 19351 1
* 12863 5
+ 142 19363
* 12869 17
+ 394 19365
= 19366 1
+ 394 12863
= 19368 1
= 18111 1
+ 127 12878
* 12869 5
+ 142 19372
= 19373 1
* 1 12992
+ 19375 127
* 549 163
+ 142 19377
= 1 19378
= 19378 1
+ 127 19375
= 143 18724
spec 15 127 3837
spec 19382 19375 19383
= 19378 143
= 19377 1
* 542 1379
* 549 1758
= 19388 1
* 1 12863
* 5 12869
= 19391 59
spec 12542 17 12543
refl 19390
law 19394
subst 19392 12863 12992 19393 19395
* 12984 17
* 845 1
* 5 2861
= 19398 19399
spec 85 542 15372
spec 19400 17 19401
* 1554 17
* 12942 127
= 19404 1058
spec 12542 1 12543
refl 19403
law 19407
subst 19405 1554 12984 19406 19408
= 1 19404
spec 13415 1 13416
spec 13014 17 19411
subst 19410 19403 19387 19412 19408
subst 19389 19403 19397 19409 19413
subst 19389 19397 19390 19402 19414
subst 19389 19390 19375 19396 19415
= 19377 2861
refl 13010
law 19418
subst 19417 70 1379 15979 19419
subst 19386 19387 19375 19416 19420
refl 19359
law 19422
subst 19385 13010 19375 19421 19423
subst 19380 19381 19376 19384 19424
subst 19379 19359 19376 19425 19423
= 19373 143
= 19372 1
* 127 549
* 19429 5
= 19430 1
* 17 12984
* 127 845
= 19433 1
* 1379 542
spec 16317 542 16318
* 70 542
* 163 549
= 19438 12541
refl 19437
law 19440
subst 19439 70 1379 15979 19441
= 1 19438
spec 12998 542 16326
subst 19443 19437 19432 19444 19441
subst 19434 19437 19435 19442 19445
subst 19434 19435 19375 19436 19446
* 127 12942
= 19448 268
refl 12994
law 19450
subst 19449 1554 12984 19406 19451
* 19429 1
* 127 2861
= 19453 19454
spec 13317 542 13318
spec 19455 1 19456
subst 19431 12994 19432 19452 19457
subst 19431 19432 19375 19447 19458
= 19372 64
refl 12878
law 19461
subst 19460 12863 12992 19393 19462
subst 19428 12993 19375 19459 19463
refl 19371
law 19465
subst 19427 12878 19375 19464 19466
subst 19374 19381 19376 19384 19467
subst 19374 19376 19359 19426 19468
+ 142 64
= 18111 19470
= 1 12869
refl 12863
law 19473
subst 19472 12863 394 3837 19474
refl 2094
law 19476
subst 19471 394 12863 19475 19477
subst 19370 19371 19359 19469 19478
subst 19369 2094 19359 19479 3837
+ 394 1379
= 19366 19481
refl 19364
law 19483
subst 19482 12863 394 3837 19484
subst 19367 2093 19359 19480 19485
* 5 12992
+ 19487 142
= 1 19366
+ 142 19487
= 1344 10548
spec 15 142 3837
spec 19491 19487 19492
= 19366 1344
= 19365 1
* 12992 5
* 19429 17
= 19497 1
* 17 937
* 127 10048
= 19500 1
* 1949 542
= 16308 16331
spec 12999 17 13000
spec 19503 542 19504
* 69 542
* 378 549
= 19507 12541
refl 19506
law 19509
subst 19508 69 1949 15866 19510
= 1 19507
= 1235 16297
spec 13317 5 13318
spec 19513 542 19514
subst 19512 19506 19499 19515 19510
subst 19501 19506 19502 19511 19516
subst 19501 19502 19487 19505 19517
* 17 12644
* 127 13279
= 19520 268
refl 19519
law 19522
subst 19521 12644 937 13385 19523
spec 19455 5 19456
subst 19498 19519 19499 19524 19525
subst 19498 19499 19487 19518 19526
= 19365 1379
refl 19363
law 19529
subst 19528 12863 12992 19393 19530
subst 19495 19496 19487 19527 19531
subst 19494 19363 19487 19532 19484
subst 19367 19490 19488 19493 19533
subst 19489 19364 19488 19534 19484
= 19351 1344
= 19350 1
* 542 1949
* 549 2745
= 19539 1
* 5 12863
* 17 12869
= 19542 70
refl 19541
law 19544
subst 19543 12863 12992 19393 19545
* 937 17
spec 13399 17 13400
* 12644 17
* 13279 127
= 19550 1058
refl 19549
law 19552
subst 19551 12644 937 13385 19553
= 1 19550
spec 13411 17 13417
subst 19555 19549 19538 19556 19553
subst 19540 19549 19547 19554 19557
subst 19540 19547 19541 19548 19558
subst 19540 19541 19487 19546 19559
= 19350 2861
refl 19357
law 19562
subst 19561 69 1949 15866 19563
subst 19537 19538 19487 19560 19564
refl 19358
law 19566
subst 19536 19357 19487 19565 19567
subst 19362 19490 19488 19493 19568
subst 19362 19488 19364 19535 19569
subst 19362 19364 19359 19486 19570
mp 19360 19361 19571
intro 19572
mp 19355 19356 19573
intro 19574
mp 19349 3837 19575
intro 19576
gen 19577
mp 2097 3837 19578
intro 19579
dne 19580
mp 19340 3837 19581
intro 19582
gen 19583
mp 2100 3837 19584
intro 19585
dne 19586
mp 19332 3837 19587
intro 19588
gen 19589
mp 2149 3837 19590
intro 19591
dne 19592
intro 19593
intro 19594
gen 19595
gen 19596
gen 19597
gen 19598
mp 2156 19324 19599
intro 19600
spec 18117 1 3837
= 2126 2125
spec 18105 5 3837
+ 142 13060
= 1 19605
refl 2125
law 19607
subst 19606 2125 2126 3837 19608
mp 19603 19604 19609
intro 19610
mp 18107 19602 19611
intro 19612
mp 18119 3837 19613
intro 19614
gen 19615
mp 2129 3837 19616
intro 19617
dne 19618
mp 18110 3837 19619
intro 19620
gen 19621
mp 2132 3837 19622
intro 19623
dne 19624
intro 19625
gen 19626
gen 19627
gen 19628
mp 2146 19601 19629
intro 19630
= 19035 19325
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
all 19636
imp 19637 89
= 19213 19333
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
all 19643
imp 19644 89
+ 549 12424
= 19646 19342
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
+ 720 13329
+ 542 3274
= 19654 19655
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
* 720 148
+ 549 19663
= 19664 19342
imp 19665 89
all 19666
imp 19667 89
spec 19660 150 3837
* 549 150
+ 542 19670
* 549 25
+ 142 19672
= 19671 19673
spec 19666 25 3837
= 19664 1
+ 542 12869
+ 19677 12942
* 720 142
+ 549 19679
+ 19680 13368
= 19681 1
+ 394 13279
+ 19683 12942
+ 542 12801
+ 19685 13368
= 19686 1
+ 18122 13279
+ 542 13368
+ 19689 12801
= 19690 1
+ 19333 13279
+ 394 12424
+ 19693 12801
= 19694 1
+ 10048 142
+ 12541 19696
* 720 150
+ 394 19698
= 1 19699
= 19699 1
+ 12541 10048
+ 142 19702
+ 1012 10079
+ 394 19704
= 19705 1
+ 142 10048
+ 12541 19707
+ 394 10079
+ 1012 19709
+ 1012 1
= 19710 19711
spec 19491 10048 19492
refl 19708
law 19714
subst 19712 19707 19696 19713 19715
+ 394 19711
+ 1012 1344
= 19717 19718
+ 542 8
+ 5 1503
= 19720 19721
all 19722
spec 34 142 3837
spec 19723 12541 19724
spec 19719 10048 19725
subst 19706 19708 19697 19716 19726
= 19699 1344
= 19698 1
* 549 42
+ 5 127
* 720 19731
= 19732 1
+ 2861 13279
+ 12424 12801
= 19735 1
+ 12541 13279
+ 1012 12801
= 19738 19711
refl 19737
law 19740
subst 19739 13279 10048 13322 19741
+ 1 12801
= 19735 19743
spec 13305 1 13306
refl 19734
law 19746
subst 19744 2861 12541 19745 19747
subst 19736 19737 19702 19742 19748
* 720 8
+ 12424 2597
= 19750 19751
* 810 8
+ 13329 3274
= 19753 19754
all 19755
spec 74 549 3837
spec 19756 1 19757
spec 19752 17 19758
subst 19733 19734 19702 19749 19759
= 19698 2597
+ 1 127
= 128 19762
spec 15 17 3837
spec 19763 1 19764
refl 19672
law 19766
subst 19761 25 42 19765 19767
subst 19729 19730 19702 19760 19768
refl 19673
law 19770
subst 19728 19672 19702 19769 19771
subst 19701 19703 19697 19727 19772
subst 19700 19673 19697 19773 19771
+ 12541 142
+ 19775 10048
+ 1012 394
+ 19777 10079
= 19778 1
+ 19777 1
= 19780 19718
+ 13208 5
+ 19782 1
+ 13208 8
= 19783 19784
all 19785
spec 23 12541 3837
spec 19786 142 19787
spec 19781 10048 19788
subst 19779 19708 19697 19716 19789
+ 19775 13279
+ 19777 12801
= 19792 19780
refl 19791
law 19794
subst 19793 13279 10048 13322 19795
= 19694 19743
= 19693 1
+ 142 12541
spec 19491 12541 19492
= 19693 1344
refl 19333
law 19802
subst 19801 2861 12541 19745 19803
subst 19798 19799 19775 19800 19804
refl 19692
law 19806
subst 19797 19333 19775 19805 19807
subst 19695 19791 19776 19796 19808
subst 19695 19776 19697 19790 19809
subst 19695 19697 19673 19774 19810
= 19690 19743
refl 19688
law 19813
subst 19812 18122 19333 3837 19814
subst 19691 19692 19673 19811 19815
+ 10048 394
+ 845 19817
= 1 19690
+ 845 394
+ 19820 10048
+ 13186 542
+ 19822 10079
= 19823 1
+ 394 10048
+ 845 19825
+ 542 10079
+ 13186 19827
+ 13186 1
= 19828 19829
= 1503 10553
spec 15 394 3837
spec 19831 10048 19832
refl 19826
law 19834
subst 19830 19825 19817 19833 19835
+ 19822 1
+ 13186 1503
= 19837 19838
+ 10247 5
+ 19840 1
+ 10247 8
= 19841 19842
all 19843
spec 23 845 3837
spec 19844 394 19845
spec 19839 10048 19846
subst 19824 19826 19818 19836 19847
+ 19820 13279
+ 19822 12801
= 19850 19837
refl 19849
law 19852
subst 19851 13279 10048 13322 19853
= 19689 1
+ 394 845
spec 19831 845 19832
= 19689 1503
refl 18122
law 19859
subst 19858 12942 845 13371 19860
subst 19855 19856 19820 19857 19861
subst 19812 18122 19820 19862 19814
subst 19691 19849 19821 19854 19863
subst 19691 19821 19818 19848 19864
subst 19819 19688 19818 19865 19814
+ 19817 845
+ 10079 542
+ 19868 13186
= 19869 1
+ 10048 19820
+ 10079 19829
+ 10079 1
+ 13186 19873
= 19872 19874
+ 10121 8
+ 10121 1
+ 5 19877
= 19876 19878
all 19879
spec 34 10048 3837
spec 19880 845 19881
spec 19875 394 19882
+ 10048 19856
+ 542 13186
+ 10079 19885
= 19886 19873
refl 19884
law 19888
subst 19887 19856 19820 19857 19889
+ 19868 1
+ 10079 1503
= 19891 19892
+ 10121 5
+ 19894 1
= 19895 19876
all 19896
spec 23 10048 3837
spec 19897 394 19898
spec 19893 845 19899
subst 19870 19884 19871 19890 19900
subst 19870 19871 19818 19883 19901
+ 19817 12942
+ 19868 13368
= 19904 19891
refl 19903
law 19906
subst 19905 12942 845 13371 19907
+ 1 13368
= 19686 19909
= 19685 1
= 19685 1503
refl 19683
law 19913
subst 19912 13279 10048 13322 19914
subst 19911 19825 19817 19833 19915
refl 19684
law 19917
subst 19910 19683 19817 19916 19918
subst 19687 19903 19867 19908 19919
subst 19687 19867 19818 19902 19920
subst 19687 19818 19688 19866 19921
subst 19687 19688 19673 19816 19922
= 19681 19909
refl 19678
law 19925
subst 19924 19677 19683 3837 19926
subst 19682 19684 19673 19923 19927
+ 19429 542
+ 845 19929
= 1 19681
+ 19929 845
* 142 720
+ 19933 549
+ 19934 13186
= 19935 1
+ 845 542
+ 19429 19937
+ 19933 19829
+ 19933 1
+ 13186 19940
= 19939 19941
* 394 810
+ 19943 8
+ 19943 1
+ 5 19945
= 19944 19946
all 19947
spec 34 19429 3837
spec 19948 845 19949
spec 19942 542 19950
+ 542 845
+ 19429 19952
+ 549 13186
+ 19933 19954
= 19955 19940
spec 10566 845 10567
refl 19953
law 19958
subst 19956 19952 19937 19957 19959
+ 19934 1
+ 19933 2816
= 19961 19962
+ 19943 5
+ 19964 1
= 19965 19944
all 19966
spec 23 19429 3837
spec 19967 542 19968
spec 19963 845 19969
subst 19936 19953 19938 19960 19970
subst 19936 19938 19930 19951 19971
+ 19929 12942
+ 19934 13368
= 19974 19961
refl 19973
law 19976
subst 19975 12942 845 13371 19977
= 19680 1
+ 542 19429
spec 10566 19429 10567
= 19680 2816
spec 13305 127 13306
refl 19677
law 19984
subst 19982 12869 19429 19983 19985
subst 19979 19980 19929 19981 19986
subst 19924 19677 19929 19987 19926
subst 19682 19973 19932 19978 19988
subst 19682 19932 19930 19972 19989
subst 19931 19678 19930 19990 19926
+ 845 19429
+ 542 19992
+ 13186 19933
+ 549 19994
= 19995 1
+ 845 19980
+ 549 19933
+ 13186 19998
= 19999 19829
refl 19997
law 20001
subst 20000 19980 19929 19981 20002
+ 549 19829
+ 13186 2816
= 20004 20005
+ 720 8
+ 5 2546
= 20007 20008
all 20009
spec 34 542 3837
spec 20010 845 20011
spec 20006 19429 20012
subst 19996 19997 19930 20003 20013
= 19664 2816
= 19663 1
* 549 19731
+ 17 142
* 720 20018
= 20019 1
+ 12942 12869
+ 13368 19679
= 20022 1
+ 845 12869
+ 13186 19679
= 20025 19829
refl 20024
law 20027
subst 20026 12869 19429 19983 20028
+ 1 19679
= 20022 20030
refl 20021
law 20032
subst 20031 12942 845 13371 20033
subst 20023 20024 19992 20029 20034
* 720 25
+ 13368 2597
= 20036 20037
spec 19756 5 19757
spec 20038 127 20039
subst 20020 20021 19992 20035 20040
= 19663 2597
spec 19382 5 19383
refl 19670
law 20044
subst 20042 150 19731 20043 20045
subst 20016 20017 19992 20041 20046
refl 19671
law 20048
subst 20015 19670 19992 20047 20049
subst 19676 19993 19930 20014 20050
subst 19676 19930 19678 19991 20051
subst 19676 19678 19673 19928 20052
mp 19674 19675 20053
intro 20054
mp 19668 19669 20055
intro 20056
mp 19662 3837 20057
intro 20058
gen 20059
mp 19336 3837 20060
intro 20061
dne 20062
mp 19653 3837 20063
intro 20064
gen 20065
mp 19339 3837 20066
intro 20067
dne 20068
mp 19645 3837 20069
intro 20070
gen 20071
mp 2097 3837 20072
intro 20073
dne 20074
mp 19638 3837 20075
intro 20076
gen 20077
mp 2100 3837 20078
intro 20079
dne 20080
intro 20081
intro 20082
gen 20083
gen 20084
gen 20085
gen 20086
mp 2123 19631 20087
intro 20088
+ 127 161
= 1428 20090
imp 20091 89
all 20092
imp 20093 89
= 1428 161
imp 20095 89
all 20096
imp 20097 89
+ 142 5
= 1283 20099
imp 20100 89
all 20101
imp 20102 89
imp 20103 17203
imp 1287 20104
= 1554 18
imp 20106 89
all 20107
imp 20108 89
imp 20109 5439
imp 1597 20110
all 20111
spec 2078 127 3837
spec 20112 17 20113
spec 20105 163 20114
= 163 163
spec 20096 5 3837
mp 20116 20117 13879
intro 20118
mp 20098 20115 20119
= 268 2080
spec 20092 1 3837
= 2124 1
= 1 20090
refl 2080
law 20125
subst 20124 2080 2081 3837 20126
+ 0 2124
= 1 20128
= 20128 1
+ 0 1058
spec 3 1058 3837
= 20128 2
refl 2081
law 20134
subst 20133 268 1058 13859 20135
subst 20130 20131 1058 20132 20136
subst 20129 2081 1058 20137 20135
subst 20123 1058 2081 20138 13859
subst 20123 2081 2080 20127 20139
mp 20121 20122 20140
intro 20141
mp 20094 20120 20142
mp 2150 3837 20143
intro 20144
gen 20145
mp 2084 3837 20146
intro 20147
dne 20148
mp 272 3837 20149
intro 20150
gen 20151
mp 2087 3837 20152
intro 20153
dne 20154
intro 20155
gen 20156
gen 20157
mp 2091 20089 20158
intro 20159
+ 5 17
= 268 20161
imp 20162 89
all 20163
imp 20164 89
= 1428 18
imp 20166 89
all 20167
imp 20168 89
imp 20169 1432
imp 1685 20170
= 1283 18
imp 20172 89
all 20173
imp 20174 89
imp 20175 1287
imp 1391 20176
all 20177
spec 2073 17 3837
spec 20178 1 20179
spec 20171 5 20180
mp 931 20181 3837
spec 18370 1 18371
subst 1432 8 13 20183 3837
mp 20165 20182 20184
intro 20185
intro 20186
gen 20187
gen 20188
gen 20189
mp 2079 20160 20190
intro 20191
= 1428 2914
imp 20193 89
all 20194
+ 14260 1
= 20196 142
imp 20197 89
all 20198
imp 20199 89
spec 102 142 3837
subst 1597 0 17 18917 20201
intro 20202
= 128 0
imp 20204 89
all 20205
imp 20206 89
spec 1980 17 3837
+ 127 142
+ 20209 1
+ 0 142
= 20210 20211
imp 20212 89
all 20213
imp 20214 89
+ 20099 1
+ 0 5
= 20216 20217
imp 20218 89
all 20219
imp 20220 89
= 143 0
imp 20222 89
all 20223
imp 20224 89
imp 20221 20225
+ 505 1
= 20227 18
imp 20228 89
all 20229
imp 20230 89
imp 20231 5490
all 20232
spec 181 17 3837
spec 20233 0 20234
spec 20226 127 20235
= 20196 20211
imp 20237 89
all 20238
imp 20239 89
= 20210 14260
imp 20241 89
all 20242
imp 20243 89
+ 142 394
+ 20245 1
= 20246 10545
imp 20247 89
all 20248
imp 20249 89
+ 10545 1
= 20251 5
imp 20252 89
all 20253
imp 20254 89
= 20246 5
imp 20256 89
all 20257
imp 20258 89
imp 20255 20259
imp 20250 20260
+ 0 127
+ 10546 1
= 20263 17
imp 20264 89
all 20265
imp 20266 89
= 20263 5
imp 20268 89
all 20269
imp 20270 89
imp 123 20271
imp 20267 20272
all 20273
+ 17 127
spec 140 20275 3837
spec 20274 2914 20276
spec 20261 20262 20277
= 20275 2914
= 20209 1
imp 20280 20259
spec 125 20275 3837
spec 20281 2914 20282
spec 19382 17 19383
refl 2914
law 20285
subst 14261 2914 20275 20284 20286
mp 20279 20283 20287
mp 20244 20278 20288
= 143 20211
imp 20290 89
all 20291
imp 20292 89
= 20251 394
imp 20294 89
all 20295
imp 20296 89
imp 5494 20255
imp 20297 20298
+ 10561 1
= 20300 17
imp 20301 89
all 20302
imp 20303 89
= 20300 5
imp 20305 89
all 20306
imp 20307 89
imp 123 20308
imp 20304 20309
all 20310
spec 140 2914 3837
spec 20311 127 20312
spec 20299 20262 20313
mp 20200 20314 3837
= 127 20262
imp 5521 5494
spec 125 127 3837
spec 20317 20262 20318
= 1 20211
spec 3 127 3837
refl 20262
law 20322
subst 20320 20262 127 20321 20323
mp 20316 20319 20324
mp 20293 20315 20325
mp 20240 20289 20326
mp 20215 20236 20327
mp 20207 20208 20328
mp 1233 20203 20329
intro 20330
all 13746
imp 20332 89
= 20196 2092
imp 20334 89
all 20335
imp 20336 89
= 20251 12863
imp 20338 89
all 20339
imp 20340 89
= 13758 5
imp 20342 89
all 20343
imp 20344 89
imp 20345 20255
imp 20341 20346
spec 20311 1428 20312
spec 20347 127 20348
= 2914 1428
= 14260 1
imp 20351 20255
spec 125 2914 3837
spec 20352 1428 20353
= 1 2092
refl 1428
law 20356
subst 20355 1428 2914 3837 20357
mp 20350 20354 20358
mp 20337 20349 20359
all 13822
imp 20361 89
= 12626 13060
imp 20363 89
all 20364
imp 20365 89
= 13758 13065
imp 20367 89
all 20368
imp 20369 89
+ 13065 1
= 20371 5
imp 20372 89
all 20373
imp 20374 89
imp 20375 20345
imp 20370 20376
+ 12869 1
= 20378 17
imp 20379 89
all 20380
imp 20381 89
= 20378 5
imp 20383 89
all 20384
imp 20385 89
imp 123 20386
imp 20382 20387
all 20388
spec 140 1428 3837
spec 20389 2124 20390
spec 20377 127 20391
= 1344 394
imp 20393 89
all 20394
imp 20395 89
= 1503 542
imp 20397 89
all 20398
imp 20399 89
= 13758 12644
imp 20401 89
all 20402
imp 20403 89
imp 123 20404
imp 20400 20405
= 2816 549
imp 20407 89
all 20408
imp 20409 89
+ 13279 1
= 20411 12942
imp 20412 89
all 20413
imp 20414 89
imp 123 20415
imp 20410 20416
all 20417
= 2546 127
imp 20419 89
all 20420
imp 20421 89
+ 13368 1
= 20423 163
imp 20424 89
all 20425
imp 20426 89
imp 123 20427
imp 20422 20428
all 20429
all 20430
spec 172 142 3837
spec 20431 142 20432
spec 20418 1 20433
spec 20406 5 20434
mp 20396 20435 16955
imp 302 294
spec 221 5 3837
spec 20437 1 20438
mp 215 20439 3837
mp 219 20436 20440
mp 20366 20392 20441
= 13060 1
imp 20443 20375
spec 125 2124 3837
spec 20444 127 20445
mp 13261 20446 3837
mp 20362 20442 20447
mp 20333 20360 20448
mp 20200 20331 20449
mp 12690 3837 20450
intro 20451
= 1554 142
imp 20453 89
all 20454
imp 20455 89
spec 20454 1 3837
= 18103 14260
+ 1 12644
= 20459 18724
= 12644 142
imp 20460 20461
+ 1 13279
= 20463 13
= 13279 5
imp 20464 20465
all 20466
spec 46 1283 3837
spec 20467 127 20468
spec 20462 142 20469
= 19035 1
+ 13060 1283
+ 13065 12644
= 20473 1
* 394 25
* 542 150
= 20476 1
= 20476 1554
refl 20475
law 20479
subst 20478 25 5 3837 20480
subst 20477 2092 14260 3837 20481
= 1 20476
* 542 128
+ 13065 1554
= 20484 20485
* 549 8
+ 12942 2861
= 20487 20488
all 20489
spec 74 394 3837
spec 20490 17 20491
spec 20486 1 20492
subst 20483 20475 20472 20493 20480
subst 20474 20475 14260 20482 20494
= 19035 20459
= 1 13065
refl 13060
law 20498
subst 20497 13060 142 3837 20499
refl 18103
law 20501
subst 20496 142 13060 20500 20502
subst 20471 20472 14260 20495 20503
mp 20458 20470 20504
mp 12687 20457 20505
intro 20506
mp 20456 3837 20507
intro 20508
gen 20509
mp 122 3837 20510
intro 20511
dne 20512
mp 12690 3837 20513
intro 20514
mp 215 20452 20515
intro 20516
dne 20517
mp 12690 3837 20518
intro 20519
gen 20520
mp 20195 3837 20521
intro 20522
dne 20523
mp 1685 3837 20524
intro 20525
gen 20526
mp 271 3837 20527
intro 20528
dne 20529
intro 20530
intro 20531
gen 20532
gen 20533
gen 20534
mp 2074 20192 20535
intro 20536
mp 2049 3837 3837
intro 20538
intro 20539
mp 2051 3837 20540
intro 20541
dne 20542
mp 298 3837 3837
intro 20544
intro 20545
mp 2048 20543 20546
intro 20547
dne 20548
mp 298 3837 20549
mp 446 3837 17788
gen 17115
mp 2055 20551 20552
intro 20553
mp 2058 20550 20554
intro 20555
intro 20556
gen 20557
gen 20558
gen 20559
mp 2065 20537 20560
intro 20561
imp 2019 89
all 20563
imp 20564 89
imp 18298 89
all 20566
imp 20567 89
spec 20566 1 3837
imp 2191 18298
imp 2231 18323
all 20571
imp 18416 18349
all 20573
all 20574
spec 2023 127 3837
spec 20575 17 20576
spec 20572 5 20577
spec 20570 1 20578
mp 1996 20579 3837
mp 2019 20569 20580
intro 20581
mp 20568 3837 20582
intro 20583
gen 20584
mp 1998 3837 20585
intro 20586
dne 20587
mp 20565 3837 20588
intro 20589
gen 20590
mp 2001 18830 20591
intro 20592
dne 20593
mp 2041 3837 20594
intro 20595
= 5 5
imp 206 20597
+ 59 17
= 20599 17
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
imp 201 20604
imp 20605 89
imp 259 20606
imp 20607 89
imp 20598 20608
imp 20609 89
spec 2039 5 3837
intro 4851
mp 20598 3837 20612
mp 20607 20613 18890
intro 20614
mp 20610 20611 20615
intro 20616
mp 2041 3837 20617
intro 20618
mp 207 20596 20619
intro 20620
dne 20621
gen 20622
gen 20623
mp 2043 20562 20624
intro 20625
mp 2007 3837 18921
mp 453 3837 18914
spec 2010 5 3837
mp 1995 3837 18431
intro 20630
dne 20631
mp 1993 20629 20632
intro 20633
mp 2012 20628 20634
intro 20635
intro 20636
mp 2016 20627 20637
intro 20638
intro 20639
gen 20640
gen 20641
gen 20642
gen 20643
mp 2024 20626 20644
intro 20645
spec 367 1 3837
mp 259 20647 3837
imp 3103 89
all 20649
imp 20650 89
imp 18230 89
all 20652
imp 20653 89
subst 2025 5 208 3837 4851
= 7 183
imp 20656 89
all 20657
imp 20658 89
+ 18633 5
= 20660 142
imp 20661 89
all 20662
imp 20663 89
imp 20664 89
imp 20659 20665
imp 20666 89
imp 20667 89
all 20668
spec 330 1 3837
spec 329 17 20670
+ 9312 1
= 20672 394
imp 20673 89
imp 17896 20674
imp 20675 89
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
= 7 593
imp 20683 89
all 20684
imp 20685 89
+ 598 1
= 20687 542
imp 20688 89
imp 20686 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
spec 20695 1 3837
imp 616 20662
imp 20699 89
spec 20677 5 3837
mp 616 3837 3837
mp 20661 20702 3837
intro 20703
mp 20700 20701 20704
intro 20705
mp 20679 20698 20706
intro 20707
mp 20697 3837 20708
intro 20709
gen 20710
mp 20663 3837 20711
intro 20712
dne 20713
intro 20714
mp 20664 3837 3837
intro 20716
intro 20717
mp 20666 3837 20718
intro 20719
dne 20720
mp 20664 20715 20721
intro 20722
mp 20659 3837 3837
intro 20724
intro 20725
mp 20666 3837 20726
intro 20727
dne 20728
mp 20659 20723 20729
intro 20730
mp 20667 20731 3837
mp 20682 3837 20732
intro 20733
gen 20734
mp 20669 20671 20735
intro 20736
dne 20737
subst 20654 208 5 20655 20738
mp 20651 3837 20739
intro 20740
gen 20741
mp 211 20648 20742
intro 20743
dne 20744
intro 20745
gen 20746
gen 20747
mp 2005 20646 20748
intro 20749
mp 102 3837 16272
spec 92 1 3837
mp 92 3837 20752
intro 3837
intro 20754
gen 20755
mp 1984 20753 20756
intro 20757
mp 1987 20751 20758
intro 20759
gen 20760
mp 1991 20750 20761
intro 20762
spec 228 0 3881
mp 1948 20764 3837
mp 112 20765 4853
intro 20766
gen 20767
mp 1981 20763 20768
intro 20769
imp 1651 89
spec 213 1 3837
mp 207 20772 3837
imp 3458 89
all 20774
imp 20775 89
= 695 937
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
imp 294 20781
imp 20782 89
imp 20783 89
imp 3537 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 255 20789
imp 1248 20790
imp 20791 89
imp 1784 20792
imp 20793 89
imp 20794 89
imp 3523 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
= 1908 937
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
imp 1906 20805
imp 20806 89
imp 20807 89
imp 3537 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 1902 20813
imp 1248 20814
imp 20815 89
imp 1898 20816
imp 20817 89
imp 20818 89
imp 3523 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
spec 1934 17 3837
imp 1466 89
imp 665 89
imp 20827 2186
spec 589 17 3837
spec 20828 51 20829
mp 20826 20830 3837
mp 1480 20825 20831
spec 20824 1 20832
subst 20800 208 5 20655 20833
mp 20776 3837 20834
intro 20835
gen 20836
mp 211 20773 20837
intro 20838
dne 20839
mp 1977 3837 20840
intro 20841
spec 1975 0 3837
imp 1466 1468
imp 767 1027
all 20845
all 20846
imp 20847 968
imp 20848 89
imp 20849 89
imp 763 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 20858 1874
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 259 20863
imp 1480 20864
imp 20865 89
imp 1739 20866
imp 20867 89
imp 20868 89
imp 20844 20869
imp 20870 89
spec 1970 5 3837
subst 20871 0 1 10464 20872
mp 1779 20843 20873
intro 20874
mp 1977 3837 20875
intro 20876
mp 207 20842 20877
intro 20878
dne 20879
mp 1977 3837 20880
intro 20881
imp 1466 20871
spec 1973 5 3837
spec 20883 1 20884
mp 1651 20885 3837
mp 1779 20843 20886
intro 20887
mp 1977 3837 20888
intro 20889
mp 20771 20882 20890
intro 20891
dne 20892
gen 20893
gen 20894
mp 1979 20770 20895
intro 20896
mp 1738 3837 18884
imp 136 1896
imp 1480 20899
spec 15120 5 15121
spec 20900 51 20901
mp 1743 20902 3837
mp 1651 20903 3837
mp 15110 15111 20904
intro 20905
dne 20906
intro 20907
intro 20908
mp 1773 18885 20909
intro 20910
mp 1776 20898 20911
intro 20912
intro 20913
gen 20914
gen 20915
mp 1974 20897 20916
intro 20917
mp 1940 3837 18884
mp 1941 3837 18884
= 2 0
imp 20921 89
all 20922
imp 20923 89
imp 112 259
imp 1945 20925
spec 4455 0 4456
spec 20926 0 20927
mp 1945 20928 3837
spec 107 0 3837
mp 20924 20929 20930
mp 1945 5386 20931
intro 20932
dne 20933
intro 20934
intro 20935
mp 1964 20920 20936
intro 20937
mp 1967 20919 20938
intro 20939
gen 20940
mp 1971 20918 20941
intro 20942
s 6
= 20944 0
imp 20945 206
= 246 771
imp 20947 89
all 20948
imp 20949 89
= 8 1907
imp 20951 89
all 20952
imp 20953 89
s 1907
+ 20955 1
= 20956 1799
imp 20957 89
all 20958
imp 20959 89
imp 20960 89
imp 20954 20961
imp 20962 89
imp 20963 89
imp 1798 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
imp 20950 20969
imp 1480 20970
imp 20971 89
imp 20946 20972
imp 20973 89
imp 20974 89
imp 1783 20975
imp 20976 89
imp 20977 89
all 20978
imp 20979 89
imp 1932 20980
all 20981
imp 1655 206
= 748 1758
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
imp 1939 20988
imp 20989 89
imp 20990 89
imp 875 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
imp 5909 20996
imp 1743 20997
imp 20998 89
imp 20983 20999
imp 21000 89
imp 21001 89
imp 3485 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
ind 1932
imp 1655 1468
= 748 1949
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
imp 1939 21014
imp 21015 89
imp 21016 89
imp 979 21017
imp 21018 89
imp 21019 89
all 21020
imp 21021 89
imp 5909 21022
imp 1896 21023
imp 21024 89
imp 21009 21025
imp 21026 89
imp 21027 89
imp 1940 21028
imp 21029 89
spec 21005 0 3837
spec 1781 1 3837
spec 1780 51 21032
mp 1896 21033 3837
mp 21030 21031 21034
intro 21035
mp 21007 21008 21036
= 771 0
imp 21038 206
= 246 1907
imp 21040 89
all 21041
imp 21042 89
= 8 887
imp 21044 89
all 21045
imp 21046 89
s 887
+ 21048 1
= 21049 768
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 21047 21054
imp 21055 89
imp 21056 89
imp 1129 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21043 21062
imp 1427 21063
imp 21064 89
imp 21039 21065
imp 21066 89
imp 21067 89
imp 3445 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
imp 6096 206
= 8 591
imp 21075 89
all 21076
imp 21077 89
+ 887 1
= 21079 768
imp 21080 89
all 21081
imp 21082 89
imp 21083 89
imp 21078 21084
imp 21085 89
imp 21086 89
imp 1129 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
imp 6116 21092
imp 1427 21093
imp 21094 89
imp 21074 21095
imp 21096 89
imp 21097 89
imp 3445 21098
imp 21099 89
imp 21100 21092
imp 6116 21101
imp 1427 21102
imp 20797 20789
imp 255 21104
imp 1248 21105
all 21106
spec 1825 17 3837
spec 21107 6 21108
spec 21103 1 21109
mp 1480 21110 3837
spec 250 5 3837
mp 1902 21111 21112
mp 1929 21113 3837
= 1907 0
imp 21115 206
= 246 887
imp 21117 89
all 21118
imp 21119 89
= 8 5645
imp 21121 89
all 21122
imp 21123 89
s 5645
+ 21125 1
= 21126 937
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
imp 21124 21131
imp 21132 89
imp 21133 89
imp 3537 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21120 21139
imp 1248 21140
imp 21141 89
imp 21116 21142
imp 21143 89
imp 21144 89
imp 3523 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 1414 1897
imp 21038 1897
= 184 1296
imp 21153 89
all 21154
imp 21155 89
imp 21156 1115
all 21157
all 21158
* 5645 5
s 21160
= 695 21161
imp 21162 89
all 21163
imp 21164 89
* 1 21161
+ 21166 127
= 17 21167
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
imp 21165 21172
imp 21173 89
imp 21174 89
imp 21159 21175
imp 21176 89
imp 21177 89
imp 763 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
all 21184
imp 21185 89
imp 21186 21057
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
imp 21043 21191
imp 1427 21192
imp 21193 89
imp 21152 21194
imp 21195 89
imp 21196 89
imp 21151 21197
imp 21198 89
spec 21148 6 3837
imp 1348 6096
imp 206 6096
= 695 10084
imp 21203 89
all 21204
imp 21205 89
+ 10089 127
= 17 21207
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
imp 21206 21212
imp 21213 89
imp 21214 89
imp 10078 21215
imp 21216 89
imp 21217 89
imp 763 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
= 184 937
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
imp 219 21231
imp 21232 89
imp 21233 89
imp 21226 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
imp 259 21239
imp 1248 21240
imp 21241 89
imp 21202 21242
imp 21243 89
imp 21244 89
imp 21201 21245
imp 21246 89
+ 1799 1
= 21248 1907
imp 21249 89
all 21250
imp 21251 89
+ 2735 1
= 21253 5
imp 21254 89
all 21255
imp 21256 89
= 8 2735
imp 21258 89
all 21259
imp 21260 89
= 1799 1
imp 21261 21262
imp 21257 21263
spec 229 1058 3837
spec 21264 771 21265
= 21049 5
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
imp 21271 21047
spec 1829 771 3837
spec 21272 1058 21273
mp 20961 21274 3837
mp 21252 21266 21275
mp 1912 21276 3837
imp 880 1027
all 21278
all 21279
s 13283
+ 21281 1
= 21282 889
imp 21283 89
all 21284
imp 21285 89
+ 894 13283
= 17 21287
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
imp 21286 21292
imp 21293 89
imp 21294 89
imp 21280 21295
imp 21296 89
imp 21297 89
imp 763 21298
imp 21299 89
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
all 21304
imp 21305 89
imp 21186 21247
imp 1248 21307
imp 1586 9101
imp 21309 89
imp 21310 89
all 21311
imp 21312 89
imp 259 21313
imp 1552 21314
imp 21315 89
imp 1866 21316
imp 21317 89
imp 21318 89
imp 1571 21319
imp 21320 89
imp 3537 21321
imp 1552 21322
all 21323
spec 1891 127 3837
spec 21324 6 21325
spec 21308 1058 21326
mp 1427 21327 3837
s 19429
+ 21329 1
= 21330 21161
imp 21331 89
all 21332
imp 21333 89
+ 21166 19429
= 17 21335
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 21334 21340
imp 21341 89
imp 21342 89
imp 21159 21343
imp 21344 89
imp 21345 89
imp 763 21346
imp 21347 89
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 1224 21354
imp 880 1265
all 21356
all 21357
= 10081 889
imp 21359 89
all 21360
imp 21361 89
+ 894 10079
= 17 21363
imp 21364 89
all 21365
imp 21366 89
imp 21367 89
imp 21362 21368
imp 21369 89
imp 21370 89
imp 21358 21371
imp 21372 89
imp 21373 89
imp 763 21374
imp 21375 89
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 3537 21382
all 21383
spec 917 127 3837
spec 21384 5 21385
spec 21355 1 21386
mp 1798 21387 3837
mp 21306 21328 21388
subst 21247 1058 771 21277 21389
mp 21199 21200 21390
intro 21391
mp 21150 3837 21392
intro 21393
imp 21038 1415
imp 1224 21057
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
imp 21043 21400
imp 1427 21401
imp 21402 89
imp 21395 21403
imp 21404 89
imp 21405 89
imp 1416 21406
imp 21407 89
spec 21148 5 3837
imp 21115 1233
imp 1378 21134
imp 21411 89
imp 21412 89
all 21413
imp 21414 89
imp 21120 21415
imp 1248 21416
imp 21417 89
imp 21410 21418
imp 21419 89
imp 21420 89
imp 1349 21421
imp 21422 89
imp 21053 21423
imp 21047 21424
imp 1224 21425
imp 21120 21426
imp 1248 21427
= 246 5645
imp 21429 89
all 21430
imp 21431 89
= 887 0
imp 21433 1415
= 8 10082
imp 21435 89
all 21436
imp 21437 89
s 10082
+ 21439 1
= 21440 845
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
imp 21438 21445
imp 21446 89
imp 21447 89
imp 1586 21448
imp 21449 89
imp 21450 89
all 21451
imp 21452 89
imp 21432 21453
imp 1552 21454
imp 21455 89
imp 21434 21456
imp 21457 89
imp 21458 89
imp 1571 21459
imp 21460 89
imp 21130 21461
imp 21124 21462
imp 3537 21463
imp 21432 21464
imp 1552 21465
all 21466
= 695 845
imp 21468 89
all 21469
imp 21470 89
= 592 1012
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
imp 393 21476
imp 21477 89
imp 21478 89
imp 3050 21479
imp 21480 89
imp 21481 89
all 21482
imp 21483 89
imp 523 21484
imp 2511 21485
imp 21486 89
imp 1417 21487
imp 21488 89
imp 21489 89
imp 3036 21490
imp 21491 89
imp 21471 21492
imp 294 21493
imp 3659 21494
imp 523 21495
imp 2511 21496
all 21497
all 21498
spec 1859 127 3837
spec 21499 771 21500
spec 21467 5 21501
spec 21428 1 21502
mp 1427 21503 3837
spec 250 183 3837
mp 21043 21504 21505
mp 1798 21506 3837
= 695 1907
imp 21508 89
all 21509
imp 21510 89
= 25 591
imp 21512 89
all 21513
imp 21514 89
imp 3425 123
imp 21515 21516
spec 139 183 8851
spec 21517 771 21518
mp 1906 21519 3837
spec 117 183 3837
mp 21511 21520 21521
mp 20954 21507 21522
mp 20960 21523 3837
mp 21408 21409 21524
intro 21525
mp 21150 3837 21526
intro 21527
mp 20961 21394 21528
intro 21529
dne 21530
intro 21531
mp 1912 3837 3837
intro 21533
intro 21534
mp 1914 3837 21535
intro 21536
dne 21537
mp 1912 21532 21538
intro 21539
mp 1906 3837 3837
intro 21541
intro 21542
mp 1914 3837 21543
intro 21544
dne 21545
mp 1906 21540 21546
intro 21547
mp 1915 3837 3837
intro 21549
intro 21550
mp 1917 3837 21551
intro 21552
dne 21553
mp 1915 21548 21554
intro 21555
mp 1798 3837 3837
intro 21557
intro 21558
mp 1917 3837 21559
intro 21560
dne 21561
mp 1798 21556 21562
intro 21563
mp 1918 21564 3837
mp 21150 3837 21565
intro 21566
gen 21567
mp 1920 21114 21568
intro 21569
dne 21570
mp 21073 3837 21571
intro 21572
gen 21573
mp 1931 3837 21574
intro 21575
dne 21576
intro 21577
gen 21578
mp 20982 21037 21579
intro 21580
gen 21581
mp 1935 20943 21582
intro 21583
= 7 1758
imp 21585 89
all 21586
imp 21587 89
imp 1414 1233
= 695 768
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
imp 294 21594
imp 21595 89
imp 21596 89
imp 17742 21597
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 255 21602
imp 1427 21603
imp 21604 89
imp 5966 21605
imp 21606 89
imp 21607 89
imp 21589 21608
imp 21609 89
imp 1870 21610
imp 219 21611
imp 1057 21612
imp 255 21613
imp 1427 21614
imp 1279 3545
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
imp 523 21620
imp 1248 21621
imp 21622 89
imp 1417 21623
imp 21624 89
imp 21625 89
imp 2316 21626
imp 21627 89
imp 21593 21628
imp 294 21629
imp 1129 21630
imp 523 21631
imp 1248 21632
all 21633
imp 1586 3667
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 523 21639
imp 1552 21640
imp 21641 89
imp 1417 21642
imp 21643 89
imp 21644 89
imp 1571 21645
imp 21646 89
imp 20780 21647
imp 294 21648
imp 3537 21649
imp 523 21650
imp 1552 21651
all 21652
all 21653
spec 1859 17 3837
spec 21654 1 21655
spec 21634 5 21656
spec 21615 1 21657
mp 1480 21658 3837
imp 1057 259
imp 1129 259
all 21661
spec 1864 17 3837
spec 4452 17 4457
mp 4450 21664 4459
mp 1480 21665 3837
mp 523 21663 21666
spec 21662 5 21667
spec 21660 1 21668
mp 875 21669 3837
mp 259 21659 21670
mp 875 21671 3837
spec 107 1 3837
mp 107 21672 21673
+ 750 1
= 21675 1758
imp 21676 89
all 21677
imp 21678 89
= 7 750
imp 21680 89
all 21681
imp 21682 89
* 51 17
s 21684
= 184 21685
imp 21686 89
all 21687
imp 21688 89
+ 21685 1
= 21690 5
imp 21691 89
all 21692
imp 21693 89
imp 21694 201
imp 21689 21695
s 55
spec 17911 21697 17912
spec 21696 1379 21698
= 208 21697
= 6 1
imp 21701 201
spec 125 208 3837
spec 21702 21697 21703
= 1 750
= 750 1
+ 1 51
spec 15 1 3837
spec 14 51 21708
+ 5 51
= 1 21710
= 21710 1
s 13866
s 19301
= 21714 208
add0 1
law 21716
refl 21713
law 21718
subst 21715 13866 1 21717 21719
addS 1 0
law 21721
subst 21712 21713 208 21720 21722
refl 21707
law 21724
subst 21711 21707 208 21723 21725
= 750 208
spec 56 1 3837
refl 21697
law 21729
subst 21727 55 1 21728 21730
subst 21706 208 21707 21726 21731
subst 21706 21707 246 21709 21732
subst 21705 21697 246 21733 21730
subst 21701 21707 246 21709 21726
subst 21701 246 21697 21734 21735
mp 21700 21704 21736
mp 21683 21699 21737
= 3096 1758
imp 21739 89
all 21740
imp 21741 89
= 21675 163
imp 21743 89
all 21744
imp 21745 89
= 21690 161
imp 21747 89
all 21748
imp 21749 89
= 162 5
imp 21751 89
all 21752
imp 21753 89
imp 21754 21694
imp 21750 21755
* 51 127
s 21757
+ 21758 1
= 21759 17
imp 21760 89
all 21761
imp 21762 89
= 21759 5
imp 21764 89
all 21765
imp 21766 89
imp 123 21767
imp 21763 21768
all 21769
spec 140 21697 3837
spec 21770 70 21771
spec 21756 1379 21772
= 21690 2124
imp 21774 89
all 21775
imp 21776 89
imp 123 21777
imp 255 21778
imp 1427 21779
= 21690 2092
imp 21781 89
all 21782
imp 21783 89
imp 123 21784
imp 255 21785
imp 1248 21786
all 21787
= 21690 163
imp 21789 89
all 21790
imp 21791 89
imp 123 21792
imp 255 21793
imp 1480 21794
all 21795
all 21796
spec 1731 51 3837
spec 21797 17 21798
spec 21788 1 21799
spec 21780 1 21800
mp 1480 21801 3837
mp 259 21802 21670
mp 107 21803 21673
mp 21746 21773 21804
imp 19286 21754
spec 125 70 3837
spec 21806 1379 21807
mp 15379 21808 15979
mp 21742 21805 21809
mp 21679 21738 21810
mp 21588 21674 21811
intro 21812
intro 21813
gen 21814
gen 21815
gen 21816
mp 1892 21584 21817
intro 21818
imp 1007 259
all 21820
imp 1862 21821
all 21822
imp 979 259
all 21824
ind 1862
imp 1757 980
spec 982 5 3837
spec 21827 1 21828
mp 979 21829 3837
subst 3823 1 51 21830 5903
spec 107 51 3837
subst 259 51 1 21831 21832
intro 21833
gen 21834
mp 21825 21826 21835
imp 21156 1027
all 21837
all 21838
imp 21839 21175
imp 21840 89
imp 21841 89
imp 763 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
= 5 12886
imp 21851 89
imp 17742 21852
imp 21853 89
imp 21854 89
all 21855
imp 21856 89
imp 21850 21857
imp 880 1115
all 21859
all 21860
imp 21861 996
imp 21862 89
imp 21863 89
imp 763 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
= 5 10067
imp 21873 89
imp 1279 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
imp 21872 21879
all 21880
spec 1068 17 3837
spec 21881 5 21882
spec 21858 1 21883
mp 1007 21884 3837
mp 1059 3837 3837
intro 21886
intro 21887
mp 1061 3837 21888
intro 21889
dne 21890
subst 2025 5 1058 21891 4851
spec 266 1 3837
spec 265 127 21893
imp 17742 259
spec 21895 1 3837
mp 1057 3837 3837
intro 21897
intro 21898
mp 1061 3837 21899
intro 21900
dne 21901
mp 1057 21896 21902
mp 259 21894 21903
mp 389 21904 3837
subst 259 1058 5 21892 21905
mp 255 3837 21906
intro 21907
gen 21908
mp 1064 21885 21909
intro 21910
dne 21911
intro 21912
gen 21913
intro 21914
gen 21915
mp 21823 21836 21916
intro 21917
gen 21918
mp 1865 21819 21919
intro 21920
imp 5494 1896
imp 1248 21922
spec 15120 127 15121
spec 21923 51 21924
mp 1427 21925 3837
mp 1414 21926 3837
mp 15110 15111 21927
intro 21928
dne 21929
intro 21930
mp 1416 3837 21931
imp 665 259
imp 389 21933
spec 4455 17 4456
spec 21934 0 21935
mp 523 21936 3837
imp 13987 665
spec 125 17 3837
spec 21938 0 21939
mp 1233 21940 3837
mp 20207 21937 21941
mp 1945 5386 21942
intro 21943
dne 21944
intro 21945
mp 1417 3837 21946
spec 1841 1 3837
mp 294 3837 3837
mp 1803 21949 3837
intro 21950
mp 1806 21557 21951
intro 21952
mp 1809 21948 21953
intro 21954
intro 21955
intro 21956
mp 1845 21947 21957
intro 21958
mp 1848 21932 21959
intro 21960
intro 21961
intro 21962
intro 21963
intro 21964
intro 21965
gen 21966
gen 21967
gen 21968
gen 21969
mp 1860 21921 21970
intro 21971
imp 219 89
spec 589 1 3837
spec 588 5 21974
mp 21973 21975 3837
mp 201 3837 21976
intro 21977
dne 21978
intro 21979
gen 21980
gen 21981
mp 1830 21972 21982
intro 21983
mp 1817 3837 3837
intro 21985
intro 21986
mp 1819 3837 21987
intro 21988
dne 21989
mp 1814 3837 3837
intro 21991
intro 21992
mp 1816 21990 21993
intro 21994
dne 21995
mp 1480 21996 3837
mp 255 21997 3837
intro 21998
intro 21999
intro 22000
gen 22001
gen 22002
gen 22003
mp 1826 21984 22004
intro 22005
imp 955 791
imp 22007 89
imp 22008 89
imp 763 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
= 7 21684
imp 22018 89
all 22019
imp 22020 89
imp 22021 89
imp 259 22022
imp 22023 89
imp 22024 89
imp 22017 22025
imp 22026 89
spec 1769 51 3837
spec 802 5 3837
mp 22017 3837 22029
mp 259 3837 3837
= 1 21684
spec 56 5 3837
refl 749
law 22034
subst 22032 749 5 22033 22035
subst 201 5 749 22036 3837
mp 22021 22031 22037
intro 22038
mp 22024 22030 22039
intro 22040
mp 22027 22028 22041
intro 22042
intro 22043
intro 22044
mp 1773 18885 22045
intro 22046
mp 1776 20898 22047
intro 22048
intro 22049
gen 22050
gen 22051
mp 1782 22006 22052
intro 22053
imp 17726 89
spec 1736 5 3837
spec 22055 1 22056
imp 2378 89
all 22058
imp 22059 89
imp 2706 89
all 22061
imp 22062 89
spec 22061 5 3837
spec 2404 1 3837
mp 1444 22065 3837
intro 22066
mp 2406 22064 22067
intro 22068
mp 22063 3837 22069
intro 22070
gen 22071
mp 1621 3837 22072
intro 22073
dne 22074
mp 22060 3837 22075
intro 22076
gen 22077
mp 1734 22057 22078
intro 22079
dne 22080
gen 22081
gen 22082
mp 1737 22054 22083
intro 22084
imp 409 22055
all 22086
all 22087
= 7 6
imp 22089 89
all 22090
imp 22091 89
imp 20659 22055
imp 409 17729
all 22094
spec 22095 208 3837
spec 22093 1 22096
spec 107 208 3837
mp 22092 22097 22098
gen 22099
intro 22100
all 22093
imp 22087 22102
all 22103
imp 3134 1735
all 22105
ind 22087
spec 196 1 3837
imp 112 201
imp 767 22109
spec 17911 0 17912
spec 22110 1 22111
mp 3134 22112 3837
mp 112 22113 4853
mp 195 22108 22114
intro 22115
dne 22116
intro 22117
gen 22118
mp 22106 22107 22119
imp 1414 1468
imp 1415 1468
imp 9291 5982
imp 22123 89
imp 22124 89
all 22125
imp 22126 89
imp 1702 1433
imp 1427 22128
imp 22129 89
imp 22127 22130
imp 22131 89
imp 22132 89
imp 22122 22133
imp 22134 89
imp 22135 89
imp 22121 22136
imp 22137 89
imp 22138 89
all 22139
imp 22140 89
spec 17725 0 3837
= 64 5
imp 22143 89
imp 20858 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 207 1482
imp 1480 22150
imp 22151 89
imp 22149 22152
imp 22153 89
imp 22154 89
imp 1739 22155
imp 22156 89
imp 22157 89
imp 20844 22158
imp 22159 89
spec 22139 1 3837
mp 20844 3837 18884
imp 1746 791
imp 22163 89
imp 22164 89
imp 763 22165
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
all 22171
imp 22172 89
imp 56 89
imp 22173 22174
imp 22175 89
spec 22147 51 3837
spec 802 17 3837
mp 22173 3837 22178
mp 56 22179 21728
intro 22180
mp 22176 22177 22181
intro 22182
mp 22149 3837 22183
mp 22151 22184 20755
intro 22185
mp 22154 18885 22186
intro 22187
mp 22157 22162 22188
intro 22189
mp 22160 22161 22190
intro 22191
mp 22141 22142 22192
intro 22193
mp 22055 3837 22194
intro 22195
imp 2474 89
all 22197
imp 22198 89
imp 17528 89
all 22200
imp 22201 89
imp 453 22202
spec 22203 1 3837
= 21675 17
imp 22205 89
all 22206
imp 22207 89
spec 21696 5 21698
mp 21683 22209 21737
= 2227 17
imp 22211 89
all 22212
imp 22213 89
= 21675 2124
imp 22215 89
all 22216
imp 22217 89
= 21690 13060
imp 22219 89
all 22220
imp 22221 89
= 13820 5
imp 22223 89
all 22224
imp 22225 89
imp 22226 21694
imp 22222 22227
spec 21770 268 21771
spec 22228 5 22229
= 21690 12644
imp 22231 89
all 22232
imp 22233 89
imp 123 22234
imp 255 22235
imp 1552 22236
all 22237
spec 21797 127 21798
spec 22238 1 22239
spec 21787 1 22240
imp 1414 89
imp 5494 89
imp 22243 2226
spec 589 127 3837
spec 22244 51 22245
mp 22242 22246 3837
mp 1427 22241 22247
mul0 127
law 22249
subst 13662 0 1 10464 22250
subst 2232 268 0 22251 16222
mp 1415 3837 22252
intro 22253
mp 206 22254 18826
intro 22255
mp 4746 18825 22256
mp 259 22248 22257
mp 107 22258 21673
mp 22218 22230 22259
imp 20123 22226
spec 125 268 3837
spec 22261 5 22262
mp 928 22263 3837
mp 22214 22260 22264
mp 22208 22210 22265
mp 409 22204 22266
imp 3066 89
all 22268
imp 22269 89
imp 17148 89
all 22271
imp 22272 89
imp 3856 2586
imp 22274 89
imp 22275 89
all 22276
imp 22277 89
imp 22278 3316
imp 22279 89
imp 22280 89
imp 7827 22281
imp 22282 89
imp 22283 89
imp 3842 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
all 22290
imp 22291 89
imp 2550 6098
imp 2523 6098
imp 10117 2570
all 22295
all 22296
= 695 10125
imp 22298 89
all 22299
imp 22300 89
+ 10130 127
= 17 22302
imp 22303 89
all 22304
imp 22305 89
imp 22306 89
imp 22301 22307
imp 22308 89
imp 22309 89
imp 22297 22310
imp 22311 89
imp 22312 89
imp 763 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 89
all 22319
imp 22320 89
imp 22321 2634
imp 22322 89
imp 22323 89
all 22324
imp 22325 89
imp 22326 2642
imp 22327 89
imp 22328 89
imp 22294 22329
imp 22330 89
imp 22331 89
imp 22293 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
spec 22290 183 3837
imp 2820 6096
imp 1509 6096
imp 10075 2839
all 22341
all 22342
imp 22343 21215
imp 22344 89
imp 22345 89
imp 763 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22354 9620
imp 22355 89
imp 22356 89
all 22357
imp 22358 89
imp 1553 2866
imp 2511 22360
imp 22361 89
imp 22359 22362
imp 22363 89
imp 22364 89
imp 22340 22365
imp 22366 89
imp 22367 89
imp 22339 22368
imp 22369 89
spec 22335 5 3837
mp 2820 3837 3837
intro 22372
dne 22373
intro 22374
mp 22339 3837 22375
mp 1509 3837 3837
intro 22377
dne 22378
intro 22379
mp 22340 3837 22380
imp 21156 1527
all 22382
all 22383
= 10249 21161
imp 22385 89
all 22386
imp 22387 89
+ 21166 10247
= 17 22389
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
imp 22388 22394
imp 22395 89
imp 22396 89
imp 22384 22397
imp 22398 89
imp 22399 89
imp 763 22400
imp 22401 89
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
all 22406
imp 22407 89
* 12984 5
= 22409 142
imp 22410 89
imp 22408 22411
imp 22412 89
spec 22357 12984 3837
= 10280 10084
imp 22415 89
all 22416
imp 22417 89
+ 10089 10278
= 17 22419
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
imp 22418 22424
imp 22425 89
imp 22426 89
imp 22343 22427
imp 22428 89
imp 22429 89
imp 763 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 2892 22438
imp 880 2570
all 22440
all 22441
* 127 1511
s 22443
+ 22444 1
= 22445 889
imp 22446 89
all 22447
imp 22448 89
+ 894 22443
= 17 22450
imp 22451 89
all 22452
imp 22453 89
imp 22454 89
imp 22449 22455
imp 22456 89
imp 22457 89
imp 22442 22458
imp 22459 89
imp 22460 89
imp 763 22461
imp 22462 89
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
imp 3913 22469
all 22470
spec 917 542 3837
spec 22471 17 22472
spec 22439 1 22473
mp 1586 22474 3837
mp 22408 3837 22475
* 845 17
= 22477 1
* 542 64
* 549 1949
= 22480 1
= 22480 2861
refl 22479
law 22483
subst 22482 64 127 3837 22484
subst 22481 13065 142 3837 22485
* 1 937
= 1 22480
* 1 12644
* 5 13279
= 22490 59
refl 22489
law 22492
subst 22491 12644 937 13385 22493
spec 19400 5 19401
* 1554 5
* 12942 17
= 22497 1379
refl 22496
law 22499
subst 22498 1554 12984 19406 22500
= 1 22497
spec 13014 5 19411
subst 22502 22496 22479 22503 22500
subst 22481 22496 22409 22501 22504
subst 22481 22409 22489 22495 22505
subst 22481 22489 22487 22494 22506
subst 22488 22479 22487 22507 22484
subst 22478 22489 22487 22494 22495
subst 22478 22487 22479 22508 22509
subst 22478 22479 142 22486 22510
mp 22410 22476 22511
intro 22512
mp 22413 22414 22513
intro 22514
mp 22359 3837 22515
mp 2511 3837 3837
= 2861 0
mul0 542
law 22519
subst 22518 0 127 13888 22520
= 1 11402
refl 13065
law 22523
subst 22522 13065 142 3837 22524
subst 16891 13065 0 22521 22525
mp 1509 3837 22526
intro 22527
mp 1387 22517 22528
intro 22529
intro 22530
mp 22361 22516 22531
intro 22532
mp 22364 22381 22533
intro 22534
mp 22367 22376 22535
intro 22536
mp 22370 22371 22537
intro 22538
mp 22337 22338 22539
intro 22540
intro 22541
mp 1280 3837 3837
intro 22543
intro 22544
mp 17480 3837 22545
intro 22546
dne 22547
mp 1280 22542 22548
intro 22549
mp 1586 3837 3837
intro 22551
intro 22552
mp 17480 3837 22553
intro 22554
dne 22555
mp 1586 22550 22556
intro 22557
mp 17481 22558 3837
mp 22292 3837 22559
intro 22560
gen 22561
mp 17483 3837 22562
intro 22563
dne 22564
intro 22565
mp 17486 3837 3837
intro 22567
intro 22568
mp 17488 3837 22569
intro 22570
dne 22571
mp 17486 22566 22572
intro 22573
mp 17484 3837 3837
intro 22575
intro 22576
mp 17488 3837 22577
intro 22578
dne 22579
mp 17484 22574 22580
intro 22581
mp 17489 3837 3837
intro 22583
intro 22584
mp 17491 3837 22585
intro 22586
dne 22587
mp 17489 22582 22588
intro 22589
mp 17491 3837 14111
intro 22591
dne 22592
mp 1417 22590 22593
intro 22594
mp 17492 3837 3837
intro 22596
intro 22597
mp 17494 3837 22598
intro 22599
dne 22600
mp 17492 22595 22601
intro 22602
mp 1571 3837 3837
intro 22604
intro 22605
mp 17494 3837 22606
intro 22607
dne 22608
mp 1571 22603 22609
intro 22610
mp 17495 22611 3837
mp 22273 3837 22612
intro 22613
gen 22614
mp 17497 3837 22615
intro 22616
dne 22617
mp 22270 3837 22618
intro 22619
gen 22620
mp 17728 22267 22621
intro 22622
dne 22623
mp 22199 3837 22624
intro 22625
gen 22626
mp 930 3837 22627
intro 22628
dne 22629
mp 22055 3837 22630
intro 22631
mp 1482 22196 22632
intro 22633
dne 22634
mp 22055 3837 22635
intro 22636
mp 206 3837 3837
intro 22638
dne 22639
intro 22640
intro 22641
mp 22151 22184 22642
intro 22643
mp 22154 18885 22644
intro 22645
mp 22157 22162 22646
intro 22647
mp 22160 22161 22648
intro 22649
mp 22141 22142 22650
intro 22651
mp 22055 3837 22652
intro 22653
mp 207 22637 22654
intro 22655
dne 22656
mp 22055 3837 22657
intro 22658
imp 665 1896
imp 1427 22660
spec 15120 17 15121
spec 22661 51 22662
mp 1480 22663 3837
mp 1466 22664 3837
mp 15110 15111 22665
intro 22666
dne 22667
intro 22668
intro 22669
mp 22151 22184 22670
intro 22671
mp 22154 18885 22672
intro 22673
mp 22157 22162 22674
intro 22675
mp 22160 22161 22676
intro 22677
mp 22141 22142 22678
intro 22679
mp 22055 3837 22680
intro 22681
mp 20826 22659 22682
intro 22683
dne 22684
intro 22685
imp 2186 22202
spec 22687 1 3837
imp 136 201
imp 827 22689
spec 17911 5 17912
spec 22690 17 22691
mp 409 22692 3837
= 695 6
imp 22694 89
all 22695
imp 22696 89
imp 22697 136
spec 282 5 3837
spec 22698 17 22699
mp 616 22700 3837
mp 405 22693 22701
mp 453 22688 22702
intro 22703
gen 22704
mp 22095 22686 22705
intro 22706
gen 22707
intro 22708
gen 22709
mp 22104 22120 22710
mp 22088 22101 22711
gen 22712
mp 1737 22085 22713
intro 22714
* 591 17
+ 22716 1
= 22717 163
imp 22718 89
all 22719
imp 22720 89
= 1721 22716
imp 22722 89
all 22723
imp 22724 89
* 593 127
= 1140 22726
imp 22727 89
all 22728
imp 22729 89
+ 22726 1
= 22731 5
imp 22732 89
all 22733
imp 22734 89
= 1140 5
imp 22736 89
all 22737
imp 22738 89
imp 22735 22739
imp 22730 22740
s 12981
+ 22742 1
= 22743 17
imp 22744 89
all 22745
imp 22746 89
= 22743 5
imp 22748 89
all 22749
imp 22750 89
imp 123 22751
imp 22747 22752
all 22753
s 163
spec 140 22755 3837
spec 22754 9312 22756
spec 22741 70 22757
+ 161 51
+ 22759 1
= 22760 22716
imp 22761 89
all 22762
imp 22763 89
= 1721 22759
imp 22765 89
all 22766
imp 22767 89
+ 1138 51
= 1140 22769
imp 22770 89
all 22771
imp 22772 89
+ 22769 1
= 22774 5
imp 22775 89
all 22776
imp 22777 89
imp 22778 22739
imp 22773 22779
+ 163 51
spec 22754 22781 22756
spec 22780 9312 22782
= 22755 22781
= 1720 1
imp 22785 22739
spec 125 22755 3837
spec 22786 22781 22787
+ 51 1758
= 1 22759
= 22759 1
+ 1758 51
+ 2740 1
+ 1 2740
= 22793 22794
spec 15 1758 3837
spec 22795 51 22796
= 22759 21707
refl 22781
law 22799
subst 22798 163 1758 13023 22800
subst 22791 22792 22789 22797 22801
subst 22790 22781 22789 22802 22800
s 1758
+ 2740 51
= 1 22805
= 22805 1
+ 1758 0
s 22808
+ 2740 0
s 22810
= 22811 208
add0 1758
law 22813
refl 22809
law 22815
subst 22812 22808 1758 22814 22816
addS 1758 0
law 22818
subst 22807 22809 22804 22817 22819
refl 22792
law 22821
subst 22806 22792 22804 22820 22822
= 1720 208
refl 22755
law 22825
subst 22824 163 1758 13023 22826
subst 22785 22804 22792 22823 22827
subst 22785 22792 22789 22797 22828
subst 22785 22789 22781 22803 22829
mp 22784 22788 22830
mp 22768 22783 22831
+ 161 17
+ 22833 1
= 22834 22716
imp 22835 89
all 22836
imp 22837 89
= 22760 22833
imp 22839 89
all 22840
imp 22841 89
+ 1138 127
= 22774 22843
imp 22844 89
all 22845
imp 22846 89
+ 22843 1
= 22848 5
imp 22849 89
all 22850
imp 22851 89
imp 22852 22778
imp 22847 22853
+ 12981 51
+ 22855 1
= 22856 17
imp 22857 89
all 22858
imp 22859 89
= 22856 5
imp 22861 89
all 22862
imp 22863 89
imp 123 22864
imp 22860 22865
all 22866
+ 163 5
spec 140 22781 3837
spec 22867 22868 22869
spec 22854 9312 22870
= 162 161
imp 22872 89
all 22873
imp 22874 89
= 13733 1138
imp 22876 89
all 22877
imp 22878 89
+ 1138 5
= 22774 22880
imp 22881 89
all 22882
imp 22883 89
imp 259 22884
imp 22879 22885
+ 12981 1
= 22887 12981
imp 22888 89
all 22889
imp 22890 89
+ 12981 17
+ 22892 1
+ 12981 5
= 22893 22894
imp 22895 89
all 22896
imp 22897 89
imp 123 22898
imp 22891 22899
all 22900
+ 13299 1
= 22902 127
imp 22903 89
all 22904
imp 22905 89
+ 13299 17
+ 22907 1
= 22908 150
imp 22909 89
all 22910
imp 22911 89
imp 123 22912
imp 22906 22913
all 22914
all 22915
spec 159 163 3837
spec 22916 163 22917
spec 22901 51 22918
spec 22886 5 22919
spec 107 163 3837
mp 22875 22920 22921
mp 255 22922 3837
mp 22842 22871 22923
= 22868 9312
= 22833 1
imp 22926 22852
spec 125 22868 3837
spec 22927 9312 22928
+ 5 1758
= 1 22716
= 22716 1
+ 51 127
* 22933 5
+ 51 142
* 22935 17
= 22936 1
+ 749 163
+ 21684 161
= 22939 1
+ 5 163
+ 17 161
= 22942 25
refl 22941
law 22944
subst 22943 163 1758 13023 22945
+ 1 161
= 22939 22947
refl 22938
law 22949
subst 22948 749 5 22033 22950
subst 22940 22941 22930 22946 22951
* 22935 1
+ 55 1428
= 22953 22954
+ 51 5
* 22956 1
+ 55 59
= 22957 22958
all 22959
spec 80 51 3837
spec 22960 127 22961
spec 22955 5 22962
subst 22937 22938 22930 22952 22963
= 22716 1379
= 591 1
+ 127 51
spec 19382 51 19383
+ 142 51
= 1 22969
= 22969 1
s 18261
+ 142 0
s 22973
= 22974 208
refl 22972
law 22976
subst 22975 18261 127 18263 22977
addS 127 0
law 22979
subst 22971 22972 313 22978 22980
refl 22967
law 22982
subst 22970 22967 313 22981 22983
subst 22966 22967 22933 22968 22984
refl 9312
law 22986
subst 22965 313 22933 22985 22987
subst 22932 22934 22930 22964 22988
subst 22931 9312 22930 22989 22987
+ 1758 5
spec 22795 5 22796
= 22833 42
refl 22868
law 22994
subst 22993 163 1758 13023 22995
subst 22926 22991 22930 22992 22996
subst 22926 22930 9312 22990 22997
mp 22925 22929 22998
mp 22838 22924 22999
mp 22764 22832 23000
mp 22725 22758 23001
= 22731 2124
imp 23003 89
all 23004
imp 23005 89
imp 136 23006
imp 10113 23007
* 876 17
+ 23009 1
= 23010 2092
imp 23011 89
all 23012
imp 23013 89
imp 123 23014
imp 10158 23015
all 23016
* 1296 17
+ 23018 1
= 23019 163
imp 23020 89
all 23021
imp 23022 89
imp 123 23023
imp 10201 23024
all 23025
all 23026
spec 172 313 3837
spec 23027 17 23028
spec 23017 5 23029
spec 23008 1 23030
mp 1719 23031 3837
mp 123 23032 3837
mp 22721 23002 23033
intro 23034
intro 23035
intro 23036
gen 23037
gen 23038
gen 23039
gen 23040
mp 1732 22715 23041
intro 23042
= 69 0
= 0 69
= 246 378
imp 23046 89
all 23047
imp 23048 89
spec 5910 69 5911
= 246 2124
imp 23051 89
all 23052
imp 23053 89
imp 259 23054
imp 389 23055
spec 266 17 3837
spec 23056 5 23057
mp 523 23058 13937
= 0 5
imp 23060 89
= 2 17
imp 23062 89
all 23063
imp 23064 89
spec 4748 5 4749
mp 23065 23066 9858
subst 206 0 5 3837 4754
mp 1415 3837 23068
intro 23069
mp 23061 23067 23070
mp 255 23059 23071
mp 23049 23050 23072
subst 15871 69 0 3837 12825
mp 23045 23073 23074
intro 23075
= 48 378
imp 23077 89
all 23078
imp 23079 89
spec 1636 69 3837
= 70 378
imp 23082 89
all 23083
imp 23084 89
= 268 378
imp 23086 89
all 23087
imp 23088 89
imp 12686 3081
all 23090
imp 2901 1686
all 23092
imp 23093 89
imp 272 23094
imp 23095 89
imp 23096 89
imp 5439 23097
imp 23098 89
imp 1597 1695
imp 23099 23100
all 23101
all 23102
spec 1700 17 3837
spec 23103 5 23104
spec 23091 1 23105
spec 1697 69 23106
mp 1709 23107 3837
= 69 69
spec 23087 5 3837
mp 23109 23110 12825
intro 23111
mp 23089 23108 23112
= 1949 69
spec 23083 17 3837
mp 23114 23115 15872
intro 23116
mp 23085 23113 23117
subst 15923 1 0 3837 23118
mp 23080 23081 23119
mp 23044 23076 23120
intro 23121
intro 23122
intro 23123
intro 23124
gen 23125
gen 23126
gen 23127
mp 1715 23043 23128
intro 23129
mp 1432 14146 3837
mp 931 23131 3837
intro 23132
intro 23133
intro 23134
gen 23135
gen 23136
gen 23137
gen 23138
mp 1701 23130 23139
intro 23140
imp 1939 89
imp 1645 89
spec 1626 1 3837
spec 1625 51 23144
spec 125 1 3837
spec 124 51 23146
spec 1646 1 3837
mp 1645 23148 3837
mp 980 23147 23149
mp 1939 3837 23150
intro 23151
mp 23143 23145 23152
mp 1680 3837 23153
intro 23154
spec 1653 1 3837
spec 1652 51 23156
mp 1939 23157 3837
mp 1680 3837 23158
intro 23159
mp 23142 23155 23160
intro 23161
dne 23162
gen 23163
mp 1681 23141 23164
intro 23165
imp 2403 1349
imp 1609 1571
all 23168
imp 17525 3036
all 23170
all 23171
spec 1501 127 3837
spec 23172 17 23173
spec 23169 5 23174
spec 23167 1 23175
mp 1444 23176 3837
mp 1414 23177 3837
mp 1415 3837 23178
intro 23179
gen 23180
mp 1621 3837 23181
intro 23182
dne 23183
intro 23184
gen 23185
intro 23186
gen 23187
gen 23188
mp 1654 23166 23189
intro 23190
spec 1640 1 3837
spec 1639 51 23192
mp 1645 23193 3837
mp 97 23194 16009
intro 23195
gen 23196
mp 1647 23191 23197
intro 23198
imp 294 2232
imp 136 23200
spec 229 5 3837
spec 23201 1 23202
mp 927 10345 3837
mp 207 23204 3837
mp 123 23203 23205
spec 1629 5 9616
mp 298 23207 3837
mp 1702 23208 3837
mp 219 23206 23209
mp 119 3837 23210
intro 23211
subst 119 0 5 16266 3837
intro 23213
= 48 17
imp 23215 89
all 23216
imp 23217 89
spec 1636 5 3837
subst 446 1 0 3837 3837
mp 23218 23219 23220
mp 1415 23214 23221
subst 3823 1 5 23222 5903
mp 119 3837 23223
intro 23224
mp 207 23212 23225
intro 23226
dne 23227
mp 119 3837 23228
intro 23229
subst 2232 0 1 10464 3837
intro 23231
spec 1636 1 3837
subst 298 5 0 3837 3837
mp 1635 23233 23234
mp 206 23232 23235
mp 119 3837 23236
intro 23237
mp 1702 23230 23238
intro 23239
dne 23240
intro 23241
intro 23242
gen 23243
gen 23244
mp 1641 23199 23245
intro 23246
subst 13893 48 5 3837 13890
subst 2232 48 0 13894 23248
mp 1415 3837 23249
intro 23250
gen 23251
mp 1634 3837 23252
intro 23253
dne 23254
intro 23255
gen 23256
mp 1637 23247 23257
intro 23258
all 3115
imp 23260 89
= 128 163
imp 23262 89
all 23263
imp 23264 89
= 143 161
imp 23266 89
all 23267
imp 23268 89
imp 21754 665
imp 23269 23270
spec 5497 70 5498
spec 23271 5 23272
= 143 2124
imp 23274 89
all 23275
imp 23276 89
imp 259 23277
spec 289 17 3837
spec 23278 1 23279
mp 259 23280 18829
mp 23265 23273 23281
spec 21806 5 21807
mp 924 23283 3837
mp 23261 23282 23284
intro 23285
= 163 268
subst 23287 1 0 3837 15981
subst 19286 18250 0 18266 23288
subst 2232 70 0 23289 19299
mp 1415 3837 23290
intro 23291
mp 207 23286 23292
mp 132 3837 23293
intro 23294
gen 23295
mp 926 3837 23296
intro 23297
dne 23298
intro 23299
intro 23300
gen 23301
gen 23302
mp 1631 23259 23303
intro 23304
imp 1233 1468
= 1058 127
imp 23307 89
imp 9291 23308
imp 23309 89
imp 23310 89
all 23311
imp 23312 89
imp 2150 89
imp 1234 23314
imp 1427 23315
imp 23316 89
imp 23313 23317
imp 23318 89
imp 23319 89
imp 23306 23320
imp 23321 89
imp 23322 89
imp 22121 23323
imp 23324 89
imp 1348 1468
imp 1350 1468
imp 9305 2359
imp 23328 89
imp 23329 89
all 23330
imp 23331 89
imp 23332 2367
imp 23333 89
imp 23334 89
imp 23327 23335
imp 23336 89
imp 23337 89
imp 23326 23338
imp 23339 89
imp 23340 1233
imp 1403 23341
imp 9893 16446
imp 9660 23343
all 23344
all 23345
all 16431
all 23347
imp 3308 1543
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
imp 1553 14417
imp 3272 23354
imp 23355 89
imp 23353 23356
imp 23357 89
imp 23358 89
imp 1510 23359
imp 23360 89
imp 23361 89
imp 3294 23362
imp 23363 89
imp 3872 1610
imp 23364 23365
all 23366
all 23367
all 23368
all 23369
spec 1617 127 3837
spec 23370 17 23371
spec 23348 5 23372
spec 23346 1 23373
spec 1613 0 23374
spec 23342 17 23375
mp 1444 23376 3837
mp 22121 3837 18884
mp 23306 3837 18884
imp 20847 791
imp 23380 89
imp 23381 89
imp 763 23382
imp 23383 89
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
all 23388
imp 23389 89
= 21684 17
imp 23391 89
imp 23390 23392
imp 23393 89
spec 23311 51 3837
spec 802 127 3837
mp 23390 3837 23396
spec 56 17 3837
mp 23391 23397 23398
intro 23399
mp 23394 23395 23400
intro 23401
mp 23313 3837 23402
mp 23316 23403 20755
intro 23404
mp 23319 23379 23405
intro 23406
mp 23322 23378 23407
intro 23408
mp 23325 23377 23409
mp 1415 3837 23410
intro 23411
gen 23412
mp 1621 3837 23413
intro 23414
dne 23415
intro 23416
gen 23417
intro 23418
gen 23419
gen 23420
mp 1627 23305 23421
intro 23422
imp 3395 5521
imp 5494 23424
spec 229 127 3837
spec 23425 5 23426
imp 1541 2416
all 23428
imp 23429 1329
imp 1329 23429
imp 23431 89
imp 23430 23432
imp 1586 1587
all 23434
imp 2892 2633
all 23436
imp 9189 2536
all 23438
imp 23439 17575
imp 17575 23439
imp 23441 89
imp 23440 23442
imp 23443 89
imp 2902 23444
imp 23437 23445
imp 2524 23446
imp 2511 23447
all 9728
imp 9678 2515
all 23450
imp 23451 17603
imp 17603 23451
imp 23453 89
imp 23452 23454
imp 23455 89
imp 2602 23456
imp 23449 23457
imp 2596 23458
imp 2595 23459
all 23460
imp 17434 527
all 23462
imp 23463 17635
imp 17635 23463
imp 23465 89
imp 23464 23466
imp 23467 89
imp 3279 23468
imp 17647 23469
imp 1234 23470
imp 3272 23471
all 23472
all 23473
imp 3953 1280
all 23475
imp 16465 527
all 23477
imp 23478 1329
imp 1329 23478
imp 23480 89
imp 23479 23481
imp 23482 89
imp 3968 23483
imp 23476 23484
imp 1234 23485
imp 3962 23486
all 23487
all 23488
all 23489
spec 1342 394 3837
spec 23490 127 23491
spec 23474 142 23492
spec 23461 5 23493
spec 23448 1 23494
mp 1552 23495 8841
mp 1553 23496 3837
imp 3032 23437
imp 16428 23449
all 23499
imp 5767 17647
all 23501
all 23502
spec 1449 394 3837
spec 23503 142 23504
spec 23500 5 23505
spec 23498 1 23506
mp 1609 23507 3837
mp 23435 23497 23508
imp 3032 3023
imp 16428 2604
all 23511
imp 5767 5758
all 23513
all 23514
spec 1454 394 3837
spec 23515 142 23516
spec 23512 5 23517
spec 23510 1 23518
mp 1609 23519 3837
mp 1552 23520 8841
mp 1553 23521 3837
mp 1598 23509 23522
mp 23430 3837 3837
intro 23524
intro 23525
mp 23433 23523 23526
intro 23527
dne 23528
imp 16391 23439
imp 2668 2515
all 23531
imp 16428 23532
all 23533
imp 3856 527
all 23535
imp 5767 23536
all 23537
all 23538
spec 1461 394 3837
spec 23539 142 23540
spec 23534 127 23541
spec 23530 17 23542
mp 1570 23543 3837
mp 23429 23529 23544
mp 1329 23427 23545
imp 1586 2416
all 23547
imp 23548 5328
imp 5328 23548
imp 23550 89
imp 23549 23551
imp 1541 1542
all 23553
all 9702
imp 2892 2536
all 23556
imp 23557 18613
imp 18613 23557
imp 23559 89
imp 23558 23560
imp 23561 89
imp 2902 23562
imp 23555 23563
imp 2524 23564
imp 2511 23565
imp 16817 1329
imp 1329 16817
imp 23568 89
imp 23567 23569
imp 23570 89
imp 2602 23571
imp 23449 23572
imp 2596 23573
imp 2595 23574
all 23575
imp 3261 527
all 23577
imp 23578 5490
imp 5490 23578
imp 23580 89
imp 23579 23581
imp 23582 89
imp 3279 23583
imp 17647 23584
imp 1234 23585
imp 3272 23586
all 23587
all 23588
spec 23490 5 23491
spec 23589 142 23590
spec 23576 127 23591
spec 23566 17 23592
mp 1552 23593 8841
mp 1553 23594 3837
imp 16391 23555
spec 23500 127 23505
spec 23596 17 23597
mp 1570 23598 3837
mp 23554 23595 23599
imp 16391 3023
spec 23512 127 23517
spec 23601 17 23602
mp 1570 23603 3837
mp 1552 23604 8841
mp 1553 23605 3837
mp 1559 23600 23606
mp 23549 3837 3837
intro 23608
intro 23609
mp 23552 23607 23610
intro 23611
dne 23612
imp 3032 23557
spec 23534 5 23541
spec 23614 1 23615
mp 1609 23616 3837
mp 23548 23613 23617
mp 5328 23546 23618
mp 1610 3837 23619
intro 23620
imp 1586 1471
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
imp 23626 9803
imp 23627 89
imp 23628 89
imp 1469 23629
imp 23630 89
imp 23631 89
imp 1571 23632
imp 23633 89
imp 2892 1471
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 9820
imp 23640 89
imp 23641 89
imp 9778 23642
imp 23643 89
imp 23644 89
imp 2878 23645
imp 23646 89
imp 23647 1233
imp 2668 1471
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 1481 2602
imp 2595 23654
imp 23655 89
imp 23653 23656
imp 23657 89
imp 23658 89
imp 1469 23659
imp 23660 89
imp 23661 89
imp 2654 23662
imp 23663 89
imp 23664 1415
all 23665
spec 1496 394 3837
spec 23666 5 23667
spec 23648 1 23668
imp 2892 9836
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 207 2866
imp 2511 23675
imp 23676 89
imp 23674 23677
imp 23678 89
imp 23679 89
imp 4826 23680
imp 23681 89
imp 23682 89
imp 2878 23683
imp 23684 89
subst 23685 142 0 3837 3837
mp 23634 23669 23686
subst 2025 5 0 23687 4851
imp 16265 89
imp 1541 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
imp 1481 1559
imp 1552 23695
imp 23696 89
imp 23694 23697
imp 23698 89
imp 23699 89
imp 9795 23700
imp 23701 89
imp 23702 89
imp 1508 23703
imp 23704 89
imp 1468 1509
imp 9189 1471
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23711 9820
imp 23712 89
imp 23713 89
imp 23706 23714
imp 23715 89
imp 23716 89
imp 9174 23717
imp 23718 89
imp 23719 1509
spec 23666 127 23667
spec 23720 17 23721
imp 206 1509
= 12886 5
imp 23724 89
imp 9189 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
= 2861 142
imp 23731 89
all 23732
imp 23733 89
imp 23734 89
imp 207 23735
imp 2511 23736
imp 23737 89
imp 23730 23738
imp 23739 89
imp 23740 89
imp 23723 23741
imp 23742 89
imp 23743 89
imp 9174 23744
imp 23745 89
subst 23746 142 0 3837 3837
mp 23705 23722 23747
subst 5521 0 5 23688 23748
mp 1610 3837 23749
intro 23750
mp 1553 23621 23751
intro 23752
dne 23753
mp 1610 3837 23754
intro 23755
imp 3032 2878
imp 16428 2654
all 23758
imp 5767 3842
all 23760
all 23761
spec 1501 394 3837
spec 23762 142 23763
spec 23759 5 23764
spec 23757 1 23765
mp 1609 23766 3837
mp 1507 23767 3837
subst 2025 5 0 23768 4851
imp 16391 9174
spec 23759 127 23764
spec 23770 17 23771
mp 1570 23772 3837
mp 1507 23773 3837
subst 5521 0 5 23769 23774
mp 1610 3837 23775
intro 23776
mp 8828 23756 23777
intro 23778
dne 23779
intro 23780
intro 23781
gen 23782
gen 23783
gen 23784
gen 23785
gen 23786
gen 23787
mp 1618 23423 23788
intro 23789
mp 1414 3837 3837
intro 23791
mp 1435 3837 3837
intro 23793
intro 23794
mp 1437 3837 23795
intro 23796
dne 23797
mp 1435 23792 23798
intro 23799
mp 1423 3837 3837
intro 23801
intro 23802
mp 1437 3837 23803
intro 23804
dne 23805
mp 1423 23800 23806
intro 23807
mp 1438 3837 3837
intro 23809
intro 23810
mp 1440 3837 23811
intro 23812
dne 23813
mp 1438 23808 23814
intro 23815
mp 1440 3837 14111
intro 23817
dne 23818
mp 1417 23816 23819
intro 23820
mp 1441 3837 3837
intro 23822
intro 23823
mp 1443 3837 23824
intro 23825
dne 23826
mp 1441 23821 23827
intro 23828
mp 1416 3837 3837
intro 23830
intro 23831
mp 1443 3837 23832
intro 23833
dne 23834
mp 1416 23829 23835
intro 23836
mp 1444 23837 3837
intro 23838
intro 23839
gen 23840
gen 23841
gen 23842
gen 23843
mp 1502 23790 23844
intro 23845
mp 1468 3837 4754
intro 23847
mp 1484 3837 3837
intro 23849
intro 23850
mp 1486 3837 23851
intro 23852
dne 23853
mp 1484 23848 23854
intro 23855
mp 1476 3837 3837
intro 23857
intro 23858
mp 1486 3837 23859
intro 23860
dne 23861
mp 1476 23856 23862
intro 23863
mp 1487 3837 3837
intro 23865
intro 23866
mp 1489 3837 23867
intro 23868
dne 23869
mp 1487 23864 23870
intro 23871
mp 1469 3837 3837
intro 23873
intro 23874
mp 1489 3837 23875
intro 23876
dne 23877
mp 1469 23872 23878
intro 23879
mp 1490 3837 3837
intro 23881
intro 23882
mp 1492 3837 23883
intro 23884
dne 23885
mp 1490 23880 23886
intro 23887
mp 1467 3837 3837
intro 23889
intro 23890
mp 1492 3837 23891
intro 23892
dne 23893
mp 1467 23888 23894
intro 23895
mp 1493 23896 3837
intro 23897
gen 23898
gen 23899
gen 23900
mp 1497 23846 23901
intro 23902
spec 525 5 3837
imp 1378 1380
imp 1570 23905
imp 9189 2855
imp 23907 89
imp 23908 89
all 23909
imp 23910 89
imp 23911 2869
imp 23912 89
imp 23913 89
imp 9175 23914
imp 23915 89
imp 23916 89
imp 9174 23917
imp 23918 89
imp 1541 1587
imp 23919 23920
all 23921
imp 2632 9680
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
imp 23927 9693
imp 23928 89
imp 23929 89
imp 8768 23930
imp 23931 89
imp 23932 89
imp 2617 23933
imp 23934 89
imp 3050 2633
imp 23935 23936
all 23937
all 23938
imp 3342 1381
imp 23940 89
imp 23941 89
all 23942
imp 23943 89
imp 1387 9716
imp 3272 23945
imp 23946 89
imp 23944 23947
imp 23948 89
imp 23949 89
imp 1351 23950
imp 23951 89
imp 23952 89
imp 3328 23953
imp 23954 89
imp 23955 17614
all 23956
all 23957
all 23958
spec 1409 142 3837
spec 23959 127 23960
spec 23939 17 23961
spec 23922 5 23962
spec 23906 1 23963
mp 1403 23964 3837
mp 1224 23965 3837
mp 1280 23904 23966
intro 23967
intro 23968
gen 23969
intro 23970
gen 23971
gen 23972
gen 23973
gen 23974
mp 1462 23903 23975
intro 23976
mp 1427 3837 3837
mp 1234 23978 3837
intro 23979
mp 1435 23980 23798
intro 23981
mp 1423 23982 23806
intro 23983
mp 1438 23984 23814
intro 23985
mp 1417 23986 23819
intro 23987
mp 1441 23988 23827
intro 23989
mp 1416 23990 23835
intro 23991
mp 1444 23992 3837
intro 23993
intro 23994
intro 23995
gen 23996
gen 23997
gen 23998
gen 23999
mp 1455 23977 24000
intro 24001
intro 23966
gen 24003
intro 24004
gen 24005
gen 24006
gen 24007
gen 24008
mp 1450 24002 24009
intro 24010
= 1949 142
imp 1354 1199
imp 24013 89
imp 24014 89
imp 763 24015
imp 24016 89
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
all 24021
imp 24022 89
imp 1530 9452
imp 24024 89
imp 24025 89
imp 763 24026
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
all 24032
imp 24033 89
imp 1541 119
imp 24034 24035
imp 9178 9489
imp 24037 89
imp 24038 89
imp 763 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 9189 119
imp 24047 24048
all 24049
imp 2657 1082
imp 24051 89
imp 24052 89
imp 763 24053
imp 24054 89
imp 24055 89
all 24056
imp 24057 89
imp 24058 89
all 24059
imp 24060 89
imp 2668 119
imp 24061 24062
all 24063
all 24064
spec 1098 394 3837
spec 24065 127 24066
spec 24050 1 24067
spec 24036 5 24068
mp 1378 24069 3837
mp 24023 24070 3837
subst 1542 1 5 24071 3837
intro 24072
mp 1380 3837 3837
intro 24074
intro 24075
mp 1382 3837 24076
intro 24077
dne 24078
mp 1380 24073 24079
intro 24080
mp 1382 3837 9566
intro 24082
dne 24083
mp 1378 24081 24084
intro 24085
mp 1383 24086 3837
mp 24012 3837 24087
intro 24088
gen 24089
mp 1385 3837 24090
intro 24091
dne 24092
intro 24093
mp 1394 3837 3837
intro 24095
intro 24096
mp 1396 3837 24097
intro 24098
dne 24099
mp 1394 24094 24100
intro 24101
mp 1386 3837 3837
intro 24103
intro 24104
mp 1396 3837 24105
intro 24106
dne 24107
mp 1386 24102 24108
intro 24109
mp 1397 3837 3837
intro 24111
intro 24112
mp 1399 3837 24113
intro 24114
dne 24115
mp 1397 24110 24116
intro 24117
mp 1351 3837 3837
intro 24119
intro 24120
mp 1399 3837 24121
intro 24122
dne 24123
mp 1351 24118 24124
intro 24125
mp 1400 3837 3837
intro 24127
intro 24128
mp 1402 3837 24129
intro 24130
dne 24131
mp 1400 24126 24132
intro 24133
mp 1349 3837 3837
intro 24135
intro 24136
mp 1402 3837 24137
intro 24138
dne 24139
mp 1349 24134 24140
intro 24141
mp 1403 24142 3837
intro 24143
intro 24144
gen 24145
gen 24146
gen 24147
gen 24148
gen 24149
mp 1410 24011 24150
intro 24151
imp 17569 89
all 24153
imp 8762 89
all 24155
imp 24156 89
spec 922 394 3837
spec 24157 142 24158
= 13397 394
imp 24160 89
all 24161
imp 24162 89
= 13397 2745
imp 24164 89
all 24165
imp 24166 89
= 13311 163
imp 24168 89
all 24169
imp 24170 89
imp 24171 2601
imp 1234 24172
* 161 1
= 24174 2124
imp 24175 89
all 24176
imp 24177 89
imp 24178 927
imp 1387 24179
all 24180
spec 1243 5 3837
spec 24181 542 24182
spec 24173 17 24183
subst 16264 1949 142 3837 16270
subst 16891 1949 0 16268 24185
mp 1509 3837 24186
intro 24187
mp 1702 24184 24188
= 13311 5
imp 24190 89
all 24191
imp 24192 89
subst 24193 142 1949 24185 3837
mp 24167 24189 24194
mp 9648 3837 24195
intro 24196
= 13397 5
imp 24198 89
all 24199
imp 24200 89
= 13311 17
imp 24202 89
all 24203
imp 24204 89
imp 927 24193
imp 24205 24206
* 10121 1
= 24208 17
imp 24209 89
all 24210
imp 24211 89
= 24208 5
imp 24213 89
all 24214
imp 24215 89
imp 927 24216
imp 24212 24217
all 24218
spec 935 937 3837
spec 24219 1 24220
spec 24207 142 24221
imp 10075 1527
all 24223
all 24224
= 10123 10084
imp 24226 89
all 24227
imp 24228 89
+ 10089 10121
= 17 24230
imp 24231 89
all 24232
imp 24233 89
imp 24234 89
imp 24229 24235
imp 24236 89
imp 24237 89
imp 24225 24238
imp 24239 89
imp 24240 89
imp 763 24241
imp 24242 89
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
all 24247
imp 24248 89
= 592 542
imp 24250 89
all 24251
imp 24252 89
= 3396 549
imp 24254 89
all 24255
imp 24256 89
imp 10117 2839
all 24258
all 24259
s 11192
+ 24261 1
= 24262 10125
imp 24263 89
all 24264
imp 24265 89
+ 10130 11192
= 17 24267
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
imp 24266 24272
imp 24273 89
imp 24274 89
imp 24260 24275
imp 24276 89
imp 24277 89
imp 763 24278
imp 24279 89
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 17597 24193
imp 24286 24287
imp 24257 24288
= 4477 720
imp 24290 89
all 24291
imp 24292 89
imp 10162 2570
all 24294
all 24295
imp 24296 10181
imp 24297 89
imp 24298 89
imp 763 24299
imp 24300 89
imp 24301 89
all 24302
imp 24303 89
imp 24304 89
all 24305
imp 24306 89
imp 17629 927
imp 24307 24308
imp 24293 24309
all 24310
imp 10205 3230
all 24312
all 24313
imp 24314 10224
imp 24315 89
imp 24316 89
imp 763 24317
imp 24318 89
imp 24319 89
all 24320
imp 24321 89
imp 24322 89
all 24323
imp 24324 89
imp 3856 927
imp 24325 24326
imp 10201 24327
all 24328
all 24329
imp 5969 1199
imp 24331 89
imp 24332 89
imp 763 24333
imp 24334 89
imp 24335 89
all 24336
imp 24337 89
imp 24338 89
all 24339
imp 24340 89
imp 3953 927
imp 24341 24342
imp 147 24343
all 24344
all 24345
all 24346
spec 1231 542 3837
spec 24347 313 24348
spec 24330 394 24349
spec 24311 937 24350
spec 24289 1 24351
= 1503 142
imp 24353 89
all 24354
imp 24355 89
imp 24356 89
spec 8838 127 8839
mp 24357 24358 3837
mp 24253 24352 24359
imp 2428 1199
imp 24361 89
imp 24362 89
imp 763 24363
imp 24364 89
imp 24365 89
all 24366
imp 24367 89
imp 24368 89
all 24369
imp 24370 89
= 10280 10125
imp 24372 89
all 24373
imp 24374 89
+ 10130 10278
= 17 24376
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
imp 24375 24381
imp 24382 89
imp 24383 89
imp 24260 24384
imp 24385 89
imp 24386 89
imp 763 24387
imp 24388 89
imp 24389 89
all 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 2853 24395
spec 22471 127 22472
spec 24396 5 24397
mp 24371 24398 3837
mp 24249 24360 24399
mp 17569 24400 3837
mp 24201 24222 24401
spec 17598 1 3837
mp 17569 24403 3837
mp 398 24402 24404
mp 24163 24197 24405
intro 24406
imp 2853 1542
spec 24408 5 3837
mp 24371 24409 3837
mp 24012 24407 24410
mp 89 3837 24411
intro 24412
gen 24413
mp 24154 24159 24414
intro 24415
dne 24416
mp 89 3837 24417
intro 24418
gen 24419
mp 8676 8681 24420
intro 24421
dne 24422
intro 24423
dne 24424
intro 24425
mp 1330 3837 24426
imp 2439 89
all 24428
spec 24157 17 24158
imp 927 1432
imp 1685 24431
all 24432
spec 935 5 3837
spec 24433 1 24434
spec 933 142 24435
= 2816 394
imp 24437 89
all 24438
imp 24439 89
= 3396 6663
imp 24441 89
all 24442
imp 24443 89
+ 6668 394
= 17 24445
imp 24446 89
all 24447
imp 24448 89
imp 24449 89
imp 24444 24450
imp 24451 89
imp 24452 89
imp 10401 24453
imp 24454 89
imp 24455 89
imp 763 24456
imp 24457 89
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
all 24462
imp 24463 89
imp 2853 931
imp 24464 24465
imp 24440 24466
= 2546 542
imp 24468 89
all 24469
imp 24470 89
= 592 10579
imp 24472 89
all 24473
imp 24474 89
+ 10584 142
= 17 24476
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
imp 24475 24481
imp 24482 89
imp 24483 89
imp 17618 24484
imp 24485 89
imp 24486 89
imp 763 24487
imp 24488 89
imp 24489 89
all 24490
imp 24491 89
imp 24492 89
all 24493
imp 24494 89
imp 8914 927
imp 24495 24496
imp 24471 24497
all 24498
= 3202 127
imp 24500 89
all 24501
imp 24502 89
imp 8330 3230
all 24504
all 24505
= 592 8335
imp 24507 89
all 24508
imp 24509 89
+ 8340 142
= 17 24511
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
imp 24510 24516
imp 24517 89
imp 24518 89
imp 24506 24519
imp 24520 89
imp 24521 89
imp 763 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
all 24528
imp 24529 89
imp 24530 24326
imp 24503 24531
all 24532
all 24533
spec 24347 394 24348
spec 24534 127 24535
spec 24499 5 24536
spec 24467 1 24537
mp 24356 24538 3837
mp 10390 24539 3837
mp 2439 24540 3837
mp 927 24436 24541
spec 396 17 3837
spec 24408 1 3837
mp 2439 24544 3837
mp 1380 24543 24545
intro 24546
mp 398 24542 24547
mp 19034 3837 24548
intro 24549
gen 24550
mp 24429 24430 24551
intro 24552
dne 24553
intro 24554
gen 24555
intro 24556
mp 1331 24427 24557
intro 24558
intro 24559
intro 24560
intro 24561
intro 24562
gen 24563
gen 24564
gen 24565
gen 24566
gen 24567
mp 1343 24152 24568
intro 24569
spec 270 1 3837
= 142 208
imp 24572 89
all 24573
spec 213 127 3837
mp 1387 24575 3837
* 163 208
= 24577 235
* 161 208
= 24579 12865
= 161 127
imp 24580 24581
* 1138 208
= 24583 236
= 1138 5
imp 24584 24585
all 24586
spec 244 163 3837
spec 24587 17 24588
spec 24582 1 24589
= 24174 268
* 2917 17
= 24592 1
spec 13104 17 13105
subst 24593 161 2740 24594 3837
= 1 24592
* 13532 17
= 24597 1
* 142 2735
= 24599 1
* 142 70
= 24174 24601
spec 15416 5 15417
spec 24602 142 24603
subst 13088 13078 16312 24604 13083
subst 24600 13078 13089 13095 24605
subst 24600 13089 13087 13094 24606
* 142 13060
= 24608 1428
refl 16332
law 24610
subst 24609 2124 1799 13117 24611
* 13532 1
* 142 1283
= 24613 24614
spec 15416 142 15417
spec 24615 5 24616
subst 24598 16332 16312 24612 24617
subst 24598 16312 13087 24607 24618
= 24592 1379
refl 16295
law 24621
subst 24620 2217 13086 13106 24622
subst 24593 16309 13087 24619 24623
subst 24596 16295 13087 24624 24622
subst 13080 13087 16295 24625 13096
subst 13080 16295 2740 24595 24626
subst 24591 142 208 3837 24627
mp 24578 24590 24628
mp 13708 3837 24629
intro 24630
gen 24631
mp 24574 24576 24632
intro 24633
dne 24634
mp 924 24571 24635
intro 24636
mp 272 3837 24637
intro 24638
gen 24639
mp 1238 3837 24640
intro 24641
dne 24642
intro 24643
intro 24644
gen 24645
gen 24646
gen 24647
mp 1244 24570 24648
intro 24649
spec 24157 1 24158
imp 1530 10358
imp 24652 89
imp 24653 89
imp 763 24654
imp 24655 89
imp 24656 89
all 24657
imp 24658 89
imp 24659 89
all 24660
imp 24661 89
= 15244 1298
imp 24663 89
all 24664
imp 24665 89
+ 1303 13065
= 17 24667
imp 24668 89
all 24669
imp 24670 89
imp 24671 89
imp 24666 24672
imp 24673 89
imp 24674 89
imp 1530 24675
imp 24676 89
imp 24677 89
imp 763 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
s 11402
+ 24687 1
= 24688 3236
imp 24689 89
all 24690
imp 24691 89
+ 3241 11402
= 17 24693
imp 24694 89
all 24695
imp 24696 89
imp 24697 89
imp 24692 24698
imp 24699 89
imp 24700 89
imp 9178 24701
imp 24702 89
imp 24703 89
imp 763 24704
imp 24705 89
imp 24706 89
all 24707
imp 24708 89
imp 24709 89
all 24710
imp 24711 89
imp 9189 20123
imp 24712 24713
imp 9667 10414
imp 24715 89
imp 24716 89
imp 763 24717
imp 24718 89
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 9678 119
imp 24725 24726
all 24727
imp 3845 1082
imp 24729 89
imp 24730 89
imp 763 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
imp 24736 89
all 24737
imp 24738 89
imp 3856 119
imp 24739 24740
all 24741
all 24742
spec 1098 542 3837
spec 24743 142 24744
spec 24728 268 24745
spec 24714 17 24746
imp 541 2839
all 24748
all 24749
= 24688 9313
imp 24751 89
all 24752
imp 24753 89
+ 9318 11402
= 17 24755
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
imp 24754 24760
imp 24761 89
imp 24762 89
imp 24750 24763
imp 24764 89
imp 24765 89
imp 763 24766
imp 24767 89
imp 24768 89
all 24769
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
+ 1511 549
= 184 24775
imp 24776 89
all 24777
imp 24778 89
imp 24779 2839
all 24780
all 24781
s 12869
+ 24783 1
+ 810 394
s 24785
* 24786 5
s 24787
= 24784 24788
imp 24789 89
all 24790
imp 24791 89
* 1 24788
+ 24793 12869
= 17 24794
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
imp 24792 24799
imp 24800 89
imp 24801 89
imp 24782 24802
imp 24803 89
imp 24804 89
imp 763 24805
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
imp 24810 89
all 24811
imp 24812 89
imp 3050 24813
imp 15239 2570
all 24815
all 24816
s 12801
+ 24818 1
= 24819 15248
imp 24820 89
all 24821
imp 24822 89
+ 15253 12801
= 17 24824
imp 24825 89
all 24826
imp 24827 89
imp 24828 89
imp 24823 24829
imp 24830 89
imp 24831 89
imp 24817 24832
imp 24833 89
imp 24834 89
imp 763 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 24840 89
all 24841
imp 24842 89
imp 3913 24843
all 24844
= 4477 3236
imp 24846 89
all 24847
imp 24848 89
+ 3241 542
= 17 24850
imp 24851 89
all 24852
imp 24853 89
imp 24854 89
imp 24849 24855
imp 24856 89
imp 24857 89
imp 10379 24858
imp 24859 89
imp 24860 89
imp 763 24861
imp 24862 89
imp 24863 89
all 24864
imp 24865 89
imp 24866 89
all 24867
imp 24868 89
imp 15280 3230
all 24870
all 24871
imp 24872 15301
imp 24873 89
imp 24874 89
imp 763 24875
imp 24876 89
imp 24877 89
all 24878
imp 24879 89
imp 24880 89
all 24881
imp 24882 89
imp 4016 24883
all 24884
all 24885
imp 17597 24886
imp 1134 3939
all 24888
all 24889
imp 24890 1158
imp 24891 89
imp 24892 89
imp 763 24893
imp 24894 89
imp 24895 89
all 24896
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
imp 4644 24901
all 24902
all 24903
imp 3913 24904
all 24905
spec 1175 542 3837
spec 24906 394 24907
spec 24887 127 24908
mp 24869 24909 3837
spec 24845 5 24910
spec 24814 1 24911
mp 3659 24912 3837
subst 24774 505 142 3837 24913
mp 24686 24747 24914
mp 24662 24915 3837
= 268 268
= 1428 2124
imp 24918 89
spec 24919 1 3837
mp 24917 24920 13861
intro 24921
subst 1287 268 17 24916 24922
mp 2150 3837 24923
intro 24924
gen 24925
mp 8678 24651 24926
intro 24927
dne 24928
mp 272 3837 24929
intro 24930
gen 24931
mp 146 3837 24932
intro 24933
dne 24934
intro 24935
intro 24936
intro 24937
gen 24938
gen 24939
gen 24940
gen 24941
gen 24942
mp 1232 24650 24943
intro 24944
+ 720 876
= 184 24946
imp 24947 89
all 24948
imp 24949 89
imp 24950 1115
all 24951
all 24952
+ 542 591
s 24954
* 24955 5
s 24956
= 1140 24957
imp 24958 89
all 24959
imp 24960 89
* 1 24957
+ 24962 1138
= 17 24963
imp 24964 89
all 24965
imp 24966 89
imp 24967 89
imp 24961 24968
imp 24969 89
imp 24970 89
imp 24953 24971
imp 24972 89
imp 24973 89
imp 763 24974
imp 24975 89
imp 24976 89
all 24977
imp 24978 89
imp 24979 89
all 24980
imp 24981 89
imp 21872 24982
all 24983
imp 1171 24984
all 24985
+ 549 0
= 184 24987
imp 24988 89
all 24989
imp 24990 89
imp 24991 1027
all 24992
all 24993
+ 394 0
s 24995
* 24996 5
s 24997
= 15179 24998
imp 24999 89
all 25000
imp 25001 89
* 1 24998
+ 25003 2217
= 17 25004
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
imp 25002 25009
imp 25010 89
imp 25011 89
imp 24994 25012
imp 25013 89
imp 25014 89
imp 763 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 25020 89
all 25021
imp 25022 89
imp 20858 25023
all 25024
ind 1171
+ 720 0
= 184 25027
imp 25028 89
all 25029
imp 25030 89
imp 25031 1115
all 25032
all 25033
+ 542 0
s 25035
* 25036 5
s 25037
= 695 25038
imp 25039 89
all 25040
imp 25041 89
* 1 25038
+ 25043 127
= 17 25044
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
imp 25042 25049
imp 25050 89
imp 25051 89
imp 25034 25052
imp 25053 89
imp 25054 89
imp 763 25055
imp 25056 89
imp 25057 89
all 25058
imp 25059 89
imp 25060 89
all 25061
imp 25062 89
= 1 69
imp 9291 980
spec 982 127 3837
spec 25065 1 25066
mp 20858 25067 3837
subst 3823 1 51 25068 5903
spec 53 5 3837
subst 17844 51 1 25069 25070
refl 59
law 25072
subst 25064 59 5 25071 25073
imp 541 1115
all 25075
all 25076
= 3396 9313
imp 25078 89
all 25079
imp 25080 89
+ 9318 394
= 17 25082
imp 25083 89
all 25084
imp 25085 89
imp 25086 89
imp 25081 25087
imp 25088 89
imp 25089 89
imp 25077 25090
imp 25091 89
imp 25092 89
imp 763 25093
imp 25094 89
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
all 25099
imp 25100 89
+ 17 0
= 1 18261
add0 17
law 25104
refl 25102
law 25106
subst 25103 25102 17 25105 25107
subst 25101 17 25102 25108 3837
subst 25063 5 59 25074 25109
intro 25110
gen 25111
mp 25025 25026 25112
imp 21156 1265
all 25114
all 25115
imp 25116 21175
imp 25117 89
imp 25118 89
imp 763 25119
imp 25120 89
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
all 25125
imp 25126 89
= 5 12984
imp 25128 89
imp 2439 25129
imp 25130 89
imp 25131 89
all 25132
imp 25133 89
imp 25127 25134
imp 880 1527
all 25136
all 25137
imp 25138 996
imp 25139 89
imp 25140 89
imp 763 25141
imp 25142 89
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
all 25147
imp 25148 89
= 5 12541
imp 25150 89
imp 3050 25151
imp 25152 89
imp 25153 89
all 25154
imp 25155 89
imp 25149 25156
all 25157
spec 1068 142 3837
spec 25158 5 25159
spec 25135 1 25160
mp 21872 25161 3837
+ 810 1296
= 184 25163
imp 25164 89
all 25165
imp 25166 89
imp 25167 1265
all 25168
all 25169
+ 549 593
s 25171
* 25172 5
s 25173
= 22743 25174
imp 25175 89
all 25176
imp 25177 89
* 1 25174
+ 25179 12981
= 17 25180
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
imp 25178 25185
imp 25186 89
imp 25187 89
imp 25170 25188
imp 25189 89
imp 25190 89
imp 763 25191
imp 25192 89
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
all 25197
imp 25198 89
+ 1249 3234
= 184 25200
imp 25201 89
all 25202
imp 25203 89
imp 25204 1527
all 25205
all 25206
s 24946
* 25208 5
s 25209
= 695 25210
imp 25211 89
all 25212
imp 25213 89
* 1 25210
+ 25215 127
= 17 25216
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
imp 25214 25221
imp 25222 89
imp 25223 89
imp 25207 25224
imp 25225 89
imp 25226 89
imp 763 25227
imp 25228 89
imp 25229 89
all 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
* 268 394
* 2124 542
= 25237 1
* 127 10067
* 142 937
= 25240 1428
subst 2025 5 10067 3837 4851
refl 25239
law 25243
subst 25241 10067 5 25242 25244
* 1 884
= 1 25240
= 25240 1
* 1058 394
spec 15404 394 15405
= 25237 12984
refl 25236
law 25252
subst 25251 268 1058 13859 25253
= 1 25237
spec 13316 394 15418
subst 25255 25236 25239 25256 25253
subst 25248 25236 25249 25254 25257
subst 25248 25249 25246 25250 25258
subst 25247 25239 25246 25259 25244
subst 25238 25249 25246 25250 25254
subst 25238 25246 25239 25260 25261
subst 25238 25239 163 25245 25262
imp 541 1527
all 25264
all 25265
* 11402 810
s 25267
+ 25268 1
= 25269 9313
imp 25270 89
all 25271
imp 25272 89
+ 9318 25267
= 17 25274
imp 25275 89
all 25276
imp 25277 89
imp 25278 89
imp 25273 25279
imp 25280 89
imp 25281 89
imp 25266 25282
imp 25283 89
imp 25284 89
imp 763 25285
imp 25286 89
imp 25287 89
all 25288
imp 25289 89
imp 25290 89
all 25291
imp 25292 89
s 148
+ 142 183
+ 394 127
s 25296
= 25297 1
+ 51 20018
+ 394 313
= 1 25300
= 25300 1
+ 51 17
+ 142 25303
+ 394 22933
= 25305 1
+ 51 148
+ 51 25296
= 25308 246
spec 19491 17 19492
refl 25307
law 25311
subst 25309 148 20018 25310 25312
+ 394 246
+ 51 1344
= 25314 25315
spec 19723 51 19724
spec 25316 17 25317
subst 25306 25307 25299 25313 25318
= 25300 1344
= 313 1
+ 17 51
spec 19763 51 19764
= 1 22967
= 22967 1
s 25102
= 22972 208
refl 25326
law 25328
subst 25327 25102 17 25105 25329
addS 17 0
law 25331
subst 25325 25326 183 25330 25332
refl 25322
law 25334
subst 25324 25322 183 25333 25335
subst 25321 25322 25303 25323 25336
refl 25295
law 25338
subst 25320 183 25303 25337 25339
subst 25302 25304 25299 25319 25340
subst 25301 25295 25299 25341 25339
+ 20018 51
+ 127 394
+ 25344 51
= 25345 1
+ 17 22935
+ 127 246
+ 51 128
= 25348 25349
+ 142 8
+ 5 143
= 25351 25352
all 25353
spec 34 17 3837
spec 25354 51 25355
spec 25350 142 25356
+ 17 22969
+ 394 51
+ 127 25359
= 25360 128
spec 19491 51 19492
refl 25358
law 25363
subst 25361 22969 22935 25362 25364
+ 25344 1
+ 127 1344
= 25366 25367
= 20216 25351
all 25369
spec 23 17 3837
spec 25370 142 25371
spec 25368 51 25372
subst 25346 25358 25347 25365 25373
subst 25346 25347 25299 25357 25374
s 20018
= 1 25345
+ 20018 0
s 25378
+ 25344 0
s 25380
= 25381 208
add0 20018
law 25383
refl 25379
law 25385
subst 25382 25378 20018 25384 25386
addS 20018 0
law 25388
subst 25346 25379 25376 25387 25389
refl 25343
law 25391
subst 25377 25343 25376 25390 25392
= 25297 208
refl 25294
law 25395
subst 25394 148 20018 25310 25396
subst 25298 25376 25343 25393 25397
subst 25298 25343 25299 25375 25398
subst 25298 25299 25295 25342 25399
+ 810 549
= 184 25401
imp 25402 89
all 25403
imp 25404 89
imp 25405 1265
all 25406
all 25407
s 12083
* 25409 5
s 25410
= 15244 25411
imp 25412 89
all 25413
imp 25414 89
* 1 25411
+ 25416 13065
= 17 25417
imp 25418 89
all 25419
imp 25420 89
imp 25421 89
imp 25415 25422
imp 25423 89
imp 25424 89
imp 25408 25425
imp 25426 89
imp 25427 89
imp 763 25428
imp 25429 89
imp 25430 89
all 25431
imp 25432 89
imp 25433 89
all 25434
imp 25435 89
+ 1249 720
= 184 25437
imp 25438 89
all 25439
imp 25440 89
imp 25441 1527
all 25442
all 25443
s 1130
* 25445 5
s 25446
= 695 25447
imp 25448 89
all 25449
imp 25450 89
* 1 25447
+ 25452 127
= 17 25453
imp 25454 89
all 25455
imp 25456 89
imp 25457 89
imp 25451 25458
imp 25459 89
imp 25460 89
imp 25444 25461
imp 25462 89
imp 25463 89
imp 763 25464
imp 25465 89
imp 25466 89
all 25467
imp 25468 89
imp 25469 89
all 25470
imp 25471 89
s 25437
= 184 25473
imp 25474 89
all 25475
imp 25476 89
imp 25477 1527
all 25478
all 25479
s 25445
* 25481 5
s 25482
= 10249 25483
imp 25484 89
all 25485
imp 25486 89
* 1 25483
+ 25488 10247
= 17 25489
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
imp 25487 25494
imp 25495 89
imp 25496 89
imp 25480 25497
imp 25498 89
imp 25499 89
imp 763 25500
imp 25501 89
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
all 25506
imp 25507 89
imp 25472 25508
spec 10306 148 10307
spec 25509 268 25510
= 24784 25447
imp 25512 89
all 25513
imp 25514 89
+ 25452 12869
= 17 25516
imp 25517 89
all 25518
imp 25519 89
imp 25520 89
imp 25515 25521
imp 25522 89
imp 25523 89
imp 25444 25524
imp 25525 89
imp 25526 89
imp 763 25527
imp 25528 89
imp 25529 89
all 25530
imp 25531 89
imp 25532 89
all 25533
imp 25534 89
imp 2439 25535
spec 25536 1 3837
mp 1279 25537 3837
mp 25436 25511 25538
subst 25293 25294 25295 25400 25539
subst 25235 25236 163 25263 25540
intro 25541
mp 21873 3837 3837
intro 25543
intro 25544
mp 21875 3837 25545
intro 25546
dne 25547
mp 21873 25542 25548
intro 25549
mp 1279 3837 3837
intro 25551
intro 25552
mp 21875 3837 25553
intro 25554
dne 25555
mp 1279 25550 25556
intro 25557
mp 21876 25558 3837
mp 25199 3837 25559
intro 25560
gen 25561
mp 21878 25162 25562
intro 25563
dne 25564
intro 25565
gen 25566
intro 25567
gen 25568
mp 24986 25113 25569
intro 25570
gen 25571
gen 25572
gen 25573
mp 1176 24945 25574
intro 25575
= 592 21161
imp 25577 89
all 25578
imp 25579 89
+ 21166 142
= 17 25581
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
imp 25580 25586
imp 25587 89
imp 25588 89
imp 21839 25589
imp 25590 89
imp 25591 89
imp 763 25592
imp 25593 89
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
all 25598
imp 25599 89
imp 21850 119
imp 25600 25601
all 25602
all 25603
imp 1097 25604
all 25605
= 592 750
imp 25607 89
all 25608
imp 25609 89
+ 755 142
= 17 25611
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
imp 25610 25616
imp 25617 89
imp 25618 89
imp 1746 25619
imp 25620 89
imp 25621 89
imp 763 25622
imp 25623 89
imp 25624 89
all 25625
imp 25626 89
imp 25627 89
all 25628
imp 25629 89
imp 1757 119
imp 25630 25631
all 25632
all 25633
ind 1097
imp 20858 980
spec 982 17 3837
spec 25636 1 25637
mp 1757 25638 3837
subst 3823 1 51 25639 5903
spec 25636 5 25637
mp 25630 25641 3837
subst 2232 51 1 25640 25642
intro 25643
intro 25644
gen 25645
gen 25646
mp 25634 25635 25647
= 17 12886
imp 25649 89
imp 17742 25650
imp 25651 89
imp 25652 89
all 25653
imp 10075 1115
all 25655
all 25656
imp 25657 21215
imp 25658 89
imp 25659 89
imp 763 25660
imp 25661 89
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
all 25666
imp 25667 89
imp 1323 21874
imp 25669 89
imp 25670 89
all 25671
imp 25672 89
imp 25668 25673
imp 21358 996
imp 25675 89
imp 25676 89
imp 763 25677
imp 25678 89
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 1586 25129
imp 25686 89
imp 25687 89
all 25688
imp 25689 89
imp 25685 25690
all 25691
spec 1068 127 3837
spec 25692 17 25693
spec 25674 5 25694
mp 25600 25695 3837
= 17 10067
imp 25697 89
imp 1323 25698
imp 25699 89
imp 25700 89
all 25701
= 592 10084
imp 25703 89
all 25704
imp 25705 89
+ 10089 142
= 17 25707
imp 25708 89
all 25709
imp 25710 89
imp 25711 89
imp 25706 25712
imp 25713 89
imp 25714 89
imp 25657 25715
imp 25716 89
imp 25717 89
imp 763 25718
imp 25719 89
imp 25720 89
all 25721
imp 25722 89
imp 25723 89
all 25724
imp 25725 89
imp 10117 1265
all 25727
all 25728
imp 25729 22310
imp 25730 89
imp 25731 89
imp 763 25732
imp 25733 89
imp 25734 89
all 25735
imp 25736 89
imp 25737 89
all 25738
imp 25739 89
imp 17569 25129
imp 25741 89
imp 25742 89
all 25743
imp 25744 89
imp 25740 25745
spec 25158 127 25159
spec 25746 5 25747
mp 25726 25748 3837
= 12992 1
mp 25697 3837 3837
intro 25751
intro 25752
mp 25699 3837 25753
intro 25754
dne 25755
subst 2006 17 10067 25756 9856
= 12992 12984
imp 1295 9452
imp 25759 89
imp 25760 89
imp 763 25761
imp 25762 89
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
= 3396 3236
imp 25770 89
all 25771
imp 25772 89
+ 3241 394
= 17 25774
imp 25775 89
all 25776
imp 25777 89
imp 25778 89
imp 25773 25779
imp 25780 89
imp 25781 89
imp 10379 25782
imp 25783 89
imp 25784 89
imp 763 25785
imp 25786 89
imp 25787 89
all 25788
imp 25789 89
imp 25790 89
all 25791
imp 25792 89
imp 17569 2232
imp 25793 25794
imp 17597 119
imp 10425 25796
all 25797
spec 25798 5 3837
spec 25795 1 25799
= 127 768
imp 25801 89
imp 25769 25802
mp 25769 3837 3837
intro 25804
intro 25805
mp 25803 3837 25806
intro 25807
dne 25808
mp 25769 25800 25809
mp 1323 3837 3837
intro 25811
intro 25812
mp 25699 3837 25813
intro 25814
dne 25815
mp 1323 25810 25816
refl 768
law 25818
subst 25758 5 1 25817 25819
subst 25750 10067 17 25757 25820
mp 25801 3837 3837
intro 25822
intro 25823
mp 25803 3837 25824
intro 25825
dne 25826
subst 5521 768 17 25821 25827
mp 13956 3837 25828
intro 25829
gen 25830
mp 25702 25749 25831
intro 25832
dne 25833
mp 37 3837 25834
intro 25835
gen 25836
mp 25654 25696 25837
intro 25838
dne 25839
intro 25840
intro 25841
gen 25842
gen 25843
intro 25844
gen 25845
mp 25606 25648 25846
gen 25847
mp 1099 25576 25848
intro 25849
imp 25654 89
= 127 10067
imp 25852 89
imp 1323 25853
imp 25854 89
imp 25855 89
all 25856
imp 25857 89
* 593 17
s 25859
= 7 25860
imp 25861 89
all 25862
imp 25863 89
* 1 25860
+ 25865 5
= 127 25866
imp 25867 89
all 25868
imp 25869 89
imp 25870 89
imp 25864 25871
imp 25872 89
imp 25873 89
all 25874
= 394 348
imp 25876 89
all 25877
imp 25878 89
imp 25879 89
imp 337 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
all 25885
spec 365 5 3837
spec 25886 1 25887
spec 363 127 25888
= 142 12984
imp 25890 89
imp 17569 25891
imp 25892 89
imp 25893 89
all 25894
imp 25895 89
spec 25894 1 3837
= 142 756
imp 25898 89
all 25899
imp 25900 89
imp 25901 89
imp 754 25902
imp 25903 89
= 542 348
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
imp 337 25909
imp 25910 89
= 542 1107
imp 25912 89
all 25913
imp 25914 89
imp 25915 89
imp 1106 25916
imp 25917 89
imp 25911 25918
imp 1180 25919
all 25920
all 25921
= 184 1185
imp 25923 89
all 25924
imp 25925 89
+ 1190 17
= 142 25927
imp 25928 89
all 25929
imp 25930 89
imp 25931 89
imp 25926 25932
imp 25933 89
imp 25934 89
imp 25922 25935
imp 25936 89
imp 25937 89
imp 25904 25938
imp 25939 89
imp 25940 89
all 25941
imp 25942 89
spec 1321 17 3837
= 748 21685
imp 25945 89
all 25946
imp 25947 89
* 1 21685
+ 25949 51
= 127 25950
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
imp 25948 25955
imp 25956 89
* 771 142
s 25958
= 1014 25959
imp 25960 89
all 25961
imp 25962 89
* 1 25959
+ 25964 1012
= 394 25965
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
imp 25963 25970
imp 25971 89
imp 834 25972
imp 1011 25973
all 25974
all 25975
imp 25976 25874
imp 25977 89
imp 25978 89
imp 25957 25979
imp 25980 89
spec 25941 5 3837
mp 25957 3837 3837
= 695 3234
imp 25984 89
all 25985
imp 25986 89
= 7 414
imp 25988 89
all 25989
imp 25990 89
* 1 414
+ 25992 5
= 542 25993
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
imp 25991 25998
imp 25999 89
* 1907 394
s 26001
= 1102 26002
imp 26003 89
all 26004
imp 26005 89
* 1 26002
+ 26007 1100
= 542 26008
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
imp 26006 26013
imp 26014 89
imp 26000 26015
imp 25987 26016
= 1252 5337
imp 26018 89
all 26019
imp 26020 89
+ 5342 1250
= 549 26022
imp 26023 89
all 26024
imp 26025 89
imp 26026 89
imp 26021 26027
imp 26028 89
imp 558 26029
imp 10117 26030
all 26031
spec 26032 5 3837
spec 26017 1 26033
imp 7965 17908
imp 4109 26035
= 592 17
imp 26037 89
all 26038
imp 26039 89
imp 123 3425
imp 26040 26041
all 26042
spec 140 6 3837
spec 26043 542 26044
spec 26036 876 26045
mp 1011 26046 3837
mp 7953 26047 7982
mp 21156 26034 26048
mp 834 26049 3837
intro 26050
intro 26051
gen 26052
gen 26053
mp 25976 3837 26054
mp 25873 26055 3837
intro 26056
mp 25978 25983 26057
intro 26058
mp 25981 25982 26059
intro 26060
mp 25943 25944 26061
intro 26062
mp 1323 3837 26063
* 5645 17
s 26065
= 939 26066
imp 26067 89
all 26068
imp 26069 89
* 1 26066
+ 26071 937
= 127 26072
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
imp 26070 26077
imp 26078 89
= 592 26066
imp 26080 89
all 26081
imp 26082 89
+ 26071 142
= 127 26084
imp 26085 89
all 26086
imp 26087 89
imp 26088 89
imp 26083 26089
imp 26090 89
* 10082 127
s 26092
= 3396 26093
imp 26094 89
all 26095
imp 26096 89
* 1 26093
+ 26098 394
= 142 26099
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
imp 26097 26104
imp 26105 89
= 7 26093
imp 26107 89
all 26108
imp 26109 89
+ 26098 5
= 142 26111
imp 26112 89
all 26113
imp 26114 89
imp 26115 89
imp 26110 26116
imp 26117 89
imp 26118 5521
imp 26106 26119
* 7994 142
s 26121
= 184 26122
imp 26123 89
all 26124
imp 26125 89
* 1 26122
+ 26127 17
= 394 26128
imp 26129 89
all 26130
imp 26131 89
imp 26132 89
imp 26126 26133
imp 26134 89
= 7 26122
imp 26136 89
all 26137
imp 26138 89
+ 26127 5
= 394 26140
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 26139 26145
imp 26146 89
imp 26147 119
imp 26135 26148
all 26149
= 184 414
imp 26151 89
all 26152
imp 26153 89
+ 25992 17
= 542 26155
imp 26156 89
all 26157
imp 26158 89
imp 26159 89
imp 26154 26160
imp 26161 89
imp 26000 119
imp 26162 26163
all 26164
all 26165
= 549 492
imp 26167 89
all 26168
imp 26169 89
imp 26170 89
imp 490 26171
imp 26172 89
= 549 647
imp 26174 89
all 26175
imp 26176 89
imp 26177 89
imp 646 26178
imp 26179 89
imp 26180 119
imp 26173 26181
all 26182
all 26183
all 26184
spec 660 17 3837
spec 26185 5 26186
spec 26166 591 26187
spec 26150 127 26188
spec 26120 10067 26189
mp 26091 26190 3837
= 3396 593
imp 26192 89
all 26193
imp 26194 89
= 4477 876
imp 26196 89
all 26197
imp 26198 89
* 876 127
s 26200
= 7 26201
imp 26202 89
all 26203
imp 26204 89
* 1 26201
+ 26206 5
= 142 26207
imp 26208 89
all 26209
imp 26210 89
imp 26211 89
imp 26205 26212
imp 26213 89
= 847 26093
imp 26215 89
all 26216
imp 26217 89
+ 26098 845
= 142 26219
imp 26220 89
all 26221
imp 26222 89
imp 26223 89
imp 26218 26224
imp 26225 89
imp 26214 26226
imp 26199 26227
imp 21156 25973
all 26229
spec 26230 142 3837
spec 26228 1 26231
spec 107 591 3837
mp 26195 26232 26233
mp 25873 26234 3837
mp 26079 26191 26235
mp 25852 26064 26236
intro 26237
mp 25855 25897 26238
intro 26239
mp 25896 3837 26240
intro 26241
gen 26242
mp 25875 25889 26243
intro 26244
dne 26245
intro 26246
mp 995 3837 3837
intro 26248
intro 26249
mp 997 3837 26250
intro 26251
dne 26252
mp 995 26247 26253
intro 26254
mp 883 3837 3837
intro 26256
intro 26257
mp 997 3837 26258
intro 26259
dne 26260
mp 883 26255 26261
intro 26262
mp 998 3837 3837
intro 26264
intro 26265
mp 1000 3837 26266
intro 26267
dne 26268
mp 998 26263 26269
intro 26270
mp 763 3837 3837
intro 26272
intro 26273
mp 1000 3837 26274
intro 26275
dne 26276
mp 763 26271 26277
intro 26278
mp 1001 26279 3837
mp 25858 3837 26280
intro 26281
gen 26282
mp 1003 3837 26283
intro 26284
dne 26285
mp 25851 3837 26286
intro 26287
gen 26288
mp 1006 3837 26289
intro 26290
dne 26291
intro 26292
gen 26293
gen 26294
gen 26295
mp 1069 25850 26296
intro 26297
= 5 51
= 17 51
= 592 21685
imp 26301 89
all 26302
imp 26303 89
+ 25949 142
= 127 26305
imp 26306 89
all 26307
imp 26308 89
imp 26309 89
imp 26304 26310
imp 26311 89
= 7 21685
imp 26313 89
all 26314
imp 26315 89
+ 25949 5
= 127 26317
imp 26318 89
all 26319
imp 26320 89
imp 26321 89
imp 26316 26322
imp 26323 89
imp 26324 13987
imp 26312 26325
= 184 21758
imp 26327 89
all 26328
imp 26329 89
* 1 21758
+ 26331 17
= 142 26332
imp 26333 89
all 26334
imp 26335 89
imp 26336 89
imp 26330 26337
imp 26338 89
= 7 21758
imp 26340 89
all 26341
imp 26342 89
+ 26331 5
= 142 26344
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
imp 26343 26349
imp 26350 89
imp 26351 119
imp 26339 26352
all 26353
= 542 492
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
imp 490 26359
imp 26360 89
= 542 647
imp 26362 89
all 26363
imp 26364 89
imp 26365 89
imp 646 26366
imp 26367 89
imp 26368 119
imp 26361 26369
all 26370
all 26371
all 26372
spec 660 5 3837
spec 26373 1 26374
spec 658 0 26375
spec 26354 17 26376
spec 26326 51 26377
mp 967 26378 3837
mp 763 26379 3837
intro 26380
mp 967 3837 3837
intro 26382
intro 26383
mp 969 3837 26384
intro 26385
dne 26386
mp 967 26381 26387
intro 26388
mp 955 3837 3837
intro 26390
intro 26391
mp 969 3837 26392
intro 26393
dne 26394
mp 955 26389 26395
intro 26396
mp 970 3837 3837
intro 26398
intro 26399
mp 972 3837 26400
intro 26401
dne 26402
mp 970 26397 26403
intro 26404
mp 972 3837 26274
intro 26406
dne 26407
mp 763 26405 26408
intro 26409
mp 973 26410 3837
mp 26300 3837 26411
intro 26412
gen 26413
mp 975 3837 26414
intro 26415
dne 26416
mp 26299 3837 26417
intro 26418
gen 26419
mp 978 3837 26420
intro 26421
dne 26422
intro 26423
gen 26424
gen 26425
mp 983 26298 26426
intro 26427
= 13315 17
spec 12688 59 3837
* 394 69
= 26431 1
* 13060 5
= 26433 1
= 26433 64
refl 13314
law 26436
subst 26435 2124 127 3837 26437
subst 26434 268 17 3837 26438
= 1 26433
spec 13550 1 13556
subst 26440 13314 13315 26441 26437
subst 26432 13314 17 26439 26442
mp 26429 26430 26443
intro 26444
mp 12690 3837 26445
intro 26446
gen 26447
mp 271 3837 26448
intro 26449
dne 26450
mp 1685 3837 26451
intro 26452
gen 26453
mp 271 3837 26454
intro 26455
dne 26456
intro 26457
intro 26458
gen 26459
gen 26460
gen 26461
mp 936 26428 26462
intro 26463
imp 1007 89
all 26465
imp 26466 89
imp 921 26467
all 26468
imp 979 89
all 26470
imp 26471 89
ind 921
spec 26470 51 3837
spec 802 1 3837
mp 802 26474 26475
intro 26476
mp 26472 26473 26477
imp 21850 89
all 26479
imp 26480 89
spec 26479 1379 3837
= 21282 21161
imp 26483 89
all 26484
imp 26485 89
+ 21166 13283
= 17 26487
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
imp 26486 26492
imp 26493 89
imp 26494 89
imp 21839 26495
imp 26496 89
imp 26497 89
imp 763 26498
imp 26499 89
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
all 26504
imp 26505 89
imp 1057 26506
= 21330 889
imp 26508 89
all 26509
imp 26510 89
+ 894 19429
= 17 26512
imp 26513 89
all 26514
imp 26515 89
imp 26516 89
imp 26511 26517
imp 26518 89
imp 26519 89
imp 21861 26520
imp 26521 89
imp 26522 89
imp 763 26523
imp 26524 89
imp 26525 89
all 26526
imp 26527 89
imp 26528 89
all 26529
imp 26530 89
imp 1129 26531
all 26532
spec 917 17 3837
spec 26533 5 26534
spec 26507 1 26535
mp 875 26536 3837
mp 914 26482 26537
intro 26538
mp 26481 3837 26539
intro 26540
gen 26541
mp 920 3837 26542
intro 26543
dne 26544
intro 26545
gen 26546
mp 26469 26478 26547
gen 26548
mp 923 26464 26549
intro 26550
s 16049
+ 26552 1
= 26553 21161
imp 26554 89
all 26555
imp 26556 89
+ 21166 16049
= 17 26558
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
imp 26557 26563
imp 26564 89
imp 26565 89
imp 21839 26566
imp 26567 89
imp 26568 89
imp 763 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
imp 26574 89
all 26575
imp 26576 89
s 13292
+ 26578 1
= 26579 10084
imp 26580 89
all 26581
imp 26582 89
+ 10089 13292
= 17 26584
imp 26585 89
all 26586
imp 26587 89
imp 26588 89
imp 26583 26589
imp 26590 89
imp 26591 89
imp 25657 26592
imp 26593 89
imp 26594 89
imp 763 26595
imp 26596 89
imp 26597 89
all 26598
imp 26599 89
imp 26600 89
all 26601
imp 26602 89
= 7 411
imp 26604 89
all 26605
imp 26606 89
* 1 411
+ 26608 5
= 542 26609
imp 26610 89
all 26611
imp 26612 89
imp 26613 89
imp 26607 26614
imp 26615 89
imp 26616 355
imp 10075 26617
all 26618
all 26619
imp 26620 89
imp 26591 26621
imp 26622 89
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
all 26627
imp 558 355
imp 10117 26629
all 26630
all 26631
imp 26632 89
imp 22309 26633
imp 26634 89
imp 26635 89
all 26636
imp 26637 89
imp 26638 89
all 26639
imp 26640 89
= 810 722
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
imp 719 26646
imp 26647 89
imp 26648 355
imp 713 26649
all 26650
all 26651
imp 26652 89
imp 709 26653
imp 26654 89
imp 26655 89
all 26656
imp 26657 89
imp 26658 89
all 26659
imp 26660 89
all 26661
all 26662
spec 745 5 3837
spec 26663 1 26664
spec 743 313 26665
spec 26641 2740 26666
* 542 720
s 26668
+ 26669 1
= 26670 10125
imp 26671 89
all 26672
imp 26673 89
+ 10130 26668
= 17 26675
imp 26676 89
all 26677
imp 26678 89
imp 26679 89
imp 26674 26680
imp 26681 89
imp 26682 89
imp 25729 26683
imp 26684 89
imp 26685 89
imp 763 26686
imp 26687 89
imp 26688 89
all 26689
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
imp 10162 1527
all 26695
all 26696
* 549 810
s 26698
+ 26699 1
= 26700 10167
imp 26701 89
all 26702
imp 26703 89
+ 10172 26698
= 17 26705
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
imp 26704 26710
imp 26711 89
imp 26712 89
imp 26697 26713
imp 26714 89
imp 26715 89
imp 763 26716
imp 26717 89
imp 26718 89
all 26719
imp 26720 89
imp 26721 89
all 26722
imp 26723 89
= 127 756
imp 26725 89
all 26726
imp 26727 89
imp 26728 89
imp 754 26729
imp 26730 89
= 394 1257
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
imp 1256 26736
imp 26737 89
imp 25882 26738
imp 10117 26739
all 26740
all 26741
= 127 26675
imp 26743 89
all 26744
imp 26745 89
imp 26746 89
imp 26674 26747
imp 26748 89
imp 26749 89
imp 26742 26750
imp 26751 89
imp 26752 89
imp 26731 26753
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
spec 26722 5 3837
spec 26756 1 3837
= 748 21758
imp 26761 89
all 26762
imp 26763 89
+ 26331 51
= 142 26765
imp 26766 89
all 26767
imp 26768 89
imp 26769 89
imp 26764 26770
imp 26771 89
= 246 876
imp 26773 89
all 26774
imp 26775 89
= 7 3575
imp 26777 89
all 26778
imp 26779 89
+ 3580 5
= 394 26781
imp 26782 89
all 26783
imp 26784 89
imp 26785 89
imp 26780 26786
imp 26787 89
imp 26788 26324
imp 6277 26789
spec 26619 0 3837
spec 26790 51 26791
spec 250 394 3837
mp 26776 26792 26793
mp 26772 26794 3837
mp 763 3837 26795
= 5 549
imp 26797 89
* 771 394
s 26799
= 1102 26800
imp 26801 89
all 26802
imp 26803 89
* 1 26800
+ 26805 1100
= 542 26806
imp 26807 89
all 26808
imp 26809 89
imp 26810 89
imp 26804 26811
imp 26812 89
+ 771 1
= 26814 3234
imp 26815 89
all 26816
imp 26817 89
= 1908 4608
imp 26819 89
all 26820
imp 26821 89
* 1907 542
s 26823
= 7 26824
imp 26825 89
all 26826
imp 26827 89
* 1 26824
+ 26829 5
= 549 26830
imp 26831 89
all 26832
imp 26833 89
imp 26834 89
imp 26828 26835
imp 26836 89
* 1907 142
s 26838
= 7 26839
imp 26840 89
all 26841
imp 26842 89
* 1 26839
+ 26844 5
= 394 26845
imp 26846 89
all 26847
imp 26848 89
imp 26849 89
imp 26843 26850
imp 26851 89
imp 26837 26852
imp 26822 26853
imp 729 26616
imp 10162 26855
all 26856
spec 26857 6 3837
spec 26854 13304 26858
= 1908 6
imp 26860 89
all 26861
imp 26862 89
imp 17908 26863
spec 190 6 3837
spec 26864 549 26865
mp 1180 26866 3837
mp 26818 26859 26867
* 313 542
s 26869
= 7 26870
imp 26871 89
all 26872
imp 26873 89
* 1 26870
+ 26875 5
= 549 26876
imp 26877 89
all 26878
imp 26879 89
imp 26880 89
imp 26874 26881
imp 26882 89
= 1252 26824
imp 26884 89
all 26885
imp 26886 89
+ 26829 1250
= 549 26888
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
imp 26887 26893
imp 26894 89
imp 26883 26895
imp 4209 26896
* 771 549
s 26898
= 1514 26899
imp 26900 89
all 26901
imp 26902 89
* 1 26899
+ 26904 1512
= 720 26905
imp 26906 89
all 26907
imp 26908 89
imp 26909 89
imp 26903 26910
imp 26911 89
imp 729 26912
imp 3213 26913
all 26914
spec 26915 5 3837
spec 26897 1 26916
mp 1180 26917 3837
all 26857
imp 10205 820
all 26920
all 26921
= 695 4608
imp 26923 89
all 26924
imp 26925 89
imp 654 26883
imp 26926 26927
imp 26922 26928
= 184 7113
imp 26930 89
all 26931
imp 26932 89
* 183 810
s 26934
= 7 26935
imp 26936 89
all 26937
imp 26938 89
* 1 26935
+ 26940 5
= 1249 26941
imp 26942 89
all 26943
imp 26944 89
imp 26945 89
imp 26939 26946
imp 26947 89
imp 26948 729
imp 26933 26949
all 26950
all 26951
imp 26616 729
imp 10162 26953
imp 26952 26954
all 26955
* 183 1249
s 26957
= 7 26958
imp 26959 89
all 26960
imp 26961 89
* 1 26958
+ 26963 5
= 1511 26964
imp 26965 89
all 26966
imp 26967 89
imp 26968 89
imp 26962 26969
imp 26970 89
imp 26971 819
imp 541 26972
all 26973
all 26974
imp 558 819
imp 827 26976
imp 26975 26977
all 26978
all 26979
* 183 1511
s 26981
= 7 26982
imp 26983 89
all 26984
imp 26985 89
* 1 26982
+ 26987 5
= 2823 26988
imp 26989 89
all 26990
imp 26991 89
imp 26992 89
imp 26986 26993
imp 26994 89
= 1249 551
imp 26996 89
all 26997
imp 26998 89
imp 26999 89
imp 548 27000
imp 27001 89
imp 26995 27002
imp 541 27003
all 27004
all 27005
= 720 673
imp 27007 89
all 27008
imp 27009 89
imp 27010 89
imp 671 27011
imp 27012 89
imp 27013 26948
imp 827 27014
imp 27006 27015
all 27016
all 27017
all 27018
* 183 2823
s 27020
= 7 27021
imp 27022 89
all 27023
imp 27024 89
* 1 27021
+ 27026 5
= 2554 27027
imp 27028 89
all 27029
imp 27030 89
imp 27031 89
imp 27025 27032
imp 27033 89
imp 27034 558
imp 541 27035
all 27036
all 27037
imp 834 26971
imp 827 27039
imp 27038 27040
all 27041
all 27042
all 27043
all 27044
= 3214 812
imp 27046 89
all 27047
imp 27048 89
imp 27049 89
imp 809 27050
imp 27051 89
imp 27052 558
imp 541 27053
all 27054
all 27055
= 2823 551
imp 27057 89
all 27058
imp 27059 89
imp 27060 89
imp 548 27061
imp 27062 89
imp 834 27063
imp 827 27064
imp 27056 27065
all 27066
all 27067
all 27068
all 27069
all 27070
spec 843 394 3837
spec 27071 142 27072
spec 27045 127 27073
spec 27019 17 27074
spec 26980 1296 27075
spec 26956 5 27076
spec 26929 1 27077
mp 26919 27078 3837
mp 10075 27079 3837
mp 355 27080 3837
mp 26616 26918 27081
mp 26813 26868 27082
intro 27083
imp 2233 17908
imp 136 27085
spec 225 5 3837
spec 27086 549 27087
spec 22698 549 22699
mp 10075 27089 3837
mp 6373 27088 27090
mp 26798 27091 3837
mp 1180 27084 27092
mp 1114 3837 27093
intro 27094
s 13226
+ 27096 1
* 20944 142
s 27098
= 27097 27099
imp 27100 89
all 27101
imp 27102 89
* 1 27099
+ 27104 13226
= 394 27105
imp 27106 89
all 27107
imp 27108 89
imp 27109 89
imp 27103 27110
imp 27111 89
subst 2025 5 549 3837 4851
* 8072 142
s 27114
= 1252 27115
imp 27116 89
all 27117
imp 27118 89
* 1 27115
+ 27120 1250
= 394 27121
imp 27122 89
all 27123
imp 27124 89
imp 27125 89
imp 27119 27126
imp 27127 89
* 3234 127
s 27129
= 7 27130
imp 27131 89
all 27132
imp 27133 89
* 1 27130
+ 27135 5
= 142 27136
imp 27137 89
all 27138
imp 27139 89
imp 27140 89
imp 27134 27141
imp 27142 89
= 4503 27130
imp 27144 89
all 27145
imp 27146 89
+ 27135 549
= 142 27148
imp 27149 89
all 27150
imp 27151 89
imp 27152 89
imp 27147 27153
imp 27154 89
* 4608 142
s 27156
= 4557 27157
imp 27158 89
all 27159
imp 27160 89
* 1 27157
+ 27162 720
= 394 27163
imp 27164 89
all 27165
imp 27166 89
imp 27167 89
imp 27161 27168
imp 27169 89
= 7 27157
imp 27171 89
all 27172
imp 27173 89
+ 27162 5
= 394 27175
imp 27176 89
all 27177
imp 27178 89
imp 27179 89
imp 27174 27180
imp 27181 89
imp 27182 18734
imp 27170 27183
* 6736 394
s 27185
= 184 27186
imp 27187 89
all 27188
imp 27189 89
* 1 27186
+ 27191 17
= 542 27192
imp 27193 89
all 27194
imp 27195 89
imp 27196 89
imp 27190 27197
imp 27198 89
= 7 27186
imp 27200 89
all 27201
imp 27202 89
+ 27191 5
= 542 27204
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
imp 27203 27209
imp 27210 89
imp 27211 119
imp 27199 27212
all 27213
= 184 26870
imp 27215 89
all 27216
imp 27217 89
+ 26875 17
= 549 27219
imp 27220 89
all 27221
imp 27222 89
imp 27223 89
imp 27218 27224
imp 27225 89
imp 26883 119
imp 27226 27227
all 27228
all 27229
= 720 492
imp 27231 89
all 27232
imp 27233 89
imp 27234 89
imp 490 27235
imp 27236 89
= 720 647
imp 27238 89
all 27239
imp 27240 89
imp 27241 89
imp 646 27242
imp 27243 89
imp 27244 119
imp 27237 27245
all 27246
all 27247
all 27248
spec 660 127 3837
spec 27249 17 27250
spec 27230 549 27251
spec 27214 542 27252
spec 27184 1 27253
* 3234 394
s 27255
= 4503 27256
imp 27257 89
all 27258
imp 27259 89
* 1 27256
+ 27261 549
= 542 27262
imp 27263 89
all 27264
imp 27265 89
imp 27266 89
imp 27260 27267
imp 27268 89
= 4557 3234
imp 27270 89
all 27271
imp 27272 89
= 4609 4608
imp 27274 89
all 27275
imp 27276 89
* 4608 542
s 27278
= 7 27279
imp 27280 89
all 27281
imp 27282 89
* 1 27279
+ 27284 5
= 549 27285
imp 27286 89
all 27287
imp 27288 89
imp 27289 89
imp 27283 27290
imp 27291 89
imp 27292 27182
imp 27277 27293
spec 26857 549 3837
spec 27294 542 27295
spec 107 1296 3837
mp 27273 27296 27297
mp 27269 27298 3837
mp 27155 27254 27299
= 184 455
imp 27301 89
all 27302
imp 27303 89
* 1 455
+ 27305 17
= 394 27306
imp 27307 89
all 27308
imp 27309 89
imp 27310 89
imp 27304 27311
imp 27312 89
subst 27313 5 549 3837 3837
mp 27143 27300 27314
subst 27128 542 1 27315 3837
subst 27112 549 5 27113 27316
mp 1114 3837 27317
intro 27318
mp 26798 27095 27319
intro 27320
dne 27321
intro 27322
intro 27323
gen 27324
gen 27325
mp 25657 3837 27326
mp 26591 27327 3837
intro 27328
mp 26594 26796 27329
intro 27330
mp 26597 26760 27331
intro 27332
mp 26758 26759 27333
intro 27334
intro 27335
mp 26620 3837 3837
intro 27337
intro 27338
mp 26622 3837 27339
intro 27340
dne 27341
mp 26620 27336 27342
intro 27343
mp 26591 3837 3837
intro 27345
intro 27346
mp 26622 3837 27347
intro 27348
dne 27349
mp 26591 27344 27350
intro 27351
mp 26623 27352 3837
mp 26724 3837 27353
intro 27354
gen 27355
mp 26625 3837 27356
intro 27357
dne 27358
mp 26694 3837 27359
intro 27360
gen 27361
mp 26628 26667 27362
intro 27363
dne 27364
intro 27365
mp 709 3837 3837
intro 27367
intro 27368
mp 865 3837 27369
intro 27370
dne 27371
mp 709 27366 27372
intro 27373
mp 863 3837 3837
intro 27375
intro 27376
mp 865 3837 27377
intro 27378
dne 27379
mp 863 27374 27380
intro 27381
mp 866 3837 3837
intro 27383
intro 27384
mp 868 3837 27385
intro 27386
dne 27387
mp 866 27382 27388
intro 27389
mp 868 3837 26274
intro 27391
dne 27392
mp 763 27390 27393
intro 27394
mp 869 27395 3837
mp 26603 3837 27396
intro 27397
gen 27398
mp 871 3837 27399
intro 27400
dne 27401
mp 26577 3837 27402
intro 27403
gen 27404
mp 874 3837 27405
intro 27406
dne 27407
intro 27408
gen 27409
gen 27410
gen 27411
mp 918 26551 27412
intro 27413
* 591 542
s 27415
= 184 27416
imp 27417 89
all 27418
imp 27419 89
* 1 27416
+ 27421 17
= 549 27422
imp 27423 89
all 27424
imp 27425 89
imp 27426 89
imp 27420 27427
imp 27428 89
= 7 27416
imp 27430 89
all 27431
imp 27432 89
+ 27421 5
= 549 27434
imp 27435 89
all 27436
imp 27437 89
imp 27438 89
imp 27433 27439
imp 27440 89
imp 27441 119
imp 27429 27442
* 593 549
s 27444
= 184 27445
imp 27446 89
all 27447
imp 27448 89
* 1 27445
+ 27450 17
= 720 27451
imp 27452 89
all 27453
imp 27454 89
imp 27455 89
imp 27449 27456
imp 27457 89
= 7 27445
imp 27459 89
all 27460
imp 27461 89
+ 27450 5
= 720 27463
imp 27464 89
all 27465
imp 27466 89
imp 27467 89
imp 27462 27468
imp 27469 89
imp 27470 119
imp 27458 27471
all 27472
spec 5882 17 5896
spec 27473 1 27474
spec 27443 5 27475
= 695 142
imp 27477 89
all 27478
imp 27479 89
= 592 394
imp 27481 89
all 27482
imp 27483 89
imp 5468 27441
imp 27484 27485
imp 713 26949
all 27487
spec 27488 17 3837
spec 27486 1 27489
mp 27480 27490 3837
mp 5412 27491 3837
mp 26000 27476 27492
mp 26162 27493 3837
subst 5468 1 5 27494 3837
mp 3607 3837 27495
intro 27496
gen 27497
mp 5414 5431 27498
intro 27499
dne 27500
intro 27501
intro 27502
intro 27503
gen 27504
gen 27505
gen 27506
gen 27507
gen 27508
gen 27509
gen 27510
mp 844 27414 27511
intro 27512
= 51 756
imp 27514 89
all 27515
imp 27516 89
imp 27517 89
imp 754 27518
imp 27519 89
= 51 348
imp 27521 89
all 27522
imp 27523 89
imp 27524 89
imp 337 27525
imp 27526 89
s 1799
+ 27528 1
= 27529 773
imp 27530 89
all 27531
imp 27532 89
+ 778 1799
= 51 27534
imp 27535 89
all 27536
imp 27537 89
imp 27538 89
imp 27533 27539
imp 27540 89
imp 27527 27541
imp 767 27542
all 27543
all 27544
imp 27520 89
imp 27545 27546
imp 27547 89
imp 27548 89
imp 27520 27549
imp 27550 89
imp 27551 89
all 27552
imp 27553 89
spec 800 51 3837
* 51 51
s 27556
= 748 27557
imp 27558 89
all 27559
imp 27560 89
* 1 27557
+ 27562 51
= 51 27563
imp 27564 89
all 27565
imp 27566 89
imp 27567 89
imp 27561 27568
imp 27569 89
* 183 51
s 27571
= 7 27572
imp 27573 89
all 27574
imp 27575 89
* 1 27572
+ 27577 5
= 51 27578
imp 27579 89
all 27580
imp 27581 89
imp 27582 89
imp 27576 27583
imp 27584 89
+ 22804 1
* 771 51
s 27587
= 27586 27588
imp 27589 89
all 27590
imp 27591 89
* 1 27588
+ 27593 1758
= 51 27594
imp 27595 89
all 27596
imp 27597 89
imp 27598 89
imp 27592 27599
imp 27600 89
imp 27585 27601
imp 767 27602
all 27603
all 27604
imp 27570 89
imp 27605 27606
imp 27607 89
imp 27608 89
imp 27570 27609
imp 27610 89
spec 27552 51 3837
+ 747 0
= 27613 27557
spec 27559 0 3837
= 27613 1
+ 51 51
= 1 27557
= 27557 1
= 1 27617
= 27617 1
+ 51 0
s 27622
= 27623 208
add0 51
law 27625
refl 27623
law 27627
subst 27624 27622 51 27626 27628
addS 51 0
law 27630
subst 27621 27623 747 27629 27631
refl 27617
law 27633
subst 27620 27617 747 27632 27634
= 27557 208
spec 56 51 3837
refl 27557
law 27638
subst 27636 27556 51 27637 27639
subst 27619 747 27617 27635 27640
subst 27618 27557 27617 27641 27639
+ 27617 0
add0 27617
law 27644
= 27613 13866
refl 27613
law 27647
subst 27646 747 27617 27635 27648
subst 27616 27643 27617 27645 27649
subst 27616 27617 27557 27642 27650
mp 27614 27615 27651
intro 27652
mp 27561 3837 27653
* 0 27557
+ 27655 51
= 51 27656
spec 27565 0 3837
= 1 27656
= 27656 1
+ 0 51
spec 3 51 3837
= 27656 21707
= 27655 1
* 0 27617
spec 49 27617 3837
= 27655 48
refl 27655
law 27668
subst 27667 27557 27617 27641 27669
subst 27664 27665 0 27666 27670
refl 27656
law 27672
subst 27663 27655 0 27671 27673
subst 27660 27661 51 27662 27674
subst 27659 27656 51 27675 27673
mp 27657 27658 27676
intro 27677
mp 27567 27654 27678
intro 27679
mp 27570 3837 27680
= 184 17
imp 27682 89
all 27683
imp 27684 89
spec 196 5 3837
= 695 0
imp 27687 89
all 27688
imp 27689 89
imp 112 17908
imp 27690 27691
spec 26043 0 26044
spec 27692 5 27693
mp 767 27694 3837
mp 23065 27695 9858
mp 27685 27686 27696
intro 27697
dne 27698
intro 27699
intro 27700
gen 27701
gen 27702
mp 27605 3837 27703
mp 27570 27704 27680
intro 27705
mp 27608 27681 27706
intro 27707
mp 27611 27612 27708
intro 27709
mp 27554 27555 27710
intro 27711
gen 27712
mp 803 27513 27713
intro 27714
imp 393 298
imp 259 27716
all 27717
+ 394 17
+ 27719 1
= 27720 5
imp 27721 89
all 27722
imp 27723 89
imp 27724 89
imp 27718 27725
imp 27726 89
imp 27727 89
imp 259 27728
imp 27729 89
imp 27730 89
all 27731
+ 542 127
+ 27733 1
= 27734 5
imp 27735 89
all 27736
imp 27737 89
imp 27738 89
imp 301 27739
imp 27740 89
imp 27741 89
imp 259 27742
imp 27743 89
imp 27744 89
all 27745
imp 27746 89
spec 311 128 3837
spec 27747 5 27748
imp 819 355
imp 1011 27750
all 27751
all 27752
imp 27753 89
imp 1081 27754
imp 27755 89
imp 27756 89
all 27757
imp 27758 89
imp 27759 89
all 27760
imp 27761 89
imp 729 680
imp 713 27763
all 27764
all 27765
imp 27766 89
all 27767
imp 3395 298
imp 259 27769
all 27770
imp 819 680
imp 1011 27772
all 27773
all 27774
imp 27775 89
all 27776
imp 27777 89
imp 8848 27778
imp 27771 27779
imp 259 27780
imp 26948 680
imp 541 27782
all 27783
all 27784
imp 27785 89
all 27786
imp 27787 89
imp 8832 27788
imp 301 27789
imp 259 27790
all 27791
= 1511 551
imp 27793 89
all 27794
imp 27795 89
imp 27796 89
imp 548 27797
imp 27798 89
imp 27799 680
imp 541 27800
all 27801
all 27802
imp 27803 89
all 27804
imp 27805 89
imp 7965 27806
imp 301 27807
imp 259 27808
all 27809
all 27810
spec 693 142 3837
spec 27811 127 27812
spec 27792 17 27813
spec 27781 1 27814
mp 259 27815 3837
mp 27718 27816 3837
= 1344 27719
imp 27818 89
all 27819
imp 27820 89
= 1503 27733
imp 27822 89
all 27823
imp 27824 89
imp 27738 8848
imp 27825 27826
imp 123 8832
imp 17635 27828
all 27829
spec 140 142 3837
spec 27830 20099 27831
spec 27827 1 27832
= 20099 20099
spec 27819 5 3837
refl 20099
law 27836
mp 27834 27835 27837
intro 27838
mp 27821 27833 27839
mp 27724 27840 3837
mp 5494 27817 27841
imp 26948 355
imp 1180 27843
all 27844
all 27845
imp 27846 89
imp 9419 27847
imp 27848 89
imp 27849 89
all 27850
imp 27851 89
imp 27852 89
all 27853
imp 27854 89
s 22726
= 592 27856
imp 27857 89
all 27858
imp 27859 89
* 1 27856
+ 27861 142
= 5 27862
imp 27863 89
all 27864
imp 27865 89
imp 27866 89
imp 27860 27867
imp 27868 89
= 142 26609
imp 27870 89
all 27871
imp 27872 89
imp 27873 89
imp 26607 27874
imp 27875 89
= 127 26609
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
imp 26607 27881
imp 27882 89
imp 27876 27883
imp 1011 27884
all 27885
all 27886
imp 27887 89
imp 27869 27888
imp 27889 89
imp 27890 89
all 27891
imp 3395 446
imp 259 27893
all 27894
imp 4249 527
imp 259 27896
all 27897
* 876 142
s 27899
= 184 27900
imp 27901 89
all 27902
imp 27903 89
* 1 27900
+ 27905 17
= 5 27906
imp 27907 89
all 27908
imp 27909 89
imp 27910 89
imp 27904 27911
imp 27912 89
= 394 551
imp 27914 89
all 27915
imp 27916 89
imp 27917 89
imp 548 27918
imp 27919 89
imp 27920 565
imp 1180 27921
all 27922
all 27923
imp 27924 89
imp 27913 27925
imp 27926 89
imp 27927 89
all 27928
imp 27929 89
imp 294 27930
imp 27898 27931
imp 523 27932
imp 294 398
imp 259 27934
all 27935
= 5 26155
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
imp 26154 27941
imp 27942 89
= 542 722
imp 27944 89
all 27945
imp 27946 89
imp 27947 89
imp 719 27948
imp 27949 89
= 127 722
imp 27951 89
all 27952
imp 27953 89
imp 27954 89
imp 719 27955
imp 27956 89
imp 27950 27957
imp 541 27958
all 27959
all 27960
imp 27961 89
imp 27943 27962
imp 27963 89
imp 27964 89
all 27965
imp 27966 89
imp 393 27967
imp 27936 27968
imp 389 27969
all 27970
spec 581 1 3837
spec 580 5 27972
spec 27971 127 27973
spec 27933 17 27974
mp 255 27975 3837
mp 27895 27976 3837
= 27734 17
imp 27978 89
all 27979
imp 27980 89
= 128 27733
imp 27982 89
all 27983
imp 27984 89
+ 549 142
= 143 27986
imp 27987 89
all 27988
imp 27989 89
+ 27986 1
= 27991 5
imp 27992 89
all 27993
imp 27994 89
imp 27995 665
imp 27990 27996
spec 5497 27719 5498
spec 27997 5 27998
= 10564 27719
spec 27983 394 3837
spec 19763 394 19764
mp 28000 28001 28002
intro 28003
mp 27985 27999 28004
mp 27981 28005 3837
mp 132 27977 28006
= 4477 1298
imp 28008 89
all 28009
imp 28010 89
+ 1303 542
= 17 28012
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
imp 28011 28017
imp 28018 89
imp 26971 355
imp 1292 28020
all 28021
all 28022
imp 28023 89
imp 28019 28024
imp 28025 89
imp 28026 89
all 28027
imp 28028 89
imp 28029 89
all 28030
imp 28031 89
spec 28030 1 3837
imp 819 27883
imp 1011 28034
all 28035
all 28036
imp 28037 89
imp 27869 28038
imp 28039 89
spec 27850 17 3837
mp 27869 3837 3837
= 394 26876
imp 28043 89
all 28044
imp 28045 89
imp 28046 89
imp 26874 28047
imp 28048 89
= 142 26876
imp 28050 89
all 28051
imp 28052 89
imp 28053 89
imp 26874 28054
imp 28055 89
imp 28049 28056
imp 4109 28057
= 394 722
imp 28059 89
all 28060
imp 28061 89
imp 28062 89
imp 719 28063
imp 28064 89
imp 27950 28065
imp 1292 28066
all 28067
spec 28068 5 3837
spec 28058 1 28069
mp 1011 28070 3837
imp 6054 28049
imp 4109 28072
imp 26971 27950
imp 1292 28074
all 28075
spec 28076 5 3837
spec 28073 1 28077
mp 1011 28078 3837
mp 819 28079 3837
mp 27876 28071 28080
intro 28081
intro 28082
gen 28083
gen 28084
mp 28037 28042 28085
intro 28086
mp 28040 28041 28087
intro 28088
mp 27852 28033 28089
intro 28090
intro 28091
mp 27887 3837 3837
intro 28093
intro 28094
mp 27889 3837 28095
intro 28096
dne 28097
mp 27887 28092 28098
intro 28099
intro 28042
intro 28101
mp 27889 3837 28102
intro 28103
dne 28104
mp 27869 28100 28105
intro 28106
mp 27890 28107 3837
mp 28032 3837 28108
intro 28109
gen 28110
mp 27892 28007 28111
intro 28112
dne 28113
mp 27855 3837 28114
intro 28115
gen 28116
mp 27768 27842 28117
intro 28118
dne 28119
intro 28120
mp 27724 3837 3837
intro 28122
intro 28123
mp 27726 3837 28124
intro 28125
dne 28126
mp 27724 28121 28127
intro 28128
mp 27718 3837 3837
intro 28130
intro 28131
mp 27726 3837 28132
intro 28133
dne 28134
mp 27718 28129 28135
intro 28136
mp 27727 3837 3837
intro 28138
intro 28139
mp 27729 3837 28140
intro 28141
dne 28142
mp 27727 28137 28143
intro 28144
intro 22031
intro 28146
mp 27729 3837 28147
intro 28148
dne 28149
mp 259 28145 28150
intro 28151
mp 27730 28152 3837
mp 27762 3837 28153
intro 28154
gen 28155
mp 27732 27749 28156
intro 28157
dne 28158
gen 28159
gen 28160
gen 28161
gen 28162
mp 746 27715 28163
intro 28164
imp 729 27883
imp 2274 28166
all 28167
all 28168
imp 28169 89
all 28170
imp 28171 89
imp 294 28172
all 28173
spec 28173 5 3837
mp 17798 28175 17816
intro 28176
= 184 591
imp 28178 89
all 28179
imp 28180 89
imp 28181 28166
all 28182
all 28183
imp 28184 89
all 28185
imp 28186 89
imp 453 28187
imp 28173 28188
all 28189
imp 767 681
all 28191
all 28192
imp 28193 89
all 28194
imp 28195 89
imp 23065 28196
ind 28173
= 0 348
imp 28199 89
all 28200
imp 28201 89
imp 28202 89
imp 337 28203
imp 28204 89
imp 26616 28205
imp 767 28206
all 28207
all 28208
spec 28194 0 3837
mp 28209 28210 27703
intro 28211
intro 28212
mp 28197 28198 28213
= 184 593
imp 28215 89
all 28216
imp 28217 89
imp 819 565
imp 28218 28219
all 28220
all 28221
imp 28222 89
all 28223
imp 28224 89
imp 26883 89
all 28226
imp 729 89
all 28228
imp 28229 89
= 810 348
imp 28231 89
all 28232
imp 28233 89
imp 28234 89
imp 337 28235
imp 28236 89
imp 28237 89
all 28238
imp 28239 89
all 28240
spec 365 394 3837
spec 28241 142 28242
spec 28230 5 28243
imp 26948 27957
imp 880 28245
all 28246
all 28247
imp 28248 89
all 28249
imp 28250 89
= 184 3748
imp 28252 89
all 28253
imp 28254 89
+ 3753 17
= 5 28256
imp 28257 89
all 28258
imp 28259 89
imp 28260 89
imp 28255 28261
imp 28262 89
imp 28065 27957
imp 713 28264
all 28265
all 28266
imp 28267 89
imp 28263 28268
imp 28269 89
imp 28270 89
all 28271
imp 3395 2416
imp 259 28273
all 28274
= 184 4147
imp 28276 89
all 28277
imp 28278 89
+ 4152 17
= 5 28280
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
imp 28279 28285
imp 28286 89
= 542 812
imp 28288 89
all 28289
imp 28290 89
imp 28291 89
imp 809 28292
imp 28293 89
= 127 812
imp 28295 89
all 28296
imp 28297 89
imp 28298 89
imp 809 28299
imp 28300 89
imp 28294 28301
imp 1011 28302
all 28303
all 28304
imp 28305 89
imp 28287 28306
imp 28307 89
imp 28308 89
all 28309
imp 28310 89
imp 3395 28311
imp 28275 28312
imp 3382 28313
imp 294 2536
imp 259 28315
all 28316
= 5 3600
imp 28318 89
all 28319
imp 28320 89
imp 28321 89
imp 3598 28322
imp 28323 89
= 549 26941
imp 28325 89
all 28326
imp 28327 89
imp 28328 89
imp 26939 28329
imp 28330 89
= 127 26941
imp 28332 89
all 28333
imp 28334 89
imp 28335 89
imp 26939 28336
imp 28337 89
imp 28331 28338
imp 541 28339
all 28340
all 28341
imp 28342 89
imp 28324 28343
imp 28344 89
imp 28345 89
all 28346
imp 28347 89
imp 4249 28348
imp 28317 28349
imp 4502 28350
all 28351
= 720 551
imp 28353 89
all 28354
imp 28355 89
imp 28356 89
imp 548 28357
imp 28358 89
imp 28359 565
imp 541 28360
all 28361
all 28362
imp 28363 89
imp 537 28364
imp 28365 89
imp 28366 89
all 28367
imp 28368 89
imp 294 28369
imp 530 28370
imp 523 28371
all 28372
all 28373
spec 581 5 3837
spec 28374 127 28375
spec 28352 17 28376
spec 28314 1 28377
mp 389 28378 3837
imp 4328 2416
imp 259 28380
spec 28381 1 3837
mp 259 28382 3837
= 143 542
imp 28384 89
all 28385
imp 28386 89
imp 4582 6895
spec 139 127 8851
spec 28388 394 28389
mp 393 28390 3837
mp 28387 28391 3837
mp 4249 28383 28392
intro 28393
intro 28394
gen 28395
mp 401 28379 28396
= 2816 142
imp 28398 89
all 28399
imp 28400 89
imp 7965 123
imp 6373 28402
spec 139 542 8851
spec 28403 127 28404
* 591 549
s 28406
= 7 28407
imp 28408 89
all 28409
imp 28410 89
* 1 28407
+ 28412 5
= 720 28413
imp 28414 89
all 28415
imp 28416 89
imp 28417 89
imp 28411 28418
imp 28419 89
imp 28420 4556
imp 819 4607
all 28422
imp 5424 7937
all 28424
all 28425
spec 586 542 3837
spec 28426 394 28427
spec 28423 17 28428
spec 28421 1 28429
mp 26883 28430 3837
mp 4328 28405 28431
mp 28401 28432 3837
mp 393 28397 28433
imp 26971 28301
imp 21156 28435
all 28436
all 28437
imp 28438 89
all 28439
imp 28440 89
spec 28439 1 3837
= 5 394
imp 28443 89
= 542 5871
imp 28445 89
all 28446
imp 28447 89
imp 28448 89
imp 5870 28449
imp 28450 89
= 142 5871
imp 28452 89
all 28453
imp 28454 89
imp 28455 89
imp 5870 28456
imp 28457 89
imp 28451 28458
imp 3765 28459
= 394 26941
imp 28461 89
all 28462
imp 28463 89
imp 28464 89
imp 26939 28465
imp 28466 89
imp 28331 28467
imp 1180 28468
all 28469
spec 28470 5 3837
spec 28460 1 28471
mp 713 28472 3837
= 7 4211
imp 28474 89
all 28475
imp 28476 89
+ 4216 5
= 1511 28478
imp 28479 89
all 28480
imp 28481 89
imp 28482 89
imp 28477 28483
imp 28484 89
imp 28485 28451
imp 3765 28486
imp 26995 28331
imp 1180 28488
all 28489
spec 28490 5 3837
spec 28487 1 28491
mp 713 28492 3837
mp 26948 28493 3837
mp 28065 28473 28494
intro 28495
spec 27086 394 27087
spec 22698 394 22699
mp 880 28498 3837
mp 6217 28497 28499
mp 28444 28500 3837
mp 713 28496 28501
mp 27957 3837 28502
intro 28503
* 6 720
s 28505
= 184 28506
imp 28507 89
all 28508
imp 28509 89
* 1 28506
+ 28511 17
= 142 28512
imp 28513 89
all 28514
imp 28515 89
imp 28516 89
imp 28510 28517
imp 28518 89
subst 2025 5 394 3837 4851
* 876 810
s 28521
= 7 28522
imp 28523 89
all 28524
imp 28525 89
* 1 28522
+ 28527 5
= 1249 28528
imp 28529 89
all 28530
imp 28531 89
imp 28532 89
imp 28526 28533
imp 28534 89
= 7 4271
imp 28536 89
all 28537
imp 28538 89
+ 4276 5
= 142 28540
imp 28541 89
all 28542
imp 28543 89
imp 28544 89
imp 28539 28545
imp 28546 89
= 592 28522
imp 28548 89
all 28549
imp 28550 89
+ 28527 142
= 1249 28552
imp 28553 89
all 28554
imp 28555 89
imp 28556 89
imp 28551 28557
imp 28558 89
* 1296 1249
s 28560
= 3396 28561
imp 28562 89
all 28563
imp 28564 89
* 1 28561
+ 28566 394
= 1511 28567
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
imp 28565 28572
imp 28573 89
= 7 28561
imp 28575 89
all 28576
imp 28577 89
+ 28566 5
= 1511 28579
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
imp 28578 28584
imp 28585 89
imp 28586 5521
imp 28574 28587
* 3234 1511
s 28589
= 184 28590
imp 28591 89
all 28592
imp 28593 89
* 1 28590
+ 28595 17
= 2823 28596
imp 28597 89
all 28598
imp 28599 89
imp 28600 89
imp 28594 28601
imp 28602 89
= 7 28590
imp 28604 89
all 28605
imp 28606 89
+ 28595 5
= 2823 28608
imp 28609 89
all 28610
imp 28611 89
imp 28612 89
imp 28607 28613
imp 28614 89
imp 28615 119
imp 28603 28616
all 28617
= 7 4351
imp 28619 89
all 28620
imp 28621 89
+ 4356 5
= 2554 28623
imp 28624 89
all 28625
imp 28626 89
imp 28627 89
imp 28622 28628
imp 28629 89
imp 28630 119
imp 4364 28631
all 28632
all 28633
= 3214 492
imp 28635 89
all 28636
imp 28637 89
imp 28638 89
imp 490 28639
imp 28640 89
= 3214 647
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
imp 646 28646
imp 28647 89
imp 28648 119
imp 28641 28649
all 28650
all 28651
all 28652
spec 660 810 3837
spec 28653 720 28654
spec 28634 394 28655
spec 28618 127 28656
spec 28588 1 28657
mp 28559 28658 3837
mp 28535 28659 3837
subst 28547 127 1 28660 3837
intro 28661
* 6 1249
s 28663
= 184 28664
imp 28665 89
all 28666
imp 28667 89
* 1 28664
+ 28669 17
= 1511 28670
imp 28671 89
all 28672
imp 28673 89
imp 28674 89
imp 28668 28675
imp 28676 89
refl 394
law 28678
subst 3567 394 5 28520 28679
subst 28677 5 394 28680 3837
mp 28535 28662 28681
subst 28519 394 5 28520 28682
mp 27957 3837 28683
intro 28684
mp 28444 28504 28685
intro 28686
dne 28687
intro 28688
intro 28689
gen 28690
gen 28691
mp 28248 28442 28692
intro 28693
intro 28694
mp 28267 3837 3837
intro 28696
intro 28697
mp 28269 3837 28698
intro 28699
dne 28700
mp 28267 28695 28701
intro 28702
mp 28263 3837 3837
intro 28704
intro 28705
mp 28269 3837 28706
intro 28707
dne 28708
mp 28263 28703 28709
intro 28710
mp 28270 28711 3837
mp 28441 3837 28712
intro 28713
gen 28714
mp 28272 28434 28715
intro 28716
dne 28717
mp 28251 3837 28718
intro 28719
gen 28720
mp 28227 28244 28721
intro 28722
dne 28723
mp 28225 3837 28724
intro 28725
gen 28726
mp 28171 21949 28727
intro 28728
dne 28729
intro 28730
= 25 183
imp 28732 89
all 28733
imp 28734 89
imp 201 123
imp 28735 28736
spec 139 208 8851
spec 28737 17 28738
spec 117 1 3837
mp 117 28739 28740
mp 453 28741 3837
mp 294 28731 28742
intro 28743
intro 28744
gen 28745
mp 28190 28214 28746
mp 28174 28177 28747
intro 28748
intro 28749
intro 28750
gen 28751
gen 28752
gen 28753
gen 28754
mp 694 28165 28755
intro 28756
+ 500 5
= 28758 394
imp 28759 89
all 28760
imp 28761 89
imp 28762 89
imp 646 28763
imp 28764 89
+ 500 17
= 28766 394
imp 28767 89
all 28768
imp 28769 89
imp 28770 89
imp 490 28771
imp 28772 89
* 3748 1
+ 28774 127
= 28775 542
imp 28776 89
all 28777
imp 28778 89
imp 28779 89
imp 3752 28780
imp 28781 89
+ 28774 5
= 28783 542
imp 28784 89
all 28785
imp 28786 89
imp 28787 89
imp 5316 28788
imp 28789 89
imp 28790 2232
imp 28782 28791
* 4147 1
+ 28793 17
= 28794 549
imp 28795 89
all 28796
imp 28797 89
imp 28798 89
imp 28279 28799
imp 28800 89
= 7 4147
imp 28802 89
all 28803
imp 28804 89
+ 28793 5
= 28806 549
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
imp 28805 28811
imp 28812 89
imp 28813 119
imp 28801 28814
all 28815
= 617 720
imp 28817 89
all 28818
imp 28819 89
imp 28820 89
imp 616 28821
imp 28822 89
= 319 720
imp 28824 89
all 28825
imp 28826 89
imp 28827 89
imp 317 28828
imp 28829 89
imp 28830 119
imp 28823 28831
all 28832
all 28833
spec 636 142 3837
spec 28834 332 28835
spec 28816 5 28836
spec 28792 1 28837
imp 5324 28790
* 544 1
+ 28840 5
= 28841 549
imp 28842 89
all 28843
imp 28844 89
imp 28845 89
imp 548 28846
imp 28847 89
imp 558 28848
all 28849
= 720 348
imp 28851 89
all 28852
imp 28853 89
imp 28854 89
imp 337 28855
imp 28856 89
= 339 720
imp 28858 89
all 28859
imp 28860 89
imp 28861 89
imp 337 28862
imp 28863 89
imp 28857 28864
all 28865
all 28866
spec 641 142 3837
spec 28867 127 28868
spec 28850 17 28869
spec 28839 5 28870
mp 499 28871 3837
mp 28773 28838 28872
spec 28839 1 28870
mp 654 28874 3837
mp 28765 28873 28875
intro 28876
intro 28877
gen 28878
gen 28879
gen 28880
gen 28881
gen 28882
mp 661 28757 28883
intro 28884
mp 337 3837 3837
intro 28886
intro 28887
mp 354 3837 28888
intro 28889
dne 28890
mp 337 3837 28891
mp 352 3837 3837
intro 28893
intro 28894
mp 354 3837 28895
intro 28896
dne 28897
spec 28768 1 3837
* 458 5
+ 28900 17
= 28901 1
subst 2417 142 348 3837 12072
= 28901 42
= 500 491
spec 66 333 3837
spec 28905 1 28906
refl 339
law 28908
subst 28904 338 347 28907 28909
subst 28902 348 142 28903 28910
mp 340 28899 28911
intro 28912
mp 28770 3837 28913
intro 28914
gen 28915
mp 351 28898 28916
intro 28917
dne 28918
mp 343 28892 28919
intro 28920
intro 28921
gen 28922
gen 28923
gen 28924
gen 28925
mp 642 28885 28926
intro 28927
imp 603 89
all 28929
+ 598 17
= 599 28931
= 18724 19762
imp 28933 13972
spec 18729 17 18730
spec 28934 598 28935
+ 25859 142
= 28937 1
= 542 1
+ 5548 127
+ 25859 127
= 28940 28941
= 695 593
imp 28943 89
all 28944
imp 28945 89
= 592 876
imp 28947 89
all 28948
imp 28949 89
+ 1031 127
= 28951 542
+ 5548 142
= 28953 542
imp 28954 219
imp 28952 28955
imp 28950 28956
= 3396 1296
imp 28958 89
all 28959
imp 28960 89
+ 1184 142
= 28962 549
+ 5562 394
= 28964 549
imp 28965 219
imp 28963 28966
imp 28961 28967
all 28968
= 4477 3234
imp 28970 89
all 28971
imp 28972 89
+ 1297 394
= 28974 720
+ 6481 17
= 28976 720
imp 28977 219
imp 28975 28978
imp 28973 28979
all 28980
all 28981
= 592 4608
imp 28983 89
all 28984
imp 28985 89
+ 3235 127
= 28987 810
+ 6490 17
= 28989 810
imp 28990 219
imp 28988 28991
imp 28986 28992
all 28993
all 28994
all 28995
all 18659
spec 611 394 3837
spec 28997 142 28998
spec 28996 17 28999
spec 28982 127 29000
spec 28969 1 29001
spec 28957 5 29002
mp 28946 29003 3837
mp 603 29004 3837
mp 600 29005 3837
mp 123 23203 29006
= 3396 876
imp 29008 89
all 29009
imp 29010 89
= 28937 542
= 28940 542
imp 29013 294
imp 29012 29014
imp 29011 29015
= 4477 1296
imp 29017 89
all 29018
imp 29019 89
+ 1184 394
= 29021 549
+ 5562 142
= 29023 549
imp 29024 219
imp 29022 29025
imp 29020 29026
all 29027
= 4503 3234
imp 29029 89
all 29030
imp 29031 89
+ 1297 542
= 29033 720
imp 29034 28978
imp 29032 29035
all 29036
all 29037
spec 28996 127 28999
spec 29038 17 29039
spec 29028 5 29040
spec 29016 1 29041
mp 597 29042 3837
mp 600 29043 3837
mp 603 29044 3837
mp 219 29007 29045
subst 2025 5 1 29046 4851
subst 3823 1 5 29047 5903
refl 28931
law 29049
subst 28942 5 1 29048 29050
= 1 28951
refl 602
law 29053
subst 29052 602 394 3837 29054
subst 28939 602 28931 29051 29055
subst 28938 394 28931 29056 3837
mp 28932 28936 29057
mp 13956 3837 29058
intro 29059
gen 29060
mp 28930 3837 29061
intro 29062
dne 29063
mp 37 3837 29064
intro 29065
gen 29066
mp 620 3837 29067
intro 29068
dne 29069
intro 29070
mp 628 3837 3837
intro 29072
intro 29073
mp 630 3837 29074
intro 29075
dne 29076
mp 628 29071 29077
intro 29078
mp 317 3837 3837
intro 29080
intro 29081
mp 630 3837 29082
intro 29083
dne 29084
mp 317 29079 29085
intro 29086
mp 631 29087 3837
intro 29088
mp 621 3837 3837
intro 29090
intro 29091
mp 623 3837 29092
intro 29093
dne 29094
mp 621 29089 29095
intro 29096
intro 20702
intro 29098
mp 623 3837 29099
intro 29100
dne 29101
mp 616 29097 29102
intro 29103
mp 624 29104 3837
intro 29105
intro 29106
gen 29107
gen 29108
gen 29109
gen 29110
mp 637 28928 29111
intro 29112
s 28937
+ 29114 1
= 29115 28937
imp 29116 89
all 29117
imp 29118 89
spec 196 599 3837
+ 28951 1
= 29121 28937
imp 29122 89
all 29123
imp 29124 89
= 29115 28951
imp 29126 89
all 29127
imp 29128 89
+ 26200 394
s 29130
+ 29131 1
+ 23009 142
= 29132 29133
imp 29134 89
all 29135
imp 29136 89
+ 29133 1
= 29138 5
imp 29139 89
all 29140
imp 29141 89
= 29132 5
imp 29143 89
all 29144
imp 29145 89
imp 29142 29146
imp 29137 29147
* 1296 142
+ 29149 542
s 29150
+ 29151 1
= 29152 17
imp 29153 89
all 29154
imp 29155 89
= 29152 5
imp 29157 89
all 29158
imp 29159 89
imp 123 29160
imp 29156 29161
all 29162
s 599
spec 140 29164 3837
spec 29163 602 29165
spec 29148 599 29166
+ 25859 593
+ 29168 1
= 29169 28951
imp 29170 89
all 29171
imp 29172 89
= 29115 29168
imp 29174 89
all 29175
imp 29176 89
+ 26200 876
= 29132 29178
imp 29179 89
all 29180
imp 29181 89
+ 29178 1
= 29183 5
imp 29184 89
all 29185
imp 29186 89
imp 29187 29146
imp 29182 29188
+ 598 591
spec 29163 29190 29165
spec 29189 602 29191
+ 25859 591
+ 29193 1
= 29194 29168
imp 29195 89
all 29196
imp 29197 89
= 29115 29193
imp 29199 89
all 29200
imp 29201 89
+ 26200 593
= 29132 29203
imp 29204 89
all 29205
imp 29206 89
+ 29203 1
= 29208 5
imp 29209 89
all 29210
imp 29211 89
imp 29212 29146
imp 29207 29213
+ 598 313
spec 29163 29215 29165
spec 29214 29190 29216
= 29164 29215
= 29114 1
imp 29219 29146
spec 125 29164 3837
spec 29220 29215 29221
= 1 29193
addS 598 127
law 29224
refl 29215
law 29226
subst 29223 29215 29164 29225 29227
mp 29218 29222 29228
mp 29202 29217 29229
+ 25859 1
= 29231 25859
imp 29232 89
all 29233
imp 29234 89
+ 26200 1
= 29236 26200
imp 29237 89
all 29238
imp 29239 89
+ 26200 5
= 29208 29241
imp 29242 89
all 29243
imp 29244 89
imp 5526 29245
imp 29240 29246
+ 29149 1
= 29248 29149
imp 29249 89
all 29250
imp 29251 89
+ 29149 17
+ 29253 1
+ 29149 5
= 29254 29255
imp 29256 89
all 29257
imp 29258 89
imp 123 29259
imp 29252 29260
all 29261
+ 27255 1
= 29263 127
imp 29264 89
all 29265
imp 29266 89
+ 27255 17
+ 29268 1
= 29269 150
imp 29270 89
all 29271
imp 29272 89
imp 123 29273
imp 29267 29274
all 29275
all 29276
spec 159 598 3837
spec 29277 598 29278
spec 29262 313 29279
spec 29247 591 29280
spec 107 598 3837
mp 29235 29281 29282
mp 597 29283 3837
mp 29198 29230 29284
mp 29177 29192 29285
+ 1031 1
= 29287 28951
imp 29288 89
all 29289
imp 29290 89
= 29169 1031
imp 29292 89
all 29293
imp 29294 89
= 29183 23009
imp 29296 89
all 29297
imp 29298 89
= 23010 5
imp 29300 89
all 29301
imp 29302 89
imp 29303 29187
imp 29299 29304
+ 29149 1296
+ 29306 1
= 29307 17
imp 29308 89
all 29309
imp 29310 89
= 29307 5
imp 29312 89
all 29313
imp 29314 89
imp 123 29315
imp 29311 29316
all 29317
spec 140 29190 3837
spec 29318 601 29319
spec 29305 602 29320
* 593 183
+ 29322 1
= 29323 1031
imp 29324 89
all 29325
imp 29326 89
= 29169 29322
imp 29328 89
all 29329
imp 29330 89
* 876 313
= 29183 29332
imp 29333 89
all 29334
imp 29335 89
+ 29332 1
= 29337 5
imp 29338 89
all 29339
imp 29340 89
imp 29341 29187
imp 29336 29342
* 591 6
spec 29318 29344 29319
spec 29343 601 29345
= 29190 29344
= 29168 1
imp 29348 29187
spec 125 29190 3837
spec 29349 29344 29350
= 1 29322
mulS 591 5
law 29353
refl 29344
law 29355
subst 29352 29344 29190 29354 29356
mp 29347 29351 29357
mp 29331 29346 29358
= 29337 1184
imp 29360 89
all 29361
imp 29362 89
imp 17908 29363
imp 26199 29364
= 4503 1296
imp 29366 89
all 29367
imp 29368 89
= 23019 1297
imp 29370 89
all 29371
imp 29372 89
imp 123 29373
imp 29369 29374
all 29375
= 4557 127
imp 29377 89
all 29378
imp 29379 89
* 3234 17
+ 29381 1
= 29382 163
imp 29383 89
all 29384
imp 29385 89
imp 123 29386
imp 29380 29387
all 29388
all 29389
spec 172 591 3837
spec 29390 591 29391
spec 29376 6 29392
spec 29365 1 29393
mp 26195 29394 26233
mp 201 29395 3837
mp 29327 29359 29396
mp 29295 29321 29397
= 602 602
spec 29289 17 3837
mp 29399 29400 29054
intro 29401
mp 29291 29398 29402
mp 29173 29286 29403
mp 29129 29167 29404
= 602 599
= 28951 1
imp 29407 29142
spec 125 602 3837
spec 29408 599 29409
= 1 28937
refl 599
law 29412
subst 29411 599 394 3837 29413
subst 29407 394 599 29414 3837
mp 29406 29410 29415
mp 29125 29405 29416
mp 29119 29120 29417
intro 29418
mp 201 29419 21976
intro 29420
dne 29421
intro 29422
intro 29423
intro 29424
gen 29425
gen 29426
gen 29427
gen 29428
gen 29429
gen 29430
mp 612 29113 29431
intro 29432
imp 3823 89
spec 225 1 3837
spec 224 5 29435
mp 219 29436 20440
imp 2232 136
spec 125 5 3837
spec 29438 1 29439
subst 3823 1 5 3837 5903
mp 119 29440 29441
mp 123 3837 29442
intro 29443
mp 29434 29437 29444
intro 29445
gen 29446
gen 29447
mp 590 29433 29448
intro 29449
+ 5 347
= 29451 142
spec 4580 347 3837
* 5 458
+ 17 29454
= 29455 1
spec 18370 347 18371
subst 29456 348 142 28903 29457
mp 29452 29453 29458
intro 29459
mp 4582 3837 29460
intro 29461
gen 29462
mp 351 28898 29463
intro 29464
dne 29465
intro 29466
gen 29467
gen 29468
gen 29469
gen 29470
mp 587 29450 29471
intro 29472
s 18683
* 29474 1
* 3748 17
s 29476
= 29475 29477
imp 29478 89
all 29479
imp 29480 89
imp 2186 29481
all 29482
imp 29483 89
all 29484
imp 219 398
imp 259 29486
all 29487
* 6 542
s 29489
* 29490 1
* 26870 17
s 29492
= 29491 29493
imp 29494 89
all 29495
imp 29496 89
imp 453 29497
all 29498
imp 29499 89
all 29500
imp 29501 89
imp 29488 29502
imp 389 29503
spec 472 17 3837
spec 29504 5 29505
mp 523 29506 3837
mp 530 29507 3837
= 5 3754
imp 29509 89
all 29510
imp 29511 89
imp 29512 89
imp 3752 29513
imp 29514 89
imp 729 27957
imp 713 29516
all 29517
all 29518
imp 29519 89
imp 29515 29520
imp 29521 89
imp 29522 89
all 29523
imp 29524 89
s 28900
* 457 394
+ 29527 17
* 29526 29528
+ 394 29529
= 29530 492
imp 29531 89
all 29532
imp 29533 89
imp 29534 89
imp 490 29535
imp 29536 89
* 4147 127
s 29538
* 4146 549
+ 29540 142
* 29539 29541
+ 549 29542
= 29543 551
imp 29544 89
all 29545
imp 29546 89
imp 29547 89
imp 548 29548
imp 29549 89
imp 558 29550
imp 541 29551
all 29552
all 29553
imp 29554 89
imp 29537 29555
imp 29556 89
s 338
* 332 142
+ 29559 5
* 29558 29560
+ 142 29561
spec 29523 29562 3837
= 25 457
imp 29564 89
all 29565
imp 29566 89
imp 136 22697
spec 190 5 3837
spec 29568 332 29569
= 143 457
imp 29571 89
all 29572
imp 29573 89
imp 5494 136
imp 18613 29575
spec 8151 127 8152
spec 29576 332 29577
mp 5328 29578 3837
+ 3574 1
= 29580 457
imp 29581 89
all 29582
imp 29583 89
= 143 3574
imp 29585 89
all 29586
imp 29587 89
= 1344 3732
imp 29589 89
all 29590
imp 29591 89
+ 3732 1
= 29593 5
imp 29594 89
all 29595
imp 29596 89
imp 29597 5494
imp 29592 29598
imp 123 8848
imp 17603 29600
all 29601
spec 140 127 3837
spec 29602 21757 29603
spec 29599 332 29604
= 127 21757
spec 20317 21757 20318
= 1 3574
spec 56 127 3837
refl 21757
law 29610
subst 29608 21757 127 29609 29611
mp 29606 29607 29612
mp 29588 29605 29613
= 29593 598
imp 29615 89
all 29616
imp 29617 89
imp 5494 29618
imp 18573 29619
= 246 593
imp 29621 89
all 29622
imp 29623 89
+ 21684 1
= 29625 1031
imp 29626 89
all 29627
imp 29628 89
imp 123 29629
imp 29624 29630
all 29631
= 29625 163
imp 29633 89
all 29634
imp 29635 89
imp 123 29636
imp 523 29637
all 29638
all 29639
spec 172 51 3837
spec 29640 183 29641
spec 29632 127 29642
spec 29620 127 29643
mp 6116 29644 6118
mp 4528 29645 17351
mp 29584 29614 29646
mp 29574 29579 29647
mp 29567 29570 29648
mp 490 3837 29649
* 1 29560
+ 29651 142
* 29652 333
+ 29653 5
= 29562 29654
spec 29532 29652 3837
s 500
* 29657 29528
+ 394 29658
* 1 29528
+ 29660 394
* 29661 458
+ 29662 17
= 29659 29663
s 28774
* 3747 542
+ 29666 5
* 29665 29667
+ 542 29668
* 1 29667
+ 29670 542
* 29671 3748
+ 29672 5
= 29669 29673
all 29674
s 28793
* 4146 17
+ 29677 5
* 29676 29678
+ 17 29679
* 1 29678
+ 29681 17
* 29682 4147
+ 29683 5
= 29680 29684
all 29685
all 29686
spec 485 332 3837
spec 29687 142 29688
spec 29675 5 29689
spec 29664 1 29690
mp 29655 29656 29691
intro 29692
mp 29534 29650 29693
intro 29694
mp 29537 3837 29695
= 28840 29542
imp 29697 89
all 29698
imp 29699 89
* 3594 1
= 29701 5
imp 29702 89
all 29703
imp 29704 89
+ 720 5
= 29706 3600
imp 29707 89
all 29708
imp 29709 89
imp 29710 89
imp 3598 29711
imp 29712 89
imp 29705 29713
imp 3607 29714
+ 29666 127
* 29477 29716
* 5455 1
= 29718 5
imp 29719 89
all 29720
imp 29721 89
+ 810 5
= 29723 5600
imp 29724 89
all 29725
imp 29726 89
imp 29727 89
imp 5599 29728
imp 29729 89
imp 29722 29730
imp 5607 29731
all 29732
* 4111 1
= 29734 5
imp 29735 89
all 29736
imp 29737 89
+ 1249 5
= 29739 4117
imp 29740 89
all 29741
imp 29742 89
imp 29743 89
imp 4115 29744
imp 29745 89
imp 29738 29746
imp 4124 29747
all 29748
all 29749
+ 1511 5
= 29751 492
imp 29752 89
all 29753
imp 29754 89
imp 29755 89
imp 490 29756
imp 29757 89
imp 504 29758
imp 4404 29759
all 29760
all 29761
all 29762
spec 518 542 3837
spec 29763 394 29764
spec 29750 5 29765
spec 29733 1 29766
spec 29715 29717 29767
mp 558 29768 3837
= 28840 29539
imp 29770 89
all 29771
imp 29772 89
* 4192 142
s 29774
= 29701 29775
imp 29776 89
all 29777
imp 29778 89
* 29775 5
= 29701 29780
imp 29781 89
all 29782
imp 29783 89
imp 29779 29784
= 29718 17
imp 29786 89
all 29787
imp 29788 89
= 29718 69
imp 29790 89
all 29791
imp 29792 89
imp 29789 29793
all 29794
spec 279 29474 3837
spec 29795 29477 29796
spec 29785 29716 29797
* 6 549
s 29799
* 29800 1
= 29801 29775
imp 29802 89
all 29803
imp 29804 89
imp 9266 29805
spec 29806 5 3837
mp 541 29807 3837
mp 29773 29798 29808
mp 29700 29769 29809
intro 29810
intro 29811
gen 29812
gen 29813
mp 29554 29696 29814
intro 29815
mp 29557 29563 29816
intro 29817
mp 29525 3837 29818
intro 29819
gen 29820
mp 29485 29508 29821
intro 29822
dne 29823
intro 29824
intro 29825
intro 29826
gen 29827
gen 29828
gen 29829
gen 29830
mp 582 29473 29831
intro 29832
mp 490 3837 3837
intro 29834
intro 29835
mp 498 3837 29836
intro 29837
dne 29838
mp 490 3837 29839
mp 496 3837 3837
intro 29841
intro 29842
mp 498 3837 29843
intro 29844
dne 29845
= 14629 3754
imp 29847 89
all 29848
imp 29849 89
= 28774 17
imp 29851 89
all 29852
+ 549 127
= 29854 4153
imp 29855 89
all 29856
imp 29857 89
* 8 3748
+ 29859 127
= 14629 29860
spec 29856 8 3837
* 18 4147
+ 29863 142
= 19762 29864
* 5 3748
+ 29866 127
refl 542
law 29868
subst 2516 542 29867 3837 29869
* 17 4147
+ 29871 142
+ 29872 1
= 29873 29864
* 4147 5
= 1 29875
refl 28774
law 29877
subst 29876 28774 17 3837 29878
subst 2006 17 28774 29879 9856
+ 29872 29875
= 29881 1
* 1 13532
+ 768 127
+ 13533 29884
+ 5 29885
+ 10067 29886
+ 29883 29887
+ 1 29888
= 1 29864
= 29864 1
+ 13533 768
+ 5 29892
+ 10067 29893
+ 29883 29894
+ 1 29895
+ 29896 127
* 5 12538
* 17 12538
+ 29899 12992
+ 17 29900
+ 937 29901
+ 29898 29902
+ 5 29903
+ 29904 142
= 29905 1
+ 29895 127
+ 1 29907
+ 29903 142
+ 5 29909
= 29910 8
= 29909 1
+ 29894 127
+ 29883 29913
+ 29902 142
+ 29898 29915
+ 29898 1
= 29916 29917
= 29915 1
+ 29893 127
+ 10067 29920
+ 29901 142
+ 937 29922
= 29923 10043
= 29922 1
+ 29892 127
+ 5 29926
+ 29900 142
+ 17 29928
= 29929 25
+ 29900 1
+ 12992 1
+ 29899 29932
= 29931 29933
* 127 13348
+ 29935 5
+ 29936 1
+ 29935 8
= 29937 29938
all 29939
spec 23 13533 3837
spec 29940 768 29941
spec 29934 127 29942
refl 29927
law 29944
subst 29930 29926 29885 29943 29945
+ 29901 1
+ 17 29931
= 29947 29948
+ 127 8
= 174 29950
all 29951
spec 23 5 3837
spec 29952 29892 29953
spec 29949 127 29954
subst 29925 29927 29886 29946 29955
refl 29921
law 29957
subst 29924 29920 29886 29956 29958
+ 29902 1
+ 937 29947
= 29960 29961
+ 10048 5
+ 29963 1
+ 10048 8
= 29964 29965
all 29966
spec 23 10067 3837
spec 29967 29893 29968
spec 29962 127 29969
subst 29919 29921 29887 29959 29970
refl 29914
law 29972
subst 29918 29913 29887 29971 29973
+ 29903 1
+ 29898 29960
= 29975 29976
* 17 13348
+ 29978 5
+ 29979 1
+ 29978 8
= 29980 29981
all 29982
spec 23 29883 3837
spec 29983 29894 29984
spec 29977 127 29985
subst 29912 29914 29888 29974 29986
refl 29908
law 29988
subst 29911 29907 29888 29987 29989
+ 29904 1
+ 5 29975
= 29991 29992
spec 23 1 3837
spec 22 29895 29994
spec 29993 127 29995
subst 29906 29908 29889 29990 29996
= 29864 18724
= 29863 1
+ 13532 394
+ 51 30000
* 13 30001
+ 12538 542
+ 51 30003
* 20161 30004
= 30005 1
+ 29883 10067
+ 1 30007
+ 30008 29893
+ 29898 937
+ 5 30010
+ 30011 29901
= 30012 1
+ 30007 29893
+ 1 30014
+ 30010 29901
+ 5 30016
= 30017 8
+ 30010 1
+ 29898 10043
= 30019 30020
spec 29983 10067 29984
spec 30021 29893 30022
refl 30015
law 30024
subst 30018 30014 29895 30023 30025
+ 30011 1
+ 5 30019
= 30027 30028
spec 22 30007 29994
spec 30029 29893 30030
subst 30013 30015 29896 30026 30031
* 1 30001
* 5 30001
+ 30033 30034
* 5 30004
* 17 30004
+ 30036 30037
= 30038 1
+ 30008 30034
+ 30011 30037
= 30041 30027
= 30037 1
* 5 51
* 5 30000
+ 30044 30045
* 17 30003
+ 15892 30047
= 30048 1
+ 5 30045
+ 17 30047
= 30051 25
+ 12538 1
* 17 30053
+ 29899 70
= 30054 30055
* 127 8
+ 163 268
= 30057 30058
all 30059
spec 74 5 3837
spec 30060 13532 30061
spec 30056 394 30062
refl 30050
law 30064
subst 30052 30045 29892 30063 30065
+ 1 30047
= 30048 30067
refl 30046
law 30069
subst 30068 30044 5 25070 30070
subst 30049 30050 29893 30066 30071
* 17 246
+ 15892 70
= 30073 30074
spec 30060 51 30061
spec 30075 30000 30076
subst 30043 30046 29893 30072 30077
refl 30040
law 30079
subst 30042 30034 29893 30078 30080
+ 1 30037
= 30038 30082
= 30036 1
* 1 30000
+ 52 30085
* 5 30003
+ 30044 30087
= 30088 1
+ 1 30085
+ 5 30087
= 30091 8
* 5 30053
+ 29898 59
= 30093 30094
spec 74 1 3837
spec 73 13532 30096
spec 30095 394 30097
refl 30090
law 30099
subst 30092 30085 30007 30098 30100
+ 1 30087
= 30088 30102
spec 53 1 3837
refl 30086
law 30105
subst 30103 52 1 30104 30106
subst 30089 30090 30008 30101 30107
* 5 246
+ 30044 59
= 30109 30110
spec 73 51 30096
spec 30111 30000 30112
subst 30084 30086 30008 30108 30113
refl 30035
law 30115
subst 30083 30033 30008 30114 30116
subst 30039 30040 30009 30081 30117
* 20161 1
+ 59 70
= 30119 30120
spec 80 1 3837
spec 79 5 30122
spec 30121 30001 30123
subst 30006 30035 30009 30118 30124
subst 30006 30009 29896 30032 30125
* 13 3748
* 20161 4147
= 30128 30119
= 4147 1
+ 30000 51
+ 30003 51
= 30132 1
+ 51 394
+ 13532 30134
+ 12538 246
+ 51 30053
= 30136 30137
+ 13348 8
+ 13348 1
+ 5 30140
= 30139 30141
all 30142
spec 34 13532 3837
spec 30143 51 30144
spec 30138 394 30145
+ 13532 25359
+ 542 51
+ 12538 30148
= 30149 30053
spec 19831 51 19832
refl 30147
law 30152
subst 30150 25359 30134 30151 30153
+ 30003 1
+ 12538 1503
= 30155 30156
+ 13348 5
+ 30158 1
= 30159 30139
all 30160
spec 23 13532 3837
spec 30161 394 30162
spec 30157 51 30163
subst 30133 30147 30135 30154 30164
subst 30133 30135 30001 30146 30165
s 30000
= 1 30132
+ 30000 0
s 30169
+ 30003 0
s 30171
= 30172 208
add0 30000
law 30174
refl 30170
law 30176
subst 30173 30169 30000 30175 30177
addS 30000 0
law 30179
subst 30133 30170 30167 30178 30180
refl 30131
law 30182
subst 30168 30131 30167 30181 30183
= 4147 208
= 4146 1
* 22935 394
* 30134 542
= 30188 1
+ 394 13532
spec 19831 13532 19832
+ 3732 13532
+ 4161 12538
+ 1 12538
= 30193 30194
spec 56 394 3837
refl 30192
law 30197
subst 30195 3732 394 30196 30198
* 30134 1
+ 55 1283
= 30200 30201
spec 22960 142 22961
spec 30202 394 30203
subst 30189 30192 30190 30199 30204
subst 30189 30190 30000 30191 30205
= 4146 12984
= 593 1
= 1 25359
= 25359 1
= 24996 208
add0 142
law 30212
refl 22974
law 30214
subst 30211 22973 142 30213 30215
addS 142 0
law 30217
subst 30210 22974 591 30216 30218
refl 22969
law 30220
subst 30209 22969 591 30219 30221
subst 30208 22969 22935 25362 30222
refl 3747
law 30224
subst 30207 591 22935 30223 30225
subst 30186 30187 30000 30206 30226
refl 3748
law 30228
subst 30185 3747 30000 30227 30229
subst 30130 30167 30131 30184 30230
subst 30130 30131 30001 30166 30231
refl 30127
law 30233
subst 30129 3748 30001 30232 30234
= 29863 4152
refl 29859
law 30237
subst 30236 8 13 20183 30238
subst 29999 30127 30002 30235 30239
subst 29999 30002 29896 30126 30240
refl 29860
law 30242
subst 29998 29859 29896 30241 30243
subst 29891 29897 29889 29997 30244
subst 29890 29860 29889 30245 30243
+ 29886 30008
+ 12992 142
+ 29899 30248
+ 17 30249
+ 30250 30011
= 30251 1
+ 10067 29885
+ 29883 30253
+ 1 30254
+ 5 30255
+ 937 30249
+ 29898 30257
+ 5 30258
+ 17 30259
= 30260 1
+ 5 30254
+ 1 30262
+ 17 30258
+ 5 30264
= 30265 8
= 30264 1
+ 5 30253
+ 29883 30268
+ 17 30257
+ 29898 30270
= 30271 29917
+ 17 10043
+ 937 25
= 30273 30274
+ 5 128
= 29950 30276
all 30277
spec 34 5 3837
spec 30278 10067 30279
spec 30275 29885 30280
refl 30269
law 30282
subst 30272 30268 29887 30281 30283
+ 17 29917
+ 29898 25
= 30285 30286
spec 30278 29883 30279
spec 30287 30253 30288
subst 30267 30269 29888 30284 30289
refl 30263
law 30291
subst 30266 30262 29888 30290 30292
spec 30278 1 30279
spec 32 30254 30294
subst 30261 30263 29889 30293 30295
+ 29885 30008
+ 5 30297
+ 30249 30011
+ 17 30299
= 30300 25
= 30299 1
+ 10067 29884
+ 29883 30303
+ 1 30304
+ 13533 30305
+ 937 30248
+ 29898 30307
+ 5 30308
+ 29899 30309
= 30310 1
+ 13533 30304
+ 1 30312
+ 29899 30308
+ 5 30314
= 30315 8
= 30314 1
+ 13533 30303
+ 29883 30318
+ 29899 30307
+ 29898 30320
= 30321 29917
+ 29899 10043
+ 29899 1
+ 937 30324
= 30323 30325
+ 29935 1
+ 5 30327
= 29938 30328
all 30329
spec 34 13533 3837
spec 30330 10067 30331
spec 30326 29884 30332
refl 30319
law 30334
subst 30322 30318 30253 30333 30335
+ 29899 29917
+ 29898 30324
= 30337 30338
spec 30330 29883 30331
spec 30339 30303 30340
subst 30317 30319 30254 30336 30341
refl 30313
law 30343
subst 30316 30312 30254 30342 30344
+ 29899 8
+ 5 30324
= 30346 30347
spec 30330 1 30331
spec 30348 30304 30349
subst 30311 30313 30255 30345 30350
+ 29884 30008
+ 13533 30352
+ 30248 30011
+ 29899 30354
= 30355 30324
= 30354 1
+ 10067 127
+ 29883 30358
+ 1 30359
+ 768 30360
+ 937 142
+ 29898 30362
+ 5 30363
+ 12992 30364
= 30365 1
+ 768 30359
+ 1 30367
+ 12992 30363
+ 5 30369
= 30370 8
= 30369 1
+ 768 30358
+ 29883 30373
+ 12992 30362
+ 29898 30375
= 30376 29917
+ 12992 10043
+ 937 29932
= 30378 30379
+ 19429 8
+ 19429 1
+ 5 30382
= 30381 30383
all 30384
spec 34 768 3837
spec 30385 10067 30386
spec 30380 127 30387
refl 30374
law 30389
subst 30377 30373 30303 30388 30390
+ 12992 29917
+ 29898 29932
= 30392 30393
spec 30385 29883 30386
spec 30394 30358 30395
subst 30372 30374 30304 30391 30396
refl 30368
law 30398
subst 30371 30367 30304 30397 30399
+ 12992 8
+ 5 29932
= 30401 30402
spec 30385 1 30386
spec 30403 30359 30404
subst 30366 30368 30305 30400 30405
+ 127 30008
+ 768 30407
+ 142 30011
+ 12992 30409
= 30410 29932
= 30409 1
+ 127 30007
+ 1 30413
+ 142 30010
+ 5 30415
= 30416 8
= 30415 1
+ 127 10067
+ 29883 30419
+ 142 937
+ 29898 30421
= 30422 29917
spec 19382 10067 19383
refl 30420
law 30425
subst 30423 30419 30358 30424 30426
+ 142 29917
+ 29898 143
= 30428 30429
+ 394 8
+ 5 1344
= 30431 30432
all 30433
spec 34 127 3837
spec 30434 29883 30435
spec 30430 10067 30436
subst 30418 30420 30359 30427 30437
refl 30414
law 30439
subst 30417 30413 30359 30438 30440
spec 30434 1 30435
spec 25353 30007 30442
subst 30412 30414 30360 30441 30443
refl 30408
law 30445
subst 30411 30407 30360 30444 30446
+ 30248 1
+ 12992 143
= 30448 30449
+ 19429 5
+ 30451 1
= 30452 30381
all 30453
spec 23 768 3837
spec 30454 127 30455
spec 30450 30008 30456
subst 30357 30408 30361 30447 30457
subst 30357 30361 30305 30406 30458
refl 30353
law 30460
subst 30356 30352 30305 30459 30461
+ 30249 1
+ 29899 30448
= 30463 30464
spec 29940 29884 29941
spec 30465 30008 30466
subst 30302 30353 30306 30462 30467
subst 30302 30306 30255 30351 30468
refl 30298
law 30470
subst 30301 30297 30255 30469 30471
+ 30250 1
+ 17 30463
= 30473 30474
spec 29952 29885 29953
spec 30475 30008 30476
subst 30252 30298 30256 30472 30477
subst 30252 30256 29889 30296 30478
+ 29886 28774
+ 30250 29875
= 30481 30473
= 29875 1
* 30001 1
* 30004 5
= 30485 1
* 30000 1
+ 55 30487
* 30003 5
+ 749 30489
= 30490 1
+ 1 30487
+ 5 30489
= 30493 8
= 30489 1
+ 24613 1283
* 12538 5
+ 30497 12644
= 30498 1
+ 29883 1283
+ 29898 12644
= 30501 29917
refl 30500
law 30503
subst 30502 1283 10067 13242 30504
= 30498 20459
= 30497 1
* 142 10067
* 394 937
= 30509 1
* 12886 394
* 768 1
* 5 1283
= 30512 30513
spec 85 142 15372
spec 30514 394 30515
* 1428 394
* 2092 542
= 30518 12984
refl 30517
law 30520
subst 30519 1428 12886 13251 30521
= 1 30518
spec 13554 1 13555
spec 15415 394 30524
subst 30523 30517 30508 30525 30521
subst 30510 30517 30511 30522 30526
subst 30510 30511 29883 30516 30527
* 394 12644
= 30529 1283
refl 24614
law 30531
subst 30530 1283 10067 13242 30532
spec 13569 1 13570
subst 30507 24614 30508 30533 30534
subst 30507 30508 29883 30528 30535
refl 30496
law 30537
subst 30506 24613 29883 30536 30538
subst 30499 30500 30007 30505 30539
* 30003 1
+ 13567 1554
= 30541 30542
* 30158 1
* 13348 1
+ 30545 59
= 30544 30546
all 30547
spec 80 13532 3837
spec 30548 394 30549
spec 30543 1 30550
subst 30495 30496 30007 30540 30551
refl 30492
law 30553
subst 30494 30487 30007 30552 30554
+ 1 30489
= 30490 30556
refl 30488
law 30558
subst 30557 55 1 21728 30559
subst 30491 30492 30008 30555 30560
* 30004 1
+ 55 30541
= 30562 30563
spec 22960 30000 22961
spec 30564 1 30565
subst 30486 30488 30008 30561 30566
= 29875 64
subst 30568 3748 30001 30232 29878
subst 30483 30484 30008 30567 30569
refl 30480
law 30571
subst 30482 28774 30008 30570 30572
+ 1 29875
= 29881 30574
= 29872 1
= 29872 18724
= 29871 1
= 29871 70
refl 29866
law 30580
subst 30579 3748 30001 30232 30581
subst 30578 30034 29893 30078 30582
refl 29867
law 30584
subst 30577 29866 29893 30583 30585
subst 30576 29920 29886 29956 30586
+ 29867 28774
refl 30588
law 30589
subst 30575 29867 29886 30587 30590
subst 29882 30480 30247 30573 30591
subst 29882 30247 29889 30479 30592
subst 29882 29889 29860 30246 30593
subst 29874 28774 17 29880 30594
subst 29865 29867 542 29870 30595
mp 29861 29862 30596
intro 30597
mp 29858 3837 30598
intro 30599
gen 30600
mp 29853 3837 30601
intro 30602
dne 30603
mp 29850 3837 30604
intro 30605
gen 30606
mp 495 29846 30607
intro 30608
dne 30609
mp 509 29840 30610
intro 30611
intro 30612
intro 30613
gen 30614
gen 30615
gen 30616
gen 30617
gen 30618
mp 519 29833 30619
intro 30620
* 696 2218
+ 127 30622
= 30623 1
* 127 127
* 17 30625
* 1 30626
+ 17 2745
+ 5 30628
+ 30627 30629
+ 15364 30630
+ 15355 30631
+ 64 30632
* 5 2218
+ 30634 127
* 30635 591
+ 30636 17
= 1 30637
= 30637 1
+ 30627 30628
+ 15364 30640
+ 15355 30641
+ 64 30642
+ 30643 5
* 5 2740
* 142 142
* 127 30646
* 5 30647
+ 127 13086
+ 30648 30649
+ 13087 30650
+ 30645 30651
+ 1949 30652
+ 30653 17
= 30654 1
+ 30642 5
+ 64 30656
+ 30652 17
+ 1949 30658
= 30659 13637
= 30658 1
+ 30641 5
+ 15355 30662
+ 30651 17
+ 30645 30664
+ 30645 1
= 30665 30666
= 30664 1
+ 30640 5
+ 15364 30669
+ 30650 17
+ 13087 30671
+ 13087 1
= 30672 30673
= 30671 1
+ 30628 5
+ 30627 30676
+ 30649 17
+ 30648 30678
+ 30648 1
= 30679 30680
= 30678 1
+ 5 2745
+ 17 30683
+ 127 25
+ 17 128
= 30685 30686
spec 25354 5 25355
spec 30687 2745 30688
+ 2745 5
+ 17 30690
+ 13086 17
+ 127 30692
= 30693 128
+ 13086 1
+ 1 13086
= 30695 30696
spec 15 2745 3837
spec 30697 5 30698
refl 30691
law 30700
subst 30694 30690 30683 30699 30701
+ 30649 1
+ 127 30695
= 30703 30704
spec 25370 2745 25371
spec 30705 5 30706
subst 30682 30691 30684 30702 30707
subst 30682 30684 30629 30689 30708
refl 30677
law 30710
subst 30681 30676 30629 30709 30711
+ 30650 1
+ 30648 30703
= 30713 30714
* 394 394
* 142 30716
* 17 30717
+ 30718 5
+ 30719 1
+ 30718 8
= 30720 30721
all 30722
spec 23 30627 3837
spec 30723 30628 30724
spec 30715 5 30725
subst 30675 30677 30630 30712 30726
refl 30670
law 30728
subst 30674 30669 30630 30727 30729
+ 30651 1
+ 13087 30713
= 30731 30732
* 17 13532
+ 30734 5
+ 30735 1
+ 30734 8
= 30736 30737
all 30738
spec 23 15364 3837
spec 30739 30640 30740
spec 30733 5 30741
subst 30668 30670 30631 30730 30742
refl 30663
law 30744
subst 30667 30662 30631 30743 30745
+ 30652 1
+ 30645 30731
= 30747 30748
* 17 884
+ 30750 5
+ 30751 1
+ 30750 8
= 30752 30753
all 30754
spec 23 15355 3837
spec 30755 30641 30756
spec 30749 5 30757
subst 30661 30663 30632 30746 30758
refl 30657
law 30760
subst 30660 30656 30632 30759 30761
+ 30653 1
+ 1949 30747
= 30763 30764
+ 30690 1
+ 2745 8
= 30766 30767
all 30768
spec 23 64 3837
spec 30769 30642 30770
spec 30765 5 30771
subst 30655 30657 30633 30762 30772
= 30637 42
= 30636 1
+ 15364 17
+ 64 30776
* 30777 22933
+ 13087 127
+ 1949 30779
* 30780 22935
= 30781 1
+ 64 15355
+ 30783 30641
+ 1949 30645
+ 30785 1
+ 1949 30666
= 30786 30787
spec 30769 15355 30770
spec 30788 30641 30789
* 64 22933
* 30776 22933
+ 30791 30792
* 1949 22935
* 30779 22935
+ 30794 30795
= 30796 1
+ 30783 30792
+ 30785 30795
= 30799 30786
= 30795 1
+ 15364 30627
+ 30802 30628
+ 13087 30648
+ 30804 1
+ 13087 30680
= 30805 30806
spec 30739 30627 30740
spec 30807 30628 30808
* 15364 22933
* 17 22933
+ 30810 30811
* 13087 22935
* 127 22935
+ 30813 30814
= 30815 1
+ 30802 30811
+ 30804 30814
= 30818 30805
= 30814 1
+ 15892 2745
* 127 51
+ 30822 13086
= 30823 30696
refl 30821
law 30825
subst 30824 15892 17 15893 30826
* 127 246
+ 30822 268
= 30828 30829
* 142 8
+ 2124 1428
= 30831 30832
all 30833
spec 74 17 3837
spec 30834 51 30835
spec 30830 127 30836
subst 30820 30821 30628 30827 30837
refl 30817
law 30839
subst 30819 30811 30628 30838 30840
+ 1 30814
= 30815 30842
= 30813 1
* 15364 51
* 15364 127
+ 30845 30846
* 13087 51
* 13087 142
+ 30848 30849
= 30850 1
+ 15364 30846
+ 13087 30849
= 30853 30673
= 30849 1
* 2745 127
* 1 30856
* 13086 142
* 5 30858
= 30859 59
spec 16339 127 16340
refl 30857
law 30862
subst 30860 30856 30626 30861 30863
* 13087 1
* 5 16337
= 30865 30866
spec 85 2745 15372
spec 30867 127 30868
subst 30855 30857 30627 30864 30869
refl 30852
law 30871
subst 30854 30846 30627 30870 30872
+ 1 30849
= 30850 30874
spec 53 15364 3837
refl 30847
law 30877
subst 30875 30845 15364 30876 30878
subst 30851 30852 30802 30873 30879
* 13087 246
+ 30848 30865
= 30881 30882
* 30734 8
* 30734 5
* 30734 1
+ 30885 30886
= 30884 30887
all 30888
spec 74 15364 3837
spec 30889 51 30890
spec 30883 127 30891
subst 30844 30847 30802 30880 30892
refl 30812
law 30894
subst 30843 30810 30802 30893 30895
subst 30816 30817 30803 30841 30896
* 30779 1
+ 30865 268
= 30898 30899
* 30735 1
+ 30886 59
= 30901 30902
all 30903
spec 80 15364 3837
spec 30904 17 30905
spec 30900 22933 30906
subst 30801 30812 30803 30897 30907
subst 30801 30803 30641 30809 30908
refl 30798
law 30910
subst 30800 30792 30641 30909 30911
+ 1 30795
= 30796 30913
= 30794 1
* 64 51
* 64 127
+ 30916 30917
* 1949 51
* 1949 142
+ 30919 30920
= 30921 1
+ 64 30917
+ 1949 30920
= 30924 13637
spec 15371 127 15373
refl 30923
law 30927
subst 30925 30917 15355 30926 30928
+ 1 30920
= 30921 30930
spec 53 64 3837
refl 30918
law 30933
subst 30931 30916 64 30932 30934
subst 30922 30923 30783 30929 30935
* 1949 246
+ 30919 15369
= 30937 30938
* 2745 8
* 2745 5
+ 30941 16308
= 30940 30942
all 30943
spec 74 64 3837
spec 30944 51 30945
spec 30939 127 30946
subst 30915 30918 30783 30936 30947
refl 30793
law 30949
subst 30914 30791 30783 30948 30950
subst 30797 30798 30784 30912 30951
* 30780 1
+ 15369 30898
= 30953 30954
* 30690 1
+ 16308 59
= 30956 30957
all 30958
spec 80 64 3837
spec 30959 30776 30960
spec 30955 22933 30961
subst 30782 30793 30784 30952 30962
subst 30782 30784 30643 30790 30963
* 30777 313
* 30780 591
= 30966 30953
refl 30965
law 30968
subst 30967 313 22933 22985 30969
* 1 591
= 30636 30971
= 30635 1
+ 64 15364
+ 30974 17
+ 1949 13087
+ 30976 1
+ 1949 30673
= 30977 30978
spec 30769 15364 30770
spec 30979 17 30980
= 30635 19762
= 30634 1
* 1 30683
* 5 25
+ 1949 59
= 30985 30986
spec 73 5 30096
spec 30987 2745 30988
= 30634 59
= 2218 1
= 2218 42
refl 475
law 30993
subst 30992 378 2745 12889 30994
subst 30991 30690 30683 30699 30995
refl 478
law 30997
subst 30990 475 30683 30996 30998
subst 30983 30984 30974 30989 30999
refl 479
law 31001
subst 30982 478 30974 31000 31002
subst 30973 30975 30777 30981 31003
refl 480
law 31005
subst 30972 479 30777 31004 31006
subst 30775 30965 30778 30970 31007
subst 30775 30778 30643 30964 31008
refl 481
law 31010
subst 30774 480 30643 31009 31011
subst 30639 30644 30633 30773 31012
subst 30638 481 30633 31013 31011
+ 30627 30683
+ 15364 31015
+ 15355 31016
+ 64 31017
+ 17 31018
+ 17 13086
+ 30648 31020
+ 13087 31021
+ 30645 31022
+ 1949 31023
+ 127 31024
= 31025 1
+ 17 31017
+ 64 31027
+ 127 31023
+ 1949 31029
= 31030 13637
= 31029 1
+ 17 31016
+ 15355 31033
+ 127 31022
+ 30645 31035
= 31036 30666
= 31035 1
+ 17 31015
+ 15364 31039
+ 127 31021
+ 13087 31041
= 31042 30673
= 31041 1
+ 30627 30684
+ 127 31020
+ 30648 31046
= 31047 30680
refl 31045
law 31049
subst 31048 30684 30629 30689 31050
+ 127 30680
+ 30648 128
= 31052 31053
spec 25354 30627 25355
spec 31054 30683 31055
subst 31044 31045 30630 31051 31056
refl 31040
law 31058
subst 31043 31039 30630 31057 31059
+ 127 30673
+ 13087 128
= 31061 31062
spec 25354 15364 25355
spec 31063 31015 31064
subst 31038 31040 30631 31060 31065
refl 31034
law 31067
subst 31037 31033 30631 31066 31068
+ 127 30666
+ 30645 128
= 31070 31071
spec 25354 15355 25355
spec 31072 31016 31073
subst 31032 31034 30632 31069 31074
refl 31028
law 31076
subst 31031 31027 30632 31075 31077
+ 127 13637
+ 1949 128
= 31079 31080
spec 25354 64 25355
spec 31081 31017 31082
subst 31026 31028 30633 31078 31083
= 30623 128
= 30622 1
+ 1 1058
+ 51 31087
* 31088 30683
+ 5 1799
+ 51 31090
* 31091 31020
= 31092 1
+ 15355 30802
+ 64 31094
+ 30683 31095
+ 30645 30804
+ 1949 31097
+ 31020 31098
= 31099 1
+ 30627 2745
+ 15364 31101
+ 15355 31102
+ 64 31103
+ 5 31104
+ 30648 13086
+ 13087 31106
+ 30645 31107
+ 1949 31108
+ 17 31109
= 31110 1
+ 5 31103
+ 64 31112
+ 17 31108
+ 1949 31114
= 31115 13637
= 31114 1
+ 5 31102
+ 15355 31118
+ 17 31107
+ 30645 31120
= 31121 30666
= 31120 1
+ 5 31101
+ 15364 31124
+ 17 31106
+ 13087 31126
= 31127 30673
+ 17 30680
+ 30648 25
= 31129 31130
spec 30278 30627 30279
spec 31131 2745 31132
refl 31125
law 31134
subst 31128 31124 31015 31133 31135
+ 17 30673
+ 13087 25
= 31137 31138
spec 30278 15364 30279
spec 31139 31101 31140
subst 31123 31125 31016 31136 31141
refl 31119
law 31143
subst 31122 31118 31016 31142 31144
+ 17 30666
+ 30645 25
= 31146 31147
spec 30278 15355 30279
spec 31148 31102 31149
subst 31117 31119 31017 31145 31150
refl 31113
law 31152
subst 31116 31112 31017 31151 31153
+ 17 13637
+ 1949 25
= 31155 31156
spec 30278 64 30279
spec 31157 31103 31158
subst 31111 31113 31018 31154 31159
+ 2745 31095
+ 5 31161
+ 13086 31098
+ 17 31163
= 31164 25
= 31163 1
+ 2745 31094
+ 64 31167
+ 13086 31097
+ 1949 31169
= 31170 13637
= 31169 1
+ 2745 30802
+ 15355 31173
+ 13086 30804
+ 30645 31175
= 31176 30666
= 31175 1
+ 2745 30627
+ 15364 31179
+ 13086 30648
+ 13087 31181
= 31182 30673
spec 30697 30627 30698
refl 31180
law 31185
subst 31183 31179 31101 31184 31186
+ 13086 30673
+ 13087 30695
= 31188 31189
+ 13532 8
+ 13532 1
+ 5 31192
= 31191 31193
all 31194
spec 34 2745 3837
spec 31195 15364 31196
spec 31190 30627 31197
subst 31178 31180 31102 31187 31198
refl 31174
law 31200
subst 31177 31173 31102 31199 31201
+ 13086 30666
+ 30645 30695
= 31203 31204
spec 31195 15355 31196
spec 31205 30802 31206
subst 31172 31174 31103 31202 31207
refl 31168
law 31209
subst 31171 31167 31103 31208 31210
+ 13086 13637
+ 1949 30695
= 31212 31213
spec 31195 64 31196
spec 31214 31094 31215
subst 31166 31168 31104 31211 31216
refl 31162
law 31218
subst 31165 31161 31104 31217 31219
+ 31020 1
+ 17 30695
= 31221 31222
spec 29952 2745 29953
spec 31223 31095 31224
subst 31100 31162 31105 31220 31225
subst 31100 31105 31018 31160 31226
* 51 30683
* 31087 30683
+ 31228 31229
* 51 31020
* 31090 31020
+ 31231 31232
= 31233 1
+ 30683 31229
+ 31020 31232
= 31236 31221
= 31232 1
+ 15355 30627
+ 30974 31239
+ 30645 30648
+ 30976 31241
= 31242 1
+ 15364 31239
+ 64 31244
+ 13087 31241
+ 1949 31246
= 31247 13637
+ 13087 30666
+ 30645 30673
= 31249 31250
+ 30734 1
+ 5 31252
= 30737 31253
all 31254
spec 34 15364 3837
spec 31255 15355 31256
spec 31251 30627 31257
refl 31245
law 31259
subst 31248 31244 31094 31258 31260
spec 30979 31239 30980
subst 31243 31245 31095 31261 31262
* 1058 30683
+ 30984 31264
* 5 31020
* 1799 31020
+ 31266 31267
= 31268 1
+ 30974 31264
+ 30976 31267
= 31271 30977
= 31267 1
* 1058 5
* 1058 2745
+ 31274 31275
* 1799 17
* 1799 13086
+ 31277 31278
= 31279 1
+ 15355 31275
+ 30645 31278
= 31282 30666
= 31278 1
* 127 2745
* 1 31285
* 142 13086
* 5 31287
= 31288 59
= 31287 1
* 378 127
* 2217 142
= 31292 12886
refl 31291
law 31294
subst 31293 378 2745 12889 31295
= 1 31292
* 142 268
= 16289 31298
spec 15416 17 15417
spec 31299 127 31300
subst 31297 31291 31285 31301 31295
subst 31290 31291 30856 31296 31302
subst 31290 30856 30626 30861 31303
refl 31286
law 31305
subst 31289 31285 30626 31304 31306
spec 15404 2745 15405
subst 31284 31286 30627 31307 31308
refl 31281
law 31310
subst 31283 31275 30627 31309 31311
+ 1 31278
= 31279 31313
= 31277 1
* 5 161
= 31316 59
refl 14429
law 31318
subst 31317 163 1758 13023 31319
spec 15404 5 15405
subst 31315 14429 15355 31320 31321
refl 31276
law 31323
subst 31314 31274 15355 31322 31324
subst 31280 31281 31239 31312 31325
* 1799 25
+ 31277 15402
= 31327 31328
* 2735 8
* 2735 5
+ 31331 13110
= 31330 31332
all 31333
spec 74 1058 3837
spec 31334 5 31335
spec 31329 2745 31336
subst 31273 31276 31239 31326 31337
refl 31270
law 31339
subst 31272 31264 31239 31338 31340
+ 1 31267
= 31268 31342
refl 31265
law 31344
subst 31343 30984 30974 30989 31345
subst 31269 31270 31240 31341 31346
* 31090 1
+ 59 15402
= 31348 31349
spec 79 1058 30122
spec 31350 30683 31351
subst 31238 31265 31240 31347 31352
subst 31238 31240 31095 31263 31353
refl 31235
law 31355
subst 31237 31229 31095 31354 31356
+ 1 31232
= 31233 31358
= 31231 1
* 51 2745
+ 749 31361
* 51 13086
+ 21684 31363
= 31364 1
+ 5 31361
+ 17 31363
= 31367 25
spec 56 2745 3837
refl 31366
law 31370
subst 31368 31361 2745 31369 31371
+ 1 31363
= 31364 31373
refl 31362
law 31375
subst 31374 749 5 22033 31376
subst 31365 31366 30683 31372 31377
* 51 25
+ 21684 55
= 31379 31380
* 51 8
+ 749 55
= 31382 31383
all 31384
spec 74 51 3837
spec 31385 5 31386
spec 31381 2745 31387
subst 31360 31362 30683 31378 31388
refl 31230
law 31390
subst 31359 31228 30683 31389 31391
subst 31234 31235 31096 31357 31392
* 31091 1
+ 55 31348
= 31394 31395
spec 22960 31087 22961
spec 31396 30683 31397
subst 31093 31230 31096 31393 31398
subst 31093 31096 31018 31227 31399
* 31088 475
* 31091 2218
= 31402 31394
refl 31401
law 31404
subst 31403 475 30683 30996 31405
* 1 2218
= 30622 31407
= 696 1
+ 31087 51
+ 31090 51
= 31411 1
+ 51 1058
+ 1 31413
+ 5 246
+ 51 8
= 31415 31416
spec 34 1 3837
spec 33 51 31418
spec 31417 1058 31419
+ 1058 51
+ 1 31421
+ 1799 51
+ 5 31423
= 31424 8
+ 1 1799
= 21248 31426
spec 15 1058 3837
spec 31427 51 31428
refl 31422
law 31430
subst 31425 31421 31413 31429 31431
+ 31090 1
+ 5 21248
= 31433 31434
spec 22 1058 29994
spec 31435 51 31436
subst 31412 31422 31414 31432 31437
subst 31412 31414 31088 31420 31438
s 31087
= 1 31411
+ 31087 0
s 31442
+ 31090 0
s 31444
= 31445 208
add0 31087
law 31447
refl 31443
law 31449
subst 31446 31442 31087 31448 31450
addS 31087 0
law 31452
subst 31412 31443 31440 31451 31453
refl 31410
law 31455
subst 31441 31410 31440 31454 31456
= 696 208
= 598 1
* 22933 1
* 22935 5
= 31461 1
+ 55 268
+ 749 2124
= 31464 1
+ 1 268
+ 5 2124
= 31467 8
refl 31466
law 31469
subst 31468 268 1058 13859 31470
+ 1 2124
= 31464 31472
refl 31463
law 31474
subst 31473 55 1 21728 31475
subst 31465 31466 31087 31471 31476
spec 22955 1 22962
subst 31462 31463 31087 31477 31478
= 598 64
refl 318
law 31481
subst 31480 313 22933 22985 31482
subst 31459 31460 31087 31479 31483
refl 474
law 31485
subst 31458 318 31087 31484 31486
subst 31409 31440 31410 31457 31487
subst 31409 31410 31088 31439 31488
refl 476
law 31490
subst 31408 474 31088 31489 31491
subst 31086 31401 31089 31406 31492
subst 31086 31089 31018 31400 31493
refl 477
law 31495
subst 31085 476 31018 31494 31496
subst 30624 31019 30633 31084 31497
subst 30624 30633 481 31014 31498
gen 31499
gen 31500
gen 31501
gen 31502
mp 486 30621 31503
intro 31504
imp 453 29481
all 31506
imp 31507 89
all 31508
imp 31509 89
imp 219 31510
all 31511
spec 31511 1 3837
mp 107 31513 21673
intro 31514
imp 317 29481
all 31516
imp 31517 89
all 31518
imp 31519 89
imp 409 31520
imp 31511 31521
all 31522
imp 3134 464
all 31524
imp 31525 89
all 31526
imp 31527 89
imp 112 31528
ind 31511
s 18622
* 31531 1
* 333 0
s 31533
= 31532 31534
imp 31535 89
all 31536
imp 31537 89
imp 3134 31538
all 31539
spec 31526 0 3837
mp 31540 31541 22119
intro 31542
intro 31543
mp 31529 31530 31544
spec 28737 5 28738
mp 117 31546 28740
mp 409 31547 3837
mp 219 3837 31548
* 4147 17
s 31550
= 29491 31551
imp 31552 89
all 31553
imp 31554 89
imp 17896 31555
all 31556
imp 31557 89
all 31558
imp 31559 89
* 414 5
= 31561 29665
imp 31562 89
all 31563
imp 31564 89
imp 31565 89
all 31566
* 544 5
= 31568 29676
imp 31569 89
all 31570
imp 31571 89
imp 31572 89
all 31573
imp 31574 89
imp 2186 31575
imp 4528 31576
imp 28275 31577
imp 3382 31578
imp 4249 2536
imp 259 31580
all 31581
* 715 5
s 29701
= 31583 31584
imp 31585 89
all 31586
imp 31587 89
imp 31588 89
all 31589
imp 31590 89
imp 409 31591
imp 4582 31592
imp 31582 31593
imp 4502 31594
all 31595
imp 393 2515
imp 259 31597
all 31598
* 805 5
* 3767 1
s 31601
= 31600 31602
imp 31603 89
all 31604
imp 31605 89
imp 31606 89
all 31607
imp 31608 89
imp 409 31609
imp 405 31610
imp 31599 31611
imp 4536 31612
all 31613
all 31614
spec 430 127 3837
spec 31615 17 31616
spec 31596 17 31617
spec 31579 5 31618
mp 389 31619 3837
mp 401 31620 3837
mp 4476 31621 4761
mp 827 31622 3837
* 4192 17
s 31624
= 29801 31625
imp 31626 89
all 31627
imp 31628 89
imp 20686 31629
all 31630
imp 31631 89
all 31632
imp 31633 89
= 7 876
imp 31635 89
all 31636
imp 31637 89
* 28506 1
* 4271 17
s 31640
= 31639 31641
imp 31642 89
all 31643
imp 31644 89
imp 31638 31645
all 31646
imp 31647 89
all 31648
imp 31649 89
* 142 31625
+ 31651 17
* 4192 31652
s 31653
= 29801 31654
imp 31655 89
all 31656
imp 31657 89
imp 20686 31658
all 31659
* 17 29665
+ 31661 1
spec 31648 31662 3837
* 805 1
= 31664 5
imp 31665 89
all 31666
imp 31667 89
s 29875
* 29539 31669
* 127 31669
+ 31671 5
* 4147 31672
s 31673
= 1 31654
* 4192 1
s 31676
* 142 31677
+ 31678 1
* 4192 31679
s 31680
* 29775 31677
= 31681 31682
* 4271 1
s 31684
* 5 31685
+ 31686 1
* 4271 31687
s 31688
* 4271 5
s 31690
* 31691 31685
= 31689 31692
all 31693
spec 441 4147 3837
spec 31694 127 31695
spec 31683 5 31696
refl 31674
law 31698
subst 31675 31674 31670 31697 31699
imp 5675 89
* 29775 31625
= 29801 31702
imp 31703 89
all 31704
imp 31705 89
* 4271 394
s 31707
= 31664 31708
imp 31709 89
all 31710
imp 31711 89
* 31708 5
= 31664 31713
imp 31714 89
all 31715
imp 31716 89
imp 31712 31717
= 29734 17
imp 31719 89
all 31720
imp 31721 89
= 29734 69
imp 31723 89
all 31724
imp 31725 89
imp 31722 31726
all 31727
* 208 542
s 31729
spec 279 31730 3837
spec 31728 29539 31731
spec 31718 31669 31732
= 31639 31708
imp 31734 89
all 31735
imp 31736 89
imp 9266 31737
spec 31738 1 3837
spec 224 142 29435
spec 281 142 17897
mp 20686 31741 3837
mp 3395 31740 31742
mp 31701 31743 3837
mp 2226 31739 31744
mp 29805 31733 31745
mp 31706 3837 31746
intro 31747
* 4271 127
s 31749
* 31708 31750
= 31639 31751
imp 31752 89
all 31753
imp 31754 89
subst 3823 1 142 3837 5903
* 876 720
s 31757
* 31758 1
= 31759 5
imp 31760 89
all 31761
imp 31762 89
* 31669 29539
= 1 31702
* 29775 1
* 1 29775
= 31766 31767
spec 66 29539 3837
spec 31768 31669 31769
refl 31670
law 31771
subst 31765 31670 31764 31770 31772
* 27445 1
= 31774 31625
imp 31775 89
all 31776
imp 31777 89
= 31759 31750
imp 31779 89
all 31780
imp 31781 89
* 31750 5
= 31759 31783
imp 31784 89
all 31785
imp 31786 89
imp 31782 31787
* 1296 810
s 31789
* 31790 1
= 31791 17
imp 31792 89
all 31793
imp 31794 89
= 31791 69
imp 31796 89
all 31797
imp 31798 89
imp 31795 31799
all 31800
spec 279 27416 3837
spec 31801 31669 31802
spec 31788 29539 31803
* 27416 17
= 31805 31669
spec 31776 17 3837
mp 31806 31807 3837
intro 31808
mp 31778 31804 31809
subst 31763 31764 31670 31773 31810
subst 31755 142 1 31756 31811
mp 31706 3837 31812
intro 31813
mp 31701 31748 31814
intro 31815
dne 31816
subst 31668 31670 31674 31700 31817
intro 31818
gen 31819
mp 31660 31663 31820
intro 31821
mp 31650 3837 31822
intro 31823
gen 31824
mp 31564 3837 31825
intro 31826
dne 31827
mp 31634 3837 31828
intro 31829
gen 31830
mp 31567 31623 31831
intro 31832
dne 31833
mp 31560 3837 31834
intro 31835
gen 31836
mp 31509 31549 31837
intro 31838
dne 31839
intro 31840
intro 31841
gen 31842
mp 31523 31545 31843
mp 31512 31515 31844
intro 31845
intro 31846
gen 31847
gen 31848
mp 473 31505 31849
intro 31850
* 17 22755
+ 31852 5
* 127 31853
s 31854
= 31855 1
* 17 17
* 5 31857
* 1 31858
+ 1379 1949
+ 31859 31860
+ 51 31861
s 378
* 31863 22755
= 1 31864
= 31864 1
+ 51 1949
+ 51 1379
* 31867 31868
+ 51 2745
* 31870 22789
= 31871 1
+ 31859 1949
+ 31868 31873
* 5 30626
+ 31875 2745
+ 22789 31876
= 31877 1
+ 1379 31873
+ 51 31879
+ 1758 31876
+ 51 31881
= 31882 246
+ 31875 1
+ 1758 31884
+ 1758 1
+ 31875 31886
= 31885 31887
+ 2740 8
+ 5 22793
= 31889 31890
all 31891
spec 34 1379 3837
spec 31892 31859 31893
spec 31888 1949 31894
refl 31880
law 31896
subst 31883 31879 31861 31895 31897
+ 22789 1
+ 51 31886
= 31899 31900
+ 22956 1
= 31902 31416
all 31903
spec 23 51 3837
spec 31904 1379 31905
spec 31901 31873 31906
subst 31878 31880 31862 31898 31907
* 51 31868
* 1949 31868
+ 31909 31910
* 51 22789
* 2745 22789
+ 31912 31913
= 31914 1
+ 31868 31910
+ 22789 31913
= 31917 31899
= 31913 1
+ 1949 31859
+ 2745 1
+ 1 2745
= 31921 31922
spec 15 1949 3837
spec 31923 31859 31924
* 1949 1379
+ 30919 31926
* 2745 51
* 2745 1758
+ 31928 31929
= 31930 1
+ 1949 31926
+ 2745 31929
= 31933 31921
= 31929 1
* 1 31857
* 5 31936
* 5 30625
* 17 31938
= 31939 1
* 64 31857
spec 15371 31857 15373
* 59 31857
* 69 30625
* 1 30625
= 31944 31945
refl 31943
law 31947
subst 31946 59 64 15381 31948
= 1 31944
spec 84 31857 15386
subst 31950 31943 31937 31951 31948
subst 31940 31943 31941 31949 31952
subst 31940 31941 31859 31942 31953
* 17 1379
* 5 31955
* 127 1758
* 17 31957
= 31958 70
= 31957 1
* 1379 17
spec 16317 17 16318
* 70 17
* 163 127
= 31964 1058
refl 31963
law 31966
subst 31965 70 1379 15979 31967
= 1 31964
spec 12998 17 16326
subst 31969 31963 31955 31970 31967
subst 31960 31963 31961 31968 31971
subst 31960 31961 31936 31962 31972
refl 31956
law 31974
subst 31959 31955 31936 31973 31975
spec 19503 1379 19504
subst 31935 31956 31937 31976 31977
subst 31935 31937 31859 31954 31978
refl 31932
law 31980
subst 31934 31926 31859 31979 31981
+ 1 31929
= 31930 31983
spec 53 1949 3837
refl 31927
law 31986
subst 31984 30919 1949 31985 31987
subst 31931 31932 31920 31982 31988
* 2745 246
+ 31928 16308
= 31990 31991
* 13086 8
+ 16309 16337
= 31993 31994
all 31995
spec 74 1949 3837
spec 31996 51 31997
spec 31992 1379 31998
subst 31919 31927 31920 31989 31999
subst 31919 31920 31873 31925 32000
refl 31916
law 32002
subst 31918 31910 31873 32001 32003
+ 1 31913
= 31914 32005
= 31912 1
* 51 1379
+ 27556 32008
* 51 1758
+ 27556 32010
= 32011 1
+ 51 32008
+ 51 32010
= 32014 246
spec 56 1379 3837
refl 32013
law 32017
subst 32015 32008 1379 32016 32018
+ 1 32010
= 32011 32020
refl 32009
law 32022
subst 32021 27556 51 27637 32023
subst 32012 32013 31868 32019 32024
* 51 246
+ 27556 55
= 32026 32027
spec 31385 51 31386
spec 32028 1379 32029
subst 32007 32009 31868 32025 32030
refl 31911
law 32032
subst 32006 31909 31868 32031 32033
subst 31915 31916 31874 32004 32034
* 31870 1
+ 55 16308
= 32036 32037
spec 22960 1949 22961
spec 32038 31868 32039
subst 31872 31911 31874 32035 32040
subst 31872 31874 31862 31908 32041
* 31867 432
* 31870 22755
= 32044 32036
= 22755 1
+ 1379 51
+ 1 1758
= 31886 32048
spec 15 1379 3837
spec 32049 51 32050
s 1379
= 1 22792
= 22792 1
+ 1379 0
s 32055
= 22809 208
add0 1379
law 32058
refl 32056
law 32060
subst 32057 32055 1379 32059 32061
addS 1379 0
law 32063
subst 32054 32056 32052 32062 32064
refl 32047
law 32066
subst 32053 32047 32052 32065 32067
= 22755 208
refl 432
law 32070
subst 32069 70 1379 15979 32071
subst 32046 32052 32047 32068 32072
subst 32046 32047 31868 32051 32073
refl 32043
law 32075
subst 32045 432 31868 32074 32076
* 1 22755
= 31864 32078
= 31863 1
+ 1949 51
spec 31923 51 31924
s 1949
+ 2745 51
= 1 32084
= 32084 1
+ 1949 0
s 32087
+ 2745 0
s 32089
= 32090 208
add0 1949
law 32092
refl 32088
law 32094
subst 32091 32087 1949 32093 32095
addS 1949 0
law 32097
subst 32086 32088 32083 32096 32098
refl 32081
law 32100
subst 32085 32081 32083 32099 32101
= 31863 208
refl 437
law 32104
subst 32103 69 1949 15866 32105
subst 32080 32083 32081 32102 32106
subst 32080 32081 31867 32082 32107
refl 438
law 32109
subst 32079 437 31867 32108 32110
subst 31866 32043 31869 32077 32111
subst 31866 31869 31862 32042 32112
subst 31865 438 31862 32113 32110
+ 31861 51
+ 1758 2745
+ 31875 32116
+ 32117 51
= 32118 1
+ 51 31860
+ 31859 32120
+ 31875 246
+ 51 31884
= 32122 32123
* 17 30647
+ 32125 8
+ 32125 1
+ 5 32127
= 32126 32128
all 32129
spec 34 31859 3837
spec 32130 51 32131
spec 32124 31860 32132
+ 31860 51
+ 31859 32134
+ 32116 51
+ 31875 32136
= 32137 31884
= 32136 1
+ 1379 31867
+ 1758 246
= 32141 31900
spec 31892 51 31893
spec 32142 1949 32143
+ 1379 32081
+ 1758 32084
= 32146 31886
refl 32145
law 32148
subst 32147 32081 31867 32082 32149
+ 32116 1
+ 1758 31921
= 32151 32152
+ 2740 5
+ 32154 1
= 32155 31889
all 32156
spec 23 1379 3837
spec 32157 1949 32158
spec 32153 51 32159
subst 32139 32145 32140 32150 32160
subst 32139 32140 32120 32144 32161
refl 32135
law 32163
subst 32138 32134 32120 32162 32164
+ 32117 1
+ 31875 32151
= 32166 32167
+ 32125 5
+ 32169 1
= 32170 32126
all 32171
spec 23 31859 3837
spec 32172 31860 32173
spec 32168 51 32174
subst 32119 32135 32121 32165 32175
subst 32119 32121 31862 32133 32176
s 31861
= 1 32118
+ 31861 0
s 32180
+ 32117 0
s 32182
= 32183 208
add0 31861
law 32185
refl 32181
law 32187
subst 32184 32180 31861 32186 32188
addS 31861 0
law 32190
subst 32119 32181 32178 32189 32191
refl 32115
law 32193
subst 32179 32115 32178 32192 32194
= 31855 208
= 31854 1
* 1 1949
+ 32198 5
+ 1 32199
* 17 32200
+ 15361 17
+ 5 32202
* 127 32203
= 32204 1
* 17 32199
+ 70 32206
* 127 32202
+ 163 32208
= 32209 1
+ 1379 32206
+ 1758 32208
= 32212 31886
= 32208 1
* 17 32198
+ 32215 69
* 127 15361
+ 32217 378
= 32218 1
+ 31859 69
+ 31875 378
= 32221 31884
refl 32220
law 32223
subst 32222 69 1949 15866 32224
+ 1 378
= 32218 32226
= 32217 1
* 17 1949
* 1 32229
* 5 31285
= 32231 59
= 31285 1
* 1949 17
spec 19503 17 19504
* 69 17
= 31291 1058
refl 32236
law 32238
subst 32237 69 1949 15866 32239
= 1 31291
spec 19513 17 19514
subst 32241 32236 32229 32242 32239
subst 32233 32236 32234 32240 32243
subst 32233 32234 31858 32235 32244
refl 32230
law 32246
subst 32232 32229 31858 32245 32247
* 1379 1949
spec 16317 1949 16318
* 70 1949
* 163 2745
= 32252 15364
refl 32251
law 32254
subst 32253 70 1379 15979 32255
= 1 32252
spec 12998 1949 16326
subst 32257 32251 32215 32258 32255
subst 32228 32251 32249 32256 32259
subst 32228 32249 32230 32250 32260
subst 32228 32230 31859 32248 32261
refl 32216
law 32263
subst 32227 32215 31859 32262 32264
subst 32219 32220 31873 32225 32265
+ 15361 1
* 127 32267
+ 32217 268
= 32268 32269
spec 30834 32198 30835
spec 32270 5 32271
subst 32214 32216 31873 32266 32272
refl 32211
law 32274
subst 32213 32206 31873 32273 32275
+ 1 32208
= 32209 32277
refl 32207
law 32279
subst 32278 70 1379 15979 32280
subst 32210 32211 31879 32276 32281
spec 30834 1 30835
spec 30059 32199 32283
subst 32205 32207 31879 32282 32284
subst 32205 31879 31861 31895 32285
= 31854 268
= 31853 1
+ 32199 1
+ 32202 5
= 32290 1
+ 32198 13
+ 15361 8
+ 5 32267
= 32293 32294
* 17 13086
+ 32296 8
+ 32296 1
+ 5 32298
= 32297 32299
all 32300
spec 34 32198 3837
spec 32301 1 32302
spec 32295 5 32303
+ 32198 8
+ 15361 18
= 32306 32267
refl 32305
law 32308
subst 32307 8 13 20183 32309
+ 32202 1
+ 15361 25
= 32311 32312
+ 32296 5
+ 32314 1
= 32315 32297
all 32316
spec 23 32198 3837
spec 32317 5 32318
spec 32313 1 32319
subst 32291 32305 32292 32310 32320
subst 32291 32292 32200 32304 32321
= 31853 13
= 31852 1
* 5 31868
* 17 22789
= 32326 1
+ 5 32198
spec 18370 32198 18371
* 5 1379
+ 30044 32330
* 17 1758
+ 15892 32332
= 32333 1
+ 5 32330
+ 17 32332
= 32336 25
= 32332 1
* 64 17
spec 15371 17 15373
* 59 17
* 69 127
= 32342 1058
refl 32341
law 32344
subst 32343 59 64 15381 32345
= 1 32342
spec 84 17 15386
subst 32347 32341 32330 32348 32345
subst 32338 32341 32339 32346 32349
subst 32338 32339 32198 32340 32350
refl 32335
law 32352
subst 32337 32330 32198 32351 32353
+ 1 32332
= 32333 32355
refl 32331
law 32357
subst 32356 30044 5 25070 32358
subst 32334 32335 32328 32354 32359
spec 30075 1379 30076
subst 32327 32331 32328 32360 32361
subst 32327 32328 32199 32329 32362
= 31852 70
refl 433
law 32365
subst 32364 432 31868 32074 32366
subst 32324 32325 32199 32363 32367
refl 434
law 32369
subst 32323 433 32199 32368 32370
subst 32288 32289 32200 32322 32371
refl 435
law 32373
subst 32287 434 32200 32372 32374
subst 32197 32201 31861 32286 32375
refl 436
law 32377
subst 32196 435 31861 32376 32378
subst 31856 32178 32115 32195 32379
subst 31856 32115 31862 32177 32380
subst 31856 31862 438 32114 32381
gen 32382
gen 32383
gen 32384
mp 442 31851 32385
intro 32386
* 26870 5
* 27416 1
s 32389
= 32388 32390
imp 32391 89
all 32392
imp 32393 89
imp 32394 89
all 32395
imp 32396 89
= 58 394
imp 32398 89
all 32399
spec 28274 208 3837
spec 250 1 3837
mp 250 32401 32402
spec 17904 127 17913
+ 208 5
= 32405 17
spec 451 5 3837
+ 6 17
= 32408 1
+ 51 13
+ 183 5
= 1 32411
= 32411 1
+ 25303 5
= 32414 1
+ 51 18
= 32416 246
refl 31416
law 32418
subst 32417 8 13 20183 32419
+ 25303 1
+ 51 25
= 32421 32422
spec 31904 5 31905
spec 32423 1 32424
subst 32415 31416 32410 32420 32425
= 32411 13
= 183 1
spec 18370 51 18371
= 1 25322
= 25322 1
= 25326 208
refl 21714
law 32433
subst 32432 19301 5 19303 32434
addS 5 0
law 32436
subst 32431 21714 6 32435 32437
refl 21710
law 32439
subst 32430 21710 6 32438 32440
subst 32428 21710 22956 32429 32441
refl 7
law 32443
subst 32427 6 22956 32442 32444
subst 32413 31902 32410 32426 32445
subst 32412 7 32410 32446 32444
+ 246 5
spec 31904 1 31905
spec 31903 5 32449
= 32408 42
refl 32405
law 32452
subst 32451 208 246 21735 32453
subst 32409 32448 32410 32450 32454
subst 32409 32410 7 32447 32455
subst 32409 7 17 3837 32456
mp 32406 32407 32457
intro 32458
mp 453 32404 32459
mp 9168 32460 3837
mp 2186 32403 32461
* 28407 5
s 31774
= 32463 32464
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
all 32469
imp 32470 89
* 26870 1
* 26869 26869
* 26869 32473
s 32474
= 32472 32475
imp 32476 89
all 32477
= 246 26869
imp 32479 89
all 32480
imp 32481 89
spec 376 410 3837
= 246 598
imp 32484 89
all 32485
imp 32486 89
imp 259 32487
imp 18573 32488
spec 266 183 3837
spec 32489 394 32490
mp 6116 32491 6118
mp 4502 32492 3837
mp 32482 32483 32493
* 593 720
s 32495
* 32496 5
s 31759
= 32497 32498
imp 32499 89
all 32500
imp 32501 89
imp 32502 89
all 32503
imp 32504 89
* 591 28406
* 22716 32506
+ 32507 5
* 28407 32508
= 32509 32464
imp 32510 89
all 32511
imp 32512 89
* 313 26869
* 9312 32514
+ 32515 1
spec 32503 32516 3837
* 26870 32516
* 27416 32515
s 32519
= 32518 32520
spec 32511 32515 3837
= 32509 1
* 26870 32515
+ 32524 32472
* 28407 32507
+ 32526 32463
= 32527 1
+ 32524 32475
* 28406 28406
* 28406 32530
s 32531
+ 32526 32532
= 32533 1
* 543 32515
s 32535
+ 32524 32536
* 3593 32507
s 32538
+ 32526 32539
= 32540 1
+ 26870 543
* 32542 32515
s 32543
+ 28407 3593
* 32545 32507
s 32546
* 1 32507
s 32548
= 32547 32549
= 1 27445
= 27445 1
+ 313 183
* 32553 542
s 32554
+ 591 313
* 32556 549
s 32557
= 32558 1
+ 26869 543
s 32560
= 1 32545
+ 28407 1
+ 28406 1
s 32564
= 32563 32565
spec 11 26869 3837
spec 32566 543 32567
refl 32542
law 32569
subst 32562 32542 32561 32568 32570
= 32558 208
* 32556 1
+ 601 318
= 32573 32574
+ 593 5
* 32576 1
+ 5548 59
= 32577 32578
all 32579
spec 80 313 3837
spec 32580 183 32581
spec 32575 542 32582
refl 32555
law 32584
subst 32572 32554 32560 32583 32585
subst 32559 32561 32542 32571 32586
s 12541
= 27445 32588
+ 313 17
s 32590
= 1 32556
addS 313 17
law 32593
refl 32553
law 32595
subst 32592 32553 32591 32594 32596
= 593 208
+ 591 127
= 1 32599
refl 32590
law 32601
subst 32600 32590 142 3837 32602
refl 591
law 32604
subst 32598 142 32590 32603 32605
subst 30208 32591 32553 32597 32606
refl 27416
law 32608
subst 32589 591 32553 32607 32609
subst 32552 32555 32542 32587 32610
subst 32551 27416 32542 32611 32609
refl 32544
law 32613
subst 32550 32542 27416 32612 32614
+ 32524 32535
s 32616
+ 32526 32538
s 32618
= 32619 208
= 1 32546
* 32545 1
* 28407 1
* 3593 1
+ 32623 32624
= 32622 32625
+ 32496 5
* 32627 1
* 32496 1
+ 32629 59
= 32628 32630
all 32631
spec 80 26870 3837
spec 32632 543 32633
spec 32626 32515 32634
refl 32543
law 32636
subst 32621 32543 32616 32635 32637
refl 32617
law 32639
subst 32620 32616 32543 32638 32640
addS 32524 32535
law 32642
subst 32541 32617 32544 32641 32643
subst 32541 32544 32520 32615 32644
+ 32526 208
= 32533 32646
= 1 32538
= 32538 1
* 183 9312
* 542 32514
* 32650 32651
* 549 32506
* 1 32653
= 32654 32531
* 313 22716
= 1 32656
= 32656 1
* 313 18630
* 313 17
* 591 32660
= 32661 601
refl 32659
law 32663
subst 32662 18630 542 3837 32664
+ 15361 1758
+ 1949 32666
+ 5 32667
= 1 32661
= 32661 1
+ 5 1949
* 22933 32671
* 22935 30628
= 32673 1
+ 32671 32666
+ 30628 1
+ 17 31921
= 32676 32677
spec 29952 1949 29953
spec 32678 32666 32679
* 51 32671
* 127 32671
+ 32681 32682
* 51 30628
* 142 30628
+ 32684 32685
= 32686 1
+ 32671 32682
+ 30628 32685
= 32689 32676
= 32685 1
+ 1758 15361
spec 22795 15361 22796
* 127 1949
+ 163 32694
* 142 2745
+ 161 32696
= 32697 1
+ 1758 32694
+ 2740 32696
= 32700 22793
= 32696 1
* 5 378
* 17 2217
= 32704 70
refl 32703
law 32706
subst 32705 378 2745 12889 32707
* 1758 17
spec 13092 17 13093
* 163 17
* 161 127
= 32712 1058
refl 32711
law 32714
subst 32713 163 1758 13023 32715
= 1 32712
spec 24602 17 24603
subst 32717 32711 32694 32718 32715
subst 32702 32711 32709 32716 32719
subst 32702 32709 32703 32710 32720
subst 32702 32703 15361 32708 32721
refl 32699
law 32723
subst 32701 32694 15361 32722 32724
+ 1 32696
= 32697 32726
refl 32695
law 32728
subst 32727 163 1758 13023 32729
subst 32698 32699 32692 32725 32730
* 142 25
+ 161 1428
= 32732 32733
* 394 8
+ 2092 1283
= 32735 32736
all 32737
spec 74 127 3837
spec 32738 5 32739
spec 32734 1949 32740
subst 32691 32695 32692 32731 32741
subst 32691 32692 32666 32693 32742
refl 32688
law 32744
subst 32690 32682 32666 32743 32745
+ 1 32685
= 32686 32747
= 32684 1
* 51 1949
+ 749 32750
+ 21684 31361
= 32752 1
+ 5 32750
+ 17 31361
= 32755 25
spec 56 1949 3837
refl 32754
law 32758
subst 32756 32750 1949 32757 32759
+ 1 31361
= 32752 32761
refl 32751
law 32763
subst 32762 749 5 22033 32764
subst 32753 32754 32671 32760 32765
spec 31381 1949 31387
subst 32749 32751 32671 32766 32767
refl 32683
law 32769
subst 32748 32681 32671 32768 32770
subst 32687 32688 32675 32746 32771
spec 22955 32671 22962
subst 32674 32683 32675 32772 32773
subst 32674 32675 32668 32680 32774
* 22933 18630
* 22935 32660
= 32777 22953
= 32660 1
* 25303 5
* 22933 17
= 32781 1
+ 749 69
+ 21684 378
= 32784 1
+ 5 69
+ 17 378
= 32787 25
refl 32786
law 32789
subst 32788 69 1949 15866 32790
= 32784 32226
refl 32783
law 32793
subst 32792 749 5 22033 32794
subst 32785 32786 32671 32791 32795
= 31460 31463
spec 22960 17 22961
spec 32797 5 32798
subst 32782 32783 32671 32796 32799
= 32660 1379
refl 18630
law 32802
subst 32801 183 25303 25337 32803
subst 32779 32780 32671 32800 32804
refl 32776
law 32806
subst 32778 18630 32671 32805 32807
* 1 32660
= 32661 32809
subst 32810 313 22933 22985 32664
subst 32670 32776 32672 32808 32811
subst 32670 32672 32668 32775 32812
subst 32669 32659 32668 32813 32664
* 25303 22930
+ 17 2740
* 22933 32816
= 32817 1
+ 1949 15361
+ 22930 32819
+ 2745 32296
+ 32816 32821
= 32822 1
+ 1758 32819
+ 5 32824
+ 2740 32821
+ 17 32826
= 32827 25
= 32826 1
+ 1949 32692
+ 2740 32296
+ 2745 32831
= 32832 31921
refl 32830
law 32834
subst 32833 32692 32666 32693 32835
+ 2740 31921
+ 2745 22793
= 32837 32838
+ 884 8
+ 884 1
+ 5 32841
= 32840 32842
all 32843
spec 34 1758 3837
spec 32844 1949 32845
spec 32839 15361 32846
subst 32829 32830 32667 32836 32847
refl 32825
law 32849
subst 32828 32824 32667 32848 32850
+ 32816 1
+ 17 22793
= 32852 32853
spec 29952 1758 29953
spec 32854 32819 32855
subst 32823 32825 32668 32851 32856
* 51 22930
* 17 22930
+ 32858 32859
* 51 32816
* 127 32816
+ 32861 32862
= 32863 1
+ 22930 32859
+ 32816 32862
= 32866 32852
= 32862 1
+ 69 32332
* 127 2740
+ 378 32870
= 32871 1
+ 1949 32332
+ 2745 32870
= 32874 31921
= 32870 1
* 1949 127
spec 19503 127 19504
* 378 142
= 32879 12886
refl 32342
law 32881
subst 32880 69 1949 15866 32882
= 1 32879
spec 19513 127 19514
subst 32884 32342 32332 32885 32882
subst 32876 32342 32877 32883 32886
subst 32876 32877 15361 32878 32887
refl 32873
law 32889
subst 32875 32332 15361 32888 32890
+ 1 32870
= 32871 32892
refl 32869
law 32894
subst 32893 69 1949 15866 32895
subst 32872 32873 32819 32891 32896
* 127 25
+ 378 268
= 32898 32899
spec 30834 5 30835
spec 32900 1758 32901
subst 32868 32869 32819 32897 32902
refl 32865
law 32904
subst 32867 32859 32819 32903 32905
+ 1 32862
= 32863 32907
= 32861 1
+ 749 32010
* 51 2740
+ 21684 32911
= 32912 1
+ 5 32010
+ 17 32911
= 32915 25
spec 56 1758 3837
refl 32914
law 32918
subst 32916 32010 1758 32917 32919
+ 1 32911
= 32912 32921
refl 32910
law 32923
subst 32922 749 5 22033 32924
subst 32913 32914 22930 32920 32925
spec 31381 1758 31387
subst 32909 32910 22930 32926 32927
refl 32860
law 32929
subst 32908 32858 22930 32928 32930
subst 32864 32865 32820 32906 32931
spec 32797 22930 32798
subst 32818 32860 32820 32932 32933
subst 32818 32820 32668 32857 32934
* 25303 9312
* 22933 22716
= 32937 31460
refl 32936
law 32939
subst 32938 9312 22930 22989 32940
* 1 22716
= 32656 32942
refl 32650
law 32944
subst 32943 183 25303 25337 32945
subst 32658 32936 32815 32941 32946
subst 32658 32815 32668 32935 32947
subst 32658 32668 32659 32814 32948
subst 32658 32659 26869 32665 32949
subst 32657 32650 26869 32950 32945
* 28406 1
= 32952 32531
= 1 32653
= 32653 1
* 542 313
* 32956 26869
* 549 591
* 32958 28406
* 1 28406
= 32959 32960
spec 12542 313 12543
refl 32957
law 32963
subst 32961 32956 26869 32962 32964
= 1 32959
* 32958 1
* 549 601
= 32967 32968
spec 13415 313 13416
spec 32969 26869 32970
subst 32966 32957 32651 32971 32964
subst 32955 32957 32473 32965 32972
refl 32651
law 32974
subst 32954 32651 32473 32973 32975
refl 32474
law 32977
subst 32953 32473 32651 32976 32978
subst 32655 26869 32650 32951 32979
* 22716 1
* 3593 32981
* 32656 2861
= 32982 32983
* 5454 59
* 598 2597
= 32985 32986
all 32987
* 25859 59
* 1031 70
= 32989 32990
all 32991
all 32992
spec 384 183 3837
spec 32993 542 32994
spec 32988 9312 32995
spec 32984 32514 32996
subst 32649 32652 32474 32980 32997
refl 32535
law 32999
subst 32648 32535 32474 32998 33000
refl 32529
law 33002
subst 32647 32474 32535 33001 33003
subst 32534 32537 32520 32645 33004
+ 32526 1
= 32527 33006
refl 32525
law 33008
subst 33007 32472 32475 3837 33009
subst 32528 32529 32520 33005 33010
+ 32507 1
* 28407 33012
+ 32526 32623
= 33013 33014
* 32496 8
+ 32497 32629
= 33016 33017
all 33018
spec 74 26870 3837
spec 33019 32515 33020
spec 33015 1 33021
subst 32523 32525 32520 33011 33022
mp 32521 32522 33023
intro 33024
mp 32513 32517 33025
intro 33026
mp 32505 3837 33027
intro 33028
gen 33029
mp 32478 32494 33030
intro 33031
dne 33032
mp 32471 3837 33033
intro 33034
gen 33035
mp 32400 32462 33036
intro 33037
dne 33038
mp 32397 3837 33039
intro 33040
gen 33041
mp 408 3837 33042
intro 33043
dne 33044
intro 33045
intro 33046
intro 33047
intro 33048
gen 33049
gen 33050
gen 33051
gen 33052
mp 431 32387 33053
intro 33054
* 2217 69
= 33056 1
* 127 83
* 127 69
* 142 33059
= 33060 1
* 127 15370
* 161 163
= 1 33063
spec 24602 70 24603
refl 380
law 33066
subst 33064 380 33062 33065 33067
= 33060 1428
= 33059 1
* 17 163
= 1 33071
= 33071 1
= 33071 70
refl 15370
law 33075
subst 33074 70 1379 15979 33076
subst 33073 32330 32198 32351 33077
subst 33072 15370 32198 33078 33076
* 17 64
= 32694 1
= 32703 59
refl 2957
law 33083
subst 33082 69 1949 15866 33084
* 1379 5
spec 16317 5 16318
* 70 5
= 32711 1379
refl 33088
law 33090
subst 33089 70 1379 15979 33091
= 1 32711
spec 12998 5 16326
subst 33093 33088 33080 33094 33091
subst 33081 33088 33086 33092 33095
subst 33081 33086 2957 33087 33096
subst 33081 2957 32198 33085 33097
= 33059 268
refl 83
law 33100
subst 33099 59 64 15381 33101
subst 33070 33080 32198 33098 33102
subst 33070 32198 15370 33079 33103
refl 33058
law 33105
subst 33069 83 15370 33104 33106
subst 33061 33062 380 33068 33107
spec 31299 59 31300
subst 33057 33058 380 33108 33109
gen 33110
gen 33111
gen 33112
gen 33113
mp 385 33055 33114
intro 33115
* 17 31857
s 33117
= 18633 33118
imp 33119 89
all 33120
imp 33121 89
s 59
* 6 33123
= 33124 371
spec 33120 33123 3837
s 64
* 208 33127
* 1 1
* 1 33129
s 33130
= 33128 33131
* 6 5
s 33133
* 20944 33134
= 33135 1
+ 33129 33130
+ 33129 33137
+ 33129 33138
+ 1 33139
+ 1 33140
+ 1 33141
+ 51 33142
+ 51 33143
* 208 208
* 208 33145
s 33146
* 6 6
* 6 33148
s 33149
= 1 33150
= 33150 1
+ 33143 51
+ 369 370
+ 369 33154
+ 369 33155
+ 5 33156
+ 5 33157
+ 5 33158
+ 51 33159
+ 33160 51
= 33161 1
+ 33142 51
+ 51 33163
+ 33159 51
+ 51 33165
= 33166 246
= 33165 1
+ 51 33141
+ 1 33169
spec 31417 33141 31419
+ 33141 51
+ 1 33172
+ 33158 51
+ 5 33174
= 33175 8
= 33174 1
+ 51 33140
+ 1 33178
spec 31417 33140 31419
+ 33140 51
+ 1 33181
+ 33157 51
+ 5 33183
= 33184 8
= 33183 1
+ 51 33139
+ 1 33187
spec 31417 33139 31419
+ 33139 51
+ 1 33190
+ 33156 51
+ 5 33192
= 33193 8
= 33192 1
+ 51 33138
+ 33129 33196
+ 369 246
+ 369 1
+ 51 33199
= 33198 33200
+ 31857 8
+ 31857 1
+ 5 33203
= 33202 33204
all 33205
spec 34 33129 3837
spec 33206 51 33207
spec 33201 33138 33208
+ 33138 51
+ 33129 33210
+ 33155 51
+ 369 33212
= 33213 33199
= 33212 1
+ 51 33137
+ 33129 33216
spec 33201 33137 33208
+ 33137 51
+ 33129 33219
+ 33154 51
+ 369 33221
= 33222 33199
= 33221 1
+ 51 33130
+ 33129 33225
spec 33201 33130 33208
+ 33130 51
+ 33129 33228
+ 370 51
+ 369 33230
= 33231 33199
+ 370 1
+ 1 370
= 33233 33234
spec 15 33130 3837
spec 33235 51 33236
refl 33229
law 33238
subst 33232 33228 33225 33237 33239
+ 33154 1
+ 369 33233
= 33241 33242
+ 31857 5
+ 33244 1
= 33245 33202
all 33246
spec 23 33129 3837
spec 33247 33130 33248
spec 33243 51 33249
subst 33224 33229 33226 33240 33250
subst 33224 33226 33216 33227 33251
refl 33220
law 33253
subst 33223 33219 33216 33252 33254
+ 33155 1
+ 369 33241
= 33256 33257
spec 33247 33137 33248
spec 33258 51 33259
subst 33215 33220 33217 33255 33260
subst 33215 33217 33196 33218 33261
refl 33211
law 33263
subst 33214 33210 33196 33262 33264
+ 33156 1
+ 369 33256
= 33266 33267
spec 33247 33138 33248
spec 33268 51 33269
subst 33195 33211 33197 33265 33270
subst 33195 33197 33187 33209 33271
refl 33191
law 33273
subst 33194 33190 33187 33272 33274
+ 33157 1
+ 5 33266
= 33276 33277
spec 22 33139 29994
spec 33278 51 33279
subst 33186 33191 33188 33275 33280
subst 33186 33188 33178 33189 33281
refl 33182
law 33283
subst 33185 33181 33178 33282 33284
+ 33158 1
+ 5 33276
= 33286 33287
spec 22 33140 29994
spec 33288 51 33289
subst 33177 33182 33179 33285 33290
subst 33177 33179 33169 33180 33291
refl 33173
law 33293
subst 33176 33172 33169 33292 33294
+ 33159 1
+ 5 33286
= 33296 33297
spec 22 33141 29994
spec 33298 51 33299
subst 33168 33173 33170 33295 33300
subst 33168 33170 33143 33171 33301
refl 33164
law 33303
subst 33167 33163 33143 33302 33304
+ 33160 1
+ 51 33296
= 33306 33307
spec 31904 33142 31905
spec 33308 51 33309
subst 33162 33164 33144 33305 33310
s 33143
= 1 33161
+ 33143 0
s 33314
+ 33160 0
s 33316
= 33317 208
add0 33143
law 33319
refl 33315
law 33321
subst 33318 33314 33143 33320 33322
addS 33143 0
law 33324
subst 33162 33315 33312 33323 33325
refl 33153
law 33327
subst 33313 33153 33312 33326 33328
= 33150 208
= 33149 1
+ 1 33129
+ 1 33332
+ 51 33333
* 246 33334
+ 5 369
+ 5 33336
+ 51 33337
* 22956 33338
= 33339 1
+ 1 33138
+ 33334 33341
+ 5 33155
+ 33338 33343
= 33344 1
+ 33333 33341
+ 51 33346
+ 33337 33343
+ 51 33348
= 33349 246
= 33348 1
+ 33332 33341
+ 1 33352
+ 33336 33343
+ 5 33354
= 33355 8
= 33354 1
+ 33129 33341
+ 1 33358
+ 369 33343
+ 5 33360
= 33361 8
+ 369 8
+ 5 33199
= 33363 33364
spec 33206 1 33207
spec 33365 33138 33366
refl 33359
law 33368
subst 33362 33358 33140 33367 33369
+ 33336 1
= 33371 33364
spec 22 33129 29994
spec 33372 33341 33373
subst 33357 33359 33141 33370 33374
refl 33353
law 33376
subst 33356 33352 33141 33375 33377
+ 33337 1
+ 5 33371
= 33379 33380
spec 22 33332 29994
spec 33381 33341 33382
subst 33351 33353 33142 33378 33383
refl 33347
law 33385
subst 33350 33346 33142 33384 33386
+ 33338 1
+ 51 33379
= 33388 33389
spec 31904 33333 31905
spec 33390 33341 33391
subst 33345 33347 33143 33387 33392
* 51 33334
* 1 33334
+ 33394 33395
* 51 33338
* 5 33338
+ 33397 33398
= 33399 1
+ 33334 33395
+ 33338 33398
= 33402 33388
= 33398 1
* 1 33333
+ 52 33405
* 5 33337
+ 30044 33407
= 33408 1
+ 1 33405
+ 5 33407
= 33411 8
= 33407 1
* 1 33332
+ 33129 33414
* 5 33336
+ 369 33416
= 33417 33199
* 5 8
+ 369 59
= 33419 33420
spec 73 1 30096
spec 33421 33129 33422
refl 33415
law 33424
subst 33418 33414 33137 33423 33425
spec 33421 33332 33422
subst 33413 33415 33138 33426 33427
refl 33410
law 33429
subst 33412 33405 33138 33428 33430
+ 1 33407
= 33408 33432
refl 33406
law 33434
subst 33433 52 1 30104 33435
subst 33409 33410 33341 33431 33436
spec 30111 33333 30112
subst 33404 33406 33341 33437 33438
refl 33401
law 33440
subst 33403 33395 33341 33439 33441
+ 1 33398
= 33399 33443
= 33397 1
* 51 33333
+ 27556 33446
* 51 33337
+ 27556 33448
= 33449 1
+ 51 33446
+ 51 33448
= 33452 246
= 33448 1
* 51 33332
+ 55 33455
* 51 33336
+ 749 33457
= 33458 1
+ 1 33455
+ 5 33457
= 33461 8
= 33457 1
* 51 33129
+ 55 33464
* 51 369
+ 749 33466
= 33467 1
+ 1 33464
+ 5 33466
= 33470 8
spec 56 33129 3837
refl 33469
law 33473
subst 33471 33464 33129 33472 33474
+ 1 33466
= 33467 33476
refl 33465
law 33478
subst 33477 55 1 21728 33479
subst 33468 33469 33332 33475 33480
spec 31385 1 31386
spec 31384 33129 33482
subst 33463 33465 33332 33481 33483
refl 33460
law 33485
subst 33462 33455 33332 33484 33486
+ 1 33457
= 33458 33488
refl 33456
law 33490
subst 33489 55 1 21728 33491
subst 33459 33460 33333 33487 33492
spec 31384 33332 33482
subst 33454 33456 33333 33493 33494
refl 33451
law 33496
subst 33453 33446 33333 33495 33497
+ 1 33448
= 33449 33499
refl 33447
law 33501
subst 33500 27556 51 27637 33502
subst 33450 33451 33334 33498 33503
spec 32028 33333 32029
subst 33445 33447 33334 33504 33505
refl 33396
law 33507
subst 33444 33394 33334 33506 33508
subst 33400 33401 33342 33442 33509
spec 22960 1 22961
spec 22959 33334 33511
subst 33340 33396 33342 33510 33512
subst 33340 33342 33143 33393 33513
* 246 33145
* 22956 33148
= 33516 22957
= 33148 1
* 246 246
* 22956 22956
= 33520 1
+ 246 33332
spec 31903 33332 32449
* 1 246
+ 32026 33524
* 51 22956
* 5 22956
+ 33526 33527
= 33528 1
+ 246 33524
+ 22956 33527
= 33531 31902
= 33527 1
+ 52 33129
+ 30044 369
+ 1 369
= 33535 33536
refl 33534
law 33538
subst 33537 52 1 30104 33539
spec 30111 1 30112
subst 33533 33534 33332 33540 33541
refl 33530
law 33543
subst 33532 33524 33332 33542 33544
+ 1 33527
= 33528 33546
= 33526 1
+ 27556 749
= 33549 1
+ 51 55
+ 51 749
= 33552 246
refl 33551
law 33554
subst 33553 55 1 21728 33555
+ 1 749
= 33549 33557
refl 32027
law 33559
subst 33558 27556 51 27637 33560
subst 33550 33551 246 33556 33561
spec 32028 1 32029
subst 33548 32027 246 33562 33563
refl 33525
law 33565
subst 33547 32026 246 33564 33566
subst 33529 33530 33522 33545 33567
spec 22959 246 33511
subst 33521 33525 33522 33568 33569
subst 33521 33522 33334 33523 33570
* 246 208
* 22956 6
= 33573 22957
refl 33572
law 33575
subst 33574 208 246 21735 33576
* 1 6
= 33148 33578
refl 33145
law 33580
subst 33579 208 246 21735 33581
subst 33518 33572 33519 33577 33582
subst 33518 33519 33334 33571 33583
refl 33515
law 33585
subst 33517 33145 33334 33584 33586
* 1 33148
= 33149 33588
refl 33146
law 33590
subst 33589 208 246 21735 33591
subst 33331 33515 33335 33587 33592
subst 33331 33335 33143 33514 33593
refl 33147
law 33595
subst 33330 33146 33143 33594 33596
subst 33152 33312 33153 33329 33597
subst 33152 33153 33144 33311 33598
subst 33151 33147 33144 33599 33596
+ 51 246
+ 51 33332
* 33601 33602
+ 51 22956
+ 51 33336
* 33604 33605
= 33606 1
+ 1 33341
+ 51 33608
+ 33602 33609
+ 5 33343
+ 51 33611
+ 33605 33612
= 33613 1
+ 33332 33609
+ 51 33615
+ 33336 33612
+ 51 33617
= 33618 246
= 33617 1
+ 33129 33609
+ 1 33621
+ 369 33612
+ 5 33623
= 33624 8
= 33623 1
+ 33129 33608
+ 51 33627
+ 369 33611
+ 51 33629
= 33630 246
= 33629 1
spec 33365 33341 33366
subst 33632 33359 33141 33370 33633
refl 33628
law 33635
subst 33631 33627 33141 33634 33636
spec 33201 33608 33208
subst 33626 33628 33169 33637 33638
refl 33622
law 33640
subst 33625 33621 33169 33639 33641
spec 33372 33609 33373
subst 33620 33622 33170 33642 33643
subst 33620 33170 33143 33171 33644
refl 33616
law 33646
subst 33619 33615 33143 33645 33647
+ 33605 1
+ 51 33371
= 33649 33650
spec 31904 33332 31905
spec 33651 33609 33652
subst 33614 33616 33144 33648 33653
* 51 33602
* 246 33602
+ 33655 33656
* 51 33605
* 22956 33605
+ 33658 33659
= 33660 1
+ 33602 33656
+ 33605 33659
= 33663 33649
= 33659 1
+ 1 33137
+ 33602 33666
+ 5 33154
+ 33605 33668
= 33669 1
+ 33332 33666
+ 51 33671
+ 33336 33668
+ 51 33673
= 33674 246
= 33673 1
+ 33129 33666
+ 1 33677
+ 369 33668
+ 5 33679
= 33680 8
spec 33365 33137 33366
refl 33678
law 33683
subst 33681 33677 33341 33682 33684
spec 33372 33666 33373
subst 33676 33678 33608 33685 33686
refl 33672
law 33688
subst 33675 33671 33608 33687 33689
spec 33651 33666 33652
subst 33670 33672 33609 33690 33691
* 1 33602
+ 33655 33693
* 5 33605
+ 33658 33695
= 33696 1
+ 33602 33693
+ 33605 33695
= 33699 33649
= 33695 1
+ 52 33414
+ 30044 33416
= 33703 1
+ 1 33414
+ 5 33416
= 33706 8
refl 33705
law 33708
subst 33707 33414 33137 33423 33709
+ 1 33416
= 33703 33711
refl 33702
law 33713
subst 33712 52 1 30104 33714
subst 33704 33705 33666 33710 33715
spec 30111 33332 30112
subst 33701 33702 33666 33716 33717
refl 33698
law 33719
subst 33700 33693 33666 33718 33720
+ 1 33695
= 33696 33722
= 33658 1
+ 27556 33455
+ 27556 33457
= 33726 1
+ 51 33455
+ 51 33457
= 33729 246
refl 33728
law 33731
subst 33730 33455 33332 33484 33732
= 33726 33488
refl 33725
law 33735
subst 33734 27556 51 27637 33736
subst 33727 33728 33602 33733 33737
spec 32028 33332 32029
subst 33724 33725 33602 33738 33739
refl 33694
law 33741
subst 33723 33655 33602 33740 33742
subst 33697 33698 33667 33721 33743
spec 22959 33602 33511
subst 33665 33694 33667 33744 33745
subst 33665 33667 33609 33692 33746
refl 33662
law 33748
subst 33664 33656 33609 33747 33749
+ 1 33659
= 33660 33751
refl 33657
law 33753
subst 33752 33655 33602 33740 33754
subst 33661 33662 33610 33750 33755
* 33604 1
+ 55 22957
= 33757 33758
spec 22960 246 22961
spec 33759 33602 33760
subst 33607 33657 33610 33756 33761
subst 33607 33610 33144 33654 33762
* 208 1
s 33764
* 33601 33765
* 33604 33134
= 33767 33757
= 33134 1
+ 33332 51
+ 33336 51
= 33771 1
+ 51 33129
+ 1 33773
spec 31417 33129 31419
+ 33129 51
+ 1 33776
+ 369 51
+ 5 33778
= 33779 8
= 33199 33536
spec 15 33129 3837
spec 33781 51 33782
refl 33777
law 33784
subst 33780 33776 33773 33783 33785
spec 33372 51 33373
subst 33772 33777 33774 33786 33787
subst 33772 33774 33602 33775 33788
s 33332
= 1 33771
+ 33332 0
s 33792
+ 33336 0
s 33794
= 33795 208
add0 33332
law 33797
refl 33793
law 33799
subst 33796 33792 33332 33798 33800
addS 33332 0
law 33802
subst 33772 33793 33790 33801 33803
refl 33770
law 33805
subst 33791 33770 33790 33804 33806
= 33134 208
= 33133 1
* 246 1
* 22956 5
= 33811 1
+ 55 33129
+ 749 369
= 33814 33536
refl 33813
law 33816
subst 33815 55 1 21728 33817
spec 22959 1 33511
subst 33812 33813 33332 33818 33819
= 33133 64
refl 33764
law 33822
subst 33821 208 246 21735 33823
subst 33809 33810 33332 33820 33824
refl 33765
law 33826
subst 33808 33764 33332 33825 33827
subst 33769 33790 33770 33807 33828
subst 33769 33770 33602 33789 33829
refl 33766
law 33831
subst 33768 33765 33602 33830 33832
* 1 33134
= 33135 33834
s 208
= 20944 1
+ 246 51
+ 22956 51
= 33839 1
+ 51 21707
+ 51 21710
= 33842 246
refl 33841
law 33844
subst 33843 21707 246 21709 33845
spec 31903 51 32449
subst 33840 33841 33601 33846 33847
s 246
= 1 33839
+ 246 0
s 33851
+ 22956 0
s 33853
= 33854 208
add0 246
law 33856
refl 33852
law 33858
subst 33855 33851 246 33857 33859
addS 246 0
law 33861
subst 33840 33852 33849 33860 33862
refl 33838
law 33864
subst 33850 33838 33849 33863 33865
= 20944 208
refl 33836
law 33868
subst 33867 208 246 21735 33869
subst 33837 33849 33838 33866 33870
subst 33837 33838 33601 33848 33871
* 33836 33765
refl 33873
law 33874
subst 33835 33836 33601 33872 33875
subst 33136 33766 33603 33833 33876
subst 33136 33603 33144 33763 33877
subst 33136 33144 33147 33600 33878
subst 33132 208 5 20655 33879
mp 33125 33126 33880
intro 33881
mp 33122 3837 33882
intro 33883
gen 33884
mp 211 20648 33885
intro 33886
dne 33887
intro 33888
gen 33889
mp 377 33116 33890
intro 33891
mp 207 20772 18888
intro 33893
gen 33894
mp 368 33892 33895
intro 33896
imp 346 89
all 33898
= 28758 17
imp 33900 89
all 33901
imp 33902 89
imp 33903 89
imp 646 33904
imp 33905 89
imp 33906 89
all 33907
imp 33908 89
* 208 5
spec 330 33910 3837
spec 33909 17 33911
imp 654 89
all 33913
imp 33914 89
spec 33913 1 3837
imp 28765 654
* 411 1
+ 33918 5
= 33919 542
imp 33920 89
all 33921
imp 33922 89
imp 33923 89
imp 26607 33924
imp 33925 89
imp 33926 26616
all 33927
= 339 549
imp 33929 89
all 33930
imp 33931 89
imp 33932 89
imp 337 33933
imp 33934 89
= 549 348
imp 33936 89
all 33937
imp 33938 89
imp 33939 89
imp 337 33940
imp 33941 89
imp 33935 33942
all 33943
all 33944
spec 359 127 3837
spec 33945 17 33946
spec 33928 5 33947
spec 33917 1 33948
mp 346 33949 3837
mp 355 33916 33950
intro 33951
mp 33915 3837 33952
intro 33953
gen 33954
mp 33899 33912 33955
intro 33956
dne 33957
gen 33958
gen 33959
gen 33960
mp 366 33897 33961
intro 33962
mp 345 3837 28888
intro 33964
dne 33965
mp 337 3837 33966
mp 343 3837 3837
intro 33968
intro 33969
mp 345 3837 33970
intro 33971
dne 33972
spec 494 1 3837
= 1 28901
subst 33975 339 142 3837 28909
subst 16891 339 348 28910 33976
mp 349 33974 33977
intro 33978
mp 496 3837 33979
intro 33980
gen 33981
mp 342 33973 33982
intro 33983
dne 33984
mp 352 33967 33985
intro 33986
intro 33987
gen 33988
gen 33989
gen 33990
gen 33991
mp 360 33963 33992
intro 33993
= 319 183
imp 33995 89
all 33996
imp 33997 89
imp 33998 89
imp 317 33999
imp 34000 89
imp 34001 89
all 34002
imp 34003 89
imp 329 34004
all 34005
= 20660 0
imp 34007 89
all 34008
imp 34009 89
imp 34010 89
imp 20659 34011
imp 34012 89
imp 34013 89
all 34014
imp 34015 89
ind 329
+ 58 0
= 34018 0
imp 34019 89
all 34020
imp 34021 89
imp 34022 89
imp 250 34023
imp 34024 89
spec 34014 0 3837
mp 250 3837 32402
* 208 0
+ 34028 0
= 34029 0
spec 34020 0 3837
* 6 0
+ 34032 0
= 34033 1
mul0 208
law 34035
add0 34028
law 34037
subst 34034 34028 0 34036 34038
mp 34030 34031 34039
intro 34040
mp 34022 34027 34041
intro 34042
mp 34025 34026 34043
intro 34044
mp 34016 34017 34045
+ 601 5
= 34047 313
imp 34048 89
all 34049
imp 34050 89
imp 34051 89
imp 17896 34052
imp 34053 89
imp 34054 89
all 34055
imp 34056 89
mp 323 3837 3837
intro 34058
intro 34059
mp 325 3837 34060
intro 34061
dne 34062
+ 5548 5
= 34064 591
imp 34065 89
all 34066
imp 34067 89
imp 34068 89
imp 20686 34069
imp 34070 89
imp 34071 89
all 34072
imp 34073 89
= 6 313
imp 34075 89
= 26814 591
imp 34077 89
all 34078
imp 34079 89
+ 601 183
= 34081 313
imp 34082 89
all 34083
imp 34084 89
imp 34085 89
imp 34080 34086
imp 34087 89
spec 34072 6 3837
imp 32428 89
= 1908 5
imp 34091 89
all 34092
imp 34093 89
imp 34090 34094
imp 17908 34095
spec 225 6 3837
spec 34096 313 34097
mp 28181 34098 3837
mp 34076 34099 3837
mp 34080 3837 34100
+ 318 6
= 34102 183
spec 34083 1 3837
+ 598 183
= 34105 1
s 319
s 28931
= 34108 208
refl 34107
law 34110
subst 34109 319 17 3837 34111
addS 318 5
law 34113
subst 34106 34107 183 34112 34114
mp 34103 34104 34115
intro 34116
mp 34085 34101 34117
intro 34118
mp 34088 34089 34119
intro 34120
mp 34074 3837 34121
intro 34122
+ 601 0
= 34124 313
imp 34125 89
all 34126
imp 34127 89
imp 34128 89
imp 18573 34129
imp 34130 89
spec 34072 0 3837
spec 250 127 3837
mp 18573 3837 34133
* 313 208
+ 34135 0
= 34136 183
spec 34126 208 3837
+ 29344 0
= 34139 1
+ 318 313
= 29190 1
+ 64 1
+ 64 183
= 34143 34144
= 1 591
= 1 183
refl 6
law 34148
subst 34147 6 313 3837 34149
refl 313
law 34151
subst 34146 313 6 34150 34152
+ 58 6
refl 34154
law 34155
subst 34145 6 313 34153 34156
subst 34142 34102 183 34115 34157
mulS 313 1
law 34159
add0 34135
law 34161
subst 34140 34135 34141 34160 34162
subst 34140 34141 183 34158 34163
mp 34137 34138 34164
intro 34165
mp 34128 34134 34166
intro 34167
mp 34131 34132 34168
intro 34169
mp 34074 3837 34170
intro 34171
mp 34076 34123 34172
intro 34173
dne 34174
mp 34074 3837 34175
intro 34176
gen 34177
mp 322 34063 34178
intro 34179
dne 34180
intro 34181
mp 325 3837 29082
intro 34183
dne 34184
mp 317 34182 34185
mp 34057 3837 34186
intro 34187
gen 34188
mp 328 3837 34189
intro 34190
dne 34191
intro 34192
gen 34193
mp 34006 34046 34194
gen 34195
mp 331 33994 34196
intro 34197
imp 1906 298
imp 259 34199
all 34200
imp 34201 302
imp 34202 89
imp 34203 89
imp 259 34204
imp 34205 89
imp 34206 89
all 34207
imp 34208 89
imp 310 34209
all 34210
imp 1948 298
imp 259 34212
all 34213
imp 34214 215
imp 34215 89
imp 34216 89
imp 259 34217
imp 34218 89
imp 34219 89
all 34220
imp 34221 89
ind 310
= 59 183
imp 34224 89
all 34225
imp 34226 89
imp 1948 34227
imp 259 34228
all 34229
imp 117 89
imp 34230 34231
imp 34232 89
imp 34233 89
imp 250 34234
imp 34235 89
spec 34220 208 3837
spec 4454 0 10008
mp 259 34238 3837
mp 1948 34239 3837
mp 1945 5386 34240
intro 34241
dne 34242
intro 34243
intro 34244
gen 34245
mp 34230 3837 34246
mp 117 34247 28740
intro 34248
mp 34233 34027 34249
intro 34250
mp 34236 34237 34251
intro 34252
mp 34222 34223 34253
imp 21078 298
imp 259 34255
all 34256
imp 34257 20827
imp 34258 89
imp 34259 89
imp 259 34260
imp 34261 89
imp 34262 89
all 34263
imp 34264 89
* 5 183
= 246 34266
imp 34267 89
all 34268
imp 34269 89
* 17 313
= 59 34271
imp 34272 89
all 34273
imp 34274 89
imp 1906 34275
imp 259 34276
all 34277
= 128 34266
imp 34279 89
all 34280
imp 34281 89
imp 34282 89
imp 34278 34283
imp 34284 89
imp 34285 89
imp 34270 34286
imp 34287 89
spec 34263 33578 3837
spec 265 6 21893
mp 259 34290 3837
mp 1902 34291 21112
mp 34270 3837 34292
imp 34147 89
spec 15877 183 15879
imp 393 446
imp 259 34296
spec 34297 1 3837
mp 259 34298 3837
spec 281 17 17897
spec 224 183 29435
mp 1906 34301 3837
mp 34294 34302 3837
mp 317 34300 34303
mp 294 34299 34304
mp 298 34295 34305
mp 34275 3837 34306
intro 34307
= 64 34266
spec 34273 5 3837
= 1379 34271
subst 3823 1 183 3837 5903
* 1 313
= 318 34313
spec 66 183 3837
spec 34314 5 34315
subst 34311 183 1 34312 34316
mp 34309 34310 34317
intro 34318
mp 34275 3837 34319
intro 34320
mp 34294 34308 34321
intro 34322
dne 34323
intro 34324
intro 34325
gen 34326
mp 34278 3837 34327
= 8 34266
imp 34329 89
all 34330
imp 34331 89
spec 5497 1 5498
spec 8150 33578 34333
mp 136 34334 3837
spec 289 1 3837
spec 288 6 34336
mp 1902 34337 21112
mp 34332 34335 34338
mp 34282 34328 34339
intro 34340
mp 34285 34293 34341
intro 34342
mp 34288 34289 34343
intro 34344
intro 34345
mp 136 3837 3837
intro 34347
intro 34348
mp 303 3837 34349
intro 34350
dne 34351
mp 136 34346 34352
intro 34353
mp 301 3837 3837
intro 34355
intro 34356
mp 303 3837 34357
intro 34358
dne 34359
mp 301 34354 34360
intro 34361
mp 304 3837 3837
intro 34363
intro 34364
mp 306 3837 34365
intro 34366
dne 34367
mp 304 34362 34368
intro 34369
mp 306 3837 28147
intro 34371
dne 34372
mp 259 34370 34373
intro 34374
mp 307 34375 3837
mp 34265 3837 34376
intro 34377
gen 34378
mp 309 3837 34379
intro 34380
dne 34381
intro 34382
gen 34383
mp 34211 34254 34384
gen 34385
mp 312 34198 34386
intro 34387
+ 15892 1
= 34389 69
imp 34390 89
all 34391
imp 34392 89
= 25 15892
imp 34394 89
all 34395
imp 34396 89
= 128 30822
imp 34398 89
all 34399
imp 34400 89
+ 30822 1
= 34402 5
imp 34403 89
all 34404
imp 34405 89
imp 34406 136
imp 34401 34407
spec 8151 30044 8152
spec 34408 59 34409
= 5 30044
spec 29438 30044 29439
= 1 15892
refl 30044
law 34414
subst 34413 30044 5 25070 34415
mp 34411 34412 34416
mp 34397 34410 34417
= 34402 163
imp 34419 89
all 34420
imp 34421 89
imp 259 34422
imp 4476 34423
= 162 2124
imp 34425 89
all 34426
imp 34427 89
imp 123 34428
imp 4528 34429
all 34430
= 13820 163
imp 34432 89
all 34433
imp 34434 89
imp 123 34435
imp 17575 34436
all 34437
all 34438
spec 172 5 3837
spec 34439 5 34440
spec 34431 51 34441
spec 34424 1 34442
mp 17798 34443 17816
mp 259 34444 3837
mp 34393 34418 34445
intro 34446
gen 34447
gen 34448
mp 290 34388 34449
intro 34450
+ 25322 1
= 34452 21710
imp 34453 89
all 34454
imp 34455 89
= 20216 18
imp 34457 89
all 34458
imp 34459 89
imp 34460 1329
all 34461
spec 181 5 3837
spec 34462 1 34463
spec 179 51 34464
= 184 21710
imp 34466 89
all 34467
imp 34468 89
= 34452 183
imp 34470 89
all 34471
imp 34472 89
+ 22967 1
= 34474 313
imp 34475 89
all 34476
imp 34477 89
= 34474 5
imp 34479 89
all 34480
imp 34481 89
imp 17908 34482
imp 34478 34483
+ 22969 1
= 34485 17
imp 34486 89
all 34487
imp 34488 89
= 34485 5
imp 34490 89
all 34491
imp 34492 89
imp 123 34493
imp 34489 34494
all 34495
spec 140 21710 3837
spec 34496 6 34497
spec 34484 21707 34498
= 21710 6
imp 32431 34482
spec 125 21710 3837
spec 34501 6 34502
subst 34147 6 22956 32442 34149
subst 32431 22956 6 34504 32429
mp 34500 34503 34505
mp 34473 34499 34506
= 7 21710
imp 34508 89
all 34509
imp 34510 89
imp 201 17908
imp 18621 34512
spec 26043 208 26044
spec 34513 21707 34514
mp 188 34515 3837
= 208 21707
spec 21702 21707 21703
subst 21711 21707 246 21709 21725
subst 21701 246 21707 34519 21735
mp 34517 34518 34520
mp 34511 34516 34521
mp 34469 34507 34522
mp 34456 34465 34523
intro 34524
gen 34525
gen 34526
mp 283 34451 34527
intro 34528
= 1428 378
imp 34530 89
all 34531
imp 34532 89
* 127 64
= 34534 69
spec 34531 64 3837
* 142 1949
= 34537 1
* 268 5
* 2124 17
= 34540 1379
refl 34539
law 34542
subst 34541 268 17 3837 34543
= 1 34540
spec 13316 5 15418
subst 34545 34539 34534 34546 34543
subst 34538 34539 69 34544 34547
mp 34535 34536 34548
intro 34549
mp 34533 3837 34550
intro 34551
gen 34552
mp 271 3837 34553
intro 34554
dne 34555
intro 34556
gen 34557
gen 34558
gen 34559
mp 280 34529 34560
intro 34561
+ 27556 1
= 34563 69
imp 34564 89
all 34565
imp 34566 89
= 246 27556
imp 34568 89
all 34569
imp 34570 89
= 34563 5
imp 34572 89
all 34573
imp 34574 89
imp 34575 259
imp 34571 34576
spec 4455 27556 4456
spec 34577 59 34578
= 51 27556
= 51 1
imp 34581 259
spec 125 51 3837
spec 34582 27556 34583
= 1 27556
refl 27556
law 34586
subst 34585 27556 51 27637 34587
mp 34580 34584 34588
mp 34571 34579 34589
= 34563 163
imp 34591 89
all 34592
imp 34593 89
imp 259 34594
imp 523 34595
= 29625 2124
imp 34597 89
all 34598
imp 34599 89
imp 123 34600
imp 389 34601
all 34602
spec 29640 5 29641
spec 34603 51 34604
spec 34596 1 34605
mp 255 34606 3837
mp 259 34607 3837
mp 34567 34590 34608
intro 34609
intro 34610
gen 34611
gen 34612
mp 267 34562 34613
intro 34614
gen 18910
mp 251 34615 34616
intro 34617
imp 132 89
= 236 235
= 235 12865
imp 34621 17944
imp 9168 34622
= 12865 236
imp 34624 1610
imp 1329 34625
all 34626
spec 241 5 3837
spec 34627 17 34628
spec 34623 1 34629
imp 20827 393
spec 221 17 3837
spec 34631 5 34632
mp 34619 34633 3837
mp 405 34630 34634
* 127 6
= 1 34636
refl 235
law 34638
subst 34637 235 236 3837 34639
mp 34620 34635 34640
subst 2025 5 17 34641 4851
mp 37 3837 34642
intro 34643
= 12865 235
imp 34645 13956
imp 147 34646
= 13263 236
imp 34648 16446
imp 5490 34649
all 34650
spec 241 17 3837
spec 34651 5 34652
spec 34647 1 34653
mp 132 34654 3837
mp 237 34655 3837
mp 37 3837 34656
intro 34657
mp 34619 34644 34658
intro 34659
dne 34660
intro 34661
gen 34662
gen 34663
gen 34664
mp 245 34618 34665
intro 34666
= 33578 0
= 142 143
= 1 22973
refl 18261
law 34671
subst 34670 18261 127 18263 34672
subst 34669 0 1 10464 34673
subst 5521 128 17 3837 34674
intro 34675
= 34143 0
= 13637 0
imp 34678 206
spec 233 64 3837
spec 34679 1 34680
+ 1949 5
= 34682 1
= 1 34266
mulS 1 5
law 34685
refl 33578
law 34687
subst 34684 33578 34143 34686 34688
subst 34683 33578 0 3837 34689
mp 34677 34681 34690
mp 206 34676 34691
intro 34692
+ 34636 33578
+ 34636 0
= 34694 34695
+ 1 34266
= 34697 13866
= 34266 0
imp 34698 34699
+ 1 34271
= 34701 13
= 34271 5
imp 34702 34703
all 34704
spec 46 33578 3837
spec 34705 0 34706
spec 34700 34636 34707
* 142 183
+ 34709 34266
= 34710 1
* 128 6
* 20099 183
= 34713 1
* 17 6
* 127 183
= 34716 1
+ 34709 0
= 1 34718
add0 34636
law 34720
refl 34695
law 34722
subst 34719 34695 34636 34721 34723
= 1 34709
refl 34636
law 34726
subst 34725 34636 34715 3837 34727
subst 34717 34636 34695 34724 34728
* 1 183
= 34713 34730
refl 34712
law 34732
subst 34731 128 17 3837 34733
subst 34714 34715 34695 34729 34734
+ 1758 127
+ 64 34736
+ 1 34737
= 1 34713
* 19762 22956
* 10563 25303
= 34741 1
+ 1 64
+ 34743 34736
+ 32671 1
+ 5 13637
= 34745 34746
spec 22 64 29994
spec 34747 34736 34748
* 1 22956
* 127 22956
+ 34750 34751
* 5 25303
* 142 25303
+ 34753 34754
= 34755 1
+ 34743 34751
+ 32671 34754
= 34758 34745
= 34754 1
+ 127 1758
spec 19382 1758 19383
+ 30822 163
+ 15924 161
= 34764 1
+ 127 163
+ 142 161
= 34767 143
refl 34766
law 34769
subst 34768 163 1758 13023 34770
= 34764 22947
spec 53 127 3837
refl 34763
law 34774
subst 34772 30822 127 34773 34775
subst 34765 34766 34761 34771 34776
* 142 246
+ 15924 1428
= 34778 34779
spec 32738 51 32739
spec 34780 5 34781
subst 34760 34763 34761 34777 34782
subst 34760 34761 34736 34762 34783
refl 34757
law 34785
subst 34759 34751 34736 34784 34786
+ 1 34754
= 34755 34788
= 34753 1
+ 52 64
+ 30044 1949
+ 1 1949
= 34792 34793
refl 34791
law 34795
subst 34794 52 1 30104 34796
spec 30111 5 30112
subst 34790 34791 34743 34797 34798
refl 34752
law 34800
subst 34789 34750 34743 34799 34801
subst 34756 34757 34744 34787 34802
* 10563 1
+ 59 1428
= 34804 34805
spec 79 127 30122
spec 34806 22956 34807
subst 34742 34752 34744 34803 34808
subst 34742 34744 34738 34749 34809
* 19762 6
* 10563 183
= 34812 34804
refl 34811
law 34814
subst 34813 6 22956 32442 34815
spec 19382 1 19383
subst 34731 128 19762 34817 34733
subst 34714 34811 34740 34816 34818
subst 34714 34740 34738 34810 34819
subst 34739 34712 34738 34820 34733
+ 34736 34743
+ 2740 142
+ 34823 32671
= 34824 1
+ 64 127
+ 1 34826
+ 1758 34827
+ 1949 142
+ 5 34829
+ 2740 34830
= 34831 1
+ 1758 34826
+ 1 34833
+ 2740 34829
+ 5 34835
= 34836 8
+ 2740 13637
+ 1949 22793
= 34838 34839
spec 32844 64 32845
spec 34840 127 34841
refl 34834
law 34843
subst 34837 34833 34737 34842 34844
spec 32844 1 32845
spec 31891 34826 34846
subst 34832 34834 34738 34845 34847
+ 127 34743
+ 1758 34849
+ 142 32671
+ 2740 34851
= 34852 22793
= 34851 1
+ 127 64
+ 1 34855
+ 142 1949
+ 5 34857
= 34858 8
spec 19382 64 19383
refl 34856
law 34861
subst 34859 34855 34826 34860 34862
spec 25353 64 30442
subst 34854 34856 34827 34863 34864
refl 34850
law 34866
subst 34853 34849 34827 34865 34867
+ 34823 1
+ 2740 143
= 34869 34870
+ 884 5
+ 34872 1
= 34873 32840
all 34874
spec 23 1758 3837
spec 34875 127 34876
spec 34871 34743 34877
subst 34825 34850 34828 34868 34878
subst 34825 34828 34738 34848 34879
+ 34736 33578
+ 34823 34266
= 34882 34869
= 34266 1
= 34266 59
subst 34885 6 22956 32442 34688
subst 34884 34750 34743 34799 34886
refl 34881
law 34888
subst 34883 33578 34743 34887 34889
= 34710 34697
= 34709 1
= 34709 1428
subst 34893 6 22956 32442 34727
subst 34892 34751 34736 34784 34894
refl 34694
law 34896
subst 34891 34636 34736 34895 34897
subst 34711 34881 34822 34890 34898
subst 34711 34822 34738 34880 34899
subst 34711 34738 34712 34821 34900
subst 34711 34712 34695 34735 34901
mp 34696 34708 34902
mp 34668 34693 34903
mp 13956 3837 34904
intro 34905
gen 34906
mp 131 3837 34907
intro 34908
dne 34909
intro 34910
intro 34911
gen 34912
gen 34913
gen 34914
mp 242 34667 34915
intro 34916
+ 5 208
= 34918 0
= 208 0
imp 34919 34920
imp 232 34921
all 34922
= 13866 0
imp 34924 1468
ind 232
mp 34925 34926 18884
= 9 0
nz 8
law 34929
s 18
= 34931 1
+ 17 6
= 1 34933
addS 5 1
law 34935
refl 34918
law 34937
subst 34934 34918 9 34936 34938
subst 34932 34918 0 3837 34939
mp 34928 34930 34940
intro 34941
dne 34942
intro 34943
intro 34944
gen 34945
mp 34923 34927 34946
gen 34947
mp 234 34917 34948
intro 34949
spec 26043 1 26044
spec 17910 5 34951
spec 27086 1 27087
mp 123 34953 3837
mp 202 34954 3837
mp 201 34952 34955
mp 219 34956 3837
mp 27685 27686 34957
intro 34958
dne 34959
intro 34960
intro 34961
gen 34962
gen 34963
mp 230 34950 34964
intro 34965
spec 1717 1 3837
+ 591 5
= 34968 1
= 1 148
refl 150
law 34971
subst 34970 150 17 3837 34972
subst 2006 17 150 34973 9856
= 34968 143
+ 51 19762
+ 127 208
+ 142 6
= 1 34978
= 34978 1
+ 142 22956
= 34981 1
+ 51 20099
= 34983 246
refl 25349
law 34985
subst 34984 128 19762 34817 34986
+ 142 246
+ 51 143
= 34988 34989
spec 30434 51 30435
spec 34990 1 34991
subst 34982 25349 34976 34987 34992
= 34978 143
refl 34977
law 34995
subst 34994 208 246 21735 34996
subst 34980 25348 34976 34993 34997
subst 34979 34977 34976 34998 34996
+ 22933 1
+ 22935 5
= 35001 1
+ 22935 1
= 35003 34989
spec 31904 127 31905
spec 35004 1 35005
subst 35002 25349 34976 34987 35006
= 34968 13
refl 695
law 35009
subst 35008 313 22933 22985 35010
subst 34969 35000 34976 35007 35011
subst 34969 34976 34977 34999 35012
subst 34975 208 5 20655 35013
subst 34969 150 17 34974 35014
mp 3418 34967 35015
intro 35016
mp 1719 3837 35017
intro 35018
gen 35019
mp 211 20773 35020
intro 35021
dne 35022
mp 3421 3837 35023
intro 35024
= 127 128
subst 35026 0 1 10464 25108
subst 13987 25 5 3837 35027
mp 37 3837 35028
intro 35029
dne 35030
mp 3421 3837 35031
intro 35032
mp 207 35025 35033
intro 35034
dne 35035
mp 3421 3837 35036
intro 35037
gen 35038
mp 122 3837 35039
intro 35040
dne 35041
intro 35042
intro 35043
gen 35044
gen 35045
mp 226 34966 35046
intro 35047
= 8 183
imp 35049 89
all 35050
imp 35051 89
imp 1827 35052
all 35053
imp 221 35054
all 35055
imp 112 89
imp 35057 1948
all 35058
ind 221
mp 112 3837 4853
intro 35061
dne 35062
intro 35063
gen 35064
mp 35059 35060 35065
spec 190 1 3837
spec 189 17 35067
spec 34631 1 3837
imp 665 18597
spec 190 17 3837
spec 35070 1 35071
mp 136 35072 3837
subst 3425 208 5 20655 35073
mp 3421 3837 35074
intro 35075
mp 302 35069 35076
mp 294 35068 35077
subst 21078 208 5 20655 35078
mp 17825 3837 35079
intro 35080
gen 35081
mp 211 20773 35082
intro 35083
dne 35084
mp 35052 3837 35085
intro 35086
spec 112 6 3837
subst 1906 0 1 10464 35088
mp 35052 3837 35089
intro 35090
mp 207 35087 35091
intro 35092
dne 35093
intro 35094
gen 35095
intro 35096
gen 35097
mp 35056 35066 35098
mp 222 35048 35099
intro 35100
imp 34920 89
= 6 208
imp 35103 89
all 35104
imp 35105 89
imp 35102 35106
imp 213 35107
all 35108
= 0 208
imp 35110 89
all 35111
imp 35112 89
imp 1481 35113
ind 213
dne 23848
intro 35116
mp 35114 35115 35117
= 208 208
spec 35104 1 3837
refl 208
law 35121
mp 35119 35120 35122
intro 35123
intro 35124
intro 35125
gen 35126
mp 35109 35118 35127
mp 214 35101 35128
intro 35129
mp 201 34952 3837
spec 124 5 23146
subst 2025 5 1 3837 4851
mp 3823 35132 35133
mp 219 35131 35134
mp 27685 27686 35135
intro 35136
intro 35137
gen 35138
gen 35139
mp 205 35130 35140
intro 35141
nz 1
law 35143
= 34918 19301
+ 1 6
= 35146 13866
imp 35147 1897
+ 1 183
= 35149 13
= 183 5
imp 35150 35151
all 35152
spec 46 208 3837
spec 35153 0 35154
spec 35148 5 35155
= 34933 1
= 1 25102
refl 19301
law 35159
subst 35158 19301 5 19303 35160
subst 32413 5 19301 35161 3837
+ 17 22956
= 35163 1
+ 17 246
= 35165 32422
spec 30278 51 30279
spec 35166 1 35167
subst 35164 31416 32410 32420 35168
= 34933 25
subst 35170 208 246 21735 34938
subst 35157 31415 32410 35169 35171
subst 35157 32410 7 32447 35172
subst 35157 7 19301 35162 35173
mp 35145 35156 35174
mp 34920 35144 35175
mp 89 3837 35176
intro 35177
gen 35178
mp 194 3837 35179
intro 35180
dne 35181
intro 35182
gen 35183
mp 197 35142 35184
intro 35185
spec 18619 1 3837
+ 313 5
= 35188 208
= 1 150
refl 25
law 35191
subst 35190 25 5 3837 35192
subst 2025 5 25 35193 4851
= 35188 1
+ 51 42
s 25
s 150
= 1 35198
= 35198 1
+ 42 51
+ 19731 51
= 35202 1
+ 1 25303
spec 31417 17 31419
+ 1 25322
+ 5 22967
= 35207 8
refl 35206
law 35209
subst 35208 25322 25303 25323 35210
+ 19731 1
= 35212 30276
spec 22 17 29994
spec 35213 51 35214
subst 35203 35206 35204 35211 35215
subst 35203 35204 35196 35205 35216
s 42
= 1 35202
+ 42 0
s 35220
+ 19731 0
s 35222
= 35223 208
add0 42
law 35225
refl 35221
law 35227
subst 35224 35220 42 35226 35228
addS 42 0
law 35230
subst 35203 35221 35218 35229 35231
refl 35201
law 35233
subst 35219 35201 35218 35232 35234
= 35198 208
refl 35197
law 35237
subst 35236 25 42 19765 35238
subst 35200 35218 35201 35235 35239
subst 35200 35201 35196 35217 35240
subst 35199 35197 35196 35241 35238
+ 22933 5
= 35243 1
+ 51 150
= 35245 246
refl 32422
law 35247
subst 35246 25 42 19765 35248
= 35000 25349
spec 31904 17 31905
spec 35250 1 35251
subst 35244 32422 35196 35249 35252
= 35188 13
refl 184
law 35255
subst 35254 183 25303 25337 35256
subst 35195 32421 35196 35253 35257
subst 35195 35196 35197 35242 35258
subst 35189 25 5 35194 35259
mp 185 35187 35260
intro 35261
mp 18621 3837 35262
intro 35263
gen 35264
mp 122 3837 35265
intro 35266
dne 35267
intro 35268
gen 35269
gen 35270
mp 191 35186 35271
intro 35272
spec 145 1 3837
+ 128 5
= 35275 18
= 20216 128
= 20099 127
imp 35277 35278
= 27720 8
= 27719 5
imp 35280 35281
all 35282
spec 40 128 3837
spec 35283 17 35284
spec 35279 5 35285
+ 20099 17
= 35287 1
+ 1 19731
+ 148 5
= 1 35290
= 35290 1
+ 20018 5
= 35293 1
+ 5 19762
spec 32 127 30294
+ 17 20099
= 35297 25
refl 30276
law 35299
subst 35298 128 19762 34817 35300
+ 20018 1
+ 17 143
= 35302 35303
spec 29952 127 29953
spec 35304 1 35305
subst 35294 30276 35295 35301 35306
subst 35294 35295 35289 35296 35307
= 35290 13
refl 174
law 35310
subst 35309 150 19731 20043 35311
subst 35292 35212 35289 35308 35312
subst 35291 174 35289 35313 35311
+ 19762 5
+ 10563 17
= 35316 1
+ 1 150
+ 5 148
= 35319 8
refl 35318
law 35321
subst 35320 150 19731 20043 35322
+ 10563 1
= 35324 25352
spec 22 127 29994
spec 35325 5 35326
subst 35317 35318 35289 35323 35327
= 35287 42
refl 35275
law 35330
subst 35329 128 19762 34817 35331
subst 35288 35315 35289 35328 35332
subst 35288 35289 174 35314 35333
subst 35288 174 18 3837 35334
mp 35276 35286 35335
mp 129 35274 35336
intro 35337
mp 147 3837 35338
intro 35339
gen 35340
mp 177 3837 35341
intro 35342
dne 35343
intro 35344
gen 35345
gen 35346
gen 35347
mp 182 35273 35348
intro 35349
= 13733 161
imp 35351 89
all 35352
imp 35353 89
= 22887 1138
imp 35355 89
all 35356
imp 35357 89
+ 1758 1428
+ 1138 35359
= 35360 161
spec 35356 35359 3837
+ 2740 64
+ 12981 35363
= 35364 1058
= 1 14629
refl 505
law 35367
subst 35366 505 142 3837 35368
subst 2417 142 505 35369 12072
* 14629 5
+ 2740 35371
+ 12981 35372
* 14629 1
= 35373 35374
= 1 20099
refl 128
law 35377
subst 35376 128 17 3837 35378
subst 2006 17 128 35379 9856
= 35373 1
+ 1758 884
+ 10067 35382
+ 64 35383
* 505 128
* 14629 20099
= 1 35386
= 35386 1
+ 5 394
* 35389 19762
+ 17 542
* 35391 10563
= 35392 1
+ 64 1758
+ 10067 884
+ 35394 35395
+ 1949 2740
+ 937 16049
+ 35397 35398
= 35399 1
+ 1758 35395
+ 64 35401
+ 2740 35398
+ 1949 35403
= 35404 13637
+ 2740 10043
+ 937 22793
= 35406 35407
spec 32844 10067 32845
spec 35408 884 35409
refl 35402
law 35411
subst 35405 35401 35383 35410 35412
+ 35397 1
= 35414 34839
spec 30769 1758 30770
spec 35415 35395 35416
subst 35400 35402 35384 35413 35417
* 5 19762
* 394 19762
+ 35419 35420
* 17 10563
* 542 10563
+ 35422 35423
= 35424 1
+ 35394 35420
+ 35397 35423
= 35427 35414
= 35423 1
+ 1283 1138
+ 12644 12981
= 35431 1
+ 10067 1138
+ 937 12981
= 35434 10043
refl 35433
law 35436
subst 35435 1138 884 12987 35437
+ 1 12981
= 35431 35439
refl 35430
law 35441
subst 35440 1283 10067 13242 35442
subst 35432 35433 35395 35438 35443
* 542 8
+ 12644 1554
= 35445 35446
spec 20490 1 20491
spec 35447 127 35448
subst 35429 35430 35395 35444 35449
refl 35426
law 35451
subst 35428 35420 35395 35450 35452
+ 1 35423
= 35424 35454
= 35422 1
+ 59 1758
+ 69 2740
= 35458 22794
refl 35457
law 35460
subst 35459 59 64 15381 35461
spec 30060 1 30061
spec 72 127 35463
subst 35456 35457 35394 35462 35464
refl 35421
law 35466
subst 35455 35419 35394 35465 35467
subst 35425 35426 35396 35453 35468
* 35391 1
+ 70 1554
= 35470 35471
* 150 1
+ 268 59
= 35473 35474
all 35475
spec 80 5 3837
spec 35476 394 35477
spec 35472 19762 35478
subst 35393 35421 35396 35469 35479
subst 35393 35396 35384 35418 35480
* 35389 128
* 35391 20099
= 35483 35470
refl 35482
law 35485
subst 35484 128 19762 34817 35486
* 1 20099
= 35386 35488
spec 19831 5 19832
refl 35385
law 35491
subst 35489 505 35389 35490 35492
subst 35388 35482 35390 35487 35493
subst 35388 35390 35384 35481 35494
subst 35387 35385 35384 35495 35492
+ 10067 1758
+ 64 35497
+ 884 35498
+ 937 2740
+ 1949 35500
+ 16049 35501
= 35502 1
+ 884 35497
+ 64 35504
+ 16049 35500
+ 1949 35506
= 35507 13637
= 35506 1
+ 884 1758
+ 10067 35510
+ 16049 2740
+ 937 35512
= 35513 10043
+ 16049 1
+ 1 16049
= 35515 35516
spec 15 884 3837
spec 35517 1758 35518
refl 35511
law 35520
subst 35514 35510 35382 35519 35521
+ 16049 10043
+ 937 35515
= 35523 35524
+ 13292 8
+ 13292 1
+ 5 35527
= 35526 35528
all 35529
spec 34 884 3837
spec 35530 10067 35531
spec 35525 1758 35532
subst 35509 35511 35383 35522 35533
refl 35505
law 35535
subst 35508 35504 35383 35534 35536
+ 16049 13637
+ 1949 35515
= 35538 35539
spec 35530 64 35531
spec 35540 35497 35541
subst 35503 35505 35384 35537 35542
* 505 1
+ 1758 35544
+ 884 35545
+ 16049 35372
= 35547 35515
= 35372 1
+ 64 10067
+ 1758 35550
+ 1949 937
+ 2740 35552
= 35553 1
+ 1758 10067
+ 64 35555
+ 2740 937
+ 1949 35557
= 35558 13637
spec 22795 10067 22796
refl 35556
law 35561
subst 35559 35555 35497 35560 35562
spec 34840 10067 34841
subst 35554 35556 35498 35563 35564
= 35372 22793
= 35371 1
* 35389 1
* 35391 5
= 35569 1
+ 59 1283
+ 69 12644
= 35572 1
+ 64 1283
+ 1949 12644
= 35575 13637
refl 35574
law 35577
subst 35576 1283 10067 13242 35578
= 35572 20459
refl 35571
law 35581
subst 35580 59 64 15381 35582
subst 35573 35574 35550 35579 35583
spec 35472 1 35478
subst 35570 35571 35550 35584 35585
= 35371 64
refl 35544
law 35588
subst 35587 505 35389 35490 35589
subst 35567 35568 35550 35586 35590
refl 35545
law 35592
subst 35566 35544 35550 35591 35593
subst 35549 35551 35498 35565 35594
refl 35546
law 35596
subst 35548 35545 35498 35595 35597
+ 1 35372
= 35373 35599
+ 1138 35545
refl 35601
law 35602
subst 35600 1138 884 12987 35603
subst 35381 35546 35499 35598 35604
subst 35381 35499 35384 35543 35605
subst 35381 35384 35385 35496 35606
subst 35375 128 17 35380 35607
subst 35365 505 142 35370 35608
mp 35361 35362 35609
intro 35610
mp 35358 3837 35611
intro 35612
gen 35613
mp 131 3837 35614
intro 35615
dne 35616
mp 35354 3837 35617
intro 35618
gen 35619
mp 146 3837 35620
intro 35621
dne 35622
intro 35623
intro 35624
gen 35625
gen 35626
gen 35627
gen 35628
mp 173 35350 35629
intro 35630
+ 25296 1
= 35632 148
imp 35633 89
all 35634
imp 35635 89
+ 1141 1
= 35637 25296
imp 35638 89
all 35639
imp 35640 89
+ 25296 8
= 35642 148
spec 35639 8 3837
+ 1141 18
= 35645 19762
+ 14629 1
= 35645 35647
= 35645 1
+ 5 25344
+ 1 35650
+ 505 128
+ 14629 20099
= 1 35653
= 35653 1
+ 35389 19762
+ 35391 10563
= 35657 1
+ 1 25344
+ 5 35659
spec 32 25344 30294
+ 394 19762
+ 5 35662
+ 542 10563
+ 17 35664
= 35665 25
= 35664 1
+ 1 25296
+ 5 1141
= 35669 8
spec 19831 127 19832
refl 35668
law 35672
subst 35670 25296 25344 35671 35673
+ 549 8
+ 5 2816
= 35675 35676
all 35677
spec 34 394 3837
spec 35678 1 35679
spec 19722 127 35680
subst 35667 35668 35659 35674 35681
refl 35663
law 35683
subst 35666 35662 35659 35682 35684
+ 35391 1
+ 17 1503
= 35686 35687
spec 29952 394 29953
spec 35688 19762 35689
subst 35658 35663 35660 35685 35690
subst 35658 35660 35651 35661 35691
+ 35389 128
+ 35391 20099
= 35694 35686
refl 35693
law 35696
subst 35695 128 19762 34817 35697
+ 1 20099
= 35653 35699
refl 35652
law 35701
subst 35700 505 35389 35490 35702
subst 35655 35693 35656 35698 35703
subst 35655 35656 35651 35692 35704
subst 35654 35652 35651 35705 35702
+ 25344 13
+ 142 542
+ 35708 20161
= 35709 1
+ 1 35389
+ 127 35711
+ 5 35391
+ 142 35713
= 35714 1
+ 127 35389
+ 1 35716
+ 142 35391
+ 5 35718
= 35719 8
+ 142 25
= 35721 35303
spec 30434 5 30435
spec 35722 394 35723
refl 35717
law 35725
subst 35720 35716 35650 35724 35726
spec 25353 35389 30442
subst 35715 35717 35651 35727 35728
+ 394 13
+ 127 35730
+ 542 20161
+ 142 35732
= 35733 143
= 35732 1
+ 1 505
+ 5 14629
= 35737 8
refl 35736
law 35739
subst 35738 505 35389 35490 35740
spec 19722 5 35680
subst 35735 35736 35711 35741 35742
refl 35731
law 35744
subst 35734 35730 35711 35743 35745
+ 35708 1
+ 142 1503
= 35747 35748
= 20227 30431
all 35750
spec 23 127 3837
spec 35751 394 35752
spec 35749 13 35753
subst 35710 35731 35712 35746 35754
subst 35710 35712 35651 35729 35755
+ 25344 8
+ 35708 18
= 35758 35747
refl 35757
law 35760
subst 35759 8 13 20183 35761
+ 1 18
= 35645 35763
refl 35642
law 35765
subst 35764 25296 25344 35671 35766
subst 35649 35757 35707 35762 35767
subst 35649 35707 35651 35756 35768
subst 35649 35651 35652 35706 35769
subst 35648 128 17 35380 35770
subst 35646 505 142 35370 35771
mp 35643 35644 35772
intro 35773
mp 35641 3837 35774
intro 35775
gen 35776
mp 131 3837 35777
intro 35778
dne 35779
mp 35636 3837 35780
intro 35781
gen 35782
mp 146 3837 35783
intro 35784
dne 35785
intro 35786
intro 35787
gen 35788
gen 35789
gen 35790
gen 35791
mp 160 35631 35792
intro 35793
= 25351 17
spec 17573 8 3837
+ 394 18
= 35797 1
= 35797 13
= 1 27719
subst 35800 20099 127 3837 27837
subst 5675 127 20099 35801 5677
+ 1 10563
+ 27719 5
= 1 35804
= 35804 1
+ 10564 5
= 35807 1
+ 5 18724
spec 32 142 30294
+ 17 505
= 35811 25
spec 19491 1 19492
refl 25352
law 35814
subst 35812 143 18724 35813 35815
+ 10564 1
+ 17 1344
= 35817 35818
spec 29952 142 29953
spec 35819 1 35820
subst 35808 25352 35809 35816 35821
subst 35808 35809 35803 35810 35822
= 35804 13
spec 19491 5 19492
refl 20216
law 35826
subst 35824 20099 10563 35825 35827
subst 35806 35324 35803 35823 35828
subst 35805 20216 35803 35829 35827
+ 142 13
+ 394 20161
= 35832 1
+ 5 27719
= 35834 8
refl 35699
law 35836
subst 35835 20099 10563 35825 35837
spec 19723 1 19724
spec 30433 5 35839
subst 35833 35699 35803 35838 35840
= 35797 1344
refl 25351
law 35843
subst 35842 8 13 20183 35844
subst 35798 35831 35803 35841 35845
subst 35798 35803 20216 35830 35846
subst 35799 20099 127 35802 35847
subst 35798 128 17 35380 35848
mp 35795 35796 35849
intro 35850
mp 17575 3837 35851
intro 35852
gen 35853
mp 131 3837 35854
intro 35855
dne 35856
mp 1329 3837 35857
intro 35858
gen 35859
mp 131 3837 35860
intro 35861
dne 35862
intro 35863
intro 35864
gen 35865
gen 35866
gen 35867
mp 141 35794 35868
intro 35869
= 19301 1
spec 121 0 3837
= 25102 1
subst 35873 5 1 3837 19303
mp 35871 35872 35874
intro 35875
intro 35876
gen 35877
gen 35878
mp 126 35870 35879
intro 35880
= 21707 208
spec 115 51 3837
= 1 6
subst 35884 208 246 21735 35122
subst 21712 246 208 35885 21709
mp 35882 35883 35886
intro 35887
gen 35888
mp 118 35881 35889
intro 35890
spec 110 1 3837
mp 3 35892 18445
intro 35893
gen 35894
mp 113 35891 35895
intro 35896
= 13866 1
spec 105 0 3837
mp 35898 35899 21717
intro 35900
gen 35901
mp 108 35897 35902
intro 35903
* 1 0
= 35905 0
spec 100 0 3837
mul0 1
law 35908
mp 35906 35907 35909
intro 35910
gen 35911
mp 103 35904 35912
intro 35913
spec 95 1 3837
mp 56 35915 21728
intro 35916
gen 35917
mp 98 35914 35918
intro 35919
spec 90 51 3837
mp 53 35921 30104
intro 35922
gen 35923
mp 93 35920 35924
intro 35925
* 69 208
* 17 236
= 35927 35928
imp 84 35929
all 35930
* 59 0
* 5 35905
= 35932 35933
ind 84
* 69 0
= 35936 1
= 18250 70
= 1 18870
refl 35905
law 35940
subst 35939 35905 0 35909 35941
refl 18870
law 35943
subst 35938 0 35905 35942 35944
= 1 18250
mul0 5
law 35947
subst 35946 18870 0 35948 35944
subst 4745 18870 35933 35945 35949
mul0 59
law 35951
subst 35937 0 35933 35950 35952
mp 35934 35935 35953
* 378 6
= 35955 1
+ 82 69
* 378 5
+ 35958 378
= 35959 1
+ 83 69
+ 33059 378
= 35962 1
+ 59 5
* 17 35964
+ 69 17
* 127 35966
= 35967 268
= 1 34715
mulS 5 1
law 35970
refl 236
law 35972
subst 35969 236 35964 35971 35973
refl 35965
law 35975
subst 35968 35964 236 35974 35976
= 1 35967
* 127 1992
+ 33059 268
= 35979 35980
spec 30834 59 30835
spec 35981 5 35982
subst 35978 35965 35961 35983 35976
subst 35963 35965 35928 35977 35984
= 35959 32226
refl 35957
law 35987
subst 35986 82 83 3837 35988
subst 35960 35961 35928 35985 35989
mulS 69 1
law 35991
subst 35956 35957 35928 35990 35992
intro 35993
gen 35994
mp 35931 35954 35995
gen 35996
gen 35997
mp 87 35926 35998
intro 35999
* 2914 5
= 36001 1
* 1 18
* 5 2914
= 36004 1
+ 1379 64
+ 1758 1949
= 36007 1
+ 70 64
+ 163 1949
= 36010 3096
spec 66 1 3837
spec 65 5 36012
refl 36009
law 36014
subst 36011 64 59 36013 36015
= 36007 34793
spec 65 17 36012
refl 36006
law 36019
subst 36017 1379 70 36018 36020
subst 36008 36009 77 36016 36021
* 5 128
+ 1758 59
= 36023 36024
spec 73 17 30096
spec 36025 5 36026
subst 36005 36006 77 36022 36027
* 2914 1
* 1 2914
= 36029 36030
spec 66 18 3837
spec 36031 1 36032
subst 36002 36003 77 36028 36033
gen 36034
gen 36035
gen 36036
mp 81 36000 36037
intro 36038
* 17 34918
+ 69 235
= 36040 36041
imp 72 36042
all 36043
* 5 13866
+ 59 18870
= 36045 36046
ind 72
* 17 19301
= 36049 1
= 69 1
+ 59 0
+ 69 0
= 36053 1992
refl 36052
law 36055
subst 36054 0 18870 35949 36056
= 1 36053
add0 59
law 36059
subst 36058 36052 59 36060 36056
subst 36051 36052 36046 36057 36061
= 36049 70
refl 36045
law 36064
subst 36063 13866 1 21717 36065
subst 36050 59 36046 36062 36066
mp 36047 36048 36067
* 127 34933
= 36069 1
* 17 9
* 127 34931
= 36072 1
+ 68 17
* 127 18
+ 36075 127
= 36076 1
+ 71 17
+ 378 163
+ 36079 127
= 36080 1
+ 70 17
+ 69 36082
+ 163 127
+ 378 36084
= 36085 2187
mulS 17 1
law 36087
subst 34637 235 36082 36088 34639
refl 36083
law 36090
subst 36086 36082 235 36089 36091
+ 36079 1
+ 378 3096
= 36093 36094
+ 13958 1
+ 2217 8
= 36096 36097
all 36098
spec 23 69 3837
spec 36099 70 36100
spec 36095 17 36101
subst 36081 36083 36041 36092 36102
= 36076 19762
refl 36074
law 36105
subst 36104 68 71 3837 36106
subst 36077 36078 36041 36103 36107
mulS 17 8
law 36109
subst 36073 36074 36041 36108 36110
= 36069 268
refl 36040
law 36113
subst 36112 34918 9 34936 36114
subst 36070 36071 36041 36111 36115
intro 36116
gen 36117
mp 36044 36068 36118
gen 36119
gen 36120
mp 75 36039 36121
intro 36122
= 236 33910
imp 65 36124
all 36125
= 35905 48
ind 65
= 18870 1
subst 36129 0 48 13895 35909
mp 36127 36128 36130
= 34715 1
= 35966 1
+ 64 5
* 6 17
= 1 36135
spec 62 1 3837
spec 61 5 36137
refl 33910
law 36139
subst 36136 33910 36134 36138 36140
= 35966 42
refl 35964
law 36143
subst 36142 59 64 3837 36144
subst 36133 36134 33910 36141 36145
subst 36132 35964 33910 36146 35971
intro 36147
gen 36148
mp 36126 36131 36149
gen 36150
mp 67 36123 36151
intro 36152
* 6 208
+ 236 208
= 36154 36155
imp 61 36156
all 36157
+ 35905 0
= 34028 36159
ind 61
= 34032 1
+ 18870 0
= 1 36163
add0 35905
law 36165
refl 36159
law 36167
subst 36164 36159 35905 36166 36168
subst 4745 35905 36159 36169 35942
subst 36162 0 36159 36170 34036
mp 36160 36161 36171
* 183 6
= 36173 1
+ 18630 183
= 36175 1
+ 60 6
+ 69 5
+ 36178 183
= 36179 1
+ 60 5
s 36181
+ 36178 17
s 36183
= 36184 1
+ 35964 1
s 36186
+ 35966 5
s 36188
= 36189 1
+ 35964 208
+ 35966 6
= 36192 35146
refl 36191
law 36194
subst 36193 35964 236 35974 36195
= 1 36192
addS 35964 1
law 36198
subst 36197 36191 36187 36199 36195
subst 36190 36191 36155 36196 36200
= 36184 208
+ 36178 1
+ 1992 5
= 36203 36204
+ 475 1
+ 2187 5
= 36206 36207
all 36208
spec 29 59 3837
spec 36209 1 36210
spec 36205 5 36211
refl 36182
law 36213
subst 36202 36181 36186 36212 36214
subst 36185 36187 36155 36201 36215
addS 60 5
law 36217
subst 36180 36182 36155 36216 36218
= 36175 35149
subst 36220 58 60 3837 34156
subst 36176 36177 36155 36219 36221
mulS 6 1
law 36223
subst 36174 34154 36155 36222 36224
intro 36225
gen 36226
mp 36158 36172 36227
gen 36228
mp 63 36153 36229
intro 36230
* 51 208
= 36232 208
imp 56 36233
all 36234
* 51 0
= 36236 0
ind 56
mul0 51
law 36239
mp 36237 36238 36240
* 51 6
= 36242 1
+ 55 51
+ 749 51
= 36245 1
+ 55 0
s 36247
+ 749 0
s 36249
= 36250 1
subst 21727 55 1 3837 21730
= 36250 208
add0 55
law 36254
refl 36248
law 36256
subst 36253 36247 55 36255 36257
subst 36251 21697 208 36252 36258
addS 55 0
law 36260
subst 36246 36248 208 36259 36261
mulS 51 1
law 36263
subst 36243 36244 208 36262 36264
intro 36265
gen 36266
mp 36235 36241 36267
mp 57 36231 36268
intro 36269
= 30044 1
+ 35905 1
+ 18870 5
= 36273 1
= 36273 13
refl 36272
law 36276
subst 36275 35905 0 35909 36277
subst 36274 2 1 18445 36278
mulS 1 0
law 36280
subst 36271 36272 1 36279 36281
gen 36282
mp 54 36270 36283
intro 36284
* 0 208
= 36286 0
imp 49 36287
all 36288
* 0 0
= 36290 0
ind 49
mul0 0
law 36293
mp 36291 36292 36294
* 0 6
= 36296 1
+ 48 0
+ 3135 0
= 36299 1
add0 48
law 36301
subst 36300 48 0 3837 36302
mulS 0 1
law 36304
subst 36297 36298 0 36303 36305
intro 36306
gen 36307
mp 36289 36295 36308
mp 50 36285 36309
intro 36310
= 128 25
imp 36312 13956
= 143 8
imp 36314 16446
all 36315
spec 40 17 3837
spec 36316 5 36317
spec 36313 1 36318
= 150 1
= 19731 1
spec 14 5 21708
subst 36321 13 8 36322 3837
subst 36320 42 8 36323 19765
mp 36 36319 36324
intro 36325
gen 36326
gen 36327
gen 36328
mp 47 36311 36329
intro 36330
+ 17 208
= 36332 34918
imp 36333 37
imp 38 36334
all 36335
= 19301 13866
imp 36337 119
ind 38
subst 35873 13866 1 21717 3837
subst 2232 19301 1 36340 35161
intro 36341
mp 36338 36339 36342
= 35197 9
inj 25 8
law 36345
+ 127 6
= 36347 1
subst 36348 34918 9 34936 3837
= 1 36347
addS 17 1
law 36351
refl 36332
law 36353
subst 36350 36332 35197 36352 36354
subst 35200 36332 9 36349 36355
mp 36344 36346 36356
mp 36 3837 36357
intro 36358
intro 36359
gen 36360
mp 36336 36343 36361
gen 36362
gen 36363
mp 41 36331 36364
intro 36365
+ 127 18
= 36367 1
+ 2914 5
= 36369 1
+ 20161 1
+ 20275 1
= 36372 30686
spec 29952 17 29953
spec 36373 1 36374
= 36369 13
spec 19763 5 19764
refl 19
law 36378
subst 36376 18 20161 36377 36379
subst 36370 36371 31 36375 36380
= 1 36369
+ 2914 1
= 36383 30685
spec 25370 5 25371
spec 36384 1 36385
subst 36382 19 20 36386 36379
subst 36368 19 31 36381 36387
gen 36388
gen 36389
gen 36390
mp 35 36366 36391
intro 36392
+ 17 13
+ 150 17
= 1 36395
spec 25370 1 25371
spec 29951 5 36397
refl 26
law 36399
subst 36396 26 36394 36398 36400
= 36367 128
refl 20
law 36403
subst 36402 8 13 20183 36404
subst 36368 36394 26 36401 36405
subst 36370 20 26 36406 36386
gen 36407
gen 36408
gen 36409
mp 30 36393 36410
intro 36411
+ 18 208
+ 17 34918
= 36413 36414
imp 21 36415
all 36416
+ 8 0
+ 5 13866
= 36418 36419
ind 21
+ 18 0
= 36422 1
= 18 25
= 1 19301
refl 13866
law 36426
subst 36425 13866 1 21717 36427
refl 8
law 36429
subst 36424 1 13866 36428 36430
add0 8
law 36432
subst 36423 8 36419 36431 36433
mp 36420 36421 36434
+ 2914 6
= 36436 1
s 19
s 36369
= 36439 1
s 20
s 36367
= 36442 1
+ 17 9
+ 127 34931
= 36445 128
refl 36444
law 36447
subst 36446 9 34918 34939 36448
= 1 36445
addS 17 8
law 36451
subst 36450 36444 36441 36452 36448
subst 36443 36444 36414 36449 36453
= 36439 208
refl 36438
law 36456
subst 36455 19 20 3837 36457
subst 36440 36441 36414 36454 36458
addS 18 1
law 36460
subst 36437 36438 36414 36459 36461
intro 36462
gen 36463
mp 36417 36435 36464
gen 36465
gen 36466
mp 24 36412 36467
intro 36468
= 34918 32405
imp 14 36470
all 36471
= 13866 2
ind 14
= 1 20217
refl 2
law 36476
subst 36475 2 1 18445 36477
subst 35871 1 2 36478 21717
mp 36473 36474 36479
s 13
= 1 32408
spec 11 1 3837
spec 10 5 36483
subst 36482 32405 36481 36484 32453
= 34931 208
refl 9
law 36487
subst 36486 8 13 3837 36488
subst 34932 36481 32405 36485 36489
subst 35157 9 32405 36490 34936
intro 36491
gen 36492
mp 36472 36480 36493
gen 36494
mp 16 36469 36495
intro 36496
+ 6 208
s 34918
= 36498 36499
imp 10 36500
all 36501
+ 208 0
= 36503 21713
ind 10
+ 6 0
= 36506 1
subst 35103 1 13866 36428 35122
add0 208
law 36509
subst 36507 208 21713 36508 36510
mp 36504 36505 36511
+ 183 6
= 36513 1
s 7
s 32411
= 36516 1
s 9
s 34931
= 36519 208
refl 36518
law 36521
subst 36520 9 34918 34939 36522
= 36516 208
refl 36515
law 36525
subst 36524 7 9 3837 36526
subst 36517 36518 36499 36523 36527
addS 6 1
law 36529
subst 36514 36515 36499 36528 36530
intro 36531
gen 36532
mp 36502 36512 36533
gen 36534
mp 12 36497 36535
intro 36536
+ 0 208
= 36538 208
imp 3 36539
all 36540
+ 0 0
= 36542 0
ind 3
add0 0
law 36545
mp 36543 36544 36546
+ 0 6
= 36548 1
s 2
s 20217
= 36551 208
refl 36550
law 36553
subst 36552 2 1 3837 36554
addS 0 1
law 36556
subst 36549 36550 208 36555 36557
intro 36558
gen 36559
mp 36541 36547 36560
mp 4 36537 36561"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n7 : Nat, ((n1 = ((n7 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n7 : Nat, ((n1 = ((n7 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ n7) * n2))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = n9) → False)) → False) → (((((∀ n10 : Nat, (((n8 * n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) * n11) = n10) → False)) → False) → (((∀ n11 : Nat, (((n8 * n11) = n10) → False)) → False) → ((∀ n11 : Nat, (((n9 * n11) = n10) → False)) → False)))) → False)) → False) → False)) → False))))))) → ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n3 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n7 + n8) = n3) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (n7 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n4 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n4) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = n5)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n7 : Nat, (n1 = ((n7 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n7 : Nat, (n1 = ((n7 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ n7) * n2))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n7) * n10) = n9)) ∧ ((∃ n10 : Nat, ((n8 * n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) * n11) = n10)) → ((∃ n11 : Nat, ((n8 * n11) = n10)) → (∃ n11 : Nat, ((n9 * n11) = n10))))))))))))) → ((((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n3 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, ((n7 + n8) = n3)) ∧ (∃ n8 : Nat, (((Nat.succ n3) + n8) = (n7 * n0)))))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n4 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n4))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n4 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n6 = n5))))))))))))))) :=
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
