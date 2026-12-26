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
v n5
= 85 86
imp 87 10
all 88
imp 89 10
= 0 82
imp 91 10
+ 86 2
= 93 83
imp 94 10
all 95
imp 96 10
= 14 82
imp 97 98
imp 91 98
* 83 6
s 101
= 85 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 83
= 14 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 25 40
imp 116 10
all 117
imp 118 10
v n10
* 6 120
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
imp 119 140
all 141
all 142
s 26
* 144 6
s 145
= 3 146
imp 147 10
all 148
imp 149 10
* 2 146
+ 151 0
= 14 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 150 157
imp 158 10
imp 159 10
imp 143 160
imp 161 10
imp 162 10
imp 115 163
imp 164 10
imp 165 10
all 166
imp 167 10
imp 168 10
all 169
imp 170 10
* 2 14
= 172 4
imp 173 10
imp 171 174
imp 175 10
imp 176 10
all 177
imp 178 10
* 86 2
= 180 14
imp 181 10
all 182
imp 183 10
imp 184 10
imp 92 185
imp 90 186
imp 187 10
imp 179 188
imp 189 10
imp 190 10
imp 100 191
imp 192 10
imp 193 10
imp 99 194
imp 195 10
= 25 33
imp 197 10
all 198
imp 199 10
v n9
* 6 201
s 202
+ 203 2
= 204 126
imp 205 10
all 206
imp 207 10
+ 131 202
= 4 209
imp 210 10
all 211
imp 212 10
imp 213 10
imp 208 214
imp 215 10
imp 64 216
imp 200 217
all 218
all 219
s 86
* 221 6
s 222
= 3 223
imp 224 10
all 225
imp 226 10
* 2 223
+ 228 0
= 14 229
imp 230 10
all 231
imp 232 10
imp 233 10
imp 227 234
imp 235 10
imp 236 10
imp 220 237
imp 238 10
imp 239 10
imp 115 240
imp 241 10
imp 242 10
all 243
imp 244 10
imp 245 10
all 246
imp 247 10
* 6 2
= 249 0
imp 185 10
imp 250 251
imp 252 10
imp 248 253
imp 196 254
imp 92 255
imp 90 256
all 257
all 258
all 259
all 260
all 261
= 249 4
imp 263 10
all 264
imp 265 10
imp 248 266
imp 196 267
all 268
all 269
all 270
all 271
all 272
= 85 14
imp 274 10
all 275
imp 276 10
= 2 82
imp 278 10
* 4 0
= 280 82
imp 281 98
* 2 6
* 86 4
= 283 284
imp 285 10
imp 171 286
imp 287 10
imp 288 10
all 289
imp 290 10
imp 281 10
= 180 6
imp 293 10
all 294
imp 295 10
imp 296 10
imp 292 297
imp 90 298
imp 299 10
imp 291 300
imp 301 10
imp 302 10
imp 282 303
imp 304 10
imp 305 10
imp 99 306
imp 307 10
imp 308 10
all 309
imp 310 10
= 6 82
imp 97 312
imp 91 312
imp 200 140
all 315
all 316
imp 317 237
imp 318 10
imp 319 10
imp 115 320
imp 321 10
imp 322 10
all 323
imp 324 10
imp 325 10
all 326
imp 327 10
= 283 4
imp 329 10
imp 328 330
imp 331 10
imp 332 10
all 333
imp 334 10
imp 92 297
imp 90 336
imp 337 10
imp 335 338
imp 339 10
imp 340 10
imp 314 341
imp 342 10
imp 343 10
imp 313 344
imp 345 10
imp 346 10
all 347
imp 348 10
+ 2 83
= 6 350
imp 349 351
imp 311 352
all 353
all 354
imp 97 278
imp 281 278
imp 30 140
all 358
all 359
imp 23 10
imp 360 361
imp 362 10
imp 363 10
imp 115 364
imp 365 10
imp 366 10
all 367
imp 368 10
imp 369 10
all 370
imp 371 10
* 2 0
= 373 284
imp 374 10
imp 372 375
imp 376 10
imp 377 10
all 378
imp 379 10
= 180 0
imp 381 10
all 382
imp 383 10
imp 384 10
imp 292 385
imp 90 386
imp 387 10
imp 380 388
imp 389 10
imp 390 10
imp 357 391
imp 392 10
imp 393 10
imp 356 394
imp 395 10
imp 396 10
all 397
imp 398 10
imp 91 278
imp 372 174
imp 401 10
imp 402 10
all 403
imp 404 10
imp 405 188
imp 406 10
imp 407 10
imp 400 408
imp 409 10
imp 410 10
imp 356 411
imp 412 10
imp 413 10
all 414
imp 415 10
= 6 2
imp 416 417
imp 399 418
all 419
all 420
imp 421 10
imp 355 422
imp 423 10
imp 279 424
imp 277 425
all 426
all 427
= 373 4
imp 429 10
imp 372 430
imp 431 10
imp 432 10
all 433
imp 434 10
imp 92 385
imp 90 436
imp 437 10
imp 435 438
imp 439 10
imp 440 10
imp 400 441
imp 442 10
imp 443 10
imp 356 444
imp 445 10
imp 446 10
all 447
imp 448 10
imp 449 418
all 450
all 451
all 452
all 453
= 14 83
imp 455 10
imp 312 10
* 6 40
s 458
+ 459 2
= 460 126
imp 461 10
all 462
imp 463 10
+ 131 458
= 4 465
imp 466 10
all 467
imp 468 10
imp 469 10
imp 464 470
imp 471 10
imp 64 472
imp 30 473
all 474
all 475
imp 476 361
imp 477 10
imp 478 10
imp 115 479
imp 480 10
imp 481 10
all 482
imp 483 10
imp 484 10
all 485
imp 486 10
imp 250 10
all 488
imp 489 10
imp 487 490
all 491
+ 14 2
= 493 6
imp 494 10
all 495
imp 496 10
imp 349 497
all 498
imp 492 499
imp 457 500
imp 456 501
all 502
all 503
all 504
imp 505 10
imp 454 506
imp 507 10
imp 508 10
imp 428 509
imp 510 10
imp 511 10
imp 273 512
imp 513 10
imp 514 10
imp 262 515
imp 516 10
imp 517 10
imp 81 518
imp 519 10"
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 51 1
= 236 6
imp 237 89
all 238
imp 239 89
all 240
= 236 17
imp 242 89
all 243
imp 244 89
= 236 5
imp 246 89
all 247
imp 248 89
= 236 69
imp 250 89
all 251
imp 252 89
imp 249 253
imp 245 254
all 255
all 256
* 117 1
= 258 17
imp 259 89
all 260
imp 261 89
= 258 69
imp 263 89
all 264
imp 265 89
imp 262 266
all 267
all 268
all 269
imp 178 113
all 271
all 272
= 25 69
imp 274 89
all 275
imp 276 89
imp 249 277
all 278
all 279
= 8 117
imp 281 89
all 282
imp 283 89
= 59 17
imp 285 89
all 286
imp 287 89
imp 284 288
imp 249 289
all 290
imp 126 89
imp 291 292
imp 293 89
imp 294 89
imp 249 295
imp 296 89
imp 297 89
all 298
imp 299 89
all 300
all 301
s 117
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 17
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
imp 316 89
all 317
imp 318 89
all 319
all 320
* 173 117
s 322
= 7 323
imp 324 89
all 325
imp 326 89
* 323 1
+ 328 5
= 329 132
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
* 1 323
+ 337 5
= 132 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 327 343
imp 344 89
imp 336 345
all 346
all 347
all 348
all 349
imp 345 89
all 351
imp 352 89
all 353
all 354
all 355
imp 249 202
all 357
* 5 5
* 5 359
s 360
= 58 361
imp 362 89
all 363
imp 364 89
imp 249 365
all 366
* 117 17
* 368 59
* 153 70
= 369 370
all 371
all 372
all 373
all 374
= 236 132
imp 376 89
all 377
imp 378 89
= 8 132
imp 380 89
all 381
imp 382 89
v n5
= 59 384
imp 385 89
all 386
imp 387 89
imp 383 388
imp 249 389
all 390
= 25 117
imp 392 89
all 393
imp 394 89
= 7 17
imp 396 89
all 397
imp 398 89
* 173 384
s 400
* 401 5
* 303 384
s 403
* 404 1
s 405
= 402 406
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 399 413
imp 395 414
imp 391 415
imp 379 416
all 417
all 418
all 419
all 420
s 70
* 5 422
+ 423 1
* 17 424
s 425
s 69
* 427 422
= 426 428
all 429
all 430
all 431
= 59 117
imp 433 89
all 434
imp 435 89
imp 209 436
imp 249 437
all 438
= 7 117
imp 440 89
all 441
imp 442 89
* 6 132
s 444
* 445 1
* 303 132
s 447
* 448 17
s 449
= 446 450
imp 451 89
all 452
imp 453 89
imp 443 454
all 455
imp 456 89
all 457
imp 458 89
imp 439 459
imp 245 460
all 461
all 462
s 308
+ 368 5
* 464 465
+ 17 466
* 1 465
+ 468 17
* 469 303
+ 470 5
= 467 471
all 472
all 473
all 474
all 475
= 174 448
imp 477 89
all 478
imp 479 89
* 1 448
+ 481 17
= 384 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
* 448 1
= 490 5
imp 491 89
all 492
imp 493 89
+ 384 5
= 495 482
imp 496 89
all 497
imp 498 89
imp 499 89
imp 480 500
imp 501 89
imp 494 502
imp 489 503
all 504
all 505
all 506
all 507
all 508
= 236 117
imp 510 89
all 511
imp 512 89
= 59 132
imp 514 89
all 515
imp 516 89
imp 284 517
imp 249 518
all 519
= 5 482
imp 521 89
all 522
imp 523 89
imp 524 89
imp 480 525
imp 526 89
= 174 384
imp 528 89
all 529
imp 530 89
v n6
* 173 532
s 533
= 7 534
imp 535 89
all 536
imp 537 89
v n7
* 1 534
+ 540 5
= 539 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 538 546
imp 547 89
= 117 541
imp 549 89
all 550
imp 551 89
imp 552 89
imp 538 553
imp 554 89
imp 548 555
imp 531 556
all 557
all 558
imp 559 89
imp 527 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 284 565
imp 520 566
imp 513 567
all 568
all 569
all 570
all 571
imp 345 383
all 573
all 574
all 575
all 576
imp 205 399
all 578
all 579
s 132
+ 581 1
s 384
= 582 583
imp 584 89
all 585
imp 586 89
* 581 5
+ 588 117
= 589 384
* 581 1
+ 591 17
= 592 384
imp 593 209
imp 590 594
imp 587 595
all 596
all 597
all 598
all 599
all 600
all 601
= 174 303
imp 603 89
all 604
imp 605 89
+ 308 17
= 607 132
imp 608 89
all 609
imp 610 89
imp 611 89
imp 606 612
imp 613 89
= 309 132
imp 615 89
all 616
imp 617 89
imp 618 89
imp 307 619
imp 620 89
imp 621 109
imp 614 622
all 623
all 624
all 625
all 626
imp 345 336
all 628
all 629
all 630
all 631
= 7 448
imp 633 89
all 634
imp 635 89
+ 481 5
= 384 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
imp 644 109
imp 489 645
all 646
all 647
all 648
all 649
all 650
= 133 5
imp 652 89
all 653
imp 654 89
* 173 132
s 656
= 7 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 5
= 117 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
imp 548 670
imp 531 671
all 672
all 673
imp 674 89
all 675
imp 676 89
imp 655 677
imp 291 678
imp 249 679
all 680
all 681
all 682
all 683
+ 303 1
s 588
= 685 686
imp 687 89
all 688
imp 689 89
* 1 686
+ 691 117
= 17 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
= 174 532
imp 700 89
all 701
imp 702 89
* 173 539
s 704
= 7 705
imp 706 89
all 707
imp 708 89
v n8
* 1 705
+ 711 5
= 710 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 709 717
imp 718 89
imp 719 345
imp 703 720
all 721
all 722
imp 723 89
imp 699 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
all 732
all 733
all 734
all 735
s 51
+ 737 1
* 51 5
s 739
= 738 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 51
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 174 0
imp 754 89
all 755
imp 756 89
* 5 532
s 758
+ 759 1
s 173
* 761 117
s 762
= 760 763
imp 764 89
all 765
imp 766 89
* 1 763
+ 768 758
= 132 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 767 774
imp 775 89
imp 345 776
imp 757 777
all 778
all 779
= 685 740
imp 781 89
all 782
imp 783 89
+ 745 117
= 17 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 784 790
imp 791 89
imp 792 89
imp 780 793
imp 794 89
imp 795 89
imp 753 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
= 1 51
imp 804 805
all 806
all 807
s 532
= 174 809
imp 810 89
all 811
imp 812 89
* 5 539
s 814
+ 815 1
= 816 763
imp 817 89
all 818
imp 819 89
+ 768 814
= 132 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 820 826
imp 827 89
imp 345 828
imp 813 829
all 830
all 831
s 581
* 833 5
s 834
= 685 835
imp 836 89
all 837
imp 838 89
* 1 835
+ 840 117
= 17 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 839 846
imp 847 89
imp 848 89
imp 832 849
imp 850 89
imp 851 89
imp 753 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
= 174 539
imp 861 89
all 862
imp 863 89
* 5 710
s 865
+ 866 1
= 867 763
imp 868 89
all 869
imp 870 89
+ 768 865
= 132 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 871 877
imp 878 89
imp 345 879
imp 864 880
all 881
all 882
* 583 5
s 884
= 685 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 117
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
imp 898 89
imp 883 899
imp 900 89
imp 901 89
imp 753 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
* 1 117
= 5 911
imp 912 89
imp 910 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 860 918
all 919
all 920
all 921
= 582 885
imp 923 89
all 924
imp 925 89
+ 890 132
= 17 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 926 932
imp 933 89
imp 934 89
imp 883 935
imp 936 89
imp 937 89
imp 753 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 910 109
imp 946 947
all 948
all 949
all 950
all 951
+ 384 1
= 953 51
imp 954 89
all 955
imp 956 89
= 17 0
imp 957 958
= 117 0
imp 960 958
= 174 710
imp 962 89
all 963
imp 964 89
v n10
* 5 966
s 967
+ 968 1
= 969 763
imp 970 89
all 971
imp 972 89
+ 768 967
= 132 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 973 979
imp 980 89
imp 345 981
imp 965 982
all 983
all 984
* 809 5
s 986
= 685 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 117
= 17 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
imp 1000 89
imp 985 1001
imp 1002 89
imp 1003 89
imp 753 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
* 1 17
= 1013 132
imp 1014 89
imp 1012 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
= 738 384
imp 1021 89
all 1022
imp 1023 89
imp 960 89
* 384 1
= 1026 17
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1024 1032
imp 1033 89
imp 1020 1034
imp 1035 89
imp 1036 89
imp 961 1037
imp 1038 89
imp 1039 89
imp 959 1040
imp 1041 89
v n9
* 5 1043
s 1044
+ 1045 1
= 1046 763
imp 1047 89
all 1048
imp 1049 89
+ 768 1044
= 132 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 345 1058
imp 864 1059
all 1060
all 1061
imp 1062 899
imp 1063 89
imp 1064 89
imp 753 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
= 64 117
imp 1073 1074
imp 1042 1075
all 1076
all 1077
all 1078
all 1079
all 1080
= 133 51
imp 1082 89
all 1083
imp 1084 89
= 5 0
imp 1085 1086
imp 958 1086
imp 1074 89
imp 1073 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
= 738 132
imp 1095 89
all 1096
imp 1097 89
imp 958 89
* 132 1
= 1100 5
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1098 1106
imp 1107 89
imp 1094 1108
imp 1109 89
imp 1110 89
imp 1088 1111
imp 1112 89
imp 1113 89
imp 1087 1114
imp 1115 89
imp 1116 1107
all 1117
all 1118
all 1119
all 1120
imp 1031 89
imp 433 1122
imp 1123 89
imp 1073 1124
imp 1042 1125
imp 1025 1126
imp 1024 1127
all 1128
all 1129
all 1130
all 1131
all 1132
imp 1073 517
imp 1042 1134
all 1135
all 1136
all 1137
all 1138
all 1139
* 5 384
s 1141
+ 1142 1
= 1143 763
imp 1144 89
all 1145
imp 1146 89
+ 768 1141
= 132 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
imp 345 1155
imp 757 1156
all 1157
all 1158
imp 753 89
imp 1159 1160
imp 1161 89
imp 1162 89
imp 753 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
all 1171
* 173 710
s 1173
= 7 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 5
= 1043 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 548
imp 531 1188
all 1189
all 1190
= 174 117
imp 1192 89
all 1193
imp 1194 89
= 384 663
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 661 1200
imp 1201 89
imp 1202 548
imp 1195 1203
imp 1191 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
imp 703 829
all 1213
all 1214
imp 699 89
imp 1215 1216
imp 1217 89
imp 1218 89
imp 753 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
* 117 384
s 1228
+ 1229 1
= 1230 835
imp 1231 89
all 1232
imp 1233 89
+ 840 1228
= 17 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1234 1240
imp 1241 89
imp 1242 89
imp 832 1243
imp 1244 89
imp 1245 89
imp 753 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1227 1254
all 1255
all 1256
all 1257
imp 1227 89
all 1259
imp 1260 89
all 1261
all 1262
= 70 5
imp 1264 89
all 1265
imp 1266 89
= 258 5
imp 1268 89
all 1269
imp 1270 89
imp 1267 1271
imp 262 1272
all 1273
all 1274
all 1275
imp 703 1059
all 1277
all 1278
imp 1279 1216
imp 1280 89
imp 1281 89
imp 753 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
+ 710 532
= 174 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 1059
all 1296
all 1297
* 384 117
s 1299
+ 1300 1
+ 532 132
s 1302
* 1303 5
s 1304
= 1301 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 1299
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
imp 1318 89
imp 1298 1319
imp 1320 89
imp 1321 89
imp 753 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1290 1330
all 1331
all 1332
imp 1227 1333
all 1334
all 1335
all 1336
imp 965 1059
all 1338
all 1339
= 582 987
imp 1341 89
all 1342
imp 1343 89
+ 992 132
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1344 1350
imp 1351 89
imp 1352 89
imp 1340 1353
imp 1354 89
imp 1355 89
imp 753 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1073 1267
imp 1364 1365
imp 137 1366
all 1367
all 1368
all 1369
all 1370
all 1371
* 368 1
= 1373 153
imp 1374 89
all 1375
imp 1376 89
imp 1377 1267
imp 1099 1378
all 1379
all 1380
all 1381
imp 864 982
all 1383
all 1384
imp 1385 899
imp 1386 89
imp 1387 89
imp 753 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 1074
all 1397
= 1026 5
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
= 174 1043
imp 1404 89
all 1405
imp 1406 89
imp 1407 982
all 1408
all 1409
s 539
* 1411 5
s 1412
= 685 1413
imp 1414 89
all 1415
imp 1416 89
* 1 1413
+ 1418 117
= 17 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1417 1424
imp 1425 89
imp 1426 89
imp 1410 1427
imp 1428 89
imp 1429 89
imp 753 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 517
all 1439
= 133 17
imp 1441 89
all 1442
imp 1443 89
imp 1440 1444
imp 1444 1440
imp 1446 89
imp 1445 1447
imp 1448 89
imp 1403 1449
imp 1398 1450
imp 1099 1451
imp 1024 1452
all 1453
all 1454
all 1455
all 1456
all 1457
all 1075
imp 1116 1459
all 1460
all 1461
all 1462
all 1463
all 1134
imp 1116 1465
all 1466
all 1467
all 1468
all 1469
= 118 51
imp 1471 89
all 1472
imp 1473 89
imp 1474 1086
= 0 0
imp 1476 1086
= 64 0
imp 1478 89
imp 910 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
= 738 117
imp 1485 89
all 1486
imp 1487 89
imp 1476 89
imp 1271 89
imp 1489 1490
imp 1488 1491
imp 1492 89
imp 1484 1493
imp 1494 89
imp 1495 89
imp 1477 1496
imp 1497 89
imp 1498 89
imp 1475 1499
imp 1500 89
imp 1501 1086
all 1502
all 1503
all 1504
imp 1116 1087
all 1506
all 1507
all 1508
all 1509
+ 532 1
= 1511 51
imp 1512 89
all 1513
imp 1514 89
imp 1515 960
= 132 0
imp 1517 960
v n11
* 5 1519
s 1520
+ 1521 1
= 1522 763
imp 1523 89
all 1524
imp 1525 89
+ 768 1520
= 132 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1526 1532
imp 1533 89
imp 345 1534
imp 1407 1535
all 1536
all 1537
imp 1538 1427
imp 1539 89
imp 1540 89
imp 753 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
= 911 384
imp 1550 89
imp 1549 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
= 738 532
imp 1557 89
all 1558
imp 1559 89
imp 1517 89
* 532 1
= 1562 117
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1560 1568
imp 1569 89
imp 1556 1570
imp 1571 89
imp 1572 89
imp 1518 1573
imp 1574 89
imp 1575 89
imp 1516 1576
imp 1577 89
imp 1515 1086
imp 1517 1086
imp 864 1535
all 1581
all 1582
imp 1583 899
imp 1584 89
imp 1585 89
imp 753 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
= 64 384
imp 1595 89
imp 1594 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
= 1562 5
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1561 1606
imp 1560 1607
imp 1608 89
imp 1601 1609
imp 1610 89
imp 1611 89
imp 1580 1612
imp 1613 89
imp 1614 89
imp 1579 1615
imp 1616 89
= 117 5
imp 1617 1618
imp 1578 1619
all 1620
all 1621
all 1622
all 1623
all 1624
all 1625
imp 1617 89
all 1627
imp 1628 89
= 1 17
imp 1629 1630
all 1631
imp 1116 1632
all 1633
all 1634
all 1635
all 1636
imp 1227 249
all 1638
all 1639
imp 249 1640
all 1641
imp 703 982
all 1643
all 1644
imp 1645 1216
imp 1646 89
imp 1647 89
imp 753 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
= 140 0
imp 1515 1657
* 1 132
= 1659 0
imp 1660 1657
+ 1043 539
= 174 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 1535
all 1667
all 1668
+ 539 384
s 1670
* 1671 5
s 1672
= 685 1673
imp 1674 89
all 1675
imp 1676 89
* 1 1673
+ 1678 117
= 17 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1677 1684
imp 1685 89
imp 1686 89
imp 1669 1687
imp 1688 89
imp 1689 89
imp 753 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
= 911 1141
imp 1699 89
imp 1698 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1660 89
imp 1706 1567
imp 1560 1707
imp 1708 89
imp 1705 1709
imp 1710 89
imp 1711 89
imp 1661 1712
imp 1713 89
imp 1714 89
imp 1658 1715
imp 1716 89
imp 1656 1717
imp 1578 1718
imp 1561 1719
imp 1560 1720
all 1721
all 1722
all 1723
all 1724
all 1725
all 1726
imp 1086 89
+ 583 1
= 1729 987
imp 1730 89
all 1731
imp 1732 89
+ 992 384
= 17 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1733 1739
imp 1740 89
imp 1741 89
imp 985 1742
imp 1743 89
imp 1744 89
imp 753 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
+ 539 1
= 1754 51
imp 1755 89
all 1756
imp 1757 89
imp 1758 958
= 1228 0
imp 1760 958
v n12
* 5 1762
s 1763
+ 1764 1
= 1765 763
imp 1766 89
all 1767
imp 1768 89
+ 768 1763
= 132 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 345 1777
imp 965 1778
all 1779
all 1780
imp 1781 1001
imp 1782 89
imp 1783 89
imp 753 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
* 132 532
= 64 1793
imp 1794 89
imp 1792 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 738 539
imp 1801 89
all 1802
imp 1803 89
imp 1760 89
* 539 1
= 1806 5
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1804 1812
imp 1813 89
imp 1800 1814
imp 1815 89
imp 1816 89
imp 1761 1817
imp 1818 89
imp 1819 89
imp 1759 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1758 1086
= 384 0
imp 1827 1086
imp 864 1778
all 1829
all 1830
imp 1831 899
imp 1832 89
imp 1833 89
imp 753 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
= 64 532
imp 1843 89
imp 1842 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1827 89
imp 1850 1811
imp 1804 1851
imp 1852 89
imp 1849 1853
imp 1854 89
imp 1855 89
imp 1828 1856
imp 1857 89
imp 1858 89
imp 1826 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
+ 1 117
= 5 1865
imp 1864 1866
imp 1825 1867
imp 1753 1868
all 1869
all 1870
all 1871
imp 1728 1872
imp 1488 1873
all 1874
all 1875
all 1876
= 174 51
imp 1878 89
all 1879
imp 1880 89
imp 1881 1156
all 1882
all 1883
* 737 5
s 1885
= 685 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 117
= 17 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
imp 1899 89
imp 1884 1900
imp 1901 89
imp 1902 89
imp 753 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
all 1911
= 738 17
imp 1913 89
all 1914
imp 1915 89
* 132 117
= 1917 0
imp 1918 958
* 384 132
= 64 1920
imp 1921 89
imp 1012 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1918 89
imp 1928 1403
imp 1024 1929
imp 1930 89
imp 1927 1931
imp 1932 89
imp 1933 89
imp 1919 1934
imp 1935 89
imp 1936 89
imp 959 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 957 1086
imp 960 1086
= 64 132
imp 1945 89
imp 1396 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1025 1403
imp 1024 1952
imp 1953 89
imp 1951 1954
imp 1955 89
imp 1956 89
imp 1944 1957
imp 1958 89
imp 1959 89
imp 1943 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
+ 1 51
= 5 1966
imp 1965 1967
imp 1942 1968
all 1969
all 1970
imp 197 1971
imp 1916 1972
all 1973
all 1974
imp 1073 249
imp 1042 1976
all 1977
all 1978
all 1979
all 1980
all 1981
= 17 1
imp 1617 1983
imp 1578 1984
all 1985
all 1986
all 1987
all 1988
all 1989
all 1990
imp 1515 196
imp 1517 196
imp 703 1535
all 1994
all 1995
imp 1996 1216
imp 1997 89
imp 1998 89
imp 753 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 1013 384
imp 2008 89
imp 2007 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
= 1562 17
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 1561 2019
imp 1560 2020
imp 2021 89
imp 2014 2022
imp 2023 89
imp 2024 89
imp 1993 2025
imp 2026 89
imp 2027 89
imp 1992 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
= 1 5
imp 2033 2034
all 2035
imp 1116 2036
all 2037
all 2038
all 2039
all 2040
imp 1086 1630
imp 1116 2042
all 2043
all 2044
all 2045
all 2046
imp 1474 196
imp 1476 196
imp 703 880
all 2050
all 2051
imp 2052 1216
imp 2053 89
imp 2054 89
imp 753 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
= 1013 0
imp 2064 89
imp 2063 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 262 89
imp 1489 2071
imp 1488 2072
imp 2073 89
imp 2070 2074
imp 2075 89
imp 2076 89
imp 2049 2077
imp 2078 89
imp 2079 89
imp 2048 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 196
all 2086
all 2087
= 25 51
imp 2089 89
all 2090
imp 2091 89
imp 1085 196
imp 958 196
= 1013 117
imp 2095 89
imp 1290 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
= 1100 17
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 1099 2106
imp 1098 2107
imp 2108 89
imp 2101 2109
imp 2110 89
imp 2111 89
imp 2094 2112
imp 2113 89
imp 2114 89
imp 2093 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 2034
all 2121
imp 2092 2122
all 2123
all 2124
* 5 51
s 2126
+ 2127 1
= 2128 763
imp 2129 89
all 2130
imp 2131 89
+ 768 2126
= 132 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 345 2140
imp 531 2141
all 2142
all 2143
* 303 5
s 2145
= 738 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 51
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
imp 2144 2160
imp 2161 89
imp 2162 89
imp 753 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
all 2171
imp 1758 196
imp 1760 196
imp 703 1778
all 2175
all 2176
imp 2177 1216
imp 2178 89
imp 2179 89
imp 753 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
= 911 1793
imp 2189 89
imp 2188 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 1806 117
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 1805 2200
imp 1804 2201
imp 2202 89
imp 2195 2203
imp 2204 89
imp 2205 89
imp 2174 2206
imp 2207 89
imp 2208 89
imp 2173 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 1827 196
= 1013 532
imp 2216 89
imp 2188 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
= 1806 17
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 1850 2227
imp 1804 2228
imp 2229 89
imp 2222 2230
imp 2231 89
imp 2232 89
imp 2215 2233
imp 2234 89
imp 2235 89
imp 2173 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 109
imp 2214 2242
imp 1753 2243
all 2244
all 2245
all 2246
imp 1099 2247
all 2248
all 2249
all 2250
imp 957 196
imp 1918 196
= 911 1920
imp 2254 89
imp 1656 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
= 1026 117
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 1928 2265
imp 1024 2266
imp 2267 89
imp 2260 2268
imp 2269 89
imp 2270 89
imp 2253 2271
imp 2272 89
imp 2273 89
imp 2252 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 960 196
imp 1656 1015
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 1034
imp 2286 89
imp 2287 89
imp 2280 2288
imp 2289 89
imp 2290 89
imp 2252 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 109
imp 2279 2297
all 2298
all 2299
imp 1728 2300
all 2301
all 2302
imp 2300 89
imp 1971 2304
imp 2305 89
imp 197 2306
imp 1916 2307
all 2308
all 2309
imp 1290 1551
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
= 1100 117
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 1561 2320
imp 1098 2321
imp 2322 89
imp 2315 2323
imp 2324 89
imp 2325 89
imp 1993 2326
imp 2327 89
imp 2328 89
imp 2093 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 1290 2009
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 1561 2106
imp 1098 2340
imp 2341 89
imp 2339 2342
imp 2343 89
imp 2344 89
imp 1993 2345
imp 2346 89
imp 2347 89
imp 2093 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 109
imp 2334 2354
all 2355
all 2356
all 2357
all 2358
= 911 132
imp 2360 89
imp 1656 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 1025 2265
imp 1024 2367
imp 2368 89
imp 2366 2369
imp 2370 89
imp 2371 89
imp 2280 2372
imp 2373 89
imp 2374 89
imp 2252 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 2297
all 2381
all 2382
all 2383
all 2384
= 582 117
imp 2386 89
all 2387
imp 2388 89
s 151
+ 2390 1
= 2391 153
imp 2392 89
all 2393
imp 2394 89
imp 113 2395
imp 245 2396
imp 2389 2397
all 2398
all 2399
all 2400
all 2401
imp 1116 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
all 2408
all 2409
imp 910 288
all 2411
imp 1396 1089
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 1099 1403
imp 1024 2418
imp 2419 89
imp 2417 2420
imp 2421 89
imp 2422 89
imp 1088 2423
imp 2424 89
imp 2425 89
imp 1943 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 126
all 2432
imp 2412 2433
imp 2433 2412
imp 2435 89
imp 2434 2436
imp 2437 89
imp 197 2438
imp 1488 2439
all 2440
all 2441
all 2442
= 48 5
imp 2444 89
all 2445
imp 2446 89
imp 2447 196
all 2448
* 5 0
s 2450
+ 2451 1
= 2452 763
imp 2453 89
all 2454
imp 2455 89
+ 768 2450
= 132 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 345 2464
imp 813 2465
all 2466
all 2467
imp 2468 849
imp 2469 89
imp 2470 89
imp 753 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 196
all 2480
all 2481
imp 221 89
all 2483
imp 2484 89
imp 2485 196
all 2486
= 17 51
imp 2488 89
imp 2489 2439
all 2490
all 2491
all 2492
imp 2063 436
all 2494
imp 1965 113
all 2496
imp 2495 2497
imp 1728 2498
imp 2489 2499
all 2500
all 2501
all 2502
imp 2503 89
imp 2385 2504
imp 2505 89
imp 2506 89
imp 2310 2507
imp 2508 89
imp 2509 89
imp 1140 2510
imp 2511 89
imp 2512 89
imp 1133 2513
imp 2514 89
hyp
mp 736 2516 2516
mp 1133 2516 2516
mp 1140 2516 2516
mp 2310 2516 2516
mp 2385 2516 2516
mp 2503 2521 2516
intro 2522
mp 2506 2520 2523
intro 2524
mp 2509 2519 2525
intro 2526
mp 2512 2518 2527
intro 2528
mp 2515 2517 2529
intro 2530
intro 2531
imp 2497 2495
imp 2533 89
imp 2498 2534
= 117 51
imp 2536 89
imp 1073 288
all 2538
imp 1594 1089
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 1099 1606
imp 1560 2545
imp 2546 89
imp 2544 2547
imp 2548 89
imp 2549 89
imp 1088 2550
imp 2551 89
imp 2552 89
imp 1579 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 126
all 2559
imp 2539 2560
imp 2560 2539
imp 2562 89
imp 2561 2563
imp 2564 89
imp 197 2565
imp 2537 2566
= 132 51
imp 2568 89
imp 1396 288
all 2570
imp 1842 1089
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 1099 1811
imp 1804 2577
imp 2578 89
imp 2576 2579
imp 2580 89
imp 2581 89
imp 1088 2582
imp 2583 89
imp 2584 89
imp 1826 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 126
all 2591
imp 2571 2592
imp 2592 2571
imp 2594 89
imp 2593 2595
imp 2596 89
imp 197 2597
imp 2569 2598
all 2599
spec 2492 17 2516
spec 2600 1 2601
spec 2567 5 2602
mp 2489 2603 2516
mp 1728 2604 2516
mp 2498 2516 2516
intro 2606
intro 2607
mp 2535 2605 2608
intro 2609
dne 2610
mp 2495 2611 2516
intro 2612
intro 2613
intro 2614
gen 2615
gen 2616
gen 2617
mp 2503 2532 2618
intro 2619
imp 1340 1001
imp 2621 89
imp 2622 89
imp 753 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 288
all 2632
imp 2558 655
all 2634
imp 2633 2635
imp 2635 2633
imp 2637 89
imp 2636 2638
imp 2639 89
imp 197 2640
imp 1098 2641
imp 1024 2598
all 2643
spec 2442 17 2516
spec 2644 5 2645
spec 2642 1 2646
= 51 17
imp 2648 89
= 51 1
imp 2650 89
= 738 5
imp 2652 89
all 2653
imp 2654 89
imp 2651 2655
imp 249 2656
spec 215 51 2516
spec 2657 17 2658
= 0 17
imp 2660 89
= 2 117
imp 2662 89
all 2663
imp 2664 89
= 0 1
imp 2666 89
imp 2667 249
imp 102 2668
spec 215 0 2516
spec 2669 17 2670
spec 102 17 2516
mp 2665 2671 2672
refl 0
law 2674
subst 196 0 17 2516 2675
mp 958 2516 2676
intro 2677
mp 2661 2673 2678
mp 513 2659 2679
refl 51
law 2681
subst 805 51 17 2516 2682
mp 2488 2516 2683
intro 2684
mp 2649 2680 2685
mp 1488 2647 2686
mp 197 2687 2516
mp 2438 2516 2688
intro 2689
= 17 198
imp 2691 89
all 2692
spec 203 5 2516
mp 1728 2694 2516
imp 2631 89
all 2696
imp 1656 89
all 2698
imp 2699 89
spec 1262 117 2516
spec 2700 17 2701
= 48 117
imp 2703 89
all 2704
imp 2705 89
spec 2448 17 2516
= 174 1411
imp 2708 89
all 2709
imp 2710 89
imp 2711 2465
all 2712
all 2713
s 583
* 2715 5
s 2716
= 685 2717
imp 2718 89
all 2719
imp 2720 89
* 1 2717
+ 2722 117
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2721 2728
imp 2729 89
imp 2730 89
imp 2714 2731
imp 2732 89
imp 2733 89
imp 753 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 196
spec 2481 5 2516
spec 2743 1 2744
imp 2711 1156
all 2746
all 2747
= 582 2717
imp 2749 89
all 2750
imp 2751 89
+ 2722 132
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2759 89
imp 2760 89
imp 2748 2761
imp 2762 89
imp 2763 89
imp 753 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 531 982
all 2773
all 2774
= 582 2146
imp 2776 89
all 2777
imp 2778 89
+ 2151 132
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 89
imp 2775 2788
imp 2789 89
imp 2790 89
imp 753 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
subst 2799 117 6 2516 2516
subst 2772 132 0 2516 2800
mp 2479 2745 2801
spec 1439 1 2516
mp 2631 2803 2516
subst 517 1 0 2802 2804
mp 2706 2707 2805
mp 958 2516 2806
mp 89 2516 2807
intro 2808
gen 2809
mp 2697 2702 2810
intro 2811
dne 2812
mp 89 2516 2813
intro 2814
gen 2815
mp 2693 2695 2816
intro 2817
dne 2818
intro 2819
dne 2820
intro 2821
mp 2434 2516 2822
imp 2431 89
all 2824
imp 2558 89
all 2826
imp 2827 89
spec 2409 17 2516
spec 2828 1 2829
= 133 0
imp 2831 89
all 2832
imp 2833 89
spec 2486 117 2516
= 953 5
imp 2836 89
all 2837
imp 2838 89
imp 1515 958
imp 965 1535
all 2841
all 2842
imp 2843 1001
imp 2844 89
imp 2845 89
imp 753 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 1946
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 1025 1606
imp 1560 2860
imp 2861 89
imp 2859 2862
imp 2863 89
imp 2864 89
imp 961 2865
imp 2866 89
imp 2867 89
imp 2840 2868
imp 2869 89
imp 2870 2840
imp 1842 1596
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 1561 1811
imp 1804 2877
imp 2878 89
imp 2876 2879
imp 2880 89
imp 2881 89
imp 1580 2882
imp 2883 89
imp 2884 89
imp 1826 2885
imp 2886 89
imp 2887 1826
all 2888
+ 710 1
= 2890 51
imp 2891 89
all 2892
imp 2893 89
imp 2894 1086
v n13
* 5 2896
s 2897
+ 2898 1
= 2899 763
imp 2900 89
all 2901
imp 2902 89
+ 768 2897
= 132 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 345 2911
imp 864 2912
all 2913
all 2914
imp 2915 899
imp 2916 89
imp 2917 89
imp 753 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 1089
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
= 738 710
imp 2932 89
all 2933
imp 2934 89
* 710 1
= 2936 5
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 1099 2941
imp 2935 2942
imp 2943 89
imp 2931 2944
imp 2945 89
imp 2946 89
imp 1088 2947
imp 2948 89
imp 2949 89
imp 2895 2950
imp 2951 89
imp 2952 2895
all 2953
all 2954
spec 1509 132 2516
spec 2955 17 2956
spec 2889 5 2957
spec 2871 1 2958
mp 2428 2959 2516
= 8 51
imp 2961 89
all 2962
imp 2963 89
= 1 384
refl 132
law 2966
subst 2965 132 0 2516 2967
spec 102 51 2516
subst 2964 0 132 2968 2969
mp 957 2960 2970
imp 2870 89
all 2972
imp 2973 89
imp 2887 89
all 2975
imp 2976 89
imp 2977 2839
spec 2978 5 2516
spec 2972 1 2516
mp 2428 2980 2516
intro 2981
mp 2974 2979 2982
subst 2839 5 0 2971 2983
mp 2834 2835 2984
mp 960 2516 2985
mp 89 2516 2986
intro 2987
gen 2988
mp 2430 2516 2989
intro 2990
dne 2991
mp 89 2516 2992
intro 2993
gen 2994
mp 2825 2830 2995
intro 2996
dne 2997
intro 2998
dne 2999
intro 3000
mp 2435 2823 3001
intro 3002
mp 2438 2516 3003
intro 3004
= 1 117
refl 17
law 3007
subst 3006 17 0 2516 3008
spec 102 1 2516
subst 209 0 17 3009 3010
intro 3011
gen 3012
intro 3013
mp 2434 2516 3014
imp 757 880
all 3016
all 3017
imp 3018 793
imp 3019 89
imp 3020 89
imp 753 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 757 1059
all 3030
all 3031
imp 3032 793
imp 3033 89
imp 3034 89
imp 753 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 805
spec 807 117 2516
spec 3044 1 3045
imp 531 1059
all 3047
all 3048
imp 3049 2788
imp 3050 89
imp 3051 89
imp 753 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
subst 3060 17 0 2516 2516
mp 3029 3046 3061
refl 1
law 3063
subst 2034 1 51 3062 3064
spec 92 5 2516
subst 436 51 1 3065 3066
intro 3067
gen 3068
intro 3069
mp 2435 3015 3070
intro 3071
mp 2438 2516 3072
intro 3073
mp 1728 3005 3074
intro 3075
dne 3076
mp 2438 2516 3077
intro 3078
mp 1099 2690 3079
intro 3080
dne 3081
intro 3082
intro 3083
gen 3084
gen 3085
gen 3086
mp 2493 2620 3087
intro 3088
spec 219 1 2516
spec 218 0 3090
mp 2485 3091 2516
mp 102 3092 3010
intro 3093
gen 3094
mp 2487 3089 3095
intro 3096
imp 864 2465
all 3098
all 3099
imp 3100 899
imp 3101 89
imp 3102 89
imp 753 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
* 1 0
= 5 3112
imp 3113 89
imp 3111 3114
imp 3115 89
imp 3116 89
all 3117
imp 965 2465
all 3119
all 3120
imp 3121 1001
imp 3122 89
imp 3123 89
imp 753 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 3114
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 2742 3137
imp 3118 89
imp 2479 3139
all 3140
spec 921 0 2516
spec 3141 5 3142
spec 3138 1 3143
mp 2479 3144 2516
mul0 1
law 3146
subst 1983 3112 0 3147 2516
intro 3148
mp 3113 2516 2516
intro 3150
intro 3151
mp 3115 2516 3152
intro 3153
dne 3154
mp 3113 3149 3155
intro 3156
mp 3111 2516 2516
intro 3158
intro 3159
mp 3115 2516 3160
intro 3161
dne 3162
mp 3111 3157 3163
intro 3164
mp 3116 3165 2516
mp 1086 2516 3166
intro 3167
gen 3168
mp 3118 3145 3169
intro 3170
dne 3171
intro 3172
gen 3173
gen 3174
mp 2482 3097 3175
intro 3176
spec 49 1 2516
* 0 5
= 1 3179
refl 48
law 3181
subst 3180 48 5 2516 3182
subst 1983 48 0 3178 3183
mp 1086 2516 3184
intro 3185
gen 3186
mp 2446 2516 3187
intro 3188
dne 3189
intro 3190
gen 3191
mp 2449 3177 3192
intro 3193
imp 2854 1945
all 3195
= 174 966
imp 3197 89
all 3198
imp 3199 89
imp 3200 1535
all 3201
all 3202
s 710
* 3204 5
s 3205
= 685 3206
imp 3207 89
all 3208
imp 3209 89
* 1 3206
+ 3211 117
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3210 3217
imp 3218 89
imp 3219 89
imp 3203 3220
imp 3221 89
imp 3222 89
imp 753 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 388
all 3232
= 953 117
imp 3234 89
all 3235
imp 3236 89
imp 3233 3237
imp 3237 3233
imp 3239 89
imp 3238 3240
imp 3241 89
imp 1606 3242
imp 3196 3243
imp 1025 3244
imp 1560 3245
imp 1842 1595
all 3247
= 174 1519
imp 3249 89
all 3250
imp 3251 89
imp 3252 1778
all 3253
all 3254
s 1043
* 3256 5
s 3257
= 685 3258
imp 3259 89
all 3260
imp 3261 89
* 1 3258
+ 3263 117
= 17 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3262 3269
imp 3270 89
imp 3271 89
imp 3255 3272
imp 3273 89
imp 3274 89
imp 753 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
= 59 532
imp 3284 89
all 3285
imp 3286 89
imp 3283 3287
all 3288
= 1511 17
imp 3290 89
all 3291
imp 3292 89
imp 3289 3293
imp 3293 3289
imp 3295 89
imp 3294 3296
imp 3297 89
imp 1811 3298
imp 3248 3299
imp 1561 3300
imp 1804 3301
all 3302
imp 2926 1074
all 3304
= 174 1762
imp 3306 89
all 3307
imp 3308 89
imp 3309 2912
all 3310
all 3311
s 966
* 3313 5
s 3314
= 685 3315
imp 3316 89
all 3317
imp 3318 89
* 1 3315
+ 3320 117
= 17 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3319 3326
imp 3327 89
imp 3328 89
imp 3312 3329
imp 3330 89
imp 3331 89
imp 753 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 517
all 3341
= 1754 17
imp 3343 89
all 3344
imp 3345 89
imp 3342 3346
imp 3346 3342
imp 3348 89
imp 3347 3349
imp 3350 89
imp 2941 3351
imp 3305 3352
imp 1099 3353
imp 2935 3354
all 3355
all 3356
= 738 1043
imp 3358 89
all 3359
imp 3360 89
v n14
* 5 3362
s 3363
+ 3364 1
= 3365 763
imp 3366 89
all 3367
imp 3368 89
+ 768 3363
= 132 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 345 3377
imp 864 3378
all 3379
all 3380
imp 3381 899
imp 3382 89
imp 3383 89
imp 753 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 1074
all 3393
* 1043 1
= 3395 5
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 1407 3378
all 3401
all 3402
imp 3403 1427
imp 3404 89
imp 3405 89
imp 753 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 517
all 3415
imp 3416 1444
imp 1444 3416
imp 3418 89
imp 3417 3419
imp 3420 89
imp 3400 3421
imp 3394 3422
imp 1099 3423
imp 3361 3424
all 3425
all 3426
all 3427
spec 1457 132 2516
spec 3428 117 3429
spec 3357 17 3430
spec 3303 5 3431
spec 3246 1 3432
mp 1024 3433 2516
mp 1099 3434 2516
imp 2870 3196
imp 2887 3248
all 3437
imp 2952 3305
all 3439
all 3440
spec 1463 132 2516
spec 3441 17 3442
spec 3438 5 3443
spec 3436 1 3444
mp 2428 3445 2516
mp 1398 3435 3446
imp 2870 2861
imp 2887 2878
all 3449
imp 2952 2943
all 3451
all 3452
spec 1120 132 2516
spec 3453 17 3454
spec 3450 5 3455
spec 3448 1 3456
mp 2428 3457 2516
mp 1024 3458 2516
mp 1099 3459 2516
mp 1403 3447 3460
mp 1445 2516 2516
intro 3462
intro 3463
mp 1448 3461 3464
intro 3465
dne 3466
mp 1440 3467 2516
mp 1444 2516 3468
intro 3469
gen 3470
mp 2430 2516 3471
intro 3472
dne 3473
intro 3474
gen 3475
intro 3476
mp 2434 2516 3477
imp 2631 436
all 3479
mp 1446 2516 2516
intro 3481
intro 3482
mp 1448 3461 3483
intro 3484
dne 3485
mp 1444 3486 2983
mp 1440 2516 3487
intro 3488
gen 3489
mp 2430 2516 3490
intro 3491
dne 3492
mp 3480 2516 3493
intro 3494
gen 3495
mp 2825 2830 3496
intro 3497
dne 3498
intro 3499
mp 2435 3478 3500
intro 3501
intro 3502
intro 3503
gen 3504
gen 3505
gen 3506
mp 2443 3194 3507
intro 3508
imp 2825 89
imp 399 3510
all 3511
all 3512
= 7 6
imp 3514 89
all 3515
imp 3516 89
= 7 173
imp 3518 89
all 3519
imp 3520 89
imp 3521 3510
imp 399 2828
all 3523
spec 3524 198 2516
spec 3522 1 3525
spec 97 198 2516
mp 3517 3526 3527
gen 3528
intro 3529
all 3522
imp 3512 3531
all 3532
= 7 0
imp 3534 89
all 3535
imp 3536 89
imp 3537 2408
all 3538
ind 3512
spec 186 1 2516
imp 102 191
imp 757 3542
= 685 17
imp 3544 89
all 3545
imp 3546 89
= 685 5
imp 3548 89
all 3549
imp 3550 89
imp 113 3551
imp 3547 3552
all 3553
spec 130 198 2516
spec 3554 0 3555
spec 3543 1 3556
mp 3537 3557 2516
mp 102 3558 3010
mp 185 3541 3559
intro 3560
dne 3561
intro 3562
gen 3563
mp 3539 3540 3564
imp 1474 89
imp 1085 1476
imp 1086 1476
= 64 17
imp 3569 89
imp 3043 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 1728 1105
imp 1098 3576
imp 3577 89
imp 3575 3578
imp 3579 89
imp 3580 89
imp 3568 3581
imp 3582 89
imp 3583 89
imp 3567 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
spec 2824 0 2516
imp 1474 1476
imp 196 1476
= 64 5
imp 3593 89
imp 3029 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 197 1490
imp 1488 3600
imp 3601 89
imp 3599 3602
imp 3603 89
imp 3604 89
imp 3592 3605
imp 3606 89
imp 3607 89
imp 3591 3608
imp 3609 89
spec 3587 1 2516
intro 2675
mp 3591 2516 3612
mp 3592 2516 3612
imp 757 829
all 3615
all 3616
imp 3617 1160
imp 3618 89
imp 3619 89
imp 753 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 56 89
imp 3628 3629
imp 3630 89
spec 3597 51 2516
spec 1171 17 2516
mp 3628 2516 3633
spec 56 1 2516
mp 56 3634 3635
intro 3636
mp 3631 3632 3637
intro 3638
mp 3599 2516 3639
intro 2516
intro 3641
mp 3601 3640 3642
intro 3643
mp 3604 3614 3644
intro 3645
mp 3607 3613 3646
intro 3647
mp 3610 3611 3648
intro 3649
mp 3589 3590 3650
intro 3651
mp 3510 2516 3652
intro 3653
imp 1594 1946
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 2862
imp 3660 89
imp 3661 89
imp 1944 3662
imp 3663 89
imp 3664 89
imp 1579 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 2590 89
all 3674
imp 3675 89
imp 443 3676
spec 3677 1 2516
+ 740 1
= 3679 17
imp 3680 89
all 3681
imp 3682 89
= 7 740
imp 3684 89
all 3685
imp 3686 89
* 51 17
s 3688
= 174 3689
imp 3690 89
all 3691
imp 3692 89
+ 3689 1
= 3694 5
imp 3695 89
all 3696
imp 3697 89
imp 3698 191
imp 3693 3699
s 55
spec 3554 3701 3555
spec 3700 5 3702
= 198 3701
= 6 1
imp 3705 191
spec 115 198 2516
spec 3706 3701 3707
= 1 740
= 740 1
spec 15 1 2516
spec 14 51 3711
+ 5 51
= 1 3713
= 3713 1
+ 1 0
s 3716
+ 5 0
s 3718
= 3719 198
add0 1
law 3721
refl 3717
law 3723
subst 3720 3716 1 3722 3724
addS 1 0
law 3726
subst 3715 3717 198 3725 3727
refl 1966
law 3729
subst 3714 1966 198 3728 3730
= 740 198
refl 3701
law 3733
subst 3732 55 1 3635 3734
subst 3710 198 1966 3731 3735
subst 3710 1966 236 3712 3736
subst 3709 3701 236 3737 3734
subst 3705 1966 236 3712 3731
subst 3705 236 3701 3738 3739
mp 3704 3708 3740
mp 3687 3703 3741
* 132 5
+ 3743 1
= 3744 17
imp 3745 89
all 3746
imp 3747 89
= 3679 3743
imp 3749 89
all 3750
imp 3751 89
* 384 17
= 3694 3753
imp 3754 89
all 3755
imp 3756 89
+ 3753 1
= 3758 5
imp 3759 89
all 3760
imp 3761 89
imp 3762 3698
imp 3757 3763
* 51 117
s 3765
+ 3766 1
= 3767 17
imp 3768 89
all 3769
imp 3770 89
= 3767 5
imp 3772 89
all 3773
imp 3774 89
imp 113 3775
imp 3771 3776
all 3777
spec 130 3701 2516
spec 3778 258 3779
spec 3764 5 3780
* 384 5
= 3694 3782
imp 3783 89
all 3784
imp 3785 89
imp 113 3786
imp 245 3787
imp 1024 3788
* 532 5
= 3694 3790
imp 3791 89
all 3792
imp 3793 89
imp 113 3794
imp 245 3795
imp 1560 3796
all 3797
= 3694 153
imp 3799 89
all 3800
imp 3801 89
imp 113 3802
imp 245 3803
imp 1488 3804
all 3805
all 3806
spec 2401 51 2516
spec 3807 117 3808
spec 3798 1 3809
spec 3789 1 3810
imp 1085 89
imp 2839 89
= 7 384
imp 3814 89
all 3815
imp 3816 89
imp 3813 3817
spec 579 117 2516
spec 3818 51 3819
mp 3812 3820 2516
mp 1098 3811 3821
spec 2669 1 2670
mp 102 3823 3010
= 1100 0
subst 2034 1 0 2516 3064
mul0 117
law 3827
subst 3825 0 1 3826 3828
= 1 3743
refl 258
law 3831
subst 3830 258 5 2516 3832
subst 1983 258 0 3829 3833
mp 1086 2516 3834
intro 3835
subst 196 0 1 2516 2675
mp 196 3836 3837
intro 3838
mp 2667 3824 3839
mp 249 3822 3840
spec 97 1 2516
mp 97 3841 3842
mp 3752 3781 3843
= 3743 1
imp 3845 3762
spec 115 258 2516
spec 3846 5 3847
mp 1268 3848 2516
mp 3748 3844 3849
mp 3683 3742 3850
mp 399 3678 3851
imp 2977 89
all 3853
imp 3854 89
imp 2926 1844
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 1850 2941
imp 2935 3861
imp 3862 89
imp 3860 3863
imp 3864 89
imp 3865 89
imp 1828 3866
imp 3867 89
imp 3868 89
imp 2895 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
+ 1043 1
= 3878 51
imp 3879 89
all 3880
imp 3881 89
imp 3882 1086
= 532 0
imp 3884 1086
= 64 539
imp 3886 89
imp 3392 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3884 89
imp 3893 3400
imp 3361 3894
imp 3895 89
imp 3892 3896
imp 3897 89
imp 3898 89
imp 3885 3899
imp 3900 89
imp 3901 89
imp 3883 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
= 303 0
imp 2894 3911
imp 1827 3911
= 174 3256
imp 3914 89
all 3915
imp 3916 89
imp 3917 2912
all 3918
all 3919
s 1411
* 3921 5
s 3922
= 685 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 117
= 17 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
imp 3936 89
imp 3920 3937
imp 3938 89
imp 3939 89
imp 753 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 1844
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 3863
imp 3954 89
imp 3955 89
imp 3913 3956
imp 3957 89
imp 3958 89
imp 3912 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
spec 3908 173 2516
= 173 0
imp 1758 3966
imp 1517 3966
= 174 3204
imp 3969 89
all 3970
imp 3971 89
imp 3972 1778
all 3973
all 3974
s 809
* 3976 5
s 3977
= 685 3978
imp 3979 89
all 3980
imp 3981 89
* 1 3978
+ 3983 117
= 17 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3982 3989
imp 3990 89
imp 3991 89
imp 3975 3992
imp 3993 89
imp 3994 89
imp 753 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 2009
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 1561 2227
imp 1804 4009
imp 4010 89
imp 4008 4011
imp 4012 89
imp 4013 89
imp 3968 4014
imp 4015 89
imp 4016 89
imp 3967 4017
imp 4018 89
spec 3962 5 2516
mp 1758 2516 2516
intro 4021
dne 4022
intro 4023
mp 3967 2516 4024
mp 1517 2516 2516
intro 4026
dne 4027
intro 4028
mp 3968 2516 4029
imp 2711 1535
all 4031
all 4032
* 117 1043
s 4034
+ 4035 1
= 4036 2717
imp 4037 89
all 4038
imp 4039 89
+ 2722 4034
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 4048 89
imp 4033 4049
imp 4050 89
imp 4051 89
imp 753 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
* 1 532
* 4061 5
= 4062 132
imp 4063 89
imp 4060 4064
imp 4065 89
spec 4006 4061 2516
* 117 966
s 4068
+ 4069 1
= 4070 3978
imp 4071 89
all 4072
imp 4073 89
+ 3983 4068
= 17 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
imp 4082 89
imp 3975 4083
imp 4084 89
imp 4085 89
imp 753 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 1792 4094
imp 703 2912
all 4096
all 4097
imp 4098 1216
imp 4099 89
imp 4100 89
imp 753 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 813 2912
all 4110
all 4111
* 117 1519
s 4113
+ 4114 1
= 4115 835
imp 4116 89
all 4117
imp 4118 89
+ 840 4113
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 89
imp 4112 4128
imp 4129 89
imp 4130 89
imp 753 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4109 4139
all 4140
spec 1257 532 2516
spec 4141 17 4142
spec 4095 1 4143
mp 1594 4144 2516
mp 4060 2516 4145
* 814 17
= 4147 1
* 532 64
* 5 17
* 539 4150
= 4151 1
* 532 117
= 4151 1806
refl 4149
law 4155
subst 4154 64 117 2516 4156
subst 4152 4153 132 2516 4157
* 1 758
= 1 4151
* 1 3790
* 539 17
* 5 4162
= 4163 59
* 1 539
= 1806 4165
spec 66 532 2516
spec 4166 5 4167
refl 4161
law 4169
subst 4164 3790 758 4168 4170
* 814 1
* 5 1806
= 4172 4173
spec 86 1 2516
spec 85 532 4175
spec 4174 5 4176
* 1562 5
* 539 5
* 4179 17
= 4180 1013
spec 4166 1 4167
refl 4178
law 4183
subst 4181 1562 4061 4182 4184
= 1 4180
* 4179 1
* 539 59
= 4187 4188
* 710 5
* 4190 1
* 710 59
= 4191 4192
all 4193
spec 86 532 2516
spec 4194 1 4195
spec 4189 5 4196
subst 4186 4178 4149 4197 4184
subst 4152 4178 4062 4185 4198
subst 4152 4062 4161 4177 4199
subst 4152 4161 4159 4171 4200
subst 4160 4149 4159 4201 4156
subst 4148 4161 4159 4171 4177
subst 4148 4159 4149 4202 4203
subst 4148 4149 132 4158 4204
mp 4063 4146 4205
intro 4206
mp 4066 4067 4207
intro 4208
mp 4008 2516 4209
mp 1804 2516 2516
= 384 1
= 1806 0
= 1 132
refl 117
law 4215
subst 4214 117 0 2516 4216
mul0 532
law 4218
subst 4213 0 117 4217 4219
* 539 132
= 1 4221
refl 4153
law 4223
subst 4222 4153 132 2516 4224
subst 4212 4153 0 4220 4225
mp 1517 2516 4226
intro 4227
mp 1025 4211 4228
intro 4229
intro 4230
mp 4010 4210 4231
intro 4232
mp 4013 4030 4233
intro 4234
mp 4016 4025 4235
intro 4236
mp 4019 4020 4237
intro 4238
mp 3964 3965 4239
intro 4240
intro 4241
mp 1074 2516 2516
intro 4243
intro 4244
mp 2540 2516 4245
intro 4246
dne 4247
mp 1074 4242 4248
intro 4249
mp 1594 2516 2516
intro 4251
intro 4252
mp 2540 2516 4253
intro 4254
dne 4255
mp 1594 4250 4256
intro 4257
mp 2541 4258 2516
mp 3910 2516 4259
intro 4260
gen 4261
mp 2543 2516 4262
intro 4263
dne 4264
intro 4265
mp 2546 2516 2516
intro 4267
intro 4268
mp 2548 2516 4269
intro 4270
dne 4271
mp 2546 4266 4272
intro 4273
mp 2544 2516 2516
intro 4275
intro 4276
mp 2548 2516 4277
intro 4278
dne 4279
mp 2544 4274 4280
intro 4281
mp 2549 2516 2516
intro 4283
intro 4284
mp 2551 2516 4285
intro 4286
dne 4287
mp 2549 4282 4288
intro 4289
mp 1088 2516 2516
intro 4291
intro 4292
mp 2551 2516 4293
intro 4294
dne 4295
mp 1088 4290 4296
intro 4297
mp 2552 2516 2516
intro 4299
intro 4300
mp 2554 2516 4301
intro 4302
dne 4303
mp 2552 4298 4304
intro 4305
mp 1579 2516 2516
intro 4307
intro 4308
mp 2554 2516 4309
intro 4310
dne 4311
mp 1579 4306 4312
intro 4313
mp 2555 4314 2516
mp 3877 2516 4315
intro 4316
gen 4317
mp 2557 2516 4318
intro 4319
dne 4320
mp 3855 2516 4321
intro 4322
gen 4323
mp 2827 3852 4324
intro 4325
dne 4326
mp 3673 2516 4327
intro 4328
gen 4329
mp 1270 2516 4330
intro 4331
dne 4332
mp 3510 2516 4333
intro 4334
mp 1490 3654 4335
intro 4336
dne 4337
mp 3510 2516 4338
intro 4339
mp 196 2516 2516
intro 4341
dne 4342
intro 4343
intro 4344
mp 3601 3640 4345
intro 4346
mp 3604 3614 4347
intro 4348
mp 3607 3613 4349
intro 4350
mp 3610 3611 4351
intro 4352
mp 3589 3590 4353
intro 4354
mp 3510 2516 4355
intro 4356
mp 197 4340 4357
intro 4358
dne 4359
mp 3510 2516 4360
intro 4361
= 738 51
imp 4363 89
all 4364
imp 4365 89
spec 186 51 2516
imp 655 2655
imp 1098 4368
imp 113 2655
imp 1916 4370
all 4371
spec 130 737 2516
spec 4372 17 4373
spec 4369 51 4374
mp 1488 4375 2516
mp 1474 4376 2516
mp 4366 4367 4377
intro 4378
dne 4379
intro 4380
intro 4381
mp 3601 3640 4382
intro 4383
mp 3604 3614 4384
intro 4385
mp 3607 3613 4386
intro 4387
mp 3610 3611 4388
intro 4389
mp 3589 3590 4390
intro 4391
mp 3510 2516 4392
intro 4393
mp 3566 4362 4394
intro 4395
dne 4396
intro 4397
= 7 132
imp 4399 89
all 4400
imp 4401 89
imp 4402 3676
spec 4403 1 2516
imp 126 191
imp 1195 4405
spec 3554 5 3555
spec 4406 17 4407
mp 399 4408 2516
= 685 6
imp 4410 89
all 4411
imp 4412 89
imp 4413 126
spec 272 5 2516
spec 4414 17 4415
mp 606 4416 2516
mp 395 4409 4417
mp 443 4404 4418
intro 4419
gen 4420
mp 3524 4398 4421
intro 4422
gen 4423
intro 4424
gen 4425
mp 3533 3565 4426
mp 3513 3530 4427
gen 4428
mp 2410 3509 4429
intro 4430
* 581 17
+ 4432 1
= 4433 153
imp 4434 89
all 4435
imp 4436 89
= 2391 4432
imp 4438 89
all 4439
imp 4440 89
* 583 117
= 1301 4442
imp 4443 89
all 4444
imp 4445 89
+ 4442 1
= 4447 5
imp 4448 89
all 4449
imp 4450 89
= 1301 5
imp 4452 89
all 4453
imp 4454 89
imp 4451 4455
imp 4446 4456
* 532 132
s 4458
+ 4459 1
= 4460 17
imp 4461 89
all 4462
imp 4463 89
= 4460 5
imp 4465 89
all 4466
imp 4467 89
imp 113 4468
imp 4464 4469
all 4470
s 153
spec 130 4472 2516
spec 4471 2145 4473
spec 4457 70 4474
+ 151 51
+ 4476 1
= 4477 4432
imp 4478 89
all 4479
imp 4480 89
= 2391 4476
imp 4482 89
all 4483
imp 4484 89
+ 1299 51
= 1301 4486
imp 4487 89
all 4488
imp 4489 89
+ 4486 1
= 4491 5
imp 4492 89
all 4493
imp 4494 89
imp 4495 4455
imp 4490 4496
+ 153 51
spec 4471 4498 4473
spec 4497 2145 4499
= 4472 4498
= 2390 1
imp 4502 4455
spec 115 4472 2516
spec 4503 4498 4504
* 5 117
+ 51 4506
= 1 4476
= 4476 1
+ 4506 51
* 17 132
+ 4511 1
+ 1 4511
= 4512 4513
spec 15 4506 2516
spec 4514 51 4515
= 4476 1966
= 1100 1659
spec 66 117 2516
spec 4518 5 4519
refl 4498
law 4521
subst 4517 153 4506 4520 4522
subst 4509 4510 4507 4516 4523
subst 4508 4498 4507 4524 4522
s 4506
+ 4511 51
= 1 4527
= 4527 1
+ 4506 0
s 4530
+ 4511 0
s 4532
= 4533 198
add0 4506
law 4535
refl 4531
law 4537
subst 4534 4530 4506 4536 4538
addS 4506 0
law 4540
subst 4529 4531 4526 4539 4541
refl 4510
law 4543
subst 4528 4510 4526 4542 4544
= 2390 198
refl 4472
law 4547
subst 4546 153 4506 4520 4548
subst 4502 4526 4510 4545 4549
subst 4502 4510 4507 4516 4550
subst 4502 4507 4498 4525 4551
mp 4501 4505 4552
mp 4485 4500 4553
+ 151 17
+ 4555 1
= 4556 4432
imp 4557 89
all 4558
imp 4559 89
= 4477 4555
imp 4561 89
all 4562
imp 4563 89
+ 1299 117
= 4491 4565
imp 4566 89
all 4567
imp 4568 89
+ 4565 1
= 4570 5
imp 4571 89
all 4572
imp 4573 89
imp 4574 4495
imp 4569 4575
+ 4458 51
+ 4577 1
= 4578 17
imp 4579 89
all 4580
imp 4581 89
= 4578 5
imp 4583 89
all 4584
imp 4585 89
imp 113 4586
imp 4582 4587
all 4588
+ 153 5
spec 130 4498 2516
spec 4589 4590 4591
spec 4576 2145 4592
= 152 151
imp 4594 89
all 4595
imp 4596 89
+ 1299 1
= 4598 1299
imp 4599 89
all 4600
imp 4601 89
+ 1299 5
= 4491 4603
imp 4604 89
all 4605
imp 4606 89
imp 249 4607
imp 4602 4608
+ 4458 1
= 4610 4458
imp 4611 89
all 4612
imp 4613 89
+ 4458 17
+ 4615 1
+ 4458 5
= 4616 4617
imp 4618 89
all 4619
imp 4620 89
imp 113 4621
imp 4614 4622
all 4623
* 539 384
+ 4625 1
= 4626 117
imp 4627 89
all 4628
imp 4629 89
+ 4625 17
+ 4631 1
= 4632 140
imp 4633 89
all 4634
imp 4635 89
imp 113 4636
imp 4630 4637
all 4638
all 4639
spec 149 153 2516
spec 4640 153 4641
spec 4624 51 4642
spec 4609 5 4643
spec 97 153 2516
mp 4597 4644 4645
mp 245 4646 2516
mp 4564 4593 4647
= 4590 2145
= 4555 1
imp 4650 4574
spec 115 4590 2516
spec 4651 2145 4652
+ 5 4506
= 1 4432
= 4432 1
+ 51 117
* 4657 5
+ 51 132
* 4659 17
= 4660 1
+ 739 153
+ 3688 151
= 4663 1
+ 5 153
+ 17 151
= 4666 25
refl 4665
law 4668
subst 4667 153 4506 4520 4669
+ 1 151
= 4663 4671
spec 56 5 2516
refl 4662
law 4674
subst 4672 739 5 4673 4675
subst 4664 4665 4654 4670 4676
* 4659 1
+ 55 1100
= 4678 4679
+ 51 5
* 4681 1
+ 55 59
= 4682 4683
all 4684
spec 80 51 2516
spec 4685 117 4686
spec 4680 5 4687
subst 4661 4662 4654 4677 4688
= 4432 1013
= 581 1
+ 117 51
+ 1 132
= 133 4693
spec 15 117 2516
spec 4694 51 4695
+ 132 51
= 1 4697
= 4697 1
+ 117 0
s 4700
+ 132 0
s 4702
= 4703 198
add0 117
law 4705
refl 4701
law 4707
subst 4704 4700 117 4706 4708
addS 117 0
law 4710
subst 4699 4701 303 4709 4711
refl 4692
law 4713
subst 4698 4692 303 4712 4714
subst 4691 4692 4657 4696 4715
refl 2145
law 4717
subst 4690 303 4657 4716 4718
subst 4656 4658 4654 4689 4719
subst 4655 2145 4654 4720 4718
+ 4506 5
spec 4514 5 4515
= 4555 42
refl 4590
law 4725
subst 4724 153 4506 4520 4726
subst 4650 4722 4654 4723 4727
subst 4650 4654 2145 4721 4728
mp 4649 4653 4729
mp 4560 4648 4730
mp 4481 4554 4731
mp 4441 4475 4732
= 1729 132
imp 4734 89
all 4735
imp 4736 89
= 4447 3743
imp 4738 89
all 4739
imp 4740 89
imp 126 4741
imp 4737 4742
+ 809 1
= 4744 384
imp 4745 89
all 4746
imp 4747 89
* 809 17
+ 4749 1
= 4750 3782
imp 4751 89
all 4752
imp 4753 89
imp 113 4754
imp 4748 4755
all 4756
+ 1411 1
= 4758 117
imp 4759 89
all 4760
imp 4761 89
* 1411 17
+ 4763 1
= 4764 153
imp 4765 89
all 4766
imp 4767 89
imp 113 4768
imp 4762 4769
all 4770
all 4771
spec 162 303 2516
spec 4772 17 4773
spec 4757 5 4774
spec 4743 1 4775
mp 2389 4776 2516
mp 113 4777 2516
mp 4437 4733 4778
intro 4779
intro 4780
intro 4781
gen 4782
gen 4783
gen 4784
gen 4785
mp 2402 4431 4786
intro 4787
= 1659 384
imp 4789 89
imp 2007 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
= 1562 132
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 1561 4800
imp 1560 4801
imp 4802 89
imp 4795 4803
imp 4804 89
imp 4805 89
imp 1993 4806
imp 4807 89
imp 4808 89
imp 1992 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 2033 1983
imp 4814 4815
= 911 532
imp 4817 89
imp 2188 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 1850 2200
imp 1804 4824
imp 4825 89
imp 4823 4826
imp 4827 89
imp 4828 89
imp 2215 4829
imp 4830 89
imp 4831 89
imp 2173 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 2242
all 4838
imp 3884 196
= 911 539
imp 4841 89
imp 1290 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 3893 2320
imp 1098 4848
imp 4849 89
imp 4847 4850
imp 4851 89
imp 4852 89
imp 4840 4853
imp 4854 89
imp 4855 89
imp 2093 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
= 1013 539
imp 4862 89
imp 1290 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 3893 2106
imp 1098 4869
imp 4870 89
imp 4868 4871
imp 4872 89
imp 4873 89
imp 4840 4874
imp 4875 89
imp 4876 89
imp 2093 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 109
imp 4861 4883
all 4884
all 4885
spec 2358 17 2516
spec 4886 117 4887
spec 4839 5 4888
spec 4816 1 4889
mp 2380 4890 2516
mp 2296 4891 2516
intro 4892
intro 4893
gen 4894
gen 4895
gen 4896
gen 4897
mp 2385 4788 4898
intro 4899
imp 1656 4818
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 1850 2265
imp 1024 4906
imp 4907 89
imp 4905 4908
imp 4909 89
imp 4910 89
imp 2215 4911
imp 4912 89
imp 4913 89
imp 2252 4914
imp 4915 89
imp 4916 89
all 4917
= 117 17
= 1659 532
imp 4920 89
imp 1396 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
= 1026 132
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 1850 4931
imp 1024 4932
imp 4933 89
imp 4926 4934
imp 4935 89
imp 4936 89
imp 1828 4937
imp 4938 89
imp 4939 89
imp 1943 4940
imp 4941 89
imp 3884 958
* 1 384
= 4944 539
imp 4945 89
imp 2854 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
= 1562 384
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 3893 4956
imp 1560 4957
imp 4958 89
imp 4951 4959
imp 4960 89
imp 4961 89
imp 4943 4962
imp 4963 89
imp 4964 89
imp 2840 4965
imp 4966 89
imp 1594 3887
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 3893 1606
imp 1560 4973
imp 4974 89
imp 4972 4975
imp 4976 89
imp 4977 89
imp 3885 4978
imp 4979 89
imp 4980 89
imp 1579 4981
imp 4982 89
= 132 1
imp 4983 4984
imp 4967 4985
imp 1758 960
= 539 0
imp 4988 960
imp 1407 1778
all 4990
all 4991
imp 4992 1427
imp 4993 89
imp 4994 89
imp 753 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
= 4061 710
imp 5004 89
imp 5003 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 4988 89
= 1806 532
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5011 5016
imp 1804 5017
imp 5018 89
imp 5010 5019
imp 5020 89
imp 5021 89
imp 4989 5022
imp 5023 89
imp 5024 89
imp 4987 5025
imp 5026 89
imp 4988 1086
= 64 710
imp 5029 89
imp 1842 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5011 1811
imp 1804 5036
imp 5037 89
imp 5035 5038
imp 5039 89
imp 5040 89
imp 5028 5041
imp 5042 89
imp 5043 89
imp 1826 5044
imp 5045 89
imp 5046 4212
imp 5027 5047
all 5048
imp 2894 1517
= 710 0
imp 5051 1517
imp 3200 2912
all 5053
all 5054
imp 5055 3220
imp 5056 89
imp 5057 89
imp 753 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
= 911 1043
imp 5067 89
imp 5066 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5051 89
= 2936 117
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5074 5079
imp 2935 5080
imp 5081 89
imp 5073 5082
imp 5083 89
imp 5084 89
imp 5052 5085
imp 5086 89
imp 5087 89
imp 5050 5088
imp 5089 89
imp 5051 1086
= 64 1043
imp 5092 89
imp 2926 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5074 2941
imp 2935 5099
imp 5100 89
imp 5098 5101
imp 5102 89
imp 5103 89
imp 5091 5104
imp 5105 89
imp 5106 89
imp 2895 5107
imp 5108 89
imp 5109 1983
imp 5090 5110
all 5111
all 5112
imp 3882 960
= 1043 0
imp 5115 960
= 911 966
imp 5117 89
imp 3414 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5115 89
= 3395 117
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5124 5129
imp 3361 5130
imp 5131 89
imp 5123 5132
imp 5133 89
imp 5134 89
imp 5116 5135
imp 5136 89
imp 5137 89
imp 5114 5138
imp 5139 89
imp 5115 1086
= 64 966
imp 5142 89
imp 3392 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5124 3400
imp 3361 5149
imp 5150 89
imp 5148 5151
imp 5152 89
imp 5153 89
imp 5141 5154
imp 5155 89
imp 5156 89
imp 3883 5157
imp 5158 89
imp 5159 1983
imp 5140 5160
all 5161
all 5162
all 5163
+ 966 1
= 5165 51
imp 5166 89
all 5167
imp 5168 89
imp 5169 960
v n15
* 5 5171
s 5172
+ 5173 1
= 5174 763
imp 5175 89
all 5176
imp 5177 89
+ 768 5172
= 132 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 345 5186
imp 1407 5187
all 5188
all 5189
imp 5190 1427
imp 5191 89
imp 5192 89
imp 753 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 1551
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
= 738 966
imp 5207 89
all 5208
imp 5209 89
* 966 1
= 5211 117
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 1561 5216
imp 5210 5217
imp 5218 89
imp 5206 5219
imp 5220 89
imp 5221 89
imp 1518 5222
imp 5223 89
imp 5224 89
imp 5170 5225
imp 5226 89
imp 5169 1086
imp 864 5187
all 5229
all 5230
imp 5231 899
imp 5232 89
imp 5233 89
imp 753 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 1596
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
= 5211 5
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 1561 5252
imp 5210 5253
imp 5254 89
imp 5247 5255
imp 5256 89
imp 5257 89
imp 1580 5258
imp 5259 89
imp 5260 89
imp 5228 5261
imp 5262 89
imp 5263 1983
imp 5227 5264
all 5265
all 5266
all 5267
all 5268
spec 1990 132 2516
spec 5269 384 5270
spec 5164 5 5271
spec 5113 117 5272
spec 5049 1 5273
spec 4986 17 5274
mp 4942 5275 2516
mp 4916 5276 2516
mp 4919 2516 5277
intro 5278
gen 5279
mp 4918 2516 5280
intro 5281
dne 5282
mp 37 2516 5283
intro 5284
gen 5285
mp 2333 2516 5286
intro 5287
dne 5288
intro 5289
intro 5290
gen 5291
gen 5292
gen 5293
gen 5294
mp 2359 4900 5295
intro 5296
= 1299 0
imp 5298 958
= 64 4458
imp 5300 89
imp 2854 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5298 89
imp 5307 1606
imp 1560 5308
imp 5309 89
imp 5306 5310
imp 5311 89
imp 5312 89
imp 5299 5313
imp 5314 89
imp 5315 89
imp 2840 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 3670 1967
imp 5321 5322
all 5323
all 5324
imp 197 5325
imp 1488 5326
spec 1974 5 2516
spec 5327 1 5328
mp 1916 5329 2516
mp 197 5330 2516
mp 1971 2516 5331
imp 5298 196
= 911 4458
imp 5334 89
imp 2007 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5307 1567
imp 1560 5341
imp 5342 89
imp 5340 5343
imp 5344 89
imp 5345 89
imp 5333 5346
imp 5347 89
imp 5348 89
imp 1992 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 2007 1015
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 1025 2019
imp 1560 5360
imp 5361 89
imp 5359 5362
imp 5363 89
imp 5364 89
imp 2280 5365
imp 5366 89
imp 5367 89
imp 1992 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 109
imp 5354 5374
all 5375
all 5376
imp 1099 5377
spec 2302 5 2516
spec 5378 1 5379
= 0 5
imp 249 2667
spec 194 0 2516
spec 5382 5 5383
= 236 737
imp 5385 89
all 5386
imp 5387 89
imp 2655 249
imp 5388 5389
imp 113 249
imp 245 5391
all 5392
spec 130 51 2516
spec 5393 737 5394
spec 5390 5 5395
spec 107 51 2516
mp 5388 5396 5397
mp 1916 5398 2516
mp 245 5384 5399
refl 5
law 5401
subst 1630 5 0 2516 5402
mp 5381 5400 5403
intro 5404
mp 1728 5380 5405
mp 2300 5332 5406
intro 5407
intro 5408
intro 5409
gen 5410
gen 5411
mp 2310 5297 5412
intro 5413
imp 1881 880
all 5415
all 5416
= 4744 1886
imp 5418 89
all 5419
imp 5420 89
+ 1891 532
= 17 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5421 5427
imp 5428 89
imp 5429 89
imp 5417 5430
imp 5431 89
imp 5432 89
imp 753 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 1881 1059
all 5442
all 5443
= 4758 1886
imp 5445 89
all 5446
imp 5447 89
+ 1891 539
= 17 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5448 5454
imp 5455 89
imp 5456 89
imp 5444 5457
imp 5458 89
imp 5459 89
imp 753 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
= 1920 0
imp 5469 196
* 532 384
= 1659 5471
imp 5472 89
imp 2007 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5469 89
imp 5479 4800
imp 1560 5480
imp 5481 89
imp 5478 5482
imp 5483 89
imp 5484 89
imp 5470 5485
imp 5486 89
imp 5487 89
imp 1992 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 4815
imp 5468 5494
imp 1881 982
all 5496
all 5497
+ 3204 1
= 5499 1886
imp 5500 89
all 5501
imp 5502 89
+ 1891 710
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
imp 5511 89
imp 5498 5512
imp 5513 89
imp 5514 89
imp 753 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
= 5471 0
imp 5524 196
* 539 532
= 911 5526
imp 5527 89
imp 2188 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5524 89
imp 5534 2200
imp 1804 5535
imp 5536 89
imp 5533 5537
imp 5538 89
imp 5539 89
imp 5525 5540
imp 5541 89
imp 5542 89
imp 2173 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 2242
imp 5523 5549
all 5550
imp 1881 1535
all 5552
all 5553
= 1729 1886
imp 5555 89
all 5556
imp 5557 89
+ 1891 384
= 17 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 5566 89
imp 5554 5567
imp 5568 89
imp 5569 89
imp 753 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 2894 196
* 117 532
= 5580 0
imp 5581 196
* 132 539
= 911 5583
imp 5584 89
imp 4109 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5581 89
imp 5591 5079
imp 2935 5592
imp 5593 89
imp 5590 5594
imp 5595 89
imp 5596 89
imp 5582 5597
imp 5598 89
imp 5599 89
imp 5579 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 4109 4863
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
= 2936 17
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 3893 5615
imp 2935 5616
imp 5617 89
imp 5610 5618
imp 5619 89
imp 5620 89
imp 4840 5621
imp 5622 89
imp 5623 89
imp 5579 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 109
imp 5605 5630
imp 5578 5631
all 5632
all 5633
imp 1781 1742
imp 5635 89
imp 5636 89
imp 753 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 3882 196
* 117 539
= 5647 0
imp 5648 196
imp 703 3378
all 5650
all 5651
imp 5652 1216
imp 5653 89
imp 5654 89
imp 753 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
* 132 710
= 911 5664
imp 5665 89
imp 5663 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5648 89
imp 5672 5129
imp 3361 5673
imp 5674 89
imp 5671 5675
imp 5676 89
imp 5677 89
imp 5649 5678
imp 5679 89
imp 5680 89
imp 5646 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 4988 196
= 1013 710
imp 5688 89
imp 5663 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
= 3395 17
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5011 5699
imp 3361 5700
imp 5701 89
imp 5694 5702
imp 5703 89
imp 5704 89
imp 5687 5705
imp 5706 89
imp 5707 89
imp 5646 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 109
imp 5686 5714
imp 5645 5715
all 5716
all 5717
all 5718
imp 1561 5719
imp 965 2912
all 5721
all 5722
imp 5723 1742
imp 5724 89
imp 5725 89
imp 753 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5169 196
imp 703 5187
all 5736
all 5737
imp 5738 1216
imp 5739 89
imp 5740 89
imp 753 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 2190
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 1805 5216
imp 5210 5755
imp 5756 89
imp 5754 5757
imp 5758 89
imp 5759 89
imp 2174 5760
imp 5761 89
imp 5762 89
imp 5735 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5749 2217
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
= 5211 17
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 1850 5778
imp 5210 5779
imp 5780 89
imp 5773 5781
imp 5782 89
imp 5783 89
imp 2215 5784
imp 5785 89
imp 5786 89
imp 5735 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 109
imp 5768 5793
imp 5734 5794
all 5795
all 5796
all 5797
imp 1850 5798
all 5799
spec 2250 117 2516
spec 5800 17 5801
spec 5720 51 5802
mp 1025 5803 2516
spec 5634 117 5804
spec 5551 5 5805
spec 5495 1 5806
spec 1911 117 2516
mp 5441 5807 5808
mp 2279 5809 2516
mp 2296 5810 2516
intro 5811
intro 5812
gen 5813
gen 5814
intro 5815
gen 5816
gen 5817
mp 2303 5414 5818
intro 5819
= 384 51
imp 5821 89
= 1793 0
imp 5823 196
* 384 539
= 1659 5825
imp 5826 89
imp 4109 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5823 89
= 2936 132
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5833 5838
imp 2935 5839
imp 5840 89
imp 5832 5841
imp 5842 89
imp 5843 89
imp 5824 5844
imp 5845 89
imp 5846 89
imp 5579 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
= 5825 0
imp 5853 196
* 532 710
= 1013 5855
imp 5856 89
imp 5663 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5853 89
imp 5863 5699
imp 3361 5864
imp 5865 89
imp 5862 5866
imp 5867 89
imp 5868 89
imp 5854 5869
imp 5870 89
imp 5871 89
imp 5646 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 1630
= 4693 0
imp 1758 5879
imp 1760 5879
+ 532 966
= 174 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 1778
all 5887
all 5888
+ 132 710
s 5890
* 5891 5
s 5892
= 685 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 117
= 17 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
imp 5906 89
imp 5889 5907
imp 5908 89
imp 5909 89
imp 753 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
= 1013 1793
imp 5919 89
imp 5918 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 1805 2227
imp 1804 5926
imp 5927 89
imp 5925 5928
imp 5929 89
imp 5930 89
imp 5881 5931
imp 5932 89
imp 5933 89
imp 5880 5934
imp 5935 89
+ 5 384
= 5937 0
imp 2894 5938
imp 5823 5938
+ 539 1519
= 174 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 2912
all 5946
all 5947
+ 384 1043
s 5949
* 5950 5
s 5951
= 685 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 117
= 17 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
imp 5965 89
imp 5948 5966
imp 5967 89
imp 5968 89
imp 753 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
= 64 5825
imp 5978 89
imp 5977 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5833 2941
imp 2935 5985
imp 5986 89
imp 5984 5987
imp 5988 89
imp 5989 89
imp 5940 5990
imp 5991 89
imp 5992 89
imp 5939 5993
imp 5994 89
= 5855 0
imp 5996 196
* 539 1043
= 1013 5998
imp 5999 89
imp 5749 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 5996 89
imp 6006 5778
imp 5210 6007
imp 6008 89
imp 6005 6009
imp 6010 89
imp 6011 89
imp 5997 6012
imp 6013 89
imp 6014 89
imp 5735 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 2034
all 6021
imp 5995 6022
imp 5853 1086
= 64 5855
imp 6025 89
imp 3392 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 5863 3400
imp 3361 6032
imp 6033 89
imp 6031 6034
imp 6035 89
imp 6036 89
imp 6024 6037
imp 6038 89
imp 6039 89
imp 3883 6040
imp 6041 89
+ 1519 1
= 6043 51
imp 6044 89
all 6045
imp 6046 89
imp 6047 196
= 5998 0
imp 6049 196
v n16
* 5 6051
s 6052
+ 6053 1
= 6054 763
imp 6055 89
all 6056
imp 6057 89
+ 768 6052
= 132 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6058 6064
imp 6065 89
imp 345 6066
imp 703 6067
all 6068
all 6069
imp 6070 1216
imp 6071 89
imp 6072 89
imp 753 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
* 710 966
= 1013 6082
imp 6083 89
imp 6081 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
= 738 1519
imp 6090 89
all 6091
imp 6092 89
imp 6049 89
* 1519 1
= 6095 17
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6093 6101
imp 6102 89
imp 6089 6103
imp 6104 89
imp 6105 89
imp 6050 6106
imp 6107 89
imp 6108 89
imp 6048 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 2034
all 6115
imp 6042 6116
all 6117
imp 5242 1089
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 1099 5252
imp 5210 6124
imp 6125 89
imp 6123 6126
imp 6127 89
imp 6128 89
imp 1088 6129
imp 6130 89
imp 6131 89
imp 5228 6132
imp 6133 89
+ 1762 1
= 6135 51
imp 6136 89
all 6137
imp 6138 89
imp 6139 196
v n17
* 5 6141
s 6142
+ 6143 1
= 6144 763
imp 6145 89
all 6146
imp 6147 89
+ 768 6142
= 132 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6148 6154
imp 6155 89
imp 345 6156
imp 703 6157
all 6158
all 6159
imp 6160 1216
imp 6161 89
imp 6162 89
imp 753 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 2009
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
= 738 1762
imp 6177 89
all 6178
imp 6179 89
* 1762 1
= 6181 17
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 1561 6186
imp 6180 6187
imp 6188 89
imp 6176 6189
imp 6190 89
imp 6191 89
imp 1993 6192
imp 6193 89
imp 6194 89
imp 6140 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 2034
all 6201
imp 6134 6202
all 6203
all 6204
spec 2040 532 2516
spec 6205 1228 6206
spec 6118 4693 6207
spec 6023 5 6208
= 4744 1413
imp 6210 89
all 6211
imp 6212 89
+ 1418 532
= 17 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 6221 89
imp 1538 6222
imp 6223 89
imp 6224 89
imp 753 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 2926 4842
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 3893 5079
imp 2935 6239
imp 6240 89
imp 6238 6241
imp 6242 89
imp 6243 89
imp 3885 6244
imp 6245 89
imp 6246 89
imp 2895 6247
imp 6248 89
imp 3200 1778
all 6250
all 6251
imp 6252 3220
imp 6253 89
imp 6254 89
imp 753 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
= 4061 0
imp 6264 5938
= 911 814
imp 6266 89
imp 5977 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6264 89
imp 6273 5079
imp 2935 6274
imp 6275 89
imp 6272 6276
imp 6277 89
imp 6278 89
imp 6265 6279
imp 6280 89
imp 6281 89
imp 5939 6282
imp 6283 89
imp 6263 6284
imp 6249 6285
imp 3893 6286
imp 2935 6287
imp 3882 958
imp 4988 958
imp 965 3378
all 6291
all 6292
imp 6293 1001
imp 6294 89
imp 6295 89
imp 753 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
= 1659 710
imp 6305 89
imp 6304 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
= 3395 132
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 5011 6316
imp 3361 6317
imp 6318 89
imp 6311 6319
imp 6320 89
imp 6321 89
imp 6290 6322
imp 6323 89
imp 6324 89
imp 6289 6325
imp 6326 89
= 18 0
imp 3882 6328
= 4165 0
imp 6330 6328
+ 710 539
= 174 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 3378
all 6337
all 6338
+ 532 384
s 6340
* 6341 5
s 6342
= 685 6343
imp 6344 89
all 6345
imp 6346 89
* 1 6343
+ 6348 117
= 17 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6347 6354
imp 6355 89
imp 6356 89
imp 6339 6357
imp 6358 89
imp 6359 89
imp 753 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
= 1659 865
imp 6369 89
imp 6368 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6330 89
imp 6376 6316
imp 3361 6377
imp 6378 89
imp 6375 6379
imp 6380 89
imp 6381 89
imp 6331 6382
imp 6383 89
imp 6384 89
imp 6329 6385
imp 6386 89
imp 4109 6387
imp 6327 6388
imp 5011 6389
imp 3361 6390
all 6391
imp 5051 960
imp 5201 5068
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 5074 5216
imp 5210 6399
imp 6400 89
imp 6398 6401
imp 6402 89
imp 6403 89
imp 6393 6404
imp 6405 89
imp 6406 89
imp 5170 6407
imp 6408 89
imp 5169 1657
* 1 710
= 6411 0
imp 6412 1657
imp 1666 5187
all 6414
all 6415
imp 6416 1687
imp 6417 89
imp 6418 89
imp 753 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
= 911 1044
imp 6428 89
imp 6427 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6412 89
imp 6435 5216
imp 5210 6436
imp 6437 89
imp 6434 6438
imp 6439 89
imp 6440 89
imp 6413 6441
imp 6442 89
imp 6443 89
imp 6410 6444
imp 6445 89
imp 5663 6446
imp 6409 6447
imp 5074 6448
imp 5210 6449
all 6450
all 6451
imp 6047 960
imp 1407 6067
all 6454
all 6455
imp 6456 1427
imp 6457 89
imp 6458 89
imp 753 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 5118
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
= 6095 117
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 5124 6477
imp 6093 6478
imp 6479 89
imp 6472 6480
imp 6481 89
imp 6482 89
imp 5116 6483
imp 6484 89
imp 6485 89
imp 6453 6486
imp 6487 89
imp 6047 1657
* 1 1043
= 6490 0
imp 6491 1657
imp 1666 6067
all 6493
all 6494
imp 6495 1687
imp 6496 89
imp 6497 89
imp 753 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
= 911 967
imp 6507 89
imp 6506 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6491 89
imp 6514 6477
imp 6093 6515
imp 6516 89
imp 6513 6517
imp 6518 89
imp 6519 89
imp 6492 6520
imp 6521 89
imp 6522 89
imp 6489 6523
imp 6524 89
imp 5749 6525
imp 6488 6526
imp 5124 6527
imp 6093 6528
all 6529
all 6530
all 6531
imp 6139 960
imp 1407 6157
all 6534
all 6535
imp 6536 1427
imp 6537 89
imp 6538 89
imp 753 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 1551
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 6181 117
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 1561 6557
imp 6180 6558
imp 6559 89
imp 6552 6560
imp 6561 89
imp 6562 89
imp 1518 6563
imp 6564 89
imp 6565 89
imp 6533 6566
imp 6567 89
imp 6139 1657
imp 1666 6157
all 6570
all 6571
imp 6572 1687
imp 6573 89
imp 6574 89
imp 753 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 1700
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 1706 6557
imp 6180 6589
imp 6590 89
imp 6588 6591
imp 6592 89
imp 6593 89
imp 1661 6594
imp 6595 89
imp 6596 89
imp 6569 6597
imp 6598 89
imp 6081 6599
imp 6568 6600
imp 1561 6601
imp 6180 6602
all 6603
all 6604
all 6605
all 6606
spec 1726 532 2516
spec 6607 384 6608
spec 6532 1 6609
spec 6452 5 6610
spec 6392 132 6611
spec 6288 117 6612
= 51 532
imp 6614 89
= 236 539
imp 6616 89
all 6617
imp 6618 89
spec 2657 532 2658
= 0 532
imp 6621 89
= 2 539
imp 6623 89
all 6624
imp 6625 89
spec 2669 532 2670
spec 102 532 2516
mp 6626 6627 6628
subst 196 0 532 2516 2675
mp 3884 2516 6630
intro 6631
mp 6622 6629 6632
mp 6619 6620 6633
= 532 51
subst 805 51 532 2516 2682
mp 6635 2516 6636
intro 6637
mp 6615 6634 6638
mp 1804 6613 6639
mp 1850 6640 2516
mp 2238 6641 2516
mp 6233 6642 2516
mp 5936 6209 6643
spec 5878 17 6644
mp 5852 6645 2516
mp 37 2516 6646
intro 6647
gen 6648
mp 2240 2516 6649
intro 6650
dne 6651
mp 109 2516 6652
intro 6653
imp 2188 2065
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 1489 2227
imp 1804 6660
imp 6661 89
imp 6659 6662
imp 6663 89
imp 6664 89
imp 2049 6665
imp 6666 89
imp 6667 89
imp 2173 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 4109 2065
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 1489 5615
imp 2935 6679
imp 6680 89
imp 6678 6681
imp 6682 89
imp 6683 89
imp 2049 6684
imp 6685 89
imp 6686 89
imp 5579 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 196
spec 2087 384 2516
spec 6693 1 6694
imp 1086 196
= 911 17
imp 6697 89
imp 4109 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 1728 5079
imp 2935 6704
imp 6705 89
imp 6703 6706
imp 6707 89
imp 6708 89
imp 6696 6709
imp 6710 89
imp 6711 89
imp 5579 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
subst 6717 132 0 2516 2516
mp 6673 6695 6718
subst 2034 1 0 6719 3064
= 911 0
imp 6721 89
imp 2188 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 1489 2200
imp 1804 6728
imp 6729 89
imp 6727 6730
imp 6731 89
imp 6732 89
imp 2049 6733
imp 6734 89
imp 6735 89
imp 2173 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
spec 6693 5 6694
= 1659 17
imp 6743 89
imp 4109 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 1728 5838
imp 2935 6750
imp 6751 89
imp 6749 6752
imp 6753 89
imp 6754 89
imp 6696 6755
imp 6756 89
imp 6757 89
imp 5579 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
= 258 0
mul0 17
law 6765
subst 6764 0 132 2968 6766
subst 6763 4511 0 6767 2516
mp 6741 6742 6768
subst 1983 0 1 6720 6769
mp 109 2516 6770
intro 6771
mp 1561 6654 6772
intro 6773
dne 6774
mp 109 2516 6775
intro 6776
= 1228 1
imp 5629 2965
imp 5663 2096
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 1099 5699
imp 3361 6785
imp 6786 89
imp 6784 6787
imp 6788 89
imp 6789 89
imp 2094 6790
imp 6791 89
imp 6792 89
imp 5646 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 2034
all 6799
imp 1758 6800
spec 2124 384 2516
spec 6801 132 6802
= 532 1
= 1754 5
imp 6805 89
all 6806
imp 6807 89
imp 6804 6808
spec 115 384 2516
spec 6809 51 6810
mp 5821 6811 2516
mp 1515 6803 6812
spec 6779 1 6813
mp 2241 6814 2516
subst 2034 1 132 6815 3064
= 4944 384
= 738 987
imp 6818 89
all 6819
imp 6820 89
+ 992 51
= 17 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6829 89
imp 985 6830
imp 6831 89
imp 6832 89
imp 753 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
= 117 1
imp 1549 6842
imp 6233 6843
= 582 3206
imp 6845 89
all 6846
imp 6847 89
+ 3211 132
= 17 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6848 6854
imp 6855 89
imp 6856 89
imp 6252 6857
imp 6858 89
imp 6859 89
imp 753 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6263 109
imp 6868 6869
all 6870
imp 2915 935
imp 6872 89
imp 6873 89
imp 753 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 2926 109
imp 6882 6883
all 6884
all 6885
spec 951 384 2516
spec 6886 117 6887
spec 6871 17 6888
spec 6844 51 6889
mp 1753 6890 2516
imp 1407 1156
all 6892
all 6893
= 738 1413
imp 6895 89
all 6896
imp 6897 89
+ 1418 51
= 17 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 6906 89
imp 6894 6907
imp 6908 89
imp 6909 89
imp 753 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
= 1 532
refl 384
law 6920
subst 6919 384 51 2516 6921
spec 2171 117 2516
subst 6918 51 384 6922 6923
mp 6841 6891 6924
subst 3006 17 51 6925 3008
spec 56 132 2516
subst 6817 51 17 6926 6927
subst 6778 132 1 6816 6928
= 1013 5825
imp 6930 89
imp 4109 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 5833 5615
imp 2935 6937
imp 6938 89
imp 6936 6939
imp 6940 89
imp 6941 89
imp 5824 6942
imp 6943 89
imp 6944 89
imp 5579 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
= 1 1228
imp 6950 6951
spec 6801 4511 6802
mp 1515 6953 6812
spec 6952 5 6954
mp 2214 6955 2516
subst 1983 4511 1 6929 6956
mp 109 2516 6957
intro 6958
mp 5822 6777 6959
intro 6960
dne 6961
intro 6962
intro 6963
intro 6964
gen 6965
gen 6966
gen 6967
intro 6968
gen 6969
gen 6970
gen 6971
mp 2251 5820 6972
intro 6973
= 174 583
imp 6975 89
all 6976
imp 6977 89
imp 6978 2141
all 6979
all 6980
s 303
* 6982 5
s 6983
= 738 6984
imp 6985 89
all 6986
imp 6987 89
* 1 6984
+ 6989 51
= 17 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6988 6995
imp 6996 89
imp 6997 89
imp 6981 6998
imp 6999 89
imp 7000 89
imp 753 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 2171 7009
all 7010
imp 757 2141
all 7012
all 7013
imp 7014 1160
imp 7015 89
imp 7016 89
imp 753 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
ind 2171
spec 1171 51 2516
mp 7025 7026 7027
imp 813 2141
all 7029
all 7030
imp 7031 849
imp 7032 89
imp 7033 89
imp 753 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
* 51 51
spec 56 51 2516
imp 703 2141
all 7045
all 7046
imp 7047 1216
imp 7048 89
imp 7049 89
imp 753 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
* 117 51
s 7059
+ 7060 1
= 7061 835
imp 7062 89
all 7063
imp 7064 89
+ 840 7059
= 17 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
imp 7073 89
imp 7031 7074
imp 7075 89
imp 7076 89
imp 753 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7058 7085
all 7086
spec 1257 51 2516
spec 7087 1 7088
spec 7086 51 7089
mp 2171 7090 2516
subst 7042 7043 51 7044 7091
intro 7092
gen 7093
mp 7011 7028 7094
mp 2172 6974 7095
intro 7096
= 5 17
imp 1086 3006
imp 1962 7099
imp 1086 4214
imp 1617 7101
all 7102
imp 2587 2042
all 7104
all 7105
spec 2046 117 2516
spec 7106 17 7107
spec 7103 1 7108
spec 7100 5 7109
mp 2117 7110 2516
imp 1962 1943
imp 1617 1579
all 7113
imp 2587 1826
all 7115
all 7116
spec 1509 117 2516
spec 7117 17 7118
spec 7114 1 7119
spec 7112 5 7120
mp 2117 7121 2516
mp 1085 7122 2516
mp 196 7111 7123
mp 7098 2516 7124
intro 7125
gen 7126
mp 2119 2516 7127
intro 7128
dne 7129
intro 7130
gen 7131
intro 7132
gen 7133
gen 7134
mp 2125 7097 7135
intro 7136
imp 1073 1479
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 1489 1105
imp 1098 7143
imp 7144 89
imp 7142 7145
imp 7146 89
imp 7147 89
imp 1477 7148
imp 7149 89
imp 7150 89
imp 1087 7151
imp 7152 89
imp 7153 6696
imp 1396 1479
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 1489 1403
imp 1024 7160
imp 7161 89
imp 7159 7162
imp 7163 89
imp 7164 89
imp 1477 7165
imp 7166 89
imp 7167 89
imp 1943 7168
imp 7169 89
imp 7170 6696
all 7171
imp 2555 2042
all 7173
all 7174
spec 2046 17 2516
spec 7175 0 7176
spec 7172 1 7177
spec 7154 5 7178
mp 2082 7179 2516
imp 7153 1086
imp 7170 1086
all 7182
spec 1504 17 2516
spec 7183 1 7184
spec 7181 5 7185
mp 2082 7186 2516
mp 196 7180 7187
mp 1086 2516 7188
intro 7189
gen 7190
mp 2084 2516 7191
intro 7192
dne 7193
intro 7194
gen 7195
gen 7196
mp 2088 7137 7197
intro 7198
= 738 686
imp 7200 89
all 7201
imp 7202 89
+ 691 51
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7211 89
imp 2052 7212
imp 7213 89
imp 7214 89
imp 753 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 1549 2009
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 2022
imp 7229 89
imp 7230 89
imp 1518 7231
imp 7232 89
imp 7233 89
imp 1516 7234
imp 7235 89
imp 1012 1945
imp 7236 7237
all 7238
imp 1827 958
imp 1792 2217
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 2230
imp 7246 89
imp 7247 89
imp 7240 7248
imp 7249 89
imp 7250 89
imp 1759 7251
imp 7252 89
imp 1594 1595
imp 7253 7254
all 7255
all 7256
imp 2894 958
imp 5723 1001
imp 7259 89
imp 7260 89
imp 753 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 1015
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 1025 5615
imp 2935 7275
imp 7276 89
imp 7274 7277
imp 7278 89
imp 7279 89
imp 961 7280
imp 7281 89
imp 7282 89
imp 7258 7283
imp 7284 89
imp 1842 1074
imp 7285 7286
all 7287
all 7288
all 7289
spec 1080 117 2516
spec 7290 17 7291
spec 7257 5 7292
spec 7239 1 7293
spec 1076 51 7294
mp 1116 7295 2516
imp 3049 2160
imp 7297 89
imp 7298 89
imp 753 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
spec 1171 117 2516
subst 7307 0 5 5403 7308
mp 7223 7296 7309
= 1 739
refl 55
law 7312
subst 7311 55 1 3635 7313
subst 109 55 17 7310 7314
intro 7315
intro 7316
gen 7317
gen 7318
gen 7319
gen 7320
mp 2047 7199 7321
intro 7322
imp 1842 4818
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 4826
imp 7329 89
imp 7330 89
imp 1828 7331
imp 7332 89
imp 7333 89
imp 1826 7334
imp 7335 89
imp 1758 1517
imp 1827 1517
imp 6263 1844
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 1853
imp 7344 89
imp 7345 89
imp 7338 7346
imp 7347 89
imp 7348 89
imp 7337 7349
imp 7350 89
imp 7351 1983
imp 7336 7352
= 1659 539
imp 7354 89
imp 7269 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 3893 5838
imp 2935 7361
imp 7362 89
imp 7360 7363
imp 7364 89
imp 7365 89
imp 4943 7366
imp 7367 89
imp 7368 89
imp 7258 7369
imp 7370 89
imp 2926 3887
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 3893 2941
imp 2935 7377
imp 7378 89
imp 7376 7379
imp 7380 89
imp 7381 89
imp 3885 7382
imp 7383 89
imp 7384 89
imp 2895 7385
imp 7386 89
imp 7387 6842
imp 7371 7388
all 7389
= 911 710
imp 7391 89
imp 3414 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 5011 5129
imp 3361 7398
imp 7399 89
imp 7397 7400
imp 7401 89
imp 7402 89
imp 4989 7403
imp 7404 89
imp 7405 89
imp 5114 7406
imp 7407 89
imp 3392 5030
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 5011 3400
imp 3361 7414
imp 7415 89
imp 7413 7416
imp 7417 89
imp 7418 89
imp 5028 7419
imp 7420 89
imp 7421 89
imp 3883 7422
imp 7423 89
imp 7424 1983
imp 7408 7425
all 7426
all 7427
imp 5242 5093
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 5074 5252
imp 5210 7434
imp 7435 89
imp 7433 7436
imp 7437 89
imp 7438 89
imp 5091 7439
imp 7440 89
imp 7441 89
imp 5228 7442
imp 7443 89
imp 7444 1983
imp 6409 7445
all 7446
all 7447
all 7448
imp 6467 1551
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 1561 6477
imp 6093 7455
imp 7456 89
imp 7454 7457
imp 7458 89
imp 7459 89
imp 1518 7460
imp 7461 89
imp 7462 89
imp 6453 7463
imp 7464 89
imp 6047 1086
imp 864 6067
all 7467
all 7468
imp 7469 899
imp 7470 89
imp 7471 89
imp 753 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 1596
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
= 6095 5
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 1561 7490
imp 6093 7491
imp 7492 89
imp 7485 7493
imp 7494 89
imp 7495 89
imp 1580 7496
imp 7497 89
imp 7498 89
imp 7466 7499
imp 7500 89
imp 7501 1983
imp 7465 7502
all 7503
all 7504
all 7505
all 7506
spec 1990 384 2516
spec 7507 132 7508
spec 7449 1 7509
spec 7428 5 7510
spec 7390 117 7511
spec 7353 17 7512
mp 2030 7513 2516
mp 1578 7514 2516
mp 7098 2516 7515
intro 7516
gen 7517
mp 2032 2516 7518
intro 7519
dne 7520
intro 7521
gen 7522
intro 7523
gen 7524
gen 7525
gen 7526
gen 7527
mp 2041 7323 7528
intro 7529
imp 1549 89
all 7531
imp 2188 89
all 7533
imp 7534 89
spec 1262 384 2516
spec 7535 117 7536
spec 203 1 2516
spec 5382 1 5383
imp 6263 4921
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
= 1806 132
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 1850 7549
imp 1804 7550
imp 7551 89
imp 7544 7552
imp 7553 89
imp 7554 89
imp 7338 7555
imp 7556 89
imp 7557 89
imp 7337 7558
imp 7559 89
imp 2894 1827
imp 3884 1827
imp 3252 2912
all 7563
all 7564
imp 7565 3272
imp 7566 89
imp 7567 89
imp 753 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 4946
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
= 2936 384
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 3893 7586
imp 2935 7587
imp 7588 89
imp 7581 7589
imp 7590 89
imp 7591 89
imp 7562 7592
imp 7593 89
imp 7594 89
imp 7561 7595
imp 7596 89
imp 6263 249
imp 7597 7598
imp 3882 3884
imp 4988 3884
imp 3309 3378
all 7602
all 7603
imp 7604 3329
imp 7605 89
imp 7606 89
imp 753 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 5689
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 5702
imp 7621 89
imp 7622 89
imp 7601 7623
imp 7624 89
imp 7625 89
imp 7600 7626
imp 7627 89
imp 7576 249
imp 7628 7629
all 7630
imp 5169 958
imp 5051 958
imp 965 5187
all 7634
all 7635
imp 7636 1001
imp 7637 89
imp 7638 89
imp 753 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
= 1013 1043
imp 7648 89
imp 7647 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 5074 5778
imp 5210 7655
imp 7656 89
imp 7654 7657
imp 7658 89
imp 7659 89
imp 7633 7660
imp 7661 89
imp 7662 89
imp 7632 7663
imp 7664 89
imp 3392 249
imp 7665 7666
all 7667
all 7668
imp 6047 958
imp 965 6067
all 7671
all 7672
imp 7673 1001
imp 7674 89
imp 7675 89
imp 753 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 1015
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 1025 6100
imp 6093 7690
imp 7691 89
imp 7689 7692
imp 7693 89
imp 7694 89
imp 961 7695
imp 7696 89
imp 7697 89
imp 7670 7698
imp 7699 89
imp 5242 249
imp 7700 7701
all 7702
all 7703
all 7704
spec 1981 532 2516
spec 7705 384 7706
spec 7669 132 7707
spec 7631 117 7708
spec 7599 1 7709
mp 7560 7710 2516
mp 1549 7711 2516
mp 249 7539 7712
mp 2666 7713 3826
intro 7714
mp 197 7538 7715
= 132 17
* 132 198
= 7718 225
* 384 198
* 117 198
= 7720 7721
= 384 117
imp 7722 7723
* 532 198
= 7725 226
= 532 5
imp 7726 7727
all 7728
spec 234 132 2516
spec 7729 17 7730
spec 7724 1 7731
= 1026 258
= 3753 1
* 5 132
* 17 384
= 7736 1
= 539 1
= 1 368
= 258 911
spec 66 17 2516
spec 7740 5 7741
refl 69
law 7743
subst 7739 69 4150 7742 7744
* 17 117
= 1 7746
imp 1781 1353
imp 7748 89
imp 7749 89
imp 753 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 2894 960
imp 3884 960
imp 1407 2912
all 7761
all 7762
imp 7763 1427
imp 7764 89
imp 7765 89
imp 753 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 4842
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 6241
imp 7780 89
imp 7781 89
imp 7760 7782
imp 7783 89
imp 7784 89
imp 7759 7785
imp 7786 89
imp 3882 1517
imp 4988 1517
imp 3200 3378
all 7790
all 7791
imp 7792 3220
imp 7793 89
imp 7794 89
imp 753 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 6306
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 6319
imp 7809 89
imp 7810 89
imp 7789 7811
imp 7812 89
imp 7813 89
imp 7788 7814
imp 7815 89
imp 7774 4841
imp 7816 7817
imp 5169 1827
imp 5051 1827
imp 3252 5187
all 7821
all 7822
imp 7823 3272
imp 7824 89
imp 7825 89
imp 753 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 7649
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 7657
imp 7840 89
imp 7841 89
imp 7820 7842
imp 7843 89
imp 7844 89
imp 7819 7845
imp 7846 89
imp 7803 5029
imp 7847 7848
all 7849
imp 5115 958
= 1013 966
imp 7852 89
imp 7684 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 5124 6100
imp 6093 7859
imp 7860 89
imp 7858 7861
imp 7862 89
imp 7863 89
imp 7851 7864
imp 7865 89
imp 7866 89
imp 7670 7867
imp 7868 89
imp 5242 5092
imp 7869 7870
all 7871
all 7872
imp 6139 958
imp 965 6157
all 7875
all 7876
imp 7877 1001
imp 7878 89
imp 7879 89
imp 753 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 1015
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 1025 6186
imp 6180 7894
imp 7895 89
imp 7893 7896
imp 7897 89
imp 7898 89
imp 961 7899
imp 7900 89
imp 7901 89
imp 7874 7902
imp 7903 89
imp 7480 1074
imp 7904 7905
all 7906
all 7907
all 7908
spec 1080 539 2516
spec 7909 532 7910
spec 7873 117 7911
spec 7850 17 7912
spec 7818 5 7913
mp 7787 7914 2516
imp 531 2912
all 7916
all 7917
= 1729 2146
imp 7919 89
all 7920
imp 7921 89
+ 2151 384
= 17 7923
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 7922 7928
imp 7929 89
imp 7930 89
imp 7918 7931
imp 7932 89
imp 7933 89
imp 753 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7615 5005
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
= 3395 532
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 5011 7952
imp 3361 7953
imp 7954 89
imp 7947 7955
imp 7956 89
imp 7957 89
imp 7601 7958
imp 7959 89
imp 7960 89
imp 7600 7961
imp 7962 89
imp 7803 5030
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 7416
imp 7969 89
imp 7970 89
imp 7789 7971
imp 7972 89
imp 7973 89
imp 7788 7974
imp 7975 89
= 532 132
imp 7976 7977
imp 7963 7978
imp 5169 4988
imp 5051 4988
= 174 2896
imp 7982 89
all 7983
imp 7984 89
imp 7985 5187
all 7986
all 7987
s 1519
* 7989 5
s 7990
= 685 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 117
= 17 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
imp 8004 89
imp 7988 8005
imp 8006 89
imp 8007 89
imp 753 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
= 4165 1043
imp 8017 89
imp 8016 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
= 5211 539
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 5074 8028
imp 5210 8029
imp 8030 89
imp 8023 8031
imp 8032 89
imp 8033 89
imp 7981 8034
imp 8035 89
imp 8036 89
imp 7980 8037
imp 8038 89
= 539 5
imp 7444 8040
imp 8039 8041
all 8042
imp 6047 5051
imp 5115 5051
= 174 3362
imp 8046 89
all 8047
imp 8048 89
imp 8049 6067
all 8050
all 8051
s 1762
* 8053 5
s 8054
= 685 8055
imp 8056 89
all 8057
imp 8058 89
* 1 8055
+ 8060 117
= 17 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8059 8066
imp 8067 89
imp 8068 89
imp 8052 8069
imp 8070 89
imp 8071 89
imp 753 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 5118
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 6480
imp 8086 89
imp 8087 89
imp 8045 8088
imp 8089 89
imp 8090 89
imp 8044 8091
imp 8092 89
imp 7480 5143
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 5124 7490
imp 6093 8099
imp 8100 89
imp 8098 8101
imp 8102 89
imp 8103 89
imp 5141 8104
imp 8105 89
imp 8106 89
imp 7466 8107
imp 8108 89
= 710 5
imp 8109 8110
imp 8093 8111
all 8112
all 8113
= 966 0
imp 8115 960
= 911 1519
imp 8117 89
imp 6547 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8115 89
imp 8124 6557
imp 6180 8125
imp 8126 89
imp 8123 8127
imp 8128 89
imp 8129 89
imp 8116 8130
imp 8131 89
imp 8132 89
imp 6533 8133
imp 8134 89
imp 6139 1086
imp 8115 1086
imp 864 6157
all 8138
all 8139
imp 8140 899
imp 8141 89
imp 8142 89
imp 753 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
= 64 1519
imp 8152 89
imp 8151 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
= 6181 5
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8124 8163
imp 6180 8164
imp 8165 89
imp 8158 8166
imp 8167 89
imp 8168 89
imp 8137 8169
imp 8170 89
imp 8171 89
imp 8136 8172
imp 8173 89
imp 8174 1618
imp 8135 8175
all 8176
all 8177
all 8178
+ 2896 1
= 8180 51
imp 8181 89
all 8182
imp 8183 89
imp 8184 960
v n18
* 5 8186
s 8187
+ 8188 1
= 8189 763
imp 8190 89
all 8191
imp 8192 89
+ 768 8187
= 132 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8193 8199
imp 8200 89
imp 345 8201
imp 1407 8202
all 8203
all 8204
imp 8205 1427
imp 8206 89
imp 8207 89
imp 753 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 1551
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
= 738 2896
imp 8222 89
all 8223
imp 8224 89
* 2896 1
= 8226 117
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 1561 8231
imp 8225 8232
imp 8233 89
imp 8221 8234
imp 8235 89
imp 8236 89
imp 1518 8237
imp 8238 89
imp 8239 89
imp 8185 8240
imp 8241 89
imp 8184 1086
imp 864 8202
all 8244
all 8245
imp 8246 899
imp 8247 89
imp 8248 89
imp 753 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 1596
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
= 8226 5
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 1561 8267
imp 8225 8268
imp 8269 89
imp 8262 8270
imp 8271 89
imp 8272 89
imp 1580 8273
imp 8274 89
imp 8275 89
imp 8243 8276
imp 8277 89
imp 8278 1618
imp 8242 8279
all 8280
all 8281
all 8282
all 8283
spec 1625 539 2516
spec 8284 532 8285
spec 8179 384 8286
spec 8114 132 8287
spec 8043 117 8288
spec 7979 17 8289
mp 7597 8290 2516
mp 7787 8291 2516
subst 7942 384 117 8292 2516
mp 7758 7915 8293
refl 4150
law 8295
subst 7747 4150 532 8294 8296
subst 7738 4150 69 7745 8297
imp 7576 4945
imp 7963 8299
imp 8016 7649
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 7657
imp 8306 89
imp 8307 89
imp 7981 8308
imp 8309 89
imp 8310 89
imp 7980 8311
imp 8312 89
imp 7615 5029
imp 8313 8314
all 8315
spec 7873 384 7911
spec 8316 132 8317
spec 8300 5 8318
mp 7597 8319 2516
mp 6868 8320 2516
subst 7737 532 69 8298 8321
= 1026 4944
spec 66 132 2516
spec 8323 5 8324
subst 7734 7735 69 8322 8325
subst 7733 5 198 2516 8326
mp 7719 7732 8327
mp 7717 2516 8328
intro 8329
gen 8330
mp 201 7716 8331
intro 8332
dne 8333
mp 1618 2516 8334
intro 8335
gen 8336
mp 7532 7537 8337
intro 8338
dne 8339
intro 8340
intro 8341
gen 8342
gen 8343
gen 8344
gen 8345
gen 8346
gen 8347
mp 1991 7530 8348
intro 8349
imp 1012 249
imp 2007 249
all 8352
= 236 384
imp 8354 89
all 8355
imp 8356 89
spec 1641 132 2516
= 0 132
imp 8359 89
= 2 384
imp 8361 89
all 8362
imp 8363 89
spec 2669 132 2670
spec 102 132 2516
mp 8364 8365 8366
subst 196 0 132 2516 2675
mp 1517 2516 8368
intro 8369
mp 8360 8367 8370
mp 8357 8358 8371
spec 8353 17 8372
spec 8351 1 8373
mp 1073 8374 2516
mp 249 2516 8375
intro 8376
imp 757 982
all 8378
all 8379
imp 8380 793
imp 8381 89
imp 8382 89
imp 753 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 805
spec 807 132 2516
spec 8392 1 8393
imp 1549 1596
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 1609
imp 8400 89
imp 8401 89
imp 1518 8402
imp 8403 89
imp 8404 89
imp 1516 8405
imp 8406 89
imp 8407 1516
imp 1861 1826
all 8409
spec 2955 117 2956
spec 8410 17 8411
spec 8408 5 8412
mp 1042 8413 2516
mp 957 8414 2970
subst 2799 17 0 8415 2516
mp 3043 8394 8416
subst 2034 1 51 8417 3064
spec 240 0 2516
subst 249 51 1 8418 8419
mp 249 2516 8420
intro 8421
mp 1561 8377 8422
intro 8423
dne 8424
intro 8425
intro 8426
gen 8427
gen 8428
gen 8429
gen 8430
gen 8431
mp 1982 8350 8432
intro 8433
imp 5469 960
= 64 5471
imp 8436 89
imp 1549 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 5479 1606
imp 1560 8443
imp 8444 89
imp 8442 8445
imp 8446 89
imp 8447 89
imp 8435 8448
imp 8449 89
imp 8450 89
imp 1516 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
= 17 1966
imp 1629 8457
imp 8456 8458
imp 5468 8459
imp 5524 958
= 64 5526
imp 8462 89
imp 1792 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 5534 1811
imp 1804 8469
imp 8470 89
imp 8468 8471
imp 8472 89
imp 8473 89
imp 8461 8474
imp 8475 89
imp 8476 89
imp 1759 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 1864 1967
imp 8482 8483
imp 5523 8484
all 8485
imp 5581 958
= 64 5583
imp 8488 89
imp 7269 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 5591 2941
imp 2935 8495
imp 8496 89
imp 8494 8497
imp 8498 89
imp 8499 89
imp 8487 8500
imp 8501 89
imp 8502 89
imp 7258 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 7387 89
all 8509
imp 8510 89
imp 8511 1967
imp 8508 8512
imp 5578 8513
all 8514
all 8515
imp 5648 958
= 64 5664
imp 8518 89
imp 6304 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 5672 3400
imp 3361 8525
imp 8526 89
imp 8524 8527
imp 8528 89
imp 8529 89
imp 8517 8530
imp 8531 89
imp 8532 89
imp 6289 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 7424 89
all 8539
imp 8540 89
imp 8541 1866
imp 8538 8542
imp 5645 8543
all 8544
all 8545
all 8546
imp 1025 8547
imp 1024 8548
imp 7647 1795
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 1805 5252
imp 5210 8555
imp 8556 89
imp 8554 8557
imp 8558 89
imp 8559 89
imp 1761 8560
imp 8561 89
imp 8562 89
imp 7632 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 5242 1844
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 1850 5252
imp 5210 8574
imp 8575 89
imp 8573 8576
imp 8577 89
imp 8578 89
imp 1828 8579
imp 8580 89
imp 8581 89
imp 5228 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 1866
imp 8568 8588
imp 5734 8589
all 8590
all 8591
all 8592
imp 1728 8593
imp 1560 8594
all 8595
spec 1876 117 2516
spec 8596 17 8597
spec 8549 51 8598
mp 1098 8599 2516
mp 1099 8600 2516
spec 8516 117 8601
spec 8486 5 8602
spec 8460 1 8603
mp 5441 8604 5808
mp 1942 8605 2516
mp 1965 8606 2516
intro 8607
intro 8608
gen 8609
gen 8610
intro 8611
intro 8612
gen 8613
gen 8614
mp 1975 8434 8615
intro 8616
imp 1881 777
all 8618
all 8619
imp 8620 1900
imp 8621 89
imp 8622 89
imp 753 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
* 117 132
s 8632
+ 8633 1
= 8634 1886
imp 8635 89
all 8636
imp 8637 89
+ 1891 8632
= 17 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8638 8644
imp 8645 89
imp 8646 89
imp 8620 8647
imp 8648 89
imp 8649 89
imp 753 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 804 8658
spec 1257 1 2516
spec 1256 0 8660
spec 8659 51 8661
spec 1171 1 2516
mp 1171 8662 8663
subst 8631 55 1 3635 8664
gen 8665
mp 1912 8617 8666
intro 8667
+ 5 132
= 17 8669
imp 5823 960
imp 7774 5979
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 5987
imp 8677 89
imp 8678 89
imp 8671 8679
imp 8680 89
imp 8681 89
imp 7759 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 6042 89
all 8688
imp 8689 89
+ 17 384
= 1 8691
imp 8690 8692
= 8669 0
imp 1758 8694
imp 1760 8694
+ 539 966
= 174 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 1778
all 8702
all 8703
+ 384 710
s 8705
* 8706 5
s 8707
= 685 8708
imp 8709 89
all 8710
imp 8711 89
* 1 8708
+ 8713 117
= 17 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8712 8719
imp 8720 89
imp 8721 89
imp 8704 8722
imp 8723 89
imp 8724 89
imp 753 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 1795
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 1814
imp 8739 89
imp 8740 89
imp 8696 8741
imp 8742 89
imp 8743 89
imp 8695 8744
imp 8745 89
= 8691 0
imp 2894 8747
imp 5823 8747
+ 710 1519
= 174 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 2912
all 8755
all 8756
+ 532 1043
s 8758
* 8759 5
s 8760
= 685 8761
imp 8762 89
all 8763
imp 8764 89
* 1 8761
+ 8766 117
= 17 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8765 8772
imp 8773 89
imp 8774 89
imp 8757 8775
imp 8776 89
imp 8777 89
imp 753 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 5979
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 5987
imp 8792 89
imp 8793 89
imp 8749 8794
imp 8795 89
imp 8796 89
imp 8748 8797
imp 8798 89
imp 5996 1086
= 64 5998
imp 8801 89
imp 5242 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 6006 5252
imp 5210 8808
imp 8809 89
imp 8807 8810
imp 8811 89
imp 8812 89
imp 8800 8813
imp 8814 89
imp 8815 89
imp 5228 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
+ 117 532
= 1 8822
imp 8821 8823
all 8824
imp 8799 8825
imp 6049 1086
= 64 6082
imp 8828 89
imp 7480 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 6094 7490
imp 6093 8835
imp 8836 89
imp 8834 8837
imp 8838 89
imp 8839 89
imp 8827 8840
imp 8841 89
imp 8842 89
imp 7466 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 1630
all 8849
imp 6042 8850
all 8851
imp 8151 1596
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 1561 8163
imp 6180 8858
imp 8859 89
imp 8857 8860
imp 8861 89
imp 8862 89
imp 1580 8863
imp 8864 89
imp 8865 89
imp 8136 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 1630
all 8872
imp 6134 8873
all 8874
all 8875
spec 1636 532 2516
spec 8876 1228 8877
spec 8852 8669 8878
spec 8826 1 8879
imp 7269 4863
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 5618
imp 8886 89
imp 8887 89
imp 4943 8888
imp 8889 89
imp 8890 89
imp 7258 8891
imp 8892 89
imp 6264 8747
= 1013 814
imp 8895 89
imp 8786 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 6273 5615
imp 2935 8902
imp 8903 89
imp 8901 8904
imp 8905 89
imp 8906 89
imp 8894 8907
imp 8908 89
imp 8909 89
imp 8748 8910
imp 8911 89
imp 6263 8912
imp 8893 8913
imp 3893 8914
imp 2935 8915
imp 3882 1657
imp 6330 1657
imp 1666 3378
all 8919
all 8920
imp 8921 1687
imp 8922 89
imp 8923 89
imp 753 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
= 911 865
imp 8933 89
imp 8932 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 6376 5129
imp 3361 8940
imp 8941 89
imp 8939 8942
imp 8943 89
imp 8944 89
imp 8918 8945
imp 8946 89
imp 8947 89
imp 8917 8948
imp 8949 89
imp 4109 8950
imp 7408 8951
imp 5011 8952
imp 3361 8953
all 8954
imp 5169 1517
imp 3200 5187
all 8957
all 8958
imp 8959 3220
imp 8960 89
imp 8961 89
imp 753 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 5068
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 6401
imp 8976 89
imp 8977 89
imp 5052 8978
imp 8979 89
imp 8980 89
imp 8956 8981
imp 8982 89
+ 132 5
= 8984 0
imp 5169 8985
imp 6412 8985
+ 966 539
= 174 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 5187
all 8993
all 8994
+ 710 384
s 8996
* 8997 5
s 8998
= 685 8999
imp 9000 89
all 9001
imp 9002 89
* 1 8999
+ 9004 117
= 17 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9003 9010
imp 9011 89
imp 9012 89
imp 8995 9013
imp 9014 89
imp 9015 89
imp 753 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 6429
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 6438
imp 9030 89
imp 9031 89
imp 8987 9032
imp 9033 89
imp 9034 89
imp 8986 9035
imp 9036 89
imp 5663 9037
imp 8983 9038
imp 5074 9039
imp 5210 9040
all 9041
all 9042
spec 6532 5 6609
spec 9043 1 9044
spec 8955 132 9045
spec 8916 117 9046
mp 1804 9047 2516
mp 1850 9048 2516
mp 1861 9049 2516
mp 6233 9050 2516
mp 8746 8880 9051
spec 8693 17 9052
mp 8687 9053 2516
mp 8670 2516 9054
intro 9055
gen 9056
mp 1863 2516 9057
intro 9058
dne 9059
intro 9060
intro 9061
intro 9062
gen 9063
gen 9064
gen 9065
intro 9066
intro 9067
gen 9068
gen 9069
gen 9070
mp 1877 8668 9071
intro 9072
= 138 0
imp 1758 9074
= 1141 0
imp 9076 9074
+ 966 710
= 174 9078
imp 9079 89
all 9080
imp 9081 89
imp 9082 1778
all 9083
all 9084
s 1291
* 9086 5
s 9087
= 685 9088
imp 9089 89
all 9090
imp 9091 89
* 1 9088
+ 9093 117
= 17 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 9092 9099
imp 9100 89
imp 9101 89
imp 9085 9102
imp 9103 89
imp 9104 89
imp 753 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
* 17 532
= 1659 9114
imp 9115 89
imp 9113 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9076 89
imp 9122 7549
imp 1804 9123
imp 9124 89
imp 9121 9125
imp 9126 89
imp 9127 89
imp 9077 9128
imp 9129 89
imp 9130 89
imp 9075 9131
imp 9132 89
= 2890 5
imp 9134 89
all 9135
imp 9136 89
imp 9137 2655
imp 2935 9138
spec 4372 532 4373
spec 9139 51 9140
mp 1804 9141 2516
mp 1758 9142 2516
mp 4366 4367 9143
intro 9144
dne 9145
intro 9146
mp 9075 2516 9147
= 0 1141
= 236 9114
imp 9150 89
all 9151
imp 9152 89
spec 5382 1141 5383
= 236 532
imp 9155 89
all 9156
imp 9157 89
= 236 153
imp 9159 89
all 9160
imp 9161 89
imp 249 9162
imp 513 9163
spec 256 5 2516
spec 9164 384 9165
imp 1583 935
imp 9167 89
imp 9168 89
imp 753 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 1792 249
imp 4109 249
all 9179
spec 1641 532 2516
spec 5390 532 5395
mp 5388 9182 5397
mp 1804 9183 2516
mp 6619 9181 9184
spec 9180 17 9185
spec 9178 5 9186
mp 9177 9187 2516
mp 245 9166 9188
= 0 384
imp 9190 89
= 2 532
imp 9192 89
all 9193
imp 9194 89
spec 2669 384 2670
spec 102 384 2516
mp 9195 9196 9197
subst 196 0 384 2516 2675
mp 1827 2516 9199
intro 9200
mp 9191 9198 9201
mp 9158 9189 9202
mp 9153 9154 9203
= 1 9114
refl 1141
law 9206
subst 9205 1141 0 2516 9207
mp 9149 9204 9208
intro 9209
mp 9076 9210 2516
intro 9211
dne 9212
intro 9213
mp 9077 2516 9214
= 8634 1673
imp 9216 89
all 9217
imp 9218 89
+ 1678 8632
= 17 9220
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 9219 9225
imp 9226 89
imp 9227 89
imp 1669 9228
imp 9229 89
imp 9230 89
imp 753 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
* 64 117
= 9240 1141
imp 9241 89
imp 9239 9242
imp 9243 89
spec 9119 64 2516
s 1917
+ 9246 1
= 9247 9088
imp 9248 89
all 9249
imp 9250 89
+ 9093 1917
= 17 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 89
imp 9085 9260
imp 9261 89
imp 9262 89
imp 753 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 1792 9271
+ 1519 532
= 174 9273
imp 9274 89
all 9275
imp 9276 89
imp 9277 2912
all 9278
all 9279
+ 1043 132
s 9281
* 9282 5
s 9283
= 1301 9284
imp 9285 89
all 9286
imp 9287 89
* 1 9284
+ 9289 1299
= 17 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9288 9295
imp 9296 89
imp 9297 89
imp 9280 9298
imp 9299 89
imp 9300 89
imp 753 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 4109 9309
all 9310
+ 1762 532
= 174 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 3378
all 9317
all 9318
+ 966 132
s 9320
* 9321 5
s 9322
= 1301 9323
imp 9324 89
all 9325
imp 9326 89
* 1 9323
+ 9328 1299
= 17 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9327 9334
imp 9335 89
imp 9336 89
imp 9319 9337
imp 9338 89
imp 9339 89
imp 753 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 5663 9348
all 9349
all 9350
imp 6263 9351
imp 1295 5187
all 9353
all 9354
imp 9355 1319
imp 9356 89
imp 9357 89
imp 753 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 5749 9366
all 9367
all 9368
imp 4109 9369
all 9370
spec 1336 532 2516
spec 9371 132 9372
spec 9352 1 9373
mp 1549 9374 2516
spec 9311 17 9375
spec 9272 5 9376
mp 9177 9377 2516
mp 9239 2516 9378
* 4150 132
= 9380 1
* 5 911
* 17 7735
= 9383 70
refl 9382
law 9385
subst 9384 911 384 2516 9386
* 1 4506
= 1 9383
= 9383 1
* 4150 1
* 5 70
= 9391 9392
spec 85 5 4175
spec 9393 117 9394
* 59 117
* 69 132
= 9397 1659
= 70 1013
spec 66 5 2516
spec 9399 1 9400
refl 9396
law 9402
subst 9398 59 64 9401 9403
= 1 9397
* 153 1
* 117 59
= 9406 9407
all 9408
spec 86 5 2516
spec 9409 1 9410
spec 84 117 9411
subst 9405 9396 9382 9412 9403
subst 9390 9396 9240 9404 9413
subst 9390 9240 9388 9395 9414
subst 9389 9382 9388 9415 9386
subst 9381 9388 9382 9416 9395
subst 9381 9382 1141 9387 9417
mp 9241 9379 9418
intro 9419
mp 9244 9245 9420
intro 9421
mp 9121 2516 9422
imp 7576 3887
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 7379
imp 9429 89
imp 9430 89
imp 7562 9431
imp 9432 89
imp 9433 89
imp 7561 9434
imp 9435 89
imp 9436 7378
imp 7424 7415
all 9438
imp 6134 6125
all 9440
all 9441
spec 1120 532 2516
spec 9442 384 9443
spec 9439 132 9444
spec 9437 117 9445
mp 7560 9446 2516
mp 1804 9447 2516
mp 1850 9448 2516
intro 9449
intro 9450
mp 9124 9423 9451
intro 9452
mp 9127 9215 9453
intro 9454
mp 9130 9148 9455
intro 9456
intro 9457
mp 1550 2516 2516
intro 9459
intro 9460
mp 1552 2516 9461
intro 9462
dne 9463
mp 1550 9458 9464
intro 9465
mp 1549 2516 2516
intro 9467
intro 9468
mp 1552 2516 9469
intro 9470
dne 9471
mp 1549 9466 9472
intro 9473
mp 1553 9474 2516
mp 9133 2516 9475
intro 9476
gen 9477
mp 1555 2516 9478
intro 9479
dne 9480
intro 9481
mp 1569 2516 2516
intro 9483
intro 9484
mp 1571 2516 9485
intro 9486
dne 9487
mp 1569 9482 9488
intro 9489
mp 1556 2516 2516
intro 9491
intro 9492
mp 1571 2516 9493
intro 9494
dne 9495
mp 1556 9490 9496
intro 9497
mp 1572 2516 2516
intro 9499
intro 9500
mp 1574 2516 9501
intro 9502
dne 9503
mp 1572 9498 9504
intro 9505
mp 1518 2516 2516
intro 9507
intro 9508
mp 1574 2516 9509
intro 9510
dne 9511
mp 1518 9506 9512
intro 9513
mp 1575 2516 2516
intro 9515
intro 9516
mp 1577 2516 9517
intro 9518
dne 9519
mp 1575 9514 9520
intro 9521
mp 1516 2516 2516
intro 9523
intro 9524
mp 1577 2516 9525
intro 9526
dne 9527
mp 1516 9522 9528
intro 9529
mp 1578 9530 2516
intro 9531
intro 9532
intro 9533
intro 9534
gen 9535
gen 9536
gen 9537
gen 9538
gen 9539
gen 9540
mp 1727 9073 9541
intro 9542
imp 860 249
all 9544
imp 1639 9545
all 9546
imp 804 249
all 9548
ind 1639
imp 3617 793
imp 9551 89
imp 9552 89
imp 753 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 805
spec 807 5 2516
spec 9562 1 9563
mp 804 9564 2516
subst 2034 1 51 9565 3064
spec 97 51 2516
subst 249 51 1 9566 9567
intro 9568
gen 9569
mp 9549 9550 9570
imp 2711 880
all 9572
all 9573
imp 9574 2731
imp 9575 89
imp 9576 89
imp 753 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 5 1659
imp 9586 89
imp 2631 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9585 9592
imp 813 1059
all 9594
all 9595
imp 9596 849
imp 9597 89
imp 9598 89
imp 753 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
= 5 4944
imp 9608 89
imp 1396 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9607 9614
all 9615
spec 921 17 2516
spec 9616 5 9617
spec 9593 1 9618
mp 860 9619 2516
mp 912 2516 2516
intro 9621
intro 9622
mp 914 2516 9623
intro 9624
dne 9625
subst 1630 5 911 9626 5402
spec 256 1 2516
spec 255 117 9628
imp 2631 249
spec 9630 1 2516
mp 910 2516 2516
intro 9632
intro 9633
mp 914 2516 9634
intro 9635
dne 9636
mp 910 9631 9637
mp 249 9629 9638
mp 379 9639 2516
subst 249 911 5 9627 9640
mp 245 2516 9641
intro 9642
gen 9643
mp 917 9620 9644
intro 9645
dne 9646
intro 9647
gen 9648
intro 9649
gen 9650
mp 9547 9571 9651
intro 9652
gen 9653
mp 1642 9543 9654
intro 9655
= 5 117
= 17 132
imp 7351 9658
imp 7253 9659
imp 7387 1618
imp 7787 9661
all 9662
imp 7803 7392
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 7400
imp 9669 89
imp 9670 89
imp 7789 9671
imp 9672 89
imp 9673 89
imp 7788 9674
imp 9675 89
= 132 5
imp 7424 9677
imp 9676 9678
all 9679
all 9680
imp 7444 1618
imp 6409 9682
all 9683
all 9684
all 9685
imp 7501 1618
imp 7465 9687
all 9688
all 9689
all 9690
all 9691
spec 1625 384 2516
spec 9692 132 9693
spec 9686 5 9694
spec 9681 1 9695
spec 9663 117 9696
spec 9660 17 9697
mp 1617 9698 2516
mp 1578 9699 2516
mp 9657 2516 9700
intro 9701
gen 9702
mp 1628 2516 9703
intro 9704
dne 9705
intro 9706
gen 9707
intro 9708
gen 9709
gen 9710
gen 9711
gen 9712
mp 1637 9656 9713
intro 9714
imp 1515 89
= 25 132
imp 9717 89
all 9718
imp 9719 89
= 8 384
imp 9721 89
all 9722
imp 9723 89
imp 9724 4984
imp 2839 9725
spec 219 117 2516
spec 9726 5 9727
imp 1549 3287
all 9729
imp 9730 1444
imp 1444 9730
imp 9732 89
imp 9731 9733
all 7254
imp 1792 1843
all 9736
= 59 539
imp 9738 89
all 9739
imp 9740 89
imp 6263 9741
all 9742
imp 9743 3237
imp 3237 9743
imp 9745 89
imp 9744 9746
imp 9747 89
imp 1811 9748
imp 9737 9749
imp 1850 9750
imp 1804 9751
imp 2926 3886
all 9753
= 59 710
imp 9755 89
all 9756
imp 9757 89
imp 7576 9758
all 9759
imp 9760 3293
imp 3293 9760
imp 9762 89
imp 9761 9763
imp 9764 89
imp 2941 9765
imp 9754 9766
imp 3893 9767
imp 2935 9768
all 9769
imp 7615 517
all 9771
imp 9772 3346
imp 3346 9772
imp 9774 89
imp 9773 9775
imp 9776 89
imp 3400 9777
imp 3394 9778
imp 1099 9779
imp 3361 9780
all 9781
all 9782
imp 5242 1074
all 9784
imp 5201 517
all 9786
imp 9787 1444
imp 1444 9787
imp 9789 89
imp 9788 9790
imp 9791 89
imp 5252 9792
imp 9785 9793
imp 1099 9794
imp 5210 9795
all 9796
all 9797
all 9798
spec 1457 384 2516
spec 9799 117 9800
spec 9783 132 9801
spec 9770 5 9802
spec 9752 1 9803
imp 6808 89
= 7 539
imp 9806 89
all 9807
imp 9808 89
imp 9805 9809
spec 579 384 2516
spec 9810 51 9811
mp 9716 9812 2516
mp 1560 9804 9813
mp 1561 9814 2516
imp 1792 1844
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 1853
imp 9821 89
imp 9822 89
imp 7240 9823
imp 9824 89
imp 9825 89
imp 1759 9826
imp 9827 89
imp 9828 9737
imp 7387 9754
all 9830
imp 3392 1089
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 1099 3400
imp 3361 9837
imp 9838 89
imp 9836 9839
imp 9840 89
imp 9841 89
imp 1088 9842
imp 9843 89
imp 9844 89
imp 3883 9845
imp 9846 89
imp 9847 3394
all 9848
all 9849
spec 1463 384 2516
spec 9850 132 9851
spec 9831 5 9852
spec 9829 1 9853
mp 1617 9854 2516
mp 9735 9815 9855
imp 9828 1852
imp 7387 7378
all 9858
imp 9847 9838
all 9860
all 9861
spec 1120 384 2516
spec 9862 132 9863
spec 9859 5 9864
spec 9857 1 9865
mp 1617 9866 2516
mp 1560 9867 9813
mp 1561 9868 2516
mp 1606 9856 9869
mp 9731 2516 2516
intro 9871
intro 9872
mp 9734 9870 9873
intro 9874
dne 9875
imp 7351 9743
imp 2926 9758
all 9878
imp 7387 9879
all 9880
imp 3392 517
all 9882
imp 9847 9883
all 9884
all 9885
spec 1469 384 2516
spec 9886 132 9887
spec 9881 117 9888
spec 9877 17 9889
mp 1578 9890 2516
mp 9730 9876 9891
mp 1444 9728 9892
imp 1594 3287
all 9894
imp 9895 9720
imp 9720 9895
imp 9897 89
imp 9896 9898
imp 1549 1550
all 9900
imp 6263 1843
all 9902
imp 1792 9741
all 9904
= 118 384
imp 9906 89
all 9907
imp 9908 89
imp 9905 9909
imp 9909 9905
imp 9911 89
imp 9910 9912
imp 9913 89
imp 1811 9914
imp 9903 9915
imp 1850 9916
imp 1804 9917
imp 7774 9758
all 9919
imp 9920 1444
imp 1444 9920
imp 9922 89
imp 9921 9923
imp 9924 89
imp 2941 9925
imp 9754 9926
imp 3893 9927
imp 2935 9928
all 9929
imp 7803 517
all 9931
= 953 17
imp 9933 89
all 9934
imp 9935 89
imp 9932 9936
imp 9936 9932
imp 9938 89
imp 9937 9939
imp 9940 89
imp 3400 9941
imp 3394 9942
imp 1099 9943
imp 3361 9944
all 9945
all 9946
spec 9799 5 9800
spec 9947 132 9948
spec 9930 117 9949
spec 9918 17 9950
mp 1560 9951 9813
mp 1561 9952 2516
imp 7351 9903
spec 9831 117 9852
spec 9954 17 9955
mp 1578 9956 2516
mp 9901 9953 9957
imp 7351 1852
spec 9859 117 9864
spec 9959 17 9960
mp 1578 9961 2516
mp 1560 9962 9813
mp 1561 9963 2516
mp 1567 9958 9964
mp 9896 2516 2516
intro 9966
intro 9967
mp 9899 9965 9968
intro 9969
dne 9970
imp 9828 9905
spec 9881 5 9888
spec 9972 1 9973
mp 1617 9974 2516
mp 9895 9971 9975
mp 9720 9893 9976
mp 1618 2516 9977
intro 9978
imp 1594 1479
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 1489 1606
imp 1560 9985
imp 9986 89
imp 9984 9987
imp 9988 89
imp 9989 89
imp 1477 9990
imp 9991 89
imp 9992 89
imp 1579 9993
imp 9994 89
imp 1476 958
imp 1792 1479
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 1489 1811
imp 1804 10002
imp 10003 89
imp 10001 10004
imp 10005 89
imp 10006 89
imp 9996 10007
imp 10008 89
imp 10009 89
imp 1759 10010
imp 10011 89
imp 10012 958
imp 2926 1479
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 1489 2941
imp 2935 10019
imp 10020 89
imp 10018 10021
imp 10022 89
imp 10023 89
imp 1477 10024
imp 10025 89
imp 10026 89
imp 2895 10027
imp 10028 89
imp 10029 1086
all 10030
spec 1504 384 2516
spec 10031 5 10032
spec 10013 1 10033
imp 196 958
= 1013 5
imp 10036 89
imp 1792 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 197 2227
imp 1804 10043
imp 10044 89
imp 10042 10045
imp 10046 89
imp 10047 89
imp 10035 10048
imp 10049 89
imp 10050 89
imp 1759 10051
imp 10052 89
subst 10053 132 0 2516 2516
mp 9995 10034 10054
subst 1630 5 0 10055 5402
imp 1476 960
imp 1549 6722
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 1489 1567
imp 1560 10063
imp 10064 89
imp 10062 10065
imp 10066 89
imp 10067 89
imp 10057 10068
imp 10069 89
imp 10070 89
imp 1516 10071
imp 10072 89
imp 1476 1517
imp 6263 1479
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10079 10004
imp 10080 89
imp 10081 89
imp 10074 10082
imp 10083 89
imp 10084 89
imp 7337 10085
imp 10086 89
imp 10087 1517
spec 10031 117 10032
spec 10088 17 10089
imp 196 1517
= 1659 5
imp 10092 89
imp 6263 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 197 7549
imp 1804 10099
imp 10100 89
imp 10098 10101
imp 10102 89
imp 10103 89
imp 10091 10104
imp 10105 89
imp 10106 89
imp 7337 10107
imp 10108 89
subst 10109 132 0 2516 2516
mp 10073 10090 10110
subst 4984 0 5 10056 10111
mp 1618 2516 10112
intro 10113
mp 1561 9979 10114
intro 10115
dne 10116
mp 1618 2516 10117
intro 10118
imp 9828 1759
imp 7387 2895
all 10121
imp 9847 3883
all 10123
all 10124
spec 1509 384 2516
spec 10125 132 10126
spec 10122 5 10127
spec 10120 1 10128
mp 1617 10129 2516
mp 1515 10130 2516
subst 1630 5 0 10131 5402
imp 7351 7337
spec 10122 117 10127
spec 10133 17 10134
mp 1578 10135 2516
mp 1515 10136 2516
subst 4984 0 5 10132 10137
mp 1618 2516 10138
intro 10139
mp 9716 10119 10140
intro 10141
dne 10142
intro 10143
intro 10144
gen 10145
gen 10146
gen 10147
gen 10148
gen 10149
gen 10150
mp 1626 9715 10151
intro 10152
mp 1085 2516 2516
intro 10154
mp 1107 2516 2516
intro 10156
intro 10157
mp 1109 2516 10158
intro 10159
dne 10160
mp 1107 10155 10161
intro 10162
mp 1094 2516 2516
intro 10164
intro 10165
mp 1109 2516 10166
intro 10167
dne 10168
mp 1094 10163 10169
intro 10170
mp 1110 2516 2516
intro 10172
intro 10173
mp 1112 2516 10174
intro 10175
dne 10176
mp 1110 10171 10177
intro 10178
mp 1112 2516 4293
intro 10180
dne 10181
mp 1088 10179 10182
intro 10183
mp 1113 2516 2516
intro 10185
intro 10186
mp 1115 2516 10187
intro 10188
dne 10189
mp 1113 10184 10190
intro 10191
mp 1087 2516 2516
intro 10193
intro 10194
mp 1115 2516 10195
intro 10196
dne 10197
mp 1087 10192 10198
intro 10199
mp 1116 10200 2516
intro 10201
intro 10202
gen 10203
gen 10204
gen 10205
gen 10206
mp 1510 10153 10207
intro 10208
mp 1476 2516 2675
intro 10210
mp 1492 2516 2516
intro 10212
intro 10213
mp 1494 2516 10214
intro 10215
dne 10216
mp 1492 10211 10217
intro 10218
mp 1484 2516 2516
intro 10220
intro 10221
mp 1494 2516 10222
intro 10223
dne 10224
mp 1484 10219 10225
intro 10226
mp 1495 2516 2516
intro 10228
intro 10229
mp 1497 2516 10230
intro 10231
dne 10232
mp 1495 10227 10233
intro 10234
mp 1477 2516 2516
intro 10236
intro 10237
mp 1497 2516 10238
intro 10239
dne 10240
mp 1477 10235 10241
intro 10242
mp 1498 2516 2516
intro 10244
intro 10245
mp 1500 2516 10246
intro 10247
dne 10248
mp 1498 10243 10249
intro 10250
mp 1475 2516 2516
intro 10252
intro 10253
mp 1500 2516 10254
intro 10255
dne 10256
mp 1475 10251 10257
intro 10258
mp 1501 10259 2516
intro 10260
gen 10261
gen 10262
gen 10263
mp 1505 10209 10264
intro 10265
spec 515 5 2516
imp 1012 1014
imp 1578 10268
imp 6263 2217
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 2230
imp 10275 89
imp 10276 89
imp 7338 10277
imp 10278 89
imp 10279 89
imp 7337 10280
imp 10281 89
imp 1549 1595
imp 10282 10283
all 10284
imp 1842 1843
imp 8893 10286
all 10287
all 10288
imp 6304 1015
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 1025 5699
imp 3361 10295
imp 10296 89
imp 10294 10297
imp 10298 89
imp 10299 89
imp 961 10300
imp 10301 89
imp 10302 89
imp 6289 10303
imp 10304 89
imp 10305 3304
all 10306
all 10307
all 10308
spec 1080 132 2516
spec 10309 117 10310
spec 10289 17 10311
spec 10285 5 10312
spec 10269 1 10313
mp 1042 10314 2516
mp 1073 10315 2516
mp 1074 10267 10316
intro 10317
intro 10318
gen 10319
intro 10320
gen 10321
gen 10322
gen 10323
gen 10324
mp 1470 10266 10325
intro 10326
intro 10316
gen 10328
intro 10329
gen 10330
gen 10331
gen 10332
gen 10333
mp 1464 10327 10334
intro 10335
imp 1396 89
all 10337
imp 2007 89
all 10339
imp 10340 89
spec 1262 132 2516
spec 10341 5 10342
imp 3231 89
all 10344
spec 7535 132 7536
= 4150 132
* 17 539
* 10348 1
= 10349 384
imp 10350 89
all 10351
imp 10352 89
= 10349 7746
imp 10354 89
all 10355
imp 10356 89
* 117 710
* 10358 1
= 10359 153
imp 10360 89
all 10361
imp 10362 89
imp 10363 2940
imp 1099 10364
* 151 1
= 10366 3743
imp 10367 89
all 10368
imp 10369 89
imp 10370 1267
imp 1025 10371
all 10372
spec 1381 5 2516
spec 10373 532 10374
spec 10365 17 10375
spec 49 17 2516
subst 6721 0 5 5403 10377
subst 7747 4150 132 2516 8296
subst 4212 4150 0 10378 10379
mp 1517 2516 10380
intro 10381
mp 1728 10376 10382
= 10359 5
imp 10384 89
all 10385
imp 10386 89
subst 10387 132 4150 10379 2516
mp 10357 10383 10388
mp 2199 2516 10389
intro 10390
= 10349 5
imp 10392 89
all 10393
imp 10394 89
= 10359 17
imp 10396 89
all 10397
imp 10398 89
imp 1267 10387
imp 10399 10400
* 132 1043
* 10402 1
= 10403 17
imp 10404 89
all 10405
imp 10406 89
= 10403 5
imp 10408 89
all 10409
imp 10410 89
imp 1267 10411
imp 10407 10412
all 10413
spec 1275 758 2516
spec 10414 1 10415
spec 10401 132 10416
imp 3972 1535
all 10418
all 10419
s 10402
+ 10421 1
= 10422 3978
imp 10423 89
all 10424
imp 10425 89
+ 3983 10402
= 17 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 10426 10432
imp 10433 89
imp 10434 89
imp 10420 10435
imp 10436 89
imp 10437 89
imp 753 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
= 582 532
imp 10447 89
all 10448
imp 10449 89
= 1729 539
imp 10451 89
all 10452
imp 10453 89
imp 3917 1778
all 10455
all 10456
* 384 966
s 10458
+ 10459 1
= 10460 3923
imp 10461 89
all 10462
imp 10463 89
+ 3928 10458
= 17 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10464 10470
imp 10471 89
imp 10472 89
imp 10457 10473
imp 10474 89
imp 10475 89
imp 753 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 3283 10387
imp 10484 10485
imp 10454 10486
= 4744 710
imp 10488 89
all 10489
imp 10490 89
= 174 3313
imp 10492 89
all 10493
imp 10494 89
imp 10495 2912
all 10496
all 10497
s 3204
* 10499 5
s 10500
= 582 10501
imp 10502 89
all 10503
imp 10504 89
* 1 10501
+ 10506 132
= 17 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 10505 10512
imp 10513 89
imp 10514 89
imp 10498 10515
imp 10516 89
imp 10517 89
imp 753 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 3340 1267
imp 10526 10527
imp 10491 10528
all 10529
= 174 7989
imp 10531 89
all 10532
imp 10533 89
imp 10534 3378
all 10535
all 10536
s 3256
* 10538 5
s 10539
= 582 10540
imp 10541 89
all 10542
imp 10543 89
* 1 10540
+ 10545 132
= 17 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10544 10551
imp 10552 89
imp 10553 89
imp 10537 10554
imp 10555 89
imp 10556 89
imp 753 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 3392 1267
imp 10565 10566
imp 4762 10567
all 10568
all 10569
imp 7636 1353
imp 10571 89
imp 10572 89
imp 753 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 5242 1267
imp 10581 10582
imp 137 10583
all 10584
all 10585
all 10586
spec 1371 532 2516
spec 10587 303 10588
spec 10570 384 10589
spec 10530 758 10590
spec 10487 1 10591
= 1511 132
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
spec 9810 117 9811
mp 10597 10598 2516
mp 10450 10592 10599
imp 2843 1353
imp 10601 89
imp 10602 89
imp 753 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
= 4070 3923
imp 10612 89
all 10613
imp 10614 89
+ 3928 4068
= 17 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 10615 10621
imp 10622 89
imp 10623 89
imp 10457 10624
imp 10625 89
imp 10626 89
imp 753 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 5003 10635
spec 4141 117 4142
spec 10636 5 10637
mp 10611 10638 2516
mp 10446 10600 10639
mp 3231 10640 2516
mp 10395 10417 10641
spec 3288 1 2516
mp 3231 10643 2516
mp 388 10642 10644
mp 10353 10391 10645
intro 10646
imp 5003 1550
spec 10648 5 2516
mp 10611 10649 2516
mp 10347 10647 10650
mp 89 2516 10651
intro 10652
gen 10653
mp 10345 10346 10654
intro 10655
dne 10656
mp 89 2516 10657
intro 10658
gen 10659
mp 10338 10343 10660
intro 10661
dne 10662
intro 10663
dne 10664
intro 10665
mp 1445 2516 10666
imp 2854 89
all 10668
spec 7535 17 7536
= 70 384
imp 10671 89
all 10672
imp 10673 89
imp 1267 1104
imp 2105 10675
all 10676
spec 1275 5 2516
spec 10677 1 10678
spec 1273 132 10679
imp 3203 6857
imp 10681 89
imp 10682 89
imp 753 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
= 1754 384
imp 10692 89
all 10693
imp 10694 89
= 1729 3258
imp 10696 89
all 10697
imp 10698 89
+ 3263 384
= 17 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10699 10705
imp 10706 89
imp 10707 89
imp 3255 10708
imp 10709 89
imp 10710 89
imp 753 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 5003 1271
imp 10719 10720
imp 10695 10721
= 2890 532
imp 10723 89
all 10724
imp 10725 89
= 582 3315
imp 10727 89
all 10728
imp 10729 89
+ 3320 132
= 17 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10730 10736
imp 10737 89
imp 10738 89
imp 3312 10739
imp 10740 89
imp 10741 89
imp 753 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 5066 1267
imp 10750 10751
imp 10726 10752
all 10753
= 3878 117
imp 10755 89
all 10756
imp 10757 89
imp 7985 3378
all 10759
all 10760
= 582 7991
imp 10762 89
all 10763
imp 10764 89
+ 7996 132
= 17 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10765 10771
imp 10772 89
imp 10773 89
imp 10761 10774
imp 10775 89
imp 10776 89
imp 753 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 10566
imp 10758 10786
all 10787
all 10788
spec 10587 384 10588
spec 10789 117 10790
spec 10754 5 10791
spec 10722 1 10792
mp 10596 10793 2516
mp 10691 10794 2516
mp 2854 10795 2516
mp 1267 10680 10796
spec 386 17 2516
spec 10648 1 2516
mp 2854 10799 2516
mp 1014 10798 10800
intro 10801
mp 388 10797 10802
mp 10674 2516 10803
intro 10804
gen 10805
mp 10669 10670 10806
intro 10807
dne 10808
intro 10809
gen 10810
intro 10811
mp 1446 10667 10812
intro 10813
intro 10814
intro 10815
intro 10816
intro 10817
gen 10818
gen 10819
gen 10820
gen 10821
gen 10822
mp 1458 10336 10823
intro 10824
spec 260 1 2516
= 132 198
imp 10827 89
all 10828
spec 203 117 2516
mp 1025 10830 2516
= 153 17
* 153 198
= 10833 225
* 151 198
= 10835 7721
= 151 117
imp 10836 10837
* 1299 198
= 10839 226
= 1299 5
imp 10840 10841
all 10842
spec 234 153 2516
spec 10843 17 10844
spec 10838 1 10845
= 10366 258
* 151 384
= 10848 1
* 1917 5
* 1920 17
= 10851 1
spec 8323 17 8324
subst 10852 151 4511 10853 2516
* 5 8632
= 1 10851
* 8632 5
* 132 384
* 10858 17
= 10859 1
* 117 7735
* 132 7736
= 10862 1
* 4506 132
* 4511 1
* 17 1100
= 10865 10866
spec 9409 117 9410
spec 10867 132 10868
* 153 132
= 10848 4944
refl 10870
law 10872
subst 10871 153 4506 4520 10873
= 1 10848
* 132 70
= 10366 10876
* 3782 1
* 384 59
= 10878 10879
all 10880
spec 86 117 2516
spec 10881 5 10882
spec 10877 132 10883
subst 10875 10870 10861 10884 10873
subst 10863 10870 10864 10874 10885
subst 10863 10864 10855 10869 10886
* 117 3743
* 132 3753
= 10889 1100
refl 10888
law 10891
subst 10890 3743 7735 8325 10892
* 10858 1
* 132 1026
= 10894 10895
spec 10881 132 10882
spec 10896 5 10897
subst 10860 10888 10861 10893 10898
subst 10860 10861 10855 10887 10899
= 10851 1013
spec 8323 117 8324
refl 10850
law 10903
subst 10901 1917 8632 10902 10904
subst 10852 10857 10855 10900 10905
subst 10856 10850 10855 10906 10904
subst 10849 10864 10855 10869 10874
subst 10849 10855 10850 10907 10908
subst 10849 10850 4511 10854 10909
subst 10847 132 198 2516 10910
mp 10834 10846 10911
mp 10832 2516 10912
intro 10913
gen 10914
mp 10829 10831 10915
intro 10916
dne 10917
mp 1264 10826 10918
intro 10919
mp 262 2516 10920
intro 10921
gen 10922
mp 1376 2516 10923
intro 10924
dne 10925
intro 10926
intro 10927
gen 10928
gen 10929
gen 10930
mp 1382 10825 10931
intro 10932
spec 7535 1 7536
= 1729 1413
imp 10935 89
all 10936
imp 10937 89
+ 1418 384
= 17 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
imp 10946 89
imp 1538 10947
imp 10948 89
imp 10949 89
imp 753 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
s 4153
+ 10959 1
= 10960 1413
imp 10961 89
all 10962
imp 10963 89
+ 1418 4153
= 17 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 10964 10970
imp 10971 89
imp 10972 89
imp 1538 10973
imp 10974 89
imp 10975 89
imp 753 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
s 4221
+ 10985 1
= 10986 3206
imp 10987 89
all 10988
imp 10989 89
+ 3211 4221
= 17 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10990 10996
imp 10997 89
imp 10998 89
imp 6252 10999
imp 11000 89
imp 11001 89
imp 753 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 6263 3845
imp 11010 11011
= 582 3258
imp 11013 89
all 11014
imp 11015 89
+ 3263 132
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11024 89
imp 7565 11025
imp 11026 89
imp 11027 89
imp 753 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 7576 109
imp 11036 11037
all 11038
imp 3381 935
imp 11040 89
imp 11041 89
imp 753 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 3392 109
imp 11050 11051
all 11052
all 11053
spec 951 532 2516
spec 11054 132 11055
spec 11039 258 11056
spec 11012 17 11057
imp 531 1778
all 11059
all 11060
= 10986 2146
imp 11062 89
all 11063
imp 11064 89
+ 2151 4221
= 17 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11065 11071
imp 11072 89
imp 11073 89
imp 11061 11074
imp 11075 89
imp 11076 89
imp 753 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
+ 1519 539
= 174 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 1778
all 11091
all 11092
* 539 117
s 11094
+ 11095 1
+ 1043 384
s 11097
* 11098 5
s 11099
= 11096 11100
imp 11101 89
all 11102
imp 11103 89
* 1 11100
+ 11105 11094
= 17 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11104 11111
imp 11112 89
imp 11113 89
imp 11093 11114
imp 11115 89
imp 11116 89
imp 753 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 1842 11125
imp 9316 2912
all 11127
all 11128
* 710 117
s 11130
+ 11131 1
= 11132 9323
imp 11133 89
all 11134
imp 11135 89
+ 9328 11130
= 17 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11136 11142
imp 11143 89
imp 11144 89
imp 11129 11145
imp 11146 89
imp 11147 89
imp 753 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 4109 11156
all 11157
= 4744 3206
imp 11159 89
all 11160
imp 11161 89
+ 3211 532
= 17 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11162 11168
imp 11169 89
imp 11170 89
imp 3203 11171
imp 11172 89
imp 11173 89
imp 753 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
+ 2896 532
= 174 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 3378
all 11188
all 11189
+ 1519 132
s 11191
* 11192 5
s 11193
= 1301 11194
imp 11195 89
all 11196
imp 11197 89
* 1 11194
+ 11199 1299
= 17 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 11198 11205
imp 11206 89
imp 11207 89
imp 11190 11208
imp 11209 89
imp 11210 89
imp 753 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 5663 11219
all 11220
all 11221
imp 3283 11222
spec 9371 384 9372
spec 11223 117 11224
mp 11182 11225 2516
spec 11158 5 11226
spec 11126 1 11227
mp 2007 11228 2516
subst 11085 495 132 2516 11229
mp 10984 11058 11230
mp 10958 11231 2516
= 258 258
= 1100 3743
imp 11234 89
spec 11235 1 2516
mp 11233 11236 3832
intro 11237
subst 1402 258 17 11232 11238
mp 2319 2516 11239
intro 11240
gen 11241
mp 10340 10934 11242
intro 11243
dne 11244
mp 262 2516 11245
intro 11246
gen 11247
mp 136 2516 11248
intro 11249
dne 11250
intro 11251
intro 11252
intro 11253
gen 11254
gen 11255
gen 11256
gen 11257
gen 11258
mp 1372 10933 11259
intro 11260
+ 710 809
= 174 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 1059
all 11267
all 11268
+ 532 581
s 11270
* 11271 5
s 11272
= 1301 11273
imp 11274 89
all 11275
imp 11276 89
* 1 11273
+ 11278 1299
= 17 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 11277 11284
imp 11285 89
imp 11286 89
imp 11269 11287
imp 11288 89
imp 11289 89
imp 753 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 9607 11298
all 11299
imp 1332 11300
all 11301
+ 539 0
= 174 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 880
all 11308
all 11309
+ 384 0
s 11311
* 11312 5
s 11313
= 9247 11314
imp 11315 89
all 11316
imp 11317 89
* 1 11314
+ 11319 1917
= 17 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11318 11325
imp 11326 89
imp 11327 89
imp 11310 11328
imp 11329 89
imp 11330 89
imp 753 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 3029 11339
all 11340
ind 1332
+ 710 0
= 174 11343
imp 11344 89
all 11345
imp 11346 89
imp 11347 1059
all 11348
all 11349
+ 532 0
s 11351
* 11352 5
s 11353
= 685 11354
imp 11355 89
all 11356
imp 11357 89
* 1 11354
+ 11359 117
= 17 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11358 11365
imp 11366 89
imp 11367 89
imp 11350 11368
imp 11369 89
imp 11370 89
imp 753 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
= 1 69
= 70 17
mp 3029 3046 2516
subst 2034 1 51 11382 3064
spec 53 5 2516
subst 11381 51 1 11383 11384
refl 59
law 11386
subst 11380 59 5 11385 11387
imp 3049 7931
imp 11389 89
imp 11390 89
imp 753 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
+ 17 0
= 1 4700
add0 17
law 11402
refl 11400
law 11404
subst 11401 11400 17 11403 11405
subst 11399 17 11400 11406 2516
subst 11379 5 59 11388 11407
intro 11408
gen 11409
mp 11341 11342 11410
imp 2711 982
all 11412
all 11413
imp 11414 2731
imp 11415 89
imp 11416 89
imp 753 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
= 5 4061
imp 11426 89
imp 2854 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11425 11432
imp 813 1535
all 11434
all 11435
imp 11436 849
imp 11437 89
imp 11438 89
imp 753 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
= 5 4165
imp 11448 89
imp 1842 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11447 11454
all 11455
spec 921 132 2516
spec 11456 5 11457
spec 11433 1 11458
mp 9607 11459 2516
+ 1043 1411
= 174 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 982
all 11466
all 11467
+ 539 583
s 11469
* 11470 5
s 11471
= 4460 11472
imp 11473 89
all 11474
imp 11475 89
* 1 11472
+ 11477 4458
= 17 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 11476 11483
imp 11484 89
imp 11485 89
imp 11468 11486
imp 11487 89
imp 11488 89
imp 753 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
+ 966 3204
= 174 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 1535
all 11503
all 11504
s 11262
* 11506 5
s 11507
= 685 11508
imp 11509 89
all 11510
imp 11511 89
* 1 11508
+ 11513 117
= 17 11514
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 11512 11519
imp 11520 89
imp 11521 89
imp 11505 11522
imp 11523 89
imp 11524 89
imp 753 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
* 258 384
* 3743 532
= 11535 1
* 117 4944
* 132 758
= 11538 1100
subst 1630 5 4944 2516 5402
refl 11537
law 11541
subst 11539 4944 5 11540 11542
* 1 1228
= 1 11538
= 11538 1
* 911 384
* 7735 1
* 5 1100
= 11548 11549
spec 85 117 4175
spec 11550 384 11551
= 11535 4061
spec 4518 1 4519
refl 11534
law 11555
subst 11553 258 911 11554 11556
= 1 11535
* 3743 1
* 132 59
= 11559 11560
spec 10881 1 10882
spec 11561 384 11562
subst 11558 11534 11537 11563 11556
subst 11546 11534 11547 11557 11564
subst 11546 11547 11544 11552 11565
subst 11545 11537 11544 11566 11542
subst 11536 11547 11544 11552 11557
subst 11536 11544 11537 11567 11568
subst 11536 11537 153 11543 11569
imp 531 1535
all 11571
all 11572
* 4221 1043
s 11574
+ 11575 1
= 11576 2146
imp 11577 89
all 11578
imp 11579 89
+ 2151 11574
= 17 11581
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 11580 11586
imp 11587 89
imp 11588 89
imp 11573 11589
imp 11590 89
imp 11591 89
imp 753 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
s 138
+ 132 173
+ 384 117
s 11603
= 11604 1
+ 17 132
+ 51 11606
+ 384 303
= 1 11608
= 11608 1
+ 51 17
+ 132 11611
+ 384 4657
= 11613 1
+ 51 138
+ 51 11603
= 11616 236
+ 1 384
= 953 11618
spec 15 132 2516
spec 11619 17 11620
refl 11615
law 11622
subst 11617 138 11606 11621 11623
+ 384 236
+ 51 953
= 11625 11626
+ 532 8
+ 5 1511
= 11628 11629
all 11630
spec 34 132 2516
spec 11631 51 11632
spec 11627 17 11633
subst 11614 11615 11607 11624 11634
= 11608 953
= 303 1
+ 17 51
= 118 1865
spec 15 17 2516
spec 11639 51 11640
= 1 4692
= 4692 1
s 11400
= 4701 198
refl 11644
law 11646
subst 11645 11400 17 11403 11647
addS 17 0
law 11649
subst 11643 11644 173 11648 11650
refl 11638
law 11652
subst 11642 11638 173 11651 11653
subst 11637 11638 11611 11641 11654
refl 11602
law 11656
subst 11636 173 11611 11655 11657
subst 11610 11612 11607 11635 11658
subst 11609 11602 11607 11659 11657
+ 11606 51
+ 117 384
+ 11662 51
= 11663 1
+ 17 4659
+ 117 236
+ 51 118
= 11666 11667
+ 132 8
+ 5 133
= 11669 11670
all 11671
spec 34 17 2516
spec 11672 51 11673
spec 11668 132 11674
+ 17 4697
+ 384 51
+ 117 11677
= 11678 118
spec 11619 51 11620
refl 11676
law 11681
subst 11679 4697 4659 11680 11682
+ 11662 1
+ 117 953
= 11684 11685
+ 8984 1
= 11687 11669
all 11688
spec 23 17 2516
spec 11689 132 11690
spec 11686 51 11691
subst 11664 11676 11665 11683 11692
subst 11664 11665 11607 11675 11693
s 11606
= 1 11663
+ 11606 0
s 11697
+ 11662 0
s 11699
= 11700 198
add0 11606
law 11702
refl 11698
law 11704
subst 11701 11697 11606 11703 11705
addS 11606 0
law 11707
subst 11664 11698 11695 11706 11708
refl 11661
law 11710
subst 11696 11661 11695 11709 11711
= 11604 198
refl 11601
law 11714
subst 11713 138 11606 11621 11715
subst 11605 11695 11661 11712 11716
subst 11605 11661 11607 11694 11717
subst 11605 11607 11602 11660 11718
imp 1666 982
all 11720
all 11721
= 10960 1673
imp 11723 89
all 11724
imp 11725 89
+ 1678 4153
= 17 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 11726 11732
imp 11733 89
imp 11734 89
imp 11722 11735
imp 11736 89
imp 11737 89
imp 753 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 9082 1535
all 11747
all 11748
imp 11749 9102
imp 11750 89
imp 11751 89
imp 753 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
s 9078
= 174 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 1535
all 11766
all 11767
s 9086
* 11769 5
s 11770
= 4036 11771
imp 11772 89
all 11773
imp 11774 89
* 1 11771
+ 11776 4034
= 17 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11775 11782
imp 11783 89
imp 11784 89
imp 11768 11785
imp 11786 89
imp 11787 89
imp 753 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11760 11796
imp 813 1778
all 11798
all 11799
= 4070 835
imp 11801 89
all 11802
imp 11803 89
+ 840 4068
= 17 11805
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 11804 11810
imp 11811 89
imp 11812 89
imp 11800 11813
imp 11814 89
imp 11815 89
imp 753 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
imp 2188 11824
all 11825
spec 1257 384 2516
spec 11826 138 11827
spec 11797 258 11828
= 11096 9088
imp 11830 89
all 11831
imp 11832 89
+ 9093 11094
= 17 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
imp 11833 11839
imp 11840 89
imp 11841 89
imp 11749 11842
imp 11843 89
imp 11844 89
imp 753 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 2854 11853
spec 11854 1 2516
mp 1396 11855 2516
mp 11746 11829 11856
subst 11600 11601 11602 11719 11857
subst 11533 11534 153 11570 11858
intro 11859
mp 9608 2516 2516
intro 11861
intro 11862
mp 9610 2516 11863
intro 11864
dne 11865
mp 9608 11860 11866
intro 11867
mp 1396 2516 2516
intro 11869
intro 11870
mp 9610 2516 11871
intro 11872
dne 11873
mp 1396 11868 11874
intro 11875
mp 9611 11876 2516
mp 11497 2516 11877
intro 11878
gen 11879
mp 9613 11460 11880
intro 11881
dne 11882
intro 11883
gen 11884
intro 11885
gen 11886
mp 11302 11411 11887
intro 11888
gen 11889
gen 11890
gen 11891
mp 1337 11261 11892
intro 11893
= 11560 17
spec 2262 59 2516
* 384 69
= 11897 1
* 3753 5
= 11899 1
= 11899 64
refl 11559
law 11902
subst 11901 3743 117 2516 11903
subst 11900 258 17 2516 11904
= 1 11899
* 3753 1
* 384 70
= 11907 11908
* 3790 1
* 532 59
= 11910 11911
all 11912
spec 86 132 2516
spec 11913 5 11914
spec 11909 1 11915
subst 11906 11559 11560 11916 11903
subst 11898 11559 17 11905 11917
mp 11895 11896 11918
intro 11919
mp 2264 2516 11920
intro 11921
gen 11922
mp 261 2516 11923
intro 11924
dne 11925
mp 2105 2516 11926
intro 11927
gen 11928
mp 261 2516 11929
intro 11930
dne 11931
intro 11932
intro 11933
gen 11934
gen 11935
gen 11936
mp 1276 11894 11937
intro 11938
imp 860 89
all 11940
imp 11941 89
imp 1261 11942
all 11943
imp 804 89
all 11945
imp 11946 89
ind 1261
spec 11945 51 2516
mp 1171 11949 8663
intro 11950
mp 11947 11948 11951
imp 9585 89
all 11953
imp 11954 89
spec 11953 1013 2516
s 5580
+ 11957 1
= 11958 2717
imp 11959 89
all 11960
imp 11961 89
+ 2722 5580
= 17 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11962 11968
imp 11969 89
imp 11970 89
imp 9574 11971
imp 11972 89
imp 11973 89
imp 753 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 910 11982
s 5647
+ 11984 1
= 11985 835
imp 11986 89
all 11987
imp 11988 89
+ 840 5647
= 17 11990
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 11989 11995
imp 11996 89
imp 11997 89
imp 9596 11998
imp 11999 89
imp 12000 89
imp 753 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 1290 12009
all 12010
spec 1257 17 2516
spec 12011 5 12012
spec 11983 1 12013
mp 1227 12014 2516
mp 1254 11956 12015
intro 12016
mp 11955 2516 12017
intro 12018
gen 12019
mp 1260 2516 12020
intro 12021
dne 12022
intro 12023
gen 12024
mp 11944 11952 12025
gen 12026
mp 1263 11939 12027
intro 12028
s 1793
+ 12030 1
= 12031 2717
imp 12032 89
all 12033
imp 12034 89
+ 2722 1793
= 17 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12035 12041
imp 12042 89
imp 12043 89
imp 9574 12044
imp 12045 89
imp 12046 89
imp 753 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 3972 1059
all 12056
all 12057
s 5825
+ 12059 1
= 12060 3978
imp 12061 89
all 12062
imp 12063 89
+ 3983 5825
= 17 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 12064 12070
imp 12071 89
imp 12072 89
imp 12058 12073
imp 12074 89
imp 12075 89
imp 753 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
= 7 401
imp 12085 89
all 12086
imp 12087 89
* 1 401
+ 12089 5
= 532 12090
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 12088 12095
imp 12096 89
imp 12097 345
imp 3972 12098
all 12099
all 12100
imp 12101 89
imp 12072 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 548 345
imp 3917 12110
all 12111
all 12112
imp 12113 89
imp 3936 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
= 1043 712
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 709 12127
imp 12128 89
imp 12129 345
imp 703 12130
all 12131
all 12132
imp 12133 89
imp 699 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
all 12142
all 12143
spec 735 5 2516
spec 12144 1 12145
spec 733 303 12146
spec 12122 4511 12147
imp 3917 982
all 12149
all 12150
s 5855
+ 12152 1
= 12153 3923
imp 12154 89
all 12155
imp 12156 89
+ 3928 5855
= 17 12158
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 12157 12163
imp 12164 89
imp 12165 89
imp 12151 12166
imp 12167 89
imp 12168 89
imp 753 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 10495 1535
all 12178
all 12179
s 5998
+ 12181 1
= 12182 10501
imp 12183 89
all 12184
imp 12185 89
+ 10506 5998
= 17 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12186 12192
imp 12193 89
imp 12194 89
imp 12180 12195
imp 12196 89
imp 12197 89
imp 753 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
= 117 746
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 744 12211
imp 12212 89
= 384 338
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 327 12218
imp 12219 89
= 384 974
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 973 12225
imp 12226 89
imp 12220 12227
imp 3917 12228
all 12229
all 12230
= 117 12158
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12157 12236
imp 12237 89
imp 12238 89
imp 12231 12239
imp 12240 89
imp 12241 89
imp 12213 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
spec 12204 5 2516
spec 12245 1 2516
= 738 3766
imp 12250 89
all 12251
imp 12252 89
* 1 3766
+ 12254 51
= 132 12255
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 12253 12260
imp 12261 89
= 236 809
imp 12263 89
all 12264
imp 12265 89
= 236 1411
imp 12267 89
all 12268
imp 12269 89
* 51 132
s 12271
= 7 12272
imp 12273 89
all 12274
imp 12275 89
* 1 12272
+ 12277 5
= 384 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 12276 12283
imp 12284 89
= 7 3689
imp 12286 89
all 12287
imp 12288 89
* 1 3689
+ 12290 5
= 117 12291
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 12289 12296
imp 12297 89
imp 12285 12298
imp 12270 12299
spec 12100 0 2516
spec 12300 51 12301
spec 240 384 2516
mp 12266 12302 12303
mp 12262 12304 2516
mp 753 2516 12305
= 5 539
imp 12307 89
* 761 384
s 12309
= 1046 12310
imp 12311 89
all 12312
imp 12313 89
* 1 12310
+ 12315 1044
= 532 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 12314 12321
imp 12322 89
+ 761 1
= 12324 3204
imp 12325 89
all 12326
imp 12327 89
+ 6982 1
= 12329 3256
imp 12330 89
all 12331
imp 12332 89
* 6982 532
s 12334
= 7 12335
imp 12336 89
all 12337
imp 12338 89
* 1 12335
+ 12340 5
= 539 12341
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 12339 12346
imp 12347 89
* 6982 132
s 12349
= 7 12350
imp 12351 89
all 12352
imp 12353 89
* 1 12350
+ 12355 5
= 384 12356
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12354 12361
imp 12362 89
imp 12348 12363
imp 12333 12364
imp 719 12097
imp 10495 12366
all 12367
spec 12368 6 2516
spec 12365 6411 12369
= 12329 6
imp 12371 89
all 12372
imp 12373 89
imp 3551 12374
spec 180 6 2516
spec 12375 539 12376
mp 965 12377 2516
mp 12328 12370 12378
= 685 1043
imp 12380 89
all 12381
imp 12382 89
* 303 532
s 12384
= 7 12385
imp 12386 89
all 12387
imp 12388 89
* 1 12385
+ 12390 5
= 539 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12389 12396
imp 12397 89
= 969 12335
imp 12399 89
all 12400
imp 12401 89
+ 12340 967
= 539 12403
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
imp 12402 12408
imp 12409 89
imp 12398 12410
imp 12383 12411
* 761 539
s 12413
= 1522 12414
imp 12415 89
all 12416
imp 12417 89
* 1 12414
+ 12419 1520
= 710 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12418 12425
imp 12426 89
imp 719 12427
imp 3200 12428
all 12429
spec 12430 5 2516
spec 12412 1 12431
mp 965 12432 2516
all 12368
imp 10534 1188
all 12435
all 12436
= 685 3256
imp 12438 89
all 12439
imp 12440 89
imp 644 12398
imp 12441 12442
imp 12437 12443
= 174 8053
imp 12445 89
all 12446
imp 12447 89
* 173 1043
s 12449
= 7 12450
imp 12451 89
all 12452
imp 12453 89
* 1 12450
+ 12455 5
= 966 12456
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 12454 12461
imp 12462 89
imp 12463 719
imp 12448 12464
all 12465
all 12466
imp 12097 719
imp 10495 12468
imp 12467 12469
all 12470
* 173 966
s 12472
= 7 12473
imp 12474 89
all 12475
imp 12476 89
* 1 12473
+ 12478 5
= 1519 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12477 12484
imp 12485 89
imp 12486 1187
imp 531 12487
all 12488
all 12489
imp 548 1187
imp 1195 12491
imp 12490 12492
all 12493
all 12494
* 173 1519
s 12496
= 7 12497
imp 12498 89
all 12499
imp 12500 89
* 1 12497
+ 12502 5
= 1762 12503
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 12501 12508
imp 12509 89
= 966 541
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 538 12515
imp 12516 89
imp 12510 12517
imp 531 12518
all 12519
all 12520
= 710 663
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 661 12526
imp 12527 89
imp 12528 12463
imp 1195 12529
imp 12521 12530
all 12531
all 12532
all 12533
* 173 1762
s 12535
= 7 12536
imp 12537 89
all 12538
imp 12539 89
* 1 12536
+ 12541 5
= 2896 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12540 12547
imp 12548 89
imp 12549 548
imp 531 12550
all 12551
all 12552
imp 1202 12486
imp 1195 12554
imp 12553 12555
all 12556
all 12557
all 12558
all 12559
= 3362 1180
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 1178 12565
imp 12566 89
imp 12567 548
imp 531 12568
all 12569
all 12570
= 1762 541
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 538 12576
imp 12577 89
imp 1202 12578
imp 1195 12579
imp 12571 12580
all 12581
all 12582
all 12583
all 12584
all 12585
spec 1211 384 2516
spec 12586 132 12587
spec 12560 117 12588
spec 12534 17 12589
spec 12495 1411 12590
spec 12471 5 12591
spec 12444 1 12592
mp 12434 12593 2516
mp 3972 12594 2516
mp 345 12595 2516
mp 12097 12433 12596
mp 12323 12379 12597
intro 12598
= 25 710
imp 12600 89
all 12601
imp 12602 89
imp 1983 89
imp 12604 3551
imp 126 12605
spec 215 5 2516
spec 12606 539 12607
spec 4414 539 4415
mp 3972 12609 2516
mp 12603 12608 12610
mp 12308 12611 2516
mp 965 12599 12612
mp 1058 2516 12613
intro 12614
* 17 966
s 12616
+ 12617 1
s 6
* 12619 132
s 12620
= 12618 12621
imp 12622 89
all 12623
imp 12624 89
* 1 12621
+ 12626 12616
= 384 12627
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 12625 12632
imp 12633 89
subst 1630 5 539 2516 5402
* 10538 132
s 12636
= 969 12637
imp 12638 89
all 12639
imp 12640 89
* 1 12637
+ 12642 967
= 384 12643
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
imp 12641 12648
imp 12649 89
* 3204 117
s 12651
= 7 12652
imp 12653 89
all 12654
imp 12655 89
* 1 12652
+ 12657 5
= 132 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12656 12663
imp 12664 89
= 4758 12652
imp 12666 89
all 12667
imp 12668 89
+ 12657 539
= 132 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 12669 12675
imp 12676 89
* 3256 132
s 12678
= 5499 12679
imp 12680 89
all 12681
imp 12682 89
* 1 12679
+ 12684 710
= 384 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
imp 12683 12690
imp 12691 89
= 7 12679
imp 12693 89
all 12694
imp 12695 89
+ 12684 5
= 384 12697
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 12696 12702
imp 12703 89
imp 12704 7738
imp 12692 12705
* 3313 384
s 12707
= 174 12708
imp 12709 89
all 12710
imp 12711 89
* 1 12708
+ 12713 17
= 532 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12712 12719
imp 12720 89
= 7 12708
imp 12722 89
all 12723
imp 12724 89
+ 12713 5
= 532 12726
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 12725 12731
imp 12732 89
imp 12733 109
imp 12721 12734
all 12735
= 174 12385
imp 12737 89
all 12738
imp 12739 89
+ 12390 17
= 539 12741
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 12740 12746
imp 12747 89
imp 12398 109
imp 12748 12749
all 12750
all 12751
= 710 482
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 480 12757
imp 12758 89
= 710 637
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 636 12764
imp 12765 89
imp 12766 109
imp 12759 12767
all 12768
all 12769
all 12770
spec 650 117 2516
spec 12771 17 12772
spec 12752 539 12773
spec 12736 532 12774
spec 12706 1 12775
* 3204 384
s 12777
= 4758 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 539
= 532 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
= 5499 3204
imp 12792 89
all 12793
imp 12794 89
+ 3256 1
= 12796 3256
imp 12797 89
all 12798
imp 12799 89
* 3256 532
s 12801
= 7 12802
imp 12803 89
all 12804
imp 12805 89
* 1 12802
+ 12807 5
= 539 12808
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 12806 12813
imp 12814 89
imp 12815 12704
imp 12800 12816
spec 12368 539 2516
spec 12817 532 12818
spec 97 1411 2516
mp 12795 12819 12820
mp 12791 12821 2516
mp 12677 12776 12822
= 174 445
imp 12824 89
all 12825
imp 12826 89
* 1 445
+ 12828 17
= 384 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 12827 12834
imp 12835 89
subst 12836 5 539 2516 2516
mp 12665 12823 12837
subst 12650 532 1 12838 2516
subst 12634 539 5 12635 12839
mp 1058 2516 12840
intro 12841
mp 12308 12615 12842
intro 12843
dne 12844
intro 12845
intro 12846
gen 12847
gen 12848
mp 12058 2516 12849
mp 12072 12850 2516
intro 12851
mp 12075 12306 12852
intro 12853
mp 12078 12249 12854
intro 12855
mp 12247 12248 12856
intro 12857
intro 12858
mp 12101 2516 2516
intro 12860
intro 12861
mp 12103 2516 12862
intro 12863
dne 12864
mp 12101 12859 12865
intro 12866
mp 12072 2516 2516
intro 12868
intro 12869
mp 12103 2516 12870
intro 12871
dne 12872
mp 12072 12867 12873
intro 12874
mp 12104 12875 2516
mp 12206 2516 12876
intro 12877
gen 12878
mp 12106 2516 12879
intro 12880
dne 12881
mp 12177 2516 12882
intro 12883
gen 12884
mp 12109 12148 12885
intro 12886
dne 12887
intro 12888
mp 699 2516 2516
intro 12890
intro 12891
mp 1217 2516 12892
intro 12893
dne 12894
mp 699 12889 12895
intro 12896
mp 1215 2516 2516
intro 12898
intro 12899
mp 1217 2516 12900
intro 12901
dne 12902
mp 1215 12897 12903
intro 12904
mp 1218 2516 2516
intro 12906
intro 12907
mp 1220 2516 12908
intro 12909
dne 12910
mp 1218 12905 12911
intro 12912
mp 753 2516 2516
intro 12914
intro 12915
mp 1220 2516 12916
intro 12917
dne 12918
mp 753 12913 12919
intro 12920
mp 1221 12921 2516
mp 12084 2516 12922
intro 12923
gen 12924
mp 1223 2516 12925
intro 12926
dne 12927
mp 12055 2516 12928
intro 12929
gen 12930
mp 1226 2516 12931
intro 12932
dne 12933
intro 12934
gen 12935
gen 12936
gen 12937
mp 1258 12029 12938
intro 12939
* 303 539
s 12941
= 7 12942
imp 12943 89
all 12944
imp 12945 89
* 1 12942
+ 12947 5
= 710 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12946 12953
imp 12954 89
imp 12955 89
all 12956
imp 1187 89
all 12958
imp 12959 89
= 966 338
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 327 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
all 12970
spec 355 532 2516
spec 12971 384 12972
spec 12960 5 12973
= 174 12942
imp 12975 89
all 12976
imp 12977 89
+ 12947 17
= 710 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 12978 12984
imp 12985 89
* 581 710
s 12987
= 7 12988
imp 12989 89
all 12990
imp 12991 89
* 1 12988
+ 12993 5
= 1043 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12992 12999
imp 13000 89
= 174 404
imp 13002 89
all 13003
imp 13004 89
* 1 404
+ 13006 17
= 532 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 13005 13012
imp 13013 89
= 7 404
imp 13015 89
all 13016
imp 13017 89
+ 13006 5
= 532 13019
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 13018 13024
imp 13025 89
* 581 532
s 13027
= 174 13028
imp 13029 89
all 13030
imp 13031 89
* 1 13028
+ 13033 17
= 539 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 13032 13039
imp 13040 89
= 7 13028
imp 13042 89
all 13043
imp 13044 89
+ 13033 5
= 539 13046
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
imp 13045 13051
imp 13052 89
imp 13053 109
imp 13041 13054
* 583 539
s 13056
= 174 13057
imp 13058 89
all 13059
imp 13060 89
* 1 13057
+ 13062 17
= 710 13063
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 13061 13068
imp 13069 89
= 7 13057
imp 13071 89
all 13072
imp 13073 89
+ 13062 5
= 710 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13074 13080
imp 13081 89
imp 13082 109
imp 13070 13083
all 13084
* 303 710
s 13086
= 174 13087
imp 13088 89
all 13089
imp 13090 89
* 1 13087
+ 13092 17
= 1043 13093
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
imp 13091 13098
imp 13099 89
= 7 13087
imp 13101 89
all 13102
imp 13103 89
+ 13092 5
= 1043 13105
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 13104 13110
imp 13111 89
imp 13112 109
imp 13100 13113
all 13114
all 13115
= 966 482
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 480 13121
imp 13122 89
= 966 637
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 636 13128
imp 13129 89
imp 13130 109
imp 13123 13131
all 13132
all 13133
all 13134
spec 650 384 2516
spec 13135 132 13136
spec 13116 17 13137
spec 13085 1 13138
spec 13055 5 13139
= 685 132
imp 13141 89
all 13142
imp 13143 89
= 582 384
imp 13145 89
all 13146
imp 13147 89
imp 13001 13053
imp 13148 13149
imp 703 12464
all 13151
spec 13152 17 2516
spec 13150 1 13153
mp 13144 13154 2516
mp 12955 13155 2516
mp 13026 13140 13156
mp 13014 13157 2516
subst 13001 1 5 13158 2516
mp 12986 2516 13159
intro 13160
gen 13161
mp 12957 12974 13162
intro 13163
dne 13164
intro 13165
intro 13166
intro 13167
gen 13168
gen 13169
gen 13170
gen 13171
gen 13172
gen 13173
gen 13174
mp 1212 12940 13175
intro 13176
= 51 746
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
imp 744 13182
imp 13183 89
= 51 338
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 327 13189
imp 13190 89
s 7735
+ 13192 1
= 13193 763
imp 13194 89
all 13195
imp 13196 89
+ 768 7735
= 51 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13197 13203
imp 13204 89
imp 13191 13205
imp 757 13206
all 13207
all 13208
imp 13184 89
imp 13209 13210
imp 13211 89
imp 13212 89
imp 13184 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
spec 1169 51 2516
s 7043
= 738 13220
imp 13221 89
all 13222
imp 13223 89
* 1 13220
+ 13225 51
= 51 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13224 13231
imp 13232 89
* 173 51
s 13234
= 7 13235
imp 13236 89
all 13237
imp 13238 89
* 1 13235
+ 13240 5
= 51 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13239 13246
imp 13247 89
+ 4526 1
* 761 51
s 13250
= 13249 13251
imp 13252 89
all 13253
imp 13254 89
* 1 13251
+ 13256 4506
= 51 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13255 13262
imp 13263 89
imp 13248 13264
imp 757 13265
all 13266
all 13267
imp 13233 89
imp 13268 13269
imp 13270 89
imp 13271 89
imp 13233 13272
imp 13273 89
spec 13216 51 2516
+ 737 0
= 13276 13220
spec 13222 0 2516
= 13276 1
+ 51 51
= 1 13220
= 13220 1
= 1 13280
= 13280 1
+ 51 0
s 13285
= 13286 198
add0 51
law 13288
refl 13286
law 13290
subst 13287 13285 51 13289 13291
addS 51 0
law 13293
subst 13284 13286 737 13292 13294
refl 13280
law 13296
subst 13283 13280 737 13295 13297
= 13220 198
refl 13220
law 13300
subst 13299 7043 51 7044 13301
subst 13282 737 13280 13298 13302
subst 13281 13220 13280 13303 13301
+ 13280 0
add0 13280
law 13306
= 13276 3716
refl 13276
law 13309
subst 13308 737 13280 13298 13310
subst 13279 13305 13280 13307 13311
subst 13279 13280 13220 13304 13312
mp 13277 13278 13313
intro 13314
mp 13224 2516 13315
* 0 13220
+ 13317 51
= 51 13318
spec 13228 0 2516
= 1 13318
= 13318 1
+ 0 51
spec 3 51 2516
= 13318 1966
= 13317 1
* 0 13280
spec 49 13280 2516
= 13317 48
refl 13317
law 13330
subst 13329 13220 13280 13303 13331
subst 13326 13327 0 13328 13332
refl 13318
law 13334
subst 13325 13317 0 13333 13335
subst 13322 13323 51 13324 13336
subst 13321 13318 51 13337 13335
mp 13319 13320 13338
intro 13339
mp 13230 13316 13340
intro 13341
mp 13233 2516 13342
= 174 17
imp 13344 89
all 13345
imp 13346 89
spec 186 5 2516
= 2 17
imp 13349 89
all 13350
imp 13351 89
= 685 0
imp 13353 89
all 13354
imp 13355 89
imp 102 3551
imp 13356 13357
= 582 17
imp 13359 89
all 13360
imp 13361 89
= 582 5
imp 13363 89
all 13364
imp 13365 89
imp 113 13366
imp 13362 13367
all 13368
spec 130 6 2516
spec 13369 0 13370
spec 13358 5 13371
mp 757 13372 2516
spec 102 5 2516
mp 13352 13373 13374
mp 13347 13348 13375
intro 13376
dne 13377
intro 13378
intro 13379
gen 13380
gen 13381
mp 13268 2516 13382
mp 13233 13383 13342
intro 13384
mp 13271 13343 13385
intro 13386
mp 13274 13275 13387
intro 13388
mp 13218 13219 13389
intro 13390
gen 13391
mp 1172 13177 13392
intro 13393
intro 10319
gen 13395
gen 13396
gen 13397
gen 13398
gen 13399
mp 1140 13394 13400
intro 13401
= 69 1
subst 13403 64 117 10316 9401
mp 433 2516 13404
imp 8407 1608
imp 1861 1852
all 13407
spec 3453 117 3454
spec 13408 17 13409
spec 13406 5 13410
mp 1042 13411 2516
mp 1024 13412 2516
mp 1025 13413 2516
mp 1031 13405 13414
intro 13415
intro 13416
intro 13417
intro 13418
intro 13419
gen 13420
gen 13421
gen 13422
gen 13423
gen 13424
mp 1133 13402 13425
intro 13426
mp 1098 2516 2516
mp 1099 13428 2516
intro 13429
mp 1107 13430 10161
intro 13431
mp 1094 13432 10169
intro 13433
mp 1110 13434 10177
intro 13435
mp 1088 13436 10182
intro 13437
mp 1113 13438 10190
intro 13439
mp 1087 13440 10198
intro 13441
mp 1116 13442 2516
intro 13443
intro 13444
intro 13445
gen 13446
gen 13447
gen 13448
gen 13449
mp 1121 13427 13450
intro 13451
imp 985 1353
imp 13453 89
imp 13454 89
imp 753 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
= 582 1413
imp 13464 89
all 13465
imp 13466 89
+ 1418 132
= 17 13468
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 13467 13473
imp 13474 89
imp 13475 89
imp 1538 13476
imp 13477 89
imp 13478 89
imp 753 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 1549 109
imp 13487 13488
spec 6871 1 6888
spec 13489 5 13490
mp 1012 13491 2516
mp 13463 13492 2516
subst 1550 1 5 13493 2516
intro 13494
mp 1014 2516 2516
intro 13496
intro 13497
mp 1016 2516 13498
intro 13499
dne 13500
mp 1014 13495 13501
intro 13502
mp 1012 2516 2516
intro 13504
intro 13505
mp 1016 2516 13506
intro 13507
dne 13508
mp 1012 13503 13509
intro 13510
mp 1017 13511 2516
mp 10347 2516 13512
intro 13513
gen 13514
mp 1019 2516 13515
intro 13516
dne 13517
intro 13518
mp 1033 2516 2516
intro 13520
intro 13521
mp 1035 2516 13522
intro 13523
dne 13524
mp 1033 13519 13525
intro 13526
mp 1020 2516 2516
intro 13528
intro 13529
mp 1035 2516 13530
intro 13531
dne 13532
mp 1020 13527 13533
intro 13534
mp 1036 2516 2516
intro 13536
intro 13537
mp 1038 2516 13538
intro 13539
dne 13540
mp 1036 13535 13541
intro 13542
mp 961 2516 2516
intro 13544
intro 13545
mp 1038 2516 13546
intro 13547
dne 13548
mp 961 13543 13549
intro 13550
mp 1039 2516 2516
intro 13552
intro 13553
mp 1041 2516 13554
intro 13555
dne 13556
mp 1039 13551 13557
intro 13558
mp 959 2516 2516
intro 13560
intro 13561
mp 1041 2516 13562
intro 13563
dne 13564
mp 959 13559 13565
intro 13566
mp 1042 13567 2516
intro 13568
intro 13569
gen 13570
gen 13571
gen 13572
gen 13573
gen 13574
mp 1081 13452 13575
intro 13576
imp 9574 2761
imp 13578 89
imp 13579 89
imp 753 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 9585 109
imp 13588 13589
all 13590
all 13591
imp 950 13592
all 13593
= 582 740
imp 13595 89
all 13596
imp 13597 89
+ 745 132
= 17 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13598 13604
imp 13605 89
imp 13606 89
imp 3617 13607
imp 13608 89
imp 13609 89
imp 753 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 9561 109
imp 13618 13619
all 13620
all 13621
ind 950
imp 3029 805
spec 807 17 2516
spec 13624 1 13625
mp 9561 13626 2516
subst 2034 1 51 13627 3064
spec 13624 5 13625
mp 13618 13629 2516
subst 1983 51 1 13628 13630
intro 13631
intro 13632
gen 13633
gen 13634
mp 13622 13623 13635
= 17 1659
imp 13637 89
imp 2631 13638
imp 13639 89
imp 13640 89
all 13641
imp 12058 3992
imp 13643 89
imp 13644 89
imp 753 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 1438 9609
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13653 13658
imp 813 982
all 13660
all 13661
imp 13662 849
imp 13663 89
imp 13664 89
imp 753 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 1594 11427
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 13673 13678
all 13679
spec 921 117 2516
spec 13680 17 13681
spec 13659 5 13682
mp 13588 13683 2516
= 17 4944
imp 13685 89
imp 1438 13686
imp 13687 89
imp 13688 89
all 13689
= 582 3978
imp 13691 89
all 13692
imp 13693 89
+ 3983 132
= 17 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 13694 13700
imp 13701 89
imp 13702 89
imp 12058 13703
imp 13704 89
imp 13705 89
imp 753 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 12151 3937
imp 13715 89
imp 13716 89
imp 753 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 3231 11427
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13725 13730
spec 11456 117 11457
spec 13731 5 13732
mp 13714 13733 2516
= 9114 1
mp 13685 2516 2516
intro 13736
intro 13737
mp 13687 2516 13738
intro 13739
dne 13740
subst 3006 17 4944 13741 3008
= 9114 4061
imp 1410 13476
imp 13744 89
imp 13745 89
imp 753 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
= 1729 3206
imp 13755 89
all 13756
imp 13757 89
+ 3211 384
= 17 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13758 13764
imp 13765 89
imp 13766 89
imp 3203 13767
imp 13768 89
imp 13769 89
imp 753 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 3231 1983
imp 13778 13779
imp 3255 11025
imp 13781 89
imp 13782 89
imp 753 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 3283 109
imp 13791 13792
all 13793
spec 13794 5 2516
spec 13780 1 13795
= 117 1141
imp 13797 89
imp 13754 13798
mp 13754 2516 2516
intro 13800
intro 13801
mp 13799 2516 13802
intro 13803
dne 13804
mp 13754 13796 13805
mp 1438 2516 2516
intro 13807
intro 13808
mp 13687 2516 13809
intro 13810
dne 13811
mp 1438 13806 13812
subst 13743 5 1 13813 9207
subst 13735 4944 17 13742 13814
mp 13797 2516 2516
intro 13816
intro 13817
mp 13799 2516 13818
intro 13819
dne 13820
subst 4984 1141 17 13815 13821
mp 4919 2516 13822
intro 13823
gen 13824
mp 13690 13734 13825
intro 13826
dne 13827
mp 37 2516 13828
intro 13829
gen 13830
mp 13642 13684 13831
intro 13832
dne 13833
intro 13834
intro 13835
gen 13836
gen 13837
intro 13838
gen 13839
mp 13594 13636 13840
gen 13841
mp 952 13577 13842
intro 13843
imp 13642 89
= 117 4944
imp 13846 89
imp 1438 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
* 583 17
s 13853
= 7 13854
imp 13855 89
all 13856
imp 13857 89
* 1 13854
+ 13859 5
= 117 13860
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 13858 13865
imp 13866 89
imp 13867 89
all 13868
imp 12220 89
all 13870
imp 13871 89
all 13872
spec 355 5 2516
spec 13873 1 13874
spec 353 117 13875
= 132 4061
imp 13877 89
imp 3231 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
spec 13881 1 2516
= 132 746
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 744 13889
imp 13890 89
= 532 338
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 327 13896
imp 13897 89
= 532 1051
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 1050 13903
imp 13904 89
imp 13898 13905
imp 965 13906
all 13907
all 13908
= 174 987
imp 13910 89
all 13911
imp 13912 89
+ 992 17
= 132 13914
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 13913 13919
imp 13920 89
imp 13921 89
imp 13909 13922
imp 13923 89
imp 13924 89
imp 13891 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
spec 1436 17 2516
= 738 3689
imp 13932 89
all 13933
imp 13934 89
+ 12290 51
= 117 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
* 761 132
s 13944
= 867 13945
imp 13946 89
all 13947
imp 13948 89
* 1 13945
+ 13950 865
= 384 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13949 13956
imp 13957 89
imp 1202 13958
imp 864 13959
all 13960
all 13961
imp 13962 13868
imp 13963 89
imp 13964 89
imp 13943 13965
imp 13966 89
spec 13928 5 2516
mp 13943 2516 2516
= 685 3204
imp 13970 89
all 13971
imp 13972 89
* 6982 384
s 13974
= 1046 13975
imp 13976 89
all 13977
imp 13978 89
* 1 13975
+ 13980 1044
= 532 13981
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
imp 13979 13986
imp 13987 89
imp 13026 13988
imp 13973 13989
* 761 532
s 13991
= 969 13992
imp 13993 89
all 13994
imp 13995 89
* 1 13992
+ 13997 967
= 539 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13996 14003
imp 14004 89
imp 548 14005
imp 3917 14006
all 14007
spec 14008 5 2516
spec 13990 1 14009
= 1754 1411
imp 14011 89
all 14012
imp 14013 89
= 685 710
imp 14015 89
all 14016
imp 14017 89
imp 9137 3551
imp 14018 14019
spec 13369 532 13370
spec 14020 809 14021
mp 864 14022 2516
spec 107 532 2516
mp 14014 14023 14024
mp 2711 14010 14025
mp 1202 14026 2516
intro 14027
intro 14028
gen 14029
gen 14030
mp 13962 2516 14031
mp 13867 14032 2516
intro 14033
mp 13964 13969 14034
intro 14035
mp 13967 13968 14036
intro 14037
mp 13930 13931 14038
intro 14039
mp 1438 2516 14040
* 2715 17
s 14042
= 760 14043
imp 14044 89
all 14045
imp 14046 89
* 1 14043
+ 14048 758
= 117 14049
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14047 14054
imp 14055 89
= 582 14043
imp 14057 89
all 14058
imp 14059 89
+ 14048 132
= 117 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14060 14066
imp 14067 89
* 3976 117
s 14069
= 1729 14070
imp 14071 89
all 14072
imp 14073 89
* 1 14070
+ 14075 384
= 132 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14074 14081
imp 14082 89
= 7 14070
imp 14084 89
all 14085
imp 14086 89
+ 14075 5
= 132 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14087 14093
imp 14094 89
imp 14095 4984
imp 14083 14096
* 3921 132
s 14098
= 174 14099
imp 14100 89
all 14101
imp 14102 89
* 1 14099
+ 14104 17
= 384 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14103 14110
imp 14111 89
= 7 14099
imp 14113 89
all 14114
imp 14115 89
+ 14104 5
= 384 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14116 14122
imp 14123 89
imp 14124 109
imp 14112 14125
all 14126
imp 13026 109
imp 13014 14128
all 14129
all 14130
= 539 482
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 480 14136
imp 14137 89
= 539 637
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 636 14143
imp 14144 89
imp 14145 109
imp 14138 14146
all 14147
all 14148
all 14149
spec 650 17 2516
spec 14150 5 14151
spec 14131 581 14152
spec 14127 117 14153
spec 14097 4944 14154
mp 14068 14155 2516
= 1729 583
imp 14157 89
all 14158
imp 14159 89
= 4744 809
imp 14161 89
all 14162
imp 14163 89
* 809 117
s 14165
= 7 14166
imp 14167 89
all 14168
imp 14169 89
* 1 14166
+ 14171 5
= 132 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14170 14177
imp 14178 89
= 816 14070
imp 14180 89
all 14181
imp 14182 89
+ 14075 814
= 132 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14183 14189
imp 14190 89
imp 14179 14191
imp 14164 14192
imp 2711 13959
all 14194
spec 14195 132 2516
spec 14193 1 14196
spec 97 581 2516
mp 14160 14197 14198
mp 13867 14199 2516
mp 14056 14156 14200
mp 13846 14041 14201
intro 14202
mp 13849 13884 14203
intro 14204
mp 13883 2516 14205
intro 14206
gen 14207
mp 13869 13876 14208
intro 14209
dne 14210
intro 14211
mp 848 2516 2516
intro 14213
intro 14214
mp 850 2516 14215
intro 14216
dne 14217
mp 848 14212 14218
intro 14219
mp 832 2516 2516
intro 14221
intro 14222
mp 850 2516 14223
intro 14224
dne 14225
mp 832 14220 14226
intro 14227
mp 851 2516 2516
intro 14229
intro 14230
mp 853 2516 14231
intro 14232
dne 14233
mp 851 14228 14234
intro 14235
mp 853 2516 12916
intro 14237
dne 14238
mp 753 14236 14239
intro 14240
mp 854 14241 2516
mp 13852 2516 14242
intro 14243
gen 14244
mp 856 2516 14245
intro 14246
dne 14247
mp 13845 2516 14248
intro 14249
gen 14250
mp 859 2516 14251
intro 14252
dne 14253
intro 14254
gen 14255
gen 14256
gen 14257
mp 922 13844 14258
intro 14259
= 5 51
= 582 3689
imp 14262 89
all 14263
imp 14264 89
+ 12290 132
= 117 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14265 14271
imp 14272 89
imp 12298 6842
imp 14273 14274
= 174 3766
imp 14276 89
all 14277
imp 14278 89
+ 12254 17
= 132 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14279 14285
imp 14286 89
= 7 3766
imp 14288 89
all 14289
imp 14290 89
+ 12254 5
= 132 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14291 14297
imp 14298 89
imp 14299 109
imp 14287 14300
all 14301
= 532 482
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 480 14307
imp 14308 89
= 532 637
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 636 14314
imp 14315 89
imp 14316 109
imp 14309 14317
all 14318
all 14319
all 14320
spec 650 5 2516
spec 14321 1 14322
spec 648 0 14323
spec 14302 17 14324
spec 14275 51 14325
mp 792 14326 2516
mp 753 14327 2516
intro 14328
mp 792 2516 2516
intro 14330
intro 14331
mp 794 2516 14332
intro 14333
dne 14334
mp 792 14329 14335
intro 14336
mp 780 2516 2516
intro 14338
intro 14339
mp 794 2516 14340
intro 14341
dne 14342
mp 780 14337 14343
intro 14344
mp 795 2516 2516
intro 14346
intro 14347
mp 797 2516 14348
intro 14349
dne 14350
mp 795 14345 14351
intro 14352
mp 797 2516 12916
intro 14354
dne 14355
mp 753 14353 14356
intro 14357
mp 798 14358 2516
mp 2488 2516 14359
intro 14360
gen 14361
mp 800 2516 14362
intro 14363
dne 14364
mp 14261 2516 14365
intro 14366
gen 14367
mp 803 2516 14368
intro 14369
dne 14370
intro 14371
gen 14372
gen 14373
mp 808 14260 14374
intro 14375
imp 383 288
imp 249 14377
all 14378
+ 384 17
+ 14380 1
= 14381 5
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14379 14386
imp 14387 89
imp 14388 89
imp 249 14389
imp 14390 89
imp 14391 89
all 14392
+ 532 117
+ 14394 1
= 14395 5
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 291 14400
imp 14401 89
imp 14402 89
imp 249 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
spec 301 118 2516
spec 14408 5 14409
imp 1187 345
imp 864 14411
all 14412
all 14413
imp 14414 89
imp 934 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 719 670
imp 703 14424
all 14425
all 14426
imp 14427 89
all 14428
imp 9724 288
imp 249 14430
all 14431
= 1511 5
imp 14433 89
all 14434
imp 14435 89
imp 1187 670
imp 864 14437
all 14438
all 14439
imp 14440 89
all 14441
imp 14442 89
imp 14436 14443
imp 14432 14444
imp 249 14445
imp 12463 670
imp 531 14447
all 14448
all 14449
imp 14450 89
all 14451
imp 14452 89
imp 6808 14453
imp 291 14454
imp 249 14455
all 14456
= 1519 541
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 538 14462
imp 14463 89
imp 14464 670
imp 531 14465
all 14466
all 14467
imp 14468 89
all 14469
imp 14470 89
imp 9137 14471
imp 291 14472
imp 249 14473
all 14474
all 14475
spec 683 132 2516
spec 14476 117 14477
spec 14457 17 14478
spec 14446 1 14479
mp 249 14480 2516
mp 14379 14481 2516
= 953 14380
imp 14483 89
all 14484
imp 14485 89
= 1511 14394
imp 14487 89
all 14488
imp 14489 89
imp 14399 14436
imp 14490 14491
imp 113 6808
imp 3346 14493
all 14494
spec 130 132 2516
spec 14495 8984 14496
spec 14492 1 14497
= 8984 8984
spec 14484 5 2516
refl 8984
law 14501
mp 14499 14500 14502
intro 14503
mp 14486 14498 14504
mp 14385 14505 2516
mp 2839 14482 14506
imp 12463 345
imp 965 14508
all 14509
all 14510
imp 14511 89
imp 1741 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
s 4442
= 582 14521
imp 14522 89
all 14523
imp 14524 89
* 1 14521
+ 14526 132
= 5 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14525 14532
imp 14533 89
= 132 12090
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 12088 14539
imp 14540 89
= 117 12090
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 12088 14546
imp 14547 89
imp 14541 14548
imp 864 14549
all 14550
all 14551
imp 14552 89
imp 14534 14553
imp 14554 89
imp 14555 89
all 14556
imp 9724 436
imp 249 14558
all 14559
= 8 532
imp 14561 89
all 14562
imp 14563 89
imp 14564 517
imp 249 14565
all 14566
* 809 132
s 14568
= 174 14569
imp 14570 89
all 14571
imp 14572 89
* 1 14569
+ 14574 17
= 5 14575
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 14573 14580
imp 14581 89
= 384 541
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 538 14587
imp 14588 89
imp 14589 555
imp 965 14590
all 14591
all 14592
imp 14593 89
imp 14582 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 284 14599
imp 14567 14600
imp 513 14601
imp 284 388
imp 249 14603
all 14604
= 5 13007
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 13005 14610
imp 14611 89
= 532 712
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 709 14617
imp 14618 89
= 117 712
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 709 14624
imp 14625 89
imp 14619 14626
imp 531 14627
all 14628
all 14629
imp 14630 89
imp 14612 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 383 14636
imp 14605 14637
imp 379 14638
all 14639
spec 571 1 2516
spec 570 5 14641
spec 14640 117 14642
spec 14602 17 14643
mp 245 14644 2516
mp 14560 14645 2516
= 14395 17
imp 14647 89
all 14648
imp 14649 89
= 118 14394
imp 14651 89
all 14652
imp 14653 89
+ 539 132
= 133 14655
imp 14656 89
all 14657
imp 14658 89
+ 14655 1
= 14660 5
imp 14661 89
all 14662
imp 14663 89
imp 14664 655
imp 14659 14665
imp 113 2839
imp 9936 14667
all 14668
spec 130 17 2516
spec 14669 14380 14670
spec 14666 5 14671
= 8691 14380
spec 14652 384 2516
spec 11639 384 11640
mp 14673 14674 14675
intro 14676
mp 14654 14672 14677
mp 14650 14678 2516
mp 122 14646 14679
imp 12486 345
imp 1407 14681
all 14682
all 14683
imp 14684 89
imp 6221 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
spec 14691 1 2516
imp 1187 14548
imp 864 14695
all 14696
all 14697
imp 14698 89
imp 14534 14699
imp 14700 89
spec 14515 17 2516
mp 14534 2516 2516
= 384 12391
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 12389 14708
imp 14709 89
= 132 12391
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 12389 14715
imp 14716 89
imp 14710 14717
imp 14018 14718
= 384 712
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 709 14724
imp 14725 89
imp 14619 14726
imp 1407 14727
all 14728
spec 14729 5 2516
spec 14719 1 14730
mp 864 14731 2516
* 303 1043
s 14733
= 7 14734
imp 14735 89
all 14736
imp 14737 89
* 1 14734
+ 14739 5
= 966 14740
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 14738 14745
imp 14746 89
imp 14747 14710
imp 14018 14748
imp 12486 14619
imp 1407 14750
all 14751
spec 14752 5 2516
spec 14749 1 14753
mp 864 14754 2516
mp 1187 14755 2516
mp 14541 14732 14756
intro 14757
intro 14758
gen 14759
gen 14760
mp 14698 14703 14761
intro 14762
mp 14701 14702 14763
intro 14764
mp 14517 14694 14765
intro 14766
intro 14767
mp 14552 2516 2516
intro 14769
intro 14770
mp 14554 2516 14771
intro 14772
dne 14773
mp 14552 14768 14774
intro 14775
intro 14703
intro 14777
mp 14554 2516 14778
intro 14779
dne 14780
mp 14534 14776 14781
intro 14782
mp 14555 14783 2516
mp 14693 2516 14784
intro 14785
gen 14786
mp 14557 14680 14787
intro 14788
dne 14789
mp 14520 2516 14790
intro 14791
gen 14792
mp 14429 14507 14793
intro 14794
dne 14795
intro 14796
mp 14385 2516 2516
intro 14798
intro 14799
mp 14387 2516 14800
intro 14801
dne 14802
mp 14385 14797 14803
intro 14804
mp 14379 2516 2516
intro 14806
intro 14807
mp 14387 2516 14808
intro 14809
dne 14810
mp 14379 14805 14811
intro 14812
mp 14388 2516 2516
intro 14814
intro 14815
mp 14390 2516 14816
intro 14817
dne 14818
mp 14388 14813 14819
intro 14820
mp 249 2516 2516
intro 14822
intro 14823
mp 14390 2516 14824
intro 14825
dne 14826
mp 249 14821 14827
intro 14828
mp 14391 14829 2516
mp 14423 2516 14830
intro 14831
gen 14832
mp 14393 14410 14833
intro 14834
dne 14835
gen 14836
gen 14837
gen 14838
gen 14839
mp 736 14376 14840
intro 14841
= 174 132
imp 14843 89
all 14844
imp 14845 89
imp 719 14548
imp 14846 14847
all 14848
all 14849
imp 14850 89
all 14851
imp 14852 89
imp 284 14853
all 14854
= 25 17
imp 14856 89
all 14857
imp 14858 89
spec 14854 5 2516
spec 97 5 2516
mp 14859 14860 14861
intro 14862
= 174 581
imp 14864 89
all 14865
imp 14866 89
imp 14867 14847
all 14868
all 14869
imp 14870 89
all 14871
imp 14872 89
imp 443 14873
imp 14854 14874
all 14875
imp 757 671
all 14877
all 14878
imp 14879 89
all 14880
imp 14881 89
imp 13352 14882
ind 14854
= 0 338
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 327 14889
imp 14890 89
imp 12097 14891
imp 757 14892
all 14893
all 14894
spec 14880 0 2516
mp 14895 14896 13382
intro 14897
intro 14898
mp 14883 14884 14899
mp 284 2516 2516
imp 1187 555
imp 6978 14902
all 14903
all 14904
imp 14905 89
all 14906
imp 14907 89
imp 12398 89
all 14909
imp 719 89
all 14911
imp 14912 89
= 1043 338
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 327 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
all 14923
spec 355 384 2516
spec 14924 132 14925
spec 14913 5 14926
imp 12463 14626
imp 813 14928
all 14929
all 14930
imp 14931 89
all 14932
imp 14933 89
* 581 384
s 14935
= 174 14936
imp 14937 89
all 14938
imp 14939 89
* 1 14936
+ 14941 17
= 5 14942
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 14940 14947
imp 14948 89
imp 14726 14626
imp 703 14950
all 14951
all 14952
imp 14953 89
imp 14949 14954
imp 14955 89
imp 14956 89
all 14957
imp 9724 3287
imp 249 14959
all 14960
* 583 532
s 14962
= 174 14963
imp 14964 89
all 14965
imp 14966 89
* 1 14963
+ 14968 17
= 5 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14967 14974
imp 14975 89
= 532 1180
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 1178 14981
imp 14982 89
= 117 1180
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 1178 14988
imp 14989 89
imp 14983 14990
imp 864 14991
all 14992
all 14993
imp 14994 89
imp 14976 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 9724 15000
imp 14961 15001
imp 8357 15002
imp 284 9741
imp 249 15004
all 15005
= 5 12979
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
imp 12978 15011
imp 15012 89
= 539 12456
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 12454 15018
imp 15019 89
= 117 12456
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 12454 15025
imp 15026 89
imp 15020 15027
imp 531 15028
all 15029
all 15030
imp 15031 89
imp 15013 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 14564 15037
imp 15006 15038
imp 9158 15039
all 15040
= 710 541
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 538 15046
imp 15047 89
imp 15048 555
imp 531 15049
all 15050
all 15051
imp 15052 89
imp 527 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 284 15058
imp 520 15059
imp 513 15060
all 15061
all 15062
spec 571 5 2516
spec 15063 117 15064
spec 15041 17 15065
spec 15003 1 15066
mp 379 15067 2516
= 8 539
imp 15069 89
all 15070
imp 15071 89
imp 15072 3287
imp 249 15073
spec 15074 1 2516
mp 249 15075 2516
= 133 532
imp 15077 89
all 15078
imp 15079 89
= 25 384
imp 15081 89
all 15082
imp 15083 89
imp 2839 113
imp 15084 15085
spec 130 1 2516
spec 129 117 15087
spec 15086 384 15088
mp 383 15089 2516
mp 15080 15090 2516
mp 14564 15076 15091
intro 15092
intro 15093
gen 15094
mp 391 15068 15095
= 1754 132
imp 15097 89
all 15098
imp 15099 89
imp 9137 113
imp 12603 15101
spec 129 532 15087
spec 15102 117 15103
* 581 539
s 15105
= 7 15106
imp 15107 89
all 15108
imp 15109 89
* 1 15106
+ 15111 5
= 710 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
= 8 710
imp 15120 89
all 15121
imp 15122 89
imp 15119 15123
= 8 1043
imp 15125 89
all 15126
imp 15127 89
imp 1187 15128
all 15129
= 8 966
imp 15131 89
all 15132
imp 15133 89
imp 12967 15134
all 15135
all 15136
spec 576 532 2516
spec 15137 384 15138
spec 15130 17 15139
spec 15124 1 15140
mp 12398 15141 2516
mp 15072 15104 15142
mp 15100 15143 2516
mp 383 15096 15144
imp 12486 14990
imp 2711 15146
all 15147
all 15148
imp 15149 89
all 15150
imp 15151 89
spec 15150 1 2516
= 5 384
imp 15154 89
= 685 539
imp 15156 89
all 15157
imp 15158 89
= 532 13105
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 13104 15164
imp 15165 89
= 132 13105
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 13104 15171
imp 15172 89
imp 15166 15173
imp 15159 15174
= 384 12456
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 12454 15180
imp 15181 89
imp 15020 15182
imp 965 15183
all 15184
spec 15185 5 2516
spec 15175 1 15186
mp 703 15187 2516
* 303 966
s 15189
= 7 15190
imp 15191 89
all 15192
imp 15193 89
* 1 15190
+ 15195 5
= 1519 15196
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 15194 15201
imp 15202 89
imp 15203 15166
imp 15159 15204
imp 12510 15020
imp 965 15206
all 15207
spec 15208 5 2516
spec 15205 1 15209
mp 703 15210 2516
mp 12463 15211 2516
mp 14726 15188 15212
intro 15213
= 25 532
imp 15215 89
all 15216
imp 15217 89
spec 12606 384 12607
spec 4414 384 4415
mp 813 15220 2516
mp 15218 15219 15221
mp 15155 15222 2516
mp 703 15214 15223
mp 14626 2516 15224
intro 15225
* 6 710
s 15227
= 174 15228
imp 15229 89
all 15230
imp 15231 89
* 1 15228
+ 15233 17
= 132 15234
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 15232 15239
imp 15240 89
subst 1630 5 384 2516 5402
* 809 1043
s 15243
= 7 15244
imp 15245 89
all 15246
imp 15247 89
* 1 15244
+ 15249 5
= 966 15250
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 15248 15255
imp 15256 89
* 1411 710
s 15258
= 7 15259
imp 15260 89
all 15261
imp 15262 89
* 1 15259
+ 15264 5
= 132 15265
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15263 15270
imp 15271 89
= 582 15244
imp 15273 89
all 15274
imp 15275 89
+ 15249 132
= 966 15277
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
imp 15276 15282
imp 15283 89
* 1411 966
s 15285
= 1729 15286
imp 15287 89
all 15288
imp 15289 89
* 1 15286
+ 15291 384
= 1519 15292
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 15290 15297
imp 15298 89
= 7 15286
imp 15300 89
all 15301
imp 15302 89
+ 15291 5
= 1519 15304
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
imp 15303 15309
imp 15310 89
imp 15311 4984
imp 15299 15312
* 3204 1519
s 15314
= 174 15315
imp 15316 89
all 15317
imp 15318 89
* 1 15315
+ 15320 17
= 1762 15321
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 15319 15326
imp 15327 89
= 7 15315
imp 15329 89
all 15330
imp 15331 89
+ 15320 5
= 1762 15333
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 15332 15338
imp 15339 89
imp 15340 109
imp 15328 15341
all 15342
* 303 1762
s 15344
= 174 15345
imp 15346 89
all 15347
imp 15348 89
* 1 15345
+ 15350 17
= 2896 15351
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
imp 15349 15356
imp 15357 89
= 7 15345
imp 15359 89
all 15360
imp 15361 89
+ 15350 5
= 2896 15363
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 15362 15368
imp 15369 89
imp 15370 109
imp 15358 15371
all 15372
all 15373
= 3362 482
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 480 15379
imp 15380 89
= 3362 637
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 636 15386
imp 15387 89
imp 15388 109
imp 15381 15389
all 15390
all 15391
all 15392
spec 650 1043 2516
spec 15393 710 15394
spec 15374 384 15395
spec 15343 117 15396
spec 15313 1 15397
mp 15284 15398 2516
mp 15257 15399 2516
subst 15272 117 1 15400 2516
intro 15401
* 6 966
s 15403
= 174 15404
imp 15405 89
all 15406
imp 15407 89
* 1 15404
+ 15409 17
= 1519 15410
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
imp 15408 15415
imp 15416 89
subst 6919 384 5 15242 6921
subst 15417 5 384 15418 2516
mp 15257 15402 15419
subst 15241 384 5 15242 15420
mp 14626 2516 15421
intro 15422
mp 15155 15226 15423
intro 15424
dne 15425
intro 15426
intro 15427
gen 15428
gen 15429
mp 14931 15153 15430
intro 15431
intro 15432
mp 14953 2516 2516
intro 15434
intro 15435
mp 14955 2516 15436
intro 15437
dne 15438
mp 14953 15433 15439
intro 15440
mp 14949 2516 2516
intro 15442
intro 15443
mp 14955 2516 15444
intro 15445
dne 15446
mp 14949 15441 15447
intro 15448
mp 14956 15449 2516
mp 15152 2516 15450
intro 15451
gen 15452
mp 14958 15145 15453
intro 15454
dne 15455
mp 14934 2516 15456
intro 15457
gen 15458
mp 14910 14927 15459
intro 15460
dne 15461
mp 14908 2516 15462
intro 15463
gen 15464
mp 14852 14901 15465
intro 15466
dne 15467
intro 15468
= 25 173
imp 15470 89
all 15471
imp 15472 89
imp 191 113
imp 15473 15474
spec 129 198 15087
spec 15475 17 15476
spec 107 1 2516
mp 107 15477 15478
mp 443 15479 2516
mp 284 15469 15480
intro 15481
intro 15482
gen 15483
mp 14876 14900 15484
mp 14855 14863 15485
intro 15486
intro 15487
intro 15488
gen 15489
gen 15490
gen 15491
gen 15492
mp 684 14842 15493
intro 15494
+ 490 5
= 15496 384
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 636 15501
imp 15502 89
+ 490 17
= 15504 384
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 480 15509
imp 15510 89
= 685 14936
imp 15512 89
all 15513
imp 15514 89
* 14936 1
+ 15516 117
= 15517 532
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
imp 15515 15522
imp 15523 89
= 7 14936
imp 15525 89
all 15526
imp 15527 89
+ 15516 5
= 15529 532
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
imp 15528 15534
imp 15535 89
imp 15536 1983
imp 15524 15537
* 14963 1
+ 15539 17
= 15540 539
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 14967 15545
imp 15546 89
= 7 14963
imp 15548 89
all 15549
imp 15550 89
+ 15539 5
= 15552 539
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 15551 15557
imp 15558 89
imp 15559 109
imp 15547 15560
all 15561
= 607 710
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 606 15567
imp 15568 89
= 309 710
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 307 15574
imp 15575 89
imp 15576 109
imp 15569 15577
all 15578
all 15579
spec 626 132 2516
spec 15580 322 15581
spec 15562 5 15582
spec 15538 1 15583
+ 14941 5
= 532 15585
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 15528 15590
imp 15591 89
imp 15592 15536
* 534 1
+ 15594 5
= 15595 539
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 538 15600
imp 15601 89
imp 548 15602
all 15603
= 710 338
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 327 15609
imp 15610 89
= 329 710
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 327 15616
imp 15617 89
imp 15611 15618
all 15619
all 15620
spec 631 132 2516
spec 15621 117 15622
spec 15604 17 15623
spec 15593 5 15624
mp 489 15625 2516
mp 15511 15584 15626
spec 15593 1 15624
mp 644 15628 2516
mp 15503 15627 15629
intro 15630
intro 15631
gen 15632
gen 15633
gen 15634
gen 15635
gen 15636
mp 651 15495 15637
intro 15638
mp 327 2516 2516
intro 15640
intro 15641
mp 344 2516 15642
intro 15643
dne 15644
mp 327 2516 15645
mp 342 2516 2516
intro 15647
intro 15648
mp 344 2516 15649
intro 15650
dne 15651
spec 15506 1 2516
* 448 5
+ 15654 17
= 15655 1
subst 2965 132 338 2516 2967
= 15655 42
= 490 481
spec 66 323 2516
spec 15659 1 15660
refl 329
law 15662
subst 15658 328 337 15661 15663
subst 15656 338 132 15657 15664
mp 330 15653 15665
intro 15666
mp 15508 2516 15667
intro 15668
gen 15669
mp 341 15652 15670
intro 15671
dne 15672
mp 333 15646 15673
intro 15674
intro 15675
gen 15676
gen 15677
gen 15678
gen 15679
mp 632 15639 15680
intro 15681
imp 593 89
all 15683
+ 588 17
= 589 15685
= 4693 1865
= 132 117
imp 15687 15688
= 11618 13
= 384 5
imp 15690 15691
all 15692
spec 46 117 2516
spec 15693 17 15694
spec 15689 588 15695
+ 13853 132
= 15697 1
* 583 1
+ 15699 117
+ 13853 117
= 15700 15701
imp 284 1983
imp 126 15703
spec 219 5 2516
spec 15704 1 15705
= 685 583
imp 15707 89
all 15708
imp 15709 89
= 582 809
imp 15711 89
all 15712
imp 15713 89
+ 884 117
= 15715 532
+ 15699 132
= 15717 532
imp 15718 209
imp 15716 15719
imp 15714 15720
= 1729 1411
imp 15722 89
all 15723
imp 15724 89
+ 986 132
= 15726 539
* 809 1
+ 15728 384
= 15729 539
imp 15730 209
imp 15727 15731
imp 15725 15732
all 15733
= 4744 3204
imp 15735 89
all 15736
imp 15737 89
+ 1412 384
= 15739 710
* 1411 1
+ 15741 17
= 15742 710
imp 15743 209
imp 15740 15744
imp 15738 15745
all 15746
all 15747
= 582 3256
imp 15749 89
all 15750
imp 15751 89
+ 3205 117
= 15753 1043
* 3204 1
+ 15755 17
= 15756 1043
imp 15757 209
imp 15754 15758
imp 15752 15759
all 15760
all 15761
all 15762
= 589 966
= 592 966
imp 15765 209
imp 15764 15766
imp 587 15767
all 15768
all 15769
all 15770
all 15771
spec 601 384 2516
spec 15772 132 15773
spec 15763 17 15774
spec 15748 117 15775
spec 15734 1 15776
spec 15721 5 15777
mp 15710 15778 2516
mp 593 15779 2516
mp 590 15780 2516
mp 113 15706 15781
= 1729 809
imp 15783 89
all 15784
imp 15785 89
= 15697 532
= 15700 532
imp 15788 284
imp 15787 15789
imp 15786 15790
= 4744 1411
imp 15792 89
all 15793
imp 15794 89
+ 986 384
= 15796 539
+ 15728 132
= 15798 539
imp 15799 209
imp 15797 15800
imp 15795 15801
all 15802
= 4758 3204
imp 15804 89
all 15805
imp 15806 89
+ 1412 532
= 15808 710
imp 15809 15744
imp 15807 15810
all 15811
all 15812
spec 15763 117 15774
spec 15813 17 15814
spec 15803 5 15815
spec 15791 1 15816
mp 587 15817 2516
mp 590 15818 2516
mp 593 15819 2516
mp 209 15782 15820
subst 1630 5 1 15821 5402
subst 2034 1 5 15822 3064
refl 15685
law 15824
subst 15702 5 1 15823 15825
= 1 15715
refl 592
law 15828
subst 15827 592 384 2516 15829
subst 6804 592 15685 15826 15830
subst 15698 384 15685 15831 2516
mp 15686 15696 15832
mp 4919 2516 15833
intro 15834
gen 15835
mp 15684 2516 15836
intro 15837
dne 15838
mp 37 2516 15839
intro 15840
gen 15841
mp 610 2516 15842
intro 15843
dne 15844
intro 15845
mp 618 2516 2516
intro 15847
intro 15848
mp 620 2516 15849
intro 15850
dne 15851
mp 618 15846 15852
intro 15853
mp 307 2516 2516
intro 15855
intro 15856
mp 620 2516 15857
intro 15858
dne 15859
mp 307 15854 15860
intro 15861
mp 621 15862 2516
intro 15863
mp 611 2516 2516
intro 15865
intro 15866
mp 613 2516 15867
intro 15868
dne 15869
mp 611 15864 15870
intro 15871
mp 606 2516 2516
intro 15873
intro 15874
mp 613 2516 15875
intro 15876
dne 15877
mp 606 15872 15878
intro 15879
mp 614 15880 2516
intro 15881
intro 15882
gen 15883
gen 15884
gen 15885
gen 15886
mp 627 15682 15887
intro 15888
s 15697
+ 15890 1
= 15891 15697
imp 15892 89
all 15893
imp 15894 89
spec 186 589 2516
+ 15715 1
= 15897 15697
imp 15898 89
all 15899
imp 15900 89
= 15891 15715
imp 15902 89
all 15903
imp 15904 89
+ 14165 384
s 15906
+ 15907 1
+ 4749 132
= 15908 15909
imp 15910 89
all 15911
imp 15912 89
+ 15909 1
= 15914 5
imp 15915 89
all 15916
imp 15917 89
= 15908 5
imp 15919 89
all 15920
imp 15921 89
imp 15918 15922
imp 15913 15923
* 1411 132
+ 15925 532
s 15926
+ 15927 1
= 15928 17
imp 15929 89
all 15930
imp 15931 89
= 15928 5
imp 15933 89
all 15934
imp 15935 89
imp 113 15936
imp 15932 15937
all 15938
s 589
spec 130 15940 2516
spec 15939 592 15941
spec 15924 589 15942
+ 13853 583
+ 15944 1
= 15945 15715
imp 15946 89
all 15947
imp 15948 89
= 15891 15944
imp 15950 89
all 15951
imp 15952 89
+ 14165 809
= 15908 15954
imp 15955 89
all 15956
imp 15957 89
+ 15954 1
= 15959 5
imp 15960 89
all 15961
imp 15962 89
imp 15963 15922
imp 15958 15964
+ 588 581
spec 15939 15966 15941
spec 15965 592 15967
+ 13853 581
+ 15969 1
= 15970 15944
imp 15971 89
all 15972
imp 15973 89
= 15891 15969
imp 15975 89
all 15976
imp 15977 89
+ 14165 583
= 15908 15979
imp 15980 89
all 15981
imp 15982 89
+ 15979 1
= 15984 5
imp 15985 89
all 15986
imp 15987 89
imp 15988 15922
imp 15983 15989
+ 588 303
spec 15939 15991 15941
spec 15990 15966 15992
= 15940 15991
= 15890 1
imp 15995 15922
spec 115 15940 2516
spec 15996 15991 15997
= 1 15969
addS 588 117
law 16000
refl 15991
law 16002
subst 15999 15991 15940 16001 16003
mp 15994 15998 16004
mp 15978 15993 16005
+ 13853 1
= 16007 13853
imp 16008 89
all 16009
imp 16010 89
+ 14165 1
= 16012 14165
imp 16013 89
all 16014
imp 16015 89
= 1729 5
imp 16017 89
all 16018
imp 16019 89
+ 14165 5
= 15984 16021
imp 16022 89
all 16023
imp 16024 89
imp 16020 16025
imp 16016 16026
+ 15925 1
= 16028 15925
imp 16029 89
all 16030
imp 16031 89
+ 15925 17
+ 16033 1
+ 15925 5
= 16034 16035
imp 16036 89
all 16037
imp 16038 89
imp 113 16039
imp 16032 16040
all 16041
+ 12777 1
= 16043 117
imp 16044 89
all 16045
imp 16046 89
+ 12777 17
+ 16048 1
= 16049 140
imp 16050 89
all 16051
imp 16052 89
imp 113 16053
imp 16047 16054
all 16055
all 16056
spec 149 588 2516
spec 16057 588 16058
spec 16042 303 16059
spec 16027 581 16060
spec 97 588 2516
mp 16011 16061 16062
mp 587 16063 2516
mp 15974 16006 16064
mp 15953 15968 16065
+ 884 1
= 16067 15715
imp 16068 89
all 16069
imp 16070 89
= 15945 884
imp 16072 89
all 16073
imp 16074 89
= 15959 4749
imp 16076 89
all 16077
imp 16078 89
= 4750 5
imp 16080 89
all 16081
imp 16082 89
imp 16083 15963
imp 16079 16084
+ 15925 1411
+ 16086 1
= 16087 17
imp 16088 89
all 16089
imp 16090 89
= 16087 5
imp 16092 89
all 16093
imp 16094 89
imp 113 16095
imp 16091 16096
all 16097
spec 130 15966 2516
spec 16098 591 16099
spec 16085 592 16100
* 583 173
+ 16102 1
= 16103 884
imp 16104 89
all 16105
imp 16106 89
= 15945 16102
imp 16108 89
all 16109
imp 16110 89
* 809 303
= 15959 16112
imp 16113 89
all 16114
imp 16115 89
+ 16112 1
= 16117 5
imp 16118 89
all 16119
imp 16120 89
imp 16121 15963
imp 16116 16122
* 581 6
spec 16098 16124 16099
spec 16123 591 16125
= 15966 16124
= 15944 1
imp 16128 15963
spec 115 15966 2516
spec 16129 16124 16130
= 1 16102
mulS 581 5
law 16133
refl 16124
law 16135
subst 16132 16124 15966 16134 16136
mp 16127 16131 16137
mp 16111 16126 16138
= 16117 986
imp 16140 89
all 16141
imp 16142 89
imp 3551 16143
imp 14164 16144
= 4758 1411
imp 16146 89
all 16147
imp 16148 89
= 4764 1412
imp 16150 89
all 16151
imp 16152 89
imp 113 16153
imp 16149 16154
all 16155
= 5499 117
imp 16157 89
all 16158
imp 16159 89
* 3204 17
+ 16161 1
= 16162 153
imp 16163 89
all 16164
imp 16165 89
imp 113 16166
imp 16160 16167
all 16168
all 16169
spec 162 581 2516
spec 16170 581 16171
spec 16156 6 16172
spec 16145 1 16173
mp 14160 16174 14198
mp 191 16175 2516
mp 16107 16139 16176
mp 16075 16101 16177
= 592 592
spec 16069 17 2516
mp 16179 16180 15829
intro 16181
mp 16071 16178 16182
mp 15949 16066 16183
mp 15905 15943 16184
= 592 589
= 15715 1
imp 16187 15918
spec 115 592 2516
spec 16188 589 16189
= 1 15697
refl 589
law 16192
subst 16191 589 384 2516 16193
subst 16187 384 589 16194 2516
mp 16186 16190 16195
mp 15901 16185 16196
mp 15895 15896 16197
intro 16198
imp 209 89
spec 579 1 2516
spec 578 5 16201
mp 16200 16202 2516
mp 191 16199 16203
intro 16204
dne 16205
intro 16206
intro 16207
intro 16208
gen 16209
gen 16210
gen 16211
gen 16212
gen 16213
gen 16214
mp 602 15889 16215
intro 16216
imp 2034 89
spec 215 1 2516
spec 214 5 16219
imp 292 284
spec 211 5 2516
spec 16221 1 16222
mp 205 16223 2516
mp 209 16220 16224
imp 1983 126
spec 115 5 2516
spec 16226 1 16227
subst 2034 1 5 2516 3064
mp 109 16228 16229
mp 113 2516 16230
intro 16231
mp 16218 16225 16232
intro 16233
gen 16234
gen 16235
mp 580 16217 16236
intro 16237
+ 5 337
= 16239 132
spec 15082 337 2516
* 5 448
+ 17 16242
= 16243 1
= 25 42
spec 15 5 2516
spec 16245 337 16246
subst 16244 338 132 15657 16247
mp 16240 16241 16248
intro 16249
mp 15084 2516 16250
intro 16251
gen 16252
mp 341 15652 16253
intro 16254
dne 16255
intro 16256
gen 16257
gen 16258
gen 16259
gen 16260
mp 577 16238 16261
intro 16262
* 6 384
s 16264
* 16265 1
* 14936 17
s 16267
= 16266 16268
imp 16269 89
all 16270
imp 16271 89
imp 4402 16272
all 16273
imp 16274 89
all 16275
imp 209 388
imp 249 16277
all 16278
* 6 532
s 16280
* 16281 1
* 12385 17
s 16283
= 16282 16284
imp 16285 89
all 16286
imp 16287 89
imp 443 16288
all 16289
imp 16290 89
all 16291
imp 16292 89
imp 16279 16293
imp 379 16294
spec 462 17 2516
spec 16295 5 16296
mp 513 16297 2516
mp 520 16298 2516
+ 14941 117
= 5 16300
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
imp 15515 16305
imp 16306 89
imp 719 14626
imp 703 16308
all 16309
all 16310
imp 16311 89
imp 16307 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
s 15654
* 447 384
+ 16319 17
* 16318 16320
+ 384 16321
= 16322 482
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 480 16327
imp 16328 89
* 14963 117
s 16330
* 14962 539
+ 16332 132
* 16331 16333
+ 539 16334
= 16335 541
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 538 16340
imp 16341 89
imp 548 16342
imp 531 16343
all 16344
all 16345
imp 16346 89
imp 16329 16347
imp 16348 89
s 328
* 322 132
+ 16351 5
* 16350 16352
+ 132 16353
spec 16315 16354 2516
= 25 447
imp 16356 89
all 16357
imp 16358 89
imp 126 4413
spec 180 5 2516
spec 16360 322 16361
= 133 447
imp 16363 89
all 16364
imp 16365 89
imp 2839 126
imp 9909 16367
imp 113 655
imp 1444 16369
all 16370
spec 130 5 2516
spec 16371 117 16372
spec 16368 322 16373
mp 9720 16374 2516
+ 12271 1
= 16376 447
imp 16377 89
all 16378
imp 16379 89
= 133 12271
imp 16381 89
all 16382
imp 16383 89
* 51 384
= 953 16385
imp 16386 89
all 16387
imp 16388 89
+ 16385 1
= 16390 5
imp 16391 89
all 16392
imp 16393 89
imp 16394 2839
imp 16389 16395
imp 113 14436
imp 3293 16397
all 16398
spec 130 117 2516
spec 16399 3765 16400
spec 16396 322 16401
= 117 3765
imp 4984 2839
spec 115 117 2516
spec 16404 3765 16405
= 1 12271
spec 56 117 2516
refl 3765
law 16409
subst 16407 3765 117 16408 16410
mp 16403 16406 16411
mp 16384 16402 16412
= 133 132
imp 16414 89
all 16415
imp 16416 89
= 236 303
imp 16418 89
all 16419
imp 16420 89
= 236 581
imp 16422 89
all 16423
imp 16424 89
= 16390 588
imp 16426 89
all 16427
imp 16428 89
imp 2839 16429
imp 16425 16430
= 236 583
imp 16432 89
all 16433
imp 16434 89
+ 3688 1
= 16436 884
imp 16437 89
all 16438
imp 16439 89
imp 113 16440
imp 16435 16441
all 16442
= 16436 153
imp 16444 89
all 16445
imp 16446 89
imp 113 16447
imp 513 16448
all 16449
all 16450
spec 162 51 2516
spec 16451 173 16452
spec 16443 117 16453
spec 16431 117 16454
spec 240 17 2516
mp 16421 16455 16456
spec 97 117 2516
mp 16417 16457 16458
mp 16380 16413 16459
mp 16366 16375 16460
mp 16359 16362 16461
mp 480 2516 16462
* 1 16352
+ 16464 132
* 16465 323
+ 16466 5
= 16354 16467
spec 16324 16465 2516
s 490
* 16470 16320
+ 384 16471
* 1 16320
+ 16473 384
* 16474 448
+ 16475 17
= 16472 16476
s 15516
* 14935 532
+ 16479 5
* 16478 16480
+ 532 16481
* 1 16480
+ 16483 532
* 16484 14936
+ 16485 5
= 16482 16486
all 16487
s 15539
* 14962 17
+ 16490 5
* 16489 16491
+ 17 16492
* 1 16491
+ 16494 17
* 16495 14963
+ 16496 5
= 16493 16497
all 16498
all 16499
spec 475 322 2516
spec 16500 132 16501
spec 16488 5 16502
spec 16477 1 16503
mp 16468 16469 16504
intro 16505
mp 16326 16463 16506
intro 16507
mp 16329 2516 16508
= 15594 16334
imp 16510 89
all 16511
imp 16512 89
* 12942 1
= 16514 5
imp 16515 89
all 16516
imp 16517 89
+ 710 5
= 16519 12979
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
imp 12978 16524
imp 16525 89
imp 16518 16526
imp 12986 16527
+ 16479 117
* 16268 16529
= 174 12988
imp 16531 89
all 16532
imp 16533 89
+ 12993 17
= 1043 16535
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
imp 16534 16540
imp 16541 89
* 12988 1
= 16543 5
imp 16544 89
all 16545
imp 16546 89
+ 1043 5
= 16548 16535
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16534 16553
imp 16554 89
imp 16547 16555
imp 16542 16556
all 16557
= 174 14734
imp 16559 89
all 16560
imp 16561 89
+ 14739 17
= 966 16563
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 16562 16568
imp 16569 89
* 14734 1
= 16571 5
imp 16572 89
all 16573
imp 16574 89
+ 966 5
= 16576 16563
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 16562 16581
imp 16582 89
imp 16575 16583
imp 16570 16584
all 16585
all 16586
= 1519 482
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 480 16592
imp 16593 89
+ 1519 5
= 16595 482
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 480 16600
imp 16601 89
imp 494 16602
imp 16594 16603
all 16604
all 16605
all 16606
spec 508 532 2516
spec 16607 384 16608
spec 16587 5 16609
spec 16558 1 16610
spec 16528 16530 16611
mp 548 16612 2516
= 15594 16331
imp 16614 89
all 16615
imp 16616 89
* 809 539
s 16618
* 16619 132
s 16620
= 16514 16621
imp 16622 89
all 16623
imp 16624 89
* 16621 5
= 16514 16626
imp 16627 89
all 16628
imp 16629 89
imp 16625 16630
= 16543 17
imp 16632 89
all 16633
imp 16634 89
= 16543 69
imp 16636 89
all 16637
imp 16638 89
imp 16635 16639
all 16640
spec 269 16265 2516
spec 16641 16268 16642
spec 16631 16529 16643
= 7 532
imp 16645 89
all 16646
imp 16647 89
* 6 539
s 16649
* 16650 1
= 16651 16621
imp 16652 89
all 16653
imp 16654 89
imp 16648 16655
spec 16656 5 2516
mp 531 16657 2516
mp 16617 16644 16658
mp 16513 16613 16659
intro 16660
intro 16661
gen 16662
gen 16663
mp 16346 16509 16664
intro 16665
mp 16349 16355 16666
intro 16667
mp 16317 2516 16668
intro 16669
gen 16670
mp 16276 16299 16671
intro 16672
dne 16673
intro 16674
intro 16675
intro 16676
gen 16677
gen 16678
gen 16679
gen 16680
mp 572 16263 16681
intro 16682
mp 480 2516 2516
intro 16684
intro 16685
mp 488 2516 16686
intro 16687
dne 16688
mp 480 2516 16689
mp 486 2516 2516
intro 16691
intro 16692
mp 488 2516 16693
intro 16694
dne 16695
+ 532 17
= 16697 16300
imp 16698 89
all 16699
imp 16700 89
= 15516 17
imp 16702 89
all 16703
+ 539 117
+ 14968 132
= 16705 16706
imp 16707 89
all 16708
imp 16709 89
* 8 14936
+ 16711 117
= 16697 16712
spec 16708 8 2516
* 18 14963
+ 16715 132
= 1865 16716
* 5 14936
+ 16718 117
= 1 539
refl 532
law 16721
subst 16720 532 16719 2516 16722
* 17 14963
+ 16724 132
+ 16725 1
= 16726 16716
* 14963 5
= 1 16728
refl 15516
law 16730
subst 16729 15516 17 2516 16731
subst 3006 17 15516 16732 3008
+ 16725 16728
= 16734 1
* 1 10858
* 5 10858
+ 1141 117
+ 16737 16738
+ 5 16739
+ 4944 16740
+ 16736 16741
+ 1 16742
= 1 16716
= 16716 1
+ 16737 1141
+ 5 16746
+ 4944 16747
+ 16736 16748
+ 1 16749
+ 16750 117
* 384 532
* 5 16752
* 17 16752
+ 16754 9114
+ 17 16755
+ 758 16756
+ 16753 16757
+ 5 16758
+ 16759 132
= 16760 1
+ 16749 117
+ 1 16762
+ 16758 132
+ 5 16764
= 16765 8
= 16764 1
+ 16748 117
+ 16736 16768
+ 16757 132
+ 16753 16770
+ 16753 1
= 16771 16772
= 16770 1
+ 16747 117
+ 4944 16775
+ 16756 132
+ 758 16777
+ 758 1
= 16778 16779
= 16777 1
+ 16746 117
+ 5 16782
+ 16755 132
+ 17 16784
= 16785 25
+ 16755 1
+ 9114 1
+ 16754 16788
= 16787 16789
* 532 539
* 117 16791
+ 16792 5
+ 16793 1
+ 16792 8
= 16794 16795
all 16796
spec 23 16737 2516
spec 16797 1141 16798
spec 16790 117 16799
refl 16783
law 16801
subst 16786 16782 16739 16800 16802
+ 16756 1
+ 17 16787
= 16804 16805
+ 117 8
= 164 16807
all 16808
spec 23 5 2516
spec 16809 16746 16810
spec 16806 117 16811
subst 16781 16783 16740 16803 16812
refl 16776
law 16814
subst 16780 16775 16740 16813 16815
+ 16757 1
+ 758 16804
= 16817 16818
+ 10348 5
+ 16820 1
+ 10348 8
= 16821 16822
all 16823
spec 23 4944 2516
spec 16824 16747 16825
spec 16819 117 16826
subst 16774 16776 16741 16816 16827
refl 16769
law 16829
subst 16773 16768 16741 16828 16830
+ 16758 1
+ 16753 16817
= 16832 16833
* 17 16791
+ 16835 5
+ 16836 1
+ 16835 8
= 16837 16838
all 16839
spec 23 16736 2516
spec 16840 16748 16841
spec 16834 117 16842
subst 16767 16769 16742 16831 16843
refl 16763
law 16845
subst 16766 16762 16742 16844 16846
+ 16759 1
+ 5 16832
= 16848 16849
spec 23 1 2516
spec 22 16749 16851
spec 16850 117 16852
subst 16761 16763 16743 16847 16853
= 16716 4693
= 16715 1
+ 10858 384
+ 51 16857
* 13 16858
+ 5 17
+ 16752 532
+ 51 16861
* 16860 16862
= 16863 1
+ 16736 4944
+ 1 16865
+ 16866 16747
+ 16753 758
+ 5 16868
+ 16869 16756
= 16870 1
+ 16865 16747
+ 1 16872
+ 16868 16756
+ 5 16874
= 16875 8
+ 16868 1
+ 16753 16779
= 16877 16878
spec 16840 4944 16841
spec 16879 16747 16880
refl 16873
law 16882
subst 16876 16872 16749 16881 16883
+ 16869 1
+ 5 16877
= 16885 16886
spec 22 16865 16851
spec 16887 16747 16888
subst 16871 16873 16750 16884 16889
* 1 16858
* 5 16858
+ 16891 16892
* 5 16862
* 17 16862
+ 16894 16895
= 16896 1
+ 16866 16892
+ 16869 16895
= 16899 16885
= 16895 1
* 5 16857
+ 2126 16902
* 17 51
* 17 16861
+ 16904 16905
= 16906 1
+ 5 16902
+ 17 16905
= 16909 25
+ 16752 1
* 17 16911
+ 16754 70
= 16912 16913
* 117 8
+ 153 258
= 16915 16916
all 16917
spec 74 5 2516
spec 16918 10858 16919
spec 16914 384 16920
refl 16908
law 16922
subst 16910 16902 16746 16921 16923
+ 1 16905
= 16906 16925
refl 16903
law 16927
subst 16926 2126 5 11384 16928
subst 16907 16908 16747 16924 16929
* 17 236
+ 16904 70
= 16931 16932
spec 16918 51 16919
spec 16933 16857 16934
subst 16901 16903 16747 16930 16935
refl 16898
law 16937
subst 16900 16892 16747 16936 16938
+ 1 16895
= 16896 16940
= 16894 1
* 1 16857
+ 52 16943
* 5 16861
+ 2126 16945
= 16946 1
+ 1 16943
+ 5 16945
= 16949 8
* 5 16911
+ 16753 59
= 16951 16952
spec 74 1 2516
spec 73 10858 16954
spec 16953 384 16955
refl 16948
law 16957
subst 16950 16943 16865 16956 16958
+ 1 16945
= 16946 16960
spec 53 1 2516
refl 16944
law 16963
subst 16961 52 1 16962 16964
subst 16947 16948 16866 16959 16965
* 5 236
+ 2126 59
= 16967 16968
spec 73 51 16954
spec 16969 16857 16970
subst 16942 16944 16866 16966 16971
refl 16893
law 16973
subst 16941 16891 16866 16972 16974
subst 16897 16898 16867 16939 16975
* 16860 1
+ 59 70
= 16977 16978
spec 80 1 2516
spec 79 5 16980
spec 16979 16858 16981
subst 16864 16893 16867 16976 16982
subst 16864 16867 16750 16890 16983
* 13 14936
* 16860 14963
= 16986 16977
= 14963 1
+ 16857 51
+ 16861 51
= 16990 1
+ 51 384
+ 10858 16992
+ 16752 236
+ 51 16911
= 16994 16995
+ 16791 8
+ 16791 1
+ 5 16998
= 16997 16999
all 17000
spec 34 10858 2516
spec 17001 51 17002
spec 16996 384 17003
+ 10858 11677
+ 532 51
+ 16752 17006
= 17007 16911
+ 1 532
= 1511 17009
spec 15 384 2516
spec 17010 51 17011
refl 17005
law 17013
subst 17008 11677 16992 17012 17014
+ 16861 1
+ 16752 1511
= 17016 17017
+ 16791 5
+ 17019 1
= 17020 16997
all 17021
spec 23 10858 2516
spec 17022 384 17023
spec 17018 51 17024
subst 16991 17005 16993 17015 17025
subst 16991 16993 16858 17004 17026
s 16857
= 1 16990
+ 16857 0
s 17030
+ 16861 0
s 17032
= 17033 198
add0 16857
law 17035
refl 17031
law 17037
subst 17034 17030 16857 17036 17038
addS 16857 0
law 17040
subst 16991 17031 17028 17039 17041
refl 16989
law 17043
subst 17029 16989 17028 17042 17044
= 14963 198
= 14962 1
* 4659 384
* 16992 532
= 17049 1
+ 384 10858
spec 17010 10858 17011
+ 16385 10858
* 51 532
+ 17054 16752
+ 1 16752
= 17055 17056
spec 56 384 2516
refl 17053
law 17059
subst 17057 16385 384 17058 17060
* 16992 1
+ 55 1026
= 17062 17063
spec 4685 132 4686
spec 17064 384 17065
subst 17050 17053 17051 17061 17066
subst 17050 17051 16857 17052 17067
= 14962 4061
= 583 1
= 1 11677
= 11677 1
= 11312 198
add0 132
law 17074
refl 4703
law 17076
subst 17073 4702 132 17075 17077
addS 132 0
law 17079
subst 17072 4703 581 17078 17080
refl 4697
law 17082
subst 17071 4697 581 17081 17083
subst 17070 4697 4659 11680 17084
refl 14935
law 17086
subst 17069 581 4659 17085 17087
subst 17047 17048 16857 17068 17088
refl 14936
law 17090
subst 17046 14935 16857 17089 17091
subst 16988 17028 16989 17045 17092
subst 16988 16989 16858 17027 17093
refl 16985
law 17095
subst 16987 14936 16858 17094 17096
= 16715 14968
spec 16245 1 16246
refl 16711
law 17100
subst 17098 8 13 17099 17101
subst 16856 16985 16859 17097 17102
subst 16856 16859 16750 16984 17103
refl 16712
law 17105
subst 16855 16711 16750 17104 17106
subst 16745 16751 16743 16854 17107
subst 16744 16712 16743 17108 17106
+ 16740 16866
+ 9114 132
+ 16754 17111
+ 17 17112
+ 17113 16869
= 17114 1
+ 4944 16739
+ 16736 17116
+ 1 17117
+ 5 17118
+ 758 17112
+ 16753 17120
+ 5 17121
+ 17 17122
= 17123 1
+ 5 17117
+ 1 17125
+ 17 17121
+ 5 17127
= 17128 8
= 17127 1
+ 5 17116
+ 16736 17131
+ 17 17120
+ 16753 17133
= 17134 16772
+ 17 16779
+ 758 25
= 17136 17137
+ 5 118
= 16807 17139
all 17140
spec 34 5 2516
spec 17141 4944 17142
spec 17138 16739 17143
refl 17132
law 17145
subst 17135 17131 16741 17144 17146
+ 17 16772
+ 16753 25
= 17148 17149
spec 17141 16736 17142
spec 17150 17116 17151
subst 17130 17132 16742 17147 17152
refl 17126
law 17154
subst 17129 17125 16742 17153 17155
spec 17141 1 17142
spec 32 17117 17157
subst 17124 17126 16743 17156 17158
+ 16739 16866
+ 5 17160
+ 17112 16869
+ 17 17162
= 17163 25
= 17162 1
+ 4944 16738
+ 16736 17166
+ 1 17167
+ 16737 17168
+ 758 17111
+ 16753 17170
+ 5 17171
+ 16754 17172
= 17173 1
+ 16737 17167
+ 1 17175
+ 16754 17171
+ 5 17177
= 17178 8
= 17177 1
+ 16737 17166
+ 16736 17181
+ 16754 17170
+ 16753 17183
= 17184 16772
+ 16754 16779
+ 16754 1
+ 758 17187
= 17186 17188
+ 16792 1
+ 5 17190
= 16795 17191
all 17192
spec 34 16737 2516
spec 17193 4944 17194
spec 17189 16738 17195
refl 17182
law 17197
subst 17185 17181 17116 17196 17198
+ 16754 16772
+ 16753 17187
= 17200 17201
spec 17193 16736 17194
spec 17202 17166 17203
subst 17180 17182 17117 17199 17204
refl 17176
law 17206
subst 17179 17175 17117 17205 17207
+ 16754 8
+ 5 17187
= 17209 17210
spec 17193 1 17194
spec 17211 17167 17212
subst 17174 17176 17118 17208 17213
+ 16738 16866
+ 16737 17215
+ 17111 16869
+ 16754 17217
= 17218 17187
= 17217 1
+ 4944 117
+ 16736 17221
+ 1 17222
+ 1141 17223
+ 758 132
+ 16753 17225
+ 5 17226
+ 9114 17227
= 17228 1
+ 1141 17222
+ 1 17230
+ 9114 17226
+ 5 17232
= 17233 8
= 17232 1
+ 1141 17221
+ 16736 17236
+ 9114 17225
+ 16753 17238
= 17239 16772
+ 9114 16779
+ 758 16788
= 17241 17242
+ 5647 8
+ 5647 1
+ 5 17245
= 17244 17246
all 17247
spec 34 1141 2516
spec 17248 4944 17249
spec 17243 117 17250
refl 17237
law 17252
subst 17240 17236 17166 17251 17253
+ 9114 16772
+ 16753 16788
= 17255 17256
spec 17248 16736 17249
spec 17257 17221 17258
subst 17235 17237 17167 17254 17259
refl 17231
law 17261
subst 17234 17230 17167 17260 17262
+ 9114 8
+ 5 16788
= 17264 17265
spec 17248 1 17249
spec 17266 17222 17267
subst 17229 17231 17168 17263 17268
+ 117 16866
+ 1141 17270
+ 132 16869
+ 9114 17272
= 17273 16788
= 17272 1
+ 117 16865
+ 1 17276
+ 132 16868
+ 5 17278
= 17279 8
= 17278 1
+ 117 4944
+ 16736 17282
+ 132 758
+ 16753 17284
= 17285 16772
spec 4694 4944 4695
refl 17283
law 17288
subst 17286 17282 17221 17287 17289
+ 132 16772
+ 16753 133
= 17291 17292
+ 384 8
+ 5 953
= 17294 17295
all 17296
spec 34 117 2516
spec 17297 16736 17298
spec 17293 4944 17299
subst 17281 17283 17222 17290 17300
refl 17277
law 17302
subst 17280 17276 17222 17301 17303
spec 17297 1 17298
spec 11671 16865 17305
subst 17275 17277 17223 17304 17306
refl 17271
law 17308
subst 17274 17270 17223 17307 17309
+ 17111 1
+ 9114 133
= 17311 17312
+ 5647 5
+ 17314 1
= 17315 17244
all 17316
spec 23 1141 2516
spec 17317 117 17318
spec 17313 16866 17319
subst 17220 17271 17224 17310 17320
subst 17220 17224 17168 17269 17321
refl 17216
law 17323
subst 17219 17215 17168 17322 17324
+ 17112 1
+ 16754 17311
= 17326 17327
spec 16797 16738 16798
spec 17328 16866 17329
subst 17165 17216 17169 17325 17330
subst 17165 17169 17118 17214 17331
refl 17161
law 17333
subst 17164 17160 17118 17332 17334
+ 17113 1
+ 17 17326
= 17336 17337
spec 16809 16739 16810
spec 17338 16866 17339
subst 17115 17161 17119 17335 17340
subst 17115 17119 16743 17159 17341
+ 16740 15516
+ 17113 16728
= 17344 17336
= 16728 1
* 16858 1
* 16862 5
= 17348 1
* 16857 1
+ 55 17350
* 16861 5
+ 739 17352
= 17353 1
+ 1 17350
+ 5 17352
= 17356 8
= 17352 1
+ 10894 1026
* 16752 5
+ 17360 3790
= 17361 1
+ 16736 1026
+ 16753 3790
= 17364 16772
= 1562 4061
spec 66 384 2516
spec 17366 1 17367
refl 17363
law 17369
subst 17365 1026 4944 17368 17370
+ 1 3790
= 17361 17372
= 17360 1
* 132 4944
* 384 758
= 17376 1
* 1659 384
* 1141 1
* 5 1026
= 17379 17380
spec 85 132 4175
spec 17381 384 17382
* 1100 384
* 3782 532
= 17385 4061
spec 8323 1 8324
refl 17384
law 17388
subst 17386 1100 1659 17387 17389
= 1 17385
spec 11913 1 11914
spec 10880 384 17392
subst 17391 17384 17375 17393 17389
subst 17377 17384 17378 17390 17394
subst 17377 17378 16736 17383 17395
* 384 3790
= 17397 1026
refl 10895
law 17399
subst 17398 1026 4944 17368 17400
* 16752 1
* 384 1562
= 17402 17403
spec 11913 384 11914
spec 17404 1 17405
subst 17374 10895 17375 17401 17406
subst 17374 17375 16736 17396 17407
refl 17359
law 17409
subst 17373 10894 16736 17408 17410
subst 17362 17363 16865 17371 17411
* 16861 1
+ 17402 1562
= 17413 17414
* 17019 1
* 16791 1
+ 17417 59
= 17416 17418
all 17419
spec 80 10858 2516
spec 17420 384 17421
spec 17415 1 17422
subst 17358 17359 16865 17412 17423
refl 17355
law 17425
subst 17357 17350 16865 17424 17426
+ 1 17352
= 17353 17428
refl 17351
law 17430
subst 17429 55 1 3635 17431
subst 17354 17355 16866 17427 17432
* 16862 1
+ 55 17413
= 17434 17435
spec 4685 16857 4686
spec 17436 1 17437
subst 17349 17351 16866 17433 17438
= 16728 64
subst 17440 14936 16858 17094 16731
subst 17346 17347 16866 17439 17441
refl 17343
law 17443
subst 17345 15516 16866 17442 17444
+ 1 16728
= 16734 17446
= 16725 1
= 16725 4693
= 16724 1
= 16724 70
refl 16718
law 17452
subst 17451 14936 16858 17094 17453
subst 17450 16892 16747 16936 17454
refl 16719
law 17456
subst 17449 16718 16747 17455 17457
subst 17448 16775 16740 16813 17458
+ 16719 15516
refl 17460
law 17461
subst 17447 16719 16740 17459 17462
subst 16735 17343 17110 17445 17463
subst 16735 17110 16743 17342 17464
subst 16735 16743 16712 17109 17465
subst 16727 15516 17 16733 17466
subst 16717 16719 532 16723 17467
mp 16713 16714 17468
intro 17469
mp 16710 2516 17470
intro 17471
gen 17472
mp 16704 2516 17473
intro 17474
dne 17475
mp 16701 2516 17476
intro 17477
gen 17478
mp 485 16696 17479
intro 17480
dne 17481
mp 499 16690 17482
intro 17483
intro 17484
intro 17485
gen 17486
gen 17487
gen 17488
gen 17489
gen 17490
mp 509 16683 17491
intro 17492
+ 1917 17
* 686 17494
+ 117 17495
= 17496 1
* 1 7746
* 117 117
* 17 17499
* 1 17500
+ 17 7746
+ 5 17502
+ 17501 17503
+ 17498 17504
+ 9388 17505
+ 64 17506
* 5 17494
+ 17508 117
* 17509 581
+ 17510 17
= 1 17511
= 17511 1
+ 17501 17502
+ 17498 17514
+ 9388 17515
+ 64 17516
+ 17517 5
* 5 4511
* 132 132
* 117 17520
* 5 17521
+ 117 8632
+ 17522 17523
+ 10855 17524
+ 17519 17525
+ 4150 17526
+ 17527 17
= 17528 1
+ 17516 5
+ 64 17530
+ 17526 17
+ 4150 17532
+ 4150 1
= 17533 17534
= 17532 1
+ 17515 5
+ 9388 17537
+ 17525 17
+ 17519 17539
+ 17519 1
= 17540 17541
= 17539 1
+ 17514 5
+ 17498 17544
+ 17524 17
+ 10855 17546
+ 10855 1
= 17547 17548
= 17546 1
+ 17502 5
+ 17501 17551
+ 17523 17
+ 17522 17553
+ 17522 1
= 17554 17555
= 17553 1
+ 5 7746
+ 17 17558
+ 117 25
+ 17 118
= 17560 17561
spec 11672 5 11673
spec 17562 7746 17563
+ 7746 5
+ 17 17565
+ 8632 17
+ 117 17567
= 17568 118
+ 8632 1
+ 1 8632
= 17570 17571
spec 15 7746 2516
spec 17572 5 17573
refl 17566
law 17575
subst 17569 17565 17558 17574 17576
+ 17523 1
+ 117 17570
= 17578 17579
spec 11689 7746 11690
spec 17580 5 17581
subst 17557 17566 17559 17577 17582
subst 17557 17559 17503 17564 17583
refl 17552
law 17585
subst 17556 17551 17503 17584 17586
+ 17524 1
+ 17522 17578
= 17588 17589
* 384 384
* 132 17591
* 17 17592
+ 17593 5
+ 17594 1
+ 17593 8
= 17595 17596
all 17597
spec 23 17501 2516
spec 17598 17502 17599
spec 17590 5 17600
subst 17550 17552 17504 17587 17601
refl 17545
law 17603
subst 17549 17544 17504 17602 17604
+ 17525 1
+ 10855 17588
= 17606 17607
* 17 10858
+ 17609 5
+ 17610 1
+ 17609 8
= 17611 17612
all 17613
spec 23 17498 2516
spec 17614 17514 17615
spec 17608 5 17616
subst 17543 17545 17505 17605 17617
refl 17538
law 17619
subst 17542 17537 17505 17618 17620
+ 17526 1
+ 17519 17606
= 17622 17623
* 17 1228
+ 17625 5
+ 17626 1
+ 17625 8
= 17627 17628
all 17629
spec 23 9388 2516
spec 17630 17515 17631
spec 17624 5 17632
subst 17536 17538 17506 17621 17633
refl 17531
law 17635
subst 17535 17530 17506 17634 17636
+ 17527 1
+ 4150 17622
= 17638 17639
+ 17565 1
+ 7746 8
= 17641 17642
all 17643
spec 23 64 2516
spec 17644 17516 17645
spec 17640 5 17646
subst 17529 17531 17507 17637 17647
= 17511 42
= 17510 1
+ 17498 17
+ 64 17651
* 17652 4657
+ 10855 117
+ 4150 17654
* 17655 4659
= 17656 1
+ 64 9388
+ 17658 17515
+ 4150 17519
+ 17660 1
+ 4150 17541
= 17661 17662
spec 17644 9388 17645
spec 17663 17515 17664
* 64 4657
* 17651 4657
+ 17666 17667
* 4150 4659
* 17654 4659
+ 17669 17670
= 17671 1
+ 17658 17667
+ 17660 17670
= 17674 17661
= 17670 1
+ 17498 17501
+ 17677 17502
+ 10855 17522
+ 17679 1
+ 10855 17555
= 17680 17681
spec 17614 17501 17615
spec 17682 17502 17683
* 17498 4657
* 17 4657
+ 17685 17686
* 10855 4659
* 117 4659
+ 17688 17689
= 17690 1
+ 17677 17686
+ 17679 17689
= 17693 17680
= 17689 1
+ 16904 7746
+ 7059 8632
= 17697 17571
spec 53 17 2516
refl 17696
law 17700
subst 17698 16904 17 17699 17701
* 117 236
+ 7059 258
= 17703 17704
* 132 8
+ 3743 1100
= 17706 17707
all 17708
spec 74 17 2516
spec 17709 51 17710
spec 17705 117 17711
subst 17695 17696 17502 17702 17712
refl 17692
law 17714
subst 17694 17686 17502 17713 17715
+ 1 17689
= 17690 17717
= 17688 1
* 17498 51
* 17498 117
+ 17720 17721
* 10855 51
* 10855 132
+ 17723 17724
= 17725 1
+ 17498 17721
+ 10855 17724
= 17728 17548
= 17724 1
* 7746 117
* 1 17731
* 8632 132
* 5 17733
= 17734 59
* 8632 1
* 117 1100
= 17736 17737
all 11561
spec 86 17 2516
spec 17739 117 17740
spec 17738 117 17741
refl 17732
law 17743
subst 17735 17731 17500 17742 17744
* 10855 1
* 5 17736
= 17746 17747
spec 85 7746 4175
spec 17748 117 17749
subst 17730 17732 17501 17745 17750
refl 17727
law 17752
subst 17729 17721 17501 17751 17753
+ 1 17724
= 17725 17755
spec 53 17498 2516
refl 17722
law 17758
subst 17756 17720 17498 17757 17759
subst 17726 17727 17677 17754 17760
* 10855 236
+ 17723 17746
= 17762 17763
* 17609 8
* 17609 5
* 17609 1
+ 17766 17767
= 17765 17768
all 17769
spec 74 17498 2516
spec 17770 51 17771
spec 17764 117 17772
subst 17719 17722 17677 17761 17773
refl 17687
law 17775
subst 17718 17685 17677 17774 17776
subst 17691 17692 17678 17716 17777
* 17654 1
+ 17746 258
= 17779 17780
* 17610 1
+ 17767 59
= 17782 17783
all 17784
spec 80 17498 2516
spec 17785 17 17786
spec 17781 4657 17787
subst 17676 17687 17678 17778 17788
subst 17676 17678 17515 17684 17789
refl 17673
law 17791
subst 17675 17667 17515 17790 17792
+ 1 17670
= 17671 17794
= 17669 1
* 64 51
+ 17797 9240
* 4150 51
+ 17799 9380
= 17800 1
+ 64 9240
+ 4150 9380
= 17803 17534
refl 17802
law 17805
subst 17804 9240 9388 9395 17806
+ 1 9380
= 17800 17808
spec 53 64 2516
refl 17798
law 17811
subst 17809 17797 64 17810 17812
subst 17801 17802 17658 17807 17813
* 4150 236
+ 17799 9391
= 17815 17816
* 7746 8
* 7746 5
* 7746 1
+ 17819 17820
= 17818 17821
all 17822
spec 74 64 2516
spec 17823 51 17824
spec 17817 117 17825
subst 17796 17798 17658 17814 17826
refl 17668
law 17828
subst 17795 17666 17658 17827 17829
subst 17672 17673 17659 17793 17830
* 17655 1
+ 9391 17779
= 17832 17833
* 17565 1
+ 17820 59
= 17835 17836
all 17837
spec 80 64 2516
spec 17838 17651 17839
spec 17834 4657 17840
subst 17657 17668 17659 17831 17841
subst 17657 17659 17517 17665 17842
* 17652 303
* 17655 581
= 17845 17832
refl 17844
law 17847
subst 17846 303 4657 4716 17848
* 1 581
= 17510 17850
= 17509 1
+ 64 17498
+ 17853 17
+ 4150 10855
+ 17855 1
+ 4150 17548
= 17856 17857
spec 17644 17498 17645
spec 17858 17 17859
= 17509 1865
= 17508 1
* 1 17558
* 5 25
+ 4150 59
= 17864 17865
spec 73 5 16954
spec 17866 7746 17867
= 17508 59
= 17494 1
= 17494 42
spec 4518 17 4519
refl 465
law 17873
subst 17871 368 7746 17872 17874
subst 17870 17565 17558 17574 17875
refl 468
law 17877
subst 17869 465 17558 17876 17878
subst 17862 17863 17853 17868 17879
refl 469
law 17881
subst 17861 468 17853 17880 17882
subst 17852 17854 17652 17860 17883
refl 470
law 17885
subst 17851 469 17652 17884 17886
subst 17650 17844 17653 17849 17887
subst 17650 17653 17517 17843 17888
refl 471
law 17890
subst 17649 470 17517 17889 17891
subst 17513 17518 17507 17648 17892
subst 17512 471 17507 17893 17891
+ 17501 17558
+ 17498 17895
+ 9388 17896
+ 64 17897
+ 17 17898
+ 17 8632
+ 17522 17900
+ 10855 17901
+ 17519 17902
+ 4150 17903
+ 117 17904
= 17905 1
+ 17 17897
+ 64 17907
+ 117 17903
+ 4150 17909
= 17910 17534
= 17909 1
+ 17 17896
+ 9388 17913
+ 117 17902
+ 17519 17915
= 17916 17541
= 17915 1
+ 17 17895
+ 17498 17919
+ 117 17901
+ 10855 17921
= 17922 17548
= 17921 1
+ 17501 17559
+ 117 17900
+ 17522 17926
= 17927 17555
refl 17925
law 17929
subst 17928 17559 17503 17564 17930
+ 117 17555
+ 17522 118
= 17932 17933
spec 11672 17501 11673
spec 17934 17558 17935
subst 17924 17925 17504 17931 17936
refl 17920
law 17938
subst 17923 17919 17504 17937 17939
+ 117 17548
+ 10855 118
= 17941 17942
spec 11672 17498 11673
spec 17943 17895 17944
subst 17918 17920 17505 17940 17945
refl 17914
law 17947
subst 17917 17913 17505 17946 17948
+ 117 17541
+ 17519 118
= 17950 17951
spec 11672 9388 11673
spec 17952 17896 17953
subst 17912 17914 17506 17949 17954
refl 17908
law 17956
subst 17911 17907 17506 17955 17957
+ 117 17534
+ 4150 118
= 17959 17960
spec 11672 64 11673
spec 17961 17897 17962
subst 17906 17908 17507 17958 17963
= 17496 118
= 17495 1
+ 1 911
+ 51 17967
* 17968 17558
+ 5 7735
+ 51 17970
* 17971 17900
= 17972 1
+ 9388 17677
+ 64 17974
+ 17558 17975
+ 17519 17679
+ 4150 17977
+ 17900 17978
= 17979 1
+ 17501 7746
+ 17498 17981
+ 9388 17982
+ 64 17983
+ 5 17984
+ 17522 8632
+ 10855 17986
+ 17519 17987
+ 4150 17988
+ 17 17989
= 17990 1
+ 5 17983
+ 64 17992
+ 17 17988
+ 4150 17994
= 17995 17534
= 17994 1
+ 5 17982
+ 9388 17998
+ 17 17987
+ 17519 18000
= 18001 17541
= 18000 1
+ 5 17981
+ 17498 18004
+ 17 17986
+ 10855 18006
= 18007 17548
+ 17 17555
+ 17522 25
= 18009 18010
spec 17141 17501 17142
spec 18011 7746 18012
refl 18005
law 18014
subst 18008 18004 17895 18013 18015
+ 17 17548
+ 10855 25
= 18017 18018
spec 17141 17498 17142
spec 18019 17981 18020
subst 18003 18005 17896 18016 18021
refl 17999
law 18023
subst 18002 17998 17896 18022 18024
+ 17 17541
+ 17519 25
= 18026 18027
spec 17141 9388 17142
spec 18028 17982 18029
subst 17997 17999 17897 18025 18030
refl 17993
law 18032
subst 17996 17992 17897 18031 18033
+ 17 17534
+ 4150 25
= 18035 18036
spec 17141 64 17142
spec 18037 17983 18038
subst 17991 17993 17898 18034 18039
+ 7746 17975
+ 5 18041
+ 8632 17978
+ 17 18043
= 18044 25
= 18043 1
+ 7746 17974
+ 64 18047
+ 8632 17977
+ 4150 18049
= 18050 17534
= 18049 1
+ 7746 17677
+ 9388 18053
+ 8632 17679
+ 17519 18055
= 18056 17541
= 18055 1
+ 7746 17501
+ 17498 18059
+ 8632 17522
+ 10855 18061
= 18062 17548
spec 17572 17501 17573
refl 18060
law 18065
subst 18063 18059 17981 18064 18066
+ 8632 17548
+ 10855 17570
= 18068 18069
+ 10858 8
+ 10858 1
+ 5 18072
= 18071 18073
all 18074
spec 34 7746 2516
spec 18075 17498 18076
spec 18070 17501 18077
subst 18058 18060 17982 18067 18078
refl 18054
law 18080
subst 18057 18053 17982 18079 18081
+ 8632 17541
+ 17519 17570
= 18083 18084
spec 18075 9388 18076
spec 18085 17677 18086
subst 18052 18054 17983 18082 18087
refl 18048
law 18089
subst 18051 18047 17983 18088 18090
+ 8632 17534
+ 4150 17570
= 18092 18093
spec 18075 64 18076
spec 18094 17974 18095
subst 18046 18048 17984 18091 18096
refl 18042
law 18098
subst 18045 18041 17984 18097 18099
+ 17900 1
+ 17 17570
= 18101 18102
spec 16809 7746 16810
spec 18103 17975 18104
subst 17980 18042 17985 18100 18105
subst 17980 17985 17898 18040 18106
* 51 17558
* 17967 17558
+ 18108 18109
* 51 17900
* 17970 17900
+ 18111 18112
= 18113 1
+ 17558 18109
+ 17900 18112
= 18116 18101
= 18112 1
+ 9388 17501
+ 17853 18119
+ 17519 17522
+ 17855 18121
= 18122 1
+ 17498 18119
+ 64 18124
+ 10855 18121
+ 4150 18126
= 18127 17534
+ 10855 17541
+ 17519 17548
= 18129 18130
+ 17609 1
+ 5 18132
= 17612 18133
all 18134
spec 34 17498 2516
spec 18135 9388 18136
spec 18131 17501 18137
refl 18125
law 18139
subst 18128 18124 17974 18138 18140
spec 17858 18119 17859
subst 18123 18125 17975 18141 18142
* 911 17558
+ 17863 18144
* 5 17900
* 7735 17900
+ 18146 18147
= 18148 1
+ 17853 18144
+ 17855 18147
= 18151 17856
= 18147 1
* 911 5
* 911 7746
+ 18154 18155
* 7735 17
* 7735 8632
+ 18157 18158
= 18159 1
+ 9388 18155
+ 17519 18158
= 18162 17541
= 18158 1
* 117 7746
* 1 18165
* 132 8632
* 5 18167
= 18168 59
= 18167 1
* 368 117
* 1917 132
= 18172 1659
refl 18171
law 18174
subst 18173 368 7746 17872 18175
= 1 18172
* 1917 1
* 132 258
= 18178 18179
spec 10881 17 10882
spec 18180 117 18181
subst 18177 18171 18165 18182 18175
subst 18170 18171 17731 18176 18183
subst 18170 17731 17500 17742 18184
refl 18166
law 18186
subst 18169 18165 17500 18185 18187
spec 11550 7746 11551
subst 18164 18166 17501 18188 18189
refl 18161
law 18191
subst 18163 18155 17501 18190 18192
+ 1 18158
= 18159 18194
= 18157 1
* 1 153
* 5 151
= 18198 59
refl 18197
law 18200
subst 18199 153 4506 4520 18201
spec 11550 5 11551
subst 18196 18197 9388 18202 18203
refl 18156
law 18205
subst 18195 18154 9388 18204 18206
subst 18160 18161 18119 18193 18207
* 7735 25
+ 18157 11548
= 18209 18210
* 7736 8
* 7736 5
* 7736 1
+ 18213 18214
= 18212 18215
all 18216
spec 74 911 2516
spec 18217 5 18218
spec 18211 7746 18219
subst 18153 18156 18119 18208 18220
refl 18150
law 18222
subst 18152 18144 18119 18221 18223
+ 1 18147
= 18148 18225
refl 18145
law 18227
subst 18226 17863 17853 17868 18228
subst 18149 18150 18120 18224 18229
* 17970 1
+ 59 11548
= 18231 18232
spec 79 911 16980
spec 18233 17558 18234
subst 18118 18145 18120 18230 18235
subst 18118 18120 17975 18143 18236
refl 18115
law 18238
subst 18117 18109 17975 18237 18239
+ 1 18112
= 18113 18241
= 18111 1
* 51 7746
+ 739 18244
* 51 8632
+ 3688 18246
= 18247 1
+ 5 18244
+ 17 18246
= 18250 25
spec 56 7746 2516
refl 18249
law 18253
subst 18251 18244 7746 18252 18254
+ 1 18246
= 18247 18256
refl 18245
law 18258
subst 18257 739 5 4673 18259
subst 18248 18249 17558 18255 18260
* 51 25
+ 3688 55
= 18262 18263
* 51 8
+ 739 55
= 18265 18266
all 18267
spec 74 51 2516
spec 18268 5 18269
spec 18264 7746 18270
subst 18243 18245 17558 18261 18271
refl 18110
law 18273
subst 18242 18108 17558 18272 18274
subst 18114 18115 17976 18240 18275
* 17971 1
+ 55 18231
= 18277 18278
spec 4685 17967 4686
spec 18279 17558 18280
subst 17973 18110 17976 18276 18281
subst 17973 17976 17898 18107 18282
* 17968 465
* 17971 17494
= 18285 18277
refl 18284
law 18287
subst 18286 465 17558 17876 18288
* 1 17494
= 17495 18290
= 686 1
+ 17967 51
+ 17970 51
= 18294 1
+ 51 911
+ 1 18296
+ 5 236
+ 51 8
= 18298 18299
spec 34 1 2516
spec 33 51 18301
spec 18300 911 18302
+ 911 51
+ 1 18304
+ 7735 51
+ 5 18306
= 18307 8
+ 7735 1
+ 1 7735
= 18309 18310
spec 15 911 2516
spec 18311 51 18312
refl 18305
law 18314
subst 18308 18304 18296 18313 18315
+ 17970 1
+ 5 18309
= 18317 18318
spec 22 911 16851
spec 18319 51 18320
subst 18295 18305 18297 18316 18321
subst 18295 18297 17968 18303 18322
s 17967
= 1 18294
+ 17967 0
s 18326
+ 17970 0
s 18328
= 18329 198
add0 17967
law 18331
refl 18327
law 18333
subst 18330 18326 17967 18332 18334
addS 17967 0
law 18336
subst 18295 18327 18324 18335 18337
refl 18293
law 18339
subst 18325 18293 18324 18338 18340
= 686 198
= 588 1
* 4657 1
* 4659 5
= 18345 1
+ 55 258
+ 739 3743
= 18348 1
+ 1 258
+ 5 3743
= 18351 8
refl 18350
law 18353
subst 18352 258 911 11554 18354
+ 1 3743
= 18348 18356
refl 18347
law 18358
subst 18357 55 1 3635 18359
subst 18349 18350 17967 18355 18360
spec 4680 1 4687
subst 18346 18347 17967 18361 18362
= 588 64
refl 308
law 18365
subst 18364 303 4657 4716 18366
subst 18343 18344 17967 18363 18367
refl 464
law 18369
subst 18342 308 17967 18368 18370
subst 18292 18324 18293 18341 18371
subst 18292 18293 17968 18323 18372
refl 466
law 18374
subst 18291 464 17968 18373 18375
subst 17966 18284 17969 18289 18376
subst 17966 17969 17898 18283 18377
refl 467
law 18379
subst 17965 466 17898 18378 18380
subst 17497 17899 17507 17964 18381
subst 17497 17507 471 17894 18382
gen 18383
gen 18384
gen 18385
gen 18386
mp 476 17493 18387
intro 18388
imp 443 16272
all 18390
imp 18391 89
all 18392
imp 18393 89
imp 209 18394
all 18395
spec 18395 1 2516
mp 97 18397 3842
intro 18398
imp 307 16272
all 18400
imp 18401 89
all 18402
imp 18403 89
imp 399 18404
imp 18395 18405
all 18406
imp 3537 454
all 18408
imp 18409 89
all 18410
imp 18411 89
imp 102 18412
ind 18395
* 6 117
s 18415
* 18416 1
* 323 0
s 18418
= 18417 18419
imp 18420 89
all 18421
imp 18422 89
imp 3537 18423
all 18424
spec 18410 0 2516
mp 18425 18426 3564
intro 18427
intro 18428
mp 18413 18414 18429
spec 15475 5 15476
mp 107 18431 15478
mp 399 18432 2516
mp 209 2516 18433
= 7 581
imp 18435 89
all 18436
imp 18437 89
* 14963 17
s 18439
= 16282 18440
imp 18441 89
all 18442
imp 18443 89
imp 18438 18444
all 18445
imp 18446 89
all 18447
imp 18448 89
* 404 5
= 18450 16478
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
all 18455
= 118 117
imp 18457 89
all 18458
imp 18459 89
* 534 5
= 18461 16489
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 4402 18468
imp 16417 18469
imp 14961 18470
imp 8357 18471
imp 14564 9741
imp 249 18473
all 18474
* 705 5
s 16514
= 18476 18477
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
imp 399 18484
imp 15084 18485
imp 18475 18486
imp 9158 18487
all 18488
imp 383 9758
imp 249 18490
all 18491
* 1174 5
* 13087 1
s 18494
= 18493 18495
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 399 18502
imp 395 18503
imp 18492 18504
imp 6619 18505
all 18506
all 18507
spec 420 117 2516
spec 18508 17 18509
spec 18489 17 18510
spec 18472 5 18511
mp 379 18512 2516
mp 391 18513 2516
spec 97 17 2516
mp 18460 18514 18515
mp 1195 18516 2516
= 7 583
imp 18518 89
all 18519
imp 18520 89
* 16619 17
s 18522
= 16651 18523
imp 18524 89
all 18525
imp 18526 89
imp 18521 18527
all 18528
imp 18529 89
all 18530
imp 18531 89
= 7 809
imp 18533 89
all 18534
imp 18535 89
* 15228 1
* 15259 17
s 18538
= 18537 18539
imp 18540 89
all 18541
imp 18542 89
imp 18536 18543
all 18544
imp 18545 89
all 18546
imp 18547 89
* 132 18523
+ 18549 17
* 16619 18550
s 18551
= 16651 18552
imp 18553 89
all 18554
imp 18555 89
imp 18521 18556
all 18557
* 17 16478
+ 18559 1
spec 18546 18560 2516
* 1174 1
= 18562 5
imp 18563 89
all 18564
imp 18565 89
s 16728
* 16331 18567
* 117 18567
+ 18569 5
* 14963 18570
s 18571
= 1 18552
* 16619 1
s 18574
* 132 18575
+ 18576 1
* 16619 18577
s 18578
* 16621 18575
= 18579 18580
* 15259 1
s 18582
* 5 18583
+ 18584 1
* 15259 18585
s 18586
* 15259 5
s 18588
* 18589 18583
= 18587 18590
all 18591
spec 431 14963 2516
spec 18592 117 18593
spec 18581 5 18594
refl 18572
law 18596
subst 18573 18572 18568 18595 18597
imp 4214 89
* 16621 18523
= 16651 18600
imp 18601 89
all 18602
imp 18603 89
* 15259 384
s 18605
= 18562 18606
imp 18607 89
all 18608
imp 18609 89
* 18606 5
= 18562 18611
imp 18612 89
all 18613
imp 18614 89
imp 18610 18615
= 16571 17
imp 18617 89
all 18618
imp 18619 89
= 16571 69
imp 18621 89
all 18622
imp 18623 89
imp 18620 18624
all 18625
* 198 532
s 18627
spec 269 18628 2516
spec 18626 16331 18629
spec 18616 18567 18630
= 18537 18606
imp 18632 89
all 18633
imp 18634 89
imp 16648 18635
spec 18636 1 2516
spec 214 132 16219
spec 272 1 2516
spec 271 132 18639
mp 18521 18640 2516
mp 9724 18638 18641
mp 18599 18642 2516
mp 3817 18637 18643
mp 16655 18631 18644
mp 18604 2516 18645
intro 18646
* 15259 117
s 18648
* 18606 18649
= 18537 18650
imp 18651 89
all 18652
imp 18653 89
subst 2034 1 132 2516 3064
* 809 710
s 18656
* 18657 1
= 18658 5
imp 18659 89
all 18660
imp 18661 89
* 18567 16331
= 1 18600
* 16621 1
* 1 16621
= 18665 18666
spec 66 16331 2516
spec 18667 18567 18668
refl 18568
law 18670
subst 18664 18568 18663 18669 18671
* 13057 1
= 18673 18523
imp 18674 89
all 18675
imp 18676 89
= 18658 18649
imp 18678 89
all 18679
imp 18680 89
* 18649 5
= 18658 18682
imp 18683 89
all 18684
imp 18685 89
imp 18681 18686
* 1411 1043
s 18688
* 18689 1
= 18690 17
imp 18691 89
all 18692
imp 18693 89
= 18690 69
imp 18695 89
all 18696
imp 18697 89
imp 18694 18698
all 18699
spec 269 13028 2516
spec 18700 18567 18701
spec 18687 16331 18702
* 13028 17
= 18704 18567
spec 18675 17 2516
mp 18705 18706 2516
intro 18707
mp 18677 18703 18708
subst 18662 18663 18568 18672 18709
subst 18654 132 1 18655 18710
mp 18604 2516 18711
intro 18712
mp 18599 18647 18713
intro 18714
dne 18715
subst 18566 18568 18572 18598 18716
intro 18717
gen 18718
mp 18558 18561 18719
intro 18720
mp 18548 2516 18721
intro 18722
gen 18723
mp 18453 2516 18724
intro 18725
dne 18726
mp 18532 2516 18727
intro 18728
gen 18729
mp 18456 18517 18730
intro 18731
dne 18732
mp 18449 2516 18733
intro 18734
gen 18735
mp 18393 18434 18736
intro 18737
dne 18738
intro 18739
intro 18740
gen 18741
mp 18407 18430 18742
mp 18396 18399 18743
intro 18744
intro 18745
gen 18746
gen 18747
mp 463 18389 18748
intro 18749
* 17 4472
+ 18751 5
* 117 18752
s 18753
= 18754 1
* 17 17
* 5 18756
* 1 18757
+ 1013 4150
+ 18758 18759
+ 51 18760
s 368
* 18762 4472
= 1 18763
= 18763 1
+ 51 4150
+ 51 1013
* 18766 18767
+ 51 7746
* 18769 4507
= 18770 1
+ 18758 4150
+ 18767 18772
* 5 17500
+ 18774 7746
+ 4507 18775
= 18776 1
+ 1013 18772
+ 51 18778
+ 4506 18775
+ 51 18780
= 18781 236
+ 18774 1
+ 4506 18783
+ 4506 1
+ 18774 18785
= 18784 18786
+ 4511 8
+ 5 4512
= 18788 18789
all 18790
spec 34 1013 2516
spec 18791 18758 18792
spec 18787 4150 18793
refl 18779
law 18795
subst 18782 18778 18760 18794 18796
+ 4507 1
+ 51 18785
= 18798 18799
+ 4681 1
= 18801 18299
all 18802
spec 23 51 2516
spec 18803 1013 18804
spec 18800 18772 18805
subst 18777 18779 18761 18797 18806
* 51 18767
* 4150 18767
+ 18808 18809
* 51 4507
* 7746 4507
+ 18811 18812
= 18813 1
+ 18767 18809
+ 4507 18812
= 18816 18798
= 18812 1
+ 4150 18758
+ 7746 1
+ 1 7746
= 18820 18821
spec 15 4150 2516
spec 18822 18758 18823
* 4150 1013
+ 17799 18825
* 7746 51
* 7746 4506
+ 18827 18828
= 18829 1
+ 4150 18825
+ 7746 18828
= 18832 18820
= 18828 1
* 1 18756
* 5 18835
* 5 17499
* 17 18837
= 18838 1
* 64 18756
spec 9393 18756 9394
* 59 18756
* 69 17499
* 1 17499
= 18843 18844
refl 18842
law 18846
subst 18845 59 64 9401 18847
= 1 18843
spec 84 18756 9411
subst 18849 18842 18836 18850 18847
subst 18839 18842 18840 18848 18851
subst 18839 18840 18758 18841 18852
* 17 1013
* 5 18854
* 117 4506
* 17 18856
= 18857 70
= 18856 1
* 1013 17
* 4506 1
* 5 258
= 18861 18862
spec 85 17 4175
spec 18863 17 18864
* 70 17
* 153 117
= 18867 911
spec 7740 1 7741
refl 18866
law 18870
subst 18868 70 1013 18869 18871
= 1 18867
spec 17739 1 17740
spec 9408 17 18874
subst 18873 18866 18854 18875 18871
subst 18859 18866 18860 18872 18876
subst 18859 18860 18835 18865 18877
refl 18855
law 18879
subst 18858 18854 18835 18878 18880
* 17 258
= 17820 18882
spec 9409 17 9410
spec 18883 1013 18884
subst 18834 18855 18836 18881 18885
subst 18834 18836 18758 18853 18886
refl 18831
law 18888
subst 18833 18825 18758 18887 18889
+ 1 18828
= 18829 18891
spec 53 4150 2516
refl 18826
law 18894
subst 18892 17799 4150 18893 18895
subst 18830 18831 18819 18890 18896
* 7746 236
+ 18827 17820
= 18898 18899
* 8632 8
+ 10857 17736
= 18901 18902
all 18903
spec 74 4150 2516
spec 18904 51 18905
spec 18900 1013 18906
subst 18818 18826 18819 18897 18907
subst 18818 18819 18772 18824 18908
refl 18815
law 18910
subst 18817 18809 18772 18909 18911
+ 1 18812
= 18813 18913
= 18811 1
* 51 1013
+ 7043 18916
* 51 4506
+ 7043 18918
= 18919 1
+ 51 18916
+ 51 18918
= 18922 236
spec 56 1013 2516
refl 18921
law 18925
subst 18923 18916 1013 18924 18926
+ 1 18918
= 18919 18928
refl 18917
law 18930
subst 18929 7043 51 7044 18931
subst 18920 18921 18767 18927 18932
* 51 236
+ 7043 55
= 18934 18935
spec 18268 51 18269
spec 18936 1013 18937
subst 18915 18917 18767 18933 18938
refl 18810
law 18940
subst 18914 18808 18767 18939 18941
subst 18814 18815 18773 18912 18942
* 18769 1
+ 55 17820
= 18944 18945
spec 4685 4150 4686
spec 18946 18767 18947
subst 18771 18810 18773 18943 18948
subst 18771 18773 18761 18807 18949
* 18766 422
* 18769 4472
= 18952 18944
= 4472 1
+ 1013 51
+ 1 4506
= 18785 18956
spec 15 1013 2516
spec 18957 51 18958
s 1013
= 1 4510
= 4510 1
+ 1013 0
s 18963
= 4531 198
add0 1013
law 18966
refl 18964
law 18968
subst 18965 18963 1013 18967 18969
addS 1013 0
law 18971
subst 18962 18964 18960 18970 18972
refl 18955
law 18974
subst 18961 18955 18960 18973 18975
= 4472 198
refl 422
law 18978
subst 18977 70 1013 18869 18979
subst 18954 18960 18955 18976 18980
subst 18954 18955 18767 18959 18981
refl 18951
law 18983
subst 18953 422 18767 18982 18984
* 1 4472
= 18763 18986
= 18762 1
+ 4150 51
spec 18822 51 18823
s 4150
+ 7746 51
= 1 18992
= 18992 1
+ 4150 0
s 18995
+ 7746 0
s 18997
= 18998 198
add0 4150
law 19000
refl 18996
law 19002
subst 18999 18995 4150 19001 19003
addS 4150 0
law 19005
subst 18994 18996 18991 19004 19006
refl 18989
law 19008
subst 18993 18989 18991 19007 19009
= 18762 198
refl 427
law 19012
subst 19011 69 4150 7742 19013
subst 18988 18991 18989 19010 19014
subst 18988 18989 18766 18990 19015
refl 428
law 19017
subst 18987 427 18766 19016 19018
subst 18765 18951 18768 18985 19019
subst 18765 18768 18761 18950 19020
subst 18764 428 18761 19021 19018
+ 18760 51
+ 4506 7746
+ 18774 19024
+ 19025 51
= 19026 1
+ 51 18759
+ 18758 19028
+ 18774 236
+ 51 18783
= 19030 19031
* 17 17521
+ 19033 8
+ 19033 1
+ 5 19035
= 19034 19036
all 19037
spec 34 18758 2516
spec 19038 51 19039
spec 19032 18759 19040
+ 18759 51
+ 18758 19042
+ 19024 51
+ 18774 19044
= 19045 18783
= 19044 1
+ 1013 18766
+ 4506 236
= 19049 18799
spec 18791 51 18792
spec 19050 4150 19051
+ 1013 18989
+ 4506 18992
= 19054 18785
refl 19053
law 19056
subst 19055 18989 18766 18990 19057
+ 19024 1
+ 4506 18820
= 19059 19060
+ 4511 5
+ 19062 1
= 19063 18788
all 19064
spec 23 1013 2516
spec 19065 4150 19066
spec 19061 51 19067
subst 19047 19053 19048 19058 19068
subst 19047 19048 19028 19052 19069
refl 19043
law 19071
subst 19046 19042 19028 19070 19072
+ 19025 1
+ 18774 19059
= 19074 19075
+ 19033 5
+ 19077 1
= 19078 19034
all 19079
spec 23 18758 2516
spec 19080 18759 19081
spec 19076 51 19082
subst 19027 19043 19029 19073 19083
subst 19027 19029 18761 19041 19084
s 18760
= 1 19026
+ 18760 0
s 19088
+ 19025 0
s 19090
= 19091 198
add0 18760
law 19093
refl 19089
law 19095
subst 19092 19088 18760 19094 19096
addS 18760 0
law 19098
subst 19027 19089 19086 19097 19099
refl 19023
law 19101
subst 19087 19023 19086 19100 19102
= 18754 198
= 18753 1
* 1 4150
+ 19106 5
+ 1 19107
* 17 19108
* 5 7746
+ 19110 17
+ 5 19111
* 117 19112
= 19113 1
* 17 19107
+ 70 19115
* 117 19111
+ 153 19117
= 19118 1
+ 1013 19115
+ 4506 19117
= 19121 18785
= 19117 1
* 17 19106
+ 19124 69
* 117 19110
+ 19126 368
= 19127 1
+ 18758 69
+ 18774 368
= 19130 18783
refl 19129
law 19132
subst 19131 69 4150 7742 19133
+ 1 368
= 19127 19135
= 19126 1
* 17 4150
* 1 19138
* 5 18165
= 19140 59
= 18165 1
* 4150 17
spec 18883 17 18884
* 69 17
= 18171 911
refl 19145
law 19147
subst 19146 69 4150 7742 19148
= 1 18171
* 117 70
= 1373 19151
spec 17739 5 17740
spec 19152 17 19153
subst 19150 19145 19138 19154 19148
subst 19142 19145 19143 19149 19155
subst 19142 19143 18757 19144 19156
refl 19139
law 19158
subst 19141 19138 18757 19157 19159
* 1013 4150
spec 18863 4150 18864
* 70 4150
* 153 7746
= 19164 17498
refl 19163
law 19166
subst 19165 70 1013 18869 19167
= 1 19164
spec 9408 4150 18874
subst 19169 19163 19124 19170 19167
subst 19137 19163 19161 19168 19171
subst 19137 19161 19139 19162 19172
subst 19137 19139 18758 19160 19173
refl 19125
law 19175
subst 19136 19124 18758 19174 19176
subst 19128 19129 18772 19134 19177
+ 19110 1
* 117 19179
+ 19126 258
= 19180 19181
spec 17709 19106 17710
spec 19182 5 19183
subst 19123 19125 18772 19178 19184
refl 19120
law 19186
subst 19122 19115 18772 19185 19187
+ 1 19117
= 19118 19189
refl 19116
law 19191
subst 19190 70 1013 18869 19192
subst 19119 19120 18778 19188 19193
spec 17709 1 17710
spec 16917 19107 19195
subst 19114 19116 18778 19194 19196
subst 19114 18778 18760 18794 19197
= 18753 258
= 18752 1
+ 19107 1
+ 19111 5
= 19202 1
+ 19106 13
+ 19110 8
+ 5 19179
= 19205 19206
* 17 8632
+ 19208 8
+ 19208 1
+ 5 19210
= 19209 19211
all 19212
spec 34 19106 2516
spec 19213 1 19214
spec 19207 5 19215
+ 19106 8
+ 19110 18
= 19218 19179
refl 19217
law 19220
subst 19219 8 13 17099 19221
+ 19111 1
+ 19110 25
= 19223 19224
+ 19208 5
+ 19226 1
= 19227 19209
all 19228
spec 23 19106 2516
spec 19229 5 19230
spec 19225 1 19231
subst 19203 19217 19204 19222 19232
subst 19203 19204 19108 19216 19233
= 18752 13
= 18751 1
* 5 18767
* 17 4507
= 19238 1
+ 5 19106
spec 16245 19106 16246
* 5 1013
+ 2126 19242
* 17 4506
+ 16904 19244
= 19245 1
+ 5 19242
+ 17 19244
= 19248 25
= 19244 1
* 64 17
spec 9393 17 9394
* 59 17
* 69 117
= 19254 911
refl 19253
law 19256
subst 19255 59 64 9401 19257
= 1 19254
spec 84 17 9411
subst 19259 19253 19242 19260 19257
subst 19250 19253 19251 19258 19261
subst 19250 19251 19106 19252 19262
refl 19247
law 19264
subst 19249 19242 19106 19263 19265
+ 1 19244
= 19245 19267
refl 19243
law 19269
subst 19268 2126 5 11384 19270
subst 19246 19247 19240 19266 19271
spec 16933 1013 16934
subst 19239 19243 19240 19272 19273
subst 19239 19240 19107 19241 19274
= 18751 70
refl 423
law 19277
subst 19276 422 18767 18982 19278
subst 19236 19237 19107 19275 19279
refl 424
law 19281
subst 19235 423 19107 19280 19282
subst 19200 19201 19108 19234 19283
refl 425
law 19285
subst 19199 424 19108 19284 19286
subst 19105 19109 18760 19198 19287
refl 426
law 19289
subst 19104 425 18760 19288 19290
subst 18755 19086 19023 19103 19291
subst 18755 19023 18761 19085 19292
subst 18755 18761 428 19022 19293
gen 19294
gen 19295
gen 19296
mp 432 18750 19297
intro 19298
* 12385 5
* 13028 1
s 19301
= 19300 19302
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
all 19307
imp 19308 89
= 58 384
imp 19310 89
all 19311
spec 14960 198 2516
spec 240 1 2516
mp 240 19313 19314
= 118 132
imp 19316 89
all 19317
imp 19318 89
imp 655 191
imp 14846 19320
spec 3554 17 3555
spec 19321 117 19322
+ 198 5
= 19324 17
spec 441 5 2516
+ 6 17
= 19327 1
+ 51 13
+ 173 5
= 1 19330
= 19330 1
+ 11611 5
= 19333 1
+ 51 18
= 19335 236
refl 18299
law 19337
subst 19336 8 13 17099 19338
+ 11611 1
+ 51 25
= 19340 19341
spec 18803 5 18804
spec 19342 1 19343
subst 19334 18299 19329 19339 19344
= 19330 13
= 173 1
spec 16245 51 16246
= 1 11638
= 11638 1
= 11644 198
add0 5
law 19352
refl 3719
law 19354
subst 19351 3718 5 19353 19355
addS 5 0
law 19357
subst 19350 3719 6 19356 19358
refl 3713
law 19360
subst 19349 3713 6 19359 19361
subst 19347 3713 4681 19348 19362
refl 7
law 19364
subst 19346 6 4681 19363 19365
subst 19332 18801 19329 19345 19366
subst 19331 7 19329 19367 19365
+ 236 5
spec 18803 1 18804
spec 18802 5 19370
= 19327 42
refl 19324
law 19373
subst 19372 198 236 3739 19374
subst 19328 19369 19329 19371 19375
subst 19328 19329 7 19368 19376
subst 19328 7 17 2516 19377
mp 19325 19326 19378
intro 19379
mp 443 19323 19380
mp 19319 19381 2516
mp 4402 19315 19382
* 15106 5
s 18673
= 19384 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
* 12385 1
* 12384 12384
* 12384 19394
s 19395
= 19393 19396
imp 19397 89
all 19398
= 236 12384
imp 19400 89
all 19401
imp 19402 89
spec 366 400 2516
= 236 588
imp 19405 89
all 19406
imp 19407 89
imp 249 19408
imp 16425 19409
spec 256 173 2516
spec 19410 384 19411
mp 16421 19412 16456
mp 9158 19413 2516
mp 19403 19404 19414
* 583 710
s 19416
* 19417 5
s 18658
= 19418 19419
imp 19420 89
all 19421
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
* 581 15105
* 4432 19427
+ 19428 5
* 15106 19429
= 19430 19385
imp 19431 89
all 19432
imp 19433 89
* 303 12384
* 2145 19435
+ 19436 1
spec 19424 19437 2516
* 12385 19437
* 13028 19436
s 19440
= 19439 19441
spec 19432 19436 2516
= 19430 1
* 12385 19436
+ 19445 19393
* 15106 19428
+ 19447 19384
= 19448 1
+ 19445 19396
* 15105 15105
* 15105 19451
s 19452
+ 19447 19453
= 19454 1
* 533 19436
s 19456
+ 19445 19457
* 12941 19428
s 19459
+ 19447 19460
= 19461 1
+ 12385 533
* 19463 19436
s 19464
+ 15106 12941
* 19466 19428
s 19467
* 1 19428
s 19469
= 19468 19470
= 1 13057
= 13057 1
+ 303 173
* 19474 532
s 19475
+ 581 303
* 19477 539
s 19478
= 19479 1
+ 12384 533
s 19481
= 1 19466
+ 15106 1
+ 15105 1
s 19485
= 19484 19486
spec 11 12384 2516
spec 19487 533 19488
refl 19463
law 19490
subst 19483 19463 19482 19489 19491
= 19479 198
* 19477 1
+ 591 308
= 19494 19495
+ 583 5
* 19497 1
+ 15699 59
= 19498 19499
all 19500
spec 80 303 2516
spec 19501 173 19502
spec 19496 532 19503
refl 19476
law 19505
subst 19493 19475 19481 19504 19506
subst 19480 19482 19463 19492 19507
s 4165
= 13057 19509
+ 303 17
s 19511
= 1 19477
addS 303 17
law 19514
refl 19474
law 19516
subst 19513 19474 19512 19515 19517
= 583 198
+ 581 117
= 1 19520
refl 19511
law 19522
subst 19521 19511 132 2516 19523
refl 581
law 19525
subst 19519 132 19511 19524 19526
subst 17070 19512 19474 19518 19527
refl 13028
law 19529
subst 19510 581 19474 19528 19530
subst 19473 19476 19463 19508 19531
subst 19472 13028 19463 19532 19530
refl 19465
law 19534
subst 19471 19463 13028 19533 19535
+ 19445 19456
s 19537
+ 19447 19459
s 19539
= 19540 198
= 1 19467
* 19466 1
* 15106 1
* 12941 1
+ 19544 19545
= 19543 19546
+ 19417 5
* 19548 1
* 19417 1
+ 19550 59
= 19549 19551
all 19552
spec 80 12385 2516
spec 19553 533 19554
spec 19547 19436 19555
refl 19464
law 19557
subst 19542 19464 19537 19556 19558
refl 19538
law 19560
subst 19541 19537 19464 19559 19561
addS 19445 19456
law 19563
subst 19462 19538 19465 19562 19564
subst 19462 19465 19441 19536 19565
+ 19447 198
= 19454 19567
= 1 19459
= 19459 1
* 173 2145
* 532 19435
* 19571 19572
* 539 19427
* 1 19574
= 19575 19452
* 303 4432
= 1 19577
= 19577 1
* 173 5
* 303 19580
* 303 17
* 581 19582
= 19583 591
refl 19581
law 19585
subst 19584 19580 532 2516 19586
+ 19110 4506
+ 4150 19588
+ 5 19589
= 1 19583
= 19583 1
+ 5 4150
* 4657 19593
* 4659 17502
= 19595 1
+ 19593 19588
+ 17502 1
+ 17 18820
= 19598 19599
spec 16809 4150 16810
spec 19600 19588 19601
* 51 19593
* 117 19593
+ 19603 19604
* 51 17502
* 132 17502
+ 19606 19607
= 19608 1
+ 19593 19604
+ 17502 19607
= 19611 19598
= 19607 1
+ 4506 19110
spec 4514 19110 4515
* 117 4150
+ 153 19616
* 132 7746
+ 151 19618
= 19619 1
+ 4506 19616
+ 4511 19618
= 19622 4512
= 19618 1
* 5 368
* 17 1917
= 19626 70
refl 19625
law 19628
subst 19627 368 7746 17872 19629
* 4506 17
spec 10867 17 10868
* 153 17
* 151 117
= 19634 911
refl 19633
law 19636
subst 19635 153 4506 4520 19637
= 1 19634
spec 10877 17 10883
subst 19639 19633 19616 19640 19637
subst 19624 19633 19631 19638 19641
subst 19624 19631 19625 19632 19642
subst 19624 19625 19110 19630 19643
refl 19621
law 19645
subst 19623 19616 19110 19644 19646
+ 1 19618
= 19619 19648
refl 19617
law 19650
subst 19649 153 4506 4520 19651
subst 19620 19621 19614 19647 19652
* 132 25
+ 151 1100
= 19654 19655
* 384 8
+ 3782 1026
= 19657 19658
all 19659
spec 74 117 2516
spec 19660 5 19661
spec 19656 4150 19662
subst 19613 19617 19614 19653 19663
subst 19613 19614 19588 19615 19664
refl 19610
law 19666
subst 19612 19604 19588 19665 19667
+ 1 19607
= 19608 19669
= 19606 1
* 51 4150
+ 739 19672
+ 3688 18244
= 19674 1
+ 5 19672
+ 17 18244
= 19677 25
spec 56 4150 2516
refl 19676
law 19680
subst 19678 19672 4150 19679 19681
+ 1 18244
= 19674 19683
refl 19673
law 19685
subst 19684 739 5 4673 19686
subst 19675 19676 19593 19682 19687
spec 18264 4150 18270
subst 19671 19673 19593 19688 19689
refl 19605
law 19691
subst 19670 19603 19593 19690 19692
subst 19609 19610 19597 19668 19693
spec 4680 19593 4687
subst 19596 19605 19597 19694 19695
subst 19596 19597 19590 19602 19696
* 4657 19580
* 4659 19582
= 19699 4678
= 19582 1
* 11611 5
* 4657 17
= 19703 1
+ 739 69
+ 3688 368
= 19706 1
+ 5 69
+ 17 368
= 19709 25
refl 19708
law 19711
subst 19710 69 4150 7742 19712
= 19706 19135
refl 19705
law 19715
subst 19714 739 5 4673 19716
subst 19707 19708 19593 19713 19717
= 18344 18347
spec 4685 17 4686
spec 19719 5 19720
subst 19704 19705 19593 19718 19721
= 19582 1013
refl 19580
law 19724
subst 19723 173 11611 11655 19725
subst 19701 19702 19593 19722 19726
refl 19698
law 19728
subst 19700 19580 19593 19727 19729
* 1 19582
= 19583 19731
subst 19732 303 4657 4716 19586
subst 19592 19698 19594 19730 19733
subst 19592 19594 19590 19697 19734
subst 19591 19581 19590 19735 19586
* 11611 4654
+ 17 4511
* 4657 19738
= 19739 1
+ 4150 19110
+ 4654 19741
+ 7746 19208
+ 19738 19743
= 19744 1
+ 4506 19741
+ 5 19746
+ 4511 19743
+ 17 19748
= 19749 25
= 19748 1
+ 4150 19614
+ 4511 19208
+ 7746 19753
= 19754 18820
refl 19752
law 19756
subst 19755 19614 19588 19615 19757
+ 4511 18820
+ 7746 4512
= 19759 19760
+ 1228 8
+ 1228 1
+ 5 19763
= 19762 19764
all 19765
spec 34 4506 2516
spec 19766 4150 19767
spec 19761 19110 19768
subst 19751 19752 19589 19758 19769
refl 19747
law 19771
subst 19750 19746 19589 19770 19772
+ 19738 1
+ 17 4512
= 19774 19775
spec 16809 4506 16810
spec 19776 19741 19777
subst 19745 19747 19590 19773 19778
* 51 4654
* 17 4654
+ 19780 19781
* 51 19738
* 117 19738
+ 19783 19784
= 19785 1
+ 4654 19781
+ 19738 19784
= 19788 19774
= 19784 1
+ 69 19244
* 117 4511
+ 368 19792
= 19793 1
+ 4150 19244
+ 7746 19792
= 19796 18820
= 19792 1
* 4150 117
spec 18883 117 18884
* 368 132
= 19801 1659
refl 19254
law 19803
subst 19802 69 4150 7742 19804
= 1 19801
spec 19152 117 19153
subst 19806 19254 19244 19807 19804
subst 19798 19254 19799 19805 19808
subst 19798 19799 19110 19800 19809
refl 19795
law 19811
subst 19797 19244 19110 19810 19812
+ 1 19792
= 19793 19814
refl 19791
law 19816
subst 19815 69 4150 7742 19817
subst 19794 19795 19741 19813 19818
* 117 25
+ 368 258
= 19820 19821
spec 17709 5 17710
spec 19822 4506 19823
subst 19790 19791 19741 19819 19824
refl 19787
law 19826
subst 19789 19781 19741 19825 19827
+ 1 19784
= 19785 19829
= 19783 1
+ 739 18918
* 51 4511
+ 3688 19833
= 19834 1
+ 5 18918
+ 17 19833
= 19837 25
spec 56 4506 2516
refl 19836
law 19840
subst 19838 18918 4506 19839 19841
+ 1 19833
= 19834 19843
refl 19832
law 19845
subst 19844 739 5 4673 19846
subst 19835 19836 4654 19842 19847
spec 18264 4506 18270
subst 19831 19832 4654 19848 19849
refl 19782
law 19851
subst 19830 19780 4654 19850 19852
subst 19786 19787 19742 19828 19853
spec 19719 4654 19720
subst 19740 19782 19742 19854 19855
subst 19740 19742 19590 19779 19856
* 11611 2145
* 4657 4432
= 19859 18344
refl 19858
law 19861
subst 19860 2145 4654 4720 19862
* 1 4432
= 19577 19864
refl 19571
law 19866
subst 19865 173 11611 11655 19867
subst 19579 19858 19737 19863 19868
subst 19579 19737 19590 19857 19869
subst 19579 19590 19581 19736 19870
subst 19579 19581 12384 19587 19871
subst 19578 19571 12384 19872 19867
* 15105 1
= 19874 19452
= 1 19574
= 19574 1
* 532 303
* 19878 12384
* 539 581
* 19880 15105
* 1 15105
= 19881 19882
spec 4166 303 4167
refl 19879
law 19885
subst 19883 19878 12384 19884 19886
= 1 19881
* 19880 1
* 539 591
= 19889 19890
spec 4194 303 4195
spec 19891 12384 19892
subst 19888 19879 19572 19893 19886
subst 19877 19879 19394 19887 19894
refl 19572
law 19896
subst 19876 19572 19394 19895 19897
refl 19395
law 19899
subst 19875 19394 19572 19898 19900
subst 19576 12384 19571 19873 19901
* 4432 1
* 12941 19903
* 19577 1806
= 19904 19905
* 12987 59
* 588 2936
= 19907 19908
all 19909
* 13853 59
* 884 70
= 19911 19912
all 19913
all 19914
spec 374 173 2516
spec 19915 532 19916
spec 19910 2145 19917
spec 19906 19435 19918
subst 19570 19573 19395 19902 19919
refl 19456
law 19921
subst 19569 19456 19395 19920 19922
refl 19450
law 19924
subst 19568 19395 19456 19923 19925
subst 19455 19458 19441 19566 19926
+ 19447 1
= 19448 19928
refl 19446
law 19930
subst 19929 19393 19396 2516 19931
subst 19449 19450 19441 19927 19932
+ 19428 1
* 15106 19934
+ 19447 19544
= 19935 19936
* 19417 8
+ 19418 19550
= 19938 19939
all 19940
spec 74 12385 2516
spec 19941 19436 19942
spec 19937 1 19943
subst 19444 19446 19441 19933 19944
mp 19442 19443 19945
intro 19946
mp 19434 19438 19947
intro 19948
mp 19426 2516 19949
intro 19950
gen 19951
mp 19399 19415 19952
intro 19953
dne 19954
mp 19392 2516 19955
intro 19956
gen 19957
mp 19312 19383 19958
intro 19959
dne 19960
mp 19309 2516 19961
intro 19962
gen 19963
mp 398 2516 19964
intro 19965
dne 19966
intro 19967
intro 19968
intro 19969
intro 19970
gen 19971
gen 19972
gen 19973
gen 19974
mp 421 19299 19975
intro 19976
* 1917 69
= 19978 1
* 117 83
* 117 69
* 132 19981
= 19982 1
* 117 9392
* 151 153
= 1 19985
spec 10877 70 10883
refl 370
law 19988
subst 19986 370 19984 19987 19989
= 19982 1100
= 19981 1
* 17 153
= 1 19993
= 19993 1
= 19993 70
refl 9392
law 19997
subst 19996 70 1013 18869 19998
subst 19995 19242 19106 19263 19999
subst 19994 9392 19106 20000 19998
* 17 64
= 19616 1
* 1 69
= 19625 59
refl 20004
law 20006
subst 20005 69 4150 7742 20007
* 1013 5
spec 18863 5 18864
* 70 5
= 19633 1013
refl 20011
law 20013
subst 20012 70 1013 18869 20014
= 1 19633
spec 9408 5 18874
subst 20016 20011 20002 20017 20014
subst 20003 20011 20009 20015 20018
subst 20003 20009 20004 20010 20019
subst 20003 20004 19106 20008 20020
= 19981 258
refl 83
law 20023
subst 20022 59 64 9401 20024
subst 19992 20002 19106 20021 20025
subst 19992 19106 9392 20001 20026
refl 19980
law 20028
subst 19991 83 9392 20027 20029
subst 19983 19984 370 19990 20030
spec 18180 59 18181
subst 19979 19980 370 20031 20032
gen 20033
gen 20034
gen 20035
gen 20036
mp 375 19977 20037
intro 20038
spec 357 1 2516
mp 249 20040 2516
* 173 1
* 17 18756
s 20043
= 20042 20044
imp 20045 89
all 20046
imp 20047 89
s 59
* 6 20049
= 20050 361
spec 20046 20049 2516
s 64
* 198 20053
* 1 1
* 1 20055
s 20056
= 20054 20057
subst 1630 5 198 2516 5402
* 6 5
s 20060
* 12619 20061
= 20062 1
+ 20055 20056
+ 20055 20064
+ 20055 20065
+ 1 20066
+ 1 20067
+ 1 20068
+ 51 20069
+ 51 20070
* 198 198
* 198 20072
s 20073
* 6 6
* 6 20075
s 20076
= 1 20077
= 20077 1
+ 20070 51
+ 359 360
+ 359 20081
+ 359 20082
+ 5 20083
+ 5 20084
+ 5 20085
+ 51 20086
+ 20087 51
= 20088 1
+ 20069 51
+ 51 20090
+ 20086 51
+ 51 20092
= 20093 236
= 20092 1
+ 51 20068
+ 1 20096
spec 18300 20068 18302
+ 20068 51
+ 1 20099
+ 20085 51
+ 5 20101
= 20102 8
= 20101 1
+ 51 20067
+ 1 20105
spec 18300 20067 18302
+ 20067 51
+ 1 20108
+ 20084 51
+ 5 20110
= 20111 8
= 20110 1
+ 51 20066
+ 1 20114
spec 18300 20066 18302
+ 20066 51
+ 1 20117
+ 20083 51
+ 5 20119
= 20120 8
= 20119 1
+ 51 20065
+ 20055 20123
+ 359 236
+ 359 1
+ 51 20126
= 20125 20127
+ 18756 8
+ 18756 1
+ 5 20130
= 20129 20131
all 20132
spec 34 20055 2516
spec 20133 51 20134
spec 20128 20065 20135
+ 20065 51
+ 20055 20137
+ 20082 51
+ 359 20139
= 20140 20126
= 20139 1
+ 51 20064
+ 20055 20143
spec 20128 20064 20135
+ 20064 51
+ 20055 20146
+ 20081 51
+ 359 20148
= 20149 20126
= 20148 1
+ 51 20056
+ 20055 20152
spec 20128 20056 20135
+ 20056 51
+ 20055 20155
+ 360 51
+ 359 20157
= 20158 20126
+ 360 1
+ 1 360
= 20160 20161
spec 15 20056 2516
spec 20162 51 20163
refl 20156
law 20165
subst 20159 20155 20152 20164 20166
+ 20081 1
+ 359 20160
= 20168 20169
+ 18756 5
+ 20171 1
= 20172 20129
all 20173
spec 23 20055 2516
spec 20174 20056 20175
spec 20170 51 20176
subst 20151 20156 20153 20167 20177
subst 20151 20153 20143 20154 20178
refl 20147
law 20180
subst 20150 20146 20143 20179 20181
+ 20082 1
+ 359 20168
= 20183 20184
spec 20174 20064 20175
spec 20185 51 20186
subst 20142 20147 20144 20182 20187
subst 20142 20144 20123 20145 20188
refl 20138
law 20190
subst 20141 20137 20123 20189 20191
+ 20083 1
+ 359 20183
= 20193 20194
spec 20174 20065 20175
spec 20195 51 20196
subst 20122 20138 20124 20192 20197
subst 20122 20124 20114 20136 20198
refl 20118
law 20200
subst 20121 20117 20114 20199 20201
+ 20084 1
+ 5 20193
= 20203 20204
spec 22 20066 16851
spec 20205 51 20206
subst 20113 20118 20115 20202 20207
subst 20113 20115 20105 20116 20208
refl 20109
law 20210
subst 20112 20108 20105 20209 20211
+ 20085 1
+ 5 20203
= 20213 20214
spec 22 20067 16851
spec 20215 51 20216
subst 20104 20109 20106 20212 20217
subst 20104 20106 20096 20107 20218
refl 20100
law 20220
subst 20103 20099 20096 20219 20221
+ 20086 1
+ 5 20213
= 20223 20224
spec 22 20068 16851
spec 20225 51 20226
subst 20095 20100 20097 20222 20227
subst 20095 20097 20070 20098 20228
refl 20091
law 20230
subst 20094 20090 20070 20229 20231
+ 20087 1
+ 51 20223
= 20233 20234
spec 18803 20069 18804
spec 20235 51 20236
subst 20089 20091 20071 20232 20237
s 20070
= 1 20088
+ 20070 0
s 20241
+ 20087 0
s 20243
= 20244 198
add0 20070
law 20246
refl 20242
law 20248
subst 20245 20241 20070 20247 20249
addS 20070 0
law 20251
subst 20089 20242 20239 20250 20252
refl 20080
law 20254
subst 20240 20080 20239 20253 20255
= 20077 198
= 20076 1
+ 1 20055
+ 1 20259
+ 51 20260
* 236 20261
+ 5 359
+ 5 20263
+ 51 20264
* 4681 20265
= 20266 1
+ 1 20065
+ 20261 20268
+ 5 20082
+ 20265 20270
= 20271 1
+ 20260 20268
+ 51 20273
+ 20264 20270
+ 51 20275
= 20276 236
= 20275 1
+ 20259 20268
+ 1 20279
+ 20263 20270
+ 5 20281
= 20282 8
= 20281 1
+ 20055 20268
+ 1 20285
+ 359 20270
+ 5 20287
= 20288 8
+ 359 8
+ 5 20126
= 20290 20291
spec 20133 1 20134
spec 20292 20065 20293
refl 20286
law 20295
subst 20289 20285 20067 20294 20296
+ 20263 1
= 20298 20291
spec 22 20055 16851
spec 20299 20268 20300
subst 20284 20286 20068 20297 20301
refl 20280
law 20303
subst 20283 20279 20068 20302 20304
+ 20264 1
+ 5 20298
= 20306 20307
spec 22 20259 16851
spec 20308 20268 20309
subst 20278 20280 20069 20305 20310
refl 20274
law 20312
subst 20277 20273 20069 20311 20313
+ 20265 1
+ 51 20306
= 20315 20316
spec 18803 20260 18804
spec 20317 20268 20318
subst 20272 20274 20070 20314 20319
* 51 20261
* 1 20261
+ 20321 20322
* 51 20265
* 5 20265
+ 20324 20325
= 20326 1
+ 20261 20322
+ 20265 20325
= 20329 20315
= 20325 1
* 1 20260
+ 52 20332
* 5 20264
+ 2126 20334
= 20335 1
+ 1 20332
+ 5 20334
= 20338 8
= 20334 1
* 1 20259
+ 20055 20341
* 5 20263
+ 359 20343
= 20344 20126
* 5 8
+ 359 59
= 20346 20347
spec 73 1 16954
spec 20348 20055 20349
refl 20342
law 20351
subst 20345 20341 20064 20350 20352
spec 20348 20259 20349
subst 20340 20342 20065 20353 20354
refl 20337
law 20356
subst 20339 20332 20065 20355 20357
+ 1 20334
= 20335 20359
refl 20333
law 20361
subst 20360 52 1 16962 20362
subst 20336 20337 20268 20358 20363
spec 16969 20260 16970
subst 20331 20333 20268 20364 20365
refl 20328
law 20367
subst 20330 20322 20268 20366 20368
+ 1 20325
= 20326 20370
= 20324 1
* 51 20260
+ 7043 20373
* 51 20264
+ 7043 20375
= 20376 1
+ 51 20373
+ 51 20375
= 20379 236
= 20375 1
* 51 20259
+ 55 20382
* 51 20263
+ 739 20384
= 20385 1
+ 1 20382
+ 5 20384
= 20388 8
= 20384 1
* 51 20055
+ 55 20391
* 51 359
+ 739 20393
= 20394 1
+ 1 20391
+ 5 20393
= 20397 8
spec 56 20055 2516
refl 20396
law 20400
subst 20398 20391 20055 20399 20401
+ 1 20393
= 20394 20403
refl 20392
law 20405
subst 20404 55 1 3635 20406
subst 20395 20396 20259 20402 20407
spec 18268 1 18269
spec 18267 20055 20409
subst 20390 20392 20259 20408 20410
refl 20387
law 20412
subst 20389 20382 20259 20411 20413
+ 1 20384
= 20385 20415
refl 20383
law 20417
subst 20416 55 1 3635 20418
subst 20386 20387 20260 20414 20419
spec 18267 20259 20409
subst 20381 20383 20260 20420 20421
refl 20378
law 20423
subst 20380 20373 20260 20422 20424
+ 1 20375
= 20376 20426
refl 20374
law 20428
subst 20427 7043 51 7044 20429
subst 20377 20378 20261 20425 20430
spec 18936 20260 18937
subst 20372 20374 20261 20431 20432
refl 20323
law 20434
subst 20371 20321 20261 20433 20435
subst 20327 20328 20269 20369 20436
spec 4685 1 4686
spec 4684 20261 20438
subst 20267 20323 20269 20437 20439
subst 20267 20269 20070 20320 20440
* 236 20072
* 4681 20075
= 20443 4682
= 20075 1
* 236 236
* 4681 4681
= 20447 1
+ 236 20259
spec 18802 20259 19370
* 1 236
+ 18934 20451
* 51 4681
* 5 4681
+ 20453 20454
= 20455 1
+ 236 20451
+ 4681 20454
= 20458 18801
= 20454 1
+ 52 20055
+ 2126 359
+ 1 359
= 20462 20463
refl 20461
law 20465
subst 20464 52 1 16962 20466
spec 16969 1 16970
subst 20460 20461 20259 20467 20468
refl 20457
law 20470
subst 20459 20451 20259 20469 20471
+ 1 20454
= 20455 20473
= 20453 1
+ 7043 739
= 20476 1
+ 51 55
+ 51 739
= 20479 236
refl 20478
law 20481
subst 20480 55 1 3635 20482
+ 1 739
= 20476 20484
refl 18935
law 20486
subst 20485 7043 51 7044 20487
subst 20477 20478 236 20483 20488
spec 18936 1 18937
subst 20475 18935 236 20489 20490
refl 20452
law 20492
subst 20474 18934 236 20491 20493
subst 20456 20457 20449 20472 20494
spec 4684 236 20438
subst 20448 20452 20449 20495 20496
subst 20448 20449 20261 20450 20497
* 236 198
* 4681 6
= 20500 4682
refl 20499
law 20502
subst 20501 198 236 3739 20503
* 1 6
= 20075 20505
refl 20072
law 20507
subst 20506 198 236 3739 20508
subst 20445 20499 20446 20504 20509
subst 20445 20446 20261 20498 20510
refl 20442
law 20512
subst 20444 20072 20261 20511 20513
* 1 20075
= 20076 20515
refl 20073
law 20517
subst 20516 198 236 3739 20518
subst 20258 20442 20262 20514 20519
subst 20258 20262 20070 20441 20520
refl 20074
law 20522
subst 20257 20073 20070 20521 20523
subst 20079 20239 20080 20256 20524
subst 20079 20080 20071 20238 20525
subst 20078 20074 20071 20526 20523
+ 51 236
+ 51 20259
* 20528 20529
+ 51 4681
+ 51 20263
* 20531 20532
= 20533 1
+ 1 20268
+ 51 20535
+ 20529 20536
+ 5 20270
+ 51 20538
+ 20532 20539
= 20540 1
+ 20259 20536
+ 51 20542
+ 20263 20539
+ 51 20544
= 20545 236
= 20544 1
+ 20055 20536
+ 1 20548
+ 359 20539
+ 5 20550
= 20551 8
= 20550 1
+ 20055 20535
+ 51 20554
+ 359 20538
+ 51 20556
= 20557 236
= 20556 1
spec 20292 20268 20293
subst 20559 20286 20068 20297 20560
refl 20555
law 20562
subst 20558 20554 20068 20561 20563
spec 20128 20535 20135
subst 20553 20555 20096 20564 20565
refl 20549
law 20567
subst 20552 20548 20096 20566 20568
spec 20299 20536 20300
subst 20547 20549 20097 20569 20570
subst 20547 20097 20070 20098 20571
refl 20543
law 20573
subst 20546 20542 20070 20572 20574
+ 20532 1
+ 51 20298
= 20576 20577
spec 18803 20259 18804
spec 20578 20536 20579
subst 20541 20543 20071 20575 20580
* 51 20529
* 236 20529
+ 20582 20583
* 51 20532
* 4681 20532
+ 20585 20586
= 20587 1
+ 20529 20583
+ 20532 20586
= 20590 20576
= 20586 1
+ 1 20064
+ 20529 20593
+ 5 20081
+ 20532 20595
= 20596 1
+ 20259 20593
+ 51 20598
+ 20263 20595
+ 51 20600
= 20601 236
= 20600 1
+ 20055 20593
+ 1 20604
+ 359 20595
+ 5 20606
= 20607 8
spec 20292 20064 20293
refl 20605
law 20610
subst 20608 20604 20268 20609 20611
spec 20299 20593 20300
subst 20603 20605 20535 20612 20613
refl 20599
law 20615
subst 20602 20598 20535 20614 20616
spec 20578 20593 20579
subst 20597 20599 20536 20617 20618
* 1 20529
+ 20582 20620
* 5 20532
+ 20585 20622
= 20623 1
+ 20529 20620
+ 20532 20622
= 20626 20576
= 20622 1
+ 52 20341
+ 2126 20343
= 20630 1
+ 1 20341
+ 5 20343
= 20633 8
refl 20632
law 20635
subst 20634 20341 20064 20350 20636
+ 1 20343
= 20630 20638
refl 20629
law 20640
subst 20639 52 1 16962 20641
subst 20631 20632 20593 20637 20642
spec 16969 20259 16970
subst 20628 20629 20593 20643 20644
refl 20625
law 20646
subst 20627 20620 20593 20645 20647
+ 1 20622
= 20623 20649
= 20585 1
+ 7043 20382
+ 7043 20384
= 20653 1
+ 51 20382
+ 51 20384
= 20656 236
refl 20655
law 20658
subst 20657 20382 20259 20411 20659
= 20653 20415
refl 20652
law 20662
subst 20661 7043 51 7044 20663
subst 20654 20655 20529 20660 20664
spec 18936 20259 18937
subst 20651 20652 20529 20665 20666
refl 20621
law 20668
subst 20650 20582 20529 20667 20669
subst 20624 20625 20594 20648 20670
spec 4684 20529 20438
subst 20592 20621 20594 20671 20672
subst 20592 20594 20536 20619 20673
refl 20589
law 20675
subst 20591 20583 20536 20674 20676
+ 1 20586
= 20587 20678
refl 20584
law 20680
subst 20679 20582 20529 20667 20681
subst 20588 20589 20537 20677 20682
* 20531 1
+ 55 4682
= 20684 20685
spec 4685 236 4686
spec 20686 20529 20687
subst 20534 20584 20537 20683 20688
subst 20534 20537 20071 20581 20689
* 198 1
s 20691
* 20528 20692
* 20531 20061
= 20694 20684
= 20061 1
+ 20259 51
+ 20263 51
= 20698 1
+ 51 20055
+ 1 20700
spec 18300 20055 18302
+ 20055 51
+ 1 20703
+ 359 51
+ 5 20705
= 20706 8
= 20126 20463
spec 15 20055 2516
spec 20708 51 20709
refl 20704
law 20711
subst 20707 20703 20700 20710 20712
spec 20299 51 20300
subst 20699 20704 20701 20713 20714
subst 20699 20701 20529 20702 20715
s 20259
= 1 20698
+ 20259 0
s 20719
+ 20263 0
s 20721
= 20722 198
add0 20259
law 20724
refl 20720
law 20726
subst 20723 20719 20259 20725 20727
addS 20259 0
law 20729
subst 20699 20720 20717 20728 20730
refl 20697
law 20732
subst 20718 20697 20717 20731 20733
= 20061 198
= 20060 1
* 236 1
* 4681 5
= 20738 1
+ 55 20055
+ 739 359
= 20741 20463
refl 20740
law 20743
subst 20742 55 1 3635 20744
spec 4684 1 20438
subst 20739 20740 20259 20745 20746
= 20060 64
refl 20691
law 20749
subst 20748 198 236 3739 20750
subst 20736 20737 20259 20747 20751
refl 20692
law 20753
subst 20735 20691 20259 20752 20754
subst 20696 20717 20697 20734 20755
subst 20696 20697 20529 20716 20756
refl 20693
law 20758
subst 20695 20692 20529 20757 20759
* 1 20061
= 20062 20761
s 198
= 12619 1
+ 236 51
+ 4681 51
= 20766 1
+ 51 1966
+ 51 3713
= 20769 236
refl 20768
law 20771
subst 20770 1966 236 3712 20772
spec 18802 51 19370
subst 20767 20768 20528 20773 20774
s 236
= 1 20766
+ 236 0
s 20778
+ 4681 0
s 20780
= 20781 198
add0 236
law 20783
refl 20779
law 20785
subst 20782 20778 236 20784 20786
addS 236 0
law 20788
subst 20767 20779 20776 20787 20789
refl 20765
law 20791
subst 20777 20765 20776 20790 20792
= 12619 198
refl 20763
law 20795
subst 20794 198 236 3739 20796
subst 20764 20776 20765 20793 20797
subst 20764 20765 20528 20775 20798
* 20763 20692
refl 20800
law 20801
subst 20762 20763 20528 20799 20802
subst 20063 20693 20530 20760 20803
subst 20063 20530 20071 20690 20804
subst 20063 20071 20074 20527 20805
subst 20058 198 5 20059 20806
mp 20051 20052 20807
intro 20808
mp 20048 2516 20809
intro 20810
gen 20811
mp 201 20041 20812
intro 20813
dne 20814
intro 20815
gen 20816
mp 367 20039 20817
intro 20818
mp 249 7539 2516
mp 2666 20820 3826
intro 20821
mp 197 7538 20822
intro 20823
gen 20824
mp 358 20819 20825
intro 20826
imp 336 89
all 20828
= 15496 17
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
imp 636 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
* 198 5
spec 320 20840 2516
spec 20839 17 20841
imp 644 89
all 20843
imp 20844 89
spec 20843 1 2516
imp 15503 644
* 401 1
+ 20848 5
= 20849 532
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 12088 20854
imp 20855 89
imp 20856 12097
all 20857
= 329 539
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
imp 327 20863
imp 20864 89
= 539 338
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
imp 327 20870
imp 20871 89
imp 20865 20872
all 20873
all 20874
spec 349 117 2516
spec 20875 17 20876
spec 20858 5 20877
spec 20847 1 20878
mp 336 20879 2516
mp 345 20846 20880
intro 20881
mp 20845 2516 20882
intro 20883
gen 20884
mp 20829 20842 20885
intro 20886
dne 20887
gen 20888
gen 20889
gen 20890
mp 356 20827 20891
intro 20892
mp 335 2516 15642
intro 20894
dne 20895
mp 327 2516 20896
mp 333 2516 2516
intro 20898
intro 20899
mp 335 2516 20900
intro 20901
dne 20902
spec 484 1 2516
= 1 15655
subst 20905 329 132 2516 15663
subst 4212 329 338 15664 20906
mp 339 20904 20907
intro 20908
mp 486 2516 20909
intro 20910
gen 20911
mp 332 20903 20912
intro 20913
dne 20914
mp 342 20897 20915
intro 20916
intro 20917
gen 20918
gen 20919
gen 20920
gen 20921
mp 350 20893 20922
intro 20923
= 309 173
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
imp 307 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 319 20934
all 20935
+ 20042 5
= 20937 0
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
imp 3521 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
ind 319
+ 58 0
= 20949 0
imp 20950 89
all 20951
imp 20952 89
imp 20953 89
imp 240 20954
imp 20955 89
spec 20945 0 2516
mp 240 2516 19314
* 198 0
+ 20959 0
= 20960 0
spec 20951 0 2516
* 6 0
+ 20963 0
= 20964 1
mul0 198
law 20966
add0 20959
law 20968
subst 20965 20959 0 20967 20969
mp 20961 20962 20970
intro 20971
mp 20953 20958 20972
intro 20973
mp 20956 20957 20974
intro 20975
mp 20947 20948 20976
+ 591 5
= 20978 303
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
imp 18438 20983
imp 20984 89
imp 20985 89
all 20986
imp 20987 89
mp 313 2516 2516
intro 20989
intro 20990
mp 315 2516 20991
intro 20992
dne 20993
+ 15699 5
= 20995 581
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 18521 21000
imp 21001 89
imp 21002 89
all 21003
imp 21004 89
= 6 303
imp 21006 89
= 12324 581
imp 21008 89
all 21009
imp 21010 89
+ 591 173
= 21012 303
imp 21013 89
all 21014
imp 21015 89
imp 21016 89
imp 21011 21017
imp 21018 89
spec 21003 6 2516
imp 19347 89
= 12329 5
imp 21022 89
all 21023
imp 21024 89
imp 21021 21025
imp 3551 21026
spec 215 6 2516
spec 21027 303 21028
mp 14867 21029 2516
mp 21007 21030 2516
mp 21011 2516 21031
+ 308 6
= 21033 173
spec 21014 1 2516
+ 588 173
= 21036 1
s 309
s 15685
= 21039 198
refl 21038
law 21041
subst 21040 309 17 2516 21042
addS 308 5
law 21044
subst 21037 21038 173 21043 21045
mp 21034 21035 21046
intro 21047
mp 21016 21032 21048
intro 21049
mp 21019 21020 21050
intro 21051
mp 21005 2516 21052
intro 21053
+ 591 0
= 21055 303
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
imp 16425 21060
imp 21061 89
spec 21003 0 2516
spec 240 117 2516
mp 16425 2516 21064
* 303 198
+ 21066 0
= 21067 173
spec 21057 198 2516
+ 16124 0
= 21070 1
+ 308 303
= 15966 1
+ 64 1
+ 64 173
= 21074 21075
= 1 581
= 1 173
refl 6
law 21079
subst 21078 6 303 2516 21080
refl 303
law 21082
subst 21077 303 6 21081 21083
+ 58 6
refl 21085
law 21086
subst 21076 6 303 21084 21087
subst 21073 21033 173 21046 21088
mulS 303 1
law 21090
add0 21066
law 21092
subst 21071 21066 21072 21091 21093
subst 21071 21072 173 21089 21094
mp 21068 21069 21095
intro 21096
mp 21059 21065 21097
intro 21098
mp 21062 21063 21099
intro 21100
mp 21005 2516 21101
intro 21102
mp 21007 21054 21103
intro 21104
dne 21105
mp 21005 2516 21106
intro 21107
gen 21108
mp 312 20994 21109
intro 21110
dne 21111
intro 21112
mp 315 2516 15857
intro 21114
dne 21115
mp 307 21113 21116
mp 20988 2516 21117
intro 21118
gen 21119
mp 318 2516 21120
intro 21121
dne 21122
intro 21123
gen 21124
mp 20936 20977 21125
gen 21126
mp 321 20924 21127
intro 21128
= 8 303
imp 21130 89
all 21131
imp 21132 89
imp 21133 288
imp 249 21134
all 21135
imp 21136 292
imp 21137 89
imp 21138 89
imp 249 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 300 21144
all 21145
imp 2485 288
imp 249 21147
all 21148
imp 21149 205
imp 21150 89
imp 21151 89
imp 249 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
ind 300
= 59 173
imp 21159 89
all 21160
imp 21161 89
imp 2485 21162
imp 249 21163
all 21164
imp 107 89
imp 21165 21166
imp 21167 89
imp 21168 89
imp 240 21169
imp 21170 89
spec 21155 198 2516
= 236 0
imp 21173 89
all 21174
imp 21175 89
spec 186 0 2516
spec 5393 1 5394
spec 5392 0 21178
mp 249 21179 2516
mp 2485 21180 2516
mp 21176 21177 21181
intro 21182
dne 21183
intro 21184
intro 21185
gen 21186
mp 21165 2516 21187
mp 107 21188 15478
intro 21189
mp 21168 20958 21190
intro 21191
mp 21171 21172 21192
intro 21193
mp 21157 21158 21194
= 8 581
imp 21196 89
all 21197
imp 21198 89
imp 21199 288
imp 249 21200
all 21201
imp 655 89
imp 21202 21203
imp 21204 89
imp 21205 89
imp 249 21206
imp 21207 89
imp 21208 89
all 21209
imp 21210 89
* 5 173
= 236 21212
imp 21213 89
all 21214
imp 21215 89
* 17 303
= 59 21217
imp 21218 89
all 21219
imp 21220 89
imp 21133 21221
imp 249 21222
all 21223
= 118 21212
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
imp 21224 21229
imp 21230 89
imp 21231 89
imp 21216 21232
imp 21233 89
spec 21209 20505 2516
= 236 173
imp 21236 89
all 21237
imp 21238 89
spec 255 6 9628
mp 249 21240 2516
spec 240 5 2516
mp 21239 21241 21242
mp 21216 2516 21243
imp 21078 89
= 70 117
imp 21246 89
all 21247
imp 21248 89
= 70 153
imp 21250 89
all 21251
imp 21252 89
imp 21249 21253
spec 269 1 2516
spec 268 5 21255
spec 21254 173 21256
imp 383 436
imp 249 21258
spec 21259 1 2516
mp 249 21260 2516
spec 271 17 18639
spec 214 173 16219
mp 21133 21263 2516
mp 21245 21264 2516
mp 307 21262 21265
mp 284 21261 21266
mp 288 21257 21267
mp 21221 2516 21268
intro 21269
= 64 21212
spec 21219 5 2516
= 1013 21217
subst 2034 1 173 2516 3064
* 1 303
= 308 21275
spec 66 173 2516
spec 21276 5 21277
subst 21273 173 1 21274 21278
mp 21271 21272 21279
intro 21280
mp 21221 2516 21281
intro 21282
mp 21245 21270 21283
intro 21284
dne 21285
intro 21286
intro 21287
gen 21288
mp 21224 2516 21289
= 8 21212
imp 21291 89
all 21292
imp 21293 89
spec 14669 1 14670
spec 16370 20505 21295
mp 126 21296 2516
spec 279 1 2516
spec 278 6 21298
mp 21239 21299 21242
mp 21294 21297 21300
mp 21228 21290 21301
intro 21302
mp 21231 21244 21303
intro 21304
mp 21234 21235 21305
intro 21306
intro 21307
mp 126 2516 2516
intro 21309
intro 21310
mp 293 2516 21311
intro 21312
dne 21313
mp 126 21308 21314
intro 21315
mp 291 2516 2516
intro 21317
intro 21318
mp 293 2516 21319
intro 21320
dne 21321
mp 291 21316 21322
intro 21323
mp 294 2516 2516
intro 21325
intro 21326
mp 296 2516 21327
intro 21328
dne 21329
mp 294 21324 21330
intro 21331
mp 296 2516 14824
intro 21333
dne 21334
mp 249 21332 21335
intro 21336
mp 297 21337 2516
mp 21211 2516 21338
intro 21339
gen 21340
mp 299 2516 21341
intro 21342
dne 21343
intro 21344
gen 21345
mp 21146 21195 21346
gen 21347
mp 302 21129 21348
intro 21349
+ 16904 1
= 21351 69
imp 21352 89
all 21353
imp 21354 89
= 25 16904
imp 21356 89
all 21357
imp 21358 89
= 118 7059
imp 21360 89
all 21361
imp 21362 89
+ 7059 1
= 21364 5
imp 21365 89
all 21366
imp 21367 89
imp 21368 126
imp 21363 21369
spec 16371 2126 16372
spec 21370 59 21371
= 5 2126
spec 16226 2126 16227
= 1 16904
refl 2126
law 21376
subst 21375 2126 5 11384 21377
mp 21373 21374 21378
mp 21359 21372 21379
= 21364 153
imp 21381 89
all 21382
imp 21383 89
imp 249 21384
imp 18460 21385
= 152 3743
imp 21387 89
all 21388
imp 21389 89
imp 113 21390
imp 16417 21391
all 21392
= 3758 153
imp 21394 89
all 21395
imp 21396 89
imp 113 21397
imp 3237 21398
all 21399
all 21400
spec 162 5 2516
spec 21401 5 21402
spec 21393 51 21403
spec 21386 1 21404
mp 14859 21405 14861
mp 249 21406 2516
mp 21355 21380 21407
intro 21408
gen 21409
gen 21410
mp 280 21350 21411
intro 21412
+ 11638 1
= 21414 3713
imp 21415 89
all 21416
imp 21417 89
= 11687 18
imp 21419 89
all 21420
imp 21421 89
imp 21422 1444
all 21423
spec 171 5 2516
spec 21424 1 21425
spec 169 51 21426
= 174 3713
imp 21428 89
all 21429
imp 21430 89
= 21414 173
imp 21432 89
all 21433
imp 21434 89
+ 4692 1
= 21436 303
imp 21437 89
all 21438
imp 21439 89
= 21436 5
imp 21441 89
all 21442
imp 21443 89
imp 3551 21444
imp 21440 21445
+ 4697 1
= 21447 17
imp 21448 89
all 21449
imp 21450 89
= 21447 5
imp 21452 89
all 21453
imp 21454 89
imp 113 21455
imp 21451 21456
all 21457
spec 130 3713 2516
spec 21458 6 21459
spec 21446 1966 21460
= 3713 6
imp 19350 21444
spec 115 3713 2516
spec 21463 6 21464
subst 21078 6 4681 19363 21080
subst 19350 4681 6 21466 19348
mp 21462 21465 21467
mp 21435 21461 21468
= 7 3713
imp 21470 89
all 21471
imp 21472 89
= 685 173
imp 21474 89
all 21475
imp 21476 89
imp 191 3551
imp 21477 21478
spec 13369 198 13370
spec 21479 1966 21480
mp 178 21481 2516
= 198 1966
spec 3706 1966 3707
subst 3714 1966 236 3712 3730
subst 3705 236 1966 21485 3739
mp 21483 21484 21486
mp 21473 21482 21487
mp 21431 21469 21488
mp 21418 21427 21489
intro 21490
gen 21491
gen 21492
mp 273 21413 21493
intro 21494
= 1100 368
imp 21496 89
all 21497
imp 21498 89
* 117 64
= 21500 69
spec 21497 64 2516
* 132 4150
= 21503 1
* 258 5
* 3743 17
= 21506 1013
refl 21505
law 21508
subst 21507 258 17 2516 21509
= 1 21506
spec 11561 5 11562
subst 21511 21505 21500 21512 21509
subst 21504 21505 69 21510 21513
mp 21501 21502 21514
intro 21515
mp 21499 2516 21516
intro 21517
gen 21518
mp 261 2516 21519
intro 21520
dne 21521
intro 21522
gen 21523
gen 21524
gen 21525
mp 270 21495 21526
intro 21527
+ 7043 1
= 21529 69
imp 21530 89
all 21531
imp 21532 89
= 236 7043
imp 21534 89
all 21535
imp 21536 89
= 21529 5
imp 21538 89
all 21539
imp 21540 89
imp 21541 249
imp 21537 21542
spec 5393 7043 5394
spec 21543 59 21544
= 51 7043
imp 2650 249
spec 115 51 2516
spec 21547 7043 21548
= 1 7043
refl 7043
law 21551
subst 21550 7043 51 7044 21552
mp 21546 21549 21553
mp 21537 21545 21554
= 21529 153
imp 21556 89
all 21557
imp 21558 89
imp 249 21559
imp 513 21560
= 16436 3743
imp 21562 89
all 21563
imp 21564 89
imp 113 21565
imp 379 21566
all 21567
spec 16451 5 16452
spec 21568 51 21569
spec 21561 1 21570
mp 245 21571 2516
mp 249 21572 2516
mp 21533 21555 21573
intro 21574
intro 21575
gen 21576
gen 21577
mp 257 21528 21578
intro 21579
imp 102 240
spec 180 0 2516
spec 21581 1 21582
mp 102 21583 3010
gen 21584
mp 241 21580 21585
intro 21586
imp 122 89
= 226 225
= 225 7721
= 17 117
imp 21590 21591
imp 19319 21592
= 7721 226
imp 21594 1618
imp 1444 21595
all 21596
spec 231 5 2516
spec 21597 17 21598
spec 21593 1 21599
imp 21203 383
spec 211 17 2516
spec 21601 5 21602
mp 21588 21603 2516
mp 395 21600 21604
* 117 6
= 1 21606
refl 225
law 21608
subst 21607 225 226 2516 21609
mp 21589 21605 21610
subst 1630 5 17 21611 5402
mp 37 2516 21612
intro 21613
= 7721 225
imp 21615 4919
imp 137 21616
= 7718 226
imp 21618 9677
imp 9936 21619
all 21620
spec 231 17 2516
spec 21621 5 21622
spec 21617 1 21623
mp 122 21624 2516
mp 227 21625 2516
mp 37 2516 21626
intro 21627
mp 21588 21614 21628
intro 21629
dne 21630
intro 21631
gen 21632
gen 21633
gen 21634
mp 235 21587 21635
intro 21636
= 20505 0
= 132 133
= 1 4702
refl 4700
law 21641
subst 21640 4700 117 4706 21642
subst 21639 0 1 3826 21643
subst 4984 118 17 2516 21644
intro 21645
= 21074 0
= 17534 0
imp 21648 196
spec 223 64 2516
spec 21649 1 21650
+ 4150 5
= 21652 1
= 1 21212
mulS 1 5
law 21655
refl 20505
law 21657
subst 21654 20505 21074 21656 21658
subst 21653 20505 0 2516 21659
mp 21647 21651 21660
mp 196 21646 21661
intro 21662
+ 21606 20505
+ 21606 0
= 21664 21665
+ 1 21212
= 21667 3716
= 21212 0
imp 21668 21669
+ 1 21217
= 21671 13
= 21217 5
imp 21672 21673
all 21674
spec 46 20505 2516
spec 21675 0 21676
spec 21670 21606 21677
* 132 173
+ 21679 21212
= 21680 1
* 118 6
* 8984 173
= 21683 1
* 17 6
* 117 173
= 21686 1
+ 21679 0
= 1 21688
add0 21606
law 21690
refl 21665
law 21692
subst 21689 21665 21606 21691 21693
= 1 21679
refl 21606
law 21696
subst 21695 21606 21685 2516 21697
subst 21687 21606 21665 21694 21698
* 1 173
= 21683 21700
refl 21682
law 21702
subst 21701 118 17 2516 21703
subst 21684 21685 21665 21699 21704
+ 4506 117
+ 64 21706
+ 1 21707
= 1 21683
* 1865 4681
* 8669 11611
= 21711 1
+ 1 64
+ 21713 21706
+ 19593 1
+ 5 17534
= 21715 21716
spec 22 64 16851
spec 21717 21706 21718
* 1 4681
* 117 4681
+ 21720 21721
* 5 11611
* 132 11611
+ 21723 21724
= 21725 1
+ 21713 21721
+ 19593 21724
= 21728 21715
= 21724 1
+ 117 4506
spec 4694 4506 4695
+ 7059 153
* 132 51
+ 21734 151
= 21735 1
+ 117 153
+ 132 151
= 21738 133
refl 21737
law 21740
subst 21739 153 4506 4520 21741
= 21735 4671
spec 53 117 2516
refl 21733
law 21745
subst 21743 7059 117 21744 21746
subst 21736 21737 21731 21742 21747
* 132 236
+ 21734 1100
= 21749 21750
spec 19660 51 19661
spec 21751 5 21752
subst 21730 21733 21731 21748 21753
subst 21730 21731 21706 21732 21754
refl 21727
law 21756
subst 21729 21721 21706 21755 21757
+ 1 21724
= 21725 21759
= 21723 1
+ 52 64
+ 2126 4150
+ 1 4150
= 21763 21764
refl 21762
law 21766
subst 21765 52 1 16962 21767
spec 16969 5 16970
subst 21761 21762 21713 21768 21769
refl 21722
law 21771
subst 21760 21720 21713 21770 21772
subst 21726 21727 21714 21758 21773
* 8669 1
+ 59 1100
= 21775 21776
spec 79 117 16980
spec 21777 4681 21778
subst 21712 21722 21714 21774 21779
subst 21712 21714 21708 21719 21780
* 1865 6
* 8669 173
= 21783 21775
refl 21782
law 21785
subst 21784 6 4681 19363 21786
spec 4694 1 4695
subst 21701 118 1865 21788 21703
subst 21684 21782 21710 21787 21789
subst 21684 21710 21708 21781 21790
subst 21709 21682 21708 21791 21703
+ 21706 21713
+ 4511 132
+ 21794 19593
= 21795 1
+ 64 117
+ 1 21797
+ 4506 21798
+ 4150 132
+ 5 21800
+ 4511 21801
= 21802 1
+ 4506 21797
+ 1 21804
+ 4511 21800
+ 5 21806
= 21807 8
+ 4511 17534
+ 4150 4512
= 21809 21810
spec 19766 64 19767
spec 21811 117 21812
refl 21805
law 21814
subst 21808 21804 21707 21813 21815
spec 19766 1 19767
spec 18790 21797 21817
subst 21803 21805 21708 21816 21818
+ 117 21713
+ 4506 21820
+ 132 19593
+ 4511 21822
= 21823 4512
= 21822 1
+ 117 64
+ 1 21826
+ 132 4150
+ 5 21828
= 21829 8
spec 4694 64 4695
refl 21827
law 21832
subst 21830 21826 21797 21831 21833
spec 11671 64 17305
subst 21825 21827 21798 21834 21835
refl 21821
law 21837
subst 21824 21820 21798 21836 21838
+ 21794 1
+ 4511 133
= 21840 21841
+ 1228 5
+ 21843 1
= 21844 19762
all 21845
spec 23 4506 2516
spec 21846 117 21847
spec 21842 21713 21848
subst 21796 21821 21799 21839 21849
subst 21796 21799 21708 21819 21850
+ 21706 20505
+ 21794 21212
= 21853 21840
= 21212 1
= 21212 59
subst 21856 6 4681 19363 21658
subst 21855 21720 21713 21770 21857
refl 21852
law 21859
subst 21854 20505 21713 21858 21860
= 21680 21667
= 21679 1
= 21679 1100
subst 21864 6 4681 19363 21697
subst 21863 21721 21706 21755 21865
refl 21664
law 21867
subst 21862 21606 21706 21866 21868
subst 21681 21852 21793 21861 21869
subst 21681 21793 21708 21851 21870
subst 21681 21708 21682 21792 21871
subst 21681 21682 21665 21705 21872
mp 21666 21678 21873
mp 21638 21663 21874
mp 4919 2516 21875
intro 21876
gen 21877
mp 121 2516 21878
intro 21879
dne 21880
intro 21881
intro 21882
gen 21883
gen 21884
gen 21885
mp 232 21637 21886
intro 21887
+ 5 198
= 21889 0
= 198 0
imp 21890 21891
imp 222 21892
all 21893
= 3716 0
imp 21895 1476
ind 222
mp 21896 21897 3612
= 9 0
nz 8
law 21900
s 18
= 21902 1
+ 17 6
= 1 21904
addS 5 1
law 21906
refl 21889
law 21908
subst 21905 21889 9 21907 21909
subst 21903 21889 0 2516 21910
mp 21899 21901 21911
intro 21912
dne 21913
intro 21914
intro 21915
gen 21916
mp 21894 21898 21917
gen 21918
mp 224 21888 21919
intro 21920
spec 13369 1 13370
spec 3553 5 21922
spec 12606 1 12607
mp 113 21924 2516
mp 192 21925 2516
mp 191 21923 21926
mp 209 21927 2516
mp 13347 13348 21928
intro 21929
dne 21930
intro 21931
intro 21932
gen 21933
gen 21934
mp 220 21921 21935
intro 21936
mp 197 7538 2516
spec 2387 1 2516
+ 581 5
= 21940 1
= 1 138
refl 140
law 21943
subst 21942 140 17 2516 21944
subst 3006 17 140 21945 3008
= 21940 133
+ 51 1865
+ 117 198
+ 132 6
= 1 21950
= 21950 1
+ 132 4681
= 21953 1
+ 51 8984
= 21955 236
refl 11667
law 21957
subst 21956 118 1865 21788 21958
+ 132 236
+ 51 133
= 21960 21961
spec 17297 51 17298
spec 21962 1 21963
subst 21954 11667 21948 21959 21964
= 21950 133
refl 21949
law 21967
subst 21966 198 236 3739 21968
subst 21952 11666 21948 21965 21969
subst 21951 21949 21948 21970 21968
+ 4657 1
+ 4659 5
= 21973 1
+ 4659 1
= 21975 21961
spec 18803 117 18804
spec 21976 1 21977
subst 21974 11667 21948 21959 21978
= 21940 13
refl 685
law 21981
subst 21980 303 4657 4716 21982
subst 21941 21972 21948 21979 21983
subst 21941 21948 21949 21971 21984
subst 21947 198 5 20059 21985
subst 21941 140 17 21946 21986
mp 3544 21939 21987
intro 21988
mp 2389 2516 21989
intro 21990
gen 21991
mp 201 21938 21992
intro 21993
dne 21994
mp 3547 2516 21995
intro 21996
= 117 118
subst 21998 0 1 3826 11406
subst 6842 25 5 2516 21999
mp 37 2516 22000
intro 22001
dne 22002
mp 3547 2516 22003
intro 22004
mp 197 21997 22005
intro 22006
dne 22007
mp 3547 2516 22008
intro 22009
gen 22010
mp 112 2516 22011
intro 22012
dne 22013
intro 22014
intro 22015
gen 22016
gen 22017
mp 216 21937 22018
intro 22019
imp 191 89
= 8 173
imp 22022 89
all 22023
imp 22024 89
imp 22021 22025
all 22026
imp 211 22027
all 22028
imp 102 89
imp 22030 2485
all 22031
ind 211
mp 102 2516 3010
intro 22034
dne 22035
intro 22036
gen 22037
mp 22032 22033 22038
= 25 303
imp 22040 89
all 22041
imp 22042 89
spec 180 1 2516
spec 179 17 22044
spec 21601 1 2516
= 582 6
imp 22047 89
all 22048
imp 22049 89
imp 655 22050
spec 180 17 2516
spec 22051 1 22052
mp 126 22053 2516
subst 13366 198 5 20059 22054
mp 3547 2516 22055
intro 22056
mp 292 22046 22057
mp 284 22045 22058
subst 21199 198 5 20059 22059
mp 22043 2516 22060
intro 22061
gen 22062
mp 201 21938 22063
intro 22064
dne 22065
mp 22025 2516 22066
intro 22067
spec 102 6 2516
subst 21133 0 1 3826 22069
mp 22025 2516 22070
intro 22071
mp 197 22068 22072
intro 22073
dne 22074
intro 22075
gen 22076
intro 22077
gen 22078
mp 22029 22039 22079
mp 212 22020 22080
intro 22081
imp 21891 89
= 6 198
imp 22084 89
all 22085
imp 22086 89
imp 22083 22087
imp 203 22088
all 22089
= 0 198
imp 22091 89
all 22092
imp 22093 89
imp 1489 22094
ind 203
dne 10211
intro 22097
mp 22095 22096 22098
= 198 198
spec 22085 1 2516
refl 198
law 22102
mp 22100 22101 22103
intro 22104
intro 22105
intro 22106
gen 22107
mp 22090 22099 22108
mp 204 22082 22109
intro 22110
mp 191 21923 2516
spec 115 1 2516
spec 114 5 22113
subst 1630 5 1 2516 5402
mp 2034 22114 22115
mp 209 22112 22116
mp 13347 13348 22117
intro 22118
intro 22119
gen 22120
gen 22121
mp 195 22111 22122
intro 22123
nz 1
law 22125
= 21889 3718
+ 1 6
= 22128 3716
= 6 0
imp 22129 22130
+ 1 173
= 22132 13
= 173 5
imp 22133 22134
all 22135
spec 46 198 2516
spec 22136 0 22137
spec 22131 5 22138
= 21904 1
= 1 11400
refl 3718
law 22142
subst 22141 3718 5 19353 22143
subst 19332 5 3718 22144 2516
+ 17 4681
= 22146 1
+ 17 236
= 22148 19341
spec 17141 51 17142
spec 22149 1 22150
subst 22147 18299 19329 19339 22151
= 21904 25
subst 22153 198 236 3739 21909
subst 22140 18298 19329 22152 22154
subst 22140 19329 7 19368 22155
subst 22140 7 3718 22145 22156
mp 22127 22139 22157
mp 21891 22126 22158
mp 89 2516 22159
intro 22160
gen 22161
mp 184 2516 22162
intro 22163
dne 22164
intro 22165
gen 22166
mp 187 22124 22167
intro 22168
spec 21475 1 2516
+ 303 5
= 22171 198
= 1 140
refl 25
law 22174
subst 22173 25 5 2516 22175
subst 1630 5 25 22176 5402
= 22171 1
+ 51 42
s 25
s 140
= 1 22181
= 22181 1
+ 42 51
+ 5 117
+ 22185 51
= 22186 1
+ 1 11611
spec 18300 17 18302
+ 1 11638
+ 5 4692
= 22191 8
refl 22190
law 22193
subst 22192 11638 11611 11641 22194
+ 22185 1
= 22196 17139
spec 22 17 16851
spec 22197 51 22198
subst 22187 22190 22188 22195 22199
subst 22187 22188 22179 22189 22200
s 42
= 1 22186
+ 42 0
s 22204
+ 22185 0
s 22206
= 22207 198
add0 42
law 22209
refl 22205
law 22211
subst 22208 22204 42 22210 22212
addS 42 0
law 22214
subst 22187 22205 22202 22213 22215
refl 22184
law 22217
subst 22203 22184 22202 22216 22218
= 22181 198
spec 11639 1 11640
refl 22180
law 22222
subst 22220 25 42 22221 22223
subst 22183 22202 22184 22219 22224
subst 22183 22184 22179 22201 22225
subst 22182 22180 22179 22226 22223
+ 4657 5
= 22228 1
+ 51 140
= 22230 236
refl 19341
law 22232
subst 22231 25 42 22221 22233
= 21972 11667
spec 18803 17 18804
spec 22235 1 22236
subst 22229 19341 22179 22234 22237
= 22171 13
refl 174
law 22240
subst 22239 173 11611 11655 22241
subst 22178 19340 22179 22238 22242
subst 22178 22179 22180 22227 22243
subst 22172 25 5 22177 22244
mp 175 22170 22245
intro 22246
mp 21477 2516 22247
intro 22248
gen 22249
mp 112 2516 22250
intro 22251
dne 22252
intro 22253
gen 22254
gen 22255
mp 181 22169 22256
intro 22257
spec 135 1 2516
+ 118 5
= 22260 18
= 11687 118
= 8984 117
imp 22262 22263
= 14381 8
= 14380 5
imp 22265 22266
all 22267
spec 40 118 2516
spec 22268 17 22269
spec 22264 5 22270
+ 8984 17
= 22272 1
+ 1 22185
+ 138 5
= 1 22275
= 22275 1
+ 11606 5
= 22278 1
+ 5 1865
spec 32 117 17157
+ 17 8984
= 22282 25
refl 17139
law 22284
subst 22283 118 1865 21788 22285
+ 11606 1
+ 17 133
= 22287 22288
spec 16809 117 16810
spec 22289 1 22290
subst 22279 17139 22280 22286 22291
subst 22279 22280 22274 22281 22292
= 22275 13
spec 4694 5 4695
refl 164
law 22296
subst 22294 140 22185 22295 22297
subst 22277 22196 22274 22293 22298
subst 22276 164 22274 22299 22297
+ 1865 5
+ 8669 17
= 22302 1
+ 1 140
+ 5 138
= 22305 8
refl 22304
law 22307
subst 22306 140 22185 22295 22308
+ 8669 1
= 22310 11670
spec 22 117 16851
spec 22311 5 22312
subst 22303 22304 22274 22309 22313
= 22272 42
refl 22260
law 22316
subst 22315 118 1865 21788 22317
subst 22273 22301 22274 22314 22318
subst 22273 22274 164 22300 22319
subst 22273 164 18 2516 22320
mp 22261 22271 22321
mp 119 22259 22322
intro 22323
mp 137 2516 22324
intro 22325
gen 22326
mp 167 2516 22327
intro 22328
dne 22329
intro 22330
gen 22331
gen 22332
gen 22333
mp 172 22258 22334
intro 22335
= 4598 151
imp 22337 89
all 22338
imp 22339 89
= 4610 1299
imp 22341 89
all 22342
imp 22343 89
+ 4506 1100
+ 1299 22345
= 22346 151
spec 22342 22345 2516
+ 4511 64
+ 4458 22349
= 22350 911
= 1 16697
refl 495
law 22353
subst 22352 495 132 2516 22354
subst 2965 132 495 22355 2967
* 16697 5
+ 4511 22357
+ 4458 22358
* 16697 1
= 22359 22360
= 1 8984
refl 118
law 22363
subst 22362 118 17 2516 22364
subst 3006 17 118 22365 3008
= 22359 1
+ 4506 1228
+ 4944 22368
+ 64 22369
* 495 118
* 16697 8984
= 1 22372
= 22372 1
* 5937 1865
+ 17 532
* 22376 8669
= 22377 1
+ 64 4506
+ 4944 1228
+ 22379 22380
+ 4150 4511
+ 758 1793
+ 22382 22383
= 22384 1
+ 4506 22380
+ 64 22386
+ 4511 22383
+ 4150 22388
= 22389 17534
+ 4511 16779
+ 758 4512
= 22391 22392
spec 19766 4944 19767
spec 22393 1228 22394
refl 22387
law 22396
subst 22390 22386 22369 22395 22397
+ 22382 1
= 22399 21810
spec 17644 4506 17645
spec 22400 22380 22401
subst 22385 22387 22370 22398 22402
* 5 1865
* 384 1865
+ 22404 22405
* 17 8669
* 532 8669
+ 22407 22408
= 22409 1
+ 22379 22405
+ 22382 22408
= 22412 22399
= 22408 1
+ 1026 1299
+ 3790 4458
= 22416 1
+ 4944 1299
+ 758 4458
= 22419 16779
spec 17366 117 17367
refl 22418
law 22422
subst 22420 1299 1228 22421 22423
+ 1 4458
= 22416 22425
refl 22415
law 22427
subst 22426 1026 4944 17368 22428
subst 22417 22418 22380 22424 22429
* 532 8
+ 3790 1562
= 22431 22432
* 539 8
+ 4179 1806
= 22434 22435
all 22436
spec 74 384 2516
spec 22437 1 22438
spec 22433 117 22439
subst 22414 22415 22380 22430 22440
refl 22411
law 22442
subst 22413 22405 22380 22441 22443
+ 1 22408
= 22409 22445
= 22407 1
+ 59 4506
+ 69 4511
= 22449 4513
refl 22448
law 22451
subst 22450 59 64 9401 22452
spec 16918 1 16919
spec 72 117 22454
subst 22447 22448 22379 22453 22455
refl 22406
law 22457
subst 22446 22404 22379 22456 22458
subst 22410 22411 22381 22444 22459
* 22376 1
+ 70 1562
= 22461 22462
* 140 1
+ 258 59
= 22464 22465
all 22466
spec 80 5 2516
spec 22467 384 22468
spec 22463 1865 22469
subst 22378 22406 22381 22460 22470
subst 22378 22381 22370 22403 22471
* 5937 118
* 22376 8984
= 22474 22461
refl 22473
law 22476
subst 22475 118 1865 21788 22477
* 1 8984
= 22372 22479
spec 17010 5 17011
refl 22371
law 22482
subst 22480 495 5937 22481 22483
subst 22374 22473 22375 22478 22484
subst 22374 22375 22370 22472 22485
subst 22373 22371 22370 22486 22483
+ 4944 4506
+ 64 22488
+ 1228 22489
+ 758 4511
+ 4150 22491
+ 1793 22492
= 22493 1
+ 1228 22488
+ 64 22495
+ 1793 22491
+ 4150 22497
= 22498 17534
= 22497 1
+ 1228 4506
+ 4944 22501
+ 1793 4511
+ 758 22503
= 22504 16779
+ 1793 1
+ 1 1793
= 22506 22507
spec 15 1228 2516
spec 22508 4506 22509
refl 22502
law 22511
subst 22505 22501 22368 22510 22512
+ 1793 16779
+ 758 22506
= 22514 22515
+ 5825 8
+ 5825 1
+ 5 22518
= 22517 22519
all 22520
spec 34 1228 2516
spec 22521 4944 22522
spec 22516 4506 22523
subst 22500 22502 22369 22513 22524
refl 22496
law 22526
subst 22499 22495 22369 22525 22527
+ 1793 17534
+ 4150 22506
= 22529 22530
spec 22521 64 22522
spec 22531 22488 22532
subst 22494 22496 22370 22528 22533
* 495 1
+ 4506 22535
+ 1228 22536
+ 1793 22358
= 22538 22506
= 22358 1
+ 64 4944
+ 4506 22541
+ 4150 758
+ 4511 22543
= 22544 1
+ 4506 4944
+ 64 22546
+ 4511 758
+ 4150 22548
= 22549 17534
spec 4514 4944 4515
refl 22547
law 22552
subst 22550 22546 22488 22551 22553
spec 21811 4944 21812
subst 22545 22547 22489 22554 22555
= 22358 4512
= 22357 1
* 5937 1
* 22376 5
= 22560 1
+ 59 1026
+ 69 3790
= 22563 1
+ 64 1026
+ 4150 3790
= 22566 17534
refl 22565
law 22568
subst 22567 1026 4944 17368 22569
= 22563 17372
refl 22562
law 22572
subst 22571 59 64 9401 22573
subst 22564 22565 22541 22570 22574
spec 22463 1 22469
subst 22561 22562 22541 22575 22576
= 22357 64
refl 22535
law 22579
subst 22578 495 5937 22481 22580
subst 22558 22559 22541 22577 22581
refl 22536
law 22583
subst 22557 22535 22541 22582 22584
subst 22540 22542 22489 22556 22585
refl 22537
law 22587
subst 22539 22536 22489 22586 22588
+ 1 22358
= 22359 22590
+ 1299 22536
refl 22592
law 22593
subst 22591 1299 1228 22421 22594
subst 22367 22537 22490 22589 22595
subst 22367 22490 22370 22534 22596
subst 22367 22370 22371 22487 22597
subst 22361 118 17 22366 22598
subst 22351 495 132 22356 22599
mp 22347 22348 22600
intro 22601
mp 22344 2516 22602
intro 22603
gen 22604
mp 121 2516 22605
intro 22606
dne 22607
mp 22340 2516 22608
intro 22609
gen 22610
mp 136 2516 22611
intro 22612
dne 22613
intro 22614
intro 22615
gen 22616
gen 22617
gen 22618
gen 22619
mp 163 22336 22620
intro 22621
+ 11603 1
= 22623 138
imp 22624 89
all 22625
imp 22626 89
+ 1302 1
= 22628 11603
imp 22629 89
all 22630
imp 22631 89
+ 11603 8
= 22633 138
spec 22630 8 2516
+ 1302 18
= 22636 1865
+ 16697 1
= 22636 22638
= 22636 1
+ 5 11662
+ 1 22641
+ 495 118
+ 16697 8984
= 1 22644
= 22644 1
+ 5937 1865
+ 22376 8669
= 22648 1
+ 1 11662
+ 5 22650
spec 32 11662 17157
+ 384 1865
+ 5 22653
+ 532 8669
+ 17 22655
= 22656 25
= 22655 1
+ 1 11603
+ 5 1302
= 22660 8
spec 17010 117 17011
refl 22659
law 22663
subst 22661 11603 11662 22662 22664
+ 539 8
+ 5 1754
= 22666 22667
all 22668
spec 34 384 2516
spec 22669 1 22670
spec 11630 117 22671
subst 22658 22659 22650 22665 22672
refl 22654
law 22674
subst 22657 22653 22650 22673 22675
+ 22376 1
+ 17 1511
= 22677 22678
spec 16809 384 16810
spec 22679 1865 22680
subst 22649 22654 22651 22676 22681
subst 22649 22651 22642 22652 22682
+ 5937 118
+ 22376 8984
= 22685 22677
refl 22684
law 22687
subst 22686 118 1865 21788 22688
+ 1 8984
= 22644 22690
refl 22643
law 22692
subst 22691 495 5937 22481 22693
subst 22646 22684 22647 22689 22694
subst 22646 22647 22642 22683 22695
subst 22645 22643 22642 22696 22693
+ 11662 13
+ 132 532
+ 22699 16860
= 22700 1
+ 1 5937
+ 117 22702
+ 5 22376
+ 132 22704
= 22705 1
+ 117 5937
+ 1 22707
+ 132 22376
+ 5 22709
= 22710 8
+ 132 25
= 22712 22288
spec 17297 5 17298
spec 22713 384 22714
refl 22708
law 22716
subst 22711 22707 22641 22715 22717
spec 11671 5937 17305
subst 22706 22708 22642 22718 22719
+ 384 13
+ 117 22721
+ 532 16860
+ 132 22723
= 22724 133
= 22723 1
+ 1 495
+ 5 16697
= 22728 8
refl 22727
law 22730
subst 22729 495 5937 22481 22731
spec 11630 5 22671
subst 22726 22727 22702 22732 22733
refl 22722
law 22735
subst 22725 22721 22702 22734 22736
+ 22699 1
+ 132 1511
= 22738 22739
+ 495 1
= 22741 17294
all 22742
spec 23 117 2516
spec 22743 384 22744
spec 22740 13 22745
subst 22701 22722 22703 22737 22746
subst 22701 22703 22642 22720 22747
+ 11662 8
+ 22699 18
= 22750 22738
refl 22749
law 22752
subst 22751 8 13 17099 22753
+ 1 18
= 22636 22755
refl 22633
law 22757
subst 22756 11603 11662 22662 22758
subst 22640 22749 22698 22754 22759
subst 22640 22698 22642 22748 22760
subst 22640 22642 22643 22697 22761
subst 22639 118 17 22366 22762
subst 22637 495 132 22356 22763
mp 22634 22635 22764
intro 22765
mp 22632 2516 22766
intro 22767
gen 22768
mp 121 2516 22769
intro 22770
dne 22771
mp 22627 2516 22772
intro 22773
gen 22774
mp 136 2516 22775
intro 22776
dne 22777
intro 22778
intro 22779
gen 22780
gen 22781
gen 22782
gen 22783
mp 150 22622 22784
intro 22785
= 11669 17
spec 3235 8 2516
+ 384 18
= 22789 1
= 22789 13
= 1 14380
subst 22792 8984 117 2516 14502
subst 4214 117 8984 22793 4216
+ 1 8669
+ 14380 5
= 1 22796
= 22796 1
+ 8691 5
= 22799 1
+ 5 4693
spec 32 132 17157
+ 17 495
= 22803 25
spec 11619 1 11620
refl 11670
law 22806
subst 22804 133 4693 22805 22807
+ 8691 1
+ 17 953
= 22809 22810
spec 16809 132 16810
spec 22811 1 22812
subst 22800 11670 22801 22808 22813
subst 22800 22801 22795 22802 22814
= 22796 13
spec 11619 5 11620
refl 11687
law 22818
subst 22816 8984 8669 22817 22819
subst 22798 22310 22795 22815 22820
subst 22797 11687 22795 22821 22819
+ 132 13
+ 384 16860
= 22824 1
+ 5 14380
= 22826 8
refl 22690
law 22828
subst 22827 8984 8669 22817 22829
spec 11631 1 11632
spec 17296 5 22831
subst 22825 22690 22795 22830 22832
= 22789 953
refl 11669
law 22835
subst 22834 8 13 17099 22836
subst 22790 22823 22795 22833 22837
subst 22790 22795 11687 22822 22838
subst 22791 8984 117 22794 22839
subst 22790 118 17 22366 22840
mp 22787 22788 22841
intro 22842
mp 3237 2516 22843
intro 22844
gen 22845
mp 121 2516 22846
intro 22847
dne 22848
mp 1444 2516 22849
intro 22850
gen 22851
mp 121 2516 22852
intro 22853
dne 22854
intro 22855
intro 22856
gen 22857
gen 22858
gen 22859
mp 131 22786 22860
intro 22861
= 3718 1
spec 111 0 2516
= 11400 1
subst 22865 5 1 2516 19353
mp 22863 22864 22866
intro 22867
intro 22868
gen 22869
gen 22870
mp 116 22862 22871
intro 22872
= 1966 198
spec 105 51 2516
= 1 6
subst 22876 198 236 3739 22103
subst 3715 236 198 22877 3712
mp 22874 22875 22878
intro 22879
gen 22880
mp 108 22873 22881
intro 22882
spec 100 1 2516
spec 3 1 2516
mp 3 22884 22885
intro 22886
gen 22887
mp 103 22883 22888
intro 22889
= 3716 1
spec 95 0 2516
mp 22891 22892 3722
intro 22893
gen 22894
mp 98 22890 22895
intro 22896
spec 90 1 2516
mp 56 22898 3635
intro 22899
gen 22900
mp 93 22897 22901
intro 22902
* 69 198
* 17 226
= 22904 22905
imp 84 22906
all 22907
* 59 0
* 5 3112
= 22909 22910
ind 84
* 69 0
= 22913 1
* 17 0
= 22915 70
= 1 2450
refl 3112
law 22918
subst 22917 3112 0 3147 22919
refl 2450
law 22921
subst 22916 0 3112 22920 22922
= 1 22915
mul0 5
law 22925
subst 22924 2450 0 22926 22922
subst 2666 2450 22910 22923 22927
mul0 59
law 22929
subst 22914 0 22910 22928 22930
mp 22911 22912 22931
* 368 6
= 22933 1
+ 82 69
* 368 5
+ 22936 368
= 22937 1
+ 83 69
+ 19981 368
= 22940 1
+ 59 5
* 17 22942
+ 69 17
* 117 22944
= 22945 258
= 1 21685
mulS 5 1
law 22948
refl 226
law 22950
subst 22947 226 22942 22949 22951
refl 22943
law 22953
subst 22946 22942 226 22952 22954
= 1 22945
+ 69 1
* 117 22957
+ 19981 258
= 22958 22959
spec 17709 59 17710
spec 22960 5 22961
subst 22956 22943 22939 22962 22954
subst 22941 22943 22905 22955 22963
= 22937 19135
refl 22935
law 22966
subst 22965 82 83 2516 22967
subst 22938 22939 22905 22964 22968
mulS 69 1
law 22970
subst 22934 22935 22905 22969 22971
intro 22972
gen 22973
mp 22908 22932 22974
gen 22975
gen 22976
mp 87 22903 22977
intro 22978
+ 117 17
* 22980 5
= 22981 1
* 1 18
* 5 22980
= 22984 1
+ 1013 64
+ 4506 4150
= 22987 1
+ 70 64
+ 153 4150
+ 153 1
= 22990 22991
spec 66 1 2516
spec 65 5 22993
refl 22989
law 22995
subst 22992 64 59 22994 22996
= 22987 21764
spec 65 17 22993
refl 22986
law 23000
subst 22998 1013 70 22999 23001
subst 22988 22989 77 22997 23002
* 5 118
+ 4506 59
= 23004 23005
spec 73 17 16954
spec 23006 5 23007
subst 22985 22986 77 23003 23008
* 22980 1
* 1 22980
= 23010 23011
spec 66 18 2516
spec 23012 1 23013
subst 22982 22983 77 23009 23014
gen 23015
gen 23016
gen 23017
mp 81 22979 23018
intro 23019
* 17 21889
+ 69 225
= 23021 23022
imp 72 23023
all 23024
* 5 3716
+ 59 2450
= 23026 23027
ind 72
* 17 3718
= 23030 1
+ 59 0
+ 69 0
= 23033 22957
refl 23032
law 23035
subst 23034 0 2450 22927 23036
= 1 23033
add0 59
law 23039
subst 23038 23032 59 23040 23036
subst 13403 23032 23027 23037 23041
= 23030 70
refl 23026
law 23044
subst 23043 3716 1 3722 23045
subst 23031 59 23027 23042 23046
mp 23028 23029 23047
* 117 21904
= 23049 1
* 17 9
* 117 21902
= 23052 1
+ 68 17
* 117 18
+ 23055 117
= 23056 1
+ 71 17
+ 368 153
+ 23059 117
= 23060 1
+ 70 17
+ 69 23062
+ 153 117
+ 368 23064
+ 368 1
= 23065 23066
mulS 17 1
law 23068
subst 21607 225 23062 23069 21609
refl 23063
law 23071
subst 23067 23062 225 23070 23072
+ 23059 1
+ 368 22991
= 23074 23075
+ 1917 5
+ 23077 1
+ 1917 8
= 23078 23079
all 23080
spec 23 69 2516
spec 23081 70 23082
spec 23076 17 23083
subst 23061 23063 23022 23073 23084
= 23056 1865
refl 23054
law 23087
subst 23086 68 71 2516 23088
subst 23057 23058 23022 23085 23089
mulS 17 8
law 23091
subst 23053 23054 23022 23090 23092
= 23049 258
refl 23021
law 23095
subst 23094 21889 9 21907 23096
subst 23050 23051 23022 23093 23097
intro 23098
gen 23099
mp 23025 23048 23100
gen 23101
gen 23102
mp 75 23020 23103
intro 23104
= 226 20840
imp 65 23106
all 23107
= 3112 48
ind 65
= 2450 1
subst 3180 48 0 3178 3182
subst 23111 0 48 23112 3147
mp 23109 23110 23113
= 21685 1
= 22944 1
+ 64 5
* 6 17
= 1 23118
spec 62 1 2516
spec 61 5 23120
refl 20840
law 23122
subst 23119 20840 23117 23121 23123
= 22944 42
refl 22942
law 23126
subst 23125 59 64 2516 23127
subst 23116 23117 20840 23124 23128
subst 23115 22942 20840 23129 22949
intro 23130
gen 23131
mp 23108 23114 23132
gen 23133
mp 67 23105 23134
intro 23135
* 6 198
+ 226 198
= 23137 23138
imp 61 23139
all 23140
+ 3112 0
= 20959 23142
ind 61
= 20963 1
+ 2450 0
= 1 23146
add0 3112
law 23148
refl 23142
law 23150
subst 23147 23142 3112 23149 23151
subst 2666 3112 23142 23152 22920
subst 23145 0 23142 23153 20967
mp 23143 23144 23154
* 173 6
= 23156 1
+ 19580 173
= 23158 1
+ 60 6
+ 69 5
+ 23161 173
= 23162 1
+ 60 5
s 23164
+ 23161 17
s 23166
= 23167 1
+ 22942 1
s 23169
+ 22944 5
s 23171
= 23172 1
+ 22942 198
+ 22944 6
= 23175 22128
refl 23174
law 23177
subst 23176 22942 226 22952 23178
= 1 23175
addS 22942 1
law 23181
subst 23180 23174 23170 23182 23178
subst 23173 23174 23138 23179 23183
= 23167 198
+ 23161 1
+ 22957 5
= 23186 23187
+ 465 1
+ 23066 5
= 23189 23190
all 23191
spec 29 59 2516
spec 23192 1 23193
spec 23188 5 23194
refl 23165
law 23196
subst 23185 23164 23169 23195 23197
subst 23168 23170 23138 23184 23198
addS 60 5
law 23200
subst 23163 23165 23138 23199 23201
= 23158 22132
subst 23203 58 60 2516 21087
subst 23159 23160 23138 23202 23204
mulS 6 1
law 23206
subst 23157 21085 23138 23205 23207
intro 23208
gen 23209
mp 23141 23155 23210
gen 23211
mp 63 23136 23212
intro 23213
* 51 198
= 23215 198
imp 56 23216
all 23217
* 51 0
= 23219 0
ind 56
mul0 51
law 23222
mp 23220 23221 23223
* 51 6
= 23225 1
+ 55 51
+ 739 51
= 23228 1
+ 55 0
s 23230
+ 739 0
s 23232
= 23233 1
subst 3732 55 1 2516 3734
= 23233 198
add0 55
law 23237
refl 23231
law 23239
subst 23236 23230 55 23238 23240
subst 23234 3701 198 23235 23241
addS 55 0
law 23243
subst 23229 23231 198 23242 23244
mulS 51 1
law 23246
subst 23226 23227 198 23245 23247
intro 23248
gen 23249
mp 23218 23224 23250
mp 57 23214 23251
intro 23252
= 2126 1
+ 3112 1
+ 2450 5
= 23256 1
= 23256 13
refl 23255
law 23259
subst 23258 3112 0 3147 23260
subst 23257 2 1 22885 23261
mulS 1 0
law 23263
subst 23254 23255 1 23262 23264
gen 23265
mp 54 23253 23266
intro 23267
* 0 198
= 23269 0
imp 49 23270
all 23271
* 0 0
= 23273 0
ind 49
mul0 0
law 23276
mp 23274 23275 23277
* 0 6
= 23279 1
+ 48 0
+ 3179 0
= 23282 1
add0 48
law 23284
subst 23283 48 0 2516 23285
mulS 0 1
law 23287
subst 23280 23281 0 23286 23288
intro 23289
gen 23290
mp 23272 23278 23291
mp 50 23268 23292
intro 23293
= 118 25
imp 23295 4919
= 133 8
imp 23297 9677
all 23298
spec 40 17 2516
spec 23299 5 23300
spec 23296 1 23301
= 140 1
= 22185 1
spec 14 5 3711
subst 23304 13 8 23305 2516
subst 23303 42 8 23306 22221
mp 36 23302 23307
intro 23308
gen 23309
gen 23310
gen 23311
mp 47 23294 23312
intro 23313
+ 17 198
= 23315 21889
imp 23316 37
imp 38 23317
all 23318
= 3718 3716
imp 23320 109
ind 38
subst 22865 3716 1 3722 2516
subst 1983 3718 1 23323 22144
intro 23324
mp 23321 23322 23325
= 22180 9
inj 25 8
law 23328
+ 117 6
= 23330 1
subst 23331 21889 9 21907 2516
= 1 23330
addS 17 1
law 23334
refl 23315
law 23336
subst 23333 23315 22180 23335 23337
subst 22183 23315 9 23332 23338
mp 23327 23329 23339
mp 36 2516 23340
intro 23341
intro 23342
gen 23343
mp 23319 23326 23344
gen 23345
gen 23346
mp 41 23314 23347
intro 23348
+ 117 18
= 23350 1
+ 22980 5
= 23352 1
+ 16860 1
+ 17 117
+ 23355 1
= 23356 17561
spec 16809 17 16810
spec 23357 1 23358
= 23352 13
spec 11639 5 11640
refl 19
law 23362
subst 23360 18 16860 23361 23363
subst 23353 23354 31 23359 23364
= 1 23352
+ 22980 1
= 23367 17560
spec 11689 5 11690
spec 23368 1 23369
subst 23366 19 20 23370 23363
subst 23351 19 31 23365 23371
gen 23372
gen 23373
gen 23374
mp 35 23349 23375
intro 23376
+ 17 13
+ 140 17
= 1 23379
spec 11689 1 11690
spec 16808 5 23381
refl 26
law 23383
subst 23380 26 23378 23382 23384
= 23350 118
refl 20
law 23387
subst 23386 8 13 17099 23388
subst 23351 23378 26 23385 23389
subst 23353 20 26 23390 23370
gen 23391
gen 23392
gen 23393
mp 30 23377 23394
intro 23395
+ 18 198
+ 17 21889
= 23397 23398
imp 21 23399
all 23400
+ 8 0
+ 5 3716
= 23402 23403
ind 21
+ 18 0
= 23406 1
= 18 25
= 1 3718
refl 3716
law 23410
subst 23409 3716 1 3722 23411
refl 8
law 23413
subst 23408 1 3716 23412 23414
add0 8
law 23416
subst 23407 8 23403 23415 23417
mp 23404 23405 23418
+ 22980 6
= 23420 1
s 19
s 23352
= 23423 1
s 20
s 23350
= 23426 1
+ 17 9
+ 117 21902
= 23429 118
refl 23428
law 23431
subst 23430 9 21889 21910 23432
= 1 23429
addS 17 8
law 23435
subst 23434 23428 23425 23436 23432
subst 23427 23428 23398 23433 23437
= 23423 198
refl 23422
law 23440
subst 23439 19 20 2516 23441
subst 23424 23425 23398 23438 23442
addS 18 1
law 23444
subst 23421 23422 23398 23443 23445
intro 23446
gen 23447
mp 23401 23419 23448
gen 23449
gen 23450
mp 24 23396 23451
intro 23452
= 21889 19324
imp 14 23454
all 23455
= 3716 2
ind 14
+ 0 5
= 1 23459
refl 2
law 23461
subst 23460 2 1 22885 23462
subst 22863 1 2 23463 3722
mp 23457 23458 23464
s 13
= 1 19327
spec 11 1 2516
spec 10 5 23468
subst 23467 19324 23466 23469 19374
= 21902 198
refl 9
law 23472
subst 23471 8 13 2516 23473
subst 21903 23466 19324 23470 23474
subst 22140 9 19324 23475 21907
intro 23476
gen 23477
mp 23456 23465 23478
gen 23479
mp 16 23453 23480
intro 23481
+ 6 198
s 21889
= 23483 23484
imp 10 23485
all 23486
+ 198 0
= 23488 3717
ind 10
+ 6 0
= 23491 1
subst 22084 1 3716 23412 22103
add0 198
law 23494
subst 23492 198 3717 23493 23495
mp 23489 23490 23496
+ 173 6
= 23498 1
s 7
s 19330
= 23501 1
s 9
s 21902
= 23504 198
refl 23503
law 23506
subst 23505 9 21889 21910 23507
= 23501 198
refl 23500
law 23510
subst 23509 7 9 2516 23511
subst 23502 23503 23484 23508 23512
addS 6 1
law 23514
subst 23499 23500 23484 23513 23515
intro 23516
gen 23517
mp 23487 23497 23518
gen 23519
mp 12 23482 23520
intro 23521
+ 0 198
= 23523 198
imp 3 23524
all 23525
+ 0 0
= 23527 0
ind 3
add0 0
law 23530
mp 23528 23529 23531
+ 0 6
= 23533 1
s 2
s 23459
= 23536 198
refl 23535
law 23538
subst 23537 2 1 2516 23539
addS 0 1
law 23541
subst 23534 23535 198 23540 23542
intro 23543
gen 23544
mp 23526 23532 23545
mp 4 23522 23546"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 * n4) = n1) → ((((∀ n5 : Nat, (((n0 * n5) = n3) → False)) → False) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((n0 * n1) = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = (n0 * n1)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n0 * n1) = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + (Nat.succ 0))))))) → ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((n0 * n1) = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n2) = (n0 * n1)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((((n0 * n1) = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n2) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n3) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n3)) → False)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (((n3 * n4) = n1) ∧ ((∃ n5 : Nat, ((n0 * n5) = n3)) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n3) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n3)) → False)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n4 * n5) = n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n1 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((n0 * n1) = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = (n0 * n1)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((n0 * n1) = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n2 = (n3 + (Nat.succ 0))))))) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((n0 * n1) = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n2) = (n0 * n1)))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((((n0 * n1) = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n2)) → False))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n3) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n3)) → False))))))) → (n2 = n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n2) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n2)) → False))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((n5 * n3) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n3)) → False))))))) → (n2 = n3))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))))))))) :=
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
