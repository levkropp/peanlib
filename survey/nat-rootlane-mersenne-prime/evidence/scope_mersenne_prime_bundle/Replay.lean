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
= 13 1
imp 108 9
= 24 49
imp 110 9
all 111
imp 112 9
v n8
* 5 114
s 115
+ 116 3
= 117 55
imp 118 9
all 119
imp 120 9
+ 60 115
= 39 122
imp 123 9
all 124
imp 125 9
imp 126 9
imp 121 127
imp 128 9
imp 48 129
imp 113 130
all 131
all 132
+ 75 3
v n5
s 135
* 136 5
s 137
= 134 138
imp 139 9
all 140
imp 141 9
* 3 138
+ 143 39
= 13 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
imp 151 9
imp 133 152
imp 153 9
imp 154 9
imp 22 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
all 161
imp 162 9
+ 1 3
= 164 13
imp 165 9
all 166
imp 167 9
= 164 5
imp 168 169
+ 13 3
= 171 1
imp 172 9
all 173
imp 174 9
= 3 0
imp 175 176
imp 177 9
imp 170 178
imp 179 9
= 4 5
imp 181 9
all 182
imp 183 9
* 5 3
= 185 13
imp 186 9
all 187
imp 188 9
= 3 1
imp 190 9
= 3 5
imp 191 192
imp 189 193
all 194
imp 195 9
imp 184 196
imp 197 9
= 32 2
= 4 32
imp 200 9
all 201
imp 202 9
= 185 39
imp 204 9
all 205
imp 206 9
= 3 32
imp 191 208
imp 207 209
all 210
imp 211 9
imp 203 212
imp 213 9
imp 214 9
imp 199 215
imp 216 9
imp 198 217
imp 180 218
imp 163 219
imp 109 220
all 221
all 222
all 223
all 224
* 5 2
s 226
+ 227 3
= 228 55
imp 229 9
all 230
imp 231 9
+ 60 226
= 39 233
imp 234 9
all 235
imp 236 9
imp 237 9
imp 232 238
imp 239 9
imp 48 240
imp 113 241
all 242
all 243
imp 244 152
imp 245 9
imp 246 9
imp 22 247
imp 248 9
imp 249 9
all 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 198 214
imp 180 256
imp 255 257
all 258
all 259
all 260
imp 261 9
imp 225 262
imp 263 9
imp 264 9
imp 107 265
imp 266 9"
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
= 59 0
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
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
v n5
* 5 257
s 258
+ 259 1
s 173
* 261 117
s 262
= 260 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 258
= 132 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 256 276
imp 241 277
all 278
all 279
imp 237 89
imp 280 281
imp 282 89
imp 283 89
imp 237 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
all 292
+ 51 1
= 294 6
imp 295 89
all 296
imp 297 89
all 298
= 294 17
imp 300 89
all 301
imp 302 89
= 294 5
imp 304 89
all 305
imp 306 89
= 294 69
imp 308 89
all 309
imp 310 89
imp 307 311
imp 303 312
all 313
all 314
* 117 1
= 316 17
imp 317 89
all 318
imp 319 89
= 316 69
imp 321 89
all 322
imp 323 89
imp 320 324
all 325
all 326
all 327
imp 178 113
all 329
all 330
= 25 69
imp 332 89
all 333
imp 334 89
imp 307 335
all 336
all 337
= 8 117
imp 339 89
all 340
imp 341 89
= 59 17
imp 343 89
all 344
imp 345 89
imp 342 346
imp 307 347
all 348
imp 126 89
imp 349 350
imp 351 89
imp 352 89
imp 307 353
imp 354 89
imp 355 89
all 356
imp 357 89
all 358
all 359
s 117
= 7 361
imp 362 89
all 363
imp 364 89
* 361 1
+ 366 5
= 367 17
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
* 243 1
+ 380 5
= 381 132
imp 382 89
all 383
imp 384 89
imp 385 89
imp 247 386
imp 387 89
imp 388 256
all 389
all 390
all 391
all 392
imp 256 89
all 394
imp 395 89
all 396
all 397
all 398
imp 307 202
all 400
* 5 5
* 5 402
s 403
= 58 404
imp 405 89
all 406
imp 407 89
imp 307 408
all 409
* 117 17
* 411 59
* 153 70
= 412 413
all 414
all 415
all 416
all 417
= 294 132
imp 419 89
all 420
imp 421 89
= 8 132
imp 423 89
all 424
imp 425 89
= 59 257
imp 427 89
all 428
imp 429 89
imp 426 430
imp 307 431
all 432
= 25 117
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
* 173 257
s 442
* 443 5
* 361 257
s 445
* 446 1
s 447
= 444 448
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 441 455
imp 437 456
imp 433 457
imp 422 458
all 459
all 460
all 461
all 462
s 70
* 5 464
+ 465 1
* 17 466
s 467
s 69
* 469 464
= 468 470
all 471
all 472
all 473
= 59 117
imp 475 89
all 476
imp 477 89
imp 209 478
imp 307 479
all 480
= 7 117
imp 482 89
all 483
imp 484 89
* 6 132
s 486
* 487 1
* 361 132
s 489
* 490 17
s 491
= 488 492
imp 493 89
all 494
imp 495 89
imp 485 496
all 497
imp 498 89
all 499
imp 500 89
imp 481 501
imp 303 502
all 503
all 504
s 366
+ 411 5
* 506 507
+ 17 508
* 1 507
+ 510 17
* 511 361
+ 512 5
= 509 513
all 514
all 515
all 516
all 517
= 174 490
imp 519 89
all 520
imp 521 89
* 1 490
+ 523 17
= 257 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 522 529
imp 530 89
* 490 1
= 532 5
imp 533 89
all 534
imp 535 89
+ 257 5
= 537 524
imp 538 89
all 539
imp 540 89
imp 541 89
imp 522 542
imp 543 89
imp 536 544
imp 531 545
all 546
all 547
all 548
all 549
all 550
= 294 117
imp 552 89
all 553
imp 554 89
= 59 132
imp 556 89
all 557
imp 558 89
imp 342 559
imp 307 560
all 561
= 5 524
imp 563 89
all 564
imp 565 89
imp 566 89
imp 522 567
imp 568 89
= 174 257
imp 570 89
all 571
imp 572 89
v n6
* 173 574
s 575
= 7 576
imp 577 89
all 578
imp 579 89
v n7
* 1 576
+ 582 5
= 581 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 580 588
imp 589 89
= 117 583
imp 591 89
all 592
imp 593 89
imp 594 89
imp 580 595
imp 596 89
imp 590 597
imp 573 598
all 599
all 600
imp 601 89
imp 569 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 342 607
imp 562 608
imp 555 609
all 610
all 611
all 612
all 613
imp 256 426
all 615
all 616
all 617
all 618
imp 205 441
all 620
all 621
s 132
+ 623 1
s 257
= 624 625
imp 626 89
all 627
imp 628 89
* 623 5
+ 630 117
= 631 257
* 623 1
+ 633 17
= 634 257
imp 635 209
imp 632 636
imp 629 637
all 638
all 639
all 640
all 641
all 642
all 643
= 174 361
imp 645 89
all 646
imp 647 89
+ 366 17
= 649 132
imp 650 89
all 651
imp 652 89
imp 653 89
imp 648 654
imp 655 89
= 367 132
imp 657 89
all 658
imp 659 89
imp 660 89
imp 365 661
imp 662 89
imp 663 109
imp 656 664
all 665
all 666
all 667
all 668
imp 256 388
all 670
all 671
all 672
all 673
= 7 490
imp 675 89
all 676
imp 677 89
+ 523 5
= 257 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
imp 686 109
imp 531 687
all 688
all 689
all 690
all 691
all 692
= 133 5
imp 694 89
all 695
imp 696 89
* 173 132
s 698
= 7 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 5
= 117 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
imp 590 712
imp 573 713
all 714
all 715
imp 716 89
all 717
imp 718 89
imp 697 719
imp 349 720
imp 307 721
all 722
all 723
all 724
all 725
+ 361 1
s 630
= 727 728
imp 729 89
all 730
imp 731 89
* 1 728
+ 733 117
= 17 734
imp 735 89
all 736
imp 737 89
imp 738 89
imp 732 739
imp 740 89
= 174 574
imp 742 89
all 743
imp 744 89
* 173 581
s 746
= 7 747
imp 748 89
all 749
imp 750 89
v n8
* 1 747
+ 753 5
= 752 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 751 759
imp 760 89
imp 761 256
imp 745 762
all 763
all 764
imp 765 89
imp 741 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
all 774
all 775
all 776
all 777
* 173 752
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n9
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 590
imp 573 795
all 796
all 797
= 174 117
imp 799 89
all 800
imp 801 89
= 257 705
imp 803 89
all 804
imp 805 89
imp 806 89
imp 703 807
imp 808 89
imp 809 590
imp 802 810
imp 798 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
* 5 581
s 820
+ 821 1
= 822 263
imp 823 89
all 824
imp 825 89
+ 268 820
= 132 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 826 832
imp 833 89
imp 256 834
imp 745 835
all 836
all 837
imp 741 89
imp 838 839
imp 840 89
imp 841 89
imp 237 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
s 574
= 174 851
imp 852 89
all 853
imp 854 89
imp 855 835
all 856
all 857
* 117 257
s 859
+ 860 1
s 623
* 862 5
s 863
= 861 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 859
= 17 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
imp 877 89
imp 858 878
imp 879 89
imp 880 89
imp 237 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 850 889
all 890
all 891
all 892
imp 850 89
all 894
imp 895 89
all 896
all 897
imp 437 206
imp 122 196
imp 900 89
imp 899 901
imp 902 89
imp 903 89
all 904
imp 905 89
all 906
all 907
= 624 117
imp 909 89
all 910
imp 911 89
s 151
+ 913 1
= 914 153
imp 915 89
all 916
imp 917 89
imp 113 918
imp 303 919
imp 912 920
all 921
all 922
all 923
all 924
* 5 574
s 926
+ 927 1
= 928 263
imp 929 89
all 930
imp 931 89
+ 268 926
= 132 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 932 938
imp 939 89
imp 256 940
imp 241 941
all 942
all 943
= 727 224
imp 945 89
all 946
imp 947 89
+ 229 117
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 948 954
imp 955 89
imp 956 89
imp 944 957
imp 958 89
imp 959 89
imp 237 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
= 1 51
imp 968 969
all 970
all 971
= 727 864
imp 973 89
all 974
imp 975 89
+ 869 117
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 976 982
imp 983 89
imp 984 89
imp 858 985
imp 986 89
imp 987 89
imp 237 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
= 174 581
imp 997 89
all 998
imp 999 89
* 5 752
s 1001
+ 1002 1
= 1003 263
imp 1004 89
all 1005
imp 1006 89
+ 268 1001
= 132 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1007 1013
imp 1014 89
imp 256 1015
imp 1000 1016
all 1017
all 1018
* 625 5
s 1020
= 727 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 117
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
imp 1034 89
imp 1019 1035
imp 1036 89
imp 1037 89
imp 237 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
* 1 117
= 5 1047
imp 1048 89
imp 1046 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 996 1054
all 1055
all 1056
all 1057
imp 850 307
all 1059
all 1060
imp 307 1061
all 1062
= 70 5
imp 1064 89
all 1065
imp 1066 89
imp 197 113
imp 1067 1068
all 1069
all 1070
= 624 1021
imp 1072 89
all 1073
imp 1074 89
+ 1026 132
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
imp 1083 89
imp 1019 1084
imp 1085 89
imp 1086 89
imp 237 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1046 109
imp 1095 1096
all 1097
all 1098
all 1099
all 1100
* 5 785
s 1102
+ 1103 1
= 1104 263
imp 1105 89
all 1106
imp 1107 89
+ 268 1102
= 132 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1108 1114
imp 1115 89
imp 256 1116
imp 745 1117
all 1118
all 1119
imp 1120 839
imp 1121 89
imp 1122 89
imp 237 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
+ 752 574
= 174 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 1117
all 1137
all 1138
* 257 117
s 1140
+ 1141 1
+ 574 132
s 1143
* 1144 5
s 1145
= 1142 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 1140
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
imp 1159 89
imp 1139 1160
imp 1161 89
imp 1162 89
imp 237 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1131 1171
all 1172
all 1173
imp 850 1174
all 1175
all 1176
all 1177
= 174 752
imp 1179 89
all 1180
imp 1181 89
imp 1182 1117
all 1183
all 1184
* 851 5
s 1186
= 624 1187
imp 1188 89
all 1189
imp 1190 89
* 1 1187
+ 1192 132
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1191 1198
imp 1199 89
imp 1200 89
imp 1185 1201
imp 1202 89
imp 1203 89
imp 237 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1000 1117
all 1213
all 1214
imp 1215 1035
imp 1216 89
imp 1217 89
imp 237 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 1067
imp 1212 1227
imp 137 1228
all 1229
all 1230
all 1231
all 1232
all 1233
= 294 257
imp 1235 89
all 1236
imp 1237 89
imp 1226 113
imp 1212 1239
imp 137 1240
imp 1238 1241
all 1242
all 1243
all 1244
all 1245
all 1246
= 222 257
imp 1248 89
all 1249
imp 1250 89
imp 1226 191
imp 1212 1252
imp 912 1253
imp 1251 1254
all 1255
all 1256
all 1257
all 1258
all 1259
= 222 0
imp 1261 89
all 1262
imp 1263 89
imp 969 89
imp 1265 196
imp 92 1266
all 1267
imp 1268 89
imp 1264 1269
imp 1270 89
imp 1271 89
* 5 0
s 1273
+ 1274 1
= 1275 263
imp 1276 89
all 1277
imp 1278 89
+ 268 1273
= 132 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1279 1285
imp 1286 89
imp 256 1287
imp 855 1288
all 1289
all 1290
imp 1291 985
imp 1292 89
imp 1293 89
imp 237 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 196
all 1303
all 1304
* 5 51
s 1306
+ 1307 1
= 1308 263
imp 1309 89
all 1310
imp 1311 89
+ 268 1306
= 132 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1312 1318
imp 1319 89
imp 256 1320
imp 573 1321
all 1322
all 1323
* 361 5
s 1325
= 222 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 51
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
imp 1339 89
imp 1324 1340
imp 1341 89
imp 1342 89
imp 237 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
all 1351
= 174 51
imp 1353 89
all 1354
imp 1355 89
imp 1356 277
all 1357
all 1358
* 221 5
s 1360
= 727 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 117
= 17 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
imp 1374 89
imp 1359 1375
imp 1376 89
imp 1377 89
imp 237 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
all 1386
= 222 5
imp 1388 89
all 1389
imp 1390 89
= 1 5
imp 1265 1392
imp 346 1393
all 1394
imp 1395 89
imp 1391 1396
imp 1397 89
imp 1398 1395
all 1399
imp 1215 1084
imp 1401 89
imp 1402 89
imp 237 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1046 113
imp 1411 1412
all 1413
all 1414
all 1415
imp 113 1416
all 1417
all 1418
= 8 0
imp 1420 89
all 1421
imp 1422 89
imp 1423 196
all 1424
= 316 18
imp 1426 89
all 1427
imp 1428 89
= 316 5
imp 1430 89
all 1431
imp 1432 89
imp 1429 1433
imp 320 1434
all 1435
all 1436
all 1437
imp 1429 320
imp 1433 1439
all 1440
all 1441
all 1442
+ 17 153
+ 0 316
= 1444 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 1067
all 1453
all 1454
+ 17 132
* 257 5
+ 1456 1457
+ 17 117
* 257 1
+ 1459 1460
= 1458 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
+ 132 1457
+ 117 1460
= 1469 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1468 1477
all 1478
all 1479
all 1480
all 1481
* 132 5
+ 117 1483
* 132 1
+ 17 1485
= 1484 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
+ 17 1483
+ 117 1485
= 1494 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1493 1502
all 1503
all 1504
all 1505
imp 1477 1468
all 1507
all 1508
all 1509
all 1510
imp 1067 1452
all 1512
all 1513
+ 117 17
+ 1515 1485
= 1484 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 1433
imp 1433 1523
imp 1525 89
imp 1524 1526
imp 1527 89
all 1528
all 1529
all 1530
imp 122 110
imp 437 196
imp 1533 89
imp 1532 1534
imp 1535 89
= 1485 5
imp 1537 89
all 1538
imp 1539 89
imp 1536 1540
all 1541
imp 1493 1542
all 1543
all 1544
all 1545
+ 17 316
= 1444 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
all 1554
all 1555
+ 117 1457
+ 17 1460
= 1557 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
= 1469 1558
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1565 1572
imp 1477 1573
all 1574
all 1575
all 1576
all 1577
+ 151 1457
+ 411 1460
= 1579 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1477 1587
all 1588
all 1589
all 1590
all 1591
* 17 132
+ 1593 1457
* 17 117
+ 1595 1460
= 1594 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1477 1603
all 1604
all 1605
all 1606
all 1607
* 574 5
+ 257 1609
* 574 1
+ 132 1611
= 1610 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
+ 117 1609
+ 17 1611
= 1620 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 1140 1609
+ 151 1611
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
imp 1619 1638
all 1639
all 1640
all 1641
all 1642
all 1643
* 581 5
+ 117 1645
* 581 1
+ 17 1647
= 1646 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1046 1655
imp 1411 1656
all 1657
all 1658
all 1659
imp 1493 1660
all 1661
all 1662
all 1663
+ 132 69
+ 117 70
= 1665 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 903 1673
all 1674
imp 209 1675
all 1676
all 1677
+ 574 1
= 1679 581
imp 1680 89
all 1681
imp 1682 89
+ 257 117
= 1684 574
imp 1683 1685
+ 581 1
= 1687 574
imp 1688 89
all 1689
imp 1690 89
= 117 0
imp 1691 1692
imp 1693 89
imp 1686 1694
imp 1695 89
= 174 785
imp 1697 89
all 1698
imp 1699 89
v n11
* 5 1701
s 1702
+ 1703 1
= 1704 263
imp 1705 89
all 1706
imp 1707 89
+ 268 1702
= 132 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1708 1714
imp 1715 89
imp 256 1716
imp 1700 1717
all 1718
all 1719
+ 625 1
s 581
* 1722 5
s 1723
= 1721 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 257
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1720 1738
imp 1739 89
imp 1740 89
imp 237 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
v n10
* 5 1750
s 1751
+ 1752 1
= 1753 263
imp 1754 89
all 1755
imp 1756 89
+ 268 1751
= 132 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1757 1763
imp 1764 89
imp 256 1765
imp 1700 1766
all 1767
all 1768
= 624 1724
imp 1770 89
all 1771
imp 1772 89
+ 1729 132
= 17 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1773 1779
imp 1780 89
imp 1781 89
imp 1769 1782
imp 1783 89
imp 1784 89
imp 237 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 903 1540
imp 1793 1794
imp 1749 1795
imp 1696 1796
all 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
+ 51 17
= 1805 132
imp 1238 1806
+ 257 1
= 1808 51
imp 1809 89
all 1810
imp 1811 89
= 17 0
imp 1812 1813
imp 1814 89
imp 1807 1815
imp 1816 89
imp 303 304
= 25 51
imp 1819 89
all 1820
imp 1821 89
imp 1822 196
imp 1823 89
imp 1818 1824
imp 1825 89
imp 1826 1433
imp 1212 1827
imp 1817 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 191 89
imp 1835 209
all 1836
all 1837
= 117 17
imp 109 1839
imp 1226 1840
imp 1212 1841
imp 1251 1842
all 1843
all 1844
all 1845
all 1846
all 1847
* 752 574
= 174 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 1117
all 1854
all 1855
* 574 132
s 1857
* 1858 5
s 1859
= 727 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 117
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
imp 1856 1874
imp 1875 89
imp 1876 89
imp 237 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 850 1885
all 1886
all 1887
imp 850 1888
all 1889
all 1890
all 1891
= 1485 117
imp 1893 89
all 1894
imp 1895 89
v n14
= 174 1897
imp 1898 89
all 1899
imp 1900 89
v n12
* 5 1902
s 1903
+ 1904 1
= 1905 263
imp 1906 89
all 1907
imp 1908 89
+ 268 1903
= 132 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 256 1917
imp 1901 1918
all 1919
all 1920
s 752
+ 1922 1
s 1902
* 1924 5
s 1925
= 1923 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 752
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 89
imp 1921 1940
imp 1941 89
imp 1942 89
imp 237 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1901 1717
all 1952
all 1953
+ 1722 1
= 1955 1926
imp 1956 89
all 1957
imp 1958 89
+ 1931 581
= 17 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1959 1965
imp 1966 89
imp 1967 89
imp 1954 1968
imp 1969 89
imp 1970 89
imp 237 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
= 1808 574
imp 1980 89
all 1981
imp 1982 89
+ 132 117
= 1984 257
imp 1983 1985
= 1679 257
imp 1987 89
all 1988
imp 1989 89
imp 1990 1692
imp 1991 89
imp 1986 1992
imp 1993 89
v n13
= 174 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 1918
all 2000
all 2001
s 1701
* 2003 5
s 2004
= 1721 2005
imp 2006 89
all 2007
imp 2008 89
* 1 2005
+ 2010 257
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2009 2016
imp 2017 89
imp 2018 89
imp 2002 2019
imp 2020 89
imp 2021 89
imp 237 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 1999 1717
all 2031
all 2032
= 624 2005
imp 2034 89
all 2035
imp 2036 89
+ 2010 132
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 2045 89
imp 2033 2046
imp 2047 89
imp 2048 89
imp 237 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 1794
imp 2030 2058
imp 1994 2059
imp 1979 2060
imp 1951 2061
all 2062
all 2063
all 2064
all 2065
all 2066
all 2067
imp 1896 2068
all 2069
all 2070
all 2071
all 2072
= 174 1701
imp 2074 89
all 2075
imp 2076 89
imp 2077 1117
all 2078
all 2079
+ 851 1
s 785
* 2082 5
s 2083
= 2081 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 574
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 2097 89
imp 2080 2098
imp 2099 89
imp 2100 89
imp 237 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
= 1805 117
imp 422 2110
= 133 51
imp 2112 89
all 2113
imp 2114 89
imp 2115 1813
imp 2116 89
imp 2111 2117
imp 2118 89
= 174 1750
imp 2120 89
all 2121
imp 2122 89
imp 2123 1117
all 2124
all 2125
* 1922 5
s 2127
= 624 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 132
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
imp 2141 89
imp 2126 2142
imp 2143 89
imp 2144 89
imp 237 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 1827
imp 2119 2154
imp 2109 2155
all 2156
all 2157
all 2158
all 2159
imp 320 2160
all 2161
all 2162
all 2163
= 48 5
imp 2165 89
all 2166
imp 2167 89
imp 2168 196
all 2169
= 17 51
imp 2171 89
= 117 221
= 222 117
imp 2174 89
all 2175
imp 2176 89
= 1 117
imp 1265 2178
imp 559 2179
all 2180
imp 2181 89
imp 2177 2182
imp 2183 89
imp 2184 89
imp 2173 2185
imp 2186 89
imp 1398 2187
imp 1826 2188
imp 1095 2189
imp 2172 2190
all 2191
all 2192
all 2193
all 2194
= 222 51
imp 2196 89
all 2197
imp 2198 89
= 59 51
imp 2200 89
all 2201
imp 2202 89
imp 1265 969
imp 2203 2204
all 2205
imp 2206 89
imp 2199 2207
imp 2208 89
imp 2209 89
* 5 221
s 2211
+ 2212 1
= 2213 263
imp 2214 89
all 2215
imp 2216 89
+ 268 2211
= 132 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2217 2223
imp 2224 89
imp 256 2225
imp 1000 2226
all 2227
all 2228
imp 2229 1084
imp 2230 89
imp 2231 89
imp 237 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 1398 2184
imp 1826 2241
imp 2240 2242
all 2243
all 2244
all 2245
imp 2246 89
imp 2195 2247
imp 2248 89
hyp
mp 898 2250 2250
mp 2195 2250 2250
mp 2246 2252 2250
intro 2253
mp 2249 2251 2254
intro 2255
intro 2256
= 221 221
imp 2258 2185
= 117 51
imp 2260 89
imp 1182 2226
all 2262
all 2263
= 1721 1187
imp 2265 89
all 2266
imp 2267 89
+ 1192 257
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2268 2274
imp 2275 89
imp 2276 89
imp 2264 2277
imp 2278 89
imp 2279 89
imp 237 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 555 300
= 118 51
imp 2290 89
all 2291
imp 2292 89
imp 2293 196
imp 2294 89
imp 2289 2295
imp 2296 89
= 222 132
imp 2298 89
all 2299
imp 2300 89
= 1 132
imp 1265 2302
imp 430 2303
all 2304
imp 2305 89
imp 2301 2306
imp 2307 89
imp 2308 89
imp 2258 2309
imp 2310 89
imp 1398 2311
imp 2297 2312
imp 2288 2313
imp 2261 2314
= 132 51
imp 2316 89
imp 1700 2226
all 2318
all 2319
imp 2320 1782
imp 2321 89
imp 2322 89
imp 237 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
= 59 574
imp 2332 89
all 2333
imp 2334 89
= 1 257
imp 1265 2336
imp 2335 2337
all 2338
imp 2339 89
imp 1251 2340
imp 2341 89
imp 2342 89
imp 2258 2343
imp 2344 89
imp 1398 2345
imp 1826 2346
imp 2331 2347
imp 2317 2348
all 2349
imp 2259 89
imp 1398 2351
imp 1826 2352
imp 2240 2353
imp 2172 2354
all 2355
all 2356
spec 2194 221 2250
spec 2357 17 2358
spec 2350 5 2359
spec 2315 1 2360
+ 51 51
= 294 2362
+ 1 51
= 13 2364
= 5 51
imp 2365 2366
spec 46 1 2250
spec 45 51 2368
spec 2367 51 2369
+ 51 5
= 2371 1
= 17 1
= 1 2362
= 2362 1
+ 51 0
s 2376
= 2377 198
add0 51
law 2379
refl 2377
law 2381
subst 2378 2376 51 2380 2382
addS 51 0
law 2384
subst 2375 2377 221 2383 2385
refl 2362
law 2387
subst 2374 2362 221 2386 2388
imp 1356 2226
all 2390
all 2391
s 221
+ 2393 1
= 2394 1361
imp 2395 89
all 2396
imp 2397 89
+ 1366 221
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2398 2404
imp 2405 89
imp 2406 89
imp 2392 2407
imp 2408 89
imp 2409 89
imp 237 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
= 624 1361
imp 2419 89
all 2420
imp 2421 89
+ 1366 132
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 2392 2431
imp 2432 89
imp 2433 89
imp 237 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
= 1721 1361
imp 2443 89
all 2444
imp 2445 89
+ 1366 257
= 17 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 89
imp 2392 2455
imp 2456 89
imp 2457 89
imp 237 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2392 1375
imp 2467 89
imp 2468 89
imp 237 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 2373
imp 2466 2478
imp 2477 109
imp 2442 2480
all 2481
imp 2229 1035
imp 2483 89
imp 2484 89
imp 237 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 109
imp 2240 2494
all 2495
all 2496
spec 1100 221 2250
spec 2497 51 2498
spec 2482 5 2499
spec 2479 221 2500
imp 573 2226
all 2502
all 2503
= 1721 1326
imp 2505 89
all 2506
imp 2507 89
+ 1331 257
= 17 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 2516 89
imp 2504 2517
imp 2518 89
imp 2519 89
imp 237 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
subst 2528 17 51 2250 2250
mp 2442 2501 2529
spec 1386 221 2250
mp 2418 2530 2531
subst 2373 221 2362 2389 2532
mp 1818 2250 2250
intro 2534
intro 2535
mp 1825 2250 2536
intro 2537
dne 2538
= 294 51
imp 2540 89
all 2541
imp 2542 89
imp 307 307
imp 2543 2544
imp 113 307
imp 303 2546
all 2547
spec 130 51 2250
spec 2548 51 2549
spec 2545 5 2550
= 51 51
= 51 1
imp 2553 307
spec 115 51 2250
spec 2554 51 2555
refl 51
law 2557
mp 2552 2556 2558
mp 2543 2551 2559
= 222 17
imp 2561 89
all 2562
imp 2563 89
= 294 221
imp 2565 89
all 2566
imp 2567 89
imp 1391 307
imp 2568 2569
spec 2548 221 2549
spec 2570 5 2571
spec 107 51 2250
mp 2568 2572 2573
= 221 5
= 221 1
imp 2576 1391
spec 115 221 2250
spec 2577 5 2578
= 1 17
refl 5
law 2581
subst 2580 5 221 2532 2582
mp 2575 2579 2583
mp 2564 2574 2584
mp 303 2560 2585
mp 303 2539 2586
subst 2372 5 2362 2533 2587
mp 2363 2370 2588
subst 1398 1 51 2589 2250
mp 2209 2250 2590
intro 2591
mp 2172 2361 2592
mp 2240 2593 2250
mp 1826 2594 2250
mp 1398 2595 2250
mp 2184 2250 2250
intro 2597
intro 2598
mp 2259 2596 2599
intro 2600
dne 2601
intro 2602
intro 2603
intro 2604
gen 2605
gen 2606
gen 2607
mp 2246 2257 2608
intro 2609
spec 186 51 2250
mp 2199 2250 2250
intro 2612
intro 2613
mp 2208 2250 2614
intro 2615
dne 2616
mp 2199 2611 2617
intro 2618
mp 2210 2610 2619
intro 2620
imp 1238 419
imp 1812 196
imp 2623 89
imp 2622 2624
imp 2625 89
imp 2626 89
all 2627
= 25 574
imp 2629 89
all 2630
imp 2631 89
= 8 257
imp 2632 2633
= 1679 17
imp 2635 89
all 2636
imp 2637 89
imp 2638 196
imp 2639 89
imp 2634 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
spec 907 117 2250
spec 2645 51 2646
= 132 221
= 132 17
= 1721 117
imp 2650 89
all 2651
imp 2652 89
= 2081 5
imp 2654 89
all 2655
imp 2656 89
= 257 1
imp 2658 89
imp 2657 2659
spec 194 132 2250
spec 2660 17 2661
imp 1185 2277
imp 2663 89
imp 2664 89
imp 237 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 1356 1117
all 2674
all 2675
= 1955 1361
imp 2677 89
all 2678
imp 2679 89
+ 1366 581
= 17 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2687 89
imp 2688 89
imp 2676 2689
imp 2690 89
imp 2691 89
imp 237 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
= 222 574
imp 2701 89
all 2702
imp 2703 89
imp 1356 1766
all 2705
all 2706
= 1923 1361
imp 2708 89
all 2709
imp 2710 89
+ 1366 752
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 2707 2720
imp 2721 89
imp 2722 89
imp 237 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
= 727 1724
imp 2732 89
all 2733
imp 2734 89
+ 1729 117
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 2743 89
imp 1769 2744
imp 2745 89
imp 2746 89
imp 237 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 2657
imp 2731 2756
imp 1251 2757
imp 2704 2758
= 222 581
imp 2760 89
all 2761
imp 2762 89
imp 1356 1717
all 2764
all 2765
imp 2766 2431
imp 2767 89
imp 2768 89
imp 237 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2123 1717
all 2778
all 2779
= 727 2128
imp 2781 89
all 2782
imp 2783 89
+ 2133 117
= 17 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2784 2790
imp 2791 89
imp 2792 89
imp 2780 2793
imp 2794 89
imp 2795 89
imp 237 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 191
imp 2777 2805
imp 2704 2806
imp 2763 2807
all 2808
= 222 752
imp 2810 89
all 2811
imp 2812 89
imp 1356 1918
all 2814
all 2815
imp 2816 2431
imp 2817 89
imp 2818 89
imp 237 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 1000 1918
all 2828
all 2829
imp 2830 1035
imp 2831 89
imp 2832 89
imp 237 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 191
imp 2827 2842
imp 2177 2843
imp 2813 2844
all 2845
all 2846
= 222 785
imp 2848 89
all 2849
imp 2850 89
* 5 1995
s 2852
+ 2853 1
= 2854 263
imp 2855 89
all 2856
imp 2857 89
+ 268 2852
= 132 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 256 2866
imp 1182 2867
all 2868
all 2869
imp 2870 1201
imp 2871 89
imp 2872 89
imp 237 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 1000 2867
all 2882
all 2883
imp 2884 1035
imp 2885 89
imp 2886 89
imp 237 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 191
imp 2881 2896
imp 912 2897
imp 2851 2898
all 2899
all 2900
all 2901
spec 1259 132 2250
spec 2902 51 2903
spec 2847 117 2904
spec 2809 132 2905
spec 2759 17 2906
= 51 132
imp 2908 89
imp 2553 89
imp 2910 1391
imp 307 2911
spec 215 51 2250
spec 2912 132 2913
= 0 132
imp 2915 89
= 2 257
imp 2917 89
all 2918
imp 2919 89
= 0 1
imp 2921 89
imp 2922 307
imp 102 2923
spec 215 0 2250
spec 2924 132 2925
spec 102 132 2250
mp 2920 2926 2927
= 132 0
= 132 198
imp 2930 89
all 2931
spec 400 117 2250
= 0 117
imp 2934 89
= 2 132
imp 2936 89
all 2937
imp 2938 89
spec 2924 117 2925
spec 102 117 2250
mp 2939 2940 2941
= 2371 17
imp 555 2943
= 5 0
imp 2293 2945
imp 2946 89
imp 2944 2947
mp 2946 2250 2250
intro 2949
intro 2950
mp 2948 2250 2951
intro 2952
dne 2953
= 117 1
imp 2955 697
spec 115 17 2250
spec 2956 51 2957
imp 241 1117
all 2959
all 2960
= 1721 224
imp 2962 89
all 2963
imp 2964 89
+ 229 257
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2973 89
imp 2961 2974
imp 2975 89
imp 2976 89
imp 237 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 241 1766
all 2986
all 2987
imp 2988 957
imp 2989 89
imp 2990 89
imp 237 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 969
spec 971 132 2250
spec 3000 17 3001
imp 573 1766
all 3003
all 3004
= 2081 1326
imp 3006 89
all 3007
imp 3008 89
+ 1331 574
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 3017 89
imp 3005 3018
imp 3019 89
imp 3020 89
imp 237 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
subst 3029 117 0 2250 2250
mp 2985 3002 3030
mp 2171 2958 3031
mp 2293 2954 3032
subst 1398 5 0 3033 2250
mp 1271 2250 3034
intro 3035
refl 0
law 3037
subst 196 0 117 2250 3038
mp 1692 3036 3039
intro 3040
mp 2935 2942 3041
mp 422 2933 3042
mp 2116 2250 2250
intro 3044
intro 3045
mp 2118 2250 3046
intro 3047
dne 3048
= 2 51
imp 3050 89
all 3051
imp 3052 89
= 133 0
imp 3054 89
all 3055
imp 3056 89
= 1808 0
imp 3058 89
all 3059
imp 3060 89
= 1808 5
imp 3062 89
all 3063
imp 3064 89
imp 102 3065
imp 3061 3066
= 1679 5
imp 3068 89
all 3069
imp 3070 89
imp 113 3071
imp 2638 3072
all 3073
spec 130 117 2250
spec 3074 0 3075
spec 3067 51 3076
= 132 1
imp 3078 3065
spec 115 117 2250
spec 3079 0 3080
= 174 625
imp 3082 89
all 3083
imp 3084 89
imp 3085 1288
all 3086
all 3087
s 361
* 3089 5
s 3090
= 2081 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 574
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3104 89
imp 3088 3105
imp 3106 89
imp 3107 89
imp 237 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
spec 1304 1 2250
spec 1303 117 3117
imp 573 1288
all 3119
all 3120
= 1955 1326
imp 3122 89
all 3123
imp 3124 89
+ 1331 581
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 89
imp 3121 3134
imp 3135 89
imp 3136 89
imp 237 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 2123 277
all 3146
all 3147
= 1955 2128
imp 3149 89
all 3150
imp 3151 89
+ 2133 581
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3152 3158
imp 3159 89
imp 3160 89
imp 3148 3161
imp 3162 89
imp 3163 89
imp 237 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
subst 3172 257 0 2250 2250
subst 3145 132 198 2250 3173
mp 3116 3118 3174
mp 1692 3081 3175
mp 3057 3077 3176
spec 102 51 2250
mp 3053 3177 3178
mp 2115 3049 3179
subst 1398 17 0 3180 2250
mp 1271 2250 3181
mp 89 2250 3182
intro 3183
gen 3184
mp 2932 3043 3185
intro 3186
dne 3187
intro 3188
subst 196 0 132 2250 3038
mp 2929 3189 3190
intro 3191
mp 2916 2928 3192
mp 1238 2914 3193
imp 1182 1321
all 3195
all 3196
= 222 1187
imp 3198 89
all 3199
imp 3200 89
+ 1192 51
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3201 3207
imp 3208 89
imp 3209 89
imp 3197 3210
imp 3211 89
imp 3212 89
imp 237 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3197 2277
imp 3222 89
imp 3223 89
imp 237 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 1700 1321
all 3233
all 3234
= 2081 1724
imp 3236 89
all 3237
imp 3238 89
+ 1729 574
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3239 3245
imp 3246 89
imp 3247 89
imp 3235 3248
imp 3249 89
imp 3250 89
imp 237 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3235 2744
imp 3260 89
imp 3261 89
imp 237 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 2955
imp 3259 3271
imp 2123 1321
all 3273
all 3274
imp 3275 2142
imp 3276 89
imp 3277 89
imp 237 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3275 2793
imp 3287 89
imp 3288 89
imp 237 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 109
imp 3286 3298
all 3299
imp 1000 1321
all 3301
all 3302
imp 3303 1084
imp 3304 89
imp 3305 89
imp 237 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3303 1035
imp 3315 89
imp 3316 89
imp 237 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 109
imp 3314 3326
all 3327
all 3328
spec 1100 51 2250
spec 3329 117 3330
spec 3300 17 3331
spec 3272 51 3332
imp 1700 277
all 3334
all 3335
imp 3336 3248
imp 3337 89
imp 3338 89
imp 237 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
subst 3347 132 51 2250 2250
mp 3232 3333 3348
spec 1351 117 2250
mp 3221 3349 3350
mp 2171 2958 3351
mp 2293 2954 3352
subst 1398 5 0 3353 2250
mp 1271 2250 3354
intro 3355
subst 969 51 132 2250 2558
mp 2316 3356 3357
intro 3358
mp 2909 3194 3359
mp 1251 2907 3360
= 51 117
imp 3362 89
spec 2912 117 2913
mp 422 3364 3042
subst 969 51 117 2250 2558
mp 2260 2250 3366
intro 3367
mp 3363 3365 3368
mp 2301 3361 3369
spec 1386 132 2250
mp 2700 3370 3371
mp 2673 3372 2250
mp 2653 2662 3373
mp 2944 2250 2250
intro 3375
intro 3376
mp 2948 2250 3377
intro 3378
dne 3379
imp 2755 307
imp 745 1717
all 3382
all 3383
imp 3384 839
imp 3385 89
imp 3386 89
imp 237 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 307
all 3396
spec 1062 132 2250
spec 2570 132 2571
mp 2568 3399 2573
mp 1251 3400 3360
mp 1238 3398 3401
spec 3397 117 3402
spec 3381 17 3403
mp 2673 3404 2250
mp 555 3380 3405
= 2371 294
imp 1265 2580
imp 478 3408
all 3409
imp 3410 89
imp 2564 3411
imp 3412 89
spec 1399 5 2250
mp 3413 3414 2250
spec 3409 1 3415
imp 2948 89
= 294 574
imp 3418 89
all 3419
imp 3420 89
= 2371 257
imp 3421 3422
= 1679 51
imp 3424 89
all 3425
imp 3426 89
imp 3427 2945
imp 3428 89
imp 3423 3429
imp 3430 89
imp 1769 3248
imp 3432 89
imp 3433 89
imp 237 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 422 552
imp 2115 196
imp 3444 89
imp 3443 3445
imp 3446 89
imp 3447 1067
imp 3442 3448
imp 3431 3449
= 294 581
imp 3451 89
all 3452
imp 3453 89
= 1805 574
imp 3454 3455
= 1687 51
imp 3457 89
all 3458
imp 3459 89
imp 3460 1813
imp 3461 89
imp 3456 3462
imp 3463 89
imp 2780 2142
imp 3465 89
imp 3466 89
imp 237 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 1827
imp 3464 3476
all 3477
= 294 752
imp 3479 89
all 3480
imp 3481 89
= 1805 581
imp 3482 3483
+ 752 1
= 3485 51
imp 3486 89
all 3487
imp 3488 89
imp 3489 1813
imp 3490 89
imp 3484 3491
imp 3492 89
imp 2077 1918
all 3494
all 3495
= 624 2084
imp 3497 89
all 3498
imp 3499 89
+ 2089 132
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
imp 3508 89
imp 3496 3509
imp 3510 89
imp 3511 89
imp 237 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 1827
imp 3493 3521
all 3522
all 3523
= 294 785
imp 3525 89
all 3526
imp 3527 89
= 1805 752
imp 3528 3529
+ 785 1
= 3531 51
imp 3532 89
all 3533
imp 3534 89
imp 3535 1813
imp 3536 89
imp 3530 3537
imp 3538 89
imp 2881 1827
imp 3539 3540
all 3541
all 3542
all 3543
spec 1833 132 2250
spec 3544 117 3545
spec 3524 1 3546
spec 3478 17 3547
spec 3450 5 3548
mp 2626 3549 2250
mp 2673 3550 2250
mp 3417 3551 2250
mp 346 3416 3552
mp 1265 3553 2250
refl 294
law 3555
subst 3407 1 5 3554 3556
subst 2372 2371 17 3406 3557
= 1 2371
mp 2622 2250 2250
intro 3560
intro 3561
mp 2625 2250 3562
intro 3563
dne 3564
mp 1238 3565 3401
subst 3559 294 132 3566 3556
subst 2658 294 17 3558 3567
mp 2649 3374 3568
intro 3569
dne 3570
mp 2648 2250 3571
intro 3572
= 1 221
refl 221
law 3575
subst 3574 221 2362 2389 3576
subst 3407 1 51 2250 3556
subst 2372 2362 221 3577 3578
subst 2658 294 221 3579 3567
mp 2648 2250 3580
intro 3581
mp 1265 3573 3582
intro 3583
dne 3584
mp 2648 2250 3585
intro 3586
gen 3587
mp 2628 2647 3588
intro 3589
dne 3590
mp 2173 2250 3591
= 51 17
imp 3593 89
spec 2912 17 2913
= 0 17
imp 3596 89
= 2 117
imp 3598 89
all 3599
imp 3600 89
spec 2924 17 2925
spec 102 17 2250
mp 3601 3602 3603
mp 1823 2250 2250
intro 3605
intro 3606
mp 1825 2250 3607
intro 3608
dne 3609
imp 2373 126
spec 115 5 2250
spec 3611 51 3612
imp 241 1016
all 3614
all 3615
= 624 224
imp 3617 89
all 3618
imp 3619 89
+ 229 132
= 17 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3620 3626
imp 3627 89
imp 3628 89
imp 3616 3629
imp 3630 89
imp 3631 89
imp 237 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 2961 957
imp 3641 89
imp 3642 89
imp 237 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 969
spec 971 117 2250
spec 3652 5 3653
imp 573 1117
all 3655
all 3656
imp 3657 2517
imp 3658 89
imp 3659 89
imp 237 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
subst 3668 17 0 2250 2250
mp 3640 3654 3669
mp 2366 3613 3670
mp 1822 3610 3671
subst 1398 1 0 3672 2250
mp 1271 2250 3673
intro 3674
subst 196 0 17 2250 3038
mp 1813 3675 3676
intro 3677
mp 3597 3604 3678
mp 555 3595 3679
subst 969 51 17 2250 2558
mp 2171 2250 3681
intro 3682
mp 3594 3680 3683
mp 2177 2250 3684
imp 745 1766
all 3686
all 3687
imp 3688 839
imp 3689 89
imp 3690 89
imp 237 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3395 89
all 3702
imp 3703 89
spec 897 132 2250
spec 3704 1 3705
= 5 132
imp 1826 89
all 3708
spec 907 1 2250
spec 906 51 3710
= 17 257
imp 2780 3161
imp 3713 89
imp 3714 89
imp 237 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 1000 1717
all 3724
all 3725
imp 3726 1084
imp 3727 89
imp 3728 89
imp 237 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 1182 1918
all 3738
all 3739
imp 3740 2277
imp 3741 89
imp 3742 89
imp 237 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
= 727 2084
imp 3752 89
all 3753
imp 3754 89
+ 2089 117
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3755 3761
imp 3762 89
imp 3763 89
imp 3496 3764
imp 3765 89
imp 3766 89
imp 237 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
= 117 574
imp 2373 3776
imp 3775 3777
imp 3751 3778
imp 2813 3779
imp 1700 2867
all 3781
all 3782
imp 3783 1782
imp 3784 89
imp 3785 89
imp 237 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
= 174 1902
imp 3795 89
all 3796
imp 3797 89
imp 3798 2867
all 3799
all 3800
s 1750
* 3802 5
s 3803
= 727 3804
imp 3805 89
all 3806
imp 3807 89
* 1 3804
+ 3809 117
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3808 3815
imp 3816 89
imp 3817 89
imp 3801 3818
imp 3819 89
imp 3820 89
imp 237 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
= 132 581
imp 109 3830
imp 3829 3831
imp 3794 3832
imp 2851 3833
all 3834
= 222 1750
imp 3836 89
all 3837
imp 3838 89
* 5 1897
s 3840
+ 3841 1
= 3842 263
imp 3843 89
all 3844
imp 3845 89
+ 268 3840
= 132 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 256 3854
imp 2123 3855
all 3856
all 3857
imp 3858 2142
imp 3859 89
imp 3860 89
imp 237 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 1000 3855
all 3870
all 3871
imp 3872 1035
imp 3873 89
imp 3874 89
imp 237 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
= 257 17
imp 109 3884
imp 3883 3885
imp 3869 3886
imp 3839 3887
all 3888
all 3889
= 222 1701
imp 3891 89
all 3892
imp 3893 89
v n15
* 5 3895
s 3896
+ 3897 1
= 3898 263
imp 3899 89
all 3900
imp 3901 89
+ 268 3896
= 132 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
imp 256 3910
imp 1182 3911
all 3912
all 3913
imp 3914 1201
imp 3915 89
imp 3916 89
imp 237 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 1000 3911
all 3926
all 3927
imp 3928 1035
imp 3929 89
imp 3930 89
imp 237 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 1840
imp 3925 3940
imp 3894 3941
all 3942
all 3943
all 3944
spec 1847 574 2250
spec 3945 17 3946
spec 3890 257 3947
spec 3835 5 3948
spec 3780 132 3949
= 51 574
imp 3951 89
spec 2912 574 2913
= 0 574
imp 3954 89
= 2 581
imp 3956 89
all 3957
imp 3958 89
spec 2924 574 2925
spec 102 574 2250
mp 3959 3960 3961
= 574 0
= 574 198
imp 3964 89
all 3965
spec 400 257 2250
= 0 257
imp 3968 89
= 2 574
imp 3970 89
all 3971
imp 3972 89
spec 2924 257 2925
spec 102 257 2250
mp 3973 3974 3975
= 257 0
+ 51 117
= 3978 132
imp 1238 3979
imp 1812 1692
imp 3981 89
imp 3980 3982
mp 3981 2250 2250
intro 3984
intro 3985
mp 3983 2250 3986
intro 3987
dne 3988
imp 2658 3071
spec 115 132 2250
spec 3990 51 3991
imp 241 1717
all 3993
all 3994
= 1955 224
imp 3996 89
all 3997
imp 3998 89
+ 229 581
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 89
imp 3995 4008
imp 4009 89
imp 4010 89
imp 237 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 241 1918
all 4020
all 4021
imp 4022 957
imp 4023 89
imp 4024 89
imp 237 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 969
spec 971 574 2250
spec 4034 132 4035
imp 573 1918
all 4037
all 4038
= 1923 1326
imp 4040 89
all 4041
imp 4042 89
+ 1331 752
= 17 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4043 4049
imp 4050 89
imp 4051 89
imp 4039 4052
imp 4053 89
imp 4054 89
imp 237 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
subst 4063 257 0 2250 2250
mp 4019 4036 4064
mp 2316 3992 4065
mp 1812 3989 4066
subst 1398 117 0 4067 2250
mp 1271 2250 4068
intro 4069
subst 196 0 257 2250 3038
mp 3977 4070 4071
intro 4072
mp 3969 3976 4073
mp 3421 3967 4074
+ 51 132
= 4076 257
imp 3421 4077
imp 3427 2929
imp 4079 89
imp 4078 4080
mp 4079 2250 2250
intro 4082
intro 4083
mp 4081 2250 4084
intro 4085
dne 4086
= 1679 0
imp 4088 89
all 4089
imp 4090 89
= 1687 0
imp 4092 89
all 4093
imp 4094 89
= 1687 5
imp 4096 89
all 4097
imp 4098 89
imp 102 4099
imp 4095 4100
= 3485 17
imp 4102 89
all 4103
imp 4104 89
= 3485 5
imp 4106 89
all 4107
imp 4108 89
imp 113 4109
imp 4105 4110
all 4111
spec 130 257 2250
spec 4112 0 4113
spec 4101 51 4114
= 574 1
imp 4116 4099
spec 115 257 2250
spec 4117 0 4118
= 1923 3091
imp 4120 89
all 4121
imp 4122 89
+ 3096 752
= 17 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4123 4129
imp 4130 89
imp 4131 89
imp 3088 4132
imp 4133 89
imp 4134 89
imp 237 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
spec 1303 257 3117
+ 2082 1
= 4145 1326
imp 4146 89
all 4147
imp 4148 89
+ 1331 785
= 17 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
imp 4157 89
imp 3121 4158
imp 4159 89
imp 4160 89
imp 237 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 3798 277
all 4170
all 4171
= 4145 3804
imp 4173 89
all 4174
imp 4175 89
+ 3809 785
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 89
imp 4172 4185
imp 4186 89
imp 4187 89
imp 237 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
subst 4196 581 0 2250 2250
subst 4169 574 198 2250 4197
mp 4143 4144 4198
mp 3977 4119 4199
mp 4091 4115 4200
mp 3053 4201 3178
mp 3427 4087 4202
subst 1398 132 0 4203 2250
mp 1271 2250 4204
mp 89 2250 4205
intro 4206
gen 4207
mp 3966 4075 4208
intro 4209
dne 4210
intro 4211
subst 196 0 574 2250 3038
mp 3963 4212 4213
intro 4214
mp 3955 3962 4215
mp 3454 3953 4216
= 574 51
= 222 2128
imp 4219 89
all 4220
imp 4221 89
+ 2133 51
= 17 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4222 4228
imp 4229 89
imp 4230 89
imp 3275 4231
imp 4232 89
imp 4233 89
imp 237 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 3275 3161
imp 4243 89
imp 4244 89
imp 237 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 2077 1321
all 4254
all 4255
= 1923 2084
imp 4257 89
all 4258
imp 4259 89
+ 2089 752
= 17 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4260 4266
imp 4267 89
imp 4268 89
imp 4256 4269
imp 4270 89
imp 4271 89
imp 237 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4256 3764
imp 4281 89
imp 4282 89
imp 237 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 2658
imp 4280 4292
imp 3798 1321
all 4294
all 4295
= 624 3804
imp 4297 89
all 4298
imp 4299 89
+ 3809 132
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4300 4306
imp 4307 89
imp 4308 89
imp 4296 4309
imp 4310 89
imp 4311 89
imp 237 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4296 3818
imp 4321 89
imp 4322 89
imp 237 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 109
imp 4320 4332
all 4333
spec 3329 257 3330
spec 4334 132 4335
spec 4293 51 4336
imp 2077 277
all 4338
all 4339
imp 4340 4269
imp 4341 89
imp 4342 89
imp 237 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
subst 4351 574 51 2250 2250
mp 4253 4337 4352
spec 1351 257 2250
mp 4242 4353 4354
mp 2316 3992 4355
mp 1812 3989 4356
subst 1398 117 0 4357 2250
mp 1271 2250 4358
intro 4359
subst 969 51 574 2250 2558
mp 4218 4360 4361
intro 4362
mp 3952 4217 4363
mp 2763 3950 4364
mp 3737 4365 2250
mp 3723 4366 2250
mp 3980 2250 2250
intro 4368
intro 4369
mp 3983 2250 4370
intro 4371
dne 4372
imp 3775 307
imp 745 2867
all 4375
all 4376
imp 4377 839
imp 4378 89
imp 4379 89
imp 237 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 307
all 4389
spec 1062 574 2250
spec 2570 574 2571
mp 2568 4392 2573
mp 2763 4393 4364
mp 3454 4391 4394
spec 4390 257 4395
spec 4374 132 4396
mp 3723 4397 2250
mp 1238 4373 4398
spec 1399 117 2250
mp 2308 4400 2250
spec 2304 1 4401
imp 3983 89
imp 3496 4269
imp 4404 89
imp 4405 89
imp 237 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 3421 1235
imp 3427 196
imp 4416 89
imp 4415 4417
imp 4418 89
imp 4419 1067
imp 4414 4420
imp 3417 4421
imp 3751 4422
imp 3783 3248
imp 4424 89
imp 4425 89
imp 237 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 3801 4309
imp 4435 89
imp 4436 89
imp 237 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 1827
imp 2119 4446
imp 4434 4447
all 4448
imp 3858 3161
imp 4450 89
imp 4451 89
imp 237 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 1999 3855
all 4461
all 4462
imp 4463 2046
imp 4464 89
imp 4465 89
imp 237 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 1827
imp 1817 4475
imp 4460 4476
all 4477
all 4478
imp 2077 3911
all 4480
all 4481
imp 4482 2098
imp 4483 89
imp 4484 89
imp 237 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 1901 3911
all 4494
all 4495
= 624 1926
imp 4497 89
all 4498
imp 4499 89
+ 1931 132
= 17 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
imp 4508 89
imp 4496 4509
imp 4510 89
imp 4511 89
imp 237 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 1827
imp 2119 4521
imp 4493 4522
all 4523
all 4524
all 4525
= 316 574
imp 4527 89
all 4528
imp 4529 89
= 1485 581
imp 4531 89
all 4532
imp 4533 89
imp 3798 1117
all 4535
all 4536
= 2081 3804
imp 4538 89
all 4539
imp 4540 89
+ 3809 574
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
imp 4537 4550
imp 4551 89
imp 4552 89
imp 237 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
= 174 3895
imp 4562 89
all 4563
imp 4564 89
imp 4565 1117
all 4566
all 4567
s 1995
* 4569 5
s 4570
= 624 4571
imp 4572 89
all 4573
imp 4574 89
* 1 4571
+ 4576 132
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4575 4582
imp 4583 89
imp 4584 89
imp 4568 4585
imp 4586 89
imp 4587 89
imp 237 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 1827
imp 2119 4597
imp 4561 4598
all 4599
all 4600
all 4601
all 4602
imp 4534 4603
= 1460 17
imp 4605 89
all 4606
imp 4607 89
imp 1999 1117
all 4609
all 4610
= 2081 2005
imp 4612 89
all 4613
imp 4614 89
+ 2010 574
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4615 4621
imp 4622 89
imp 4623 89
imp 4611 4624
imp 4625 89
imp 4626 89
imp 237 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 2155
all 4636
all 4637
all 4638
all 4639
imp 4608 4640
all 4641
spec 2163 17 2250
spec 4642 257 4643
spec 4604 574 4644
mp 4530 4645 2250
spec 4526 5 4646
spec 4479 1 4647
spec 4449 132 4648
spec 4423 117 4649
mp 3737 4650 2250
mp 1826 4651 2250
mp 3723 4652 2250
mp 4403 4653 2250
mp 559 4402 4654
= 2394 221
imp 4656 89
all 4657
imp 4658 89
spec 186 221 2250
= 25 221
imp 4661 89
all 4662
imp 4663 89
= 2394 17
imp 4665 89
all 4666
imp 4667 89
= 2394 117
imp 4669 89
all 4670
imp 4671 89
= 2394 5
imp 4673 89
all 4674
imp 4675 89
imp 126 4676
imp 4672 4677
imp 113 4676
imp 4668 4679
all 4680
spec 130 2393 2250
spec 4681 5 4682
spec 4678 221 4683
= 1955 17
imp 4685 89
all 4686
imp 4687 89
= 2394 1722
imp 4689 89
all 4690
imp 4691 89
= 2394 1922
imp 4693 89
all 4694
imp 4695 89
= 1923 5
imp 4697 89
all 4698
imp 4699 89
imp 4700 4676
imp 4696 4701
spec 4681 851 4682
spec 4702 5 4703
= 2394 6
imp 4705 89
all 4706
imp 4707 89
imp 1391 4708
spec 180 221 2250
spec 4709 574 4710
mp 2763 4711 4364
mp 4692 4704 4712
= 4145 1361
imp 4714 89
all 4715
imp 4716 89
+ 1366 785
= 17 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4717 4723
imp 4724 89
imp 4725 89
imp 2766 4726
imp 4727 89
imp 4728 89
imp 237 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
+ 3802 1
= 4738 1361
imp 4739 89
all 4740
imp 4741 89
+ 1366 1750
= 17 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 4750 89
imp 2816 4751
imp 4752 89
imp 4753 89
imp 237 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
= 727 1187
imp 4763 89
all 4764
imp 4765 89
+ 1192 117
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 3740 4775
imp 4776 89
imp 4777 89
imp 237 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 4700
imp 4762 4787
imp 2301 4788
imp 2813 4789
imp 1356 2867
all 4791
all 4792
imp 4793 2431
imp 4794 89
imp 4795 89
imp 237 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 3783 2744
imp 4805 89
imp 4806 89
imp 237 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 191
imp 4804 4816
imp 1251 4817
imp 2851 4818
all 4819
imp 1356 3855
all 4821
all 4822
imp 4823 2431
imp 4824 89
imp 4825 89
imp 237 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 3883 191
imp 4834 4835
imp 2177 4836
imp 3839 4837
all 4838
all 4839
imp 3939 191
imp 3925 4841
imp 912 4842
imp 3894 4843
all 4844
all 4845
all 4846
spec 1259 574 2250
spec 4847 51 4848
spec 4840 17 4849
spec 4820 574 4850
spec 4790 5 4851
mp 2763 4852 4364
= 48 574
imp 4854 89
all 4855
imp 4856 89
spec 2169 257 2250
= 59 581
imp 4859 89
all 4860
imp 4861 89
subst 4862 17 0 2250 2250
mp 4857 4858 4863
mp 3977 4070 4864
intro 4865
mp 1813 4866 3676
intro 4867
mp 3597 3604 4868
mp 555 3595 4869
mp 3594 4870 3683
mp 2177 4853 4871
spec 1386 574 2250
mp 4737 4872 4873
mp 3737 4874 2250
mp 4688 4713 4875
mp 4668 4684 4876
= 5 221
spec 3611 221 3612
imp 4786 307
spec 4390 17 4395
spec 4880 5 4881
mp 3737 4882 2250
mp 303 2539 4883
subst 3559 294 5 4884 3556
subst 2373 294 221 3579 4885
mp 4878 4879 4886
mp 4664 4877 4887
mp 4659 4660 4888
intro 4889
mp 1265 4655 4890
subst 3407 1 117 4891 3556
subst 2372 3978 132 4399 4892
subst 2373 294 132 4893 4885
mp 3707 4367 4894
mp 3712 2250 4895
intro 4896
gen 4897
mp 3709 3711 4898
intro 4899
dne 4900
mp 3707 2250 4901
intro 4902
gen 4903
mp 3701 3706 4904
intro 4905
dne 4906
intro 4907
intro 4908
gen 4909
mp 2181 3685 4910
intro 4911
mp 2184 3592 4912
intro 4913
intro 4914
intro 4915
intro 4916
intro 4917
gen 4918
gen 4919
gen 4920
gen 4921
mp 2195 2621 4922
intro 4923
spec 49 1 2250
* 0 5
= 1 4926
refl 48
law 4928
subst 4927 48 5 2250 4929
subst 2373 48 0 4925 4930
mp 2945 2250 4931
intro 4932
gen 4933
mp 2167 2250 4934
intro 4935
dne 4936
intro 4937
gen 4938
mp 2170 4924 4939
intro 4940
= 222 2084
imp 4942 89
all 4943
imp 4944 89
+ 2089 51
= 17 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4945 4951
imp 4952 89
imp 4953 89
imp 4256 4954
imp 4955 89
imp 4956 89
imp 237 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 3798 1766
all 4966
all 4967
= 1955 3804
imp 4969 89
all 4970
imp 4971 89
+ 3809 581
= 17 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 89
imp 4968 4981
imp 4982 89
imp 4983 89
imp 237 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
= 222 3804
imp 4993 89
all 4994
imp 4995 89
+ 3809 51
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 89
imp 4296 5005
imp 5006 89
imp 5007 89
imp 237 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 2077 1766
all 5017
all 5018
= 1721 2084
imp 5020 89
all 5021
imp 5022 89
+ 2089 257
= 17 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
imp 5031 89
imp 5019 5032
imp 5033 89
imp 5034 89
imp 237 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 2297 1540
imp 4965 5044
imp 5043 5045
imp 4403 5046
imp 5016 5047
imp 4992 5048
= 1923 2005
imp 5050 89
all 5051
imp 5052 89
+ 2010 752
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
imp 5061 89
imp 2033 5062
imp 5063 89
imp 5064 89
imp 237 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 1999 1321
all 5074
all 5075
= 222 2005
imp 5077 89
all 5078
imp 5079 89
+ 2010 51
= 17 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5080 5086
imp 5087 89
imp 5088 89
imp 5076 5089
imp 5090 89
imp 5091 89
imp 237 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 4081 89
imp 3798 1717
all 5102
all 5103
imp 5104 4550
imp 5105 89
imp 5106 89
imp 237 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
= 25 132
imp 5116 89
all 5117
imp 5118 89
imp 5119 339
= 133 17
imp 5121 89
all 5122
imp 5123 89
imp 5124 196
imp 5125 89
imp 5120 5126
imp 5127 89
= 1460 5
imp 5129 89
all 5130
imp 5131 89
imp 5128 5132
imp 4320 5133
imp 5115 5134
imp 5101 5135
imp 5100 5136
imp 5073 5137
all 5138
= 4145 1926
imp 5140 89
all 5141
imp 5142 89
+ 1931 785
= 17 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5143 5149
imp 5150 89
imp 5151 89
imp 1921 5152
imp 5153 89
imp 5154 89
imp 237 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 1901 1321
all 5164
all 5165
= 222 1926
imp 5167 89
all 5168
imp 5169 89
+ 1931 51
= 17 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5170 5176
imp 5177 89
imp 5178 89
imp 5166 5179
imp 5180 89
imp 5181 89
imp 237 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
+ 51 257
= 5191 574
imp 3454 5192
imp 3460 3977
imp 5194 89
imp 5193 5195
imp 5196 89
imp 5076 2046
imp 5198 89
imp 5199 89
imp 237 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
= 1611 5
imp 5209 89
all 5210
imp 5211 89
imp 903 5212
imp 5208 5213
imp 2030 5214
imp 5197 5215
imp 5190 5216
imp 5163 5217
all 5218
all 5219
imp 4565 2867
all 5221
all 5222
= 4738 4571
imp 5224 89
all 5225
imp 5226 89
+ 4576 1750
= 17 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5234 89
imp 5235 89
imp 5223 5236
imp 5237 89
imp 5238 89
imp 237 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 4565 1321
all 5248
all 5249
= 222 4571
imp 5251 89
all 5252
imp 5253 89
+ 4576 51
= 17 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
imp 5262 89
imp 5250 5263
imp 5264 89
imp 5265 89
imp 237 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
= 3978 581
imp 3482 5275
imp 3489 1692
imp 5277 89
imp 5276 5278
imp 5279 89
imp 1901 2867
all 5281
all 5282
= 1721 1926
imp 5284 89
all 5285
imp 5286 89
+ 1931 257
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5287 5293
imp 5294 89
imp 5295 89
imp 5283 5296
imp 5297 89
imp 5298 89
imp 237 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5166 4509
imp 5308 89
imp 5309 89
imp 237 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 1794
imp 5307 5319
imp 5280 5320
imp 5274 5321
imp 5247 5322
all 5323
all 5324
all 5325
v n16
= 174 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 3855
all 5332
all 5333
+ 2003 1
s 1897
* 5336 5
s 5337
= 5335 5338
imp 5339 89
all 5340
imp 5341 89
* 1 5338
+ 5343 1701
= 17 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5342 5349
imp 5350 89
imp 5351 89
imp 5334 5352
imp 5353 89
imp 5354 89
imp 237 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5331 1321
all 5364
all 5365
= 1955 5338
imp 5367 89
all 5368
imp 5369 89
+ 5343 581
= 17 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 5378 89
imp 5366 5379
imp 5380 89
imp 5381 89
imp 237 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
= 1808 785
imp 5391 89
all 5392
imp 5393 89
= 1984 752
imp 5394 5395
= 3531 257
imp 5397 89
all 5398
imp 5399 89
imp 5400 1692
imp 5401 89
imp 5396 5402
imp 5403 89
imp 4565 3855
all 5405
all 5406
= 1721 4571
imp 5408 89
all 5409
imp 5410 89
+ 4576 257
= 17 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5411 5417
imp 5418 89
imp 5419 89
imp 5407 5420
imp 5421 89
imp 5422 89
imp 237 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5250 4585
imp 5432 89
imp 5433 89
imp 237 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 1794
imp 5431 5443
imp 5404 5444
imp 5390 5445
imp 5363 5446
all 5447
all 5448
all 5449
all 5450
v n17
= 174 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 3911
all 5457
all 5458
s 3895
* 5460 5
s 5461
= 1923 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 752
= 17 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
imp 5475 89
imp 5459 5476
imp 5477 89
imp 5478 89
imp 237 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5456 1321
all 5488
all 5489
= 1955 5462
imp 5491 89
all 5492
imp 5493 89
+ 5467 581
= 17 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 5502 89
imp 5490 5503
imp 5504 89
imp 5505 89
imp 237 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5331 3911
all 5515
all 5516
= 1721 5338
imp 5518 89
all 5519
imp 5520 89
+ 5343 257
= 17 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
imp 5529 89
imp 5517 5530
imp 5531 89
imp 5532 89
imp 237 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
= 624 5338
imp 5542 89
all 5543
imp 5544 89
+ 5343 132
= 17 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5545 5551
imp 5552 89
imp 5553 89
imp 5366 5554
imp 5555 89
imp 5556 89
imp 237 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 1794
imp 5541 5566
imp 1994 5567
imp 5514 5568
imp 5487 5569
all 5570
all 5571
all 5572
all 5573
all 5574
= 1647 574
imp 5576 89
all 5577
imp 5578 89
* 752 1
= 5580 581
imp 5581 89
all 5582
imp 5583 89
v n18
= 174 5585
imp 5586 89
all 5587
imp 5588 89
* 5 5327
s 5590
+ 5591 1
= 5592 263
imp 5593 89
all 5594
imp 5595 89
+ 268 5590
= 132 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5596 5602
imp 5603 89
imp 256 5604
imp 5589 5605
all 5606
all 5607
s 5327
* 5609 5
s 5610
= 1923 5611
imp 5612 89
all 5613
imp 5614 89
* 1 5611
+ 5616 752
= 17 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5615 5622
imp 5623 89
imp 5624 89
imp 5608 5625
imp 5626 89
imp 5627 89
imp 237 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5589 1717
all 5637
all 5638
= 1955 5611
imp 5640 89
all 5641
imp 5642 89
+ 5616 581
= 17 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5643 5649
imp 5650 89
imp 5651 89
imp 5639 5652
imp 5653 89
imp 5654 89
imp 237 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5456 5605
all 5664
all 5665
= 1721 5462
imp 5667 89
all 5668
imp 5669 89
+ 5467 257
= 17 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5670 5676
imp 5677 89
imp 5678 89
imp 5666 5679
imp 5680 89
imp 5681 89
imp 237 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5456 1717
all 5691
all 5692
= 624 5462
imp 5694 89
all 5695
imp 5696 89
+ 5467 132
= 17 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5697 5703
imp 5704 89
imp 5705 89
imp 5693 5706
imp 5707 89
imp 5708 89
imp 237 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 1794
imp 5690 5718
imp 1994 5719
imp 5663 5720
imp 5636 5721
all 5722
all 5723
all 5724
all 5725
all 5726
all 5727
imp 5584 5728
* 785 1
= 5730 752
imp 5731 89
all 5732
imp 5733 89
v n19
= 174 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 1918
all 5740
all 5741
s 5452
* 5743 5
s 5744
= 1923 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 752
= 17 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
imp 5758 89
imp 5742 5759
imp 5760 89
imp 5761 89
imp 237 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5739 1717
all 5771
all 5772
= 1955 5745
imp 5774 89
all 5775
imp 5776 89
+ 5750 581
= 17 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5777 5783
imp 5784 89
imp 5785 89
imp 5773 5786
imp 5787 89
imp 5788 89
imp 237 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5589 1918
all 5798
all 5799
= 1721 5611
imp 5801 89
all 5802
imp 5803 89
+ 5616 257
= 17 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
imp 5812 89
imp 5800 5813
imp 5814 89
imp 5815 89
imp 237 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
= 624 5611
imp 5825 89
all 5826
imp 5827 89
+ 5616 132
= 17 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5828 5834
imp 5835 89
imp 5836 89
imp 5639 5837
imp 5838 89
imp 5839 89
imp 237 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 1794
imp 5824 5849
imp 1994 5850
imp 5797 5851
imp 5770 5852
all 5853
all 5854
all 5855
all 5856
all 5857
all 5858
imp 5734 5859
all 5860
* 1750 1
= 5862 117
imp 5863 89
all 5864
imp 5865 89
v n20
= 174 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 1918
all 5872
all 5873
s 5585
* 5875 5
s 5876
= 1923 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 752
= 17 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5890 89
imp 5874 5891
imp 5892 89
imp 5893 89
imp 237 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5871 1717
all 5903
all 5904
= 1955 5877
imp 5906 89
all 5907
imp 5908 89
+ 5882 581
= 17 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5909 5915
imp 5916 89
imp 5917 89
imp 5905 5918
imp 5919 89
imp 5920 89
imp 237 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 2060
imp 5902 5930
all 5931
all 5932
all 5933
all 5934
all 5935
all 5936
imp 5866 5937
all 5938
all 5939
spec 2072 574 2250
spec 5940 257 5941
spec 5861 132 5942
spec 5729 51 5943
mp 5579 5944 2250
spec 5575 117 5945
spec 5451 51 5946
spec 5326 17 5947
spec 5220 5 5948
spec 5139 51 5949
spec 5049 1 5950
mp 2109 5951 2250
spec 1351 574 2250
mp 4965 5952 5953
mp 2119 5954 2250
mp 2153 5955 2250
mp 4242 5956 4354
mp 1826 5957 2250
intro 5958
intro 5959
intro 5960
intro 5961
gen 5962
gen 5963
gen 5964
gen 5965
intro 5966
gen 5967
gen 5968
gen 5969
mp 2164 4941 5970
intro 5971
= 5862 785
imp 5973 89
all 5974
= 118 132
imp 5976 89
all 5977
imp 5978 89
= 18 117
imp 5979 5980
imp 137 2945
imp 5982 89
imp 5981 5983
imp 5984 89
imp 3005 2517
imp 5986 89
imp 5987 89
imp 237 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 573 1717
all 5997
all 5998
imp 5999 3018
imp 6000 89
imp 6001 89
imp 237 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
+ 257 132
= 6011 574
imp 1683 6012
imp 1691 2929
imp 6014 89
imp 6013 6015
imp 6016 89
= 1687 752
imp 6018 89
all 6019
imp 6020 89
+ 574 257
= 6022 581
imp 6021 6023
= 3485 581
imp 6025 89
all 6026
imp 6027 89
imp 6028 3977
imp 6029 89
imp 6024 6030
imp 6031 89
imp 745 1918
all 6033
all 6034
= 1955 728
imp 6036 89
all 6037
imp 6038 89
+ 733 581
= 17 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6039 6045
imp 6046 89
imp 6047 89
imp 6035 6048
imp 6049 89
imp 6050 89
imp 237 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
= 2081 728
imp 6060 89
all 6061
imp 6062 89
+ 733 574
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 6071 89
imp 3384 6072
imp 6073 89
imp 6074 89
imp 237 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
= 133 257
imp 6084 89
all 6085
imp 6086 89
imp 6087 5976
= 1808 132
imp 6089 89
all 6090
imp 6091 89
imp 6092 196
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 5212
imp 6083 6097
imp 6059 6098
imp 6032 6099
= 3485 785
imp 6101 89
all 6102
imp 6103 89
+ 581 574
= 6105 752
imp 6104 6106
= 3531 752
imp 6108 89
all 6109
imp 6110 89
imp 6111 3963
imp 6112 89
imp 6107 6113
imp 6114 89
= 1923 1021
imp 6116 89
all 6117
imp 6118 89
+ 1026 752
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 2884 6128
imp 6129 89
imp 6130 89
imp 237 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 2830 1084
imp 6140 89
imp 6141 89
imp 237 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
= 1647 5
imp 6151 89
all 6152
imp 6153 89
imp 2642 6154
imp 6150 6155
imp 6139 6156
imp 6115 6157
all 6158
= 3531 1750
imp 6160 89
all 6161
imp 6162 89
+ 752 581
= 6164 785
imp 6163 6165
+ 1750 1
= 6167 785
imp 6168 89
all 6169
imp 6170 89
= 581 0
imp 6171 6172
imp 6173 89
imp 6166 6174
imp 6175 89
imp 1182 3855
all 6177
all 6178
imp 6179 2277
imp 6180 89
imp 6181 89
imp 237 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
= 5580 5
imp 6191 89
all 6192
imp 6193 89
imp 903 6194
imp 2881 6195
imp 6190 6196
imp 6176 6197
all 6198
all 6199
= 6167 1701
imp 6201 89
all 6202
imp 6203 89
+ 785 117
= 6205 1750
imp 6204 6206
+ 1701 1
= 6208 1750
imp 6209 89
all 6210
imp 6211 89
imp 6212 1692
imp 6213 89
imp 6207 6214
imp 6215 89
imp 1700 3911
all 6217
all 6218
imp 6219 1738
imp 6220 89
imp 6221 89
imp 237 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 1700 3855
all 6231
all 6232
imp 6233 1782
imp 6234 89
imp 6235 89
imp 237 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 1794
imp 6230 6245
imp 6216 6246
all 6247
all 6248
all 6249
= 6208 1902
imp 6251 89
all 6252
imp 6253 89
+ 1750 117
= 6255 1701
imp 6254 6256
+ 1902 1
= 6258 1701
imp 6259 89
all 6260
imp 6261 89
imp 6262 1692
imp 6263 89
imp 6257 6264
imp 6265 89
imp 1700 5605
all 6267
all 6268
imp 6269 1738
imp 6270 89
imp 6271 89
imp 237 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6219 1782
imp 6281 89
imp 6282 89
imp 237 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 1794
imp 6280 6292
imp 6266 6293
all 6294
all 6295
all 6296
all 6297
= 1679 1995
imp 6299 89
all 6300
imp 6301 89
= 1684 1902
imp 6302 6303
+ 1995 1
= 6305 574
imp 6306 89
all 6307
imp 6308 89
imp 6309 1692
imp 6310 89
imp 6304 6311
imp 6312 89
* 5 5452
s 6314
+ 6315 1
= 6316 263
imp 6317 89
all 6318
imp 6319 89
+ 268 6314
= 132 6321
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 6320 6326
imp 6327 89
imp 256 6328
imp 1700 6329
all 6330
all 6331
imp 6332 1738
imp 6333 89
imp 6334 89
imp 237 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 1795
imp 6313 6344
all 6345
all 6346
all 6347
all 6348
all 6349
spec 1803 574 2250
spec 6350 257 6351
spec 6298 1 6352
spec 6250 132 6353
spec 6200 117 6354
spec 6159 17 6355
spec 6100 5 6356
mp 6017 6357 2250
imp 6035 839
imp 6359 89
imp 6360 89
imp 237 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 4388 89
all 6372
imp 6373 89
spec 897 574 2250
spec 6374 1 6375
= 1955 4571
imp 6377 89
all 6378
imp 6379 89
+ 4576 581
= 17 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6380 6386
imp 6387 89
imp 6388 89
imp 5407 6389
imp 6390 89
imp 6391 89
imp 237 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
= 727 4571
imp 6401 89
all 6402
imp 6403 89
+ 4576 117
= 17 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 6404 6410
imp 6411 89
imp 6412 89
imp 5407 6413
imp 6414 89
imp 6415 89
imp 237 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 5517 5554
imp 6425 89
imp 6426 89
imp 237 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
= 727 5338
imp 6436 89
all 6437
imp 6438 89
+ 5343 117
= 17 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 6447 89
imp 5517 6448
imp 6449 89
imp 6450 89
imp 237 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 109
imp 6435 6460
imp 5666 5706
imp 6462 89
imp 6463 89
imp 237 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
= 727 5462
imp 6473 89
all 6474
imp 6475 89
+ 5467 117
= 17 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6476 6482
imp 6483 89
imp 6484 89
imp 5666 6485
imp 6486 89
imp 6487 89
imp 237 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 109
imp 6472 6497
all 6498
imp 1000 6329
all 6500
all 6501
imp 6502 1084
imp 6503 89
imp 6504 89
imp 237 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6502 1035
imp 6514 89
imp 6515 89
imp 237 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 109
imp 6513 6525
all 6526
all 6527
spec 1100 785 2250
spec 6528 1750 6529
spec 6499 1 6530
spec 6461 132 6531
imp 573 3911
all 6533
all 6534
= 624 1326
imp 6536 89
all 6537
imp 6538 89
+ 1331 132
= 17 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
imp 6547 89
imp 6535 6548
imp 6549 89
imp 6550 89
imp 237 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
* 1701 5
* 5452 581
= 174 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 3911
all 6566
all 6567
* 3895 257
s 6569
* 6570 5
s 6571
= 727 6572
imp 6573 89
all 6574
imp 6575 89
* 1 6572
+ 6577 117
= 17 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6576 6583
imp 6584 89
imp 6585 89
imp 6568 6586
imp 6587 89
imp 6588 89
imp 237 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 2895 6597
imp 745 3855
all 6599
all 6600
imp 6601 839
imp 6602 89
imp 6603 89
imp 237 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
* 5585 574
= 174 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 5605
all 6618
all 6619
* 5327 132
s 6621
* 6622 5
s 6623
= 727 6624
imp 6625 89
all 6626
imp 6627 89
* 1 6624
+ 6629 117
= 17 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6628 6635
imp 6636 89
imp 6637 89
imp 6620 6638
imp 6639 89
imp 6640 89
imp 237 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6612 6649
all 6650
= 4738 5338
imp 6652 89
all 6653
imp 6654 89
+ 5343 1750
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 6663 89
imp 5334 6664
imp 6665 89
imp 6666 89
imp 237 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 5459 6485
imp 6676 89
imp 6677 89
imp 237 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
* 5735 574
= 174 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 6329
all 6692
all 6693
* 5452 132
s 6695
* 6696 5
s 6697
= 727 6698
imp 6699 89
all 6700
imp 6701 89
* 1 6698
+ 6703 117
= 17 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6702 6709
imp 6710 89
imp 6711 89
imp 6694 6712
imp 6713 89
imp 6714 89
imp 237 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 850 6723
all 6724
all 6725
imp 6686 6726
imp 745 5605
all 6728
all 6729
imp 6730 839
imp 6731 89
imp 6732 89
imp 237 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
* 5 5585
s 6742
+ 6743 1
= 6744 263
imp 6745 89
all 6746
imp 6747 89
+ 268 6742
= 132 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
imp 256 6756
imp 1853 6757
all 6758
all 6759
imp 6760 1874
imp 6761 89
imp 6762 89
imp 237 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 850 6771
all 6772
all 6773
imp 6741 6774
all 6775
spec 1891 785 2250
spec 6776 1701 6777
spec 6727 581 6778
mp 6675 6779 2250
spec 6651 5 6780
spec 6598 1 6781
mp 6369 6782 2250
subst 6559 6560 1750 2250 6783
mp 6424 6532 6784
mp 6400 6785 2250
subst 2895 1 132 6786 2250
mp 6059 2250 6787
intro 6788
gen 6789
mp 6371 6376 6790
intro 6791
dne 6792
mp 6010 6358 6793
imp 6371 89
spec 897 257 2250
spec 6795 1 6796
= 2081 4571
imp 6798 89
all 6799
imp 6800 89
+ 4576 574
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 6809 89
imp 5223 6810
imp 6811 89
imp 6812 89
imp 237 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 5223 6413
imp 6822 89
imp 6823 89
imp 237 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 5334 5554
imp 6833 89
imp 6834 89
imp 237 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 5334 6448
imp 6844 89
imp 6845 89
imp 237 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 109
imp 6843 6855
imp 5459 5706
imp 6857 89
imp 6858 89
imp 237 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6686 109
imp 6867 6868
all 6869
imp 1000 5605
all 6871
all 6872
imp 6873 1084
imp 6874 89
imp 6875 89
imp 237 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6873 1035
imp 6885 89
imp 6886 89
imp 237 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 109
imp 6884 6896
all 6897
all 6898
spec 1100 752 2250
spec 6899 1750 6900
spec 6870 1 6901
spec 6856 117 6902
imp 573 3855
all 6904
all 6905
imp 6906 6548
imp 6907 89
imp 6908 89
imp 237 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6565 3855
all 6918
all 6919
imp 6920 6586
imp 6921 89
imp 6922 89
imp 237 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 2841 6931
imp 6617 3911
all 6933
all 6934
imp 6935 6638
imp 6936 89
imp 6937 89
imp 237 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 4388 6946
all 6947
imp 5331 2867
all 6949
all 6950
= 4145 5338
imp 6952 89
all 6953
imp 6954 89
+ 5343 785
= 17 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6963 89
imp 6951 6964
imp 6965 89
imp 6966 89
imp 237 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 5456 3855
all 6976
all 6977
imp 6978 6485
imp 6979 89
imp 6980 89
imp 237 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6691 5605
all 6990
all 6991
imp 6992 6712
imp 6993 89
imp 6994 89
imp 237 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 850 7003
all 7004
all 7005
imp 6989 7006
imp 745 3911
all 7008
all 7009
imp 7010 839
imp 7011 89
imp 7012 89
imp 237 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 1853 6329
all 7022
all 7023
imp 7024 1874
imp 7025 89
imp 7026 89
imp 237 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 850 7035
all 7036
all 7037
imp 7021 7038
all 7039
spec 1891 752 2250
spec 7040 1701 7041
spec 7007 574 7042
mp 6975 7043 2250
spec 6948 5 7044
spec 6932 1 7045
mp 3395 7046 2250
subst 6917 6560 1750 2250 7047
mp 6832 6903 7048
mp 6821 7049 2250
subst 2841 1 117 7050 2250
mp 6083 2250 7051
intro 7052
gen 7053
mp 3703 6797 7054
intro 7055
dne 7056
mp 5996 6794 7057
mp 5985 7058 2250
mp 4608 2250 7059
intro 7060
gen 7061
mp 5975 2250 7062
intro 7063
dne 7064
intro 7065
intro 7066
intro 7067
intro 7068
intro 7069
intro 7070
gen 7071
gen 7072
gen 7073
gen 7074
gen 7075
gen 7076
intro 7077
gen 7078
gen 7079
gen 7080
gen 7081
mp 2073 5972 7082
intro 7083
* 752 851
= 174 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 1117
all 7090
all 7091
* 574 623
s 7093
* 7094 5
s 7095
= 727 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 117
= 17 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
imp 7109 89
imp 7092 7110
imp 7111 89
imp 7112 89
imp 237 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 996 7121
all 7122
imp 1887 7123
all 7124
* 581 0
= 174 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 1016
all 7131
all 7132
* 257 0
s 7134
* 7135 5
s 7136
= 727 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 117
= 17 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
imp 7150 89
imp 7133 7151
imp 7152 89
imp 7153 89
imp 237 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 968 7162
all 7163
ind 1887
* 752 0
= 174 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 1117
all 7171
all 7172
* 574 0
s 7174
* 7175 5
s 7176
= 727 7177
imp 7178 89
all 7179
imp 7180 89
* 1 7177
+ 7182 117
= 17 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7181 7188
imp 7189 89
imp 7190 89
imp 7173 7191
imp 7192 89
imp 7193 89
imp 237 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 241 835
all 7203
all 7204
imp 7205 957
imp 7206 89
imp 7207 89
imp 237 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 969
spec 971 5 2250
spec 7217 1 7218
mp 968 7219 2250
refl 1
law 7221
subst 1392 1 51 7220 7222
imp 3657 1340
imp 7224 89
imp 7225 89
imp 237 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
* 17 0
* 117 0
= 1 7236
mul0 17
law 7238
refl 7235
law 7240
subst 7237 7235 0 7239 7241
spec 292 117 2250
subst 7234 0 7235 7242 7243
subst 7202 51 1 7223 7244
intro 7245
gen 7246
mp 7164 7165 7247
= 174 1722
imp 7249 89
all 7250
imp 7251 89
imp 7252 1016
all 7253
all 7254
s 625
* 7256 5
s 7257
= 727 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 117
= 17 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
imp 7271 89
imp 7255 7272
imp 7273 89
imp 7274 89
imp 237 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 1185 4775
imp 7284 89
imp 7285 89
imp 237 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
* 1 132
= 5 7295
imp 7296 89
imp 7294 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7283 7302
imp 855 1117
all 7304
all 7305
imp 7306 985
imp 7307 89
imp 7308 89
imp 237 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 1000 1766
all 7318
all 7319
imp 7320 1035
imp 7321 89
imp 7322 89
imp 237 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
* 1 257
= 5 7332
imp 7333 89
imp 7331 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7317 7339
all 7340
spec 1057 17 2250
spec 7341 5 7342
spec 7303 1 7343
mp 996 7344 2250
* 785 1722
= 174 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 1766
all 7351
all 7352
* 581 625
s 7354
* 7355 5
s 7356
= 624 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 132
= 17 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
imp 7370 89
imp 7353 7371
imp 7372 89
imp 7373 89
imp 237 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
* 1750 1922
= 174 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 1717
all 7388
all 7389
s 7085
* 7391 5
s 7392
= 727 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 117
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
imp 7406 89
imp 7390 7407
imp 7408 89
imp 7409 89
imp 237 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
subst 2580 5 1047 2250 2582
* 132 581
s 7420
+ 7421 1
= 7422 1326
imp 7423 89
all 7424
imp 7425 89
+ 1331 7420
= 17 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
imp 7434 89
imp 5999 7435
imp 7436 89
imp 7437 89
imp 237 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
+ 151 132
* 132 173
+ 1140 257
= 7449 1
+ 1593 132
* 257 361
= 1 7452
= 7452 1
* 132 1805
* 257 3978
= 7456 1
+ 132 1593
+ 1 257
= 1808 7459
spec 15 132 2250
spec 7460 1593 7461
* 132 51
+ 7463 151
* 257 51
+ 7465 1140
= 7466 1
+ 132 151
+ 257 1140
= 7469 1808
= 1460 7332
spec 66 132 2250
spec 7471 17 7472
refl 7468
law 7474
subst 7470 151 1593 7473 7475
+ 1 1140
= 7466 7477
spec 53 132 2250
refl 7464
law 7480
subst 7478 7463 132 7479 7481
subst 7467 7468 7458 7476 7482
* 257 294
+ 7465 1460
= 7484 7485
* 574 8
+ 1609 1611
= 7487 7488
all 7489
spec 74 132 2250
spec 7490 51 7491
spec 7486 17 7492
subst 7457 7464 7458 7483 7493
subst 7457 7458 7451 7462 7494
= 7452 1460
= 361 1
+ 17 51
+ 1 117
= 118 7499
spec 15 17 2250
spec 7500 51 7501
+ 117 51
= 1 7503
= 7503 1
+ 17 0
s 7506
+ 117 0
s 7508
= 7509 198
add0 17
law 7511
refl 7507
law 7513
subst 7510 7506 17 7512 7514
addS 17 0
law 7516
subst 7505 7507 173 7515 7517
refl 7498
law 7519
subst 7504 7498 173 7518 7520
subst 7497 7498 1805 7502 7521
refl 7448
law 7523
subst 7496 173 1805 7522 7524
subst 7454 7455 7451 7495 7525
subst 7453 7448 7451 7526 7524
= 7449 7459
refl 7447
law 7529
subst 7528 151 1593 7473 7530
subst 7450 7451 7448 7527 7531
* 1750 752
+ 7533 1750
= 174 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 1717
all 7539
all 7540
* 132 117
s 7542
+ 7543 1
+ 1849 752
s 7545
* 7546 5
s 7547
= 7544 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 7542
= 17 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
imp 7561 89
imp 7541 7562
imp 7563 89
imp 7564 89
imp 237 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 2804 7573
* 1701 785
+ 7575 574
= 174 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 1918
all 7581
all 7582
* 785 581
+ 7584 132
s 7585
* 7586 5
s 7587
= 1142 7588
imp 7589 89
all 7590
imp 7591 89
* 1 7588
+ 7593 1140
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
imp 7601 89
imp 7583 7602
imp 7603 89
imp 7604 89
imp 237 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 6369 7613
all 7614
= 174 7584
imp 7616 89
all 7617
imp 7618 89
imp 7619 1766
all 7620
all 7621
* 581 257
s 7623
* 7624 5
s 7625
= 727 7626
imp 7627 89
all 7628
imp 7629 89
* 1 7626
+ 7631 117
= 17 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7630 7637
imp 7638 89
imp 7639 89
imp 7622 7640
imp 7641 89
imp 7642 89
imp 237 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
= 174 7533
imp 7652 89
all 7653
imp 7654 89
imp 7655 1717
all 7656
all 7657
s 1849
* 7659 5
s 7660
= 727 7661
imp 7662 89
all 7663
imp 7664 89
* 1 7661
+ 7666 117
= 17 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7665 7672
imp 7673 89
imp 7674 89
imp 7658 7675
imp 7676 89
imp 7677 89
imp 237 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
* 1902 1750
+ 7687 574
= 174 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 2867
all 7693
all 7694
+ 7533 132
s 7696
* 7697 5
s 7698
= 1142 7699
imp 7700 89
all 7701
imp 7702 89
* 1 7699
+ 7704 1140
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7703 7710
imp 7711 89
imp 7712 89
imp 7695 7713
imp 7714 89
imp 7715 89
imp 237 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 4388 7724
all 7725
all 7726
imp 7686 7727
imp 1136 3855
all 7729
all 7730
imp 7731 1160
imp 7732 89
imp 7733 89
imp 237 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 6612 7742
all 7743
all 7744
imp 6369 7745
all 7746
spec 1177 257 2250
spec 7747 151 7748
spec 7728 1 7749
imp 7294 7686
spec 7751 1 2250
mp 1046 7752 2250
mp 7651 7750 7753
spec 7615 132 7754
spec 7574 117 7755
mp 3442 7756 2250
subst 7446 7447 7448 7532 7757
subst 7418 1047 5 7419 7758
intro 7759
mp 1048 2250 2250
intro 7761
intro 7762
mp 1050 2250 7763
intro 7764
dne 7765
mp 1048 7760 7766
intro 7767
mp 1046 2250 2250
intro 7769
intro 7770
mp 1050 2250 7771
intro 7772
dne 7773
mp 1046 7768 7774
intro 7775
mp 1051 7776 2250
mp 7382 2250 7777
intro 7778
gen 7779
mp 1053 7345 7780
intro 7781
dne 7782
intro 7783
gen 7784
intro 7785
gen 7786
mp 7125 7248 7787
intro 7788
gen 7789
gen 7790
gen 7791
mp 1892 7084 7792
intro 7793
imp 2633 89
all 7795
imp 7796 89
imp 7797 3078
imp 3065 7798
spec 219 117 2250
spec 7799 17 7800
= 727 132
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
= 624 5
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7811 426
spec 1837 17 2250
spec 7812 117 7813
spec 186 1 2250
imp 126 191
imp 802 7816
= 727 17
imp 7818 89
all 7819
imp 7820 89
= 727 5
imp 7822 89
all 7823
imp 7824 89
imp 113 7825
imp 7821 7826
all 7827
spec 130 198 2250
spec 7828 5 7829
spec 7817 1 7830
= 624 257
imp 7832 89
all 7833
imp 7834 89
imp 1182 1766
all 7836
all 7837
imp 7838 1201
imp 7839 89
imp 7840 89
imp 237 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 2755 191
imp 7849 7850
imp 7835 7851
imp 2704 7852
= 1721 574
imp 7854 89
all 7855
imp 7856 89
imp 1720 1782
imp 7858 89
imp 7859 89
imp 237 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 2805
imp 7857 7869
imp 2763 7870
all 7871
= 2081 117
imp 7873 89
all 7874
imp 7875 89
imp 2123 1918
all 7877
all 7878
imp 7879 2142
imp 7880 89
imp 7881 89
imp 237 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 2842
imp 7876 7891
imp 2813 7892
all 7893
all 7894
spec 2902 17 2903
spec 7895 117 7896
spec 7872 1 7897
spec 7853 5 7898
mp 1251 7899 2250
mp 7805 7900 2250
mp 1226 7901 2250
mp 1212 7902 2250
mp 441 7831 7903
spec 3611 1 3612
mp 109 7905 2250
mp 113 7904 7906
mp 185 7815 7907
intro 7908
mp 7806 7814 7909
mp 137 7801 7910
imp 912 89
= 1721 5
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7917 7797
spec 1837 117 2250
spec 7918 17 7919
= 174 17
imp 7921 89
all 7922
imp 7923 89
spec 186 5 2250
= 624 17
imp 7926 89
all 7927
imp 7928 89
imp 113 7810
imp 7929 7930
all 7931
spec 130 6 2250
spec 7932 1 7933
spec 7827 5 7934
= 1721 132
imp 7936 89
all 7937
imp 7938 89
imp 1769 1738
imp 7940 89
imp 7941 89
imp 237 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7838 4775
imp 7951 89
imp 7952 89
imp 237 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 7825
imp 7950 7962
imp 7939 7963
imp 2704 7964
= 2081 257
imp 7966 89
all 7967
imp 7968 89
imp 1720 2744
imp 7970 89
imp 7971 89
imp 237 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 191
imp 3475 7981
imp 7969 7982
imp 2763 7983
all 7984
= 1955 117
imp 7986 89
all 7987
imp 7988 89
imp 3520 2842
imp 7989 7990
imp 2813 7991
all 7992
all 7993
spec 2902 117 2903
spec 7994 17 7995
spec 7985 5 7996
spec 7965 1 7997
mp 1251 7998 2250
mp 912 7999 2250
mp 1212 8000 2250
mp 1226 8001 2250
mp 191 7935 8002
spec 115 1 2250
spec 114 5 8004
subst 2580 5 1 2250 2582
mp 1392 8005 8006
mp 209 8003 8007
mp 7924 7925 8008
intro 8009
mp 7912 7920 8010
mp 5979 7911 8011
intro 8012
intro 8013
intro 8014
intro 8015
gen 8016
gen 8017
gen 8018
gen 8019
gen 8020
mp 1848 7794 8021
intro 8022
imp 209 89
spec 621 1 2250
spec 620 5 8025
mp 8024 8026 2250
mp 191 2250 8027
intro 8028
dne 8029
intro 8030
gen 8031
gen 8032
mp 1838 8023 8033
intro 8034
= 3978 257
imp 3421 8036
imp 3427 1692
imp 8038 89
imp 8037 8039
imp 8040 89
= 222 1724
imp 8042 89
all 8043
imp 8044 89
+ 1729 51
= 17 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8045 8051
imp 8052 89
imp 8053 89
imp 3235 8054
imp 8055 89
imp 8056 89
imp 237 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 5044
imp 7950 8066
imp 8041 8067
= 4076 574
imp 3454 8069
imp 3460 2929
imp 8071 89
imp 8070 8072
imp 8073 89
= 2081 2128
imp 8075 89
all 8076
imp 8077 89
+ 2133 574
= 17 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8078 8084
imp 8085 89
imp 8086 89
imp 2780 8087
imp 8088 89
imp 8089 89
imp 237 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 3286 5133
imp 8098 8099
imp 8074 8100
all 8101
= 5191 581
imp 3482 8103
imp 3489 3977
imp 8105 89
imp 8104 8106
imp 8107 89
imp 3496 5032
imp 8109 89
imp 8110 89
imp 237 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 4256 3509
imp 8120 89
imp 8121 89
imp 237 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 5213
imp 8119 8131
imp 8108 8132
all 8133
all 8134
= 3978 752
imp 3528 8136
imp 3535 1692
imp 8138 89
imp 8137 8139
imp 8140 89
= 1721 3804
imp 8142 89
all 8143
imp 8144 89
+ 3809 257
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8145 8151
imp 8152 89
imp 8153 89
imp 3801 8154
imp 8155 89
imp 8156 89
imp 237 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 4320 1794
imp 8165 8166
imp 8141 8167
all 8168
all 8169
all 8170
= 294 1750
imp 8172 89
all 8173
imp 8174 89
= 3978 785
imp 8175 8176
= 6167 51
imp 8178 89
all 8179
imp 8180 89
imp 8181 1692
imp 8182 89
imp 8177 8183
imp 8184 89
imp 6233 1738
imp 8186 89
imp 8187 89
imp 237 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 3235 1782
imp 8197 89
imp 8198 89
imp 237 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 1794
imp 8196 8208
imp 8185 8209
all 8210
all 8211
all 8212
all 8213
= 1679 1701
imp 8215 89
all 8216
imp 8217 89
= 1684 1750
imp 8218 8219
= 6208 574
imp 8221 89
all 8222
imp 8223 89
imp 8224 1692
imp 8225 89
imp 8220 8226
imp 8227 89
imp 6230 1795
imp 8228 8229
all 8230
all 8231
all 8232
all 8233
all 8234
spec 1803 132 2250
spec 8235 51 8236
spec 8214 117 8237
spec 8171 17 8238
spec 8135 5 8239
spec 8102 51 8240
spec 8068 1 8241
mp 1817 8242 2250
mp 1212 8243 2250
mp 3221 8244 3350
mp 1826 8245 2250
intro 8246
intro 8247
intro 8248
gen 8249
gen 8250
gen 8251
gen 8252
gen 8253
mp 1834 8035 8254
intro 8255
imp 1683 89
mp 900 2250 2250
intro 8258
intro 8259
mp 902 2250 8260
intro 8261
dne 8262
imp 7879 8087
imp 8264 89
imp 8265 89
imp 237 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 2804 697
imp 8274 8275
imp 2077 2867
all 8277
all 8278
imp 8279 3509
imp 8280 89
imp 8281 89
imp 237 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 3775 113
imp 8290 8291
all 8292
imp 3872 1084
imp 8294 89
imp 8295 89
imp 237 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 2895 113
imp 8304 8305
all 8306
all 8307
imp 3928 1084
imp 8309 89
imp 8310 89
imp 237 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 1412
all 8320
all 8321
all 8322
imp 4109 8323
spec 1418 574 2250
spec 8324 257 8325
= 1955 574
imp 8327 89
all 8328
imp 8329 89
= 1687 1722
imp 8331 89
all 8332
imp 8333 89
= 3485 1922
imp 8335 89
all 8336
imp 8337 89
imp 4700 4109
imp 8338 8339
= 3531 17
imp 8341 89
all 8342
imp 8343 89
= 3531 5
imp 8345 89
all 8346
imp 8347 89
imp 113 8348
imp 8344 8349
all 8350
spec 130 574 2250
spec 8351 851 8352
spec 8340 257 8353
spec 107 574 2250
mp 8334 8354 8355
imp 4099 89
= 7 581
imp 8358 89
all 8359
imp 8360 89
imp 8357 8361
spec 621 257 2250
spec 8362 574 8363
mp 8257 8364 2250
mp 8330 8356 8365
mp 1691 8326 8366
spec 8308 132 8367
spec 8293 17 8368
spec 8276 5 8369
mp 1749 8370 2250
mp 1793 8371 2250
mp 122 8263 8372
subst 1392 1 0 8373 7222
spec 92 117 2250
subst 5132 0 1 8374 8375
mp 1540 2250 8376
intro 8377
imp 5979 434
imp 137 196
imp 8380 89
imp 8379 8381
imp 8382 89
imp 8383 5132
+ 132 1460
= 1557 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
+ 132 1609
= 8393 1621
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 5124 123
imp 5119 196
imp 8402 89
imp 8401 8403
imp 8404 89
imp 8405 5212
all 8406
imp 8400 8407
imp 1536 6154
all 8409
imp 1655 8410
all 8411
spec 1545 117 2250
spec 8412 5 8413
spec 8408 17 8414
= 1610 1621
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
+ 17 1609
+ 257 1611
= 8423 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8422 8431
+ 17 1645
+ 117 1647
= 8433 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 1655 8441
all 8442
spec 1505 117 2250
spec 8443 17 8444
spec 8432 5 8445
imp 2804 8422
imp 8274 8447
imp 3775 1655
imp 8290 8449
all 8450
* 752 5
+ 117 8452
+ 17 5580
= 8453 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 2895 8461
imp 8304 8462
all 8463
all 8464
+ 752 1457
+ 581 1460
= 8466 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
+ 785 1609
= 8475 1621
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
* 785 5
+ 117 8483
+ 17 5730
= 8484 8485
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 1046 8492
imp 8319 8493
all 8494
all 8495
all 8496
imp 8482 8497
* 1750 5
+ 117 8499
+ 17 5862
= 8500 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 1046 8508
imp 1411 8509
all 8510
all 8511
all 8512
imp 1655 8513
all 8514
spec 1663 117 2250
spec 8515 574 8516
spec 8498 257 8517
imp 6021 1680
imp 6028 196
imp 8520 89
imp 8519 8521
imp 8522 89
+ 785 69
+ 752 70
= 8524 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8523 8532
= 8 752
imp 8534 89
all 8535
imp 8536 89
= 25 785
imp 8538 89
all 8539
imp 8540 89
imp 8541 8534
imp 8344 196
imp 8543 89
imp 8542 8544
imp 8545 89
+ 1750 69
= 8547 1666
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8546 8554
all 8555
imp 8537 8556
spec 1677 574 2250
spec 8557 257 8558
mp 1683 8559 2250
spec 8533 117 8560
mp 1696 8561 2250
mp 8474 8518 8562
spec 8465 132 8563
spec 8451 17 8564
spec 8448 5 8565
mp 1749 8566 2250
mp 1793 8567 2250
mp 1477 8446 8568
mp 8392 8415 8569
spec 8384 1 8570
mp 903 8571 2250
mp 1540 2250 8572
intro 8573
mp 8257 8378 8574
intro 8575
dne 8576
intro 8577
intro 8578
intro 8579
intro 8580
gen 8581
gen 8582
gen 8583
gen 8584
gen 8585
gen 8586
gen 8587
mp 1804 8256 8588
intro 8589
+ 117 1273
+ 17 59
= 8591 8592
imp 8593 89
all 8594
imp 8595 89
spec 1671 0 2250
* 1 0
+ 17 8598
+ 5 52
= 8599 8600
spec 8594 51 2250
= 8591 1
= 18 1
+ 17 1306
= 1 8605
= 8605 1
= 25 42
spec 15 5 2250
spec 8608 1 8609
= 8605 25
spec 53 1 2250
refl 8600
law 8613
subst 8611 52 1 8612 8614
subst 8607 8 13 8610 8615
subst 8606 8600 13 8616 8614
subst 8604 13 8600 8617 8610
= 1 18
mp 899 2250 2250
intro 8620
intro 8621
mp 902 2250 8622
intro 8623
dne 8624
mp 437 8625 2250
refl 8
law 8627
subst 8619 8 17 8626 8628
subst 2955 8 8600 8618 8629
= 8591 118
mul0 1
law 8632
refl 8599
law 8634
subst 8631 8598 0 8633 8635
subst 8603 7506 17 7512 8636
subst 8603 17 8600 8630 8637
mp 8601 8602 8638
intro 8639
mp 8596 8597 8640
intro 8641
intro 8642
gen 8643
intro 8644
gen 8645
gen 8646
mp 1678 8590 8647
intro 8648
imp 7252 1117
all 8650
all 8651
= 624 7258
imp 8653 89
all 8654
imp 8655 89
+ 7263 132
= 17 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8656 8662
imp 8663 89
imp 8664 89
imp 8652 8665
imp 8666 89
imp 8667 89
imp 237 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 7283 1655
imp 8676 8677
all 8678
all 8679
imp 1659 8680
all 8681
imp 7216 1628
imp 3640 8683
all 8684
all 8685
ind 1659
mp 3640 3654 2250
subst 2580 5 51 8688 2582
+ 51 1645
= 8690 1648
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 3616 957
imp 8698 89
imp 8699 89
imp 237 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 969
spec 971 17 2250
spec 8709 1 8710
mp 7216 8711 2250
subst 1392 1 51 8712 7222
= 8433 1648
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
spec 1555 132 2250
spec 8720 51 8721
subst 8697 51 1 8713 8722
subst 8441 51 5 8689 8723
intro 8724
intro 8725
gen 8726
gen 8727
mp 8686 8687 8728
= 17 7332
imp 8730 89
imp 7961 8731
imp 8732 89
imp 8733 89
all 8734
= 174 1922
imp 8736 89
all 8737
imp 8738 89
imp 8739 1766
all 8740
all 8741
s 851
* 8743 5
s 8744
= 727 8745
imp 8746 89
all 8747
imp 8748 89
* 1 8745
+ 8750 117
= 17 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8749 8756
imp 8757 89
imp 8758 89
imp 8742 8759
imp 8760 89
imp 8761 89
imp 237 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
* 1 574
= 5 8771
imp 8772 89
imp 7980 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8770 8778
imp 855 1717
all 8780
all 8781
imp 8782 985
imp 8783 89
imp 8784 89
imp 237 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
* 1 581
= 5 8794
imp 8795 89
imp 2841 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8793 8801
all 8802
spec 1057 132 2250
spec 8803 17 8804
spec 8779 5 8805
mp 8676 8806 2250
+ 132 8452
+ 117 5580
= 8808 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 2755 8731
imp 8817 89
imp 8818 89
all 8819
imp 8739 1117
all 8821
all 8822
= 624 8745
imp 8824 89
all 8825
imp 8826 89
+ 8750 132
= 17 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8827 8833
imp 8834 89
imp 8835 89
imp 8823 8836
imp 8837 89
imp 8838 89
imp 237 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
= 174 2082
imp 8848 89
all 8849
imp 8850 89
imp 8851 1766
all 8852
all 8853
s 1722
* 8855 5
s 8856
= 727 8857
imp 8858 89
all 8859
imp 8860 89
* 1 8857
+ 8862 117
= 17 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8861 8868
imp 8869 89
imp 8870 89
imp 8854 8871
imp 8872 89
imp 8873 89
imp 237 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 2804 8773
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8882 8887
spec 8803 117 8804
spec 8888 5 8889
mp 8847 8890 2250
+ 257 8483
+ 132 5730
= 8892 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
+ 17 8499
+ 257 5862
= 8901 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
refl 117
law 8910
subst 2302 117 926 2250 8911
* 132 785
+ 8913 8499
= 8914 8501
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
refl 17
law 8922
subst 2178 17 7332 2250 8923
+ 752 8483
+ 581 5730
= 8925 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
+ 132 8499
+ 117 5862
= 8934 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
+ 785 8499
= 8943 8501
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
+ 411 5862
= 8914 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8950 8958
imp 8942 8959
+ 257 6560
* 1701 1
+ 132 8962
= 8961 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
+ 117 6560
+ 17 8962
= 8971 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
+ 1140 6560
+ 151 8962
= 8980 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8979 8988
imp 8970 8989
all 8990
* 1902 5
+ 574 8992
* 1902 1
+ 132 8994
= 8993 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
+ 117 8992
+ 17 8994
= 9003 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
* 574 117
+ 9012 8992
+ 151 8994
= 9013 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9011 9021
imp 9002 9022
all 9023
all 9024
* 1995 5
+ 257 9026
* 1995 1
+ 132 9028
= 9027 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
+ 117 9026
+ 17 9028
= 9037 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
+ 1140 9026
+ 151 9028
= 9046 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9045 9054
imp 9036 9055
all 9056
all 9057
all 9058
spec 1643 581 2250
spec 9059 5 9060
spec 9025 1 9061
spec 8991 574 9062
spec 8960 257 9063
= 1721 2128
imp 9065 89
all 9066
imp 9067 89
+ 2133 257
= 17 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
imp 9076 89
imp 7879 9077
imp 9078 89
imp 9079 89
imp 237 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
= 8934 8501
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 2804 9095
imp 9088 9096
imp 3775 8979
imp 8290 9098
all 9099
spec 9100 5 2250
spec 9097 1 9101
mp 7868 9102 2250
mp 2755 9103 2250
mp 8492 9064 9104
mp 8933 9105 2250
subst 8921 7332 17 8924 9106
subst 8909 926 117 8912 9107
intro 9108
mp 8730 2250 2250
intro 9110
intro 9111
mp 8817 2250 9112
intro 9113
dne 9114
mp 8730 9109 9115
intro 9116
mp 2755 2250 2250
intro 9118
intro 9119
mp 8817 2250 9120
intro 9121
dne 9122
mp 2755 9117 9123
intro 9124
mp 8818 9125 2250
mp 8900 2250 9126
intro 9127
gen 9128
mp 8820 8891 9129
intro 9130
dne 9131
intro 9132
mp 8732 2250 9112
intro 9134
dne 9135
mp 8730 9133 9136
intro 9137
mp 7961 2250 2250
intro 9139
intro 9140
mp 8732 2250 9141
intro 9142
dne 9143
mp 7961 9138 9144
intro 9145
mp 8733 9146 2250
mp 8816 2250 9147
intro 9148
gen 9149
mp 8735 8807 9150
intro 9151
dne 9152
intro 9153
intro 9154
gen 9155
gen 9156
intro 9157
gen 9158
mp 8682 8729 9159
intro 9160
gen 9161
gen 9162
gen 9163
mp 1664 8649 9164
intro 9165
+ 7542 1609
= 9167 1630
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
+ 7542 1611
= 1629 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
+ 1857 1645
* 257 132
+ 9184 1647
= 9183 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
+ 9184 1645
= 9193 1648
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
= 9183 1648
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9200 9207
imp 9192 9208
+ 7623 8452
= 9210 8809
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
= 9210 8454
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 8461 9224
imp 9217 9225
all 9226
+ 132 8483
+ 117 5730
= 9228 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
= 9228 8485
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 8492 9243
imp 9236 9244
all 9245
all 9246
spec 1577 132 2250
spec 9247 153 9248
spec 9227 69 9249
spec 9209 70 9250
+ 574 1645
+ 257 1647
= 9252 9253
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
* 574 17
+ 9261 1645
* 257 17
+ 9263 1647
= 9262 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9260 9271
+ 581 8452
= 9273 8809
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
* 581 17
+ 9281 8452
+ 411 5580
= 9282 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9280 9290
all 9291
+ 151 8483
+ 411 5730
= 9293 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9236 9301
all 9302
all 9303
spec 1591 132 2250
spec 9304 117 9305
spec 9292 17 9306
spec 9272 5 9307
mp 1619 9308 2250
mp 9182 9251 9309
+ 132 1645
= 9311 8434
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
+ 1593 1645
+ 1595 1647
= 9319 9320
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9318 9327
+ 257 8452
= 9329 8809
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
* 17 257
+ 9337 8452
+ 1595 5580
= 9338 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9336 9346
all 9347
+ 1593 8483
+ 1595 5730
= 9349 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9236 9357
all 9358
all 9359
spec 1607 132 2250
spec 9360 5 9361
spec 9348 1 9362
spec 9328 17 9363
mp 1628 9364 2250
mp 9174 9310 9365
intro 9366
intro 9367
gen 9368
gen 9369
gen 9370
gen 9371
gen 9372
mp 1644 9166 9373
intro 9374
+ 859 1609
* 117 132
+ 9377 1611
= 9376 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
* 132 574
+ 9386 1645
* 132 257
+ 9388 1647
= 9387 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
* 574 411
+ 859 9397
= 9398 9378
imp 9399 89
all 9400
imp 9401 89
spec 9394 69 2250
* 257 69
+ 1593 9404
* 257 70
+ 1595 9406
= 9405 9407
spec 9400 70 2250
= 9398 1
* 17 1469
+ 257 9261
* 117 9412
= 9413 1
* 17 1470
* 117 8393
= 9416 1
* 1 9337
+ 9418 1595
* 574 153
+ 9377 9420
= 1 9421
= 9421 1
+ 1595 9418
+ 9377 1
+ 1 9377
= 9425 9426
spec 15 1595 2250
spec 9427 9418 9428
= 9421 9425
= 9420 1
* 1 17
* 257 9432
* 5 117
* 574 9434
= 9435 1
* 1 9263
* 5 9012
= 9438 59
= 1611 8771
spec 66 257 2250
spec 9440 17 9441
refl 9437
law 9443
subst 9439 9263 9337 9442 9444
* 7332 17
* 926 1
* 5 1611
= 9447 9448
spec 86 1 2250
spec 85 257 9450
spec 9449 17 9451
* 1460 17
* 1609 117
= 9454 1047
spec 9440 1 9441
refl 9453
law 9457
subst 9455 1460 7332 9456 9458
= 1 9454
* 1609 1
* 574 59
= 9461 9462
* 1645 1
* 581 59
= 9464 9465
all 9466
spec 86 257 2250
spec 9467 1 9468
spec 9463 17 9469
subst 9460 9453 9433 9470 9458
subst 9436 9453 9446 9459 9471
subst 9436 9446 9437 9452 9472
subst 9436 9437 9418 9445 9473
= 9420 1611
= 316 1047
spec 66 17 2250
spec 9476 1 9477
refl 9406
law 9479
subst 9475 70 9432 9478 9480
subst 9431 9433 9418 9474 9481
refl 9407
law 9483
subst 9430 9406 9418 9482 9484
subst 9423 9424 9419 9429 9485
subst 9422 9407 9419 9486 9484
+ 7332 117
* 17 9488
+ 926 132
* 117 9490
= 9491 1
* 17 7332
+ 9493 1595
* 117 926
+ 9495 9377
= 9496 9426
= 9495 1
* 9432 257
* 9434 1
* 5 316
= 9500 9501
spec 85 17 9450
spec 9502 257 9503
* 70 257
* 153 574
= 9506 8771
refl 9505
law 9508
subst 9507 70 9432 9478 9509
= 1 9506
* 153 1
* 117 59
= 9512 9513
* 1483 1
* 132 59
= 9515 9516
all 9517
spec 86 17 2250
spec 9518 1 9519
spec 9514 257 9520
subst 9511 9505 9493 9521 9509
subst 9498 9505 9499 9510 9522
subst 9498 9499 9418 9504 9523
refl 9494
law 9525
subst 9497 9493 9418 9524 9526
+ 926 1
* 117 9528
+ 9495 316
= 9529 9530
* 132 8
+ 1483 1485
= 9532 9533
all 9534
spec 74 17 2250
spec 9535 7332 9536
spec 9531 117 9537
subst 9492 9494 9419 9527 9538
= 9416 316
= 8393 1
+ 117 7332
+ 1 132
= 133 9543
spec 15 117 2250
spec 9544 7332 9545
= 8393 133
refl 1470
law 9548
subst 9547 1460 7332 9456 9549
subst 9541 9542 9488 9546 9550
refl 9415
law 9552
subst 9540 1470 9488 9551 9553
subst 9417 9489 9419 9539 9554
subst 9417 9419 9407 9487 9555
= 9413 316
refl 9411
law 9558
subst 9557 1469 1470 2250 9559
subst 9414 9415 9407 9556 9560
* 5 9337
+ 9562 1593
= 1 9413
+ 258 132
* 17 9565
* 17 574
+ 9567 257
* 117 9568
= 9569 1
* 17 258
+ 9571 1593
* 117 9567
+ 9573 859
+ 1 859
= 9574 9575
= 9573 1
* 5 17
* 9578 257
* 1595 1
* 17 316
= 9580 9581
all 9514
spec 86 5 2250
spec 9583 17 9584
spec 9582 257 9585
* 69 257
* 411 574
= 9588 8771
spec 9476 5 9477
refl 9587
law 9591
subst 9589 69 9578 9590 9592
= 1 9588
* 411 1
* 117 70
= 9595 9596
spec 9518 5 9519
spec 9597 257 9598
subst 9594 9587 9571 9599 9592
subst 9577 9587 9579 9593 9600
subst 9577 9579 9562 9586 9601
refl 9572
law 9603
subst 9576 9571 9562 9602 9604
+ 9567 1
* 117 9606
+ 9573 316
= 9607 9608
spec 9535 258 9536
spec 9609 132 9610
subst 9570 9572 9563 9605 9611
= 9412 1
+ 132 258
spec 7460 258 7461
= 9412 1808
spec 9440 5 9441
refl 1469
law 9618
subst 9616 1457 258 9617 9619
subst 9613 9614 9565 9615 9620
subst 9557 1469 9565 9621 9559
subst 9414 9566 9563 9612 9622
subst 9564 9411 9563 9623 9559
+ 1593 9562
+ 859 1
= 9626 9575
spec 15 1593 2250
spec 9627 9562 9628
= 9398 9626
= 9397 1
* 257 9578
* 574 1595
= 9633 1
* 5 9263
* 17 9012
= 9636 70
refl 9635
law 9638
subst 9637 9263 9337 9442 9639
* 258 17
* 9567 1
* 17 1611
= 9642 9643
spec 9583 257 9584
spec 9644 17 9645
* 1457 17
* 9261 117
= 9648 1047
refl 9647
law 9650
subst 9649 1457 258 9617 9651
= 1 9648
* 9261 1
* 574 70
= 9654 9655
spec 9467 5 9468
spec 9656 17 9657
subst 9653 9647 9632 9658 9651
subst 9634 9647 9641 9652 9659
subst 9634 9641 9635 9646 9660
subst 9634 9635 9562 9640 9661
= 9397 1611
refl 9404
law 9664
subst 9663 69 9578 9590 9665
subst 9631 9632 9562 9662 9666
refl 9405
law 9668
subst 9630 9404 9562 9667 9669
subst 9410 9625 9563 9629 9670
subst 9410 9563 9411 9624 9671
subst 9410 9411 9407 9561 9672
mp 9408 9409 9673
intro 9674
mp 9402 9403 9675
intro 9676
mp 9396 2250 9677
intro 9678
gen 9679
mp 1473 2250 9680
intro 9681
dne 9682
mp 9385 2250 9683
intro 9684
gen 9685
mp 1476 2250 9686
intro 9687
dne 9688
intro 9689
gen 9690
gen 9691
gen 9692
gen 9693
mp 1608 9375 9694
intro 9695
+ 1140 9397
= 9697 9175
imp 9698 89
all 9699
imp 9700 89
spec 9190 69 2250
+ 151 9404
+ 411 9406
= 9703 9704
spec 9699 70 2250
= 9697 1
* 1469 17
* 9412 117
= 9709 1
* 1470 17
* 8393 117
= 9712 1
+ 7542 9420
= 1 9714
= 9714 1
+ 1 9420
= 9714 9717
= 1485 7295
spec 66 117 2250
spec 9719 17 9720
refl 9704
law 9722
subst 9718 411 1595 9721 9723
subst 9716 9407 9424 9485 9724
subst 9716 9424 9419 9429 9725
subst 9715 9704 9419 9726 9723
* 9488 17
* 9490 117
= 9729 1
+ 9446 411
* 926 117
+ 9732 7542
= 9733 1
+ 9418 411
* 117 574
* 5 9736
+ 9737 7542
+ 9737 1
= 9738 9739
refl 9735
law 9741
subst 9740 411 1595 9721 9742
+ 1 7542
= 9733 9744
= 9732 1
subst 9746 9437 9418 9445 9452
refl 9731
law 9748
subst 9745 9446 9418 9747 9749
subst 9734 9735 9419 9743 9750
* 9490 1
+ 9447 1485
= 9752 9753
* 17 581
+ 9755 5
* 9756 1
* 9755 1
+ 9758 59
= 9757 9759
all 9760
spec 80 7332 2250
spec 9761 117 9762
spec 9754 17 9763
subst 9730 9731 9419 9751 9764
= 9712 1047
refl 9711
law 9767
subst 9766 1470 9488 9551 9768
subst 9713 9728 9419 9765 9769
subst 9713 9419 9704 9727 9770
= 9709 1047
refl 9708
law 9773
subst 9772 1469 1470 2250 9774
subst 9710 9711 9704 9771 9775
= 1 9709
* 9565 17
* 9568 117
= 9779 1
+ 9641 151
* 9567 117
+ 9782 1140
= 9783 1
+ 9562 151
* 17 9736
+ 9786 1140
+ 9786 1
= 9787 9788
refl 9785
law 9790
subst 9789 151 1593 7473 9791
= 9783 7477
= 9782 1
subst 9794 9635 9562 9640 9646
refl 9781
law 9796
subst 9793 9641 9562 9795 9797
subst 9784 9785 9563 9792 9798
* 9568 1
+ 9642 1460
= 9800 9801
* 117 581
+ 9803 5
* 9804 1
* 9803 1
+ 9806 59
= 9805 9807
all 9808
spec 80 258 2250
spec 9809 132 9810
spec 9802 17 9811
subst 9780 9781 9563 9799 9812
subst 9772 1469 9565 9621 9774
subst 9710 9778 9563 9813 9814
subst 9777 9708 9563 9815 9774
+ 1 9397
= 9697 9817
refl 9703
law 9819
subst 9818 151 1593 7473 9820
subst 9707 9405 9625 9670 9821
subst 9707 9625 9563 9629 9822
subst 9707 9563 9708 9816 9823
subst 9707 9708 9704 9776 9824
mp 9705 9706 9825
intro 9826
mp 9701 9702 9827
intro 9828
mp 9192 2250 9829
intro 9830
gen 9831
mp 1473 2250 9832
intro 9833
dne 9834
mp 9182 2250 9835
intro 9836
gen 9837
mp 1476 2250 9838
intro 9839
dne 9840
intro 9841
gen 9842
gen 9843
gen 9844
gen 9845
mp 1592 9696 9846
intro 9847
+ 117 1611
= 1610 9849
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
+ 132 1647
= 9252 9857
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
+ 257 1645
= 9865 9857
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
+ 257 5580
= 9273 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
+ 574 5730
= 8925 9880
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
* 752 138
+ 581 9888
= 9889 9872
imp 9890 89
all 9891
imp 9892 89
spec 9885 140 2250
* 581 140
+ 574 9895
* 581 25
+ 132 9897
= 9896 9898
spec 9891 25 2250
= 9889 1
* 581 117
+ 574 9902
+ 9903 1645
* 752 132
+ 581 9905
* 752 17
+ 9906 9907
= 9908 1
+ 257 9281
+ 9910 1645
* 752 117
+ 574 9912
+ 9913 9907
= 9914 1
+ 9865 9281
+ 574 9907
+ 9917 9912
= 9918 1
+ 9857 9281
+ 9329 9912
= 9921 1
+ 9755 132
+ 8794 9923
* 752 140
+ 257 9925
= 1 9926
= 9926 1
+ 8794 9755
+ 132 9929
* 117 752
+ 1001 9931
+ 257 9932
= 9933 1
+ 132 9755
+ 8794 9935
+ 257 9931
+ 1001 9937
+ 1001 1
= 9938 9939
spec 7460 9755 7461
refl 9936
law 9942
subst 9940 9935 9923 9941 9943
+ 257 9939
+ 1001 1808
= 9945 9946
+ 574 8
+ 5 1679
= 9948 9949
all 9950
spec 34 132 2250
spec 9951 8794 9952
spec 9947 9755 9953
subst 9934 9936 9924 9944 9954
= 9926 1808
= 9925 1
* 581 42
+ 5 117
* 752 9959
= 9960 1
+ 1647 9281
+ 8452 9912
= 9963 1
+ 8794 9281
+ 1001 9912
= 9966 9939
* 1 752
= 5580 9968
spec 66 581 2250
spec 9969 17 9970
refl 9965
law 9972
subst 9967 9281 9755 9971 9973
+ 1 9912
= 9963 9975
spec 9969 1 9970
refl 9962
law 9978
subst 9976 1647 8794 9977 9979
subst 9964 9965 9929 9974 9980
* 752 8
+ 8452 5580
= 9982 9983
* 785 8
+ 8483 5730
= 9985 9986
all 9987
spec 74 581 2250
spec 9988 1 9989
spec 9984 17 9990
subst 9961 9962 9929 9981 9991
= 9925 5580
spec 7500 1 7501
refl 9897
law 9995
subst 9993 25 42 9994 9996
subst 9957 9958 9929 9992 9997
refl 9898
law 9999
subst 9956 9897 9929 9998 10000
subst 9928 9930 9924 9955 10001
subst 9927 9898 9924 10002 10000
+ 8794 132
+ 10004 9755
+ 1001 257
+ 10006 9931
= 10007 1
+ 10006 1
= 10009 9946
* 17 785
+ 10011 5
+ 10012 1
+ 10011 8
= 10013 10014
all 10015
spec 23 8794 2250
spec 10016 132 10017
spec 10010 9755 10018
subst 10008 9936 9924 9944 10019
+ 10004 9281
+ 10006 9912
= 10022 10009
refl 10021
law 10024
subst 10023 9281 9755 9971 10025
= 9921 9975
= 9329 1
+ 132 8794
spec 7460 8794 7461
= 9329 1808
refl 9857
law 10032
subst 10031 1647 8794 9977 10033
subst 10028 10029 10004 10030 10034
refl 9920
law 10036
subst 10027 9857 10004 10035 10037
subst 9922 10021 10005 10026 10038
subst 9922 10005 9924 10020 10039
subst 9922 9924 9898 10003 10040
= 9918 9975
refl 9916
law 10043
subst 10042 9865 9857 2250 10044
subst 9919 9920 9898 10041 10045
+ 9755 257
+ 820 10047
= 1 9918
+ 820 257
+ 10050 9755
* 17 752
+ 10052 574
+ 10053 9931
= 10054 1
+ 257 9755
+ 820 10056
+ 574 9931
+ 10052 10058
+ 10052 1
= 10059 10060
+ 1 574
= 1679 10062
spec 15 257 2250
spec 10063 9755 10064
refl 10057
law 10066
subst 10061 10056 10047 10065 10067
+ 10053 1
+ 10052 1679
= 10069 10070
* 117 785
+ 10072 5
+ 10073 1
+ 10072 8
= 10074 10075
all 10076
spec 23 820 2250
spec 10077 257 10078
spec 10071 9755 10079
subst 10055 10057 10048 10068 10080
+ 10050 9281
+ 10053 9912
= 10083 10069
refl 10082
law 10085
subst 10084 9281 9755 9971 10086
= 9917 1
+ 257 820
spec 10063 820 10064
= 9917 1679
spec 9969 5 9970
refl 9865
law 10093
subst 10091 1645 820 10092 10094
subst 10088 10089 10050 10090 10095
subst 10042 9865 10050 10096 10044
subst 9919 10082 10051 10087 10097
subst 9919 10051 10048 10081 10098
subst 10049 9916 10048 10099 10044
+ 10047 820
+ 9931 574
+ 10102 10052
= 10103 1
+ 9755 10050
+ 9931 10060
+ 9931 1
+ 10052 10107
= 10106 10108
+ 8913 8
+ 8913 1
+ 5 10111
= 10110 10112
all 10113
spec 34 9755 2250
spec 10114 820 10115
spec 10109 257 10116
+ 9755 10089
+ 574 10052
+ 9931 10119
= 10120 10107
refl 10118
law 10122
subst 10121 10089 10050 10090 10123
+ 10102 1
+ 9931 1679
= 10125 10126
+ 8913 5
+ 10128 1
= 10129 10110
all 10130
spec 23 9755 2250
spec 10131 257 10132
spec 10127 820 10133
subst 10104 10118 10105 10124 10134
subst 10104 10105 10048 10117 10135
+ 10047 1645
+ 10102 9907
= 10138 10125
refl 10137
law 10140
subst 10139 1645 820 10092 10141
+ 1 9907
= 9914 10143
= 9913 1
= 9913 1679
refl 9910
law 10147
subst 10146 9281 9755 9971 10148
subst 10145 10056 10047 10065 10149
refl 9911
law 10151
subst 10144 9910 10047 10150 10152
subst 9915 10137 10101 10142 10153
subst 9915 10101 10048 10136 10154
subst 9915 10048 9916 10100 10155
subst 9915 9916 9898 10046 10156
= 9908 10143
refl 9904
law 10159
subst 10158 9903 9910 2250 10160
subst 9909 9911 9898 10157 10161
+ 9803 574
+ 820 10163
= 1 9908
+ 10163 820
* 132 752
+ 10167 581
+ 10168 10052
= 10169 1
+ 820 574
+ 9803 10171
+ 10167 10060
+ 10167 1
+ 10052 10174
= 10173 10175
* 257 785
+ 10177 8
+ 10177 1
+ 5 10179
= 10178 10180
all 10181
spec 34 9803 2250
spec 10182 820 10183
spec 10176 574 10184
+ 574 820
+ 9803 10186
+ 581 10052
+ 10167 10188
= 10189 10174
+ 1 581
= 1687 10191
spec 15 574 2250
spec 10192 820 10193
refl 10187
law 10195
subst 10190 10186 10171 10194 10196
+ 10168 1
+ 10167 1687
= 10198 10199
+ 10177 5
+ 10201 1
= 10202 10178
all 10203
spec 23 9803 2250
spec 10204 574 10205
spec 10200 820 10206
subst 10170 10187 10172 10197 10207
subst 10170 10172 10164 10185 10208
+ 10163 1645
+ 10168 9907
= 10211 10198
refl 10210
law 10213
subst 10212 1645 820 10092 10214
= 9906 1
+ 574 9803
spec 10192 9803 10193
= 9906 1687
spec 9969 117 9970
refl 9903
law 10221
subst 10219 9902 9803 10220 10222
subst 10216 10217 10163 10218 10223
subst 10158 9903 10163 10224 10160
subst 9909 10210 10166 10215 10225
subst 9909 10166 10164 10209 10226
subst 10165 9904 10164 10227 10160
+ 820 9803
+ 574 10229
+ 10052 10167
+ 581 10231
= 10232 1
+ 820 10217
+ 581 10167
+ 10052 10235
= 10236 10060
refl 10234
law 10238
subst 10237 10217 10163 10218 10239
+ 581 10060
+ 10052 1687
= 10241 10242
+ 752 8
+ 5 3485
= 10244 10245
all 10246
spec 34 574 2250
spec 10247 820 10248
spec 10243 9803 10249
subst 10233 10234 10164 10240 10250
= 9889 1687
= 9888 1
* 581 9959
* 752 1456
= 10255 1
+ 1645 9902
+ 9907 9905
= 10258 1
+ 820 9902
+ 10052 9905
= 10261 10060
refl 10260
law 10263
subst 10262 9902 9803 10220 10264
+ 1 9905
= 10258 10266
refl 10257
law 10268
subst 10267 1645 820 10092 10269
subst 10259 10260 10229 10265 10270
* 752 25
+ 9907 5580
= 10272 10273
spec 9988 5 9989
spec 10274 117 10275
subst 10256 10257 10229 10271 10276
= 9888 5580
spec 9544 5 9545
refl 9895
law 10280
subst 10278 140 9959 10279 10281
subst 10253 10254 10229 10277 10282
refl 9896
law 10284
subst 10252 9895 10229 10283 10285
subst 9901 10230 10164 10251 10286
subst 9901 10164 9904 10228 10287
subst 9901 9904 9898 10162 10288
mp 9899 9900 10289
intro 10290
mp 9893 9894 10291
intro 10292
mp 9887 2250 10293
intro 10294
gen 10295
mp 9868 2250 10296
intro 10297
dne 10298
mp 9879 2250 10299
intro 10300
gen 10301
mp 9871 2250 10302
intro 10303
dne 10304
mp 9864 2250 10305
intro 10306
gen 10307
mp 1473 2250 10308
intro 10309
dne 10310
mp 9856 2250 10311
intro 10312
gen 10313
mp 1476 2250 10314
intro 10315
dne 10316
intro 10317
intro 10318
gen 10319
gen 10320
gen 10321
gen 10322
mp 1578 9848 10323
intro 10324
+ 5 7235
+ 5 70
= 10326 10327
imp 10328 89
all 10329
imp 10330 89
spec 1552 0 2250
+ 1 1273
= 10333 10333
spec 10329 0 2250
refl 10333
law 10336
mp 10334 10335 10337
intro 10338
mp 10331 10332 10339
intro 10340
gen 10341
gen 10342
mp 1556 10325 10343
intro 10344
imp 122 89
mp 1533 2250 2250
intro 10347
intro 10348
mp 1535 2250 10349
intro 10350
dne 10351
imp 697 89
imp 10353 426
spec 211 17 2250
spec 10354 5 10355
mp 10346 10356 2250
mp 437 10352 10357
subst 1392 1 0 10358 7222
subst 5132 0 1 10359 8375
mp 1540 2250 10360
intro 10361
+ 138 1460
= 1469 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10370 1540
imp 1540 10370
imp 10372 89
imp 10371 10373
+ 257 17
+ 10375 1611
= 1610 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 5132
imp 5132 10383
imp 10385 89
imp 10384 10386
imp 10387 89
+ 1515 1647
= 1646 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 5212
imp 5212 10396
imp 10398 89
imp 10397 10399
imp 10400 89
all 10401
spec 1530 117 2250
spec 10402 17 10403
spec 10388 1 10404
mp 10371 2250 2250
intro 10406
intro 10407
mp 10374 10405 10408
intro 10409
dne 10410
= 1 140
mp 1532 2250 2250
intro 10413
intro 10414
mp 1535 2250 10415
intro 10416
dne 10417
mp 122 10418 2250
refl 25
law 10420
subst 10412 25 5 10419 10421
subst 8422 5 25 10422 2250
mp 10370 10411 10423
mp 1540 2250 10424
intro 10425
mp 10346 10362 10426
intro 10427
dne 10428
intro 10429
gen 10430
intro 10431
gen 10432
gen 10433
gen 10434
mp 1546 10345 10435
intro 10436
+ 0 1485
= 1494 10438
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
+ 17 1457
+ 0 1460
= 10446 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 1540
spec 1454 17 2250
spec 10455 1 10456
+ 1515 1483
+ 7508 1485
= 10458 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
+ 1459 1457
+ 7506 1460
= 10467 10468
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
= 1557 10447
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10475 10482
+ 1456 1609
+ 1459 1611
= 10484 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
= 8393 9849
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10492 10499
all 10500
+ 1456 1645
+ 1459 1647
= 10502 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 9318
all 10511
all 10512
spec 1481 17 2250
spec 10513 1 10514
spec 10501 0 10515
spec 10483 5 10516
+ 1984 1457
= 10518 1558
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
+ 5 0
= 1 7506
add0 5
law 10528
refl 10526
law 10530
subst 10527 10526 5 10529 10531
= 10446 8385
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 1572 10539
= 8423 9849
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 1628 10547
all 10548
spec 1505 17 2250
spec 10549 5 10550
spec 10540 8 10551
mp 1523 10552 2250
subst 10539 8 8 8628 10553
subst 10525 5 10526 10532 10554
mp 10466 10517 10555
mp 10445 10457 10556
intro 10557
mp 1524 2250 10558
= 10458 1495
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
+ 1984 1460
= 10446 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10525 10574
spec 10549 8 10550
spec 10575 5 10576
+ 132 0
+ 10578 1460
= 10446 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10482 10475
imp 10499 10492
all 10588
imp 9318 10510
all 10590
all 10591
spec 1510 17 2250
spec 10592 1 10593
spec 10589 0 10594
spec 10587 5 10595
imp 1540 10454
spec 1513 17 2250
spec 10597 1 10598
mp 1433 10599 2250
mp 10445 10596 10600
subst 10586 8 8 8628 10601
subst 10525 10526 5 10529 10602
mp 10566 10577 10603
intro 10604
mp 1525 10559 10605
intro 10606
gen 10607
gen 10608
gen 10609
mp 1531 10437 10610
intro 10611
= 1484 10438
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
+ 17 7236
= 10620 1445
imp 10621 89
all 10622
imp 10623 89
spec 10617 0 2250
+ 0 70
= 10326 10626
spec 10622 1 2250
= 10620 1
= 153 1
+ 0 153
= 1 10631
= 10631 1
+ 0 9432
spec 3 9432 2250
= 10631 2
refl 10626
law 10637
subst 10636 70 9432 9478 10638
subst 10633 10634 9432 10635 10639
subst 10632 10626 9432 10640 10638
subst 10630 9432 10626 10641 9478
= 1 153
refl 70
law 10644
subst 10643 70 5 2250 10645
subst 2373 70 10626 10642 10646
= 10620 25
refl 10326
law 10649
subst 10648 7235 0 7239 10650
subst 10629 10526 5 10529 10651
subst 10629 5 10626 10647 10652
mp 10627 10628 10653
intro 10654
mp 10624 10625 10655
intro 10656
mp 10619 2250 10657
intro 10658
gen 10659
mp 1066 2250 10660
intro 10661
dne 10662
intro 10663
gen 10664
gen 10665
mp 1514 10612 10666
intro 10667
+ 117 257
+ 10669 1609
+ 117 132
+ 10671 1611
= 10670 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
+ 132 574
+ 10680 1645
+ 132 257
+ 10682 1647
= 10681 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
+ 10669 9261
= 10691 10672
imp 10692 89
all 10693
imp 10694 89
spec 10688 5 2250
spec 10693 1 2250
= 10691 1
+ 17 1469
+ 117 9412
= 10700 1
+ 17 1470
+ 117 8393
= 10703 1
+ 7332 1459
+ 10671 1609
= 1 10706
= 10706 1
+ 1459 7332
+ 10671 926
= 10710 1
+ 17 9488
+ 117 9528
+ 926 118
= 10713 10714
+ 132 8
+ 5 133
= 10716 10717
all 10718
spec 34 17 2250
spec 10719 7332 10720
spec 10715 117 10721
+ 17 9542
+ 132 926
+ 117 10724
= 10725 118
refl 10723
law 10727
subst 10726 9542 9488 9546 10728
+ 10671 1
+ 117 133
= 10730 10731
+ 132 5
+ 10733 1
= 10734 10716
all 10735
spec 23 17 2250
spec 10736 117 10737
spec 10732 7332 10738
subst 10711 10723 10712 10729 10739
subst 10711 10712 10705 10722 10740
= 10706 10730
refl 1461
law 10743
subst 10742 1460 7332 9456 10744
subst 10708 10709 10705 10741 10745
subst 10707 1461 10705 10746 10744
= 10703 118
refl 10702
law 10749
subst 10748 1470 9488 9551 10750
subst 10704 10712 10705 10722 10751
subst 10704 10705 1461 10747 10752
= 10700 118
refl 10699
law 10755
subst 10754 1469 1470 2250 10756
subst 10701 10702 1461 10753 10757
+ 258 1456
= 1 10700
+ 17 9565
+ 117 9606
+ 9567 118
= 10762 10763
spec 10719 258 10720
spec 10764 132 10765
subst 10754 1469 9565 9621 10756
subst 10701 10761 10759 10766 10767
subst 10760 10699 10759 10768 10756
+ 1456 258
+ 10669 9567
= 10771 1
+ 17 9614
+ 257 9567
+ 117 10774
= 10775 118
refl 10773
law 10777
subst 10776 9614 9565 9615 10778
+ 10669 1
+ 117 1808
= 10780 10781
spec 10736 132 10737
spec 10782 258 10783
subst 10772 10773 10761 10779 10784
subst 10772 10761 10759 10766 10785
= 10691 10780
refl 1458
law 10788
subst 10787 1457 258 9617 10789
subst 10698 10770 10759 10786 10790
subst 10698 10759 10699 10769 10791
subst 10698 10699 1461 10758 10792
mp 1462 10697 10793
intro 10794
mp 10695 10696 10795
intro 10796
mp 10690 2250 10797
intro 10798
gen 10799
mp 1473 2250 10800
intro 10801
dne 10802
mp 10679 2250 10803
intro 10804
gen 10805
mp 1476 2250 10806
intro 10807
dne 10808
intro 10809
gen 10810
gen 10811
gen 10812
gen 10813
mp 1511 10668 10814
intro 10815
= 8393 8424
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
spec 10821 1 2250
= 1486 1484
spec 8387 5 2250
+ 132 9263
= 1 10827
refl 1484
law 10829
subst 10828 1484 1486 2250 10830
mp 10825 10826 10831
intro 10832
mp 8389 10824 10833
intro 10834
mp 10823 2250 10835
intro 10836
gen 10837
mp 1489 2250 10838
intro 10839
dne 10840
mp 8392 2250 10841
intro 10842
gen 10843
mp 1492 2250 10844
intro 10845
dne 10846
intro 10847
gen 10848
gen 10849
gen 10850
mp 1506 10816 10851
intro 10852
= 9412 1612
imp 10854 89
all 10855
imp 10856 89
spec 9258 5 2250
spec 10855 1 2250
= 10699 10702
+ 1 9412
+ 1 8393
= 10861 10862
= 9412 8393
imp 10863 10864
+ 1 9903
= 10866 13
= 9903 5
imp 10867 10868
all 10869
spec 46 1469 2250
spec 10870 1470 10871
spec 10865 17 10872
= 1 10703
subst 10874 10702 10705 10752 10750
subst 10708 10705 10702 10875 10746
subst 10698 1461 10702 10876 2250
= 1 10691
subst 10878 1458 10759 10791 10789
subst 10701 10759 1458 10879 10768
subst 10701 1458 10702 10877 10880
mp 10860 10873 10881
mp 1471 10859 10882
intro 10883
mp 10857 10858 10884
intro 10885
mp 9260 2250 10886
intro 10887
gen 10888
mp 1464 2250 10889
intro 10890
dne 10891
mp 1619 2250 10892
intro 10893
gen 10894
mp 1467 2250 10895
intro 10896
dne 10897
intro 10898
gen 10899
gen 10900
gen 10901
gen 10902
mp 1482 10853 10903
intro 10904
+ 117 151
= 1485 10906
imp 10907 89
all 10908
imp 10909 89
= 1485 151
imp 10911 89
all 10912
imp 10913 89
= 1460 10733
imp 10915 89
all 10916
imp 10917 89
= 1460 132
imp 10919 89
all 10920
imp 10921 89
imp 10918 10922
imp 5132 10923
= 1611 18
imp 10925 89
all 10926
imp 10927 89
= 1611 17
imp 10929 89
all 10930
imp 10931 89
imp 10928 10932
imp 5212 10933
all 10934
spec 1442 117 2250
spec 10935 17 10936
spec 10924 153 10937
= 153 153
spec 10912 5 2250
refl 153
law 10941
mp 10939 10940 10942
intro 10943
mp 10914 10938 10944
= 316 1444
spec 10908 1 2250
= 1483 1
= 1 10906
refl 1444
law 10950
subst 10949 1444 1445 2250 10951
+ 0 1483
= 1 10953
= 10953 1
+ 0 1047
spec 3 1047 2250
= 10953 2
spec 9719 1 9720
refl 1445
law 10960
subst 10958 316 1047 10959 10961
subst 10955 10956 1047 10957 10962
subst 10954 1445 1047 10963 10961
subst 10948 1047 1445 10964 10959
subst 10948 1445 1444 10952 10965
mp 10946 10947 10966
intro 10967
mp 10910 10945 10968
mp 1896 2250 10969
intro 10970
gen 10971
mp 1448 2250 10972
intro 10973
dne 10974
mp 320 2250 10975
intro 10976
gen 10977
mp 1451 2250 10978
intro 10979
dne 10980
intro 10981
gen 10982
gen 10983
mp 1455 10905 10984
intro 10985
+ 5 17
= 316 10987
imp 10988 89
all 10989
imp 10990 89
= 1485 17
imp 10992 89
all 10993
imp 10994 89
= 1485 18
imp 10996 89
all 10997
imp 10998 89
imp 10999 1540
imp 10995 11000
= 1460 18
imp 11002 89
all 11003
imp 11004 89
imp 11005 5132
imp 4608 11006
all 11007
spec 1437 17 2250
spec 11008 1 11009
spec 11001 5 11010
mp 1433 11011 2250
subst 1540 8 13 8610 2250
mp 10991 11012 11013
intro 11014
intro 11015
gen 11016
gen 11017
gen 11018
mp 1443 10986 11019
intro 11020
= 1485 1515
imp 11022 89
all 11023
= 1460 117
imp 11025 89
all 11026
imp 11027 89
+ 1984 1
= 11029 132
imp 11030 89
all 11031
imp 11032 89
subst 2178 17 0 2250 8923
spec 92 132 2250
subst 5212 0 17 11034 11035
intro 11036
= 118 0
imp 11038 89
all 11039
imp 11040 89
spec 1424 17 2250
+ 0 132
= 10730 11043
imp 11044 89
all 11045
imp 11046 89
+ 0 5
= 10734 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 3057
+ 537 1
= 11054 18
imp 11055 89
all 11056
imp 11057 89
= 1808 17
imp 11059 89
all 11060
imp 11061 89
imp 11058 11062
all 11063
spec 171 17 2250
spec 11064 0 11065
spec 11053 117 11066
= 11029 11043
imp 11068 89
all 11069
imp 11070 89
= 10730 1984
imp 11072 89
all 11073
imp 11074 89
+ 10682 1
= 11076 6011
imp 11077 89
all 11078
imp 11079 89
+ 6011 1
= 11081 5
imp 11082 89
all 11083
imp 11084 89
= 11076 5
imp 11086 89
all 11087
imp 11088 89
imp 11085 11089
imp 11080 11090
+ 0 117
+ 257 574
+ 11093 1
= 11094 17
imp 11095 89
all 11096
imp 11097 89
= 11094 5
imp 11099 89
all 11100
imp 11101 89
imp 113 11102
imp 11098 11103
all 11104
spec 130 1459 2250
spec 11105 1515 11106
spec 11091 11092 11107
= 1459 1515
= 10671 1
imp 11110 11089
spec 115 1459 2250
spec 11111 1515 11112
= 1 1984
spec 9544 17 9545
refl 1515
law 11116
subst 11114 1515 1459 11115 11117
mp 11109 11113 11118
mp 11075 11108 11119
= 133 11043
imp 11121 89
all 11122
imp 11123 89
= 11081 257
imp 11125 89
all 11126
imp 11127 89
imp 3065 11085
imp 11128 11129
+ 6022 1
= 11131 17
imp 11132 89
all 11133
imp 11134 89
= 11131 5
imp 11136 89
all 11137
imp 11138 89
imp 113 11139
imp 11135 11140
all 11141
spec 130 1515 2250
spec 11142 117 11143
spec 11130 11092 11144
mp 11033 11145 2250
= 117 11092
spec 3079 11092 3080
= 1 11043
spec 3 117 2250
refl 11092
law 11151
subst 11149 11092 117 11150 11152
mp 11147 11148 11153
mp 11124 11146 11154
mp 11071 11120 11155
mp 11047 11067 11156
mp 11041 11042 11157
mp 1813 11037 11158
intro 11159
+ 1457 1
= 11161 132
imp 11162 89
all 11163
imp 11164 89
= 11029 1457
imp 11166 89
all 11167
imp 11168 89
= 11081 9261
imp 11170 89
all 11171
imp 11172 89
+ 9261 1
= 11174 5
imp 11175 89
all 11176
imp 11177 89
imp 11178 11085
imp 11173 11179
spec 11142 1485 11143
spec 11180 117 11181
= 1515 1485
= 1984 1
imp 11184 11085
spec 115 1515 2250
spec 11185 1485 11186
= 1 1457
refl 1485
law 11189
subst 11188 1485 1515 2250 11190
mp 11183 11187 11191
mp 11169 11182 11192
+ 9263 1
= 11194 132
imp 11195 89
all 11196
imp 11197 89
= 11161 9263
imp 11199 89
all 11200
imp 11201 89
= 11174 9012
imp 11203 89
all 11204
imp 11205 89
+ 9012 1
= 11207 5
imp 11208 89
all 11209
imp 11210 89
imp 11211 11178
imp 11206 11212
+ 9902 1
= 11214 17
imp 11215 89
all 11216
imp 11217 89
= 11214 5
imp 11219 89
all 11220
imp 11221 89
imp 113 11222
imp 11218 11223
all 11224
spec 130 1485 2250
spec 11225 1483 11226
spec 11213 117 11227
= 1808 257
imp 11229 89
all 11230
imp 11231 89
= 1679 574
imp 11233 89
all 11234
imp 11235 89
= 11174 1609
imp 11237 89
all 11238
imp 11239 89
imp 113 11240
imp 11236 11241
= 1687 581
imp 11243 89
all 11244
imp 11245 89
+ 9281 1
= 11247 1645
imp 11248 89
all 11249
imp 11250 89
imp 113 11251
imp 11246 11252
all 11253
= 3485 117
imp 11255 89
all 11256
imp 11257 89
+ 9907 1
= 11259 153
imp 11260 89
all 11261
imp 11262 89
imp 113 11263
imp 11258 11264
all 11265
all 11266
spec 162 132 2250
spec 11267 132 11268
spec 11254 1 11269
spec 11242 5 11270
spec 97 132 2250
mp 11232 11271 11272
imp 350 342
spec 211 5 2250
spec 11274 1 11275
mp 205 11276 2250
mp 209 11273 11277
mp 11202 11228 11278
= 1483 117
= 9263 1
imp 11281 11211
spec 115 1483 2250
spec 11282 117 11283
mp 11280 11284 2250
mp 11198 11279 11285
mp 11165 11193 11286
mp 11033 11160 11287
mp 11028 2250 11288
intro 11289
= 1611 132
imp 11291 89
all 11292
imp 11293 89
spec 11292 1 2250
= 8385 1984
+ 1 1609
= 11297 9543
= 1609 132
imp 11298 11299
+ 1 9281
= 11301 13
= 9281 5
imp 11302 11303
all 11304
spec 46 1460 2250
spec 11305 117 11306
spec 11300 132 11307
= 1610 1
+ 9263 1460
+ 9012 1609
= 11311 1
* 257 25
* 574 140
= 11314 1
= 11314 1611
refl 11313
law 11317
subst 11316 25 5 2250 11318
subst 11315 1457 1984 2250 11319
= 1 11314
* 574 118
+ 9012 1611
= 11322 11323
* 581 8
+ 1645 1647
= 11325 11326
all 11327
spec 74 257 2250
spec 11328 17 11329
spec 11324 1 11330
subst 11321 11313 11310 11331 11318
subst 11312 11313 1984 11320 11332
= 1610 11297
= 1 9012
refl 9263
law 11336
subst 11335 9263 132 2250 11337
refl 8385
law 11339
subst 11334 132 9263 11338 11340
subst 11309 11310 1984 11333 11341
mp 11296 11308 11342
mp 11025 11295 11343
intro 11344
mp 11294 2250 11345
intro 11346
gen 11347
mp 112 2250 11348
intro 11349
dne 11350
mp 11028 2250 11351
intro 11352
mp 205 11290 11353
intro 11354
dne 11355
mp 11028 2250 11356
intro 11357
gen 11358
mp 11024 2250 11359
intro 11360
dne 11361
mp 10995 2250 11362
intro 11363
gen 11364
mp 319 2250 11365
intro 11366
dne 11367
intro 11368
intro 11369
gen 11370
gen 11371
gen 11372
mp 1438 11021 11373
intro 11374
spec 219 1 2250
spec 218 0 11376
mp 1423 11377 2250
spec 102 1 2250
mp 102 11378 11379
intro 11380
gen 11381
mp 1425 11375 11382
intro 11383
imp 7283 113
imp 8676 11385
all 11386
all 11387
imp 1415 11388
all 11389
imp 7216 113
imp 3640 11391
all 11392
all 11393
ind 1415
subst 2553 51 1 8713 2558
subst 1392 51 5 8689 11396
mp 109 7905 11397
intro 11398
intro 11399
gen 11400
gen 11401
mp 11394 11395 11402
+ 9755 1
= 11404 117
imp 11405 89
all 11406
imp 11407 89
= 133 9755
imp 11409 89
all 11410
imp 11411 89
= 1808 9931
imp 11413 89
all 11414
imp 11415 89
= 10107 5
imp 11417 89
all 11418
imp 11419 89
imp 11420 3065
imp 11416 11421
spec 3074 926 3075
spec 11422 17 11423
= 117 926
spec 3079 926 3080
mp 11425 11426 2250
mp 11412 11424 11427
= 9528 117
imp 11429 89
all 11430
imp 11431 89
= 11404 926
imp 11433 89
all 11434
imp 11435 89
= 10107 9755
imp 11437 89
all 11438
imp 11439 89
= 11404 5
imp 11441 89
all 11442
imp 11443 89
imp 11444 11420
imp 11440 11445
= 10111 17
imp 11447 89
all 11448
imp 11449 89
= 10111 5
imp 11451 89
all 11452
imp 11453 89
imp 113 11454
imp 11450 11455
all 11456
spec 130 926 2250
spec 11457 7332 11458
spec 11446 17 11459
= 10107 69
imp 11461 89
all 11462
imp 11463 89
imp 4109 11464
imp 122 11465
= 1808 117
imp 11467 89
all 11468
imp 11469 89
= 11194 153
imp 11471 89
all 11472
imp 11473 89
imp 113 11474
imp 11470 11475
all 11476
all 11477
spec 162 5 2250
spec 11478 1 11479
spec 160 574 11480
spec 11466 257 11481
imp 2804 126
imp 9088 11483
spec 8293 5 2250
spec 11484 1 11485
mp 7868 11486 2250
mp 2755 11487 2250
mp 113 11482 11488
mp 1691 11489 2250
mp 11436 11460 11490
= 7332 17
= 926 1
imp 11493 11444
spec 115 7332 2250
spec 11494 17 11495
mp 11492 11496 8924
mp 11432 11491 11497
mp 11408 11428 11498
intro 11499
mp 8730 11500 9115
intro 11501
mp 2755 11502 9123
intro 11503
mp 8818 11504 2250
mp 137 2250 11505
intro 11506
gen 11507
mp 8820 8891 11508
intro 11509
dne 11510
intro 11511
mp 8730 11512 9136
intro 11513
mp 7961 11514 9144
intro 11515
mp 8733 11516 2250
mp 122 2250 11517
intro 11518
gen 11519
mp 8735 8807 11520
intro 11521
dne 11522
intro 11523
intro 11524
gen 11525
gen 11526
intro 11527
gen 11528
mp 11390 11403 11529
intro 11530
gen 11531
gen 11532
mp 1419 11384 11533
intro 11534
mp 1395 2250 2250
intro 11536
intro 11537
mp 1397 2250 11538
intro 11539
dne 11540
intro 11541
gen 11542
mp 1400 11535 11543
intro 11544
imp 1356 941
all 11546
all 11547
imp 11548 1375
imp 11549 89
imp 11550 89
imp 237 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
spec 56 1 2250
s 9377
+ 11561 1
= 11562 1361
imp 11563 89
all 11564
imp 11565 89
+ 1366 9377
= 17 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 11574 89
imp 11548 11575
imp 11576 89
imp 11577 89
imp 237 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 968 11586
spec 892 1 2250
spec 891 0 11588
spec 11587 51 11589
spec 292 1 2250
mp 292 11590 11591
subst 11559 55 1 11560 11592
gen 11593
mp 1387 11545 11594
intro 11595
imp 3085 1321
all 11597
all 11598
= 222 3091
imp 11600 89
all 11601
imp 11602 89
+ 3096 51
= 17 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11603 11609
imp 11610 89
imp 11611 89
imp 11599 11612
imp 11613 89
imp 11614 89
imp 237 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 1351 11623
all 11624
imp 241 1321
all 11626
all 11627
imp 11628 281
imp 11629 89
imp 11630 89
imp 237 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
ind 1351
spec 292 51 2250
mp 11639 11640 11641
imp 855 1321
all 11643
all 11644
imp 11645 985
imp 11646 89
imp 11647 89
imp 237 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
* 51 51
spec 56 51 2250
imp 745 1321
all 11659
all 11660
imp 11661 839
imp 11662 89
imp 11663 89
imp 237 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
* 117 51
s 11673
+ 11674 1
= 11675 864
imp 11676 89
all 11677
imp 11678 89
+ 869 11673
= 17 11680
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 11679 11685
imp 11686 89
imp 11687 89
imp 11645 11688
imp 11689 89
imp 11690 89
imp 237 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11672 11699
all 11700
spec 892 51 2250
spec 11701 1 11702
spec 11700 51 11703
mp 1351 11704 2250
subst 11656 11657 51 11658 11705
intro 11706
gen 11707
mp 11625 11642 11708
mp 1352 11596 11709
intro 11710
imp 1000 1288
all 11712
all 11713
imp 11714 1035
imp 11715 89
imp 11716 89
imp 237 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
= 5 8598
imp 11726 89
imp 11725 11727
imp 11728 89
imp 11729 89
all 11730
imp 7252 1288
all 11732
all 11733
imp 11734 7272
imp 11735 89
imp 11736 89
imp 237 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 1182 1288
all 11746
all 11747
imp 11748 4775
imp 11749 89
imp 11750 89
imp 237 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 11727
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11745 11764
imp 11731 89
imp 1302 11766
all 11767
spec 1057 0 2250
spec 11768 5 11769
spec 11765 1 11770
mp 1302 11771 2250
subst 2373 8598 0 8633 2250
intro 11773
mp 11726 2250 2250
intro 11775
intro 11776
mp 11728 2250 11777
intro 11778
dne 11779
mp 11726 11774 11780
intro 11781
mp 11725 2250 2250
intro 11783
intro 11784
mp 11728 2250 11785
intro 11786
dne 11787
mp 11725 11782 11788
intro 11789
mp 11729 11790 2250
mp 2945 2250 11791
intro 11792
gen 11793
mp 11731 11772 11794
intro 11795
dne 11796
intro 11797
gen 11798
gen 11799
mp 1305 11711 11800
intro 11801
imp 102 1391
imp 1264 11803
imp 113 1391
imp 2564 11805
all 11806
spec 130 221 2250
spec 11807 0 11808
spec 11804 51 11809
mp 1264 2250 2250
intro 11811
intro 11812
mp 1270 2250 11813
intro 11814
dne 11815
mp 1264 11810 11816
mp 3053 11817 3178
mp 2199 2611 11818
intro 11819
mp 1272 11802 11820
intro 11821
+ 9337 1
= 11823 5
imp 11824 89
all 11825
imp 11826 89
= 174 9337
imp 11828 89
all 11829
imp 11830 89
= 727 9736
imp 11832 89
all 11833
imp 11834 89
+ 9736 1
= 11836 5
imp 11837 89
all 11838
imp 11839 89
imp 11840 7825
imp 11835 11841
* 5 132
spec 7932 11843 7933
spec 11842 1 11844
* 51 17
s 11846
+ 11847 1
= 11848 9337
imp 11849 89
all 11850
imp 11851 89
= 174 11847
imp 11853 89
all 11854
imp 11855 89
* 51 117
s 11857
= 727 11858
imp 11859 89
all 11860
imp 11861 89
+ 11858 1
= 11863 5
imp 11864 89
all 11865
imp 11866 89
imp 11867 7825
imp 11862 11868
spec 7932 224 7933
spec 11869 11843 11870
= 6 224
= 173 1
imp 11873 7825
spec 115 6 2250
spec 11874 224 11875
= 1 11847
= 11847 1
+ 5 51
spec 8608 51 8609
= 1 7498
= 7498 1
s 10526
= 7507 198
refl 11883
law 11885
subst 11884 10526 5 10529 11886
addS 5 0
law 11888
subst 11882 11883 6 11887 11889
refl 11879
law 11891
subst 11881 11879 6 11890 11892
= 11847 198
spec 56 5 2250
refl 224
law 11896
subst 11894 223 5 11895 11897
subst 11878 6 11879 11893 11898
subst 11878 11879 2371 11880 11899
subst 11877 224 2371 11900 11897
subst 11873 11879 2371 11880 11893
subst 11873 2371 224 11901 11902
mp 11872 11876 11903
mp 11856 11871 11904
= 11194 9337
imp 11906 89
all 11907
imp 11908 89
= 11848 9263
imp 11910 89
all 11911
imp 11912 89
= 11863 9012
imp 11914 89
all 11915
imp 11916 89
imp 11211 11867
imp 11917 11918
* 51 132
s 11920
+ 11921 1
= 11922 17
imp 11923 89
all 11924
imp 11925 89
= 11922 5
imp 11927 89
all 11928
imp 11929 89
imp 113 11930
imp 11926 11931
all 11932
spec 130 224 2250
spec 11933 1483 11934
spec 11919 11843 11935
= 25 17
imp 11937 89
all 11938
imp 11939 89
= 11863 1609
imp 11941 89
all 11942
imp 11943 89
imp 126 11944
imp 555 11945
imp 2704 11946
= 11848 1645
imp 11948 89
all 11949
imp 11950 89
imp 113 11951
imp 303 11952
imp 2763 11953
all 11954
= 11848 153
imp 11956 89
all 11957
imp 11958 89
imp 113 11959
imp 303 11960
imp 2177 11961
all 11962
all 11963
spec 924 51 2250
spec 11964 132 11965
spec 11955 5 11966
spec 11947 5 11967
mp 1251 11968 2250
mp 1251 3400 2250
mp 1238 3398 11970
spec 3397 117 11971
spec 3381 5 11972
mp 1212 11973 2250
mp 303 11969 11974
spec 97 5 2250
mp 11940 11975 11976
mp 11913 11936 11977
= 1483 11843
spec 11282 11843 11283
spec 7471 5 7472
mp 11979 11980 11981
mp 11909 11978 11982
mp 11852 11905 11983
mp 11831 11845 11984
= 7422 8745
imp 11986 89
all 11987
imp 11988 89
+ 8750 7420
= 17 11990
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 11989 11995
imp 11996 89
imp 11997 89
imp 8823 11998
imp 11999 89
imp 12000 89
imp 237 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
* 257 752
s 12010
+ 12011 1
= 12012 8857
imp 12013 89
all 12014
imp 12015 89
+ 8862 12010
= 17 12017
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 12016 12022
imp 12023 89
imp 12024 89
imp 8854 12025
imp 12026 89
imp 12027 89
imp 237 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 7961 11840
imp 12036 12037
imp 7939 12038
imp 3421 12039
= 174 3802
imp 12041 89
all 12042
imp 12043 89
imp 12044 1717
all 12045
all 12046
s 1922
* 12048 5
s 12049
= 624 12050
imp 12051 89
all 12052
imp 12053 89
* 1 12050
+ 12055 132
= 17 12056
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 12054 12061
imp 12062 89
imp 12063 89
imp 12047 12064
imp 12065 89
imp 12066 89
imp 237 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 7980 113
imp 12075 12076
imp 7969 12077
imp 3454 12078
all 12079
= 174 2003
imp 12081 89
all 12082
imp 12083 89
imp 12084 1918
all 12085
all 12086
s 2082
* 12088 5
s 12089
= 624 12090
imp 12091 89
all 12092
imp 12093 89
* 1 12090
+ 12095 132
= 17 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12094 12101
imp 12102 89
imp 12103 89
imp 12087 12104
imp 12105 89
imp 12106 89
imp 237 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 2841 113
imp 12115 12116
imp 7989 12117
imp 3482 12118
all 12119
all 12120
imp 2881 8305
imp 137 12122
imp 3528 12123
all 12124
all 12125
all 12126
spec 1246 132 2250
spec 12127 361 12128
spec 12121 17 12129
spec 12080 11843 12130
spec 12040 1 12131
mp 1238 12132 11970
mp 912 12133 2250
s 9931
+ 12135 1
= 12136 8857
imp 12137 89
all 12138
imp 12139 89
+ 8862 9931
= 17 12141
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 12140 12146
imp 12147 89
imp 12148 89
imp 8854 12149
imp 12150 89
imp 12151 89
imp 237 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 2755 12160
s 10072
+ 12162 1
= 12163 864
imp 12164 89
all 12165
imp 12166 89
+ 869 10072
= 17 12168
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12167 12173
imp 12174 89
imp 12175 89
imp 8782 12176
imp 12177 89
imp 12178 89
imp 237 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 3395 12187
all 12188
spec 892 132 2250
spec 12189 117 12190
spec 12161 5 12191
mp 1212 12192 2250
mp 12009 12134 12193
mp 1226 12194 2250
mp 11827 11985 12195
intro 12196
intro 12197
intro 12198
intro 12199
gen 12200
gen 12201
gen 12202
gen 12203
gen 12204
mp 1260 11822 12205
intro 12206
imp 197 126
imp 1433 12208
spec 1070 5 2250
spec 12209 1 12210
imp 7961 1433
imp 7950 12212
imp 6092 12213
imp 7980 1067
imp 3475 12215
imp 1990 12216
all 12217
= 1687 117
imp 12219 89
all 12220
imp 12221 89
imp 2841 1067
imp 3520 12223
imp 12222 12224
all 12225
all 12226
imp 2895 1067
imp 2881 12228
imp 137 12229
all 12230
all 12231
all 12232
spec 1233 132 2250
spec 12233 117 12234
spec 12227 17 12235
spec 12218 5 12236
spec 12214 1 12237
mp 137 12238 2250
mp 1212 12239 2250
mp 1226 12240 2250
mp 1067 12211 12241
imp 307 2922
spec 194 0 2250
spec 12243 1 12244
imp 7961 307
mp 1238 3398 2250
spec 3397 17 12247
spec 12246 1 12248
mp 1226 12249 2250
mp 307 12245 12250
subst 1392 1 0 2250 7222
mp 2921 12251 12252
intro 12253
mp 197 12242 12254
intro 12255
intro 12256
intro 12257
intro 12258
gen 12259
gen 12260
gen 12261
gen 12262
gen 12263
mp 1247 12207 12264
intro 12265
s 9012
+ 12267 1
= 12268 1724
imp 12269 89
all 12270
imp 12271 89
+ 1729 9012
= 17 12273
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 12272 12278
imp 12279 89
imp 12280 89
imp 1720 12281
imp 12282 89
imp 12283 89
imp 237 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
* 581 132
s 12293
+ 12294 1
= 12295 2128
imp 12296 89
all 12297
imp 12298 89
+ 2133 12293
= 17 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12299 12305
imp 12306 89
imp 12307 89
imp 7879 12308
imp 12309 89
imp 12310 89
imp 237 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 7879 2793
imp 12320 89
imp 12321 89
imp 237 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 10948
imp 12319 12331
imp 8279 3764
imp 12333 89
imp 12334 89
imp 237 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 109
imp 8290 12344
all 12345
imp 3883 109
imp 8304 12347
all 12348
all 12349
spec 1100 574 2250
spec 12350 132 12351
spec 12346 316 12352
spec 12332 17 12353
= 12295 1326
imp 12355 89
all 12356
imp 12357 89
+ 1331 12293
= 17 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12358 12364
imp 12365 89
imp 12366 89
imp 4039 12367
imp 12368 89
imp 12369 89
imp 237 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
+ 1701 581
= 174 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 1918
all 12384
all 12385
s 9902
+ 12387 1
+ 785 257
s 12389
* 12390 5
s 12391
= 12388 12392
imp 12393 89
all 12394
imp 12395 89
* 1 12392
+ 12397 9902
= 17 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12396 12403
imp 12404 89
imp 12405 89
imp 12386 12406
imp 12407 89
imp 12408 89
imp 237 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 2841 12417
+ 1902 574
= 174 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 2867
all 12424
all 12425
s 9912
+ 12427 1
+ 1750 132
s 12429
* 12430 5
s 12431
= 12428 12432
imp 12433 89
all 12434
imp 12435 89
* 1 12432
+ 12437 9912
= 17 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12436 12443
imp 12444 89
imp 12445 89
imp 12426 12446
imp 12447 89
imp 12448 89
imp 237 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 4388 12457
all 12458
+ 1995 574
= 174 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 3855
all 12465
all 12466
+ 1701 132
s 12468
* 12469 5
s 12470
= 1142 12471
imp 12472 89
all 12473
imp 12474 89
* 1 12471
+ 12476 1140
= 17 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12475 12482
imp 12483 89
imp 12484 89
imp 12467 12485
imp 12486 89
imp 12487 89
imp 237 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 6612 12496
all 12497
all 12498
imp 3775 12499
imp 1136 3911
all 12501
all 12502
imp 12503 1160
imp 12504 89
imp 12505 89
imp 237 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 7021 12514
all 12515
all 12516
imp 4388 12517
all 12518
spec 1177 574 2250
spec 12519 257 12520
spec 12500 117 12521
mp 8098 12522 2250
spec 12459 5 12523
spec 12418 1 12524
mp 3395 12525 2250
subst 12378 537 132 2250 12526
mp 12292 12354 12527
mp 1749 12528 2250
= 316 316
= 1485 1483
imp 12531 89
spec 12532 1 2250
refl 316
law 12534
mp 12530 12533 12535
intro 12536
subst 5132 316 17 12529 12537
mp 1896 2250 12538
intro 12539
gen 12540
mp 3703 6797 12541
intro 12542
dne 12543
mp 320 2250 12544
intro 12545
gen 12546
mp 136 2250 12547
intro 12548
dne 12549
intro 12550
intro 12551
intro 12552
gen 12553
gen 12554
gen 12555
gen 12556
gen 12557
mp 1234 12266 12558
intro 12559
+ 752 851
= 174 12561
imp 12562 89
all 12563
imp 12564 89
imp 12565 1117
all 12566
all 12567
+ 574 623
s 12569
* 12570 5
s 12571
= 1142 12572
imp 12573 89
all 12574
imp 12575 89
* 1 12572
+ 12577 1140
= 17 12578
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 12576 12583
imp 12584 89
imp 12585 89
imp 12568 12586
imp 12587 89
imp 12588 89
imp 237 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 7317 12597
all 12598
imp 1173 12599
all 12600
+ 581 0
= 174 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 1016
all 12607
all 12608
+ 257 0
s 12610
* 12611 5
s 12612
= 7544 12613
imp 12614 89
all 12615
imp 12616 89
* 1 12613
+ 12618 7542
= 17 12619
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 12617 12624
imp 12625 89
imp 12626 89
imp 12609 12627
imp 12628 89
imp 12629 89
imp 237 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 8708 12638
all 12639
ind 1173
+ 752 0
= 174 12642
imp 12643 89
all 12644
imp 12645 89
imp 12646 1117
all 12647
all 12648
+ 574 0
s 12650
* 12651 5
s 12652
= 727 12653
imp 12654 89
all 12655
imp 12656 89
* 1 12653
+ 12658 117
= 17 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12657 12664
imp 12665 89
imp 12666 89
imp 12649 12667
imp 12668 89
imp 12669 89
imp 237 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
= 1 69
= 70 17
spec 3652 1 3653
mp 8708 12681 2250
subst 1392 1 51 12682 7222
spec 53 5 2250
subst 12680 51 1 12683 12684
refl 59
law 12686
subst 12679 59 5 12685 12687
= 1 7508
refl 7506
law 12690
subst 12689 7506 17 7512 12691
subst 3668 17 7506 12692 2250
subst 12678 5 59 12688 12693
intro 12694
gen 12695
mp 12640 12641 12696
imp 7252 1766
all 12698
all 12699
imp 12700 7272
imp 12701 89
imp 12702 89
imp 237 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 1182 1717
all 12712
all 12713
imp 12714 4775
imp 12715 89
imp 12716 89
imp 237 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12725 8773
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12711 12730
spec 8803 5 8804
spec 12731 1 12732
mp 7317 12733 2250
+ 785 1722
= 174 12735
imp 12736 89
all 12737
imp 12738 89
imp 12739 1766
all 12740
all 12741
+ 1858 1
+ 581 625
s 12744
* 12745 5
s 12746
= 12743 12747
imp 12748 89
all 12749
imp 12750 89
* 1 12747
+ 12752 1857
= 17 12753
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12751 12758
imp 12759 89
imp 12760 89
imp 12742 12761
imp 12762 89
imp 12763 89
imp 237 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
+ 1750 1922
= 174 12773
imp 12774 89
all 12775
imp 12776 89
imp 12777 1717
all 12778
all 12779
s 12561
* 12781 5
s 12782
= 727 12783
imp 12784 89
all 12785
imp 12786 89
* 1 12783
+ 12788 117
= 17 12789
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
imp 12787 12794
imp 12795 89
imp 12796 89
imp 12780 12797
imp 12798 89
imp 12799 89
imp 237 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
* 316 257
* 1483 574
= 12810 1
* 117 7332
* 132 926
= 12813 1485
subst 2580 5 7332 2250 2582
refl 12812
law 12816
subst 12814 7332 5 12815 12817
* 1 859
= 1 12813
= 12813 1
* 1047 257
* 11843 1
* 5 1485
= 12823 12824
spec 85 117 9450
spec 12825 257 12826
= 12810 8771
refl 12809
law 12829
subst 12828 316 1047 10959 12830
= 1 12810
* 1457 1
* 257 59
= 12833 12834
all 12835
spec 86 117 2250
spec 12836 1 12837
spec 9517 257 12838
subst 12832 12809 12812 12839 12830
subst 12821 12809 12822 12831 12840
subst 12821 12822 12819 12827 12841
subst 12820 12812 12819 12842 12817
subst 12811 12822 12819 12827 12831
subst 12811 12819 12812 12843 12844
subst 12811 12812 153 12818 12845
* 12293 785
s 12847
+ 12848 1
= 12849 1326
imp 12850 89
all 12851
imp 12852 89
+ 1331 12847
= 17 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 12853 12859
imp 12860 89
imp 12861 89
imp 5999 12862
imp 12863 89
imp 12864 89
imp 237 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
s 138
+ 132 173
s 1684
= 12876 1
+ 51 1456
+ 257 361
= 1 12879
= 12879 1
+ 132 1805
+ 257 3978
= 12883 1
+ 51 138
+ 51 1684
= 12886 294
spec 7460 17 7461
refl 12885
law 12889
subst 12887 138 1456 12888 12890
+ 257 294
+ 51 1808
= 12892 12893
spec 9951 51 9952
spec 12894 17 12895
subst 12884 12885 12878 12891 12896
= 12879 1808
refl 12875
law 12899
subst 12898 173 1805 7522 12900
subst 12881 12882 12878 12897 12901
subst 12880 12875 12878 12902 12900
+ 1456 51
+ 10669 51
= 12905 1
+ 17 4076
+ 117 294
+ 51 118
= 12908 12909
spec 10719 51 10720
spec 12910 132 12911
+ 132 51
+ 17 12913
+ 257 51
+ 117 12915
= 12916 118
spec 7460 51 7461
refl 12914
law 12919
subst 12917 12913 4076 12918 12920
spec 10782 51 10783
subst 12906 12914 12907 12921 12922
subst 12906 12907 12878 12912 12923
s 1456
= 1 12905
+ 1456 0
s 12927
+ 10669 0
s 12929
= 12930 198
add0 1456
law 12932
refl 12928
law 12934
subst 12931 12927 1456 12933 12935
addS 1456 0
law 12937
subst 12906 12928 12925 12936 12938
refl 12904
law 12940
subst 12926 12904 12925 12939 12941
= 12876 198
refl 12874
law 12944
subst 12943 138 1456 12888 12945
subst 12877 12925 12904 12942 12946
subst 12877 12904 12878 12924 12947
subst 12877 12878 12875 12903 12948
+ 785 581
= 174 12950
imp 12951 89
all 12952
imp 12953 89
imp 12954 1766
all 12955
all 12956
+ 581 257
s 12958
* 12959 5
s 12960
= 12268 12961
imp 12962 89
all 12963
imp 12964 89
* 1 12961
+ 12966 9012
= 17 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12965 12972
imp 12973 89
imp 12974 89
imp 12957 12975
imp 12976 89
imp 12977 89
imp 237 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
+ 1750 752
= 174 12987
imp 12988 89
all 12989
imp 12990 89
imp 12991 1717
all 12992
all 12993
s 1132
* 12995 5
s 12996
= 727 12997
imp 12998 89
all 12999
imp 13000 89
* 1 12997
+ 13002 117
= 17 13003
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 13001 13008
imp 13009 89
imp 13010 89
imp 12994 13011
imp 13012 89
imp 13013 89
imp 237 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
s 12987
= 174 13023
imp 13024 89
all 13025
imp 13026 89
imp 13027 1717
all 13028
all 13029
s 12995
* 13031 5
s 13032
= 12163 13033
imp 13034 89
all 13035
imp 13036 89
* 1 13033
+ 13038 10072
= 17 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13037 13044
imp 13045 89
imp 13046 89
imp 13030 13047
imp 13048 89
imp 13049 89
imp 237 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13022 13058
imp 855 1918
all 13060
all 13061
* 117 1750
s 13063
+ 13064 1
= 13065 864
imp 13066 89
all 13067
imp 13068 89
+ 869 13063
= 17 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13069 13075
imp 13076 89
imp 13077 89
imp 13062 13078
imp 13079 89
imp 13080 89
imp 237 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 6369 13089
all 13090
spec 892 257 2250
spec 13091 138 13092
spec 13059 316 13093
= 12388 12997
imp 13095 89
all 13096
imp 13097 89
+ 13002 9902
= 17 13099
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13098 13104
imp 13105 89
imp 13106 89
imp 12994 13107
imp 13108 89
imp 13109 89
imp 237 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 12725 13118
spec 13119 1 2250
mp 7331 13120 2250
mp 12986 13094 13121
subst 12873 12874 12875 12949 13122
subst 12808 12809 153 12846 13123
intro 13124
mp 7333 2250 2250
intro 13126
intro 13127
mp 7335 2250 13128
intro 13129
dne 13130
mp 7333 13125 13131
intro 13132
mp 7331 2250 2250
intro 13134
intro 13135
mp 7335 2250 13136
intro 13137
dne 13138
mp 7331 13133 13139
intro 13140
mp 7336 13141 2250
mp 12772 2250 13142
intro 13143
gen 13144
mp 7338 12734 13145
intro 13146
dne 13147
intro 13148
gen 13149
intro 13150
gen 13151
mp 12601 12697 13152
intro 13153
gen 13154
gen 13155
gen 13156
mp 1178 12560 13157
intro 13158
imp 7255 8665
imp 13160 89
imp 13161 89
imp 237 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 7283 109
imp 13170 13171
all 13172
all 13173
imp 1099 13174
all 13175
imp 7205 3629
imp 13177 89
imp 13178 89
imp 237 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 7216 109
imp 13187 13188
all 13189
all 13190
ind 1099
spec 8709 5 8710
mp 13187 13193 2250
subst 2373 51 1 8713 13194
intro 13195
intro 13196
gen 13197
gen 13198
mp 13191 13192 13199
= 17 7295
imp 13201 89
imp 7294 13202
imp 13203 89
imp 13204 89
all 13205
imp 8823 8759
imp 13207 89
imp 13208 89
imp 237 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 2755 7334
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13217 13222
imp 855 1766
all 13224
all 13225
imp 13226 985
imp 13227 89
imp 13228 89
imp 237 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 3726 1035
imp 13238 89
imp 13239 89
imp 237 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 8773
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13237 13253
all 13254
spec 1057 117 2250
spec 13255 17 13256
spec 13223 5 13257
mp 13170 13258 2250
= 9567 1
subst 2178 17 7332 9115 8923
= 9567 8771
imp 2780 9077
imp 13263 89
imp 13264 89
imp 237 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 2804 2373
imp 13273 13274
imp 3775 109
imp 3520 13276
all 13277
spec 13278 5 2250
spec 13275 1 13279
= 117 258
imp 13281 89
imp 1793 13282
mp 1793 2250 2250
intro 13284
intro 13285
mp 13283 2250 13286
intro 13287
dne 13288
mp 1793 13280 13289
mp 2755 13290 9123
refl 258
law 13292
subst 13262 5 1 13291 13293
subst 13260 7332 17 13261 13294
mp 13281 2250 2250
intro 13296
intro 13297
mp 13283 2250 13298
intro 13299
dne 13300
subst 3078 258 17 13295 13301
mp 1839 2250 13302
intro 13303
gen 13304
mp 8820 8891 13305
intro 13306
dne 13307
mp 37 2250 13308
intro 13309
gen 13310
mp 13206 13259 13311
intro 13312
dne 13313
intro 13314
intro 13315
gen 13316
gen 13317
intro 13318
gen 13319
mp 13176 13200 13320
gen 13321
mp 1101 13159 13322
intro 13323
+ 153 1
= 13325 17
imp 13326 89
all 13327
imp 13328 89
= 118 153
imp 13330 89
all 13331
imp 13332 89
= 133 151
imp 13334 89
all 13335
imp 13336 89
= 152 5
imp 13338 89
all 13339
imp 13340 89
imp 13341 697
imp 13337 13342
imp 113 3065
imp 11062 13344
all 13345
spec 130 17 2250
spec 13346 70 13347
spec 13343 5 13348
= 133 1483
imp 13350 89
all 13351
imp 13352 89
imp 307 13353
spec 337 17 2250
spec 13354 1 13355
spec 2924 1 2925
mp 102 13357 11379
subst 196 0 1 2250 3038
mp 196 2250 13359
intro 13360
mp 2922 13358 13361
mp 307 13356 13362
mp 13333 13349 13363
imp 10630 13341
spec 115 70 2250
spec 13365 5 13366
mp 1064 13367 2250
mp 13329 13364 13368
intro 13369
= 153 316
subst 13371 1 0 2250 10645
subst 10630 7235 0 7239 13372
subst 2373 70 0 13373 10646
mp 2945 2250 13374
intro 13375
mp 197 13370 13376
mp 122 2250 13377
intro 13378
gen 13379
mp 1066 2250 13380
intro 13381
dne 13382
intro 13383
intro 13384
gen 13385
gen 13386
mp 1071 13324 13387
intro 13388
imp 996 307
all 13390
imp 1060 13391
all 13392
imp 968 307
all 13394
ind 1060
spec 97 51 2250
subst 307 51 1 7223 13397
intro 13398
gen 13399
mp 13395 13396 13400
subst 2580 5 1047 7766 2582
spec 314 1 2250
spec 313 117 13403
imp 7294 307
spec 13405 1 2250
mp 1046 13406 7774
mp 307 13404 13407
mp 422 13408 2250
subst 307 1047 5 13402 13409
mp 303 2250 13410
intro 13411
gen 13412
mp 1053 7345 13413
intro 13414
dne 13415
intro 13416
gen 13417
intro 13418
gen 13419
mp 13393 13401 13420
intro 13421
gen 13422
mp 1063 13389 13423
intro 13424
imp 13206 89
= 117 7332
imp 13427 89
imp 2755 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
* 625 17
s 13434
= 7 13435
imp 13436 89
all 13437
imp 13438 89
* 1 13435
+ 13440 5
= 117 13441
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 13439 13446
imp 13447 89
imp 13448 89
all 13449
= 257 249
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 247 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
all 13460
spec 398 5 2250
spec 13461 1 13462
spec 396 117 13463
= 132 8771
imp 13465 89
imp 2804 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
spec 13469 1 2250
= 132 230
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 228 13477
imp 13478 89
= 574 249
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 247 13484
imp 13485 89
= 574 1109
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 1108 13491
imp 13492 89
imp 13486 13493
imp 1182 13494
all 13495
all 13496
= 174 1187
imp 13498 89
all 13499
imp 13500 89
+ 1192 17
= 132 13502
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
imp 13501 13507
imp 13508 89
imp 13509 89
imp 13497 13510
imp 13511 89
imp 13512 89
imp 13479 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
spec 2753 17 2250
= 222 11847
imp 13520 89
all 13521
imp 13522 89
* 1 11847
+ 13524 51
= 117 13525
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13523 13530
imp 13531 89
* 261 132
s 13533
= 1003 13534
imp 13535 89
all 13536
imp 13537 89
* 1 13534
+ 13539 1001
= 257 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13538 13545
imp 13546 89
imp 809 13547
imp 1000 13548
all 13549
all 13550
imp 13551 13449
imp 13552 89
imp 13553 89
imp 13532 13554
imp 13555 89
spec 13516 5 2250
mp 13532 2250 2250
= 727 1922
imp 13559 89
all 13560
imp 13561 89
= 7 446
imp 13563 89
all 13564
imp 13565 89
* 1 446
+ 13567 5
= 574 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13566 13573
imp 13574 89
* 3089 257
s 13576
= 1104 13577
imp 13578 89
all 13579
imp 13580 89
* 1 13577
+ 13582 1102
= 574 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13581 13588
imp 13589 89
imp 13575 13590
imp 13562 13591
* 261 574
s 13593
= 1753 13594
imp 13595 89
all 13596
imp 13597 89
* 1 13594
+ 13599 1751
= 581 13600
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 13598 13605
imp 13606 89
imp 590 13607
imp 8851 13608
all 13609
spec 13610 5 2250
spec 13592 1 13611
= 727 752
imp 13613 89
all 13614
imp 13615 89
imp 4109 7825
imp 13616 13617
spec 7932 574 7933
spec 13618 851 13619
mp 1000 13620 2250
mp 8334 13621 8355
mp 7252 13612 13622
mp 809 13623 2250
intro 13624
intro 13625
gen 13626
gen 13627
mp 13551 2250 13628
mp 13448 13629 2250
intro 13630
mp 13553 13558 13631
intro 13632
mp 13556 13557 13633
intro 13634
mp 13518 13519 13635
intro 13636
mp 2755 2250 13637
* 7256 17
s 13639
= 928 13640
imp 13641 89
all 13642
imp 13643 89
* 1 13640
+ 13645 926
= 117 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 13644 13651
imp 13652 89
= 624 13640
imp 13654 89
all 13655
imp 13656 89
+ 13645 132
= 117 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13657 13663
imp 13664 89
* 8743 117
s 13666
= 1721 13667
imp 13668 89
all 13669
imp 13670 89
* 1 13667
+ 13672 257
= 132 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13671 13678
imp 13679 89
= 7 13667
imp 13681 89
all 13682
imp 13683 89
+ 13672 5
= 132 13685
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 13684 13690
imp 13691 89
imp 13692 3078
imp 13680 13693
* 8855 132
s 13695
= 174 13696
imp 13697 89
all 13698
imp 13699 89
* 1 13696
+ 13701 17
= 257 13702
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 13700 13707
imp 13708 89
= 7 13696
imp 13710 89
all 13711
imp 13712 89
+ 13701 5
= 257 13714
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 13713 13719
imp 13720 89
imp 13721 109
imp 13709 13722
all 13723
= 174 446
imp 13725 89
all 13726
imp 13727 89
+ 13567 17
= 574 13729
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13728 13734
imp 13735 89
imp 13575 109
imp 13736 13737
all 13738
all 13739
= 581 524
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 522 13745
imp 13746 89
= 581 679
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 678 13752
imp 13753 89
imp 13754 109
imp 13747 13755
all 13756
all 13757
all 13758
spec 692 17 2250
spec 13759 5 13760
spec 13740 623 13761
spec 13724 117 13762
spec 13694 7332 13763
mp 13665 13764 2250
= 1721 625
imp 13766 89
all 13767
imp 13768 89
= 2081 851
imp 13770 89
all 13771
imp 13772 89
* 851 117
s 13774
= 7 13775
imp 13776 89
all 13777
imp 13778 89
* 1 13775
+ 13780 5
= 132 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
= 822 13667
imp 13789 89
all 13790
imp 13791 89
+ 13672 820
= 132 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13792 13798
imp 13799 89
imp 13788 13800
imp 13773 13801
imp 7252 13548
all 13803
spec 13804 132 2250
spec 13802 1 13805
spec 97 623 2250
mp 13769 13806 13807
mp 13448 13808 2250
mp 13653 13765 13809
mp 13427 13638 13810
intro 13811
mp 13430 13472 13812
intro 13813
mp 13471 2250 13814
intro 13815
gen 13816
mp 13450 13464 13817
intro 13818
dne 13819
intro 13820
mp 984 2250 2250
intro 13822
intro 13823
mp 986 2250 13824
intro 13825
dne 13826
mp 984 13821 13827
intro 13828
mp 858 2250 2250
intro 13830
intro 13831
mp 986 2250 13832
intro 13833
dne 13834
mp 858 13829 13835
intro 13836
mp 987 2250 2250
intro 13838
intro 13839
mp 989 2250 13840
intro 13841
dne 13842
mp 987 13837 13843
intro 13844
mp 237 2250 2250
intro 13846
intro 13847
mp 989 2250 13848
intro 13849
dne 13850
mp 237 13845 13851
intro 13852
mp 990 13853 2250
mp 13433 2250 13854
intro 13855
gen 13856
mp 992 2250 13857
intro 13858
dne 13859
mp 13426 2250 13860
intro 13861
gen 13862
mp 995 2250 13863
intro 13864
dne 13865
intro 13866
gen 13867
gen 13868
gen 13869
mp 1058 13425 13870
intro 13871
= 624 11847
imp 13873 89
all 13874
imp 13875 89
+ 13524 132
= 117 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 13876 13882
imp 13883 89
= 7 11847
imp 13885 89
all 13886
imp 13887 89
+ 13524 5
= 117 13889
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 13888 13894
imp 13895 89
imp 13896 2955
imp 13884 13897
= 174 11858
imp 13899 89
all 13900
imp 13901 89
* 1 11858
+ 13903 17
= 132 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13902 13909
imp 13910 89
= 7 11858
imp 13912 89
all 13913
imp 13914 89
+ 13903 5
= 132 13916
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
imp 13915 13921
imp 13922 89
imp 13923 109
imp 13911 13924
all 13925
= 574 524
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 522 13931
imp 13932 89
= 574 679
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 678 13938
imp 13939 89
imp 13940 109
imp 13933 13941
all 13942
all 13943
all 13944
spec 692 5 2250
spec 13945 1 13946
spec 690 0 13947
spec 13926 17 13948
spec 13898 51 13949
mp 956 13950 2250
mp 237 13951 2250
intro 13952
mp 956 2250 2250
intro 13954
intro 13955
mp 958 2250 13956
intro 13957
dne 13958
mp 956 13953 13959
intro 13960
mp 944 2250 2250
intro 13962
intro 13963
mp 958 2250 13964
intro 13965
dne 13966
mp 944 13961 13967
intro 13968
mp 959 2250 2250
intro 13970
intro 13971
mp 961 2250 13972
intro 13973
dne 13974
mp 959 13969 13975
intro 13976
mp 961 2250 13848
intro 13978
dne 13979
mp 237 13977 13980
intro 13981
mp 962 13982 2250
mp 2171 2250 13983
intro 13984
gen 13985
mp 964 2250 13986
intro 13987
dne 13988
mp 2366 2250 13989
intro 13990
gen 13991
mp 967 2250 13992
intro 13993
dne 13994
intro 13995
gen 13996
gen 13997
mp 972 13872 13998
intro 13999
* 623 17
+ 14001 1
= 14002 153
imp 14003 89
all 14004
imp 14005 89
= 914 14001
imp 14007 89
all 14008
imp 14009 89
* 625 117
= 1142 14011
imp 14012 89
all 14013
imp 14014 89
+ 14011 1
= 14016 5
imp 14017 89
all 14018
imp 14019 89
= 1142 5
imp 14021 89
all 14022
imp 14023 89
imp 14020 14024
imp 14015 14025
= 12743 17
imp 14027 89
all 14028
imp 14029 89
= 12743 5
imp 14031 89
all 14032
imp 14033 89
imp 113 14034
imp 14030 14035
all 14036
s 153
spec 130 14038 2250
spec 14037 1325 14039
spec 14026 70 14040
+ 151 51
+ 14042 1
= 14043 14001
imp 14044 89
all 14045
imp 14046 89
= 914 14042
imp 14048 89
all 14049
imp 14050 89
+ 1140 51
= 1142 14052
imp 14053 89
all 14054
imp 14055 89
+ 14052 1
= 14057 5
imp 14058 89
all 14059
imp 14060 89
imp 14061 14024
imp 14056 14062
+ 153 51
spec 14037 14064 14039
spec 14063 1325 14065
= 14038 14064
= 913 1
imp 14068 14024
spec 115 14038 2250
spec 14069 14064 14070
+ 51 9434
= 1 14042
= 14042 1
+ 9434 51
+ 1593 1
+ 1 1593
= 14076 14077
spec 15 9434 2250
spec 14078 51 14079
= 14042 2364
spec 9719 5 9720
refl 14064
law 14083
subst 14081 153 9434 14082 14084
subst 14074 14075 14072 14080 14085
subst 14073 14064 14072 14086 14084
s 9434
+ 1593 51
= 1 14089
= 14089 1
+ 9434 0
s 14092
+ 1593 0
s 14094
= 14095 198
add0 9434
law 14097
refl 14093
law 14099
subst 14096 14092 9434 14098 14100
addS 9434 0
law 14102
subst 14091 14093 14088 14101 14103
refl 14075
law 14105
subst 14090 14075 14088 14104 14106
= 913 198
refl 14038
law 14109
subst 14108 153 9434 14082 14110
subst 14068 14088 14075 14107 14111
subst 14068 14075 14072 14080 14112
subst 14068 14072 14064 14087 14113
mp 14067 14071 14114
mp 14051 14066 14115
+ 151 17
+ 14117 1
= 14118 14001
imp 14119 89
all 14120
imp 14121 89
= 14043 14117
imp 14123 89
all 14124
imp 14125 89
+ 1140 117
= 14057 14127
imp 14128 89
all 14129
imp 14130 89
+ 14127 1
= 14132 5
imp 14133 89
all 14134
imp 14135 89
imp 14136 14061
imp 14131 14137
+ 1857 51
+ 14139 1
= 14140 17
imp 14141 89
all 14142
imp 14143 89
= 14140 5
imp 14145 89
all 14146
imp 14147 89
imp 113 14148
imp 14144 14149
all 14150
+ 153 5
spec 130 14064 2250
spec 14151 14152 14153
spec 14138 1325 14154
= 152 151
imp 14156 89
all 14157
imp 14158 89
+ 1140 1
= 14160 1140
imp 14161 89
all 14162
imp 14163 89
+ 1140 5
= 14057 14165
imp 14166 89
all 14167
imp 14168 89
imp 307 14169
imp 14164 14170
+ 1857 1
= 14172 1857
imp 14173 89
all 14174
imp 14175 89
+ 1857 17
+ 14177 1
+ 1857 5
= 14178 14179
imp 14180 89
all 14181
imp 14182 89
imp 113 14183
imp 14176 14184
all 14185
+ 7623 1
= 14187 117
imp 14188 89
all 14189
imp 14190 89
+ 7623 17
+ 14192 1
= 14193 140
imp 14194 89
all 14195
imp 14196 89
imp 113 14197
imp 14191 14198
all 14199
all 14200
spec 149 153 2250
spec 14201 153 14202
spec 14186 51 14203
spec 14171 5 14204
spec 97 153 2250
mp 14159 14205 14206
mp 303 14207 2250
mp 14126 14155 14208
= 14152 1325
= 14117 1
imp 14211 14136
spec 115 14152 2250
spec 14212 1325 14213
+ 5 9434
= 1 14001
= 14001 1
* 3978 5
* 4076 17
= 14219 1
+ 223 153
+ 11846 151
= 14222 1
+ 5 153
+ 17 151
= 14225 25
refl 14224
law 14227
subst 14226 153 9434 14082 14228
+ 1 151
= 14222 14230
refl 14221
law 14232
subst 14231 223 5 11895 14233
subst 14223 14224 14215 14229 14234
* 4076 1
+ 55 1485
= 14236 14237
* 2371 1
+ 55 59
= 14239 14240
all 14241
spec 80 51 2250
spec 14242 117 14243
spec 14238 5 14244
subst 14220 14221 14215 14235 14245
= 14001 9432
= 623 1
spec 9544 51 9545
= 1 12913
= 12913 1
s 10578
= 14252 198
add0 117
law 14254
refl 7509
law 14256
subst 14253 7508 117 14255 14257
addS 117 0
law 14259
subst 14251 7509 361 14258 14260
refl 7503
law 14262
subst 14250 7503 361 14261 14263
subst 14248 7503 3978 14249 14264
refl 1325
law 14266
subst 14247 361 3978 14265 14267
subst 14217 14218 14215 14246 14268
subst 14216 1325 14215 14269 14267
+ 9434 5
spec 14078 5 14079
= 14117 42
refl 14152
law 14274
subst 14273 153 9434 14082 14275
subst 14211 14271 14215 14272 14276
subst 14211 14215 1325 14270 14277
mp 14210 14214 14278
mp 14122 14209 14279
mp 14047 14116 14280
mp 14010 14041 14281
= 14016 1483
imp 14283 89
all 14284
imp 14285 89
imp 126 14286
imp 7939 14287
* 851 17
+ 14289 1
= 14290 1457
imp 14291 89
all 14292
imp 14293 89
imp 113 14294
imp 7969 14295
all 14296
* 1722 17
+ 14298 1
= 14299 153
imp 14300 89
all 14301
imp 14302 89
imp 113 14303
imp 7989 14304
all 14305
all 14306
spec 162 361 2250
spec 14307 17 14308
spec 14297 5 14309
spec 14288 1 14310
mp 912 14311 2250
mp 113 14312 2250
mp 14006 14282 14313
intro 14314
intro 14315
intro 14316
gen 14317
gen 14318
gen 14319
gen 14320
mp 925 14000 14321
intro 14322
imp 8383 89
all 14324
imp 14325 89
spec 14324 1 2250
intro 2250
mp 899 2250 14328
mp 122 2250 2250
intro 14330
dne 14331
intro 14332
mp 900 14329 14333
intro 14334
mp 903 14327 14335
intro 14336
mp 14326 2250 14337
intro 14338
gen 14339
mp 208 11277 14340
intro 14341
dne 14342
mp 906 2250 14343
intro 14344
+ 1 0
= 14346 5
imp 209 14347
= 0 0
imp 113 14349
imp 14350 89
imp 14348 14351
imp 14352 89
spec 904 0 2250
= 10526 1
spec 218 5 11376
mp 209 14356 2250
mp 113 14357 2250
add0 1
law 14359
subst 14355 1 5 14358 14360
intro 14361
mp 14348 2250 14362
intro 3038
mp 14350 14363 14364
intro 14365
mp 14353 14354 14366
intro 14367
mp 906 2250 14368
intro 14369
mp 205 14345 14370
intro 14371
dne 14372
gen 14373
gen 14374
mp 908 14323 14375
intro 14376
imp 996 89
all 14378
imp 14379 89
imp 896 14380
all 14381
imp 968 89
all 14383
imp 14384 89
ind 896
spec 14383 51 2250
mp 292 14387 11591
intro 14388
mp 14385 14386 14389
imp 7283 89
all 14391
imp 14392 89
spec 14391 9432 2250
s 9736
+ 14395 1
= 14396 7258
imp 14397 89
all 14398
imp 14399 89
+ 7263 9736
= 17 14401
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 14400 14406
imp 14407 89
imp 14408 89
imp 7255 14409
imp 14410 89
imp 14411 89
imp 237 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 1046 14420
s 9803
+ 14422 1
= 14423 864
imp 14424 89
all 14425
imp 14426 89
+ 869 9803
= 17 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14427 14433
imp 14434 89
imp 14435 89
imp 7306 14436
imp 14437 89
imp 14438 89
imp 237 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 1131 14447
all 14448
spec 892 17 2250
spec 14449 5 14450
spec 14421 1 14451
mp 850 14452 2250
mp 889 14394 14453
intro 14454
mp 14393 2250 14455
intro 14456
gen 14457
mp 895 2250 14458
intro 14459
dne 14460
intro 14461
gen 14462
mp 14382 14390 14463
gen 14464
mp 898 14377 14465
intro 14466
s 9386
+ 14468 1
= 14469 7258
imp 14470 89
all 14471
imp 14472 89
+ 7263 9386
= 17 14474
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14473 14479
imp 14480 89
imp 14481 89
imp 7255 14482
imp 14483 89
imp 14484 89
imp 237 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
* 257 581
s 14494
+ 14495 1
= 14496 8745
imp 14497 89
all 14498
imp 14499 89
+ 8750 14494
= 17 14501
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 14500 14506
imp 14507 89
imp 14508 89
imp 8823 14509
imp 14510 89
imp 14511 89
imp 237 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
= 7 443
imp 14521 89
all 14522
imp 14523 89
* 1 443
+ 14525 5
= 574 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14524 14531
imp 14532 89
imp 14533 256
imp 8739 14534
all 14535
all 14536
imp 14537 89
imp 14508 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 590 256
imp 8851 14546
all 14547
all 14548
imp 14549 89
imp 8870 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
= 785 754
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 751 14563
imp 14564 89
imp 14565 256
imp 745 14566
all 14567
all 14568
imp 14569 89
imp 741 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
all 14578
all 14579
spec 777 5 2250
spec 14580 1 14581
spec 775 361 14582
spec 14558 1593 14583
* 574 752
s 14585
+ 14586 1
= 14587 8857
imp 14588 89
all 14589
imp 14590 89
+ 8862 14585
= 17 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14591 14597
imp 14598 89
imp 14599 89
imp 8854 14600
imp 14601 89
imp 14602 89
imp 237 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
* 581 785
s 14612
+ 14613 1
= 14614 12050
imp 14615 89
all 14616
imp 14617 89
+ 12055 14612
= 17 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 14618 14624
imp 14625 89
imp 14626 89
imp 12047 14627
imp 14628 89
imp 14629 89
imp 237 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
= 117 230
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 228 14643
imp 14644 89
= 257 1758
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 1757 14650
imp 14651 89
imp 13457 14652
imp 8851 14653
all 14654
all 14655
= 117 14592
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14591 14661
imp 14662 89
imp 14663 89
imp 14656 14664
imp 14665 89
imp 14666 89
imp 14645 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
spec 14636 5 2250
spec 14670 1 2250
= 222 11858
imp 14675 89
all 14676
imp 14677 89
+ 13903 51
= 132 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14678 14684
imp 14685 89
= 294 851
imp 14687 89
all 14688
imp 14689 89
= 294 1722
imp 14691 89
all 14692
imp 14693 89
= 7 11921
imp 14695 89
all 14696
imp 14697 89
* 1 11921
+ 14699 5
= 257 14700
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 14698 14705
imp 14706 89
imp 14707 13896
imp 14694 14708
spec 14536 0 2250
spec 14709 51 14710
spec 298 257 2250
mp 14690 14711 14712
mp 14686 14713 2250
mp 237 2250 14714
= 5 581
imp 14716 89
* 261 257
s 14718
= 1104 14719
imp 14720 89
all 14721
imp 14722 89
* 1 14719
+ 14724 1102
= 574 14725
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14723 14730
imp 14731 89
+ 261 1
= 14733 1922
imp 14734 89
all 14735
imp 14736 89
+ 3089 1
= 14738 2082
imp 14739 89
all 14740
imp 14741 89
* 3089 574
s 14743
= 7 14744
imp 14745 89
all 14746
imp 14747 89
* 1 14744
+ 14749 5
= 581 14750
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
imp 14748 14755
imp 14756 89
* 3089 132
s 14758
= 7 14759
imp 14760 89
all 14761
imp 14762 89
* 1 14759
+ 14764 5
= 257 14765
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
imp 14763 14770
imp 14771 89
imp 14757 14772
imp 14742 14773
imp 761 14533
imp 12044 14775
all 14776
spec 14777 6 2250
spec 14774 9968 14778
= 14738 6
imp 14780 89
all 14781
imp 14782 89
imp 7825 14783
spec 180 6 2250
spec 14784 581 14785
mp 1182 14786 2250
mp 14737 14779 14787
= 727 785
imp 14789 89
all 14790
imp 14791 89
* 361 574
s 14793
= 7 14794
imp 14795 89
all 14796
imp 14797 89
* 1 14794
+ 14799 5
= 581 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14798 14805
imp 14806 89
= 1753 14744
imp 14808 89
all 14809
imp 14810 89
+ 14749 1751
= 581 14812
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
imp 14811 14817
imp 14818 89
imp 14807 14819
imp 14792 14820
* 261 581
s 14822
= 1704 14823
imp 14824 89
all 14825
imp 14826 89
* 1 14823
+ 14828 1702
= 752 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14827 14834
imp 14835 89
imp 761 14836
imp 2123 14837
all 14838
spec 14839 5 2250
spec 14821 1 14840
mp 1182 14841 2250
all 14777
imp 12084 795
all 14844
all 14845
= 727 2082
imp 14847 89
all 14848
imp 14849 89
imp 686 14807
imp 14850 14851
imp 14846 14852
= 174 1924
imp 14854 89
all 14855
imp 14856 89
* 173 785
s 14858
= 7 14859
imp 14860 89
all 14861
imp 14862 89
* 1 14859
+ 14864 5
= 1750 14865
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 14863 14870
imp 14871 89
imp 14872 761
imp 14857 14873
all 14874
all 14875
imp 14533 761
imp 12044 14877
imp 14876 14878
all 14879
* 173 1750
s 14881
= 7 14882
imp 14883 89
all 14884
imp 14885 89
* 1 14882
+ 14887 5
= 1701 14888
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
imp 14886 14893
imp 14894 89
imp 14895 794
imp 573 14896
all 14897
all 14898
imp 590 794
imp 802 14900
imp 14899 14901
all 14902
all 14903
* 173 1701
s 14905
= 7 14906
imp 14907 89
all 14908
imp 14909 89
* 1 14906
+ 14911 5
= 1902 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 14910 14917
imp 14918 89
= 1750 583
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 580 14924
imp 14925 89
imp 14919 14926
imp 573 14927
all 14928
all 14929
= 752 705
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 703 14935
imp 14936 89
imp 14937 14872
imp 802 14938
imp 14930 14939
all 14940
all 14941
all 14942
* 173 1902
s 14944
= 7 14945
imp 14946 89
all 14947
imp 14948 89
* 1 14945
+ 14950 5
= 1995 14951
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 14949 14956
imp 14957 89
imp 14958 590
imp 573 14959
all 14960
all 14961
imp 809 14895
imp 802 14963
imp 14962 14964
all 14965
all 14966
all 14967
all 14968
= 1897 787
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 784 14974
imp 14975 89
imp 14976 590
imp 573 14977
all 14978
all 14979
= 1902 583
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 580 14985
imp 14986 89
imp 809 14987
imp 802 14988
imp 14980 14989
all 14990
all 14991
all 14992
all 14993
all 14994
spec 818 257 2250
spec 14995 132 14996
spec 14969 117 14997
spec 14943 17 14998
spec 14904 1722 14999
spec 14880 5 15000
spec 14853 1 15001
mp 14843 15002 2250
mp 8739 15003 2250
mp 256 15004 2250
mp 14533 14842 15005
mp 14732 14788 15006
intro 15007
= 25 752
imp 15009 89
all 15010
imp 15011 89
imp 2373 89
imp 15013 7825
imp 126 15014
spec 215 5 2250
spec 15015 581 15016
= 727 6
imp 15018 89
all 15019
imp 15020 89
imp 15021 126
spec 330 5 2250
spec 15022 581 15023
mp 8739 15024 2250
mp 15012 15017 15025
mp 14717 15026 2250
mp 1182 15008 15027
mp 1116 2250 15028
intro 15029
* 17 1750
s 15031
+ 15032 1
s 6
* 15034 132
s 15035
= 15033 15036
imp 15037 89
all 15038
imp 15039 89
* 1 15036
+ 15041 15031
= 257 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 15040 15047
imp 15048 89
subst 2580 5 581 2250 2582
* 12088 132
s 15051
= 1753 15052
imp 15053 89
all 15054
imp 15055 89
* 1 15052
+ 15057 1751
= 257 15058
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 15056 15063
imp 15064 89
* 1922 117
s 15066
= 7 15067
imp 15068 89
all 15069
imp 15070 89
* 1 15067
+ 15072 5
= 132 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15071 15078
imp 15079 89
= 1955 15067
imp 15081 89
all 15082
imp 15083 89
+ 15072 581
= 132 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15084 15090
imp 15091 89
* 2082 132
s 15093
= 1923 15094
imp 15095 89
all 15096
imp 15097 89
* 1 15094
+ 15099 752
= 257 15100
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 15098 15105
imp 15106 89
= 7 15094
imp 15108 89
all 15109
imp 15110 89
+ 15099 5
= 257 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15111 15117
imp 15118 89
= 581 1
imp 15119 15120
imp 15107 15121
* 3802 257
s 15123
= 174 15124
imp 15125 89
all 15126
imp 15127 89
* 1 15124
+ 15129 17
= 574 15130
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 15128 15135
imp 15136 89
= 7 15124
imp 15138 89
all 15139
imp 15140 89
+ 15129 5
= 574 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 15141 15147
imp 15148 89
imp 15149 109
imp 15137 15150
all 15151
= 174 14794
imp 15153 89
all 15154
imp 15155 89
+ 14799 17
= 581 15157
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 15156 15162
imp 15163 89
imp 14807 109
imp 15164 15165
all 15166
all 15167
= 752 524
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 522 15173
imp 15174 89
= 752 679
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 678 15180
imp 15181 89
imp 15182 109
imp 15175 15183
all 15184
all 15185
all 15186
spec 692 117 2250
spec 15187 17 15188
spec 15168 581 15189
spec 15152 574 15190
spec 15122 1 15191
* 1922 257
s 15193
= 1955 15194
imp 15195 89
all 15196
imp 15197 89
* 1 15194
+ 15199 581
= 574 15200
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 15198 15205
imp 15206 89
= 1923 1922
imp 15208 89
all 15209
imp 15210 89
= 4145 2082
imp 15212 89
all 15213
imp 15214 89
* 2082 574
s 15216
= 7 15217
imp 15218 89
all 15219
imp 15220 89
* 1 15217
+ 15222 5
= 581 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15221 15228
imp 15229 89
imp 15230 15119
imp 15215 15231
spec 14777 581 2250
spec 15232 574 15233
spec 97 1722 2250
mp 15211 15234 15235
mp 15207 15236 2250
mp 15092 15192 15237
= 174 487
imp 15239 89
all 15240
imp 15241 89
* 1 487
+ 15243 17
= 257 15244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15242 15249
imp 15250 89
subst 15251 5 581 2250 2250
mp 15080 15238 15252
subst 15065 574 1 15253 2250
subst 15049 581 5 15050 15254
mp 1116 2250 15255
intro 15256
mp 14717 15030 15257
intro 15258
dne 15259
intro 15260
intro 15261
gen 15262
gen 15263
mp 8823 2250 15264
mp 14508 15265 2250
intro 15266
mp 14511 14715 15267
intro 15268
mp 14514 14674 15269
intro 15270
mp 14672 14673 15271
intro 15272
intro 15273
mp 14537 2250 2250
intro 15275
intro 15276
mp 14539 2250 15277
intro 15278
dne 15279
mp 14537 15274 15280
intro 15281
mp 14508 2250 2250
intro 15283
intro 15284
mp 14539 2250 15285
intro 15286
dne 15287
mp 14508 15282 15288
intro 15289
mp 14540 15290 2250
mp 14638 2250 15291
intro 15292
gen 15293
mp 14542 2250 15294
intro 15295
dne 15296
mp 14611 2250 15297
intro 15298
gen 15299
mp 14545 14584 15300
intro 15301
dne 15302
intro 15303
mp 741 2250 2250
intro 15305
intro 15306
mp 840 2250 15307
intro 15308
dne 15309
mp 741 15304 15310
intro 15311
mp 838 2250 2250
intro 15313
intro 15314
mp 840 2250 15315
intro 15316
dne 15317
mp 838 15312 15318
intro 15319
mp 841 2250 2250
intro 15321
intro 15322
mp 843 2250 15323
intro 15324
dne 15325
mp 841 15320 15326
intro 15327
mp 843 2250 13848
intro 15329
dne 15330
mp 237 15328 15331
intro 15332
mp 844 15333 2250
mp 14520 2250 15334
intro 15335
gen 15336
mp 846 2250 15337
intro 15338
dne 15339
mp 14493 2250 15340
intro 15341
gen 15342
mp 849 2250 15343
intro 15344
dne 15345
intro 15346
gen 15347
gen 15348
gen 15349
mp 893 14467 15350
intro 15351
* 361 581
s 15353
= 7 15354
imp 15355 89
all 15356
imp 15357 89
* 1 15354
+ 15359 5
= 752 15360
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 15358 15365
imp 15366 89
imp 15367 89
all 15368
imp 794 89
all 15370
imp 15371 89
= 1750 249
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 247 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
all 15382
spec 398 574 2250
spec 15383 257 15384
spec 15372 5 15385
= 174 15354
imp 15387 89
all 15388
imp 15389 89
+ 15359 17
= 752 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 15390 15396
imp 15397 89
* 623 752
s 15399
= 7 15400
imp 15401 89
all 15402
imp 15403 89
* 1 15400
+ 15405 5
= 785 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15404 15411
imp 15412 89
* 623 574
s 15414
= 174 15415
imp 15416 89
all 15417
imp 15418 89
* 1 15415
+ 15420 17
= 581 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15419 15426
imp 15427 89
= 7 15415
imp 15429 89
all 15430
imp 15431 89
+ 15420 5
= 581 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15432 15438
imp 15439 89
imp 15440 109
imp 15428 15441
* 625 581
s 15443
= 174 15444
imp 15445 89
all 15446
imp 15447 89
* 1 15444
+ 15449 17
= 752 15450
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
imp 15448 15455
imp 15456 89
= 7 15444
imp 15458 89
all 15459
imp 15460 89
+ 15449 5
= 752 15462
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 15461 15467
imp 15468 89
imp 15469 109
imp 15457 15470
all 15471
* 361 752
s 15473
= 174 15474
imp 15475 89
all 15476
imp 15477 89
* 1 15474
+ 15479 17
= 785 15480
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 15478 15485
imp 15486 89
= 7 15474
imp 15488 89
all 15489
imp 15490 89
+ 15479 5
= 785 15492
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 15491 15497
imp 15498 89
imp 15499 109
imp 15487 15500
all 15501
all 15502
= 1750 524
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 522 15508
imp 15509 89
= 1750 679
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 678 15515
imp 15516 89
imp 15517 109
imp 15510 15518
all 15519
all 15520
all 15521
spec 692 257 2250
spec 15522 132 15523
spec 15503 17 15524
spec 15472 1 15525
spec 15442 5 15526
imp 15413 15440
imp 7835 15528
imp 745 14873
all 15530
spec 15531 17 2250
spec 15529 1 15532
mp 7805 15533 2250
mp 15367 15534 2250
mp 13575 15527 15535
mp 13736 15536 2250
subst 15413 1 5 15537 2250
mp 15398 2250 15538
intro 15539
gen 15540
mp 15369 15386 15541
intro 15542
dne 15543
intro 15544
intro 15545
intro 15546
gen 15547
gen 15548
gen 15549
gen 15550
gen 15551
gen 15552
gen 15553
mp 819 15352 15554
intro 15555
imp 426 346
imp 307 15557
all 15558
+ 10375 1
= 15560 5
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 15559 15565
imp 15566 89
imp 15567 89
imp 307 15568
imp 15569 89
imp 15570 89
all 15571
+ 574 117
+ 15573 1
= 15574 5
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 349 15579
imp 15580 89
imp 15581 89
imp 307 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
spec 359 118 2250
spec 15587 5 15588
imp 794 256
imp 1000 15590
all 15591
all 15592
imp 15593 89
imp 1083 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 761 712
imp 745 15603
all 15604
all 15605
imp 15606 89
all 15607
imp 7797 346
imp 307 15609
all 15610
imp 794 712
imp 1000 15612
all 15613
all 15614
imp 15615 89
all 15616
imp 15617 89
imp 3071 15618
imp 15611 15619
imp 307 15620
imp 14872 712
imp 573 15622
all 15623
all 15624
imp 15625 89
all 15626
imp 15627 89
imp 4099 15628
imp 349 15629
imp 307 15630
all 15631
= 1701 583
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 580 15637
imp 15638 89
imp 15639 712
imp 573 15640
all 15641
all 15642
imp 15643 89
all 15644
imp 15645 89
imp 4109 15646
imp 349 15647
imp 307 15648
all 15649
all 15650
spec 725 132 2250
spec 15651 117 15652
spec 15632 17 15653
spec 15621 1 15654
mp 307 15655 2250
mp 15559 15656 2250
= 1808 10375
imp 15658 89
all 15659
imp 15660 89
= 1679 15573
imp 15662 89
all 15663
imp 15664 89
imp 15578 3071
imp 15665 15666
= 1687 17
imp 15668 89
all 15669
imp 15670 89
imp 113 4099
imp 15671 15672
all 15673
spec 130 132 2250
spec 15674 10733 15675
spec 15667 1 15676
= 10733 10733
spec 15659 5 2250
refl 10733
law 15680
mp 15678 15679 15681
intro 15682
mp 15661 15677 15683
mp 15564 15684 2250
mp 3065 15657 15685
imp 14872 256
imp 1182 15687
all 15688
all 15689
imp 15690 89
imp 2276 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
s 14011
= 624 15700
imp 15701 89
all 15702
imp 15703 89
* 1 15700
+ 15705 132
= 5 15706
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
imp 15704 15711
imp 15712 89
= 132 14526
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
imp 14524 15718
imp 15719 89
= 117 14526
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 14524 15725
imp 15726 89
imp 15720 15727
imp 1000 15728
all 15729
all 15730
imp 15731 89
imp 15713 15732
imp 15733 89
imp 15734 89
all 15735
imp 7797 478
imp 307 15737
all 15738
= 8 574
imp 15740 89
all 15741
imp 15742 89
imp 15743 559
imp 307 15744
all 15745
* 851 132
s 15747
= 174 15748
imp 15749 89
all 15750
imp 15751 89
* 1 15748
+ 15753 17
= 5 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15752 15759
imp 15760 89
= 257 583
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 580 15766
imp 15767 89
imp 15768 597
imp 1182 15769
all 15770
all 15771
imp 15772 89
imp 15761 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 342 15778
imp 15746 15779
imp 555 15780
imp 342 430
imp 307 15782
all 15783
= 5 13729
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 13728 15789
imp 15790 89
= 574 754
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 751 15796
imp 15797 89
= 117 754
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 751 15803
imp 15804 89
imp 15798 15805
imp 573 15806
all 15807
all 15808
imp 15809 89
imp 15791 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 426 15815
imp 15784 15816
imp 422 15817
all 15818
spec 613 1 2250
spec 612 5 15820
spec 15819 117 15821
spec 15781 17 15822
mp 303 15823 2250
mp 15739 15824 2250
= 15574 17
imp 15826 89
all 15827
imp 15828 89
= 118 15573
imp 15830 89
all 15831
imp 15832 89
+ 581 132
= 133 15834
imp 15835 89
all 15836
imp 15837 89
+ 15834 1
= 15839 5
imp 15840 89
all 15841
imp 15842 89
imp 15843 697
imp 15838 15844
spec 13346 10375 13347
spec 15845 5 15846
+ 17 257
= 15848 10375
spec 15831 257 2250
spec 7500 257 7501
mp 15849 15850 15851
intro 15852
mp 15833 15847 15853
mp 15829 15854 2250
mp 122 15825 15855
imp 14895 256
imp 1700 15857
all 15858
all 15859
imp 15860 89
imp 3247 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
spec 15867 1 2250
imp 794 15727
imp 1000 15871
all 15872
all 15873
imp 15874 89
imp 15713 15875
imp 15876 89
spec 15694 17 2250
mp 15713 2250 2250
= 257 14800
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 14798 15884
imp 15885 89
= 132 14800
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 14798 15891
imp 15892 89
imp 15886 15893
imp 13616 15894
= 257 754
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 751 15900
imp 15901 89
imp 15798 15902
imp 1700 15903
all 15904
spec 15905 5 2250
spec 15895 1 15906
mp 1000 15907 2250
* 361 785
s 15909
= 7 15910
imp 15911 89
all 15912
imp 15913 89
* 1 15910
+ 15915 5
= 1750 15916
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
imp 15914 15921
imp 15922 89
imp 15923 15886
imp 13616 15924
imp 14895 15798
imp 1700 15926
all 15927
spec 15928 5 2250
spec 15925 1 15929
mp 1000 15930 2250
mp 794 15931 2250
mp 15720 15908 15932
intro 15933
intro 15934
gen 15935
gen 15936
mp 15874 15879 15937
intro 15938
mp 15877 15878 15939
intro 15940
mp 15696 15870 15941
intro 15942
intro 15943
mp 15731 2250 2250
intro 15945
intro 15946
mp 15733 2250 15947
intro 15948
dne 15949
mp 15731 15944 15950
intro 15951
intro 15879
intro 15953
mp 15733 2250 15954
intro 15955
dne 15956
mp 15713 15952 15957
intro 15958
mp 15734 15959 2250
mp 15869 2250 15960
intro 15961
gen 15962
mp 15736 15856 15963
intro 15964
dne 15965
mp 15699 2250 15966
intro 15967
gen 15968
mp 15608 15686 15969
intro 15970
dne 15971
intro 15972
mp 15564 2250 2250
intro 15974
intro 15975
mp 15566 2250 15976
intro 15977
dne 15978
mp 15564 15973 15979
intro 15980
mp 15559 2250 2250
intro 15982
intro 15983
mp 15566 2250 15984
intro 15985
dne 15986
mp 15559 15981 15987
intro 15988
mp 15567 2250 2250
intro 15990
intro 15991
mp 15569 2250 15992
intro 15993
dne 15994
mp 15567 15989 15995
intro 15996
mp 307 2250 2250
intro 15998
intro 15999
mp 15569 2250 16000
intro 16001
dne 16002
mp 307 15997 16003
intro 16004
mp 15570 16005 2250
mp 15602 2250 16006
intro 16007
gen 16008
mp 15572 15589 16009
intro 16010
dne 16011
gen 16012
gen 16013
gen 16014
gen 16015
mp 778 15556 16016
intro 16017
= 174 132
imp 16019 89
all 16020
imp 16021 89
imp 761 15727
imp 16022 16023
all 16024
all 16025
imp 16026 89
all 16027
imp 16028 89
imp 342 16029
all 16030
spec 16030 5 2250
mp 11940 16032 11976
intro 16033
= 174 623
imp 16035 89
all 16036
imp 16037 89
imp 16038 16023
all 16039
all 16040
imp 16041 89
all 16042
imp 16043 89
imp 485 16044
imp 16030 16045
all 16046
= 2 17
imp 16048 89
all 16049
imp 16050 89
imp 241 713
all 16052
all 16053
imp 16054 89
all 16055
imp 16056 89
imp 16051 16057
ind 16030
= 0 249
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 247 16064
imp 16065 89
imp 14533 16066
imp 241 16067
all 16068
all 16069
spec 16055 0 2250
= 727 0
imp 16072 89
all 16073
imp 16074 89
imp 102 7825
imp 16075 16076
spec 7932 0 7933
spec 16077 5 16078
mp 241 16079 2250
spec 102 5 2250
mp 16051 16080 16081
mp 7924 7925 16082
intro 16083
dne 16084
intro 16085
intro 16086
gen 16087
gen 16088
mp 16070 16071 16089
intro 16090
intro 16091
mp 16058 16059 16092
mp 342 2250 2250
imp 794 597
imp 3085 16095
all 16096
all 16097
imp 16098 89
all 16099
imp 16100 89
imp 14807 89
all 16102
imp 761 89
all 16104
imp 16105 89
= 785 249
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 247 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
all 16116
spec 398 257 2250
spec 16117 132 16118
spec 16106 5 16119
imp 14872 15805
imp 855 16121
all 16122
all 16123
imp 16124 89
all 16125
imp 16126 89
* 623 257
s 16128
= 174 16129
imp 16130 89
all 16131
imp 16132 89
* 1 16129
+ 16134 17
= 5 16135
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 16133 16140
imp 16141 89
imp 15902 15805
imp 745 16143
all 16144
all 16145
imp 16146 89
imp 16142 16147
imp 16148 89
imp 16149 89
all 16150
imp 7797 2335
imp 307 16152
all 16153
* 625 574
s 16155
= 174 16156
imp 16157 89
all 16158
imp 16159 89
* 1 16156
+ 16161 17
= 5 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16160 16167
imp 16168 89
= 574 787
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 784 16174
imp 16175 89
= 117 787
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 784 16181
imp 16182 89
imp 16176 16183
imp 1000 16184
all 16185
all 16186
imp 16187 89
imp 16169 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 7797 16193
imp 16154 16194
imp 1238 16195
imp 342 4862
imp 307 16197
all 16198
= 5 15391
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
imp 15390 16204
imp 16205 89
= 581 14865
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 14863 16211
imp 16212 89
= 117 14865
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
imp 14863 16218
imp 16219 89
imp 16213 16220
imp 573 16221
all 16222
all 16223
imp 16224 89
imp 16206 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 15743 16230
imp 16199 16231
imp 3421 16232
all 16233
= 752 583
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 580 16239
imp 16240 89
imp 16241 597
imp 573 16242
all 16243
all 16244
imp 16245 89
imp 569 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 342 16251
imp 562 16252
imp 555 16253
all 16254
all 16255
spec 613 5 2250
spec 16256 117 16257
spec 16234 17 16258
spec 16196 1 16259
mp 422 16260 2250
= 8 581
imp 16262 89
all 16263
imp 16264 89
imp 16265 2335
imp 307 16266
spec 16267 1 2250
mp 307 16268 2250
= 133 574
imp 16270 89
all 16271
imp 16272 89
= 25 257
imp 16274 89
all 16275
imp 16276 89
imp 3065 113
imp 16277 16278
spec 130 1 2250
spec 129 117 16280
spec 16279 257 16281
mp 426 16282 2250
mp 16273 16283 2250
mp 15743 16269 16284
intro 16285
intro 16286
gen 16287
mp 433 16261 16288
= 1687 132
imp 16290 89
all 16291
imp 16292 89
imp 4109 113
imp 15012 16294
spec 129 574 16280
spec 16295 117 16296
* 623 581
s 16298
= 7 16299
imp 16300 89
all 16301
imp 16302 89
* 1 16299
+ 16304 5
= 752 16305
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
imp 16303 16310
imp 16311 89
imp 16312 8537
= 8 785
imp 16314 89
all 16315
imp 16316 89
imp 794 16317
all 16318
= 8 1750
imp 16320 89
all 16321
imp 16322 89
imp 15379 16323
all 16324
all 16325
spec 618 574 2250
spec 16326 257 16327
spec 16319 17 16328
spec 16313 1 16329
mp 14807 16330 2250
mp 16265 16297 16331
mp 16293 16332 2250
mp 426 16289 16333
imp 14895 16183
imp 7252 16335
all 16336
all 16337
imp 16338 89
all 16339
imp 16340 89
spec 16339 1 2250
= 5 257
imp 16343 89
= 727 581
imp 16345 89
all 16346
imp 16347 89
= 574 15492
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 15491 16353
imp 16354 89
= 132 15492
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
imp 15491 16360
imp 16361 89
imp 16355 16362
imp 16348 16363
= 257 14865
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 14863 16369
imp 16370 89
imp 16213 16371
imp 1182 16372
all 16373
spec 16374 5 2250
spec 16364 1 16375
mp 745 16376 2250
* 361 1750
s 16378
= 7 16379
imp 16380 89
all 16381
imp 16382 89
* 1 16379
+ 16384 5
= 1701 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16383 16390
imp 16391 89
imp 16392 16355
imp 16348 16393
imp 14919 16213
imp 1182 16395
all 16396
spec 16397 5 2250
spec 16394 1 16398
mp 745 16399 2250
mp 14872 16400 2250
mp 15902 16377 16401
intro 16402
spec 15015 257 15016
spec 15022 257 15023
mp 855 16405 2250
mp 2632 16404 16406
mp 16344 16407 2250
mp 745 16403 16408
mp 15805 2250 16409
intro 16410
* 6 752
s 16412
= 174 16413
imp 16414 89
all 16415
imp 16416 89
* 1 16413
+ 16418 17
= 132 16419
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16417 16424
imp 16425 89
subst 2580 5 257 2250 2582
* 851 785
s 16428
= 7 16429
imp 16430 89
all 16431
imp 16432 89
* 1 16429
+ 16434 5
= 1750 16435
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
imp 16433 16440
imp 16441 89
* 1722 752
s 16443
= 7 16444
imp 16445 89
all 16446
imp 16447 89
* 1 16444
+ 16449 5
= 132 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16448 16455
imp 16456 89
= 624 16429
imp 16458 89
all 16459
imp 16460 89
+ 16434 132
= 1750 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16461 16467
imp 16468 89
* 1722 1750
s 16470
= 1721 16471
imp 16472 89
all 16473
imp 16474 89
* 1 16471
+ 16476 257
= 1701 16477
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
imp 16475 16482
imp 16483 89
= 7 16471
imp 16485 89
all 16486
imp 16487 89
+ 16476 5
= 1701 16489
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16488 16494
imp 16495 89
imp 16496 3078
imp 16484 16497
* 1922 1701
s 16499
= 174 16500
imp 16501 89
all 16502
imp 16503 89
* 1 16500
+ 16505 17
= 1902 16506
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16504 16511
imp 16512 89
= 7 16500
imp 16514 89
all 16515
imp 16516 89
+ 16505 5
= 1902 16518
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 16517 16523
imp 16524 89
imp 16525 109
imp 16513 16526
all 16527
* 361 1902
s 16529
= 174 16530
imp 16531 89
all 16532
imp 16533 89
* 1 16530
+ 16535 17
= 1995 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16534 16541
imp 16542 89
= 7 16530
imp 16544 89
all 16545
imp 16546 89
+ 16535 5
= 1995 16548
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16547 16553
imp 16554 89
imp 16555 109
imp 16543 16556
all 16557
all 16558
= 1897 524
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
imp 522 16564
imp 16565 89
= 1897 679
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 678 16571
imp 16572 89
imp 16573 109
imp 16566 16574
all 16575
all 16576
all 16577
spec 692 785 2250
spec 16578 752 16579
spec 16559 257 16580
spec 16528 117 16581
spec 16498 1 16582
mp 16469 16583 2250
mp 16442 16584 2250
subst 16457 117 1 16585 2250
intro 16586
* 6 1750
s 16588
= 174 16589
imp 16590 89
all 16591
imp 16592 89
* 1 16589
+ 16594 17
= 1701 16595
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 16593 16600
imp 16601 89
= 1 574
refl 257
law 16604
subst 16603 257 5 16427 16605
subst 16602 5 257 16606 2250
mp 16442 16587 16607
subst 16426 257 5 16427 16608
mp 15805 2250 16609
intro 16610
mp 16344 16411 16611
intro 16612
dne 16613
intro 16614
intro 16615
gen 16616
gen 16617
mp 16124 16342 16618
intro 16619
intro 16620
mp 16146 2250 2250
intro 16622
intro 16623
mp 16148 2250 16624
intro 16625
dne 16626
mp 16146 16621 16627
intro 16628
mp 16142 2250 2250
intro 16630
intro 16631
mp 16148 2250 16632
intro 16633
dne 16634
mp 16142 16629 16635
intro 16636
mp 16149 16637 2250
mp 16341 2250 16638
intro 16639
gen 16640
mp 16151 16334 16641
intro 16642
dne 16643
mp 16127 2250 16644
intro 16645
gen 16646
mp 16103 16120 16647
intro 16648
dne 16649
mp 16101 2250 16650
intro 16651
gen 16652
mp 16028 16094 16653
intro 16654
dne 16655
intro 16656
= 25 173
imp 16658 89
all 16659
imp 16660 89
imp 191 113
imp 16661 16662
spec 129 198 16280
spec 16663 17 16664
spec 107 1 2250
mp 107 16665 16666
mp 485 16667 2250
mp 342 16657 16668
intro 16669
intro 16670
gen 16671
mp 16047 16093 16672
mp 16031 16034 16673
intro 16674
intro 16675
intro 16676
gen 16677
gen 16678
gen 16679
gen 16680
mp 726 16018 16681
intro 16682
+ 532 5
= 16684 257
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 678 16689
imp 16690 89
+ 532 17
= 16692 257
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 522 16697
imp 16698 89
= 727 16129
imp 16700 89
all 16701
imp 16702 89
* 16129 1
+ 16704 117
= 16705 574
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16703 16710
imp 16711 89
= 7 16129
imp 16713 89
all 16714
imp 16715 89
+ 16704 5
= 16717 574
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16716 16722
imp 16723 89
imp 16724 2373
imp 16712 16725
* 16156 1
+ 16727 17
= 16728 581
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 16160 16733
imp 16734 89
= 7 16156
imp 16736 89
all 16737
imp 16738 89
+ 16727 5
= 16740 581
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
imp 16739 16745
imp 16746 89
imp 16747 109
imp 16735 16748
all 16749
= 649 752
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
imp 648 16755
imp 16756 89
= 367 752
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 365 16762
imp 16763 89
imp 16764 109
imp 16757 16765
all 16766
all 16767
spec 668 132 2250
spec 16768 242 16769
spec 16750 5 16770
spec 16726 1 16771
+ 16134 5
= 574 16773
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 16716 16778
imp 16779 89
imp 16780 16724
* 576 1
+ 16782 5
= 16783 581
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 580 16788
imp 16789 89
imp 590 16790
all 16791
= 752 249
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 247 16797
imp 16798 89
= 381 752
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
imp 247 16804
imp 16805 89
imp 16799 16806
all 16807
all 16808
spec 673 132 2250
spec 16809 117 16810
spec 16792 17 16811
spec 16781 5 16812
mp 531 16813 2250
mp 16699 16772 16814
spec 16781 1 16812
mp 686 16816 2250
mp 16691 16815 16817
intro 16818
intro 16819
gen 16820
gen 16821
gen 16822
gen 16823
gen 16824
mp 693 16683 16825
intro 16826
mp 247 2250 2250
intro 16828
intro 16829
mp 255 2250 16830
intro 16831
dne 16832
mp 247 2250 16833
mp 253 2250 2250
intro 16835
intro 16836
mp 255 2250 16837
intro 16838
dne 16839
spec 16694 1 2250
* 490 5
+ 16842 17
= 16843 1
refl 132
law 16845
subst 2336 132 249 2250 16846
= 16843 42
= 532 523
spec 66 243 2250
spec 16849 1 16850
refl 381
law 16852
subst 16848 380 248 16851 16853
subst 16844 249 132 16847 16854
mp 382 16841 16855
intro 16856
mp 16696 2250 16857
intro 16858
gen 16859
mp 252 16840 16860
intro 16861
dne 16862
mp 385 16834 16863
intro 16864
intro 16865
gen 16866
gen 16867
gen 16868
gen 16869
mp 674 16827 16870
intro 16871
imp 635 89
all 16873
+ 630 17
= 631 16875
= 9543 7499
= 132 117
imp 16877 16878
= 7459 13
= 257 5
imp 16880 16881
all 16882
spec 46 117 2250
spec 16883 17 16884
spec 16879 630 16885
+ 13434 132
= 16887 1
* 625 1
+ 16889 117
+ 13434 117
= 16890 16891
imp 342 2373
imp 126 16893
spec 219 5 2250
spec 16894 1 16895
= 727 625
imp 16897 89
all 16898
imp 16899 89
= 624 851
imp 16901 89
all 16902
imp 16903 89
+ 1020 117
= 16905 574
+ 16889 132
= 16907 574
imp 16908 209
imp 16906 16909
imp 16904 16910
= 1721 1722
imp 16912 89
all 16913
imp 16914 89
+ 1186 132
= 16916 581
* 851 1
+ 16918 257
= 16919 581
imp 16920 209
imp 16917 16921
imp 16915 16922
all 16923
= 2081 1922
imp 16925 89
all 16926
imp 16927 89
+ 1723 257
= 16929 752
* 1722 1
+ 16931 17
= 16932 752
imp 16933 209
imp 16930 16934
imp 16928 16935
all 16936
all 16937
= 624 2082
imp 16939 89
all 16940
imp 16941 89
+ 2127 117
= 16943 785
* 1922 1
+ 16945 17
= 16946 785
imp 16947 209
imp 16944 16948
imp 16942 16949
all 16950
all 16951
all 16952
= 631 1750
= 634 1750
imp 16955 209
imp 16954 16956
imp 629 16957
all 16958
all 16959
all 16960
all 16961
spec 643 257 2250
spec 16962 132 16963
spec 16953 17 16964
spec 16938 117 16965
spec 16924 1 16966
spec 16911 5 16967
mp 16900 16968 2250
mp 635 16969 2250
mp 632 16970 2250
mp 113 16896 16971
= 1721 851
imp 16973 89
all 16974
imp 16975 89
= 16887 574
= 16890 574
imp 16978 342
imp 16977 16979
imp 16976 16980
= 2081 1722
imp 16982 89
all 16983
imp 16984 89
+ 1186 257
= 16986 581
+ 16918 132
= 16988 581
imp 16989 209
imp 16987 16990
imp 16985 16991
all 16992
= 1955 1922
imp 16994 89
all 16995
imp 16996 89
+ 1723 574
= 16998 752
imp 16999 16934
imp 16997 17000
all 17001
all 17002
spec 16953 117 16964
spec 17003 17 17004
spec 16993 5 17005
spec 16981 1 17006
mp 629 17007 2250
mp 632 17008 2250
mp 635 17009 2250
mp 209 16972 17010
subst 2580 5 1 17011 2582
subst 1392 1 5 17012 7222
refl 16875
law 17014
subst 16892 5 1 17013 17015
= 1 16905
refl 634
law 17018
subst 17017 634 257 2250 17019
subst 4116 634 16875 17016 17020
subst 16888 257 16875 17021 2250
mp 16876 16886 17022
mp 1839 2250 17023
intro 17024
gen 17025
mp 16874 2250 17026
intro 17027
dne 17028
mp 37 2250 17029
intro 17030
gen 17031
mp 652 2250 17032
intro 17033
dne 17034
intro 17035
mp 660 2250 2250
intro 17037
intro 17038
mp 662 2250 17039
intro 17040
dne 17041
mp 660 17036 17042
intro 17043
mp 365 2250 2250
intro 17045
intro 17046
mp 662 2250 17047
intro 17048
dne 17049
mp 365 17044 17050
intro 17051
mp 663 17052 2250
intro 17053
mp 653 2250 2250
intro 17055
intro 17056
mp 655 2250 17057
intro 17058
dne 17059
mp 653 17054 17060
intro 17061
mp 648 2250 2250
intro 17063
intro 17064
mp 655 2250 17065
intro 17066
dne 17067
mp 648 17062 17068
intro 17069
mp 656 17070 2250
intro 17071
intro 17072
gen 17073
gen 17074
gen 17075
gen 17076
mp 669 16872 17077
intro 17078
s 16887
+ 17080 1
= 17081 16887
imp 17082 89
all 17083
imp 17084 89
spec 186 631 2250
+ 16905 1
= 17087 16887
imp 17088 89
all 17089
imp 17090 89
= 17081 16905
imp 17092 89
all 17093
imp 17094 89
+ 13774 257
s 17096
+ 17097 1
+ 14289 132
= 17098 17099
imp 17100 89
all 17101
imp 17102 89
+ 17099 1
= 17104 5
imp 17105 89
all 17106
imp 17107 89
= 17098 5
imp 17109 89
all 17110
imp 17111 89
imp 17108 17112
imp 17103 17113
* 1722 132
+ 17115 574
s 17116
+ 17117 1
= 17118 17
imp 17119 89
all 17120
imp 17121 89
= 17118 5
imp 17123 89
all 17124
imp 17125 89
imp 113 17126
imp 17122 17127
all 17128
s 631
spec 130 17130 2250
spec 17129 634 17131
spec 17114 631 17132
+ 13434 625
+ 17134 1
= 17135 16905
imp 17136 89
all 17137
imp 17138 89
= 17081 17134
imp 17140 89
all 17141
imp 17142 89
+ 13774 851
= 17098 17144
imp 17145 89
all 17146
imp 17147 89
+ 17144 1
= 17149 5
imp 17150 89
all 17151
imp 17152 89
imp 17153 17112
imp 17148 17154
+ 630 623
spec 17129 17156 17131
spec 17155 634 17157
+ 13434 623
+ 17159 1
= 17160 17134
imp 17161 89
all 17162
imp 17163 89
= 17081 17159
imp 17165 89
all 17166
imp 17167 89
+ 13774 625
= 17098 17169
imp 17170 89
all 17171
imp 17172 89
+ 17169 1
= 17174 5
imp 17175 89
all 17176
imp 17177 89
imp 17178 17112
imp 17173 17179
+ 630 361
spec 17129 17181 17131
spec 17180 17156 17182
= 17130 17181
= 17080 1
imp 17185 17112
spec 115 17130 2250
spec 17186 17181 17187
= 1 17159
addS 630 117
law 17190
refl 17181
law 17192
subst 17189 17181 17130 17191 17193
mp 17184 17188 17194
mp 17168 17183 17195
+ 13434 1
= 17197 13434
imp 17198 89
all 17199
imp 17200 89
+ 13774 1
= 17202 13774
imp 17203 89
all 17204
imp 17205 89
+ 13774 5
= 17174 17207
imp 17208 89
all 17209
imp 17210 89
imp 7916 17211
imp 17206 17212
+ 17115 1
= 17214 17115
imp 17215 89
all 17216
imp 17217 89
+ 17115 17
+ 17219 1
+ 17115 5
= 17220 17221
imp 17222 89
all 17223
imp 17224 89
imp 113 17225
imp 17218 17226
all 17227
+ 15193 1
= 17229 117
imp 17230 89
all 17231
imp 17232 89
+ 15193 17
+ 17234 1
= 17235 140
imp 17236 89
all 17237
imp 17238 89
imp 113 17239
imp 17233 17240
all 17241
all 17242
spec 149 630 2250
spec 17243 630 17244
spec 17228 361 17245
spec 17213 623 17246
spec 97 630 2250
mp 17201 17247 17248
mp 629 17249 2250
mp 17164 17196 17250
mp 17143 17158 17251
+ 1020 1
= 17253 16905
imp 17254 89
all 17255
imp 17256 89
= 17135 1020
imp 17258 89
all 17259
imp 17260 89
= 17149 14289
imp 17262 89
all 17263
imp 17264 89
= 14290 5
imp 17266 89
all 17267
imp 17268 89
imp 17269 17153
imp 17265 17270
+ 17115 1722
+ 17272 1
= 17273 17
imp 17274 89
all 17275
imp 17276 89
= 17273 5
imp 17278 89
all 17279
imp 17280 89
imp 113 17281
imp 17277 17282
all 17283
spec 130 17156 2250
spec 17284 633 17285
spec 17271 634 17286
* 625 173
+ 17288 1
= 17289 1020
imp 17290 89
all 17291
imp 17292 89
= 17135 17288
imp 17294 89
all 17295
imp 17296 89
* 851 361
= 17149 17298
imp 17299 89
all 17300
imp 17301 89
+ 17298 1
= 17303 5
imp 17304 89
all 17305
imp 17306 89
imp 17307 17153
imp 17302 17308
* 623 6
spec 17284 17310 17285
spec 17309 633 17311
= 17156 17310
= 17134 1
imp 17314 17153
spec 115 17156 2250
spec 17315 17310 17316
= 1 17288
mulS 623 5
law 17319
refl 17310
law 17321
subst 17318 17310 17156 17320 17322
mp 17313 17317 17323
mp 17297 17312 17324
= 17303 1186
imp 17326 89
all 17327
imp 17328 89
imp 7825 17329
imp 13773 17330
= 1955 1722
imp 17332 89
all 17333
imp 17334 89
= 14299 1723
imp 17336 89
all 17337
imp 17338 89
imp 113 17339
imp 17335 17340
all 17341
= 1923 117
imp 17343 89
all 17344
imp 17345 89
* 1922 17
+ 17347 1
= 17348 153
imp 17349 89
all 17350
imp 17351 89
imp 113 17352
imp 17346 17353
all 17354
all 17355
spec 162 623 2250
spec 17356 623 17357
spec 17342 6 17358
spec 17331 1 17359
mp 13769 17360 13807
mp 191 17361 2250
mp 17293 17325 17362
mp 17261 17287 17363
= 634 634
spec 17255 17 2250
mp 17365 17366 17019
intro 17367
mp 17257 17364 17368
mp 17139 17252 17369
mp 17095 17133 17370
= 634 631
= 16905 1
imp 17373 17108
spec 115 634 2250
spec 17374 631 17375
= 1 16887
refl 631
law 17378
subst 17377 631 257 2250 17379
subst 17373 257 631 17380 2250
mp 17372 17376 17381
mp 17091 17371 17382
mp 17085 17086 17383
intro 17384
mp 191 17385 8027
intro 17386
dne 17387
intro 17388
intro 17389
intro 17390
gen 17391
gen 17392
gen 17393
gen 17394
gen 17395
gen 17396
mp 644 17079 17397
intro 17398
imp 1392 89
spec 215 1 2250
spec 214 5 17401
mp 209 17402 11277
subst 1392 1 5 2250 7222
mp 109 7905 17404
mp 113 2250 17405
intro 17406
mp 17400 17403 17407
intro 17408
gen 17409
gen 17410
mp 622 17399 17411
intro 17412
+ 5 248
= 17414 132
spec 16275 248 2250
* 5 490
+ 17 17417
= 17418 1
spec 8608 248 8609
subst 17419 249 132 16847 17420
mp 17415 17416 17421
intro 17422
mp 16277 2250 17423
intro 17424
gen 17425
mp 252 16840 17426
intro 17427
dne 17428
intro 17429
gen 17430
gen 17431
gen 17432
gen 17433
mp 619 17413 17434
intro 17435
= 7 132
imp 17437 89
all 17438
imp 17439 89
* 6 257
s 17441
* 17442 1
* 16129 17
s 17444
= 17443 17445
imp 17446 89
all 17447
imp 17448 89
imp 17440 17449
all 17450
imp 17451 89
all 17452
imp 209 430
imp 307 17454
all 17455
* 6 574
s 17457
* 17458 1
* 14794 17
s 17460
= 17459 17461
imp 17462 89
all 17463
imp 17464 89
imp 485 17465
all 17466
imp 17467 89
all 17468
imp 17469 89
imp 17456 17470
imp 422 17471
spec 504 17 2250
spec 17472 5 17473
mp 555 17474 2250
mp 562 17475 2250
+ 16134 117
= 5 17477
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 16703 17482
imp 17483 89
imp 761 15805
imp 745 17485
all 17486
all 17487
imp 17488 89
imp 17484 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
s 16842
* 489 257
+ 17496 17
* 17495 17497
+ 257 17498
= 17499 524
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
imp 522 17504
imp 17505 89
* 16156 117
s 17507
* 16155 581
+ 17509 132
* 17508 17510
+ 581 17511
= 17512 583
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
imp 580 17517
imp 17518 89
imp 590 17519
imp 573 17520
all 17521
all 17522
imp 17523 89
imp 17506 17524
imp 17525 89
s 380
* 242 132
+ 17528 5
* 17527 17529
+ 132 17530
spec 17492 17531 2250
= 25 489
imp 17533 89
all 17534
imp 17535 89
imp 126 15021
spec 180 5 2250
spec 17537 242 17538
= 133 489
imp 17540 89
all 17541
imp 17542 89
= 118 257
imp 17544 89
all 17545
imp 17546 89
imp 3065 126
imp 17547 17548
imp 113 697
imp 5124 17550
all 17551
spec 130 5 2250
spec 17552 117 17553
spec 17549 242 17554
mp 5119 17555 2250
+ 11920 1
= 17557 489
imp 17558 89
all 17559
imp 17560 89
= 133 11920
imp 17562 89
all 17563
imp 17564 89
* 51 257
= 1808 17566
imp 17567 89
all 17568
imp 17569 89
+ 17566 1
= 17571 5
imp 17572 89
all 17573
imp 17574 89
imp 17575 3065
imp 17570 17576
spec 3074 11857 3075
spec 17577 242 17578
= 117 11857
spec 3079 11857 3080
= 1 11920
spec 56 117 2250
refl 11857
law 17584
subst 17582 11857 117 17583 17585
mp 17580 17581 17586
mp 17565 17579 17587
= 133 132
imp 17589 89
all 17590
imp 17591 89
= 294 361
imp 17593 89
all 17594
imp 17595 89
= 294 623
imp 17597 89
all 17598
imp 17599 89
= 17571 630
imp 17601 89
all 17602
imp 17603 89
imp 3065 17604
imp 17600 17605
= 294 625
imp 17607 89
all 17608
imp 17609 89
+ 11846 1
= 17611 1020
imp 17612 89
all 17613
imp 17614 89
imp 113 17615
imp 17610 17616
all 17617
= 17611 153
imp 17619 89
all 17620
imp 17621 89
imp 113 17622
imp 555 17623
all 17624
all 17625
spec 162 51 2250
spec 17626 173 17627
spec 17618 117 17628
spec 17606 117 17629
spec 298 17 2250
mp 17596 17630 17631
spec 97 117 2250
mp 17592 17632 17633
mp 17561 17588 17634
mp 17543 17556 17635
mp 17536 17539 17636
mp 522 2250 17637
* 1 17529
+ 17639 132
* 17640 243
+ 17641 5
= 17531 17642
spec 17501 17640 2250
s 532
* 17645 17497
+ 257 17646
* 1 17497
+ 17648 257
* 17649 490
+ 17650 17
= 17647 17651
s 16704
* 16128 574
+ 17654 5
* 17653 17655
+ 574 17656
* 1 17655
+ 17658 574
* 17659 16129
+ 17660 5
= 17657 17661
all 17662
s 16727
* 16155 17
+ 17665 5
* 17664 17666
+ 17 17667
* 1 17666
+ 17669 17
* 17670 16156
+ 17671 5
= 17668 17672
all 17673
all 17674
spec 517 242 2250
spec 17675 132 17676
spec 17663 5 17677
spec 17652 1 17678
mp 17643 17644 17679
intro 17680
mp 17503 17638 17681
intro 17682
mp 17506 2250 17683
= 16782 17511
imp 17685 89
all 17686
imp 17687 89
* 15354 1
= 17689 5
imp 17690 89
all 17691
imp 17692 89
+ 752 5
= 17694 15391
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 15390 17699
imp 17700 89
imp 17693 17701
imp 15398 17702
+ 17654 117
* 17445 17704
= 174 15400
imp 17706 89
all 17707
imp 17708 89
+ 15405 17
= 785 17710
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17709 17715
imp 17716 89
* 15400 1
= 17718 5
imp 17719 89
all 17720
imp 17721 89
+ 785 5
= 17723 17710
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
imp 17709 17728
imp 17729 89
imp 17722 17730
imp 17717 17731
all 17732
= 174 15910
imp 17734 89
all 17735
imp 17736 89
+ 15915 17
= 1750 17738
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
imp 17737 17743
imp 17744 89
* 15910 1
= 17746 5
imp 17747 89
all 17748
imp 17749 89
+ 1750 5
= 17751 17738
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 17737 17756
imp 17757 89
imp 17750 17758
imp 17745 17759
all 17760
all 17761
= 1701 524
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
imp 522 17767
imp 17768 89
+ 1701 5
= 17770 524
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
imp 522 17775
imp 17776 89
imp 536 17777
imp 17769 17778
all 17779
all 17780
all 17781
spec 550 574 2250
spec 17782 257 17783
spec 17762 5 17784
spec 17733 1 17785
spec 17703 17705 17786
mp 590 17787 2250
= 16782 17508
imp 17789 89
all 17790
imp 17791 89
* 851 581
s 17793
* 17794 132
s 17795
= 17689 17796
imp 17797 89
all 17798
imp 17799 89
* 17796 5
= 17689 17801
imp 17802 89
all 17803
imp 17804 89
imp 17800 17805
= 17718 17
imp 17807 89
all 17808
imp 17809 89
= 17718 69
imp 17811 89
all 17812
imp 17813 89
imp 17810 17814
all 17815
spec 327 17442 2250
spec 17816 17445 17817
spec 17806 17704 17818
= 7 574
imp 17820 89
all 17821
imp 17822 89
* 6 581
s 17824
* 17825 1
= 17826 17796
imp 17827 89
all 17828
imp 17829 89
imp 17823 17830
spec 17831 5 2250
mp 573 17832 2250
mp 17792 17819 17833
mp 17688 17788 17834
intro 17835
intro 17836
gen 17837
gen 17838
mp 17523 17684 17839
intro 17840
mp 17526 17532 17841
intro 17842
mp 17494 2250 17843
intro 17844
gen 17845
mp 17453 17476 17846
intro 17847
dne 17848
intro 17849
intro 17850
intro 17851
gen 17852
gen 17853
gen 17854
gen 17855
mp 614 17436 17856
intro 17857
mp 522 2250 2250
intro 17859
intro 17860
mp 530 2250 17861
intro 17862
dne 17863
mp 522 2250 17864
mp 528 2250 2250
intro 17866
intro 17867
mp 530 2250 17868
intro 17869
dne 17870
+ 574 17
= 17872 17477
imp 17873 89
all 17874
imp 17875 89
= 16704 17
imp 17877 89
all 17878
+ 581 117
+ 16161 132
= 17880 17881
imp 17882 89
all 17883
imp 17884 89
* 8 16129
+ 17886 117
= 17872 17887
spec 17883 8 2250
* 18 16156
+ 17890 132
= 7499 17891
* 5 16129
+ 17893 117
= 1 581
refl 574
law 17896
subst 17895 574 17894 2250 17897
* 17 16156
+ 17899 132
+ 17900 1
= 17901 17891
* 16156 5
= 1 17903
refl 16704
law 17905
subst 17904 16704 17 2250 17906
subst 2178 17 16704 17907 8923
+ 17900 17903
= 17909 1
* 1 9388
* 5 9388
+ 258 117
+ 17912 17913
+ 5 17914
+ 7332 17915
+ 17911 17916
+ 1 17917
= 1 17891
= 17891 1
+ 17912 258
+ 5 17921
+ 7332 17922
+ 17911 17923
+ 1 17924
+ 17925 117
* 257 574
* 5 17927
* 17 17927
+ 17929 9567
+ 17 17930
+ 926 17931
+ 17928 17932
+ 5 17933
+ 17934 132
= 17935 1
+ 17924 117
+ 1 17937
+ 17933 132
+ 5 17939
= 17940 8
= 17939 1
+ 17923 117
+ 17911 17943
+ 17932 132
+ 17928 17945
+ 17928 1
= 17946 17947
= 17945 1
+ 17922 117
+ 7332 17950
+ 17931 132
+ 926 17952
= 17953 9528
= 17952 1
+ 17921 117
+ 5 17956
+ 17930 132
+ 17 17958
= 17959 25
+ 17930 1
+ 17929 9606
= 17961 17962
* 574 581
* 117 17964
+ 17965 5
+ 17966 1
+ 17965 8
= 17967 17968
all 17969
spec 23 17912 2250
spec 17970 258 17971
spec 17963 117 17972
refl 17957
law 17974
subst 17960 17956 17914 17973 17975
+ 17931 1
+ 17 17961
= 17977 17978
+ 117 8
= 164 17980
all 17981
spec 23 5 2250
spec 17982 17921 17983
spec 17979 117 17984
subst 17955 17957 17915 17976 17985
refl 17951
law 17987
subst 17954 17950 17915 17986 17988
+ 17932 1
+ 926 17977
= 17990 17991
+ 9756 1
+ 9755 8
= 17993 17994
all 17995
spec 23 7332 2250
spec 17996 17922 17997
spec 17992 117 17998
subst 17949 17951 17916 17989 17999
refl 17944
law 18001
subst 17948 17943 17916 18000 18002
+ 17933 1
+ 17928 17990
= 18004 18005
* 17 17964
+ 18007 5
+ 18008 1
+ 18007 8
= 18009 18010
all 18011
spec 23 17911 2250
spec 18012 17923 18013
spec 18006 117 18014
subst 17942 17944 17917 18003 18015
refl 17938
law 18017
subst 17941 17937 17917 18016 18018
+ 17934 1
+ 5 18004
= 18020 18021
spec 23 1 2250
spec 22 17924 18023
spec 18022 117 18024
subst 17936 17938 17918 18019 18025
= 17891 9543
= 17890 1
+ 9388 257
+ 51 18029
* 13 18030
+ 17927 574
+ 51 18032
* 10987 18033
= 18034 1
+ 17911 7332
+ 1 18036
+ 18037 17922
+ 17928 926
+ 5 18039
+ 18040 17931
= 18041 1
+ 18036 17922
+ 1 18043
+ 18039 17931
+ 5 18045
= 18046 8
+ 18039 1
+ 17928 9528
= 18048 18049
spec 18012 7332 18013
spec 18050 17922 18051
refl 18044
law 18053
subst 18047 18043 17924 18052 18054
+ 18040 1
+ 5 18048
= 18056 18057
spec 22 18036 18023
spec 18058 17922 18059
subst 18042 18044 17925 18055 18060
* 1 18030
* 5 18030
+ 18062 18063
* 5 18033
* 17 18033
+ 18065 18066
= 18067 1
+ 18037 18063
+ 18040 18066
= 18070 18056
= 18066 1
* 5 18029
+ 1306 18073
* 17 51
* 17 18032
+ 18075 18076
= 18077 1
+ 5 18073
+ 17 18076
= 18080 25
+ 17927 1
* 17 18082
+ 17929 70
= 18083 18084
* 117 8
+ 153 316
= 18086 18087
all 18088
spec 74 5 2250
spec 18089 9388 18090
spec 18085 257 18091
refl 18079
law 18093
subst 18081 18073 17921 18092 18094
+ 1 18076
= 18077 18096
refl 18074
law 18098
subst 18097 1306 5 12684 18099
subst 18078 18079 17922 18095 18100
* 17 294
+ 18075 70
= 18102 18103
spec 18089 51 18090
spec 18104 18029 18105
subst 18072 18074 17922 18101 18106
refl 18069
law 18108
subst 18071 18063 17922 18107 18109
+ 1 18066
= 18067 18111
= 18065 1
* 1 18029
+ 52 18114
* 5 18032
+ 1306 18116
= 18117 1
+ 1 18114
+ 5 18116
= 18120 8
* 5 18082
+ 17928 59
= 18122 18123
spec 74 1 2250
spec 73 9388 18125
spec 18124 257 18126
refl 18119
law 18128
subst 18121 18114 18036 18127 18129
+ 1 18116
= 18117 18131
refl 18115
law 18133
subst 18132 52 1 8612 18134
subst 18118 18119 18037 18130 18135
* 5 294
+ 1306 59
= 18137 18138
spec 73 51 18125
spec 18139 18029 18140
subst 18113 18115 18037 18136 18141
refl 18064
law 18143
subst 18112 18062 18037 18142 18144
subst 18068 18069 18038 18110 18145
* 10987 1
+ 59 70
= 18147 18148
spec 80 1 2250
spec 79 5 18150
spec 18149 18030 18151
subst 18035 18064 18038 18146 18152
subst 18035 18038 17925 18061 18153
* 13 16129
* 10987 16156
= 18156 18147
= 16156 1
+ 18029 51
+ 18032 51
= 18160 1
+ 9388 5191
+ 17927 294
+ 51 18082
= 18163 18164
+ 17964 8
+ 17964 1
+ 5 18167
= 18166 18168
all 18169
spec 34 9388 2250
spec 18170 51 18171
spec 18165 257 18172
+ 9388 12915
+ 574 51
+ 17927 18175
= 18176 18082
spec 10063 51 10064
refl 18174
law 18179
subst 18177 12915 5191 18178 18180
+ 18032 1
+ 17927 1679
= 18182 18183
+ 17964 5
+ 18185 1
= 18186 18166
all 18187
spec 23 9388 2250
spec 18188 257 18189
spec 18184 51 18190
subst 18161 18174 18162 18181 18191
subst 18161 18162 18030 18173 18192
s 18029
= 1 18160
+ 18029 0
s 18196
+ 18032 0
s 18198
= 18199 198
add0 18029
law 18201
refl 18197
law 18203
subst 18200 18196 18029 18202 18204
addS 18029 0
law 18206
subst 18161 18197 18194 18205 18207
refl 18159
law 18209
subst 18195 18159 18194 18208 18210
= 16156 198
= 16155 1
* 4076 257
* 5191 574
= 18215 1
+ 257 9388
spec 10063 9388 10064
+ 17566 9388
* 51 574
+ 18220 17927
+ 1 17927
= 18221 18222
spec 56 257 2250
refl 18219
law 18225
subst 18223 17566 257 18224 18226
* 5191 1
+ 55 1460
= 18228 18229
spec 14242 132 14243
spec 18230 257 18231
subst 18216 18219 18217 18227 18232
subst 18216 18217 18029 18218 18233
= 16155 8771
= 625 1
= 1 12915
= 12915 1
= 12611 198
add0 132
law 18240
refl 14252
law 18242
subst 18239 10578 132 18241 18243
addS 132 0
law 18245
subst 18238 14252 623 18244 18246
refl 12913
law 18248
subst 18237 12913 623 18247 18249
subst 18236 12913 4076 12918 18250
refl 16128
law 18252
subst 18235 623 4076 18251 18253
subst 18213 18214 18029 18234 18254
refl 16129
law 18256
subst 18212 16128 18029 18255 18257
subst 18158 18194 18159 18211 18258
subst 18158 18159 18030 18193 18259
refl 18155
law 18261
subst 18157 16129 18030 18260 18262
= 17890 16161
refl 17886
law 18265
subst 18264 8 13 8610 18266
subst 18028 18155 18031 18263 18267
subst 18028 18031 17925 18154 18268
refl 17887
law 18270
subst 18027 17886 17925 18269 18271
subst 17920 17926 17918 18026 18272
subst 17919 17887 17918 18273 18271
+ 17915 18037
+ 9567 132
+ 17929 18276
+ 17 18277
+ 18278 18040
= 18279 1
+ 7332 17914
+ 17911 18281
+ 1 18282
+ 5 18283
+ 926 18277
+ 17928 18285
+ 5 18286
+ 17 18287
= 18288 1
+ 5 18282
+ 1 18290
+ 17 18286
+ 5 18292
= 18293 8
= 18292 1
+ 5 18281
+ 17911 18296
+ 17 18285
+ 17928 18298
= 18299 17947
+ 17 9528
+ 926 25
= 18301 18302
+ 5 118
= 17980 18304
all 18305
spec 34 5 2250
spec 18306 7332 18307
spec 18303 17914 18308
refl 18297
law 18310
subst 18300 18296 17916 18309 18311
+ 17 17947
+ 17928 25
= 18313 18314
spec 18306 17911 18307
spec 18315 18281 18316
subst 18295 18297 17917 18312 18317
refl 18291
law 18319
subst 18294 18290 17917 18318 18320
spec 18306 1 18307
spec 32 18282 18322
subst 18289 18291 17918 18321 18323
+ 17914 18037
+ 5 18325
+ 18277 18040
+ 17 18327
= 18328 25
= 18327 1
+ 7332 17913
+ 17911 18331
+ 1 18332
+ 17912 18333
+ 926 18276
+ 17928 18335
+ 5 18336
+ 17929 18337
= 18338 1
+ 17912 18332
+ 1 18340
+ 17929 18336
+ 5 18342
= 18343 8
= 18342 1
+ 17912 18331
+ 17911 18346
+ 17929 18335
+ 17928 18348
= 18349 17947
+ 17929 9528
+ 17929 1
+ 926 18352
= 18351 18353
+ 17965 1
+ 5 18355
= 17968 18356
all 18357
spec 34 17912 2250
spec 18358 7332 18359
spec 18354 17913 18360
refl 18347
law 18362
subst 18350 18346 18281 18361 18363
+ 17929 17947
+ 17928 18352
= 18365 18366
spec 18358 17911 18359
spec 18367 18331 18368
subst 18345 18347 18282 18364 18369
refl 18341
law 18371
subst 18344 18340 18282 18370 18372
+ 17929 8
+ 5 18352
= 18374 18375
spec 18358 1 18359
spec 18376 18332 18377
subst 18339 18341 18283 18373 18378
+ 17913 18037
+ 17912 18380
+ 18276 18040
+ 17929 18382
= 18383 18352
= 18382 1
+ 17911 9488
+ 1 18386
+ 258 18387
+ 17928 9490
+ 5 18389
+ 9567 18390
= 18391 1
+ 258 18386
+ 1 18393
+ 9567 18389
+ 5 18395
= 18396 8
= 18395 1
+ 258 9488
+ 17911 18399
+ 9567 9490
+ 17928 18401
= 18402 17947
+ 9567 9528
+ 926 9606
= 18404 18405
+ 9803 8
+ 9803 1
+ 5 18408
= 18407 18409
all 18410
spec 34 258 2250
spec 18411 7332 18412
spec 18406 117 18413
refl 18400
law 18415
subst 18403 18399 18331 18414 18416
+ 9567 17947
+ 17928 9606
= 18418 18419
spec 18411 17911 18412
spec 18420 9488 18421
subst 18398 18400 18332 18417 18422
refl 18394
law 18424
subst 18397 18393 18332 18423 18425
+ 9567 8
+ 5 9606
= 18427 18428
spec 18411 1 18412
spec 18429 18386 18430
subst 18392 18394 18333 18426 18431
+ 117 18037
+ 258 18433
+ 132 18040
+ 9567 18435
= 18436 9606
= 18435 1
+ 117 18036
+ 1 18439
+ 132 18039
+ 5 18441
= 18442 8
= 18441 1
+ 17911 9542
+ 17928 10724
= 18446 17947
refl 18445
law 18448
subst 18447 9542 9488 9546 18449
+ 132 17947
+ 17928 133
= 18451 18452
+ 257 8
+ 5 1808
= 18454 18455
all 18456
spec 34 117 2250
spec 18457 17911 18458
spec 18453 7332 18459
subst 18444 18445 18386 18450 18460
refl 18440
law 18462
subst 18443 18439 18386 18461 18463
spec 18457 1 18458
spec 10718 18036 18465
subst 18438 18440 18387 18464 18466
refl 18434
law 18468
subst 18437 18433 18387 18467 18469
+ 18276 1
+ 9567 133
= 18471 18472
+ 9804 1
= 18474 18407
all 18475
spec 23 258 2250
spec 18476 117 18477
spec 18473 18037 18478
subst 18385 18434 18388 18470 18479
subst 18385 18388 18333 18432 18480
refl 18381
law 18482
subst 18384 18380 18333 18481 18483
+ 18277 1
+ 17929 18471
= 18485 18486
spec 17970 17913 17971
spec 18487 18037 18488
subst 18330 18381 18334 18484 18489
subst 18330 18334 18283 18379 18490
refl 18326
law 18492
subst 18329 18325 18283 18491 18493
+ 18278 1
+ 17 18485
= 18495 18496
spec 17982 17914 17983
spec 18497 18037 18498
subst 18280 18326 18284 18494 18499
subst 18280 18284 17918 18324 18500
+ 17915 16704
+ 18278 17903
= 18503 18495
= 17903 1
* 18030 1
* 18033 5
= 18507 1
* 18029 1
+ 55 18509
* 18032 5
+ 223 18511
= 18512 1
+ 1 18509
+ 5 18511
= 18515 8
= 18511 1
* 9388 1
+ 18518 1460
* 17927 5
+ 18520 1609
= 18521 1
+ 17911 1460
+ 17928 1609
= 18524 17947
refl 18523
law 18526
subst 18525 1460 7332 9456 18527
= 18521 11297
= 18520 1
* 132 7332
* 257 926
= 18532 1
* 7295 257
* 258 1
* 5 1460
= 18535 18536
spec 85 132 9450
spec 18537 257 18538
* 1485 257
* 1457 574
= 18541 8771
spec 7471 1 7472
refl 18540
law 18544
subst 18542 1485 7295 18543 18545
= 1 18541
all 9463
spec 86 132 2250
spec 18548 1 18549
spec 12835 257 18550
subst 18547 18540 18531 18551 18545
subst 18533 18540 18534 18546 18552
subst 18533 18534 17911 18539 18553
* 132 1460
* 257 1609
= 18556 1460
refl 18555
law 18558
subst 18557 1460 7332 9456 18559
* 17927 1
* 257 1611
= 18561 18562
spec 18548 257 18549
spec 18563 1 18564
subst 18530 18555 18531 18560 18565
subst 18530 18531 17911 18554 18566
refl 18519
law 18568
subst 18529 18518 17911 18567 18569
subst 18522 18523 18036 18528 18570
* 18032 1
+ 18561 1611
= 18572 18573
* 18185 1
* 17964 1
+ 18576 59
= 18575 18577
all 18578
spec 80 9388 2250
spec 18579 257 18580
spec 18574 1 18581
subst 18517 18519 18036 18571 18582
refl 18514
law 18584
subst 18516 18509 18036 18583 18585
+ 1 18511
= 18512 18587
refl 18510
law 18589
subst 18588 55 1 11560 18590
subst 18513 18514 18037 18586 18591
* 18033 1
+ 55 18572
= 18593 18594
spec 14242 18029 14243
spec 18595 1 18596
subst 18508 18510 18037 18592 18597
= 17903 64
subst 18599 16129 18030 18260 17906
subst 18505 18506 18037 18598 18600
refl 18502
law 18602
subst 18504 16704 18037 18601 18603
+ 1 17903
= 17909 18605
= 17900 1
= 17900 9543
= 17899 1
= 17899 70
refl 17893
law 18611
subst 18610 16129 18030 18260 18612
subst 18609 18063 17922 18107 18613
refl 17894
law 18615
subst 18608 17893 17922 18614 18616
subst 18607 17950 17915 17986 18617
+ 17894 16704
refl 18619
law 18620
subst 18606 17894 17915 18618 18621
subst 17910 18502 18275 18604 18622
subst 17910 18275 17918 18501 18623
subst 17910 17918 17887 18274 18624
subst 17902 16704 17 17908 18625
subst 17892 17894 574 17898 18626
mp 17888 17889 18627
intro 18628
mp 17885 2250 18629
intro 18630
gen 18631
mp 17879 2250 18632
intro 18633
dne 18634
mp 17876 2250 18635
intro 18636
gen 18637
mp 527 17871 18638
intro 18639
dne 18640
mp 541 17865 18641
intro 18642
intro 18643
intro 18644
gen 18645
gen 18646
gen 18647
gen 18648
gen 18649
mp 551 17858 18650
intro 18651
+ 7542 17
* 728 18653
+ 117 18654
= 18655 1
* 1 9434
* 1 1595
* 117 117
* 17 18659
* 1 18660
+ 17 1595
+ 5 18662
+ 18661 18663
+ 18658 18664
+ 18657 18665
+ 64 18666
* 5 18653
+ 18668 117
* 18669 623
+ 18670 17
= 1 18671
= 18671 1
+ 18661 18662
+ 18658 18674
+ 18657 18675
+ 64 18676
+ 18677 5
* 5 1593
* 5 9377
* 132 132
* 117 18681
* 5 18682
+ 117 9377
+ 18683 18684
+ 18680 18685
+ 18679 18686
+ 9578 18687
+ 18688 17
= 18689 1
+ 18676 5
+ 64 18691
+ 18687 17
+ 9578 18693
+ 9578 1
= 18694 18695
= 18693 1
+ 18675 5
+ 18657 18698
+ 18686 17
+ 18679 18700
+ 18679 1
= 18701 18702
= 18700 1
+ 18674 5
+ 18658 18705
+ 18685 17
+ 18680 18707
+ 18680 1
= 18708 18709
= 18707 1
+ 18662 5
+ 18661 18712
+ 18684 17
+ 18683 18714
+ 18683 1
= 18715 18716
= 18714 1
+ 5 1595
+ 17 18719
+ 117 25
+ 17 118
= 18721 18722
spec 10719 5 10720
spec 18723 1595 18724
+ 1595 5
+ 17 18726
+ 9377 17
+ 117 18728
= 18729 118
spec 9427 5 9428
refl 18727
law 18732
subst 18730 18726 18719 18731 18733
+ 18684 1
+ 117 9425
= 18735 18736
spec 10736 1595 10737
spec 18737 5 18738
subst 18718 18727 18720 18734 18739
subst 18718 18720 18663 18725 18740
refl 18713
law 18742
subst 18717 18712 18663 18741 18743
+ 18685 1
+ 18683 18735
= 18745 18746
* 257 257
* 132 18748
* 17 18749
+ 18750 5
+ 18751 1
+ 18750 8
= 18752 18753
all 18754
spec 23 18661 2250
spec 18755 18662 18756
spec 18747 5 18757
subst 18711 18713 18664 18744 18758
refl 18706
law 18760
subst 18710 18705 18664 18759 18761
+ 18686 1
+ 18680 18745
= 18763 18764
* 17 9388
+ 18766 5
+ 18767 1
+ 18766 8
= 18768 18769
all 18770
spec 23 18658 2250
spec 18771 18674 18772
spec 18765 5 18773
subst 18704 18706 18665 18762 18774
refl 18699
law 18776
subst 18703 18698 18665 18775 18777
+ 18687 1
+ 18679 18763
= 18779 18780
* 17 859
+ 18782 5
+ 18783 1
+ 18782 8
= 18784 18785
all 18786
spec 23 18657 2250
spec 18787 18675 18788
spec 18781 5 18789
subst 18697 18699 18666 18778 18790
refl 18692
law 18792
subst 18696 18691 18666 18791 18793
+ 18688 1
+ 9578 18779
= 18795 18796
+ 18726 1
+ 1595 8
= 18798 18799
all 18800
spec 23 64 2250
spec 18801 18676 18802
spec 18797 5 18803
subst 18690 18692 18667 18794 18804
= 18671 42
= 18670 1
+ 18658 17
+ 64 18808
* 18809 3978
+ 18680 117
+ 9578 18811
* 18812 4076
= 18813 1
+ 64 18657
+ 18815 18675
+ 9578 18679
+ 18817 1
+ 9578 18702
= 18818 18819
spec 18801 18657 18802
spec 18820 18675 18821
* 64 3978
* 18808 3978
+ 18823 18824
* 9578 4076
* 18811 4076
+ 18826 18827
= 18828 1
+ 18815 18824
+ 18817 18827
= 18831 18818
= 18827 1
+ 18658 18661
+ 18834 18662
+ 18680 18683
+ 18836 1
+ 18680 18716
= 18837 18838
spec 18771 18661 18772
spec 18839 18662 18840
* 18658 3978
* 17 3978
+ 18842 18843
* 18680 4076
* 117 4076
+ 18845 18846
= 18847 1
+ 18834 18843
+ 18836 18846
= 18850 18837
= 18846 1
+ 18075 1595
+ 11673 9377
= 18854 9426
spec 53 17 2250
refl 18853
law 18857
subst 18855 18075 17 18856 18858
* 117 294
+ 11673 316
= 18860 18861
spec 9535 51 9536
spec 18862 117 18863
subst 18852 18853 18662 18859 18864
refl 18849
law 18866
subst 18851 18843 18662 18865 18867
+ 1 18846
= 18847 18869
= 18845 1
* 18658 51
* 18658 117
+ 18872 18873
* 18680 51
* 18680 132
+ 18875 18876
= 18877 1
+ 18658 18873
+ 18680 18876
= 18880 18709
= 18876 1
* 1595 117
* 1 18883
* 9377 132
* 5 18885
= 18886 59
* 9377 1
* 117 1485
= 18888 18889
spec 9518 117 9519
spec 18890 117 18891
refl 18884
law 18893
subst 18887 18883 18660 18892 18894
* 18680 1
* 5 18888
= 18896 18897
spec 85 1595 9450
spec 18898 117 18899
subst 18882 18884 18661 18895 18900
refl 18879
law 18902
subst 18881 18873 18661 18901 18903
+ 1 18876
= 18877 18905
spec 53 18658 2250
refl 18874
law 18908
subst 18906 18872 18658 18907 18909
subst 18878 18879 18834 18904 18910
* 18680 294
+ 18875 18896
= 18912 18913
* 18766 8
* 18766 5
* 18766 1
+ 18916 18917
= 18915 18918
all 18919
spec 74 18658 2250
spec 18920 51 18921
spec 18914 117 18922
subst 18871 18874 18834 18911 18923
refl 18844
law 18925
subst 18870 18842 18834 18924 18926
subst 18848 18849 18835 18868 18927
* 18811 1
+ 18896 316
= 18929 18930
* 18767 1
+ 18917 59
= 18932 18933
all 18934
spec 80 18658 2250
spec 18935 17 18936
spec 18931 3978 18937
subst 18833 18844 18835 18928 18938
subst 18833 18835 18675 18841 18939
refl 18830
law 18941
subst 18832 18824 18675 18940 18942
+ 1 18827
= 18828 18944
= 18826 1
* 64 51
* 64 117
+ 18947 18948
* 9578 51
* 9578 132
+ 18950 18951
= 18952 1
+ 64 18948
+ 9578 18951
= 18955 18695
* 9578 1
* 5 70
= 18957 18958
spec 85 5 9450
spec 18959 117 18960
refl 18954
law 18962
subst 18956 18948 18657 18961 18963
+ 1 18951
= 18952 18965
spec 53 64 2250
refl 18949
law 18968
subst 18966 18947 64 18967 18969
subst 18953 18954 18815 18964 18970
* 9578 294
+ 18950 18957
= 18972 18973
* 1595 8
* 1595 5
+ 18976 9580
= 18975 18977
all 18978
spec 74 64 2250
spec 18979 51 18980
spec 18974 117 18981
subst 18946 18949 18815 18971 18982
refl 18825
law 18984
subst 18945 18823 18815 18983 18985
subst 18829 18830 18816 18943 18986
* 18812 1
+ 18957 18929
= 18988 18989
* 18726 1
+ 9580 59
= 18991 18992
all 18993
spec 80 64 2250
spec 18994 18808 18995
spec 18990 3978 18996
subst 18814 18825 18816 18987 18997
subst 18814 18816 18677 18822 18998
* 18809 361
* 18812 623
= 19001 18988
refl 19000
law 19003
subst 19002 361 3978 14265 19004
* 1 623
= 18670 19006
= 18669 1
+ 64 18658
+ 19009 17
+ 9578 18680
+ 19011 1
+ 9578 18709
= 19012 19013
spec 18801 18658 18802
spec 19014 17 19015
= 18669 7499
= 18668 1
* 1 18719
* 5 25
+ 9578 59
= 19020 19021
spec 73 5 18125
spec 19022 1595 19023
= 18668 59
= 18653 1
= 18653 42
refl 507
law 19028
subst 19027 411 1595 9721 19029
subst 19026 18726 18719 18731 19030
refl 510
law 19032
subst 19025 507 18719 19031 19033
subst 19018 19019 19009 19024 19034
refl 511
law 19036
subst 19017 510 19009 19035 19037
subst 19008 19010 18809 19016 19038
refl 512
law 19040
subst 19007 511 18809 19039 19041
subst 18807 19000 18810 19005 19042
subst 18807 18810 18677 18999 19043
refl 513
law 19045
subst 18806 512 18677 19044 19046
subst 18673 18678 18667 18805 19047
subst 18672 513 18667 19048 19046
+ 18661 18719
+ 18658 19050
+ 18657 19051
+ 64 19052
+ 17 19053
+ 17 9377
+ 18683 19055
+ 18680 19056
+ 18679 19057
+ 9578 19058
+ 117 19059
= 19060 1
+ 17 19052
+ 64 19062
+ 117 19058
+ 9578 19064
= 19065 18695
= 19064 1
+ 17 19051
+ 18657 19068
+ 117 19057
+ 18679 19070
= 19071 18702
= 19070 1
+ 17 19050
+ 18658 19074
+ 117 19056
+ 18680 19076
= 19077 18709
= 19076 1
+ 18661 18720
+ 117 19055
+ 18683 19081
= 19082 18716
refl 19080
law 19084
subst 19083 18720 18663 18725 19085
+ 117 18716
+ 18683 118
= 19087 19088
spec 10719 18661 10720
spec 19089 18719 19090
subst 19079 19080 18664 19086 19091
refl 19075
law 19093
subst 19078 19074 18664 19092 19094
+ 117 18709
+ 18680 118
= 19096 19097
spec 10719 18658 10720
spec 19098 19050 19099
subst 19073 19075 18665 19095 19100
refl 19069
law 19102
subst 19072 19068 18665 19101 19103
+ 117 18702
+ 18679 118
= 19105 19106
spec 10719 18657 10720
spec 19107 19051 19108
subst 19067 19069 18666 19104 19109
refl 19063
law 19111
subst 19066 19062 18666 19110 19112
+ 117 18695
+ 9578 118
= 19114 19115
spec 10719 64 10720
spec 19116 19052 19117
subst 19061 19063 18667 19113 19118
= 18655 118
= 18654 1
+ 1 1047
+ 51 19122
* 19123 18719
+ 5 11843
+ 51 19125
* 19126 19055
= 19127 1
+ 18657 18834
+ 64 19129
+ 18719 19130
+ 18679 18836
+ 9578 19132
+ 19055 19133
= 19134 1
+ 18661 1595
+ 18658 19136
+ 18657 19137
+ 64 19138
+ 5 19139
+ 18683 9377
+ 18680 19141
+ 18679 19142
+ 9578 19143
+ 17 19144
= 19145 1
+ 5 19138
+ 64 19147
+ 17 19143
+ 9578 19149
= 19150 18695
= 19149 1
+ 5 19137
+ 18657 19153
+ 17 19142
+ 18679 19155
= 19156 18702
= 19155 1
+ 5 19136
+ 18658 19159
+ 17 19141
+ 18680 19161
= 19162 18709
+ 17 18716
+ 18683 25
= 19164 19165
spec 18306 18661 18307
spec 19166 1595 19167
refl 19160
law 19169
subst 19163 19159 19050 19168 19170
+ 17 18709
+ 18680 25
= 19172 19173
spec 18306 18658 18307
spec 19174 19136 19175
subst 19158 19160 19051 19171 19176
refl 19154
law 19178
subst 19157 19153 19051 19177 19179
+ 17 18702
+ 18679 25
= 19181 19182
spec 18306 18657 18307
spec 19183 19137 19184
subst 19152 19154 19052 19180 19185
refl 19148
law 19187
subst 19151 19147 19052 19186 19188
+ 17 18695
+ 9578 25
= 19190 19191
spec 18306 64 18307
spec 19192 19138 19193
subst 19146 19148 19053 19189 19194
+ 1595 19130
+ 5 19196
+ 9377 19133
+ 17 19198
= 19199 25
= 19198 1
+ 1595 19129
+ 64 19202
+ 9377 19132
+ 9578 19204
= 19205 18695
= 19204 1
+ 1595 18834
+ 18657 19208
+ 9377 18836
+ 18679 19210
= 19211 18702
= 19210 1
+ 1595 18661
+ 18658 19214
+ 9377 18683
+ 18680 19216
= 19217 18709
spec 9427 18661 9428
refl 19215
law 19220
subst 19218 19214 19136 19219 19221
+ 9377 18709
+ 18680 9425
= 19223 19224
+ 9388 8
+ 9388 1
+ 5 19227
= 19226 19228
all 19229
spec 34 1595 2250
spec 19230 18658 19231
spec 19225 18661 19232
subst 19213 19215 19137 19222 19233
refl 19209
law 19235
subst 19212 19208 19137 19234 19236
+ 9377 18702
+ 18679 9425
= 19238 19239
spec 19230 18657 19231
spec 19240 18834 19241
subst 19207 19209 19138 19237 19242
refl 19203
law 19244
subst 19206 19202 19138 19243 19245
+ 9377 18695
+ 9578 9425
= 19247 19248
spec 19230 64 19231
spec 19249 19129 19250
subst 19201 19203 19139 19246 19251
refl 19197
law 19253
subst 19200 19196 19139 19252 19254
+ 19055 1
+ 17 9425
= 19256 19257
spec 17982 1595 17983
spec 19258 19130 19259
subst 19135 19197 19140 19255 19260
subst 19135 19140 19053 19195 19261
* 51 18719
* 19122 18719
+ 19263 19264
* 51 19055
* 19125 19055
+ 19266 19267
= 19268 1
+ 18719 19264
+ 19055 19267
= 19271 19256
= 19267 1
+ 18657 18661
+ 19009 19274
+ 18679 18683
+ 19011 19276
= 19277 1
+ 18658 19274
+ 64 19279
+ 18680 19276
+ 9578 19281
= 19282 18695
+ 18680 18702
+ 18679 18709
= 19284 19285
+ 18766 1
+ 5 19287
= 18769 19288
all 19289
spec 34 18658 2250
spec 19290 18657 19291
spec 19286 18661 19292
refl 19280
law 19294
subst 19283 19279 19129 19293 19295
spec 19014 19274 19015
subst 19278 19280 19130 19296 19297
* 1047 18719
+ 19019 19299
* 5 19055
* 11843 19055
+ 19301 19302
= 19303 1
+ 19009 19299
+ 19011 19302
= 19306 19012
= 19302 1
* 1047 5
* 1047 1595
+ 19309 19310
* 11843 17
* 11843 9377
+ 19312 19313
= 19314 1
+ 18657 19310
+ 18679 19313
= 19317 18702
= 19313 1
* 117 1595
* 1 19320
* 132 9377
* 5 19322
= 19323 59
= 19322 1
* 411 117
* 7542 132
= 19327 7295
refl 19326
law 19329
subst 19328 411 1595 9721 19330
= 1 19327
* 7542 1
* 132 316
= 19333 19334
spec 12836 17 12837
spec 19335 117 19336
subst 19332 19326 19320 19337 19330
subst 19325 19326 18883 19331 19338
subst 19325 18883 18660 18892 19339
refl 19321
law 19341
subst 19324 19320 18660 19340 19342
spec 12825 1595 12826
subst 19319 19321 18661 19343 19344
refl 19316
law 19346
subst 19318 19310 18661 19345 19347
+ 1 19313
= 19314 19349
= 19312 1
* 1 153
* 5 151
= 19353 59
refl 19352
law 19355
subst 19354 153 9434 14082 19356
spec 12825 5 12826
subst 19351 19352 18657 19357 19358
refl 19311
law 19360
subst 19350 19309 18657 19359 19361
subst 19315 19316 19274 19348 19362
* 11843 25
+ 19312 12823
= 19364 19365
* 9337 8
* 9337 5
* 9337 1
+ 19368 19369
= 19367 19370
all 19371
spec 74 1047 2250
spec 19372 5 19373
spec 19366 1595 19374
subst 19308 19311 19274 19363 19375
refl 19305
law 19377
subst 19307 19299 19274 19376 19378
+ 1 19302
= 19303 19380
refl 19300
law 19382
subst 19381 19019 19009 19024 19383
subst 19304 19305 19275 19379 19384
* 19125 1
+ 59 12823
= 19386 19387
spec 79 1047 18150
spec 19388 18719 19389
subst 19273 19300 19275 19385 19390
subst 19273 19275 19130 19298 19391
refl 19270
law 19393
subst 19272 19264 19130 19392 19394
+ 1 19267
= 19268 19396
= 19266 1
* 51 1595
+ 223 19399
* 51 9377
+ 11846 19401
= 19402 1
+ 5 19399
+ 17 19401
= 19405 25
spec 56 1595 2250
refl 19404
law 19408
subst 19406 19399 1595 19407 19409
+ 1 19401
= 19402 19411
refl 19400
law 19413
subst 19412 223 5 11895 19414
subst 19403 19404 18719 19410 19415
* 51 25
+ 11846 55
= 19417 19418
* 51 8
+ 223 55
= 19420 19421
all 19422
spec 74 51 2250
spec 19423 5 19424
spec 19419 1595 19425
subst 19398 19400 18719 19416 19426
refl 19265
law 19428
subst 19397 19263 18719 19427 19429
subst 19269 19270 19131 19395 19430
* 19126 1
+ 55 19386
= 19432 19433
spec 14242 19122 14243
spec 19434 18719 19435
subst 19128 19265 19131 19431 19436
subst 19128 19131 19053 19262 19437
* 19123 507
* 19126 18653
= 19440 19432
refl 19439
law 19442
subst 19441 507 18719 19031 19443
* 1 18653
= 18654 19445
= 728 1
+ 19122 51
+ 19125 51
= 19449 1
+ 51 1047
+ 1 19451
+ 5 294
+ 51 8
= 19453 19454
spec 34 1 2250
spec 33 51 19456
spec 19455 1047 19457
+ 1047 51
+ 1 19459
+ 11843 51
+ 5 19461
= 19462 8
+ 11843 1
+ 1 11843
= 19464 19465
spec 15 1047 2250
spec 19466 51 19467
refl 19460
law 19469
subst 19463 19459 19451 19468 19470
+ 19125 1
+ 5 19464
= 19472 19473
spec 22 1047 18023
spec 19474 51 19475
subst 19450 19460 19452 19471 19476
subst 19450 19452 19123 19458 19477
s 19122
= 1 19449
+ 19122 0
s 19481
+ 19125 0
s 19483
= 19484 198
add0 19122
law 19486
refl 19482
law 19488
subst 19485 19481 19122 19487 19489
addS 19122 0
law 19491
subst 19450 19482 19479 19490 19492
refl 19448
law 19494
subst 19480 19448 19479 19493 19495
= 728 198
= 630 1
* 3978 1
* 4076 5
= 19500 1
+ 55 316
+ 223 1483
= 19503 1
+ 1 316
+ 5 1483
= 19506 8
refl 19505
law 19508
subst 19507 316 1047 10959 19509
+ 1 1483
= 19503 19511
refl 19502
law 19513
subst 19512 55 1 11560 19514
subst 19504 19505 19122 19510 19515
spec 14238 1 14244
subst 19501 19502 19122 19516 19517
= 630 64
refl 366
law 19520
subst 19519 361 3978 14265 19521
subst 19498 19499 19122 19518 19522
refl 506
law 19524
subst 19497 366 19122 19523 19525
subst 19447 19479 19448 19496 19526
subst 19447 19448 19123 19478 19527
refl 508
law 19529
subst 19446 506 19123 19528 19530
subst 19121 19439 19124 19444 19531
subst 19121 19124 19053 19438 19532
refl 509
law 19534
subst 19120 508 19053 19533 19535
subst 18656 19054 18667 19119 19536
subst 18656 18667 513 19049 19537
gen 19538
gen 19539
gen 19540
gen 19541
mp 518 18652 19542
intro 19543
imp 485 17449
all 19545
imp 19546 89
all 19547
imp 19548 89
imp 209 19549
all 19550
spec 19550 1 2250
spec 97 1 2250
mp 97 19552 19553
intro 19554
imp 365 17449
all 19556
imp 19557 89
all 19558
imp 19559 89
imp 441 19560
imp 19550 19561
all 19562
= 7 0
imp 19564 89
all 19565
imp 19566 89
imp 19567 496
all 19568
imp 19569 89
all 19570
imp 19571 89
imp 102 19572
ind 19550
* 6 117
s 19575
* 19576 1
* 243 0
s 19578
= 19577 19579
imp 19580 89
all 19581
imp 19582 89
imp 19567 19583
all 19584
spec 19570 0 2250
imp 102 191
imp 241 19587
spec 7828 0 7829
spec 19588 1 19589
mp 19567 19590 2250
mp 102 19591 11379
mp 185 7815 19592
intro 19593
dne 19594
intro 19595
gen 19596
mp 19585 19586 19597
intro 19598
intro 19599
mp 19573 19574 19600
spec 16663 5 16664
mp 107 19602 16666
mp 441 19603 2250
mp 209 2250 19604
= 7 623
imp 19606 89
all 19607
imp 19608 89
* 16156 17
s 19610
= 17459 19611
imp 19612 89
all 19613
imp 19614 89
imp 19609 19615
all 19616
imp 19617 89
all 19618
imp 19619 89
* 446 5
= 19621 17653
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
= 118 117
imp 19628 89
all 19629
imp 19630 89
* 576 5
= 19632 17664
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
all 19637
imp 19638 89
imp 17440 19639
imp 17592 19640
imp 16154 19641
imp 1238 19642
imp 15743 4862
imp 307 19644
all 19645
* 747 5
s 17689
= 19647 19648
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 441 19655
imp 16277 19656
imp 19646 19657
imp 3421 19658
all 19659
= 59 752
imp 19661 89
all 19662
imp 19663 89
imp 426 19664
imp 307 19665
all 19666
* 780 5
* 15474 1
s 19669
= 19668 19670
imp 19671 89
all 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 441 19677
imp 437 19678
imp 19667 19679
imp 3454 19680
all 19681
all 19682
spec 462 117 2250
spec 19683 17 19684
spec 19660 17 19685
spec 19643 5 19686
mp 422 19687 2250
mp 433 19688 2250
spec 97 17 2250
mp 19631 19689 19690
mp 802 19691 2250
= 7 625
imp 19693 89
all 19694
imp 19695 89
* 17794 17
s 19697
= 17826 19698
imp 19699 89
all 19700
imp 19701 89
imp 19696 19702
all 19703
imp 19704 89
all 19705
imp 19706 89
= 7 851
imp 19708 89
all 19709
imp 19710 89
* 16413 1
* 16444 17
s 19713
= 19712 19714
imp 19715 89
all 19716
imp 19717 89
imp 19711 19718
all 19719
imp 19720 89
all 19721
imp 19722 89
* 132 19698
+ 19724 17
* 17794 19725
s 19726
= 17826 19727
imp 19728 89
all 19729
imp 19730 89
imp 19696 19731
all 19732
* 17 17653
+ 19734 1
spec 19721 19735 2250
* 780 1
= 19737 5
imp 19738 89
all 19739
imp 19740 89
s 17903
* 17508 19742
* 117 19742
+ 19744 5
* 16156 19745
s 19746
= 1 19727
* 17794 1
s 19749
* 132 19750
+ 19751 1
* 17794 19752
s 19753
* 17796 19750
= 19754 19755
* 16444 1
s 19757
* 5 19758
+ 19759 1
* 16444 19760
s 19761
* 16444 5
s 19763
* 19764 19758
= 19762 19765
all 19766
spec 473 16156 2250
spec 19767 117 19768
spec 19756 5 19769
refl 19747
law 19771
subst 19748 19747 19743 19770 19772
imp 2302 89
* 17796 19698
= 17826 19775
imp 19776 89
all 19777
imp 19778 89
* 16444 257
s 19780
= 19737 19781
imp 19782 89
all 19783
imp 19784 89
* 19781 5
= 19737 19786
imp 19787 89
all 19788
imp 19789 89
imp 19785 19790
= 17746 17
imp 19792 89
all 19793
imp 19794 89
= 17746 69
imp 19796 89
all 19797
imp 19798 89
imp 19795 19799
all 19800
* 198 574
s 19802
spec 327 19803 2250
spec 19801 17508 19804
spec 19791 19742 19805
= 7 257
imp 19807 89
all 19808
imp 19809 89
= 19712 19781
imp 19811 89
all 19812
imp 19813 89
imp 17823 19814
spec 19815 1 2250
spec 214 132 17401
spec 330 1 2250
spec 329 132 19818
mp 19696 19819 2250
mp 7797 19817 19820
mp 19774 19821 2250
mp 19810 19816 19822
mp 17830 19806 19823
mp 19779 2250 19824
intro 19825
* 16444 117
s 19827
* 19781 19828
= 19712 19829
imp 19830 89
all 19831
imp 19832 89
subst 1392 1 132 2250 7222
* 851 752
s 19835
* 19836 1
= 19837 5
imp 19838 89
all 19839
imp 19840 89
* 19742 17508
= 1 19775
* 17796 1
* 1 17796
= 19844 19845
spec 66 17508 2250
spec 19846 19742 19847
refl 19743
law 19849
subst 19843 19743 19842 19848 19850
* 15444 1
= 19852 19698
imp 19853 89
all 19854
imp 19855 89
= 19837 19828
imp 19857 89
all 19858
imp 19859 89
* 19828 5
= 19837 19861
imp 19862 89
all 19863
imp 19864 89
imp 19860 19865
* 1722 785
s 19867
* 19868 1
= 19869 17
imp 19870 89
all 19871
imp 19872 89
= 19869 69
imp 19874 89
all 19875
imp 19876 89
imp 19873 19877
all 19878
spec 327 15415 2250
spec 19879 19742 19880
spec 19866 17508 19881
* 15415 17
= 19883 19742
spec 19854 17 2250
mp 19884 19885 2250
intro 19886
mp 19856 19882 19887
subst 19841 19842 19743 19851 19888
subst 19833 132 1 19834 19889
mp 19779 2250 19890
intro 19891
mp 19774 19826 19892
intro 19893
dne 19894
subst 19741 19743 19747 19773 19895
intro 19896
gen 19897
mp 19733 19736 19898
intro 19899
mp 19723 2250 19900
intro 19901
gen 19902
mp 19624 2250 19903
intro 19904
dne 19905
mp 19707 2250 19906
intro 19907
gen 19908
mp 19627 19692 19909
intro 19910
dne 19911
mp 19620 2250 19912
intro 19913
gen 19914
mp 19548 19605 19915
intro 19916
dne 19917
intro 19918
intro 19919
gen 19920
mp 19563 19601 19921
mp 19551 19555 19922
intro 19923
intro 19924
gen 19925
gen 19926
mp 505 19544 19927
intro 19928
* 17 14038
+ 19930 5
* 117 19931
s 19932
= 19933 1
* 17 17
* 5 19935
* 1 19936
+ 9432 9578
+ 19937 19938
+ 51 19939
s 411
* 19941 14038
= 1 19942
= 19942 1
+ 51 9578
+ 51 9432
* 19945 19946
+ 51 1595
* 19948 14072
= 19949 1
+ 19937 9578
+ 19946 19951
* 5 18660
+ 19953 1595
+ 14072 19954
= 19955 1
+ 9432 19951
+ 51 19957
+ 9434 19954
+ 51 19959
= 19960 294
+ 19953 1
+ 9434 19962
+ 9434 1
+ 19953 19964
= 19963 19965
+ 1593 8
+ 5 14076
= 19967 19968
all 19969
spec 34 9432 2250
spec 19970 19937 19971
spec 19966 9578 19972
refl 19958
law 19974
subst 19961 19957 19939 19973 19975
+ 14072 1
+ 51 19964
= 19977 19978
+ 2371 1
= 19980 19454
all 19981
spec 23 51 2250
spec 19982 9432 19983
spec 19979 19951 19984
subst 19956 19958 19940 19976 19985
* 51 19946
* 9578 19946
+ 19987 19988
* 51 14072
* 1595 14072
+ 19990 19991
= 19992 1
+ 19946 19988
+ 14072 19991
= 19995 19977
= 19991 1
+ 9578 19937
+ 1595 1
+ 1 1595
= 19999 20000
spec 15 9578 2250
spec 20001 19937 20002
* 9578 9432
+ 18950 20004
* 1595 51
* 1595 9434
+ 20006 20007
= 20008 1
+ 9578 20004
+ 1595 20007
= 20011 19999
= 20007 1
* 1 19935
* 5 20014
* 5 18659
* 17 20016
= 20017 1
* 64 19935
spec 18959 19935 18960
* 59 19935
* 69 18659
* 1 18659
= 20022 20023
= 70 9432
spec 66 5 2250
spec 20025 1 20026
refl 20021
law 20028
subst 20024 59 64 20027 20029
= 1 20022
spec 9583 1 9584
spec 84 19935 20032
subst 20031 20021 20015 20033 20029
subst 20018 20021 20019 20030 20034
subst 20018 20019 19937 20020 20035
* 17 9432
* 5 20037
* 117 9434
* 17 20039
= 20040 70
= 20039 1
* 9432 17
spec 9502 17 9503
* 70 17
* 153 117
= 20046 1047
refl 20045
law 20048
subst 20047 70 9432 9478 20049
= 1 20046
spec 9514 17 9520
subst 20051 20045 20037 20052 20049
subst 20042 20045 20043 20050 20053
subst 20042 20043 20014 20044 20054
refl 20038
law 20056
subst 20041 20037 20014 20055 20057
spec 9582 9432 9585
subst 20013 20038 20015 20058 20059
subst 20013 20015 19937 20036 20060
refl 20010
law 20062
subst 20012 20004 19937 20061 20063
+ 1 20007
= 20008 20065
spec 53 9578 2250
refl 20005
law 20068
subst 20066 18950 9578 20067 20069
subst 20009 20010 19998 20064 20070
* 1595 294
+ 20006 9580
= 20072 20073
* 9377 8
* 9377 5
+ 20076 18888
= 20075 20077
all 20078
spec 74 9578 2250
spec 20079 51 20080
spec 20074 9432 20081
subst 19997 20005 19998 20071 20082
subst 19997 19998 19951 20003 20083
refl 19994
law 20085
subst 19996 19988 19951 20084 20086
+ 1 19991
= 19992 20088
= 19990 1
* 51 9432
+ 11657 20091
* 51 9434
+ 11657 20093
= 20094 1
+ 51 20091
+ 51 20093
= 20097 294
spec 56 9432 2250
refl 20096
law 20100
subst 20098 20091 9432 20099 20101
+ 1 20093
= 20094 20103
refl 20092
law 20105
subst 20104 11657 51 11658 20106
subst 20095 20096 19946 20102 20107
* 51 294
+ 11657 55
= 20109 20110
spec 19423 51 19424
spec 20111 9432 20112
subst 20090 20092 19946 20108 20113
refl 19989
law 20115
subst 20089 19987 19946 20114 20116
subst 19993 19994 19952 20087 20117
* 19948 1
+ 55 9580
= 20119 20120
spec 14242 9578 14243
spec 20121 19946 20122
subst 19950 19989 19952 20118 20123
subst 19950 19952 19940 19986 20124
* 19945 464
* 19948 14038
= 20127 20119
= 14038 1
+ 9432 51
+ 1 9434
= 19964 20131
spec 15 9432 2250
spec 20132 51 20133
s 9432
= 1 14075
= 14075 1
+ 9432 0
s 20138
= 14093 198
add0 9432
law 20141
refl 20139
law 20143
subst 20140 20138 9432 20142 20144
addS 9432 0
law 20146
subst 20137 20139 20135 20145 20147
refl 20130
law 20149
subst 20136 20130 20135 20148 20150
= 14038 198
refl 464
law 20153
subst 20152 70 9432 9478 20154
subst 20129 20135 20130 20151 20155
subst 20129 20130 19946 20134 20156
refl 20126
law 20158
subst 20128 464 19946 20157 20159
* 1 14038
= 19942 20161
= 19941 1
+ 9578 51
spec 20001 51 20002
s 9578
+ 1595 51
= 1 20167
= 20167 1
+ 9578 0
s 20170
+ 1595 0
s 20172
= 20173 198
add0 9578
law 20175
refl 20171
law 20177
subst 20174 20170 9578 20176 20178
addS 9578 0
law 20180
subst 20169 20171 20166 20179 20181
refl 20164
law 20183
subst 20168 20164 20166 20182 20184
= 19941 198
refl 469
law 20187
subst 20186 69 9578 9590 20188
subst 20163 20166 20164 20185 20189
subst 20163 20164 19945 20165 20190
refl 470
law 20192
subst 20162 469 19945 20191 20193
subst 19944 20126 19947 20160 20194
subst 19944 19947 19940 20125 20195
subst 19943 470 19940 20196 20193
+ 19939 51
+ 9434 1595
+ 19953 20199
+ 20200 51
= 20201 1
+ 51 19938
+ 19937 20203
+ 19953 294
+ 51 19962
= 20205 20206
* 17 18682
+ 20208 8
+ 20208 1
+ 5 20210
= 20209 20211
all 20212
spec 34 19937 2250
spec 20213 51 20214
spec 20207 19938 20215
+ 19938 51
+ 19937 20217
+ 20199 51
+ 19953 20219
= 20220 19962
= 20219 1
+ 9432 19945
+ 9434 294
= 20224 19978
spec 19970 51 19971
spec 20225 9578 20226
+ 9432 20164
+ 9434 20167
= 20229 19964
refl 20228
law 20231
subst 20230 20164 19945 20165 20232
+ 20199 1
+ 9434 19999
= 20234 20235
+ 1593 5
+ 20237 1
= 20238 19967
all 20239
spec 23 9432 2250
spec 20240 9578 20241
spec 20236 51 20242
subst 20222 20228 20223 20233 20243
subst 20222 20223 20203 20227 20244
refl 20218
law 20246
subst 20221 20217 20203 20245 20247
+ 20200 1
+ 19953 20234
= 20249 20250
+ 20208 5
+ 20252 1
= 20253 20209
all 20254
spec 23 19937 2250
spec 20255 19938 20256
spec 20251 51 20257
subst 20202 20218 20204 20248 20258
subst 20202 20204 19940 20216 20259
s 19939
= 1 20201
+ 19939 0
s 20263
+ 20200 0
s 20265
= 20266 198
add0 19939
law 20268
refl 20264
law 20270
subst 20267 20263 19939 20269 20271
addS 19939 0
law 20273
subst 20202 20264 20261 20272 20274
refl 20198
law 20276
subst 20262 20198 20261 20275 20277
= 19933 198
= 19932 1
* 1 9578
+ 20281 5
+ 1 20282
* 17 20283
* 5 1595
+ 20285 17
+ 5 20286
* 117 20287
= 20288 1
* 17 20282
+ 70 20290
* 117 20286
+ 153 20292
= 20293 1
+ 9432 20290
+ 9434 20292
= 20296 19964
= 20292 1
* 17 20281
+ 20299 69
* 117 20285
+ 20301 411
= 20302 1
+ 19937 69
+ 19953 411
= 20305 19962
refl 20304
law 20307
subst 20306 69 9578 9590 20308
+ 1 411
= 20302 20310
= 20301 1
* 17 9578
* 1 20313
* 5 19320
= 20315 59
= 19320 1
* 9578 17
spec 9582 17 9585
* 69 17
= 19326 1047
refl 20320
law 20322
subst 20321 69 9578 9590 20323
= 1 19326
spec 9597 17 9598
subst 20325 20320 20313 20326 20323
subst 20317 20320 20318 20324 20327
subst 20317 20318 19936 20319 20328
refl 20314
law 20330
subst 20316 20313 19936 20329 20331
* 9432 9578
spec 9502 9578 9503
* 70 9578
* 153 1595
= 20336 18658
refl 20335
law 20338
subst 20337 70 9432 9478 20339
= 1 20336
spec 9514 9578 9520
subst 20341 20335 20299 20342 20339
subst 20312 20335 20333 20340 20343
subst 20312 20333 20314 20334 20344
subst 20312 20314 19937 20332 20345
refl 20300
law 20347
subst 20311 20299 19937 20346 20348
subst 20303 20304 19951 20309 20349
+ 20285 1
* 117 20351
+ 20301 316
= 20352 20353
spec 9535 20281 9536
spec 20354 5 20355
subst 20298 20300 19951 20350 20356
refl 20295
law 20358
subst 20297 20290 19951 20357 20359
+ 1 20292
= 20293 20361
refl 20291
law 20363
subst 20362 70 9432 9478 20364
subst 20294 20295 19957 20360 20365
spec 9535 1 9536
spec 18088 20282 20367
subst 20289 20291 19957 20366 20368
subst 20289 19957 19939 19973 20369
= 19932 316
= 19931 1
+ 20282 1
+ 20286 5
= 20374 1
+ 20281 13
+ 20285 8
+ 5 20351
= 20377 20378
* 17 9377
+ 20380 8
+ 20380 1
+ 5 20382
= 20381 20383
all 20384
spec 34 20281 2250
spec 20385 1 20386
spec 20379 5 20387
+ 20281 8
+ 20285 18
= 20390 20351
refl 20389
law 20392
subst 20391 8 13 8610 20393
+ 20286 1
+ 20285 25
= 20395 20396
+ 20380 5
+ 20398 1
= 20399 20381
all 20400
spec 23 20281 2250
spec 20401 5 20402
spec 20397 1 20403
subst 20375 20389 20376 20394 20404
subst 20375 20376 20283 20388 20405
= 19931 13
= 19930 1
* 5 19946
* 17 14072
= 20410 1
+ 5 20281
spec 8608 20281 8609
* 5 9432
+ 1306 20414
* 17 9434
+ 18075 20416
= 20417 1
+ 5 20414
+ 17 20416
= 20420 25
= 20416 1
* 64 17
spec 18959 17 18960
* 59 17
* 69 117
= 20426 1047
refl 20425
law 20428
subst 20427 59 64 20027 20429
= 1 20426
spec 84 17 20032
subst 20431 20425 20414 20432 20429
subst 20422 20425 20423 20430 20433
subst 20422 20423 20281 20424 20434
refl 20419
law 20436
subst 20421 20414 20281 20435 20437
+ 1 20416
= 20417 20439
refl 20415
law 20441
subst 20440 1306 5 12684 20442
subst 20418 20419 20412 20438 20443
spec 18104 9432 18105
subst 20411 20415 20412 20444 20445
subst 20411 20412 20282 20413 20446
= 19930 70
refl 465
law 20449
subst 20448 464 19946 20157 20450
subst 20408 20409 20282 20447 20451
refl 466
law 20453
subst 20407 465 20282 20452 20454
subst 20372 20373 20283 20406 20455
refl 467
law 20457
subst 20371 466 20283 20456 20458
subst 20280 20284 19939 20370 20459
refl 468
law 20461
subst 20279 467 19939 20460 20462
subst 19934 20261 20198 20278 20463
subst 19934 20198 19940 20260 20464
subst 19934 19940 470 20197 20465
gen 20466
gen 20467
gen 20468
mp 474 19929 20469
intro 20470
* 14794 5
* 15415 1
s 20473
= 20472 20474
imp 20475 89
all 20476
imp 20477 89
imp 20478 89
all 20479
imp 20480 89
= 58 257
imp 20482 89
all 20483
spec 16153 198 2250
spec 298 1 2250
mp 298 20485 20486
imp 697 191
imp 16022 20488
spec 7828 17 7829
spec 20489 117 20490
+ 198 5
= 20492 17
spec 483 5 2250
+ 6 17
= 20495 1
+ 51 13
+ 173 5
= 1 20498
= 20498 1
+ 1805 5
= 20501 1
+ 51 18
= 20503 294
refl 19454
law 20505
subst 20504 8 13 8610 20506
+ 1805 1
+ 51 25
= 20508 20509
spec 19982 5 19983
spec 20510 1 20511
subst 20502 19454 20497 20507 20512
= 20498 13
refl 7
law 20515
subst 20514 6 2371 11902 20516
subst 20500 19980 20497 20513 20517
subst 20499 7 20497 20518 20516
+ 294 5
spec 19982 1 19983
spec 19981 5 20521
= 20495 42
= 6 1
spec 15 1 2250
spec 14 51 20525
= 1 11879
= 11879 1
s 14346
= 11883 198
refl 20529
law 20531
subst 20530 14346 1 14360 20532
addS 1 0
law 20534
subst 20528 20529 198 20533 20535
refl 2364
law 20537
subst 20527 2364 198 20536 20538
subst 20524 2364 294 20526 20539
refl 20492
law 20541
subst 20523 198 294 20540 20542
subst 20496 20520 20497 20522 20543
subst 20496 20497 7 20519 20544
subst 20496 7 17 2250 20545
mp 20493 20494 20546
intro 20547
mp 485 20491 20548
mp 5979 20549 2250
mp 17440 20487 20550
* 16299 5
s 19852
= 20552 20553
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
* 14794 1
* 14793 14793
* 14793 20562
s 20563
= 20561 20564
imp 20565 89
all 20566
= 294 14793
imp 20568 89
all 20569
imp 20570 89
spec 409 442 2250
= 294 630
imp 20573 89
all 20574
imp 20575 89
imp 307 20576
imp 17600 20577
spec 314 173 2250
spec 20578 257 20579
mp 17596 20580 17631
mp 3421 20581 2250
mp 20571 20572 20582
* 625 752
s 20584
* 20585 5
s 19837
= 20586 20587
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
* 623 16298
* 14001 20595
+ 20596 5
* 16299 20597
= 20598 20553
imp 20599 89
all 20600
imp 20601 89
* 361 14793
* 1325 20603
+ 20604 1
spec 20592 20605 2250
* 14794 20605
* 15415 20604
s 20608
= 20607 20609
spec 20600 20604 2250
= 20598 1
* 14794 20604
+ 20613 20561
* 16299 20596
+ 20615 20552
= 20616 1
+ 20613 20564
* 16298 16298
* 16298 20619
s 20620
+ 20615 20621
= 20622 1
* 575 20604
s 20624
+ 20613 20625
* 15353 20596
s 20627
+ 20615 20628
= 20629 1
+ 14794 575
* 20631 20604
s 20632
+ 16299 15353
* 20634 20596
s 20635
* 1 20596
s 20637
= 20636 20638
= 1 15444
= 15444 1
+ 361 173
* 20642 574
s 20643
+ 623 361
* 20645 581
s 20646
= 20647 1
+ 14793 575
s 20649
= 1 20634
+ 16299 1
+ 16298 1
s 20653
= 20652 20654
spec 11 14793 2250
spec 20655 575 20656
refl 20631
law 20658
subst 20651 20631 20650 20657 20659
= 20647 198
* 20645 1
+ 633 366
= 20662 20663
+ 625 5
* 20665 1
+ 16889 59
= 20666 20667
all 20668
spec 80 361 2250
spec 20669 173 20670
spec 20664 574 20671
refl 20644
law 20673
subst 20661 20643 20649 20672 20674
subst 20648 20650 20631 20660 20675
s 8794
= 15444 20677
+ 361 17
s 20679
= 1 20645
addS 361 17
law 20682
refl 20642
law 20684
subst 20681 20642 20680 20683 20685
= 625 198
+ 623 117
= 1 20688
refl 20679
law 20690
subst 20689 20679 132 2250 20691
refl 623
law 20693
subst 20687 132 20679 20692 20694
subst 18236 20680 20642 20686 20695
refl 15415
law 20697
subst 20678 623 20642 20696 20698
subst 20641 20644 20631 20676 20699
subst 20640 15415 20631 20700 20698
refl 20633
law 20702
subst 20639 20631 15415 20701 20703
+ 20613 20624
s 20705
+ 20615 20627
s 20707
= 20708 198
= 1 20635
* 20634 1
* 16299 1
* 15353 1
+ 20712 20713
= 20711 20714
+ 20585 5
* 20716 1
* 20585 1
+ 20718 59
= 20717 20719
all 20720
spec 80 14794 2250
spec 20721 575 20722
spec 20715 20604 20723
refl 20632
law 20725
subst 20710 20632 20705 20724 20726
refl 20706
law 20728
subst 20709 20705 20632 20727 20729
addS 20613 20624
law 20731
subst 20630 20706 20633 20730 20732
subst 20630 20633 20609 20704 20733
+ 20615 198
= 20622 20735
= 1 20627
= 20627 1
* 173 1325
* 574 20603
* 20739 20740
* 581 20595
* 1 20742
= 20743 20620
* 361 14001
= 1 20745
= 20745 1
* 173 5
* 361 20748
* 361 17
* 623 20750
= 20751 633
refl 20749
law 20753
subst 20752 20748 574 2250 20754
+ 20285 9434
+ 9578 20756
+ 5 20757
= 1 20751
= 20751 1
+ 5 9578
* 3978 20761
* 4076 18662
= 20763 1
+ 20761 20756
+ 18662 1
+ 17 19999
= 20766 20767
spec 17982 9578 17983
spec 20768 20756 20769
* 51 20761
* 117 20761
+ 20771 20772
* 51 18662
* 132 18662
+ 20774 20775
= 20776 1
+ 20761 20772
+ 18662 20775
= 20779 20766
= 20775 1
+ 9434 20285
spec 14078 20285 14079
* 117 9578
+ 153 20784
* 132 1595
+ 151 20786
= 20787 1
+ 9434 20784
+ 1593 20786
= 20790 14076
= 20786 1
* 5 411
* 17 7542
= 20794 70
refl 20793
law 20796
subst 20795 411 1595 9721 20797
* 9434 17
* 1593 1
* 17 1485
= 20800 20801
spec 9583 117 9584
spec 20802 17 20803
* 153 17
* 151 117
= 20806 1047
refl 20805
law 20808
subst 20807 153 9434 14082 20809
= 1 20806
* 151 1
* 132 70
= 20812 20813
spec 12836 5 12837
spec 20814 17 20815
subst 20811 20805 20784 20816 20809
subst 20792 20805 20799 20810 20817
subst 20792 20799 20793 20804 20818
subst 20792 20793 20285 20798 20819
refl 20789
law 20821
subst 20791 20784 20285 20820 20822
+ 1 20786
= 20787 20824
refl 20785
law 20826
subst 20825 153 9434 14082 20827
subst 20788 20789 20782 20823 20828
* 132 25
+ 151 1485
= 20830 20831
* 257 8
+ 1457 1460
= 20833 20834
all 20835
spec 74 117 2250
spec 20836 5 20837
spec 20832 9578 20838
subst 20781 20785 20782 20829 20839
subst 20781 20782 20756 20783 20840
refl 20778
law 20842
subst 20780 20772 20756 20841 20843
+ 1 20775
= 20776 20845
= 20774 1
* 51 9578
+ 223 20848
+ 11846 19399
= 20850 1
+ 5 20848
+ 17 19399
= 20853 25
spec 56 9578 2250
refl 20852
law 20856
subst 20854 20848 9578 20855 20857
+ 1 19399
= 20850 20859
refl 20849
law 20861
subst 20860 223 5 11895 20862
subst 20851 20852 20761 20858 20863
spec 19419 9578 19425
subst 20847 20849 20761 20864 20865
refl 20773
law 20867
subst 20846 20771 20761 20866 20868
subst 20777 20778 20765 20844 20869
spec 14238 20761 14244
subst 20764 20773 20765 20870 20871
subst 20764 20765 20758 20770 20872
* 3978 20748
* 4076 20750
= 20875 14236
= 20750 1
* 1805 5
* 3978 17
= 20879 1
+ 223 69
+ 11846 411
= 20882 1
+ 5 69
+ 17 411
= 20885 25
refl 20884
law 20887
subst 20886 69 9578 9590 20888
= 20882 20310
refl 20881
law 20891
subst 20890 223 5 11895 20892
subst 20883 20884 20761 20889 20893
= 19499 19502
spec 14242 17 14243
spec 20895 5 20896
subst 20880 20881 20761 20894 20897
= 20750 9432
refl 20748
law 20900
subst 20899 173 1805 7522 20901
subst 20877 20878 20761 20898 20902
refl 20874
law 20904
subst 20876 20748 20761 20903 20905
* 1 20750
= 20751 20907
subst 20908 361 3978 14265 20754
subst 20760 20874 20762 20906 20909
subst 20760 20762 20758 20873 20910
subst 20759 20749 20758 20911 20754
* 1805 14215
+ 17 1593
* 3978 20914
= 20915 1
+ 9578 20285
+ 14215 20917
+ 1595 20380
+ 20914 20919
= 20920 1
+ 9434 20917
+ 5 20922
+ 1593 20919
+ 17 20924
= 20925 25
= 20924 1
+ 9578 20782
+ 1593 20380
+ 1595 20929
= 20930 19999
refl 20928
law 20932
subst 20931 20782 20756 20783 20933
+ 1593 19999
+ 1595 14076
= 20935 20936
+ 859 8
+ 5 9626
= 20938 20939
all 20940
spec 34 9434 2250
spec 20941 9578 20942
spec 20937 20285 20943
subst 20927 20928 20757 20934 20944
refl 20923
law 20946
subst 20926 20922 20757 20945 20947
+ 20914 1
+ 17 14076
= 20949 20950
spec 17982 9434 17983
spec 20951 20917 20952
subst 20921 20923 20758 20948 20953
* 51 14215
* 17 14215
+ 20955 20956
* 51 20914
* 117 20914
+ 20958 20959
= 20960 1
+ 14215 20956
+ 20914 20959
= 20963 20949
= 20959 1
+ 69 20416
* 117 1593
+ 411 20967
= 20968 1
+ 9578 20416
+ 1595 20967
= 20971 19999
= 20967 1
* 9578 117
spec 9582 117 9585
* 411 132
= 20976 7295
refl 20426
law 20978
subst 20977 69 9578 9590 20979
= 1 20976
spec 9597 117 9598
subst 20981 20426 20416 20982 20979
subst 20973 20426 20974 20980 20983
subst 20973 20974 20285 20975 20984
refl 20970
law 20986
subst 20972 20416 20285 20985 20987
+ 1 20967
= 20968 20989
refl 20966
law 20991
subst 20990 69 9578 9590 20992
subst 20969 20970 20917 20988 20993
* 117 25
+ 411 316
= 20995 20996
spec 9535 5 9536
spec 20997 9434 20998
subst 20965 20966 20917 20994 20999
refl 20962
law 21001
subst 20964 20956 20917 21000 21002
+ 1 20959
= 20960 21004
= 20958 1
+ 223 20093
* 51 1593
+ 11846 21008
= 21009 1
+ 5 20093
+ 17 21008
= 21012 25
spec 56 9434 2250
refl 21011
law 21015
subst 21013 20093 9434 21014 21016
+ 1 21008
= 21009 21018
refl 21007
law 21020
subst 21019 223 5 11895 21021
subst 21010 21011 14215 21017 21022
spec 19419 9434 19425
subst 21006 21007 14215 21023 21024
refl 20957
law 21026
subst 21005 20955 14215 21025 21027
subst 20961 20962 20918 21003 21028
spec 20895 14215 20896
subst 20916 20957 20918 21029 21030
subst 20916 20918 20758 20954 21031
* 1805 1325
* 3978 14001
= 21034 19499
refl 21033
law 21036
subst 21035 1325 14215 14269 21037
* 1 14001
= 20745 21039
refl 20739
law 21041
subst 21040 173 1805 7522 21042
subst 20747 21033 20913 21038 21043
subst 20747 20913 20758 21032 21044
subst 20747 20758 20749 20912 21045
subst 20747 20749 14793 20755 21046
subst 20746 20739 14793 21047 21042
* 16298 1
= 21049 20620
= 1 20742
= 20742 1
* 574 361
* 21053 14793
* 581 623
* 21055 16298
* 1 16298
= 21056 21057
= 1647 8794
spec 66 574 2250
spec 21059 361 21060
refl 21054
law 21062
subst 21058 21053 14793 21061 21063
= 1 21056
* 21055 1
* 581 633
= 21066 21067
* 8452 1
* 752 59
= 21069 21070
all 21071
spec 86 574 2250
spec 21072 361 21073
spec 21068 14793 21074
subst 21065 21054 20740 21075 21063
subst 21052 21054 20562 21064 21076
refl 20740
law 21078
subst 21051 20740 20562 21077 21079
refl 20563
law 21081
subst 21050 20562 20740 21080 21082
subst 20744 14793 20739 21048 21083
* 14001 1
* 15353 21085
* 20745 1647
= 21086 21087
* 15399 59
* 630 5580
= 21089 21090
all 21091
* 13434 59
* 1020 70
= 21093 21094
all 21095
all 21096
spec 417 173 2250
spec 21097 574 21098
spec 21092 1325 21099
spec 21088 20603 21100
subst 20738 20741 20563 21084 21101
refl 20624
law 21103
subst 20737 20624 20563 21102 21104
refl 20618
law 21106
subst 20736 20563 20624 21105 21107
subst 20623 20626 20609 20734 21108
+ 20615 1
= 20616 21110
refl 20614
law 21112
subst 21111 20561 20564 2250 21113
subst 20617 20618 20609 21109 21114
+ 20596 1
* 16299 21116
+ 20615 20712
= 21117 21118
* 20585 8
+ 20586 20718
= 21120 21121
all 21122
spec 74 14794 2250
spec 21123 20604 21124
spec 21119 1 21125
subst 20612 20614 20609 21115 21126
mp 20610 20611 21127
intro 21128
mp 20602 20606 21129
intro 21130
mp 20594 2250 21131
intro 21132
gen 21133
mp 20567 20583 21134
intro 21135
dne 21136
mp 20560 2250 21137
intro 21138
gen 21139
mp 20484 20551 21140
intro 21141
dne 21142
mp 20481 2250 21143
intro 21144
gen 21145
mp 440 2250 21146
intro 21147
dne 21148
intro 21149
intro 21150
intro 21151
intro 21152
gen 21153
gen 21154
gen 21155
gen 21156
mp 463 20471 21157
intro 21158
* 7542 69
= 21160 1
* 117 83
* 117 69
* 132 21163
= 21164 1
* 117 18958
* 151 153
= 1 21167
spec 20814 70 20815
refl 413
law 21170
subst 21168 413 21166 21169 21171
= 21164 1485
= 21163 1
* 17 153
= 1 21175
= 21175 1
= 21175 70
refl 18958
law 21179
subst 21178 70 9432 9478 21180
subst 21177 20414 20281 20435 21181
subst 21176 18958 20281 21182 21180
* 17 64
= 20784 1
* 1 69
= 20793 59
refl 21186
law 21188
subst 21187 69 9578 9590 21189
* 9432 5
spec 9502 5 9503
* 70 5
= 20805 9432
refl 21193
law 21195
subst 21194 70 9432 9478 21196
= 1 20805
spec 9514 5 9520
subst 21198 21193 21184 21199 21196
subst 21185 21193 21191 21197 21200
subst 21185 21191 21186 21192 21201
subst 21185 21186 20281 21190 21202
= 21163 316
refl 83
law 21205
subst 21204 59 64 20027 21206
subst 21174 21184 20281 21203 21207
subst 21174 20281 18958 21183 21208
refl 21162
law 21210
subst 21173 83 18958 21209 21211
subst 21165 21166 413 21172 21212
spec 19335 59 19336
subst 21161 21162 413 21213 21214
gen 21215
gen 21216
gen 21217
gen 21218
mp 418 21159 21219
intro 21220
spec 400 1 2250
mp 307 21222 2250
* 173 1
* 17 19935
s 21225
= 21224 21226
imp 21227 89
all 21228
imp 21229 89
s 59
* 6 21231
= 21232 404
spec 21228 21231 2250
s 64
* 198 21235
* 1 1
* 1 21237
s 21238
= 21236 21239
subst 2580 5 198 2250 2582
* 6 5
s 21242
* 15034 21243
= 21244 1
+ 21237 21238
+ 21237 21246
+ 21237 21247
+ 1 21248
+ 1 21249
+ 1 21250
+ 51 21251
+ 51 21252
* 198 198
* 198 21254
s 21255
* 6 6
* 6 21257
s 21258
= 1 21259
= 21259 1
+ 21252 51
+ 402 403
+ 402 21263
+ 402 21264
+ 5 21265
+ 5 21266
+ 5 21267
+ 51 21268
+ 21269 51
= 21270 1
+ 21251 51
+ 51 21272
+ 21268 51
+ 51 21274
= 21275 294
= 21274 1
+ 51 21250
+ 1 21278
spec 19455 21250 19457
+ 21250 51
+ 1 21281
+ 21267 51
+ 5 21283
= 21284 8
= 21283 1
+ 51 21249
+ 1 21287
spec 19455 21249 19457
+ 21249 51
+ 1 21290
+ 21266 51
+ 5 21292
= 21293 8
= 21292 1
+ 51 21248
+ 1 21296
spec 19455 21248 19457
+ 21248 51
+ 1 21299
+ 21265 51
+ 5 21301
= 21302 8
= 21301 1
+ 51 21247
+ 21237 21305
+ 402 294
+ 402 1
+ 51 21308
= 21307 21309
+ 19935 8
+ 19935 1
+ 5 21312
= 21311 21313
all 21314
spec 34 21237 2250
spec 21315 51 21316
spec 21310 21247 21317
+ 21247 51
+ 21237 21319
+ 21264 51
+ 402 21321
= 21322 21308
= 21321 1
+ 51 21246
+ 21237 21325
spec 21310 21246 21317
+ 21246 51
+ 21237 21328
+ 21263 51
+ 402 21330
= 21331 21308
= 21330 1
+ 51 21238
+ 21237 21334
spec 21310 21238 21317
+ 21238 51
+ 21237 21337
+ 403 51
+ 402 21339
= 21340 21308
+ 403 1
+ 1 403
= 21342 21343
spec 15 21238 2250
spec 21344 51 21345
refl 21338
law 21347
subst 21341 21337 21334 21346 21348
+ 21263 1
+ 402 21342
= 21350 21351
+ 19935 5
+ 21353 1
= 21354 21311
all 21355
spec 23 21237 2250
spec 21356 21238 21357
spec 21352 51 21358
subst 21333 21338 21335 21349 21359
subst 21333 21335 21325 21336 21360
refl 21329
law 21362
subst 21332 21328 21325 21361 21363
+ 21264 1
+ 402 21350
= 21365 21366
spec 21356 21246 21357
spec 21367 51 21368
subst 21324 21329 21326 21364 21369
subst 21324 21326 21305 21327 21370
refl 21320
law 21372
subst 21323 21319 21305 21371 21373
+ 21265 1
+ 402 21365
= 21375 21376
spec 21356 21247 21357
spec 21377 51 21378
subst 21304 21320 21306 21374 21379
subst 21304 21306 21296 21318 21380
refl 21300
law 21382
subst 21303 21299 21296 21381 21383
+ 21266 1
+ 5 21375
= 21385 21386
spec 22 21248 18023
spec 21387 51 21388
subst 21295 21300 21297 21384 21389
subst 21295 21297 21287 21298 21390
refl 21291
law 21392
subst 21294 21290 21287 21391 21393
+ 21267 1
+ 5 21385
= 21395 21396
spec 22 21249 18023
spec 21397 51 21398
subst 21286 21291 21288 21394 21399
subst 21286 21288 21278 21289 21400
refl 21282
law 21402
subst 21285 21281 21278 21401 21403
+ 21268 1
+ 5 21395
= 21405 21406
spec 22 21250 18023
spec 21407 51 21408
subst 21277 21282 21279 21404 21409
subst 21277 21279 21252 21280 21410
refl 21273
law 21412
subst 21276 21272 21252 21411 21413
+ 21269 1
+ 51 21405
= 21415 21416
spec 19982 21251 19983
spec 21417 51 21418
subst 21271 21273 21253 21414 21419
s 21252
= 1 21270
+ 21252 0
s 21423
+ 21269 0
s 21425
= 21426 198
add0 21252
law 21428
refl 21424
law 21430
subst 21427 21423 21252 21429 21431
addS 21252 0
law 21433
subst 21271 21424 21421 21432 21434
refl 21262
law 21436
subst 21422 21262 21421 21435 21437
= 21259 198
= 21258 1
+ 1 21237
+ 1 21441
+ 51 21442
* 294 21443
+ 5 402
+ 5 21445
+ 51 21446
* 2371 21447
= 21448 1
+ 1 21247
+ 21443 21450
+ 5 21264
+ 21447 21452
= 21453 1
+ 21442 21450
+ 51 21455
+ 21446 21452
+ 51 21457
= 21458 294
= 21457 1
+ 21441 21450
+ 1 21461
+ 21445 21452
+ 5 21463
= 21464 8
= 21463 1
+ 21237 21450
+ 1 21467
+ 402 21452
+ 5 21469
= 21470 8
+ 402 8
+ 5 21308
= 21472 21473
spec 21315 1 21316
spec 21474 21247 21475
refl 21468
law 21477
subst 21471 21467 21249 21476 21478
+ 21445 1
= 21480 21473
spec 22 21237 18023
spec 21481 21450 21482
subst 21466 21468 21250 21479 21483
refl 21462
law 21485
subst 21465 21461 21250 21484 21486
+ 21446 1
+ 5 21480
= 21488 21489
spec 22 21441 18023
spec 21490 21450 21491
subst 21460 21462 21251 21487 21492
refl 21456
law 21494
subst 21459 21455 21251 21493 21495
+ 21447 1
+ 51 21488
= 21497 21498
spec 19982 21442 19983
spec 21499 21450 21500
subst 21454 21456 21252 21496 21501
* 51 21443
* 1 21443
+ 21503 21504
* 51 21447
* 5 21447
+ 21506 21507
= 21508 1
+ 21443 21504
+ 21447 21507
= 21511 21497
= 21507 1
* 1 21442
+ 52 21514
* 5 21446
+ 1306 21516
= 21517 1
+ 1 21514
+ 5 21516
= 21520 8
= 21516 1
* 1 21441
+ 21237 21523
* 5 21445
+ 402 21525
= 21526 21308
* 5 8
+ 402 59
= 21528 21529
spec 73 1 18125
spec 21530 21237 21531
refl 21524
law 21533
subst 21527 21523 21246 21532 21534
spec 21530 21441 21531
subst 21522 21524 21247 21535 21536
refl 21519
law 21538
subst 21521 21514 21247 21537 21539
+ 1 21516
= 21517 21541
refl 21515
law 21543
subst 21542 52 1 8612 21544
subst 21518 21519 21450 21540 21545
spec 18139 21442 18140
subst 21513 21515 21450 21546 21547
refl 21510
law 21549
subst 21512 21504 21450 21548 21550
+ 1 21507
= 21508 21552
= 21506 1
* 51 21442
+ 11657 21555
* 51 21446
+ 11657 21557
= 21558 1
+ 51 21555
+ 51 21557
= 21561 294
= 21557 1
* 51 21441
+ 55 21564
* 51 21445
+ 223 21566
= 21567 1
+ 1 21564
+ 5 21566
= 21570 8
= 21566 1
* 51 21237
+ 55 21573
* 51 402
+ 223 21575
= 21576 1
+ 1 21573
+ 5 21575
= 21579 8
spec 56 21237 2250
refl 21578
law 21582
subst 21580 21573 21237 21581 21583
+ 1 21575
= 21576 21585
refl 21574
law 21587
subst 21586 55 1 11560 21588
subst 21577 21578 21441 21584 21589
spec 19423 1 19424
spec 19422 21237 21591
subst 21572 21574 21441 21590 21592
refl 21569
law 21594
subst 21571 21564 21441 21593 21595
+ 1 21566
= 21567 21597
refl 21565
law 21599
subst 21598 55 1 11560 21600
subst 21568 21569 21442 21596 21601
spec 19422 21441 21591
subst 21563 21565 21442 21602 21603
refl 21560
law 21605
subst 21562 21555 21442 21604 21606
+ 1 21557
= 21558 21608
refl 21556
law 21610
subst 21609 11657 51 11658 21611
subst 21559 21560 21443 21607 21612
spec 20111 21442 20112
subst 21554 21556 21443 21613 21614
refl 21505
law 21616
subst 21553 21503 21443 21615 21617
subst 21509 21510 21451 21551 21618
spec 14242 1 14243
spec 14241 21443 21620
subst 21449 21505 21451 21619 21621
subst 21449 21451 21252 21502 21622
* 294 21254
* 2371 21257
= 21625 14239
= 21257 1
* 294 294
* 2371 2371
= 21629 1
+ 294 21441
spec 19981 21441 20521
* 1 294
+ 20109 21633
* 51 2371
* 5 2371
+ 21635 21636
= 21637 1
+ 294 21633
+ 2371 21636
= 21640 19980
= 21636 1
+ 52 21237
+ 1306 402
+ 1 402
= 21644 21645
refl 21643
law 21647
subst 21646 52 1 8612 21648
spec 18139 1 18140
subst 21642 21643 21441 21649 21650
refl 21639
law 21652
subst 21641 21633 21441 21651 21653
+ 1 21636
= 21637 21655
= 21635 1
+ 11657 223
= 21658 1
+ 51 55
+ 51 223
= 21661 294
refl 21660
law 21663
subst 21662 55 1 11560 21664
+ 1 223
= 21658 21666
refl 20110
law 21668
subst 21667 11657 51 11658 21669
subst 21659 21660 294 21665 21670
spec 20111 1 20112
subst 21657 20110 294 21671 21672
refl 21634
law 21674
subst 21656 20109 294 21673 21675
subst 21638 21639 21631 21654 21676
spec 14241 294 21620
subst 21630 21634 21631 21677 21678
subst 21630 21631 21443 21632 21679
* 294 198
* 2371 6
= 21682 14239
refl 21681
law 21684
subst 21683 198 294 20540 21685
* 1 6
= 21257 21687
refl 21254
law 21689
subst 21688 198 294 20540 21690
subst 21627 21681 21628 21686 21691
subst 21627 21628 21443 21680 21692
refl 21624
law 21694
subst 21626 21254 21443 21693 21695
* 1 21257
= 21258 21697
refl 21255
law 21699
subst 21698 198 294 20540 21700
subst 21440 21624 21444 21696 21701
subst 21440 21444 21252 21623 21702
refl 21256
law 21704
subst 21439 21255 21252 21703 21705
subst 21261 21421 21262 21438 21706
subst 21261 21262 21253 21420 21707
subst 21260 21256 21253 21708 21705
+ 51 294
+ 51 21441
* 21710 21711
+ 51 2371
+ 51 21445
* 21713 21714
= 21715 1
+ 1 21450
+ 51 21717
+ 21711 21718
+ 5 21452
+ 51 21720
+ 21714 21721
= 21722 1
+ 21441 21718
+ 51 21724
+ 21445 21721
+ 51 21726
= 21727 294
= 21726 1
+ 21237 21718
+ 1 21730
+ 402 21721
+ 5 21732
= 21733 8
= 21732 1
+ 21237 21717
+ 51 21736
+ 402 21720
+ 51 21738
= 21739 294
= 21738 1
spec 21474 21450 21475
subst 21741 21468 21250 21479 21742
refl 21737
law 21744
subst 21740 21736 21250 21743 21745
spec 21310 21717 21317
subst 21735 21737 21278 21746 21747
refl 21731
law 21749
subst 21734 21730 21278 21748 21750
spec 21481 21718 21482
subst 21729 21731 21279 21751 21752
subst 21729 21279 21252 21280 21753
refl 21725
law 21755
subst 21728 21724 21252 21754 21756
+ 21714 1
+ 51 21480
= 21758 21759
spec 19982 21441 19983
spec 21760 21718 21761
subst 21723 21725 21253 21757 21762
* 51 21711
* 294 21711
+ 21764 21765
* 51 21714
* 2371 21714
+ 21767 21768
= 21769 1
+ 21711 21765
+ 21714 21768
= 21772 21758
= 21768 1
+ 1 21246
+ 21711 21775
+ 5 21263
+ 21714 21777
= 21778 1
+ 21441 21775
+ 51 21780
+ 21445 21777
+ 51 21782
= 21783 294
= 21782 1
+ 21237 21775
+ 1 21786
+ 402 21777
+ 5 21788
= 21789 8
spec 21474 21246 21475
refl 21787
law 21792
subst 21790 21786 21450 21791 21793
spec 21481 21775 21482
subst 21785 21787 21717 21794 21795
refl 21781
law 21797
subst 21784 21780 21717 21796 21798
spec 21760 21775 21761
subst 21779 21781 21718 21799 21800
* 1 21711
+ 21764 21802
* 5 21714
+ 21767 21804
= 21805 1
+ 21711 21802
+ 21714 21804
= 21808 21758
= 21804 1
+ 52 21523
+ 1306 21525
= 21812 1
+ 1 21523
+ 5 21525
= 21815 8
refl 21814
law 21817
subst 21816 21523 21246 21532 21818
+ 1 21525
= 21812 21820
refl 21811
law 21822
subst 21821 52 1 8612 21823
subst 21813 21814 21775 21819 21824
spec 18139 21441 18140
subst 21810 21811 21775 21825 21826
refl 21807
law 21828
subst 21809 21802 21775 21827 21829
+ 1 21804
= 21805 21831
= 21767 1
+ 11657 21564
+ 11657 21566
= 21835 1
+ 51 21564
+ 51 21566
= 21838 294
refl 21837
law 21840
subst 21839 21564 21441 21593 21841
= 21835 21597
refl 21834
law 21844
subst 21843 11657 51 11658 21845
subst 21836 21837 21711 21842 21846
spec 20111 21441 20112
subst 21833 21834 21711 21847 21848
refl 21803
law 21850
subst 21832 21764 21711 21849 21851
subst 21806 21807 21776 21830 21852
spec 14241 21711 21620
subst 21774 21803 21776 21853 21854
subst 21774 21776 21718 21801 21855
refl 21771
law 21857
subst 21773 21765 21718 21856 21858
+ 1 21768
= 21769 21860
refl 21766
law 21862
subst 21861 21764 21711 21849 21863
subst 21770 21771 21719 21859 21864
* 21713 1
+ 55 14239
= 21866 21867
spec 14242 294 14243
spec 21868 21711 21869
subst 21716 21766 21719 21865 21870
subst 21716 21719 21253 21763 21871
* 198 1
s 21873
* 21710 21874
* 21713 21243
= 21876 21866
= 21243 1
+ 21441 51
+ 21445 51
= 21880 1
+ 51 21237
+ 1 21882
spec 19455 21237 19457
+ 21237 51
+ 1 21885
+ 402 51
+ 5 21887
= 21888 8
= 21308 21645
spec 15 21237 2250
spec 21890 51 21891
refl 21886
law 21893
subst 21889 21885 21882 21892 21894
spec 21481 51 21482
subst 21881 21886 21883 21895 21896
subst 21881 21883 21711 21884 21897
s 21441
= 1 21880
+ 21441 0
s 21901
+ 21445 0
s 21903
= 21904 198
add0 21441
law 21906
refl 21902
law 21908
subst 21905 21901 21441 21907 21909
addS 21441 0
law 21911
subst 21881 21902 21899 21910 21912
refl 21879
law 21914
subst 21900 21879 21899 21913 21915
= 21243 198
= 21242 1
* 294 1
* 2371 5
= 21920 1
+ 55 21237
+ 223 402
= 21923 21645
refl 21922
law 21925
subst 21924 55 1 11560 21926
spec 14241 1 21620
subst 21921 21922 21441 21927 21928
= 21242 64
refl 21873
law 21931
subst 21930 198 294 20540 21932
subst 21918 21919 21441 21929 21933
refl 21874
law 21935
subst 21917 21873 21441 21934 21936
subst 21878 21899 21879 21916 21937
subst 21878 21879 21711 21898 21938
refl 21875
law 21940
subst 21877 21874 21711 21939 21941
* 1 21243
= 21244 21943
s 198
= 15034 1
+ 294 51
+ 2371 51
= 21948 1
+ 51 2364
+ 51 11879
= 21951 294
refl 21950
law 21953
subst 21952 2364 294 20526 21954
spec 19981 51 20521
subst 21949 21950 21710 21955 21956
s 294
= 1 21948
+ 294 0
s 21960
+ 2371 0
s 21962
= 21963 198
add0 294
law 21965
refl 21961
law 21967
subst 21964 21960 294 21966 21968
addS 294 0
law 21970
subst 21949 21961 21958 21969 21971
refl 21947
law 21973
subst 21959 21947 21958 21972 21974
= 15034 198
refl 21945
law 21977
subst 21976 198 294 20540 21978
subst 21946 21958 21947 21975 21979
subst 21946 21947 21710 21957 21980
* 21945 21874
refl 21982
law 21983
subst 21944 21945 21710 21981 21984
subst 21245 21875 21712 21942 21985
subst 21245 21712 21253 21872 21986
subst 21245 21253 21256 21709 21987
subst 21240 198 5 21241 21988
mp 21233 21234 21989
intro 21990
mp 21230 2250 21991
intro 21992
gen 21993
mp 201 21223 21994
intro 21995
dne 21996
intro 21997
gen 21998
mp 410 21221 21999
intro 22000
spec 203 1 2250
mp 307 12245 2250
mp 2921 22003 12252
intro 22004
mp 197 22002 22005
intro 22006
gen 22007
mp 401 22001 22008
intro 22009
imp 388 89
all 22011
= 16684 17
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
imp 678 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
* 198 5
spec 378 22023 2250
spec 22022 17 22024
imp 686 89
all 22026
imp 22027 89
spec 22026 1 2250
imp 16691 686
* 443 1
+ 22031 5
= 22032 574
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
imp 14524 22037
imp 22038 89
imp 22039 14533
all 22040
= 381 581
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
imp 247 22046
imp 22047 89
= 581 249
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
imp 247 22053
imp 22054 89
imp 22048 22055
all 22056
all 22057
spec 392 117 2250
spec 22058 17 22059
spec 22041 5 22060
spec 22030 1 22061
mp 388 22062 2250
mp 256 22029 22063
intro 22064
mp 22028 2250 22065
intro 22066
gen 22067
mp 22012 22025 22068
intro 22069
dne 22070
gen 22071
gen 22072
gen 22073
mp 399 22010 22074
intro 22075
mp 387 2250 16830
intro 22077
dne 22078
mp 247 2250 22079
mp 385 2250 2250
intro 22081
intro 22082
mp 387 2250 22083
intro 22084
dne 22085
spec 526 1 2250
= 1 16843
subst 22088 381 132 2250 16853
subst 2658 381 249 16854 22089
mp 250 22087 22090
intro 22091
mp 528 2250 22092
intro 22093
gen 22094
mp 384 22086 22095
intro 22096
dne 22097
mp 253 22080 22098
intro 22099
intro 22100
gen 22101
gen 22102
gen 22103
gen 22104
mp 393 22076 22105
intro 22106
= 367 173
imp 22108 89
all 22109
imp 22110 89
imp 22111 89
imp 365 22112
imp 22113 89
imp 22114 89
all 22115
imp 22116 89
imp 377 22117
all 22118
= 7 173
imp 22120 89
all 22121
imp 22122 89
+ 21224 5
= 22124 0
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
imp 22123 22129
imp 22130 89
imp 22131 89
all 22132
imp 22133 89
ind 377
+ 58 0
= 22136 0
imp 22137 89
all 22138
imp 22139 89
imp 22140 89
imp 298 22141
imp 22142 89
spec 22132 0 2250
mp 298 2250 20486
* 198 0
+ 22146 0
= 22147 0
spec 22138 0 2250
* 6 0
+ 22150 0
= 22151 1
mul0 198
law 22153
add0 22146
law 22155
subst 22152 22146 0 22154 22156
mp 22148 22149 22157
intro 22158
mp 22140 22145 22159
intro 22160
mp 22143 22144 22161
intro 22162
mp 22134 22135 22163
+ 633 5
= 22165 361
imp 22166 89
all 22167
imp 22168 89
imp 22169 89
imp 19609 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
mp 371 2250 2250
intro 22176
intro 22177
mp 373 2250 22178
intro 22179
dne 22180
+ 16889 5
= 22182 623
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
imp 19696 22187
imp 22188 89
imp 22189 89
all 22190
imp 22191 89
= 6 361
imp 22193 89
= 14733 623
imp 22195 89
all 22196
imp 22197 89
+ 633 173
= 22199 361
imp 22200 89
all 22201
imp 22202 89
imp 22203 89
imp 22198 22204
imp 22205 89
spec 22190 6 2250
imp 11873 89
= 14738 5
imp 22209 89
all 22210
imp 22211 89
imp 22208 22212
imp 7825 22213
spec 215 6 2250
spec 22214 361 22215
mp 16038 22216 2250
mp 22194 22217 2250
mp 22198 2250 22218
+ 366 6
= 22220 173
spec 22201 1 2250
+ 630 173
= 22223 1
s 367
s 16875
= 22226 198
refl 22225
law 22228
subst 22227 367 17 2250 22229
addS 366 5
law 22231
subst 22224 22225 173 22230 22232
mp 22221 22222 22233
intro 22234
mp 22203 22219 22235
intro 22236
mp 22206 22207 22237
intro 22238
mp 22192 2250 22239
intro 22240
+ 633 0
= 22242 361
imp 22243 89
all 22244
imp 22245 89
imp 22246 89
imp 17600 22247
imp 22248 89
spec 22190 0 2250
spec 298 117 2250
mp 17600 2250 22251
* 361 198
+ 22253 0
= 22254 173
spec 22244 198 2250
+ 17310 0
= 22257 1
+ 366 361
= 17156 1
+ 64 1
+ 64 173
= 22261 22262
= 1 623
= 1 173
refl 6
law 22266
subst 22265 6 361 2250 22267
refl 361
law 22269
subst 22264 361 6 22268 22270
+ 58 6
refl 22272
law 22273
subst 22263 6 361 22271 22274
subst 22260 22220 173 22233 22275
mulS 361 1
law 22277
add0 22253
law 22279
subst 22258 22253 22259 22278 22280
subst 22258 22259 173 22276 22281
mp 22255 22256 22282
intro 22283
mp 22246 22252 22284
intro 22285
mp 22249 22250 22286
intro 22287
mp 22192 2250 22288
intro 22289
mp 22194 22241 22290
intro 22291
dne 22292
mp 22192 2250 22293
intro 22294
gen 22295
mp 370 22181 22296
intro 22297
dne 22298
intro 22299
mp 373 2250 17047
intro 22301
dne 22302
mp 365 22300 22303
mp 22175 2250 22304
intro 22305
gen 22306
mp 376 2250 22307
intro 22308
dne 22309
intro 22310
gen 22311
mp 22119 22164 22312
gen 22313
mp 379 22107 22314
intro 22315
= 8 361
imp 22317 89
all 22318
imp 22319 89
imp 22320 346
imp 307 22321
all 22322
imp 22323 350
imp 22324 89
imp 22325 89
imp 307 22326
imp 22327 89
imp 22328 89
all 22329
imp 22330 89
imp 358 22331
all 22332
imp 1423 346
imp 307 22334
all 22335
imp 22336 205
imp 22337 89
imp 22338 89
imp 307 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
ind 358
= 59 173
imp 22346 89
all 22347
imp 22348 89
imp 1423 22349
imp 307 22350
all 22351
imp 107 89
imp 22352 22353
imp 22354 89
imp 22355 89
imp 298 22356
imp 22357 89
spec 22342 198 2250
= 294 0
imp 22360 89
all 22361
imp 22362 89
spec 186 0 2250
spec 2548 1 2549
spec 2547 0 22365
mp 307 22366 2250
mp 1423 22367 2250
mp 22363 22364 22368
intro 22369
dne 22370
intro 22371
intro 22372
gen 22373
mp 22352 2250 22374
mp 107 22375 16666
intro 22376
mp 22355 22145 22377
intro 22378
mp 22358 22359 22379
intro 22380
mp 22344 22345 22381
= 8 623
imp 22383 89
all 22384
imp 22385 89
imp 22386 346
imp 307 22387
all 22388
imp 22389 10353
imp 22390 89
imp 22391 89
imp 307 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
* 5 173
= 294 22398
imp 22399 89
all 22400
imp 22401 89
* 17 361
= 59 22403
imp 22404 89
all 22405
imp 22406 89
imp 22320 22407
imp 307 22408
all 22409
= 118 22398
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
imp 22410 22415
imp 22416 89
imp 22417 89
imp 22402 22418
imp 22419 89
spec 22395 21687 2250
= 294 173
imp 22422 89
all 22423
imp 22424 89
spec 313 6 13403
mp 307 22426 2250
spec 298 5 2250
mp 22425 22427 22428
mp 22402 2250 22429
imp 22265 89
= 70 117
imp 22432 89
all 22433
imp 22434 89
= 70 153
imp 22436 89
all 22437
imp 22438 89
imp 22435 22439
spec 327 1 2250
spec 326 5 22441
spec 22440 173 22442
imp 426 478
imp 307 22444
spec 22445 1 2250
mp 307 22446 2250
spec 329 17 19818
spec 214 173 17401
mp 22320 22449 2250
mp 22431 22450 2250
mp 365 22448 22451
mp 342 22447 22452
mp 346 22443 22453
mp 22407 2250 22454
intro 22455
= 64 22398
spec 22405 5 2250
= 9432 22403
subst 1392 1 173 2250 7222
* 1 361
= 366 22461
spec 66 173 2250
spec 22462 5 22463
subst 22459 173 1 22460 22464
mp 22457 22458 22465
intro 22466
mp 22407 2250 22467
intro 22468
mp 22431 22456 22469
intro 22470
dne 22471
intro 22472
intro 22473
gen 22474
mp 22410 2250 22475
= 8 22398
imp 22477 89
all 22478
imp 22479 89
spec 13346 1 13347
spec 17551 21687 22481
mp 126 22482 2250
spec 337 1 2250
spec 336 6 22484
mp 22425 22485 22428
mp 22480 22483 22486
mp 22414 22476 22487
intro 22488
mp 22417 22430 22489
intro 22490
mp 22420 22421 22491
intro 22492
intro 22493
mp 126 2250 2250
intro 22495
intro 22496
mp 351 2250 22497
intro 22498
dne 22499
mp 126 22494 22500
intro 22501
mp 349 2250 2250
intro 22503
intro 22504
mp 351 2250 22505
intro 22506
dne 22507
mp 349 22502 22508
intro 22509
mp 352 2250 2250
intro 22511
intro 22512
mp 354 2250 22513
intro 22514
dne 22515
mp 352 22510 22516
intro 22517
mp 354 2250 16000
intro 22519
dne 22520
mp 307 22518 22521
intro 22522
mp 355 22523 2250
mp 22397 2250 22524
intro 22525
gen 22526
mp 357 2250 22527
intro 22528
dne 22529
intro 22530
gen 22531
mp 22333 22382 22532
gen 22533
mp 360 22316 22534
intro 22535
+ 18075 1
= 22537 69
imp 22538 89
all 22539
imp 22540 89
= 25 18075
imp 22542 89
all 22543
imp 22544 89
= 118 11673
imp 22546 89
all 22547
imp 22548 89
+ 11673 1
= 22550 5
imp 22551 89
all 22552
imp 22553 89
imp 22554 126
imp 22549 22555
spec 17552 1306 17553
spec 22556 59 22557
= 5 1306
spec 3611 1306 3612
= 1 18075
refl 1306
law 22562
subst 22561 1306 5 12684 22563
mp 22559 22560 22564
mp 22545 22558 22565
= 22550 153
imp 22567 89
all 22568
imp 22569 89
imp 307 22570
imp 19631 22571
= 152 1483
imp 22573 89
all 22574
imp 22575 89
imp 113 22576
imp 17592 22577
all 22578
spec 11478 5 11479
spec 22579 51 22580
spec 22572 1 22581
mp 11940 22582 11976
mp 307 22583 2250
mp 22541 22566 22584
intro 22585
gen 22586
gen 22587
mp 338 22536 22588
intro 22589
+ 7498 1
= 22591 11879
imp 22592 89
all 22593
imp 22594 89
= 10734 18
imp 22596 89
all 22597
imp 22598 89
imp 22599 5124
all 22600
spec 171 5 2250
spec 22601 1 22602
spec 169 51 22603
= 174 11879
imp 22605 89
all 22606
imp 22607 89
= 22591 173
imp 22609 89
all 22610
imp 22611 89
+ 7503 1
= 22613 361
imp 22614 89
all 22615
imp 22616 89
= 22613 5
imp 22618 89
all 22619
imp 22620 89
imp 7825 22621
imp 22617 22622
+ 12913 1
= 22624 17
imp 22625 89
all 22626
imp 22627 89
= 22624 5
imp 22629 89
all 22630
imp 22631 89
imp 113 22632
imp 22628 22633
all 22634
spec 130 11879 2250
spec 22635 6 22636
spec 22623 2364 22637
= 11879 6
imp 11882 22621
spec 115 11879 2250
spec 22640 6 22641
subst 22265 6 2371 11902 22267
subst 11882 2371 6 22643 11880
mp 22639 22642 22644
mp 22612 22638 22645
= 7 11879
imp 22647 89
all 22648
imp 22649 89
= 727 173
imp 22651 89
all 22652
imp 22653 89
imp 191 7825
imp 22654 22655
spec 7932 198 7933
spec 22656 2364 22657
mp 178 22658 2250
= 198 2364
imp 20524 191
spec 115 198 2250
spec 22661 2364 22662
subst 20527 2364 294 20526 20538
subst 20524 294 2364 22664 20540
mp 22660 22663 22665
mp 22650 22659 22666
mp 22608 22646 22667
mp 22595 22604 22668
intro 22669
gen 22670
gen 22671
mp 331 22590 22672
intro 22673
= 1485 411
imp 22675 89
all 22676
imp 22677 89
* 117 64
= 22679 69
spec 22676 64 2250
* 132 9578
= 22682 1
* 316 5
* 1483 17
= 22685 9432
refl 22684
law 22687
subst 22686 316 17 2250 22688
= 1 22685
spec 9517 5 12838
subst 22690 22684 22679 22691 22688
subst 22683 22684 69 22689 22692
mp 22680 22681 22693
intro 22694
mp 22678 2250 22695
intro 22696
gen 22697
mp 319 2250 22698
intro 22699
dne 22700
intro 22701
gen 22702
gen 22703
gen 22704
mp 328 22674 22705
intro 22706
+ 11657 1
= 22708 69
imp 22709 89
all 22710
imp 22711 89
= 294 11657
imp 22713 89
all 22714
imp 22715 89
= 22708 5
imp 22717 89
all 22718
imp 22719 89
imp 22720 307
imp 22716 22721
spec 2548 11657 2549
spec 22722 59 22723
= 51 11657
spec 2554 11657 2555
= 1 11657
refl 11657
law 22728
subst 22727 11657 51 11658 22729
mp 22725 22726 22730
mp 22716 22724 22731
= 22708 153
imp 22733 89
all 22734
imp 22735 89
imp 307 22736
imp 555 22737
= 17611 1483
imp 22739 89
all 22740
imp 22741 89
imp 113 22742
imp 422 22743
all 22744
spec 17626 5 17627
spec 22745 51 22746
spec 22738 1 22747
mp 303 22748 2250
mp 307 22749 2250
mp 22712 22732 22750
intro 22751
intro 22752
gen 22753
gen 22754
mp 315 22707 22755
intro 22756
imp 102 298
spec 180 0 2250
spec 22758 1 22759
mp 102 22760 11379
gen 22761
mp 299 22757 22762
intro 22763
= 51 230
imp 22765 89
all 22766
imp 22767 89
imp 22768 89
imp 228 22769
imp 22770 89
= 51 249
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
imp 247 22776
imp 22777 89
s 11843
+ 22779 1
= 22780 263
imp 22781 89
all 22782
imp 22783 89
+ 268 11843
= 51 22785
imp 22786 89
all 22787
imp 22788 89
imp 22789 89
imp 22784 22790
imp 22791 89
imp 22778 22792
imp 241 22793
all 22794
all 22795
imp 22771 89
imp 22796 22797
imp 22798 89
imp 22799 89
imp 22771 22800
imp 22801 89
imp 22802 89
all 22803
imp 22804 89
spec 290 51 2250
s 11657
= 222 22807
imp 22808 89
all 22809
imp 22810 89
* 1 22807
+ 22812 51
= 51 22813
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
imp 22811 22818
imp 22819 89
* 173 51
s 22821
= 7 22822
imp 22823 89
all 22824
imp 22825 89
* 1 22822
+ 22827 5
= 51 22828
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
imp 22826 22833
imp 22834 89
+ 14088 1
* 261 51
s 22837
= 22836 22838
imp 22839 89
all 22840
imp 22841 89
* 1 22838
+ 22843 9434
= 51 22844
imp 22845 89
all 22846
imp 22847 89
imp 22848 89
imp 22842 22849
imp 22850 89
imp 22835 22851
imp 241 22852
all 22853
all 22854
imp 22820 89
imp 22855 22856
imp 22857 89
imp 22858 89
imp 22820 22859
imp 22860 89
spec 22803 51 2250
+ 221 0
= 22863 22807
spec 22809 0 2250
= 22863 1
= 1 22807
= 22807 1
= 22807 198
refl 22807
law 22870
subst 22869 11657 51 11658 22871
subst 22868 221 2362 2389 22872
subst 22867 22807 2362 22873 22871
+ 2362 0
add0 2362
law 22876
= 22863 14346
refl 22863
law 22879
subst 22878 221 2362 2389 22880
subst 22866 22875 2362 22877 22881
subst 22866 2362 22807 22874 22882
mp 22864 22865 22883
intro 22884
mp 22811 2250 22885
* 0 22807
+ 22887 51
= 51 22888
spec 22815 0 2250
= 1 22888
= 22888 1
+ 0 51
spec 3 51 2250
= 22888 2364
= 22887 1
* 0 2362
spec 49 2362 2250
= 22887 48
refl 22887
law 22900
subst 22899 22807 2362 22873 22901
subst 22896 22897 0 22898 22902
refl 22888
law 22904
subst 22895 22887 0 22903 22905
subst 22892 22893 51 22894 22906
subst 22891 22888 51 22907 22905
mp 22889 22890 22908
intro 22909
mp 22817 22886 22910
intro 22911
mp 22820 2250 22912
mp 22855 2250 16089
mp 22820 22914 22912
intro 22915
mp 22858 22913 22916
intro 22917
mp 22861 22862 22918
intro 22919
mp 22805 22806 22920
intro 22921
gen 22922
mp 293 22764 22923
intro 22924
spec 15015 1 15016
mp 113 22926 2250
mp 192 22927 2250
mp 191 7935 22928
mp 209 22929 2250
mp 7924 7925 22930
intro 22931
dne 22932
intro 22933
intro 22934
gen 22935
gen 22936
mp 220 22925 22937
intro 22938
mp 197 22002 2250
spec 910 1 2250
+ 623 5
= 22942 1
= 1 138
refl 140
law 22945
subst 22944 140 17 2250 22946
subst 2178 17 140 22947 8923
= 22942 133
+ 51 7499
+ 117 198
+ 132 6
= 1 22952
= 22952 1
+ 132 2371
= 22955 1
+ 51 10733
= 22957 294
spec 9544 1 9545
refl 12909
law 22960
subst 22958 118 7499 22959 22961
+ 132 294
+ 51 133
= 22963 22964
spec 18457 51 18458
spec 22965 1 22966
subst 22956 12909 22950 22962 22967
= 22952 133
refl 22951
law 22970
subst 22969 198 294 20540 22971
subst 22954 12908 22950 22968 22972
subst 22953 22951 22950 22973 22971
+ 3978 1
+ 4076 5
= 22976 1
+ 4076 1
= 22978 22964
spec 19982 117 19983
spec 22979 1 22980
subst 22977 12909 22950 22962 22981
= 22942 13
refl 727
law 22984
subst 22983 361 3978 14265 22985
subst 22943 22975 22950 22982 22986
subst 22943 22950 22951 22974 22987
subst 22949 198 5 21241 22988
subst 22943 140 17 22948 22989
mp 7818 22941 22990
intro 22991
mp 912 2250 22992
intro 22993
gen 22994
mp 201 22940 22995
intro 22996
dne 22997
mp 7821 2250 22998
intro 22999
= 117 118
subst 23001 0 1 12252 12692
subst 2955 25 5 2250 23002
mp 37 2250 23003
intro 23004
dne 23005
mp 7821 2250 23006
intro 23007
mp 197 23000 23008
intro 23009
dne 23010
mp 7821 2250 23011
intro 23012
gen 23013
mp 112 2250 23014
intro 23015
dne 23016
intro 23017
intro 23018
gen 23019
gen 23020
mp 216 22939 23021
intro 23022
= 8 173
imp 23024 89
all 23025
imp 23026 89
imp 1835 23027
all 23028
imp 211 23029
all 23030
imp 102 89
imp 23032 1423
all 23033
ind 211
mp 102 2250 11379
intro 23036
dne 23037
intro 23038
gen 23039
mp 23034 23035 23040
= 25 361
imp 23042 89
all 23043
imp 23044 89
spec 180 1 2250
spec 179 17 23046
spec 10354 1 2250
= 624 6
imp 23049 89
all 23050
imp 23051 89
imp 697 23052
spec 180 17 2250
spec 23053 1 23054
mp 126 23055 2250
subst 7810 198 5 21241 23056
mp 7821 2250 23057
intro 23058
mp 350 23048 23059
mp 342 23047 23060
subst 22386 198 5 21241 23061
mp 23045 2250 23062
intro 23063
gen 23064
mp 201 22940 23065
intro 23066
dne 23067
mp 23027 2250 23068
intro 23069
spec 102 6 2250
subst 22320 0 1 12252 23071
mp 23027 2250 23072
intro 23073
mp 197 23070 23074
intro 23075
dne 23076
intro 23077
gen 23078
intro 23079
gen 23080
mp 23031 23041 23081
mp 212 23023 23082
intro 23083
= 198 0
imp 23085 89
= 6 198
imp 23087 89
all 23088
imp 23089 89
imp 23086 23090
imp 203 23091
all 23092
imp 14349 89
= 0 198
imp 23095 89
all 23096
imp 23097 89
imp 23094 23098
ind 203
mp 14349 2250 3038
intro 23101
dne 23102
intro 23103
mp 23099 23100 23104
= 198 198
spec 23088 1 2250
refl 198
law 23108
mp 23106 23107 23109
intro 23110
intro 23111
intro 23112
gen 23113
mp 23093 23105 23114
mp 204 23084 23115
intro 23116
mp 191 7935 2250
mp 209 23118 8007
mp 7924 7925 23119
intro 23120
intro 23121
gen 23122
gen 23123
mp 195 23117 23124
intro 23125
nz 1
law 23127
+ 5 198
= 23129 10526
+ 1 6
= 23131 14346
= 6 0
imp 23132 23133
+ 1 173
= 23135 13
= 173 5
imp 23136 23137
all 23138
spec 46 198 2250
spec 23139 0 23140
spec 23134 5 23141
+ 17 6
= 23143 1
subst 20500 5 10526 10532 2250
+ 17 2371
= 23146 1
+ 17 294
= 23148 20509
spec 18306 51 18307
spec 23149 1 23150
subst 23147 19454 20497 20507 23151
= 23143 25
refl 23129
law 23154
subst 23153 198 294 20540 23155
subst 23144 19453 20497 23152 23156
subst 23144 20497 7 20519 23157
subst 23144 7 10526 23145 23158
mp 23130 23142 23159
mp 23085 23128 23160
mp 89 2250 23161
intro 23162
gen 23163
mp 184 2250 23164
intro 23165
dne 23166
intro 23167
gen 23168
mp 187 23126 23169
intro 23170
spec 22652 1 2250
+ 361 5
= 23173 198
subst 10412 25 5 2250 10421
subst 2580 5 25 23175 2582
= 23173 1
+ 51 42
s 25
s 140
= 1 23180
= 23180 1
+ 42 51
+ 9959 51
= 23184 1
+ 1 1805
spec 19455 17 19457
+ 1 7498
+ 5 7503
= 23189 8
refl 23188
law 23191
subst 23190 7498 1805 7502 23192
+ 9959 1
= 23194 18304
spec 22 17 18023
spec 23195 51 23196
subst 23185 23188 23186 23193 23197
subst 23185 23186 23178 23187 23198
s 42
= 1 23184
+ 42 0
s 23202
+ 9959 0
s 23204
= 23205 198
add0 42
law 23207
refl 23203
law 23209
subst 23206 23202 42 23208 23210
addS 42 0
law 23212
subst 23185 23203 23200 23211 23213
refl 23183
law 23215
subst 23201 23183 23200 23214 23216
= 23180 198
refl 23179
law 23219
subst 23218 25 42 9994 23220
subst 23182 23200 23183 23217 23221
subst 23182 23183 23178 23199 23222
subst 23181 23179 23178 23223 23220
+ 3978 5
= 23225 1
+ 51 140
= 23227 294
refl 20509
law 23229
subst 23228 25 42 9994 23230
= 22975 12909
spec 19982 17 19983
spec 23232 1 23233
subst 23226 20509 23178 23231 23234
= 23173 13
refl 174
law 23237
subst 23236 173 1805 7522 23238
subst 23177 20508 23178 23235 23239
subst 23177 23178 23179 23224 23240
subst 23174 25 5 23176 23241
mp 175 23172 23242
intro 23243
mp 22654 2250 23244
intro 23245
gen 23246
mp 112 2250 23247
intro 23248
dne 23249
intro 23250
gen 23251
gen 23252
mp 181 23171 23253
intro 23254
spec 135 1 2250
+ 118 5
= 23257 18
= 10734 118
= 10733 117
imp 23259 23260
= 15560 8
= 10375 5
imp 23262 23263
all 23264
spec 40 118 2250
spec 23265 17 23266
spec 23261 5 23267
+ 10733 17
= 23269 1
+ 1 9959
+ 138 5
= 1 23272
= 23272 1
+ 1456 5
= 23275 1
+ 5 7499
spec 32 117 18322
+ 17 10733
= 23279 25
refl 18304
law 23281
subst 23280 118 7499 22959 23282
+ 1456 1
+ 17 133
= 23284 23285
spec 17982 117 17983
spec 23286 1 23287
subst 23276 18304 23277 23283 23288
subst 23276 23277 23271 23278 23289
= 23272 13
refl 164
law 23292
subst 23291 140 9959 10279 23293
subst 23274 23194 23271 23290 23294
subst 23273 164 23271 23295 23293
+ 7499 5
+ 5 132
+ 23298 17
= 23299 1
+ 1 140
+ 5 138
= 23302 8
refl 23301
law 23304
subst 23303 140 9959 10279 23305
+ 23298 1
= 23307 10717
spec 22 117 18023
spec 23308 5 23309
subst 23300 23301 23271 23306 23310
= 23269 42
refl 23257
law 23313
subst 23312 118 7499 22959 23314
subst 23270 23297 23271 23311 23315
subst 23270 23271 164 23296 23316
subst 23270 164 18 2250 23317
mp 23258 23268 23318
mp 119 23256 23319
intro 23320
mp 137 2250 23321
intro 23322
gen 23323
mp 167 2250 23324
intro 23325
dne 23326
intro 23327
gen 23328
gen 23329
gen 23330
mp 172 23255 23331
intro 23332
= 14160 151
imp 23334 89
all 23335
imp 23336 89
= 14172 1140
imp 23338 89
all 23339
imp 23340 89
+ 9434 1485
+ 1140 23342
= 23343 151
spec 23339 23342 2250
+ 1593 64
+ 1857 23346
= 23347 1047
= 1 17872
refl 537
law 23350
subst 23349 537 132 2250 23351
subst 2336 132 537 23352 16846
* 17872 5
+ 1593 23354
+ 1857 23355
* 17872 1
= 23356 23357
= 1 10733
refl 118
law 23360
subst 23359 118 17 2250 23361
subst 2178 17 118 23362 8923
= 23356 1
+ 9434 859
+ 7332 23365
+ 64 23366
* 537 118
* 17872 10733
= 1 23369
= 23369 1
+ 5 257
* 23372 7499
+ 17 574
* 23374 23298
= 23375 1
+ 64 9434
+ 7332 859
+ 23377 23378
+ 9578 1593
+ 926 9386
+ 23380 23381
= 23382 1
+ 9434 23378
+ 64 23384
+ 1593 23381
+ 9578 23386
= 23387 18695
+ 1593 9528
+ 926 14076
= 23389 23390
spec 20941 7332 20942
spec 23391 859 23392
refl 23385
law 23394
subst 23388 23384 23366 23393 23395
+ 23380 1
+ 9578 14076
= 23397 23398
spec 18801 9434 18802
spec 23399 23378 23400
subst 23383 23385 23367 23396 23401
* 5 7499
* 257 7499
+ 23403 23404
* 17 23298
* 574 23298
+ 23406 23407
= 23408 1
+ 23377 23404
+ 23380 23407
= 23411 23397
= 23407 1
+ 1460 1140
+ 1609 1857
= 23415 1
+ 7332 1140
+ 926 1857
= 23418 9528
spec 9440 117 9441
refl 23417
law 23421
subst 23419 1140 859 23420 23422
+ 1 1857
= 23415 23424
refl 23414
law 23426
subst 23425 1460 7332 9456 23427
subst 23416 23417 23378 23423 23428
spec 11328 1 11329
spec 7489 117 23430
subst 23413 23414 23378 23429 23431
refl 23410
law 23433
subst 23412 23404 23378 23432 23434
+ 1 23407
= 23408 23436
= 23406 1
+ 59 9434
+ 69 1593
= 23440 14077
refl 23439
law 23442
subst 23441 59 64 20027 23443
spec 18089 1 18090
spec 72 117 23445
subst 23438 23439 23377 23444 23446
refl 23405
law 23448
subst 23437 23403 23377 23447 23449
subst 23409 23410 23379 23435 23450
* 23374 1
+ 70 1611
= 23452 23453
* 140 1
+ 316 59
= 23455 23456
all 23457
spec 80 5 2250
spec 23458 257 23459
spec 23454 7499 23460
subst 23376 23405 23379 23451 23461
subst 23376 23379 23367 23402 23462
* 23372 118
* 23374 10733
= 23465 23452
refl 23464
law 23467
subst 23466 118 7499 22959 23468
* 1 10733
= 23369 23470
spec 10063 5 10064
refl 23368
law 23473
subst 23471 537 23372 23472 23474
subst 23371 23464 23373 23469 23475
subst 23371 23373 23367 23463 23476
subst 23370 23368 23367 23477 23474
+ 7332 9434
+ 64 23479
+ 859 23480
+ 926 1593
+ 9578 23482
+ 9386 23483
= 23484 1
+ 859 23479
+ 64 23486
+ 9386 23482
+ 9578 23488
= 23489 18695
= 23488 1
+ 859 9434
+ 7332 23492
+ 9386 1593
+ 926 23494
= 23495 9528
+ 9386 1
+ 1 9386
= 23497 23498
spec 15 859 2250
spec 23499 9434 23500
refl 23493
law 23502
subst 23496 23492 23365 23501 23503
+ 9386 9528
+ 926 23497
= 23505 23506
+ 14494 8
+ 14494 1
+ 5 23509
= 23508 23510
all 23511
spec 34 859 2250
spec 23512 7332 23513
spec 23507 9434 23514
subst 23491 23493 23366 23504 23515
refl 23487
law 23517
subst 23490 23486 23366 23516 23518
+ 9386 18695
+ 9578 23497
= 23520 23521
spec 23512 64 23513
spec 23522 23479 23523
subst 23485 23487 23367 23519 23524
* 537 1
+ 9434 23526
+ 859 23527
+ 9386 23355
= 23529 23497
= 23355 1
+ 64 7332
+ 9434 23532
+ 9578 926
+ 1593 23534
= 23535 1
+ 9434 7332
+ 64 23537
+ 1593 926
+ 9578 23539
= 23540 18695
spec 14078 7332 14079
refl 23538
law 23543
subst 23541 23537 23479 23542 23544
+ 1593 18695
= 23546 23398
spec 20941 64 20942
spec 23547 7332 23548
subst 23536 23538 23480 23545 23549
= 23355 14076
= 23354 1
* 23372 1
* 23374 5
= 23554 1
+ 59 1460
+ 69 1609
= 23557 1
+ 64 1460
+ 9578 1609
= 23560 18695
refl 23559
law 23562
subst 23561 1460 7332 9456 23563
= 23557 11297
refl 23556
law 23566
subst 23565 59 64 20027 23567
subst 23558 23559 23532 23564 23568
spec 23454 1 23460
subst 23555 23556 23532 23569 23570
= 23354 64
refl 23526
law 23573
subst 23572 537 23372 23472 23574
subst 23552 23553 23532 23571 23575
refl 23527
law 23577
subst 23551 23526 23532 23576 23578
subst 23531 23533 23480 23550 23579
refl 23528
law 23581
subst 23530 23527 23480 23580 23582
+ 1 23355
= 23356 23584
+ 1140 23527
refl 23586
law 23587
subst 23585 1140 859 23420 23588
subst 23364 23528 23481 23583 23589
subst 23364 23481 23367 23525 23590
subst 23364 23367 23368 23478 23591
subst 23358 118 17 23363 23592
subst 23348 537 132 23353 23593
mp 23344 23345 23594
intro 23595
mp 23341 2250 23596
intro 23597
gen 23598
mp 121 2250 23599
intro 23600
dne 23601
mp 23337 2250 23602
intro 23603
gen 23604
mp 136 2250 23605
intro 23606
dne 23607
intro 23608
intro 23609
gen 23610
gen 23611
gen 23612
gen 23613
mp 163 23333 23614
intro 23615
+ 1684 1
= 23617 138
imp 23618 89
all 23619
imp 23620 89
+ 1143 1
= 23622 1684
imp 23623 89
all 23624
imp 23625 89
+ 1684 8
= 23627 138
spec 23624 8 2250
+ 1143 18
= 23630 7499
+ 17872 1
= 23630 23632
= 23630 1
+ 5 10669
+ 1 23635
+ 537 118
+ 17872 10733
= 1 23638
= 23638 1
+ 23372 7499
+ 23374 23298
= 23642 1
+ 1 10669
+ 5 23644
spec 32 10669 18322
+ 257 7499
+ 5 23647
+ 574 23298
+ 17 23649
= 23650 25
= 23649 1
+ 1 1684
+ 5 1143
= 23654 8
spec 10063 117 10064
refl 23653
law 23657
subst 23655 1684 10669 23656 23658
+ 581 8
+ 5 1687
= 23660 23661
all 23662
spec 34 257 2250
spec 23663 1 23664
spec 9950 117 23665
subst 23652 23653 23644 23659 23666
refl 23648
law 23668
subst 23651 23647 23644 23667 23669
+ 23374 1
+ 17 1679
= 23671 23672
spec 17982 257 17983
spec 23673 7499 23674
subst 23643 23648 23645 23670 23675
subst 23643 23645 23636 23646 23676
+ 23372 118
+ 23374 10733
= 23679 23671
refl 23678
law 23681
subst 23680 118 7499 22959 23682
+ 1 10733
= 23638 23684
refl 23637
law 23686
subst 23685 537 23372 23472 23687
subst 23640 23678 23641 23683 23688
subst 23640 23641 23636 23677 23689
subst 23639 23637 23636 23690 23687
+ 10669 13
+ 10680 10987
= 23693 1
+ 1 23372
+ 117 23695
+ 5 23374
+ 132 23697
= 23698 1
+ 117 23372
+ 1 23700
+ 132 23374
+ 5 23702
= 23703 8
+ 132 25
= 23705 23285
spec 18457 5 18458
spec 23706 257 23707
refl 23701
law 23709
subst 23704 23700 23635 23708 23710
spec 10718 23372 18465
subst 23699 23701 23636 23711 23712
+ 257 13
+ 117 23714
+ 574 10987
+ 132 23716
= 23717 133
= 23716 1
+ 1 537
+ 5 17872
= 23721 8
refl 23720
law 23723
subst 23722 537 23372 23472 23724
spec 9950 5 23665
subst 23719 23720 23695 23725 23726
refl 23715
law 23728
subst 23718 23714 23695 23727 23729
+ 10680 1
+ 132 1679
= 23731 23732
= 11054 18454
all 23734
spec 23 117 2250
spec 23735 257 23736
spec 23733 13 23737
subst 23694 23715 23696 23730 23738
subst 23694 23696 23636 23713 23739
+ 10669 8
+ 10680 18
= 23742 23731
refl 23741
law 23744
subst 23743 8 13 8610 23745
+ 1 18
= 23630 23747
refl 23627
law 23749
subst 23748 1684 10669 23656 23750
subst 23634 23741 23692 23746 23751
subst 23634 23692 23636 23740 23752
subst 23634 23636 23637 23691 23753
subst 23633 118 17 23363 23754
subst 23631 537 132 23353 23755
mp 23628 23629 23756
intro 23757
mp 23626 2250 23758
intro 23759
gen 23760
mp 121 2250 23761
intro 23762
dne 23763
mp 23621 2250 23764
intro 23765
gen 23766
mp 136 2250 23767
intro 23768
dne 23769
intro 23770
intro 23771
gen 23772
gen 23773
gen 23774
gen 23775
mp 150 23616 23776
intro 23777
= 10716 17
spec 11468 8 2250
+ 257 18
= 23781 1
= 23781 13
= 1 10375
subst 23784 10733 117 2250 15681
subst 2302 117 10733 23785 8911
+ 1 23298
+ 10375 5
= 1 23788
= 23788 1
+ 15848 5
= 23791 1
+ 5 9543
spec 32 132 18322
+ 17 537
= 23795 25
spec 7460 1 7461
refl 10717
law 23798
subst 23796 133 9543 23797 23799
+ 15848 1
+ 17 1808
= 23801 23802
spec 17982 132 17983
spec 23803 1 23804
subst 23792 10717 23793 23800 23805
subst 23792 23793 23787 23794 23806
= 23788 13
spec 7460 5 7461
refl 10734
law 23810
subst 23808 10733 23298 23809 23811
subst 23790 23307 23787 23807 23812
subst 23789 10734 23787 23813 23811
+ 132 13
+ 257 10987
= 23816 1
+ 5 10375
= 23818 8
refl 23684
law 23820
subst 23819 10733 23298 23809 23821
spec 9951 1 9952
spec 18456 5 23823
subst 23817 23684 23787 23822 23824
= 23781 1808
refl 10716
law 23827
subst 23826 8 13 8610 23828
subst 23782 23815 23787 23825 23829
subst 23782 23787 10734 23814 23830
subst 23783 10733 117 23786 23831
subst 23782 118 17 23363 23832
mp 23779 23780 23833
intro 23834
mp 11470 2250 23835
intro 23836
gen 23837
mp 121 2250 23838
intro 23839
dne 23840
mp 5124 2250 23841
intro 23842
gen 23843
mp 121 2250 23844
intro 23845
dne 23846
intro 23847
intro 23848
gen 23849
gen 23850
gen 23851
mp 131 23778 23852
intro 23853
spec 111 0 2250
= 7506 1
subst 23856 5 1 2250 10529
mp 14355 23855 23857
intro 23858
intro 23859
gen 23860
gen 23861
mp 116 23854 23862
intro 23863
= 2364 198
spec 105 51 2250
= 1 6
subst 23867 198 294 20540 23109
subst 20528 294 198 23868 20526
mp 23865 23866 23869
intro 23870
gen 23871
mp 108 23864 23872
intro 23873
spec 100 1 2250
spec 3 1 2250
mp 3 23875 23876
intro 23877
gen 23878
mp 103 23874 23879
intro 23880
= 14346 1
spec 95 0 2250
mp 23882 23883 14360
intro 23884
gen 23885
mp 98 23881 23886
intro 23887
= 8598 0
spec 90 0 2250
mp 23889 23890 8633
intro 23891
gen 23892
mp 93 23888 23893
intro 23894
* 69 198
* 5 198
* 17 23897
= 23896 23898
imp 84 23899
all 23900
* 59 0
* 5 8598
= 23902 23903
ind 84
* 69 0
= 23906 1
= 7235 70
= 1 1273
refl 8598
law 23910
subst 23909 8598 0 8633 23911
refl 1273
law 23913
subst 23908 0 8598 23912 23914
= 1 7235
mul0 5
law 23917
subst 23916 1273 0 23918 23914
subst 2921 1273 23903 23915 23919
mul0 59
law 23921
subst 23907 0 23903 23920 23922
mp 23904 23905 23923
* 411 6
= 23925 1
+ 82 69
* 411 5
+ 23928 411
= 23929 1
+ 83 69
+ 21163 411
= 23932 1
+ 59 5
* 17 23934
+ 69 17
* 117 23936
= 23937 316
* 17 6
= 1 23939
mulS 5 1
law 23941
refl 23897
law 23943
subst 23940 23897 23934 23942 23944
refl 23935
law 23946
subst 23938 23934 23897 23945 23947
= 1 23937
+ 69 1
* 117 23950
+ 21163 316
= 23951 23952
spec 9535 59 9536
spec 23953 5 23954
subst 23949 23935 23931 23955 23947
subst 23933 23935 23898 23948 23956
= 23929 20310
refl 23927
law 23959
subst 23958 82 83 2250 23960
subst 23930 23931 23898 23957 23961
mulS 69 1
law 23963
subst 23926 23927 23898 23962 23964
intro 23965
gen 23966
mp 23901 23924 23967
gen 23968
gen 23969
mp 87 23895 23970
intro 23971
* 1515 5
= 23973 1
* 1 18
* 5 1515
= 23976 1
+ 9432 64
+ 9434 9578
= 23979 1
+ 70 64
+ 153 9578
= 23982 13325
spec 66 1 2250
spec 65 5 23984
refl 23981
law 23986
subst 23983 64 59 23985 23987
+ 1 9578
= 23979 23989
spec 65 17 23984
refl 23978
law 23992
subst 23990 9432 70 23991 23993
subst 23980 23981 77 23988 23994
* 5 118
+ 9434 59
= 23996 23997
spec 73 17 18125
spec 23998 5 23999
subst 23977 23978 77 23995 24000
* 1515 1
* 1 1515
= 24002 24003
spec 66 18 2250
spec 24004 1 24005
subst 23974 23975 77 24001 24006
gen 24007
gen 24008
gen 24009
mp 81 23972 24010
intro 24011
* 17 23129
* 17 198
+ 69 24014
= 24013 24015
imp 72 24016
all 24017
* 5 14346
+ 59 1273
= 24019 24020
ind 72
* 17 10526
= 24023 1
= 69 1
+ 59 0
+ 69 0
= 24027 23950
refl 24026
law 24029
subst 24028 0 1273 23919 24030
= 1 24027
add0 59
law 24033
subst 24032 24026 59 24034 24030
subst 24025 24026 24020 24031 24035
= 24023 70
refl 24019
law 24038
subst 24037 14346 1 14360 24039
subst 24024 59 24020 24036 24040
mp 24021 24022 24041
* 117 23143
= 24043 1
* 17 9
s 18
* 117 24046
= 24047 1
+ 68 17
* 117 18
+ 24050 117
= 24051 1
+ 71 17
+ 411 153
+ 24054 117
= 24055 1
+ 70 17
+ 69 24057
+ 153 117
+ 411 24059
+ 411 1
= 24060 24061
* 117 6
= 1 24063
mulS 17 1
law 24065
refl 24014
law 24067
subst 24064 24014 24057 24066 24068
refl 24058
law 24070
subst 24062 24057 24014 24069 24071
+ 24054 1
+ 411 13325
= 24073 24074
+ 7542 5
+ 24076 1
+ 7542 8
= 24077 24078
all 24079
spec 23 69 2250
spec 24080 70 24081
spec 24075 17 24082
subst 24056 24058 24015 24072 24083
= 24051 7499
refl 24049
law 24086
subst 24085 68 71 2250 24087
subst 24052 24053 24015 24084 24088
mulS 17 8
law 24090
subst 24048 24049 24015 24089 24091
= 24043 316
addS 5 1
law 24094
refl 24013
law 24096
subst 24093 23129 9 24095 24097
subst 24044 24045 24015 24092 24098
intro 24099
gen 24100
mp 24018 24042 24101
gen 24102
gen 24103
mp 75 24012 24104
intro 24105
= 23897 22023
imp 65 24107
all 24108
= 8598 48
ind 65
= 1273 1
subst 4927 48 0 4925 4929
subst 24112 0 48 24113 8633
mp 24110 24111 24114
= 23939 1
= 23936 1
+ 64 5
* 6 17
= 1 24119
spec 62 1 2250
spec 61 5 24121
refl 22023
law 24123
subst 24120 22023 24118 24122 24124
= 23936 42
refl 23934
law 24127
subst 24126 59 64 2250 24128
subst 24117 24118 22023 24125 24129
subst 24116 23934 22023 24130 23942
intro 24131
gen 24132
mp 24109 24115 24133
gen 24134
mp 67 24106 24135
intro 24136
* 6 198
+ 23897 198
= 24138 24139
imp 61 24140
all 24141
+ 8598 0
= 22146 24143
ind 61
= 22150 1
+ 1273 0
= 1 24147
add0 8598
law 24149
refl 24143
law 24151
subst 24148 24143 8598 24150 24152
subst 2921 8598 24143 24153 23912
subst 24146 0 24143 24154 22154
mp 24144 24145 24155
* 173 6
= 24157 1
+ 20748 173
= 24159 1
+ 60 6
+ 69 5
+ 24162 173
= 24163 1
+ 60 5
s 24165
+ 24162 17
s 24167
= 24168 1
+ 23934 1
s 24170
+ 23936 5
s 24172
= 24173 1
+ 23934 198
+ 23936 6
= 24176 23131
refl 24175
law 24178
subst 24177 23934 23897 23945 24179
= 1 24176
addS 23934 1
law 24182
subst 24181 24175 24171 24183 24179
subst 24174 24175 24139 24180 24184
= 24168 198
+ 24162 1
+ 23950 5
= 24187 24188
+ 507 1
+ 24061 5
= 24190 24191
all 24192
spec 29 59 2250
spec 24193 1 24194
spec 24189 5 24195
refl 24166
law 24197
subst 24186 24165 24170 24196 24198
subst 24169 24171 24139 24185 24199
addS 60 5
law 24201
subst 24164 24166 24139 24200 24202
= 24159 23135
subst 24204 58 60 2250 22274
subst 24160 24161 24139 24203 24205
mulS 6 1
law 24207
subst 24158 22272 24139 24206 24208
intro 24209
gen 24210
mp 24142 24156 24211
gen 24212
mp 63 24137 24213
intro 24214
* 51 198
= 24216 198
imp 56 24217
all 24218
* 51 0
= 24220 0
ind 56
mul0 51
law 24223
mp 24221 24222 24224
* 51 6
= 24226 1
+ 55 51
+ 223 51
= 24229 1
+ 55 0
s 24231
+ 223 0
s 24233
= 24234 1
s 55
= 224 198
refl 24236
law 24238
subst 24237 55 1 2250 24239
= 24234 198
add0 55
law 24242
refl 24232
law 24244
subst 24241 24231 55 24243 24245
subst 24235 24236 198 24240 24246
addS 55 0
law 24248
subst 24230 24232 198 24247 24249
mulS 51 1
law 24251
subst 24227 24228 198 24250 24252
intro 24253
gen 24254
mp 24219 24225 24255
mp 57 24215 24256
intro 24257
= 1306 1
+ 8598 1
+ 1273 5
= 24261 1
= 24261 13
refl 24260
law 24264
subst 24263 8598 0 8633 24265
subst 24262 2 1 23876 24266
mulS 1 0
law 24268
subst 24259 24260 1 24267 24269
gen 24270
mp 54 24258 24271
intro 24272
* 0 198
= 24274 0
imp 49 24275
all 24276
* 0 0
= 24278 0
ind 49
mul0 0
law 24281
mp 24279 24280 24282
* 0 6
= 24284 1
+ 48 0
+ 4926 0
= 24287 1
add0 48
law 24289
subst 24288 48 0 2250 24290
mulS 0 1
law 24292
subst 24285 24286 0 24291 24293
intro 24294
gen 24295
mp 24277 24283 24296
mp 50 24273 24297
intro 24298
= 118 25
imp 24300 1839
= 133 8
= 132 5
imp 24302 24303
all 24304
spec 40 17 2250
spec 24305 5 24306
spec 24301 1 24307
= 140 1
= 9959 1
spec 14 5 20525
subst 24310 13 8 24311 2250
subst 24309 42 8 24312 9994
mp 36 24308 24313
intro 24314
gen 24315
gen 24316
gen 24317
mp 47 24299 24318
intro 24319
+ 17 198
= 24321 23129
imp 24322 37
imp 38 24323
all 24324
= 10526 14346
imp 24326 109
ind 38
subst 23856 14346 1 14360 2250
subst 2373 10526 1 24329 10532
intro 24330
mp 24327 24328 24331
= 23179 9
inj 25 8
law 24334
+ 117 6
= 24336 1
subst 24337 23129 9 24095 2250
= 1 24336
addS 17 1
law 24340
refl 24321
law 24342
subst 24339 24321 23179 24341 24343
subst 23182 24321 9 24338 24344
mp 24333 24335 24345
mp 36 2250 24346
intro 24347
intro 24348
gen 24349
mp 24325 24332 24350
gen 24351
gen 24352
mp 41 24320 24353
intro 24354
+ 117 18
= 24356 1
+ 1515 5
= 24358 1
+ 10987 1
+ 1459 1
= 24361 18722
spec 17982 17 17983
spec 24362 1 24363
= 24358 13
spec 7500 5 7501
refl 19
law 24367
subst 24365 18 10987 24366 24368
subst 24359 24360 31 24364 24369
= 1 24358
+ 1515 1
= 24372 18721
spec 10736 5 10737
spec 24373 1 24374
subst 24371 19 20 24375 24368
subst 24357 19 31 24370 24376
gen 24377
gen 24378
gen 24379
mp 35 24355 24380
intro 24381
+ 17 13
+ 140 17
= 1 24384
spec 10736 1 10737
spec 17981 5 24386
refl 26
law 24388
subst 24385 26 24383 24387 24389
= 24356 118
refl 20
law 24392
subst 24391 8 13 8610 24393
subst 24357 24383 26 24390 24394
subst 24359 20 26 24395 24375
gen 24396
gen 24397
gen 24398
mp 30 24382 24399
intro 24400
+ 18 198
+ 17 23129
= 24402 24403
imp 21 24404
all 24405
+ 8 0
+ 5 14346
= 24407 24408
ind 21
+ 18 0
= 24411 1
= 18 25
= 1 10526
refl 14346
law 24415
subst 24414 14346 1 14360 24416
subst 24413 1 14346 24417 8628
add0 8
law 24419
subst 24412 8 24408 24418 24420
mp 24409 24410 24421
+ 1515 6
= 24423 1
s 19
s 24358
= 24426 1
s 20
s 24356
= 24429 1
+ 17 9
+ 117 24046
= 24432 118
= 1 23143
subst 24434 23129 9 24095 23155
refl 24431
law 24436
subst 24433 9 23129 24435 24437
= 1 24432
addS 17 8
law 24440
subst 24439 24431 24428 24441 24437
subst 24430 24431 24403 24438 24442
= 24426 198
refl 24425
law 24445
subst 24444 19 20 2250 24446
subst 24427 24428 24403 24443 24447
addS 18 1
law 24449
subst 24424 24425 24403 24448 24450
intro 24451
gen 24452
mp 24406 24422 24453
gen 24454
gen 24455
mp 24 24401 24456
intro 24457
= 23129 20492
imp 14 24459
all 24460
= 14346 2
ind 14
= 1 11048
refl 2
law 24465
subst 24464 2 1 23876 24466
subst 14355 1 2 24467 14360
mp 24462 24463 24468
= 24046 1
s 13
= 1 20495
spec 11 1 2250
spec 10 5 24473
subst 24472 20492 24471 24474 20542
= 24046 198
refl 9
law 24477
subst 24476 8 13 2250 24478
subst 24470 24471 20492 24475 24479
subst 23144 9 20492 24480 24095
intro 24481
gen 24482
mp 24461 24469 24483
gen 24484
mp 16 24458 24485
intro 24486
+ 6 198
s 23129
= 24488 24489
imp 10 24490
all 24491
+ 198 0
= 24493 20529
ind 10
+ 6 0
= 24496 1
subst 23087 1 14346 24417 23109
add0 198
law 24499
subst 24497 198 20529 24498 24500
mp 24494 24495 24501
+ 173 6
= 24503 1
s 7
s 20498
= 24506 1
s 9
s 24046
= 24509 198
refl 24508
law 24511
subst 24510 9 23129 24435 24512
= 24506 198
refl 24505
law 24515
subst 24514 7 9 2250 24516
subst 24507 24508 24489 24513 24517
addS 6 1
law 24519
subst 24504 24505 24489 24518 24520
intro 24521
gen 24522
mp 24492 24502 24523
gen 24524
mp 12 24487 24525
intro 24526
+ 0 198
= 24528 198
imp 3 24529
all 24530
+ 0 0
= 24532 0
ind 3
add0 0
law 24535
mp 24533 24534 24536
+ 0 6
= 24538 1
s 2
s 11048
= 24541 198
refl 24540
law 24543
subst 24542 2 1 2250 24544
addS 0 1
law 24546
subst 24539 24540 198 24545 24547
intro 24548
gen 24549
mp 24531 24537 24550
mp 4 24527 24551"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 = (Nat.succ 0)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (((Nat.succ 0) + n3) = n2)) → ((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → (n3 = 0))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((n0 = (Nat.succ (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (n2 = 0))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))))))))))) :=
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
