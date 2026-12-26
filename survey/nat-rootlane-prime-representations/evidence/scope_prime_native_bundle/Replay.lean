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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
= 3 0
imp 26 7
v n3
* 28 3
* 12 5
= 29 30
imp 31 7
all 32
imp 33 7
= 29 12
imp 35 7
all 36
imp 37 7
imp 38 7
= 29 5
imp 40 7
all 41
imp 42 7
imp 39 43
imp 34 44
all 45
all 46
imp 47 7
imp 18 48
imp 49 7
imp 50 7
imp 27 51
imp 52 7
imp 25 53
imp 53 25
imp 55 7
imp 54 56
imp 57 7
all 58
= 12 11
= 5 1
imp 61 7
imp 62 17
imp 60 63
all 64
all 65
imp 66 7
imp 18 67
imp 68 7
imp 25 69
imp 69 25
imp 71 7
imp 70 72
imp 73 7
all 74
imp 75 7
imp 59 76
imp 77 7"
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
imp 231 89
all 246
imp 247 89
imp 248 206
all 249
= 59 17
imp 251 89
all 252
imp 253 89
imp 254 254
imp 102 255
all 256
imp 257 89
imp 92 258
imp 259 89
imp 260 89
imp 102 261
imp 262 89
all 263
+ 51 1
= 265 5
imp 266 89
all 267
imp 268 89
imp 269 212
all 270
= 265 6
imp 272 89
all 273
imp 274 89
all 275
s 127
= 7 277
imp 278 89
all 279
imp 280 89
* 277 1
+ 282 5
= 283 17
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
imp 290 89
all 291
imp 292 89
all 293
all 294
= 7 127
imp 296 89
all 297
imp 298 89
+ 69 1
= 300 127
imp 301 89
imp 299 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
imp 269 310
all 311
all 312
= 17 0
= 1 127
imp 314 315
= 265 127
imp 317 89
all 318
imp 319 89
* 127 1
+ 321 5
= 322 142
imp 323 89
all 324
imp 325 89
imp 326 89
imp 299 327
imp 328 89
imp 320 329
imp 330 89
imp 316 331
imp 332 89
imp 304 333
all 334
all 335
all 336
all 337
= 5 0
= 1 17
imp 339 340
= 265 17
imp 342 89
all 343
imp 344 89
= 7 17
imp 346 89
all 347
imp 348 89
+ 70 5
= 350 127
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 345 357
imp 358 89
imp 341 359
imp 360 89
imp 361 89
all 362
imp 363 89
all 364
all 365
imp 188 123
all 367
all 368
= 59 127
imp 370 89
all 371
imp 372 89
= 59 142
imp 374 89
all 375
imp 376 89
imp 373 254
imp 377 378
all 379
imp 380 89
imp 254 381
imp 382 89
imp 383 89
imp 373 384
imp 385 89
imp 377 254
imp 373 387
all 388
imp 389 89
imp 373 390
imp 391 89
imp 392 89
imp 254 393
imp 394 89
imp 386 395
all 396
all 397
all 398
= 321 17
imp 400 89
all 401
imp 402 89
= 321 18
imp 404 89
all 405
imp 406 89
= 321 5
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
all 415
imp 407 403
imp 411 417
all 418
all 419
all 420
+ 17 163
+ 0 321
= 422 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 70 5
imp 431 89
all 432
imp 433 89
imp 430 434
all 435
all 436
v n5
* 438 5
+ 142 439
* 438 1
+ 127 441
= 440 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
+ 127 439
+ 17 441
= 450 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
= 440 451
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 458 465
imp 449 466
all 467
all 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
= 474 127
imp 496 89
all 497
imp 498 89
imp 482 458
imp 499 500
all 501
all 502
all 503
all 504
imp 434 430
all 506
all 507
= 59 438
imp 509 89
all 510
imp 511 89
imp 512 254
imp 377 513
all 514
imp 515 89
imp 377 516
imp 517 89
imp 518 89
imp 373 519
imp 520 89
imp 373 513
all 522
imp 523 89
imp 377 524
imp 525 89
imp 526 89
imp 254 527
imp 528 89
imp 521 529
imp 449 530
all 531
all 532
all 533
all 534
imp 314 339
= 7 142
imp 537 89
all 538
imp 539 89
* 127 17
+ 541 1
= 542 142
imp 543 89
imp 540 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 320 549
imp 550 89
imp 536 551
imp 552 89
imp 304 553
all 554
all 555
all 556
all 557
imp 339 206
imp 345 307
imp 560 89
imp 559 561
imp 562 89
imp 563 89
all 564
imp 565 89
all 566
all 567
imp 215 349
all 569
all 570
s 142
+ 572 1
s 438
= 573 574
imp 575 89
all 576
imp 577 89
* 572 5
+ 579 127
= 580 438
* 572 1
+ 582 17
= 583 438
imp 584 219
imp 581 585
imp 578 586
all 587
all 588
all 589
all 590
all 591
all 592
+ 277 1
= 594 438
imp 595 89
all 596
imp 597 89
* 142 127
+ 599 17
= 600 438
imp 601 89
imp 598 602
imp 603 89
= 7 438
imp 605 89
all 606
imp 607 89
+ 472 1
= 609 438
imp 610 89
imp 608 611
imp 612 89
= 127 5
= 17 1
imp 615 89
imp 614 616
imp 617 89
imp 613 618
imp 604 619
all 620
all 621
all 622
all 623
all 624
all 625
imp 333 304
imp 553 627
imp 320 628
all 629
all 630
all 631
all 632
imp 333 301
imp 553 634
all 635
all 636
all 637
all 638
+ 142 321
= 422 640
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 361 647
all 648
all 649
all 650
= 127 0
= 5 17
imp 652 653
= 265 142
imp 655 89
all 656
imp 657 89
= 184 142
imp 659 89
all 660
imp 661 89
+ 474 17
= 663 127
imp 664 89
all 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 658 670
imp 671 89
imp 654 672
imp 673 89
imp 512 387
all 675
imp 676 89
imp 373 677
imp 678 89
imp 679 89
imp 377 680
imp 681 89
imp 529 682
imp 674 683
all 684
all 685
all 686
all 687
= 25 127
imp 689 89
all 690
imp 691 89
imp 386 89
all 693
imp 694 89
imp 692 695
all 696
all 697
all 698
all 695
all 700
imp 434 411
imp 403 702
all 703
all 704
all 705
* 541 1
= 707 163
imp 708 89
all 709
imp 710 89
imp 434 711
all 712
all 713
all 714
imp 314 89
imp 711 434
imp 716 717
all 718
all 719
all 720
= 321 438
imp 722 89
all 723
imp 724 89
= 321 142
imp 726 89
all 727
imp 728 89
v n6
= 59 730
imp 731 89
all 732
imp 733 89
imp 512 377
imp 734 735
all 736
imp 737 89
imp 729 738
imp 739 89
imp 740 89
imp 725 741
imp 742 89
* 17 438
= 59 744
imp 745 89
all 746
imp 747 89
* 17 142
= 59 749
imp 750 89
all 751
imp 752 89
* 17 127
= 59 754
imp 755 89
all 756
imp 757 89
imp 753 758
imp 748 759
imp 743 760
all 761
all 762
all 763
all 764
all 765
imp 119 434
all 767
all 768
= 1 51
imp 254 770
imp 373 771
all 772
= 55 17
imp 774 89
all 775
imp 776 89
= 59 51
imp 778 89
all 779
imp 780 89
imp 254 781
imp 373 782
all 783
imp 784 89
imp 97 785
imp 786 89
imp 787 89
imp 777 788
imp 789 89
imp 773 790
all 791
all 792
= 321 69
imp 794 89
all 795
imp 796 89
imp 403 797
all 798
all 799
all 800
imp 373 770
imp 254 802
all 803
= 59 541
imp 805 89
all 806
imp 807 89
imp 808 373
imp 373 808
imp 810 89
imp 809 811
imp 812 89
imp 804 813
all 814
all 815
all 816
imp 377 770
imp 254 818
all 819
imp 808 254
imp 254 808
imp 822 89
imp 821 823
imp 824 89
imp 820 825
all 826
all 827
all 828
s 51
+ 830 1
= 831 127
imp 832 89
all 833
imp 834 89
imp 770 89
imp 836 315
imp 377 837
all 838
imp 839 89
imp 835 840
imp 841 89
imp 403 89
imp 843 411
imp 797 844
imp 844 797
imp 846 89
imp 845 847
imp 848 89
imp 842 849
all 850
all 851
all 852
= 25 69
imp 854 89
all 855
imp 856 89
imp 269 857
all 858
all 859
imp 207 123
imp 434 861
all 862
all 863
= 48 5
imp 865 89
all 866
imp 867 89
imp 868 206
all 869
imp 254 119
imp 434 871
all 872
all 873
imp 781 770
all 875
= 831 5
imp 877 89
all 878
imp 879 89
= 1 5
imp 836 881
imp 254 882
all 883
imp 884 89
imp 880 885
imp 886 89
all 845
all 888
imp 889 89
imp 836 890
imp 891 89
imp 892 89
imp 207 893
imp 894 89
imp 887 895
imp 895 887
imp 897 89
imp 896 898
imp 899 89
all 900
= 17 59
= 5 51
imp 903 89
imp 904 770
imp 902 905
all 906
all 907
imp 908 89
imp 836 909
imp 910 89
imp 887 911
imp 911 887
imp 913 89
imp 912 914
imp 915 89
all 916
hyp
mp 901 918 918
mp 917 919 918
intro 920
intro 921
= 51 1
imp 923 89
imp 880 924
spec 204 51 918
spec 925 1 926
mp 880 918 918
intro 928
intro 929
mp 886 918 930
intro 931
dne 932
mp 880 927 933
refl 1
law 935
subst 881 1 51 918 936
mp 923 934 937
intro 938
mp 836 918 939
= 127 208
imp 941 89
all 942
spec 213 17 918
= 0 17
= 0 1
imp 946 89
imp 269 947
spec 204 0 918
spec 948 17 949
= 265 830
imp 951 89
all 952
imp 953 89
imp 880 269
imp 954 955
imp 123 269
imp 345 957
all 958
spec 140 51 918
spec 959 830 960
spec 956 17 961
spec 117 51 918
mp 954 962 963
mp 835 918 918
intro 965
intro 966
mp 841 918 967
intro 968
dne 969
mp 835 964 970
mp 320 950 971
refl 17
law 973
subst 315 17 0 918 974
mp 945 972 975
intro 976
mp 716 944 977
* 51 208
= 236 979
= 235 979
= 17 51
imp 981 982
* 127 208
= 984 236
imp 985 614
all 986
spec 244 5 918
spec 987 51 988
spec 983 1 989
= 70 55
= 749 1
* 51 127
= 161 1
= 541 1
* 51 142
= 1 996
spec 56 127 918
refl 993
law 999
subst 997 993 127 998 1000
= 1 142
refl 127
law 1003
subst 1002 127 69 918 1004
subst 995 127 993 1001 1005
* 1 17
= 161 1007
imp 982 89
imp 836 1002
imp 512 1010
= 831 142
imp 1012 89
all 1013
imp 1014 89
all 1011
imp 1016 89
imp 1015 1017
mp 1016 918 918
intro 1019
intro 1020
mp 1018 918 1021
intro 1022
dne 1023
spec 1011 17 1024
= 69 127
spec 727 5 918
mp 1026 1027 1005
intro 1028
mp 729 1025 1029
mp 1009 1030 918
subst 315 17 127 1031 974
refl 163
law 1033
subst 1008 127 17 1032 1034
subst 994 69 993 1006 1035
= 1 161
* 5 127
* 1 142
= 474 1039
spec 66 127 918
spec 1040 5 1041
subst 1037 163 1038 1042 1034
subst 992 163 993 1036 1043
subst 991 127 208 918 1044
mp 980 990 1045
mp 903 918 1046
intro 1047
gen 1048
mp 943 978 1049
intro 1050
dne 1051
intro 1052
intro 1053
gen 1054
gen 1055
mp 908 940 1056
intro 1057
intro 1058
mp 912 918 1059
imp 924 880
imp 269 1061
spec 225 51 918
spec 1062 1 1063
imp 947 269
imp 112 1065
spec 225 0 918
spec 1066 1 1067
spec 112 1 918
mp 112 1068 1069
refl 0
law 1071
subst 206 0 1 918 1072
mp 206 918 1073
intro 1074
mp 947 1070 1075
mp 269 1064 1076
refl 51
law 1078
subst 770 51 1 918 1079
mp 770 918 1080
intro 1081
mp 924 1077 1082
intro 1083
mp 836 918 918
intro 1085
intro 1086
mp 910 918 1087
intro 1088
dne 1089
mp 836 1084 1090
intro 1091
= 0 51
= 265 51
imp 1094 89
all 1095
imp 1096 89
spec 948 51 949
spec 275 0 918
mp 1097 1098 1099
imp 1093 89
* 0 0
= 1 1102
= 5 48
imp 1101 770
imp 1104 1105
mp 908 918 918
intro 1107
intro 1108
mp 910 918 1109
intro 1110
dne 1111
spec 907 0 1112
spec 1106 0 1113
mul0 0
law 1115
refl 1102
law 1117
subst 1103 1102 0 1116 1118
subst 119 0 1102 1119 918
mp 1103 1114 1120
mp 1101 1121 1100
mp 1093 1100 1122
intro 1123
mp 207 1092 1124
mp 880 918 1125
* 5 51
* 17 51
= 1128 1
= 1128 70
= 127 70
imp 1009 770
imp 1131 1132
= 142 59
imp 1134 905
all 1135
all 1136
imp 1137 89
imp 1009 1138
mp 1137 918 918
intro 1140
intro 1141
mp 1139 918 1142
intro 1143
dne 1144
spec 1136 5 1145
spec 1133 1 1146
= 1 69
refl 59
law 1149
subst 1148 59 17 918 1150
mp 902 1147 1151
mp 904 1152 918
subst 881 1 51 1153 936
refl 1127
law 1155
subst 1130 51 1 1154 1156
subst 1129 59 17 918 1157
= 1 1128
spec 53 5 918
subst 1159 1127 5 1160 1156
subst 615 1127 17 1158 1161
mp 653 918 1162
intro 1163
gen 1164
mp 253 918 1165
intro 1166
dne 1167
intro 1168
intro 1169
gen 1170
mp 884 1126 1171
intro 1172
intro 1173
mp 913 1060 1174
intro 1175
gen 1176
mp 917 922 1177
intro 1178
spec 948 1 949
spec 956 1 961
mp 954 1181 963
mp 880 1182 933
mp 269 1180 1183
subst 881 1 0 918 936
mp 946 1184 1185
intro 1186
mp 207 918 1187
imp 1018 89
= 474 163
imp 1190 89
all 1191
imp 1192 89
imp 499 89
= 474 5
imp 1195 89
all 1196
imp 1197 89
imp 1194 1198
imp 1193 1199
imp 1199 1193
imp 1201 89
imp 1200 1202
imp 1203 89
imp 1189 1204
= 831 438
imp 1206 89
all 1207
imp 1208 89
= 1 438
imp 836 1210
imp 734 1211
all 1212
imp 1213 89
imp 1209 1214
imp 1215 89
= 441 69
imp 1217 89
all 1218
imp 1219 89
= 441 17
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
= 441 5
imp 1226 89
all 1227
imp 1228 89
imp 1225 1229
imp 1220 1230
imp 1230 1220
imp 1232 89
imp 1231 1233
imp 1234 89
imp 1216 1235
all 1236
spec 852 17 918
spec 1237 5 1238
spec 1205 1 1239
mp 842 1240 918
mp 845 918 918
intro 1242
intro 1243
mp 848 1241 1244
intro 1245
dne 1246
mp 797 1247 918
intro 1248
gen 1249
gen 1250
mp 889 940 1251
intro 1252
mp 892 1188 1253
intro 1254
intro 1255
mp 896 918 1256
mp 892 918 918
intro 1258
intro 1259
mp 894 918 1260
intro 1261
dne 1262
mp 891 1263 1087
intro 1264
dne 1265
mp 836 1084 1266
intro 1267
mp 207 918 918
intro 1269
intro 1270
mp 894 918 1271
intro 1272
dne 1273
mp 207 1268 1274
mp 880 918 1275
all 1231
all 1277
imp 1278 89
imp 1009 1279
imp 1280 89
imp 1281 89
imp 716 1282
mp 1281 918 918
intro 1284
intro 1285
mp 1283 918 1286
intro 1287
dne 1288
mp 1278 918 918
intro 1290
intro 1291
mp 1280 1289 1292
intro 1293
dne 1294
spec 1277 5 1295
spec 1200 1 1296
spec 92 17 918
subst 1198 17 59 1151 1298
mp 797 1297 1299
mp 843 1300 918
= 17 127
= 321 51
imp 1303 89
all 1304
imp 1305 89
spec 875 17 918
= 70 51
spec 1304 1 918
= 142 208
imp 1310 89
all 1311
imp 652 89
spec 213 127 918
= 127 51
imp 1315 89
* 730 1
= 1317 69
imp 1318 89
all 1319
imp 1320 89
= 1317 17
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
= 1317 5
imp 1327 89
all 1328
imp 1329 89
imp 1326 1330
imp 1321 1331
all 1332
all 1333
imp 1334 89
imp 1316 1335
imp 1336 89
imp 1337 89
imp 1313 1338
mp 1313 918 918
intro 1340
intro 1341
mp 1339 918 1342
intro 1343
dne 1344
mp 1313 1314 1345
= 163 51
* 163 208
= 1348 979
* 161 208
= 1350 979
= 161 51
imp 1351 1352
* 438 127
* 1354 208
= 1355 236
= 1354 5
imp 1356 1357
all 1358
spec 244 163 918
spec 1359 51 1360
spec 1353 1 1361
* 161 1
= 1363 55
* 161 438
= 1365 1
* 127 472
* 438 17
* 142 1368
= 1369 1
= 599 1
* 51 438
= 1 1372
spec 56 142 918
refl 996
law 1375
subst 1373 996 142 1374 1376
subst 1371 142 996 1377 918
= 1369 474
refl 1367
law 1380
subst 1379 472 17 918 1381
subst 1370 541 996 1378 1382
* 127 142
* 5 1384
= 1 1369
* 5 142
* 127 1387
* 142 744
= 1389 1
* 1038 142
* 749 1
* 17 474
= 1392 1393
* 163 1
* 127 59
= 1395 1396
all 1397
spec 86 5 918
spec 1398 127 1399
spec 1394 142 1400
* 163 142
* 1 438
= 1365 1403
refl 1402
law 1405
subst 1404 163 1038 1042 1406
= 1 1365
* 142 70
= 1363 1409
* 439 1
* 438 59
= 1411 1412
all 1413
spec 86 127 918
spec 1414 5 1415
spec 1410 142 1416
subst 1408 1402 1388 1417 1406
subst 1390 1402 1391 1407 1418
subst 1390 1391 1385 1401 1419
= 441 1403
spec 66 142 918
spec 1421 5 1422
subst 1379 472 1387 1423 1381
subst 1370 1388 1385 1420 1424
subst 1386 1367 1385 1425 1381
subst 1366 1391 1385 1401 1407
subst 1366 1385 1367 1426 1427
subst 1366 1367 996 1383 1428
subst 1364 142 208 918 1429
mp 1349 1362 1430
mp 1347 918 1431
intro 1432
gen 1433
mp 1312 1346 1434
intro 1435
dne 1436
mp 1308 1309 1437
intro 1438
mp 1306 1307 1439
mp 982 918 1440
intro 1441
dne 1442
mp 1302 918 1443
intro 1444
gen 1445
mp 410 1301 1446
intro 1447
dne 1448
mp 653 918 1449
intro 1450
= 70 127
imp 1452 89
all 1453
imp 1454 89
imp 373 615
imp 411 1456
spec 873 5 918
spec 1457 17 1458
mp 1455 1459 918
mp 403 1460 918
mp 653 918 1461
intro 1462
mp 843 1451 1463
intro 1464
dne 1465
mp 653 918 1466
intro 1467
gen 1468
mp 253 918 1469
intro 1470
dne 1471
intro 1472
intro 1473
gen 1474
mp 884 1276 1475
intro 1476
intro 1477
mp 897 1257 1478
intro 1479
gen 1480
mp 901 1179 1481
intro 1482
spec 873 1 918
spec 872 51 1484
mp 781 1485 918
spec 97 1 918
mp 97 1486 1487
intro 1488
gen 1489
mp 876 1483 1490
intro 1491
imp 339 89
= 8 127
imp 1494 89
all 1495
imp 1496 89
imp 1497 615
imp 136 1498
spec 229 5 918
spec 1499 1 1500
imp 207 136
imp 411 1502
spec 863 5 918
spec 1503 1 1504
mp 434 1505 918
mp 207 1506 918
mp 123 1501 1507
spec 863 1 918
spec 862 5 1509
mp 254 1510 918
mp 1493 1511 918
mp 219 1508 1512
mp 119 918 1513
intro 1514
refl 5
law 1516
subst 340 5 0 918 1517
subst 119 0 5 1518 918
intro 1519
= 48 17
imp 1521 89
all 1522
imp 1523 89
spec 869 5 918
subst 373 1 0 918 918
mp 1524 1525 1526
mp 339 1520 1527
subst 881 1 5 1528 936
mp 119 918 1529
intro 1530
mp 207 1515 1531
intro 1532
dne 1533
mp 119 918 1534
intro 1535
subst 615 0 1 1185 918
intro 1537
spec 869 1 918
subst 254 5 0 918 918
mp 868 1539 1540
mp 206 1538 1541
mp 119 918 1542
intro 1543
mp 1493 1536 1544
intro 1545
dne 1546
intro 1547
intro 1548
gen 1549
gen 1550
mp 874 1492 1551
intro 1552
spec 49 1 918
* 0 5
= 1 1555
refl 48
law 1557
subst 1556 48 5 918 1558
subst 615 48 0 1554 1559
mp 339 918 1560
intro 1561
gen 1562
mp 867 918 1563
intro 1564
dne 1565
intro 1566
gen 1567
mp 870 1553 1568
intro 1569
+ 163 1
= 1571 17
imp 1572 89
all 1573
imp 1574 89
= 128 163
imp 1576 89
all 1577
imp 1578 89
= 143 161
imp 1580 89
all 1581
imp 1582 89
= 162 5
imp 1584 89
all 1585
imp 1586 89
= 143 5
imp 1588 89
all 1589
imp 1590 89
imp 1587 1591
imp 1583 1592
+ 438 1
= 1594 17
imp 1595 89
all 1596
imp 1597 89
= 1594 5
imp 1599 89
all 1600
imp 1601 89
imp 123 1602
imp 1598 1603
all 1604
spec 140 17 918
spec 1605 70 1606
spec 1593 5 1607
= 143 472
imp 1609 89
all 1610
imp 1611 89
imp 269 1612
spec 859 17 918
spec 1613 1 1614
mp 269 1615 1076
mp 1579 1608 1616
= 163 1
imp 1618 1587
spec 125 70 918
spec 1619 5 1620
mp 431 1621 918
mp 1575 1617 1622
intro 1623
* 17 0
mul0 17
law 1626
= 163 321
refl 70
law 1629
subst 1628 1 0 918 1630
subst 1618 1625 0 1627 1631
= 1 163
subst 1633 70 5 918 1630
subst 615 70 0 1632 1634
mp 339 918 1635
intro 1636
mp 207 1624 1637
mp 132 918 1638
intro 1639
gen 1640
mp 433 918 1641
intro 1642
dne 1643
intro 1644
intro 1645
gen 1646
gen 1647
mp 864 1570 1648
intro 1649
+ 1128 1
= 1651 69
imp 1652 89
all 1653
imp 1654 89
= 25 1128
imp 1656 89
all 1657
imp 1658 89
* 127 51
= 128 1660
imp 1661 89
all 1662
imp 1663 89
+ 1660 1
= 1665 5
imp 1666 89
all 1667
imp 1668 89
imp 1669 136
imp 1664 1670
= 143 17
imp 1672 89
all 1673
imp 1674 89
imp 123 1591
imp 1675 1676
all 1677
spec 140 5 918
spec 1678 1127 1679
spec 1671 59 1680
= 5 1127
imp 615 136
spec 125 5 918
spec 1683 1127 1684
mp 1682 1685 1161
mp 1659 1681 1686
= 25 17
imp 1688 89
all 1689
imp 1690 89
= 128 127
imp 1692 89
all 1693
imp 1694 89
= 1665 163
imp 1696 89
all 1697
imp 1698 89
imp 269 1699
imp 1695 1700
= 143 142
imp 1702 89
all 1703
imp 1704 89
= 162 472
imp 1706 89
all 1707
imp 1708 89
imp 123 1709
imp 1705 1710
all 1711
= 1594 127
imp 1713 89
all 1714
imp 1715 89
+ 1368 1
= 1717 163
imp 1718 89
all 1719
imp 1720 89
imp 123 1721
imp 1716 1722
all 1723
all 1724
spec 172 5 918
spec 1725 5 1726
spec 1712 51 1727
spec 1701 1 1728
spec 107 5 918
mp 1691 1729 1730
mp 269 1731 918
mp 1655 1687 1732
intro 1733
gen 1734
gen 1735
mp 860 1650 1736
intro 1737
imp 797 411
imp 411 797
imp 1740 89
imp 1739 1741
imp 377 802
all 1743
imp 512 770
imp 254 1745
all 1746
= 59 161
imp 1748 89
all 1749
imp 1750 89
imp 1751 254
imp 254 1751
imp 1753 89
imp 1752 1754
imp 1755 89
imp 1747 1756
all 1757
spec 828 5 918
spec 1758 1 1759
spec 826 17 1760
spec 1011 1 1024
mp 377 1762 918
mp 836 1763 918
subst 377 1 127 1764 918
mp 499 918 1765
intro 1766
dne 1767
intro 1768
intro 1769
gen 1770
mp 1744 1761 1771
mp 1739 918 918
intro 1773
intro 1774
mp 1742 1772 1775
intro 1776
dne 1777
mp 797 1778 918
intro 1779
intro 1780
mp 845 918 1781
= 70 1007
spec 66 5 918
spec 1783 1 1784
subst 1148 59 64 1785 1150
= 474 17
imp 1787 89
all 1788
imp 1789 89
= 474 69
imp 1791 89
all 1792
imp 1793 89
imp 1790 1794
imp 1224 1220
all 1796
spec 800 17 918
spec 1797 1 1798
spec 1795 5 1799
mp 843 918 918
mp 411 1800 1801
subst 1198 64 59 1786 1802
mp 797 918 1803
intro 1804
imp 499 1193
spec 1797 5 1798
spec 1806 1 1807
mp 403 1808 918
mp 797 918 1809
intro 1810
mp 843 1805 1811
intro 1812
dne 1813
intro 1814
mp 846 1782 1815
intro 1816
intro 1817
gen 1818
gen 1819
gen 1820
mp 853 1738 1821
intro 1822
imp 758 254
imp 254 758
imp 1825 89
imp 1824 1826
= 59 1384
imp 1828 89
all 1829
imp 1830 89
imp 1831 373
imp 373 1831
imp 1833 89
imp 1832 1834
imp 1835 89
imp 1747 1836
imp 1751 377
imp 377 1751
imp 1839 89
imp 1838 1840
imp 1841 89
imp 804 1842
all 1843
spec 816 5 918
spec 1844 17 1845
spec 1837 1 1846
mp 820 1847 918
mp 1824 918 918
intro 1849
intro 1850
mp 1827 1848 1851
intro 1852
dne 1853
* 5 17
* 1 127
= 321 1856
spec 66 17 918
spec 1857 5 1858
subst 434 69 1855 1859 918
mp 758 1854 1860
intro 1861
mp 821 918 1862
= 1 541
refl 69
law 1865
subst 1864 69 1855 1859 1866
= 70 163
imp 1868 89
all 1869
imp 1870 89
imp 1455 1871
spec 800 1 918
spec 799 5 1873
spec 1872 17 1874
mp 254 1875 918
subst 434 1855 69 1867 1876
intro 1877
mp 822 1863 1878
intro 1879
intro 1880
gen 1881
gen 1882
gen 1883
mp 829 1823 1884
intro 1885
spec 53 17 918
= 59 163
imp 1888 89
all 1889
imp 1890 89
imp 373 781
imp 254 1892
all 1893
imp 1894 89
imp 777 1895
imp 1896 89
imp 1897 89
imp 97 1898
imp 1899 89
= 55 127
imp 1901 89
all 1902
imp 1903 89
imp 377 781
imp 373 1905
all 1906
imp 1907 89
imp 1904 1908
imp 1909 89
imp 1910 89
imp 777 1911
imp 1912 89
= 59 599
imp 1914 89
all 1915
imp 1916 89
* 142 51
= 59 1918
imp 1919 89
all 1920
imp 1921 89
imp 1917 1922
imp 1751 1923
imp 1913 1924
= 55 142
imp 1926 89
all 1927
imp 1928 89
imp 512 781
imp 377 1930
all 1931
imp 1932 89
imp 1929 1933
imp 1934 89
imp 1935 89
imp 1904 1936
imp 1937 89
= 59 1128
imp 1939 89
all 1940
imp 1941 89
imp 753 1942
imp 758 1943
imp 1938 1944
all 1945
imp 734 377
imp 512 1947
all 1948
imp 1949 89
imp 725 1950
imp 1951 89
imp 1952 89
imp 729 1953
imp 1954 89
imp 748 758
imp 753 1956
imp 1955 1957
all 1958
all 1959
spec 765 1 918
spec 764 5 1961
spec 1960 51 1962
spec 1946 17 1963
spec 1925 1 1964
spec 792 1 918
spec 791 5 1966
mp 804 1967 918
mp 1900 1965 1968
= 1007 70
spec 1889 17 918
spec 1857 1 1858
subst 1633 70 1007 1972 1630
mp 1970 1971 1973
intro 1974
mp 1891 1969 1975
mp 808 1976 918
subst 434 1128 17 1887 1977
intro 1978
mp 809 918 1979
= 70 142
imp 1981 89
all 1982
imp 1983 89
= 70 472
imp 1985 89
all 1986
imp 1987 89
imp 1984 1988
spec 799 17 1873
spec 1989 5 1990
mp 373 1991 918
intro 1992
mp 810 1980 1993
intro 1994
intro 1995
gen 1996
gen 1997
gen 1998
mp 817 1886 1999
intro 2000
= 474 541
imp 2002 89
all 2003
imp 2004 89
* 127 64
= 2006 69
spec 2003 64 918
* 142 1855
= 2009 1
* 321 5
* 472 17
= 2012 1007
refl 2011
law 2014
subst 2013 321 17 918 2015
= 1 2012
* 472 1
* 142 59
= 2018 2019
spec 1414 1 1415
spec 2020 5 2021
subst 2017 2011 2006 2022 2015
subst 2010 2011 69 2016 2023
mp 2007 2008 2024
intro 2025
mp 2005 918 2026
intro 2027
gen 2028
mp 402 918 2029
intro 2030
dne 2031
intro 2032
gen 2033
gen 2034
gen 2035
mp 801 2001 2036
intro 2037
spec 97 5 918
mp 777 918 2039
mp 97 918 1487
spec 768 1 918
spec 767 51 2042
spec 1743 1 918
mp 373 2044 918
mp 254 2045 918
mp 770 2043 2046
intro 2047
intro 2048
gen 2049
mp 784 2041 2050
intro 2051
mp 787 2040 2052
intro 2053
intro 2054
gen 2055
gen 2056
mp 793 2038 2057
intro 2058
spec 92 5 918
subst 411 5 1 918 2060
intro 2061
gen 2062
gen 2063
mp 769 2059 2064
intro 2065
* 127 730
= 59 2067
imp 2068 89
all 2069
imp 2070 89
* 127 438
= 59 2072
imp 2073 89
all 2074
imp 2075 89
v n7
* 142 2077
= 59 2078
imp 2079 89
all 2080
imp 2081 89
* 142 730
= 59 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 254
imp 2082 2088
all 2089
imp 2090 89
imp 2076 2091
imp 2092 89
imp 2093 89
imp 2071 2094
imp 2095 89
imp 2096 89
all 2097
v n8
* 438 2099
= 59 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 378
all 2105
imp 2106 89
imp 254 2107
imp 2108 89
imp 2109 89
imp 2082 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
spec 700 1387 918
spec 2115 1038 2116
= 70 1384
imp 2118 89
all 2119
imp 2120 89
= 321 2072
imp 2122 89
all 2123
imp 2124 89
= 321 2067
imp 2126 89
all 2127
imp 2128 89
mp 2093 918 918
intro 2130
intro 2131
mp 2095 918 2132
intro 2133
dne 2134
mp 2090 918 918
intro 2136
intro 2137
mp 2092 2135 2138
intro 2139
dne 2140
spec 2089 17 2141
= 744 744
spec 2127 438 918
refl 744
law 2145
mp 2143 2144 2146
intro 2147
mp 2129 2142 2148
= 749 749
spec 2123 142 918
refl 749
law 2152
mp 2150 2151 2153
intro 2154
mp 2125 2149 2155
* 142 438
= 321 2157
imp 2158 89
all 2159
imp 2160 89
= 70 2157
imp 2162 89
all 2163
imp 2164 89
imp 411 1198
imp 499 2166
imp 434 1229
imp 1224 2168
all 2169
spec 705 17 918
spec 2170 5 2171
spec 2167 1384 2172
= 321 2083
imp 2174 89
all 2175
imp 2176 89
= 321 2078
imp 2178 89
all 2179
imp 2180 89
* 438 2077
= 59 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 373
imp 2104 2187
= 70 2083
imp 2189 89
all 2190
imp 2191 89
all 2188
imp 2193 89
imp 2192 2194
= 70 2078
imp 2196 89
all 2197
imp 2198 89
imp 2195 89
imp 2200 89
imp 2199 2201
mp 2200 918 918
intro 2203
intro 2204
mp 2202 918 2205
intro 2206
dne 2207
mp 2193 918 918
intro 2209
intro 2210
mp 2195 2208 2211
intro 2212
dne 2213
spec 2188 17 2214
mp 2181 2215 918
mp 2177 2216 918
mp 403 2173 2217
* 438 730
= 59 2219
imp 2220 89
all 2221
imp 2222 89
* 1368 1
= 2224 439
imp 2225 89
all 2226
imp 2227 89
imp 434 2228
* 730 17
* 2230 1
* 730 5
= 2231 2232
imp 2233 89
all 2234
imp 2235 89
imp 434 2236
all 2237
spec 714 127 918
spec 2238 1 2239
spec 2229 142 2240
= 59 2077
imp 2242 89
all 2243
imp 2244 89
= 59 2099
imp 2246 89
all 2247
imp 2248 89
imp 2245 734
imp 2249 2250
= 441 730
imp 2252 89
all 2253
imp 2254 89
all 2251
imp 2256 89
imp 2255 2257
= 441 2077
imp 2259 89
all 2260
imp 2261 89
imp 2258 89
imp 2263 89
imp 2262 2264
mp 2263 918 918
intro 2266
intro 2267
mp 2265 918 2268
intro 2269
dne 2270
mp 2256 918 918
intro 2272
intro 2273
mp 2258 2271 2274
intro 2275
dne 2276
spec 2251 1 2277
= 2018 2078
imp 2279 89
all 2280
imp 2281 89
= 142 0
imp 2283 89
imp 2228 434
imp 2284 2285
= 438 0
imp 2287 89
imp 2236 434
imp 2288 2289
all 2290
spec 720 127 918
spec 2291 1 2292
spec 2286 730 2293
mp 1313 2294 918
= 1 472
refl 321
law 2297
subst 2296 321 5 918 2298
mp 2199 918 918
intro 2300
intro 2301
mp 2202 918 2302
intro 2303
dne 2304
subst 2104 5 321 2299 2305
mp 2282 2295 2306
mp 2245 2278 2307
= 2018 2083
imp 2309 89
all 2310
imp 2311 89
spec 2286 438 2293
mp 1313 2313 918
mp 2192 918 918
intro 2315
intro 2316
mp 2195 2208 2317
intro 2318
dne 2319
subst 2186 5 321 2299 2320
mp 2312 2314 2321
mp 734 2308 2322
mp 512 2241 2323
subst 2223 321 5 918 2324
mp 2165 2218 2325
mp 2161 918 2326
intro 2327
gen 2328
mp 410 2156 2329
intro 2330
dne 2331
mp 2121 918 2332
intro 2333
gen 2334
mp 2098 2117 2335
intro 2336
dne 2337
mp 758 918 2338
intro 2339
= 1 754
= 1856 0
spec 49 17 918
subst 2342 0 5 1518 2343
refl 1855
law 2345
subst 2341 1855 0 2344 2346
spec 102 1 918
subst 434 0 1855 2347 2348
mp 758 918 2349
intro 2350
mp 1493 2340 2351
intro 2352
dne 2353
intro 2354
intro 2355
intro 2356
gen 2357
gen 2358
gen 2359
gen 2360
gen 2361
mp 766 2066 2362
intro 2363
spec 401 1 918
mp 1313 1314 918
= 163 17
= 1348 235
= 1350 984
= 161 127
imp 2369 2370
spec 1359 17 1360
spec 2371 1 2372
= 1363 321
* 599 5
* 438 142
* 2376 17
= 2377 1
spec 1421 17 1422
subst 2378 161 749 2379 918
= 1 2377
* 1384 5
* 2157 17
= 2383 1
* 2157 1
* 142 441
= 2385 2386
spec 1414 142 1415
spec 2387 5 2388
subst 2384 1367 1388 1424 2389
subst 2384 1388 1385 1420 2390
= 2377 1007
spec 1421 127 1422
refl 2375
law 2394
subst 2392 599 1384 2393 2395
subst 2378 2382 1385 2391 2396
subst 2381 2375 1385 2397 2395
subst 1366 1385 2375 2398 1427
subst 1366 2375 749 2380 2399
subst 2374 142 208 918 2400
mp 2368 2373 2401
mp 2367 918 2402
intro 2403
gen 2404
mp 1312 2366 2405
intro 2406
dne 2407
mp 431 2365 2408
intro 2409
mp 403 918 2410
intro 2411
gen 2412
mp 710 918 2413
intro 2414
dne 2415
intro 2416
intro 2417
gen 2418
gen 2419
gen 2420
mp 721 2364 2421
intro 2422
* 599 1
= 2424 161
imp 2425 89
all 2426
imp 2427 89
spec 2426 1 918
= 2375 1
* 127 70
* 142 163
= 2432 474
refl 2431
law 2434
subst 2433 70 5 918 2435
* 1 754
= 1 2432
= 2432 1
* 127 1007
* 142 1038
= 2441 1
* 1 541
* 5 599
= 2444 59
spec 1040 17 1041
refl 2443
law 2447
subst 2445 541 754 2446 2448
* 1856 17
* 1387 1
* 5 474
= 2451 2452
spec 86 1 918
spec 85 127 2454
spec 2453 17 2455
* 321 17
* 472 127
= 2458 1856
spec 1040 1 1041
refl 2457
law 2461
subst 2459 321 1856 2460 2462
= 1 2458
spec 2020 17 2021
subst 2464 2457 2440 2465 2462
subst 2442 2457 2450 2463 2466
subst 2442 2450 2443 2456 2467
subst 2442 2443 2437 2449 2468
subst 2433 70 1007 1972 2435
subst 2439 2440 2437 2469 2470
subst 2438 2431 2437 2471 2435
* 754 1
= 2382 1
* 17 1856
= 1388 1
* 1007 127
* 1038 1
* 5 321
= 2478 2479
spec 85 17 2454
spec 2480 127 2481
* 70 127
= 1402 1039
refl 2483
law 2485
subst 2484 70 1007 1972 2486
= 1 1402
all 2020
spec 86 17 918
spec 2489 1 2490
spec 1397 127 2491
subst 2488 2483 2475 2492 2486
subst 2476 2483 2477 2487 2493
subst 2476 2477 2437 2482 2494
* 17 321
= 1367 321
refl 2496
law 2498
subst 2497 321 1856 2460 2499
* 1384 1
* 127 474
= 2501 2502
spec 2489 127 2490
spec 2503 1 2504
subst 2474 2496 2475 2500 2505
subst 2474 2475 2437 2495 2506
= 2375 64
refl 707
law 2509
subst 2508 541 754 2446 2510
subst 2430 2473 2437 2507 2511
subst 2430 2437 2431 2472 2512
subst 2430 2431 163 2436 2513
mp 708 2429 2514
intro 2515
mp 2428 918 2516
intro 2517
gen 2518
mp 433 918 2519
intro 2520
dne 2521
intro 2522
gen 2523
gen 2524
gen 2525
mp 715 2423 2526
intro 2527
= 441 127
imp 2529 89
all 2530
imp 2531 89
= 2019 17
spec 2530 59 918
* 438 69
= 2535 1
* 1368 5
= 2537 1
= 2537 64
refl 2018
law 2540
subst 2539 472 127 918 2541
subst 2538 321 17 918 2542
= 1 2537
* 438 70
= 2224 2545
* 2232 1
* 730 59
= 2547 2548
all 2549
spec 86 142 918
spec 2550 5 2551
spec 2546 1 2552
subst 2544 2018 2019 2553 2541
subst 2536 2018 17 2543 2554
mp 2533 2534 2555
intro 2556
mp 2532 918 2557
intro 2558
gen 2559
mp 402 918 2560
intro 2561
dne 2562
mp 1790 918 2563
intro 2564
gen 2565
mp 402 918 2566
intro 2567
dne 2568
intro 2569
intro 2570
gen 2571
gen 2572
gen 2573
mp 706 2528 2574
intro 2575
imp 512 378
all 2577
imp 2578 89
imp 254 2579
imp 2580 89
imp 2581 89
imp 377 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 1695 2587
= 25 142
imp 2589 89
all 2590
imp 2591 89
imp 2592 695
all 2593
spec 698 5 918
spec 2594 5 2595
spec 2588 1 2596
mp 1691 2597 1730
gen 2598
gen 2599
mp 701 2576 2600
intro 2601
= 25 277
imp 2603 89
all 2604
imp 2605 89
imp 2606 695
all 2607
all 2608
imp 698 2609
all 2610
= 25 0
imp 2612 89
all 2613
imp 2614 89
imp 2615 695
all 2616
all 2617
ind 698
imp 373 255
all 2620
imp 2621 89
imp 92 2622
imp 2623 89
imp 2624 89
imp 254 2625
imp 2626 89
spec 693 1 918
= 70 17
imp 2629 89
all 2630
imp 2631 89
imp 373 373
imp 254 2633
all 2634
imp 2635 89
imp 2632 2636
imp 2637 89
imp 2638 89
imp 434 2639
imp 2640 89
spec 249 5 918
mp 2615 2642 918
subst 340 5 0 2643 1517
spec 263 1 918
subst 2641 0 5 2644 2645
mp 2627 2628 2646
intro 2647
intro 2648
gen 2649
gen 2650
mp 2618 2619 2651
imp 314 881
= 322 17
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 299 2658
imp 2659 89
imp 320 2660
imp 2661 89
imp 2653 2662
imp 2663 89
imp 2664 89
all 2665
spec 365 1 918
spec 364 5 2667
imp 682 89
all 2669
imp 2670 89
imp 529 89
all 2672
= 8 142
imp 2674 89
all 2675
imp 2676 89
= 25 438
imp 2678 89
all 2679
imp 2680 89
imp 2681 695
= 25 730
imp 2683 89
all 2684
imp 2685 89
imp 2686 695
all 2687
spec 2688 1 918
spec 2682 17 2689
= 7 572
imp 2691 89
all 2692
imp 2693 89
spec 368 1 918
spec 367 127 2695
= 128 572
imp 2697 89
all 2698
imp 2699 89
imp 1591 201
imp 662 2701
= 594 17
imp 2703 89
all 2704
imp 2705 89
= 594 5
imp 2707 89
all 2708
imp 2709 89
imp 123 2710
imp 2706 2711
all 2712
spec 140 208 918
spec 2713 17 2714
spec 2702 277 2715
mp 2661 918 918
intro 2717
intro 2718
mp 2663 918 2719
intro 2720
dne 2721
imp 945 89
= 2 127
imp 2724 89
all 2725
imp 2726 89
spec 1066 17 1067
spec 112 17 918
mp 2727 2728 2729
subst 206 0 17 918 1072
mp 314 918 2731
intro 2732
mp 2723 2730 2733
mp 320 2722 2734
mp 299 918 918
intro 2736
intro 2737
mp 2659 2735 2738
intro 2739
dne 2740
mp 299 2716 2741
mp 2700 2742 918
mp 2694 2696 2743
mp 2677 2690 2744
imp 734 513
all 2746
imp 2747 89
imp 377 2748
imp 2749 89
imp 2750 89
imp 512 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
spec 2754 1 918
imp 2283 1302
= 265 438
imp 2759 89
all 2760
imp 2761 89
+ 441 127
= 2763 142
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 598 2768
imp 2769 89
imp 2762 2770
imp 2771 89
imp 2758 2772
imp 2773 89
imp 734 254
imp 377 2775
all 2776
imp 2777 89
imp 512 2778
imp 2779 89
imp 2780 89
imp 373 2781
imp 2782 89
imp 2783 2753
imp 2774 2784
= 5 142
imp 2287 2786
= 265 730
imp 2788 89
all 2789
imp 2790 89
= 184 730
imp 2792 89
all 2793
imp 2794 89
+ 1317 17
= 2796 438
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2795 2801
imp 2802 89
imp 2791 2803
imp 2804 89
imp 2787 2805
imp 2806 89
imp 2245 254
imp 373 2808
all 2809
imp 2810 89
imp 734 2811
imp 2812 89
imp 2813 89
imp 254 2814
imp 2815 89
imp 2245 2775
all 2817
imp 2818 89
imp 512 2819
imp 2820 89
imp 2821 89
imp 734 2822
imp 2823 89
imp 2816 2824
imp 2807 2825
all 2826
= 730 0
imp 2828 653
= 265 2077
imp 2830 89
all 2831
imp 2832 89
= 184 2077
imp 2834 89
all 2835
imp 2836 89
* 2077 1
+ 2838 17
= 2839 127
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
imp 2833 2846
imp 2847 89
imp 2829 2848
imp 2849 89
imp 2249 254
imp 373 2851
all 2852
imp 2853 89
imp 2245 2854
imp 2855 89
imp 2856 89
imp 254 2857
imp 2858 89
imp 2249 387
all 2860
imp 2861 89
imp 373 2862
imp 2863 89
imp 2864 89
imp 2245 2865
imp 2866 89
imp 2859 2867
imp 2850 2868
all 2869
all 2870
spec 687 127 918
spec 2871 17 2872
spec 2827 5 2873
spec 2785 1 2874
mp 674 2875 918
mp 529 2876 918
mp 682 2757 2877
intro 2878
mp 2756 918 2879
intro 2880
gen 2881
mp 2673 2745 2882
intro 2883
dne 2884
mp 2671 918 2885
intro 2886
gen 2887
mp 2666 2668 2888
intro 2889
dne 2890
mp 695 918 2891
intro 2892
subst 2641 0 5 1518 2645
mp 2627 2628 2894
intro 2895
mp 695 918 2896
intro 2897
mp 1493 2893 2898
intro 2899
dne 2900
intro 2901
gen 2902
gen 2903
intro 2904
gen 2905
mp 2611 2652 2906
mp 699 2602 2907
intro 2908
imp 512 2775
all 2910
imp 2911 89
imp 512 2912
imp 2913 89
imp 2914 89
imp 377 2915
imp 2916 89
imp 2917 2753
imp 734 378
all 2919
imp 2920 89
imp 254 2921
imp 2922 89
imp 2923 89
imp 512 2924
imp 2925 89
imp 373 2775
all 2927
imp 2928 89
imp 512 2929
imp 2930 89
imp 2931 89
imp 254 2932
imp 2933 89
imp 2926 2934
all 2935
spec 398 17 918
spec 2936 127 2937
spec 2918 1 2938
+ 142 441
= 450 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
+ 142 2232
+ 438 1317
= 2948 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2783 2917
imp 2956 2957
* 2077 5
+ 438 2959
+ 127 2838
= 2960 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 512 2808
all 2969
imp 2970 89
imp 734 2971
imp 2972 89
imp 2973 89
imp 377 2974
imp 2975 89
imp 2976 2816
imp 2968 2977
all 2978
* 2099 5
+ 142 2980
* 2099 1
+ 127 2982
= 2981 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 377 2851
all 2991
imp 2992 89
imp 2245 2993
imp 2994 89
imp 2995 89
imp 373 2996
imp 2997 89
imp 2998 2859
imp 2990 2999
all 3000
all 3001
spec 534 127 918
spec 3002 5 3003
spec 2979 17 3004
spec 2958 1 3005
imp 2283 315
+ 441 5
= 3008 142
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 608 3013
imp 3014 89
imp 2762 3015
imp 3016 89
imp 3007 3017
imp 3018 89
+ 17 2232
= 3020 2949
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3019 3027
imp 339 1002
= 350 438
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 349 3034
imp 3035 89
imp 345 3036
imp 3037 89
imp 3029 3038
imp 3039 89
+ 730 321
= 422 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3040 3048
all 3049
spec 650 17 918
spec 3050 127 3051
spec 3028 5 3052
mp 674 3053 918
mp 2947 3006 3054
mp 529 3055 918
mp 521 2939 3056
intro 3057
intro 3058
gen 3059
gen 3060
gen 3061
gen 3062
mp 688 2909 3063
intro 3064
imp 314 206
= 1571 142
imp 3067 89
imp 540 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 320 3073
imp 3074 89
imp 3066 3075
imp 3076 89
imp 3077 89
all 3078
= 300 438
imp 3080 89
imp 299 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 345 3086
imp 3087 89
imp 559 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
spec 567 17 918
spec 3093 5 3094
+ 438 474
= 473 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
spec 3101 1 918
+ 5 70
+ 127 1625
= 3105 3106
spec 642 0 918
= 422 1
+ 163 17
= 3110 1
* 127 0
+ 142 3112
= 1 3113
= 3113 1
+ 127 0
add0 127
law 3117
= 3113 143
refl 3106
law 3120
subst 3119 1625 0 1627 3121
subst 3115 3116 127 3118 3122
subst 3114 3106 127 3123 3121
= 5 127
imp 314 3125
= 184 127
imp 3127 89
all 3128
imp 3129 89
+ 321 17
= 3131 142
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3130 3136
imp 3137 89
imp 320 3138
imp 3139 89
imp 3126 3140
imp 3141 89
imp 652 339
= 162 438
imp 3144 89
imp 608 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 658 3150
imp 3151 89
imp 3143 3152
imp 3153 89
imp 652 1002
+ 474 5
= 3156 438
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 540 3161
imp 3162 89
imp 658 3163
imp 3164 89
imp 3155 3165
imp 3166 89
imp 3167 3067
imp 3154 3168
imp 2283 339
= 7 730
imp 3171 89
all 3172
imp 3173 89
= 1717 730
imp 3175 89
imp 3174 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 2762 3181
imp 3182 89
imp 3170 3183
imp 3184 89
imp 2283 1210
= 3008 730
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 608 3191
imp 3192 89
imp 2762 3193
imp 3194 89
imp 3186 3195
imp 3196 89
imp 3197 610
imp 3185 3198
all 3199
= 542 2077
imp 3201 89
imp 540 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 320 3207
imp 3208 89
imp 536 3209
imp 3210 89
= 1 730
imp 314 3212
= 322 2077
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 299 3218
imp 3219 89
imp 320 3220
imp 3221 89
imp 3213 3222
imp 3223 89
= 300 730
imp 3224 3225
imp 3211 3226
all 3227
all 3228
spec 638 127 918
spec 3229 17 3230
spec 3200 1 3231
spec 3169 5 3232
mp 3077 3233 918
mp 3142 3234 918
subst 3111 127 3106 3124 3235
+ 1007 5
= 1 3110
= 3110 42
refl 350
law 3240
subst 3239 70 1007 1972 3241
subst 3238 350 3237 3242 3241
+ 5 1007
= 25 42
spec 15 5 918
spec 3245 1007 3246
= 422 25
refl 3105
law 3249
subst 3248 70 1007 1972 3250
subst 3109 3244 3237 3247 3251
subst 3109 3237 350 3243 3252
subst 3109 350 3106 3236 3253
mp 3107 3108 3254
intro 3255
mp 644 3104 3256
intro 3257
mp 3103 918 3258
intro 3259
gen 3260
mp 3079 3095 3261
intro 3262
dne 3263
intro 3264
gen 3265
gen 3266
gen 3267
mp 651 3065 3268
intro 3269
imp 652 314
+ 599 1
= 3272 438
imp 3273 89
imp 608 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 658 3279
imp 3280 89
imp 3271 3281
imp 3282 89
imp 3167 546
imp 3283 3284
imp 658 3285
imp 3197 613
imp 3185 3287
imp 2762 3288
all 3289
imp 3225 89
imp 299 3291
imp 3292 89
imp 3224 3293
imp 3211 3294
imp 320 3295
all 3296
all 3297
spec 632 127 918
spec 3298 17 3299
spec 3290 5 3300
spec 3286 1 3301
mp 320 3302 2734
mp 553 3303 918
mp 333 3304 918
mp 301 918 918
intro 3306
intro 3307
mp 303 3305 3308
intro 3309
dne 3310
mp 301 918 3311
intro 3312
+ 541 5
= 3314 1
mp 316 918 918
intro 3316
intro 3317
mp 332 918 3318
intro 3319
dne 3320
mp 314 3321 918
spec 3 1 918
= 3314 13
spec 49 5 918
= 541 1007
subst 3326 17 0 918 1866
subst 995 1555 0 3325 3327
refl 300
law 3329
subst 3324 69 0 3328 3330
subst 3315 2 1 3323 3331
subst 3315 1 127 3322 3332
mp 301 918 3333
intro 3334
mp 716 3313 3335
intro 3336
dne 3337
intro 3338
intro 3339
gen 3340
gen 3341
gen 3342
gen 3343
mp 639 3270 3344
intro 3345
mp 550 918 918
intro 3347
intro 3348
mp 552 918 3349
intro 3350
dne 3351
mp 320 3352 918
= 3314 142
imp 3354 89
imp 662 3355
imp 3356 89
= 663 438
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 662 3362
imp 3363 89
imp 598 3359
imp 3365 89
+ 2376 1
= 3367 730
imp 3368 89
imp 3174 3369
imp 3370 89
= 127 1
imp 653 89
imp 3372 3373
= 184 438
imp 3375 89
all 3376
imp 3377 89
+ 599 5
= 3379 438
imp 3380 89
imp 3378 3381
imp 3382 89
= 594 730
imp 3384 89
all 3385
imp 3386 89
+ 2376 17
= 3388 730
imp 3389 89
imp 3387 3390
imp 3391 89
+ 439 1
= 3393 730
imp 3394 89
imp 3174 3395
imp 3396 89
= 142 5
imp 3398 616
imp 3399 89
imp 3397 3400
imp 3392 3401
= 573 2077
imp 3403 89
all 3404
imp 3405 89
* 730 438
+ 3407 127
= 3408 2077
imp 3409 89
imp 3406 3410
imp 3411 89
= 7 2077
imp 3413 89
all 3414
imp 3415 89
+ 2232 1
= 3417 2077
imp 3418 89
imp 3416 3419
imp 3420 89
= 438 5
imp 3372 89
imp 3422 3423
imp 3424 89
imp 3421 3425
imp 3412 3426
all 3427
= 594 2099
imp 3429 89
all 3430
imp 3431 89
* 2077 730
+ 3433 17
= 3434 2099
imp 3435 89
imp 3432 3436
imp 3437 89
= 7 2099
imp 3439 89
all 3440
imp 3441 89
+ 2959 1
= 3443 2099
imp 3444 89
imp 3442 3445
imp 3446 89
= 730 5
imp 3448 616
imp 3449 89
imp 3447 3450
imp 3438 3451
all 3452
all 3453
v n9
= 594 3455
imp 3456 89
all 3457
imp 3458 89
* 2099 127
+ 3460 17
= 3461 3455
imp 3462 89
imp 3459 3463
imp 3464 89
= 7 3455
imp 3466 89
all 3467
imp 3468 89
+ 2980 1
= 3470 3455
imp 3471 89
imp 3469 3472
imp 3473 89
imp 3474 618
imp 3465 3475
all 3476
all 3477
all 3478
v n10
= 600 3480
imp 3481 89
imp 598 3482
imp 3483 89
= 609 3480
imp 3485 89
imp 608 3486
imp 3487 89
imp 3488 618
imp 3484 3489
all 3490
all 3491
all 3492
all 3493
spec 625 438 918
spec 3494 142 3495
spec 3479 127 3496
spec 3454 5 3497
spec 3428 1 3498
spec 3402 17 3499
mp 3383 3500 918
mp 3366 3501 918
mp 653 918 918
intro 3503
intro 3504
mp 3374 3502 3505
intro 3506
dne 3507
subst 3371 5 17 3508 918
intro 3509
mp 598 918 918
mp 3358 3511 918
intro 3512
mp 3366 3510 3513
mp 604 918 3514
intro 3515
gen 3516
mp 3360 918 3517
intro 3518
dne 3519
intro 3520
mp 3361 918 918
intro 3522
intro 3523
mp 3363 918 3524
intro 3525
dne 3526
mp 3361 3521 3527
intro 3528
mp 662 918 918
intro 3530
intro 3531
mp 3363 918 3532
intro 3533
dne 3534
mp 662 3529 3535
intro 3536
imp 652 2786
imp 658 3364
imp 3539 89
imp 3538 3540
mp 3539 918 918
intro 3542
intro 3543
mp 3541 918 3544
intro 3545
dne 3546
mp 658 3547 918
mp 3364 3537 3548
intro 3549
mp 543 918 918
intro 3551
intro 3552
mp 545 918 3553
intro 3554
dne 3555
mp 543 3550 3556
intro 3557
mp 540 918 918
intro 3559
intro 3560
mp 545 918 3561
intro 3562
dne 3563
mp 540 3558 3564
intro 3565
mp 546 3566 918
mp 3357 918 3567
intro 3568
gen 3569
mp 548 3353 3570
intro 3571
dne 3572
intro 3573
intro 3574
intro 3575
gen 3576
gen 3577
gen 3578
gen 3579
mp 633 3346 3580
intro 3581
= 438 208
imp 3583 89
all 3584
spec 270 142 918
= 265 277
imp 3587 89
all 3588
imp 3589 89
= 265 572
imp 3591 89
all 3592
imp 3593 89
= 573 5
imp 3595 89
all 3596
imp 3597 89
imp 3598 269
imp 3594 3599
spec 959 183 960
spec 3600 142 3601
imp 112 275
spec 190 0 918
spec 3603 17 3604
mp 2727 3605 2729
mp 3590 3602 3606
intro 3511
intro 3608
mp 603 918 3609
intro 3610
dne 3611
mp 598 3607 3612
mp 2762 3586 3613
= 142 17
imp 614 89
imp 3615 3616
imp 3617 89
= 573 6
imp 3619 89
all 3620
imp 3621 89
* 208 142
+ 3623 127
= 3624 730
imp 3625 89
imp 3622 3626
imp 3627 89
* 208 17
+ 3629 5
= 3630 730
imp 3631 89
imp 188 3632
imp 3633 89
= 128 438
imp 3635 89
all 3636
imp 3637 89
+ 730 1
= 3639 5
imp 3640 89
all 3641
imp 3642 89
= 8 730
imp 3644 89
all 3645
imp 3646 89
= 438 1
imp 3647 3648
imp 3643 3649
spec 229 142 918
spec 3650 17 3651
= 594 183
imp 3653 89
all 3654
imp 3655 89
* 6 127
+ 3657 17
= 3658 2077
+ 58 142
= 3660 2077
imp 3661 2677
imp 3659 3662
imp 3656 3663
= 573 277
imp 3665 89
all 3666
imp 3667 89
* 183 5
+ 3669 127
= 3670 2099
* 183 1
+ 3672 438
= 3673 2099
imp 3674 219
imp 3671 3675
imp 3668 3676
all 3677
+ 574 1
= 3679 572
imp 3680 89
all 3681
imp 3682 89
* 277 5
+ 3684 142
= 3685 3455
+ 282 17
= 3687 3455
imp 3688 219
imp 3686 3689
imp 3683 3690
all 3691
all 3692
= 580 3480
= 583 3480
imp 3695 219
imp 3694 3696
imp 578 3697
all 3698
all 3699
all 3700
v n11
= 580 3702
= 583 3702
imp 3704 219
imp 3703 3705
imp 578 3706
all 3707
all 3708
all 3709
all 3710
spec 592 730 918
spec 3711 1 3712
spec 3701 5 3713
spec 3693 127 3714
spec 3678 17 3715
spec 3664 142 3716
mp 188 3717 918
mp 3631 3718 918
mp 3625 3719 918
mp 1716 3652 3720
= 3679 183
imp 3722 89
all 3723
imp 3724 89
* 6 438
+ 3726 142
= 3727 2077
+ 58 17
= 3729 2077
imp 3730 3647
imp 3728 3731
imp 3725 3732
s 730
+ 3734 1
= 3735 277
imp 3736 89
all 3737
imp 3738 89
+ 3669 438
= 3740 2099
+ 3672 127
= 3742 2099
imp 3743 219
imp 3741 3744
imp 3739 3745
all 3746
s 2077
+ 3748 1
= 3749 572
imp 3750 89
all 3751
imp 3752 89
+ 3684 730
= 3754 3455
imp 3755 3689
imp 3753 3756
all 3757
all 3758
spec 3701 127 3713
spec 3759 5 3760
spec 3747 142 3761
spec 3733 17 3762
mp 3622 3763 918
mp 3625 3764 918
mp 3631 3765 918
mp 3638 3721 3766
mp 3615 918 3767
+ 3623 5
= 3624 3769
+ 1 142
= 3771 42
imp 3772 3615
+ 1 438
= 3774 13
imp 3775 3422
all 3776
spec 46 127 918
spec 3777 5 3778
spec 3773 3623 3779
= 3727 1
= 2077 1
= 3658 3729
refl 142
law 3784
subst 1210 142 17 3767 3785
refl 3630
law 3787
subst 3783 17 142 3786 3788
= 1 3658
subst 3790 3630 730 918 3788
subst 3782 3630 3769 3789 3791
subst 3781 730 3769 3792 918
mp 3770 3780 3793
mp 614 3768 3794
intro 3795
intro 3796
mp 3631 918 918
intro 3798
intro 3799
mp 3633 918 3800
intro 3801
dne 3802
mp 3631 3797 3803
intro 3804
mp 188 918 918
intro 3806
intro 3807
mp 3633 918 3808
intro 3809
dne 3810
mp 188 3805 3811
intro 3812
+ 1856 17
= 3814 2077
imp 3815 89
imp 2710 3816
imp 3817 89
subst 3818 438 208 918 918
mp 3634 3813 3819
intro 3820
mp 3625 918 918
intro 3822
intro 3823
mp 3627 918 3824
intro 3825
dne 3826
mp 3625 3821 3827
intro 3828
mp 3622 918 918
intro 3830
intro 3831
mp 3627 918 3832
intro 3833
dne 3834
mp 3622 3829 3835
intro 3836
= 3679 5
imp 3838 89
all 3839
imp 3840 89
+ 1403 142
= 3842 2077
imp 3843 89
imp 3841 3844
imp 3845 89
subst 3846 438 208 918 918
mp 3628 3837 3847
mp 3618 918 3848
intro 3849
gen 3850
mp 3585 3614 3851
intro 3852
dne 3853
intro 3854
intro 3855
gen 3856
gen 3857
gen 3858
gen 3859
gen 3860
gen 3861
mp 626 3582 3862
intro 3863
* 574 17
+ 3865 142
s 3866
+ 3867 1
= 3868 3866
imp 3869 89
all 3870
imp 3871 89
spec 196 580 918
* 574 5
+ 3874 127
+ 3875 1
= 3876 3866
imp 3877 89
all 3878
imp 3879 89
= 3868 3875
imp 3881 89
all 3882
imp 3883 89
* 3734 127
+ 3885 438
s 3886
+ 3887 1
* 3734 17
+ 3889 142
= 3888 3890
imp 3891 89
all 3892
imp 3893 89
+ 3890 1
= 3895 5
imp 3896 89
all 3897
imp 3898 89
= 3888 5
imp 3900 89
all 3901
imp 3902 89
imp 3899 3903
imp 3894 3904
* 3748 142
+ 3906 730
s 3907
+ 3908 1
= 3909 17
imp 3910 89
all 3911
imp 3912 89
= 3909 5
imp 3914 89
all 3915
imp 3916 89
imp 123 3917
imp 3913 3918
all 3919
s 580
spec 140 3921 918
spec 3920 583 3922
spec 3905 580 3923
+ 3865 574
+ 3925 1
= 3926 3875
imp 3927 89
all 3928
imp 3929 89
= 3868 3925
imp 3931 89
all 3932
imp 3933 89
+ 3885 3734
= 3888 3935
imp 3936 89
all 3937
imp 3938 89
+ 3935 1
= 3940 5
imp 3941 89
all 3942
imp 3943 89
imp 3944 3903
imp 3939 3945
+ 579 572
spec 3920 3947 3922
spec 3946 583 3948
+ 3865 572
+ 3950 1
= 3951 3925
imp 3952 89
all 3953
imp 3954 89
= 3868 3950
imp 3956 89
all 3957
imp 3958 89
+ 3885 574
= 3888 3960
imp 3961 89
all 3962
imp 3963 89
+ 3960 1
= 3965 5
imp 3966 89
all 3967
imp 3968 89
imp 3969 3903
imp 3964 3970
+ 579 277
spec 3920 3972 3922
spec 3971 3947 3973
= 3921 3972
= 3867 1
imp 3976 3903
spec 125 3921 918
spec 3977 3972 3978
= 1 3950
addS 579 127
law 3981
refl 3972
law 3983
subst 3980 3972 3921 3982 3984
mp 3975 3979 3985
mp 3959 3974 3986
+ 3865 1
= 3988 3865
imp 3989 89
all 3990
imp 3991 89
+ 3885 1
= 3993 3885
imp 3994 89
all 3995
imp 3996 89
+ 3885 5
= 3965 3998
imp 3999 89
all 4000
imp 4001 89
imp 3841 4002
imp 3997 4003
+ 3906 1
= 4005 3906
imp 4006 89
all 4007
imp 4008 89
+ 3906 17
+ 4010 1
+ 3906 5
= 4011 4012
imp 4013 89
all 4014
imp 4015 89
imp 123 4016
imp 4009 4017
all 4018
s 2099
* 4020 438
+ 4021 1
= 4022 127
imp 4023 89
all 4024
imp 4025 89
+ 4021 17
+ 4027 1
= 4028 150
imp 4029 89
all 4030
imp 4031 89
imp 123 4032
imp 4026 4033
all 4034
all 4035
spec 159 579 918
spec 4036 579 4037
spec 4019 277 4038
spec 4004 572 4039
spec 107 579 918
mp 3992 4040 4041
mp 578 4042 918
mp 3955 3987 4043
mp 3934 3949 4044
+ 3874 1
= 4046 3875
imp 4047 89
all 4048
imp 4049 89
= 3926 3874
imp 4051 89
all 4052
imp 4053 89
= 3940 3889
imp 4055 89
all 4056
imp 4057 89
+ 3889 1
= 4059 5
imp 4060 89
all 4061
imp 4062 89
imp 4063 3944
imp 4058 4064
+ 3906 3748
+ 4066 1
= 4067 17
imp 4068 89
all 4069
imp 4070 89
= 4067 5
imp 4072 89
all 4073
imp 4074 89
imp 123 4075
imp 4071 4076
all 4077
spec 140 3947 918
spec 4078 582 4079
spec 4065 583 4080
* 574 183
+ 4082 1
= 4083 3874
imp 4084 89
all 4085
imp 4086 89
= 3926 4082
imp 4088 89
all 4089
imp 4090 89
* 3734 277
= 3940 4092
imp 4093 89
all 4094
imp 4095 89
+ 4092 1
= 4097 5
imp 4098 89
all 4099
imp 4100 89
imp 4101 3944
imp 4096 4102
* 572 6
spec 4078 4104 4079
spec 4103 582 4105
= 3947 4104
= 3925 1
imp 4108 3944
spec 125 3947 918
spec 4109 4104 4110
= 1 4082
mulS 572 5
law 4113
refl 4104
law 4115
subst 4112 4104 3947 4114 4116
mp 4107 4111 4117
mp 4091 4106 4118
= 3679 574
imp 4120 89
all 4121
imp 4122 89
= 3735 3734
imp 4124 89
all 4125
imp 4126 89
* 3734 5
= 4097 4128
imp 4129 89
all 4130
imp 4131 89
imp 2710 4132
imp 4127 4133
= 3749 3748
imp 4135 89
all 4136
imp 4137 89
* 3748 17
+ 4139 1
* 3748 5
= 4140 4141
imp 4142 89
all 4143
imp 4144 89
imp 123 4145
imp 4138 4146
all 4147
+ 4020 1
= 4149 127
imp 4150 89
all 4151
imp 4152 89
* 4020 17
+ 4154 1
= 4155 163
imp 4156 89
all 4157
imp 4158 89
imp 123 4159
imp 4153 4160
all 4161
all 4162
spec 172 572 918
spec 4163 572 4164
spec 4148 6 4165
spec 4134 1 4166
spec 107 572 918
mp 4123 4167 4168
mp 201 4169 918
mp 4087 4119 4170
mp 4054 4081 4171
= 583 583
spec 4048 17 918
refl 583
law 4175
mp 4173 4174 4176
intro 4177
mp 4050 4172 4178
mp 3930 4045 4179
mp 3884 3924 4180
= 583 580
= 3875 1
imp 4183 3899
spec 125 583 918
spec 4184 580 4185
= 1 3866
refl 580
law 4188
subst 4187 580 438 918 4189
subst 4183 438 580 4190 918
mp 4182 4186 4191
mp 3880 4181 4192
mp 3872 3873 4193
intro 4194
imp 219 89
spec 570 1 918
spec 569 5 4197
mp 4196 4198 918
mp 201 4195 4199
intro 4200
dne 4201
intro 4202
intro 4203
intro 4204
gen 4205
gen 4206
gen 4207
gen 4208
gen 4209
gen 4210
mp 593 3864 4211
intro 4212
imp 881 89
spec 225 1 918
spec 224 5 4215
imp 136 89
imp 4217 1497
spec 221 5 918
spec 4218 1 4219
mp 215 4220 918
mp 219 4216 4221
spec 1683 1 1684
subst 881 1 5 918 936
mp 119 4223 4224
mp 123 918 4225
intro 4226
mp 4214 4222 4227
intro 4228
gen 4229
gen 4230
mp 571 4213 4231
intro 4232
= 300 142
imp 4234 89
imp 299 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 269 4243
spec 312 5 918
spec 4244 1 4245
mp 269 4246 1076
imp 3079 89
imp 652 206
imp 613 89
all 4250
imp 4251 89
imp 658 4252
imp 4253 89
imp 4249 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
spec 4257 5 918
imp 546 3283
imp 613 3185
all 4262
imp 3293 3211
all 4264
all 4265
spec 557 127 918
spec 4266 17 4267
spec 4263 5 4268
spec 4261 1 4269
mp 304 4270 918
mp 553 4260 4271
intro 4272
mp 4259 918 4273
intro 4274
gen 4275
mp 306 918 4276
intro 4277
dne 4278
mp 4248 918 4279
intro 4280
gen 4281
mp 309 4247 4282
intro 4283
dne 4284
mp 566 918 4285
intro 4286
= 0 0
imp 206 4288
* 5 0
+ 4290 1
= 4291 17
imp 4292 89
imp 349 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 269 4298
imp 4299 89
imp 4289 4300
imp 4301 89
spec 564 0 918
intro 1072
mp 4289 918 4304
mp 269 1180 918
mp 946 4306 1185
intro 4307
dne 4308
intro 4309
mp 4299 4305 4310
intro 4311
mp 4302 4303 4312
intro 4313
mp 566 918 4314
intro 4315
mp 207 4287 4316
intro 4317
dne 4318
gen 4319
gen 4320
mp 568 4233 4321
intro 4322
= 265 183
imp 4324 89
all 4325
imp 4326 89
imp 201 269
imp 4327 4328
spec 959 208 960
spec 4329 17 4330
spec 3603 1 3604
mp 112 4332 1069
mp 275 4331 4333
mp 303 918 2738
intro 4335
dne 4336
mp 299 4334 4337
mp 320 950 4338
mp 945 4339 975
intro 4340
dne 4341
intro 4342
mp 536 918 4343
spec 547 1 918
mp 304 4345 918
intro 4346
intro 4347
mp 550 4344 4348
intro 4349
intro 4350
gen 4351
gen 4352
gen 4353
gen 4354
mp 558 4323 4355
intro 4356
+ 127 69
+ 0 70
= 4358 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
spec 436 1 918
spec 435 5 4367
+ 142 69
= 4369 4359
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
+ 142 70
= 4358 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
+ 142 163
+ 438 321
= 4385 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
+ 438 163
+ 17 321
= 4394 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
= 4385 4395
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4402 4409
imp 4393 4410
+ 438 472
= 4412 484
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
= 4412 475
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 482 4426
imp 4419 4427
all 4428
spec 470 1 918
spec 469 5 4430
spec 4429 17 4431
spec 4411 0 4432
+ 127 70
= 4369 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
= 422 4386
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4402 4448
spec 494 1 918
spec 493 17 4450
spec 4449 5 4451
= 70 438
imp 4453 89
all 4454
imp 4455 89
+ 438 2232
+ 17 1317
= 4457 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 4402
imp 4456 4466
= 321 730
imp 4468 89
all 4469
imp 4470 89
+ 127 2959
+ 17 2838
= 4472 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 482
imp 4471 4481
all 4482
spec 504 1 918
spec 503 127 4484
spec 4483 17 4485
spec 4467 5 4486
mp 518 918 918
intro 4488
intro 4489
mp 520 918 4490
intro 4491
dne 4492
mp 377 918 918
intro 4494
intro 4495
mp 517 4493 4496
intro 4497
dne 4498
mp 377 4487 4499
mp 449 4500 918
mp 4441 4452 4501
mp 4384 4433 4502
spec 507 1 918
spec 506 17 4504
mp 373 918 918
intro 4506
intro 4507
mp 520 918 4508
intro 4509
dne 4510
mp 373 4505 4511
mp 4376 4503 4512
mp 4366 4368 4513
mp 254 918 4514
mp 377 918 4499
imp 734 373
imp 512 4517
all 4518
imp 4519 89
imp 4456 4520
imp 4521 89
imp 4522 89
imp 1984 4523
mp 4522 918 918
intro 4525
intro 4526
mp 4524 918 4527
intro 4528
dne 4529
mp 4519 918 918
intro 4531
intro 4532
mp 4521 4530 4533
intro 4534
dne 4535
spec 4518 1 4536
+ 438 69
= 4538 4359
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
spec 435 127 4367
= 4538 4377
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
+ 730 163
= 4554 4386
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
= 4554 4395
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4402 4568
imp 4561 4569
+ 2077 472
= 4571 484
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
= 4571 475
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 482 4585
imp 4578 4586
all 4587
spec 469 127 4430
spec 4588 17 4589
spec 4570 0 4590
+ 438 70
= 4369 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
spec 4449 127 4451
= 70 730
imp 4601 89
all 4602
imp 4603 89
= 2960 4473
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 4402
imp 4604 4612
= 321 2077
imp 4614 89
all 4615
imp 4616 89
+ 127 2980
+ 17 2982
= 4618 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 482
imp 4617 4627
all 4628
spec 503 142 4484
spec 4629 17 4630
spec 4613 127 4631
mp 512 4632 918
+ 142 1317
= 4457 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
+ 730 2959
= 4642 4473
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
+ 17 2959
+ 730 2838
= 4650 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4649 4658
+ 17 2980
= 4660 2983
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4626 4667
all 4668
spec 494 142 918
spec 4669 127 4670
spec 4659 17 4671
mp 4641 4672 918
mp 2956 4633 4673
mp 4599 4600 4674
mp 4553 4591 4675
mp 373 4505 918
mp 4376 4676 4677
mp 4545 4546 4678
mp 377 4537 4679
mp 512 4680 918
intro 4681
intro 4682
gen 4683
mp 523 4516 4684
intro 4685
mp 526 4515 4686
intro 4687
intro 4688
intro 4689
gen 4690
gen 4691
gen 4692
gen 4693
mp 535 4357 4694
intro 4695
+ 0 474
= 473 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
+ 17 3112
= 4705 423
imp 4706 89
all 4707
imp 4708 89
spec 4702 0 918
+ 5 1625
= 4711 4359
spec 4707 1 918
= 4705 1
+ 0 163
= 1 4715
= 4715 1
+ 0 1007
spec 3 1007 918
= 4715 2
refl 4359
law 4721
subst 4720 70 1007 1972 4722
subst 4717 4718 1007 4719 4723
subst 4716 4359 1007 4724 4722
subst 1618 1007 4359 4725 1972
subst 615 70 4359 4726 1634
+ 5 0
add0 5
law 4729
= 4705 25
refl 4711
law 4732
subst 4731 1625 0 1627 4733
subst 4714 4728 5 4730 4734
subst 4714 5 4359 4727 4735
mp 4712 4713 4736
intro 4737
mp 4709 4710 4738
intro 4739
mp 4704 918 4740
intro 4741
gen 4742
mp 433 918 4743
intro 4744
dne 4745
intro 4746
gen 4747
gen 4748
mp 508 4696 4749
intro 4750
+ 127 1317
= 2948 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
+ 142 2838
= 2960 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
+ 730 2980
+ 438 2982
= 4768 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
* 2077 541
+ 438 4777
= 4778 4760
imp 4779 89
all 4780
imp 4781 89
spec 4774 69 918
* 730 69
+ 142 4784
* 730 70
+ 127 4786
= 4785 4787
spec 4780 70 918
= 4778 1
* 2230 5
+ 142 4791
* 2077 127
* 4793 17
+ 438 4794
= 4795 1
+ 438 2230
= 4797 1
= 2948 1
+ 127 2231
* 4793 5
+ 142 4801
= 4802 1
* 17 730
* 1 4804
+ 4805 127
* 2077 163
+ 142 4807
= 1 4808
= 4808 1
+ 127 4805
= 143 3771
spec 15 127 918
spec 4812 4805 4813
= 4808 143
= 4807 1
* 730 1007
* 2077 1038
= 4818 1
* 1 2230
* 5 4793
= 4821 59
* 1 2077
= 2838 4823
spec 66 730 918
spec 4824 17 4825
refl 4820
law 4827
subst 4822 2230 4804 4826 4828
* 1 730
* 4830 17
* 5 2077
* 4832 1
* 5 2838
= 4833 4834
spec 85 730 2454
spec 4835 17 4836
* 1317 17
* 2959 127
= 4839 1856
spec 4824 1 4825
refl 4838
law 4842
subst 4840 1317 4830 4841 4843
= 1 4839
* 2959 1
* 2077 59
= 4846 4847
* 2980 1
* 2099 59
= 4849 4850
all 4851
spec 86 730 918
spec 4852 1 4853
spec 4848 17 4854
subst 4845 4838 4817 4855 4843
subst 4819 4838 4831 4844 4856
subst 4819 4831 4820 4837 4857
subst 4819 4820 4805 4829 4858
= 4807 2838
refl 4786
law 4861
subst 4860 70 1007 1972 4862
subst 4816 4817 4805 4859 4863
refl 4787
law 4865
subst 4815 4786 4805 4864 4866
subst 4810 4811 4806 4814 4867
subst 4809 4787 4806 4868 4866
= 4802 143
= 4801 1
* 4804 1
* 127 2077
* 4873 5
= 4874 1
* 17 4830
* 127 4832
= 4877 1
* 1007 730
spec 2480 730 2481
* 70 730
* 163 2077
= 4882 4823
refl 4881
law 4884
subst 4883 70 1007 1972 4885
= 1 4882
spec 1397 730 2491
subst 4887 4881 4876 4888 4885
subst 4878 4881 4879 4886 4889
subst 4878 4879 4805 4880 4890
* 17 1317
* 127 2959
= 4893 321
refl 4892
law 4895
subst 4894 1317 4830 4841 4896
* 4873 1
* 127 2838
= 4898 4899
spec 2489 730 2490
spec 4900 1 4901
subst 4875 4892 4876 4897 4902
subst 4875 4876 4805 4891 4903
= 4801 64
refl 2231
law 4906
subst 4905 2230 4804 4826 4907
subst 4871 4872 4805 4904 4908
refl 4800
law 4910
subst 4870 2231 4805 4909 4911
subst 4803 4811 4806 4814 4912
subst 4803 4806 4787 4869 4913
+ 142 64
= 2948 4915
= 1 4793
refl 2230
law 4918
subst 4917 2230 438 918 4919
refl 442
law 4921
subst 4916 438 2230 4920 4922
subst 4799 4800 4787 4914 4923
subst 4798 442 4787 4924 918
+ 438 1007
= 4795 4926
refl 4792
law 4928
subst 4927 2230 438 918 4929
subst 4796 440 4787 4925 4930
* 5 4804
+ 4932 142
= 1 4795
+ 142 4932
= 1594 3774
spec 15 142 918
spec 4936 4932 4937
= 4795 1594
= 4794 1
* 4804 5
* 4873 17
= 4942 1
* 5 730
* 17 4944
* 17 2077
* 127 4946
= 4947 1
* 1855 730
= 2473 2496
spec 1398 17 1399
spec 4950 730 4951
* 69 730
* 541 2077
= 4954 4823
refl 4953
law 4956
subst 4955 69 1855 1859 4957
= 1 4954
= 707 2431
spec 2489 5 2490
spec 4960 730 4961
subst 4959 4953 4945 4962 4957
subst 4948 4953 4949 4958 4963
subst 4948 4949 4932 4952 4964
* 17 2232
* 2077 17
* 127 4967
= 4968 321
spec 4824 5 4825
refl 4966
law 4971
subst 4969 2232 4944 4970 4972
spec 4900 5 4901
subst 4943 4966 4945 4973 4974
subst 4943 4945 4932 4965 4975
= 4794 1007
refl 4791
law 4978
subst 4977 2230 4804 4826 4979
subst 4940 4941 4932 4976 4980
subst 4939 4791 4932 4981 4929
subst 4796 4935 4933 4938 4982
subst 4934 4792 4933 4983 4929
= 4778 1594
= 4777 1
* 730 1855
* 2077 754
= 4988 1
* 5 2230
* 17 4793
= 4991 70
refl 4990
law 4993
subst 4992 2230 4804 4826 4994
* 4944 17
* 4946 1
* 17 2838
= 4997 4998
spec 1398 730 1399
spec 4999 17 5000
* 2232 17
* 4967 127
= 5003 1856
refl 5002
law 5005
subst 5004 2232 4944 4970 5006
= 1 5003
* 4967 1
* 2077 70
= 5009 5010
spec 4852 5 4853
spec 5011 17 5012
subst 5008 5002 4987 5013 5006
subst 4989 5002 4996 5007 5014
subst 4989 4996 4990 5001 5015
subst 4989 4990 4932 4995 5016
= 4777 2838
refl 4784
law 5019
subst 5018 69 1855 1859 5020
subst 4986 4987 4932 5017 5021
refl 4785
law 5023
subst 4985 4784 4932 5022 5024
subst 4790 4935 4933 4938 5025
subst 4790 4933 4792 4984 5026
subst 4790 4792 4787 4931 5027
mp 4788 4789 5028
intro 5029
mp 4782 4783 5030
intro 5031
mp 4776 918 5032
intro 5033
gen 5034
mp 445 918 5035
intro 5036
dne 5037
mp 4767 918 5038
intro 5039
gen 5040
mp 448 918 5041
intro 5042
dne 5043
mp 4759 918 5044
intro 5045
gen 5046
mp 498 918 5047
intro 5048
dne 5049
intro 5050
intro 5051
gen 5052
gen 5053
gen 5054
gen 5055
mp 505 4751 5056
intro 5057
spec 2954 1 918
= 475 473
spec 2942 5 918
+ 142 1368
= 1 5062
refl 473
law 5064
subst 5063 473 475 918 5065
mp 5060 5061 5066
intro 5067
mp 2944 5059 5068
intro 5069
mp 2956 918 5070
intro 5071
gen 5072
mp 478 918 5073
intro 5074
dne 5075
mp 2947 918 5076
intro 5077
gen 5078
mp 481 918 5079
intro 5080
dne 5081
intro 5082
gen 5083
gen 5084
gen 5085
mp 495 5058 5086
intro 5087
= 4457 4752
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
= 4642 4760
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
+ 2077 2980
= 5103 4769
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
* 3455 5
+ 2099 5111
* 3455 1
+ 730 5113
= 5112 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
* 2099 148
+ 2077 5122
= 5123 4769
imp 5124 89
all 5125
imp 5126 89
spec 5119 150 918
* 2077 150
+ 730 5129
* 2077 25
+ 142 5131
= 5130 5132
spec 5125 25 918
= 5123 1
+ 730 4793
+ 5136 2959
* 2099 142
+ 2077 5138
* 2099 17
+ 5139 5140
= 5141 1
+ 438 4967
+ 5143 2959
+ 730 3460
+ 5145 5140
= 5146 1
+ 2960 4967
+ 730 5140
+ 5149 3460
= 5150 1
+ 4760 4967
+ 438 2980
+ 5153 3460
= 5154 1
+ 4946 142
+ 4823 5156
* 2099 150
+ 438 5158
= 1 5159
= 5159 1
+ 4823 4946
+ 142 5162
* 5 2099
* 127 2099
+ 5164 5165
+ 438 5166
= 5167 1
+ 142 4946
+ 4823 5169
+ 438 5165
+ 5164 5171
+ 5164 1
= 5172 5173
spec 4936 4946 4937
refl 5170
law 5176
subst 5174 5169 5156 5175 5177
+ 438 5173
+ 5164 1594
= 5179 5180
+ 730 8
+ 5 3639
= 5182 5183
all 5184
spec 34 142 918
spec 5185 4823 5186
spec 5181 4946 5187
subst 5168 5170 5157 5178 5188
= 5159 1594
= 5158 1
* 2077 42
+ 5 127
* 2099 5193
= 5194 1
+ 2838 4967
+ 2980 3460
= 5197 1
+ 4823 4967
+ 5164 3460
= 5200 5173
* 1 2099
= 2982 5202
spec 66 2077 918
spec 5203 17 5204
refl 5199
law 5206
subst 5201 4967 4946 5205 5207
+ 1 3460
= 5197 5209
spec 5203 1 5204
refl 5196
law 5212
subst 5210 2838 4823 5211 5213
subst 5198 5199 5162 5208 5214
* 2099 8
+ 2980 2982
= 5216 5217
* 3455 8
+ 5111 5113
= 5219 5220
all 5221
spec 74 2077 918
spec 5222 1 5223
spec 5218 17 5224
subst 5195 5196 5162 5215 5225
= 5158 2982
+ 1 127
= 128 5228
spec 15 17 918
spec 5229 1 5230
refl 5131
law 5232
subst 5227 25 42 5231 5233
subst 5191 5192 5162 5226 5234
refl 5132
law 5236
subst 5190 5131 5162 5235 5237
subst 5161 5163 5157 5189 5238
subst 5160 5132 5157 5239 5237
+ 4823 142
+ 5241 4946
+ 5164 438
+ 5243 5165
= 5244 1
+ 5243 1
= 5246 5180
* 17 3455
+ 5248 5
+ 5249 1
+ 5248 8
= 5250 5251
all 5252
spec 23 4823 918
spec 5253 142 5254
spec 5247 4946 5255
subst 5245 5170 5157 5178 5256
+ 5241 4967
+ 5243 3460
= 5259 5246
refl 5258
law 5261
subst 5260 4967 4946 5205 5262
= 5154 5209
= 5153 1
+ 142 4823
spec 4936 4823 4937
= 5153 1594
refl 4760
law 5269
subst 5268 2838 4823 5211 5270
subst 5265 5266 5241 5267 5271
refl 5152
law 5273
subst 5264 4760 5241 5272 5274
subst 5155 5258 5242 5263 5275
subst 5155 5242 5157 5257 5276
subst 5155 5157 5132 5240 5277
= 5150 5209
refl 5148
law 5280
subst 5279 2960 4760 918 5281
subst 5151 5152 5132 5278 5282
+ 4946 438
+ 4832 5284
= 1 5150
+ 4832 438
+ 5287 4946
* 17 2099
+ 5289 730
+ 5290 5165
= 5291 1
+ 438 4946
+ 4832 5293
+ 730 5165
+ 5289 5295
+ 5289 1
= 5296 5297
+ 1 730
= 3639 5299
spec 15 438 918
spec 5300 4946 5301
refl 5294
law 5303
subst 5298 5293 5284 5302 5304
+ 5290 1
+ 5289 3639
= 5306 5307
* 127 3455
+ 5309 5
+ 5310 1
+ 5309 8
= 5311 5312
all 5313
spec 23 4832 918
spec 5314 438 5315
spec 5308 4946 5316
subst 5292 5294 5285 5305 5317
+ 5287 4967
+ 5290 3460
= 5320 5306
refl 5319
law 5322
subst 5321 4967 4946 5205 5323
= 5149 1
+ 438 4832
spec 5300 4832 5301
= 5149 3639
spec 5203 5 5204
refl 2960
law 5330
subst 5328 2959 4832 5329 5331
subst 5325 5326 5287 5327 5332
subst 5279 2960 5287 5333 5281
subst 5151 5319 5288 5324 5334
subst 5151 5288 5285 5318 5335
subst 5286 5148 5285 5336 5281
+ 5284 4832
+ 5165 730
+ 5339 5289
= 5340 1
+ 4946 5287
+ 5165 5297
+ 5165 1
+ 5289 5344
= 5343 5345
* 142 3455
+ 5347 8
+ 5347 1
+ 5 5349
= 5348 5350
all 5351
spec 34 4946 918
spec 5352 4832 5353
spec 5346 438 5354
+ 4946 5326
+ 730 5289
+ 5165 5357
= 5358 5344
refl 5356
law 5360
subst 5359 5326 5287 5327 5361
+ 5339 1
+ 5165 3639
= 5363 5364
+ 5347 5
+ 5366 1
= 5367 5348
all 5368
spec 23 4946 918
spec 5369 438 5370
spec 5365 4832 5371
subst 5341 5356 5342 5362 5372
subst 5341 5342 5285 5355 5373
+ 5284 2959
+ 5339 5140
= 5376 5363
refl 5375
law 5378
subst 5377 2959 4832 5329 5379
+ 1 5140
= 5146 5381
= 5145 1
= 5145 3639
refl 5143
law 5385
subst 5384 4967 4946 5205 5386
subst 5383 5293 5284 5302 5387
refl 5144
law 5389
subst 5382 5143 5284 5388 5390
subst 5147 5375 5338 5380 5391
subst 5147 5338 5285 5374 5392
subst 5147 5285 5148 5337 5393
subst 5147 5148 5132 5283 5394
= 5141 5381
refl 5137
law 5397
subst 5396 5136 5143 918 5398
subst 5142 5144 5132 5395 5399
+ 4873 730
+ 4832 5401
= 1 5141
+ 5401 4832
* 142 2099
+ 5405 2077
+ 5406 5289
= 5407 1
+ 4832 730
+ 4873 5409
+ 5405 5297
+ 5405 1
+ 5289 5412
= 5411 5413
* 438 3455
+ 5415 8
+ 5415 1
+ 5 5417
= 5416 5418
all 5419
spec 34 4873 918
spec 5420 4832 5421
spec 5414 730 5422
+ 730 4832
+ 4873 5424
+ 2077 5289
+ 5405 5426
= 5427 5412
+ 2077 1
+ 1 2077
= 5429 5430
spec 15 730 918
spec 5431 4832 5432
refl 5425
law 5434
subst 5428 5424 5409 5433 5435
+ 5406 1
+ 5405 5429
= 5437 5438
+ 5415 5
+ 5440 1
= 5441 5416
all 5442
spec 23 4873 918
spec 5443 730 5444
spec 5439 4832 5445
subst 5408 5425 5410 5436 5446
subst 5408 5410 5402 5423 5447
+ 5401 2959
+ 5406 5140
= 5450 5437
refl 5449
law 5452
subst 5451 2959 4832 5329 5453
= 5139 1
+ 730 4873
spec 5431 4873 5432
= 5139 5429
spec 5203 127 5204
refl 5136
law 5460
subst 5458 4793 4873 5459 5461
subst 5455 5456 5401 5457 5462
subst 5396 5136 5401 5463 5398
subst 5142 5449 5404 5454 5464
subst 5142 5404 5402 5448 5465
subst 5403 5137 5402 5466 5398
+ 4832 4873
+ 730 5468
+ 5289 5405
+ 2077 5470
= 5471 1
+ 4832 5456
+ 2077 5405
+ 5289 5474
= 5475 5297
refl 5473
law 5477
subst 5476 5456 5401 5457 5478
+ 2077 5297
+ 5289 5429
= 5480 5481
+ 2099 8
+ 2099 1
+ 5 5484
= 5483 5485
all 5486
spec 34 730 918
spec 5487 4832 5488
spec 5482 4873 5489
subst 5472 5473 5402 5479 5490
= 5123 5429
= 5122 1
* 2077 5193
+ 17 142
* 2099 5495
= 5496 1
+ 2959 4793
+ 5140 5138
= 5499 1
+ 4832 4793
+ 5289 5138
= 5502 5297
refl 5501
law 5504
subst 5503 4793 4873 5459 5505
+ 1 5138
= 5499 5507
refl 5498
law 5509
subst 5508 2959 4832 5329 5510
subst 5500 5501 5468 5506 5511
* 2099 25
+ 5140 2982
= 5513 5514
spec 5222 5 5223
spec 5515 127 5516
subst 5497 5498 5468 5512 5517
= 5122 2982
spec 4812 5 4813
refl 5129
law 5521
subst 5519 150 5193 5520 5522
subst 5493 5494 5468 5518 5523
refl 5130
law 5525
subst 5492 5129 5468 5524 5526
subst 5135 5469 5402 5491 5527
subst 5135 5402 5137 5467 5528
subst 5135 5137 5132 5400 5529
mp 5133 5134 5530
intro 5531
mp 5127 5128 5532
intro 5533
mp 5121 918 5534
intro 5535
gen 5536
mp 4763 918 5537
intro 5538
dne 5539
mp 5110 918 5540
intro 5541
gen 5542
mp 4766 918 5543
intro 5544
dne 5545
mp 5102 918 5546
intro 5547
gen 5548
mp 445 918 5549
intro 5550
dne 5551
mp 5095 918 5552
intro 5553
gen 5554
mp 448 918 5555
intro 5556
dne 5557
intro 5558
intro 5559
gen 5560
gen 5561
gen 5562
gen 5563
mp 471 5088 5564
intro 5565
+ 127 161
= 474 5567
imp 5568 89
all 5569
imp 5570 89
= 474 161
imp 5572 89
all 5573
imp 5574 89
+ 142 5
= 441 5576
imp 5577 89
all 5578
imp 5579 89
= 441 142
imp 5581 89
all 5582
imp 5583 89
imp 5580 5584
imp 1229 5585
= 1317 18
imp 5587 89
all 5588
imp 5589 89
imp 5590 1325
imp 1330 5591
all 5592
spec 420 127 918
spec 5593 17 5594
spec 5586 163 5595
= 163 163
spec 5573 5 918
mp 5597 5598 1034
intro 5599
mp 5575 5596 5600
= 321 422
spec 5569 1 918
= 472 1
= 1 5567
refl 422
law 5606
subst 5605 422 423 918 5607
+ 0 472
= 1 5609
= 5609 1
+ 0 1856
spec 3 1856 918
= 5609 2
refl 423
law 5615
subst 5614 321 1856 2460 5616
subst 5611 5612 1856 5613 5617
subst 5610 423 1856 5618 5616
subst 5604 1856 423 5619 2460
subst 5604 423 422 5608 5620
mp 5602 5603 5621
intro 5622
mp 5571 5601 5623
mp 499 918 5624
intro 5625
gen 5626
mp 426 918 5627
intro 5628
dne 5629
mp 403 918 5630
intro 5631
gen 5632
mp 429 918 5633
intro 5634
dne 5635
intro 5636
gen 5637
gen 5638
mp 437 5566 5639
intro 5640
+ 5 17
= 321 5642
imp 5643 89
all 5644
imp 5645 89
= 474 18
imp 5647 89
all 5648
imp 5649 89
imp 5650 1198
imp 1790 5651
= 441 18
imp 5653 89
all 5654
imp 5655 89
imp 5656 1229
imp 1224 5657
all 5658
spec 415 17 918
spec 5659 1 5660
spec 5652 5 5661
mp 411 5662 918
spec 3245 1 3246
subst 1198 8 13 5664 918
mp 5646 5663 5665
intro 5666
intro 5667
gen 5668
gen 5669
gen 5670
mp 421 5641 5671
intro 5672
+ 127 17
= 474 5674
imp 5675 89
all 5676
+ 142 127
+ 5678 1
= 5679 142
imp 5680 89
all 5681
imp 5682 89
spec 102 142 918
subst 1330 0 17 975 5684
intro 5685
= 128 0
imp 5687 89
all 5688
imp 5689 89
spec 249 17 918
+ 127 142
+ 5692 1
+ 0 142
= 5693 5694
imp 5695 89
all 5696
imp 5697 89
+ 5576 1
+ 0 5
= 5699 5700
imp 5701 89
all 5702
imp 5703 89
= 143 0
imp 5705 89
all 5706
imp 5707 89
imp 5704 5708
+ 438 5
+ 5710 1
= 5711 18
imp 5712 89
all 5713
imp 5714 89
imp 5715 1598
all 5716
spec 181 17 918
spec 5717 0 5718
spec 5709 127 5719
= 5679 5694
imp 5721 89
all 5722
imp 5723 89
= 5693 5678
imp 5725 89
all 5726
imp 5727 89
+ 142 438
+ 5729 1
+ 438 142
= 5730 5731
imp 5732 89
all 5733
imp 5734 89
+ 5731 1
= 5736 5
imp 5737 89
all 5738
imp 5739 89
= 5730 5
imp 5741 89
all 5742
imp 5743 89
imp 5740 5744
imp 5735 5745
+ 0 127
+ 438 730
+ 5748 1
= 5749 17
imp 5750 89
all 5751
imp 5752 89
= 5749 5
imp 5754 89
all 5755
imp 5756 89
imp 123 5757
imp 5753 5758
all 5759
+ 17 127
spec 140 5761 918
spec 5760 5674 5762
spec 5746 5747 5763
= 5761 5674
= 5692 1
imp 5766 5744
spec 125 5761 918
spec 5767 5674 5768
= 1 5678
spec 4812 17 4813
refl 5674
law 5772
subst 5770 5674 5761 5771 5773
mp 5765 5769 5774
mp 5728 5764 5775
= 143 5694
imp 5777 89
all 5778
imp 5779 89
= 5736 438
imp 5781 89
all 5782
imp 5783 89
imp 1602 5740
imp 5784 5785
+ 730 438
+ 5787 1
= 5788 17
imp 5789 89
all 5790
imp 5791 89
= 5788 5
imp 5793 89
all 5794
imp 5795 89
imp 123 5796
imp 5792 5797
all 5798
spec 140 5674 918
spec 5799 127 5800
spec 5786 5747 5801
mp 5683 5802 918
= 127 5747
= 142 1
imp 5805 1602
spec 125 127 918
spec 5806 5747 5807
= 1 5694
spec 3 127 918
refl 5747
law 5811
subst 5809 5747 127 5810 5812
mp 5804 5808 5813
mp 5780 5803 5814
mp 5724 5776 5815
mp 5698 5720 5816
mp 5690 5691 5817
mp 314 5686 5818
intro 5819
= 3393 142
imp 5821 89
all 5822
imp 5823 89
= 5679 439
imp 5825 89
all 5826
imp 5827 89
= 5736 2230
imp 5829 89
all 5830
imp 5831 89
+ 2230 1
= 5833 5
imp 5834 89
all 5835
imp 5836 89
imp 5837 5740
imp 5832 5838
spec 5799 474 5800
spec 5839 127 5840
= 5674 474
= 5678 1
imp 5843 5740
spec 125 5674 918
spec 5844 474 5845
= 1 439
refl 474
law 5848
subst 5847 474 5674 918 5849
mp 5842 5846 5850
mp 5828 5841 5851
= 1717 142
imp 5853 89
all 5854
imp 5855 89
= 3393 1368
imp 5857 89
all 5858
imp 5859 89
* 730 127
= 5833 5861
imp 5862 89
all 5863
imp 5864 89
+ 5861 1
= 5866 5
imp 5867 89
all 5868
imp 5869 89
imp 5870 5837
imp 5865 5871
+ 4793 1
= 5873 17
imp 5874 89
all 5875
imp 5876 89
= 5873 5
imp 5878 89
all 5879
imp 5880 89
imp 123 5881
imp 5877 5882
all 5883
spec 140 474 918
spec 5884 472 5885
spec 5872 127 5886
= 1594 438
imp 5888 89
all 5889
imp 5890 89
= 3639 730
imp 5892 89
all 5893
imp 5894 89
= 5833 2232
imp 5896 89
all 5897
imp 5898 89
imp 123 5899
imp 5895 5900
= 5429 2077
imp 5902 89
all 5903
imp 5904 89
+ 4967 1
= 5906 2959
imp 5907 89
all 5908
imp 5909 89
imp 123 5910
imp 5905 5911
all 5912
= 5484 127
imp 5914 89
all 5915
imp 5916 89
+ 5140 1
= 5918 163
imp 5919 89
all 5920
imp 5921 89
imp 123 5922
imp 5917 5923
all 5924
all 5925
spec 172 142 918
spec 5926 142 5927
spec 5913 1 5928
spec 5901 5 5929
spec 107 142 918
mp 5891 5930 5931
mp 219 5932 4221
mp 5860 5887 5933
= 472 127
= 1368 1
imp 5936 5870
spec 125 472 918
spec 5937 127 5938
mp 5935 5939 918
mp 5856 5934 5940
mp 5824 5852 5941
mp 5683 5820 5942
mp 2532 918 5943
intro 5944
= 1317 142
imp 5946 89
all 5947
imp 5948 89
spec 5947 1 918
= 2940 5678
+ 1 2232
= 5952 3771
= 2232 142
imp 5953 5954
+ 1 4967
= 5956 13
= 4967 5
imp 5957 5958
all 5959
spec 46 441 918
spec 5960 127 5961
spec 5955 142 5962
= 4457 1
+ 1368 441
+ 5861 2232
= 5966 1
* 438 25
* 730 150
= 5969 1
= 5969 1317
refl 5968
law 5972
subst 5971 25 5 918 5973
subst 5970 439 5678 918 5974
= 1 5969
* 730 128
+ 5861 1317
= 5977 5978
* 2077 8
+ 2959 2838
= 5980 5981
all 5982
spec 74 438 918
spec 5983 17 5984
spec 5979 1 5985
subst 5976 5968 5965 5986 5973
subst 5967 5968 5678 5975 5987
= 4457 5952
= 1 5861
refl 1368
law 5991
subst 5990 1368 142 918 5992
refl 2940
law 5994
subst 5989 142 1368 5993 5995
subst 5964 5965 5678 5988 5996
mp 5951 5963 5997
mp 2529 5950 5998
intro 5999
mp 5949 918 6000
intro 6001
gen 6002
mp 122 918 6003
intro 6004
dne 6005
mp 2532 918 6006
intro 6007
mp 215 5945 6008
intro 6009
dne 6010
mp 2532 918 6011
intro 6012
gen 6013
mp 5677 918 6014
intro 6015
dne 6016
mp 1790 918 6017
intro 6018
gen 6019
mp 402 918 6020
intro 6021
dne 6022
intro 6023
intro 6024
gen 6025
gen 6026
gen 6027
mp 416 5673 6028
intro 6029
mp 383 918 918
intro 6031
intro 6032
mp 385 918 6033
intro 6034
dne 6035
mp 254 918 918
intro 6037
intro 6038
mp 382 6036 6039
intro 6040
dne 6041
mp 254 918 6042
mp 385 918 4508
intro 6044
dne 6045
mp 373 918 6046
imp 377 373
imp 512 6048
all 6049
imp 6050 89
imp 1455 6051
imp 6052 89
imp 6053 89
imp 1984 6054
mp 6053 918 918
intro 6056
intro 6057
mp 6055 918 6058
intro 6059
dne 6060
mp 6050 918 918
intro 6062
intro 6063
mp 6052 6061 6064
intro 6065
dne 6066
spec 6049 1 6067
mp 377 6068 918
mp 373 6069 918
intro 6070
intro 6071
gen 6072
mp 389 6047 6073
intro 6074
mp 392 6043 6075
intro 6076
intro 6077
gen 6078
gen 6079
gen 6080
mp 399 6030 6081
intro 6082
+ 17 51
+ 6084 1
+ 5 51
= 6085 6086
imp 6087 89
all 6088
imp 6089 89
= 5699 18
imp 6091 89
all 6092
imp 6093 89
imp 6094 1675
all 6095
spec 181 5 918
spec 6096 1 6097
spec 179 51 6098
= 184 6086
imp 6100 89
all 6101
imp 6102 89
= 6085 183
imp 6104 89
all 6105
imp 6106 89
+ 127 51
+ 6108 1
= 6109 277
imp 6110 89
all 6111
imp 6112 89
= 6109 5
imp 6114 89
all 6115
imp 6116 89
imp 2710 6117
imp 6113 6118
+ 1 51
+ 142 51
+ 6121 1
= 6122 17
imp 6123 89
all 6124
imp 6125 89
= 6122 5
imp 6127 89
all 6128
imp 6129 89
imp 123 6130
imp 6126 6131
all 6132
spec 140 6086 918
spec 6133 6 6134
spec 6119 6120 6135
= 6086 6
= 6084 1
imp 6138 6117
spec 125 6086 918
spec 6139 6 6140
+ 51 5
= 1 183
= 183 1
spec 3245 51 3246
= 1 6084
s 4728
+ 17 0
s 6148
= 6149 208
refl 6147
law 6151
subst 6150 4728 5 4730 6152
addS 5 0
law 6154
subst 6138 6147 6 6153 6155
refl 6086
law 6157
subst 6146 6086 6 6156 6158
subst 6144 6086 6142 6145 6159
refl 6
law 6161
subst 6143 6 6142 6160 6162
subst 6138 6142 6 6163 6145
mp 6137 6141 6164
mp 6107 6136 6165
= 7 6086
imp 6167 89
all 6168
imp 6169 89
imp 201 2710
imp 3656 6171
= 573 17
imp 6173 89
all 6174
imp 6175 89
imp 123 3598
imp 6176 6177
all 6178
spec 140 6 918
spec 6179 208 6180
spec 6172 6120 6181
mp 188 6182 918
= 208 6120
= 6 1
imp 6185 201
spec 125 208 918
spec 6186 6120 6187
= 1 6086
spec 15 1 918
spec 14 51 6190
refl 6120
law 6192
subst 6189 6120 265 6191 6193
= 6086 1
+ 1 0
s 6196
= 6147 208
add0 1
law 6199
refl 6197
law 6201
subst 6198 6196 1 6200 6202
addS 1 0
law 6204
subst 6195 6197 208 6203 6205
subst 6189 6120 208 6206 6193
subst 6185 6120 265 6191 6207
subst 6185 265 6120 6194 6208
mp 6184 6188 6209
mp 6170 6183 6210
mp 6103 6166 6211
mp 6090 6099 6212
intro 6213
gen 6214
gen 6215
mp 369 6083 6216
intro 6217
imp 333 89
all 6219
imp 6220 89
imp 3167 89
all 6222
imp 6223 89
spec 6222 1 918
imp 546 3167
imp 613 3197
all 6227
imp 3293 3224
all 6229
all 6230
spec 337 127 918
spec 6231 17 6232
spec 6228 5 6233
spec 6226 1 6234
mp 304 6235 918
mp 333 6225 6236
intro 6237
mp 6224 918 6238
intro 6239
gen 6240
mp 306 918 6241
intro 6242
dne 6243
mp 6221 918 6244
intro 6245
gen 6246
mp 309 4247 6247
intro 6248
dne 6249
mp 364 918 6250
intro 6251
= 5 5
imp 206 6253
+ 59 17
= 6255 17
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 201 6260
imp 6261 89
imp 269 6262
imp 6263 89
imp 6254 6264
imp 6265 89
spec 362 5 918
intro 1517
mp 6254 918 6268
mp 6263 6269 4310
intro 6270
mp 6266 6267 6271
intro 6272
mp 364 918 6273
intro 6274
mp 207 6252 6275
intro 6276
dne 6277
gen 6278
gen 6279
mp 366 6218 6280
intro 6281
mp 316 918 4343
mp 299 918 4337
spec 324 5 918
mp 303 918 3308
intro 6286
dne 6287
mp 301 6285 6288
intro 6289
mp 326 6284 6290
intro 6291
intro 6292
mp 330 6283 6293
intro 6294
intro 6295
gen 6296
gen 6297
gen 6298
gen 6299
mp 338 6282 6300
intro 6301
spec 270 1 918
mp 269 6303 918
imp 3073 89
all 6305
imp 6306 89
imp 3086 89
all 6308
imp 6309 89
subst 340 5 208 918 1517
= 7 183
imp 6312 89
all 6313
imp 6314 89
+ 3672 5
= 6316 142
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6315 6321
imp 6322 89
imp 6323 89
all 6324
spec 294 1 918
spec 293 17 6326
+ 3684 1
= 6328 438
imp 6329 89
imp 2694 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
= 7 574
imp 6339 89
all 6340
imp 6341 89
+ 579 1
= 6343 730
imp 6344 89
imp 6342 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
spec 6351 1 918
= 184 277
imp 6355 89
all 6356
imp 6357 89
imp 6358 6318
imp 6359 89
spec 6333 5 918
mp 6358 918 918
mp 6317 6362 918
intro 6363
mp 6360 6361 6364
intro 6365
mp 6335 6354 6366
intro 6367
mp 6353 918 6368
intro 6369
gen 6370
mp 6319 918 6371
intro 6372
dne 6373
intro 6374
mp 6320 918 918
intro 6376
intro 6377
mp 6322 918 6378
intro 6379
dne 6380
mp 6320 6375 6381
intro 6382
mp 6315 918 918
intro 6384
intro 6385
mp 6322 918 6386
intro 6387
dne 6388
mp 6315 6383 6389
intro 6390
mp 6323 6391 918
mp 6338 918 6392
intro 6393
gen 6394
mp 6325 6327 6395
intro 6396
dne 6397
subst 6310 208 5 6311 6398
mp 6307 918 6399
intro 6400
gen 6401
mp 211 6304 6402
intro 6403
dne 6404
intro 6405
gen 6406
gen 6407
mp 313 6302 6408
intro 6409
= 283 183
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 281 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 293 6420
all 6421
= 6316 0
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6315 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
ind 293
+ 58 0
= 6434 0
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 275 6439
imp 6440 89
spec 6430 0 918
spec 275 1 918
mp 275 918 6443
* 208 0
+ 6445 0
= 6446 0
spec 6436 0 918
* 6 0
+ 6449 0
= 6450 1
mul0 208
law 6452
add0 6445
law 6454
subst 6451 6445 0 6453 6455
mp 6447 6448 6456
intro 6457
mp 6438 6444 6458
intro 6459
mp 6441 6442 6460
intro 6461
mp 6432 6433 6462
+ 582 5
= 6464 277
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 2694 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
mp 287 918 918
intro 6475
intro 6476
mp 289 918 6477
intro 6478
dne 6479
* 574 1
+ 6481 5
= 6482 572
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6342 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
= 6 277
imp 6493 89
s 183
+ 6495 1
= 6496 572
imp 6497 89
all 6498
imp 6499 89
+ 582 183
= 6501 277
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
spec 6490 6 918
= 184 572
imp 6510 89
all 6511
imp 6512 89
imp 6144 89
s 277
+ 6515 1
= 6516 5
imp 6517 89
all 6518
imp 6519 89
imp 6514 6520
imp 2710 6521
spec 225 6 918
spec 6522 277 6523
mp 6513 6524 918
mp 6494 6525 918
mp 6500 918 6526
+ 282 6
= 6528 183
spec 6503 1 918
+ 579 183
= 6531 1
s 283
+ 579 17
s 6534
= 6535 208
refl 6533
law 6537
subst 6536 283 17 918 6538
addS 282 5
law 6540
subst 6532 6533 183 6539 6541
mp 6529 6530 6542
intro 6543
mp 6505 6527 6544
intro 6545
mp 6508 6509 6546
intro 6547
mp 6492 918 6548
intro 6549
+ 582 0
= 6551 277
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 3594 6556
imp 6557 89
spec 6490 0 918
spec 275 127 918
mp 3594 918 6560
* 277 208
+ 6562 0
= 6563 183
spec 6553 208 918
+ 4104 0
= 6566 1
+ 282 277
= 3947 1
+ 64 1
+ 64 183
= 6570 6571
= 1 572
subst 6143 6 277 918 6162
refl 277
law 6575
subst 6573 277 6 6574 6576
+ 58 6
refl 6578
law 6579
subst 6572 6 277 6577 6580
subst 6569 6528 183 6542 6581
mulS 277 1
law 6583
add0 6562
law 6585
subst 6567 6562 6568 6584 6586
subst 6567 6568 183 6582 6587
mp 6564 6565 6588
intro 6589
mp 6555 6561 6590
intro 6591
mp 6558 6559 6592
intro 6593
mp 6492 918 6594
intro 6595
mp 6494 6550 6596
intro 6597
dne 6598
mp 6492 918 6599
intro 6600
gen 6601
mp 286 6480 6602
intro 6603
dne 6604
intro 6605
mp 281 918 918
intro 6607
intro 6608
mp 289 918 6609
intro 6610
dne 6611
mp 281 6606 6612
mp 6474 918 6613
intro 6614
gen 6615
mp 292 918 6616
intro 6617
dne 6618
intro 6619
gen 6620
mp 6422 6463 6621
gen 6622
mp 295 6410 6623
intro 6624
gen 4333
mp 276 6625 6626
intro 6627
spec 213 1 918
mp 207 6629 4308
intro 6630
gen 6631
mp 271 6628 6632
intro 6633
mp 102 918 2348
spec 92 1 918
mp 92 918 6636
intro 918
intro 6638
gen 6639
mp 257 6637 6640
intro 6641
mp 260 6635 6642
intro 6643
gen 6644
mp 264 6634 6645
intro 6646
spec 229 1 918
spec 228 0 6648
mp 248 6649 918
mp 112 6650 1069
intro 6651
gen 6652
mp 250 6647 6653
intro 6654
imp 132 89
= 236 235
= 128 142
imp 6658 89
all 6659
imp 6660 89
= 235 984
imp 6662 1302
imp 6661 6663
imp 1675 986
all 6665
spec 241 5 918
spec 6666 17 6667
spec 6664 1 6668
imp 1591 89
imp 6670 2677
spec 221 17 918
spec 6671 5 6672
mp 6656 6673 918
mp 692 6669 6674
* 127 6
= 1 6676
refl 235
law 6678
subst 6677 235 236 918 6679
mp 6657 6675 6680
subst 340 5 17 6681 1517
mp 37 918 6682
intro 6683
= 984 235
= 127 17
imp 6685 6686
imp 147 6687
* 142 208
= 6689 236
imp 6690 3398
imp 1598 6691
all 6692
spec 241 17 918
spec 6693 5 6694
spec 6688 1 6695
mp 132 6696 918
mp 237 6697 918
mp 37 918 6698
intro 6699
mp 6656 6684 6700
intro 6701
dne 6702
intro 6703
gen 6704
gen 6705
gen 6706
mp 245 6655 6707
intro 6708
* 1 6
= 6710 0
= 142 143
+ 142 0
= 1 6713
refl 3116
law 6715
subst 6714 3116 127 3118 6716
subst 6712 0 1 1185 6717
subst 5805 128 17 918 6718
intro 6719
= 6570 0
+ 1855 1
= 6722 0
imp 6723 206
spec 233 64 918
spec 6724 1 6725
+ 1855 5
= 6727 1
* 5 183
= 1 6729
mulS 1 5
law 6731
refl 6710
law 6733
subst 6730 6710 6570 6732 6734
subst 6728 6710 0 918 6735
mp 6721 6726 6736
mp 206 6720 6737
intro 6738
+ 6676 6710
+ 6676 0
= 6740 6741
+ 1 6729
= 6743 6196
= 6729 0
imp 6744 6745
* 17 277
+ 1 6747
= 6748 13
= 6747 5
imp 6749 6750
all 6751
spec 46 6710 918
spec 6752 0 6753
spec 6746 6676 6754
* 142 183
+ 6756 6729
= 6757 1
* 128 6
* 5576 183
= 6760 1
* 17 6
* 127 183
= 6763 1
+ 6756 0
= 1 6765
add0 6676
law 6767
refl 6741
law 6769
subst 6766 6741 6676 6768 6770
= 1 6756
refl 6676
law 6773
subst 6772 6676 6762 918 6774
subst 6764 6676 6741 6771 6775
* 1 183
= 6760 6777
refl 6759
law 6779
subst 6778 128 17 918 6780
subst 6761 6762 6741 6776 6781
+ 1038 127
+ 64 6783
+ 1 6784
= 1 6760
* 5228 6142
+ 5 142
+ 51 17
* 6788 6789
= 6790 1
+ 1 64
+ 6792 6783
+ 5 1855
+ 6794 1
+ 5 6722
= 6795 6796
spec 23 1 918
spec 22 64 6798
spec 6797 6783 6799
* 1 6142
* 127 6142
+ 6801 6802
* 5 6789
* 142 6789
+ 6804 6805
= 6806 1
+ 6792 6802
+ 6794 6805
= 6809 6795
= 6805 1
+ 127 1038
spec 4812 1038 4813
+ 1660 163
+ 1918 161
= 6815 1
+ 127 163
+ 142 161
= 6818 143
refl 6817
law 6820
subst 6819 163 1038 1042 6821
+ 1 161
= 6815 6823
spec 53 127 918
refl 6814
law 6826
subst 6824 1660 127 6825 6827
subst 6816 6817 6812 6822 6828
* 142 265
+ 1918 474
= 6830 6831
* 438 8
+ 439 441
= 6833 6834
all 6835
spec 74 127 918
spec 6836 51 6837
spec 6832 5 6838
subst 6811 6814 6812 6829 6839
subst 6811 6812 6783 6813 6840
refl 6808
law 6842
subst 6810 6802 6783 6841 6843
+ 1 6805
= 6806 6845
= 6804 1
+ 52 64
+ 1127 1855
+ 1 1855
= 6849 6850
spec 53 1 918
refl 6848
law 6853
subst 6851 52 1 6852 6854
* 5 265
+ 1127 59
= 6856 6857
spec 74 1 918
spec 73 51 6859
spec 6858 5 6860
subst 6847 6848 6792 6855 6861
refl 6803
law 6863
subst 6846 6801 6792 6862 6864
subst 6807 6808 6793 6844 6865
* 6788 1
+ 59 474
= 6867 6868
spec 80 1 918
spec 79 127 6870
spec 6869 6142 6871
subst 6791 6803 6793 6866 6872
subst 6791 6793 6785 6800 6873
* 5228 6
* 6788 183
= 6876 6867
refl 6875
law 6878
subst 6877 6 6142 6160 6879
spec 4812 1 4813
subst 6778 128 5228 6881 6780
subst 6761 6875 6787 6880 6882
subst 6761 6787 6785 6874 6883
subst 6786 6759 6785 6884 6780
+ 6783 6792
+ 749 142
+ 6887 6794
= 6888 1
+ 64 127
+ 1 6890
+ 1038 6891
+ 1855 142
+ 5 6893
+ 749 6894
= 6895 1
+ 1038 6890
+ 1 6897
+ 749 6893
+ 5 6899
= 6900 8
+ 749 6722
+ 749 1
+ 1855 6903
= 6902 6904
+ 2072 8
+ 2072 1
+ 5 6907
= 6906 6908
all 6909
spec 34 1038 918
spec 6910 64 6911
spec 6905 127 6912
refl 6898
law 6914
subst 6901 6897 6784 6913 6915
+ 749 8
+ 5 6903
= 6917 6918
spec 6910 1 6911
spec 6919 6890 6920
subst 6896 6898 6785 6916 6921
+ 127 6792
+ 1038 6923
+ 142 6794
+ 749 6925
= 6926 6903
= 6925 1
+ 127 64
+ 1 6929
+ 142 1855
+ 5 6931
= 6932 8
spec 4812 64 4813
refl 6930
law 6935
subst 6933 6929 6890 6934 6936
+ 142 8
+ 5 143
= 6938 6939
+ 438 8
+ 5 1594
= 6941 6942
all 6943
spec 34 127 918
spec 6944 1 6945
spec 6940 64 6946
subst 6928 6930 6891 6937 6947
refl 6924
law 6949
subst 6927 6923 6891 6948 6950
+ 6887 1
+ 749 143
= 6952 6953
+ 2072 5
+ 6955 1
= 6956 6906
all 6957
spec 23 1038 918
spec 6958 127 6959
spec 6954 6792 6960
subst 6889 6924 6892 6951 6961
subst 6889 6892 6785 6922 6962
+ 6783 6710
+ 6887 6729
= 6965 6952
= 6729 1
= 6729 59
subst 6968 6 6142 6160 6734
subst 6967 6801 6792 6862 6969
refl 6964
law 6971
subst 6966 6710 6792 6970 6972
= 6757 6743
= 6756 1
= 6756 474
subst 6976 6 6142 6160 6774
subst 6975 6802 6783 6841 6977
refl 6740
law 6979
subst 6974 6676 6783 6978 6980
subst 6758 6964 6886 6973 6981
subst 6758 6886 6785 6963 6982
subst 6758 6785 6759 6885 6983
subst 6758 6759 6741 6782 6984
mp 6742 6755 6985
mp 6711 6739 6986
mp 6686 918 6987
intro 6988
gen 6989
mp 131 918 6990
intro 6991
dne 6992
intro 6993
intro 6994
gen 6995
gen 6996
gen 6997
mp 242 6709 6998
intro 6999
+ 5 208
= 7001 0
= 208 0
imp 7002 7003
imp 232 7004
all 7005
= 6196 0
imp 7007 4288
ind 232
mp 7008 7009 4304
= 9 0
nz 8
law 7012
s 18
= 7014 1
+ 17 6
= 1 7016
addS 5 1
law 7018
refl 7001
law 7020
subst 7017 7001 9 7019 7021
subst 7015 7001 0 918 7022
mp 7011 7013 7023
intro 7024
dne 7025
intro 7026
intro 7027
gen 7028
mp 7006 7010 7029
gen 7030
mp 234 7000 7031
intro 7032
= 184 17
imp 7034 89
all 7035
imp 7036 89
spec 196 5 918
spec 6179 1 6180
spec 2712 5 7039
imp 616 2710
imp 136 7041
spec 225 5 918
spec 7042 1 7043
mp 123 7044 918
mp 202 7045 918
mp 201 7040 7046
mp 219 7047 918
mp 7037 7038 7048
intro 7049
dne 7050
intro 7051
intro 7052
gen 7053
gen 7054
mp 230 7033 7055
intro 7056
mp 207 6629 918
= 573 127
imp 7059 89
all 7060
imp 7061 89
spec 7060 1 918
+ 572 5
= 7064 1
= 1 148
refl 150
law 7067
subst 7066 150 17 918 7068
subst 315 17 150 7069 974
= 7064 143
+ 51 5228
+ 127 208
+ 142 6
= 1 7074
= 7074 1
+ 127 265
+ 142 6142
= 7078 1
+ 51 128
+ 51 5576
= 7081 265
refl 7080
law 7083
subst 7082 128 5228 6881 7084
+ 142 265
+ 51 143
= 7086 7087
spec 6944 51 6945
spec 7088 1 7089
subst 7079 7080 7072 7085 7090
= 7074 143
refl 7073
law 7093
subst 7092 208 265 6208 7094
subst 7076 7077 7072 7091 7095
subst 7075 7073 7072 7096 7094
+ 51 127
+ 7098 1
+ 51 142
+ 7100 5
= 7101 1
+ 7100 1
= 7103 7087
+ 6142 1
+ 51 8
= 7105 7106
all 7107
spec 23 51 918
spec 7108 127 7109
spec 7104 1 7110
subst 7102 7080 7072 7085 7111
= 7064 13
= 572 1
spec 4812 51 4813
= 1 6121
= 6121 1
s 3116
s 6713
= 7119 208
refl 7118
law 7121
subst 7120 3116 127 3118 7122
addS 127 0
law 7124
subst 7117 7118 277 7123 7125
refl 6108
law 7127
subst 7116 6108 277 7126 7128
subst 7114 6108 7098 7115 7129
refl 594
law 7131
subst 7113 277 7098 7130 7132
subst 7065 7099 7072 7112 7133
subst 7065 7072 7073 7097 7134
subst 7071 208 5 6311 7135
subst 7065 150 17 7070 7136
mp 2703 7063 7137
intro 7138
mp 7062 918 7139
intro 7140
gen 7141
mp 211 7058 7142
intro 7143
dne 7144
mp 2706 918 7145
intro 7146
= 127 128
= 1 3116
add0 17
law 7150
refl 6148
law 7152
subst 7149 6148 17 7151 7153
subst 7148 0 1 1185 7154
subst 3372 25 5 918 7155
mp 37 918 7156
intro 7157
dne 7158
mp 2706 918 7159
intro 7160
mp 207 7147 7161
intro 7162
dne 7163
mp 2706 918 7164
intro 7165
gen 7166
mp 122 918 7167
intro 7168
dne 7169
intro 7170
intro 7171
gen 7172
gen 7173
mp 226 7057 7174
intro 7175
imp 201 89
= 8 183
imp 7178 89
all 7179
imp 7180 89
imp 7177 7181
all 7182
imp 221 7183
all 7184
imp 112 89
imp 7186 248
all 7187
ind 221
mp 112 918 1069
intro 7190
dne 7191
intro 7192
gen 7193
mp 7188 7189 7194
= 8 572
imp 7196 89
all 7197
imp 7198 89
spec 190 1 918
spec 189 17 7200
spec 6671 1 918
imp 1591 3622
spec 190 17 918
spec 7203 1 7204
mp 136 7205 918
subst 3598 208 5 6311 7206
mp 2706 918 7207
intro 7208
mp 4217 7202 7209
mp 1497 7201 7210
subst 7199 208 5 6311 7211
mp 2606 918 7212
intro 7213
gen 7214
mp 211 7058 7215
intro 7216
dne 7217
mp 7181 918 7218
intro 7219
= 8 277
imp 7221 89
all 7222
imp 7223 89
spec 112 6 918
subst 7224 0 1 1185 7225
mp 7181 918 7226
intro 7227
mp 207 7220 7228
intro 7229
dne 7230
intro 7231
gen 7232
intro 7233
gen 7234
mp 7185 7195 7235
mp 222 7176 7236
intro 7237
imp 7003 89
= 6 208
imp 7240 89
all 7241
imp 7242 89
imp 7239 7243
imp 213 7244
all 7245
imp 4288 89
= 0 208
imp 7248 89
all 7249
imp 7250 89
imp 7247 7251
ind 213
mp 4288 918 1072
intro 7254
dne 7255
intro 7256
mp 7252 7253 7257
= 208 208
spec 7241 1 918
refl 208
law 7261
mp 7259 7260 7262
intro 7263
intro 7264
intro 7265
gen 7266
mp 7246 7258 7267
mp 214 7238 7268
intro 7269
mp 201 7040 918
spec 125 1 918
spec 124 5 7272
subst 340 5 1 918 1517
mp 881 7273 7274
mp 219 7271 7275
mp 7037 7038 7276
intro 7277
intro 7278
gen 7279
gen 7280
mp 205 7270 7281
intro 7282
nz 1
law 7284
= 7001 4728
+ 1 6
= 7287 6196
= 6 0
imp 7288 7289
+ 1 183
= 7291 13
= 183 5
imp 7292 7293
all 7294
spec 46 208 918
spec 7295 0 7296
spec 7290 5 7297
= 7016 1
+ 183 5
= 7300 1
= 1 6148
refl 4728
law 7303
subst 7302 4728 5 4730 7304
subst 7301 5 4728 7305 918
+ 51 13
= 1 7300
+ 6789 5
= 7309 1
+ 51 18
= 7311 265
refl 7106
law 7313
subst 7312 8 13 5664 7314
+ 6789 1
+ 51 25
= 7316 7317
spec 7108 5 7109
spec 7318 1 7319
subst 7310 7106 7307 7315 7320
= 7300 13
refl 7
law 7323
subst 7322 6 6142 6160 7324
subst 7301 7105 7307 7321 7325
subst 7308 7 7307 7326 7324
+ 5 265
+ 17 6142
= 7329 1
+ 17 265
= 7331 7317
+ 127 8
+ 5 128
= 7333 7334
all 7335
spec 34 5 918
spec 7336 51 7337
spec 7332 1 7338
subst 7330 7106 7307 7315 7339
= 7016 25
subst 7341 208 265 6208 7021
subst 7299 7328 7307 7340 7342
subst 7299 7307 7 7327 7343
subst 7299 7 4728 7306 7344
mp 7286 7298 7345
mp 7003 7285 7346
mp 89 918 7347
intro 7348
gen 7349
mp 194 918 7350
intro 7351
dne 7352
intro 7353
gen 7354
mp 197 7283 7355
intro 7356
spec 3654 1 918
+ 277 5
= 7359 208
= 1 150
refl 25
law 7362
subst 7361 25 5 918 7363
subst 340 5 25 7364 1517
= 7359 1
+ 51 42
s 25
s 150
= 1 7369
= 7369 1
+ 42 51
+ 5193 51
= 7373 1
+ 1 6789
= 7328 7106
spec 34 1 918
spec 33 51 7377
spec 7376 17 7378
+ 1 6084
+ 5 6108
= 7381 8
spec 5229 51 5230
refl 7380
law 7384
subst 7382 6084 6789 7383 7385
+ 5193 1
= 7387 7334
spec 22 17 6798
spec 7388 51 7389
subst 7374 7380 7375 7386 7390
subst 7374 7375 7367 7379 7391
s 42
= 1 7373
+ 42 0
s 7395
+ 5193 0
s 7397
= 7398 208
add0 42
law 7400
refl 7396
law 7402
subst 7399 7395 42 7401 7403
addS 42 0
law 7405
subst 7374 7396 7393 7404 7406
refl 7372
law 7408
subst 7394 7372 7393 7407 7409
= 7369 208
refl 7368
law 7412
subst 7411 25 42 5231 7413
subst 7371 7393 7372 7410 7414
subst 7371 7372 7367 7392 7415
subst 7370 7368 7367 7416 7413
+ 7098 5
= 7418 1
+ 51 150
= 7420 265
refl 7317
law 7422
subst 7421 25 42 5231 7423
= 7099 7080
spec 7108 17 7109
spec 7425 1 7426
subst 7419 7317 7367 7424 7427
= 7359 13
= 277 1
= 1 6108
= 6108 1
= 7118 208
refl 6149
law 7434
subst 7433 6148 17 7151 7435
addS 17 0
law 7437
subst 7432 6149 183 7436 7438
refl 6084
law 7440
subst 7431 6084 183 7439 7441
subst 7430 6084 6789 7383 7442
refl 184
law 7444
subst 7429 183 6789 7443 7445
subst 7366 7316 7367 7428 7446
subst 7366 7367 7368 7417 7447
subst 7360 25 5 7365 7448
mp 185 7358 7449
intro 7450
mp 3656 918 7451
intro 7452
gen 7453
mp 122 918 7454
intro 7455
dne 7456
intro 7457
gen 7458
gen 7459
mp 191 7357 7460
intro 7461
spec 145 1 918
+ 128 5
= 7464 18
= 5699 128
= 5576 127
imp 7466 7467
+ 438 17
+ 7469 1
= 7470 8
= 7469 5
imp 7471 7472
all 7473
spec 40 128 918
spec 7474 17 7475
spec 7468 5 7476
+ 5576 17
= 7478 1
+ 1 5193
+ 148 5
= 1 7481
= 7481 1
+ 5495 5
= 7484 1
+ 5 5228
spec 7336 1 7337
spec 32 127 7487
+ 17 5576
= 7489 25
refl 7334
law 7491
subst 7490 128 5228 6881 7492
+ 5495 1
+ 17 143
= 7494 7495
= 174 7333
all 7497
spec 23 5 918
spec 7498 127 7499
spec 7496 1 7500
subst 7485 7334 7486 7493 7501
subst 7485 7486 7480 7488 7502
= 7481 13
refl 174
law 7505
subst 7504 150 5193 5520 7506
subst 7483 7387 7480 7503 7507
subst 7482 174 7480 7508 7506
+ 5228 5
+ 6788 17
= 7511 1
+ 1 150
+ 5 148
= 7514 8
refl 7513
law 7516
subst 7515 150 5193 5520 7517
+ 6788 1
= 7519 6939
spec 22 127 6798
spec 7520 5 7521
subst 7512 7513 7480 7518 7522
= 7478 42
refl 7464
law 7525
subst 7524 128 5228 6881 7526
subst 7479 7510 7480 7523 7527
subst 7479 7480 174 7509 7528
subst 7479 174 18 918 7529
mp 7465 7477 7530
mp 129 7463 7531
intro 7532
mp 147 918 7533
intro 7534
gen 7535
mp 177 918 7536
intro 7537
dne 7538
intro 7539
gen 7540
gen 7541
gen 7542
mp 182 7462 7543
intro 7544
+ 1354 1
= 7546 161
imp 7547 89
all 7548
imp 7549 89
* 730 142
+ 7551 1
= 7552 1354
imp 7553 89
all 7554
imp 7555 89
+ 1038 474
+ 1354 7557
= 7558 161
spec 7554 7557 918
+ 749 64
+ 7551 7561
= 7562 1856
+ 730 17
= 1 7564
refl 5710
law 7566
subst 7565 5710 142 918 7567
subst 1210 142 5710 7568 3785
* 7564 5
+ 749 7570
+ 7551 7571
* 7564 1
= 7572 7573
= 1 5576
refl 128
law 7576
subst 7575 128 17 918 7577
subst 315 17 128 7578 974
= 7572 1
+ 1038 2072
+ 1403 7581
+ 64 7582
* 5710 128
* 7564 5576
= 1 7585
= 7585 1
+ 5 438
* 7588 5228
+ 17 730
* 7590 6788
= 7591 1
+ 64 1038
+ 1403 2072
+ 7593 7594
+ 1855 749
+ 4944 2083
+ 7596 7597
= 7598 1
+ 1038 7594
+ 64 7600
+ 749 7597
+ 1855 7602
= 7603 6722
+ 4944 1
+ 749 7605
+ 4944 6903
= 7606 7607
spec 6910 1403 6911
spec 7608 2072 7609
refl 7601
law 7611
subst 7604 7600 7582 7610 7612
+ 7596 1
= 7614 6904
+ 754 5
+ 7616 1
+ 754 8
= 7617 7618
all 7619
spec 23 64 918
spec 7620 1038 7621
spec 7615 7594 7622
subst 7599 7601 7583 7613 7623
* 5 5228
* 438 5228
+ 7625 7626
* 17 6788
* 730 6788
+ 7628 7629
= 7630 1
+ 7593 7626
+ 7596 7629
= 7633 7614
= 7629 1
+ 441 1354
+ 2232 7551
= 7637 1
+ 1403 1354
+ 4944 7551
= 7640 7605
= 1317 4830
spec 66 438 918
spec 7642 127 7643
refl 7639
law 7645
subst 7641 1354 2072 7644 7646
+ 1 7551
= 7637 7648
spec 7642 1 7643
refl 7636
law 7651
subst 7649 441 1403 7650 7652
subst 7638 7639 7594 7647 7653
* 730 8
+ 2232 1317
= 7655 7656
spec 5983 1 5984
spec 7657 127 7658
subst 7635 7636 7594 7654 7659
refl 7632
law 7661
subst 7634 7626 7594 7660 7662
+ 1 7629
= 7630 7664
= 7628 1
+ 59 1038
+ 69 749
+ 1 749
= 7668 7669
refl 7667
law 7671
subst 7670 59 64 1785 7672
* 127 8
+ 163 321
= 7674 7675
all 7676
spec 74 5 918
spec 7677 1 7678
spec 72 127 7679
subst 7666 7667 7593 7673 7680
refl 7627
law 7682
subst 7665 7625 7593 7681 7683
subst 7631 7632 7595 7663 7684
* 7590 1
+ 70 1317
= 7686 7687
* 150 1
+ 321 59
= 7689 7690
all 7691
spec 80 5 918
spec 7692 438 7693
spec 7688 5228 7694
subst 7592 7627 7595 7685 7695
subst 7592 7595 7583 7624 7696
* 7588 128
* 7590 5576
= 7699 7686
refl 7698
law 7701
subst 7700 128 5228 6881 7702
* 1 5576
= 7585 7704
spec 5300 5 5301
refl 7584
law 7707
subst 7705 5710 7588 7706 7708
subst 7587 7698 7589 7703 7709
subst 7587 7589 7583 7697 7710
subst 7586 7584 7583 7711 7708
+ 1403 1038
+ 64 7713
+ 2072 7714
+ 4944 749
+ 1855 7716
+ 2083 7717
= 7718 1
+ 2072 7713
+ 64 7720
+ 2083 7716
+ 1855 7722
= 7723 6722
= 7722 1
+ 2072 1038
+ 1403 7726
+ 2083 749
+ 4944 7728
= 7729 7605
+ 2083 1
+ 1 2083
= 7731 7732
spec 15 2072 918
spec 7733 1038 7734
refl 7727
law 7736
subst 7730 7726 7581 7735 7737
+ 2083 7605
+ 4944 7731
= 7739 7740
+ 2182 8
+ 2182 1
+ 5 7743
= 7742 7744
all 7745
spec 34 2072 918
spec 7746 1403 7747
spec 7741 1038 7748
subst 7725 7727 7582 7738 7749
refl 7721
law 7751
subst 7724 7720 7582 7750 7752
+ 2083 6722
+ 1855 7731
= 7754 7755
spec 7746 64 7747
spec 7756 7713 7757
subst 7719 7721 7583 7753 7758
* 5710 1
+ 1038 7760
+ 2072 7761
+ 2083 7571
= 7763 7731
= 7571 1
+ 64 1403
+ 1038 7766
+ 1855 4944
+ 749 7768
= 7769 1
+ 1038 1403
+ 64 7771
+ 749 4944
+ 1855 7773
= 7774 6722
= 6903 7669
spec 15 1038 918
spec 7776 1403 7777
refl 7772
law 7779
subst 7775 7771 7713 7778 7780
spec 6905 1403 6912
subst 7770 7772 7714 7781 7782
= 7571 6903
= 7570 1
* 7588 1
* 7590 5
= 7787 1
+ 59 441
+ 69 2232
= 7790 1
+ 64 441
+ 1855 2232
= 7793 6722
refl 7792
law 7795
subst 7794 441 1403 7650 7796
= 7790 5952
refl 7789
law 7799
subst 7798 59 64 1785 7800
subst 7791 7792 7766 7797 7801
spec 7688 1 7694
subst 7788 7789 7766 7802 7803
= 7570 64
refl 7760
law 7806
subst 7805 5710 7588 7706 7807
subst 7785 7786 7766 7804 7808
refl 7761
law 7810
subst 7784 7760 7766 7809 7811
subst 7765 7767 7714 7783 7812
refl 7762
law 7814
subst 7764 7761 7714 7813 7815
+ 1 7571
= 7572 7817
+ 1354 7761
refl 7819
law 7820
subst 7818 1354 2072 7644 7821
subst 7580 7762 7715 7816 7822
subst 7580 7715 7583 7759 7823
subst 7580 7583 7584 7712 7824
subst 7574 128 17 7579 7825
subst 7563 5710 142 7569 7826
mp 7559 7560 7827
intro 7828
mp 7556 918 7829
intro 7830
gen 7831
mp 131 918 7832
intro 7833
dne 7834
mp 7550 918 7835
intro 7836
gen 7837
mp 146 918 7838
intro 7839
dne 7840
intro 7841
intro 7842
gen 7843
gen 7844
gen 7845
gen 7846
mp 173 7545 7847
intro 7848
+ 438 127
+ 7850 1
= 7851 148
imp 7852 89
all 7853
imp 7854 89
+ 730 142
+ 7856 1
= 7857 7850
imp 7858 89
all 7859
imp 7860 89
+ 7850 8
= 7862 148
spec 7859 8 918
+ 7856 18
= 7865 5228
+ 7564 1
= 7865 7867
= 7865 1
+ 127 438
+ 5 7870
+ 1 7871
+ 5710 128
+ 7564 5576
= 1 7874
= 7874 1
+ 7588 5228
+ 7590 6788
= 7878 1
+ 1 7870
+ 5 7880
spec 32 7870 7487
+ 438 5228
+ 5 7883
+ 730 6788
+ 17 7885
= 7886 25
= 7885 1
+ 1 7850
+ 5 7856
= 7890 8
spec 5300 127 5301
refl 7889
law 7893
subst 7891 7850 7870 7892 7894
+ 2077 8
+ 5 5429
= 7896 7897
all 7898
spec 34 438 918
spec 7899 1 7900
spec 5184 127 7901
subst 7888 7889 7880 7895 7902
refl 7884
law 7904
subst 7887 7883 7880 7903 7905
+ 7590 1
+ 17 3639
= 7907 7908
spec 7498 438 7499
spec 7909 5228 7910
subst 7879 7884 7881 7906 7911
subst 7879 7881 7872 7882 7912
+ 7588 128
+ 7590 5576
= 7915 7907
refl 7914
law 7917
subst 7916 128 5228 6881 7918
+ 1 5576
= 7874 7920
refl 7873
law 7922
subst 7921 5710 7588 7706 7923
subst 7876 7914 7877 7919 7924
subst 7876 7877 7872 7913 7925
subst 7875 7873 7872 7926 7923
+ 7870 13
+ 142 730
+ 7929 5642
= 7930 1
+ 1 7588
+ 127 7932
+ 5 7590
+ 142 7934
= 7935 1
+ 127 7588
+ 1 7937
+ 142 7590
+ 5 7939
= 7940 8
+ 142 25
= 7942 7495
spec 6944 5 6945
spec 7943 438 7944
refl 7938
law 7946
subst 7941 7937 7871 7945 7947
spec 6940 7588 6946
subst 7936 7938 7872 7948 7949
+ 438 13
+ 127 7951
+ 730 5642
+ 142 7953
= 7954 143
= 7953 1
+ 1 5710
+ 5 7564
= 7958 8
refl 7957
law 7960
subst 7959 5710 7588 7706 7961
spec 5184 5 7901
subst 7956 7957 7932 7962 7963
refl 7952
law 7965
subst 7955 7951 7932 7964 7966
+ 7929 1
+ 142 3639
= 7968 7969
= 5711 6941
all 7971
spec 23 127 918
spec 7972 438 7973
spec 7970 13 7974
subst 7931 7952 7933 7967 7975
subst 7931 7933 7872 7950 7976
+ 7870 8
+ 7929 18
= 7979 7968
refl 7978
law 7981
subst 7980 8 13 5664 7982
+ 1 18
= 7865 7984
refl 7862
law 7986
subst 7985 7850 7870 7892 7987
subst 7869 7978 7928 7983 7988
subst 7869 7928 7872 7977 7989
subst 7869 7872 7873 7927 7990
subst 7868 128 17 7579 7991
subst 7866 5710 142 7569 7992
mp 7863 7864 7993
intro 7994
mp 7861 918 7995
intro 7996
gen 7997
mp 131 918 7998
intro 7999
dne 8000
mp 7855 918 8001
intro 8002
gen 8003
mp 146 918 8004
intro 8005
dne 8006
intro 8007
intro 8008
gen 8009
gen 8010
gen 8011
gen 8012
mp 160 7849 8013
intro 8014
= 6938 17
spec 1714 8 918
+ 438 18
= 8018 1
= 8018 13
= 1 7469
refl 5576
law 8022
subst 8021 5576 127 918 8023
subst 1002 127 5576 8024 1004
+ 1 6788
+ 7469 5
= 1 8027
= 8027 1
+ 17 438
+ 8030 5
= 8031 1
+ 5 3771
spec 32 142 7487
+ 17 5710
= 8035 25
spec 4936 1 4937
refl 6939
law 8038
subst 8036 143 3771 8037 8039
+ 8030 1
+ 17 1594
= 8041 8042
spec 7498 142 7499
spec 8043 1 8044
subst 8032 6939 8033 8040 8045
subst 8032 8033 8026 8034 8046
= 8027 13
spec 4936 5 4937
refl 5699
law 8050
subst 8048 5576 6788 8049 8051
subst 8029 7519 8026 8047 8052
subst 8028 5699 8026 8053 8051
+ 142 13
+ 438 5642
= 8056 1
+ 5 7469
= 8058 8
refl 7920
law 8060
subst 8059 5576 6788 8049 8061
spec 5185 1 5186
spec 6943 5 8063
subst 8057 7920 8026 8062 8064
= 8018 1594
refl 6938
law 8067
subst 8066 8 13 5664 8068
subst 8019 8055 8026 8065 8069
subst 8019 8026 5699 8054 8070
subst 8020 5576 127 8025 8071
subst 8019 128 17 7579 8072
mp 8016 8017 8073
intro 8074
mp 1716 918 8075
intro 8076
gen 8077
mp 131 918 8078
intro 8079
dne 8080
mp 1675 918 8081
intro 8082
gen 8083
mp 131 918 8084
intro 8085
dne 8086
intro 8087
intro 8088
gen 8089
gen 8090
gen 8091
mp 141 8015 8092
intro 8093
= 4728 1
spec 121 0 918
= 6148 1
subst 8097 5 1 918 4730
mp 8095 8096 8098
intro 8099
intro 8100
gen 8101
gen 8102
mp 126 8094 8103
intro 8104
= 6120 208
spec 115 51 918
= 1 6
subst 8108 208 265 6208 7262
subst 6195 265 208 8109 6191
mp 8106 8107 8110
intro 8111
gen 8112
mp 118 8105 8113
intro 8114
spec 110 1 918
mp 3 8116 3323
intro 8117
gen 8118
mp 113 8115 8119
intro 8120
= 6196 1
spec 105 0 918
mp 8122 8123 6200
intro 8124
gen 8125
mp 108 8121 8126
intro 8127
* 1 0
= 8129 0
spec 100 0 918
mul0 1
law 8132
mp 8130 8131 8133
intro 8134
gen 8135
mp 103 8128 8136
intro 8137
spec 95 1 918
spec 56 1 918
mp 56 8139 8140
intro 8141
gen 8142
mp 98 8138 8143
intro 8144
spec 90 51 918
mp 53 8146 6852
intro 8147
gen 8148
mp 93 8145 8149
intro 8150
* 69 208
* 17 236
= 8152 8153
imp 84 8154
all 8155
* 59 0
* 5 8129
= 8157 8158
ind 84
* 69 0
= 8161 1
= 1625 70
= 1 4290
refl 8129
law 8165
subst 8164 8129 0 8133 8166
refl 4290
law 8168
subst 8163 0 8129 8167 8169
= 1 1625
mul0 5
law 8172
subst 8171 4290 0 8173 8169
subst 946 4290 8158 8170 8174
mul0 59
law 8176
subst 8162 0 8158 8175 8177
mp 8159 8160 8178
* 541 6
= 8180 1
+ 82 69
* 541 5
+ 8183 541
= 8184 1
+ 83 69
* 127 69
+ 8187 541
= 8188 1
+ 59 5
* 17 8190
+ 69 17
* 127 8192
= 8193 321
= 1 6762
mulS 5 1
law 8196
refl 236
law 8198
subst 8195 236 8190 8197 8199
refl 8191
law 8201
subst 8194 8190 236 8200 8202
= 1 8193
* 127 300
+ 8187 321
= 8205 8206
* 142 8
+ 472 474
= 8208 8209
all 8210
spec 74 17 918
spec 8211 59 8212
spec 8207 5 8213
subst 8204 8191 8186 8214 8202
subst 8189 8191 8153 8203 8215
+ 1 541
= 8184 8217
refl 8182
law 8219
subst 8218 82 83 918 8220
subst 8185 8186 8153 8216 8221
mulS 69 1
law 8223
subst 8181 8182 8153 8222 8224
intro 8225
gen 8226
mp 8156 8179 8227
gen 8228
gen 8229
mp 87 8151 8230
intro 8231
* 5674 5
= 8233 1
* 1 18
* 5 5674
= 8236 1
+ 1007 64
+ 1038 1855
= 8239 1
+ 70 64
+ 163 1855
= 8242 1571
spec 66 1 918
spec 65 5 8244
refl 8241
law 8246
subst 8243 64 59 8245 8247
= 8239 6850
spec 65 17 8244
refl 8238
law 8251
subst 8249 1007 70 8250 8252
subst 8240 8241 77 8248 8253
* 5 128
+ 1038 59
= 8255 8256
spec 73 17 6859
spec 8257 5 8258
subst 8237 8238 77 8254 8259
* 5674 1
* 1 5674
= 8261 8262
spec 66 18 918
spec 8263 1 8264
subst 8234 8235 77 8260 8265
gen 8266
gen 8267
gen 8268
mp 81 8232 8269
intro 8270
* 17 7001
+ 69 235
= 8272 8273
imp 72 8274
all 8275
* 5 6196
+ 59 4290
= 8277 8278
ind 72
* 17 4728
= 8281 1
= 69 1
+ 59 0
+ 69 0
= 8285 300
refl 8284
law 8287
subst 8286 0 4290 8174 8288
= 1 8285
add0 59
law 8291
subst 8290 8284 59 8292 8288
subst 8283 8284 8278 8289 8293
= 8281 70
refl 8277
law 8296
subst 8295 6196 1 6200 8297
subst 8282 59 8278 8294 8298
mp 8279 8280 8299
* 127 7016
= 8301 1
* 17 9
* 127 7014
= 8304 1
+ 68 17
* 127 18
+ 8307 127
= 8308 1
+ 71 17
+ 541 163
+ 8311 127
= 8312 1
+ 70 17
+ 69 8314
+ 163 127
+ 541 8316
= 8317 542
mulS 17 1
law 8319
subst 6677 235 8314 8320 6679
refl 8315
law 8322
subst 8318 8314 235 8321 8323
+ 8311 1
+ 541 1571
= 8325 8326
+ 3379 1
+ 599 8
= 8328 8329
all 8330
spec 23 69 918
spec 8331 70 8332
spec 8327 17 8333
subst 8313 8315 8273 8324 8334
= 8308 5228
refl 8306
law 8337
subst 8336 68 71 918 8338
subst 8309 8310 8273 8335 8339
mulS 17 8
law 8341
subst 8305 8306 8273 8340 8342
= 8301 321
refl 8272
law 8345
subst 8344 7001 9 7019 8346
subst 8302 8303 8273 8343 8347
intro 8348
gen 8349
mp 8276 8300 8350
gen 8351
gen 8352
mp 75 8271 8353
intro 8354
* 208 5
= 236 8356
imp 65 8357
all 8358
= 8129 48
ind 65
= 4290 1
subst 1556 48 0 1554 1558
subst 8362 0 48 8363 8133
mp 8360 8361 8364
= 6762 1
= 8192 1
+ 64 5
* 6 17
= 1 8369
spec 62 1 918
spec 61 5 8371
refl 8356
law 8373
subst 8370 8356 8368 8372 8374
= 8192 42
refl 8190
law 8377
subst 8376 59 64 918 8378
subst 8367 8368 8356 8375 8379
subst 8366 8190 8356 8380 8197
intro 8381
gen 8382
mp 8359 8365 8383
gen 8384
mp 67 8355 8385
intro 8386
* 6 208
+ 236 208
= 8388 8389
imp 61 8390
all 8391
+ 8129 0
= 6445 8393
ind 61
= 6449 1
+ 4290 0
= 1 8397
add0 8129
law 8399
refl 8393
law 8401
subst 8398 8393 8129 8400 8402
subst 946 8129 8393 8403 8167
subst 8396 0 8393 8404 6453
mp 8394 8395 8405
* 183 6
= 8407 1
+ 3669 183
= 8409 1
+ 60 6
+ 69 5
+ 8412 183
= 8413 1
+ 60 5
s 8415
+ 8412 17
s 8417
= 8418 1
+ 8190 1
s 8420
+ 8192 5
s 8422
= 8423 1
+ 8190 208
+ 8192 6
= 8426 7287
refl 8425
law 8428
subst 8427 8190 236 8200 8429
= 1 8426
addS 8190 1
law 8432
subst 8431 8425 8421 8433 8429
subst 8424 8425 8389 8430 8434
= 8418 208
+ 8412 1
+ 300 5
= 8437 8438
+ 3314 1
+ 542 5
= 8440 8441
all 8442
spec 29 59 918
spec 8443 1 8444
spec 8439 5 8445
refl 8416
law 8447
subst 8436 8415 8420 8446 8448
subst 8419 8421 8389 8435 8449
addS 60 5
law 8451
subst 8414 8416 8389 8450 8452
= 8409 7291
subst 8454 58 60 918 6580
subst 8410 8411 8389 8453 8455
mulS 6 1
law 8457
subst 8408 6578 8389 8456 8458
intro 8459
gen 8460
mp 8392 8406 8461
gen 8462
mp 63 8387 8463
intro 8464
= 979 208
imp 56 8466
all 8467
* 51 0
= 8469 0
ind 56
mul0 51
law 8472
mp 8470 8471 8473
* 51 6
= 8475 1
+ 55 51
* 51 5
+ 8478 51
= 8479 1
+ 55 0
s 8481
+ 8478 0
s 8483
= 8484 1
s 55
s 8478
= 8487 208
refl 8486
law 8489
subst 8488 55 1 918 8490
= 8484 208
add0 55
law 8493
refl 8482
law 8495
subst 8492 8481 55 8494 8496
subst 8485 8486 208 8491 8497
addS 55 0
law 8499
subst 8480 8482 208 8498 8500
mulS 51 1
law 8502
subst 8476 8477 208 8501 8503
intro 8504
gen 8505
mp 8468 8474 8506
mp 57 8465 8507
intro 8508
= 1127 1
+ 8129 1
+ 4290 5
= 8512 1
= 8512 13
refl 8511
law 8515
subst 8514 8129 0 8133 8516
subst 8513 2 1 3323 8517
mulS 1 0
law 8519
subst 8510 8511 1 8518 8520
gen 8521
mp 54 8509 8522
intro 8523
* 0 208
= 8525 0
imp 49 8526
all 8527
= 1102 0
ind 49
mp 8529 8530 1116
* 0 6
= 8532 1
+ 48 0
+ 1555 0
= 8535 1
add0 48
law 8537
subst 8536 48 0 918 8538
mulS 0 1
law 8540
subst 8533 8534 0 8539 8541
intro 8542
gen 8543
mp 8528 8531 8544
mp 50 8524 8545
intro 8546
= 128 25
imp 8548 6686
= 143 8
imp 8550 3398
all 8551
spec 40 17 918
spec 8552 5 8553
spec 8549 1 8554
= 150 1
= 5193 1
spec 14 5 6190
subst 8557 13 8 8558 918
subst 8556 42 8 8559 5231
mp 36 8555 8560
intro 8561
gen 8562
gen 8563
gen 8564
mp 47 8547 8565
intro 8566
+ 17 208
= 8568 7001
imp 8569 37
imp 38 8570
all 8571
= 4728 6196
imp 8573 119
ind 38
subst 8097 6196 1 6200 918
subst 615 4728 1 8576 7305
intro 8577
mp 8574 8575 8578
= 7368 9
inj 25 8
law 8581
+ 127 6
= 8583 1
subst 8584 7001 9 7019 918
= 1 8583
addS 17 1
law 8587
refl 8568
law 8589
subst 8586 8568 7368 8588 8590
subst 7371 8568 9 8585 8591
mp 8580 8582 8592
mp 36 918 8593
intro 8594
intro 8595
gen 8596
mp 8572 8579 8597
gen 8598
gen 8599
mp 41 8567 8600
intro 8601
+ 127 18
= 8603 1
+ 5674 5
= 8605 1
+ 5642 1
+ 5761 1
+ 17 128
= 8608 8609
spec 7498 17 7499
spec 8610 1 8611
= 8605 13
spec 5229 5 5230
refl 19
law 8615
subst 8613 18 5642 8614 8616
subst 8606 8607 31 8612 8617
= 1 8605
+ 5674 1
+ 127 25
= 8620 8621
= 5699 6938
all 8623
spec 23 17 918
spec 8624 5 8625
spec 8622 1 8626
subst 8619 19 20 8627 8616
subst 8604 19 31 8618 8628
gen 8629
gen 8630
gen 8631
mp 35 8602 8632
intro 8633
+ 17 13
+ 150 17
= 1 8636
spec 8624 1 8625
spec 7497 5 8638
refl 26
law 8640
subst 8637 26 8635 8639 8641
= 8603 128
refl 20
law 8644
subst 8643 8 13 5664 8645
subst 8604 8635 26 8642 8646
subst 8606 20 26 8647 8627
gen 8648
gen 8649
gen 8650
mp 30 8634 8651
intro 8652
+ 18 208
+ 17 7001
= 8654 8655
imp 21 8656
all 8657
+ 8 0
+ 5 6196
= 8659 8660
ind 21
+ 18 0
= 8663 1
= 18 25
= 1 4728
refl 6196
law 8667
subst 8666 6196 1 6200 8668
refl 8
law 8670
subst 8665 1 6196 8669 8671
add0 8
law 8673
subst 8664 8 8660 8672 8674
mp 8661 8662 8675
+ 5674 6
= 8677 1
s 19
s 8605
= 8680 1
s 20
s 8603
= 8683 1
+ 17 9
+ 127 7014
= 8686 128
refl 8685
law 8688
subst 8687 9 7001 7022 8689
= 1 8686
addS 17 8
law 8692
subst 8691 8685 8682 8693 8689
subst 8684 8685 8655 8690 8694
= 8680 208
refl 8679
law 8697
subst 8696 19 20 918 8698
subst 8681 8682 8655 8695 8699
addS 18 1
law 8701
subst 8678 8679 8655 8700 8702
intro 8703
gen 8704
mp 8658 8676 8705
gen 8706
gen 8707
mp 24 8653 8708
intro 8709
+ 208 5
= 7001 8711
imp 14 8712
all 8713
= 6196 2
ind 14
= 1 5700
refl 2
law 8718
subst 8717 2 1 3323 8719
subst 8095 1 2 8720 6200
mp 8715 8716 8721
s 13
+ 6 17
= 1 8724
spec 11 1 918
spec 10 5 8726
refl 8711
law 8728
subst 8725 8711 8723 8727 8729
= 7014 208
refl 9
law 8732
subst 8731 8 13 918 8733
subst 7015 8723 8711 8730 8734
subst 7299 9 8711 8735 7019
intro 8736
gen 8737
mp 8714 8722 8738
gen 8739
mp 16 8710 8740
intro 8741
+ 6 208
s 7001
= 8743 8744
imp 10 8745
all 8746
+ 208 0
= 8748 6197
ind 10
+ 6 0
= 8751 1
subst 7240 1 6196 8669 7262
add0 208
law 8754
subst 8752 208 6197 8753 8755
mp 8749 8750 8756
+ 183 6
= 8758 1
s 7
s 7300
= 8761 1
s 9
s 7014
= 8764 208
refl 8763
law 8766
subst 8765 9 7001 7022 8767
= 8761 208
refl 8760
law 8770
subst 8769 7 9 918 8771
subst 8762 8763 8744 8768 8772
addS 6 1
law 8774
subst 8759 8760 8744 8773 8775
intro 8776
gen 8777
mp 8747 8757 8778
gen 8779
mp 12 8742 8780
intro 8781
+ 0 208
= 8783 208
imp 3 8784
all 8785
+ 0 0
= 8787 0
ind 3
add0 0
law 8790
mp 8788 8789 8791
+ 0 6
= 8793 1
s 2
s 5700
= 8796 208
refl 8795
law 8798
subst 8797 2 1 918 8799
addS 0 1
law 8801
subst 8794 8795 208 8800 8802
intro 8803
gen 8804
mp 8786 8792 8805
mp 4 8782 8806"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((n0 = 0) → False) → (((((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))))) → False)) → False) → False)) → False)) → ((((((n0 = 0) → False) → (((((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))))) → False)) → False) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 * n2)) → (((n1 = (Nat.succ 0)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False)) → ((((((n0 = (Nat.succ 0)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 * n2)) → (((n1 = (Nat.succ 0)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → False)) → False)) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = 0) → False) ∧ (((n0 = (Nat.succ 0)) → False) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2))))))))) ∧ ((((n0 = 0) → False) ∧ (((n0 = (Nat.succ 0)) → False) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))))) ∧ (∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ 0)) → False) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 * n2)) → (((n1 = (Nat.succ 0)) → False) → (n2 = (Nat.succ 0)))))))) ∧ ((((n0 = (Nat.succ 0)) → False) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 * n2)) → (((n1 = (Nat.succ 0)) → False) → (n2 = (Nat.succ 0))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))))))) :=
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
