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
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 1 26
s 101
= 25 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 14
= 33 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 3 26
imp 116 10
all 117
imp 118 10
v n9
* 1 120
s 121
= 25 122
imp 123 10
all 124
imp 125 10
v n10
* 2 122
+ 128 14
= 127 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 126 134
imp 135 10
s 1
* 137 120
s 138
= 32 139
imp 140 10
all 141
imp 142 10
* 2 139
+ 144 6
= 127 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 143 150
imp 151 10
= 85 1
imp 153 10
all 154
imp 155 10
* 6 2
= 157 5
imp 158 10
all 159
imp 160 10
= 2 83
imp 162 10
= 2 1
imp 163 164
imp 161 165
all 166
imp 167 10
imp 156 168
imp 169 10
* 6 24
= 2 171
imp 170 172
imp 170 10
= 2 6
imp 174 175
imp 176 10
imp 173 177
imp 178 10
imp 152 179
imp 136 180
imp 119 181
all 182
all 183
all 184
* 83 4
s 186
= 85 187
imp 188 10
all 189
imp 190 10
v n5
* 2 187
+ 193 83
= 192 194
imp 195 10
all 196
imp 197 10
imp 198 10
imp 191 199
imp 200 10
* 1 4
s 202
= 32 203
imp 204 10
all 205
imp 206 10
* 2 203
+ 208 6
= 192 209
imp 210 10
all 211
imp 212 10
imp 213 10
imp 207 214
imp 215 10
* 1 33
s 217
= 25 218
imp 219 10
all 220
imp 221 10
* 2 218
+ 223 14
= 40 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 222 229
imp 230 10
* 137 33
s 232
= 32 233
imp 234 10
all 235
imp 236 10
* 2 233
+ 238 6
= 40 239
imp 240 10
all 241
imp 242 10
imp 243 10
imp 237 244
imp 245 10
* 1 2
= 247 6
imp 248 10
all 249
imp 250 10
* 14 2
= 252 6
imp 253 10
all 254
imp 255 10
* 5 2
= 257 6
imp 258 10
all 259
imp 260 10
* 0 2
= 262 6
imp 263 10
all 264
imp 265 10
imp 266 256
imp 261 267
all 268
imp 269 10
imp 256 270
imp 271 10
imp 272 10
imp 251 273
imp 274 10
imp 246 275
imp 231 276
imp 119 277
all 278
all 279
all 280
imp 281 256
imp 216 282
imp 201 283
imp 185 284
imp 115 285
imp 100 286
all 287
all 288
all 289
all 290
all 291
all 292
all 293
imp 294 10
imp 81 295
imp 296 10"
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
* 142 1
= 747 17
imp 748 89
all 749
imp 750 89
* 394 1
= 752 5
imp 753 89
all 754
imp 755 89
= 747 5
imp 757 89
all 758
imp 759 89
= 268 5
imp 761 89
all 762
imp 763 89
imp 760 764
imp 756 765
all 766
imp 767 89
imp 272 768
imp 769 89
imp 770 89
imp 751 771
imp 772 89
= 70 5
imp 774 89
all 775
imp 776 89
imp 764 777
imp 760 778
imp 773 779
all 780
all 781
all 782
all 783
= 695 394
imp 785 89
all 786
imp 787 89
* 142 127
+ 789 17
= 790 394
imp 791 89
imp 788 792
imp 793 89
= 7 394
imp 795 89
all 796
imp 797 89
* 142 5
+ 799 1
= 800 394
imp 801 89
imp 798 802
imp 803 89
= 127 5
= 17 1
imp 806 89
imp 805 807
imp 808 89
imp 804 809
imp 794 810
all 811
all 812
all 813
all 814
all 815
all 816
= 17 0
= 5 0
imp 818 819
= 7 142
imp 821 89
all 822
imp 823 89
+ 378 1
= 825 142
imp 826 89
imp 824 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 523 832
imp 833 89
imp 820 834
imp 835 89
imp 818 206
+ 163 1
= 838 142
imp 839 89
imp 824 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 523 845
imp 846 89
imp 837 847
imp 848 89
imp 849 119
imp 836 850
all 851
all 852
all 853
all 854
+ 69 1
= 856 127
imp 857 89
imp 453 858
imp 859 89
imp 860 836
all 861
all 862
all 863
all 864
= 838 17
imp 866 89
imp 824 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 523 872
imp 873 89
imp 837 874
imp 875 89
imp 876 774
imp 272 877
all 878
all 879
all 880
imp 231 89
all 882
imp 883 89
imp 884 206
all 885
imp 298 298
imp 102 887
all 888
imp 889 89
imp 92 890
imp 891 89
imp 892 89
imp 102 893
imp 894 89
all 895
imp 860 89
all 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 259 902
all 903
all 904
= 1 127
imp 818 906
+ 268 5
= 908 142
imp 909 89
all 910
imp 911 89
imp 912 89
imp 453 913
imp 914 89
imp 523 915
imp 916 89
imp 907 917
imp 918 89
imp 860 919
all 920
all 921
all 922
all 923
= 1 17
imp 819 925
+ 70 5
= 927 127
imp 928 89
all 929
imp 930 89
imp 931 89
imp 409 932
imp 933 89
imp 255 934
imp 935 89
imp 926 936
imp 937 89
imp 938 89
all 939
imp 940 89
all 941
all 942
imp 446 298
imp 527 944
all 945
imp 946 89
imp 298 947
imp 948 89
imp 949 89
imp 446 950
imp 951 89
imp 527 298
imp 446 953
all 954
imp 955 89
imp 446 956
imp 957 89
imp 958 89
imp 298 959
imp 960 89
imp 952 961
all 962
all 963
all 964
= 268 18
imp 966 89
all 967
imp 968 89
imp 969 764
imp 272 970
all 971
all 972
all 973
imp 969 272
imp 764 975
all 976
all 977
all 978
+ 17 163
+ 0 268
= 980 981
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 777
all 989
all 990
* 394 5
+ 142 992
+ 127 752
= 993 994
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
+ 127 992
+ 17 752
= 1002 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
= 993 1003
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1010 1017
imp 1001 1018
all 1019
all 1020
all 1021
all 1022
+ 127 799
+ 17 747
= 1024 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
+ 17 799
+ 127 747
= 1033 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1032 1041
all 1042
all 1043
all 1044
= 747 127
imp 1046 89
all 1047
imp 1048 89
imp 1032 1010
imp 1049 1050
all 1051
all 1052
all 1053
all 1054
imp 777 988
all 1056
all 1057
imp 398 298
imp 527 1059
all 1060
imp 1061 89
imp 527 1062
imp 1063 89
imp 1064 89
imp 446 1065
imp 1066 89
imp 446 1059
all 1068
imp 1069 89
imp 527 1070
imp 1071 89
imp 1072 89
imp 298 1073
imp 1074 89
imp 1067 1075
imp 1001 1076
all 1077
all 1078
all 1079
all 1080
imp 819 206
imp 255 899
imp 1083 89
imp 1082 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
all 1089
all 1090
imp 919 860
imp 836 1092
imp 523 1093
all 1094
all 1095
all 1096
all 1097
imp 919 857
imp 836 1099
all 1100
all 1101
all 1102
all 1103
+ 142 268
= 980 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 938 1112
all 1113
all 1114
all 1115
= 127 0
= 5 17
imp 1117 1118
= 184 142
imp 1120 89
all 1121
imp 1122 89
+ 747 17
= 1124 127
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 389 1131
imp 1132 89
imp 1119 1133
imp 1134 89
imp 398 953
all 1136
imp 1137 89
imp 446 1138
imp 1139 89
imp 1140 89
imp 527 1141
imp 1142 89
imp 1075 1143
imp 1135 1144
all 1145
all 1146
all 1147
all 1148
imp 952 89
all 1150
imp 1151 89
imp 405 1152
all 1153
all 1154
all 1155
all 1152
all 1157
imp 777 764
imp 272 1159
all 1160
all 1161
all 1162
* 378 1
= 1164 163
imp 1165 89
all 1166
imp 1167 89
imp 777 1168
all 1169
all 1170
all 1171
imp 818 89
imp 1168 777
imp 1173 1174
all 1175
all 1176
all 1177
= 268 394
imp 1179 89
all 1180
imp 1181 89
= 268 142
imp 1183 89
all 1184
imp 1185 89
= 59 542
imp 1187 89
all 1188
imp 1189 89
imp 398 527
imp 1190 1191
all 1192
imp 1193 89
imp 1186 1194
imp 1195 89
imp 1196 89
imp 1182 1197
imp 1198 89
* 17 394
= 59 1200
imp 1201 89
all 1202
imp 1203 89
* 17 142
= 59 1205
imp 1206 89
all 1207
imp 1208 89
* 17 127
= 59 1210
imp 1211 89
all 1212
imp 1213 89
imp 1209 1214
imp 1204 1215
imp 1199 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 0 0
imp 1223 206
= 246 0
imp 1225 89
all 1226
imp 1227 89
= 7 0
imp 1229 89
all 1230
imp 1231 89
* 0 5
+ 1233 1
= 1234 17
imp 1235 89
imp 1232 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1228 1241
imp 1242 89
imp 1224 1243
imp 1244 89
imp 1245 206
all 1246
all 1247
= 70 142
imp 1249 89
all 1250
imp 1251 89
= 70 127
imp 1253 89
all 1254
imp 1255 89
imp 527 446
imp 398 1257
all 1258
imp 1259 89
imp 1256 1260
imp 1261 89
imp 1262 89
imp 1252 1263
imp 1264 89
= 856 789
imp 1266 89
imp 453 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 255 1272
imp 1273 89
imp 1082 1274
imp 1275 89
imp 760 777
imp 756 1277
all 1278
imp 1279 89
imp 764 1280
imp 1281 89
imp 1282 89
imp 760 1283
imp 1284 89
imp 1276 1285
imp 1265 1286
all 1287
all 1288
all 1289
all 1290
imp 119 777
all 1292
all 1293
= 1 51
imp 298 1295
imp 446 1296
all 1297
= 55 17
imp 1299 89
all 1300
imp 1301 89
= 59 51
imp 1303 89
all 1304
imp 1305 89
imp 298 1306
imp 446 1307
all 1308
imp 1309 89
imp 97 1310
imp 1311 89
imp 1312 89
imp 1302 1313
imp 1314 89
imp 1298 1315
all 1316
all 1317
= 70 69
imp 1319 89
all 1320
imp 1321 89
= 59 69
imp 1323 89
all 1324
imp 1325 89
= 1164 5
imp 1327 89
all 1328
imp 1329 89
imp 777 1330
imp 764 1331
all 1332
imp 1333 89
imp 1326 1334
imp 1335 89
imp 1336 89
imp 1322 1337
imp 1338 89
imp 1298 1339
all 1340
all 1341
imp 446 1295
imp 298 1343
all 1344
imp 1298 1345
all 1346
all 1347
s 51
+ 1349 1
= 1350 17
imp 1351 89
all 1352
imp 1353 89
imp 1295 89
imp 1355 925
imp 446 1356
all 1357
imp 1358 89
imp 1354 1359
imp 1360 89
imp 777 89
imp 1298 1362
imp 1362 1298
imp 1364 89
imp 1363 1365
imp 1366 89
imp 1361 1367
all 1368
all 1369
imp 207 123
imp 777 1371
all 1372
all 1373
= 48 5
imp 1375 89
all 1376
imp 1377 89
imp 1378 206
all 1379
imp 298 119
imp 777 1381
all 1382
all 1383
imp 1306 1295
all 1385
= 1350 5
imp 1387 89
all 1388
imp 1389 89
= 1 5
imp 1355 1391
imp 298 1392
all 1393
imp 1394 89
imp 1390 1395
imp 1396 89
imp 1306 89
imp 1397 1398
all 1399
imp 777 119
imp 1292 89
imp 1401 1402
imp 1403 89
imp 1397 1404
imp 1361 1405
all 1406
all 1407
= 59 378
imp 1409 89
all 1410
imp 1411 89
imp 1412 446
imp 446 1412
imp 1414 89
imp 1413 1415
imp 1416 89
imp 1345 1417
all 1418
all 1419
all 1420
imp 527 1295
imp 298 1422
all 1423
imp 1412 298
imp 298 1412
imp 1426 89
imp 1425 1427
imp 1428 89
imp 1424 1429
all 1430
all 1431
all 1432
= 1350 127
imp 1434 89
all 1435
imp 1436 89
imp 1355 906
imp 527 1438
all 1439
imp 1440 89
imp 1437 1441
imp 1442 89
imp 272 89
imp 1444 764
imp 276 1445
imp 1445 276
imp 1447 89
imp 1446 1448
imp 1449 89
imp 1443 1450
all 1451
all 1452
all 1453
imp 446 393
imp 393 446
imp 1456 89
imp 1455 1457
imp 1458 89
= 1350 591
imp 1460 89
all 1461
imp 1462 89
= 59 593
imp 1464 89
all 1465
imp 1466 89
= 1 591
imp 1355 1468
imp 1467 1469
all 1470
imp 1471 89
imp 1463 1472
imp 1473 89
* 17 313
= 5 1475
imp 1474 1476
imp 1474 89
imp 1478 1118
imp 1479 89
imp 1477 1480
imp 1481 89
= 8 591
imp 1483 89
all 1484
imp 1485 89
imp 298 1486
imp 1486 298
imp 1488 89
imp 1487 1489
imp 1490 89
imp 1482 1491
imp 1459 1492
imp 1397 1493
all 1494
all 1495
all 1496
all 1497
* 51 142
s 1499
= 1350 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 51
= 394 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
= 695 542
imp 1514 89
all 1515
imp 1516 89
* 313 549
s 1518
= 184 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 17
= 720 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
s 313
* 1533 549
s 1534
= 7 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 5
= 720 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
= 1350 313
imp 1549 89
all 1550
imp 1551 89
= 59 591
imp 1553 89
all 1554
imp 1555 89
= 1 313
imp 1355 1557
imp 1556 1558
all 1559
imp 1560 89
imp 1552 1561
imp 1562 89
* 5 183
= 1 1564
imp 1563 1565
imp 1563 89
imp 1567 1391
imp 1568 89
imp 1566 1569
imp 1570 89
imp 1548 1571
imp 1532 1572
imp 1517 1573
all 1574
all 1575
all 1576
imp 298 294
imp 299 89
imp 1578 1579
imp 1580 89
imp 1577 1581
imp 499 1582
imp 1513 1583
imp 1397 1584
all 1585
all 1586
all 1587
all 1588
all 1589
imp 393 298
imp 259 1591
all 1592
imp 1593 777
imp 1577 1594
imp 499 1595
imp 1513 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 779
imp 1603 89
imp 777 1604
imp 1605 89
imp 1606 89
imp 764 1607
imp 1608 89
imp 1609 777
all 1610
all 1611
all 1612
imp 1609 764
all 1614
all 1615
all 1616
= 318 5
imp 1618 89
all 1619
imp 1620 89
= 601 5
imp 1622 89
all 1623
imp 1624 89
imp 1625 778
all 1626
imp 1627 89
imp 777 1628
imp 1629 89
imp 1630 89
imp 1621 1631
imp 1632 89
imp 1548 1633
imp 1532 1634
imp 1517 1635
all 1636
all 1637
all 1638
imp 1639 300
imp 499 1640
imp 1513 1641
all 1642
all 1643
all 1644
all 1645
all 1646
* 51 542
s 1648
= 1350 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 51
= 549 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
* 313 542
s 1663
= 184 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 17
= 549 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
v n9
* 313 1678
s 1679
= 184 1680
imp 1681 89
all 1682
imp 1683 89
v n10
* 1 1680
+ 1686 17
= 1685 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1684 1692
imp 1693 89
* 1533 1678
s 1695
= 7 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 5
= 1685 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
imp 1709 1571
imp 1694 1710
imp 1517 1711
all 1712
all 1713
all 1714
imp 1639 777
imp 654 1716
imp 1513 1717
imp 1715 1718
imp 1677 1719
imp 1662 1720
all 1721
all 1722
all 1723
all 1724
all 1725
all 1726
all 1727
hyp
mp 746 1729 1729
mp 1728 1730 1729
intro 1731
intro 1732
* 51 549
s 1734
= 1350 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 51
= 720 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
* 591 549
s 1749
= 695 1750
imp 1751 89
all 1752
imp 1753 89
* 1 1750
+ 1755 127
= 720 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1754 1761
imp 1762 89
= 695 549
imp 1764 89
all 1765
imp 1766 89
* 313 1685
s 1768
= 184 1769
imp 1770 89
all 1771
imp 1772 89
v n11
* 1 1769
+ 1775 17
= 1774 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1773 1781
imp 1782 89
* 1533 1685
s 1784
= 7 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 5
= 1774 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
imp 1798 1571
imp 1783 1799
imp 1767 1800
all 1801
all 1802
all 1803
= 8 394
imp 1805 89
all 1806
imp 1807 89
imp 1808 298
imp 259 1809
all 1810
imp 1811 764
imp 1804 1812
imp 1763 1813
imp 1748 1814
* 51 720
s 1816
= 1350 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 51
= 1678 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
* 593 720
s 1831
= 184 1832
imp 1833 89
all 1834
imp 1835 89
* 1 1832
+ 1837 17
= 1678 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1836 1843
imp 1844 89
= 695 720
imp 1846 89
all 1847
imp 1848 89
* 313 1774
s 1850
= 184 1851
imp 1852 89
all 1853
imp 1854 89
v n12
* 1 1851
+ 1857 17
= 1856 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1855 1863
imp 1864 89
* 1533 1774
s 1866
= 7 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 5
= 1856 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 1571
imp 1865 1881
imp 1849 1882
all 1883
all 1884
all 1885
= 8 542
imp 1887 89
all 1888
imp 1889 89
imp 1890 298
imp 259 1891
all 1892
imp 1893 777
imp 1886 1894
imp 1845 1895
imp 1830 1896
all 1897
* 51 1678
s 1899
= 1350 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 51
= 1685 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
* 313 1856
s 1914
= 184 1915
imp 1916 89
all 1917
imp 1918 89
v n13
* 1 1915
+ 1921 17
= 1920 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1919 1927
imp 1928 89
* 1533 1856
s 1930
= 7 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 5
= 1920 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
imp 1944 1571
imp 1929 1945
imp 1517 1946
all 1947
all 1948
all 1949
imp 1950 1594
imp 1694 1951
imp 1913 1952
all 1953
all 1954
= 1774 1506
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1504 1960
imp 1961 89
= 1774 492
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 490 1967
imp 1968 89
v n14
= 1970 1525
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1523 1975
imp 1976 89
= 1970 1541
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1539 1982
imp 1983 89
imp 1984 1571
imp 1977 1985
imp 1517 1986
all 1987
all 1988
all 1989
imp 1990 1594
imp 1969 1991
imp 1962 1992
all 1993
all 1994
all 1995
spec 1601 542 1729
spec 1996 394 1997
spec 1955 17 1998
spec 1898 5 1999
spec 1815 1 2000
mp 1662 2001 1729
mp 1677 2002 1729
mp 1715 2003 1729
* 313 720
s 2005
= 184 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 17
= 1678 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
* 1533 720
s 2020
= 7 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 5
= 1678 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
imp 2034 1633
imp 2019 2035
imp 1767 2036
all 2037
all 2038
all 2039
* 591 394
s 2041
= 184 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 17
= 542 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
* 51 394
s 2056
= 1350 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 51
= 542 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
* 593 542
s 2071
= 695 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 127
= 549 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 1709 1633
imp 1694 2086
imp 1849 2087
all 2088
all 2089
all 2090
imp 1808 446
imp 259 2092
imp 2091 2093
imp 2085 2094
imp 1662 2095
s 542
* 2097 549
s 2098
= 184 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 17
= 720 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
= 695 1678
imp 2113 89
all 2114
imp 2115 89
imp 1798 1633
imp 1783 2117
imp 2116 2118
all 2119
all 2120
all 2121
imp 2122 1892
imp 2112 2123
imp 1748 2124
all 2125
imp 1880 1633
imp 1865 2127
imp 1517 2128
all 2129
all 2130
all 2131
imp 2132 300
imp 2019 2133
imp 1830 2134
all 2135
all 2136
= 1685 1506
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 1504 2142
imp 2143 89
= 1685 492
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 490 2149
imp 2150 89
= 1920 1525
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 1523 2156
imp 2157 89
= 1920 1541
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 1539 2163
imp 2164 89
imp 2165 1633
imp 2158 2166
imp 1517 2167
all 2168
all 2169
all 2170
imp 2171 300
imp 2151 2172
imp 2144 2173
all 2174
all 2175
all 2176
spec 1646 394 1729
spec 2177 142 2178
spec 2137 127 2179
spec 2126 5 2180
spec 2096 1 2181
mp 2070 2182 1729
mp 2055 2183 1729
mp 2040 2184 1729
mp 259 2185 1729
mp 393 2186 1729
intro 2187
intro 2188
gen 2189
mp 1593 2004 2190
intro 2191
intro 2192
intro 2193
intro 2194
intro 2195
intro 2196
gen 2197
gen 2198
gen 2199
gen 2200
gen 2201
gen 2202
gen 2203
mp 1728 1733 2204
intro 2205
= 128 127
imp 2207 89
all 2208
imp 2209 89
= 143 142
imp 2211 89
all 2212
imp 2213 89
= 7 2042
imp 2215 89
all 2216
imp 2217 89
+ 2047 5
= 542 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
= 25 142
imp 2227 89
all 2228
imp 2229 89
imp 2230 777
imp 2226 2231
imp 2214 2232
= 25 394
imp 2234 89
all 2235
imp 2236 89
imp 132 764
imp 558 2238
imp 2237 2239
all 2240
s 183
* 2242 542
s 2243
= 7 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 5
= 549 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
= 128 183
imp 2258 89
all 2259
imp 2260 89
imp 2261 764
imp 2257 2262
imp 541 2263
all 2264
imp 2241 2265
all 2266
= 2 142
imp 2268 89
all 2269
imp 2270 89
= 7 2057
imp 2272 89
all 2273
imp 2274 89
+ 2062 5
= 542 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
= 25 0
imp 2284 89
all 2285
imp 2286 89
imp 2287 777
imp 2283 2288
imp 2271 2289
all 2290
ind 2241
spec 196 0 1729
imp 136 259
imp 523 2294
imp 123 259
imp 255 2296
all 2297
spec 140 51 1729
spec 2298 5 2299
spec 2295 0 2300
mp 255 2301 1729
mp 2287 2302 1729
mp 1228 2293 2303
intro 2304
dne 2305
intro 2306
intro 2307
intro 2308
gen 2309
mp 2291 2292 2310
= 7 1519
imp 2312 89
all 2313
imp 2314 89
+ 1524 5
= 720 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2315 2321
imp 2322 89
imp 2323 89
all 2324
* 183 720
s 2326
= 7 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 5
= 1678 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 1685 348
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 337 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
all 2353
spec 365 542 1729
spec 2354 394 2355
spec 2343 5 2356
= 127 183
imp 2358 89
= 752 17
imp 2360 89
all 2361
imp 2362 89
imp 777 756
imp 2363 2364
* 542 1
= 2366 17
imp 2367 89
all 2368
imp 2369 89
= 2366 5
imp 2371 89
all 2372
imp 2373 89
imp 777 2374
imp 2370 2375
all 2376
spec 1162 127 1729
spec 2377 1 2378
spec 2365 5 2379
= 128 542
imp 2381 89
all 2382
imp 2383 89
= 143 549
imp 2385 89
all 2386
imp 2387 89
* 591 720
s 2389
= 7 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 5
= 1678 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
+ 394 1
= 2404 142
imp 2405 89
all 2406
imp 2407 89
imp 2408 756
imp 2403 2409
imp 2388 2410
spec 2411 1 1729
= 128 313
imp 2413 89
all 2414
imp 2415 89
= 143 591
imp 2417 89
all 2418
imp 2419 89
= 592 5
imp 2421 89
all 2422
imp 2423 89
imp 2424 665
imp 2420 2425
= 2404 17
imp 2427 89
all 2428
imp 2429 89
= 2404 5
imp 2431 89
all 2432
imp 2433 89
imp 123 2434
imp 2430 2435
all 2436
spec 140 17 1729
spec 2437 183 2438
spec 2426 394 2439
spec 117 17 1729
mp 2416 2440 2441
mp 1517 2442 1729
mp 2384 2412 2443
mp 2323 2444 1729
= 592 313
imp 2446 89
all 2447
imp 2448 89
+ 593 1
= 2450 6
imp 2451 89
all 2452
imp 2453 89
imp 2454 2434
spec 282 127 1729
spec 2455 17 2456
= 143 313
imp 2458 89
all 2459
imp 2460 89
= 142 1
imp 2462 89
= 2450 5
imp 2464 89
all 2465
imp 2466 89
imp 2463 2467
imp 2434 2468
spec 225 127 1729
spec 2469 183 2470
mp 2461 2471 1729
mp 2359 2472 1729
mp 2449 2457 2473
mp 147 2445 2474
mp 760 2380 2475
= 318 17
imp 2477 89
all 2478
imp 2479 89
imp 1625 1159
all 2481
imp 2482 89
imp 298 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
* 593 1
= 2489 5
imp 2490 89
all 2491
imp 2492 89
imp 2493 778
all 2494
imp 2495 89
imp 777 2496
imp 2497 89
imp 2498 89
imp 1625 2499
imp 2500 89
imp 2501 777
* 2097 1
= 2503 5
imp 2504 89
all 2505
imp 2506 89
imp 2507 778
all 2508
imp 2509 89
imp 777 2510
imp 2511 89
imp 2512 89
imp 2493 2513
imp 2514 89
imp 2515 777
all 2516
spec 1612 183 1729
spec 2517 1 2518
spec 2502 5 2519
= 184 1535
imp 2521 89
all 2522
imp 2523 89
+ 1540 17
= 720 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2524 2530
imp 2531 89
= 592 549
imp 2533 89
all 2534
imp 2535 89
= 184 2390
imp 2537 89
all 2538
imp 2539 89
+ 2395 17
= 1678 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
s 591
* 2549 720
s 2550
= 7 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 5
= 1678 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
imp 2564 2501
imp 2548 2565
imp 2536 2566
= 2450 720
imp 2568 89
all 2569
imp 2570 89
* 593 1678
s 2572
= 184 2573
imp 2574 89
all 2575
imp 2576 89
* 1 2573
+ 2578 17
= 1685 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
s 593
* 2587 1678
s 2588
= 7 2589
imp 2590 89
all 2591
imp 2592 89
* 1 2589
+ 2594 5
= 1685 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2593 2600
imp 2601 89
imp 2602 2515
imp 2586 2603
imp 2571 2604
all 2605
spec 2121 17 1729
spec 2606 1 2607
spec 2567 5 2608
mp 1517 2609 1729
mp 2323 2610 1729
mp 2532 2611 1729
mp 2488 2520 2612
mp 298 2476 2613
mp 751 1729 2614
intro 2615
= 1 142
refl 127
law 2618
subst 2617 127 183 1729 2619
imp 2501 1625
imp 2515 2493
all 2622
spec 1616 183 1729
spec 2623 1 2624
spec 2621 5 2625
mp 2488 2626 2612
subst 446 183 127 2620 2627
mp 751 1729 2628
intro 2629
mp 2359 2616 2630
intro 2631
dne 2632
mp 751 1729 2633
intro 2634
gen 2635
mp 2325 2357 2636
intro 2637
dne 2638
intro 2639
intro 2640
intro 2641
gen 2642
intro 2643
gen 2644
mp 2267 2311 2645
spec 2241 17 2646
spec 2233 5 2647
spec 107 17 1729
mp 2210 2648 2649
mp 499 2650 1729
mp 294 2651 1729
intro 2652
intro 2653
intro 2654
intro 2655
intro 2656
gen 2657
gen 2658
gen 2659
gen 2660
gen 2661
mp 1647 2206 2662
intro 2663
mp 764 1729 1729
intro 2665
intro 2666
mp 1608 1729 2667
intro 2668
dne 2669
intro 2670
gen 2671
gen 2672
gen 2673
mp 1617 2664 2674
intro 2675
mp 1606 1729 1729
intro 2677
intro 2678
mp 1608 1729 2679
intro 2680
dne 2681
mp 777 1729 1729
intro 2683
intro 2684
mp 1605 2682 2685
intro 2686
dne 2687
intro 2688
gen 2689
gen 2690
gen 2691
mp 1613 2676 2692
intro 2693
imp 2226 298
imp 2214 2695
imp 558 446
imp 2237 2697
all 2698
imp 2257 446
imp 541 2700
all 2701
imp 2699 2702
all 2703
imp 2283 298
imp 2271 2705
all 2706
ind 2699
= 184 1649
imp 2709 89
all 2710
imp 2711 89
+ 1654 17
= 549 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
= 7 1649
imp 2721 89
all 2722
imp 2723 89
+ 1654 5
= 549 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 2732 119
imp 2720 2733
= 184 1735
imp 2735 89
all 2736
imp 2737 89
+ 1740 17
= 720 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2738 2744
imp 2745 89
= 7 1735
imp 2747 89
all 2748
imp 2749 89
+ 1740 5
= 720 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
imp 2758 119
imp 2746 2759
all 2760
= 7 2006
imp 2762 89
all 2763
imp 2764 89
+ 2011 5
= 1678 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 119
imp 2019 2774
all 2775
all 2776
= 1685 647
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 646 2782
imp 2783 89
imp 2784 119
imp 2151 2785
all 2786
all 2787
all 2788
spec 660 394 1729
spec 2789 142 2790
spec 2777 0 2791
spec 2761 1 2792
spec 2734 51 2793
mp 2283 2794 1729
mp 2070 2795 1729
refl 1
law 2797
subst 1391 1 51 2796 2798
spec 97 5 1729
subst 446 51 1 2799 2800
intro 2801
intro 2802
gen 2803
mp 2707 2708 2804
* 1 183
= 5 2806
imp 1563 2807
imp 1567 119
imp 2809 89
imp 2808 2810
* 5 313
= 1 2812
imp 1474 2813
imp 1478 1391
imp 2815 89
imp 2814 2816
imp 2817 89
imp 2564 2818
imp 2548 2819
imp 2536 2820
= 1350 593
imp 2822 89
all 2823
imp 2824 89
= 59 2097
imp 2826 89
all 2827
imp 2828 89
= 1 593
imp 1355 2830
imp 2829 2831
all 2832
imp 2833 89
imp 2825 2834
imp 2835 89
* 5 591
= 1 2837
imp 2836 2838
imp 2836 89
imp 2840 1391
imp 2841 89
imp 2839 2842
imp 2843 89
imp 2602 2844
imp 2586 2845
imp 2571 2846
all 2847
imp 2116 1800
all 2849
all 2850
spec 2851 17 1729
spec 2848 1 2852
spec 2821 5 2853
mp 1517 2854 1729
mp 2323 2855 1729
mp 2532 2856 1729
mp 2809 1729 1729
intro 2858
intro 2859
mp 2811 2857 2860
intro 2861
dne 2862
mp 1567 2863 1729
refl 5
law 2865
subst 925 5 1 2864 2866
imp 2403 398
imp 2388 2868
spec 2869 1 1729
mp 2384 2870 2443
mp 2323 2871 1729
subst 398 1 5 2867 2872
mp 1252 1729 2873
intro 2874
mp 2808 1729 1729
intro 2876
intro 2877
mp 2811 2857 2878
intro 2879
dne 2880
mp 1563 2881 1729
subst 925 5 2806 2882 2866
= 318 142
imp 2884 89
all 2885
imp 2886 89
= 59 2812
imp 2888 89
all 2889
imp 2890 89
= 318 2812
imp 2892 89
all 2893
imp 2894 89
* 17 591
* 2896 1
= 2897 5
imp 2898 89
all 2899
imp 2900 89
imp 1625 2901
imp 777 2902
all 2903
imp 2904 89
imp 2895 2905
imp 2906 89
imp 2907 89
imp 2891 2908
imp 2909 89
= 70 2896
imp 2911 89
all 2912
imp 2913 89
= 601 2896
imp 2915 89
all 2916
imp 2917 89
* 127 593
* 2919 1
= 2920 5
imp 2921 89
all 2922
imp 2923 89
imp 2493 2924
imp 764 2925
all 2926
imp 2927 89
imp 2918 2928
imp 2929 89
imp 2930 89
imp 2914 2931
imp 2932 89
imp 2933 2903
= 2489 17
imp 2935 89
all 2936
imp 2937 89
imp 2507 764
imp 760 2939
all 2940
imp 2941 89
imp 2938 2942
imp 2943 89
imp 2944 89
imp 272 2945
imp 2946 89
imp 2493 777
imp 764 2948
imp 2947 2949
all 2950
spec 783 1 1729
spec 782 183 2952
spec 2951 2806 2953
spec 2934 127 2954
imp 1556 1295
imp 298 2956
all 2957
spec 1341 1 1729
spec 1340 183 2959
imp 1556 1296
all 2961
imp 1467 1296
all 2963
imp 1467 1295
imp 298 2965
all 2966
imp 2964 2967
spec 1347 183 1729
spec 2968 1 2969
imp 1621 89
imp 2962 2971
imp 2971 2962
imp 2973 89
imp 2972 2974
imp 1625 89
imp 2964 2976
imp 2976 2964
imp 2978 89
imp 2977 2979
imp 2980 89
imp 1474 2981
spec 1369 183 1729
spec 2982 1 2983
mp 1563 2984 1729
mp 2973 1729 1729
intro 2986
intro 2987
mp 2975 2985 2988
intro 2989
dne 2990
= 695 127
imp 2992 89
all 2993
imp 2994 89
spec 196 17 1729
= 695 313
imp 2997 89
all 2998
imp 2999 89
= 592 591
imp 3001 89
all 3002
imp 3003 89
imp 2424 2424
imp 3004 3005
= 2450 17
imp 3007 89
all 3008
imp 3009 89
imp 123 2467
imp 3010 3011
all 3012
spec 140 183 1729
spec 3013 183 3014
spec 3006 17 3015
spec 107 183 1729
mp 3000 3016 3017
imp 1621 2995
imp 2995 1621
imp 3020 89
imp 3019 3021
imp 1517 1800
all 3023
all 3024
all 3025
imp 1767 1882
all 3027
all 3028
all 3029
imp 298 393
imp 1591 89
imp 3031 3032
imp 3033 89
imp 3030 3034
imp 2548 3035
imp 1830 3036
imp 1397 3037
imp 1849 1946
all 3039
all 3040
all 3041
imp 298 1808
imp 1809 89
imp 3043 3044
imp 3045 89
imp 3042 3046
imp 2586 3047
imp 1913 3048
imp 1397 3049
all 3050
* 51 1685
s 3052
= 1350 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 51
= 1774 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
* 313 1920
s 3067
= 184 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 17
= 1970 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
* 1533 1920
s 3082
= 7 3083
imp 3084 89
all 3085
imp 3086 89
* 1 3083
+ 3088 5
= 1970 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3087 3094
imp 3095 89
imp 3096 1571
imp 3081 3097
imp 1517 3098
all 3099
all 3100
all 3101
imp 3102 1581
imp 1783 3103
imp 3066 3104
imp 1397 3105
all 3106
all 3107
= 1856 1506
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 1504 3113
imp 3114 89
= 1856 492
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 490 3120
imp 3121 89
v n15
= 3123 1525
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 1523 3128
imp 3129 89
= 3123 1541
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 1539 3135
imp 3136 89
imp 3137 1571
imp 3130 3138
imp 1517 3139
all 3140
all 3141
all 3142
imp 3143 1581
imp 3122 3144
imp 3115 3145
imp 1397 3146
all 3147
all 3148
all 3149
spec 1589 549 1729
spec 3150 542 3151
spec 3108 17 3152
spec 3051 1 3153
spec 3038 183 3154
mp 1563 3155 1729
mp 1748 3156 1729
mp 2323 3157 1729
= 592 1685
imp 3159 89
all 3160
imp 3161 89
* 591 1774
s 3163
= 695 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 127
= 1856 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
* 2549 1774
s 3178
= 7 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 5
= 1856 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
= 1 1475
imp 1474 3193
imp 1478 925
imp 3195 89
imp 3194 3196
imp 3197 89
imp 3192 3198
imp 3177 3199
imp 3162 3200
= 2450 1774
imp 3202 89
all 3203
imp 3204 89
* 593 1856
s 3206
= 184 3207
imp 3208 89
all 3209
imp 3210 89
* 1 3207
+ 3212 17
= 1920 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3211 3218
imp 3219 89
* 2587 1856
s 3221
= 7 3222
imp 3223 89
all 3224
imp 3225 89
* 1 3222
+ 3227 5
= 1920 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3226 3233
imp 3234 89
imp 3235 2844
imp 3220 3236
imp 3205 3237
all 3238
= 695 1856
imp 3240 89
all 3241
imp 3242 89
imp 3243 3098
all 3244
all 3245
spec 3246 17 1729
spec 3239 5 3247
spec 3201 1 3248
+ 542 1
= 3250 1678
imp 3251 89
all 3252
imp 3253 89
+ 549 1
= 3255 5
imp 3256 89
all 3257
imp 3258 89
imp 3259 2424
imp 2536 3260
spec 3013 394 3014
spec 3261 720 3262
mp 1517 3263 1729
+ 2097 1
= 3265 1678
imp 3266 89
all 3267
imp 3268 89
= 3250 2097
imp 3270 89
all 3271
imp 3272 89
s 549
= 3255 3274
imp 3275 89
all 3276
imp 3277 89
+ 3274 1
= 3279 5
imp 3280 89
all 3281
imp 3282 89
imp 3283 3259
imp 3278 3284
+ 720 1
= 3286 17
imp 3287 89
all 3288
imp 3289 89
= 3286 5
imp 3291 89
all 3292
imp 3293 89
imp 123 3294
imp 3290 3295
all 3296
spec 140 394 1729
spec 3297 593 3298
spec 3285 720 3299
spec 117 394 1729
mp 3273 3300 3301
mp 3269 3302 1729
mp 3254 3264 3303
mp 2116 3249 3304
mp 1783 3305 1729
mp 1798 3306 1729
intro 3307
intro 3308
intro 3309
gen 3310
gen 3311
gen 3312
mp 3026 3158 3313
mp 3019 1729 1729
intro 3315
intro 3316
mp 3022 3314 3317
intro 3318
dne 3319
mp 1621 3320 1729
mp 2995 3018 3321
mp 2995 2996 3322
intro 3323
dne 3324
intro 3325
mp 2971 2991 3326
mp 2962 2970 3327
mp 2958 2960 3328
mp 2910 2955 3329
mp 527 3330 2872
= 246 313
imp 3332 89
all 3333
imp 3334 89
= 8 549
imp 3336 89
all 3337
imp 3338 89
imp 3339 398
imp 259 3340
spec 3341 183 1729
spec 250 17 1729
mp 3335 3342 3343
mp 1517 3344 1729
mp 2887 3331 3345
subst 398 2806 5 2883 3346
mp 1252 1729 3347
intro 3348
mp 1567 2875 3349
intro 3350
dne 3351
mp 1252 1729 3352
intro 3353
gen 3354
mp 2325 2357 3355
intro 3356
dne 3357
intro 3358
intro 3359
gen 3360
intro 3361
gen 3362
mp 2704 2805 3363
spec 2699 17 3364
spec 2696 5 3365
mp 2210 3366 2649
mp 499 3367 1729
intro 3368
intro 3369
intro 3370
intro 3371
gen 3372
gen 3373
gen 3374
gen 3375
gen 3376
mp 1602 2694 3377
intro 3378
imp 777 2230
imp 2231 89
imp 3380 3381
imp 3382 89
imp 2226 3383
imp 2214 3384
imp 764 132
imp 2238 89
imp 3386 3387
imp 3388 89
imp 558 3389
imp 2237 3390
all 3391
imp 764 2261
imp 2262 89
imp 3393 3394
imp 3395 89
imp 2257 3396
imp 541 3397
all 3398
imp 3392 3399
all 3400
imp 777 2287
imp 2288 89
imp 3402 3403
imp 3404 89
imp 2283 3405
imp 2271 3406
all 3407
ind 3392
= 70 51
imp 3410 89
all 3411
imp 3412 89
spec 1399 5 1729
mp 1361 3414 1729
subst 764 1 51 2796 1729
mp 3413 3415 3416
intro 3417
dne 3418
intro 3419
mp 3402 1729 3420
= 1350 51
imp 3422 89
all 3423
imp 3424 89
spec 196 51 1729
= 25 51
imp 3427 89
all 3428
imp 3429 89
imp 136 1390
imp 1437 3431
imp 123 1390
imp 1354 3433
all 3434
spec 140 1349 1729
spec 3435 5 3436
spec 3432 51 3437
mp 1354 1729 1729
intro 3439
intro 3440
mp 1360 1729 3441
intro 3442
dne 3443
mp 1354 3438 3444
= 2 51
imp 3446 89
all 3447
imp 3448 89
= 128 0
imp 3450 89
all 3451
imp 3452 89
imp 112 136
imp 3453 3454
= 143 17
imp 3456 89
all 3457
imp 3458 89
imp 123 665
imp 3459 3460
all 3461
spec 140 5 1729
spec 3462 0 3463
spec 3455 51 3464
mp 2287 3465 1729
spec 112 51 1729
mp 3449 3466 3467
mp 3430 3445 3468
mp 3425 3426 3469
intro 3470
dne 3471
intro 3472
mp 2288 3421 3473
intro 3474
intro 3475
intro 3476
gen 3477
mp 3408 3409 3478
imp 751 2461
imp 2461 751
imp 3481 89
imp 3480 3482
imp 3483 89
imp 2811 89
imp 760 147
imp 147 760
imp 3487 89
imp 3486 3488
imp 3489 89
= 1350 142
imp 3491 89
all 3492
imp 3493 89
imp 1355 2617
imp 398 3495
all 3496
imp 3497 89
imp 3494 3498
imp 3499 89
= 17 2812
imp 1474 3501
imp 1478 37
imp 3503 89
imp 3502 3504
imp 3505 89
imp 446 1486
imp 1486 446
imp 3508 89
imp 3507 3509
imp 3510 89
imp 3506 3511
imp 3034 3512
imp 1397 3513
imp 446 1808
imp 2092 89
imp 3515 3516
imp 3517 89
= 5 2896
imp 2836 3519
imp 2840 1118
imp 3521 89
imp 3520 3522
imp 3523 89
= 8 593
imp 3525 89
all 3526
imp 3527 89
imp 298 3528
imp 3528 298
imp 3530 89
imp 3529 3531
imp 3532 89
imp 3524 3533
imp 3518 3534
imp 1397 3535
all 3536
imp 446 1890
imp 1890 446
imp 3539 89
imp 3538 3540
imp 3541 89
= 1350 2097
imp 3543 89
all 3544
imp 3545 89
= 59 3274
imp 3547 89
all 3548
imp 3549 89
= 1 2097
imp 1355 3551
imp 3550 3552
all 3553
imp 3554 89
imp 3546 3555
imp 3556 89
* 17 593
= 5 3558
imp 3557 3559
imp 3557 89
imp 3561 1118
imp 3562 89
imp 3560 3563
imp 3564 89
= 8 2097
imp 3566 89
all 3567
imp 3568 89
imp 298 3569
imp 3569 298
imp 3571 89
imp 3570 3572
imp 3573 89
imp 3565 3574
imp 3542 3575
imp 1397 3576
all 3577
all 3578
spec 1497 17 1729
spec 3579 1 3580
spec 3537 5 3581
spec 3514 127 3582
mp 3500 3583 1729
imp 756 2408
imp 2409 89
imp 3585 3586
imp 3587 89
imp 2403 3588
imp 2388 3589
spec 3590 1 1729
mp 2384 3591 2443
mp 2323 3592 1729
mp 3490 3584 3593
mp 3485 3594 2857
mp 3484 1729 3595
intro 3596
gen 3597
mp 2325 2357 3598
intro 3599
dne 3600
intro 3601
intro 3602
gen 3603
intro 3604
gen 3605
mp 3401 3479 3606
spec 3392 17 3607
spec 3385 5 3608
mp 2210 3609 2649
mp 499 3610 1729
intro 3611
intro 3612
intro 3613
intro 3614
gen 3615
gen 3616
gen 3617
gen 3618
gen 3619
mp 1590 3379 3620
intro 3621
imp 2434 123
imp 2237 3623
spec 140 1 1729
spec 139 127 3625
spec 3624 313 3626
mp 1455 1729 1729
intro 3628
intro 3629
mp 1458 1729 3630
intro 3631
dne 3632
mp 1479 1729 1729
intro 3634
intro 3635
mp 1481 1729 3636
intro 3637
dne 3638
mp 1478 3639 1729
subst 777 5 17 3640 1729
mp 446 3633 3641
mp 393 3627 3642
spec 117 127 1729
mp 2420 3643 3644
intro 3645
mp 1487 1729 3646
imp 1557 89
subst 925 5 17 3640 2866
mp 1456 1729 1729
intro 3650
intro 3651
mp 1458 1729 3652
intro 3653
dne 3654
= 7 591
imp 3656 89
all 3657
imp 3658 89
spec 282 1 1729
spec 281 127 3660
spec 225 1 1729
spec 224 313 3662
mp 1486 3663 1729
mp 3648 3664 1729
mp 3659 3661 3665
mp 393 3655 3666
subst 777 17 5 3649 3667
mp 298 1729 3668
intro 3669
subst 1397 1 313 1729 1729
mp 1474 1729 3671
intro 3672
dne 3673
mp 298 1729 3674
intro 3675
mp 3648 3670 3676
intro 3677
dne 3678
intro 3679
mp 1488 3647 3680
intro 3681
mp 1491 1729 3682
intro 3683
imp 446 89
spec 125 1 1729
spec 124 313 3686
imp 1556 1557
imp 1557 1556
imp 3689 89
imp 3688 3690
spec 1407 1 1729
spec 1406 313 3692
mp 1397 3693 1729
mp 1474 3694 1729
mp 3688 1729 1729
intro 3696
intro 3697
mp 3691 3695 3698
intro 3699
dne 3700
* 127 591
= 59 3702
imp 3703 89
all 3704
imp 3705 89
imp 3685 1556
imp 3706 3707
imp 3707 3706
imp 3709 89
imp 3708 3710
= 70 799
imp 3712 89
all 3713
imp 3714 89
imp 1252 89
imp 3716 777
imp 3715 3717
imp 3717 3715
imp 3719 89
imp 3718 3720
imp 3721 89
imp 1361 3722
spec 1453 1 1729
spec 1452 17 3724
spec 3723 313 3725
mp 1397 3726 1729
mp 3708 1729 1729
intro 3728
intro 3729
mp 3711 3727 3730
intro 3731
dne 3732
mp 1477 1729 1729
intro 3734
intro 3735
mp 1481 1729 3736
intro 3737
dne 3738
mp 1474 3739 1729
subst 777 5 1475 3740 1729
mp 3706 3733 3741
mp 3685 3742 1729
mp 1556 3701 3743
mp 1557 3687 3744
mp 1486 1729 3745
intro 3746
mp 446 3633 1729
mp 393 3627 3748
mp 2420 3749 3644
mp 1486 1729 3750
intro 3751
mp 3685 3747 3752
intro 3753
dne 3754
intro 3755
mp 1487 1729 3756
subst 925 5 1475 3740 2866
imp 1252 3715
spec 279 1 1729
spec 278 17 3760
spec 3759 313 3761
mp 446 3762 3667
subst 777 1475 5 3758 3763
mp 298 1729 3764
intro 3765
* 142 593
= 59 3767
imp 3768 89
all 3769
imp 3770 89
subst 1391 1 313 1729 2798
* 313 17
* 591 127
= 3774 1
+ 17 1210
= 1 3702
= 3702 1
+ 51 127
* 17 3779
+ 51 142
* 127 3781
= 3782 1
* 17 51
+ 3784 1210
* 127 51
* 127 142
+ 3786 3787
+ 1 3787
= 3788 3789
spec 53 17 1729
refl 3785
law 3792
subst 3790 3784 17 3791 3793
* 127 246
+ 3786 268
= 3795 3796
* 142 8
+ 799 747
= 3798 3799
all 3800
spec 74 17 1729
spec 3801 51 3802
spec 3797 127 3803
subst 3783 3785 3776 3794 3804
= 3702 268
= 591 1
+ 127 51
+ 1 142
= 143 3809
spec 15 127 1729
spec 3810 51 3811
+ 142 51
= 1 3813
= 3813 1
+ 127 0
s 3816
+ 142 0
s 3818
= 3819 208
add0 127
law 3821
refl 3817
law 3823
subst 3820 3816 127 3822 3824
addS 127 0
law 3826
subst 3815 3817 313 3825 3827
refl 3808
law 3829
subst 3814 3808 313 3828 3830
subst 3807 3808 3779 3812 3831
refl 1475
law 3833
subst 3806 313 3779 3832 3834
subst 3778 3780 3776 3805 3835
subst 3777 1475 3776 3836 3834
* 3779 17
* 3781 127
= 3839 1
* 51 17
+ 3841 378
* 51 127
+ 3843 789
= 3844 1
+ 17 378
+ 127 789
= 3847 128
* 1 142
= 747 3849
spec 66 127 1729
spec 3850 17 3851
refl 3846
law 3853
subst 3848 378 1210 3852 3854
+ 1 789
= 3844 3856
spec 56 17 1729
refl 3842
law 3859
subst 3857 3841 17 3858 3860
subst 3845 3846 3776 3855 3861
* 3781 1
+ 55 747
= 3863 3864
+ 51 5
* 3866 1
+ 55 59
= 3867 3868
all 3869
spec 80 51 1729
spec 3870 127 3871
spec 3865 17 3872
subst 3840 3842 3776 3862 3873
* 1 127
= 3774 3875
refl 3773
law 3877
subst 3876 313 3779 3832 3878
subst 3775 3838 3776 3874 3879
subst 3775 3776 1475 3837 3880
= 3773 3773
= 601 3774
imp 3883 89
spec 3884 17 1729
mp 3882 3885 3878
intro 3886
subst 2493 3773 1475 3881 3887
subst 3771 313 1 3772 3888
subst 777 1475 5 3758 3889
mp 298 1729 3890
intro 3891
mp 3648 3766 3892
intro 3893
dne 3894
intro 3895
mp 1488 3757 3896
intro 3897
mp 1491 1729 3898
intro 3899
mp 1478 3684 3900
intro 3901
dne 3902
intro 3903
intro 3904
intro 3905
gen 3906
gen 3907
gen 3908
gen 3909
mp 1498 3622 3910
intro 3911
imp 276 764
imp 764 276
imp 3914 89
imp 3913 3915
imp 527 1343
all 3917
imp 398 1295
imp 298 3919
all 3920
= 59 161
imp 3922 89
all 3923
imp 3924 89
imp 3925 298
imp 298 3925
imp 3927 89
imp 3926 3928
imp 3929 89
imp 3921 3930
all 3931
spec 1432 5 1729
spec 3932 1 3933
spec 1430 17 3934
mp 3497 1729 1729
intro 3936
intro 3937
mp 3499 1729 3938
intro 3939
dne 3940
spec 3496 1 3941
mp 527 3942 1729
mp 1355 3943 1729
subst 527 1 127 3944 1729
mp 1049 1729 3945
intro 3946
dne 3947
intro 3948
intro 3949
gen 3950
mp 3918 3935 3951
mp 3913 1729 1729
intro 3953
intro 3954
mp 3916 3952 3955
intro 3956
dne 3957
mp 276 3958 1729
intro 3959
intro 3960
mp 1446 1729 3961
= 1 69
* 1 17
= 70 3964
spec 66 5 1729
spec 3965 1 3966
refl 59
law 3968
subst 3963 59 64 3967 3969
= 747 69
imp 3971 89
all 3972
imp 3973 89
imp 751 3974
= 752 69
imp 3976 89
all 3977
imp 3978 89
imp 2363 3979
all 3980
spec 279 17 1729
spec 3981 1 3982
spec 3975 5 3983
mp 1444 1729 1729
mp 764 3984 3985
subst 760 64 59 3970 3986
mp 276 1729 3987
intro 3988
= 747 163
imp 3990 89
all 3991
imp 3992 89
imp 1049 3993
spec 3981 5 3982
spec 3994 1 3995
mp 272 3996 1729
mp 276 1729 3997
intro 3998
mp 1444 3989 3999
intro 4000
dne 4001
intro 4002
mp 1447 3962 4003
intro 4004
intro 4005
gen 4006
gen 4007
gen 4008
mp 1454 3912 4009
intro 4010
imp 1214 298
imp 298 1214
imp 4013 89
imp 4012 4014
= 59 3787
imp 4016 89
all 4017
imp 4018 89
imp 4019 446
imp 446 4019
imp 4021 89
imp 4020 4022
imp 4023 89
imp 3921 4024
imp 3925 527
imp 527 3925
imp 4027 89
imp 4026 4028
imp 4029 89
imp 1345 4030
all 4031
spec 1420 5 1729
spec 4032 17 4033
spec 4025 1 4034
mp 1424 4035 1729
mp 4012 1729 1729
intro 4037
intro 4038
mp 4015 4036 4039
intro 4040
dne 4041
* 5 17
= 268 3875
spec 66 17 1729
spec 4044 5 4045
subst 777 69 4043 4046 1729
mp 1214 4042 4047
intro 4048
mp 1425 1729 4049
= 1 378
refl 69
law 4052
subst 4051 69 4043 4046 4053
= 70 163
imp 4055 89
all 4056
imp 4057 89
imp 1256 4058
spec 278 5 3760
spec 4059 17 4060
mp 298 4061 1729
subst 777 4043 69 4054 4062
intro 4063
mp 1426 4050 4064
intro 4065
intro 4066
gen 4067
gen 4068
gen 4069
mp 1433 4011 4070
intro 4071
= 59 163
imp 4073 89
all 4074
imp 4075 89
imp 446 1306
imp 298 4077
all 4078
imp 4079 89
imp 1302 4080
imp 4081 89
imp 4082 89
imp 97 4083
imp 4084 89
= 55 127
imp 4086 89
all 4087
imp 4088 89
imp 527 1306
imp 446 4090
all 4091
imp 4092 89
imp 4089 4093
imp 4094 89
imp 4095 89
imp 1302 4096
imp 4097 89
= 59 789
imp 4099 89
all 4100
imp 4101 89
* 142 51
= 59 4103
imp 4104 89
all 4105
imp 4106 89
imp 4102 4107
imp 3925 4108
imp 4098 4109
= 55 142
imp 4111 89
all 4112
imp 4113 89
imp 398 1306
imp 527 4115
all 4116
imp 4117 89
imp 4114 4118
imp 4119 89
imp 4120 89
imp 4089 4121
imp 4122 89
= 59 3784
imp 4124 89
all 4125
imp 4126 89
imp 1209 4127
imp 1214 4128
imp 4123 4129
all 4130
imp 1190 527
imp 398 4132
all 4133
imp 4134 89
imp 1182 4135
imp 4136 89
imp 4137 89
imp 1186 4138
imp 4139 89
imp 1204 1214
imp 1209 4141
imp 4140 4142
all 4143
all 4144
spec 1221 1 1729
spec 1220 5 4146
spec 4145 51 4147
spec 4131 17 4148
spec 4110 1 4149
spec 1317 1 1729
spec 1316 5 4151
mp 1345 4152 1729
mp 4085 4150 4153
= 3964 70
spec 4074 17 1729
= 1 163
spec 4044 1 4045
refl 70
law 4159
subst 4157 70 3964 4158 4160
mp 4155 4156 4161
intro 4162
mp 4076 4154 4163
mp 1412 4164 1729
subst 777 3784 17 3791 4165
intro 4166
mp 1413 1729 4167
spec 3759 5 3761
mp 446 4169 1729
intro 4170
mp 1414 4168 4171
intro 4172
intro 4173
gen 4174
gen 4175
gen 4176
mp 1421 4072 4177
intro 4178
= 5 51
imp 4180 89
mp 1394 1729 1729
intro 4182
intro 4183
mp 1396 1729 4184
intro 4185
dne 4186
spec 1393 5 4187
mp 777 4188 1729
= 51 5
= 51 1
imp 4191 89
imp 1390 4192
spec 204 51 1729
spec 4193 5 4194
mp 1354 4195 3444
subst 925 5 51 1729 2866
mp 4190 4196 4197
intro 4198
mp 4181 4189 4199
intro 4200
mp 1401 1729 4201
spec 92 5 1729
subst 764 5 1 1729 4203
intro 4204
mp 1292 4202 4205
intro 4206
intro 4207
intro 4208
gen 4209
gen 4210
mp 1408 4179 4211
intro 4212
spec 4193 1 4194
mp 1390 1729 1729
intro 4215
intro 4216
mp 1396 1729 4217
intro 4218
dne 4219
mp 1390 4214 4220
subst 1391 1 51 1729 2798
mp 4191 4221 4222
intro 4223
spec 1385 1 1729
mp 1306 4225 1729
mp 1295 4224 4226
intro 4227
intro 4228
gen 4229
mp 1400 4213 4230
intro 4231
spec 1383 1 1729
spec 1382 51 4233
mp 1306 4234 1729
spec 97 1 1729
mp 97 4235 4236
intro 4237
gen 4238
mp 1386 4232 4239
intro 4240
imp 819 89
imp 294 806
imp 136 4243
spec 229 5 1729
spec 4244 1 4245
imp 207 136
imp 764 4247
spec 1373 5 1729
spec 4248 1 4249
mp 777 4250 1729
mp 207 4251 1729
mp 123 4246 4252
spec 1373 1 1729
spec 1372 5 4254
mp 298 4255 1729
mp 4242 4256 1729
mp 219 4253 4257
mp 119 1729 4258
intro 4259
subst 925 5 0 1729 2866
subst 119 0 5 4261 1729
intro 4262
= 48 17
imp 4264 89
all 4265
imp 4266 89
spec 1379 5 1729
subst 446 1 0 1729 1729
mp 4267 4268 4269
mp 819 4263 4270
subst 1391 1 5 4271 2798
mp 119 1729 4272
intro 4273
mp 207 4260 4274
intro 4275
dne 4276
mp 119 1729 4277
intro 4278
subst 1391 1 0 1729 2798
subst 806 0 1 4280 1729
intro 4281
spec 1379 1 1729
subst 298 5 0 1729 1729
mp 1378 4283 4284
mp 206 4282 4285
mp 119 1729 4286
intro 4287
mp 4242 4279 4288
intro 4289
dne 4290
intro 4291
intro 4292
gen 4293
gen 4294
mp 1384 4241 4295
intro 4296
spec 49 1 1729
= 1 1233
refl 48
law 4300
subst 4299 48 5 1729 4301
subst 806 48 0 4298 4302
mp 819 1729 4303
intro 4304
gen 4305
mp 1377 1729 4306
intro 4307
dne 4308
intro 4309
gen 4310
mp 1380 4297 4311
intro 4312
all 867
imp 4314 89
= 128 163
imp 4316 89
all 4317
imp 4318 89
= 143 161
imp 4320 89
all 4321
imp 4322 89
= 162 5
imp 4324 89
all 4325
imp 4326 89
imp 4327 665
imp 4323 4328
spec 2437 70 2438
spec 4329 5 4330
= 143 799
imp 4332 89
all 4333
imp 4334 89
imp 259 4335
spec 289 17 1729
spec 4336 1 4337
= 0 1
imp 4339 89
imp 4340 259
imp 112 4341
spec 225 0 1729
spec 4342 1 4343
spec 112 1 1729
mp 112 4344 4345
refl 0
law 4347
subst 206 0 1 1729 4348
mp 206 1729 4349
intro 4350
mp 4340 4346 4351
mp 259 4338 4352
mp 4319 4331 4353
= 163 1
imp 4355 4327
spec 125 70 1729
spec 4356 5 4357
mp 774 4358 1729
mp 4315 4354 4359
intro 4360
* 17 0
mul0 17
law 4363
= 163 268
subst 4365 1 0 1729 4160
subst 4355 4362 0 4364 4366
subst 4157 70 5 1729 4160
subst 806 70 0 4367 4368
mp 819 1729 4369
intro 4370
mp 207 4361 4371
mp 132 1729 4372
intro 4373
gen 4374
mp 776 1729 4375
intro 4376
dne 4377
intro 4378
intro 4379
gen 4380
gen 4381
mp 1374 4313 4382
intro 4383
= 70 17
imp 4385 89
all 4386
imp 4387 89
spec 1297 5 1729
mp 4388 4389 4203
mp 777 4390 1729
mp 4180 4199 4391
intro 4392
intro 4393
mp 1363 1729 4394
mp 1440 1729 1729
intro 4396
intro 4397
mp 1442 1729 4398
intro 4399
dne 4400
spec 1439 1 4401
mp 446 4402 1729
mp 1355 4403 1729
subst 446 1 17 4404 1729
mp 272 1729 4405
intro 4406
dne 4407
intro 4408
intro 4409
gen 4410
intro 4411
mp 1364 4395 4412
intro 4413
intro 4414
gen 4415
gen 4416
mp 1370 4384 4417
intro 4418
spec 3917 1 1729
mp 446 4420 1729
mp 298 4421 1729
intro 4422
intro 4423
gen 4424
intro 4425
gen 4426
gen 4427
mp 1348 4419 4428
intro 4429
= 51 0
imp 4431 99
= 246 51
imp 4433 89
all 4434
imp 4435 89
= 7 51
imp 4437 89
all 4438
imp 4439 89
* 51 69
+ 4441 1
= 4442 69
imp 4443 89
imp 4440 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4436 4449
imp 4450 89
imp 4432 4451
imp 4452 89
imp 527 4077
all 4454
imp 4455 89
imp 1302 4456
imp 4457 89
imp 4458 89
imp 4089 4459
imp 4460 89
imp 4431 206
* 51 5
+ 4463 1
= 4464 378
imp 4465 89
imp 4440 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4436 4471
imp 4472 89
imp 4462 4473
imp 4474 89
imp 4475 1609
imp 4461 4476
= 70 394
imp 4478 89
all 4479
imp 4480 89
imp 1190 1257
all 4482
imp 4483 89
imp 1256 4484
imp 4485 89
imp 4486 89
imp 4481 4487
imp 4488 89
* 394 127
= 856 4490
imp 4491 89
imp 453 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 255 4497
imp 4498 89
imp 1082 4499
imp 4500 89
imp 2374 1277
all 4502
imp 4503 89
imp 764 4504
imp 4505 89
imp 4506 89
imp 756 4507
imp 4508 89
imp 4501 4509
imp 4489 4510
all 4511
all 4512
spec 1290 5 1729
spec 4513 1 4514
spec 1288 51 4515
spec 4477 59 4516
imp 527 1296
all 4518
imp 527 1307
all 4520
imp 4521 89
imp 97 4522
imp 4523 89
imp 4524 89
imp 4089 4525
imp 4526 89
imp 4519 4527
spec 1317 5 1729
spec 4528 1 4529
mp 1298 4530 1729
mp 1315 4517 4531
* 51 59
+ 4533 0
= 4534 59
imp 4535 89
imp 4436 4536
imp 4537 89
= 69 0
imp 4431 4539
* 51 378
+ 4541 1
= 4542 378
imp 4543 89
imp 4440 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4436 4549
imp 4550 89
imp 4540 4551
imp 4552 89
imp 4446 4553
imp 4431 819
+ 3841 1
= 4556 789
imp 4557 89
imp 4440 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4436 4563
imp 4564 89
imp 4555 4565
imp 4566 89
imp 4468 4567
all 4568
* 394 142
= 825 4570
imp 4571 89
imp 824 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 523 4577
imp 4578 89
imp 820 4579
imp 4580 89
imp 1269 4581
all 4582
all 4583
spec 864 59 1729
spec 4584 51 4585
spec 4569 59 4586
spec 4554 0 4587
spec 250 0 1729
mp 4436 1729 4589
+ 4441 0
= 4591 1
+ 64 0
add0 64
law 4594
+ 1 0
= 4591 4596
= 4441 1
* 51 64
spec 56 64 1729
= 4441 55
refl 4533
law 4602
subst 4601 59 64 3967 4603
subst 4598 4599 64 4600 4604
refl 4534
law 4606
subst 4597 4533 64 4605 4607
subst 4592 4593 64 4595 4608
subst 4592 64 59 3970 4609
mp 4535 4590 4610
intro 4611
mp 4538 4588 4612
mp 4453 4532 4613
intro 4614
gen 4615
gen 4616
mp 1342 4430 4617
intro 4618
mp 1302 1729 2800
mp 97 1729 4236
spec 1293 1 1729
spec 1292 51 4622
mp 1295 4623 4422
intro 4624
intro 4625
gen 4626
mp 1309 4621 4627
intro 4628
mp 1312 4620 4629
intro 4630
intro 4631
gen 4632
gen 4633
mp 1318 4619 4634
intro 4635
gen 4205
gen 4637
mp 1294 4636 4638
intro 4639
mp 1262 1729 1729
intro 4641
intro 4642
mp 1264 1729 4643
intro 4644
dne 4645
mp 1256 1729 1729
intro 4647
intro 4648
mp 1261 4646 4649
intro 4650
dne 4651
spec 2361 1 1729
= 127 208
imp 4654 89
all 4655
spec 213 17 1729
mp 1173 4657 1729
= 992 17
* 992 208
= 4660 235
* 542 17
* 4662 208
* 127 208
= 4663 4664
= 4662 127
imp 4665 4666
* 549 127
* 4668 208
= 4669 236
= 4668 5
imp 4670 4671
all 4672
spec 244 992 1729
spec 4673 17 4674
spec 4667 1 4675
* 4662 1
= 4677 268
* 4662 142
= 4679 1
* 394 163
* 542 161
= 4682 1
* 542 394
= 4684 1
= 1 789
imp 1117 818
+ 789 1
= 4688 4684
imp 4689 89
imp 798 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 389 4695
imp 4696 89
imp 4687 4697
imp 4698 89
= 747 4684
imp 4700 89
all 4701
imp 4702 89
* 549 542
= 752 4704
imp 4705 89
all 4706
imp 4707 89
= 142 0
imp 4709 206
= 246 394
imp 4711 89
all 4712
imp 4713 89
= 7 542
imp 4715 89
all 4716
imp 4717 89
+ 992 1
= 4719 4704
imp 4720 89
imp 4718 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4714 4726
imp 4727 89
imp 4710 4728
imp 4729 89
imp 4730 4700
imp 4708 4731
= 394 0
imp 4733 206
= 246 542
imp 4735 89
all 4736
imp 4737 89
= 7 549
imp 4739 89
all 4740
imp 4741 89
* 542 5
+ 4743 1
= 4744 17
imp 4745 89
imp 4742 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4738 4751
imp 4752 89
imp 4734 4753
imp 4754 89
imp 4755 753
imp 2370 4756
all 4757
spec 880 127 1729
spec 4758 4570 4759
spec 4732 17 4760
= 747 542
imp 4762 89
all 4763
imp 4764 89
= 752 549
imp 4766 89
all 4767
imp 4768 89
* 549 5
= 752 4770
imp 4771 89
all 4772
imp 4773 89
imp 4769 4774
= 2366 69
imp 4776 89
all 4777
imp 4778 89
imp 2370 4779
all 4780
spec 279 127 1729
spec 4781 394 4782
spec 4775 142 4783
= 747 394
imp 4785 89
all 4786
imp 4787 89
= 59 549
imp 4789 89
all 4790
imp 4791 89
imp 1190 398
imp 4792 4793
all 4794
imp 4795 89
imp 4788 4796
imp 4797 89
imp 4798 89
imp 4765 4799
mp 4765 1729 1729
intro 4801
intro 4802
mp 4800 1729 4803
intro 4804
dne 4805
mp 4765 4784 4806
mp 4703 4761 4807
mp 4699 4808 1729
refl 378
law 4810
subst 4686 378 4570 4809 4811
subst 4685 378 1210 3852 4812
= 4682 2366
refl 4681
law 4815
subst 4814 163 142 1729 4816
subst 4683 4570 1210 4813 4817
* 127 394
* 5 4819
= 1 4682
* 5 127
* 394 4822
* 542 1205
= 4824 1
* 5 4490
* 542 142
* 17 4827
= 4828 70
* 1 542
= 2366 4830
spec 66 394 1729
spec 4831 127 4832
refl 4826
law 4834
subst 4829 4490 4819 4833 4835
* 5 394
* 4837 127
* 17 542
* 4839 1
* 17 2366
= 4840 4841
* 163 1
* 127 59
= 4843 4844
all 4845
spec 86 5 1729
spec 4846 394 4847
spec 4842 127 4848
* 992 127
= 4679 3849
spec 4831 5 4832
refl 4850
law 4853
subst 4851 992 4837 4852 4854
= 1 4679
* 542 70
= 4677 4857
* 4770 1
* 549 59
= 4859 4860
all 4861
spec 86 394 1729
spec 4862 5 4863
spec 4858 127 4864
subst 4856 4850 4823 4865 4854
subst 4825 4850 4838 4855 4866
subst 4825 4838 4826 4849 4867
subst 4825 4826 4820 4836 4868
spec 3850 5 3851
subst 4814 163 4822 4870 4816
subst 4683 4823 4820 4869 4871
subst 4821 4681 4820 4872 4816
* 4839 142
= 4874 1
subst 4875 4826 4820 4836 4849
subst 4680 4838 4820 4876 4855
subst 4680 4820 4681 4873 4877
subst 4680 4681 1210 4818 4878
subst 4678 127 208 1729 4879
mp 4661 4676 4880
mp 4659 1729 4881
intro 4882
gen 4883
mp 4656 4658 4884
intro 4885
dne 4886
mp 757 4653 4887
intro 4888
mp 2363 1729 4889
intro 4890
gen 4891
mp 1255 4652 4892
intro 4893
dne 4894
mp 760 1729 4895
mp 1252 1729 1729
intro 4897
intro 4898
mp 1264 1729 4899
intro 4900
dne 4901
spec 749 1 1729
= 799 17
* 799 208
= 4905 235
* 394 17
* 4907 208
= 4908 4664
= 4907 127
imp 4909 4910
* 542 127
* 4912 208
= 4913 236
= 4912 5
imp 4914 4915
all 4916
spec 244 799 1729
spec 4917 17 4918
spec 4911 1 4919
* 4907 1
= 4921 268
* 4907 142
= 4923 1
* 163 142
* 161 394
= 4926 1
* 1 394
= 4926 4928
refl 4925
law 4930
subst 4929 163 394 1729 4931
subst 4927 4570 1210 4813 4932
* 5 3787
= 1 4926
* 4822 142
* 1205 1
* 17 747
= 4937 4938
spec 4846 127 4847
spec 4939 142 4940
subst 4929 163 4822 4870 4931
subst 4927 4936 4934 4941 4942
subst 4935 4925 4934 4943 4931
* 5 142
* 4945 127
* 1200 142
= 4947 1
* 5 789
* 17 4570
= 4950 70
= 752 4928
spec 66 142 1729
spec 4952 127 4953
refl 4949
law 4955
subst 4951 789 3787 4954 4956
* 1200 1
* 17 752
= 4958 4959
spec 4846 142 4847
spec 4960 127 4961
subst 4948 4949 4934 4957 4962
= 4923 3849
spec 4952 5 4953
* 799 127
refl 4966
law 4967
subst 4964 799 4945 4965 4968
subst 4924 4946 4934 4963 4969
subst 4924 4934 4925 4944 4970
subst 4924 4925 1210 4933 4971
subst 4922 127 208 1729 4972
mp 4906 4920 4973
mp 4904 1729 4974
intro 4975
gen 4976
mp 4656 4658 4977
intro 4978
dne 4979
mp 761 4903 4980
intro 4981
mp 751 1729 4982
intro 4983
gen 4984
mp 1251 4902 4985
intro 4986
dne 4987
mp 764 1729 4988
= 752 4945
imp 4990 89
all 4991
= 752 4837
imp 4993 89
all 4994
imp 4995 89
* 5 542
= 752 4997
imp 4998 89
all 4999
imp 5000 89
imp 4800 89
= 752 542
imp 5003 89
all 5004
imp 5005 89
= 59 720
imp 5007 89
all 5008
imp 5009 89
imp 4792 1190
imp 5010 5011
all 5012
imp 5013 89
imp 5006 5014
imp 5015 89
imp 5016 89
imp 4769 5017
imp 5018 89
* 17 549
= 59 5020
imp 5021 89
all 5022
imp 5023 89
= 59 4839
imp 5025 89
all 5026
imp 5027 89
imp 5028 1204
imp 5024 5029
imp 5019 5030
= 2366 720
imp 5032 89
all 5033
imp 5034 89
= 2366 549
imp 5036 89
all 5037
imp 5038 89
= 59 1678
imp 5040 89
all 5041
imp 5042 89
imp 5010 4792
imp 5043 5044
all 5045
imp 5046 89
imp 5039 5047
imp 5048 89
imp 5049 89
imp 5035 5050
imp 5051 89
* 17 720
= 59 5053
imp 5054 89
all 5055
imp 5056 89
imp 5024 5028
imp 5057 5058
imp 5052 5059
all 5060
= 268 1678
imp 5062 89
all 5063
imp 5064 89
= 268 720
imp 5066 89
all 5067
imp 5068 89
= 59 1685
imp 5070 89
all 5071
imp 5072 89
imp 5043 527
imp 5073 5074
all 5075
imp 5076 89
imp 5069 5077
imp 5078 89
imp 5079 89
imp 5065 5080
imp 5081 89
* 17 1678
= 59 5083
imp 5084 89
all 5085
imp 5086 89
imp 5057 1214
imp 5087 5088
imp 5082 5089
all 5090
all 5091
= 268 1685
imp 5093 89
all 5094
imp 5095 89
= 59 1774
imp 5097 89
all 5098
imp 5099 89
imp 5100 1191
all 5101
imp 5102 89
imp 1186 5103
imp 5104 89
imp 5105 89
imp 5096 5106
imp 5107 89
* 17 1685
= 59 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 1215
imp 5108 5114
all 5115
all 5116
all 5117
spec 1221 394 1729
spec 5118 142 5119
spec 5092 127 5120
spec 5061 1 5121
spec 5031 142 5122
mp 5002 5123 1729
spec 4831 1 4832
= 1 4743
refl 752
law 5127
subst 5126 752 5 1729 5128
subst 806 752 4928 5125 5129
subst 2374 5 4928 5130 1729
mp 5001 5124 5131
spec 4994 1 1729
spec 4952 1 4953
mp 3850 5133 5134
intro 5135
mp 4996 5132 5136
spec 1047 1 1729
= 394 208
imp 5139 89
all 5140
imp 4709 89
spec 213 142 1729
mp 5142 5143 1729
= 799 127
= 4905 4664
* 142 208
= 4908 5147
= 4907 142
imp 5148 5149
spec 4917 127 4918
spec 5150 1 5151
= 4921 747
* 4907 542
= 5154 1
* 4570 5
* 4684 17
= 5157 1
* 4704 5
* 720 549
* 5160 17
= 5161 1
* 549 4743
* 549 17
* 720 5164
= 5165 1
* 549 1200
* 127 542
* 720 5168
= 5169 1
* 5164 394
* 720 127
* 5172 542
= 5173 4830
refl 5171
law 5175
subst 5174 5164 127 1729 5176
* 394 549
* 17 5178
= 1 5173
= 5173 1
* 5020 394
* 127 720
* 5183 542
= 5184 1
* 549 394
* 17 5186
* 720 542
* 127 5188
= 5189 268
* 720 1
* 1 720
= 5191 5192
spec 66 549 1729
spec 5193 394 5194
refl 5187
law 5196
subst 5190 5186 5178 5195 5197
* 5183 1
* 127 5191
= 5199 5200
* 799 1
* 142 59
= 5202 5203
all 5204
spec 86 17 1729
spec 5205 549 5206
spec 5201 394 5207
subst 5185 5187 5179 5198 5208
spec 5193 17 5194
subst 5174 5164 5020 5210 5176
subst 5181 5182 5179 5209 5211
subst 5180 5171 5179 5212 5176
* 5172 1
* 720 268
= 5214 5215
* 1678 5
* 5217 1
* 1678 59
= 5218 5219
all 5220
spec 86 549 1729
spec 5221 17 5222
spec 5216 394 5223
subst 5180 5171 5167 5224 5176
subst 5170 5171 5182 5211 5225
subst 5170 5182 5187 5208 5226
subst 5170 5187 5179 5198 5227
subst 5170 5179 5171 5213 5228
subst 5170 5171 4819 5177 5229
= 5165 5191
refl 5163
law 5232
subst 5231 4743 1200 1729 5233
subst 5166 5167 4819 5230 5234
* 542 549
* 5 5236
= 1 5165
* 549 4997
* 720 5020
= 5240 1
* 5 4704
* 17 5160
= 5243 70
spec 5193 542 5194
refl 5242
law 5246
subst 5244 4704 5236 5245 5247
* 5 549
* 5249 542
* 5053 1
* 17 5191
= 5251 5252
spec 4846 549 4847
spec 5253 542 5254
* 4770 542
* 720 17
* 5257 549
* 1 549
= 5258 5259
spec 5193 5 5194
refl 5256
law 5262
subst 5260 4770 5249 5261 5263
= 1 5258
* 5257 1
* 720 70
= 5266 5267
spec 5221 5 5222
spec 5268 542 5269
subst 5265 5256 5239 5270 5263
subst 5241 5256 5250 5264 5271
subst 5241 5250 5242 5255 5272
subst 5241 5242 5237 5248 5273
* 549 1
= 5275 5259
spec 66 542 1729
spec 5276 5 5277
subst 5231 4743 4997 5278 5233
subst 5166 5239 5237 5274 5279
subst 5238 5163 5237 5280 5233
* 5236 5
* 549 720
* 5283 17
= 5284 1
* 542 5249
* 549 5053
= 5287 1
* 4997 549
* 5020 1
* 17 5275
= 5290 5291
spec 4846 542 4847
spec 5292 549 5293
* 4743 549
* 5164 720
= 5296 5192
refl 5295
law 5298
subst 5297 4743 4997 5278 5299
= 1 5296
* 5164 1
* 549 70
= 5302 5303
* 720 5
* 5305 1
* 720 59
= 5306 5307
all 5308
spec 86 542 1729
spec 5309 5 5310
spec 5304 549 5311
subst 5301 5295 5286 5312 5299
subst 5288 5295 5289 5300 5313
subst 5288 5289 5237 5294 5314
* 542 4770
* 549 5257
= 5317 5275
refl 5316
law 5319
subst 5318 4770 5249 5261 5320
* 5283 1
* 549 5191
= 5322 5323
spec 5309 549 5310
spec 5324 5 5325
subst 5285 5316 5286 5321 5326
subst 5285 5286 5237 5315 5327
= 5161 3964
refl 5159
law 5330
subst 5329 4704 5236 5245 5331
subst 5162 5282 5237 5328 5332
subst 5162 5237 5163 5281 5333
subst 5162 5163 4819 5235 5334
= 5157 3964
imp 4733 4709
+ 4684 1
= 5338 5160
imp 5339 89
imp 4742 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 4738 5345
imp 5346 89
imp 5337 5347
imp 5348 89
= 2366 5160
imp 5350 89
all 5351
imp 5352 89
* 1678 720
= 5275 5354
imp 5355 89
all 5356
imp 5357 89
= 542 0
imp 5359 206
= 246 549
imp 5361 89
all 5362
imp 5363 89
= 7 720
imp 5365 89
all 5366
imp 5367 89
+ 4770 1
= 5369 5354
imp 5370 89
imp 5368 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5364 5376
imp 5377 89
imp 5360 5378
imp 5379 89
imp 5380 5350
imp 5358 5381
= 5191 17
imp 5383 89
all 5384
imp 5385 89
= 549 0
imp 5387 206
= 246 720
imp 5389 89
all 5390
imp 5391 89
= 7 1678
imp 5393 89
all 5394
imp 5395 89
+ 5305 1
= 5397 17
imp 5398 89
imp 5396 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5392 5404
imp 5405 89
imp 5388 5406
imp 5407 89
= 5275 5
imp 5408 5409
imp 5386 5410
all 5411
spec 880 394 1729
spec 5412 4704 5413
spec 5382 142 5414
= 5275 1678
imp 5416 89
all 5417
imp 5418 89
= 5275 5217
imp 5420 89
all 5421
imp 5422 89
imp 5419 5423
= 5191 69
imp 5425 89
all 5426
imp 5427 89
imp 5386 5428
all 5429
spec 279 394 1729
spec 5430 549 5431
spec 5424 542 5432
mp 5035 1729 1729
intro 5434
intro 5435
mp 5051 1729 5436
intro 5437
dne 5438
mp 5035 5433 5439
mp 5353 5415 5440
mp 5349 5441 1729
refl 5156
law 5443
subst 5336 4570 4704 5442 5444
subst 5158 5159 4819 5335 5445
* 142 394
* 5 5447
= 1 5157
* 5447 5
* 394 542
* 5451 17
= 5452 1
* 142 4837
* 394 4839
= 5455 1
* 4945 394
spec 4960 394 4961
* 799 394
= 5154 4830
refl 5459
law 5461
subst 5460 799 4945 4965 5462
= 1 5154
* 394 70
= 4921 5465
* 4743 1
* 542 59
= 5467 5468
all 5469
spec 86 142 1729
spec 5470 5 5471
spec 5466 394 5472
subst 5464 5459 5454 5473 5462
subst 5456 5459 5457 5463 5474
subst 5456 5457 5448 5458 5475
* 142 992
* 394 4662
= 5478 752
refl 5477
law 5480
subst 5479 992 4837 4852 5481
* 5451 1
* 394 2366
= 5483 5484
spec 5470 394 5471
spec 5485 5 5486
subst 5453 5477 5454 5482 5487
subst 5453 5454 5448 5476 5488
spec 4831 142 4832
subst 5336 4570 5447 5490 5444
subst 5158 5450 5448 5489 5491
subst 5449 5156 5448 5492 5444
subst 5155 5457 5448 5458 5463
subst 5155 5448 5156 5493 5494
subst 5155 5156 4819 5446 5495
subst 5153 394 208 1729 5496
mp 5146 5152 5497
mp 5145 1729 5498
intro 5499
gen 5500
mp 5141 5144 5501
intro 5502
dne 5503
mp 269 5138 5504
intro 5505
mp 1049 1729 5506
intro 5507
gen 5508
mp 4992 5137 5509
intro 5510
dne 5511
mp 272 1729 5512
intro 5513
gen 5514
mp 755 1729 5515
intro 5516
dne 5517
intro 5518
intro 5519
gen 5520
mp 1279 4989 5521
intro 5522
mp 1282 4896 5523
intro 5524
mp 1285 1729 5525
intro 5526
imp 756 777
imp 2374 5528
all 5529
imp 5530 89
imp 760 5531
imp 5532 89
imp 5533 89
imp 756 5534
imp 5535 89
= 1234 789
imp 5537 89
imp 1232 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 1228 5543
imp 5544 89
imp 1224 5545
imp 5546 89
= 1234 4570
imp 5548 89
imp 1232 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 1228 5554
imp 5555 89
imp 1224 5556
imp 5557 89
imp 5558 206
spec 1247 378 1729
spec 5559 1 5560
imp 206 819
+ 4043 1
= 5563 4570
imp 5564 89
imp 409 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 259 5570
imp 5571 89
imp 5562 5572
imp 5573 89
subst 5574 5 0 1729 1729
mp 5547 5561 5575
subst 1391 1 0 5576 2798
= 268 0
imp 5578 89
all 5579
imp 5580 89
imp 760 1378
imp 756 5582
all 5583
imp 5584 89
imp 5581 5585
imp 5586 89
= 747 0
imp 5588 89
all 5589
imp 5590 89
spec 102 127 1729
mp 5591 1729 5592
spec 102 17 1729
mp 5581 1729 5594
imp 2374 760
imp 4765 5596
all 2365
spec 1162 17 1729
spec 5598 142 5599
spec 5597 1 5600
mp 1182 1729 1729
intro 5602
intro 5603
mp 1198 1729 5604
intro 5605
dne 5606
mp 1182 5601 5607
mp 756 5608 1729
subst 298 17 0 1729 5609
intro 5610
intro 5611
gen 5612
mp 5584 5595 5613
intro 5614
mp 5587 5593 5615
intro 5616
subst 5536 0 1 5577 5617
mp 1285 1729 5618
intro 5619
mp 4242 5527 5620
intro 5621
dne 5622
intro 5623
intro 5624
gen 5625
gen 5626
gen 5627
gen 5628
mp 1291 4640 5629
intro 5630
mp 1224 1729 1729
intro 5632
intro 5633
mp 1244 1729 5634
intro 5635
dne 5636
mp 1223 5637 4348
intro 5638
gen 5639
gen 5640
mp 1248 5631 5641
intro 5642
= 59 5168
imp 5644 89
all 5645
imp 5646 89
= 59 4819
imp 5648 89
all 5649
imp 5650 89
* 142 549
= 59 5652
imp 5653 89
all 5654
imp 5655 89
* 142 542
= 59 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 298
imp 5656 5662
all 5663
imp 5664 89
imp 5651 5665
imp 5666 89
imp 5667 89
imp 5647 5668
imp 5669 89
imp 5670 89
all 5671
* 394 720
= 59 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 944
all 5678
imp 5679 89
imp 298 5680
imp 5681 89
imp 5682 89
imp 5656 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
spec 1157 4945 1729
spec 5688 4822 5689
= 70 3787
imp 5691 89
all 5692
imp 5693 89
= 268 4819
imp 5695 89
all 5696
imp 5697 89
= 268 5168
imp 5699 89
all 5700
imp 5701 89
mp 5667 1729 1729
intro 5703
intro 5704
mp 5669 1729 5705
intro 5706
dne 5707
mp 5664 1729 1729
intro 5709
intro 5710
mp 5666 5708 5711
intro 5712
dne 5713
spec 5663 17 5714
= 1200 1200
spec 5700 394 1729
refl 1200
law 5718
mp 5716 5717 5719
intro 5720
mp 5702 5715 5721
= 1205 1205
spec 5696 142 1729
refl 1205
law 5725
mp 5723 5724 5726
intro 5727
mp 5698 5722 5728
= 268 5447
imp 5730 89
all 5731
imp 5732 89
= 70 5447
imp 5734 89
all 5735
imp 5736 89
imp 764 760
imp 1049 5738
spec 5598 5 5599
spec 5739 3787 5740
= 268 5657
imp 5742 89
all 5743
imp 5744 89
= 268 5652
imp 5746 89
all 5747
imp 5748 89
= 59 5178
imp 5750 89
all 5751
imp 5752 89
imp 5753 446
imp 5677 5754
= 70 5657
imp 5756 89
all 5757
imp 5758 89
all 5755
imp 5760 89
imp 5759 5761
= 70 5652
imp 5763 89
all 5764
imp 5765 89
imp 5762 89
imp 5767 89
imp 5766 5768
mp 5767 1729 1729
intro 5770
intro 5771
mp 5769 1729 5772
intro 5773
dne 5774
mp 5760 1729 1729
intro 5776
intro 5777
mp 5762 5775 5778
intro 5779
dne 5780
spec 5755 17 5781
mp 5749 5782 1729
mp 5745 5783 1729
mp 272 5741 5784
= 59 5451
imp 5786 89
all 5787
imp 5788 89
= 4921 992
imp 5790 89
all 5791
imp 5792 89
imp 777 5793
= 4677 4743
imp 5795 89
all 5796
imp 5797 89
imp 777 5798
all 5799
spec 1171 127 1729
spec 5800 1 5801
spec 5794 142 5802
mp 5016 1729 1729
intro 5804
intro 5805
mp 5018 1729 5806
intro 5807
dne 5808
mp 5013 1729 1729
intro 5810
intro 5811
mp 5015 5809 5812
intro 5813
dne 5814
spec 5012 1 5815
= 5202 5652
imp 5817 89
all 5818
imp 5819 89
imp 1117 89
imp 5793 777
imp 5142 5822
imp 4733 89
imp 5798 777
imp 5824 5825
all 5826
spec 1177 127 1729
spec 5827 1 5828
spec 5823 542 5829
mp 5821 5830 1729
= 1 799
refl 268
law 5833
subst 5832 268 5 1729 5834
mp 5766 1729 1729
intro 5836
intro 5837
mp 5769 1729 5838
intro 5839
dne 5840
subst 5677 5 268 5835 5841
mp 5820 5831 5842
mp 4792 5816 5843
= 5202 5657
imp 5845 89
all 5846
imp 5847 89
spec 5823 394 5829
mp 5821 5849 1729
mp 5759 1729 1729
intro 5851
intro 5852
mp 5762 5775 5853
intro 5854
dne 5855
subst 5753 5 268 5835 5856
mp 5848 5850 5857
mp 1190 5844 5858
mp 398 5803 5859
subst 5789 268 5 1729 5860
mp 5737 5785 5861
mp 5733 1729 5862
intro 5863
gen 5864
mp 763 5729 5865
intro 5866
dne 5867
mp 5694 1729 5868
intro 5869
gen 5870
mp 5672 5690 5871
intro 5872
dne 5873
mp 1214 1729 5874
intro 5875
= 1 1210
= 3875 0
spec 49 17 1729
subst 5878 0 5 4261 5879
refl 4043
law 5881
subst 5877 4043 0 5880 5882
spec 102 1 1729
subst 777 0 4043 5883 5884
mp 1214 1729 5885
intro 5886
mp 4242 5876 5887
intro 5888
dne 5889
intro 5890
intro 5891
intro 5892
gen 5893
gen 5894
gen 5895
gen 5896
gen 5897
mp 1222 5643 5898
intro 5899
spec 270 1 1729
= 142 208
imp 5902 89
all 5903
spec 213 127 1729
mp 5821 5905 1729
= 163 17
* 163 208
= 5908 235
* 161 208
= 5910 4664
= 161 127
imp 5911 5912
* 4490 208
= 5914 236
= 4490 5
imp 5915 5916
all 5917
spec 244 163 1729
spec 5918 17 5919
spec 5913 1 5920
* 161 1
= 5922 268
* 789 5
* 4570 17
= 5925 1
spec 4952 17 4953
subst 5926 161 1205 5927 1729
= 1 5925
* 3787 5
* 5447 17
= 5931 1
* 127 4945
* 142 1200
= 5934 1
* 142 70
= 5922 5936
* 992 1
* 394 59
= 5938 5939
all 5940
spec 86 127 1729
spec 5941 5 5942
spec 5937 142 5943
subst 4935 4925 5933 5944 4931
subst 5935 4925 4936 4942 5945
subst 5935 4936 4934 4941 5946
* 127 799
* 142 4907
= 5949 747
refl 5948
law 5951
subst 5950 799 4945 4965 5952
* 5447 1
* 142 752
= 5954 5955
spec 5941 142 5942
spec 5956 5 5957
subst 5932 5948 5933 5953 5958
subst 5932 5933 4934 5947 5959
= 5925 3964
refl 5924
law 5962
subst 5961 789 3787 4954 5963
subst 5926 5930 4934 5960 5964
subst 5929 5924 4934 5965 5963
subst 4927 4934 5924 5966 4943
subst 4927 5924 1205 5928 5967
subst 5923 142 208 1729 5968
mp 5909 5921 5969
mp 5907 1729 5970
intro 5971
gen 5972
mp 5904 5906 5973
intro 5974
dne 5975
mp 774 5901 5976
intro 5977
mp 272 1729 5978
intro 5979
gen 5980
mp 1167 1729 5981
intro 5982
dne 5983
intro 5984
intro 5985
gen 5986
gen 5987
gen 5988
mp 1178 5900 5989
intro 5990
* 789 1
= 5992 161
imp 5993 89
all 5994
imp 5995 89
spec 5994 1 1729
= 5924 1
* 127 70
* 142 163
= 6000 747
refl 5999
law 6002
subst 6001 70 5 1729 6003
* 1 1210
= 1 6000
= 6000 1
* 127 3964
* 142 4822
= 6009 1
* 1 378
= 4949 59
refl 6011
law 6013
subst 6012 378 1210 3852 6014
* 3875 17
* 4945 1
* 5 747
= 6017 6018
spec 86 1 1729
spec 85 127 6020
spec 6019 17 6021
* 268 17
= 4966 3875
spec 3850 1 3851
refl 6023
law 6026
subst 6024 268 3875 6025 6027
= 1 4966
spec 5941 1 5942
spec 5204 17 6030
subst 6029 6023 6008 6031 6027
subst 6010 6023 6016 6028 6032
subst 6010 6016 6011 6022 6033
subst 6010 6011 6005 6015 6034
subst 6001 70 3964 4158 6003
subst 6007 6008 6005 6035 6036
subst 6006 5999 6005 6037 6003
* 1210 1
= 5930 1
* 17 3875
= 5933 1
* 3964 127
* 4822 1
* 5 268
= 6044 6045
spec 85 17 6020
spec 6046 127 6047
* 70 127
= 4925 3849
refl 6049
law 6051
subst 6050 70 3964 4158 6052
= 1 4925
spec 5205 1 5206
spec 4845 127 6055
subst 6054 6049 6041 6056 6052
subst 6042 6049 6043 6053 6057
subst 6042 6043 6005 6048 6058
* 17 268
= 5948 268
refl 6060
law 6062
subst 6061 268 3875 6025 6063
* 3787 1
* 127 747
= 6065 6066
spec 5205 127 5206
spec 6067 1 6068
subst 6040 6060 6041 6064 6069
subst 6040 6041 6005 6059 6070
= 5924 64
refl 1164
law 6073
subst 6072 378 1210 3852 6074
subst 5998 6039 6005 6071 6075
subst 5998 6005 5999 6038 6076
subst 5998 5999 163 6004 6077
mp 1165 5997 6078
intro 6079
mp 5996 1729 6080
intro 6081
gen 6082
mp 776 1729 6083
intro 6084
dne 6085
intro 6086
gen 6087
gen 6088
gen 6089
mp 1172 5991 6090
intro 6091
= 752 127
imp 6093 89
all 6094
imp 6095 89
= 5203 17
spec 6094 59 1729
* 394 69
= 6099 1
* 4907 5
= 6101 1
= 6101 64
refl 5202
law 6104
subst 6103 799 127 1729 6105
subst 6102 268 17 1729 6106
= 1 6101
spec 5466 1 5472
subst 6108 5202 5203 6109 6105
subst 6100 5202 17 6107 6110
mp 6097 6098 6111
intro 6112
mp 6096 1729 6113
intro 6114
gen 6115
mp 271 1729 6116
intro 6117
dne 6118
mp 751 1729 6119
intro 6120
gen 6121
mp 271 1729 6122
intro 6123
dne 6124
intro 6125
intro 6126
gen 6127
gen 6128
gen 6129
mp 1163 6092 6130
intro 6131
= 25 17
imp 6133 89
all 6134
imp 6135 89
imp 398 944
all 6137
imp 6138 89
imp 298 6139
imp 6140 89
imp 6141 89
imp 527 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 2210 6147
imp 2230 1152
all 6149
spec 1155 5 1729
spec 6150 5 6151
spec 6148 1 6152
spec 107 5 1729
mp 6136 6153 6154
gen 6155
gen 6156
mp 1158 6132 6157
intro 6158
= 25 313
imp 6160 89
all 6161
imp 6162 89
imp 6163 1152
all 6164
all 6165
imp 1155 6166
all 6167
imp 2287 1152
all 6169
all 6170
ind 1155
imp 446 887
all 6173
imp 6174 89
imp 92 6175
imp 6176 89
imp 6177 89
imp 298 6178
imp 6179 89
spec 1150 1 1729
imp 446 446
imp 298 6182
all 6183
imp 6184 89
imp 4388 6185
imp 6186 89
imp 6187 89
imp 777 6188
imp 6189 89
spec 885 5 1729
mp 2287 6191 1729
subst 925 5 0 6192 2866
spec 895 1 1729
subst 6190 0 5 6193 6194
mp 6180 6181 6195
intro 6196
intro 6197
gen 6198
gen 6199
mp 6171 6172 6200
imp 818 1391
= 908 17
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 453 6207
imp 6208 89
imp 523 6209
imp 6210 89
imp 6202 6211
imp 6212 89
imp 6213 89
all 6214
spec 942 1 1729
spec 941 5 6216
imp 1143 89
all 6218
imp 6219 89
imp 1075 89
all 6221
imp 2237 1152
= 25 542
imp 6224 89
all 6225
imp 6226 89
imp 6227 1152
all 6228
spec 6229 1 1729
spec 6223 17 6230
= 128 591
imp 6232 89
all 6233
imp 6234 89
imp 665 201
imp 1123 6236
= 695 17
imp 6238 89
all 6239
imp 6240 89
= 695 5
imp 6242 89
all 6243
imp 6244 89
imp 123 6245
imp 6241 6246
all 6247
spec 140 208 1729
spec 6248 17 6249
spec 6237 313 6250
mp 6210 1729 1729
intro 6252
intro 6253
mp 6212 1729 6254
intro 6255
dne 6256
= 0 17
imp 6258 89
= 2 127
imp 6260 89
all 6261
imp 6262 89
spec 4342 17 4343
spec 112 17 1729
mp 6263 6264 6265
subst 206 0 17 1729 4348
mp 818 1729 6267
intro 6268
mp 6259 6266 6269
mp 523 6257 6270
mp 453 1729 1729
intro 6272
intro 6273
mp 6208 6271 6274
intro 6275
dne 6276
mp 453 6251 6277
mp 6235 6278 1729
mp 3659 3661 6279
mp 393 6231 6280
imp 1190 1059
all 6282
imp 6283 89
imp 527 6284
imp 6285 89
imp 6286 89
imp 398 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
spec 6290 1 1729
= 17 127
imp 4709 6294
+ 752 127
= 6296 142
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 788 6301
imp 6302 89
imp 4714 6303
imp 6304 89
imp 6295 6305
imp 6306 89
imp 1190 298
imp 527 6308
all 6309
imp 6310 89
imp 398 6311
imp 6312 89
imp 6313 89
imp 446 6314
imp 6315 89
imp 6316 6289
imp 6307 6317
= 5 142
imp 4733 6319
+ 2366 17
= 6321 394
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 713 6326
imp 6327 89
imp 4738 6328
imp 6329 89
imp 6320 6330
imp 6331 89
imp 4792 298
imp 446 6333
all 6334
imp 6335 89
imp 1190 6336
imp 6337 89
imp 6338 89
imp 298 6339
imp 6340 89
imp 4792 6308
all 6342
imp 6343 89
imp 398 6344
imp 6345 89
imp 6346 89
imp 1190 6347
imp 6348 89
imp 6341 6349
imp 6332 6350
all 6351
imp 5359 1118
= 184 549
imp 6354 89
all 6355
imp 6356 89
+ 5275 17
= 6358 127
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6357 6363
imp 6364 89
imp 5364 6365
imp 6366 89
imp 6353 6367
imp 6368 89
imp 5010 298
imp 446 6370
all 6371
imp 6372 89
imp 4792 6373
imp 6374 89
imp 6375 89
imp 298 6376
imp 6377 89
imp 5010 953
all 6379
imp 6380 89
imp 446 6381
imp 6382 89
imp 6383 89
imp 4792 6384
imp 6385 89
imp 6378 6386
imp 6369 6387
all 6388
all 6389
spec 1148 127 1729
spec 6390 17 6391
spec 6352 5 6392
spec 6318 1 6393
mp 1135 6394 1729
mp 1075 6395 1729
mp 1143 6293 6396
intro 6397
mp 6292 1729 6398
intro 6399
gen 6400
mp 6222 6281 6401
intro 6402
dne 6403
mp 6220 1729 6404
intro 6405
gen 6406
mp 6215 6217 6407
intro 6408
dne 6409
mp 1152 1729 6410
intro 6411
subst 6190 0 5 4261 6194
mp 6180 6181 6413
intro 6414
mp 1152 1729 6415
intro 6416
mp 4242 6412 6417
intro 6418
dne 6419
intro 6420
gen 6421
gen 6422
intro 6423
gen 6424
mp 6168 6201 6425
mp 1156 6159 6426
intro 6427
imp 398 6308
all 6429
imp 6430 89
imp 398 6431
imp 6432 89
imp 6433 89
imp 527 6434
imp 6435 89
imp 6436 6289
imp 1190 944
all 6438
imp 6439 89
imp 298 6440
imp 6441 89
imp 6442 89
imp 398 6443
imp 6444 89
imp 446 6308
all 6446
imp 6447 89
imp 398 6448
imp 6449 89
imp 6450 89
imp 298 6451
imp 6452 89
imp 6445 6453
all 6454
spec 964 17 1729
spec 6455 127 6456
spec 6437 1 6457
+ 142 752
= 1002 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
+ 142 4743
+ 394 2366
= 6467 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6316 6436
imp 6475 6476
+ 394 4770
+ 127 5275
= 6478 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 398 6333
all 6487
imp 6488 89
imp 1190 6489
imp 6490 89
imp 6491 89
imp 527 6492
imp 6493 89
imp 6494 6341
imp 6486 6495
all 6496
+ 142 5305
+ 127 5191
= 6498 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 527 6370
all 6507
imp 6508 89
imp 4792 6509
imp 6510 89
imp 6511 89
imp 446 6512
imp 6513 89
imp 6514 6378
imp 6506 6515
all 6516
all 6517
spec 1080 127 1729
spec 6518 5 6519
spec 6497 17 6520
spec 6477 1 6521
imp 4709 906
+ 752 5
= 6524 142
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 798 6529
imp 6530 89
imp 4714 6531
imp 6532 89
imp 6523 6533
imp 6534 89
+ 17 4743
= 6536 6468
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6535 6543
imp 819 2617
= 927 394
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 409 6550
imp 6551 89
imp 255 6552
imp 6553 89
imp 6545 6554
imp 6555 89
+ 542 268
= 980 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6556 6564
all 6565
spec 1115 17 1729
spec 6566 127 6567
spec 6544 5 6568
mp 1135 6569 1729
mp 6466 6522 6570
mp 1075 6571 1729
mp 1067 6458 6572
intro 6573
intro 6574
gen 6575
gen 6576
gen 6577
gen 6578
mp 1149 6428 6579
intro 6580
imp 849 89
all 6582
= 856 394
imp 6584 89
imp 453 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 255 6590
imp 6591 89
imp 1082 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
spec 1090 17 1729
spec 6597 5 6598
+ 394 747
= 1024 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
spec 6605 1 1729
+ 5 70
+ 127 4362
= 6609 6610
spec 1107 0 1729
= 980 1
+ 163 17
= 6614 1
* 127 0
+ 142 6616
= 1 6617
= 6617 1
= 6617 143
refl 6610
law 6621
subst 6620 4362 0 4364 6622
subst 6619 3816 127 3822 6623
subst 6618 6610 127 6624 6622
= 5 127
imp 818 6626
= 184 127
imp 6628 89
all 6629
imp 6630 89
+ 268 17
= 6632 142
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6631 6637
imp 6638 89
imp 523 6639
imp 6640 89
imp 6627 6641
imp 6642 89
imp 1117 819
= 162 394
imp 6645 89
imp 798 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 389 6651
imp 6652 89
imp 6644 6653
imp 6654 89
imp 1117 2617
+ 747 5
= 6657 394
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 824 6662
imp 6663 89
imp 389 6664
imp 6665 89
imp 6656 6666
imp 6667 89
imp 6668 839
imp 6655 6669
imp 4709 819
+ 4907 1
= 6672 542
imp 6673 89
imp 4718 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 4714 6679
imp 6680 89
imp 6671 6681
imp 6682 89
= 1 394
imp 4709 6684
= 6524 542
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 798 6690
imp 6691 89
imp 4714 6692
imp 6693 89
imp 6685 6694
imp 6695 89
imp 6696 801
imp 6683 6697
all 6698
= 825 549
imp 6700 89
imp 824 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 523 6706
imp 6707 89
imp 820 6708
imp 6709 89
= 1 542
imp 818 6711
= 908 549
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 453 6717
imp 6718 89
imp 523 6719
imp 6720 89
imp 6712 6721
imp 6722 89
= 856 542
imp 6723 6724
imp 6710 6725
all 6726
all 6727
spec 1103 127 1729
spec 6728 17 6729
spec 6699 1 6730
spec 6670 5 6731
mp 849 6732 1729
mp 6643 6733 1729
subst 6615 127 6610 6625 6734
+ 3964 5
= 1 6614
= 6614 42
refl 927
law 6739
subst 6738 70 3964 4158 6740
subst 6737 927 6736 6741 6740
+ 5 3964
= 25 42
spec 15 5 1729
spec 6744 3964 6745
= 980 25
refl 6609
law 6748
subst 6747 70 3964 4158 6749
subst 6613 6743 6736 6746 6750
subst 6613 6736 927 6742 6751
subst 6613 927 6610 6735 6752
mp 6611 6612 6753
intro 6754
mp 1109 6608 6755
intro 6756
mp 6607 1729 6757
intro 6758
gen 6759
mp 6583 6599 6760
intro 6761
dne 6762
intro 6763
gen 6764
gen 6765
gen 6766
mp 1116 6581 6767
intro 6768
= 4688 394
imp 6770 89
imp 798 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 389 6776
imp 6777 89
imp 4687 6778
imp 6779 89
imp 6668 829
imp 6780 6781
imp 389 6782
imp 6696 804
imp 6683 6784
imp 4714 6785
all 6786
imp 6724 89
imp 453 6788
imp 6789 89
imp 6723 6790
imp 6710 6791
imp 523 6792
all 6793
all 6794
spec 1097 127 1729
spec 6795 17 6796
spec 6787 5 6797
spec 6783 1 6798
mp 523 6799 6270
mp 836 6800 1729
mp 919 6801 1729
mp 857 1729 1729
intro 6803
intro 6804
mp 859 6802 6805
intro 6806
dne 6807
mp 857 1729 6808
intro 6809
= 475 1
mp 907 1729 1729
intro 6812
intro 6813
mp 918 1729 6814
intro 6815
dne 6816
mp 818 6817 1729
spec 3 1 1729
= 475 13
= 378 1
spec 49 5 1729
= 378 3964
subst 6823 17 0 1729 4053
subst 6821 1233 0 6822 6824
refl 856
law 6826
subst 6820 69 0 6825 6827
subst 6811 2 1 6819 6828
subst 6811 1 127 6818 6829
mp 857 1729 6830
intro 6831
mp 1173 6810 6832
intro 6833
dne 6834
intro 6835
intro 6836
gen 6837
gen 6838
gen 6839
gen 6840
mp 1104 6769 6841
intro 6842
mp 833 1729 1729
intro 6844
intro 6845
mp 835 1729 6846
intro 6847
dne 6848
mp 523 6849 1729
= 475 142
imp 6851 89
imp 1123 6852
imp 6853 89
= 1124 394
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 1123 6859
imp 6860 89
imp 788 6856
imp 6862 89
+ 4570 1
= 6864 542
imp 6865 89
imp 4718 6866
imp 6867 89
= 127 1
imp 1118 89
imp 6869 6870
+ 789 5
= 6872 394
imp 6873 89
imp 541 6874
imp 6875 89
+ 4570 17
= 6877 542
imp 6878 89
imp 1517 6879
imp 6880 89
= 4719 542
imp 6882 89
imp 4718 6883
imp 6884 89
= 142 5
imp 6886 807
imp 6887 89
imp 6885 6888
imp 6881 6889
+ 4684 127
= 6891 549
imp 6892 89
imp 2536 6893
imp 6894 89
= 4744 549
imp 6896 89
imp 4742 6897
imp 6898 89
= 394 5
imp 6869 89
imp 6900 6901
imp 6902 89
imp 6899 6903
imp 6895 6904
all 6905
+ 4704 17
= 6907 720
imp 6908 89
imp 1849 6909
imp 6910 89
= 5369 720
imp 6912 89
imp 5368 6913
imp 6914 89
= 542 5
imp 6916 807
imp 6917 89
imp 6915 6918
imp 6911 6919
all 6920
all 6921
+ 5172 17
= 6923 1678
imp 6924 89
imp 2116 6925
imp 6926 89
= 5397 1678
imp 6928 89
imp 5396 6929
imp 6930 89
imp 6931 809
imp 6927 6932
all 6933
all 6934
all 6935
= 790 1685
imp 6937 89
imp 788 6938
imp 6939 89
= 800 1685
imp 6941 89
imp 798 6942
imp 6943 89
imp 6944 809
imp 6940 6945
all 6946
all 6947
all 6948
all 6949
spec 816 394 1729
spec 6950 142 6951
spec 6936 127 6952
spec 6922 5 6953
spec 6906 1 6954
spec 6890 17 6955
mp 6876 6956 1729
mp 6863 6957 1729
mp 1118 1729 1729
intro 6959
intro 6960
mp 6871 6958 6961
intro 6962
dne 6963
subst 6868 5 17 6964 1729
intro 6965
mp 788 1729 1729
mp 6855 6967 1729
intro 6968
mp 6863 6966 6969
mp 794 1729 6970
intro 6971
gen 6972
mp 6857 1729 6973
intro 6974
dne 6975
intro 6976
mp 6858 1729 1729
intro 6978
intro 6979
mp 6860 1729 6980
intro 6981
dne 6982
mp 6858 6977 6983
intro 6984
mp 1123 1729 1729
intro 6986
intro 6987
mp 6860 1729 6988
intro 6989
dne 6990
mp 1123 6985 6991
intro 6992
imp 1117 6319
imp 389 6861
imp 6995 89
imp 6994 6996
mp 6995 1729 1729
intro 6998
intro 6999
mp 6997 1729 7000
intro 7001
dne 7002
mp 389 7003 1729
mp 6861 6993 7004
intro 7005
mp 826 1729 1729
intro 7007
intro 7008
mp 828 1729 7009
intro 7010
dne 7011
mp 826 7006 7012
intro 7013
mp 824 1729 1729
intro 7015
intro 7016
mp 828 1729 7017
intro 7018
dne 7019
mp 824 7014 7020
intro 7021
mp 829 7022 1729
mp 6854 1729 7023
intro 7024
gen 7025
mp 831 6850 7026
intro 7027
dne 7028
intro 7029
intro 7030
intro 7031
gen 7032
gen 7033
gen 7034
gen 7035
mp 1098 6843 7036
intro 7037
= 856 142
imp 7039 89
imp 453 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 259 7048
spec 904 5 1729
spec 7049 1 7050
mp 259 7051 4352
imp 6583 89
imp 1117 206
imp 804 89
all 7055
imp 7056 89
imp 389 7057
imp 7058 89
imp 7054 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
spec 7062 5 1729
imp 829 6780
imp 804 6683
all 7067
imp 6790 6710
all 7069
all 7070
spec 864 127 1729
spec 7071 17 7072
spec 7068 5 7073
spec 7066 1 7074
mp 860 7075 1729
mp 836 7065 7076
intro 7077
mp 7064 1729 7078
intro 7079
gen 7080
mp 898 1729 7081
intro 7082
dne 7083
mp 7053 1729 7084
intro 7085
gen 7086
mp 901 7052 7087
intro 7088
dne 7089
mp 1089 1729 7090
intro 7091
imp 206 1223
* 5 0
+ 7094 1
= 7095 17
imp 7096 89
imp 409 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 259 7102
imp 7103 89
imp 7093 7104
imp 7105 89
spec 1087 0 1729
intro 4348
mp 7093 1729 7108
imp 259 4340
spec 204 0 1729
spec 7110 1 7111
mp 259 7112 1729
mp 4339 7113 4280
intro 7114
dne 7115
intro 7116
mp 7103 7109 7117
intro 7118
mp 7106 7107 7119
intro 7120
mp 1089 1729 7121
intro 7122
mp 207 7092 7123
intro 7124
dne 7125
gen 7126
gen 7127
mp 1091 7038 7128
intro 7129
+ 127 69
+ 0 70
= 7131 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
spec 990 1 1729
spec 989 5 7140
+ 142 69
= 7142 7132
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
+ 142 70
= 7131 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
+ 142 163
+ 394 268
= 7158 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
+ 394 163
+ 17 268
= 7167 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
= 7158 7168
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7175 7182
imp 7166 7183
+ 394 799
= 7185 1034
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
= 7185 1025
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 1032 7199
imp 7192 7200
all 7201
spec 1022 1 1729
spec 1021 5 7203
spec 7202 17 7204
spec 7184 0 7205
+ 127 70
= 7142 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
= 980 7159
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7175 7221
spec 1044 1 1729
spec 1043 17 7223
spec 7222 5 7224
+ 394 4743
+ 17 2366
= 7226 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 7175
imp 4481 7235
= 268 542
imp 7237 89
all 7238
imp 7239 89
+ 127 4770
+ 17 5275
= 7241 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 1032
imp 7240 7250
all 7251
spec 1054 1 1729
spec 1053 127 7253
spec 7252 17 7254
spec 7236 5 7255
mp 1064 1729 1729
intro 7257
intro 7258
mp 1066 1729 7259
intro 7260
dne 7261
mp 527 1729 1729
intro 7263
intro 7264
mp 1063 7262 7265
intro 7266
dne 7267
mp 527 7256 7268
mp 1001 7269 1729
mp 7214 7225 7270
mp 7157 7206 7271
spec 1057 1 1729
spec 1056 17 7273
mp 446 1729 1729
intro 7275
intro 7276
mp 1066 1729 7277
intro 7278
dne 7279
mp 446 7274 7280
mp 7149 7272 7281
mp 7139 7141 7282
mp 298 1729 7283
mp 527 1729 7268
imp 1190 446
imp 398 7286
all 7287
imp 7288 89
imp 4481 7289
imp 7290 89
imp 7291 89
imp 1252 7292
mp 7291 1729 1729
intro 7294
intro 7295
mp 7293 1729 7296
intro 7297
dne 7298
mp 7288 1729 1729
intro 7300
intro 7301
mp 7290 7299 7302
intro 7303
dne 7304
spec 7287 1 7305
+ 394 69
= 7307 7132
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
spec 989 127 7140
= 7307 7150
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
+ 542 163
= 7323 7159
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
= 7323 7168
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7175 7337
imp 7330 7338
+ 549 799
= 7340 1034
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
= 7340 1025
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 1032 7354
imp 7347 7355
all 7356
spec 1021 127 7203
spec 7357 17 7358
spec 7339 0 7359
+ 394 70
= 7142 7361
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
spec 7222 127 7224
= 70 542
imp 7370 89
all 7371
imp 7372 89
= 6478 7242
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 7175
imp 7373 7381
= 268 549
imp 7383 89
all 7384
imp 7385 89
+ 127 5305
+ 17 5191
= 7387 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 1032
imp 7386 7396
all 7397
spec 1053 142 7253
spec 7398 17 7399
spec 7382 127 7400
mp 398 7401 1729
+ 142 2366
= 7226 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
+ 542 4770
= 7411 7242
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
+ 17 4770
+ 542 5275
= 7419 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7418 7427
+ 17 5305
= 7429 6499
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7395 7436
all 7437
spec 1044 142 1729
spec 7438 127 7439
spec 7428 17 7440
mp 7410 7441 1729
mp 6475 7402 7442
mp 7368 7369 7443
mp 7322 7360 7444
mp 446 7274 1729
mp 7149 7445 7446
mp 7314 7315 7447
mp 527 7306 7448
mp 398 7449 1729
intro 7450
intro 7451
gen 7452
mp 1069 7285 7453
intro 7454
mp 1072 7284 7455
intro 7456
intro 7457
intro 7458
gen 7459
gen 7460
gen 7461
gen 7462
mp 1081 7130 7463
intro 7464
+ 0 747
= 1024 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
+ 17 6616
= 7474 981
imp 7475 89
all 7476
imp 7477 89
spec 7471 0 1729
+ 5 4362
= 7480 7132
spec 7476 1 1729
= 7474 1
+ 0 163
= 1 7484
= 7484 1
+ 0 3964
spec 3 3964 1729
= 7484 2
refl 7132
law 7490
subst 7489 70 3964 4158 7491
subst 7486 7487 3964 7488 7492
subst 7485 7132 3964 7493 7491
subst 4355 3964 7132 7494 4158
subst 806 70 7132 7495 4368
+ 5 0
add0 5
law 7498
= 7474 25
refl 7480
law 7501
subst 7500 4362 0 4364 7502
subst 7483 7497 5 7499 7503
subst 7483 5 7132 7496 7504
mp 7481 7482 7505
intro 7506
mp 7478 7479 7507
intro 7508
mp 7473 1729 7509
intro 7510
gen 7511
mp 776 1729 7512
intro 7513
dne 7514
intro 7515
gen 7516
gen 7517
mp 1058 7465 7518
intro 7519
+ 127 2366
= 6467 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
+ 142 5275
= 6478 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
+ 542 5305
+ 394 5191
= 7537 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
* 549 378
+ 394 7546
= 7547 7529
imp 7548 89
all 7549
imp 7550 89
spec 7543 69 1729
* 542 69
+ 142 7553
+ 127 4857
= 7554 7555
spec 7549 70 1729
= 7547 1
* 4662 5
+ 142 7559
* 4668 17
+ 394 7561
= 7562 1
+ 394 4662
= 7564 1
= 6467 1
+ 127 4677
* 4668 5
+ 142 7568
= 7569 1
* 1 4839
+ 7571 127
* 549 163
+ 142 7573
= 1 7574
= 7574 1
+ 127 7571
spec 3810 7571 3811
= 7574 143
= 7573 1
* 542 3964
* 549 4822
= 7582 1
* 1 4662
* 5 4668
= 7585 59
spec 5276 17 5277
refl 7584
law 7588
subst 7586 4662 4839 7587 7589
* 4830 17
* 5249 1
* 5 5275
= 7592 7593
spec 85 542 6020
spec 7594 17 7595
* 2366 17
* 4770 127
= 7598 3875
spec 5276 1 5277
refl 7597
law 7601
subst 7599 2366 4830 7600 7602
= 1 7598
spec 5309 1 5310
spec 4861 17 7605
subst 7604 7597 7581 7606 7602
subst 7583 7597 7591 7603 7607
subst 7583 7591 7584 7596 7608
subst 7583 7584 7571 7590 7609
= 7573 5275
refl 4857
law 7612
subst 7611 70 3964 4158 7613
subst 7580 7581 7571 7610 7614
refl 7555
law 7616
subst 7579 4857 7571 7615 7617
subst 7576 7577 7572 7578 7618
subst 7575 7555 7572 7619 7617
= 7569 143
= 7568 1
* 127 549
* 7623 5
= 7624 1
* 17 4830
* 127 5249
= 7627 1
* 3964 542
spec 6046 542 6047
* 70 542
* 163 549
= 7632 5259
refl 7631
law 7634
subst 7633 70 3964 4158 7635
= 1 7632
spec 4845 542 6055
subst 7637 7631 7626 7638 7635
subst 7628 7631 7629 7636 7639
subst 7628 7629 7571 7630 7640
* 127 4770
= 7642 268
refl 4841
law 7644
subst 7643 2366 4830 7600 7645
* 7623 1
* 127 5275
= 7647 7648
spec 5205 542 5206
spec 7649 1 7650
subst 7625 4841 7626 7646 7651
subst 7625 7626 7571 7641 7652
= 7568 64
refl 4677
law 7655
subst 7654 4662 4839 7587 7656
subst 7622 4840 7571 7653 7657
refl 7567
law 7659
subst 7621 4677 7571 7658 7660
subst 7570 7577 7572 7578 7661
subst 7570 7572 7555 7620 7662
+ 142 64
= 6467 7664
= 1 4668
refl 4662
law 7667
subst 7666 4662 394 1729 7668
refl 994
law 7670
subst 7665 394 4662 7669 7671
subst 7566 7567 7555 7663 7672
subst 7565 994 7555 7673 1729
+ 394 3964
= 7562 7675
refl 7560
law 7677
subst 7676 4662 394 1729 7678
subst 7563 993 7555 7674 7679
* 5 4839
+ 7681 142
= 1 7562
+ 142 7681
+ 1 394
= 2404 7685
spec 15 142 1729
spec 7686 7681 7687
= 7562 2404
= 7561 1
* 4839 5
* 7623 17
= 7692 1
* 17 4997
* 127 5020
= 7695 1
* 4043 542
= 6039 6060
spec 4846 17 4847
spec 7698 542 7699
* 69 542
* 378 549
= 7702 5259
refl 7701
law 7704
subst 7703 69 4043 4046 7705
= 1 7702
= 1164 5999
spec 5205 5 5206
spec 7708 542 7709
subst 7707 7701 7694 7710 7705
subst 7696 7701 7697 7706 7711
subst 7696 7697 7681 7700 7712
* 17 4743
* 127 5164
= 7715 268
refl 7714
law 7717
subst 7716 4743 4997 5278 7718
spec 7649 5 7650
subst 7693 7714 7694 7719 7720
subst 7693 7694 7681 7713 7721
= 7561 3964
refl 7559
law 7724
subst 7723 4662 4839 7587 7725
subst 7690 7691 7681 7722 7726
subst 7689 7559 7681 7727 7678
subst 7563 7684 7682 7688 7728
subst 7683 7560 7682 7729 7678
= 7547 2404
= 7546 1
* 542 4043
* 549 1210
= 7734 1
* 5 4662
* 17 4668
= 7737 70
refl 7736
law 7739
subst 7738 4662 4839 7587 7740
* 4997 17
spec 5292 17 5293
* 4743 17
* 5164 127
= 7745 3875
refl 7744
law 7747
subst 7746 4743 4997 5278 7748
= 1 7745
spec 5304 17 5311
subst 7750 7744 7733 7751 7748
subst 7735 7744 7742 7749 7752
subst 7735 7742 7736 7743 7753
subst 7735 7736 7681 7741 7754
= 7546 5275
refl 7553
law 7757
subst 7756 69 4043 4046 7758
subst 7732 7733 7681 7755 7759
refl 7554
law 7761
subst 7731 7553 7681 7760 7762
subst 7558 7684 7682 7688 7763
subst 7558 7682 7560 7730 7764
subst 7558 7560 7555 7680 7765
mp 7556 7557 7766
intro 7767
mp 7551 7552 7768
intro 7769
mp 7545 1729 7770
intro 7771
gen 7772
mp 997 1729 7773
intro 7774
dne 7775
mp 7536 1729 7776
intro 7777
gen 7778
mp 1000 1729 7779
intro 7780
dne 7781
mp 7528 1729 7782
intro 7783
gen 7784
mp 1048 1729 7785
intro 7786
dne 7787
intro 7788
intro 7789
gen 7790
gen 7791
gen 7792
gen 7793
mp 1055 7520 7794
intro 7795
spec 6473 1 1729
= 1025 1024
spec 6461 5 1729
+ 142 4907
= 1 7800
refl 1024
law 7802
subst 7801 1024 1025 1729 7803
mp 7798 7799 7804
intro 7805
mp 6463 7797 7806
intro 7807
mp 6475 1729 7808
intro 7809
gen 7810
mp 1028 1729 7811
intro 7812
dne 7813
mp 6466 1729 7814
intro 7815
gen 7816
mp 1031 1729 7817
intro 7818
dne 7819
intro 7820
gen 7821
gen 7822
gen 7823
mp 1045 7796 7824
intro 7825
= 7226 7521
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
= 7411 7529
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
+ 549 5305
= 7841 7538
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
+ 720 5217
* 1678 1
+ 542 7850
= 7849 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
* 720 148
+ 549 7859
= 7860 7538
imp 7861 89
all 7862
imp 7863 89
spec 7856 150 1729
* 549 150
+ 542 7866
* 549 25
+ 142 7868
= 7867 7869
spec 7862 25 1729
= 7860 1
+ 542 4668
+ 7873 4770
* 720 142
+ 549 7875
+ 7876 5257
= 7877 1
+ 394 5164
+ 7879 4770
+ 542 5172
+ 7881 5257
= 7882 1
+ 6478 5164
+ 542 5257
+ 7885 5172
= 7886 1
+ 7529 5164
+ 394 5305
+ 7889 5172
= 7890 1
+ 5020 142
+ 5259 7892
* 720 150
+ 394 7894
= 1 7895
= 7895 1
+ 5259 5020
+ 142 7898
* 5 720
+ 7900 5183
+ 394 7901
= 7902 1
+ 142 5020
+ 5259 7904
+ 394 5183
+ 7900 7906
+ 7900 1
= 7907 7908
spec 7686 5020 7687
refl 7905
law 7911
subst 7909 7904 7892 7910 7912
+ 394 7908
+ 7900 2404
= 7914 7915
+ 542 8
+ 5 3250
= 7917 7918
all 7919
spec 34 142 1729
spec 7920 5259 7921
spec 7916 5020 7922
subst 7903 7905 7893 7913 7923
= 7895 2404
= 7894 1
* 549 42
+ 5 127
* 720 7928
= 7929 1
+ 5275 5164
+ 5305 5172
= 7932 1
+ 5259 5164
+ 7900 5172
= 7935 7908
refl 7934
law 7937
subst 7936 5164 5020 5210 7938
+ 1 5172
= 7932 7940
spec 5193 1 5194
refl 7931
law 7943
subst 7941 5275 5259 7942 7944
subst 7933 7934 7898 7939 7945
* 720 8
+ 5305 5191
= 7947 7948
* 1678 8
+ 5217 7850
= 7950 7951
all 7952
spec 74 549 1729
spec 7953 1 7954
spec 7949 17 7955
subst 7930 7931 7898 7946 7956
= 7894 5191
+ 1 127
= 128 7959
spec 15 17 1729
spec 7960 1 7961
refl 7868
law 7963
subst 7958 25 42 7962 7964
subst 7926 7927 7898 7957 7965
refl 7869
law 7967
subst 7925 7868 7898 7966 7968
subst 7897 7899 7893 7924 7969
subst 7896 7869 7893 7970 7968
+ 5259 142
+ 7972 5020
+ 7900 394
+ 7974 5183
= 7975 1
+ 7974 1
= 7977 7915
+ 5083 5
+ 7979 1
+ 5083 8
= 7980 7981
all 7982
spec 23 5259 1729
spec 7983 142 7984
spec 7978 5020 7985
subst 7976 7905 7893 7913 7986
+ 7972 5164
+ 7974 5172
= 7989 7977
refl 7988
law 7991
subst 7990 5164 5020 5210 7992
= 7890 7940
= 7889 1
+ 142 5259
spec 7686 5259 7687
= 7889 2404
refl 7529
law 7999
subst 7998 5275 5259 7942 8000
subst 7995 7996 7972 7997 8001
refl 7888
law 8003
subst 7994 7529 7972 8002 8004
subst 7891 7988 7973 7993 8005
subst 7891 7973 7893 7987 8006
subst 7891 7893 7869 7971 8007
= 7886 7940
refl 7884
law 8010
subst 8009 6478 7529 1729 8011
subst 7887 7888 7869 8008 8012
+ 5020 394
+ 5249 8014
= 1 7886
+ 5249 394
+ 8017 5020
+ 5053 542
+ 8019 5183
= 8020 1
+ 394 5020
+ 5249 8022
+ 542 5183
+ 5053 8024
+ 5053 1
= 8025 8026
+ 1 542
= 3250 8028
spec 15 394 1729
spec 8029 5020 8030
refl 8023
law 8032
subst 8027 8022 8014 8031 8033
+ 8019 1
+ 5053 3250
= 8035 8036
* 127 1678
+ 8038 5
+ 8039 1
+ 8038 8
= 8040 8041
all 8042
spec 23 5249 1729
spec 8043 394 8044
spec 8037 5020 8045
subst 8021 8023 8015 8034 8046
+ 8017 5164
+ 8019 5172
= 8049 8035
refl 8048
law 8051
subst 8050 5164 5020 5210 8052
= 7885 1
+ 394 5249
spec 8029 5249 8030
= 7885 3250
refl 6478
law 8058
subst 8057 4770 5249 5261 8059
subst 8054 8055 8017 8056 8060
subst 8009 6478 8017 8061 8011
subst 7887 8048 8018 8053 8062
subst 7887 8018 8015 8047 8063
subst 8016 7884 8015 8064 8011
+ 8014 5249
+ 5183 542
+ 8067 5053
= 8068 1
+ 5020 8017
+ 5183 8026
+ 5183 1
+ 5053 8072
= 8071 8073
* 142 1678
+ 8075 8
+ 8075 1
+ 5 8077
= 8076 8078
all 8079
spec 34 5020 1729
spec 8080 5249 8081
spec 8074 394 8082
+ 5020 8055
+ 542 5053
+ 5183 8085
= 8086 8072
refl 8084
law 8088
subst 8087 8055 8017 8056 8089
+ 8067 1
+ 5183 3250
= 8091 8092
+ 8075 5
+ 8094 1
= 8095 8076
all 8096
spec 23 5020 1729
spec 8097 394 8098
spec 8093 5249 8099
subst 8069 8084 8070 8090 8100
subst 8069 8070 8015 8083 8101
+ 8014 4770
+ 8067 5257
= 8104 8091
refl 8103
law 8106
subst 8105 4770 5249 5261 8107
+ 1 5257
= 7882 8109
= 7881 1
= 7881 3250
refl 7879
law 8113
subst 8112 5164 5020 5210 8114
subst 8111 8022 8014 8031 8115
refl 7880
law 8117
subst 8110 7879 8014 8116 8118
subst 7883 8103 8066 8108 8119
subst 7883 8066 8015 8102 8120
subst 7883 8015 7884 8065 8121
subst 7883 7884 7869 8013 8122
= 7877 8109
refl 7874
law 8125
subst 8124 7873 7879 1729 8126
subst 7878 7880 7869 8123 8127
+ 7623 542
+ 5249 8129
= 1 7877
+ 8129 5249
* 142 720
+ 8133 549
+ 8134 5053
= 8135 1
+ 5249 542
+ 7623 8137
+ 8133 8026
+ 8133 1
+ 5053 8140
= 8139 8141
* 394 1678
+ 8143 8
+ 8143 1
+ 5 8145
= 8144 8146
all 8147
spec 34 7623 1729
spec 8148 5249 8149
spec 8142 542 8150
+ 542 5249
+ 7623 8152
+ 549 5053
+ 8133 8154
= 8155 8140
+ 1 549
= 3255 8157
spec 15 542 1729
spec 8158 5249 8159
refl 8153
law 8161
subst 8156 8152 8137 8160 8162
+ 8134 1
+ 8133 3255
= 8164 8165
+ 8143 5
+ 8167 1
= 8168 8144
all 8169
spec 23 7623 1729
spec 8170 542 8171
spec 8166 5249 8172
subst 8136 8153 8138 8163 8173
subst 8136 8138 8130 8151 8174
+ 8129 4770
+ 8134 5257
= 8177 8164
refl 8176
law 8179
subst 8178 4770 5249 5261 8180
= 7876 1
+ 542 7623
spec 8158 7623 8159
= 7876 3255
spec 5193 127 5194
refl 7873
law 8187
subst 8185 4668 7623 8186 8188
subst 8182 8183 8129 8184 8189
subst 8124 7873 8129 8190 8126
subst 7878 8176 8132 8181 8191
subst 7878 8132 8130 8175 8192
subst 8131 7874 8130 8193 8126
+ 5249 7623
+ 542 8195
+ 5053 8133
+ 549 8197
= 8198 1
+ 5249 8183
+ 549 8133
+ 5053 8201
= 8202 8026
refl 8200
law 8204
subst 8203 8183 8129 8184 8205
+ 549 8026
+ 5053 3255
= 8207 8208
+ 720 8
+ 5 3286
= 8210 8211
all 8212
spec 34 542 1729
spec 8213 5249 8214
spec 8209 7623 8215
subst 8199 8200 8130 8206 8216
= 7860 3255
= 7859 1
* 549 7928
+ 17 142
* 720 8221
= 8222 1
+ 4770 4668
+ 5257 7875
= 8225 1
+ 5249 4668
+ 5053 7875
= 8228 8026
refl 8227
law 8230
subst 8229 4668 7623 8186 8231
+ 1 7875
= 8225 8233
refl 8224
law 8235
subst 8234 4770 5249 5261 8236
subst 8226 8227 8195 8232 8237
* 720 25
+ 5257 5191
= 8239 8240
spec 7953 5 7954
spec 8241 127 8242
subst 8223 8224 8195 8238 8243
= 7859 5191
spec 3810 5 3811
refl 7866
law 8247
subst 8245 150 7928 8246 8248
subst 8219 8220 8195 8244 8249
refl 7867
law 8251
subst 8218 7866 8195 8250 8252
subst 7872 8196 8130 8217 8253
subst 7872 8130 7874 8194 8254
subst 7872 7874 7869 8128 8255
mp 7870 7871 8256
intro 8257
mp 7864 7865 8258
intro 8259
mp 7858 1729 8260
intro 8261
gen 8262
mp 7532 1729 8263
intro 8264
dne 8265
mp 7848 1729 8266
intro 8267
gen 8268
mp 7535 1729 8269
intro 8270
dne 8271
mp 7840 1729 8272
intro 8273
gen 8274
mp 997 1729 8275
intro 8276
dne 8277
mp 7833 1729 8278
intro 8279
gen 8280
mp 1000 1729 8281
intro 8282
dne 8283
intro 8284
intro 8285
gen 8286
gen 8287
gen 8288
gen 8289
mp 1023 7826 8290
intro 8291
+ 127 161
= 747 8293
imp 8294 89
all 8295
imp 8296 89
= 747 161
imp 8298 89
all 8299
imp 8300 89
+ 142 5
= 752 8302
imp 8303 89
all 8304
imp 8305 89
= 752 142
imp 8307 89
all 8308
imp 8309 89
imp 8306 8310
imp 756 8311
= 2366 18
imp 8313 89
all 8314
imp 8315 89
imp 8316 2370
imp 2374 8317
all 8318
spec 978 127 1729
spec 8319 17 8320
spec 8312 163 8321
= 163 163
spec 8299 5 1729
refl 163
law 8325
mp 8323 8324 8326
intro 8327
mp 8301 8322 8328
= 268 980
spec 8295 1 1729
= 799 1
= 1 8293
refl 980
law 8334
subst 8333 980 981 1729 8335
+ 0 799
= 1 8337
= 8337 1
+ 0 3875
spec 3 3875 1729
= 8337 2
refl 981
law 8343
subst 8342 268 3875 6025 8344
subst 8339 8340 3875 8341 8345
subst 8338 981 3875 8346 8344
subst 8332 3875 981 8347 6025
subst 8332 981 980 8336 8348
mp 8330 8331 8349
intro 8350
mp 8297 8329 8351
mp 1049 1729 8352
intro 8353
gen 8354
mp 984 1729 8355
intro 8356
dne 8357
mp 272 1729 8358
intro 8359
gen 8360
mp 987 1729 8361
intro 8362
dne 8363
intro 8364
gen 8365
gen 8366
mp 991 8292 8367
intro 8368
+ 5 17
= 268 8370
imp 8371 89
all 8372
imp 8373 89
= 747 18
imp 8375 89
all 8376
imp 8377 89
imp 8378 760
imp 751 8379
= 752 18
imp 8381 89
all 8382
imp 8383 89
imp 8384 756
imp 2363 8385
all 8386
spec 973 17 1729
spec 8387 1 8388
spec 8380 5 8389
mp 764 8390 1729
spec 6744 1 6745
subst 760 8 13 8392 1729
mp 8374 8391 8393
intro 8394
intro 8395
gen 8396
gen 8397
gen 8398
mp 979 8369 8399
intro 8400
+ 127 17
= 747 8402
imp 8403 89
all 8404
+ 142 127
+ 8406 1
= 8407 142
imp 8408 89
all 8409
imp 8410 89
refl 17
law 8412
subst 906 17 0 1729 8413
spec 102 142 1729
subst 2374 0 17 8414 8415
intro 8416
spec 885 17 1729
+ 127 142
+ 8419 1
+ 0 142
= 8420 8421
imp 8422 89
all 8423
imp 8424 89
+ 8302 1
+ 0 5
= 8426 8427
imp 8428 89
all 8429
imp 8430 89
= 143 0
imp 8432 89
all 8433
imp 8434 89
imp 8431 8435
+ 505 1
= 8437 18
imp 8438 89
all 8439
imp 8440 89
imp 8441 2430
all 8442
spec 181 17 1729
spec 8443 0 8444
spec 8436 127 8445
= 8407 8421
imp 8447 89
all 8448
imp 8449 89
= 8420 8406
imp 8451 89
all 8452
imp 8453 89
+ 142 394
+ 8455 1
+ 394 142
= 8456 8457
imp 8458 89
all 8459
imp 8460 89
+ 8457 1
= 8462 5
imp 8463 89
all 8464
imp 8465 89
= 8456 5
imp 8467 89
all 8468
imp 8469 89
imp 8466 8470
imp 8461 8471
+ 0 127
+ 394 542
+ 8474 1
= 8475 17
imp 8476 89
all 8477
imp 8478 89
= 8475 5
imp 8480 89
all 8481
imp 8482 89
imp 123 8483
imp 8479 8484
all 8485
+ 17 127
spec 140 8487 1729
spec 8486 8402 8488
spec 8472 8473 8489
= 8487 8402
= 8419 1
imp 8492 8470
spec 125 8487 1729
spec 8493 8402 8494
= 1 8406
spec 3810 17 3811
refl 8402
law 8498
subst 8496 8402 8487 8497 8499
mp 8491 8495 8500
mp 8454 8490 8501
= 143 8421
imp 8503 89
all 8504
imp 8505 89
= 8462 394
imp 8507 89
all 8508
imp 8509 89
imp 2434 8466
imp 8510 8511
+ 542 394
+ 8513 1
= 8514 17
imp 8515 89
all 8516
imp 8517 89
= 8514 5
imp 8519 89
all 8520
imp 8521 89
imp 123 8522
imp 8518 8523
all 8524
spec 140 8402 1729
spec 8525 127 8526
spec 8512 8473 8527
mp 8411 8528 1729
= 127 8473
imp 2462 2434
spec 125 127 1729
spec 8531 8473 8532
= 1 8421
spec 3 127 1729
refl 8473
law 8536
subst 8534 8473 127 8535 8537
mp 8530 8533 8538
mp 8506 8529 8539
mp 8450 8502 8540
mp 8425 8446 8541
mp 3453 8418 8542
mp 818 8417 8543
intro 8544
= 4719 142
imp 8546 89
all 8547
imp 8548 89
= 8407 992
imp 8550 89
all 8551
imp 8552 89
= 8462 4662
imp 8554 89
all 8555
imp 8556 89
+ 4662 1
= 8558 5
imp 8559 89
all 8560
imp 8561 89
imp 8562 8466
imp 8557 8563
spec 8525 747 8526
spec 8564 127 8565
= 8402 747
= 8406 1
imp 8568 8466
spec 125 8402 1729
spec 8569 747 8570
= 1 992
refl 747
law 8573
subst 8572 747 8402 1729 8574
mp 8567 8571 8575
mp 8553 8566 8576
= 6672 142
imp 8578 89
all 8579
imp 8580 89
= 4719 4907
imp 8582 89
all 8583
imp 8584 89
= 8558 4912
imp 8586 89
all 8587
imp 8588 89
+ 4912 1
= 8590 5
imp 8591 89
all 8592
imp 8593 89
imp 8594 8562
imp 8589 8595
+ 4668 1
= 8597 17
imp 8598 89
all 8599
imp 8600 89
= 8597 5
imp 8602 89
all 8603
imp 8604 89
imp 123 8605
imp 8601 8606
all 8607
spec 140 747 1729
spec 8608 799 8609
spec 8596 127 8610
= 2404 394
imp 8612 89
all 8613
imp 8614 89
= 3250 542
imp 8616 89
all 8617
imp 8618 89
= 8558 4743
imp 8620 89
all 8621
imp 8622 89
imp 123 8623
imp 8619 8624
= 3255 549
imp 8626 89
all 8627
imp 8628 89
+ 5164 1
= 8630 4770
imp 8631 89
all 8632
imp 8633 89
imp 123 8634
imp 8629 8635
all 8636
= 3286 127
imp 8638 89
all 8639
imp 8640 89
+ 5257 1
= 8642 163
imp 8643 89
all 8644
imp 8645 89
imp 123 8646
imp 8641 8647
all 8648
all 8649
spec 172 142 1729
spec 8650 142 8651
spec 8637 1 8652
spec 8625 5 8653
spec 107 142 1729
mp 8615 8654 8655
imp 302 294
spec 221 5 1729
spec 8657 1 8658
mp 215 8659 1729
mp 219 8656 8660
mp 8585 8611 8661
= 4907 1
imp 8663 8594
spec 125 799 1729
spec 8664 127 8665
mp 5145 8666 1729
mp 8581 8662 8667
mp 8549 8577 8668
mp 8411 8545 8669
mp 6096 1729 8670
intro 8671
= 2366 142
imp 8673 89
all 8674
imp 8675 89
spec 8674 1 1729
= 6459 8406
+ 1 4743
= 8679 3809
= 4743 142
imp 8680 8681
+ 1 5164
= 8683 13
= 5164 5
imp 8684 8685
all 8686
spec 46 752 1729
spec 8687 127 8688
spec 8682 142 8689
= 7226 1
+ 4907 752
+ 4912 4743
= 8693 1
* 394 25
* 542 150
= 8696 1
= 8696 2366
refl 8695
law 8699
subst 8698 25 5 1729 8700
subst 8697 992 8406 1729 8701
= 1 8696
* 542 128
+ 4912 2366
= 8704 8705
* 549 8
+ 4770 5275
= 8707 8708
all 8709
spec 74 394 1729
spec 8710 17 8711
spec 8706 1 8712
subst 8703 8695 8692 8713 8700
subst 8694 8695 8406 8702 8714
= 7226 8679
= 1 4912
refl 4907
law 8718
subst 8717 4907 142 1729 8719
refl 6459
law 8721
subst 8716 142 4907 8720 8722
subst 8691 8692 8406 8715 8723
mp 8678 8690 8724
mp 6093 8677 8725
intro 8726
mp 8676 1729 8727
intro 8728
gen 8729
mp 122 1729 8730
intro 8731
dne 8732
mp 6096 1729 8733
intro 8734
mp 215 8672 8735
intro 8736
dne 8737
mp 6096 1729 8738
intro 8739
gen 8740
mp 8405 1729 8741
intro 8742
dne 8743
mp 751 1729 8744
intro 8745
gen 8746
mp 271 1729 8747
intro 8748
dne 8749
intro 8750
intro 8751
gen 8752
gen 8753
gen 8754
mp 974 8401 8755
intro 8756
mp 949 1729 1729
intro 8758
intro 8759
mp 951 1729 8760
intro 8761
dne 8762
mp 298 1729 1729
intro 8764
intro 8765
mp 948 8763 8766
intro 8767
dne 8768
mp 298 1729 8769
mp 951 1729 7277
intro 8771
dne 8772
mp 446 1729 8773
mp 1259 1729 1729
intro 8775
intro 8776
mp 1261 4646 8777
intro 8778
dne 8779
spec 1258 1 8780
mp 527 8781 1729
mp 446 8782 1729
intro 8783
intro 8784
gen 8785
mp 955 8774 8786
intro 8787
mp 958 8770 8788
intro 8789
intro 8790
gen 8791
gen 8792
gen 8793
mp 965 8757 8794
intro 8795
imp 919 89
all 8797
imp 8798 89
imp 6668 89
all 8800
imp 8801 89
spec 8800 1 1729
imp 829 6668
imp 804 6696
all 8805
imp 6790 6723
all 8807
all 8808
spec 923 127 1729
spec 8809 17 8810
spec 8806 5 8811
spec 8804 1 8812
mp 860 8813 1729
mp 919 8803 8814
intro 8815
mp 8802 1729 8816
intro 8817
gen 8818
mp 898 1729 8819
intro 8820
dne 8821
mp 8799 1729 8822
intro 8823
gen 8824
mp 901 7052 8825
intro 8826
dne 8827
mp 941 1729 8828
intro 8829
= 5 5
imp 206 8831
+ 59 17
= 8833 17
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 201 8838
imp 8839 89
imp 259 8840
imp 8841 89
imp 8832 8842
imp 8843 89
spec 939 5 1729
intro 2866
mp 8832 1729 8846
mp 8841 8847 7117
intro 8848
mp 8844 8845 8849
intro 8850
mp 941 1729 8851
intro 8852
mp 207 8830 8853
intro 8854
dne 8855
gen 8856
gen 8857
mp 943 8796 8858
intro 8859
spec 7110 17 7111
= 246 183
imp 8862 89
all 8863
imp 8864 89
imp 201 259
imp 8865 8866
spec 2298 208 2299
spec 8867 17 8868
imp 112 250
spec 190 0 1729
spec 8870 1 8871
mp 112 8872 4345
mp 250 8869 8873
mp 859 1729 6274
intro 8875
dne 8876
mp 453 8874 8877
mp 523 8861 8878
mp 6258 8879 8414
intro 8880
dne 8881
intro 8882
mp 907 1729 8883
mp 453 1729 8877
spec 910 5 1729
mp 859 1729 6805
intro 8887
dne 8888
mp 857 8886 8889
intro 8890
mp 912 8885 8891
intro 8892
intro 8893
mp 916 8884 8894
intro 8895
intro 8896
gen 8897
gen 8898
gen 8899
gen 8900
mp 924 8860 8901
intro 8902
spec 367 1 1729
mp 259 8904 1729
imp 845 89
all 8906
imp 8907 89
imp 6590 89
all 8909
imp 8910 89
subst 925 5 208 1729 2866
= 7 183
imp 8913 89
all 8914
imp 8915 89
* 183 1
+ 8917 5
= 8918 142
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8916 8923
imp 8924 89
imp 8925 89
all 8926
spec 330 1 1729
spec 329 17 8928
* 313 5
+ 8930 1
= 8931 394
imp 8932 89
imp 3659 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
= 7 593
imp 8942 89
all 8943
imp 8944 89
+ 598 1
= 8946 542
imp 8947 89
imp 8945 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
spec 8954 1 1729
imp 616 8920
imp 8958 89
spec 8936 5 1729
mp 616 1729 1729
mp 8919 8961 1729
intro 8962
mp 8959 8960 8963
intro 8964
mp 8938 8957 8965
intro 8966
mp 8956 1729 8967
intro 8968
gen 8969
mp 8921 1729 8970
intro 8971
dne 8972
intro 8973
mp 8922 1729 1729
intro 8975
intro 8976
mp 8924 1729 8977
intro 8978
dne 8979
mp 8922 8974 8980
intro 8981
mp 8916 1729 1729
intro 8983
intro 8984
mp 8924 1729 8985
intro 8986
dne 8987
mp 8916 8982 8988
intro 8989
mp 8925 8990 1729
mp 8941 1729 8991
intro 8992
gen 8993
mp 8927 8929 8994
intro 8995
dne 8996
subst 8911 208 5 8912 8997
mp 8908 1729 8998
intro 8999
gen 9000
mp 211 8905 9001
intro 9002
dne 9003
intro 9004
gen 9005
gen 9006
mp 905 8903 9007
intro 9008
mp 102 1729 5884
spec 92 1 1729
mp 92 1729 9011
intro 1729
intro 9013
gen 9014
mp 889 9012 9015
intro 9016
mp 892 9010 9017
intro 9018
gen 9019
mp 896 9009 9020
intro 9021
spec 229 1 1729
spec 228 0 9023
mp 884 9024 1729
mp 112 9025 4345
intro 9026
gen 9027
mp 886 9022 9028
intro 9029
= 161 1
= 161 747
= 800 127
imp 9033 89
imp 798 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 389 9039
imp 9040 89
imp 7054 9041
imp 9042 89
= 162 127
imp 9044 89
imp 798 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 389 9050
imp 9051 89
imp 6644 9052
imp 9053 89
imp 4709 818
+ 4490 1
= 9056 142
imp 9057 89
imp 4718 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 4714 9063
imp 9064 89
imp 9055 9065
imp 9066 89
imp 4718 8547
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 4714 9072
imp 9073 89
imp 4710 9074
imp 9075 89
imp 9076 806
imp 9067 9077
imp 4733 819
= 8558 394
imp 9080 89
imp 4742 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 4738 9086
imp 9087 89
imp 9079 9088
imp 9089 89
= 4744 394
imp 9091 89
imp 4742 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 4738 9097
imp 9098 89
imp 4734 9099
imp 9100 89
imp 9101 119
imp 9090 9102
all 9103
= 825 542
imp 9105 89
imp 824 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 523 9111
imp 9112 89
imp 820 9113
imp 9114 89
= 838 542
imp 9116 89
imp 824 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 523 9122
imp 9123 89
imp 837 9124
imp 9125 89
imp 9126 119
imp 9115 9127
all 9128
all 9129
spec 854 17 1729
spec 9130 127 9131
spec 9104 5 9132
spec 9078 1 9133
mp 9054 9134 1729
+ 268 0
= 9136 17
imp 9137 89
imp 389 9138
imp 9139 89
imp 4718 8579
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 4714 9145
imp 9146 89
imp 6671 9147
imp 9148 89
imp 9036 9149
imp 9069 9090
all 9151
imp 6587 9115
all 9153
all 9154
spec 864 17 1729
spec 9155 127 9156
spec 9152 1 9157
spec 9150 0 9158
= 0 127
imp 9160 89
spec 4342 127 4343
spec 112 127 1729
mp 2271 9162 9163
subst 206 0 127 1729 4348
mp 1117 1729 9165
intro 9166
mp 9161 9164 9167
mp 389 1729 9168
+ 799 0
= 9170 1
subst 5832 268 3875 6025 5834
+ 3875 0
add0 3875
law 9174
= 9170 4596
refl 9136
law 9177
subst 9176 268 3875 6025 9178
subst 9171 9173 3875 9175 9179
subst 9171 3875 268 9172 9180
subst 9171 268 17 1729 9181
mp 9137 9169 9182
intro 9183
mp 9140 9159 9184
mp 9043 9135 9185
subst 9032 5 1 9186 8326
subst 9031 268 17 1729 9187
mp 5907 1729 9188
intro 9189
* 0 17
= 9191 1
= 1233 1
= 1233 64
subst 2617 127 0 1729 2619
subst 9194 0 127 9195 4301
subst 9193 268 17 1729 9196
subst 4299 48 0 4298 4301
subst 9192 0 48 9198 6822
subst 9192 48 17 9197 9199
= 161 3964
subst 9201 127 0 1729 8326
subst 9031 1233 17 9200 9202
mp 5907 1729 9203
intro 9204
mp 5821 9190 9205
intro 9206
dne 9207
mp 5907 1729 9208
intro 9209
gen 9210
mp 271 1729 9211
intro 9212
dne 9213
intro 9214
intro 9215
gen 9216
gen 9217
gen 9218
mp 881 9030 9219
intro 9220
mp 820 1729 8883
spec 830 1 1729
mp 860 9223 1729
intro 9224
intro 9225
mp 833 9222 9226
intro 9227
intro 9228
gen 9229
gen 9230
gen 9231
gen 9232
mp 865 9221 9233
intro 9234
mp 523 6849 6270
mp 6652 1729 1729
intro 9237
intro 9238
mp 6654 1729 9239
intro 9240
dne 9241
mp 389 9242 9168
= 127 17
imp 9244 202
= 9056 542
imp 9246 89
imp 4718 9247
imp 9248 89
= 142 127
imp 9250 807
imp 9251 89
imp 9249 9252
imp 6881 9253
spec 6906 17 6954
spec 9254 1 9255
mp 6876 9256 1729
mp 6648 9257 1729
mp 9244 1729 1729
intro 9259
intro 9260
mp 9245 9258 9261
intro 9262
dne 9263
intro 9264
mp 6645 1729 1729
intro 9266
intro 9267
mp 6647 1729 9268
intro 9269
dne 9270
mp 6645 9265 9271
intro 9272
mp 798 1729 1729
intro 9274
intro 9275
mp 6647 1729 9276
intro 9277
dne 9278
mp 798 9273 9279
intro 9280
mp 6648 9281 1729
mp 9244 1729 9282
intro 9283
gen 9284
mp 6650 9243 9285
intro 9286
dne 9287
intro 9288
mp 826 9289 7012
intro 9290
mp 824 9291 7020
intro 9292
mp 829 9293 1729
mp 37 1729 9294
intro 9295
gen 9296
mp 831 9236 9297
intro 9298
dne 9299
mp 119 1729 9300
intro 9301
mp 837 1729 1729
intro 9303
intro 9304
mp 848 1729 9305
intro 9306
dne 9307
mp 818 9308 1729
subst 1391 1 0 9309 2798
mp 820 1729 1729
intro 9311
intro 9312
mp 835 1729 9313
intro 9314
dne 9315
mp 818 9316 1729
subst 806 0 1 9310 9317
mp 119 1729 9318
intro 9319
mp 1173 9302 9320
intro 9321
dne 9322
intro 9323
intro 9324
gen 9325
gen 9326
gen 9327
gen 9328
mp 855 9235 9329
intro 9330
spec 367 142 1729
= 246 591
imp 9333 89
all 9334
imp 9335 89
imp 2424 259
imp 9336 9337
spec 2298 183 2299
spec 9338 142 9339
spec 8870 17 8871
mp 6263 9341 6265
mp 3335 9340 9342
intro 6967
intro 9344
mp 793 1729 9345
intro 9346
dne 9347
mp 788 9343 9348
mp 4714 9332 9349
= 142 17
imp 805 89
imp 9351 9352
imp 9353 89
= 592 6
imp 9355 89
all 9356
imp 9357 89
* 208 142
+ 9359 127
= 9360 542
imp 9361 89
imp 9358 9362
imp 9363 89
* 208 17
+ 9365 5
= 9366 542
imp 9367 89
imp 188 9368
imp 9369 89
= 128 394
imp 9371 89
all 9372
imp 9373 89
= 2404 127
imp 9375 89
all 9376
imp 9377 89
= 3250 5
imp 9379 89
all 9380
imp 9381 89
= 394 1
imp 1890 9383
imp 9382 9384
spec 229 142 1729
spec 9385 17 9386
= 695 183
imp 9388 89
all 9389
imp 9390 89
* 6 127
+ 9392 17
= 9393 549
+ 58 142
= 9395 549
imp 9396 393
imp 9394 9397
imp 9391 9398
* 183 5
+ 9400 127
= 9401 720
+ 8917 394
= 9403 720
imp 9404 219
imp 9402 9405
imp 2449 9406
all 9407
= 2450 591
imp 9409 89
all 9410
imp 9411 89
+ 8930 142
= 9413 1678
= 617 1678
imp 9415 219
imp 9414 9416
imp 9412 9417
all 9418
all 9419
= 599 1685
= 602 1685
imp 9422 219
imp 9421 9423
imp 597 9424
all 9425
all 9426
all 9427
= 599 1774
= 602 1774
imp 9430 219
imp 9429 9431
imp 597 9432
all 9433
all 9434
all 9435
all 9436
spec 611 542 1729
spec 9437 1 9438
spec 9428 5 9439
spec 9420 127 9440
spec 9408 17 9441
spec 9399 142 9442
mp 188 9443 1729
mp 9367 9444 1729
mp 9361 9445 1729
mp 9378 9387 9446
= 2450 183
imp 9448 89
all 9449
imp 9450 89
* 6 394
+ 9452 142
= 9453 549
+ 58 17
= 9455 549
imp 9456 1890
imp 9454 9457
imp 9451 9458
= 3265 313
imp 9460 89
all 9461
imp 9462 89
+ 9400 394
= 9464 720
+ 8917 127
= 9466 720
imp 9467 219
imp 9465 9468
imp 9463 9469
all 9470
= 3279 591
imp 9472 89
all 9473
imp 9474 89
+ 8930 542
= 9476 1678
imp 9477 9416
imp 9475 9478
all 9479
all 9480
spec 9428 127 9439
spec 9481 5 9482
spec 9471 142 9483
spec 9459 17 9484
mp 9358 9485 1729
mp 9361 9486 1729
mp 9367 9487 1729
mp 9374 9447 9488
mp 9351 1729 9489
+ 9359 5
= 9360 9491
= 3809 42
imp 9493 9351
= 7685 13
imp 9495 6900
all 9496
spec 46 127 1729
spec 9497 5 9498
spec 9494 9359 9499
= 9453 1
= 549 1
= 9393 9455
refl 142
law 9504
subst 6684 142 17 9489 9505
refl 9366
law 9507
subst 9503 17 142 9506 9508
= 1 9393
subst 9510 9366 542 1729 9508
subst 9502 9366 9491 9509 9511
subst 9501 542 9491 9512 1729
mp 9492 9500 9513
mp 805 9490 9514
intro 9515
intro 9516
mp 9367 1729 1729
intro 9518
intro 9519
mp 9369 1729 9520
intro 9521
dne 9522
mp 9367 9517 9523
intro 9524
mp 188 1729 1729
intro 9526
intro 9527
mp 9369 1729 9528
intro 9529
dne 9530
mp 188 9525 9531
intro 9532
+ 3875 17
= 9534 549
imp 9535 89
imp 6245 9536
imp 9537 89
subst 9538 394 208 1729 1729
mp 9370 9533 9539
intro 9540
mp 9361 1729 1729
intro 9542
intro 9543
mp 9363 1729 9544
intro 9545
dne 9546
mp 9361 9541 9547
intro 9548
mp 9358 1729 1729
intro 9550
intro 9551
mp 9363 1729 9552
intro 9553
dne 9554
mp 9358 9549 9555
intro 9556
+ 4928 142
= 9558 549
imp 9559 89
imp 2467 9560
imp 9561 89
subst 9562 394 208 1729 1729
mp 9364 9557 9563
mp 9354 1729 9564
intro 9565
gen 9566
mp 5141 9350 9567
intro 9568
dne 9569
intro 9570
intro 9571
gen 9572
gen 9573
gen 9574
gen 9575
gen 9576
gen 9577
mp 817 9331 9578
intro 9579
mp 770 1729 1729
intro 9581
intro 9582
mp 772 1729 9583
intro 9584
dne 9585
mp 767 1729 1729
intro 9587
intro 9588
mp 769 9586 9589
intro 9590
dne 9591
spec 766 1 9592
mp 760 9593 1729
mp 764 9594 1729
intro 9595
intro 9596
intro 9597
gen 9598
gen 9599
gen 9600
gen 9601
mp 784 9580 9602
intro 9603
+ 394 17
+ 9605 1
= 9606 5
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 1593 9611
imp 9612 89
imp 9613 89
imp 259 9614
imp 9615 89
imp 9616 89
all 9617
+ 542 127
+ 9619 1
= 9620 5
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 301 9625
imp 9626 89
imp 9627 89
imp 259 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
spec 311 128 1729
spec 9633 5 9634
* 593 5
s 9636
= 592 9637
imp 9638 89
all 9639
imp 9640 89
* 1 9637
+ 9642 142
= 17 9643
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9641 9648
imp 9649 89
imp 2340 355
imp 6357 9651
all 9652
all 9653
imp 9654 89
imp 9650 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 729 680
imp 713 9664
all 9665
all 9666
imp 9667 89
all 9668
imp 2340 680
imp 6357 9670
all 9671
all 9672
imp 9673 89
all 9674
imp 9675 89
imp 9382 9676
imp 1811 9677
imp 259 9678
* 183 1678
s 9680
= 7 9681
imp 9682 89
all 9683
imp 9684 89
* 1 9681
+ 9686 5
= 1685 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9685 9692
imp 9693 89
imp 9694 680
imp 541 9695
all 9696
all 9697
imp 9698 89
all 9699
imp 9700 89
imp 3259 9701
imp 301 9702
imp 259 9703
all 9704
= 1774 551
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 548 9710
imp 9711 89
imp 9712 680
imp 541 9713
all 9714
all 9715
imp 9716 89
all 9717
imp 9718 89
imp 3294 9719
imp 301 9720
imp 259 9721
all 9722
all 9723
spec 693 142 1729
spec 9724 127 9725
spec 9705 17 9726
spec 9679 1 9727
mp 259 9728 1729
mp 1593 9729 1729
= 2404 9605
imp 9731 89
all 9732
imp 9733 89
= 3250 9619
imp 9735 89
all 9736
imp 9737 89
imp 9624 9382
imp 9738 9739
= 3255 17
imp 9741 89
all 9742
imp 9743 89
imp 123 3259
imp 9744 9745
all 9746
spec 140 142 1729
spec 9747 8302 9748
spec 9740 1 9749
= 8302 8302
spec 9732 5 1729
refl 8302
law 9753
mp 9751 9752 9754
intro 9755
mp 9734 9750 9756
mp 9610 9757 1729
mp 2434 9730 9758
* 2097 5
s 9760
= 2450 9761
imp 9762 89
all 9763
imp 9764 89
* 1 9761
+ 9766 394
= 17 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
= 184 720
imp 9775 89
all 9776
imp 9777 89
imp 9694 355
imp 9778 9779
all 9780
all 9781
imp 9782 89
imp 9774 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
* 593 127
s 9792
= 592 9793
imp 9794 89
all 9795
imp 9796 89
* 1 9793
+ 9798 142
= 5 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9797 9804
imp 9805 89
= 7 411
imp 9807 89
all 9808
imp 9809 89
* 1 411
+ 9811 5
= 142 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9810 9817
imp 9818 89
= 127 9812
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9810 9824
imp 9825 89
imp 9819 9826
imp 6357 9827
all 9828
all 9829
imp 9830 89
imp 9806 9831
imp 9832 89
imp 9833 89
all 9834
all 2093
imp 1890 527
imp 259 9837
all 9838
* 2097 142
s 9840
= 184 9841
imp 9842 89
all 9843
imp 9844 89
* 1 9841
+ 9846 17
= 5 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9845 9852
imp 9853 89
= 394 551
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 548 9859
imp 9860 89
imp 9861 565
imp 9778 9862
all 9863
all 9864
imp 9865 89
imp 9854 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 294 9871
imp 9839 9872
imp 523 9873
imp 294 398
imp 259 9875
all 9876
= 184 414
imp 9878 89
all 9879
imp 9880 89
* 1 414
+ 9882 17
= 5 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9881 9888
imp 9889 89
= 542 722
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 719 9895
imp 9896 89
= 127 722
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 719 9902
imp 9903 89
imp 9897 9904
imp 541 9905
all 9906
all 9907
imp 9908 89
imp 9890 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 393 9914
imp 9877 9915
imp 389 9916
all 9917
spec 581 1 1729
spec 580 5 9919
spec 9918 127 9920
spec 9874 17 9921
mp 255 9922 1729
mp 9836 9923 1729
= 9620 17
imp 9925 89
all 9926
imp 9927 89
= 128 9619
imp 9929 89
all 9930
imp 9931 89
+ 549 142
= 143 9933
imp 9934 89
all 9935
imp 9936 89
+ 9933 1
= 9938 5
imp 9939 89
all 9940
imp 9941 89
imp 9942 665
imp 9937 9943
spec 2437 9605 2438
spec 9944 5 9945
+ 17 394
= 9947 9605
spec 9930 394 1729
spec 7960 394 7961
mp 9948 9949 9950
intro 9951
mp 9932 9946 9952
mp 9928 9953 1729
mp 132 9924 9954
* 3274 5
s 9956
= 3265 9957
imp 9958 89
all 9959
imp 9960 89
* 1 9957
+ 9962 542
= 17 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9961 9968
imp 9969 89
= 184 1678
imp 9971 89
all 9972
imp 9973 89
* 183 1685
s 9975
= 7 9976
imp 9977 89
all 9978
imp 9979 89
* 1 9976
+ 9981 5
= 1774 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9980 9987
imp 9988 89
imp 9989 355
imp 9974 9990
all 9991
all 9992
imp 9993 89
imp 9970 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
spec 10000 1 1729
imp 2340 9826
imp 6357 10004
all 10005
all 10006
imp 10007 89
imp 9806 10008
imp 10009 89
spec 9786 17 1729
mp 9806 1729 1729
= 7 1664
imp 10013 89
all 10014
imp 10015 89
+ 1669 5
= 394 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10016 10022
imp 10023 89
= 142 10017
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10016 10029
imp 10030 89
imp 10024 10031
imp 1849 10032
= 394 722
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 719 10038
imp 10039 89
imp 9897 10040
imp 9974 10041
all 10042
spec 10043 5 1729
spec 10033 1 10044
mp 6357 10045 1729
= 7 1680
imp 10047 89
all 10048
imp 10049 89
+ 1686 5
= 1685 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10050 10056
imp 10057 89
imp 10058 10024
imp 1849 10059
imp 9989 9897
imp 9974 10061
all 10062
spec 10063 5 1729
spec 10060 1 10064
mp 6357 10065 1729
mp 2340 10066 1729
mp 9819 10046 10067
intro 10068
intro 10069
gen 10070
gen 10071
mp 10007 10012 10072
intro 10073
mp 10010 10011 10074
intro 10075
mp 9788 10003 10076
intro 10077
intro 10078
mp 9830 1729 1729
intro 10080
intro 10081
mp 9832 1729 10082
intro 10083
dne 10084
mp 9830 10079 10085
intro 10086
intro 10012
intro 10088
mp 9832 1729 10089
intro 10090
dne 10091
mp 9806 10087 10092
intro 10093
mp 9833 10094 1729
mp 10002 1729 10095
intro 10096
gen 10097
mp 9835 9955 10098
intro 10099
dne 10100
mp 9791 1729 10101
intro 10102
gen 10103
mp 9669 9759 10104
intro 10105
dne 10106
intro 10107
mp 9610 1729 1729
intro 10109
intro 10110
mp 9612 1729 10111
intro 10112
dne 10113
mp 9610 10108 10114
intro 10115
mp 1593 1729 1729
intro 10117
intro 10118
mp 9612 1729 10119
intro 10120
dne 10121
mp 1593 10116 10122
intro 10123
mp 9613 1729 1729
intro 10125
intro 10126
mp 9615 1729 10127
intro 10128
dne 10129
mp 9613 10124 10130
intro 10131
mp 259 1729 1729
intro 10133
intro 10134
mp 9615 1729 10135
intro 10136
dne 10137
mp 259 10132 10138
intro 10139
mp 9616 10140 1729
mp 9663 1729 10141
intro 10142
gen 10143
mp 9618 9635 10144
intro 10145
dne 10146
gen 10147
gen 10148
gen 10149
gen 10150
mp 746 9604 10151
intro 10152
imp 729 9826
imp 1123 10154
all 10155
all 10156
imp 10157 89
all 10158
imp 10159 89
imp 294 10160
all 10161
spec 10161 5 1729
mp 6136 10163 6154
intro 10164
= 184 591
imp 10166 89
all 10167
imp 10168 89
imp 10169 10154
all 10170
all 10171
imp 10172 89
all 10173
imp 10174 89
imp 453 10175
imp 10161 10176
all 10177
= 2 17
imp 10179 89
all 10180
imp 10181 89
= 184 0
imp 10183 89
all 10184
imp 10185 89
imp 10186 681
all 10187
all 10188
imp 10189 89
all 10190
imp 10191 89
imp 10182 10192
ind 10161
= 542 9812
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
imp 9810 10199
imp 10200 89
= 0 348
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 337 10206
imp 10207 89
imp 10201 10208
imp 10186 10209
all 10210
all 10211
spec 10190 0 1729
= 184 17
imp 10214 89
all 10215
imp 10216 89
spec 196 5 1729
= 695 0
imp 10219 89
all 10220
imp 10221 89
imp 112 6245
imp 10222 10223
= 592 17
imp 10225 89
all 10226
imp 10227 89
imp 123 2424
imp 10228 10229
all 10230
spec 140 6 1729
spec 10231 0 10232
spec 10224 5 10233
mp 10186 10234 1729
spec 112 5 1729
mp 10182 10235 10236
mp 10217 10218 10237
intro 10238
dne 10239
intro 10240
intro 10241
gen 10242
gen 10243
mp 10212 10213 10244
intro 10245
intro 10246
mp 10193 10194 10247
mp 294 1729 1729
= 184 593
imp 10250 89
all 10251
imp 10252 89
imp 2340 565
imp 10253 10254
all 10255
all 10256
imp 10257 89
all 10258
imp 10259 89
= 549 10017
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 10016 10265
imp 10266 89
imp 10267 89
all 10268
imp 729 89
all 10270
imp 10271 89
= 1678 348
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 337 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
all 10282
spec 365 394 1729
spec 10283 142 10284
spec 10272 5 10285
= 184 2097
imp 10287 89
all 10288
imp 10289 89
imp 9694 9904
imp 10290 10291
all 10292
all 10293
imp 10294 89
all 10295
imp 10296 89
= 5 2048
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 2046 10302
imp 10303 89
imp 10040 9904
imp 713 10305
all 10306
all 10307
imp 10308 89
imp 10304 10309
imp 10310 89
imp 10311 89
all 10312
imp 1808 1190
imp 259 10314
all 10315
= 184 2072
imp 10317 89
all 10318
imp 10319 89
+ 2077 17
= 5 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
imp 10320 10326
imp 10327 89
= 542 2333
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 2331 10333
imp 10334 89
= 127 2333
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 2331 10340
imp 10341 89
imp 10335 10342
imp 6357 10343
all 10344
all 10345
imp 10346 89
imp 10328 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 1808 10352
imp 10316 10353
imp 4714 10354
imp 294 4792
imp 259 10356
all 10357
= 5 1525
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 1523 10363
imp 10364 89
= 549 9687
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 9685 10370
imp 10371 89
= 127 9687
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 9685 10377
imp 10378 89
imp 10372 10379
imp 541 10380
all 10381
all 10382
imp 10383 89
imp 10365 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 1890 10389
imp 10358 10390
imp 4738 10391
all 10392
= 720 551
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 548 10398
imp 10399 89
imp 10400 565
imp 541 10401
all 10402
all 10403
imp 10404 89
imp 537 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 294 10410
imp 530 10411
imp 523 10412
all 10413
all 10414
spec 581 5 1729
spec 10415 127 10416
spec 10393 17 10417
spec 10355 1 10418
mp 389 10419 1729
imp 3339 1190
imp 259 10421
spec 10422 1 1729
mp 259 10423 1729
= 143 542
imp 10425 89
all 10426
imp 10427 89
spec 3624 394 3626
mp 393 10429 1729
mp 10428 10430 1729
mp 1890 10424 10431
intro 10432
intro 10433
gen 10434
mp 401 10420 10435
= 3255 142
imp 10437 89
all 10438
imp 10439 89
= 25 720
imp 10441 89
all 10442
imp 10443 89
imp 3294 123
imp 10444 10445
spec 139 542 3625
spec 10446 127 10447
= 7 1750
imp 10449 89
all 10450
imp 10451 89
+ 1755 5
= 720 10453
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 10452 10458
imp 10459 89
= 8 720
imp 10461 89
all 10462
imp 10463 89
imp 10460 10464
= 8 1678
imp 10466 89
all 10467
imp 10468 89
imp 2340 10469
all 10470
= 8 1685
imp 10472 89
all 10473
imp 10474 89
imp 2350 10475
all 10476
all 10477
spec 586 542 1729
spec 10478 394 10479
spec 10471 17 10480
spec 10465 1 10481
mp 10267 10482 1729
mp 3339 10448 10483
mp 10440 10484 1729
mp 393 10436 10485
= 184 3274
imp 10487 89
all 10488
imp 10489 89
imp 9989 10342
imp 10490 10491
all 10492
all 10493
imp 10494 89
all 10495
imp 10496 89
spec 10495 1 1729
= 5 394
imp 10499 89
= 542 2766
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 2765 10505
imp 10506 89
= 142 2766
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 2765 10512
imp 10513 89
imp 10507 10514
imp 1767 10515
= 394 9687
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 9685 10521
imp 10522 89
imp 10372 10523
imp 9778 10524
all 10525
spec 10526 5 1729
spec 10516 1 10527
mp 713 10528 1729
= 7 1769
imp 10530 89
all 10531
imp 10532 89
+ 1775 5
= 1774 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10533 10539
imp 10540 89
imp 10541 10507
imp 1767 10542
* 183 1774
s 10544
= 7 10545
imp 10546 89
all 10547
imp 10548 89
* 1 10545
+ 10550 5
= 1856 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10549 10556
imp 10557 89
imp 10558 10372
imp 9778 10559
all 10560
spec 10561 5 1729
spec 10543 1 10562
mp 713 10563 1729
mp 9694 10564 1729
mp 10040 10529 10565
intro 10566
imp 807 6245
imp 136 10568
spec 225 5 1729
spec 10569 394 10570
= 695 6
imp 10572 89
all 10573
imp 10574 89
imp 10575 136
spec 282 5 1729
spec 10576 394 10577
mp 10290 10578 1729
mp 6227 10571 10579
mp 10500 10580 1729
mp 713 10567 10581
mp 9904 1729 10582
intro 10583
* 6 720
s 10585
= 184 10586
imp 10587 89
all 10588
imp 10589 89
* 1 10586
+ 10591 17
= 142 10592
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
imp 10590 10597
imp 10598 89
subst 925 5 394 1729 2866
* 2097 1678
s 10601
= 7 10602
imp 10603 89
all 10604
imp 10605 89
* 1 10602
+ 10607 5
= 1685 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10606 10613
imp 10614 89
* 3274 720
s 10616
= 7 10617
imp 10618 89
all 10619
imp 10620 89
* 1 10617
+ 10622 5
= 142 10623
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 10621 10628
imp 10629 89
= 592 10602
imp 10631 89
all 10632
imp 10633 89
+ 10607 142
= 1685 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10634 10640
imp 10641 89
* 3274 1685
s 10643
= 2450 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 394
= 1774 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
= 7 10644
imp 10658 89
all 10659
imp 10660 89
+ 10649 5
= 1774 10662
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 10661 10667
imp 10668 89
imp 10669 2462
imp 10657 10670
s 720
* 10672 1774
s 10673
= 184 10674
imp 10675 89
all 10676
imp 10677 89
* 1 10674
+ 10679 17
= 1856 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10678 10685
imp 10686 89
= 7 10674
imp 10688 89
all 10689
imp 10690 89
+ 10679 5
= 1856 10692
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 10691 10697
imp 10698 89
imp 10699 119
imp 10687 10700
all 10701
= 7 1915
imp 10703 89
all 10704
imp 10705 89
+ 1921 5
= 1920 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10706 10712
imp 10713 89
imp 10714 119
imp 1929 10715
all 10716
all 10717
= 1970 492
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 490 10723
imp 10724 89
= 1970 647
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 646 10730
imp 10731 89
imp 10732 119
imp 10725 10733
all 10734
all 10735
all 10736
spec 660 1678 1729
spec 10737 720 10738
spec 10718 394 10739
spec 10702 127 10740
spec 10671 1 10741
mp 10642 10742 1729
mp 10615 10743 1729
subst 10630 127 1 10744 1729
intro 10745
* 6 1685
s 10747
= 184 10748
imp 10749 89
all 10750
imp 10751 89
* 1 10748
+ 10753 17
= 1774 10754
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10752 10759
imp 10760 89
refl 394
law 10762
subst 6711 394 5 10600 10763
subst 10761 5 394 10764 1729
mp 10615 10746 10765
subst 10599 394 5 10600 10766
mp 9904 1729 10767
intro 10768
mp 10500 10584 10769
intro 10770
dne 10771
intro 10772
intro 10773
gen 10774
gen 10775
mp 10294 10498 10776
intro 10777
intro 10778
mp 10308 1729 1729
intro 10780
intro 10781
mp 10310 1729 10782
intro 10783
dne 10784
mp 10308 10779 10785
intro 10786
mp 10304 1729 1729
intro 10788
intro 10789
mp 10310 1729 10790
intro 10791
dne 10792
mp 10304 10787 10793
intro 10794
mp 10311 10795 1729
mp 10497 1729 10796
intro 10797
gen 10798
mp 10313 10486 10799
intro 10800
dne 10801
mp 10297 1729 10802
intro 10803
gen 10804
mp 10269 10286 10805
intro 10806
dne 10807
mp 10260 1729 10808
intro 10809
gen 10810
mp 10159 10249 10811
intro 10812
dne 10813
intro 10814
= 25 183
imp 10816 89
all 10817
imp 10818 89
imp 201 123
imp 10819 10820
spec 139 208 3625
spec 10821 17 10822
spec 117 1 1729
mp 117 10823 10824
mp 453 10825 1729
mp 294 10815 10826
intro 10827
intro 10828
gen 10829
mp 10178 10248 10830
mp 10162 10165 10831
intro 10832
intro 10833
intro 10834
gen 10835
gen 10836
gen 10837
gen 10838
mp 694 10153 10839
intro 10840
+ 500 5
= 10842 394
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 646 10847
imp 10848 89
+ 500 17
= 10850 394
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 490 10855
imp 10856 89
= 695 2042
imp 10858 89
all 10859
imp 10860 89
* 2042 1
+ 10862 127
= 10863 542
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
+ 10862 5
= 10871 542
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 2218 10876
imp 10877 89
imp 10878 806
imp 10870 10879
* 2072 1
+ 10881 17
= 10882 549
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10320 10887
imp 10888 89
= 7 2072
imp 10890 89
all 10891
imp 10892 89
+ 10881 5
= 10894 549
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 10893 10899
imp 10900 89
imp 10901 119
imp 10889 10902
all 10903
= 617 720
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 616 10909
imp 10910 89
= 319 720
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 317 10916
imp 10917 89
imp 10918 119
imp 10911 10919
all 10920
all 10921
spec 636 142 1729
spec 10922 332 10923
spec 10904 5 10924
spec 10880 1 10925
imp 2226 10878
* 544 1
+ 10928 5
= 10929 549
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 548 10934
imp 10935 89
imp 558 10936
all 10937
= 720 348
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 337 10943
imp 10944 89
= 339 720
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 337 10950
imp 10951 89
imp 10945 10952
all 10953
all 10954
spec 641 142 1729
spec 10955 127 10956
spec 10938 17 10957
spec 10927 5 10958
mp 499 10959 1729
mp 10857 10926 10960
spec 10927 1 10958
mp 654 10962 1729
mp 10849 10961 10963
intro 10964
intro 10965
gen 10966
gen 10967
gen 10968
gen 10969
gen 10970
mp 661 10841 10971
intro 10972
mp 337 1729 1729
intro 10974
intro 10975
mp 354 1729 10976
intro 10977
dne 10978
mp 337 1729 10979
mp 352 1729 1729
intro 10981
intro 10982
mp 354 1729 10983
intro 10984
dne 10985
spec 10852 1 1729
* 458 5
+ 10988 17
= 10989 1
subst 6684 142 348 1729 9505
= 10989 42
= 500 491
spec 66 333 1729
spec 10993 1 10994
refl 339
law 10996
subst 10992 338 347 10995 10997
subst 10990 348 142 10991 10998
mp 340 10987 10999
intro 11000
mp 10854 1729 11001
intro 11002
gen 11003
mp 351 10986 11004
intro 11005
dne 11006
mp 343 10980 11007
intro 11008
intro 11009
gen 11010
gen 11011
gen 11012
gen 11013
mp 642 10973 11014
intro 11015
imp 603 89
all 11017
+ 598 17
= 599 11019
= 3809 7959
imp 11021 9250
spec 9497 17 9498
spec 11022 598 11023
* 593 17
+ 11025 142
= 11026 1
= 542 1
+ 2489 127
+ 11025 127
= 11029 11030
= 695 593
imp 11032 89
all 11033
imp 11034 89
= 592 2097
imp 11036 89
all 11037
imp 11038 89
+ 9636 127
= 11040 542
+ 2489 142
= 11042 542
imp 11043 219
imp 11041 11044
imp 11039 11045
= 2450 3274
imp 11047 89
all 11048
imp 11049 89
+ 9760 142
= 11051 549
+ 2503 394
= 11053 549
imp 11054 219
imp 11052 11055
imp 11050 11056
all 11057
= 3265 10672
imp 11059 89
all 11060
imp 11061 89
+ 9956 394
= 11063 720
* 3274 1
+ 11065 17
= 11066 720
imp 11067 219
imp 11064 11068
imp 11062 11069
all 11070
all 11071
s 1678
= 592 11073
imp 11074 89
all 11075
imp 11076 89
* 10672 5
+ 11078 127
= 11079 1678
* 10672 1
+ 11081 17
= 11082 1678
imp 11083 219
imp 11080 11084
imp 11077 11085
all 11086
all 11087
all 11088
all 9428
spec 611 394 1729
spec 11090 142 11091
spec 11089 17 11092
spec 11072 127 11093
spec 11058 1 11094
spec 11046 5 11095
mp 11035 11096 1729
mp 603 11097 1729
mp 600 11098 1729
mp 123 4246 11099
= 2450 2097
imp 11101 89
all 11102
imp 11103 89
= 11026 542
= 11029 542
imp 11106 294
imp 11105 11107
imp 11104 11108
= 3265 3274
imp 11110 89
all 11111
imp 11112 89
+ 9760 394
= 11114 549
+ 2503 142
= 11116 549
imp 11117 219
imp 11115 11118
imp 11113 11119
all 11120
= 3279 10672
imp 11122 89
all 11123
imp 11124 89
+ 9956 542
= 11126 720
imp 11127 11068
imp 11125 11128
all 11129
all 11130
spec 11089 127 11092
spec 11131 17 11132
spec 11121 5 11133
spec 11109 1 11134
mp 597 11135 1729
mp 600 11136 1729
mp 603 11137 1729
mp 219 11100 11138
subst 925 5 1 11139 2866
subst 1391 1 5 11140 2798
refl 11019
law 11142
subst 11031 5 1 11141 11143
= 1 11040
refl 602
law 11146
subst 11145 602 394 1729 11147
subst 11028 602 11019 11144 11148
subst 11027 394 11019 11149 1729
mp 11020 11024 11150
mp 9244 1729 11151
intro 11152
gen 11153
mp 11018 1729 11154
intro 11155
dne 11156
mp 37 1729 11157
intro 11158
gen 11159
mp 620 1729 11160
intro 11161
dne 11162
intro 11163
mp 628 1729 1729
intro 11165
intro 11166
mp 630 1729 11167
intro 11168
dne 11169
mp 628 11164 11170
intro 11171
mp 317 1729 1729
intro 11173
intro 11174
mp 630 1729 11175
intro 11176
dne 11177
mp 317 11172 11178
intro 11179
mp 631 11180 1729
intro 11181
mp 621 1729 1729
intro 11183
intro 11184
mp 623 1729 11185
intro 11186
dne 11187
mp 621 11182 11188
intro 11189
intro 8961
intro 11191
mp 623 1729 11192
intro 11193
dne 11194
mp 616 11190 11195
intro 11196
mp 624 11197 1729
intro 11198
intro 11199
gen 11200
gen 11201
gen 11202
gen 11203
mp 637 11016 11204
intro 11205
s 11026
+ 11207 1
= 11208 11026
imp 11209 89
all 11210
imp 11211 89
spec 196 599 1729
+ 11040 1
= 11214 11026
imp 11215 89
all 11216
imp 11217 89
= 11208 11040
imp 11219 89
all 11220
imp 11221 89
* 2097 127
+ 11223 394
s 11224
+ 11225 1
* 2097 17
+ 11227 142
= 11226 11228
imp 11229 89
all 11230
imp 11231 89
+ 11228 1
= 11233 5
imp 11234 89
all 11235
imp 11236 89
= 11226 5
imp 11238 89
all 11239
imp 11240 89
imp 11237 11241
imp 11232 11242
* 3274 142
+ 11244 542
s 11245
+ 11246 1
= 11247 17
imp 11248 89
all 11249
imp 11250 89
= 11247 5
imp 11252 89
all 11253
imp 11254 89
imp 123 11255
imp 11251 11256
all 11257
s 599
spec 140 11259 1729
spec 11258 602 11260
spec 11243 599 11261
+ 11025 593
+ 11263 1
= 11264 11040
imp 11265 89
all 11266
imp 11267 89
= 11208 11263
imp 11269 89
all 11270
imp 11271 89
+ 11223 2097
= 11226 11273
imp 11274 89
all 11275
imp 11276 89
+ 11273 1
= 11278 5
imp 11279 89
all 11280
imp 11281 89
imp 11282 11241
imp 11277 11283
+ 598 591
spec 11258 11285 11260
spec 11284 602 11286
+ 11025 591
+ 11288 1
= 11289 11263
imp 11290 89
all 11291
imp 11292 89
= 11208 11288
imp 11294 89
all 11295
imp 11296 89
+ 11223 593
= 11226 11298
imp 11299 89
all 11300
imp 11301 89
+ 11298 1
= 11303 5
imp 11304 89
all 11305
imp 11306 89
imp 11307 11241
imp 11302 11308
+ 598 313
spec 11258 11310 11260
spec 11309 11285 11311
= 11259 11310
= 11207 1
imp 11314 11241
spec 125 11259 1729
spec 11315 11310 11316
= 1 11288
addS 598 127
law 11319
refl 11310
law 11321
subst 11318 11310 11259 11320 11322
mp 11313 11317 11323
mp 11297 11312 11324
+ 11025 1
= 11326 11025
imp 11327 89
all 11328
imp 11329 89
+ 11223 1
= 11331 11223
imp 11332 89
all 11333
imp 11334 89
+ 11223 5
= 11303 11336
imp 11337 89
all 11338
imp 11339 89
imp 2467 11340
imp 11335 11341
+ 11244 1
= 11343 11244
imp 11344 89
all 11345
imp 11346 89
+ 11244 17
+ 11348 1
+ 11244 5
= 11349 11350
imp 11351 89
all 11352
imp 11353 89
imp 123 11354
imp 11347 11355
all 11356
* 10672 394
+ 11358 1
= 11359 127
imp 11360 89
all 11361
imp 11362 89
+ 11358 17
+ 11364 1
= 11365 150
imp 11366 89
all 11367
imp 11368 89
imp 123 11369
imp 11363 11370
all 11371
all 11372
spec 159 598 1729
spec 11373 598 11374
spec 11357 313 11375
spec 11342 591 11376
spec 107 598 1729
mp 11330 11377 11378
mp 597 11379 1729
mp 11293 11325 11380
mp 11272 11287 11381
+ 9636 1
= 11383 11040
imp 11384 89
all 11385
imp 11386 89
= 11264 9636
imp 11388 89
all 11389
imp 11390 89
= 11278 11227
imp 11392 89
all 11393
imp 11394 89
+ 11227 1
= 11396 5
imp 11397 89
all 11398
imp 11399 89
imp 11400 11282
imp 11395 11401
+ 11244 3274
+ 11403 1
= 11404 17
imp 11405 89
all 11406
imp 11407 89
= 11404 5
imp 11409 89
all 11410
imp 11411 89
imp 123 11412
imp 11408 11413
all 11414
spec 140 11285 1729
spec 11415 601 11416
spec 11402 602 11417
* 593 183
+ 11419 1
= 11420 9636
imp 11421 89
all 11422
imp 11423 89
= 11264 11419
imp 11425 89
all 11426
imp 11427 89
* 2097 313
= 11278 11429
imp 11430 89
all 11431
imp 11432 89
+ 11429 1
= 11434 5
imp 11435 89
all 11436
imp 11437 89
imp 11438 11282
imp 11433 11439
* 591 6
spec 11415 11441 11416
spec 11440 601 11442
= 11285 11441
= 11263 1
imp 11445 11282
spec 125 11285 1729
spec 11446 11441 11447
= 1 11419
mulS 591 5
law 11450
refl 11441
law 11452
subst 11449 11441 11285 11451 11453
mp 11444 11448 11454
mp 11428 11443 11455
= 2450 593
imp 11457 89
all 11458
imp 11459 89
= 3265 2097
imp 11461 89
all 11462
imp 11463 89
= 11434 9760
imp 11465 89
all 11466
imp 11467 89
imp 6245 11468
imp 11464 11469
= 3279 3274
imp 11471 89
all 11472
imp 11473 89
* 3274 17
+ 11475 1
= 11476 9956
imp 11477 89
all 11478
imp 11479 89
imp 123 11480
imp 11474 11481
all 11482
+ 10672 1
= 11484 127
imp 11485 89
all 11486
imp 11487 89
* 10672 17
+ 11489 1
= 11490 163
imp 11491 89
all 11492
imp 11493 89
imp 123 11494
imp 11488 11495
all 11496
all 11497
spec 172 591 1729
spec 11498 591 11499
spec 11483 6 11500
spec 11470 1 11501
spec 107 591 1729
mp 11460 11502 11503
mp 201 11504 1729
mp 11424 11456 11505
mp 11391 11418 11506
= 602 602
spec 11385 17 1729
mp 11508 11509 11147
intro 11510
mp 11387 11507 11511
mp 11268 11382 11512
mp 11222 11262 11513
= 602 599
= 11040 1
imp 11516 11237
spec 125 602 1729
spec 11517 599 11518
= 1 11026
refl 599
law 11521
subst 11520 599 394 1729 11522
subst 11516 394 599 11523 1729
mp 11515 11519 11524
mp 11218 11514 11525
mp 11212 11213 11526
intro 11527
imp 219 89
spec 589 1 1729
spec 588 5 11530
mp 11529 11531 1729
mp 201 11528 11532
intro 11533
dne 11534
intro 11535
intro 11536
intro 11537
gen 11538
gen 11539
gen 11540
gen 11541
gen 11542
gen 11543
mp 612 11206 11544
intro 11545
imp 1391 89
spec 224 5 3662
mp 219 11548 8660
imp 806 136
spec 125 5 1729
spec 11550 1 11551
subst 1391 1 5 1729 2798
mp 119 11552 11553
mp 123 1729 11554
intro 11555
mp 11547 11549 11556
intro 11557
gen 11558
gen 11559
mp 590 11546 11560
intro 11561
+ 5 347
= 11563 142
spec 2235 347 1729
* 5 458
+ 17 11566
= 11567 1
spec 6744 347 6745
subst 11568 348 142 10991 11569
mp 11564 11565 11570
intro 11571
mp 2237 1729 11572
intro 11573
gen 11574
mp 351 10986 11575
intro 11576
dne 11577
intro 11578
gen 11579
gen 11580
gen 11581
gen 11582
mp 587 11562 11583
intro 11584
s 9452
* 11586 1
* 2042 17
s 11588
= 11587 11589
imp 11590 89
all 11591
imp 11592 89
imp 824 11593
all 11594
imp 11595 89
all 11596
imp 219 398
imp 259 11598
all 11599
* 6 542
s 11601
* 11602 1
* 1664 17
s 11604
= 11603 11605
imp 11606 89
all 11607
imp 11608 89
imp 453 11609
all 11610
imp 11611 89
all 11612
imp 11613 89
imp 11600 11614
imp 389 11615
spec 472 17 1729
spec 11616 5 11617
mp 523 11618 1729
mp 530 11619 1729
+ 2047 127
= 5 11621
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 10861 11626
imp 11627 89
imp 729 9904
imp 713 11629
all 11630
all 11631
imp 11632 89
imp 11628 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
s 10988
* 457 394
+ 11640 17
* 11639 11641
+ 394 11642
= 11643 492
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 490 11648
imp 11649 89
* 2072 127
s 11651
* 2071 549
+ 11653 142
* 11652 11654
+ 549 11655
= 11656 551
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 548 11661
imp 11662 89
imp 558 11663
imp 541 11664
all 11665
all 11666
imp 11667 89
imp 11650 11668
imp 11669 89
s 338
* 332 142
+ 11672 5
* 11671 11673
+ 142 11674
spec 11636 11675 1729
= 25 457
imp 11677 89
all 11678
imp 11679 89
imp 136 10575
spec 190 5 1729
spec 11681 332 11682
= 143 457
imp 11684 89
all 11685
imp 11686 89
imp 2434 136
imp 9374 11688
spec 3462 127 3463
spec 11689 332 11690
mp 2230 11691 1729
+ 1499 1
= 11693 457
imp 11694 89
all 11695
imp 11696 89
= 143 1499
imp 11698 89
all 11699
imp 11700 89
= 2404 2056
imp 11702 89
all 11703
imp 11704 89
+ 2056 1
= 11706 5
imp 11707 89
all 11708
imp 11709 89
imp 11710 2434
imp 11705 11711
= 3250 17
imp 11713 89
all 11714
imp 11715 89
imp 123 9382
imp 11716 11717
all 11718
spec 140 127 1729
spec 11719 3843 11720
spec 11712 332 11721
= 127 3843
spec 8531 3843 8532
= 1 1499
spec 56 127 1729
refl 3843
law 11727
subst 11725 3843 127 11726 11728
mp 11723 11724 11729
mp 11701 11722 11730
= 11706 598
imp 11732 89
all 11733
imp 11734 89
imp 2434 11735
imp 9336 11736
= 246 593
imp 11738 89
all 11739
imp 11740 89
= 4556 9636
imp 11742 89
all 11743
imp 11744 89
imp 123 11745
imp 11741 11746
all 11747
= 4556 163
imp 11749 89
all 11750
imp 11751 89
imp 123 11752
imp 523 11753
all 11754
all 11755
spec 172 51 1729
spec 11756 183 11757
spec 11748 127 11758
spec 11737 127 11759
mp 3335 11760 3343
spec 107 127 1729
mp 2214 11761 11762
mp 11697 11731 11763
mp 11687 11692 11764
mp 11680 11683 11765
mp 490 1729 11766
* 1 11673
+ 11768 142
* 11769 333
+ 11770 5
= 11675 11771
spec 11645 11769 1729
s 500
* 11774 11641
+ 394 11775
* 1 11641
+ 11777 394
* 11778 458
+ 11779 17
= 11776 11780
s 10862
* 2041 542
+ 11783 5
* 11782 11784
+ 542 11785
* 1 11784
+ 11787 542
* 11788 2042
+ 11789 5
= 11786 11790
all 11791
s 10881
* 2071 17
+ 11794 5
* 11793 11795
+ 17 11796
* 1 11795
+ 11798 17
* 11799 2072
+ 11800 5
= 11797 11801
all 11802
all 11803
spec 485 332 1729
spec 11804 142 11805
spec 11792 5 11806
spec 11781 1 11807
mp 11772 11773 11808
intro 11809
mp 11647 11767 11810
intro 11811
mp 11650 1729 11812
= 10928 11655
imp 11814 89
all 11815
imp 11816 89
* 1519 1
= 11818 5
imp 11819 89
all 11820
imp 11821 89
+ 720 5
= 11823 1525
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 1523 11828
imp 11829 89
imp 11822 11830
imp 1532 11831
+ 11783 127
* 11589 11833
* 2390 1
= 11835 5
imp 11836 89
all 11837
imp 11838 89
+ 1678 5
= 11840 2541
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 2540 11845
imp 11846 89
imp 11839 11847
imp 2548 11848
all 11849
* 1680 1
= 11851 5
imp 11852 89
all 11853
imp 11854 89
+ 1685 5
= 11856 1687
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 1684 11861
imp 11862 89
imp 11855 11863
imp 1694 11864
all 11865
all 11866
+ 1774 5
= 11868 492
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 490 11873
imp 11874 89
imp 504 11875
imp 1969 11876
all 11877
all 11878
all 11879
spec 518 542 1729
spec 11880 394 11881
spec 11867 5 11882
spec 11850 1 11883
spec 11832 11834 11884
mp 558 11885 1729
= 10928 11652
imp 11887 89
all 11888
imp 11889 89
* 2099 142
s 11891
= 11818 11892
imp 11893 89
all 11894
imp 11895 89
* 11892 5
= 11818 11897
imp 11898 89
all 11899
imp 11900 89
imp 11896 11901
= 11835 17
imp 11903 89
all 11904
imp 11905 89
= 11835 69
imp 11907 89
all 11908
imp 11909 89
imp 11906 11910
all 11911
spec 279 11586 1729
spec 11912 11589 11913
spec 11902 11833 11914
* 6 549
s 11916
* 11917 1
= 11918 11892
imp 11919 89
all 11920
imp 11921 89
imp 4718 11922
spec 11923 5 1729
mp 541 11924 1729
mp 11890 11915 11925
mp 11817 11886 11926
intro 11927
intro 11928
gen 11929
gen 11930
mp 11667 11813 11931
intro 11932
mp 11670 11676 11933
intro 11934
mp 11638 1729 11935
intro 11936
gen 11937
mp 11597 11620 11938
intro 11939
dne 11940
intro 11941
intro 11942
intro 11943
gen 11944
gen 11945
gen 11946
gen 11947
mp 582 11585 11948
intro 11949
mp 490 1729 1729
intro 11951
intro 11952
mp 498 1729 11953
intro 11954
dne 11955
mp 490 1729 11956
mp 496 1729 1729
intro 11958
intro 11959
mp 498 1729 11960
intro 11961
dne 11962
+ 542 17
= 11964 11621
imp 11965 89
all 11966
imp 11967 89
= 10862 17
imp 11969 89
all 11970
+ 549 127
+ 2077 142
= 11972 11973
imp 11974 89
all 11975
imp 11976 89
* 8 2042
+ 11978 127
= 11964 11979
spec 11975 8 1729
* 18 2072
+ 11982 142
= 7959 11983
* 5 2042
+ 11985 127
= 1 549
refl 542
law 11988
subst 11987 542 11986 1729 11989
* 17 2072
+ 11991 142
+ 11992 1
= 11993 11983
* 2072 5
= 1 11995
refl 10862
law 11997
subst 11996 10862 17 1729 11998
subst 906 17 10862 11999 8413
+ 11992 11995
= 12001 1
* 1 5447
+ 4837 127
+ 5448 12004
+ 5 12005
+ 4928 12006
+ 12003 12007
+ 1 12008
= 1 11983
= 11983 1
+ 5448 4837
+ 5 12012
+ 4928 12013
+ 12003 12014
+ 1 12015
+ 12016 127
* 5 5451
* 17 5451
+ 12019 4839
+ 17 12020
+ 4997 12021
+ 12018 12022
+ 5 12023
+ 12024 142
= 12025 1
+ 12015 127
+ 1 12027
+ 12023 142
+ 5 12029
= 12030 8
= 12029 1
+ 12014 127
+ 12003 12033
+ 12022 142
+ 12018 12035
+ 12018 1
= 12036 12037
= 12035 1
+ 12013 127
+ 4928 12040
+ 12021 142
+ 4997 12042
+ 4997 1
= 12043 12044
= 12042 1
+ 12012 127
+ 5 12047
+ 12020 142
+ 17 12049
= 12050 25
+ 12020 1
+ 4839 1
+ 12019 12053
= 12052 12054
* 127 5236
+ 12056 5
+ 12057 1
+ 12056 8
= 12058 12059
all 12060
spec 23 5448 1729
spec 12061 4837 12062
spec 12055 127 12063
refl 12048
law 12065
subst 12051 12047 12005 12064 12066
+ 12021 1
+ 17 12052
= 12068 12069
+ 127 8
= 174 12071
all 12072
spec 23 5 1729
spec 12073 12012 12074
spec 12070 127 12075
subst 12046 12048 12006 12067 12076
refl 12041
law 12078
subst 12045 12040 12006 12077 12079
+ 12022 1
+ 4997 12068
= 12081 12082
+ 5020 5
+ 12084 1
+ 5020 8
= 12085 12086
all 12087
spec 23 4928 1729
spec 12088 12013 12089
spec 12083 127 12090
subst 12039 12041 12007 12080 12091
refl 12034
law 12093
subst 12038 12033 12007 12092 12094
+ 12023 1
+ 12018 12081
= 12096 12097
* 17 5236
+ 12099 5
+ 12100 1
+ 12099 8
= 12101 12102
all 12103
spec 23 12003 1729
spec 12104 12014 12105
spec 12098 127 12106
subst 12032 12034 12008 12095 12107
refl 12028
law 12109
subst 12031 12027 12008 12108 12110
+ 12024 1
+ 5 12096
= 12112 12113
spec 23 1 1729
spec 22 12015 12115
spec 12114 127 12116
subst 12026 12028 12009 12111 12117
= 11983 3809
= 11982 1
+ 5447 394
+ 51 12121
* 13 12122
+ 5451 542
+ 51 12124
* 8370 12125
= 12126 1
+ 12003 4928
+ 1 12128
+ 12129 12013
+ 12018 4997
+ 5 12131
+ 12132 12021
= 12133 1
+ 12128 12013
+ 1 12135
+ 12131 12021
+ 5 12137
= 12138 8
+ 12131 1
+ 12018 12044
= 12140 12141
spec 12104 4928 12105
spec 12142 12013 12143
refl 12136
law 12145
subst 12139 12135 12015 12144 12146
+ 12132 1
+ 5 12140
= 12148 12149
spec 22 12128 12115
spec 12150 12013 12151
subst 12134 12136 12016 12147 12152
* 1 12122
* 5 12122
+ 12154 12155
* 5 12125
* 17 12125
+ 12157 12158
= 12159 1
+ 12129 12155
+ 12132 12158
= 12162 12148
= 12158 1
* 5 51
* 5 12121
+ 12165 12166
* 17 12124
+ 3784 12168
= 12169 1
+ 5 12166
+ 17 12168
= 12172 25
+ 5451 1
* 17 12174
+ 12019 70
= 12175 12176
* 127 8
+ 163 268
= 12178 12179
all 12180
spec 74 5 1729
spec 12181 5447 12182
spec 12177 394 12183
refl 12171
law 12185
subst 12173 12166 12012 12184 12186
+ 1 12168
= 12169 12188
spec 53 5 1729
refl 12167
law 12191
subst 12189 12165 5 12190 12192
subst 12170 12171 12013 12187 12193
* 17 246
+ 3784 70
= 12195 12196
spec 12181 51 12182
spec 12197 12121 12198
subst 12164 12167 12013 12194 12199
refl 12161
law 12201
subst 12163 12155 12013 12200 12202
+ 1 12158
= 12159 12204
= 12157 1
* 1 12121
+ 52 12207
* 5 12124
+ 12165 12209
= 12210 1
+ 1 12207
+ 5 12209
= 12213 8
* 5 12174
+ 12018 59
= 12215 12216
spec 74 1 1729
spec 73 5447 12218
spec 12217 394 12219
refl 12212
law 12221
subst 12214 12207 12128 12220 12222
+ 1 12209
= 12210 12224
spec 53 1 1729
refl 12208
law 12227
subst 12225 52 1 12226 12228
subst 12211 12212 12129 12223 12229
* 5 246
+ 12165 59
= 12231 12232
spec 73 51 12218
spec 12233 12121 12234
subst 12206 12208 12129 12230 12235
refl 12156
law 12237
subst 12205 12154 12129 12236 12238
subst 12160 12161 12130 12203 12239
* 8370 1
+ 59 70
= 12241 12242
spec 80 1 1729
spec 79 5 12244
spec 12243 12122 12245
subst 12127 12156 12130 12240 12246
subst 12127 12130 12016 12153 12247
* 13 2042
* 8370 2072
= 12250 12241
= 2072 1
+ 12121 51
+ 12124 51
= 12254 1
+ 51 394
+ 5447 12256
+ 5451 246
+ 51 12174
= 12258 12259
+ 5236 8
+ 5236 1
+ 5 12262
= 12261 12263
all 12264
spec 34 5447 1729
spec 12265 51 12266
spec 12260 394 12267
+ 394 51
+ 5447 12269
+ 542 51
+ 5451 12271
= 12272 12174
spec 8029 51 8030
refl 12270
law 12275
subst 12273 12269 12256 12274 12276
+ 12124 1
+ 5451 3250
= 12278 12279
+ 5236 5
+ 12281 1
= 12282 12261
all 12283
spec 23 5447 1729
spec 12284 394 12285
spec 12280 51 12286
subst 12255 12270 12257 12277 12287
subst 12255 12257 12122 12268 12288
s 12121
= 1 12254
+ 12121 0
s 12292
+ 12124 0
s 12294
= 12295 208
add0 12121
law 12297
refl 12293
law 12299
subst 12296 12292 12121 12298 12300
addS 12121 0
law 12302
subst 12255 12293 12290 12301 12303
refl 12253
law 12305
subst 12291 12253 12290 12304 12306
= 2072 208
= 2071 1
* 3781 394
* 12256 542
= 12311 1
+ 394 5447
spec 8029 5447 8030
+ 2056 5447
+ 1648 5451
+ 1 5451
= 12316 12317
spec 56 394 1729
refl 12315
law 12320
subst 12318 2056 394 12319 12321
* 12256 1
+ 55 752
= 12323 12324
spec 3870 142 3871
spec 12325 394 12326
subst 12312 12315 12313 12322 12327
subst 12312 12313 12121 12314 12328
= 2071 4830
= 593 1
spec 7686 51 7687
= 1 12269
= 12269 1
+ 394 0
s 12335
= 12336 208
add0 142
law 12338
refl 3819
law 12340
subst 12337 3818 142 12339 12341
addS 142 0
law 12343
subst 12334 3819 591 12342 12344
refl 3813
law 12346
subst 12333 3813 591 12345 12347
subst 12331 3813 3781 12332 12348
refl 2041
law 12350
subst 12330 591 3781 12349 12351
subst 12309 12310 12121 12329 12352
refl 2042
law 12354
subst 12308 2041 12121 12353 12355
subst 12252 12290 12253 12307 12356
subst 12252 12253 12122 12289 12357
refl 12249
law 12359
subst 12251 2042 12122 12358 12360
= 11982 2077
refl 11978
law 12363
subst 12362 8 13 8392 12364
subst 12120 12249 12123 12361 12365
subst 12120 12123 12016 12248 12366
refl 11979
law 12368
subst 12119 11978 12016 12367 12369
subst 12011 12017 12009 12118 12370
subst 12010 11979 12009 12371 12369
+ 12006 12129
+ 4839 142
+ 12019 12374
+ 17 12375
+ 12376 12132
= 12377 1
+ 4928 12005
+ 12003 12379
+ 1 12380
+ 5 12381
+ 4997 12375
+ 12018 12383
+ 5 12384
+ 17 12385
= 12386 1
+ 5 12380
+ 1 12388
+ 17 12384
+ 5 12390
= 12391 8
= 12390 1
+ 5 12379
+ 12003 12394
+ 17 12383
+ 12018 12396
= 12397 12037
+ 17 12044
+ 4997 25
= 12399 12400
+ 5 128
= 12071 12402
all 12403
spec 34 5 1729
spec 12404 4928 12405
spec 12401 12005 12406
refl 12395
law 12408
subst 12398 12394 12007 12407 12409
+ 17 12037
+ 12018 25
= 12411 12412
spec 12404 12003 12405
spec 12413 12379 12414
subst 12393 12395 12008 12410 12415
refl 12389
law 12417
subst 12392 12388 12008 12416 12418
spec 12404 1 12405
spec 32 12380 12420
subst 12387 12389 12009 12419 12421
+ 12005 12129
+ 5 12423
+ 12375 12132
+ 17 12425
= 12426 25
= 12425 1
+ 4928 12004
+ 12003 12429
+ 1 12430
+ 5448 12431
+ 4997 12374
+ 12018 12433
+ 5 12434
+ 12019 12435
= 12436 1
+ 5448 12430
+ 1 12438
+ 12019 12434
+ 5 12440
= 12441 8
= 12440 1
+ 5448 12429
+ 12003 12444
+ 12019 12433
+ 12018 12446
= 12447 12037
+ 12019 12044
+ 12019 1
+ 4997 12450
= 12449 12451
+ 12056 1
+ 5 12453
= 12059 12454
all 12455
spec 34 5448 1729
spec 12456 4928 12457
spec 12452 12004 12458
refl 12445
law 12460
subst 12448 12444 12379 12459 12461
+ 12019 12037
+ 12018 12450
= 12463 12464
spec 12456 12003 12457
spec 12465 12429 12466
subst 12443 12445 12380 12462 12467
refl 12439
law 12469
subst 12442 12438 12380 12468 12470
+ 12019 8
+ 5 12450
= 12472 12473
spec 12456 1 12457
spec 12474 12430 12475
subst 12437 12439 12381 12471 12476
+ 12004 12129
+ 5448 12478
+ 12374 12132
+ 12019 12480
= 12481 12450
= 12480 1
+ 4928 127
+ 12003 12484
+ 1 12485
+ 4837 12486
+ 4997 142
+ 12018 12488
+ 5 12489
+ 4839 12490
= 12491 1
+ 4837 12485
+ 1 12493
+ 4839 12489
+ 5 12495
= 12496 8
= 12495 1
+ 4837 12484
+ 12003 12499
+ 4839 12488
+ 12018 12501
= 12502 12037
+ 4839 12044
+ 4997 12053
= 12504 12505
+ 7623 8
+ 7623 1
+ 5 12508
= 12507 12509
all 12510
spec 34 4837 1729
spec 12511 4928 12512
spec 12506 127 12513
refl 12500
law 12515
subst 12503 12499 12429 12514 12516
+ 4839 12037
+ 12018 12053
= 12518 12519
spec 12511 12003 12512
spec 12520 12484 12521
subst 12498 12500 12430 12517 12522
refl 12494
law 12524
subst 12497 12493 12430 12523 12525
+ 4839 8
+ 5 12053
= 12527 12528
spec 12511 1 12512
spec 12529 12485 12530
subst 12492 12494 12431 12526 12531
+ 127 12129
+ 4837 12533
+ 142 12132
+ 4839 12535
= 12536 12053
= 12535 1
+ 127 12128
+ 1 12539
+ 142 12131
+ 5 12541
= 12542 8
= 12541 1
+ 127 4928
+ 12003 12545
+ 142 4997
+ 12018 12547
= 12548 12037
spec 3810 4928 3811
refl 12546
law 12551
subst 12549 12545 12484 12550 12552
+ 142 12037
+ 12018 143
= 12554 12555
+ 394 8
+ 5 2404
= 12557 12558
all 12559
spec 34 127 1729
spec 12560 12003 12561
spec 12556 4928 12562
subst 12544 12546 12485 12553 12563
refl 12540
law 12565
subst 12543 12539 12485 12564 12566
+ 142 8
+ 5 143
= 12568 12569
spec 12560 1 12561
spec 12570 12128 12571
subst 12538 12540 12486 12567 12572
refl 12534
law 12574
subst 12537 12533 12486 12573 12575
+ 12374 1
+ 4839 143
= 12577 12578
+ 7623 5
+ 12580 1
= 12581 12507
all 12582
spec 23 4837 1729
spec 12583 127 12584
spec 12579 12129 12585
subst 12483 12534 12487 12576 12586
subst 12483 12487 12431 12532 12587
refl 12479
law 12589
subst 12482 12478 12431 12588 12590
+ 12375 1
+ 12019 12577
= 12592 12593
spec 12061 12004 12062
spec 12594 12129 12595
subst 12428 12479 12432 12591 12596
subst 12428 12432 12381 12477 12597
refl 12424
law 12599
subst 12427 12423 12381 12598 12600
+ 12376 1
+ 17 12592
= 12602 12603
spec 12073 12005 12074
spec 12604 12129 12605
subst 12378 12424 12382 12601 12606
subst 12378 12382 12009 12422 12607
+ 12006 10862
+ 12376 11995
= 12610 12602
= 11995 1
* 12122 1
* 12125 5
= 12614 1
* 12121 1
+ 55 12616
* 12124 5
+ 4463 12618
= 12619 1
+ 1 12616
+ 5 12618
= 12622 8
= 12618 1
+ 5954 752
* 5451 5
+ 12626 4743
= 12627 1
+ 12003 752
+ 12018 4743
= 12630 12037
refl 12629
law 12632
subst 12631 752 4928 5125 12633
= 12627 8679
= 12626 1
* 142 4928
* 394 4997
= 12638 1
* 3849 394
* 4837 1
* 5 752
= 12641 12642
spec 85 142 6020
spec 12643 394 12644
* 747 394
* 992 542
= 12647 4830
refl 12646
law 12649
subst 12648 747 3849 5134 12650
= 1 12647
spec 5470 1 5471
spec 5940 394 12653
subst 12652 12646 12637 12654 12650
subst 12639 12646 12640 12651 12655
subst 12639 12640 12003 12645 12656
* 394 4743
= 12658 752
refl 5955
law 12660
subst 12659 752 4928 5125 12661
spec 5485 1 5486
subst 12636 5955 12637 12662 12663
subst 12636 12637 12003 12657 12664
refl 12625
law 12666
subst 12635 5954 12003 12665 12667
subst 12628 12629 12128 12634 12668
* 12124 1
+ 5483 2366
= 12670 12671
* 12281 1
* 5236 1
+ 12674 59
= 12673 12675
all 12676
spec 80 5447 1729
spec 12677 394 12678
spec 12672 1 12679
subst 12624 12625 12128 12669 12680
refl 12621
law 12682
subst 12623 12616 12128 12681 12683
+ 1 12618
= 12619 12685
spec 56 1 1729
refl 12617
law 12688
subst 12686 55 1 12687 12689
subst 12620 12621 12129 12684 12690
* 12125 1
+ 55 12670
= 12692 12693
spec 3870 12121 3871
spec 12694 1 12695
subst 12615 12617 12129 12691 12696
= 11995 64
subst 12698 2042 12122 12358 11998
subst 12612 12613 12129 12697 12699
refl 12609
law 12701
subst 12611 10862 12129 12700 12702
+ 1 11995
= 12001 12704
= 11992 1
= 11992 3809
= 11991 1
= 11991 70
refl 11985
law 12710
subst 12709 2042 12122 12358 12711
subst 12708 12155 12013 12200 12712
refl 11986
law 12714
subst 12707 11985 12013 12713 12715
subst 12706 12040 12006 12077 12716
+ 11986 10862
refl 12718
law 12719
subst 12705 11986 12006 12717 12720
subst 12002 12609 12373 12703 12721
subst 12002 12373 12009 12608 12722
subst 12002 12009 11979 12372 12723
subst 11994 10862 17 12000 12724
subst 11984 11986 542 11990 12725
mp 11980 11981 12726
intro 12727
mp 11977 1729 12728
intro 12729
gen 12730
mp 11971 1729 12731
intro 12732
dne 12733
mp 11968 1729 12734
intro 12735
gen 12736
mp 495 11963 12737
intro 12738
dne 12739
mp 509 11957 12740
intro 12741
intro 12742
intro 12743
gen 12744
gen 12745
gen 12746
gen 12747
gen 12748
mp 519 11950 12749
intro 12750
* 696 790
+ 127 12752
= 12753 1
* 1 4822
* 127 127
* 17 12756
* 1 12757
+ 5 3776
+ 12758 12759
+ 6005 12760
+ 12755 12761
+ 64 12762
* 5 790
+ 12764 127
* 12765 591
+ 12766 17
= 1 12767
= 12767 1
+ 12758 3776
+ 6005 12770
+ 12755 12771
+ 64 12772
+ 12773 5
* 5 1205
* 142 142
* 127 12776
* 5 12777
+ 127 3787
+ 12778 12779
+ 4934 12780
+ 12775 12781
+ 4043 12782
+ 12783 17
= 12784 1
+ 12772 5
+ 64 12786
+ 12782 17
+ 4043 12788
= 12789 5563
= 12788 1
+ 12771 5
+ 12755 12792
+ 12781 17
+ 12775 12794
+ 12775 1
= 12795 12796
= 12794 1
+ 12770 5
+ 6005 12799
+ 12780 17
+ 4934 12801
+ 4934 1
= 12802 12803
= 12801 1
+ 3776 5
+ 12758 12806
+ 12779 17
+ 12778 12808
+ 12778 1
= 12809 12810
= 12808 1
+ 5 1210
+ 17 12813
+ 127 25
+ 17 128
= 12815 12816
all 12570
spec 34 17 1729
spec 12818 5 12819
spec 12817 1210 12820
+ 1210 5
+ 17 12822
+ 3787 17
+ 127 12824
= 12825 128
+ 3787 1
= 12827 3789
spec 15 1210 1729
spec 12828 5 12829
refl 12823
law 12831
subst 12826 12822 12813 12830 12832
+ 12779 1
+ 127 12827
= 12834 12835
= 8426 12568
all 12837
spec 23 17 1729
spec 12838 1210 12839
spec 12836 5 12840
subst 12812 12823 12814 12833 12841
subst 12812 12814 12759 12821 12842
refl 12807
law 12844
subst 12811 12806 12759 12843 12845
+ 12780 1
+ 12778 12834
= 12847 12848
* 394 394
* 142 12850
* 17 12851
+ 12852 5
+ 12853 1
+ 12852 8
= 12854 12855
all 12856
spec 23 12758 1729
spec 12857 3776 12858
spec 12849 5 12859
subst 12805 12807 12760 12846 12860
refl 12800
law 12862
subst 12804 12799 12760 12861 12863
+ 12781 1
+ 4934 12847
= 12865 12866
* 17 5447
+ 12868 5
+ 12869 1
+ 12868 8
= 12870 12871
all 12872
spec 23 6005 1729
spec 12873 12770 12874
spec 12867 5 12875
subst 12798 12800 12761 12864 12876
refl 12793
law 12878
subst 12797 12792 12761 12877 12879
+ 12782 1
+ 12775 12865
= 12881 12882
* 17 4819
+ 12884 5
+ 12885 1
+ 12884 8
= 12886 12887
all 12888
spec 23 12755 1729
spec 12889 12771 12890
spec 12883 5 12891
subst 12791 12793 12762 12880 12892
refl 12787
law 12894
subst 12790 12786 12762 12893 12895
+ 12783 1
+ 4043 12881
= 12897 12898
+ 12822 1
+ 1210 8
= 12900 12901
all 12902
spec 23 64 1729
spec 12903 12772 12904
spec 12899 5 12905
subst 12785 12787 12763 12896 12906
= 12767 42
= 12766 1
+ 6005 17
+ 64 12910
* 12911 3779
+ 4934 127
+ 4043 12913
* 12914 3781
= 12915 1
+ 64 12755
+ 12917 12771
+ 4043 12775
+ 12919 1
+ 4043 12796
= 12920 12921
spec 12903 12755 12904
spec 12922 12771 12923
* 64 3779
* 12910 3779
+ 12925 12926
* 4043 3781
* 12913 3781
+ 12928 12929
= 12930 1
+ 12917 12926
+ 12919 12929
= 12933 12920
= 12929 1
+ 6005 12758
+ 12936 3776
+ 4934 12778
+ 12938 1
+ 4934 12810
= 12939 12940
spec 12873 12758 12874
spec 12941 3776 12942
* 6005 3779
+ 12944 3780
* 4934 3781
+ 12946 3782
= 12947 1
+ 12936 3780
+ 12938 3782
= 12950 12939
refl 12949
law 12952
subst 12951 3780 3776 3805 12953
+ 1 3782
= 12947 12955
= 12946 1
* 6005 51
* 6005 127
+ 12958 12959
* 4934 51
* 4934 142
+ 12961 12962
= 12963 1
+ 6005 12959
+ 4934 12962
= 12966 12803
= 12962 1
* 1210 127
* 1 12969
* 3787 142
* 5 12971
= 12972 59
spec 6067 127 6068
refl 12970
law 12975
subst 12973 12969 12757 12974 12976
* 4934 1
* 5 6065
= 12978 12979
spec 85 1210 6020
spec 12980 127 12981
subst 12968 12970 12758 12977 12982
refl 12965
law 12984
subst 12967 12959 12758 12983 12985
+ 1 12962
= 12963 12987
spec 53 6005 1729
refl 12960
law 12990
subst 12988 12958 6005 12989 12991
subst 12964 12965 12936 12986 12992
* 4934 246
+ 12961 12978
= 12994 12995
* 12868 8
* 12868 5
* 12868 1
+ 12998 12999
= 12997 13000
all 13001
spec 74 6005 1729
spec 13002 51 13003
spec 12996 127 13004
subst 12957 12960 12936 12993 13005
refl 12945
law 13007
subst 12956 12944 12936 13006 13008
subst 12948 12949 12937 12954 13009
* 12913 1
+ 12978 268
= 13011 13012
* 12869 1
+ 12999 59
= 13014 13015
all 13016
spec 80 6005 1729
spec 13017 17 13018
spec 13013 3779 13019
subst 12935 12945 12937 13010 13020
subst 12935 12937 12771 12943 13021
refl 12932
law 13023
subst 12934 12926 12771 13022 13024
+ 1 12929
= 12930 13026
= 12928 1
* 64 51
* 64 127
+ 13029 13030
* 4043 51
* 4043 142
+ 13032 13033
= 13034 1
+ 64 13030
+ 4043 13033
= 13037 5563
* 4043 1
* 5 70
= 13039 13040
spec 85 5 6020
spec 13041 127 13042
refl 13036
law 13044
subst 13038 13030 12755 13043 13045
+ 1 13033
= 13034 13047
spec 53 64 1729
refl 13031
law 13050
subst 13048 13029 64 13049 13051
subst 13035 13036 12917 13046 13052
* 4043 246
+ 13032 13039
= 13054 13055
* 1210 8
* 1210 5
+ 13058 6039
= 13057 13059
all 13060
spec 74 64 1729
spec 13061 51 13062
spec 13056 127 13063
subst 13028 13031 12917 13053 13064
refl 12927
law 13066
subst 13027 12925 12917 13065 13067
subst 12931 12932 12918 13025 13068
* 12914 1
+ 13039 13011
= 13070 13071
* 12822 1
+ 6039 59
= 13073 13074
all 13075
spec 80 64 1729
spec 13076 12910 13077
spec 13072 3779 13078
subst 12916 12927 12918 13069 13079
subst 12916 12918 12773 12924 13080
* 12911 313
* 12914 591
= 13083 13070
refl 13082
law 13085
subst 13084 313 3779 3832 13086
* 1 591
= 12766 13088
= 12765 1
+ 64 6005
+ 13091 17
+ 4043 4934
+ 13093 1
+ 4043 12803
= 13094 13095
spec 12903 6005 12904
spec 13096 17 13097
= 12765 7959
= 12764 1
* 1 12813
* 5 25
+ 4043 59
= 13102 13103
spec 73 5 12218
spec 13104 1210 13105
= 12764 59
= 790 1
= 790 42
refl 475
law 13110
subst 13109 378 1210 3852 13111
subst 13108 12822 12813 12830 13112
refl 478
law 13114
subst 13107 475 12813 13113 13115
subst 13100 13101 13091 13106 13116
refl 479
law 13118
subst 13099 478 13091 13117 13119
subst 13090 13092 12911 13098 13120
refl 480
law 13122
subst 13089 479 12911 13121 13123
subst 12909 13082 12912 13087 13124
subst 12909 12912 12773 13081 13125
refl 481
law 13127
subst 12908 480 12773 13126 13128
subst 12769 12774 12763 12907 13129
subst 12768 481 12763 13130 13128
+ 12758 12813
+ 6005 13132
+ 12755 13133
+ 64 13134
+ 17 13135
+ 17 3787
+ 12778 13137
+ 4934 13138
+ 12775 13139
+ 4043 13140
+ 127 13141
= 13142 1
+ 17 13134
+ 64 13144
+ 127 13140
+ 4043 13146
= 13147 5563
= 13146 1
+ 17 13133
+ 12755 13150
+ 127 13139
+ 12775 13152
= 13153 12796
= 13152 1
+ 17 13132
+ 6005 13156
+ 127 13138
+ 4934 13158
= 13159 12803
= 13158 1
+ 12758 12814
+ 127 13137
+ 12778 13163
= 13164 12810
refl 13162
law 13166
subst 13165 12814 12759 12821 13167
+ 127 12810
+ 12778 128
= 13169 13170
spec 12818 12758 12819
spec 13171 12813 13172
subst 13161 13162 12760 13168 13173
refl 13157
law 13175
subst 13160 13156 12760 13174 13176
+ 127 12803
+ 4934 128
= 13178 13179
spec 12818 6005 12819
spec 13180 13132 13181
subst 13155 13157 12761 13177 13182
refl 13151
law 13184
subst 13154 13150 12761 13183 13185
+ 127 12796
+ 12775 128
= 13187 13188
spec 12818 12755 12819
spec 13189 13133 13190
subst 13149 13151 12762 13186 13191
refl 13145
law 13193
subst 13148 13144 12762 13192 13194
+ 127 5563
+ 4043 128
= 13196 13197
spec 12818 64 12819
spec 13198 13134 13199
subst 13143 13145 12763 13195 13200
= 12753 128
= 12752 1
+ 1 3875
+ 51 13204
* 13205 12813
+ 5 4945
+ 51 13207
* 13208 13137
= 13209 1
+ 12755 12936
+ 64 13211
+ 12813 13212
+ 12775 12938
+ 4043 13214
+ 13137 13215
= 13216 1
+ 12758 1210
+ 6005 13218
+ 12755 13219
+ 64 13220
+ 5 13221
+ 12778 3787
+ 4934 13223
+ 12775 13224
+ 4043 13225
+ 17 13226
= 13227 1
+ 5 13220
+ 64 13229
+ 17 13225
+ 4043 13231
= 13232 5563
= 13231 1
+ 5 13219
+ 12755 13235
+ 17 13224
+ 12775 13237
= 13238 12796
= 13237 1
+ 5 13218
+ 6005 13241
+ 17 13223
+ 4934 13243
= 13244 12803
+ 17 12810
+ 12778 25
= 13246 13247
spec 12404 12758 12405
spec 13248 1210 13249
refl 13242
law 13251
subst 13245 13241 13132 13250 13252
+ 17 12803
+ 4934 25
= 13254 13255
spec 12404 6005 12405
spec 13256 13218 13257
subst 13240 13242 13133 13253 13258
refl 13236
law 13260
subst 13239 13235 13133 13259 13261
+ 17 12796
+ 12775 25
= 13263 13264
spec 12404 12755 12405
spec 13265 13219 13266
subst 13234 13236 13134 13262 13267
refl 13230
law 13269
subst 13233 13229 13134 13268 13270
+ 17 5563
+ 4043 25
= 13272 13273
spec 12404 64 12405
spec 13274 13220 13275
subst 13228 13230 13135 13271 13276
+ 1210 13212
+ 5 13278
+ 3787 13215
+ 17 13280
= 13281 25
= 13280 1
+ 1210 13211
+ 64 13284
+ 3787 13214
+ 4043 13286
= 13287 5563
= 13286 1
+ 1210 12936
+ 12755 13290
+ 3787 12938
+ 12775 13292
= 13293 12796
= 13292 1
+ 1210 12758
+ 6005 13296
+ 3787 12778
+ 4934 13298
= 13299 12803
spec 12828 12758 12829
refl 13297
law 13302
subst 13300 13296 13218 13301 13303
+ 3787 12803
+ 4934 12827
= 13305 13306
+ 5447 8
+ 5447 1
+ 5 13309
= 13308 13310
all 13311
spec 34 1210 1729
spec 13312 6005 13313
spec 13307 12758 13314
subst 13295 13297 13219 13304 13315
refl 13291
law 13317
subst 13294 13290 13219 13316 13318
+ 3787 12796
+ 12775 12827
= 13320 13321
spec 13312 12755 13313
spec 13322 12936 13323
subst 13289 13291 13220 13319 13324
refl 13285
law 13326
subst 13288 13284 13220 13325 13327
+ 3787 5563
+ 4043 12827
= 13329 13330
spec 13312 64 13313
spec 13331 13211 13332
subst 13283 13285 13221 13328 13333
refl 13279
law 13335
subst 13282 13278 13221 13334 13336
+ 13137 1
+ 17 12827
= 13338 13339
spec 12073 1210 12074
spec 13340 13212 13341
subst 13217 13279 13222 13337 13342
subst 13217 13222 13135 13277 13343
* 51 12813
* 13204 12813
+ 13345 13346
* 51 13137
* 13207 13137
+ 13348 13349
= 13350 1
+ 12813 13346
+ 13137 13349
= 13353 13338
= 13349 1
+ 12755 12758
+ 13091 13356
+ 12775 12778
+ 13093 13358
= 13359 1
+ 6005 13356
+ 64 13361
+ 4934 13358
+ 4043 13363
= 13364 5563
+ 4934 12796
+ 12775 12803
= 13366 13367
+ 12868 1
+ 5 13369
= 12871 13370
all 13371
spec 34 6005 1729
spec 13372 12755 13373
spec 13368 12758 13374
refl 13362
law 13376
subst 13365 13361 13211 13375 13377
spec 13096 13356 13097
subst 13360 13362 13212 13378 13379
* 3875 12813
+ 13101 13381
* 5 13137
* 4945 13137
+ 13383 13384
= 13385 1
+ 13091 13381
+ 13093 13384
= 13388 13094
= 13384 1
* 3875 5
* 3875 1210
+ 13391 13392
* 4945 17
* 4945 3787
+ 13394 13395
= 13396 1
+ 12755 13392
+ 12775 13395
= 13399 12796
= 13395 1
* 127 1210
* 1 13402
* 142 3787
* 5 13404
= 13405 59
= 13404 1
* 378 127
* 789 142
= 13409 3849
refl 13408
law 13411
subst 13410 378 1210 3852 13412
= 1 13409
* 142 268
= 5992 13415
spec 5941 17 5942
spec 13416 127 13417
subst 13414 13408 13402 13418 13412
subst 13407 13408 12969 13413 13419
subst 13407 12969 12757 12974 13420
refl 13403
law 13422
subst 13406 13402 12757 13421 13423
spec 6019 1210 6021
subst 13401 13403 12758 13424 13425
refl 13398
law 13427
subst 13400 13392 12758 13426 13428
+ 1 13395
= 13396 13430
= 13394 1
* 1 163
* 5 161
= 13434 59
refl 13433
law 13436
subst 13435 163 4822 4870 13437
spec 6019 5 6021
subst 13432 13433 12755 13438 13439
refl 13393
law 13441
subst 13431 13391 12755 13440 13442
subst 13397 13398 13356 13429 13443
* 4945 25
+ 13394 6017
= 13445 13446
* 1200 8
* 1200 5
+ 13449 4958
= 13448 13450
all 13451
spec 74 3875 1729
spec 13452 5 13453
spec 13447 1210 13454
subst 13390 13393 13356 13444 13455
refl 13387
law 13457
subst 13389 13381 13356 13456 13458
+ 1 13384
= 13385 13460
refl 13382
law 13462
subst 13461 13101 13091 13106 13463
subst 13386 13387 13357 13459 13464
* 13207 1
+ 59 6017
= 13466 13467
spec 79 3875 12244
spec 13468 12813 13469
subst 13355 13382 13357 13465 13470
subst 13355 13357 13212 13380 13471
refl 13352
law 13473
subst 13354 13346 13212 13472 13474
+ 1 13349
= 13350 13476
= 13348 1
* 51 1210
+ 4463 13479
* 51 3787
+ 3841 13481
= 13482 1
+ 5 13479
+ 17 13481
= 13485 25
spec 56 1210 1729
refl 13484
law 13488
subst 13486 13479 1210 13487 13489
+ 1 13481
= 13482 13491
spec 56 5 1729
refl 13480
law 13494
subst 13492 4463 5 13493 13495
subst 13483 13484 12813 13490 13496
* 51 25
+ 3841 55
= 13498 13499
* 51 8
+ 4463 55
= 13501 13502
all 13503
spec 74 51 1729
spec 13504 5 13505
spec 13500 1210 13506
subst 13478 13480 12813 13497 13507
refl 13347
law 13509
subst 13477 13345 12813 13508 13510
subst 13351 13352 13213 13475 13511
* 13208 1
+ 55 13466
= 13513 13514
spec 3870 13204 3871
spec 13515 12813 13516
subst 13210 13347 13213 13512 13517
subst 13210 13213 13135 13344 13518
* 13205 475
* 13208 790
= 13521 13513
refl 13520
law 13523
subst 13522 475 12813 13113 13524
* 1 790
= 12752 13526
= 696 1
+ 13204 51
+ 13207 51
= 13530 1
+ 51 3875
+ 1 13532
+ 5 246
+ 51 8
= 13534 13535
spec 34 1 1729
spec 33 51 13537
spec 13536 3875 13538
+ 3875 51
+ 1 13540
+ 4945 51
+ 5 13542
= 13543 8
+ 4945 1
+ 1 4945
= 13545 13546
spec 15 3875 1729
spec 13547 51 13548
refl 13541
law 13550
subst 13544 13540 13532 13549 13551
+ 13207 1
+ 5 13545
= 13553 13554
spec 22 3875 12115
spec 13555 51 13556
subst 13531 13541 13533 13552 13557
subst 13531 13533 13205 13539 13558
s 13204
= 1 13530
+ 13204 0
s 13562
+ 13207 0
s 13564
= 13565 208
add0 13204
law 13567
refl 13563
law 13569
subst 13566 13562 13204 13568 13570
addS 13204 0
law 13572
subst 13531 13563 13560 13571 13573
refl 13529
law 13575
subst 13561 13529 13560 13574 13576
= 696 208
= 598 1
* 3779 1
* 3781 5
= 13581 1
+ 55 268
+ 4463 799
= 13584 1
+ 1 268
+ 5 799
= 13587 8
refl 13586
law 13589
subst 13588 268 3875 6025 13590
+ 1 799
= 13584 13592
refl 13583
law 13594
subst 13593 55 1 12687 13595
subst 13585 13586 13204 13591 13596
spec 3865 1 3872
subst 13582 13583 13204 13597 13598
= 598 64
refl 318
law 13601
subst 13600 313 3779 3832 13602
subst 13579 13580 13204 13599 13603
refl 474
law 13605
subst 13578 318 13204 13604 13606
subst 13528 13560 13529 13577 13607
subst 13528 13529 13205 13559 13608
refl 476
law 13610
subst 13527 474 13205 13609 13611
subst 13203 13520 13206 13525 13612
subst 13203 13206 13135 13519 13613
refl 477
law 13615
subst 13202 476 13135 13614 13616
subst 12754 13136 12763 13201 13617
subst 12754 12763 481 13131 13618
gen 13619
gen 13620
gen 13621
gen 13622
mp 486 12751 13623
intro 13624
imp 453 11593
all 13626
imp 13627 89
all 13628
imp 13629 89
imp 219 13630
all 13631
spec 13631 1 1729
spec 107 1 1729
mp 107 13633 13634
intro 13635
imp 317 11593
all 13637
imp 13638 89
all 13639
imp 13640 89
imp 409 13641
imp 13631 13642
all 13643
imp 1232 464
all 13645
imp 13646 89
all 13647
imp 13648 89
imp 112 13649
ind 13631
s 9392
* 13652 1
* 333 0
s 13654
= 13653 13655
imp 13656 89
all 13657
imp 13658 89
imp 1232 13659
all 13660
spec 13647 0 1729
spec 196 1 1729
imp 112 201
imp 10186 13664
spec 6248 0 6249
spec 13665 1 13666
mp 1232 13667 1729
mp 112 13668 4345
mp 195 13663 13669
intro 13670
dne 13671
intro 13672
gen 13673
mp 13661 13662 13674
intro 13675
intro 13676
mp 13650 13651 13677
spec 10821 5 10822
mp 117 13679 10824
mp 409 13680 1729
mp 219 1729 13681
* 2072 17
s 13683
= 11603 13684
imp 13685 89
all 13686
imp 13687 89
imp 3659 13688
all 13689
imp 13690 89
all 13691
imp 13692 89
* 414 5
= 13694 11782
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
* 544 5
= 13701 11793
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 824 13708
imp 2214 13709
imp 10316 13710
imp 4714 13711
imp 1890 4792
imp 259 13713
all 13714
* 715 5
s 11818
= 13716 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 409 13724
imp 2237 13725
imp 13715 13726
imp 4738 13727
all 13728
imp 393 5010
imp 259 13730
all 13731
* 2327 5
* 2006 1
s 13734
= 13733 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 409 13742
imp 405 13743
imp 13732 13744
imp 5364 13745
all 13746
all 13747
spec 430 127 1729
spec 13748 17 13749
spec 13729 17 13750
spec 13712 5 13751
mp 389 13752 1729
mp 401 13753 1729
mp 2210 13754 2649
mp 6631 13755 1729
* 2099 17
s 13757
= 11918 13758
imp 13759 89
all 13760
imp 13761 89
imp 8945 13762
all 13763
imp 13764 89
all 13765
imp 13766 89
= 7 2097
imp 13768 89
all 13769
imp 13770 89
* 10586 1
* 10617 17
s 13773
= 13772 13774
imp 13775 89
all 13776
imp 13777 89
imp 13771 13778
all 13779
imp 13780 89
all 13781
imp 13782 89
* 142 13758
+ 13784 17
* 2099 13785
s 13786
= 11918 13787
imp 13788 89
all 13789
imp 13790 89
imp 8945 13791
all 13792
* 17 11782
+ 13794 1
spec 13781 13795 1729
* 2327 1
= 13797 5
imp 13798 89
all 13799
imp 13800 89
s 11995
* 11652 13802
* 127 13802
+ 13804 5
* 2072 13805
s 13806
= 1 13787
* 2099 1
s 13809
* 142 13810
+ 13811 1
* 2099 13812
s 13813
* 11892 13810
= 13814 13815
* 10617 1
s 13817
* 5 13818
+ 13819 1
* 10617 13820
s 13821
* 10617 5
s 13823
* 13824 13818
= 13822 13825
all 13826
spec 441 2072 1729
spec 13827 127 13828
spec 13816 5 13829
refl 13807
law 13831
subst 13808 13807 13803 13830 13832
imp 2617 89
* 11892 13758
= 11918 13835
imp 13836 89
all 13837
imp 13838 89
* 10617 394
s 13840
= 13797 13841
imp 13842 89
all 13843
imp 13844 89
* 13841 5
= 13797 13846
imp 13847 89
all 13848
imp 13849 89
imp 13845 13850
= 11851 17
imp 13852 89
all 13853
imp 13854 89
= 11851 69
imp 13856 89
all 13857
imp 13858 89
imp 13855 13859
all 13860
* 208 542
s 13862
spec 279 13863 1729
spec 13861 11652 13864
spec 13851 13802 13865
= 13772 13841
imp 13867 89
all 13868
imp 13869 89
imp 4718 13870
spec 13871 1 1729
spec 224 142 3662
spec 281 142 3660
mp 8945 13874 1729
mp 1808 13873 13875
mp 13834 13876 1729
mp 798 13872 13877
mp 11922 13866 13878
mp 13839 1729 13879
intro 13880
* 10617 127
s 13882
* 13841 13883
= 13772 13884
imp 13885 89
all 13886
imp 13887 89
subst 1391 1 142 1729 2798
* 2097 720
s 13890
* 13891 1
= 13892 5
imp 13893 89
all 13894
imp 13895 89
* 13802 11652
= 1 13835
* 11892 1
* 1 11892
= 13899 13900
spec 66 11652 1729
spec 13901 13802 13902
refl 13803
law 13904
subst 13898 13803 13897 13903 13905
* 593 549
s 13907
* 13908 1
= 13909 13758
imp 13910 89
all 13911
imp 13912 89
= 13892 13883
imp 13914 89
all 13915
imp 13916 89
* 13883 5
= 13892 13918
imp 13919 89
all 13920
imp 13921 89
imp 13917 13922
* 3274 1678
s 13924
* 13925 1
= 13926 17
imp 13927 89
all 13928
imp 13929 89
= 13926 69
imp 13931 89
all 13932
imp 13933 89
imp 13930 13934
all 13935
* 591 542
s 13937
spec 279 13938 1729
spec 13936 13802 13939
spec 13923 11652 13940
* 13938 17
= 13942 13802
spec 13911 17 1729
mp 13943 13944 1729
intro 13945
mp 13913 13941 13946
subst 13896 13897 13803 13906 13947
subst 13888 142 1 13889 13948
mp 13839 1729 13949
intro 13950
mp 13834 13881 13951
intro 13952
dne 13953
subst 13801 13803 13807 13833 13954
intro 13955
gen 13956
mp 13793 13796 13957
intro 13958
mp 13783 1729 13959
intro 13960
gen 13961
mp 13697 1729 13962
intro 13963
dne 13964
mp 13767 1729 13965
intro 13966
gen 13967
mp 13700 13756 13968
intro 13969
dne 13970
mp 13693 1729 13971
intro 13972
gen 13973
mp 13629 13682 13974
intro 13975
dne 13976
intro 13977
intro 13978
gen 13979
mp 13644 13678 13980
mp 13632 13636 13981
intro 13982
intro 13983
gen 13984
gen 13985
mp 473 13625 13986
intro 13987
s 163
* 17 13989
+ 13990 5
* 127 13991
s 13992
= 13993 1
* 17 17
* 5 13995
* 1 13996
+ 3964 4043
+ 13997 13998
+ 51 13999
s 378
* 14001 13989
= 1 14002
= 14002 1
+ 51 4043
+ 51 3964
* 14005 14006
+ 51 1210
+ 51 4822
* 14008 14009
= 14010 1
+ 13997 4043
+ 14006 14012
* 5 12757
+ 14014 1210
+ 14009 14015
= 14016 1
+ 3964 14012
+ 51 14018
+ 4822 14015
+ 51 14020
= 14021 246
+ 14014 1
+ 4822 14023
+ 4822 1
+ 14014 14025
= 14024 14026
+ 1205 8
+ 1205 1
+ 5 14029
= 14028 14030
all 14031
spec 34 3964 1729
spec 14032 13997 14033
spec 14027 4043 14034
refl 14019
law 14036
subst 14022 14018 13999 14035 14037
+ 14009 1
+ 51 14025
= 14039 14040
+ 3866 1
= 14042 13535
all 14043
spec 23 51 1729
spec 14044 3964 14045
spec 14041 14012 14046
subst 14017 14019 14000 14038 14047
* 51 14006
* 4043 14006
+ 14049 14050
* 51 14009
* 1210 14009
+ 14052 14053
= 14054 1
+ 14006 14050
+ 14009 14053
= 14057 14039
= 14053 1
+ 4043 13997
+ 1210 1
+ 1 1210
= 14061 14062
spec 15 4043 1729
spec 14063 13997 14064
* 4043 3964
+ 13032 14066
* 1210 51
* 1210 4822
+ 14068 14069
= 14070 1
+ 4043 14066
+ 1210 14069
= 14073 14061
= 14069 1
* 1 13995
* 5 14076
* 5 12756
* 17 14078
= 14079 1
* 64 13995
spec 13041 13995 13042
* 59 13995
* 69 12756
* 1 12756
= 14084 14085
refl 14083
law 14087
subst 14086 59 64 3967 14088
= 1 14084
spec 4846 1 4847
spec 84 13995 14091
subst 14090 14083 14077 14092 14088
subst 14080 14083 14081 14089 14093
subst 14080 14081 13997 14082 14094
* 17 3964
* 5 14096
* 127 4822
* 17 14098
= 14099 70
= 14098 1
* 3964 17
spec 6046 17 6047
* 70 17
* 163 127
= 14105 3875
refl 14104
law 14107
subst 14106 70 3964 4158 14108
= 1 14105
spec 4845 17 6055
subst 14110 14104 14096 14111 14108
subst 14101 14104 14102 14109 14112
subst 14101 14102 14076 14103 14113
refl 14097
law 14115
subst 14100 14096 14076 14114 14116
spec 7698 3964 7699
subst 14075 14097 14077 14117 14118
subst 14075 14077 13997 14095 14119
refl 14072
law 14121
subst 14074 14066 13997 14120 14122
+ 1 14069
= 14070 14124
spec 53 4043 1729
refl 14067
law 14127
subst 14125 13032 4043 14126 14128
subst 14071 14072 14060 14123 14129
* 1210 246
+ 14068 6039
= 14131 14132
* 3787 8
+ 5930 6065
= 14134 14135
all 14136
spec 74 4043 1729
spec 14137 51 14138
spec 14133 3964 14139
subst 14059 14067 14060 14130 14140
subst 14059 14060 14012 14065 14141
refl 14056
law 14143
subst 14058 14050 14012 14142 14144
+ 1 14053
= 14054 14146
= 14052 1
* 51 51
* 51 3964
+ 14149 14150
* 51 4822
+ 14149 14152
= 14153 1
+ 51 14150
+ 51 14152
= 14156 246
spec 56 3964 1729
refl 14155
law 14159
subst 14157 14150 3964 14158 14160
+ 1 14152
= 14153 14162
spec 56 51 1729
refl 14151
law 14165
subst 14163 14149 51 14164 14166
subst 14154 14155 14006 14161 14167
* 51 246
+ 14149 55
= 14169 14170
spec 13504 51 13505
spec 14171 3964 14172
subst 14148 14151 14006 14168 14173
refl 14051
law 14175
subst 14147 14049 14006 14174 14176
subst 14055 14056 14013 14145 14177
* 14008 1
+ 55 6039
= 14179 14180
spec 3870 4043 3871
spec 14181 14006 14182
subst 14011 14051 14013 14178 14183
subst 14011 14013 14000 14048 14184
* 14005 432
* 14008 13989
= 14187 14179
= 13989 1
+ 3964 51
+ 1 4822
= 14025 14191
spec 15 3964 1729
spec 14192 51 14193
s 3964
+ 4822 51
= 1 14196
= 14196 1
+ 3964 0
s 14199
+ 4822 0
s 14201
= 14202 208
add0 3964
law 14204
refl 14200
law 14206
subst 14203 14199 3964 14205 14207
addS 3964 0
law 14209
subst 14198 14200 14195 14208 14210
refl 14190
law 14212
subst 14197 14190 14195 14211 14213
= 13989 208
refl 432
law 14216
subst 14215 70 3964 4158 14217
subst 14189 14195 14190 14214 14218
subst 14189 14190 14006 14194 14219
refl 14186
law 14221
subst 14188 432 14006 14220 14222
* 1 13989
= 14002 14224
= 14001 1
+ 4043 51
spec 14063 51 14064
s 4043
+ 1210 51
= 1 14230
= 14230 1
+ 4043 0
s 14233
+ 1210 0
s 14235
= 14236 208
add0 4043
law 14238
refl 14234
law 14240
subst 14237 14233 4043 14239 14241
addS 4043 0
law 14243
subst 14232 14234 14229 14242 14244
refl 14227
law 14246
subst 14231 14227 14229 14245 14247
= 14001 208
refl 437
law 14250
subst 14249 69 4043 4046 14251
subst 14226 14229 14227 14248 14252
subst 14226 14227 14005 14228 14253
refl 438
law 14255
subst 14225 437 14005 14254 14256
subst 14004 14186 14007 14223 14257
subst 14004 14007 14000 14185 14258
subst 14003 438 14000 14259 14256
+ 13999 51
+ 4822 1210
+ 14014 14262
+ 14263 51
= 14264 1
+ 51 13998
+ 13997 14266
+ 14014 246
+ 51 14023
= 14268 14269
* 17 12777
+ 14271 8
+ 14271 1
+ 5 14273
= 14272 14274
all 14275
spec 34 13997 1729
spec 14276 51 14277
spec 14270 13998 14278
+ 13998 51
+ 13997 14280
+ 14262 51
+ 14014 14282
= 14283 14023
= 14282 1
+ 3964 14005
+ 4822 246
= 14287 14040
spec 14032 51 14033
spec 14288 4043 14289
+ 3964 14227
+ 4822 14230
= 14292 14025
refl 14291
law 14294
subst 14293 14227 14005 14228 14295
+ 14262 1
+ 4822 14061
= 14297 14298
+ 1205 5
+ 14300 1
= 14301 14028
all 14302
spec 23 3964 1729
spec 14303 4043 14304
spec 14299 51 14305
subst 14285 14291 14286 14296 14306
subst 14285 14286 14266 14290 14307
refl 14281
law 14309
subst 14284 14280 14266 14308 14310
+ 14263 1
+ 14014 14297
= 14312 14313
+ 14271 5
+ 14315 1
= 14316 14272
all 14317
spec 23 13997 1729
spec 14318 13998 14319
spec 14314 51 14320
subst 14265 14281 14267 14311 14321
subst 14265 14267 14000 14279 14322
s 13999
= 1 14264
+ 13999 0
s 14326
+ 14263 0
s 14328
= 14329 208
add0 13999
law 14331
refl 14327
law 14333
subst 14330 14326 13999 14332 14334
addS 13999 0
law 14336
subst 14265 14327 14324 14335 14337
refl 14261
law 14339
subst 14325 14261 14324 14338 14340
= 13993 208
= 13992 1
* 1 4043
+ 14344 5
+ 1 14345
* 17 14346
* 5 1210
+ 14348 17
+ 5 14349
* 127 14350
= 14351 1
* 17 14345
+ 70 14353
* 127 14349
+ 163 14355
= 14356 1
+ 3964 14353
+ 4822 14355
= 14359 14025
= 14355 1
* 17 14344
+ 14362 69
* 127 14348
+ 14364 378
= 14365 1
+ 13997 69
+ 14014 378
= 14368 14023
refl 14367
law 14370
subst 14369 69 4043 4046 14371
+ 1 378
= 14365 14373
= 14364 1
* 17 4043
* 1 14376
* 5 13402
= 14378 59
= 13402 1
* 4043 17
spec 7698 17 7699
* 69 17
= 13408 3875
refl 14383
law 14385
subst 14384 69 4043 4046 14386
= 1 13408
spec 7708 17 7709
subst 14388 14383 14376 14389 14386
subst 14380 14383 14381 14387 14390
subst 14380 14381 13996 14382 14391
refl 14377
law 14393
subst 14379 14376 13996 14392 14394
* 3964 4043
spec 6046 4043 6047
* 70 4043
* 163 1210
= 14399 6005
refl 14398
law 14401
subst 14400 70 3964 4158 14402
= 1 14399
spec 4845 4043 6055
subst 14404 14398 14362 14405 14402
subst 14375 14398 14396 14403 14406
subst 14375 14396 14377 14397 14407
subst 14375 14377 13997 14395 14408
refl 14363
law 14410
subst 14374 14362 13997 14409 14411
subst 14366 14367 14012 14372 14412
+ 14348 1
* 127 14414
+ 14364 268
= 14415 14416
spec 3801 14344 3802
spec 14417 5 14418
subst 14361 14363 14012 14413 14419
refl 14358
law 14421
subst 14360 14353 14012 14420 14422
+ 1 14355
= 14356 14424
refl 14354
law 14426
subst 14425 70 3964 4158 14427
subst 14357 14358 14018 14423 14428
spec 3801 1 3802
spec 12180 14345 14430
subst 14352 14354 14018 14429 14431
subst 14352 14018 13999 14035 14432
= 13992 268
= 13991 1
+ 14345 1
+ 14349 5
= 14437 1
+ 14344 13
+ 14348 8
+ 5 14414
= 14440 14441
* 17 3787
+ 14443 8
+ 14443 1
+ 5 14445
= 14444 14446
all 14447
spec 34 14344 1729
spec 14448 1 14449
spec 14442 5 14450
+ 14344 8
+ 14348 18
= 14453 14414
refl 14452
law 14455
subst 14454 8 13 8392 14456
+ 14349 1
+ 14348 25
= 14458 14459
+ 14443 5
+ 14461 1
= 14462 14444
all 14463
spec 23 14344 1729
spec 14464 5 14465
spec 14460 1 14466
subst 14438 14452 14439 14457 14467
subst 14438 14439 14346 14451 14468
= 13991 13
= 13990 1
* 5 14006
* 17 14009
= 14473 1
+ 5 14344
spec 6744 14344 6745
* 5 3964
+ 12165 14477
* 17 4822
+ 3784 14479
= 14480 1
+ 5 14477
+ 17 14479
= 14483 25
= 14479 1
* 64 17
spec 13041 17 13042
* 59 17
* 69 127
= 14489 3875
refl 14488
law 14491
subst 14490 59 64 3967 14492
= 1 14489
spec 84 17 14091
subst 14494 14488 14477 14495 14492
subst 14485 14488 14486 14493 14496
subst 14485 14486 14344 14487 14497
refl 14482
law 14499
subst 14484 14477 14344 14498 14500
+ 1 14479
= 14480 14502
refl 14478
law 14504
subst 14503 12165 5 12190 14505
subst 14481 14482 14475 14501 14506
spec 12197 3964 12198
subst 14474 14478 14475 14507 14508
subst 14474 14475 14345 14476 14509
= 13990 70
refl 433
law 14512
subst 14511 432 14006 14220 14513
subst 14471 14472 14345 14510 14514
refl 434
law 14516
subst 14470 433 14345 14515 14517
subst 14435 14436 14346 14469 14518
refl 435
law 14520
subst 14434 434 14346 14519 14521
subst 14343 14347 13999 14433 14522
refl 436
law 14524
subst 14342 435 13999 14523 14525
subst 13994 14324 14261 14341 14526
subst 13994 14261 14000 14323 14527
subst 13994 14000 438 14260 14528
gen 14529
gen 14530
gen 14531
mp 442 13988 14532
intro 14533
* 1664 5
* 13938 1
s 14536
= 14535 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
= 58 394
imp 14545 89
all 14546
spec 10315 208 1729
spec 250 1 1729
mp 250 14548 14549
= 128 142
imp 14551 89
all 14552
imp 14553 89
spec 6237 127 6250
+ 208 5
= 14556 17
spec 451 5 1729
+ 6 17
= 14559 1
+ 51 13
+ 183 5
= 1 14562
= 14562 1
+ 51 17
+ 14565 5
= 14566 1
+ 51 18
= 14568 246
refl 13535
law 14570
subst 14569 8 13 8392 14571
+ 14565 1
+ 51 25
= 14573 14574
spec 14044 5 14045
spec 14575 1 14576
subst 14567 13535 14561 14572 14577
= 14562 13
= 183 1
+ 5 51
spec 6744 51 6745
+ 17 51
= 1 14583
= 14583 1
s 7497
+ 17 0
s 14587
= 14588 208
refl 14586
law 14590
subst 14589 7497 5 7499 14591
addS 5 0
law 14593
subst 14585 14586 6 14592 14594
refl 14581
law 14596
subst 14584 14581 6 14595 14597
subst 14580 14581 3866 14582 14598
refl 7
law 14600
subst 14579 6 3866 14599 14601
subst 14564 14042 14561 14578 14602
subst 14563 7 14561 14603 14601
+ 246 5
spec 14044 1 14045
spec 14043 5 14606
= 14559 42
= 6 1
+ 1 51
spec 15 1 1729
spec 14 51 14611
= 1 14581
= 14581 1
s 4596
= 14586 208
add0 1
law 14617
refl 14615
law 14619
subst 14616 4596 1 14618 14620
addS 1 0
law 14622
subst 14614 14615 208 14621 14623
refl 14610
law 14625
subst 14613 14610 208 14624 14626
subst 14609 14610 246 14612 14627
refl 14556
law 14629
subst 14608 208 246 14628 14630
subst 14560 14605 14561 14607 14631
subst 14560 14561 7 14604 14632
subst 14560 7 17 1729 14633
mp 14557 14558 14634
intro 14635
mp 453 14555 14636
mp 14554 14637 1729
mp 824 14550 14638
* 1750 5
s 13909
= 14640 14641
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
* 1664 1
* 1663 1663
* 1663 14650
s 14651
= 14649 14652
imp 14653 89
all 14654
= 246 1663
imp 14656 89
all 14657
imp 14658 89
spec 376 410 1729
= 246 598
imp 14661 89
all 14662
imp 14663 89
imp 259 14664
imp 9336 14665
spec 266 183 1729
spec 14666 394 14667
mp 3335 14668 3343
mp 4738 14669 1729
mp 14659 14660 14670
* 1832 5
s 13892
= 14672 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
* 591 17
* 591 1749
* 14681 14682
+ 14683 5
* 1750 14684
= 14685 14641
imp 14686 89
all 14687
imp 14688 89
* 313 1663
* 8930 14690
+ 14691 1
spec 14678 14692 1729
* 1664 14692
* 13938 14691
s 14695
= 14694 14696
spec 14687 14691 1729
= 14685 1
* 1664 14691
+ 14700 14649
* 1750 14683
+ 14702 14640
= 14703 1
+ 14700 14652
* 1749 1749
* 1749 14706
s 14707
+ 14702 14708
= 14709 1
* 543 14691
s 14711
+ 14700 14712
* 1518 14683
s 14714
+ 14702 14715
= 14716 1
+ 1664 543
* 14718 14691
s 14719
+ 1750 1518
* 14721 14683
s 14722
* 1 14683
s 14724
= 14723 14725
= 1 13908
= 13908 1
+ 313 183
* 14729 542
s 14730
+ 591 313
* 14732 549
s 14733
= 14734 1
+ 1663 543
s 14736
= 1 14721
+ 1750 1
+ 1749 1
s 14740
= 14739 14741
spec 11 1663 1729
spec 14742 543 14743
refl 14718
law 14745
subst 14738 14718 14737 14744 14746
= 14734 208
* 14732 1
+ 601 318
= 14749 14750
+ 593 5
* 14752 1
+ 2489 59
= 14753 14754
all 14755
spec 80 313 1729
spec 14756 183 14757
spec 14751 542 14758
refl 14731
law 14760
subst 14748 14730 14736 14759 14761
subst 14735 14737 14718 14747 14762
s 5259
= 13908 14764
+ 313 17
s 14766
= 1 14732
addS 313 17
law 14769
refl 14729
law 14771
subst 14768 14729 14767 14770 14772
= 593 208
+ 591 127
= 1 14775
refl 14766
law 14777
subst 14776 14766 142 1729 14778
refl 591
law 14780
subst 14774 142 14766 14779 14781
subst 12331 14767 14729 14773 14782
refl 13938
law 14784
subst 14765 591 14729 14783 14785
subst 14728 14731 14718 14763 14786
subst 14727 13938 14718 14787 14785
refl 14720
law 14789
subst 14726 14718 13938 14788 14790
+ 14700 14711
s 14792
+ 14702 14714
s 14794
= 14795 208
= 1 14722
* 14721 1
* 1750 1
* 1518 1
+ 14799 14800
= 14798 14801
+ 1832 5
* 14803 1
* 1832 1
+ 14805 59
= 14804 14806
all 14807
spec 80 1664 1729
spec 14808 543 14809
spec 14802 14691 14810
refl 14719
law 14812
subst 14797 14719 14792 14811 14813
refl 14793
law 14815
subst 14796 14792 14719 14814 14816
addS 14700 14711
law 14818
subst 14717 14793 14720 14817 14819
subst 14717 14720 14696 14791 14820
+ 14702 208
= 14709 14822
= 1 14714
= 14714 1
* 183 8930
* 542 14690
* 14826 14827
* 549 14682
* 1 14829
= 14830 14707
* 313 14681
= 1 14832
= 14832 1
* 313 9400
* 591 3773
= 14836 601
refl 14835
law 14838
subst 14837 9400 542 1729 14839
+ 14348 4822
+ 4043 14841
+ 5 14842
= 1 14836
= 14836 1
+ 5 4043
* 3779 14846
* 3781 3776
= 14848 1
+ 14846 14841
+ 3776 1
+ 17 14061
= 14851 14852
spec 12073 4043 12074
spec 14853 14841 14854
* 51 14846
* 127 14846
+ 14856 14857
* 51 3776
* 142 3776
+ 14859 14860
= 14861 1
+ 14846 14857
+ 3776 14860
= 14864 14851
= 14860 1
+ 4822 14348
+ 1 1205
= 14029 14868
spec 15 4822 1729
spec 14869 14348 14870
* 127 4043
+ 163 14872
* 142 1210
+ 161 14874
= 14875 1
+ 4822 14872
+ 1205 14874
= 14878 14029
= 14874 1
* 5 378
* 17 789
= 14882 70
refl 14881
law 14884
subst 14883 378 1210 3852 14885
* 4822 17
spec 4939 17 4940
* 163 17
* 161 127
= 14890 3875
refl 14889
law 14892
subst 14891 163 4822 4870 14893
= 1 14890
spec 5937 17 5943
subst 14895 14889 14872 14896 14893
subst 14880 14889 14887 14894 14897
subst 14880 14887 14881 14888 14898
subst 14880 14881 14348 14886 14899
refl 14877
law 14901
subst 14879 14872 14348 14900 14902
+ 1 14874
= 14875 14904
refl 14873
law 14906
subst 14905 163 4822 4870 14907
subst 14876 14877 14867 14903 14908
* 142 25
+ 161 747
= 14910 14911
* 394 8
+ 992 752
= 14913 14914
all 14915
spec 74 127 1729
spec 14916 5 14917
spec 14912 4043 14918
subst 14866 14873 14867 14909 14919
subst 14866 14867 14841 14871 14920
refl 14863
law 14922
subst 14865 14857 14841 14921 14923
+ 1 14860
= 14861 14925
= 14859 1
* 51 4043
+ 4463 14928
+ 3841 13479
= 14930 1
+ 5 14928
+ 17 13479
= 14933 25
spec 56 4043 1729
refl 14932
law 14936
subst 14934 14928 4043 14935 14937
+ 1 13479
= 14930 14939
refl 14929
law 14941
subst 14940 4463 5 13493 14942
subst 14931 14932 14846 14938 14943
spec 13500 4043 13506
subst 14927 14929 14846 14944 14945
refl 14858
law 14947
subst 14926 14856 14846 14946 14948
subst 14862 14863 14850 14924 14949
spec 3865 14846 3872
subst 14849 14858 14850 14950 14951
subst 14849 14850 14843 14855 14952
* 3779 9400
* 3781 3773
= 14955 3863
= 3773 1
* 14565 5
= 3838 1
+ 4463 69
= 3842 1
+ 5 69
= 3846 25
refl 14962
law 14964
subst 14963 69 4043 4046 14965
= 3842 14373
refl 14960
law 14968
subst 14967 4463 5 13493 14969
subst 14961 14962 14846 14966 14970
= 13580 13583
spec 3870 17 3871
spec 14972 5 14973
subst 14959 14960 14846 14971 14974
= 3773 3964
= 313 1
spec 7960 51 7961
= 1 3808
= 3808 1
= 3817 208
add0 17
law 14982
refl 14588
law 14984
subst 14981 14587 17 14983 14985
addS 17 0
law 14987
subst 14980 14588 183 14986 14988
refl 14583
law 14990
subst 14979 14583 183 14989 14991
subst 14977 14583 14565 14978 14992
refl 9400
law 14994
subst 14976 183 14565 14993 14995
subst 14957 14958 14846 14975 14996
refl 14954
law 14998
subst 14956 9400 14846 14997 14999
* 1 3773
= 14836 15001
subst 15002 313 3779 3832 14839
subst 14845 14954 14847 15000 15003
subst 14845 14847 14843 14953 15004
subst 14844 14835 14843 15005 14839
+ 5 4822
* 14565 15007
+ 17 1205
* 3779 15009
= 15010 1
+ 4043 14348
+ 15007 15012
+ 1210 14443
+ 15009 15014
= 15015 1
+ 4822 15012
+ 5 15017
+ 1205 15014
+ 17 15019
= 15020 25
= 15019 1
+ 4043 14867
+ 1205 14443
+ 1210 15024
= 15025 14061
refl 15023
law 15027
subst 15026 14867 14841 14871 15028
+ 1205 14061
+ 1210 14029
= 15030 15031
+ 4819 8
+ 4819 1
+ 5 15034
= 15033 15035
all 15036
spec 34 4822 1729
spec 15037 4043 15038
spec 15032 14348 15039
subst 15022 15023 14842 15029 15040
refl 15018
law 15042
subst 15021 15017 14842 15041 15043
+ 15009 1
+ 17 14029
= 15045 15046
spec 12073 4822 12074
spec 15047 15012 15048
subst 15016 15018 14843 15044 15049
* 51 15007
* 17 15007
+ 15051 15052
* 51 15009
* 127 15009
+ 15054 15055
= 15056 1
+ 15007 15052
+ 15009 15055
= 15059 15045
= 15055 1
+ 69 14479
* 127 1205
+ 378 15063
= 15064 1
+ 4043 14479
+ 1210 15063
= 15067 14061
= 15063 1
* 4043 127
spec 7698 127 7699
* 378 142
= 15072 3849
refl 14489
law 15074
subst 15073 69 4043 4046 15075
= 1 15072
spec 7708 127 7709
subst 15077 14489 14479 15078 15075
subst 15069 14489 15070 15076 15079
subst 15069 15070 14348 15071 15080
refl 15066
law 15082
subst 15068 14479 14348 15081 15083
+ 1 15063
= 15064 15085
refl 15062
law 15087
subst 15086 69 4043 4046 15088
subst 15065 15066 15012 15084 15089
* 127 25
+ 378 268
= 15091 15092
spec 3801 5 3802
spec 15093 4822 15094
subst 15061 15062 15012 15090 15095
refl 15058
law 15097
subst 15060 15052 15012 15096 15098
+ 1 15055
= 15056 15100
= 15054 1
+ 4463 14152
* 51 1205
+ 3841 15104
= 15105 1
+ 5 14152
+ 17 15104
= 15108 25
spec 56 4822 1729
refl 15107
law 15111
subst 15109 14152 4822 15110 15112
+ 1 15104
= 15105 15114
refl 15103
law 15116
subst 15115 4463 5 13493 15117
subst 15106 15107 15007 15113 15118
spec 13500 4822 13506
subst 15102 15103 15007 15119 15120
refl 15053
law 15122
subst 15101 15051 15007 15121 15123
subst 15057 15058 15013 15099 15124
spec 14972 15007 14973
subst 15011 15053 15013 15125 15126
subst 15011 15013 14843 15050 15127
* 14565 8930
* 3779 14681
= 15130 13580
= 14681 1
* 3779 5
* 3781 17
= 15134 1
+ 4463 163
+ 3841 161
= 15137 1
+ 5 163
+ 17 161
= 15140 25
refl 15139
law 15142
subst 15141 163 4822 4870 15143
+ 1 161
= 15137 15145
refl 15136
law 15147
subst 15146 4463 5 13493 15148
subst 15138 15139 15007 15144 15149
spec 3865 5 3872
subst 15135 15136 15007 15150 15151
= 14681 3964
refl 8930
law 15154
subst 15153 313 3779 3832 15155
subst 15132 15133 15007 15152 15156
refl 15129
law 15158
subst 15131 8930 15007 15157 15159
* 1 14681
= 14832 15161
refl 14826
law 15163
subst 15162 183 14565 14993 15164
subst 14834 15129 15008 15160 15165
subst 14834 15008 14843 15128 15166
subst 14834 14843 14835 15006 15167
subst 14834 14835 1663 14840 15168
subst 14833 14826 1663 15169 15164
* 1749 1
= 15171 14707
= 1 14829
= 14829 1
* 542 313
* 15175 1663
* 549 591
* 15177 1749
* 1 1749
= 15178 15179
spec 5276 313 5277
refl 15176
law 15182
subst 15180 15175 1663 15181 15183
= 1 15178
* 15177 1
* 549 601
= 15186 15187
spec 5309 313 5310
spec 15188 1663 15189
subst 15185 15176 14827 15190 15183
subst 15174 15176 14650 15184 15191
refl 14827
law 15193
subst 15173 14827 14650 15192 15194
refl 14651
law 15196
subst 15172 14650 14827 15195 15197
subst 14831 1663 14826 15170 15198
* 14681 1
* 1518 15200
* 14832 5275
= 15201 15202
* 2389 59
* 598 5191
= 15204 15205
all 15206
* 11025 59
* 9636 70
= 15208 15209
all 15210
all 15211
spec 384 183 1729
spec 15212 542 15213
spec 15207 8930 15214
spec 15203 14690 15215
subst 14825 14828 14651 15199 15216
refl 14711
law 15218
subst 14824 14711 14651 15217 15219
refl 14705
law 15221
subst 14823 14651 14711 15220 15222
subst 14710 14713 14696 14821 15223
+ 14702 1
= 14703 15225
refl 14701
law 15227
subst 15226 14649 14652 1729 15228
subst 14704 14705 14696 15224 15229
+ 14683 1
* 1750 15231
+ 14702 14799
= 15232 15233
* 1832 8
+ 14672 14805
= 15235 15236
all 15237
spec 74 1664 1729
spec 15238 14691 15239
spec 15234 1 15240
subst 14699 14701 14696 15230 15241
mp 14697 14698 15242
intro 15243
mp 14689 14693 15244
intro 15245
mp 14680 1729 15246
intro 15247
gen 15248
mp 14655 14671 15249
intro 15250
dne 15251
mp 14648 1729 15252
intro 15253
gen 15254
mp 14547 14639 15255
intro 15256
dne 15257
mp 14544 1729 15258
intro 15259
gen 15260
mp 408 1729 15261
intro 15262
dne 15263
intro 15264
intro 15265
intro 15266
intro 15267
gen 15268
gen 15269
gen 15270
gen 15271
mp 431 14534 15272
intro 15273
* 789 69
= 15275 1
* 127 83
* 127 69
* 142 15278
= 15279 1
* 127 13040
* 161 163
= 1 15282
spec 5937 70 5943
refl 380
law 15285
subst 15283 380 15281 15284 15286
= 15279 747
= 15278 1
* 17 163
= 1 15290
= 15290 1
= 15290 70
refl 13040
law 15294
subst 15293 70 3964 4158 15295
subst 15292 14477 14344 14498 15296
subst 15291 13040 14344 15297 15295
* 17 64
= 14872 1
* 1 69
= 14881 59
refl 15301
law 15303
subst 15302 69 4043 4046 15304
* 3964 5
spec 6046 5 6047
* 70 5
= 14889 3964
refl 15308
law 15310
subst 15309 70 3964 4158 15311
= 1 14889
spec 4845 5 6055
subst 15313 15308 15299 15314 15311
subst 15300 15308 15306 15312 15315
subst 15300 15306 15301 15307 15316
subst 15300 15301 14344 15305 15317
= 15278 268
refl 83
law 15320
subst 15319 59 64 3967 15321
subst 15289 15299 14344 15318 15322
subst 15289 14344 13040 15298 15323
refl 15277
law 15325
subst 15288 83 13040 15324 15326
subst 15280 15281 380 15287 15327
spec 13416 59 13417
subst 15276 15277 380 15328 15329
gen 15330
gen 15331
gen 15332
gen 15333
mp 385 15274 15334
intro 15335
* 17 13995
s 15337
= 8917 15338
imp 15339 89
all 15340
imp 15341 89
s 59
* 6 15343
= 15344 371
spec 15340 15343 1729
s 64
* 208 15347
* 1 1
* 1 15349
s 15350
= 15348 15351
s 6
* 6 5
s 15354
* 15353 15355
= 15356 1
+ 15349 15350
+ 15349 15358
+ 15349 15359
+ 1 15360
+ 1 15361
+ 1 15362
+ 51 15363
+ 51 15364
* 208 208
* 208 15366
s 15367
* 6 6
* 6 15369
s 15370
= 1 15371
= 15371 1
+ 15364 51
+ 369 370
+ 369 15375
+ 369 15376
+ 5 15377
+ 5 15378
+ 5 15379
+ 51 15380
+ 15381 51
= 15382 1
+ 15363 51
+ 51 15384
+ 15380 51
+ 51 15386
= 15387 246
= 15386 1
+ 51 15362
+ 1 15390
spec 13536 15362 13538
+ 15362 51
+ 1 15393
+ 15379 51
+ 5 15395
= 15396 8
= 15395 1
+ 51 15361
+ 1 15399
spec 13536 15361 13538
+ 15361 51
+ 1 15402
+ 15378 51
+ 5 15404
= 15405 8
= 15404 1
+ 51 15360
+ 1 15408
spec 13536 15360 13538
+ 15360 51
+ 1 15411
+ 15377 51
+ 5 15413
= 15414 8
= 15413 1
+ 51 15359
+ 15349 15417
+ 369 246
+ 369 1
+ 51 15420
= 15419 15421
+ 13995 8
+ 13995 1
+ 5 15424
= 15423 15425
all 15426
spec 34 15349 1729
spec 15427 51 15428
spec 15422 15359 15429
+ 15359 51
+ 15349 15431
+ 15376 51
+ 369 15433
= 15434 15420
= 15433 1
+ 51 15358
+ 15349 15437
spec 15422 15358 15429
+ 15358 51
+ 15349 15440
+ 15375 51
+ 369 15442
= 15443 15420
= 15442 1
+ 51 15350
+ 15349 15446
spec 15422 15350 15429
+ 15350 51
+ 15349 15449
+ 370 51
+ 369 15451
= 15452 15420
+ 370 1
+ 1 370
= 15454 15455
spec 15 15350 1729
spec 15456 51 15457
refl 15450
law 15459
subst 15453 15449 15446 15458 15460
+ 15375 1
+ 369 15454
= 15462 15463
+ 13995 5
+ 15465 1
= 15466 15423
all 15467
spec 23 15349 1729
spec 15468 15350 15469
spec 15464 51 15470
subst 15445 15450 15447 15461 15471
subst 15445 15447 15437 15448 15472
refl 15441
law 15474
subst 15444 15440 15437 15473 15475
+ 15376 1
+ 369 15462
= 15477 15478
spec 15468 15358 15469
spec 15479 51 15480
subst 15436 15441 15438 15476 15481
subst 15436 15438 15417 15439 15482
refl 15432
law 15484
subst 15435 15431 15417 15483 15485
+ 15377 1
+ 369 15477
= 15487 15488
spec 15468 15359 15469
spec 15489 51 15490
subst 15416 15432 15418 15486 15491
subst 15416 15418 15408 15430 15492
refl 15412
law 15494
subst 15415 15411 15408 15493 15495
+ 15378 1
+ 5 15487
= 15497 15498
spec 22 15360 12115
spec 15499 51 15500
subst 15407 15412 15409 15496 15501
subst 15407 15409 15399 15410 15502
refl 15403
law 15504
subst 15406 15402 15399 15503 15505
+ 15379 1
+ 5 15497
= 15507 15508
spec 22 15361 12115
spec 15509 51 15510
subst 15398 15403 15400 15506 15511
subst 15398 15400 15390 15401 15512
refl 15394
law 15514
subst 15397 15393 15390 15513 15515
+ 15380 1
+ 5 15507
= 15517 15518
spec 22 15362 12115
spec 15519 51 15520
subst 15389 15394 15391 15516 15521
subst 15389 15391 15364 15392 15522
refl 15385
law 15524
subst 15388 15384 15364 15523 15525
+ 15381 1
+ 51 15517
= 15527 15528
spec 14044 15363 14045
spec 15529 51 15530
subst 15383 15385 15365 15526 15531
s 15364
= 1 15382
+ 15364 0
s 15535
+ 15381 0
s 15537
= 15538 208
add0 15364
law 15540
refl 15536
law 15542
subst 15539 15535 15364 15541 15543
addS 15364 0
law 15545
subst 15383 15536 15533 15544 15546
refl 15374
law 15548
subst 15534 15374 15533 15547 15549
= 15371 208
= 15370 1
+ 1 15349
+ 1 15553
+ 51 15554
* 246 15555
+ 5 369
+ 5 15557
+ 51 15558
* 3866 15559
= 15560 1
+ 1 15359
+ 15555 15562
+ 5 15376
+ 15559 15564
= 15565 1
+ 15554 15562
+ 51 15567
+ 15558 15564
+ 51 15569
= 15570 246
= 15569 1
+ 15553 15562
+ 1 15573
+ 15557 15564
+ 5 15575
= 15576 8
= 15575 1
+ 15349 15562
+ 1 15579
+ 369 15564
+ 5 15581
= 15582 8
+ 369 8
+ 5 15420
= 15584 15585
spec 15427 1 15428
spec 15586 15359 15587
refl 15580
law 15589
subst 15583 15579 15361 15588 15590
+ 15557 1
= 15592 15585
spec 22 15349 12115
spec 15593 15562 15594
subst 15578 15580 15362 15591 15595
refl 15574
law 15597
subst 15577 15573 15362 15596 15598
+ 15558 1
+ 5 15592
= 15600 15601
spec 22 15553 12115
spec 15602 15562 15603
subst 15572 15574 15363 15599 15604
refl 15568
law 15606
subst 15571 15567 15363 15605 15607
+ 15559 1
+ 51 15600
= 15609 15610
spec 14044 15554 14045
spec 15611 15562 15612
subst 15566 15568 15364 15608 15613
* 51 15555
* 1 15555
+ 15615 15616
* 51 15559
* 5 15559
+ 15618 15619
= 15620 1
+ 15555 15616
+ 15559 15619
= 15623 15609
= 15619 1
* 1 15554
+ 52 15626
* 5 15558
+ 12165 15628
= 15629 1
+ 1 15626
+ 5 15628
= 15632 8
= 15628 1
* 1 15553
+ 15349 15635
* 5 15557
+ 369 15637
= 15638 15420
* 5 8
+ 369 59
= 15640 15641
spec 73 1 12218
spec 15642 15349 15643
refl 15636
law 15645
subst 15639 15635 15358 15644 15646
spec 15642 15553 15643
subst 15634 15636 15359 15647 15648
refl 15631
law 15650
subst 15633 15626 15359 15649 15651
+ 1 15628
= 15629 15653
refl 15627
law 15655
subst 15654 52 1 12226 15656
subst 15630 15631 15562 15652 15657
spec 12233 15554 12234
subst 15625 15627 15562 15658 15659
refl 15622
law 15661
subst 15624 15616 15562 15660 15662
+ 1 15619
= 15620 15664
= 15618 1
* 51 15554
+ 14149 15667
* 51 15558
+ 14149 15669
= 15670 1
+ 51 15667
+ 51 15669
= 15673 246
= 15669 1
* 51 15553
+ 55 15676
* 51 15557
+ 4463 15678
= 15679 1
+ 1 15676
+ 5 15678
= 15682 8
= 15678 1
* 51 15349
+ 55 15685
* 51 369
+ 4463 15687
= 15688 1
+ 1 15685
+ 5 15687
= 15691 8
spec 56 15349 1729
refl 15690
law 15694
subst 15692 15685 15349 15693 15695
+ 1 15687
= 15688 15697
refl 15686
law 15699
subst 15698 55 1 12687 15700
subst 15689 15690 15553 15696 15701
spec 13504 1 13505
spec 13503 15349 15703
subst 15684 15686 15553 15702 15704
refl 15681
law 15706
subst 15683 15676 15553 15705 15707
+ 1 15678
= 15679 15709
refl 15677
law 15711
subst 15710 55 1 12687 15712
subst 15680 15681 15554 15708 15713
spec 13503 15553 15703
subst 15675 15677 15554 15714 15715
refl 15672
law 15717
subst 15674 15667 15554 15716 15718
+ 1 15669
= 15670 15720
refl 15668
law 15722
subst 15721 14149 51 14164 15723
subst 15671 15672 15555 15719 15724
spec 14171 15554 14172
subst 15666 15668 15555 15725 15726
refl 15617
law 15728
subst 15665 15615 15555 15727 15729
subst 15621 15622 15563 15663 15730
spec 3870 1 3871
spec 3869 15555 15732
subst 15561 15617 15563 15731 15733
subst 15561 15563 15364 15614 15734
* 246 15366
* 3866 15369
= 15737 3867
= 15369 1
* 246 246
* 3866 3866
= 15741 1
+ 246 15553
spec 14043 15553 14606
* 1 246
+ 14169 15745
* 51 3866
* 5 3866
+ 15747 15748
= 15749 1
+ 246 15745
+ 3866 15748
= 15752 14042
= 15748 1
+ 52 15349
+ 12165 369
+ 1 369
= 15756 15757
refl 15755
law 15759
subst 15758 52 1 12226 15760
spec 12233 1 12234
subst 15754 15755 15553 15761 15762
refl 15751
law 15764
subst 15753 15745 15553 15763 15765
+ 1 15748
= 15749 15767
= 15747 1
+ 14149 4463
= 15770 1
+ 51 55
+ 51 4463
= 15773 246
refl 15772
law 15775
subst 15774 55 1 12687 15776
+ 1 4463
= 15770 15778
refl 14170
law 15780
subst 15779 14149 51 14164 15781
subst 15771 15772 246 15777 15782
spec 14171 1 14172
subst 15769 14170 246 15783 15784
refl 15746
law 15786
subst 15768 14169 246 15785 15787
subst 15750 15751 15743 15766 15788
spec 3869 246 15732
subst 15742 15746 15743 15789 15790
subst 15742 15743 15555 15744 15791
* 246 208
* 3866 6
= 15794 3867
refl 15793
law 15796
subst 15795 208 246 14628 15797
* 1 6
= 15369 15799
refl 15366
law 15801
subst 15800 208 246 14628 15802
subst 15739 15793 15740 15798 15803
subst 15739 15740 15555 15792 15804
refl 15736
law 15806
subst 15738 15366 15555 15805 15807
* 1 15369
= 15370 15809
refl 15367
law 15811
subst 15810 208 246 14628 15812
subst 15552 15736 15556 15808 15813
subst 15552 15556 15364 15735 15814
refl 15368
law 15816
subst 15551 15367 15364 15815 15817
subst 15373 15533 15374 15550 15818
subst 15373 15374 15365 15532 15819
subst 15372 15368 15365 15820 15817
+ 51 246
+ 51 15553
* 15822 15823
+ 51 3866
+ 51 15557
* 15825 15826
= 15827 1
+ 1 15562
+ 51 15829
+ 15823 15830
+ 5 15564
+ 51 15832
+ 15826 15833
= 15834 1
+ 15553 15830
+ 51 15836
+ 15557 15833
+ 51 15838
= 15839 246
= 15838 1
+ 15349 15830
+ 1 15842
+ 369 15833
+ 5 15844
= 15845 8
= 15844 1
+ 15349 15829
+ 51 15848
+ 369 15832
+ 51 15850
= 15851 246
= 15850 1
spec 15586 15562 15587
subst 15853 15580 15362 15591 15854
refl 15849
law 15856
subst 15852 15848 15362 15855 15857
spec 15422 15829 15429
subst 15847 15849 15390 15858 15859
refl 15843
law 15861
subst 15846 15842 15390 15860 15862
spec 15593 15830 15594
subst 15841 15843 15391 15863 15864
subst 15841 15391 15364 15392 15865
refl 15837
law 15867
subst 15840 15836 15364 15866 15868
+ 15826 1
+ 51 15592
= 15870 15871
spec 14044 15553 14045
spec 15872 15830 15873
subst 15835 15837 15365 15869 15874
* 51 15823
* 246 15823
+ 15876 15877
* 51 15826
* 3866 15826
+ 15879 15880
= 15881 1
+ 15823 15877
+ 15826 15880
= 15884 15870
= 15880 1
+ 1 15358
+ 15823 15887
+ 5 15375
+ 15826 15889
= 15890 1
+ 15553 15887
+ 51 15892
+ 15557 15889
+ 51 15894
= 15895 246
= 15894 1
+ 15349 15887
+ 1 15898
+ 369 15889
+ 5 15900
= 15901 8
spec 15586 15358 15587
refl 15899
law 15904
subst 15902 15898 15562 15903 15905
spec 15593 15887 15594
subst 15897 15899 15829 15906 15907
refl 15893
law 15909
subst 15896 15892 15829 15908 15910
spec 15872 15887 15873
subst 15891 15893 15830 15911 15912
* 1 15823
+ 15876 15914
* 5 15826
+ 15879 15916
= 15917 1
+ 15823 15914
+ 15826 15916
= 15920 15870
= 15916 1
+ 52 15635
+ 12165 15637
= 15924 1
+ 1 15635
+ 5 15637
= 15927 8
refl 15926
law 15929
subst 15928 15635 15358 15644 15930
+ 1 15637
= 15924 15932
refl 15923
law 15934
subst 15933 52 1 12226 15935
subst 15925 15926 15887 15931 15936
spec 12233 15553 12234
subst 15922 15923 15887 15937 15938
refl 15919
law 15940
subst 15921 15914 15887 15939 15941
+ 1 15916
= 15917 15943
= 15879 1
+ 14149 15676
+ 14149 15678
= 15947 1
+ 51 15676
+ 51 15678
= 15950 246
refl 15949
law 15952
subst 15951 15676 15553 15705 15953
= 15947 15709
refl 15946
law 15956
subst 15955 14149 51 14164 15957
subst 15948 15949 15823 15954 15958
spec 14171 15553 14172
subst 15945 15946 15823 15959 15960
refl 15915
law 15962
subst 15944 15876 15823 15961 15963
subst 15918 15919 15888 15942 15964
spec 3869 15823 15732
subst 15886 15915 15888 15965 15966
subst 15886 15888 15830 15913 15967
refl 15883
law 15969
subst 15885 15877 15830 15968 15970
+ 1 15880
= 15881 15972
refl 15878
law 15974
subst 15973 15876 15823 15961 15975
subst 15882 15883 15831 15971 15976
* 15825 1
+ 55 3867
= 15978 15979
spec 3870 246 3871
spec 15980 15823 15981
subst 15828 15878 15831 15977 15982
subst 15828 15831 15365 15875 15983
* 208 1
s 15985
* 15822 15986
* 15825 15355
= 15988 15978
= 15355 1
+ 15553 51
+ 15557 51
= 15992 1
+ 51 15349
+ 1 15994
spec 13536 15349 13538
+ 15349 51
+ 1 15997
+ 369 51
+ 5 15999
= 16000 8
= 15420 15757
spec 15 15349 1729
spec 16002 51 16003
refl 15998
law 16005
subst 16001 15997 15994 16004 16006
spec 15593 51 15594
subst 15993 15998 15995 16007 16008
subst 15993 15995 15823 15996 16009
s 15553
= 1 15992
+ 15553 0
s 16013
+ 15557 0
s 16015
= 16016 208
add0 15553
law 16018
refl 16014
law 16020
subst 16017 16013 15553 16019 16021
addS 15553 0
law 16023
subst 15993 16014 16011 16022 16024
refl 15991
law 16026
subst 16012 15991 16011 16025 16027
= 15355 208
= 15354 1
* 246 1
* 3866 5
= 16032 1
+ 55 15349
+ 4463 369
= 16035 15757
refl 16034
law 16037
subst 16036 55 1 12687 16038
spec 3869 1 15732
subst 16033 16034 15553 16039 16040
= 15354 64
refl 15985
law 16043
subst 16042 208 246 14628 16044
subst 16030 16031 15553 16041 16045
refl 15986
law 16047
subst 16029 15985 15553 16046 16048
subst 15990 16011 15991 16028 16049
subst 15990 15991 15823 16010 16050
refl 15987
law 16052
subst 15989 15986 15823 16051 16053
* 1 15355
= 15356 16055
s 208
= 15353 1
+ 246 51
+ 3866 51
= 16060 1
+ 51 14610
+ 51 14581
= 16063 246
refl 16062
law 16065
subst 16064 14610 246 14612 16066
spec 14043 51 14606
subst 16061 16062 15822 16067 16068
s 246
= 1 16060
+ 246 0
s 16072
+ 3866 0
s 16074
= 16075 208
add0 246
law 16077
refl 16073
law 16079
subst 16076 16072 246 16078 16080
addS 246 0
law 16082
subst 16061 16073 16070 16081 16083
refl 16059
law 16085
subst 16071 16059 16070 16084 16086
= 15353 208
refl 16057
law 16089
subst 16088 208 246 14628 16090
subst 16058 16070 16059 16087 16091
subst 16058 16059 15822 16069 16092
* 16057 15986
refl 16094
law 16095
subst 16056 16057 15822 16093 16096
subst 15357 15987 15824 16054 16097
subst 15357 15824 15365 15984 16098
subst 15357 15365 15368 15821 16099
subst 15352 208 5 8912 16100
mp 15345 15346 16101
intro 16102
mp 15342 1729 16103
intro 16104
gen 16105
mp 211 8905 16106
intro 16107
dne 16108
intro 16109
gen 16110
mp 377 15336 16111
intro 16112
spec 213 1 1729
mp 207 16114 7115
intro 16115
gen 16116
mp 368 16113 16117
intro 16118
imp 346 89
all 16120
= 10842 17
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 646 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
* 208 5
spec 330 16132 1729
spec 16131 17 16133
imp 654 89
all 16135
imp 16136 89
spec 16135 1 1729
imp 10849 654
* 411 1
+ 16140 5
= 16141 542
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 9810 16146
imp 16147 89
imp 16148 10201
all 16149
= 339 549
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 337 16155
imp 16156 89
= 549 348
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 337 16162
imp 16163 89
imp 16157 16164
all 16165
all 16166
spec 359 127 1729
spec 16167 17 16168
spec 16150 5 16169
spec 16139 1 16170
mp 346 16171 1729
mp 355 16138 16172
intro 16173
mp 16137 1729 16174
intro 16175
gen 16176
mp 16121 16134 16177
intro 16178
dne 16179
gen 16180
gen 16181
gen 16182
mp 366 16119 16183
intro 16184
mp 345 1729 10976
intro 16186
dne 16187
mp 337 1729 16188
mp 343 1729 1729
intro 16190
intro 16191
mp 345 1729 16192
intro 16193
dne 16194
spec 494 1 1729
= 1 10989
subst 16197 339 142 1729 10997
subst 9383 339 348 10998 16198
mp 349 16196 16199
intro 16200
mp 496 1729 16201
intro 16202
gen 16203
mp 342 16195 16204
intro 16205
dne 16206
mp 352 16189 16207
intro 16208
intro 16209
gen 16210
gen 16211
gen 16212
gen 16213
mp 360 16185 16214
intro 16215
= 319 183
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 317 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 329 16226
all 16227
= 8918 0
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
imp 8916 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
ind 329
+ 58 0
= 16240 0
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 250 16245
imp 16246 89
spec 16236 0 1729
mp 250 1729 14549
* 208 0
+ 16250 0
= 16251 0
spec 16242 0 1729
* 6 0
+ 16254 0
= 16255 1
mul0 208
law 16257
add0 16250
law 16259
subst 16256 16250 0 16258 16260
mp 16252 16253 16261
intro 16262
mp 16244 16249 16263
intro 16264
mp 16247 16248 16265
intro 16266
mp 16238 16239 16267
+ 601 5
= 16269 313
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 3659 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
mp 323 1729 1729
intro 16280
intro 16281
mp 325 1729 16282
intro 16283
dne 16284
+ 2489 5
= 16286 591
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 8945 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
= 6 313
imp 16297 89
+ 2242 1
= 16299 591
imp 16300 89
all 16301
imp 16302 89
+ 601 183
= 16304 313
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 16303 16309
imp 16310 89
spec 16294 6 1729
imp 14580 89
+ 1533 1
= 16314 5
imp 16315 89
all 16316
imp 16317 89
imp 16313 16318
imp 6245 16319
spec 225 6 1729
spec 16320 313 16321
mp 10169 16322 1729
mp 16298 16323 1729
mp 16303 1729 16324
+ 318 6
= 16326 183
spec 16306 1 1729
+ 598 183
= 16329 1
s 319
s 11019
= 16332 208
refl 16331
law 16334
subst 16333 319 17 1729 16335
addS 318 5
law 16337
subst 16330 16331 183 16336 16338
mp 16327 16328 16339
intro 16340
mp 16308 16325 16341
intro 16342
mp 16311 16312 16343
intro 16344
mp 16296 1729 16345
intro 16346
+ 601 0
= 16348 313
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 9336 16353
imp 16354 89
spec 16294 0 1729
spec 250 127 1729
mp 9336 1729 16357
* 313 208
+ 16359 0
= 16360 183
spec 16350 208 1729
+ 11441 0
= 16363 1
+ 318 313
= 11285 1
+ 64 1
+ 64 183
= 16367 16368
= 1 183
refl 6
law 16371
subst 16370 6 313 1729 16372
refl 313
law 16374
subst 1468 313 6 16373 16375
+ 58 6
refl 16377
law 16378
subst 16369 6 313 16376 16379
subst 16366 16326 183 16339 16380
mulS 313 1
law 16382
add0 16359
law 16384
subst 16364 16359 16365 16383 16385
subst 16364 16365 183 16381 16386
mp 16361 16362 16387
intro 16388
mp 16352 16358 16389
intro 16390
mp 16355 16356 16391
intro 16392
mp 16296 1729 16393
intro 16394
mp 16298 16347 16395
intro 16396
dne 16397
mp 16296 1729 16398
intro 16399
gen 16400
mp 322 16285 16401
intro 16402
dne 16403
intro 16404
mp 325 1729 11175
intro 16406
dne 16407
mp 317 16405 16408
mp 16279 1729 16409
intro 16410
gen 16411
mp 328 1729 16412
intro 16413
dne 16414
intro 16415
gen 16416
mp 16228 16268 16417
gen 16418
mp 331 16216 16419
intro 16420
= 8 313
imp 16422 89
all 16423
imp 16424 89
imp 16425 298
imp 259 16426
all 16427
imp 16428 302
imp 16429 89
imp 16430 89
imp 259 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 310 16436
all 16437
imp 884 298
imp 259 16439
all 16440
imp 16441 215
imp 16442 89
imp 16443 89
imp 259 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
ind 310
= 59 183
imp 16451 89
all 16452
imp 16453 89
imp 884 16454
imp 259 16455
all 16456
imp 117 89
imp 16457 16458
imp 16459 89
imp 16460 89
imp 250 16461
imp 16462 89
spec 16447 208 1729
spec 2298 1 2299
spec 2297 0 16465
mp 259 16466 1729
mp 884 16467 1729
mp 1228 2293 16468
intro 16469
dne 16470
intro 16471
intro 16472
gen 16473
mp 16457 1729 16474
mp 117 16475 10824
intro 16476
mp 16460 16249 16477
intro 16478
mp 16463 16464 16479
intro 16480
mp 16449 16450 16481
imp 259 1488
all 16483
imp 665 89
imp 16484 16485
imp 16486 89
imp 16487 89
imp 259 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
= 246 1564
imp 16494 89
all 16495
imp 16496 89
= 59 1475
imp 16498 89
all 16499
imp 16500 89
imp 16425 16501
imp 259 16502
all 16503
= 128 1564
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 16504 16509
imp 16510 89
imp 16511 89
imp 16497 16512
imp 16513 89
spec 16491 15799 1729
spec 266 1 1729
spec 265 6 16516
mp 259 16517 1729
spec 250 5 1729
mp 8865 16518 16519
mp 16497 1729 16520
imp 16370 89
spec 4059 183 4060
imp 259 1456
spec 16524 1 1729
mp 259 16525 1729
spec 281 17 3660
spec 224 183 3662
mp 16425 16528 1729
mp 16522 16529 1729
mp 317 16527 16530
mp 294 16526 16531
mp 298 16523 16532
mp 16501 1729 16533
intro 16534
= 64 1564
spec 16499 5 1729
= 3964 1475
subst 1391 1 183 1729 2798
* 1 313
= 318 16540
spec 66 183 1729
spec 16541 5 16542
subst 16538 183 1 16539 16543
mp 16536 16537 16544
intro 16545
mp 16501 1729 16546
intro 16547
mp 16522 16535 16548
intro 16549
dne 16550
intro 16551
intro 16552
gen 16553
mp 16504 1729 16554
= 8 1564
imp 16556 89
all 16557
imp 16558 89
spec 2437 1 2438
spec 3461 15799 16560
mp 136 16561 1729
spec 289 1 1729
spec 288 6 16563
mp 8865 16564 16519
mp 16559 16562 16565
mp 16508 16555 16566
intro 16567
mp 16511 16521 16568
intro 16569
mp 16514 16515 16570
intro 16571
intro 16572
mp 136 1729 1729
intro 16574
intro 16575
mp 303 1729 16576
intro 16577
dne 16578
mp 136 16573 16579
intro 16580
mp 301 1729 1729
intro 16582
intro 16583
mp 303 1729 16584
intro 16585
dne 16586
mp 301 16581 16587
intro 16588
mp 304 1729 1729
intro 16590
intro 16591
mp 306 1729 16592
intro 16593
dne 16594
mp 304 16589 16595
intro 16596
mp 306 1729 10135
intro 16598
dne 16599
mp 259 16597 16600
intro 16601
mp 307 16602 1729
mp 16493 1729 16603
intro 16604
gen 16605
mp 309 1729 16606
intro 16607
dne 16608
intro 16609
gen 16610
mp 16438 16482 16611
gen 16612
mp 312 16421 16613
intro 16614
+ 3784 1
= 16616 69
imp 16617 89
all 16618
imp 16619 89
= 25 3784
imp 16621 89
all 16622
imp 16623 89
= 128 3786
imp 16625 89
all 16626
imp 16627 89
+ 3786 1
= 16629 5
imp 16630 89
all 16631
imp 16632 89
imp 16633 136
imp 16628 16634
spec 3462 12165 3463
spec 16635 59 16636
= 5 12165
spec 11550 12165 11551
= 1 3784
refl 12165
law 16641
subst 16640 12165 5 12190 16642
mp 16638 16639 16643
mp 16624 16637 16644
= 16629 163
imp 16646 89
all 16647
imp 16648 89
imp 259 16649
imp 2210 16650
= 162 799
imp 16652 89
all 16653
imp 16654 89
imp 123 16655
imp 2214 16656
all 16657
= 6672 163
imp 16659 89
all 16660
imp 16661 89
imp 123 16662
imp 9378 16663
all 16664
all 16665
spec 172 5 1729
spec 16666 5 16667
spec 16658 51 16668
spec 16651 1 16669
mp 6136 16670 6154
mp 259 16671 1729
mp 16620 16645 16672
intro 16673
gen 16674
gen 16675
mp 290 16615 16676
intro 16677
+ 14583 1
= 16679 14581
imp 16680 89
all 16681
imp 16682 89
= 8426 18
imp 16684 89
all 16685
imp 16686 89
imp 16687 3459
all 16688
spec 181 5 1729
spec 16689 1 16690
spec 179 51 16691
= 184 14581
imp 16693 89
all 16694
imp 16695 89
= 16679 183
imp 16697 89
all 16698
imp 16699 89
+ 3808 1
= 16701 313
imp 16702 89
all 16703
imp 16704 89
= 16701 5
imp 16706 89
all 16707
imp 16708 89
imp 6245 16709
imp 16705 16710
+ 3813 1
= 16712 17
imp 16713 89
all 16714
imp 16715 89
= 16712 5
imp 16717 89
all 16718
imp 16719 89
imp 123 16720
imp 16716 16721
all 16722
spec 140 14581 1729
spec 16723 6 16724
spec 16711 14610 16725
= 14581 6
imp 14585 16709
spec 125 14581 1729
spec 16728 6 16729
subst 16370 6 3866 14599 16372
subst 14585 3866 6 16731 14582
mp 16727 16730 16732
mp 16700 16726 16733
= 7 14581
imp 16735 89
all 16736
imp 16737 89
imp 201 6245
imp 9391 16739
spec 10231 208 10232
spec 16740 14610 16741
mp 188 16742 1729
= 208 14610
imp 14609 201
spec 125 208 1729
spec 16745 14610 16746
subst 14613 14610 246 14612 14626
subst 14609 246 14610 16748 14628
mp 16744 16747 16749
mp 16738 16743 16750
mp 16696 16734 16751
mp 16683 16692 16752
intro 16753
gen 16754
gen 16755
mp 283 16678 16756
intro 16757
= 747 378
imp 16759 89
all 16760
imp 16761 89
* 127 64
= 16763 69
spec 16760 64 1729
* 142 4043
= 16766 1
* 268 5
* 799 17
= 16769 3964
refl 16768
law 16771
subst 16770 268 17 1729 16772
= 1 16769
spec 5204 5 6030
subst 16774 16768 16763 16775 16772
subst 16767 16768 69 16773 16776
mp 16764 16765 16777
intro 16778
mp 16762 1729 16779
intro 16780
gen 16781
mp 271 1729 16782
intro 16783
dne 16784
intro 16785
gen 16786
gen 16787
gen 16788
mp 280 16758 16789
intro 16790
+ 14149 1
= 16792 69
imp 16793 89
all 16794
imp 16795 89
= 246 14149
imp 16797 89
all 16798
imp 16799 89
= 16792 5
imp 16801 89
all 16802
imp 16803 89
imp 16804 259
imp 16800 16805
spec 2298 14149 2299
spec 16806 59 16807
= 51 14149
imp 4191 259
spec 125 51 1729
spec 16810 14149 16811
= 1 14149
refl 14149
law 16814
subst 16813 14149 51 14164 16815
mp 16809 16812 16816
mp 16800 16808 16817
= 16792 163
imp 16819 89
all 16820
imp 16821 89
imp 259 16822
imp 523 16823
= 4556 799
imp 16825 89
all 16826
imp 16827 89
imp 123 16828
imp 389 16829
all 16830
spec 11756 5 11757
spec 16831 51 16832
spec 16824 1 16833
mp 255 16834 1729
mp 259 16835 1729
mp 16796 16818 16836
intro 16837
intro 16838
gen 16839
gen 16840
mp 267 16791 16841
intro 16842
gen 8873
mp 251 16843 16844
intro 16845
imp 132 89
= 236 235
= 235 4664
imp 16849 6294
imp 14554 16850
= 4664 236
imp 16852 805
imp 3459 16853
all 16854
spec 241 5 1729
spec 16855 17 16856
spec 16851 1 16857
imp 16485 393
spec 221 17 1729
spec 16859 5 16860
mp 16847 16861 1729
mp 405 16858 16862
* 127 6
= 1 16864
refl 235
law 16866
subst 16865 235 236 1729 16867
mp 16848 16863 16868
subst 925 5 17 16869 2866
mp 37 1729 16870
intro 16871
= 4664 235
imp 16873 9244
imp 147 16874
= 5147 236
imp 16876 6886
imp 2430 16877
all 16878
spec 241 17 1729
spec 16879 5 16880
spec 16875 1 16881
mp 132 16882 1729
mp 237 16883 1729
mp 37 1729 16884
intro 16885
mp 16847 16872 16886
intro 16887
dne 16888
intro 16889
gen 16890
gen 16891
gen 16892
mp 245 16846 16893
intro 16894
= 15799 0
= 142 143
= 1 3818
refl 3816
law 16899
subst 16898 3816 127 3822 16900
subst 16897 0 1 4280 16901
subst 2462 128 17 1729 16902
intro 16903
= 16367 0
= 5563 0
imp 16906 206
spec 233 64 1729
spec 16907 1 16908
+ 4043 5
= 16910 1
mulS 1 5
law 16912
refl 15799
law 16914
subst 1565 15799 16367 16913 16915
subst 16911 15799 0 1729 16916
mp 16905 16909 16917
mp 206 16904 16918
intro 16919
+ 16864 15799
+ 16864 0
= 16921 16922
+ 1 1564
= 16924 4596
= 1564 0
imp 16925 16926
+ 1 1475
= 16928 13
= 1475 5
imp 16929 16930
all 16931
spec 46 15799 1729
spec 16932 0 16933
spec 16927 16864 16934
* 142 183
+ 16936 1564
= 16937 1
* 128 6
* 8302 183
= 16940 1
* 17 6
* 127 183
= 16943 1
+ 16936 0
= 1 16945
add0 16864
law 16947
refl 16922
law 16949
subst 16946 16922 16864 16948 16950
= 1 16936
refl 16864
law 16953
subst 16952 16864 16942 1729 16954
subst 16944 16864 16922 16951 16955
= 16940 2806
refl 16939
law 16958
subst 16957 128 17 1729 16959
subst 16941 16942 16922 16956 16960
+ 4822 127
+ 64 16962
+ 1 16963
= 1 16940
* 7959 3866
+ 5 142
* 16967 14565
= 16968 1
+ 1 64
+ 16970 16962
+ 14846 1
+ 5 5563
= 16972 16973
spec 22 64 12115
spec 16974 16962 16975
* 1 3866
* 127 3866
+ 16977 16978
* 5 14565
* 142 14565
+ 16980 16981
= 16982 1
+ 16970 16978
+ 14846 16981
= 16985 16972
= 16981 1
+ 127 4822
spec 3810 4822 3811
+ 3786 163
+ 4103 161
= 16991 1
+ 127 163
+ 142 161
= 16994 143
refl 16993
law 16996
subst 16995 163 4822 4870 16997
= 16991 15145
spec 53 127 1729
refl 16990
law 17001
subst 16999 3786 127 17000 17002
subst 16992 16993 16988 16998 17003
* 142 246
+ 4103 747
= 17005 17006
spec 14916 51 14917
spec 17007 5 17008
subst 16987 16990 16988 17004 17009
subst 16987 16988 16962 16989 17010
refl 16984
law 17012
subst 16986 16978 16962 17011 17013
+ 1 16981
= 16982 17015
= 16980 1
+ 52 64
+ 12165 4043
+ 1 4043
= 17019 17020
refl 17018
law 17022
subst 17021 52 1 12226 17023
spec 12233 5 12234
subst 17017 17018 16970 17024 17025
refl 16979
law 17027
subst 17016 16977 16970 17026 17028
subst 16983 16984 16971 17014 17029
* 16967 1
+ 59 747
= 17031 17032
spec 79 127 12244
spec 17033 3866 17034
subst 16969 16979 16971 17030 17035
subst 16969 16971 16964 16976 17036
* 7959 6
* 16967 183
= 17039 17031
refl 17038
law 17041
subst 17040 6 3866 14599 17042
spec 3810 1 3811
subst 16957 128 7959 17044 16959
subst 16941 17038 16966 17043 17045
subst 16941 16966 16964 17037 17046
subst 16965 16939 16964 17047 16959
+ 16962 16970
+ 1205 142
+ 17050 14846
= 17051 1
+ 64 127
+ 1 17053
+ 4822 17054
+ 4043 142
+ 5 17056
+ 1205 17057
= 17058 1
+ 4822 17053
+ 1 17060
+ 1205 17056
+ 5 17062
= 17063 8
+ 1205 5563
+ 4043 14029
= 17065 17066
spec 15037 64 15038
spec 17067 127 17068
refl 17061
law 17070
subst 17064 17060 16963 17069 17071
spec 15037 1 15038
spec 14031 17053 17073
subst 17059 17061 16964 17072 17074
+ 127 16970
+ 4822 17076
+ 142 14846
+ 1205 17078
= 17079 14029
= 17078 1
+ 127 64
+ 1 17082
+ 142 4043
+ 5 17084
= 17085 8
spec 3810 64 3811
refl 17083
law 17088
subst 17086 17082 17053 17087 17089
spec 12570 64 12571
subst 17081 17083 17054 17090 17091
refl 17077
law 17093
subst 17080 17076 17054 17092 17094
+ 17050 1
+ 1205 143
= 17096 17097
+ 4819 5
+ 17099 1
= 17100 15033
all 17101
spec 23 4822 1729
spec 17102 127 17103
spec 17098 16970 17104
subst 17052 17077 17055 17095 17105
subst 17052 17055 16964 17075 17106
+ 16962 15799
+ 17050 1564
= 17109 17096
= 1564 1
= 1564 59
subst 17112 6 3866 14599 16915
subst 17111 16977 16970 17026 17113
refl 17108
law 17115
subst 17110 15799 16970 17114 17116
= 16937 16924
= 16936 1
= 16936 747
subst 17120 6 3866 14599 16954
subst 17119 16978 16962 17011 17121
refl 16921
law 17123
subst 17118 16864 16962 17122 17124
subst 16938 17108 17049 17117 17125
subst 16938 17049 16964 17107 17126
subst 16938 16964 16939 17048 17127
subst 16938 16939 16922 16961 17128
mp 16923 16935 17129
mp 16896 16920 17130
mp 9244 1729 17131
intro 17132
gen 17133
mp 131 1729 17134
intro 17135
dne 17136
intro 17137
intro 17138
gen 17139
gen 17140
gen 17141
mp 242 16895 17142
intro 17143
+ 5 208
= 17145 0
= 208 0
imp 17146 17147
imp 232 17148
all 17149
= 4596 0
imp 17151 1223
ind 232
mp 17152 17153 7108
= 9 0
nz 8
law 17156
s 18
= 17158 1
+ 17 6
= 1 17160
addS 5 1
law 17162
refl 17145
law 17164
subst 17161 17145 9 17163 17165
subst 17159 17145 0 1729 17166
mp 17155 17157 17167
intro 17168
dne 17169
intro 17170
intro 17171
gen 17172
mp 17150 17154 17173
gen 17174
mp 234 17144 17175
intro 17176
spec 10231 1 10232
spec 6247 5 17178
spec 10569 1 10570
mp 123 17180 1729
mp 202 17181 1729
mp 201 17179 17182
mp 219 17183 1729
mp 10217 10218 17184
intro 17185
dne 17186
intro 17187
intro 17188
gen 17189
gen 17190
mp 230 17177 17191
intro 17192
mp 207 16114 1729
= 592 127
imp 17195 89
all 17196
imp 17197 89
spec 17196 1 1729
+ 591 5
= 17200 1
= 1 148
refl 150
law 17203
subst 17202 150 17 1729 17204
subst 906 17 150 17205 8413
= 17200 143
+ 51 7959
+ 127 208
+ 142 6
= 1 17210
= 17210 1
+ 127 246
+ 142 3866
= 17214 1
+ 51 128
+ 51 8302
= 17217 246
refl 17216
law 17219
subst 17218 128 7959 17044 17220
+ 142 246
+ 51 143
= 17222 17223
spec 12560 51 12561
spec 17224 1 17225
subst 17215 17216 17208 17221 17226
= 17210 143
refl 17209
law 17229
subst 17228 208 246 14628 17230
subst 17212 17213 17208 17227 17231
subst 17211 17209 17208 17232 17230
+ 3779 1
+ 3781 5
= 17235 1
+ 3781 1
= 17237 17223
spec 14044 127 14045
spec 17238 1 17239
subst 17236 17216 17208 17221 17240
= 17200 13
refl 695
law 17243
subst 17242 313 3779 3832 17244
subst 17201 17234 17208 17241 17245
subst 17201 17208 17209 17233 17246
subst 17207 208 5 8912 17247
subst 17201 150 17 17206 17248
mp 6238 17199 17249
intro 17250
mp 17198 1729 17251
intro 17252
gen 17253
mp 211 17194 17254
intro 17255
dne 17256
mp 6241 1729 17257
intro 17258
= 127 128
= 1 3816
refl 14587
law 17262
subst 17261 14587 17 14983 17263
subst 17260 0 1 4280 17264
subst 6869 25 5 1729 17265
mp 37 1729 17266
intro 17267
dne 17268
mp 6241 1729 17269
intro 17270
mp 207 17259 17271
intro 17272
dne 17273
mp 6241 1729 17274
intro 17275
gen 17276
mp 122 1729 17277
intro 17278
dne 17279
intro 17280
intro 17281
gen 17282
gen 17283
mp 226 17193 17284
intro 17285
imp 201 89
= 8 183
imp 17288 89
all 17289
imp 17290 89
imp 17287 17291
all 17292
imp 221 17293
all 17294
imp 112 89
imp 17296 884
all 17297
ind 221
mp 112 1729 4345
intro 17300
dne 17301
intro 17302
gen 17303
mp 17298 17299 17304
spec 190 1 1729
spec 189 17 17306
spec 16859 1 1729
imp 665 9358
spec 190 17 1729
spec 17309 1 17310
mp 136 17311 1729
subst 2424 208 5 8912 17312
mp 6241 1729 17313
intro 17314
mp 302 17308 17315
mp 294 17307 17316
subst 1486 208 5 8912 17317
mp 6163 1729 17318
intro 17319
gen 17320
mp 211 17194 17321
intro 17322
dne 17323
mp 17291 1729 17324
intro 17325
spec 112 6 1729
subst 16425 0 1 4280 17327
mp 17291 1729 17328
intro 17329
mp 207 17326 17330
intro 17331
dne 17332
intro 17333
gen 17334
intro 17335
gen 17336
mp 17295 17305 17337
mp 222 17286 17338
intro 17339
imp 17147 89
= 6 208
imp 17342 89
all 17343
imp 17344 89
imp 17341 17345
imp 213 17346
all 17347
imp 1223 89
= 0 208
imp 17350 89
all 17351
imp 17352 89
imp 17349 17353
ind 213
mp 1223 1729 4348
intro 17356
dne 17357
intro 17358
mp 17354 17355 17359
= 208 208
spec 17343 1 1729
refl 208
law 17363
mp 17361 17362 17364
intro 17365
intro 17366
intro 17367
gen 17368
mp 17348 17360 17369
mp 214 17340 17370
intro 17371
mp 201 17179 1729
spec 124 5 3686
subst 925 5 1 1729 2866
mp 1391 17374 17375
mp 219 17373 17376
mp 10217 10218 17377
intro 17378
intro 17379
gen 17380
gen 17381
mp 205 17372 17382
intro 17383
nz 1
law 17385
= 17145 7497
+ 1 6
= 17388 4596
= 6 0
imp 17389 17390
+ 1 183
= 17392 13
= 183 5
imp 17393 17394
all 17395
spec 46 208 1729
spec 17396 0 17397
spec 17391 5 17398
= 17160 1
= 1 14587
refl 7497
law 17402
subst 17401 7497 5 7499 17403
subst 14564 5 7497 17404 1729
+ 17 3866
= 17406 1
+ 17 246
= 17408 14574
spec 12404 51 12405
spec 17409 1 17410
subst 17407 13535 14561 14572 17411
= 17160 25
subst 17413 208 246 14628 17165
subst 17400 13534 14561 17412 17414
subst 17400 14561 7 14604 17415
subst 17400 7 7497 17405 17416
mp 17387 17399 17417
mp 17147 17386 17418
mp 89 1729 17419
intro 17420
gen 17421
mp 194 1729 17422
intro 17423
dne 17424
intro 17425
gen 17426
mp 197 17384 17427
intro 17428
spec 9389 1 1729
+ 313 5
= 17431 208
= 1 150
refl 25
law 17434
subst 17433 25 5 1729 17435
subst 925 5 25 17436 2866
= 17431 1
+ 51 42
s 25
s 150
= 1 17441
= 17441 1
+ 42 51
+ 7928 51
= 17445 1
+ 1 14565
spec 13536 17 13538
+ 1 14583
+ 5 3808
= 17450 8
refl 17449
law 17452
subst 17451 14583 14565 14978 17453
+ 7928 1
= 17455 12402
spec 22 17 12115
spec 17456 51 17457
subst 17446 17449 17447 17454 17458
subst 17446 17447 17439 17448 17459
s 42
= 1 17445
+ 42 0
s 17463
+ 7928 0
s 17465
= 17466 208
add0 42
law 17468
refl 17464
law 17470
subst 17467 17463 42 17469 17471
addS 42 0
law 17473
subst 17446 17464 17461 17472 17474
refl 17444
law 17476
subst 17462 17444 17461 17475 17477
= 17441 208
refl 17440
law 17480
subst 17479 25 42 7962 17481
subst 17443 17461 17444 17478 17482
subst 17443 17444 17439 17460 17483
subst 17442 17440 17439 17484 17481
+ 3779 5
= 17486 1
+ 51 150
= 17488 246
refl 14574
law 17490
subst 17489 25 42 7962 17491
= 17234 17216
spec 14044 17 14045
spec 17493 1 17494
subst 17487 14574 17439 17492 17495
= 17431 13
refl 184
law 17498
subst 17497 183 14565 14993 17499
subst 17438 14573 17439 17496 17500
subst 17438 17439 17440 17485 17501
subst 17432 25 5 17437 17502
mp 185 17430 17503
intro 17504
mp 9391 1729 17505
intro 17506
gen 17507
mp 122 1729 17508
intro 17509
dne 17510
intro 17511
gen 17512
gen 17513
mp 191 17429 17514
intro 17515
spec 145 1 1729
+ 128 5
= 17518 18
= 8426 128
= 8302 127
imp 17520 17521
= 9606 8
= 9605 5
imp 17523 17524
all 17525
spec 40 128 1729
spec 17526 17 17527
spec 17522 5 17528
+ 8302 17
= 17530 1
+ 1 7928
+ 148 5
= 1 17533
= 17533 1
+ 8221 5
= 17536 1
+ 5 7959
spec 32 127 12420
+ 17 8302
= 17540 25
refl 12402
law 17542
subst 17541 128 7959 17044 17543
+ 8221 1
+ 17 143
= 17545 17546
spec 12073 127 12074
spec 17547 1 17548
subst 17537 12402 17538 17544 17549
subst 17537 17538 17532 17539 17550
= 17533 13
refl 174
law 17553
subst 17552 150 7928 8246 17554
subst 17535 17455 17532 17551 17555
subst 17534 174 17532 17556 17554
+ 7959 5
+ 16967 17
= 17559 1
+ 1 150
+ 5 148
= 17562 8
refl 17561
law 17564
subst 17563 150 7928 8246 17565
+ 16967 1
= 17567 12569
spec 22 127 12115
spec 17568 5 17569
subst 17560 17561 17532 17566 17570
= 17530 42
refl 17518
law 17573
subst 17572 128 7959 17044 17574
subst 17531 17558 17532 17571 17575
subst 17531 17532 174 17557 17576
subst 17531 174 18 1729 17577
mp 17519 17529 17578
mp 129 17517 17579
intro 17580
mp 147 1729 17581
intro 17582
gen 17583
mp 177 1729 17584
intro 17585
dne 17586
intro 17587
gen 17588
gen 17589
gen 17590
mp 182 17516 17591
intro 17592
= 9056 161
imp 17594 89
all 17595
imp 17596 89
+ 4827 1
= 17598 4490
imp 17599 89
all 17600
imp 17601 89
+ 4822 747
+ 4490 17603
= 17604 161
spec 17600 17603 1729
+ 1205 64
+ 4827 17607
= 17608 3875
= 1 11964
refl 505
law 17611
subst 17610 505 142 1729 17612
subst 6684 142 505 17613 9505
* 11964 5
+ 1205 17615
+ 4827 17616
* 11964 1
= 17617 17618
= 1 8302
refl 128
law 17621
subst 17620 128 17 1729 17622
subst 906 17 128 17623 8413
= 17617 1
+ 4822 4819
+ 4928 17626
+ 64 17627
* 505 128
* 11964 8302
= 1 17630
= 17630 1
+ 5 394
* 17633 7959
+ 17 542
* 17635 16967
= 17636 1
+ 64 4822
+ 4928 4819
+ 17638 17639
+ 4043 1205
+ 4997 5657
+ 17641 17642
= 17643 1
+ 4822 17639
+ 64 17645
+ 1205 17642
+ 4043 17647
= 17648 5563
+ 1205 12044
+ 4997 14029
= 17650 17651
spec 15037 4928 15038
spec 17652 4819 17653
refl 17646
law 17655
subst 17649 17645 17627 17654 17656
+ 17641 1
= 17658 17066
spec 12903 4822 12904
spec 17659 17639 17660
subst 17644 17646 17628 17657 17661
* 5 7959
* 394 7959
+ 17663 17664
* 17 16967
* 542 16967
+ 17666 17667
= 17668 1
+ 17638 17664
+ 17641 17667
= 17671 17658
= 17667 1
+ 752 4490
+ 4743 4827
= 17675 1
+ 4928 4490
+ 4997 4827
= 17678 12044
refl 17677
law 17680
subst 17679 4490 4819 4833 17681
+ 1 4827
= 17675 17683
refl 17674
law 17685
subst 17684 752 4928 5125 17686
subst 17676 17677 17639 17682 17687
* 542 8
+ 4743 2366
= 17689 17690
spec 8710 1 8711
spec 17691 127 17692
subst 17673 17674 17639 17688 17693
refl 17670
law 17695
subst 17672 17664 17639 17694 17696
+ 1 17667
= 17668 17698
= 17666 1
+ 59 4822
+ 69 1205
= 17702 14868
refl 17701
law 17704
subst 17703 59 64 3967 17705
spec 12181 1 12182
spec 72 127 17707
subst 17700 17701 17638 17706 17708
refl 17665
law 17710
subst 17699 17663 17638 17709 17711
subst 17669 17670 17640 17697 17712
* 17635 1
+ 70 2366
= 17714 17715
* 150 1
+ 268 59
= 17717 17718
all 17719
spec 80 5 1729
spec 17720 394 17721
spec 17716 7959 17722
subst 17637 17665 17640 17713 17723
subst 17637 17640 17628 17662 17724
* 17633 128
* 17635 8302
= 17727 17714
refl 17726
law 17729
subst 17728 128 7959 17044 17730
* 1 8302
= 17630 17732
spec 8029 5 8030
refl 17629
law 17735
subst 17733 505 17633 17734 17736
subst 17632 17726 17634 17731 17737
subst 17632 17634 17628 17725 17738
subst 17631 17629 17628 17739 17736
+ 4928 4822
+ 64 17741
+ 4819 17742
+ 4997 1205
+ 4043 17744
+ 5657 17745
= 17746 1
+ 4819 17741
+ 64 17748
+ 5657 17744
+ 4043 17750
= 17751 5563
= 17750 1
+ 4819 4822
+ 4928 17754
+ 5657 1205
+ 4997 17756
= 17757 12044
+ 5657 1
+ 1 5657
= 17759 17760
spec 15 4819 1729
spec 17761 4822 17762
refl 17755
law 17764
subst 17758 17754 17626 17763 17765
+ 5657 12044
+ 4997 17759
= 17767 17768
+ 5178 8
+ 5178 1
+ 5 17771
= 17770 17772
all 17773
spec 34 4819 1729
spec 17774 4928 17775
spec 17769 4822 17776
subst 17753 17755 17627 17766 17777
refl 17749
law 17779
subst 17752 17748 17627 17778 17780
+ 5657 5563
+ 4043 17759
= 17782 17783
spec 17774 64 17775
spec 17784 17741 17785
subst 17747 17749 17628 17781 17786
* 505 1
+ 4822 17788
+ 4819 17789
+ 5657 17616
= 17791 17759
= 17616 1
+ 64 4928
+ 4822 17794
+ 4043 4997
+ 1205 17796
= 17797 1
+ 4822 4928
+ 64 17799
+ 1205 4997
+ 4043 17801
= 17802 5563
spec 14869 4928 14870
refl 17800
law 17805
subst 17803 17799 17741 17804 17806
spec 17067 4928 17068
subst 17798 17800 17742 17807 17808
= 17616 14029
= 17615 1
* 17633 1
* 17635 5
= 17813 1
+ 59 752
+ 69 4743
= 17816 1
+ 64 752
+ 4043 4743
= 17819 5563
refl 17818
law 17821
subst 17820 752 4928 5125 17822
= 17816 8679
refl 17815
law 17825
subst 17824 59 64 3967 17826
subst 17817 17818 17794 17823 17827
spec 17716 1 17722
subst 17814 17815 17794 17828 17829
= 17615 64
refl 17788
law 17832
subst 17831 505 17633 17734 17833
subst 17811 17812 17794 17830 17834
refl 17789
law 17836
subst 17810 17788 17794 17835 17837
subst 17793 17795 17742 17809 17838
refl 17790
law 17840
subst 17792 17789 17742 17839 17841
+ 1 17616
= 17617 17843
+ 4490 17789
refl 17845
law 17846
subst 17844 4490 4819 4833 17847
subst 17625 17790 17743 17842 17848
subst 17625 17743 17628 17787 17849
subst 17625 17628 17629 17740 17850
subst 17619 128 17 17624 17851
subst 17609 505 142 17614 17852
mp 17605 17606 17853
intro 17854
mp 17602 1729 17855
intro 17856
gen 17857
mp 131 1729 17858
intro 17859
dne 17860
mp 17597 1729 17861
intro 17862
gen 17863
mp 146 1729 17864
intro 17865
dne 17866
intro 17867
intro 17868
gen 17869
gen 17870
gen 17871
gen 17872
mp 173 17593 17873
intro 17874
+ 394 127
+ 17876 1
= 17877 148
imp 17878 89
all 17879
imp 17880 89
+ 542 142
+ 17882 1
= 17883 17876
imp 17884 89
all 17885
imp 17886 89
+ 17876 8
= 17888 148
spec 17885 8 1729
+ 17882 18
= 17891 7959
+ 11964 1
= 17891 17893
= 17891 1
+ 127 394
+ 5 17896
+ 1 17897
+ 505 128
+ 11964 8302
= 1 17900
= 17900 1
+ 17633 7959
+ 17635 16967
= 17904 1
+ 1 17896
+ 5 17906
spec 32 17896 12420
+ 394 7959
+ 5 17909
+ 542 16967
+ 17 17911
= 17912 25
= 17911 1
+ 1 17876
+ 5 17882
= 17916 8
spec 8029 127 8030
refl 17915
law 17919
subst 17917 17876 17896 17918 17920
+ 549 8
+ 5 3255
= 17922 17923
all 17924
spec 34 394 1729
spec 17925 1 17926
spec 7919 127 17927
subst 17914 17915 17906 17921 17928
refl 17910
law 17930
subst 17913 17909 17906 17929 17931
+ 17635 1
+ 17 3250
= 17933 17934
spec 12073 394 12074
spec 17935 7959 17936
subst 17905 17910 17907 17932 17937
subst 17905 17907 17898 17908 17938
+ 17633 128
+ 17635 8302
= 17941 17933
refl 17940
law 17943
subst 17942 128 7959 17044 17944
+ 1 8302
= 17900 17946
refl 17899
law 17948
subst 17947 505 17633 17734 17949
subst 17902 17940 17903 17945 17950
subst 17902 17903 17898 17939 17951
subst 17901 17899 17898 17952 17949
+ 17896 13
+ 142 542
+ 17955 8370
= 17956 1
+ 1 17633
+ 127 17958
+ 5 17635
+ 142 17960
= 17961 1
+ 127 17633
+ 1 17963
+ 142 17635
+ 5 17965
= 17966 8
+ 142 25
= 17968 17546
spec 12560 5 12561
spec 17969 394 17970
refl 17964
law 17972
subst 17967 17963 17897 17971 17973
spec 12570 17633 12571
subst 17962 17964 17898 17974 17975
+ 394 13
+ 127 17977
+ 542 8370
+ 142 17979
= 17980 143
= 17979 1
+ 1 505
+ 5 11964
= 17984 8
refl 17983
law 17986
subst 17985 505 17633 17734 17987
spec 7919 5 17927
subst 17982 17983 17958 17988 17989
refl 17978
law 17991
subst 17981 17977 17958 17990 17992
+ 17955 1
+ 142 3250
= 17994 17995
= 8437 12557
all 17997
spec 23 127 1729
spec 17998 394 17999
spec 17996 13 18000
subst 17957 17978 17959 17993 18001
subst 17957 17959 17898 17976 18002
+ 17896 8
+ 17955 18
= 18005 17994
refl 18004
law 18007
subst 18006 8 13 8392 18008
+ 1 18
= 17891 18010
refl 17888
law 18012
subst 18011 17876 17896 17918 18013
subst 17895 18004 17954 18009 18014
subst 17895 17954 17898 18003 18015
subst 17895 17898 17899 17953 18016
subst 17894 128 17 17624 18017
subst 17892 505 142 17614 18018
mp 17889 17890 18019
intro 18020
mp 17887 1729 18021
intro 18022
gen 18023
mp 131 1729 18024
intro 18025
dne 18026
mp 17881 1729 18027
intro 18028
gen 18029
mp 146 1729 18030
intro 18031
dne 18032
intro 18033
intro 18034
gen 18035
gen 18036
gen 18037
gen 18038
mp 160 17875 18039
intro 18040
= 12568 17
spec 9376 8 1729
+ 394 18
= 18044 1
= 18044 13
= 1 9605
subst 18047 8302 127 1729 9754
subst 2617 127 8302 18048 2619
+ 1 16967
+ 9605 5
= 1 18051
= 18051 1
+ 9947 5
= 18054 1
+ 5 3809
spec 32 142 12420
+ 17 505
= 18058 25
spec 7686 1 7687
refl 12569
law 18061
subst 18059 143 3809 18060 18062
+ 9947 1
+ 17 2404
= 18064 18065
spec 12073 142 12074
spec 18066 1 18067
subst 18055 12569 18056 18063 18068
subst 18055 18056 18050 18057 18069
= 18051 13
spec 7686 5 7687
refl 8426
law 18073
subst 18071 8302 16967 18072 18074
subst 18053 17567 18050 18070 18075
subst 18052 8426 18050 18076 18074
+ 142 13
+ 394 8370
= 18079 1
+ 5 9605
= 18081 8
refl 17946
law 18083
subst 18082 8302 16967 18072 18084
spec 7920 1 7921
spec 12559 5 18086
subst 18080 17946 18050 18085 18087
= 18044 2404
refl 12568
law 18090
subst 18089 8 13 8392 18091
subst 18045 18078 18050 18088 18092
subst 18045 18050 8426 18077 18093
subst 18046 8302 127 18049 18094
subst 18045 128 17 17624 18095
mp 18042 18043 18096
intro 18097
mp 9378 1729 18098
intro 18099
gen 18100
mp 131 1729 18101
intro 18102
dne 18103
mp 3459 1729 18104
intro 18105
gen 18106
mp 131 1729 18107
intro 18108
dne 18109
intro 18110
intro 18111
gen 18112
gen 18113
gen 18114
mp 141 18041 18115
intro 18116
= 7497 1
spec 121 0 1729
= 14587 1
subst 18120 5 1 1729 7499
mp 18118 18119 18121
intro 18122
intro 18123
gen 18124
gen 18125
mp 126 18117 18126
intro 18127
= 14610 208
spec 115 51 1729
= 1 6
subst 18131 208 246 14628 17364
subst 14614 246 208 18132 14612
mp 18129 18130 18133
intro 18134
gen 18135
mp 118 18128 18136
intro 18137
spec 110 1 1729
mp 3 18139 6819
intro 18140
gen 18141
mp 113 18138 18142
intro 18143
= 4596 1
spec 105 0 1729
mp 18145 18146 14618
intro 18147
gen 18148
mp 108 18144 18149
intro 18150
* 1 0
= 18152 0
spec 100 0 1729
mul0 1
law 18155
mp 18153 18154 18156
intro 18157
gen 18158
mp 103 18151 18159
intro 18160
spec 95 1 1729
mp 56 18162 12687
intro 18163
gen 18164
mp 98 18161 18165
intro 18166
spec 90 51 1729
mp 53 18168 12226
intro 18169
gen 18170
mp 93 18167 18171
intro 18172
* 69 208
* 17 236
= 18174 18175
imp 84 18176
all 18177
* 59 0
* 5 18152
= 18179 18180
ind 84
* 69 0
= 18183 1
= 4362 70
= 1 7094
refl 18152
law 18187
subst 18186 18152 0 18156 18188
refl 7094
law 18190
subst 18185 0 18152 18189 18191
= 1 4362
mul0 5
law 18194
subst 18193 7094 0 18195 18191
subst 4339 7094 18180 18192 18196
mul0 59
law 18198
subst 18184 0 18180 18197 18199
mp 18181 18182 18200
* 378 6
= 18202 1
+ 82 69
* 378 5
+ 18205 378
= 18206 1
+ 83 69
+ 15278 378
= 18209 1
+ 59 5
* 17 18211
+ 69 17
* 127 18213
= 18214 268
= 1 16942
mulS 5 1
law 18217
refl 236
law 18219
subst 18216 236 18211 18218 18220
refl 18212
law 18222
subst 18215 18211 236 18221 18223
= 1 18214
* 127 856
+ 15278 268
= 18226 18227
spec 3801 59 3802
spec 18228 5 18229
subst 18225 18212 18208 18230 18223
subst 18210 18212 18175 18224 18231
= 18206 14373
refl 18204
law 18234
subst 18233 82 83 1729 18235
subst 18207 18208 18175 18232 18236
mulS 69 1
law 18238
subst 18203 18204 18175 18237 18239
intro 18240
gen 18241
mp 18178 18201 18242
gen 18243
gen 18244
mp 87 18173 18245
intro 18246
* 8402 5
= 18248 1
* 1 18
* 5 8402
= 18251 1
+ 3964 64
+ 4822 4043
= 18254 1
+ 70 64
+ 163 4043
= 18257 838
spec 66 1 1729
spec 65 5 18259
refl 18256
law 18261
subst 18258 64 59 18260 18262
= 18254 17020
spec 65 17 18259
refl 18253
law 18266
subst 18264 3964 70 18265 18267
subst 18255 18256 77 18263 18268
* 5 128
+ 4822 59
= 18270 18271
spec 73 17 12218
spec 18272 5 18273
subst 18252 18253 77 18269 18274
* 8402 1
* 1 8402
= 18276 18277
spec 66 18 1729
spec 18278 1 18279
subst 18249 18250 77 18275 18280
gen 18281
gen 18282
gen 18283
mp 81 18247 18284
intro 18285
* 17 17145
+ 69 235
= 18287 18288
imp 72 18289
all 18290
* 5 4596
+ 59 7094
= 18292 18293
ind 72
* 17 7497
= 18296 1
= 69 1
+ 59 0
+ 69 0
= 18300 856
refl 18299
law 18302
subst 18301 0 7094 18196 18303
= 1 18300
add0 59
law 18306
subst 18305 18299 59 18307 18303
subst 18298 18299 18293 18304 18308
= 18296 70
refl 18292
law 18311
subst 18310 4596 1 14618 18312
subst 18297 59 18293 18309 18313
mp 18294 18295 18314
* 127 17160
= 18316 1
* 17 9
* 127 17158
= 18319 1
+ 68 17
* 127 18
+ 18322 127
= 18323 1
+ 71 17
+ 378 163
+ 18326 127
= 18327 1
+ 70 17
+ 69 18329
+ 163 127
+ 378 18331
= 18332 825
mulS 17 1
law 18334
subst 16865 235 18329 18335 16867
refl 18330
law 18337
subst 18333 18329 235 18336 18338
+ 18326 1
+ 378 838
= 18340 18341
+ 6872 1
+ 789 8
= 18343 18344
all 18345
spec 23 69 1729
spec 18346 70 18347
spec 18342 17 18348
subst 18328 18330 18288 18339 18349
= 18323 7959
refl 18321
law 18352
subst 18351 68 71 1729 18353
subst 18324 18325 18288 18350 18354
mulS 17 8
law 18356
subst 18320 18321 18288 18355 18357
= 18316 268
refl 18287
law 18360
subst 18359 17145 9 17163 18361
subst 18317 18318 18288 18358 18362
intro 18363
gen 18364
mp 18291 18315 18365
gen 18366
gen 18367
mp 75 18286 18368
intro 18369
= 236 16132
imp 65 18371
all 18372
= 18152 48
ind 65
= 7094 1
subst 18376 0 48 9198 18156
mp 18374 18375 18377
= 16942 1
= 18213 1
+ 64 5
* 6 17
= 1 18382
spec 62 1 1729
spec 61 5 18384
refl 16132
law 18386
subst 18383 16132 18381 18385 18387
= 18213 42
refl 18211
law 18390
subst 18389 59 64 1729 18391
subst 18380 18381 16132 18388 18392
subst 18379 18211 16132 18393 18218
intro 18394
gen 18395
mp 18373 18378 18396
gen 18397
mp 67 18370 18398
intro 18399
* 6 208
+ 236 208
= 18401 18402
imp 61 18403
all 18404
+ 18152 0
= 16250 18406
ind 61
= 16254 1
+ 7094 0
= 1 18410
add0 18152
law 18412
refl 18406
law 18414
subst 18411 18406 18152 18413 18415
subst 4339 18152 18406 18416 18189
subst 18409 0 18406 18417 16258
mp 18407 18408 18418
* 183 6
= 18420 1
+ 9400 183
= 18422 1
+ 60 6
+ 69 5
+ 18425 183
= 18426 1
+ 60 5
s 18428
+ 18425 17
s 18430
= 18431 1
+ 18211 1
s 18433
+ 18213 5
s 18435
= 18436 1
+ 18211 208
+ 18213 6
= 18439 17388
refl 18438
law 18441
subst 18440 18211 236 18221 18442
= 1 18439
addS 18211 1
law 18445
subst 18444 18438 18434 18446 18442
subst 18437 18438 18402 18443 18447
= 18431 208
+ 18425 1
+ 856 5
= 18450 18451
+ 475 1
+ 825 5
= 18453 18454
all 18455
spec 29 59 1729
spec 18456 1 18457
spec 18452 5 18458
refl 18429
law 18460
subst 18449 18428 18433 18459 18461
subst 18432 18434 18402 18448 18462
addS 60 5
law 18464
subst 18427 18429 18402 18463 18465
= 18422 17392
subst 18467 58 60 1729 16379
subst 18423 18424 18402 18466 18468
mulS 6 1
law 18470
subst 18421 16377 18402 18469 18471
intro 18472
gen 18473
mp 18405 18419 18474
gen 18475
mp 63 18400 18476
intro 18477
* 51 208
= 18479 208
imp 56 18480
all 18481
* 51 0
= 18483 0
ind 56
mul0 51
law 18486
mp 18484 18485 18487
* 51 6
= 18489 1
+ 55 51
+ 4463 51
= 18492 1
+ 55 0
s 18494
+ 4463 0
s 18496
= 18497 1
s 55
s 4463
= 18500 208
refl 18499
law 18502
subst 18501 55 1 1729 18503
= 18497 208
add0 55
law 18506
refl 18495
law 18508
subst 18505 18494 55 18507 18509
subst 18498 18499 208 18504 18510
addS 55 0
law 18512
subst 18493 18495 208 18511 18513
mulS 51 1
law 18515
subst 18490 18491 208 18514 18516
intro 18517
gen 18518
mp 18482 18488 18519
mp 57 18478 18520
intro 18521
= 12165 1
+ 18152 1
+ 7094 5
= 18525 1
= 18525 13
refl 18524
law 18528
subst 18527 18152 0 18156 18529
subst 18526 2 1 6819 18530
mulS 1 0
law 18532
subst 18523 18524 1 18531 18533
gen 18534
mp 54 18522 18535
intro 18536
* 0 208
= 18538 0
imp 49 18539
all 18540
* 0 0
= 18542 0
ind 49
mul0 0
law 18545
mp 18543 18544 18546
* 0 6
= 18548 1
+ 48 0
+ 1233 0
= 18551 1
add0 48
law 18553
subst 18552 48 0 1729 18554
mulS 0 1
law 18556
subst 18549 18550 0 18555 18557
intro 18558
gen 18559
mp 18541 18547 18560
mp 50 18537 18561
intro 18562
= 128 25
imp 18564 9244
= 143 8
imp 18566 6886
all 18567
spec 40 17 1729
spec 18568 5 18569
spec 18565 1 18570
= 150 1
= 7928 1
spec 14 5 14611
subst 18573 13 8 18574 1729
subst 18572 42 8 18575 7962
mp 36 18571 18576
intro 18577
gen 18578
gen 18579
gen 18580
mp 47 18563 18581
intro 18582
+ 17 208
= 18584 17145
imp 18585 37
imp 38 18586
all 18587
= 7497 4596
imp 18589 119
ind 38
subst 18120 4596 1 14618 1729
subst 806 7497 1 18592 17404
intro 18593
mp 18590 18591 18594
= 17440 9
inj 25 8
law 18597
+ 127 6
= 18599 1
subst 18600 17145 9 17163 1729
= 1 18599
addS 17 1
law 18603
refl 18584
law 18605
subst 18602 18584 17440 18604 18606
subst 17443 18584 9 18601 18607
mp 18596 18598 18608
mp 36 1729 18609
intro 18610
intro 18611
gen 18612
mp 18588 18595 18613
gen 18614
gen 18615
mp 41 18583 18616
intro 18617
+ 127 18
= 18619 1
+ 8402 5
= 18621 1
+ 8370 1
+ 8487 1
= 18624 12816
spec 12073 17 12074
spec 18625 1 18626
= 18621 13
spec 7960 5 7961
refl 19
law 18630
subst 18628 18 8370 18629 18631
subst 18622 18623 31 18627 18632
= 1 18621
+ 8402 1
= 18635 12815
spec 12838 5 12839
spec 18636 1 18637
subst 18634 19 20 18638 18631
subst 18620 19 31 18633 18639
gen 18640
gen 18641
gen 18642
mp 35 18618 18643
intro 18644
+ 17 13
+ 150 17
= 1 18647
spec 12838 1 12839
spec 12072 5 18649
refl 26
law 18651
subst 18648 26 18646 18650 18652
= 18619 128
refl 20
law 18655
subst 18654 8 13 8392 18656
subst 18620 18646 26 18653 18657
subst 18622 20 26 18658 18638
gen 18659
gen 18660
gen 18661
mp 30 18645 18662
intro 18663
+ 18 208
+ 17 17145
= 18665 18666
imp 21 18667
all 18668
+ 8 0
+ 5 4596
= 18670 18671
ind 21
+ 18 0
= 18674 1
= 18 25
= 1 7497
refl 4596
law 18678
subst 18677 4596 1 14618 18679
refl 8
law 18681
subst 18676 1 4596 18680 18682
add0 8
law 18684
subst 18675 8 18671 18683 18685
mp 18672 18673 18686
+ 8402 6
= 18688 1
s 19
s 18621
= 18691 1
s 20
s 18619
= 18694 1
+ 17 9
+ 127 17158
= 18697 128
refl 18696
law 18699
subst 18698 9 17145 17166 18700
= 1 18697
addS 17 8
law 18703
subst 18702 18696 18693 18704 18700
subst 18695 18696 18666 18701 18705
= 18691 208
refl 18690
law 18708
subst 18707 19 20 1729 18709
subst 18692 18693 18666 18706 18710
addS 18 1
law 18712
subst 18689 18690 18666 18711 18713
intro 18714
gen 18715
mp 18669 18687 18716
gen 18717
gen 18718
mp 24 18664 18719
intro 18720
= 17145 14556
imp 14 18722
all 18723
= 4596 2
ind 14
= 1 8427
refl 2
law 18728
subst 18727 2 1 6819 18729
subst 18118 1 2 18730 14618
mp 18725 18726 18731
s 13
= 1 14559
spec 11 1 1729
spec 10 5 18735
subst 18734 14556 18733 18736 14630
= 17158 208
refl 9
law 18739
subst 18738 8 13 1729 18740
subst 17159 18733 14556 18737 18741
subst 17400 9 14556 18742 17163
intro 18743
gen 18744
mp 18724 18732 18745
gen 18746
mp 16 18721 18747
intro 18748
+ 6 208
s 17145
= 18750 18751
imp 10 18752
all 18753
+ 208 0
= 18755 14615
ind 10
+ 6 0
= 18758 1
subst 17342 1 4596 18680 17364
add0 208
law 18761
subst 18759 208 14615 18760 18762
mp 18756 18757 18763
+ 183 6
= 18765 1
s 7
s 14562
= 18768 1
s 9
s 17158
= 18771 208
refl 18770
law 18773
subst 18772 9 17145 17166 18774
= 18768 208
refl 18767
law 18777
subst 18776 7 9 1729 18778
subst 18769 18770 18751 18775 18779
addS 6 1
law 18781
subst 18766 18767 18751 18780 18782
intro 18783
gen 18784
mp 18754 18764 18785
gen 18786
mp 12 18749 18787
intro 18788
+ 0 208
= 18790 208
imp 3 18791
all 18792
+ 0 0
= 18794 0
ind 3
add0 0
law 18797
mp 18795 18796 18798
+ 0 6
= 18800 1
s 2
s 8427
= 18803 208
refl 18802
law 18805
subst 18804 2 1 1729 18806
addS 0 1
law 18808
subst 18801 18802 208 18807 18809
intro 18810
gen 18811
mp 18793 18799 18812
mp 4 18789 18813"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ n7)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (Nat.succ n7)) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = (Nat.succ n7))))) → False)) → False) → (n9 = (n8 * (Nat.succ n7)))) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ n7)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (Nat.succ n7)) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = (Nat.succ n7))))) → False)) → False) → False) → (n9 = n8)) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) * n10) = n9) → False)) → False) → (((((∀ n10 : Nat, (((n8 * n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) * n11) = n10) → False)) → False) → (((∀ n11 : Nat, (((n8 * n11) = n10) → False)) → False) → ((∀ n11 : Nat, (((n9 * n11) = n10) → False)) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ n7))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (Nat.succ n7))) → (((n10 = (Nat.succ 0)) → False) → (n10 = (Nat.succ n7)))))) → (n9 = (n8 * (Nat.succ n7)))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ n7))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (Nat.succ n7))) → (((n10 = (Nat.succ 0)) → False) → (n10 = (Nat.succ n7)))))) → False) → (n9 = n8))))))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n7) * n10) = n9)) ∧ ((∃ n10 : Nat, ((n8 * n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) * n11) = n10)) → ((∃ n11 : Nat, ((n8 * n11) = n10)) → (∃ n11 : Nat, ((n9 * n11) = n10))))))))))))) → (∃ n7 : Nat, ((n5 * n7) = n6)))))))))))))))) :=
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
