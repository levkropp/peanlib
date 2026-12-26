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
* 83 0
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 4 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
= 3 101
imp 102 10
all 103
imp 104 10
* 1 26
s 106
= 25 107
imp 108 10
all 109
imp 110 10
* 2 107
+ 112 14
= 33 113
imp 114 10
all 115
imp 116 10
imp 117 10
imp 111 118
imp 119 10
s 1
* 121 26
s 122
= 32 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 6
= 33 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
= 85 1
imp 137 10
all 138
imp 139 10
* 6 2
= 141 5
imp 142 10
all 143
imp 144 10
= 2 83
imp 146 10
= 2 1
imp 147 148
imp 145 149
all 150
imp 151 10
imp 140 152
imp 153 10
* 6 24
= 2 155
imp 154 156
imp 154 10
= 2 6
imp 158 159
imp 160 10
imp 157 161
imp 162 10
imp 136 163
imp 120 164
imp 105 165
all 166
all 167
all 168
+ 83 2
= 170 6
imp 171 10
all 172
imp 173 10
imp 169 174
imp 64 175
imp 100 176
all 177
all 178
all 179
all 180
* 24 101
s 182
= 32 183
imp 184 10
all 185
imp 186 10
* 2 183
+ 188 6
= 26 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 187 194
imp 195 10
* 5 101
s 197
= 3 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 0
= 26 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
+ 14 2
= 212 4
imp 213 10
all 214
imp 215 10
= 3 33
imp 217 10
all 218
imp 219 10
* 1 40
s 221
= 25 222
imp 223 10
all 224
imp 225 10
v n9
* 2 222
+ 228 14
= 227 229
imp 230 10
all 231
imp 232 10
imp 233 10
imp 226 234
imp 235 10
* 121 40
s 237
= 32 238
imp 239 10
all 240
imp 241 10
* 2 238
+ 243 6
= 227 244
imp 245 10
all 246
imp 247 10
imp 248 10
imp 242 249
imp 250 10
imp 251 163
imp 236 252
imp 220 253
all 254
all 255
all 256
= 141 0
imp 258 10
all 259
imp 260 10
imp 257 261
imp 216 262
imp 211 263
imp 196 264
all 265
all 266
all 267
all 268
all 269
all 270
= 85 6
imp 272 10
all 273
imp 274 10
= 141 14
imp 276 10
all 277
imp 278 10
imp 147 159
imp 279 280
all 281
imp 282 10
imp 275 283
imp 284 10
* 83 4
s 286
= 85 287
imp 288 10
all 289
imp 290 10
* 2 287
+ 292 83
= 101 293
imp 294 10
all 295
imp 296 10
imp 297 10
imp 291 298
imp 299 10
* 1 4
s 301
= 25 302
imp 303 10
all 304
imp 305 10
* 2 302
+ 307 14
= 101 308
imp 309 10
all 310
imp 311 10
imp 312 10
imp 306 313
imp 314 10
= 3 26
imp 316 10
all 317
imp 318 10
* 1 33
s 320
= 25 321
imp 322 10
all 323
imp 324 10
* 2 321
+ 326 14
= 40 327
imp 328 10
all 329
imp 330 10
imp 331 10
imp 325 332
imp 333 10
* 121 33
s 335
= 32 336
imp 337 10
all 338
imp 339 10
* 2 336
+ 341 6
= 40 342
imp 343 10
all 344
imp 345 10
imp 346 10
imp 340 347
imp 348 10
imp 349 163
imp 334 350
imp 319 351
all 352
all 353
all 354
+ 6 2
= 356 0
imp 357 10
all 358
imp 359 10
imp 279 360
imp 360 279
imp 362 10
imp 361 363
imp 364 10
imp 355 365
imp 315 366
imp 300 367
imp 285 368
all 369
all 370
all 371
all 372
all 373
= 14 83
imp 375 10
* 84 2
+ 377 83
= 0 378
imp 379 10
all 380
imp 381 10
imp 163 159
imp 382 383
imp 376 384
all 385
all 386
all 387
s 84
+ 389 2
= 390 14
imp 391 10
all 392
imp 393 10
imp 285 365
all 395
= 25 6
imp 397 10
all 398
imp 399 10
imp 396 400
imp 174 401
imp 394 402
all 403
all 404
imp 405 10
imp 388 406
imp 407 10
imp 408 10
imp 374 409
imp 410 10
imp 411 10
imp 271 412
imp 413 10
imp 414 10
imp 181 415
imp 416 10
imp 417 10
imp 81 418
imp 419 10
* 6 6
* 421 2
= 422 14
imp 423 10
all 424
imp 425 10
imp 426 10
imp 285 427
all 428
imp 169 429
imp 64 430
imp 100 431
all 432
all 433
all 434
all 435
imp 426 146
all 437
imp 429 438
imp 438 429
imp 440 10
imp 439 441
imp 442 10
all 443
imp 285 362
all 445
imp 429 279
imp 360 447
imp 174 448
all 449
imp 446 450
all 451
all 452
imp 453 10
imp 444 454
imp 455 10
imp 456 10
imp 436 457
imp 458 10
imp 459 10
imp 420 460
imp 461 10"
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
= 748 313
imp 749 89
all 750
imp 751 89
= 59 591
imp 753 89
all 754
imp 755 89
= 1 51
imp 757 89
= 1 313
imp 758 759
imp 756 760
all 761
imp 762 89
imp 752 763
imp 764 89
* 5 183
= 1 766
imp 765 767
imp 765 89
= 1 5
imp 769 770
imp 771 89
imp 768 772
imp 773 89
imp 774 259
imp 255 775
all 776
all 777
all 778
* 51 127
s 780
= 748 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 51
= 142 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 695 394
imp 795 89
all 796
imp 797 89
* 313 542
s 799
= 184 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 17
= 549 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
s 313
* 814 542
s 815
= 7 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 5
= 549 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
imp 829 774
imp 813 830
imp 798 831
all 832
all 833
all 834
imp 835 259
imp 355 836
imp 794 837
all 838
all 839
all 840
all 841
= 70 5
imp 843 89
all 844
imp 845 89
= 268 5
imp 847 89
all 848
imp 849 89
imp 846 850
imp 272 851
all 852
all 853
all 854
imp 774 846
all 856
all 857
all 858
= 7 411
imp 860 89
all 861
imp 862 89
* 1 411
+ 864 5
= 542 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
* 591 394
s 873
= 695 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 127
= 542 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
= 25 142
imp 888 89
all 889
imp 890 89
= 695 549
imp 892 89
all 893
imp 894 89
* 313 720
s 896
= 184 897
imp 898 89
all 899
imp 900 89
v n9
* 1 897
+ 903 17
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
* 814 720
s 912
= 7 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 5
= 902 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 774
imp 911 927
imp 895 928
all 929
all 930
all 931
imp 932 446
imp 891 933
imp 887 934
imp 872 935
all 936
all 937
all 938
all 939
all 940
all 941
imp 207 123
imp 846 943
all 944
all 945
= 48 5
imp 947 89
all 948
imp 949 89
imp 950 206
all 951
imp 298 119
imp 846 953
all 954
all 955
= 59 51
imp 957 89
all 958
imp 959 89
imp 960 757
all 961
= 748 5
imp 963 89
all 964
imp 965 89
imp 758 770
imp 298 967
all 968
imp 969 89
imp 966 970
imp 971 89
imp 960 89
imp 972 973
all 974
= 748 17
imp 976 89
all 977
imp 978 89
= 1 17
imp 758 980
imp 446 981
all 982
imp 983 89
imp 979 984
imp 985 89
imp 846 119
imp 119 846
imp 988 89
imp 987 989
imp 990 89
imp 972 991
imp 986 992
all 993
all 994
imp 231 89
all 996
imp 997 89
imp 998 206
all 999
imp 298 298
imp 102 1001
all 1002
imp 1003 89
imp 92 1004
imp 1005 89
imp 1006 89
imp 102 1007
imp 1008 89
all 1009
+ 69 1
= 1011 127
imp 1012 89
imp 453 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 259 1021
all 1022
all 1023
= 17 0
= 1 127
imp 1025 1026
+ 268 5
= 1028 142
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 453 1033
imp 1034 89
imp 523 1035
imp 1036 89
imp 1027 1037
imp 1038 89
imp 1015 1039
all 1040
all 1041
all 1042
all 1043
= 5 0
imp 1045 980
+ 70 5
= 1047 127
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 409 1052
imp 1053 89
imp 255 1054
imp 1055 89
imp 1046 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
all 1061
all 1062
imp 446 298
imp 527 1064
all 1065
imp 1066 89
imp 298 1067
imp 1068 89
imp 1069 89
imp 446 1070
imp 1071 89
imp 527 298
imp 446 1073
all 1074
imp 1075 89
imp 446 1076
imp 1077 89
imp 1078 89
imp 298 1079
imp 1080 89
imp 1072 1081
all 1082
all 1083
all 1084
= 268 18
imp 1086 89
all 1087
imp 1088 89
imp 1089 850
imp 272 1090
all 1091
all 1092
all 1093
imp 1089 272
imp 850 1095
all 1096
all 1097
all 1098
+ 17 163
+ 0 268
= 1100 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 846
all 1109
all 1110
* 394 5
+ 142 1112
* 394 1
+ 127 1114
= 1113 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
+ 127 1112
+ 17 1114
= 1123 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
= 1113 1124
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1131 1138
imp 1122 1139
all 1140
all 1141
all 1142
all 1143
* 142 5
+ 127 1145
* 142 1
+ 17 1147
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 17 1145
+ 127 1147
= 1156 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1155 1164
all 1165
all 1166
all 1167
= 1147 127
imp 1169 89
all 1170
imp 1171 89
imp 1155 1131
imp 1172 1173
all 1174
all 1175
all 1176
all 1177
imp 846 1108
all 1179
all 1180
imp 398 298
imp 527 1182
all 1183
imp 1184 89
imp 527 1185
imp 1186 89
imp 1187 89
imp 446 1188
imp 1189 89
imp 446 1182
all 1191
imp 1192 89
imp 527 1193
imp 1194 89
imp 1195 89
imp 298 1196
imp 1197 89
imp 1190 1198
imp 1122 1199
all 1200
all 1201
all 1202
all 1203
imp 1025 1045
= 7 142
imp 1206 89
all 1207
imp 1208 89
+ 378 1
= 1210 142
imp 1211 89
imp 1209 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 523 1217
imp 1218 89
imp 1205 1219
imp 1220 89
imp 1015 1221
all 1222
all 1223
all 1224
all 1225
imp 1045 206
imp 255 1018
imp 1228 89
imp 1227 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
all 1234
all 1235
* 142 127
+ 1237 17
= 1238 394
imp 1239 89
imp 798 1240
imp 1241 89
= 7 394
imp 1243 89
all 1244
imp 1245 89
+ 1145 1
= 1247 394
imp 1248 89
imp 1246 1249
imp 1250 89
= 127 5
= 17 1
imp 1253 89
imp 1252 1254
imp 1255 89
imp 1251 1256
imp 1242 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
imp 1039 1015
imp 1221 1265
imp 523 1266
all 1267
all 1268
all 1269
all 1270
imp 1039 1012
imp 1221 1272
all 1273
all 1274
all 1275
all 1276
+ 142 268
= 1100 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1058 1285
all 1286
all 1287
all 1288
= 127 0
= 5 17
imp 1290 1291
= 184 142
imp 1293 89
all 1294
imp 1295 89
+ 1147 17
= 1297 127
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1296 1302
imp 1303 89
imp 389 1304
imp 1305 89
imp 1292 1306
imp 1307 89
imp 398 1073
all 1309
imp 1310 89
imp 446 1311
imp 1312 89
imp 1313 89
imp 527 1314
imp 1315 89
imp 1198 1316
imp 1308 1317
all 1318
all 1319
all 1320
all 1321
imp 1072 89
all 1323
imp 1324 89
imp 405 1325
all 1326
all 1327
all 1328
all 1325
all 1330
* 378 1
= 1332 163
imp 1333 89
all 1334
imp 1335 89
imp 846 1336
all 1337
all 1338
all 1339
imp 1025 89
imp 1336 846
imp 1341 1342
all 1343
all 1344
all 1345
= 268 394
imp 1347 89
all 1348
imp 1349 89
= 268 142
imp 1351 89
all 1352
imp 1353 89
= 59 542
imp 1355 89
all 1356
imp 1357 89
imp 398 527
imp 1358 1359
all 1360
imp 1361 89
imp 1354 1362
imp 1363 89
imp 1364 89
imp 1350 1365
imp 1366 89
* 17 394
= 59 1368
imp 1369 89
all 1370
imp 1371 89
* 17 142
= 59 1373
imp 1374 89
all 1375
imp 1376 89
* 17 127
= 59 1378
imp 1379 89
all 1380
imp 1381 89
imp 1377 1382
imp 1372 1383
imp 1367 1384
all 1385
all 1386
all 1387
all 1388
all 1389
all 988
all 1391
imp 298 757
imp 446 1393
all 1394
= 55 17
imp 1396 89
all 1397
imp 1398 89
imp 298 960
imp 446 1400
all 1401
imp 1402 89
imp 97 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
imp 1395 1408
all 1409
all 1410
imp 446 757
imp 298 1412
all 1413
= 59 378
imp 1415 89
all 1416
imp 1417 89
imp 1418 446
imp 446 1418
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1414 1423
all 1424
all 1425
all 1426
imp 527 757
imp 298 1428
all 1429
imp 1418 298
imp 298 1418
imp 1432 89
imp 1431 1433
imp 1434 89
imp 1430 1435
all 1436
all 1437
all 1438
= 748 127
imp 1440 89
all 1441
imp 1442 89
imp 758 1026
imp 527 1444
all 1445
imp 1446 89
imp 1443 1447
imp 1448 89
imp 272 89
imp 1450 850
imp 276 1451
imp 1451 276
imp 1453 89
imp 1452 1454
imp 1455 89
imp 1449 1456
all 1457
all 1458
all 1459
imp 446 393
imp 393 446
imp 1462 89
imp 1461 1463
imp 1464 89
= 748 591
imp 1466 89
all 1467
imp 1468 89
= 59 593
imp 1470 89
all 1471
imp 1472 89
= 1 591
imp 758 1474
imp 1473 1475
all 1476
imp 1477 89
imp 1469 1478
imp 1479 89
* 17 313
= 5 1481
imp 1480 1482
imp 1480 89
imp 1484 1291
imp 1485 89
imp 1483 1486
imp 1487 89
= 8 591
imp 1489 89
all 1490
imp 1491 89
imp 298 1492
imp 1492 298
imp 1494 89
imp 1493 1495
imp 1496 89
imp 1488 1497
imp 1465 1498
imp 972 1499
all 1500
all 1501
all 1502
all 1503
* 51 142
s 1505
= 748 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 51
= 394 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
= 695 542
imp 1520 89
all 1521
imp 1522 89
* 313 549
s 1524
= 184 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 17
= 720 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
* 814 549
s 1539
= 7 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 5
= 720 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1553 774
imp 1538 1554
imp 1523 1555
all 1556
all 1557
all 1558
imp 298 294
imp 299 89
imp 1560 1561
imp 1562 89
imp 1559 1563
imp 499 1564
imp 1519 1565
imp 972 1566
all 1567
all 1568
all 1569
all 1570
all 1571
+ 1 1
= 5 1573
imp 1574 89
all 1575
imp 1576 89
* 747 1
= 1578 5
imp 1579 89
all 1580
imp 1581 89
imp 1577 1582
imp 1582 1577
imp 1584 89
imp 1583 1585
imp 1586 89
all 1587
* 0 0
+ 1589 1
= 1590 0
imp 1591 89
all 1592
imp 1593 89
* 51 51
= 246 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 201 89
imp 1603 219
all 1604
all 1605
s 369
+ 1607 1
* 6 6
= 1608 1609
imp 1610 89
all 1611
imp 1612 89
all 1613
+ 369 1
= 1615 369
imp 1616 89
all 1617
imp 1618 89
imp 1613 89
imp 1619 1620
imp 1621 89
all 1622
= 1615 17
imp 1624 89
all 1625
imp 1626 89
= 184 1609
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1627 1632
imp 1633 89
= 1615 313
imp 1635 89
all 1636
imp 1637 89
+ 814 1
= 1639 1609
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1634 1649
all 1650
all 1651
imp 1634 89
all 1653
imp 1654 89
all 1655
= 5 51
imp 1657 89
imp 972 89
imp 202 1659
imp 1658 1660
imp 846 1661
all 1662
all 1663
imp 201 1659
imp 979 1665
imp 846 1666
all 1667
all 1668
= 592 127
imp 1670 89
all 1671
imp 1672 89
s 161
+ 1674 1
= 1675 163
imp 1676 89
all 1677
imp 1678 89
imp 123 1679
imp 255 1680
imp 1673 1681
all 1682
all 1683
all 1684
all 1685
= 7 369
imp 1687 89
all 1688
imp 1689 89
imp 966 1690
all 1691
imp 1634 409
imp 979 1693
all 1694
all 1695
all 1693
imp 966 1697
all 1698
imp 770 89
imp 1700 89
imp 758 1701
imp 1702 89
imp 1703 89
imp 298 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1659 1709
imp 966 1710
all 1711
imp 1045 89
imp 207 1713
imp 846 1714
all 1715
all 1716
imp 409 89
imp 966 1718
imp 1719 89
imp 1720 89
imp 298 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1659 1726
imp 966 1727
all 1728
* 17 17
+ 1730 1
= 1731 127
imp 1732 89
all 1733
imp 1734 89
= 1615 127
imp 1736 89
all 1737
imp 1738 89
= 695 1609
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1739 1744
imp 1745 89
imp 1746 123
imp 1735 1747
all 1748
all 1749
all 1750
all 1747
imp 298 89
imp 1752 1753
imp 966 1754
all 1755
imp 1756 89
imp 966 1757
imp 1758 89
imp 972 1759
imp 1759 972
imp 1761 89
imp 1760 1762
imp 1763 89
all 1764
imp 446 89
imp 219 1766
imp 966 1767
all 1768
imp 1769 986
imp 1631 1770
imp 979 1771
all 1772
all 1773
= 748 747
imp 1775 89
all 1776
imp 1777 89
= 59 747
imp 1779 89
all 1780
imp 1781 89
= 1 747
imp 758 1783
imp 1782 1784
all 1785
imp 1786 89
imp 1778 1787
imp 1788 89
imp 1577 1783
imp 1783 1577
imp 1791 89
imp 1790 1792
imp 1793 89
imp 972 1794
all 1795
= 17 51
imp 1797 89
+ 1578 51
= 127 1799
imp 1800 89
all 1801
imp 1802 89
imp 774 770
imp 1803 1804
imp 1798 1805
all 1806
all 1807
all 1808
imp 972 1753
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 758 1814
all 1815
= 747 0
imp 1817 770
= 246 747
imp 1819 89
all 1820
imp 1821 89
= 7 747
imp 1823 89
all 1824
imp 1825 89
+ 1578 5
= 1827 17
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1822 1834
imp 1835 89
imp 1818 1836
imp 1837 89
imp 207 757
imp 1838 1839
all 1840
all 1841
+ 17 142
+ 1843 1112
+ 17 127
+ 1845 1114
= 1844 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 1122
all 1854
all 1855
all 1856
all 1857
imp 1122 1853
all 1859
all 1860
all 1861
all 1862
+ 127 17
+ 1864 1147
= 1146 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 850
imp 850 1872
imp 1874 89
imp 1873 1875
imp 1876 89
all 1877
all 1878
all 1879
+ 1845 1
= 1881 5
imp 1882 89
all 1883
imp 1884 89
imp 201 1885
imp 1155 1886
all 1887
all 1888
all 1889
+ 5 127
= 184 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 123
imp 1155 1896
all 1897
all 1898
all 1899
= 184 127
imp 1901 89
all 1902
imp 1903 89
imp 453 119
imp 1904 1905
imp 1155 1906
all 1907
all 1908
all 1909
+ 17 268
= 1100 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
all 1918
all 1919
* 0 5
+ 127 1921
+ 17 48
= 1922 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 119
imp 119 1930
imp 1932 89
imp 1931 1933
imp 1934 89
all 1935
all 1936
= 142 0
= 5 127
imp 1938 1939
= 246 394
imp 1941 89
all 1942
imp 1943 89
+ 1114 17
= 1945 142
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 541 1950
imp 1951 89
imp 1944 1952
imp 1953 89
imp 1940 1954
imp 1955 89
imp 1938 980
+ 1114 5
= 1958 127
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1246 1963
imp 1964 89
imp 1944 1965
imp 1966 89
imp 1957 1967
imp 1968 89
* 542 5
+ 394 1970
* 542 1
+ 142 1972
= 1971 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 119
imp 119 1980
imp 1982 89
imp 1981 1983
imp 1984 89
imp 1969 1985
imp 1956 1986
all 1987
all 1988
all 1989
all 1990
all 1991
imp 1025 1939
+ 268 17
= 1994 142
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1904 1999
imp 2000 89
imp 523 2001
imp 2002 89
imp 1993 2003
imp 2004 89
imp 1039 119
imp 2005 2006
all 2007
all 2008
all 2009
all 2010
= 1047 0
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 409 2016
imp 2017 89
imp 255 2018
imp 2019 89
imp 1227 2020
imp 2021 89
imp 2022 206
all 2023
all 2024
= 70 127
imp 2026 89
all 2027
imp 2028 89
imp 206 2029
imp 2029 206
imp 2031 89
imp 2030 2032
imp 2033 89
imp 1058 2034
all 2035
all 2036
all 2037
+ 142 69
+ 127 70
= 2039 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 1045 1026
= 1047 142
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 409 2053
imp 2054 89
imp 255 2055
imp 2056 89
imp 2048 2057
imp 2058 89
imp 2059 980
all 2060
imp 201 2061
imp 2047 2062
all 2063
all 2064
all 2065
imp 1838 206
all 2067
imp 1577 2068
imp 2068 1577
imp 2070 89
imp 2069 2071
imp 2072 89
all 2073
imp 1577 89
imp 1838 757
all 2076
imp 2075 2077
imp 2077 2075
imp 2079 89
imp 2078 2080
imp 2081 89
all 2082
* 747 5
+ 2084 51
= 1578 2085
imp 2086 89
all 2087
all 2088
imp 2088 89
imp 2090 89
all 2091
= 2085 1573
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
= 5 1799
imp 2099 89
all 2100
imp 2101 89
imp 2075 2102
imp 2102 2075
imp 2104 89
imp 2103 2105
imp 2106 89
all 2107
imp 1582 89
imp 2102 2109
all 2110
s 747
= 748 2112
imp 2113 89
all 2114
imp 2115 89
= 59 2112
imp 2117 89
all 2118
imp 2119 89
= 1 2112
imp 758 2121
imp 2120 2122
all 2123
imp 2124 89
imp 2116 2125
imp 2126 89
+ 2112 1
= 2128 17
imp 2129 89
all 2130
imp 2131 89
imp 972 1563
all 2133
imp 2134 201
imp 259 2135
imp 2132 2136
all 2137
all 2138
imp 2139 89
imp 1809 2140
imp 2141 89
imp 2142 89
imp 1572 2143
imp 2144 89
imp 2145 89
imp 942 2146
imp 2147 89
imp 2148 89
imp 842 2149
imp 2150 89
imp 2151 89
imp 746 2152
imp 2153 89
* 369 1
= 2155 127
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 972 2160
all 2161
= 2155 378
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 972 2167
all 2168
imp 1753 2169
imp 972 2170
imp 2162 2171
all 2172
all 2173
= 2155 17
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 972 2179
all 2180
imp 835 2181
imp 355 2182
imp 794 2183
all 2184
all 2185
all 2186
all 2187
imp 2178 757
all 2189
imp 2181 2190
imp 2190 2181
imp 2192 89
imp 2191 2193
imp 2194 89
all 2195
imp 972 299
all 2197
imp 2181 298
imp 294 2199
imp 259 2200
all 2201
imp 2198 2202
all 2203
all 2204
imp 2205 89
imp 2196 2206
imp 2207 89
imp 2208 89
imp 2188 2209
imp 2210 89
hyp
mp 2154 2212 2212
mp 2188 2212 2212
mp 2196 2212 2212
mp 2205 2215 2212
intro 2216
mp 2208 2214 2217
intro 2218
mp 2211 2213 2219
intro 2220
intro 2221
imp 2181 446
imp 393 2223
imp 259 2224
imp 409 2225
all 2226
all 2227
= 7 6
imp 2229 89
all 2230
imp 2231 89
= 7 183
imp 2233 89
all 2234
imp 2235 89
imp 2236 2225
= 8 394
imp 2238 89
all 2239
imp 2240 89
imp 2181 527
imp 2241 2242
imp 259 2243
imp 409 2244
all 2245
spec 2246 208 2212
spec 2237 1 2247
spec 107 208 2212
mp 2232 2248 2249
gen 2250
intro 2251
all 2237
imp 2227 2253
all 2254
= 7 0
imp 2256 89
all 2257
imp 2258 89
imp 2259 2201
all 2260
ind 2227
spec 196 1 2212
= 184 0
imp 2264 89
all 2265
imp 2266 89
imp 112 201
imp 2267 2268
= 695 17
imp 2270 89
all 2271
imp 2272 89
= 695 5
imp 2274 89
all 2275
imp 2276 89
imp 123 2277
imp 2273 2278
all 2279
spec 140 208 2212
spec 2280 0 2281
spec 2269 1 2282
mp 2259 2283 2212
spec 112 1 2212
mp 112 2284 2285
mp 195 2263 2286
intro 2287
dne 2288
intro 2289
gen 2290
mp 2261 2262 2291
spec 1815 1 2212
mp 758 2293 2212
= 70 142
imp 2295 89
all 2296
imp 2297 89
= 8 542
imp 2299 89
all 2300
imp 2301 89
= 8 549
imp 2303 89
all 2304
imp 2305 89
imp 2181 1358
imp 2306 2307
imp 259 2308
imp 1209 2309
spec 2310 1 2212
= 7 378
imp 2312 89
all 2313
imp 2314 89
spec 56 1 2212
* 51 17
s 2317
+ 2318 1
= 2319 163
imp 2320 89
all 2321
imp 2322 89
imp 123 2323
imp 255 2324
imp 1443 2325
= 748 142
imp 2327 89
all 2328
imp 2329 89
= 2319 1145
imp 2331 89
all 2332
imp 2333 89
imp 123 2334
imp 255 2335
imp 2330 2336
all 2337
all 2326
all 2339
spec 1685 51 2212
spec 2340 5 2341
spec 2338 1 2342
spec 2326 1 2343
mp 979 2212 2212
intro 2345
intro 2346
mp 985 2212 2347
intro 2348
dne 2349
mp 979 2344 2350
= 0 1
imp 2352 89
imp 2353 259
imp 112 2354
spec 225 0 2212
spec 2355 1 2356
mp 112 2357 2285
= 0 17
imp 259 2353
spec 204 0 2212
spec 2360 17 2361
mp 523 2362 2212
refl 17
law 2364
subst 1026 17 0 2212 2365
mp 2359 2363 2366
intro 2367
= 127 1
= 69 1
* 5 0
mul0 5
law 2372
= 69 70
refl 59
law 2375
subst 2374 1 0 2212 2376
subst 2370 2371 0 2373 2377
= 1 69
subst 2379 59 17 2212 2376
subst 2369 59 0 2378 2380
mp 1025 2368 2381
intro 2382
refl 0
law 2384
subst 206 0 1 2212 2385
mp 206 2383 2386
intro 2387
mp 2353 2358 2388
mp 259 2351 2389
spec 107 1 2212
mp 107 2390 2391
subst 2315 55 1 2316 2392
subst 201 59 17 2212 2393
mp 453 2311 2394
mp 259 2395 2389
= 128 542
imp 2397 89
all 2398
imp 2399 89
imp 665 123
imp 891 2401
spec 140 1 2212
spec 139 17 2403
spec 2402 394 2404
= 25 183
imp 2406 89
all 2407
imp 2408 89
imp 201 123
imp 2409 2410
spec 139 208 2403
spec 2411 17 2412
spec 117 1 2212
mp 117 2413 2414
mp 453 2415 2394
mp 294 2405 2416
mp 2400 2417 2212
mp 2302 2396 2418
= 2155 142
imp 2420 89
all 2421
imp 2422 89
= 2155 394
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 972 2428
spec 2429 1 2212
mp 972 2430 2212
* 1730 1
= 2432 127
imp 2433 89
all 2434
imp 2435 89
= 2432 5
imp 2437 89
all 2438
imp 2439 89
imp 850 2440
imp 2436 2441
* 127 127
* 2443 1
= 2444 17
imp 2445 89
all 2446
imp 2447 89
= 2444 5
imp 2449 89
all 2450
imp 2451 89
imp 846 2452
imp 2448 2453
all 2454
* 1 1
spec 854 2456 2212
spec 2455 5 2457
spec 2442 127 2458
mp 2178 2459 2212
* 5 17
= 2461 69
= 70 378
imp 2463 89
spec 2464 17 2212
= 1 378
* 1 127
= 268 2467
spec 66 17 2212
spec 2468 5 2469
refl 69
law 2471
subst 2466 69 2461 2470 2472
mp 2462 2465 2473
intro 2474
subst 850 69 127 2212 2475
mp 2298 2460 2476
mp 2423 2431 2477
intro 2478
intro 2479
gen 2480
mp 2181 2419 2481
= 1147 542
imp 2483 89
all 2484
imp 2485 89
imp 850 89
= 2444 142
imp 2488 89
all 2489
imp 2490 89
spec 2429 17 2212
mp 1449 2492 2212
* 142 142
* 2494 1
= 2495 394
imp 2496 89
all 2497
imp 2498 89
spec 2497 1 2212
* 2494 5
= 2501 1
* 127 268
* 142 1145
= 2504 1
= 2504 1147
refl 2503
law 2507
subst 2506 268 17 2212 2508
subst 2505 378 142 2212 2509
* 1 2443
= 1 2504
* 127 2467
* 5 142
* 142 2514
= 2515 1
* 2467 127
* 2514 1
* 5 1147
= 2518 2519
spec 86 1 2212
spec 85 127 2521
spec 2520 127 2522
* 268 127
* 1145 142
* 1 142
= 2525 2526
= 1147 2526
spec 66 127 2212
spec 2528 1 2529
refl 2524
law 2531
subst 2527 268 2467 2530 2532
= 1 2525
* 1145 1
* 142 59
= 2535 2536
* 1112 1
* 394 59
= 2538 2539
all 2540
spec 86 127 2212
spec 2541 1 2542
spec 2537 127 2543
subst 2534 2524 2513 2544 2532
subst 2516 2524 2517 2533 2545
subst 2516 2517 2511 2523 2546
subst 2506 268 2467 2530 2508
subst 2505 2513 2511 2547 2548
subst 2512 2503 2511 2549 2508
* 142 1147
= 2495 2551
spec 2541 127 2542
spec 2552 1 2553
subst 2502 2503 2513 2548 2554
subst 2502 2513 2511 2547 2555
subst 2502 2511 2503 2550 2556
subst 2502 2503 142 2510 2557
mp 2488 2500 2558
intro 2559
mp 2499 2212 2560
intro 2561
gen 2562
mp 271 2212 2563
intro 2564
dne 2565
mp 2491 2493 2566
intro 2567
= 268 2461
imp 2569 89
all 2570
imp 2571 89
imp 2487 272
imp 2572 2573
imp 2573 2572
imp 2575 89
imp 2574 2576
= 1 142
imp 758 2578
imp 398 2579
all 2580
imp 2581 89
imp 2330 2582
imp 2583 89
= 1147 69
imp 2585 89
all 2586
imp 2587 89
= 1147 17
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
= 1147 5
imp 2594 89
all 2595
imp 2596 89
imp 2593 2597
imp 2588 2598
imp 2598 2588
imp 2600 89
imp 2599 2601
imp 2602 89
imp 2584 2603
= 748 394
imp 2605 89
all 2606
imp 2607 89
= 1 394
imp 758 2609
imp 1358 2610
all 2611
imp 2612 89
imp 2608 2613
imp 2614 89
= 1114 69
imp 2616 89
all 2617
imp 2618 89
= 1114 17
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
= 1114 5
imp 2625 89
all 2626
imp 2627 89
imp 2624 2628
imp 2619 2629
imp 2629 2619
imp 2631 89
imp 2630 2632
imp 2633 89
imp 2615 2634
all 2635
spec 1459 17 2212
spec 2636 1 2637
spec 2604 5 2638
mp 1449 2639 2212
mp 2574 2212 2212
intro 2641
intro 2642
mp 2577 2640 2643
intro 2644
dne 2645
= 542 1
* 1 17
= 70 2648
spec 66 5 2212
spec 2649 1 2650
subst 2379 59 394 2212 2376
subst 2647 59 64 2651 2652
= 128 549
imp 2654 89
all 2655
imp 2656 89
= 8 720
imp 2658 89
all 2659
imp 2660 89
= 59 549
imp 2662 89
all 2663
imp 2664 89
imp 2661 2665
imp 972 2666
spec 2667 17 2212
mp 1449 2668 2212
= 143 549
imp 2670 89
all 2671
imp 2672 89
= 128 142
imp 2674 89
all 2675
imp 2676 89
= 143 394
imp 2678 89
all 2679
imp 2680 89
+ 394 1
= 2682 5
imp 2683 89
all 2684
imp 2685 89
imp 2686 665
imp 2681 2687
= 2682 17
imp 2689 89
all 2690
imp 2691 89
imp 123 2686
imp 2692 2693
all 2694
spec 140 17 2212
spec 2695 127 2696
spec 2688 542 2697
imp 1290 89
imp 207 665
imp 2597 2700
spec 945 17 2212
spec 2701 127 2702
mp 1354 2703 2212
= 0 127
spec 2360 127 2361
mp 389 2706 2212
refl 127
law 2708
subst 2578 127 0 2212 2709
mp 2705 2707 2710
intro 2711
mp 2699 2704 2712
mp 2677 2698 2713
mp 2673 2714 2212
mp 2657 2669 2715
subst 2597 394 64 2653 2716
mp 2572 2646 2717
mp 2487 2718 2212
mp 272 2568 2719
intro 2720
dne 2721
mp 850 2212 2722
intro 2723
mp 850 2212 2212
intro 2725
mp 2487 2724 2726
intro 2727
dne 2728
= 1114 549
imp 2730 89
all 2731
imp 2732 89
spec 2731 1 2212
= 1112 1
* 1237 5
= 2736 1
* 17 268
* 127 1145
= 2739 1
= 2739 268
refl 2738
law 2742
subst 2741 268 5 2212 2743
subst 2740 69 542 2212 2744
* 1 1378
= 1 2739
* 17 2467
* 127 2514
= 2749 1
* 2648 127
* 5 127
* 2752 1
* 5 268
= 2753 2754
spec 85 17 2521
spec 2755 127 2756
* 70 127
* 163 142
= 2759 2526
spec 2468 1 2469
refl 2758
law 2762
subst 2760 70 2648 2761 2763
= 1 2759
* 163 1
* 127 59
= 2766 2767
all 2537
spec 86 17 2212
spec 2769 1 2770
spec 2768 127 2771
subst 2765 2758 2748 2772 2763
subst 2750 2758 2751 2764 2773
subst 2750 2751 2746 2757 2774
subst 2741 268 2467 2530 2743
subst 2740 2748 2746 2775 2776
subst 2747 2738 2746 2777 2743
* 1378 1
* 127 142
* 2780 5
= 2781 1
* 2780 1
* 127 1147
= 2783 2784
spec 2769 127 2770
spec 2785 1 2786
subst 2782 2738 2748 2776 2787
subst 2782 2748 2746 2775 2788
= 2736 64
spec 2528 17 2529
refl 1332
law 2792
subst 2790 378 1378 2791 2793
subst 2737 2779 2746 2789 2794
subst 2737 2746 2738 2778 2795
subst 2737 2738 542 2745 2796
= 1112 64
= 1 1237
refl 378
law 2800
subst 2799 378 142 2212 2801
refl 1147
law 2803
subst 2798 142 378 2802 2804
subst 2735 1332 542 2797 2805
mp 2483 2734 2806
intro 2807
mp 2733 2212 2808
intro 2809
gen 2810
mp 849 2729 2811
intro 2812
dne 2813
mp 2486 2212 2814
intro 2815
gen 2816
mp 397 2482 2817
intro 2818
dne 2819
mp 1350 2212 2820
intro 2821
gen 2822
mp 297 2212 2823
intro 2824
dne 2825
intro 2826
mp 298 2212 2212
intro 2828
intro 2829
mp 1810 2212 2830
intro 2831
dne 2832
mp 298 2827 2833
intro 2834
mp 972 2212 2212
intro 2836
intro 2837
mp 1810 2212 2838
intro 2839
dne 2840
mp 972 2835 2841
intro 2842
mp 1811 2843 2212
mp 2298 2212 2844
intro 2845
gen 2846
mp 1813 2294 2847
intro 2848
dne 2849
mp 446 2212 2850
intro 2851
refl 1
law 2853
subst 770 1 51 2212 2854
spec 97 17 2212
subst 527 51 1 2855 2856
mp 446 2212 2857
intro 2858
mp 758 2852 2859
intro 2860
dne 2861
intro 2862
intro 2863
intro 2864
intro 2865
imp 2181 398
imp 2302 2867
imp 259 2868
imp 1209 2869
spec 2870 1 2212
imp 136 201
imp 1904 2872
spec 2280 5 2281
spec 2873 17 2874
mp 409 2875 2212
= 695 6
imp 2877 89
all 2878
imp 2879 89
imp 2880 136
spec 282 5 2212
spec 2881 17 2882
mp 616 2883 2212
mp 405 2876 2884
mp 453 2871 2885
intro 2886
gen 2887
mp 2246 2866 2888
intro 2889
gen 2890
intro 2891
gen 2892
mp 2255 2292 2893
mp 2228 2252 2894
intro 2895
gen 2896
gen 2897
mp 2205 2222 2898
intro 2899
imp 2423 89
imp 972 2901
spec 2902 1 2212
mp 972 2903 2212
= 2155 1730
imp 2905 89
all 2906
imp 2907 89
= 2432 2443
imp 2909 89
all 2910
imp 2911 89
imp 2452 2440
imp 2912 2913
spec 2455 369 2457
spec 2914 17 2915
* 369 2456
= 2917 1730
spec 2910 2456 2212
* 1730 369
= 2920 1
* 59 59
* 69 69
= 2923 1
* 127 69
= 2925 268
refl 83
law 2927
subst 2926 59 17 2212 2928
* 1 69
= 2923 2930
refl 2922
law 2932
subst 2931 59 17 2212 2933
subst 2924 83 1730 2929 2934
* 1 369
* 1 2936
= 1 2923
* 64 64
* 2461 2461
= 2940 1
* 5 64
* 1 2942
* 17 2461
* 5 2944
= 2945 59
= 2944 1
* 64 5
* 2461 1
* 5 70
= 2949 2950
spec 85 5 2521
spec 2951 5 2952
* 59 5
* 69 17
= 2955 2648
refl 2954
law 2957
subst 2956 59 64 2651 2958
= 1 2955
all 2768
spec 86 5 2212
spec 2961 1 2962
spec 84 5 2963
subst 2960 2954 2942 2964 2958
subst 2947 2954 2948 2959 2965
subst 2947 2948 2936 2953 2966
refl 2943
law 2968
subst 2946 2942 2936 2967 2969
spec 2951 64 2952
subst 2941 2943 2937 2970 2971
* 64 59
* 2461 69
= 2974 2949
refl 2973
law 2976
subst 2975 59 64 2651 2977
subst 2931 59 64 2651 2933
subst 2924 2973 2939 2978 2979
subst 2924 2939 2937 2972 2980
subst 2938 2922 2937 2981 2933
* 1 64
* 5 2983
* 5 2461
* 17 2985
= 2986 1
* 59 64
* 69 2461
* 1 2461
= 2989 2990
refl 2988
law 2992
subst 2991 59 64 2651 2993
= 1 2989
spec 84 64 2963
subst 2995 2988 2984 2996 2993
subst 2987 2988 2939 2994 2997
subst 2987 2939 2943 2971 2998
subst 2987 2943 2937 2970 2999
* 5 2456
* 5 3001
* 17 369
* 17 3003
= 3004 70
= 3003 1
* 1 59
* 5 69
= 3008 59
refl 3007
law 3010
subst 3009 59 64 2651 3011
* 64 1
spec 2951 1 2952
* 59 1
* 69 5
= 3016 64
refl 3015
law 3018
subst 3017 59 64 2651 3019
= 1 3016
spec 84 1 2963
subst 3021 3015 3001 3022 3019
subst 3006 3015 3013 3020 3023
subst 3006 3013 3007 3014 3024
subst 3006 3007 2983 3012 3025
refl 3002
law 3027
subst 3005 3001 2983 3026 3028
* 17 70
= 2432 3030
spec 2961 5 2962
spec 3031 2456 3032
subst 2921 3002 2984 3029 3033
subst 2921 2984 2937 3000 3034
subst 2921 2937 2922 2982 3035
subst 2921 2922 1730 2935 3036
mp 2918 2919 3037
intro 3038
mp 2912 2212 3039
intro 3040
gen 3041
mp 297 2212 3042
intro 3043
dne 3044
mp 2908 2916 3045
mp 2436 3046 2212
mp 2159 2904 3047
intro 3048
dne 3049
intro 3050
mp 298 3051 2833
intro 3052
mp 972 3053 2841
intro 3054
mp 1811 3055 2212
mp 1657 2212 3056
intro 3057
gen 3058
mp 1813 2294 3059
intro 3060
dne 3061
mp 757 2212 3062
intro 3063
mp 757 2212 2212
intro 3065
mp 758 3064 3066
intro 3067
dne 3068
intro 3069
gen 3070
intro 3071
mp 2191 2212 3072
= 51 1
imp 3074 89
imp 966 3075
spec 204 51 2212
spec 3076 1 3077
mp 966 2212 2212
intro 3079
intro 3080
mp 971 2212 3081
intro 3082
dne 3083
mp 966 3078 3084
mp 3074 3085 2855
intro 3086
imp 2159 757
spec 3088 1 2212
mp 2178 3089 2212
mp 757 3087 3090
intro 3091
intro 3092
gen 3093
intro 3094
mp 2192 3073 3095
intro 3096
gen 3097
mp 2196 2900 3098
intro 3099
imp 2134 89
imp 2181 3101
= 25 17
imp 3103 89
all 3104
imp 3105 89
= 128 127
imp 3107 89
all 3108
imp 3109 89
imp 298 393
imp 393 298
imp 3112 89
imp 3111 3113
imp 3114 89
imp 972 3115
all 3116
imp 3117 89
imp 2181 3118
imp 3119 89
imp 654 3120
imp 3110 3121
imp 3102 89
imp 872 3123
imp 891 3124
all 3125
s 183
* 3127 394
s 3128
= 7 3129
imp 3130 89
all 3131
imp 3132 89
* 1 3129
+ 3134 5
= 542 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3133 3140
imp 3141 89
= 8 313
imp 3143 89
all 3144
imp 3145 89
imp 298 3146
imp 3146 298
imp 3148 89
imp 3147 3149
imp 3150 89
imp 972 3151
all 3152
imp 3153 89
imp 2181 3154
imp 3155 89
imp 3142 3156
imp 1296 3157
all 3158
imp 3126 3159
all 3160
= 2 127
imp 3162 89
all 3163
imp 3164 89
= 7 1506
imp 3166 89
all 3167
imp 3168 89
+ 1511 5
= 394 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3169 3175
imp 3176 89
imp 298 998
imp 998 298
imp 3179 89
imp 3178 3180
imp 3181 89
imp 972 3182
all 3183
imp 3184 89
imp 2181 3185
imp 3186 89
imp 3177 3187
imp 3165 3188
all 3189
ind 3126
spec 974 1 2212
mp 972 3192 2212
= 2155 51
imp 3194 89
all 3195
imp 3196 89
= 59 369
imp 3198 89
all 3199
imp 3200 89
= 70 1730
imp 3202 89
all 3203
imp 3204 89
imp 2440 846
imp 3205 3206
spec 854 1 2212
spec 853 2456 3208
spec 3207 51 3209
= 2456 2456
spec 3199 1 2212
refl 2456
law 3213
mp 3211 3212 3214
intro 3215
mp 3201 3210 3216
* 51 394
s 3218
= 748 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 51
= 542 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
= 184 3219
imp 3233 89
all 3234
imp 3235 89
+ 3224 17
= 542 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3236 3242
imp 3243 89
* 51 542
s 3245
= 695 3246
imp 3247 89
all 3248
imp 3249 89
* 1 3246
+ 3251 127
= 549 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3250 3257
imp 3258 89
= 7 3246
imp 3260 89
all 3261
imp 3262 89
+ 3251 5
= 549 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3263 3269
imp 3270 89
imp 3271 1253
imp 3259 3272
* 51 549
s 3274
= 184 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 17
= 720 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
= 7 3275
imp 3289 89
all 3290
imp 3291 89
+ 3280 5
= 720 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3292 3298
imp 3299 89
imp 3300 119
imp 3288 3301
all 3302
= 7 897
imp 3304 89
all 3305
imp 3306 89
+ 903 5
= 902 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
imp 3315 119
imp 911 3316
all 3317
all 3318
v n10
= 3320 492
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 490 3325
imp 3326 89
= 3320 647
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 646 3332
imp 3333 89
imp 3334 119
imp 3327 3335
all 3336
all 3337
all 3338
spec 660 394 2212
spec 3339 142 3340
spec 3319 0 3341
spec 3303 5 3342
spec 3273 51 3343
mp 3244 3344 2212
mp 3232 3345 2212
subst 2440 5 51 3346 2212
mp 3197 3217 3347
mp 960 3193 3348
intro 3349
intro 3350
gen 3351
mp 2181 2212 3352
subst 846 5 51 3346 2212
mp 960 3193 3354
intro 3355
dne 3356
intro 3357
mp 3178 2212 3358
= 748 51
imp 3360 89
all 3361
imp 3362 89
spec 196 51 2212
= 8 51
imp 3365 89
all 3366
imp 3367 89
imp 123 966
imp 979 3369
all 3370
spec 140 747 2212
spec 3371 1 3372
spec 3370 51 3373
mp 966 3374 3084
= 2 51
imp 3376 89
all 3377
imp 3378 89
= 25 0
imp 3380 89
all 3381
imp 3382 89
imp 112 123
imp 3383 3384
spec 139 0 2403
spec 3385 51 3386
mp 998 3387 2212
spec 112 51 2212
mp 3379 3388 3389
mp 3368 3375 3390
mp 3363 3364 3391
intro 3392
dne 3393
intro 3394
mp 3179 3359 3395
intro 3396
intro 3397
gen 3398
mp 3184 3353 3399
intro 3400
intro 3401
intro 3402
gen 3403
mp 3190 3191 3404
= 7 800
imp 3406 89
all 3407
imp 3408 89
+ 805 5
= 549 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3409 3415
imp 3416 89
imp 3417 89
all 3418
imp 729 89
all 3420
imp 3421 89
= 902 348
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 337 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
all 3432
spec 365 394 2212
spec 3433 142 3434
spec 3422 5 3435
imp 446 1492
imp 1492 446
imp 3438 89
imp 3437 3439
imp 3440 89
imp 972 3441
all 3442
imp 3443 89
imp 2162 3444
imp 3445 89
* 1 183
= 5 3447
imp 765 3448
imp 769 119
imp 3450 89
imp 3449 3451
= 184 816
imp 3453 89
all 3454
imp 3455 89
+ 821 17
= 549 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
= 592 542
imp 3465 89
all 3466
imp 3467 89
* 591 549
s 3469
= 184 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 17
= 720 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
s 591
* 3484 549
s 3485
= 7 3486
imp 3487 89
all 3488
imp 3489 89
* 1 3486
+ 3491 5
= 720 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3490 3497
imp 3498 89
* 5 313
= 1 3500
imp 1480 3501
imp 1484 770
imp 3503 89
imp 3502 3504
imp 3505 89
imp 3499 3506
imp 3483 3507
imp 3468 3508
+ 593 1
= 3510 549
imp 3511 89
all 3512
imp 3513 89
* 593 720
s 3515
= 184 3516
imp 3517 89
all 3518
imp 3519 89
* 1 3516
+ 3521 17
= 902 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3520 3527
imp 3528 89
s 593
* 3530 720
s 3531
= 7 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 5
= 902 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
= 748 593
imp 3546 89
all 3547
imp 3548 89
s 542
= 59 3550
imp 3551 89
all 3552
imp 3553 89
= 1 593
imp 758 3555
imp 3554 3556
all 3557
imp 3558 89
imp 3549 3559
imp 3560 89
* 5 591
= 1 3562
imp 3561 3563
imp 3561 89
imp 3565 770
imp 3566 89
imp 3564 3567
imp 3568 89
imp 3545 3569
imp 3529 3570
imp 3514 3571
all 3572
= 695 720
imp 3574 89
all 3575
imp 3576 89
* 313 902
s 3578
= 184 3579
imp 3580 89
all 3581
imp 3582 89
* 1 3579
+ 3584 17
= 3320 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
* 814 902
s 3593
= 7 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 5
= 3320 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 774
imp 3592 3608
imp 3577 3609
all 3610
all 3611
spec 3612 17 2212
spec 3573 1 3613
spec 3509 5 3614
mp 798 3615 2212
mp 3417 3616 2212
mp 3464 3617 2212
mp 3450 2212 2212
intro 3619
intro 3620
mp 3452 3618 3621
intro 3622
dne 3623
mp 769 3624 2212
refl 5
law 3626
subst 980 5 1 3625 3627
= 128 394
imp 3629 89
all 3630
imp 3631 89
= 143 542
imp 3633 89
all 3634
imp 3635 89
= 7 3470
imp 3637 89
all 3638
imp 3639 89
+ 3475 5
= 720 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3640 3646
imp 3647 89
imp 298 2241
imp 2241 298
imp 3650 89
imp 3649 3651
imp 3652 89
imp 972 3653
all 3654
imp 3655 89
imp 2181 3656
imp 3657 89
imp 3648 3658
imp 3636 3659
spec 3660 1 2212
= 128 313
imp 3662 89
all 3663
imp 3664 89
= 143 591
imp 3666 89
all 3667
imp 3668 89
= 592 5
imp 3670 89
all 3671
imp 3672 89
imp 3673 665
imp 3669 3674
spec 2695 183 2696
spec 3675 142 3676
spec 117 17 2212
mp 3665 3677 3678
mp 798 3679 2212
mp 3632 3661 3680
mp 3417 3681 2212
mp 2181 2212 2212
intro 3683
intro 3684
mp 3119 3682 3685
intro 3686
dne 3687
subst 2181 1 5 3628 3688
mp 2162 2212 3689
intro 3690
mp 3449 2212 2212
intro 3692
intro 3693
mp 3452 3618 3694
intro 3695
dne 3696
mp 765 3697 2212
subst 980 5 3447 3698 3627
= 318 5
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
spec 2173 1 2212
spec 2172 183 3705
mp 2181 3706 3688
mp 765 3707 2212
= 695 127
imp 3709 89
all 3710
imp 3711 89
spec 196 17 2212
imp 3703 3712
imp 3712 3703
imp 3715 89
imp 3714 3716
mp 3117 2212 2212
intro 3718
intro 3719
mp 3119 3682 3720
intro 3721
dne 3722
spec 3116 183 3723
mp 765 3724 2212
mp 3714 2212 2212
intro 3726
intro 3727
mp 3717 3725 3728
intro 3729
dne 3730
mp 3703 3731 2212
mp 3712 3713 3732
intro 3733
mp 3704 3708 3734
subst 2181 3447 5 3699 3735
mp 2162 2212 3736
intro 3737
mp 769 3691 3738
intro 3739
dne 3740
mp 2162 2212 3741
= 17 3500
imp 1480 3743
imp 1484 37
imp 3745 89
imp 3744 3746
imp 3747 89
imp 446 2241
imp 2241 446
imp 3750 89
imp 3749 3751
imp 3752 89
* 17 591
= 127 3754
imp 3561 3755
= 127 17
imp 3565 3757
imp 3758 89
imp 3756 3759
imp 3760 89
= 8 593
imp 3762 89
all 3763
imp 3764 89
imp 527 3765
imp 3765 527
imp 3767 89
imp 3766 3768
imp 3769 89
imp 3761 3770
imp 3753 3771
imp 972 3772
imp 527 2302
imp 2302 527
imp 3775 89
imp 3774 3776
imp 3777 89
= 748 3550
imp 3779 89
all 3780
imp 3781 89
s 549
= 59 3783
imp 3784 89
all 3785
imp 3786 89
= 1 3550
imp 758 3788
imp 3787 3789
all 3790
imp 3791 89
imp 3782 3792
imp 3793 89
* 127 593
= 5 3795
imp 3794 3796
imp 3794 89
imp 3798 1939
imp 3799 89
imp 3797 3800
imp 3801 89
= 8 3550
imp 3803 89
all 3804
imp 3805 89
imp 298 3806
imp 3806 298
imp 3808 89
imp 3807 3809
imp 3810 89
imp 3802 3811
imp 3778 3812
imp 972 3813
all 3814
imp 446 2306
imp 2306 446
imp 3817 89
imp 3816 3818
imp 3819 89
= 748 3783
imp 3821 89
all 3822
imp 3823 89
s 720
= 59 3825
imp 3826 89
all 3827
imp 3828 89
= 1 3783
imp 758 3830
imp 3829 3831
all 3832
imp 3833 89
imp 3824 3834
imp 3835 89
* 17 3550
= 5 3837
imp 3836 3838
imp 3836 89
imp 3840 1291
imp 3841 89
imp 3839 3842
imp 3843 89
= 8 3783
imp 3845 89
all 3846
imp 3847 89
imp 298 3848
imp 3848 298
imp 3850 89
imp 3849 3851
imp 3852 89
imp 3844 3853
imp 3820 3854
imp 972 3855
all 3856
all 3857
spec 1503 127 2212
spec 3858 5 3859
spec 3815 17 3860
spec 3773 1 3861
mp 972 3862 2212
imp 972 3753
all 3864
imp 3865 89
imp 2162 3866
= 2682 549
imp 3868 89
all 3869
imp 3870 89
= 7 3516
imp 3872 89
all 3873
imp 3874 89
+ 3521 5
= 902 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 298 2302
imp 2302 298
imp 3885 89
imp 3884 3886
imp 3887 89
imp 972 3888
all 3889
imp 3890 89
imp 2181 3891
imp 3892 89
imp 3883 3893
imp 3871 3894
spec 3895 5 2212
= 2682 593
imp 3897 89
all 3898
imp 3899 89
= 3510 5
imp 3901 89
all 3902
imp 3903 89
imp 3904 2686
imp 3900 3905
+ 542 1
= 3907 17
imp 3908 89
all 3909
imp 3910 89
= 3907 5
imp 3912 89
all 3913
imp 3914 89
imp 123 3915
imp 3911 3916
all 3917
spec 140 127 2212
spec 3918 313 3919
spec 3906 394 3920
spec 117 127 2212
mp 3669 3921 3922
mp 3468 3923 2212
mp 3636 3896 3924
mp 3483 3925 2212
mp 3865 2212 2212
intro 3927
intro 3928
mp 3867 3926 3929
intro 3930
dne 3931
spec 3864 1 3932
mp 972 3933 2212
mp 3115 3863 3934
= 695 3486
imp 3936 89
all 3937
imp 3938 89
+ 3491 127
= 720 3940
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 3939 3945
imp 3946 89
= 695 3516
imp 3948 89
all 3949
imp 3950 89
+ 3521 127
= 902 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
= 1 3754
imp 3561 3960
imp 3565 980
imp 3962 89
imp 3961 3963
imp 3964 89
imp 3545 3965
imp 3959 3966
imp 3514 3967
+ 3550 1
= 3969 720
imp 3970 89
all 3971
imp 3972 89
* 3550 902
s 3974
= 184 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 17
= 3320 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
s 3550
* 3989 902
s 3990
= 7 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 5
= 3320 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
* 5 593
= 1 4005
imp 3794 4006
imp 3798 770
imp 4008 89
imp 4007 4009
imp 4010 89
imp 4004 4011
imp 3988 4012
imp 3973 4013
all 4014
= 695 902
imp 4016 89
all 4017
imp 4018 89
* 313 3320
s 4020
= 184 4021
imp 4022 89
all 4023
imp 4024 89
v n11
* 1 4021
+ 4027 17
= 4026 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4025 4033
imp 4034 89
* 814 3320
s 4036
= 7 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 5
= 4026 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
imp 4050 774
imp 4035 4051
imp 4019 4052
all 4053
all 4054
spec 4055 127 2212
spec 4015 5 4056
spec 3968 17 4057
mp 3468 4058 2212
mp 3483 4059 2212
mp 3947 4060 2212
mp 3748 3935 4061
intro 4062
gen 4063
mp 3443 3742 4064
intro 4065
mp 3446 2212 4066
intro 4067
gen 4068
mp 3419 3436 4069
intro 4070
dne 4071
intro 4072
intro 4073
gen 4074
intro 4075
gen 4076
mp 3161 3405 4077
spec 3126 5 4078
spec 3122 1 4079
spec 107 5 2212
mp 3106 4080 4081
mp 355 4082 2212
mp 3102 4083 3685
intro 4084
dne 4085
intro 4086
intro 4087
intro 4088
gen 4089
gen 4090
gen 4091
gen 4092
mp 2188 3100 4093
intro 4094
imp 298 770
imp 770 298
imp 4097 89
imp 4096 4098
spec 994 1 2212
spec 993 5 4100
mp 972 4101 2212
mp 986 4102 2212
mp 4096 2212 2212
intro 4104
intro 4105
mp 4099 4103 4106
intro 4107
dne 4108
mp 298 4109 2212
mp 770 2212 4110
intro 4111
imp 1766 298
imp 1418 4113
imp 4113 1418
imp 4115 89
imp 4114 4116
= 70 1145
imp 4118 89
all 4119
imp 4120 89
imp 2298 89
imp 4122 846
imp 4121 4123
imp 4123 4121
imp 4125 89
imp 4124 4126
imp 4127 89
imp 986 4128
spec 1459 1 2212
spec 1458 17 4130
spec 4129 5 4131
mp 972 4132 2212
mp 4114 2212 2212
intro 4134
intro 4135
mp 4117 4133 4136
intro 4137
dne 4138
spec 3207 69 3209
mp 3201 4140 3216
mp 2166 4141 2212
mp 1418 4139 4142
mp 1766 4143 2212
mp 298 4112 4144
intro 4145
dne 4146
mp 446 2212 4147
intro 4148
mp 446 2212 2212
intro 4150
mp 1766 4149 4151
intro 4152
dne 4153
= 2432 142
imp 4155 89
all 4156
imp 4157 89
= 2432 1237
imp 4159 89
all 4160
= 2444 394
imp 4162 89
all 4163
imp 4164 89
= 70 2752
= 17 127
imp 1354 4167
imp 4167 1354
imp 4169 89
imp 4168 4170
imp 2597 2369
imp 2369 2597
imp 4173 89
imp 4172 4174
imp 4175 89
imp 972 4176
imp 2584 4177
spec 994 17 2212
spec 4178 127 4179
mp 1449 4180 2212
mp 2584 4181 2212
mp 4168 2212 2212
intro 4183
intro 4184
mp 4171 4182 4185
intro 4186
dne 4187
mp 1354 4188 2212
mp 4167 2212 4189
intro 4190
= 268 1373
imp 4192 89
all 4193
imp 4194 89
imp 1450 1354
imp 4195 4196
imp 4196 4195
imp 4198 89
imp 4197 4199
= 1147 163
imp 4201 89
all 4202
imp 4203 89
imp 1172 89
imp 4205 2597
imp 4204 4206
imp 4206 4204
imp 4208 89
imp 4207 4209
imp 4210 89
imp 2584 4211
spec 2636 5 2637
spec 4212 127 4213
mp 1449 4214 2212
mp 4197 2212 2212
intro 4216
intro 4217
mp 4200 4215 4218
intro 4219
dne 4220
spec 4193 1 2212
mp 4166 4222 2212
intro 4223
mp 4195 4221 4224
mp 1450 4225 2212
mp 1354 4191 4226
intro 4227
dne 4228
mp 272 2212 4229
intro 4230
mp 272 2212 2212
intro 4232
mp 1450 4231 4233
intro 4234
dne 4235
= 2495 542
imp 4237 89
all 4238
imp 4239 89
spec 4238 1 2212
subst 2505 378 394 2212 2509
subst 2502 2503 394 4242 2557
mp 4162 4241 4243
intro 4244
mp 4240 2212 4245
intro 4246
gen 4247
mp 271 4236 4248
intro 4249
dne 4250
intro 4251
= 127 208
imp 4253 89
all 4254
spec 213 17 2212
imp 966 259
imp 1822 4257
imp 123 259
imp 255 4259
all 4260
spec 140 51 2212
spec 4261 747 4262
spec 4258 17 4263
spec 117 51 2212
mp 1822 4264 4265
mp 1443 2212 2212
intro 4267
intro 4268
mp 1448 2212 4269
intro 4270
dne 4271
mp 1443 4266 4272
mp 523 2362 4273
mp 2359 4274 2366
intro 4275
mp 1341 4256 4276
= 163 1373
* 163 208
* 1373 208
= 4279 4280
* 161 208
* 127 394
* 4283 208
= 4282 4284
= 161 4283
imp 4285 4286
* 394 127
* 4288 208
= 4289 236
= 4288 5
imp 4290 4291
all 4292
spec 244 163 2212
spec 4293 1373 4294
spec 4287 1 4295
* 161 1
* 4283 1
= 4297 4298
* 161 142
= 4300 1
* 2443 5
* 1373 127
* 2494 17
= 4304 1
* 394 142
* 542 394
= 4307 1
* 378 142
* 1237 394
= 4310 1
* 17 2780
* 4283 142
= 1 4313
= 4313 1
* 17 1237
* 127 4306
= 4317 268
* 1 394
= 1114 4319
spec 66 142 2212
spec 4320 127 4321
refl 4316
law 4323
subst 4318 1237 2780 4322 4324
* 127 1114
= 4298 4326
spec 2769 142 2770
spec 4327 127 4328
subst 4315 4316 4312 4325 4329
refl 4303
law 4331
subst 4314 4303 4312 4330 4332
* 1378 142
spec 2785 142 2786
= 4310 4319
refl 4309
law 4337
subst 4336 378 1378 2791 4338
subst 4311 4334 4312 4335 4339
subst 4311 4312 4303 4333 4340
= 4307 4319
subst 2799 378 394 2212 2801
refl 4306
law 4344
subst 4342 394 378 4343 4345
subst 4308 4309 4303 4341 4346
subst 4305 4306 4303 4347 2212
* 5 2443
= 1 4304
* 127 2752
* 142 1373
= 4352 1
* 2752 127
* 1373 1
* 17 1147
= 4355 4356
spec 2961 127 2962
spec 4357 127 4358
* 163 127
= 4300 2526
spec 2528 5 2529
refl 4360
law 4363
subst 4361 163 2752 4362 4364
= 1 4300
* 142 70
= 4297 4367
spec 2541 5 2542
spec 4368 127 4369
subst 4366 4360 4351 4370 4364
subst 4353 4360 4354 4365 4371
subst 4353 4354 4349 4359 4372
* 127 163
* 142 161
= 4375 1147
refl 4374
law 4377
subst 4376 163 2752 4362 4378
spec 2552 5 2553
subst 4305 4374 4351 4379 4380
subst 4305 4351 4349 4373 4381
refl 4302
law 4383
subst 4350 4302 4349 4382 4384
subst 4301 4354 4349 4359 4365
subst 4301 4349 4302 4385 4386
subst 4301 4302 4303 4348 4387
subst 4299 127 208 2212 4388
mp 4281 4296 4389
mp 4278 2212 4390
intro 4391
gen 4392
mp 4255 4277 4393
intro 4394
dne 4395
mp 4166 4252 4396
mp 4165 2212 4397
intro 4398
gen 4399
mp 4161 2212 4400
intro 4401
dne 4402
mp 4158 2212 4403
intro 4404
gen 4405
mp 445 4154 4406
intro 4407
dne 4408
mp 2159 2904 4409
mp 89 2212 4410
intro 4411
spec 2296 1 2212
= 17 208
imp 4414 89
all 4415
spec 213 5 2212
= 0 5
spec 2360 5 2361
spec 4258 5 4263
mp 1822 4420 4265
mp 979 4421 2350
mp 255 4419 4422
subst 980 5 0 2212 3627
mp 4418 4423 4424
intro 4425
mp 1713 4417 4426
= 69 142
* 69 208
* 142 208
= 4429 4430
* 378 208
* 394 208
= 4432 4433
= 378 394
imp 4434 4435
* 1237 208
= 4437 236
= 1237 5
imp 4438 4439
all 4440
spec 244 69 2212
spec 4441 142 4442
spec 4436 1 4443
= 1332 1114
* 378 127
= 4446 1
* 1730 5
* 2443 17
= 4449 1
= 4306 1114
subst 1026 17 127 2212 2365
refl 1237
law 4453
subst 4451 127 17 4452 4454
subst 4450 1237 161 4455 2212
* 5 1730
= 1 4449
* 127 1378
= 4459 1
* 2461 17
= 2779 2738
spec 2961 17 2962
spec 4462 17 4463
= 4446 2467
refl 2955
law 4466
subst 4465 69 2461 2470 4467
= 1 4446
* 127 70
= 1332 4470
spec 2769 5 2770
spec 4471 17 4472
subst 4469 2955 2944 4473 4467
subst 4460 2955 4461 4468 4474
subst 4460 4461 4457 4464 4475
* 17 69
* 127 378
= 4478 268
refl 4477
law 4480
subst 4479 69 2461 2470 4481
= 2444 2503
spec 2769 17 2770
spec 4483 5 4484
subst 4450 4477 2944 4482 4485
subst 4450 2944 4457 4476 4486
refl 4448
law 4488
subst 4458 4448 4457 4487 4489
subst 4447 4461 4457 4464 4468
subst 4447 4457 4448 4490 4491
subst 4447 4448 161 4456 4492
subst 4445 17 208 2212 4493
mp 4431 4444 4494
mp 4428 2212 4495
intro 4496
gen 4497
mp 4416 4427 4498
intro 4499
dne 4500
mp 443 4413 4501
intro 4502
subst 398 5 17 2212 4503
mp 1354 2212 4504
mp 89 2212 4505
intro 4506
gen 4507
mp 2165 2212 4508
intro 4509
dne 4510
mp 89 2212 4511
intro 4512
mp 1700 4412 4513
intro 4514
dne 4515
intro 4516
intro 4517
gen 4518
intro 4519
intro 4520
intro 4521
gen 4522
gen 4523
mp 2174 4095 4524
intro 4525
mp 746 2212 2212
mp 842 2212 2212
mp 942 2212 2212
mp 1572 2212 2212
mp 1809 2212 2212
mp 2139 4531 2212
intro 4532
mp 2142 4530 4533
intro 4534
mp 2145 4529 4535
intro 4536
mp 2148 4528 4537
intro 4538
mp 2151 4527 4539
intro 4540
mp 2154 4526 4541
intro 4542
spec 367 1 2212
mp 259 4544 2212
= 2128 6
imp 4546 89
all 4547
imp 4548 89
imp 4549 966
spec 282 747 2212
spec 4550 1 4551
= 2128 5
imp 4553 89
all 4554
imp 4555 89
* 2112 1
= 4557 17
imp 4558 89
all 4559
imp 4560 89
= 4557 5
imp 4562 89
all 4563
imp 4564 89
imp 207 4556
imp 4565 4566
spec 945 2112 2212
spec 4567 5 4568
= 2128 127
imp 4570 89
all 4571
imp 4572 89
imp 4561 4573
imp 4573 4561
imp 4575 89
imp 4574 4576
imp 972 1465
spec 4578 2112 2212
mp 2127 4579 2212
mp 4575 2212 2212
intro 4581
intro 4582
mp 4577 4580 4583
intro 4584
dne 4585
mp 4573 4586 2212
mp 4561 4569 4587
mp 255 4419 2212
mp 4418 4589 4424
intro 4590
mp 1713 4588 4591
subst 4556 5 208 2212 4592
mp 4549 4552 4593
mp 966 3078 4594
mp 3074 4595 2855
intro 4596
mp 758 2293 4597
= 592 17
imp 4599 89
all 4600
imp 4601 89
= 3510 127
imp 4603 89
all 4604
imp 4605 89
imp 136 3904
imp 4606 4607
= 3969 17
imp 4609 89
all 4610
imp 4611 89
= 3969 5
imp 4613 89
all 4614
imp 4615 89
imp 123 4616
imp 4612 4617
all 4618
spec 140 313 2212
spec 4619 5 4620
spec 4608 17 4621
= 3510 17
imp 4623 89
all 4624
imp 4625 89
imp 123 3904
imp 4626 4627
spec 4619 1 4620
spec 4628 5 4629
imp 393 89
spec 589 1 2212
spec 588 127 4632
+ 17 51
= 59 4634
imp 4635 89
all 4636
imp 4637 89
= 70 150
imp 4639 89
all 4640
imp 4641 89
imp 4642 846
imp 2029 4643
spec 1093 1 2212
spec 1092 5 4645
spec 4644 51 4646
mp 298 4647 2212
+ 5 51
= 183 1
+ 51 5
= 1 4634
= 25 42
spec 15 5 2212
spec 4653 51 4654
refl 4649
law 4656
subst 4652 4649 4651 4655 4657
= 4634 1
+ 5 0
s 4660
+ 17 0
s 4662
= 4663 208
add0 5
law 4665
refl 4661
law 4667
subst 4664 4660 5 4666 4668
addS 5 0
law 4670
subst 4659 4661 6 4669 4671
subst 4652 4649 6 4672 4657
subst 4650 4649 4651 4655 4673
subst 4650 4651 4649 4658 4674
subst 2369 6 4649 4675 2212
imp 527 2241
imp 2241 527
imp 4678 89
imp 4677 4679
imp 4680 89
imp 972 4681
spec 4682 1 2212
mp 972 4683 2212
mp 1462 2212 2212
intro 4685
intro 4686
mp 1464 4684 4687
intro 4688
dne 4689
mp 393 4690 2212
subst 846 17 4649 4676 4691
mp 4638 4648 4692
mp 960 3193 4693
intro 4694
mp 4631 4633 4695
mp 3673 4630 4696
spec 945 1 2212
spec 944 5 4698
mp 298 4699 2212
= 2128 183
imp 4701 89
all 4702
imp 4703 89
spec 4550 5 4551
= 4557 127
imp 4706 89
all 4707
imp 4708 89
spec 4567 17 4568
= 2128 142
imp 4711 89
all 4712
imp 4713 89
imp 4709 4714
imp 4714 4709
imp 4716 89
imp 4715 4717
spec 4682 2112 2212
mp 2127 4719 2212
mp 4716 2212 2212
intro 4721
intro 4722
mp 4718 4720 4723
intro 4724
dne 4725
mp 4714 4726 2212
mp 4709 4710 4727
mp 1341 4728 2368
subst 4556 17 6 2212 4729
mp 4704 4705 4730
mp 979 4421 4731
mp 255 4419 4732
mp 4418 4733 4424
intro 4734
mp 1713 4700 4735
mp 219 4697 4736
mp 4602 4622 4737
subst 1026 17 6 2212 2365
spec 117 5 2212
subst 136 6 17 4739 4740
mp 405 4738 4741
intro 4742
mp 298 4743 2833
intro 4744
mp 972 4745 2841
intro 4746
mp 1811 4747 2212
mp 1673 2212 4748
intro 4749
gen 4750
mp 1813 4598 4751
intro 4752
dne 4753
mp 2273 2212 4754
intro 4755
gen 4756
mp 211 4545 4757
intro 4758
dne 4759
intro 4760
intro 4761
intro 4762
gen 4763
gen 4764
mp 2139 4543 4765
intro 4766
imp 2120 89
imp 972 4768
imp 4769 89
imp 4770 89
all 4771
= 2112 51
imp 4773 89
spec 1815 2112 2212
= 51 2112
spec 3076 2112 3077
spec 117 747 2212
mp 2116 4777 4778
refl 2112
law 4780
subst 2121 2112 51 2212 4781
mp 4776 4779 4782
intro 4783
mp 4774 4775 4784
imp 2121 89
= 1578 2112
imp 4787 89
all 4788
imp 4789 89
= 2112 1799
imp 4791 89
all 4792
imp 4793 89
spec 2110 2112 2212
* 747 51
+ 4796 51
= 2112 4797
spec 4792 51 2212
= 2112 1
+ 51 51
+ 51 4801
= 1 4797
= 4797 1
+ 4801 51
+ 4801 1
+ 51 246
= 4806 4807
+ 4651 1
+ 51 8
= 4809 4810
all 4811
spec 23 51 2212
spec 4812 51 4813
spec 4808 51 4814
+ 1 51
= 4797 4816
= 4796 1
* 4801 51
= 4819 1
+ 1595 1595
= 4821 1
+ 51 1595
= 4823 246
spec 56 51 2212
refl 4823
law 4826
subst 4824 1595 51 4825 4827
+ 1 1595
= 4821 4829
refl 4821
law 4831
subst 4830 1595 51 4825 4832
subst 4822 4823 4801 4828 4833
* 4801 1
+ 55 55
= 4835 4836
* 4651 1
+ 55 59
= 4838 4839
all 4840
spec 80 51 2212
spec 4841 51 4842
spec 4837 51 4843
subst 4820 4821 4801 4834 4844
= 4796 52
= 1 4801
= 4801 1
+ 51 0
s 4849
= 4850 208
add0 51
law 4852
refl 4850
law 4854
subst 4851 4849 51 4853 4855
addS 51 0
law 4857
subst 4848 4850 747 4856 4858
refl 4801
law 4860
subst 4847 4801 747 4859 4861
refl 4796
law 4863
subst 4846 747 4801 4862 4864
subst 4818 4819 4801 4845 4865
refl 4797
law 4867
subst 4817 4796 4801 4866 4868
subst 4804 4805 4802 4815 4869
subst 4803 4797 4802 4870 4868
s 4801
= 1 4805
= 4805 1
+ 4801 0
s 4875
= 4876 208
add0 4801
law 4878
refl 4876
law 4880
subst 4877 4875 4801 4879 4881
addS 4801 0
law 4883
subst 4874 4876 4872 4882 4884
refl 4805
law 4886
subst 4873 4805 4872 4885 4887
= 2112 208
subst 4889 747 4801 4862 4781
subst 4800 4872 4805 4888 4890
subst 4800 4805 4802 4815 4891
subst 4800 4802 4797 4871 4892
mp 4798 4799 4893
intro 4894
mp 4794 4795 4895
subst 2120 1 747 2212 2212
mp 4790 4896 4897
intro 4898
dne 4899
intro 4900
= 8 747
imp 4902 89
all 4903
imp 4904 89
spec 229 1 2212
spec 228 747 4906
= 7 2112
imp 4908 89
all 4909
imp 4910 89
spec 282 1 2212
spec 281 747 4912
= 8 2112
imp 4914 89
all 4915
imp 4916 89
spec 225 1 2212
spec 224 2112 4918
= 2112 0
imp 4920 89
spec 944 2112 4698
mp 2120 4922 2212
= 0 2112
= 246 2112
imp 4925 89
all 4926
imp 4927 89
spec 2360 2112 2361
spec 250 747 2212
mp 4928 4929 4930
subst 2121 2112 0 2212 4781
mp 4924 4931 4932
intro 4933
mp 4921 4923 4934
mp 4917 4919 4935
mp 4786 4936 2212
mp 4911 4913 4937
mp 4905 4907 4938
mp 966 4939 3084
mp 1783 4901 4940
mp 2127 2212 4941
intro 4942
subst 972 1 2112 2212 2212
mp 2127 2212 4944
intro 4945
mp 4786 4943 4946
intro 4947
dne 4948
intro 4949
mp 2120 2212 2212
intro 4951
intro 4952
mp 4769 2212 4953
intro 4954
dne 4955
mp 2120 4950 4956
intro 4957
mp 4769 2212 2838
intro 4959
dne 4960
mp 972 4958 4961
intro 4962
mp 4770 4963 2212
mp 2127 2212 4964
intro 4965
gen 4966
mp 4772 4785 4967
intro 4968
dne 4969
mp 2127 4767 4970
intro 4971
spec 2107 1 2212
mp 2104 2212 2212
intro 4974
intro 4975
mp 2106 4973 4976
intro 4977
dne 4978
mp 2102 4979 2212
spec 1587 1 2212
mp 1584 2212 2212
intro 4982
intro 4983
mp 1586 4981 4984
intro 4985
dne 4986
mp 1582 4987 2212
mp 1577 4980 4988
intro 4989
intro 4990
gen 4991
mp 2111 4972 4992
intro 4993
imp 1817 206
+ 2084 1
= 4996 17
imp 4997 89
imp 1826 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 1822 5003
imp 5004 89
imp 4995 5005
imp 5006 89
imp 5007 89
all 5008
spec 1235 1 2212
spec 1234 747 5010
= 17 1799
imp 5012 89
all 5013
imp 5014 89
imp 1817 980
= 1827 127
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 1826 5021
imp 5022 89
imp 1822 5023
imp 5024 89
imp 5016 5025
imp 5026 89
imp 5027 89
all 5028
imp 2059 89
all 5030
imp 5031 89
spec 1062 5 2212
spec 5032 747 5033
= 17 2085
spec 1801 5 2212
* 747 17
+ 5037 51
= 1 5038
= 5038 1
imp 1817 1045
+ 5037 1
= 5042 127
imp 5043 89
imp 1826 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 1822 5049
imp 5050 89
imp 5041 5051
imp 5052 89
imp 1817 1025
* 747 127
+ 5055 1
= 5056 142
imp 5057 89
imp 1826 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 1822 5063
imp 5064 89
imp 5054 5065
imp 5066 89
imp 1817 1026
= 1827 142
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 1826 5073
imp 5074 89
imp 1822 5075
imp 5076 89
imp 5068 5077
imp 5078 89
imp 5079 5043
imp 5067 5080
= 5042 394
imp 5082 89
imp 1826 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 1822 5088
imp 5089 89
imp 5041 5090
imp 5091 89
imp 1817 2578
= 1827 394
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 1826 5098
imp 5099 89
imp 1822 5100
imp 5101 89
imp 5093 5102
imp 5103 89
= 4996 142
imp 5104 5105
imp 5092 5106
all 5107
= 1210 542
imp 5109 89
imp 1209 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 523 5115
imp 5116 89
imp 1205 5117
imp 5118 89
imp 1025 2609
= 1028 542
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 453 5125
imp 5126 89
imp 523 5127
imp 5128 89
imp 5120 5129
imp 5130 89
= 1011 394
imp 5131 5132
imp 5119 5133
all 5134
all 5135
spec 1276 17 2212
spec 5136 747 5137
spec 5108 5 5138
spec 5081 1 5139
mp 5053 5140 2212
mp 5027 5141 2212
= 5038 5042
imp 5079 757
= 127 1573
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5144
imp 5149 5150
imp 5150 5149
imp 5152 89
imp 5151 5153
spec 2082 17 2212
mp 5151 2212 2212
intro 5156
intro 5157
mp 5154 5155 5158
intro 5159
dne 5160
mp 5149 5161 2212
spec 5144 1 5162
mp 5027 5163 2212
subst 770 1 51 5164 2854
refl 2085
law 5166
subst 5143 51 1 5165 5167
subst 5040 4996 17 5142 5168
subst 5039 2085 17 5169 5167
mp 5035 5036 5170
intro 5171
mp 1803 2212 5172
intro 5173
gen 5174
mp 5029 5034 5175
intro 5176
dne 5177
mp 5015 2212 5178
intro 5179
gen 5180
mp 5009 5011 5181
intro 5182
dne 5183
intro 5184
mp 2103 2212 5185
= 17 1573
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
subst 980 5 1799 2212 3627
spec 2097 1 2212
subst 2075 1799 5 5192 5193
mp 5191 2212 5194
intro 5195
gen 5196
mp 2101 2212 5197
intro 5198
dne 5199
intro 5200
mp 2104 5186 5201
intro 5202
gen 5203
mp 2108 4994 5204
intro 5205
spec 2091 1 2212
imp 2096 2090
imp 2090 2096
imp 5209 89
imp 5208 5210
spec 1587 1799 2212
mp 5208 2212 2212
intro 5213
intro 5214
mp 5211 5212 5215
intro 5216
dne 5217
mp 2096 5218 2212
mp 2090 5207 5219
intro 5220
gen 5221
mp 2098 5206 5222
intro 5223
= 1578 5038
imp 5225 89
spec 2088 5 2212
spec 5226 1 5227
mp 2086 5228 2212
mp 89 2212 5229
intro 5230
gen 5231
mp 2088 2212 5232
intro 5233
dne 5234
intro 5235
gen 5236
mp 2092 5224 5237
intro 5238
imp 219 89
s 5038
+ 5241 1
= 5242 5038
imp 5243 89
all 5244
imp 5245 89
spec 196 2085 2212
+ 5038 1
= 5248 5038
imp 5249 89
all 5250
imp 5251 89
+ 5055 51
s 5253
+ 5254 1
= 5255 5253
imp 5256 89
all 5257
imp 5258 89
+ 5253 1
= 5260 5
imp 5261 89
all 5262
imp 5263 89
= 5255 5
imp 5265 89
all 5266
imp 5267 89
imp 5264 5268
imp 5259 5269
* 747 142
+ 5271 51
s 5272
+ 5273 1
= 5274 17
imp 5275 89
all 5276
imp 5277 89
= 5274 5
imp 5279 89
all 5280
imp 5281 89
imp 123 5282
imp 5278 5283
all 5284
s 2085
spec 140 5286 2212
spec 5285 2085 5287
spec 5270 2085 5288
* 747 183
+ 5290 1
= 5291 5038
imp 5292 89
all 5293
imp 5294 89
= 5242 5290
imp 5296 89
all 5297
imp 5298 89
* 747 313
= 5255 5300
imp 5301 89
all 5302
imp 5303 89
+ 5300 1
= 5305 5
imp 5306 89
all 5307
imp 5308 89
imp 5309 5268
imp 5304 5310
* 747 6
spec 5285 5312 5287
spec 5311 2085 5313
= 5286 5312
= 5241 1
imp 5316 5268
spec 125 5286 2212
spec 5317 5312 5318
+ 5 5
+ 51 5320
+ 51 5321
= 1 5290
= 5290 1
* 4801 4651
+ 51 17
* 4801 5326
= 5327 1
+ 4651 4651
+ 5326 5326
= 5330 1
+ 5 4651
+ 51 5332
+ 17 5326
+ 51 5334
= 5335 246
+ 17 246
+ 51 25
= 5337 5338
+ 127 8
+ 5 128
= 5340 5341
all 5342
spec 34 5 2212
spec 5343 51 5344
spec 5339 5 5345
refl 5333
law 5347
subst 5336 5332 5321 5346 5348
+ 5326 1
= 5350 5338
spec 4812 5 4813
spec 5351 4651 5352
subst 5331 5333 5322 5349 5353
* 51 4651
+ 5355 5355
* 51 5326
+ 5357 5357
= 5358 1
+ 4651 5355
+ 5326 5357
= 5361 5350
= 5357 1
* 51 5
+ 1595 5364
+ 1595 2317
= 5366 1
+ 51 5364
+ 51 2317
= 5369 246
spec 56 5 2212
refl 5368
law 5372
subst 5370 5364 5 5371 5373
+ 1 2317
= 5366 5375
refl 5365
law 5377
subst 5376 1595 51 4825 5378
subst 5367 5368 4651 5374 5379
* 51 246
+ 1595 55
= 5381 5382
* 51 8
+ 5364 55
= 5384 5385
all 5386
spec 74 51 2212
spec 5387 51 5388
spec 5383 5 5389
subst 5363 5365 4651 5380 5390
refl 5360
law 5392
subst 5362 5355 4651 5391 5393
+ 1 5357
= 5358 5395
refl 5356
law 5397
subst 5396 5355 4651 5391 5398
subst 5359 5360 5329 5394 5399
spec 4837 4651 4843
subst 5328 5356 5329 5400 5401
subst 5328 5329 5322 5354 5402
* 4801 6
* 4801 183
= 5405 4835
refl 5404
law 5407
subst 5406 6 4651 4674 5408
= 5290 3447
refl 5312
law 5411
subst 5410 747 4801 4862 5412
subst 5324 5404 5325 5409 5413
subst 5324 5325 5322 5403 5414
subst 5323 5312 5322 5415 5412
+ 5321 51
+ 17 17
+ 51 5418
+ 5419 51
= 5420 1
+ 5320 51
+ 51 5422
+ 5418 51
+ 51 5424
= 5425 246
= 5424 1
+ 5 4649
+ 17 4634
= 5429 25
refl 5428
law 5431
subst 5430 4649 4651 4655 5432
+ 5418 1
+ 17 25
= 5434 5435
= 174 5340
all 5437
spec 23 5 2212
spec 5438 5 5439
spec 5436 51 5440
subst 5427 5428 5332 5433 5441
subst 5427 5332 5321 5346 5442
refl 5423
law 5444
subst 5426 5422 5321 5443 5445
+ 5419 1
+ 51 5434
= 5447 5448
spec 4812 5320 4813
spec 5449 51 5450
subst 5421 5423 5322 5446 5451
s 5321
= 1 5420
+ 5321 0
s 5455
+ 5419 0
s 5457
= 5458 208
add0 5321
law 5460
refl 5456
law 5462
subst 5459 5455 5321 5461 5463
addS 5321 0
law 5465
subst 5421 5456 5453 5464 5466
refl 5417
law 5468
subst 5454 5417 5453 5467 5469
= 5241 208
= 5038 4816
= 5037 1
* 4801 5
* 4801 17
= 5475 1
+ 5364 5364
+ 2317 2317
= 5478 1
+ 5 5364
+ 17 2317
= 5481 25
refl 5480
law 5483
subst 5482 5364 5 5371 5484
= 5478 5375
refl 5477
law 5487
subst 5486 5364 5 5371 5488
subst 5479 5480 5320 5485 5489
spec 4837 5 4843
subst 5476 5477 5320 5490 5491
= 5037 2648
refl 2084
law 5494
subst 5493 747 4801 4862 5495
subst 5473 5474 5320 5492 5496
subst 5472 2084 5320 5497 5167
subst 5040 5422 5321 5443 5498
refl 5286
law 5500
subst 5471 2085 5321 5499 5501
subst 5316 5453 5417 5470 5502
subst 5316 5417 5322 5452 5503
subst 5316 5322 5312 5416 5504
mp 5315 5319 5505
mp 5299 5314 5506
= 4996 5038
imp 5508 89
all 5509
imp 5510 89
= 5291 2084
imp 5512 89
all 5513
imp 5514 89
= 5305 5037
imp 5516 89
all 5517
imp 5518 89
= 5042 5
imp 5520 89
all 5521
imp 5522 89
imp 5523 5309
imp 5519 5524
* 747 591
+ 5526 1
= 5527 17
imp 5528 89
all 5529
imp 5530 89
= 5527 5
imp 5532 89
all 5533
imp 5534 89
imp 123 5535
imp 5531 5536
all 5537
spec 140 5312 2212
spec 5538 1578 5539
spec 5525 2085 5540
= 5305 2084
imp 5542 89
all 5543
imp 5544 89
imp 2277 5545
imp 1778 5546
= 5042 2084
imp 5548 89
all 5549
imp 5550 89
imp 123 5551
imp 1778 5552
all 5553
= 5042 163
imp 5555 89
all 5556
imp 5557 89
imp 123 5558
imp 1443 5559
all 5560
all 5561
spec 172 747 2212
spec 5562 747 5563
spec 5554 6 5564
spec 5547 1 5565
spec 107 747 2212
mp 1778 5566 5567
spec 588 5 4632
mp 5240 5569 2212
mp 201 5568 5570
mp 5515 5541 5571
= 2084 1
imp 5573 5523
spec 125 1578 2212
spec 5574 2085 5575
mp 2086 5576 2212
mp 5511 5572 5577
mp 5295 5507 5578
mp 5246 5289 5579
spec 107 2085 2212
mp 5252 5580 5581
mp 5246 5247 5582
mp 89 2212 5583
intro 5584
s 5037
+ 5586 1
= 5587 5037
imp 5588 89
all 5589
imp 5590 89
spec 196 2084 2212
= 5042 5037
imp 5593 89
all 5594
imp 5595 89
s 5055
+ 5597 1
= 5598 5055
imp 5599 89
all 5600
imp 5601 89
= 5056 5
imp 5603 89
all 5604
imp 5605 89
= 5598 5
imp 5607 89
all 5608
imp 5609 89
imp 5606 5610
imp 5602 5611
s 5271
+ 5613 1
= 5614 17
imp 5615 89
all 5616
imp 5617 89
= 5614 5
imp 5619 89
all 5620
imp 5621 89
imp 123 5622
imp 5618 5623
all 5624
s 2084
spec 140 5626 2212
spec 5625 2084 5627
spec 5612 2084 5628
= 4996 5037
imp 5630 89
all 5631
imp 5632 89
= 5587 2084
imp 5634 89
all 5635
imp 5636 89
= 5598 5037
imp 5638 89
all 5639
imp 5640 89
imp 5523 5610
imp 5641 5642
spec 5625 1578 5627
spec 5643 2084 5644
= 5626 1578
= 5586 1
imp 5647 5610
spec 125 5626 2212
spec 5648 1578 5649
= 1 2084
refl 1578
law 5652
subst 5651 1578 2085 2212 5653
subst 5039 2085 5321 5499 5167
s 5320
= 1 5424
+ 5320 0
s 5658
+ 5418 0
s 5660
= 5661 208
add0 5320
law 5663
refl 5659
law 5665
subst 5662 5658 5320 5664 5666
addS 5320 0
law 5668
subst 5427 5659 5656 5667 5669
refl 5422
law 5671
subst 5657 5422 5656 5670 5672
= 5586 208
refl 5626
law 5675
subst 5674 2084 5320 5497 5676
subst 5647 5656 5422 5673 5677
subst 5647 5422 5321 5443 5678
subst 5647 5321 2085 5655 5679
subst 5647 2085 1578 5654 5680
mp 5646 5650 5681
mp 5637 5645 5682
spec 5554 1 5564
spec 5553 5 5684
mp 1778 5685 5567
mp 219 5686 2212
mp 5633 5683 5687
mp 5591 5629 5688
spec 107 2084 2212
mp 5596 5689 5690
mp 5591 5592 5691
mp 89 2212 5692
intro 5693
mp 5240 5585 5694
intro 5695
dne 5696
intro 5697
gen 5698
gen 5699
mp 2089 5239 5700
intro 5701
imp 5027 1839
spec 1841 5 2212
spec 5703 1 5704
mp 1838 5705 2212
= 1578 17
imp 5707 89
all 5708
imp 5709 89
imp 5190 5710
imp 5710 5190
imp 5712 89
imp 5711 5713
spec 1587 5 2212
mp 5712 2212 2212
intro 5716
intro 5717
mp 5714 5715 5718
intro 5719
dne 5720
imp 206 5710
imp 5710 206
imp 5723 89
imp 5722 5724
= 1578 127
imp 5726 89
all 5727
imp 5728 89
imp 206 5729
imp 5729 206
imp 5731 89
imp 5730 5732
imp 5733 89
imp 5027 5734
imp 206 2298
imp 2298 206
imp 5737 89
imp 5736 5738
imp 5739 89
imp 2059 5740
all 5741
spec 2037 5 2212
spec 5742 747 5743
spec 5735 1 5744
mp 1838 5745 2212
mp 5722 2212 2212
intro 5747
intro 5748
mp 5725 5746 5749
intro 5750
dne 5751
mp 206 5752 2212
mp 5710 5721 5753
mp 5190 2212 5754
intro 5755
mp 207 5706 5756
intro 5757
gen 5758
intro 5759
mp 2078 2212 5760
imp 1838 89
all 5762
spec 1062 1 2212
spec 1061 747 5764
= 0 51
= 246 51
imp 5767 89
all 5768
imp 5769 89
spec 2360 51 2361
spec 250 0 2212
mp 5770 5771 5772
imp 5027 757
spec 5774 1 2212
mp 1838 5775 2212
imp 5027 206
all 5777
imp 5190 5778
imp 5778 5190
imp 5780 89
imp 5779 5781
spec 2073 5 2212
mp 5779 2212 2212
intro 5784
intro 5785
mp 5782 5783 5786
intro 5787
dne 5788
mp 5190 5789 2212
spec 5777 1 5790
mp 1838 5791 2212
subst 770 1 0 5792 2854
subst 2352 1 51 5776 5793
mp 5766 5773 5794
mp 89 2212 5795
intro 5796
gen 5797
mp 5763 5765 5798
intro 5799
dne 5800
intro 5801
intro 5802
mp 2079 5761 5803
intro 5804
gen 5805
mp 2083 5702 5806
intro 5807
+ 17 2084
+ 0 1578
= 5809 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
+ 127 69
+ 0 70
= 5818 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 1058 206
all 5827
imp 259 5828
imp 5826 5829
spec 2065 1 2212
spec 2064 0 5831
spec 5830 747 5832
imp 1582 5817
spec 1180 747 2212
spec 5834 1 5835
mp 1583 2212 2212
intro 5837
intro 5838
mp 1586 4981 5839
intro 5840
dne 5841
mp 1577 5842 2212
mp 1582 5836 5843
mp 5817 5833 5844
= 4801 747
spec 1820 51 2212
refl 747
law 5848
subst 1783 747 4801 4862 5849
mp 5846 5847 5850
intro 5851
mp 1822 5845 5852
intro 5853
mp 2069 2212 5854
imp 5817 1582
spec 1110 747 2212
spec 5856 1 5857
+ 127 2084
= 5859 5810
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
+ 142 2084
+ 17 1578
= 5867 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
spec 5777 1 2212
mp 1838 5876 2212
+ 127 1578
= 5809 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 5859 5868
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 5885
all 5893
spec 1167 747 2212
spec 5894 1 5895
spec 5893 5 5896
+ 142 1578
= 5809 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5027 5905
+ 394 268
= 1100 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 2059 5914
all 5915
spec 1288 5 2212
spec 5916 747 5917
spec 5906 1 5918
mp 1838 5919 2212
mp 5885 5897 5920
subst 5875 1 0 5877 5921
mp 5866 2212 5922
intro 5923
gen 5924
mp 5763 5765 5925
intro 5926
dne 5927
mp 5817 5858 5928
mp 1582 4987 5929
intro 5930
mp 2070 5855 5931
intro 5932
gen 5933
mp 2074 5808 5934
intro 5935
imp 1209 119
imp 1296 5937
imp 1131 5938
all 5939
spec 1909 5 2212
spec 5940 1 5941
spec 1907 17 5942
+ 394 163
= 5944 1278
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
+ 542 1147
= 1146 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
+ 542 1145
= 5960 1148
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 1155
imp 5959 5968
+ 142 1970
+ 127 1972
= 5970 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
+ 127 1970
+ 17 1972
= 5979 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
= 5970 5980
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5987 5994
imp 5978 5995
all 5996
all 5997
spec 1143 5 2212
spec 5998 1 5999
spec 1141 127 6000
spec 5969 17 6001
imp 1025 2578
= 1028 394
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 453 6008
imp 6009 89
imp 523 6010
imp 6011 89
imp 6003 6012
imp 6013 89
= 1156 5952
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6014 6021
imp 1045 2609
= 1047 542
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 409 6028
imp 6029 89
imp 255 6030
imp 6031 89
imp 6023 6032
imp 6033 89
+ 549 268
= 1100 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6034 6042
all 6043
spec 1288 127 2212
spec 6044 5 6045
spec 6022 1 6046
mp 2059 6047 2212
mp 5914 6002 6048
mp 5951 6049 2212
mp 1285 5943 6050
mp 2056 2212 2212
intro 6052
intro 6053
mp 2058 2212 6054
intro 6055
dne 6056
= 246 313
imp 6058 89
all 6059
imp 6060 89
= 246 591
imp 6062 89
all 6063
imp 6064 89
imp 3673 259
imp 6065 6066
spec 4261 183 4262
spec 6067 5 6068
imp 112 250
spec 190 0 2212
spec 6070 17 6071
spec 112 17 2212
mp 3165 6072 6073
mp 6061 6069 6074
mp 2273 6075 2212
mp 255 6057 6076
mp 409 2212 2212
intro 6078
intro 6079
mp 2054 6077 6080
intro 6081
dne 6082
mp 409 6051 6083
mp 2273 6084 2212
intro 6085
gen 6086
intro 6087
intro 6088
gen 6089
gen 6090
gen 6091
mp 2066 5936 6092
intro 6093
+ 142 163
= 6095 1101
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
+ 0 1147
= 1156 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 850
spec 1110 5 2212
spec 6111 17 6112
+ 394 1145
= 6114 1148
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
+ 17 1112
= 6122 1115
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 1131 6129
all 6130
spec 1167 5 2212
spec 6131 1 6132
spec 1165 17 6133
+ 394 1147
= 1156 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 1039 6142
imp 1045 2578
= 1047 394
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 409 6149
imp 6150 89
imp 255 6151
imp 6152 89
imp 6144 6153
imp 6154 89
+ 542 268
= 1100 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6155 6163
all 6164
spec 1288 17 2212
spec 6165 5 6166
spec 6143 1 6167
mp 1058 6168 2212
mp 1285 6134 6169
subst 6121 1 0 2212 6170
mp 6102 6113 6171
intro 6172
mp 2030 2212 6173
imp 1025 206
= 1028 0
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 453 6180
imp 6181 89
imp 523 6182
imp 6183 89
imp 6175 6184
imp 6185 89
imp 6186 89
all 6187
imp 2022 89
all 6189
imp 6190 89
spec 1062 0 2212
spec 6191 5 6192
imp 1290 206
+ 1147 5
= 6195 0
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 1209 6200
imp 6201 89
imp 389 6202
imp 6203 89
imp 6194 6204
imp 6205 89
imp 6206 206
spec 2024 17 2212
spec 6207 1 6208
mp 6186 6209 2212
= 6114 6103
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 119
imp 119 6217
imp 6219 89
imp 6218 6220
= 17 142
imp 1290 6222
= 695 142
imp 6224 89
all 6225
imp 6226 89
+ 1147 127
= 6228 394
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6227 6233
imp 6234 89
imp 389 6235
imp 6236 89
imp 6223 6237
imp 6238 89
+ 542 1112
+ 0 1114
= 6240 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 1253
imp 1253 6248
imp 6250 89
imp 6249 6251
imp 6252 89
imp 6206 6253
imp 6239 6254
= 5 394
imp 1938 6256
= 1945 542
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 541 6262
imp 6263 89
imp 1944 6264
imp 6265 89
imp 6257 6266
imp 6267 89
imp 1938 206
= 1958 0
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 1246 6274
imp 6275 89
imp 1944 6276
imp 6277 89
imp 6269 6278
imp 6279 89
+ 549 1970
+ 0 1972
= 6281 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 119
imp 119 6289
imp 6291 89
imp 6290 6292
imp 6293 89
imp 6280 6294
imp 6268 6295
all 6296
= 394 0
= 5 542
imp 6298 6299
= 246 542
imp 6301 89
all 6302
imp 6303 89
+ 1972 17
= 6305 549
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 713 6310
imp 6311 89
imp 6304 6312
imp 6313 89
imp 6300 6314
imp 6315 89
imp 6298 980
= 7 542
imp 6318 89
all 6319
imp 6320 89
+ 1972 5
= 6322 127
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6321 6327
imp 6328 89
imp 6304 6329
imp 6330 89
imp 6317 6331
imp 6332 89
* 549 5
+ 720 6334
* 549 1
+ 142 6336
= 6335 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 119
imp 119 6344
imp 6346 89
imp 6345 6347
imp 6348 89
imp 6333 6349
imp 6316 6350
all 6351
all 6352
= 542 0
imp 6354 1939
= 246 549
imp 6356 89
all 6357
imp 6358 89
= 184 549
imp 6360 89
all 6361
imp 6362 89
+ 6336 17
= 6364 142
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
imp 6359 6371
imp 6372 89
imp 6355 6373
imp 6374 89
imp 6354 980
= 7 549
imp 6377 89
all 6378
imp 6379 89
+ 6336 5
= 6381 127
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6380 6386
imp 6387 89
imp 6359 6388
imp 6389 89
imp 6376 6390
imp 6391 89
* 720 5
+ 394 6393
* 720 1
+ 142 6395
= 6394 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 119
imp 119 6403
imp 6405 89
imp 6404 6406
imp 6407 89
imp 6392 6408
imp 6375 6409
all 6410
all 6411
all 6412
spec 1991 17 2212
spec 6413 127 6414
spec 6353 0 6415
spec 6297 5 6416
spec 6255 1 6417
mp 2005 6418 2212
mp 6186 6419 2212
mp 6218 2212 2212
intro 6421
intro 6422
mp 6221 6420 6423
intro 6424
dne 6425
= 6122 6241
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 2597 6433
spec 1180 17 2212
spec 6434 127 6435
mp 1354 6436 2212
mp 6217 6426 6437
subst 1253 1 0 6210 6438
mp 1045 2212 6439
intro 6440
gen 6441
mp 6188 6193 6442
intro 6443
dne 6444
intro 6445
mp 2031 6174 6446
intro 6447
intro 6448
gen 6449
gen 6450
gen 6451
mp 2038 6094 6452
intro 6453
= 0 0
imp 1045 6455
+ 70 0
= 6457 0
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 255 6462
imp 6463 89
imp 255 6464
imp 6465 89
imp 6456 6466
imp 6467 89
= 1994 0
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 1904 6473
imp 6474 89
imp 523 6475
imp 6476 89
imp 1205 6477
imp 6478 89
imp 6186 119
imp 6479 6480
imp 1290 1045
= 1297 0
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 1296 6487
imp 6488 89
imp 389 6489
imp 6490 89
imp 6482 6491
imp 6492 89
imp 6206 119
imp 6493 6494
all 6495
all 6481
all 6497
spec 2010 0 2212
spec 6498 5 6499
spec 6496 1 6500
spec 6481 0 6501
mp 2022 6502 2212
intro 2385
mp 6456 2212 6504
mp 255 2212 2212
+ 2371 0
= 6507 0
spec 6459 0 2212
* 17 0
+ 6510 0
= 6511 1
+ 0 0
add0 0
law 6514
+ 1 0
= 6511 6516
refl 6507
law 6518
subst 6517 2371 0 2373 6519
subst 6512 6513 0 6515 6520
mp 6508 6509 6521
intro 6522
mp 6461 6506 6523
intro 6524
intro 6525
mp 6465 6505 6526
intro 6527
mp 6468 6503 6528
intro 6529
gen 6530
gen 6531
mp 2025 6454 6532
intro 6533
imp 6227 1996
imp 6535 89
= 1297 394
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 1296 6541
imp 6542 89
imp 798 6538
imp 6544 89
imp 3757 89
imp 119 6546
= 592 394
imp 6548 89
all 6549
imp 6550 89
+ 1145 127
= 6552 394
imp 6553 89
imp 6551 6554
imp 6555 89
= 3510 542
imp 6557 89
all 6558
imp 6559 89
* 394 17
+ 6561 142
= 6562 542
imp 6563 89
imp 6560 6564
imp 6565 89
+ 1112 1
= 6567 542
imp 6568 89
imp 6321 6569
imp 6570 89
= 142 1
imp 6572 89
imp 37 6573
imp 6574 89
imp 6571 6575
imp 6566 6576
= 3969 549
imp 6578 89
all 6579
imp 6580 89
* 542 127
+ 6582 394
= 6583 549
imp 6584 89
imp 6581 6585
imp 6586 89
+ 1970 1
= 6588 549
imp 6589 89
imp 6380 6590
imp 6591 89
= 394 1
imp 6593 89
imp 1252 6594
imp 6595 89
imp 6592 6596
imp 6587 6597
all 6598
* 549 142
+ 6600 17
= 6601 720
imp 6602 89
imp 3577 6603
imp 6604 89
= 7 720
imp 6606 89
all 6607
imp 6608 89
+ 6334 1
= 6610 720
imp 6611 89
imp 6609 6612
imp 6613 89
= 142 5
imp 6615 1254
imp 6616 89
imp 6614 6617
imp 6605 6618
all 6619
all 6620
* 720 127
+ 6622 17
= 6623 902
imp 6624 89
imp 4019 6625
imp 6626 89
= 7 902
imp 6628 89
all 6629
imp 6630 89
+ 6393 1
= 6632 902
imp 6633 89
imp 6631 6634
imp 6635 89
imp 6636 1256
imp 6627 6637
all 6638
all 6639
all 6640
= 1238 3320
imp 6642 89
imp 798 6643
imp 6644 89
= 1247 3320
imp 6646 89
imp 1246 6647
imp 6648 89
imp 6649 1256
imp 6645 6650
all 6651
all 6652
all 6653
all 6654
spec 1263 394 2212
spec 6655 142 6656
spec 6641 5 6657
spec 6621 127 6658
spec 6599 1 6659
spec 6577 17 6660
mp 6556 6661 2212
mp 6545 6662 2212
mp 3757 2212 2212
intro 6664
intro 6665
mp 6547 6663 6666
intro 6667
dne 6668
intro 6669
mp 798 2212 2212
mp 6537 6671 2212
intro 6672
mp 6545 6670 6673
mp 3757 2212 6674
intro 6675
gen 6676
mp 6539 2212 6677
intro 6678
dne 6679
intro 6680
mp 6540 2212 2212
intro 6682
intro 6683
mp 6542 2212 6684
intro 6685
dne 6686
mp 6540 6681 6687
intro 6688
mp 1296 2212 2212
intro 6690
intro 6691
mp 6542 2212 6692
intro 6693
dne 6694
mp 1296 6689 6695
intro 6696
= 5 142
imp 1290 6698
imp 389 6543
imp 6700 89
imp 6699 6701
mp 6700 2212 2212
intro 6703
intro 6704
mp 6702 2212 6705
intro 6706
dne 6707
imp 2705 89
= 2 142
imp 6710 89
all 6711
imp 6712 89
spec 2355 127 2356
spec 112 127 2212
mp 6713 6714 6715
subst 206 0 127 2212 2385
mp 1290 2212 6717
intro 6718
mp 6709 6716 6719
mp 389 6708 6720
mp 6543 6697 6721
intro 6722
mp 6227 2212 2212
mp 1995 6724 2212
intro 6725
mp 6536 6723 6726
mp 37 2212 6727
intro 6728
gen 6729
mp 1997 2212 6730
intro 6731
dne 6732
intro 6733
mp 1998 2212 2212
intro 6735
intro 6736
mp 2000 2212 6737
intro 6738
dne 6739
mp 1998 6734 6740
intro 6741
mp 1904 2212 2212
intro 6743
intro 6744
mp 2000 2212 6745
intro 6746
dne 6747
mp 1904 6742 6748
intro 6749
mp 2002 2212 2212
intro 6751
intro 6752
mp 2004 2212 6753
intro 6754
dne 6755
imp 2359 89
spec 2355 17 2356
mp 3165 6758 6073
subst 206 0 17 2212 2385
mp 1025 2212 6760
intro 6761
mp 6757 6759 6762
mp 523 6756 6763
mp 2001 6750 6764
mp 119 2212 6765
intro 6766
mp 1027 2212 2212
intro 6768
intro 6769
mp 1038 2212 6770
intro 6771
dne 6772
mp 1025 6773 2212
subst 770 1 127 6774 2854
mp 1993 2212 2212
intro 6776
intro 6777
mp 2004 2212 6778
intro 6779
dne 6780
mp 1025 6781 2212
subst 1253 127 1 6775 6782
mp 119 2212 6783
intro 6784
mp 1341 6767 6785
intro 6786
dne 6787
intro 6788
intro 6789
gen 6790
gen 6791
gen 6792
gen 6793
mp 2011 6534 6794
intro 6795
imp 1938 89
+ 142 6334
+ 17 6336
= 6798 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6321 1253
imp 1523 6807
imp 6806 6808
+ 127 6393
+ 17 6395
= 6810 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6380 119
imp 6363 6819
imp 6818 6820
all 6821
spec 1909 142 2212
spec 6822 5 6823
spec 6809 1 6824
= 1971 5980
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
+ 394 1972
= 5979 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
+ 542 6336
= 6798 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
+ 542 6334
= 6849 6799
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 6806
imp 6848 6857
+ 127 6395
= 6394 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
= 6394 6811
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6818 6873
imp 6866 6874
all 6875
* 902 5
+ 142 6877
* 902 1
+ 127 6879
= 6878 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
+ 127 6877
+ 17 6879
= 6888 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
= 6878 6889
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6896 6903
imp 6887 6904
all 6905
all 6906
spec 1143 142 2212
spec 6907 5 6908
spec 6876 127 6909
spec 6858 1 6910
imp 6298 2578
= 6322 394
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6321 6917
imp 6918 89
imp 6304 6919
imp 6920 89
imp 6912 6921
imp 6922 89
+ 17 6334
= 6924 6841
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6923 6931
spec 6044 142 6045
spec 6932 5 6933
mp 1956 6934 2212
mp 6840 6911 6935
+ 394 6336
= 6849 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
+ 394 6334
= 6945 6799
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 6856
imp 6944 6953
+ 549 6393
= 6955 6859
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
= 6955 6811
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6818 6969
imp 6962 6970
all 6971
spec 6907 127 6908
spec 6972 17 6973
spec 6954 1 6974
mp 1980 6975 2212
+ 17 1970
= 6977 1973
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
+ 127 6334
= 6985 6799
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
+ 127 6336
= 6924 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 6992 7000
+ 17 6393
= 7002 6859
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 6818 7009
all 7010
spec 1167 142 2212
spec 7011 1 7012
spec 7001 17 7013
imp 6298 1026
= 6322 142
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 6321 7020
imp 7021 89
imp 6304 7022
imp 7023 89
imp 7015 7024
imp 7025 89
= 6924 6937
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7026 7033
spec 6165 142 6166
spec 7034 1 7035
mp 1969 7036 2212
mp 6984 7014 7037
mp 5994 6976 7038
mp 6832 6936 7039
mp 5987 6825 7040
mp 1953 2212 2212
intro 7042
intro 7043
mp 1955 2212 7044
intro 7045
dne 7046
= 0 142
imp 7048 89
= 2 394
imp 7050 89
all 7051
imp 7052 89
spec 2355 142 2356
spec 112 142 2212
mp 7053 7054 7055
subst 206 0 142 2212 2385
mp 1938 2212 7057
intro 7058
mp 7049 7056 7059
mp 1944 7047 7060
mp 541 2212 2212
intro 7062
intro 7063
mp 1951 7061 7064
intro 7065
dne 7066
mp 541 7041 7067
mp 1966 2212 2212
intro 7069
intro 7070
mp 1968 2212 7071
intro 7072
dne 7073
mp 1944 7074 7060
mp 1246 2212 2212
intro 7076
intro 7077
mp 1964 7075 7078
intro 7079
dne 7080
mp 1246 7068 7081
mp 119 2212 7082
intro 7083
mp 1957 2212 2212
intro 7085
intro 7086
mp 1968 2212 7087
intro 7088
dne 7089
mp 1938 7090 2212
subst 770 1 17 7091 2854
+ 394 1921
+ 142 48
= 7093 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 3757
imp 3757 7101
imp 7103 89
imp 7102 7104
+ 542 1921
= 7106 1923
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 6572
imp 6572 7113
imp 7115 89
imp 7114 7116
imp 7117 89
spec 1936 127 2212
spec 7118 17 7119
mp 7102 2212 2212
intro 7121
intro 7122
mp 7105 7120 7123
intro 7124
dne 7125
+ 542 69
+ 394 70
= 7127 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
subst 7135 142 0 2212 2212
mp 7101 7126 7136
subst 6572 17 1 7092 7137
mp 1940 2212 2212
intro 7139
intro 7140
mp 1955 2212 7141
intro 7142
dne 7143
mp 1938 7144 2212
subst 1253 127 1 7138 7145
mp 119 2212 7146
intro 7147
mp 6797 7084 7148
intro 7149
dne 7150
intro 7151
mp 1981 2212 7152
= 5979 1973
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
= 1971 5971
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
= 6849 6337
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 6806 6856
imp 7174 7175
spec 6972 5 6973
spec 7176 17 7177
= 6924 6337
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 6806 7185
spec 7011 5 7012
spec 7186 127 7187
mp 6840 7188 6935
mp 7167 7178 7189
subst 980 5 1 2212 3627
subst 7033 1 5 7191 7037
mp 7160 7190 7192
intro 7193
mp 1982 7153 7194
intro 7195
intro 7196
intro 7197
gen 7198
gen 7199
gen 7200
gen 7201
gen 7202
mp 1992 6796 7203
intro 7204
* 0 17
+ 142 7206
= 7207 1
= 1922 1
add0 17
law 7210
= 1922 128
spec 49 1 2212
refl 1923
law 7214
subst 7212 48 0 7213 7215
subst 7209 4662 17 7211 7216
subst 7208 1923 17 7217 2212
= 1 7207
+ 127 0
add0 127
law 7221
= 7207 143
spec 49 5 2212
refl 1922
law 7225
subst 7223 1921 0 7224 7226
subst 7208 7220 127 7222 7227
subst 7219 1922 127 7228 7226
subst 6572 1922 17 7218 7229
mp 3757 2212 7230
intro 7231
gen 7232
mp 1926 2212 7233
intro 7234
dne 7235
mp 37 2212 7236
intro 7237
gen 7238
mp 1929 2212 7239
intro 7240
dne 7241
intro 7242
mp 1931 2212 7243
+ 142 1921
= 7245 1923
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
+ 17 1921
= 7253 1923
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
spec 1919 0 2212
spec 7260 5 7261
subst 7252 5 1 2212 7262
intro 7263
mp 1932 7244 7264
intro 7265
gen 7266
gen 7267
mp 1937 7205 7268
intro 7269
+ 5 6510
+ 5 70
= 7271 7272
imp 7273 89
all 7274
imp 7275 89
spec 1916 0 2212
+ 1 2371
= 7278 7278
spec 7274 0 2212
refl 7278
law 7281
mp 7279 7280 7282
intro 7283
mp 7276 7277 7284
intro 7285
gen 7286
gen 7287
mp 1920 7270 7288
intro 7289
imp 294 1253
imp 136 7291
spec 229 5 2212
spec 7292 1 7293
+ 5 142
= 695 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 136
imp 1138 7300
+ 5 394
= 184 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 123
imp 5987 7307
all 7308
spec 1899 17 2212
spec 7309 5 7310
spec 7301 1 7311
mp 1155 7312 2212
= 128 1891
imp 7314 89
all 7315
imp 7316 89
imp 665 2277
imp 6227 7318
imp 123 3673
imp 4602 7320
all 7321
spec 140 6 2212
spec 7322 17 7323
spec 7319 42 7324
mp 1904 7325 2212
spec 7315 1 2212
+ 1 127
= 128 7328
spec 15 17 2212
spec 7329 1 7330
mp 4653 7327 7331
intro 7332
mp 7317 7326 7333
mp 1895 7313 7334
mp 123 7294 7335
= 7 1845
imp 7337 89
all 7338
imp 7339 89
= 184 7295
imp 7341 89
all 7342
imp 7343 89
imp 7344 123
imp 1131 7345
spec 7309 1 7310
spec 7346 5 7347
+ 142 1114
= 6122 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 1138 7356
= 6977 5971
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 5987 7364
all 7365
spec 1167 17 2212
spec 7366 5 7367
spec 7357 1 7368
mp 1155 7369 2212
mp 1164 7348 7370
= 128 1845
imp 7372 89
all 7373
imp 7374 89
imp 665 201
imp 1296 7376
+ 5 17
spec 2280 17 2281
spec 7377 7378 7379
mp 453 7380 2212
= 18 7378
spec 7373 5 2212
spec 7329 5 7330
mp 7382 7383 7384
intro 7385
mp 7375 7381 7386
mp 7340 7371 7387
mp 219 7336 7388
intro 7389
intro 7390
intro 7391
gen 7392
gen 7393
gen 7394
mp 1910 7290 7395
intro 7396
= 184 17
imp 7398 89
all 7399
imp 7400 89
spec 196 5 2212
+ 1891 1
= 7403 17
imp 7404 89
all 7405
imp 7406 89
= 695 1843
imp 7408 89
all 7409
imp 7410 89
+ 1843 1
= 7412 5
imp 7413 89
all 7414
imp 7415 89
imp 7416 2277
imp 7411 7417
spec 7322 42 7323
spec 7418 5 7419
mp 1895 7420 2212
imp 201 7416
imp 1131 7422
+ 17 394
+ 7424 1
= 7425 5
imp 7426 89
all 7427
imp 7428 89
imp 201 7429
imp 5987 7430
all 7431
spec 1889 17 2212
spec 7432 1 7433
spec 7423 5 7434
mp 1164 7435 7370
imp 302 453
spec 589 5 2212
spec 7437 1 7438
mp 215 7439 2212
mp 409 7436 7440
mp 7407 7421 7441
mp 7401 7402 7442
intro 7443
dne 7444
intro 7445
intro 7446
gen 7447
gen 7448
gen 7449
mp 1900 7397 7450
intro 7451
imp 2277 136
imp 3665 7453
= 143 17
imp 7455 89
all 7456
imp 7457 89
imp 123 665
imp 7458 7459
all 7460
spec 140 5 2212
spec 7461 6 7462
spec 7454 1 7463
mp 2409 7464 4740
mp 201 7465 2212
+ 127 142
+ 7467 1
= 7468 17
imp 7469 89
all 7470
imp 7471 89
= 174 17
imp 7473 89
all 7474
imp 7475 89
= 7468 150
imp 7477 89
all 7478
imp 7479 89
+ 142 394
+ 7481 1
= 7482 148
imp 7483 89
all 7484
imp 7485 89
= 149 5
imp 7487 89
all 7488
imp 7489 89
= 7482 5
imp 7491 89
all 7492
imp 7493 89
imp 7490 7494
imp 7486 7495
+ 394 542
+ 7497 1
= 7498 17
imp 7499 89
all 7500
imp 7501 89
= 7498 5
imp 7503 89
all 7504
imp 7505 89
imp 123 7506
imp 7502 7507
all 7508
spec 140 1845 2212
spec 7509 25 7510
spec 7496 5 7511
= 143 142
imp 7513 89
all 7514
imp 7515 89
+ 142 5
= 7482 7517
imp 7518 89
all 7519
imp 7520 89
imp 2686 7521
imp 7516 7522
= 2682 394
imp 7524 89
all 7525
imp 7526 89
+ 394 17
+ 7528 1
= 7529 505
imp 7530 89
all 7531
imp 7532 89
imp 123 7533
imp 7527 7534
all 7535
= 3907 127
imp 7537 89
all 7538
imp 7539 89
+ 542 17
+ 7541 1
= 7542 150
imp 7543 89
all 7544
imp 7545 89
imp 123 7546
imp 7540 7547
all 7548
all 7549
spec 159 17 2212
spec 7550 17 7551
spec 7536 127 7552
spec 7523 1 7553
spec 107 17 2212
mp 3110 7554 7555
imp 207 2686
imp 2628 7557
spec 945 127 2212
spec 7558 1 7559
+ 148 1114
= 1113 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 2597
imp 2597 7568
imp 7570 89
imp 7569 7571
+ 7528 1972
= 1971 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 2628
imp 2628 7580
imp 7582 89
imp 7581 7583
imp 7584 89
+ 1864 6336
= 6985 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
= 1972 5
imp 7594 89
all 7595
imp 7596 89
imp 7593 7597
imp 7597 7593
imp 7599 89
imp 7598 7600
imp 7601 89
all 7602
spec 1879 127 2212
spec 7603 17 7604
spec 7585 1 7605
mp 7569 2212 2212
intro 7607
intro 7608
mp 7572 7606 7609
intro 7610
dne 7611
= 1 150
refl 25
law 7614
subst 7613 25 5 2212 7615
subst 6832 5 25 7616 2212
mp 7568 7612 7617
mp 2597 7560 7618
mp 207 7619 2212
mp 665 7556 7620
mp 7480 7512 7621
= 150 1
imp 7623 7490
spec 125 25 2212
spec 7624 5 7625
mp 120 7626 2212
mp 7476 7622 7627
intro 7628
imp 2369 89
imp 3673 7630
spec 204 17 2212
spec 7631 5 7632
mp 2273 7633 2212
= 7220 1
= 7220 128
subst 770 1 0 2212 2854
refl 4662
law 7638
subst 7636 0 1 7637 7639
subst 7635 25 5 2212 7640
= 1 7220
subst 7642 4662 17 7211 7639
subst 2369 4662 5 7641 7643
mp 37 7634 7644
intro 7645
mp 207 7629 7646
mp 7472 2212 7647
intro 7648
gen 7649
mp 122 7466 7650
intro 7651
dne 7652
intro 7653
intro 7654
gen 7655
gen 7656
gen 7657
mp 1890 7452 7658
intro 7659
imp 6433 2597
spec 1110 17 2212
spec 7661 1 7662
+ 1864 1145
+ 7220 1147
= 7664 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
+ 1845 1112
+ 4662 1114
= 7673 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
= 1123 6241
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7681 7688
+ 1843 1970
+ 1845 1972
= 7690 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 5978
all 7699
+ 1843 6334
+ 1845 6336
= 7701 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
= 6798 6993
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7709 7716
all 7717
all 7718
spec 1857 17 2212
spec 7719 1 7720
spec 7700 0 7721
spec 7689 5 7722
+ 142 127
+ 7724 1112
= 7725 1124
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
= 1 4662
refl 4660
law 7734
subst 7733 4660 5 4666 7735
refl 8
law 7737
spec 7357 8 7368
mp 1872 7739 2212
subst 7356 8 8 7738 7740
subst 7732 5 4660 7736 7741
mp 7672 7723 7742
mp 6110 7663 7743
intro 7744
mp 1873 2212 7745
= 7664 1157
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
+ 7724 1114
= 6122 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7732 7761
spec 7366 8 7367
spec 7762 5 7763
+ 142 0
+ 7765 1114
= 6122 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7688 7681
imp 5978 7698
all 7775
imp 7716 7709
all 7777
all 7778
spec 1862 17 2212
spec 7779 1 7780
spec 7776 0 7781
spec 7774 5 7782
spec 6434 1 6435
mp 850 7784 2212
mp 6110 7783 7785
subst 7773 8 8 7738 7786
subst 7732 4660 5 4666 7787
mp 7753 7764 7788
intro 7789
mp 1874 7746 7790
intro 7791
gen 7792
gen 7793
gen 7794
mp 1880 7660 7795
intro 7796
+ 127 394
+ 7798 1970
+ 7467 1972
= 7799 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
+ 142 542
+ 7808 6334
+ 7481 6336
= 7809 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
* 542 17
+ 7798 7818
= 7819 7800
imp 7820 89
all 7821
imp 7822 89
spec 7815 5 2212
spec 7821 1 2212
= 7819 1
+ 17 1113
+ 394 7818
+ 127 7828
= 7829 1
+ 17 1115
+ 127 5970
= 7832 1
+ 4319 1845
+ 7467 1970
= 1 7835
= 7835 1
+ 1845 4319
* 5 542
+ 7467 7839
= 7840 1
+ 4319 127
+ 17 7842
+ 7839 1
+ 127 7844
+ 7839 128
= 7845 7846
+ 142 8
+ 5 143
= 7848 7849
all 7850
spec 34 17 2212
spec 7851 4319 7852
spec 7847 127 7853
+ 127 4319
+ 17 7855
+ 142 7839
+ 127 7857
= 7858 128
+ 1 142
= 143 7860
spec 15 127 2212
spec 7861 4319 7862
refl 7856
law 7864
subst 7859 7855 7842 7863 7865
+ 127 143
= 7468 7867
+ 7517 1
= 7869 7848
all 7870
spec 23 17 2212
spec 7871 127 7872
spec 7868 4319 7873
subst 7841 7856 7843 7866 7874
subst 7841 7843 7834 7854 7875
= 7835 7468
* 1 542
= 1972 7878
spec 66 394 2212
spec 7879 1 7880
refl 1846
law 7882
subst 7877 1114 4319 7881 7883
subst 7837 7838 7834 7876 7884
subst 7836 1846 7834 7885 7883
= 7832 128
= 5970 1
= 5970 143
refl 1115
law 7890
subst 7889 1114 4319 7881 7891
subst 7888 7855 7842 7863 7892
refl 7831
law 7894
subst 7887 1115 7842 7893 7895
subst 7833 7843 7834 7854 7896
subst 7833 7834 1846 7886 7897
= 7829 128
refl 7827
law 7900
subst 7899 1113 1115 2212 7901
subst 7830 7831 1846 7898 7902
* 5 394
+ 7904 1843
= 1 7829
+ 7904 142
+ 17 7907
* 17 542
+ 7909 1
+ 127 7910
+ 7909 128
= 7911 7912
spec 7851 7904 7852
spec 7913 142 7914
= 7828 1
+ 142 7904
+ 1 394
= 2682 7918
spec 15 142 2212
spec 7919 7904 7920
= 7828 2682
spec 7879 5 7880
refl 1113
law 7924
subst 7922 1112 7904 7923 7925
subst 7916 7917 7907 7921 7926
subst 7899 1113 7907 7927 7901
subst 7830 7908 7905 7915 7928
subst 7906 7827 7905 7929 7901
+ 1843 7904
+ 7798 7909
= 7932 1
+ 17 7917
+ 394 7909
+ 127 7935
= 7936 128
refl 7934
law 7938
subst 7937 7917 7907 7921 7939
+ 7798 1
+ 127 2682
= 7941 7942
spec 7871 142 7872
spec 7943 7904 7944
subst 7933 7934 7908 7940 7945
subst 7933 7908 7905 7915 7946
= 7819 7941
refl 1844
law 7949
subst 7948 1112 7904 7923 7950
subst 7826 7931 7905 7947 7951
subst 7826 7905 7827 7930 7952
subst 7826 7827 1846 7903 7953
mp 1847 7825 7954
intro 7955
mp 7823 7824 7956
intro 7957
mp 7817 2212 7958
intro 7959
gen 7960
mp 1118 2212 7961
intro 7962
dne 7963
mp 7807 2212 7964
intro 7965
gen 7966
mp 1121 2212 7967
intro 7968
dne 7969
intro 7970
gen 7971
gen 7972
gen 7973
gen 7974
mp 1863 7797 7975
intro 7976
= 7828 1973
imp 7978 89
all 7979
imp 7980 89
spec 6942 5 2212
spec 7979 1 2212
= 7827 7831
+ 1 7828
+ 1 5970
= 7985 7986
= 7828 5970
imp 7987 7988
* 549 127
+ 542 7990
+ 1 7991
= 7992 13
= 7991 5
imp 7993 7994
all 7995
spec 46 1113 2212
spec 7996 1115 7997
spec 7989 17 7998
= 1 7832
subst 8000 7831 7834 7897 7895
subst 7837 7834 7831 8001 7885
subst 7826 1846 7831 8002 2212
= 1 7819
subst 8004 1844 7905 7952 7950
subst 7830 7905 1844 8005 7929
subst 7830 1844 7831 8003 8006
mp 7984 7999 8007
mp 1116 7983 8008
intro 8009
mp 7981 7982 8010
intro 8011
mp 6944 2212 8012
intro 8013
gen 8014
mp 1849 2212 8015
intro 8016
dne 8017
mp 1980 2212 8018
intro 8019
gen 8020
mp 1852 2212 8021
intro 8022
dne 8023
intro 8024
gen 8025
gen 8026
gen 8027
gen 8028
mp 1858 7977 8029
intro 8030
spec 228 51 4906
spec 281 51 4912
mp 1835 2212 2212
intro 8034
intro 8035
mp 1837 2212 8036
intro 8037
dne 8038
spec 250 51 2212
mp 1822 8039 8040
mp 1826 2212 2212
intro 8042
intro 8043
mp 1833 8041 8044
intro 8045
dne 8046
mp 1826 8033 8047
mp 3368 8032 8048
mp 206 2212 2386
intro 8050
mp 2353 2358 8051
mp 259 8049 8052
intro 8053
intro 8054
gen 8055
gen 8056
mp 1842 8031 8057
intro 8058
imp 409 1815
all 8060
all 8061
imp 2236 1815
spec 8061 208 2212
spec 8063 1 8064
mp 2232 8065 2249
gen 8066
intro 8067
all 8063
imp 8061 8069
all 8070
imp 2259 1815
all 8072
ind 8061
mp 8073 8074 2291
spec 1728 1 2212
imp 3075 966
imp 259 8077
spec 225 51 2212
spec 8078 1 8079
mp 259 8080 8052
refl 51
law 8082
subst 757 51 1 2212 8083
mp 757 2212 8084
intro 8085
mp 3075 8081 8086
mp 966 8076 8087
mp 1659 8088 2212
imp 972 1766
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 453 1815
spec 8095 1 2212
mp 409 8096 2212
mp 966 3078 2212
mp 3074 8098 2855
intro 8099
mp 758 8097 8100
imp 527 89
imp 972 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
spec 8105 1 2212
imp 850 846
imp 2029 8109
spec 853 5 3208
spec 8110 17 8111
mp 298 8112 2212
mp 2029 8113 2212
mp 446 2836 8114
intro 8115
mp 8091 8108 8116
intro 8117
intro 8118
mp 298 8119 2833
intro 8120
mp 972 8121 2841
intro 8122
mp 1811 8123 2212
mp 8107 2212 8124
intro 8125
gen 8126
mp 1813 8101 8127
intro 8128
dne 8129
intro 8130
mp 1719 2212 6080
intro 8132
dne 8133
mp 409 8131 8134
intro 8135
mp 1719 2212 3081
intro 8137
dne 8138
mp 966 8136 8139
intro 8140
mp 1720 2212 2212
intro 8142
intro 8143
mp 1722 2212 8144
intro 8145
dne 8146
mp 1720 8141 8147
intro 8148
mp 1722 2212 2830
intro 8150
dne 8151
mp 298 8149 8152
intro 8153
mp 1723 8154 2212
mp 8094 2212 8155
intro 8156
gen 8157
mp 1725 8089 8158
intro 8159
dne 8160
mp 1814 2212 8161
intro 8162
imp 92 89
imp 972 8164
imp 8165 89
spec 1812 1 2212
spec 92 1 2212
mp 92 2836 8168
intro 8169
mp 8166 8167 8170
intro 8171
mp 1814 2212 8172
intro 8173
mp 1659 8163 8174
intro 8175
dne 8176
mp 1814 2212 8177
intro 8178
imp 1789 2109
imp 8180 89
spec 1812 747 2212
mp 1789 2212 2212
spec 102 747 2212
subst 1582 0 1 7637 8184
mp 1582 8183 8185
intro 8186
mp 8181 8182 8187
intro 8188
mp 1814 2212 8189
intro 8190
mp 207 8179 8191
intro 8192
dne 8193
intro 8194
intro 8195
imp 1209 1815
spec 8197 1 2212
mp 453 8198 2885
intro 8199
gen 8200
mp 8061 8196 8201
intro 8202
gen 8203
intro 8204
gen 8205
mp 8071 8075 8206
mp 8062 8068 8207
mp 1816 8059 8208
intro 8209
mp 771 2212 2212
intro 8211
intro 8212
mp 773 2212 8213
intro 8214
dne 8215
= 128 51
imp 8217 89
all 8218
imp 8219 89
imp 393 2369
imp 665 8221
spec 229 17 2212
spec 8222 51 8223
= 695 747
imp 8225 89
all 8226
imp 8227 89
= 592 6
imp 8229 89
all 8230
imp 8231 89
imp 8232 665
spec 282 17 2212
spec 8233 51 8234
= 183 747
= 313 1
imp 8237 3673
spec 125 183 2212
spec 8238 747 8239
= 313 1573
imp 8241 89
all 8242
imp 8243 89
imp 8244 8236
imp 8236 8244
imp 8246 89
imp 8245 8247
spec 1795 183 2212
mp 765 8249 2212
mp 8245 2212 2212
intro 8251
intro 8252
mp 8248 8250 8253
intro 8254
dne 8255
= 591 1573
imp 8257 89
all 8258
imp 8259 89
+ 208 208
= 313 8261
spec 8258 208 2212
= 591 1
s 1799
= 5286 1
+ 51 1573
+ 51 8267
+ 6 6
= 1 8269
= 8269 1
+ 246 246
= 5329 1
+ 1 246
+ 51 8274
= 5333 246
+ 5 246
= 8277 4810
spec 34 1 2212
spec 33 51 8279
spec 8278 1 8280
refl 8275
law 8282
subst 8276 8274 8267 8281 8283
spec 4812 1 4813
spec 4811 246 8285
subst 8273 8275 8268 8284 8286
+ 246 208
+ 4651 6
= 8289 4809
= 6 1
spec 15 1 2212
spec 14 51 8292
= 1 4649
= 4649 1
s 6516
= 4661 208
add0 1
law 8298
refl 8296
law 8300
subst 8297 6516 1 8299 8301
addS 1 0
law 8303
subst 8295 8296 208 8302 8304
refl 4816
law 8306
subst 8294 4816 208 8305 8307
subst 8291 4816 246 8293 8308
refl 8288
law 8310
subst 8290 208 246 8309 8311
+ 1 6
= 8269 8313
refl 8261
law 8315
subst 8314 208 246 8309 8316
subst 8271 8288 8272 8312 8317
subst 8271 8272 8268 8287 8318
subst 8270 8261 8268 8319 8316
+ 8267 51
= 5417 1
+ 1573 51
+ 51 8323
= 5423 246
= 5422 1
+ 1 4816
= 5428 8
refl 8327
law 8329
subst 8328 4816 246 8293 8330
+ 5320 1
+ 5 8
= 8332 8333
spec 23 1 2212
spec 22 1 8335
spec 8334 51 8336
subst 8326 8327 8274 8331 8337
subst 8326 8274 8267 8281 8338
refl 8324
law 8340
subst 8325 8323 8267 8339 8341
+ 5321 1
+ 51 8332
= 8343 8344
spec 4812 1573 4813
spec 8345 51 8346
subst 8322 8324 8268 8342 8347
s 8267
= 1 5417
+ 8267 0
s 8351
= 5456 208
add0 8267
law 8354
refl 8352
law 8356
subst 8353 8351 8267 8355 8357
addS 8267 0
law 8359
subst 8322 8352 8349 8358 8360
refl 8321
law 8362
subst 8350 8321 8349 8361 8363
= 5286 208
= 2085 1
= 2085 4816
= 5474 1
= 5477 1
+ 1 55
= 5480 8
refl 8370
law 8372
subst 8371 55 1 2316 8373
+ 1 5364
= 5477 8375
refl 4836
law 8377
subst 8376 55 1 2316 8378
subst 8369 8370 1573 8374 8379
spec 4837 1 4843
subst 8368 4836 1573 8380 8381
= 2084 64
subst 8383 747 4801 4862 5653
subst 5573 4835 1573 8382 8384
refl 1799
law 8386
subst 8367 1578 1573 8385 8387
subst 8366 8323 8267 8339 8388
refl 8265
law 8390
subst 8365 1799 8267 8389 8391
subst 8266 8349 8321 8364 8392
subst 8266 8321 8268 8348 8393
subst 8266 8268 8261 8320 8394
= 591 208
refl 313
law 8397
subst 8396 127 1799 2212 8398
subst 8264 8265 8261 8395 8399
mp 8262 8263 8400
intro 8401
mp 8260 2212 8402
intro 8403
gen 8404
mp 1802 2212 8405
intro 8406
dne 8407
mp 8244 8256 8408
mp 8236 8240 8409
mp 8228 8235 8410
mp 8220 8224 8411
= 748 6
imp 8413 89
all 8414
imp 8415 89
imp 8416 259
spec 282 51 2212
spec 8417 17 8418
= 747 183
= 747 1
imp 8421 966
spec 125 747 2212
spec 8422 183 8423
refl 183
law 8425
subst 759 183 747 8409 8426
mp 8420 8424 8427
mp 752 8419 8428
mp 523 8412 8429
mp 1797 2212 8430
intro 8431
mp 769 8216 8432
intro 8433
intro 8434
intro 8435
gen 8436
gen 8437
gen 8438
mp 1809 8210 8439
intro 8440
= 747 51
imp 8442 89
mp 969 2212 2212
intro 8444
intro 8445
mp 971 2212 8446
intro 8447
dne 8448
spec 968 747 8449
mp 1582 8450 5843
= 51 747
spec 3076 747 3077
mp 1778 2212 2212
intro 8454
intro 8455
mp 1788 2212 8456
intro 8457
dne 8458
mp 1778 8453 8459
subst 1783 747 51 2212 5849
mp 8452 8460 8461
intro 8462
mp 8443 8451 8463
subst 1783 747 1 8464 5849
intro 8465
mp 1790 2212 8466
subst 770 1 747 2212 2854
= 747 4801
= 747 1573
imp 8470 89
spec 8471 51 2212
mp 8469 8472 4862
intro 8473
subst 1577 747 1 8468 8474
intro 8475
mp 1791 8467 8476
intro 8477
intro 8478
gen 8479
mp 1796 8441 8480
intro 8481
imp 1782 89
imp 3368 8483
imp 966 8484
all 8485
* 747 747
= 2128 8487
imp 8488 89
all 8489
imp 8490 89
= 2128 1609
imp 8492 89
all 8493
imp 8494 89
imp 219 8483
imp 966 8496
all 8497
imp 8498 1789
imp 8495 8499
imp 1778 8500
spec 1773 747 2212
spec 8501 51 8502
+ 747 0
= 8504 747
spec 1776 0 2212
= 8504 1
= 8504 6516
refl 8504
law 8509
subst 8508 747 4801 4862 8510
subst 8507 4875 4801 4879 8511
subst 8507 4801 747 5850 8512
mp 8505 8506 8513
intro 8514
mp 1778 8503 8515
+ 2112 51
= 8517 8487
spec 8489 51 2212
= 8517 1
+ 51 4802
= 1 8487
= 8487 1
* 4801 4801
= 8524 1
+ 4801 4801
spec 4808 4801 4814
* 51 4801
+ 8528 8528
= 8529 1
+ 4801 8528
= 8531 4806
= 8528 1
spec 5383 51 5389
subst 8533 4821 4801 4834 8534
refl 8531
law 8536
subst 8532 8528 4801 8535 8537
+ 1 8528
= 8529 8539
refl 8529
law 8541
subst 8540 8528 4801 8535 8542
subst 8530 8531 8526 8538 8543
spec 4837 4801 4843
subst 8525 8529 8526 8544 8545
subst 8525 8526 8521 8527 8546
* 4801 747
= 8548 4835
refl 8548
law 8550
subst 8549 747 4801 4862 8551
* 1 747
= 8487 8553
refl 8487
law 8555
subst 8554 747 4801 4862 8556
subst 8523 8548 8524 8552 8557
subst 8523 8524 8521 8547 8558
subst 8522 8487 8521 8559 8556
+ 4802 51
= 8561 1
+ 51 4805
= 8563 246
refl 8563
law 8565
subst 8564 4805 4802 4815 8566
+ 4802 1
+ 51 4806
= 8568 8569
spec 4812 4801 4813
spec 8570 51 8571
subst 8562 8563 8521 8567 8572
= 8517 4816
refl 8517
law 8575
subst 8574 2112 4802 4892 8576
subst 8520 8561 8521 8573 8577
subst 8520 8521 8487 8560 8578
mp 8518 8519 8579
intro 8580
mp 8491 8516 8581
mp 966 3374 2212
mp 3368 8583 2212
mp 3363 3364 8584
intro 8585
intro 8586
intro 8587
gen 8588
mp 8486 8582 8589
mp 1789 8482 8590
intro 8591
= 1615 142
imp 8593 89
all 8594
imp 8595 89
= 592 1609
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8596 8601
imp 8602 89
imp 8603 123
all 8604
imp 8605 1766
imp 966 8606
all 8607
imp 8608 89
imp 979 8609
imp 8610 89
imp 986 8611
imp 8611 986
imp 8613 89
imp 8612 8614
spec 1764 5 2212
mp 8613 2212 2212
intro 8617
intro 8618
mp 8615 8616 8619
intro 8620
dne 8621
imp 294 8102
imp 966 8623
spec 8624 1 2212
mp 966 8625 2212
imp 2277 89
imp 8627 294
spec 1605 5 2212
spec 8628 1 8629
imp 8603 89
all 8631
spec 1655 17 2212
= 592 142
imp 8634 89
all 8635
imp 8636 89
spec 196 127 2212
* 313 313
+ 8639 1
= 8640 142
imp 8641 89
all 8642
imp 8643 89
= 592 8639
imp 8645 89
all 8646
imp 8647 89
* 591 591
= 3510 8649
imp 8650 89
all 8651
imp 8652 89
+ 8649 1
= 8654 5
imp 8655 89
all 8656
imp 8657 89
imp 8658 3904
imp 8653 8659
* 183 183
spec 4619 8661 4620
spec 8660 127 8662
mp 8648 8663 2212
= 8640 369
imp 8665 89
all 8666
imp 8667 89
= 8654 1730
imp 8669 89
all 8670
imp 8671 89
= 1731 5
imp 8673 89
all 8674
imp 8675 89
imp 8676 8658
imp 8672 8677
* 593 593
+ 8679 1
= 8680 17
imp 8681 89
all 8682
imp 8683 89
= 8680 5
imp 8685 89
all 8686
imp 8687 89
imp 123 8688
imp 8684 8689
all 8690
spec 140 8661 2212
spec 8691 2456 8692
spec 8678 127 8693
= 8654 69
imp 8695 89
all 8696
imp 8697 89
imp 3673 8698
imp 4602 8699
* 593 17
+ 8701 1
= 8702 163
imp 8703 89
all 8704
imp 8705 89
imp 123 8706
imp 4606 8707
all 8708
= 3969 127
imp 8710 89
all 8711
imp 8712 89
* 3550 17
+ 8714 1
= 8715 163
imp 8716 89
all 8717
imp 8718 89
imp 123 8719
imp 8713 8720
all 8721
all 8722
spec 172 183 2212
spec 8723 1 8724
spec 8709 183 8725
spec 8700 1 8726
imp 136 3673
imp 1673 8728
all 4628
spec 140 183 2212
spec 8730 5 8731
spec 8729 1 8732
mp 2273 8733 2212
= 1615 394
imp 8735 89
all 8736
imp 8737 89
= 3510 1609
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 8738 8743
imp 8744 89
imp 8745 136
spec 8746 1 2212
mp 8603 8747 2212
mp 123 8734 8748
mp 2277 8727 8749
mp 2277 8750 8749
mp 8668 8694 8751
mp 8596 2212 2212
intro 8753
intro 8754
mp 8602 2212 8755
intro 8756
dne 8757
mp 8596 8752 8758
mp 8644 8664 8759
mp 8637 8638 8760
mp 89 2212 8761
intro 8762
gen 8763
mp 8632 8633 8764
intro 8765
dne 8766
intro 8767
mp 1603 8630 8768
mp 219 8626 8769
mp 446 8770 2212
intro 8771
intro 8772
intro 8773
gen 8774
mp 8608 2345 8775
intro 8776
mp 8611 8622 8777
intro 8778
intro 8779
intro 8780
gen 8781
gen 8782
mp 1774 8592 8783
intro 8784
mp 966 2212 3084
imp 1746 89
all 8787
spec 1655 5 2212
imp 2277 1659
imp 1443 8790
imp 850 8791
spec 1668 5 2212
spec 8792 17 8793
mp 2029 8794 2212
mp 979 8795 2212
= 695 183
imp 8797 89
all 8798
imp 8799 89
imp 201 2277
imp 8800 8801
spec 7322 208 7323
spec 8802 17 8803
imp 136 2880
spec 190 5 2212
spec 8805 1 8806
imp 8603 136
spec 8808 1 2212
mp 1746 8809 2212
mp 123 8807 8810
mp 188 8804 8811
imp 8603 1209
spec 1698 17 2212
mp 1443 8814 4272
spec 8813 1 8815
mp 1746 8816 2212
mp 453 8812 8817
mp 1904 8796 8818
mp 1449 8819 2212
mp 89 2212 8820
intro 8821
gen 8822
mp 8788 8789 8823
intro 8824
dne 8825
intro 8826
intro 8827
intro 8828
gen 8829
mp 1756 8786 8830
intro 8831
intro 8832
mp 1760 2212 8833
mp 966 8076 2212
mp 1659 8835 2212
imp 8745 123
all 8837
imp 8838 8102
imp 966 8839
spec 8840 1 2212
spec 1716 1 2212
spec 1715 17 8842
= 64 17
spec 444 5 2212
= 2461 1
subst 2379 59 64 2651 2376
subst 8846 59 17 2212 8847
mp 8844 8845 8848
intro 8849
mp 446 8843 8850
mp 1443 4266 2212
mp 523 2362 8852
mp 2359 8853 2366
intro 8854
mp 1341 8851 8855
mp 206 8856 2386
intro 8857
mp 2353 2358 8858
mp 259 8080 8859
imp 2277 1254
spec 204 5 2212
spec 8861 17 8862
mp 1904 8863 2212
= 70 17
spec 53 5 2212
subst 8865 51 1 2855 8866
subst 2379 59 5 8867 2376
subst 1253 59 17 2212 8868
mp 1291 8864 8869
intro 8870
mp 757 8871 8084
intro 8872
mp 3075 8860 8873
mp 966 8841 8874
= 1731 142
imp 8876 89
all 8877
imp 8878 89
+ 2443 1
= 8880 394
imp 8881 89
all 8882
imp 8883 89
imp 8884 8746
= 1731 542
imp 8886 89
all 8887
imp 8888 89
= 1615 542
imp 8890 89
all 8891
imp 8892 89
= 3969 1609
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8893 8898
imp 8899 89
imp 8900 123
imp 8889 8901
all 8902
spec 1750 127 2212
spec 8903 5 8904
spec 8885 1 8905
all 1212
imp 8907 89
= 1731 378
imp 8909 89
all 8910
imp 8911 89
= 8880 1237
imp 8913 89
all 8914
imp 8915 89
+ 1237 1
= 8917 5
imp 8918 89
all 8919
imp 8920 89
= 8880 5
imp 8922 89
all 8923
imp 8924 89
imp 8921 8925
imp 8916 8926
+ 2494 1
= 8928 17
imp 8929 89
all 8930
imp 8931 89
= 8928 5
imp 8933 89
all 8934
imp 8935 89
imp 123 8936
imp 8932 8937
all 8938
spec 140 369 2212
spec 8939 69 8940
spec 8927 127 8941
= 8880 1145
imp 8943 89
all 8944
imp 8945 89
imp 136 8946
imp 2677 8947
= 162 1112
imp 8949 89
all 8950
imp 8951 89
imp 123 8952
imp 2681 8953
all 8954
= 2682 127
imp 8956 89
all 8957
imp 8958 89
+ 6561 1
= 8960 163
imp 8961 89
all 8962
imp 8963 89
imp 123 8964
imp 8959 8965
all 8966
all 8967
spec 172 5 2212
spec 8968 17 8969
spec 8955 5 8970
spec 8948 5 8971
imp 132 89
imp 665 89
imp 8974 393
spec 221 17 2212
spec 8975 5 8976
mp 8973 8977 2212
mp 405 8972 8978
mp 3106 8979 4081
mp 8912 8942 8980
= 69 127
= 378 1
imp 8983 8921
spec 125 69 2212
spec 8984 127 8985
mp 8982 8986 2212
mp 8908 8981 8987
mp 8879 8906 8988
mp 8603 8989 2212
intro 8990
gen 8991
mp 8605 8875 8992
mp 446 8993 8850
mp 89 2212 8994
intro 8995
all 8808
spec 8840 5 2212
mp 979 8998 2212
= 8880 142
imp 9000 89
all 9001
imp 9002 89
= 8928 394
imp 9004 89
all 9005
imp 9006 89
imp 8745 665
imp 9007 9008
spec 8903 17 8904
spec 9009 1 9010
= 8880 378
imp 9012 89
all 9013
imp 9014 89
= 8928 1237
imp 9016 89
all 9017
imp 9018 89
imp 8921 8936
imp 9019 9020
* 394 394
+ 9022 1
= 9023 17
imp 9024 89
all 9025
imp 9026 89
= 9023 5
imp 9028 89
all 9029
imp 9030 89
imp 123 9031
imp 9027 9032
all 9033
spec 140 1730 2212
spec 9034 69 9035
spec 9021 127 9036
= 8928 1145
imp 9038 89
all 9039
imp 9040 89
imp 665 9041
imp 7516 9042
= 8960 1112
imp 9044 89
all 9045
imp 9046 89
imp 123 9047
imp 7527 9048
all 9049
+ 7818 1
= 9051 163
imp 9052 89
all 9053
imp 9054 89
imp 123 9055
imp 7540 9056
all 9057
all 9058
spec 172 17 2212
spec 9059 17 9060
spec 9050 17 9061
spec 9043 5 9062
mp 3110 9063 7555
mp 132 9064 2212
mp 9015 9037 9065
mp 8908 9066 8987
mp 9003 9011 9067
mp 8603 9068 2212
intro 9069
gen 9070
mp 8997 8999 9071
mp 2029 9072 2212
mp 89 2212 9073
intro 9074
mp 215 8996 9075
intro 9076
dne 9077
mp 89 2212 9078
intro 9079
gen 9080
mp 297 2212 9081
intro 9082
dne 9083
intro 9084
mp 409 9085 8134
intro 9086
mp 966 9087 8139
intro 9088
mp 1720 9089 8147
intro 9090
mp 298 9091 8152
intro 9092
mp 1723 9093 2212
mp 89 2212 9094
intro 9095
gen 9096
mp 1725 8836 9097
intro 9098
dne 9099
intro 9100
dne 9101
intro 9102
mp 1756 2212 2212
intro 9104
intro 9105
mp 1758 2212 9106
intro 9107
dne 9108
mp 1756 9103 9109
intro 9110
mp 1758 2212 3081
intro 9112
dne 9113
mp 966 9111 9114
intro 9115
mp 1759 9116 2212
intro 9117
mp 1761 8834 9118
intro 9119
gen 9120
mp 1765 8785 9121
intro 9122
spec 1605 1 2212
spec 1604 5 9124
+ 1609 1
= 9126 127
imp 9127 89
all 9128
imp 9129 89
= 592 8661
imp 9131 89
all 9132
imp 9133 89
+ 8661 1
= 9135 5
imp 9136 89
all 9137
imp 9138 89
imp 9139 3673
imp 9134 9140
* 208 208
spec 8730 9142 8731
spec 9141 17 9143
mp 1743 2212 2212
intro 9145
intro 9146
mp 1745 2212 9147
intro 9148
dne 9149
mp 1743 9144 9150
= 9126 1730
imp 9152 89
all 9153
imp 9154 89
= 9135 2443
imp 9156 89
all 9157
imp 9158 89
imp 8925 9139
imp 9159 9160
= 8640 17
imp 9162 89
all 9163
imp 9164 89
= 8640 5
imp 9166 89
all 9167
imp 9168 89
imp 123 9169
imp 9165 9170
all 9171
spec 140 9142 2212
spec 9172 369 9173
spec 9161 17 9174
= 9135 163
imp 9176 89
all 9177
imp 9178 89
imp 201 9179
imp 1904 9180
* 313 17
+ 9182 1
= 9183 1145
imp 9184 89
all 9185
imp 9186 89
imp 123 9187
imp 6227 9188
all 9189
* 591 17
+ 9191 1
= 9192 163
imp 9193 89
all 9194
imp 9195 89
imp 123 9196
imp 1673 9197
all 9198
all 9199
spec 172 208 2212
spec 9200 5 9201
spec 9190 208 9202
spec 9181 5 9203
mp 409 9204 2212
mp 409 9205 2212
mp 9155 9175 9206
mp 1735 9207 2212
mp 9130 9151 9208
mp 3712 3713 9209
intro 9210
mp 1718 9125 9211
intro 9212
intro 9213
gen 9214
gen 9215
gen 9216
mp 1751 9123 9217
intro 9218
spec 1711 1 2212
mp 966 9220 2212
mp 1659 9221 2212
imp 453 89
imp 966 9223
imp 9224 89
imp 9225 89
imp 446 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
spec 9229 1 2212
spec 1715 5 8842
mp 298 9233 2212
mp 979 4421 2212
mp 255 4419 9235
mp 4418 9236 4424
intro 9237
mp 1713 9234 9238
mp 206 9239 2386
intro 9240
mp 2353 2358 9241
mp 259 8080 9242
mp 3075 9243 8086
mp 966 2212 9244
spec 224 5 4918
mp 1713 4700 9238
mp 219 9246 9247
mp 1700 9248 2212
mp 409 9245 9249
intro 9250
mp 1720 2828 9251
intro 9252
mp 1723 9232 9253
intro 9254
intro 9255
mp 1700 2212 2212
intro 9257
intro 9258
mp 1702 2212 9259
intro 9260
dne 9261
mp 1700 9256 9262
intro 9263
mp 758 2212 2212
intro 9265
intro 9266
mp 1702 2212 9267
intro 9268
dne 9269
mp 758 9264 9270
intro 9271
mp 1703 2212 2212
intro 9273
intro 9274
mp 1705 2212 9275
intro 9276
dne 9277
mp 1703 9272 9278
intro 9279
mp 1705 2212 2830
intro 9281
dne 9282
mp 298 9280 9283
intro 9284
mp 1706 9285 2212
mp 9231 2212 9286
intro 9287
gen 9288
mp 1708 9222 9289
intro 9290
dne 9291
intro 9292
intro 9293
gen 9294
mp 1729 9219 9295
intro 9296
spec 951 1 2212
subst 298 5 0 2212 2212
mp 950 9298 9299
mp 206 2212 9300
intro 9301
intro 9302
intro 9303
gen 9304
gen 9305
mp 1717 9297 9306
intro 9307
imp 980 89
imp 9309 89
imp 758 9310
imp 9311 89
imp 9312 89
imp 446 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
spec 9316 1 2212
mp 1700 9265 2212
intro 9320
mp 1703 2828 9321
intro 9322
mp 1706 9319 9323
intro 9324
mp 9318 2212 9325
intro 9326
dne 9327
intro 9328
intro 9329
gen 9330
mp 969 3079 9331
intro 9332
mp 972 2212 9333
intro 9334
dne 9335
intro 9336
intro 9337
gen 9338
mp 1712 9308 9339
intro 9340
imp 1746 453
imp 1443 9342
spec 1695 5 2212
spec 9343 1 9344
mp 979 9345 2212
mp 1634 9346 2212
intro 9347
gen 9348
intro 9349
gen 9350
mp 1699 9341 9351
intro 9352
= 1731 17
imp 9354 89
all 9355
imp 9356 89
= 184 1730
imp 9358 89
all 9359
imp 9360 89
= 695 2443
imp 9362 89
all 9363
imp 9364 89
imp 8925 2277
imp 9365 9366
spec 7322 369 7323
spec 9367 5 9368
spec 1691 5 2212
mp 979 9370 2212
mp 9361 9369 9371
= 1731 369
imp 9373 89
all 9374
imp 9375 89
= 8880 1730
imp 9377 89
all 9378
imp 9379 89
imp 8676 8925
imp 9380 9381
spec 8939 2456 8940
spec 9382 5 9383
= 8880 69
imp 9385 89
all 9386
imp 9387 89
imp 136 9388
imp 132 9389
spec 8968 1 8969
spec 170 5 9391
spec 9390 1 9392
mp 123 9393 2212
mp 123 9394 2212
mp 9376 9384 9395
mp 1627 2212 2212
intro 9397
intro 9398
mp 1633 2212 9399
intro 9400
dne 9401
mp 1627 9396 9402
mp 9357 9372 9403
mp 7401 7402 9404
intro 9405
mp 215 7439 9406
intro 9407
intro 9408
gen 9409
gen 9410
mp 1696 9353 9411
intro 9412
s 5364
+ 9414 1
= 9415 369
imp 9416 89
all 9417
imp 9418 89
= 7 9414
imp 9420 89
all 9421
imp 9422 89
= 184 2318
imp 9424 89
all 9425
imp 9426 89
= 2319 5
imp 9428 89
all 9429
imp 9430 89
imp 9431 201
imp 9427 9432
s 55
spec 2280 9434 2281
spec 9433 2456 9435
= 208 9434
imp 8291 201
spec 125 208 2212
spec 9438 9434 9439
= 1 9414
= 9414 1
= 9414 208
refl 9434
law 9444
subst 9443 55 1 2316 9445
subst 9442 208 4816 8308 9446
subst 9442 4816 246 8293 9447
subst 9441 9434 246 9448 9445
subst 8291 246 9434 9449 8309
mp 9437 9440 9450
mp 9423 9436 9451
= 2319 1730
imp 9453 89
all 9454
imp 9455 89
imp 8676 9431
imp 9456 9457
+ 781 1
= 9459 17
imp 9460 89
all 9461
imp 9462 89
= 9459 5
imp 9464 89
all 9465
imp 9466 89
imp 123 9467
imp 9463 9468
all 9469
spec 140 9434 2212
spec 9470 2456 9471
spec 9458 2456 9472
= 2319 69
imp 9474 89
all 9475
imp 9476 89
imp 123 9477
imp 255 9478
imp 979 9479
spec 2340 1 2341
spec 2339 1 9481
spec 9480 1 9482
mp 966 9483 2212
spec 4258 1 4263
mp 1822 9485 4265
mp 966 9486 2212
mp 259 9484 9487
mp 107 9488 2391
mp 9419 9473 9489
= 369 1
imp 9491 8676
spec 125 2456 2212
spec 9492 2456 9493
mp 3211 9494 3214
mp 1619 9490 9495
mp 9419 9452 9496
intro 9497
gen 9498
mp 1692 9413 9499
intro 9500
= 1675 9191
imp 9502 89
all 9503
imp 9504 89
s 4288
+ 9506 1
* 593 127
= 9507 9508
imp 9509 89
all 9510
imp 9511 89
+ 9508 1
= 9513 5
imp 9514 89
all 9515
imp 9516 89
= 9507 5
imp 9518 89
all 9519
imp 9520 89
imp 9517 9521
imp 9512 9522
* 542 142
s 9524
+ 9525 1
= 9526 17
imp 9527 89
all 9528
imp 9529 89
= 9526 5
imp 9531 89
all 9532
imp 9533 89
imp 123 9534
imp 9530 9535
all 9536
* 313 5
s 163
spec 140 9539 2212
spec 9537 9538 9540
spec 9523 70 9541
+ 161 51
+ 9543 1
= 9544 9191
imp 9545 89
all 9546
imp 9547 89
= 1675 9543
imp 9549 89
all 9550
imp 9551 89
+ 4288 51
= 9507 9553
imp 9554 89
all 9555
imp 9556 89
+ 9553 1
= 9558 5
imp 9559 89
all 9560
imp 9561 89
imp 9562 9521
imp 9557 9563
+ 163 51
spec 9537 9565 9540
spec 9564 9538 9566
= 9539 9565
= 1674 1
imp 9569 9521
spec 125 9539 2212
spec 9570 9565 9571
+ 51 2752
= 1 9543
= 9543 1
+ 2752 51
+ 1373 1
+ 1 1373
= 9577 9578
spec 15 2752 2212
spec 9579 51 9580
= 9543 4816
refl 9565
law 9583
subst 9582 163 2752 4362 9584
subst 9575 9576 9573 9581 9585
subst 9574 9565 9573 9586 9584
s 2752
+ 1373 51
= 1 9589
= 9589 1
+ 2752 0
s 9592
+ 1373 0
s 9594
= 9595 208
add0 2752
law 9597
refl 9593
law 9599
subst 9596 9592 2752 9598 9600
addS 2752 0
law 9602
subst 9591 9593 9588 9601 9603
refl 9576
law 9605
subst 9590 9576 9588 9604 9606
= 1674 208
refl 9539
law 9609
subst 9608 163 2752 4362 9610
subst 9569 9588 9576 9607 9611
subst 9569 9576 9573 9581 9612
subst 9569 9573 9565 9587 9613
mp 9568 9572 9614
mp 9552 9567 9615
+ 161 17
+ 9617 1
= 9618 9191
imp 9619 89
all 9620
imp 9621 89
= 9544 9617
imp 9623 89
all 9624
imp 9625 89
+ 4288 127
= 9558 9627
imp 9628 89
all 9629
imp 9630 89
+ 9627 1
= 9632 5
imp 9633 89
all 9634
imp 9635 89
imp 9636 9562
imp 9631 9637
+ 9524 51
+ 9639 1
= 9640 17
imp 9641 89
all 9642
imp 9643 89
= 9640 5
imp 9645 89
all 9646
imp 9647 89
imp 123 9648
imp 9644 9649
all 9650
+ 163 5
spec 140 9565 2212
spec 9651 9652 9653
spec 9638 9538 9654
= 162 161
imp 9656 89
all 9657
imp 9658 89
+ 4288 1
= 9660 4288
imp 9661 89
all 9662
imp 9663 89
+ 4288 5
= 9558 9665
imp 9666 89
all 9667
imp 9668 89
imp 259 9669
imp 9664 9670
+ 9524 1
= 9672 9524
imp 9673 89
all 9674
imp 9675 89
+ 9524 17
+ 9677 1
+ 9524 5
= 9678 9679
imp 9680 89
all 9681
imp 9682 89
imp 123 9683
imp 9676 9684
all 9685
* 549 394
+ 9687 1
= 9688 127
imp 9689 89
all 9690
imp 9691 89
+ 9687 17
+ 9693 1
= 9694 150
imp 9695 89
all 9696
imp 9697 89
imp 123 9698
imp 9692 9699
all 9700
all 9701
spec 159 163 2212
spec 9702 163 9703
spec 9686 51 9704
spec 9671 5 9705
spec 107 163 2212
mp 9659 9706 9707
mp 255 9708 2212
mp 9626 9655 9709
= 9652 9538
= 9617 1
imp 9712 9636
spec 125 9652 2212
spec 9713 9538 9714
+ 5 2752
= 1 9191
= 9191 1
+ 51 127
* 9719 5
+ 51 142
* 9721 17
= 9722 1
+ 5364 163
+ 2317 161
= 9725 1
+ 5 163
+ 17 161
= 9728 25
refl 9727
law 9730
subst 9729 163 2752 4362 9731
+ 1 161
= 9725 9733
refl 9724
law 9735
subst 9734 5364 5 5371 9736
subst 9726 9727 9716 9732 9737
* 9721 1
+ 55 1147
= 9739 9740
spec 4841 127 4842
spec 9741 5 9742
subst 9723 9724 9716 9738 9743
= 9191 2648
+ 127 51
spec 7861 51 7862
+ 142 51
= 1 9748
= 9748 1
s 7220
s 7765
= 9752 208
refl 9751
law 9754
subst 9753 7220 127 7222 9755
addS 127 0
law 9757
subst 9750 9751 313 9756 9758
refl 9746
law 9760
subst 9749 9746 313 9759 9761
subst 8264 9746 9719 9747 9762
refl 9538
law 9764
subst 9745 313 9719 9763 9765
subst 9718 9720 9716 9744 9766
subst 9717 9538 9716 9767 9765
+ 2752 5
spec 9579 5 9580
= 9617 42
refl 9652
law 9772
subst 9771 163 2752 4362 9773
subst 9712 9769 9716 9770 9774
subst 9712 9716 9538 9768 9775
mp 9711 9715 9776
mp 9622 9710 9777
mp 9548 9616 9778
mp 9505 9542 9779
= 3510 142
imp 9781 89
all 9782
imp 9783 89
= 9513 1145
imp 9785 89
all 9786
imp 9787 89
imp 136 9788
imp 9784 9789
= 3969 394
imp 9791 89
all 9792
imp 9793 89
= 8715 1112
imp 9795 89
all 9796
imp 9797 89
imp 123 9798
imp 9794 9799
all 9800
+ 3783 1
= 9802 127
imp 9803 89
all 9804
imp 9805 89
* 3783 17
+ 9807 1
= 9808 163
imp 9809 89
all 9810
imp 9811 89
imp 123 9812
imp 9806 9813
all 9814
all 9815
spec 172 313 2212
spec 9816 17 9817
spec 9801 5 9818
spec 9790 1 9819
mp 1673 9820 2212
mp 123 9821 2212
mp 9196 9780 9822
intro 9823
intro 9824
intro 9825
gen 9826
gen 9827
gen 9828
gen 9829
mp 1686 9501 9830
intro 9831
imp 1254 1659
imp 1798 9833
imp 850 9834
spec 1663 5 2212
spec 9835 1 9836
mp 846 9837 2212
= 51 5
spec 3076 5 3077
mp 979 9840 2212
subst 980 5 51 2212 3627
mp 9839 9841 9842
intro 9843
mp 1658 9838 9844
spec 8861 1 8862
mp 201 9846 2212
mp 202 9845 9847
intro 9848
intro 9849
intro 9850
gen 9851
gen 9852
mp 1669 9832 9853
intro 9854
spec 968 5 8449
mp 846 9856 2212
mp 1658 9857 2212
mp 119 2212 9858
intro 9859
intro 9860
intro 9861
intro 9862
gen 9863
gen 9864
mp 1664 9855 9865
intro 9866
= 1615 183
imp 9868 89
all 9869
imp 9870 89
+ 3127 1
= 9872 1609
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 9871 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 1655 9882
all 9883
= 1615 0
imp 9885 89
all 9886
imp 9887 89
= 246 1609
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
imp 9888 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
ind 1655
spec 9896 0 2212
mp 1602 9900 2212
intro 9901
mp 9898 9899 9902
= 1615 591
imp 9904 89
all 9905
imp 9906 89
+ 3484 1
= 9908 1609
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9907 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 1746 9918
spec 1651 5 2212
spec 9919 1 9920
mp 1634 9921 2212
mp 1649 2212 9922
intro 9923
gen 9924
mp 1654 2212 9925
intro 9926
dne 9927
intro 9928
gen 9929
mp 9884 9903 9930
mp 1656 9867 9931
intro 9932
= 9126 183
imp 9934 89
all 9935
imp 9936 89
s 6
* 9938 9938
= 9872 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9937 9944
imp 9945 89
spec 1647 208 2212
* 3127 3127
= 7 9948
imp 9949 89
all 9950
imp 9951 89
imp 9952 89
imp 9139 9953
imp 9954 89
= 8 8661
imp 9956 89
all 9957
imp 9958 89
= 1609 1
imp 9959 9960
imp 9139 9961
spec 229 9142 2212
spec 9962 6 9963
= 1639 5
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9969 3146
spec 1605 6 2212
spec 9970 9142 9971
mp 9877 9972 2212
mp 9937 9964 9973
mp 1631 2212 2212
intro 9975
intro 9976
mp 1633 2212 9977
intro 9978
dne 9979
mp 1631 9974 9980
spec 1622 208 2212
subst 9955 9142 6 9981 9982
mp 9946 9947 9983
intro 9984
mp 1649 2212 9985
intro 9986
spec 1647 1 2212
imp 136 8676
imp 1735 9989
= 8880 17
imp 9991 89
all 9992
imp 9993 89
imp 123 8925
imp 9994 9995
all 9996
spec 140 2456 2212
spec 9997 5 9998
spec 9990 6 9999
mp 1627 10000 9402
mp 2409 10001 4740
mp 9871 2212 10002
mp 9876 10003 2212
intro 10004
mp 9879 9988 10005
intro 10006
mp 1649 2212 10007
intro 10008
mp 9877 9987 10009
intro 10010
dne 10011
intro 10012
gen 10013
gen 10014
mp 1652 9933 10015
intro 10016
spec 107 2456 2212
mp 1619 2212 10018
spec 1613 1 2212
mp 1613 10019 10020
intro 10021
gen 10022
mp 1623 10017 10023
intro 10024
s 2456
+ 10026 1573
= 10027 9142
spec 1611 1573 2212
+ 1607 5320
= 10030 1
+ 1 2456
+ 1 10032
+ 51 10033
= 1 1609
* 246 246
* 4651 4651
= 10037 1
+ 246 10032
spec 4811 10032 8285
* 1 246
+ 5381 10041
* 5 4651
+ 5355 10043
= 10044 1
+ 246 10041
+ 4651 10043
= 10047 4809
= 10043 1
+ 52 2456
* 5 51
+ 10051 369
+ 1 369
= 10052 10053
spec 53 1 2212
refl 10050
law 10056
subst 10054 52 1 10055 10057
* 5 246
+ 10051 59
= 10059 10060
spec 74 1 2212
spec 73 51 10062
spec 10061 1 10063
subst 10049 10050 10032 10058 10064
refl 10046
law 10066
subst 10048 10041 10032 10065 10067
+ 1 10043
= 10044 10069
= 5355 1
= 5365 1
+ 51 55
= 5368 246
refl 10073
law 10075
subst 10074 55 1 2316 10076
= 5365 8375
refl 5382
law 10079
subst 10078 1595 51 4825 10080
subst 10072 10073 246 10077 10081
spec 5383 1 5389
subst 10071 5382 246 10082 10083
refl 10042
law 10085
subst 10070 5381 246 10084 10086
subst 10045 10046 10039 10068 10087
spec 4841 1 4842
spec 4840 246 10089
subst 10038 10042 10039 10088 10090
subst 10038 10039 10034 10040 10091
* 246 208
* 4651 6
= 10094 4838
refl 10093
law 10096
subst 10095 208 246 8309 10097
* 1 6
= 1609 10099
refl 9142
law 10101
subst 10100 208 246 8309 10102
subst 9960 10093 10036 10098 10103
subst 9960 10036 10034 10092 10104
subst 10035 9142 10034 10105 10102
+ 51 2456
+ 10107 1573
+ 51 369
+ 10109 5320
= 10110 1
+ 2456 1573
+ 51 10112
+ 369 5320
+ 51 10114
= 10115 246
= 10114 1
+ 2456 1
+ 1 10118
+ 369 5
+ 5 10120
= 10121 8
= 1615 10053
spec 15 2456 2212
spec 10123 1 10124
refl 10119
law 10126
subst 10122 10118 10032 10125 10127
+ 369 8
+ 5 1615
= 10129 10130
+ 1730 8
+ 5 1731
= 10132 10133
all 10134
spec 34 2456 2212
spec 10135 1 10136
spec 10131 1 10137
subst 10117 10119 10033 10128 10138
refl 10113
law 10140
subst 10116 10112 10033 10139 10141
+ 10109 1
+ 51 1615
= 10143 10144
spec 4812 2456 4813
spec 10145 1573 10146
subst 10111 10113 10034 10142 10147
+ 1 5320
= 10030 10149
= 1607 1
+ 2456 51
spec 10123 51 10124
+ 369 51
= 1 10154
= 10154 1
+ 2456 0
s 10157
+ 369 0
s 10159
= 10160 208
add0 2456
law 10162
refl 10158
law 10164
subst 10161 10157 2456 10163 10165
addS 2456 0
law 10167
subst 10156 10158 10026 10166 10168
refl 10152
law 10170
subst 10155 10152 10026 10169 10171
subst 10151 10152 10107 10153 10172
refl 10027
law 10174
subst 10150 10026 10107 10173 10175
subst 10031 10108 10034 10148 10176
subst 10031 10034 9142 10106 10177
mp 10028 10029 10178
intro 10179
gen 10180
mp 1614 10025 10181
intro 10182
mp 201 2212 5570
intro 10184
dne 10185
intro 10186
gen 10187
gen 10188
mp 1606 10183 10189
intro 10190
+ 1589 0
= 10192 0
spec 1592 0 2212
= 10192 1
= 10192 6516
mul0 0
law 10197
refl 10192
law 10199
subst 10196 1589 0 10198 10200
subst 10195 6513 0 6515 10201
mp 10193 10194 10202
intro 10203
mp 1594 2212 10204
= 4849 1595
spec 1597 0 2212
= 4849 1
= 1 1595
refl 1595
law 10210
subst 10209 1595 51 4825 10211
subst 10208 51 1595 10212 4853
mp 10206 10207 10213
intro 10214
mp 1599 10205 10215
intro 10216
mp 1602 10191 10217
intro 10218
spec 5708 1 2212
subst 980 5 1573 2212 3627
subst 5573 1573 5 10221 8385
mp 1579 10220 10222
intro 10223
mp 5710 2212 10224
intro 10225
gen 10226
mp 1576 2212 10227
intro 10228
dne 10229
intro 10230
mp 1583 2212 10231
spec 5188 1 2212
subst 5651 1578 5 2212 5653
subst 1253 1578 1573 8385 10234
mp 1574 10233 10235
intro 10236
mp 5190 2212 10237
intro 10238
gen 10239
mp 1581 2212 10240
intro 10241
dne 10242
intro 10243
mp 1584 10232 10244
intro 10245
gen 10246
mp 1588 10219 10247
intro 10248
= 7 874
imp 10250 89
all 10251
imp 10252 89
+ 879 5
= 542 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10253 10259
imp 10260 89
imp 846 891
imp 891 846
imp 10263 89
imp 10262 10264
imp 10265 89
imp 10261 10266
imp 7516 10267
= 25 394
imp 10269 89
all 10270
imp 10271 89
imp 850 132
imp 132 850
imp 10274 89
imp 10273 10275
imp 10276 89
imp 558 10277
imp 10272 10278
all 10279
* 3127 542
s 10281
= 7 10282
imp 10283 89
all 10284
imp 10285 89
* 1 10282
+ 10287 5
= 549 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10286 10293
imp 10294 89
= 128 183
imp 10296 89
all 10297
imp 10298 89
imp 850 10299
imp 10299 850
imp 10301 89
imp 10300 10302
imp 10303 89
imp 10295 10304
imp 541 10305
all 10306
imp 10280 10307
all 10308
= 7 3219
imp 10310 89
all 10311
imp 10312 89
+ 3224 5
= 542 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10313 10319
imp 10320 89
imp 846 3383
imp 3383 846
imp 10323 89
imp 10322 10324
imp 10325 89
imp 10321 10326
imp 6713 10327
all 10328
ind 10280
= 70 51
imp 10331 89
all 10332
imp 10333 89
spec 974 5 2212
mp 986 10335 2212
= 184 3246
imp 10337 89
all 10338
imp 10339 89
+ 3251 17
= 549 10341
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 10340 10346
imp 10347 89
imp 3271 119
imp 10348 10349
spec 3303 1 3342
spec 10350 51 10351
mp 10321 10352 2212
mp 3232 10353 2212
subst 850 1 51 10354 2212
mp 10334 10336 10355
intro 10356
dne 10357
intro 10358
mp 10322 2212 10359
= 25 51
imp 10361 89
all 10362
imp 10363 89
imp 136 966
imp 1443 10365
spec 3371 5 3372
spec 10366 51 10367
mp 979 10368 2350
= 128 0
imp 10370 89
all 10371
imp 10372 89
imp 112 136
imp 10373 10374
spec 7461 0 7462
spec 10375 51 10376
mp 3383 10377 2212
mp 3379 10378 3389
mp 10364 10369 10379
mp 3363 3364 10380
intro 10381
dne 10382
intro 10383
mp 10323 10360 10384
intro 10385
intro 10386
intro 10387
gen 10388
mp 10329 10330 10389
= 7 1525
imp 10391 89
all 10392
imp 10393 89
+ 1530 5
= 720 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10394 10400
imp 10401 89
imp 10402 89
all 10403
* 183 720
s 10405
= 7 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 5
= 902 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
= 3320 348
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 337 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
all 10432
spec 365 542 2212
spec 10433 394 10434
spec 10422 5 10435
= 143 313
imp 10437 89
all 10438
imp 10439 89
imp 2592 10440
imp 10440 2592
imp 10442 89
imp 10441 10443
imp 10444 89
imp 3452 89
imp 2597 147
imp 147 2597
imp 10448 89
imp 10447 10449
imp 10450 89
imp 3748 3441
imp 3115 10452
imp 972 10453
= 5 3754
imp 3561 10455
imp 3565 1291
imp 10457 89
imp 10456 10458
imp 10459 89
imp 298 3765
imp 3765 298
imp 10462 89
imp 10461 10463
imp 10464 89
imp 10460 10465
imp 3753 10466
imp 972 10467
all 10468
imp 446 2302
imp 2302 446
imp 10471 89
imp 10470 10472
imp 10473 89
* 17 593
= 5 10475
imp 3794 10476
imp 3798 1291
imp 10478 89
imp 10477 10479
imp 10480 89
imp 10481 3811
imp 10474 10482
imp 972 10483
all 10484
all 10485
spec 1503 17 2212
spec 10486 1 10487
spec 10469 5 10488
spec 10454 127 10489
mp 2584 10490 2212
* 591 720
s 10492
= 7 10493
imp 10494 89
all 10495
imp 10496 89
* 1 10493
+ 10498 5
= 902 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10497 10504
imp 10505 89
= 2682 142
imp 10507 89
all 10508
imp 10509 89
imp 2628 10510
imp 10510 2628
imp 10512 89
imp 10511 10513
imp 10514 89
imp 10506 10515
imp 2673 10516
spec 10517 1 2212
spec 3675 394 3676
mp 3665 10519 3678
mp 1523 10520 2212
mp 2400 10518 10521
mp 10402 10522 2212
mp 10451 10491 10523
= 184 1540
imp 10525 89
all 10526
imp 10527 89
+ 1545 17
= 720 10529
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
imp 10528 10534
imp 10535 89
= 592 549
imp 10537 89
all 10538
imp 10539 89
= 184 10493
imp 10541 89
all 10542
imp 10543 89
+ 10498 17
= 902 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10544 10550
imp 10551 89
* 3484 720
s 10553
= 7 10554
imp 10555 89
all 10556
imp 10557 89
* 1 10554
+ 10559 5
= 902 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 10558 10565
imp 10566 89
imp 10567 3506
imp 10552 10568
imp 10540 10569
= 3510 720
imp 10571 89
all 10572
imp 10573 89
* 593 902
s 10575
= 184 10576
imp 10577 89
all 10578
imp 10579 89
* 1 10576
+ 10581 17
= 3320 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10580 10587
imp 10588 89
* 3530 902
s 10590
= 7 10591
imp 10592 89
all 10593
imp 10594 89
* 1 10591
+ 10596 5
= 3320 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10595 10602
imp 10603 89
imp 10604 3569
imp 10589 10605
imp 10574 10606
all 10607
spec 4055 17 2212
spec 10608 1 10609
spec 10570 5 10610
mp 1523 10611 2212
mp 10402 10612 2212
mp 10536 10613 2212
mp 10446 10524 10614
mp 10445 2212 10615
intro 10616
gen 10617
mp 10404 10436 10618
intro 10619
dne 10620
intro 10621
intro 10622
gen 10623
intro 10624
gen 10625
mp 10309 10390 10626
spec 10280 17 10627
spec 10268 5 10628
mp 3110 10629 7555
mp 499 10630 2212
intro 10631
intro 10632
intro 10633
intro 10634
gen 10635
gen 10636
gen 10637
gen 10638
gen 10639
mp 1572 10249 10640
intro 10641
imp 2686 123
imp 10272 10643
spec 139 127 2403
spec 10644 313 10645
mp 1461 2212 2212
intro 10647
intro 10648
mp 1464 2212 10649
intro 10650
dne 10651
mp 1485 2212 2212
intro 10653
intro 10654
mp 1487 2212 10655
intro 10656
dne 10657
mp 1484 10658 2212
subst 846 5 17 10659 2212
mp 446 10652 10660
mp 393 10646 10661
mp 3669 10662 3922
intro 10663
mp 1493 2212 10664
imp 759 89
subst 980 5 17 10659 3627
mp 1464 2212 4687
intro 10668
dne 10669
= 7 591
imp 10671 89
all 10672
imp 10673 89
spec 281 127 4912
spec 224 313 4918
mp 1492 10676 2212
mp 10666 10677 2212
mp 10674 10675 10678
mp 393 10670 10679
subst 846 17 5 10667 10680
mp 298 2212 10681
intro 10682
subst 972 1 313 2212 2212
mp 1480 2212 10684
intro 10685
dne 10686
mp 298 2212 10687
intro 10688
mp 10666 10683 10689
intro 10690
dne 10691
intro 10692
mp 1494 10665 10693
intro 10694
mp 1497 2212 10695
intro 10696
spec 125 1 2212
spec 124 313 10698
imp 756 759
imp 759 756
imp 10701 89
imp 10700 10702
spec 993 313 4100
mp 972 10704 2212
mp 1480 10705 2212
mp 10700 2212 2212
intro 10707
intro 10708
mp 10703 10706 10709
intro 10710
dne 10711
* 127 591
= 59 10713
imp 10714 89
all 10715
imp 10716 89
imp 1766 756
imp 10717 10718
imp 10718 10717
imp 10720 89
imp 10719 10721
spec 4129 313 4131
mp 972 10723 2212
mp 10719 2212 2212
intro 10725
intro 10726
mp 10722 10724 10727
intro 10728
dne 10729
mp 1483 2212 2212
intro 10731
intro 10732
mp 1487 2212 10733
intro 10734
dne 10735
mp 1480 10736 2212
subst 846 5 1481 10737 2212
mp 10717 10730 10738
mp 1766 10739 2212
mp 756 10712 10740
mp 759 10699 10741
mp 1492 2212 10742
intro 10743
mp 446 10652 2212
mp 393 10646 10745
mp 3669 10746 3922
mp 1492 2212 10747
intro 10748
mp 1766 10744 10749
intro 10750
dne 10751
intro 10752
mp 1493 2212 10753
subst 980 5 1481 10737 3627
imp 2298 4121
spec 279 1 2212
spec 278 17 10757
spec 10756 313 10758
mp 446 10759 10680
subst 846 1481 5 10755 10760
mp 298 2212 10761
intro 10762
* 142 593
= 59 10764
imp 10765 89
all 10766
imp 10767 89
subst 770 1 313 2212 2854
* 593 1
= 10770 5
imp 10771 89
all 10772
imp 10773 89
* 591 127
= 10775 1
+ 17 1378
= 1 10713
= 10713 1
* 17 9719
* 127 9721
= 10781 1
* 17 51
+ 10783 1378
* 127 51
+ 10785 2780
+ 1 2780
= 10786 10787
spec 53 17 2212
refl 10784
law 10790
subst 10788 10783 17 10789 10791
* 127 246
+ 10785 268
= 10793 10794
* 142 8
+ 1145 1147
= 10796 10797
all 10798
spec 74 17 2212
spec 10799 51 10800
spec 10795 127 10801
subst 10782 10784 10777 10792 10802
= 10713 268
refl 1481
law 10805
subst 10804 313 9719 9763 10806
subst 10779 10780 10777 10803 10807
subst 10778 1481 10777 10808 10806
* 9719 17
* 9721 127
= 10811 1
+ 2317 378
+ 780 1237
= 10814 1
+ 17 378
+ 127 1237
= 10817 128
refl 10816
law 10819
subst 10818 378 1378 2791 10820
+ 1 1237
= 10814 10822
spec 56 17 2212
refl 10813
law 10825
subst 10823 2317 17 10824 10826
subst 10815 10816 10777 10821 10827
spec 9741 17 9742
subst 10812 10813 10777 10828 10829
= 10775 2467
refl 9182
law 10832
subst 10831 313 9719 9763 10833
subst 10776 10810 10777 10830 10834
subst 10776 10777 1481 10809 10835
= 9182 9182
= 601 10775
imp 10838 89
spec 10839 17 2212
mp 10837 10840 10833
intro 10841
subst 10774 9182 1481 10836 10842
subst 10768 313 1 10769 10843
subst 846 1481 5 10755 10844
mp 298 2212 10845
intro 10846
mp 10666 10763 10847
intro 10848
dne 10849
intro 10850
mp 1494 10754 10851
intro 10852
mp 1497 2212 10853
intro 10854
mp 1484 10697 10855
intro 10856
dne 10857
intro 10858
intro 10859
intro 10860
gen 10861
gen 10862
gen 10863
gen 10864
mp 1504 10642 10865
intro 10866
imp 276 850
imp 850 276
imp 10869 89
imp 10868 10870
imp 527 1412
all 10872
imp 398 757
imp 298 10874
all 10875
= 59 161
imp 10877 89
all 10878
imp 10879 89
imp 10880 298
imp 298 10880
imp 10882 89
imp 10881 10883
imp 10884 89
imp 10876 10885
all 10886
spec 1438 5 2212
spec 10887 1 10888
spec 1436 17 10889
mp 2581 2212 2212
intro 10891
intro 10892
mp 2583 2212 10893
intro 10894
dne 10895
spec 2580 1 10896
mp 527 10897 2212
mp 758 10898 2212
subst 527 1 127 10899 2212
mp 1172 2212 10900
intro 10901
dne 10902
intro 10903
intro 10904
gen 10905
mp 10873 10890 10906
mp 10868 2212 2212
intro 10908
intro 10909
mp 10871 10907 10910
intro 10911
dne 10912
mp 276 10913 2212
intro 10914
intro 10915
mp 1452 2212 10916
imp 2592 2588
imp 2623 2619
all 10919
spec 279 17 2212
spec 10920 1 10921
spec 10918 5 10922
mp 1450 2212 2212
mp 850 10923 10924
subst 2597 64 59 8847 10925
mp 276 2212 10926
intro 10927
imp 1172 4204
spec 10920 5 10921
spec 10929 1 10930
mp 272 10931 2212
mp 276 2212 10932
intro 10933
mp 1450 10928 10934
intro 10935
dne 10936
intro 10937
mp 1453 10917 10938
intro 10939
intro 10940
gen 10941
gen 10942
gen 10943
mp 1460 10867 10944
intro 10945
imp 1382 298
imp 298 1382
imp 10948 89
imp 10947 10949
= 59 2780
imp 10951 89
all 10952
imp 10953 89
imp 10954 446
imp 446 10954
imp 10956 89
imp 10955 10957
imp 10958 89
imp 10876 10959
imp 10880 527
imp 527 10880
imp 10962 89
imp 10961 10963
imp 10964 89
imp 1414 10965
all 10966
spec 1426 5 2212
spec 10967 17 10968
spec 10960 1 10969
mp 1430 10970 2212
mp 10947 2212 2212
intro 10972
intro 10973
mp 10950 10971 10974
intro 10975
dne 10976
subst 846 69 2461 2470 2212
mp 1382 10977 10978
intro 10979
mp 1431 2212 10980
= 70 163
imp 10982 89
all 10983
imp 10984 89
imp 2029 10985
spec 278 5 10757
spec 10986 17 10987
mp 298 10988 2212
subst 846 2461 69 2473 10989
intro 10990
mp 1432 10981 10991
intro 10992
intro 10993
gen 10994
gen 10995
gen 10996
mp 1439 10946 10997
intro 10998
= 59 163
imp 11000 89
all 11001
imp 11002 89
imp 446 960
imp 298 11004
all 11005
imp 11006 89
imp 1399 11007
imp 11008 89
imp 11009 89
imp 97 11010
imp 11011 89
= 55 127
imp 11013 89
all 11014
imp 11015 89
imp 527 960
imp 446 11017
all 11018
imp 11019 89
imp 11016 11020
imp 11021 89
imp 11022 89
imp 1399 11023
imp 11024 89
= 59 1237
imp 11026 89
all 11027
imp 11028 89
* 142 51
= 59 11030
imp 11031 89
all 11032
imp 11033 89
imp 11029 11034
imp 10880 11035
imp 11025 11036
= 55 142
imp 11038 89
all 11039
imp 11040 89
imp 398 960
imp 527 11042
all 11043
imp 11044 89
imp 11041 11045
imp 11046 89
imp 11047 89
imp 11016 11048
imp 11049 89
= 59 10783
imp 11051 89
all 11052
imp 11053 89
imp 1377 11054
imp 1382 11055
imp 11050 11056
all 11057
imp 1358 527
imp 398 11059
all 11060
imp 11061 89
imp 1350 11062
imp 11063 89
imp 11064 89
imp 1354 11065
imp 11066 89
imp 1372 1382
imp 1377 11068
imp 11067 11069
all 11070
all 11071
spec 1389 1 2212
spec 1388 5 11073
spec 11072 51 11074
spec 11058 17 11075
spec 11037 1 11076
spec 1410 1 2212
spec 1409 5 11078
mp 1414 11079 2212
mp 11012 11077 11080
= 2648 70
spec 11001 17 2212
= 1 163
refl 70
law 11085
subst 11084 70 2648 2761 11086
mp 11082 11083 11087
intro 11088
mp 11003 11081 11089
mp 1418 11090 2212
subst 846 10783 17 10789 11091
intro 11092
mp 1419 2212 11093
spec 10756 5 10758
mp 446 11095 2212
intro 11096
mp 1420 11094 11097
intro 11098
intro 11099
gen 11100
gen 11101
gen 11102
mp 1427 10999 11103
intro 11104
spec 97 5 2212
mp 1399 2212 11106
spec 97 1 2212
mp 97 2212 11108
spec 1391 1 2212
spec 988 51 11110
spec 10872 1 2212
mp 446 11112 2212
mp 298 11113 2212
mp 757 11111 11114
intro 11115
intro 11116
gen 11117
mp 1402 11109 11118
intro 11119
mp 1405 11107 11120
intro 11121
intro 11122
gen 11123
gen 11124
mp 1411 11105 11125
intro 11126
spec 92 5 2212
subst 850 5 1 2212 11128
intro 11129
gen 11130
gen 11131
mp 1392 11127 11132
intro 11133
* 127 542
= 59 11135
imp 11136 89
all 11137
imp 11138 89
= 59 4283
imp 11140 89
all 11141
imp 11142 89
* 142 549
= 59 11144
imp 11145 89
all 11146
imp 11147 89
* 142 542
= 59 11149
imp 11150 89
all 11151
imp 11152 89
imp 11153 298
imp 11148 11154
all 11155
imp 11156 89
imp 11143 11157
imp 11158 89
imp 11159 89
imp 11139 11160
imp 11161 89
imp 11162 89
all 11163
* 394 720
= 59 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 1064
all 11170
imp 11171 89
imp 298 11172
imp 11173 89
imp 11174 89
imp 11148 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
spec 1330 2514 2212
spec 11180 2752 11181
= 70 2780
imp 11183 89
all 11184
imp 11185 89
= 268 4283
imp 11187 89
all 11188
imp 11189 89
= 268 11135
imp 11191 89
all 11192
imp 11193 89
mp 11159 2212 2212
intro 11195
intro 11196
mp 11161 2212 11197
intro 11198
dne 11199
mp 11156 2212 2212
intro 11201
intro 11202
mp 11158 11200 11203
intro 11204
dne 11205
spec 11155 17 11206
= 1368 1368
spec 11192 394 2212
refl 1368
law 11210
mp 11208 11209 11211
intro 11212
mp 11194 11207 11213
= 1373 1373
spec 11188 142 2212
refl 1373
law 11217
mp 11215 11216 11218
intro 11219
mp 11190 11214 11220
* 142 394
= 268 11222
imp 11223 89
all 11224
imp 11225 89
= 70 11222
imp 11227 89
all 11228
imp 11229 89
imp 850 2597
imp 1172 11231
imp 846 2628
imp 2623 11233
all 11234
spec 854 17 2212
spec 11235 5 11236
spec 11232 2780 11237
= 268 11149
imp 11239 89
all 11240
imp 11241 89
= 268 11144
imp 11243 89
all 11244
imp 11245 89
* 394 549
= 59 11247
imp 11248 89
all 11249
imp 11250 89
imp 11251 446
imp 11169 11252
= 70 11149
imp 11254 89
all 11255
imp 11256 89
all 11253
imp 11258 89
imp 11257 11259
= 70 11144
imp 11261 89
all 11262
imp 11263 89
imp 11260 89
imp 11265 89
imp 11264 11266
mp 11265 2212 2212
intro 11268
intro 11269
mp 11267 2212 11270
intro 11271
dne 11272
mp 11258 2212 2212
intro 11274
intro 11275
mp 11260 11273 11276
intro 11277
dne 11278
spec 11253 17 11279
mp 11246 11280 2212
mp 11242 11281 2212
mp 272 11238 11282
* 394 542
= 59 11284
imp 11285 89
all 11286
imp 11287 89
* 6561 1
= 11289 1112
imp 11290 89
all 11291
imp 11292 89
imp 846 11293
* 7818 1
= 11295 1970
imp 11296 89
all 11297
imp 11298 89
imp 846 11299
all 11300
spec 1339 127 2212
spec 11301 1 11302
spec 11294 142 11303
= 59 720
imp 11305 89
all 11306
imp 11307 89
imp 2665 1358
imp 11308 11309
= 1114 542
imp 11311 89
all 11312
imp 11313 89
all 11310
imp 11315 89
imp 11314 11316
imp 11317 89
imp 11318 89
imp 2733 11319
mp 11318 2212 2212
intro 11321
intro 11322
mp 11320 2212 11323
intro 11324
dne 11325
mp 11315 2212 2212
intro 11327
intro 11328
mp 11317 11326 11329
intro 11330
dne 11331
spec 11310 1 11332
= 2535 11144
imp 11334 89
all 11335
imp 11336 89
imp 11293 846
imp 6797 11338
imp 6298 89
imp 11299 846
imp 11340 11341
all 11342
spec 1345 127 2212
spec 11343 1 11344
spec 11339 542 11345
mp 2699 11346 2212
= 1 1145
refl 268
law 11349
subst 11348 268 5 2212 11350
mp 11264 2212 2212
intro 11352
intro 11353
mp 11267 2212 11354
intro 11355
dne 11356
subst 11169 5 268 11351 11357
mp 11337 11347 11358
mp 2665 11333 11359
= 2535 11149
imp 11361 89
all 11362
imp 11363 89
spec 11339 394 11345
mp 2699 11365 2212
mp 11257 2212 2212
intro 11367
intro 11368
mp 11260 11273 11369
intro 11370
dne 11371
subst 11251 5 268 11351 11372
mp 11364 11366 11373
mp 1358 11360 11374
mp 398 11304 11375
subst 11288 268 5 2212 11376
mp 11230 11283 11377
mp 11226 2212 11378
intro 11379
gen 11380
mp 849 11221 11381
intro 11382
dne 11383
mp 11186 2212 11384
intro 11385
gen 11386
mp 11164 11182 11387
intro 11388
dne 11389
mp 1382 2212 11390
intro 11391
= 1 1378
= 2467 0
spec 49 17 2212
subst 11394 0 5 4424 11395
refl 2461
law 11397
subst 11393 2461 0 11396 11398
spec 102 1 2212
subst 846 0 2461 11399 11400
mp 1382 2212 11401
intro 11402
mp 1713 11392 11403
intro 11404
dne 11405
intro 11406
intro 11407
intro 11408
gen 11409
gen 11410
gen 11411
gen 11412
gen 11413
mp 1390 11134 11414
intro 11415
spec 270 1 2212
= 142 208
imp 11418 89
all 11419
spec 213 127 2212
mp 2699 11421 2212
= 163 17
= 4279 235
* 127 208
= 4282 11425
= 161 127
imp 11426 11427
spec 4293 17 4294
spec 11428 1 11429
= 4297 268
* 161 394
= 11432 1
* 4306 17
= 11434 1
spec 4320 17 4321
subst 11435 161 1373 11436 2212
* 5 2780
= 1 11434
* 11222 17
= 11440 1
* 142 1368
= 11442 1
* 2752 142
spec 4357 142 4358
= 11432 4319
refl 2759
law 11447
subst 11446 163 2752 4362 11448
= 1 11432
spec 4368 142 4369
subst 11450 2759 2749 11451 11448
subst 11443 2759 11444 11449 11452
subst 11443 11444 11438 11445 11453
* 142 6561
= 11455 1147
spec 4320 5 4321
refl 2739
law 11458
subst 11456 1145 2514 11457 11459
* 11222 1
* 142 1114
= 11461 11462
spec 2541 142 2542
spec 11463 5 11464
subst 11441 2739 2749 11460 11465
subst 11441 2749 11438 11454 11466
= 11434 2648
refl 2736
law 11469
subst 11468 1237 2780 4322 11470
subst 11435 2781 11438 11467 11471
subst 11439 2736 11438 11472 11470
subst 11433 11444 11438 11445 11449
subst 11433 11438 2736 11473 11474
subst 11433 2736 1373 11437 11475
subst 11431 142 208 2212 11476
mp 11424 11430 11477
mp 11423 2212 11478
intro 11479
gen 11480
mp 11420 11422 11481
intro 11482
dne 11483
mp 843 11417 11484
intro 11485
mp 272 2212 11486
intro 11487
gen 11488
mp 1335 2212 11489
intro 11490
dne 11491
intro 11492
intro 11493
gen 11494
gen 11495
gen 11496
mp 1346 11416 11497
intro 11498
* 1237 1
= 11500 161
imp 11501 89
all 11502
imp 11503 89
spec 11502 1 2212
* 142 163
= 11506 1147
refl 4470
law 11508
subst 11507 70 5 2212 11509
= 1 11506
= 11506 1
* 127 2648
* 142 2752
= 11514 1
* 1 378
* 5 1237
= 11517 59
refl 11516
law 11519
subst 11518 378 1378 2791 11520
* 2467 17
spec 2520 17 2522
* 268 17
* 1145 127
= 11525 2467
refl 11524
law 11527
subst 11526 268 2467 2530 11528
= 1 11525
spec 2537 17 2543
subst 11530 11524 11513 11531 11528
subst 11515 11524 11522 11529 11532
subst 11515 11522 11516 11523 11533
subst 11515 11516 2746 11521 11534
subst 11507 70 2648 2761 11509
subst 11512 11513 2746 11535 11536
subst 11511 4470 2746 11537 11509
subst 2737 2746 4470 11538 2795
subst 2737 4470 163 11510 11539
mp 1333 11505 11540
intro 11541
mp 11504 2212 11542
intro 11543
gen 11544
mp 845 2212 11545
intro 11546
dne 11547
intro 11548
gen 11549
gen 11550
gen 11551
mp 1340 11499 11552
intro 11553
imp 398 1064
all 11555
imp 11556 89
imp 298 11557
imp 11558 89
imp 11559 89
imp 527 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 3110 11565
imp 891 1325
all 11567
spec 1328 5 2212
spec 11568 5 11569
spec 11566 1 11570
mp 3106 11571 4081
gen 11572
gen 11573
mp 1331 11554 11574
intro 11575
= 25 313
imp 11577 89
all 11578
imp 11579 89
imp 11580 1325
all 11581
all 11582
imp 1328 11583
all 11584
imp 3383 1325
all 11586
all 11587
ind 1328
imp 446 1001
all 11590
imp 11591 89
imp 92 11592
imp 11593 89
imp 11594 89
imp 298 11595
imp 11596 89
spec 1323 1 2212
imp 8865 89
all 11599
imp 11600 89
imp 446 446
imp 298 11602
all 11603
imp 11604 89
imp 11601 11605
imp 11606 89
imp 11607 89
imp 846 11608
imp 11609 89
spec 999 5 2212
mp 3383 11611 2212
subst 980 5 0 11612 3627
spec 1009 1 2212
subst 11610 0 5 11613 11614
mp 11597 11598 11615
intro 11616
intro 11617
gen 11618
gen 11619
mp 11588 11589 11620
imp 1025 770
= 1028 17
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 453 11627
imp 11628 89
imp 523 11629
imp 11630 89
imp 11622 11631
imp 11632 89
imp 11633 89
all 11634
spec 1061 5 5764
imp 1316 89
all 11637
imp 11638 89
imp 1198 89
all 11640
imp 10272 1325
= 25 542
imp 11643 89
all 11644
imp 11645 89
imp 11646 1325
all 11647
spec 11648 1 2212
spec 11642 17 11649
= 128 591
imp 11651 89
all 11652
imp 11653 89
spec 7377 313 7379
mp 11630 2212 2212
intro 11656
intro 11657
mp 11632 2212 11658
intro 11659
dne 11660
mp 523 11661 6763
mp 453 2212 2212
intro 11663
intro 11664
mp 11628 11662 11665
intro 11666
dne 11667
mp 453 11655 11668
mp 11654 11669 2212
mp 10674 10675 11670
mp 393 11650 11671
imp 1358 1182
all 11673
imp 11674 89
imp 527 11675
imp 11676 89
imp 11677 89
imp 398 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
spec 11681 1 2212
imp 1938 4167
+ 1114 127
= 11686 142
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 798 11691
imp 11692 89
imp 1944 11693
imp 11694 89
imp 11685 11695
imp 11696 89
imp 1358 298
imp 527 11698
all 11699
imp 11700 89
imp 398 11701
imp 11702 89
imp 11703 89
imp 446 11704
imp 11705 89
imp 11706 11680
imp 11697 11707
imp 6298 6698
= 6305 394
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 713 11714
imp 11715 89
imp 6304 11716
imp 11717 89
imp 11709 11718
imp 11719 89
imp 2665 298
imp 446 11721
all 11722
imp 11723 89
imp 1358 11724
imp 11725 89
imp 11726 89
imp 298 11727
imp 11728 89
imp 2665 11698
all 11730
imp 11731 89
imp 398 11732
imp 11733 89
imp 11734 89
imp 1358 11735
imp 11736 89
imp 11729 11737
imp 11720 11738
all 11739
imp 6354 1291
= 6364 127
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 6363 11746
imp 11747 89
imp 6359 11748
imp 11749 89
imp 11741 11750
imp 11751 89
imp 11308 298
imp 446 11753
all 11754
imp 11755 89
imp 2665 11756
imp 11757 89
imp 11758 89
imp 298 11759
imp 11760 89
imp 11308 1073
all 11762
imp 11763 89
imp 446 11764
imp 11765 89
imp 11766 89
imp 2665 11767
imp 11768 89
imp 11761 11769
imp 11752 11770
all 11771
all 11772
spec 1321 127 2212
spec 11773 17 11774
spec 11740 5 11775
spec 11708 1 11776
mp 1308 11777 2212
mp 1198 11778 2212
mp 1316 11684 11779
intro 11780
mp 11683 2212 11781
intro 11782
gen 11783
mp 11641 11672 11784
intro 11785
dne 11786
mp 11639 2212 11787
intro 11788
gen 11789
mp 11635 11636 11790
intro 11791
dne 11792
mp 1325 2212 11793
intro 11794
subst 11610 0 5 4424 11614
mp 11597 11598 11796
intro 11797
mp 1325 2212 11798
intro 11799
mp 1713 11795 11800
intro 11801
dne 11802
intro 11803
gen 11804
gen 11805
intro 11806
gen 11807
mp 11585 11621 11808
mp 1329 11576 11809
intro 11810
imp 398 11698
all 11812
imp 11813 89
imp 398 11814
imp 11815 89
imp 11816 89
imp 527 11817
imp 11818 89
imp 11819 11680
imp 1358 1064
all 11821
imp 11822 89
imp 298 11823
imp 11824 89
imp 11825 89
imp 398 11826
imp 11827 89
imp 446 11698
all 11829
imp 11830 89
imp 398 11831
imp 11832 89
imp 11833 89
imp 298 11834
imp 11835 89
imp 11828 11836
all 11837
spec 1084 17 2212
spec 11838 127 11839
spec 11820 1 11840
= 1123 7349
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
= 5970 6833
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11706 11819
imp 11855 11856
= 6945 6993
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 398 11721
all 11865
imp 11866 89
imp 1358 11867
imp 11868 89
imp 11869 89
imp 527 11870
imp 11871 89
imp 11872 11729
imp 11864 11873
all 11874
+ 142 6393
= 11876 6859
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 527 11753
all 11884
imp 11885 89
imp 2665 11886
imp 11887 89
imp 11888 89
imp 446 11889
imp 11890 89
imp 11891 11761
imp 11883 11892
all 11893
all 11894
spec 1203 127 2212
spec 11895 5 11896
spec 11875 17 11897
spec 11857 1 11898
imp 1938 1026
= 1958 142
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 1246 11905
imp 11906 89
imp 1944 11907
imp 11908 89
imp 11900 11909
imp 11910 89
= 6977 6833
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11911 11918
spec 6165 127 6166
spec 11919 5 11920
mp 1308 11921 2212
mp 11848 11899 11922
mp 1198 11923 2212
mp 1190 11841 11924
intro 11925
intro 11926
gen 11927
gen 11928
gen 11929
gen 11930
mp 1322 11811 11931
intro 11932
+ 163 1
= 11934 142
imp 11935 89
imp 1209 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 523 11941
imp 11942 89
imp 6175 11943
imp 11944 89
imp 11945 89
all 11946
imp 5132 89
imp 453 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 255 11953
imp 11954 89
imp 1227 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
spec 1235 17 2212
spec 11960 5 11961
= 1146 6135
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
spec 11967 1 2212
+ 127 6510
= 7272 11971
spec 1280 0 2212
= 1100 1
+ 163 17
= 11975 1
* 127 0
+ 142 11977
= 1 11978
= 11978 1
= 11978 143
mul0 17
law 11982
refl 11971
law 11984
subst 11981 6510 0 11983 11985
subst 11980 7220 127 7222 11986
subst 11979 11971 127 11987 11985
= 162 394
imp 11989 89
imp 1246 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 389 11995
imp 11996 89
imp 6482 11997
imp 11998 89
imp 1290 2578
= 6195 394
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 1209 12005
imp 12006 89
imp 389 12007
imp 12008 89
imp 12000 12009
imp 12010 89
imp 12011 11935
imp 11999 12012
imp 1938 1045
= 8960 542
imp 12015 89
imp 6321 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 1944 12021
imp 12022 89
imp 12014 12023
imp 12024 89
imp 1938 2609
= 1958 542
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 1246 12031
imp 12032 89
imp 1944 12033
imp 12034 89
imp 12026 12035
imp 12036 89
imp 12037 1248
imp 12025 12038
all 12039
= 1210 549
imp 12041 89
imp 1209 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 523 12047
imp 12048 89
imp 1205 12049
imp 12050 89
= 1 542
imp 1025 12052
= 1028 549
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 453 12058
imp 12059 89
imp 523 12060
imp 12061 89
imp 12053 12062
imp 12063 89
= 1011 542
imp 12064 12065
imp 12051 12066
all 12067
all 12068
spec 1276 127 2212
spec 12069 17 12070
spec 12040 1 12071
spec 12013 5 12072
mp 11945 12073 2212
mp 2005 12074 2212
subst 11976 127 11971 11988 12075
+ 2648 5
= 1 11975
= 11975 42
refl 1047
law 12080
subst 12079 70 2648 2761 12081
subst 12078 1047 12077 12082 12081
+ 5 2648
spec 4653 2648 4654
= 1100 25
refl 7272
law 12087
subst 12086 70 2648 2761 12088
subst 11974 12084 12077 12085 12089
subst 11974 12077 1047 12083 12090
subst 11974 1047 11971 12076 12091
mp 11972 11973 12092
intro 12093
mp 1282 11970 12094
intro 12095
mp 11969 2212 12096
intro 12097
gen 12098
mp 11947 11962 12099
intro 12100
dne 12101
intro 12102
gen 12103
gen 12104
gen 12105
mp 1289 11933 12106
intro 12107
imp 1290 1025
= 8917 394
imp 12110 89
imp 1246 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 389 12116
imp 12117 89
imp 12109 12118
imp 12119 89
imp 12011 1214
imp 12120 12121
imp 389 12122
imp 12037 1251
imp 12025 12124
imp 1944 12125
all 12126
imp 12065 89
imp 453 12128
imp 12129 89
imp 12064 12130
imp 12051 12131
imp 523 12132
all 12133
all 12134
spec 1270 127 2212
spec 12135 17 12136
spec 12127 5 12137
spec 12123 1 12138
mp 523 12139 6763
mp 1221 12140 2212
mp 1039 12141 2212
mp 1012 2212 2212
intro 12143
intro 12144
mp 1014 12142 12145
intro 12146
dne 12147
mp 1012 2212 12148
intro 12149
= 475 1
spec 3 1 2212
= 475 13
= 378 2648
subst 12154 17 0 2212 2472
subst 8983 1921 0 7224 12155
refl 1011
law 12157
subst 12153 69 0 12156 12158
subst 12151 2 1 12152 12159
subst 12151 1 127 6774 12160
mp 1012 2212 12161
intro 12162
mp 1341 12150 12163
intro 12164
dne 12165
intro 12166
intro 12167
gen 12168
gen 12169
gen 12170
gen 12171
mp 1277 12108 12172
intro 12173
mp 1218 2212 2212
intro 12175
intro 12176
mp 1220 2212 12177
intro 12178
dne 12179
mp 523 12180 2212
= 475 142
imp 12182 89
imp 1296 12183
imp 12184 89
+ 4306 1
= 12186 542
imp 12187 89
imp 6321 12188
imp 12189 89
imp 1291 89
imp 2369 12191
+ 1237 5
= 12193 394
imp 12194 89
imp 541 12195
imp 12196 89
+ 4306 17
= 12198 542
imp 12199 89
imp 1523 12200
imp 12201 89
imp 6571 6617
imp 12202 12203
+ 4307 127
= 12205 549
imp 12206 89
imp 10540 12207
imp 12208 89
= 394 5
imp 12210 7630
imp 12211 89
imp 6592 12212
imp 12209 12213
all 12214
* 549 542
+ 12216 17
= 12217 720
imp 12218 89
imp 3577 12219
imp 12220 89
= 542 5
imp 12222 1254
imp 12223 89
imp 6614 12224
imp 12221 12225
all 12226
all 12227
spec 6641 127 6657
spec 12228 5 12229
spec 12215 1 12230
spec 12204 17 12231
mp 12197 12232 2212
mp 6545 12233 2212
mp 1291 2212 2212
intro 12235
intro 12236
mp 12192 12234 12237
intro 12238
dne 12239
subst 12190 5 17 12240 2212
intro 12241
mp 6545 12242 6673
mp 1242 2212 12243
intro 12244
gen 12245
mp 6539 2212 12246
intro 12247
dne 12248
intro 12249
mp 6540 12250 6687
intro 12251
mp 1296 12252 6695
intro 12253
mp 389 6708 2212
mp 6543 12254 12255
intro 12256
mp 1211 2212 2212
intro 12258
intro 12259
mp 1213 2212 12260
intro 12261
dne 12262
mp 1211 12257 12263
intro 12264
mp 1209 2212 2212
intro 12266
intro 12267
mp 1213 2212 12268
intro 12269
dne 12270
mp 1209 12265 12271
intro 12272
mp 1214 12273 2212
mp 12185 2212 12274
intro 12275
gen 12276
mp 1216 12181 12277
intro 12278
dne 12279
intro 12280
intro 12281
intro 12282
gen 12283
gen 12284
gen 12285
gen 12286
mp 1271 12174 12287
intro 12288
= 394 208
imp 12290 89
all 12291
spec 367 142 2212
spec 6067 142 6068
mp 6061 12294 6074
intro 6671
intro 12296
mp 1241 2212 12297
intro 12298
dne 12299
mp 798 12295 12300
mp 1944 12293 12301
= 142 17
imp 1252 89
imp 12303 12304
imp 12305 89
* 208 142
+ 12307 127
= 12308 542
imp 12309 89
imp 8232 12310
imp 12311 89
* 208 17
+ 12313 5
= 12314 542
imp 12315 89
imp 188 12316
imp 12317 89
imp 2302 6593
imp 3915 12319
spec 229 142 2212
spec 12320 17 12321
* 6 127
+ 12323 17
= 12324 549
+ 58 142
= 12326 549
imp 12327 393
imp 12325 12328
imp 8800 12329
= 592 313
imp 12331 89
all 12332
imp 12333 89
* 183 5
+ 12335 127
= 12336 720
* 183 1
+ 12338 394
= 12339 720
imp 12340 219
imp 12337 12341
imp 12334 12342
all 12343
= 3510 591
imp 12345 89
all 12346
imp 12347 89
+ 9538 142
= 12349 902
= 617 902
imp 12351 219
imp 12350 12352
imp 12348 12353
all 12354
all 12355
= 599 3320
= 602 3320
imp 12358 219
imp 12357 12359
imp 597 12360
all 12361
all 12362
all 12363
= 599 4026
= 602 4026
imp 12366 219
imp 12365 12367
imp 597 12368
all 12369
all 12370
all 12371
all 12372
spec 611 542 2212
spec 12373 1 12374
spec 12364 5 12375
spec 12356 127 12376
spec 12344 17 12377
spec 12330 142 12378
mp 188 12379 2212
mp 12315 12380 2212
mp 12309 12381 2212
mp 8959 12322 12382
= 3510 183
imp 12384 89
all 12385
imp 12386 89
* 6 394
+ 12388 142
= 12389 549
+ 58 17
= 12391 549
imp 12392 2302
imp 12390 12393
imp 12387 12394
= 3969 313
imp 12396 89
all 12397
imp 12398 89
+ 12335 394
= 12400 720
+ 12338 127
= 12402 720
imp 12403 219
imp 12401 12404
imp 12399 12405
all 12406
= 9802 591
imp 12408 89
all 12409
imp 12410 89
+ 9538 542
= 12412 902
imp 12413 12352
imp 12411 12414
all 12415
all 12416
spec 12364 127 12375
spec 12417 5 12418
spec 12407 142 12419
spec 12395 17 12420
mp 8232 12421 2212
mp 12309 12422 2212
mp 12315 12423 2212
mp 3632 12383 12424
mp 12303 2212 12425
+ 12307 5
= 12308 12427
= 7860 42
imp 12429 12303
= 7918 13
imp 12431 12210
all 12432
spec 46 127 2212
spec 12433 5 12434
spec 12430 12307 12435
= 12389 1
= 549 1
= 12324 12391
refl 142
law 12440
subst 2609 142 17 12425 12441
refl 12314
law 12443
subst 12439 17 142 12442 12444
= 1 12324
subst 12446 12314 542 2212 12444
subst 12438 12314 12427 12445 12447
subst 12437 542 12427 12448 2212
mp 12428 12436 12449
mp 1252 12426 12450
intro 12451
intro 12452
mp 12315 2212 2212
intro 12454
intro 12455
mp 12317 2212 12456
intro 12457
dne 12458
mp 12315 12453 12459
intro 12460
mp 188 2212 2212
intro 12462
intro 12463
mp 12317 2212 12464
intro 12465
dne 12466
mp 188 12461 12467
intro 12468
+ 2467 17
= 12470 549
imp 12471 89
imp 2277 12472
imp 12473 89
subst 12474 394 208 2212 2212
mp 12318 12469 12475
intro 12476
mp 12309 2212 2212
intro 12478
intro 12479
mp 12311 2212 12480
intro 12481
dne 12482
mp 12309 12477 12483
intro 12484
mp 8232 2212 2212
intro 12486
intro 12487
mp 12311 2212 12488
intro 12489
dne 12490
mp 8232 12485 12491
intro 12492
+ 4319 142
= 12494 549
imp 12495 89
imp 3904 12496
imp 12497 89
subst 12498 394 208 2212 2212
mp 12312 12493 12499
mp 12306 2212 12500
intro 12501
gen 12502
mp 12292 12302 12503
intro 12504
dne 12505
intro 12506
intro 12507
gen 12508
gen 12509
gen 12510
gen 12511
gen 12512
gen 12513
mp 1264 12289 12514
intro 12515
= 1011 142
imp 12517 89
imp 453 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 259 12526
spec 1023 5 2212
spec 12527 1 12528
mp 259 12529 8052
imp 11947 89
imp 1251 89
all 12532
imp 12533 89
imp 389 12534
imp 12535 89
imp 6194 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
spec 12539 5 2212
imp 1214 12120
imp 1251 12025
all 12544
imp 12130 12051
all 12546
all 12547
spec 1225 127 2212
spec 12548 17 12549
spec 12545 5 12550
spec 12543 1 12551
mp 1015 12552 2212
mp 1221 12542 12553
intro 12554
mp 12541 2212 12555
intro 12556
gen 12557
mp 1017 2212 12558
intro 12559
dne 12560
mp 12531 2212 12561
intro 12562
gen 12563
mp 1020 12530 12564
intro 12565
dne 12566
mp 1234 2212 12567
intro 12568
imp 206 6455
+ 2371 1
= 12571 17
imp 12572 89
imp 409 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 259 12578
imp 12579 89
imp 12570 12580
imp 12581 89
spec 1232 0 2212
mp 12570 2212 6504
spec 2360 1 2361
mp 259 12585 2212
mp 2352 12586 7637
intro 12587
dne 12588
intro 12589
mp 12579 12584 12590
intro 12591
mp 12582 12583 12592
intro 12593
mp 1234 2212 12594
intro 12595
mp 207 12569 12596
intro 12597
dne 12598
gen 12599
gen 12600
mp 1236 12516 12601
intro 12602
= 246 183
imp 12604 89
all 12605
imp 12606 89
imp 201 259
imp 12607 12608
spec 4261 208 4262
spec 12609 17 12610
spec 6070 1 6071
mp 112 12612 2285
mp 250 12611 12613
mp 1014 2212 11665
intro 12615
dne 12616
mp 453 12614 12617
mp 523 2362 12618
mp 2359 12619 2366
intro 12620
dne 12621
intro 12622
mp 1205 2212 12623
spec 1215 1 2212
mp 1015 12625 2212
intro 12626
intro 12627
mp 1218 12624 12628
intro 12629
intro 12630
gen 12631
gen 12632
gen 12633
gen 12634
mp 1226 12603 12635
intro 12636
spec 1110 1 2212
spec 1109 5 12638
= 2039 5819
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
+ 142 70
= 5818 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
= 6095 5907
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
= 5944 1911
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
= 6095 1911
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12668 12675
imp 12661 12676
= 6114 1157
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 1155 6121
imp 12684 12685
all 12686
spec 1143 1 2212
spec 1142 5 12688
spec 12687 17 12689
spec 12677 0 12690
imp 12668 5914
spec 1167 1 2212
spec 1166 17 12693
spec 12692 5 12694
= 70 394
imp 12696 89
all 12697
imp 12698 89
imp 6832 12668
imp 12699 12700
= 268 542
imp 12702 89
all 12703
imp 12704 89
imp 6992 1155
imp 12705 12706
all 12707
spec 1177 1 2212
spec 1176 127 12709
spec 12708 17 12710
spec 12701 5 12711
mp 1187 2212 2212
intro 12713
intro 12714
mp 1189 2212 12715
intro 12716
dne 12717
mp 527 2212 2212
intro 12719
intro 12720
mp 1186 12718 12721
intro 12722
dne 12723
mp 527 12712 12724
mp 1122 12725 2212
mp 2047 12695 12726
mp 12654 12691 12727
spec 1180 1 2212
spec 1179 17 12729
intro 4151
mp 1189 2212 12731
intro 12732
dne 12733
mp 446 12730 12734
mp 12646 12728 12735
mp 5826 12639 12736
mp 298 2212 12737
mp 527 2212 12724
imp 1358 446
imp 398 12740
all 12741
imp 12742 89
imp 12699 12743
imp 12744 89
imp 12745 89
imp 2298 12746
mp 12745 2212 2212
intro 12748
intro 12749
mp 12747 2212 12750
intro 12751
dne 12752
mp 12742 2212 2212
intro 12754
intro 12755
mp 12744 12753 12756
intro 12757
dne 12758
spec 12741 1 12759
+ 394 69
= 12761 5819
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
spec 1109 127 12638
= 12761 12647
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
+ 542 163
= 12777 5907
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
= 12777 1911
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
imp 12668 12791
imp 12784 12792
+ 549 1145
= 12794 1157
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
= 12794 1148
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 1155 12808
imp 12801 12809
all 12810
spec 1142 127 12688
spec 12811 17 12812
spec 12793 0 12813
= 2039 7128
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
spec 12692 127 12694
= 70 542
imp 12823 89
all 12824
imp 12825 89
imp 6952 12668
imp 12826 12827
= 268 549
imp 12829 89
all 12830
imp 12831 89
imp 6818 1155
imp 12832 12833
all 12834
spec 1176 142 12709
spec 12835 17 12836
spec 12828 127 12837
mp 398 12838 2212
imp 6856 6931
spec 7011 127 7012
spec 12840 17 12841
mp 1980 12842 2212
mp 11855 12839 12843
mp 12821 12822 12844
mp 12776 12814 12845
mp 446 12730 2212
mp 12646 12846 12847
mp 12768 12769 12848
mp 527 12760 12849
mp 398 12850 2212
intro 12851
intro 12852
gen 12853
mp 1192 12739 12854
intro 12855
mp 1195 12738 12856
intro 12857
intro 12858
intro 12859
gen 12860
gen 12861
gen 12862
gen 12863
mp 1204 12637 12864
intro 12865
= 1146 6103
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
+ 17 11977
= 12874 1101
imp 12875 89
all 12876
imp 12877 89
spec 12871 0 2212
= 7271 5819
spec 12876 1 2212
= 12874 1
= 163 1
+ 0 163
= 1 12884
= 12884 1
+ 0 2648
spec 3 2648 2212
= 12884 2
refl 5819
law 12890
subst 12889 70 2648 2761 12891
subst 12886 12887 2648 12888 12892
subst 12885 5819 2648 12893 12891
subst 12883 2648 5819 12894 2761
subst 11084 70 5 2212 11086
subst 1253 70 5819 12895 12896
= 12874 25
refl 7271
law 12899
subst 12898 6510 0 11983 12900
subst 12882 4660 5 4666 12901
subst 12882 5 5819 12897 12902
mp 12880 12881 12903
intro 12904
mp 12878 12879 12905
intro 12906
mp 12873 2212 12907
intro 12908
gen 12909
mp 845 2212 12910
intro 12911
dne 12912
intro 12913
gen 12914
gen 12915
mp 1181 12866 12916
intro 12917
= 6945 6337
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
+ 542 6393
+ 394 6395
= 12926 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
* 549 378
+ 394 12935
= 12936 6337
imp 12937 89
all 12938
imp 12939 89
spec 12932 69 2212
* 542 69
+ 142 12942
* 542 70
+ 127 12944
= 12943 12945
spec 12938 70 2212
= 12936 1
* 7818 5
+ 142 12949
* 7990 17
+ 394 12951
= 12952 1
+ 127 11295
* 7990 5
+ 142 12955
= 12956 1
* 1 7909
+ 12958 127
* 549 163
+ 142 12960
= 1 12961
= 12961 1
+ 127 12958
spec 7861 12958 7862
= 12961 143
= 12960 1
* 542 2648
* 549 2752
= 12969 1
* 1 7818
* 5 7990
= 12972 59
* 1 549
= 6336 12974
spec 66 542 2212
spec 12975 17 12976
refl 12971
law 12978
subst 12973 7818 7909 12977 12979
* 7878 17
* 5 549
* 12982 1
* 5 6336
= 12983 12984
spec 85 542 2521
spec 12985 17 12986
* 1972 17
* 6334 127
= 12989 2467
spec 12975 1 12976
refl 12988
law 12992
subst 12990 1972 7878 12991 12993
= 1 12989
* 6334 1
* 549 59
= 12996 12997
* 6393 1
* 720 59
= 12999 13000
all 13001
spec 86 542 2212
spec 13002 1 13003
spec 12998 17 13004
subst 12995 12988 12968 13005 12993
subst 12970 12988 12981 12994 13006
subst 12970 12981 12971 12987 13007
subst 12970 12971 12958 12980 13008
= 12960 6336
refl 12944
law 13011
subst 13010 70 2648 2761 13012
subst 12967 12968 12958 13009 13013
refl 12945
law 13015
subst 12966 12944 12958 13014 13016
subst 12963 12964 12959 12965 13017
subst 12962 12945 12959 13018 13016
= 12956 143
= 12955 1
* 7909 1
* 127 549
* 13023 5
= 13024 1
* 17 7878
* 127 12982
= 13027 1
* 2648 542
spec 2755 542 2756
* 70 542
* 163 549
= 13032 12974
refl 13031
law 13034
subst 13033 70 2648 2761 13035
= 1 13032
spec 2768 542 2771
subst 13037 13031 13026 13038 13035
subst 13028 13031 13029 13036 13039
subst 13028 13029 12958 13030 13040
* 17 1972
* 127 6334
= 13043 268
refl 13042
law 13045
subst 13044 1972 7878 12991 13046
* 13023 1
* 127 6336
= 13048 13049
spec 2769 542 2770
spec 13050 1 13051
subst 13025 13042 13026 13047 13052
subst 13025 13026 12958 13041 13053
= 12955 64
refl 11295
law 13056
subst 13055 7818 7909 12977 13057
subst 13021 13022 12958 13054 13058
refl 12954
law 13060
subst 13020 11295 12958 13059 13061
subst 12957 12964 12959 12965 13062
subst 12957 12959 12945 13019 13063
+ 142 64
= 5970 13065
= 1 7990
refl 7818
law 13068
subst 13067 7818 394 2212 13069
subst 13066 394 7818 13070 7891
subst 7888 12954 12945 13064 13071
subst 7916 1115 12945 13072 2212
+ 394 2648
= 12952 13074
refl 12950
law 13076
subst 13075 7818 394 2212 13077
subst 12953 1113 12945 13073 13078
* 5 7909
+ 13080 142
= 1 12952
+ 142 13080
spec 7919 13080 7920
= 12952 2682
= 12951 1
* 7909 5
* 13023 17
= 13088 1
* 17 7839
* 17 549
* 127 13091
= 13092 1
* 2461 542
spec 4462 542 4463
* 69 542
* 378 549
= 13097 12974
refl 13096
law 13099
subst 13098 69 2461 2470 13100
= 1 13097
spec 4471 542 4472
subst 13102 13096 13090 13103 13100
subst 13093 13096 13094 13101 13104
subst 13093 13094 13080 13095 13105
* 17 1970
* 549 17
* 127 13108
= 13109 268
spec 12975 5 12976
refl 13107
law 13112
subst 13110 1970 7839 13111 13113
spec 13050 5 13051
subst 13089 13107 13090 13114 13115
subst 13089 13090 13080 13106 13116
= 12951 2648
refl 12949
law 13119
subst 13118 7818 7909 12977 13120
subst 13086 13087 13080 13117 13121
subst 13085 12949 13080 13122 13077
subst 12953 13083 13081 13084 13123
subst 13082 12950 13081 13124 13077
= 12936 2682
= 12935 1
* 542 2461
* 549 1378
= 13129 1
* 5 7818
* 17 7990
= 13132 70
refl 13131
law 13134
subst 13133 7818 7909 12977 13135
* 7839 17
* 13091 1
* 17 6336
= 13138 13139
spec 2961 542 2962
spec 13140 17 13141
* 1970 17
* 13108 127
= 13144 2467
refl 13143
law 13146
subst 13145 1970 7839 13111 13147
= 1 13144
* 13108 1
* 549 70
= 13150 13151
spec 13002 5 13003
spec 13152 17 13153
subst 13149 13143 13128 13154 13147
subst 13130 13143 13137 13148 13155
subst 13130 13137 13131 13142 13156
subst 13130 13131 13080 13136 13157
= 12935 6336
refl 12942
law 13160
subst 13159 69 2461 2470 13161
subst 13127 13128 13080 13158 13162
refl 12943
law 13164
subst 13126 12942 13080 13163 13165
subst 12948 13083 13081 13084 13166
subst 12948 13081 12950 13125 13167
subst 12948 12950 12945 13079 13168
mp 12946 12947 13169
intro 13170
mp 12940 12941 13171
intro 13172
mp 12934 2212 13173
intro 13174
gen 13175
mp 1118 2212 13176
intro 13177
dne 13178
mp 12925 2212 13179
intro 13180
gen 13181
mp 1121 2212 13182
intro 13183
dne 13184
mp 5978 2212 13185
intro 13186
gen 13187
mp 1171 2212 13188
intro 13189
dne 13190
intro 13191
intro 13192
gen 13193
gen 13194
gen 13195
gen 13196
mp 1178 12918 13197
intro 13198
spec 11853 1 2212
= 1148 1146
spec 11843 5 2212
+ 142 6561
= 1 13203
refl 1146
law 13205
subst 13204 1146 1148 2212 13206
mp 13201 13202 13207
intro 13208
mp 11845 13200 13209
intro 13210
mp 11855 2212 13211
intro 13212
gen 13213
mp 1151 2212 13214
intro 13215
dne 13216
mp 11848 2212 13217
intro 13218
gen 13219
mp 1154 2212 13220
intro 13221
dne 13222
intro 13223
gen 13224
gen 13225
gen 13226
mp 1168 13199 13227
intro 13228
= 6955 12927
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
+ 720 6877
+ 542 6879
= 13237 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
* 720 148
+ 549 13246
= 13247 12927
imp 13248 89
all 13249
imp 13250 89
spec 13243 150 2212
* 549 150
+ 542 13253
* 549 25
+ 142 13255
= 13254 13256
spec 13249 25 2212
= 13247 1
+ 7991 6334
* 720 142
+ 549 13261
* 720 17
+ 13262 13263
= 13264 1
+ 394 13108
+ 13266 6334
+ 542 6622
+ 13268 13263
= 13269 1
+ 6945 13108
+ 542 13263
+ 13272 6622
= 13273 1
+ 6337 13108
+ 6394 6622
= 13276 1
+ 13091 142
+ 12974 13278
* 720 150
+ 394 13280
= 1 13281
= 13281 1
+ 12974 13091
+ 142 13284
* 5 720
* 127 720
+ 13286 13287
+ 394 13288
= 13289 1
+ 142 13091
+ 12974 13291
+ 394 13287
+ 13286 13293
+ 13286 1
= 13294 13295
spec 7919 13091 7920
refl 13292
law 13298
subst 13296 13291 13278 13297 13299
+ 394 13295
+ 13286 2682
= 13301 13302
+ 542 8
+ 5 3907
= 13304 13305
all 13306
spec 34 142 2212
spec 13307 12974 13308
spec 13303 13091 13309
subst 13290 13292 13279 13300 13310
= 13281 2682
= 13280 1
* 549 42
* 720 1891
= 13315 1
+ 6336 13108
+ 6393 6622
= 13318 1
+ 12974 13108
+ 13286 6622
= 13321 13295
* 1 720
= 6395 13323
spec 66 549 2212
spec 13324 17 13325
refl 13320
law 13327
subst 13322 13108 13091 13326 13328
+ 1 6622
= 13318 13330
spec 13324 1 13325
refl 13317
law 13333
subst 13331 6336 12974 13332 13334
subst 13319 13320 13284 13329 13335
* 720 8
+ 6393 6395
= 13337 13338
* 902 8
+ 6877 6879
= 13340 13341
all 13342
spec 74 549 2212
spec 13343 1 13344
spec 13339 17 13345
subst 13316 13317 13284 13336 13346
= 13280 6395
refl 13255
law 13349
subst 13348 25 42 7331 13350
subst 13313 13314 13284 13347 13351
refl 13256
law 13353
subst 13312 13255 13284 13352 13354
subst 13283 13285 13279 13311 13355
subst 13282 13256 13279 13356 13354
+ 12974 142
+ 13358 13091
+ 13286 394
+ 13360 13287
= 13361 1
+ 13360 1
= 13363 13302
* 17 902
+ 13365 5
+ 13366 1
+ 13365 8
= 13367 13368
all 13369
spec 23 12974 2212
spec 13370 142 13371
spec 13364 13091 13372
subst 13362 13292 13279 13300 13373
+ 13358 13108
+ 13360 6622
= 13376 13363
refl 13375
law 13378
subst 13377 13108 13091 13326 13379
= 13276 13330
= 6394 1
+ 142 12974
spec 7919 12974 7920
= 6394 2682
refl 6337
law 13386
subst 13385 6336 12974 13332 13387
subst 13382 13383 13358 13384 13388
refl 13275
law 13390
subst 13381 6337 13358 13389 13391
subst 13277 13375 13359 13380 13392
subst 13277 13359 13279 13374 13393
subst 13277 13279 13256 13357 13394
= 13273 13330
refl 13271
law 13397
subst 13396 6945 6337 2212 13398
subst 13274 13275 13256 13395 13399
+ 13091 394
+ 12982 13401
= 1 13273
+ 12982 394
+ 13404 13091
* 17 720
+ 13406 542
+ 13407 13287
= 13408 1
+ 394 13091
+ 12982 13410
+ 542 13287
+ 13406 13412
+ 13406 1
= 13413 13414
+ 1 542
= 3907 13416
spec 15 394 2212
spec 13417 13091 13418
refl 13411
law 13420
subst 13415 13410 13401 13419 13421
+ 13407 1
+ 13406 3907
= 13423 13424
* 127 902
+ 13426 5
+ 13427 1
+ 13426 8
= 13428 13429
all 13430
spec 23 12982 2212
spec 13431 394 13432
spec 13425 13091 13433
subst 13409 13411 13402 13422 13434
+ 13404 13108
+ 13407 6622
= 13437 13423
refl 13436
law 13439
subst 13438 13108 13091 13326 13440
= 13272 1
+ 394 12982
spec 13417 12982 13418
= 13272 3907
spec 13324 5 13325
refl 6945
law 13447
subst 13445 6334 12982 13446 13448
subst 13442 13443 13404 13444 13449
subst 13396 6945 13404 13450 13398
subst 13274 13436 13405 13441 13451
subst 13274 13405 13402 13435 13452
subst 13403 13271 13402 13453 13398
+ 13401 12982
+ 13287 542
+ 13456 13406
= 13457 1
+ 13091 13404
+ 13287 13414
+ 13287 1
+ 13406 13461
= 13460 13462
* 142 902
+ 13464 8
+ 13464 1
+ 5 13466
= 13465 13467
all 13468
spec 34 13091 2212
spec 13469 12982 13470
spec 13463 394 13471
+ 13091 13443
+ 542 13406
+ 13287 13474
= 13475 13461
refl 13473
law 13477
subst 13476 13443 13404 13444 13478
+ 13456 1
+ 13287 3907
= 13480 13481
+ 13464 5
+ 13483 1
= 13484 13465
all 13485
spec 23 13091 2212
spec 13486 394 13487
spec 13482 12982 13488
subst 13458 13473 13459 13479 13489
subst 13458 13459 13402 13472 13490
+ 13401 6334
+ 13456 13263
= 13493 13480
refl 13492
law 13495
subst 13494 6334 12982 13446 13496
+ 1 13263
= 13269 13498
= 13268 1
= 13268 3907
refl 13266
law 13502
subst 13501 13108 13091 13326 13503
subst 13500 13410 13401 13419 13504
refl 13267
law 13506
subst 13499 13266 13401 13505 13507
subst 13270 13492 13455 13497 13508
subst 13270 13455 13402 13491 13509
subst 13270 13402 13271 13454 13510
subst 13270 13271 13256 13400 13511
= 13264 13498
refl 13260
law 13514
subst 13513 7991 13266 2212 13515
subst 13265 13267 13256 13512 13516
+ 13023 542
+ 12982 13518
= 1 13264
+ 13518 12982
* 142 720
+ 13522 549
+ 13523 13406
= 13524 1
+ 12982 542
+ 13023 13526
+ 13522 13414
+ 13522 1
+ 13406 13529
= 13528 13530
* 394 902
+ 13532 8
+ 13532 1
+ 5 13534
= 13533 13535
all 13536
spec 34 13023 2212
spec 13537 12982 13538
spec 13531 542 13539
+ 542 12982
+ 13023 13541
+ 549 13406
+ 13522 13543
= 13544 13529
+ 549 1
+ 1 549
= 13546 13547
spec 15 542 2212
spec 13548 12982 13549
refl 13542
law 13551
subst 13545 13541 13526 13550 13552
+ 13523 1
+ 13522 13546
= 13554 13555
+ 13532 5
+ 13557 1
= 13558 13533
all 13559
spec 23 13023 2212
spec 13560 542 13561
spec 13556 12982 13562
subst 13525 13542 13527 13553 13563
subst 13525 13527 13519 13540 13564
+ 13518 6334
+ 13523 13263
= 13567 13554
refl 13566
law 13569
subst 13568 6334 12982 13446 13570
= 13262 1
+ 542 13023
spec 13548 13023 13549
= 13262 13546
spec 13324 127 13325
refl 7991
law 13577
subst 13575 7990 13023 13576 13578
subst 13572 13573 13518 13574 13579
subst 13513 7991 13518 13580 13515
subst 13265 13566 13521 13571 13581
subst 13265 13521 13519 13565 13582
subst 13520 13260 13519 13583 13515
+ 12982 13023
+ 542 13585
+ 13406 13522
+ 549 13587
= 13588 1
+ 12982 13573
+ 549 13522
+ 13406 13591
= 13592 13414
refl 13590
law 13594
subst 13593 13573 13518 13574 13595
+ 549 13414
+ 13406 13546
= 13597 13598
+ 720 8
+ 720 1
+ 5 13601
= 13600 13602
all 13603
spec 34 542 2212
spec 13604 12982 13605
spec 13599 13023 13606
subst 13589 13590 13519 13596 13607
= 13247 13546
= 13246 1
* 549 1891
* 720 1843
= 13612 1
+ 6334 7990
+ 13263 13261
= 13615 1
+ 12982 7990
+ 13406 13261
= 13618 13414
refl 13617
law 13620
subst 13619 7990 13023 13576 13621
+ 1 13261
= 13615 13623
refl 13614
law 13625
subst 13624 6334 12982 13446 13626
subst 13616 13617 13585 13622 13627
* 720 25
+ 13263 6395
= 13629 13630
spec 13343 5 13344
spec 13631 127 13632
subst 13613 13614 13585 13628 13633
= 13246 6395
spec 7861 5 7862
refl 13253
law 13637
subst 13635 150 1891 13636 13638
subst 13610 13611 13585 13634 13639
refl 13254
law 13641
subst 13609 13253 13585 13640 13642
subst 13259 13586 13519 13608 13643
subst 13259 13519 13260 13584 13644
subst 13259 13260 13256 13517 13645
mp 13257 13258 13646
intro 13647
mp 13251 13252 13648
intro 13649
mp 13245 2212 13650
intro 13651
gen 13652
mp 12921 2212 13653
intro 13654
dne 13655
mp 13236 2212 13656
intro 13657
gen 13658
mp 12924 2212 13659
intro 13660
dne 13661
mp 7174 2212 13662
intro 13663
gen 13664
mp 1118 2212 13665
intro 13666
dne 13667
mp 7167 2212 13668
intro 13669
gen 13670
mp 1121 2212 13671
intro 13672
dne 13673
intro 13674
intro 13675
gen 13676
gen 13677
gen 13678
gen 13679
mp 1144 13229 13680
intro 13681
+ 127 161
= 1147 13683
imp 13684 89
all 13685
imp 13686 89
= 1147 161
imp 13688 89
all 13689
imp 13690 89
= 1114 7517
imp 13692 89
all 13693
imp 13694 89
= 1114 142
imp 13696 89
all 13697
imp 13698 89
imp 13695 13699
imp 2628 13700
= 1972 18
imp 13702 89
all 13703
imp 13704 89
= 1972 17
imp 13706 89
all 13707
imp 13708 89
imp 13705 13709
imp 7597 13710
all 13711
spec 1098 127 2212
spec 13712 17 13713
spec 13701 163 13714
= 163 163
spec 13689 5 2212
refl 163
law 13718
mp 13716 13717 13719
intro 13720
mp 13691 13715 13721
= 268 1100
spec 13685 1 2212
= 1145 1
= 1 13683
refl 1100
law 13727
subst 13726 1100 1101 2212 13728
+ 0 1145
= 1 13730
= 13730 1
+ 0 2467
spec 3 2467 2212
= 13730 2
refl 1101
law 13736
subst 13735 268 2467 2530 13737
subst 13732 13733 2467 13734 13738
subst 13731 1101 2467 13739 13737
subst 13725 2467 1101 13740 2530
subst 13725 1101 1100 13729 13741
mp 13723 13724 13742
intro 13743
mp 13687 13722 13744
mp 1172 2212 13745
intro 13746
gen 13747
mp 1104 2212 13748
intro 13749
dne 13750
mp 272 2212 13751
intro 13752
gen 13753
mp 1107 2212 13754
intro 13755
dne 13756
intro 13757
gen 13758
gen 13759
mp 1111 13682 13760
intro 13761
= 268 7378
imp 13763 89
all 13764
imp 13765 89
= 1147 18
imp 13767 89
all 13768
imp 13769 89
imp 13770 2597
imp 2592 13771
= 1114 18
imp 13773 89
all 13774
imp 13775 89
imp 13776 2628
imp 2623 13777
all 13778
spec 1093 17 2212
spec 13779 1 13780
spec 13772 5 13781
mp 850 13782 2212
spec 4653 1 4654
subst 2597 8 13 13784 2212
mp 13766 13783 13785
intro 13786
intro 13787
gen 13788
gen 13789
gen 13790
mp 1099 13762 13791
intro 13792
= 1147 1864
imp 13794 89
all 13795
= 1114 127
imp 13797 89
all 13798
imp 13799 89
+ 7724 1
= 13801 142
imp 13802 89
all 13803
imp 13804 89
spec 102 142 2212
subst 7597 0 17 2366 13806
intro 13807
spec 999 17 2212
+ 0 142
= 7468 13810
imp 13811 89
all 13812
imp 13813 89
+ 0 5
= 7869 13815
imp 13816 89
all 13817
imp 13818 89
= 143 0
imp 13820 89
all 13821
imp 13822 89
imp 13819 13823
+ 505 1
= 13825 18
imp 13826 89
all 13827
imp 13828 89
imp 13829 2692
all 13830
spec 181 17 2212
spec 13831 0 13832
spec 13824 127 13833
= 13801 13810
imp 13835 89
all 13836
imp 13837 89
= 7468 7724
imp 13839 89
all 13840
imp 13841 89
+ 394 142
= 7482 13843
imp 13844 89
all 13845
imp 13846 89
+ 13843 1
= 13848 5
imp 13849 89
all 13850
imp 13851 89
imp 13852 7494
imp 13847 13853
+ 0 127
spec 7509 1864 7510
spec 13854 13855 13856
= 1845 1864
= 7467 1
imp 13859 7494
spec 125 1845 2212
spec 13860 1864 13861
= 1 7724
spec 7861 17 7862
refl 1864
law 13865
subst 13863 1864 1845 13864 13866
mp 13858 13862 13867
mp 13842 13857 13868
= 143 13810
imp 13870 89
all 13871
imp 13872 89
= 13848 394
imp 13874 89
all 13875
imp 13876 89
imp 2686 13852
imp 13877 13878
+ 542 394
+ 13880 1
= 13881 17
imp 13882 89
all 13883
imp 13884 89
= 13881 5
imp 13886 89
all 13887
imp 13888 89
imp 123 13889
imp 13885 13890
all 13891
spec 140 1864 2212
spec 13892 127 13893
spec 13879 13855 13894
mp 13805 13895 2212
= 127 13855
imp 6572 2686
spec 125 127 2212
spec 13898 13855 13899
= 1 13810
spec 3 127 2212
refl 13855
law 13903
subst 13901 13855 127 13902 13904
mp 13897 13900 13905
mp 13873 13896 13906
mp 13838 13869 13907
mp 13814 13834 13908
mp 10373 13809 13909
mp 1025 13808 13910
intro 13911
= 6567 142
imp 13913 89
all 13914
imp 13915 89
= 13801 1112
imp 13917 89
all 13918
imp 13919 89
= 13848 7818
imp 13921 89
all 13922
imp 13923 89
= 9051 5
imp 13925 89
all 13926
imp 13927 89
imp 13928 13852
imp 13924 13929
spec 13892 1147 13893
spec 13930 127 13931
= 1864 1147
= 7724 1
imp 13934 13852
spec 125 1864 2212
spec 13935 1147 13936
= 1 1112
subst 13938 1147 1864 2212 2804
mp 13933 13937 13939
mp 13920 13932 13940
= 8960 142
imp 13942 89
all 13943
imp 13944 89
= 6567 6561
imp 13946 89
all 13947
imp 13948 89
= 9051 6582
imp 13950 89
all 13951
imp 13952 89
+ 6582 1
= 13954 5
imp 13955 89
all 13956
imp 13957 89
imp 13958 13928
imp 13953 13959
+ 7990 1
= 13961 17
imp 13962 89
all 13963
imp 13964 89
= 13961 5
imp 13966 89
all 13967
imp 13968 89
imp 123 13969
imp 13965 13970
all 13971
spec 140 1147 2212
spec 13972 1145 13973
spec 13960 127 13974
= 3907 542
imp 13976 89
all 13977
imp 13978 89
= 9051 1970
imp 13980 89
all 13981
imp 13982 89
imp 123 13983
imp 13979 13984
= 13546 549
imp 13986 89
all 13987
imp 13988 89
+ 13108 1
= 13990 6334
imp 13991 89
all 13992
imp 13993 89
imp 123 13994
imp 13989 13995
all 13996
= 13601 127
imp 13998 89
all 13999
imp 14000 89
+ 13263 1
= 14002 163
imp 14003 89
all 14004
imp 14005 89
imp 123 14006
imp 14001 14007
all 14008
all 14009
spec 172 142 2212
spec 14010 142 14011
spec 13997 1 14012
spec 13985 5 14013
spec 107 142 2212
mp 7527 14014 14015
imp 302 294
spec 221 5 2212
spec 14017 1 14018
mp 215 14019 2212
mp 219 14016 14020
mp 13949 13975 14021
= 1145 127
= 6561 1
imp 14024 13958
spec 125 1145 2212
spec 14025 127 14026
mp 14023 14027 2212
mp 13945 14022 14028
mp 13916 13941 14029
mp 13805 13912 14030
mp 13800 2212 14031
intro 14032
= 1972 142
imp 14034 89
all 14035
imp 14036 89
spec 14035 1 2212
= 7349 7724
+ 1 1970
= 14040 7860
= 1970 142
imp 14041 14042
+ 1 13108
= 14044 13
= 13108 5
imp 14045 14046
all 14047
spec 46 1114 2212
spec 14048 127 14049
spec 14043 142 14050
= 1971 1
+ 6561 1114
+ 6582 1970
= 14054 1
* 394 25
* 542 150
= 14057 1
= 14057 1972
refl 14056
law 14060
subst 14059 25 5 2212 14061
subst 14058 1112 7724 2212 14062
= 1 14057
* 542 128
+ 6582 1972
= 14065 14066
* 549 8
+ 6334 6336
= 14068 14069
all 14070
spec 74 394 2212
spec 14071 17 14072
spec 14067 1 14073
subst 14064 14056 14053 14074 14061
subst 14055 14056 7724 14063 14075
= 1971 14040
= 1 6582
refl 6561
law 14079
subst 14078 6561 142 2212 14080
refl 7349
law 14082
subst 14077 142 6561 14081 14083
subst 14052 14053 7724 14076 14084
mp 14039 14051 14085
mp 13797 14038 14086
intro 14087
mp 14037 2212 14088
intro 14089
gen 14090
mp 122 2212 14091
intro 14092
dne 14093
mp 13800 2212 14094
intro 14095
mp 215 14033 14096
intro 14097
dne 14098
mp 13800 2212 14099
intro 14100
gen 14101
mp 13796 2212 14102
intro 14103
dne 14104
mp 2592 2212 14105
intro 14106
gen 14107
mp 271 2212 14108
intro 14109
dne 14110
intro 14111
intro 14112
gen 14113
gen 14114
gen 14115
mp 1094 13793 14116
intro 14117
mp 1069 2212 2212
intro 14119
intro 14120
mp 1071 2212 14121
intro 14122
dne 14123
mp 1068 14124 2830
intro 14125
dne 14126
mp 298 2212 14127
mp 1071 2212 12731
intro 14129
dne 14130
mp 446 2212 14131
imp 527 446
imp 398 14133
all 14134
imp 14135 89
imp 2029 14136
imp 14137 89
imp 14138 89
imp 2298 14139
mp 14138 2212 2212
intro 14141
intro 14142
mp 14140 2212 14143
intro 14144
dne 14145
mp 14135 2212 2212
intro 14147
intro 14148
mp 14137 14146 14149
intro 14150
dne 14151
spec 14134 1 14152
mp 527 14153 2212
mp 446 14154 2212
intro 14155
intro 14156
gen 14157
mp 1075 14132 14158
intro 14159
mp 1078 14128 14160
intro 14161
intro 14162
gen 14163
gen 14164
gen 14165
mp 1085 14118 14166
intro 14167
imp 1039 89
all 14169
imp 14170 89
imp 12011 89
all 14172
imp 14173 89
spec 14172 1 2212
imp 1214 12011
imp 1251 12037
all 14177
imp 12130 12064
all 14179
all 14180
spec 1043 127 2212
spec 14181 17 14182
spec 14178 5 14183
spec 14176 1 14184
mp 1015 14185 2212
mp 1039 14175 14186
intro 14187
mp 14174 2212 14188
intro 14189
gen 14190
mp 1017 2212 14191
intro 14192
dne 14193
mp 14171 2212 14194
intro 14195
gen 14196
mp 1020 12530 14197
intro 14198
dne 14199
mp 1061 2212 14200
intro 14201
= 5 5
imp 206 14203
+ 59 17
= 14205 17
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 201 14210
imp 14211 89
imp 259 14212
imp 14213 89
imp 14204 14214
imp 14215 89
spec 1059 5 2212
intro 3627
mp 14204 2212 14218
mp 14213 14219 12590
intro 14220
mp 14216 14217 14221
intro 14222
mp 1061 2212 14223
intro 14224
mp 207 14202 14225
intro 14226
dne 14227
gen 14228
gen 14229
mp 1063 14168 14230
intro 14231
mp 1027 2212 12623
mp 453 2212 12617
spec 1030 5 2212
mp 1014 2212 12145
intro 14236
dne 14237
mp 1012 14235 14238
intro 14239
mp 1032 14234 14240
intro 14241
intro 14242
mp 1036 14233 14243
intro 14244
intro 14245
gen 14246
gen 14247
gen 14248
gen 14249
mp 1044 14232 14250
intro 14251
imp 11941 89
all 14253
imp 14254 89
imp 11953 89
all 14256
imp 14257 89
subst 980 5 208 2212 3627
+ 12338 5
= 14260 142
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
imp 2236 14265
imp 14266 89
imp 14267 89
all 14268
spec 330 1 2212
spec 329 17 14270
+ 9538 1
= 14272 394
imp 14273 89
imp 10674 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
= 7 593
imp 14283 89
all 14284
imp 14285 89
+ 598 1
= 14287 542
imp 14288 89
imp 14286 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
spec 14295 1 2212
imp 616 14262
imp 14299 89
spec 14277 5 2212
mp 616 2212 2212
mp 14261 14302 2212
intro 14303
mp 14300 14301 14304
intro 14305
mp 14279 14298 14306
intro 14307
mp 14297 2212 14308
intro 14309
gen 14310
mp 14263 2212 14311
intro 14312
dne 14313
intro 14314
mp 14264 2212 2212
intro 14316
intro 14317
mp 14266 2212 14318
intro 14319
dne 14320
mp 14264 14315 14321
intro 14322
mp 2236 2212 2212
intro 14324
intro 14325
mp 14266 2212 14326
intro 14327
dne 14328
mp 2236 14323 14329
intro 14330
mp 14267 14331 2212
mp 14282 2212 14332
intro 14333
gen 14334
mp 14269 14271 14335
intro 14336
dne 14337
subst 14258 208 5 14259 14338
mp 14255 2212 14339
intro 14340
gen 14341
mp 211 4545 14342
intro 14343
dne 14344
intro 14345
gen 14346
gen 14347
mp 1024 14252 14348
intro 14349
mp 102 2212 11400
mp 92 2212 8168
intro 2212
intro 14353
gen 14354
mp 1003 14352 14355
intro 14356
mp 1006 14351 14357
intro 14358
gen 14359
mp 1010 14350 14360
intro 14361
spec 228 0 4906
mp 998 14363 2212
mp 112 14364 2285
intro 14365
gen 14366
mp 1000 14362 14367
intro 14368
mp 979 9840 2350
mp 9839 14370 9842
intro 14371
mp 1658 9857 14372
intro 14373
mp 987 2212 14374
mp 988 14375 11130
intro 14376
intro 14377
intro 14378
gen 14379
gen 14380
mp 995 14369 14381
intro 14382
spec 961 1 2212
mp 960 14384 2212
mp 757 3087 14385
intro 14386
intro 14387
gen 14388
mp 975 14383 14389
intro 14390
spec 955 1 2212
spec 954 51 14392
mp 960 14393 2212
mp 97 14394 11108
intro 14395
gen 14396
mp 962 14391 14397
intro 14398
imp 207 136
imp 850 14400
spec 945 5 2212
spec 14401 1 14402
mp 846 14403 2212
mp 207 14404 2212
mp 123 7294 14405
mp 1713 4700 2212
mp 219 14406 14407
mp 119 2212 14408
intro 14409
subst 119 0 5 4424 2212
intro 14411
= 48 17
imp 14413 89
all 14414
imp 14415 89
spec 951 5 2212
subst 446 1 0 2212 2212
mp 14416 14417 14418
mp 1045 14412 14419
subst 770 1 5 14420 2854
mp 119 2212 14421
intro 14422
mp 207 14410 14423
intro 14424
dne 14425
mp 119 2212 14426
intro 14427
subst 1253 0 1 7637 2212
intro 14429
mp 206 14430 9300
mp 119 2212 14431
intro 14432
mp 1713 14428 14433
intro 14434
dne 14435
intro 14436
intro 14437
gen 14438
gen 14439
mp 956 14399 14440
intro 14441
= 1 1921
refl 48
law 14444
subst 14443 48 5 2212 14445
subst 1253 48 0 7213 14446
mp 1045 2212 14447
intro 14448
gen 14449
mp 949 2212 14450
intro 14451
dne 14452
intro 14453
gen 14454
mp 952 14442 14455
intro 14456
= 11934 17
imp 14458 89
all 14459
imp 14460 89
= 128 163
imp 14462 89
all 14463
imp 14464 89
= 143 161
imp 14466 89
all 14467
imp 14468 89
= 162 5
imp 14470 89
all 14471
imp 14472 89
imp 14473 665
imp 14469 14474
spec 2695 70 2696
spec 14475 5 14476
= 143 1145
imp 14478 89
all 14479
imp 14480 89
imp 259 14481
spec 289 17 2212
spec 14482 1 14483
mp 259 14484 8052
mp 14465 14477 14485
imp 12883 14473
spec 125 70 2212
spec 14487 5 14488
mp 843 14489 2212
mp 14461 14486 14490
intro 14491
= 163 268
subst 14493 1 0 2212 11086
subst 12883 6510 0 11983 14494
subst 1253 70 0 14495 12896
mp 1045 2212 14496
intro 14497
mp 207 14492 14498
mp 132 2212 14499
intro 14500
gen 14501
mp 845 2212 14502
intro 14503
dne 14504
intro 14505
intro 14506
gen 14507
gen 14508
mp 946 14457 14509
intro 14510
* 593 542
s 14512
= 7 14513
imp 14514 89
all 14515
imp 14516 89
* 1 14513
+ 14518 5
= 549 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 14517 14524
imp 14525 89
imp 3632 846
imp 14526 14527
imp 7527 14528
imp 7458 850
imp 729 14530
imp 11646 14531
all 14532
* 3127 549
s 14534
= 7 14535
imp 14536 89
all 14537
imp 14538 89
* 1 14535
+ 14540 5
= 720 14541
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14539 14546
imp 14547 89
= 143 183
imp 14549 89
all 14550
imp 14551 89
imp 14552 850
imp 14548 14553
imp 713 14554
all 14555
imp 14533 14556
all 14557
imp 10373 846
imp 3271 14559
imp 7053 14560
all 14561
ind 14533
* 51 720
s 14564
= 184 14565
imp 14566 89
all 14567
imp 14568 89
* 1 14565
+ 14570 17
= 902 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14569 14576
imp 14577 89
= 7 14565
imp 14579 89
all 14580
imp 14581 89
+ 14570 5
= 902 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14582 14588
imp 14589 89
imp 14590 119
imp 14578 14591
all 14592
= 7 3579
imp 14594 89
all 14595
imp 14596 89
+ 3584 5
= 3320 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14597 14603
imp 14604 89
imp 14605 119
imp 3592 14606
all 14607
all 14608
= 4026 492
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 490 14614
imp 14615 89
= 4026 647
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 646 14621
imp 14622 89
imp 14623 119
imp 14616 14624
all 14625
all 14626
all 14627
spec 660 542 2212
spec 14628 394 14629
spec 14609 0 14630
spec 14593 1 14631
spec 3302 5 14632
mp 3271 14633 2212
mp 10348 14634 2212
subst 770 1 5 14635 2854
subst 850 5 1 14636 11128
intro 14637
* 6 549
s 14639
= 695 14640
imp 14641 89
all 14642
imp 14643 89
* 1 14640
+ 14645 127
= 720 14646
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 14644 14651
imp 14652 89
subst 14653 17 0 2212 2212
mp 10348 14638 14654
intro 14655
spec 8222 0 8223
mp 10373 14657 2212
mp 3165 14658 6073
mp 1025 14656 14659
intro 14660
intro 14661
intro 14662
gen 14663
mp 14562 14563 14664
= 127 6
imp 14666 89
imp 3315 89
all 14668
* 183 902
s 14670
= 7 14671
imp 14672 89
all 14673
imp 14674 89
* 1 14671
+ 14676 5
= 3320 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 14675 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
= 4026 348
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 337 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
all 14697
spec 365 549 2212
spec 14698 542 14699
spec 14687 5 14700
imp 846 7597
imp 13709 14702
all 14703
spec 854 127 2212
spec 14704 1 14705
spec 11234 5 14706
= 143 720
imp 14708 89
all 14709
imp 14710 89
* 591 902
s 14712
= 7 14713
imp 14714 89
all 14715
imp 14716 89
* 1 14713
+ 14718 5
= 3320 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14717 14724
imp 14725 89
= 3907 142
imp 14727 89
all 14728
imp 14729 89
imp 14730 2628
imp 14726 14731
imp 14711 14732
spec 14733 1 2212
spec 3675 542 3676
mp 3665 14735 3678
mp 895 14736 2212
mp 2657 14734 14737
mp 3315 14738 2212
= 3510 313
imp 14740 89
all 14741
imp 14742 89
= 3969 6
imp 14744 89
all 14745
imp 14746 89
imp 14747 3915
spec 282 142 2212
spec 14748 17 14749
= 142 183
imp 14751 89
= 2682 313
imp 14753 89
all 14754
imp 14755 89
imp 6594 4616
imp 3915 14757
spec 225 142 2212
spec 14758 183 14759
mp 14756 14760 2212
mp 14752 14761 2212
mp 14743 14750 14762
mp 8959 14739 14763
mp 2597 14707 14764
imp 3506 846
imp 3569 846
all 14767
spec 858 17 2212
spec 14768 1 14769
spec 14766 5 14770
= 184 913
imp 14772 89
all 14773
imp 14774 89
+ 918 17
= 902 14776
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 14775 14781
imp 14782 89
= 592 720
imp 14784 89
all 14785
imp 14786 89
= 184 14713
imp 14788 89
all 14789
imp 14790 89
+ 14718 17
= 3320 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 14791 14797
imp 14798 89
* 3484 902
s 14800
= 7 14801
imp 14802 89
all 14803
imp 14804 89
* 1 14801
+ 14806 5
= 3320 14807
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
imp 14805 14812
imp 14813 89
imp 14814 3506
imp 14799 14815
imp 14787 14816
= 3510 902
imp 14818 89
all 14819
imp 14820 89
* 593 3320
s 14822
= 184 14823
imp 14824 89
all 14825
imp 14826 89
* 1 14823
+ 14828 17
= 4026 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14827 14834
imp 14835 89
* 3530 3320
s 14837
= 7 14838
imp 14839 89
all 14840
imp 14841 89
* 1 14838
+ 14843 5
= 4026 14844
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
imp 14842 14849
imp 14850 89
imp 14851 3569
imp 14836 14852
imp 14821 14853
all 14854
= 695 3320
imp 14856 89
all 14857
imp 14858 89
* 313 4026
s 14860
= 184 14861
imp 14862 89
all 14863
imp 14864 89
v n12
* 1 14861
+ 14867 17
= 14866 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14865 14873
imp 14874 89
* 814 4026
s 14876
= 7 14877
imp 14878 89
all 14879
imp 14880 89
* 1 14877
+ 14882 5
= 14866 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14881 14888
imp 14889 89
imp 14890 774
imp 14875 14891
imp 14859 14892
all 14893
all 14894
spec 14895 17 2212
spec 14855 1 14896
spec 14817 5 14897
mp 895 14898 2212
mp 3315 14899 2212
mp 14783 14900 2212
mp 10446 14771 14901
mp 298 14765 14902
mp 2592 2212 14903
intro 14904
gen 14905
mp 14669 14701 14906
intro 14907
dne 14908
mp 850 2212 14909
intro 14910
= 695 14535
imp 14912 89
all 14913
imp 14914 89
+ 14540 127
= 720 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14915 14921
imp 14922 89
imp 926 119
imp 14783 14924
= 184 14801
imp 14926 89
all 14927
imp 14928 89
+ 14806 17
= 3320 14930
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 14929 14935
imp 14936 89
imp 14814 119
imp 14937 14938
all 14939
= 7 4021
imp 14941 89
all 14942
imp 14943 89
+ 4027 5
= 4026 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 14944 14950
imp 14951 89
imp 14952 119
imp 4035 14953
all 14954
all 14955
= 14866 492
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 490 14961
imp 14962 89
= 14866 647
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
imp 646 14968
imp 14969 89
imp 14970 119
imp 14963 14971
all 14972
all 14973
all 14974
spec 660 549 2212
spec 14975 542 14976
spec 14956 6 14977
spec 14940 1 14978
spec 14925 17 14979
mp 14548 14980 2212
mp 14923 14981 2212
subst 770 1 17 14982 2854
spec 92 17 2212
subst 2597 17 1 14983 14984
intro 14985
* 6 720
s 14987
= 592 14988
imp 14989 89
all 14990
imp 14991 89
* 1 14988
+ 14993 142
= 902 14994
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
imp 14992 14999
imp 15000 89
subst 15001 127 6 2212 2212
mp 14923 14986 15002
mp 850 2212 15003
intro 15004
mp 14667 14911 15005
intro 15006
dne 15007
intro 15008
intro 15009
intro 15010
gen 15011
intro 15012
gen 15013
mp 14558 14665 15014
spec 14533 127 15015
spec 14529 17 15016
spec 107 127 2212
mp 7516 15017 15018
mp 887 15019 2212
mp 891 15020 2212
intro 15021
intro 15022
intro 15023
intro 15024
gen 15025
gen 15026
gen 15027
gen 15028
gen 15029
gen 15030
mp 942 14511 15031
intro 15032
mp 769 8216 2212
subst 770 1 5 15034 2854
subst 850 5 1 15035 11128
mp 846 2212 15036
intro 15037
mp 768 2212 2212
intro 15039
intro 15040
mp 773 2212 15041
intro 15042
dne 15043
mp 765 15044 2212
subst 770 1 766 15045 2854
= 766 766
= 70 1481
imp 15048 89
spec 15049 183 2212
refl 766
law 15051
mp 15047 15050 15052
intro 15053
subst 850 766 1 15046 15054
mp 846 2212 15055
intro 15056
mp 769 15038 15057
intro 15058
dne 15059
intro 15060
gen 15061
gen 15062
gen 15063
mp 859 15033 15064
intro 15065
= 2536 17
spec 13798 59 2212
* 394 69
= 15069 1
* 6561 5
= 15071 1
= 15071 64
refl 2535
law 15074
subst 15073 1145 127 2212 15075
subst 15072 268 17 2212 15076
= 1 15071
* 394 70
= 11289 15079
* 1970 1
* 542 59
= 15081 15082
all 15083
spec 86 142 2212
spec 15084 5 15085
spec 15080 1 15086
subst 15078 2535 2536 15087 15075
subst 15070 2535 17 15077 15088
mp 15067 15068 15089
intro 15090
mp 13800 2212 15091
intro 15092
gen 15093
mp 271 2212 15094
intro 15095
dne 15096
mp 2592 2212 15097
intro 15098
gen 15099
mp 271 2212 15100
intro 15101
dne 15102
intro 15103
intro 15104
gen 15105
gen 15106
gen 15107
mp 855 15066 15108
intro 15109
imp 654 259
imp 3110 15111
imp 872 259
imp 891 15113
all 15114
imp 3142 259
imp 1296 15116
all 15117
imp 15115 15118
all 15119
imp 3177 259
imp 3165 15121
all 15122
ind 15115
imp 10321 119
imp 3244 15125
all 10350
imp 10402 119
imp 1538 15128
all 15129
all 15130
= 902 492
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 490 15136
imp 15137 89
= 902 647
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 646 15143
imp 15144 89
imp 15145 119
imp 15138 15146
all 15147
all 15148
all 15149
spec 660 142 2212
spec 15150 127 15151
spec 15131 0 15152
spec 15127 1 15153
spec 15126 51 15154
mp 3177 15155 2212
mp 1519 15156 2212
subst 770 1 51 15157 2854
subst 259 51 1 15158 5772
intro 15159
intro 15160
gen 15161
mp 15123 15124 15162
imp 3506 259
imp 255 15164
imp 3569 259
imp 255 15166
all 15167
spec 778 17 2212
spec 15168 1 15169
spec 15165 5 15170
imp 3648 259
imp 3636 15172
spec 15173 1 2212
mp 3632 15174 3680
mp 3417 15175 2212
mp 259 15171 15176
mp 10446 15177 3618
mp 255 2212 15178
intro 15179
gen 15180
mp 3419 3436 15181
intro 15182
dne 15183
intro 15184
intro 15185
gen 15186
intro 15187
gen 15188
mp 15120 15163 15189
spec 15115 5 15190
spec 15112 1 15191
mp 3106 15192 4081
mp 355 15193 2212
intro 15194
intro 15195
intro 15196
gen 15197
gen 15198
gen 15199
gen 15200
mp 842 15110 15201
intro 15202
subst 259 5 1 15035 2212
mp 259 2212 15204
intro 15205
= 246 163
imp 15207 89
all 15208
imp 15209 89
imp 259 15210
imp 523 15211
spec 266 5 2212
spec 15212 183 15213
mp 255 15214 2212
spec 250 17 2212
mp 6061 15215 15216
subst 259 766 1 15046 15217
mp 259 2212 15218
intro 15219
mp 769 15206 15220
intro 15221
dne 15222
intro 15223
intro 15224
gen 15225
gen 15226
gen 15227
mp 779 15203 15228
intro 15229
imp 259 3112
all 15231
= 7529 5
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15232 15237
imp 15238 89
imp 15239 89
imp 259 15240
imp 15241 89
imp 15242 89
all 15243
+ 542 127
+ 15245 1
= 15246 5
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 301 15251
imp 15252 89
imp 15253 89
imp 259 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
spec 311 128 2212
spec 15259 5 15260
* 593 5
s 15262
= 592 15263
imp 15264 89
all 15265
imp 15266 89
* 1 15263
+ 15268 142
= 17 15269
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 15267 15274
imp 15275 89
imp 10419 355
imp 6363 15277
all 15278
all 15279
imp 15280 89
imp 15276 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 729 680
imp 713 15290
all 15291
all 15292
imp 15293 89
all 15294
imp 259 3650
all 15296
imp 10419 680
imp 6363 15298
all 15299
all 15300
imp 15301 89
all 15302
imp 15303 89
imp 3915 15304
imp 15297 15305
imp 259 15306
= 13546 5
imp 15308 89
all 15309
imp 15310 89
imp 14684 680
imp 541 15312
all 15313
all 15314
imp 15315 89
all 15316
imp 15317 89
imp 15311 15318
imp 301 15319
imp 259 15320
all 15321
= 13601 5
imp 15323 89
all 15324
imp 15325 89
= 4026 551
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 548 15331
imp 15332 89
imp 15333 680
imp 541 15334
all 15335
all 15336
imp 15337 89
all 15338
imp 15339 89
imp 15326 15340
imp 301 15341
imp 259 15342
all 15343
all 15344
spec 693 142 2212
spec 15345 127 15346
spec 15322 17 15347
spec 15307 1 15348
mp 259 15349 2212
mp 15232 15350 2212
= 2682 7528
imp 15352 89
all 15353
imp 15354 89
= 3907 15245
imp 15356 89
all 15357
imp 15358 89
imp 15250 3915
imp 15359 15360
= 13546 17
imp 15362 89
all 15363
imp 15364 89
imp 123 15311
imp 15365 15366
all 15367
spec 140 142 2212
spec 15368 7517 15369
spec 15361 1 15370
= 7517 7517
spec 15353 5 2212
refl 7517
law 15374
mp 15372 15373 15375
intro 15376
mp 15355 15371 15377
mp 15236 15378 2212
mp 2686 15351 15379
* 3550 5
s 15381
= 3510 15382
imp 15383 89
all 15384
imp 15385 89
* 1 15382
+ 15387 394
= 17 15388
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 15386 15393
imp 15394 89
= 184 720
imp 15396 89
all 15397
imp 15398 89
imp 14684 355
imp 15399 15400
all 15401
all 15402
imp 15403 89
imp 15395 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
s 9508
= 592 15413
imp 15414 89
all 15415
imp 15416 89
* 1 15413
+ 15418 142
= 5 15419
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 15417 15424
imp 15425 89
= 142 865
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 863 15431
imp 15432 89
= 127 865
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 863 15438
imp 15439 89
imp 15433 15440
imp 6363 15441
all 15442
all 15443
imp 15444 89
imp 15426 15445
imp 15446 89
imp 15447 89
all 15448
imp 259 3750
all 15450
imp 259 3775
all 15452
* 3550 142
s 15454
= 184 15455
imp 15456 89
all 15457
imp 15458 89
* 1 15455
+ 15460 17
= 5 15461
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15459 15466
imp 15467 89
= 394 551
imp 15469 89
all 15470
imp 15471 89
imp 15472 89
imp 548 15473
imp 15474 89
imp 15475 565
imp 15399 15476
all 15477
all 15478
imp 15479 89
imp 15468 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 294 15485
imp 15453 15486
imp 523 15487
imp 294 398
imp 259 15489
all 15490
= 184 414
imp 15492 89
all 15493
imp 15494 89
* 1 414
+ 15496 17
= 5 15497
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
imp 15495 15502
imp 15503 89
= 542 722
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 719 15509
imp 15510 89
= 127 722
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
imp 719 15516
imp 15517 89
imp 15511 15518
imp 541 15519
all 15520
all 15521
imp 15522 89
imp 15504 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 393 15528
imp 15491 15529
imp 389 15530
all 15531
spec 581 1 2212
spec 580 5 15533
spec 15532 127 15534
spec 15488 17 15535
mp 255 15536 2212
mp 15451 15537 2212
= 15246 17
imp 15539 89
all 15540
imp 15541 89
= 128 15245
imp 15543 89
all 15544
imp 15545 89
+ 549 142
= 143 15547
imp 15548 89
all 15549
imp 15550 89
+ 15547 1
= 15552 5
imp 15553 89
all 15554
imp 15555 89
imp 15556 665
imp 15551 15557
spec 2695 7528 2696
spec 15558 5 15559
= 7424 7528
spec 15544 394 2212
spec 7329 394 7330
mp 15561 15562 15563
intro 15564
mp 15546 15560 15565
mp 15542 15566 2212
mp 132 15538 15567
* 3783 5
s 15569
= 3969 15570
imp 15571 89
all 15572
imp 15573 89
* 1 15570
+ 15575 542
= 17 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15574 15581
imp 15582 89
= 184 902
imp 15584 89
all 15585
imp 15586 89
* 183 3320
s 15588
= 7 15589
imp 15590 89
all 15591
imp 15592 89
* 1 15589
+ 15594 5
= 4026 15595
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 15593 15600
imp 15601 89
imp 15602 355
imp 15587 15603
all 15604
all 15605
imp 15606 89
imp 15583 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
spec 15613 1 2212
imp 10419 15440
imp 6363 15617
all 15618
all 15619
imp 15620 89
imp 15426 15621
imp 15622 89
spec 15407 17 2212
mp 15426 2212 2212
= 394 3410
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
imp 3409 15630
imp 15631 89
= 142 3410
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 3409 15637
imp 15638 89
imp 15632 15639
imp 3577 15640
= 394 722
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 719 15646
imp 15647 89
imp 15511 15648
imp 15587 15649
all 15650
spec 15651 5 2212
spec 15641 1 15652
mp 6363 15653 2212
imp 14605 15632
imp 3577 15655
imp 15602 15511
imp 15587 15657
all 15658
spec 15659 5 2212
spec 15656 1 15660
mp 6363 15661 2212
mp 10419 15662 2212
mp 15433 15654 15663
intro 15664
intro 15665
gen 15666
gen 15667
mp 15620 15625 15668
intro 15669
mp 15623 15624 15670
intro 15671
mp 15409 15616 15672
intro 15673
intro 15674
mp 15444 2212 2212
intro 15676
intro 15677
mp 15446 2212 15678
intro 15679
dne 15680
mp 15444 15675 15681
intro 15682
intro 15625
intro 15684
mp 15446 2212 15685
intro 15686
dne 15687
mp 15426 15683 15688
intro 15689
mp 15447 15690 2212
mp 15615 2212 15691
intro 15692
gen 15693
mp 15449 15568 15694
intro 15695
dne 15696
mp 15412 2212 15697
intro 15698
gen 15699
mp 15295 15380 15700
intro 15701
dne 15702
intro 15703
mp 15236 2212 2212
intro 15705
intro 15706
mp 15238 2212 15707
intro 15708
dne 15709
mp 15236 15704 15710
intro 15711
mp 15232 2212 2212
intro 15713
intro 15714
mp 15238 2212 15715
intro 15716
dne 15717
mp 15232 15712 15718
intro 15719
mp 15239 2212 2212
intro 15721
intro 15722
mp 15241 2212 15723
intro 15724
dne 15725
mp 15239 15720 15726
intro 15727
mp 259 2212 2212
intro 15729
intro 15730
mp 15241 2212 15731
intro 15732
dne 15733
mp 259 15728 15734
intro 15735
mp 15242 15736 2212
mp 15289 2212 15737
intro 15738
gen 15739
mp 15244 15261 15740
intro 15741
dne 15742
gen 15743
gen 15744
gen 15745
gen 15746
mp 746 15230 15747
intro 15748
imp 729 15440
imp 1296 15750
all 15751
all 15752
imp 15753 89
all 15754
imp 15755 89
imp 294 15756
all 15757
spec 15757 5 2212
mp 3106 15759 4081
intro 15760
= 184 591
imp 15762 89
all 15763
imp 15764 89
imp 15765 15750
all 15766
all 15767
imp 15768 89
all 15769
imp 15770 89
imp 453 15771
imp 15757 15772
all 15773
= 2 17
imp 15775 89
all 15776
imp 15777 89
imp 2267 681
all 15779
all 15780
imp 15781 89
all 15782
imp 15783 89
imp 15778 15784
ind 15757
= 0 348
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 337 15791
imp 15792 89
imp 872 15793
imp 2267 15794
all 15795
all 15796
spec 15782 0 2212
= 695 0
imp 15799 89
all 15800
imp 15801 89
imp 112 2277
imp 15802 15803
spec 7322 0 7323
spec 15804 5 15805
mp 2267 15806 2212
spec 112 5 2212
mp 15778 15807 15808
mp 7401 7402 15809
intro 15810
dne 15811
intro 15812
intro 15813
gen 15814
gen 15815
mp 15797 15798 15816
intro 15817
intro 15818
mp 15785 15786 15819
mp 294 2212 2212
= 184 593
imp 15822 89
all 15823
imp 15824 89
imp 10419 565
imp 15825 15826
all 15827
all 15828
imp 15829 89
all 15830
imp 15831 89
= 184 3550
imp 15833 89
all 15834
imp 15835 89
imp 14684 15518
imp 15836 15837
all 15838
all 15839
imp 15840 89
all 15841
imp 15842 89
= 184 874
imp 15844 89
all 15845
imp 15846 89
+ 879 17
= 5 15848
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 15847 15853
imp 15854 89
imp 15648 15518
imp 713 15856
all 15857
all 15858
imp 15859 89
imp 15855 15860
imp 15861 89
imp 15862 89
all 15863
imp 2241 1358
imp 259 15865
all 15866
= 184 14513
imp 15868 89
all 15869
imp 15870 89
+ 14518 17
= 5 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15871 15877
imp 15878 89
= 542 10412
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 10410 15884
imp 15885 89
= 127 10412
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 10410 15891
imp 15892 89
imp 15886 15893
imp 6363 15894
all 15895
all 15896
imp 15897 89
imp 15879 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
imp 2241 15903
imp 15867 15904
imp 1944 15905
imp 294 2665
imp 259 15907
all 15908
= 5 1531
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 1529 15914
imp 15915 89
= 549 14677
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
imp 14675 15921
imp 15922 89
= 127 14677
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 14675 15928
imp 15929 89
imp 15923 15930
imp 541 15931
all 15932
all 15933
imp 15934 89
imp 15916 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 2302 15940
imp 15909 15941
imp 6304 15942
all 15943
= 720 551
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 548 15949
imp 15950 89
imp 15951 565
imp 541 15952
all 15953
all 15954
imp 15955 89
imp 537 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 294 15961
imp 530 15962
imp 523 15963
all 15964
all 15965
spec 581 5 2212
spec 15966 127 15967
spec 15944 17 15968
spec 15906 1 15969
mp 389 15970 2212
imp 2306 1358
imp 259 15972
spec 15973 1 2212
mp 259 15974 2212
spec 10644 394 10645
mp 393 15976 2212
mp 3636 15977 2212
mp 2302 15975 15978
intro 15979
intro 15980
gen 15981
mp 401 15971 15982
= 13546 142
imp 15984 89
all 15985
imp 15986 89
= 25 720
imp 15988 89
all 15989
imp 15990 89
imp 15326 123
imp 15991 15992
spec 139 542 2403
spec 15993 127 15994
imp 3648 2661
= 8 902
imp 15997 89
all 15998
imp 15999 89
imp 10419 16000
all 16001
= 8 3320
imp 16003 89
all 16004
imp 16005 89
imp 10429 16006
all 16007
all 16008
spec 586 542 2212
spec 16009 394 16010
spec 16002 17 16011
spec 15996 1 16012
mp 3417 16013 2212
mp 2306 15995 16014
mp 15987 16015 2212
mp 393 15983 16016
= 184 3783
imp 16018 89
all 16019
imp 16020 89
imp 15602 15893
imp 16021 16022
all 16023
all 16024
imp 16025 89
all 16026
imp 16027 89
spec 16026 1 2212
imp 6256 89
= 542 3308
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 3307 16035
imp 16036 89
= 142 3308
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
imp 3307 16042
imp 16043 89
imp 16037 16044
imp 895 16045
= 394 14677
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 14675 16051
imp 16052 89
imp 15923 16053
imp 15399 16054
all 16055
spec 16056 5 2212
spec 16046 1 16057
mp 713 16058 2212
imp 14952 16037
imp 895 16060
* 183 4026
s 16062
= 7 16063
imp 16064 89
all 16065
imp 16066 89
* 1 16063
+ 16068 5
= 14866 16069
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
imp 16067 16074
imp 16075 89
imp 16076 15923
imp 15399 16077
all 16078
spec 16079 5 2212
spec 16061 1 16080
mp 713 16081 2212
mp 14684 16082 2212
mp 15648 16059 16083
intro 16084
imp 1254 2277
imp 136 16086
spec 225 5 2212
spec 16087 394 16088
spec 2881 394 2882
mp 15836 16090 2212
mp 11646 16089 16091
mp 16030 16092 2212
mp 713 16085 16093
mp 15518 2212 16094
intro 16095
= 184 14988
imp 16097 89
all 16098
imp 16099 89
+ 14993 17
= 142 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 16100 16106
imp 16107 89
subst 980 5 394 2212 3627
= 7 3975
imp 16110 89
all 16111
imp 16112 89
+ 3980 5
= 3320 16114
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 16113 16119
imp 16120 89
* 3783 720
s 16122
= 7 16123
imp 16124 89
all 16125
imp 16126 89
* 1 16123
+ 16128 5
= 142 16129
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 16127 16134
imp 16135 89
= 592 3975
imp 16137 89
all 16138
imp 16139 89
+ 3980 142
= 3320 16141
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 16140 16146
imp 16147 89
* 3783 3320
s 16149
= 3510 16150
imp 16151 89
all 16152
imp 16153 89
* 1 16150
+ 16155 394
= 4026 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
imp 16154 16161
imp 16162 89
= 7 16150
imp 16164 89
all 16165
imp 16166 89
+ 16155 5
= 4026 16168
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 16167 16173
imp 16174 89
imp 16175 6572
imp 16163 16176
* 3825 4026
s 16178
= 184 16179
imp 16180 89
all 16181
imp 16182 89
* 1 16179
+ 16184 17
= 14866 16185
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
imp 16183 16190
imp 16191 89
= 7 16179
imp 16193 89
all 16194
imp 16195 89
+ 16184 5
= 14866 16197
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 16196 16202
imp 16203 89
imp 16204 119
imp 16192 16205
all 16206
* 313 14866
s 16208
= 184 16209
imp 16210 89
all 16211
imp 16212 89
v n13
* 1 16209
+ 16215 17
= 16214 16216
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 16213 16221
imp 16222 89
= 7 16209
imp 16224 89
all 16225
imp 16226 89
+ 16215 5
= 16214 16228
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
imp 16227 16233
imp 16234 89
imp 16235 119
imp 16223 16236
all 16237
all 16238
v n14
= 16240 492
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 490 16245
imp 16246 89
= 16240 647
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
imp 646 16252
imp 16253 89
imp 16254 119
imp 16247 16255
all 16256
all 16257
all 16258
spec 660 902 2212
spec 16259 720 16260
spec 16239 394 16261
spec 16207 127 16262
spec 16177 1 16263
mp 16148 16264 2212
mp 16121 16265 2212
subst 16136 127 1 16266 2212
intro 16267
* 6 3320
s 16269
= 184 16270
imp 16271 89
all 16272
imp 16273 89
* 1 16270
+ 16275 17
= 4026 16276
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
imp 16274 16281
imp 16282 89
refl 394
law 16284
subst 12052 394 5 16109 16285
subst 16283 5 394 16286 2212
mp 16121 16268 16287
subst 16108 394 5 16109 16288
mp 15518 2212 16289
intro 16290
mp 16030 16096 16291
intro 16292
dne 16293
intro 16294
intro 16295
gen 16296
gen 16297
mp 15840 16029 16298
intro 16299
intro 16300
mp 15859 2212 2212
intro 16302
intro 16303
mp 15861 2212 16304
intro 16305
dne 16306
mp 15859 16301 16307
intro 16308
mp 15855 2212 2212
intro 16310
intro 16311
mp 15861 2212 16312
intro 16313
dne 16314
mp 15855 16309 16315
intro 16316
mp 15862 16317 2212
mp 16028 2212 16318
intro 16319
gen 16320
mp 15864 16017 16321
intro 16322
dne 16323
mp 15843 2212 16324
intro 16325
gen 16326
mp 3419 3436 16327
intro 16328
dne 16329
mp 15832 2212 16330
intro 16331
gen 16332
mp 15755 15821 16333
intro 16334
dne 16335
intro 16336
mp 453 2415 2212
mp 294 16337 16338
intro 16339
intro 16340
gen 16341
mp 15774 15820 16342
mp 15758 15761 16343
intro 16344
intro 16345
intro 16346
gen 16347
gen 16348
gen 16349
gen 16350
mp 694 15749 16351
intro 16352
+ 500 5
= 16354 394
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
imp 646 16359
imp 16360 89
+ 500 17
= 16362 394
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
imp 490 16367
imp 16368 89
* 874 1
+ 16370 127
= 16371 542
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
imp 878 16376
imp 16377 89
+ 16370 5
= 16379 542
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
imp 10253 16384
imp 16385 89
imp 16386 1253
imp 16378 16387
* 14513 1
+ 16389 17
= 16390 549
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
imp 15871 16395
imp 16396 89
+ 16389 5
= 16398 549
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 14517 16403
imp 16404 89
imp 16405 119
imp 16397 16406
all 16407
= 617 720
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 616 16413
imp 16414 89
= 319 720
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 317 16420
imp 16421 89
imp 16422 119
imp 16415 16423
all 16424
all 16425
spec 636 142 2212
spec 16426 332 16427
spec 16408 5 16428
spec 16388 1 16429
imp 10261 16386
* 544 1
+ 16432 5
= 16433 549
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 548 16438
imp 16439 89
imp 558 16440
all 16441
= 720 348
imp 16443 89
all 16444
imp 16445 89
imp 16446 89
imp 337 16447
imp 16448 89
= 339 720
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
imp 337 16454
imp 16455 89
imp 16449 16456
all 16457
all 16458
spec 641 142 2212
spec 16459 127 16460
spec 16442 17 16461
spec 16431 5 16462
mp 499 16463 2212
mp 16369 16430 16464
spec 16431 1 16462
mp 654 16466 2212
mp 16361 16465 16467
intro 16468
intro 16469
gen 16470
gen 16471
gen 16472
gen 16473
gen 16474
mp 661 16353 16475
intro 16476
mp 337 2212 2212
intro 16478
intro 16479
mp 354 2212 16480
intro 16481
dne 16482
mp 337 2212 16483
mp 352 2212 2212
intro 16485
intro 16486
mp 354 2212 16487
intro 16488
dne 16489
spec 16364 1 2212
* 458 5
+ 16492 17
= 16493 1
subst 2609 142 348 2212 12441
= 16493 42
= 500 491
spec 66 333 2212
spec 16497 1 16498
refl 339
law 16500
subst 16496 338 347 16499 16501
subst 16494 348 142 16495 16502
mp 340 16491 16503
intro 16504
mp 16366 2212 16505
intro 16506
gen 16507
mp 351 16490 16508
intro 16509
dne 16510
mp 343 16484 16511
intro 16512
intro 16513
gen 16514
gen 16515
gen 16516
gen 16517
mp 642 16477 16518
intro 16519
imp 603 89
all 16521
+ 598 17
= 599 16523
= 7860 7328
= 142 127
imp 16525 16526
spec 12433 17 12434
spec 16527 598 16528
+ 8701 142
= 16530 1
+ 10770 127
+ 8701 127
= 16532 16533
= 695 593
imp 16535 89
all 16536
imp 16537 89
= 592 3550
imp 16539 89
all 16540
imp 16541 89
+ 15262 127
= 16543 542
+ 10770 142
= 16545 542
imp 16546 219
imp 16544 16547
imp 16542 16548
= 3510 3783
imp 16550 89
all 16551
imp 16552 89
+ 15381 142
= 16554 549
* 3550 1
+ 16556 394
= 16557 549
imp 16558 219
imp 16555 16559
imp 16553 16560
all 16561
= 3969 3825
imp 16563 89
all 16564
imp 16565 89
+ 15569 394
= 16567 720
* 3783 1
+ 16569 17
= 16570 720
imp 16571 219
imp 16568 16572
imp 16566 16573
all 16574
all 16575
s 902
= 592 16577
imp 16578 89
all 16579
imp 16580 89
* 3825 5
+ 16582 127
= 16583 902
* 3825 1
+ 16585 17
= 16586 902
imp 16587 219
imp 16584 16588
imp 16581 16589
all 16590
all 16591
all 16592
all 12364
spec 611 394 2212
spec 16594 142 16595
spec 16593 17 16596
spec 16576 127 16597
spec 16562 1 16598
spec 16549 5 16599
mp 16538 16600 2212
mp 603 16601 2212
mp 600 16602 2212
mp 123 7294 16603
= 3510 3550
imp 16605 89
all 16606
imp 16607 89
= 16530 542
= 16532 542
imp 16610 294
imp 16609 16611
imp 16608 16612
= 3969 3783
imp 16614 89
all 16615
imp 16616 89
+ 15381 394
= 16618 549
+ 16556 142
= 16620 549
imp 16621 219
imp 16619 16622
imp 16617 16623
all 16624
= 9802 3825
imp 16626 89
all 16627
imp 16628 89
+ 15569 542
= 16630 720
imp 16631 16572
imp 16629 16632
all 16633
all 16634
spec 16593 127 16596
spec 16635 17 16636
spec 16625 5 16637
spec 16613 1 16638
mp 597 16639 2212
mp 600 16640 2212
mp 603 16641 2212
mp 219 16604 16642
subst 980 5 1 16643 3627
subst 770 1 5 16644 2854
refl 16523
law 16646
subst 16534 5 1 16645 16647
= 1 16543
refl 602
law 16650
subst 16649 602 394 2212 16651
subst 2647 602 16523 16648 16652
subst 16531 394 16523 16653 2212
mp 16524 16529 16654
mp 3757 2212 16655
intro 16656
gen 16657
mp 16522 2212 16658
intro 16659
dne 16660
mp 37 2212 16661
intro 16662
gen 16663
mp 620 2212 16664
intro 16665
dne 16666
intro 16667
mp 628 2212 2212
intro 16669
intro 16670
mp 630 2212 16671
intro 16672
dne 16673
mp 628 16668 16674
intro 16675
mp 317 2212 2212
intro 16677
intro 16678
mp 630 2212 16679
intro 16680
dne 16681
mp 317 16676 16682
intro 16683
mp 631 16684 2212
intro 16685
mp 621 2212 2212
intro 16687
intro 16688
mp 623 2212 16689
intro 16690
dne 16691
mp 621 16686 16692
intro 16693
intro 14302
intro 16695
mp 623 2212 16696
intro 16697
dne 16698
mp 616 16694 16699
intro 16700
mp 624 16701 2212
intro 16702
intro 16703
gen 16704
gen 16705
gen 16706
gen 16707
mp 637 16520 16708
intro 16709
s 16530
+ 16711 1
= 16712 16530
imp 16713 89
all 16714
imp 16715 89
spec 196 599 2212
+ 16543 1
= 16718 16530
imp 16719 89
all 16720
imp 16721 89
= 16712 16543
imp 16723 89
all 16724
imp 16725 89
* 3550 127
+ 16727 394
s 16728
+ 16729 1
+ 8714 142
= 16730 16731
imp 16732 89
all 16733
imp 16734 89
+ 16731 1
= 16736 5
imp 16737 89
all 16738
imp 16739 89
= 16730 5
imp 16741 89
all 16742
imp 16743 89
imp 16740 16744
imp 16735 16745
* 3783 142
+ 16747 542
s 16748
+ 16749 1
= 16750 17
imp 16751 89
all 16752
imp 16753 89
= 16750 5
imp 16755 89
all 16756
imp 16757 89
imp 123 16758
imp 16754 16759
all 16760
s 599
spec 140 16762 2212
spec 16761 602 16763
spec 16746 599 16764
+ 8701 593
+ 16766 1
= 16767 16543
imp 16768 89
all 16769
imp 16770 89
= 16712 16766
imp 16772 89
all 16773
imp 16774 89
+ 16727 3550
= 16730 16776
imp 16777 89
all 16778
imp 16779 89
+ 16776 1
= 16781 5
imp 16782 89
all 16783
imp 16784 89
imp 16785 16744
imp 16780 16786
+ 598 591
spec 16761 16788 16763
spec 16787 602 16789
+ 8701 591
+ 16791 1
= 16792 16766
imp 16793 89
all 16794
imp 16795 89
= 16712 16791
imp 16797 89
all 16798
imp 16799 89
+ 16727 593
= 16730 16801
imp 16802 89
all 16803
imp 16804 89
+ 16801 1
= 16806 5
imp 16807 89
all 16808
imp 16809 89
imp 16810 16744
imp 16805 16811
+ 598 313
spec 16761 16813 16763
spec 16812 16788 16814
= 16762 16813
= 16711 1
imp 16817 16744
spec 125 16762 2212
spec 16818 16813 16819
= 1 16791
addS 598 127
law 16822
refl 16813
law 16824
subst 16821 16813 16762 16823 16825
mp 16816 16820 16826
mp 16800 16815 16827
= 8702 8701
imp 16829 89
all 16830
imp 16831 89
+ 16727 1
= 16833 16727
imp 16834 89
all 16835
imp 16836 89
+ 16727 5
= 16806 16838
imp 16839 89
all 16840
imp 16841 89
imp 3904 16842
imp 16837 16843
+ 16747 1
= 16845 16747
imp 16846 89
all 16847
imp 16848 89
+ 16747 17
+ 16850 1
+ 16747 5
= 16851 16852
imp 16853 89
all 16854
imp 16855 89
imp 123 16856
imp 16849 16857
all 16858
* 3825 394
+ 16860 1
= 16861 127
imp 16862 89
all 16863
imp 16864 89
+ 16860 17
+ 16866 1
= 16867 150
imp 16868 89
all 16869
imp 16870 89
imp 123 16871
imp 16865 16872
all 16873
all 16874
spec 159 598 2212
spec 16875 598 16876
spec 16859 313 16877
spec 16844 591 16878
spec 107 598 2212
mp 16832 16879 16880
mp 597 16881 2212
mp 16796 16828 16882
mp 16775 16790 16883
+ 15262 1
= 16885 16543
imp 16886 89
all 16887
imp 16888 89
= 16767 15262
imp 16890 89
all 16891
imp 16892 89
= 16781 8714
imp 16894 89
all 16895
imp 16896 89
= 8715 5
imp 16898 89
all 16899
imp 16900 89
imp 16901 16785
imp 16897 16902
+ 16747 3783
+ 16904 1
= 16905 17
imp 16906 89
all 16907
imp 16908 89
= 16905 5
imp 16910 89
all 16911
imp 16912 89
imp 123 16913
imp 16909 16914
all 16915
spec 140 16788 2212
spec 16916 601 16917
spec 16903 602 16918
* 593 183
+ 16920 1
= 16921 15262
imp 16922 89
all 16923
imp 16924 89
= 16767 16920
imp 16926 89
all 16927
imp 16928 89
* 3550 313
= 16781 16930
imp 16931 89
all 16932
imp 16933 89
+ 16930 1
= 16935 5
imp 16936 89
all 16937
imp 16938 89
imp 16939 16785
imp 16934 16940
* 591 6
spec 16916 16942 16917
spec 16941 601 16943
= 16788 16942
= 16766 1
imp 16946 16785
spec 125 16788 2212
spec 16947 16942 16948
= 1 16920
mulS 591 5
law 16951
refl 16942
law 16953
subst 16950 16942 16788 16952 16954
mp 16945 16949 16955
mp 16929 16944 16956
= 3510 593
imp 16958 89
all 16959
imp 16960 89
= 3969 3550
imp 16962 89
all 16963
imp 16964 89
= 16935 15381
imp 16966 89
all 16967
imp 16968 89
imp 2277 16969
imp 16965 16970
= 9802 3783
imp 16972 89
all 16973
imp 16974 89
= 9808 15569
imp 16976 89
all 16977
imp 16978 89
imp 123 16979
imp 16975 16980
all 16981
+ 3825 1
= 16983 127
imp 16984 89
all 16985
imp 16986 89
* 3825 17
+ 16988 1
= 16989 163
imp 16990 89
all 16991
imp 16992 89
imp 123 16993
imp 16987 16994
all 16995
all 16996
spec 172 591 2212
spec 16997 591 16998
spec 16982 6 16999
spec 16971 1 17000
spec 107 591 2212
mp 16961 17001 17002
mp 201 17003 2212
mp 16925 16957 17004
mp 16893 16919 17005
= 602 602
spec 16887 17 2212
mp 17007 17008 16651
intro 17009
mp 16889 17006 17010
mp 16771 16884 17011
mp 16726 16765 17012
= 602 599
= 16543 1
imp 17015 16740
spec 125 602 2212
spec 17016 599 17017
= 1 16530
refl 599
law 17020
subst 17019 599 394 2212 17021
subst 17015 394 599 17022 2212
mp 17014 17018 17023
mp 16722 17013 17024
mp 16716 16717 17025
intro 17026
mp 201 17027 5570
intro 17028
dne 17029
intro 17030
intro 17031
intro 17032
gen 17033
gen 17034
gen 17035
gen 17036
gen 17037
gen 17038
mp 612 16710 17039
intro 17040
mp 219 9246 14020
imp 1253 136
spec 125 5 2212
spec 17043 1 17044
subst 770 1 5 2212 2854
mp 119 17045 17046
mp 123 2212 17047
intro 17048
mp 1700 17042 17049
intro 17050
gen 17051
gen 17052
mp 590 17041 17053
intro 17054
+ 5 347
= 17056 142
spec 10270 347 2212
* 5 458
+ 17 17059
= 17060 1
spec 4653 347 4654
subst 17061 348 142 16495 17062
mp 17057 17058 17063
intro 17064
mp 10272 2212 17065
intro 17066
gen 17067
mp 351 16490 17068
intro 17069
dne 17070
intro 17071
gen 17072
gen 17073
gen 17074
gen 17075
mp 587 17055 17076
intro 17077
s 12388
* 17079 1
* 874 17
s 17081
= 17080 17082
imp 17083 89
all 17084
imp 17085 89
imp 1209 17086
all 17087
imp 17088 89
all 17089
imp 219 398
imp 259 17091
all 17092
* 6 542
s 17094
* 17095 1
* 800 17
s 17097
= 17096 17098
imp 17099 89
all 17100
imp 17101 89
imp 453 17102
all 17103
imp 17104 89
all 17105
imp 17106 89
imp 17093 17107
imp 389 17108
spec 472 17 2212
spec 17109 5 17110
mp 523 17111 2212
mp 530 17112 2212
= 5 880
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 878 17118
imp 17119 89
imp 729 15518
imp 713 17121
all 17122
all 17123
imp 17124 89
imp 17120 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
s 16492
* 457 394
+ 17132 17
* 17131 17133
+ 394 17134
= 17135 492
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 490 17140
imp 17141 89
* 14513 127
s 17143
* 14512 549
+ 17145 142
* 17144 17146
+ 549 17147
= 17148 551
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
imp 548 17153
imp 17154 89
imp 558 17155
imp 541 17156
all 17157
all 17158
imp 17159 89
imp 17142 17160
imp 17161 89
s 338
* 332 142
+ 17164 5
* 17163 17165
+ 142 17166
spec 17128 17167 2212
= 25 457
imp 17169 89
all 17170
imp 17171 89
spec 8805 332 8806
= 143 457
imp 17174 89
all 17175
imp 17176 89
imp 2686 136
imp 3632 17178
spec 7461 127 7462
spec 17179 332 17180
mp 891 17181 2212
+ 1505 1
= 17183 457
imp 17184 89
all 17185
imp 17186 89
= 143 1505
imp 17188 89
all 17189
imp 17190 89
= 2682 3218
imp 17192 89
all 17193
imp 17194 89
+ 3218 1
= 17196 5
imp 17197 89
all 17198
imp 17199 89
imp 17200 2686
imp 17195 17201
spec 3918 780 3919
spec 17202 332 17203
= 127 780
spec 13898 780 13899
= 1 1505
spec 56 127 2212
refl 780
law 17209
subst 17207 780 127 17208 17210
mp 17205 17206 17211
mp 17191 17204 17212
= 17196 598
imp 17214 89
all 17215
imp 17216 89
imp 2686 17217
imp 6065 17218
= 246 593
imp 17220 89
all 17221
imp 17222 89
+ 2317 1
= 17224 15262
imp 17225 89
all 17226
imp 17227 89
imp 123 17228
imp 17223 17229
all 17230
= 17224 163
imp 17232 89
all 17233
imp 17234 89
imp 123 17235
imp 523 17236
all 17237
all 17238
spec 172 51 2212
spec 17239 183 17240
spec 17231 127 17241
spec 17219 127 17242
mp 6061 17243 15216
mp 7516 17244 15018
mp 17187 17213 17245
mp 17177 17182 17246
mp 17172 17173 17247
mp 490 2212 17248
* 1 17165
+ 17250 142
* 17251 333
+ 17252 5
= 17167 17253
spec 17137 17251 2212
s 500
* 17256 17133
+ 394 17257
* 1 17133
+ 17259 394
* 17260 458
+ 17261 17
= 17258 17262
s 16370
* 873 542
+ 17265 5
* 17264 17266
+ 542 17267
* 1 17266
+ 17269 542
* 17270 874
+ 17271 5
= 17268 17272
all 17273
s 16389
* 14512 17
+ 17276 5
* 17275 17277
+ 17 17278
* 1 17277
+ 17280 17
* 17281 14513
+ 17282 5
= 17279 17283
all 17284
all 17285
spec 485 332 2212
spec 17286 142 17287
spec 17274 5 17288
spec 17263 1 17289
mp 17254 17255 17290
intro 17291
mp 17139 17249 17292
intro 17293
mp 17142 2212 17294
= 16432 17147
imp 17296 89
all 17297
imp 17298 89
* 1525 1
= 17300 5
imp 17301 89
all 17302
imp 17303 89
+ 720 5
= 17305 1531
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
imp 1529 17310
imp 17311 89
imp 17304 17312
imp 1538 17313
+ 17265 127
* 17082 17315
* 10493 1
= 17317 5
imp 17318 89
all 17319
imp 17320 89
+ 902 5
= 17322 10545
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
imp 10544 17327
imp 17328 89
imp 17321 17329
imp 10552 17330
all 17331
* 3579 1
= 17333 5
imp 17334 89
all 17335
imp 17336 89
+ 3320 5
= 17338 3585
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 3583 17343
imp 17344 89
imp 17337 17345
imp 3592 17346
all 17347
all 17348
+ 4026 5
= 17350 492
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
imp 490 17355
imp 17356 89
imp 504 17357
imp 14616 17358
all 17359
all 17360
all 17361
spec 518 542 2212
spec 17362 394 17363
spec 17349 5 17364
spec 17332 1 17365
spec 17314 17316 17366
mp 558 17367 2212
= 16432 17144
imp 17369 89
all 17370
imp 17371 89
* 3550 549
s 17373
* 17374 142
s 17375
= 17300 17376
imp 17377 89
all 17378
imp 17379 89
* 17376 5
= 17300 17381
imp 17382 89
all 17383
imp 17384 89
imp 17380 17385
= 17317 17
imp 17387 89
all 17388
imp 17389 89
= 17317 69
imp 17391 89
all 17392
imp 17393 89
imp 17390 17394
all 17395
spec 279 17079 2212
spec 17396 17082 17397
spec 17386 17315 17398
* 14640 1
= 17400 17376
imp 17401 89
all 17402
imp 17403 89
imp 6321 17404
spec 17405 5 2212
mp 541 17406 2212
mp 17372 17399 17407
mp 17299 17368 17408
intro 17409
intro 17410
gen 17411
gen 17412
mp 17159 17295 17413
intro 17414
mp 17162 17168 17415
intro 17416
mp 17130 2212 17417
intro 17418
gen 17419
mp 17090 17113 17420
intro 17421
dne 17422
intro 17423
intro 17424
intro 17425
gen 17426
gen 17427
gen 17428
gen 17429
mp 582 17078 17430
intro 17431
mp 490 2212 2212
intro 17433
intro 17434
mp 498 2212 17435
intro 17436
dne 17437
mp 490 2212 17438
mp 496 2212 2212
intro 17440
intro 17441
mp 498 2212 17442
intro 17443
dne 17444
= 7541 880
imp 17446 89
all 17447
imp 17448 89
= 16370 17
imp 17450 89
all 17451
+ 549 127
+ 14518 142
= 17453 17454
imp 17455 89
all 17456
imp 17457 89
* 8 874
+ 17459 127
= 7541 17460
spec 17456 8 2212
* 18 14513
+ 17463 142
= 7328 17464
* 5 874
+ 17466 127
= 1 549
refl 542
law 17469
subst 17468 542 17467 2212 17470
* 17 14513
+ 17472 142
+ 17473 1
= 17474 17464
* 14513 5
= 1 17476
refl 16370
law 17478
subst 17477 16370 17 2212 17479
subst 1026 17 16370 17480 2365
+ 17473 17476
= 17482 1
* 1 11222
* 5 11222
+ 7904 127
+ 17485 17486
+ 5 17487
+ 4319 17488
+ 17484 17489
+ 1 17490
= 1 17464
= 17464 1
+ 17485 7904
+ 5 17494
+ 4319 17495
+ 17484 17496
+ 1 17497
+ 17498 127
* 5 11284
* 17 11284
+ 17501 7909
+ 17 17502
+ 7839 17503
+ 17500 17504
+ 5 17505
+ 17506 142
= 17507 1
+ 17497 127
+ 1 17509
+ 17505 142
+ 5 17511
= 17512 8
= 17511 1
+ 17496 127
+ 17484 17515
+ 17504 142
+ 17500 17517
+ 17500 1
= 17518 17519
= 17517 1
+ 17495 127
+ 4319 17522
+ 17503 142
+ 7839 17524
= 17525 7844
= 17524 1
+ 17494 127
+ 5 17528
+ 17502 142
+ 17 17530
= 17531 25
+ 17502 1
+ 17501 7910
= 17533 17534
* 542 549
* 127 17536
+ 17537 5
+ 17538 1
+ 17537 8
= 17539 17540
all 17541
spec 23 17485 2212
spec 17542 7904 17543
spec 17535 127 17544
refl 17529
law 17546
subst 17532 17528 17487 17545 17547
+ 17503 1
+ 17 17533
= 17549 17550
spec 5438 17494 5439
spec 17551 127 17552
subst 17527 17529 17488 17548 17553
refl 17523
law 17555
subst 17526 17522 17488 17554 17556
+ 17504 1
+ 7839 17549
= 17558 17559
+ 13091 5
+ 17561 1
+ 13091 8
= 17562 17563
all 17564
spec 23 4319 2212
spec 17565 17495 17566
spec 17560 127 17567
subst 17521 17523 17489 17557 17568
refl 17516
law 17570
subst 17520 17515 17489 17569 17571
+ 17505 1
+ 17500 17558
= 17573 17574
* 17 17536
+ 17576 5
+ 17577 1
+ 17576 8
= 17578 17579
all 17580
spec 23 17484 2212
spec 17581 17496 17582
spec 17575 127 17583
subst 17514 17516 17490 17572 17584
refl 17510
law 17586
subst 17513 17509 17490 17585 17587
+ 17506 1
+ 5 17573
= 17589 17590
spec 22 17497 8335
spec 17591 127 17592
subst 17508 17510 17491 17588 17593
= 17464 7860
= 17463 1
+ 11222 394
+ 51 17597
* 13 17598
+ 11284 542
+ 51 17600
* 7378 17601
= 17602 1
+ 17484 4319
+ 1 17604
+ 17605 17495
+ 17500 7839
+ 5 17607
+ 17608 17503
= 17609 1
+ 17604 17495
+ 1 17611
+ 17607 17503
+ 5 17613
= 17614 8
+ 17607 1
+ 17500 7844
= 17616 17617
spec 17581 4319 17582
spec 17618 17495 17619
refl 17612
law 17621
subst 17615 17611 17497 17620 17622
+ 17608 1
+ 5 17616
= 17624 17625
spec 22 17604 8335
spec 17626 17495 17627
subst 17610 17612 17498 17623 17628
* 1 17598
* 5 17598
+ 17630 17631
* 5 17601
* 17 17601
+ 17633 17634
= 17635 1
+ 17605 17631
+ 17608 17634
= 17638 17624
= 17634 1
* 5 17597
+ 10051 17641
* 17 17600
+ 10783 17643
= 17644 1
+ 5 17641
+ 17 17643
= 17647 25
+ 11284 1
* 17 17649
+ 17501 70
= 17650 17651
* 127 8
+ 163 268
= 17653 17654
all 17655
spec 74 5 2212
spec 17656 11222 17657
spec 17652 394 17658
refl 17646
law 17660
subst 17648 17641 17494 17659 17661
+ 1 17643
= 17644 17663
refl 17642
law 17665
subst 17664 10051 5 8866 17666
subst 17645 17646 17495 17662 17667
* 17 246
+ 10783 70
= 17669 17670
spec 17656 51 17657
spec 17671 17597 17672
subst 17640 17642 17495 17668 17673
refl 17637
law 17675
subst 17639 17631 17495 17674 17676
+ 1 17634
= 17635 17678
= 17633 1
* 1 17597
+ 52 17681
* 5 17600
+ 10051 17683
= 17684 1
+ 1 17681
+ 5 17683
= 17687 8
* 5 17649
+ 17500 59
= 17689 17690
spec 73 11222 10062
spec 17691 394 17692
refl 17686
law 17694
subst 17688 17681 17604 17693 17695
+ 1 17683
= 17684 17697
refl 17682
law 17699
subst 17698 52 1 10055 17700
subst 17685 17686 17605 17696 17701
spec 10061 17597 10063
subst 17680 17682 17605 17702 17703
refl 17632
law 17705
subst 17679 17630 17605 17704 17706
subst 17636 17637 17606 17677 17707
* 7378 1
+ 59 70
= 17709 17710
spec 80 1 2212
spec 79 5 17712
spec 17711 17598 17713
subst 17603 17632 17606 17708 17714
subst 17603 17606 17498 17629 17715
* 13 874
* 7378 14513
= 17718 17709
= 14513 1
+ 17597 51
+ 17600 51
= 17722 1
+ 51 394
+ 11222 17724
+ 11284 246
+ 51 17649
= 17726 17727
+ 17536 8
+ 17536 1
+ 5 17730
= 17729 17731
all 17732
spec 34 11222 2212
spec 17733 51 17734
spec 17728 394 17735
+ 394 51
+ 11222 17737
+ 542 51
+ 11284 17739
= 17740 17649
spec 13417 51 13418
refl 17738
law 17743
subst 17741 17737 17724 17742 17744
+ 17600 1
+ 11284 3907
= 17746 17747
+ 17536 5
+ 17749 1
= 17750 17729
all 17751
spec 23 11222 2212
spec 17752 394 17753
spec 17748 51 17754
subst 17723 17738 17725 17745 17755
subst 17723 17725 17598 17736 17756
s 17597
= 1 17722
+ 17597 0
s 17760
+ 17600 0
s 17762
= 17763 208
add0 17597
law 17765
refl 17761
law 17767
subst 17764 17760 17597 17766 17768
addS 17597 0
law 17770
subst 17723 17761 17758 17769 17771
refl 17721
law 17773
subst 17759 17721 17758 17772 17774
= 14513 208
= 14512 1
* 9721 394
* 17724 542
= 17779 1
+ 394 11222
spec 13417 11222 13418
+ 3218 11222
+ 3245 11284
+ 1 11284
= 17784 17785
spec 56 394 2212
refl 17783
law 17788
subst 17786 3218 394 17787 17789
* 17724 1
+ 55 1114
= 17791 17792
spec 4841 142 4842
spec 17793 394 17794
subst 17780 17783 17781 17790 17795
subst 17780 17781 17597 17782 17796
= 14512 7878
= 593 1
spec 7919 51 7920
= 1 17737
= 17737 1
+ 394 0
s 17803
= 17804 208
add0 142
law 17806
refl 9752
law 17808
subst 17805 7765 142 17807 17809
addS 142 0
law 17811
subst 17802 9752 591 17810 17812
refl 9748
law 17814
subst 17801 9748 591 17813 17815
subst 17799 9748 9721 17800 17816
refl 873
law 17818
subst 17798 591 9721 17817 17819
subst 17777 17778 17597 17797 17820
refl 874
law 17822
subst 17776 873 17597 17821 17823
subst 17720 17758 17721 17775 17824
subst 17720 17721 17598 17757 17825
refl 17717
law 17827
subst 17719 874 17598 17826 17828
= 17463 14518
refl 17459
law 17831
subst 17830 8 13 13784 17832
subst 17596 17717 17599 17829 17833
subst 17596 17599 17498 17716 17834
refl 17460
law 17836
subst 17595 17459 17498 17835 17837
subst 17493 17499 17491 17594 17838
subst 17492 17460 17491 17839 17837
+ 17488 17605
+ 7909 142
+ 17501 17842
+ 17 17843
+ 17844 17608
= 17845 1
+ 4319 17487
+ 17484 17847
+ 1 17848
+ 5 17849
+ 7839 17843
+ 17500 17851
+ 5 17852
+ 17 17853
= 17854 1
+ 5 17848
+ 1 17856
+ 17 17852
+ 5 17858
= 17859 8
= 17858 1
+ 5 17847
+ 17484 17862
+ 17 17851
+ 17500 17864
= 17865 17519
+ 17 7844
+ 7839 25
= 17867 17868
spec 5343 4319 5344
spec 17869 17487 17870
refl 17863
law 17872
subst 17866 17862 17489 17871 17873
+ 17 17519
+ 17500 25
= 17875 17876
spec 5343 17484 5344
spec 17877 17847 17878
subst 17861 17863 17490 17874 17879
refl 17857
law 17881
subst 17860 17856 17490 17880 17882
spec 5343 1 5344
spec 32 17848 17884
subst 17855 17857 17491 17883 17885
+ 17487 17605
+ 5 17887
+ 17843 17608
+ 17 17889
= 17890 25
= 17889 1
+ 4319 17486
+ 17484 17893
+ 1 17894
+ 17485 17895
+ 7839 17842
+ 17500 17897
+ 5 17898
+ 17501 17899
= 17900 1
+ 17485 17894
+ 1 17902
+ 17501 17898
+ 5 17904
= 17905 8
= 17904 1
+ 17485 17893
+ 17484 17908
+ 17501 17897
+ 17500 17910
= 17911 17519
+ 17501 7844
+ 17501 1
+ 7839 17914
= 17913 17915
+ 17537 1
+ 5 17917
= 17540 17918
all 17919
spec 34 17485 2212
spec 17920 4319 17921
spec 17916 17486 17922
refl 17909
law 17924
subst 17912 17908 17847 17923 17925
+ 17501 17519
+ 17500 17914
= 17927 17928
spec 17920 17484 17921
spec 17929 17893 17930
subst 17907 17909 17848 17926 17931
refl 17903
law 17933
subst 17906 17902 17848 17932 17934
+ 17501 8
+ 5 17914
= 17936 17937
spec 17920 1 17921
spec 17938 17894 17939
subst 17901 17903 17849 17935 17940
+ 17486 17605
+ 17485 17942
+ 17842 17608
+ 17501 17944
= 17945 17914
= 17944 1
+ 17484 7842
+ 1 17948
+ 7904 17949
+ 7839 142
+ 17500 17951
+ 5 17952
+ 7909 17953
= 17954 1
+ 7904 17948
+ 1 17956
+ 7909 17952
+ 5 17958
= 17959 8
= 17958 1
+ 7904 7842
+ 17484 17962
+ 7909 17951
+ 17500 17964
= 17965 17519
+ 7909 7844
+ 7839 7910
= 17967 17968
+ 13023 8
+ 13023 1
+ 5 17971
= 17970 17972
all 17973
spec 34 7904 2212
spec 17974 4319 17975
spec 17969 127 17976
refl 17963
law 17978
subst 17966 17962 17893 17977 17979
+ 7909 17519
+ 17500 7910
= 17981 17982
spec 17974 17484 17975
spec 17983 7842 17984
subst 17961 17963 17894 17980 17985
refl 17957
law 17987
subst 17960 17956 17894 17986 17988
+ 7909 8
+ 5 7910
= 17990 17991
spec 17974 1 17975
spec 17992 17948 17993
subst 17955 17957 17895 17989 17994
+ 127 17605
+ 7904 17996
+ 142 17608
+ 7909 17998
= 17999 7910
= 17998 1
+ 127 17604
+ 1 18002
+ 142 17607
+ 5 18004
= 18005 8
= 18004 1
+ 17484 7855
+ 17500 7857
= 18009 17519
refl 18008
law 18011
subst 18010 7855 7842 7863 18012
+ 142 17519
+ 17500 143
= 18014 18015
+ 394 8
+ 5 2682
= 18017 18018
all 18019
spec 34 127 2212
spec 18020 17484 18021
spec 18016 4319 18022
subst 18007 18008 17948 18013 18023
refl 18003
law 18025
subst 18006 18002 17948 18024 18026
spec 18020 1 18021
spec 7850 17604 18028
subst 18001 18003 17949 18027 18029
refl 17997
law 18031
subst 18000 17996 17949 18030 18032
+ 17842 1
+ 7909 143
= 18034 18035
+ 13023 5
+ 18037 1
= 18038 17970
all 18039
spec 23 7904 2212
spec 18040 127 18041
spec 18036 17605 18042
subst 17947 17997 17950 18033 18043
subst 17947 17950 17895 17995 18044
refl 17943
law 18046
subst 17946 17942 17895 18045 18047
+ 17843 1
+ 17501 18034
= 18049 18050
spec 17542 17486 17543
spec 18051 17605 18052
subst 17892 17943 17896 18048 18053
subst 17892 17896 17849 17941 18054
refl 17888
law 18056
subst 17891 17887 17849 18055 18057
+ 17844 1
+ 17 18049
= 18059 18060
spec 5438 17487 5439
spec 18061 17605 18062
subst 17846 17888 17850 18058 18063
subst 17846 17850 17491 17886 18064
+ 17488 16370
+ 17844 17476
= 18067 18059
= 17476 1
* 17598 1
* 17601 5
= 18071 1
* 17597 1
+ 55 18073
* 17600 5
+ 5364 18075
= 18076 1
+ 1 18073
+ 5 18075
= 18079 8
= 18075 1
+ 11461 1114
* 11284 5
+ 18083 1970
= 18084 1
+ 17484 1114
+ 17500 1970
= 18087 17519
refl 18086
law 18089
subst 18088 1114 4319 7881 18090
= 18084 14040
= 18083 1
* 142 4319
* 394 7839
= 18095 1
* 2526 394
* 7904 1
* 5 1114
= 18098 18099
spec 85 142 2521
spec 18100 394 18101
* 1147 394
* 1112 542
= 18104 7878
spec 4320 1 4321
refl 18103
law 18107
subst 18105 1147 2526 18106 18108
= 1 18104
spec 15084 1 15085
spec 2540 394 18111
subst 18110 18103 18094 18112 18108
subst 18096 18103 18097 18109 18113
subst 18096 18097 17484 18102 18114
* 394 1970
= 18116 1114
refl 11462
law 18118
subst 18117 1114 4319 7881 18119
* 11284 1
* 394 1972
= 18121 18122
spec 15084 394 15085
spec 18123 1 18124
subst 18093 11462 18094 18120 18125
subst 18093 18094 17484 18115 18126
refl 18082
law 18128
subst 18092 11461 17484 18127 18129
subst 18085 18086 17604 18091 18130
* 17600 1
+ 18121 1972
= 18132 18133
* 17749 1
* 17536 1
+ 18136 59
= 18135 18137
all 18138
spec 80 11222 2212
spec 18139 394 18140
spec 18134 1 18141
subst 18081 18082 17604 18131 18142
refl 18078
law 18144
subst 18080 18073 17604 18143 18145
+ 1 18075
= 18076 18147
refl 18074
law 18149
subst 18148 55 1 2316 18150
subst 18077 18078 17605 18146 18151
* 17601 1
+ 55 18132
= 18153 18154
spec 4841 17597 4842
spec 18155 1 18156
subst 18072 18074 17605 18152 18157
= 17476 64
subst 18159 874 17598 17826 17479
subst 18069 18070 17605 18158 18160
refl 18066
law 18162
subst 18068 16370 17605 18161 18163
+ 1 17476
= 17482 18165
= 17473 1
= 17473 7860
= 17472 1
= 17472 70
refl 17466
law 18171
subst 18170 874 17598 17826 18172
subst 18169 17631 17495 17674 18173
refl 17467
law 18175
subst 18168 17466 17495 18174 18176
subst 18167 17522 17488 17554 18177
+ 17467 16370
refl 18179
law 18180
subst 18166 17467 17488 18178 18181
subst 17483 18066 17841 18164 18182
subst 17483 17841 17491 18065 18183
subst 17483 17491 17460 17840 18184
subst 17475 16370 17 17481 18185
subst 17465 17467 542 17471 18186
mp 17461 17462 18187
intro 18188
mp 17458 2212 18189
intro 18190
gen 18191
mp 17452 2212 18192
intro 18193
dne 18194
mp 17449 2212 18195
intro 18196
gen 18197
mp 495 17445 18198
intro 18199
dne 18200
mp 509 17439 18201
intro 18202
intro 18203
intro 18204
gen 18205
gen 18206
gen 18207
gen 18208
gen 18209
mp 519 17432 18210
intro 18211
* 696 1238
+ 127 18213
= 18214 1
* 1 2752
* 17 2443
* 1 18217
+ 5 10777
+ 18218 18219
+ 2746 18220
+ 18216 18221
+ 64 18222
* 5 1238
+ 18224 127
* 18225 591
+ 18226 17
= 1 18227
= 18227 1
+ 18218 10777
+ 2746 18230
+ 18216 18231
+ 64 18232
+ 18233 5
* 5 1373
* 127 2494
* 5 18236
+ 127 2780
+ 18237 18238
+ 11438 18239
+ 18235 18240
+ 2461 18241
+ 18242 17
= 18243 1
+ 18232 5
+ 64 18245
+ 18241 17
+ 2461 18247
+ 2461 1
= 18248 18249
= 18247 1
+ 18231 5
+ 18216 18252
+ 18240 17
+ 18235 18254
+ 18235 1
= 18255 18256
= 18254 1
+ 18230 5
+ 2746 18259
+ 18239 17
+ 11438 18261
+ 11438 1
= 18262 18263
= 18261 1
+ 10777 5
+ 18218 18266
+ 18238 17
+ 18237 18268
+ 18237 1
= 18269 18270
= 18268 1
+ 5 1378
+ 17 18273
+ 127 25
+ 17 128
= 18275 18276
spec 7851 5 7852
spec 18277 1378 18278
+ 1378 5
+ 17 18280
+ 2780 17
+ 127 18282
= 18283 128
+ 2780 1
= 18285 10787
spec 15 1378 2212
spec 18286 5 18287
refl 18281
law 18289
subst 18284 18280 18273 18288 18290
+ 18238 1
+ 127 18285
= 18292 18293
spec 7871 1378 7872
spec 18294 5 18295
subst 18272 18281 18274 18291 18296
subst 18272 18274 18219 18279 18297
refl 18267
law 18299
subst 18271 18266 18219 18298 18300
+ 18239 1
+ 18237 18292
= 18302 18303
* 142 9022
* 17 18305
+ 18306 5
+ 18307 1
+ 18306 8
= 18308 18309
all 18310
spec 23 18218 2212
spec 18311 10777 18312
spec 18304 5 18313
subst 18265 18267 18220 18301 18314
refl 18260
law 18316
subst 18264 18259 18220 18315 18317
+ 18240 1
+ 11438 18302
= 18319 18320
* 17 11222
+ 18322 5
+ 18323 1
+ 18322 8
= 18324 18325
all 18326
spec 23 2746 2212
spec 18327 18230 18328
spec 18321 5 18329
subst 18258 18260 18221 18318 18330
refl 18253
law 18332
subst 18257 18252 18221 18331 18333
+ 18241 1
+ 18235 18319
= 18335 18336
* 17 4283
+ 18338 5
+ 18339 1
+ 18338 8
= 18340 18341
all 18342
spec 23 18216 2212
spec 18343 18231 18344
spec 18337 5 18345
subst 18251 18253 18222 18334 18346
refl 18246
law 18348
subst 18250 18245 18222 18347 18349
+ 18242 1
+ 2461 18335
= 18351 18352
+ 18280 1
+ 1378 8
= 18354 18355
all 18356
spec 23 64 2212
spec 18357 18232 18358
spec 18353 5 18359
subst 18244 18246 18223 18350 18360
= 18227 42
= 18226 1
+ 2746 17
+ 64 18364
* 18365 9719
+ 11438 127
+ 2461 18367
* 18368 9721
= 18369 1
+ 64 18216
+ 18371 18231
+ 2461 18235
+ 18373 1
+ 2461 18256
= 18374 18375
spec 18357 18216 18358
spec 18376 18231 18377
* 64 9719
* 18364 9719
+ 18379 18380
* 2461 9721
* 18367 9721
+ 18382 18383
= 18384 1
+ 18371 18380
+ 18373 18383
= 18387 18374
= 18383 1
+ 2746 18218
+ 18390 10777
+ 11438 18237
+ 18392 1
+ 11438 18270
= 18393 18394
spec 18327 18218 18328
spec 18395 10777 18396
* 2746 9719
+ 18398 10780
* 11438 9721
+ 18400 10781
= 18401 1
+ 18390 10780
+ 18392 10781
= 18404 18393
refl 18403
law 18406
subst 18405 10780 10777 10803 18407
+ 1 10781
= 18401 18409
= 18400 1
* 2746 51
* 2746 127
+ 18412 18413
* 11438 51
* 11438 142
+ 18415 18416
= 18417 1
+ 2746 18413
+ 11438 18416
= 18420 18263
= 18416 1
* 1378 127
* 1 18423
* 2780 142
* 5 18425
= 18426 59
spec 2785 127 2786
refl 18424
law 18429
subst 18427 18423 18217 18428 18430
* 11438 1
* 5 2783
= 18432 18433
spec 85 1378 2521
spec 18434 127 18435
subst 18422 18424 18218 18431 18436
refl 18419
law 18438
subst 18421 18413 18218 18437 18439
+ 1 18416
= 18417 18441
spec 53 2746 2212
refl 18414
law 18444
subst 18442 18412 2746 18443 18445
subst 18418 18419 18390 18440 18446
* 11438 246
+ 18415 18432
= 18448 18449
* 18322 8
* 18322 5
* 18322 1
+ 18452 18453
= 18451 18454
all 18455
spec 74 2746 2212
spec 18456 51 18457
spec 18450 127 18458
subst 18411 18414 18390 18447 18459
refl 18399
law 18461
subst 18410 18398 18390 18460 18462
subst 18402 18403 18391 18408 18463
* 18367 1
+ 18432 268
= 18465 18466
* 18323 1
+ 18453 59
= 18468 18469
all 18470
spec 80 2746 2212
spec 18471 17 18472
spec 18467 9719 18473
subst 18389 18399 18391 18464 18474
subst 18389 18391 18231 18397 18475
refl 18386
law 18477
subst 18388 18380 18231 18476 18478
+ 1 18383
= 18384 18480
= 18382 1
* 64 51
* 64 127
+ 18483 18484
* 2461 51
* 2461 142
+ 18486 18487
= 18488 1
+ 64 18484
+ 2461 18487
= 18491 18249
spec 2951 127 2952
refl 18490
law 18494
subst 18492 18484 18216 18493 18495
+ 1 18487
= 18488 18497
spec 53 64 2212
refl 18485
law 18500
subst 18498 18483 64 18499 18501
subst 18489 18490 18371 18496 18502
* 2461 246
+ 18486 2949
= 18504 18505
* 1378 8
* 1378 5
+ 18508 2779
= 18507 18509
all 18510
spec 74 64 2212
spec 18511 51 18512
spec 18506 127 18513
subst 18482 18485 18371 18503 18514
refl 18381
law 18516
subst 18481 18379 18371 18515 18517
subst 18385 18386 18372 18479 18518
* 18368 1
+ 2949 18465
= 18520 18521
* 18280 1
+ 2779 59
= 18523 18524
all 18525
spec 80 64 2212
spec 18526 18364 18527
spec 18522 9719 18528
subst 18370 18381 18372 18519 18529
subst 18370 18372 18233 18378 18530
* 18365 313
* 18368 591
= 18533 18520
refl 18532
law 18535
subst 18534 313 9719 9763 18536
* 1 591
= 18226 18538
= 18225 1
+ 64 2746
+ 18541 17
+ 2461 11438
+ 18543 1
+ 2461 18263
= 18544 18545
spec 18357 2746 18358
spec 18546 17 18547
= 18225 7328
= 18224 1
* 1 18273
* 5 25
+ 2461 59
= 18552 18553
spec 73 5 10062
spec 18554 1378 18555
= 18224 59
= 1238 1
= 1238 42
refl 475
law 18560
subst 18559 378 1378 2791 18561
subst 18558 18280 18273 18288 18562
refl 478
law 18564
subst 18557 475 18273 18563 18565
subst 18550 18551 18541 18556 18566
refl 479
law 18568
subst 18549 478 18541 18567 18569
subst 18540 18542 18365 18548 18570
refl 480
law 18572
subst 18539 479 18365 18571 18573
subst 18363 18532 18366 18537 18574
subst 18363 18366 18233 18531 18575
refl 481
law 18577
subst 18362 480 18233 18576 18578
subst 18229 18234 18223 18361 18579
subst 18228 481 18223 18580 18578
+ 18218 18273
+ 2746 18582
+ 18216 18583
+ 64 18584
+ 17 18585
+ 17 2780
+ 18237 18587
+ 11438 18588
+ 18235 18589
+ 2461 18590
+ 127 18591
= 18592 1
+ 17 18584
+ 64 18594
+ 127 18590
+ 2461 18596
= 18597 18249
= 18596 1
+ 17 18583
+ 18216 18600
+ 127 18589
+ 18235 18602
= 18603 18256
= 18602 1
+ 17 18582
+ 2746 18606
+ 127 18588
+ 11438 18608
= 18609 18263
= 18608 1
+ 18218 18274
+ 127 18587
+ 18237 18613
= 18614 18270
refl 18612
law 18616
subst 18615 18274 18219 18279 18617
+ 127 18270
+ 18237 128
= 18619 18620
spec 7851 18218 7852
spec 18621 18273 18622
subst 18611 18612 18220 18618 18623
refl 18607
law 18625
subst 18610 18606 18220 18624 18626
+ 127 18263
+ 11438 128
= 18628 18629
spec 7851 2746 7852
spec 18630 18582 18631
subst 18605 18607 18221 18627 18632
refl 18601
law 18634
subst 18604 18600 18221 18633 18635
+ 127 18256
+ 18235 128
= 18637 18638
spec 7851 18216 7852
spec 18639 18583 18640
subst 18599 18601 18222 18636 18641
refl 18595
law 18643
subst 18598 18594 18222 18642 18644
+ 127 18249
+ 2461 128
= 18646 18647
spec 7851 64 7852
spec 18648 18584 18649
subst 18593 18595 18223 18645 18650
= 18214 128
= 18213 1
+ 1 2467
+ 51 18654
* 18655 18273
+ 5 2514
+ 51 18657
* 18658 18587
= 18659 1
+ 18216 18390
+ 64 18661
+ 18273 18662
+ 18235 18392
+ 2461 18664
+ 18587 18665
= 18666 1
+ 18218 1378
+ 2746 18668
+ 18216 18669
+ 64 18670
+ 5 18671
+ 18237 2780
+ 11438 18673
+ 18235 18674
+ 2461 18675
+ 17 18676
= 18677 1
+ 5 18670
+ 64 18679
+ 17 18675
+ 2461 18681
= 18682 18249
= 18681 1
+ 5 18669
+ 18216 18685
+ 17 18674
+ 18235 18687
= 18688 18256
= 18687 1
+ 5 18668
+ 2746 18691
+ 17 18673
+ 11438 18693
= 18694 18263
+ 17 18270
+ 18237 25
= 18696 18697
spec 5343 18218 5344
spec 18698 1378 18699
refl 18692
law 18701
subst 18695 18691 18582 18700 18702
+ 17 18263
+ 11438 25
= 18704 18705
spec 5343 2746 5344
spec 18706 18668 18707
subst 18690 18692 18583 18703 18708
refl 18686
law 18710
subst 18689 18685 18583 18709 18711
+ 17 18256
+ 18235 25
= 18713 18714
spec 5343 18216 5344
spec 18715 18669 18716
subst 18684 18686 18584 18712 18717
refl 18680
law 18719
subst 18683 18679 18584 18718 18720
+ 17 18249
+ 2461 25
= 18722 18723
spec 5343 64 5344
spec 18724 18670 18725
subst 18678 18680 18585 18721 18726
+ 1378 18662
+ 5 18728
+ 2780 18665
+ 17 18730
= 18731 25
= 18730 1
+ 1378 18661
+ 64 18734
+ 2780 18664
+ 2461 18736
= 18737 18249
= 18736 1
+ 1378 18390
+ 18216 18740
+ 2780 18392
+ 18235 18742
= 18743 18256
= 18742 1
+ 1378 18218
+ 2746 18746
+ 2780 18237
+ 11438 18748
= 18749 18263
spec 18286 18218 18287
refl 18747
law 18752
subst 18750 18746 18668 18751 18753
+ 2780 18263
+ 11438 18285
= 18755 18756
+ 11222 8
+ 11222 1
+ 5 18759
= 18758 18760
all 18761
spec 34 1378 2212
spec 18762 2746 18763
spec 18757 18218 18764
subst 18745 18747 18669 18754 18765
refl 18741
law 18767
subst 18744 18740 18669 18766 18768
+ 2780 18256
+ 18235 18285
= 18770 18771
spec 18762 18216 18763
spec 18772 18390 18773
subst 18739 18741 18670 18769 18774
refl 18735
law 18776
subst 18738 18734 18670 18775 18777
+ 2780 18249
+ 2461 18285
= 18779 18780
spec 18762 64 18763
spec 18781 18661 18782
subst 18733 18735 18671 18778 18783
refl 18729
law 18785
subst 18732 18728 18671 18784 18786
+ 18587 1
+ 17 18285
= 18788 18789
spec 5438 1378 5439
spec 18790 18662 18791
subst 18667 18729 18672 18787 18792
subst 18667 18672 18585 18727 18793
* 51 18273
* 18654 18273
+ 18795 18796
* 51 18587
* 18657 18587
+ 18798 18799
= 18800 1
+ 18273 18796
+ 18587 18799
= 18803 18788
= 18799 1
+ 18216 18218
+ 18541 18806
+ 18235 18237
+ 18543 18808
= 18809 1
+ 2746 18806
+ 64 18811
+ 11438 18808
+ 2461 18813
= 18814 18249
+ 11438 18256
+ 18235 18263
= 18816 18817
+ 18322 1
+ 5 18819
= 18325 18820
all 18821
spec 34 2746 2212
spec 18822 18216 18823
spec 18818 18218 18824
refl 18812
law 18826
subst 18815 18811 18661 18825 18827
spec 18546 18806 18547
subst 18810 18812 18662 18828 18829
* 2467 18273
+ 18551 18831
* 5 18587
* 2514 18587
+ 18833 18834
= 18835 1
+ 18541 18831
+ 18543 18834
= 18838 18544
= 18834 1
* 2467 5
* 2467 1378
+ 18841 18842
* 2514 17
* 2514 2780
+ 18844 18845
= 18846 1
+ 18216 18842
+ 18235 18845
= 18849 18256
= 18845 1
* 1 4459
* 142 2780
* 5 18853
= 18854 59
= 18853 1
* 1237 142
= 18857 2526
refl 4446
law 18859
subst 18858 378 1378 2791 18860
= 1 18857
* 142 268
= 11500 18863
spec 2541 17 2542
spec 18864 127 18865
subst 18862 4446 4459 18866 18860
subst 18856 4446 18423 18861 18867
subst 18856 18423 18217 18428 18868
refl 18852
law 18870
subst 18855 4459 18217 18869 18871
spec 2520 1378 2522
subst 18851 18852 18218 18872 18873
refl 18848
law 18875
subst 18850 18842 18218 18874 18876
+ 1 18845
= 18846 18878
= 18844 1
* 1 163
* 5 161
= 18882 59
refl 18881
law 18884
subst 18883 163 2752 4362 18885
spec 2520 5 2522
subst 18880 18881 18216 18886 18887
refl 18843
law 18889
subst 18879 18841 18216 18888 18890
subst 18847 18848 18806 18877 18891
* 2514 25
+ 18844 2518
= 18893 18894
* 1368 8
* 1368 5
* 1368 1
+ 18897 18898
= 18896 18899
all 18900
spec 74 2467 2212
spec 18901 5 18902
spec 18895 1378 18903
subst 18840 18843 18806 18892 18904
refl 18837
law 18906
subst 18839 18831 18806 18905 18907
+ 1 18834
= 18835 18909
refl 18832
law 18911
subst 18910 18551 18541 18556 18912
subst 18836 18837 18807 18908 18913
* 18657 1
+ 59 2518
= 18915 18916
spec 79 2467 17712
spec 18917 18273 18918
subst 18805 18832 18807 18914 18919
subst 18805 18807 18662 18830 18920
refl 18802
law 18922
subst 18804 18796 18662 18921 18923
+ 1 18799
= 18800 18925
= 18798 1
* 51 1378
+ 5364 18928
* 51 2780
+ 2317 18930
= 18931 1
+ 5 18928
+ 17 18930
= 18934 25
spec 56 1378 2212
refl 18933
law 18937
subst 18935 18928 1378 18936 18938
+ 1 18930
= 18931 18940
refl 18929
law 18942
subst 18941 5364 5 5371 18943
subst 18932 18933 18273 18939 18944
* 51 25
+ 2317 55
= 18946 18947
spec 5387 5 5388
spec 18948 1378 18949
subst 18927 18929 18273 18945 18950
refl 18797
law 18952
subst 18926 18795 18273 18951 18953
subst 18801 18802 18663 18924 18954
* 18658 1
+ 55 18915
= 18956 18957
spec 4841 18654 4842
spec 18958 18273 18959
subst 18660 18797 18663 18955 18960
subst 18660 18663 18585 18794 18961
* 18655 475
* 18658 1238
= 18964 18956
refl 18963
law 18966
subst 18965 475 18273 18563 18967
* 1 1238
= 18213 18969
= 696 1
+ 18654 51
+ 18657 51
= 18973 1
+ 51 2467
+ 1 18975
spec 8278 2467 8280
+ 2467 51
+ 1 18978
+ 2514 51
+ 5 18980
= 18981 8
+ 2514 1
+ 1 2514
= 18983 18984
spec 15 2467 2212
spec 18985 51 18986
refl 18979
law 18988
subst 18982 18978 18975 18987 18989
+ 18657 1
+ 5 18983
= 18991 18992
spec 22 2467 8335
spec 18993 51 18994
subst 18974 18979 18976 18990 18995
subst 18974 18976 18655 18977 18996
s 18654
= 1 18973
+ 18654 0
s 19000
+ 18657 0
s 19002
= 19003 208
add0 18654
law 19005
refl 19001
law 19007
subst 19004 19000 18654 19006 19008
addS 18654 0
law 19010
subst 18974 19001 18998 19009 19011
refl 18972
law 19013
subst 18999 18972 18998 19012 19014
= 696 208
= 598 1
* 9719 1
* 9721 5
= 19019 1
+ 55 268
+ 5364 1145
= 19022 1
+ 1 268
+ 5 1145
= 19025 8
refl 19024
law 19027
subst 19026 268 2467 2530 19028
+ 1 1145
= 19022 19030
refl 19021
law 19032
subst 19031 55 1 2316 19033
subst 19023 19024 18654 19029 19034
spec 9741 1 9742
subst 19020 19021 18654 19035 19036
= 598 64
refl 318
law 19039
subst 19038 313 9719 9763 19040
subst 19017 19018 18654 19037 19041
refl 474
law 19043
subst 19016 318 18654 19042 19044
subst 18971 18998 18972 19015 19045
subst 18971 18972 18655 18997 19046
refl 476
law 19048
subst 18970 474 18655 19047 19049
subst 18653 18963 18656 18968 19050
subst 18653 18656 18585 18962 19051
refl 477
law 19053
subst 18652 476 18585 19052 19054
subst 18215 18586 18223 18651 19055
subst 18215 18223 481 18581 19056
gen 19057
gen 19058
gen 19059
gen 19060
mp 486 18212 19061
intro 19062
imp 453 17086
all 19064
imp 19065 89
all 19066
imp 19067 89
imp 219 19068
all 19069
spec 19069 1 2212
mp 107 19071 2391
intro 19072
imp 317 17086
all 19074
imp 19075 89
all 19076
imp 19077 89
imp 409 19078
imp 19069 19079
all 19080
imp 2259 464
all 19082
imp 19083 89
all 19084
imp 19085 89
imp 112 19086
ind 19069
s 12323
* 19089 1
* 333 0
s 19091
= 19090 19092
imp 19093 89
all 19094
imp 19095 89
imp 2259 19096
all 19097
spec 19084 0 2212
mp 19098 19099 2291
intro 19100
intro 19101
mp 19087 19088 19102
spec 2411 5 2412
mp 117 19104 2414
mp 409 19105 2212
mp 219 2212 19106
* 14513 17
s 19108
= 17096 19109
imp 19110 89
all 19111
imp 19112 89
imp 10674 19113
all 19114
imp 19115 89
all 19116
imp 19117 89
* 414 5
= 19119 17264
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
all 19124
* 544 5
= 19126 17275
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 1209 19133
imp 7516 19134
imp 15867 19135
imp 1944 19136
imp 2302 2665
imp 259 19138
all 19139
* 715 5
s 17300
= 19141 19142
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 409 19149
imp 10272 19150
imp 19140 19151
imp 6304 19152
all 19153
imp 393 11308
imp 259 19155
all 19156
* 10406 5
* 897 1
s 19159
= 19158 19160
imp 19161 89
all 19162
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 409 19167
imp 405 19168
imp 19157 19169
imp 6359 19170
all 19171
all 19172
spec 430 127 2212
spec 19173 17 19174
spec 19154 17 19175
spec 19137 5 19176
mp 389 19177 2212
mp 401 19178 2212
mp 3110 19179 7555
mp 1904 19180 2212
* 17374 17
s 19182
= 17400 19183
imp 19184 89
all 19185
imp 19186 89
imp 14286 19187
all 19188
imp 19189 89
all 19190
imp 19191 89
= 7 3550
imp 19193 89
all 19194
imp 19195 89
* 14988 1
* 16123 17
s 19198
= 19197 19199
imp 19200 89
all 19201
imp 19202 89
imp 19196 19203
all 19204
imp 19205 89
all 19206
imp 19207 89
* 142 19183
+ 19209 17
* 17374 19210
s 19211
= 17400 19212
imp 19213 89
all 19214
imp 19215 89
imp 14286 19216
all 19217
* 17 17264
+ 19219 1
spec 19206 19220 2212
* 10406 1
= 19222 5
imp 19223 89
all 19224
imp 19225 89
s 17476
* 17144 19227
* 127 19227
+ 19229 5
* 14513 19230
s 19231
= 1 19212
* 17374 1
s 19234
* 142 19235
+ 19236 1
* 17374 19237
s 19238
* 17376 19235
= 19239 19240
* 16123 1
s 19242
* 5 19243
+ 19244 1
* 16123 19245
s 19246
* 16123 5
s 19248
* 19249 19243
= 19247 19250
all 19251
spec 441 14513 2212
spec 19252 127 19253
spec 19241 5 19254
refl 19232
law 19256
subst 19233 19232 19228 19255 19257
imp 2578 89
* 17376 19183
= 17400 19260
imp 19261 89
all 19262
imp 19263 89
* 16123 394
s 19265
= 19222 19266
imp 19267 89
all 19268
imp 19269 89
* 19266 5
= 19222 19271
imp 19272 89
all 19273
imp 19274 89
imp 19270 19275
= 17333 17
imp 19277 89
all 19278
imp 19279 89
= 17333 69
imp 19281 89
all 19282
imp 19283 89
imp 19280 19284
all 19285
* 208 542
s 19287
spec 279 19288 2212
spec 19286 17144 19289
spec 19276 19227 19290
= 19197 19266
imp 19292 89
all 19293
imp 19294 89
imp 6321 19295
spec 19296 1 2212
spec 224 142 4918
spec 281 142 4912
mp 14286 19299 2212
mp 2241 19298 19300
mp 19259 19301 2212
mp 1246 19297 19302
mp 17404 19291 19303
mp 19264 2212 19304
intro 19305
* 16123 127
s 19307
* 19266 19308
= 19197 19309
imp 19310 89
all 19311
imp 19312 89
subst 770 1 142 2212 2854
* 3550 720
s 19315
* 19316 1
= 19317 5
imp 19318 89
all 19319
imp 19320 89
* 19227 17144
= 1 19260
* 17376 1
* 1 17376
= 19324 19325
spec 66 17144 2212
spec 19326 19227 19327
refl 19228
law 19329
subst 19323 19228 19322 19328 19330
* 593 549
s 19332
* 19333 1
= 19334 19183
imp 19335 89
all 19336
imp 19337 89
= 19317 19308
imp 19339 89
all 19340
imp 19341 89
* 19308 5
= 19317 19343
imp 19344 89
all 19345
imp 19346 89
imp 19342 19347
* 3783 902
s 19349
* 19350 1
= 19351 17
imp 19352 89
all 19353
imp 19354 89
= 19351 69
imp 19356 89
all 19357
imp 19358 89
imp 19355 19359
all 19360
* 591 542
s 19362
spec 279 19363 2212
spec 19361 19227 19364
spec 19348 17144 19365
* 19363 17
= 19367 19227
spec 19336 17 2212
mp 19368 19369 2212
intro 19370
mp 19338 19366 19371
subst 19321 19322 19228 19331 19372
subst 19313 142 1 19314 19373
mp 19264 2212 19374
intro 19375
mp 19259 19306 19376
intro 19377
dne 19378
subst 19226 19228 19232 19258 19379
intro 19380
gen 19381
mp 19218 19221 19382
intro 19383
mp 19208 2212 19384
intro 19385
gen 19386
mp 19122 2212 19387
intro 19388
dne 19389
mp 19192 2212 19390
intro 19391
gen 19392
mp 19125 19181 19393
intro 19394
dne 19395
mp 19118 2212 19396
intro 19397
gen 19398
mp 19067 19107 19399
intro 19400
dne 19401
intro 19402
intro 19403
gen 19404
mp 19081 19103 19405
mp 19070 19073 19406
intro 19407
intro 19408
gen 19409
gen 19410
mp 473 19063 19411
intro 19412
* 17 9539
+ 19414 5
* 127 19415
s 19416
= 19417 1
* 1 4457
+ 2648 2461
+ 19419 19420
+ 51 19421
s 378
* 19423 9539
= 1 19424
= 19424 1
+ 51 2461
+ 51 2648
* 19427 19428
+ 51 1378
* 19430 9573
= 19431 1
+ 19419 2461
+ 19428 19433
* 5 18217
+ 19435 1378
+ 9573 19436
= 19437 1
+ 2648 19433
+ 51 19439
+ 2752 19436
+ 51 19441
= 19442 246
+ 19435 1
+ 2752 19444
+ 2752 1
+ 19435 19446
= 19445 19447
+ 1373 8
+ 5 9577
= 19449 19450
all 19451
spec 34 2648 2212
spec 19452 19419 19453
spec 19448 2461 19454
refl 19440
law 19456
subst 19443 19439 19421 19455 19457
+ 9573 1
+ 51 19446
= 19459 19460
spec 4812 2648 4813
spec 19461 19433 19462
subst 19438 19440 19422 19458 19463
* 51 19428
* 2461 19428
+ 19465 19466
* 51 9573
* 1378 9573
+ 19468 19469
= 19470 1
+ 19428 19466
+ 9573 19469
= 19473 19459
= 19469 1
+ 2461 19419
+ 1378 1
+ 1 1378
= 19477 19478
spec 15 2461 2212
spec 19479 19419 19480
* 2461 2648
+ 18486 19482
* 1378 51
* 1378 2752
+ 19484 19485
= 19486 1
+ 2461 19482
+ 1378 19485
= 19489 19477
= 19485 1
* 1 1730
* 5 19492
* 17 4349
= 19494 1
* 64 1730
spec 2951 1730 2952
* 59 1730
* 69 2443
= 19499 2511
refl 19498
law 19501
subst 19500 59 64 2651 19502
= 1 19499
spec 84 1730 2963
subst 19504 19498 19493 19505 19502
subst 19495 19498 19496 19503 19506
subst 19495 19496 19419 19497 19507
* 17 2648
* 5 19509
* 17 4351
= 19511 70
= 4351 1
* 2648 17
spec 2755 17 2756
* 70 17
= 4360 2467
refl 19516
law 19518
subst 19517 70 2648 2761 19519
= 1 4360
spec 2768 17 2771
subst 19521 19516 19509 19522 19519
subst 19513 19516 19514 19520 19523
subst 19513 19514 19492 19515 19524
refl 19510
law 19526
subst 19512 19509 19492 19525 19527
spec 4462 2648 4463
subst 19491 19510 19493 19528 19529
subst 19491 19493 19419 19508 19530
refl 19488
law 19532
subst 19490 19482 19419 19531 19533
+ 1 19485
= 19486 19535
spec 53 2461 2212
refl 19483
law 19538
subst 19536 18486 2461 19537 19539
subst 19487 19488 19476 19534 19540
* 1378 246
+ 19484 2779
= 19542 19543
* 2780 8
+ 2781 2783
= 19545 19546
all 19547
spec 74 2461 2212
spec 19548 51 19549
spec 19544 2648 19550
subst 19475 19483 19476 19541 19551
subst 19475 19476 19433 19481 19552
refl 19472
law 19554
subst 19474 19466 19433 19553 19555
+ 1 19469
= 19470 19557
= 19468 1
* 51 2648
+ 1595 19560
* 51 2752
+ 1595 19562
= 19563 1
+ 51 19560
+ 51 19562
= 19566 246
spec 56 2648 2212
refl 19565
law 19569
subst 19567 19560 2648 19568 19570
+ 1 19562
= 19563 19572
refl 19561
law 19574
subst 19573 1595 51 4825 19575
subst 19564 19565 19428 19571 19576
spec 5383 2648 5389
subst 19559 19561 19428 19577 19578
refl 19467
law 19580
subst 19558 19465 19428 19579 19581
subst 19471 19472 19434 19556 19582
* 19430 1
+ 55 2779
= 19584 19585
spec 4841 2461 4842
spec 19586 19428 19587
subst 19432 19467 19434 19583 19588
subst 19432 19434 19422 19464 19589
* 19427 432
* 19430 9539
= 19592 19584
= 9539 1
+ 2648 51
+ 1 2752
= 19446 19596
spec 15 2648 2212
spec 19597 51 19598
s 2648
= 1 9576
= 9576 1
+ 2648 0
s 19603
= 9593 208
add0 2648
law 19606
refl 19604
law 19608
subst 19605 19603 2648 19607 19609
addS 2648 0
law 19611
subst 19602 19604 19600 19610 19612
refl 19595
law 19614
subst 19601 19595 19600 19613 19615
= 9539 208
refl 432
law 19618
subst 19617 70 2648 2761 19619
subst 19594 19600 19595 19616 19620
subst 19594 19595 19428 19599 19621
refl 19591
law 19623
subst 19593 432 19428 19622 19624
* 1 9539
= 19424 19626
= 19423 1
+ 2461 51
spec 19479 51 19480
s 2461
+ 1378 51
= 1 19632
= 19632 1
+ 2461 0
s 19635
+ 1378 0
s 19637
= 19638 208
add0 2461
law 19640
refl 19636
law 19642
subst 19639 19635 2461 19641 19643
addS 2461 0
law 19645
subst 19634 19636 19631 19644 19646
refl 19629
law 19648
subst 19633 19629 19631 19647 19649
= 19423 208
refl 437
law 19652
subst 19651 69 2461 2470 19653
subst 19628 19631 19629 19650 19654
subst 19628 19629 19427 19630 19655
refl 438
law 19657
subst 19627 437 19427 19656 19658
subst 19426 19591 19429 19625 19659
subst 19426 19429 19422 19590 19660
subst 19425 438 19422 19661 19658
+ 19421 51
+ 2752 1378
+ 19435 19664
+ 19665 51
= 19666 1
+ 51 19420
+ 19419 19668
+ 19435 246
+ 51 19444
= 19670 19671
* 17 18236
+ 19673 8
+ 19673 1
+ 5 19675
= 19674 19676
all 19677
spec 34 19419 2212
spec 19678 51 19679
spec 19672 19420 19680
+ 19420 51
+ 19419 19682
+ 19664 51
+ 19435 19684
= 19685 19444
= 19684 1
+ 2648 19427
+ 2752 246
= 19689 19460
spec 19452 51 19453
spec 19690 2461 19691
+ 2648 19629
+ 2752 19632
= 19694 19446
refl 19693
law 19696
subst 19695 19629 19427 19630 19697
+ 19664 1
+ 2752 19477
= 19699 19700
+ 1373 5
+ 19702 1
= 19703 19449
all 19704
spec 23 2648 2212
spec 19705 2461 19706
spec 19701 51 19707
subst 19687 19693 19688 19698 19708
subst 19687 19688 19668 19692 19709
refl 19683
law 19711
subst 19686 19682 19668 19710 19712
+ 19665 1
+ 19435 19699
= 19714 19715
+ 19673 5
+ 19717 1
= 19718 19674
all 19719
spec 23 19419 2212
spec 19720 19420 19721
spec 19716 51 19722
subst 19667 19683 19669 19713 19723
subst 19667 19669 19422 19681 19724
s 19421
= 1 19666
+ 19421 0
s 19728
+ 19665 0
s 19730
= 19731 208
add0 19421
law 19733
refl 19729
law 19735
subst 19732 19728 19421 19734 19736
addS 19421 0
law 19738
subst 19667 19729 19726 19737 19739
refl 19663
law 19741
subst 19727 19663 19726 19740 19742
= 19417 208
= 19416 1
+ 2990 5
+ 1 19746
* 17 19747
* 5 1378
+ 19749 17
+ 5 19750
* 127 19751
= 19752 1
* 17 19746
+ 70 19754
* 127 19750
+ 163 19756
= 19757 1
+ 2648 19754
+ 2752 19756
= 19760 19446
= 19756 1
* 17 2990
+ 19763 69
* 127 19749
+ 19765 378
= 19766 1
+ 19419 69
+ 19435 378
= 19769 19444
refl 19768
law 19771
subst 19770 69 2461 2470 19772
+ 1 378
= 19766 19774
= 19765 1
* 1 2944
* 5 4459
= 19778 59
refl 19777
law 19780
subst 19779 2944 4457 4476 19781
* 2648 2461
spec 2755 2461 2756
* 70 2461
* 163 1378
= 19786 2746
refl 19785
law 19788
subst 19787 70 2648 2761 19789
= 1 19786
spec 2768 2461 2771
subst 19791 19785 19763 19792 19789
subst 19776 19785 19783 19790 19793
subst 19776 19783 19777 19784 19794
subst 19776 19777 19419 19782 19795
refl 19764
law 19797
subst 19775 19763 19419 19796 19798
subst 19767 19768 19433 19773 19799
+ 19749 1
* 127 19801
+ 19765 268
= 19802 19803
spec 10799 2990 10800
spec 19804 5 19805
subst 19762 19764 19433 19800 19806
refl 19759
law 19808
subst 19761 19754 19433 19807 19809
+ 1 19756
= 19757 19811
refl 19755
law 19813
subst 19812 70 2648 2761 19814
subst 19758 19759 19439 19810 19815
spec 10799 1 10800
spec 17655 19746 19817
subst 19753 19755 19439 19816 19818
subst 19753 19439 19421 19455 19819
= 19416 268
= 19415 1
+ 19746 1
+ 19750 5
= 19824 1
+ 2990 13
+ 19749 8
+ 5 19801
= 19827 19828
+ 4312 8
+ 4312 1
+ 5 19831
= 19830 19832
all 19833
spec 34 2990 2212
spec 19834 1 19835
spec 19829 5 19836
+ 2990 8
+ 19749 18
= 19839 19801
refl 19838
law 19841
subst 19840 8 13 13784 19842
+ 19750 1
+ 19749 25
= 19844 19845
+ 4312 5
+ 19847 1
= 19848 19830
all 19849
spec 23 2990 2212
spec 19850 5 19851
spec 19846 1 19852
subst 19825 19838 19826 19843 19853
subst 19825 19826 19747 19837 19854
= 19415 13
= 19414 1
* 5 19428
* 17 9573
= 19859 1
+ 5 2990
spec 4653 2990 4654
* 5 2648
+ 10051 19863
* 17 2752
+ 10783 19865
= 19866 1
+ 5 19863
+ 17 19865
= 19869 25
= 19865 1
* 64 17
spec 2951 17 2952
* 59 17
* 69 127
= 19875 2467
refl 19874
law 19877
subst 19876 59 64 2651 19878
= 1 19875
spec 84 17 2963
subst 19880 19874 19863 19881 19878
subst 19871 19874 19872 19879 19882
subst 19871 19872 2990 19873 19883
refl 19868
law 19885
subst 19870 19863 2990 19884 19886
+ 1 19865
= 19866 19888
refl 19864
law 19890
subst 19889 10051 5 8866 19891
subst 19867 19868 19861 19887 19892
spec 17671 2648 17672
subst 19860 19864 19861 19893 19894
subst 19860 19861 19746 19862 19895
= 19414 70
refl 433
law 19898
subst 19897 432 19428 19622 19899
subst 19857 19858 19746 19896 19900
refl 434
law 19902
subst 19856 433 19746 19901 19903
subst 19822 19823 19747 19855 19904
refl 435
law 19906
subst 19821 434 19747 19905 19907
subst 19745 19748 19421 19820 19908
refl 436
law 19910
subst 19744 435 19421 19909 19911
subst 19418 19726 19663 19743 19912
subst 19418 19663 19422 19725 19913
subst 19418 19422 438 19662 19914
gen 19915
gen 19916
gen 19917
mp 442 19413 19918
intro 19919
* 800 5
* 19363 1
s 19922
= 19921 19923
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
= 58 394
imp 19931 89
all 19932
spec 15866 208 2212
spec 250 1 2212
mp 250 19934 19935
spec 7377 127 7379
+ 208 5
= 19938 17
spec 451 5 2212
+ 6 17
= 19941 1
+ 51 13
+ 183 5
= 1 19944
= 19944 1
+ 5326 5
= 19947 1
+ 51 18
= 19949 246
refl 4810
law 19951
subst 19950 8 13 13784 19952
spec 5351 1 5352
subst 19948 4810 19943 19953 19954
= 19944 13
refl 7
law 19957
subst 19956 6 4651 4674 19958
subst 19946 4809 19943 19955 19959
subst 19945 7 19943 19960 19958
+ 246 5
spec 4811 5 8285
= 19941 42
refl 19938
law 19965
subst 19964 208 246 8309 19966
subst 19942 19962 19943 19963 19967
subst 19942 19943 7 19961 19968
subst 19942 7 17 2212 19969
mp 19939 19940 19970
intro 19971
mp 453 19937 19972
mp 2677 19973 2212
mp 1209 19936 19974
* 3470 5
s 19334
= 19976 19977
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
* 800 1
* 799 799
* 799 19986
s 19987
= 19985 19988
imp 19989 89
all 19990
= 246 799
imp 19992 89
all 19993
imp 19994 89
spec 376 410 2212
= 246 598
imp 19997 89
all 19998
imp 19999 89
imp 259 20000
imp 6065 20001
spec 266 183 2212
spec 20002 394 20003
mp 6061 20004 15216
mp 6304 20005 2212
mp 19995 19996 20006
* 3516 5
s 19317
= 20008 20009
imp 20010 89
all 20011
imp 20012 89
imp 20013 89
all 20014
imp 20015 89
* 591 3469
* 9191 20017
+ 20018 5
* 3470 20019
= 20020 19977
imp 20021 89
all 20022
imp 20023 89
* 313 799
* 9538 20025
+ 20026 1
spec 20014 20027 2212
* 800 20027
* 19363 20026
s 20030
= 20029 20031
spec 20022 20026 2212
= 20020 1
* 800 20026
+ 20035 19985
* 3470 20018
+ 20037 19976
= 20038 1
+ 20035 19988
* 3469 3469
* 3469 20041
s 20042
+ 20037 20043
= 20044 1
* 543 20026
s 20046
+ 20035 20047
* 1524 20018
s 20049
+ 20037 20050
= 20051 1
+ 800 543
* 20053 20026
s 20054
+ 3470 1524
* 20056 20018
s 20057
* 1 20018
s 20059
= 20058 20060
= 1 19333
= 19333 1
+ 313 183
* 20064 542
s 20065
+ 591 313
* 20067 549
s 20068
= 20069 1
+ 799 543
s 20071
= 1 20056
+ 3470 1
+ 3469 1
s 20075
= 20074 20076
spec 11 799 2212
spec 20077 543 20078
refl 20053
law 20080
subst 20073 20053 20072 20079 20081
= 20069 208
* 20067 1
+ 601 318
= 20084 20085
+ 593 5
* 20087 1
+ 10770 59
= 20088 20089
all 20090
spec 80 313 2212
spec 20091 183 20092
spec 20086 542 20093
refl 20066
law 20095
subst 20083 20065 20071 20094 20096
subst 20070 20072 20053 20082 20097
s 12974
= 19333 20099
+ 313 17
s 20101
= 1 20067
addS 313 17
law 20104
refl 20064
law 20106
subst 20103 20064 20102 20105 20107
= 593 208
+ 591 127
= 1 20110
refl 20101
law 20112
subst 20111 20101 142 2212 20113
refl 591
law 20115
subst 20109 142 20101 20114 20116
subst 17799 20102 20064 20108 20117
refl 19363
law 20119
subst 20100 591 20064 20118 20120
subst 20063 20066 20053 20098 20121
subst 20062 19363 20053 20122 20120
refl 20055
law 20124
subst 20061 20053 19363 20123 20125
+ 20035 20046
s 20127
+ 20037 20049
s 20129
= 20130 208
= 1 20057
* 20056 1
* 3470 1
* 1524 1
+ 20134 20135
= 20133 20136
+ 3516 5
* 20138 1
* 3516 1
+ 20140 59
= 20139 20141
all 20142
spec 80 800 2212
spec 20143 543 20144
spec 20137 20026 20145
refl 20054
law 20147
subst 20132 20054 20127 20146 20148
refl 20128
law 20150
subst 20131 20127 20054 20149 20151
addS 20035 20046
law 20153
subst 20052 20128 20055 20152 20154
subst 20052 20055 20031 20126 20155
+ 20037 208
= 20044 20157
= 1 20049
= 20049 1
* 183 9538
* 542 20025
* 20161 20162
* 549 20017
* 1 20164
= 20165 20042
* 313 9191
= 1 20167
= 20167 1
* 313 12335
* 591 9182
= 20171 601
refl 20170
law 20173
subst 20172 12335 542 2212 20174
+ 19749 2752
+ 2461 20176
+ 5 20177
= 1 20171
= 20171 1
+ 5 2461
* 9719 20181
* 9721 10777
= 20183 1
+ 20181 20176
+ 10777 1
+ 17 19477
= 20186 20187
spec 5438 2461 5439
spec 20188 20176 20189
* 51 20181
* 127 20181
+ 20191 20192
* 51 10777
* 142 10777
+ 20194 20195
= 20196 1
+ 20181 20192
+ 10777 20195
= 20199 20186
= 20195 1
+ 2752 19749
spec 9579 19749 9580
* 127 2461
+ 163 20204
* 142 1378
+ 161 20206
= 20207 1
+ 2752 20204
+ 1373 20206
= 20210 9577
= 20206 1
* 5 378
= 4316 70
refl 20213
law 20215
subst 20214 378 1378 2791 20216
* 2752 17
spec 4357 17 4358
* 163 17
* 161 127
= 20221 2467
refl 20220
law 20223
subst 20222 163 2752 4362 20224
= 1 20221
spec 4368 17 4369
subst 20226 20220 20204 20227 20224
subst 20212 20220 20218 20225 20228
subst 20212 20218 20213 20219 20229
subst 20212 20213 19749 20217 20230
refl 20209
law 20232
subst 20211 20204 19749 20231 20233
+ 1 20206
= 20207 20235
refl 20205
law 20237
subst 20236 163 2752 4362 20238
subst 20208 20209 20202 20234 20239
* 142 25
+ 161 1147
= 20241 20242
* 394 8
+ 1112 1114
= 20244 20245
all 20246
spec 74 127 2212
spec 20247 5 20248
spec 20243 2461 20249
subst 20201 20205 20202 20240 20250
subst 20201 20202 20176 20203 20251
refl 20198
law 20253
subst 20200 20192 20176 20252 20254
+ 1 20195
= 20196 20256
= 20194 1
* 51 2461
+ 5364 20259
+ 2317 18928
= 20261 1
+ 5 20259
+ 17 18928
= 20264 25
spec 56 2461 2212
refl 20263
law 20267
subst 20265 20259 2461 20266 20268
+ 1 18928
= 20261 20270
refl 20260
law 20272
subst 20271 5364 5 5371 20273
subst 20262 20263 20181 20269 20274
spec 18948 2461 18949
subst 20258 20260 20181 20275 20276
refl 20193
law 20278
subst 20257 20191 20181 20277 20279
subst 20197 20198 20185 20255 20280
spec 9741 20181 9742
subst 20184 20193 20185 20281 20282
subst 20184 20185 20178 20190 20283
* 9719 12335
* 9721 9182
= 20286 9739
= 9182 1
* 5326 5
= 10810 1
+ 5364 69
= 10813 1
+ 5 69
= 10816 25
refl 20293
law 20295
subst 20294 69 2461 2470 20296
= 10813 19774
refl 20291
law 20299
subst 20298 5364 5 5371 20300
subst 20292 20293 20181 20297 20301
= 19018 19021
spec 4841 17 4842
spec 20303 5 20304
subst 20290 20291 20181 20302 20305
= 9182 2648
spec 7329 51 7330
= 1 9746
= 9746 1
= 9751 208
refl 4663
law 20312
subst 20311 4662 17 7211 20313
addS 17 0
law 20315
subst 20310 4663 183 20314 20316
refl 4634
law 20318
subst 20309 4634 183 20317 20319
subst 8237 4634 5326 20308 20320
refl 12335
law 20322
subst 20307 183 5326 20321 20323
subst 20288 20289 20181 20306 20324
refl 20285
law 20326
subst 20287 12335 20181 20325 20327
* 1 9182
= 20171 20329
subst 20330 313 9719 9763 20174
subst 20180 20285 20182 20328 20331
subst 20180 20182 20178 20284 20332
subst 20179 20170 20178 20333 20174
* 5326 9716
+ 17 1373
* 9719 20336
= 20337 1
+ 2461 19749
+ 9716 20339
+ 1378 4312
+ 20336 20341
= 20342 1
+ 2752 20339
+ 5 20344
+ 1373 20341
+ 17 20346
= 20347 25
= 20346 1
+ 2461 20202
+ 1373 4312
+ 1378 20351
= 20352 19477
refl 20350
law 20354
subst 20353 20202 20176 20203 20355
+ 1373 19477
+ 1378 9577
= 20357 20358
+ 4283 8
+ 4283 1
+ 5 20361
= 20360 20362
all 20363
spec 34 2752 2212
spec 20364 2461 20365
spec 20359 19749 20366
subst 20349 20350 20177 20356 20367
refl 20345
law 20369
subst 20348 20344 20177 20368 20370
+ 20336 1
+ 17 9577
= 20372 20373
spec 5438 2752 5439
spec 20374 20339 20375
subst 20343 20345 20178 20371 20376
* 51 9716
* 17 9716
+ 20378 20379
* 51 20336
* 127 20336
+ 20381 20382
= 20383 1
+ 9716 20379
+ 20336 20382
= 20386 20372
= 20382 1
+ 69 19865
* 127 1373
+ 378 20390
= 20391 1
+ 2461 19865
+ 1378 20390
= 20394 19477
= 20390 1
* 2461 127
spec 4462 127 4463
= 4309 2526
refl 19875
law 20400
subst 20399 69 2461 2470 20401
= 1 4309
spec 4471 127 4472
subst 20403 19875 19865 20404 20401
subst 20396 19875 20397 20402 20405
subst 20396 20397 19749 20398 20406
refl 20393
law 20408
subst 20395 19865 19749 20407 20409
+ 1 20390
= 20391 20411
refl 20389
law 20413
subst 20412 69 2461 2470 20414
subst 20392 20393 20339 20410 20415
* 127 25
+ 378 268
= 20417 20418
spec 10799 5 10800
spec 20419 2752 20420
subst 20388 20389 20339 20416 20421
refl 20385
law 20423
subst 20387 20379 20339 20422 20424
+ 1 20382
= 20383 20426
= 20381 1
+ 5364 19562
* 51 1373
+ 2317 20430
= 20431 1
+ 5 19562
+ 17 20430
= 20434 25
spec 56 2752 2212
refl 20433
law 20437
subst 20435 19562 2752 20436 20438
+ 1 20430
= 20431 20440
refl 20429
law 20442
subst 20441 5364 5 5371 20443
subst 20432 20433 9716 20439 20444
spec 18948 2752 18949
subst 20428 20429 9716 20445 20446
refl 20380
law 20448
subst 20427 20378 9716 20447 20449
subst 20384 20385 20340 20425 20450
spec 20303 9716 20304
subst 20338 20380 20340 20451 20452
subst 20338 20340 20178 20377 20453
* 5326 9538
* 9719 9191
= 20456 19018
refl 20455
law 20458
subst 20457 9538 9716 9767 20459
* 1 9191
= 20167 20461
refl 20161
law 20463
subst 20462 183 5326 20321 20464
subst 20169 20455 20335 20460 20465
subst 20169 20335 20178 20454 20466
subst 20169 20178 20170 20334 20467
subst 20169 20170 799 20175 20468
subst 20168 20161 799 20469 20464
* 3469 1
= 20471 20042
= 1 20164
= 20164 1
* 542 313
* 20475 799
* 549 591
* 20477 3469
* 1 3469
= 20478 20479
spec 12975 313 12976
refl 20476
law 20482
subst 20480 20475 799 20481 20483
= 1 20478
* 20477 1
* 549 601
= 20486 20487
spec 13002 313 13003
spec 20488 799 20489
subst 20485 20476 20162 20490 20483
subst 20474 20476 19986 20484 20491
refl 20162
law 20493
subst 20473 20162 19986 20492 20494
refl 19987
law 20496
subst 20472 19986 20162 20495 20497
subst 20166 799 20161 20470 20498
* 9191 1
* 1524 20500
* 20167 6336
= 20501 20502
* 10492 59
* 598 6395
= 20504 20505
all 20506
* 8701 59
* 15262 70
= 20508 20509
all 20510
all 20511
spec 384 183 2212
spec 20512 542 20513
spec 20507 9538 20514
spec 20503 20025 20515
subst 20160 20163 19987 20499 20516
refl 20046
law 20518
subst 20159 20046 19987 20517 20519
refl 20040
law 20521
subst 20158 19987 20046 20520 20522
subst 20045 20048 20031 20156 20523
+ 20037 1
= 20038 20525
refl 20036
law 20527
subst 20526 19985 19988 2212 20528
subst 20039 20040 20031 20524 20529
+ 20018 1
* 3470 20531
+ 20037 20134
= 20532 20533
* 3516 8
+ 20008 20140
= 20535 20536
all 20537
spec 74 800 2212
spec 20538 20026 20539
spec 20534 1 20540
subst 20034 20036 20031 20530 20541
mp 20032 20033 20542
intro 20543
mp 20024 20028 20544
intro 20545
mp 20016 2212 20546
intro 20547
gen 20548
mp 19991 20007 20549
intro 20550
dne 20551
mp 19984 2212 20552
intro 20553
gen 20554
mp 19933 19975 20555
intro 20556
dne 20557
mp 19930 2212 20558
intro 20559
gen 20560
mp 408 2212 20561
intro 20562
dne 20563
intro 20564
intro 20565
intro 20566
intro 20567
gen 20568
gen 20569
gen 20570
gen 20571
mp 431 19920 20572
intro 20573
* 1237 69
= 20575 1
* 127 83
* 142 2925
= 20578 1
* 127 2950
* 161 163
= 1 20581
spec 4368 70 4369
refl 380
law 20584
subst 20582 380 20580 20583 20585
= 20578 1147
= 2925 1
* 17 163
= 1 20589
= 20589 1
= 20589 70
refl 2950
law 20593
subst 20592 70 2648 2761 20594
subst 20591 19863 2990 19884 20595
subst 20590 2950 2990 20596 20594
* 17 64
= 20204 1
= 20213 59
refl 2930
law 20601
subst 20600 69 2461 2470 20602
* 2648 5
spec 2755 5 2756
* 70 5
= 20220 2648
refl 20606
law 20608
subst 20607 70 2648 2761 20609
= 1 20220
spec 2768 5 2771
subst 20611 20606 20598 20612 20609
subst 20599 20606 20604 20610 20613
subst 20599 20604 2930 20605 20614
subst 20599 2930 2990 20603 20615
subst 2926 59 64 2651 2928
subst 20588 20598 2990 20616 20617
subst 20588 2990 2950 20597 20618
refl 20577
law 20620
subst 20587 83 2950 20619 20621
subst 20579 20580 380 20586 20622
spec 18864 59 18865
subst 20576 20577 380 20623 20624
gen 20625
gen 20626
gen 20627
gen 20628
mp 385 20574 20629
intro 20630
* 17 1730
s 20632
= 12338 20633
imp 20634 89
all 20635
imp 20636 89
s 59
* 6 20638
= 20639 371
spec 20635 20638 2212
s 64
* 208 20642
* 1 2456
s 20644
= 20643 20645
* 6 5
s 20647
* 9938 20648
= 20649 1
+ 2456 20644
+ 2456 20651
+ 2456 20652
+ 1 20653
+ 1 20654
+ 1 20655
+ 51 20656
+ 51 20657
* 208 9142
s 20659
* 6 1609
s 20661
= 1 20662
= 20662 1
+ 20657 51
+ 369 370
+ 369 20666
+ 369 20667
+ 5 20668
+ 5 20669
+ 5 20670
+ 51 20671
+ 20672 51
= 20673 1
+ 20656 51
+ 51 20675
+ 20671 51
+ 51 20677
= 20678 246
= 20677 1
+ 51 20655
+ 1 20681
spec 8278 20655 8280
+ 20655 51
+ 1 20684
+ 20670 51
+ 5 20686
= 20687 8
= 20686 1
+ 51 20654
+ 1 20690
spec 8278 20654 8280
+ 20654 51
+ 1 20693
+ 20669 51
+ 5 20695
= 20696 8
= 20695 1
+ 51 20653
+ 1 20699
spec 8278 20653 8280
+ 20653 51
+ 1 20702
+ 20668 51
+ 5 20704
= 20705 8
= 20704 1
+ 51 20652
+ 2456 20708
+ 369 246
= 20710 10144
spec 10135 51 10136
spec 20711 20652 20712
+ 20652 51
+ 2456 20714
+ 20667 51
+ 369 20716
= 20717 1615
= 20716 1
+ 51 20651
+ 2456 20720
spec 20711 20651 20712
+ 20651 51
+ 2456 20723
+ 20666 51
+ 369 20725
= 20726 1615
= 20725 1
+ 51 20644
+ 2456 20729
spec 20711 20644 20712
+ 20644 51
+ 2456 20732
+ 370 51
+ 369 20734
= 20735 1615
+ 370 1
+ 1 370
= 20737 20738
spec 15 20644 2212
spec 20739 51 20740
refl 20733
law 20742
subst 20736 20732 20729 20741 20743
+ 20666 1
+ 369 20737
= 20745 20746
+ 1730 5
+ 20748 1
= 20749 10132
all 20750
spec 23 2456 2212
spec 20751 20644 20752
spec 20747 51 20753
subst 20728 20733 20730 20744 20754
subst 20728 20730 20720 20731 20755
refl 20724
law 20757
subst 20727 20723 20720 20756 20758
+ 20667 1
+ 369 20745
= 20760 20761
spec 20751 20651 20752
spec 20762 51 20763
subst 20719 20724 20721 20759 20764
subst 20719 20721 20708 20722 20765
refl 20715
law 20767
subst 20718 20714 20708 20766 20768
+ 20668 1
+ 369 20760
= 20770 20771
spec 20751 20652 20752
spec 20772 51 20773
subst 20707 20715 20709 20769 20774
subst 20707 20709 20699 20713 20775
refl 20703
law 20777
subst 20706 20702 20699 20776 20778
+ 20669 1
+ 5 20770
= 20780 20781
spec 22 20653 8335
spec 20782 51 20783
subst 20698 20703 20700 20779 20784
subst 20698 20700 20690 20701 20785
refl 20694
law 20787
subst 20697 20693 20690 20786 20788
+ 20670 1
+ 5 20780
= 20790 20791
spec 22 20654 8335
spec 20792 51 20793
subst 20689 20694 20691 20789 20794
subst 20689 20691 20681 20692 20795
refl 20685
law 20797
subst 20688 20684 20681 20796 20798
+ 20671 1
+ 5 20790
= 20800 20801
spec 22 20655 8335
spec 20802 51 20803
subst 20680 20685 20682 20799 20804
subst 20680 20682 20657 20683 20805
refl 20676
law 20807
subst 20679 20675 20657 20806 20808
+ 20672 1
+ 51 20800
= 20810 20811
spec 4812 20656 4813
spec 20812 51 20813
subst 20674 20676 20658 20809 20814
s 20657
= 1 20673
+ 20657 0
s 20818
+ 20672 0
s 20820
= 20821 208
add0 20657
law 20823
refl 20819
law 20825
subst 20822 20818 20657 20824 20826
addS 20657 0
law 20828
subst 20674 20819 20816 20827 20829
refl 20665
law 20831
subst 20817 20665 20816 20830 20832
= 20662 208
= 20661 1
* 246 10034
+ 5 369
+ 5 20837
+ 51 20838
* 4651 20839
= 20840 1
+ 1 20652
+ 10034 20842
+ 5 20667
+ 20839 20844
= 20845 1
+ 10033 20842
+ 51 20847
+ 20838 20844
+ 51 20849
= 20850 246
= 20849 1
+ 10032 20842
+ 1 20853
+ 20837 20844
+ 5 20855
= 20856 8
= 20855 1
+ 2456 20842
+ 1 20859
+ 369 20844
+ 5 20861
= 20862 8
spec 10131 20652 10137
refl 20860
law 20865
subst 20863 20859 20654 20864 20866
+ 20837 1
= 20868 10130
spec 22 2456 8335
spec 20869 20842 20870
subst 20858 20860 20655 20867 20871
refl 20854
law 20873
subst 20857 20853 20655 20872 20874
+ 20838 1
+ 5 20868
= 20876 20877
spec 22 10032 8335
spec 20878 20842 20879
subst 20852 20854 20656 20875 20880
refl 20848
law 20882
subst 20851 20847 20656 20881 20883
+ 20839 1
+ 51 20876
= 20885 20886
spec 4812 10033 4813
spec 20887 20842 20888
subst 20846 20848 20657 20884 20889
* 51 10034
* 1 10034
+ 20891 20892
* 51 20839
* 5 20839
+ 20894 20895
= 20896 1
+ 10034 20892
+ 20839 20895
= 20899 20885
= 20895 1
* 1 10033
+ 52 20902
* 5 20838
+ 10051 20904
= 20905 1
+ 1 20902
+ 5 20904
= 20908 8
= 20904 1
* 1 10032
+ 2456 20911
* 5 20837
+ 369 20913
= 20914 1615
* 5 8
+ 369 59
= 20916 20917
spec 73 1 10062
spec 20918 2456 20919
refl 20912
law 20921
subst 20915 20911 20651 20920 20922
spec 20918 10032 20919
subst 20910 20912 20652 20923 20924
refl 20907
law 20926
subst 20909 20902 20652 20925 20927
+ 1 20904
= 20905 20929
refl 20903
law 20931
subst 20930 52 1 10055 20932
subst 20906 20907 20842 20928 20933
spec 10061 10033 10063
subst 20901 20903 20842 20934 20935
refl 20898
law 20937
subst 20900 20892 20842 20936 20938
+ 1 20895
= 20896 20940
= 20894 1
* 51 10033
+ 1595 20943
* 51 20838
+ 1595 20945
= 20946 1
+ 51 20943
+ 51 20945
= 20949 246
= 20945 1
* 51 10032
+ 55 20952
* 51 20837
+ 5364 20954
= 20955 1
+ 1 20952
+ 5 20954
= 20958 8
= 20954 1
* 51 2456
+ 55 20961
* 51 369
+ 5364 20963
= 20964 1
+ 1 20961
+ 5 20963
= 20967 8
spec 56 2456 2212
refl 20966
law 20970
subst 20968 20961 2456 20969 20971
+ 1 20963
= 20964 20973
refl 20962
law 20975
subst 20974 55 1 2316 20976
subst 20965 20966 10032 20972 20977
spec 5387 1 5388
spec 5386 2456 20979
subst 20960 20962 10032 20978 20980
refl 20957
law 20982
subst 20959 20952 10032 20981 20983
+ 1 20954
= 20955 20985
refl 20953
law 20987
subst 20986 55 1 2316 20988
subst 20956 20957 10033 20984 20989
spec 5386 10032 20979
subst 20951 20953 10033 20990 20991
refl 20948
law 20993
subst 20950 20943 10033 20992 20994
+ 1 20945
= 20946 20996
refl 20944
law 20998
subst 20997 1595 51 4825 20999
subst 20947 20948 10034 20995 21000
spec 5383 10033 5389
subst 20942 20944 10034 21001 21002
refl 20893
law 21004
subst 20941 20891 10034 21003 21005
subst 20897 20898 20843 20939 21006
spec 4840 10034 10089
subst 20841 20893 20843 21007 21008
subst 20841 20843 20657 20890 21009
* 246 9142
* 4651 1609
= 21012 4838
refl 21011
law 21014
subst 21013 9142 10034 10105 21015
* 1 1609
= 20661 21017
refl 20659
law 21019
subst 21018 208 246 8309 21020
subst 20835 21011 20836 21016 21021
subst 20835 20836 20657 21010 21022
refl 20660
law 21024
subst 20834 20659 20657 21023 21025
subst 20664 20816 20665 20833 21026
subst 20664 20665 20658 20815 21027
subst 20663 20660 20658 21028 21025
+ 51 10032
* 4807 21030
+ 51 4651
+ 51 20837
* 21032 21033
= 21034 1
+ 1 20842
+ 51 21036
+ 21030 21037
+ 5 20844
+ 51 21039
+ 21033 21040
= 21041 1
+ 10032 21037
+ 51 21043
+ 20837 21040
+ 51 21045
= 21046 246
= 21045 1
+ 2456 21037
+ 1 21049
+ 369 21040
+ 5 21051
= 21052 8
= 21051 1
+ 2456 21036
+ 51 21055
+ 369 21039
+ 51 21057
= 21058 246
= 21057 1
spec 10131 20842 10137
subst 21060 20860 20655 20867 21061
refl 21056
law 21063
subst 21059 21055 20655 21062 21064
spec 20711 21036 20712
subst 21054 21056 20681 21065 21066
refl 21050
law 21068
subst 21053 21049 20681 21067 21069
spec 20869 21037 20870
subst 21048 21050 20682 21070 21071
subst 21048 20682 20657 20683 21072
refl 21044
law 21074
subst 21047 21043 20657 21073 21075
+ 21033 1
+ 51 20868
= 21077 21078
spec 4812 10032 4813
spec 21079 21037 21080
subst 21042 21044 20658 21076 21081
* 51 21030
* 246 21030
+ 21083 21084
* 51 21033
* 4651 21033
+ 21086 21087
= 21088 1
+ 21030 21084
+ 21033 21087
= 21091 21077
= 21087 1
+ 1 20651
+ 21030 21094
+ 5 20666
+ 21033 21096
= 21097 1
+ 10032 21094
+ 51 21099
+ 20837 21096
+ 51 21101
= 21102 246
= 21101 1
+ 2456 21094
+ 1 21105
+ 369 21096
+ 5 21107
= 21108 8
spec 10131 20651 10137
refl 21106
law 21111
subst 21109 21105 20842 21110 21112
spec 20869 21094 20870
subst 21104 21106 21036 21113 21114
refl 21100
law 21116
subst 21103 21099 21036 21115 21117
spec 21079 21094 21080
subst 21098 21100 21037 21118 21119
* 1 21030
+ 21083 21121
* 5 21033
+ 21086 21123
= 21124 1
+ 21030 21121
+ 21033 21123
= 21127 21077
= 21123 1
+ 52 20911
+ 10051 20913
= 21131 1
+ 1 20911
+ 5 20913
= 21134 8
refl 21133
law 21136
subst 21135 20911 20651 20920 21137
+ 1 20913
= 21131 21139
refl 21130
law 21141
subst 21140 52 1 10055 21142
subst 21132 21133 21094 21138 21143
spec 10061 10032 10063
subst 21129 21130 21094 21144 21145
refl 21126
law 21147
subst 21128 21121 21094 21146 21148
+ 1 21123
= 21124 21150
= 21086 1
+ 1595 20952
+ 1595 20954
= 21154 1
+ 51 20952
+ 51 20954
= 21157 246
refl 21156
law 21159
subst 21158 20952 10032 20981 21160
= 21154 20985
refl 21153
law 21163
subst 21162 1595 51 4825 21164
subst 21155 21156 21030 21161 21165
spec 5383 10032 5389
subst 21152 21153 21030 21166 21167
refl 21122
law 21169
subst 21151 21083 21030 21168 21170
subst 21125 21126 21095 21149 21171
spec 4840 21030 10089
subst 21093 21122 21095 21172 21173
subst 21093 21095 21037 21120 21174
refl 21090
law 21176
subst 21092 21084 21037 21175 21177
+ 1 21087
= 21088 21179
refl 21085
law 21181
subst 21180 21083 21030 21168 21182
subst 21089 21090 21038 21178 21183
* 21032 1
+ 55 4838
= 21185 21186
spec 4841 246 4842
spec 21187 21030 21188
subst 21035 21085 21038 21184 21189
subst 21035 21038 20658 21082 21190
* 208 1
s 21192
* 4807 21193
* 21032 20648
= 21195 21185
= 20648 1
+ 10032 51
+ 20837 51
= 21199 1
+ 1 10107
spec 8278 2456 8280
+ 1 10152
+ 5 10154
= 21204 8
refl 21203
law 21206
subst 21205 10152 10107 10153 21207
spec 20869 51 20870
subst 21200 21203 21201 21208 21209
subst 21200 21201 21030 21202 21210
s 10032
= 1 21199
+ 10032 0
s 21214
+ 20837 0
s 21216
= 21217 208
add0 10032
law 21219
refl 21215
law 21221
subst 21218 21214 10032 21220 21222
addS 10032 0
law 21224
subst 21200 21215 21212 21223 21225
refl 21198
law 21227
subst 21213 21198 21212 21226 21228
= 20648 208
= 20647 1
* 246 1
* 4651 5
= 21233 1
+ 55 2456
+ 5364 369
= 21236 10053
refl 21235
law 21238
subst 21237 55 1 2316 21239
spec 4840 1 10089
subst 21234 21235 10032 21240 21241
= 20647 64
refl 21192
law 21244
subst 21243 208 246 8309 21245
subst 21231 21232 10032 21242 21246
refl 21193
law 21248
subst 21230 21192 10032 21247 21249
subst 21197 21212 21198 21229 21250
subst 21197 21198 21030 21211 21251
refl 21194
law 21253
subst 21196 21193 21030 21252 21254
* 1 20648
= 20649 21256
s 208
= 9938 1
+ 246 51
+ 4651 51
= 21261 1
+ 51 4816
+ 51 4649
= 21264 246
refl 21263
law 21266
subst 21265 4816 246 8293 21267
spec 4811 51 8285
subst 21262 21263 4807 21268 21269
s 246
= 1 21261
+ 246 0
s 21273
+ 4651 0
s 21275
= 21276 208
add0 246
law 21278
refl 21274
law 21280
subst 21277 21273 246 21279 21281
addS 246 0
law 21283
subst 21262 21274 21271 21282 21284
refl 21260
law 21286
subst 21272 21260 21271 21285 21287
= 9938 208
refl 21258
law 21290
subst 21289 208 246 8309 21291
subst 21259 21271 21260 21288 21292
subst 21259 21260 4807 21270 21293
* 21258 21193
refl 21295
law 21296
subst 21257 21258 4807 21294 21297
subst 20650 21194 21031 21255 21298
subst 20650 21031 20658 21191 21299
subst 20650 20658 20660 21029 21300
subst 20646 208 5 14259 21301
mp 20640 20641 21302
intro 21303
mp 20637 2212 21304
intro 21305
gen 21306
mp 211 4545 21307
intro 21308
dne 21309
intro 21310
gen 21311
mp 377 20631 21312
intro 21313
spec 213 1 2212
mp 207 21315 12588
intro 21316
gen 21317
mp 368 21314 21318
intro 21319
imp 346 89
all 21321
= 16354 17
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
imp 646 21327
imp 21328 89
imp 21329 89
all 21330
imp 21331 89
* 208 5
spec 330 21333 2212
spec 21332 17 21334
imp 654 89
all 21336
imp 21337 89
spec 21336 1 2212
imp 16361 654
* 411 1
+ 21341 5
= 21342 542
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
imp 863 21347
imp 21348 89
imp 21349 872
all 21350
= 339 549
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
imp 337 21356
imp 21357 89
= 549 348
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
imp 337 21363
imp 21364 89
imp 21358 21365
all 21366
all 21367
spec 359 127 2212
spec 21368 17 21369
spec 21351 5 21370
spec 21340 1 21371
mp 346 21372 2212
mp 355 21339 21373
intro 21374
mp 21338 2212 21375
intro 21376
gen 21377
mp 21322 21335 21378
intro 21379
dne 21380
gen 21381
gen 21382
gen 21383
mp 366 21320 21384
intro 21385
mp 345 2212 16480
intro 21387
dne 21388
mp 337 2212 21389
mp 343 2212 2212
intro 21391
intro 21392
mp 345 2212 21393
intro 21394
dne 21395
spec 494 1 2212
= 1 16493
subst 21398 339 142 2212 16501
subst 6593 339 348 16502 21399
mp 349 21397 21400
intro 21401
mp 496 2212 21402
intro 21403
gen 21404
mp 342 21396 21405
intro 21406
dne 21407
mp 352 21390 21408
intro 21409
intro 21410
gen 21411
gen 21412
gen 21413
gen 21414
mp 360 21386 21415
intro 21416
= 319 183
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
imp 317 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
imp 329 21427
all 21428
= 14260 0
imp 21430 89
all 21431
imp 21432 89
imp 21433 89
imp 2236 21434
imp 21435 89
imp 21436 89
all 21437
imp 21438 89
ind 329
+ 58 0
= 21441 0
imp 21442 89
all 21443
imp 21444 89
imp 21445 89
imp 250 21446
imp 21447 89
spec 21437 0 2212
mp 250 2212 19935
* 208 0
+ 21451 0
= 21452 0
spec 21443 0 2212
* 6 0
+ 21455 0
= 21456 1
mul0 208
law 21458
add0 21451
law 21460
subst 21457 21451 0 21459 21461
mp 21453 21454 21462
intro 21463
mp 21445 21450 21464
intro 21465
mp 21448 21449 21466
intro 21467
mp 21439 21440 21468
+ 601 5
= 21470 313
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
imp 10674 21475
imp 21476 89
imp 21477 89
all 21478
imp 21479 89
mp 323 2212 2212
intro 21481
intro 21482
mp 325 2212 21483
intro 21484
dne 21485
+ 10770 5
= 21487 591
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
imp 14286 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
= 6 313
imp 21498 89
= 9872 591
imp 21500 89
all 21501
imp 21502 89
+ 601 183
= 21504 313
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
imp 21503 21509
imp 21510 89
spec 21495 6 2212
imp 4650 89
imp 21513 9968
imp 2277 21514
spec 225 6 2212
spec 21515 313 21516
mp 15765 21517 2212
mp 21499 21518 2212
mp 21503 2212 21519
+ 318 6
= 21521 183
spec 21506 1 2212
+ 598 183
= 21524 1
s 319
s 16523
= 21527 208
refl 21526
law 21529
subst 21528 319 17 2212 21530
addS 318 5
law 21532
subst 21525 21526 183 21531 21533
mp 21522 21523 21534
intro 21535
mp 21508 21520 21536
intro 21537
mp 21511 21512 21538
intro 21539
mp 21497 2212 21540
intro 21541
+ 601 0
= 21543 313
imp 21544 89
all 21545
imp 21546 89
imp 21547 89
imp 6065 21548
imp 21549 89
spec 21495 0 2212
spec 250 127 2212
mp 6065 2212 21552
* 313 208
+ 21554 0
= 21555 183
spec 21545 208 2212
+ 16942 0
= 21558 1
+ 318 313
= 16788 1
+ 64 1
+ 64 183
= 21562 21563
= 1 183
refl 6
law 21566
subst 21565 6 313 2212 21567
subst 1474 313 6 21568 8398
+ 58 6
refl 21570
law 21571
subst 21564 6 313 21569 21572
subst 21561 21521 183 21534 21573
mulS 313 1
law 21575
add0 21554
law 21577
subst 21559 21554 21560 21576 21578
subst 21559 21560 183 21574 21579
mp 21556 21557 21580
intro 21581
mp 21547 21553 21582
intro 21583
mp 21550 21551 21584
intro 21585
mp 21497 2212 21586
intro 21587
mp 21499 21542 21588
intro 21589
dne 21590
mp 21497 2212 21591
intro 21592
gen 21593
mp 322 21486 21594
intro 21595
dne 21596
intro 21597
mp 325 2212 16679
intro 21599
dne 21600
mp 317 21598 21601
mp 21480 2212 21602
intro 21603
gen 21604
mp 328 2212 21605
intro 21606
dne 21607
intro 21608
gen 21609
mp 21429 21469 21610
gen 21611
mp 331 21417 21612
intro 21613
imp 259 3148
all 21615
imp 21616 302
imp 21617 89
imp 21618 89
imp 259 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
imp 310 21624
all 21625
imp 259 3179
all 21627
imp 21628 215
imp 21629 89
imp 21630 89
imp 259 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
ind 310
= 59 183
imp 21638 89
all 21639
imp 21640 89
imp 998 21641
imp 259 21642
all 21643
imp 117 89
imp 21644 21645
imp 21646 89
imp 21647 89
imp 250 21648
imp 21649 89
spec 21634 208 2212
= 246 0
imp 21652 89
all 21653
imp 21654 89
spec 196 0 2212
spec 4261 1 4262
spec 4260 0 21657
mp 259 21658 2212
mp 998 21659 2212
mp 21655 21656 21660
intro 21661
dne 21662
intro 21663
intro 21664
gen 21665
mp 21644 2212 21666
mp 117 21667 2414
intro 21668
mp 21647 21450 21669
intro 21670
mp 21650 21651 21671
intro 21672
mp 21636 21637 21673
imp 259 1494
all 21675
imp 21676 8974
imp 21677 89
imp 21678 89
imp 259 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
= 246 766
imp 21685 89
all 21686
imp 21687 89
= 59 1481
imp 21689 89
all 21690
imp 21691 89
imp 3146 21692
imp 259 21693
all 21694
= 128 766
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
imp 21695 21700
imp 21701 89
imp 21702 89
imp 21688 21703
imp 21704 89
spec 21682 10099 2212
spec 266 1 2212
spec 265 6 21707
mp 259 21708 2212
spec 250 5 2212
mp 12607 21709 21710
mp 21688 2212 21711
imp 21565 89
spec 10986 183 10987
imp 259 1462
spec 21715 1 2212
mp 259 21716 2212
spec 281 17 4912
spec 224 183 4918
mp 3146 21719 2212
mp 21713 21720 2212
mp 317 21718 21721
mp 294 21717 21722
mp 298 21714 21723
mp 21692 2212 21724
intro 21725
= 64 766
spec 21690 5 2212
= 2648 1481
subst 770 1 183 2212 2854
* 1 313
= 318 21731
spec 66 183 2212
spec 21732 5 21733
subst 21729 183 1 21730 21734
mp 21727 21728 21735
intro 21736
mp 21692 2212 21737
intro 21738
mp 21713 21726 21739
intro 21740
dne 21741
intro 21742
intro 21743
gen 21744
mp 21695 2212 21745
= 8 766
imp 21747 89
all 21748
imp 21749 89
spec 2695 1 2696
spec 7460 10099 21751
mp 136 21752 2212
spec 289 1 2212
spec 288 6 21754
mp 12607 21755 21710
mp 21750 21753 21756
mp 21699 21746 21757
intro 21758
mp 21702 21712 21759
intro 21760
mp 21705 21706 21761
intro 21762
intro 21763
mp 136 2212 2212
intro 21765
intro 21766
mp 303 2212 21767
intro 21768
dne 21769
mp 136 21764 21770
intro 21771
mp 301 2212 2212
intro 21773
intro 21774
mp 303 2212 21775
intro 21776
dne 21777
mp 301 21772 21778
intro 21779
mp 304 2212 2212
intro 21781
intro 21782
mp 306 2212 21783
intro 21784
dne 21785
mp 304 21780 21786
intro 21787
mp 306 2212 15731
intro 21789
dne 21790
mp 259 21788 21791
intro 21792
mp 307 21793 2212
mp 21684 2212 21794
intro 21795
gen 21796
mp 309 2212 21797
intro 21798
dne 21799
intro 21800
gen 21801
mp 21626 21674 21802
gen 21803
mp 312 21614 21804
intro 21805
+ 10783 1
= 21807 69
imp 21808 89
all 21809
imp 21810 89
= 25 10783
imp 21812 89
all 21813
imp 21814 89
= 128 10785
imp 21816 89
all 21817
imp 21818 89
+ 10785 1
= 21820 5
imp 21821 89
all 21822
imp 21823 89
imp 21824 136
imp 21819 21825
spec 7461 10051 7462
spec 21826 59 21827
= 5 10051
spec 17043 10051 17044
= 1 10783
refl 10051
law 21832
subst 21831 10051 5 8866 21833
mp 21829 21830 21834
mp 21815 21828 21835
= 21820 163
imp 21837 89
all 21838
imp 21839 89
imp 259 21840
imp 3110 21841
= 162 1145
imp 21843 89
all 21844
imp 21845 89
imp 123 21846
imp 7516 21847
all 21848
spec 8968 5 8969
spec 21849 51 21850
spec 21842 1 21851
mp 3106 21852 4081
mp 259 21853 2212
mp 21811 21836 21854
intro 21855
gen 21856
gen 21857
mp 290 21806 21858
intro 21859
+ 4634 1
= 21861 4649
imp 21862 89
all 21863
imp 21864 89
= 7869 18
imp 21866 89
all 21867
imp 21868 89
imp 21869 7458
all 21870
spec 181 5 2212
spec 21871 1 21872
spec 179 51 21873
= 184 4649
imp 21875 89
all 21876
imp 21877 89
= 21861 183
imp 21879 89
all 21880
imp 21881 89
+ 9746 1
= 21883 313
imp 21884 89
all 21885
imp 21886 89
= 21883 5
imp 21888 89
all 21889
imp 21890 89
imp 2277 21891
imp 21887 21892
+ 9748 1
= 21894 17
imp 21895 89
all 21896
imp 21897 89
= 21894 5
imp 21899 89
all 21900
imp 21901 89
imp 123 21902
imp 21898 21903
all 21904
spec 140 4649 2212
spec 21905 6 21906
spec 21893 4816 21907
= 4649 6
imp 4659 21891
spec 125 4649 2212
spec 21910 6 21911
subst 21565 6 4651 4674 21567
subst 4659 4651 6 21913 4655
mp 21909 21912 21914
mp 21882 21908 21915
= 7 4649
imp 21917 89
all 21918
imp 21919 89
spec 8802 4816 8803
mp 188 21921 2212
= 208 4816
spec 9438 4816 9439
subst 8294 4816 246 8293 8307
subst 8291 246 4816 21925 8309
mp 21923 21924 21926
mp 21920 21922 21927
mp 21878 21916 21928
mp 21865 21874 21929
intro 21930
gen 21931
gen 21932
mp 283 21860 21933
intro 21934
= 1147 378
imp 21936 89
all 21937
imp 21938 89
* 127 64
= 21940 69
spec 21937 64 2212
* 142 2461
= 21943 1
* 268 5
* 1145 17
= 21946 2648
refl 21945
law 21948
subst 21947 268 17 2212 21949
= 1 21946
spec 2537 5 2543
subst 21951 21945 21940 21952 21949
subst 21944 21945 69 21950 21953
mp 21941 21942 21954
intro 21955
mp 21939 2212 21956
intro 21957
gen 21958
mp 271 2212 21959
intro 21960
dne 21961
intro 21962
gen 21963
gen 21964
gen 21965
mp 280 21935 21966
intro 21967
+ 1595 1
= 21969 69
imp 21970 89
all 21971
imp 21972 89
= 21969 5
imp 21974 89
all 21975
imp 21976 89
imp 21977 259
imp 1599 21978
spec 4261 1595 4262
spec 21979 59 21980
= 51 1595
imp 3074 259
spec 125 51 2212
spec 21983 1595 21984
mp 21982 21985 10212
mp 1599 21981 21986
= 21969 163
imp 21988 89
all 21989
imp 21990 89
imp 259 21991
imp 523 21992
= 17224 1145
imp 21994 89
all 21995
imp 21996 89
imp 123 21997
imp 389 21998
all 21999
spec 17239 5 17240
spec 22000 51 22001
spec 21993 1 22002
mp 255 22003 2212
mp 259 22004 2212
mp 21973 21987 22005
intro 22006
intro 22007
gen 22008
gen 22009
mp 267 21968 22010
intro 22011
gen 12613
mp 251 22012 22013
intro 22014
= 236 235
= 235 11425
imp 22017 4167
imp 2677 22018
= 11425 236
imp 22020 1252
imp 7458 22021
all 22022
spec 241 5 2212
spec 22023 17 22024
spec 22019 1 22025
mp 405 22026 8978
* 127 6
= 1 22028
refl 235
law 22030
subst 22029 235 236 2212 22031
mp 22016 22027 22032
subst 980 5 17 22033 3627
mp 37 2212 22034
intro 22035
= 11425 235
imp 22037 3757
imp 147 22038
= 4430 236
imp 22040 6615
imp 2692 22041
all 22042
spec 241 17 2212
spec 22043 5 22044
spec 22039 1 22045
mp 132 22046 2212
mp 237 22047 2212
mp 37 2212 22048
intro 22049
mp 8973 22036 22050
intro 22051
dne 22052
intro 22053
gen 22054
gen 22055
gen 22056
mp 245 22015 22057
intro 22058
= 10099 0
= 142 143
= 1 7765
refl 7220
law 22063
subst 22062 7220 127 7222 22064
subst 22061 0 1 7637 22065
subst 6572 128 17 2212 22066
intro 22067
= 21562 0
= 18249 0
imp 22070 206
spec 233 64 2212
spec 22071 1 22072
+ 2461 5
= 22074 1
mulS 1 5
law 22076
refl 10099
law 22078
subst 767 10099 21562 22077 22079
subst 22075 10099 0 2212 22080
mp 22069 22073 22081
mp 206 22068 22082
intro 22083
+ 22028 10099
+ 22028 0
= 22085 22086
+ 1 766
= 22088 6516
= 766 0
imp 22089 22090
+ 1 1481
= 22092 13
= 1481 5
imp 22093 22094
all 22095
spec 46 10099 2212
spec 22096 0 22097
spec 22091 22028 22098
* 142 183
+ 22100 766
= 22101 1
* 128 6
* 7517 183
= 22104 1
* 17 6
* 127 183
= 22107 1
+ 22100 0
= 1 22109
add0 22028
law 22111
refl 22086
law 22113
subst 22110 22086 22028 22112 22114
= 1 22100
refl 22028
law 22117
subst 22116 22028 22106 2212 22118
subst 22108 22028 22086 22115 22119
= 22104 3447
refl 22103
law 22122
subst 22121 128 17 2212 22123
subst 22105 22106 22086 22120 22124
+ 2752 127
+ 64 22126
+ 1 22127
= 1 22104
* 7328 4651
* 7295 5326
= 22131 1
+ 1 64
+ 22133 22126
+ 20181 1
+ 5 18249
= 22135 22136
spec 22 64 8335
spec 22137 22126 22138
* 1 4651
* 127 4651
+ 22140 22141
* 5 5326
* 142 5326
+ 22143 22144
= 22145 1
+ 22133 22141
+ 20181 22144
= 22148 22135
= 22144 1
+ 127 2752
spec 7861 2752 7862
+ 10785 163
+ 11030 161
= 22154 1
+ 127 163
+ 142 161
= 22157 143
refl 22156
law 22159
subst 22158 163 2752 4362 22160
= 22154 9733
spec 53 127 2212
refl 22153
law 22164
subst 22162 10785 127 22163 22165
subst 22155 22156 22151 22161 22166
* 142 246
+ 11030 1147
= 22168 22169
spec 20247 51 20248
spec 22170 5 22171
subst 22150 22153 22151 22167 22172
subst 22150 22151 22126 22152 22173
refl 22147
law 22175
subst 22149 22141 22126 22174 22176
+ 1 22144
= 22145 22178
= 22143 1
+ 52 64
+ 10051 2461
+ 1 2461
= 22182 22183
refl 22181
law 22185
subst 22184 52 1 10055 22186
spec 10061 5 10063
subst 22180 22181 22133 22187 22188
refl 22142
law 22190
subst 22179 22140 22133 22189 22191
subst 22146 22147 22134 22177 22192
* 7295 1
+ 59 1147
= 22194 22195
spec 79 127 17712
spec 22196 4651 22197
subst 22132 22142 22134 22193 22198
subst 22132 22134 22128 22139 22199
* 7328 6
* 7295 183
= 22202 22194
refl 22201
law 22204
subst 22203 6 4651 4674 22205
spec 7861 1 7862
subst 22121 128 7328 22207 22123
subst 22105 22201 22130 22206 22208
subst 22105 22130 22128 22200 22209
subst 22129 22103 22128 22210 22123
+ 22126 22133
+ 1373 142
+ 22213 20181
= 22214 1
+ 64 127
+ 1 22216
+ 2752 22217
+ 2461 142
+ 5 22219
+ 1373 22220
= 22221 1
+ 2752 22216
+ 1 22223
+ 1373 22219
+ 5 22225
= 22226 8
+ 1373 18249
+ 2461 9577
= 22228 22229
spec 20364 64 20365
spec 22230 127 22231
refl 22224
law 22233
subst 22227 22223 22127 22232 22234
spec 20364 1 20365
spec 19451 22216 22236
subst 22222 22224 22128 22235 22237
+ 127 22133
+ 2752 22239
+ 142 20181
+ 1373 22241
= 22242 9577
= 22241 1
+ 127 64
+ 1 22245
+ 142 2461
+ 5 22247
= 22248 8
spec 7861 64 7862
refl 22246
law 22251
subst 22249 22245 22216 22250 22252
spec 7850 64 18028
subst 22244 22246 22217 22253 22254
refl 22240
law 22256
subst 22243 22239 22217 22255 22257
+ 22213 1
+ 1373 143
= 22259 22260
+ 4283 5
+ 22262 1
= 22263 20360
all 22264
spec 23 2752 2212
spec 22265 127 22266
spec 22261 22133 22267
subst 22215 22240 22218 22258 22268
subst 22215 22218 22128 22238 22269
+ 22126 10099
+ 22213 766
= 22272 22259
= 766 1
= 766 59
subst 22275 6 4651 4674 22079
subst 22274 22140 22133 22189 22276
refl 22271
law 22278
subst 22273 10099 22133 22277 22279
= 22101 22088
= 22100 1
= 22100 1147
subst 22283 6 4651 4674 22118
subst 22282 22141 22126 22174 22284
refl 22085
law 22286
subst 22281 22028 22126 22285 22287
subst 22102 22271 22212 22280 22288
subst 22102 22212 22128 22270 22289
subst 22102 22128 22103 22211 22290
subst 22102 22103 22086 22125 22291
mp 22087 22099 22292
mp 22060 22084 22293
mp 3757 2212 22294
intro 22295
gen 22296
mp 131 2212 22297
intro 22298
dne 22299
intro 22300
intro 22301
gen 22302
gen 22303
gen 22304
mp 242 22059 22305
intro 22306
+ 5 208
= 22308 0
= 208 0
imp 22309 22310
imp 232 22311
all 22312
= 6516 0
imp 22314 6455
ind 232
mp 22315 22316 6504
= 9 0
nz 8
law 22319
s 18
= 22321 1
+ 17 6
= 1 22323
addS 5 1
law 22325
refl 22308
law 22327
subst 22324 22308 9 22326 22328
subst 22322 22308 0 2212 22329
mp 22318 22320 22330
intro 22331
dne 22332
intro 22333
intro 22334
gen 22335
mp 22313 22317 22336
gen 22337
mp 234 22307 22338
intro 22339
spec 7322 1 7323
spec 2279 5 22341
spec 16087 1 16088
mp 123 22343 2212
mp 202 22344 2212
mp 201 22342 22345
mp 219 22346 2212
mp 7401 7402 22347
intro 22348
dne 22349
intro 22350
intro 22351
gen 22352
gen 22353
mp 230 22340 22354
intro 22355
mp 207 21315 2212
spec 1671 1 2212
+ 591 5
= 22359 1
= 1 148
refl 150
law 22362
subst 22361 150 17 2212 22363
subst 1026 17 150 22364 2365
= 22359 143
+ 51 7328
+ 127 208
+ 142 6
= 1 22369
= 22369 1
+ 127 246
+ 142 4651
= 22373 1
+ 51 128
+ 51 7517
= 22376 246
refl 22375
law 22378
subst 22377 128 7328 22207 22379
+ 142 246
+ 51 143
= 22381 22382
spec 18020 51 18021
spec 22383 1 22384
subst 22374 22375 22367 22380 22385
= 22369 143
refl 22368
law 22388
subst 22387 208 246 8309 22389
subst 22371 22372 22367 22386 22390
subst 22370 22368 22367 22391 22389
+ 9719 1
+ 9721 5
= 22394 1
+ 9721 1
= 22396 22382
spec 4812 127 4813
spec 22397 1 22398
subst 22395 22375 22367 22380 22399
= 22359 13
refl 695
law 22402
subst 22401 313 9719 9763 22403
subst 22360 22393 22367 22400 22404
subst 22360 22367 22368 22392 22405
subst 22366 208 5 14259 22406
subst 22360 150 17 22365 22407
mp 2270 22358 22408
intro 22409
mp 1673 2212 22410
intro 22411
gen 22412
mp 211 22357 22413
intro 22414
dne 22415
mp 2273 2212 22416
intro 22417
= 127 128
subst 22419 0 1 7637 7643
subst 2369 25 5 2212 22420
mp 37 2212 22421
intro 22422
dne 22423
mp 2273 2212 22424
intro 22425
mp 207 22418 22426
intro 22427
dne 22428
mp 2273 2212 22429
intro 22430
gen 22431
mp 122 2212 22432
intro 22433
dne 22434
intro 22435
intro 22436
gen 22437
gen 22438
mp 226 22356 22439
intro 22440
= 8 183
imp 22442 89
all 22443
imp 22444 89
imp 1603 22445
all 22446
imp 221 22447
all 22448
imp 112 89
imp 22450 998
all 22451
ind 221
mp 112 2212 2285
intro 22454
dne 22455
intro 22456
gen 22457
mp 22452 22453 22458
spec 190 1 2212
spec 189 17 22460
spec 8975 1 2212
imp 665 8232
spec 190 17 2212
spec 22463 1 22464
mp 136 22465 2212
subst 3673 208 5 14259 22466
mp 2273 2212 22467
intro 22468
mp 302 22462 22469
mp 294 22461 22470
subst 1492 208 5 14259 22471
mp 11580 2212 22472
intro 22473
gen 22474
mp 211 22357 22475
intro 22476
dne 22477
mp 22445 2212 22478
intro 22479
spec 112 6 2212
subst 3146 0 1 7637 22481
mp 22445 2212 22482
intro 22483
mp 207 22480 22484
intro 22485
dne 22486
intro 22487
gen 22488
intro 22489
gen 22490
mp 22449 22459 22491
mp 222 22441 22492
intro 22493
imp 22310 89
= 6 208
imp 22496 89
all 22497
imp 22498 89
imp 22495 22499
imp 213 22500
all 22501
imp 6455 89
= 0 208
imp 22504 89
all 22505
imp 22506 89
imp 22503 22507
ind 213
mp 6455 2212 2385
intro 22510
dne 22511
intro 22512
mp 22508 22509 22513
= 208 208
spec 22497 1 2212
refl 208
law 22517
mp 22515 22516 22518
intro 22519
intro 22520
intro 22521
gen 22522
mp 22502 22514 22523
mp 214 22494 22524
intro 22525
mp 201 22342 2212
spec 124 5 10698
mp 770 22528 7191
mp 219 22527 22529
mp 7401 7402 22530
intro 22531
intro 22532
gen 22533
gen 22534
mp 205 22526 22535
intro 22536
nz 1
law 22538
= 22308 4660
= 8313 6516
= 6 0
imp 22541 22542
+ 1 183
= 22544 13
= 183 5
imp 22545 22546
all 22547
spec 46 208 2212
spec 22548 0 22549
spec 22543 5 22550
= 22323 1
subst 19946 5 4660 7736 2212
+ 17 4651
= 22554 1
spec 5339 1 5345
subst 22555 4810 19943 19953 22556
= 22323 25
subst 22558 208 246 8309 22328
subst 22552 8277 19943 22557 22559
subst 22552 19943 7 19961 22560
subst 22552 7 4660 22553 22561
mp 22540 22551 22562
mp 22310 22539 22563
mp 89 2212 22564
intro 22565
gen 22566
mp 194 2212 22567
intro 22568
dne 22569
intro 22570
gen 22571
mp 197 22537 22572
intro 22573
spec 8798 1 2212
+ 313 5
= 22576 208
subst 980 5 25 7616 3627
= 22576 1
+ 51 42
s 25
s 150
= 1 22582
= 22582 1
+ 42 51
+ 1891 51
= 22586 1
+ 1 5326
spec 8278 17 8280
+ 1 4634
+ 5 9746
= 22591 8
refl 22590
law 22593
subst 22592 4634 5326 20308 22594
= 7403 5341
spec 22 17 8335
spec 22596 51 22597
subst 22587 22590 22588 22595 22598
subst 22587 22588 22580 22589 22599
s 42
= 1 22586
+ 42 0
s 22603
+ 1891 0
s 22605
= 22606 208
add0 42
law 22608
refl 22604
law 22610
subst 22607 22603 42 22609 22611
addS 42 0
law 22613
subst 22587 22604 22601 22612 22614
refl 22585
law 22616
subst 22602 22585 22601 22615 22617
= 22582 208
refl 22581
law 22620
subst 22619 25 42 7331 22621
subst 22584 22601 22585 22618 22622
subst 22584 22585 22580 22600 22623
subst 22583 22581 22580 22624 22621
+ 9719 5
= 22626 1
+ 51 150
= 22628 246
refl 5338
law 22630
subst 22629 25 42 7331 22631
= 22393 22375
spec 4812 17 4813
spec 22633 1 22634
subst 22627 5338 22580 22632 22635
= 22576 13
refl 184
law 22638
subst 22637 183 5326 20321 22639
subst 22579 5350 22580 22636 22640
subst 22579 22580 22581 22625 22641
subst 22577 25 5 22578 22642
mp 185 22575 22643
intro 22644
mp 8800 2212 22645
intro 22646
gen 22647
mp 122 2212 22648
intro 22649
dne 22650
intro 22651
gen 22652
gen 22653
mp 191 22574 22654
intro 22655
spec 145 1 2212
+ 128 5
= 22658 18
= 7869 128
= 7517 127
imp 22660 22661
= 7529 8
= 7528 5
imp 22663 22664
all 22665
spec 40 128 2212
spec 22666 17 22667
spec 22662 5 22668
+ 7517 17
= 22670 1
+ 1 1891
+ 148 5
= 1 22673
= 22673 1
+ 1843 5
= 22676 1
+ 5 7328
spec 32 127 17884
+ 17 7517
= 22680 25
refl 5341
law 22682
subst 22681 128 7328 22207 22683
+ 17 143
= 7412 22685
spec 5438 127 5439
spec 22686 1 22687
subst 22677 5341 22678 22684 22688
subst 22677 22678 22672 22679 22689
= 22673 13
refl 174
law 22692
subst 22691 150 1891 13636 22693
subst 22675 7403 22672 22690 22694
subst 22674 174 22672 22695 22693
+ 7328 5
+ 7295 17
= 22698 1
+ 1 150
+ 5 148
= 22701 8
refl 22700
law 22703
subst 22702 150 1891 13636 22704
+ 7295 1
= 22706 7849
spec 22 127 8335
spec 22707 5 22708
subst 22699 22700 22672 22705 22709
= 22670 42
refl 22658
law 22712
subst 22711 128 7328 22207 22713
subst 22671 22697 22672 22710 22714
subst 22671 22672 174 22696 22715
subst 22671 174 18 2212 22716
mp 22659 22669 22717
mp 129 22657 22718
intro 22719
mp 147 2212 22720
intro 22721
gen 22722
mp 177 2212 22723
intro 22724
dne 22725
intro 22726
gen 22727
gen 22728
gen 22729
mp 182 22656 22730
intro 22731
= 9660 161
imp 22733 89
all 22734
imp 22735 89
= 9672 4288
imp 22737 89
all 22738
imp 22739 89
+ 2752 1147
+ 4288 22741
= 22742 161
spec 22738 22741 2212
+ 1373 64
+ 9524 22745
= 22746 2467
= 1 7541
refl 505
law 22749
subst 22748 505 142 2212 22750
subst 2609 142 505 22751 12441
* 7541 5
+ 1373 22753
+ 9524 22754
* 7541 1
= 22755 22756
= 1 7517
refl 128
law 22759
subst 22758 128 17 2212 22760
subst 1026 17 128 22761 2365
= 22755 1
+ 2752 4283
+ 4319 22764
+ 64 22765
* 505 128
* 7541 7517
= 1 22768
= 22768 1
* 7302 7328
+ 17 542
* 22772 7295
= 22773 1
+ 64 2752
+ 4319 4283
+ 22775 22776
+ 2461 1373
+ 7839 11149
+ 22778 22779
= 22780 1
+ 2752 22776
+ 64 22782
+ 1373 22779
+ 2461 22784
= 22785 18249
+ 1373 7844
+ 7839 9577
= 22787 22788
spec 20364 4319 20365
spec 22789 4283 22790
refl 22783
law 22792
subst 22786 22782 22765 22791 22793
+ 22778 1
= 22795 22229
spec 18357 2752 18358
spec 22796 22776 22797
subst 22781 22783 22766 22794 22798
* 5 7328
* 394 7328
+ 22800 22801
* 17 7295
* 542 7295
+ 22803 22804
= 22805 1
+ 22775 22801
+ 22778 22804
= 22808 22795
= 22804 1
+ 1114 4288
+ 1970 9524
= 22812 1
+ 4319 4288
+ 7839 9524
= 22815 7844
spec 7879 127 7880
refl 22814
law 22818
subst 22816 4288 4283 22817 22819
+ 1 9524
= 22812 22821
refl 22811
law 22823
subst 22822 1114 4319 7881 22824
subst 22813 22814 22776 22820 22825
* 542 8
+ 1970 1972
= 22827 22828
spec 14071 1 14072
spec 22829 127 22830
subst 22810 22811 22776 22826 22831
refl 22807
law 22833
subst 22809 22801 22776 22832 22834
+ 1 22804
= 22805 22836
= 22803 1
+ 59 2752
+ 69 1373
= 22840 9578
refl 22839
law 22842
subst 22841 59 64 2651 22843
spec 17656 1 17657
spec 72 127 22845
subst 22838 22839 22775 22844 22846
refl 22802
law 22848
subst 22837 22800 22775 22847 22849
subst 22806 22807 22777 22835 22850
* 22772 1
+ 70 1972
= 22852 22853
* 150 1
+ 268 59
= 22855 22856
all 22857
spec 80 5 2212
spec 22858 394 22859
spec 22854 7328 22860
subst 22774 22802 22777 22851 22861
subst 22774 22777 22766 22799 22862
* 7302 128
* 22772 7517
= 22865 22852
refl 22864
law 22867
subst 22866 128 7328 22207 22868
* 1 7517
= 22768 22870
spec 13417 5 13418
refl 22767
law 22873
subst 22871 505 7302 22872 22874
subst 22770 22864 22771 22869 22875
subst 22770 22771 22766 22863 22876
subst 22769 22767 22766 22877 22874
+ 4319 2752
+ 64 22879
+ 4283 22880
+ 7839 1373
+ 2461 22882
+ 11149 22883
= 22884 1
+ 4283 22879
+ 64 22886
+ 11149 22882
+ 2461 22888
= 22889 18249
= 22888 1
+ 4283 2752
+ 4319 22892
+ 11149 1373
+ 7839 22894
= 22895 7844
+ 11149 1
+ 1 11149
= 22897 22898
spec 15 4283 2212
spec 22899 2752 22900
refl 22893
law 22902
subst 22896 22892 22764 22901 22903
+ 11149 7844
+ 7839 22897
= 22905 22906
+ 11247 8
+ 11247 1
+ 5 22909
= 22908 22910
all 22911
spec 34 4283 2212
spec 22912 4319 22913
spec 22907 2752 22914
subst 22891 22893 22765 22904 22915
refl 22887
law 22917
subst 22890 22886 22765 22916 22918
+ 11149 18249
+ 2461 22897
= 22920 22921
spec 22912 64 22913
spec 22922 22879 22923
subst 22885 22887 22766 22919 22924
* 505 1
+ 2752 22926
+ 4283 22927
+ 11149 22754
= 22929 22897
= 22754 1
+ 64 4319
+ 2752 22932
+ 2461 7839
+ 1373 22934
= 22935 1
+ 2752 4319
+ 64 22937
+ 1373 7839
+ 2461 22939
= 22940 18249
spec 9579 4319 9580
refl 22938
law 22943
subst 22941 22937 22879 22942 22944
spec 22230 4319 22231
subst 22936 22938 22880 22945 22946
= 22754 9577
= 22753 1
* 7302 1
* 22772 5
= 22951 1
+ 59 1114
+ 69 1970
= 22954 1
+ 64 1114
+ 2461 1970
= 22957 18249
refl 22956
law 22959
subst 22958 1114 4319 7881 22960
= 22954 14040
refl 22953
law 22963
subst 22962 59 64 2651 22964
subst 22955 22956 22932 22961 22965
spec 22854 1 22860
subst 22952 22953 22932 22966 22967
= 22753 64
refl 22926
law 22970
subst 22969 505 7302 22872 22971
subst 22949 22950 22932 22968 22972
refl 22927
law 22974
subst 22948 22926 22932 22973 22975
subst 22931 22933 22880 22947 22976
refl 22928
law 22978
subst 22930 22927 22880 22977 22979
+ 1 22754
= 22755 22981
+ 4288 22927
refl 22983
law 22984
subst 22982 4288 4283 22817 22985
subst 22763 22928 22881 22980 22986
subst 22763 22881 22766 22925 22987
subst 22763 22766 22767 22878 22988
subst 22757 128 17 22762 22989
subst 22747 505 142 22752 22990
mp 22743 22744 22991
intro 22992
mp 22740 2212 22993
intro 22994
gen 22995
mp 131 2212 22996
intro 22997
dne 22998
mp 22736 2212 22999
intro 23000
gen 23001
mp 146 2212 23002
intro 23003
dne 23004
intro 23005
intro 23006
gen 23007
gen 23008
gen 23009
gen 23010
mp 173 22732 23011
intro 23012
+ 394 127
+ 23014 1
= 23015 148
imp 23016 89
all 23017
imp 23018 89
+ 542 142
+ 23020 1
= 23021 23014
imp 23022 89
all 23023
imp 23024 89
+ 23014 8
= 23026 148
spec 23023 8 2212
+ 23020 18
= 23029 7328
= 23029 7542
= 23029 1
+ 5 7798
+ 1 23033
+ 505 128
+ 7541 7517
= 1 23036
= 23036 1
+ 7302 7328
+ 22772 7295
= 23040 1
+ 1 7798
+ 5 23042
spec 32 7798 17884
+ 394 7328
+ 5 23045
+ 542 7295
+ 17 23047
= 23048 25
= 23047 1
+ 1 23014
+ 5 23020
= 23052 8
spec 13417 127 13418
refl 23051
law 23055
subst 23053 23014 7798 23054 23056
+ 549 8
+ 5 13546
= 23058 23059
all 23060
spec 34 394 2212
spec 23061 1 23062
spec 13306 127 23063
subst 23050 23051 23042 23057 23064
refl 23046
law 23066
subst 23049 23045 23042 23065 23067
+ 22772 1
+ 17 3907
= 23069 23070
spec 5438 394 5439
spec 23071 7328 23072
subst 23041 23046 23043 23068 23073
subst 23041 23043 23034 23044 23074
+ 7302 128
+ 22772 7517
= 23077 23069
refl 23076
law 23079
subst 23078 128 7328 22207 23080
+ 1 7517
= 23036 23082
refl 23035
law 23084
subst 23083 505 7302 22872 23085
subst 23038 23076 23039 23081 23086
subst 23038 23039 23034 23075 23087
subst 23037 23035 23034 23088 23085
+ 7798 13
+ 7808 7378
= 23091 1
+ 1 7302
+ 127 23093
+ 5 22772
+ 142 23095
= 23096 1
+ 127 7302
+ 1 23098
+ 142 22772
+ 5 23100
= 23101 8
+ 142 25
= 23103 22685
spec 18020 5 18021
spec 23104 394 23105
refl 23099
law 23107
subst 23102 23098 23033 23106 23108
spec 7850 7302 18028
subst 23097 23099 23034 23109 23110
+ 394 13
+ 127 23112
+ 542 7378
+ 142 23114
= 23115 143
= 23114 1
+ 1 505
+ 5 7541
= 23119 8
refl 23118
law 23121
subst 23120 505 7302 22872 23122
spec 13306 5 23063
subst 23117 23118 23093 23123 23124
refl 23113
law 23126
subst 23116 23112 23093 23125 23127
+ 7808 1
+ 142 3907
= 23129 23130
= 13825 18017
all 23132
spec 23 127 2212
spec 23133 394 23134
spec 23131 13 23135
subst 23092 23113 23094 23128 23136
subst 23092 23094 23034 23111 23137
+ 7798 8
+ 7808 18
= 23140 23129
refl 23139
law 23142
subst 23141 8 13 13784 23143
+ 1 18
= 23029 23145
refl 23026
law 23147
subst 23146 23014 7798 23054 23148
subst 23032 23139 23090 23144 23149
subst 23032 23090 23034 23138 23150
subst 23032 23034 23035 23089 23151
subst 23031 128 17 22762 23152
subst 23030 505 142 22752 23153
mp 23027 23028 23154
intro 23155
mp 23025 2212 23156
intro 23157
gen 23158
mp 131 2212 23159
intro 23160
dne 23161
mp 23019 2212 23162
intro 23163
gen 23164
mp 146 2212 23165
intro 23166
dne 23167
intro 23168
intro 23169
gen 23170
gen 23171
gen 23172
gen 23173
mp 160 23013 23174
intro 23175
= 7848 17
spec 8957 8 2212
+ 394 18
= 23179 1
= 23179 13
= 1 7528
subst 23182 7517 127 2212 15375
subst 2578 127 7517 23183 2709
+ 1 7295
+ 7528 5
= 1 23186
= 23186 1
+ 7424 5
= 23189 1
+ 5 7860
spec 32 142 17884
+ 17 505
= 23193 25
spec 7919 1 7920
refl 7849
law 23196
subst 23194 143 7860 23195 23197
+ 17 2682
= 7425 23199
spec 5438 142 5439
spec 23200 1 23201
subst 23190 7849 23191 23198 23202
subst 23190 23191 23185 23192 23203
= 23186 13
spec 7919 5 7920
refl 7869
law 23207
subst 23205 7517 7295 23206 23208
subst 23188 22706 23185 23204 23209
subst 23187 7869 23185 23210 23208
+ 142 13
+ 394 7378
= 23213 1
+ 5 7528
= 23215 8
refl 23082
law 23217
subst 23216 7517 7295 23206 23218
spec 13307 1 13308
spec 18019 5 23220
subst 23214 23082 23185 23219 23221
= 23179 2682
refl 7848
law 23224
subst 23223 8 13 13784 23225
subst 23180 23212 23185 23222 23226
subst 23180 23185 7869 23211 23227
subst 23181 7517 127 23184 23228
subst 23180 128 17 22762 23229
mp 23177 23178 23230
intro 23231
mp 8959 2212 23232
intro 23233
gen 23234
mp 131 2212 23235
intro 23236
dne 23237
mp 7458 2212 23238
intro 23239
gen 23240
mp 131 2212 23241
intro 23242
dne 23243
intro 23244
intro 23245
gen 23246
gen 23247
gen 23248
mp 141 23176 23249
intro 23250
= 4660 1
spec 121 0 2212
= 4662 1
subst 23254 5 1 2212 4666
mp 23252 23253 23255
intro 23256
intro 23257
gen 23258
gen 23259
mp 126 23251 23260
intro 23261
= 4816 208
spec 115 51 2212
= 1 6
subst 23265 208 246 8309 22518
subst 8295 246 208 23266 8293
mp 23263 23264 23267
intro 23268
gen 23269
mp 118 23262 23270
intro 23271
spec 110 1 2212
mp 3 23273 12152
intro 23274
gen 23275
mp 113 23272 23276
intro 23277
= 6516 1
spec 105 0 2212
mp 23279 23280 8299
intro 23281
gen 23282
mp 108 23278 23283
intro 23284
* 1 0
= 23286 0
spec 100 0 2212
mul0 1
law 23289
mp 23287 23288 23290
intro 23291
gen 23292
mp 103 23285 23293
intro 23294
spec 95 1 2212
mp 56 23296 2316
intro 23297
gen 23298
mp 98 23295 23299
intro 23300
spec 90 51 2212
mp 53 23302 10055
intro 23303
gen 23304
mp 93 23301 23305
intro 23306
* 17 236
= 4429 23308
imp 84 23309
all 23310
* 59 0
* 5 23286
= 23312 23313
ind 84
* 69 0
= 23316 1
= 6510 70
= 1 2371
refl 23286
law 23320
subst 23319 23286 0 23290 23321
refl 2371
law 23323
subst 23318 0 23286 23322 23324
= 1 6510
subst 23326 2371 0 2373 23324
subst 2352 2371 23313 23325 23327
mul0 59
law 23329
subst 23317 0 23313 23328 23330
mp 23314 23315 23331
* 378 6
= 23333 1
+ 82 69
* 378 5
+ 23336 378
= 23337 1
+ 83 69
+ 2925 378
= 23340 1
+ 59 5
* 17 23342
+ 69 17
* 127 23344
= 23345 268
= 1 22106
mulS 5 1
law 23348
refl 236
law 23350
subst 23347 236 23342 23349 23351
refl 23343
law 23353
subst 23346 23342 236 23352 23354
= 1 23345
* 127 1011
+ 2925 268
= 23357 23358
spec 10799 59 10800
spec 23359 5 23360
subst 23356 23343 23339 23361 23354
subst 23341 23343 23308 23355 23362
= 23337 19774
refl 23335
law 23365
subst 23364 82 83 2212 23366
subst 23338 23339 23308 23363 23367
mulS 69 1
law 23369
subst 23334 23335 23308 23368 23370
intro 23371
gen 23372
mp 23311 23332 23373
gen 23374
gen 23375
mp 87 23307 23376
intro 23377
* 1864 5
= 23379 1
* 1 18
* 5 1864
= 23382 1
+ 2648 64
+ 2752 2461
= 23385 1
+ 70 64
+ 163 2461
= 23388 11934
spec 66 1 2212
spec 65 5 23390
refl 23387
law 23392
subst 23389 64 59 23391 23393
= 23385 22183
spec 65 17 23390
refl 23384
law 23397
subst 23395 2648 70 23396 23398
subst 23386 23387 77 23394 23399
* 5 128
+ 2752 59
= 23401 23402
spec 73 17 10062
spec 23403 5 23404
subst 23383 23384 77 23400 23405
* 1864 1
* 1 1864
= 23407 23408
spec 66 18 2212
spec 23409 1 23410
subst 23380 23381 77 23406 23411
gen 23412
gen 23413
gen 23414
mp 81 23378 23415
intro 23416
* 17 22308
+ 69 235
= 23418 23419
imp 72 23420
all 23421
* 5 6516
+ 59 2371
= 23423 23424
ind 72
* 17 4660
= 23427 1
+ 59 0
+ 69 0
= 23430 1011
refl 23429
law 23432
subst 23431 0 2371 23327 23433
= 1 23430
add0 59
law 23436
subst 23435 23429 59 23437 23433
subst 2370 23429 23424 23434 23438
= 23427 70
refl 23423
law 23441
subst 23440 6516 1 8299 23442
subst 23428 59 23424 23439 23443
mp 23425 23426 23444
* 127 22323
= 23446 1
* 17 9
* 127 22321
= 23449 1
+ 68 17
* 127 18
+ 23452 127
= 23453 1
+ 71 17
+ 378 163
+ 23456 127
= 23457 1
+ 70 17
+ 69 23459
+ 163 127
+ 378 23461
= 23462 1210
mulS 17 1
law 23464
subst 22029 235 23459 23465 22031
refl 23460
law 23467
subst 23463 23459 235 23466 23468
+ 23456 1
+ 378 11934
= 23470 23471
+ 12193 1
+ 1237 8
= 23473 23474
all 23475
spec 23 69 2212
spec 23476 70 23477
spec 23472 17 23478
subst 23458 23460 23419 23469 23479
= 23453 7328
refl 23451
law 23482
subst 23481 68 71 2212 23483
subst 23454 23455 23419 23480 23484
mulS 17 8
law 23486
subst 23450 23451 23419 23485 23487
= 23446 268
refl 23418
law 23490
subst 23489 22308 9 22326 23491
subst 23447 23448 23419 23488 23492
intro 23493
gen 23494
mp 23422 23445 23495
gen 23496
gen 23497
mp 75 23417 23498
intro 23499
= 236 21333
imp 65 23501
all 23502
= 23286 48
ind 65
= 2371 1
subst 14443 48 0 7213 14445
subst 23506 0 48 23507 23290
mp 23504 23505 23508
= 22106 1
= 23344 1
+ 64 5
* 6 17
= 1 23513
spec 62 1 2212
spec 61 5 23515
refl 21333
law 23517
subst 23514 21333 23512 23516 23518
= 23344 42
refl 23342
law 23521
subst 23520 59 64 2212 23522
subst 23511 23512 21333 23519 23523
subst 23510 23342 21333 23524 23349
intro 23525
gen 23526
mp 23503 23509 23527
gen 23528
mp 67 23500 23529
intro 23530
* 6 208
+ 236 208
= 23532 23533
imp 61 23534
all 23535
+ 23286 0
= 21451 23537
ind 61
= 21455 1
= 1 6507
add0 23286
law 23542
refl 23537
law 23544
subst 23541 23537 23286 23543 23545
subst 2352 23286 23537 23546 23322
subst 23540 0 23537 23547 21459
mp 23538 23539 23548
* 183 6
= 23550 1
+ 12335 183
= 23552 1
+ 60 6
+ 69 5
+ 23555 183
= 23556 1
+ 60 5
s 23558
+ 23555 17
s 23560
= 23561 1
+ 23342 1
s 23563
+ 23344 5
s 23565
= 23566 1
+ 23342 208
+ 23344 6
= 23569 8313
refl 23568
law 23571
subst 23570 23342 236 23352 23572
= 1 23569
addS 23342 1
law 23575
subst 23574 23568 23564 23576 23572
subst 23567 23568 23533 23573 23577
= 23561 208
+ 23555 1
+ 1011 5
= 23580 23581
+ 475 1
+ 1210 5
= 23583 23584
all 23585
spec 29 59 2212
spec 23586 1 23587
spec 23582 5 23588
refl 23559
law 23590
subst 23579 23558 23563 23589 23591
subst 23562 23564 23533 23578 23592
addS 60 5
law 23594
subst 23557 23559 23533 23593 23595
= 23552 22544
subst 23597 58 60 2212 21572
subst 23553 23554 23533 23596 23598
mulS 6 1
law 23600
subst 23551 21570 23533 23599 23601
intro 23602
gen 23603
mp 23536 23549 23604
gen 23605
mp 63 23531 23606
intro 23607
* 51 208
= 23609 208
imp 56 23610
all 23611
* 51 0
= 23613 0
ind 56
mul0 51
law 23616
mp 23614 23615 23617
* 51 6
= 23619 1
+ 55 51
+ 5364 51
= 23622 1
+ 55 0
s 23624
+ 5364 0
s 23626
= 23627 1
subst 9443 55 1 2212 9445
= 23627 208
add0 55
law 23631
refl 23625
law 23633
subst 23630 23624 55 23632 23634
subst 23628 9434 208 23629 23635
addS 55 0
law 23637
subst 23623 23625 208 23636 23638
mulS 51 1
law 23640
subst 23620 23621 208 23639 23641
intro 23642
gen 23643
mp 23612 23618 23644
mp 57 23608 23645
intro 23646
= 10051 1
+ 23286 1
+ 2371 5
= 23650 1
= 23650 13
refl 23649
law 23653
subst 23652 23286 0 23290 23654
subst 23651 2 1 12152 23655
mulS 1 0
law 23657
subst 23648 23649 1 23656 23658
gen 23659
mp 54 23647 23660
intro 23661
* 0 208
= 23663 0
imp 49 23664
all 23665
= 1589 0
ind 49
mp 23667 23668 10198
* 0 6
= 23670 1
+ 48 0
+ 1921 0
= 23673 1
add0 48
law 23675
subst 23674 48 0 2212 23676
mulS 0 1
law 23678
subst 23671 23672 0 23677 23679
intro 23680
gen 23681
mp 23666 23669 23682
mp 50 23662 23683
intro 23684
= 128 25
imp 23686 3757
= 143 8
imp 23688 6615
all 23689
spec 40 17 2212
spec 23690 5 23691
spec 23687 1 23692
= 1891 1
spec 14 5 8292
subst 23694 13 8 23695 2212
subst 7623 42 8 23696 7331
mp 36 23693 23697
intro 23698
gen 23699
gen 23700
gen 23701
mp 47 23685 23702
intro 23703
+ 17 208
= 23705 22308
imp 23706 37
imp 38 23707
all 23708
= 4660 6516
imp 23710 119
ind 38
subst 23254 6516 1 8299 2212
subst 1253 4660 1 23713 7736
intro 23714
mp 23711 23712 23715
= 22581 9
inj 25 8
law 23718
+ 127 6
= 23720 1
subst 23721 22308 9 22326 2212
= 1 23720
addS 17 1
law 23724
refl 23705
law 23726
subst 23723 23705 22581 23725 23727
subst 22584 23705 9 23722 23728
mp 23717 23719 23729
mp 36 2212 23730
intro 23731
intro 23732
gen 23733
mp 23709 23716 23734
gen 23735
gen 23736
mp 41 23704 23737
intro 23738
+ 127 18
= 23740 1
+ 1864 5
= 23742 1
+ 7378 1
= 1881 18276
spec 5438 17 5439
spec 23745 1 23746
= 23742 13
refl 19
law 23749
subst 23748 18 7378 7384 23750
subst 23743 23744 31 23747 23751
= 1 23742
+ 1864 1
= 23754 18275
spec 7871 5 7872
spec 23755 1 23756
subst 23753 19 20 23757 23750
subst 23741 19 31 23752 23758
gen 23759
gen 23760
gen 23761
mp 35 23739 23762
intro 23763
+ 17 13
+ 150 17
= 1 23766
spec 7871 1 7872
spec 5437 5 23768
refl 26
law 23770
subst 23767 26 23765 23769 23771
= 23740 128
refl 20
law 23774
subst 23773 8 13 13784 23775
subst 23741 23765 26 23772 23776
subst 23743 20 26 23777 23757
gen 23778
gen 23779
gen 23780
mp 30 23764 23781
intro 23782
+ 18 208
+ 17 22308
= 23784 23785
imp 21 23786
all 23787
+ 8 0
+ 5 6516
= 23789 23790
ind 21
+ 18 0
= 23793 1
= 18 25
= 1 4660
refl 6516
law 23797
subst 23796 6516 1 8299 23798
subst 23795 1 6516 23799 7738
add0 8
law 23801
subst 23794 8 23790 23800 23802
mp 23791 23792 23803
+ 1864 6
= 23805 1
s 19
s 23742
= 23808 1
s 20
s 23740
= 23811 1
+ 17 9
+ 127 22321
= 23814 128
refl 23813
law 23816
subst 23815 9 22308 22329 23817
= 1 23814
addS 17 8
law 23820
subst 23819 23813 23810 23821 23817
subst 23812 23813 23785 23818 23822
= 23808 208
refl 23807
law 23825
subst 23824 19 20 2212 23826
subst 23809 23810 23785 23823 23827
addS 18 1
law 23829
subst 23806 23807 23785 23828 23830
intro 23831
gen 23832
mp 23788 23804 23833
gen 23834
gen 23835
mp 24 23783 23836
intro 23837
= 22308 19938
imp 14 23839
all 23840
= 6516 2
ind 14
= 1 13815
refl 2
law 23845
subst 23844 2 1 12152 23846
subst 23252 1 2 23847 8299
mp 23842 23843 23848
s 13
= 1 19941
spec 11 1 2212
spec 10 5 23852
subst 23851 19938 23850 23853 19966
= 22321 208
refl 9
law 23856
subst 23855 8 13 2212 23857
subst 22322 23850 19938 23854 23858
subst 22552 9 19938 23859 22326
intro 23860
gen 23861
mp 23841 23849 23862
gen 23863
mp 16 23838 23864
intro 23865
+ 6 208
s 22308
= 23867 23868
imp 10 23869
all 23870
+ 208 0
= 23872 8296
ind 10
+ 6 0
= 23875 1
subst 22496 1 6516 23799 22518
add0 208
law 23878
subst 23876 208 8296 23877 23879
mp 23873 23874 23880
+ 183 6
= 23882 1
s 7
s 19944
= 23885 1
s 9
s 22321
= 23888 208
refl 23887
law 23890
subst 23889 9 22308 22329 23891
= 23885 208
refl 23884
law 23894
subst 23893 7 9 2212 23895
subst 23886 23887 23868 23892 23896
addS 6 1
law 23898
subst 23883 23884 23868 23897 23899
intro 23900
gen 23901
mp 23871 23881 23902
gen 23903
mp 12 23866 23904
intro 23905
+ 0 208
= 23907 208
imp 3 23908
all 23909
= 6513 0
ind 3
mp 23911 23912 6515
+ 0 6
= 23914 1
s 2
s 13815
= 23917 208
refl 23916
law 23919
subst 23918 2 1 2212 23920
addS 0 1
law 23922
subst 23915 23916 208 23921 23923
intro 23924
gen 23925
mp 23910 23913 23926
mp 4 23906 23927"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → ((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (Nat.succ n6)) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6))))) → False)) → False) → (n8 = (n7 * (Nat.succ n6)))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (Nat.succ n6)) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6))))) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → (n7 = (n6 * (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False)) → ((((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → (n2 = (n1 * (Nat.succ n0)))) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → False) → (n2 = n1)) → False)) → False) → (n2 = n1))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)) → False)) → False))) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, ((((n4 * n4) * n5) = n3) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False))) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False)))) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)))) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False))) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))) → (∃ n4 : Nat, (((Nat.succ 0) + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∃ n6 : Nat, ((n4 + n6) = n2)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n8)))) → ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (Nat.succ n6))) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6)))))) → (n8 = (n7 * (Nat.succ n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (Nat.succ n6))) → (((n9 = (Nat.succ 0)) → False) → (n9 = (Nat.succ n6)))))) → False) → (n8 = n7))))))))) → (∃ n6 : Nat, ((n5 * n6) = n3)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → (n7 = (n6 * (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → False) → (n7 = n6))))))))) → (((∃ n5 : Nat, ((n4 * n5) = n3)) → (∃ n5 : Nat, ((n4 + n5) = n2))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → (n2 = (n1 * (Nat.succ n0)))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → False) → (n2 = n1))) → (n2 = n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n2 + n3) = n0))) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1)))))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))) → (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, (((n4 * n4) * n5) = n3)) → False)))))))))) ∧ ((∀ n0 : Nat, (((∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0))))) ∧ ((∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0)))) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 + n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = n1))))) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((n2 + n3) = n0)) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))) → (∃ n3 : Nat, ((n2 * n3) = n1)))))))))))) :=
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
