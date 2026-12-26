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
imp 10 10
all 11
= 3 1
imp 13 7
imp 10 14
all 15
= 3 0
imp 17 7
imp 10 18
all 19
v n2
= 4 21
imp 22 7
all 23
imp 24 7
+ 1 3
= 26 21
imp 27 7
all 28
imp 29 7
= 26 5
imp 30 31
+ 21 3
= 33 1
imp 34 7
all 35
imp 36 7
imp 37 17
imp 38 7
imp 32 39
imp 40 7
imp 41 18
imp 25 42
all 43
all 44
s 21
+ 46 3
= 47 5
imp 48 7
all 49
imp 50 7
v n3
s 52
+ 53 3
= 54 5
imp 55 7
all 56
imp 57 7
s 5
+ 59 3
= 60 21
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
all 66
imp 67 7
imp 51 68
imp 69 7
= 59 3
imp 70 71
imp 71 70
imp 73 7
imp 72 74
imp 75 7
all 76
all 77
s 3
= 59 79
= 5 3
imp 80 81
all 82
all 83
= 2 0
imp 85 17
= 26 2
imp 87 7
all 88
imp 89 7
= 60 2
imp 91 7
all 92
imp 93 7
* 2 5
+ 95 3
= 96 52
imp 97 7
imp 94 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 90 103
imp 104 7
imp 86 105
imp 106 7
= 33 5
imp 108 7
all 109
imp 110 7
* 2 21
+ 112 3
= 113 52
imp 114 7
all 115
imp 116 7
imp 111 117
imp 117 111
imp 119 7
imp 118 120
imp 121 7
imp 107 122
all 123
all 124
all 125
* 21 3
= 127 5
imp 128 7
all 129
imp 130 7
* 5 3
= 132 21
imp 133 7
all 134
imp 135 7
imp 136 81
imp 131 137
all 138
all 139
= 3 5
imp 14 141
imp 136 142
all 143
imp 144 7
imp 10 145
imp 146 7
imp 147 10
all 148
= 4 2
imp 150 7
all 151
imp 152 7
= 132 2
imp 154 7
all 155
imp 156 7
= 3 2
imp 14 158
imp 157 159
all 160
imp 161 7
imp 153 162
imp 163 7
s 2
= 4 165
imp 166 7
all 167
imp 168 7
= 132 165
imp 170 7
all 171
imp 172 7
= 3 165
imp 14 174
imp 173 175
all 176
imp 177 7
imp 169 178
imp 179 7
imp 180 7
imp 164 181
imp 182 7
imp 183 7
imp 149 184
imp 185 7
imp 186 7
imp 140 187
imp 188 7
imp 189 7
imp 126 190
imp 191 7
imp 192 7
imp 84 193
imp 194 7
imp 195 7
imp 78 196
imp 197 7
imp 198 7
imp 45 199
imp 200 7
imp 201 7
imp 20 202
imp 203 7
imp 204 7
imp 16 205
imp 206 7
imp 207 7
imp 12 208
imp 209 7"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
s 51
+ 201 1
= 202 5
imp 203 83
all 204
imp 205 83
imp 206 206
all 207
= 1 51
imp 209 83
imp 206 210
all 211
imp 206 177
all 213
= 202 17
imp 215 83
all 216
imp 217 83
+ 51 1
= 219 17
imp 220 83
all 221
imp 222 83
= 219 5
imp 223 224
= 25 51
imp 226 83
all 227
imp 228 83
imp 229 176
imp 230 83
imp 225 231
imp 232 83
imp 233 177
imp 218 234
all 235
all 236
= 7 17
imp 238 83
all 239
imp 240 83
imp 185 241
all 242
all 243
imp 171 83
imp 245 189
all 246
all 247
s 106
+ 249 1
= 250 5
imp 251 83
all 252
imp 253 83
imp 241 83
imp 254 255
all 256
imp 257 83
imp 171 258
imp 259 83
= 6 1
imp 260 261
imp 261 260
imp 263 83
imp 262 264
imp 265 83
all 266
all 267
= 6 178
imp 269 98
all 270
all 271
imp 224 83
all 273
imp 274 83
imp 275 182
all 276
= 219 6
imp 278 83
all 279
imp 280 83
all 281
= 7 249
imp 283 83
all 284
imp 285 83
* 249 1
+ 287 5
= 288 17
imp 289 83
all 290
imp 291 83
imp 292 83
imp 286 293
imp 294 83
imp 295 83
all 296
imp 297 83
all 298
all 299
= 7 106
imp 301 83
all 302
imp 303 83
+ 69 1
= 305 106
imp 306 83
imp 304 307
imp 308 83
imp 309 83
all 310
imp 311 83
imp 312 83
all 313
imp 314 83
imp 275 315
all 316
all 317
= 17 0
= 1 106
imp 319 320
= 219 106
imp 322 83
all 323
imp 324 83
* 106 1
+ 326 5
= 327 121
imp 328 83
all 329
imp 330 83
imp 331 83
imp 304 332
imp 333 83
imp 325 334
imp 335 83
imp 321 336
imp 337 83
imp 309 338
all 339
all 340
all 341
all 342
= 5 0
= 1 17
imp 344 345
+ 70 5
= 347 106
imp 348 83
all 349
imp 350 83
imp 351 83
imp 241 352
imp 353 83
imp 223 354
imp 355 83
imp 346 356
imp 357 83
imp 358 83
all 359
imp 360 83
all 361
all 362
s 121
+ 364 1
v n5
s 366
= 365 367
imp 368 83
all 369
imp 370 83
* 364 5
+ 372 106
= 373 366
* 364 1
+ 375 17
= 376 366
imp 377 189
imp 374 378
imp 371 379
all 380
all 381
all 382
all 383
all 384
all 385
= 250 366
imp 387 83
all 388
imp 389 83
* 121 106
+ 391 17
= 392 366
imp 393 83
imp 390 394
imp 395 83
= 7 366
imp 397 83
all 398
imp 399 83
* 121 5
+ 401 1
= 402 366
imp 403 83
imp 400 404
imp 405 83
= 106 5
= 17 1
imp 408 83
imp 407 409
imp 410 83
imp 406 411
imp 396 412
all 413
all 414
all 415
all 416
all 417
all 418
imp 319 344
= 7 121
imp 421 83
all 422
imp 423 83
* 106 17
+ 425 1
= 426 121
imp 427 83
imp 424 428
imp 429 83
imp 430 83
all 431
imp 432 83
imp 325 433
imp 434 83
imp 420 435
imp 436 83
imp 338 309
imp 437 438
imp 325 439
all 440
all 441
all 442
all 443
imp 338 306
imp 437 445
all 446
all 447
all 448
all 449
imp 344 176
imp 223 312
imp 452 83
imp 451 453
imp 454 83
all 307
imp 456 83
imp 455 457
all 458
all 459
all 460
= 365 106
imp 462 83
all 463
imp 464 83
s 127
+ 466 1
= 467 129
imp 468 83
all 469
imp 470 83
imp 102 471
imp 465 472
all 473
all 474
all 475
all 476
* 17 6
= 250 478
imp 479 83
all 480
imp 481 83
imp 455 482
imp 223 483
all 484
all 485
all 486
+ 142 1
= 488 121
imp 489 83
all 490
imp 491 83
imp 189 492
imp 492 189
imp 494 83
imp 493 495
imp 496 83
imp 437 497
imp 325 498
all 499
all 500
all 501
all 502
= 201 0
imp 504 176
= 219 201
imp 506 83
all 507
imp 508 83
= 7 201
imp 510 83
all 511
imp 512 83
* 201 5
+ 514 1
= 515 106
imp 516 83
imp 513 517
imp 518 83
imp 519 83
all 520
imp 521 83
imp 509 522
imp 523 83
imp 505 524
imp 525 83
* 201 17
+ 527 1
= 528 106
imp 529 83
all 530
imp 531 83
imp 102 532
imp 532 102
imp 534 83
imp 533 535
imp 536 83
imp 526 537
all 538
all 539
all 540
= 25 69
imp 542 83
all 543
imp 544 83
imp 275 545
all 546
all 547
= 70 5
imp 549 83
all 550
imp 551 83
imp 177 102
imp 552 553
all 554
all 555
= 48 5
imp 557 83
all 558
imp 559 83
imp 560 176
all 561
= 59 17
imp 563 83
all 564
imp 565 83
imp 566 98
imp 552 567
all 568
all 569
= 1 5
imp 210 571
imp 566 572
all 573
imp 574 83
imp 206 575
imp 576 83
imp 577 206
all 578
* 0 0
+ 580 1
= 581 0
imp 582 83
all 583
imp 584 83
* 51 51
= 219 586
imp 587 83
all 588
imp 589 83
imp 590 83
imp 585 591
imp 592 83
* 5 5
s 594
+ 595 1
* 6 6
= 596 597
imp 598 83
all 599
imp 600 83
all 601
+ 594 1
= 603 594
imp 604 83
all 605
imp 606 83
imp 601 83
imp 607 608
imp 609 83
all 610
= 603 17
imp 612 83
all 613
imp 614 83
= 154 597
imp 616 83
all 617
imp 618 83
imp 619 83
imp 615 620
imp 621 83
= 603 249
imp 623 83
all 624
imp 625 83
s 249
+ 627 1
= 628 597
imp 629 83
all 630
imp 631 83
imp 632 83
imp 626 633
imp 634 83
imp 635 83
all 636
imp 637 83
imp 622 638
all 639
all 640
imp 622 83
all 642
imp 643 83
all 644
= 5 51
imp 646 83
imp 577 83
imp 172 648
imp 647 649
imp 552 650
all 651
all 652
imp 171 648
imp 218 654
imp 552 655
all 656
all 657
s 140
+ 659 1
= 660 142
imp 661 83
all 662
imp 663 83
imp 102 664
imp 223 665
imp 465 666
all 667
all 668
all 669
all 670
= 7 594
imp 672 83
all 673
imp 674 83
imp 206 675
all 676
imp 622 241
imp 218 678
all 679
all 680
all 678
imp 206 682
all 683
imp 571 83
imp 685 83
imp 210 686
imp 687 83
imp 688 83
imp 566 689
imp 690 83
imp 691 83
all 692
imp 693 83
imp 648 694
imp 206 695
all 696
imp 344 83
imp 177 698
imp 552 699
all 700
all 701
imp 206 255
imp 703 83
imp 704 83
imp 566 705
imp 706 83
imp 707 83
all 708
imp 709 83
imp 648 710
imp 206 711
all 712
* 17 17
+ 714 1
= 715 106
imp 716 83
all 717
imp 718 83
= 603 106
imp 720 83
all 721
imp 722 83
= 250 597
imp 724 83
all 725
imp 726 83
imp 727 83
imp 723 728
imp 729 83
imp 730 102
imp 719 731
all 732
all 733
all 734
all 731
imp 566 83
imp 736 737
imp 206 738
all 739
imp 740 83
imp 206 741
imp 742 83
imp 577 743
imp 743 577
imp 745 83
imp 744 746
imp 747 83
all 748
= 59 106
imp 750 83
all 751
imp 752 83
imp 753 83
imp 189 754
imp 206 755
all 756
imp 210 345
imp 753 758
all 759
imp 760 83
imp 218 761
imp 762 83
imp 757 763
imp 619 764
imp 218 765
all 766
all 767
= 202 201
imp 769 83
all 770
imp 771 83
= 59 201
imp 773 83
all 774
imp 775 83
= 1 201
imp 210 777
imp 776 778
all 779
imp 780 83
imp 772 781
imp 782 83
s 201
= 202 784
imp 785 83
all 786
imp 787 83
= 59 784
imp 789 83
all 790
imp 791 83
= 1 784
imp 210 793
imp 792 794
all 795
imp 796 83
imp 788 797
imp 798 83
imp 799 83
imp 783 800
imp 801 83
imp 802 83
imp 579 803
imp 804 83
imp 805 83
imp 570 806
imp 807 83
imp 808 83
imp 541 809
imp 810 83
imp 811 83
imp 272 812
imp 813 83
imp 814 83
imp 268 815
imp 816 83
imp 817 83
imp 237 818
imp 819 83
imp 820 83
imp 214 821
imp 822 83
imp 823 83
imp 212 824
imp 825 83
hyp
mp 208 827 827
mp 212 827 827
mp 214 827 827
mp 237 827 827
mp 268 827 827
mp 272 827 827
mp 541 827 827
mp 570 827 827
mp 579 827 827
mp 783 827 827
mp 799 837 827
intro 838
mp 802 836 839
intro 840
mp 805 835 841
intro 842
mp 808 834 843
intro 844
mp 811 833 845
intro 846
mp 814 832 847
intro 848
mp 817 831 849
intro 850
mp 820 830 851
intro 852
mp 823 829 853
intro 854
mp 826 828 855
intro 856
intro 857
= 8 51
imp 859 83
all 860
imp 861 83
imp 792 83
imp 862 863
imp 206 864
all 865
s 784
+ 867 1
* 201 201
= 868 869
imp 870 83
all 871
imp 872 83
= 868 597
imp 874 83
all 875
imp 876 83
imp 189 863
imp 206 878
all 879
imp 880 799
imp 877 881
imp 788 882
spec 767 784 827
spec 883 51 884
+ 201 51
= 886 784
spec 786 51 827
= 886 1
+ 51 51
+ 51 890
= 784 1
+ 890 51
+ 890 1
+ 51 219
= 894 895
+ 51 5
+ 897 1
+ 51 8
= 898 899
all 900
spec 23 51 827
spec 901 51 902
spec 896 51 903
s 890
= 1 893
= 893 1
+ 890 0
s 908
= 909 178
add0 890
law 911
refl 909
law 913
subst 910 908 890 912 914
addS 890 0
law 916
subst 907 909 905 915 917
refl 893
law 919
subst 906 893 905 918 920
= 784 178
= 1 890
= 890 1
+ 51 0
s 925
= 926 178
add0 51
law 928
refl 926
law 930
subst 927 925 51 929 931
addS 51 0
law 933
subst 924 926 201 932 934
refl 890
law 936
subst 923 890 201 935 937
refl 784
law 939
subst 922 201 890 938 940
subst 892 905 893 921 941
subst 892 893 891 904 942
subst 793 784 891 943 940
+ 1 51
= 886 945
refl 886
law 947
subst 946 201 890 938 948
subst 889 893 891 904 949
subst 889 891 784 944 950
mp 887 888 951
intro 952
mp 788 885 953
+ 867 0
= 955 869
spec 871 0 827
= 955 1
+ 51 891
= 1 869
= 869 1
* 890 890
= 962 1
+ 890 890
spec 896 890 903
* 51 890
+ 966 966
= 967 1
+ 890 966
= 969 894
= 966 1
+ 586 586
= 972 1
+ 51 586
= 974 219
spec 56 51 827
refl 974
law 977
subst 975 586 51 976 978
+ 1 586
= 972 980
refl 972
law 982
subst 981 586 51 976 983
subst 973 974 890 979 984
* 51 219
+ 586 55
= 986 987
* 51 8
* 51 5
+ 990 55
= 989 991
all 992
spec 74 51 827
spec 993 51 994
spec 988 51 995
subst 971 972 890 985 996
refl 969
law 998
subst 970 966 890 997 999
+ 1 966
= 967 1001
refl 967
law 1003
subst 1002 966 890 997 1004
subst 968 969 964 1000 1005
* 890 1
+ 55 55
= 1007 1008
* 897 1
+ 55 59
= 1010 1011
all 1012
spec 80 51 827
spec 1013 51 1014
spec 1009 890 1015
subst 963 967 964 1006 1016
subst 963 964 959 965 1017
* 890 201
= 1019 1007
refl 1019
law 1021
subst 1020 201 890 938 1022
* 1 201
= 869 1024
refl 869
law 1026
subst 1025 201 890 938 1027
subst 961 1019 962 1023 1028
subst 961 962 959 1018 1029
subst 960 869 959 1030 1027
+ 959 0
add0 959
law 1033
+ 1 0
= 955 1035
= 867 1
+ 891 51
= 1038 1
+ 51 893
= 1040 219
refl 1040
law 1042
subst 1041 893 891 904 1043
+ 891 1
+ 51 894
= 1045 1046
spec 901 890 902
spec 1047 51 1048
subst 1039 1040 959 1044 1049
s 891
= 1 1038
+ 891 0
s 1053
= 1054 178
add0 891
law 1056
refl 1054
law 1058
subst 1055 1053 891 1057 1059
addS 891 0
law 1061
subst 1039 1054 1051 1060 1062
refl 1038
law 1064
subst 1052 1038 1051 1063 1065
= 867 178
refl 867
law 1068
subst 1067 784 891 943 1069
subst 1037 1051 1038 1066 1070
subst 1037 1038 959 1050 1071
refl 955
law 1073
subst 1036 867 959 1072 1074
subst 958 1032 959 1034 1075
subst 958 959 869 1031 1076
mp 956 957 1077
intro 1078
mp 873 954 1079
= 202 51
imp 1081 83
all 1082
imp 1083 83
spec 166 51 827
imp 102 206
imp 218 1086
all 1087
spec 119 201 827
spec 1088 1 1089
spec 1087 51 1090
mp 206 1091 827
mp 862 1092 827
mp 1084 1085 1093
intro 1094
intro 1095
intro 1096
gen 1097
mp 866 1080 1098
mp 799 858 1099
intro 1100
imp 776 83
imp 862 1102
imp 206 1103
all 1104
+ 784 1
= 1106 869
imp 1107 83
all 1108
imp 1109 83
= 1106 597
imp 1111 83
all 1112
imp 1113 83
imp 189 1102
imp 206 1115
all 1116
imp 1117 783
imp 1114 1118
imp 772 1119
spec 767 201 827
spec 1120 51 1121
+ 201 0
= 1123 201
spec 770 0 827
= 1123 1
refl 201
law 1127
subst 777 201 890 938 1128
= 1123 1035
refl 1123
law 1131
subst 1130 201 890 938 1132
subst 1126 908 890 912 1133
subst 1126 890 201 1129 1134
mp 1124 1125 1135
intro 1136
mp 772 1122 1137
+ 784 51
= 1139 869
spec 1108 51 827
= 1139 1
= 1139 945
refl 1139
law 1144
subst 1143 784 891 943 1145
subst 1142 1038 959 1050 1146
subst 1142 959 869 1031 1147
mp 1140 1141 1148
intro 1149
mp 1110 1138 1150
mp 1105 1151 1098
mp 783 1101 1152
intro 1153
= 603 121
imp 1155 83
all 1156
imp 1157 83
= 365 597
imp 1159 83
all 1160
imp 1161 83
imp 1162 83
imp 1158 1163
imp 1164 83
imp 1165 102
all 1166
imp 1167 754
imp 206 1168
all 1169
imp 1170 83
imp 218 1171
imp 1172 83
imp 763 1173
imp 1173 763
imp 1175 83
imp 1174 1176
spec 748 5 827
mp 1175 827 827
intro 1179
intro 1180
mp 1177 1178 1181
intro 1182
dne 1183
mp 218 827 827
= 8 106
imp 1186 83
all 1187
imp 1188 83
= 59 121
imp 1190 83
all 1191
imp 1192 83
imp 1193 83
imp 1189 1194
imp 206 1195
spec 1196 1 827
mp 206 1197 827
imp 254 83
imp 1199 1189
spec 247 5 827
spec 1200 1 1201
imp 1165 83
all 1203
spec 644 17 827
= 365 121
imp 1206 83
all 1207
imp 1208 83
spec 166 106 827
* 249 249
+ 1211 1
= 1212 121
imp 1213 83
all 1214
imp 1215 83
= 365 1211
imp 1217 83
all 1218
imp 1219 83
+ 367 1
* 364 364
= 1221 1222
imp 1223 83
all 1224
imp 1225 83
+ 1222 1
= 1227 5
imp 1228 83
all 1229
imp 1230 83
= 1221 5
imp 1232 83
all 1233
imp 1234 83
imp 1231 1235
imp 1226 1236
v n6
s 1238
+ 1239 1
= 1240 17
imp 1241 83
all 1242
imp 1243 83
= 1240 5
imp 1245 83
all 1246
imp 1247 83
imp 102 1248
imp 1244 1249
all 1250
* 153 153
spec 119 249 827
spec 1251 1252 1253
spec 1237 106 1254
mp 1220 1255 827
= 1212 594
imp 1257 83
all 1258
imp 1259 83
= 1227 714
imp 1261 83
all 1262
imp 1263 83
= 715 5
imp 1265 83
all 1266
imp 1267 83
imp 1268 1231
imp 1264 1269
* 367 367
+ 1271 1
= 1272 17
imp 1273 83
all 1274
imp 1275 83
= 1272 5
imp 1277 83
all 1278
imp 1279 83
imp 102 1280
imp 1276 1281
all 1282
* 1 1
spec 119 1252 827
spec 1283 1284 1285
spec 1270 106 1286
= 365 17
imp 1288 83
all 1289
imp 1290 83
= 365 5
imp 1292 83
all 1293
imp 1294 83
= 1227 69
imp 1296 83
all 1297
imp 1298 83
imp 1295 1299
imp 1291 1300
= 1221 106
imp 1302 83
all 1303
imp 1304 83
* 367 17
+ 1306 1
= 1307 142
imp 1308 83
all 1309
imp 1310 83
imp 102 1311
imp 1305 1312
all 1313
= 1240 106
imp 1315 83
all 1316
imp 1317 83
* 1239 17
+ 1319 1
= 1320 142
imp 1321 83
all 1322
imp 1323 83
imp 102 1324
imp 1318 1325
all 1326
all 1327
spec 151 153 827
spec 1328 1 1329
spec 1314 153 1330
spec 1301 1 1331
= 250 17
imp 1333 83
all 1334
imp 1335 83
imp 115 1295
imp 465 1337
= 1221 17
imp 1339 83
all 1340
imp 1341 83
imp 102 1235
imp 1342 1343
all 1344
spec 119 153 827
spec 1345 5 1346
spec 1338 1 1347
mp 1336 1348 827
= 603 366
imp 1350 83
all 1351
imp 1352 83
= 1221 597
imp 1354 83
all 1355
imp 1356 83
imp 1357 83
imp 1353 1358
imp 1359 83
imp 1360 115
spec 1361 1 827
mp 1165 1362 827
mp 102 1349 1363
mp 254 1332 1364
mp 254 1365 1364
mp 1260 1287 1366
mp 1158 827 827
intro 1368
intro 1369
mp 1164 827 1370
intro 1371
dne 1372
mp 1158 1367 1373
mp 1216 1256 1374
mp 1209 1210 1375
mp 83 827 1376
intro 1377
gen 1378
mp 1204 1205 1379
intro 1380
dne 1381
intro 1382
mp 245 1202 1383
mp 189 1198 1384
mp 753 1385 827
intro 1386
intro 1387
intro 1388
gen 1389
mp 1170 1185 1390
intro 1391
mp 1173 1184 1392
intro 1393
intro 1394
intro 1395
gen 1396
gen 1397
mp 768 1154 1398
intro 1399
mp 206 827 827
intro 1401
intro 1402
mp 576 827 1403
intro 1404
dne 1405
mp 206 827 1406
imp 730 83
all 1408
spec 644 5 827
= 202 106
imp 1411 83
all 1412
imp 1413 83
imp 210 320
imp 1193 1415
all 1416
imp 1417 83
imp 1414 1418
imp 1419 83
= 154 106
imp 1421 83
all 1422
imp 1423 83
= 70 106
imp 1425 83
all 1426
imp 1427 83
= 326 5
imp 1429 83
all 1430
imp 1431 83
imp 254 648
imp 1414 1433
imp 1432 1434
spec 657 5 827
spec 1435 17 1436
mp 1428 1437 827
mp 218 1438 827
= 250 153
imp 1440 83
all 1441
imp 1442 83
imp 171 254
imp 1443 1444
imp 102 1295
imp 1291 1446
all 1447
spec 119 6 827
spec 1448 178 1449
spec 1445 17 1450
= 250 6
imp 1452 83
all 1453
imp 1454 83
imp 115 1455
spec 160 5 827
spec 1456 1 1457
imp 1165 115
spec 1459 1 827
mp 730 1460 827
mp 102 1458 1461
mp 158 1451 1462
imp 1165 424
spec 683 17 827
mp 1414 827 827
intro 1466
intro 1467
mp 1419 827 1468
intro 1469
dne 1470
mp 1414 1465 1471
spec 1464 1 1472
mp 730 1473 827
mp 304 1463 1474
mp 1424 1439 1475
mp 1420 1476 827
mp 83 827 1477
intro 1478
gen 1479
mp 1409 1410 1480
intro 1481
dne 1482
intro 1483
intro 1484
intro 1485
gen 1486
mp 740 1407 1487
intro 1488
intro 1489
mp 744 827 1490
spec 712 1 827
mp 206 1492 827
mp 648 1493 827
imp 1360 102
all 1495
imp 1496 1194
imp 206 1497
spec 1498 1 827
= 51 1
imp 1500 83
imp 1501 206
imp 275 1502
spec 195 51 827
spec 1503 1 1504
= 0 1
imp 1506 83
imp 1507 275
imp 91 1508
spec 195 0 827
spec 1509 1 1510
spec 91 1 827
mp 91 1511 1512
imp 319 83
spec 701 1 827
spec 700 17 1515
= 64 17
spec 751 5 827
* 5 17
= 1519 1
= 1 69
* 1 17
= 70 1522
spec 66 5 827
spec 1523 1 1524
refl 59
law 1526
subst 1521 59 64 1525 1527
subst 1520 59 17 827 1528
mp 1517 1518 1529
intro 1530
mp 753 1516 1531
= 0 17
imp 275 1507
spec 174 0 827
spec 1534 17 1535
imp 206 275
imp 509 1537
imp 102 275
imp 223 1539
all 1540
spec 119 51 827
spec 1541 201 1542
spec 1538 17 1543
spec 96 51 827
mp 509 1544 1545
mp 1414 1546 827
mp 325 1536 1547
refl 17
law 1549
subst 320 17 0 827 1550
mp 1533 1548 1551
intro 1552
mp 1514 1532 1553
refl 0
law 1555
subst 176 0 1 827 1556
mp 176 1554 1557
intro 1558
mp 1507 1513 1559
mp 275 1505 1560
= 5 17
imp 254 409
spec 174 5 827
spec 1563 17 1564
mp 1424 1565 827
= 70 17
refl 1
law 1568
subst 571 1 51 827 1569
spec 53 5 827
subst 1567 51 1 1570 1571
subst 1521 59 5 1572 1527
subst 408 59 17 827 1573
mp 1562 1566 1574
intro 1575
refl 51
law 1577
subst 209 51 1 827 1578
mp 209 1576 1579
intro 1580
mp 1501 1561 1581
mp 206 1499 1582
= 715 121
imp 1584 83
all 1585
imp 1586 83
* 106 106
+ 1588 1
= 1589 366
imp 1590 83
all 1591
imp 1592 83
imp 1593 1361
= 715 1238
imp 1595 83
all 1596
imp 1597 83
= 603 1238
imp 1599 83
all 1600
imp 1601 83
= 1240 597
imp 1603 83
all 1604
imp 1605 83
imp 1606 83
imp 1602 1607
imp 1608 83
imp 1609 102
imp 1598 1610
all 1611
spec 734 106 827
spec 1612 5 1613
spec 1594 1 1614
all 428
imp 1616 83
= 715 425
imp 1618 83
all 1619
imp 1620 83
= 1589 391
imp 1622 83
all 1623
imp 1624 83
+ 391 1
= 1626 5
imp 1627 83
all 1628
imp 1629 83
= 1589 5
imp 1631 83
all 1632
imp 1633 83
imp 1630 1634
imp 1625 1635
* 121 121
+ 1637 1
= 1638 17
imp 1639 83
all 1640
imp 1641 83
= 1638 5
imp 1643 83
all 1644
imp 1645 83
imp 102 1646
imp 1642 1647
all 1648
spec 119 594 827
spec 1649 69 1650
spec 1636 106 1651
= 25 17
imp 1653 83
all 1654
imp 1655 83
= 25 106
imp 1657 83
all 1658
imp 1659 83
= 107 121
imp 1661 83
all 1662
imp 1663 83
= 1589 401
imp 1665 83
all 1666
imp 1667 83
imp 115 1668
imp 1664 1669
= 122 366
imp 1671 83
all 1672
imp 1673 83
* 366 5
= 141 1675
imp 1676 83
all 1677
imp 1678 83
imp 102 1679
imp 1674 1680
all 1681
+ 366 1
= 1683 106
imp 1684 83
all 1685
imp 1686 83
* 366 17
+ 1688 1
= 1689 142
imp 1690 83
all 1691
imp 1692 83
imp 102 1693
imp 1687 1694
all 1695
all 1696
spec 151 5 827
spec 1697 17 1698
spec 1682 5 1699
spec 1670 5 1700
imp 111 83
= 122 5
imp 1703 83
all 1704
imp 1705 83
imp 1706 83
= 8 121
imp 1708 83
all 1709
imp 1710 83
imp 1707 1711
spec 191 17 827
spec 1712 5 1713
mp 1702 1714 827
mp 1660 1701 1715
spec 86 5 827
mp 1656 1716 1717
mp 1621 1652 1718
= 69 106
= 425 1
imp 1721 1630
spec 104 69 827
spec 1722 106 1723
mp 1720 1724 827
mp 1617 1719 1725
mp 1587 1615 1726
mp 1165 1727 827
intro 1728
gen 1729
mp 1167 1583 1730
mp 753 1731 1531
mp 83 827 1732
intro 1733
all 1459
spec 1498 5 827
mp 218 1736 827
= 1589 121
imp 1738 83
all 1739
imp 1740 83
= 1638 366
imp 1742 83
all 1743
imp 1744 83
imp 1360 1706
imp 1745 1746
spec 1612 17 1613
spec 1747 1 1748
= 1589 425
imp 1750 83
all 1751
imp 1752 83
= 1638 391
imp 1754 83
all 1755
imp 1756 83
imp 1630 1646
imp 1757 1758
* 366 366
+ 1760 1
= 1761 17
imp 1762 83
all 1763
imp 1764 83
= 1761 5
imp 1766 83
all 1767
imp 1768 83
imp 102 1769
imp 1765 1770
all 1771
spec 119 714 827
spec 1772 69 1773
spec 1759 106 1774
= 107 106
imp 1776 83
all 1777
imp 1778 83
= 122 121
imp 1780 83
all 1781
imp 1782 83
= 1638 401
imp 1784 83
all 1785
imp 1786 83
imp 1706 1787
imp 1783 1788
= 1683 366
imp 1790 83
all 1791
imp 1792 83
= 1689 1675
imp 1794 83
all 1795
imp 1796 83
imp 102 1797
imp 1793 1798
all 1799
+ 1238 1
= 1801 106
imp 1802 83
all 1803
imp 1804 83
* 1238 17
+ 1806 1
= 1807 142
imp 1808 83
all 1809
imp 1810 83
imp 102 1811
imp 1805 1812
all 1813
all 1814
spec 151 17 827
spec 1815 17 1816
spec 1800 17 1817
spec 1789 5 1818
spec 86 17 827
mp 1779 1819 1820
mp 111 1821 827
mp 1753 1775 1822
mp 1617 1823 1725
mp 1741 1749 1824
mp 1165 1825 827
intro 1826
gen 1827
mp 1735 1737 1828
mp 1428 1829 827
mp 83 827 1830
intro 1831
mp 185 1734 1832
intro 1833
dne 1834
mp 83 827 1835
intro 1836
gen 1837
mp 565 827 1838
intro 1839
dne 1840
intro 1841
mp 241 827 827
intro 1843
intro 1844
mp 703 827 1845
intro 1846
dne 1847
mp 241 1842 1848
intro 1849
mp 703 827 1403
intro 1851
dne 1852
mp 206 1850 1853
intro 1854
mp 704 827 827
intro 1856
intro 1857
mp 706 827 1858
intro 1859
dne 1860
mp 704 1855 1861
intro 1862
mp 566 827 827
intro 1864
intro 1865
mp 706 827 1866
intro 1867
dne 1868
mp 566 1863 1869
intro 1870
mp 707 1871 827
mp 83 827 1872
intro 1873
gen 1874
mp 709 1494 1875
intro 1876
dne 1877
intro 1878
dne 1879
intro 1880
mp 740 827 827
intro 1882
intro 1883
mp 742 827 1884
intro 1885
dne 1886
mp 740 1881 1887
intro 1888
mp 742 827 1403
intro 1890
dne 1891
mp 206 1889 1892
intro 1893
mp 743 1894 827
intro 1895
mp 745 1491 1896
intro 1897
gen 1898
mp 749 1400 1899
intro 1900
spec 247 1 827
spec 246 5 1902
= 250 106
imp 1904 83
all 1905
imp 1906 83
spec 166 17 827
+ 597 1
= 1909 106
imp 1910 83
all 1911
imp 1912 83
= 365 1252
imp 1914 83
all 1915
imp 1916 83
+ 1252 1
= 1918 5
imp 1919 83
all 1920
imp 1921 83
imp 1922 1295
imp 1917 1923
* 178 178
spec 1345 1925 1346
spec 1924 17 1926
mp 727 827 827
intro 1928
intro 1929
mp 729 827 1930
intro 1931
dne 1932
mp 727 1927 1933
= 1909 714
imp 1935 83
all 1936
imp 1937 83
= 1918 1588
imp 1939 83
all 1940
imp 1941 83
imp 1634 1922
imp 1942 1943
= 1212 17
imp 1945 83
all 1946
imp 1947 83
= 1212 5
imp 1949 83
all 1950
imp 1951 83
imp 102 1952
imp 1948 1953
all 1954
spec 119 1925 827
spec 1955 594 1956
spec 1944 17 1957
= 1918 142
imp 1959 83
all 1960
imp 1961 83
imp 171 1962
imp 1424 1963
= 250 121
imp 1965 83
all 1966
imp 1967 83
* 249 17
+ 1969 1
= 1970 401
imp 1971 83
all 1972
imp 1973 83
imp 102 1974
imp 1968 1975
all 1976
* 364 17
+ 1978 1
= 1979 142
imp 1980 83
all 1981
imp 1982 83
imp 102 1983
imp 465 1984
all 1985
all 1986
spec 151 178 827
spec 1987 5 1988
spec 1977 178 1989
spec 1964 5 1990
mp 241 1991 827
mp 241 1992 827
mp 1938 1958 1993
mp 719 1994 827
mp 1913 1934 1995
mp 1907 1908 1996
intro 1997
mp 255 1903 1998
intro 1999
intro 2000
gen 2001
gen 2002
gen 2003
mp 735 1901 2004
intro 2005
spec 696 1 827
mp 206 2007 827
mp 648 2008 827
imp 304 83
imp 206 2010
imp 2011 83
imp 2012 83
imp 753 2013
imp 2014 83
imp 2015 83
all 2016
imp 2017 83
spec 2016 1 827
spec 700 5 1515
mp 566 2020 827
= 0 5
spec 1534 5 1535
spec 1538 5 1543
mp 509 2024 1545
mp 218 2025 827
mp 223 2023 2026
refl 5
law 2028
subst 345 5 0 827 2029
mp 2022 2027 2030
intro 2031
mp 698 2021 2032
mp 176 2033 1557
intro 2034
mp 1507 1513 2035
mp 275 1505 2036
mp 209 827 1579
intro 2038
mp 1501 2037 2039
mp 206 827 2040
spec 195 1 827
spec 194 5 2042
spec 555 1 827
spec 554 5 2044
mp 566 2045 827
mp 698 2046 2032
mp 189 2043 2047
mp 685 2048 827
mp 241 2041 2049
intro 2050
mp 704 1864 2051
intro 2052
mp 707 2019 2053
intro 2054
intro 2055
mp 685 827 827
intro 2057
intro 2058
mp 687 827 2059
intro 2060
dne 2061
mp 685 2056 2062
intro 2063
mp 210 827 827
intro 2065
intro 2066
mp 687 827 2067
intro 2068
dne 2069
mp 210 2064 2070
intro 2071
mp 688 827 827
intro 2073
intro 2074
mp 690 827 2075
intro 2076
dne 2077
mp 688 2072 2078
intro 2079
mp 690 827 1866
intro 2081
dne 2082
mp 566 2080 2083
intro 2084
mp 691 2085 827
mp 2018 827 2086
intro 2087
gen 2088
mp 693 2009 2089
intro 2090
dne 2091
intro 2092
intro 2093
gen 2094
mp 713 2006 2095
intro 2096
spec 561 1 827
subst 566 5 0 827 827
mp 560 2098 2099
mp 176 827 2100
intro 2101
intro 2102
intro 2103
gen 2104
gen 2105
mp 702 2097 2106
intro 2107
imp 345 83
imp 2109 83
imp 210 2110
imp 2111 83
imp 2112 83
imp 753 2113
imp 2114 83
imp 2115 83
all 2116
imp 2117 83
spec 2116 1 827
mp 685 2065 827
intro 2120
mp 688 1864 2121
intro 2122
mp 691 2119 2123
intro 2124
mp 2118 827 2125
intro 2126
dne 2127
intro 2128
intro 2129
gen 2130
mp 574 1401 2131
intro 2132
mp 577 827 2133
intro 2134
dne 2135
intro 2136
intro 2137
gen 2138
mp 697 2108 2139
intro 2140
imp 730 304
imp 1414 2142
spec 680 5 827
spec 2143 1 2144
mp 218 2145 827
mp 622 2146 827
intro 2147
gen 2148
intro 2149
gen 2150
mp 684 2141 2151
intro 2152
imp 115 83
imp 2154 304
spec 243 5 827
spec 2155 1 2156
= 154 17
imp 2158 83
all 2159
imp 2160 83
spec 166 5 827
= 715 17
imp 2163 83
all 2164
imp 2165 83
= 154 714
imp 2167 83
all 2168
imp 2169 83
= 250 1588
imp 2171 83
all 2172
imp 2173 83
imp 1634 254
imp 2174 2175
spec 1448 594 1449
spec 2176 5 2177
spec 676 5 827
mp 218 2179 827
mp 2170 2178 2180
= 715 594
imp 2182 83
all 2183
imp 2184 83
= 1589 714
imp 2186 83
all 2187
imp 2188 83
imp 1268 1634
imp 2189 2190
spec 1649 1284 1650
spec 2191 5 2192
= 1589 69
imp 2194 83
all 2195
imp 2196 83
imp 115 2197
imp 111 2198
spec 1697 1 1698
spec 149 5 2200
spec 2199 1 2201
mp 102 2202 827
mp 102 2203 827
mp 2185 2193 2204
mp 615 827 827
intro 2206
intro 2207
mp 621 827 2208
intro 2209
dne 2210
mp 615 2205 2211
mp 2166 2181 2212
mp 2161 2162 2213
intro 2214
mp 185 2157 2215
intro 2216
intro 2217
gen 2218
gen 2219
mp 681 2153 2220
intro 2221
s 990
+ 2223 1
= 2224 594
imp 2225 83
all 2226
imp 2227 83
= 7 2223
imp 2229 83
all 2230
imp 2231 83
* 51 17
s 2233
= 154 2234
imp 2235 83
all 2236
imp 2237 83
+ 2234 1
= 2239 5
imp 2240 83
all 2241
imp 2242 83
imp 2243 171
imp 2238 2244
imp 102 254
imp 1336 2246
all 2247
s 55
spec 119 178 827
spec 2248 2249 2250
spec 2245 1284 2251
= 178 2249
imp 261 171
spec 104 178 827
spec 2254 2249 2255
= 1 2223
= 2223 1
spec 15 1 827
spec 14 51 2259
+ 5 51
= 1 2261
= 2261 1
s 1035
+ 5 0
s 2265
= 2266 178
add0 1
law 2268
refl 2264
law 2270
subst 2267 1035 1 2269 2271
addS 1 0
law 2273
subst 2263 2264 178 2272 2274
refl 945
law 2276
subst 2262 945 178 2275 2277
= 2223 178
spec 56 1 827
refl 2249
law 2281
subst 2279 55 1 2280 2282
subst 2258 178 945 2278 2283
subst 2258 945 219 2260 2284
subst 2257 2249 219 2285 2282
subst 261 945 219 2260 2278
subst 261 219 2249 2286 2287
mp 2253 2256 2288
mp 2232 2252 2289
= 2239 714
imp 2291 83
all 2292
imp 2293 83
imp 1268 2243
imp 2294 2295
* 51 106
s 2297
+ 2298 1
= 2299 17
imp 2300 83
all 2301
imp 2302 83
= 2299 5
imp 2304 83
all 2305
imp 2306 83
imp 102 2307
imp 2303 2308
all 2309
spec 119 2249 827
spec 2310 1284 2311
spec 2296 1284 2312
= 2239 69
imp 2314 83
all 2315
imp 2316 83
imp 102 2317
imp 223 2318
imp 218 2319
= 2239 142
imp 2321 83
all 2322
imp 2323 83
imp 102 2324
imp 223 2325
imp 1414 2326
all 2327
all 2328
spec 670 51 827
spec 2329 1 2330
spec 2328 1 2331
spec 2320 1 2332
mp 206 2333 827
spec 1538 1 1543
mp 509 2335 1545
mp 206 2336 827
mp 275 2334 2337
spec 86 1 827
mp 86 2338 2339
mp 2228 2313 2340
= 1284 1284
= 594 1
imp 2343 1268
spec 104 1284 827
spec 2344 1284 2345
refl 1284
law 2347
mp 2342 2346 2348
mp 607 2341 2349
mp 2228 2290 2350
intro 2351
gen 2352
mp 677 2222 2353
intro 2354
= 660 1978
imp 2356 83
all 2357
imp 2358 83
* 366 106
s 2360
+ 2361 1
* 367 106
= 2362 2363
imp 2364 83
all 2365
imp 2366 83
+ 2363 1
= 2368 5
imp 2369 83
all 2370
imp 2371 83
= 2362 5
imp 2373 83
all 2374
imp 2375 83
imp 2372 2376
imp 2367 2377
* 1238 121
s 2379
+ 2380 1
= 2381 17
imp 2382 83
all 2383
imp 2384 83
= 2381 5
imp 2386 83
all 2387
imp 2388 83
imp 102 2389
imp 2385 2390
all 2391
* 249 5
s 142
spec 119 2394 827
spec 2392 2393 2395
spec 2378 70 2396
+ 140 51
+ 2398 1
= 2399 1978
imp 2400 83
all 2401
imp 2402 83
= 660 2398
imp 2404 83
all 2405
imp 2406 83
+ 2360 51
= 2362 2408
imp 2409 83
all 2410
imp 2411 83
+ 2408 1
= 2413 5
imp 2414 83
all 2415
imp 2416 83
imp 2417 2376
imp 2412 2418
+ 142 51
spec 2392 2420 2395
spec 2419 2393 2421
= 2394 2420
= 659 1
imp 2424 2376
spec 104 2394 827
spec 2425 2420 2426
* 5 106
+ 51 2428
= 1 2398
= 2398 1
+ 2428 51
* 17 121
+ 2433 1
+ 1 2433
= 2434 2435
spec 15 2428 827
spec 2436 51 2437
= 2398 945
* 121 1
* 1 121
= 2440 2441
spec 66 106 827
spec 2442 5 2443
refl 2420
law 2445
subst 2439 142 2428 2444 2446
subst 2431 2432 2429 2438 2447
subst 2430 2420 2429 2448 2446
s 2428
+ 2433 51
= 1 2451
= 2451 1
+ 2428 0
s 2454
+ 2433 0
s 2456
= 2457 178
add0 2428
law 2459
refl 2455
law 2461
subst 2458 2454 2428 2460 2462
addS 2428 0
law 2464
subst 2453 2455 2450 2463 2465
refl 2432
law 2467
subst 2452 2432 2450 2466 2468
= 659 178
refl 2394
law 2471
subst 2470 142 2428 2444 2472
subst 2424 2450 2432 2469 2473
subst 2424 2432 2429 2438 2474
subst 2424 2429 2420 2449 2475
mp 2423 2427 2476
mp 2407 2422 2477
+ 140 17
+ 2479 1
= 2480 1978
imp 2481 83
all 2482
imp 2483 83
= 2399 2479
imp 2485 83
all 2486
imp 2487 83
+ 2360 106
= 2413 2489
imp 2490 83
all 2491
imp 2492 83
+ 2489 1
= 2494 5
imp 2495 83
all 2496
imp 2497 83
imp 2498 2417
imp 2493 2499
+ 2379 51
+ 2501 1
= 2502 17
imp 2503 83
all 2504
imp 2505 83
= 2502 5
imp 2507 83
all 2508
imp 2509 83
imp 102 2510
imp 2506 2511
all 2512
+ 142 5
spec 119 2420 827
spec 2513 2514 2515
spec 2500 2393 2516
= 141 140
imp 2518 83
all 2519
imp 2520 83
+ 2360 1
= 2522 2360
imp 2523 83
all 2524
imp 2525 83
+ 2360 5
= 2413 2527
imp 2528 83
all 2529
imp 2530 83
imp 275 2531
imp 2526 2532
+ 2379 1
= 2534 2379
imp 2535 83
all 2536
imp 2537 83
+ 2379 17
+ 2539 1
+ 2379 5
= 2540 2541
imp 2542 83
all 2543
imp 2544 83
imp 102 2545
imp 2538 2546
all 2547
v n7
* 2549 366
+ 2550 1
= 2551 106
imp 2552 83
all 2553
imp 2554 83
+ 2550 17
+ 2556 1
= 2557 129
imp 2558 83
all 2559
imp 2560 83
imp 102 2561
imp 2555 2562
all 2563
all 2564
spec 138 142 827
spec 2565 142 2566
spec 2548 51 2567
spec 2533 5 2568
spec 86 142 827
mp 2521 2569 2570
mp 223 2571 827
mp 2488 2517 2572
= 2514 2393
= 2479 1
imp 2575 2498
spec 104 2514 827
spec 2576 2393 2577
+ 5 2428
= 1 1978
= 1978 1
+ 51 106
* 2582 5
+ 51 121
* 2584 17
= 2585 1
+ 990 142
+ 2233 140
= 2588 1
+ 5 142
+ 17 140
= 2591 25
refl 2590
law 2593
subst 2592 142 2428 2444 2594
+ 1 140
= 2588 2596
spec 56 5 827
refl 2587
law 2599
subst 2597 990 5 2598 2600
subst 2589 2590 2579 2595 2601
* 2584 1
+ 55 2440
= 2603 2604
spec 1013 106 1014
spec 2605 5 2606
subst 2586 2587 2579 2602 2607
= 1978 1522
= 364 1
+ 106 51
+ 1 121
= 122 2612
spec 15 106 827
spec 2613 51 2614
+ 121 51
= 1 2616
= 2616 1
+ 106 0
s 2619
+ 121 0
s 2621
= 2622 178
add0 106
law 2624
refl 2620
law 2626
subst 2623 2619 106 2625 2627
addS 106 0
law 2629
subst 2618 2620 249 2628 2630
refl 2611
law 2632
subst 2617 2611 249 2631 2633
subst 2610 2611 2582 2615 2634
refl 2393
law 2636
subst 2609 249 2582 2635 2637
subst 2581 2583 2579 2608 2638
subst 2580 2393 2579 2639 2637
+ 2428 5
spec 2436 5 2437
= 2479 42
refl 2514
law 2644
subst 2643 142 2428 2444 2645
subst 2575 2641 2579 2642 2646
subst 2575 2579 2393 2640 2647
mp 2574 2578 2648
mp 2484 2573 2649
mp 2403 2478 2650
mp 2359 2397 2651
= 1221 121
imp 2653 83
all 2654
imp 2655 83
= 2368 401
imp 2657 83
all 2658
imp 2659 83
imp 115 2660
imp 2656 2661
= 1240 366
imp 2663 83
all 2664
imp 2665 83
= 1320 1675
imp 2667 83
all 2668
imp 2669 83
imp 102 2670
imp 2666 2671
all 2672
s 2549
+ 2674 1
= 2675 106
imp 2676 83
all 2677
imp 2678 83
* 2674 17
+ 2680 1
= 2681 142
imp 2682 83
all 2683
imp 2684 83
imp 102 2685
imp 2679 2686
all 2687
all 2688
spec 151 249 827
spec 2689 17 2690
spec 2673 5 2691
spec 2662 1 2692
mp 465 2693 827
mp 102 2694 827
mp 1983 2652 2695
intro 2696
intro 2697
intro 2698
gen 2699
gen 2700
gen 2701
gen 2702
mp 671 2355 2703
intro 2704
= 17 51
imp 2706 83
imp 409 648
imp 2707 2708
imp 1432 2709
spec 652 5 827
spec 2710 1 2711
mp 552 2712 827
= 51 5
imp 206 1501
spec 174 51 827
spec 2715 5 2716
mp 218 2717 827
subst 345 5 51 827 2029
mp 2714 2718 2719
intro 2720
mp 647 2713 2721
spec 1563 1 1564
mp 171 2723 827
mp 172 2722 2724
intro 2725
intro 2726
intro 2727
gen 2728
gen 2729
mp 658 2705 2730
intro 2731
mp 574 827 827
intro 2733
intro 2734
mp 576 827 2735
intro 2736
dne 2737
spec 573 5 2738
mp 552 2739 827
mp 647 2740 827
mp 98 827 2741
intro 2742
intro 2743
intro 2744
intro 2745
gen 2746
gen 2747
mp 653 2732 2748
intro 2749
= 603 153
imp 2751 83
all 2752
imp 2753 83
s 153
+ 2755 1
= 2756 597
imp 2757 83
all 2758
imp 2759 83
imp 2760 83
imp 2754 2761
imp 2762 83
imp 2763 83
all 2764
imp 2765 83
imp 644 2766
all 2767
= 603 0
imp 2769 83
all 2770
imp 2771 83
= 219 597
imp 2773 83
all 2774
imp 2775 83
imp 2776 83
imp 2772 2777
imp 2778 83
imp 2779 83
all 2780
imp 2781 83
ind 644
spec 2780 0 827
mp 593 2784 827
intro 2785
mp 2782 2783 2786
= 603 364
imp 2788 83
all 2789
imp 2790 83
s 364
+ 2792 1
= 2793 597
imp 2794 83
all 2795
imp 2796 83
imp 2797 83
imp 2791 2798
imp 2799 83
imp 2800 83
all 2801
imp 2802 83
imp 730 2803
spec 640 5 827
spec 2804 1 2805
mp 622 2806 827
mp 638 827 2807
intro 2808
gen 2809
mp 643 827 2810
intro 2811
dne 2812
intro 2813
gen 2814
mp 2768 2787 2815
mp 645 2750 2816
intro 2817
= 1909 153
imp 2819 83
all 2820
imp 2821 83
s 6
* 2823 2823
= 2756 2824
imp 2825 83
all 2826
imp 2827 83
imp 2828 83
imp 2822 2829
imp 2830 83
spec 636 178 827
* 2755 2755
= 7 2833
imp 2834 83
all 2835
imp 2836 83
imp 2837 83
imp 1922 2838
imp 2839 83
= 8 1252
imp 2841 83
all 2842
imp 2843 83
= 597 1
imp 2844 2845
imp 1922 2846
spec 199 1925 827
spec 2847 6 2848
= 628 5
imp 2850 83
all 2851
imp 2852 83
imp 2853 83
= 8 249
imp 2855 83
all 2856
imp 2857 83
imp 2854 2858
spec 247 6 827
spec 2859 1925 2860
mp 2761 2861 827
mp 2822 2849 2862
mp 619 827 827
intro 2864
intro 2865
mp 621 827 2866
intro 2867
dne 2868
mp 619 2863 2869
spec 610 178 827
subst 2840 1925 6 2870 2871
mp 2831 2832 2872
intro 2873
mp 638 827 2874
intro 2875
spec 636 1 827
= 25 153
imp 2878 83
all 2879
imp 2880 83
imp 115 1268
imp 719 2882
= 1589 17
imp 2884 83
all 2885
imp 2886 83
imp 102 1634
imp 2887 2888
all 2889
spec 119 1284 827
spec 2890 5 2891
spec 2883 6 2892
mp 615 2893 2211
spec 96 5 827
mp 2881 2894 2895
mp 2754 827 2896
mp 2760 2897 827
intro 2898
mp 2763 2877 2899
intro 2900
mp 638 827 2901
intro 2902
mp 2761 2876 2903
intro 2904
dne 2905
intro 2906
gen 2907
gen 2908
mp 641 2818 2909
intro 2910
spec 86 1284 827
mp 607 827 2912
spec 601 1 827
mp 601 2913 2914
intro 2915
gen 2916
mp 611 2911 2917
intro 2918
s 1284
+ 1 1
+ 2920 2921
= 2922 1925
spec 599 2921 827
+ 5 5
+ 595 2925
= 2926 1
+ 1 1284
+ 1 2928
+ 51 2929
= 1 597
* 219 219
* 897 897
= 2933 1
+ 219 2928
spec 901 1 902
spec 900 2928 2936
* 1 219
+ 986 2938
* 51 897
* 5 897
+ 2940 2941
= 2942 1
+ 219 2938
+ 897 2941
= 2945 898
= 2941 1
+ 52 1284
* 5 51
+ 2949 594
+ 1 594
= 2950 2951
spec 53 1 827
refl 2948
law 2954
subst 2952 52 1 2953 2955
* 5 219
+ 2949 59
= 2957 2958
spec 74 1 827
spec 73 51 2960
spec 2959 1 2961
subst 2947 2948 2928 2956 2962
refl 2944
law 2964
subst 2946 2938 2928 2963 2965
+ 1 2941
= 2942 2967
= 2940 1
+ 586 990
= 2970 1
+ 51 55
+ 51 990
= 2973 219
refl 2972
law 2975
subst 2974 55 1 2280 2976
+ 1 990
= 2970 2978
refl 987
law 2980
subst 2979 586 51 976 2981
subst 2971 2972 219 2977 2982
spec 988 1 995
subst 2969 987 219 2983 2984
refl 2939
law 2986
subst 2968 986 219 2985 2987
subst 2943 2944 2935 2966 2988
spec 1013 1 1014
spec 1012 219 2990
subst 2934 2939 2935 2989 2991
subst 2934 2935 2930 2937 2992
* 219 178
* 897 6
= 2995 1010
refl 2994
law 2997
subst 2996 178 219 2287 2998
* 1 6
= 597 3000
refl 1925
law 3002
subst 3001 178 219 2287 3003
subst 2845 2994 2932 2999 3004
subst 2845 2932 2930 2993 3005
subst 2931 1925 2930 3006 3003
+ 51 1284
+ 3008 2921
+ 51 594
+ 3010 2925
= 3011 1
+ 1284 2921
+ 51 3013
+ 594 2925
+ 51 3015
= 3016 219
= 3015 1
+ 1284 1
+ 1 3019
+ 594 5
+ 5 3021
= 3022 8
= 603 2951
spec 15 1284 827
spec 3024 1 3025
refl 3020
law 3027
subst 3023 3019 2928 3026 3028
+ 594 8
+ 5 603
= 3030 3031
+ 714 8
+ 5 715
= 3033 3034
all 3035
spec 34 1284 827
spec 3036 1 3037
spec 3032 1 3038
subst 3018 3020 2929 3029 3039
refl 3014
law 3041
subst 3017 3013 2929 3040 3042
+ 3010 1
+ 51 603
= 3044 3045
spec 901 1284 902
spec 3046 2921 3047
subst 3012 3014 2930 3043 3048
+ 1 2925
= 2926 3050
= 595 1
+ 1284 51
spec 3024 51 3025
+ 594 51
= 1 3055
= 3055 1
+ 1284 0
s 3058
+ 594 0
s 3060
= 3061 178
add0 1284
law 3063
refl 3059
law 3065
subst 3062 3058 1284 3064 3066
addS 1284 0
law 3068
subst 3057 3059 2920 3067 3069
refl 3053
law 3071
subst 3056 3053 2920 3070 3072
subst 3052 3053 3008 3054 3073
refl 2922
law 3075
subst 3051 2920 3008 3074 3076
subst 2927 3009 2930 3049 3077
subst 2927 2930 1925 3007 3078
mp 2923 2924 3079
intro 3080
gen 3081
mp 602 2919 3082
intro 3083
+ 580 0
= 3085 0
spec 583 0 827
= 3085 1
+ 0 0
add0 0
law 3090
= 3085 1035
mul0 0
law 3093
refl 3085
law 3095
subst 3092 580 0 3094 3096
subst 3088 3089 0 3091 3097
mp 3086 3087 3098
intro 3099
mp 585 827 3100
= 925 586
spec 588 0 827
= 925 1
= 1 586
refl 586
law 3106
subst 3105 586 51 976 3107
subst 3104 51 586 3108 929
mp 3102 3103 3109
intro 3110
mp 590 3101 3111
intro 3112
mp 593 3084 3113
intro 3114
intro 1406
gen 3116
mp 579 3115 3117
intro 3118
imp 1189 408
imp 115 3120
spec 199 5 827
spec 3121 1 3122
imp 177 115
imp 1432 3124
spec 555 5 827
spec 3125 1 3126
mp 552 3127 827
mp 177 3128 827
mp 102 3123 3129
mp 698 2046 827
mp 189 3130 3131
mp 98 827 3132
intro 3133
subst 98 0 5 2030 827
intro 3135
= 48 17
imp 3137 83
all 3138
imp 3139 83
spec 561 5 827
subst 753 1 0 827 827
mp 3140 3141 3142
mp 344 3136 3143
subst 571 1 5 3144 1569
mp 98 827 3145
intro 3146
mp 177 3134 3147
intro 3148
dne 3149
mp 98 827 3150
intro 3151
subst 571 1 0 827 1569
subst 408 0 1 3153 827
intro 3154
mp 176 3155 2100
mp 98 827 3156
intro 3157
mp 698 3152 3158
intro 3159
dne 3160
intro 3161
intro 3162
gen 3163
gen 3164
mp 570 3119 3165
intro 3166
spec 49 1 827
* 0 5
= 1 3169
refl 48
law 3171
subst 3170 48 5 827 3172
subst 408 48 0 3168 3173
mp 344 827 3174
intro 3175
gen 3176
mp 559 827 3177
intro 3178
dne 3179
intro 3180
gen 3181
mp 562 3167 3182
intro 3183
= 488 17
imp 3185 83
all 3186
imp 3187 83
= 107 142
imp 3189 83
all 3190
imp 3191 83
= 122 140
imp 3193 83
all 3194
imp 3195 83
= 141 5
imp 3197 83
all 3198
imp 3199 83
imp 3200 1706
imp 3196 3201
= 1683 17
imp 3203 83
all 3204
imp 3205 83
= 1683 5
imp 3207 83
all 3208
imp 3209 83
imp 102 3210
imp 3206 3211
all 3212
spec 119 17 827
spec 3213 70 3214
spec 3202 5 3215
= 122 401
imp 3217 83
all 3218
imp 3219 83
imp 275 3220
spec 547 17 827
spec 3221 1 3222
mp 176 827 1557
intro 3224
mp 1507 1513 3225
mp 275 3223 3226
mp 3192 3216 3227
= 142 1
imp 3229 3200
spec 104 70 827
spec 3230 5 3231
mp 549 3232 827
mp 3188 3228 3233
intro 3234
* 17 0
mul0 17
law 3237
= 142 326
refl 70
law 3240
subst 3239 1 0 827 3241
subst 3229 3236 0 3238 3242
= 1 142
subst 3244 70 5 827 3241
subst 408 70 0 3243 3245
mp 344 827 3246
intro 3247
mp 177 3235 3248
mp 111 827 3249
intro 3250
gen 3251
mp 551 827 3252
intro 3253
dne 3254
intro 3255
intro 3256
gen 3257
gen 3258
mp 556 3184 3259
intro 3260
* 17 51
+ 3262 1
= 3263 69
imp 3264 83
all 3265
imp 3266 83
= 25 3262
imp 3268 83
all 3269
imp 3270 83
* 106 51
= 107 3272
imp 3273 83
all 3274
imp 3275 83
+ 3272 1
= 3277 5
imp 3278 83
all 3279
imp 3280 83
imp 3281 115
imp 3276 3282
= 122 17
imp 3284 83
all 3285
imp 3286 83
imp 102 1706
imp 3287 3288
all 3289
spec 119 5 827
spec 3290 2949 3291
spec 3283 59 3292
= 5 2949
imp 408 115
spec 104 5 827
spec 3295 2949 3296
= 1 3262
refl 2949
law 3299
subst 3298 2949 5 1571 3300
mp 3294 3297 3301
mp 3271 3293 3302
= 3277 142
imp 3304 83
all 3305
imp 3306 83
imp 275 3307
imp 1779 3308
= 141 401
imp 3310 83
all 3311
imp 3312 83
imp 102 3313
imp 1783 3314
all 3315
spec 1697 5 1698
spec 3316 51 3317
spec 3309 1 3318
mp 1656 3319 1717
mp 275 3320 827
mp 3267 3303 3321
intro 3322
gen 3323
gen 3324
mp 548 3261 3325
intro 3326
imp 504 344
= 528 121
imp 3329 83
imp 513 3330
imp 3331 83
imp 3332 83
all 3333
imp 3334 83
imp 509 3335
imp 3336 83
imp 3328 3337
imp 3338 83
= 515 121
imp 3340 83
all 3341
imp 3342 83
imp 189 3343
imp 3343 189
imp 3345 83
imp 3344 3346
imp 3347 83
imp 3339 3348
imp 509 3349
= 528 366
imp 3351 83
imp 513 3352
imp 3353 83
imp 3354 83
all 3355
imp 3356 83
imp 509 3357
imp 3358 83
imp 3328 3359
imp 3360 83
= 515 366
imp 3362 83
all 3363
imp 3364 83
imp 189 3365
imp 3365 189
imp 3367 83
imp 3366 3368
imp 3369 83
imp 3361 3370
imp 509 3371
all 3372
= 426 1238
imp 3374 83
imp 424 3375
imp 3376 83
imp 3377 83
all 3378
imp 3379 83
imp 325 3380
imp 3381 83
imp 420 3382
imp 3383 83
= 488 1238
imp 3385 83
all 3386
imp 3387 83
imp 189 3388
imp 3388 189
imp 3390 83
imp 3389 3391
imp 3392 83
imp 3384 3393
imp 325 3394
all 3395
all 3396
spec 502 17 827
spec 3397 201 3398
spec 3373 1 3399
spec 3350 5 3400
spec 281 51 827
mp 509 3401 3402
mp 526 3403 827
intro 3404
gen 3405
gen 3406
gen 3407
mp 541 3327 3408
intro 3409
= 488 425
imp 3411 83
all 3412
imp 3413 83
= 141 391
imp 3415 83
all 3416
imp 3417 83
imp 1630 3200
imp 3418 3419
= 2522 17
imp 3421 83
all 3422
imp 3423 83
= 2522 5
imp 3425 83
all 3426
imp 3427 83
imp 102 3428
imp 3424 3429
all 3430
spec 119 70 827
spec 3431 69 3432
spec 3420 106 3433
spec 1800 1 1817
spec 3315 5 3435
mp 1779 3436 1820
mp 189 3437 827
mp 3414 3434 3438
= 106 0
imp 3440 176
= 219 121
imp 3442 83
all 3443
imp 3444 83
imp 406 83
all 3446
imp 3447 83
imp 3445 3448
imp 3449 83
imp 3441 3450
imp 3451 83
all 404
imp 3453 83
imp 3452 3454
= 305 1238
imp 3456 83
imp 304 3457
imp 3458 83
imp 3459 83
all 3460
imp 3461 83
imp 223 3462
imp 3463 83
imp 451 3464
imp 3465 83
all 3457
imp 3467 83
imp 3466 3468
all 3469
spec 460 106 827
spec 3470 17 3471
spec 3455 5 3472
mp 437 3473 827
mp 1617 3439 3474
intro 3475
mp 493 827 3476
= 365 142
imp 3478 83
all 3479
imp 3480 83
= 1221 140
imp 3482 83
all 3483
imp 3484 83
imp 3200 1235
imp 3485 3486
spec 1251 70 1253
spec 3487 106 3488
* 106 153
+ 3490 1
= 3491 142
imp 3492 83
all 3493
imp 3494 83
= 365 3490
imp 3496 83
all 3497
imp 3498 83
* 121 249
= 1221 3500
imp 3501 83
all 3502
imp 3503 83
+ 3500 1
= 3505 5
imp 3506 83
all 3507
imp 3508 83
imp 3509 1235
imp 3504 3510
spec 1251 478 1253
spec 3511 70 3512
* 121 6
= 1221 3514
imp 3515 83
all 3516
imp 3517 83
imp 3452 3518
imp 3445 3519
= 1240 478
imp 3521 83
all 3522
imp 3523 83
imp 3466 3524
imp 223 3525
all 3526
spec 486 106 827
spec 3527 17 3528
spec 3520 5 3529
mp 325 3530 827
mp 437 3531 827
mp 3499 3513 3532
= 3505 401
imp 3534 83
all 3535
imp 3536 83
imp 254 3537
imp 1783 3538
spec 1800 6 1817
spec 3539 1 3540
mp 1779 3541 1820
imp 189 83
spec 243 1 827
spec 242 5 3544
mp 3543 3545 827
mp 171 3542 3546
mp 3495 3533 3547
mp 3481 3489 3548
mp 492 3549 827
mp 1209 1210 3550
intro 3551
dne 3552
intro 3553
mp 494 3477 3554
intro 3555
intro 3556
intro 3557
gen 3558
gen 3559
gen 3560
gen 3561
mp 503 3410 3562
intro 3563
mp 452 827 827
intro 3565
intro 3566
mp 454 827 3567
intro 3568
dne 3569
mp 223 3570 827
+ 5 425
s 3572
+ 3573 1
= 3574 3490
imp 3575 83
all 3576
imp 3577 83
= 365 3573
imp 3579 83
all 3580
imp 3581 83
+ 17 391
s 3583
= 1221 3584
imp 3585 83
all 3586
imp 3587 83
+ 3584 1
= 3589 5
imp 3590 83
all 3591
imp 3592 83
imp 3593 1235
imp 3588 3594
+ 1 69
s 3596
spec 1251 3597 1253
spec 3595 478 3598
= 249 3597
imp 2610 1235
spec 104 249 827
spec 3601 3597 3602
= 364 178
= 121 1
+ 425 5
= 3606 1
+ 1 1519
= 1 3572
= 3572 8
* 1 106
= 326 3611
spec 66 17 827
spec 3612 5 3613
refl 3596
law 3615
subst 3610 69 1519 3614 3616
subst 3609 3596 3608 3617 3616
+ 1519 1
* 17 106
+ 3620 1
+ 1 3620
= 3621 3622
spec 15 1519 827
spec 3623 1 3624
= 3606 13
refl 305
law 3627
subst 3626 69 1519 3614 3628
subst 3607 3619 3608 3625 3629
subst 3607 3608 3596 3618 3630
= 1 3606
subst 3632 305 106 827 3628
subst 3605 305 3596 3631 3633
refl 249
law 3635
subst 3604 106 3596 3634 3636
mp 3600 3603 3637
mp 3582 3599 3638
+ 106 425
+ 3640 1
= 3641 3490
imp 3642 83
all 3643
imp 3644 83
= 3574 3640
imp 3646 83
all 3647
imp 3648 83
+ 121 391
= 3589 3650
imp 3651 83
all 3652
imp 3653 83
+ 3650 1
= 3655 5
imp 3656 83
all 3657
imp 3658 83
imp 3659 3593
imp 3654 3660
* 366 121
+ 106 3662
s 3663
+ 3664 1
= 3665 17
imp 3666 83
all 3667
imp 3668 83
= 3665 5
imp 3670 83
all 3671
imp 3672 83
imp 102 3673
imp 3669 3674
all 3675
+ 17 69
spec 119 3597 827
spec 3676 3677 3678
spec 3661 478 3679
= 426 425
imp 3681 83
all 3682
imp 3683 83
= 154 121
imp 3685 83
all 3686
imp 3687 83
+ 121 5
= 3589 3689
imp 3690 83
all 3691
imp 3692 83
imp 1630 3693
imp 3688 3694
+ 106 17
s 3696
+ 3697 1
+ 366 5
= 3698 3699
imp 3700 83
all 3701
imp 3702 83
imp 102 3703
imp 390 3704
all 3705
spec 476 1 827
spec 475 17 3707
spec 3706 69 3708
spec 3695 69 3709
mp 304 3710 827
spec 86 69 827
mp 3684 3711 3712
mp 3649 3680 3713
= 3677 478
= 3640 1
imp 3716 3659
spec 104 3677 827
spec 3717 478 3718
+ 1519 17
= 1 3490
= 3490 1
* 17 897
+ 51 17
* 106 3724
= 3725 1
+ 17 1519
+ 1 106
= 107 3728
spec 15 17 827
spec 3729 1519 3730
+ 3262 69
+ 3272 425
= 3733 1
= 3640 107
refl 3677
law 3736
subst 3735 69 1519 3614 3737
+ 1 425
= 3733 3739
spec 53 17 827
refl 3732
law 3742
subst 3740 3262 17 3741 3743
subst 3734 3677 3727 3738 3744
* 106 219
+ 3272 326
= 3746 3747
* 121 8
+ 401 2440
= 3749 3750
all 3751
spec 74 17 827
spec 3752 51 3753
spec 3748 5 3754
subst 3726 3732 3727 3745 3755
subst 3726 3727 3720 3731 3756
= 3490 326
= 153 1
= 25 42
spec 15 5 827
spec 3760 51 3761
+ 17 51
= 1 3763
= 3763 1
+ 17 0
s 3766
= 3767 178
add0 5
law 3769
refl 2266
law 3771
subst 3768 2265 5 3770 3772
addS 5 0
law 3774
subst 3765 2266 6 3773 3775
refl 2261
law 3777
subst 3764 2261 6 3776 3778
subst 3759 2261 897 3762 3779
refl 478
law 3781
subst 3758 6 897 3780 3782
subst 3722 3723 3720 3757 3783
subst 3721 478 3720 3784 3782
subst 3716 3727 3720 3731 3738
subst 3716 3720 478 3785 3786
mp 3715 3719 3787
mp 3645 3714 3788
mp 3578 3639 3789
intro 3790
mp 306 827 827
intro 3792
intro 3793
mp 308 827 3794
intro 3795
dne 3796
mp 306 3791 3797
intro 3798
mp 304 827 827
intro 3800
intro 3801
mp 308 827 3802
intro 3803
dne 3804
mp 304 3799 3805
intro 3806
mp 309 3807 827
mp 3499 827 3808
intro 3809
gen 3810
mp 311 3571 3811
intro 3812
dne 3813
intro 3814
intro 3815
gen 3816
gen 3817
gen 3818
mp 487 3564 3819
intro 3820
+ 364 17
+ 3822 1
= 3823 129
imp 3824 83
all 3825
imp 3826 83
= 467 3822
imp 3828 83
all 3829
imp 3830 83
+ 366 106
s 3832
+ 3833 1
+ 367 106
= 3834 3835
imp 3836 83
all 3837
imp 3838 83
+ 3835 1
= 3840 5
imp 3841 83
all 3842
imp 3843 83
= 3834 5
imp 3845 83
all 3846
imp 3847 83
imp 3844 3848
imp 3839 3849
+ 1238 121
s 3851
+ 3852 1
= 3853 17
imp 3854 83
all 3855
imp 3856 83
= 3853 5
imp 3858 83
all 3859
imp 3860 83
imp 102 3861
imp 3857 3862
all 3863
+ 249 5
s 129
spec 119 3866 827
spec 3864 3865 3867
spec 3850 25 3868
= 3866 3865
= 466 1
imp 3871 3848
spec 104 3866 827
spec 3872 3865 3873
= 1 3822
s 122
= 365 3876
spec 11 106 827
spec 3877 5 3878
refl 3865
law 3880
subst 3875 3865 3866 3879 3881
mp 3870 3874 3882
mp 3831 3869 3883
= 3840 3689
imp 3885 83
all 3886
imp 3887 83
imp 115 3888
imp 2656 3889
+ 1239 17
+ 3891 1
= 3892 3699
imp 3893 83
all 3894
imp 3895 83
imp 102 3896
imp 2666 3897
all 3898
+ 2674 17
+ 3900 1
= 3901 129
imp 3902 83
all 3903
imp 3904 83
imp 102 3905
imp 2679 3906
all 3907
all 3908
spec 138 249 827
spec 3909 17 3910
spec 3899 5 3911
spec 3890 1 3912
mp 465 3913 827
mp 102 3914 827
mp 3827 3884 3915
intro 3916
intro 3917
gen 3918
gen 3919
gen 3920
gen 3921
mp 477 3821 3922
intro 3923
imp 338 83
all 3925
= 1 121
imp 344 3927
= 347 366
imp 3929 83
all 3930
imp 3931 83
imp 3932 83
imp 241 3933
imp 3934 83
imp 223 3935
imp 3936 83
imp 3928 3937
imp 3938 83
imp 3939 83
all 3940
imp 3941 83
spec 362 17 827
spec 3942 5 3943
spec 428 1 827
imp 3440 319
= 1626 366
imp 3947 83
imp 400 3948
imp 3949 83
imp 3950 83
all 3951
imp 3952 83
imp 3445 3953
imp 3954 83
imp 3946 3955
imp 3956 83
imp 3440 3927
+ 2440 5
= 3959 366
imp 3960 83
all 3961
imp 3962 83
imp 3963 83
imp 424 3964
imp 3965 83
imp 3445 3966
imp 3967 83
imp 3958 3968
imp 3969 83
imp 3970 427
imp 3957 3971
= 121 0
imp 3973 344
= 219 366
imp 3975 83
all 3976
imp 3977 83
= 7 1238
imp 3979 83
all 3980
imp 3981 83
= 1689 1238
imp 3983 83
imp 3982 3984
imp 3985 83
imp 3986 83
all 3987
imp 3988 83
imp 3978 3989
imp 3990 83
imp 3974 3991
imp 3992 83
= 1 366
imp 3973 3994
* 366 1
+ 3996 5
= 3997 1238
imp 3998 83
all 3999
imp 4000 83
imp 4001 83
imp 400 4002
imp 4003 83
imp 3978 4004
imp 4005 83
imp 3995 4006
imp 4007 83
imp 4008 403
imp 3993 4009
all 4010
= 426 2549
imp 4012 83
imp 424 4013
imp 4014 83
imp 4015 83
all 4016
imp 4017 83
imp 325 4018
imp 4019 83
imp 420 4020
imp 4021 83
= 1 1238
imp 319 4023
= 327 2549
imp 4025 83
all 4026
imp 4027 83
imp 4028 83
imp 304 4029
imp 4030 83
imp 325 4031
imp 4032 83
imp 4024 4033
imp 4034 83
imp 4035 3456
imp 4022 4036
all 4037
all 4038
spec 449 106 827
spec 4039 17 4040
spec 4011 5 4041
spec 3972 1 4042
mp 437 4043 827
mp 338 4044 827
mp 306 3945 4045
intro 4046
mp 1617 827 4047
intro 4048
gen 4049
mp 3926 3944 4050
intro 4051
dne 4052
intro 4053
gen 4054
gen 4055
gen 4056
mp 461 3924 4057
intro 4058
imp 3970 430
imp 3957 4060
imp 3445 4061
imp 4008 406
imp 3993 4063
imp 3978 4064
all 4065
imp 4035 3459
imp 4022 4067
imp 325 4068
all 4069
all 4070
spec 443 106 827
spec 4071 17 4072
spec 4066 5 4073
spec 4062 1 4074
imp 1533 83
= 2 106
imp 4077 83
all 4078
imp 4079 83
spec 1509 17 1510
spec 91 17 827
mp 4080 4081 4082
subst 176 0 17 827 1556
mp 319 827 4084
intro 4085
mp 4076 4083 4086
mp 325 4075 4087
mp 437 4088 827
mp 338 4089 827
mp 308 4090 3794
intro 4091
dne 4092
mp 306 827 4093
intro 4094
mp 321 827 827
intro 4096
intro 4097
mp 337 827 4098
intro 4099
dne 4100
mp 319 4101 827
spec 3 1 827
spec 49 5 827
= 425 1522
refl 69
law 4106
subst 4105 17 0 827 4107
subst 1721 3169 0 4104 4108
subst 3626 69 0 4109 3628
subst 3607 2 1 4103 4110
subst 3607 1 106 4102 4111
mp 306 827 4112
intro 4113
mp 1514 4095 4114
intro 4115
dne 4116
intro 4117
intro 4118
gen 4119
gen 4120
gen 4121
gen 4122
mp 450 4059 4123
intro 4124
mp 434 827 827
intro 4126
intro 4127
mp 436 827 4128
intro 4129
dne 4130
mp 325 4131 827
= 3606 121
imp 4133 83
imp 3688 4134
imp 4135 83
+ 2440 17
= 4137 366
imp 4138 83
all 4139
imp 4140 83
imp 4141 83
imp 3688 4142
imp 4143 83
imp 390 4139
imp 4145 83
+ 3662 1
= 4147 1238
imp 4148 83
imp 3982 4149
imp 4150 83
= 106 1
imp 1562 83
imp 4152 4153
= 154 366
imp 4155 83
all 4156
imp 4157 83
+ 391 5
= 4159 366
imp 4160 83
imp 4158 4161
imp 4162 83
= 250 1238
imp 4164 83
all 4165
imp 4166 83
+ 3662 17
= 4168 1238
imp 4169 83
imp 4167 4170
imp 4171 83
+ 1675 1
= 4173 1238
imp 4174 83
imp 3982 4175
imp 4176 83
= 121 5
imp 4178 409
imp 4179 83
imp 4177 4180
imp 4172 4181
= 365 2549
imp 4183 83
all 4184
imp 4185 83
* 1238 366
+ 4187 106
= 4188 2549
imp 4189 83
imp 4186 4190
imp 4191 83
= 7 2549
imp 4193 83
all 4194
imp 4195 83
* 1238 5
+ 4197 1
= 4198 2549
imp 4199 83
imp 4196 4200
imp 4201 83
= 366 5
imp 4152 83
imp 4203 4204
imp 4205 83
imp 4202 4206
imp 4192 4207
all 4208
v n8
= 250 4210
imp 4211 83
all 4212
imp 4213 83
* 2549 1238
+ 4215 17
= 4216 4210
imp 4217 83
imp 4214 4218
imp 4219 83
= 7 4210
imp 4221 83
all 4222
imp 4223 83
* 2549 5
+ 4225 1
= 4226 4210
imp 4227 83
imp 4224 4228
imp 4229 83
= 1238 5
imp 4231 409
imp 4232 83
imp 4230 4233
imp 4220 4234
all 4235
all 4236
v n9
= 250 4238
imp 4239 83
all 4240
imp 4241 83
* 4210 106
+ 4243 17
= 4244 4238
imp 4245 83
imp 4242 4246
imp 4247 83
= 7 4238
imp 4249 83
all 4250
imp 4251 83
* 4210 5
+ 4253 1
= 4254 4238
imp 4255 83
imp 4252 4256
imp 4257 83
imp 4258 411
imp 4248 4259
all 4260
all 4261
all 4262
v n10
= 392 4264
imp 4265 83
imp 390 4266
imp 4267 83
= 402 4264
imp 4269 83
imp 400 4270
imp 4271 83
imp 4272 411
imp 4268 4273
all 4274
all 4275
all 4276
all 4277
spec 418 366 827
spec 4278 121 4279
spec 4263 106 4280
spec 4237 5 4281
spec 4209 1 4282
spec 4182 17 4283
mp 4163 4284 827
mp 4146 4285 827
mp 1562 827 827
intro 4287
intro 4288
mp 4154 4286 4289
intro 4290
dne 4291
subst 4151 5 17 4292 827
intro 4293
mp 390 827 827
mp 4138 4295 827
intro 4296
mp 4146 4294 4297
mp 396 827 4298
intro 4299
gen 4300
mp 4140 827 4301
intro 4302
dne 4303
intro 4304
mp 4141 827 827
intro 4306
intro 4307
mp 4143 827 4308
intro 4309
dne 4310
mp 4141 4305 4311
intro 4312
mp 3688 827 827
intro 4314
intro 4315
mp 4143 827 4316
intro 4317
dne 4318
mp 3688 4313 4319
intro 4320
= 5 121
imp 3440 4322
imp 3445 4144
imp 4324 83
imp 4323 4325
mp 4324 827 827
intro 4327
intro 4328
mp 4326 827 4329
intro 4330
dne 4331
mp 3445 4332 827
mp 4144 4321 4333
intro 4334
mp 427 827 827
intro 4336
intro 4337
mp 429 827 4338
intro 4339
dne 4340
mp 427 4335 4341
intro 4342
mp 424 827 827
intro 4344
intro 4345
mp 429 827 4346
intro 4347
dne 4348
mp 424 4343 4349
intro 4350
mp 430 4351 827
mp 4136 827 4352
intro 4353
gen 4354
mp 432 4132 4355
intro 4356
dne 4357
intro 4358
intro 4359
intro 4360
gen 4361
gen 4362
gen 4363
gen 4364
mp 444 4125 4365
intro 4366
= 366 178
imp 4368 83
all 4369
spec 276 121 827
= 219 249
imp 4372 83
all 4373
imp 4374 83
= 219 364
imp 4376 83
all 4377
imp 4378 83
imp 1295 275
imp 4379 4380
spec 1541 153 1542
spec 4381 121 4382
imp 91 281
spec 160 0 827
spec 4384 17 4385
mp 4080 4386 4082
mp 4375 4383 4387
intro 4295
intro 4389
mp 395 827 4390
intro 4391
dne 4392
mp 390 4388 4393
mp 3978 4371 4394
= 121 17
imp 407 83
imp 4396 4397
imp 4398 83
= 365 6
imp 4400 83
all 4401
imp 4402 83
* 178 121
+ 4404 106
= 4405 1238
imp 4406 83
imp 4403 4407
imp 4408 83
* 178 17
+ 4410 5
= 4411 1238
imp 4412 83
imp 158 4413
imp 4414 83
= 107 366
imp 4416 83
all 4417
imp 4418 83
= 1801 5
imp 4420 83
all 4421
imp 4422 83
= 8 1238
imp 4424 83
all 4425
imp 4426 83
= 366 1
imp 4427 4428
imp 4423 4429
spec 199 121 827
spec 4430 17 4431
* 6 106
+ 4433 17
= 4434 2549
+ 58 121
= 4436 2549
imp 4437 1711
imp 4435 4438
imp 1443 4439
= 365 249
imp 4441 83
all 4442
imp 4443 83
* 153 5
+ 4445 106
= 4446 4210
* 153 1
+ 4448 366
= 4449 4210
imp 4450 189
imp 4447 4451
imp 4444 4452
all 4453
= 1221 364
imp 4455 83
all 4456
imp 4457 83
+ 2393 121
= 4459 4238
+ 287 17
= 4461 4238
imp 4462 189
imp 4460 4463
imp 4458 4464
all 4465
all 4466
= 373 4264
= 376 4264
imp 4469 189
imp 4468 4470
imp 371 4471
all 4472
all 4473
all 4474
v n11
= 373 4476
= 376 4476
imp 4478 189
imp 4477 4479
imp 371 4480
all 4481
all 4482
all 4483
all 4484
spec 385 1238 827
spec 4485 1 4486
spec 4475 5 4487
spec 4467 106 4488
spec 4454 17 4489
spec 4440 121 4490
mp 158 4491 827
mp 4412 4492 827
mp 4406 4493 827
mp 1687 4432 4494
= 1221 153
imp 4496 83
all 4497
imp 4498 83
* 6 366
+ 4500 121
= 4501 2549
+ 58 17
= 4503 2549
imp 4504 4427
imp 4502 4505
imp 4499 4506
= 1240 249
imp 4508 83
all 4509
imp 4510 83
+ 4445 366
= 4512 4210
+ 4448 106
= 4514 4210
imp 4515 189
imp 4513 4516
imp 4511 4517
all 4518
= 2675 364
imp 4520 83
all 4521
imp 4522 83
+ 2393 1238
= 4524 4238
imp 4525 4463
imp 4523 4526
all 4527
all 4528
spec 4475 106 4487
spec 4529 5 4530
spec 4519 121 4531
spec 4507 17 4532
mp 4403 4533 827
mp 4406 4534 827
mp 4412 4535 827
mp 4419 4495 4536
mp 4396 827 4537
+ 4404 5
= 4405 4539
= 2612 42
imp 4541 4396
+ 1 366
= 4543 13
imp 4544 4203
all 4545
spec 46 106 827
spec 4546 5 4547
spec 4542 4404 4548
= 4501 1
= 2549 1
= 4434 4503
refl 121
law 4553
subst 3994 121 17 4537 4554
refl 4411
law 4556
subst 4552 17 121 4555 4557
= 1 4434
subst 4559 4411 1238 827 4557
subst 4551 4411 4539 4558 4560
subst 4550 1238 4539 4561 827
mp 4540 4549 4562
mp 407 4538 4563
intro 4564
intro 4565
mp 4412 827 827
intro 4567
intro 4568
mp 4414 827 4569
intro 4570
dne 4571
mp 4412 4566 4572
intro 4573
mp 158 827 827
intro 4575
intro 4576
mp 4414 827 4577
intro 4578
dne 4579
mp 158 4574 4580
intro 4581
+ 3611 17
= 4583 2549
imp 4584 83
imp 254 4585
imp 4586 83
subst 4587 366 178 827 827
mp 4415 4582 4588
intro 4589
mp 4406 827 827
intro 4591
intro 4592
mp 4408 827 4593
intro 4594
dne 4595
mp 4406 4590 4596
intro 4597
mp 4403 827 827
intro 4599
intro 4600
mp 4408 827 4601
intro 4602
dne 4603
mp 4403 4598 4604
intro 4605
* 1 366
+ 4607 121
= 4608 2549
imp 4609 83
imp 1235 4610
imp 4611 83
subst 4612 366 178 827 827
mp 4409 4606 4613
mp 4399 827 4614
intro 4615
gen 4616
mp 4370 4395 4617
intro 4618
dne 4619
intro 4620
intro 4621
gen 4622
gen 4623
gen 4624
gen 4625
gen 4626
gen 4627
mp 419 4367 4628
intro 4629
+ 1306 121
s 4631
+ 4632 1
= 4633 4631
imp 4634 83
all 4635
imp 4636 83
spec 166 373 827
* 367 5
+ 4639 106
+ 4640 1
= 4641 4631
imp 4642 83
all 4643
imp 4644 83
= 4633 4640
imp 4646 83
all 4647
imp 4648 83
* 1239 106
+ 4650 366
s 4651
+ 4652 1
+ 1319 121
= 4653 4654
imp 4655 83
all 4656
imp 4657 83
+ 4654 1
= 4659 5
imp 4660 83
all 4661
imp 4662 83
= 4653 5
imp 4664 83
all 4665
imp 4666 83
imp 4663 4667
imp 4658 4668
* 2674 121
+ 4670 1238
s 4671
+ 4672 1
= 4673 17
imp 4674 83
all 4675
imp 4676 83
= 4673 5
imp 4678 83
all 4679
imp 4680 83
imp 102 4681
imp 4677 4682
all 4683
s 373
spec 119 4685 827
spec 4684 376 4686
spec 4669 373 4687
+ 1306 367
+ 4689 1
= 4690 4640
imp 4691 83
all 4692
imp 4693 83
= 4633 4689
imp 4695 83
all 4696
imp 4697 83
+ 4650 1239
= 4653 4699
imp 4700 83
all 4701
imp 4702 83
+ 4699 1
= 4704 5
imp 4705 83
all 4706
imp 4707 83
imp 4708 4667
imp 4703 4709
+ 372 364
spec 4684 4711 4686
spec 4710 376 4712
+ 1306 364
+ 4714 1
= 4715 4689
imp 4716 83
all 4717
imp 4718 83
= 4633 4714
imp 4720 83
all 4721
imp 4722 83
+ 4650 367
= 4653 4724
imp 4725 83
all 4726
imp 4727 83
+ 4724 1
= 4729 5
imp 4730 83
all 4731
imp 4732 83
imp 4733 4667
imp 4728 4734
+ 372 249
spec 4684 4736 4686
spec 4735 4711 4737
= 4685 4736
= 4632 1
imp 4740 4667
spec 104 4685 827
spec 4741 4736 4742
= 1 4714
addS 372 106
law 4745
refl 4736
law 4747
subst 4744 4736 4685 4746 4748
mp 4739 4743 4749
mp 4723 4738 4750
= 1307 1306
imp 4752 83
all 4753
imp 4754 83
+ 4650 1
= 4756 4650
imp 4757 83
all 4758
imp 4759 83
+ 4650 5
= 4729 4761
imp 4762 83
all 4763
imp 4764 83
imp 1235 4765
imp 4760 4766
+ 4670 1
= 4768 4670
imp 4769 83
all 4770
imp 4771 83
+ 4670 17
+ 4773 1
+ 4670 5
= 4774 4775
imp 4776 83
all 4777
imp 4778 83
imp 102 4779
imp 4772 4780
all 4781
s 4210
* 4783 366
+ 4784 1
= 4785 106
imp 4786 83
all 4787
imp 4788 83
+ 4784 17
+ 4790 1
= 4791 129
imp 4792 83
all 4793
imp 4794 83
imp 102 4795
imp 4789 4796
all 4797
all 4798
spec 138 372 827
spec 4799 372 4800
spec 4782 249 4801
spec 4767 364 4802
spec 86 372 827
mp 4755 4803 4804
mp 371 4805 827
mp 4719 4751 4806
mp 4698 4713 4807
+ 4639 1
= 4809 4640
imp 4810 83
all 4811
imp 4812 83
= 4690 4639
imp 4814 83
all 4815
imp 4816 83
= 4704 1319
imp 4818 83
all 4819
imp 4820 83
= 1320 5
imp 4822 83
all 4823
imp 4824 83
imp 4825 4708
imp 4821 4826
+ 4670 2674
+ 4828 1
= 4829 17
imp 4830 83
all 4831
imp 4832 83
= 4829 5
imp 4834 83
all 4835
imp 4836 83
imp 102 4837
imp 4833 4838
all 4839
spec 119 4711 827
spec 4840 375 4841
spec 4827 376 4842
* 367 153
+ 4844 1
= 4845 4639
imp 4846 83
all 4847
imp 4848 83
= 4690 4844
imp 4850 83
all 4851
imp 4852 83
* 1239 249
= 4704 4854
imp 4855 83
all 4856
imp 4857 83
+ 4854 1
= 4859 5
imp 4860 83
all 4861
imp 4862 83
imp 4863 4708
imp 4858 4864
* 364 6
spec 4840 4866 4841
spec 4865 375 4867
= 4711 4866
= 4689 1
imp 4870 4708
spec 104 4711 827
spec 4871 4866 4872
= 1 4844
mulS 364 5
law 4875
refl 4866
law 4877
subst 4874 4866 4711 4876 4878
mp 4869 4873 4879
mp 4853 4868 4880
= 1221 367
imp 4882 83
all 4883
imp 4884 83
= 1240 1239
imp 4886 83
all 4887
imp 4888 83
* 1239 5
= 4859 4890
imp 4891 83
all 4892
imp 4893 83
imp 254 4894
imp 4889 4895
= 2675 2674
imp 4897 83
all 4898
imp 4899 83
* 2674 5
= 2681 4901
imp 4902 83
all 4903
imp 4904 83
imp 102 4905
imp 4900 4906
all 4907
+ 4783 1
= 4909 106
imp 4910 83
all 4911
imp 4912 83
* 4783 17
+ 4914 1
= 4915 142
imp 4916 83
all 4917
imp 4918 83
imp 102 4919
imp 4913 4920
all 4921
all 4922
spec 151 364 827
spec 4923 364 4924
spec 4908 6 4925
spec 4896 1 4926
spec 86 364 827
mp 4885 4927 4928
mp 171 4929 827
mp 4849 4881 4930
mp 4817 4843 4931
= 376 376
spec 4811 17 827
refl 376
law 4935
mp 4933 4934 4936
intro 4937
mp 4813 4932 4938
mp 4694 4808 4939
mp 4649 4688 4940
= 376 373
= 4640 1
imp 4943 4663
spec 104 376 827
spec 4944 373 4945
= 1 4631
refl 373
law 4948
subst 4947 373 366 827 4949
subst 4943 366 373 4950 827
mp 4942 4946 4951
mp 4645 4941 4952
mp 4637 4638 4953
intro 4954
mp 171 4955 3546
intro 4956
dne 4957
intro 4958
intro 4959
intro 4960
gen 4961
gen 4962
gen 4963
gen 4964
gen 4965
gen 4966
mp 386 4630 4967
intro 4968
= 305 121
imp 4970 83
imp 304 4971
imp 4972 83
imp 4973 83
all 4974
imp 4975 83
imp 4976 83
all 4977
imp 4978 83
imp 275 4979
spec 317 5 827
spec 4980 1 4981
mp 275 4982 3226
imp 3926 83
imp 3970 83
all 4985
imp 4986 83
spec 4985 1 827
imp 430 3970
imp 406 4008
all 4990
imp 3459 4035
all 4992
all 4993
spec 342 106 827
spec 4994 17 4995
spec 4991 5 4996
spec 4989 1 4997
mp 309 4998 827
mp 338 4988 4999
intro 5000
mp 4987 827 5001
intro 5002
gen 5003
mp 311 827 5004
intro 5005
dne 5006
mp 4984 827 5007
intro 5008
gen 5009
mp 314 4983 5010
intro 5011
dne 5012
mp 361 827 5013
intro 5014
= 5 5
imp 176 5016
+ 59 17
= 5018 17
imp 5019 83
all 5020
imp 5021 83
imp 5022 83
imp 171 5023
imp 5024 83
imp 275 5025
imp 5026 83
imp 5017 5027
imp 5028 83
spec 359 5 827
intro 2029
mp 5017 827 5031
spec 1534 1 1535
mp 275 5033 827
mp 1506 5034 3153
intro 5035
dne 5036
intro 5037
mp 5026 5032 5038
intro 5039
mp 5029 5030 5040
intro 5041
mp 361 827 5042
intro 5043
mp 177 5015 5044
intro 5045
dne 5046
gen 5047
gen 5048
mp 363 4969 5049
intro 5050
= 219 153
imp 5052 83
all 5053
imp 5054 83
imp 171 275
imp 5055 5056
spec 1541 178 1542
spec 5057 17 5058
spec 4384 1 4385
mp 91 5060 1512
mp 281 5059 5061
mp 304 5062 3805
mp 325 1536 5063
mp 1533 5064 1551
intro 5065
dne 5066
intro 5067
mp 321 827 5068
mp 304 827 3805
spec 329 5 827
mp 306 5071 3797
intro 5072
mp 331 5070 5073
intro 5074
intro 5075
mp 335 5069 5076
intro 5077
intro 5078
gen 5079
gen 5080
gen 5081
gen 5082
mp 343 5051 5083
intro 5084
spec 276 1 827
mp 275 5086 827
imp 424 490
imp 5088 83
imp 5089 83
all 5090
imp 5091 83
imp 5092 83
all 5093
imp 5094 83
= 305 366
imp 5096 83
imp 304 5097
imp 5098 83
imp 5099 83
all 5100
imp 5101 83
imp 5102 83
all 5103
imp 5104 83
subst 345 5 178 827 2029
= 7 153
imp 5107 83
all 5108
imp 5109 83
+ 4448 5
= 5111 121
imp 5112 83
all 5113
imp 5114 83
imp 5115 83
imp 5110 5116
imp 5117 83
imp 5118 83
all 5119
spec 299 1 827
spec 298 17 5121
= 7 364
imp 5123 83
all 5124
imp 5125 83
+ 2393 1
= 5127 366
imp 5128 83
imp 5126 5129
imp 5130 83
imp 5131 83
all 5132
imp 5133 83
imp 5134 83
all 5135
imp 5136 83
= 7 367
imp 5138 83
all 5139
imp 5140 83
+ 372 1
= 5142 1238
imp 5143 83
imp 5141 5144
imp 5145 83
imp 5146 83
all 5147
imp 5148 83
imp 5149 83
all 5150
imp 5151 83
spec 5150 1 827
= 154 249
imp 5154 83
all 5155
imp 5156 83
imp 5157 5113
imp 5158 83
spec 5132 5 827
mp 5157 827 827
mp 5112 5161 827
intro 5162
mp 5159 5160 5163
intro 5164
mp 5134 5153 5165
intro 5166
mp 5152 827 5167
intro 5168
gen 5169
mp 5114 827 5170
intro 5171
dne 5172
intro 5173
mp 5115 827 827
intro 5175
intro 5176
mp 5117 827 5177
intro 5178
dne 5179
mp 5115 5174 5180
intro 5181
mp 5110 827 827
intro 5183
intro 5184
mp 5117 827 5185
intro 5186
dne 5187
mp 5110 5182 5188
intro 5189
mp 5118 5190 827
mp 5137 827 5191
intro 5192
gen 5193
mp 5120 5122 5194
intro 5195
dne 5196
subst 5105 178 5 5106 5197
mp 5095 827 5198
intro 5199
gen 5200
mp 181 5087 5201
intro 5202
dne 5203
intro 5204
gen 5205
gen 5206
mp 318 5085 5207
intro 5208
= 288 153
imp 5210 83
all 5211
imp 5212 83
imp 5213 83
imp 286 5214
imp 5215 83
imp 5216 83
all 5217
imp 5218 83
imp 298 5219
all 5220
= 5111 0
imp 5222 83
all 5223
imp 5224 83
imp 5225 83
imp 5110 5226
imp 5227 83
imp 5228 83
all 5229
imp 5230 83
ind 298
+ 58 0
= 5233 0
imp 5234 83
all 5235
imp 5236 83
imp 5237 83
imp 281 5238
imp 5239 83
spec 5229 0 827
spec 281 1 827
mp 281 827 5242
* 178 0
+ 5244 0
= 5245 0
spec 5235 0 827
* 6 0
+ 5248 0
= 5249 1
mul0 178
law 5251
add0 5244
law 5253
subst 5250 5244 0 5252 5254
mp 5246 5247 5255
intro 5256
mp 5237 5243 5257
intro 5258
mp 5240 5241 5259
intro 5260
mp 5231 5232 5261
+ 375 5
= 5263 249
imp 5264 83
all 5265
imp 5266 83
imp 5267 83
imp 5126 5268
imp 5269 83
imp 5270 83
all 5271
imp 5272 83
mp 292 827 827
intro 5274
intro 5275
mp 294 827 5276
intro 5277
dne 5278
* 367 1
+ 5280 5
= 5281 364
imp 5282 83
all 5283
imp 5284 83
imp 5285 83
imp 5141 5286
imp 5287 83
imp 5288 83
all 5289
imp 5290 83
= 6 249
imp 5292 83
= 2756 364
imp 5294 83
all 5295
imp 5296 83
+ 375 153
= 5298 249
imp 5299 83
all 5300
imp 5301 83
imp 5302 83
imp 5297 5303
imp 5304 83
spec 5289 6 827
= 154 364
imp 5307 83
all 5308
imp 5309 83
imp 3759 83
imp 5311 2853
imp 254 5312
spec 195 6 827
spec 5313 249 5314
mp 5310 5315 827
mp 5293 5316 827
mp 5297 827 5317
+ 287 6
= 5319 153
spec 5300 1 827
+ 372 153
= 5322 1
s 288
+ 372 17
s 5325
= 5326 178
refl 5324
law 5328
subst 5327 288 17 827 5329
addS 287 5
law 5331
subst 5323 5324 153 5330 5332
mp 5320 5321 5333
intro 5334
mp 5302 5318 5335
intro 5336
mp 5305 5306 5337
intro 5338
mp 5291 827 5339
intro 5340
+ 375 0
= 5342 249
imp 5343 83
all 5344
imp 5345 83
imp 5346 83
imp 4379 5347
imp 5348 83
spec 5289 0 827
spec 281 106 827
mp 4379 827 5351
* 249 178
+ 5353 0
= 5354 153
spec 5344 178 827
+ 4866 0
= 5357 1
+ 287 249
= 4711 1
+ 64 1
+ 64 153
= 5361 5362
= 1 364
= 1 153
refl 6
law 5366
subst 5365 6 249 827 5367
subst 5364 249 6 5368 3636
+ 58 6
refl 5370
law 5371
subst 5363 6 249 5369 5372
subst 5360 5319 153 5333 5373
mulS 249 1
law 5375
add0 5353
law 5377
subst 5358 5353 5359 5376 5378
subst 5358 5359 153 5374 5379
mp 5355 5356 5380
intro 5381
mp 5346 5352 5382
intro 5383
mp 5349 5350 5384
intro 5385
mp 5291 827 5386
intro 5387
mp 5293 5341 5388
intro 5389
dne 5390
mp 5291 827 5391
intro 5392
gen 5393
mp 291 5279 5394
intro 5395
dne 5396
intro 5397
mp 286 827 827
intro 5399
intro 5400
mp 294 827 5401
intro 5402
dne 5403
mp 286 5398 5404
mp 5273 827 5405
intro 5406
gen 5407
mp 297 827 5408
intro 5409
dne 5410
intro 5411
gen 5412
mp 5221 5262 5413
gen 5414
mp 300 5209 5415
intro 5416
gen 5061
mp 282 5417 5418
intro 5419
spec 183 1 827
mp 177 5421 5036
intro 5422
gen 5423
mp 277 5420 5424
intro 5425
= 897 219
= 3728 13
imp 5428 407
all 5429
spec 46 5 827
spec 5430 1 5431
spec 44 51 5432
= 3724 1
subst 3759 178 219 2287 827
subst 5365 6 897 3780 5367
subst 5434 6 219 5435 5436
mp 5427 5433 5437
intro 5438
gen 5439
gen 5440
mp 272 5426 5441
intro 5442
= 8 153
imp 5444 83
all 5445
imp 5446 83
imp 2858 3759
imp 254 5448
spec 199 6 827
spec 5449 1 5450
mp 171 5451 827
= 2756 5
imp 5453 83
all 5454
imp 5455 83
imp 5456 83
spec 2859 1 2860
= 154 153
imp 5459 83
all 5460
imp 5461 83
mp 257 827 827
intro 5463
intro 5464
mp 259 827 5465
intro 5466
dne 5467
spec 256 6 5468
spec 86 6 827
mp 5462 5469 5470
mp 5457 5458 5471
mp 5447 5452 5472
intro 5473
mp 171 827 827
intro 5475
intro 5476
mp 259 827 5477
intro 5478
dne 5479
mp 171 5474 5480
intro 5481
mp 262 827 5482
imp 3759 254
spec 104 6 827
spec 5484 1 5485
mp 261 5486 827
mp 171 827 5487
spec 166 1 827
imp 115 171
imp 1424 5490
spec 2248 5 2250
spec 5491 1 5492
mp 241 5493 827
= 25 249
imp 5495 83
all 5496
imp 5497 83
= 107 364
imp 5499 83
all 5500
imp 5501 83
imp 1295 115
imp 5502 5503
spec 3290 153 3291
spec 5504 1 5505
= 5 153
spec 3295 153 3296
= 1 249
refl 153
law 5510
subst 5509 153 5 827 5511
mp 5507 5508 5512
mp 5498 5506 5513
spec 1345 1 1346
spec 1447 1 5515
mp 254 5516 827
= 1 1
spec 104 1 827
spec 103 1 5519
mp 5518 5520 1569
mp 86 5517 5521
mp 254 5514 5522
mp 102 5494 5523
mp 165 5489 5524
intro 5525
intro 5526
gen 5527
mp 257 5488 5528
intro 5529
intro 5530
mp 263 5483 5531
intro 5532
gen 5533
gen 5534
mp 268 5443 5535
intro 5536
mp 171 827 3546
intro 5538
dne 5539
intro 5540
gen 5541
gen 5542
mp 248 5537 5543
intro 5544
imp 2154 1189
spec 191 5 827
spec 5546 1 5547
mp 185 5548 827
mp 189 2043 5549
spec 3295 1 3296
subst 571 1 5 827 1569
mp 98 5551 5552
mp 102 827 5553
intro 5554
mp 685 5550 5555
intro 5556
gen 5557
gen 5558
mp 244 5545 5559
intro 5560
imp 115 206
imp 1414 5562
spec 1088 5 1089
spec 5563 51 5564
imp 772 207
spec 1088 201 1089
spec 5566 5 5567
= 201 201
= 201 1
imp 5570 206
spec 104 201 827
spec 5571 201 5572
mp 5569 5573 1128
mp 772 5568 5574
spec 5563 5 5564
mp 218 5576 827
spec 3295 5 3296
mp 5016 5578 2029
mp 1656 5577 5579
mp 218 5575 5580
mp 218 5565 5581
spec 3295 51 3296
mp 646 5583 827
mp 229 5582 5584
mp 1084 1085 5585
intro 5586
mp 225 827 827
intro 5588
intro 5589
mp 232 827 5590
intro 5591
dne 5592
mp 218 2025 5581
mp 223 5593 5594
= 925 219
refl 925
law 5597
subst 5596 0 1 3153 5598
= 1 925
subst 5600 925 51 929 5598
subst 1500 925 219 5599 5601
subst 1500 219 5 5595 5602
subst 209 51 5 5603 1578
mp 646 5587 5604
intro 5605
intro 5606
intro 5607
gen 5608
gen 5609
mp 237 5561 5610
intro 5611
spec 5566 1 5567
mp 772 5613 5574
spec 1087 1 1090
mp 206 5615 827
mp 86 5616 5521
mp 206 5614 5617
mp 206 1091 5618
= 2 51
imp 5620 83
all 5621
imp 5622 83
= 8 0
imp 5624 83
all 5625
imp 5626 83
= 25 0
imp 5628 83
all 5629
imp 5630 83
imp 91 102
imp 5631 5632
spec 119 1 827
spec 118 0 5634
spec 5633 51 5635
spec 103 0 5519
mp 176 5637 827
mp 5627 5636 5638
= 219 51
imp 5640 83
all 5641
imp 5642 83
imp 275 91
imp 5623 5644
= 2 17
imp 5646 83
all 5647
imp 5648 83
imp 102 91
imp 5649 5650
all 5651
spec 119 0 827
spec 5652 51 5653
spec 5645 51 5654
spec 91 51 827
mp 5623 5655 5656
= 51 51
imp 1500 275
spec 104 51 827
spec 5659 51 5660
mp 5658 5661 1578
mp 5643 5657 5662
mp 5623 5639 5663
mp 862 5619 5664
mp 1084 1085 5665
intro 5666
intro 5667
gen 5668
mp 214 5612 5669
intro 5670
spec 103 51 5519
mp 209 5672 827
mp 862 5619 5673
mp 1084 1085 5674
intro 5675
intro 5676
gen 5677
mp 212 5671 5678
intro 5679
intro 5618
gen 5681
mp 208 5680 5682
intro 5683
spec 1448 1 1449
spec 2247 5 5685
imp 409 254
imp 115 5687
spec 195 5 827
spec 5688 1 5689
mp 102 5690 827
mp 172 5691 827
mp 171 5686 5692
mp 189 5693 827
mp 2161 2162 5694
intro 5695
dne 5696
intro 5697
intro 5698
gen 5699
gen 5700
mp 200 5684 5701
intro 5702
mp 177 5421 827
spec 463 1 827
+ 364 5
= 5706 1
= 1 127
refl 129
law 5709
subst 5708 129 17 827 5710
subst 320 17 129 5711 1550
= 5706 122
+ 51 3728
+ 106 178
+ 121 6
= 1 5716
= 5716 1
+ 106 219
+ 121 897
= 5720 1
+ 51 107
+ 51 3689
= 5723 219
spec 2613 1 2614
refl 5722
law 5726
subst 5724 107 3728 5725 5727
+ 121 219
+ 51 122
= 5729 5730
+ 366 8
+ 5 1683
= 5732 5733
all 5734
spec 34 106 827
spec 5735 51 5736
spec 5731 1 5737
subst 5721 5722 5714 5728 5738
= 5716 122
refl 5715
law 5741
subst 5740 178 219 2287 5742
subst 5718 5719 5714 5739 5743
subst 5717 5715 5714 5744 5742
+ 2582 1
+ 2584 5
= 5747 1
+ 2584 1
= 5749 5730
spec 901 106 902
spec 5750 1 5751
subst 5748 5722 5714 5728 5752
= 5706 13
refl 250
law 5755
subst 5754 249 2582 2635 5756
subst 5707 5746 5714 5753 5757
subst 5707 5714 5715 5745 5758
subst 5713 178 5 5106 5759
subst 5707 129 17 5712 5760
mp 1333 5705 5761
intro 5762
mp 465 827 5763
intro 5764
gen 5765
mp 181 5704 5766
intro 5767
dne 5768
mp 1336 827 5769
intro 5770
= 106 107
= 1 2619
add0 17
law 5774
refl 3766
law 5776
subst 5773 3766 17 5775 5777
subst 5772 0 1 3153 5778
subst 4152 25 5 827 5779
mp 37 827 5780
intro 5781
dne 5782
mp 1336 827 5783
intro 5784
mp 177 5771 5785
intro 5786
dne 5787
mp 1336 827 5788
intro 5789
gen 5790
mp 101 827 5791
intro 5792
dne 5793
intro 5794
intro 5795
gen 5796
gen 5797
mp 196 5703 5798
intro 5799
imp 245 5447
all 5801
imp 191 5802
all 5803
imp 91 83
imp 5805 5627
all 5806
ind 191
mp 91 827 1512
intro 5809
dne 5810
intro 5811
gen 5812
mp 5807 5808 5813
= 8 364
imp 5815 83
all 5816
imp 5817 83
spec 160 1 827
spec 159 17 5819
spec 1712 1 827
imp 1706 4403
spec 160 17 827
spec 5822 1 5823
mp 115 5824 827
subst 1295 178 5 5106 5825
mp 1336 827 5826
intro 5827
mp 2154 5821 5828
mp 1189 5820 5829
subst 5818 178 5 5106 5830
mp 5498 827 5831
intro 5832
gen 5833
mp 181 5704 5834
intro 5835
dne 5836
mp 5447 827 5837
intro 5838
spec 91 6 827
subst 2858 0 1 3153 5840
mp 5447 827 5841
intro 5842
mp 177 5839 5843
intro 5844
dne 5845
intro 5846
gen 5847
intro 5848
gen 5849
mp 5804 5814 5850
mp 192 5800 5851
intro 5852
= 178 0
imp 5854 83
imp 269 83
all 5856
imp 5857 83
imp 5855 5858
imp 183 5859
all 5860
= 0 0
imp 5862 83
= 0 178
imp 5864 83
all 5865
imp 5866 83
imp 5863 5867
ind 183
mp 5862 827 1556
intro 5870
dne 5871
intro 5872
mp 5868 5869 5873
= 178 178
spec 5856 1 827
refl 178
law 5877
mp 5875 5876 5878
intro 5879
intro 5880
intro 5881
gen 5882
mp 5861 5874 5883
mp 184 5853 5884
intro 5885
mp 171 5686 827
spec 103 5 5519
subst 345 5 1 827 2029
mp 571 5888 5889
mp 189 5887 5890
mp 2161 2162 5891
intro 5892
intro 5893
gen 5894
gen 5895
mp 175 5886 5896
intro 5897
nz 1
law 5899
+ 5 178
= 5901 2265
+ 1 6
= 5903 1035
= 6 0
imp 5904 5905
+ 1 153
= 5907 13
= 153 5
imp 5908 5909
all 5910
spec 46 178 827
spec 5911 0 5912
spec 5906 5 5913
+ 17 6
= 5915 1
+ 153 5
= 5917 1
= 1 3766
refl 2265
law 5920
subst 5919 2265 5 3770 5921
subst 5918 5 2265 5922 827
+ 51 13
= 1 5917
+ 3724 5
= 5926 1
+ 51 18
= 5928 219
spec 3760 1 3761
refl 899
law 5931
subst 5929 8 13 5930 5932
+ 3724 1
+ 51 25
= 5934 5935
spec 901 5 902
spec 5936 1 5937
subst 5927 899 5924 5933 5938
= 5917 13
refl 7
law 5941
subst 5940 6 897 3780 5942
subst 5918 898 5924 5939 5943
subst 5925 7 5924 5944 5942
+ 5 219
+ 17 897
= 5947 1
+ 17 219
= 5949 5935
+ 106 8
+ 5 107
= 5951 5952
all 5953
spec 34 5 827
spec 5954 51 5955
spec 5950 1 5956
subst 5948 899 5924 5933 5957
= 5915 25
refl 5901
law 5960
subst 5959 178 219 2287 5961
subst 5916 5946 5924 5958 5962
subst 5916 5924 7 5945 5963
subst 5916 7 2265 5923 5964
mp 5902 5914 5965
mp 5854 5900 5966
mp 83 827 5967
intro 5968
gen 5969
mp 164 827 5970
intro 5971
dne 5972
intro 5973
gen 5974
mp 167 5898 5975
intro 5976
spec 1441 1 827
= 3865 178
= 1 129
refl 25
law 5981
subst 5980 25 5 827 5982
subst 345 5 25 5983 2029
= 3865 1
+ 51 42
s 25
= 1 3866
= 3866 1
+ 42 51
+ 5 106
+ 5991 51
= 5992 1
+ 1 3724
= 5946 899
spec 34 1 827
spec 33 51 5996
spec 5995 17 5997
+ 1 3763
+ 5 2611
= 6000 8
spec 3729 51 3730
refl 5999
law 6003
subst 6001 3763 3724 6002 6004
+ 5991 1
= 6006 5952
spec 23 1 827
spec 22 17 6008
spec 6007 51 6009
subst 5993 5999 5994 6005 6010
subst 5993 5994 5986 5998 6011
s 42
= 1 5992
+ 42 0
s 6015
+ 5991 0
s 6017
= 6018 178
add0 42
law 6020
refl 6016
law 6022
subst 6019 6015 42 6021 6023
addS 42 0
law 6025
subst 5993 6016 6013 6024 6026
refl 5990
law 6028
subst 6014 5990 6013 6027 6029
= 3866 178
spec 3729 1 3730
refl 5987
law 6033
subst 6031 25 42 6032 6034
subst 5989 6013 5990 6030 6035
subst 5989 5990 5986 6012 6036
subst 5988 5987 5986 6037 6034
+ 2582 5
= 6039 1
+ 51 129
= 6041 219
refl 5935
law 6043
subst 6042 25 42 6032 6044
= 5746 5722
spec 901 17 902
spec 6046 1 6047
subst 6040 5935 5986 6045 6048
= 3865 13
= 249 1
= 1 2611
= 2611 1
= 2620 178
refl 3767
law 6055
subst 6054 3766 17 5775 6056
addS 17 0
law 6058
subst 6053 3767 153 6057 6059
refl 3763
law 6061
subst 6052 3763 153 6060 6062
subst 6051 3763 3724 6002 6063
refl 154
law 6065
subst 6050 153 3724 6064 6066
subst 5985 5934 5986 6049 6067
subst 5985 5986 5987 6038 6068
subst 5979 25 5 5984 6069
mp 155 5978 6070
intro 6071
mp 1443 827 6072
intro 6073
gen 6074
mp 101 827 6075
intro 6076
dne 6077
intro 6078
gen 6079
gen 6080
mp 161 5977 6081
intro 6082
= 2522 140
imp 6084 83
all 6085
imp 6086 83
= 2534 2360
imp 6088 83
all 6089
imp 6090 83
+ 2428 2440
+ 2360 6092
= 6093 140
spec 6089 6092 827
+ 2433 64
+ 2379 6096
= 6097 3611
+ 1238 17
= 1 6099
refl 3699
law 6101
subst 6100 3699 121 827 6102
subst 3994 121 3699 6103 4554
* 6099 5
+ 2433 6105
+ 2379 6106
* 6099 1
= 6107 6108
= 1 3689
refl 107
law 6111
subst 6110 107 17 827 6112
subst 320 17 107 6113 1550
= 6107 1
* 106 366
+ 2428 6116
+ 4607 6117
+ 64 6118
* 3699 107
* 6099 3689
= 1 6121
= 6121 1
+ 5 366
* 6124 3728
+ 17 1238
+ 5 121
* 6126 6127
= 6128 1
+ 64 2428
+ 4607 6116
+ 6130 6131
+ 1519 2433
* 5 1238
* 121 1238
+ 6134 6135
+ 6133 6136
= 6137 1
+ 2428 6131
+ 64 6139
+ 2433 6136
+ 1519 6141
= 6142 3619
+ 6134 1
+ 2433 6144
+ 6134 2434
= 6145 6146
+ 6116 8
+ 6116 1
+ 5 6149
= 6148 6150
all 6151
spec 34 2428 827
spec 6152 4607 6153
spec 6147 6116 6154
refl 6140
law 6156
subst 6143 6139 6118 6155 6157
+ 6133 1
+ 1519 2434
= 6159 6160
+ 3620 5
+ 6162 1
+ 3620 8
= 6163 6164
all 6165
spec 23 64 827
spec 6166 2428 6167
spec 6161 6131 6168
subst 6138 6140 6119 6158 6169
* 5 3728
* 366 3728
+ 6171 6172
* 17 6127
* 1238 6127
+ 6174 6175
= 6176 1
+ 6130 6172
+ 6133 6175
= 6179 6159
= 6175 1
+ 3996 2360
+ 4197 2379
= 6183 1
+ 4607 2360
+ 6134 2379
= 6186 6144
* 1238 1
* 1 1238
= 6188 6189
spec 66 366 827
spec 6190 106 6191
refl 6185
law 6193
subst 6187 2360 6116 6192 6194
+ 1 2379
= 6183 6196
spec 6190 1 6191
refl 6182
law 6199
subst 6197 3996 4607 6198 6200
subst 6184 6185 6131 6195 6201
* 1238 8
+ 4197 6188
= 6203 6204
* 2549 8
* 2549 1
+ 4225 6207
= 6206 6208
all 6209
spec 74 366 827
spec 6210 1 6211
spec 6205 106 6212
subst 6181 6182 6131 6202 6213
refl 6178
law 6215
subst 6180 6172 6131 6214 6216
+ 1 6175
= 6176 6218
= 6174 1
+ 59 2428
+ 69 2433
= 6222 2435
refl 6221
law 6224
subst 6223 59 64 1525 6225
* 106 8
+ 142 326
= 6227 6228
all 6229
spec 74 5 827
spec 6230 1 6231
spec 72 106 6232
subst 6220 6221 6130 6226 6233
refl 6173
law 6235
subst 6219 6171 6130 6234 6236
subst 6177 6178 6132 6217 6237
* 6126 1
+ 70 6188
= 6239 6240
* 129 1
+ 326 59
= 6242 6243
all 6244
spec 80 5 827
spec 6245 366 6246
spec 6241 3728 6247
subst 6129 6173 6132 6238 6248
subst 6129 6132 6119 6170 6249
* 6124 107
* 6126 3689
= 6252 6239
refl 6251
law 6254
subst 6253 107 3728 5725 6255
* 1 3689
= 6121 6257
+ 1 1238
= 1801 6259
spec 15 366 827
spec 6260 5 6261
refl 6120
law 6263
subst 6258 3699 6124 6262 6264
subst 6123 6251 6125 6256 6265
subst 6123 6125 6119 6250 6266
subst 6122 6120 6119 6267 6264
+ 4607 2428
+ 64 6269
+ 6116 6270
+ 6134 2433
+ 1519 6272
+ 6135 6273
= 6274 1
+ 6116 6269
+ 64 6276
+ 6135 6272
+ 1519 6278
= 6279 3619
= 6278 1
+ 6116 2428
+ 4607 6282
+ 6135 2433
+ 6134 6284
= 6285 6144
+ 6135 1
+ 1 6135
= 6287 6288
spec 15 6116 827
spec 6289 2428 6290
refl 6283
law 6292
subst 6286 6282 6117 6291 6293
+ 6135 6144
+ 6134 6287
= 6295 6296
* 366 2549
+ 6298 8
+ 6298 1
+ 5 6300
= 6299 6301
all 6302
spec 34 6116 827
spec 6303 4607 6304
spec 6297 2428 6305
subst 6281 6283 6118 6294 6306
refl 6277
law 6308
subst 6280 6276 6118 6307 6309
+ 6135 3619
+ 1519 6287
= 6311 6312
spec 6303 64 6304
spec 6313 6269 6314
subst 6275 6277 6119 6310 6315
* 3699 1
+ 2428 6317
+ 6116 6318
+ 6135 6106
= 6320 6287
= 6106 1
+ 64 4607
+ 2428 6323
+ 1519 6134
+ 2433 6325
= 6326 1
+ 2428 4607
+ 64 6328
+ 2433 6134
+ 1519 6330
= 6331 3619
spec 2436 4607 2437
refl 6329
law 6334
subst 6332 6328 6269 6333 6335
+ 2433 3619
= 6337 6160
spec 6152 64 6153
spec 6338 4607 6339
subst 6327 6329 6270 6336 6340
= 6106 2434
= 6105 1
* 6124 1
* 6126 5
= 6345 1
+ 59 3996
+ 69 4197
= 6348 1
+ 64 3996
+ 1519 4197
= 6351 3619
refl 6350
law 6353
subst 6352 3996 4607 6198 6354
+ 1 4197
= 6348 6356
refl 6347
law 6358
subst 6357 59 64 1525 6359
subst 6349 6350 6323 6355 6360
spec 6241 1 6247
subst 6346 6347 6323 6361 6362
= 6105 64
refl 6317
law 6365
subst 6364 3699 6124 6262 6366
subst 6343 6344 6323 6363 6367
refl 6318
law 6369
subst 6342 6317 6323 6368 6370
subst 6322 6324 6270 6341 6371
refl 6319
law 6373
subst 6321 6318 6270 6372 6374
+ 1 6106
= 6107 6376
+ 2360 6318
refl 6378
law 6379
subst 6377 2360 6116 6192 6380
subst 6115 6319 6271 6375 6381
subst 6115 6271 6119 6316 6382
subst 6115 6119 6120 6268 6383
subst 6109 107 17 6114 6384
subst 6098 3699 121 6104 6385
mp 6094 6095 6386
intro 6387
mp 6091 827 6388
intro 6389
gen 6390
mp 110 827 6391
intro 6392
dne 6393
mp 6087 827 6394
intro 6395
gen 6396
mp 125 827 6397
intro 6398
dne 6399
intro 6400
intro 6401
gen 6402
gen 6403
gen 6404
gen 6405
mp 152 6083 6406
intro 6407
+ 3832 1
= 6409 127
imp 6410 83
all 6411
imp 6412 83
+ 3851 1
= 6414 3832
imp 6415 83
all 6416
imp 6417 83
+ 3832 8
= 6419 127
spec 6416 8 827
+ 3851 18
= 6422 3728
+ 6099 1
= 6422 6424
= 6422 1
+ 106 366
+ 5 6427
+ 1 6428
+ 3699 107
+ 6099 3689
= 1 6431
= 6431 1
+ 6124 3728
+ 6126 6127
= 6435 1
+ 1 6427
+ 5 6437
spec 5954 1 5955
spec 32 6427 6439
+ 366 3728
+ 5 6441
+ 1238 6127
+ 17 6443
= 6444 25
= 6443 1
+ 1 3832
+ 5 3851
= 6448 8
spec 6260 106 6261
refl 6447
law 6451
subst 6449 3832 6427 6450 6452
+ 1238 8
+ 5 1801
= 6454 6455
+ 2549 8
+ 2549 1
+ 5 6458
= 6457 6459
all 6460
spec 34 366 827
spec 6461 1 6462
spec 6456 106 6463
subst 6446 6447 6437 6453 6464
refl 6442
law 6466
subst 6445 6441 6437 6465 6467
+ 6126 1
+ 17 1801
= 6469 6470
+ 129 1
= 6472 5951
all 6473
spec 23 5 827
spec 6474 366 6475
spec 6471 3728 6476
subst 6436 6442 6438 6468 6477
subst 6436 6438 6429 6440 6478
+ 6124 107
+ 6126 3689
= 6481 6469
refl 6480
law 6483
subst 6482 107 3728 5725 6484
+ 1 3689
= 6431 6486
refl 6430
law 6488
subst 6487 3699 6124 6262 6489
subst 6433 6480 6434 6485 6490
subst 6433 6434 6429 6479 6491
subst 6432 6430 6429 6492 6489
+ 6427 13
+ 121 1238
+ 5 17
+ 6495 6496
= 6497 1
+ 1 6124
+ 106 6499
+ 5 6126
+ 121 6501
= 6502 1
+ 106 6124
+ 1 6504
+ 121 6126
+ 5 6506
= 6507 8
+ 121 25
+ 17 122
= 6509 6510
spec 5735 5 5736
spec 6511 366 6512
refl 6505
law 6514
subst 6508 6504 6428 6513 6515
+ 121 8
+ 5 122
= 6517 6518
spec 5735 1 5736
spec 6519 6124 6520
subst 6503 6505 6429 6516 6521
+ 366 13
+ 106 6523
+ 1238 6496
+ 121 6525
= 6526 122
= 6525 1
+ 1 3699
+ 5 6099
= 6530 8
refl 6529
law 6532
subst 6531 3699 6124 6262 6533
spec 6456 5 6463
subst 6528 6529 6499 6534 6535
refl 6524
law 6537
subst 6527 6523 6499 6536 6538
+ 6495 1
+ 121 1801
= 6540 6541
+ 3699 1
= 6543 5732
all 6544
spec 23 106 827
spec 6545 366 6546
spec 6542 13 6547
subst 6498 6524 6500 6539 6548
subst 6498 6500 6429 6522 6549
+ 6427 8
+ 6495 18
= 6552 6540
refl 6551
law 6554
subst 6553 8 13 5930 6555
+ 1 18
= 6422 6557
refl 6419
law 6559
subst 6558 3832 6427 6450 6560
subst 6426 6551 6494 6556 6561
subst 6426 6494 6429 6550 6562
subst 6426 6429 6430 6493 6563
subst 6425 107 17 6114 6564
subst 6423 3699 121 6104 6565
mp 6420 6421 6566
intro 6567
mp 6418 827 6568
intro 6569
gen 6570
mp 110 827 6571
intro 6572
dne 6573
mp 6413 827 6574
intro 6575
gen 6576
mp 125 827 6577
intro 6578
dne 6579
intro 6580
intro 6581
gen 6582
gen 6583
gen 6584
gen 6585
mp 139 6408 6586
intro 6587
= 6517 17
spec 1685 8 827
+ 366 18
= 6591 1
= 6591 13
+ 366 17
= 1 6594
refl 3689
law 6596
subst 6595 3689 106 827 6597
refl 106
law 6599
subst 3927 106 3689 6598 6600
+ 1 6127
+ 3689 1
+ 6594 5
= 1 6604
= 6604 1
+ 6127 1
+ 17 366
+ 6608 5
= 6609 1
+ 5 2612
spec 32 121 6439
+ 17 3699
= 6613 25
= 1683 4543
spec 15 121 827
spec 6615 1 6616
refl 6518
law 6618
subst 6614 122 2612 6617 6619
+ 6608 1
+ 17 1683
= 6621 6622
spec 6474 121 6475
spec 6623 1 6624
subst 6610 6518 6611 6620 6625
subst 6610 6611 6602 6612 6626
= 6604 13
spec 6615 5 6616
refl 6603
law 6630
subst 6628 3689 6127 6629 6631
subst 6606 6607 6602 6627 6632
subst 6605 6603 6602 6633 6631
+ 121 13
+ 366 6496
= 6636 1
+ 5 6594
= 6638 8
refl 6486
law 6640
subst 6639 3689 6127 6629 6641
all 6456
spec 34 121 827
spec 6643 1 6644
spec 5734 5 6645
subst 6637 6486 6602 6642 6646
= 6591 1683
refl 6517
law 6649
subst 6648 8 13 5930 6650
subst 6592 6635 6602 6647 6651
subst 6592 6602 6603 6634 6652
subst 6593 3689 106 6601 6653
subst 6592 107 17 6114 6654
mp 6589 6590 6655
intro 6656
mp 1687 827 6657
intro 6658
gen 6659
mp 110 827 6660
intro 6661
dne 6662
mp 3287 827 6663
intro 6664
gen 6665
mp 110 827 6666
intro 6667
dne 6668
intro 6669
intro 6670
gen 6671
gen 6672
gen 6673
mp 120 6588 6674
intro 6675
= 2265 1
spec 100 0 827
= 3766 1
subst 6679 5 1 827 3770
mp 6677 6678 6680
intro 6681
intro 6682
gen 6683
gen 6684
mp 105 6676 6685
intro 6686
= 945 178
spec 94 51 827
= 1 6
subst 6690 178 219 2287 5878
subst 2263 219 178 6691 2260
mp 6688 6689 6692
intro 6693
gen 6694
mp 97 6687 6695
intro 6696
spec 89 1 827
mp 3 6698 4103
intro 6699
gen 6700
mp 92 6697 6701
intro 6702
= 1035 1
spec 84 0 827
mp 6704 6705 2269
intro 6706
gen 6707
mp 87 6703 6708
intro 6709
* 3696 5
= 6711 1
* 1 18
* 5 3696
= 6714 1
+ 1522 64
+ 2428 1519
= 6717 1
+ 70 64
+ 142 1519
= 6720 488
spec 66 1 827
spec 65 5 6722
refl 6719
law 6724
subst 6721 64 59 6723 6725
= 6717 3608
spec 65 17 6722
refl 6716
law 6729
subst 6727 1522 70 6728 6730
subst 6718 6719 77 6726 6731
* 5 107
+ 2428 59
= 6733 6734
spec 73 17 2960
spec 6735 5 6736
subst 6715 6716 77 6732 6737
* 3696 1
* 1 3696
= 6739 6740
spec 66 18 827
spec 6741 1 6742
subst 6712 6713 77 6738 6743
gen 6744
gen 6745
gen 6746
mp 81 6710 6747
intro 6748
* 17 5901
* 17 178
+ 69 6751
= 6750 6752
imp 72 6753
all 6754
* 5 1035
* 5 0
+ 59 6757
= 6756 6758
ind 72
* 17 2265
= 6761 1
= 69 1
+ 59 0
+ 69 0
= 6765 305
= 1 3236
mul0 5
law 6768
refl 6757
law 6770
subst 6767 6757 0 6769 6771
refl 6764
law 6773
subst 6766 0 6757 6772 6774
= 1 6765
add0 59
law 6777
subst 6776 6764 59 6778 6774
subst 6763 6764 6758 6775 6779
= 6761 70
refl 6756
law 6782
subst 6781 1035 1 2269 6783
subst 6762 59 6758 6780 6784
mp 6759 6760 6785
* 106 5915
= 6787 1
* 17 9
s 18
* 106 6790
= 6791 1
+ 68 17
* 106 18
+ 6794 106
= 6795 1
+ 71 17
+ 425 142
+ 6798 106
= 6799 1
+ 70 17
+ 69 6801
+ 142 106
+ 425 6803
= 6804 426
* 106 6
= 1 6806
mulS 17 1
law 6808
refl 6751
law 6810
subst 6807 6751 6801 6809 6811
refl 6802
law 6813
subst 6805 6801 6751 6812 6814
+ 6798 1
+ 425 488
= 6816 6817
+ 4159 1
+ 391 8
= 6819 6820
all 6821
spec 23 69 827
spec 6822 70 6823
spec 6818 17 6824
subst 6800 6802 6752 6815 6825
= 6795 3728
refl 6793
law 6828
subst 6827 68 71 827 6829
subst 6796 6797 6752 6826 6830
mulS 17 8
law 6832
subst 6792 6793 6752 6831 6833
= 6787 326
addS 5 1
law 6836
refl 6750
law 6838
subst 6835 5901 9 6837 6839
subst 6788 6789 6752 6834 6840
intro 6841
gen 6842
mp 6755 6786 6843
gen 6844
gen 6845
mp 75 6749 6846
intro 6847
* 5 178
* 178 5
= 6849 6850
imp 65 6851
all 6852
* 1 0
= 6854 48
ind 65
= 6757 1
subst 3170 48 0 3168 3172
mul0 1
law 6859
subst 6857 0 48 6858 6860
mp 6855 6856 6861
= 478 1
+ 59 5
+ 69 17
= 6865 1
+ 64 5
* 6 17
= 1 6868
spec 62 1 827
spec 61 5 6870
refl 6850
law 6872
subst 6869 6850 6867 6871 6873
= 6865 42
refl 6864
law 6876
subst 6875 59 64 827 6877
subst 6866 6867 6850 6874 6878
mulS 5 1
law 6880
subst 6863 6864 6850 6879 6881
intro 6882
gen 6883
mp 6853 6862 6884
gen 6885
mp 67 6848 6886
intro 6887
* 6 178
+ 6849 178
= 6889 6890
imp 61 6891
all 6892
+ 6854 0
= 5244 6894
ind 61
= 5248 1
+ 6757 0
= 1 6898
add0 6854
law 6900
refl 6894
law 6902
subst 6899 6894 6854 6901 6903
= 1 6757
refl 6854
law 6906
subst 6905 6854 0 6860 6907
subst 1506 6854 6894 6904 6908
subst 6897 0 6894 6909 5252
mp 6895 6896 6910
* 153 6
= 6912 1
+ 4445 153
= 6914 1
+ 60 6
+ 69 5
+ 6917 153
= 6918 1
+ 60 5
s 6920
+ 6917 17
s 6922
= 6923 1
+ 6864 1
s 6925
+ 6865 5
s 6927
= 6928 1
+ 6864 178
+ 6865 6
= 6931 5903
= 1 478
refl 6849
law 6934
subst 6933 6849 6864 6881 6935
refl 6930
law 6937
subst 6932 6864 6849 6936 6938
= 1 6931
addS 6864 1
law 6941
subst 6940 6930 6926 6942 6938
subst 6929 6930 6890 6939 6943
= 6923 178
+ 6917 1
+ 305 5
= 6946 6947
+ 3606 1
+ 426 5
= 6949 6950
all 6951
spec 29 59 827
spec 6952 1 6953
spec 6948 5 6954
refl 6921
law 6956
subst 6945 6920 6925 6955 6957
subst 6924 6926 6890 6944 6958
addS 60 5
law 6960
subst 6919 6921 6890 6959 6961
= 6914 5907
subst 6963 58 60 827 5372
subst 6915 6916 6890 6962 6964
mulS 6 1
law 6966
subst 6913 5370 6890 6965 6967
intro 6968
gen 6969
mp 6893 6911 6970
gen 6971
mp 63 6888 6972
intro 6973
* 51 178
= 6975 178
imp 56 6976
all 6977
* 51 0
= 6979 0
ind 56
mul0 51
law 6982
mp 6980 6981 6983
* 51 6
= 6985 1
+ 55 51
+ 990 51
= 6988 1
+ 55 0
s 6990
+ 990 0
s 6992
= 6993 1
subst 2279 55 1 827 2282
= 6993 178
add0 55
law 6997
refl 6991
law 6999
subst 6996 6990 55 6998 7000
subst 6994 2249 178 6995 7001
addS 55 0
law 7003
subst 6989 6991 178 7002 7004
mulS 51 1
law 7006
subst 6986 6987 178 7005 7007
intro 7008
gen 7009
mp 6978 6984 7010
mp 57 6974 7011
intro 7012
= 2949 1
+ 6854 1
+ 6757 5
= 7016 1
= 7016 13
refl 7015
law 7019
subst 7018 6854 0 6860 7020
subst 7017 2 1 4103 7021
mulS 1 0
law 7023
subst 7014 7015 1 7022 7024
gen 7025
mp 54 7013 7026
intro 7027
* 0 178
= 7029 0
imp 49 7030
all 7031
= 580 0
ind 49
mp 7033 7034 3094
* 0 6
= 7036 1
+ 48 0
+ 3169 0
= 7039 1
add0 48
law 7041
subst 7040 48 0 827 7042
mulS 0 1
law 7044
subst 7037 7038 0 7043 7045
intro 7046
gen 7047
mp 7032 7035 7048
mp 50 7028 7049
intro 7050
= 107 25
= 106 17
imp 7052 7053
= 122 8
imp 7055 4178
all 7056
spec 40 17 827
spec 7057 5 7058
spec 7054 1 7059
= 129 1
= 5991 1
spec 14 5 2259
subst 7062 13 8 7063 827
subst 7061 42 8 7064 6032
mp 36 7060 7065
intro 7066
gen 7067
gen 7068
gen 7069
mp 47 7051 7070
intro 7071
+ 17 178
= 7073 5901
imp 7074 37
imp 38 7075
all 7076
= 2265 1035
imp 7078 98
ind 38
subst 6679 1035 1 2269 827
subst 408 2265 1 7081 5922
intro 7082
mp 7079 7080 7083
= 5987 9
inj 25 8
law 7086
+ 106 6
= 7088 1
subst 7089 5901 9 6837 827
= 1 7088
addS 17 1
law 7092
refl 7073
law 7094
subst 7091 7073 5987 7093 7095
subst 5989 7073 9 7090 7096
mp 7085 7087 7097
mp 36 827 7098
intro 7099
intro 7100
gen 7101
mp 7077 7084 7102
gen 7103
gen 7104
mp 41 7072 7105
intro 7106
+ 106 18
= 7108 1
+ 3696 5
= 7110 1
+ 6496 1
+ 17 106
+ 7113 1
+ 17 107
= 7114 7115
spec 6474 17 6475
spec 7116 1 7117
= 7110 13
spec 3729 5 3730
refl 19
law 7121
subst 7119 18 6496 7120 7122
subst 7111 7112 31 7118 7123
= 1 7110
+ 3696 1
+ 106 25
= 7126 7127
= 6603 6517
all 7129
spec 23 17 827
spec 7130 5 7131
spec 7128 1 7132
subst 7125 19 20 7133 7122
subst 7109 19 31 7124 7134
gen 7135
gen 7136
gen 7137
mp 35 7107 7138
intro 7139
+ 17 13
+ 129 17
= 1 7142
spec 7130 1 7131
spec 6473 5 7144
refl 26
law 7146
subst 7143 26 7141 7145 7147
= 7108 107
refl 20
law 7150
subst 7149 8 13 5930 7151
subst 7109 7141 26 7148 7152
subst 7111 20 26 7153 7133
gen 7154
gen 7155
gen 7156
mp 30 7140 7157
intro 7158
+ 18 178
+ 17 5901
= 7160 7161
imp 21 7162
all 7163
+ 8 0
+ 5 1035
= 7165 7166
ind 21
+ 18 0
= 7169 1
= 18 25
= 1 2265
refl 1035
law 7173
subst 7172 1035 1 2269 7174
refl 8
law 7176
subst 7171 1 1035 7175 7177
add0 8
law 7179
subst 7170 8 7166 7178 7180
mp 7167 7168 7181
+ 3696 6
= 7183 1
s 19
s 7110
= 7186 1
s 20
s 7108
= 7189 1
+ 17 9
+ 106 6790
= 7192 107
= 1 5915
subst 7194 5901 9 6837 5961
refl 7191
law 7196
subst 7193 9 5901 7195 7197
= 1 7192
addS 17 8
law 7200
subst 7199 7191 7188 7201 7197
subst 7190 7191 7161 7198 7202
= 7186 178
refl 7185
law 7205
subst 7204 19 20 827 7206
subst 7187 7188 7161 7203 7207
addS 18 1
law 7209
subst 7184 7185 7161 7208 7210
intro 7211
gen 7212
mp 7164 7182 7213
gen 7214
gen 7215
mp 24 7159 7216
intro 7217
+ 178 5
= 5901 7219
imp 14 7220
all 7221
= 1035 2
ind 14
+ 0 5
= 1 7225
refl 2
law 7227
subst 7226 2 1 4103 7228
subst 6677 1 2 7229 2269
mp 7223 7224 7230
= 6790 1
s 13
+ 6 17
= 1 7234
spec 11 1 827
spec 10 5 7236
refl 7219
law 7238
subst 7235 7219 7233 7237 7239
= 6790 178
refl 9
law 7242
subst 7241 8 13 827 7243
subst 7232 7233 7219 7240 7244
subst 5916 9 7219 7245 6837
intro 7246
gen 7247
mp 7222 7231 7248
gen 7249
mp 16 7218 7250
intro 7251
+ 6 178
s 5901
= 7253 7254
imp 10 7255
all 7256
+ 178 0
= 7258 2264
ind 10
+ 6 0
= 7261 1
subst 269 1 1035 7175 5878
add0 178
law 7264
subst 7262 178 2264 7263 7265
mp 7259 7260 7266
+ 153 6
= 7268 1
s 7
s 5917
= 7271 1
s 9
s 6790
= 7274 178
refl 7273
law 7276
subst 7275 9 5901 7195 7277
= 7271 178
refl 7270
law 7280
subst 7279 7 9 827 7281
subst 7272 7273 7254 7278 7282
addS 6 1
law 7284
subst 7269 7270 7254 7283 7285
intro 7286
gen 7287
mp 7257 7267 7288
gen 7289
mp 12 7252 7290
intro 7291
+ 0 178
= 7293 178
imp 3 7294
all 7295
= 3089 0
ind 3
mp 7297 7298 3091
+ 0 6
= 7300 1
s 2
s 7225
= 7303 178
refl 7302
law 7305
subst 7304 2 1 827 7306
addS 0 1
law 7308
subst 7301 7302 178 7307 7309
intro 7310
gen 7311
mp 7296 7299 7312
mp 4 7292 7313"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((n0 = (Nat.succ 0)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((n0 = 0) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((n1 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → False))) → False)) → False) → ((Nat.succ n0) = n1)) → ((((Nat.succ n0) = n1) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → False))) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((Nat.succ n0) = (Nat.succ n1)) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False))) → (((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((n0 = (Nat.succ 0)) → False))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((n0 = 0) → False))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → ((n1 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → False)))) → ((Nat.succ n0) = n1)) ∧ (((Nat.succ n0) = n1) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((Nat.succ n0) = (Nat.succ n1)) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n3) = n0))))) → (((∃ n3 : Nat, ((n1 + n3) = n2)) → (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0))) ∧ ((∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0)) → (∃ n3 : Nat, ((n1 + n3) = n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) :=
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
