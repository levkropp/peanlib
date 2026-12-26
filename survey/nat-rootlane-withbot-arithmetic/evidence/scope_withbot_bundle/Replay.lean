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
  peanis_table% "v n2
z
= 0 1
v n0
= 3 1
imp 2 4
v n1
= 6 1
imp 7 4
v n4
s 6
= 9 10
v n3
s 3
= 12 13
+ 6 3
s 15
= 0 16
imp 14 17
imp 11 18
all 19
all 20
bot
imp 21 22
imp 8 23
imp 24 22
imp 25 22
imp 5 26
imp 27 22
s 1
= 3 29
= 0 29
= 6 29
imp 32 22
imp 31 33
imp 34 22
imp 30 35
imp 35 30
imp 37 22
imp 36 38
imp 39 22
imp 28 40
all 41
all 42
all 43
s 29
= 3 45
= 6 45
imp 47 22
imp 31 48
imp 49 22
imp 50 22
= 0 45
imp 52 33
imp 53 22
imp 51 54
imp 46 55
imp 55 46
imp 57 22
imp 56 58
imp 59 22
imp 28 60
all 61
all 62
all 63
s 45
= 3 65
= 6 65
imp 67 22
imp 31 68
imp 69 22
imp 70 22
imp 52 48
imp 72 22
imp 73 22
= 0 65
imp 75 33
imp 76 22
imp 74 77
imp 71 78
imp 66 79
imp 79 66
imp 81 22
imp 80 82
imp 83 22
imp 28 84
all 85
all 86
all 87
s 65
= 3 89
= 6 89
imp 91 22
imp 31 92
imp 93 22
imp 94 22
imp 52 68
imp 96 22
imp 97 22
imp 75 48
imp 99 22
imp 100 22
= 0 89
imp 102 33
imp 103 22
imp 101 104
imp 98 105
imp 95 106
imp 90 107
imp 107 90
imp 109 22
imp 108 110
imp 111 22
imp 28 112
all 113
all 114
all 115
+ 29 3
= 117 10
imp 118 22
all 119
imp 120 22
all 121
+ 10 3
= 123 29
imp 124 22
all 125
imp 126 22
imp 127 4
imp 4 127
imp 129 22
imp 128 130
imp 131 22
all 132
+ 45 3
= 134 6
imp 135 22
all 136
imp 137 22
imp 138 138
imp 139 22
imp 139 140
imp 141 22
all 142
= 123 45
imp 144 22
all 145
imp 146 22
= 15 29
imp 148 22
all 149
imp 150 22
imp 147 151
imp 151 147
imp 153 22
imp 152 154
imp 155 22
all 156
= 45 1
imp 158 4
= 45 13
imp 160 17
imp 11 161
all 162
all 163
imp 164 22
imp 159 165
imp 166 22
imp 167 22
imp 5 168
imp 169 22
s 12
+ 171 3
= 172 0
imp 173 22
all 174
imp 175 22
= 15 0
imp 177 22
all 178
imp 179 22
imp 176 180
imp 170 181
all 182
all 183
all 184
imp 185 22
imp 157 186
imp 187 22
imp 188 22
imp 143 189
imp 190 22
imp 191 22
imp 133 192
imp 193 22
imp 194 22
imp 122 195
imp 196 22
imp 197 22
imp 116 198
imp 199 22
imp 200 22
imp 88 201
imp 202 22
imp 203 22
imp 64 204
imp 205 22
imp 206 22
imp 44 207
imp 208 22"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
v n4
+ 77 1
= 78 62
imp 79 44
all 80
imp 81 44
+ 77 17
+ 83 1
+ 62 5
= 84 85
imp 86 44
all 87
imp 88 44
imp 58 89
imp 82 90
all 91
all 92
all 93
all 94
+ 85 1
= 96 18
imp 97 44
all 98
imp 99 44
imp 100 67
all 101
all 102
all 103
s 17
+ 105 1
= 106 6
imp 107 44
all 108
imp 109 44
imp 58 110
all 111
all 112
= 7 5
imp 114 44
all 115
imp 116 44
imp 117 44
all 118
= 106 5
imp 120 44
all 121
imp 122 44
imp 54 44
imp 123 124
all 125
all 126
= 1 0
imp 128 44
s 1
= 5 130
imp 131 44
all 132
imp 133 44
imp 129 134
all 135
imp 124 123
imp 58 137
all 138
all 139
= 8 17
imp 141 44
all 142
imp 143 44
imp 144 54
imp 58 145
all 146
all 147
s 0
+ 149 1
= 150 6
imp 151 44
all 152
imp 153 44
all 154
imp 110 58
all 156
all 157
s 77
+ 159 1
= 160 62
imp 161 44
all 162
imp 163 44
s 83
+ 165 1
= 166 85
imp 167 44
all 168
imp 169 44
imp 58 170
imp 164 171
all 172
all 173
all 174
all 175
= 17 0
imp 177 128
= 5 0
imp 179 128
= 77 6
= 62 130
= 17 9
imp 182 183
imp 181 184
all 185
all 186
imp 187 44
imp 180 188
imp 189 44
imp 190 44
imp 178 191
imp 192 44
imp 177 44
imp 179 44
= 18 130
imp 195 196
imp 194 197
imp 193 198
all 199
all 200
all 201
= 1 149
= 17 149
= 5 149
imp 205 44
imp 204 206
imp 207 44
imp 203 208
imp 208 203
imp 210 44
imp 209 211
imp 212 44
imp 193 213
all 214
all 215
all 216
s 149
= 1 218
= 5 218
imp 220 44
imp 204 221
imp 222 44
imp 223 44
= 17 218
imp 225 206
imp 226 44
imp 224 227
imp 219 228
imp 228 219
imp 230 44
imp 229 231
imp 232 44
imp 193 233
all 234
all 235
all 236
s 218
= 1 238
= 5 238
imp 240 44
imp 204 241
imp 242 44
imp 243 44
imp 225 221
imp 245 44
imp 246 44
= 17 238
imp 248 206
imp 249 44
imp 247 250
imp 244 251
imp 239 252
imp 252 239
imp 254 44
imp 253 255
imp 256 44
imp 193 257
all 258
all 259
all 260
s 238
= 1 262
= 5 262
imp 264 44
imp 204 265
imp 266 44
imp 267 44
imp 225 241
imp 269 44
imp 270 44
imp 248 221
imp 272 44
imp 273 44
= 17 262
imp 275 206
imp 276 44
imp 274 277
imp 271 278
imp 268 279
imp 263 280
imp 280 263
imp 282 44
imp 281 283
imp 284 44
imp 193 285
all 286
all 287
all 288
= 7 149
imp 290 44
all 291
imp 292 44
imp 293 128
imp 128 293
imp 295 44
imp 294 296
imp 297 44
all 298
+ 218 1
= 300 5
imp 301 44
all 302
imp 303 44
imp 304 304
imp 305 44
imp 305 306
imp 307 44
all 308
= 7 218
imp 310 44
all 311
imp 312 44
= 8 149
imp 314 44
all 315
imp 316 44
imp 313 317
imp 317 313
imp 319 44
imp 318 320
imp 321 44
all 322
= 218 0
imp 324 128
= 218 130
imp 326 183
imp 181 327
all 328
all 329
imp 330 44
imp 325 331
imp 332 44
imp 333 44
imp 178 334
imp 335 44
s 62
+ 337 1
= 338 17
imp 339 44
all 340
imp 341 44
imp 342 144
imp 336 343
all 344
all 345
all 346
imp 347 44
imp 323 348
imp 349 44
imp 350 44
imp 309 351
imp 352 44
imp 353 44
imp 299 354
imp 355 44
imp 356 44
imp 155 357
imp 358 44
imp 359 44
imp 289 360
imp 361 44
imp 362 44
imp 261 363
imp 364 44
imp 365 44
imp 237 366
imp 367 44
hyp
mp 217 369 369
mp 237 369 369
mp 261 369 369
mp 289 369 369
mp 155 369 369
mp 299 369 369
mp 309 369 369
mp 323 369 369
mp 347 377 369
intro 378
mp 350 376 379
intro 380
mp 353 375 381
intro 382
mp 356 374 383
intro 384
mp 359 373 385
intro 386
mp 362 372 387
intro 388
mp 365 371 389
intro 390
mp 368 370 391
intro 392
intro 393
imp 182 44
all 395
spec 135 17 369
mp 194 397 369
= 25 62
imp 399 44
all 400
imp 401 44
= 8 77
imp 403 44
all 404
imp 405 44
= 159 1
s 130
s 6
= 409 1
+ 1 149
s 411
= 1 17
= 218 218
v n5
= 415 6
= 62 9
imp 326 417
imp 416 418
all 419
imp 324 179
all 420
imp 422 44
imp 421 423
= 62 0
imp 425 179
imp 424 44
imp 427 44
imp 426 428
mp 427 369 369
intro 430
intro 431
mp 429 369 432
intro 433
dne 434
mp 422 369 369
intro 436
intro 437
mp 424 435 438
intro 439
dne 440
spec 420 1 441
spec 328 149 442
mp 182 443 369
refl 218
law 445
mp 414 444 446
refl 5
law 448
subst 413 5 412 447 449
+ 149 150
+ 5 149
s 452
= 1 453
= 453 1
+ 150 149
+ 149 5
+ 457 149
= 458 1
+ 149 411
+ 149 452
= 461 150
spec 15 1 369
spec 14 149 463
refl 460
law 465
subst 462 411 150 464 466
+ 457 1
+ 149 8
= 468 469
all 470
spec 23 149 369
spec 471 1 472
spec 470 149 473
subst 459 460 451 467 474
s 150
= 1 458
+ 150 0
s 478
+ 457 0
s 480
= 481 130
add0 150
law 483
refl 479
law 485
subst 482 478 150 484 486
addS 150 0
law 488
subst 459 479 476 487 489
refl 456
law 491
subst 477 456 476 490 492
= 453 130
refl 412
law 495
subst 494 411 150 464 496
subst 455 476 456 493 497
subst 455 456 451 475 498
subst 454 412 451 499 496
= 409 130
= 6 1
= 1 452
= 452 1
+ 1 0
s 505
+ 5 0
s 507
= 508 130
add0 1
law 510
refl 506
law 512
subst 509 505 1 511 513
addS 1 0
law 515
subst 504 506 130 514 516
refl 411
law 518
subst 503 411 130 517 519
subst 502 411 150 464 520
refl 408
law 522
subst 501 130 150 521 523
subst 410 476 456 493 524
subst 410 456 451 475 525
subst 410 451 412 500 526
subst 410 412 5 450 527
= 159 130
refl 337
law 530
subst 529 62 130 369 531
subst 407 408 5 528 532
subst 406 337 5 533 369
mp 402 369 534
intro 535
gen 536
mp 396 398 537
intro 538
dne 539
mp 144 369 540
intro 541
= 8 62
imp 543 44
all 544
imp 545 44
= 1 5
mp 178 369 369
intro 548
intro 549
mp 335 369 550
intro 551
dne 552
mp 177 553 369
refl 1
law 555
subst 547 1 0 554 556
spec 52 5 369
subst 546 0 1 557 558
mp 144 369 559
intro 560
mp 194 542 561
intro 562
dne 563
intro 564
intro 565
gen 566
gen 567
gen 568
mp 347 394 569
intro 570
spec 157 1 369
spec 156 149 572
mp 313 573 369
intro 574
mp 318 369 575
spec 112 1 369
spec 111 149 577
mp 317 578 369
intro 579
mp 319 576 580
intro 581
gen 582
mp 323 571 583
intro 584
intro 369
mp 305 369 586
mp 305 587 586
intro 588
gen 589
mp 309 585 590
intro 591
= 8 0
imp 593 44
all 594
imp 595 44
spec 147 1 369
spec 146 0 597
spec 156 0 572
mp 293 599 369
mp 596 598 600
spec 52 1 369
mp 52 601 602
intro 603
mp 294 369 604
subst 547 1 0 369 556
spec 154 0 369
subst 293 0 1 606 607
intro 608
mp 295 605 609
intro 610
gen 611
mp 299 592 612
intro 613
= 150 130
spec 152 1 369
= 1 6
refl 130
law 618
subst 617 130 150 521 619
mp 615 616 620
intro 621
gen 622
mp 155 614 623
intro 624
= 150 62
imp 626 44
all 627
imp 628 44
imp 204 44
= 300 62
imp 631 44
all 632
imp 633 44
imp 225 44
+ 238 1
= 636 62
imp 637 44
all 638
imp 639 44
imp 248 44
+ 262 1
= 642 62
imp 643 44
all 644
imp 645 44
mp 275 369 369
+ 262 5
+ 262 149
= 648 649
= 37 411
imp 651 204
+ 1 62
= 653 13
= 62 5
imp 654 655
all 656
spec 41 5 369
spec 657 149 658
spec 652 262 659
+ 262 17
= 661 1
+ 62 17
= 663 1
s 262
= 665 1
+ 149 149
+ 149 667
+ 149 668
+ 149 669
= 1 649
= 649 1
+ 669 149
= 673 1
+ 668 149
+ 149 675
= 676 150
= 675 1
+ 667 149
+ 149 679
= 680 150
+ 667 1
= 682 451
spec 471 149 472
spec 683 149 684
refl 680
law 686
subst 681 679 668 685 687
+ 668 1
+ 149 682
= 689 690
spec 471 667 472
spec 691 149 692
subst 678 680 669 688 693
refl 676
law 695
subst 677 675 669 694 696
+ 669 1
+ 149 689
= 698 699
spec 471 668 472
spec 700 149 701
subst 674 676 670 697 702
= 649 411
= 262 1
s 668
= 1 675
+ 668 0
s 708
= 709 130
add0 668
law 711
refl 709
law 713
subst 710 708 668 712 714
addS 668 0
law 716
subst 678 709 706 715 717
refl 675
law 719
subst 707 675 706 718 720
= 262 130
= 238 1
s 667
= 1 679
= 679 1
+ 667 0
s 727
= 728 130
add0 667
law 730
refl 728
law 732
subst 729 727 667 731 733
addS 667 0
law 735
subst 726 728 724 734 736
refl 679
law 738
subst 725 679 724 737 739
= 238 130
= 1 667
= 667 1
+ 149 0
s 744
= 745 130
add0 149
law 747
refl 745
law 749
subst 746 744 149 748 750
addS 149 0
law 752
subst 743 745 218 751 753
refl 667
law 755
subst 742 667 218 754 756
refl 238
law 758
subst 741 218 667 757 759
subst 723 724 679 740 760
subst 723 679 668 685 761
refl 262
law 763
subst 722 238 668 762 764
subst 705 706 675 721 765
subst 705 675 669 694 766
refl 649
law 768
subst 704 262 669 767 769
subst 672 673 670 703 770
subst 671 649 670 771 769
s 669
= 1 673
+ 669 0
s 775
= 776 130
add0 669
law 778
refl 776
law 780
subst 777 775 669 779 781
addS 669 0
law 783
subst 674 776 773 782 784
refl 673
law 786
subst 774 673 773 785 787
= 665 130
refl 665
law 790
subst 789 262 669 767 791
subst 666 773 673 788 792
subst 666 673 670 703 793
subst 666 670 649 772 794
= 6 130
subst 796 1 262 369 619
imp 425 128
= 77 130
imp 799 183
imp 416 800
all 801
all 802
imp 803 44
imp 178 804
imp 805 44
imp 806 44
imp 798 807
imp 808 44
imp 425 44
= 663 130
imp 194 811
imp 810 812
imp 809 813
= 77 0
imp 815 128
v n6
= 817 6
imp 818 184
all 819
all 820
imp 821 44
imp 180 822
imp 823 44
imp 824 44
imp 816 825
imp 826 44
imp 815 44
+ 77 5
= 829 130
imp 195 830
imp 828 831
imp 827 832
all 833
spec 201 17 369
spec 834 5 835
spec 814 1 836
mp 193 837 369
mp 194 838 369
mp 195 839 369
subst 664 130 665 797 840
subst 664 665 649 795 841
= 661 37
= 1 62
refl 17
law 845
subst 844 17 262 369 846
refl 648
law 848
subst 843 262 17 847 849
subst 662 18 649 842 850
mp 650 660 851
mp 205 647 852
intro 853
intro 854
intro 855
intro 856
intro 857
= 63 262
imp 859 44
all 860
imp 861 44
= 78 5
imp 863 44
all 864
imp 865 44
= 62 1
imp 406 867
imp 866 868
spec 147 17 369
spec 869 262 870
= 338 665
imp 872 44
all 873
imp 874 44
= 160 6
imp 876 44
all 877
imp 878 44
imp 879 866
spec 157 17 369
spec 880 262 881
+ 0 62
s 883
+ 884 1
= 885 665
imp 886 44
all 887
imp 888 44
= 338 884
imp 890 44
all 891
imp 892 44
+ 0 77
s 894
= 160 895
imp 896 44
all 897
imp 898 44
+ 895 1
= 900 5
imp 901 44
all 902
imp 903 44
= 160 5
imp 905 44
all 906
imp 907 44
imp 904 908
imp 899 909
s 415
+ 911 1
= 912 17
imp 913 44
all 914
imp 915 44
= 912 5
imp 917 44
all 918
imp 919 44
imp 58 920
imp 916 921
all 922
+ 0 17
s 924
spec 75 105 369
spec 923 925 926
spec 910 665 927
= 105 925
= 337 1
imp 930 908
spec 60 105 369
spec 931 925 932
+ 149 17
= 1 884
= 884 1
+ 17 149
= 63 653
spec 15 17 369
spec 938 149 939
+ 62 149
= 1 941
= 941 1
+ 17 0
s 944
+ 62 0
s 946
= 947 130
add0 17
law 949
refl 945
law 951
subst 948 944 17 950 952
addS 17 0
law 954
subst 943 945 105 953 955
refl 937
law 957
subst 942 937 105 956 958
= 884 130
spec 3 17 369
refl 925
law 962
subst 960 924 17 961 963
subst 936 105 937 959 964
subst 936 937 934 940 965
subst 935 925 934 966 963
subst 930 937 934 940 959
subst 930 934 925 967 968
mp 929 933 969
mp 893 928 970
+ 17 62
+ 972 1
= 973 665
imp 974 44
all 975
imp 976 44
= 885 972
imp 978 44
all 979
imp 980 44
+ 62 77
= 900 982
imp 983 44
all 984
imp 985 44
+ 982 1
= 987 5
imp 988 44
all 989
imp 990 44
imp 991 904
imp 986 992
+ 0 415
s 994
+ 995 1
= 996 17
imp 997 44
all 998
imp 999 44
= 996 5
imp 1001 44
all 1002
imp 1003 44
imp 58 1004
imp 1000 1005
all 1006
+ 5 17
spec 75 925 369
spec 1007 1008 1009
spec 993 665 1010
= 63 62
imp 1012 44
all 1013
imp 1014 44
= 150 17
imp 1016 44
all 1017
imp 1018 44
= 900 85
imp 1020 44
all 1021
imp 1022 44
imp 866 1023
imp 629 1024
= 150 77
imp 1026 44
all 1027
imp 1028 44
+ 925 1
= 1030 829
imp 1031 44
all 1032
imp 1033 44
imp 58 1034
imp 1029 1035
all 1036
= 1030 85
imp 1038 44
all 1039
imp 1040 44
imp 58 1041
imp 629 1042
all 1043
all 1044
spec 175 0 369
spec 1045 5 1046
spec 1037 17 1047
spec 1025 17 1048
= 0 5
imp 1050 44
= 2 17
imp 1052 44
all 1053
imp 1054 44
= 0 1
imp 1056 44
= 150 5
imp 1058 44
all 1059
imp 1060 44
imp 1057 1061
imp 52 1062
spec 139 0 369
spec 1063 5 1064
mp 1055 1065 558
refl 0
law 1067
subst 128 0 5 369 1068
mp 179 369 1069
intro 1070
mp 1051 1066 1071
mp 1019 1049 1072
spec 47 17 369
mp 1015 1073 1074
mp 981 1011 1075
= 1008 665
= 972 1
imp 1078 991
spec 60 1008 369
spec 1079 665 1080
= 1 663
spec 938 5 939
refl 18
law 1084
subst 1082 18 1008 1083 1085
subst 1078 18 665 841 1086
mp 1077 1081 1087
mp 977 1076 1088
mp 889 971 1089
mp 875 882 1090
mp 862 871 1091
mp 646 1092 369
mp 275 858 1093
intro 1094
= 238 17
imp 1096 44
= 636 5
imp 1098 44
all 1099
imp 1100 44
imp 723 44
= 642 5
imp 1103 44
all 1104
imp 1105 44
imp 1102 1106
imp 1101 1107
spec 139 238 369
spec 1108 17 1109
mp 640 1110 369
subst 239 238 17 369 759
mp 248 369 1112
intro 1113
mp 1097 1111 1114
mp 646 1095 1115
mp 280 369 1116
intro 1117
mp 248 369 369
+ 238 5
+ 238 218
= 1120 1121
+ 1 218
= 37 1123
imp 1124 225
spec 657 218 658
spec 1125 238 1126
+ 238 17
= 1128 1
= 1 1121
= 1121 1
+ 668 667
= 1132 1
+ 667 667
+ 149 1134
= 1135 150
spec 683 667 684
refl 1135
law 1138
subst 1136 1134 669 1137 1139
spec 691 667 692
subst 1133 1135 670 1140 1141
+ 668 218
= 1143 689
refl 1143
law 1145
subst 1144 218 667 757 1146
= 1121 1123
refl 1121
law 1149
subst 1148 238 668 762 1150
subst 1131 1143 1132 1147 1151
subst 1131 1132 670 1142 1152
subst 1130 1121 670 1153 1150
subst 666 670 1121 1154 794
subst 664 665 1121 1155 841
= 1128 37
subst 844 17 238 369 846
refl 1120
law 1159
subst 1157 238 17 1158 1160
subst 1129 18 1121 1156 1161
mp 1122 1127 1162
mp 220 1119 1163
intro 1164
mp 273 369 1165
intro 1166
dne 1167
intro 1168
intro 1169
intro 1170
mp 280 369 1171
intro 1172
mp 641 1118 1173
intro 1174
dne 1175
intro 1176
= 218 17
imp 1178 44
= 218 1
imp 1180 44
imp 1181 1101
imp 304 1182
spec 139 218 369
spec 1183 17 1184
mp 634 1185 369
subst 219 218 17 369 446
mp 225 369 1187
intro 1188
mp 1179 1186 1189
mp 640 1177 1190
mp 280 369 1191
intro 1192
mp 225 369 369
+ 218 5
+ 218 238
= 1195 1196
+ 1 238
= 37 1198
imp 1199 248
spec 657 238 658
spec 1200 218 1201
+ 218 17
= 1203 1
= 1 1196
= 1196 1
+ 667 668
spec 683 668 684
+ 667 238
= 1209 682
refl 1209
law 1211
subst 1210 238 668 762 1212
= 1196 1198
refl 1196
law 1215
subst 1214 218 667 757 1216
subst 1206 1209 1207 1213 1217
subst 1206 1207 670 1208 1218
subst 1205 1196 670 1219 1216
subst 666 670 1196 1220 794
subst 664 665 1196 1221 841
= 1203 37
subst 844 17 218 369 846
refl 1195
law 1225
subst 1223 218 17 1224 1226
subst 1204 18 1196 1222 1227
mp 1197 1202 1228
mp 240 1194 1229
intro 1230
mp 270 369 1231
intro 1232
dne 1233
intro 1234
intro 1235
mp 280 369 1236
intro 1237
mp 635 1193 1238
intro 1239
dne 1240
intro 1241
= 149 17
imp 1243 44
= 149 1
imp 1245 44
imp 1246 304
imp 1061 1247
spec 139 149 369
spec 1248 17 1249
mp 629 1250 369
refl 149
law 1252
subst 203 149 17 369 1253
mp 204 369 1254
intro 1255
mp 1244 1251 1256
mp 634 1242 1257
mp 280 369 1258
intro 1259
mp 204 369 369
+ 149 262
= 457 1262
+ 1 262
= 37 1264
imp 1265 275
spec 657 262 658
spec 1266 149 1267
= 934 1
= 1 1262
= 1262 150
refl 1262
law 1272
subst 1271 262 669 767 1273
subst 1270 1262 670 1274 1273
subst 666 670 1262 1275 794
subst 664 665 1262 1276 841
= 934 37
subst 844 17 149 369 846
refl 457
law 1280
subst 1278 149 17 1279 1281
subst 1269 18 1262 1277 1282
mp 1263 1268 1283
mp 264 1261 1284
intro 1285
mp 267 369 1286
intro 1287
dne 1288
intro 1289
mp 280 369 1290
intro 1291
mp 630 1260 1292
intro 1293
dne 1294
intro 1295
= 0 17
imp 1297 44
= 2 62
imp 1299 44
all 1300
imp 1301 44
spec 1063 17 1064
spec 52 17 369
mp 1302 1303 1304
subst 128 0 17 369 1068
mp 177 369 1306
intro 1307
mp 1298 1305 1308
mp 629 1296 1309
intro 1310
= 0 262
= 150 262
imp 1313 44
all 1314
imp 1315 44
imp 1061 1057
spec 126 0 369
spec 1317 262 1318
spec 154 238 369
mp 1316 1319 1320
mp 190 369 369
intro 1322
intro 1323
mp 192 369 1324
intro 1325
dne 1326
mp 180 369 369
intro 1328
intro 1329
mp 189 1327 1330
intro 1331
dne 1332
mp 179 1333 369
subst 547 1 0 1334 556
subst 1056 1 262 369 1335
mp 1312 1321 1336
intro 1337
mp 195 1311 1338
intro 1339
mp 192 369 550
intro 1341
dne 1342
mp 177 1343 369
subst 547 1 0 1344 556
subst 1056 1 262 369 1345
mp 1312 1321 1346
intro 1347
mp 194 1340 1348
intro 1349
mp 281 369 1350
+ 238 0
s 1352
= 1353 1
subst 263 262 669 767 764
= 1353 130
= 1352 1
= 1352 505
refl 1352
law 1359
subst 1358 238 668 762 1360
subst 1357 708 668 712 1361
refl 1353
law 1363
subst 1356 1352 668 1362 1364
subst 1354 706 675 721 1365
subst 1354 675 669 694 1366
subst 1354 669 262 1355 1367
= 62 262
= 17 130
s 636
= 5 1371
imp 1370 1372
imp 1369 1373
mp 187 369 369
intro 1375
intro 1376
mp 189 1327 1377
intro 1378
dne 1379
spec 186 238 1380
spec 1374 0 1381
mp 275 1382 369
mp 205 1383 369
subst 54 1353 262 1368 1384
intro 1385
mp 205 369 369
intro 1387
intro 1388
mp 276 369 1389
intro 1390
dne 1391
mp 205 1386 1392
intro 1393
intro 647
intro 1395
mp 276 369 1396
intro 1397
dne 1398
mp 275 1394 1399
intro 1400
mp 268 369 369
mp 271 1402 369
mp 274 1403 369
mp 277 1401 1404
mp 263 369 1405
intro 1406
+ 218 149
s 1408
= 1409 1
= 1409 130
= 1408 1
= 1408 411
refl 1408
law 1414
subst 1413 218 667 757 1415
subst 1412 679 668 685 1416
refl 1409
law 1418
subst 1411 1408 668 1417 1419
subst 1410 706 675 721 1420
subst 1410 675 669 694 1421
subst 1410 669 262 1355 1422
= 62 238
s 300
= 5 1425
imp 1370 1426
imp 1424 1427
spec 186 218 1380
spec 1428 149 1429
mp 248 1430 369
mp 220 1431 369
subst 54 1409 262 1423 1432
intro 1433
mp 220 369 369
intro 1435
intro 1436
mp 272 369 1437
intro 1438
dne 1439
mp 220 1434 1440
intro 1441
intro 1119
intro 1443
mp 272 369 1444
intro 1445
dne 1446
mp 248 1442 1447
intro 1448
mp 273 1449 369
mp 263 369 1450
intro 1451
mp 274 1407 1452
intro 1453
dne 1454
mp 263 369 1455
intro 1456
+ 149 218
s 1458
= 1459 1
= 1459 130
= 1458 150
refl 1458
law 1463
subst 1462 218 667 757 1464
refl 1459
law 1466
subst 1461 1458 668 1465 1467
subst 1460 706 675 721 1468
subst 1460 675 669 694 1469
subst 1460 669 262 1355 1470
= 62 218
= 5 476
imp 1370 1473
imp 1472 1474
spec 186 149 1380
spec 1475 218 1476
mp 225 1477 369
mp 240 1478 369
subst 54 1459 262 1471 1479
intro 1480
mp 240 369 369
intro 1482
intro 1483
mp 269 369 1484
intro 1485
dne 1486
mp 240 1481 1487
intro 1488
intro 1194
intro 1490
mp 269 369 1491
intro 1492
dne 1493
mp 225 1489 1494
intro 1495
mp 270 1496 369
mp 263 369 1497
intro 1498
mp 271 1457 1499
intro 1500
dne 1501
mp 263 369 1502
intro 1503
+ 0 238
s 1505
= 1506 1
= 1506 130
= 1505 1
+ 0 668
spec 3 668 369
= 1505 2
refl 1505
law 1513
subst 1512 238 668 762 1514
subst 1509 1510 668 1511 1515
refl 1506
law 1517
subst 1508 1505 668 1516 1518
subst 1507 706 675 721 1519
subst 1507 675 669 694 1520
subst 1507 669 262 1355 1521
= 62 149
s 2
= 5 1524
imp 1370 1525
imp 1523 1526
spec 186 0 1380
spec 1527 238 1528
mp 204 1529 369
mp 264 1530 369
subst 54 1506 262 1522 1531
intro 1532
mp 264 369 369
intro 1534
intro 1535
mp 266 369 1536
intro 1537
dne 1538
mp 264 1533 1539
intro 1540
intro 1261
intro 1542
mp 266 369 1543
intro 1544
dne 1545
mp 204 1541 1546
intro 1547
mp 267 1548 369
mp 263 369 1549
intro 1550
mp 268 1504 1551
intro 1552
dne 1553
intro 1554
mp 282 1351 1555
intro 1556
intro 1557
gen 1558
gen 1559
gen 1560
mp 289 625 1561
intro 1562
+ 238 149
= 1120 1564
spec 652 238 659
= 1 1564
= 1564 1
= 1564 411
refl 1564
law 1570
subst 1569 238 668 762 1571
subst 1568 675 669 694 1572
subst 1567 1564 669 1573 1571
subst 705 669 1564 1574 767
subst 796 1 238 369 619
subst 664 130 262 1576 840
subst 664 262 1564 1575 1577
subst 1129 18 1564 1578 1161
mp 1565 1566 1579
mp 205 1119 1580
intro 1581
intro 1582
intro 1583
intro 1584
= 63 238
imp 1586 44
all 1587
imp 1588 44
spec 869 238 870
= 338 262
imp 1591 44
all 1592
imp 1593 44
spec 880 238 881
= 885 262
imp 1596 44
all 1597
imp 1598 44
spec 910 262 927
mp 893 1600 970
= 973 262
imp 1602 44
all 1603
imp 1604 44
spec 993 262 1010
mp 981 1606 1075
= 1008 262
spec 1079 262 1080
subst 1078 18 262 1577 1086
mp 1608 1609 1610
mp 1605 1607 1611
mp 1599 1601 1612
mp 1594 1595 1613
mp 1589 1590 1614
mp 640 1615 369
mp 248 1585 1616
intro 1617
mp 640 1618 1190
mp 252 369 1619
intro 1620
+ 218 218
= 1195 1622
spec 1125 218 1126
= 1 1622
= 1622 1
+ 667 218
= 1627 682
refl 1627
law 1629
subst 1628 218 667 757 1630
= 1622 1123
refl 1622
law 1633
subst 1632 218 667 757 1634
subst 1626 1627 1134 1631 1635
subst 1626 1134 669 1137 1636
subst 1625 1622 669 1637 1634
subst 705 669 1622 1638 767
subst 664 262 1622 1639 1577
subst 1204 18 1622 1640 1227
mp 1623 1624 1641
mp 220 1194 1642
intro 1643
mp 246 369 1644
intro 1645
dne 1646
intro 1647
intro 1648
mp 252 369 1649
intro 1650
mp 635 1621 1651
intro 1652
dne 1653
intro 1654
mp 634 1655 1257
mp 252 369 1656
intro 1657
+ 149 238
= 457 1659
spec 1200 149 1201
= 1 1659
= 1659 150
refl 1659
law 1664
subst 1663 238 668 762 1665
subst 1662 1659 669 1666 1665
subst 705 669 1659 1667 767
subst 664 262 1659 1668 1577
subst 1269 18 1659 1669 1282
mp 1660 1661 1670
mp 240 1261 1671
intro 1672
mp 243 369 1673
intro 1674
dne 1675
intro 1676
mp 252 369 1677
intro 1678
mp 630 1658 1679
intro 1680
dne 1681
intro 1682
mp 629 1683 1309
intro 1684
= 0 238
= 150 238
imp 1687 44
all 1688
imp 1689 44
spec 1317 238 1318
spec 154 218 369
mp 1690 1691 1692
subst 1056 1 238 369 1335
mp 1686 1693 1694
intro 1695
mp 195 1685 1696
intro 1697
subst 1056 1 238 369 1345
mp 1686 1693 1699
intro 1700
mp 194 1698 1701
intro 1702
mp 253 369 1703
+ 218 0
s 1705
= 1706 1
subst 239 238 668 762 759
= 1706 130
= 1705 1
= 1705 505
refl 1705
law 1712
subst 1711 218 667 757 1713
subst 1710 727 667 731 1714
refl 1706
law 1716
subst 1709 1705 667 1715 1717
subst 1707 724 679 740 1718
subst 1707 679 668 685 1719
subst 1707 668 238 1708 1720
spec 1428 0 1429
mp 248 1722 369
mp 205 1723 369
subst 54 1706 238 1721 1724
intro 1725
mp 249 369 1389
intro 1727
dne 1728
mp 205 1726 1729
intro 1730
mp 249 369 1444
intro 1732
dne 1733
mp 248 1731 1734
intro 1735
mp 244 369 369
mp 247 1737 369
mp 250 1736 1738
mp 239 369 1739
intro 1740
= 724 1
subst 1742 679 668 685 740
subst 1742 668 238 1708 1743
spec 1475 149 1476
mp 225 1745 369
mp 220 1746 369
subst 54 724 238 1744 1747
intro 1748
mp 245 369 1437
intro 1750
dne 1751
mp 220 1749 1752
intro 1753
mp 245 369 1491
intro 1755
dne 1756
mp 225 1754 1757
intro 1758
mp 246 1759 369
mp 239 369 1760
intro 1761
mp 247 1741 1762
intro 1763
dne 1764
mp 239 369 1765
intro 1766
+ 0 218
s 1768
= 1769 1
= 1769 130
= 1768 1
+ 0 667
spec 3 667 369
= 1768 2
refl 1768
law 1776
subst 1775 218 667 757 1777
subst 1772 1773 667 1774 1778
refl 1769
law 1780
subst 1771 1768 667 1779 1781
subst 1770 724 679 740 1782
subst 1770 679 668 685 1783
subst 1770 668 238 1708 1784
spec 1527 218 1528
mp 204 1786 369
mp 240 1787 369
subst 54 1769 238 1785 1788
intro 1789
mp 242 369 1484
intro 1791
dne 1792
mp 240 1790 1793
intro 1794
mp 242 369 1543
intro 1796
dne 1797
mp 204 1795 1798
intro 1799
mp 243 1800 369
mp 239 369 1801
intro 1802
mp 244 1767 1803
intro 1804
dne 1805
intro 1806
mp 254 1704 1807
intro 1808
intro 1809
gen 1810
gen 1811
gen 1812
mp 261 1563 1813
intro 1814
= 1195 1408
spec 652 218 659
= 1 1408
subst 1818 1408 668 1417 1415
subst 723 668 1408 1819 762
subst 796 1 218 369 619
subst 664 130 238 1821 840
subst 664 238 1408 1820 1822
subst 1204 18 1408 1823 1227
mp 1816 1817 1824
mp 205 1194 1825
intro 1826
intro 1827
intro 1828
= 63 218
imp 1830 44
all 1831
imp 1832 44
spec 869 218 870
= 338 238
imp 1835 44
all 1836
imp 1837 44
spec 880 218 881
= 885 238
imp 1840 44
all 1841
imp 1842 44
spec 910 238 927
mp 893 1844 970
= 973 238
imp 1846 44
all 1847
imp 1848 44
spec 993 238 1010
mp 981 1850 1075
= 1008 238
spec 1079 238 1080
subst 1078 18 238 1822 1086
mp 1852 1853 1854
mp 1849 1851 1855
mp 1843 1845 1856
mp 1838 1839 1857
mp 1833 1834 1858
mp 634 1859 369
mp 225 1829 1860
intro 1861
mp 634 1862 1257
mp 228 369 1863
intro 1864
= 457 1458
spec 1125 149 1126
= 1 1458
subst 1868 1458 668 1465 1464
subst 723 668 1458 1869 762
subst 664 238 1458 1870 1822
subst 1269 18 1458 1871 1282
mp 1866 1867 1872
mp 220 1261 1873
intro 1874
mp 223 369 1875
intro 1876
dne 1877
intro 1878
mp 228 369 1879
intro 1880
mp 630 1865 1881
intro 1882
dne 1883
intro 1884
mp 629 1885 1309
intro 1886
= 0 218
= 150 218
imp 1889 44
all 1890
imp 1891 44
spec 1317 218 1318
spec 154 149 369
mp 1892 1893 1894
subst 1056 1 218 369 1335
mp 1888 1895 1896
intro 1897
mp 195 1887 1898
intro 1899
subst 1056 1 218 369 1345
mp 1888 1895 1901
intro 1902
mp 194 1900 1903
intro 1904
mp 229 369 1905
= 745 1
subst 219 218 667 757 446
subst 1907 218 667 757 751
subst 1907 667 218 1908 1909
spec 1475 0 1476
mp 225 1911 369
mp 205 1912 369
subst 54 745 218 1910 1913
intro 1914
mp 226 369 1389
intro 1916
dne 1917
mp 205 1915 1918
intro 1919
mp 226 369 1491
intro 1921
dne 1922
mp 225 1920 1923
intro 1924
mp 224 369 369
mp 227 1925 1926
mp 219 369 1927
intro 1928
+ 0 149
s 1930
= 1931 1
= 1931 130
spec 3 149 369
refl 1931
law 1935
subst 1933 1930 149 1934 1936
subst 1932 218 667 757 1937
subst 1932 667 218 1908 1938
spec 1527 149 1528
mp 204 1940 369
mp 220 1941 369
subst 54 1931 218 1939 1942
intro 1943
mp 222 369 1437
intro 1945
dne 1946
mp 220 1944 1947
intro 1948
mp 222 369 1543
intro 1950
dne 1951
mp 204 1949 1952
intro 1953
mp 223 1954 369
mp 219 369 1955
intro 1956
mp 224 1929 1957
intro 1958
dne 1959
intro 1960
mp 230 1906 1961
intro 1962
intro 1963
gen 1964
gen 1965
gen 1966
mp 237 1815 1967
intro 1968
= 457 667
spec 652 149 659
subst 796 1 149 369 619
subst 664 130 218 1972 840
subst 664 218 667 757 1973
subst 1269 18 667 1974 1282
mp 1970 1971 1975
mp 205 1261 1976
intro 1977
intro 1978
= 63 149
imp 1980 44
all 1981
imp 1982 44
spec 869 149 870
= 338 218
imp 1985 44
all 1986
imp 1987 44
spec 880 149 881
= 885 218
imp 1990 44
all 1991
imp 1992 44
spec 910 218 927
mp 893 1994 970
= 973 218
imp 1996 44
all 1997
imp 1998 44
spec 993 218 1010
mp 981 2000 1075
= 1008 218
spec 1079 218 1080
subst 1078 18 218 1973 1086
mp 2002 2003 2004
mp 1999 2001 2005
mp 1993 1995 2006
mp 1988 1989 2007
mp 1983 1984 2008
mp 629 2009 369
mp 204 1979 2010
intro 2011
mp 629 2012 1309
intro 2013
= 0 149
= 150 149
imp 2016 44
all 2017
imp 2018 44
spec 1317 149 1318
mp 2019 2020 607
subst 1056 1 149 369 1335
mp 2015 2021 2022
intro 2023
mp 195 2014 2024
intro 2025
subst 1056 1 149 369 1345
mp 2015 2021 2027
intro 2028
mp 194 2026 2029
intro 2030
mp 209 369 2031
+ 0 0
s 2033
= 2034 130
add0 0
law 2036
refl 2034
law 2038
subst 2035 2033 0 2037 2039
spec 1527 0 1528
mp 204 2041 369
mp 205 2042 369
subst 54 2034 149 2040 2043
intro 2044
mp 207 369 1389
intro 2046
dne 2047
mp 205 2045 2048
intro 2049
mp 207 369 1543
intro 2051
dne 2052
mp 204 2050 2053
intro 2054
mp 208 2055 369
intro 2056
mp 210 2032 2057
intro 2058
intro 2059
gen 2060
gen 2061
gen 2062
mp 217 1969 2063
intro 2064
= 663 6
+ 77 62
= 2067 105
+ 415 77
= 2069 1
+ 6 130
+ 105 6
= 2072 1
s 9
s 18
s 2075
= 2076 130
= 415 105
s 25
= 62 2079
imp 799 2080
imp 2078 2081
= 415 130
= 77 9
imp 2083 2084
imp 818 2085
all 2086
imp 425 177
all 2087
imp 2089 44
imp 2088 2090
imp 815 177
imp 2091 44
imp 2093 44
imp 2092 2094
mp 2093 369 369
intro 2096
intro 2097
mp 2095 369 2098
intro 2099
dne 2100
mp 2089 369 369
intro 2102
intro 2103
mp 2091 2101 2104
intro 2105
dne 2106
spec 2087 5 2107
spec 2082 1 2108
mp 181 2109 369
mp 182 2110 369
subst 844 17 9 2111 846
refl 2074
law 2113
subst 2077 9 17 2112 2114
+ 149 13
+ 149 2116
= 1 2076
= 2076 1
+ 2116 149
+ 149 1008
+ 2121 149
= 2122 1
+ 13 149
+ 149 2124
+ 1008 149
+ 149 2126
= 2127 150
= 2126 1
+ 1 457
+ 5 150
= 2131 469
spec 29 1 369
spec 28 149 2133
spec 2132 5 2134
+ 1 452
+ 5 937
= 2137 8
= 25 37
spec 15 5 369
spec 2139 149 2140
refl 2136
law 2142
subst 2138 452 457 2141 2143
+ 1008 1
= 2145 26
spec 23 1 369
spec 22 5 2147
spec 2146 149 2148
subst 2129 2136 2130 2144 2149
subst 2129 2130 2116 2135 2150
refl 2125
law 2152
subst 2128 2124 2116 2151 2153
+ 2121 1
+ 149 2145
= 2155 2156
spec 471 13 472
spec 2157 149 2158
subst 2123 2125 2117 2154 2159
s 2116
= 1 2122
+ 2116 0
s 2163
+ 2121 0
s 2165
= 2166 130
add0 2116
law 2168
refl 2164
law 2170
subst 2167 2163 2116 2169 2171
addS 2116 0
law 2173
subst 2123 2164 2161 2172 2174
refl 2120
law 2176
subst 2162 2120 2161 2175 2177
= 2075 1
s 13
= 1 2126
+ 13 0
s 2182
+ 1008 0
s 2184
= 2185 130
add0 13
law 2187
refl 2183
law 2189
subst 2186 2182 13 2188 2190
addS 13 0
law 2192
subst 2129 2183 2180 2191 2193
refl 2124
law 2195
subst 2181 2124 2180 2194 2196
= 2075 130
spec 2139 1 2140
refl 9
law 2200
subst 2198 8 13 2199 2201
subst 2179 2180 2124 2197 2202
subst 2179 2124 2116 2151 2203
subst 2077 9 2116 2204 2114
subst 2119 2161 2120 2178 2205
subst 2119 2120 2117 2160 2206
subst 2118 2074 2117 2207 2114
+ 457 150
+ 934 457
= 2210 1
+ 149 2131
+ 17 457
+ 149 2213
= 2214 150
= 2213 1
+ 149 18
= 2217 150
refl 469
law 2219
subst 2218 8 13 2199 2220
+ 17 150
+ 149 25
= 2222 2223
+ 62 8
+ 5 63
= 2225 2226
all 2227
spec 29 5 369
spec 2228 149 2229
spec 2224 1 2230
subst 2216 469 2116 2221 2231
refl 2212
law 2233
subst 2215 2131 2116 2232 2234
+ 934 1
= 2236 2223
spec 471 5 472
spec 2237 150 2238
subst 2211 2212 2117 2235 2239
+ 457 130
+ 934 6
= 2242 2236
refl 2241
law 2244
subst 2243 130 150 521 2245
+ 1 6
= 2072 2247
= 105 1
= 1 937
= 937 1
= 945 130
add0 5
law 2253
refl 508
law 2255
subst 2252 507 5 2254 2256
addS 5 0
law 2258
subst 2251 508 6 2257 2259
refl 452
law 2261
subst 2250 452 6 2260 2262
subst 2249 452 457 2141 2263
refl 2071
law 2265
subst 2248 6 457 2264 2266
subst 2073 2241 2209 2246 2267
subst 2073 2209 2117 2240 2268
subst 2073 2117 2074 2208 2269
subst 2073 2074 105 2115 2270
+ 6 62
+ 105 77
= 2273 106
refl 2272
law 2275
subst 2274 62 130 369 2276
+ 1 77
= 2069 2278
refl 2067
law 2280
subst 2279 77 6 369 2281
subst 2070 2272 2071 2277 2282
subst 2070 2071 105 2271 2283
mp 2068 369 2284
intro 2285
gen 2286
mp 396 398 2287
intro 2288
dne 2289
mp 2066 369 2290
intro 2291
gen 2292
mp 396 398 2293
intro 2294
dne 2295
intro 2296
intro 2297
intro 2298
gen 2299
gen 2300
gen 2301
mp 202 2065 2302
intro 2303
+ 159 17
+ 2305 1
= 2306 85
imp 2307 44
all 2308
imp 2309 44
= 166 2305
imp 2311 44
all 2312
imp 2313 44
+ 415 62
s 2315
+ 2316 1
+ 911 62
= 2317 2318
imp 2319 44
all 2320
imp 2321 44
+ 2318 1
= 2323 5
imp 2324 44
all 2325
imp 2326 44
= 2317 5
imp 2328 44
all 2329
imp 2330 44
imp 2327 2331
imp 2322 2332
+ 817 77
s 2334
+ 2335 1
= 2336 17
imp 2337 44
all 2338
imp 2339 44
= 2336 5
imp 2341 44
all 2342
imp 2343 44
imp 58 2344
imp 2340 2345
all 2346
+ 337 5
s 85
spec 75 2349 369
spec 2347 2348 2350
spec 2333 25 2351
= 2349 2348
= 165 1
imp 2354 2331
spec 60 2349 369
spec 2355 2348 2356
= 1 2305
s 78
= 160 2359
spec 11 62 369
spec 2360 5 2361
refl 2348
law 2363
subst 2358 2348 2349 2362 2364
mp 2353 2357 2365
mp 2314 2352 2366
= 912 77
imp 2368 44
all 2369
imp 2370 44
= 2323 829
imp 2372 44
all 2373
imp 2374 44
imp 71 2375
imp 2371 2376
s 817
+ 2378 1
= 2379 415
imp 2380 44
all 2381
imp 2382 44
+ 2378 17
+ 2384 1
+ 415 5
= 2385 2386
imp 2387 44
all 2388
imp 2389 44
imp 58 2390
imp 2383 2391
all 2392
v n7
s 2394
+ 2395 1
= 2396 62
imp 2397 44
all 2398
imp 2399 44
+ 2395 17
+ 2401 1
= 2402 85
imp 2403 44
all 2404
imp 2405 44
imp 58 2406
imp 2400 2407
all 2408
all 2409
spec 94 337 369
spec 2410 17 2411
spec 2393 5 2412
spec 2377 1 2413
mp 164 2414 369
mp 58 2415 369
mp 2310 2367 2416
intro 2417
intro 2418
gen 2419
gen 2420
gen 2421
gen 2422
mp 176 2304 2423
intro 2424
+ 937 1
= 2426 452
imp 2427 44
all 2428
imp 2429 44
+ 829 1
= 2431 18
imp 2432 44
all 2433
imp 2434 44
= 78 17
imp 2436 44
all 2437
imp 2438 44
imp 2435 2439
all 2440
spec 103 5 369
spec 2441 1 2442
spec 101 149 2443
= 106 452
imp 2445 44
all 2446
imp 2447 44
= 2426 105
imp 2449 44
all 2450
imp 2451 44
+ 941 1
= 2453 337
imp 2454 44
all 2455
imp 2456 44
= 338 5
imp 2458 44
all 2459
imp 2460 44
= 2453 5
imp 2462 44
all 2463
imp 2464 44
imp 2461 2465
imp 2457 2466
+ 77 149
+ 2468 1
= 2469 17
imp 2470 44
all 2471
imp 2472 44
= 2469 5
imp 2474 44
all 2475
imp 2476 44
imp 58 2477
imp 2473 2478
all 2479
spec 75 452 369
spec 2480 6 2481
spec 2467 411 2482
= 452 6
imp 2251 2465
spec 60 452 369
spec 2485 6 2486
= 1 105
refl 6
law 2489
subst 2488 6 457 2264 2490
subst 2251 457 6 2491 2141
mp 2484 2487 2492
mp 2452 2483 2493
= 7 452
imp 2495 44
all 2496
imp 2497 44
= 338 105
imp 2499 44
all 2500
imp 2501 44
imp 123 2461
imp 2502 2503
= 160 17
imp 2505 44
all 2506
imp 2507 44
imp 58 908
imp 2508 2509
all 2510
spec 75 6 369
spec 2511 130 2512
spec 2504 411 2513
mp 110 2514 369
= 130 411
imp 502 123
spec 60 130 369
spec 2517 411 2518
subst 503 411 150 464 519
subst 502 150 411 2520 521
mp 2516 2519 2521
mp 2498 2515 2522
mp 2448 2494 2523
mp 2430 2444 2524
intro 2525
gen 2526
gen 2527
mp 158 2425 2528
intro 2529
imp 52 154
spec 112 0 369
spec 2531 1 2532
mp 52 2533 602
gen 2534
mp 155 2530 2535
intro 2536
= 106 17
imp 2538 44
all 2539
imp 2540 44
spec 118 5 369
imp 58 2461
imp 342 2543
spec 2511 1 2512
spec 2544 5 2545
= 17 1
imp 2547 44
imp 2548 2461
imp 71 2549
spec 139 5 369
spec 2550 1 2551
mp 58 2552 369
mp 124 2553 369
mp 123 2546 2554
mp 144 2555 369
mp 2541 2542 2556
intro 2557
dne 2558
intro 2559
intro 2560
gen 2561
gen 2562
mp 148 2537 2563
intro 2564
spec 135 1 369
mp 129 2566 369
spec 162 1 369
+ 159 5
= 2569 1
= 1 83
refl 85
law 2572
subst 2571 85 17 369 2573
subst 844 17 85 2574 846
= 2569 78
subst 413 5 130 369 449
+ 149 653
+ 62 130
+ 77 6
= 1 2580
= 2580 1
+ 62 150
+ 77 457
= 2584 1
+ 149 63
+ 149 829
= 2587 150
= 78 2278
spec 15 62 369
spec 2589 1 2590
refl 2586
law 2592
subst 2588 63 653 2591 2593
+ 77 150
+ 149 78
= 2595 2596
+ 415 8
+ 415 1
+ 5 2599
= 2598 2600
all 2601
spec 29 62 369
spec 2602 149 2603
spec 2597 1 2604
subst 2585 2586 2578 2594 2605
= 2580 78
refl 2579
law 2608
subst 2607 130 150 521 2609
subst 2582 2583 2578 2606 2610
subst 2581 2579 2578 2611 2609
+ 149 62
+ 2613 1
+ 149 77
+ 2615 5
= 2616 1
+ 2615 1
= 2618 2596
spec 471 62 472
spec 2619 1 2620
subst 2617 2586 2578 2594 2621
= 2569 13
spec 2589 149 2590
= 1 2468
= 2468 1
+ 77 0
s 2627
= 2628 130
add0 62
law 2630
refl 947
law 2632
subst 2629 946 62 2631 2633
addS 62 0
law 2635
subst 2626 947 337 2634 2636
refl 941
law 2638
subst 2625 941 337 2637 2639
subst 407 941 2613 2624 2640
refl 338
law 2642
subst 2623 337 2613 2641 2643
subst 2570 2614 2578 2622 2644
subst 2570 2578 2579 2612 2645
subst 2576 130 5 2577 2646
subst 2570 85 17 2575 2647
mp 339 2568 2648
intro 2649
mp 164 369 2650
intro 2651
gen 2652
mp 133 2567 2653
intro 2654
dne 2655
mp 342 369 2656
intro 2657
= 62 63
= 1 946
refl 944
law 2661
subst 2660 944 17 950 2662
subst 2659 0 1 606 2663
subst 867 25 5 369 2664
mp 32 369 2665
intro 2666
dne 2667
mp 342 369 2668
intro 2669
mp 129 2658 2670
intro 2671
dne 2672
mp 342 369 2673
intro 2674
gen 2675
mp 57 369 2676
intro 2677
dne 2678
intro 2679
intro 2680
gen 2681
gen 2682
mp 140 2565 2683
intro 2684
= 130 0
imp 2686 44
imp 796 44
all 2688
imp 2689 44
imp 2687 2690
imp 135 2691
all 2692
= 0 0
imp 2694 44
= 0 130
imp 2696 44
all 2697
imp 2698 44
imp 2695 2699
ind 135
mp 2694 369 1068
intro 2702
dne 2703
intro 2704
mp 2700 2701 2705
= 130 130
spec 2688 1 369
mp 2707 2708 619
intro 2709
intro 2710
intro 2711
gen 2712
mp 2693 2706 2713
mp 136 2685 2714
intro 2715
mp 123 2546 369
spec 60 1 369
spec 59 5 2718
subst 413 5 1 369 449
mp 547 2719 2720
mp 144 2717 2721
mp 2541 2542 2722
intro 2723
intro 2724
gen 2725
gen 2726
mp 127 2716 2727
intro 2728
nz 1
law 2730
+ 5 130
= 2732 507
= 2247 505
= 6 0
imp 2734 2735
+ 1 105
= 2737 13
= 105 5
imp 2738 2739
all 2740
spec 41 130 369
spec 2741 0 2742
spec 2736 5 2743
+ 17 6
= 2745 1
+ 105 5
= 2747 1
= 1 944
refl 507
law 2750
subst 2749 507 5 2254 2751
subst 2748 5 507 2752 369
= 1 2747
+ 934 5
= 2755 1
spec 2237 1 2238
subst 2756 469 2116 2221 2757
= 2747 13
refl 7
law 2760
subst 2759 6 457 2264 2761
subst 2748 468 2116 2758 2762
subst 2754 7 2116 2763 2761
= 2745 25
refl 2732
law 2766
subst 2765 130 150 521 2767
subst 2746 2131 2116 2232 2768
subst 2746 2116 7 2764 2769
subst 2746 7 507 2753 2770
mp 2733 2744 2771
mp 2686 2731 2772
mp 44 369 2773
intro 2774
gen 2775
mp 116 369 2776
intro 2777
dne 2778
intro 2779
gen 2780
mp 119 2729 2781
intro 2782
spec 2500 1 369
= 2348 130
= 1 85
refl 25
law 2787
subst 2786 25 5 369 2788
subst 413 5 25 2789 449
= 2348 1
+ 149 37
= 1 2349
= 2349 1
+ 37 149
+ 5 62
+ 2796 149
= 2797 1
+ 1 934
spec 2132 17 2134
+ 1 937
+ 5 941
= 2802 8
refl 2801
law 2804
subst 2803 937 934 940 2805
+ 2796 1
= 2807 2226
spec 22 17 2147
spec 2808 149 2809
subst 2798 2801 2799 2806 2810
subst 2798 2799 2792 2800 2811
s 37
= 1 2797
+ 37 0
s 2815
+ 2796 0
s 2817
= 2818 130
add0 37
law 2820
refl 2816
law 2822
subst 2819 2815 37 2821 2823
addS 37 0
law 2825
subst 2798 2816 2813 2824 2826
refl 2795
law 2828
subst 2814 2795 2813 2827 2829
= 2349 130
spec 938 1 939
refl 2079
law 2833
subst 2831 25 37 2832 2834
subst 2794 2813 2795 2830 2835
subst 2794 2795 2792 2812 2836
subst 2793 2079 2792 2837 2834
+ 2613 5
= 2839 1
+ 149 85
= 2841 150
refl 2223
law 2843
subst 2842 25 37 2832 2844
= 2614 2586
spec 471 17 472
spec 2846 1 2847
subst 2840 2223 2792 2845 2848
= 2348 13
refl 106
law 2851
subst 2850 105 934 968 2852
subst 2791 2236 2792 2849 2853
subst 2791 2792 2079 2838 2854
subst 2785 25 5 2790 2855
mp 107 2784 2856
intro 2857
mp 2502 369 2858
intro 2859
gen 2860
mp 57 369 2861
intro 2862
dne 2863
intro 2864
gen 2865
gen 2866
mp 113 2783 2867
intro 2868
spec 80 1 369
+ 63 5
= 2871 18
= 2431 63
= 829 62
imp 2873 2874
+ 415 17
+ 2876 1
= 2877 8
= 2876 5
imp 2878 2879
all 2880
spec 35 63 369
spec 2881 17 2882
spec 2875 5 2883
+ 829 17
= 2885 1
+ 1 2796
+ 83 5
= 1 2888
= 2888 1
+ 17 77
+ 2891 5
= 2892 1
+ 5 653
spec 2228 1 2229
spec 27 62 2895
+ 17 829
= 2897 25
refl 2226
law 2899
subst 2898 63 653 2591 2900
+ 2891 1
+ 17 78
= 2902 2903
= 96 2225
all 2905
spec 23 5 369
spec 2906 62 2907
spec 2904 1 2908
subst 2893 2226 2894 2901 2909
subst 2893 2894 2887 2896 2910
= 2888 13
spec 2589 5 2590
refl 96
law 2914
subst 2912 85 2796 2913 2915
subst 2890 2807 2887 2911 2916
subst 2889 96 2887 2917 2915
+ 653 5
+ 5 77
+ 2920 17
= 2921 1
+ 1 85
+ 5 83
= 2924 8
refl 2923
law 2926
subst 2925 85 2796 2913 2927
+ 2920 1
+ 5 78
= 2929 2930
spec 22 62 2147
spec 2931 5 2932
subst 2922 2923 2887 2928 2933
= 2885 37
refl 2871
law 2936
subst 2935 63 653 2591 2937
subst 2886 2919 2887 2934 2938
subst 2886 2887 96 2918 2939
subst 2886 96 18 369 2940
mp 2872 2884 2941
mp 64 2870 2942
intro 2943
mp 82 369 2944
intro 2945
gen 2946
mp 99 369 2947
intro 2948
dne 2949
intro 2950
gen 2951
gen 2952
gen 2953
mp 104 2869 2954
intro 2955
+ 2315 1
= 2957 83
imp 2958 44
all 2959
imp 2960 44
+ 2334 1
= 2962 2315
imp 2963 44
all 2964
imp 2965 44
+ 2315 8
= 2967 83
spec 2964 8 369
+ 2334 18
= 2970 653
= 1 415
+ 817 17
= 1 2973
refl 2386
law 2975
subst 2974 2386 77 369 2976
refl 77
law 2978
subst 2972 77 2386 2977 2979
+ 2973 1
= 2970 2981
= 1 829
refl 63
law 2984
subst 2983 63 17 369 2985
subst 844 17 63 2986 846
= 2970 1
+ 62 415
+ 5 2989
+ 1 2990
+ 2386 63
+ 2973 829
= 1 2993
= 2993 1
+ 5 415
+ 2996 653
+ 17 817
+ 2998 2920
= 2999 1
+ 1 2989
+ 5 3001
spec 27 2989 2895
+ 415 653
+ 5 3004
+ 817 2920
+ 17 3006
= 3007 25
= 3006 1
+ 1 2315
+ 5 2334
= 3011 8
+ 817 1
+ 1 817
= 3013 3014
spec 15 415 369
spec 3015 62 3016
refl 3010
law 3018
subst 3012 2315 2989 3017 3019
+ 817 8
+ 5 3013
= 3021 3022
+ 2394 8
+ 2394 1
+ 5 3025
= 3024 3026
all 3027
spec 29 415 369
spec 3028 1 3029
spec 3023 62 3030
subst 3009 3010 3001 3020 3031
refl 3005
law 3033
subst 3008 3004 3001 3032 3034
+ 2998 1
+ 17 3013
= 3036 3037
spec 2906 415 2907
spec 3038 653 3039
subst 3000 3005 3002 3035 3040
subst 3000 3002 2991 3003 3041
+ 2996 63
+ 2998 829
= 3044 3036
refl 3043
law 3046
subst 3045 63 653 2591 3047
+ 1 829
= 2993 3049
spec 3015 5 3016
refl 2992
law 3052
subst 3050 2386 2996 3051 3053
subst 2995 3043 2997 3048 3054
subst 2995 2997 2991 3042 3055
subst 2994 2992 2991 3056 3053
+ 2989 13
+ 77 817
+ 3059 1008
= 3060 1
+ 1 2996
+ 62 3062
+ 5 2998
+ 77 3064
= 3065 1
+ 62 2996
+ 1 3067
+ 77 2998
+ 5 3069
= 3070 8
+ 77 25
= 3072 2903
spec 2602 5 2603
spec 3073 415 3074
refl 3068
law 3076
subst 3071 3067 2990 3075 3077
+ 77 8
= 3079 2930
spec 2602 1 2603
spec 3080 2996 3081
subst 3066 3068 2991 3078 3082
+ 415 13
+ 62 3084
+ 817 1008
+ 77 3086
= 3087 78
= 3086 1
+ 1 2386
+ 5 2973
= 3091 8
refl 3090
law 3093
subst 3092 2386 2996 3051 3094
spec 3023 5 3030
subst 3089 3090 3062 3095 3096
refl 3085
law 3098
subst 3088 3084 3062 3097 3099
+ 3059 1
+ 77 3013
= 3101 3102
+ 2386 1
= 3104 2598
all 3105
spec 23 62 369
spec 3106 415 3107
spec 3103 13 3108
subst 3061 3085 3063 3100 3109
subst 3061 3063 2991 3083 3110
+ 2989 8
+ 3059 18
= 3113 3101
refl 3112
law 3115
subst 3114 8 13 2199 3116
+ 1 18
= 2970 3118
refl 2967
law 3120
subst 3119 2315 2989 3017 3121
subst 2988 3112 3058 3117 3122
subst 2988 3058 2991 3111 3123
subst 2988 2991 2992 3057 3124
subst 2982 63 17 2987 3125
subst 2971 2386 77 2980 3126
mp 2968 2969 3127
intro 3128
mp 2966 369 3129
intro 3130
gen 3131
mp 66 369 3132
intro 3133
dne 3134
mp 2961 369 3135
intro 3136
gen 3137
mp 81 369 3138
intro 3139
dne 3140
intro 3141
intro 3142
gen 3143
gen 3144
gen 3145
gen 3146
mp 95 2956 3147
intro 3148
= 2599 62
imp 3150 44
all 3151
imp 3152 44
= 3079 17
spec 3151 8 369
+ 415 18
= 3156 1
= 3156 13
= 1 77
= 1 2876
refl 829
law 3161
subst 3160 829 62 369 3162
refl 62
law 3164
subst 3159 62 829 3163 3165
+ 1 2920
+ 2876 5
= 1 3168
= 3168 1
+ 17 415
+ 3171 5
= 3172 1
+ 5 2278
spec 27 77 2895
+ 17 2386
= 3176 25
+ 1 415
= 2599 3178
spec 15 77 369
spec 3179 1 3180
refl 2930
law 3182
subst 3177 78 2278 3181 3183
+ 3171 1
+ 17 2599
= 3185 3186
spec 2906 77 2907
spec 3187 1 3188
subst 3173 2930 3174 3184 3189
subst 3173 3174 3167 3175 3190
= 3168 13
spec 3179 5 3180
refl 2431
law 3194
subst 3192 829 2920 3193 3195
subst 3170 2929 3167 3191 3196
subst 3169 2431 3167 3197 3195
+ 77 13
+ 415 1008
= 3200 1
+ 5 2876
= 3202 8
refl 3049
law 3204
subst 3203 829 2920 3193 3205
all 3023
spec 29 77 369
spec 3207 1 3208
spec 2601 5 3209
subst 3201 3049 3167 3206 3210
= 3156 2599
refl 3079
law 3213
subst 3212 8 13 2199 3214
subst 3157 3199 3167 3211 3215
subst 3157 3167 2431 3198 3216
subst 3158 829 62 3166 3217
subst 3157 63 17 2987 3218
mp 3154 3155 3219
intro 3220
mp 3153 369 3221
intro 3222
gen 3223
mp 66 369 3224
intro 3225
dne 3226
mp 2439 369 3227
intro 3228
gen 3229
mp 66 369 3230
intro 3231
dne 3232
intro 3233
intro 3234
gen 3235
gen 3236
gen 3237
mp 76 3149 3238
intro 3239
= 507 1
spec 56 0 369
= 944 1
subst 3243 5 1 369 2254
mp 3241 3242 3244
intro 3245
intro 3246
gen 3247
gen 3248
mp 61 3240 3249
intro 3250
spec 50 1 369
spec 3 1 369
mp 3 3252 3253
intro 3254
gen 3255
mp 53 3251 3256
intro 3257
= 505 1
spec 45 0 369
mp 3259 3260 511
intro 3261
gen 3262
mp 48 3258 3263
intro 3264
= 63 25
= 62 17
imp 3266 3267
= 78 8
= 77 5
imp 3269 3270
all 3271
spec 35 17 369
spec 3272 5 3273
spec 3268 1 3274
= 85 1
= 2796 1
spec 14 5 463
subst 3277 13 8 3278 369
subst 3276 37 8 3279 2832
mp 31 3275 3280
intro 3281
gen 3282
gen 3283
gen 3284
mp 42 3265 3285
intro 3286
+ 17 130
= 3288 2732
imp 3289 32
imp 33 3290
all 3291
= 507 505
imp 3293 54
ind 33
subst 3243 505 1 511 369
subst 2547 507 1 3296 2752
intro 3297
mp 3294 3295 3298
= 2079 9
inj 25 8
law 3301
+ 62 6
= 3303 1
addS 5 1
law 3305
subst 3304 2732 9 3306 369
= 1 3303
addS 17 1
law 3309
refl 3288
law 3311
subst 3308 3288 2079 3310 3312
subst 2794 3288 9 3307 3313
mp 3300 3302 3314
mp 31 369 3315
intro 3316
intro 3317
gen 3318
mp 3292 3299 3319
gen 3320
gen 3321
mp 36 3287 3322
intro 3323
+ 62 18
= 3325 1
+ 663 5
= 3327 1
+ 17 63
= 973 3329
spec 2906 17 2907
spec 3330 1 3331
= 3327 13
refl 19
law 3334
subst 3333 18 1008 1083 3335
subst 3328 2145 26 3332 3336
= 1 3327
+ 663 1
+ 62 25
= 3339 3340
= 2431 3079
all 3342
spec 23 17 369
spec 3343 5 3344
spec 3341 1 3345
subst 3338 19 20 3346 3335
subst 3326 19 26 3337 3347
gen 3348
gen 3349
gen 3350
mp 30 3324 3351
intro 3352
+ 18 130
+ 17 2732
= 3354 3355
imp 21 3356
all 3357
+ 8 0
+ 5 505
= 3359 3360
ind 21
+ 18 0
= 3363 1
= 18 25
= 1 507
refl 505
law 3367
subst 3366 505 1 511 3368
refl 8
law 3370
subst 3365 1 505 3369 3371
add0 8
law 3373
subst 3364 8 3360 3372 3374
mp 3361 3362 3375
+ 663 6
= 3377 1
s 19
s 3327
= 3380 1
s 20
s 3325
= 3383 1
+ 17 9
+ 62 2075
= 3386 63
= 1 2745
subst 3388 2732 9 3306 2767
refl 3385
law 3390
subst 3387 9 2732 3389 3391
= 1 3386
addS 17 8
law 3394
subst 3393 3385 3382 3395 3391
subst 3384 3385 3355 3392 3396
= 3380 130
refl 3379
law 3399
subst 3398 19 20 369 3400
subst 3381 3382 3355 3397 3401
addS 18 1
law 3403
subst 3378 3379 3355 3402 3404
intro 3405
gen 3406
mp 3358 3376 3407
gen 3408
gen 3409
mp 24 3353 3410
intro 3411
+ 130 5
= 2732 3413
imp 14 3414
all 3415
= 505 2
ind 14
+ 0 5
= 1 3419
refl 2
law 3421
subst 3420 2 1 3253 3422
subst 3241 1 2 3423 511
mp 3417 3418 3424
+ 6 17
= 1 3426
spec 11 1 369
spec 10 5 3428
refl 3413
law 3430
subst 3427 3413 2180 3429 3431
subst 2198 8 13 369 2201
subst 2179 2180 3413 3432 3433
subst 2746 9 3413 3434 3306
intro 3435
gen 3436
mp 3416 3425 3437
gen 3438
mp 16 3412 3439
intro 3440
s 2732
= 2071 3442
imp 10 3443
all 3444
+ 130 0
= 3446 506
ind 10
+ 6 0
= 3449 1
subst 796 1 505 3369 619
add0 130
law 3452
subst 3450 130 506 3451 3453
mp 3447 3448 3454
s 7
s 2747
= 3457 1
subst 2077 9 2732 3389 2114
= 3457 130
refl 3456
law 3461
subst 3460 7 9 369 3462
subst 3458 2074 3442 3459 3463
addS 6 1
law 3465
subst 2073 3456 3442 3464 3466
intro 3467
gen 3468
mp 3445 3455 3469
gen 3470
mp 12 3441 3471
intro 3472
+ 0 130
= 3474 130
imp 3 3475
all 3476
= 2033 0
ind 3
mp 3478 3479 2037
+ 0 6
= 3481 1
s 3419
= 3483 130
refl 1524
law 3485
subst 3484 2 1 369 3486
addS 0 1
law 3488
subst 3482 1524 130 3487 3489
intro 3490
gen 3491
mp 3477 3480 3492
mp 4 3473 3493"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → ((n1 = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))) → False)) → False) → False)) → False) → ((((n2 = (Nat.succ 0)) → (((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ 0)) → False)) → False)) → (((((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ 0)) → False)) → False) → (n2 = (Nat.succ 0))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → ((n1 = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))) → False)) → False) → False)) → False) → ((((n2 = (Nat.succ (Nat.succ 0))) → (((((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ (Nat.succ 0))) → False)) → False) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → ((n1 = (Nat.succ 0)) → False)) → False))) → (((((((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ (Nat.succ 0))) → False)) → False) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → ((n1 = (Nat.succ 0)) → False)) → False)) → (n2 = (Nat.succ (Nat.succ 0)))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → ((n1 = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))) → False)) → False) → False)) → False) → ((((n2 = (Nat.succ (Nat.succ (Nat.succ 0)))) → (((((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False) → (((((n0 = (Nat.succ (Nat.succ 0))) → ((n1 = (Nat.succ (Nat.succ 0))) → False)) → False) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n1 = (Nat.succ 0)) → False)) → False)))) → (((((((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False) → (((((n0 = (Nat.succ (Nat.succ 0))) → ((n1 = (Nat.succ (Nat.succ 0))) → False)) → False) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n1 = (Nat.succ 0)) → False)) → False))) → (n2 = (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → ((n1 = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))) → False)) → False) → False)) → False) → ((((n2 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → (((((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False) → (((((n0 = (Nat.succ (Nat.succ 0))) → ((n1 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False) → (((((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n1 = (Nat.succ (Nat.succ 0))) → False)) → False) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → ((n1 = (Nat.succ 0)) → False)) → False))))) → (((((((n0 = (Nat.succ 0)) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False) → (((((n0 = (Nat.succ (Nat.succ 0))) → ((n1 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False) → (((((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n1 = (Nat.succ (Nat.succ 0))) → False)) → False) → False) → (((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → ((n1 = (Nat.succ 0)) → False)) → False)))) → (n2 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0)) → (((n0 = 0) → ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False)) → ((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → (((Nat.succ (Nat.succ 0)) = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → ((n1 = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))))) → (((n2 = (Nat.succ 0)) → ((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ 0)))) ∧ (((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ 0))) → (n2 = (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → ((n1 = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))))) → (((n2 = (Nat.succ (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ (Nat.succ 0)))) → False) → ((n0 = (Nat.succ (Nat.succ 0))) ∧ (n1 = (Nat.succ 0))))) ∧ (((((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ (Nat.succ 0)))) → False) → ((n0 = (Nat.succ (Nat.succ 0))) ∧ (n1 = (Nat.succ 0)))) → (n2 = (Nat.succ (Nat.succ 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → ((n1 = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))))) → (((n2 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((((n0 = (Nat.succ (Nat.succ 0))) ∧ (n1 = (Nat.succ (Nat.succ 0)))) → False) → ((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n1 = (Nat.succ 0)))))) ∧ (((((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((((n0 = (Nat.succ (Nat.succ 0))) ∧ (n1 = (Nat.succ (Nat.succ 0)))) → False) → ((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n1 = (Nat.succ 0))))) → (n2 = (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → ((n1 = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))))) → (((n2 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → ((((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → ((((n0 = (Nat.succ (Nat.succ 0))) ∧ (n1 = (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n1 = (Nat.succ (Nat.succ 0)))) → False) → ((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (n1 = (Nat.succ 0))))))) ∧ (((((n0 = (Nat.succ 0)) ∧ (n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → ((((n0 = (Nat.succ (Nat.succ 0))) ∧ (n1 = (Nat.succ (Nat.succ (Nat.succ 0))))) → False) → ((((n0 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n1 = (Nat.succ (Nat.succ 0)))) → False) → ((n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (n1 = (Nat.succ 0)))))) → (n2 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → (n0 = 0)) ∧ ((n0 = 0) → (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0)))) ∧ ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ ((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = (Nat.succ n3)) → (((Nat.succ (Nat.succ 0)) = (Nat.succ n4)) → (n2 = (Nat.succ (n3 + n4))))))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (∃ n3 : Nat, ((n2 + n3) = n1))))))))))))))) :=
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
